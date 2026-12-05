module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franthiescolly Vieira de Carvalho, Daniel
   Coutinho, Gustavo de Andrade, Christophe Prieur, Mohamed Maghenem, "H$_1$-ISS Analysis and
   Boundary Control Design for Coupled Linear ODEs and Hyperbolic PDEs", arXiv:2607.22881,
   https://arxiv.org/abs/2607.22881. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22881.ControlDesign

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Counterexample and Non-Vacuity Witness for Theorem 2 (Section 5)

This module complements `ControlDesign.lean` with concrete witnesses for Theorem 2
(`thm:h1-iss-bcd`) of `arXiv:2607.22881` under standard Lean axioms:

1. A complete counterexample (`thm2_literal_lmi_counterexample`) to the literal printed
   Theorem 2 LMI (`thm2LMILiteral`, lines 600–601), exhibiting a 1D Hurwitz diagonal-filter
   system satisfying every standing, Assumption **A2**, and literal LMI hypothesis together with
   an explicit `C²` zero-initial-condition trajectory under `w ∈ 𝒲` that strictly exits
   `ℛ = {V ≤ 1}`.
2. A non-vacuity witness (`thm2_nonvacuous_2d`) instantiating all hypotheses of repaired
   Theorem 2 (`thm2_h1_iss_bcd`) on a genuine 2D coupled hyperbolic PDE / ODE system with
   distinct transport speeds and a non-diagonal reflection matrix `H`.

## Source correspondence

Formalizes the sharpness counterexample and non-vacuity verification for Section 5
(`sec:H1-cd`, Theorem 2 `thm:h1-iss-bcd`, lines 582–627) of
`main_-_H1_-_final_-_2column.tex` (`arXiv:2607.22881`).
-/

public section

namespace Papers.arxiv_2607_22881

open MeasureTheory Matrix

/-! ### 3. Counterexample to Literal Theorem 2 -/

/-- Any real diagonal matrix with strictly negative diagonal entries is Hurwitz stable. -/
theorem isHurwitz_diagonal {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, d i < 0) :
    Matrix.IsHurwitzStable (Matrix.diagonal d) := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro μ v hv hmul
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  have hrow := congrFun hmul i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.diagonal_apply,
    apply_ite (algebraMap ℝ ℂ), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hrow
  have hμ : μ = (d i : ℂ) := mul_right_cancel₀ hi (by simpa [mul_comm] using hrow.symm)
  rw [hμ, Complex.ofReal_re]
  exact hd i


private lemma exp_neg_one_gt_third : (1 : ℝ) / 3 < Real.exp (-1) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))

private lemma hasDerivAt_max_sub_one_pow (k : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max (x - 1) 0) ^ (k + 2))
      (((k + 2 : ℕ) : ℝ) * (max (s - 1) 0) ^ (k + 1)) s := by
  rcases lt_trichotomy s 1 with hs | rfl | hs
  · have hev : (fun x : ℝ ↦ (max (x - 1) 0) ^ (k + 2)) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with x hx
      rw [max_eq_right (by linarith [Set.mem_Iio.mp hx] : x - 1 ≤ 0),
        zero_pow (Nat.succ_ne_zero _)]
    convert (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev using 1
    rw [max_eq_right (by linarith : s - 1 ≤ 0), zero_pow (Nat.succ_ne_zero _), mul_zero]
  · rw [sub_self, max_self, zero_pow (Nat.succ_ne_zero _), mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| ^ (k + 1)) (fun t ↦ ?_) ?_
    · rw [show (max ((1 : ℝ) - 1) 0) ^ (k + 2) = 0 by simp, sub_zero, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases ht : t ≤ 0
      · rw [show 1 + t - 1 = t by ring, max_eq_right ht, zero_pow (Nat.succ_ne_zero _),
          abs_zero, mul_zero]; positivity
      · push Not at ht
        rw [show 1 + t - 1 = t by ring, max_eq_left (le_of_lt ht), abs_pow, abs_of_pos ht,
          pow_succ', ← mul_assoc, inv_mul_cancel₀ (ne_of_gt ht), one_mul]
    · have hcont : Continuous (fun t : ℝ ↦ |t| ^ (k + 1)) := continuous_abs.pow (k + 1)
      have hlim : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (k + 1)) (nhds 0) (nhds 0) := by
        simpa [abs_zero, zero_pow (Nat.succ_ne_zero k)] using hcont.tendsto 0
      exact hlim.mono_left nhdsWithin_le_nhds
  · have hev : (fun x : ℝ ↦ (max (x - 1) 0) ^ (k + 2)) =ᶠ[nhds s] fun x ↦ (x - 1) ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      rw [max_eq_left (by linarith [Set.mem_Ioi.mp hx] : 0 ≤ x - 1)]
    have hd : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ (k + 2))
        (((k + 2 : ℕ) : ℝ) * (s - 1) ^ (k + 1)) s := by
      simpa using ((hasDerivAt_id s).sub_const 1).fun_pow (k + 2)
    convert hd.congr_of_eventuallyEq hev using 1
    rw [max_eq_left (by linarith : 0 ≤ s - 1)]

private noncomputable def cePhi (s : ℝ) : ℝ :=
  (7 / 3000000 : ℝ) * (max (s - 1) 0) ^ 3 * Real.exp (-(s - 1) / 50)

private noncomputable def ceW (s : ℝ) : ℝ :=
  (7 / 10000 : ℝ) * (max (s - 1) 0) ^ 2 * Real.exp (-(s - 1) / 50)

private noncomputable def cePhi' (s : ℝ) : ℝ :=
  (1 / 100 : ℝ) * ceW s - (1 / 50 : ℝ) * cePhi s

private noncomputable def cePhi'' (s : ℝ) : ℝ :=
  (7 / 3000000 : ℝ) * (6 * max (s - 1) 0 - (3 / 25 : ℝ) * (max (s - 1) 0) ^ 2 +
    (1 / 2500 : ℝ) * (max (s - 1) 0) ^ 3) * Real.exp (-(s - 1) / 50)

private lemma hasDerivAt_ceExp (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-(x - 1) / 50))
      (Real.exp (-(s - 1) / 50) * (-(1 / 50 : ℝ))) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(x - 1) / 50) (-(1 / 50 : ℝ)) s := by
    simpa [neg_div] using (((hasDerivAt_id s).sub_const 1).neg).div_const 50
  exact h1.exp

private lemma hasDerivAt_cePhi (s : ℝ) : HasDerivAt cePhi (cePhi' s) s := by
  have hm := ((hasDerivAt_max_sub_one_pow 1 s).const_mul (7 / 3000000 : ℝ)).fun_mul
    (hasDerivAt_ceExp s)
  refine hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  dsimp only [cePhi', ceW, cePhi]; norm_num; ring

private lemma hasDerivAt_cePhi' (s : ℝ) : HasDerivAt cePhi' (cePhi'' s) s := by
  have hW : HasDerivAt ceW _ s :=
    (((hasDerivAt_max_sub_one_pow 0 s).const_mul (7 / 10000 : ℝ)).fun_mul
      (hasDerivAt_ceExp s)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcomb := (hW.const_mul (1 / 100 : ℝ)).fun_sub ((hasDerivAt_cePhi s).const_mul (1 / 50 : ℝ))
  refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  dsimp only [cePhi'', cePhi', ceW, cePhi]; norm_num; ring

private lemma ceW_nonneg (s : ℝ) : 0 ≤ ceW s := by unfold ceW; positivity

private lemma ceW_le_one (s : ℝ) : ceW s ≤ 1 := by
  by_cases hs : s ≤ 1
  · simp [ceW, max_eq_right (by linarith : s - 1 ≤ 0)]
  · push Not at hs
    set u := s - 1; set x := u / 100
    have hexp1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
    have hsq : x ^ 2 ≤ Real.exp (2 * x - 2) := by
      have h := mul_le_mul hexp1 hexp1 (by positivity) (le_of_lt (Real.exp_pos _))
      rw [← sq, ← Real.exp_add] at h; convert h using 2; ring
    have hmul : x ^ 2 * Real.exp (-u / 50) ≤ Real.exp (-2) := by
      have h := mul_le_mul_of_nonneg_right hsq (le_of_lt (Real.exp_pos (-u / 50)))
      rw [← Real.exp_add] at h
      rwa [show 2 * x - 2 + -u / 50 = -2 by dsimp [x]; ring] at h
    have he7 : (7 : ℝ) ≤ Real.exp 2 := by
      have hsqe : (2.7 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := sq_le_sq' (by linarith [Real.exp_pos 1])
        (le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9))
      have he2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
      linarith
    have h7e : 7 * Real.exp (-2) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 2), one_mul]; exact he7
    rw [show ceW s = 7 * (x ^ 2 * Real.exp (-u / 50)) by
      simp only [ceW, max_eq_left (by linarith : 0 ≤ s - 1), u, x]; ring]
    linarith

private lemma ceW_mem_admissible :
    (fun t : ℝ ↦ (fun _ : Fin 1 ↦ ceW t)) ∈ admissibleDisturbance := by
  rw [mem_admissibleDisturbance_iff]
  refine ⟨?_, fun t _ ↦ ?_⟩
  · have hceW : Continuous ceW :=
      (continuous_const.mul (((continuous_id.sub continuous_const).max
        continuous_const).pow 2)).mul
        (Real.continuous_exp.comp (((continuous_id.sub continuous_const).neg).div_const 50))
    have hcont : Continuous (fun t : ℝ ↦
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ ceW t) : EuclideanSpace ℝ (Fin 1))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ hceW)
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    have hdom_int : Integrable (fun t : ℝ ↦ (784 * Real.exp (1 / 50)) * Real.exp (-(1 / 50) * t))
        (volume.restrict (Set.Ici 0)) :=
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 50 : ℝ) < 0) 0).congr_set_ae
        MeasureTheory.Ioi_ae_eq_Ici.symm).const_mul (784 * Real.exp (1 / 50))
    refine hdom_int.mono' (hcont.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
    have hnorm_sq : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ ceW t) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
        ceW t ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [Real.norm_of_nonneg (sq_nonneg _), hnorm_sq]
    by_cases hs : t ≤ 1
    · rw [show ceW t = 0 by simp [ceW, max_eq_right (by linarith : t - 1 ≤ 0)],
        zero_pow (by norm_num : 2 ≠ 0)]; positivity
    · push Not at hs
      set u := t - 1
      have hlin : u / 200 ≤ Real.exp (u / 200) := by linarith [Real.add_one_le_exp (u / 200)]
      have hsq1 : (u / 200) ^ 2 ≤ Real.exp (u / 100) := by
        have h := mul_le_mul hlin hlin (by positivity) (le_of_lt (Real.exp_pos _))
        rw [← sq, ← Real.exp_add] at h; convert h using 2; ring
      have hceW_le : ceW t ≤ 28 * Real.exp (-u / 100) := by
        have hmul := mul_le_mul_of_nonneg_right hsq1 (le_of_lt (Real.exp_pos (-u / 50)))
        rw [← Real.exp_add, show u / 100 + -u / 50 = -u / 100 by ring] at hmul
        rw [show ceW t = 28 * ((u / 200) ^ 2 * Real.exp (-u / 50)) by
          simp only [ceW, max_eq_left (by linarith : 0 ≤ t - 1), u]; ring]; linarith
      have hsq2 : ceW t ^ 2 ≤ (28 * Real.exp (-u / 100)) ^ 2 :=
        sq_le_sq' (by linarith [ceW_nonneg t, Real.exp_pos (-u / 100)]) hceW_le
      have hrhs : (28 * Real.exp (-u / 100)) ^ 2 =
          (784 * Real.exp (1 / 50)) * Real.exp (-(1 / 50) * t) := by
        rw [mul_pow, show (28 : ℝ) ^ 2 = 784 by norm_num, mul_assoc, ← Real.exp_add,
          ← Real.exp_nat_mul]; congr 2; dsimp [u]; ring
      linarith
  · simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h0 := ceW_nonneg t; have h1 := ceW_le_one t; nlinarith

private lemma eq_zero_of_sq_nonpos {x : ℝ} (h : x ^ 2 ≤ 0) : x = 0 :=
  sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg x))

private lemma sq2_nonpos {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 0) : a = 0 ∧ b = 0 :=
  ⟨eq_zero_of_sq_nonpos (by linarith [sq_nonneg b]),
   eq_zero_of_sq_nonpos (by linarith [sq_nonneg a])⟩

private lemma sq4_nonpos {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  ⟨eq_zero_of_sq_nonpos (by linarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]),
   eq_zero_of_sq_nonpos (by linarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]),
   eq_zero_of_sq_nonpos (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]),
   eq_zero_of_sq_nonpos (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])⟩

private lemma two_mul_le_sq {a b c : ℝ} (hc : 0 < c) :
    2 * a * b ≤ c * a ^ 2 + c⁻¹ * b ^ 2 := by
  have h : 0 ≤ (c * a - b) ^ 2 / c := div_nonneg (sq_nonneg _) (le_of_lt hc)
  have heq : c * a ^ 2 + c⁻¹ * b ^ 2 - 2 * a * b = (c * a - b) ^ 2 / c := by
    field_simp [ne_of_gt hc]; ring
  linarith

private lemma add_sq_le_3_2 (x y : ℝ) : (x + y) ^ 2 ≤ 3 / 2 * x ^ 2 + 3 * y ^ 2 := by
  have h : 0 ≤ (x - 2 * y) ^ 2 / 2 := by positivity
  linarith [show 3 / 2 * x ^ 2 + 3 * y ^ 2 - (x + y) ^ 2 = (x - 2 * y) ^ 2 / 2 by ring]

private lemma sub_sq_le_two (x y : ℝ) : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  linarith [sq_nonneg (x + y), show 2 * (x ^ 2 + y ^ 2) - (x - y) ^ 2 = (x + y) ^ 2 by ring]

/-- Counterexample disproving the literal printed Theorem 2 LMI (`thm2LMILiteral`, lines 600–601):
there exists a 1D coupled hyperbolic PDE / ODE system satisfying every standing assumption
(including `Matrix.IsHurwitzStable M`), Assumption **A2** (`HasDiagonalFilter`), the speed condition
`2α + β ≤ e⁻¹ λ`, `P₃.IsHermitian`, `P_p.PosDef`, and the literal LMI `-(thm2LMILiteral ...) > 0`,
together with an explicit `C²` zero-initial-condition classical trajectory under `w ∈ 𝒲` that
starts at `0 ∈ ℛ = {V ≤ 1}` and strictly exits `ℛ` at `t = 151` (`1 < V(151)`). -/
theorem thm2_literal_lmi_counterexample :
    ∃ (sys : CoupledHyperbolicODE 1 1 1 1 1) (q₁ q₂ g : Fin 1 → ℝ)
      (P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin 1) (Fin 1) ℝ) (α β : ℝ),
      Matrix.IsHurwitzStable sys.M ∧ HasDiagonalFilter sys ∧ 0 < α ∧ 0 < β ∧
      (∀ i, 2 * α + β ≤ Real.exp (-1) * sys.lam i) ∧ P₃.IsHermitian ∧ P_p.PosDef ∧
      (-(thm2LMILiteral sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)).PosDef ∧
      let sysCL := thm2ClosedLoop sys g P₃ K₁ K_p R_p S_p
      let V : ℝ → (ℝ → Fin 1 → ℝ) → (ℝ → Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
        fun _ ↦ thm2Lyapunov q₁ q₂ g P₃ P_p
      ∃ tr : ClassicalTrajectory sysCL,
        tr.w ∈ admissibleDisturbance ∧
        (∀ z ∈ Set.Icc (0 : ℝ) 1, tr.ξ 0 z = 0 ∧ tr.ξ_z 0 z = 0) ∧
        tr.v 0 = 0 ∧ tr.η 0 = 0 ∧
        (tr.ξ 0, tr.ξ_z 0, tr.v 0, tr.η 0) ∈ lyapunovSublevel V 0 1 ∧
        1 < V 151 (tr.ξ 151) (tr.ξ_z 151) (tr.v 151) (tr.η 151) := by
  let sys : CoupledHyperbolicODE 1 1 1 1 1 :=
    { lam := fun _ ↦ 4, lam_pos := fun _ ↦ by norm_num
      H := 0, B_u := 1, B_v := (10 : ℝ) • 1, M := (-(1 / 50 : ℝ)) • 1
      B_w := (1 / 100 : ℝ) • 1, D_v := 0, K_1 := 0, K_2 := 0, R := -1, S := 0 }
  let q₁ : Fin 1 → ℝ := fun _ ↦ 1; let q₂ : Fin 1 → ℝ := fun _ ↦ 1; let g : Fin 1 → ℝ := fun _ ↦ 1
  let P₃ : Matrix (Fin 1) (Fin 1) ℝ := 1; let P_p : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K₁ : Matrix (Fin 1) (Fin 1) ℝ := 0; let K_p : Matrix (Fin 1) (Fin 1) ℝ := 0
  let R_p : Matrix (Fin 1) (Fin 1) ℝ := -1; let S_p : Matrix (Fin 1) (Fin 1) ℝ := 0
  let L_p : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
  let α : ℝ := 1 / 1000; let β : ℝ := 1 / 50
  refine ⟨sys, q₁, q₂, g, P₃, P_p, K₁, K_p, R_p, S_p, L_p, α, β, ?_, ?_, by norm_num, by norm_num,
    ?_, Matrix.isHermitian_one, Matrix.PosDef.one, ?_, ?_⟩
  · have hMd : sys.M = Matrix.diagonal (fun _ ↦ -(1 / 50 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [sys]
    rw [hMd]; exact isHurwitz_diagonal (fun _ ↦ by norm_num)
  · exact (hasDiagonalFilter_iff sys).mpr
      ⟨⟨fun _ ↦ -(1 / 50 : ℝ), by ext i j; fin_cases i; fin_cases j; simp [sys]⟩,
       ⟨fun _ ↦ 1 / 100, by ext i j; fin_cases i; fin_cases j; simp [sys]⟩,
       ⟨fun _ ↦ 0, by ext i j; fin_cases i; fin_cases j; simp [sys]⟩⟩
  · intro _; dsimp only [sys, α, β]; linarith [exp_neg_one_gt_third]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨thm2LMILiteral_isHermitian sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β
      Matrix.isHermitian_one, fun v hv ↦ ?_⟩
    simp only [star_trivial]
    let x : Fin 7 → Fin 1 → ℝ := fun b i ↦ v (Sum.inl (b, i))
    let y₁ : Fin 1 → ℝ := fun i ↦ v (Sum.inr (Sum.inl i))
    let y₂ : Fin 1 → ℝ := fun i ↦ v (Sum.inr (Sum.inr i))
    have hv_eq : v = Sum.elim (fun p : IdxThm2 1 ↦ x p.1 p.2) (Sum.elim y₁ y₂) := by
      ext (⟨b, i⟩ | (i | i)) <;> rfl
    rw [hv_eq, thm2LMILiteral_neg_quadForm, thm2PsiATilde_quadForm, thm2PsiBTildeLiteral_mulVec,
      thm2PsiCTilde_mulVec]
    set a0 := x 0 0; set a1 := x 1 0; set a2 := x 2 0; set a3 := x 3 0
    set a4 := x 4 0; set a5 := x 5 0; set a6 := x 6 0
    set b1 := y₁ 0; set b2 := y₂ 0
    suffices hpos :
        0 < (1 / 5 : ℝ) * (a6 + 2 * a0) ^ 2 + (4 * Real.exp (-1) - 4 / 5) * a0 ^ 2 +
          4 * Real.exp (-1) * a1 ^ 2 + 2 * (a5 + a2 / 2) ^ 2 + (739 / 500 : ℝ) * a2 ^ 2 +
          4 * (b1 - a4 / 100) ^ 2 + 4 * (b2 - (2 * a3 - a4) / 40) ^ 2 +
          (1 / 125 : ℝ) * (a3 - 5 / 8 * a4) ^ 2 + (559 / 40000 : ℝ) * a4 ^ 2 by
      refine lt_of_lt_of_eq hpos ?_
      simp only [CoupledHyperbolicODE.Λ_def, he_def, sys, q₁, q₂, g, P₃, P_p, K₁, K_p, R_p, S_p,
        L_p, α, β, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        Matrix.zero_apply, Matrix.transpose_apply, Pi.add_apply, smul_eq_mul]
      dsimp only [a0, a1, a2, a3, a4, a5, a6, b1, b2]; ring
    have he := exp_neg_one_gt_third
    have ha0c : (8 / 15 : ℝ) * a0 ^ 2 ≤ (4 * Real.exp (-1) - 4 / 5) * a0 ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a0)
    have ha1c : (4 / 3 : ℝ) * a1 ^ 2 ≤ 4 * Real.exp (-1) * a1 ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a1)
    by_contra hle; push Not at hle
    let s1 := a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a4 ^ 2
    let s2 := (a6 + 2 * a0) ^ 2 + (a5 + a2 / 2) ^ 2 + (a3 - 5 / 8 * a4) ^ 2 +
      (b1 - a4 / 100) ^ 2
    let s3 := (b2 - (2 * a3 - a4) / 40) ^ 2
    have hsum : s1 + s2 + s3 ≤ 0 := by
      dsimp only [s1, s2, s3]
      linarith only [hle, ha0c, ha1c, sq_nonneg (a6 + 2 * a0), sq_nonneg a0, sq_nonneg a1,
        sq_nonneg (a5 + a2 / 2), sq_nonneg a2, sq_nonneg (b1 - a4 / 100),
        sq_nonneg (b2 - (2 * a3 - a4) / 40), sq_nonneg (a3 - 5 / 8 * a4), sq_nonneg a4]
    have hs1 : 0 ≤ s1 := by positivity
    have hs2 : 0 ≤ s2 := by positivity
    have hs3 : 0 ≤ s3 := by positivity
    have hs1_le : s1 ≤ 0 := by linarith only [hsum, hs2, hs3]
    have hs2_le : s2 ≤ 0 := by linarith only [hsum, hs1, hs3]
    have hs3_le : s3 ≤ 0 := by linarith only [hsum, hs1, hs2]
    obtain ⟨h0, h1, h2, h4⟩ := sq4_nonpos hs1_le
    obtain ⟨h6', h5', h3', hb1'⟩ := sq4_nonpos hs2_le
    have hb2' : b2 - (2 * a3 - a4) / 40 = 0 := eq_zero_of_sq_nonpos hs3_le
    have h6 : a6 = 0 := by linarith only [h6', h0]
    have h5 : a5 = 0 := by linarith only [h5', h2]
    have h3 : a3 = 0 := by linarith only [h3', h4]
    have hb1 : b1 = 0 := by linarith only [hb1', h4]
    have hb2 : b2 = 0 := by linarith only [hb2', h3, h4]
    apply hv; rw [hv_eq]
    ext (⟨b, i⟩ | (i | i)) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    · fin_cases i; fin_cases b <;> assumption
    · fin_cases i; exact hb1
    · fin_cases i; exact hb2
  · intro sysCL V
    have hmax_c : Continuous (fun s : ℝ ↦ max (s - 1) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    have hexp_c : Continuous (fun s : ℝ ↦ Real.exp (-(s - 1) / 50)) :=
      Real.continuous_exp.comp (((continuous_id.sub continuous_const).neg).div_const 50)
    have hcont_phi : Continuous cePhi := (continuous_const.mul (hmax_c.pow 3)).mul hexp_c
    have hcont_w : Continuous ceW := (continuous_const.mul (hmax_c.pow 2)).mul hexp_c
    have hcont_phi' : Continuous cePhi' :=
      (continuous_const.mul hcont_w).sub (continuous_const.mul hcont_phi)
    have hcont_phi'' : Continuous cePhi'' :=
      (continuous_const.mul (((continuous_const.mul hmax_c).sub
        (continuous_const.mul (hmax_c.pow 2))).add (continuous_const.mul (hmax_c.pow 3)))).mul
        hexp_c
    have harg_c : Continuous (fun p : ℝ × ℝ ↦ p.1 - p.2 / 4) :=
      continuous_fst.sub (continuous_snd.div_const 4)
    let tr : ClassicalTrajectory sysCL :=
      { ξ := fun t z _ ↦ 10 * cePhi (t - z / 4)
        ξ_z := fun t z _ ↦ -(5 / 2 : ℝ) * cePhi' (t - z / 4)
        ξ_zz := fun t z _ ↦ (5 / 8 : ℝ) * cePhi'' (t - z / 4)
        v := fun t _ ↦ cePhi t, η := fun _ _ ↦ 0, w := fun t _ ↦ ceW t
        ξ_cont := (continuous_pi fun _ ↦ continuous_const.mul (hcont_phi.comp harg_c)).continuousOn
        ξ_z_cont :=
          (continuous_pi fun _ ↦ continuous_const.mul (hcont_phi'.comp harg_c)).continuousOn
        ξ_zz_cont :=
          (continuous_pi fun _ ↦ continuous_const.mul (hcont_phi''.comp harg_c)).continuousOn
        v_cont := (continuous_pi fun _ ↦ hcont_phi).continuousOn
        η_cont := continuousOn_const
        hasDerivAt_ξ_z := fun t _ z _ ↦ by
          rw [hasDerivAt_pi]; intro _
          have hl : HasDerivAt (fun s : ℝ ↦ t - s / 4) (-(1 / 4 : ℝ)) z := by
            simpa using (hasDerivAt_const z t).fun_sub ((hasDerivAt_id z).div_const 4)
          refine (((hasDerivAt_cePhi (t - z / 4)).comp z hl).const_mul 10).congr_deriv ?_
          ring
        hasDerivAt_ξ_zz := fun t _ z _ ↦ by
          rw [hasDerivAt_pi]; intro _
          have hl : HasDerivAt (fun s : ℝ ↦ t - s / 4) (-(1 / 4 : ℝ)) z := by
            simpa using (hasDerivAt_const z t).fun_sub ((hasDerivAt_id z).div_const 4)
          refine (((hasDerivAt_cePhi' (t - z / 4)).comp z hl).const_mul (-(5 / 2 : ℝ))).congr_deriv
            ?_
          ring
        pde := fun t _ z _ ↦ by
          rw [hasDerivAt_pi]; intro i; fin_cases i
          have hl : HasDerivAt (fun s : ℝ ↦ s - z / 4) 1 t := by
            simpa using (hasDerivAt_id t).sub_const (z / 4)
          refine (((hasDerivAt_cePhi (t - z / 4)).comp t hl).const_mul 10).congr_deriv ?_
          simp only [CoupledHyperbolicODE.Λ_def, sysCL, thm2ClosedLoop_def, sys,
            Matrix.mulVec_diagonal, Pi.neg_apply]; ring
        pde_z := fun t _ z _ ↦ by
          rw [hasDerivAt_pi]; intro i; fin_cases i
          have hl : HasDerivAt (fun s : ℝ ↦ s - z / 4) 1 t := by
            simpa using (hasDerivAt_id t).sub_const (z / 4)
          refine (((hasDerivAt_cePhi' (t - z / 4)).comp t hl).const_mul (-(5 / 2 : ℝ))).congr_deriv
            ?_
          simp only [CoupledHyperbolicODE.Λ_def, sysCL, thm2ClosedLoop_def, sys,
            Matrix.mulVec_diagonal, Pi.neg_apply]; ring
        bc := fun t _ ↦ by
          ext i; fin_cases i
          simp [sysCL, thm2ClosedLoop_def, sys, K₁, K_p, Matrix.mulVec, dotProduct]
        ode_v := fun t _ ↦ by
          rw [hasDerivAt_pi]; intro i; fin_cases i
          refine (hasDerivAt_cePhi t).congr_deriv ?_
          simp [sysCL, thm2ClosedLoop_def, sys, cePhi', Matrix.mulVec, dotProduct]; ring
        ode_η := fun t _ ↦ by
          rw [hasDerivAt_pi]; intro i; fin_cases i
          refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
          simp [sysCL, thm2ClosedLoop_def, sys, S_p, R_p, P₃, Matrix.mulVec, dotProduct] }
    have h0_phi : ∀ s ≤ 1, cePhi s = 0 := fun s hs ↦ by
      simp [cePhi, max_eq_right (by linarith : s - 1 ≤ 0)]
    have h0_phi' : ∀ s ≤ 1, cePhi' s = 0 := fun s hs ↦ by
      simp [cePhi', ceW, cePhi, max_eq_right (by linarith : s - 1 ≤ 0)]
    refine ⟨tr, ceW_mem_admissible, ?_, ?_, rfl, ?_, ?_⟩
    · intro z hz
      exact ⟨by ext _; dsimp only [tr, Pi.zero_apply]; rw [h0_phi _ (by linarith [hz.1])]; ring,
        by ext _; dsimp only [tr, Pi.zero_apply]; rw [h0_phi' _ (by linarith [hz.1])]; ring⟩
    · ext _; dsimp only [tr, Pi.zero_apply]; exact h0_phi 0 (by norm_num)
    · rw [mem_lyapunovSublevel_iff]
      simp only [V, thm2Lyapunov_def, quadraticLyapunov_def, lyapunovV1_def, lyapunovV2_def,
        lyapunovV3_def, lyapunovV4_def, tr]
      have hI1 : ∫ z in (0 : ℝ)..1, Real.exp (-1 * z) *
          ((fun _ : Fin 1 ↦ 10 * cePhi (0 - z / 4)) ⬝ᵥ
            Matrix.diagonal (fun i ↦ (q₁ i)⁻¹) *ᵥ (fun _ ↦ 10 * cePhi (0 - z / 4))) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz
          rw [h0_phi _ (by linarith [hz.1])]; simp [dotProduct]]
        exact intervalIntegral.integral_zero
      have hI2 : ∫ z in (0 : ℝ)..1, Real.exp (-1 * z) *
          ((fun _ : Fin 1 ↦ -(5 / 2 : ℝ) * cePhi' (0 - z / 4)) ⬝ᵥ
            Matrix.diagonal (fun i ↦ (q₂ i)⁻¹) *ᵥ
              (fun _ ↦ -(5 / 2 : ℝ) * cePhi' (0 - z / 4))) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz
          rw [h0_phi' _ (by linarith [hz.1])]; simp [dotProduct]]
        exact intervalIntegral.integral_zero
      rw [hI1, hI2, h0_phi 0 (by norm_num)]; simp [dotProduct]
    · simp only [V, thm2Lyapunov_def, quadraticLyapunov_def, lyapunovV1_def, lyapunovV2_def,
        lyapunovV3_def, lyapunovV4_def]
      have hV2_nonneg : 0 ≤ ∫ z in (0 : ℝ)..1, Real.exp (-1 * z) *
          (tr.ξ_z 151 z ⬝ᵥ Matrix.diagonal (fun i ↦ (q₂ i)⁻¹) *ᵥ tr.ξ_z 151 z) :=
        intervalIntegral.integral_nonneg zero_le_one fun z _ ↦ by
          simp only [q₂, dotProduct, Matrix.mulVec_diagonal, Finset.univ_unique,
            Fin.default_eq_zero, Finset.sum_singleton, inv_one, one_mul]
          exact mul_nonneg (le_of_lt (Real.exp_pos _)) (mul_self_nonneg _)
      have hV3_nonneg : 0 ≤ tr.η 151 ⬝ᵥ P₃ *ᵥ tr.η 151 := by simp [tr, dotProduct]
      have hV4_nonneg : 0 ≤ tr.v 151 ⬝ᵥ
          (Matrix.diagonal (fun i ↦ (g i)⁻¹) * P_p * Matrix.diagonal (fun i ↦ (g i)⁻¹)) *ᵥ
            tr.v 151 := by
        simp only [g, P_p, inv_one, Matrix.diagonal_one, Matrix.mul_one, Matrix.one_mulVec,
          dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        exact mul_self_nonneg _
      have hV1_int : IntervalIntegrable (fun z : ℝ ↦ Real.exp (-1 * z) *
          (tr.ξ 151 z ⬝ᵥ Matrix.diagonal (fun i ↦ (q₁ i)⁻¹) *ᵥ tr.ξ 151 z)) volume 0 1 := by
        have hc : Continuous (fun z : ℝ ↦ 10 * cePhi (151 - z / 4)) :=
          continuous_const.mul (hcont_phi.comp (continuous_const.sub (continuous_id.div_const 4)))
        have hcont : Continuous (fun z : ℝ ↦ Real.exp (-1 * z) *
            (tr.ξ 151 z ⬝ᵥ Matrix.diagonal (fun i ↦ (q₁ i)⁻¹) *ᵥ tr.ξ 151 z)) := by
          simp only [tr, q₁, dotProduct, Matrix.mulVec_diagonal, Finset.univ_unique,
            Fin.default_eq_zero, Finset.sum_singleton, inv_one, one_mul]
          exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hc.mul hc)
        exact hcont.intervalIntegrable 0 1
      have hpt : ∀ z ∈ Set.Icc (0 : ℝ) 1, 4900 * Real.exp (-7) ≤ Real.exp (-1 * z) *
          (tr.ξ 151 z ⬝ᵥ Matrix.diagonal (fun i ↦ (q₁ i)⁻¹) *ᵥ tr.ξ 151 z) := by
        intro z hz
        simp only [tr, q₁, dotProduct, Matrix.mulVec_diagonal, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, inv_one, one_mul]
        set u := 151 - z / 4 - 1 with hu
        have hu_lo : (149 : ℝ) ≤ u := by linarith [hz.2, hu]
        have hu_cube : (3000000 : ℝ) ≤ u ^ 3 :=
          le_trans (by norm_num : (3000000 : ℝ) ≤ 149 ^ 3) (by gcongr)
        have hphi_ge : 7 * Real.exp (-3) ≤ cePhi (151 - z / 4) := by
          simp only [cePhi, ← hu, max_eq_left (by linarith : 0 ≤ u)]
          calc 7 * Real.exp (-3) ≤ ((7 / 3000000 : ℝ) * u ^ 3) * Real.exp (-3) :=
                mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
            _ ≤ ((7 / 3000000 : ℝ) * u ^ 3) * Real.exp (-u / 50) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hz.1, hu]))
                  (by positivity)
        have hsq_ge : 4900 * Real.exp (-6) ≤
            (10 * cePhi (151 - z / 4)) * (10 * cePhi (151 - z / 4)) := by
          have h := mul_le_mul (by linarith : 70 * Real.exp (-3) ≤ 10 * cePhi (151 - z / 4))
            (by linarith : 70 * Real.exp (-3) ≤ 10 * cePhi (151 - z / 4)) (by positivity)
            (by linarith [Real.exp_pos (-3)])
          have he6 : (70 * Real.exp (-3)) * (70 * Real.exp (-3)) = 4900 * Real.exp (-6) := by
            rw [show (70 * Real.exp (-3)) * (70 * Real.exp (-3)) =
              4900 * (Real.exp (-3) * Real.exp (-3)) by ring, ← Real.exp_add]; norm_num
          linarith
        calc 4900 * Real.exp (-7)
            = Real.exp (-1) * (4900 * Real.exp (-6)) := by
                rw [mul_left_comm, ← Real.exp_add]; norm_num
          _ ≤ Real.exp (-1 * z) * (4900 * Real.exp (-6)) :=
                mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (by linarith [hz.2])) (by positivity)
          _ ≤ Real.exp (-1 * z) * ((10 * cePhi (151 - z / 4)) * (10 * cePhi (151 - z / 4))) :=
                mul_le_mul_of_nonneg_left hsq_ge (le_of_lt (Real.exp_pos _))
      have hV1_ge : 4900 * Real.exp (-7) ≤ ∫ z in (0 : ℝ)..1, Real.exp (-1 * z) *
          (tr.ξ 151 z ⬝ᵥ Matrix.diagonal (fun i ↦ (q₁ i)⁻¹) *ᵥ tr.ξ 151 z) := by
        simpa using intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          hV1_int hpt
      have he7_gt : (1 : ℝ) < 4900 * Real.exp (-7) := by
        have hpow : Real.exp 1 ^ 7 < (3 : ℝ) ^ 7 :=
          pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num))
            (le_of_lt (Real.exp_pos 1)) (by norm_num)
        rw [← Real.exp_nat_mul] at hpow
        rw [Real.exp_neg, lt_mul_inv_iff₀ (Real.exp_pos 7), one_mul]
        norm_num at hpow; linarith
      linarith

/-! ### 4. Non-Vacuity Witness on a Genuine 2D Coupled System -/

/-- Non-vacuity witness for repaired Theorem 2 (`thm2_h1_iss_bcd`) on a genuine 2D coupled
hyperbolic PDE / ODE system with distinct transport speeds `Λ = diag(4, 5)`, non-diagonal
skew-symmetric reflection matrix `H = [[0, 1/4], [-1/4, 0]]`, Hurwitz diagonal filter `M = -4 I`,
and non-zero output disturbance feedthrough `D_v = (1/10) I`. All hypotheses of `thm2_h1_iss_bcd`
hold jointly, yielding `IsExpISS sysCL` and forward invariance / attractivity of `ℛ = {V ≤ 1}`. -/
theorem thm2_nonvacuous_2d :
    ∃ (sys : CoupledHyperbolicODE 2 2 2 2 2) (q₁ q₂ g : Fin 2 → ℝ)
      (P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ),
      sys.H 0 1 ≠ 0 ∧ sys.lam 0 ≠ sys.lam 1 ∧
      Matrix.IsHurwitzStable sys.M ∧ HasDiagonalFilter sys ∧ 0 < α ∧ 0 < β ∧
      (∀ i, 2 * α + β ≤ Real.exp (-1) * sys.lam i) ∧ P₃.IsHermitian ∧ P_p.PosDef ∧
      (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)).PosDef ∧
      IsExpISS (thm2ClosedLoop sys g P₃ K₁ K_p R_p S_p) := by
  let H2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 4; -(1 / 4), 0]
  let sys : CoupledHyperbolicODE 2 2 2 2 2 :=
    { lam := ![4, 5], lam_pos := fun i ↦ by fin_cases i <;> norm_num
      H := H2, B_u := 1, B_v := (1 / 10 : ℝ) • 1, M := (-4 : ℝ) • 1
      B_w := 1, D_v := (1 / 10 : ℝ) • 1, K_1 := 0, K_2 := -H2, R := (-2 : ℝ) • 1, S := 0 }
  let q₁ : Fin 2 → ℝ := fun _ ↦ 1; let q₂ : Fin 2 → ℝ := fun _ ↦ 1; let g : Fin 2 → ℝ := fun _ ↦ 1
  let P₃ : Matrix (Fin 2) (Fin 2) ℝ := 1; let P_p : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K₁ : Matrix (Fin 2) (Fin 2) ℝ := 0; let K_p : Matrix (Fin 2) (Fin 2) ℝ := -H2
  let R_p : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • 1; let S_p : Matrix (Fin 2) (Fin 2) ℝ := 0
  let L_p : Matrix (Fin 2) (Fin 2) ℝ := (1 / 20 : ℝ) • 1
  let α : ℝ := 1 / 10; let β : ℝ := 1
  have hA2 : HasDiagonalFilter sys := (hasDiagonalFilter_iff sys).mpr
    ⟨⟨fun _ ↦ -4, by ext i j; fin_cases i <;> fin_cases j <;> simp [sys]⟩,
     ⟨fun _ ↦ 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [sys]⟩,
     ⟨fun _ ↦ 1 / 10, by ext i j; fin_cases i <;> fin_cases j <;> simp [sys]⟩⟩
  have hspeed : ∀ i : Fin 2, 2 * α + β ≤ Real.exp (-1) * sys.lam i := fun i ↦ by
    have he := exp_neg_one_gt_third
    fin_cases i <;> (dsimp [sys, α, β]; linarith)
  have hLMI : (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨thm2LMI_isHermitian sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β
      Matrix.isHermitian_one, fun v hv ↦ ?_⟩
    simp only [star_trivial]
    let x : Fin 7 → Fin 2 → ℝ := fun b i ↦ v (Sum.inl (b, i))
    let y₁ : Fin 2 → ℝ := fun i ↦ v (Sum.inr (Sum.inl i))
    let y₂ : Fin 2 → ℝ := fun i ↦ v (Sum.inr (Sum.inr i))
    have hv_eq : v = Sum.elim (fun p : IdxThm2 2 ↦ x p.1 p.2) (Sum.elim y₁ y₂) := by
      ext (⟨b, i⟩ | (i | i)) <;> rfl
    rw [hv_eq, thm2LMI_neg_quadForm, thm2PsiATilde_quadForm, thm2PsiBTilde_mulVec,
      thm2PsiCTilde_mulVec]
    set a0 := x 0 0; set b0 := x 0 1; set a1 := x 1 0; set b1 := x 1 1
    set a2 := x 2 0; set b2 := x 2 1; set a3 := x 3 0; set b3 := x 3 1
    set a4 := x 4 0; set b4 := x 4 1; set a5 := x 5 0; set b5 := x 5 1
    set a6 := x 6 0; set b6 := x 6 1
    set c1 := y₁ 0; set d1 := y₁ 1; set c2 := y₂ 0; set d2 := y₂ 1
    set w0 : ℝ := 5 / 4 * b0 + 2 / 5 * a3 - 1 / 10 * a4 + 1 / 4 * b6
    set w1 : ℝ := -a0 + 2 / 5 * b3 - 1 / 10 * b4 - 1 / 4 * a6
    suffices hpos :
        0 < 4 * Real.exp (-1) * a1 ^ 2 + 5 * Real.exp (-1) * b1 ^ 2 +
          2 * (a5 + a2) ^ 2 + (4 / 5 : ℝ) * a2 ^ 2 + 2 * (b5 + b2) ^ 2 + (4 / 5 : ℝ) * b2 ^ 2 +
          4 * (c1 - (1 / 10 * a3 - 1 / 40 * b3)) ^ 2 + 5 * (d1 - (1 / 40 * a3 + 1 / 10 * b3)) ^ 2 +
          4 * (c2 - w0 / 4) ^ 2 + 5 * (d2 - w1 / 5) ^ 2 +
          (4 * Real.exp (-1) * a0 ^ 2 + 5 * Real.exp (-1) * b0 ^ 2 +
            34 / 5 * (a3 ^ 2 + b3 ^ 2) + (a4 ^ 2 + b4 ^ 2) + 1 / 10 * (a6 ^ 2 + b6 ^ 2) -
            2 * a3 * a4 - 2 * b3 * b4 + 2 / 5 * a0 * a6 + 1 / 2 * b0 * b6 +
            1 / 25 * a3 * a6 + 1 / 25 * b3 * b6 - 1 / 100 * a4 * a6 - 1 / 100 * b4 * b6 -
            4 * (1 / 10 * a3 - 1 / 40 * b3) ^ 2 - 5 * (1 / 40 * a3 + 1 / 10 * b3) ^ 2 -
            w0 ^ 2 / 4 - w1 ^ 2 / 5) by
      refine lt_of_lt_of_eq hpos ?_
      simp only [sys, q₁, q₂, g, P₃, P_p, K₁, K_p, R_p, S_p, L_p, α, β, Matrix.diagonal_one,
        Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.transpose_zero, Matrix.zero_mulVec,
        dotProduct_zero, add_neg_cancel, add_zero, zero_add, mul_zero, neg_zero]
      simp only [CoupledHyperbolicODE.Λ_def, he_def, H2, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.add_apply, smul_eq_mul, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      dsimp only [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, c1, d1, c2, d2, w0, w1]
      ring
    have he := exp_neg_one_gt_third
    have ha0e : 4 / 3 * a0 ^ 2 ≤ 4 * Real.exp (-1) * a0 ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a0)
    have hb0e : 5 / 3 * b0 ^ 2 ≤ 5 * Real.exp (-1) * b0 ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg b0)
    have ha1e : 4 / 3 * a1 ^ 2 ≤ 4 * Real.exp (-1) * a1 ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a1)
    have hb1e : 5 / 3 * b1 ^ 2 ≤ 5 * Real.exp (-1) * b1 ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg b1)
    have hw0_le : w0 ^ 2 / 4 ≤ 75 / 128 * b0 ^ 2 + 15 / 64 * b0 * b6 + 3 / 128 * b6 ^ 2 +
        6 / 25 * a3 ^ 2 + 3 / 200 * a4 ^ 2 := by
      have h1 := add_sq_le_3_2 (5 / 4 * b0 + 1 / 4 * b6) (2 / 5 * a3 - 1 / 10 * a4)
      have h2 := sub_sq_le_two (2 / 5 * a3) (1 / 10 * a4)
      have h3 : (5 / 4 * b0 + 1 / 4 * b6 + (2 / 5 * a3 - 1 / 10 * a4)) = w0 := by
        dsimp only [w0]; ring
      have h4 : (5 / 4 * b0 + 1 / 4 * b6) ^ 2 =
          25 / 16 * b0 ^ 2 + 5 / 8 * b0 * b6 + 1 / 16 * b6 ^ 2 := by ring
      have h5 : (2 / 5 * a3) ^ 2 + (1 / 10 * a4) ^ 2 = 4 / 25 * a3 ^ 2 + 1 / 100 * a4 ^ 2 := by ring
      rw [h3] at h1; linarith
    have hw1_le : w1 ^ 2 / 5 ≤ 3 / 10 * a0 ^ 2 + 3 / 20 * a0 * a6 + 3 / 160 * a6 ^ 2 +
        24 / 125 * b3 ^ 2 + 3 / 250 * b4 ^ 2 := by
      have h1 := add_sq_le_3_2 (-(a0 + 1 / 4 * a6)) (2 / 5 * b3 - 1 / 10 * b4)
      have h2 := sub_sq_le_two (2 / 5 * b3) (1 / 10 * b4)
      have h3 : -(a0 + 1 / 4 * a6) + (2 / 5 * b3 - 1 / 10 * b4) = w1 := by dsimp only [w1]; ring
      have h4 : (-(a0 + 1 / 4 * a6)) ^ 2 = a0 ^ 2 + 1 / 2 * a0 * a6 + 1 / 16 * a6 ^ 2 := by ring
      have h5 : (2 / 5 * b3) ^ 2 + (1 / 10 * b4) ^ 2 = 4 / 25 * b3 ^ 2 + 1 / 100 * b4 ^ 2 := by ring
      rw [h3] at h1; linarith
    have hc1_le : 4 * (1 / 10 * a3 - 1 / 40 * b3) ^ 2 + 5 * (1 / 40 * a3 + 1 / 10 * b3) ^ 2 ≤
        1 / 10 * (a3 ^ 2 + b3 ^ 2) := by
      have hex : 4 * (1 / 10 * a3 - 1 / 40 * b3) ^ 2 + 5 * (1 / 40 * a3 + 1 / 10 * b3) ^ 2 =
          69 / 1600 * a3 ^ 2 + 1 / 200 * a3 * b3 + 84 / 1600 * b3 ^ 2 := by ring
      have hcr := two_mul_le_sq (a := a3) (b := b3) (c := 1) one_pos
      linarith [sq_nonneg a3, sq_nonneg b3]
    have hm1 := two_mul_le_sq (a := a3) (b := a4) (c := 2) (by norm_num)
    have hm2 := two_mul_le_sq (a := b3) (b := b4) (c := 2) (by norm_num)
    have hm3 := two_mul_le_sq (a := a0) (b := -a6) (c := 6) (by norm_num)
    have hm4 := two_mul_le_sq (a := b0) (b := -b6) (c := 128 / 17) (by norm_num)
    have hm5 := two_mul_le_sq (a := a3) (b := -a6) (c := 25) (by norm_num)
    have hm6 := two_mul_le_sq (a := b3) (b := -b6) (c := 25) (by norm_num)
    have hm7 := two_mul_le_sq (a := a4) (b := a6) (c := 20) (by norm_num)
    have hm8 := two_mul_le_sq (a := b4) (b := b6) (c := 20) (by norm_num)
    norm_num at hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8
    have hrem : (1 / 20 : ℝ) * (a0 ^ 2 + b0 ^ 2 + a3 ^ 2 + b3 ^ 2 + a4 ^ 2 + b4 ^ 2 +
        a6 ^ 2 + b6 ^ 2) ≤
        4 * Real.exp (-1) * a0 ^ 2 + 5 * Real.exp (-1) * b0 ^ 2 +
        34 / 5 * (a3 ^ 2 + b3 ^ 2) + (a4 ^ 2 + b4 ^ 2) + 1 / 10 * (a6 ^ 2 + b6 ^ 2) -
        2 * a3 * a4 - 2 * b3 * b4 + 2 / 5 * a0 * a6 + 1 / 2 * b0 * b6 +
        1 / 25 * a3 * a6 + 1 / 25 * b3 * b6 - 1 / 100 * a4 * a6 - 1 / 100 * b4 * b6 -
        4 * (1 / 10 * a3 - 1 / 40 * b3) ^ 2 - 5 * (1 / 40 * a3 + 1 / 10 * b3) ^ 2 -
        w0 ^ 2 / 4 - w1 ^ 2 / 5 := by
      linarith only [ha0e, hb0e, hw0_le, hw1_le, hc1_le, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8,
        sq_nonneg a0, sq_nonneg b0, sq_nonneg a3, sq_nonneg b3, sq_nonneg a4, sq_nonneg b4,
        sq_nonneg a6, sq_nonneg b6]
    by_contra hle; push Not at hle
    let s1 := a0 ^ 2 + b0 ^ 2 + a1 ^ 2 + b1 ^ 2
    let s2 := a2 ^ 2 + b2 ^ 2 + a3 ^ 2 + b3 ^ 2
    let s3 := a4 ^ 2 + b4 ^ 2 + a6 ^ 2 + b6 ^ 2
    let s4 := (a5 + a2) ^ 2 + (b5 + b2) ^ 2 +
      (c1 - (1 / 10 * a3 - 1 / 40 * b3)) ^ 2 + (d1 - (1 / 40 * a3 + 1 / 10 * b3)) ^ 2
    let s5 := (c2 - w0 / 4) ^ 2 + (d2 - w1 / 5) ^ 2
    have hsum : s1 + s2 + s3 + s4 + s5 ≤ 0 := by
      dsimp only [s1, s2, s3, s4, s5]
      linarith only [hle, hrem, ha1e, hb1e, sq_nonneg a1, sq_nonneg b1, sq_nonneg a2, sq_nonneg b2,
        sq_nonneg (a5 + a2), sq_nonneg (b5 + b2), sq_nonneg (c1 - (1 / 10 * a3 - 1 / 40 * b3)),
        sq_nonneg (d1 - (1 / 40 * a3 + 1 / 10 * b3)), sq_nonneg (c2 - w0 / 4),
        sq_nonneg (d2 - w1 / 5)]
    have hs1 : 0 ≤ s1 := by positivity
    have hs2 : 0 ≤ s2 := by positivity
    have hs3 : 0 ≤ s3 := by positivity
    have hs4 : 0 ≤ s4 := by positivity
    have hs5 : 0 ≤ s5 := by positivity
    have hs1_le : s1 ≤ 0 := by linarith only [hsum, hs2, hs3, hs4, hs5]
    have hs2_le : s2 ≤ 0 := by linarith only [hsum, hs1, hs3, hs4, hs5]
    have hs3_le : s3 ≤ 0 := by linarith only [hsum, hs1, hs2, hs4, hs5]
    have hs4_le : s4 ≤ 0 := by linarith only [hsum, hs1, hs2, hs3, hs5]
    have hs5_le : s5 ≤ 0 := by linarith only [hsum, hs1, hs2, hs3, hs4]
    obtain ⟨ha0, hb0, ha1, hb1⟩ := sq4_nonpos hs1_le
    obtain ⟨ha2, hb2, ha3, hb3⟩ := sq4_nonpos hs2_le
    obtain ⟨ha4, hb4, ha6, hb6⟩ := sq4_nonpos hs3_le
    obtain ⟨ha5', hb5', hc1', hd1'⟩ := sq4_nonpos hs4_le
    obtain ⟨hc2', hd2'⟩ := sq2_nonpos hs5_le
    have hw0z : w0 = 0 := by dsimp only [w0]; linarith only [hb0, ha3, ha4, hb6]
    have hw1z : w1 = 0 := by dsimp only [w1]; linarith only [ha0, hb3, hb4, ha6]
    have ha5 : a5 = 0 := by linarith only [ha5', ha2]
    have hb5 : b5 = 0 := by linarith only [hb5', hb2]
    have hc1 : c1 = 0 := by linarith only [hc1', ha3, hb3]
    have hd1 : d1 = 0 := by linarith only [hd1', ha3, hb3]
    have hc2 : c2 = 0 := by linarith only [hc2', hw0z]
    have hd2 : d2 = 0 := by linarith only [hd2', hw1z]
    apply hv; rw [hv_eq]
    ext (⟨b, i⟩ | (i | i)) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    · fin_cases b <;> fin_cases i <;> assumption
    · fin_cases i <;> assumption
    · fin_cases i <;> assumption
  have hiss := (thm2_h1_iss_bcd hA2 (by norm_num : (0 : ℝ) < α) (by norm_num : (0 : ℝ) < β)
    hspeed Matrix.PosDef.one hLMI).2.1
  refine ⟨sys, q₁, q₂, g, P₃, P_p, K₁, K_p, R_p, S_p, L_p, α, β,
    by simp [sys, H2], by simp [sys], ?_, hA2, by norm_num, by norm_num, hspeed,
    Matrix.isHermitian_one, Matrix.PosDef.one, hLMI, hiss⟩
  have hMd : sys.M = Matrix.diagonal (fun _ ↦ (-4 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sys]
  rw [hMd]; exact isHurwitz_diagonal (fun _ ↦ by norm_num)

end Papers.arxiv_2607_22881

