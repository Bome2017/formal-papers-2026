module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Gonzalez, "Commutative
   Factorization of Nonlinear Second-Order Differential Equations: Theory and Applications",
   arXiv:2609.06932 (v1), https://arxiv.org/abs/2609.06932. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06932.Defs
public import Papers.arxiv_2609_06932.CommutativeFactorization
public import Papers.arxiv_2609_06932.RiccatiBernoulliBacklund
public import Papers.arxiv_2609_06932.STOBEquation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exact Solutions and Bäcklund Step for the STOB Equation (`arXiv:2609.06932v1`, Section 4.1)

Formalizes traveling-wave solutions (`eq25`–`eq27`), Bäcklund step (`eq28`–`eq29`), and Figure 1
of Section 4.1 in Gabriel Gonzalez, *"Commutative Factorization of Nonlinear
Second-Order Differential Equations: Theory and Applications"* (`arXiv:2609.06932v1`, 2026)
under standard Lean axioms, with errata counterexamples and repairs for `eq27a` and Figure 1.
-/

public section

namespace Papers.arxiv_2609_06932

open Filter Topology

/-! ### 1. Shared Sturm-Pair Bridge, Derivative Helpers, and Riccati Seeds -/

private lemma hasDerivAt_exp_mul (a b z : ℝ) : HasDerivAt (fun s ↦ Real.exp (a * (s + b)))
    (a * Real.exp (a * (z + b))) z := ((Real.hasDerivAt_exp _).comp z
  (by simpa using ((hasDerivAt_id z).add_const b).const_mul a)).congr_deriv (by ring)
private lemma hasDerivAt_sin_mul (r z : ℝ) : HasDerivAt (fun s ↦ Real.sin (r * s))
    (r * Real.cos (r * z)) z := ((Real.hasDerivAt_sin _).comp z
  (by simpa using (hasDerivAt_id z).const_mul r)).congr_deriv (by ring)
private lemma hasDerivAt_cos_mul (r z : ℝ) : HasDerivAt (fun s ↦ Real.cos (r * s))
    (-r * Real.sin (r * z)) z := ((Real.hasDerivAt_cos _).comp z
  (by simpa using (hasDerivAt_id z).const_mul r)).congr_deriv (by ring)
private lemma hasDerivAt_sinh_mul (r z : ℝ) : HasDerivAt (fun s ↦ Real.sinh (r * s))
    (r * Real.cosh (r * z)) z := ((Real.hasDerivAt_sinh _).comp z
  (by simpa using (hasDerivAt_id z).const_mul r)).congr_deriv (by ring)
private lemma hasDerivAt_cosh_mul (r z : ℝ) : HasDerivAt (fun s ↦ Real.cosh (r * s))
    (r * Real.sinh (r * z)) z := ((Real.hasDerivAt_cosh _).comp z
  (by simpa using (hasDerivAt_id z).const_mul r)).congr_deriv (by ring)
private lemma hasDerivAt_sinh_add (r δ z : ℝ) : HasDerivAt (fun s ↦ Real.sinh (r * (δ + s)))
    (r * Real.cosh (r * (δ + z))) z := ((Real.hasDerivAt_sinh _).comp z
  (by simpa using ((hasDerivAt_id z).const_add δ).const_mul r)).congr_deriv (by ring)
private lemma hasDerivAt_cosh_add (r δ z : ℝ) : HasDerivAt (fun s ↦ Real.cosh (r * (δ + s)))
    (r * Real.sinh (r * (δ + z))) z := ((Real.hasDerivAt_cosh _).comp z
  (by simpa using ((hasDerivAt_id z).const_add δ).const_mul r)).congr_deriv (by ring)

private lemma hasDerivAt_stob_sturm_den {α β C₀ lam δ₀ sgn : ℝ} {F G D : ℝ → ℝ}
    (hα : α ≠ 0) (hF : ∀ z, HasDerivAt F (G z) z) (hG : ∀ z, HasDerivAt G (C₀ * F z) z)
    (hD_eq : ∀ z, D z = sgn * (4 * α ^ 2 * (G z + β / (2 * α) * F z) +
      lam * (4 * α ^ 2 * C₀ - β ^ 2) * Real.exp (β / (2 * α) * (z + δ₀)))) (z : ℝ) :
    HasDerivAt D (β / (2 * α) * D z + sgn * (4 * α ^ 2 * C₀ - β ^ 2) * F z) z := by
  have h1 := ((hG z).fun_add ((hF z).const_mul (β / (2 * α)))).const_mul (4 * α ^ 2)
  have h2 := (hasDerivAt_exp_mul (β / (2 * α)) δ₀ z).const_mul (lam * (4 * α ^ 2 * C₀ - β ^ 2))
  refine (((h1.fun_add h2).const_mul sgn).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hD_eq)).congr_deriv ?_
  rw [hD_eq z]; field_simp [hα]; ring

private lemma isOpen_ne_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z) :
    IsOpen {z : ℝ | f z ≠ 0} :=
  isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun z ↦ (hf z).continuousAt)

private theorem stob_of_sturm_pair (S S_ric : Set ℝ) {α β v C₀ lam δ₀ sgn : ℝ}
    {F G D w U : ℝ → ℝ} (hα : α ≠ 0) (hv : (β / (2 * α)) ^ 2 + v / α = C₀) (hS : IsOpen S)
    (hsub : S_ric ⊆ S) (hS_ric : IsOpen S_ric)
    (hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) w S_ric)
    (hw_eq : ∀ z ∈ S_ric, w z * F z = G z) (hF : ∀ z, HasDerivAt F (G z) z)
    (hG : ∀ z, HasDerivAt G (C₀ * F z) z)
    (hD_eq : ∀ z, D z = sgn * (4 * α ^ 2 * (G z + β / (2 * α) * F z) +
      lam * (4 * α ^ 2 * C₀ - β ^ 2) * Real.exp (β / (2 * α) * (z + δ₀))))
    (hD_ne : ∀ z ∈ S, D z ≠ 0)
    (hU_eq : ∀ z ∈ S, U z = sgn * (4 * α ^ 2 * C₀ - β ^ 2) * F z / D z) :
    (∀ z ∈ S_ric, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S_ric z) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 S U ∧ ODE.IsLienardSolOn
        (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U ∧
      IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) := by
  let c := sgn * (4 * α ^ 2 * C₀ - β ^ 2); have hD_der := hasDerivAt_stob_sturm_den hα hF hG hD_eq
  have hq := stob_of_quotient_eq24c hα hS_ric (w := w) (N := fun z ↦ c * F z)
    (N' := fun z ↦ c * G z) (D := D) (D' := fun z ↦ β / (2 * α) * D z + c * F z) (U := U)
    (hv ▸ hw) (fun z hz ↦ hU_eq z (hsub hz)) (fun z hz ↦ hD_ne z (hsub hz))
    (fun z _ ↦ ((hF z).const_mul c).hasDerivWithinAt) (fun z _ ↦ (hD_der z).hasDerivWithinAt)
    fun z hz ↦ by rw [← hw_eq z hz]; ring
  let U' : ℝ → ℝ := fun z ↦ (c * G z * D z - c * F z * (β / (2 * α) * D z + c * F z)) / D z ^ 2
  have hext : IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 S U := by
    rw [isExtendedFactoredODEOn_iff]
    refine ⟨U', fun z hz ↦ (((hF z).const_mul c).hasDerivWithinAt.fun_div
      (hD_der z).hasDerivWithinAt (hD_ne z hz)).congr hU_eq (hU_eq z hz), fun z hz ↦
      ⟨Or.inl rfl, ?_⟩⟩
    have hPhi : ∀ s ∈ S, U' s - (-U s - β / (2 * α) + 0) * U s = c * G s / D s := fun s hs ↦ by
      dsimp only [U']; rw [hU_eq s hs]; have hDs := hD_ne s hs; field_simp [hDs]; ring
    refine ((((hG z).const_mul c).hasDerivWithinAt (s := S)).fun_div
      (hD_der z).hasDerivWithinAt (hD_ne z hz)).congr hPhi (hPhi z hz) |>.congr_deriv ?_
    rw [hPhi z hz, hU_eq z hz]; have hDz := hD_ne z hz; field_simp [hα, hDz]; ring
  have hlien := (stob_eq24b_iff_eq23 α β v S U).mp (hv ▸ hext)
  exact ⟨hq.1, hext, hlien, isSTOBSolOn_travelingWave_of_isLienardSolOn hα hS hlien⟩

private theorem stob_of_sturm_std {α β v C₀ lam : ℝ} {F G D w U : ℝ → ℝ} (S_ric : Set ℝ)
    (hα : α ≠ 0) (hv : (β / (2 * α)) ^ 2 + v / α = C₀) (hF : ∀ z, HasDerivAt F (G z) z)
    (hG : ∀ z, HasDerivAt G (C₀ * F z) z) (hD_def : ∀ z, D z = -lam * (β ^ 2 - 4 * α ^ 2 * C₀) *
      Real.exp (β * z / (2 * α)) + 4 * α ^ 2 * G z + 2 * α * β * F z)
    (hU_def : ∀ z, U z = ((4 * α ^ 2 * C₀ - β ^ 2) * F z) / D z)
    (hS_ric : IsOpen {z : ℝ | D z ≠ 0} → IsOpen S_ric) (hsub : S_ric ⊆ {z : ℝ | D z ≠ 0})
    (hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) w S_ric)
    (hw_eq : ∀ z ∈ S_ric, w z * F z = G z) : IsOpen {z : ℝ | D z ≠ 0} ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 {z : ℝ | D z ≠ 0} U ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α))
        {z : ℝ | D z ≠ 0} U ∧ IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ {z : ℝ | D z ≠ 0}}
        (fun p ↦ U (p.1 - v * p.2)) ∧
      (∀ z ∈ S_ric, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S_ric z) := by
  have hD_eq : ∀ z, D z = 1 * (4 * α ^ 2 * (G z + β / (2 * α) * F z) + lam * (4 * α ^ 2 * C₀ -
      β ^ 2) * Real.exp (β / (2 * α) * (z + 0))) := fun z ↦ by
    rw [hD_def z, show β * z / (2 * α) = β / (2 * α) * (z + 0) by ring]; field_simp [hα]; ring
  have hS_open : IsOpen {z : ℝ | D z ≠ 0} :=
    isOpen_ne_of_hasDerivAt (hasDerivAt_stob_sturm_den hα hF hG hD_eq)
  have h := stob_of_sturm_pair {z : ℝ | D z ≠ 0} S_ric (lam := lam) (D := D) (U := U) (δ₀ := 0)
    (sgn := 1) hα hv hS_open hsub (hS_ric hS_open) hw hw_eq hF hG hD_eq (fun _ hz ↦ hz)
    fun z _ ↦ by rw [hU_def z]; ring
  exact ⟨hS_open, h.2.1, h.2.2.1, h.2.2.2, h.1⟩

private lemma riccati_seed_congr {C₀ : ℝ} {w v : ℝ → ℝ} {S T : Set ℝ}
    (hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ 0 - 2 * (0 : ℝ)) (fun _ ↦ (0 : ℝ) - 1) w T)
    (hST : S ⊆ T) (hwv : Set.EqOn w v S) : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) v S :=
  (hw.mono hST).congr (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) hwv
private lemma sqrt_neg4 (C₀ : ℝ) : Real.sqrt (4 * (0 - 1 : ℝ) * C₀ - (0 - 2 * 0) ^ 2) =
    2 * Real.sqrt (-C₀) := by rw [show 4 * (0 - 1 : ℝ) * C₀ - (0 - 2 * 0) ^ 2 = 2 ^ 2 * (-C₀) by
  ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
private lemma sqrt_pos4 (C₀ : ℝ) : Real.sqrt ((0 - 2 * (0 : ℝ)) ^ 2 - 4 * (0 - 1) * C₀) =
    2 * Real.sqrt C₀ := by rw [show (0 - 2 * (0 : ℝ)) ^ 2 - 4 * (0 - 1) * C₀ = 2 ^ 2 * C₀ by ring,
  Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
private lemma riccati_case1_tan {C₀ : ℝ} (hC₀ : C₀ < 0) : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0
    (fun _ ↦ -1) (fun z ↦ -Real.sqrt (-C₀) * Real.tan (Real.sqrt (-C₀) * z))
    {z : ℝ | Real.cos (Real.sqrt (-C₀) * z) ≠ 0} :=
  riccati_seed_congr (isRiccatiSolOn_case1_tan C₀ 0 0 0 0 (by norm_num) (by linarith))
    (fun _ hz ↦ by simpa only [Set.mem_ofPred_eq, add_zero, sqrt_neg4,
      mul_div_cancel_left₀ (Real.sqrt (-C₀)) two_ne_zero] using hz)
    fun _ _ ↦ by rw [add_zero, sqrt_neg4, mul_div_cancel_left₀ _ two_ne_zero]; ring
private lemma riccati_case1_cot {C₀ : ℝ} (hC₀ : C₀ < 0) : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0
    (fun _ ↦ -1) (fun z ↦ Real.sqrt (-C₀) * (Real.cos (Real.sqrt (-C₀) * z) /
      Real.sin (Real.sqrt (-C₀) * z))) {z : ℝ | Real.sin (Real.sqrt (-C₀) * z) ≠ 0} :=
  riccati_seed_congr (isRiccatiSolOn_case1_cot C₀ 0 0 0 0 (by norm_num) (by linarith))
    (fun _ hz ↦ by simpa only [Set.mem_ofPred_eq, add_zero, sqrt_neg4,
      mul_div_cancel_left₀ (Real.sqrt (-C₀)) two_ne_zero] using hz)
    fun _ _ ↦ by rw [add_zero, sqrt_neg4, mul_div_cancel_left₀ _ two_ne_zero]; ring
private lemma riccati_case2_tanh {C₀ : ℝ} (hC₀ : 0 < C₀) : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0
    (fun _ ↦ -1) (fun z ↦ Real.sqrt C₀ * Real.tanh (Real.sqrt C₀ * z)) Set.univ :=
  riccati_seed_congr ((isRiccatiSol_case2_tanh C₀ 0 0 0 0 (by norm_num)
    (by linarith)).isRiccatiSolOn Set.univ) Set.Subset.rfl
    fun _ _ ↦ by rw [add_zero, sqrt_pos4, mul_div_cancel_left₀ _ two_ne_zero]; ring
private lemma riccati_case2_coth {C₀ : ℝ} (δ : ℝ) (hC₀ : 0 < C₀) : ODE.IsRiccatiSolOn (fun _ ↦ C₀)
    0 (fun _ ↦ -1) (fun z ↦ Real.sqrt C₀ * (Real.cosh (Real.sqrt C₀ * (z + δ)) /
      Real.sinh (Real.sqrt C₀ * (z + δ)))) {z : ℝ | z + δ ≠ 0} :=
  riccati_seed_congr (isRiccatiSolOn_case2_coth C₀ 0 0 0 δ (by norm_num) (by linarith))
    Set.Subset.rfl fun _ _ ↦ by rw [sqrt_pos4, mul_div_cancel_left₀ _ two_ne_zero]; ring

/-! ### 2. Case 1: Trigonometric Traveling-Wave Families (`-4 * C₀ > 0`, `eq25`, `eq25m`) -/

/-- Case 1 (`-4 * C₀ > 0`) tangent traveling-wave solution (`eq25`) of the STOB equation. -/
noncomputable def stobCase1Tan (α β C₀ lam z : ℝ) : ℝ := (4 * α ^ 2 * C₀ - β ^ 2) /
  (2 * α * (β - 2 * α * Real.sqrt (-C₀) * Real.tan (Real.sqrt (-C₀) * z)) - lam *
    (β ^ 2 - 4 * α ^ 2 * C₀) * (Real.cos (Real.sqrt (-C₀) * z))⁻¹ * Real.exp (β * z / (2 * α)))
/-- Defining equality for `stobCase1Tan`. -/
theorem stobCase1Tan_def (α β C₀ lam : ℝ) : stobCase1Tan α β C₀ lam = fun z ↦ (4 * α ^ 2 * C₀ -
    β ^ 2) / (2 * α * (β - 2 * α * Real.sqrt (-C₀) * Real.tan (Real.sqrt (-C₀) * z)) - lam *
      (β ^ 2 - 4 * α ^ 2 * C₀) * (Real.cos (Real.sqrt (-C₀) * z))⁻¹ * Real.exp (β * z / (2 * α)))
    := by rfl
/-- Pointwise evaluation formula for `stobCase1Tan`. -/
@[simp, grind =] theorem stobCase1Tan_apply (α β C₀ lam z : ℝ) : stobCase1Tan α β C₀ lam z =
    (4 * α ^ 2 * C₀ - β ^ 2) / (2 * α * (β - 2 * α * Real.sqrt (-C₀) * Real.tan (Real.sqrt
      (-C₀) * z)) - lam * (β ^ 2 - 4 * α ^ 2 * C₀) * (Real.cos (Real.sqrt (-C₀) * z))⁻¹ *
      Real.exp (β * z / (2 * α))) := by rfl

/-- Case 1 (`eq25`): `stobCase1Tan` solves `eq24c`, `eq24b`, `eq23`, and `IsSTOBSolOn`. -/
theorem stobCase1Tan_sol {α β v C₀ lam : ℝ}
    (hα : α ≠ 0) (hC₀ : C₀ < 0) (hv : (β / (2 * α)) ^ 2 + v / α = C₀) :
    let r := Real.sqrt (-C₀)
    let S : Set ℝ := {z : ℝ | Real.cos (r * z) ≠ 0 ∧ 2 * α * (β - 2 * α * r * Real.tan (r * z)) -
      lam * (β ^ 2 - 4 * α ^ 2 * C₀) * (Real.cos (r * z))⁻¹ * Real.exp (β * z / (2 * α)) ≠ 0}
    let w : ℝ → ℝ := fun z ↦ -r * Real.tan (r * z); let U := stobCase1Tan α β C₀ lam
    IsOpen S ∧ (∀ z ∈ S, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S z) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 S U ∧ ODE.IsLienardSolOn
        (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U ∧
      IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) := by
  intro r S w U; have hr_sq : r ^ 2 = -C₀ := Real.sq_sqrt (neg_pos.mpr hC₀).le
  let F : ℝ → ℝ := fun z ↦ Real.cos (r * z); let G : ℝ → ℝ := fun z ↦ -r * Real.sin (r * z)
  let D : ℝ → ℝ := fun z ↦ 1 * (4 * α ^ 2 * (G z + β / (2 * α) * F z) + lam * (4 * α ^ 2 * C₀ -
    β ^ 2) * Real.exp (β / (2 * α) * (z + 0)))
  have hF := hasDerivAt_cos_mul r
  have hG : ∀ z, HasDerivAt G (C₀ * F z) z := fun z ↦ ((hasDerivAt_sin_mul r z).const_mul
    (-r)).congr_deriv (by dsimp only [F]; linear_combination -Real.cos (r * z) * hr_sq)
  have hmul : ∀ z, Real.cos (r * z) ≠ 0 → (2 * α * (β - 2 * α * r * Real.tan (r * z)) - lam *
      (β ^ 2 - 4 * α ^ 2 * C₀) * (Real.cos (r * z))⁻¹ * Real.exp (β * z / (2 * α))) *
      Real.cos (r * z) = D z := fun z hc ↦ by
    dsimp only [r, D, F, G] at hc ⊢; rw [Real.tan_eq_sin_div_cos,
      show β * z / (2 * α) = β / (2 * α) * (z + 0) by ring]; field_simp [hα, hc]; ring
  have hS_eq : S = {z : ℝ | Real.cos (r * z) ≠ 0 ∧ D z ≠ 0} := by
    ext z; simp only [S, Set.mem_ofPred_eq]; exact and_congr_right fun hc ↦
      ⟨fun h ↦ hmul z hc ▸ mul_ne_zero h hc, fun h h0 ↦ h (by rw [← hmul z hc, h0, zero_mul])⟩
  have hS_open : IsOpen S := hS_eq ▸ (isOpen_ne.preimage (by fun_prop)).inter
    (isOpen_ne_of_hasDerivAt (hasDerivAt_stob_sturm_den hα hF hG fun _ ↦ rfl))
  exact ⟨hS_open, stob_of_sturm_pair S S (lam := lam) (D := D) (U := U) (δ₀ := 0) (sgn := 1) hα
    hv hS_open Set.Subset.rfl hS_open ((riccati_case1_tan hC₀).mono fun _ hz ↦ hz.1)
    (fun z hz ↦ by
      have hc : Real.cos (Real.sqrt (-C₀) * z) ≠ 0 := hz.1
      dsimp only [r, w, F, G]; rw [Real.tan_eq_sin_div_cos]; field_simp [hc])
    hF hG (fun _ ↦ rfl) (fun z hz ↦ (hS_eq ▸ hz).2) fun z hz ↦ by
      have hc : Real.cos (r * z) ≠ 0 := hz.1
      dsimp only [U, F]; rw [stobCase1Tan_apply, ← mul_div_mul_right _ _ hc, hmul z hc, one_mul]⟩

/-- Nonempty open-domain witness for `stobCase1Tan` (`α = 1, β = 0, v = -1, lam = 1` at `0`). -/
theorem stobCase1Tan_witness :
    let S : Set ℝ := {z : ℝ | Real.cos (Real.sqrt 1 * z) ≠ 0 ∧
      2 * 1 * (0 - 2 * 1 * Real.sqrt 1 * Real.tan (Real.sqrt 1 * z)) - 1 * (0 ^ 2 - 4 * 1 ^ 2 *
        (-1)) * (Real.cos (Real.sqrt 1 * z))⁻¹ * Real.exp (0 * z / (2 * 1)) ≠ 0}
    (0 : ℝ) ∈ S ∧ stobCase1Tan 1 0 (-1) 1 0 = 1 ∧ IsOpen S ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + 0 / 1)
        (fun u₀ ↦ u₀ * (u₀ ^ 2 + 0 / 1 * u₀ - (-1) / 1)) S (stobCase1Tan 1 0 (-1) 1) := by
  have hsol := stobCase1Tan_sol (α := 1) (β := 0) (v := -1) (C₀ := -1) (lam := 1)
    one_ne_zero (by norm_num) (by norm_num)
  simp only [neg_neg] at hsol
  exact ⟨by simp [Set.mem_ofPred_eq], by simp [stobCase1Tan_apply], hsol.1, hsol.2.2.2.1⟩

/-- Case 1 (`-4 * C₀ > 0`) sine traveling-wave solution (`eq25m`) of the STOB equation. -/
noncomputable def stobCase1Sin (α β C₀ lam z : ℝ) : ℝ :=
  ((4 * α ^ 2 * C₀ - β ^ 2) * Real.sin (Real.sqrt (-C₀) * z)) / (-lam * (β ^ 2 - 4 * α ^ 2 * C₀) *
    Real.exp (β * z / (2 * α)) + 4 * α ^ 2 * Real.sqrt (-C₀) * Real.cos (Real.sqrt (-C₀) * z) +
    2 * α * β * Real.sin (Real.sqrt (-C₀) * z))
/-- Defining equality for `stobCase1Sin`. -/
theorem stobCase1Sin_def (α β C₀ lam : ℝ) : stobCase1Sin α β C₀ lam = fun z ↦ ((4 * α ^ 2 * C₀ -
    β ^ 2) * Real.sin (Real.sqrt (-C₀) * z)) / (-lam * (β ^ 2 - 4 * α ^ 2 * C₀) * Real.exp (β * z
    / (2 * α)) + 4 * α ^ 2 * Real.sqrt (-C₀) * Real.cos (Real.sqrt (-C₀) * z) + 2 * α * β *
    Real.sin (Real.sqrt (-C₀) * z)) := by rfl
/-- Pointwise evaluation formula for `stobCase1Sin`. -/
@[simp, grind =] theorem stobCase1Sin_apply (α β C₀ lam z : ℝ) : stobCase1Sin α β C₀ lam z =
    ((4 * α ^ 2 * C₀ - β ^ 2) * Real.sin (Real.sqrt (-C₀) * z)) / (-lam * (β ^ 2 - 4 * α ^ 2 *
    C₀) * Real.exp (β * z / (2 * α)) + 4 * α ^ 2 * Real.sqrt (-C₀) * Real.cos (Real.sqrt (-C₀) *
    z) + 2 * α * β * Real.sin (Real.sqrt (-C₀) * z)) := by rfl

/-- Case 1 (`eq25m`): `stobCase1Sin` solves `eq24b`, `eq23`, `IsSTOBSolOn`, and `eq24c`. -/
theorem stobCase1Sin_sol {α β v C₀ lam : ℝ}
    (hα : α ≠ 0) (hC₀ : C₀ < 0) (hv : (β / (2 * α)) ^ 2 + v / α = C₀) :
    let r := Real.sqrt (-C₀)
    let D : ℝ → ℝ := fun z ↦ -lam * (β ^ 2 - 4 * α ^ 2 * C₀) * Real.exp (β * z / (2 * α)) +
      4 * α ^ 2 * r * Real.cos (r * z) + 2 * α * β * Real.sin (r * z)
    let S : Set ℝ := {z : ℝ | D z ≠ 0}
    let S_cot : Set ℝ := {z : ℝ | Real.sin (r * z) ≠ 0 ∧ D z ≠ 0}
    let w : ℝ → ℝ := fun z ↦ r * (Real.cos (r * z) / Real.sin (r * z))
    let U := stobCase1Sin α β C₀ lam
    IsOpen S ∧ IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 S U ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α))
        S U ∧ IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) ∧
      (∀ z ∈ S_cot, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S_cot z) := by
  intro r D S S_cot w U; have hr_sq : r ^ 2 = -C₀ := Real.sq_sqrt (neg_pos.mpr hC₀).le
  let F : ℝ → ℝ := fun z ↦ Real.sin (r * z); let G : ℝ → ℝ := fun z ↦ r * Real.cos (r * z)
  have hF := hasDerivAt_sin_mul r
  have hG : ∀ z, HasDerivAt G (C₀ * F z) z := fun z ↦ ((hasDerivAt_cos_mul r z).const_mul
    r).congr_deriv (by dsimp only [F]; linear_combination -Real.sin (r * z) * hr_sq)
  exact stob_of_sturm_std S_cot (F := F) (G := G) (D := D) (w := w) (U := U) hα hv hF hG
    (fun z ↦ by dsimp only [D, F, G]; ring)
    (fun z ↦ by dsimp only [U]; rw [stobCase1Sin_apply])
    (fun hSo ↦ (isOpen_ne.preimage (by fun_prop)).inter hSo) (fun _ hz ↦ hz.2)
    ((riccati_case1_cot hC₀).mono fun _ hz ↦ hz.1) fun z hz ↦ by
      have hs : Real.sin (Real.sqrt (-C₀) * z) ≠ 0 := hz.1
      dsimp only [r, w, F, G]; field_simp [hs]

/-- Nonempty witness for `stobCase1Sin` (`α = 1, β = 0, v = -1, lam = 0` at `z = 0, π/4`). -/
theorem stobCase1Sin_witness :
    let D : ℝ → ℝ := fun z ↦ 4 * Real.cos z
    (0 : ℝ) ∈ {z | D z ≠ 0} ∧ Real.pi / 4 ∈ {z | Real.sin z ≠ 0 ∧ D z ≠ 0} ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀) (fun u₀ ↦ u₀ * (u₀ ^ 2 + 1)) {z | D z ≠ 0}
        (stobCase1Sin 1 0 (-1) 0) := by
  have hL := (stobCase1Sin_sol (α := 1) (β := 0) (v := -1) (C₀ := -1) (lam := 0)
    one_ne_zero (by norm_num) (by norm_num)).2.2.1; dsimp only at hL
  simp only [neg_neg, Real.sqrt_one, one_mul, mul_one, mul_zero, zero_mul, neg_zero, zero_add,
    add_zero, one_pow, zero_div, div_one, sub_neg_eq_add] at hL
  exact ⟨by simp [Set.mem_ofPred_eq], by simp [Set.mem_ofPred_eq, Real.sin_pi_div_four,
    Real.cos_pi_div_four], hL⟩

/-! ### 3. Case 2: Particular Exponential and Hyperbolic Families (`eq26a`–`eq26b`) -/

/-- Case 2 (`C₀ > 0`) `+` particular exponential solution (`eq26a` `+`) of the STOB equation. -/
noncomputable def stobCase2ParticularPos (α β C₀ δ z : ℝ) : ℝ := (β + 2 * α * Real.sqrt C₀) /
  (Real.exp ((β / (2 * α) + Real.sqrt C₀) * (z - 2 * α * δ)) - 2 * α)
/-- Defining equality for `stobCase2ParticularPos`. -/
theorem stobCase2ParticularPos_def (α β C₀ δ : ℝ) : stobCase2ParticularPos α β C₀ δ = fun z ↦
    (β + 2 * α * Real.sqrt C₀) / (Real.exp ((β / (2 * α) + Real.sqrt C₀) * (z - 2 * α * δ)) -
      2 * α) := by rfl
/-- Pointwise evaluation formula for `stobCase2ParticularPos`. -/
@[simp, grind =] theorem stobCase2ParticularPos_apply (α β C₀ δ z : ℝ) :
    stobCase2ParticularPos α β C₀ δ z = (β + 2 * α * Real.sqrt C₀) /
      (Real.exp ((β / (2 * α) + Real.sqrt C₀) * (z - 2 * α * δ)) - 2 * α) := by rfl

/-- Case 2 (`C₀ > 0`) `-` particular exponential solution (`eq26a` `-`) of the STOB equation. -/
noncomputable def stobCase2ParticularNeg (α β C₀ δ z : ℝ) : ℝ := (β - 2 * α * Real.sqrt C₀) /
  (Real.exp ((β / (2 * α) - Real.sqrt C₀) * (z - 2 * α * δ)) - 2 * α)
/-- Defining equality for `stobCase2ParticularNeg`. -/
theorem stobCase2ParticularNeg_def (α β C₀ δ : ℝ) : stobCase2ParticularNeg α β C₀ δ = fun z ↦
    (β - 2 * α * Real.sqrt C₀) / (Real.exp ((β / (2 * α) - Real.sqrt C₀) * (z - 2 * α * δ)) -
      2 * α) := by rfl
/-- Pointwise evaluation formula for `stobCase2ParticularNeg`. -/
@[simp, grind =] theorem stobCase2ParticularNeg_apply (α β C₀ δ z : ℝ) :
    stobCase2ParticularNeg α β C₀ δ z = (β - 2 * α * Real.sqrt C₀) /
      (Real.exp ((β / (2 * α) - Real.sqrt C₀) * (z - 2 * α * δ)) - 2 * α) := by rfl

private theorem stobParticular_aux {α β v C₀ δ w₀ : ℝ}
    (hα : α ≠ 0) (hw₀ : w₀ ^ 2 = C₀) (hv : (β / (2 * α)) ^ 2 + v / α = C₀) :
    let D : ℝ → ℝ := fun z ↦ Real.exp ((β / (2 * α) + w₀) * (z - 2 * α * δ)) - 2 * α
    let U : ℝ → ℝ := fun z ↦ (β + 2 * α * w₀) / D z
    let S : Set ℝ := {z : ℝ | D z ≠ 0}; let w : ℝ → ℝ := fun _ ↦ -w₀
    IsOpen S ∧ (∀ z ∈ S, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S z) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 S U ∧ ODE.IsLienardSolOn
        (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U ∧
      IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) := by
  intro D U S w; have hS_open : IsOpen S := isOpen_ne.preimage (by fun_prop)
  have hw : ODE.IsRiccatiSolOn (fun _ ↦ (β / (2 * α)) ^ 2 + v / α) 0 (fun _ ↦ -1) w S := by
    rw [hv, ODE.isRiccatiSolOn_iff]; intro z _
    exact (hasDerivWithinAt_const z S (-w₀)).congr_deriv (by
      simp only [Pi.zero_apply, zero_mul, add_zero, w]; rw [neg_sq, hw₀]; ring)
  have h1 : D = fun s ↦ Real.exp ((β / (2 * α) + w₀) * (s + -2 * α * δ)) - 2 * α := by
    ext s; dsimp only [D]; congr 2; ring
  have hD_der : ∀ z ∈ S, HasDerivWithinAt D ((β / (2 * α) + w₀) *
      Real.exp ((β / (2 * α) + w₀) * (z - 2 * α * δ))) S z := fun z _ ↦ by
    rw [h1]; exact (((hasDerivAt_exp_mul (β / (2 * α) + w₀) (-2 * α * δ) z).sub_const
      (2 * α)).hasDerivWithinAt (s := S)).congr_deriv (by congr 2; ring)
  have hq := stob_of_quotient_eq24c hα hS_open (w := w) (N := fun _ ↦ β + 2 * α * w₀)
    (N' := fun _ ↦ 0) (D := D) (D' := fun z ↦ (β / (2 * α) + w₀) * Real.exp ((β / (2 * α) + w₀) *
      (z - 2 * α * δ))) (U := U) hw (fun _ _ ↦ rfl) (fun _ hz ↦ hz)
    (fun z _ ↦ hasDerivWithinAt_const z S (β + 2 * α * w₀)) hD_der
    fun z _ ↦ by dsimp only [D, w]; field_simp [hα]; ring
  exact ⟨hS_open, hq.1, hv ▸ hq.2.1, hq.2.2.1, hq.2.2.2⟩

/-- Case 2 (`eq26a`, `+`): `stobCase2ParticularPos` solves `eq24c`–`eq22`. -/
theorem stobCase2ParticularPos_sol {α β v C₀ δ : ℝ}
    (hα : α ≠ 0) (hC₀ : 0 < C₀) (hv : (β / (2 * α)) ^ 2 + v / α = C₀) :
    let S : Set ℝ :=
      {z : ℝ | Real.exp ((β / (2 * α) + Real.sqrt C₀) * (z - 2 * α * δ)) - 2 * α ≠ 0}
    let w : ℝ → ℝ := fun _ ↦ -Real.sqrt C₀; let U := stobCase2ParticularPos α β C₀ δ
    IsOpen S ∧ (∀ z ∈ S, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S z) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 S U ∧ ODE.IsLienardSolOn
        (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U ∧
      IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) := by
  simpa [stobCase2ParticularPos_def] using
    stobParticular_aux (w₀ := Real.sqrt C₀) (δ := δ) hα (Real.sq_sqrt hC₀.le) hv

/-- Case 2 (`eq26a`, `-`): `stobCase2ParticularNeg` solves `eq24c`–`eq22`. -/
theorem stobCase2ParticularNeg_sol {α β v C₀ δ : ℝ}
    (hα : α ≠ 0) (hC₀ : 0 < C₀) (hv : (β / (2 * α)) ^ 2 + v / α = C₀) :
    let S : Set ℝ :=
      {z : ℝ | Real.exp ((β / (2 * α) - Real.sqrt C₀) * (z - 2 * α * δ)) - 2 * α ≠ 0}
    let w : ℝ → ℝ := fun _ ↦ Real.sqrt C₀; let U := stobCase2ParticularNeg α β C₀ δ
    IsOpen S ∧ (∀ z ∈ S, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S z) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 S U ∧ ODE.IsLienardSolOn
        (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U ∧
      IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) := by
  simpa [stobCase2ParticularNeg_def, sub_eq_add_neg, mul_neg] using stobParticular_aux
    (w₀ := -Real.sqrt C₀) (δ := δ) hα (by rw [neg_sq]; exact Real.sq_sqrt hC₀.le) hv

/-- Case 2 (`-4 * C₀ < 0`) `cosh` traveling-wave solution (`eq26`) of the STOB equation. -/
noncomputable def stobCase2Cosh (α β C₀ lam z : ℝ) : ℝ :=
  ((4 * α ^ 2 * C₀ - β ^ 2) * Real.cosh (Real.sqrt C₀ * z)) / (-lam * (β ^ 2 - 4 * α ^ 2 * C₀) *
    Real.exp (β * z / (2 * α)) + 4 * α ^ 2 * Real.sqrt C₀ * Real.sinh (Real.sqrt C₀ * z) +
    2 * α * β * Real.cosh (Real.sqrt C₀ * z))
/-- Defining equality for `stobCase2Cosh`. -/
theorem stobCase2Cosh_def (α β C₀ lam : ℝ) : stobCase2Cosh α β C₀ lam = fun z ↦ ((4 * α ^ 2 * C₀
    - β ^ 2) * Real.cosh (Real.sqrt C₀ * z)) / (-lam * (β ^ 2 - 4 * α ^ 2 * C₀) * Real.exp (β * z
    / (2 * α)) + 4 * α ^ 2 * Real.sqrt C₀ * Real.sinh (Real.sqrt C₀ * z) + 2 * α * β *
    Real.cosh (Real.sqrt C₀ * z)) := by rfl
/-- Pointwise evaluation formula for `stobCase2Cosh`. -/
@[simp, grind =] theorem stobCase2Cosh_apply (α β C₀ lam z : ℝ) : stobCase2Cosh α β C₀ lam z =
    ((4 * α ^ 2 * C₀ - β ^ 2) * Real.cosh (Real.sqrt C₀ * z)) / (-lam * (β ^ 2 - 4 * α ^ 2 * C₀)
    * Real.exp (β * z / (2 * α)) + 4 * α ^ 2 * Real.sqrt C₀ * Real.sinh (Real.sqrt C₀ * z) + 2 *
    α * β * Real.cosh (Real.sqrt C₀ * z)) := by rfl

/-- Case 2 (`eq26`): `stobCase2Cosh` solves `eq24c`, `eq24b`, `eq23`, and `IsSTOBSolOn`. -/
theorem stobCase2Cosh_sol {α β v C₀ lam : ℝ}
    (hα : α ≠ 0) (hC₀ : 0 < C₀) (hv : (β / (2 * α)) ^ 2 + v / α = C₀) :
    let r := Real.sqrt C₀
    let D : ℝ → ℝ := fun z ↦ -lam * (β ^ 2 - 4 * α ^ 2 * C₀) * Real.exp (β * z / (2 * α)) +
      4 * α ^ 2 * r * Real.sinh (r * z) + 2 * α * β * Real.cosh (r * z)
    let S : Set ℝ := {z : ℝ | D z ≠ 0}; let w : ℝ → ℝ := fun z ↦ r * Real.tanh (r * z)
    let U := stobCase2Cosh α β C₀ lam
    IsOpen S ∧ (∀ z ∈ S, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S z) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 S U ∧ ODE.IsLienardSolOn
        (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U ∧
      IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) := by
  intro r D S w U; have hr_sq : r ^ 2 = C₀ := Real.sq_sqrt hC₀.le
  let F : ℝ → ℝ := fun z ↦ Real.cosh (r * z); let G : ℝ → ℝ := fun z ↦ r * Real.sinh (r * z)
  have hF := hasDerivAt_cosh_mul r
  have hG : ∀ z, HasDerivAt G (C₀ * F z) z := fun z ↦ ((hasDerivAt_sinh_mul r z).const_mul
    r).congr_deriv (by dsimp only [F]; linear_combination Real.cosh (r * z) * hr_sq)
  have h := stob_of_sturm_std S (F := F) (G := G) (D := D) (w := w) (U := U) hα hv hF hG
    (fun z ↦ by dsimp only [D, F, G]; ring)
    (fun z ↦ by dsimp only [U]; rw [stobCase2Cosh_apply])
    (fun hSo ↦ hSo) Set.Subset.rfl ((riccati_case2_tanh hC₀).mono (Set.subset_univ _))
    fun z _ ↦ by
      dsimp only [r, w, F, G]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos _).ne']
  exact ⟨h.1, h.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Nonempty witness for `stobCase2Cosh` (`α = 1, β = 0, v = 1, lam = 1` at `z = 0`). -/
theorem stobCase2Cosh_witness :
    (0 : ℝ) ∈ {z : ℝ | -1 * (0 ^ 2 - 4 * 1 ^ 2 * 1) * Real.exp (0 * z / (2 * 1)) +
      4 * 1 ^ 2 * Real.sqrt 1 * Real.sinh (Real.sqrt 1 * z) +
      2 * 1 * 0 * Real.cosh (Real.sqrt 1 * z) ≠ 0} ∧ stobCase2Cosh 1 0 1 1 0 = 1 :=
  ⟨by simp [Set.mem_ofPred_eq], by simp [stobCase2Cosh_apply]⟩

/-- Case 2 (`-4 * C₀ < 0`) `sinh` traveling-wave solution (`eq26b`) of the STOB equation. -/
noncomputable def stobCase2Sinh (α β C₀ lam z : ℝ) : ℝ :=
  ((4 * α ^ 2 * C₀ - β ^ 2) * Real.sinh (Real.sqrt C₀ * z)) / (-lam * (β ^ 2 - 4 * α ^ 2 * C₀) *
    Real.exp (β * z / (2 * α)) + 4 * α ^ 2 * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * z) +
    2 * α * β * Real.sinh (Real.sqrt C₀ * z))
/-- Defining equality for `stobCase2Sinh`. -/
theorem stobCase2Sinh_def (α β C₀ lam : ℝ) : stobCase2Sinh α β C₀ lam = fun z ↦ ((4 * α ^ 2 * C₀
    - β ^ 2) * Real.sinh (Real.sqrt C₀ * z)) / (-lam * (β ^ 2 - 4 * α ^ 2 * C₀) * Real.exp (β * z
    / (2 * α)) + 4 * α ^ 2 * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * z) + 2 * α * β *
    Real.sinh (Real.sqrt C₀ * z)) := by rfl
/-- Pointwise evaluation formula for `stobCase2Sinh`. -/
@[simp, grind =] theorem stobCase2Sinh_apply (α β C₀ lam z : ℝ) : stobCase2Sinh α β C₀ lam z =
    ((4 * α ^ 2 * C₀ - β ^ 2) * Real.sinh (Real.sqrt C₀ * z)) / (-lam * (β ^ 2 - 4 * α ^ 2 * C₀)
    * Real.exp (β * z / (2 * α)) + 4 * α ^ 2 * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * z) + 2 *
    α * β * Real.sinh (Real.sqrt C₀ * z)) := by rfl

/-- Case 2 (`eq26b`): `stobCase2Sinh` solves `eq24b`, `eq23`, `IsSTOBSolOn`, and `eq24c`. -/
theorem stobCase2Sinh_sol {α β v C₀ lam : ℝ}
    (hα : α ≠ 0) (hC₀ : 0 < C₀) (hv : (β / (2 * α)) ^ 2 + v / α = C₀) :
    let r := Real.sqrt C₀
    let D : ℝ → ℝ := fun z ↦ -lam * (β ^ 2 - 4 * α ^ 2 * C₀) * Real.exp (β * z / (2 * α)) +
      4 * α ^ 2 * r * Real.cosh (r * z) + 2 * α * β * Real.sinh (r * z)
    let S : Set ℝ := {z : ℝ | D z ≠ 0}
    let S_coth : Set ℝ := {z : ℝ | Real.sinh (r * z) ≠ 0 ∧ D z ≠ 0}
    let w : ℝ → ℝ := fun z ↦ r * (Real.cosh (r * z) / Real.sinh (r * z))
    let U := stobCase2Sinh α β C₀ lam
    IsOpen S ∧ IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 S U ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α))
        S U ∧ IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) ∧
      (∀ z ∈ S_coth, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S_coth z) := by
  intro r D S S_coth w U; have hr_sq : r ^ 2 = C₀ := Real.sq_sqrt hC₀.le
  let F : ℝ → ℝ := fun z ↦ Real.sinh (r * z); let G : ℝ → ℝ := fun z ↦ r * Real.cosh (r * z)
  have hF := hasDerivAt_sinh_mul r
  have hG : ∀ z, HasDerivAt G (C₀ * F z) z := fun z ↦ ((hasDerivAt_cosh_mul r z).const_mul
    r).congr_deriv (by dsimp only [F]; linear_combination Real.sinh (r * z) * hr_sq)
  have hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) w S_coth :=
    ((riccati_case2_coth 0 hC₀).mono fun _ hz h0 ↦ by apply hz.1; rw [add_zero] at h0; rw [h0,
      mul_zero, Real.sinh_zero]).congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun z _ ↦
        by dsimp only [r, w]; rw [add_zero]
  exact stob_of_sturm_std S_coth (F := F) (G := G) (D := D) (w := w) (U := U) hα hv hF hG
    (fun z ↦ by dsimp only [D, F, G]; ring)
    (fun z ↦ by dsimp only [U]; rw [stobCase2Sinh_apply])
    (fun hSo ↦ (isOpen_ne.preimage (by fun_prop)).inter hSo) (fun _ hz ↦ hz.2) hw
    fun z hz ↦ by
      have hs : Real.sinh (Real.sqrt C₀ * z) ≠ 0 := hz.1; dsimp only [r, w, F, G]; field_simp [hs]

/-- Global witness for `stobCase2Sinh` (`α = 1, β = 0, v = 1, lam = 0` on `Set.univ`). -/
theorem stobCase2Sinh_witness :
    ODE.IsLienardSol (fun u₀ ↦ 3 * u₀) (fun u₀ ↦ u₀ * (u₀ ^ 2 - 1)) (stobCase2Sinh 1 0 1 0) ∧
      IsSTOBSolOn 1 0 Set.univ (fun p ↦ stobCase2Sinh 1 0 1 0 (p.1 - p.2)) := by
  have ⟨_, _, hL, hP, _⟩ := stobCase2Sinh_sol (α := 1) (β := 0) (v := 1) (C₀ := 1) (lam := 0)
    one_ne_zero zero_lt_one (by norm_num)
  dsimp only at hL hP
  simp only [one_pow, one_mul, mul_one, mul_zero, zero_mul, neg_zero, zero_add, add_zero,
    zero_div, div_one, Real.sqrt_one] at hL hP
  have hSuniv : {z : ℝ | 4 * Real.cosh z ≠ 0} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun z ↦ mul_ne_zero (by norm_num) (Real.cosh_pos z).ne'
  rw [hSuniv, ODE.isLienardSolOn_univ_iff] at hL
  rw [show {p : ℝ × ℝ | p.1 - p.2 ∈ {z : ℝ | 4 * Real.cosh z ≠ 0}} = Set.univ by
    rw [hSuniv]; ext p; simp] at hP
  exact ⟨hL, hP⟩

/-! ### 4. Case 3: Particular Erratum, Repair, and Rational Family (`C₀ = 0`, `eq27a`, `eq27`) -/

/-- Literal Case 3 (`C₀ = 0`) particular formula `eq27a` (sign erratum in denominator). -/
noncomputable def stobCase3ParticularLiteral (α β δ z : ℝ) : ℝ :=
  β / (2 * α - Real.exp (β * z / (2 * α) - β * δ))
/-- Defining equality for `stobCase3ParticularLiteral`. -/
theorem stobCase3ParticularLiteral_def (α β δ : ℝ) : stobCase3ParticularLiteral α β δ =
    fun z ↦ β / (2 * α - Real.exp (β * z / (2 * α) - β * δ)) := by rfl
/-- Pointwise evaluation formula for `stobCase3ParticularLiteral`. -/
@[simp, grind =] theorem stobCase3ParticularLiteral_apply (α β δ z : ℝ) :
    stobCase3ParticularLiteral α β δ z =
      β / (2 * α - Real.exp (β * z / (2 * α) - β * δ)) := by rfl

/-- Erratum (`eq27a`): `stobCase3ParticularLiteral` fails both `eq24c` (`w = 0`) and `eq23`. -/
theorem stob_eq27a_literal_counterexample :
    let α : ℝ := 1; let β : ℝ := 2; let v : ℝ := -1; let δ : ℝ := 0
    let S : Set ℝ := {z : ℝ | 2 * α - Real.exp (β * z / (2 * α) - β * δ) ≠ 0}
    let U := stobCase3ParticularLiteral α β δ
    (β / (2 * α)) ^ 2 + v / α = 0 ∧ (0 : ℝ) ∈ S ∧ IsOpen S ∧
      (¬ ∀ z ∈ S, HasDerivWithinAt U ((-U z - β / (2 * α) + 0) * U z) S z) ∧
      (¬ ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + β / α)
        (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U) := by
  intro α β v δ S U
  have hS_open : IsOpen S := isOpen_ne.preimage (by fun_prop)
  have h0 : (0 : ℝ) ∈ S := by dsimp only [S, α, β, δ]; simp [Set.mem_ofPred_eq]; norm_num
  have hU_eq : U = fun z ↦ 2 / (2 - Real.exp z) := by
    ext z; simp [U, stobCase3ParticularLiteral_apply, α, β, δ]
  have hU0 : U 0 = 2 := by rw [hU_eq]; norm_num [Real.exp_zero]
  have hden : ∀ z, HasDerivAt (fun s : ℝ ↦ 2 - Real.exp s) (-Real.exp z) z := fun z ↦ by
    simpa using (hasDerivAt_const z (2 : ℝ)).fun_sub (Real.hasDerivAt_exp z)
  have hden0 : HasDerivAt (fun s : ℝ ↦ 2 - Real.exp s) (-1) 0 := by
    simpa [Real.exp_zero] using hden 0
  have hder0 : HasDerivAt U 2 0 := hU_eq ▸ ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_div hden0
    (by norm_num [Real.exp_zero])).congr_deriv (by norm_num [Real.exp_zero])
  have hder2 : HasDerivAt (fun z : ℝ ↦ 2 * Real.exp z / (2 - Real.exp z) ^ 2) 6 0 :=
    (((Real.hasDerivAt_exp 0).const_mul 2).fun_div (hden0.fun_pow 2)
      (by norm_num [Real.exp_zero])).congr_deriv (by norm_num [Real.exp_zero])
  refine ⟨by norm_num, h0, hS_open, fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq := hder0.unique ((h 0 h0).hasDerivAt (hS_open.mem_nhds h0))
    rw [hU0] at heq; norm_num [α, β] at heq
  · rw [ODE.isLienardSolOn_iff] at h; rcases h with ⟨U', hU', hU''⟩
    have hU'0 : U' 0 = 2 := ((hU' 0 h0).hasDerivAt (hS_open.mem_nhds h0)).unique hder0
    have hU'eq : U' =ᶠ[𝓝 0] fun z : ℝ ↦ 2 * Real.exp z / (2 - Real.exp z) ^ 2 :=
      Filter.Eventually.mono (hS_open.mem_nhds h0) fun z hz ↦ by
        have hz' : 2 - Real.exp z ≠ 0 := by simpa [α, β, δ] using hz
        exact ((hU' z hz).hasDerivAt (hS_open.mem_nhds hz)).unique (hU_eq ▸
          ((hasDerivAt_const z (2 : ℝ)).fun_div (hden z) hz').congr_deriv
            (by field_simp [hz']; ring))
    have heq := (hder2.congr_of_eventuallyEq hU'eq).unique
      ((hU'' 0 h0).hasDerivAt (hS_open.mem_nhds h0))
    rw [hU0, hU'0] at heq; norm_num [α, β, v] at heq

/-- Repaired Case 3 (`C₀ = 0`) particular solution (`eq27a` with sign-corrected denominator). -/
noncomputable def stobCase3Particular (α β δ z : ℝ) : ℝ :=
  β / (Real.exp (β * z / (2 * α) - β * δ) - 2 * α)
/-- Defining equality for `stobCase3Particular`. -/
theorem stobCase3Particular_def (α β δ : ℝ) : stobCase3Particular α β δ = fun z ↦
    β / (Real.exp (β * z / (2 * α) - β * δ) - 2 * α) := by rfl
/-- Pointwise evaluation formula for `stobCase3Particular`. -/
@[simp, grind =] theorem stobCase3Particular_apply (α β δ z : ℝ) :
    stobCase3Particular α β δ z = β / (Real.exp (β * z / (2 * α) - β * δ) - 2 * α) := by rfl

/-- Case 3 particular (`eq27a`, repaired): `stobCase3Particular` solves `eq24c`–`eq22`. -/
theorem stobCase3Particular_sol {α β v δ : ℝ}
    (hα : α ≠ 0) (hv : (β / (2 * α)) ^ 2 + v / α = 0) :
    let S : Set ℝ := {z : ℝ | Real.exp (β * z / (2 * α) - β * δ) - 2 * α ≠ 0}
    let U := stobCase3Particular α β δ
    IsOpen S ∧ (∀ z ∈ S, HasDerivWithinAt U ((-U z - β / (2 * α) + 0) * U z) S z) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 0 0 0 S U ∧ ODE.IsLienardSolOn
        (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U ∧
      IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) := by
  simpa [stobCase3Particular_def, show ∀ z : ℝ, β / (2 * α) * (z - 2 * α * δ) =
      β * z / (2 * α) - β * δ from fun z ↦ by field_simp [hα]] using
    stobParticular_aux (w₀ := 0) (δ := δ) hα (by norm_num) hv

/-- Case 3 (`C₀ = 0`) rational traveling-wave solution (`eq27`) of the STOB equation. -/
noncomputable def stobCase3Rational (α β δ lam z : ℝ) : ℝ := β ^ 2 * (δ + z) /
  (-4 * α ^ 2 + β ^ 2 * lam * Real.exp (β * z / (2 * α)) - 2 * α * β * (δ + z))
/-- Defining equality for `stobCase3Rational`. -/
theorem stobCase3Rational_def (α β δ lam : ℝ) : stobCase3Rational α β δ lam = fun z ↦
    β ^ 2 * (δ + z) /
      (-4 * α ^ 2 + β ^ 2 * lam * Real.exp (β * z / (2 * α)) - 2 * α * β * (δ + z)) := by rfl
/-- Pointwise evaluation formula for `stobCase3Rational`. -/
@[simp, grind =] theorem stobCase3Rational_apply (α β δ lam z : ℝ) :
    stobCase3Rational α β δ lam z = β ^ 2 * (δ + z) /
      (-4 * α ^ 2 + β ^ 2 * lam * Real.exp (β * z / (2 * α)) - 2 * α * β * (δ + z)) := by rfl

/-- Case 3 (`eq27`): `stobCase3Rational` solves `eq24b`, `eq23`, `IsSTOBSolOn`, and `eq24c`. -/
theorem stobCase3Rational_sol {α β v δ lam : ℝ}
    (hα : α ≠ 0) (hv : (β / (2 * α)) ^ 2 + v / α = 0) :
    let D : ℝ → ℝ := fun z ↦
      -4 * α ^ 2 + β ^ 2 * lam * Real.exp (β * z / (2 * α)) - 2 * α * β * (δ + z)
    let S : Set ℝ := {z : ℝ | D z ≠ 0}; let S_ric : Set ℝ := {z : ℝ | z + δ ≠ 0 ∧ D z ≠ 0}
    let w : ℝ → ℝ := fun z ↦ (z + δ)⁻¹; let U := stobCase3Rational α β δ lam
    IsOpen S ∧ IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 0 0 0 S U ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α))
        S U ∧ IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) ∧
      (∀ z ∈ S_ric, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S_ric z) := by
  intro D S S_ric w U; let F : ℝ → ℝ := fun z ↦ δ + z; let G : ℝ → ℝ := fun _ ↦ 1
  have hF (z) : HasDerivAt F (G z) z := by simpa [F, G] using (hasDerivAt_id z).const_add δ
  have hG : ∀ z, HasDerivAt G (0 * F z) z := fun z ↦ by simpa [G] using hasDerivAt_const z (1 : ℝ)
  have hD_eq : ∀ z, D z = (-1) * (4 * α ^ 2 * (G z + β / (2 * α) * F z) + lam * (4 * α ^ 2 * 0 -
      β ^ 2) * Real.exp (β / (2 * α) * (z + 0))) := fun z ↦ by
    dsimp only [D, F, G]; rw [show β * z / (2 * α) = β / (2 * α) * (z + 0) by ring]
    field_simp [hα]; ring
  have hS_open : IsOpen S := isOpen_ne.preimage (by fun_prop)
  have hw : ODE.IsRiccatiSolOn (fun _ ↦ (0 : ℝ)) 0 (fun _ ↦ -1) w S_ric :=
    ((ODE.isRiccatiSolOn_inv_add_const δ).mono fun _ (hz : _ ∈ S_ric) ↦ hz.1).congr
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h := stob_of_sturm_pair S S_ric (lam := lam) (D := D) (U := U) (δ₀ := 0) (sgn := -1) hα
    hv hS_open (fun _ hz ↦ hz.2) ((isOpen_ne.preimage (by fun_prop)).inter hS_open) hw
    (fun z hz ↦ by dsimp only [w, F, G]; rw [add_comm δ z, inv_mul_cancel₀ hz.1])
    hF hG hD_eq (fun _ hz ↦ hz) (fun z _ ↦ by dsimp only [U, stobCase3Rational, D, F]; ring)
  exact ⟨hS_open, h.2.1, h.2.2.1, h.2.2.2, h.1⟩

/-! ### 5. Bäcklund Transformation (`eq28`, `eq29`), Figure 1 Erratum, and Global Witness -/

/-- Bäcklund-transformed Riccati weight (`eq28`) generated from the Case 2 `coth` seed. -/
noncomputable def stobBacklundWeight (C₀ A₁ A₂ δ z : ℝ) : ℝ := (-A₁ * C₀ - A₂ * (Real.sqrt C₀ *
  (Real.cosh (Real.sqrt C₀ * (z + δ)) / Real.sinh (Real.sqrt C₀ * (z + δ))))) / (-A₁ *
  (Real.sqrt C₀ * (Real.cosh (Real.sqrt C₀ * (z + δ)) / Real.sinh (Real.sqrt C₀ * (z + δ)))) - A₂)
/-- Defining equality for `stobBacklundWeight`. -/
theorem stobBacklundWeight_def (C₀ A₁ A₂ δ : ℝ) : stobBacklundWeight C₀ A₁ A₂ δ = fun z ↦ (-A₁ *
    C₀ - A₂ * (Real.sqrt C₀ * (Real.cosh (Real.sqrt C₀ * (z + δ)) / Real.sinh (Real.sqrt C₀ *
      (z + δ))))) / (-A₁ * (Real.sqrt C₀ * (Real.cosh (Real.sqrt C₀ * (z + δ)) /
      Real.sinh (Real.sqrt C₀ * (z + δ)))) - A₂) := by rfl
/-- Pointwise evaluation formula for `stobBacklundWeight`. -/
@[simp, grind =] theorem stobBacklundWeight_apply (C₀ A₁ A₂ δ z : ℝ) :
    stobBacklundWeight C₀ A₁ A₂ δ z = (-A₁ * C₀ - A₂ * (Real.sqrt C₀ * (Real.cosh (Real.sqrt C₀ *
      (z + δ)) / Real.sinh (Real.sqrt C₀ * (z + δ))))) / (-A₁ * (Real.sqrt C₀ *
      (Real.cosh (Real.sqrt C₀ * (z + δ)) / Real.sinh (Real.sqrt C₀ * (z + δ)))) - A₂) := by rfl

/-- Hyperbolic factor appearing in the numerator of `eq29`. -/
noncomputable def stobBacklundFactor (C₀ A₁ A₂ δ z : ℝ) : ℝ :=
  A₂ * Real.sinh (Real.sqrt C₀ * (δ + z)) + A₁ * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * (δ + z))
/-- Defining equality for `stobBacklundFactor`. -/
theorem stobBacklundFactor_def (C₀ A₁ A₂ δ : ℝ) : stobBacklundFactor C₀ A₁ A₂ δ = fun z ↦ A₂ *
    Real.sinh (Real.sqrt C₀ * (δ + z)) + A₁ * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * (δ + z))
    := by rfl
/-- Pointwise evaluation formula for `stobBacklundFactor`. -/
@[simp, grind =] theorem stobBacklundFactor_apply (C₀ A₁ A₂ δ z : ℝ) :
    stobBacklundFactor C₀ A₁ A₂ δ z = A₂ * Real.sinh (Real.sqrt C₀ * (δ + z)) +
      A₁ * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * (δ + z)) := by rfl

/-- Denominator of the Bäcklund STOB kink solution `eq29`. -/
noncomputable def stobBacklundDen (α β C₀ A₁ A₂ δ lam z : ℝ) : ℝ :=
  2 * α * (A₂ * β + 2 * α * A₁ * C₀) * Real.sinh (Real.sqrt C₀ * (δ + z)) + 2 * α * Real.sqrt C₀
    * (2 * α * A₂ + A₁ * β) * Real.cosh (Real.sqrt C₀ * (δ + z)) -
    lam * Real.exp (β * (δ + z) / (2 * α)) * (β ^ 2 - 4 * α ^ 2 * C₀)
/-- Defining equality for `stobBacklundDen`. -/
theorem stobBacklundDen_def (α β C₀ A₁ A₂ δ lam : ℝ) : stobBacklundDen α β C₀ A₁ A₂ δ lam =
    fun z ↦ 2 * α * (A₂ * β + 2 * α * A₁ * C₀) * Real.sinh (Real.sqrt C₀ * (δ + z)) +
      2 * α * Real.sqrt C₀ * (2 * α * A₂ + A₁ * β) * Real.cosh (Real.sqrt C₀ * (δ + z)) -
      lam * Real.exp (β * (δ + z) / (2 * α)) * (β ^ 2 - 4 * α ^ 2 * C₀) := by rfl
/-- Pointwise evaluation formula for `stobBacklundDen`. -/
@[simp, grind =] theorem stobBacklundDen_apply (α β C₀ A₁ A₂ δ lam z : ℝ) :
    stobBacklundDen α β C₀ A₁ A₂ δ lam z = 2 * α * (A₂ * β + 2 * α * A₁ * C₀) * Real.sinh
      (Real.sqrt C₀ * (δ + z)) + 2 * α * Real.sqrt C₀ * (2 * α * A₂ + A₁ * β) * Real.cosh
      (Real.sqrt C₀ * (δ + z)) - lam * Real.exp (β * (δ + z) / (2 * α)) *
      (β ^ 2 - 4 * α ^ 2 * C₀) := by rfl

/-- Bäcklund-transformed STOB kink solution (`eq29`). -/
noncomputable def stobBacklundSol (α β C₀ A₁ A₂ δ lam z : ℝ) : ℝ := (4 * α ^ 2 * C₀ - β ^ 2) *
  stobBacklundFactor C₀ A₁ A₂ δ z / stobBacklundDen α β C₀ A₁ A₂ δ lam z
/-- Defining equality for `stobBacklundSol`. -/
theorem stobBacklundSol_def (α β C₀ A₁ A₂ δ lam : ℝ) : stobBacklundSol α β C₀ A₁ A₂ δ lam =
    fun z ↦ (4 * α ^ 2 * C₀ - β ^ 2) * stobBacklundFactor C₀ A₁ A₂ δ z /
      stobBacklundDen α β C₀ A₁ A₂ δ lam z := by rfl
/-- Pointwise evaluation formula for `stobBacklundSol`. -/
@[simp, grind =] theorem stobBacklundSol_apply (α β C₀ A₁ A₂ δ lam z : ℝ) :
    stobBacklundSol α β C₀ A₁ A₂ δ lam z = (4 * α ^ 2 * C₀ - β ^ 2) *
      stobBacklundFactor C₀ A₁ A₂ δ z / stobBacklundDen α β C₀ A₁ A₂ δ lam z := by rfl

private lemma stobBacklund_den_mul_sinh {C₀ A₁ A₂ δ z : ℝ}
    (hsinh : Real.sinh (Real.sqrt C₀ * (z + δ)) ≠ 0) : (-A₁ * (Real.sqrt C₀ * (Real.cosh
      (Real.sqrt C₀ * (z + δ)) / Real.sinh (Real.sqrt C₀ * (z + δ)))) - A₂) * Real.sinh
      (Real.sqrt C₀ * (z + δ)) = -(A₂ * Real.sinh (Real.sqrt C₀ * (z + δ)) + A₁ * Real.sqrt C₀ *
      Real.cosh (Real.sqrt C₀ * (z + δ))) := by field_simp [hsinh]; ring

private lemma stobBacklundWeight_mul_factor {C₀ A₁ A₂ δ z : ℝ} (hC₀ : 0 < C₀) (hz : z + δ ≠ 0)
    (hfac_ne : stobBacklundFactor C₀ A₁ A₂ δ z ≠ 0) : stobBacklundWeight C₀ A₁ A₂ δ z *
      stobBacklundFactor C₀ A₁ A₂ δ z = A₂ * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * (δ + z)) +
      A₁ * C₀ * Real.sinh (Real.sqrt C₀ * (δ + z)) := by
  have hsinh : Real.sinh (Real.sqrt C₀ * (z + δ)) ≠ 0 :=
    mt Real.sinh_eq_zero.mp (mul_ne_zero (Real.sqrt_pos.mpr hC₀).ne' hz)
  have hfac : A₂ * Real.sinh (Real.sqrt C₀ * (z + δ)) + A₁ * Real.sqrt C₀ * Real.cosh
      (Real.sqrt C₀ * (z + δ)) ≠ 0 := by
    simpa [stobBacklundFactor_apply, add_comm δ z] using hfac_ne
  have hnum_w : (-A₁ * C₀ - A₂ * (Real.sqrt C₀ * (Real.cosh (Real.sqrt C₀ * (z + δ)) / Real.sinh
      (Real.sqrt C₀ * (z + δ))))) * Real.sinh (Real.sqrt C₀ * (z + δ)) = -(A₂ * Real.sqrt C₀ *
      Real.cosh (Real.sqrt C₀ * (z + δ)) + A₁ * C₀ * Real.sinh (Real.sqrt C₀ * (z + δ))) := by
    field_simp [hsinh]; ring
  rw [stobBacklundWeight_apply, stobBacklundFactor_apply, add_comm δ z, ← mul_div_mul_right _ _
    hsinh, hnum_w, stobBacklund_den_mul_sinh hsinh, neg_div_neg_eq, div_mul_cancel₀ _ hfac]

/-- Bäcklund Riccati invariance (`eq28`), proved via `isRiccatiSolOn_backlundTransform`. -/
theorem stobBacklundWeight_sol {C₀ A₁ A₂ δ : ℝ} (hC₀ : 0 < C₀) :
    let S : Set ℝ := {z : ℝ | z + δ ≠ 0 ∧ stobBacklundFactor C₀ A₁ A₂ δ z ≠ 0}
    ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) (stobBacklundWeight C₀ A₁ A₂ δ) S := by
  intro S; let w₀ : ℝ → ℝ := fun z ↦ Real.sqrt C₀ *
    (Real.cosh (Real.sqrt C₀ * (z + δ)) / Real.sinh (Real.sqrt C₀ * (z + δ)))
  have hden : ∀ z ∈ S, (0 : ℝ) * A₁ + (-1) * A₂ + (-1) * A₁ * w₀ z ≠ 0 := fun z hz h0 ↦ by
    have hsinh : Real.sinh (Real.sqrt C₀ * (z + δ)) ≠ 0 :=
      mt Real.sinh_eq_zero.mp (mul_ne_zero (Real.sqrt_pos.mpr hC₀).ne' hz.1)
    have h1 : (-A₁ * w₀ z - A₂) * Real.sinh (Real.sqrt C₀ * (z + δ)) = 0 := by
      rw [show -A₁ * w₀ z - A₂ = 0 * A₁ + (-1) * A₂ + (-1) * A₁ * w₀ z by ring, h0, zero_mul]
    dsimp only [w₀] at h1; rw [stobBacklund_den_mul_sinh hsinh] at h1
    apply hz.2; rw [stobBacklundFactor_apply, add_comm δ z]; linarith
  have hw₀ : ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ 0 - 2 * (0 : ℝ)) (fun _ ↦ (0 : ℝ) - 1)
      w₀ S := ((riccati_case2_coth δ hC₀).mono fun _ (hz : _ ∈ S) ↦ hz.1).congr (fun _ _ ↦ rfl)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ rfl)
  exact (isRiccatiSolOn_backlundTransform (a := -1) (b := 0) (c := C₀) (C₀ := C₀) (C₁ := 0)
    (C₂ := 0) (c₁ := 0) (m := 0) (A₁ := A₁) (A₂ := A₂) zero_ne_one (by norm_num) (by norm_num)
    (by norm_num) hw₀ hden).congr (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    fun _ _ ↦ by dsimp only [w₀]; rw [backlundTransform_apply, stobBacklundWeight_apply]; ring

/-- Global verification for `eq29`: `stobBacklundSol` solves `eq24b`–`eq22`, and `eq24c`. -/
theorem stobBacklundSol_sol_on_den {α β v C₀ A₁ A₂ δ lam : ℝ}
    (hα : α ≠ 0) (hC₀ : 0 < C₀) (hv : (β / (2 * α)) ^ 2 + v / α = C₀) :
    let S_den : Set ℝ := {z : ℝ | stobBacklundDen α β C₀ A₁ A₂ δ lam z ≠ 0}
    let S_ric : Set ℝ := {z : ℝ | z + δ ≠ 0 ∧ stobBacklundFactor C₀ A₁ A₂ δ z ≠ 0 ∧
      stobBacklundDen α β C₀ A₁ A₂ δ lam z ≠ 0}
    let U := stobBacklundSol α β C₀ A₁ A₂ δ lam
    IsOpen S_den ∧ IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 S_den U ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α))
        S_den U ∧ IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S_den} (fun p ↦ U (p.1 - v * p.2))
      ∧ (∀ z ∈ S_ric, HasDerivWithinAt U ((-U z - β / (2 * α) + stobBacklundWeight C₀ A₁ A₂ δ z) *
        U z) S_ric z) := by
  intro S_den S_ric U; set r := Real.sqrt C₀; have hr_sq : r ^ 2 = C₀ := Real.sq_sqrt hC₀.le
  let F := stobBacklundFactor C₀ A₁ A₂ δ; let D := stobBacklundDen α β C₀ A₁ A₂ δ lam
  let G : ℝ → ℝ := fun z ↦ A₂ * r * Real.cosh (r * (δ + z)) + A₁ * C₀ * Real.sinh (r * (δ + z))
  have hF : ∀ z, HasDerivAt F (G z) z := fun z ↦ ((((hasDerivAt_sinh_add r δ z).const_mul A₂
    ).fun_add ((hasDerivAt_cosh_add r δ z).const_mul (A₁ * r))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (stobBacklundFactor_apply C₀ A₁ A₂ δ s).symm)
    ).congr_deriv (by dsimp only [G]; linear_combination A₁ * Real.sinh (r * (δ + z)) * hr_sq)
  have hG : ∀ z, HasDerivAt G (C₀ * F z) z := fun z ↦ (((hasDerivAt_cosh_add r δ z).const_mul
    (A₂ * r)).fun_add ((hasDerivAt_sinh_add r δ z).const_mul (A₁ * C₀))).congr_deriv (by
      dsimp only [F]; rw [stobBacklundFactor_apply]
      linear_combination A₂ * Real.sinh (r * (δ + z)) * hr_sq)
  have hD_eq : ∀ z, D z = 1 * (4 * α ^ 2 * (G z + β / (2 * α) * F z) + lam * (4 * α ^ 2 * C₀ -
      β ^ 2) * Real.exp (β / (2 * α) * (z + δ))) := fun z ↦ by
    dsimp only [r, D, F, G]; rw [stobBacklundDen_apply, stobBacklundFactor_apply,
      show β / (2 * α) * (z + δ) = β * (δ + z) / (2 * α) by ring]; field_simp [hα]; ring
  have hSden_open : IsOpen S_den :=
    isOpen_ne_of_hasDerivAt (hasDerivAt_stob_sturm_den hα hF hG hD_eq)
  have h := stob_of_sturm_pair S_den S_ric (lam := lam) (D := D) (U := U) (δ₀ := δ) (sgn := 1) hα
    hv hSden_open (fun _ hz ↦ hz.2.2) ((isOpen_ne.preimage (by fun_prop)).inter
      ((isOpen_ne_of_hasDerivAt hF).inter hSden_open))
    ((stobBacklundWeight_sol hC₀).mono fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
    (fun z hz ↦ by dsimp only [r, F, G]; exact stobBacklundWeight_mul_factor hC₀ hz.1 hz.2.1)
    hF hG hD_eq (fun _ hz ↦ hz) (fun z _ ↦ by dsimp only [U, stobBacklundSol, D, F]; ring)
  exact ⟨hSden_open, h.2.1, h.2.2.1, h.2.2.2, h.1⟩

/-- Bäcklund STOB solution (`eq29`) verification on `{z | factor ≠ 0 ∧ denom ≠ 0}`. -/
theorem stobBacklundSol_sol {α β v C₀ A₁ A₂ δ lam : ℝ}
    (hα : α ≠ 0) (hC₀ : 0 < C₀) (hv : (β / (2 * α)) ^ 2 + v / α = C₀) :
    let S : Set ℝ :=
      {z : ℝ | stobBacklundFactor C₀ A₁ A₂ δ z ≠ 0 ∧ stobBacklundDen α β C₀ A₁ A₂ δ lam z ≠ 0}
    let S_ric : Set ℝ := {z : ℝ | z + δ ≠ 0 ∧ stobBacklundFactor C₀ A₁ A₂ δ z ≠ 0 ∧
      stobBacklundDen α β C₀ A₁ A₂ δ lam z ≠ 0}
    let U := stobBacklundSol α β C₀ A₁ A₂ δ lam
    IsOpen S ∧ IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 S U ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + β / α) (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α))
        S U ∧ IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) ∧
      (∀ z ∈ S_ric, HasDerivWithinAt U
        ((-U z - β / (2 * α) + stobBacklundWeight C₀ A₁ A₂ δ z) * U z) S_ric z) := by
  intro S S_ric U
  have hden := stobBacklundSol_sol_on_den (A₁ := A₁) (A₂ := A₂) (δ := δ) (lam := lam) hα hC₀ hv
  exact ⟨(isOpen_ne.preimage (by simp only [stobBacklundFactor_def]; fun_prop)).inter hden.1,
    hden.2.1.mono fun _ hz ↦ hz.2, hden.2.2.1.mono fun _ hz ↦ hz.2,
    hden.2.2.2.1.mono fun _ hp ↦ hp.2, hden.2.2.2.2⟩

/-- Erratum: literal `α = 1, β = 1, v = -1.25` yields `C₀ = -1 < 0`. -/
theorem stob_fig1_caption_counterexample :
    let α : ℝ := 1; let β : ℝ := 1; let v : ℝ := -1.25
    let C₀ : ℝ := (β / (2 * α)) ^ 2 + v / α
    C₀ = -1 ∧ 0 < -4 * C₀ ∧ ¬ (-4 * C₀ < 0) := by norm_num

/-- Global Bäcklund kink witness (`\label{stobfig}`, `eq29`) with `α = 1, β = 3, v = -1.25`. -/
theorem stob_backlund_witness :
    let α : ℝ := 1; let β : ℝ := 3; let v : ℝ := -1.25
    let C₀ : ℝ := (β / (2 * α)) ^ 2 + v / α
    let U := stobBacklundSol α β C₀ (-0.1) 0.5 (-5) 1
    C₀ = 1 ∧ (∀ z : ℝ, stobBacklundDen α β C₀ (-0.1) 0.5 (-5) 1 z < 0) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0 C₀ 0 0 Set.univ U ∧
      ODE.IsLienardSol (fun u₀ ↦ 3 * u₀ + β / α)
        (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) U ∧
      IsSTOBSolOn α β Set.univ (fun p ↦ U (p.1 - v * p.2)) := by
  intro α β v C₀ U; have hC₀ : C₀ = 1 := by norm_num [C₀, α, β, v]
  have hden_neg : ∀ z : ℝ, stobBacklundDen α β C₀ (-0.1) 0.5 (-5) 1 z < 0 := fun z ↦ by
    rw [hC₀, stobBacklundDen_apply]; set t := -5 + z; set u := Real.exp ((1 / 2 : ℝ) * t)
    have hu_pos : 0 < u := Real.exp_pos _
    have hp : Real.exp t = u ^ 2 := by dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (3 * t / 2) = u ^ 3 := by
      dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hD_eq : 2 * α * (0.5 * β + 2 * α * (-0.1) * 1) * Real.sinh (Real.sqrt 1 * t) + 2 * α *
        Real.sqrt 1 * (2 * α * 0.5 + (-0.1) * β) * Real.cosh (Real.sqrt 1 * t) - 1 * Real.exp
        (β * t / (2 * α)) * (β ^ 2 - 4 * α ^ 2 * 1) = (2 * u ^ 4 - 5 * u ^ 5 - 0.6) / u ^ 2 := by
      rw [Real.sqrt_one, one_mul, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hp, show β * t /
        (2 * α) = 3 * t / 2 by norm_num [α, β], h3]; dsimp only [α, β]; field_simp [hu_pos.ne']
      ring
    rw [hD_eq]; refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hu_pos)
    by_cases hu : (2 : ℝ) / 5 ≤ u
    · have := pow_nonneg hu_pos.le 4; nlinarith
    · push Not at hu; have := pow_lt_pow_left₀ hu hu_pos.le (by norm_num : 4 ≠ 0)
      have := pow_pos hu_pos 5; linarith
  have ⟨_, h21, h22, h23, _⟩ := stobBacklundSol_sol_on_den (α := α) (β := β) (v := v) (C₀ := C₀)
    (A₁ := -0.1) (A₂ := 0.5) (δ := -5) (lam := 1) one_ne_zero (by rw [hC₀]; exact zero_lt_one) rfl
  have hSuniv : {z : ℝ | stobBacklundDen α β C₀ (-0.1) 0.5 (-5) 1 z ≠ 0} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun z ↦ (hden_neg z).ne
  rw [hSuniv] at h21 h22 h23; rw [ODE.isLienardSolOn_univ_iff] at h22
  rw [show {p : ℝ × ℝ | p.1 - v * p.2 ∈ Set.univ} = Set.univ by ext p; simp] at h23
  exact ⟨hC₀, hden_neg, h21, h22, h23⟩

end Papers.arxiv_2609_06932
