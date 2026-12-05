module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Darche, Raphaël Assier, Sébastien
   Guenneau, Bruno Lombard, Marie Touboul, "Waves within a network of slowly time-modulated
   interfaces: time-dependent effective properties, reciprocity and high-order dispersion",
   arXiv:2603.27641 (v1), https://arxiv.org/abs/2603.27641. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27641.CellProblems
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Leading-Order Homogenization, Reciprocity, Impedance Matching, and Dissipation

Formalizes non-dimensionalization (Section 3.a), leading-order two-scale homogenization,
dimensionalized effective wave equation, limit cases, and reciprocity (Sections 3.b–3.c.2),
Remark 4 and impedance matching (Section 5.c), and the dissipative leading-order velocity-stress
model, zero-dissipation reduction, $2\times 2$ matrix form, and analytical relaxation operator
(Appendix A) of `main-unformat.tex` (`arXiv:2603.27641v1`).
-/

namespace Papers.arxiv_2603_27641

open scoped Topology Matrix
open Filter MeasureTheory Set

public section

/-! ### Private calculus and scaling helpers -/

private theorem hasDerivAt_scale_arg {f : ℝ → ℝ} {a b x : ℝ}
    (hf : DifferentiableAt ℝ f (x / b)) :
    HasDerivAt (fun ξ ↦ a * f (ξ / b)) ((a / b) * deriv f (x / b)) x := by
  have h1 := hf.hasDerivAt.comp x ((hasDerivAt_id x).div_const b)
  rw [show (a / b) * deriv f (x / b) = a * (deriv f (x / b) * (1 / b)) by ring]
  exact h1.const_mul a

private theorem hasDerivAt_neg_arg {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f (-x)) :
    HasDerivAt (fun ξ ↦ f (-ξ)) (-deriv f (-x)) x := by
  simpa [Function.comp_def] using hf.hasDerivAt.comp x (hasDerivAt_id x).neg

private theorem nondim_speed_props {kStar EStar ρStar cStar : ℝ}
    (hk : 0 < kStar) (hE : 0 < EStar) (hρ : 0 < ρStar)
    (hc : cStar = Real.sqrt (EStar / ρStar)) :
    0 < cStar ∧ cStar * cStar = EStar / ρStar ∧ kStar * cStar ≠ 0 ∧
      Real.sqrt (EStar * ρStar) = ρStar * cStar := by
  subst hc
  have hcPos := Real.sqrt_pos.mpr (div_pos hE hρ)
  have hprod : Real.sqrt (EStar * ρStar) = ρStar * Real.sqrt (EStar / ρStar) := by
    rw [Real.sqrt_div (le_of_lt hE), Real.sqrt_mul (le_of_lt hE)]
    have hsqρ := Real.mul_self_sqrt (le_of_lt hρ)
    have hsqρNe : Real.sqrt ρStar ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hρ)
    field_simp [hsqρNe]; nlinarith
  exact ⟨hcPos, Real.mul_self_sqrt (le_of_lt (div_pos hE hρ)),
    mul_ne_zero (ne_of_gt hk) (ne_of_gt hcPos), hprod⟩

private theorem partialX_rescaled {U : ℝ → ℝ → ℝ} {a k c X T : ℝ}
    (hk : k ≠ 0) (hc : c ≠ 0) (hUx : DifferentiableAt ℝ (fun ξ ↦ U ξ T) X) :
    partialX (fun x t ↦ a * U (x / k) (t / (k * c))) (k * X) (k * c * T) =
      (a / k) * partialX U X T := by
  have hx : k * X / k = X := mul_div_cancel_left₀ X hk
  rw [partialX_apply, partialX_apply, mul_div_cancel_left₀ T (mul_ne_zero hk hc),
    (hasDerivAt_scale_arg (f := fun ξ ↦ U ξ T) (by rwa [hx])).deriv, hx]

private theorem partialT_rescaled {U : ℝ → ℝ → ℝ} {a k c X T : ℝ}
    (hk : k ≠ 0) (hc : c ≠ 0) (hUt : DifferentiableAt ℝ (fun τ ↦ U X τ) T) :
    partialT (fun x t ↦ a * U (x / k) (t / (k * c))) (k * X) (k * c * T) =
      (a / (k * c)) * partialT U X T := by
  have ht : k * c * T / (k * c) = T := mul_div_cancel_left₀ T (mul_ne_zero hk hc)
  rw [partialT_apply, partialT_apply, mul_div_cancel_left₀ X hk,
    (hasDerivAt_scale_arg (f := fun τ ↦ U X τ) (by rwa [ht])).deriv, ht]

/-! ### Section 3.a: Non-dimensionalization equivalence -/

/-- **Section 3.a (`\label{EDPmicro-b}`, `\label{EDPadim}`)**: Hooke's law equivalence. -/
theorem nondim_hooke_iff {kStar EStar ρStar cStar h X T : ℝ}
    (hkStar : 0 < kStar) (hEStar : 0 < EStar) (hρStar : 0 < ρStar)
    (hcStar : cStar = Real.sqrt (EStar / ρStar)) {E : ℝ → ℝ} {U_h S_h : ℝ → ℝ → ℝ}
    (hUx : DifferentiableAt ℝ (fun ξ ↦ U_h ξ T) X) :
    (EStar⁻¹ * S_h ((kStar * X) / kStar) ((kStar * cStar * T) / (kStar * cStar)) =
      (E ((kStar * X) / (kStar * h)) / EStar) *
        partialX (fun x t ↦ kStar * U_h (x / kStar) (t / (kStar * cStar)))
          (kStar * X) (kStar * cStar * T)) ↔
      (S_h X T = E (X / h) * partialX U_h X T) := by
  rcases nondim_speed_props hkStar hEStar hρStar hcStar with ⟨hcPos, _, hkcNe, _⟩
  have hkNe := ne_of_gt hkStar
  rw [mul_div_cancel_left₀ X hkNe, mul_div_cancel_left₀ T hkcNe, mul_div_mul_left X h hkNe,
    partialX_rescaled (a := kStar) hkNe (ne_of_gt hcPos) hUx, div_self hkNe, one_mul,
    show E (X / h) / EStar * partialX U_h X T = EStar⁻¹ * (E (X / h) * partialX U_h X T) by ring]
  exact mul_right_inj' (inv_ne_zero (ne_of_gt hEStar))

/-- **Section 3.a (`\label{EDPmicro-a}`, `\label{EDPadim}`)**: Momentum equation equivalence. -/
theorem nondim_momentum_iff {kStar EStar ρStar cStar h X T : ℝ}
    (hkStar : 0 < kStar) (hEStar : 0 < EStar) (hρStar : 0 < ρStar)
    (hcStar : cStar = Real.sqrt (EStar / ρStar)) {ρ : ℝ → ℝ} {U_h S_h F : ℝ → ℝ → ℝ}
    (hUt : ∀ τ, DifferentiableAt ℝ (fun s ↦ U_h X s) τ)
    (hUtt : DifferentiableAt ℝ (fun τ ↦ partialT U_h X τ) T)
    (hSx : DifferentiableAt ℝ (fun ξ ↦ S_h ξ T) X) :
    let u_η := fun x t ↦ kStar * U_h (x / kStar) (t / (kStar * cStar))
    let σ_η := fun x t ↦ EStar⁻¹ * S_h (x / kStar) (t / (kStar * cStar))
    (partialT (fun x t ↦ (ρ (x / (kStar * h)) / ρStar) * partialT u_η x t)
        (kStar * X) (kStar * cStar * T) =
      partialX σ_η (kStar * X) (kStar * cStar * T) +
        (kStar * EStar)⁻¹ * F ((kStar * X) / kStar) ((kStar * cStar * T) / (kStar * cStar))) ↔
      (ρ (X / h) * partialTT U_h X T = partialX S_h X T + F X T) := by
  intro u_η σ_η
  rcases nondim_speed_props hkStar hEStar hρStar hcStar with ⟨hcPos, hcSq, hkcNe, _⟩
  have hkNe := ne_of_gt hkStar; have hENe := ne_of_gt hEStar
  have hρNe := ne_of_gt hρStar; have hcNe := ne_of_gt hcPos
  have htEq : kStar * cStar * T / (kStar * cStar) = T := mul_div_cancel_left₀ T hkcNe
  rw [partialT_apply, show (fun τ ↦ ρ (kStar * X / (kStar * h)) / ρStar *
      partialT u_η (kStar * X) τ) =
      fun τ ↦ (ρ (X / h) / ρStar * cStar⁻¹) * partialT U_h X (τ / (kStar * cStar)) from
      funext fun τ ↦ by
        have hd := partialT_rescaled (U := U_h) (a := kStar) (T := τ / (kStar * cStar))
          hkNe hcNe (hUt _)
        rw [mul_div_cancel₀ τ hkcNe] at hd
        rw [mul_div_mul_left X h hkNe, hd]; field_simp [hkNe, hcNe],
    (hasDerivAt_scale_arg (f := fun τ ↦ partialT U_h X τ) (by rwa [htEq])).deriv, htEq,
    show ρ (X / h) / ρStar * cStar⁻¹ / (kStar * cStar) * deriv (fun τ ↦ partialT U_h X τ) T =
      (kStar * EStar)⁻¹ * (ρ (X / h) * partialTT U_h X T) by
      rw [partialTT_apply, partialT_apply]
      calc ρ (X / h) / ρStar * cStar⁻¹ / (kStar * cStar) * deriv (fun τ ↦ partialT U_h X τ) T
          = ρ (X / h) / (kStar * ρStar * (cStar * cStar)) * deriv (fun τ ↦ partialT U_h X τ) T :=
            by field_simp [hρNe, hcNe, hkNe]
        _ = (kStar * EStar)⁻¹ * (ρ (X / h) * deriv (fun τ ↦ partialT U_h X τ) T) := by
            rw [hcSq]; field_simp [hρNe, hENe, hkNe],
    partialX_rescaled (a := EStar⁻¹) hkNe hcNe hSx, mul_div_cancel_left₀ X hkNe,
    show EStar⁻¹ / kStar * partialX S_h X T + (kStar * EStar)⁻¹ * F X T =
      (kStar * EStar)⁻¹ * (partialX S_h X T + F X T) by field_simp [hkNe, hENe]]
  exact mul_right_inj' (inv_ne_zero (mul_ne_zero hkNe hENe))

/-- **Section 3.a–3.b (`\label{E0R0}`)**: Scaling relation between $\rho_0(T)$ and $\alpha_0(t)$. -/
theorem effectiveRho0_eq_nondim {N : ℕ} {h ρStar kStar cStar T : ℝ}
    (hρStar : ρStar ≠ 0) (hkStar : kStar ≠ 0) (hcStar : cStar ≠ 0)
    (ρ : ℝ → ℝ) (M : Fin N → ℝ → ℝ) :
    effectiveRho0 h ρ M T =
      ρStar * effectiveAlpha0 (fun y ↦ ρ y / ρStar)
        (fun ℓ t ↦ M ℓ (t / (kStar * cStar)) / (ρStar * h)) (kStar * cStar * T) := by
  rw [effectiveRho0_def, effectiveAlpha0_def,
    show cellMean (fun y ↦ ρ y / ρStar) = ρStar⁻¹ * cellMean ρ by
      rw [← cellMean_const_mul]; congr 1; funext y; ring,
    show (∑ ℓ : Fin N, M ℓ (kStar * cStar * T / (kStar * cStar)) / (ρStar * h)) =
      ρStar⁻¹ * (h⁻¹ * ∑ ℓ : Fin N, M ℓ T) by
      rw [mul_div_cancel_left₀ T (mul_ne_zero hkStar hcStar), Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [div_eq_mul_inv, mul_inv]; ring,
    ← mul_add, ← mul_assoc, mul_inv_cancel₀ hρStar, one_mul]

/-- **Section 3.a–3.b (`\label{E0R0}`, `\label{Beta0}`)**: Scaling between $E_0(T)$ and
$\beta_0(t)$. -/
theorem effectiveE0_eq_nondim {N : ℕ} {h EStar kStar cStar T : ℝ}
    (hEStar : EStar ≠ 0) (hkStar : kStar ≠ 0) (hcStar : cStar ≠ 0)
    (E : ℝ → ℝ) (C : Fin N → ℝ → ℝ) :
    effectiveE0 h E C T =
      EStar * effectiveBeta0 (fun y ↦ E y / EStar)
        (fun ℓ t ↦ C ℓ (t / (kStar * cStar)) * EStar / h) (kStar * cStar * T) := by
  rw [effectiveE0_def, effectiveInvE0_def, effectiveBeta0_def,
    show cellMean (fun y ↦ (E y / EStar)⁻¹) = EStar * cellMean (fun y ↦ (E y)⁻¹) by
      rw [← cellMean_const_mul]; congr 1; funext y; rw [inv_div, div_eq_mul_inv],
    show (∑ ℓ : Fin N, C ℓ (kStar * cStar * T / (kStar * cStar)) * EStar / h) =
      EStar * (h⁻¹ * ∑ ℓ : Fin N, C ℓ T) by
      rw [mul_div_cancel_left₀ T (mul_ne_zero hkStar hcStar), Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring,
    ← mul_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ hEStar, one_mul]

/-! ### Section 3.b: Leading-order two-scale homogenization cascade -/

/-- **Order $\mathcal{O}(\eta^{-2})$ (`\label{JC_o0}`, `\label{macro_v0_sigma_0}`)**: Any
`PiecewiseC1` solution $u_0$ of the $\mathcal{O}(\eta^{-2})$ cell problem is constant in $y$. -/
theorem order_neg2_indep_of_y {N : ℕ} {P : InterfacePartition N}
    {β u0 : ℝ → ℝ} {c : Fin N → ℝ}
    (hu0 : PiecewiseC1 P u0) (hflux : PiecewiseC1 P (fun y ↦ β y * deriv u0 y))
    (hβ : PiecewiseCont P β) {m : ℝ} (hm : 0 < m) (hβ_bound : ∀ y, m ≤ β y)
    (hc : ∀ ℓ : Fin N, 0 ≤ c ℓ)
    (hode : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, deriv (fun z ↦ β z * deriv u0 z) y = 0)
    (hjump_u : ∀ ℓ : Fin N,
      jump u0 (P.pos ℓ) = c ℓ * ifaceMean (fun z ↦ β z * deriv u0 z) (P.pos ℓ))
    (hjump_s : ∀ ℓ : Fin N, jump (fun z ↦ β z * deriv u0 z) (P.pos ℓ) = 0) :
    ∃ uBar0 : ℝ,
      (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, u0 y = uBar0) ∧ cellMean u0 = uBar0 := by
  rcases hflux.eq_const_of_deriv_zero_jump_zero hode hjump_s with ⟨C, hC_sub, _, hC_mean, _⟩
  have hdu0 : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, deriv u0 y = C * (β y)⁻¹ := fun ℓ y hy ↦ by
    have hβne : β y ≠ 0 := ne_of_gt (lt_of_lt_of_le hm (hβ_bound y))
    calc deriv u0 y = (β y * deriv u0 y) * (β y)⁻¹ := by field_simp [hβne]
      _ = C * (β y)⁻¹ := by rw [hC_sub ℓ y hy]
  have hm1 : cellMean (deriv u0) = C * cellMean (fun y ↦ (β y)⁻¹) := by
    rw [← cellMean_const_mul C]
    exact cellMean_congr_subintervals hu0.deriv_piecewiseCont
      ((hβ.inv_of_pos_bound hm hβ_bound).const_mul C) hdu0
  have hm2 : cellMean (deriv u0) = -(∑ ℓ : Fin N, c ℓ) * C := by
    rw [cellMean_deriv hu0, neg_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hjump_u ℓ, hC_mean ℓ]
  have hC0 : C = 0 := (mul_eq_zero.mp (by linarith :
    C * (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ) = 0)).resolve_right
      (ne_of_gt (cellMean_inv_add_sum_pos hβ hm hβ_bound hc))
  subst hC0
  rcases hu0.eq_const_of_deriv_zero_jump_zero (fun ℓ y hy ↦ by simpa using hdu0 ℓ y hy)
      (fun ℓ ↦ by rw [hjump_u ℓ, hC_mean ℓ, mul_zero]) with ⟨uBar0, hSub, _, _, hMean⟩
  exact ⟨uBar0, hSub, hMean⟩

/-- **Order $\mathcal{O}(\eta^{-1})$ (`\label{JC_o1}`, `\label{form_u1}`)**: If $p_1$ solves
$(\mathscr{P}_1)$, then $u_1(y) = \overline{u}_1 + p_1(y) g_x$ solves the $\mathcal{O}(\eta^{-1})$
cell problem with $\langle u_1 \rangle = \overline{u}_1$. -/
theorem order_neg1_representation {N : ℕ} {P : InterfacePartition N}
    {β p₁ : ℝ → ℝ} {c : Fin N → ℝ}
    (hp₁ : SolvesCellP1 P β c p₁) (hβ : PiecewiseCont P β) (u1Bar g_x : ℝ) :
    let u1 : ℝ → ℝ := fun y ↦ u1Bar + p₁ y * g_x
    PiecewiseC1 P u1 ∧ PiecewiseC1 P (fun y ↦ β y * (g_x + deriv u1 y)) ∧
    (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, deriv (fun z ↦ β z * (g_x + deriv u1 z)) y = 0) ∧
    (∀ ℓ : Fin N,
      jump u1 (P.pos ℓ) = c ℓ * ifaceMean (fun z ↦ β z * (g_x + deriv u1 z)) (P.pos ℓ)) ∧
    (∀ ℓ : Fin N, jump (fun z ↦ β z * (g_x + deriv u1 z)) (P.pos ℓ) = 0) ∧
    cellMean u1 = u1Bar := by
  intro u1; rw [solvesCellP1_iff] at hp₁
  have hu1_eq : u1 = fun y ↦ u1Bar + g_x * p₁ y := funext fun y ↦ by dsimp only [u1]; ring
  have hu1_c1 : PiecewiseC1 P u1 := by
    rw [hu1_eq]; exact (piecewiseC1_const P u1Bar).add (hp₁.reg.const_mul g_x)
  have hflux_eq : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      β y * (g_x + deriv u1 y) = g_x * (β y * (1 + deriv p₁ y)) := fun ℓ y hy ↦ by
    have hdp := (hp₁.reg.differentiableOn ℓ).differentiableAt ((P.isOpen_subinterval ℓ).mem_nhds hy)
    rw [show deriv u1 y = g_x * deriv p₁ y by
      rw [hu1_eq]; exact ((hdp.hasDerivAt.const_mul g_x).const_add u1Bar).deriv]; ring
  have hflux_sc := hp₁.flux_reg.const_mul g_x
  have hflux_pc : PiecewiseCont P (fun y ↦ β y * (g_x + deriv u1 y)) :=
    hflux_sc.toPiecewiseCont.congr_subintervals
      (fun y ↦ by simp [hβ.periodic y, periodic_deriv hu1_c1.toPiecewiseCont.periodic y]) hflux_eq
  have hev : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      (fun z ↦ β z * (g_x + deriv u1 z)) =ᶠ[𝓝 y] (fun z ↦ g_x * (β z * (1 + deriv p₁ z))) :=
    fun ℓ y hy ↦ Filter.eventually_of_mem ((P.isOpen_subinterval ℓ).mem_nhds hy) (hflux_eq ℓ)
  refine ⟨hu1_c1, ⟨hflux_pc,
    fun ℓ y hy ↦ (((hflux_sc.differentiableOn ℓ).differentiableAt
      ((P.isOpen_subinterval ℓ).mem_nhds hy)).congr_of_eventuallyEq
      (hev ℓ y hy)).differentiableWithinAt,
    hflux_sc.deriv_piecewiseCont.congr_subintervals (periodic_deriv hflux_pc.periodic)
      (fun ℓ y hy ↦ (hev ℓ y hy).deriv_eq)⟩,
    fun ℓ y hy ↦ by
      have hode := hp₁.ode ℓ y hy; rw [add_zero] at hode
      rw [(hev ℓ y hy).deriv_eq, deriv_const_mul g_x ((hp₁.flux_reg.differentiableOn ℓ
        ).differentiableAt ((P.isOpen_subinterval ℓ).mem_nhds hy)), hode, mul_zero],
    fun ℓ ↦ by
      have hjp := hp₁.jump_val ℓ; rw [zero_add] at hjp
      rw [hu1_eq, jump_add_pos (piecewiseCont_const P u1Bar)
          (hp₁.reg.toPiecewiseCont.const_mul g_x) ℓ, jump_const, zero_add,
        jump_const_mul_pos g_x hp₁.reg.toPiecewiseCont ℓ, ← hu1_eq,
        (jump_congr_subintervals hflux_pc hflux_sc.toPiecewiseCont hflux_eq ℓ).2,
        ifaceMean_const_mul_pos g_x hp₁.flux_reg.toPiecewiseCont ℓ, hjp]; ring,
    fun ℓ ↦ by
      rw [(jump_congr_subintervals hflux_pc hflux_sc.toPiecewiseCont hflux_eq ℓ).1,
        jump_const_mul_pos g_x hp₁.flux_reg.toPiecewiseCont ℓ, hp₁.jump_flux ℓ, mul_zero],
    by rw [hu1_eq, cellMean_add (piecewiseCont_const P u1Bar)
        (hp₁.reg.toPiecewiseCont.const_mul g_x), cellMean_const, cellMean_const_mul,
        hp₁.mean_zero, mul_zero, add_zero]⟩

/-- Derivative of $\alpha_0(t) = \langle \alpha \rangle + \sum_\ell m_\ell(t)$. -/
theorem hasDerivAt_effectiveAlpha0 {N : ℕ} {α : ℝ → ℝ} {m : Fin N → ℝ → ℝ} {t : ℝ}
    (hm_diff : ∀ ℓ : Fin N, DifferentiableAt ℝ (m ℓ) t) :
    HasDerivAt (effectiveAlpha0 α m) (∑ ℓ : Fin N, deriv (m ℓ) t) t := by
  rw [show effectiveAlpha0 α m = fun τ ↦ cellMean α + ∑ ℓ : Fin N, m ℓ τ
    from funext fun τ ↦ effectiveAlpha0_def α m τ]
  exact (HasDerivAt.fun_sum fun ℓ _ ↦ (hm_diff ℓ).hasDerivAt).const_add (cellMean α)

/-- **Order $\mathcal{O}(\eta^0)$ averaging (`\label{JC_o2}`, `\label{WaveAdim0}`)**: Averaging
the $\mathcal{O}(\eta^0)$ bulk PDE yields the leading-order effective wave equation. -/
theorem leading_order_effective_wave_eq {N : ℕ} {P : InterfacePartition N}
    {α β p₁ σ1 : ℝ → ℝ} {c m : Fin N → ℝ → ℝ} {t u0_t u0_tt u0_xx f : ℝ}
    (hα : PiecewiseCont P α) (hβ : PiecewiseCont P β)
    {mβ : ℝ} (hmβ : 0 < mβ) (hβ_bound : ∀ y, mβ ≤ β y) (hc : ∀ ℓ : Fin N, 0 ≤ c ℓ t)
    (hm_diff : ∀ ℓ : Fin N, DifferentiableAt ℝ (m ℓ) t)
    (hp₁ : SolvesCellP1 P β (fun ℓ ↦ c ℓ t) p₁) (hσ1 : PiecewiseC1 P σ1)
    (hpde : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      α y * u0_tt = deriv σ1 y + β y * (1 + deriv p₁ y) * u0_xx + f)
    (hjump : ∀ ℓ : Fin N, jump σ1 (P.pos ℓ) = deriv (m ℓ) t * u0_t + m ℓ t * u0_tt) :
    deriv (effectiveAlpha0 α m) t * u0_t + effectiveAlpha0 α m t * u0_tt -
      effectiveBeta0 β c t * u0_xx = f := by
  have hp₁' := (solvesCellP1_iff P β (fun ℓ ↦ c ℓ t) p₁).mp hp₁
  have hflux_pc := hp₁'.flux_reg.toPiecewiseCont.mul (piecewiseCont_const P u0_xx)
  have havg := cellMean_congr_subintervals (hα.mul (piecewiseCont_const P u0_tt))
    ((hσ1.deriv_piecewiseCont.add hflux_pc).add (piecewiseCont_const P f)) hpde
  rw [show (fun y ↦ α y * u0_tt) = fun y ↦ u0_tt * α y from funext fun y ↦ mul_comm _ _,
    cellMean_const_mul, cellMean_add (hσ1.deriv_piecewiseCont.add hflux_pc)
      (piecewiseCont_const P f), cellMean_add hσ1.deriv_piecewiseCont hflux_pc,
    show (fun y ↦ β y * (1 + deriv p₁ y) * u0_xx) = fun y ↦ u0_xx * (β y * (1 + deriv p₁ y))
      from funext fun y ↦ mul_comm _ _, cellMean_const_mul,
    (hp₁.characterization hβ hmβ hβ_bound hc).2.2.2.2, ← effectiveBeta0_def, cellMean_const,
    cellMean_deriv hσ1, show (∑ ℓ : Fin N, jump σ1 (P.pos ℓ)) =
      (∑ ℓ : Fin N, deriv (m ℓ) t) * u0_t + (∑ ℓ : Fin N, m ℓ t) * u0_tt by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ hjump ℓ] at havg
  rw [(hasDerivAt_effectiveAlpha0 hm_diff).deriv, effectiveAlpha0_def]; linarith

/-- **Order $\mathcal{O}(\eta^0)$ divergence form (`\label{WaveAdim0}`)**:
$\partial_t(\alpha_0(t)\partial_t \overline{u}_0) - \beta_0(t)\partial_{xx}^2 \overline{u}_0 = f$.
-/
theorem leading_order_effective_wave_eq_div {N : ℕ} {P : InterfacePartition N}
    {α β p₁ σ1 : ℝ → ℝ} {c m : Fin N → ℝ → ℝ} {uBar0 : ℝ → ℝ → ℝ} {x t f : ℝ}
    (hα : PiecewiseCont P α) (hβ : PiecewiseCont P β)
    {mβ : ℝ} (hmβ : 0 < mβ) (hβ_bound : ∀ y, mβ ≤ β y) (hc : ∀ ℓ : Fin N, 0 ≤ c ℓ t)
    (hm_diff : ∀ ℓ : Fin N, DifferentiableAt ℝ (m ℓ) t)
    (hu0_diff : DifferentiableAt ℝ (fun τ ↦ partialT uBar0 x τ) t)
    (hp₁ : SolvesCellP1 P β (fun ℓ ↦ c ℓ t) p₁) (hσ1 : PiecewiseC1 P σ1)
    (hpde : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      α y * partialTT uBar0 x t =
        deriv σ1 y + β y * (1 + deriv p₁ y) * partialXX uBar0 x t + f)
    (hjump : ∀ ℓ : Fin N,
      jump σ1 (P.pos ℓ) = deriv (m ℓ) t * partialT uBar0 x t + m ℓ t * partialTT uBar0 x t) :
    deriv (fun τ ↦ effectiveAlpha0 α m τ * partialT uBar0 x τ) t -
      effectiveBeta0 β c t * partialXX uBar0 x t = f := by
  rw [deriv_fun_mul (hasDerivAt_effectiveAlpha0 hm_diff).differentiableAt hu0_diff,
    ← partialT_apply, ← partialTT_apply]
  exact leading_order_effective_wave_eq hα hβ hmβ hβ_bound hc hm_diff hp₁ hσ1 hpde hjump

/-- **Section 3.b (`\label{WaveAdim0}`, `\label{leading_order_dim}`)**: Equivalence between the
non-dimensionalized and dimensionalized leading-order effective wave equations. -/
theorem nondim_leading_order_iff {N : ℕ} {kStar EStar ρStar cStar h X T : ℝ}
    (hkStar : 0 < kStar) (hEStar : 0 < EStar) (hρStar : 0 < ρStar)
    (hcStar : cStar = Real.sqrt (EStar / ρStar))
    {ρ E : ℝ → ℝ} {M C : Fin N → ℝ → ℝ} {UBar0 F : ℝ → ℝ → ℝ}
    (hUt : ∀ τ, DifferentiableAt ℝ (fun s ↦ UBar0 X s) τ)
    (hFluxT : DifferentiableAt ℝ (fun τ ↦ effectiveRho0 h ρ M τ * partialT UBar0 X τ) T)
    (hUx : ∀ ξ, DifferentiableAt ℝ (fun s ↦ UBar0 s T) ξ)
    (hUxx : DifferentiableAt ℝ (fun ξ ↦ partialX UBar0 ξ T) X) :
    let m := fun ℓ t ↦ M ℓ (t / (kStar * cStar)) / (ρStar * h)
    let c := fun ℓ t ↦ C ℓ (t / (kStar * cStar)) * EStar / h
    let uBar0 := fun x t ↦ kStar * UBar0 (x / kStar) (t / (kStar * cStar))
    (deriv (fun τ ↦ effectiveAlpha0 (fun y ↦ ρ y / ρStar) m τ * partialT uBar0 (kStar * X) τ)
          (kStar * cStar * T) -
        effectiveBeta0 (fun y ↦ E y / EStar) c (kStar * cStar * T) *
          partialXX uBar0 (kStar * X) (kStar * cStar * T) =
        (kStar * EStar)⁻¹ * F ((kStar * X) / kStar) ((kStar * cStar * T) / (kStar * cStar))) ↔
      (deriv (fun τ ↦ effectiveRho0 h ρ M τ * partialT UBar0 X τ) T =
        effectiveE0 h E C T * partialXX UBar0 X T + F X T) := by
  intro m c uBar0
  rcases nondim_speed_props hkStar hEStar hρStar hcStar with ⟨hcPos, hcSq, hkcNe, _⟩
  have hkNe := ne_of_gt hkStar; have hENe := ne_of_gt hEStar
  have hρNe := ne_of_gt hρStar; have hcNe := ne_of_gt hcPos
  have hxEq : kStar * X / kStar = X := mul_div_cancel_left₀ X hkNe
  have htEq : kStar * cStar * T / (kStar * cStar) = T := mul_div_cancel_left₀ T hkcNe
  rw [show deriv (fun τ ↦ effectiveAlpha0 (fun y ↦ ρ y / ρStar) m τ *
        partialT uBar0 (kStar * X) τ) (kStar * cStar * T) =
      (kStar * EStar)⁻¹ * deriv (fun τ ↦ effectiveRho0 h ρ M τ * partialT UBar0 X τ) T by
      rw [show (fun τ ↦ effectiveAlpha0 (fun y ↦ ρ y / ρStar) m τ * partialT uBar0 (kStar * X) τ) =
          fun τ ↦ (ρStar * cStar)⁻¹ *
            (effectiveRho0 h ρ M (τ / (kStar * cStar)) * partialT UBar0 X (τ / (kStar * cStar)))
          from funext fun τ ↦ by
            have hα := effectiveRho0_eq_nondim (h := h) hρNe hkNe hcNe ρ M
              (T := τ / (kStar * cStar))
            have hdu := partialT_rescaled (U := UBar0) (a := kStar) (T := τ / (kStar * cStar))
              hkNe hcNe (hUt _)
            rw [mul_div_cancel₀ τ hkcNe] at hα hdu
            rw [hα, hdu]; dsimp only [m]; field_simp [hρNe, hkNe, hcNe],
        (hasDerivAt_scale_arg (f := fun τ ↦ effectiveRho0 h ρ M τ * partialT UBar0 X τ)
          (by rwa [htEq])).deriv, htEq]
      congr 1
      calc (ρStar * cStar)⁻¹ / (kStar * cStar)
          = (kStar * ρStar * (cStar * cStar))⁻¹ := by field_simp [hρNe, hcNe, hkNe]
        _ = (kStar * EStar)⁻¹ := by rw [hcSq]; field_simp [hρNe, hENe, hkNe],
    show partialXX uBar0 (kStar * X) (kStar * cStar * T) = kStar⁻¹ * partialXX UBar0 X T by
      rw [partialXX_apply, partialX_apply, partialXX_apply, partialX_apply,
        show (fun ξ ↦ partialX uBar0 ξ (kStar * cStar * T)) =
          fun ξ ↦ 1 * partialX UBar0 (ξ / kStar) T from funext fun ξ ↦ by
            have hdx := partialX_rescaled (U := UBar0) (a := kStar) (X := ξ / kStar) hkNe hcNe
              (hUx _)
            rw [mul_div_cancel₀ ξ hkNe, div_self hkNe, one_mul] at hdx; rw [one_mul, hdx],
        (hasDerivAt_scale_arg (f := fun ξ ↦ partialX UBar0 ξ T) (by rwa [hxEq])).deriv, hxEq,
        one_div],
    hxEq, htEq,
    show effectiveBeta0 (fun y ↦ E y / EStar) c (kStar * cStar * T) =
      EStar⁻¹ * effectiveE0 h E C T by
      rw [effectiveE0_eq_nondim (h := h) hENe hkNe hcNe E C (T := T), ← mul_assoc,
        inv_mul_cancel₀ hENe, one_mul],
    show EStar⁻¹ * effectiveE0 h E C T * (kStar⁻¹ * partialXX UBar0 X T) =
      (kStar * EStar)⁻¹ * (effectiveE0 h E C T * partialXX UBar0 X T) by rw [mul_inv]; ring,
    ← mul_sub, mul_right_inj' (inv_ne_zero (mul_ne_zero hkNe hENe))]
  exact sub_eq_iff_eq_add'

/-- **Section 3.b limit case 1**: Perfect contact ($M_\ell = 0$) gives
$\rho_0(T) = \langle \rho \rangle$. -/
theorem effectiveRho0_perfect_contact {N : ℕ} (h : ℝ) (ρ : ℝ → ℝ) (T : ℝ) :
    effectiveRho0 h ρ (0 : Fin N → ℝ → ℝ) T = cellMean ρ := by rw [effectiveRho0_def]; simp

/-- **Section 3.b limit case 1**: Perfect contact ($C_\ell = 0$) gives
$1 / E_0(T) = \langle 1 / E \rangle$. -/
theorem effectiveInvE0_perfect_contact {N : ℕ} (h : ℝ) (E : ℝ → ℝ) (T : ℝ) :
    effectiveInvE0 h E (0 : Fin N → ℝ → ℝ) T = cellMean (fun y ↦ (E y)⁻¹) := by
  rw [effectiveInvE0_def]; simp

/-- **Section 3.b limit case 2**: Single interface ($N = 1$) gives
$\rho_0(T) = \langle \rho \rangle + M_1(T) / h$. -/
theorem effectiveRho0_single (h : ℝ) (ρ : ℝ → ℝ) (M : Fin 1 → ℝ → ℝ) (T : ℝ) :
    effectiveRho0 h ρ M T = cellMean ρ + M 0 T / h := by
  rw [effectiveRho0_def, Fin.sum_univ_one]; ring

/-- **Section 3.b limit case 2**: Single interface ($N = 1$) gives
$1 / E_0(T) = \langle 1 / E \rangle + C_1(T) / h$. -/
theorem effectiveInvE0_single (h : ℝ) (E : ℝ → ℝ) (C : Fin 1 → ℝ → ℝ) (T : ℝ) :
    effectiveInvE0 h E C T = cellMean (fun y ↦ (E y)⁻¹) + C 0 T / h := by
  rw [effectiveInvE0_def, Fin.sum_univ_one]; ring

/-- **Section 3.c.2 (`\label{Sec:Reciprocity}`)**: Leading-order reciprocity under $X \mapsto -X$.
-/
theorem leading_order_reciprocity {N : ℕ} {h : ℝ} {ρ E : ℝ → ℝ} {M C : Fin N → ℝ → ℝ}
    {UBar0 F : ℝ → ℝ → ℝ}
    (hUx : ∀ X T, DifferentiableAt ℝ (fun ξ ↦ UBar0 ξ T) X)
    (hUxx : ∀ X T, DifferentiableAt ℝ (fun ξ ↦ partialX UBar0 ξ T) X)
    (hpde : ∀ X T,
      deriv (fun τ ↦ effectiveRho0 h ρ M τ * partialT UBar0 X τ) T =
        effectiveE0 h E C T * partialXX UBar0 X T + F X T) :
    ∀ X T,
      deriv (fun τ ↦ effectiveRho0 h ρ M τ * partialT (fun ξ τ ↦ UBar0 (-ξ) τ) X τ) T =
        effectiveE0 h E C T * partialXX (fun ξ τ ↦ UBar0 (-ξ) τ) X T + F (-X) T := by
  intro X T
  rw [show partialXX (fun s τ ↦ UBar0 (-s) τ) X T = partialXX UBar0 (-X) T by
      rw [partialXX_apply, partialX_apply, partialXX_apply, partialX_apply,
        show (fun ξ ↦ partialX (fun s τ ↦ UBar0 (-s) τ) ξ T) = fun ξ ↦ -partialX UBar0 (-ξ) T from
          funext fun ξ ↦ by
            rw [partialX_apply, partialX_apply]
            exact (hasDerivAt_neg_arg (f := fun s ↦ UBar0 s T) (hUx (-ξ) T)).deriv]
      simpa [Pi.neg_apply] using
        ((hasDerivAt_neg_arg (f := fun s ↦ partialX UBar0 s T) (hUxx (-X) T)).neg).deriv,
    show (fun τ ↦ effectiveRho0 h ρ M τ * partialT (fun ξ τ ↦ UBar0 (-ξ) τ) X τ) =
      fun τ ↦ effectiveRho0 h ρ M τ * partialT UBar0 (-X) τ
      from funext fun τ ↦ by rw [partialT_apply, partialT_apply]]
  exact hpde (-X) T

/-! ### Section 5.c: Remark 4 and Impedance Matching -/

/-- **Remark 4 (`\label{E0R0_impedance}`, `\label{EReff}`, density)**: Sinusoidal single-interface
effective density $\rho_0(T) = \overline{\rho}(1 + \varepsilon_\rho \sin(\Omega_m T))$. -/
theorem effectiveRho0_sinusoidal_single {h ρb MBar εM Ωm T : ℝ}
    (hh : 0 < h) (hρb : 0 < ρb) (hMBar : 0 ≤ MBar) :
    effectiveRho0 h (fun _ ↦ ρb)
        (fun (_ : Fin 1) τ ↦ MBar * (1 + εM * Real.sin (Ωm * τ))) T =
      (ρb + MBar / h) * (1 + (MBar * εM / (MBar + ρb * h)) * Real.sin (Ωm * T)) := by
  rw [effectiveRho0_single, cellMean_const]
  have hhNe := ne_of_gt hh; have hden : MBar + ρb * h ≠ 0 := ne_of_gt (by nlinarith)
  field_simp [hhNe, hden]; ring

/-- **Remark 4 (`\label{E0R0_impedance}`, `\label{EReff}`, compliance)**: Sinusoidal
single-interface compliance $1/E_0(T) = \overline{E}^{-1}(1 + \varepsilon_E \sin(\Omega_m T))$. -/
theorem effectiveInvE0_sinusoidal_single {h Eb CBar εC Ωm T : ℝ}
    (hh : 0 < h) (hEb : 0 < Eb) (hCBar : 0 ≤ CBar) :
    effectiveInvE0 h (fun _ ↦ Eb)
        (fun (_ : Fin 1) τ ↦ CBar * (1 + εC * Real.sin (Ωm * τ))) T =
      (Eb * h / (CBar * Eb + h))⁻¹ *
        (1 + (CBar * Eb * εC / (CBar * Eb + h)) * Real.sin (Ωm * T)) := by
  rw [effectiveInvE0_single, cellMean_const]
  have hhNe := ne_of_gt hh; have hENe := ne_of_gt hEb
  have hden : CBar * Eb + h ≠ 0 := ne_of_gt (by nlinarith)
  field_simp [hhNe, hENe, hden]; ring

/-- **Section 5.c (`\label{eq:impedance_matching}`)**: Impedance matching implies
$\varepsilon_\rho = \varepsilon_E$ and constant squared impedance $\rho_0(T) E_0(T) = \rho_b E_b$.
-/
theorem impedance_matching_single {h ρb Eb MBar CBar εM εC Ωm T : ℝ}
    (hh : 0 < h) (hρb : 0 < ρb) (hEb : 0 < Eb) (hCBar : 0 ≤ CBar)
    (hM : MBar = ρb * Eb * CBar) (hε : εM = εC)
    (hmod : 1 + (CBar * Eb * εC / (CBar * Eb + h)) * Real.sin (Ωm * T) ≠ 0) :
    MBar * εM / (MBar + ρb * h) = CBar * Eb * εC / (CBar * Eb + h) ∧
    effectiveRho0 h (fun _ ↦ ρb)
        (fun (_ : Fin 1) τ ↦ MBar * (1 + εM * Real.sin (Ωm * τ))) T *
      effectiveE0 h (fun _ ↦ Eb)
        (fun (_ : Fin 1) τ ↦ CBar * (1 + εC * Real.sin (Ωm * τ))) T = ρb * Eb := by
  have hMBar : 0 ≤ MBar := by rw [hM]; positivity
  have hhNe := ne_of_gt hh; have hden2 : CBar * Eb + h ≠ 0 := ne_of_gt (by nlinarith)
  have hε_eq : MBar * εM / (MBar + ρb * h) = CBar * Eb * εC / (CBar * Eb + h) := by
    rw [hM, hε]; have hden1 : ρb * Eb * CBar + ρb * h ≠ 0 := ne_of_gt (by nlinarith)
    field_simp [hden1, hden2]
  refine ⟨hε_eq, ?_⟩
  rw [effectiveE0_def, effectiveRho0_sinusoidal_single hh hρb hMBar,
    effectiveInvE0_sinusoidal_single hh hEb hCBar, hε_eq, mul_inv, inv_inv]
  set s := 1 + CBar * Eb * εC / (CBar * Eb + h) * Real.sin (Ωm * T)
  calc (ρb + MBar / h) * s * (Eb * h / (CBar * Eb + h) * s⁻¹)
      = (ρb + MBar / h) * (Eb * h / (CBar * Eb + h)) * (s * s⁻¹) := by ring
    _ = ρb * Eb := by
        rw [mul_inv_cancel₀ hmod, mul_one, hM]; field_simp [hhNe, hden2]; ring

/-! ### Appendix A: Leading-order homogenization with dissipation -/

/-- **Appendix A, order $\mathcal{O}(\eta^{-1})$ (`\label{macro_v0_sigma_0vs}`)**: Jump-free
`PiecewiseC1` fields $v_0, \sigma_0$ with zero subinterval derivatives are constant in $y$. -/
theorem dissip_order_neg1_indep_of_y {N : ℕ} {P : InterfacePartition N} {v0 σ0 : ℝ → ℝ}
    (hv0 : PiecewiseC1 P v0) (hσ0 : PiecewiseC1 P σ0)
    (hdv : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, deriv v0 y = 0)
    (hdσ : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, deriv σ0 y = 0)
    (hjv : ∀ ℓ : Fin N, jump v0 (P.pos ℓ) = 0)
    (hjσ : ∀ ℓ : Fin N, jump σ0 (P.pos ℓ) = 0) :
    (∃ vBar0 : ℝ, (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, v0 y = vBar0) ∧ cellMean v0 = vBar0) ∧
    (∃ σBar0 : ℝ, (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, σ0 y = σBar0) ∧ cellMean σ0 = σBar0) := by
  rcases hv0.eq_const_of_deriv_zero_jump_zero hdv hjv with ⟨vBar0, hvSub, _, _, hvMean⟩
  rcases hσ0.eq_const_of_deriv_zero_jump_zero hdσ hjσ with ⟨σBar0, hσSub, _, _, hσMean⟩
  exact ⟨⟨vBar0, hvSub, hvMean⟩, ⟨σBar0, hσSub, hσMean⟩⟩

/-- **Appendix A (`\label{pb_cell_P2vs}`, `\label{Gamma0Defvs}`)**: Any solution $Q$ of
$(\mathscr{Q})$ satisfies $\beta \partial_y Q = \langle \beta \partial_y Q \rangle =
\gamma_{c,0}(t)$. -/
theorem cellMean_cellQ_eq_effectiveGammaC0 {N : ℕ} {P : InterfacePartition N}
    {β q : ℝ → ℝ} {c qC : Fin N → ℝ → ℝ} {t : ℝ}
    (hq : SolvesCellQ P β (fun ℓ ↦ c ℓ t) (fun ℓ ↦ deriv (c ℓ) t) (fun ℓ ↦ qC ℓ t) q)
    (hβ : PiecewiseCont P β) {mβ : ℝ} (hmβ : 0 < mβ) (hβ_bound : ∀ y, mβ ≤ β y)
    (hc : ∀ ℓ : Fin N, 0 ≤ c ℓ t) :
    (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, β y * deriv q y = effectiveGammaC0 β c qC t) ∧
    cellMean (fun y ↦ β y * deriv q y) = effectiveGammaC0 β c qC t := by
  rw [effectiveGammaC0_def, effectiveBeta0_def]; exact hq.characterization hβ hmβ hβ_bound hc

/-- **Appendix A (`\label{effective_zero_non_dimvs}`)**: Averaging the $\mathcal{O}(\eta^0)$
dissipative velocity-stress PDEs yields both equations of `effective_zero_non_dimvs`. -/
theorem dissip_leading_order_effective_system {N : ℕ} {P : InterfacePartition N}
    {α β p₁ q σ1 : ℝ → ℝ} {c m qC qM : Fin N → ℝ → ℝ}
    {vBar0 σBar0 : ℝ → ℝ → ℝ} {x t v1Bar f : ℝ}
    (hα : PiecewiseCont P α) (hβ : PiecewiseCont P β)
    {mβ : ℝ} (hmβ : 0 < mβ) (hβ_bound : ∀ y, mβ ≤ β y) (hc : ∀ ℓ : Fin N, 0 ≤ c ℓ t)
    (hm_diff : ∀ ℓ : Fin N, DifferentiableAt ℝ (m ℓ) t)
    (hv0_diff : DifferentiableAt ℝ (fun τ ↦ vBar0 x τ) t)
    (hp₁ : SolvesCellP1 P β (fun ℓ ↦ c ℓ t) p₁)
    (hq : SolvesCellQ P β (fun ℓ ↦ c ℓ t) (fun ℓ ↦ deriv (c ℓ) t) (fun ℓ ↦ qC ℓ t) q)
    (hσ1 : PiecewiseC1 P σ1)
    (hmom : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      α y * partialT vBar0 x t = partialX σBar0 x t + deriv σ1 y + f)
    (hjump_σ1 : ∀ ℓ : Fin N,
      jump σ1 (P.pos ℓ) =
        deriv (m ℓ) t * vBar0 x t + m ℓ t * partialT vBar0 x t + qM ℓ t * vBar0 x t)
    (hconst : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      partialT σBar0 x t =
        β y * (partialX vBar0 x t +
          deriv (fun z ↦ v1Bar + p₁ z * partialX vBar0 x t + q z * σBar0 x t) y)) :
    (deriv (fun τ ↦ effectiveAlpha0 α m τ * vBar0 x τ) t + effectiveGammaM0 qM t * vBar0 x t =
      partialX σBar0 x t + f) ∧
    (partialT σBar0 x t =
      effectiveBeta0 β c t * partialX vBar0 x t + effectiveGammaC0 β c qC t * σBar0 x t) := by
  have hp₁' := (solvesCellP1_iff P β (fun ℓ ↦ c ℓ t) p₁).mp hp₁
  have hq' := (solvesCellQ_iff P β (fun ℓ ↦ c ℓ t) (fun ℓ ↦ deriv (c ℓ) t) (fun ℓ ↦ qC ℓ t) q).mp hq
  constructor
  · have havg := cellMean_congr_subintervals (hα.mul (piecewiseCont_const P _))
      (((piecewiseCont_const P _).add hσ1.deriv_piecewiseCont).add (piecewiseCont_const P f)) hmom
    rw [show (fun y ↦ α y * partialT vBar0 x t) = fun y ↦ partialT vBar0 x t * α y
        from funext fun y ↦ mul_comm _ _, cellMean_const_mul,
      cellMean_add ((piecewiseCont_const P _).add hσ1.deriv_piecewiseCont)
        (piecewiseCont_const P f),
      cellMean_add (piecewiseCont_const P _) hσ1.deriv_piecewiseCont,
      cellMean_const, cellMean_const, cellMean_deriv hσ1,
      show (∑ ℓ : Fin N, jump σ1 (P.pos ℓ)) =
        (∑ ℓ : Fin N, deriv (m ℓ) t) * vBar0 x t + (∑ ℓ : Fin N, m ℓ t) * partialT vBar0 x t +
          (∑ ℓ : Fin N, qM ℓ t) * vBar0 x t by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ℓ _ ↦ hjump_σ1 ℓ] at havg
    rw [deriv_fun_mul (hasDerivAt_effectiveAlpha0 hm_diff).differentiableAt hv0_diff,
      (hasDerivAt_effectiveAlpha0 hm_diff).deriv, ← partialT_apply,
      effectiveAlpha0_def, effectiveGammaM0_def]; linarith
  · let ℓ0 : Fin N := ⟨0, P.pos_N⟩
    set y := (P.nodes ℓ0.castSucc + P.nodes ℓ0.succ) / 2
    have hmid : y ∈ P.subinterval ℓ0 := by
      rw [InterfacePartition.mem_subinterval_iff]; have := P.node_lt_succ ℓ0
      dsimp only [y]; constructor <;> linarith
    have hdp := (hp₁'.reg.differentiableOn ℓ0).differentiableAt
      ((P.isOpen_subinterval ℓ0).mem_nhds hmid)
    have hdq := (hq'.reg.differentiableOn ℓ0).differentiableAt
      ((P.isOpen_subinterval ℓ0).mem_nhds hmid)
    have hcy := hconst ℓ0 y hmid
    rw [deriv_fun_add ((differentiableAt_const v1Bar).fun_add (hdp.mul_const _)) (hdq.mul_const _),
      deriv_const_add, deriv_mul_const hdp _, deriv_mul_const hdq _] at hcy
    rw [hcy, show β y * (partialX vBar0 x t +
        (deriv p₁ y * partialX vBar0 x t + deriv q y * σBar0 x t)) =
      (β y * (1 + deriv p₁ y)) * partialX vBar0 x t + (β y * deriv q y) * σBar0 x t by ring,
      (hp₁.characterization hβ hmβ hβ_bound hc).2.1 ℓ0 y hmid, ← effectiveBeta0_def,
      (cellMean_cellQ_eq_effectiveGammaC0 hq hβ hmβ hβ_bound hc).1 ℓ0 y hmid]

/-- Derivative of $\beta_0(t) = (\langle 1/\beta \rangle + \sum_\ell c_\ell(t))^{-1}$. -/
theorem hasDerivAt_effectiveBeta0 {N : ℕ} {β : ℝ → ℝ} {c : Fin N → ℝ → ℝ} {t : ℝ}
    (hc_diff : ∀ ℓ : Fin N, DifferentiableAt ℝ (c ℓ) t) (hβ0 : effectiveBeta0 β c t ≠ 0) :
    HasDerivAt (effectiveBeta0 β c)
      (-(effectiveBeta0 β c t) ^ 2 * ∑ ℓ : Fin N, deriv (c ℓ) t) t := by
  have hdenNe : cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ t ≠ 0 := fun h0 ↦
    hβ0 (by rw [effectiveBeta0_def, h0, inv_zero])
  have hsum : HasDerivAt (fun τ ↦ cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ τ)
      (∑ ℓ : Fin N, deriv (c ℓ) t) t :=
    (HasDerivAt.fun_sum fun ℓ _ ↦ (hc_diff ℓ).hasDerivAt).const_add _
  rw [effectiveBeta0_def, show effectiveBeta0 β c =
    fun τ ↦ (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ τ)⁻¹
    from funext fun τ ↦ effectiveBeta0_def β c τ]
  convert hsum.inv hdenNe using 1; field_simp [hdenNe]

/-- **Appendix A, zero-dissipation limit**: $q_{c,\ell} = 0$ gives
$\gamma_{c,0}(t) = \beta_0'(t) / \beta_0(t)$. -/
theorem effectiveGammaC0_zero_dissip {N : ℕ} {β : ℝ → ℝ} {c : Fin N → ℝ → ℝ} {t : ℝ}
    (hc_diff : ∀ ℓ : Fin N, DifferentiableAt ℝ (c ℓ) t) (hβ0 : effectiveBeta0 β c t ≠ 0) :
    effectiveGammaC0 β c (0 : Fin N → ℝ → ℝ) t =
      deriv (effectiveBeta0 β c) t / effectiveBeta0 β c t := by
  rw [(hasDerivAt_effectiveBeta0 hc_diff hβ0).deriv, effectiveGammaC0_def]
  simp only [Pi.zero_apply, add_zero]; field_simp [hβ0]

/-- **Appendix A, zero-dissipation constitutive equation**:
$\partial_t \overline{\sigma}_0 = \beta_0 \partial_x \overline{v}_0 +
\gamma_{c,0}\overline{\sigma}_0 \iff \partial_t(\overline{\sigma}_0 / \beta_0) =
\partial_x \overline{v}_0$. -/
theorem zero_dissip_constitutive_div_iff {N : ℕ} {β : ℝ → ℝ} {c : Fin N → ℝ → ℝ}
    {vBar0 σBar0 : ℝ → ℝ → ℝ} {x t : ℝ}
    (hc_diff : ∀ ℓ : Fin N, DifferentiableAt ℝ (c ℓ) t) (hβ0 : effectiveBeta0 β c t ≠ 0)
    (hσ_diff : DifferentiableAt ℝ (fun τ ↦ σBar0 x τ) t) :
    (partialT σBar0 x t =
      effectiveBeta0 β c t * partialX vBar0 x t +
        effectiveGammaC0 β c (0 : Fin N → ℝ → ℝ) t * σBar0 x t) ↔
      (deriv (fun τ ↦ σBar0 x τ / effectiveBeta0 β c τ) t = partialX vBar0 x t) := by
  rw [deriv_fun_div hσ_diff (hasDerivAt_effectiveBeta0 hc_diff hβ0).differentiableAt hβ0,
    ← partialT_apply, effectiveGammaC0_zero_dissip hc_diff hβ0]
  constructor
  · intro hEq; rw [hEq]; field_simp [hβ0]; ring
  · intro hEq; have hmul := congrArg (fun z ↦ effectiveBeta0 β c t * z) hEq
    field_simp [hβ0] at hmul ⊢; linarith

/-- **Appendix A, reduction to `WaveAdim0`**: With zero dissipation, $\overline{v}_0 =
\partial_t \overline{u}_0$ and $\overline{\sigma}_0 = \beta_0 \partial_x \overline{u}_0$ reduce
`effective_zero_non_dimvs` identically to `WaveAdim0`. -/
theorem zero_dissip_reduces_to_waveAdim0 {N : ℕ} {α β : ℝ → ℝ} {c m : Fin N → ℝ → ℝ}
    {uBar0 : ℝ → ℝ → ℝ} {x t f : ℝ}
    (hc_diff : ∀ ℓ : Fin N, DifferentiableAt ℝ (c ℓ) t) (hβ0 : effectiveBeta0 β c t ≠ 0)
    (hux_t : DifferentiableAt ℝ (fun τ ↦ partialX uBar0 x τ) t)
    (hux_x : DifferentiableAt ℝ (fun ξ ↦ partialX uBar0 ξ t) x)
    (hschwarz : partialT (partialX uBar0) x t = partialX (partialT uBar0) x t) :
    let vBar0 := partialT uBar0
    let σBar0 := fun ξ τ ↦ effectiveBeta0 β c τ * partialX uBar0 ξ τ
    (partialT σBar0 x t =
      effectiveBeta0 β c t * partialX vBar0 x t +
        effectiveGammaC0 β c (0 : Fin N → ℝ → ℝ) t * σBar0 x t) ∧
    ((deriv (fun τ ↦ effectiveAlpha0 α m τ * vBar0 x τ) t +
        effectiveGammaM0 (0 : Fin N → ℝ → ℝ) t * vBar0 x t = partialX σBar0 x t + f) ↔
      (deriv (fun τ ↦ effectiveAlpha0 α m τ * partialT uBar0 x τ) t -
        effectiveBeta0 β c t * partialXX uBar0 x t = f)) := by
  intro vBar0 σBar0
  constructor
  · rw [partialT_apply,
      deriv_fun_mul (hasDerivAt_effectiveBeta0 hc_diff hβ0).differentiableAt hux_t,
      ← partialT_apply, hschwarz, effectiveGammaC0_zero_dissip hc_diff hβ0]
    dsimp only [vBar0, σBar0]; field_simp [hβ0]; ring
  · rw [show effectiveGammaM0 (0 : Fin N → ℝ → ℝ) t = 0 by rw [effectiveGammaM0_def]; simp,
      zero_mul, add_zero, show partialX σBar0 x t = effectiveBeta0 β c t * partialXX uBar0 x t by
        rw [partialX_apply, partialXX_apply, partialX_apply]
        exact (hux_x.hasDerivAt.const_mul (effectiveBeta0 β c t)).deriv]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Appendix A (`\label{KMadimvs}`, `\label{E0R0vs}`)**: Exact scaling identities for the
dimensional dissipation coefficients $\Gamma_{M,0}(T)$ and $\Gamma_{C,0}(T)$. -/
theorem effectiveDimGamma_eq_nondim {N : ℕ} {h kStar EStar ρStar cStar T : ℝ}
    (hkStar : 0 < kStar) (hEStar : 0 < EStar) (hρStar : 0 < ρStar) (hh : 0 < h)
    (hcStar : cStar = Real.sqrt (EStar / ρStar))
    (α E : ℝ → ℝ) {M QM C QC : Fin N → ℝ → ℝ}
    (hM_diff : ∀ ℓ : Fin N, DifferentiableAt ℝ (M ℓ) T)
    (hC_diff : ∀ ℓ : Fin N, DifferentiableAt ℝ (C ℓ) T) :
    let m := fun ℓ t ↦ M ℓ (t / (kStar * cStar)) / (ρStar * h)
    let c := fun ℓ t ↦ C ℓ (t / (kStar * cStar)) * EStar / h
    let qM := fun ℓ t ↦ (kStar * h)⁻¹ * (Real.sqrt (EStar * ρStar))⁻¹ * QM ℓ (t / (kStar * cStar))
    let qC := fun ℓ t ↦ (kStar * h)⁻¹ * Real.sqrt (EStar * ρStar) * QC ℓ (t / (kStar * cStar))
    effectiveDimGammaM0 h M QM T =
      -(kStar * ρStar * cStar) *
        (deriv (effectiveAlpha0 α m) (kStar * cStar * T) +
          effectiveGammaM0 qM (kStar * cStar * T)) ∧
    effectiveE0 h E C T * effectiveDimGammaC0 h C QC T =
      (kStar * cStar) * effectiveGammaC0 (fun y ↦ E y / EStar) c qC (kStar * cStar * T) := by
  intro m c qM qC
  rcases nondim_speed_props hkStar hEStar hρStar hcStar with ⟨hcPos, hcSq, hkcNe, hsqrt⟩
  have hkNe := ne_of_gt hkStar; have hENe := ne_of_gt hEStar
  have hρNe := ne_of_gt hρStar; have hhNe := ne_of_gt hh; have hcNe := ne_of_gt hcPos
  have htEq : kStar * cStar * T / (kStar * cStar) = T := mul_div_cancel_left₀ T hkcNe
  have hm_d : ∀ ℓ : Fin N, HasDerivAt (m ℓ)
      ((ρStar * h)⁻¹ / (kStar * cStar) * deriv (M ℓ) T) (kStar * cStar * T) := fun ℓ ↦ by
    rw [show m ℓ = fun τ ↦ (ρStar * h)⁻¹ * M ℓ (τ / (kStar * cStar)) from funext fun _ ↦ by
      dsimp only [m]; ring]
    simpa [htEq] using hasDerivAt_scale_arg (f := M ℓ) (a := (ρStar * h)⁻¹) (b := kStar * cStar)
      (x := kStar * cStar * T) (by rw [htEq]; exact hM_diff ℓ)
  have hc_d : ∀ ℓ : Fin N, HasDerivAt (c ℓ)
      ((EStar / h) / (kStar * cStar) * deriv (C ℓ) T) (kStar * cStar * T) := fun ℓ ↦ by
    rw [show c ℓ = fun τ ↦ (EStar / h) * C ℓ (τ / (kStar * cStar)) from funext fun _ ↦ by
      dsimp only [c]; ring]
    simpa [htEq] using hasDerivAt_scale_arg (f := C ℓ) (a := EStar / h) (b := kStar * cStar)
      (x := kStar * cStar * T) (by rw [htEq]; exact hC_diff ℓ)
  constructor
  · rw [(hasDerivAt_effectiveAlpha0 (α := α) fun ℓ ↦ (hm_d ℓ).differentiableAt).deriv,
      effectiveGammaM0_def, effectiveDimGammaM0_def, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [(hm_d ℓ).deriv]; dsimp only [qM]; rw [htEq, hsqrt]; field_simp [hρNe, hhNe, hkNe, hcNe]
  · rw [effectiveGammaC0_def, show effectiveBeta0 (fun y ↦ E y / EStar) c (kStar * cStar * T) =
        EStar⁻¹ * effectiveE0 h E C T by
        rw [effectiveE0_eq_nondim (h := h) hENe hkNe hcNe E C (T := T), ← mul_assoc,
          inv_mul_cancel₀ hENe, one_mul],
      show (∑ ℓ : Fin N, (deriv (c ℓ) (kStar * cStar * T) + qC ℓ (kStar * cStar * T))) =
        -(EStar / (kStar * cStar)) * effectiveDimGammaC0 h C QC T by
        rw [effectiveDimGammaC0_def, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [(hc_d ℓ).deriv]; dsimp only [qC]; rw [htEq, hsqrt,
          show ρStar * cStar = EStar / cStar by
            rw [eq_div_iff hcNe, mul_assoc, hcSq, mul_div_cancel₀ _ hρNe]]
        field_simp [hENe, hhNe, hkNe, hcNe]]
    field_simp [hENe, hkNe, hcNe]

/-! ### Appendix A.3: $2\times 2$ matrix form and analytical relaxation ODE -/

/-- Propagation matrix $\mathbf{A}(T)$ of the $2\times 2$ system (`\label{SysOrdre1}`). -/
noncomputable def propMatrix (ρ₀ E₀ : ℝ → ℝ) (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -(ρ₀ T)⁻¹; -E₀ T, 0]

theorem propMatrix_def (ρ₀ E₀ : ℝ → ℝ) (T : ℝ) :
    propMatrix ρ₀ E₀ T = !![0, -(ρ₀ T)⁻¹; -E₀ T, 0] := by rfl

/-- Diagonal relaxation matrix $\mathbf{S}(T)$ of the $2\times 2$ system (`\label{SysOrdre1}`). -/
noncomputable def relaxMatrix (ρ₀ E₀ ΓM₀ ΓC₀ : ℝ → ℝ) (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(ρ₀ T)⁻¹ * ΓM₀ T, 0; 0, E₀ T * ΓC₀ T]

theorem relaxMatrix_def (ρ₀ E₀ ΓM₀ ΓC₀ : ℝ → ℝ) (T : ℝ) :
    relaxMatrix ρ₀ E₀ ΓM₀ ΓC₀ T = !![(ρ₀ T)⁻¹ * ΓM₀ T, 0; 0, E₀ T * ΓC₀ T] := by rfl

/-- **Appendix A.3 (`\label{eq:HomoVS}`, `\label{SysOrdre1}`)**: Equivalence between the $2\times 2$
matrix PDE and the scalar dimensional velocity-stress system (`\label{leading_order_dimvs}`). -/
theorem dissip_matrix_system_iff {ρ₀ E₀ ΓM₀ ΓC₀ : ℝ → ℝ} {VBar0 SBar0 F : ℝ → ℝ → ℝ} {X T : ℝ}
    (hρ₀ : ρ₀ T ≠ 0) :
    (![partialT VBar0 X T, partialT SBar0 X T] +
        propMatrix ρ₀ E₀ T *ᵥ ![partialX VBar0 X T, partialX SBar0 X T] =
      relaxMatrix ρ₀ E₀ ΓM₀ ΓC₀ T *ᵥ ![VBar0 X T, SBar0 X T] + ![(ρ₀ T)⁻¹ * F X T, 0]) ↔
    ((ρ₀ T * partialT VBar0 X T = partialX SBar0 X T + ΓM₀ T * VBar0 X T + F X T) ∧
      (partialT SBar0 X T = E₀ T * (partialX VBar0 X T + ΓC₀ T * SBar0 X T))) := by
  rw [propMatrix_def, relaxMatrix_def, funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, zero_add, add_zero]
  exact and_congr
    ⟨fun h0 ↦ by have hm := congrArg (ρ₀ T * ·) h0; field_simp [hρ₀] at hm ⊢; linarith,
     fun h0 ↦ by have hm := congrArg ((ρ₀ T)⁻¹ * ·) h0; field_simp [hρ₀] at hm ⊢; linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Analytical solution of $\partial_T \mathbf{U} = \mathbf{S}(T)\mathbf{U}$ with
$\mathbf{U}(T_0) = \mathbf{U}_0$ via diagonal exponentials. -/
noncomputable def relaxSol (ρ₀ E₀ ΓM₀ ΓC₀ : ℝ → ℝ) (T₀ : ℝ) (U₀ : Fin 2 → ℝ) (T : ℝ) :
    Fin 2 → ℝ :=
  fun i ↦ Real.exp (∫ τ in T₀..T, relaxMatrix ρ₀ E₀ ΓM₀ ΓC₀ τ i i) * U₀ i

theorem relaxSol_def (ρ₀ E₀ ΓM₀ ΓC₀ : ℝ → ℝ) (T₀ : ℝ) (U₀ : Fin 2 → ℝ) (T : ℝ) :
    relaxSol ρ₀ E₀ ΓM₀ ΓC₀ T₀ U₀ T =
      fun i ↦ Real.exp (∫ τ in T₀..T, relaxMatrix ρ₀ E₀ ΓM₀ ΓC₀ τ i i) * U₀ i := by rfl

/-- `relaxSol` satisfies the initial condition $\mathbf{U}(T_0) = \mathbf{U}_0$. -/
theorem relaxSol_init (ρ₀ E₀ ΓM₀ ΓC₀ : ℝ → ℝ) (T₀ : ℝ) (U₀ : Fin 2 → ℝ) :
    relaxSol ρ₀ E₀ ΓM₀ ΓC₀ T₀ U₀ T₀ = U₀ := by ext i; rw [relaxSol_def]; simp

/-- **Appendix A.3 (analytical relaxation operator)**: For continuous diagonal relaxation rates,
`relaxSol` satisfies $\partial_T \mathbf{U}(T) = \mathbf{S}(T)\mathbf{U}(T)$ everywhere. -/
theorem hasDerivAt_relaxSol {ρ₀ E₀ ΓM₀ ΓC₀ : ℝ → ℝ} (T₀ : ℝ) (U₀ : Fin 2 → ℝ) (T : ℝ)
    (hcont0 : Continuous (fun τ ↦ (ρ₀ τ)⁻¹ * ΓM₀ τ))
    (hcont1 : Continuous (fun τ ↦ E₀ τ * ΓC₀ τ)) :
    HasDerivAt (relaxSol ρ₀ E₀ ΓM₀ ΓC₀ T₀ U₀)
      (relaxMatrix ρ₀ E₀ ΓM₀ ΓC₀ T *ᵥ relaxSol ρ₀ E₀ ΓM₀ ΓC₀ T₀ U₀ T) T := by
  rw [hasDerivAt_pi]; intro i
  have hci : Continuous (fun τ ↦ relaxMatrix ρ₀ E₀ ΓM₀ ΓC₀ τ i i) := by
    fin_cases i
    exacts [by simpa [relaxMatrix_def] using hcont0, by simpa [relaxMatrix_def] using hcont1]
  have hmul : (relaxMatrix ρ₀ E₀ ΓM₀ ΓC₀ T *ᵥ relaxSol ρ₀ E₀ ΓM₀ ΓC₀ T₀ U₀ T) i =
      relaxMatrix ρ₀ E₀ ΓM₀ ΓC₀ T i i * relaxSol ρ₀ E₀ ΓM₀ ΓC₀ T₀ U₀ T i := by
    rw [relaxMatrix_def]; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hd_int := intervalIntegral.integral_hasDerivAt_right (hci.intervalIntegrable T₀ T)
    hci.stronglyMeasurable.stronglyMeasurableAtFilter hci.continuousAt
  rw [show (fun t ↦ relaxSol ρ₀ E₀ ΓM₀ ΓC₀ T₀ U₀ t i) =
    fun t ↦ Real.exp (∫ τ in T₀..t, relaxMatrix ρ₀ E₀ ΓM₀ ΓC₀ τ i i) * U₀ i
    from funext fun t ↦ by rw [relaxSol_def], hmul, relaxSol_def]
  convert (hd_int.exp).mul_const (U₀ i) using 1; ring

/-- **Appendix A.3 (frozen-coefficient half-step)**: Freezing $\mathbf{S}$ at $T_n$ over
$[T_n, T_n + \Delta T / 2]$ gives $\exp(\mathbf{S}(T_n)\frac{\Delta T}{2})\mathbf{U}_0$. -/
theorem relaxSol_frozen (ρ₀ E₀ ΓM₀ ΓC₀ : ℝ → ℝ) (Tₙ ΔT : ℝ) (U₀ : Fin 2 → ℝ) :
    relaxSol (fun _ ↦ ρ₀ Tₙ) (fun _ ↦ E₀ Tₙ) (fun _ ↦ ΓM₀ Tₙ) (fun _ ↦ ΓC₀ Tₙ)
        Tₙ U₀ (Tₙ + ΔT / 2) =
      fun i ↦ Real.exp (relaxMatrix ρ₀ E₀ ΓM₀ ΓC₀ Tₙ i i * (ΔT / 2)) * U₀ i := by
  ext i; rw [relaxSol_def]
  simp only [show ∀ τ, relaxMatrix (fun _ ↦ ρ₀ Tₙ) (fun _ ↦ E₀ Tₙ) (fun _ ↦ ΓM₀ Tₙ)
      (fun _ ↦ ΓC₀ Tₙ) τ i i = relaxMatrix ρ₀ E₀ ΓM₀ ΓC₀ Tₙ i i from
      fun _ ↦ by rw [relaxMatrix_def, relaxMatrix_def],
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]; ring_nf

end

end Papers.arxiv_2603_27641
