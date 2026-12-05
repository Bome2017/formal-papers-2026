module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Global Pendulum Extension and Unit-Circle Phase Reduction

Formalization of the global `C^\infty` extension for the nonlinear pendulum ODE
`θ'' + ℓ sin θ = 0` and the unit-circle phase parametrization `(y, z) = (cos(θ/2), sin(θ/2))`
on intervals where `y^2 + z^2 = 1` and `y > 0`, from `arXiv:2603.06019`.

## Main declarations

* `Papers.arxiv_2603_06019.pendulumRHS`
* `Papers.arxiv_2603_06019.lipschitzWith_pendulumRHS`
* `Papers.arxiv_2603_06019.exists_global_pendulum_sol_extending`
* `Papers.arxiv_2603_06019.unitCirclePhase`
* `Papers.arxiv_2603_06019.unitCirclePhase_mem_Ioo`
* `Papers.arxiv_2603_06019.cos_unitCirclePhase_div_two`
* `Papers.arxiv_2603_06019.sin_unitCirclePhase_div_two`
* `Papers.arxiv_2603_06019.contDiffOn_unitCirclePhase`
* `Papers.arxiv_2603_06019.pendulum_eq_of_unitCirclePhase`
* `Papers.arxiv_2603_06019.potential_eq_cos_unitCirclePhase`
* `Papers.arxiv_2603_06019.unitCirclePhase_reduction`
* `Papers.arxiv_2603_06019.unitCirclePhase_trig_witness`

## Source correspondence

* `sum-max-v1.tex`: `\label{pen}` (line 348), `\label{P}`
  (line 1012), `\label{M21}` (line 331), `\label{po}`–`\label{chqr}` (lines 999–1022 and 340).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2603_06019

private lemma hasDerivAt_second_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ⟨((hf.differentiableOn (by norm_num) t ht).differentiableAt (hs.mem_nhds ht)).hasDerivAt,
    (((hf.deriv_of_isOpen hs (by norm_num)).differentiableOn one_ne_zero t ht).differentiableAt
      (hs.mem_nhds ht)).hasDerivAt⟩

/-! ### Global pendulum ODE extension -/

section GlobalPendulum

/-- First-order pendulum vector field `(θ, ω) ↦ (ω, -ℓ * sin θ)` on `ℝ × ℝ`. -/
noncomputable def pendulumRHS (ℓ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.2, -ℓ * Real.sin x.1)

/-- Definitional unfolding of `pendulumRHS`. -/
theorem pendulumRHS_def (ℓ : ℝ) (x : ℝ × ℝ) :
    pendulumRHS ℓ x = (x.2, -ℓ * Real.sin x.1) := (rfl)

/-- Pointwise evaluation of `pendulumRHS`. -/
@[simp, grind =]
theorem pendulumRHS_apply (ℓ : ℝ) (x : ℝ × ℝ) :
    pendulumRHS ℓ x = (x.2, -ℓ * Real.sin x.1) := (rfl)

/-- `pendulumRHS ℓ` is globally Lipschitz on `ℝ × ℝ` with Lipschitz constant `max 1 |ℓ|`. -/
theorem lipschitzWith_pendulumRHS (ℓ : ℝ) :
    LipschitzWith (Real.toNNReal (max 1 |ℓ|)) (pendulumRHS ℓ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hK : ((Real.toNNReal (max 1 |ℓ|) : ℝ≥0) : ℝ) = max 1 |ℓ| :=
    Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _))
  rw [hK, Prod.dist_eq, max_le_iff]
  refine ⟨(le_max_right (dist x.1 y.1) (dist x.2 y.2)).trans
    (le_mul_of_one_le_left (le_max_of_le_left dist_nonneg) (le_max_left _ _)), ?_⟩
  have hsin : dist (-ℓ * Real.sin x.1) (-ℓ * Real.sin y.1) ≤ |ℓ| * dist x.1 y.1 := by
    rw [Real.dist_eq, show -ℓ * Real.sin x.1 - -ℓ * Real.sin y.1 =
      -(ℓ * (Real.sin x.1 - Real.sin y.1)) by ring, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le x.1 y.1) (abs_nonneg _)
  exact hsin.trans (mul_le_mul (le_max_right _ _) (le_max_left _ _) dist_nonneg
    (le_trans zero_le_one (le_max_left _ _)))

/-- Any `C^2` solution `θ` of `θ'' + ℓ sin θ = 0` on a nonempty open interval `(α, β)` extends
to a globally `C^∞` solution `Θ : ℝ → ℝ` on `ℝ`. -/
theorem exists_global_pendulum_sol_extending {ℓ α β : ℝ} (hαβ : α < β) {θ : ℝ → ℝ}
    (hθ : ContDiffOn ℝ 2 θ (Ioo α β))
    (hode : ∀ t ∈ Ioo α β, deriv (deriv θ) t + ℓ * Real.sin (θ t) = 0) :
    ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧
      (∀ t : ℝ, HasDerivAt Θ (deriv Θ t) t ∧ HasDerivAt (deriv Θ) (-ℓ * Real.sin (Θ t)) t) ∧
      (∀ t : ℝ, deriv (deriv Θ) t + ℓ * Real.sin (Θ t) = 0) ∧ (∀ t ∈ Ioo α β, Θ t = θ t) := by
  let t₀ : ℝ := (α + β) / 2
  have ht₀ : t₀ ∈ Ioo α β := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let Γ := ODE.globalSolution (pendulumRHS ℓ) (lipschitzWith_pendulumRHS ℓ) (θ t₀, deriv θ t₀)
  let Θ : ℝ → ℝ := fun t ↦ (Γ (t - t₀)).1; let Θ₁ : ℝ → ℝ := fun t ↦ (Γ (t - t₀)).2
  have hΓ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Γ (s - t₀)) (pendulumRHS ℓ (Γ (t - t₀))) t :=
    fun t ↦ ((ODE.hasDerivAt_globalSolution (pendulumRHS ℓ) (lipschitzWith_pendulumRHS ℓ)
      (θ t₀, deriv θ t₀) (t - t₀)).scomp t ((hasDerivAt_id t).sub_const t₀)).congr_deriv
      (by simp [Γ])
  have hΘ_deriv : ∀ t : ℝ, HasDerivAt Θ (Θ₁ t) t := fun t ↦ (hΓ_deriv t).fst
  have hΘ₁_deriv : ∀ t : ℝ, HasDerivAt Θ₁ (-ℓ * Real.sin (Θ t)) t := fun t ↦ (hΓ_deriv t).snd
  have hΘ_der_eq : deriv Θ = Θ₁ := funext fun t ↦ (hΘ_deriv t).deriv
  have hΘ_smooth_nat : ∀ n : ℕ, ContDiff ℝ n Θ ∧ ContDiff ℝ n Θ₁ := fun n ↦ by
    induction n with
    | zero => exact ⟨contDiff_zero.2 (continuous_iff_continuousAt.2 fun t ↦
        (hΘ_deriv t).continuousAt), contDiff_zero.2 (continuous_iff_continuousAt.2 fun t ↦
        (hΘ₁_deriv t).continuousAt)⟩
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one]
      refine ⟨contDiff_succ_iff_deriv.2 ⟨fun t ↦ (hΘ_deriv t).differentiableAt,
          ⟨by simp, by simpa [hΘ_der_eq] using ih.2⟩⟩,
        contDiff_succ_iff_deriv.2 ⟨fun t ↦ (hΘ₁_deriv t).differentiableAt, ⟨by simp, ?_⟩⟩⟩
      rw [show deriv Θ₁ = fun t ↦ -ℓ * Real.sin (Θ t) from funext fun t ↦ (hΘ₁_deriv t).deriv]
      exact contDiff_const.mul (Real.contDiff_sin.comp ih.1)
  have hagree := ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ pendulumRHS ℓ) (s := fun _ ↦ univ)
    (f := fun s ↦ (Θ s, deriv Θ s)) (g := fun s ↦ (θ s, deriv θ s))
    (fun _ _ ↦ (lipschitzWith_pendulumRHS ℓ).lipschitzOnWith) ht₀
    (fun t _ ↦ ⟨by rw [hΘ_der_eq]; exact (hΘ_deriv t).prodMk (hΘ₁_deriv t), trivial⟩)
    (fun t ht ↦ by
      obtain ⟨h1, h2⟩ := hasDerivAt_second_of_contDiffOn isOpen_Ioo hθ ht
      have h2' : HasDerivAt (deriv θ) (-ℓ * Real.sin (θ t)) t := by
        rwa [show deriv (deriv θ) t = -ℓ * Real.sin (θ t) by linarith [hode t ht]] at h2
      exact ⟨h1.prodMk h2', trivial⟩)
    (by rw [hΘ_der_eq]; simp [Θ, Θ₁, Γ, ODE.globalSolution_zero])
  refine ⟨Θ, contDiff_infty.2 fun n ↦ (hΘ_smooth_nat n).1,
    fun t ↦ ⟨(hΘ_deriv t).congr_deriv (by rw [hΘ_der_eq]), by rw [hΘ_der_eq]; exact hΘ₁_deriv t⟩,
    fun t ↦ by rw [hΘ_der_eq, (hΘ₁_deriv t).deriv]; ring, fun t ht ↦ congrArg Prod.fst (hagree ht)⟩

end GlobalPendulum

/-! ### Unit-circle phase reduction -/

section UnitCirclePhase

/-- Unit-circle phase `θ(t) = 2 * arctan (z(t) / y(t))` on `{y > 0, y^2 + z^2 = 1}`. -/
noncomputable def unitCirclePhase (y z : ℝ → ℝ) (t : ℝ) : ℝ := 2 * Real.arctan (z t / y t)

/-- Definitional unfolding of `unitCirclePhase`. -/
theorem unitCirclePhase_def (y z : ℝ → ℝ) (t : ℝ) :
    unitCirclePhase y z t = 2 * Real.arctan (z t / y t) := (rfl)

/-- Pointwise evaluation of `unitCirclePhase`. -/
@[simp, grind =]
theorem unitCirclePhase_apply (y z : ℝ → ℝ) (t : ℝ) :
    unitCirclePhase y z t = 2 * Real.arctan (z t / y t) := (rfl)

/-- The unit-circle phase takes values strictly inside `(-π, π)`. -/
theorem unitCirclePhase_mem_Ioo (y z : ℝ → ℝ) (t : ℝ) :
    unitCirclePhase y z t ∈ Ioo (-Real.pi) Real.pi := by
  have h := Real.arctan_mem_Ioo (z t / y t); dsimp [unitCirclePhase]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma sqrt_one_add_div_sq {y z : ℝ} (hy : 0 < y) (hyz : y ^ 2 + z ^ 2 = 1) :
    √(1 + (z / y) ^ 2) = 1 / y := by
  have h1 : 1 + (z / y) ^ 2 = (1 / y) ^ 2 := by field_simp [hy.ne']; linarith
  rw [h1, Real.sqrt_sq (by positivity)]

/-- Recovery of `y` as `cos (θ / 2)` when `y > 0` and `y^2 + z^2 = 1`. -/
theorem cos_unitCirclePhase_div_two {y z : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    (hyz : y t ^ 2 + z t ^ 2 = 1) : Real.cos (unitCirclePhase y z t / 2) = y t := by
  rw [unitCirclePhase_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arctan,
    sqrt_one_add_div_sq hy hyz, one_div_one_div]

/-- Recovery of `z` as `sin (θ / 2)` when `y > 0` and `y^2 + z^2 = 1`. -/
theorem sin_unitCirclePhase_div_two {y z : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    (hyz : y t ^ 2 + z t ^ 2 = 1) : Real.sin (unitCirclePhase y z t / 2) = z t := by
  rw [unitCirclePhase_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arctan,
    sqrt_one_add_div_sq hy hyz]; field_simp [hy.ne']

/-- Smoothness of `unitCirclePhase y z` of any order `n : ℕ∞ω` when `y > 0` on `(α, β)`. -/
theorem contDiffOn_unitCirclePhase {α β : ℝ} {n : ℕ∞ω} {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ n y (Ioo α β)) (hz : ContDiffOn ℝ n z (Ioo α β))
    (hy_pos : ∀ t ∈ Ioo α β, 0 < y t) : ContDiffOn ℝ n (unitCirclePhase y z) (Ioo α β) :=
  contDiffOn_const.mul
    (Real.contDiff_arctan.comp_contDiffOn (hz.div hy fun t ht ↦ (hy_pos t ht).ne'))

/-- On an interval `(α, β)` where `y > 0`, `y^2 + z^2 = 1`, and `(y, z)` satisfy the Sturm–Liouville
equations `y'' + (ξ + q) y = 0` and `z'' + (η + q) z = 0`, `θ = unitCirclePhase y z` solves the
pendulum equation `θ'' + (η - ξ) sin θ = 0`. -/
theorem pendulum_eq_of_unitCirclePhase {α β ξ η : ℝ} {y z q : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Ioo α β)) (hz : ContDiffOn ℝ 2 z (Ioo α β))
    (hy_pos : ∀ t ∈ Ioo α β, 0 < y t) (hyz : ∀ t ∈ Ioo α β, y t ^ 2 + z t ^ 2 = 1)
    (hy_eq : ∀ t ∈ Ioo α β, deriv (deriv y) t + (ξ + q t) * y t = 0)
    (hz_eq : ∀ t ∈ Ioo α β, deriv (deriv z) t + (η + q t) * z t = 0)
    {t : ℝ} (ht : t ∈ Ioo α β) :
    deriv (deriv (unitCirclePhase y z)) t + (η - ξ) * Real.sin (unitCirclePhase y z t) = 0 := by
  have hθ_deriv_eq : deriv (unitCirclePhase y z) =ᶠ[𝓝 t]
      fun s ↦ 2 * (y s * deriv z s - z s * deriv y s) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hy1 := (hasDerivAt_second_of_contDiffOn isOpen_Ioo hy hs).1
    have hz1 := (hasDerivAt_second_of_contDiffOn isOpen_Ioo hz hs).1
    have hden : 1 + (z s / y s) ^ 2 = 1 / y s ^ 2 := by
      field_simp [(hy_pos s hs).ne']; exact hyz s hs
    have hnum : 2 * (1 / (1 + (z s / y s) ^ 2) *
        ((deriv z s * y s - z s * deriv y s) / y s ^ 2)) =
        2 * (y s * deriv z s - z s * deriv y s) := by rw [hden]; field_simp [(hy_pos s hs).ne']
    exact (((hz1.div hy1 (hy_pos s hs).ne').arctan).const_mul 2).deriv.trans
      (by dsimp only [Pi.div_apply]; exact hnum)
  obtain ⟨hy1, hy2⟩ := hasDerivAt_second_of_contDiffOn isOpen_Ioo hy ht
  obtain ⟨hz1, hz2⟩ := hasDerivAt_second_of_contDiffOn isOpen_Ioo hz ht
  have hd2 : HasDerivAt (deriv (unitCirclePhase y z))
      (2 * (y t * deriv (deriv z) t - z t * deriv (deriv y) t)) t :=
    ((((hy1.mul hz2).sub (hz1.mul hy2)).const_mul 2).congr_of_eventuallyEq
      (hθ_deriv_eq.mono fun s hs ↦ by simpa [Pi.mul_apply, Pi.sub_apply] using hs)).congr_deriv
      (by ring)
  have hsin : Real.sin (unitCirclePhase y z t) = 2 * z t * y t := by
    rw [show unitCirclePhase y z t = 2 * (unitCirclePhase y z t / 2) by ring, Real.sin_two_mul,
      sin_unitCirclePhase_div_two (hy_pos t ht) (hyz t ht),
      cos_unitCirclePhase_div_two (hy_pos t ht) (hyz t ht)]
  rw [hd2.deriv, hsin]; linear_combination 2 * y t * (hz_eq t ht) - 2 * z t * (hy_eq t ht)

/-- Potential reconstruction `q = (c₀ - η - ξ) + (η - ξ) cos θ` from `q = c₀ - 2η + 2(η - ξ) y^2`
and `y = cos(θ/2)`. -/
theorem potential_eq_cos_unitCirclePhase {ξ η c₀ : ℝ} {y z q : ℝ → ℝ} {t : ℝ}
    (hy : 0 < y t) (hyz : y t ^ 2 + z t ^ 2 = 1)
    (hq : q t = c₀ - 2 * η + 2 * (η - ξ) * y t ^ 2) :
    q t = (c₀ - η - ξ) + (η - ξ) * Real.cos (unitCirclePhase y z t) := by
  have hcos : Real.cos (unitCirclePhase y z t) = 2 * y t ^ 2 - 1 := by
    rw [show unitCirclePhase y z t = 2 * (unitCirclePhase y z t / 2) by ring, Real.cos_two_mul,
      cos_unitCirclePhase_div_two hy hyz]
  rw [hq, hcos]; ring

/-- Bundled unit-circle phase reduction on an open interval `(α, β)`. -/
theorem unitCirclePhase_reduction {α β ξ η c₀ : ℝ} {n : ℕ∞ω} (hn : 2 ≤ n) {y z q : ℝ → ℝ}
    (hy : ContDiffOn ℝ n y (Ioo α β)) (hz : ContDiffOn ℝ n z (Ioo α β))
    (hy_pos : ∀ t ∈ Ioo α β, 0 < y t) (hyz : ∀ t ∈ Ioo α β, y t ^ 2 + z t ^ 2 = 1)
    (hy_eq : ∀ t ∈ Ioo α β, deriv (deriv y) t + (ξ + q t) * y t = 0)
    (hz_eq : ∀ t ∈ Ioo α β, deriv (deriv z) t + (η + q t) * z t = 0)
    (hq : ∀ t ∈ Ioo α β, q t = c₀ - 2 * η + 2 * (η - ξ) * y t ^ 2) :
    let θ : ℝ → ℝ := unitCirclePhase y z
    ContDiffOn ℝ n θ (Ioo α β) ∧ (∀ t ∈ Ioo α β, θ t ∈ Ioo (-Real.pi) Real.pi) ∧
    (∀ t ∈ Ioo α β, y t = Real.cos (θ t / 2) ∧ z t = Real.sin (θ t / 2)) ∧
    (∀ t ∈ Ioo α β, deriv (deriv θ) t + (η - ξ) * Real.sin (θ t) = 0) ∧
    (∀ t ∈ Ioo α β, q t = (c₀ - η - ξ) + (η - ξ) * Real.cos (θ t)) :=
  ⟨contDiffOn_unitCirclePhase hy hz hy_pos, fun _ _ ↦ unitCirclePhase_mem_Ioo y z _,
    fun t ht ↦ ⟨(cos_unitCirclePhase_div_two (hy_pos t ht) (hyz t ht)).symm,
      (sin_unitCirclePhase_div_two (hy_pos t ht) (hyz t ht)).symm⟩,
    fun _ ht ↦ pendulum_eq_of_unitCirclePhase (hy.of_le hn) (hz.of_le hn) hy_pos hyz
      hy_eq hz_eq ht,
    fun t ht ↦ potential_eq_cos_unitCirclePhase (hy_pos t ht) (hyz t ht) (hq t ht)⟩

/-- Non-vacuity witness for `unitCirclePhase_reduction` on `(-π/2, π/2)` with `(cos, sin)`. -/
theorem unitCirclePhase_trig_witness :
    (∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < Real.cos t) ∧
    (∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), unitCirclePhase Real.cos Real.sin t = 2 * t) ∧
    (∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      deriv (deriv (unitCirclePhase Real.cos Real.sin)) t +
        ((1 : ℝ) - 1) * Real.sin (unitCirclePhase Real.cos Real.sin t) = 0) := by
  have hy_pos : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < Real.cos t :=
    fun _ ht ↦ Real.cos_pos_of_mem_Ioo ht
  have hred := unitCirclePhase_reduction (ξ := 1) (η := 1) (n := 2) (c₀ := 2) (q := fun _ ↦ 0)
    le_rfl Real.contDiff_cos.contDiffOn Real.contDiff_sin.contDiffOn hy_pos
    (fun t _ ↦ Real.cos_sq_add_sin_sq t)
    (fun t _ ↦ by simp [Real.deriv_cos', deriv.fun_neg, Real.deriv_sin])
    (fun t _ ↦ by rw [Real.deriv_sin]; simp) (fun _ _ ↦ by ring)
  exact ⟨hy_pos, fun t ht ↦ by
    rw [unitCirclePhase_apply, ← Real.tan_eq_sin_div_cos, Real.arctan_tan ht.1 ht.2], hred.2.2.2.1⟩

end UnitCirclePhase

end Papers.arxiv_2603_06019
