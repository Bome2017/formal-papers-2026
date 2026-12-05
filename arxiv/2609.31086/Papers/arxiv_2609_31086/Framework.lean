module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Papers.arxiv_2609_31086.ContractionPreliminaries
public import Papers.arxiv_2609_31086.OptimizationPreliminaries

import PaperLib.Analysis.ODE.NagumoViability
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Unified SPPID Framework for Equality- and Inequality-Constrained Nonlinear Programs

Formalization of Sections 3.1–3.2 of Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John
Lygeros, *SPPID: Saddle-Point PID for Constrained Optimization* (`arXiv:2609.31086v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Nonnegative orthant & anti-windup inequality controller**: `nonnegOrthant`,
  `ineqControllerOutput`, `antiWindupIneqField`, `mem_tangentConeAt_nonnegOrthant_iff`,
  `antiWindup_boundary_nonneg`, `antiWindup_mem_tangentConeAt`,
  `forward_invariance_dual_orthant`.
- **Riemannian metric matrix $M(x) = I_n + k_d^{\mathrm{eq}} J_h(x)^\top J_h(x)$**:
  `sppidMetricMatrix`, `sppidMetricMatrix_isSymm`, `one_le_sppidMetricMatrix`,
  `sppidMetricMatrix_posDef`, `sppidMetricMatrix_le_smul_one`, `continuousAt_sppidMetricMatrix`,
  `continuousAt_sppidMetricMatrix_inv`, `contDiffAt_jacobianMatrix`, `contDiffAt_sppidMetricMatrix`,
  `contDiffAt_sppidMetricMatrix_inv`, `contDiffAt_toEuclideanCLM_sppidMetricMatrix_inv`.
- **Closed-loop SPPID dynamics & augmented Lagrangian**: `SPPIDState`, `sppidPack`, `sppidPrimal`,
  `sppidNu`, `sppidXi`, `eqStateEquiv`, `ineqStateEquiv`, `sppidPrimalField`, `sppidEqDualField`,
  `sppidField`, `sppid_dual_orthant_forward_invariant`, `augLagrangian`,
  `hasGradientAt_augLagrangian_x`, `hasGradientAt_augLagrangian_nu`,
  `hasGradientAt_augLagrangian_xi`, `sppid_eq_zero_iff_isKKT`,
  `sppid_eq_zero_iff_exists_isKKT`, `sppid_eq_pd_gradient_flow`,
  `hasDerivWithinAt_sppid_iff_augLagrangian_flow`.
- Concrete `n = 2, p = 1, m = 1` witness: see `FrameworkWitness.lean`.

## Source correspondence

- `sections/problem_formulation.tex` (§3.1 open-loop primal–dual system): primal gradient-flow
  open-loop formulation with multipliers `(λ, μ)`.
- `sections/eq_ineq_constraints.tex`:
  - §3.2 equality/inequality controllers: `ineqControllerOutput`, `antiWindupIneqField`,
    `sppidEqDualField`.
  - Lemma 3.1 (Nagumo tangent-cone condition and forward invariance):
    `mem_tangentConeAt_nonnegOrthant_iff`, `antiWindup_boundary_nonneg`,
    `antiWindup_mem_tangentConeAt`, `forward_invariance_dual_orthant`,
    `sppid_dual_orthant_forward_invariant`.
  - §3.2 closed-loop SPPID: `sppidMetricMatrix`, `SPPIDState`, `sppidPrimalField`, `sppidField`.
  - §3.2 augmented Lagrangian: `augLagrangian`, `augLagrangian_eq_sum_relu`.
  - Theorem 3.1 (KKT equilibria and preconditioned primal–dual gradient flow):
    `sppid_eq_zero_iff_isKKT`, `sppid_eq_zero_iff_exists_isKKT`,
    `hasGradientAt_augLagrangian_x`, `hasGradientAt_augLagrangian_nu`,
    `hasGradientAt_augLagrangian_xi`, `sppid_eq_pd_gradient_flow`,
    `hasDerivWithinAt_sppid_iff_augLagrangian_flow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_31086

open Filter Matrix Metric Set Topology
open scoped ContDiff MatrixOrder NNReal RealInnerProductSpace

noncomputable section

/-! ### 1. Nonnegative Orthant and Anti-Windup Inequality Controller -/

section AntiWindupController

/-- The nonnegative orthant `ℝ^m_{≥ 0}` inside `EuclideanSpace ℝ (Fin m)`. -/
def nonnegOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {ξ | ∀ j, 0 ≤ ξ j}

theorem nonnegOrthant_def (m : ℕ) :
    nonnegOrthant m = {ξ : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ ξ j} := rfl

@[simp, grind =] theorem mem_nonnegOrthant_iff {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} :
    ξ ∈ nonnegOrthant m ↔ ∀ j, 0 ≤ ξ j := Iff.rfl

theorem zero_mem_nonnegOrthant (m : ℕ) : (0 : EuclideanSpace ℝ (Fin m)) ∈ nonnegOrthant m :=
  fun _ ↦ le_rfl

theorem nonnegOrthant_nonempty (m : ℕ) : (nonnegOrthant m).Nonempty :=
  ⟨0, zero_mem_nonnegOrthant m⟩

theorem isClosed_nonnegOrthant (m : ℕ) : IsClosed (nonnegOrthant m) := by
  rw [show nonnegOrthant m = ⋂ j : Fin m, (fun ξ : EuclideanSpace ℝ (Fin m) ↦ ξ j) ⁻¹'
      Set.Ici 0 by ext ξ; simp]
  exact isClosed_iInter fun j ↦ isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

theorem convex_nonnegOrthant (m : ℕ) : Convex ℝ (nonnegOrthant m) := by
  intro ξ hξ η hη a b ha hb _ j
  exact add_nonneg (mul_nonneg ha (hξ j)) (mul_nonneg hb (hη j))

/-- Saturated anti-windup inequality multiplier output `μ(x, ξ) = ReLU(ξ + k_p^in g(x))`. -/
def ineqControllerOutput {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kPin : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  reluVec (ξ + kPin • g x)

theorem ineqControllerOutput_def {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kPin : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    ineqControllerOutput g kPin x ξ = reluVec (ξ + kPin • g x) := rfl
@[simp, grind =] theorem ineqControllerOutput_apply {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kPin : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    ineqControllerOutput g kPin x ξ j = max (ξ j + kPin * g x j) 0 := rfl
theorem ineqControllerOutput_nonneg {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kPin : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    0 ≤ ineqControllerOutput g kPin x ξ j := reluVec_nonneg _ j
theorem ineqControllerOutput_mem_nonnegOrthant {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kPin : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    ineqControllerOutput g kPin x ξ ∈ nonnegOrthant m := ineqControllerOutput_nonneg g kPin x ξ
theorem continuous_ineqControllerOutput {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hg : Continuous g) (kPin : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ineqControllerOutput g kPin p.1 p.2) :=
  continuous_reluVec.comp (continuous_snd.add ((hg.comp continuous_fst).const_smul kPin))

/-- Anti-windup integral controller vector field
`f_c(x, ξ) = k_i^in (ReLU(ξ + k_p^in g(x)) - ξ)`. -/
def antiWindupIneqField {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kPin kIin : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  kIin • (reluVec (ξ + kPin • g x) - ξ)

theorem antiWindupIneqField_def {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kPin kIin : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    antiWindupIneqField g kPin kIin x ξ = kIin • (reluVec (ξ + kPin • g x) - ξ) := rfl
@[simp, grind =] theorem antiWindupIneqField_apply {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kPin kIin : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    antiWindupIneqField g kPin kIin x ξ j = kIin * (max (ξ j + kPin * g x j) 0 - ξ j) := rfl
theorem continuous_antiWindupIneqField {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hg : Continuous g)
    (kPin kIin : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      antiWindupIneqField g kPin kIin p.1 p.2) :=
  ((continuous_ineqControllerOutput hg kPin).sub continuous_snd).const_smul kIin
theorem continuous_antiWindupIneqField_right {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kPin kIin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (antiWindupIneqField g kPin kIin x) :=
  ((continuous_reluVec.comp (continuous_id.add continuous_const)).sub
    continuous_id).const_smul kIin

/-- Characterization of the Bouligand tangent cone of `nonnegOrthant m` at `ξ ∈ nonnegOrthant m`:
`v ∈ tangentConeAt ℝ≥0 (nonnegOrthant m) ξ` if and only if `0 ≤ v j` whenever `ξ j = 0`. -/
theorem mem_tangentConeAt_nonnegOrthant_iff {m : ℕ} {ξ v : EuclideanSpace ℝ (Fin m)}
    (hξ : ξ ∈ nonnegOrthant m) :
    v ∈ tangentConeAt ℝ≥0 (nonnegOrthant m) ξ ↔ ∀ j, ξ j = 0 → 0 ≤ v j := by
  rw [ODE.mem_tangentConeAt_nnreal_iff_seq]
  refine ⟨fun ⟨h, y, hh_pos, _, hy, hlim⟩ j hξj ↦ ?_, fun hbd ↦ ?_⟩
  · have hcoord : Tendsto (fun k ↦ (h k)⁻¹ * (y k j - ξ j)) atTop (𝓝 (v j)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.tendsto.comp hlim).congr
        fun _ ↦ rfl
    refine ge_of_tendsto hcoord (Eventually.of_forall fun k ↦ ?_)
    rw [hξj, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (hh_pos k).le) (hy k j)
  · have hex : ∀ j : Fin m, ∃ t₀ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) t₀, 0 ≤ ξ j + t * v j := by
      intro j
      rcases eq_or_lt_of_le (hξ j) with h0 | hpos
      · exact ⟨1, one_pos, fun t ht ↦ by
          rw [← h0, zero_add]; exact mul_nonneg ht.1.le (hbd j h0.symm)⟩
      · by_cases hvj : 0 ≤ v j
        · exact ⟨1, one_pos, fun t ht ↦ add_nonneg hpos.le (mul_nonneg ht.1.le hvj)⟩
        · have hvneg : 0 < -v j := neg_pos.mpr (lt_of_not_ge hvj)
          refine ⟨ξ j / (-v j), div_pos hpos hvneg, fun t ht ↦ ?_⟩
          have hmul : t * (-v j) < ξ j := (lt_div_iff₀ hvneg).mp ht.2
          linarith
    choose t₀ ht₀_pos ht₀_nn using hex
    let T : ℝ := if hm : 0 < m then
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) t₀ else 1
    have hT_pos : 0 < T := by
      dsimp only [T]; split_ifs with hm
      · exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ ht₀_pos j
      · exact one_pos
    have hT_le : ∀ j : Fin m, T ≤ t₀ j := fun j ↦ by
      have hm : 0 < m := Fin.pos j
      dsimp only [T]; rw [dite_eq_left_of_eq_true (eq_true hm)]
      exact Finset.inf'_le _ (Finset.mem_univ j)
    let h : ℕ → ℝ := fun k ↦ T / (k + 2 : ℝ)
    have hh_pos : ∀ k, 0 < h k := fun _ ↦ by positivity
    have hh_lt : ∀ k, h k < T := fun k ↦
      div_lt_self hT_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hh0 : Tendsto h atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun k ↦ by simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
      simpa only [h, mul_zero, mul_one_div] using h1.const_mul T
    refine ⟨h, fun k ↦ ξ + h k • v, hh_pos, hh0, fun k j ↦ ?_, ?_⟩
    · exact ht₀_nn j (h k) ⟨hh_pos k, (hh_lt k).trans_le (hT_le j)⟩
    · have heq : (fun k ↦ (h k)⁻¹ • ((ξ + h k • v) - ξ)) = fun _ ↦ v := funext fun k ↦ by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hh_pos k).ne', one_smul]
      rw [heq]; exact tendsto_const_nhds

/-- Nagumo boundary condition on the nonnegative orthant for `antiWindupIneqField`:
at any `ξ` with `ξ j = 0`, the `j`-th component of `antiWindupIneqField` is nonnegative
(`0 ≤ k_i^in`). -/
theorem antiWindup_boundary_nonneg {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {kPin kIin : ℝ} (hkI : 0 ≤ kIin)
    (x : EuclideanSpace ℝ (Fin n)) {ξ : EuclideanSpace ℝ (Fin m)}
    {j : Fin m} (hξj : ξ j = 0) :
    0 ≤ antiWindupIneqField g kPin kIin x ξ j := by
  rw [antiWindupIneqField_apply, hξj, sub_zero, zero_add]
  exact mul_nonneg hkI (le_max_right _ _)

/-- For `0 ≤ k_i^in` and `ξ ∈ nonnegOrthant m`, the anti-windup field `antiWindupIneqField`
lies in the Bouligand tangent cone `tangentConeAt ℝ≥0 (nonnegOrthant m) ξ`. -/
theorem antiWindup_mem_tangentConeAt {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {kPin kIin : ℝ} (hkI : 0 ≤ kIin)
    (x : EuclideanSpace ℝ (Fin n)) {ξ : EuclideanSpace ℝ (Fin m)}
    (hξ : ξ ∈ nonnegOrthant m) :
    antiWindupIneqField g kPin kIin x ξ ∈ tangentConeAt ℝ≥0 (nonnegOrthant m) ξ := by
  have hr : reluVec (ξ + kPin • g x) ∈ nonnegOrthant m := fun j ↦ reluVec_nonneg _ j
  have hdiff : reluVec (ξ + kPin • g x) - ξ ∈ tangentConeAt ℝ≥0 (nonnegOrthant m) ξ :=
    ODE.sub_mem_tangentConeAt_of_convex (convex_nonnegOrthant m) hξ hr
  have hsmul := ODE.smul_mem_tangentConeAt hdiff ⟨kIin, hkI⟩
  have heq : (⟨kIin, hkI⟩ : ℝ≥0) • (reluVec (ξ + kPin • g x) - ξ) =
      antiWindupIneqField g kPin kIin x ξ := by
    rw [antiWindupIneqField_def]; exact NNReal.smul_def _ _
  exact heq ▸ hsmul

/-- **Forward invariance of the nonnegative orthant** under the anti-windup inequality
controller: if `0 ≤ k_i^in`, `ξ 0 ∈ nonnegOrthant m`, and `ξ` solves
`ξ̇(t) = k_i^in (ReLU(ξ(t) + k_p^in g(x(t))) - ξ(t))` on `[0, ∞)` in the right-derivative sense,
then `ξ t ∈ nonnegOrthant m` for all `t ≥ 0`. -/
theorem forward_invariance_dual_orthant {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {kPin kIin : ℝ} (hkI : 0 ≤ kIin)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {ξ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hξ0 : ξ 0 ∈ nonnegOrthant m)
    (hξ : ∀ t ≥ 0, HasDerivWithinAt ξ (antiWindupIneqField g kPin kIin (x t) (ξ t))
      (Set.Ici 0) t) :
    ∀ t ≥ 0, ξ t ∈ nonnegOrthant m := by
  intro t ht j
  let V : ℝ → ℝ := fun s ↦ -(Real.exp (kIin * s) * ξ s j)
  let V' : ℝ → ℝ := fun s ↦ -(Real.exp (kIin * s) * (kIin * max (ξ s j + kPin * g (x s) j) 0))
  have hξ_cont : ContinuousOn (fun s ↦ ξ s j) (Set.Icc 0 t) := fun s hs ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.comp_continuousWithinAt
      (hξ s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hV_cont : ContinuousOn V (Set.Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hξ_cont).neg
  have hV_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt V (V' s) (Set.Ici s) s := by
    intro s hs
    have hξj : HasDerivWithinAt (fun r ↦ ξ r j)
        (antiWindupIneqField g kPin kIin (x s) (ξ s) j) (Set.Ici s) s :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt s
        (hξ s hs.1)).mono (Set.Ici_subset_Ici.mpr hs.1)
    have hexp : HasDerivAt (fun r ↦ Real.exp (kIin * r)) (kIin * Real.exp (kIin * s)) s :=
      (((hasDerivAt_id s).const_mul kIin).exp).congr_deriv (by simp only [id_eq]; ring)
    refine (hexp.hasDerivWithinAt.mul hξj).neg.congr_deriv ?_
    dsimp only [V']; rw [antiWindupIneqField_apply]; ring
  have hV_le : ∀ s ∈ Set.Ico 0 t, V' s ≤ -(0 : ℝ) * V s := fun s _ ↦ by
    rw [neg_zero, zero_mul]
    exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (mul_nonneg hkI (le_max_right _ _)))
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    hV_cont hV_deriv hV_le ⟨ht, le_rfl⟩
  have hV0 : V 0 * Real.exp (-(0 * (t - 0))) ≤ 0 := by simp [V, hξ0 j]
  have hVt : -(Real.exp (kIin * t) * ξ t j) ≤ 0 := by simpa [V] using hgron.trans hV0
  exact nonneg_of_mul_nonneg_right (neg_nonpos.mp hVt) (Real.exp_pos (kIin * t))

end AntiWindupController

/-! ### 2. Riemannian Metric Matrix `M(x) = I_n + k_d^eq J_h(x)ᵀ J_h(x)` -/

section MetricMatrix

/-- State-dependent Riemannian metric matrix `M(x) = I_n + k_d^eq J_h(x)ᵀ J_h(x)`. -/
def sppidMetricMatrix {n p : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (kDeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  1 + kDeq • ((jacobianMatrix h x)ᵀ * jacobianMatrix h x)

theorem sppidMetricMatrix_def {n p : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (kDeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sppidMetricMatrix h kDeq x = 1 + kDeq • ((jacobianMatrix h x)ᵀ * jacobianMatrix h x) := rfl

theorem sppidMetricMatrix_isSymm {n p : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (kDeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (sppidMetricMatrix h kDeq x).IsSymm := by
  rw [sppidMetricMatrix_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem sppidMetricMatrix_isHermitian {n p : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (kDeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (sppidMetricMatrix h kDeq x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (sppidMetricMatrix_isSymm h kDeq x)

theorem one_le_sppidMetricMatrix {n p : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    {kDeq : ℝ} (hkD : 0 ≤ kDeq) (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ≤ sppidMetricMatrix h kDeq x := by
  rw [Matrix.le_iff, sppidMetricMatrix_def, add_sub_cancel_left]
  have hgram : ((jacobianMatrix h x)ᵀ * jacobianMatrix h x).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (jacobianMatrix h x)
  exact hgram.smul hkD

theorem sppidMetricMatrix_posDef {n p : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    {kDeq : ℝ} (hkD : 0 ≤ kDeq) (x : EuclideanSpace ℝ (Fin n)) :
    (sppidMetricMatrix h kDeq x).PosDef := by
  have hgram : (kDeq • ((jacobianMatrix h x)ᵀ * jacobianMatrix h x)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (jacobianMatrix h x)).smul hkD
  rw [sppidMetricMatrix_def]
  exact Matrix.PosDef.one.add_posSemidef hgram

theorem sppidMetricMatrix_isUnit {n p : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    {kDeq : ℝ} (hkD : 0 ≤ kDeq) (x : EuclideanSpace ℝ (Fin n)) :
    IsUnit (sppidMetricMatrix h kDeq x) :=
  (sppidMetricMatrix_posDef h hkD x).isUnit

@[simp, grind =] theorem sppidMetricMatrix_zero_gain {n p : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    sppidMetricMatrix h 0 x = 1 := by
  simp [sppidMetricMatrix_def]

theorem sppidMetricMatrix_linear {n p : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hh : ∀ y, h y = A.toEuclideanLin y - b) (kDeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sppidMetricMatrix h kDeq x = 1 + kDeq • (Aᵀ * A) := by
  rw [sppidMetricMatrix_def, show h = fun y ↦ A.toEuclideanLin y - b from funext hh,
    jacobianMatrix_linear]

section MetricUpperBound

open scoped Matrix.Norms.L2Operator

theorem sppidMetricMatrix_le_smul_one {n p : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    {kDeq aMax : ℝ} (hkD : 0 ≤ kDeq) (haMax : 0 ≤ aMax) (x : EuclideanSpace ℝ (Fin n))
    (hbd : jacobianMatrix h x * (jacobianMatrix h x)ᵀ ≤ aMax • (1 : Matrix (Fin p) (Fin p) ℝ)) :
    sppidMetricMatrix h kDeq x ≤ (1 + kDeq * aMax) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let J := jacobianMatrix h x
  have hJJt_psd : (J * Jᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self Jᵀ
  have hJJt_norm : ‖J * Jᵀ‖ ≤ aMax := by
    refine (Matrix.l2_opNorm_le_of_le hJJt_psd hbd).trans ?_
    rw [norm_smul, Real.norm_of_nonneg haMax]
    exact mul_le_of_le_one_right haMax Matrix.l2_opNorm_one_le
  have hJ_sq : ‖J‖ ^ 2 ≤ aMax := by
    have h1 : ‖J * Jᵀ‖ = ‖J‖ ^ 2 := by
      calc ‖J * Jᵀ‖ = ‖Jᵀᴴ * Jᵀ‖ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
        _ = ‖Jᵀ‖ * ‖Jᵀ‖ := Matrix.l2_opNorm_conjTranspose_mul_self Jᵀ
        _ = ‖J‖ ^ 2 := by
            rw [show ‖Jᵀ‖ = ‖J‖ by
              simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
                Matrix.l2_opNorm_conjTranspose J, sq]
    rwa [← h1]
  have hJtJ_le : Jᵀ * J ≤ aMax • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hsym : (Jᵀ * J).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self J
    rw [Matrix.le_iff_forall_inner_toEuclideanLin_le hsym
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul aMax))]
    intro v
    have hinner : ⟪v, (Jᵀ * J).toEuclideanLin v⟫ = ‖J.toEuclideanLin v‖ ^ 2 := by
      have hsq := Matrix.weightedNorm_eq_norm_toEuclideanLin (A := J) (M := Jᵀ * J) rfl v
      have hpsd : (Jᵀ * J).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self J
      rw [← hsq, Matrix.weightedNorm_sq_of_posSemidef hpsd v]
    have hI : (aMax • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v = aMax • v := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [hinner, hI, real_inner_smul_right, real_inner_self_eq_norm_sq]
    calc ‖J.toEuclideanLin v‖ ^ 2
        ≤ (‖J‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le J v) 2
      _ = ‖J‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ aMax * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hJ_sq (sq_nonneg _)
  rw [sppidMetricMatrix_def, add_smul, one_smul, ← smul_smul]
  refine add_le_add le_rfl (Matrix.le_iff.mpr ?_)
  simpa only [smul_sub, smul_smul] using (Matrix.le_iff.mp hJtJ_le).smul hkD

end MetricUpperBound

section MetricContinuityAndSmoothness

theorem continuousAt_sppidMetricMatrix {n p : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} (hh : ContDiffAt ℝ 1 h x) (kDeq : ℝ) :
    ContinuousAt (sppidMetricMatrix h kDeq) x := by
  have hjac := continuousAt_jacobianMatrix_of_contDiffAt hh
  have hgram : ContinuousAt (fun A : Matrix (Fin p) (Fin n) ℝ ↦ Aᵀ * A) (jacobianMatrix h x) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).continuousAt
  exact continuousAt_const.add ((hgram.comp hjac).const_smul kDeq)

theorem continuousOn_sppidMetricMatrix {n p : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsOpen X) (hh : ContDiffOn ℝ 1 h X) (kDeq : ℝ) :
    ContinuousOn (sppidMetricMatrix h kDeq) X := fun _ hx ↦
  (continuousAt_sppidMetricMatrix (hh.contDiffAt (hX.mem_nhds hx)) kDeq).continuousWithinAt

theorem continuous_sppidMetricMatrix {n p : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hh : ContDiff ℝ 1 h) (kDeq : ℝ) :
    Continuous (sppidMetricMatrix h kDeq) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_sppidMetricMatrix hh.contDiffAt kDeq

theorem continuousAt_sppidMetricMatrix_inv {n p : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} (hh : ContDiffAt ℝ 1 h x) {kDeq : ℝ} (hkD : 0 ≤ kDeq) :
    ContinuousAt (fun y ↦ (sppidMetricMatrix h kDeq y)⁻¹) x := by
  have hdet_ne : (sppidMetricMatrix h kDeq x).det ≠ 0 :=
    (sppidMetricMatrix_posDef h hkD x).det_pos.ne'
  have hring : ContinuousAt (Ring.inverse : ℝ → ℝ) (sppidMetricMatrix h kDeq x).det := by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet_ne
  exact (_root_.continuousAt_matrix_inv (sppidMetricMatrix h kDeq x) hring).comp
    (continuousAt_sppidMetricMatrix hh kDeq)

theorem continuousOn_sppidMetricMatrix_inv {n p : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsOpen X) (hh : ContDiffOn ℝ 1 h X)
    {kDeq : ℝ} (hkD : 0 ≤ kDeq) :
    ContinuousOn (fun y ↦ (sppidMetricMatrix h kDeq y)⁻¹) X := fun _ hx ↦
  (continuousAt_sppidMetricMatrix_inv (hh.contDiffAt (hX.mem_nhds hx)) hkD).continuousWithinAt

theorem continuous_sppidMetricMatrix_inv {n p : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hh : ContDiff ℝ 1 h) {kDeq : ℝ} (hkD : 0 ≤ kDeq) :
    Continuous (fun y ↦ (sppidMetricMatrix h kDeq y)⁻¹) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_sppidMetricMatrix_inv hh.contDiffAt hkD

section L2OpSmoothness

open scoped Matrix.Norms.L2Operator

private def fderivToJacobianLM (n p : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)) →ₗ[ℝ] Matrix (Fin p) (Fin n) ℝ where
  toFun L := Matrix.of fun j i ↦ (L (EuclideanSpace.single i 1)) j
  map_add' _ _ := by ext j i; simp
  map_smul' _ _ := by ext j i; simp

private def fderivToJacobianCLM (n p : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)) →L[ℝ] Matrix (Fin p) (Fin n) ℝ :=
  (fderivToJacobianLM n p).toContinuousLinearMap

private lemma contDiff_transposeMul (n p : ℕ) :
    ContDiff ℝ ω (fun q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ ↦ q.1ᵀ * q.2) :=
  IsBoundedBilinearMap.contDiff (𝕜 := ℝ)
    { add_left := fun A₁ A₂ C ↦ by rw [Matrix.transpose_add, Matrix.add_mul]
      smul_left := fun c A C ↦ by rw [Matrix.transpose_smul, Matrix.smul_mul]
      add_right := fun A C₁ C₂ ↦ Matrix.mul_add _ _ _
      smul_right := fun c A C ↦ Matrix.mul_smul _ c C
      bound := ⟨1, zero_lt_one, fun A C ↦ by
        rw [one_mul]
        calc ‖Aᵀ * C‖ ≤ ‖Aᵀ‖ * ‖C‖ := Matrix.l2_opNorm_mul Aᵀ C
          _ = ‖A‖ * ‖C‖ := by
            rw [show ‖Aᵀ‖ = ‖A‖ by
              simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
                Matrix.l2_opNorm_conjTranspose A]⟩ }

theorem contDiffAt_jacobianMatrix {n p : ℕ} {m k : ℕ∞ω} (hm : m + 1 ≤ k)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ k φ x) :
    ContDiffAt ℝ m (jacobianMatrix φ) x := by
  have h1 : ContDiffAt ℝ 1 φ x := hφ.of_le (le_trans (by simp) hm)
  have hev : ∀ᶠ y in 𝓝 x, jacobianMatrix φ y = fderivToJacobianCLM n p (fderiv ℝ φ y) := by
    filter_upwards [h1.eventually (by simp)] with y hy
    have hdy : DifferentiableAt ℝ φ y := hy.differentiableAt one_ne_zero
    ext j i
    rw [jacobianMatrix_eq_fderiv_single]
    change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ φ) y (EuclideanSpace.single i 1) =
      (fderiv ℝ φ y (EuclideanSpace.single i 1)) j
    rw [((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y hdy.hasFDerivAt).fderiv]; rfl
  have hcomp := (fderivToJacobianCLM n p).contDiff.contDiffAt.comp x (hφ.fderiv_right hm)
  exact hcomp.congr_of_eventuallyEq hev

theorem contDiffOn_jacobianMatrix {n p : ℕ} {m k : ℕ∞ω} (hm : m + 1 ≤ k)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsOpen X) (hφ : ContDiffOn ℝ k φ X) :
    ContDiffOn ℝ m (jacobianMatrix φ) X := fun _ hx ↦
  (contDiffAt_jacobianMatrix hm (hφ.contDiffAt (hX.mem_nhds hx))).contDiffWithinAt

theorem contDiff_jacobianMatrix {n p : ℕ} {m k : ℕ∞ω} (hm : m + 1 ≤ k)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hφ : ContDiff ℝ k φ) :
    ContDiff ℝ m (jacobianMatrix φ) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_jacobianMatrix hm hφ.contDiffAt

theorem contDiffAt_sppidMetricMatrix {n p : ℕ} {m k : ℕ∞ω} (hm : m + 1 ≤ k)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} (hh : ContDiffAt ℝ k h x) (kDeq : ℝ) :
    ContDiffAt ℝ m (sppidMetricMatrix h kDeq) x := by
  have hjac := contDiffAt_jacobianMatrix hm hh
  have hgram : ContDiffAt ℝ m (fun y ↦ (jacobianMatrix h y)ᵀ * jacobianMatrix h y) x :=
    ((contDiff_transposeMul n p).contDiffAt.of_le le_top).comp x (hjac.prodMk hjac)
  exact contDiffAt_const.add (hgram.const_smul kDeq)

theorem contDiffOn_sppidMetricMatrix {n p : ℕ} {m k : ℕ∞ω} (hm : m + 1 ≤ k)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsOpen X) (hh : ContDiffOn ℝ k h X) (kDeq : ℝ) :
    ContDiffOn ℝ m (sppidMetricMatrix h kDeq) X := fun _ hx ↦
  (contDiffAt_sppidMetricMatrix hm (hh.contDiffAt (hX.mem_nhds hx)) kDeq).contDiffWithinAt

theorem contDiff_sppidMetricMatrix {n p : ℕ} {m k : ℕ∞ω} (hm : m + 1 ≤ k)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hh : ContDiff ℝ k h) (kDeq : ℝ) :
    ContDiff ℝ m (sppidMetricMatrix h kDeq) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_sppidMetricMatrix hm hh.contDiffAt kDeq

theorem contDiffAt_sppidMetricMatrix_inv {n p : ℕ} {m k : ℕ∞ω} (hm : m + 1 ≤ k)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} (hh : ContDiffAt ℝ k h x) {kDeq : ℝ} (hkD : 0 ≤ kDeq) :
    ContDiffAt ℝ m (fun y ↦ (sppidMetricMatrix h kDeq y)⁻¹) x := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.completeSpace ℝ _
  have hinv_eq : (fun y ↦ (sppidMetricMatrix h kDeq y)⁻¹) =
      fun y ↦ Ring.inverse (sppidMetricMatrix h kDeq y) :=
    funext fun y ↦ Matrix.nonsing_inv_eq_ringInverse (sppidMetricMatrix h kDeq y)
  rw [hinv_eq]
  exact (contDiffAt_ringInverse ℝ (sppidMetricMatrix_isUnit h hkD x).unit).comp x
    (contDiffAt_sppidMetricMatrix hm hh kDeq)

theorem contDiffOn_sppidMetricMatrix_inv {n p : ℕ} {m k : ℕ∞ω} (hm : m + 1 ≤ k)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsOpen X) (hh : ContDiffOn ℝ k h X)
    {kDeq : ℝ} (hkD : 0 ≤ kDeq) :
    ContDiffOn ℝ m (fun y ↦ (sppidMetricMatrix h kDeq y)⁻¹) X := fun _ hx ↦
  (contDiffAt_sppidMetricMatrix_inv hm (hh.contDiffAt (hX.mem_nhds hx)) hkD).contDiffWithinAt

theorem contDiff_sppidMetricMatrix_inv {n p : ℕ} {m k : ℕ∞ω} (hm : m + 1 ≤ k)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hh : ContDiff ℝ k h) {kDeq : ℝ} (hkD : 0 ≤ kDeq) :
    ContDiff ℝ m (fun y ↦ (sppidMetricMatrix h kDeq y)⁻¹) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_sppidMetricMatrix_inv hm hh.contDiffAt hkD

end L2OpSmoothness

section NormFreeSmoothness

open scoped Matrix.Norms.L2Operator in
private def toEuclideanCLMCont (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      map_add' := map_add _
      map_smul' := map_smul _ }

theorem contDiffAt_toEuclideanCLM_sppidMetricMatrix_inv {n p : ℕ} {m k : ℕ∞ω} (hm : m + 1 ≤ k)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} (hh : ContDiffAt ℝ k h x) {kDeq : ℝ} (hkD : 0 ≤ kDeq) :
    ContDiffAt ℝ m (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (sppidMetricMatrix h kDeq y)⁻¹) x := by
  open scoped Matrix.Norms.L2Operator in
  change ContDiffAt ℝ m (fun y ↦ (toEuclideanCLMCont n) (sppidMetricMatrix h kDeq y)⁻¹) x
  exact ((toEuclideanCLMCont n).contDiff.contDiffAt.comp x
    (contDiffAt_sppidMetricMatrix_inv hm hh hkD)).congr_of_eventuallyEq (Eventually.of_forall
      fun _ ↦ rfl)

theorem contDiffOn_toEuclideanCLM_sppidMetricMatrix_inv {n p : ℕ} {m k : ℕ∞ω} (hm : m + 1 ≤ k)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsOpen X) (hh : ContDiffOn ℝ k h X)
    {kDeq : ℝ} (hkD : 0 ≤ kDeq) :
    ContDiffOn ℝ m (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (sppidMetricMatrix h kDeq y)⁻¹) X :=
  fun _ hx ↦ (contDiffAt_toEuclideanCLM_sppidMetricMatrix_inv hm
    (hh.contDiffAt (hX.mem_nhds hx)) hkD).contDiffWithinAt

theorem contDiff_toEuclideanCLM_sppidMetricMatrix_inv {n p : ℕ} {m k : ℕ∞ω} (hm : m + 1 ≤ k)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hh : ContDiff ℝ k h) {kDeq : ℝ} (hkD : 0 ≤ kDeq) :
    ContDiff ℝ m (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (sppidMetricMatrix h kDeq y)⁻¹) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_toEuclideanCLM_sppidMetricMatrix_inv hm hh.contDiffAt hkD

end NormFreeSmoothness

end MetricContinuityAndSmoothness

end MetricMatrix

/-! ### 3. SPPID State Packing, Closed-Loop Flow, and Augmented Lagrangian -/

section SPPIDFramework

section StatePacking

/-- Joint primal–dual state space `ℝ^{n + p + m}` for SPPID `(x, ν, ξ)`. -/
abbrev SPPIDState (n p m : ℕ) := EuclideanSpace ℝ (Fin n ⊕ (Fin p ⊕ Fin m))

/-- Pack primal state `x`, equality integral state `ν`, and inequality integral state `ξ` into
`SPPIDState n p m`. -/
def sppidPack {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) : SPPIDState n p m :=
  WithLp.toLp 2 (Sum.elim x.ofLp (Sum.elim ν.ofLp ξ.ofLp))

theorem sppidPack_def {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m)) :
    sppidPack x ν ξ = WithLp.toLp 2 (Sum.elim x.ofLp (Sum.elim ν.ofLp ξ.ofLp)) := rfl
@[simp, grind =] theorem sppidPack_apply_inl {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    sppidPack x ν ξ (Sum.inl i) = x i := rfl
@[simp, grind =] theorem sppidPack_apply_inr_inl {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m)) (i : Fin p) :
    sppidPack x ν ξ (Sum.inr (Sum.inl i)) = ν i := rfl
@[simp, grind =] theorem sppidPack_apply_inr_inr {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    sppidPack x ν ξ (Sum.inr (Sum.inr j)) = ξ j := rfl

/-- Continuous linear projection extracting the primal component `x` from `SPPIDState n p m`. -/
def sppidPrimal {n p m : ℕ} : SPPIDState n p m →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 (fun i ↦ z (Sum.inl i))
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)).continuous)

/-- Continuous linear projection extracting the equality integral state `ν` from
`SPPIDState n p m`. -/
def sppidNu {n p m : ℕ} : SPPIDState n p m →L[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun z := WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inl i)))
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl i))).continuous)

/-- Continuous linear projection extracting the inequality integral state `ξ` from
`SPPIDState n p m`. -/
def sppidXi {n p m : ℕ} : SPPIDState n p m →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun z := WithLp.toLp 2 (fun j ↦ z (Sum.inr (Sum.inr j)))
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
    (continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr j))).continuous)

theorem sppidPrimal_def {n p m : ℕ} (z : SPPIDState n p m) :
    sppidPrimal z = WithLp.toLp 2 (fun i ↦ z (Sum.inl i)) := rfl
theorem sppidNu_def {n p m : ℕ} (z : SPPIDState n p m) :
    sppidNu z = WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inl i))) := rfl
theorem sppidXi_def {n p m : ℕ} (z : SPPIDState n p m) :
    sppidXi z = WithLp.toLp 2 (fun j ↦ z (Sum.inr (Sum.inr j))) := rfl
@[simp, grind =] theorem sppidPrimal_apply {n p m : ℕ} (z : SPPIDState n p m) (i : Fin n) :
    sppidPrimal z i = z (Sum.inl i) := rfl
@[simp, grind =] theorem sppidNu_apply {n p m : ℕ} (z : SPPIDState n p m) (i : Fin p) :
    sppidNu z i = z (Sum.inr (Sum.inl i)) := rfl
@[simp, grind =] theorem sppidXi_apply {n p m : ℕ} (z : SPPIDState n p m) (j : Fin m) :
    sppidXi z j = z (Sum.inr (Sum.inr j)) := rfl
@[simp, grind =] theorem sppidPrimal_sppidPack {n p m : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) : sppidPrimal (sppidPack x ν ξ) = x := by ext i; rfl
@[simp, grind =] theorem sppidNu_sppidPack {n p m : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) : sppidNu (sppidPack x ν ξ) = ν := by ext i; rfl
@[simp, grind =] theorem sppidXi_sppidPack {n p m : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) : sppidXi (sppidPack x ν ξ) = ξ := by ext j; rfl
@[simp, grind =] theorem sppidPack_eta {n p m : ℕ} (z : SPPIDState n p m) :
    sppidPack (sppidPrimal z) (sppidNu z) (sppidXi z) = z := by ext (i | (i | j)) <;> rfl
@[simp, grind =] theorem sppidPack_zero {n p m : ℕ} :
    sppidPack (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin p))
      (0 : EuclideanSpace ℝ (Fin m)) = 0 := by ext (i | (i | j)) <;> rfl
theorem sppidPack_add {n p m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (ν₁ ν₂ : EuclideanSpace ℝ (Fin p)) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin m)) :
    sppidPack (x₁ + x₂) (ν₁ + ν₂) (ξ₁ + ξ₂) =
      sppidPack x₁ ν₁ ξ₁ + sppidPack x₂ ν₂ ξ₂ := by ext (i | (i | j)) <;> rfl
theorem sppidPack_sub {n p m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (ν₁ ν₂ : EuclideanSpace ℝ (Fin p)) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin m)) :
    sppidPack (x₁ - x₂) (ν₁ - ν₂) (ξ₁ - ξ₂) =
      sppidPack x₁ ν₁ ξ₁ - sppidPack x₂ ν₂ ξ₂ := by ext (i | (i | j)) <;> rfl
theorem sppidPack_neg {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m)) :
    sppidPack (-x) (-ν) (-ξ) = -sppidPack x ν ξ := by ext (i | (i | j)) <;> rfl
theorem sppidPack_smul {n p m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m)) :
    sppidPack (c • x) (c • ν) (c • ξ) = c • sppidPack x ν ξ := by ext (i | (i | j)) <;> rfl
theorem sppidPack_eq_iff {n p m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (ν₁ ν₂ : EuclideanSpace ℝ (Fin p)) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin m)) :
    sppidPack x₁ ν₁ ξ₁ = sppidPack x₂ ν₂ ξ₂ ↔ x₁ = x₂ ∧ ν₁ = ν₂ ∧ ξ₁ = ξ₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg sppidPrimal h,
      by simpa using congrArg sppidNu h, by simpa using congrArg sppidXi h⟩,
    fun ⟨hx, hν, hξ⟩ ↦ by subst hx hν hξ; rfl⟩
theorem sppidPack_eq_zero_iff {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m)) :
    sppidPack x ν ξ = 0 ↔ x = 0 ∧ ν = 0 ∧ ξ = 0 := by
  simpa only [sppidPack_zero] using sppidPack_eq_iff x 0 ν 0 ξ 0

theorem inner_sppidPack {n p m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (ν₁ ν₂ : EuclideanSpace ℝ (Fin p)) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪sppidPack x₁ ν₁ ξ₁, sppidPack x₂ ν₂ ξ₂⟫ = ⟪x₁, x₂⟫ + ⟪ν₁, ν₂⟫ + ⟪ξ₁, ξ₂⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, sppidPack_apply_inl,
    sppidPack_apply_inr_inl, sppidPack_apply_inr_inr, add_assoc]

theorem norm_sq_sppidPack {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m)) :
    ‖sppidPack x ν ξ‖ ^ 2 = ‖x‖ ^ 2 + ‖ν‖ ^ 2 + ‖ξ‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sppidPack]

private def sppidPackCLM (n p m : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      SPPIDState n p m where
  toFun q := sppidPack q.1 q.2.1 q.2.2
  map_add' _ _ := by ext (i | (i | j)) <;> rfl
  map_smul' _ _ := by ext (i | (i | j)) <;> rfl
  cont := by
    refine (PiLp.continuous_toLp 2
      (fun _ : Fin n ⊕ (Fin p ⊕ Fin m) ↦ ℝ)).comp (continuous_pi ?_)
    rintro (i | (i | j))
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp continuous_fst
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp
        (continuous_fst.comp continuous_snd)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).comp
        (continuous_snd.comp continuous_snd)

theorem continuous_sppidPack (n p m : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
      EuclideanSpace ℝ (Fin m) ↦ sppidPack q.1 q.2.1 q.2.2) :=
  (sppidPackCLM n p m).continuous

theorem Continuous.sppidPack {α : Type*} [TopologicalSpace α] {n p m : ℕ}
    {x : α → EuclideanSpace ℝ (Fin n)} {ν : α → EuclideanSpace ℝ (Fin p)}
    {ξ : α → EuclideanSpace ℝ (Fin m)}
    (hx : Continuous x) (hν : Continuous ν) (hξ : Continuous ξ) :
    Continuous (fun a ↦ Papers.arxiv_2609_31086.sppidPack (x a) (ν a) (ξ a)) :=
  (continuous_sppidPack n p m).comp (hx.prodMk (hν.prodMk hξ))

theorem hasDerivWithinAt_sppidPack_iff {n p m : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {ν : ℝ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin m)}
    {x' : EuclideanSpace ℝ (Fin n)} {ν' : EuclideanSpace ℝ (Fin p)}
    {ξ' : EuclideanSpace ℝ (Fin m)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun r ↦ sppidPack (x r) (ν r) (ξ r)) (sppidPack x' ν' ξ') s t ↔
      HasDerivWithinAt x x' s t ∧ HasDerivWithinAt ν ν' s t ∧ HasDerivWithinAt ξ ξ' s t := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hx, hν, hξ⟩ ↦ ?_⟩
  · simpa only [Function.comp_def, sppidPrimal_sppidPack] using
      sppidPrimal.hasFDerivAt.comp_hasDerivWithinAt t h
  · simpa only [Function.comp_def, sppidNu_sppidPack] using
      sppidNu.hasFDerivAt.comp_hasDerivWithinAt t h
  · simpa only [Function.comp_def, sppidXi_sppidPack] using
      sppidXi.hasFDerivAt.comp_hasDerivWithinAt t h
  · exact (sppidPackCLM n p m).hasFDerivAt.comp_hasDerivWithinAt t
      (HasDerivWithinAt.prodMk hx (HasDerivWithinAt.prodMk hν hξ))

theorem hasDerivAt_sppidPack_iff {n p m : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {ν : ℝ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin m)}
    {x' : EuclideanSpace ℝ (Fin n)} {ν' : EuclideanSpace ℝ (Fin p)}
    {ξ' : EuclideanSpace ℝ (Fin m)} {t : ℝ} :
    HasDerivAt (fun r ↦ sppidPack (x r) (ν r) (ξ r)) (sppidPack x' ν' ξ') t ↔
      HasDerivAt x x' t ∧ HasDerivAt ν ν' t ∧ HasDerivAt ξ ξ' t := by
  simp only [← hasDerivWithinAt_univ, hasDerivWithinAt_sppidPack_iff]

theorem hasDerivWithinAt_sppid_iff {n p m : ℕ}
    {z : ℝ → SPPIDState n p m} {z' : SPPIDState n p m} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt z z' s t ↔
      HasDerivWithinAt (fun r ↦ sppidPrimal (z r)) (sppidPrimal z') s t ∧
      HasDerivWithinAt (fun r ↦ sppidNu (z r)) (sppidNu z') s t ∧
      HasDerivWithinAt (fun r ↦ sppidXi (z r)) (sppidXi z') s t := by
  have heq : z = fun r ↦ sppidPack (sppidPrimal (z r)) (sppidNu (z r)) (sppidXi (z r)) :=
    funext fun r ↦ (sppidPack_eta (z r)).symm
  conv_lhs => rw [heq, ← sppidPack_eta z']
  exact hasDerivWithinAt_sppidPack_iff

theorem hasDerivAt_sppid_iff {n p m : ℕ}
    {z : ℝ → SPPIDState n p m} {z' : SPPIDState n p m} {t : ℝ} :
    HasDerivAt z z' t ↔
      HasDerivAt (fun r ↦ sppidPrimal (z r)) (sppidPrimal z') t ∧
      HasDerivAt (fun r ↦ sppidNu (z r)) (sppidNu z') t ∧
      HasDerivAt (fun r ↦ sppidXi (z r)) (sppidXi z') t := by
  simp only [← hasDerivWithinAt_univ, hasDerivWithinAt_sppid_iff]

/-- Linear isometry equivalence embedding equality-constrained state `(x, ν)` into
`SPPIDState n p 0`. -/
def eqStateEquiv (n p : ℕ) : EuclideanSpace ℝ (Fin n ⊕ Fin p) ≃ₗᵢ[ℝ] SPPIDState n p 0 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((Equiv.refl (Fin n)).sumCongr (Equiv.sumEmpty (Fin p) (Fin 0)).symm)

/-- Linear isometry equivalence embedding inequality-constrained state `(x, ξ)` into
`SPPIDState n 0 m`. -/
def ineqStateEquiv (n m : ℕ) : EuclideanSpace ℝ (Fin n ⊕ Fin m) ≃ₗᵢ[ℝ] SPPIDState n 0 m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((Equiv.refl (Fin n)).sumCongr (Equiv.emptySum (Fin 0) (Fin m)).symm)

theorem sppidPrimal_eqStateEquiv {n p : ℕ}
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin p)) (i : Fin n) :
    sppidPrimal (eqStateEquiv n p w) i = w (Sum.inl i) := rfl
theorem sppidNu_eqStateEquiv {n p : ℕ}
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin p)) (i : Fin p) :
    sppidNu (eqStateEquiv n p w) i = w (Sum.inr i) := rfl
@[simp, grind =] theorem sppidXi_eqStateEquiv {n p : ℕ}
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin p)) :
    sppidXi (eqStateEquiv n p w) = 0 := by ext j; exact Fin.elim0 j
@[simp, grind =] theorem eqStateEquiv_apply_sum {n p : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p)) :
    eqStateEquiv n p (WithLp.toLp 2 (Sum.elim x.ofLp ν.ofLp)) = sppidPack x ν 0 := by
  ext (i | (i | j)); exacts [rfl, rfl, Fin.elim0 j]
@[simp, grind =] theorem eqStateEquiv_symm_sppidPack {n p : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin 0)) :
    (eqStateEquiv n p).symm (sppidPack x ν ξ) = WithLp.toLp 2 (Sum.elim x.ofLp ν.ofLp) := by
  ext (i | i) <;> rfl
theorem sppidPrimal_ineqStateEquiv {n m : ℕ}
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin m)) (i : Fin n) :
    sppidPrimal (ineqStateEquiv n m w) i = w (Sum.inl i) := rfl
@[simp, grind =] theorem sppidNu_ineqStateEquiv {n m : ℕ}
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    sppidNu (ineqStateEquiv n m w) = 0 := by ext i; exact Fin.elim0 i
theorem sppidXi_ineqStateEquiv {n m : ℕ}
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin m)) (j : Fin m) :
    sppidXi (ineqStateEquiv n m w) j = w (Sum.inr j) := rfl
@[simp, grind =] theorem ineqStateEquiv_apply_sum {n m : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    ineqStateEquiv n m (WithLp.toLp 2 (Sum.elim x.ofLp ξ.ofLp)) = sppidPack x 0 ξ := by
  ext (i | (i | j)); exacts [rfl, Fin.elim0 i, rfl]
@[simp, grind =] theorem ineqStateEquiv_symm_sppidPack {n m : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin 0)) (ξ : EuclideanSpace ℝ (Fin m)) :
    (ineqStateEquiv n m).symm (sppidPack x ν ξ) = WithLp.toLp 2 (Sum.elim x.ofLp ξ.ofLp) := by
  ext (i | j) <;> rfl

end StatePacking

section DynamicsAndAugmentedLagrangian

variable {n p m : ℕ}
variable (f : EuclideanSpace ℝ (Fin n) → ℝ)
variable (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
variable (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- Primal component of the closed-loop SPPID vector field:
`-M(x)⁻¹ (∇f(x) + J_h(x)ᵀ(ν + k_p^eq h(x)) + J_g(x)ᵀ ReLU(ξ + k_p^in g(x)))`. -/
def sppidPrimalField (kPeq kDeq kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  -(sppidMetricMatrix h kDeq x)⁻¹.toEuclideanLin
    (gradient f x +
      (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x) +
      (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x)))

theorem sppidPrimalField_def (kPeq kDeq kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    sppidPrimalField f h g kPeq kDeq kPin x ν ξ =
      -(sppidMetricMatrix h kDeq x)⁻¹.toEuclideanLin
        (gradient f x +
          (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x) +
          (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x))) := rfl

theorem sppidPrimalField_eq_ineqControllerOutput (kPeq kDeq kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    sppidPrimalField f h g kPeq kDeq kPin x ν ξ =
      -(sppidMetricMatrix h kDeq x)⁻¹.toEuclideanLin
        (gradient f x +
          (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x) +
          (jacobianMatrix g x)ᵀ.toEuclideanLin (ineqControllerOutput g kPin x ξ)) := rfl

/-- **Implicit-to-explicit primal velocity equivalence** (§3.2). -/
theorem sppid_implicit_iff_explicit (kPeq : ℝ) {kDeq : ℝ} (hkDeq : 0 ≤ kDeq) (kPin : ℝ)
    (x xDot : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    xDot = -gradient f x -
        (jacobianMatrix h x)ᵀ.toEuclideanLin
          (ν + kPeq • h x + kDeq • (jacobianMatrix h x).toEuclideanLin xDot) -
        (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x)) ↔
      xDot = sppidPrimalField f h g kPeq kDeq kPin x ν ξ := by
  let M := sppidMetricMatrix h kDeq x
  let q := gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x) +
    (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x))
  have hMu := (Matrix.isUnit_iff_isUnit_det M).mp (sppidMetricMatrix_isUnit h hkDeq x)
  have hMx : M.toEuclideanLin xDot = xDot + kDeq • (jacobianMatrix h x)ᵀ.toEuclideanLin
      ((jacobianMatrix h x).toEuclideanLin xDot) := by
    simp [M, sppidMetricMatrix_def, map_add, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [show (xDot = -gradient f x - (jacobianMatrix h x)ᵀ.toEuclideanLin
      (ν + kPeq • h x + kDeq • (jacobianMatrix h x).toEuclideanLin xDot) -
      (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x))) ↔
      M.toEuclideanLin xDot = -q by
    rw [map_add, map_smul, hMx]; dsimp only [q]
    set c := kDeq • (jacobianMatrix h x)ᵀ.toEuclideanLin ((jacobianMatrix h x).toEuclideanLin xDot)
    exact ⟨fun heq ↦ by
      calc xDot + c = (-gradient f x - ((jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x) + c) -
            (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x))) + c :=
          congrArg (· + c) heq
        _ = -(gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x) +
            (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x))) := by abel,
      fun heq ↦ eq_of_sub_eq_zero (by
        calc _ = (xDot + c) + (gradient f x +
            (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x) +
            (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x))) := by abel
          _ = 0 := by rw [heq]; abel)⟩, sppidPrimalField_def]
  change M.toEuclideanLin xDot = -q ↔ xDot = -M⁻¹.toEuclideanLin q
  refine ⟨fun hM ↦ ?_, fun hx ↦ ?_⟩
  · simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one, ← Matrix.mul_toEuclideanLin_apply,
      Matrix.nonsing_inv_mul M hMu] using congrArg M⁻¹.toEuclideanLin hM
  · rw [hx, map_neg, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv M hMu]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

/-- Equality dual integral component `k_i^eq h(x)` of the SPPID vector field. -/
def sppidEqDualField (kIeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  kIeq • h x
theorem sppidEqDualField_def (kIeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sppidEqDualField h kIeq x = kIeq • h x := rfl
@[simp, grind =] theorem sppidEqDualField_apply (kIeq : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin p) : sppidEqDualField h kIeq x i = kIeq * h x i := rfl

/-- Full closed-loop SPPID vector field on `SPPIDState n p m`. -/
def sppidField (kPeq kIeq kDeq kPin kIin : ℝ) (z : SPPIDState n p m) : SPPIDState n p m :=
  sppidPack
    (sppidPrimalField f h g kPeq kDeq kPin (sppidPrimal z) (sppidNu z) (sppidXi z))
    (sppidEqDualField h kIeq (sppidPrimal z))
    (antiWindupIneqField g kPin kIin (sppidPrimal z) (sppidXi z))

theorem sppidField_def (kPeq kIeq kDeq kPin kIin : ℝ) (z : SPPIDState n p m) :
    sppidField f h g kPeq kIeq kDeq kPin kIin z =
      sppidPack
        (sppidPrimalField f h g kPeq kDeq kPin (sppidPrimal z) (sppidNu z) (sppidXi z))
        (sppidEqDualField h kIeq (sppidPrimal z))
        (antiWindupIneqField g kPin kIin (sppidPrimal z) (sppidXi z)) := rfl
theorem sppidField_sppidPack (kPeq kIeq kDeq kPin kIin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    sppidField f h g kPeq kIeq kDeq kPin kIin (sppidPack x ν ξ) =
      sppidPack (sppidPrimalField f h g kPeq kDeq kPin x ν ξ)
        (sppidEqDualField h kIeq x) (antiWindupIneqField g kPin kIin x ξ) := rfl
@[simp, grind =] theorem sppidPrimal_sppidField (kPeq kIeq kDeq kPin kIin : ℝ)
    (z : SPPIDState n p m) :
    sppidPrimal (sppidField f h g kPeq kIeq kDeq kPin kIin z) =
      sppidPrimalField f h g kPeq kDeq kPin (sppidPrimal z) (sppidNu z) (sppidXi z) := rfl
@[simp, grind =] theorem sppidNu_sppidField (kPeq kIeq kDeq kPin kIin : ℝ)
    (z : SPPIDState n p m) :
    sppidNu (sppidField f h g kPeq kIeq kDeq kPin kIin z) =
      sppidEqDualField h kIeq (sppidPrimal z) := rfl
@[simp, grind =] theorem sppidXi_sppidField (kPeq kIeq kDeq kPin kIin : ℝ)
    (z : SPPIDState n p m) :
    sppidXi (sppidField f h g kPeq kIeq kDeq kPin kIin z) =
      antiWindupIneqField g kPin kIin (sppidPrimal z) (sppidXi z) := rfl

private lemma continuous_transpose_mulVec {α : Type*} [TopologicalSpace α] {d k : ℕ}
    {J : α → Matrix (Fin k) (Fin d) ℝ} {v : α → EuclideanSpace ℝ (Fin k)}
    (hJ : Continuous J) (hv : Continuous v) :
    Continuous (fun a ↦ (J a)ᵀ.toEuclideanLin (v a)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  change Continuous fun a ↦ ∑ j : Fin k, J a j i * v a j
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((hJ.matrix_elem j i).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hv))

private lemma continuous_mulVec_euclid {α : Type*} [TopologicalSpace α] {d k : ℕ}
    {M : α → Matrix (Fin k) (Fin d) ℝ} {v : α → EuclideanSpace ℝ (Fin d)}
    (hM : Continuous M) (hv : Continuous v) :
    Continuous (fun a ↦ (M a).toEuclideanLin (v a)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  change Continuous fun a ↦ ∑ j : Fin d, M a i j * v a j
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((hM.matrix_elem i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hv))

theorem continuous_sppidField {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) (hg : ContDiff ℝ 1 g)
    (kPeq kIeq : ℝ) {kDeq : ℝ} (hkD : 0 ≤ kDeq) (kPin kIin : ℝ) :
    Continuous (sppidField f h g kPeq kIeq kDeq kPin kIin) := by
  have hx : Continuous (sppidPrimal (n := n) (p := p) (m := m)) := sppidPrimal.continuous
  have hgrad : Continuous (fun z ↦ gradient f (sppidPrimal z)) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)).comp hx
  have hJh := (continuous_jacobianMatrix_of_contDiff hh).comp hx
  have hJg := (continuous_jacobianMatrix_of_contDiff hg).comp hx
  have hnu_arg := sppidNu.continuous.add ((hh.continuous.comp hx).const_smul kPeq)
  have hxi_arg := continuous_reluVec.comp
    (sppidXi.continuous.add ((hg.continuous.comp hx).const_smul kPin))
  have hvec := (hgrad.add (continuous_transpose_mulVec hJh hnu_arg)).add
    (continuous_transpose_mulVec hJg hxi_arg)
  have hMinv := (continuous_sppidMetricMatrix_inv hh hkD).comp hx
  have hprim : Continuous (fun z : SPPIDState n p m ↦
      sppidPrimalField f h g kPeq kDeq kPin (sppidPrimal z) (sppidNu z) (sppidXi z)) :=
    (continuous_mulVec_euclid hMinv hvec).neg
  have hnu : Continuous (fun z : SPPIDState n p m ↦ sppidEqDualField h kIeq (sppidPrimal z)) :=
    (hh.continuous.comp hx).const_smul kIeq
  have hxi : Continuous (fun z : SPPIDState n p m ↦
      antiWindupIneqField g kPin kIin (sppidPrimal z) (sppidXi z)) :=
    (hxi_arg.sub sppidXi.continuous).const_smul kIin
  change Continuous (fun z : SPPIDState n p m ↦
    sppidPack (sppidPrimalField f h g kPeq kDeq kPin (sppidPrimal z) (sppidNu z) (sppidXi z))
      (sppidEqDualField h kIeq (sppidPrimal z))
      (antiWindupIneqField g kPin kIin (sppidPrimal z) (sppidXi z)))
  exact Continuous.sppidPack hprim hnu hxi

/-- Forward invariance of `nonnegOrthant m` for the `ξ`-component along full closed-loop SPPID
trajectories on `[0, ∞)`. -/
theorem sppid_dual_orthant_forward_invariant
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {kPeq kIeq kDeq kPin kIin : ℝ} (hkI : 0 ≤ kIin)
    {z : ℝ → SPPIDState n p m}
    (hξ0 : sppidXi (z 0) ∈ nonnegOrthant m)
    (hz : ∀ t ≥ 0, HasDerivWithinAt z (sppidField f h g kPeq kIeq kDeq kPin kIin (z t))
      (Set.Ici 0) t) :
    ∀ t ≥ 0, sppidXi (z t) ∈ nonnegOrthant m :=
  forward_invariance_dual_orthant g hkI hξ0 fun t ht ↦ by
    simpa only [Function.comp_def, sppidXi_sppidField] using
      sppidXi.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)

/-- Augmented Lagrangian `L_aug(x, ν, ξ)` associated with the equality–inequality NLP. -/
def augLagrangian (kPeq kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f x + ⟪ν, h x⟫ + (kPeq / 2) * ‖h x‖ ^ 2 +
    kPin⁻¹ * ∑ j : Fin m, (halfSqRelu (ξ j + kPin * g x j) - (1 / 2 : ℝ) * (ξ j) ^ 2)

theorem augLagrangian_def (kPeq kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    augLagrangian f h g kPeq kPin x ν ξ =
      f x + ⟪ν, h x⟫ + (kPeq / 2) * ‖h x‖ ^ 2 +
        kPin⁻¹ * ∑ j : Fin m, (halfSqRelu (ξ j + kPin * g x j) - (1 / 2 : ℝ) * (ξ j) ^ 2) := rfl

/-- Equivalence between `halfSqRelu`-form `augLagrangian` and the squared-ReLU formula from the
source text. -/
theorem augLagrangian_eq_sum_relu (kPeq kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    augLagrangian f h g kPeq kPin x ν ξ =
      f x + ⟪ν, h x⟫ + (kPeq / 2) * ‖h x‖ ^ 2 +
        (2 * kPin)⁻¹ * ∑ j : Fin m, ((reluVec (ξ + kPin • g x) j) ^ 2 - (ξ j) ^ 2) := by
  rw [augLagrangian_def]
  congr 1
  have hsum : ∑ j : Fin m, (halfSqRelu (ξ j + kPin * g x j) - (1 / 2 : ℝ) * (ξ j) ^ 2) =
      (1 / 2 : ℝ) * ∑ j : Fin m, ((reluVec (ξ + kPin • g x) j) ^ 2 - (ξ j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [halfSqRelu_def, reluVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsum, ← mul_assoc, show kPin⁻¹ * (1 / 2 : ℝ) = (2 * kPin)⁻¹ by ring]

/-- Partial gradient of `augLagrangian` with respect to `x`. -/
theorem hasGradientAt_augLagrangian_x {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {kPeq kPin : ℝ} (hkPin : kPin ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (hg : DifferentiableAt ℝ g x) :
    HasGradientAt (fun y ↦ augLagrangian f h g kPeq kPin y ν ξ)
      (gradient f x +
        (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x) +
        (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x))) x := by
  have h1 : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient f x)) x := hf.hasGradientAt.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ ⟪ν, h y⟫) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      ((jacobianMatrix h x)ᵀ.toEuclideanLin ν)) x := by
    refine ((innerSL ℝ ν).hasFDerivAt.comp x hh.hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply]
    exact (jacobianMatrix_transpose_mulVec hh ν v).symm
  have h3_inner : HasFDerivAt (fun y ↦ (kPeq / 2) * ⟪h y, h y⟫)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((jacobianMatrix h x)ᵀ.toEuclideanLin (kPeq • h x))) x := by
    refine ((hh.hasFDerivAt.inner ℝ hh.hasFDerivAt).const_mul (kPeq / 2)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      jacobianMatrix_transpose_mulVec hh, real_inner_smul_left, real_inner_comm (h x)]
    ring
  have h3 : HasFDerivAt (fun y ↦ (kPeq / 2) * ‖h y‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((jacobianMatrix h x)ᵀ.toEuclideanLin (kPeq • h x))) x :=
    h3_inner.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq])
  have h4 : HasFDerivAt
      (fun y ↦ kPin⁻¹ * ∑ j : Fin m, (halfSqRelu (ξ j + kPin * g y j) - (1 / 2 : ℝ) * (ξ j) ^ 2))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x)))) x := by
    have hterm : ∀ j : Fin m, HasFDerivAt
        (fun y ↦ halfSqRelu (ξ j + kPin * g y j) - (1 / 2 : ℝ) * (ξ j) ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          ((kPin * reluVec (ξ + kPin • g x) j) • gradient (fun y ↦ g y j) x)) x := fun j ↦ by
      have hgj : DifferentiableAt ℝ (fun y ↦ g y j) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hg
      have harg : HasFDerivAt (fun y ↦ ξ j + kPin * g y j)
          (kPin • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (gradient (fun y ↦ g y j) x)) x :=
        (hgj.hasGradientAt.hasFDerivAt.const_mul kPin).const_add (ξ j)
      have hcomp := ((hasDerivAt_halfSqRelu (ξ j + kPin * g x j)).comp_hasFDerivAt x harg).sub_const
        ((1 / 2 : ℝ) * (ξ j) ^ 2)
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
        reluVec_apply, PiLp.add_apply, PiLp.smul_apply, real_inner_smul_left]
      ring
    have hsum := (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j).const_mul kPin⁻¹
    refine hsum.congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
      jacobianMatrix_transpose_toEuclideanLin_eq_sum, sum_inner, real_inner_smul_left,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hkPin, one_mul]
  have htot := ((h1.add h2).add h3).add h4
  refine hasGradientAt_iff_hasFDerivAt.mpr
    ((htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
      (augLagrangian_def f h g kPeq kPin y ν ξ).symm)).congr_fderiv ?_)
  simp only [map_add, add_assoc]

theorem gradient_augLagrangian_x {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {kPeq kPin : ℝ} (hkPin : kPin ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ augLagrangian f h g kPeq kPin y ν ξ) x =
      gradient f x +
        (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x) +
        (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x)) :=
  (hasGradientAt_augLagrangian_x hkPin ν ξ hf hh hg).gradient

/-- Partial gradient of `augLagrangian` with respect to `ν`. -/
theorem hasGradientAt_augLagrangian_nu (kPeq kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun ν' ↦ augLagrangian f h g kPeq kPin x ν' ξ) (h x) ν := by
  let c₁ := f x
  let c₂ := (kPeq / 2) * ‖h x‖ ^ 2 +
    kPin⁻¹ * ∑ j : Fin m, (halfSqRelu (ξ j + kPin * g x j) - (1 / 2 : ℝ) * (ξ j) ^ 2)
  have h0 : HasFDerivAt (fun ν' : EuclideanSpace ℝ (Fin p) ↦ c₁ + ⟪h x, ν'⟫ + c₂)
      ((innerSL ℝ (h x)).comp (ContinuousLinearMap.id ℝ _)) ν :=
    (((innerSL ℝ (h x)).hasFDerivAt.const_add c₁).add_const c₂).congr_fderiv (by ext v; simp)
  have hlin : HasFDerivAt (fun ν' : EuclideanSpace ℝ (Fin p) ↦ c₁ + ⟪ν', h x⟫ + c₂)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (h x)) ν := by
    refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun ν' ↦ by
      rw [real_inner_comm])).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  exact hasGradientAt_iff_hasFDerivAt.mpr
    (hlin.congr_of_eventuallyEq (Eventually.of_forall fun ν' ↦ by
      dsimp only [c₁, c₂]; rw [augLagrangian_def]; ring))

theorem gradient_augLagrangian_nu (kPeq kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    gradient (fun ν' ↦ augLagrangian f h g kPeq kPin x ν' ξ) ν = h x :=
  (hasGradientAt_augLagrangian_nu f h g kPeq kPin x ν ξ).gradient

/-- Partial gradient of `augLagrangian` with respect to `ξ`. -/
theorem hasGradientAt_augLagrangian_xi (kPeq kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun ξ' ↦ augLagrangian f h g kPeq kPin x ν ξ')
      (kPin⁻¹ • (reluVec (ξ + kPin • g x) - ξ)) ξ := by
  have hterm : ∀ j : Fin m, HasFDerivAt
      (fun ξ' : EuclideanSpace ℝ (Fin m) ↦
        halfSqRelu (ξ' j + kPin * g x j) - (1 / 2 : ℝ) * (ξ' j) ^ 2)
      ((reluVec (ξ + kPin • g x) j - ξ j) • (EuclideanSpace.proj (𝕜 := ℝ) j)) ξ := fun j ↦ by
    have hproj : HasFDerivAt (fun ξ' : EuclideanSpace ℝ (Fin m) ↦ ξ' j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) ξ := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have h1 := (hasDerivAt_halfSqRelu (ξ j + kPin * g x j)).comp_hasFDerivAt ξ
      (hproj.add_const (kPin * g x j))
    have h2 := (hproj.pow 2).const_mul (1 / 2 : ℝ)
    refine (h1.sub h2).congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one,
      reluVec_apply, PiLp.add_apply, PiLp.smul_apply]
    ring
  have hsum := ((HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    hterm j).const_mul kPin⁻¹).const_add (f x + ⟪ν, h x⟫ + (kPeq / 2) * ‖h x‖ ^ 2)
  refine hasGradientAt_iff_hasFDerivAt.mpr (hsum.congr_fderiv ?_)
  ext v
  simp only [smul_apply, sum_apply, PiLp.proj_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem gradient_augLagrangian_xi (kPeq kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    gradient (fun ξ' ↦ augLagrangian f h g kPeq kPin x ν ξ') ξ =
      kPin⁻¹ • (reluVec (ξ + kPin • g x) - ξ) :=
  (hasGradientAt_augLagrangian_xi f h g kPeq kPin x ν ξ).gradient

/-- **Equilibria of SPPID coincide with KKT points** (Theorem 3.1(i),
unpacked `(x⋆, ν⋆, ξ⋆)` form). -/
theorem sppidPack_eq_zero_iff_isKKT
    {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (xStar : EuclideanSpace ℝ (Fin n)) (νStar : EuclideanSpace ℝ (Fin p))
    (ξStar : EuclideanSpace ℝ (Fin m)) :
    sppidField f h g kPeq kIeq kDeq kPin kIin (sppidPack xStar νStar ξStar) = 0 ↔
      IsKKT f h g xStar νStar ξStar := by
  rw [sppidField_sppidPack, sppidPack_eq_zero_iff, isKKT_iff]
  have hMinj : ∀ v : EuclideanSpace ℝ (Fin n),
      -(sppidMetricMatrix h kDeq xStar)⁻¹.toEuclideanLin v = 0 ↔ v = 0 := fun v ↦ by
    refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
    have hinv : (sppidMetricMatrix h kDeq xStar)⁻¹.toEuclideanLin v = 0 := neg_eq_zero.mp hv
    have hmul := congrArg (sppidMetricMatrix h kDeq xStar).toEuclideanLin hinv
    rw [← Matrix.mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (sppidMetricMatrix_isUnit h hkDeq xStar))] at hmul
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, map_zero] using hmul
  have hnu : sppidEqDualField h kIeq xStar = 0 ↔ h xStar = 0 := by
    rw [sppidEqDualField_def, smul_eq_zero, or_iff_right hkIeq.ne']
  have hxi : antiWindupIneqField g kPin kIin xStar ξStar = 0 ↔
      (∀ j, g xStar j ≤ 0) ∧ (∀ j, 0 ≤ ξStar j) ∧ (∀ j, ξStar j * g xStar j = 0) := by
    rw [antiWindupIneqField_def, smul_eq_zero, or_iff_right hkIin.ne', sub_eq_zero,
      reluVec_eq_self_iff_kkt hkPin]
  constructor
  · rintro ⟨hx, hν, hξ⟩
    have hh0 : h xStar = 0 := hnu.mp hν
    obtain ⟨hg, hξnn, hcomp⟩ := hxi.mp hξ
    have hrel : reluVec (ξStar + kPin • g xStar) = ξStar :=
      (reluVec_eq_self_iff_kkt hkPin _ _).mpr ⟨hg, hξnn, hcomp⟩
    rw [sppidPrimalField_def, hh0, smul_zero, add_zero, hrel, hMinj] at hx
    exact ⟨hx, hh0, hg, hξnn, hcomp⟩
  · rintro ⟨hstat, hh0, hg, hξnn, hcomp⟩
    have hrel : reluVec (ξStar + kPin • g xStar) = ξStar :=
      (reluVec_eq_self_iff_kkt hkPin _ _).mpr ⟨hg, hξnn, hcomp⟩
    refine ⟨?_, hnu.mpr hh0, hxi.mpr ⟨hg, hξnn, hcomp⟩⟩
    rw [sppidPrimalField_def, hh0, smul_zero, add_zero, hrel, hMinj]; exact hstat

/-- **Equilibria of SPPID coincide with KKT points** (Theorem 3.1(i),
general `SPPIDState` form). -/
theorem sppid_eq_zero_iff_isKKT
    {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (zStar : SPPIDState n p m) :
    sppidField f h g kPeq kIeq kDeq kPin kIin zStar = 0 ↔
      IsKKT f h g (sppidPrimal zStar) (sppidNu zStar) (sppidXi zStar) := by
  conv_lhs => rw [← sppidPack_eta zStar]
  exact sppidPack_eq_zero_iff_isKKT f h g hkIeq hkDeq hkPin hkIin
    (sppidPrimal zStar) (sppidNu zStar) (sppidXi zStar)

/-- **Equilibria of SPPID coincide with KKT points** (Theorem 3.1(i),
existential multiplier recovery form matching the paper). -/
theorem sppid_eq_zero_iff_exists_isKKT
    {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (xStar : EuclideanSpace ℝ (Fin n)) (νStar : EuclideanSpace ℝ (Fin p))
    (ξStar : EuclideanSpace ℝ (Fin m)) :
    sppidField f h g kPeq kIeq kDeq kPin kIin (sppidPack xStar νStar ξStar) = 0 ↔
      ∃ (lamStar : EuclideanSpace ℝ (Fin p)) (muStar : EuclideanSpace ℝ (Fin m)),
        muStar ∈ nonnegOrthant m ∧ IsKKT f h g xStar lamStar muStar ∧
          lamStar = νStar ∧ muStar = ξStar := by
  rw [sppidPack_eq_zero_iff_isKKT f h g hkIeq hkDeq hkPin hkIin]
  refine ⟨fun hkkt ↦ ⟨νStar, ξStar, hkkt.2.2.2.1, hkkt, rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, _, hkkt, rfl, rfl⟩; exact hkkt

theorem sppidPrimalField_eq_neg_metric_inv_gradient
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {kPeq kDeq kPin : ℝ} (hkPin : kPin ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (hg : DifferentiableAt ℝ g x) :
    sppidPrimalField f h g kPeq kDeq kPin x ν ξ =
      -(sppidMetricMatrix h kDeq x)⁻¹.toEuclideanLin
        (gradient (fun y ↦ augLagrangian f h g kPeq kPin y ν ξ) x) := by
  rw [sppidPrimalField_def, gradient_augLagrangian_x hkPin ν ξ hf hh hg]

theorem sppidEqDualField_eq_smul_gradient
    (kPeq kIeq kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    sppidEqDualField h kIeq x =
      kIeq • gradient (fun ν' ↦ augLagrangian f h g kPeq kPin x ν' ξ) ν := by
  rw [sppidEqDualField_def, gradient_augLagrangian_nu f h g kPeq kPin x ν ξ]

theorem antiWindupIneqField_eq_smul_gradient
    {kPeq kPin : ℝ} (hkPin : kPin ≠ 0) (kIin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    antiWindupIneqField g kPin kIin x ξ =
      (kIin * kPin) • gradient (fun ξ' ↦ augLagrangian f h g kPeq kPin x ν ξ') ξ := by
  rw [antiWindupIneqField_def, gradient_augLagrangian_xi f h g kPeq kPin x ν ξ, smul_smul,
    mul_assoc, mul_inv_cancel₀ hkPin, mul_one]

/-- **Preconditioned primal–dual gradient flow structure of SPPID**
(Theorem 3.1(ii)): all three components of `sppidField` agree with the
preconditioned partial gradients of `augLagrangian`. -/
theorem sppid_eq_pd_gradient_flow
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {kPeq kIeq kDeq kPin kIin : ℝ} (hkPin : kPin ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (hg : DifferentiableAt ℝ g x) :
    sppidPrimalField f h g kPeq kDeq kPin x ν ξ =
        -(sppidMetricMatrix h kDeq x)⁻¹.toEuclideanLin
          (gradient (fun y ↦ augLagrangian f h g kPeq kPin y ν ξ) x) ∧
      sppidEqDualField h kIeq x =
        kIeq • gradient (fun ν' ↦ augLagrangian f h g kPeq kPin x ν' ξ) ν ∧
      antiWindupIneqField g kPin kIin x ξ =
        (kIin * kPin) • gradient (fun ξ' ↦ augLagrangian f h g kPeq kPin x ν ξ') ξ :=
  ⟨sppidPrimalField_eq_neg_metric_inv_gradient hkPin ν ξ hf hh hg,
    sppidEqDualField_eq_smul_gradient f h g kPeq kIeq kPin x ν ξ,
    antiWindupIneqField_eq_smul_gradient f h g hkPin kIin x ν ξ⟩

/-- Trajectory-level equivalence between the SPPID closed-loop ODE and the preconditioned
primal–dual gradient flow of `augLagrangian`. -/
theorem hasDerivWithinAt_sppid_iff_augLagrangian_flow
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {kPeq kIeq kDeq kPin kIin : ℝ} (hkPin : kPin ≠ 0)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {ν : ℝ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin m)} {s : Set ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x t)) (hh : DifferentiableAt ℝ h (x t))
    (hg : DifferentiableAt ℝ g (x t)) :
    HasDerivWithinAt (fun r ↦ sppidPack (x r) (ν r) (ξ r))
        (sppidField f h g kPeq kIeq kDeq kPin kIin (sppidPack (x t) (ν t) (ξ t))) s t ↔
      HasDerivWithinAt x (-(sppidMetricMatrix h kDeq (x t))⁻¹.toEuclideanLin
          (gradient (fun y ↦ augLagrangian f h g kPeq kPin y (ν t) (ξ t)) (x t))) s t ∧
        HasDerivWithinAt ν (kIeq •
          gradient (fun ν' ↦ augLagrangian f h g kPeq kPin (x t) ν' (ξ t)) (ν t)) s t ∧
        HasDerivWithinAt ξ ((kIin * kPin) •
          gradient (fun ξ' ↦ augLagrangian f h g kPeq kPin (x t) (ν t) ξ') (ξ t)) s t := by
  obtain ⟨hprim, hnu, hxi⟩ := sppid_eq_pd_gradient_flow (kPeq := kPeq) (kIeq := kIeq)
    (kDeq := kDeq) (kIin := kIin) hkPin (ν t) (ξ t) hf hh hg
  rw [sppidField_sppidPack, hasDerivWithinAt_sppidPack_iff, hprim, hnu, hxi]

end DynamicsAndAugmentedLagrangian

end SPPIDFramework

end
end Papers.arxiv_2609_31086
