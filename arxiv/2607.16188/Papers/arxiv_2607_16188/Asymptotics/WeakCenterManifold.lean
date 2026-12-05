module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16188.Asymptotics.WeakRegime
public import Papers.arxiv_2607_16188.Formulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Gronwall

/-!
# Weak-Regime Center-Manifold Projection and 1D Bolza Tracking

Formalization of Section 3.3 (`\label{sec:weak_regime}`, Parts 4–5: Eqs. 207–217, 229–243) of
Pearson W. Miller, *"Optimal control of symmetry-breaking dynamics near criticality"*
(`arXiv:2607.16188`), under standard Lean axioms.

## Main declarations

- **Modal slaving and undetermined-mode cancellation (Eqs. 209–217)**:
  `weak_order_half_critical_modes`, `etaSC`, `etaCS`, `rhoS`, `weak_order_one_real_decomp`,
  `weak_order_one_modal_slaving`, `weak_undetermined_modes_cancel`.
- **Fredholm projection to reduced center-manifold ODEs (Eqs. 231–238)**:
  `weak_fredholm_projection_pointwise`, `weak_asymptotic_hierarchy_center_manifold`.
- **1D center-manifold tracking Bolza equivalence and Eq. (241) erratum**:
  `weakCenterManifoldBolza`, `IsWeakCenterManifoldTrajectory`,
  `weakCenterManifoldBolza_pmp_necessity`, `weak_eq241_missing_terminal_penalty_erratum`.

## Source correspondence

- `sec3_asymptotics.tex` Section 3.3 (`\label{sec:weak_regime}`): Eqs. (207)–(217) and
  (229)–(243).

## Formalization notes

- In `sec3_asymptotics.tex` Eq. (241), the reduced center-manifold tracking objective omits the
  rescaled terminal tracking penalty `(χ̃ / 2) * (A(T_τ) - A*) ^ 2`, whereas line 234 requires the
  transversality boundary condition `Q(T_τ) = χ̃ (A(T_τ) - A*)`. For literal Eq. (241)
  (`χ̃ = 0`), free-endpoint PMP transversality forces `Q(T_τ) = 0`;
  `weak_eq241_missing_terminal_penalty_erratum` exhibits explicit parameters
  (`μ = 1, ν = -1, β_c = 1, ζ̃ = 0, χ̃ = 1, T_τ = 1, A* ≡ 1, A₀ = 0`) where `(A ≡ 0, u ≡ 0)` is
  the unique global minimizer of Eq. (241) with `Q(1) = 0 ≠ -1 = χ̃ (A(1) - A*(1))` (and is not a
  minimizer once the terminal penalty is restored).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2607_16188

/-! ### 4. Eigenbasis Decomposition, Slaving, and Center-Manifold Projection (Eqs. 207–238) -/

section CenterManifoldProjection

variable {n m : ℕ}

private lemma inner_real_eq_complex_dot {a b : EuclideanSpace ℝ (Fin n)} :
    ((inner ℝ a b : ℝ) : ℂ) = (fun i ↦ (a i : ℂ)) ⬝ᵥ (fun i ↦ (b i : ℂ)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
    Complex.ofReal_sum, Complex.ofReal_mul]

private lemma real_inner_self_eq_one_of_norm {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    inner ℝ v v = 1 := by
  rw [real_inner_self_eq_norm_sq, hv, one_pow]

/-- At order `O(ε^{1/2})`, critical nullspace equations force `c₁ = A v_c` and `q₁ = Q w_c` with
`A = ⟨w_c, c₁⟩` and `Q = ⟨v_c, q₁⟩`. -/
theorem weak_order_half_critical_modes [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c) {c₁ q₁ : EuclideanSpace ℝ (Fin n)}
    (hc1 : jacobianAtOrigin r *ᵥ WithLp.ofLp c₁ = 0)
    (hq1 : WithLp.ofLp q₁ ᵥ* jacobianAtOrigin r = 0) :
    c₁ = inner ℝ w_c c₁ • v_c ∧ q₁ = inner ℝ v_c q₁ • w_c := by
  obtain ⟨A, hA⟩ := Submodule.mem_span_singleton.mp ((hcrit.mem_ker_iff c₁).mp hc1)
  obtain ⟨Q, hQ⟩ := Submodule.mem_span_singleton.mp ((hcrit.mem_ker_transpose_iff q₁).mp hq1)
  have hwv : inner ℝ w_c v_c = 1 := hcrit.2.2.2.2.2.2.1
  have hA_val : inner ℝ w_c c₁ = A := by
    rw [← hA, inner_smul_right, hwv, mul_one]
  have hQ_val : inner ℝ v_c q₁ = Q := by
    rw [← hQ, inner_smul_right, real_inner_comm, hwv, mul_one]
  exact ⟨by rw [hA_val, hA], by rw [hQ_val, hQ]⟩

/-- Quadratic critical-to-stable mode coupling `η_{sc} = w_s · r_{jk} v_c^j v_c^k` (Eq. 214). -/
noncomputable def etaSC
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_s : Fin n → ℂ) (v_c : EuclideanSpace ℝ (Fin n)) : ℂ :=
  w_s ⬝ᵥ fun i ↦ (secondStateDerivAtOrigin r v_c v_c i : ℂ)

lemma etaSC_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_s : Fin n → ℂ) (v_c : EuclideanSpace ℝ (Fin n)) :
    etaSC r w_s v_c = w_s ⬝ᵥ fun i ↦ (secondStateDerivAtOrigin r v_c v_c i : ℂ) := by rfl

@[simp, grind =]
lemma etaSC_apply
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_s : Fin n → ℂ) (v_c : EuclideanSpace ℝ (Fin n)) :
    etaSC r w_s v_c = w_s ⬝ᵥ fun i ↦ (secondStateDerivAtOrigin r v_c v_c i : ℂ) := by rfl

/-- Stable-to-critical quadratic costate coupling `η_{cs} = w_c · r_{ij} v_c^j v_s^i` (Eq. 215).
-/
noncomputable def etaCS
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_c : Fin n → ℂ) (v_c : EuclideanSpace ℝ (Fin n)) (v_s : Fin n → ℂ) : ℂ :=
  w_c ⬝ᵥ complexApplyCLM (secondStateDerivAtOrigin r v_c) v_s

lemma etaCS_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_c : Fin n → ℂ) (v_c : EuclideanSpace ℝ (Fin n)) (v_s : Fin n → ℂ) :
    etaCS r w_c v_c v_s = w_c ⬝ᵥ complexApplyCLM (secondStateDerivAtOrigin r v_c) v_s := by rfl

@[simp, grind =]
lemma etaCS_apply
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_c : Fin n → ℂ) (v_c : EuclideanSpace ℝ (Fin n)) (v_s : Fin n → ℂ) :
    etaCS r w_c v_c v_s = w_c ⬝ᵥ complexApplyCLM (secondStateDerivAtOrigin r v_c) v_s := by rfl

/-- Parameter-shift projection `ρ_s = w_s · r_ε` onto stable left eigenmode `w_s` (Eq. 214). -/
noncomputable def rhoS
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_s : Fin n → ℂ) : ℂ :=
  w_s ⬝ᵥ fun i ↦ (paramDerivAtOrigin r i : ℂ)

lemma rhoS_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_s : Fin n → ℂ) :
    rhoS r w_s = w_s ⬝ᵥ fun i ↦ (paramDerivAtOrigin r i : ℂ) := by rfl

@[simp, grind =]
lemma rhoS_apply
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_s : Fin n → ℂ) :
    rhoS r w_s = w_s ⬝ᵥ fun i ↦ (paramDerivAtOrigin r i : ℂ) := by rfl

private lemma secondStateDerivAtOrigin_smul_left
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    secondStateDerivAtOrigin r (α • x) y = α • secondStateDerivAtOrigin r x y := by
  simp only [secondStateDerivAtOrigin_def, map_smul, smul_apply]

private lemma secondStateDerivAtOrigin_smul_right
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    secondStateDerivAtOrigin r x (α • y) = α • secondStateDerivAtOrigin r x y := by
  simp only [secondStateDerivAtOrigin_def, map_smul]

private lemma inner_complex_adjoint_complexApplyCLM
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (w_c : EuclideanSpace ℝ (Fin n)) (v_s : Fin n → ℂ) :
    (fun i ↦ (L.adjoint w_c i : ℂ)) ⬝ᵥ v_s =
      (fun i ↦ (w_c i : ℂ)) ⬝ᵥ complexApplyCLM L v_s := by
  let re_v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (v_s j).re
  let im_v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (v_s j).im
  have hv_split : v_s = (fun i ↦ (re_v i : ℂ)) + Complex.I • (fun i ↦ (im_v i : ℂ)) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, re_v, im_v]
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (v_s i)).symm
  have hcomp : complexApplyCLM L v_s =
      (fun i ↦ (L re_v i : ℂ)) + Complex.I • (fun i ↦ (L im_v i : ℂ)) := by
    ext i; rfl
  conv_lhs => rw [hv_split]
  rw [hcomp, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  rw [← inner_real_eq_complex_dot, ← inner_real_eq_complex_dot, ← inner_real_eq_complex_dot,
    ← inner_real_eq_complex_dot, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- Real decomposition of `c₂` and `q₂` at order `O(ε)`: `c₂` decomposes into the undetermined
critical amplitude `⟨w_c, c₂⟩ v_c` plus the unique reduced-inverse quadratic and parametric
slaved corrections, while `q₂ - ⟨v_c, q₂⟩ w_c` solves the reduced transpose equation. -/
theorem weak_order_one_real_decomp [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    (hquad : inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0)
    (hpe : inner ℝ w_c (paramDerivAtOrigin r) = 0)
    {c₁ c₂ q₁ q₂ : EuclideanSpace ℝ (Fin n)}
    (hc1 : c₁ = inner ℝ w_c c₁ • v_c)
    (hc2 : WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) +
      (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r = 0)
    (hq2 : WithLp.toLp 2 (WithLp.ofLp q₂ ᵥ* jacobianAtOrigin r) +
      (secondStateDerivAtOrigin r c₁).adjoint q₁ = 0) :
    let A := inner ℝ w_c c₁
    let a := inner ℝ w_c c₂
    let b := inner ℝ v_c q₂
    c₂ = a • v_c +
        A ^ 2 • reducedJacobianSolve (jacobianAtOrigin r) w_c
          (-(1 / 2 : ℝ) • secondStateDerivAtOrigin r v_c v_c) +
        reducedJacobianSolve (jacobianAtOrigin r) w_c (-paramDerivAtOrigin r) ∧
      (inner ℝ v_c (q₂ - b • w_c) = 0 ∧
        WithLp.toLp 2 (WithLp.ofLp (q₂ - b • w_c) ᵥ* jacobianAtOrigin r) =
          -(secondStateDerivAtOrigin r c₁).adjoint q₁) := by
  intro A a b
  let y_quad := reducedJacobianSolve (jacobianAtOrigin r) w_c
    (-(1 / 2 : ℝ) • secondStateDerivAtOrigin r v_c v_c)
  let y_eps := reducedJacobianSolve (jacobianAtOrigin r) w_c (-paramDerivAtOrigin r)
  have hspec_q := reducedJacobianSolve_spec hcrit
    (x := -(1 / 2 : ℝ) • secondStateDerivAtOrigin r v_c v_c)
    (by rw [inner_smul_right, hquad, mul_zero])
  have hspec_e := reducedJacobianSolve_spec hcrit (x := -paramDerivAtOrigin r)
    (by rw [inner_neg_right, hpe, neg_zero])
  have hc2_eq : c₂ = a • v_c + A ^ 2 • y_quad + y_eps := by
    let diff := c₂ - (a • v_c + A ^ 2 • y_quad + y_eps)
    have hc1_sq : (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ =
        A ^ 2 • ((1 / 2 : ℝ) • secondStateDerivAtOrigin r v_c v_c) := by
      conv_lhs => rw [hc1]
      rw [secondStateDerivAtOrigin_smul_left, secondStateDerivAtOrigin_smul_right, smul_smul,
        smul_smul, smul_smul]
      rw [show (1 / 2 : ℝ) * inner ℝ w_c c₁ * inner ℝ w_c c₁ = A ^ 2 * (1 / 2 : ℝ) by
        dsimp only [A]; ring]
    have hker : jacobianAtOrigin r *ᵥ WithLp.ofLp diff = 0 := by
      have hA_diff : WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp diff) = 0 := by
        have hAc2 : WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) =
            -(1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ - paramDerivAtOrigin r := by
          ext i
          have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hc2
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            PiLp.zero_apply, smul_eq_mul] at hi ⊢
          linarith
        ext i
        have hdiff_vec : jacobianAtOrigin r *ᵥ WithLp.ofLp diff =
            jacobianAtOrigin r *ᵥ WithLp.ofLp c₂ -
              (a • (jacobianAtOrigin r *ᵥ WithLp.ofLp v_c) +
                A ^ 2 • (jacobianAtOrigin r *ᵥ WithLp.ofLp y_quad) +
                jacobianAtOrigin r *ᵥ WithLp.ofLp y_eps) := by
          simp only [diff, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_sub,
            Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [WithLp.ofLp_toLp, hdiff_vec]
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hAc2
        have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hspec_q.2
        have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hspec_e.2
        have h4 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hc1_sq
        have hv0 := congrFun hcrit.2.2.2.2.2.2.2.1 i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, PiLp.sub_apply,
          PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul] at h1 h2 h3 h4 hv0 ⊢
        linear_combination h1 - A ^ 2 * h2 - h3 - h4 - a * hv0
      ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hA_diff
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp ((hcrit.mem_ker_iff diff).mp hker)
    have hα0 : α = 0 := by
      have hi := congrArg (inner ℝ w_c) hα
      rw [inner_smul_right, hcrit.2.2.2.2.2.2.1, mul_one] at hi
      have hw_diff : inner ℝ w_c diff = 0 := by
        dsimp only [diff, y_quad, y_eps]
        rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          hcrit.2.2.2.2.2.2.1, mul_one, hspec_q.1, mul_zero, add_zero, hspec_e.1, add_zero]
        exact sub_self _
      linarith
    have hdiff0 : diff = 0 := by rw [← hα, hα0, zero_smul]
    exact sub_eq_zero.mp hdiff0
  refine ⟨hc2_eq, ?_, ?_⟩
  · have hvw : inner ℝ v_c w_c = 1 := by
      rw [real_inner_comm]; exact hcrit.2.2.2.2.2.2.1
    rw [inner_sub_right, inner_smul_right, hvw, mul_one, sub_self]
  · ext i
    have hq2i := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hq2
    have hw0 := congrFun hcrit.2.2.2.2.2.2.2.2.1 i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.sub_vecMul, Matrix.smul_vecMul,
      PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at hq2i hw0 ⊢
    linear_combination hq2i - b * hw0

/-- **Complex eigenbasis modal slaving at order `O(ε)` (Eqs. 209–215)**: for every stable
eigenmode `k ≠ 0`, `c₂` and `q₂` have exact slaved coordinates
`a_k = -(1 / λ_k) * ((1 / 2) * η_{sc} * A² + ρ_s)` and `b_k = -(1 / λ_k) * (η_{cs} * A * Q)`,
while the critical coefficients `a = ⟨w_c, c₂⟩` and `b = ⟨v_c, q₂⟩` remain free. -/
theorem weak_order_one_modal_slaving [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {v_c w_c : EuclideanSpace ℝ (Fin n)}
    {lam : Fin n → ℂ} {v w : Fin n → Fin n → ℂ}
    (hw0 : w 0 = fun i ↦ (w_c i : ℂ)) (hv0 : v 0 = fun i ↦ (v_c i : ℂ))
    (hbio : IsBiorthogonalEigenpairs (jacobianAtOrigin r) lam v w)
    (hneg : ∀ k : Fin n, k ≠ 0 → (lam k).re < 0)
    {c₁ c₂ q₁ q₂ : EuclideanSpace ℝ (Fin n)}
    (hc1 : c₁ = inner ℝ w_c c₁ • v_c) (hq1 : q₁ = inner ℝ v_c q₁ • w_c)
    (hc2 : WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) +
      (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r = 0)
    (hq2 : WithLp.toLp 2 (WithLp.ofLp q₂ ᵥ* jacobianAtOrigin r) +
      (secondStateDerivAtOrigin r c₁).adjoint q₁ = 0) :
    let A := inner ℝ w_c c₁
    let Q := inner ℝ v_c q₁
    let a := inner ℝ w_c c₂
    let b := inner ℝ v_c q₂
    (∀ k : Fin n, k ≠ 0 →
      (w k ⬝ᵥ fun i ↦ (c₂ i : ℂ)) =
        -(1 / lam k) * ((1 / 2 : ℂ) * etaSC r (w k) v_c * (A : ℂ) ^ 2 + rhoS r (w k)) ∧
      ((fun i ↦ (q₂ i : ℂ)) ⬝ᵥ v k) =
        -(1 / lam k) * (etaCS r (w 0) v_c (v k) * (A : ℂ) * (Q : ℂ))) ∧
    (fun i ↦ (c₂ i : ℂ)) =
      (a : ℂ) • v 0 + ∑ s ∈ Finset.univ.erase (0 : Fin n), (w s ⬝ᵥ fun i ↦ (c₂ i : ℂ)) • v s ∧
    (fun i ↦ (q₂ i : ℂ)) =
      (b : ℂ) • w 0 +
        ∑ s ∈ Finset.univ.erase (0 : Fin n), ((fun i ↦ (q₂ i : ℂ)) ⬝ᵥ v s) • w s := by
  intro A Q a b
  let c₂C : Fin n → ℂ := fun i ↦ (c₂ i : ℂ)
  let q₂C : Fin n → ℂ := fun i ↦ (q₂ i : ℂ)
  refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · have hne : lam k ≠ 0 := fun h0 ↦ by have := hneg k hk; rw [h0] at this; simp at this
    have hc_eig : lam k * (w k ⬝ᵥ c₂C) =
        -((1 / 2 : ℂ) * etaSC r (w k) v_c * (A : ℂ) ^ 2 + rhoS r (w k)) := by
      have hAc2 : (jacobianAtOrigin r).map (algebraMap ℝ ℂ) *ᵥ c₂C =
          fun i ↦ (((-(1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ -
            paramDerivAtOrigin r) i : ℝ) : ℂ) := by
        ext i
        have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hc2
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, c₂C,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
        have hreal : ∑ x : Fin n, jacobianAtOrigin r i x * c₂ x =
            -(1 / 2) * (secondStateDerivAtOrigin r c₁ c₁) i - paramDerivAtOrigin r i := by
          linarith
        have hC := congrArg (fun t : ℝ ↦ (t : ℂ)) hreal
        simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hC
      have hmul : lam k * (w k ⬝ᵥ c₂C) = w k ⬝ᵥ ((jacobianAtOrigin r).map (algebraMap ℝ ℂ) *ᵥ
          c₂C) := by
        calc lam k * (w k ⬝ᵥ c₂C) = (lam k • w k) ⬝ᵥ c₂C := by rw [smul_dotProduct, smul_eq_mul]
          _ = (w k ᵥ* (jacobianAtOrigin r).map (algebraMap ℝ ℂ)) ⬝ᵥ c₂C := by rw [hbio.2.2.2 k]
          _ = w k ⬝ᵥ ((jacobianAtOrigin r).map (algebraMap ℝ ℂ) *ᵥ c₂C) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
      rw [hmul, hAc2]
      have hc1_sq : secondStateDerivAtOrigin r c₁ c₁ =
          A ^ 2 • secondStateDerivAtOrigin r v_c v_c := by
        conv_lhs => rw [hc1]
        rw [secondStateDerivAtOrigin_smul_left, secondStateDerivAtOrigin_smul_right, smul_smul, sq]
      rw [etaSC_apply, rhoS_apply]
      simp only [dotProduct]
      have hsum : ∀ x : Fin n, w k x *
          ((((-(1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ -
            paramDerivAtOrigin r) x : ℝ) : ℂ)) =
          -(1 / 2 : ℂ) * (A : ℂ) ^ 2 * (w k x * (secondStateDerivAtOrigin r v_c v_c x : ℂ)) -
            w k x * (paramDerivAtOrigin r x : ℂ) := fun x ↦ by
        simp only [hc1_sq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat, Complex.ofReal_pow]
        ring
      simp_rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hq_eig : lam k * (q₂C ⬝ᵥ v k) =
        -(etaCS r (w 0) v_c (v k) * (A : ℂ) * (Q : ℂ)) := by
      have hqA : q₂C ᵥ* (jacobianAtOrigin r).map (algebraMap ℝ ℂ) =
          -((A : ℂ) * (Q : ℂ)) • fun i ↦ (((secondStateDerivAtOrigin r v_c).adjoint w_c i : ℝ) : ℂ)
          := by
        ext j
        have hj := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hq2
        have hadj : (secondStateDerivAtOrigin r c₁).adjoint q₁ =
            (A * Q) • (secondStateDerivAtOrigin r v_c).adjoint w_c := by
          apply ext_inner_left ℝ
          intro z
          rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right,
            ContinuousLinearMap.adjoint_inner_right]
          conv_lhs => rw [hc1, hq1]
          rw [secondStateDerivAtOrigin_smul_left, inner_smul_left,
            inner_smul_right, RCLike.conj_to_real]
          dsimp only [A, Q]
          ring
        rw [hadj] at hj
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, q₂C,
          Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
          PiLp.zero_apply] at hj ⊢
        have hreal : ∑ x : Fin n, q₂ x * jacobianAtOrigin r x j =
            -(A * Q * ((secondStateDerivAtOrigin r v_c).adjoint w_c j)) := by
          linarith
        have hC := congrArg (fun t : ℝ ↦ (t : ℂ)) hreal
        simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul] using hC
      have hmul : lam k * (q₂C ⬝ᵥ v k) =
          (q₂C ᵥ* (jacobianAtOrigin r).map (algebraMap ℝ ℂ)) ⬝ᵥ v k := by
        calc lam k * (q₂C ⬝ᵥ v k) = q₂C ⬝ᵥ (lam k • v k) := by rw [dotProduct_smul, smul_eq_mul]
          _ = q₂C ⬝ᵥ ((jacobianAtOrigin r).map (algebraMap ℝ ℂ) *ᵥ v k) := by rw [hbio.2.2.1 k]
          _ = (q₂C ᵥ* (jacobianAtOrigin r).map (algebraMap ℝ ℂ)) ⬝ᵥ v k :=
              Matrix.dotProduct_mulVec _ _ _
      rw [hmul, hqA, smul_dotProduct, smul_eq_mul, etaCS_apply, hw0,
        inner_complex_adjoint_complexApplyCLM]
      ring
    refine ⟨?_, ?_⟩
    · calc (w k ⬝ᵥ fun i ↦ (c₂ i : ℂ))
          = (lam k * (w k ⬝ᵥ c₂C)) / lam k := by
              change w k ⬝ᵥ c₂C = _; rw [mul_div_cancel_left₀ _ hne]
        _ = (-((1 / 2 : ℂ) * etaSC r (w k) v_c * (A : ℂ) ^ 2 + rhoS r (w k))) / lam k := by
              rw [hc_eig]
        _ = -(1 / lam k) * ((1 / 2 : ℂ) * etaSC r (w k) v_c * (A : ℂ) ^ 2 + rhoS r (w k)) := by
              ring
    · calc ((fun i ↦ (q₂ i : ℂ)) ⬝ᵥ v k)
          = (lam k * (q₂C ⬝ᵥ v k)) / lam k := by
              change q₂C ⬝ᵥ v k = _; rw [mul_div_cancel_left₀ _ hne]
        _ = (-(etaCS r (w 0) v_c (v k) * (A : ℂ) * (Q : ℂ))) / lam k := by
              rw [hq_eig]
        _ = -(1 / lam k) * (etaCS r (w 0) v_c (v k) * (A : ℂ) * (Q : ℂ)) := by ring
  · change c₂C = _
    rw [(spectral_expansion_of_biorthogonal hbio.2.1 c₂C).1,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), hw0,
      ← inner_real_eq_complex_dot]
  · change q₂C = _
    rw [(spectral_expansion_of_biorthogonal hbio.2.1 q₂C).2,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), hv0,
      ← inner_real_eq_complex_dot, real_inner_comm v_c q₂]

/-- **Undetermined `O(ε)` critical amplitudes cancel (Sec. 3.3, line 217)**: the arbitrary
critical contributions `a v_c` and `b w_c` in `c₂` and `q₂` (as well as `c₃` and `q₃`) drop out
identically under the Fredholm projections onto `w_c` and `v_c` whenever
`⟨w_c, r_{jk} v_c v_c⟩ = 0`. -/
theorem weak_undetermined_modes_cancel
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hc0 : jacobianAtOrigin r *ᵥ WithLp.ofLp v_c = 0)
    (hq0 : WithLp.ofLp w_c ᵥ* jacobianAtOrigin r = 0)
    (hquad : inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0)
    (A Q a b : ℝ) (c₃ q₃ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ w_c (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₃) +
      secondStateDerivAtOrigin r (A • v_c) (a • v_c)) = 0 ∧
    inner ℝ v_c (WithLp.toLp 2 (WithLp.ofLp q₃ ᵥ* jacobianAtOrigin r) +
      (secondStateDerivAtOrigin r (A • v_c)).adjoint (b • w_c) +
      (secondStateDerivAtOrigin r (a • v_c)).adjoint (Q • w_c)) = 0 := by
  have hdot : ∀ x y : EuclideanSpace ℝ (Fin n), inner ℝ x y = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y :=
    fun x y ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hAc3 : inner ℝ w_c (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₃)) = 0 := by
    rw [hdot, WithLp.ofLp_toLp, Matrix.dotProduct_mulVec, hq0, zero_dotProduct]
  have hq3A : inner ℝ v_c (WithLp.toLp 2 (WithLp.ofLp q₃ ᵥ* jacobianAtOrigin r)) = 0 := by
    rw [hdot, WithLp.ofLp_toLp, dotProduct_comm, ← Matrix.dotProduct_mulVec, hc0, dotProduct_zero]
  constructor
  · rw [inner_add_right, hAc3, zero_add, secondStateDerivAtOrigin_smul_left,
      secondStateDerivAtOrigin_smul_right, inner_smul_right, inner_smul_right, hquad, mul_zero,
      mul_zero]
  · rw [inner_add_right, inner_add_right, hq3A, zero_add, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, secondStateDerivAtOrigin_smul_left,
      secondStateDerivAtOrigin_smul_left, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, RCLike.conj_to_real, RCLike.conj_to_real, real_inner_comm, hquad]
    ring

/-- **Pointwise Fredholm projection of the three-stage hierarchy to the 1D center-manifold ODEs
(Eqs. 231–238)**: any vectors satisfying the `O(ε^{1/2})`, `O(ε)`, and `O(ε^{3/2})` weak-regime
hierarchy under `IsCriticalJacobian` and `hquad`/`hpe` yield the exact reduced center-manifold
equations `A' = μ A + ν A³ - β_c Q`, `Q' = ζ̃ (A* - A) - 3 ν A² Q - μ Q`, and
`u₃ = -Q B₀† w_c`. -/
theorem weak_fredholm_projection_pointwise [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr2 : ContDiffAt ℝ 2 (fun c ↦ r c 0 0) 0)
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    (hquad : inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0)
    (hpe : inner ℝ w_c (paramDerivAtOrigin r) = 0)
    {zetaTilde : ℝ} {c₁ c₂ c₃ q₁ q₂ q₃ c_star₁ dc₁ dq₁ : EuclideanSpace ℝ (Fin n)}
    {u₃ : EuclideanSpace ℝ (Fin m)}
    (hc1 : jacobianAtOrigin r *ᵥ WithLp.ofLp c₁ = 0)
    (hq1 : WithLp.ofLp q₁ ᵥ* jacobianAtOrigin r = 0)
    (hc2 : WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) +
      (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r = 0)
    (hq2 : WithLp.toLp 2 (WithLp.ofLp q₂ ᵥ* jacobianAtOrigin r) +
      (secondStateDerivAtOrigin r c₁).adjoint q₁ = 0)
    (hdc1 : dc₁ = WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₃) +
      secondStateDerivAtOrigin r c₁ c₂ + (1 / 6 : ℝ) • thirdStateDerivAtOrigin r c₁ c₁ c₁ +
      paramStateDerivAtOrigin r c₁ + controlJacobianAtOrigin r u₃)
    (hdq1 : dq₁ = zetaTilde • (c_star₁ - c₁) -
      WithLp.toLp 2 (WithLp.ofLp q₃ ᵥ* jacobianAtOrigin r) -
      (secondStateDerivAtOrigin r c₁).adjoint q₂ -
      (secondStateDerivAtOrigin r c₂).adjoint q₁ -
      (1 / 2 : ℝ) • (thirdStateDerivBilinAtOrigin r c₁ c₁).adjoint q₁ -
      (stateParamDerivAtOrigin r).adjoint q₁)
    (hu3 : u₃ = -(controlJacobianAtOrigin r).adjoint q₁) :
    let A := inner ℝ w_c c₁
    let Q := inner ℝ v_c q₁
    let A_star := inner ℝ v_c c_star₁
    let μ := centerManifoldMu r v_c w_c
    let ν := centerManifoldNu r v_c w_c
    let β_c := criticalControlCoupling r w_c
    c₁ = A • v_c ∧ q₁ = Q • w_c ∧
      inner ℝ w_c dc₁ = μ * A + ν * A ^ 3 - β_c * Q ∧
      inner ℝ v_c dq₁ = zetaTilde * (A_star - A) - 3 * ν * A ^ 2 * Q - μ * Q ∧
      u₃ = -Q • (controlJacobianAtOrigin r).adjoint w_c := by
  intro A Q A_star μ ν β_c
  obtain ⟨hc1_mode, hq1_mode⟩ := weak_order_half_critical_modes hcrit hc1 hq1
  obtain ⟨lam, v, w, _, hv0, hw0, hbio, hneg⟩ := hcrit.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hc2_decomp, _⟩ := weak_order_one_real_decomp hcrit hquad hpe hc1_mode hc2 hq2
  obtain ⟨hmodal, _, hq2_exp⟩ := weak_order_one_modal_slaving hw0 hv0 hbio hneg hc1_mode
    hq1_mode hc2 hq2
  let y_quad := reducedJacobianSolve (jacobianAtOrigin r) w_c
    (-(1 / 2 : ℝ) • secondStateDerivAtOrigin r v_c v_c)
  let y_eps := reducedJacobianSolve (jacobianAtOrigin r) w_c (-paramDerivAtOrigin r)
  have hu3_eq : u₃ = -Q • (controlJacobianAtOrigin r).adjoint w_c := by
    rw [hu3]; conv_lhs => rw [hq1_mode]
    rw [map_smul, neg_smul]
  have hD2_c1_c2 : inner ℝ w_c (secondStateDerivAtOrigin r c₁ c₂) =
      A ^ 3 * inner ℝ w_c (secondStateDerivAtOrigin r v_c y_quad) +
        A * inner ℝ w_c (secondStateDerivAtOrigin r v_c y_eps) := by
    conv_lhs => rw [hc1_mode, hc2_decomp]
    rw [secondStateDerivAtOrigin_smul_left, map_add, map_add, map_smul, map_smul, inner_smul_right,
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hquad, mul_zero,
      zero_add]
    ring
  have hc1_3 : thirdStateDerivAtOrigin r c₁ c₁ c₁ = A ^ 3 • thirdStateDerivAtOrigin r v_c v_c v_c
      := by
    conv_lhs => rw [hc1_mode]
    simp only [thirdStateDerivAtOrigin_def]
    have hvec1 : (![A • v_c, A • v_c, A • v_c] : Fin 3 → EuclideanSpace ℝ (Fin n)) =
        fun i : Fin 3 ↦ A • (fun _ : Fin 3 ↦ v_c) i := by ext i j; fin_cases i <;> rfl
    have hvec2 : (![v_c, v_c, v_c] : Fin 3 → EuclideanSpace ℝ (Fin n)) =
        fun _ : Fin 3 ↦ v_c := by ext i j; fin_cases i <;> rfl
    rw [hvec1, hvec2, ContinuousMultilinearMap.map_smul_univ]
    simp [pow_three]
  have hB0_inner : inner ℝ w_c (controlJacobianAtOrigin r u₃) = -β_c * Q := by
    rw [hu3_eq, neg_smul, map_neg, map_smul, inner_neg_right, inner_smul_right,
      ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
      ← criticalControlCoupling_def]
    ring
  have hdc1_proj : inner ℝ w_c dc₁ = μ * A + ν * A ^ 3 - β_c * Q := by
    have hAc3 : inner ℝ w_c (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₃)) = 0 := by
      have := (weak_undetermined_modes_cancel hcrit.2.2.2.2.2.2.2.1
        hcrit.2.2.2.2.2.2.2.2.1 hquad A Q 0 0 c₃ q₃).1
      simpa [map_zero, zero_smul] using this
    have hps_inner : inner ℝ w_c (paramStateDerivAtOrigin r c₁) =
        A * inner ℝ w_c (paramStateDerivAtOrigin r v_c) := by
      rw [hc1_mode, map_smul, inner_smul_right]
    rw [hdc1, inner_add_right, inner_add_right, inner_add_right, inner_add_right, hAc3, zero_add,
      hD2_c1_c2, hc1_3, inner_smul_right, inner_smul_right, hps_inner, hB0_inner]
    dsimp only [μ, ν, y_quad, y_eps]
    rw [centerManifoldMu_def, centerManifoldNu_def, inner_add_right]
    ring
  have hy_quad_sum : (inner ℝ w_c (secondStateDerivAtOrigin r v_c y_quad) : ℂ) =
      -∑ k ∈ Finset.univ.erase (0 : Fin n),
        ((w k ⬝ᵥ fun i ↦ (secondStateDerivAtOrigin r v_c v_c i : ℂ)) *
          (w 0 ⬝ᵥ complexApplyCLM (secondStateDerivAtOrigin r v_c) (v k))) / (2 * lam k) := by
    have hnu := centerManifoldNu_eq_sum hcrit hquad hw0 hbio hneg
    rw [centerManifoldNu_def, Complex.ofReal_add, Complex.ofReal_mul] at hnu
    exact add_left_cancel (hnu.trans (by ring))
  have hq2_pair : inner ℝ (secondStateDerivAtOrigin r v_c v_c) q₂ =
      2 * A * Q * inner ℝ w_c (secondStateDerivAtOrigin r v_c y_quad) := by
    apply Complex.ofReal_inj.mp
    rw [inner_real_eq_complex_dot, hq2_exp, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_sum, hw0, dotProduct_comm _ (fun i ↦ (w_c i : ℂ)), ← inner_real_eq_complex_dot,
      hquad, Complex.ofReal_zero, mul_zero, zero_add]
    have hsum : (∑ s ∈ Finset.univ.erase (0 : Fin n),
        (fun i ↦ (secondStateDerivAtOrigin r v_c v_c i : ℂ)) ⬝ᵥ
          (((fun i ↦ (q₂ i : ℂ)) ⬝ᵥ v s) • w s)) =
        (2 * (A : ℂ) * (Q : ℂ)) *
          (-∑ k ∈ Finset.univ.erase (0 : Fin n),
            ((w k ⬝ᵥ fun i ↦ (secondStateDerivAtOrigin r v_c v_c i : ℂ)) *
              (w 0 ⬝ᵥ complexApplyCLM (secondStateDerivAtOrigin r v_c) (v k))) / (2 * lam k)) := by
      rw [← neg_mul_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs0 := Finset.ne_of_mem_erase hs
      have hsl := (hmodal s hs0).2
      rw [dotProduct_smul, smul_eq_mul, hsl, etaCS_apply, dotProduct_comm (fun i ↦
        (secondStateDerivAtOrigin r v_c v_c i : ℂ)) (w s)]
      have hne : lam s ≠ 0 := fun h0 ↦ by have := hneg s hs0; rw [h0] at this; simp at this
      field_simp [hne]
      ring
    rw [hsum, ← hy_quad_sum]
    push_cast
    ring
  have hD2_c1_q2 : inner ℝ v_c ((secondStateDerivAtOrigin r c₁).adjoint q₂) =
      2 * A ^ 2 * Q * inner ℝ w_c (secondStateDerivAtOrigin r v_c y_quad) := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    conv_lhs => rw [hc1_mode]
    rw [secondStateDerivAtOrigin_smul_left, inner_smul_left, RCLike.conj_to_real, hq2_pair]
    ring
  have hD2_c2_q1 : inner ℝ v_c ((secondStateDerivAtOrigin r c₂).adjoint q₁) =
      Q * (A ^ 2 * inner ℝ w_c (secondStateDerivAtOrigin r v_c y_quad) +
        inner ℝ w_c (secondStateDerivAtOrigin r v_c y_eps)) := by
    have hsymm : secondStateDerivAtOrigin r v_c c₂ = secondStateDerivAtOrigin r c₂ v_c := by
      simp only [secondStateDerivAtOrigin_def]
      exact (hr2.isSymmSndFDerivAt (by simp)).eq v_c c₂
    rw [ContinuousLinearMap.adjoint_inner_right, hq1_mode, ← hsymm, real_inner_comm,
      inner_smul_left, RCLike.conj_to_real, hc2_decomp, map_add, map_add, map_smul, map_smul,
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hquad, mul_zero,
      zero_add]
  have hD3_bilin : inner ℝ v_c ((thirdStateDerivBilinAtOrigin r c₁ c₁).adjoint q₁) =
      A ^ 2 * Q * inner ℝ w_c (thirdStateDerivAtOrigin r v_c v_c v_c) := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    have htri : thirdStateDerivBilinAtOrigin r c₁ c₁ v_c =
        A ^ 2 • thirdStateDerivAtOrigin r v_c v_c v_c := by
      rw [thirdStateDerivBilinAtOrigin_apply, hc1_mode]
      simp only [thirdStateDerivAtOrigin_def, iteratedFDeriv_succ_apply_right,
        map_smul, smul_apply, smul_smul, ← sq]
      rfl
    rw [htri, hq1_mode, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm w_c (thirdStateDerivAtOrigin r v_c v_c v_c)]
    dsimp only [Q]
    ring
  have hDsp : inner ℝ v_c ((stateParamDerivAtOrigin r).adjoint q₁) =
      Q * inner ℝ w_c (paramStateDerivAtOrigin r v_c) := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    conv_lhs => rw [hq1_mode]
    rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, stateParamDerivAtOrigin_def]
  have hq3_proj : inner ℝ v_c (WithLp.toLp 2 (WithLp.ofLp q₃ ᵥ* jacobianAtOrigin r)) = 0 := by
    have := (weak_undetermined_modes_cancel hcrit.2.2.2.2.2.2.2.1
      hcrit.2.2.2.2.2.2.2.2.1 hquad A Q 0 0 c₃ q₃).2
    simpa [map_zero, zero_smul] using this
  have hvv : inner ℝ v_c v_c = 1 := real_inner_self_eq_one_of_norm hcrit.2.2.2.2.2.1
  have hdq1_proj : inner ℝ v_c dq₁ = zetaTilde * (A_star - A) - 3 * ν * A ^ 2 * Q - μ * Q := by
    have hA_diff : inner ℝ v_c (c_star₁ - c₁) = A_star - A := by
      rw [inner_sub_right, hc1_mode, inner_smul_right, hvv, mul_one]
    rw [hdq1, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      hq3_proj, sub_zero, hD2_c1_q2, hD2_c2_q1, inner_smul_right, inner_smul_right, hA_diff,
      hD3_bilin, hDsp]
    dsimp only [μ, ν, y_quad, y_eps]
    rw [centerManifoldMu_def, centerManifoldNu_def, inner_add_right]
    ring
  exact ⟨hc1_mode, hq1_mode, hdc1_proj, hdq1_proj, hu3_eq⟩

/-- **Trajectory-level asymptotic center-manifold derivation (Eqs. 231–238)**: combining
`weak_three_stage_hierarchy` with `weak_fredholm_projection_pointwise` along `[0, T_τ]`, the
leading-order amplitudes `A(τ) = ⟨w_c, c₁(τ)⟩` and `Q(τ) = ⟨v_c, q₁(τ)⟩` satisfy
`A'(τ) = μ A(τ) + ν A(τ)³ - β_c Q(τ)` and `Q'(τ) = ζ̃ (A*(τ) - A(τ)) - 3 ν A(τ)² Q(τ) - μ Q(τ)`.
-/
theorem weak_asymptotic_hierarchy_center_manifold [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr0 : r 0 0 0 = 0)
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    (hquad : inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0)
    (hpe : inner ℝ w_c (paramDerivAtOrigin r) = 0)
    {zetaTilde T_tau : ℝ}
    {c_eps q_eps c_star_eps dc_eps dq_eps : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {u_eps : ℝ → ℝ → EuclideanSpace ℝ (Fin m)}
    {c₁ c₂ c₃ q₁ q₂ q₃ c_star₁ dc₁ dq₁ : ℝ → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ u₃ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc1_deriv : ∀ tau ∈ Icc 0 T_tau, HasDerivAt c₁ (dc₁ tau) tau)
    (hq1_deriv : ∀ tau ∈ Icc 0 T_tau, HasDerivAt q₁ (dq₁ tau) tau)
    (hc_exp : ∀ tau ∈ Icc 0 T_tau,
      (fun eps ↦ c_eps eps tau -
        (Real.sqrt eps • c₁ tau + eps • c₂ tau + (eps * Real.sqrt eps) • c₃ tau))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hq_exp : ∀ tau ∈ Icc 0 T_tau,
      (fun eps ↦ q_eps eps tau -
        (Real.sqrt eps • q₁ tau + eps • q₂ tau + (eps * Real.sqrt eps) • q₃ tau))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hu_exp : ∀ tau ∈ Icc 0 T_tau,
      (fun eps ↦ u_eps eps tau -
        (Real.sqrt eps • u₁ tau + eps • u₂ tau + (eps * Real.sqrt eps) • u₃ tau))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hcs_exp : ∀ tau ∈ Icc 0 T_tau,
      (fun eps ↦ c_star_eps eps tau - Real.sqrt eps • c_star₁ tau) =O[𝓝[≥] (0 : ℝ)] id)
    (hdc_exp : ∀ tau ∈ Icc 0 T_tau,
      (fun eps ↦ dc_eps eps tau - Real.sqrt eps • dc₁ tau) =O[𝓝[≥] (0 : ℝ)] id)
    (hdq_exp : ∀ tau ∈ Icc 0 T_tau,
      (fun eps ↦ dq_eps eps tau - Real.sqrt eps • dq₁ tau) =O[𝓝[≥] (0 : ℝ)] id)
    (heq184 : ∀ tau ∈ Icc 0 T_tau, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      eps • dc_eps eps tau = r (c_eps eps tau) (u_eps eps tau) eps)
    (heq185 : ∀ tau ∈ Icc 0 T_tau, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      eps • dq_eps eps tau = -(eps * zetaTilde) • (c_eps eps tau - c_star_eps eps tau) -
        (fderiv ℝ (fun x ↦ r x (u_eps eps tau) eps) (c_eps eps tau)).adjoint (q_eps eps tau))
    (heq186 : ∀ tau ∈ Icc 0 T_tau, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      u_eps eps tau +
        eps • (fderiv ℝ (fun v ↦ r (c_eps eps tau) v eps) (u_eps eps tau)).adjoint (q_eps eps tau)
          = 0) :
    let A : ℝ → ℝ := fun tau ↦ inner ℝ w_c (c₁ tau)
    let Q : ℝ → ℝ := fun tau ↦ inner ℝ v_c (q₁ tau)
    let A_star : ℝ → ℝ := fun tau ↦ inner ℝ v_c (c_star₁ tau)
    let μ := centerManifoldMu r v_c w_c
    let ν := centerManifoldNu r v_c w_c
    let β_c := criticalControlCoupling r w_c
    ∀ tau ∈ Icc 0 T_tau,
      c₁ tau = A tau • v_c ∧ q₁ tau = Q tau • w_c ∧ u₁ tau = 0 ∧ u₂ tau = 0 ∧
        u₃ tau = -Q tau • (controlJacobianAtOrigin r).adjoint w_c ∧
        HasDerivAt A (μ * A tau + ν * A tau ^ 3 - β_c * Q tau) tau ∧
        HasDerivAt Q (zetaTilde * (A_star tau - A tau) - 3 * ν * A tau ^ 2 * Q tau - μ * Q tau)
          tau := by
  intro A Q A_star μ ν β_c tau htau
  have hr2_joint : ContDiffAt ℝ 2 (fun c ↦ r c 0 0) 0 := by
    let emb : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ := fun c ↦ (c, 0, 0)
    have hemb : ContDiff ℝ 2 emb := contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
    exact (show ContDiffAt ℝ 2 ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        r z.1 z.2.1 z.2.2) ∘ emb) 0 from
      (hr4.of_le (by norm_num)).comp (f := emb) 0 hemb.contDiffAt)
  obtain ⟨⟨hc1, hq1, hu1⟩, ⟨hc2, hq2, hu2⟩, ⟨hdc1, hdq1, hu3⟩⟩ :=
    weak_three_stage_hierarchy hr0 hr4 (c₁ tau) (c₂ tau) (c₃ tau) (q₁ tau) (q₂ tau) (q₃ tau)
      (c_star₁ tau) (dc₁ tau) (dq₁ tau) (u₁ tau) (u₂ tau) (u₃ tau)
      (hc_exp tau htau) (hq_exp tau htau) (hu_exp tau htau) (hcs_exp tau htau)
      (hdc_exp tau htau) (hdq_exp tau htau) (heq184 tau htau) (heq185 tau htau)
      (heq186 tau htau)
  obtain ⟨hc1_mode, hq1_mode, hA_rhs, hQ_rhs, hu3_eq⟩ :=
    weak_fredholm_projection_pointwise hr2_joint hcrit hquad hpe hc1 hq1 hc2 hq2 hdc1 hdq1 hu3
  have hAd : HasDerivAt A (inner ℝ w_c (dc₁ tau)) tau :=
    (innerSL ℝ w_c).hasFDerivAt.comp_hasDerivAt tau (hc1_deriv tau htau)
  have hQd : HasDerivAt Q (inner ℝ v_c (dq₁ tau)) tau :=
    (innerSL ℝ v_c).hasFDerivAt.comp_hasDerivAt tau (hq1_deriv tau htau)
  exact ⟨hc1_mode, hq1_mode, hu1, hu2, hu3_eq,
    by rw [hA_rhs] at hAd; exact hAd, by rw [hQ_rhs] at hQd; exact hQd⟩

end CenterManifoldProjection

/-! ### 5. 1D Center-Manifold Tracking Bolza Equivalence & Eq. (241) Erratum (Eqs. 241–243) -/

section CenterManifoldBolza

/-- Corrected 1D center-manifold Bolza tracking functional (Eq. 241 supplemented by the terminal
penalty `(χ̃ / 2) * (A(T_τ) - A*(T_τ))²` required by line 234). Literal Eq. (241) corresponds to
`chiTilde = 0`. -/
noncomputable def weakCenterManifoldBolza (A_star : ℝ → ℝ) (chiTilde zetaTilde T_tau : ℝ)
    (A u : ℝ → ℝ) : ℝ :=
  ((1 / 2 : ℝ) * ∫ tau in (0 : ℝ)..T_tau, (zetaTilde * (A tau - A_star tau) ^ 2 + u tau ^ 2)) +
    (chiTilde / 2 : ℝ) * (A T_tau - A_star T_tau) ^ 2

lemma weakCenterManifoldBolza_def (A_star : ℝ → ℝ) (chiTilde zetaTilde T_tau : ℝ) :
    weakCenterManifoldBolza A_star chiTilde zetaTilde T_tau =
      fun A u ↦ ((1 / 2 : ℝ) * ∫ tau in (0 : ℝ)..T_tau,
          (zetaTilde * (A tau - A_star tau) ^ 2 + u tau ^ 2)) +
        (chiTilde / 2 : ℝ) * (A T_tau - A_star T_tau) ^ 2 := by rfl

@[simp, grind =]
lemma weakCenterManifoldBolza_apply (A_star : ℝ → ℝ) (chiTilde zetaTilde T_tau : ℝ)
    (A u : ℝ → ℝ) :
    weakCenterManifoldBolza A_star chiTilde zetaTilde T_tau A u =
      ((1 / 2 : ℝ) * ∫ tau in (0 : ℝ)..T_tau,
          (zetaTilde * (A tau - A_star tau) ^ 2 + u tau ^ 2)) +
        (chiTilde / 2 : ℝ) * (A T_tau - A_star T_tau) ^ 2 := by rfl

/-- Admissible trajectory predicate for the 1D center-manifold state equation
`A'(τ) = μ A(τ) + ν A(τ)³ + √β_c u(τ)` on `[0, T_τ]` with `A(0) = A₀` (Eq. 243). -/
@[expose] def IsWeakCenterManifoldTrajectory (μ ν β_c T_tau A₀ : ℝ) (A u : ℝ → ℝ) : Prop :=
  A 0 = A₀ ∧ ContinuousOn A (Icc 0 T_tau) ∧
    ∀ tau ∈ Icc 0 T_tau,
      HasDerivWithinAt A (μ * A tau + ν * A tau ^ 3 + Real.sqrt β_c * u tau) (Icc 0 T_tau) tau

lemma isWeakCenterManifoldTrajectory_def (μ ν β_c T_tau A₀ : ℝ) (A u : ℝ → ℝ) :
    IsWeakCenterManifoldTrajectory μ ν β_c T_tau A₀ A u =
      (A 0 = A₀ ∧ ContinuousOn A (Icc 0 T_tau) ∧
        ∀ tau ∈ Icc 0 T_tau,
          HasDerivWithinAt A (μ * A tau + ν * A tau ^ 3 + Real.sqrt β_c * u tau) (Icc 0 T_tau)
            tau) := rfl

@[simp, grind =]
lemma isWeakCenterManifoldTrajectory_iff {μ ν β_c T_tau A₀ : ℝ} {A u : ℝ → ℝ} :
    IsWeakCenterManifoldTrajectory μ ν β_c T_tau A₀ A u ↔
      A 0 = A₀ ∧ ContinuousOn A (Icc 0 T_tau) ∧
        ∀ tau ∈ Icc 0 T_tau,
          HasDerivWithinAt A (μ * A tau + ν * A tau ^ 3 + Real.sqrt β_c * u tau) (Icc 0 T_tau)
            tau := Iff.rfl

private noncomputable def scalarToEuc (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x)

private lemma scalarToEuc_apply (x : ℝ) (i : Fin 1) : scalarToEuc x i = x := rfl

private lemma scalarToEuc_norm_sq (x : ℝ) : ‖scalarToEuc x‖ ^ 2 = x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [scalarToEuc_apply]

private lemma scalarToEuc_continuous : Continuous scalarToEuc := by
  have heq : scalarToEuc = fun x : ℝ ↦ x • scalarToEuc 1 := by
    ext x i; simp [scalarToEuc_apply]
  rw [heq]
  exact continuous_id.smul continuous_const

private lemma scalarToEuc_hasDerivWithinAt {f : ℝ → ℝ} {f' : ℝ} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' S t) :
    HasDerivWithinAt (fun s ↦ scalarToEuc (f s)) (scalarToEuc f') S t := by
  have heq : (fun s ↦ scalarToEuc (f s)) = fun s ↦ f s • scalarToEuc 1 := by
    ext s i; simp [scalarToEuc_apply]
  rw [heq]
  exact (hf.smul_const (scalarToEuc 1)).congr_deriv (by ext i; simp [scalarToEuc_apply])

private noncomputable def euc1Proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

private lemma euc1Proj_apply (x : EuclideanSpace ℝ (Fin 1)) : euc1Proj x = x 0 := rfl

private lemma hasFDerivAt_scalarToEuc_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x₀ : E} (hg : HasFDerivAt g g' x₀) :
    HasFDerivAt (fun x ↦ scalarToEuc (g x)) (g'.smulRight (scalarToEuc 1)) x₀ := by
  have heq : (fun x ↦ scalarToEuc (g x)) = fun x ↦ g x • scalarToEuc 1 := by
    ext x i; simp [scalarToEuc_apply]
  rw [heq]
  exact hg.smul_const (scalarToEuc 1)

private lemma euc1_coord_hasDerivAt {g : ℝ → EuclideanSpace ℝ (Fin 1)}
    {g' : EuclideanSpace ℝ (Fin 1)} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ g s 0) (g' 0) t := by
  change HasDerivAt (⇑euc1Proj ∘ g) (euc1Proj g') t
  exact euc1Proj.hasFDerivAt.comp_hasDerivAt t hg

private lemma euc1_coord_hasDerivWithinAt {g : ℝ → EuclideanSpace ℝ (Fin 1)}
    {g' : EuclideanSpace ℝ (Fin 1)} {S : Set ℝ} {t : ℝ} (hg : HasDerivWithinAt g g' S t) :
    HasDerivWithinAt (fun s ↦ g s 0) (g' 0) S t := by
  change HasDerivWithinAt (⇑euc1Proj ∘ g) (euc1Proj g') S t
  exact euc1Proj.hasFDerivAt.comp_hasDerivWithinAt t hg

private lemma euc1_coord_continuousOn {g : ℝ → EuclideanSpace ℝ (Fin 1)} {S : Set ℝ}
    (hg : ContinuousOn g S) : ContinuousOn (fun s ↦ g s 0) S :=
  euc1Proj.continuous.comp_continuousOn hg

private noncomputable def r1d (μ ν β_c : ℝ) (x v : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  scalarToEuc (μ * x 0 + ν * x 0 ^ 3 + Real.sqrt β_c * v 0)

private lemma r1d_contDiffOn (μ ν β_c : ℝ) :
    ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      r1d μ ν β_c z.1 z.2 0) univ := by
  let p1 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    euc1Proj.comp (ContinuousLinearMap.fst ℝ _ _)
  let p2 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    euc1Proj.comp (ContinuousLinearMap.snd ℝ _ _)
  have hcoord : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      μ * z.1 0 + ν * z.1 0 ^ 3 + Real.sqrt β_c * z.2 0) :=
    ((contDiff_const.mul p1.contDiff).add (contDiff_const.mul (p1.contDiff.pow 3))).add
      (contDiff_const.mul p2.contDiff)
  have hlin : ContDiff ℝ 1 (fun s : ℝ ↦ s • scalarToEuc (1 : ℝ)) :=
    contDiff_id.smul contDiff_const
  have hcomp : (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      r1d μ ν β_c z.1 z.2 0) =
      fun z ↦ (μ * z.1 0 + ν * z.1 0 ^ 3 + Real.sqrt β_c * z.2 0) • scalarToEuc 1 := by
    ext z i; simp [r1d, scalarToEuc_apply]
  rw [hcomp]
  exact (hlin.comp hcoord).contDiffOn

private lemma r1d_state_adjoint (μ ν β_c : ℝ) (x v p : EuclideanSpace ℝ (Fin 1)) :
    (fderiv ℝ (fun y ↦ r1d μ ν β_c y v 0) x).adjoint p =
      scalarToEuc ((μ + 3 * ν * x 0 ^ 2) * p 0) := by
  apply ext_inner_left ℝ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hx : HasDerivAt (fun t : ℝ ↦ μ * t + ν * t ^ 3 + Real.sqrt β_c * v 0)
      (μ + 3 * ν * x 0 ^ 2) (euc1Proj x) := by
    have h1 := ((hasDerivAt_id' (euc1Proj x)).const_mul μ).add
      ((hasDerivAt_pow 3 (euc1Proj x)).const_mul ν)
    exact (h1.add_const (Real.sqrt β_c * v 0)).congr_deriv (by
      rw [euc1Proj_apply]; norm_num; ring)
  have hcoord : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ μ * y 0 + ν * y 0 ^ 3 + Real.sqrt β_c * v 0)
      ((μ + 3 * ν * x 0 ^ 2) • euc1Proj) x :=
    (hx.hasFDerivAt.comp x euc1Proj.hasFDerivAt).congr_fderiv (by
      ext y
      simp [smul_apply, smul_eq_mul, euc1Proj_apply, mul_comm])
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ r1d μ ν β_c y v 0)
      (((μ + 3 * ν * x 0 ^ 2) • euc1Proj).smulRight (scalarToEuc 1)) x :=
    hasFDerivAt_scalarToEuc_comp hcoord
  rw [hf1.fderiv, ContinuousLinearMap.smulRight_apply]
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, euc1Proj_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, Fin.isValue,
    scalarToEuc_apply]
  ring

private lemma r1d_ctrl_adjoint (μ ν β_c : ℝ) (x v p : EuclideanSpace ℝ (Fin 1)) :
    (fderiv ℝ (fun w ↦ r1d μ ν β_c x w 0) v).adjoint p =
      scalarToEuc (Real.sqrt β_c * p 0) := by
  apply ext_inner_left ℝ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hcoord : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ μ * x 0 + ν * x 0 ^ 3 + Real.sqrt β_c * w 0)
      (Real.sqrt β_c • euc1Proj) v :=
    (euc1Proj.hasFDerivAt.const_smul (Real.sqrt β_c)).const_add (μ * x 0 + ν * x 0 ^ 3)
  have hf1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ r1d μ ν β_c x w 0)
      ((Real.sqrt β_c • euc1Proj).smulRight (scalarToEuc 1)) v :=
    hasFDerivAt_scalarToEuc_comp hcoord
  rw [hf1.fderiv, ContinuousLinearMap.smulRight_apply]
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, euc1Proj_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, Fin.isValue,
    scalarToEuc_apply]
  ring

/-- **Pontryagin necessity for the 1D center-manifold tracking problem (Eqs. 241–243)**:
every continuous local minimizer `(A, u)` of `weakCenterManifoldBolza` subject to
`A' = μ A + ν A³ + √β_c u` satisfies Eqs. (231)–(232) and `Q(T_τ) = χ̃ (A(T_τ) - A*(T_τ))`
with `u(τ) = -√β_c Q(τ)` (`β_c ≥ 0`, `T_τ > 0`). -/
theorem weakCenterManifoldBolza_pmp_necessity {μ ν β_c chiTilde zetaTilde T_tau A₀ : ℝ}
    (hβ : 0 ≤ β_c) (hT : 0 < T_tau) {A_star A u : ℝ → ℝ}
    (hA_star : ContinuousOn A_star (Icc 0 T_tau))
    (htraj : IsWeakCenterManifoldTrajectory μ ν β_c T_tau A₀ A u)
    (hu_cont : ContinuousOn u (Icc 0 T_tau))
    (hloc : ∃ δ > 0, ∀ A' u' : ℝ → ℝ,
      IsWeakCenterManifoldTrajectory μ ν β_c T_tau A₀ A' u' → ContinuousOn u' (Icc 0 T_tau) →
      (∀ tau ∈ Icc 0 T_tau, |A' tau - A tau| < δ ∧ |u' tau - u tau| < δ) →
      weakCenterManifoldBolza A_star chiTilde zetaTilde T_tau A u ≤
        weakCenterManifoldBolza A_star chiTilde zetaTilde T_tau A' u') :
    ∃ Q : ℝ → ℝ,
      ContinuousOn Q (Icc 0 T_tau) ∧
      (∀ tau ∈ Icc 0 T_tau,
        HasDerivAt A (μ * A tau + ν * A tau ^ 3 - β_c * Q tau) tau ∨ tau = 0 ∨ tau = T_tau) ∧
      (∀ tau ∈ Icc 0 T_tau,
        HasDerivAt Q (zetaTilde * (A_star tau - A tau) - 3 * ν * A tau ^ 2 * Q tau - μ * Q tau)
          tau) ∧
      Q T_tau = chiTilde * (A T_tau - A_star T_tau) ∧
      (∀ tau ∈ Icc 0 T_tau, u tau = -(Real.sqrt β_c) * Q tau) := by
  let c_star1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ scalarToEuc (A_star t)
  let c1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ scalarToEuc (A t)
  let u1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ scalarToEuc (u t)
  have hbolza_eq : ∀ A' u' : ℝ → ℝ,
      bolzaObjective c_star1 chiTilde zetaTilde T_tau
          (fun t ↦ scalarToEuc (A' t)) (fun t ↦ scalarToEuc (u' t)) =
        weakCenterManifoldBolza A_star chiTilde zetaTilde T_tau A' u' := fun A' u' ↦ by
    rw [bolzaObjective_apply, weakCenterManifoldBolza_apply, intervalIntegral.integral_const_mul]
    have h1 : ∀ t : ℝ, ‖scalarToEuc (A' t) - c_star1 t‖ ^ 2 = (A' t - A_star t) ^ 2 := fun t ↦ by
      have hsub : scalarToEuc (A' t) - c_star1 t = scalarToEuc (A' t - A_star t) := by
        ext i; simp [scalarToEuc_apply, c_star1]
      rw [hsub, scalarToEuc_norm_sq]
    have h2 : ∀ t : ℝ, ‖scalarToEuc (u' t)‖ ^ 2 = u' t ^ 2 := fun t ↦ scalarToEuc_norm_sq (u' t)
    simp_rw [h1, h2]
  have htraj1 : IsStateTrajectory (r1d μ ν β_c) 0 T_tau (scalarToEuc A₀) c1 u1 := by
    refine ⟨by simp [c1, htraj.1], scalarToEuc_continuous.comp_continuousOn htraj.2.1,
      fun tau htau ↦ scalarToEuc_hasDerivWithinAt (htraj.2.2 tau htau)⟩
  obtain ⟨δ, hδ_pos, hloc1⟩ := hloc
  have hloc_vec : ∃ δ' > 0,
      ∀ (c' : ℝ → EuclideanSpace ℝ (Fin 1)) (u' : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsStateTrajectory (r1d μ ν β_c) 0 T_tau (scalarToEuc A₀) c' u' →
        ContinuousOn u' (Icc 0 T_tau) →
        (∀ tau ∈ Icc 0 T_tau, (c' tau, u' tau) ∈ (univ : Set _)) →
        (∀ tau ∈ Icc 0 T_tau, ‖c' tau - c1 tau‖ < δ' ∧ ‖u' tau - u1 tau‖ < δ') →
        bolzaObjective c_star1 chiTilde zetaTilde T_tau c1 u1 ≤
          bolzaObjective c_star1 chiTilde zetaTilde T_tau c' u' := by
    refine ⟨δ, hδ_pos, fun c' u' htr' hu' _ hdist ↦ ?_⟩
    let A' : ℝ → ℝ := fun tau ↦ c' tau 0
    let u'' : ℝ → ℝ := fun tau ↦ u' tau 0
    have hc'_eq : c' = fun tau ↦ scalarToEuc (A' tau) := by
      ext tau i; fin_cases i; rfl
    have hu'_eq : u' = fun tau ↦ scalarToEuc (u'' tau) := by
      ext tau i; fin_cases i; rfl
    have htr_1d : IsWeakCenterManifoldTrajectory μ ν β_c T_tau A₀ A' u'' := by
      refine ⟨?_, euc1_coord_continuousOn htr'.2.1, fun tau htau ↦ ?_⟩
      · simpa [A', scalarToEuc_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
          htr'.1
      · exact (euc1_coord_hasDerivWithinAt (htr'.2.2 tau htau)).congr_deriv
          (by simp [r1d, scalarToEuc_apply, A', u''])
    have hle := hloc1 A' u'' htr_1d (euc1_coord_continuousOn hu') (fun tau htau ↦ by
      have hd := hdist tau htau
      have h1 : |A' tau - A tau| = ‖c' tau - c1 tau‖ := by
        have hsub : c' tau - c1 tau = scalarToEuc (A' tau - A tau) := by
          ext i; fin_cases i; simp [c1, scalarToEuc_apply, A']
        rw [hsub]
        have hsq : ‖scalarToEuc (A' tau - A tau)‖ ^ 2 = (A' tau - A tau) ^ 2 :=
          scalarToEuc_norm_sq _
        nlinarith [norm_nonneg (scalarToEuc (A' tau - A tau)), abs_nonneg (A' tau - A tau),
          sq_abs (A' tau - A tau)]
      have h2 : |u'' tau - u tau| = ‖u' tau - u1 tau‖ := by
        have hsub : u' tau - u1 tau = scalarToEuc (u'' tau - u tau) := by
          ext i; fin_cases i; simp [u1, scalarToEuc_apply, u'']
        rw [hsub]
        have hsq : ‖scalarToEuc (u'' tau - u tau)‖ ^ 2 = (u'' tau - u tau) ^ 2 :=
          scalarToEuc_norm_sq _
        nlinarith [norm_nonneg (scalarToEuc (u'' tau - u tau)), abs_nonneg (u'' tau - u tau),
          sq_abs (u'' tau - u tau)]
      rw [h1, h2]; exact hd)
    rw [hbolza_eq A u, hc'_eq, hu'_eq, hbolza_eq A' u'']
    exact hle
  obtain ⟨p, hp_cont, hc_deriv, hp_deriv, hp_term, hstat⟩ :=
    pontryagin_necessity_of_local_min hT isOpen_univ (r1d_contDiffOn μ ν β_c)
      (scalarToEuc_continuous.comp_continuousOn hA_star) htraj1
      (scalarToEuc_continuous.comp_continuousOn hu_cont) (fun _ _ ↦ trivial) hloc_vec
  let Q : ℝ → ℝ := fun tau ↦ p tau 0
  have hstat_u : ∀ tau ∈ Icc 0 T_tau, u tau = -(Real.sqrt β_c) * Q tau := fun tau htau ↦ by
    have hs := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (hstat tau htau)
    rw [r1d_ctrl_adjoint] at hs
    simp only [PiLp.add_apply, PiLp.zero_apply, u1, scalarToEuc_apply] at hs
    linarith
  refine ⟨Q, euc1_coord_continuousOn hp_cont, fun tau htau ↦ ?_, fun tau htau ↦ ?_, ?_, hstat_u⟩
  · rcases hc_deriv tau htau with hd | rfl | rfl
    · left
      have hcoord : HasDerivAt A ((r1d μ ν β_c (c1 tau) (u1 tau) 0) 0) tau :=
        (euc1_coord_hasDerivAt hd).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          simp only [c1, scalarToEuc_apply])
      refine hcoord.congr_deriv ?_
      simp only [r1d, c1, u1, scalarToEuc_apply]
      rw [hstat_u tau htau]
      rw [show Real.sqrt β_c * (-(Real.sqrt β_c) * Q tau) =
          -(Real.sqrt β_c * Real.sqrt β_c) * Q tau by ring, Real.mul_self_sqrt hβ]
      ring
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · have hd := euc1_coord_hasDerivAt (hp_deriv tau htau)
    rw [r1d_state_adjoint] at hd
    have hderiv : HasDerivAt Q
        ((-(scalarToEuc ((μ + 3 * ν * c1 tau 0 ^ 2) * p tau 0)) -
          zetaTilde • (c1 tau - (scalarToEuc ∘ A_star) tau)) 0) tau := hd
    refine hderiv.congr_deriv ?_
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, c1,
      Function.comp_apply, scalarToEuc_apply]
    dsimp only [Q]
    ring
  · have ht := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hp_term
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, c1, Function.comp_apply,
      scalarToEuc_apply] at ht
    exact ht

/-- **Section 3.3 Eq. (241) erratum**: Eq. (241) writes
`L = (1/2) ∫_0^{T_τ} (ζ̃ (A - A*)² + u²) dτ` while line 234 requires `Q(T_τ) = χ̃ (A(T_τ) - A*)`.
At explicit parameters `μ = 1, ν = -1, β_c = 1, ζ̃ = 0, χ̃ = 1, T_τ = 1, A* ≡ 1, A₀ = 0`:
1. Literal Eq. (241) (`chiTilde = 0`) is uniquely globally minimized by `(A ≡ 0, u ≡ 0)` with cost
   `0`, whose PMP costate `Q ≡ 0` violates `Q(1) = χ̃ (A(1) - A*(1)) = -1`.
2. When the omitted terminal penalty `(χ̃ / 2) (A(T_τ) - A*(T_τ))²` is restored (`chiTilde = 1`),
   the admissible trajectory `A_test(τ) = τ, u_test(τ) = 1 - τ + τ³` achieves strictly lower cost
   `121 / 420 < 1 / 2 = weakCenterManifoldBolza A* 1 0 1 0 0`. -/
theorem weak_eq241_missing_terminal_penalty_erratum :
    let A_star : ℝ → ℝ := fun _ ↦ 1
    let A_test : ℝ → ℝ := fun tau ↦ tau
    let u_test : ℝ → ℝ := fun tau ↦ 1 - tau + tau ^ 3
    (∀ A u : ℝ → ℝ, IsWeakCenterManifoldTrajectory 1 (-1) 1 1 0 A u →
        ContinuousOn u (Icc 0 1) →
        0 ≤ weakCenterManifoldBolza A_star 0 0 1 A u ∧
          (weakCenterManifoldBolza A_star 0 0 1 A u = 0 ↔
            ∀ tau ∈ Icc 0 1, A tau = 0 ∧ u tau = 0)) ∧
      IsWeakCenterManifoldTrajectory 1 (-1) 1 1 0 0 0 ∧
      weakCenterManifoldBolza A_star 0 0 1 0 0 = 0 ∧
      (∀ Q : ℝ → ℝ,
        (∀ tau ∈ Icc 0 1, HasDerivAt Q (-(1 - 3 * (0 : ℝ) ^ 2) * Q tau) tau) →
        Q 1 = 0 → (∀ tau ∈ Icc 0 1, Q tau = 0) ∧ Q 1 ≠ 1 * ((0 : ℝ) - A_star 1)) ∧
      IsWeakCenterManifoldTrajectory 1 (-1) 1 1 0 A_test u_test ∧
      weakCenterManifoldBolza A_star 1 0 1 A_test u_test = 121 / 420 ∧
      weakCenterManifoldBolza A_star 1 0 1 0 0 = 1 / 2 ∧
      weakCenterManifoldBolza A_star 1 0 1 A_test u_test <
        weakCenterManifoldBolza A_star 1 0 1 0 0 := by
  intro A_star A_test u_test
  have hzero_traj : IsWeakCenterManifoldTrajectory 1 (-1) 1 1 0 0 0 :=
    ⟨rfl, continuousOn_const, fun tau _ ↦
      ((hasDerivAt_const tau (0 : ℝ)).hasDerivWithinAt).congr_deriv (by simp)⟩
  have hzero_cost0 : weakCenterManifoldBolza A_star 0 0 1 0 0 = 0 := by
    simp [weakCenterManifoldBolza_apply]
  have htest_traj : IsWeakCenterManifoldTrajectory 1 (-1) 1 1 0 A_test u_test := by
    refine ⟨rfl, continuousOn_id, fun tau _ ↦ ?_⟩
    refine ((hasDerivAt_id tau).hasDerivWithinAt).congr_deriv ?_
    simp only [A_test, u_test, Real.sqrt_one]
    ring
  have htest_cost : weakCenterManifoldBolza A_star 1 0 1 A_test u_test = 121 / 420 := by
    rw [weakCenterManifoldBolza_apply]
    have hterm : (1 / 2 : ℝ) * (A_test 1 - A_star 1) ^ 2 = 0 := by simp [A_test, A_star]
    have hint_eq : ∫ tau in (0 : ℝ)..1, (0 * (A_test tau - A_star tau) ^ 2 + u_test tau ^ 2) =
        ∫ tau in (0 : ℝ)..1, ((1 : ℝ) - 2 * tau + tau ^ 2 + 2 * tau ^ 3 - 2 * tau ^ 4 + tau ^ 6)
        := by
      refine intervalIntegral.integral_congr fun tau _ ↦ ?_
      dsimp only [A_test, u_test]
      ring
    have hpow : ∀ k : ℕ, (∫ x in (0 : ℝ)..1, x ^ k) = ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      rw [integral_pow]; norm_num
    have hp1 : (∫ x in (0 : ℝ)..1, x) = ((1 : ℝ) + 1)⁻¹ := by simpa using hpow 1
    rw [hterm, add_zero, hint_eq]
    have hint_split :
        (∫ tau in (0 : ℝ)..1, ((1 : ℝ) - 2 * tau + tau ^ 2 + 2 * tau ^ 3 - 2 * tau ^ 4 + tau ^ 6))
          = (∫ tau in (0 : ℝ)..1, (1 : ℝ)) - 2 * (∫ tau in (0 : ℝ)..1, tau) +
            (∫ tau in (0 : ℝ)..1, tau ^ 2) + 2 * (∫ tau in (0 : ℝ)..1, tau ^ 3) -
            2 * (∫ tau in (0 : ℝ)..1, tau ^ 4) + (∫ tau in (0 : ℝ)..1, tau ^ 6) := by
      have hi : ∀ k : ℕ, IntervalIntegrable (fun x : ℝ ↦ x ^ k) volume 0 1 := fun k ↦
        (continuous_pow k).intervalIntegrable 0 1
      have h0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
        (continuous_const).intervalIntegrable 0 1
      have h1 : IntervalIntegrable (fun tau : ℝ ↦ 2 * tau) volume 0 1 :=
        ((continuous_id).const_mul (2 : ℝ)).intervalIntegrable 0 1
      have h2 := hi 2
      have h3 : IntervalIntegrable (fun tau : ℝ ↦ 2 * tau ^ 3) volume 0 1 :=
        ((continuous_pow 3).const_mul (2 : ℝ)).intervalIntegrable 0 1
      have h4 : IntervalIntegrable (fun tau : ℝ ↦ 2 * tau ^ 4) volume 0 1 :=
        ((continuous_pow 4).const_mul (2 : ℝ)).intervalIntegrable 0 1
      have h6 := hi 6
      rw [intervalIntegral.integral_add ((((h0.sub h1).add h2).add h3).sub h4) h6,
        intervalIntegral.integral_sub (((h0.sub h1).add h2).add h3) h4,
        intervalIntegral.integral_add ((h0.sub h1).add h2) h3,
        intervalIntegral.integral_add (h0.sub h1) h2,
        intervalIntegral.integral_sub h0 h1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hint_split, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      hp1, hpow 2, hpow 3, hpow 4, hpow 6]
    norm_num
  have hzero_cost1 : weakCenterManifoldBolza A_star 1 0 1 0 0 = 1 / 2 := by
    simp [weakCenterManifoldBolza_apply, A_star]
  refine ⟨fun A u htr hu_cont ↦ ?_, hzero_traj, hzero_cost0, fun Q hQd hQ1 ↦ ?_, htest_traj,
      htest_cost, hzero_cost1, by rw [htest_cost, hzero_cost1]; norm_num⟩
  · have hJ_eq : weakCenterManifoldBolza A_star 0 0 1 A u =
        (1 / 2 : ℝ) * ∫ tau in (0 : ℝ)..1, u tau ^ 2 := by
      simp [weakCenterManifoldBolza_apply]
    have hnn : 0 ≤ weakCenterManifoldBolza A_star 0 0 1 A u := by
      rw [hJ_eq]
      exact mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _)
    refine ⟨hnn, ⟨fun hJ0 ↦ ?_, fun hall ↦ ?_⟩⟩
    · rw [hJ_eq, mul_eq_zero] at hJ0
      have hint0 : ∫ tau in (0 : ℝ)..1, u tau ^ 2 = 0 := hJ0.resolve_left (by norm_num)
      have hu_sq0 := continuousOn_eq_zero_of_intervalIntegral_eq_zero zero_lt_one
        (hu_cont.pow 2) (fun t _ ↦ sq_nonneg _) hint0
      have hu0 : ∀ tau ∈ Icc (0 : ℝ) 1, u tau = 0 := fun tau htau ↦
        sq_eq_zero_iff.mp (hu_sq0 tau htau)
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn htr.2.1
      have hA_ode : ∀ tau ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt A (A tau - A tau ^ 3) (Icc 0 1) tau := fun tau htau ↦ by
        have hd := htr.2.2 tau htau
        rw [hu0 tau htau] at hd
        exact hd.congr_deriv (by ring)
      have hA_bnd : ∀ tau ∈ Icc (0 : ℝ) 1, ‖A tau - A tau ^ 3‖ ≤ (1 + M ^ 2) * ‖A tau‖ :=
        fun tau htau ↦ by
          have hMt : |A tau| ≤ M := by simpa using hM tau htau
          have hMnn : 0 ≤ M := (abs_nonneg _).trans hMt
          calc ‖A tau - A tau ^ 3‖ = |A tau| * |1 - A tau ^ 2| := by
                rw [Real.norm_eq_abs, ← abs_mul, show A tau * (1 - A tau ^ 2) = A tau - A tau ^ 3
                  by ring]
            _ ≤ |A tau| * (1 + |A tau| ^ 2) := by
                gcongr
                calc |1 - A tau ^ 2| ≤ |(1 : ℝ)| + |A tau ^ 2| := abs_sub _ _
                  _ = 1 + |A tau| ^ 2 := by rw [abs_one, abs_pow]
            _ ≤ |A tau| * (1 + M ^ 2) := by gcongr
            _ = (1 + M ^ 2) * ‖A tau‖ := by rw [Real.norm_eq_abs, mul_comm]
      have hA0 : ∀ tau ∈ Icc (0 : ℝ) 1, A tau = 0 := fun tau htau ↦
        TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hA_ode hA_bnd
          (left_mem_Icc.mpr zero_le_one) htr.1 tau htau
      exact fun tau htau ↦ ⟨hA0 tau htau, hu0 tau htau⟩
    · rw [hJ_eq]
      have heq : (∫ tau in (0 : ℝ)..1, u tau ^ 2) = ∫ tau in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun tau htau ↦ by
          rw [uIcc_of_le zero_le_one] at htau
          rw [(hall tau htau).2]; norm_num
      rw [heq]; simp
  · have hQ_bnd : ∀ tau ∈ Icc (0 : ℝ) 1, ‖-(1 - 3 * (0 : ℝ) ^ 2) * Q tau‖ ≤ 1 * ‖Q tau‖ :=
      fun tau _ ↦ by
        simp [Real.norm_eq_abs]
    have hQ0 : ∀ tau ∈ Icc (0 : ℝ) 1, Q tau = 0 := fun tau htau ↦
      TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
        (fun s hs ↦ (hQd s hs).hasDerivWithinAt) hQ_bnd (right_mem_Icc.mpr zero_le_one) hQ1 tau htau
    exact ⟨hQ0, by rw [hQ1]; norm_num [A_star]⟩

end CenterManifoldBolza

end Papers.arxiv_2607_16188
