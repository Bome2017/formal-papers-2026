module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Jha, Ali Jaffri, Frank Fabozzi,
   "Credit Capacity and the Propagation of Funding Shocks: Evidence from U.S. and Brazilian
   Financial Intermediaries", arXiv:2606.11566 (v1), https://arxiv.org/abs/2606.11566v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11566.StaticEquilibrium
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Dynamic Optimization, Envelope Shadow Value, and Forward Representation

This module formalizes the intermediary's dynamic optimization problem, capital accumulation law,
capacity law of motion, dynamic envelope theorem, multi-period forward shadow-value expansion,
and Proposition 1 from Section 3.4–3.5 and Appendix A.4–A.5 of Jha, Jaffri, and Fabozzi
(`arXiv:2606.11566v1`), under standard Lean axioms.

## Main declarations

- `capitalNext`: law of motion for intermediary equity capital `K_{t+1}` (`eq:K_law`).
- `bellmanObjective`, `bellmanValue`: Bellman objective `Π(L) + β E_t[V(s')]` and maximized
  Bellman value `Π*(s) + β E_t[V(s')]` (`eq:bellman`, Appendix A.4).
- `equilibriumLending_bellman_unique_max`, `isGreatest_bellmanObjective_Icc`: unique global
  optimality of `L* = min {L^U, D + λ BL}` in the Bellman problem (`eq:bellman`).
- `aggregateCapacityTarget`, `capacityTransition`: aggregate capacity target `\bar{λ}_t` and
  capacity law of motion `λ_{t+1} = ρ λ_t + (1 - ρ)[\bar{λ}_t + ψ k_t] + σ_λ ξ_t` (`eq:lom`).
- `hasDerivAt_bellman_envelope_slack`, `hasDerivAt_bellman_envelope_binding`,
  `hasDerivAt_bellman_condExp_envelope_slack`, `hasDerivAt_bellman_condExp_envelope_binding`:
  dynamic envelope condition `∂V/∂λ = μ* BL + β ρ E_t[p_{t+1}]` across slack and binding
  regimes (`eq:shadow`, Appendix A.5).
- `dynamicShadowValue_unroll`, `dynamicShadowValue_hasSum`, `dynamicShadowValue_tsum`: finite-
  and infinite-horizon forward representations `p_t = ∑_{h=0}^∞ (β ρ)^h E_t[μ*_{t+h} BL_{t+h}]`
  via the tower property of conditional expectation (`eq:shadow_forward`).
- `dynamicShadowValue_ge_static`, `dynamicShadowValue_gt_static`: Proposition 1 (`prop:shadow`),
  showing `p_t ≥ μ*_t BL_t` a.e. and strict excess `p_t > μ*_t BL_t` a.e. when `β > 0`, `ρ > 0`,
  and future binding expectation is strictly positive.

## Source correspondence

- `eq:K_law`, `eq:bellman`, `eq:shadow`, `eq:shadow_forward`, `eq:lom` (Section 3.4–3.5)
- `prop:shadow` (Appendix A.5)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_11566

open Filter MeasureTheory ProbabilityTheory Topology

/-! ### 1. Capital Accumulation and Bellman Optimality -/

/-- Next-period equity capital `K_{t+1} = (1 - δ_K) K_t + Π*_t - F` (`eq:K_law`). -/
@[expose] def capitalNext (δK F K piStar : ℝ) : ℝ :=
  (1 - δK) * K + piStar - F

theorem capitalNext_def (δK F K piStar : ℝ) :
    capitalNext δK F K piStar = (1 - δK) * K + piStar - F := rfl

/-- Evaluated at the constrained static optimum `Π*(λ)`, next-period capital equals
`(1 - δ_K) K + Π(L*) - F` (`eq:K_law`). -/
theorem capitalNext_maximizedStaticProfit (δK F K A χ φ ζ Z ω D BL lam : ℝ) :
    capitalNext δK F K (maximizedStaticProfit A χ φ ζ Z ω D BL lam) =
      (1 - δK) * K +
        periodProfit (profitLinearCoeff A ζ Z χ ω) (profitQuadCoeff χ φ)
          (equilibriumLending A χ φ ζ Z ω D lam BL) - F := by
  rw [capitalNext_def, maximizedStaticProfit_def]

/-- Bellman objective `Π(L) + β E_t[V(s')]` as a function of current lending `L` (`eq:bellman`). -/
@[expose] noncomputable def bellmanObjective (a b β L contVal : ℝ) : ℝ :=
  periodProfit a b L + β * contVal

theorem bellmanObjective_def (a b β L contVal : ℝ) :
    bellmanObjective a b β L contVal = periodProfit a b L + β * contVal := rfl

/-- Bellman value `V(s) = Π*(λ) + β E_t[V(s')]` at the optimal lending choice (`eq:bellman`). -/
@[expose] noncomputable def bellmanValue (A χ φ ζ Z ω D BL lam β contVal : ℝ) : ℝ :=
  maximizedStaticProfit A χ φ ζ Z ω D BL lam + β * contVal

theorem bellmanValue_def (A χ φ ζ Z ω D BL lam β contVal : ℝ) :
    bellmanValue A χ φ ζ Z ω D BL lam β contVal =
      maximizedStaticProfit A χ φ ζ Z ω D BL lam + β * contVal := rfl

/-- Evaluating the Bellman objective at `L* = min {L^U, D + λ BL}` yields `bellmanValue`. -/
theorem bellmanObjective_equilibriumLending_eq (A χ φ ζ Z ω D BL lam β contVal : ℝ) :
    bellmanObjective (profitLinearCoeff A ζ Z χ ω) (profitQuadCoeff χ φ) β
        (equilibriumLending A χ φ ζ Z ω D lam BL) contVal =
      bellmanValue A χ φ ζ Z ω D BL lam β contVal := by
  rw [bellmanObjective_def, bellmanValue_def, maximizedStaticProfit_def]

/-- Quadratic Bellman value gap: for every capacity-feasible lending choice `L ≤ D + λ BL`,
`V(s) - (Π(L) + β contVal) ≥ (b / 2) (L* - L)^2 ≥ 0` (`eq:bellman`, Appendix A.3). -/
theorem equilibriumLending_bellman_unique_max {A χ φ ζ Z ω D BL lam β contVal L : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ) (hL : L ≤ capacityBound D lam BL) :
    (profitQuadCoeff χ φ / 2) * (equilibriumLending A χ φ ζ Z ω D lam BL - L) ^ 2 ≤
      bellmanValue A χ φ ζ Z ω D BL lam β contVal -
        bellmanObjective (profitLinearCoeff A ζ Z χ ω) (profitQuadCoeff χ φ) β L contVal := by
  rw [bellmanValue_def, bellmanObjective_def, maximizedStaticProfit_def]
  have hgap := equilibriumLending_unique_global_max (A := A) (χ := χ) (φ := φ)
    (ζ := ζ) (Z := Z) (ω := ω) (D := D) (lam := lam) (BL := BL) hχ hφ hL
  linarith

/-- For every feasible lending choice `L ≤ D + λ BL`, the Bellman objective does not exceed
`bellmanValue` (`eq:bellman`). -/
theorem bellmanObjective_le_bellmanValue {A χ φ ζ Z ω D BL lam β contVal L : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ) (hL : L ≤ capacityBound D lam BL) :
    bellmanObjective (profitLinearCoeff A ζ Z χ ω) (profitQuadCoeff χ φ) β L contVal ≤
      bellmanValue A χ φ ζ Z ω D BL lam β contVal := by
  have hgap := equilibriumLending_bellman_unique_max (A := A) (χ := χ) (φ := φ)
    (ζ := ζ) (Z := Z) (ω := ω) (D := D) (BL := BL) (lam := lam) (β := β)
    (contVal := contVal) hχ hφ hL
  have hb : 0 < profitQuadCoeff χ φ := profitQuadCoeff_pos hχ hφ
  have hsq : 0 ≤ (profitQuadCoeff χ φ / 2) *
      (equilibriumLending A χ φ ζ Z ω D lam BL - L) ^ 2 := by positivity
  linarith

/-- `bellmanValue` is the exact supremum (`IsGreatest`) of the Bellman objective over the
feasible interval `0 ≤ L ≤ D + λ BL` whenever `0 ≤ L^U` and `0 ≤ D + λ BL` (`eq:bellman`). -/
theorem isGreatest_bellmanObjective_Icc {A χ φ ζ Z ω D BL lam β contVal : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ)
    (hLU : 0 ≤ unconstrainedLending A χ φ ζ Z ω)
    (hCap : 0 ≤ capacityBound D lam BL) :
    IsGreatest
      ((fun L ↦ bellmanObjective (profitLinearCoeff A ζ Z χ ω)
        (profitQuadCoeff χ φ) β L contVal) '' Set.Icc 0 (capacityBound D lam BL))
      (bellmanValue A χ φ ζ Z ω D BL lam β contVal) := by
  refine ⟨⟨equilibriumLending A χ φ ζ Z ω D lam BL, ?_,
      bellmanObjective_equilibriumLending_eq A χ φ ζ Z ω D BL lam β contVal⟩, ?_⟩
  · rw [equilibriumLending_def]
    exact ⟨le_min hLU hCap, min_le_right _ _⟩
  · rintro _ ⟨L, hL, rfl⟩
    exact bellmanObjective_le_bellmanValue hχ hφ hL.2

/-! ### 2. Capacity Law of Motion and Dynamic Envelope Theorem (`eq:lom`, `eq:shadow`) -/

/-- Aggregate capacity target `\bar{λ}_t = \bar{λ} + α_λ C_t + γ_Ξ Ξ_t` (`eq:lom`). -/
@[expose] def aggregateCapacityTarget (lamBar αlam γΞ C Ξ : ℝ) : ℝ :=
  lamBar + αlam * C + γΞ * Ξ

theorem aggregateCapacityTarget_def (lamBar αlam γΞ C Ξ : ℝ) :
    aggregateCapacityTarget lamBar αlam γΞ C Ξ = lamBar + αlam * C + γΞ * Ξ := rfl

/-- Next-period lending capacity `λ_{t+1} = ρ λ_t + (1 - ρ)[\bar{λ}_t + ψ k_t] + σ_λ ξ_t`
(`eq:lom`). -/
@[expose] def capacityTransition (ρ target ψ k σlam ξ lam : ℝ) : ℝ :=
  ρ * lam + (1 - ρ) * (target + ψ * k) + σlam * ξ

theorem capacityTransition_def (ρ target ψ k σlam ξ lam : ℝ) :
    capacityTransition ρ target ψ k σlam ξ lam =
      ρ * lam + (1 - ρ) * (target + ψ * k) + σlam * ξ := rfl

/-- Next-period capacity `λ_{t+1}` has derivative `ρ` with respect to current capacity `λ_t`
(`eq:lom`, Appendix A.5). -/
theorem hasDerivAt_capacityTransition (ρ target ψ k σlam ξ lam : ℝ) :
    HasDerivAt (capacityTransition ρ target ψ k σlam ξ) ρ lam := by
  have hfn : capacityTransition ρ target ψ k σlam ξ =
      fun x ↦ ρ * x + (1 - ρ) * (target + ψ * k) + σlam * ξ :=
    funext (capacityTransition_def ρ target ψ k σlam ξ)
  rw [hfn]
  have hd : HasDerivAt (fun x ↦ ρ * x + (1 - ρ) * (target + ψ * k) + σlam * ξ)
      (ρ * 1 + 0 + 0) lam :=
    ((HasDerivAt.const_mul ρ (hasDerivAt_id lam)).fun_add
      (hasDerivAt_const lam ((1 - ρ) * (target + ψ * k)))).fun_add
      (hasDerivAt_const lam (σlam * ξ))
  exact hd.congr_deriv (by ring)

/-- Dynamic envelope theorem in the slack regime (`L^U < D + λ BL`, Appendix A.5):
`∂/∂λ [Π*(λ) + β W(λ_{t+1}(λ))] = μ* BL + β ρ W'(λ_{t+1}(λ))`. -/
theorem hasDerivAt_bellman_envelope_slack {A χ φ ζ Z ω D BL β ρ target ψ k σlam ξ lam dW : ℝ}
    {W : ℝ → ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ)
    (hsl : unconstrainedLending A χ φ ζ Z ω < capacityBound D lam BL)
    (hW : HasDerivAt W dW (capacityTransition ρ target ψ k σlam ξ lam)) :
    HasDerivAt
      (fun x ↦ maximizedStaticProfit A χ φ ζ Z ω D BL x +
        β * W (capacityTransition ρ target ψ k σlam ξ x))
      (shadowMultiplier A χ φ ζ Z ω D lam BL * BL + β * ρ * dW) lam := by
  have hstat := hasDerivAt_maximizedStaticProfit_slack hχ hφ hsl
  have hcomp : HasDerivAt (fun x ↦ W (capacityTransition ρ target ψ k σlam ξ x)) (ρ * dW) lam := by
    have hc :=
      HasDerivAt.scomp (hg := hW) lam (hasDerivAt_capacityTransition ρ target ψ k σlam ξ lam)
    exact hc.congr_deriv (by rw [smul_eq_mul])
  have hcont : HasDerivAt (fun x ↦ β * W (capacityTransition ρ target ψ k σlam ξ x))
      (β * (ρ * dW)) lam :=
    HasDerivAt.const_mul β hcomp
  exact (hstat.fun_add hcont).congr_deriv (by ring)

/-- Dynamic envelope theorem in the binding regime (`D + λ BL < L^U`, Appendix A.5):
`∂/∂λ [Π*(λ) + β W(λ_{t+1}(λ))] = μ* BL + β ρ W'(λ_{t+1}(λ))`. -/
theorem hasDerivAt_bellman_envelope_binding
    {A χ φ ζ Z ω D BL β ρ target ψ k σlam ξ lam dW : ℝ} {W : ℝ → ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ)
    (hbd : capacityBound D lam BL < unconstrainedLending A χ φ ζ Z ω)
    (hW : HasDerivAt W dW (capacityTransition ρ target ψ k σlam ξ lam)) :
    HasDerivAt
      (fun x ↦ maximizedStaticProfit A χ φ ζ Z ω D BL x +
        β * W (capacityTransition ρ target ψ k σlam ξ x))
      (shadowMultiplier A χ φ ζ Z ω D lam BL * BL + β * ρ * dW) lam := by
  have hstat := hasDerivAt_maximizedStaticProfit_binding hχ hφ hbd
  have hcomp : HasDerivAt (fun x ↦ W (capacityTransition ρ target ψ k σlam ξ x)) (ρ * dW) lam := by
    have hc :=
      HasDerivAt.scomp (hg := hW) lam (hasDerivAt_capacityTransition ρ target ψ k σlam ξ lam)
    exact hc.congr_deriv (by rw [smul_eq_mul])
  have hcont : HasDerivAt (fun x ↦ β * W (capacityTransition ρ target ψ k σlam ξ x))
      (β * (ρ * dW)) lam :=
    HasDerivAt.const_mul β hcomp
  exact (hstat.fun_add hcont).congr_deriv (by ring)

/-- Conditional-expectation dynamic envelope condition in the slack regime (`eq:shadow`,
Appendix A.5): when `∂/∂λ E_t[V_{t+1}(λ_{t+1}(λ))] = ρ E_t[p_{t+1}]`, the marginal value of
capacity is `p_t = μ*_t BL_t + β ρ E_t[p_{t+1}]`. -/
theorem hasDerivAt_bellman_condExp_envelope_slack {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {m : MeasurableSpace Ω}
    {A χ φ ζ Z ω D BL β ρ target ψ k σlam lam : ℝ}
    {ξ : Ω → ℝ} {V_next : Ω → ℝ → ℝ} {pNext : Ω → ℝ} {ω₀ : Ω}
    (hχ : 0 < χ) (hφ : 0 < φ)
    (hsl : unconstrainedLending A χ φ ζ Z ω < capacityBound D lam BL)
    (hcont : HasDerivAt
      (fun x ↦ (P[fun ω' ↦ V_next ω' (capacityTransition ρ target ψ k σlam (ξ ω') x) | m]) ω₀)
      (ρ * (P[pNext | m]) ω₀) lam) :
    HasDerivAt
      (fun x ↦ maximizedStaticProfit A χ φ ζ Z ω D BL x +
        β * (P[fun ω' ↦ V_next ω' (capacityTransition ρ target ψ k σlam (ξ ω') x) | m]) ω₀)
      (shadowMultiplier A χ φ ζ Z ω D lam BL * BL + β * ρ * (P[pNext | m]) ω₀) lam := by
  have hstat := hasDerivAt_maximizedStaticProfit_slack hχ hφ hsl
  exact (hstat.fun_add (HasDerivAt.const_mul β hcont)).congr_deriv (by ring)

/-- Conditional-expectation dynamic envelope condition in the binding regime (`eq:shadow`,
Appendix A.5): when `∂/∂λ E_t[V_{t+1}(λ_{t+1}(λ))] = ρ E_t[p_{t+1}]`, the marginal value of
capacity is `p_t = μ*_t BL_t + β ρ E_t[p_{t+1}]`. -/
theorem hasDerivAt_bellman_condExp_envelope_binding {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {m : MeasurableSpace Ω}
    {A χ φ ζ Z ω D BL β ρ target ψ k σlam lam : ℝ}
    {ξ : Ω → ℝ} {V_next : Ω → ℝ → ℝ} {pNext : Ω → ℝ} {ω₀ : Ω}
    (hχ : 0 < χ) (hφ : 0 < φ)
    (hbd : capacityBound D lam BL < unconstrainedLending A χ φ ζ Z ω)
    (hcont : HasDerivAt
      (fun x ↦ (P[fun ω' ↦ V_next ω' (capacityTransition ρ target ψ k σlam (ξ ω') x) | m]) ω₀)
      (ρ * (P[pNext | m]) ω₀) lam) :
    HasDerivAt
      (fun x ↦ maximizedStaticProfit A χ φ ζ Z ω D BL x +
        β * (P[fun ω' ↦ V_next ω' (capacityTransition ρ target ψ k σlam (ξ ω') x) | m]) ω₀)
      (shadowMultiplier A χ φ ζ Z ω D lam BL * BL + β * ρ * (P[pNext | m]) ω₀) lam := by
  have hstat := hasDerivAt_maximizedStaticProfit_binding hχ hφ hbd
  exact (hstat.fun_add (HasDerivAt.const_mul β hcont)).congr_deriv (by ring)

/-! ### 3. Multi-Period Unrolling and Infinite-Horizon Forward Series (`eq:shadow_forward`) -/

/-- One-step tower-property conditioning of the Euler recursion `eq:shadow`:
`E_t[p_{t+H}] =ᵐ[P] E_t[μ*_{t+H} BL_{t+H}] + (β ρ) E_t[p_{t+H+1}]`. -/
private theorem condExp_dynamicShadowValue_step {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    (hm : ∀ s, ℱ s ≤ m₀) (hmono : Monotone ℱ)
    {β ρ : ℝ} {μBL p : ℕ → Ω → ℝ}
    (hμBL_int : ∀ s, Integrable (μBL s) P)
    (hp_rec : ∀ s, p s =ᵐ[P] fun ω ↦ μBL s ω + (β * ρ) * P[p (s + 1) | ℱ s] ω)
    (t H : ℕ) :
    P[p (t + H) | ℱ t] =ᵐ[P] fun ω ↦
      P[μBL (t + H) | ℱ t] ω + (β * ρ) * P[p (t + H + 1) | ℱ t] ω := by
  have hrec : p (t + H) =ᵐ[P] μBL (t + H) + (β * ρ) • P[p (t + H + 1) | ℱ (t + H)] :=
    hp_rec (t + H)
  have hce1 : P[p (t + H) | ℱ t] =ᵐ[P]
      P[μBL (t + H) + (β * ρ) • P[p (t + H + 1) | ℱ (t + H)] | ℱ t] :=
    condExp_congr_ae hrec
  have hce2 : P[μBL (t + H) + (β * ρ) • P[p (t + H + 1) | ℱ (t + H)] | ℱ t] =ᵐ[P]
      P[μBL (t + H) | ℱ t] + P[(β * ρ) • P[p (t + H + 1) | ℱ (t + H)] | ℱ t] :=
    condExp_add (hμBL_int (t + H)) (integrable_condExp.smul (β * ρ)) (ℱ t)
  have hce3 : P[(β * ρ) • P[p (t + H + 1) | ℱ (t + H)] | ℱ t] =ᵐ[P]
      (β * ρ) • P[P[p (t + H + 1) | ℱ (t + H)] | ℱ t] :=
    condExp_smul (β * ρ) (P[p (t + H + 1) | ℱ (t + H)]) (ℱ t)
  have hce4 : P[P[p (t + H + 1) | ℱ (t + H)] | ℱ t] =ᵐ[P] P[p (t + H + 1) | ℱ t] :=
    condExp_condExp_of_le (hmono (Nat.le_add_right t H)) (hm (t + H))
  filter_upwards [hce1, hce2, hce3, hce4] with ω h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

/-- Finite-horizon forward unrolling of the dynamic shadow value (`eq:shadow`, `eq:shadow_forward`):
for every horizon `H : ℕ`,
`p_t = ∑_{h=0}^{H-1} (β ρ)^h E_t[μ*_{t+h} BL_{t+h}] + (β ρ)^H E_t[p_{t+H}]` almost surely. -/
theorem dynamicShadowValue_unroll {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    (hm : ∀ s, ℱ s ≤ m₀) (hmono : Monotone ℱ)
    {β ρ : ℝ} {μBL p : ℕ → Ω → ℝ}
    (hμBL_int : ∀ s, Integrable (μBL s) P)
    (hp_meas : ∀ s, StronglyMeasurable[ℱ s] (p s))
    (hp_int : ∀ s, Integrable (p s) P)
    (hp_rec : ∀ s, p s =ᵐ[P] fun ω ↦ μBL s ω + (β * ρ) * P[p (s + 1) | ℱ s] ω)
    (t H : ℕ) :
    p t =ᵐ[P] fun ω ↦
      (∑ h ∈ Finset.range H, (β * ρ) ^ h * P[μBL (t + h) | ℱ t] ω) +
        (β * ρ) ^ H * P[p (t + H) | ℱ t] ω := by
  induction H with
  | zero =>
    have h0 : P[p t | ℱ t] = p t :=
      condExp_of_stronglyMeasurable (hm t) (hp_meas t) (hp_int t)
    filter_upwards with ω
    simp [h0]
  | succ H ih =>
    have hstep := condExp_dynamicShadowValue_step hm hmono hμBL_int hp_rec t H
    filter_upwards [ih, hstep] with ω h1 h2
    rw [h1, h2, Finset.sum_range_succ, pow_succ, Nat.add_assoc t H 1]
    ring

/-- Almost-everywhere absolute summability from summable `L^1` norms. -/
private theorem ae_summable_norm_of_summable_integral_norm {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {F : ℕ → Ω → ℝ}
    (hF_int : ∀ n, Integrable (F n) P)
    (hF_sum : Summable fun n ↦ ∫ ω, ‖F n ω‖ ∂P) :
    ∀ᵐ ω ∂P, Summable fun n ↦ ‖F n ω‖ := by
  have htsum_ne_top : ∑' n, ∫⁻ ω, ‖F n ω‖ₑ ∂P ≠ ⊤ := by
    have hconv : ∀ n, ∫⁻ ω, ‖F n ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, ‖F n ω‖ ∂P) := by
      intro n
      rw [ofReal_integral_eq_lintegral_ofReal (hF_int n).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      simp_rw [ofReal_norm]
    have hfun : (fun n ↦ ∫⁻ ω, ‖F n ω‖ₑ ∂P) =
        fun n ↦ ENNReal.ofNNReal ⟨∫ ω, ‖F n ω‖ ∂P, integral_nonneg fun _ ↦ norm_nonneg _⟩ :=
      funext fun n ↦ (hconv n).trans (ENNReal.ofReal_eq_coe_nnreal _)
    rw [hfun]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.mp hF_sum)
  have hae : ∀ n, AEMeasurable (fun ω ↦ ‖F n ω‖ₑ) P := fun n ↦
    (hF_int n).aemeasurable.eNorm
  have hlint : ∫⁻ ω, ∑' n, ‖F n ω‖ₑ ∂P ≠ ⊤ := by
    rw [lintegral_tsum hae]
    exact htsum_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hae) hlint] with ω hlt
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hlt.ne)

/-- Infinite-horizon forward series convergence for the dynamic shadow value (`eq:shadow_forward`):
under `|β ρ| < 1` and uniform `L^1` boundedness `sup_H E[|p_{t+H}|] ≤ C`, the discounted
expected future binding shadow costs `(β ρ)^h E_t[μ*_{t+h} BL_{t+h}]` sum to `p_t` a.s. -/
theorem dynamicShadowValue_hasSum {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    (hm : ∀ s, ℱ s ≤ m₀) (hmono : Monotone ℱ)
    {β ρ : ℝ} (hβρ : |β * ρ| < 1)
    {μBL p : ℕ → Ω → ℝ}
    (hμBL_int : ∀ s, Integrable (μBL s) P)
    (hp_meas : ∀ s, StronglyMeasurable[ℱ s] (p s))
    (hp_int : ∀ s, Integrable (p s) P)
    (hp_rec : ∀ s, p s =ᵐ[P] fun ω ↦ μBL s ω + (β * ρ) * P[p (s + 1) | ℱ s] ω)
    (t : ℕ) (hbdd : ∃ C : ℝ, ∀ H : ℕ, ∫ ω, |p (t + H) ω| ∂P ≤ C) :
    ∀ᵐ ω ∂P, HasSum (fun h : ℕ ↦ (β * ρ) ^ h * P[μBL (t + h) | ℱ t] ω) (p t ω) := by
  rcases hbdd with ⟨C, hC⟩
  have hgeom : Summable fun h : ℕ ↦ |β * ρ| ^ h :=
    (hasSum_geometric_of_lt_one (abs_nonneg _) hβρ).summable
  have hrem_int : ∀ H : ℕ, Integrable (fun ω ↦ (β * ρ) ^ H * P[p (t + H) | ℱ t] ω) P :=
    fun H ↦ integrable_condExp.const_mul ((β * ρ) ^ H)
  have hrem_sum : Summable fun H : ℕ ↦ ∫ ω, ‖(β * ρ) ^ H * P[p (t + H) | ℱ t] ω‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun H ↦ ?_) (hgeom.mul_right C)
    calc
      ∫ ω, ‖(β * ρ) ^ H * P[p (t + H) | ℱ t] ω‖ ∂P
        = ∫ ω, |β * ρ| ^ H * ‖P[p (t + H) | ℱ t] ω‖ ∂P := by
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            dsimp only
            rw [norm_mul, Real.norm_eq_abs, abs_pow]
      _ = |β * ρ| ^ H * ∫ ω, ‖P[p (t + H) | ℱ t] ω‖ ∂P := integral_const_mul _ _
      _ ≤ |β * ρ| ^ H * ∫ ω, ‖p (t + H) ω‖ ∂P :=
            mul_le_mul_of_nonneg_left (integral_norm_condExp_le _) (pow_nonneg (abs_nonneg _) H)
      _ = |β * ρ| ^ H * ∫ ω, |p (t + H) ω| ∂P := by simp_rw [Real.norm_eq_abs]
      _ ≤ |β * ρ| ^ H * C := mul_le_mul_of_nonneg_left (hC H) (pow_nonneg (abs_nonneg _) H)
  have hrem_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun H : ℕ ↦ (β * ρ) ^ H * P[p (t + H) | ℱ t] ω) atTop (nhds 0) := by
    filter_upwards [ae_summable_norm_of_summable_integral_norm hrem_int hrem_sum] with ω hs
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hs.tendsto_atTop_zero
  have hterm_int : ∀ h : ℕ, Integrable (fun ω ↦ (β * ρ) ^ h * P[μBL (t + h) | ℱ t] ω) P :=
    fun h ↦ integrable_condExp.const_mul ((β * ρ) ^ h)
  have hμBL_bdd : ∀ h : ℕ, ∫ ω, |μBL (t + h) ω| ∂P ≤ (1 + |β * ρ|) * C := by
    intro h
    have hdiff : μBL (t + h) =ᵐ[P] fun ω ↦
        p (t + h) ω - (β * ρ) * P[p (t + h + 1) | ℱ (t + h)] ω := by
      filter_upwards [hp_rec (t + h)] with ω hω
      linarith
    have hle_pt : ∀ᵐ ω ∂P, |μBL (t + h) ω| ≤
        |p (t + h) ω| + |β * ρ| * ‖P[p (t + h + 1) | ℱ (t + h)] ω‖ := by
      filter_upwards [hdiff] with ω hω
      rw [hω, Real.norm_eq_abs]
      calc
        |p (t + h) ω - (β * ρ) * P[p (t + h + 1) | ℱ (t + h)] ω|
          ≤ |p (t + h) ω| + |(β * ρ) * P[p (t + h + 1) | ℱ (t + h)] ω| := abs_sub _ _
        _ = |p (t + h) ω| + |β * ρ| * |P[p (t + h + 1) | ℱ (t + h)] ω| := by rw [abs_mul]
    have hint_rhs : Integrable
        (fun ω ↦ |p (t + h) ω| + |β * ρ| * ‖P[p (t + h + 1) | ℱ (t + h)] ω‖) P :=
      (hp_int (t + h)).abs.add (integrable_condExp.norm.const_mul |β * ρ|)
    have hce_le : ∫ ω, ‖P[p (t + h + 1) | ℱ (t + h)] ω‖ ∂P ≤ ∫ ω, |p (t + (h + 1)) ω| ∂P := by
      have h1 := integral_norm_condExp_le (μ := P) (m := ℱ (t + h)) (p (t + h + 1))
      simpa [Real.norm_eq_abs, Nat.add_assoc] using h1
    calc
      ∫ ω, |μBL (t + h) ω| ∂P
        ≤ ∫ ω, (|p (t + h) ω| + |β * ρ| * ‖P[p (t + h + 1) | ℱ (t + h)] ω‖) ∂P :=
            integral_mono_ae (hμBL_int (t + h)).abs hint_rhs hle_pt
      _ = ∫ ω, |p (t + h) ω| ∂P + |β * ρ| * ∫ ω, ‖P[p (t + h + 1) | ℱ (t + h)] ω‖ ∂P := by
            rw [integral_add (hp_int (t + h)).abs (integrable_condExp.norm.const_mul _),
              integral_const_mul]
      _ ≤ ∫ ω, |p (t + h) ω| ∂P + |β * ρ| * ∫ ω, |p (t + (h + 1)) ω| ∂P :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hce_le (abs_nonneg _))
      _ ≤ C + |β * ρ| * C :=
            add_le_add (hC h) (mul_le_mul_of_nonneg_left (hC (h + 1)) (abs_nonneg _))
      _ = (1 + |β * ρ|) * C := by ring
  have hterm_sum : Summable fun h : ℕ ↦ ∫ ω, ‖(β * ρ) ^ h * P[μBL (t + h) | ℱ t] ω‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun h ↦ ?_) (hgeom.mul_right ((1 + |β * ρ|) * C))
    calc
      ∫ ω, ‖(β * ρ) ^ h * P[μBL (t + h) | ℱ t] ω‖ ∂P
        = ∫ ω, |β * ρ| ^ h * ‖P[μBL (t + h) | ℱ t] ω‖ ∂P := by
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            dsimp only
            rw [norm_mul, Real.norm_eq_abs, abs_pow]
      _ = |β * ρ| ^ h * ∫ ω, ‖P[μBL (t + h) | ℱ t] ω‖ ∂P := integral_const_mul _ _
      _ ≤ |β * ρ| ^ h * ∫ ω, ‖μBL (t + h) ω‖ ∂P :=
            mul_le_mul_of_nonneg_left (integral_norm_condExp_le _) (pow_nonneg (abs_nonneg _) h)
      _ = |β * ρ| ^ h * ∫ ω, |μBL (t + h) ω| ∂P := by simp_rw [Real.norm_eq_abs]
      _ ≤ |β * ρ| ^ h * ((1 + |β * ρ|) * C) :=
            mul_le_mul_of_nonneg_left (hμBL_bdd h) (pow_nonneg (abs_nonneg _) h)
  have hunroll_all : ∀ᵐ ω ∂P, ∀ H : ℕ,
      p t ω = (∑ h ∈ Finset.range H, (β * ρ) ^ h * P[μBL (t + h) | ℱ t] ω) +
        (β * ρ) ^ H * P[p (t + H) | ℱ t] ω :=
    ae_all_iff.mpr fun H ↦ dynamicShadowValue_unroll hm hmono hμBL_int hp_meas hp_int hp_rec t H
  filter_upwards [hunroll_all, hrem_tendsto,
    ae_summable_norm_of_summable_integral_norm hterm_int hterm_sum] with ω hunroll hrem hsum
  refine (hasSum_iff_tendsto_nat_of_summable_norm hsum).mpr ?_
  have hsub : (fun H : ℕ ↦ ∑ h ∈ Finset.range H, (β * ρ) ^ h * P[μBL (t + h) | ℱ t] ω) =
      fun H : ℕ ↦ p t ω - (β * ρ) ^ H * P[p (t + H) | ℱ t] ω := by
    ext H
    linarith [hunroll H]
  rw [hsub]
  simpa using tendsto_const_nhds.sub hrem

/-- Infinite-horizon forward `tsum` formula (`eq:shadow_forward`):
`p_t = ∑'_{h=0}^∞ (β ρ)^h E_t[μ*_{t+h} BL_{t+h}]` almost surely. -/
theorem dynamicShadowValue_tsum {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    (hm : ∀ s, ℱ s ≤ m₀) (hmono : Monotone ℱ)
    {β ρ : ℝ} (hβρ : |β * ρ| < 1)
    {μBL p : ℕ → Ω → ℝ}
    (hμBL_int : ∀ s, Integrable (μBL s) P)
    (hp_meas : ∀ s, StronglyMeasurable[ℱ s] (p s))
    (hp_int : ∀ s, Integrable (p s) P)
    (hp_rec : ∀ s, p s =ᵐ[P] fun ω ↦ μBL s ω + (β * ρ) * P[p (s + 1) | ℱ s] ω)
    (t : ℕ) (hbdd : ∃ C : ℝ, ∀ H : ℕ, ∫ ω, |p (t + H) ω| ∂P ≤ C) :
    p t =ᵐ[P] fun ω ↦ ∑' h : ℕ, (β * ρ) ^ h * P[μBL (t + h) | ℱ t] ω := by
  filter_upwards [dynamicShadowValue_hasSum hm hmono hβρ hμBL_int hp_meas hp_int hp_rec t hbdd]
    with ω hsum
  exact hsum.tsum_eq.symm

/-! ### 4. Proposition 1: Dynamic vs. Static Shadow Value (`prop:shadow`) -/

/-- Conditional-expectation form of Proposition 1 (`prop:shadow`, lower bound): when `0 ≤ β`,
`0 ≤ ρ`, `β ρ < 1`, and future `μ*_{t+h} BL_{t+h} ≥ 0` a.s., `E_t[μ*_t BL_t] ≤ p_t` a.s. -/
theorem dynamicShadowValue_ge_condExp_static {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    (hm : ∀ s, ℱ s ≤ m₀) (hmono : Monotone ℱ)
    {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hβρ : β * ρ < 1)
    {μBL p : ℕ → Ω → ℝ} (t : ℕ)
    (hμBL_int : ∀ s, Integrable (μBL s) P)
    (hμBL_nonneg : ∀ h : ℕ, 0 ≤ᵐ[P] μBL (t + h))
    (hp_meas : ∀ s, StronglyMeasurable[ℱ s] (p s))
    (hp_int : ∀ s, Integrable (p s) P)
    (hp_rec : ∀ s, p s =ᵐ[P] fun ω ↦ μBL s ω + (β * ρ) * P[p (s + 1) | ℱ s] ω)
    (hbdd : ∃ C : ℝ, ∀ H : ℕ, ∫ ω, |p (t + H) ω| ∂P ≤ C) :
    ∀ᵐ ω ∂P, P[μBL t | ℱ t] ω ≤ p t ω := by
  have habs : |β * ρ| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hβ hρ)]
    exact hβρ
  have hterm_nonneg : ∀ᵐ ω ∂P, ∀ h : ℕ, 0 ≤ (β * ρ) ^ h * P[μBL (t + h) | ℱ t] ω := by
    refine ae_all_iff.mpr fun h ↦ ?_
    filter_upwards [condExp_nonneg (m := ℱ t) (hμBL_nonneg h)] with ω hω
    exact mul_nonneg (pow_nonneg (mul_nonneg hβ hρ) h) hω
  filter_upwards [dynamicShadowValue_hasSum hm hmono habs hμBL_int hp_meas hp_int hp_rec t hbdd,
    hterm_nonneg] with ω hsum hnonneg
  have hle := le_hasSum hsum 0 (fun h _ ↦ hnonneg h)
  simpa using hle

/-- Proposition 1 (`prop:shadow`, weak inequality): when `0 ≤ β`, `0 ≤ ρ`, `β ρ < 1`, and
`μ*_{t+h} BL_{t+h} ≥ 0` a.s., the dynamic shadow value of capacity dominates the static
shadow value `μ*_t BL_t ≤ p_t` almost surely. -/
theorem dynamicShadowValue_ge_static {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    (hm : ∀ s, ℱ s ≤ m₀) (hmono : Monotone ℱ)
    {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hβρ : β * ρ < 1)
    {μBL p : ℕ → Ω → ℝ} (t : ℕ)
    (hμBL_meas : ∀ s, StronglyMeasurable[ℱ s] (μBL s))
    (hμBL_int : ∀ s, Integrable (μBL s) P)
    (hμBL_nonneg : ∀ h : ℕ, 0 ≤ᵐ[P] μBL (t + h))
    (hp_meas : ∀ s, StronglyMeasurable[ℱ s] (p s))
    (hp_int : ∀ s, Integrable (p s) P)
    (hp_rec : ∀ s, p s =ᵐ[P] fun ω ↦ μBL s ω + (β * ρ) * P[p (s + 1) | ℱ s] ω)
    (hbdd : ∃ C : ℝ, ∀ H : ℕ, ∫ ω, |p (t + H) ω| ∂P ≤ C) :
    ∀ᵐ ω ∂P, μBL t ω ≤ p t ω := by
  have h0 : P[μBL t | ℱ t] = μBL t :=
    condExp_of_stronglyMeasurable (hm t) (hμBL_meas t) (hμBL_int t)
  filter_upwards [dynamicShadowValue_ge_condExp_static hm hmono hβ hρ hβρ t
    hμBL_int hμBL_nonneg hp_meas hp_int hp_rec hbdd] with ω hω
  rwa [h0] at hω

/-- Proposition 1 (`prop:shadow`, strict inequality): whenever `β > 0`, `ρ > 0`, `β ρ < 1`, and
`μ*_{t+h} BL_{t+h} ≥ 0` a.s., the dynamic shadow value strictly exceeds the static shadow value
`μ*_t BL_t < p_t` a.s. on the event that future binding expectation `E_t[μ*_{t+h} BL_{t+h}] > 0`
for some horizon `h ≥ 1`. -/
theorem dynamicShadowValue_gt_static {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : ℕ → MeasurableSpace Ω}
    (hm : ∀ s, ℱ s ≤ m₀) (hmono : Monotone ℱ)
    {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (hβρ : β * ρ < 1)
    {μBL p : ℕ → Ω → ℝ} (t : ℕ)
    (hμBL_meas : ∀ s, StronglyMeasurable[ℱ s] (μBL s))
    (hμBL_int : ∀ s, Integrable (μBL s) P)
    (hμBL_nonneg : ∀ h : ℕ, 0 ≤ᵐ[P] μBL (t + h))
    (hp_meas : ∀ s, StronglyMeasurable[ℱ s] (p s))
    (hp_int : ∀ s, Integrable (p s) P)
    (hp_rec : ∀ s, p s =ᵐ[P] fun ω ↦ μBL s ω + (β * ρ) * P[p (s + 1) | ℱ s] ω)
    (hbdd : ∃ C : ℝ, ∀ H : ℕ, ∫ ω, |p (t + H) ω| ∂P ≤ C) :
    ∀ᵐ ω ∂P, (∃ h ≥ 1, 0 < P[μBL (t + h) | ℱ t] ω) → μBL t ω < p t ω := by
  have habs : |β * ρ| < 1 := by
    rw [abs_of_pos (mul_pos hβ hρ)]
    exact hβρ
  have h0 : P[μBL t | ℱ t] = μBL t :=
    condExp_of_stronglyMeasurable (hm t) (hμBL_meas t) (hμBL_int t)
  have hterm_nonneg : ∀ᵐ ω ∂P, ∀ h : ℕ, 0 ≤ (β * ρ) ^ h * P[μBL (t + h) | ℱ t] ω := by
    refine ae_all_iff.mpr fun h ↦ ?_
    filter_upwards [condExp_nonneg (m := ℱ t) (hμBL_nonneg h)] with ω hω
    exact mul_nonneg (pow_nonneg (mul_pos hβ hρ).le h) hω
  filter_upwards [dynamicShadowValue_hasSum hm hmono habs hμBL_int hp_meas hp_int hp_rec t hbdd,
    hterm_nonneg] with ω hsum hnonneg ⟨h, hh1, hpos⟩
  have hne : (0 : ℕ) ≠ h := by omega
  have hsub := sum_le_hasSum ({0, h} : Finset ℕ) (fun k _ ↦ hnonneg k) hsum
  rw [Finset.sum_pair hne] at hsub
  have hterm0 : (β * ρ) ^ 0 * P[μBL (t + 0) | ℱ t] ω = μBL t ω := by
    simp [h0]
  have htermh : 0 < (β * ρ) ^ h * P[μBL (t + h) | ℱ t] ω :=
    mul_pos (pow_pos (mul_pos hβ hρ) h) hpos
  linarith

end Papers.arxiv_2606_11566
