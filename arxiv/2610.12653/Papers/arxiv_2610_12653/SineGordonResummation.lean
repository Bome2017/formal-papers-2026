module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Jury Radkovski, Suriyah
   Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model", arXiv:2610.12653 (v1),
   https://arxiv.org/abs/2610.12653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.HeppCycle
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2610_12653.ConvergenceBounds
public import Papers.arxiv_2610_12653.SineGordonRenormalized
public import Papers.arxiv_2610_12653.TropicalLoop

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Resummations and `(h, α_ren)` Coordinate Formulation of Tropical Sine-Gordon QFT

Formalization of Section 3.7 (one-loop cycle resummation via `D = 2` Hepp bounds,
`h = α_ren cos(g φ)` coordinate transformation, `(h, α_ren)` loop PDE `\eqref{eq:PDEren_h}` and
boundary condition, two-loop `(h, α_ren)` expansion `\eqref{eq:GammaLoopExpansion}` with
`O(g^4)` residual bound, leading-logarithm resummation `(h / g^2) (1 + h)^{g^2 / 2}`, and exact
order-`α_ren^2` resummation `\eqref{eq:alpha2_ren}`) of Borinsky, Radkovski, and Rajalingam
Kannagi, "Tropical QFT and the sine-Gordon model" (`arXiv:2610.12653v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2610_12653

open Filter Set Topology

/-! ### Section 4 (§3.7): Resummations of the Perturbative Expansion -/

/-- Exact `D = 2` Hepp bound `(Graph.cyclicMultigraph r).heppBoundEval 2 = r / (r - 1)` for
`r ≥ 2`. -/
theorem heppBoundEval_cyclicMultigraph_two (r : ℕ) [NeZero r] (hr : 2 ≤ r) :
    (Graph.cyclicMultigraph r).heppBoundEval 2 = (r : ℝ) / ((r : ℝ) - 1) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hne : (2 : ℝ) ≠ 2 * (r : ℝ) := by linarith
  rw [heppBoundEval_cycle r hne]
  norm_num

/-- One-loop cycle `HasSum` identity for `|α_ren| < 1`
(`\eqref{eq:Gamma2_oneloop_cycle_corrected}`). -/
theorem hasSum_oneLoop_cycle_series {α_ren : ℝ} (hα : |α_ren| < 1) :
    HasSum (fun r : ℕ ↦ (Graph.cyclicMultigraph (r + 2)).heppBoundEval 2 * (-α_ren) ^ (r + 1))
      (-(Real.log (1 + α_ren) + α_ren / (1 + α_ren))) := by
  have hneg : |-α_ren| < 1 := by simpa [abs_neg] using hα
  have hlog : HasSum (fun r : ℕ ↦ (-α_ren) ^ (r + 1) / ((r : ℝ) + 1))
      (-Real.log (1 + α_ren)) := by
    simpa [sub_neg_eq_add, Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one hneg
  have hgeo0 : HasSum (fun r : ℕ ↦ (-α_ren) ^ r) ((1 - (-α_ren))⁻¹) :=
    hasSum_geometric_of_abs_lt_one hneg
  have hgeo : HasSum (fun r : ℕ ↦ (-α_ren) ^ (r + 1)) (-α_ren / (1 + α_ren)) := by
    refine (hgeo0.mul_left (-α_ren)).congr_fun (fun r ↦ ?_) |>.trans_eq (congrArg 𝓝 (by ring))
    rw [pow_succ']
  refine (hgeo.add hlog).congr_fun (fun r ↦ ?_) |>.trans_eq (congrArg 𝓝 (by ring))
  rw [heppBoundEval_cyclicMultigraph_two (r + 2) (by omega)]
  have hr1 : ((r + 2 : ℕ) : ℝ) - 1 = (r : ℝ) + 1 := by push_cast; ring
  have hr2 : ((r + 2 : ℕ) : ℝ) = (r : ℝ) + 2 := by push_cast; ring
  have hpos : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [hr1, hr2]; field_simp [hpos]; ring

/-- Closed-form one-loop resummation of `\partial_\varphi^2 \Gamma^\tr_\ren |_{\varphi = 0}`
at order `g^2` (`\eqref{eq:Gamma2_oneloop_cycle_corrected}`). -/
theorem oneLoop_cycle_resummation {α_ren : ℝ} (hα : |α_ren| < 1) (g : ℝ) :
    -α_ren + (1 / 2 : ℝ) * α_ren * g ^ 2 *
        ∑' r : ℕ, (Graph.cyclicMultigraph (r + 2)).heppBoundEval 2 * (-α_ren) ^ (r + 1) =
      -α_ren - (1 / 2 : ℝ) * α_ren * g ^ 2 * (Real.log (1 + α_ren) + α_ren / (1 + α_ren)) := by
  rw [(hasSum_oneLoop_cycle_series hα).tsum_eq]; ring

/-- Left-hand side differential expression `(-2 + (2 - g^2)(α ∂_α + h ∂_h)) G` of
`\eqref{eq:PDEren_h}`. -/
def prenHOp (g α h G G_α G_h : ℝ) : ℝ :=
  -2 * G + (2 - g ^ 2) * (α * G_α + h * G_h)

/-- Unfolding equality for `prenHOp`. -/
theorem prenHOp_def :
    prenHOp = fun g α h G G_α G_h ↦ -2 * G + (2 - g ^ 2) * (α * G_α + h * G_h) := by
  unfold prenHOp; rfl

/-- Pointwise evaluation formula for `prenHOp`. -/
@[simp, grind =] theorem prenHOp_apply (g α h G G_α G_h : ℝ) :
    prenHOp g α h G G_α G_h = -2 * G + (2 - g ^ 2) * (α * G_α + h * G_h) := by
  unfold prenHOp; rfl

/-- Second-derivative operator `(h ∂_h - (α^2 - h^2) ∂_h^2) G` appearing in
`\eqref{eq:PDEren_h}`. -/
def dphi2HOp (α h G_h G_hh : ℝ) : ℝ :=
  h * G_h - (α ^ 2 - h ^ 2) * G_hh

/-- Unfolding equality for `dphi2HOp`. -/
theorem dphi2HOp_def :
    dphi2HOp = fun α h G_h G_hh ↦ h * G_h - (α ^ 2 - h ^ 2) * G_hh := by
  unfold dphi2HOp; rfl

/-- Pointwise evaluation formula for `dphi2HOp`. -/
@[simp, grind =] theorem dphi2HOp_apply (α h G_h G_hh : ℝ) :
    dphi2HOp α h G_h G_hh = h * G_h - (α ^ 2 - h ^ 2) * G_hh := by
  unfold dphi2HOp; rfl

/-- Cleared residual `(prenHOp G) * (1 + g^2 * dphi2HOp G) + g^2 * dphi2HOp G` of
`\eqref{eq:PDEren_h}`. -/
def clearedPDEH (g α h G G_α G_h G_hh : ℝ) : ℝ :=
  prenHOp g α h G G_α G_h * (1 + g ^ 2 * dphi2HOp α h G_h G_hh) +
    g ^ 2 * dphi2HOp α h G_h G_hh

/-- Unfolding equality for `clearedPDEH`. -/
theorem clearedPDEH_def :
    clearedPDEH = fun g α h G G_α G_h G_hh ↦
      prenHOp g α h G G_α G_h * (1 + g ^ 2 * dphi2HOp α h G_h G_hh) +
        g ^ 2 * dphi2HOp α h G_h G_hh := by
  unfold clearedPDEH; rfl

/-- Pointwise evaluation formula for `clearedPDEH`. -/
@[simp, grind =] theorem clearedPDEH_apply (g α h G G_α G_h G_hh : ℝ) :
    clearedPDEH g α h G G_α G_h G_hh =
      prenHOp g α h G G_α G_h * (1 + g ^ 2 * dphi2HOp α h G_h G_hh) +
        g ^ 2 * dphi2HOp α h G_h G_hh := by
  unfold clearedPDEH; rfl

/-- Predicate for the `(h, α_ren)`-parametrized renormalized loop PDE `\eqref{eq:PDEren_h}` on `V`
(points `(h, α_ren, g)`). -/
def SolvesRenSGLoopEqH (G G_h G_hh G_α : ℝ × ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ q ∈ V,
    HasDerivAt (fun x ↦ G (x, q.2.1, q.2.2)) (G_h q) q.1 ∧
    HasDerivAt (fun x ↦ G_h (x, q.2.1, q.2.2)) (G_hh q) q.1 ∧
    HasDerivAt (fun a ↦ G (q.1, a, q.2.2)) (G_α q) q.2.1 ∧
    1 + q.2.2 ^ 2 * dphi2HOp q.2.1 q.1 (G_h q) (G_hh q) ≠ 0 ∧
    prenHOp q.2.2 q.2.1 q.1 (G q) (G_α q) (G_h q) =
      (1 + q.2.2 ^ 2 * dphi2HOp q.2.1 q.1 (G_h q) (G_hh q))⁻¹ - 1

/-- Unfolding characterization of `SolvesRenSGLoopEqH`. -/
theorem SolvesRenSGLoopEqH_def (G G_h G_hh G_α : ℝ × ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ × ℝ)) :
    SolvesRenSGLoopEqH G G_h G_hh G_α V ↔
      ∀ q ∈ V, HasDerivAt (fun x ↦ G (x, q.2.1, q.2.2)) (G_h q) q.1 ∧
        HasDerivAt (fun x ↦ G_h (x, q.2.1, q.2.2)) (G_hh q) q.1 ∧
        HasDerivAt (fun a ↦ G (q.1, a, q.2.2)) (G_α q) q.2.1 ∧
        1 + q.2.2 ^ 2 * dphi2HOp q.2.1 q.1 (G_h q) (G_hh q) ≠ 0 ∧
        prenHOp q.2.2 q.2.1 q.1 (G q) (G_α q) (G_h q) =
          (1 + q.2.2 ^ 2 * dphi2HOp q.2.1 q.1 (G_h q) (G_hh q))⁻¹ - 1 :=
  Iff.rfl

/-- `@[simp]` characterization of `SolvesRenSGLoopEqH`. -/
@[simp, grind =] theorem SolvesRenSGLoopEqH_iff (G G_h G_hh G_α : ℝ × ℝ × ℝ → ℝ)
    (V : Set (ℝ × ℝ × ℝ)) :
    SolvesRenSGLoopEqH G G_h G_hh G_α V ↔
      ∀ q ∈ V, HasDerivAt (fun x ↦ G (x, q.2.1, q.2.2)) (G_h q) q.1 ∧
        HasDerivAt (fun x ↦ G_h (x, q.2.1, q.2.2)) (G_hh q) q.1 ∧
        HasDerivAt (fun a ↦ G (q.1, a, q.2.2)) (G_α q) q.2.1 ∧
        1 + q.2.2 ^ 2 * dphi2HOp q.2.1 q.1 (G_h q) (G_hh q) ≠ 0 ∧
        prenHOp q.2.2 q.2.1 q.1 (G q) (G_α q) (G_h q) =
          (1 + q.2.2 ^ 2 * dphi2HOp q.2.1 q.1 (G_h q) (G_hh q))⁻¹ - 1 :=
  Iff.rfl

/-- Chain-rule transformation of `Γ(φ, α, g) = G(α * cos(g φ), α, g)` into `\eqref{eq:PDEren_h}`:
`α ∂_α Γ = α ∂_α G + h ∂_h G` and `∂_φ^2 Γ = -g^2 (h ∂_h G - (α^2 - h^2) ∂_h^2 G)`. -/
theorem solvesRenSGLoopEq_of_hCoord
    {G G_h G_hh G_α : ℝ × ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ × ℝ)}
    (hG_diff : ∀ q ∈ V, DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ G (x.1, x.2, q.2.2)) (q.1, q.2.1))
    (hG : SolvesRenSGLoopEqH G G_h G_hh G_α V)
    (hUV : ∀ p : ℝ × ℝ × ℝ, p ∈ U → (p.2.1 * Real.cos (p.2.2 * p.1), p.2.1, p.2.2) ∈ V) :
    SolvesRenSGLoopEq
      (fun p ↦ G (p.2.1 * Real.cos (p.2.2 * p.1), p.2.1, p.2.2))
      (fun p ↦ -(p.2.1 * p.2.2 * Real.sin (p.2.2 * p.1)) *
        G_h (p.2.1 * Real.cos (p.2.2 * p.1), p.2.1, p.2.2))
      (fun p ↦ -(p.2.2 ^ 2) * dphi2HOp p.2.1 (p.2.1 * Real.cos (p.2.2 * p.1))
        (G_h (p.2.1 * Real.cos (p.2.2 * p.1), p.2.1, p.2.2))
        (G_hh (p.2.1 * Real.cos (p.2.2 * p.1), p.2.1, p.2.2)))
      (fun p ↦ Real.cos (p.2.2 * p.1) * G_h (p.2.1 * Real.cos (p.2.2 * p.1), p.2.1, p.2.2) +
        G_α (p.2.1 * Real.cos (p.2.2 * p.1), p.2.1, p.2.2))
      U := by
  rw [SolvesRenSGLoopEq_iff]
  rintro ⟨φ, α, g⟩ hp
  set h := α * Real.cos (g * φ)
  have hq : (h, α, g) ∈ V := hUV (φ, α, g) hp
  obtain ⟨hdh, hdhh, hdα, hne, hpde⟩ := hG (h, α, g) hq
  have hdφ_inner : HasDerivAt (fun s : ℝ ↦ α * Real.cos (g * s))
      (-(α * g * Real.sin (g * φ))) φ :=
    (((Real.hasDerivAt_cos (g * φ)).comp φ ((hasDerivAt_id φ).const_mul g)).const_mul
      α).congr_deriv (by ring)
  have hdφ_at : HasDerivAt (fun s : ℝ ↦ G (α * Real.cos (g * s), α, g))
      (-(α * g * Real.sin (g * φ)) * G_h (h, α, g)) φ := by
    have hcomp : HasDerivAt ((fun x : ℝ ↦ G (x, α, g)) ∘ fun s : ℝ ↦ α * Real.cos (g * s))
        (G_h (h, α, g) * -(α * g * Real.sin (g * φ))) φ :=
      HasDerivAt.comp φ (by simpa [h] using hdh) hdφ_inner
    exact hcomp.congr_deriv (by ring)
  have hdGh_t : HasDerivAt (fun t : ℝ ↦ G_h (α * Real.cos (g * t), α, g))
      (-(α * g * Real.sin (g * φ)) * G_hh (h, α, g)) φ := by
    have hcomp : HasDerivAt ((fun x : ℝ ↦ G_h (x, α, g)) ∘ fun t : ℝ ↦ α * Real.cos (g * t))
        (G_hh (h, α, g) * -(α * g * Real.sin (g * φ))) φ :=
      HasDerivAt.comp φ (by simpa [h] using hdhh) hdφ_inner
    exact hcomp.congr_deriv (by ring)
  have hdsin_t : HasDerivAt (fun t : ℝ ↦ -(α * g * Real.sin (g * t)))
      (-(α * g ^ 2 * Real.cos (g * φ))) φ := by
    have hg_mul : HasDerivAt (fun t : ℝ ↦ g * t) g φ :=
      ((hasDerivAt_id φ).const_mul g).congr_deriv (mul_one g)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (g * t)) (Real.cos (g * φ) * g) φ :=
      (Real.hasDerivAt_sin (g * φ)).comp φ hg_mul
    have hmul : HasDerivAt (fun t : ℝ ↦ -(α * g) * Real.sin (g * t))
        (-(α * g) * (Real.cos (g * φ) * g)) φ :=
      hsin.const_mul (-(α * g))
    exact (hmul.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
  have hdφφ_at : HasDerivAt
      (fun t : ℝ ↦ -(α * g * Real.sin (g * t)) * G_h (α * Real.cos (g * t), α, g))
      (-(g ^ 2) * dphi2HOp α h (G_h (h, α, g)) (G_hh (h, α, g))) φ := by
    refine (hdsin_t.mul hdGh_t).congr_deriv ?_
    have hsin2 : (Real.sin (g * φ)) ^ 2 = 1 - (Real.cos (g * φ)) ^ 2 := Real.sin_sq (g * φ)
    dsimp only [h]
    rw [dphi2HOp_apply, mul_pow]
    calc -(α * g ^ 2 * Real.cos (g * φ)) * G_h (α * Real.cos (g * φ), α, g) +
          -(α * g * Real.sin (g * φ)) * (-(α * g * Real.sin (g * φ)) *
            G_hh (α * Real.cos (g * φ), α, g))
        = -(g ^ 2) * (α * Real.cos (g * φ) * G_h (α * Real.cos (g * φ), α, g) -
            (α ^ 2 * Real.sin (g * φ) ^ 2) * G_hh (α * Real.cos (g * φ), α, g)) := by ring
      _ = -(g ^ 2) * (α * Real.cos (g * φ) * G_h (α * Real.cos (g * φ), α, g) -
            (α ^ 2 * (1 - Real.cos (g * φ) ^ 2)) * G_hh (α * Real.cos (g * φ), α, g)) := by
          rw [hsin2]
      _ = -(g ^ 2) * (α * Real.cos (g * φ) * G_h (α * Real.cos (g * φ), α, g) -
            (α ^ 2 - α ^ 2 * Real.cos (g * φ) ^ 2) *
              G_hh (α * Real.cos (g * φ), α, g)) := by ring
  have hdα_at : HasDerivAt (fun a : ℝ ↦ G (a * Real.cos (g * φ), a, g))
      (Real.cos (g * φ) * G_h (h, α, g) + G_α (h, α, g)) α := by
    have hF : HasFDerivAt (fun x : ℝ × ℝ ↦ G (x.1, x.2, g))
        (fderiv ℝ (fun x : ℝ × ℝ ↦ G (x.1, x.2, g)) (h, α)) (h, α) :=
      (hG_diff (h, α, g) hq).hasFDerivAt
    have h10 : (fderiv ℝ (fun x : ℝ × ℝ ↦ G (x.1, x.2, g)) (h, α)) (1, 0) = G_h (h, α, g) := by
      have hl : HasDerivAt (fun x : ℝ ↦ (x, α)) (1, 0) h :=
        (hasDerivAt_id h).prodMk (hasDerivAt_const h α)
      have hcomp1 : HasDerivAt ((fun x : ℝ × ℝ ↦ G (x.1, x.2, g)) ∘ fun x : ℝ ↦ (x, α))
          ((fderiv ℝ (fun x : ℝ × ℝ ↦ G (x.1, x.2, g)) (h, α)) (1, 0)) h :=
        hF.comp_hasDerivAt h hl
      exact hcomp1.unique hdh
    have h01 : (fderiv ℝ (fun x : ℝ × ℝ ↦ G (x.1, x.2, g)) (h, α)) (0, 1) = G_α (h, α, g) := by
      have hl : HasDerivAt (fun a : ℝ ↦ (h, a)) (0, 1) α :=
        (hasDerivAt_const α h).prodMk (hasDerivAt_id α)
      have hcomp2 : HasDerivAt ((fun x : ℝ × ℝ ↦ G (x.1, x.2, g)) ∘ fun a : ℝ ↦ (h, a))
          ((fderiv ℝ (fun x : ℝ × ℝ ↦ G (x.1, x.2, g)) (h, α)) (0, 1)) α :=
        hF.comp_hasDerivAt α hl
      exact hcomp2.unique hdα
    let c : ℝ → ℝ × ℝ := fun a ↦ (a * Real.cos (g * φ), a)
    have hcurve : HasDerivAt c (Real.cos (g * φ), 1) α :=
      (((hasDerivAt_id α).mul_const (Real.cos (g * φ))).congr_deriv (one_mul _)).prodMk
        (hasDerivAt_id α)
    have hF' : HasFDerivAt (fun x : ℝ × ℝ ↦ G (x.1, x.2, g))
        (fderiv ℝ (fun x : ℝ × ℝ ↦ G (x.1, x.2, g)) (h, α)) (c α) := hF
    have hcomp3 : HasDerivAt ((fun x : ℝ × ℝ ↦ G (x.1, x.2, g)) ∘ c)
        ((fderiv ℝ (fun x : ℝ × ℝ ↦ G (x.1, x.2, g)) (h, α)) (Real.cos (g * φ), 1)) α :=
      hF'.comp_hasDerivAt α hcurve
    refine hcomp3.congr_deriv ?_
    have hvec : (Real.cos (g * φ), (1 : ℝ)) =
        Real.cos (g * φ) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h10, h01, one_mul]
  refine ⟨hdφ_at, hdφφ_at, hdα_at, fun heq ↦ hne (by linear_combination -heq), ?_⟩
  simp only [prenOp_apply, prenHOp_apply] at hpde ⊢
  dsimp only [h] at hpde
  linear_combination hpde

/-- Classical `ħ → 0⁺` boundary condition in `(h, α_ren)` coordinates:
`lim_{ħ → 0⁺} ħ * (h / (ħ * g^2) + R(h, α_ren, ħ^{1/2} g)) = h / g^2` whenever `ħ * R → 0`. -/
theorem tendsto_hbar_sgBoundaryCondH {R : ℝ → ℝ → ℝ → ℝ} {h α g : ℝ} (hg : g ≠ 0)
    (hR : Tendsto (fun ℏ : ℝ ↦ ℏ * R h α (ℏ ^ (1 / 2 : ℝ) * g)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ℏ : ℝ ↦ ℏ * (h / (ℏ * g ^ 2) + R h α (ℏ ^ (1 / 2 : ℝ) * g)))
      (𝓝[>] 0) (𝓝 (h / g ^ 2)) := by
  have h0 : Tendsto (fun _ : ℝ ↦ h / g ^ 2) (𝓝[>] 0) (𝓝 (h / g ^ 2)) := tendsto_const_nhds
  refine ((h0.add hR).congr'
    (eventually_nhdsWithin_of_forall fun ℏ (hℏ : 0 < ℏ) ↦ ?_)).trans_eq
    (congrArg 𝓝 (add_zero _))
  have h1 : ℏ * (h / (ℏ * g ^ 2)) = h / g ^ 2 := by field_simp [hℏ.ne', hg]
  rw [mul_add, h1]

/-- Non-degenerate witness showing `SolvesRenSGLoopEqH` is inhabited by
`G(h, α, g) = α ^ (2 / (2 - g^2))` on `{q | q.2.2 ^ 2 < 2 ∧ 0 < q.2.1}`. -/
theorem solvesRenSGLoopEqH_nonempty_witness :
    SolvesRenSGLoopEqH
      (fun q ↦ q.2.1 ^ (2 / (2 - q.2.2 ^ 2)))
      (fun _ ↦ 0)
      (fun _ ↦ 0)
      (fun q ↦ (2 / (2 - q.2.2 ^ 2)) * q.2.1 ^ (2 / (2 - q.2.2 ^ 2) - 1))
      {q : ℝ × ℝ × ℝ | q.2.2 ^ 2 < 2 ∧ 0 < q.2.1} := by
  rintro ⟨h, α, g⟩ ⟨hg, hα⟩
  have h2g : 2 - g ^ 2 ≠ 0 := sub_ne_zero.mpr hg.ne'
  have hdx : HasDerivAt (fun _ : ℝ ↦ α ^ (2 / (2 - g ^ 2))) 0 h := hasDerivAt_const h _
  have hdxx : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 h := hasDerivAt_const h _
  have hdα : HasDerivAt (fun a : ℝ ↦ a ^ (2 / (2 - g ^ 2)))
      ((2 / (2 - g ^ 2)) * α ^ (2 / (2 - g ^ 2) - 1)) α :=
    Real.hasDerivAt_rpow_const (Or.inl hα.ne')
  refine ⟨hdx, hdxx, hdα, by norm_num, ?_⟩
  simp only [prenHOp_apply, dphi2HOp_apply, mul_zero, add_zero, inv_one, sub_self]
  have hrpow : α * α ^ (2 / (2 - g ^ 2) - 1) = α ^ (2 / (2 - g ^ 2)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one α]
    rw [← Real.rpow_add hα]; ring_nf
  calc -2 * α ^ (2 / (2 - g ^ 2)) +
        (2 - g ^ 2) * (α * ((2 / (2 - g ^ 2)) * α ^ (2 / (2 - g ^ 2) - 1)))
      = -2 * α ^ (2 / (2 - g ^ 2)) +
          ((2 - g ^ 2) * (2 / (2 - g ^ 2))) * (α * α ^ (2 / (2 - g ^ 2) - 1)) := by ring
    _ = -2 * α ^ (2 / (2 - g ^ 2)) + 2 * α ^ (2 / (2 - g ^ 2)) := by
          rw [hrpow]; field_simp [h2g]
    _ = 0 := by ring

/-- Tree-level `(h, α_ren)` coefficient `G_0(h) = h` in `\eqref{eq:GammaLoopExpansion}`. -/
def gammaHLoop0 (h : ℝ) : ℝ := h

/-- Unfolding equality for `gammaHLoop0`. -/
theorem gammaHLoop0_def : gammaHLoop0 = fun h ↦ h := by unfold gammaHLoop0; rfl

/-- Pointwise evaluation formula for `gammaHLoop0`. -/
@[simp, grind =] theorem gammaHLoop0_apply (h : ℝ) : gammaHLoop0 h = h := by
  unfold gammaHLoop0; rfl

/-- One-loop `(h, α_ren)` coefficient `G_1(h) = (h / 2) log(1 + h)` in
`\eqref{eq:GammaLoopExpansion}`. -/
noncomputable def gammaHLoop1 (h : ℝ) : ℝ := (h / 2) * Real.log (1 + h)

/-- Unfolding equality for `gammaHLoop1`. -/
theorem gammaHLoop1_def : gammaHLoop1 = fun h ↦ (h / 2) * Real.log (1 + h) := by
  unfold gammaHLoop1; rfl

/-- Pointwise evaluation formula for `gammaHLoop1`. -/
@[simp, grind =] theorem gammaHLoop1_apply (h : ℝ) :
    gammaHLoop1 h = (h / 2) * Real.log (1 + h) := by
  unfold gammaHLoop1; rfl

/-- First `h`-derivative of `gammaHLoop1` for `1 + h > 0`. -/
noncomputable def gammaHLoop1Deriv (h : ℝ) : ℝ :=
  Real.log (1 + h) / 2 + h / (2 * (1 + h))

/-- Unfolding equality for `gammaHLoop1Deriv`. -/
theorem gammaHLoop1Deriv_def :
    gammaHLoop1Deriv = fun h ↦ Real.log (1 + h) / 2 + h / (2 * (1 + h)) := by
  unfold gammaHLoop1Deriv; rfl

/-- Pointwise evaluation formula for `gammaHLoop1Deriv`. -/
@[simp, grind =] theorem gammaHLoop1Deriv_apply (h : ℝ) :
    gammaHLoop1Deriv h = Real.log (1 + h) / 2 + h / (2 * (1 + h)) := by
  unfold gammaHLoop1Deriv; rfl

/-- Second `h`-derivative of `gammaHLoop1` for `1 + h > 0`. -/
noncomputable def gammaHLoop1Deriv2 (h : ℝ) : ℝ := (2 + h) / (2 * (1 + h) ^ 2)

/-- Unfolding equality for `gammaHLoop1Deriv2`. -/
theorem gammaHLoop1Deriv2_def :
    gammaHLoop1Deriv2 = fun h ↦ (2 + h) / (2 * (1 + h) ^ 2) := by
  unfold gammaHLoop1Deriv2; rfl

/-- Pointwise evaluation formula for `gammaHLoop1Deriv2`. -/
@[simp, grind =] theorem gammaHLoop1Deriv2_apply (h : ℝ) :
    gammaHLoop1Deriv2 h = (2 + h) / (2 * (1 + h) ^ 2) := by
  unfold gammaHLoop1Deriv2; rfl

/-- Two-loop `(h, α_ren)` coefficient `G_2(h, α)` in `\eqref{eq:GammaLoopExpansion}`. -/
noncomputable def gammaHLoop2 (h α : ℝ) : ℝ :=
  (h / 8) * (Real.log (1 + h)) ^ 2 + (h ^ 2 / (4 * (1 + h))) * Real.log (1 + h) -
    (2 * h ^ 2 * (6 + 6 * h + h ^ 2) - α ^ 2 * (12 + 15 * h + 5 * h ^ 2)) / (24 * (1 + h) ^ 3)

/-- Unfolding equality for `gammaHLoop2`. -/
theorem gammaHLoop2_def :
    gammaHLoop2 = fun h α ↦
      (h / 8) * (Real.log (1 + h)) ^ 2 + (h ^ 2 / (4 * (1 + h))) * Real.log (1 + h) -
        (2 * h ^ 2 * (6 + 6 * h + h ^ 2) - α ^ 2 * (12 + 15 * h + 5 * h ^ 2)) /
          (24 * (1 + h) ^ 3) := by
  unfold gammaHLoop2; rfl

/-- Pointwise evaluation formula for `gammaHLoop2`. -/
@[simp, grind =] theorem gammaHLoop2_apply (h α : ℝ) :
    gammaHLoop2 h α =
      (h / 8) * (Real.log (1 + h)) ^ 2 + (h ^ 2 / (4 * (1 + h))) * Real.log (1 + h) -
        (2 * h ^ 2 * (6 + 6 * h + h ^ 2) - α ^ 2 * (12 + 15 * h + 5 * h ^ 2)) /
          (24 * (1 + h) ^ 3) := by
  unfold gammaHLoop2; rfl

/-- First `h`-derivative of `gammaHLoop2` for `1 + h > 0`. -/
noncomputable def gammaHLoop2DerivH (h α : ℝ) : ℝ :=
  (Real.log (1 + h)) ^ 2 / 8 + (h * (3 + 2 * h) / (4 * (1 + h) ^ 2)) * Real.log (1 + h) +
    (-24 * h - 18 * h ^ 2 + 4 * h ^ 3 + 4 * h ^ 4 - α ^ 2 * (21 + 20 * h + 5 * h ^ 2)) /
      (24 * (1 + h) ^ 4)

/-- Unfolding equality for `gammaHLoop2DerivH`. -/
theorem gammaHLoop2DerivH_def :
    gammaHLoop2DerivH = fun h α ↦
      (Real.log (1 + h)) ^ 2 / 8 + (h * (3 + 2 * h) / (4 * (1 + h) ^ 2)) * Real.log (1 + h) +
        (-24 * h - 18 * h ^ 2 + 4 * h ^ 3 + 4 * h ^ 4 - α ^ 2 * (21 + 20 * h + 5 * h ^ 2)) /
          (24 * (1 + h) ^ 4) := by
  unfold gammaHLoop2DerivH; rfl

/-- Pointwise evaluation formula for `gammaHLoop2DerivH`. -/
@[simp, grind =] theorem gammaHLoop2DerivH_apply (h α : ℝ) :
    gammaHLoop2DerivH h α =
      (Real.log (1 + h)) ^ 2 / 8 + (h * (3 + 2 * h) / (4 * (1 + h) ^ 2)) * Real.log (1 + h) +
        (-24 * h - 18 * h ^ 2 + 4 * h ^ 3 + 4 * h ^ 4 - α ^ 2 * (21 + 20 * h + 5 * h ^ 2)) /
          (24 * (1 + h) ^ 4) := by
  unfold gammaHLoop2DerivH; rfl

/-- Second `h`-derivative of `gammaHLoop2` for `1 + h > 0`. -/
noncomputable def gammaHLoop2DerivHH (h α : ℝ) : ℝ :=
  ((4 + 3 * h + h ^ 2) / (4 * (1 + h) ^ 3)) * Real.log (1 + h) +
    (-4 + 9 * h + 16 * h ^ 2 + 9 * h ^ 3 + 2 * h ^ 4) / (4 * (1 + h) ^ 5) +
    α ^ 2 * (32 + 25 * h + 5 * h ^ 2) / (12 * (1 + h) ^ 5)

/-- Unfolding equality for `gammaHLoop2DerivHH`. -/
theorem gammaHLoop2DerivHH_def :
    gammaHLoop2DerivHH = fun h α ↦
      ((4 + 3 * h + h ^ 2) / (4 * (1 + h) ^ 3)) * Real.log (1 + h) +
        (-4 + 9 * h + 16 * h ^ 2 + 9 * h ^ 3 + 2 * h ^ 4) / (4 * (1 + h) ^ 5) +
        α ^ 2 * (32 + 25 * h + 5 * h ^ 2) / (12 * (1 + h) ^ 5) := by
  unfold gammaHLoop2DerivHH; rfl

/-- Pointwise evaluation formula for `gammaHLoop2DerivHH`. -/
@[simp, grind =] theorem gammaHLoop2DerivHH_apply (h α : ℝ) :
    gammaHLoop2DerivHH h α =
      ((4 + 3 * h + h ^ 2) / (4 * (1 + h) ^ 3)) * Real.log (1 + h) +
        (-4 + 9 * h + 16 * h ^ 2 + 9 * h ^ 3 + 2 * h ^ 4) / (4 * (1 + h) ^ 5) +
        α ^ 2 * (32 + 25 * h + 5 * h ^ 2) / (12 * (1 + h) ^ 5) := by
  unfold gammaHLoop2DerivHH; rfl

/-- First `α`-derivative of `gammaHLoop2`. -/
noncomputable def gammaHLoop2DerivAlpha (h α : ℝ) : ℝ :=
  α * (12 + 15 * h + 5 * h ^ 2) / (12 * (1 + h) ^ 3)

/-- Unfolding equality for `gammaHLoop2DerivAlpha`. -/
theorem gammaHLoop2DerivAlpha_def :
    gammaHLoop2DerivAlpha = fun h α ↦ α * (12 + 15 * h + 5 * h ^ 2) / (12 * (1 + h) ^ 3) := by
  unfold gammaHLoop2DerivAlpha; rfl

/-- Pointwise evaluation formula for `gammaHLoop2DerivAlpha`. -/
@[simp, grind =] theorem gammaHLoop2DerivAlpha_apply (h α : ℝ) :
    gammaHLoop2DerivAlpha h α = α * (12 + 15 * h + 5 * h ^ 2) / (12 * (1 + h) ^ 3) := by
  unfold gammaHLoop2DerivAlpha; rfl

/-- Two-loop truncated `(h, α_ren)` effective action
`G(h, α, g) = g^{-2} G_0(h) + G_1(h) + g^2 G_2(h, α)` from `\eqref{eq:GammaLoopExpansion}`. -/
noncomputable def gammaHTwoLoop (h α g : ℝ) : ℝ :=
  g ^ (-2 : ℤ) * gammaHLoop0 h + gammaHLoop1 h + g ^ 2 * gammaHLoop2 h α

/-- Unfolding equality for `gammaHTwoLoop`. -/
theorem gammaHTwoLoop_def :
    gammaHTwoLoop = fun h α g ↦
      g ^ (-2 : ℤ) * gammaHLoop0 h + gammaHLoop1 h + g ^ 2 * gammaHLoop2 h α := by
  unfold gammaHTwoLoop; rfl

/-- Pointwise evaluation formula for `gammaHTwoLoop`. -/
@[simp, grind =] theorem gammaHTwoLoop_apply (h α g : ℝ) :
    gammaHTwoLoop h α g =
      g ^ (-2 : ℤ) * gammaHLoop0 h + gammaHLoop1 h + g ^ 2 * gammaHLoop2 h α := by
  unfold gammaHTwoLoop; rfl

private lemma hasDerivAt_poly4 (a b c d e x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4)
      (b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3) x := by
  have d0 : HasDerivAt (fun _ : ℝ ↦ a) 0 x := hasDerivAt_const x a
  have d1 : HasDerivAt (fun t : ℝ ↦ b * t) b x := by
    simpa using (hasDerivAt_id x).const_mul b
  have d2 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * x) x := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 x).const_mul c
  have d3 : HasDerivAt (fun t : ℝ ↦ d * t ^ 3) (3 * d * x ^ 2) x := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 3 x).const_mul d
  have d4 : HasDerivAt (fun t : ℝ ↦ e * t ^ 4) (4 * e * x ^ 3) x := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 4 x).const_mul e
  exact ((((d0.add d1).add d2).add d3).add d4).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)

private lemma hasDerivAt_log_one_add {h : ℝ} (hh : 0 < 1 + h) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + h)) h := by
  have hin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 h := by simpa using (hasDerivAt_id h).const_add 1
  exact (hin.log hh.ne').congr_deriv (by ring)

private lemma hasDerivAt_gammaHLoop1 {h : ℝ} (hh : 0 < 1 + h) :
    HasDerivAt gammaHLoop1 (gammaHLoop1Deriv h) h := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) h := by simpa using (hasDerivAt_id h).div_const 2
  refine ((h1.mul (hasDerivAt_log_one_add hh)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [gammaHLoop1_apply, Pi.mul_apply])).congr_deriv ?_
  rw [gammaHLoop1Deriv_apply]
  field_simp [hh.ne']

private lemma hasDerivAt_gammaHLoop1Deriv {h : ℝ} (hh : 0 < 1 + h) :
    HasDerivAt gammaHLoop1Deriv (gammaHLoop1Deriv2 h) h := by
  have h1 := (hasDerivAt_log_one_add hh).div_const 2
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 h := hasDerivAt_id h
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x)) (2 + 2 * 0 * h + 3 * 0 * h ^ 2 +
    4 * 0 * h ^ 3) h :=
    (hasDerivAt_poly4 2 2 0 0 0 h).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)
  have h2 := hid.div hden (by positivity)
  refine ((h1.add h2).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      simp [gammaHLoop1Deriv_apply, Pi.add_apply, Pi.div_apply])).congr_deriv ?_
  rw [gammaHLoop1Deriv2_apply]
  field_simp [hh.ne', pow_ne_zero 2 hh.ne']; ring

private lemma hasDerivAt_gammaHLoop2_h {h α : ℝ} (hh : 0 < 1 + h) :
    HasDerivAt (fun x ↦ gammaHLoop2 x α) (gammaHLoop2DerivH h α) h := by
  have hlog := hasDerivAt_log_one_add hh
  have hlog2 := hlog.pow 2
  have h8 : HasDerivAt (fun x : ℝ ↦ x / 8) (1 / 8) h := by simpa using (hasDerivAt_id h).div_const 8
  have ht1 := h8.mul hlog2
  have hden2 : HasDerivAt (fun x : ℝ ↦ 4 * (1 + x))
      (4 + 2 * 0 * h + 3 * 0 * h ^ 2 + 4 * 0 * h ^ 3) h :=
    (hasDerivAt_poly4 4 4 0 0 0 h).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)
  have hq2 := (hasDerivAt_pow 2 h).div hden2 (by positivity)
  have ht2 := hq2.mul hlog
  have hnum3 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 * (6 + 6 * x + x ^ 2) - α ^ 2 * (12 + 15 * x +
    5 * x ^ 2))
      (-15 * α ^ 2 + 2 * (12 - 5 * α ^ 2) * h + 3 * 12 * h ^ 2 + 4 * 2 * h ^ 3) h :=
    (hasDerivAt_poly4 (-12 * α ^ 2) (-15 * α ^ 2) (12 - 5 * α ^ 2) 12 2 h).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by ring)
  have hden3 : HasDerivAt (fun x : ℝ ↦ 24 * (1 + x) ^ 3)
      (72 + 2 * 72 * h + 3 * 24 * h ^ 2 + 4 * 0 * h ^ 3) h :=
    (hasDerivAt_poly4 24 72 72 24 0 h).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)
  have ht3 := hnum3.div hden3 (by positivity)
  refine (((ht1.add ht2).sub ht3).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      simp [gammaHLoop2_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
        Pi.pow_apply])).congr_deriv ?_
  rw [gammaHLoop2DerivH_apply]
  simp only [Pi.pow_apply, Pi.div_apply]
  field_simp [hh.ne', pow_ne_zero 2 hh.ne', pow_ne_zero 3 hh.ne', pow_ne_zero 4 hh.ne']; ring

private lemma hasDerivAt_gammaHLoop2DerivH {h α : ℝ} (hh : 0 < 1 + h) :
    HasDerivAt (fun x ↦ gammaHLoop2DerivH x α) (gammaHLoop2DerivHH h α) h := by
  have hlog := hasDerivAt_log_one_add hh
  have ht1 := (hlog.pow 2).div_const 8
  have hnum2 : HasDerivAt (fun x : ℝ ↦ x * (3 + 2 * x))
      (3 + 2 * 2 * h + 3 * 0 * h ^ 2 + 4 * 0 * h ^ 3) h :=
    (hasDerivAt_poly4 0 3 2 0 0 h).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)
  have hden2 : HasDerivAt (fun x : ℝ ↦ 4 * (1 + x) ^ 2)
      (8 + 2 * 4 * h + 3 * 0 * h ^ 2 + 4 * 0 * h ^ 3) h :=
    (hasDerivAt_poly4 4 8 4 0 0 h).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)
  have hq2 := hnum2.div hden2 (by positivity)
  have ht2 := hq2.mul hlog
  have hnum3 : HasDerivAt
      (fun x : ℝ ↦ -24 * x - 18 * x ^ 2 + 4 * x ^ 3 + 4 * x ^ 4 - α ^ 2 * (21 + 20 * x + 5 * x ^ 2))
      ((-24 - 20 * α ^ 2) + 2 * (-18 - 5 * α ^ 2) * h + 3 * 4 * h ^ 2 + 4 * 4 * h ^ 3) h :=
    (hasDerivAt_poly4 (-21 * α ^ 2) (-24 - 20 * α ^ 2) (-18 -
      5 * α ^ 2) 4 4 h).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by ring)
  have hden3 : HasDerivAt (fun x : ℝ ↦ 24 * (1 + x) ^ 4)
      (96 + 2 * 144 * h + 3 * 96 * h ^ 2 + 4 * 24 * h ^ 3) h :=
    (hasDerivAt_poly4 24 96 144 96 24 h).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by ring)
  have ht3 := hnum3.div hden3 (by positivity)
  refine (((ht1.add ht2).add ht3).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      simp [gammaHLoop2DerivH_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply,
        Pi.pow_apply])).congr_deriv ?_
  rw [gammaHLoop2DerivHH_apply]
  simp only [Pi.div_apply]
  field_simp [hh.ne', pow_ne_zero 2 hh.ne', pow_ne_zero 3 hh.ne', pow_ne_zero 4 hh.ne',
    pow_ne_zero 5 hh.ne']; ring

private lemma hasDerivAt_gammaHLoop2_alpha (h α : ℝ) :
    HasDerivAt (fun a ↦ gammaHLoop2 h a) (gammaHLoop2DerivAlpha h α) α := by
  have hnum : HasDerivAt (fun a : ℝ ↦ 2 * h ^ 2 * (6 + 6 * h + h ^ 2) - a ^ 2 * (12 + 15 * h +
    5 * h ^ 2))
      (0 + 2 * (-(12 + 15 * h + 5 * h ^ 2)) * α + 3 * 0 * α ^ 2 + 4 * 0 * α ^ 3) α :=
    (hasDerivAt_poly4 (2 * h ^ 2 * (6 + 6 * h + h ^ 2)) 0 (-(12 + 15 * h + 5 * h ^ 2))
      0 0 α).congr_of_eventuallyEq (Eventually.of_forall fun a ↦ by ring)
  have hp := hnum.div_const (24 * (1 + h) ^ 3)
  refine (((hasDerivAt_const α ((h / 8) * (Real.log (1 + h)) ^ 2 +
      (h ^ 2 / (4 * (1 + h))) * Real.log (1 + h))).sub hp).congr_of_eventuallyEq
    (Eventually.of_forall fun a ↦ by simp [gammaHLoop2_apply, Pi.sub_apply])).congr_deriv ?_
  rw [gammaHLoop2DerivAlpha_apply,
    show (24 : ℝ) * (1 + h) ^ 3 = 2 * (12 * (1 + h) ^ 3) by ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Exact derivative and cleared-PDE residual theorem for the two-loop `(h, α_ren)` ansatz
`G(h, α, g) = g^{-2} G_0(h) + G_1(h) + g^2 G_2(h, α)` (`\eqref{eq:GammaLoopExpansion}`):
for `1 + h > 0` and `g ≠ 0`, `G` has explicit first and second `h`-derivatives and `α`-derivative,
and the cleared `\eqref{eq:PDEren_h}` residual vanishes identically at orders `g^{-2}`, `g^0`,
and `g^2`, equaling `g^4 * (r_4(h, α) + r_6(h, α) g^2 + r_8(h, α) g^4)`. -/
theorem clearedPDEH_gammaHTwoLoop_eq {h α g : ℝ} (hh : 0 < 1 + h) (hg : g ≠ 0) :
    let G_h := g ^ (-2 : ℤ) + gammaHLoop1Deriv h + g ^ 2 * gammaHLoop2DerivH h α
    let G_hh := gammaHLoop1Deriv2 h + g ^ 2 * gammaHLoop2DerivHH h α
    let G_α := g ^ 2 * gammaHLoop2DerivAlpha h α
    let P1_G2 := α * gammaHLoop2DerivAlpha h α + h * gammaHLoop2DerivH h α
    let P0_G2 := -2 * gammaHLoop2 h α + 2 * P1_G2
    let P1_G1 := h * gammaHLoop1Deriv h
    let P0_G1 := -2 * gammaHLoop1 h + 2 * P1_G1
    let D_G1 := dphi2HOp α h (gammaHLoop1Deriv h) (gammaHLoop1Deriv2 h)
    let D_G2 := dphi2HOp α h (gammaHLoop2DerivH h α) (gammaHLoop2DerivHH h α)
    HasDerivAt (fun x ↦ gammaHTwoLoop x α g) G_h h ∧
    HasDerivAt (fun x ↦ g ^ (-2 : ℤ) + gammaHLoop1Deriv x + g ^ 2 * gammaHLoop2DerivH x α)
      G_hh h ∧
    HasDerivAt (fun a ↦ gammaHTwoLoop h a g) G_α α ∧
    clearedPDEH g α h (gammaHTwoLoop h α g) G_α G_h G_hh =
      g ^ 4 * (((P0_G1 - h) * D_G2 + (P0_G2 - P1_G1) * D_G1 - P1_G2 * (1 + h) + D_G2) +
        g ^ 2 * ((P0_G2 - P1_G1) * D_G2 - P1_G2 * D_G1) -
        g ^ 4 * (P1_G2 * D_G2)) := by
  intro G_h G_hh G_α P1_G2 P0_G2 P1_G1 P0_G1 D_G1 D_G2
  have hd0 : HasDerivAt (fun x : ℝ ↦ g ^ (-2 : ℤ) * gammaHLoop0 x) (g ^ (-2 : ℤ)) h :=
    ((hasDerivAt_id h).const_mul (g ^ (-2 : ℤ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [gammaHLoop0_apply]) |>.congr_deriv (mul_one _)
  have hdh : HasDerivAt (fun x ↦ gammaHTwoLoop x α g) G_h h :=
    ((hd0.add (hasDerivAt_gammaHLoop1 hh)).add
      ((hasDerivAt_gammaHLoop2_h hh).const_mul (g ^ 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [gammaHTwoLoop_apply])
  have hdhh : HasDerivAt
      (fun x ↦ g ^ (-2 : ℤ) + gammaHLoop1Deriv x + g ^ 2 * gammaHLoop2DerivH x α) G_hh h :=
    (((hasDerivAt_const h (g ^ (-2 : ℤ))).add (hasDerivAt_gammaHLoop1Deriv hh)).add
      ((hasDerivAt_gammaHLoop2DerivH hh).const_mul (g ^ 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hdα : HasDerivAt (fun a ↦ gammaHTwoLoop h a g) G_α α :=
    ((hasDerivAt_const α (g ^ (-2 : ℤ) * gammaHLoop0 h + gammaHLoop1 h)).add
      ((hasDerivAt_gammaHLoop2_alpha h α).const_mul (g ^ 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun a ↦ by simp [gammaHTwoLoop_apply, add_assoc]) |>.congr_deriv
      (zero_add _)
  refine ⟨hdh, hdhh, hdα, ?_⟩
  have hcancel2 : (1 + h) * P0_G2 = (1 + h) * P1_G1 - (1 / (1 + h)) * D_G1 := by
    simp only [P0_G2, P1_G2, gammaHLoop2_apply, gammaHLoop2DerivAlpha_apply,
      gammaHLoop2DerivH_apply, P1_G1, gammaHLoop1Deriv_apply, D_G1, dphi2HOp_apply,
      gammaHLoop1Deriv2_apply]
    field_simp [hh.ne', pow_ne_zero 2 hh.ne', pow_ne_zero 3 hh.ne', pow_ne_zero 4 hh.ne']; ring
  have hord0 : (P0_G1 - h) * (1 + h) + h = 0 := by
    simp only [P0_G1, gammaHLoop1_apply, P1_G1, gammaHLoop1Deriv_apply]
    field_simp [hh.ne']; ring
  have hord2 : (P0_G1 - h) * D_G1 + (P0_G2 - P1_G1) * (1 + h) + D_G1 = 0 := by
    have hP01 : P0_G1 - h = -h / (1 + h) := by
      simp only [P0_G1, gammaHLoop1_apply, P1_G1, gammaHLoop1Deriv_apply]
      field_simp [hh.ne']; ring
    have h1h : 1 + h ≠ 0 := hh.ne'
    have hP02 : (1 + h) ^ 2 * (P0_G2 - P1_G1) = -D_G1 := by
      calc (1 + h) ^ 2 * (P0_G2 - P1_G1)
          = (1 + h) * ((1 + h) * P0_G2 - (1 + h) * P1_G1) := by ring
        _ = (1 + h) * (-(1 / (1 + h)) * D_G1) := by rw [hcancel2]; ring
        _ = -D_G1 := by field_simp [h1h]
    calc (P0_G1 - h) * D_G1 + (P0_G2 - P1_G1) * (1 + h) + D_G1
        = (-h / (1 + h)) * D_G1 + (P0_G2 - P1_G1) * (1 + h) + D_G1 := by rw [hP01]
      _ = ((1 + h) ^ 2 * (P0_G2 - P1_G1) + D_G1) / (1 + h) := by field_simp [h1h]; ring
      _ = (-D_G1 + D_G1) / (1 + h) := by rw [hP02]
      _ = 0 := by ring
  have hg2 : g ^ (-2 : ℤ) * g ^ 2 = 1 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero 2 hg)]
  have hpren : prenHOp g α h (gammaHTwoLoop h α g) G_α G_h =
      (P0_G1 - h) + g ^ 2 * (P0_G2 - P1_G1) - g ^ 4 * P1_G2 := by
    simp only [prenHOp_apply, gammaHTwoLoop_apply, gammaHLoop0_apply, G_α, G_h]
    calc -2 * (g ^ (-2 : ℤ) * h + gammaHLoop1 h + g ^ 2 * gammaHLoop2 h α) +
          (2 - g ^ 2) * (α * (g ^ 2 * gammaHLoop2DerivAlpha h α) +
            h * (g ^ (-2 : ℤ) + gammaHLoop1Deriv h + g ^ 2 * gammaHLoop2DerivH h α))
        = (2 * h * (g ^ (-2 : ℤ)) - 2 * h * (g ^ (-2 : ℤ))) -
            (g ^ (-2 : ℤ) * g ^ 2) * h +
            (-2 * gammaHLoop1 h + 2 * (h * gammaHLoop1Deriv h)) +
            g ^ 2 * (-2 * gammaHLoop2 h α +
              2 * (α * gammaHLoop2DerivAlpha h α + h * gammaHLoop2DerivH h α) -
              h * gammaHLoop1Deriv h) -
            g ^ 4 * (α * gammaHLoop2DerivAlpha h α + h * gammaHLoop2DerivH h α) := by ring
      _ = (P0_G1 - h) + g ^ 2 * (P0_G2 - P1_G1) - g ^ 4 * P1_G2 := by
            rw [hg2]; simp only [P0_G1, P1_G1, P0_G2, P1_G2]; ring
  have hdphi2 : g ^ 2 * dphi2HOp α h G_h G_hh = h + g ^ 2 * D_G1 + g ^ 4 * D_G2 := by
    simp only [dphi2HOp_apply, G_h, G_hh]
    calc g ^ 2 * (h * (g ^ (-2 : ℤ) + gammaHLoop1Deriv h + g ^ 2 * gammaHLoop2DerivH h α) -
          (α ^ 2 - h ^ 2) * (gammaHLoop1Deriv2 h + g ^ 2 * gammaHLoop2DerivHH h α))
        = (g ^ (-2 : ℤ) * g ^ 2) * h +
            g ^ 2 * (h * gammaHLoop1Deriv h - (α ^ 2 - h ^ 2) * gammaHLoop1Deriv2 h) +
            g ^ 4 * (h * gammaHLoop2DerivH h α - (α ^ 2 - h ^ 2) * gammaHLoop2DerivHH h α) := by
          ring
      _ = h + g ^ 2 * D_G1 + g ^ 4 * D_G2 := by
            rw [hg2]; simp only [D_G1, D_G2, dphi2HOp_apply]; ring
  have hpoly : ∀ A B C X Y : ℝ,
      (A + g ^ 2 * B - g ^ 4 * C) * (1 + (h + g ^ 2 * X + g ^ 4 * Y)) +
        (h + g ^ 2 * X + g ^ 4 * Y) =
      (A * (1 + h) + h) +
        g ^ 2 * (A * X + B * (1 + h) + X) +
        g ^ 4 * ((A * Y + B * X - C * (1 + h) + Y) +
          g ^ 2 * (B * Y - C * X) - g ^ 4 * (C * Y)) := fun A B C X Y ↦ by ring
  rw [clearedPDEH_apply, hpren, hdphi2,
    hpoly (P0_G1 - h) (P0_G2 - P1_G1) P1_G2 D_G1 D_G2, hord0, hord2]
  ring

/-- Asymptotic `O(g^4)` residual bound for the two-loop `(h, α_ren)` expansion
`\eqref{eq:GammaLoopExpansion}` as `g → 0` (`g ≠ 0`) for any `1 + h > 0`. -/
theorem clearedPDEH_gammaHTwoLoop_isBigO {h α : ℝ} (hh : 0 < 1 + h) :
    (fun g : ℝ ↦
      clearedPDEH g α h (gammaHTwoLoop h α g)
        (g ^ 2 * gammaHLoop2DerivAlpha h α)
        (g ^ (-2 : ℤ) + gammaHLoop1Deriv h + g ^ 2 * gammaHLoop2DerivH h α)
        (gammaHLoop1Deriv2 h + g ^ 2 * gammaHLoop2DerivHH h α)) =O[𝓝[≠] 0] (fun g ↦ g ^ 4) := by
  let P1_G2 := α * gammaHLoop2DerivAlpha h α + h * gammaHLoop2DerivH h α
  let P0_G2 := -2 * gammaHLoop2 h α + 2 * P1_G2
  let P1_G1 := h * gammaHLoop1Deriv h
  let P0_G1 := -2 * gammaHLoop1 h + 2 * P1_G1
  let D_G1 := dphi2HOp α h (gammaHLoop1Deriv h) (gammaHLoop1Deriv2 h)
  let D_G2 := dphi2HOp α h (gammaHLoop2DerivH h α) (gammaHLoop2DerivHH h α)
  let rem : ℝ → ℝ := fun g ↦
    ((P0_G1 - h) * D_G2 + (P0_G2 - P1_G1) * D_G1 - P1_G2 * (1 + h) + D_G2) +
      g ^ 2 * ((P0_G2 - P1_G1) * D_G2 - P1_G2 * D_G1) - g ^ 4 * (P1_G2 * D_G2)
  have hlim : Tendsto rem (𝓝[≠] 0) (𝓝 (rem 0)) :=
    (Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  have hbo : (fun g : ℝ ↦ g ^ 4 * rem g) =O[𝓝[≠] 0] (fun g : ℝ ↦ g ^ 4 * (1 : ℝ)) :=
    (Asymptotics.isBigO_refl (fun g : ℝ ↦ g ^ 4) (𝓝[≠] 0)).mul
      (Asymptotics.isBigO_const_of_tendsto hlim one_ne_zero)
  refine Asymptotics.IsBigO.congr' (by simpa using hbo)
    (eventually_nhdsWithin_of_forall fun g (hg : g ≠ 0) ↦ ?_) EventuallyEq.rfl
  have heq := (@clearedPDEH_gammaHTwoLoop_eq h α g hh hg).2.2.2
  dsimp only [rem, P1_G2, P0_G2, P1_G1, P0_G1, D_G1, D_G2] at heq ⊢
  exact heq.symm

/-- Leading-logarithm resummation `(\Gamma^\tr_\ren)^{LL} = (h / g^2) (1 + h)^{g^2 / 2}`
from Section 3.7. -/
noncomputable def gammaLeadingLog (h g : ℝ) : ℝ :=
  (h / g ^ 2) * (1 + h) ^ (g ^ 2 / 2)

/-- Unfolding equality for `gammaLeadingLog`. -/
theorem gammaLeadingLog_def :
    gammaLeadingLog = fun h g ↦ (h / g ^ 2) * (1 + h) ^ (g ^ 2 / 2) := by
  unfold gammaLeadingLog; rfl

/-- Pointwise evaluation formula for `gammaLeadingLog`. -/
@[simp, grind =] theorem gammaLeadingLog_apply (h g : ℝ) :
    gammaLeadingLog h g = (h / g ^ 2) * (1 + h) ^ (g ^ 2 / 2) := by
  unfold gammaLeadingLog; rfl

/-- Exact `g^2`-power-series `HasSum` expansion of `gammaLeadingLog h g` for `1 + h > 0`
and `g ≠ 0`:
`∑' n : ℕ, (h * (log(1 + h))^n / (2^n * n!)) * g^(2n - 2) = (h / g^2) (1 + h)^{g^2 / 2}`. -/
theorem hasSum_gammaLeadingLog {h g : ℝ} (hh : 0 < 1 + h) (hg : g ≠ 0) :
    HasSum
      (fun n : ℕ ↦ (h * (Real.log (1 + h)) ^ n / (2 ^ n * (n.factorial : ℝ))) *
        g ^ (2 * (n : ℤ) - 2))
      (gammaLeadingLog h g) := by
  have hexp : HasSum (fun n : ℕ ↦ (Real.log (1 + h) * (g ^ 2 / 2)) ^ n / (n.factorial : ℝ))
      (Real.exp (Real.log (1 + h) * (g ^ 2 / 2))) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial _).hasSum
  have hrpow : (1 + h) ^ (g ^ 2 / 2) = Real.exp (Real.log (1 + h) * (g ^ 2 / 2)) :=
    Real.rpow_def_of_pos hh (g ^ 2 / 2)
  refine (hexp.mul_left (h / g ^ 2)).congr_fun (fun n ↦ ?_) |>.trans_eq ?_
  · have hz : g ^ (2 * (n : ℤ) - 2) = (g ^ 2) ^ n / g ^ 2 := by
      rw [zpow_sub₀ hg, zpow_mul, zpow_natCast]
      norm_num
    rw [hz, mul_pow, div_pow]
    ring
  · rw [← hrpow, gammaLeadingLog_apply]

/-- First three terms (`n = 0, 1, 2`) of the leading-logarithm series match
`h / g^2 + (h / 2) log(1 + h) + (g^2 h / 8) (log(1 + h))^2`. -/
theorem gammaLeadingLog_initial_terms (h g : ℝ) :
    ((fun n : ℕ ↦ (h * (Real.log (1 + h)) ^ n / (2 ^ n * (n.factorial : ℝ))) *
        g ^ (2 * (n : ℤ) - 2)) 0 = h / g ^ 2) ∧
    ((fun n : ℕ ↦ (h * (Real.log (1 + h)) ^ n / (2 ^ n * (n.factorial : ℝ))) *
        g ^ (2 * (n : ℤ) - 2)) 1 = (h / 2) * Real.log (1 + h)) ∧
    ((fun n : ℕ ↦ (h * (Real.log (1 + h)) ^ n / (2 ^ n * (n.factorial : ℝ))) *
        g ^ (2 * (n : ℤ) - 2)) 2 = (g ^ 2 * h / 8) * (Real.log (1 + h)) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [div_eq_mul_inv]
  · norm_num; ring
  · norm_num; ring

/-- Exact order-`α_ren^2` resummation `\eqref{eq:alpha2_ren}` to all orders in `g^2`
(`c_{1,1} α cos(g φ) + α^2 ∑_{j=0}^2 c_{2,j} cos(j g φ) =
(α / g^2) cos(g φ) + (α^2 / (2 (1 + g^2))) (g^2 / (1 - g^2) + cos^2(g φ))`). -/
theorem renEffectiveAction_order_two_resummation {g : ℝ} (hg : g ^ 2 ≠ 0)
    (hg1 : 1 - g ^ 2 ≠ 0) (α φ : ℝ) :
    renAnsatzCoeff g 1 1 * α * Real.cos (g * φ) +
        α ^ 2 * ∑ j ∈ Finset.range 3, renAnsatzCoeff g 2 j * Real.cos ((j : ℝ) * g * φ) =
      (α / g ^ 2) * Real.cos (g * φ) +
        (α ^ 2 / (2 * (1 + g ^ 2))) * (g ^ 2 / (1 - g ^ 2) + (Real.cos (g * φ)) ^ 2) := by
  have hid := alpha2_ren_identity hg hg1 φ
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [hid, renAnsatzCoeff_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  ring

end Papers.arxiv_2610_12653
