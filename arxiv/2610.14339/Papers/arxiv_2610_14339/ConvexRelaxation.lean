module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Novel
Kumar Dey, Afrooz Jalilzadeh, Erfan Yazdandoost Hamedani, Saif R. Kazi, and Anatoly Zlotnik, "A
Bilevel Market Equilibrium Model for Natural Gas Pipeline Network Operations: Convex Relaxations
and Single-level Reformulations", arXiv:2610.14339 (2026-10-09),
https://arxiv.org/abs/2610.14339. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements, network formulations, and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Bilevel.DualReformulation
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2610_14339.GasNetwork

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Convex Surrogate, Compressor Elimination, and Weymouth Relaxation

Formalizes Section `\ref{sec:relax}` of Dey–Jalilzadeh–Yazdandoost Hamedani–Kazi–Zlotnik
(*A Bilevel Market Equilibrium Model for Natural Gas Pipeline Network Operations: Convex Relaxations
and Single-level Reformulations*, `arXiv:2610.14339`), including:

1. **Convex compressor surrogate objective (`surrLowerObj`, )**:
   pressure-difference surrogate `\tilde Φ_l(y) = β_c ∑_{c ∈ C} (Π_{dst c} - Π_{src c})` with
   convexity, `C^∞` smoothness, and differentiability.
2. **Exact compressor ratio elimination**: under positive suction
   pressures `Π_{src c} > 0`, projecting out `α_c ∈ [1, α^{max}]` yields the exact affine
   inequalities `Π_{src c} - Π_{dst c} ≤ 0` and `Π_{dst c} - α^{max} Π_{src c} ≤ 0`, together
   with a zero-pressure sharpness counterexample.
3. **Fixed-direction restriction (`IsFixedDirExactFeasible`, `fixedDirFlowPressureSet`)**:
   restriction  (`𝕐_{fd}(x) ⊆ 𝕐_{ex}(x)`) and a concrete
   bidirectional-flow strictness witness (`twoNodeBidirNet`).
4. **Forward-flow Weymouth convex hull & rotated second-order cone**: exact identity `convexHull
ℝ (forwardWeymouthGraph ω fbar) =
   forwardWeymouthEnvelope ω fbar` for `ω ≥ 0, fbar ≥ 0`, strict interior witness matching
   Figure `\ref{fig:envelope}(b)`, and equivalence with `ProperCone.rotatedSecondOrderCone ℝ`.
5. **Parametric convex relaxed follower (`relaxedGasProgram`, –
   )**: `GasEqIdx N` (`N ⊕ Unit`), `GasIneqIdx N P C`, `gasEqCon`,
   `gasIneqCon`, `relaxedFollowerResponse` (`𝕊_{rel}(x)`), `bilevelRelaxedFeasibleSet`, convexity,
   `C^∞` differentiability, continuous-affinity proofs, and non-vacuity on `threeNodeGasNetwork`.

## Main declarations

- `GasMarket.GasMarketNetwork.surrLowerObj`,
  `GasMarket.GasMarketNetwork.convexOn_surrLowerObj`,
  `GasMarket.GasMarketNetwork.contDiff_surrLowerObj`,
  `GasMarket.GasMarketNetwork.differentiable_surrLowerObj`.
- `GasMarket.exists_compRatio_iff_affine`,
  `GasMarket.GasMarketNetwork.exists_compRatios_iff_affine`,
  `GasMarket.not_exists_compRatio_zero_pressure`.
- `GasMarket.GasMarketNetwork.IsFixedDirExactFeasible`,
  `GasMarket.GasMarketNetwork.fixedDirFlowPressureSet`,
  `GasMarket.GasMarketNetwork.fixedDirFlowPressureSet_subset_exactFlowPressureSet`,
  `GasMarket.twoNodeBidirNet`, `GasMarket.twoNodeBidirNet_strict_subset`.
- `GasMarket.forwardWeymouthGraph`, `GasMarket.forwardWeymouthEnvelope`,
  `GasMarket.convexHull_forwardWeymouthGraph_eq`,
  `GasMarket.forwardWeymouthEnvelope_strict_interior_witness`,
  `GasMarket.weymouthSocVec`, `GasMarket.mem_rotatedSecondOrderCone_weymouth_iff`.
- `GasMarket.GasEqIdx`, `GasMarket.GasIneqIdx`, `GasMarket.GasMarketNetwork.gasEqCon`,
  `GasMarket.GasMarketNetwork.gasIneqCon`, `GasMarket.GasMarketNetwork.IsRelaxedNetworkFeasible`,
  `GasMarket.GasMarketNetwork.relaxedFlowPressureSet`,
  `GasMarket.GasMarketNetwork.fixedDirFlowPressureSet_subset_relaxedFlowPressureSet`,
  `GasMarket.GasMarketNetwork.relaxedGasProgram`,
  `GasMarket.GasMarketNetwork.relaxedFollowerResponse`,
  `GasMarket.GasMarketNetwork.bilevelRelaxedFeasibleSet`,
  `GasMarket.GasMarketNetwork.convexOn_gasIneqCon`,
  `GasMarket.GasMarketNetwork.contDiff_gasIneqCon`,
  `GasMarket.GasMarketNetwork.differentiable_gasIneqCon`,
  `GasMarket.GasMarketNetwork.affine_gasEqCon`,
  `GasMarket.threeNodeGasNetwork_relaxed_witness`.

## Source correspondence (`root.tex`)

- Section 3.1: `surrLowerObj` and convexity/smoothness theorems.
- Section 3.2: `exists_compRatio_iff_affine`,
  `exists_compRatios_iff_affine`, `not_exists_compRatio_zero_pressure`.
- Section 3.3.1: `IsFixedDirExactFeasible`, `fixedDirFlowPressureSet`,
  `fixedDirFlowPressureSet_subset_exactFlowPressureSet`, `twoNodeBidirNet_strict_subset`.
- Section 3.3.2 (, , –
  ): `convexHull_forwardWeymouthGraph_eq`,
  `mem_rotatedSecondOrderCone_weymouth_iff`, `gasEqCon`, `gasIneqCon`, `relaxedGasProgram`,
  `relaxedFollowerResponse`, `bilevelRelaxedFeasibleSet`.

## Formalization Notes

None in this section. Note that `H(x, y)` in  includes `|N| + 1` rows
(`N ⊕ Unit`: `|N|` nodal flow balances plus the slack-node pressure equality `Π_s - K = 0`).
-/

@[expose] public section

open Matrix Set Optimization.Bilevel PaperLib
open scoped BigOperators

namespace GasMarket

/-! ### 1. Coordinate Linear Maps on NetworkState and Surrogate Objective -/

section SurrogateObjective

variable {N G D P C : Type*}

/-- Convex surrogate compressor objective:
`\tilde Φ_l(y) = β_c ∑_{c ∈ C} (Π_{dst c} - Π_{src c})`. -/
def GasMarketNetwork.surrLowerObj [Fintype C] (net : GasMarketNetwork N G D P C)
    (y : NetworkState P C N) : ℝ :=
  net.surrScale * ∑ c : C, (y.snd (net.compDst c) - y.snd (net.compSrc c))

theorem GasMarketNetwork.surrLowerObj_def [Fintype C] (net : GasMarketNetwork N G D P C)
    (y : NetworkState P C N) :
    net.surrLowerObj y =
      net.surrScale * ∑ c : C, (y.snd (net.compDst c) - y.snd (net.compSrc c)) := rfl

/-- Additivity of `surrLowerObj` (when `surrScale` is kept fixed). -/
theorem GasMarketNetwork.surrLowerObj_add [Fintype C] (net : GasMarketNetwork N G D P C)
    (y₁ y₂ : NetworkState P C N) :
    net.surrLowerObj (y₁ + y₂) = net.surrLowerObj y₁ + net.surrLowerObj y₂ := by
  simp only [surrLowerObj_def, WithLp.add_snd, PiLp.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Homogeneity of `surrLowerObj`. -/
theorem GasMarketNetwork.surrLowerObj_smul [Fintype C] (net : GasMarketNetwork N G D P C)
    (a : ℝ) (y : NetworkState P C N) :
    net.surrLowerObj (a • y) = a * net.surrLowerObj y := by
  simp only [surrLowerObj_def, WithLp.smul_snd, PiLp.smul_apply, smul_eq_mul]
  have hsum : ∑ c : C, (a * y.snd (net.compDst c) - a * y.snd (net.compSrc c)) =
      a * ∑ c : C, (y.snd (net.compDst c) - y.snd (net.compSrc c)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hsum]; ring

/-- Global convexity of the linear surrogate objective `surrLowerObj` on `NetworkState P C N`. -/
theorem GasMarketNetwork.convexOn_surrLowerObj [Fintype C] (net : GasMarketNetwork N G D P C) :
    ConvexOn ℝ Set.univ net.surrLowerObj := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  rw [net.surrLowerObj_add, net.surrLowerObj_smul, net.surrLowerObj_smul]
  rfl

section SmoothSurrogate

private noncomputable def flowCoordCLM (e : P ⊕ C) : NetworkState P C N →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) e).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (P ⊕ C)) (EuclideanSpace ℝ N)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (P ⊕ C)) (EuclideanSpace ℝ N)).toContinuousLinearMap)

private noncomputable def pressCoordCLM (n : N) : NetworkState P C N →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) n).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (P ⊕ C)) (EuclideanSpace ℝ N)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (P ⊕ C)) (EuclideanSpace ℝ N)).toContinuousLinearMap)

private lemma flowCoordCLM_apply (e : P ⊕ C) (y : NetworkState P C N) :
    flowCoordCLM e y = y.fst e := rfl

private lemma pressCoordCLM_apply (n : N) (y : NetworkState P C N) :
    pressCoordCLM n y = y.snd n := rfl

private lemma contDiff_flow_coord [Fintype P] [Fintype C] [Fintype N] (e : P ⊕ C) :
    ContDiff ℝ ⊤ (fun y : NetworkState P C N ↦ y.fst e) := by
  have heq : (fun y : NetworkState P C N ↦ y.fst e) =
      fun y ↦ flowCoordCLM (N := N) (P := P) (C := C) e y := rfl
  rw [heq]
  exact (flowCoordCLM (N := N) (P := P) (C := C) e).contDiff

private lemma contDiff_press_coord [Fintype P] [Fintype C] [Fintype N] (n : N) :
    ContDiff ℝ ⊤ (fun y : NetworkState P C N ↦ y.snd n) := by
  have heq : (fun y : NetworkState P C N ↦ y.snd n) =
      fun y ↦ pressCoordCLM (P := P) (C := C) (N := N) n y := rfl
  rw [heq]
  exact (pressCoordCLM (P := P) (C := C) (N := N) n).contDiff

private noncomputable def surrLowerCLM [Fintype C] (net : GasMarketNetwork N G D P C) :
    NetworkState P C N →L[ℝ] ℝ :=
  net.surrScale • ∑ c : C, (pressCoordCLM (net.compDst c) - pressCoordCLM (net.compSrc c))

private lemma surrLowerCLM_apply [Fintype C] (net : GasMarketNetwork N G D P C)
    (y : NetworkState P C N) : surrLowerCLM net y = net.surrLowerObj y := by
  simp only [surrLowerCLM, smul_apply, sum_apply, sub_apply, pressCoordCLM_apply, smul_eq_mul,
    GasMarketNetwork.surrLowerObj_def]

/-- Global `C^∞` smoothness of `surrLowerObj`. -/
theorem GasMarketNetwork.contDiff_surrLowerObj [Fintype P] [Fintype C] [Fintype N]
    (net : GasMarketNetwork N G D P C) : ContDiff ℝ ⊤ net.surrLowerObj := by
  have heq : net.surrLowerObj = fun y ↦ surrLowerCLM net y :=
    funext fun y ↦ (surrLowerCLM_apply net y).symm
  rw [heq]
  exact (surrLowerCLM net).contDiff

/-- Global Fréchet differentiability of `surrLowerObj`. -/
theorem GasMarketNetwork.differentiable_surrLowerObj [Finite P] [Fintype C] [Finite N]
    (net : GasMarketNetwork N G D P C) : Differentiable ℝ net.surrLowerObj := by
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite N
  exact net.contDiff_surrLowerObj.differentiable (by decide)

end SmoothSurrogate

end SurrogateObjective

/-! ### 2. Equivalent Affine Compressor Constraints -/

section CompressorElimination

/-- Single-compressor ratio elimination: when `π_i > 0`, there exists `α ∈ [1, αMax]` with
`π_j = α π_i` iff `π_i - π_j ≤ 0` and `π_j - αMax * π_i ≤ 0`. -/
theorem exists_compRatio_iff_affine {αMax pi_i pi_j : ℝ} (hpi : 0 < pi_i) :
    (∃ α : ℝ, pi_j - α * pi_i = 0 ∧ 1 ≤ α ∧ α ≤ αMax) ↔
      pi_i - pi_j ≤ 0 ∧ pi_j - αMax * pi_i ≤ 0 := by
  constructor
  · rintro ⟨α, hα, h1, h2⟩
    have hmul : pi_j = α * pi_i := sub_eq_zero.1 hα
    rw [hmul]
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨pi_j / pi_i, ?_, (one_le_div hpi).2 (by linarith), (div_le_iff₀ hpi).2 (by linarith)⟩
    rw [div_mul_cancel₀ _ hpi.ne', sub_self]

/-- Network-wide compressor ratio elimination under strictly positive compressor suction pressures
`Π_{src c} > 0`. -/
theorem GasMarketNetwork.exists_compRatios_iff_affine {N G D P C : Type*}
    (net : GasMarketNetwork N G D P C) (y : NetworkState P C N)
    (hpos : ∀ c : C, 0 < y.snd (net.compSrc c)) :
    (∃ α : C → ℝ, ∀ c : C,
        y.snd (net.compDst c) - α c * y.snd (net.compSrc c) = 0 ∧
          1 ≤ α c ∧ α c ≤ net.compRatioMax) ↔
      (∀ c : C,
        y.snd (net.compSrc c) - y.snd (net.compDst c) ≤ 0 ∧
          y.snd (net.compDst c) - net.compRatioMax * y.snd (net.compSrc c) ≤ 0) := by
  constructor
  · rintro ⟨α, hα⟩ c
    exact (exists_compRatio_iff_affine (hpos c)).1 ⟨α c, hα c⟩
  · intro haff
    have hex : ∀ c : C, ∃ α : ℝ,
        y.snd (net.compDst c) - α * y.snd (net.compSrc c) = 0 ∧
          1 ≤ α ∧ α ≤ net.compRatioMax := fun c ↦
      (exists_compRatio_iff_affine (hpos c)).2 (haff c)
    exact ⟨fun c ↦ Classical.choose (hex c), fun c ↦ Classical.choose_spec (hex c)⟩

/-- Positivity sharpness: at zero suction pressure `Π_i = 0` with `Π_j = 0` and `αMax = 0`, the
affine bounds hold while no ratio `α ∈ [1, 0]` exists. -/
theorem not_exists_compRatio_zero_pressure :
    (0 : ℝ) - 0 ≤ 0 ∧ (0 : ℝ) - 0 * 0 ≤ 0 ∧
      ¬ ∃ α : ℝ, (0 : ℝ) - α * 0 = 0 ∧ 1 ≤ α ∧ α ≤ 0 := by
  refine ⟨by norm_num, by norm_num, fun ⟨α, _, h1, h0⟩ ↦ by linarith⟩

end CompressorElimination

/-! ### 3. Fixed-Direction Restriction and Strictness Witness -/

section FixedDirection

variable {N G D P C : Type*} [Fintype G] [Fintype D] [Fintype P] [Fintype C]

/-- Fixed-direction exact lower-level optimal gas flow feasibility, restricting every pipe flow to
`0 ≤ f_p ≤ \overline{f}_p` and selecting the forward quadratic branch `Π_i - Π_j = ω_p f_p^2`. -/
def GasMarketNetwork.IsFixedDirExactFeasible (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) (y : NetworkState P C N) (α : C → ℝ) : Prop :=
  (net.incidenceMatrix *ᵥ y.fst =
    net.prodPlacementMatrix *ᵥ x.1 - net.consPlacementMatrix *ᵥ x.2) ∧
  (∀ p : P, y.snd (net.pipeSrc p) - y.snd (net.pipeDst p) =
    net.resistance p * (y.fst (Sum.inl p)) ^ 2) ∧
  (∀ c : C, y.snd (net.compDst c) - α c * y.snd (net.compSrc c) = 0 ∧
    1 ≤ α c ∧ α c ≤ net.compRatioMax) ∧
  (y.snd net.slackNode = net.slackSqPressure) ∧
  (∀ p : P, 0 ≤ y.fst (Sum.inl p) ∧ y.fst (Sum.inl p) ≤ net.pipeCap p) ∧
  (∀ c : C, 0 ≤ y.fst (Sum.inr c) ∧ y.fst (Sum.inr c) ≤ net.compCap c) ∧
  (∀ n : N, net.sqPressMin n ≤ y.snd n ∧ y.snd n ≤ net.sqPressMax n)

theorem GasMarketNetwork.isFixedDirExactFeasible_def (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) (y : NetworkState P C N) (α : C → ℝ) :
    net.IsFixedDirExactFeasible x y α =
      ((net.incidenceMatrix *ᵥ y.fst =
        net.prodPlacementMatrix *ᵥ x.1 - net.consPlacementMatrix *ᵥ x.2) ∧
       (∀ p : P, y.snd (net.pipeSrc p) - y.snd (net.pipeDst p) =
        net.resistance p * (y.fst (Sum.inl p)) ^ 2) ∧
       (∀ c : C, y.snd (net.compDst c) - α c * y.snd (net.compSrc c) = 0 ∧
        1 ≤ α c ∧ α c ≤ net.compRatioMax) ∧
       (y.snd net.slackNode = net.slackSqPressure) ∧
       (∀ p : P, 0 ≤ y.fst (Sum.inl p) ∧ y.fst (Sum.inl p) ≤ net.pipeCap p) ∧
       (∀ c : C, 0 ≤ y.fst (Sum.inr c) ∧ y.fst (Sum.inr c) ≤ net.compCap c) ∧
       (∀ n : N, net.sqPressMin n ≤ y.snd n ∧ y.snd n ≤ net.sqPressMax n)) := rfl

/-- Fixed-direction exact feasibility is equivalent to exact feasibility plus nonnegativity of all
pipe flows (`f_p ≥ 0`). -/
theorem GasMarketNetwork.isFixedDirExactFeasible_iff_isExactNetworkFeasible_and_nonneg
    (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D)
    (y : NetworkState P C N) (α : C → ℝ) :
    net.IsFixedDirExactFeasible x y α ↔
      net.IsExactNetworkFeasible x y α ∧ ∀ p : P, 0 ≤ y.fst (Sum.inl p) := by
  constructor
  · rintro ⟨hbal, hweym, hcomp, hslack, hpf, hcf, hpr⟩
    refine ⟨⟨hbal, fun p ↦ ?_, hcomp, hslack, fun p ↦ ⟨?_, (hpf p).2⟩, hcf, hpr⟩,
      fun p ↦ (hpf p).1⟩
    · rw [IsothermalFlow.signedSq_of_nonneg (hpf p).1]; exact hweym p
    · linarith [(hpf p).1, (hpf p).2]
  · rintro ⟨⟨hbal, hweym, hcomp, hslack, hpf, hcf, hpr⟩, hnn⟩
    refine ⟨hbal, fun p ↦ ?_, hcomp, hslack, fun p ↦ ⟨hnn p, (hpf p).2⟩, hcf, hpr⟩
    rw [← IsothermalFlow.signedSq_of_nonneg (hnn p)]; exact hweym p

/-- Fixed-direction exact flow–pressure feasible set `𝕐_{fd}(x)` projected onto `(f, Π)`. -/
def GasMarketNetwork.fixedDirFlowPressureSet (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) : Set (NetworkState P C N) :=
  {y | ∃ α : C → ℝ, net.IsFixedDirExactFeasible x y α}

theorem GasMarketNetwork.fixedDirFlowPressureSet_def (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) :
    net.fixedDirFlowPressureSet x = {y | ∃ α : C → ℝ, net.IsFixedDirExactFeasible x y α} := rfl

@[simp, grind =] theorem GasMarketNetwork.mem_fixedDirFlowPressureSet_iff
    (net : GasMarketNetwork N G D P C) {x : UpperAlloc G D} {y : NetworkState P C N} :
    y ∈ net.fixedDirFlowPressureSet x ↔ ∃ α : C → ℝ, net.IsFixedDirExactFeasible x y α := Iff.rfl

/-- Inclusion `𝕐_{fd}(x) ⊆ 𝕐_{ex}(x)`: fixing pipe directions restricts the exact feasible set. -/
theorem GasMarketNetwork.fixedDirFlowPressureSet_subset_exactFlowPressureSet
    (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D) :
    net.fixedDirFlowPressureSet x ⊆ net.exactFlowPressureSet x := by
  rintro y ⟨α, hfd⟩
  exact ⟨α, ((net.isFixedDirExactFeasible_iff_isExactNetworkFeasible_and_nonneg x y α).1 hfd).1⟩

/-- Two-node single-pipe network (`0 → 1`) with consumer at `0` and producer at `1`, demonstrating
that fixed-direction feasibility can be strictly smaller than bidirectional exact feasibility. -/
noncomputable def twoNodeBidirNet :
    GasMarketNetwork (Fin 2) (Fin 1) (Fin 1) (Fin 1) Empty where
  prodNode := fun _ ↦ 1
  consNode := fun _ ↦ 0
  pipeSrc := fun _ ↦ 0
  pipeDst := fun _ ↦ 1
  resistance := fun _ ↦ 1
  pipeCap := fun _ ↦ 2
  compSrc := isEmptyElim
  compDst := isEmptyElim
  compCap := isEmptyElim
  compRatioMax := 2
  slackNode := 0
  slackSqPressure := 4
  prodMin := fun _ ↦ 0
  prodMax := fun _ ↦ 2
  consMin := fun _ ↦ 0
  consMax := fun _ ↦ 2
  sqPressMin := fun _ ↦ 1
  sqPressMax := fun _ ↦ 9
  prodCost := fun _ g ↦ g
  consVal := fun _ d ↦ 2 * d
  tariffParam := 0
  tariffRate := 1
  elecRate := 1
  isotropicExp := 1 / 4
  surrScale := 1

/-- Strictness witness for fixed-direction restriction: at `x = (1, 1)` on `twoNodeBidirNet`,
`fixedDirFlowPressureSet` is empty while `exactFlowPressureSet` contains reverse pipe flow
`f = -1`. -/
theorem twoNodeBidirNet_strict_subset :
    let x : UpperAlloc (Fin 1) (Fin 1) := (fun _ ↦ 1, fun _ ↦ 1)
    twoNodeBidirNet.fixedDirFlowPressureSet x = ∅ ∧
      (twoNodeBidirNet.exactFlowPressureSet x).Nonempty := by
  intro x
  refine ⟨Set.eq_empty_iff_forall_notMem.2 fun y ⟨_, hfd⟩ ↦ ?_, ?_⟩
  · have hbal0 : y.fst (Sum.inl 0) = -1 := by
      have h0 := congrFun hfd.1 0
      simp only [GasMarketNetwork.incidenceMatrix_def, GasMarketNetwork.prodPlacementMatrix_def,
        GasMarketNetwork.consPlacementMatrix_def, twoNodeBidirNet, mulVec, dotProduct,
        Fintype.sum_sum_type, Fintype.sum_empty, add_zero, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Pi.sub_apply, x] at h0
      simpa using h0
    have hnn := (hfd.2.2.2.2.1 0).1
    linarith
  · let y : NetworkState (Fin 1) Empty (Fin 2) :=
      WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim (fun _ ↦ -1) isEmptyElim), WithLp.toLp 2 ![4, 5])
    refine ⟨y, isEmptyElim, ?_, fun p ↦ ?_, isEmptyElim, rfl, fun p ↦ ?_, isEmptyElim, fun n ↦ ?_⟩
    · ext n
      fin_cases n <;>
        simp [GasMarketNetwork.incidenceMatrix_def, GasMarketNetwork.prodPlacementMatrix_def,
          GasMarketNetwork.consPlacementMatrix_def, twoNodeBidirNet, mulVec, dotProduct, x, y]
    · fin_cases p
      have hs : IsothermalFlow.signedSq (-1 : ℝ) = -1 := by
        rw [IsothermalFlow.signedSq_of_nonpos (by norm_num)]; norm_num
      change (4 : ℝ) - 5 = 1 * IsothermalFlow.signedSq (-1 : ℝ)
      rw [hs]; norm_num
    · fin_cases p; change -(2 : ℝ) ≤ -1 ∧ (-1 : ℝ) ≤ 2; norm_num
    · fin_cases n <;> simp [twoNodeBidirNet, y] <;> norm_num

end FixedDirection

/-! ### 4. Forward-Flow Weymouth Convex Hull and Rotated Second-Order Cone -/

section WeymouthConvexHullAndSOC

/-- Isolated forward-flow Weymouth equality graph `{(f, Δ) | 0 ≤ f ≤ fbar ∧ Δ = ω f^2}`. -/
def forwardWeymouthGraph (ω fbar : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ fbar ∧ p.2 = ω * p.1 ^ 2}

/-- Forward-flow Weymouth convex envelope `{(f, Δ) | 0 ≤ f ≤ fbar ∧ ω f^2 ≤ Δ ≤ ω fbar f}`. -/
def forwardWeymouthEnvelope (ω fbar : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ fbar ∧ ω * p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ ω * fbar * p.1}

theorem forwardWeymouthGraph_def (ω fbar : ℝ) :
    forwardWeymouthGraph ω fbar = {p | 0 ≤ p.1 ∧ p.1 ≤ fbar ∧ p.2 = ω * p.1 ^ 2} := rfl

theorem forwardWeymouthEnvelope_def (ω fbar : ℝ) :
    forwardWeymouthEnvelope ω fbar =
      {p | 0 ≤ p.1 ∧ p.1 ≤ fbar ∧ ω * p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ ω * fbar * p.1} := rfl

@[simp, grind =] theorem mem_forwardWeymouthGraph_iff {ω fbar : ℝ} {p : ℝ × ℝ} :
    p ∈ forwardWeymouthGraph ω fbar ↔ 0 ≤ p.1 ∧ p.1 ≤ fbar ∧ p.2 = ω * p.1 ^ 2 := Iff.rfl

@[simp, grind =] theorem mem_forwardWeymouthEnvelope_iff {ω fbar : ℝ} {p : ℝ × ℝ} :
    p ∈ forwardWeymouthEnvelope ω fbar ↔
      0 ≤ p.1 ∧ p.1 ≤ fbar ∧ ω * p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ ω * fbar * p.1 := Iff.rfl

/-- Convexity of `forwardWeymouthEnvelope ω fbar` for any nonnegative resistance `ω ≥ 0`. -/
theorem convex_forwardWeymouthEnvelope {ω : ℝ} (hω : 0 ≤ ω) (fbar : ℝ) :
    Convex ℝ (forwardWeymouthEnvelope ω fbar) := by
  rintro ⟨f₁, Δ₁⟩ ⟨hf₁0, hf₁b, hlb₁, hub₁⟩ ⟨f₂, Δ₂⟩ ⟨hf₂0, hf₂b, hlb₂, hub₂⟩ a b ha hb hab
  dsimp only at hf₁0 hf₁b hlb₁ hub₁ hf₂0 hf₂b hlb₂ hub₂
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mem_forwardWeymouthEnvelope_iff]
  have hconv_sq : (a * f₁ + b * f₂) ^ 2 ≤ a * f₁ ^ 2 + b * f₂ ^ 2 := by
    have hdiff : (a * f₁ ^ 2 + b * f₂ ^ 2) - (a * f₁ + b * f₂) ^ 2 =
        a * b * (f₁ - f₂) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (f₁ - f₂))]
  have h1 : 0 ≤ a * f₁ + b * f₂ := by nlinarith
  have hfb_eq : a * fbar + b * fbar = fbar := by linear_combination fbar * hab
  have h2 : a * f₁ + b * f₂ ≤ fbar := by nlinarith
  have h3 : ω * (a * f₁ + b * f₂) ^ 2 ≤ a * Δ₁ + b * Δ₂ := by
    calc ω * (a * f₁ + b * f₂) ^ 2
        ≤ ω * (a * f₁ ^ 2 + b * f₂ ^ 2) := mul_le_mul_of_nonneg_left hconv_sq hω
      _ = a * (ω * f₁ ^ 2) + b * (ω * f₂ ^ 2) := by ring
      _ ≤ a * Δ₁ + b * Δ₂ := add_le_add (mul_le_mul_of_nonneg_left hlb₁ ha)
          (mul_le_mul_of_nonneg_left hlb₂ hb)
  have h4 : a * Δ₁ + b * Δ₂ ≤ ω * fbar * (a * f₁ + b * f₂) := by nlinarith
  exact ⟨h1, h2, h3, h4⟩

/-- Exact convex hull characterization: for `ω ≥ 0` and `fbar ≥ 0`,
`convexHull ℝ (forwardWeymouthGraph ω fbar) = forwardWeymouthEnvelope ω fbar`. -/
theorem convexHull_forwardWeymouthGraph_eq {ω fbar : ℝ} (hω : 0 ≤ ω) (hfbar : 0 ≤ fbar) :
    convexHull ℝ (forwardWeymouthGraph ω fbar) = forwardWeymouthEnvelope ω fbar := by
  refine subset_antisymm (convexHull_min ?_ (convex_forwardWeymouthEnvelope hω fbar)) ?_
  · rintro ⟨f, Δ⟩ ⟨hf0, hfb, hΔ⟩
    dsimp only at hf0 hfb hΔ
    subst hΔ
    exact ⟨hf0, hfb, le_rfl, by nlinarith [mul_nonneg hω hf0]⟩
  · rintro ⟨f, Δ⟩ ⟨hf0, hfb, hlb, hub⟩
    dsimp only at hf0 hfb hlb hub
    rcases eq_or_lt_of_le hfbar with rfl | hfbar_pos
    · have hf0' : f = 0 := le_antisymm hfb hf0
      subst hf0'
      have hΔ : Δ = 0 := le_antisymm (by simpa using hub) (by simpa using hlb)
      subst hΔ
      exact subset_convexHull ℝ _ ⟨le_rfl, le_rfl, by ring⟩
    · have h0_mem : (0, 0) ∈ forwardWeymouthGraph ω fbar :=
        ⟨le_rfl, hfbar_pos.le, by ring⟩
      have hb_mem : (fbar, ω * fbar ^ 2) ∈ forwardWeymouthGraph ω fbar :=
        ⟨hfbar_pos.le, le_rfl, rfl⟩
      have hseg_chord := segment_subset_convexHull (𝕜 := ℝ) h0_mem hb_mem
      have hchord_mem : (f, ω * fbar * f) ∈ convexHull ℝ (forwardWeymouthGraph ω fbar) := by
        refine hseg_chord ⟨1 - f / fbar, f / fbar, sub_nonneg.2 ((div_le_one hfbar_pos).2 hfb),
          div_nonneg hf0 hfbar_pos.le, by ring, ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, mul_zero, zero_add] <;> field_simp [hfbar_pos.ne']
      have hlow_mem : (f, ω * f ^ 2) ∈ convexHull ℝ (forwardWeymouthGraph ω fbar) :=
        subset_convexHull ℝ _ ⟨hf0, hfb, rfl⟩
      rcases eq_or_lt_of_le (show ω * f ^ 2 ≤ ω * fbar * f by nlinarith [mul_nonneg hω hf0])
        with heq | hlt
      · have hΔ : Δ = ω * f ^ 2 := le_antisymm (hub.trans_eq heq.symm) hlb
        exact hΔ ▸ hlow_mem
      · have hseg_vert := (convex_convexHull ℝ (forwardWeymouthGraph ω fbar)).segment_subset
          hlow_mem hchord_mem
        refine hseg_vert ⟨1 - (Δ - ω * f ^ 2) / (ω * fbar * f - ω * f ^ 2),
          (Δ - ω * f ^ 2) / (ω * fbar * f - ω * f ^ 2),
          sub_nonneg.2 ((div_le_one (sub_pos.2 hlt)).2 (by linarith)),
          div_nonneg (sub_nonneg.2 hlb) (sub_nonneg.2 hlt.le), by ring, ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        · ring
        · have hne : ω * fbar * f - ω * f ^ 2 ≠ 0 := (sub_pos.2 hlt).ne'
          calc (1 - (Δ - ω * f ^ 2) / (ω * fbar * f - ω * f ^ 2)) * (ω * f ^ 2) +
                (Δ - ω * f ^ 2) / (ω * fbar * f - ω * f ^ 2) * (ω * fbar * f)
              = ω * f ^ 2 +
                  (Δ - ω * f ^ 2) / (ω * fbar * f - ω * f ^ 2) * (ω * fbar * f - ω * f ^ 2) := by
                ring
            _ = ω * f ^ 2 + (Δ - ω * f ^ 2) := by rw [div_mul_cancel₀ _ hne]
            _ = Δ := by ring

/-- Strict interior witness for `ω = fbar = 1`: `(1/2, 3/8)` lies in the convex envelope
`forwardWeymouthEnvelope 1 1` while strictly violating the Weymouth equality
`forwardWeymouthGraph 1 1`. -/
theorem forwardWeymouthEnvelope_strict_interior_witness :
    (1 / 2, 3 / 8) ∈ forwardWeymouthEnvelope 1 1 ∧
      (1 / 2, 3 / 8) ∉ forwardWeymouthGraph 1 1 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, fun h ↦ ?_⟩
  have heq : (3 / 8 : ℝ) = 1 * (1 / 2) ^ 2 := h.2.2
  norm_num at heq

/-- Vector `(Δ, 1/2, √ω * f)` in `WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)` encoding the quadratic Weymouth
lower bound in the rotated second-order cone. -/
noncomputable def weymouthSocVec (ω f Δ : ℝ) : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  WithLp.toLp 2 (WithLp.toLp 2 (Δ, (1 / 2 : ℝ)), Real.sqrt ω * f)

theorem weymouthSocVec_def (ω f Δ : ℝ) :
    weymouthSocVec ω f Δ = WithLp.toLp 2 (WithLp.toLp 2 (Δ, (1 / 2 : ℝ)), Real.sqrt ω * f) := rfl

/-- Exact rotated second-order cone representation: for `ω ≥ 0`,
`weymouthSocVec ω f Δ ∈ ProperCone.rotatedSecondOrderCone ℝ` iff `ω * f ^ 2 ≤ Δ`. -/
theorem mem_rotatedSecondOrderCone_weymouth_iff {ω : ℝ} (hω : 0 ≤ ω)
    (f Δ : ℝ) :
    weymouthSocVec ω f Δ ∈ ProperCone.rotatedSecondOrderCone ℝ ↔ ω * f ^ 2 ≤ Δ := by
  rw [← SetLike.mem_coe, ProperCone.rotatedSecondOrderCone_def, Set.mem_ofPred_eq,
    weymouthSocVec_def]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt hω]
  have h1 : (2 : ℝ) * Δ * (1 / 2) = Δ := by ring
  rw [h1]
  refine ⟨fun ⟨_, _, hle⟩ ↦ hle, fun hle ↦
    ⟨(mul_nonneg hω (sq_nonneg f)).trans hle, by norm_num, hle⟩⟩

end WeymouthConvexHullAndSOC

/-! ### 5. Relaxed Gas Market ParamProgram, Smoothness, Convexity, and Affinity -/

section RelaxedParamProgram

/-- Equality index set `N ⊕ Unit` for the relaxed lower-level network constraints, comprising the
`|N|` nodal flow balances (`Sum.inl n`) and the slack-node squared-pressure equation
(`Sum.inr ()`). -/
abbrev GasEqIdx (N : Type*) := N ⊕ Unit

/-- Eight-block inequality index set for the relaxed lower-level network constraints. -/
inductive GasIneqIdx (N P C : Type*) where
  /-- Lower Weymouth envelope `ω_p f_p^2 - Π_{src p} + Π_{dst p} ≤ 0`. -/
  | weymouthLower : P → GasIneqIdx N P C
  /-- Upper Weymouth secant envelope `Π_{src p} - Π_{dst p} - ω_p f̄_p f_p ≤ 0`. -/
  | weymouthUpper : P → GasIneqIdx N P C
  /-- Nonnegative edge flow `-f_e ≤ 0`. -/
  | flowNonneg : P ⊕ C → GasIneqIdx N P C
  /-- Edge flow upper capacity `f_e - f̄_e ≤ 0`. -/
  | flowCap : P ⊕ C → GasIneqIdx N P C
  /-- Lower nodal squared-pressure bound `Π̲_n - Π_n ≤ 0`. -/
  | pressMin : N → GasIneqIdx N P C
  /-- Upper nodal squared-pressure bound `Π_n - Π̄_n ≤ 0`. -/
  | pressMax : N → GasIneqIdx N P C
  /-- Compressor minimum pressure ratio (`α ≥ 1`) `Π_{src c} - Π_{dst c} ≤ 0`. -/
  | compMin : C → GasIneqIdx N P C
  /-- Compressor maximum pressure ratio (`α ≤ α^{max}`) `Π_{dst c} - α^{max} Π_{src c} ≤ 0`. -/
  | compMax : C → GasIneqIdx N P C

/-- Explicit equivalence between `GasIneqIdx N P C` and the nested sum type. -/
def gasIneqIdxEquiv (N P C : Type*) :
    GasIneqIdx N P C ≃ P ⊕ P ⊕ (P ⊕ C) ⊕ (P ⊕ C) ⊕ N ⊕ N ⊕ C ⊕ C where
  toFun
    | .weymouthLower p => Sum.inl p
    | .weymouthUpper p => Sum.inr (Sum.inl p)
    | .flowNonneg e => Sum.inr (Sum.inr (Sum.inl e))
    | .flowCap e => Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))
    | .pressMin n => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))
    | .pressMax n => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))))
    | .compMin c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))))
    | .compMax c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c))))))
  invFun
    | Sum.inl p => .weymouthLower p
    | Sum.inr (Sum.inl p) => .weymouthUpper p
    | Sum.inr (Sum.inr (Sum.inl e)) => .flowNonneg e
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) => .flowCap e
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))) => .pressMin n
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))) => .pressMax n
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))) => .compMin c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))))) => .compMax c
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with p | p | e | e | n | n | c | c <;> rfl

instance instFintypeGasIneqIdx (N P C : Type*) [Fintype N] [Fintype P] [Fintype C] :
    Fintype (GasIneqIdx N P C) :=
  Fintype.ofEquiv _ (gasIneqIdxEquiv N P C).symm

section ProgramDefs

variable {N G D P C : Type*}

/-- Relaxed equality constraint vector `H(x, y)` with `|N| + 1` components
(`A f - B_g g + B_d d` and `Π_s - K`). -/
noncomputable def GasMarketNetwork.gasEqCon [Fintype G] [Fintype D] [Fintype P] [Fintype C]
    (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D) (i : GasEqIdx N)
    (y : NetworkState P C N) : ℝ :=
  match i with
  | Sum.inl n => (net.incidenceMatrix *ᵥ y.fst -
      net.prodPlacementMatrix *ᵥ x.1 + net.consPlacementMatrix *ᵥ x.2) n
  | Sum.inr () => y.snd net.slackNode - net.slackSqPressure

/-- Relaxed inequality constraint vector `G(y)` over `GasIneqIdx N P C`. -/
def GasMarketNetwork.gasIneqCon (net : GasMarketNetwork N G D P C)
    (j : GasIneqIdx N P C) (y : NetworkState P C N) : ℝ :=
  match j with
  | .weymouthLower p =>
      net.resistance p * (y.fst (Sum.inl p)) ^ 2 - y.snd (net.pipeSrc p) + y.snd (net.pipeDst p)
  | .weymouthUpper p =>
      y.snd (net.pipeSrc p) - y.snd (net.pipeDst p) -
        net.resistance p * net.pipeCap p * y.fst (Sum.inl p)
  | .flowNonneg e => -(y.fst e)
  | .flowCap e => y.fst e - net.edgeCap e
  | .pressMin n => net.sqPressMin n - y.snd n
  | .pressMax n => y.snd n - net.sqPressMax n
  | .compMin c => y.snd (net.compSrc c) - y.snd (net.compDst c)
  | .compMax c => y.snd (net.compDst c) - net.compRatioMax * y.snd (net.compSrc c)

@[simp, grind =] theorem GasMarketNetwork.gasEqCon_inl [Fintype G] [Fintype D] [Fintype P]
    [Fintype C] (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D) (n : N)
    (y : NetworkState P C N) :
    net.gasEqCon x (Sum.inl n) y =
      (net.incidenceMatrix *ᵥ y.fst -
        net.prodPlacementMatrix *ᵥ x.1 + net.consPlacementMatrix *ᵥ x.2) n := rfl

@[simp, grind =] theorem GasMarketNetwork.gasEqCon_inr [Fintype G] [Fintype D] [Fintype P]
    [Fintype C] (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D) (y : NetworkState P C N) :
    net.gasEqCon x (Sum.inr ()) y = y.snd net.slackNode - net.slackSqPressure := rfl

@[simp, grind =] theorem GasMarketNetwork.gasIneqCon_weymouthLower
    (net : GasMarketNetwork N G D P C) (p : P) (y : NetworkState P C N) :
    net.gasIneqCon (.weymouthLower p) y =
      net.resistance p * (y.fst (Sum.inl p)) ^ 2 -
        y.snd (net.pipeSrc p) + y.snd (net.pipeDst p) := rfl

@[simp, grind =] theorem GasMarketNetwork.gasIneqCon_weymouthUpper
    (net : GasMarketNetwork N G D P C) (p : P) (y : NetworkState P C N) :
    net.gasIneqCon (.weymouthUpper p) y =
      y.snd (net.pipeSrc p) - y.snd (net.pipeDst p) -
        net.resistance p * net.pipeCap p * y.fst (Sum.inl p) := rfl

@[simp, grind =] theorem GasMarketNetwork.gasIneqCon_flowNonneg (net : GasMarketNetwork N G D P C)
    (e : P ⊕ C) (y : NetworkState P C N) : net.gasIneqCon (.flowNonneg e) y = -(y.fst e) := rfl

@[simp, grind =] theorem GasMarketNetwork.gasIneqCon_flowCap (net : GasMarketNetwork N G D P C)
    (e : P ⊕ C) (y : NetworkState P C N) :
    net.gasIneqCon (.flowCap e) y = y.fst e - net.edgeCap e := rfl

@[simp, grind =] theorem GasMarketNetwork.gasIneqCon_pressMin (net : GasMarketNetwork N G D P C)
    (n : N) (y : NetworkState P C N) :
    net.gasIneqCon (.pressMin n) y = net.sqPressMin n - y.snd n := rfl

@[simp, grind =] theorem GasMarketNetwork.gasIneqCon_pressMax (net : GasMarketNetwork N G D P C)
    (n : N) (y : NetworkState P C N) :
    net.gasIneqCon (.pressMax n) y = y.snd n - net.sqPressMax n := rfl

@[simp, grind =] theorem GasMarketNetwork.gasIneqCon_compMin (net : GasMarketNetwork N G D P C)
    (c : C) (y : NetworkState P C N) :
    net.gasIneqCon (.compMin c) y = y.snd (net.compSrc c) - y.snd (net.compDst c) := rfl

@[simp, grind =] theorem GasMarketNetwork.gasIneqCon_compMax (net : GasMarketNetwork N G D P C)
    (c : C) (y : NetworkState P C N) :
    net.gasIneqCon (.compMax c) y =
      y.snd (net.compDst c) - net.compRatioMax * y.snd (net.compSrc c) := rfl

variable [Fintype G] [Fintype D] [Fintype P] [Fintype C]

/-- Convex relaxed lower-level network feasibility (`H(x, y) = 0` and `G(y) ≤ 0`). -/
def GasMarketNetwork.IsRelaxedNetworkFeasible (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) (y : NetworkState P C N) : Prop :=
  (net.incidenceMatrix *ᵥ y.fst =
    net.prodPlacementMatrix *ᵥ x.1 - net.consPlacementMatrix *ᵥ x.2) ∧
  (∀ p : P,
    net.resistance p * (y.fst (Sum.inl p)) ^ 2 ≤ y.snd (net.pipeSrc p) - y.snd (net.pipeDst p) ∧
    y.snd (net.pipeSrc p) - y.snd (net.pipeDst p) ≤
      net.resistance p * net.pipeCap p * y.fst (Sum.inl p)) ∧
  (∀ c : C, y.snd (net.compSrc c) ≤ y.snd (net.compDst c) ∧
    y.snd (net.compDst c) ≤ net.compRatioMax * y.snd (net.compSrc c)) ∧
  (y.snd net.slackNode = net.slackSqPressure) ∧
  (∀ p : P, 0 ≤ y.fst (Sum.inl p) ∧ y.fst (Sum.inl p) ≤ net.pipeCap p) ∧
  (∀ c : C, 0 ≤ y.fst (Sum.inr c) ∧ y.fst (Sum.inr c) ≤ net.compCap c) ∧
  (∀ n : N, net.sqPressMin n ≤ y.snd n ∧ y.snd n ≤ net.sqPressMax n)

/-- Convex relaxed flow–pressure feasible set `𝕐_{rel}(x)` at upper decision `x`. -/
def GasMarketNetwork.relaxedFlowPressureSet (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) : Set (NetworkState P C N) :=
  {y | net.IsRelaxedNetworkFeasible x y}

theorem GasMarketNetwork.relaxedFlowPressureSet_def (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) :
    net.relaxedFlowPressureSet x = {y | net.IsRelaxedNetworkFeasible x y} := rfl

@[simp, grind =] theorem GasMarketNetwork.mem_relaxedFlowPressureSet_iff
    (net : GasMarketNetwork N G D P C) {x : UpperAlloc G D} {y : NetworkState P C N} :
    y ∈ net.relaxedFlowPressureSet x ↔ net.IsRelaxedNetworkFeasible x y := Iff.rfl

/-- Fixed-direction exact feasible flow–pressure pairs lie in the convex relaxed feasible set
whenever pipe resistances and compressor suction-pressure lower bounds are nonnegative. -/
theorem GasMarketNetwork.fixedDirFlowPressureSet_subset_relaxedFlowPressureSet
    (net : GasMarketNetwork N G D P C) {x : UpperAlloc G D}
    (hω : ∀ p : P, 0 ≤ net.resistance p)
    (hmin : ∀ c : C, 0 ≤ net.sqPressMin (net.compSrc c)) :
    net.fixedDirFlowPressureSet x ⊆ net.relaxedFlowPressureSet x := by
  rintro y ⟨α, hbal, hweym, hcomp, hslack, hpf, hcf, hpr⟩
  refine ⟨hbal, fun p ↦ ?_, fun c ↦ ?_, hslack, hpf, hcf, hpr⟩
  · have hEq := hweym p
    have h0 := (hpf p).1
    have hb := (hpf p).2
    refine ⟨hEq.ge, hEq.le.trans ?_⟩
    nlinarith [hω p, mul_nonneg (hω p) h0]
  · rcases hcomp c with ⟨hEq, h1, h2⟩
    have hdst : y.snd (net.compDst c) = α c * y.snd (net.compSrc c) := sub_eq_zero.1 hEq
    have hsrc0 : 0 ≤ y.snd (net.compSrc c) := (hmin c).trans (hpr (net.compSrc c)).1
    rw [hdst]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Parametric convex lower-level program `ParamProgram` for the relaxed gas market. -/
noncomputable def GasMarketNetwork.relaxedGasProgram (net : GasMarketNetwork N G D P C) :
    ParamProgram (UpperAlloc G D) (NetworkState P C N) (GasIneqIdx N P C) (GasEqIdx N) where
  upperSet := net.upperFeasibleSet
  obj := net.surrLowerObj
  ineqCon := net.gasIneqCon
  eqCon := net.gasEqCon

/-- Exact match between `(net.relaxedGasProgram).IsFollowerFeasible x y` and
`net.IsRelaxedNetworkFeasible x y`. -/
theorem GasMarketNetwork.isFollowerFeasible_relaxedGasProgram_iff
    (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D) (y : NetworkState P C N) :
    net.relaxedGasProgram.IsFollowerFeasible x y ↔ net.IsRelaxedNetworkFeasible x y := by
  constructor
  · rintro ⟨heq, hineq⟩
    simp only [relaxedGasProgram] at heq hineq
    have hbal : net.incidenceMatrix *ᵥ y.fst =
        net.prodPlacementMatrix *ᵥ x.1 - net.consPlacementMatrix *ᵥ x.2 := by
      ext n
      have hn := heq (Sum.inl n)
      simp only [gasEqCon_inl, Pi.add_apply, Pi.sub_apply] at hn
      change (net.incidenceMatrix *ᵥ y.fst) n - (net.prodPlacementMatrix *ᵥ x.1) n +
        (net.consPlacementMatrix *ᵥ x.2) n = 0 at hn
      change (net.incidenceMatrix *ᵥ y.fst) n =
        (net.prodPlacementMatrix *ᵥ x.1) n - (net.consPlacementMatrix *ᵥ x.2) n
      linarith
    have hslack : y.snd net.slackNode = net.slackSqPressure := sub_eq_zero.1 (heq (Sum.inr ()))
    refine ⟨hbal, fun p ↦ ⟨?_, ?_⟩, fun c ↦ ⟨?_, ?_⟩, hslack,
        fun p ↦ ⟨?_, ?_⟩, fun c ↦ ⟨?_, ?_⟩, fun n ↦ ⟨?_, ?_⟩⟩
    · have h := hineq (.weymouthLower p); rw [gasIneqCon_weymouthLower] at h; linarith
    · have h := hineq (.weymouthUpper p); rw [gasIneqCon_weymouthUpper] at h; linarith
    · have h := hineq (.compMin c); rw [gasIneqCon_compMin] at h; linarith
    · have h := hineq (.compMax c); rw [gasIneqCon_compMax] at h; linarith
    · have h := hineq (.flowNonneg (Sum.inl p)); rw [gasIneqCon_flowNonneg] at h; linarith
    · have h := hineq (.flowCap (Sum.inl p))
      rw [gasIneqCon_flowCap, edgeCap_inl] at h; linarith
    · have h := hineq (.flowNonneg (Sum.inr c)); rw [gasIneqCon_flowNonneg] at h; linarith
    · have h := hineq (.flowCap (Sum.inr c))
      rw [gasIneqCon_flowCap, edgeCap_inr] at h; linarith
    · have h := hineq (.pressMin n); rw [gasIneqCon_pressMin] at h; linarith
    · have h := hineq (.pressMax n); rw [gasIneqCon_pressMax] at h; linarith
  · rintro ⟨hbal, hweym, hcomp, hslack, hpf, hcf, hpr⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rcases i with n | u
      · rw [show net.relaxedGasProgram.eqCon x (Sum.inl n) y = net.gasEqCon x (Sum.inl n) y
            from rfl, gasEqCon_inl]
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [congrFun hbal n]
        simp only [Pi.sub_apply]
        ring
      · cases u
        rw [show net.relaxedGasProgram.eqCon x (Sum.inr ()) y = net.gasEqCon x (Sum.inr ()) y
            from rfl, gasEqCon_inr, hslack, sub_self]
    · rcases j with p | p | e | e | n | n | c | c
      · simp only [relaxedGasProgram, gasIneqCon_weymouthLower]; linarith [(hweym p).1]
      · simp only [relaxedGasProgram, gasIneqCon_weymouthUpper]; linarith [(hweym p).2]
      · rcases e with p | c <;> simp only [relaxedGasProgram, gasIneqCon_flowNonneg]
        · linarith [(hpf p).1]
        · linarith [(hcf c).1]
      · rcases e with p | c <;>
          simp only [relaxedGasProgram, gasIneqCon_flowCap, edgeCap_inl, edgeCap_inr]
        · linarith [(hpf p).2]
        · linarith [(hcf c).2]
      · simp only [relaxedGasProgram, gasIneqCon_pressMin]; linarith [(hpr n).1]
      · simp only [relaxedGasProgram, gasIneqCon_pressMax]; linarith [(hpr n).2]
      · simp only [relaxedGasProgram, gasIneqCon_compMin]; linarith [(hcomp c).1]
      · simp only [relaxedGasProgram, gasIneqCon_compMax]; linarith [(hcomp c).2]

/-- Relaxed follower response set `𝕊_{rel}(x) = argmin {Q(y) | y ∈ 𝕐_{rel}(x)}`. -/
def GasMarketNetwork.relaxedFollowerResponse (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) : Set (NetworkState P C N) :=
  {y | net.IsRelaxedNetworkFeasible x y ∧
    ∀ y', net.IsRelaxedNetworkFeasible x y' → net.surrLowerObj y ≤ net.surrLowerObj y'}

theorem GasMarketNetwork.relaxedFollowerResponse_eq (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) :
    net.relaxedFollowerResponse x = net.relaxedGasProgram.followerResponse x := by
  ext y
  simp only [relaxedFollowerResponse, ParamProgram.followerResponse_def, Set.mem_ofPred_eq,
    isFollowerFeasible_relaxedGasProgram_iff]
  rfl

/-- Relaxed bilevel feasible set: `x ∈ 𝕏` and `y ∈ 𝕊_{rel}(x)`. -/
def GasMarketNetwork.bilevelRelaxedFeasibleSet (net : GasMarketNetwork N G D P C) :
    Set (UpperAlloc G D × NetworkState P C N) :=
  {p | net.IsUpperFeasible p.1 ∧ p.2 ∈ net.relaxedFollowerResponse p.1}

theorem GasMarketNetwork.bilevelRelaxedFeasibleSet_eq (net : GasMarketNetwork N G D P C) :
    net.bilevelRelaxedFeasibleSet = net.relaxedGasProgram.bilevelFeasibleSet := by
  ext ⟨x, y⟩
  simp only [bilevelRelaxedFeasibleSet, ParamProgram.bilevelFeasibleSet_def, Set.mem_ofPred_eq,
    relaxedFollowerResponse_eq]
  rfl

end ProgramDefs

section ConvexitySmoothnessAffinity

variable {N G D P C : Type*}

/-- Convexity of every relaxed inequality constraint `G_j` on `Set.univ` whenever all pipe
resistances `net.resistance p` are nonnegative. -/
theorem GasMarketNetwork.convexOn_gasIneqCon (net : GasMarketNetwork N G D P C)
    (hω : ∀ p : P, 0 ≤ net.resistance p) (j : GasIneqIdx N P C) :
    ConvexOn ℝ Set.univ (net.gasIneqCon j) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hf (e : P ⊕ C) : (a • y₁ + b • y₂).fst e = a * y₁.fst e + b * y₂.fst e := rfl
  have hp (n : N) : (a • y₁ + b • y₂).snd n = a * y₁.snd n + b * y₂.snd n := rfl
  rcases j with p | p | e | e | n | n | c | c
  · simp only [gasIneqCon_weymouthLower, smul_eq_mul, hf, hp]
    have hsq : (a * y₁.fst (Sum.inl p) + b * y₂.fst (Sum.inl p)) ^ 2 ≤
        a * (y₁.fst (Sum.inl p)) ^ 2 + b * (y₂.fst (Sum.inl p)) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      have hdiff : a * (y₁.fst (Sum.inl p)) ^ 2 + b * (y₂.fst (Sum.inl p)) ^ 2 -
          (a * y₁.fst (Sum.inl p) + b * y₂.fst (Sum.inl p)) ^ 2 =
          a * b * (y₁.fst (Sum.inl p) - y₂.fst (Sum.inl p)) ^ 2 := by rw [ha1]; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb)
        (sq_nonneg (y₁.fst (Sum.inl p) - y₂.fst (Sum.inl p)))]
    have hr := mul_le_mul_of_nonneg_left hsq (hω p)
    linarith
  · simp only [gasIneqCon_weymouthUpper, smul_eq_mul, hf, hp]; ring_nf; exact le_rfl
  · simp only [gasIneqCon_flowNonneg, smul_eq_mul, hf]; ring_nf; exact le_rfl
  · simp only [gasIneqCon_flowCap, smul_eq_mul, hf]
    have hc := show net.edgeCap e = a * net.edgeCap e + b * net.edgeCap e by
      linear_combination -(net.edgeCap e * hab)
    linarith
  · simp only [gasIneqCon_pressMin, smul_eq_mul, hp]
    have hc := show net.sqPressMin n = a * net.sqPressMin n + b * net.sqPressMin n by
      linear_combination -(net.sqPressMin n * hab)
    linarith
  · simp only [gasIneqCon_pressMax, smul_eq_mul, hp]
    have hc := show net.sqPressMax n = a * net.sqPressMax n + b * net.sqPressMax n by
      linear_combination -(net.sqPressMax n * hab)
    linarith
  · simp only [gasIneqCon_compMin, smul_eq_mul, hp]; ring_nf; exact le_rfl
  · simp only [gasIneqCon_compMax, smul_eq_mul, hp]; ring_nf; exact le_rfl

/-- Global `C^∞` smoothness of every relaxed inequality constraint `G_j`. -/
theorem GasMarketNetwork.contDiff_gasIneqCon [Fintype P] [Fintype C] [Fintype N]
    (net : GasMarketNetwork N G D P C) (j : GasIneqIdx N P C) :
    ContDiff ℝ ⊤ (net.gasIneqCon j) := by
  rcases j with p | p | e | e | n | n | c | c
  · exact ((contDiff_const.mul ((contDiff_flow_coord (Sum.inl p)).pow 2)).sub
      (contDiff_press_coord (net.pipeSrc p))).add (contDiff_press_coord (net.pipeDst p))
  · exact ((contDiff_press_coord (net.pipeSrc p)).sub
      (contDiff_press_coord (net.pipeDst p))).sub
      (contDiff_const.mul (contDiff_flow_coord (Sum.inl p)))
  · exact (contDiff_flow_coord e).neg
  · exact (contDiff_flow_coord e).sub contDiff_const
  · exact contDiff_const.sub (contDiff_press_coord n)
  · exact (contDiff_press_coord n).sub contDiff_const
  · exact (contDiff_press_coord (net.compSrc c)).sub (contDiff_press_coord (net.compDst c))
  · exact (contDiff_press_coord (net.compDst c)).sub
      (contDiff_const.mul (contDiff_press_coord (net.compSrc c)))

/-- Global Fréchet differentiability of every relaxed inequality constraint `G_j`. -/
theorem GasMarketNetwork.differentiable_gasIneqCon [Finite P] [Finite C] [Finite N]
    (net : GasMarketNetwork N G D P C) (j : GasIneqIdx N P C) :
    Differentiable ℝ (net.gasIneqCon j) := by
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite C
  let _ := Fintype.ofFinite N
  exact (net.contDiff_gasIneqCon j).differentiable (by decide)

/-- Continuous affinity of every equality constraint `y ↦ H_i(x, y)`. -/
theorem GasMarketNetwork.affine_gasEqCon [Fintype G] [Fintype D] [Fintype P] [Fintype C]
    (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D) (i : GasEqIdx N) :
    ∃ (L : NetworkState P C N →L[ℝ] ℝ) (c : ℝ), net.gasEqCon x i = fun y ↦ L y + c := by
  rcases i with n | u
  · refine ⟨∑ e : P ⊕ C, net.incidenceMatrix n e • flowCoordCLM e,
      -((net.prodPlacementMatrix *ᵥ x.1) n) + (net.consPlacementMatrix *ᵥ x.2) n, ?_⟩
    ext y
    simp only [gasEqCon_inl, Pi.add_apply, Pi.sub_apply, sum_apply, smul_apply, smul_eq_mul,
      flowCoordCLM_apply, mulVec, dotProduct]
    ring
  · cases u
    refine ⟨pressCoordCLM net.slackNode, -net.slackSqPressure, ?_⟩
    ext y
    rw [gasEqCon_inr, pressCoordCLM_apply, sub_eq_add_neg]

end ConvexitySmoothnessAffinity

end RelaxedParamProgram

/-! ### 6. Three-Node Non-Vacuity and Strict Relaxation Witnesses -/

section Witnesses

/-- On `threeNodeGasNetwork`, the exact feasible state `f = 2, Π = (4, 8, 4)` is also relaxed
feasible, and `f = 2, Π = (4, 8, 2)` is strictly relaxed-feasible (`ω f^2 = 4 < 6 = Π_1 - Π_2 <
10 = ω f̄ f`), violating the exact Weymouth equality. -/
theorem threeNodeGasNetwork_relaxed_witness :
    let x : UpperAlloc (Fin 1) (Fin 1) := (fun _ ↦ 2, fun _ ↦ 2)
    let yEx : NetworkState (Fin 1) (Fin 1) (Fin 3) :=
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ 2), WithLp.toLp 2 ![4, 8, 4])
    let yInt : NetworkState (Fin 1) (Fin 1) (Fin 3) :=
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ 2), WithLp.toLp 2 ![4, 8, 2])
    yEx ∈ threeNodeGasNetwork.relaxedFlowPressureSet x ∧
      yInt ∈ threeNodeGasNetwork.relaxedFlowPressureSet x ∧
      yInt ∉ threeNodeGasNetwork.exactFlowPressureSet x ∧
      weymouthSocVec (threeNodeGasNetwork.resistance 0) (yInt.fst (Sum.inl 0))
        (yInt.snd (threeNodeGasNetwork.pipeSrc 0) - yInt.snd (threeNodeGasNetwork.pipeDst 0)) ∈
        ProperCone.rotatedSecondOrderCone ℝ := by
  intro x yEx yInt
  have hEx := threeNodeGasNetwork_feasible
  have hEx_rel : yEx ∈ threeNodeGasNetwork.relaxedFlowPressureSet x := by
    refine threeNodeGasNetwork.fixedDirFlowPressureSet_subset_relaxedFlowPressureSet
      (fun _ ↦ by change (0 : ℝ) ≤ 1; norm_num)
      (fun _ ↦ by change (0 : ℝ) ≤ 1; norm_num) ?_
    exact ⟨fun _ ↦ 2,
      (threeNodeGasNetwork.isFixedDirExactFeasible_iff_isExactNetworkFeasible_and_nonneg
        x yEx (fun _ ↦ 2)).2 ⟨hEx.2.1, fun _ ↦ by change (0 : ℝ) ≤ 2; norm_num⟩⟩
  have hInt_rel : yInt ∈ threeNodeGasNetwork.relaxedFlowPressureSet x := by
    refine ⟨hEx.2.1.1, fun p ↦ ?_, fun c ↦ ?_, rfl, fun _ ↦ ?_, fun _ ↦ ?_, fun n ↦ ?_⟩
    · fin_cases p
      change 1 * (2 : ℝ) ^ 2 ≤ 8 - 2 ∧ (8 : ℝ) - 2 ≤ 1 * 5 * 2
      norm_num
    · fin_cases c
      change (4 : ℝ) ≤ 8 ∧ (8 : ℝ) ≤ 3 * 4
      norm_num
    · change (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 5; norm_num
    · change (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 5; norm_num
    · fin_cases n <;>
        [change (1 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 16;
         change (1 : ℝ) ≤ 8 ∧ (8 : ℝ) ≤ 16;
         change (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 16] <;> norm_num
  have hInt_not_ex : yInt ∉ threeNodeGasNetwork.exactFlowPressureSet x := by
    rintro ⟨α, hfeas⟩
    have hw := hfeas.2.1 0
    have hs : IsothermalFlow.signedSq (2 : ℝ) = 4 := by
      rw [IsothermalFlow.signedSq_of_nonneg (by norm_num)]; norm_num
    change (8 : ℝ) - 2 = 1 * IsothermalFlow.signedSq (2 : ℝ) at hw
    rw [hs] at hw; norm_num at hw
  have hsoc : weymouthSocVec (threeNodeGasNetwork.resistance 0) (yInt.fst (Sum.inl 0))
      (yInt.snd (threeNodeGasNetwork.pipeSrc 0) - yInt.snd (threeNodeGasNetwork.pipeDst 0)) ∈
      ProperCone.rotatedSecondOrderCone ℝ := by
    rw [mem_rotatedSecondOrderCone_weymouth_iff (by change (0 : ℝ) ≤ 1; norm_num)]
    change (1 : ℝ) * 2 ^ 2 ≤ 8 - 2; norm_num
  exact ⟨hEx_rel, hInt_rel, hInt_not_ex, hsoc⟩

end Witnesses

end GasMarket
