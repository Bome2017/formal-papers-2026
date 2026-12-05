module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinyang He, Yonatan Mintz, "Prescriptive
   Optimization for Adaptive Auto-insurance Pricing with Telematics Data", arXiv:2605.06954,
   https://arxiv.org/abs/2605.06954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06954.ModelAndDP
public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import Mathlib.Analysis.Normed.Field.Basic

import PaperLib.Combinatorics.Additive.ShapleyFolkman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

/-!
# Separable Lagrangian Duality, Shapley–Folkman Gap Bounds, and Asymptotic Optimality

This module formalizes Proposition 2 and the repaired sharp Corollary 1 bound of Qinyang He and
Yonatan Mintz, *"Prescriptive Optimization for Adaptive Auto-insurance Pricing with Telematics
Data"* (`arXiv:2605.06954v1`), proved under standard Lean axioms. The sub-unit counterexample to
the literal printed Corollary 1 numerator and the Section IV-B Table I verification live in
`Papers.arxiv_2605_06954.EmpiricalMetricsAndCounterexample`, which imports this module.

## Mathematical overview

1. **Convexified primal problem and strong Lagrangian duality**: Using
   `Convex.convexEnvelopeOf` on `[0, η]^M`, we define `convexifiedDriverCost`,
   `convexifiedPrimalObj`, and `optimalConvexifiedPrimalCost`, proving Weierstrass attainment,
   monotonicity `J^conv_N ≤ J*_N`, and `J^D_N ≤ J^conv_N`. Under positive budget `0 < B`,
   Hahn–Banach separation on `ℝ × (Fin M → ℝ)` establishes strong duality `J^conv_N = J^D_N`; when
   `B = 0` and all drivers have nonnegative base premiums `0 ≤ B_i`, drivers with `B_i = 0` are
   unconstrained (`f_i^conv(c_i) ≥ singleDriverDual_i(0)`) while feasibility forces `c_i = 0` when
   `0 < B_i`, so `J^conv_N = J^D_N` holds in general without extra positivity assumptions.
2. **Non-convexity radius and Shapley–Folkman rounding**: Defining `nonconvexityRadius`
   `ρ(f_i) = sup_{c_i ∈ [0, η]^M} (f_i(c_i) - f_i^conv(c_i))` and proving the explicit uniform
   bound `ρ(f_i) ≤ M * (B_i * η + Y_max)`, we apply `Convex.shapley_folkman` to the epigraph/image
   set `S_i = {(f_i(c_i), g_i(c_i)) | c_i ∈ [0, η]^M} ⊂ ℝ × (Fin M → ℝ)` (dimension `M + 1`) to
   find a decomposition of an optimal convexified allocation where at most `M + 1` drivers lie
   outside `S_i`. Zeroing discounts on those `|I_gap| ≤ M + 1` drivers yields a strictly
   primal-feasible portfolio `cBar` whose total cost satisfies `J*_N - J^D_N ≤ (M + 1) * M * Y_max`
   (since `f_i(0) ≤ M * Y_max` and `0 ≤ f_i^conv`).
3. **Proposition 2 and repaired Corollary 1**: For uniform driver parameter classes and linearly
   scaling budgets `B = N * b` (`b ≥ 0`), we prove Proposition 2
   (`(J*_N - J^D_N) / N → 0` as `N → ∞`) and the repaired sharp Corollary 1 bound
   `(J*_N - J^D_N) / N ≤ ((M + 1) * M * Y_max) / N`.

## Main declarations

- **Convexification & strong duality**: `convexifiedDriverCost`, `convexifiedPrimalObj`,
  `optimalConvexifiedPrimalCost`, `optimalConvexifiedPrimalCost_eq_optimalDualCost_of_pos`,
  `optimalConvexifiedPrimalCost_eq_optimalDualCost_of_zero_budget`.
- **Non-convexity radius & Shapley–Folkman duality gap**: `nonconvexityRadius`,
  `nonconvexityRadius_le`, `optimalPrimalCost_sub_optimalDualCost_le`,
  `tendsto_relativeDualityGap_atTop`.
- **Repaired Corollary 1**: `relativeDualityGap_le_sharp`.

## Source correspondence

- `main.tex`:
  - Section III-B (Proposition 2, Eqs. (14)–(17)):
    `optimalConvexifiedPrimalCost_eq_optimalDualCost_of_pos`, `nonconvexityRadius`,
    `optimalPrimalCost_sub_optimalDualCost_le`, `tendsto_relativeDualityGap_atTop`.
  - Section III-B (Corollary 1): `relativeDualityGap_le_sharp`.
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2605_06954

/-! ### Convexified Primal Problem and Strong Duality for Separable Inequality Constraints -/

/-- Convexified single-driver cost `f_i^conv` on `[0, η]^M`, i.e. the convex envelope of
`driverCost d s₀` over `controlBox M η`. -/
def convexifiedDriverCost {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) (η : ℝ) (c : Fin M → ℝ) : ℝ :=
  Convex.convexEnvelopeOf (controlBox M η) (driverCost d s₀) c

lemma convexifiedDriverCost_def {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) (η : ℝ) :
    convexifiedDriverCost (M := M) d s₀ η =
      Convex.convexEnvelopeOf (controlBox M η) (driverCost d s₀) := rfl

@[simp, grind =]
lemma convexifiedDriverCost_apply {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) (η : ℝ)
    (c : Fin M → ℝ) :
    convexifiedDriverCost d s₀ η c =
      Convex.convexEnvelopeOf (controlBox M η) (driverCost d s₀) c := rfl

private lemma bddBelow_driverCost_image {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) (η : ℝ) :
    BddBelow (driverCost (M := M) d s₀ '' controlBox M η) :=
  ((isCompact_controlBox M η).image (continuous_driverCost d s₀)).bddBelow

/-- Pointwise minorization `f_i^conv(c) ≤ f_i(c)` on `controlBox M η`. -/
theorem convexifiedDriverCost_le {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) {η : ℝ}
    {c : Fin M → ℝ} (hc : c ∈ controlBox M η) :
    convexifiedDriverCost d s₀ η c ≤ driverCost d s₀ c :=
  Convex.convexEnvelopeOf_le_of_mem (bddBelow_driverCost_image (M := M) d s₀ η) hc

/-- Convexity of `convexifiedDriverCost d s₀ η` on `controlBox M η`. -/
theorem convexOn_convexifiedDriverCost {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) (η : ℝ) :
    ConvexOn ℝ (controlBox M η) (convexifiedDriverCost (M := M) d s₀ η) := by
  have hconv := Convex.convexOn_convexEnvelopeOf (bddBelow_driverCost_image (M := M) d s₀ η)
  rwa [(convex_controlBox M η).convexHull_eq] at hconv

/-- Lower semicontinuity of `convexifiedDriverCost d s₀ η` on `controlBox M η`. -/
theorem lowerSemicontinuousOn_convexifiedDriverCost {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ)
    (η : ℝ) :
    LowerSemicontinuousOn (convexifiedDriverCost (M := M) d s₀ η) (controlBox M η) := by
  have hlsc := Convex.lowerSemicontinuousOn_convexEnvelopeOf (isCompact_controlBox M η)
    (continuous_driverCost d s₀).continuousOn.lowerSemicontinuousOn
  rwa [(convex_controlBox M η).convexHull_eq] at hlsc

/-- Non-negativity of `convexifiedDriverCost` for admissible drivers and domain states. -/
theorem convexifiedDriverCost_nonneg {M : ℕ} {d : DriverParams} {η Y_max : ℝ} {s₀ : ℝ × ℝ}
    (hd : d.IsAdmissible η Y_max) (hs₀ : s₀ ∈ stateDomain Y_max)
    {c : Fin M → ℝ} (hc : c ∈ controlBox M η) :
    0 ≤ convexifiedDriverCost d s₀ η c := by
  refine Convex.le_convexEnvelopeOf_of_mem
    (Convex.IsConvexMinorantOf.const fun y hy ↦ driverCost_nonneg hd hs₀ hy) ?_
  rwa [(convex_controlBox M η).convexHull_eq]

lemma exists_caratheodory_convexifiedDriverCost {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ)
    (η : ℝ) {c : Fin M → ℝ} (hc : c ∈ controlBox M η) :
    ∃ (w : Fin (M + 1) → ℝ) (p : Fin (M + 1) → Fin M → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, p j ∈ controlBox M η) ∧
        (∑ j, w j • p j = c) ∧
        (∑ j, w j * driverCost d s₀ (p j) = convexifiedDriverCost d s₀ η c) := by
  have hcHull : c ∈ convexHull ℝ (controlBox M η) := by
    rwa [(convex_controlBox M η).convexHull_eq]
  obtain ⟨w, p, hw0, hw1, hp, hsum, hval⟩ := Convex.exists_caratheodory_convexEnvelopeOf
    (isCompact_controlBox M η)
    (continuous_driverCost d s₀).continuousOn.lowerSemicontinuousOn hcHull
  have hfin : Module.finrank ℝ (Fin M → ℝ) = M := Module.finrank_fin_fun ℝ
  let e : Fin (Module.finrank ℝ (Fin M → ℝ) + 1) ≃ Fin (M + 1) := finCongr (by rw [hfin])
  refine ⟨w ∘ e.symm, p ∘ e.symm, fun j ↦ hw0 _, ?_, fun j ↦ hp _, ?_, ?_⟩
  · simpa [Function.comp_apply] using (Equiv.sum_comp e.symm w).trans hw1
  · simpa [Function.comp_apply] using
      (Equiv.sum_comp e.symm (fun k ↦ w k • p k)).trans hsum
  · simpa [Function.comp_apply] using
      (Equiv.sum_comp e.symm (fun k ↦ w k * driverCost d s₀ (p k))).trans hval

lemma singleDriverLagrangian_convexEnvelope_eq {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ)
    {η : ℝ} (hη : 0 ≤ η) (lam : Fin M → ℝ) :
    sInf ((fun c ↦ convexifiedDriverCost d s₀ η c + ∑ t : Fin M, lam t * budgetUsage d c t) ''
      controlBox M η) = singleDriverDual d s₀ η lam := by
  apply le_antisymm
  · refine le_csInf ((nonempty_controlBox hη).image _) ?_
    rintro _ ⟨c, hc, rfl⟩
    have hBdd : BddBelow ((fun c ↦ convexifiedDriverCost d s₀ η c +
        ∑ t : Fin M, lam t * budgetUsage d c t) '' controlBox M η) := by
      have hlsc : LowerSemicontinuousOn (fun c ↦ convexifiedDriverCost d s₀ η c +
          ∑ t : Fin M, lam t * budgetUsage d c t) (controlBox M η) := by
        refine (lowerSemicontinuousOn_convexifiedDriverCost d s₀ η).add ?_
        exact (continuous_finsetSum _ fun t _ ↦ continuous_const.mul
          ((continuous_apply t).mul continuous_const)).continuousOn.lowerSemicontinuousOn
      exact hlsc.bddBelow_of_isCompact (isCompact_controlBox M η)
    refine (csInf_le hBdd ⟨c, hc, rfl⟩).trans ?_
    rw [singleDriverLagrangian_apply]
    exact add_le_add (convexifiedDriverCost_le d s₀ hc) le_rfl
  · refine le_csInf ((nonempty_controlBox hη).image _) ?_
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨w, p, hw0, hw1, hp, hsum, hval⟩ := exists_caratheodory_convexifiedDriverCost d s₀ η hc
    have hBud : (∑ t : Fin M, lam t * budgetUsage d c t) =
        ∑ j : Fin (M + 1), w j * (∑ t : Fin M, lam t * budgetUsage d (p j) t) := by
      rw [← hsum]
      calc ∑ t : Fin M, lam t * budgetUsage d (∑ j : Fin (M + 1), w j • p j) t
        _ = ∑ t : Fin M, lam t * ((∑ j : Fin (M + 1), w j * p j t) * d.basePremium) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp [budgetUsage_apply, Finset.sum_apply, smul_eq_mul]
        _ = ∑ j : Fin (M + 1), w j * (∑ t : Fin M, lam t * (p j t * d.basePremium)) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
        _ = ∑ j : Fin (M + 1), w j * (∑ t : Fin M, lam t * budgetUsage d (p j) t) := rfl
    calc singleDriverDual d s₀ η lam
      _ = ∑ j : Fin (M + 1), w j * singleDriverDual d s₀ η lam := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ j : Fin (M + 1), w j * singleDriverLagrangian d s₀ lam (p j) := by
          gcongr with j _
          · exact hw0 j
          · exact singleDriverDual_le (hp j)
      _ = convexifiedDriverCost d s₀ η c + ∑ t : Fin M, lam t * budgetUsage d c t := by
          simp only [singleDriverLagrangian_apply, mul_add, Finset.sum_add_distrib, hval, hBud]

/-- Convexified portfolio objective `∑_i f_i^conv(c_i)`. -/
def convexifiedPrimalObj {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (η : ℝ) (c : Fin N → Fin M → ℝ) : ℝ :=
  ∑ i : Fin N, convexifiedDriverCost (d i) (s₀ i) η (c i)

lemma convexifiedPrimalObj_def {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (η : ℝ) :
    convexifiedPrimalObj (M := M) d s₀ η = fun c ↦
      ∑ i : Fin N, convexifiedDriverCost (d i) (s₀ i) η (c i) := rfl

@[simp, grind =]
lemma convexifiedPrimalObj_apply {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (η : ℝ) (c : Fin N → Fin M → ℝ) :
    convexifiedPrimalObj d s₀ η c = ∑ i : Fin N, convexifiedDriverCost (d i) (s₀ i) η (c i) := rfl

lemma convexOn_convexifiedPrimalObj {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (η : ℝ) :
    ConvexOn ℝ (Set.pi Set.univ fun _ : Fin N ↦ controlBox M η)
      (convexifiedPrimalObj (M := M) d s₀ η) := by
  refine ⟨convex_pi fun _ _ ↦ convex_controlBox M η, fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ ?_⟩
  simp only [convexifiedPrimalObj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hconv := (convexOn_convexifiedDriverCost (d i) (s₀ i) η).2
    (hc₁ i (Set.mem_univ i)) (hc₂ i (Set.mem_univ i)) ha hb hab
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hconv

lemma lowerSemicontinuousOn_convexifiedPrimalObj {N M : ℕ} (d : Fin N → DriverParams)
    (s₀ : Fin N → ℝ × ℝ) (η : ℝ) :
    LowerSemicontinuousOn (convexifiedPrimalObj (M := M) d s₀ η)
      (Set.pi Set.univ fun _ : Fin N ↦ controlBox M η) := by
  rw [convexifiedPrimalObj_def]
  have hlsc : ∀ s : Finset (Fin N), LowerSemicontinuousOn
      (fun c : Fin N → Fin M → ℝ ↦ ∑ i ∈ s, convexifiedDriverCost (d i) (s₀ i) η (c i))
      (Set.pi Set.univ fun _ : Fin N ↦ controlBox M η) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuousOn_const.lowerSemicontinuousOn
    | insert a s ha ih =>
      have heq : (fun c : Fin N → Fin M → ℝ ↦
            ∑ i ∈ insert a s, convexifiedDriverCost (d i) (s₀ i) η (c i)) =
          fun c ↦ convexifiedDriverCost (d a) (s₀ a) η (c a) +
            ∑ i ∈ s, convexifiedDriverCost (d i) (s₀ i) η (c i) :=
        funext fun c ↦ Finset.sum_insert ha
      rw [heq]
      have ha_lsc : LowerSemicontinuousOn
          (fun c : Fin N → Fin M → ℝ ↦ convexifiedDriverCost (d a) (s₀ a) η (c a))
          (Set.pi Set.univ fun _ : Fin N ↦ controlBox M η) :=
        (lowerSemicontinuousOn_convexifiedDriverCost (d a) (s₀ a) η).comp
          (continuous_apply a).continuousOn (fun c hc ↦ hc a (Set.mem_univ a))
      exact ha_lsc.add ih
  exact hlsc Finset.univ

/-- Optimal value `J^conv_N` of the convexified primal problem. -/
def optimalConvexifiedPrimalCost {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (η B : ℝ) : ℝ :=
  sInf (convexifiedPrimalObj (M := M) d s₀ η '' primalFeasibleSet (M := M) d η B)

lemma optimalConvexifiedPrimalCost_def {N M : ℕ} (d : Fin N → DriverParams)
    (s₀ : Fin N → ℝ × ℝ) (η B : ℝ) :
    optimalConvexifiedPrimalCost (M := M) d s₀ η B =
      sInf (convexifiedPrimalObj (M := M) d s₀ η '' primalFeasibleSet (M := M) d η B) := rfl

lemma exists_isMinOn_convexifiedPrimalObj {N M : ℕ} (d : Fin N → DriverParams)
    (s₀ : Fin N → ℝ × ℝ) {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) :
    ∃ cConv ∈ primalFeasibleSet (M := M) d η B,
      IsMinOn (convexifiedPrimalObj (M := M) d s₀ η) (primalFeasibleSet (M := M) d η B) cConv ∧
        convexifiedPrimalObj (M := M) d s₀ η cConv =
          optimalConvexifiedPrimalCost (M := M) d s₀ η B := by
  have hSub : primalFeasibleSet (M := M) d η B ⊆
      Set.pi Set.univ fun _ : Fin N ↦ controlBox M η := fun c hc i _ ↦ hc.1 i
  have hlsc : LowerSemicontinuousOn (convexifiedPrimalObj (M := M) d s₀ η)
      (primalFeasibleSet (M := M) d η B) :=
    (lowerSemicontinuousOn_convexifiedPrimalObj d s₀ η).mono hSub
  obtain ⟨cConv, hcConv, hMin⟩ := hlsc.exists_isMinOn
    (nonempty_primalFeasibleSet d hη hB) (isCompact_primalFeasibleSet d η B)
  refine ⟨cConv, hcConv, hMin, le_antisymm ?_ ?_⟩
  · exact le_csInf ((nonempty_primalFeasibleSet d hη hB).image _)
      (by rintro _ ⟨c, hc, rfl⟩; exact hMin hc)
  · have hBdd : BddBelow (convexifiedPrimalObj (M := M) d s₀ η ''
        primalFeasibleSet (M := M) d η B) :=
      ⟨convexifiedPrimalObj (M := M) d s₀ η cConv, by rintro _ ⟨c, hc, rfl⟩; exact hMin hc⟩
    exact csInf_le hBdd ⟨cConv, hcConv, rfl⟩

lemma optimalConvexifiedPrimalCost_le_optimalPrimalCost {N M : ℕ} (d : Fin N → DriverParams)
    (s₀ : Fin N → ℝ × ℝ) {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) :
    optimalConvexifiedPrimalCost (M := M) d s₀ η B ≤ optimalPrimalCost (M := M) d s₀ η B := by
  obtain ⟨cStar, hcStar, _, hEq⟩ := exists_isMinOn_primalObj (M := M) d s₀ hη hB
  rw [← hEq]
  obtain ⟨cConv, _, hMinConv, _⟩ := exists_isMinOn_convexifiedPrimalObj (M := M) d s₀ hη hB
  have hBdd : BddBelow (convexifiedPrimalObj (M := M) d s₀ η ''
      primalFeasibleSet (M := M) d η B) :=
    ⟨convexifiedPrimalObj (M := M) d s₀ η cConv, by rintro _ ⟨c, hc, rfl⟩; exact hMinConv hc⟩
  calc optimalConvexifiedPrimalCost (M := M) d s₀ η B
    _ ≤ convexifiedPrimalObj (M := M) d s₀ η cStar :=
        csInf_le hBdd ⟨cStar, hcStar, rfl⟩
    _ ≤ primalObj (M := M) d s₀ cStar := by
        rw [convexifiedPrimalObj_apply, primalObj_apply]
        exact Finset.sum_le_sum fun i _ ↦ convexifiedDriverCost_le (d i) (s₀ i) (hcStar.1 i)

/-- Weak duality for the convexified problem (`J^D_N ≤ J^conv_N`). -/
theorem optimalDualCost_le_optimalConvexifiedPrimalCost {N M : ℕ} (d : Fin N → DriverParams)
    (s₀ : Fin N → ℝ × ℝ) {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) :
    optimalDualCost (M := M) d s₀ η B ≤ optimalConvexifiedPrimalCost (M := M) d s₀ η B := by
  refine csSup_le ⟨pricingDualFun (M := M) d s₀ η B 0, 0, zero_mem_dualCone M, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  obtain ⟨cConv, hcConv, _, hEqConv⟩ := exists_isMinOn_convexifiedPrimalObj (M := M) d s₀ hη hB
  rw [← hEqConv, pricingDualFun_eq_decompose d s₀ hη B lam]
  calc -(∑ t : Fin M, lam t * B) + ∑ i : Fin N, singleDriverDual (d i) (s₀ i) η lam
    _ = -(∑ t : Fin M, lam t * B) +
          ∑ i : Fin N, sInf ((fun c ↦ convexifiedDriverCost (d i) (s₀ i) η c +
            ∑ t : Fin M, lam t * budgetUsage (d i) c t) '' controlBox M η) := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦
          (singleDriverLagrangian_convexEnvelope_eq (d i) (s₀ i) hη lam).symm
    _ ≤ -(∑ t : Fin M, lam t * B) +
          ∑ i : Fin N, (convexifiedDriverCost (d i) (s₀ i) η (cConv i) +
            ∑ t : Fin M, lam t * budgetUsage (d i) (cConv i) t) := by
        gcongr with i
        have hBdd : BddBelow ((fun c ↦ convexifiedDriverCost (d i) (s₀ i) η c +
            ∑ t : Fin M, lam t * budgetUsage (d i) c t) '' controlBox M η) := by
          have hlsc : LowerSemicontinuousOn (fun c : Fin M → ℝ ↦
              convexifiedDriverCost (d i) (s₀ i) η c + ∑ t : Fin M, lam t * budgetUsage (d i) c t)
              (controlBox M η) :=
            (lowerSemicontinuousOn_convexifiedDriverCost (d i) (s₀ i) η).add
              (continuous_finsetSum _ fun t _ ↦ continuous_const.mul
                ((continuous_apply t).mul continuous_const)).continuousOn.lowerSemicontinuousOn
          exact hlsc.bddBelow_of_isCompact (isCompact_controlBox M η)
        exact csInf_le hBdd ⟨cConv i, hcConv.1 i, rfl⟩
    _ = convexifiedPrimalObj (M := M) d s₀ η cConv +
          ∑ t : Fin M, lam t * ((∑ i : Fin N, budgetUsage (d i) (cConv i) t) - B) := by
        simp only [convexifiedPrimalObj_apply, Finset.sum_add_distrib, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun t i ↦ lam t * budgetUsage (d i) (cConv i) t)]
        ring
    _ ≤ convexifiedPrimalObj (M := M) d s₀ η cConv + 0 := by
        gcongr
        exact Finset.sum_nonpos fun t _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hlam t) (sub_nonpos.mpr (hcConv.2 t))
    _ = convexifiedPrimalObj (M := M) d s₀ η cConv := add_zero _

/-- Strong Lagrangian duality for the convexified problem (`J^conv_N = J^D_N`) under positive
budget `0 < B`, proved via Hahn–Banach / convex separation in `ℝ × (Fin M → ℝ)`. -/
theorem optimalConvexifiedPrimalCost_eq_optimalDualCost_of_pos {N M : ℕ} (d : Fin N → DriverParams)
    (s₀ : Fin N → ℝ × ℝ) {η B : ℝ} (hη : 0 ≤ η) (hB : 0 < B) :
    optimalConvexifiedPrimalCost (M := M) d s₀ η B = optimalDualCost (M := M) d s₀ η B := by
  have hWeak := optimalDualCost_le_optimalConvexifiedPrimalCost (M := M) d s₀ hη hB.le
  apply le_antisymm _ hWeak
  by_contra hlt
  push Not at hlt
  let Jc : ℝ := optimalConvexifiedPrimalCost (M := M) d s₀ η B
  let γ : ℝ := (optimalDualCost (M := M) d s₀ η B + Jc) / 2
  have hγ_gt : optimalDualCost (M := M) d s₀ η B < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < Jc := by dsimp [γ]; linarith
  let Cbox : Set (Fin N → Fin M → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ controlBox M η
  have hCbox_conv : Convex ℝ Cbox := convex_pi fun _ _ ↦ convex_controlBox M η
  let K : Set (ℝ × (Fin M → ℝ)) :=
    {p | ∃ c ∈ Cbox, convexifiedPrimalObj (M := M) d s₀ η c ≤ p.1 ∧
      ∀ t : Fin M, (∑ i : Fin N, budgetUsage (d i) (c i) t) - B ≤ p.2 t}
  have hK_conv : Convex ℝ K := by
    rintro ⟨r₁, v₁⟩ ⟨c₁, hc₁, hr₁, hv₁⟩ ⟨r₂, v₂⟩ ⟨c₂, hc₂, hr₂, hv₂⟩ a b ha hb hab
    refine ⟨a • c₁ + b • c₂, hCbox_conv hc₁ hc₂ ha hb hab, ?_, fun t ↦ ?_⟩
    · have hconv := (convexOn_convexifiedPrimalObj d s₀ η).2 hc₁ hc₂ ha hb hab
      simp only [smul_eq_mul] at hconv
      change convexifiedPrimalObj (M := M) d s₀ η (a • c₁ + b • c₂) ≤ a * r₁ + b * r₂
      dsimp only at hr₁ hr₂
      linarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]
    · have hbud : (∑ i : Fin N, budgetUsage (d i) ((a • c₁ + b • c₂) i) t) - B =
          a * ((∑ i : Fin N, budgetUsage (d i) (c₁ i) t) - B) +
            b * ((∑ i : Fin N, budgetUsage (d i) (c₂ i) t) - B) := by
        simp only [Pi.add_apply, Pi.smul_apply, budgetUsage_apply, smul_eq_mul, add_mul,
          mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        calc a * ∑ i : Fin N, c₁ i t * (d i).basePremium +
              b * ∑ i : Fin N, c₂ i t * (d i).basePremium - B
          _ = a * ∑ i : Fin N, c₁ i t * (d i).basePremium +
                b * ∑ i : Fin N, c₂ i t * (d i).basePremium - (a + b) * B := by
              rw [hab, one_mul]
          _ = a * (∑ i : Fin N, c₁ i t * (d i).basePremium - B) +
                b * (∑ i : Fin N, c₂ i t * (d i).basePremium - B) := by ring
      change (∑ i : Fin N, budgetUsage (d i) ((a • c₁ + b • c₂) i) t) - B ≤
          a * v₁ t + b * v₂ t
      rw [hbud]
      dsimp only at hv₁ hv₂
      exact add_le_add (mul_le_mul_of_nonneg_left (hv₁ t) ha)
        (mul_le_mul_of_nonneg_left (hv₂ t) hb)
  have h0_mem_Cbox : (0 : Fin N → Fin M → ℝ) ∈ Cbox := fun _ _ ↦ zero_mem_controlBox hη
  let M₀ : ℝ := convexifiedPrimalObj (M := M) d s₀ η 0
  have hK_int : (M₀ + 1, (0 : Fin M → ℝ)) ∈ interior K := by
    rw [mem_interior_iff_mem_nhds]
    have hopen : IsOpen (Set.Ioi M₀ ×ˢ Set.pi Set.univ (fun _ : Fin M ↦ Set.Ioi (-B))) :=
      isOpen_Ioi.prod (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi)
    have hmem : (M₀ + 1, (0 : Fin M → ℝ)) ∈
        Set.Ioi M₀ ×ˢ Set.pi Set.univ (fun _ : Fin M ↦ Set.Ioi (-B)) :=
      ⟨by change M₀ < M₀ + 1; linarith, fun _ _ ↦ by change -B < (0 : ℝ); linarith⟩
    refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
    rintro ⟨r, v⟩ ⟨hr, hv⟩
    refine ⟨0, h0_mem_Cbox, le_of_lt hr, fun t ↦ ?_⟩
    simp only [Pi.zero_apply, budgetUsage_zero, Finset.sum_const_zero, zero_sub]
    exact (hv t (Set.mem_univ t)).le
  have hpt_notMem : (γ, (0 : Fin M → ℝ)) ∉ interior K := fun hmem ↦ by
    obtain ⟨c, hc, hObj, hBud⟩ := interior_subset hmem
    have hcFeas : c ∈ primalFeasibleSet (M := M) d η B :=
      ⟨fun i ↦ hc i (Set.mem_univ i), fun t ↦ sub_nonpos.mp (hBud t)⟩
    obtain ⟨cConv, _, hMin, hEq⟩ := exists_isMinOn_convexifiedPrimalObj (M := M) d s₀ hη hB.le
    have hle : Jc ≤ convexifiedPrimalObj (M := M) d s₀ η c := by
      change optimalConvexifiedPrimalCost (M := M) d s₀ η B ≤ convexifiedPrimalObj (M := M) d s₀ η c
      rw [← hEq]; exact hMin hcFeas
    dsimp only at hObj
    linarith
  obtain ⟨φ, hφ_ne, hφ_le⟩ := geometric_hahn_banach_of_nonempty_interior_point
    hK_conv hpt_notMem ⟨_, hK_int⟩
  let α : ℝ := -φ (1, 0)
  let μ : Fin M → ℝ := fun t ↦ -φ (0, Pi.single t (1 : ℝ))
  have hφ_eq : ∀ (r : ℝ) (v : Fin M → ℝ), φ (r, v) = -(α * r + ∑ t : Fin M, μ t * v t) := by
    intro r v
    have hvec : (r, v) = r • ((1 : ℝ), (0 : Fin M → ℝ)) +
        ∑ t : Fin M, v t • ((0 : ℝ), Pi.single t (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · change r = (r • ((1 : ℝ), (0 : Fin M → ℝ))).1 +
          (∑ t : Fin M, v t • ((0 : ℝ), Pi.single t (1 : ℝ))).1
        rw [Prod.fst_sum]
        simp [smul_eq_mul]
      · ext t'
        change v t' = (r • ((1 : ℝ), (0 : Fin M → ℝ))).2 t' +
          (∑ x : Fin M, v x • ((0 : ℝ), Pi.single x (1 : ℝ))).2 t'
        have hfst : (r • ((1 : ℝ), (0 : Fin M → ℝ))).2 = (0 : Fin M → ℝ) := by simp
        rw [hfst, Pi.zero_apply, zero_add, Prod.snd_sum, Finset.sum_apply,
          Finset.sum_eq_single t']
        · simp
        · intro t _ hne; simp [Pi.single_eq_of_ne hne.symm]
        · intro h; exact absurd (Finset.mem_univ t') h
    conv_lhs => rw [hvec]
    simp only [map_add, map_smul, map_sum, smul_eq_mul, α, μ]
    have h1 : r * φ (1, 0) = -((-φ (1, 0)) * r) := by ring
    have h2 : (∑ t : Fin M, v t * φ (0, Pi.single t (1 : ℝ))) =
        -(∑ t : Fin M, (-φ (0, Pi.single t (1 : ℝ))) * v t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    linarith
  have hα_nonneg : 0 ≤ α := by
    by_contra hneg; push Not at hneg
    let rbig : ℝ := max M₀ ((φ (γ, 0) + 1) / (-α))
    have hmemK : (rbig, (0 : Fin M → ℝ)) ∈ K :=
      ⟨0, h0_mem_Cbox, le_max_left _ _, fun _ ↦ by simp [hB.le]⟩
    have hle := hφ_le (rbig, 0) hmemK
    rw [hφ_eq] at hle
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hle
    have hpos_negα : 0 < -α := by linarith
    have h1 : φ (γ, 0) + 1 ≤ (-α) * rbig := by
      have : (φ (γ, 0) + 1) / (-α) ≤ rbig := le_max_right _ _
      have := mul_le_mul_of_nonneg_left this hpos_negα.le
      rwa [mul_div_cancel₀ _ hpos_negα.ne'] at this
    have hle' : (-α) * rbig ≤ φ (γ, 0) := by
      have hsub : (-α) * rbig = -(α * rbig) := by ring
      rw [hsub]; exact hle
    linarith
  have hμ_nonneg : ∀ t : Fin M, 0 ≤ μ t := by
    intro t
    by_contra hneg; push Not at hneg
    let big : ℝ := max 0 ((α * M₀ + φ (γ, 0) + 1) / (-μ t))
    have hmemK : (M₀, Pi.single t big) ∈ K := by
      refine ⟨0, h0_mem_Cbox, le_rfl, fun t' ↦ ?_⟩
      simp only [Pi.zero_apply, budgetUsage_zero, Finset.sum_const_zero, zero_sub]
      by_cases ht : t' = t
      · subst ht
        change -B ≤ (Pi.single t' big : Fin M → ℝ) t'
        simp only [Pi.single_eq_same]; exact le_trans (by linarith) (le_max_left 0 _)
      · change -B ≤ (Pi.single t big : Fin M → ℝ) t'
        rw [Pi.single_eq_of_ne ht]; linarith
    have hle := hφ_le (M₀, Pi.single t big) hmemK
    rw [hφ_eq] at hle
    have hsum_single : ∑ t' : Fin M, μ t' * (Pi.single t big : Fin M → ℝ) t' = μ t * big := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ t) h
    rw [hsum_single] at hle
    have hpos_negμ : 0 < -μ t := by linarith
    have h1 : α * M₀ + φ (γ, 0) + 1 ≤ (-μ t) * big := by
      have : (α * M₀ + φ (γ, 0) + 1) / (-μ t) ≤ big := le_max_right _ _
      have := mul_le_mul_of_nonneg_left this hpos_negμ.le
      rwa [mul_div_cancel₀ _ hpos_negμ.ne'] at this
    linarith
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nonneg ?_
    intro hα0
    have h0memK : (M₀, fun _ : Fin M ↦ -B) ∈ K := ⟨0, h0_mem_Cbox, le_rfl, fun t ↦ by simp⟩
    have hle := hφ_le (M₀, fun _ : Fin M ↦ -B) h0memK
    rw [hφ_eq, hφ_eq, ← hα0] at hle
    simp only [zero_mul, zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero] at hle
    have hsum_nonneg : 0 ≤ ∑ t : Fin M, μ t * B :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (hμ_nonneg t) hB.le
    have hsum_zero : ∑ t : Fin M, μ t * B = 0 := by
      have hneg : ∑ t : Fin M, μ t * (-B) = -(∑ t : Fin M, μ t * B) := by
        simp [mul_neg, Finset.sum_neg_distrib]
      linarith
    have hμ_zero : ∀ t : Fin M, μ t = 0 := fun t ↦ by
      have hprod := (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦
        mul_nonneg (hμ_nonneg t') hB.le).mp hsum_zero t (Finset.mem_univ t)
      exact (mul_eq_zero.mp hprod).resolve_right hB.ne'
    apply hφ_ne
    ext p'
    · simp [hφ_eq, ← hα0, hμ_zero]
    · simp [hφ_eq, ← hα0, hμ_zero]
  let lam : Fin M → ℝ := fun t ↦ μ t / α
  have hlam : lam ∈ dualCone M := fun t ↦ div_nonneg (hμ_nonneg t) hα_pos.le
  have hDual_ge : γ ≤ pricingDualFun (M := M) d s₀ η B lam := by
    rw [pricingDualFun_eq_decompose d s₀ hη B lam]
    have hMinSing : -(∑ t : Fin M, lam t * B) + ∑ i : Fin N, singleDriverDual (d i) (s₀ i) η lam =
        sInf ((fun c : Fin N → Fin M → ℝ ↦
          convexifiedPrimalObj (M := M) d s₀ η c +
            ∑ t : Fin M, lam t * ((∑ i : Fin N, budgetUsage (d i) (c i) t) - B)) '' Cbox) := by
      apply le_antisymm
      · refine le_csInf (Set.Nonempty.image _ ⟨0, h0_mem_Cbox⟩) ?_
        rintro _ ⟨c, hc, rfl⟩
        calc -(∑ t : Fin M, lam t * B) + ∑ i : Fin N, singleDriverDual (d i) (s₀ i) η lam
          _ = -(∑ t : Fin M, lam t * B) +
                ∑ i : Fin N, sInf ((fun c_i ↦ convexifiedDriverCost (d i) (s₀ i) η c_i +
                  ∑ t : Fin M, lam t * budgetUsage (d i) c_i t) '' controlBox M η) := by
              congr 1; exact Finset.sum_congr rfl fun i _ ↦
                (singleDriverLagrangian_convexEnvelope_eq (d i) (s₀ i) hη lam).symm
          _ ≤ -(∑ t : Fin M, lam t * B) +
                ∑ i : Fin N, (convexifiedDriverCost (d i) (s₀ i) η (c i) +
                  ∑ t : Fin M, lam t * budgetUsage (d i) (c i) t) := by
              gcongr with i
              have hBdd : BddBelow ((fun c_i ↦ convexifiedDriverCost (d i) (s₀ i) η c_i +
                  ∑ t : Fin M, lam t * budgetUsage (d i) c_i t) '' controlBox M η) := by
                have hlsc : LowerSemicontinuousOn (fun c_i : Fin M → ℝ ↦
                    convexifiedDriverCost (d i) (s₀ i) η c_i +
                      ∑ t : Fin M, lam t * budgetUsage (d i) c_i t) (controlBox M η) :=
                  (lowerSemicontinuousOn_convexifiedDriverCost (d i) (s₀ i) η).add
                    (continuous_finsetSum _ fun t _ ↦ continuous_const.mul
                      ((continuous_apply t).mul
                        continuous_const)).continuousOn.lowerSemicontinuousOn
                exact hlsc.bddBelow_of_isCompact (isCompact_controlBox M η)
              exact csInf_le hBdd ⟨c i, hc i (Set.mem_univ i), rfl⟩
          _ = convexifiedPrimalObj (M := M) d s₀ η c +
                ∑ t : Fin M, lam t * ((∑ i : Fin N, budgetUsage (d i) (c i) t) - B) := by
              simp only [convexifiedPrimalObj_apply, Finset.sum_add_distrib, mul_sub,
                Finset.sum_sub_distrib, Finset.mul_sum]
              rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                (f := fun t i ↦ lam t * budgetUsage (d i) (c i) t)]
              ring
      · have hChoice : ∀ i : Fin N, ∃ cStar ∈ controlBox M η,
            singleDriverLagrangian (d i) (s₀ i) lam cStar =
              singleDriverDual (d i) (s₀ i) η lam := by
          intro i
          obtain ⟨cStar, hcStar, _, hEq⟩ :=
            exists_isMinOn_singleDriverLagrangian (d i) (s₀ i) hη lam
          exact ⟨cStar, hcStar, hEq⟩
        choose cStar hcStar hVal using hChoice
        have hBdd : BddBelow ((fun c : Fin N → Fin M → ℝ ↦
            convexifiedPrimalObj (M := M) d s₀ η c +
              ∑ t : Fin M, lam t * ((∑ i : Fin N, budgetUsage (d i) (c i) t) - B)) '' Cbox) := by
          have hlsc : LowerSemicontinuousOn (fun c : Fin N → Fin M → ℝ ↦
              convexifiedPrimalObj (M := M) d s₀ η c +
                ∑ t : Fin M, lam t * ((∑ i : Fin N, budgetUsage (d i) (c i) t) - B)) Cbox := by
            refine (lowerSemicontinuousOn_convexifiedPrimalObj d s₀ η).add ?_
            exact (continuous_finsetSum _ fun t _ ↦ continuous_const.mul
              ((continuous_finsetSum _ fun i _ ↦
                ((continuous_apply t).comp (continuous_apply i)).mul continuous_const).sub
                continuous_const)).continuousOn.lowerSemicontinuousOn
          exact hlsc.bddBelow_of_isCompact (isCompact_univ_pi fun _ ↦ isCompact_controlBox M η)
        calc sInf ((fun c : Fin N → Fin M → ℝ ↦
              convexifiedPrimalObj (M := M) d s₀ η c +
                ∑ t : Fin M, lam t * ((∑ i : Fin N, budgetUsage (d i) (c i) t) - B)) '' Cbox)
          _ ≤ convexifiedPrimalObj (M := M) d s₀ η cStar +
                ∑ t : Fin M, lam t * ((∑ i : Fin N, budgetUsage (d i) (cStar i) t) - B) :=
              csInf_le hBdd ⟨cStar, fun i _ ↦ hcStar i, rfl⟩
          _ ≤ primalObj (M := M) d s₀ cStar +
                ∑ t : Fin M, lam t * ((∑ i : Fin N, budgetUsage (d i) (cStar i) t) - B) := by
              refine add_le_add ?_ le_rfl
              rw [convexifiedPrimalObj_apply, primalObj_apply]
              exact Finset.sum_le_sum fun i _ ↦ convexifiedDriverCost_le (d i) (s₀ i) (hcStar i)
          _ = -(∑ t : Fin M, lam t * B) + ∑ i : Fin N, singleDriverDual (d i) (s₀ i) η lam := by
              have heq := pricingLagrangian_eq_decompose d s₀ B cStar lam
              simp only [pricingLagrangian_apply] at heq
              rw [heq]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ hVal i
    rw [hMinSing]
    refine le_csInf (Set.Nonempty.image _ ⟨0, h0_mem_Cbox⟩) ?_
    rintro _ ⟨c, hc, rfl⟩
    let p : ℝ × (Fin M → ℝ) :=
      (convexifiedPrimalObj (M := M) d s₀ η c,
        fun t ↦ (∑ i : Fin N, budgetUsage (d i) (c i) t) - B)
    have hpK : p ∈ K := ⟨c, hc, le_rfl, fun _ ↦ le_rfl⟩
    have hle := hφ_le p hpK
    rw [hφ_eq, hφ_eq] at hle
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hle
    have hmul : α * γ ≤ α * convexifiedPrimalObj (M := M) d s₀ η c +
        ∑ t : Fin M, μ t * ((∑ i : Fin N, budgetUsage (d i) (c i) t) - B) := by
      have hneg := neg_le_neg hle
      simp only [neg_neg] at hneg
      have h1 : (p.1 : ℝ) = convexifiedPrimalObj (M := M) d s₀ η c := rfl
      have h2 : (p.2 : Fin M → ℝ) = fun t ↦ (∑ i : Fin N, budgetUsage (d i) (c i) t) - B := rfl
      simpa only [h1, h2] using hneg
    have hdiv' := div_le_div_of_nonneg_right hmul hα_pos.le
    rw [mul_div_cancel_left₀ _ hα_pos.ne', add_div, mul_div_cancel_left₀ _ hα_pos.ne',
      Finset.sum_div] at hdiv'
    refine hdiv'.trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ by dsimp [lam]; ring
  have hle_opt := le_optimalDualCost (M := M) (d := d) (s₀ := s₀) hη hB.le hlam
  exact (not_lt_of_ge (hDual_ge.trans hle_opt)) hγ_gt

lemma convexifiedDriverCost_zero {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) {η : ℝ} (hη : 0 ≤ η) :
    convexifiedDriverCost (M := M) d s₀ η 0 = driverCost (M := M) d s₀ 0 := by
  apply le_antisymm (convexifiedDriverCost_le d s₀ (zero_mem_controlBox hη))
  obtain ⟨w, p, hw0, hw1, hp, hsum, hval⟩ :=
    exists_caratheodory_convexifiedDriverCost d s₀ η (zero_mem_controlBox hη)
  have hzero : ∀ j : Fin (M + 1), 0 < w j → p j = 0 := fun j hwj ↦ by
    ext t
    have hsum_t : ∑ k : Fin (M + 1), w k * p k t = 0 := by
      have h := congr_fun hsum t
      simpa [Finset.sum_apply, smul_eq_mul] using h
    have hterm_nn : ∀ k : Fin (M + 1), 0 ≤ w k * p k t := fun k ↦
      mul_nonneg (hw0 k) (hp k t).1
    have hprod := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).mp hsum_t
      j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hprod).resolve_left hwj.ne'
  rw [← hval]
  calc driverCost (M := M) d s₀ (0 : Fin M → ℝ)
    _ = ∑ j : Fin (M + 1), w j * driverCost (M := M) d s₀ 0 := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ = ∑ j : Fin (M + 1), w j * driverCost (M := M) d s₀ (p j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases eq_or_lt_of_le (hw0 j) with hj0 | hjpos
        · simp [← hj0]
        · rw [hzero j hjpos]
    _ ≤ ∑ j : Fin (M + 1), w j * driverCost (M := M) d s₀ (p j) := le_rfl

/-- Zero-budget strong duality when all drivers have nonnegative base premiums `0 ≤ B_i`:
drivers with `B_i = 0` are budget-unconstrained while `0 < B_i` forces `c_i = 0`, so
`J^conv_N = J^D_N`. -/
theorem optimalConvexifiedPrimalCost_eq_optimalDualCost_of_zero_budget {N M : ℕ}
    {d : Fin N → DriverParams} (hdB : ∀ i : Fin N, 0 ≤ (d i).basePremium)
    (s₀ : Fin N → ℝ × ℝ) {η : ℝ} (hη : 0 ≤ η) :
    optimalConvexifiedPrimalCost (M := M) d s₀ η 0 = optimalDualCost (M := M) d s₀ η 0 := by
  classical
  have hWeak := optimalDualCost_le_optimalConvexifiedPrimalCost (M := M) d s₀ hη le_rfl
  apply le_antisymm _ hWeak
  obtain ⟨cConv, hcConv, hMinConv, hEqConv⟩ :=
    exists_isMinOn_convexifiedPrimalObj (M := M) d s₀ hη le_rfl
  rw [← hEqConv, convexifiedPrimalObj_apply]
  have hcZero : ∀ i : Fin N, 0 < (d i).basePremium → cConv i = 0 := fun i hBi ↦ by
    ext t
    have hsum_nonneg : ∀ j : Fin N, 0 ≤ budgetUsage (d j) (cConv j) t := fun j ↦
      mul_nonneg (hcConv.1 j t).1 (hdB j)
    have hsum_eq : ∑ j : Fin N, budgetUsage (d j) (cConv j) t = 0 :=
      le_antisymm (hcConv.2 t) (Finset.sum_nonneg fun j _ ↦ hsum_nonneg j)
    have hprod := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hsum_nonneg j).mp hsum_eq
      i (Finset.mem_univ i)
    rw [budgetUsage_apply] at hprod
    exact (mul_eq_zero.mp hprod).resolve_right hBi.ne'
  have hZero_opt : ∀ i : Fin N, (d i).basePremium = 0 →
      convexifiedDriverCost (d i) (s₀ i) η (cConv i) ≤
        singleDriverDual (M := M) (d i) (s₀ i) η 0 := by
    intro i hBi
    refine le_csInf ((nonempty_controlBox hη).image _) ?_
    rintro _ ⟨cStar, hcStar, rfl⟩
    rw [singleDriverLagrangian_apply]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    let cAlt : Fin N → Fin M → ℝ := fun j ↦ if j = i then cStar else cConv j
    have hcAlt : cAlt ∈ primalFeasibleSet (M := M) d η 0 := by
      refine ⟨fun j ↦ ?_, fun t ↦ ?_⟩
      · by_cases hji : j = i
        · subst hji; simpa [cAlt] using hcStar
        · simpa [cAlt, hji] using hcConv.1 j
      · calc ∑ j : Fin N, budgetUsage (d j) (cAlt j) t
          _ = ∑ j : Fin N, budgetUsage (d j) (cConv j) t := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hji : j = i
              · subst hji; simp [cAlt, budgetUsage_apply, hBi]
              · simp [cAlt, hji]
          _ ≤ 0 := hcConv.2 t
    have hle := hMinConv hcAlt
    simp only [convexifiedPrimalObj_apply] at hle
    have hDiff : ∑ j : Fin N, convexifiedDriverCost (d j) (s₀ j) η (cConv j) -
        ∑ j : Fin N, convexifiedDriverCost (d j) (s₀ j) η (cAlt j) =
        convexifiedDriverCost (d i) (s₀ i) η (cConv i) -
          convexifiedDriverCost (d i) (s₀ i) η cStar := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [cAlt]
      · intro j _ hji; simp [cAlt, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hle' : convexifiedDriverCost (d i) (s₀ i) η (cConv i) ≤
        convexifiedDriverCost (d i) (s₀ i) η cStar := by
      have hle_sum : ∑ j : Fin N, convexifiedDriverCost (d j) (s₀ j) η (cConv j) ≤
          ∑ j : Fin N, convexifiedDriverCost (d j) (s₀ j) η (cAlt j) := hle
      linarith
    exact hle'.trans (convexifiedDriverCost_le (d i) (s₀ i) hcStar)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let Ipos : Finset (Fin N) := Finset.univ.filter (fun i ↦ 0 < (d i).basePremium)
  by_cases hIpos : Ipos = ∅
  · have hAllZero : ∀ i : Fin N, (d i).basePremium = 0 := fun i ↦ by
      have hnot : i ∉ Ipos := by rw [hIpos]; exact Finset.notMem_empty i
      simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hdB i)
    calc ∑ i : Fin N, convexifiedDriverCost (d i) (s₀ i) η (cConv i)
      _ ≤ ∑ i : Fin N, singleDriverDual (M := M) (d i) (s₀ i) η 0 :=
          Finset.sum_le_sum fun i _ ↦ hZero_opt i (hAllZero i)
      _ = pricingDualFun (M := M) d s₀ η 0 0 := by
          rw [pricingDualFun_eq_decompose d s₀ hη 0 0]; simp
      _ ≤ optimalDualCost (M := M) d s₀ η 0 + ε :=
          le_add_of_le_of_nonneg (le_optimalDualCost (M := M) (d := d) (s₀ := s₀)
            hη le_rfl (zero_mem_dualCone M)) hε.le
  · have hNe : Ipos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIpos
    have hN : 0 < N := Fin.pos hNe.choose
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hEach : ∀ i ∈ Ipos, ∃ K : ℝ, 0 ≤ K ∧
        driverCost (M := M) (d i) (s₀ i) 0 - ε / (N : ℝ) ≤
          singleDriverDual (M := M) (d i) (s₀ i) η (fun _ ↦ K) := by
      intro i hi
      have hBi : 0 < (d i).basePremium := (Finset.mem_filter.mp hi).2
      have hCont : ContinuousAt (driverCost (M := M) (d i) (s₀ i)) 0 :=
        (continuous_driverCost (d i) (s₀ i)).continuousAt
      have hεN : 0 < ε / (N : ℝ) := div_pos hε hNpos
      obtain ⟨δ, hδpos, hClose⟩ := Metric.continuousAt_iff.mp hCont (ε / (N : ℝ)) hεN
      obtain ⟨cMin, _, _, hMinEq⟩ :=
        exists_isMinOn_singleDriverLagrangian (d i) (s₀ i) hη 0
      let Mlow : ℝ := driverCost (M := M) (d i) (s₀ i) cMin
      have hMlow_le : ∀ c ∈ controlBox M η, Mlow ≤ driverCost (M := M) (d i) (s₀ i) c := by
        intro c hc
        have := singleDriverDual_le (d := d i) (s₀ := s₀ i) (η := η) (lam := 0) hc
        rw [← hMinEq] at this
        simpa [Mlow, singleDriverLagrangian_apply] using this
      let K : ℝ := max 0 ((driverCost (M := M) (d i) (s₀ i) 0 - Mlow) / (δ * (d i).basePremium))
      refine ⟨K, le_max_left _ _, ?_⟩
      refine le_csInf ((nonempty_controlBox hη).image _) ?_
      rintro _ ⟨c, hc, rfl⟩
      rw [singleDriverLagrangian_apply]
      by_cases hnorm : ‖c‖ < δ
      · have hdist : dist c (0 : Fin M → ℝ) < δ := by simpa [dist_zero_right] using hnorm
        have hdiff := hClose hdist
        rw [Real.dist_eq, abs_lt] at hdiff
        have hpen : 0 ≤ ∑ t : Fin M, K * budgetUsage (d i) c t :=
          Finset.sum_nonneg fun t _ ↦
            mul_nonneg (le_max_left _ _) (mul_nonneg (hc t).1 hBi.le)
        linarith
      · push Not at hnorm
        have hpos_norm : 0 < ‖c‖ := hδpos.trans_le hnorm
        obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin M, δ ≤ c t₀ := by
          rcases Nat.eq_zero_or_pos M with rfl | hM
          · have h0 : ‖c‖ = 0 := by simp [Pi.norm_def]
            linarith
          · have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
            obtain ⟨t₀, _, ht₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin M))
              (fun t ↦ c t) Finset.univ_nonempty
            refine ⟨t₀, ?_⟩
            have hle_nn : Finset.univ.sup (fun b ↦ ‖c b‖₊) ≤ ‖c t₀‖₊ := by
              rw [Finset.sup_le_iff]
              intro t _
              change ‖c t‖ ≤ ‖c t₀‖
              rw [Real.norm_of_nonneg (hc t).1, Real.norm_of_nonneg (hc t₀).1]
              exact ht₀max t (Finset.mem_univ t)
            have hle_real : ‖c‖ ≤ c t₀ := by
              rw [Pi.norm_def]
              calc ((Finset.univ.sup (fun b ↦ ‖c b‖₊) : NNReal) : ℝ)
                _ ≤ ((‖c t₀‖₊ : NNReal) : ℝ) := NNReal.coe_le_coe.mpr hle_nn
                _ = c t₀ := by simp [Real.norm_of_nonneg (hc t₀).1]
            exact hnorm.trans hle_real
        have hpen_t₀ : K * (δ * (d i).basePremium) ≤ K * budgetUsage (d i) c t₀ := by
          rw [budgetUsage_apply]
          have h1 : δ * (d i).basePremium ≤ c t₀ * (d i).basePremium :=
            mul_le_mul_of_nonneg_right ht₀ hBi.le
          exact mul_le_mul_of_nonneg_left h1 (le_max_left _ _)
        have hpen_sum : K * budgetUsage (d i) c t₀ ≤ ∑ t : Fin M, K * budgetUsage (d i) c t :=
          Finset.single_le_sum (fun t _ ↦
            mul_nonneg (le_max_left _ _) (mul_nonneg (hc t).1 hBi.le)) (Finset.mem_univ t₀)
        have hK_mul : driverCost (M := M) (d i) (s₀ i) 0 - Mlow ≤ K * (δ * (d i).basePremium) := by
          have hden : 0 < δ * (d i).basePremium := mul_pos hδpos hBi
          have hle_max :
              (driverCost (M := M) (d i) (s₀ i) 0 - Mlow) / (δ * (d i).basePremium) ≤ K :=
            le_max_right _ _
          have hmul := mul_le_mul_of_nonneg_right hle_max hden.le
          rwa [div_mul_cancel₀ _ hden.ne'] at hmul
        have hlow := hMlow_le c hc
        linarith
    have hEachAll : ∀ i : Fin N, ∃ K : ℝ, 0 ≤ K ∧
        (i ∈ Ipos → driverCost (M := M) (d i) (s₀ i) 0 - ε / (N : ℝ) ≤
          singleDriverDual (M := M) (d i) (s₀ i) η (fun _ ↦ K)) := by
      intro i
      by_cases hi : i ∈ Ipos
      · obtain ⟨K, hK0, hKbd⟩ := hEach i hi
        exact ⟨K, hK0, fun _ ↦ hKbd⟩
      · exact ⟨0, le_rfl, fun h ↦ absurd h hi⟩
    choose K_i hK_i_nn hK_i_bd using hEachAll
    let Kmax : ℝ := ∑ i : Fin N, K_i i
    have hKmax_nn : 0 ≤ Kmax := Finset.sum_nonneg fun i _ ↦ hK_i_nn i
    let lam : Fin M → ℝ := fun _ ↦ Kmax
    have hlam : lam ∈ dualCone M := fun _ ↦ hKmax_nn
    have hK_mono : ∀ i : Fin N,
        singleDriverDual (M := M) (d i) (s₀ i) η (fun _ ↦ K_i i) ≤
          singleDriverDual (M := M) (d i) (s₀ i) η lam := by
      intro i
      refine le_csInf ((nonempty_controlBox hη).image _) ?_
      rintro _ ⟨c, hc, rfl⟩
      refine (singleDriverDual_le (d := d i) (s₀ := s₀ i) (η := η)
        (lam := fun _ ↦ K_i i) hc).trans ?_
      simp only [singleDriverLagrangian_apply]
      refine add_le_add le_rfl (Finset.sum_le_sum fun t _ ↦ ?_)
      have hle_K : K_i i ≤ Kmax :=
        Finset.single_le_sum (fun j _ ↦ hK_i_nn j) (Finset.mem_univ i)
      exact mul_le_mul_of_nonneg_right hle_K (mul_nonneg (hc t).1 (hdB i))
    have hEachTerm : ∀ i : Fin N,
        convexifiedDriverCost (d i) (s₀ i) η (cConv i) - ε / (N : ℝ) ≤
          singleDriverDual (M := M) (d i) (s₀ i) η lam := fun i ↦ by
      by_cases hi : i ∈ Ipos
      · have hBi : 0 < (d i).basePremium := (Finset.mem_filter.mp hi).2
        have hConv0 : convexifiedDriverCost (d i) (s₀ i) η (cConv i) =
            driverCost (M := M) (d i) (s₀ i) 0 := by
          rw [hcZero i hBi, convexifiedDriverCost_zero (d i) (s₀ i) hη]
        rw [hConv0]
        exact (hK_i_bd i hi).trans (hK_mono i)
      · have hi' : (d i).basePremium = 0 := by
          have hnot : i ∉ Ipos := hi
          simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          exact le_antisymm hnot (hdB i)
        have hDual0 : singleDriverDual (M := M) (d i) (s₀ i) η 0 =
            singleDriverDual (M := M) (d i) (s₀ i) η lam := by
          have hEqLag : ∀ c : Fin M → ℝ,
              singleDriverLagrangian (d i) (s₀ i) 0 c =
                singleDriverLagrangian (d i) (s₀ i) lam c := fun c ↦ by
            simp [singleDriverLagrangian_apply, budgetUsage_apply, hi']
          have hImg : singleDriverLagrangian (d i) (s₀ i) 0 '' controlBox M η =
              singleDriverLagrangian (d i) (s₀ i) lam '' controlBox M η := by
            ext y
            constructor
            · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, (hEqLag c).symm⟩
            · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, hEqLag c⟩
          change sInf (singleDriverLagrangian (d i) (s₀ i) 0 '' controlBox M η) =
            sInf (singleDriverLagrangian (d i) (s₀ i) lam '' controlBox M η)
          rw [hImg]
        have hle0 := hZero_opt i hi'
        rw [hDual0] at hle0
        have hEpsNN : 0 ≤ ε / (N : ℝ) := div_nonneg hε.le hNpos.le
        linarith
    have hSum : ∑ i : Fin N, convexifiedDriverCost (d i) (s₀ i) η (cConv i) ≤
        pricingDualFun (M := M) d s₀ η 0 lam + ε := by
      rw [pricingDualFun_eq_decompose d s₀ hη 0 lam]
      have hZ : -(∑ t : Fin M, lam t * (0 : ℝ)) = 0 := by simp
      rw [hZ, zero_add]
      have hSum_bd : ∑ i : Fin N, (convexifiedDriverCost (d i) (s₀ i) η (cConv i) - ε / (N : ℝ)) ≤
          ∑ i : Fin N, singleDriverDual (d i) (s₀ i) η lam :=
        Finset.sum_le_sum fun i _ ↦ hEachTerm i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ hNpos.ne'] at hSum_bd
      linarith
    exact hSum.trans (add_le_add_left (le_optimalDualCost (M := M) (d := d) (s₀ := s₀)
      hη le_rfl hlam) ε)

/-! ### Non-Convexity Radius and Shapley–Folkman Duality Gap Bound -/

/-- Non-convexity radius `ρ(f_i) = sup_{c ∈ [0, η]^M} (f_i(c) - f_i^conv(c))`. -/
def nonconvexityRadius {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) (η : ℝ) : ℝ :=
  sSup ((fun c ↦ driverCost (M := M) d s₀ c - convexifiedDriverCost d s₀ η c) ''
    controlBox M η)

lemma nonconvexityRadius_def {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) (η : ℝ) :
    nonconvexityRadius (M := M) d s₀ η =
      sSup ((fun c ↦ driverCost (M := M) d s₀ c - convexifiedDriverCost d s₀ η c) ''
        controlBox M η) := rfl

lemma nonconvexityRadius_nonneg {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) {η : ℝ}
    (hη : 0 ≤ η) :
    0 ≤ nonconvexityRadius (M := M) d s₀ η := by
  have hBdd : BddAbove ((fun c : Fin M → ℝ ↦
      driverCost d s₀ c - convexifiedDriverCost d s₀ η c) '' controlBox M η) := by
    obtain ⟨cMin, _, _, hMinEq⟩ := exists_isMinOn_singleDriverLagrangian d s₀ hη 0
    have hlow : ∀ c ∈ controlBox M η, driverCost d s₀ cMin ≤ convexifiedDriverCost d s₀ η c := by
      intro c hc
      refine Convex.le_convexEnvelopeOf_of_mem (Convex.IsConvexMinorantOf.const fun y hy ↦ ?_) ?_
      · have h1 := singleDriverDual_le (d := d) (s₀ := s₀) (η := η) (lam := 0) hy
        rw [← hMinEq] at h1
        simpa [singleDriverLagrangian_apply] using h1
      · rwa [(convex_controlBox M η).convexHull_eq]
    obtain ⟨cMax, _, hMax⟩ := (isCompact_controlBox M η).exists_isMaxOn
      (nonempty_controlBox hη) (continuous_driverCost d s₀).continuousOn
    refine ⟨driverCost d s₀ cMax - driverCost d s₀ cMin, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    linarith [show driverCost d s₀ c ≤ driverCost d s₀ cMax from hMax hc, hlow c hc]
  have h0 : (0 : ℝ) = driverCost (M := M) d s₀ 0 - convexifiedDriverCost (M := M) d s₀ η 0 := by
    rw [convexifiedDriverCost_zero d s₀ hη, sub_self]
  calc (0 : ℝ)
    _ = driverCost (M := M) d s₀ 0 - convexifiedDriverCost (M := M) d s₀ η 0 := h0
    _ ≤ nonconvexityRadius d s₀ η := by
        rw [nonconvexityRadius_def]
        exact le_csSup hBdd ⟨0, zero_mem_controlBox hη, rfl⟩

/-- Uniform bound `nonconvexityRadius d s₀ η ≤ M * (B_i * η + Y_max)` for admissible drivers. -/
theorem nonconvexityRadius_le {M : ℕ} {d : DriverParams} {η Y_max : ℝ} {s₀ : ℝ × ℝ}
    (hd : d.IsAdmissible η Y_max) (hs₀ : s₀ ∈ stateDomain Y_max) (hη : 0 ≤ η) :
    nonconvexityRadius (M := M) d s₀ η ≤ (M : ℝ) * (d.basePremium * η + Y_max) := by
  refine csSup_le ((nonempty_controlBox hη).image _) ?_
  rintro _ ⟨c, hc, rfl⟩
  have h1 := driverCost_le hd hs₀ hc
  have h2 := convexifiedDriverCost_nonneg hd hs₀ hc
  linarith

/-- Uniform Shapley–Folkman primal-dual gap bound `J^*_N - J^D_N ≤ (M + 1) * M * Y_max`. -/
theorem optimalPrimalCost_sub_optimalDualCost_le {N M : ℕ} {d : Fin N → DriverParams}
    {s₀ : Fin N → ℝ × ℝ} {η Y_max B : ℝ}
    (hd : ∀ i : Fin N, (d i).IsAdmissible η Y_max)
    (hs₀ : ∀ i : Fin N, s₀ i ∈ stateDomain Y_max)
    (hY : 0 ≤ Y_max) (hη : 0 ≤ η) (hB : 0 ≤ B) :
    optimalPrimalCost (M := M) d s₀ η B - optimalDualCost (M := M) d s₀ η B ≤
      ((M + 1 : ℕ) : ℝ) * ((M : ℝ) * Y_max) := by
  have hStrong : optimalConvexifiedPrimalCost (M := M) d s₀ η B =
      optimalDualCost (M := M) d s₀ η B := by
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · exact optimalConvexifiedPrimalCost_eq_optimalDualCost_of_zero_budget
        (fun i ↦ (hd i).1) s₀ hη
    · exact optimalConvexifiedPrimalCost_eq_optimalDualCost_of_pos d s₀ hη hBpos
  rw [← hStrong]
  obtain ⟨cConv, hcConv, _, hEqConv⟩ :=
    exists_isMinOn_convexifiedPrimalObj (M := M) d s₀ hη hB
  rw [← hEqConv]
  let S : Fin N → Set (ℝ × (Fin M → ℝ)) := fun i ↦
    (fun c : Fin M → ℝ ↦ (driverCost (d i) (s₀ i) c, budgetUsage (d i) c)) '' controlBox M η
  have hy₀_mem : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      (convexifiedDriverCost (d i) (s₀ i) η (cConv i), budgetUsage (d i) (cConv i)) ∈
        convexHull ℝ (S i) := by
    intro i _
    obtain ⟨w, p, hw0, hw1, hp, hsum, hval⟩ :=
      exists_caratheodory_convexifiedDriverCost (d i) (s₀ i) η (hcConv.1 i)
    have hCenter : (convexifiedDriverCost (d i) (s₀ i) η (cConv i), budgetUsage (d i) (cConv i)) =
        (Finset.univ : Finset (Fin (M + 1))).centerMass w
          (fun j ↦ (driverCost (d i) (s₀ i) (p j), budgetUsage (d i) (p j))) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      refine Prod.ext ?_ ?_
      · change convexifiedDriverCost (d i) (s₀ i) η (cConv i) =
          (∑ j : Fin (M + 1), w j • (driverCost (d i) (s₀ i) (p j), budgetUsage (d i) (p j))).1
        rw [Prod.fst_sum]
        simpa [Prod.fst_smul, smul_eq_mul] using hval.symm
      · ext t
        have hsum_t : (∑ j : Fin (M + 1), w j * p j t) = cConv i t := by
          have h := congr_fun hsum t
          simpa [Finset.sum_apply, smul_eq_mul] using h
        simp only [Prod.snd_sum, Finset.sum_apply, budgetUsage_apply]
        rw [← hsum_t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul, mul_assoc]
    rw [hCenter]
    exact Finset.centerMass_mem_convexHull _ (fun j _ ↦ hw0 j) (by rw [hw1]; exact zero_lt_one)
      fun j _ ↦ ⟨p j, hp j, rfl⟩
  have hfin : Module.finrank ℝ (ℝ × (Fin M → ℝ)) = M + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; ring
  obtain ⟨y, hy_hull, hy_sum, I_gap, _, hI_card, hy_mem⟩ :=
    Convex.shapley_folkman (Finset.univ : Finset (Fin N)) S hy₀_mem
  have hI_le : I_gap.card ≤ M + 1 := by simpa [hfin] using hI_card
  have hPick : ∀ i : Fin N, ∃ c_i ∈ controlBox M η,
      (i ∉ I_gap → (driverCost (d i) (s₀ i) c_i, budgetUsage (d i) c_i) = y i) ∧
      (i ∈ I_gap → c_i = 0) := by
    intro i
    by_cases hi : i ∈ I_gap
    · exact ⟨0, zero_mem_controlBox hη, fun hnot ↦ (hnot hi).elim, fun _ ↦ rfl⟩
    · obtain ⟨c_i, hc_i, hEq_i⟩ := hy_mem i (Finset.mem_univ i) hi
      exact ⟨c_i, hc_i, fun _ ↦ hEq_i, fun hbad ↦ (hi hbad).elim⟩
  choose cBar hcBar_box hcBar_out hcBar_in using hPick
  have hcBar_feas : cBar ∈ primalFeasibleSet (M := M) d η B := by
    refine ⟨hcBar_box, fun t ↦ ?_⟩
    calc ∑ i : Fin N, budgetUsage (d i) (cBar i) t
      _ = ∑ i ∈ (Finset.univ : Finset (Fin N)) \ I_gap, budgetUsage (d i) (cBar i) t +
            ∑ i ∈ I_gap, budgetUsage (d i) (cBar i) t :=
          (Finset.sum_sdiff (Finset.subset_univ I_gap)).symm
      _ = ∑ i ∈ Finset.univ \ I_gap, (y i).2 t + 0 := by
          congr 1
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hnot : i ∉ I_gap := (Finset.mem_sdiff.mp hi).2
            exact congr_fun (congr_arg Prod.snd (hcBar_out i hnot)) t
          · refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [hcBar_in i hi, budgetUsage_apply, Pi.zero_apply, zero_mul]
      _ ≤ ∑ i : Fin N, (y i).2 t := by
          rw [add_zero]
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ ↦ ?_
          have hyi_mem : y i ∈ convexHull ℝ (S i) := hy_hull i (Finset.mem_univ i)
          have hSub : S i ⊆ {p : ℝ × (Fin M → ℝ) | 0 ≤ p.2 t} := by
            rintro _ ⟨c_i, hc_i, rfl⟩
            exact mul_nonneg (hc_i t).1 (hd i).1
          have hConvSet : Convex ℝ {p : ℝ × (Fin M → ℝ) | 0 ≤ p.2 t} := by
            intro p₁ hp₁ p₂ hp₂ a b ha hb _
            change 0 ≤ a * p₁.2 t + b * p₂.2 t
            exact add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂)
          exact convexHull_min hSub hConvSet hyi_mem
      _ = ∑ i : Fin N, budgetUsage (d i) (cConv i) t := by
          have h2 := congr_arg Prod.snd hy_sum
          simpa only [Prod.snd_sum, Finset.sum_apply] using congr_fun h2 t
      _ ≤ B := hcConv.2 t
  have hCostSum : ∑ i : Fin N, (y i).1 =
      ∑ i : Fin N, convexifiedDriverCost (d i) (s₀ i) η (cConv i) := by
    simpa only [Prod.fst_sum] using congr_arg Prod.fst hy_sum
  have hy_nonneg : ∀ i : Fin N, 0 ≤ (y i).1 := fun i ↦ by
    have hyi_mem : y i ∈ convexHull ℝ (S i) := hy_hull i (Finset.mem_univ i)
    have hSub : S i ⊆ {p : ℝ × (Fin M → ℝ) | 0 ≤ p.1} := by
      rintro _ ⟨c_i, hc_i, rfl⟩
      exact driverCost_nonneg (hd i) (hs₀ i) hc_i
    have hConvSet : Convex ℝ {p : ℝ × (Fin M → ℝ) | 0 ≤ p.1} := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb _
      change 0 ≤ a * p₁.1 + b * p₂.1
      exact add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂)
    exact convexHull_min hSub hConvSet hyi_mem
  have hSplit1 : primalObj (M := M) d s₀ cBar =
      ∑ i ∈ Finset.univ \ I_gap, (y i).1 + ∑ i ∈ I_gap, driverCost (M := M) (d i) (s₀ i) 0 := by
    rw [primalObj_apply, ← Finset.sum_sdiff (Finset.subset_univ I_gap)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact congr_arg Prod.fst (hcBar_out i (Finset.mem_sdiff.mp hi).2)
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hc0 : cBar i = (0 : Fin M → ℝ) := hcBar_in i hi
      rw [hc0]
  have hSplit2 : ∑ i : Fin N, (y i).1 =
      ∑ i ∈ Finset.univ \ I_gap, (y i).1 + ∑ i ∈ I_gap, (y i).1 :=
    (Finset.sum_sdiff (Finset.subset_univ I_gap)).symm
  have hObj_le : primalObj (M := M) d s₀ cBar - convexifiedPrimalObj (M := M) d s₀ η cConv ≤
      ((M + 1 : ℕ) : ℝ) * ((M : ℝ) * Y_max) := by
    calc primalObj (M := M) d s₀ cBar - convexifiedPrimalObj (M := M) d s₀ η cConv
      _ = (∑ i ∈ Finset.univ \ I_gap, (y i).1 + ∑ i ∈ I_gap, driverCost (M := M) (d i) (s₀ i) 0) -
            (∑ i ∈ Finset.univ \ I_gap, (y i).1 + ∑ i ∈ I_gap, (y i).1) := by
          rw [hSplit1]
          have hC : convexifiedPrimalObj (M := M) d s₀ η cConv =
              ∑ i ∈ Finset.univ \ I_gap, (y i).1 + ∑ i ∈ I_gap, (y i).1 := by
            rw [← hSplit2, hCostSum]; rfl
          rw [hC]
      _ = ∑ i ∈ I_gap, (driverCost (M := M) (d i) (s₀ i) 0 - (y i).1) := by
          rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ _ ∈ I_gap, ((M : ℝ) * Y_max) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h0 := driverCost_zero_le (M := M) (hd i) (hs₀ i)
          have h1 := hy_nonneg i
          linarith
      _ = (I_gap.card : ℝ) * ((M : ℝ) * Y_max) := by simp [nsmul_eq_mul]
      _ ≤ ((M + 1 : ℕ) : ℝ) * ((M : ℝ) * Y_max) := by
          have hcast : (I_gap.card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hI_le
          exact mul_le_mul_of_nonneg_right hcast (mul_nonneg (Nat.cast_nonneg M) hY)
  exact (sub_le_sub_right (optimalPrimalCost_le hcBar_feas) _).trans hObj_le

/-- Asymptotic optimality under linearly scaling budget `B = N * b` (`b ≥ 0`): the relative
duality gap `(J^*_N - J^D_N) / N` vanishes as `N → ∞`. -/
theorem tendsto_relativeDualityGap_atTop (M : ℕ) {η Y_max b : ℝ} (hY : 0 ≤ Y_max) (hη : 0 ≤ η)
    (hb : 0 ≤ b) (dSeq : ∀ N : ℕ, Fin N → DriverParams) (sSeq : ∀ N : ℕ, Fin N → ℝ × ℝ)
    (hd : ∀ N (i : Fin N), (dSeq N i).IsAdmissible η Y_max)
    (hs : ∀ N (i : Fin N), sSeq N i ∈ stateDomain Y_max) :
    Filter.Tendsto (fun N : ℕ ↦
      (optimalPrimalCost (M := M) (dSeq N) (sSeq N) η ((N : ℝ) * b) -
        optimalDualCost (M := M) (dSeq N) (sSeq N) η ((N : ℝ) * b)) / (N : ℝ))
      Filter.atTop (𝓝 0) := by
  let C : ℝ := ((M + 1 : ℕ) : ℝ) * ((M : ℝ) * Y_max)
  have hC_nn : 0 ≤ C := by positivity
  have hUp : Filter.Tendsto (fun N : ℕ ↦ C / (N : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun N _ ↦ ?_⟩
    have hGap := optimalDualCost_le_optimalPrimalCost (M := M) (dSeq N) (sSeq N) hη
      (mul_nonneg (Nat.cast_nonneg N) hb)
    exact div_nonneg (sub_nonneg.mpr hGap) (Nat.cast_nonneg N)
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hBound := optimalPrimalCost_sub_optimalDualCost_le (M := M) (hd N) (hs N) hY hη
      (mul_nonneg hNpos.le hb)
    exact div_le_div_of_nonneg_right hBound hNpos.le

/-! ### Repaired Corollary 1 and Counterexample to the Literal Printed Corollary 1 -/

/-- Repaired sharp relative duality gap bound
`(J^*_N - J^D_N) / N ≤ ((M + 1) * M * Y_max) / N` for `N ≥ 1`. -/
theorem relativeDualityGap_le_sharp {N M : ℕ} (hN : 0 < N) {d : Fin N → DriverParams}
    {s₀ : Fin N → ℝ × ℝ} {η Y_max B : ℝ}
    (hd : ∀ i : Fin N, (d i).IsAdmissible η Y_max)
    (hs₀ : ∀ i : Fin N, s₀ i ∈ stateDomain Y_max)
    (hY : 0 ≤ Y_max) (hη : 0 ≤ η) (hB : 0 ≤ B) :
    (optimalPrimalCost (M := M) d s₀ η B - optimalDualCost (M := M) d s₀ η B) / (N : ℝ) ≤
      (((M + 1 : ℕ) : ℝ) * ((M : ℝ) * Y_max)) / (N : ℝ) :=
  div_le_div_of_nonneg_right
    (optimalPrimalCost_sub_optimalDualCost_le hd hs₀ hY hη hB) (Nat.cast_pos.mpr hN).le

end Papers.arxiv_2605_06954

end
