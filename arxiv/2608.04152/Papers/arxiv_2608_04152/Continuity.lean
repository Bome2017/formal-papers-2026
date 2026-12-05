module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Zero-error expectation
   equals amortized query complexity", arXiv:2608.04152, https://arxiv.org/abs/2608.04152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2608_04152.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity of Expected Distributional Query Complexity (`arXiv:2608.04152`)

Formalization of Section 3 (`Proof_continuity_fixed.tex`) of Daiki Suruga, *Zero-error expectation
equals amortized query complexity* (`arXiv:2608.04152`), proving continuity of
`expDistAbortComplexity f μ ε δ` in the error parameter `ε` both at positive error (`Lem_conti_CD`)
and at zero error (`Lem_conti_0_CD`).

## Main definitions

* `minSupportWeight`: the minimum positive probability `μ_min = min_{x ∈ supp(μ)} μ(x)`.

## Main results

* `tendsto_expDistAbortComplexity_pos` (`Lem_conti_CD`): continuity of
  `ρ ↦ expDistAbortComplexity f μ ρ δ` at every `ε > 0` for `δ ≥ 0`.
* `expDistAbortComplexity_le_add_sqrt` (`Lem_conti_0_CD`): for `0 < ε` with
  `√ε < minSupportWeight μ` and `α, δ, δ' ≥ 0`,
  `D̄^μ_{α, δ + √ε δ'}(f) ≤ D̄^μ_{ε, δ}(f) + √ε D̄^μ_{α/√ε, δ'}(f)`.
* `tendsto_expDistAbortComplexity_zero` (`Lem_conti_0_CD`, continuity at zero):
  right-continuity of `ε ↦ expDistAbortComplexity f μ ε δ` at `ε = 0`.
-/

public section

namespace Papers.arxiv_2608_04152

open Cslib Convexity Filter Finset
open scoped Topology BigOperators

section Continuity

variable {ι Z : Type*}

/-- Minimum positive probability weight `μ_min := min_{x ∈ supp(μ)} μ(x)` of a finitely supported
distribution `μ`. -/
noncomputable def minSupportWeight (μ : StdSimplex ℝ (ι → Bool)) : ℝ :=
  (μ.weights.support.image fun x ↦ μ.weights x).min' (μ.support_weights_nonempty.image _)

/-- `minSupportWeight μ` is strictly positive. -/
theorem minSupportWeight_pos (μ : StdSimplex ℝ (ι → Bool)) : 0 < minSupportWeight μ := by
  have hmem := Finset.min'_mem (μ.weights.support.image fun x ↦ μ.weights x)
    (μ.support_weights_nonempty.image _)
  obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hmem
  rw [minSupportWeight, ← hEq]
  exact (μ.weights_nonneg x).lt_of_ne' (Finsupp.mem_support_iff.mp hx)

/-- Every element in the support of `μ` has weight at least `minSupportWeight μ`. -/
theorem minSupportWeight_le {μ : StdSimplex ℝ (ι → Bool)} {x : ι → Bool}
    (hx : x ∈ μ.weights.support) : minSupportWeight μ ≤ μ.weights x :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

/-- Interpolation bound: mixing an algorithm of error `ε₂` with a deterministic zero-error tree
yields error `ε₁` (`0 < ε₁ ≤ ε₂`) at cost `(ε₁ / ε₂) * D̄^μ_{ε₂, δ}(f) + (1 - ε₁ / ε₂) * m`. -/
private theorem expDistAbortComplexity_interp_le [Fintype ι]
    {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)}
    (hμ : SupportedOn μ X) (hf : TotalOn f X) {ε₁ ε₂ δ : ℝ}
    (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) (hδ : 0 ≤ δ) :
    expDistAbortComplexity f μ ε₁ δ ≤
      (ε₁ / ε₂) * expDistAbortComplexity f μ ε₂ δ + (1 - ε₁ / ε₂) * (Fintype.card ι : ℝ) := by
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hle
  have hlam0 : 0 ≤ ε₁ / ε₂ := div_nonneg hε₁.le hε₂.le
  have hlam1 : ε₁ / ε₂ ≤ 1 := (div_le_one hε₂).mpr hle
  obtain ⟨t₀, ht₀, hd₀⟩ := exists_det_zero_error_dist hμ hf
  let A₀ : RandomizedDecisionTree ι (Option Z) := liftAbort (StdSimplex.single t₀)
  have hA₀_err : distAbortErrorProb A₀ μ f = 0 := by
    rw [distAbortErrorProb_liftAbort, distRelErrorProb_single, ht₀]
  have hA₀_ab : distAbortProb A₀ μ = 0 := distAbortProb_liftAbort _ _
  have hA₀_cost : distExpectedCost A₀ μ ≤ Fintype.card ι := by
    rw [distExpectedCost_liftAbort, distExpectedCost_single, DecisionTree.distributionalCost_eq_sum]
    exact StdSimplex.sum_mul_le_of_forall_le fun x _ ↦
      Nat.cast_le.mpr ((t₀.cost_le_depth x).trans hd₀)
  suffices ∀ η : ℝ, 0 < η →
      expDistAbortComplexity f μ ε₁ δ ≤
        (ε₁ / ε₂) * (expDistAbortComplexity f μ ε₂ δ + η) +
          (1 - ε₁ / ε₂) * (Fintype.card ι : ℝ) by
    by_contra! hlt
    set gap := expDistAbortComplexity f μ ε₁ δ -
      ((ε₁ / ε₂) * expDistAbortComplexity f μ ε₂ δ + (1 - ε₁ / ε₂) * (Fintype.card ι : ℝ))
    have hgap : 0 < gap := sub_pos.mpr hlt
    have hspec := this (gap / 2) (by positivity)
    have hmul : (ε₁ / ε₂) * (gap / 2) ≤ gap / 2 := by
      nlinarith [hlam1, hgap]
    linarith
  intro η hη
  obtain ⟨A, hA, hc⟩ := exists_validDistAbort_cost_lt hμ hf hε₂.le hδ hη
  let B := simplexMix A A₀ hlam0 hlam1
  have hB : ValidDistAbort B f μ ε₁ δ := by
    constructor
    · rw [distAbortErrorProb_simplexMix, hA₀_err, mul_zero, add_zero]
      calc (ε₁ / ε₂) * distAbortErrorProb A μ f ≤ (ε₁ / ε₂) * ε₂ :=
            mul_le_mul_of_nonneg_left hA.1 hlam0
        _ = ε₁ := div_mul_cancel₀ ε₁ hε₂.ne'
    · rw [distAbortProb_simplexMix, hA₀_ab, mul_zero, add_zero]
      calc (ε₁ / ε₂) * distAbortProb A μ ≤ 1 * δ :=
            mul_le_mul hlam1 hA.2 (distAbortProb_nonneg A μ) zero_le_one
        _ = δ := one_mul δ
  calc expDistAbortComplexity f μ ε₁ δ ≤ distExpectedCost B μ := expDistAbortComplexity_le hB
    _ = (ε₁ / ε₂) * distExpectedCost A μ + (1 - ε₁ / ε₂) * distExpectedCost A₀ μ :=
        distExpectedCost_simplexMix A A₀ hlam0 hlam1 μ
    _ ≤ (ε₁ / ε₂) * (expDistAbortComplexity f μ ε₂ δ + η) +
          (1 - ε₁ / ε₂) * (Fintype.card ι : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hc.le hlam0)
          (mul_le_mul_of_nonneg_left hA₀_cost (sub_nonneg.mpr hlam1))

variable [Finite ι]

/-- **Lemma (`Lem_conti_CD`, `Proof_continuity_fixed.tex:4-8`):**
for any total relation `f` on `X`, distribution `μ` supported on `X`, `ε > 0`, and `δ ≥ 0`,
`ρ ↦ D̄^μ_{ρ, δ}(f)` is continuous at `ε`. -/
theorem tendsto_expDistAbortComplexity_pos
    {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)}
    (hμ : SupportedOn μ X) (hf : TotalOn f X) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    Tendsto (fun ρ ↦ expDistAbortComplexity f μ ρ δ) (𝓝 ε)
      (𝓝 (expDistAbortComplexity f μ ε δ)) := by
  have := Fintype.ofFinite ι
  rw [Metric.tendsto_nhds_nhds]
  intro τ hτ
  let M : ℝ := (Fintype.card ι : ℝ) + 1
  have hM : 0 < M := by positivity
  refine ⟨min (ε / 2) (τ * ε / M), lt_min (by positivity) (by positivity), fun ρ hρ ↦ ?_⟩
  rw [Real.dist_eq] at hρ ⊢
  have hρ_half : |ρ - ε| < ε / 2 := lt_of_lt_of_le hρ (min_le_left _ _)
  have hρ_bound : |ρ - ε| < τ * ε / M := lt_of_lt_of_le hρ (min_le_right _ _)
  have hρ_pos : 0 < ρ := by
    have := (abs_lt.mp hρ_half).1
    linarith
  have hcard_le_M : (Fintype.card ι : ℝ) ≤ M := by
    dsimp only [M]; linarith
  have hdiff : |expDistAbortComplexity f μ ρ δ - expDistAbortComplexity f μ ε δ| ≤
      M * |ρ - ε| / ε := by
    rcases le_total ε ρ with hle | hle
    · have hanti : expDistAbortComplexity f μ ρ δ ≤ expDistAbortComplexity f μ ε δ :=
        expDistAbortComplexity_anti hμ hf hε.le hδ hle le_rfl
      have hinterp := expDistAbortComplexity_interp_le hμ hf hε hle hδ
      have hnonneg := expDistAbortComplexity_nonneg hμ hf hρ_pos.le hδ
      have h1 : expDistAbortComplexity f μ ε δ - expDistAbortComplexity f μ ρ δ ≤
          (1 - ε / ρ) * (Fintype.card ι : ℝ) := by
        have : (ε / ρ) * expDistAbortComplexity f μ ρ δ ≤ expDistAbortComplexity f μ ρ δ :=
          mul_le_of_le_one_left hnonneg ((div_le_one hρ_pos).mpr hle)
        linarith
      have h2 : 1 - ε / ρ = (ρ - ε) / ρ := by field_simp
      have h3 : (ρ - ε) / ρ ≤ |ρ - ε| / ε := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hε hle
      rw [abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub]
      calc expDistAbortComplexity f μ ε δ - expDistAbortComplexity f μ ρ δ
          ≤ ((ρ - ε) / ρ) * (Fintype.card ι : ℝ) := h2 ▸ h1
        _ ≤ (|ρ - ε| / ε) * M :=
            mul_le_mul h3 hcard_le_M (Nat.cast_nonneg _) (div_nonneg (abs_nonneg _) hε.le)
        _ = M * |ρ - ε| / ε := by ring
    · have hanti : expDistAbortComplexity f μ ε δ ≤ expDistAbortComplexity f μ ρ δ :=
        expDistAbortComplexity_anti hμ hf hρ_pos.le hδ hle le_rfl
      have hinterp := expDistAbortComplexity_interp_le hμ hf hρ_pos hle hδ
      have hnonneg := expDistAbortComplexity_nonneg hμ hf hε.le hδ
      have h1 : expDistAbortComplexity f μ ρ δ - expDistAbortComplexity f μ ε δ ≤
          (1 - ρ / ε) * (Fintype.card ι : ℝ) := by
        have : (ρ / ε) * expDistAbortComplexity f μ ε δ ≤ expDistAbortComplexity f μ ε δ :=
          mul_le_of_le_one_left hnonneg ((div_le_one hε).mpr hle)
        linarith
      have h2 : 1 - ρ / ε = (ε - ρ) / ε := by field_simp
      have h3 : ε - ρ = |ρ - ε| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      rw [abs_of_nonneg (sub_nonneg.mpr hanti)]
      calc expDistAbortComplexity f μ ρ δ - expDistAbortComplexity f μ ε δ
          ≤ (|ρ - ε| / ε) * (Fintype.card ι : ℝ) := by rwa [h2, h3] at h1
        _ ≤ (|ρ - ε| / ε) * M :=
            mul_le_mul_of_nonneg_left hcard_le_M (div_nonneg (abs_nonneg _) hε.le)
        _ = M * |ρ - ε| / ε := by ring
  calc |expDistAbortComplexity f μ ρ δ - expDistAbortComplexity f μ ε δ|
      ≤ M * |ρ - ε| / ε := hdiff
    _ < M * (τ * ε / M) / ε := by
        gcongr
    _ = τ := by
        field_simp [hM.ne', hε.ne']

/-- **Lemma (`Lem_conti_0_CD`, `Proof_continuity_fixed.tex:32-41`):**
for `δ, δ' ≥ 0`, `ε > 0` with `√ε < minSupportWeight μ`, and `α ≥ 0` (in particular
`α ∈ [0, √ε)`),
`D̄^μ_{α, δ + √ε δ'}(f) ≤ D̄^μ_{ε, δ}(f) + √ε D̄^μ_{α / √ε, δ'}(f)`. -/
theorem expDistAbortComplexity_le_add_sqrt
    {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)}
    (hμ : SupportedOn μ X) (hf : TotalOn f X) {ε α δ δ' : ℝ}
    (hε : 0 < ε) (hμmin : Real.sqrt ε < minSupportWeight μ)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    expDistAbortComplexity f μ α (δ + Real.sqrt ε * δ') ≤
      expDistAbortComplexity f μ ε δ +
        Real.sqrt ε * expDistAbortComplexity f μ (α / Real.sqrt ε) δ' := by
  classical
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hαdiv : 0 ≤ α / Real.sqrt ε := div_nonneg hα hsq_pos.le
  suffices h : ∀ η : ℝ, 0 < η →
      expDistAbortComplexity f μ α (δ + Real.sqrt ε * δ') ≤
        expDistAbortComplexity f μ ε δ +
          Real.sqrt ε * expDistAbortComplexity f μ (α / Real.sqrt ε) δ' +
          (1 + Real.sqrt ε) * η by
    by_contra! hlt
    set gap := expDistAbortComplexity f μ α (δ + Real.sqrt ε * δ') -
      (expDistAbortComplexity f μ ε δ +
        Real.sqrt ε * expDistAbortComplexity f μ (α / Real.sqrt ε) δ')
    have hgap : 0 < gap := sub_pos.mpr hlt
    have hpos : 0 < 1 + Real.sqrt ε := by linarith
    have hspec := h (gap / (2 * (1 + Real.sqrt ε))) (by positivity)
    have hmul : (1 + Real.sqrt ε) * (gap / (2 * (1 + Real.sqrt ε))) = gap / 2 := by
      field_simp
    linarith
  intro η hη
  obtain ⟨A, hA, hcA⟩ := exists_validDistAbort_cost_lt hμ hf hε.le hδ hη
  obtain ⟨A', hA', hcA'⟩ := exists_validDistAbort_cost_lt hμ hf hαdiv hδ' hη
  -- Call a deterministic tree bad if it makes a non-abort mistake on some `x ∈ supp(μ)`.
  let isBad : DecisionTree ι (Option Z) → Prop := fun t ↦
    ∃ x ∈ μ.weights.support, ∃ z, t.eval x = some z ∧ ¬ f x z
  let badProb : ℝ := A.weights.sum fun t w ↦ w * if isBad t then 1 else 0
  have hbad_nonneg : 0 ≤ badProb :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (A.weights_nonneg t) (by split_ifs <;> norm_num)
  -- Step 1: `badProb < √ε`, because every bad tree contributes at least `μ_min` to error.
  have hbad_lt : badProb < Real.sqrt ε := by
    have hlow : minSupportWeight μ * badProb ≤ distAbortErrorProb A μ f := by
      have hswap : distAbortErrorProb A μ f =
          A.weights.sum fun t w ↦ w * (μ.weights.sum fun x v ↦
            v * match t.eval x with | some z => if f x z then (0 : ℝ) else 1 | none => 0) := by
        simp only [distAbortErrorProb_eq_sum, abortErrorProb_eq_sum, Finsupp.sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
      rw [hswap]
      simp only [badProb, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [mul_left_comm, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (A.weights_nonneg t)
      have hnn (y : ι → Bool) :
          0 ≤ μ.weights y * match t.eval y with
            | some z => if f y z then (0 : ℝ) else 1 | none => 0 := by
        refine mul_nonneg (μ.weights_nonneg y) ?_
        cases t.eval y with
        | none => exact le_rfl
        | some z => dsimp only; split_ifs <;> norm_num
      by_cases hbt : isBad t
      · simp only [hbt, ite_true, mul_one]
        obtain ⟨x, hx, z, htz, hnf⟩ := hbt
        have hterm : μ.weights x * (match t.eval x with
            | some z => if f x z then (0 : ℝ) else 1 | none => 0) = μ.weights x := by
          simp [htz, hnf]
        calc minSupportWeight μ ≤ μ.weights x := minSupportWeight_le hx
          _ = μ.weights x * (match t.eval x with
                | some z => if f x z then (0 : ℝ) else 1 | none => 0) := hterm.symm
          _ ≤ ∑ y ∈ μ.weights.support, μ.weights y *
                (match t.eval y with | some z => if f y z then (0 : ℝ) else 1 | none => 0) :=
              Finset.single_le_sum (fun y _ ↦ hnn y) hx
      · simp only [hbt, ite_false, mul_zero]
        exact Finset.sum_nonneg fun y _ ↦ hnn y
    have hmul_le : minSupportWeight μ * badProb ≤ ε := hlow.trans hA.1
    have hsq_mul : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    have hmin_pos := minSupportWeight_pos μ
    by_contra! hge
    have hlt1 : Real.sqrt ε * Real.sqrt ε < minSupportWeight μ * Real.sqrt ε :=
      mul_lt_mul_of_pos_right hμmin hsq_pos
    have hle2 : minSupportWeight μ * Real.sqrt ε ≤ minSupportWeight μ * badProb :=
      mul_le_mul_of_nonneg_left hge hmin_pos.le
    linarith
  -- Step 2: Construct `A_tilde`: keep good trees from `A`, replace bad trees by `A'`.
  let Atilde : RandomizedDecisionTree ι (Option Z) :=
    simplexBind A fun t ↦ if isBad t then A' else StdSimplex.single t
  -- Error bound on `Atilde`: good trees contribute 0 on `supp(μ)`, bad trees contribute `A'`.
  have hAtilde_err : distAbortErrorProb Atilde μ f ≤ α := by
    have hpt : ∀ x ∈ μ.weights.support,
        abortErrorProb Atilde f x = badProb * abortErrorProb A' f x := by
      intro x hx
      rw [show Atilde = simplexBind A (fun t ↦ if isBad t then A' else StdSimplex.single t)
        from rfl, abortErrorProb_simplexBind]
      simp only [badProb, Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hbt : isBad t
      · simp [hbt]
      · simp only [hbt, ite_false, mul_zero, zero_mul, abortErrorProb_single]
        cases hte : t.eval x with
        | none => simp
        | some z =>
          have hfxz : f x z := by
            by_contra hnf
            exact hbt ⟨x, hx, z, hte, hnf⟩
          simp [hfxz]
    have hdist : distAbortErrorProb Atilde μ f = badProb * distAbortErrorProb A' μ f := by
      simp only [distAbortErrorProb_eq_sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hpt x hx]
      ring
    rw [hdist]
    calc badProb * distAbortErrorProb A' μ f
        ≤ Real.sqrt ε * (α / Real.sqrt ε) :=
          mul_le_mul hbad_lt.le hA'.1 (distAbortErrorProb_nonneg A' μ f) hsq_pos.le
      _ = α := mul_div_cancel₀ α hsq_pos.ne'
  -- Abort bound on `Atilde`: `≤ distAbortProb A μ + badProb * distAbortProb A' μ ≤ δ + √ε * δ'`.
  have hAtilde_ab : distAbortProb Atilde μ ≤ δ + Real.sqrt ε * δ' := by
    have hpt : ∀ x : ι → Bool,
        abortProb Atilde x ≤ abortProb A x + badProb * abortProb A' x := by
      intro x
      rw [show Atilde = simplexBind A (fun t ↦ if isBad t then A' else StdSimplex.single t)
        from rfl, abortProb_simplexBind, abortProb_eq_sum]
      simp only [badProb, Finsupp.sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      by_cases hbt : isBad t
      · simp only [hbt, ite_true, mul_one]
        have hnonneg : 0 ≤ A.weights t * (if t.eval x = none then (1 : ℝ) else 0) :=
          mul_nonneg (A.weights_nonneg t) (by split_ifs <;> norm_num)
        linarith
      · simp [hbt, abortProb_single]
    calc distAbortProb Atilde μ
        = μ.weights.sum fun x w ↦ w * abortProb Atilde x := distAbortProb_eq_sum Atilde μ
      _ ≤ μ.weights.sum fun x w ↦ w * (abortProb A x + badProb * abortProb A' x) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (μ.weights_nonneg x)
      _ = distAbortProb A μ + badProb * distAbortProb A' μ := by
          simp only [distAbortProb_eq_sum, Finsupp.sum, mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ δ + Real.sqrt ε * δ' :=
          add_le_add hA.2 (mul_le_mul hbad_lt.le hA'.2 (distAbortProb_nonneg A' μ) hsq_pos.le)
  -- Expected cost bound on `Atilde`.
  have hAtilde_cost : distExpectedCost Atilde μ ≤
      distExpectedCost A μ + Real.sqrt ε * distExpectedCost A' μ := by
    have hpt : ∀ x : ι → Bool,
        Atilde.expectedCost x ≤ A.expectedCost x + badProb * A'.expectedCost x := by
      intro x
      rw [show Atilde = simplexBind A (fun t ↦ if isBad t then A' else StdSimplex.single t)
        from rfl, expectedCost_simplexBind, RandomizedDecisionTree.expectedCost_eq_sum]
      simp only [badProb, Finsupp.sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      by_cases hbt : isBad t
      · simp only [hbt, ite_true, mul_one]
        have hnonneg : 0 ≤ A.weights t * (t.cost x : ℝ) :=
          mul_nonneg (A.weights_nonneg t) (Nat.cast_nonneg _)
        linarith
      · simp [hbt]
    calc distExpectedCost Atilde μ
        = μ.weights.sum fun x w ↦ w * Atilde.expectedCost x := distExpectedCost_eq_sum Atilde μ
      _ ≤ μ.weights.sum fun x w ↦ w * (A.expectedCost x + badProb * A'.expectedCost x) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (μ.weights_nonneg x)
      _ = distExpectedCost A μ + badProb * distExpectedCost A' μ := by
          simp only [distExpectedCost_eq_sum, Finsupp.sum, mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ distExpectedCost A μ + Real.sqrt ε * distExpectedCost A' μ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hbad_lt.le (distExpectedCost_nonneg A' μ))
  calc expDistAbortComplexity f μ α (δ + Real.sqrt ε * δ')
      ≤ distExpectedCost Atilde μ := expDistAbortComplexity_le ⟨hAtilde_err, hAtilde_ab⟩
    _ ≤ distExpectedCost A μ + Real.sqrt ε * distExpectedCost A' μ := hAtilde_cost
    _ ≤ (expDistAbortComplexity f μ ε δ + η) +
          Real.sqrt ε * (expDistAbortComplexity f μ (α / Real.sqrt ε) δ' + η) :=
        add_le_add hcA.le (mul_le_mul_of_nonneg_left hcA'.le hsq_pos.le)
    _ = expDistAbortComplexity f μ ε δ +
          Real.sqrt ε * expDistAbortComplexity f μ (α / Real.sqrt ε) δ' +
          (1 + Real.sqrt ε) * η := by ring

/-- **Lemma (`Lem_conti_0_CD`, continuity at zero, `Proof_continuity_fixed.tex:40-41`):**
for any total relation `f` on `X`, distribution `μ` supported on `X`, and `δ ≥ 0`,
`ε ↦ D̄^μ_{ε, δ}(f)` is right-continuous at `ε = 0`. -/
theorem tendsto_expDistAbortComplexity_zero
    {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)}
    (hμ : SupportedOn μ X) (hf : TotalOn f X) {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun ε ↦ expDistAbortComplexity f μ ε δ) (𝓝[≥] 0)
      (𝓝 (expDistAbortComplexity f μ 0 δ)) := by
  have := Fintype.ofFinite ι
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro τ hτ
  let M : ℝ := (Fintype.card ι : ℝ) + 1
  have hM : 0 < M := by positivity
  let r : ℝ := min (minSupportWeight μ / 2) (τ / (2 * M))
  have hr : 0 < r := lt_min (div_pos (minSupportWeight_pos μ) two_pos) (by positivity)
  refine ⟨r ^ 2, sq_pos_of_pos hr, fun ε hε0 hdist ↦ ?_⟩
  rw [Set.mem_Ici] at hε0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hε0] at hdist
  rw [Real.dist_eq]
  rcases eq_or_lt_of_le hε0 with rfl | hεpos
  · simpa using hτ
  · have hsq_lt : Real.sqrt ε < r := by
      rw [Real.sqrt_lt' hr]
      exact hdist
    have hsq_min : Real.sqrt ε < minSupportWeight μ := by
      have h1 : r ≤ minSupportWeight μ / 2 := min_le_left _ _
      linarith [minSupportWeight_pos μ]
    have hanti : expDistAbortComplexity f μ ε δ ≤ expDistAbortComplexity f μ 0 δ :=
      expDistAbortComplexity_anti hμ hf le_rfl hδ hε0 le_rfl
    have hup := expDistAbortComplexity_le_add_sqrt hμ hf hεpos hsq_min le_rfl hδ le_rfl
    simp only [mul_zero, add_zero, zero_div] at hup
    have h00_le : expDistAbortComplexity f μ 0 0 ≤ M := by
      calc expDistAbortComplexity f μ 0 0 ≤ (Fintype.card ι : ℝ) :=
            expDistAbortComplexity_le_card hμ hf le_rfl le_rfl
        _ ≤ M := by dsimp only [M]; linarith
    have h00_nonneg : 0 ≤ expDistAbortComplexity f μ 0 0 :=
      expDistAbortComplexity_nonneg hμ hf le_rfl le_rfl
    rw [abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub]
    calc expDistAbortComplexity f μ 0 δ - expDistAbortComplexity f μ ε δ
        ≤ Real.sqrt ε * expDistAbortComplexity f μ 0 0 := by linarith
      _ ≤ Real.sqrt ε * M := mul_le_mul_of_nonneg_left h00_le (Real.sqrt_nonneg _)
      _ < r * M := mul_lt_mul_of_pos_right hsq_lt hM
      _ ≤ (τ / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = τ / 2 := by field_simp [hM.ne']
      _ < τ := by linarith

end Continuity

end Papers.arxiv_2608_04152
