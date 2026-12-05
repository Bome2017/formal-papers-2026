module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Henrique M. Oliveira,
   "Temporal invariance of evolutionary entropy and comparative demographic analysis",
   arXiv:2610.15466 (v1), https://arxiv.org/abs/2610.15466. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_15466.ContinuousScale

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2610_15466.TemporalAggregation

/-!
# The Constant-Hazard Reproductive Model and Exact Geometric Reconstruction

Closed-form demographic analysis of the constant post-maturity mortality and fertility model for
`arXiv:2610.15466v1` under standard Lean axioms: shifted exponential reproductive-age densities and
Euler–Lotka normalization; Lebesgue integral evaluations of continuous generation time, cycle
entropy, and evolutionary entropy with time-unit rescaling; exact geometric aggregation onto
translated age classes; closed-form within-class density, entropy, and displacement with geometric
Shannon entropy and discrete generation time; exact finite-mesh reconstruction of cycle entropy,
generation time, evolutionary entropy, and reproductive potential with mesh-independent scaled
sensitivities; and mesh transport, truncated-geometric splitting, and summary diagram commutativity.

## Main declarations

- `Papers.arxiv_2610_15466.constantHazardNetReproductive`, `Papers.arxiv_2610_15466.geomParam`,
  `Papers.arxiv_2610_15466.shiftedExpDensity`, `Papers.arxiv_2610_15466.expEvolutionaryEntropy`,
  `Papers.arxiv_2610_15466.isEulerLotkaRate_constantHazard_iff`,
  `Papers.arxiv_2610_15466.generationTime_shiftedExpDensity`,
  `Papers.arxiv_2610_15466.cycleEntropy_shiftedExpDensity`,
  `Papers.arxiv_2610_15466.evolutionaryEntropy_shiftedExpDensity`.
- `Papers.arxiv_2610_15466.translatedClassProb_shiftedExpDensity`,
  `Papers.arxiv_2610_15466.expWithinClassDensity`, `Papers.arxiv_2610_15466.geomShannonEntropy`,
  `Papers.arxiv_2610_15466.expWithinClassEntropy`, `Papers.arxiv_2610_15466.expPotential`,
  `Papers.arxiv_2610_15466.discGeomGenerationTime`, `Papers.arxiv_2610_15466.geomParamEquiv`,
  `Papers.arxiv_2610_15466.exactGeomCycleEntropy`, `Papers.arxiv_2610_15466.exactGeomPotential`,
  `Papers.arxiv_2610_15466.exactGeomGenerationTime`,
  `Papers.arxiv_2610_15466.exactGeomEvolutionaryEntropy`,
  `Papers.arxiv_2610_15466.exact_temporal_invariance`,
  `Papers.arxiv_2610_15466.scaled_sensitivity_exactGeomEvolutionaryEntropy`,
  `Papers.arxiv_2610_15466.potential_exponential`,
  `Papers.arxiv_2610_15466.exactGeomEvolutionaryEntropy_mesh_invariance`,
  `Papers.arxiv_2610_15466.exactMeshSummaryMap_comp_geomParam`.

## Source correspondence

In `temporal_invariance_theory_REV_SUBMISSION_CLEAN.tex`
(`arXiv:2610.15466v1`): `\label{sec:constant_hazard}`,
`\label{sec:exact_finite_mesh_entropy_rate}`. -/

public section

namespace Papers.arxiv_2610_15466

open Filter MeasureTheory Set
open scoped Topology

/-! ### Constant-hazard model and shifted exponential density -/

/-- Constant post-maturity fertility schedule equal to `m₀` for `a ≥ A` and `0` for `a < A`. -/
noncomputable def constantHazardFertility (A m₀ a : ℝ) : ℝ := if A ≤ a then m₀ else 0
theorem constantHazardFertility_def (A m₀ : ℝ) :
    constantHazardFertility A m₀ = fun a ↦ if A ≤ a then m₀ else 0 := by rfl
@[simp, grind =] theorem constantHazardFertility_apply (A m₀ a : ℝ) :
    constantHazardFertility A m₀ a = if A ≤ a then m₀ else 0 := by rfl

/-- Net reproductive schedule `lA * m₀ * exp (-μ * (a - A))` on `[A, ∞)` and `0` on `(-∞, A)`. -/
noncomputable def constantHazardNetReproductive (A lA m₀ μ a : ℝ) : ℝ :=
  if A ≤ a then lA * m₀ * Real.exp (-μ * (a - A)) else 0
theorem constantHazardNetReproductive_def (A lA m₀ μ : ℝ) :
    constantHazardNetReproductive A lA m₀ μ =
      fun a ↦ if A ≤ a then lA * m₀ * Real.exp (-μ * (a - A)) else 0 := by rfl
@[simp, grind =] theorem constantHazardNetReproductive_apply (A lA m₀ μ a : ℝ) :
    constantHazardNetReproductive A lA m₀ μ a =
      if A ≤ a then lA * m₀ * Real.exp (-μ * (a - A)) else 0 := by rfl

/-- Identification of `netReproductiveFunction` under post-maturity exponential survivorship. -/
theorem netReproductiveFunction_constantHazard {l : ℝ → ℝ} {A m₀ μ : ℝ}
    (hl : ∀ a ≥ A, l a = l A * Real.exp (-μ * (a - A))) :
    netReproductiveFunction l (constantHazardFertility A m₀) =
      constantHazardNetReproductive A (l A) m₀ μ := by
  ext a; by_cases ha : A ≤ a
  · simp only [netReproductiveFunction_apply, constantHazardFertility_apply,
      constantHazardNetReproductive_apply, ha, ↓reduceIte, hl a ha]; ring
  · simp [ha]

/-- Shifted exponential reproductive-age density `β * exp (-β * (a - A))` supported on `[A, ∞)`. -/
noncomputable def shiftedExpDensity (A β a : ℝ) : ℝ :=
  if A ≤ a then β * Real.exp (-β * (a - A)) else 0
theorem shiftedExpDensity_def (A β : ℝ) :
    shiftedExpDensity A β = fun a ↦ if A ≤ a then β * Real.exp (-β * (a - A)) else 0 := by rfl
@[simp, grind =] theorem shiftedExpDensity_apply (A β a : ℝ) :
    shiftedExpDensity A β a = if A ≤ a then β * Real.exp (-β * (a - A)) else 0 := by rfl

private lemma shiftedExpDensity_nonneg {A β : ℝ} (hβ : 0 ≤ β) (a : ℝ) :
    0 ≤ shiftedExpDensity A β a := by
  rw [shiftedExpDensity_apply]; split_ifs; exacts [mul_nonneg hβ (Real.exp_nonneg _), le_rfl]
private lemma integrableOn_Ici_zero_iff_of_lt_eq_zero {A : ℝ} {f : ℝ → ℝ} (hA : 0 ≤ A)
    (hf : ∀ a < A, f a = 0) : IntegrableOn f (Ici 0) volume ↔ IntegrableOn f (Ici A) volume := by
  have hzero : IntegrableOn f (Ico 0 A) volume :=
    integrableOn_zero.congr_fun (fun a ha ↦ (hf a ha.2).symm) measurableSet_Ico
  rw [← Ico_union_Ici_eq_Ici hA, integrableOn_union]; exact ⟨And.right, fun h ↦ ⟨hzero, h⟩⟩
private lemma setIntegral_Ici_zero_of_lt_eq_zero {A : ℝ} {f : ℝ → ℝ} (hA : 0 ≤ A)
    (hf : ∀ a < A, f a = 0) : ∫ a in Ici (0 : ℝ), f a = ∫ a in Ici A, f a := by
  by_cases hint : IntegrableOn f (Ici A) volume
  · have hdisj : Disjoint (Ico 0 A) (Ici A) :=
      disjoint_left.mpr fun a ha₁ ha₂ ↦ not_lt_of_ge ha₂ ha₁.2
    have hzero_int : IntegrableOn f (Ico 0 A) volume :=
      integrableOn_zero.congr_fun (fun a ha ↦ (hf a ha.2).symm) measurableSet_Ico
    have hzero_val : ∫ a in Ico (0 : ℝ) A, f a = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ hf a ha.2
    rw [← Ico_union_Ici_eq_Ici hA, setIntegral_union hdisj measurableSet_Ici hzero_int hint,
      hzero_val, zero_add]
  · rw [integral_undef (mt (integrableOn_Ici_zero_iff_of_lt_eq_zero hA hf).mp hint),
      integral_undef hint]
private lemma hasDerivAt_neg_exp_sub (A β a : ℝ) :
    HasDerivAt (fun x ↦ -Real.exp (-β * (x - A))) (β * Real.exp (-β * (a - A))) a :=
  ((((hasDerivAt_id' a).sub_const A).const_mul (-β)).exp.neg).congr_deriv (by ring)
private lemma tendsto_neg_exp_sub_atTop {β : ℝ} (hβ : 0 < β) (A : ℝ) :
    Tendsto (fun x ↦ -Real.exp (-β * (x - A))) atTop (𝓝 0) := by
  have hy : Tendsto (fun x ↦ β * (x - A)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-A) tendsto_id).const_mul_atTop hβ
  have hlin : Tendsto (fun x ↦ -β * (x - A)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hy).congr fun x ↦ by simp only [Function.comp_apply]; ring
  simpa using (Real.tendsto_exp_atBot.comp hlin).neg
private lemma integrableOn_exp_neg_sub_Ici {β : ℝ} (hβ : 0 < β) (A : ℝ) :
    IntegrableOn (fun a ↦ β * Real.exp (-β * (a - A))) (Ici A) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_neg_exp_sub A β x)
    (fun _ _ ↦ mul_nonneg hβ.le (Real.exp_nonneg _)) (tendsto_neg_exp_sub_atTop hβ A)
private lemma integral_exp_neg_sub_Ici {β : ℝ} (hβ : 0 < β) (A : ℝ) :
    ∫ a in Ici A, β * Real.exp (-β * (a - A)) = 1 := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ ↦ hasDerivAt_neg_exp_sub A β x) (fun _ _ ↦ mul_nonneg hβ.le (Real.exp_nonneg _))
    (tendsto_neg_exp_sub_atTop hβ A)]; simp
private lemma integrableOn_shiftedExpDensity {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) :
    IntegrableOn (shiftedExpDensity A β) (Ici 0) volume := by
  rw [integrableOn_Ici_zero_iff_of_lt_eq_zero hA
    (fun a ha ↦ by simp [shiftedExpDensity_apply, not_le.mpr ha])]
  exact IntegrableOn.congr_fun (integrableOn_exp_neg_sub_Ici hβ A)
    (fun a ha ↦ by simp only [shiftedExpDensity_apply, mem_Ici.mp ha, ↓reduceIte]) measurableSet_Ici

/-- For `0 ≤ A` and `0 < β`, `shiftedExpDensity A β` integrates to `1` over `[0, ∞)`. -/
theorem integral_shiftedExpDensity {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) :
    ∫ a in Ici (0 : ℝ), shiftedExpDensity A β a = 1 := by
  rw [setIntegral_Ici_zero_of_lt_eq_zero hA
      (fun a ha ↦ by simp [shiftedExpDensity_apply, not_le.mpr ha]),
    setIntegral_congr_fun measurableSet_Ici (g := fun a ↦ β * Real.exp (-β * (a - A)))
      (fun a ha ↦ by simp only [shiftedExpDensity_apply, mem_Ici.mp ha, ↓reduceIte]),
    integral_exp_neg_sub_Ici hβ A]

/-- Closed-form Euler–Lotka integral of `constantHazardNetReproductive` (`0 ≤ A`, `0 < μ + r`). -/
theorem eulerLotkaIntegral_constantHazard {A lA m₀ μ r : ℝ} (hA : 0 ≤ A) (hμr : 0 < μ + r) :
    eulerLotkaIntegral (constantHazardNetReproductive A lA m₀ μ) r =
      lA * m₀ * Real.exp (-r * A) / (μ + r) := by
  rw [eulerLotkaIntegral_def, setIntegral_Ici_zero_of_lt_eq_zero hA
    (fun a ha ↦ by simp [constantHazardNetReproductive_apply, not_le.mpr ha])]
  have hcongr : ∀ a ∈ Ici A, Real.exp (-r * a) * constantHazardNetReproductive A lA m₀ μ a =
      (lA * m₀ * Real.exp (-r * A) / (μ + r)) * ((μ + r) * Real.exp (-(μ + r) * (a - A))) := by
    intro a ha; simp only [constantHazardNetReproductive_apply, mem_Ici.mp ha, ↓reduceIte]
    have hne : μ + r ≠ 0 := hμr.ne'; rw [show Real.exp (-r * a) * (lA * m₀ *
      Real.exp (-μ * (a - A))) = lA * m₀ * (Real.exp (-r * a) * Real.exp (-μ * (a - A))) by ring,
      ← Real.exp_add, show -r * a + (-μ * (a - A)) = -r * A + (-(μ + r) * (a - A)) by ring,
      Real.exp_add]; field_simp [hne]
  rw [setIntegral_congr_fun measurableSet_Ici hcongr, integral_const_mul,
    integral_exp_neg_sub_Ici hμr A, mul_one]

/-- Euler–Lotka criterion `lA * m₀ * exp (-r * A) = μ + r` for `0 ≤ A` and `0 < μ + r`. -/
theorem isEulerLotkaRate_constantHazard_iff {A lA m₀ μ r : ℝ} (hA : 0 ≤ A) (hμr : 0 < μ + r) :
    IsEulerLotkaRate (constantHazardNetReproductive A lA m₀ μ) r ↔
      lA * m₀ * Real.exp (-r * A) = μ + r := by
  rw [isEulerLotkaRate_iff_eulerLotkaIntegral, eulerLotkaIntegral_constantHazard hA hμr,
    div_eq_one_iff_eq hμr.ne']

/-- When `lA * m₀ * exp (-r * A) = μ + r`, `reproductiveDensity` equals `shiftedExpDensity`. -/
theorem reproductiveDensity_constantHazard_eq {A lA m₀ μ r : ℝ}
    (h : lA * m₀ * Real.exp (-r * A) = μ + r) :
    reproductiveDensity (constantHazardNetReproductive A lA m₀ μ) r =
      shiftedExpDensity A (μ + r) := by
  ext a; by_cases ha : A ≤ a
  · simp only [reproductiveDensity_apply, constantHazardNetReproductive_apply,
      shiftedExpDensity_apply, ha, ↓reduceIte]
    rw [show Real.exp (-r * a) * (lA * m₀ * Real.exp (-μ * (a - A))) =
      lA * m₀ * (Real.exp (-r * a) * Real.exp (-μ * (a - A))) by ring, ← Real.exp_add,
      show -r * a + (-μ * (a - A)) = -r * A + (-(μ + r) * (a - A)) by ring, Real.exp_add,
      ← mul_assoc, h]
  · simp [ha]

/-! ### Continuous quantities and change of temporal unit -/

/-- Closed-form continuous cycle entropy `1 - log β` of `shiftedExpDensity A β` at `τ = 1`. -/
noncomputable def expCycleEntropy (β : ℝ) : ℝ := 1 - Real.log β
theorem expCycleEntropy_def : expCycleEntropy = fun β ↦ 1 - Real.log β := by rfl
@[simp, grind =] theorem expCycleEntropy_apply (β : ℝ) :
    expCycleEntropy β = 1 - Real.log β := by rfl

/-- Closed-form continuous generation time `A + 1 / β` of `shiftedExpDensity A β`. -/
noncomputable def expGenerationTime (A β : ℝ) : ℝ := A + 1 / β
theorem expGenerationTime_def (A : ℝ) : expGenerationTime A = fun β ↦ A + 1 / β := by rfl
@[simp, grind =] theorem expGenerationTime_apply (A β : ℝ) :
    expGenerationTime A β = A + 1 / β := by rfl

/-- Closed-form continuous evolutionary entropy `β * (1 - log β) / (1 + A * β)` at `τ = 1`. -/
noncomputable def expEvolutionaryEntropy (A β : ℝ) : ℝ := β * (1 - Real.log β) / (1 + A * β)
theorem expEvolutionaryEntropy_def (A : ℝ) :
    expEvolutionaryEntropy A = fun β ↦ β * (1 - Real.log β) / (1 + A * β) := by rfl
@[simp, grind =] theorem expEvolutionaryEntropy_apply (A β : ℝ) :
    expEvolutionaryEntropy A β = β * (1 - Real.log β) / (1 + A * β) := by rfl

private lemma hasDerivAt_firstMoment_antideriv {β : ℝ} (hβ : β ≠ 0) (A a : ℝ) :
    HasDerivAt (fun x ↦ -(x - A + 1 / β) * Real.exp (-β * (x - A)))
      ((a - A) * (β * Real.exp (-β * (a - A)))) a := by
  have h₁ : HasDerivAt (fun x ↦ -(x - A + 1 / β)) (-1) a :=
    (((hasDerivAt_id' a).sub_const A).add_const (1 / β)).neg
  have h₂ : HasDerivAt (fun x ↦ Real.exp (-β * (x - A))) (-β * Real.exp (-β * (a - A))) a :=
    ((((hasDerivAt_id' a).sub_const A).const_mul (-β)).exp).congr_deriv (by ring)
  exact (h₁.mul h₂).congr_deriv (by field_simp [hβ]; ring)
private lemma tendsto_firstMoment_antideriv_atTop {β : ℝ} (hβ : 0 < β) (A : ℝ) :
    Tendsto (fun x ↦ -(x - A + 1 / β) * Real.exp (-β * (x - A))) atTop (𝓝 0) := by
  have hy : Tendsto (fun x ↦ β * (x - A)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-A) tendsto_id).const_mul_atTop hβ
  have hbase : Tendsto (fun y : ℝ ↦ -(1 / β) * (y ^ 1 * Real.exp (-y)) -
      (1 / β) * Real.exp (-y)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (-(1 / β))).sub
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (1 / β))
  refine (hbase.comp hy).congr fun x ↦ ?_; simp only [Function.comp_apply, pow_one]
  have hne := hβ.ne'; rw [show -(β * (x - A)) = -β * (x - A) by ring]; field_simp [hne]; ring
private lemma integrableOn_sub_mul_exp_Ici {β : ℝ} (hβ : 0 < β) (A : ℝ) :
    IntegrableOn (fun a ↦ (a - A) * (β * Real.exp (-β * (a - A)))) (Ici A) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_firstMoment_antideriv hβ.ne' A x)
    (fun _ hx ↦ mul_nonneg (sub_nonneg.mpr (le_of_lt hx)) (mul_nonneg hβ.le (Real.exp_nonneg _)))
    (tendsto_firstMoment_antideriv_atTop hβ A)
private lemma integral_sub_mul_exp_Ici {β : ℝ} (hβ : 0 < β) (A : ℝ) :
    ∫ a in Ici A, (a - A) * (β * Real.exp (-β * (a - A))) = 1 / β := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ ↦ hasDerivAt_firstMoment_antideriv hβ.ne' A x)
    (fun _ hx ↦ mul_nonneg (sub_nonneg.mpr (le_of_lt hx)) (mul_nonneg hβ.le (Real.exp_nonneg _)))
    (tendsto_firstMoment_antideriv_atTop hβ A)]; simp
private lemma integrableOn_mul_log_shiftedExpDensity {A β τ : ℝ} (hA : 0 ≤ A) (hβ : 0 < β)
    (hτ : 0 < τ) : IntegrableOn
      (fun a ↦ shiftedExpDensity A β a * Real.log (τ * shiftedExpDensity A β a))
      (Ici 0) volume := by
  rw [integrableOn_Ici_zero_iff_of_lt_eq_zero hA
    (fun a ha ↦ by simp [shiftedExpDensity_apply, not_le.mpr ha])]
  refine IntegrableOn.congr_fun
    (((integrableOn_exp_neg_sub_Ici hβ A).const_mul (Real.log (τ * β))).sub
      ((integrableOn_sub_mul_exp_Ici hβ A).const_mul β)) (fun a ha ↦ ?_) measurableSet_Ici
  simp only [Pi.sub_apply, shiftedExpDensity_apply, mem_Ici.mp ha, ↓reduceIte, ← mul_assoc,
    Real.log_mul (mul_pos hτ hβ).ne' (Real.exp_ne_zero _), Real.log_exp]; ring

/-- For `0 ≤ A` and `0 < β`, `generationTime (shiftedExpDensity A β) = expGenerationTime A β`. -/
theorem generationTime_shiftedExpDensity {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) :
    generationTime (shiftedExpDensity A β) = expGenerationTime A β := by
  rw [generationTime_def, expGenerationTime_apply, setIntegral_Ici_zero_of_lt_eq_zero hA
    (fun a ha ↦ by simp [shiftedExpDensity_apply, not_le.mpr ha])]
  have hcongr : ∀ a ∈ Ici A, a * shiftedExpDensity A β a =
      A * (β * Real.exp (-β * (a - A))) + (a - A) * (β * Real.exp (-β * (a - A))) := fun a ha ↦ by
    simp only [shiftedExpDensity_apply, mem_Ici.mp ha, ↓reduceIte]; ring
  rw [setIntegral_congr_fun measurableSet_Ici hcongr,
    integral_add ((integrableOn_exp_neg_sub_Ici hβ A).const_mul A)
      (integrableOn_sub_mul_exp_Ici hβ A),
    integral_const_mul A, integral_exp_neg_sub_Ici hβ A, integral_sub_mul_exp_Ici hβ A, mul_one]

/-- Closed-form `cycleEntropy τ (shiftedExpDensity A β) = 1 - log (τ * β)` (`0 ≤ A`, `0 < β, τ`). -/
theorem cycleEntropy_shiftedExpDensity {A β τ : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hτ : 0 < τ) :
    cycleEntropy τ (shiftedExpDensity A β) = 1 - Real.log (τ * β) := by
  rw [cycleEntropy_def, setIntegral_Ici_zero_of_lt_eq_zero hA
    (fun a ha ↦ by simp [shiftedExpDensity_apply, not_le.mpr ha])]
  have hcongr : ∀ a ∈ Ici A, shiftedExpDensity A β a * Real.log (τ * shiftedExpDensity A β a) =
      Real.log (τ * β) * (β * Real.exp (-β * (a - A))) -
        β * ((a - A) * (β * Real.exp (-β * (a - A)))) := fun a ha ↦ by
    simp only [shiftedExpDensity_apply, mem_Ici.mp ha, ↓reduceIte, ← mul_assoc,
      Real.log_mul (mul_pos hτ hβ).ne' (Real.exp_ne_zero _), Real.log_exp]; ring
  rw [setIntegral_congr_fun measurableSet_Ici hcongr,
    integral_sub ((integrableOn_exp_neg_sub_Ici hβ A).const_mul _)
      ((integrableOn_sub_mul_exp_Ici hβ A).const_mul _),
    integral_const_mul (Real.log (τ * β)), integral_exp_neg_sub_Ici hβ A, integral_const_mul β,
    integral_sub_mul_exp_Ici hβ A, mul_one, mul_one_div_cancel hβ.ne']; ring

/-- At `τ = 1`, `cycleEntropy 1 (shiftedExpDensity A β) = expCycleEntropy β` (`0 ≤ A`, `0 < β`). -/
theorem cycleEntropy_one_shiftedExpDensity {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) :
    cycleEntropy 1 (shiftedExpDensity A β) = expCycleEntropy β := by
  rw [cycleEntropy_shiftedExpDensity hA hβ zero_lt_one, one_mul, expCycleEntropy_apply]
private lemma expCycleEntropy_div_expGenerationTime {β : ℝ} (A : ℝ) (hβ : β ≠ 0) :
    expCycleEntropy β / expGenerationTime A β = expEvolutionaryEntropy A β := by
  rw [expCycleEntropy_apply, expGenerationTime_apply, expEvolutionaryEntropy_apply,
    show A + 1 / β = (1 + A * β) / β by field_simp [hβ]; ring, div_div_eq_mul_div, mul_comm]

/-- Ratio form `(1 - log β) / (A + 1 / β)` of `evolutionaryEntropy 1 (shiftedExpDensity A β)`. -/
theorem evolutionaryEntropy_shiftedExpDensity_eq_div {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) :
    evolutionaryEntropy 1 (shiftedExpDensity A β) = (1 - Real.log β) / (A + 1 / β) := by
  rw [evolutionaryEntropy_def, cycleEntropy_one_shiftedExpDensity hA hβ,
    generationTime_shiftedExpDensity hA hβ, expCycleEntropy_apply, expGenerationTime_apply]

/-- Closed-form `evolutionaryEntropy 1 (shiftedExpDensity A β) = expEvolutionaryEntropy A β`. -/
theorem evolutionaryEntropy_shiftedExpDensity {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) :
    evolutionaryEntropy 1 (shiftedExpDensity A β) = expEvolutionaryEntropy A β := by
  rw [evolutionaryEntropy_def, cycleEntropy_one_shiftedExpDensity hA hβ,
    generationTime_shiftedExpDensity hA hβ, expCycleEntropy_div_expGenerationTime A hβ.ne']

/-- Closed-form `evolutionaryEntropy τ (shiftedExpDensity A β)` for `0 ≤ A`, `0 < β`, `0 < τ`. -/
theorem evolutionaryEntropy_shiftedExpDensity_ref {A β τ : ℝ} (hA : 0 ≤ A) (hβ : 0 < β)
    (hτ : 0 < τ) : evolutionaryEntropy τ (shiftedExpDensity A β) =
      β * (1 - Real.log (τ * β)) / (1 + A * β) := by
  have hne : β ≠ 0 := hβ.ne'; rw [evolutionaryEntropy_def, cycleEntropy_shiftedExpDensity hA hβ hτ,
    generationTime_shiftedExpDensity hA hβ, expGenerationTime_apply,
    show A + 1 / β = (1 + A * β) / β by field_simp [hne]; ring, div_div_eq_mul_div, mul_comm]

/-- Rescaling `scaleDensity c` (`0 < c`) maps `shiftedExpDensity A β` to `(c * A, β / c)`. -/
theorem scaleDensity_shiftedExpDensity {c : ℝ} (hc : 0 < c) (A β : ℝ) :
    scaleDensity c (shiftedExpDensity A β) = shiftedExpDensity (c * A) (β / c) := by
  ext a; simp only [scaleDensity_apply, shiftedExpDensity_apply, le_div_iff₀' hc]; split_ifs
  · have hne : c ≠ 0 := hc.ne'
    rw [show -β * (a / c - A) = -(β / c) * (a - c * A) by field_simp [hne]]; field_simp [hne]
  · simp

/-- Time-unit scaling laws for `shiftedExpDensity (c * A) (β / c)` at `scaleReference c τ`. -/
theorem reference_scale_change_shiftedExpDensity {c : ℝ} (hc : 0 < c) (τ A β : ℝ) :
    cycleEntropy (scaleReference c τ) (shiftedExpDensity (c * A) (β / c)) =
      cycleEntropy τ (shiftedExpDensity A β) ∧
    generationTime (shiftedExpDensity (c * A) (β / c)) =
      c * generationTime (shiftedExpDensity A β) ∧
    evolutionaryEntropy (scaleReference c τ) (shiftedExpDensity (c * A) (β / c)) =
      evolutionaryEntropy τ (shiftedExpDensity A β) / c := by
  rw [← scaleDensity_shiftedExpDensity hc A β]; exact reference_scale_change hc τ _

/-! ### Exact geometric aggregation and within-class structure -/

/-- Geometric decay parameter `q_h = exp (-β * h)` at decay rate `β` and mesh width `h`. -/
noncomputable def geomParam (β h : ℝ) : ℝ := Real.exp (-β * h)
theorem geomParam_def : geomParam = fun β h ↦ Real.exp (-β * h) := by rfl
@[simp, grind =] theorem geomParam_apply (β h : ℝ) : geomParam β h = Real.exp (-β * h) := by rfl

/-- Factorization `geomParam (μ + r) h = exp (-μ * h) / exp (r * h)` into survival over growth. -/
theorem geomParam_add_eq_div (μ r h : ℝ) :
    geomParam (μ + r) h = Real.exp (-μ * h) / Real.exp (r * h) := by
  rw [geomParam_apply, ← Real.exp_sub]; congr 1; ring

/-- For `0 < β` and `0 < h`, `geomParam β h ∈ Ioo 0 1`. -/
theorem geomParam_mem_Ioo {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) : geomParam β h ∈ Ioo 0 1 :=
  ⟨Real.exp_pos _, by rw [geomParam_apply, Real.exp_lt_one_iff]; nlinarith⟩

/-- Exact recovery `-log (geomParam β h) / h = β` of the continuous decay rate for `h ≠ 0`. -/
theorem neg_log_geomParam_div {h : ℝ} (β : ℝ) (hh : h ≠ 0) :
    -Real.log (geomParam β h) / h = β := by rw [geomParam_apply, Real.log_exp]; field_simp [hh]
private lemma neg_log_div_pos {q h : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) :
    0 < -Real.log q / h := div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) hh

/-- Right-inverse identity `geomParam (-log q / h) h = q` for `0 < q` and `h ≠ 0`. -/
theorem geomParam_neg_log_div {q h : ℝ} (hq : 0 < q) (hh : h ≠ 0) :
    geomParam (-Real.log q / h) h = q := by
  rw [geomParam_apply, show -(-Real.log q / h) * h = Real.log q by field_simp [hh], Real.exp_log hq]

private lemma setIntegral_translatedAgeClass_eq_Ico (A h : ℝ) (k : ℕ) (g : ℝ → ℝ) :
    ∫ a in translatedAgeClass A h k, g a = ∫ u in Ico (0 : ℝ) h, g (A + (k : ℝ) * h + u) := by
  have hpre : (A + (k : ℝ) * h + ·) ⁻¹' translatedAgeClass A h k = Ico 0 h := by
    ext u; simp only [mem_preimage, mem_translatedAgeClass_iff, mem_Ico]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre]; exact ((measurePreserving_add_left volume
    (A + (k : ℝ) * h)).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft (A + (k : ℝ) * h)).measurableEmbedding g
    (translatedAgeClass A h k)).symm
private lemma integral_exp_Ico {β h : ℝ} (hh : 0 ≤ h) :
    ∫ u in Ico (0 : ℝ) h, β * Real.exp (-β * u) = 1 - Real.exp (-β * h) := by
  have hderiv : ∀ u ∈ uIcc 0 h, HasDerivAt (fun x ↦ -Real.exp (-β * x))
      (β * Real.exp (-β * u)) u := fun u _ ↦ by simpa using hasDerivAt_neg_exp_sub 0 β u
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u ↦ β * Real.exp (-β * u)).intervalIntegrable 0 h)]
  simp only [mul_zero, Real.exp_zero, sub_neg_eq_add]; ring
private lemma integral_mul_exp_Ico {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) :
    ∫ u in Ico (0 : ℝ) h, u * (β * Real.exp (-β * u)) =
      (1 / β) * (1 - Real.exp (-β * h)) - h * Real.exp (-β * h) := by
  have hderiv : ∀ u ∈ uIcc 0 h, HasDerivAt (fun x ↦ -(x + 1 / β) * Real.exp (-β * x))
      (u * (β * Real.exp (-β * u))) u :=
    fun u _ ↦ by simpa using hasDerivAt_firstMoment_antideriv hβ.ne' 0 u
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u ↦ u * (β * Real.exp (-β * u))).intervalIntegrable 0 h)]
  simp only [zero_add, mul_zero, Real.exp_zero, mul_one]; ring

/-- Exact geometric class probabilities of `shiftedExpDensity A β` for `0 < h`. -/
theorem translatedClassProb_shiftedExpDensity (A β : ℝ) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    translatedClassProb A (shiftedExpDensity A β) h k =
      (1 - geomParam β h) * (geomParam β h) ^ k := by
  rw [translatedClassProb_def, setIntegral_translatedAgeClass_eq_Ico]
  have hcongr : ∀ u ∈ Ico 0 h, shiftedExpDensity A β (A + (k : ℝ) * h + u) =
      (geomParam β h) ^ k * (β * Real.exp (-β * u)) := fun u hu ↦ by
    have ha : A ≤ A + (k : ℝ) * h + u := by linarith [hu.1, mul_nonneg (Nat.cast_nonneg k) hh.le]
    simp only [shiftedExpDensity_apply, ha, ↓reduceIte, geomParam_apply, ← Real.exp_nat_mul]
    rw [show -β * (A + (k : ℝ) * h + u - A) = (k : ℝ) * (-β * h) + (-β * u) by ring,
      Real.exp_add]; ring
  rw [setIntegral_congr_fun measurableSet_Ico hcongr, integral_const_mul,
    integral_exp_Ico hh.le, geomParam_apply]; ring

/-- Truncated exponential within-class density `β * exp (-β * u) / (1 - exp (-β * h))`. -/
noncomputable def expWithinClassDensity (β h u : ℝ) : ℝ :=
  β * Real.exp (-β * u) / (1 - Real.exp (-β * h))
theorem expWithinClassDensity_def (β h : ℝ) :
    expWithinClassDensity β h = fun u ↦ β * Real.exp (-β * u) / (1 - Real.exp (-β * h)) := by rfl
@[simp, grind =] theorem expWithinClassDensity_apply (β h u : ℝ) :
    expWithinClassDensity β h u = β * Real.exp (-β * u) / (1 - Real.exp (-β * h)) := by rfl

/-- Class-index independence of `translatedCondClassDensity` for `shiftedExpDensity A β`. -/
theorem translatedCondClassDensity_shiftedExpDensity (A β : ℝ) {h u : ℝ} (hh : 0 < h)
    (hu : 0 ≤ u) (k : ℕ) :
    translatedCondClassDensity A (shiftedExpDensity A β) h k (A + (k : ℝ) * h + u) =
      expWithinClassDensity β h u := by
  have ha : A ≤ A + (k : ℝ) * h + u := by linarith [mul_nonneg (Nat.cast_nonneg k) hh.le]
  rw [translatedCondClassDensity_apply, translatedClassProb_shiftedExpDensity A β hh k]
  simp only [shiftedExpDensity_apply, ha, ↓reduceIte, expWithinClassDensity_apply, geomParam_apply]
  rw [show Real.exp (-β * (A + (k : ℝ) * h + u - A)) =
      Real.exp (-β * u) * (Real.exp (-β * h)) ^ k by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring,
    ← mul_assoc, mul_div_mul_right _ _ (pow_ne_zero k (Real.exp_pos _).ne')]

/-- Closed-form within-class cycle entropy of `expWithinClassDensity β h` at `τ = 1`. -/
noncomputable def expWithinClassEntropy (β h : ℝ) : ℝ :=
  1 - Real.log (β / (1 - Real.exp (-β * h))) - β * h * Real.exp (-β * h) / (1 - Real.exp (-β * h))
theorem expWithinClassEntropy_def : expWithinClassEntropy = fun β h ↦
    1 - Real.log (β / (1 - Real.exp (-β * h))) -
      β * h * Real.exp (-β * h) / (1 - Real.exp (-β * h)) := by rfl
@[simp, grind =] theorem expWithinClassEntropy_apply (β h : ℝ) :
    expWithinClassEntropy β h = 1 - Real.log (β / (1 - Real.exp (-β * h))) -
      β * h * Real.exp (-β * h) / (1 - Real.exp (-β * h)) := by rfl

/-- Closed-form `translatedWithinClassEntropy` of `shiftedExpDensity A β` (`0 < β`, `0 < h`). -/
theorem translatedWithinClassEntropy_shiftedExpDensity (A : ℝ) {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (k : ℕ) :
    translatedWithinClassEntropy A 1 (shiftedExpDensity A β) h k = expWithinClassEntropy β h := by
  set q := Real.exp (-β * h) with hq_def
  have h1q : 0 < 1 - q := sub_pos.mpr (geomParam_mem_Ioo hβ hh).2
  set c := β / (1 - q) with hc_def; have hc_pos : 0 < c := div_pos hβ h1q
  rw [translatedWithinClassEntropy_def, setIntegral_translatedAgeClass_eq_Ico]
  have hcongr : ∀ u ∈ Ico 0 h,
      translatedCondClassDensity A (shiftedExpDensity A β) h k (A + (k : ℝ) * h + u) * Real.log
        (1 * translatedCondClassDensity A (shiftedExpDensity A β) h k (A + (k : ℝ) * h + u)) =
      (Real.log c / (1 - q)) * (β * Real.exp (-β * u)) -
        (β / (1 - q)) * (u * (β * Real.exp (-β * u))) := fun u hu ↦ by
    rw [one_mul, translatedCondClassDensity_shiftedExpDensity A β hh hu.1 k,
      show expWithinClassDensity β h u = c * Real.exp (-β * u) by
        rw [expWithinClassDensity_apply, ← hq_def, hc_def, div_mul_eq_mul_div],
      Real.log_mul hc_pos.ne' (Real.exp_ne_zero _), Real.log_exp, hc_def]; ring
  have hint₁ : IntegrableOn (fun u ↦ β * Real.exp (-β * u)) (Ico 0 h) volume :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le hh.le).mp
      ((by fun_prop : Continuous fun u ↦ β * Real.exp (-β * u)).intervalIntegrable 0 h)
  have hint₂ : IntegrableOn (fun u ↦ u * (β * Real.exp (-β * u))) (Ico 0 h) volume :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le hh.le).mp
      ((by fun_prop : Continuous fun u ↦ u * (β * Real.exp (-β * u))).intervalIntegrable 0 h)
  rw [setIntegral_congr_fun measurableSet_Ico hcongr,
    integral_sub (hint₁.const_mul _) (hint₂.const_mul _),
    integral_const_mul (Real.log c / (1 - q)), integral_exp_Ico hh.le,
    integral_const_mul (β / (1 - q)), integral_mul_exp_Ico hβ hh.le,
    expWithinClassEntropy_apply, ← hq_def, hc_def]
  have hne₁ : 1 - q ≠ 0 := h1q.ne'; have hne₂ : β ≠ 0 := hβ.ne'; field_simp [hne₁, hne₂]; ring

/-- Closed-form Shannon entropy `-log (1 - q) - (q / (1 - q)) * log q` of `k ↦ (1 - q) * q ^ k`. -/
noncomputable def geomShannonEntropy (q : ℝ) : ℝ := -Real.log (1 - q) - (q / (1 - q)) * Real.log q
theorem geomShannonEntropy_def :
    geomShannonEntropy = fun q ↦ -Real.log (1 - q) - (q / (1 - q)) * Real.log q := by rfl
@[simp, grind =] theorem geomShannonEntropy_apply (q : ℝ) :
    geomShannonEntropy q = -Real.log (1 - q) - (q / (1 - q)) * Real.log q := by rfl
private lemma hasSum_negMulLog_geom {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ Real.negMulLog ((1 - q) * q ^ k)) (geomShannonEntropy q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2; have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq.1.le]; exact hq.2
  have hs₁ := (hasSum_geometric_of_lt_one hq.1.le hq.2).mul_left (-Real.log (1 - q) * (1 - q))
  have hs₂ := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (-(1 - q) * Real.log q)
  have hne : 1 - q ≠ 0 := h1q.ne'
  rw [show geomShannonEntropy q = (-Real.log (1 - q) * (1 - q)) * (1 - q)⁻¹ +
    (-(1 - q) * Real.log q) * (q / (1 - q) ^ 2) by rw [geomShannonEntropy_apply]; field_simp; ring]
  refine (hs₁.add hs₂).congr_fun fun k ↦ ?_
  simp only [Real.negMulLog, Real.log_mul hne (pow_ne_zero k hq.1.ne'), Real.log_pow]; ring

/-- Closed-form `discreteShannonEntropy` of the geometric law `(1 - q) * q ^ k` (`q ∈ Ioo 0 1`). -/
theorem discreteShannonEntropy_geom {q : ℝ} (hq : q ∈ Ioo 0 1) :
    discreteShannonEntropy (fun k ↦ (1 - q) * q ^ k) = geomShannonEntropy q := by
  rw [discreteShannonEntropy_def]; exact (hasSum_negMulLog_geom hq).tsum_eq

/-- Sum `geomShannonEntropy (geomParam β h) + expWithinClassEntropy β h = expCycleEntropy β`. -/
theorem geomShannonEntropy_add_expWithinClassEntropy {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    geomShannonEntropy (geomParam β h) + expWithinClassEntropy β h = expCycleEntropy β := by
  set q := Real.exp (-β * h) with hq_def
  have h1q : 0 < 1 - q := sub_pos.mpr (geomParam_mem_Ioo hβ hh).2
  rw [geomShannonEntropy_apply, expWithinClassEntropy_apply, expCycleEntropy_apply,
    geomParam_apply, ← hq_def, Real.log_div hβ.ne' h1q.ne', hq_def, Real.log_exp, ← hq_def]
  have hne : 1 - q ≠ 0 := h1q.ne'; field_simp [hne]; ring

/-- Realization of `translated_exact_entropy_reconstruction` on `shiftedExpDensity A β`. -/
theorem cycleEntropy_shiftedExpDensity_eq_geom_add_within {A β h : ℝ} (hA : 0 ≤ A) (hβ : 0 < β)
    (hh : 0 < h) : cycleEntropy 1 (shiftedExpDensity A β) =
      geomShannonEntropy (geomParam β h) + expWithinClassEntropy β h := by
  have hq := geomParam_mem_Ioo hβ hh
  have hprob := funext (translatedClassProb_shiftedExpDensity A β hh)
  have hp_zero : ∀ᵐ a ∂volume.restrict (Ico 0 A), shiftedExpDensity A β a = 0 :=
    (ae_restrict_iff' measurableSet_Ico).mpr <|
      Eventually.of_forall fun a ha ↦ by simp [shiftedExpDensity_apply, not_le.mpr ha.2]
  rw [translated_exact_entropy_reconstruction hh zero_lt_one hA
    (fun a _ ↦ shiftedExpDensity_nonneg hβ.le a) (integrableOn_shiftedExpDensity hA hβ)
    (integrableOn_mul_log_shiftedExpDensity hA hβ zero_lt_one) hp_zero
    (hprob ▸ (hasSum_negMulLog_geom hq).summable)]
  simp_rw [translatedWithinClassEntropy_shiftedExpDensity A hβ hh]
  rw [tsum_mul_right, tsum_translatedClassProb_eq_one hh hA (integral_shiftedExpDensity hA hβ)
    hp_zero, one_mul, hprob, discreteShannonEntropy_geom hq]

/-! ### Exact finite-mesh reconstruction -/

/-- Exact finite-mesh cycle entropy `1 - log (-log q / h)` reconstructed from tail parameter `q`. -/
noncomputable def exactGeomCycleEntropy (h q : ℝ) : ℝ := 1 - Real.log (-Real.log q / h)
theorem exactGeomCycleEntropy_def :
    exactGeomCycleEntropy = fun h q ↦ 1 - Real.log (-Real.log q / h) := by rfl
@[simp, grind =] theorem exactGeomCycleEntropy_apply (h q : ℝ) :
    exactGeomCycleEntropy h q = 1 - Real.log (-Real.log q / h) := by rfl

/-- Left-endpoint discrete generation time `A + h * (q / (1 - q))` of the geometric classes. -/
noncomputable def discGeomGenerationTime (A h q : ℝ) : ℝ := A + h * (q / (1 - q))
theorem discGeomGenerationTime_def (A h : ℝ) :
    discGeomGenerationTime A h = fun q ↦ A + h * (q / (1 - q)) := by rfl
@[simp, grind =] theorem discGeomGenerationTime_apply (A h q : ℝ) :
    discGeomGenerationTime A h q = A + h * (q / (1 - q)) := by rfl

/-- Series `∑' k, (A + k * h) * ((1 - q) * q ^ k) = discGeomGenerationTime A h q` on `Ioo 0 1`. -/
theorem tsum_leftEndpoint_mul_geom (A h : ℝ) {q : ℝ} (hq : q ∈ Ioo 0 1) :
    (∑' k : ℕ, (A + (k : ℝ) * h) * ((1 - q) * q ^ k)) = discGeomGenerationTime A h q := by
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq.1.le]; exact hq.2
  have hs₁ := (hasSum_geometric_of_lt_one hq.1.le hq.2).mul_left (A * (1 - q))
  have hs₂ := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (h * (1 - q))
  exact ((hs₁.add hs₂).congr_fun fun k ↦ by ring).tsum_eq.trans
    (by rw [discGeomGenerationTime_apply]; field_simp [h1q])

/-- Closed-form mean within-class displacement `1 / β - h * exp (-β * h) / (1 - exp (-β * h))`. -/
noncomputable def expWithinClassDisplacement (β h : ℝ) : ℝ :=
  1 / β - h * Real.exp (-β * h) / (1 - Real.exp (-β * h))
theorem expWithinClassDisplacement_def : expWithinClassDisplacement =
    fun β h ↦ 1 / β - h * Real.exp (-β * h) / (1 - Real.exp (-β * h)) := by rfl
@[simp, grind =] theorem expWithinClassDisplacement_apply (β h : ℝ) :
    expWithinClassDisplacement β h =
      1 / β - h * Real.exp (-β * h) / (1 - Real.exp (-β * h)) := by rfl

/-- Closed-form `translatedWithinClassDisplacement` relative to `A + k * h` (`0 < β`, `0 < h`). -/
theorem translatedWithinClassDisplacement_shiftedExpDensity (A : ℝ) {β h : ℝ} (hβ : 0 < β)
    (hh : 0 < h) (k : ℕ) :
    translatedWithinClassDisplacement A (shiftedExpDensity A β) h (fun j ↦ A + (j : ℝ) * h) k =
      expWithinClassDisplacement β h := by
  set q := Real.exp (-β * h) with hq_def
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr (geomParam_mem_Ioo hβ hh).2).ne'
  rw [translatedWithinClassDisplacement_def, setIntegral_translatedAgeClass_eq_Ico]
  have hcongr : ∀ u ∈ Ico 0 h, (A + (k : ℝ) * h + u - (A + (k : ℝ) * h)) *
      translatedCondClassDensity A (shiftedExpDensity A β) h k (A + (k : ℝ) * h + u) =
      (u * (β * Real.exp (-β * u))) / (1 - q) := fun u hu ↦ by
    rw [translatedCondClassDensity_shiftedExpDensity A β hh hu.1 k, expWithinClassDensity_apply,
      ← hq_def]; ring
  rw [setIntegral_congr_fun measurableSet_Ico hcongr, integral_div, integral_mul_exp_Ico hβ hh.le,
    expWithinClassDisplacement_apply, ← hq_def]
  have hne : β ≠ 0 := hβ.ne'; field_simp [h1q, hne]

/-- Mean within-class displacement `h / (-log q) - h * (q / (1 - q))` in terms of `q`. -/
noncomputable def geomWithinClassDisplacement (h q : ℝ) : ℝ := h / (-Real.log q) - h * (q / (1 - q))
theorem geomWithinClassDisplacement_def :
    geomWithinClassDisplacement = fun h q ↦ h / (-Real.log q) - h * (q / (1 - q)) := by rfl
@[simp, grind =] theorem geomWithinClassDisplacement_apply (h q : ℝ) :
    geomWithinClassDisplacement h q = h / (-Real.log q) - h * (q / (1 - q)) := by rfl

/-- Exact finite-mesh generation time `A + h / (-log q)` reconstructed from `q`. -/
noncomputable def exactGeomGenerationTime (A h q : ℝ) : ℝ := A + h / (-Real.log q)
theorem exactGeomGenerationTime_def (A h : ℝ) :
    exactGeomGenerationTime A h = fun q ↦ A + h / (-Real.log q) := by rfl
@[simp, grind =] theorem exactGeomGenerationTime_apply (A h q : ℝ) :
    exactGeomGenerationTime A h q = A + h / (-Real.log q) := by rfl

/-- Additive split of `exactGeomGenerationTime` into discrete plus displacement terms. -/
theorem discGeomGenerationTime_add_geomWithinClassDisplacement (A h q : ℝ) :
    discGeomGenerationTime A h q + geomWithinClassDisplacement h q =
      exactGeomGenerationTime A h q := by
  rw [discGeomGenerationTime_apply, geomWithinClassDisplacement_apply,
    exactGeomGenerationTime_apply]; ring

/-- Decomposition of `generationTime (shiftedExpDensity A β)` into discrete plus displacement. -/
theorem generationTime_shiftedExpDensity_eq_disc_add_displacement {A β : ℝ} (hA : 0 ≤ A)
    (hβ : 0 < β) (h : ℝ) : generationTime (shiftedExpDensity A β) =
      discGeomGenerationTime A h (geomParam β h) + expWithinClassDisplacement β h := by
  rw [generationTime_shiftedExpDensity hA hβ, expGenerationTime_apply,
    discGeomGenerationTime_apply, expWithinClassDisplacement_apply, geomParam_apply]
  set q := Real.exp (-β * h); ring

/-- Exact finite-mesh evolutionary entropy `exactGeomCycleEntropy h q / exactGeomGenerationTime`. -/
noncomputable def exactGeomEvolutionaryEntropy (A h q : ℝ) : ℝ :=
  exactGeomCycleEntropy h q / exactGeomGenerationTime A h q
theorem exactGeomEvolutionaryEntropy_def (A h : ℝ) : exactGeomEvolutionaryEntropy A h =
    fun q ↦ exactGeomCycleEntropy h q / exactGeomGenerationTime A h q := by rfl
@[simp, grind =] theorem exactGeomEvolutionaryEntropy_apply (A h q : ℝ) :
    exactGeomEvolutionaryEntropy A h q =
      exactGeomCycleEntropy h q / exactGeomGenerationTime A h q := by rfl

/-- Composition `exactGeomEvolutionaryEntropy A h q = expEvolutionaryEntropy A (-log q / h)`. -/
theorem exactGeomEvolutionaryEntropy_eq_comp (A : ℝ) {h q : ℝ} (hh : 0 < h) (hq : q ∈ Ioo 0 1) :
    exactGeomEvolutionaryEntropy A h q = expEvolutionaryEntropy A (-Real.log q / h) := by
  have hh_ne : h ≠ 0 := hh.ne'
  have hlog_ne : -Real.log q ≠ 0 := (neg_pos.mpr (Real.log_neg hq.1 hq.2)).ne'
  rw [exactGeomEvolutionaryEntropy_apply, exactGeomCycleEntropy_apply, ← expCycleEntropy_apply,
    show exactGeomGenerationTime A h q = expGenerationTime A (-Real.log q / h) by
      rw [exactGeomGenerationTime_apply, expGenerationTime_apply]; field_simp [hh_ne, hlog_ne],
    expCycleEntropy_div_expGenerationTime A (neg_log_div_pos hq hh).ne']

/-- Exact reconstruction of cycle entropy from `geomParam β h` (`0 ≤ A`, `0 < β`, `0 < h`). -/
theorem exactGeomCycleEntropy_geomParam {A β h : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hh : 0 < h) :
    exactGeomCycleEntropy h (geomParam β h) = cycleEntropy 1 (shiftedExpDensity A β) := by
  rw [exactGeomCycleEntropy_apply, neg_log_geomParam_div β hh.ne',
    cycleEntropy_one_shiftedExpDensity hA hβ, expCycleEntropy_apply]

/-- Exact reconstruction of generation time from `geomParam β h` (`0 ≤ A`, `0 < β`, `0 < h`). -/
theorem exactGeomGenerationTime_geomParam {A β h : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hh : 0 < h) :
    exactGeomGenerationTime A h (geomParam β h) = generationTime (shiftedExpDensity A β) := by
  rw [exactGeomGenerationTime_apply, geomParam_apply, Real.log_exp,
    generationTime_shiftedExpDensity hA hβ, expGenerationTime_apply]
  have hne₁ : h ≠ 0 := hh.ne'; have hne₂ : β ≠ 0 := hβ.ne'; field_simp [hne₁, hne₂]

/-- Exact reconstruction of evolutionary entropy from `geomParam β h` (`0 ≤ A`, `0 < β, h`). -/
theorem exactGeomEvolutionaryEntropy_geomParam {A β h : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hh : 0 < h) :
    exactGeomEvolutionaryEntropy A h (geomParam β h) =
      evolutionaryEntropy 1 (shiftedExpDensity A β) := by
  rw [exactGeomEvolutionaryEntropy_apply, exactGeomCycleEntropy_geomParam hA hβ hh,
    exactGeomGenerationTime_geomParam hA hβ hh, evolutionaryEntropy_def]

/-- Exact finite-mesh reconstruction of `S`, `T`, and `H` from `geomParam β h` (`0 < A, β, h`). -/
theorem exact_temporal_invariance {A β h : ℝ} (hA : 0 < A) (hβ : 0 < β) (hh : 0 < h) :
    exactGeomCycleEntropy h (geomParam β h) = cycleEntropy 1 (shiftedExpDensity A β) ∧
      exactGeomGenerationTime A h (geomParam β h) = generationTime (shiftedExpDensity A β) ∧
      exactGeomEvolutionaryEntropy A h (geomParam β h) =
        evolutionaryEntropy 1 (shiftedExpDensity A β) :=
  ⟨exactGeomCycleEntropy_geomParam hA.le hβ hh, exactGeomGenerationTime_geomParam hA.le hβ hh,
    exactGeomEvolutionaryEntropy_geomParam hA.le hβ hh⟩

/-! ### Scaled parameter sensitivity and reproductive potential -/

/-- Derivative `∂H/∂β = -(log β + A * β) / (1 + A * β) ^ 2` of `expEvolutionaryEntropy A`. -/
theorem hasDerivAt_expEvolutionaryEntropy {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) :
    HasDerivAt (expEvolutionaryEntropy A) (-(Real.log β + A * β) / (1 + A * β) ^ 2) β := by
  rw [expEvolutionaryEntropy_def]
  have hnum : HasDerivAt (fun x ↦ x * (1 - Real.log x)) (-Real.log β) β :=
    ((hasDerivAt_id' β).mul ((hasDerivAt_const β (1 : ℝ)).sub
      (Real.hasDerivAt_log hβ.ne'))).congr_deriv
      (by simp only [Pi.sub_apply]; have := hβ.ne'; field_simp; ring)
  have hden : HasDerivAt (fun x ↦ 1 + A * x) A β :=
    ((hasDerivAt_const β (1 : ℝ)).add ((hasDerivAt_id' β).const_mul A)).congr_deriv (by ring)
  exact (hnum.div hden (by positivity : 0 < 1 + A * β).ne').congr_deriv (by ring)

/-- `deriv (expEvolutionaryEntropy A) β = -(log β + A * β) / (1 + A * β) ^ 2` (`0 < A, β`). -/
theorem deriv_expEvolutionaryEntropy {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) :
    deriv (expEvolutionaryEntropy A) β = -(Real.log β + A * β) / (1 + A * β) ^ 2 :=
  (hasDerivAt_expEvolutionaryEntropy hA hβ).deriv

/-- Derivative of `exactGeomEvolutionaryEntropy A h` on `Ioo 0 1` (`0 < A`, `0 < h`). -/
theorem hasDerivAt_exactGeomEvolutionaryEntropy {A h q : ℝ} (hA : 0 < A) (hh : 0 < h)
    (hq : q ∈ Ioo 0 1) : HasDerivAt (exactGeomEvolutionaryEntropy A h)
      ((Real.log (-Real.log q / h) + A * (-Real.log q / h)) /
        (h * q * (1 + A * (-Real.log q / h)) ^ 2)) q := by
  set φ : ℝ → ℝ := fun x ↦ -Real.log x / h
  have hφ : HasDerivAt φ (-1 / (h * q)) q :=
    (((Real.hasDerivAt_log hq.1.ne').neg).div_const h).congr_deriv
      (by have := hq.1.ne'; have := hh.ne'; field_simp)
  have hβ_pos : 0 < φ q := neg_log_div_pos hq hh
  have hp0 : 1 + A * φ q ≠ 0 := (by positivity : 0 < 1 + A * φ q).ne'
  have hcomp : HasDerivAt (expEvolutionaryEntropy A ∘ φ)
      ((Real.log (φ q) + A * φ q) / (h * q * (1 + A * φ q) ^ 2)) q := by
    refine ((hasDerivAt_expEvolutionaryEntropy hA hβ_pos).comp q hφ).congr_deriv ?_
    have hq0 := hq.1.ne'; have hh0 := hh.ne'; field_simp [hq0, hh0, hp0]
  exact hcomp.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds hq.1 hq.2) fun x hx ↦
    exactGeomEvolutionaryEntropy_eq_comp A hh hx)

/-- Mesh-independent scaled sensitivity `h * q_h * ∂H_h^exact/∂q = -∂H/∂β` (`0 < A, β, h`). -/
theorem scaled_sensitivity_exactGeomEvolutionaryEntropy {A β h : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hh : 0 < h) : h * geomParam β h * deriv (exactGeomEvolutionaryEntropy A h) (geomParam β h) =
        -deriv (expEvolutionaryEntropy A) β ∧
      h * geomParam β h * deriv (exactGeomEvolutionaryEntropy A h) (geomParam β h) =
        (Real.log β + A * β) / (1 + A * β) ^ 2 := by
  have hq := geomParam_mem_Ioo hβ hh
  have hval : h * geomParam β h * deriv (exactGeomEvolutionaryEntropy A h) (geomParam β h) =
      (Real.log β + A * β) / (1 + A * β) ^ 2 := by
    rw [(hasDerivAt_exactGeomEvolutionaryEntropy hA hh hq).deriv, neg_log_geomParam_div β hh.ne']
    have hh0 := hh.ne'; have hq0 := hq.1.ne'; have hp0 : 1 + A * β ≠ 0 := by positivity
    field_simp [hh0, hq0, hp0]
  refine ⟨?_, hval⟩; rw [hval, deriv_expEvolutionaryEntropy hA hβ, neg_div, neg_neg]

/-- Invariance of scaled entropy sensitivity across any two meshes `h_c > 0` and `h_f > 0`. -/
theorem scaled_sensitivity_mesh_invariance {A β h_c h_f : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hh_c : 0 < h_c) (hh_f : 0 < h_f) :
    h_c * geomParam β h_c * deriv (exactGeomEvolutionaryEntropy A h_c) (geomParam β h_c) =
      h_f * geomParam β h_f * deriv (exactGeomEvolutionaryEntropy A h_f) (geomParam β h_f) := by
  rw [(scaled_sensitivity_exactGeomEvolutionaryEntropy hA hβ hh_c).2,
    (scaled_sensitivity_exactGeomEvolutionaryEntropy hA hβ hh_f).2]

/-- Closed-form continuous reproductive potential `r - expEvolutionaryEntropy A β` at `τ = 1`. -/
noncomputable def expPotential (A r β : ℝ) : ℝ := r - expEvolutionaryEntropy A β
theorem expPotential_def (A r : ℝ) :
    expPotential A r = fun β ↦ r - expEvolutionaryEntropy A β := by rfl
@[simp, grind =] theorem expPotential_apply (A r β : ℝ) :
    expPotential A r β = r - expEvolutionaryEntropy A β := by rfl

/-- Exact finite-mesh reproductive potential `r - exactGeomEvolutionaryEntropy A h q` at `τ = 1`. -/
noncomputable def exactGeomPotential (A r h q : ℝ) : ℝ := r - exactGeomEvolutionaryEntropy A h q
theorem exactGeomPotential_def (A r h : ℝ) :
    exactGeomPotential A r h = fun q ↦ r - exactGeomEvolutionaryEntropy A h q := by rfl
@[simp, grind =] theorem exactGeomPotential_apply (A r h q : ℝ) :
    exactGeomPotential A r h q = r - exactGeomEvolutionaryEntropy A h q := by rfl

/-- Composition `exactGeomPotential A r h q = expPotential A r (-log q / h)` on `Ioo 0 1`. -/
theorem exactGeomPotential_eq_comp (A r : ℝ) {h q : ℝ} (hh : 0 < h) (hq : q ∈ Ioo 0 1) :
    exactGeomPotential A r h q = expPotential A r (-Real.log q / h) := by
  rw [exactGeomPotential_apply, expPotential_apply, exactGeomEvolutionaryEntropy_eq_comp A hh hq]

/-- Under `lA * m₀ * exp (-r * A) = β`, `reproductivePotential 1` equals `expPotential A r β`. -/
theorem reproductivePotential_constantHazard {A lA m₀ r β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β)
    (hlm : lA * m₀ * Real.exp (-r * A) = β) :
    reproductivePotential 1 (constantHazardNetReproductive A lA m₀ (β - r))
        (shiftedExpDensity A β) = expPotential A r β := by
  set V := constantHazardNetReproductive A lA m₀ (β - r)
  have hp_eq : reproductiveDensity V r = shiftedExpDensity A β := by
    simpa [V] using reproductiveDensity_constantHazard_eq (μ := β - r) (hlm.trans (by ring))
  have hlm_pos : 0 < lA * m₀ := pos_of_mul_pos_left (hlm.symm ▸ hβ) (Real.exp_nonneg _)
  have hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a := fun a _ ↦ by
    simp only [V, constantHazardNetReproductive_apply]
    split_ifs; exacts [mul_nonneg hlm_pos.le (Real.exp_nonneg _), le_rfl]
  have hT_pos : 0 < generationTime (reproductiveDensity V r) := by
    rw [hp_eq, generationTime_shiftedExpDensity hA hβ, expGenerationTime_apply]; positivity
  rw [← hp_eq, reproductivePotential_eq_sub zero_lt_one hV_nonneg hT_pos
    (hp_eq ▸ integrableOn_mul_log_shiftedExpDensity hA hβ zero_lt_one), hp_eq,
    evolutionaryEntropy_shiftedExpDensity hA hβ, expPotential_apply]

/-- Exact reconstruction `exactGeomPotential A r h (geomParam β h) = expPotential A r β`. -/
theorem exactGeomPotential_geomParam {A β h : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hh : 0 < h) (r : ℝ) :
    exactGeomPotential A r h (geomParam β h) = expPotential A r β := by
  rw [exactGeomPotential_apply, expPotential_apply,
    exactGeomEvolutionaryEntropy_geomParam hA hβ hh, evolutionaryEntropy_shiftedExpDensity hA hβ]

/-- `deriv (expPotential A r) β = (log β + A * β) / (1 + A * β) ^ 2` (`0 < A`, `0 < β`). -/
theorem deriv_expPotential {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) (r : ℝ) :
    deriv (expPotential A r) β = (Real.log β + A * β) / (1 + A * β) ^ 2 := by
  rw [expPotential_def]; exact (((hasDerivAt_const β r).sub
    (hasDerivAt_expEvolutionaryEntropy hA hβ)).congr_deriv (by ring)).deriv

/-- Scaled sensitivity of `exactGeomPotential` at `geomParam β h` (`0 < A`, `0 < β`, `0 < h`). -/
theorem scaled_sensitivity_exactGeomPotential {A β h : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hh : 0 < h) (r : ℝ) : h * geomParam β h * deriv (exactGeomPotential A r h) (geomParam β h) =
        -deriv (expPotential A r) β ∧
      h * geomParam β h * deriv (exactGeomPotential A r h) (geomParam β h) =
        -(Real.log β + A * β) / (1 + A * β) ^ 2 := by
  have hq := geomParam_mem_Ioo hβ hh
  have hd : deriv (exactGeomPotential A r h) (geomParam β h) =
      -deriv (exactGeomEvolutionaryEntropy A h) (geomParam β h) := by
    rw [exactGeomPotential_def]; exact (((hasDerivAt_const _ r).sub
      (hasDerivAt_exactGeomEvolutionaryEntropy hA hh hq)).deriv).trans
      (by rw [(hasDerivAt_exactGeomEvolutionaryEntropy hA hh hq).deriv]; ring)
  have hval : h * geomParam β h * deriv (exactGeomPotential A r h) (geomParam β h) =
      -(Real.log β + A * β) / (1 + A * β) ^ 2 := by
    rw [hd, mul_neg, (scaled_sensitivity_exactGeomEvolutionaryEntropy hA hβ hh).2, neg_div]
  refine ⟨?_, hval⟩; rw [hval, deriv_expPotential hA hβ r, neg_div]

/-- Reproductive potential and its scaled sensitivity in the exponential–geometric family. -/
theorem potential_exponential {A r β h : ℝ} (hA : 0 < A) (hβ : 0 < β) (hrβ : r < β) (hh : 0 < h) :
    (geomParam β h ∈ Ioo 0 1 ∧ r < -Real.log (geomParam β h) / h) ∧
      exactGeomPotential A r h (geomParam β h) = expPotential A r β ∧
      expPotential A r β = r - β * (1 - Real.log β) / (1 + A * β) ∧
      h * geomParam β h * deriv (exactGeomPotential A r h) (geomParam β h) =
        -deriv (expPotential A r) β ∧
      h * geomParam β h * deriv (exactGeomPotential A r h) (geomParam β h) =
        -(Real.log β + A * β) / (1 + A * β) ^ 2 :=
  ⟨⟨geomParam_mem_Ioo hβ hh, by rwa [neg_log_geomParam_div β hh.ne']⟩,
    exactGeomPotential_geomParam hA.le hβ hh r,
    by rw [expPotential_apply, expEvolutionaryEntropy_apply],
    scaled_sensitivity_exactGeomPotential hA hβ hh r⟩

/-! ### Discrete-to-discrete mesh transport and commutative summary diagram -/

/-- Parameter transport `geomParam β h_f = (geomParam β h_c) ^ (h_f / h_c)` for `h_c ≠ 0`. -/
theorem geomParam_fine_eq_rpow_coarse {h_c : ℝ} (hh_c : h_c ≠ 0) (β h_f : ℝ) :
    geomParam β h_f = (geomParam β h_c) ^ (h_f / h_c) := by
  rw [geomParam_apply, geomParam_apply, ← Real.exp_mul]; congr 1; field_simp [hh_c]

/-- Mesh-invariance of `-log (geomParam β h) / h` across nonzero mesh widths `h_c` and `h_f`. -/
theorem neg_log_geomParam_div_eq {h_c h_f : ℝ} (hh_c : h_c ≠ 0) (hh_f : h_f ≠ 0) (β : ℝ) :
    -Real.log (geomParam β h_c) / h_c = -Real.log (geomParam β h_f) / h_f := by
  rw [neg_log_geomParam_div β hh_c, neg_log_geomParam_div β hh_f]

private lemma neg_log_rpow_div {h_c h_f q_c : ℝ} (hh_c : 0 < h_c) (hh_f : 0 < h_f)
    (hq_c : q_c ∈ Ioo 0 1) :
    q_c ^ (h_f / h_c) ∈ Ioo 0 1 ∧ -Real.log (q_c ^ (h_f / h_c)) / h_f = -Real.log q_c / h_c := by
  refine ⟨⟨Real.rpow_pos_of_pos hq_c.1 _,
    Real.rpow_lt_one hq_c.1.le hq_c.2 (div_pos hh_f hh_c)⟩, ?_⟩
  rw [Real.log_rpow hq_c.1]; have hc0 := hh_c.ne'; have hf0 := hh_f.ne'; field_simp [hc0, hf0]

/-- Truncated-geometric splitting coefficients across nested meshes `h_c = m * h_f`. -/
theorem translatedClassProb_splitting_shiftedExpDensity (A β : ℝ) {h_f : ℝ} {m : ℕ}
    (hh_f : 0 < h_f) (hm : 0 < m) (k s : ℕ) :
    translatedClassProb A (shiftedExpDensity A β) h_f (k * m + s) /
        translatedClassProb A (shiftedExpDensity A β) ((m : ℝ) * h_f) k =
      (1 - geomParam β h_f) * (geomParam β h_f) ^ s / (1 - (geomParam β h_f) ^ m) := by
  rw [translatedClassProb_shiftedExpDensity A β hh_f (k * m + s),
    translatedClassProb_shiftedExpDensity A β (mul_pos (Nat.cast_pos.mpr hm) hh_f) k,
    show geomParam β ((m : ℝ) * h_f) = (geomParam β h_f) ^ m by
      rw [geomParam_apply, geomParam_apply, ← Real.exp_nat_mul]; congr 1; ring,
    pow_add, ← pow_mul, mul_comm m k,
    show (1 - geomParam β h_f) * ((geomParam β h_f) ^ (k * m) * (geomParam β h_f) ^ s) =
      ((1 - geomParam β h_f) * (geomParam β h_f) ^ s) * (geomParam β h_f) ^ (k * m) by ring,
    mul_div_mul_right _ _ (pow_ne_zero _ (by rw [geomParam_apply]; positivity))]

/-- Splitting coefficient profile for the origin-shifted exponential density (`0 < h_f, m`). -/
theorem splittingCoeff_shiftedExpDensity_shift (A β : ℝ) {h_f : ℝ} {m : ℕ}
    (hh_f : 0 < h_f) (hm : 0 < m) (k s : ℕ) :
    splittingCoeff (fun u ↦ shiftedExpDensity A β (A + u)) h_f m k s =
      (1 - geomParam β h_f) * (geomParam β h_f) ^ s / (1 - (geomParam β h_f) ^ m) := by
  rw [splittingCoeff_def, ← translatedClassProb_eq_classProb_shift,
    ← translatedClassProb_eq_classProb_shift,
    translatedClassProb_splitting_shiftedExpDensity A β hh_f hm k s]

/-- Normalization `∑ s < m, splittingCoeff ... = 1` of the exponential splitting profile. -/
theorem sum_splittingCoeff_shiftedExpDensity_shift (A : ℝ) {β h_f : ℝ} {m : ℕ} (hβ : 0 < β)
    (hh_f : 0 < h_f) (hm : 0 < m) (k : ℕ) : ∑ s ∈ Finset.range m,
      splittingCoeff (fun u ↦ shiftedExpDensity A β (A + u)) h_f m k s = 1 := by
  have hq := geomParam_mem_Ioo hβ hh_f
  have h1qm : 1 - (geomParam β h_f) ^ m ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq.1.le hq.2 hm.ne')).ne'
  have hq1 : geomParam β h_f - 1 ≠ 0 := sub_ne_zero.mpr hq.2.ne
  simp_rw [splittingCoeff_shiftedExpDensity_shift A β hh_f hm k]
  rw [← Finset.sum_div, ← Finset.mul_sum, geom_sum_eq hq.2.ne m]; field_simp [h1qm, hq1]; ring

/-- Mesh-invariance of `exactGeomCycleEntropy` under `q_f = q_c ^ (h_f / h_c)` on `Ioo 0 1`. -/
theorem exactGeomCycleEntropy_mesh_invariance {h_c h_f q_c : ℝ} (hh_c : 0 < h_c) (hh_f : 0 < h_f)
    (hq_c : q_c ∈ Ioo 0 1) :
    exactGeomCycleEntropy h_c q_c = exactGeomCycleEntropy h_f (q_c ^ (h_f / h_c)) := by
  rw [exactGeomCycleEntropy_apply, exactGeomCycleEntropy_apply,
    (neg_log_rpow_div hh_c hh_f hq_c).2]

/-- Mesh-invariance of `exactGeomGenerationTime` under `q_f = q_c ^ (h_f / h_c)` on `Ioo 0 1`. -/
theorem exactGeomGenerationTime_mesh_invariance (A : ℝ) {h_c h_f q_c : ℝ} (hh_c : 0 < h_c)
    (hh_f : 0 < h_f) (hq_c : q_c ∈ Ioo 0 1) :
    exactGeomGenerationTime A h_c q_c = exactGeomGenerationTime A h_f (q_c ^ (h_f / h_c)) := by
  rw [exactGeomGenerationTime_apply, exactGeomGenerationTime_apply,
    ← inv_div (-Real.log q_c) h_c, ← inv_div (-Real.log (q_c ^ (h_f / h_c))) h_f,
    (neg_log_rpow_div hh_c hh_f hq_c).2]

/-- Mesh-invariance of `exactGeomEvolutionaryEntropy` under `q_f = q_c ^ (h_f / h_c)`. -/
theorem exactGeomEvolutionaryEntropy_mesh_invariance (A : ℝ) {h_c h_f q_c : ℝ} (hh_c : 0 < h_c)
    (hh_f : 0 < h_f) (hq_c : q_c ∈ Ioo 0 1) : exactGeomEvolutionaryEntropy A h_c q_c =
      exactGeomEvolutionaryEntropy A h_f (q_c ^ (h_f / h_c)) := by
  rw [exactGeomEvolutionaryEntropy_apply, exactGeomEvolutionaryEntropy_apply,
    exactGeomCycleEntropy_mesh_invariance hh_c hh_f hq_c,
    exactGeomGenerationTime_mesh_invariance A hh_c hh_f hq_c]

/-- Coarse and fine `exactGeomEvolutionaryEntropy` equal continuous `evolutionaryEntropy`. -/
theorem exactGeomEvolutionaryEntropy_mesh_eq_cont {A h_c h_f q_c : ℝ} (hA : 0 ≤ A)
    (hh_c : 0 < h_c) (hh_f : 0 < h_f) (hq_c : q_c ∈ Ioo 0 1) :
    exactGeomEvolutionaryEntropy A h_c q_c =
        evolutionaryEntropy 1 (shiftedExpDensity A (-Real.log q_c / h_c)) ∧
      exactGeomEvolutionaryEntropy A h_f (q_c ^ (h_f / h_c)) =
        evolutionaryEntropy 1 (shiftedExpDensity A (-Real.log q_c / h_c)) := by
  have hc : exactGeomEvolutionaryEntropy A h_c q_c =
      evolutionaryEntropy 1 (shiftedExpDensity A (-Real.log q_c / h_c)) := by
    have h := exactGeomEvolutionaryEntropy_geomParam hA (neg_log_div_pos hq_c hh_c) hh_c
    rwa [geomParam_neg_log_div hq_c.1 hh_c.ne'] at h
  exact ⟨hc, (exactGeomEvolutionaryEntropy_mesh_invariance A hh_c hh_f hq_c).symm.trans hc⟩

/-- Continuous summary map `β ↦ (S(A, β), T(A, β), H(A, β))` at `τ = 1`. -/
noncomputable def contSummaryMap (A β : ℝ) : ℝ × ℝ × ℝ :=
  (cycleEntropy 1 (shiftedExpDensity A β), generationTime (shiftedExpDensity A β),
    evolutionaryEntropy 1 (shiftedExpDensity A β))
theorem contSummaryMap_def (A : ℝ) : contSummaryMap A = fun β ↦
    (cycleEntropy 1 (shiftedExpDensity A β), generationTime (shiftedExpDensity A β),
      evolutionaryEntropy 1 (shiftedExpDensity A β)) := by rfl
@[simp, grind =] theorem contSummaryMap_apply (A β : ℝ) : contSummaryMap A β =
    (cycleEntropy 1 (shiftedExpDensity A β), generationTime (shiftedExpDensity A β),
      evolutionaryEntropy 1 (shiftedExpDensity A β)) := by rfl

/-- Exact finite-mesh summary map `q ↦ (S_h^exact(q), T_h^exact(A, q), H_h^exact(A, q))`. -/
noncomputable def exactMeshSummaryMap (A h q : ℝ) : ℝ × ℝ × ℝ :=
  (exactGeomCycleEntropy h q, exactGeomGenerationTime A h q, exactGeomEvolutionaryEntropy A h q)
theorem exactMeshSummaryMap_def (A h : ℝ) : exactMeshSummaryMap A h = fun q ↦
    (exactGeomCycleEntropy h q, exactGeomGenerationTime A h q,
      exactGeomEvolutionaryEntropy A h q) := by rfl
@[simp, grind =] theorem exactMeshSummaryMap_apply (A h q : ℝ) : exactMeshSummaryMap A h q =
    (exactGeomCycleEntropy h q, exactGeomGenerationTime A h q,
      exactGeomEvolutionaryEntropy A h q) := by rfl

/-- Bijection `Q_h : (0, ∞) ≃ (0, 1)` sending `β` to `geomParam β h` with inverse `-log q / h`. -/
noncomputable def geomParamEquiv (h : ℝ) (hh : 0 < h) : Ioi (0 : ℝ) ≃ Ioo (0 : ℝ) 1 where
  toFun β := ⟨geomParam β.1 h, geomParam_mem_Ioo β.2 hh⟩
  invFun q := ⟨-Real.log q.1 / h, neg_log_div_pos q.2 hh⟩
  left_inv β := Subtype.ext (neg_log_geomParam_div β.1 hh.ne')
  right_inv q := Subtype.ext (geomParam_neg_log_div q.2.1 hh.ne')
@[simp] theorem coe_geomParamEquiv_apply (h : ℝ) (hh : 0 < h) (β : Ioi (0 : ℝ)) :
    (geomParamEquiv h hh β : ℝ) = geomParam (β : ℝ) h := by rfl
@[simp] theorem coe_geomParamEquiv_symm_apply (h : ℝ) (hh : 0 < h) (q : Ioo (0 : ℝ) 1) :
    ((geomParamEquiv h hh).symm q : ℝ) = -Real.log (q : ℝ) / h := by rfl

/-- Commutativity `exactMeshSummaryMap A h (geomParam β h) = contSummaryMap A β` (`0 < A, h, β`). -/
theorem exactMeshSummaryMap_comp_geomParam {A h β : ℝ} (hA : 0 < A) (hh : 0 < h) (hβ : 0 < β) :
    exactMeshSummaryMap A h (geomParam β h) = contSummaryMap A β := by
  obtain ⟨hS, hT, hH⟩ := exact_temporal_invariance hA hβ hh
  rw [exactMeshSummaryMap_apply, contSummaryMap_apply, hS, hT, hH]

/-- Bundled diagram commutativity along `geomParamEquiv h hh` (`0 < A`, `0 < h`). -/
theorem exactMeshSummaryMap_geomParamEquiv {A h : ℝ} (hA : 0 < A) (hh : 0 < h) (β : Ioi (0 : ℝ)) :
    exactMeshSummaryMap A h (geomParamEquiv h hh β) = contSummaryMap A β :=
  exactMeshSummaryMap_comp_geomParam hA hh β.2

/-- Inverse diagram commutativity along `(geomParamEquiv h hh).symm` (`0 < A`, `0 < h`). -/
theorem contSummaryMap_geomParamEquiv_symm {A h : ℝ} (hA : 0 < A) (hh : 0 < h)
    (q : Ioo (0 : ℝ) 1) : contSummaryMap A ((geomParamEquiv h hh).symm q) =
      exactMeshSummaryMap A h q := by
  have hcomm := (exactMeshSummaryMap_geomParamEquiv hA hh ((geomParamEquiv h hh).symm q)).symm
  rwa [Equiv.apply_symm_apply] at hcomm

end Papers.arxiv_2610_15466
