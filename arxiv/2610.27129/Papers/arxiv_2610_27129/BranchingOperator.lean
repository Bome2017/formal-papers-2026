module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Yarovaya, "Supercritical Branching
   Random Walks on Nested Lattices", arXiv:2610.27129, https://arxiv.org/abs/2610.27129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2610_27129.GreenFunction

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue

/-!
# Branching Mechanism, Evolution Operator, and Spectral Equivalence

Formalization of the single-source supercritical branching random walk framework on `ℤ ^ d`:
the infinitesimal branching generating function and source intensity `β = f'(1)`, the bounded
lattice walk generator `𝒜_d` and single-source evolution operator `ℋ_β = 𝒜_d + β 𝒱_0` on
`ℓ^p(ℤ^d)` (`1 ≤ p ≤ ∞`), the linear moment evolution semigroup `e^{t ℋ_β}`, self-adjointness and
negative semidefiniteness of `𝒜_d` on `ℓ²(ℤ^d)`, the critical source intensity `β_c`, and the
exact spectral equivalence between positive eigenvalues `λ > 0` of `ℋ_β` in `ℓ²(ℤ^d)` and
solutions of the Green's function equation `G_λ(d, 0) = β⁻¹`.

## Main declarations

- `Papers.arxiv_2610_27129.IsBranchingRates`, `Papers.arxiv_2610_27129.branchingGenFun`,
  `Papers.arxiv_2610_27129.sourceIntensity`,
  `Papers.arxiv_2610_27129.sourceIntensity_eq_div_neg_b1`,
  `Papers.arxiv_2610_27129.hasDerivWithinAt_branchingGenFun_one`: infinitesimal branching
  generating function `f(u) = ∑ b_n u^n` and source intensity `β = f'(1)`.
- `Papers.arxiv_2610_27129.walkOp`, `Papers.arxiv_2610_27129.sourceOp`,
  `Papers.arxiv_2610_27129.evolutionOp`, `Papers.arxiv_2610_27129.hasDerivAt_exp_evolutionOp`:
  bounded operators `𝒜_d`, `𝒱_0`, and `ℋ_β = 𝒜_d + β 𝒱_0` on `lp (fun _ : Fin d → ℤ ↦ ℝ) p`
  and the linear moment ODE solution `t ↦ exp (t • ℋ_β) u₀`.
- `Papers.arxiv_2610_27129.isSelfAdjoint_walkOp`,
  `Papers.arxiv_2610_27129.isSelfAdjoint_evolutionOp`,
  `Papers.arxiv_2610_27129.inner_walkOp_nonpos`: self-adjointness and dissipativity on `ℓ²(ℤ^d)`.
- `Papers.arxiv_2610_27129.greenFunctionVec`,
  `Papers.arxiv_2610_27129.walkOp_greenFunctionVec`,
  `Papers.arxiv_2610_27129.isEigenvalue_evolutionOp_iff_greenFunctionZero_eq`: resolvent
  identity `(λ I - 𝒜_d) G_λ = δ_0` and equivalence of positive eigenvalues of `ℋ_β` with
  `G_λ(d, 0) = β⁻¹`.
- `Papers.arxiv_2610_27129.criticalIntensity`,
  `Papers.arxiv_2610_27129.existsUnique_greenFunctionZero_eq_inv_iff`,
  `Papers.arxiv_2610_27129.existsUnique_pos_eigenvalue_evolutionOp_iff`,
  `Papers.arxiv_2610_27129.principalEigenvalue`: critical intensity `β_c` and unique positive
  principal eigenvalue `λ_0(d, β) ∈ (0, β)` in the supercritical regime `β > β_c`.

## Source correspondence

- `Nestedlattices.tex`
  (`arXiv:2610.27129`, Section 4 `\label{S:5}`):
  - Infinitesimal generating function `f(u)` and source intensity `β = f'(1)`:
    `IsBranchingRates`, `branchingGenFun`, `sourceIntensity`, `sourceIntensity_eq_div_neg_b1`,
    `hasDerivWithinAt_branchingGenFun_one`.
  - Evolution operator `ℋ_β = 𝒜_d + β 𝒱_0` on `ℓ^p(ℤ^d)` (`1 ≤ p ≤ ∞`) and moment equations:
    `walkOp`, `sourceOp`, `evolutionOp`, `hasDerivAt_exp_evolutionOp`,
    `isSelfAdjoint_walkOp`, `isSelfAdjoint_evolutionOp`.
  - Critical intensity `β_c`, supercriticality, and eigenvalue equation `\eqref{E:Gd}`:
    `criticalIntensity`, `isEigenvalue_evolutionOp_iff_greenFunctionZero_eq`,
    `existsUnique_greenFunctionZero_eq_inv_iff`, `principalEigenvalue`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_27129

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Real InnerProductSpace

/-! ### Branching Mechanism and Source Intensity -/

section BranchingMechanism

/-- Infinitesimal branching rate axioms for a single-source continuous-time Markov branching
mechanism: `b_n ≥ 0` for `n ≠ 1`, `b_1 < 0`, and `∑_{n=0}^∞ b_n = 0`. -/
structure IsBranchingRates (b : ℕ → ℝ) : Prop where
  /-- Nonnegativity of branching rates into `n ≠ 1` offspring. -/
  offOne_nonneg : ∀ n : ℕ, n ≠ 1 → 0 ≤ b n
  /-- Strict negativity of the holding rate `b_1`. -/
  one_neg : b 1 < 0
  /-- Summability of the branching rates `b_n`. -/
  summable : Summable b
  /-- Conservation `∑_{n=0}^∞ b_n = 0`. -/
  tsum_eq_zero : ∑' n : ℕ, b n = 0

/-- Infinitesimal generating function `f(u) = ∑_{n=0}^∞ b_n u^n` of the branching mechanism. -/
def branchingGenFun (b : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' n : ℕ, b n * u ^ n

/-- Definitional unfolding of `branchingGenFun`. -/
theorem branchingGenFun_def (b : ℕ → ℝ) (u : ℝ) :
    branchingGenFun b u = ∑' n : ℕ, b n * u ^ n := by
  rfl

/-- Branching source intensity `β = ∑_{n=0}^∞ n b_n`. -/
def sourceIntensity (b : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * b n

/-- Definitional unfolding of `sourceIntensity`. -/
theorem sourceIntensity_def (b : ℕ → ℝ) :
    sourceIntensity b = ∑' n : ℕ, (n : ℝ) * b n := by
  rfl

/-- Conservation yields `f(1) = 0`. -/
theorem branchingGenFun_one {b : ℕ → ℝ} (hb : IsBranchingRates b) :
    branchingGenFun b 1 = 0 := by
  simp [branchingGenFun_def, hb.tsum_eq_zero]

private lemma summable_mul_abs_of_branchingRates {b : ℕ → ℝ} (hb : IsBranchingRates b)
    (hsum : Summable (fun n : ℕ ↦ (n : ℝ) * b n)) :
    Summable (fun n : ℕ ↦ (n : ℝ) * |b n|) := by
  classical
  have h1 : Summable (fun n : ℕ ↦ if n = 1 then 2 * |b 1| else (0 : ℝ)) :=
    (hasSum_ite_eq 1 (2 * |b 1|)).summable
  have heq : (fun n : ℕ ↦ (n : ℝ) * |b n|) =
      fun n : ℕ ↦ (n : ℝ) * b n + (if n = 1 then 2 * |b 1| else 0) := by
    funext n
    by_cases hn : n = 1
    · subst hn
      simp [abs_of_neg hb.one_neg]
      ring
    · simp [hn, abs_of_nonneg (hb.offOne_nonneg n hn)]
  rw [heq]
  exact hsum.add h1

/-- Equivalent expression `β = (-b_1) (-1 + ∑_{n ≠ 1} n (b_n / (-b_1)))` for the source
intensity. -/
theorem sourceIntensity_eq_div_neg_b1 {b : ℕ → ℝ} (hb : IsBranchingRates b)
    (hsum : Summable (fun n : ℕ ↦ (n : ℝ) * b n)) :
    sourceIntensity b =
      (-b 1) * (-1 + ∑' n : {n : ℕ // n ≠ 1}, (n.1 : ℝ) * (b n.1 / (-b 1))) := by
  classical
  have hneg : 0 < -b 1 := neg_pos.mpr hb.one_neg
  have hsplit := hsum.tsum_eq_add_tsum_ite 1
  have hsub :
      (∑' n : ℕ, if n = 1 then (0 : ℝ) else (n : ℝ) * b n) =
        ∑' n : {n : ℕ // n ≠ 1}, (n.1 : ℝ) * b n.1 := by
    have hcongr :
        (∑' n : {n : ℕ // n ≠ 1}, (n.1 : ℝ) * b n.1) =
          ∑' n : {n : ℕ // n ≠ 1}, if n.1 = 1 then (0 : ℝ) else (n.1 : ℝ) * b n.1 :=
      tsum_congr fun n ↦ by simp [n.2]
    rw [hcongr]
    refine (Subtype.val_injective.tsum_eq
      (f := fun n : ℕ ↦ if n = 1 then (0 : ℝ) else (n : ℝ) * b n) ?_).symm
    intro m hm
    by_cases hm1 : m = 1
    · subst hm1; simp at hm
    · exact ⟨⟨m, hm1⟩, rfl⟩
  have hmul :
      (-b 1) * (∑' n : {n : ℕ // n ≠ 1}, (n.1 : ℝ) * (b n.1 / (-b 1))) =
        ∑' n : {n : ℕ // n ≠ 1}, (n.1 : ℝ) * b n.1 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hb1 : b 1 ≠ 0 := hb.one_neg.ne
    field_simp [hneg.ne', hb1]
  rw [sourceIntensity_def, hsplit, Nat.cast_one, one_mul, hsub, mul_add, hmul]
  ring

/-- Left derivative of the infinitesimal generating function at `u = 1` equals the source
intensity `β = ∑_{n=0}^∞ n b_n`. -/
theorem hasDerivWithinAt_branchingGenFun_one {b : ℕ → ℝ} (hb : IsBranchingRates b)
    (hsum : Summable (fun n : ℕ ↦ (n : ℝ) * b n)) :
    HasDerivWithinAt (branchingGenFun b) (sourceIntensity b) (Set.Icc 0 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have habs_sum : Summable (fun n : ℕ ↦ (n : ℝ) * |b n|) :=
    summable_mul_abs_of_branchingRates hb hsum
  have hslope_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1 \ {1},
      slope (branchingGenFun b) 1 u =
        ∑' n : ℕ, b n * (∑ k ∈ Finset.range n, u ^ k) := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1.1
    have hu1 : u ≤ 1 := hu.1.2
    have hune : u ≠ 1 := hu.2
    have hsub_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hune
    have hpow_sum : Summable (fun n : ℕ ↦ b n * u ^ n) := by
      refine hb.summable.abs.of_norm_bounded fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu0]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu0 hu1)
    rw [slope_def_field, branchingGenFun_one hb, sub_zero, branchingGenFun_def, div_eq_inv_mul,
      ← tsum_mul_left]
    have hzero_term : ∑' n : ℕ, (u - 1)⁻¹ * b n = 0 := by
      rw [tsum_mul_left, hb.tsum_eq_zero, mul_zero]
    have hterm_sum : Summable (fun n : ℕ ↦ (u - 1)⁻¹ * (b n * u ^ n)) :=
      hpow_sum.mul_left _
    have hb_mul_sum : Summable (fun n : ℕ ↦ (u - 1)⁻¹ * b n) :=
      hb.summable.mul_left _
    rw [← sub_zero (∑' n : ℕ, (u - 1)⁻¹ * (b n * u ^ n)), ← hzero_term,
      ← hterm_sum.tsum_sub hb_mul_sum]
    refine tsum_congr fun n ↦ ?_
    have hgeom : (u - 1) * (∑ k ∈ Finset.range n, u ^ k) = u ^ n - 1 := by
      simpa using (mul_geom_sum u n)
    have hdiv : (u - 1)⁻¹ * (u ^ n - 1) = ∑ k ∈ Finset.range n, u ^ k := by
      rw [← hgeom, inv_mul_cancel_left₀ hsub_ne]
    calc
      (u - 1)⁻¹ * (b n * u ^ n) - (u - 1)⁻¹ * b n =
          b n * ((u - 1)⁻¹ * (u ^ n - 1)) := by ring
      _ = b n * ∑ k ∈ Finset.range n, u ^ k := by rw [hdiv]
  have hlim_tsum :
      Tendsto (fun u : ℝ ↦ ∑' n : ℕ, b n * (∑ k ∈ Finset.range n, u ^ k))
        (𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1) (𝓝 (∑' n : ℕ, (n : ℝ) * b n)) := by
    refine tendsto_tsum_of_dominated_convergence habs_sum ?_ ?_
    · intro n
      have hcont : Continuous (fun u : ℝ ↦ b n * ∑ k ∈ Finset.range n, u ^ k) :=
        continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_pow k)
      have hval : b n * (∑ k ∈ Finset.range n, (1 : ℝ) ^ k) = (n : ℝ) * b n := by
        simp [mul_comm]
      rw [← hval]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · rw [eventually_nhdsWithin_iff]
      refine Filter.Eventually.of_forall fun u hu n ↦ ?_
      have hu0 : 0 ≤ u := hu.1.1
      have hu1 : u ≤ 1 := hu.1.2
      rw [Real.norm_eq_abs, abs_mul]
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range n, u ^ k :=
        Finset.sum_nonneg fun k _ ↦ pow_nonneg hu0 k
      have hsum_le : ∑ k ∈ Finset.range n, u ^ k ≤ (n : ℝ) := by
        calc
          ∑ k ∈ Finset.range n, u ^ k ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hu0 hu1
          _ = (n : ℝ) := by simp
      rw [abs_of_nonneg hsum_nonneg, mul_comm (n : ℝ) |b n|]
      exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
  rw [sourceIntensity_def]
  exact hlim_tsum.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ (hslope_eq u hu).symm)

end BranchingMechanism

/-! ### Translation Shifts and Evolution Operator on `ℓ^p(ℤ^d)` -/

section EvolutionOperator

private lemma memℓp_comp_addRight {d : ℕ} {p : ℝ≥0∞} {f : (Fin d → ℤ) → ℝ}
    (hf : Memℓp f p) (z : Fin d → ℤ) :
    Memℓp (fun x : Fin d → ℤ ↦ f (x + z)) p := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [memℓp_zero_iff] at hf ⊢
    exact hf.preimage ((add_left_injective z).injOn)
  · by_cases hpinf : p = ∞
    · subst hpinf
      rw [memℓp_infty_iff] at hf ⊢
      rcases hf with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact hM ⟨x + z, rfl⟩
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpinf
      rw [memℓp_gen_iff hp_pos] at hf ⊢
      exact hf.comp_injective (add_left_injective z)

private lemma norm_shift_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (z : Fin d → ℤ) (u : lp (fun _ : Fin d → ℤ ↦ ℝ) p) :
    ‖(⟨fun x ↦ u (x + z), memℓp_comp_addRight (lp.memℓp u) z⟩ :
      lp (fun _ : Fin d → ℤ ↦ ℝ) p)‖ = ‖u‖ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  by_cases hpinf : p = ∞
  · subst hpinf
    rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
    exact (Equiv.addRight z).iSup_congr fun _ ↦ rfl
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpinf
    rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos]
    congr 1
    exact (Equiv.addRight z).tsum_eq (fun y ↦ ‖u y‖ ^ p.toReal)

/-- Translation shift linear isometry `(S_z u)(x) = u(x + z)` on `ℓ^p(ℤ^d)` (`1 ≤ p ≤ ∞`). -/
def shiftOp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Fin d → ℤ) :
    lp (fun _ : Fin d → ℤ ↦ ℝ) p →L[ℝ] lp (fun _ : Fin d → ℤ ↦ ℝ) p :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun x ↦ u (x + z), memℓp_comp_addRight (lp.memℓp u) z⟩
      map_add' := fun u v ↦ by ext x; rfl
      map_smul' := fun c u ↦ by ext x; rfl }
    1 (fun u ↦ by rw [one_mul]; exact (norm_shift_eq z u).le)

/-- Pointwise evaluation of the shift operator `(shiftOp d p z u) x = u (x + z)`. -/
@[simp]
theorem shiftOp_apply {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (z : Fin d → ℤ)
    (u : lp (fun _ : Fin d → ℤ ↦ ℝ) p) (x : Fin d → ℤ) :
    shiftOp d p z u x = u (x + z) := by
  rfl

/-- The shift operator is an isometry on `ℓ^p(ℤ^d)`. -/
theorem norm_shiftOp_apply {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (z : Fin d → ℤ)
    (u : lp (fun _ : Fin d → ℤ ↦ ℝ) p) :
    ‖shiftOp d p z u‖ = ‖u‖ :=
  norm_shift_eq z u

/-- Operator norm bound `‖shiftOp d p z‖ ≤ 1`. -/
theorem norm_shiftOp_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (z : Fin d → ℤ) :
    ‖shiftOp d p z‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, norm_shiftOp_apply]

/-- Zero shift is the identity operator. -/
@[simp]
theorem shiftOp_zero (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    shiftOp d p 0 = ContinuousLinearMap.id ℝ (lp (fun _ : Fin d → ℤ ↦ ℝ) p) := by
  ext u x
  simp

/-- Adjoint identity `⟪S_z u, v⟫ = ⟪u, S_{-z} v⟫` on `ℓ²(ℤ^d)`. -/
theorem inner_shiftOp_left {d : ℕ} (z : Fin d → ℤ)
    (u v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    ⟪shiftOp d 2 z u, v⟫_ℝ = ⟪u, shiftOp d 2 (-z) v⟫_ℝ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [← (Equiv.addRight (-z)).tsum_eq (fun x ↦ ⟪shiftOp d 2 z u x, v x⟫_ℝ)]
  refine tsum_congr fun x ↦ ?_
  change ⟪u (x + (-z) + z), v (x + (-z))⟫_ℝ = ⟪u x, v (x + (-z))⟫_ℝ
  simp

private lemma summable_norm_reducedRate_smul_shiftOp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A) :
    Summable (fun z : Fin d → ℤ ↦ ‖reducedRate A z • shiftOp d p z‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
    (summable_abs_reducedRate hA)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_shiftOp_le z)

private lemma summable_reducedRate_smul_shiftOp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A) :
    Summable (fun z : Fin d → ℤ ↦ reducedRate A z • shiftOp d p z) :=
  (summable_norm_reducedRate_smul_shiftOp p hA).of_norm

/-- Lattice random-walk generator `𝒜_d = ∑_z a_d(z) S_z` acting as a bounded linear operator on
`ℓ^p(ℤ^d)` (`1 ≤ p ≤ ∞`). -/
def walkOp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) :
    lp (fun _ : Fin d → ℤ ↦ ℝ) p →L[ℝ] lp (fun _ : Fin d → ℤ ↦ ℝ) p :=
  ∑' z : Fin d → ℤ, reducedRate A z • shiftOp d p z

/-- Definitional unfolding of `walkOp`. -/
theorem walkOp_def {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) :
    walkOp p A = ∑' z : Fin d → ℤ, reducedRate A z • shiftOp d p z := by
  rfl

/-- Operator norm bound `‖𝒜_d‖ ≤ 2 |a_d(0)|` on `ℓ^p(ℤ^d)`. -/
theorem norm_walkOp_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A) :
    ‖walkOp p A‖ ≤ 2 * |reducedRate A 0| := by
  have hnorm := summable_norm_reducedRate_smul_shiftOp p hA
  rw [walkOp_def, ← tsum_abs_reducedRate hA]
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  refine hnorm.tsum_le_tsum (fun z ↦ ?_) (summable_abs_reducedRate hA)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_shiftOp_le z)

/-- Displacement-form evaluation `(𝒜_d u)(x) = ∑_z a_d(z) u(x + z)` on `ℓ^p(ℤ^d)`. -/
theorem walkOp_apply_displacement {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    (u : lp (fun _ : Fin d → ℤ ↦ ℝ) p) (x : Fin d → ℤ) :
    walkOp p A u x = ∑' z : Fin d → ℤ, reducedRate A z * u (x + z) := by
  have hsum := summable_reducedRate_smul_shiftOp p hA
  let evalX : (lp (fun _ : Fin d → ℤ ↦ ℝ) p →L[ℝ] lp (fun _ : Fin d → ℤ ↦ ℝ) p) →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : Fin d → ℤ ↦ ℝ) p x).comp
      (ContinuousLinearMap.apply ℝ (lp (fun _ : Fin d → ℤ ↦ ℝ) p) u)
  have hmap := evalX.map_tsum hsum
  simpa [evalX, walkOp_def, lp.evalCLM, shiftOp_apply, smul_eq_mul] using hmap

/-- Matrix-form evaluation `(𝒜_d u)(x) = ∑_{x'} a_d(x, x') u(x')` on `ℓ^p(ℤ^d)`. -/
theorem walkOp_apply {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    (u : lp (fun _ : Fin d → ℤ ↦ ℝ) p) (x : Fin d → ℤ) :
    walkOp p A u x = ∑' x' : Fin d → ℤ, A x x' * u x' := by
  rw [walkOp_apply_displacement hA u x]
  rw [← (Equiv.addLeft x).tsum_eq (fun y ↦ A x y * u y)]
  refine tsum_congr fun z ↦ ?_
  change reducedRate A z * u (x + z) = A x (x + z) * u (x + z)
  rw [hA.homogeneous x (x + z), add_sub_cancel_left, reducedRate_def]

/-- Single-source projection operator `(𝒱_0 u)(x) = u(0) δ_0(x)` on `ℓ^p(ℤ^d)`. -/
def sourceOp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : Fin d → ℤ ↦ ℝ) p →L[ℝ] lp (fun _ : Fin d → ℤ ↦ ℝ) p :=
  (lp.singleContinuousLinearMap ℝ (fun _ : Fin d → ℤ ↦ ℝ) p (0 : Fin d → ℤ)).comp
    (lp.evalCLM ℝ (fun _ : Fin d → ℤ ↦ ℝ) p (0 : Fin d → ℤ))

/-- Pointwise evaluation `(𝒱_0 u)(x) = if x = 0 then u 0 else 0`. -/
theorem sourceOp_apply {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : lp (fun _ : Fin d → ℤ ↦ ℝ) p) (x : Fin d → ℤ) :
    sourceOp d p u x = if x = 0 then u 0 else 0 := by
  classical
  change (lp.single (E := fun _ : Fin d → ℤ ↦ ℝ) p (0 : Fin d → ℤ) (u 0)) x =
    if x = 0 then u 0 else 0
  by_cases hx : x = 0
  · subst hx
    simp [lp.single_apply]
  · simp [hx]

/-- Evolution operator `ℋ_β = 𝒜_d + β 𝒱_0` for mean particle numbers on `ℓ^p(ℤ^d)`. -/
def evolutionOp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (β : ℝ) :
    lp (fun _ : Fin d → ℤ ↦ ℝ) p →L[ℝ] lp (fun _ : Fin d → ℤ ↦ ℝ) p :=
  walkOp p A + β • sourceOp d p

/-- Definitional unfolding of `evolutionOp`. -/
theorem evolutionOp_def {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (β : ℝ) :
    evolutionOp p A β = walkOp p A + β • sourceOp d p := by
  rfl

/-- Pointwise evaluation of the evolution operator `ℋ_β = 𝒜_d + β 𝒱_0`. -/
theorem evolutionOp_apply {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A) (β : ℝ)
    (u : lp (fun _ : Fin d → ℤ ↦ ℝ) p) (x : Fin d → ℤ) :
    evolutionOp p A β u x = (∑' x' : Fin d → ℤ, A x x' * u x') + if x = 0 then β * u 0 else 0 := by
  rw [evolutionOp_def, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, walkOp_apply hA u x, sourceOp_apply u x]
  split_ifs <;> ring

/-- Solution of the mean-population linear differential equation `d/dt m(t) = ℋ_β m(t)` in
`ℓ^p(ℤ^d)` (`1 ≤ p ≤ ∞`) via the operator exponential `t ↦ exp (t • ℋ_β) u₀`. -/
theorem hasDerivAt_exp_evolutionOp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (β : ℝ)
    (u₀ : lp (fun _ : Fin d → ℤ ↦ ℝ) p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • evolutionOp p A β) u₀)
      (evolutionOp p A β (NormedSpace.exp (t • evolutionOp p A β) u₀)) t := by
  have hexp := hasDerivAt_exp_smul_const' (evolutionOp p A β) t
  have heval := (ContinuousLinearMap.apply ℝ (lp (fun _ : Fin d → ℤ ↦ ℝ) p) u₀).hasFDerivAt
    (x := NormedSpace.exp (t • evolutionOp p A β))
  exact heval.comp_hasDerivAt t hexp

/-- Self-adjointness of `𝒜_d` on `ℓ²(ℤ^d)`. -/
theorem isSelfAdjoint_walkOp {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    IsSelfAdjoint (walkOp 2 A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪walkOp 2 A u, v⟫_ℝ = ⟪u, walkOp 2 A v⟫_ℝ
  have hsum := summable_reducedRate_smul_shiftOp 2 hA
  let φL : (lp (fun _ : Fin d → ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : Fin d → ℤ ↦ ℝ) 2) →L[ℝ] ℝ :=
    (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (lp (fun _ : Fin d → ℤ ↦ ℝ) 2) u)
  let φR : (lp (fun _ : Fin d → ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : Fin d → ℤ ↦ ℝ) 2) →L[ℝ] ℝ :=
    (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (lp (fun _ : Fin d → ℤ ↦ ℝ) 2) v)
  have hL : ⟪walkOp 2 A u, v⟫_ℝ = ∑' z : Fin d → ℤ, reducedRate A z * ⟪shiftOp d 2 z u, v⟫_ℝ := by
    have hm := φL.map_tsum hsum
    simpa [φL, walkOp_def, real_inner_comm, smul_eq_mul] using hm
  have hR : ⟪u, walkOp 2 A v⟫_ℝ = ∑' z : Fin d → ℤ, reducedRate A z * ⟪u, shiftOp d 2 z v⟫_ℝ := by
    have hm := φR.map_tsum hsum
    simpa [φR, walkOp_def, smul_eq_mul] using hm
  rw [hL, hR]
  rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq (fun z ↦ reducedRate A z * ⟪u, shiftOp d 2 z v⟫_ℝ)]
  refine tsum_congr fun z ↦ ?_
  rw [Equiv.neg_apply, reducedRate_neg hA z, inner_shiftOp_left z u v]

/-- Self-adjointness of the single-source operator `𝒱_0` on `ℓ²(ℤ^d)`. -/
theorem isSelfAdjoint_sourceOp (d : ℕ) :
    IsSelfAdjoint (sourceOp d 2) := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪lp.single (E := fun _ : Fin d → ℤ ↦ ℝ) 2 (0 : Fin d → ℤ) (u 0), v⟫_ℝ =
    ⟪u, lp.single (E := fun _ : Fin d → ℤ ↦ ℝ) 2 (0 : Fin d → ℤ) (v 0)⟫_ℝ
  rw [lp.inner_single_left, lp.inner_single_right]

/-- Self-adjointness of the evolution operator `ℋ_β = 𝒜_d + β 𝒱_0` on `ℓ²(ℤ^d)`. -/
theorem isSelfAdjoint_evolutionOp {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (β : ℝ) :
    IsSelfAdjoint (evolutionOp 2 A β) := by
  rw [evolutionOp_def]
  exact (isSelfAdjoint_walkOp hA).add
    (IsSelfAdjoint.smul (IsSelfAdjoint.all β) (isSelfAdjoint_sourceOp d))

/-- Negative semidefiniteness `⟪𝒜_d u, u⟫ ≤ 0` of the walk generator on `ℓ²(ℤ^d)`. -/
theorem inner_walkOp_nonpos {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (u : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    ⟪walkOp 2 A u, u⟫_ℝ ≤ 0 := by
  have hsum := summable_reducedRate_smul_shiftOp 2 hA
  let φ : (lp (fun _ : Fin d → ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : Fin d → ℤ ↦ ℝ) 2) →L[ℝ] ℝ :=
    (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (lp (fun _ : Fin d → ℤ ↦ ℝ) 2) u)
  have hinner :
      ⟪walkOp 2 A u, u⟫_ℝ = ∑' z : Fin d → ℤ, reducedRate A z * ⟪shiftOp d 2 z u, u⟫_ℝ := by
    have hm := φ.map_tsum hsum
    simpa [φ, walkOp_def, real_inner_comm, smul_eq_mul] using hm
  have hsum1 : Summable (fun z : Fin d → ℤ ↦ reducedRate A z * ⟪shiftOp d 2 z u, u⟫_ℝ) := by
    refine ((summable_abs_reducedRate hA).mul_right (‖u‖ ^ 2)).of_norm_bounded fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      |⟪shiftOp d 2 z u, u⟫_ℝ| ≤ ‖shiftOp d 2 z u‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ = ‖u‖ ^ 2 := by rw [norm_shiftOp_apply, sq]
  have hsum2 : Summable (fun z : Fin d → ℤ ↦ reducedRate A z * ‖u‖ ^ 2) :=
    (summable_reducedRate hA).mul_right (‖u‖ ^ 2)
  have hzero : ∑' z : Fin d → ℤ, reducedRate A z * ‖u‖ ^ 2 = 0 := by
    rw [tsum_mul_right, tsum_reducedRate_eq_zero hA, zero_mul]
  rw [hinner, ← sub_zero (∑' z : Fin d → ℤ, reducedRate A z * ⟪shiftOp d 2 z u, u⟫_ℝ),
    ← hzero, ← hsum1.tsum_sub hsum2, hzero]
  have hterm_nonpos : ∀ z : Fin d → ℤ,
      reducedRate A z * ⟪shiftOp d 2 z u, u⟫_ℝ - reducedRate A z * ‖u‖ ^ 2 ≤ 0 := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp
    · have ha : 0 ≤ reducedRate A z := reducedRate_nonneg_of_ne hA hz
      have hcs : ⟪shiftOp d 2 z u, u⟫_ℝ ≤ ‖u‖ ^ 2 := by
        calc
          ⟪shiftOp d 2 z u, u⟫_ℝ ≤ ‖shiftOp d 2 z u‖ * ‖u‖ := real_inner_le_norm _ _
          _ = ‖u‖ * ‖u‖ := by rw [norm_shiftOp_apply]
          _ = ‖u‖ ^ 2 := (sq ‖u‖).symm
      nlinarith
  have htsum_le :
      (∑' z : Fin d → ℤ, (reducedRate A z * ⟪shiftOp d 2 z u, u⟫_ℝ - reducedRate A z * ‖u‖ ^ 2)) ≤
        ∑' _z : Fin d → ℤ, (0 : ℝ) :=
    (hsum1.sub hsum2).tsum_le_tsum hterm_nonpos summable_zero
  simpa [tsum_zero] using htsum_le

end EvolutionOperator

/-! ### Resolvent Identity and Spectral Equivalence on `ℓ²(ℤ^d)` -/

section SpectralEquivalence

private lemma cubeAvg_exp_latticeInner (d : ℕ) (x : Fin d → ℤ) :
    (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
      ∫ θ in fourierCube d, Complex.exp (Complex.I * (latticeInner x θ : ℂ)) =
        if x = 0 then 1 else 0 := by
  have hcos_cont : Continuous (fun θ : Fin d → ℝ ↦ Real.cos (latticeInner x θ)) :=
    Real.continuous_cos.comp
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))
  have hsin_cont : Continuous (fun θ : Fin d → ℝ ↦ Real.sin (latticeInner x θ)) :=
    Real.continuous_sin.comp
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))
  have hcos_int : IntegrableOn (fun θ : Fin d → ℝ ↦ Real.cos (latticeInner x θ)) (fourierCube d) :=
    hcos_cont.continuousOn.integrableOn_compact (isCompact_fourierCube d)
  have hsin_int : IntegrableOn (fun θ : Fin d → ℝ ↦ Real.sin (latticeInner x θ)) (fourierCube d) :=
    hsin_cont.continuousOn.integrableOn_compact (isCompact_fourierCube d)
  have hsin_zero : ∫ θ in fourierCube d, Real.sin (latticeInner x θ) = 0 := by
    have hmp : MeasurePreserving (Neg.neg : (Fin d → ℝ) → (Fin d → ℝ)) volume volume :=
      Measure.measurePreserving_neg volume
    have hneg_cube : Neg.neg ⁻¹' fourierCube d = fourierCube d := by
      ext θ
      simp only [Set.mem_preimage, mem_fourierCube_iff, Pi.neg_apply, Set.mem_Icc]
      constructor <;> (intro h i; exact ⟨by linarith [(h i).2], by linarith [(h i).1]⟩)
    have heq :
        ∫ θ in fourierCube d, Real.sin (latticeInner x (-θ)) =
          ∫ θ in fourierCube d, Real.sin (latticeInner x θ) := by
      have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (Fin d → ℝ)).measurableEmbedding
        (fun θ ↦ Real.sin (latticeInner x θ)) (fourierCube d)
      rw [hneg_cube] at h1
      simpa only [MeasurableEquiv.neg_apply] using h1
    simp only [latticeInner_neg_right, Real.sin_neg, integral_neg] at heq
    linarith
  have hsplit : (fun θ : Fin d → ℝ ↦ Complex.exp (Complex.I * (latticeInner x θ : ℂ))) =
      fun θ ↦ (Real.cos (latticeInner x θ) : ℂ) +
        (Real.sin (latticeInner x θ) : ℂ) * Complex.I := by
    funext θ
    rw [mul_comm Complex.I _, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hcos_c : Integrable (fun θ : Fin d → ℝ ↦ (Real.cos (latticeInner x θ) : ℂ))
      (volume.restrict (fourierCube d)) := hcos_int.ofReal
  have hsin_c : Integrable (fun θ : Fin d → ℝ ↦ (Real.sin (latticeInner x θ) : ℂ) * Complex.I)
      (volume.restrict (fourierCube d)) := hsin_int.ofReal.mul_const Complex.I
  rw [hsplit, integral_add hcos_c hsin_c, integral_mul_const]
  change (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
      ((∫ θ in fourierCube d, algebraMap ℝ ℂ (Real.cos (latticeInner x θ))) +
        (∫ θ in fourierCube d, algebraMap ℝ ℂ (Real.sin (latticeInner x θ))) * Complex.I) = _
  rw [integral_ofReal, integral_ofReal, hsin_zero]
  simp only [map_zero, zero_mul, add_zero, Complex.coe_algebraMap, ← Complex.ofReal_mul]
  have hcos := cubeAvg_cos_latticeInner d x
  rw [cubeAvg_def] at hcos
  rw [hcos]
  split_ifs <;> simp

/-- Square-summability of the Green's function `x ↦ G_λ(x)` on `ℤ^d` for `λ > 0`, proved via
Bessel's inequality in `L²([-π, π]^d)`. -/
theorem memℓp_greenFunction {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {lam : ℝ} (hlam : 0 < lam) :
    Memℓp (greenFunction A lam) 2 := by
  classical
  have hdenom_pos : ∀ θ : Fin d → ℝ, 0 < lam - fourierSymbol A θ := fun θ ↦ by
    linarith [fourierSymbol_nonpos hA θ]
  have hf_cont : Continuous (fun θ : Fin d → ℝ ↦ (lam - fourierSymbol A θ)⁻¹) :=
    (continuous_const.sub (continuous_fourierSymbol hA)).inv₀ fun θ ↦ (hdenom_pos θ).ne'
  let C : ℝ := cubeAvg d (fun θ ↦ ((lam - fourierSymbol A θ)⁻¹) ^ 2)
  refine memℓp_gen' (C := C) fun S ↦ ?_
  have hsq_eq : (∑ x ∈ S, ‖greenFunction A lam x‖ ^ (2 : ℝ≥0∞).toReal) =
      ∑ x ∈ S, (greenFunction A lam x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq_eq]
  let f : (Fin d → ℝ) → ℂ := fun θ ↦ (((lam - fourierSymbol A θ)⁻¹ : ℝ) : ℂ)
  let g : (Fin d → ℝ) → ℂ := fun θ ↦
    ∑ x ∈ S, (greenFunction A lam x : ℂ) * Complex.exp (-Complex.I * (latticeInner x θ : ℂ))
  have hnonneg : 0 ≤ cubeAvg d (fun θ ↦ Complex.normSq (f θ - g θ)) :=
    cubeAvg_nonneg fun θ _ ↦ Complex.normSq_nonneg _
  let t1 : (Fin d → ℝ) → ℂ := fun θ ↦ (((lam - fourierSymbol A θ)⁻¹ ^ 2 : ℝ) : ℂ)
  let t2 : (Fin d → ℝ) → ℂ := fun θ ↦
    ∑ x ∈ S, (greenFunction A lam x : ℂ) *
      (Complex.exp (Complex.I * (latticeInner x θ : ℂ)) /
        ((lam : ℂ) - (fourierSymbol A θ : ℂ)))
  let t3 : (Fin d → ℝ) → ℂ := fun θ ↦
    ∑ x ∈ S, (greenFunction A lam x : ℂ) *
      (Complex.exp (-Complex.I * (latticeInner x θ : ℂ)) /
        ((lam : ℂ) - (fourierSymbol A θ : ℂ)))
  let t4 : (Fin d → ℝ) → ℂ := fun θ ↦
    ∑ x ∈ S, ∑ y ∈ S, (greenFunction A lam x : ℂ) * (greenFunction A lam y : ℂ) *
      Complex.exp (Complex.I * (latticeInner (y - x) θ : ℂ))
  have hnormSq_expand : ∀ θ : Fin d → ℝ,
      ((Complex.normSq (f θ - g θ) : ℝ) : ℂ) = t1 θ - t2 θ - t3 θ + t4 θ := by
    intro θ
    rw [← Complex.mul_conj, map_sub]
    have hf_conj : starRingEnd ℂ (f θ) = f θ := by simp [f]
    have hg_conj : starRingEnd ℂ (g θ) =
        ∑ x ∈ S, (greenFunction A lam x : ℂ) *
          Complex.exp (Complex.I * (latticeInner x θ : ℂ)) := by
      simp only [g, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 2
      simp
    rw [hf_conj, hg_conj]
    have hff : f θ * f θ = t1 θ := by
      simp [f, t1, sq]
    have hfg1 : f θ * (∑ x ∈ S, (greenFunction A lam x : ℂ) *
        Complex.exp (Complex.I * (latticeInner x θ : ℂ))) = t2 θ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [f, div_eq_mul_inv]
      push_cast
      ring
    have hfg2 : g θ * f θ = t3 θ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [f, div_eq_mul_inv]
      push_cast
      ring
    have hgg : g θ * (∑ y ∈ S, (greenFunction A lam y : ℂ) *
        Complex.exp (Complex.I * (latticeInner y θ : ℂ))) = t4 θ := by
      dsimp [g, t4]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hdot : latticeInner (y - x) θ = latticeInner y θ - latticeInner x θ := by
        simp [latticeInner_def, sub_mul, Finset.sum_sub_distrib]
      have hexp :
          Complex.exp (-Complex.I * (latticeInner x θ : ℂ)) *
            Complex.exp (Complex.I * (latticeInner y θ : ℂ)) =
            Complex.exp (Complex.I * (latticeInner (y - x) θ : ℂ)) := by
        rw [← Complex.exp_add, hdot]
        congr 1
        push_cast
        ring
      calc
        (greenFunction A lam x : ℂ) * Complex.exp (-Complex.I * (latticeInner x θ : ℂ)) *
            ((greenFunction A lam y : ℂ) * Complex.exp (Complex.I * (latticeInner y θ : ℂ))) =
            (greenFunction A lam x : ℂ) * (greenFunction A lam y : ℂ) *
              (Complex.exp (-Complex.I * (latticeInner x θ : ℂ)) *
                Complex.exp (Complex.I * (latticeInner y θ : ℂ))) := by ring
        _ = (greenFunction A lam x : ℂ) * (greenFunction A lam y : ℂ) *
              Complex.exp (Complex.I * (latticeInner (y - x) θ : ℂ)) := by rw [hexp]
    have hmul : (f θ - g θ) * (f θ - (∑ x ∈ S, (greenFunction A lam x : ℂ) *
        Complex.exp (Complex.I * (latticeInner x θ : ℂ)))) =
        f θ * f θ - f θ * (∑ x ∈ S, (greenFunction A lam x : ℂ) *
          Complex.exp (Complex.I * (latticeInner x θ : ℂ))) -
        g θ * f θ + g θ * (∑ y ∈ S, (greenFunction A lam y : ℂ) *
          Complex.exp (Complex.I * (latticeInner y θ : ℂ))) := by ring
    rw [hmul, hff, hfg1, hfg2, hgg]
  let c : ℂ := (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ)
  have hint_ns :
      c * ∫ θ in fourierCube d, ((Complex.normSq (f θ - g θ) : ℝ) : ℂ) =
        ((cubeAvg d (fun θ ↦ Complex.normSq (f θ - g θ)) : ℝ) : ℂ) := by
    change c * ∫ θ in fourierCube d, algebraMap ℝ ℂ (Complex.normSq (f θ - g θ)) = _
    rw [integral_ofReal]
    simp [c, cubeAvg_def]
  have hint_term1 : c * ∫ θ in fourierCube d, t1 θ = (C : ℂ) := by
    change c * ∫ θ in fourierCube d, algebraMap ℝ ℂ ((lam - fourierSymbol A θ)⁻¹ ^ 2) = _
    rw [integral_ofReal]
    simp [c, C, cubeAvg_def]
  have hint_pos : ∀ x : Fin d → ℤ,
      c * ∫ θ in fourierCube d,
        Complex.exp (Complex.I * (latticeInner x θ : ℂ)) /
          ((lam : ℂ) - (fourierSymbol A θ : ℂ)) = (greenFunction A lam x : ℂ) :=
    fun x ↦ (greenFunction_ofReal_eq_cubeAvg_exp hA hlam x).symm
  have hint_neg : ∀ x : Fin d → ℤ,
      c * ∫ θ in fourierCube d,
        Complex.exp (-Complex.I * (latticeInner x θ : ℂ)) /
          ((lam : ℂ) - (fourierSymbol A θ : ℂ)) = (greenFunction A lam x : ℂ) := by
    intro x
    have hcongr : (fun θ : Fin d → ℝ ↦
        Complex.exp (-Complex.I * (latticeInner x θ : ℂ)) /
          ((lam : ℂ) - (fourierSymbol A θ : ℂ))) =
        fun θ ↦ Complex.exp (Complex.I * (latticeInner (-x) θ : ℂ)) /
          ((lam : ℂ) - (fourierSymbol A θ : ℂ)) := by
      funext θ
      simp [latticeInner_neg_left]
    rw [hcongr, hint_pos (-x), greenFunction_neg]
  have hcont_exp_div : ∀ x : Fin d → ℤ,
      Continuous (fun θ : Fin d → ℝ ↦
        (greenFunction A lam x : ℂ) *
          (Complex.exp (Complex.I * (latticeInner x θ : ℂ)) /
            ((lam : ℂ) - (fourierSymbol A θ : ℂ)))) := by
    intro x
    refine continuous_const.mul (Continuous.div ?_ ?_ fun θ ↦ ?_)
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))))
    · exact continuous_const.sub (Complex.continuous_ofReal.comp (continuous_fourierSymbol hA))
    · have hne : (lam - fourierSymbol A θ : ℝ) ≠ 0 := (hdenom_pos θ).ne'
      exact_mod_cast hne
  have hcont_exp_neg_div : ∀ x : Fin d → ℤ,
      Continuous (fun θ : Fin d → ℝ ↦
        (greenFunction A lam x : ℂ) *
          (Complex.exp (-Complex.I * (latticeInner x θ : ℂ)) /
            ((lam : ℂ) - (fourierSymbol A θ : ℂ)))) := by
    intro x
    refine continuous_const.mul (Continuous.div ?_ ?_ fun θ ↦ ?_)
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))))
    · exact continuous_const.sub (Complex.continuous_ofReal.comp (continuous_fourierSymbol hA))
    · have hne : (lam - fourierSymbol A θ : ℝ) ≠ 0 := (hdenom_pos θ).ne'
      exact_mod_cast hne
  have hcont_pair : ∀ x y : Fin d → ℤ,
      Continuous (fun θ : Fin d → ℝ ↦
        (greenFunction A lam x : ℂ) * (greenFunction A lam y : ℂ) *
          Complex.exp (Complex.I * (latticeInner (y - x) θ : ℂ))) := by
    intro x y
    refine continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)))))
  have hint_t1 : Integrable t1 (volume.restrict (fourierCube d)) :=
    (Complex.continuous_ofReal.comp (hf_cont.pow 2)).continuousOn.integrableOn_compact
      (isCompact_fourierCube d)
  have hint_t2 : Integrable t2 (volume.restrict (fourierCube d)) :=
    (continuous_finsetSum S fun x _ ↦ hcont_exp_div x).continuousOn.integrableOn_compact
      (isCompact_fourierCube d)
  have hint_t3 : Integrable t3 (volume.restrict (fourierCube d)) :=
    (continuous_finsetSum S fun x _ ↦ hcont_exp_neg_div x).continuousOn.integrableOn_compact
      (isCompact_fourierCube d)
  have hint_t4 : Integrable t4 (volume.restrict (fourierCube d)) :=
    (continuous_finsetSum S fun x _ ↦
      continuous_finsetSum S fun y _ ↦ hcont_pair x y).continuousOn.integrableOn_compact
      (isCompact_fourierCube d)
  have hcalc : ((cubeAvg d (fun θ ↦ Complex.normSq (f θ - g θ)) : ℝ) : ℂ) =
      (C : ℂ) - ∑ x ∈ S, ((greenFunction A lam x) ^ 2 : ℂ) := by
    rw [← hint_ns]
    simp_rw [hnormSq_expand]
    have hsplit_int :
        (∫ θ in fourierCube d, (t1 θ - t2 θ - t3 θ + t4 θ)) =
          (∫ θ in fourierCube d, t1 θ) - (∫ θ in fourierCube d, t2 θ) -
            (∫ θ in fourierCube d, t3 θ) + (∫ θ in fourierCube d, t4 θ) := by
      have h12 : Integrable (fun θ ↦ t1 θ - t2 θ) (volume.restrict (fourierCube d)) :=
        hint_t1.sub hint_t2
      have h123 : Integrable (fun θ ↦ t1 θ - t2 θ - t3 θ) (volume.restrict (fourierCube d)) :=
        h12.sub hint_t3
      rw [integral_add h123 hint_t4, integral_sub h12 hint_t3, integral_sub hint_t1 hint_t2]
    rw [hsplit_int, mul_add, mul_sub, mul_sub, hint_term1]
    have h2 : c * ∫ θ in fourierCube d, t2 θ =
        ∑ x ∈ S, ((greenFunction A lam x) ^ 2 : ℂ) := by
      dsimp [t2]
      rw [integral_finsetSum S fun x _ ↦
        (hcont_exp_div x).continuousOn.integrableOn_compact (isCompact_fourierCube d),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [integral_const_mul, ← mul_assoc, mul_comm c _, mul_assoc, hint_pos x, sq]
    have h3 : c * ∫ θ in fourierCube d, t3 θ =
        ∑ x ∈ S, ((greenFunction A lam x) ^ 2 : ℂ) := by
      dsimp [t3]
      rw [integral_finsetSum S fun x _ ↦
        (hcont_exp_neg_div x).continuousOn.integrableOn_compact (isCompact_fourierCube d),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [integral_const_mul, ← mul_assoc, mul_comm c _, mul_assoc, hint_neg x, sq]
    have h4 : c * ∫ θ in fourierCube d, t4 θ =
        ∑ x ∈ S, ((greenFunction A lam x) ^ 2 : ℂ) := by
      dsimp [t4]
      rw [integral_finsetSum S fun x _ ↦
        (continuous_finsetSum S fun y _ ↦ hcont_pair x y).continuousOn.integrableOn_compact
          (isCompact_fourierCube d), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [integral_finsetSum S fun y _ ↦
        (hcont_pair x y).continuousOn.integrableOn_compact (isCompact_fourierCube d),
        Finset.mul_sum]
      have hinner_y :
          ∑ y ∈ S, c * ∫ θ in fourierCube d,
            (greenFunction A lam x : ℂ) * (greenFunction A lam y : ℂ) *
              Complex.exp (Complex.I * (latticeInner (y - x) θ : ℂ)) =
          ∑ y ∈ S, if y = x then ((greenFunction A lam x) ^ 2 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [integral_const_mul, ← mul_assoc, mul_comm c _, mul_assoc, cubeAvg_exp_latticeInner d]
        by_cases hyx : y = x
        · subst hyx; simp [sq]
        · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
          simp [hyx, hne]
      rw [hinner_y, Finset.sum_ite_eq' S x]
      simp [hx]
    rw [h2, h3, h4]
    ring
  have hreal : cubeAvg d (fun θ ↦ Complex.normSq (f θ - g θ)) =
      C - ∑ x ∈ S, (greenFunction A lam x) ^ 2 := by
    have hre := congrArg Complex.re hcalc
    have hrhs : ((C : ℂ) - ∑ x ∈ S, ((greenFunction A lam x) ^ 2 : ℂ)).re =
        C - ∑ x ∈ S, (greenFunction A lam x) ^ 2 := by
      rw [Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      norm_cast
    simpa [hrhs] using hre
  linarith

/-- The Green's function vector `x ↦ G_λ(x)` as an element of `ℓ²(ℤ^d)`. -/
def greenFunctionVec {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {lam : ℝ} (hlam : 0 < lam) :
    lp (fun _ : Fin d → ℤ ↦ ℝ) 2 :=
  ⟨greenFunction A lam, memℓp_greenFunction hA hlam⟩

/-- Pointwise evaluation of `greenFunctionVec`. -/
@[simp]
theorem greenFunctionVec_apply {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {lam : ℝ} (hlam : 0 < lam) (x : Fin d → ℤ) :
    greenFunctionVec hA hlam x = greenFunction A lam x := by
  rfl

private lemma fourierSymbol_mul_cos_eq_tsum_add {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    (x : Fin d → ℤ) (θ : Fin d → ℝ) :
    fourierSymbol A θ * Real.cos (latticeInner x θ) =
      ∑' z : Fin d → ℤ, reducedRate A z * Real.cos (latticeInner (x + z) θ) := by
  have hadd_sum : Summable (fun z : Fin d → ℤ ↦
      reducedRate A z * Real.cos (latticeInner (x + z) θ)) := by
    refine (summable_abs_reducedRate hA).of_norm_bounded fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsub_sum : Summable (fun z : Fin d → ℤ ↦
      reducedRate A z * Real.cos (latticeInner (x - z) θ)) := by
    refine (summable_abs_reducedRate hA).of_norm_bounded fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsymm :
      (∑' z : Fin d → ℤ, reducedRate A z * Real.cos (latticeInner (x - z) θ)) =
        ∑' z : Fin d → ℤ, reducedRate A z * Real.cos (latticeInner (x + z) θ) := by
    rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq
      (fun z ↦ reducedRate A z * Real.cos (latticeInner (x - z) θ))]
    refine tsum_congr fun z ↦ ?_
    simp [Equiv.neg_apply, reducedRate_neg hA z, sub_neg_eq_add]
  have hprod : ∀ z : Fin d → ℤ,
      2 * (reducedRate A z * Real.cos (latticeInner z θ) * Real.cos (latticeInner x θ)) =
        reducedRate A z * Real.cos (latticeInner (x + z) θ) +
          reducedRate A z * Real.cos (latticeInner (x - z) θ) := by
    intro z
    have h1 : latticeInner (x + z) θ = latticeInner x θ + latticeInner z θ := by
      simp [latticeInner_def, add_mul, Finset.sum_add_distrib]
    have h2 : latticeInner (x - z) θ = latticeInner x θ - latticeInner z θ := by
      simp [latticeInner_def, sub_mul, Finset.sum_sub_distrib]
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  have htwo : 2 * (fourierSymbol A θ * Real.cos (latticeInner x θ)) =
      2 * (∑' z : Fin d → ℤ, reducedRate A z * Real.cos (latticeInner (x + z) θ)) := by
    rw [fourierSymbol_eq_tsum_cos hA θ]
    change 2 * ((∑' z : Fin d → ℤ, reducedRate A z * Real.cos (latticeInner z θ)) *
      Real.cos (latticeInner x θ)) = _
    rw [← tsum_mul_right, ← tsum_mul_left]
    rw [show (fun z : Fin d → ℤ ↦
        2 * (reducedRate A z * Real.cos (latticeInner z θ) * Real.cos (latticeInner x θ))) =
        fun z ↦ reducedRate A z * Real.cos (latticeInner (x + z) θ) +
          reducedRate A z * Real.cos (latticeInner (x - z) θ) from funext hprod]
    rw [hadd_sum.tsum_add hsub_sum, hsymm, two_mul]
  linarith

/-- Resolvent identity `𝒜_d G_λ = λ G_λ - δ_0` in `ℓ²(ℤ^d)` for `λ > 0`. -/
theorem walkOp_greenFunctionVec {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {lam : ℝ} (hlam : 0 < lam) :
    walkOp 2 A (greenFunctionVec hA hlam) =
      lam • greenFunctionVec hA hlam -
        lp.single (E := fun _ : Fin d → ℤ ↦ ℝ) 2 (0 : Fin d → ℤ) (1 : ℝ) := by
  classical
  ext x
  rw [walkOp_apply_displacement hA (greenFunctionVec hA hlam) x, lp.coeFn_sub, Pi.sub_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, greenFunctionVec_apply]
  have hsingle : (lp.single (E := fun _ : Fin d → ℤ ↦ ℝ) 2 (0 : Fin d → ℤ) (1 : ℝ)) x =
      if x = 0 then 1 else 0 := by
    by_cases hx : x = 0
    · subst hx; simp [lp.single_apply]
    · simp [hx]
  rw [hsingle]
  have hdenom_pos : ∀ θ : Fin d → ℝ, 0 < lam - fourierSymbol A θ := fun θ ↦ by
    linarith [fourierSymbol_nonpos hA θ]
  have hcont_inv : Continuous (fun θ : Fin d → ℝ ↦ (lam - fourierSymbol A θ)⁻¹) :=
    (continuous_const.sub (continuous_fourierSymbol hA)).inv₀ fun θ ↦ (hdenom_pos θ).ne'
  let g : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun z θ ↦
    reducedRate A z * (Real.cos (latticeInner (x + z) θ) / (lam - fourierSymbol A θ))
  have hg_meas : ∀ z : Fin d → ℤ,
      AEStronglyMeasurable (g z) (volume.restrict (fourierCube d)) := by
    intro z
    refine (continuous_const.mul ((Real.continuous_cos.comp
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))).mul
        hcont_inv)).aestronglyMeasurable
  have hg_lint : ∑' z : Fin d → ℤ, ∫⁻ θ in fourierCube d, ‖g z θ‖ₑ ≠ ∞ := by
    have hpt : ∀ z : Fin d → ℤ, ∀ θ : Fin d → ℝ,
        ‖g z θ‖ₑ ≤ ENNReal.ofReal (|reducedRate A z| * lam⁻¹) := by
      intro z θ
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [g]
      rw [abs_mul, abs_div, abs_of_pos (hdenom_pos θ), div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hinv_le : (lam - fourierSymbol A θ)⁻¹ ≤ lam⁻¹ :=
        inv_anti₀ hlam (by linarith [fourierSymbol_nonpos hA θ])
      calc
        |Real.cos (latticeInner (x + z) θ)| * (lam - fourierSymbol A θ)⁻¹ ≤
            1 * lam⁻¹ :=
          mul_le_mul (Real.abs_cos_le_one _) hinv_le (inv_nonneg.mpr (hdenom_pos θ).le) zero_le_one
        _ = lam⁻¹ := one_mul _
    have hle :
        (∑' z : Fin d → ℤ, ∫⁻ θ in fourierCube d, ‖g z θ‖ₑ) ≤
          ∑' z : Fin d → ℤ, ENNReal.ofReal (|reducedRate A z| * lam⁻¹) *
            MeasureTheory.volume (fourierCube d) := by
      refine tsum_le_tsum (show _ ≤ _ from fun z ↦ ?_)
      calc
        ∫⁻ θ in fourierCube d, ‖g z θ‖ₑ ≤
            ∫⁻ _θ in fourierCube d, ENNReal.ofReal (|reducedRate A z| * lam⁻¹) :=
          lintegral_mono (hpt z)
        _ = ENNReal.ofReal (|reducedRate A z| * lam⁻¹) * MeasureTheory.volume (fourierCube d) :=
          setLIntegral_const _ _
    refine (lt_of_le_of_lt hle ?_).ne
    rw [ENNReal.tsum_mul_right, volume_fourierCube]
    refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    have habs : Summable (fun z : Fin d → ℤ ↦ |reducedRate A z| * lam⁻¹) :=
      (summable_abs_reducedRate hA).mul_right lam⁻¹
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z ↦ by positivity) habs]
    exact ENNReal.ofReal_lt_top
  have htsum_eq :
      (∑' z : Fin d → ℤ, reducedRate A z * greenFunction A lam (x + z)) =
        cubeAvg d (fun θ ↦ ∑' z : Fin d → ℤ, g z θ) := by
    rw [cubeAvg_def, integral_tsum hg_meas hg_lint, ← tsum_mul_left]
    refine tsum_congr fun z ↦ ?_
    rw [greenFunction_def, cubeAvg_def]
    dsimp [g]
    rw [integral_const_mul]
    ring
  have hpt_sum : ∀ θ : Fin d → ℝ,
      (∑' z : Fin d → ℤ, g z θ) =
        lam * (Real.cos (latticeInner x θ) / (lam - fourierSymbol A θ)) -
          Real.cos (latticeInner x θ) := by
    intro θ
    have hpull : (∑' z : Fin d → ℤ, g z θ) =
        (∑' z : Fin d → ℤ, reducedRate A z * Real.cos (latticeInner (x + z) θ)) /
          (lam - fourierSymbol A θ) := by
      simp only [g, div_eq_mul_inv, ← mul_assoc, tsum_mul_right]
    rw [hpull, ← fourierSymbol_mul_cos_eq_tsum_add hA x θ]
    have hne : lam - fourierSymbol A θ ≠ 0 := (hdenom_pos θ).ne'
    field_simp [hne]
    ring
  have hint1 : IntegrableOn
      (fun θ : Fin d → ℝ ↦ lam * (Real.cos (latticeInner x θ) / (lam - fourierSymbol A θ)))
      (fourierCube d) := by
    refine ContinuousOn.integrableOn_compact (isCompact_fourierCube d) (Continuous.continuousOn ?_)
    exact continuous_const.mul ((Real.continuous_cos.comp
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))).mul
        hcont_inv)
  have hint2 : IntegrableOn (fun θ : Fin d → ℝ ↦ Real.cos (latticeInner x θ)) (fourierCube d) :=
    (Real.continuous_cos.comp
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)))
      |>.continuousOn.integrableOn_compact (isCompact_fourierCube d)
  simp only [greenFunctionVec_apply]
  rw [htsum_eq]
  simp_rw [hpt_sum]
  rw [cubeAvg_sub hint1 hint2, cubeAvg_const_mul, ← greenFunction_def, cubeAvg_cos_latticeInner]

/-- Exact spectral equivalence on `ℓ²(ℤ^d)`: for `λ > 0` and `β > 0`, `λ` is an eigenvalue of
`ℋ_β = 𝒜_d + β 𝒱_0` if and only if `G_λ(d, 0) = β⁻¹`. -/
theorem isEigenvalue_evolutionOp_iff_greenFunctionZero_eq {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    (∃ u : lp (fun _ : Fin d → ℤ ↦ ℝ) 2, u ≠ 0 ∧ evolutionOp 2 A β u = lam • u) ↔
      greenFunctionZero A lam = β⁻¹ := by
  classical
  constructor
  · rintro ⟨u, hu_ne, heig⟩
    have hres_u : lam • u - walkOp 2 A u =
        (β * u 0) • lp.single (E := fun _ : Fin d → ℤ ↦ ℝ) 2 (0 : Fin d → ℤ) (1 : ℝ) := by
      ext x
      have hx := congrArg (fun w : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 ↦ w x) heig
      rw [evolutionOp_def, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, sourceOp_apply] at hx
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      by_cases hx0 : x = 0
      · subst hx0
        simp only [↓reduceIte, lp.single_apply, Pi.single_eq_same] at hx ⊢
        linarith
      · simp only [hx0, ↓reduceIte, lp.single_apply_ne _ _ _ hx0] at hx ⊢
        linarith
    have hres_G : lam • greenFunctionVec hA hlam - walkOp 2 A (greenFunctionVec hA hlam) =
        lp.single (E := fun _ : Fin d → ℤ ↦ ℝ) 2 (0 : Fin d → ℤ) (1 : ℝ) := by
      rw [walkOp_greenFunctionVec hA hlam]
      abel
    let w : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := u - (β * u 0) • greenFunctionVec hA hlam
    have hw_ker : lam • w - walkOp 2 A w = 0 := by
      simp only [w, smul_sub, map_sub, map_smul, smul_comm lam (β * u 0)]
      calc
        lam • u - (β * u 0) • (lam • greenFunctionVec hA hlam) -
            (walkOp 2 A u - (β * u 0) • walkOp 2 A (greenFunctionVec hA hlam)) =
            (lam • u - walkOp 2 A u) -
              (β * u 0) • (lam • greenFunctionVec hA hlam -
                walkOp 2 A (greenFunctionVec hA hlam)) := by
          rw [smul_sub]
          abel
        _ = 0 := by rw [hres_u, hres_G, sub_self]
    have hw_zero : w = 0 := by
      have hinner_eq : lam * ‖w‖ ^ 2 - ⟪walkOp 2 A w, w⟫_ℝ = 0 := by
        have h1 : ⟪lam • w - walkOp 2 A w, w⟫_ℝ = 0 := by rw [hw_ker, inner_zero_left]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
        exact h1
      have hnonpos : ⟪walkOp 2 A w, w⟫_ℝ ≤ 0 := inner_walkOp_nonpos hA w
      have hnorm_sq : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
    have hu_eq : u = (β * u 0) • greenFunctionVec hA hlam := sub_eq_zero.mp hw_zero
    have hu0_ne : u 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_smul] at hu_eq
      exact hu_ne hu_eq
    have h0 := congrArg (fun v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 ↦ v 0) hu_eq
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, greenFunctionVec_apply,
      greenFunction_zero_eq] at h0
    have hprod : β * greenFunctionZero A lam = 1 := by
      have : (β * greenFunctionZero A lam - 1) * u 0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · linarith
      · exact absurd h2 hu0_ne
    exact eq_inv_of_mul_eq_one_right hprod
  · intro hG
    refine ⟨greenFunctionVec hA hlam, ?_, ?_⟩
    · intro h0
      have hval := congrArg (fun v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 ↦ v 0) h0
      rw [greenFunctionVec_apply, greenFunction_zero_eq, lp.coeFn_zero, Pi.zero_apply] at hval
      linarith [greenFunctionZero_pos hA hlam]
    · ext x
      rw [evolutionOp_def, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        walkOp_greenFunctionVec hA hlam, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, sourceOp_apply]
      have hG0 : greenFunctionVec hA hlam 0 = β⁻¹ := by
        rw [greenFunctionVec_apply, greenFunction_zero_eq, hG]
      rw [hG0, greenFunctionVec_apply]
      by_cases hx : x = 0
      · subst hx
        simp [lp.single_apply, mul_inv_cancel₀ hβ.ne']
      · simp [hx]

end SpectralEquivalence

/-! ### Critical Intensity and Principal Eigenvalue -/

section CriticalIntensity

/-- Critical source intensity `β_c`: `0` if `G_0(d, 0) = ∞`, and `G_0(d, 0)⁻¹` if
`G_0(d, 0) < ∞`. -/
def criticalIntensity {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) : ℝ :=
  if greenFunctionAtZero A = ⊤ then 0 else (greenFunctionAtZero A).toReal⁻¹

/-- Definitional unfolding of `criticalIntensity`. -/
theorem criticalIntensity_def {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) :
    criticalIntensity A =
      if greenFunctionAtZero A = ⊤ then 0 else (greenFunctionAtZero A).toReal⁻¹ := by
  rfl

/-- The critical source intensity `β_c` is nonnegative. -/
theorem criticalIntensity_nonneg {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) :
    0 ≤ criticalIntensity A := by
  rw [criticalIntensity_def]
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr ENNReal.toReal_nonneg

/-- `β_c = 0` if and only if `G_0(d, 0) = ∞` (recurrence). -/
theorem criticalIntensity_eq_zero_iff {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    criticalIntensity A = 0 ↔ greenFunctionAtZero A = ⊤ := by
  rw [criticalIntensity_def]
  split_ifs with htop
  · simp [htop]
  · refine ⟨fun h ↦ absurd h ?_, fun h ↦ absurd h htop⟩
    have hpos : 0 < (greenFunctionAtZero A).toReal := by
      have h1 : ENNReal.ofReal (greenFunctionZero A 1) ≤ greenFunctionAtZero A := by
        rw [greenFunctionAtZero_def]
        exact le_iSup₂_of_le (1 : ℝ) zero_lt_one le_rfl
      have h2 := ENNReal.toReal_mono htop h1
      rw [ENNReal.toReal_ofReal (greenFunctionZero_pos hA zero_lt_one).le] at h2
      exact (greenFunctionZero_pos hA zero_lt_one).trans_le h2
    exact (inv_pos.mpr hpos).ne'

/-- Supercriticality `β_c < β` is equivalent to `β⁻¹ < G_0(d, 0)` in `ℝ≥0∞`. -/
theorem criticalIntensity_lt_iff {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {β : ℝ} (hβ : 0 < β) :
    criticalIntensity A < β ↔ ENNReal.ofReal β⁻¹ < greenFunctionAtZero A := by
  rw [criticalIntensity_def]
  split_ifs with htop
  · simp [htop, hβ]
  · have hpos : 0 < (greenFunctionAtZero A).toReal := by
      have h1 : ENNReal.ofReal (greenFunctionZero A 1) ≤ greenFunctionAtZero A := by
        rw [greenFunctionAtZero_def]
        exact le_iSup₂_of_le (1 : ℝ) zero_lt_one le_rfl
      have h2 := ENNReal.toReal_mono htop h1
      rw [ENNReal.toReal_ofReal (greenFunctionZero_pos hA zero_lt_one).le] at h2
      exact (greenFunctionZero_pos hA zero_lt_one).trans_le h2
    have hofReal : ENNReal.ofReal (greenFunctionAtZero A).toReal = greenFunctionAtZero A :=
      ENNReal.ofReal_toReal htop
    have hrhs : (ENNReal.ofReal β⁻¹ < greenFunctionAtZero A) ↔
        β⁻¹ < (greenFunctionAtZero A).toReal := by
      conv_lhs => rw [← hofReal]
      exact ENNReal.ofReal_lt_ofReal_iff hpos
    rw [hrhs, inv_lt_comm₀ hpos hβ]

/-- Supercriticality `β_c < β` is equivalent to the existence of `λ > 0` with `β⁻¹ < G_λ(d, 0)`. -/
theorem criticalIntensity_lt_iff_exists_greenFunctionZero_gt {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    {β : ℝ} (hβ : 0 < β) :
    criticalIntensity A < β ↔ ∃ lam : ℝ, 0 < lam ∧ β⁻¹ < greenFunctionZero A lam := by
  rw [criticalIntensity_lt_iff hA hβ, greenFunctionAtZero_def, lt_iSup_iff]
  constructor
  · rintro ⟨lam, h⟩
    rw [lt_iSup_iff] at h
    rcases h with ⟨hlam, hlt⟩
    exact ⟨lam, hlam, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (inv_nonneg.mpr hβ.le)).mp hlt⟩
  · rintro ⟨lam, hlam, hlt⟩
    refine ⟨lam, ?_⟩
    rw [lt_iSup_iff]
    exact ⟨hlam, (ENNReal.ofReal_lt_ofReal_iff (greenFunctionZero_pos hA hlam)).mpr hlt⟩

/-- Lower bound `G_λ(d, 0) ≥ (λ + 2 |a_d(0)|)⁻¹` for `λ > 0`. -/
theorem inv_add_two_mul_abs_le_greenFunctionZero {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {lam : ℝ} (hlam : 0 < lam) :
    (lam + 2 * |reducedRate A 0|)⁻¹ ≤ greenFunctionZero A lam := by
  rw [← cubeAvg_const d (lam + 2 * |reducedRate A 0|)⁻¹, greenFunctionZero_def]
  have hint1 : IntegrableOn (fun _ : Fin d → ℝ ↦ (lam + 2 * |reducedRate A 0|)⁻¹) (fourierCube d) :=
    continuousOn_const.integrableOn_compact (isCompact_fourierCube d)
  have hint2 : IntegrableOn (fun θ : Fin d → ℝ ↦ (lam - fourierSymbol A θ)⁻¹) (fourierCube d) :=
    ((continuous_const.sub (continuous_fourierSymbol hA)).inv₀ fun θ ↦ by
      simp only [Pi.sub_apply]
      linarith [fourierSymbol_nonpos hA θ]).continuousOn.integrableOn_compact
      (isCompact_fourierCube d)
  refine cubeAvg_mono hint1 hint2 fun θ _ ↦ ?_
  have hphi := neg_two_mul_abs_le_fourierSymbol hA θ
  have hdenom : 0 < lam - fourierSymbol A θ := by linarith [fourierSymbol_nonpos hA θ]
  exact inv_anti₀ hdenom (by linarith)

/-- Universal upper bound `β_c ≤ 2 |a_d(0)|` on the critical source intensity. -/
theorem criticalIntensity_le_two_mul_abs {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    criticalIntensity A ≤ 2 * |reducedRate A 0| := by
  by_contra! hgt
  have hpos_a : 0 < |reducedRate A 0| := abs_pos.mpr (reducedRate_zero_neg hA).ne
  have hβ_pos : 0 < criticalIntensity A := by linarith
  let ε : ℝ := (criticalIntensity A - 2 * |reducedRate A 0|) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hlt_crit : ε + 2 * |reducedRate A 0| < criticalIntensity A := by dsimp [ε]; linarith
  have hG_ge : (ε + 2 * |reducedRate A 0|)⁻¹ ≤ greenFunctionZero A ε :=
    inv_add_two_mul_abs_le_greenFunctionZero hA hε_pos
  have hG_gt : (criticalIntensity A)⁻¹ < greenFunctionZero A ε :=
    (inv_strictAnti₀ (by positivity) hlt_crit).trans_le hG_ge
  have hcrit_lt : criticalIntensity A < criticalIntensity A :=
    (criticalIntensity_lt_iff_exists_greenFunctionZero_gt hA hβ_pos).mpr ⟨ε, hε_pos, hG_gt⟩
  exact lt_irrefl _ hcrit_lt

/-- Existence and uniqueness of a positive solution `λ > 0` to `G_λ(d, 0) = β⁻¹` holds if and
only if `β > β_c` (supercriticality). -/
theorem existsUnique_greenFunctionZero_eq_inv_iff {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    {β : ℝ} (hβ : 0 < β) :
    (∃! lam : ℝ, 0 < lam ∧ greenFunctionZero A lam = β⁻¹) ↔ criticalIntensity A < β := by
  constructor
  · rintro ⟨lam, ⟨hlam, hG⟩, -⟩
    have hlt_half : greenFunctionZero A lam < greenFunctionZero A (lam / 2) :=
      greenFunctionZero_strictAntiOn hA (half_pos hlam) hlam (half_lt_self hlam)
    rw [hG] at hlt_half
    exact (criticalIntensity_lt_iff_exists_greenFunctionZero_gt hA hβ).mpr
      ⟨lam / 2, half_pos hlam, hlt_half⟩
  · intro hsuper
    obtain ⟨lam₁, hlam₁, hgt⟩ :=
      (criticalIntensity_lt_iff_exists_greenFunctionZero_gt hA hβ).mp hsuper
    have hlt : greenFunctionZero A β < β⁻¹ := greenFunctionZero_lt_inv hA hβ
    have hlam₁_lt_β : lam₁ < β := by
      by_contra! hle
      have hanti := (greenFunctionZero_strictAntiOn hA).antitoneOn hβ hlam₁ hle
      linarith
    have hcont : ContinuousOn (greenFunctionZero A) (Set.Icc lam₁ β) :=
      (continuousOn_greenFunctionZero hA).mono fun x hx ↦ lt_of_lt_of_le hlam₁ hx.1
    have hmem : β⁻¹ ∈ Set.Icc (greenFunctionZero A β) (greenFunctionZero A lam₁) :=
      ⟨hlt.le, hgt.le⟩
    obtain ⟨lam₀, hlam₀_mem, hlam₀_eq⟩ := intermediate_value_Icc' hlam₁_lt_β.le hcont hmem
    have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le hlam₁ hlam₀_mem.1
    refine ⟨lam₀, ⟨hlam₀_pos, hlam₀_eq⟩, ?_⟩
    rintro lam' ⟨hlam'_pos, hlam'_eq⟩
    exact (greenFunctionZero_strictAntiOn hA).injOn hlam'_pos hlam₀_pos
      (hlam'_eq.trans hlam₀_eq.symm)

/-- Existence and uniqueness of a positive eigenvalue of `ℋ_β` in `ℓ²(ℤ^d)` holds if and only
if `β > β_c`. -/
theorem existsUnique_pos_eigenvalue_evolutionOp_iff {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    {β : ℝ} (hβ : 0 < β) :
    (∃! lam : ℝ, 0 < lam ∧
        ∃ u : lp (fun _ : Fin d → ℤ ↦ ℝ) 2, u ≠ 0 ∧ evolutionOp 2 A β u = lam • u) ↔
      criticalIntensity A < β := by
  rw [← existsUnique_greenFunctionZero_eq_inv_iff hA hβ]
  refine existsUnique_congr fun lam ↦ ?_
  by_cases hlam : 0 < lam
  · simp [hlam, isEigenvalue_evolutionOp_iff_greenFunctionZero_eq hA hβ hlam]
  · simp [hlam]

/-- Principal positive eigenvalue `λ_0(d, β)` solving `G_λ(d, 0) = β⁻¹` in the supercritical regime
(and `0` outside it). -/
def principalEigenvalue {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (β : ℝ) : ℝ := by
  classical
  exact if h : ∃ lam : ℝ, 0 < lam ∧ greenFunctionZero A lam = β⁻¹ then Classical.choose h else 0

/-- If `β > β_c`, then `0 < λ_0(d, β)` and `G_{λ_0(d, β)}(d, 0) = β⁻¹`. -/
theorem principalEigenvalue_spec {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {β : ℝ} (hβ : 0 < β) (hsuper : criticalIntensity A < β) :
    0 < principalEigenvalue A β ∧ greenFunctionZero A (principalEigenvalue A β) = β⁻¹ := by
  classical
  have hex : ∃ lam : ℝ, 0 < lam ∧ greenFunctionZero A lam = β⁻¹ :=
    ((existsUnique_greenFunctionZero_eq_inv_iff hA hβ).mpr hsuper).exists
  have heq : principalEigenvalue A β = Classical.choose hex := by
    simp only [principalEigenvalue, hex, ↓reduceDIte]
  rw [heq]
  exact Classical.choose_spec hex

/-- Strict positivity `0 < λ_0(d, β)` in the supercritical regime `β > β_c`. -/
theorem principalEigenvalue_pos {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {β : ℝ} (hβ : 0 < β) (hsuper : criticalIntensity A < β) :
    0 < principalEigenvalue A β :=
  (principalEigenvalue_spec hA hβ hsuper).1

/-- Defining Green's function equation `G_{λ_0(d, β)}(d, 0) = β⁻¹` for `β > β_c`. -/
theorem greenFunctionZero_principalEigenvalue {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {β : ℝ} (hβ : 0 < β) (hsuper : criticalIntensity A < β) :
    greenFunctionZero A (principalEigenvalue A β) = β⁻¹ :=
  (principalEigenvalue_spec hA hβ hsuper).2

/-- Uniqueness characterization: any positive solution `λ > 0` to `G_λ(d, 0) = β⁻¹` equals
`principalEigenvalue A β`. -/
theorem principalEigenvalue_eq_of_greenFunctionZero_eq {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hG : greenFunctionZero A lam = β⁻¹) :
    principalEigenvalue A β = lam := by
  have hsuper : criticalIntensity A < β :=
    (existsUnique_greenFunctionZero_eq_inv_iff hA hβ).mp ⟨lam, ⟨hlam, hG⟩, fun lam' ⟨h1, h2⟩ ↦
      (greenFunctionZero_strictAntiOn hA).injOn h1 hlam (h2.trans hG.symm)⟩
  have hspec := principalEigenvalue_spec hA hβ hsuper
  exact (greenFunctionZero_strictAntiOn hA).injOn hspec.1 hlam (hspec.2.trans hG.symm)

/-- Strict upper bound `λ_0(d, β) < β` for `β > β_c`. -/
theorem principalEigenvalue_lt {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {β : ℝ} (hβ : 0 < β) (hsuper : criticalIntensity A < β) :
    principalEigenvalue A β < β := by
  have hpos := principalEigenvalue_pos hA hβ hsuper
  have hlt := greenFunctionZero_lt_inv hA hpos
  rw [greenFunctionZero_principalEigenvalue hA hβ hsuper] at hlt
  exact (inv_lt_inv₀ hβ hpos).mp hlt

/-- Lower bound `β - 2 |a_d(0)| ≤ λ_0(d, β)` whenever `β > 2 |a_d(0)|`. -/
theorem sub_two_mul_abs_le_principalEigenvalue {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {β : ℝ} (hβ : 2 * |reducedRate A 0| < β) :
    β - 2 * |reducedRate A 0| ≤ principalEigenvalue A β := by
  have hβ_pos : 0 < β := lt_of_le_of_lt (by positivity) hβ
  have hsuper : criticalIntensity A < β := (criticalIntensity_le_two_mul_abs hA).trans_lt hβ
  have hlam_pos : 0 < principalEigenvalue A β := principalEigenvalue_pos hA hβ_pos hsuper
  have hge := inv_add_two_mul_abs_le_greenFunctionZero hA hlam_pos
  rw [greenFunctionZero_principalEigenvalue hA hβ_pos hsuper] at hge
  have hden_pos : 0 < principalEigenvalue A β + 2 * |reducedRate A 0| := by positivity
  have hle : β ≤ principalEigenvalue A β + 2 * |reducedRate A 0| :=
    (inv_le_inv₀ hden_pos hβ_pos).mp hge
  linarith

/-- In the supercritical regime `β > β_c`, `principalEigenvalue A β` is a positive eigenvalue of
`ℋ_β` in `ℓ²(ℤ^d)`. -/
theorem principalEigenvalue_isEigenvalue {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {β : ℝ} (hβ : 0 < β) (hsuper : criticalIntensity A < β) :
    ∃ u : lp (fun _ : Fin d → ℤ ↦ ℝ) 2, u ≠ 0 ∧
      evolutionOp 2 A β u = principalEigenvalue A β • u :=
  (isEigenvalue_evolutionOp_iff_greenFunctionZero_eq hA hβ
    (principalEigenvalue_pos hA hβ hsuper)).mpr
    (greenFunctionZero_principalEigenvalue hA hβ hsuper)

end CriticalIntensity

end Papers.arxiv_2610_27129
