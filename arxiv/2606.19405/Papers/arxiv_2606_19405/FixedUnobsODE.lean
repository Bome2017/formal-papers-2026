module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine Okolie, Johannes Müller, Eno
   Akarawakc, Isaac Ajiboye, "Multi-type branching inference on contact trees with application
   to COVID-19", arXiv:2606.19405 (v1), https://arxiv.org/abs/2606.19405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_19405.Model

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Backward Branching ODEs for Fixed-Degree Unobserved Clade Probabilities

This module formalizes the unobserved-clade backward ODE system `E_i(t)` (`i = 0, ..., k`) for
fixed contact degree `k` from Section 2.1 (`eq:E_fixed`) and Section 2.2 of `arXiv:2606.19405v1`
on `Set.Ici (0 : ℝ)`:
1. `exists_bound_on_Icc` and `forall_le_zero_of_fin_ode_max`: compact interval bounds and a
   maximum principle on `[0, T]` for finite ODE systems, shared with `FixedObsDensityODE`.
2. `IsFixedUnobsSol`, `fixedUnobsSat`, and `fixedUnobsVolterraStep`: differential formulation on
   `Set.Ici (0 : ℝ)`, closed-form saturated solution (`i = k`), and Volterra representation.
3. Global existence for arbitrary `k : ℕ` (`exists_isFixedUnobsSol`) via `ODE.globalSolution` from
   `TauCeti.Analysis.ODE.GlobalSolution`, uniqueness (`eq_of_isFixedUnobsSol`), `[0, 1]` bounds,
   and index monotonicity (`IsFixedUnobsSol.mono_deg_idx`: `E_i(t) ≤ E_{i+1}(t)` for `i < k`).
4. Canonical solution `fixedUnobs` and its API, plus the explicit `k = 0` witness.

All proofs rely only on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_19405

open MeasureTheory Set Filter
open scoped NNReal Topology

/-! ### Calculus and Maximum-Principle Helpers -/

private theorem hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun u => Real.exp (c * u)) (c * Real.exp (c * t)) t := by
  have h : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  convert h using 1; ring

private theorem Icc_mem_nhdsWithin_Ici {a b t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds ht)) fun _ hs => ⟨hs.1, hs.2.le⟩

private theorem infRate_le_mul (θ : BranchingParams) (k i : ℕ) :
    θ.infRate k i ≤ (k : ℝ) * θ.β := by
  rw [BranchingParams.infRate_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k i)) θ.β_nonneg

private theorem exitRate_le_add (θ : BranchingParams) (k i : ℕ) :
    θ.exitRate k i ≤ θ.γ + (k : ℝ) * θ.β := by
  rw [BranchingParams.exitRate_def]; gcongr; exact infRate_le_mul θ k i

/-- Uniform bound on `|E i t|` for `i ≤ k` and `t ∈ Icc a b`. -/
theorem exists_bound_on_Icc {k : ℕ} {a b : ℝ} (hab : a ≤ b) {E : ℕ → ℝ → ℝ}
    (hcont : ∀ i ≤ k, ContinuousOn (E i) (Icc a b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ k, ∀ t ∈ Icc a b, |E i t| ≤ B := by
  induction k with
  | zero =>
    obtain ⟨t₀, -, ht_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ (hcont 0 le_rfl).norm
    refine ⟨max 0 |E 0 t₀|, le_max_left _ _, fun i hi t ht => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    exact le_trans (ht_max ht) (le_max_right _ _)
  | succ k ih =>
    obtain ⟨B₁, hB₁_nn, hB₁⟩ := ih fun i hi => hcont i (Nat.le_succ_of_le hi)
    obtain ⟨t₁, -, ht_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ (hcont (k + 1) le_rfl).norm
    refine ⟨max B₁ |E (k + 1) t₁|, le_trans hB₁_nn (le_max_left _ _), fun i hi t ht => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact le_trans (hB₁ i (Nat.lt_succ_iff.mp hlt) t ht) (le_max_left _ _)
    · exact le_trans (ht_max ht) (le_max_right _ _)

/-- Maximum principle on `[0, T]` for finite systems: if each `f i` is continuous on `[0, T]`,
satisfies `f i 0 ≤ 0`, has derivative `f' i t` on `(0, T]`, and satisfies `f' i t < 0` whenever
`t ∈ (0, T]`, `0 < f i t`, and `f i t` is maximal among `{f j t | j : ι}`, then `f i t ≤ 0` for
all `i` and `t ∈ [0, T]`. -/
theorem forall_le_zero_of_fin_ode_max {ι : Type*} [Finite ι] [Nonempty ι]
    {T : ℝ} (hT : 0 ≤ T) {f f' : ι → ℝ → ℝ}
    (hcont : ∀ i : ι, ContinuousOn (f i) (Icc 0 T))
    (hderiv : ∀ i : ι, ∀ t ∈ Ioc 0 T, HasDerivAt (f i) (f' i t) t)
    (h0 : ∀ i : ι, f i 0 ≤ 0)
    (hstep : ∀ i : ι, ∀ t ∈ Ioc 0 T,
      0 < f i t → (∀ j : ι, f j t ≤ f i t) → f' i t < 0) :
    ∀ i : ι, ∀ t ∈ Icc 0 T, f i t ≤ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  by_contra! hcontra
  rcases hcontra with ⟨i₁, t₁, ht₁, hpos₁⟩
  let M : ℝ → ℝ := fun t => Finset.univ.sup' Finset.univ_nonempty (fun i : ι => f i t)
  have hM_cont : ContinuousOn M (Icc 0 T) := by
    suffices h : ∀ (S : Finset ι) (hS : S.Nonempty),
        ContinuousOn (fun t => S.sup' hS (fun i => f i t)) (Icc 0 T) from
      h Finset.univ Finset.univ_nonempty
    intro S hS
    induction hS using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hcont a
    | cons a S ha hS ih =>
      have heq : (fun t => (Finset.cons a S ha).sup' ⟨a, Finset.mem_cons_self _ _⟩
          (fun i => f i t)) = fun t => f a t ⊔ S.sup' hS (fun i => f i t) := by
        ext t; exact Finset.sup'_cons hS (fun i => f i t)
      rw [heq]; exact (hcont a).sup ih
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩ hM_cont
  obtain ⟨i₀, -, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : ι => f i t₀)
  have hM_le : M t₁ ≤ M t₀ := ht₀_max ht₁
  have hlt_M : f i₁ t₁ ≤ M t₁ := Finset.le_sup' (fun i : ι => f i t₁) (Finset.mem_univ i₁)
  have hpos₀ : 0 < f i₀ t₀ := by linarith
  have ht₀_ioc : t₀ ∈ Ioc 0 T := by
    refine ⟨lt_of_le_of_ne ht₀_mem.1 (fun h => ?_), ht₀_mem.2⟩
    rw [← h] at hpos₀; linarith [h0 i₀]
  have hmax_i : ∀ j : ι, f j t₀ ≤ f i₀ t₀ := fun j =>
    hi₀_eq ▸ Finset.le_sup' (fun i : ι => f i t₀) (Finset.mem_univ j)
  have hderiv_neg : f' i₀ t₀ < 0 := hstep i₀ t₀ ht₀_ioc hpos₀ hmax_i
  have hlocal_max : IsMaxOn (f i₀) (Icc 0 T) t₀ := fun s hs =>
    le_trans (Finset.le_sup' (fun i : ι => f i s) (Finset.mem_univ i₀))
      (le_trans (ht₀_max hs) hi₀_eq.le)
  have hderiv_nonneg : 0 ≤ f' i₀ t₀ := by
    have ht : Tendsto (slope (f i₀) t₀) (𝓝[<] t₀) (𝓝 (f' i₀ t₀)) :=
      (hderiv i₀ t₀ ht₀_ioc).tendsto_slope.mono_left (nhdsLT_le_nhdsNE t₀)
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀_ioc.1] with s hs
    rw [slope_def_field]
    exact div_nonneg_of_nonpos
      (sub_nonpos.mpr (hlocal_max ⟨hs.1.le, hs.2.le.trans ht₀_ioc.2⟩)) (sub_neg.mpr hs.2).le
  linarith

/-! ### Unobserved Clade Probability `E_i(t)` (`eq:E_fixed`) -/

/-- A family `E : ℕ → ℝ → ℝ` solves the fixed-degree unobserved-clade ODE system
(`eq:E_fixed` in Section 2.1 of `arXiv:2606.19405v1`) on `[0, ∞)` with degree `k` and parameters
`θ` if `E (k + 1) t = 0` on `Ici 0`, `E i 0 = 1` for `i ≤ k`, `E i` is continuous on `Ici 0`, and
for all `i ≤ k` and `t ∈ Ici 0`,
`HasDerivWithinAt (E i) (μ - (γ + (k - i) β) E_i(t) + (k - i) β E_0(t) E_{i+1}(t)) (Ici 0) t`.
-/
def IsFixedUnobsSol (θ : BranchingParams) (k : ℕ) (E : ℕ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), E (k + 1) t = 0) ∧
  (∀ i ≤ k, E i 0 = 1) ∧
  (∀ i ≤ k, ContinuousOn (E i) (Ici 0)) ∧
  (∀ i ≤ k, ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt (E i)
      (θ.μ - θ.exitRate k i * E i t + θ.infRate k i * E 0 t * E (i + 1) t) (Ici 0) t)

/-- Defining equivalence for `IsFixedUnobsSol`. -/
theorem isFixedUnobsSol_def (θ : BranchingParams) (k : ℕ) (E : ℕ → ℝ → ℝ) :
    IsFixedUnobsSol θ k E ↔
      (∀ t ∈ Ici (0 : ℝ), E (k + 1) t = 0) ∧
      (∀ i ≤ k, E i 0 = 1) ∧
      (∀ i ≤ k, ContinuousOn (E i) (Ici 0)) ∧
      (∀ i ≤ k, ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (E i)
          (θ.μ - θ.exitRate k i * E i t + θ.infRate k i * E 0 t * E (i + 1) t) (Ici 0) t) := by
  unfold IsFixedUnobsSol; rfl

namespace IsFixedUnobsSol

/-- Boundary condition `E_{k+1}(t) = 0` for `0 ≤ t`. -/
theorem boundary {θ : BranchingParams} {k : ℕ} {E : ℕ → ℝ → ℝ}
    (hE : IsFixedUnobsSol θ k E) {t : ℝ} (ht : 0 ≤ t) : E (k + 1) t = 0 := hE.1 t ht

/-- Initial condition `E_i(0) = 1` for `i ≤ k`. -/
theorem initial {θ : BranchingParams} {k : ℕ} {E : ℕ → ℝ → ℝ}
    (hE : IsFixedUnobsSol θ k E) {i : ℕ} (hi : i ≤ k) : E i 0 = 1 := hE.2.1 i hi

/-- Continuity of `E_i` on `[0, ∞)` for `i ≤ k + 1`. -/
theorem continuousOn {θ : BranchingParams} {k : ℕ} {E : ℕ → ℝ → ℝ}
    (hE : IsFixedUnobsSol θ k E) {i : ℕ} (hi : i ≤ k + 1) : ContinuousOn (E i) (Ici 0) := by
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · exact hE.2.2.1 i (Nat.lt_succ_iff.mp hlt)
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun t ht => hE.boundary ht

/-- Right-derivative ODE relation within `[0, ∞)` for `i ≤ k` and `0 ≤ t`. -/
theorem hasDerivWithinAt {θ : BranchingParams} {k : ℕ} {E : ℕ → ℝ → ℝ}
    (hE : IsFixedUnobsSol θ k E) {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (E i)
      (θ.μ - θ.exitRate k i * E i t + θ.infRate k i * E 0 t * E (i + 1) t) (Ici 0) t :=
  hE.2.2.2 i hi t ht

/-- Two-sided derivative ODE relation at interior times `0 < t` for `i ≤ k`. -/
theorem hasDerivAt {θ : BranchingParams} {k : ℕ} {E : ℕ → ℝ → ℝ}
    (hE : IsFixedUnobsSol θ k E) {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (E i)
      (θ.μ - θ.exitRate k i * E i t + θ.infRate k i * E 0 t * E (i + 1) t) t :=
  (hE.hasDerivWithinAt hi ht.le).hasDerivAt (Ici_mem_nhds ht)

end IsFixedUnobsSol

/-- Closed-form saturated unobserved probability `E_k(t) = μ / γ + (σ / γ) * exp(-γ * t)`
for an individual with no remaining susceptible contacts (`i = k`, Section 2.1 of
`arXiv:2606.19405v1`). -/
def fixedUnobsSat (θ : BranchingParams) (t : ℝ) : ℝ :=
  θ.μ / θ.γ + (θ.σ / θ.γ) * Real.exp (-θ.γ * t)

/-- Defining equality for `fixedUnobsSat`. -/
theorem fixedUnobsSat_def (θ : BranchingParams) (t : ℝ) :
    fixedUnobsSat θ t = θ.μ / θ.γ + (θ.σ / θ.γ) * Real.exp (-θ.γ * t) := by
  unfold fixedUnobsSat; rfl

/-- Initial value `fixedUnobsSat θ 0 = 1`. -/
@[simp]
theorem fixedUnobsSat_zero (θ : BranchingParams) : fixedUnobsSat θ 0 = 1 := by
  rw [fixedUnobsSat_def]; simp only [mul_zero, Real.exp_zero, mul_one]
  rw [← add_div, BranchingParams.γ_def]; exact div_self θ.gamma_pos.ne'

/-- Derivative of the saturated unobserved probability `fixedUnobsSat θ`. -/
theorem hasDerivAt_fixedUnobsSat (θ : BranchingParams) (t : ℝ) :
    HasDerivAt (fixedUnobsSat θ) (θ.μ - θ.γ * fixedUnobsSat θ t) t := by
  rw [show fixedUnobsSat θ = fun s => θ.μ / θ.γ + (θ.σ / θ.γ) * Real.exp (-θ.γ * s) from
    funext (fixedUnobsSat_def θ)]
  convert ((hasDerivAt_exp_mul (-θ.γ) t).const_mul (θ.σ / θ.γ)).const_add (θ.μ / θ.γ) using 1
  have hγ : θ.γ ≠ 0 := θ.γ_ne_zero
  rw [show θ.μ - θ.γ * (θ.μ / θ.γ + θ.σ / θ.γ * Real.exp (-θ.γ * t)) =
      θ.μ - θ.γ * (θ.μ / θ.γ) - (θ.γ * (θ.σ / θ.γ)) * Real.exp (-θ.γ * t) by ring,
    mul_div_cancel₀ _ hγ, mul_div_cancel₀ _ hγ, sub_self, zero_sub,
    show θ.σ / θ.γ * (-θ.γ * Real.exp (-θ.γ * t)) =
      -(θ.γ * (θ.σ / θ.γ)) * Real.exp (-θ.γ * t) by ring, mul_div_cancel₀ _ hγ]; ring

/-- Non-negativity of `fixedUnobsSat θ t`. -/
theorem fixedUnobsSat_nonneg (θ : BranchingParams) (t : ℝ) : 0 ≤ fixedUnobsSat θ t := by
  rw [fixedUnobsSat_def]
  exact add_nonneg (div_nonneg θ.μ_nonneg θ.γ_pos.le)
    (mul_nonneg (div_nonneg θ.σ_nonneg θ.γ_pos.le) (Real.exp_nonneg _))

/-- Upper bound `fixedUnobsSat θ t ≤ 1` for `0 ≤ t`. -/
theorem fixedUnobsSat_le_one (θ : BranchingParams) {t : ℝ} (ht : 0 ≤ t) :
    fixedUnobsSat θ t ≤ 1 := by
  rw [fixedUnobsSat_def]
  have hexp : Real.exp (-θ.γ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr θ.γ_pos.le) ht)
  calc θ.μ / θ.γ + (θ.σ / θ.γ) * Real.exp (-θ.γ * t)
      ≤ θ.μ / θ.γ + (θ.σ / θ.γ) * 1 := by gcongr; exact div_nonneg θ.σ_nonneg θ.γ_pos.le
    _ = 1 := by rw [mul_one, ← add_div, BranchingParams.γ_def]; exact div_self θ.gamma_pos.ne'

/-- Any solution `E` to `IsFixedUnobsSol θ k E` agrees with `fixedUnobsSat θ` at `i = k` for
`0 ≤ t`. -/
theorem IsFixedUnobsSol.eq_fixedUnobsSat {θ : BranchingParams} {k : ℕ} {E : ℕ → ℝ → ℝ}
    (hE : IsFixedUnobsSol θ k E) {t : ℝ} (ht : 0 ≤ t) : E k t = fixedUnobsSat θ t := by
  let g : ℝ → ℝ := fun s => Real.exp (θ.γ * s) * (E k s - fixedUnobsSat θ s)
  have hsat_cont : Continuous (fixedUnobsSat θ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
      (θ.σ / θ.γ)).const_add (θ.μ / θ.γ) |>.congr fun s => (fixedUnobsSat_def θ s).symm
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((hE.continuousOn (Nat.le_succ k)).mono Icc_subset_Ici_self |>.sub hsat_cont.continuousOn)
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs => by
    have hEk : HasDerivAt (E k) (θ.μ - θ.γ * E k s) s := by
      simpa [BranchingParams.exitRate_self, BranchingParams.infRate_self] using
        hE.hasDerivAt le_rfl hs.1
    convert (hasDerivAt_exp_mul θ.γ s).mul (hEk.sub (hasDerivAt_fixedUnobsSat θ s)) using 1
    simp only [Pi.sub_apply]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv
    (continuous_const.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_zero] at hftc
  have hg0 : g 0 = 0 := by simp [g, hE.initial le_rfl]
  have hgt : g t = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hgt).resolve_left (Real.exp_ne_zero _))

/-- Volterra variation-of-constants operator for `E_i(t)` given `E_0` and `E_{i+1}`
(Section 2.1 of `arXiv:2606.19405v1`). -/
def fixedUnobsVolterraStep (θ : BranchingParams) (k i : ℕ)
    (E0 Eip1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ.μ / θ.exitRate k i +
    ((θ.σ + θ.infRate k i) / θ.exitRate k i) * Real.exp (-θ.exitRate k i * t) +
    ∫ a in (0 : ℝ)..t,
      θ.infRate k i * Real.exp (-θ.exitRate k i * (t - a)) * (E0 a * Eip1 a)

/-- Defining equality for `fixedUnobsVolterraStep`. -/
theorem fixedUnobsVolterraStep_def (θ : BranchingParams) (k i : ℕ)
    (E0 Eip1 : ℝ → ℝ) (t : ℝ) :
    fixedUnobsVolterraStep θ k i E0 Eip1 t =
      θ.μ / θ.exitRate k i +
        ((θ.σ + θ.infRate k i) / θ.exitRate k i) * Real.exp (-θ.exitRate k i * t) +
        ∫ a in (0 : ℝ)..t,
          θ.infRate k i * Real.exp (-θ.exitRate k i * (t - a)) * (E0 a * Eip1 a) := by
  unfold fixedUnobsVolterraStep; rfl

/-- Initial value `fixedUnobsVolterraStep θ k i E0 Eip1 0 = 1`. -/
@[simp]
theorem fixedUnobsVolterraStep_zero (θ : BranchingParams) (k i : ℕ) (E0 Eip1 : ℝ → ℝ) :
    fixedUnobsVolterraStep θ k i E0 Eip1 0 = 1 := by
  rw [fixedUnobsVolterraStep_def]
  simp only [intervalIntegral.integral_same, add_zero, mul_zero, Real.exp_zero, mul_one]
  rw [← add_div, ← add_assoc, ← BranchingParams.γ_def, ← BranchingParams.exitRate_def]
  exact div_self (θ.exitRate_ne_zero k i)

/-- Within-`[0, ∞)` derivative of the Volterra operator `fixedUnobsVolterraStep`. -/
theorem hasDerivWithinAt_fixedUnobsVolterraStep (θ : BranchingParams) (k i : ℕ)
    {E0 Eip1 : ℝ → ℝ} (hE0 : ContinuousOn E0 (Ici 0)) (hEip1 : ContinuousOn Eip1 (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fixedUnobsVolterraStep θ k i E0 Eip1)
      (θ.μ - θ.exitRate k i * fixedUnobsVolterraStep θ k i E0 Eip1 t +
        θ.infRate k i * E0 t * Eip1 t) (Ici 0) t := by
  let c := θ.exitRate k i; let r := θ.infRate k i
  let g : ℝ → ℝ := fun a => Real.exp (c * a) * (E0 a * Eip1 a)
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hE0.mul hEip1)
  let F : ℝ → ℝ := fun u => θ.μ / c + ((θ.σ + r) / c) * Real.exp (-c * u) +
    (r * Real.exp (-c * u)) * ∫ a in (0 : ℝ)..u, g a
  have hrew : fixedUnobsVolterraStep θ k i E0 Eip1 = F := by
    ext u; rw [fixedUnobsVolterraStep_def]; dsimp only [F]; congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun a _ => ?_
    dsimp only [g, c, r]
    rw [show -θ.exitRate k i * (u - a) = -θ.exitRate k i * u + θ.exitRate k i * a by ring,
      Real.exp_add]; ring
  rw [hrew]
  let T : ℝ := t + 1
  have ht_mem : t ∈ Icc 0 T := ⟨ht, by linarith⟩
  have : Fact (t ∈ Icc 0 T) := ⟨ht_mem⟩
  have hH : HasDerivWithinAt (fun u => ∫ a in (0 : ℝ)..u, g a) (g t) (Ici 0) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right
      ((hg_cont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hg_cont.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hg_cont.mono Icc_subset_Ici_self) t ht_mem)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici (a := 0) (b := T) (by linarith))
  have hexp : HasDerivWithinAt (fun u => Real.exp (-c * u)) (-c * Real.exp (-c * t)) (Ici 0) t :=
    (hasDerivAt_exp_mul (-c) t).hasDerivWithinAt
  convert ((hexp.const_mul ((θ.σ + r) / c)).const_add (θ.μ / c)).add
    ((hexp.const_mul r).mul hH) using 1
  have hc : c ≠ 0 := θ.exitRate_ne_zero k i
  have hce : c = θ.μ + θ.σ + r := by
    dsimp only [c, r]; rw [BranchingParams.exitRate_def, BranchingParams.γ_def]
  have hexp_cancel : Real.exp (-c * t) * Real.exp (c * t) = 1 := by rw [← Real.exp_add]; simp
  have hmul_div : c * ((θ.σ + r) / c) = θ.σ + r := mul_div_cancel₀ _ hc
  have hmul_μ : c * (θ.μ / c) = θ.μ := mul_div_cancel₀ _ hc
  have hlin : (θ.σ + r) / c * (-c * Real.exp (-c * t)) =
      θ.μ - c * (θ.μ / c + (θ.σ + r) / c * Real.exp (-c * t)) := by
    rw [show (θ.σ + r) / c * (-c * Real.exp (-c * t)) =
        -(c * ((θ.σ + r) / c)) * Real.exp (-c * t) by ring, hmul_div,
      show θ.μ - c * (θ.μ / c + (θ.σ + r) / c * Real.exp (-c * t)) =
        θ.μ - c * (θ.μ / c) - c * ((θ.σ + r) / c) * Real.exp (-c * t) by ring,
      hmul_μ, hmul_div, sub_self, zero_sub]; ring
  dsimp only [F]
  rw [show θ.μ - θ.exitRate k i * (θ.μ / c + (θ.σ + r) / c * Real.exp (-c * t) +
      r * Real.exp (-c * t) * ∫ a in (0 : ℝ)..t, g a) + θ.infRate k i * E0 t * Eip1 t =
    (θ.μ - c * (θ.μ / c + (θ.σ + r) / c * Real.exp (-c * t))) +
      (r * (-c * Real.exp (-c * t)) * (∫ a in (0 : ℝ)..t, g a) +
        r * (Real.exp (-c * t) * Real.exp (c * t)) * (E0 t * Eip1 t)) by
    dsimp only [c, r]; rw [hexp_cancel]; ring, ← hlin]
  dsimp only [g]; ring

/-- Every solution `E` of `IsFixedUnobsSol θ k E` satisfies the Volterra integral identity
for all `i ≤ k` and `0 ≤ t`. -/
theorem IsFixedUnobsSol.eq_fixedUnobsVolterraStep {θ : BranchingParams} {k : ℕ}
    {E : ℕ → ℝ → ℝ} (hE : IsFixedUnobsSol θ k E) {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    E i t = fixedUnobsVolterraStep θ k i (E 0) (E (i + 1)) t := by
  let c := θ.exitRate k i; let r := θ.infRate k i
  let F : ℝ → ℝ := fun a => Real.exp (c * a) * E i a
  let g1 : ℝ → ℝ := fun a => Real.exp (c * a) * θ.μ
  let g2 : ℝ → ℝ := fun a => Real.exp (c * a) * (r * (E 0 a * E (i + 1) a))
  have hg1_int : IntervalIntegrable g1 volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 t
  have hg2_int : IntervalIntegrable g2 volume 0 t :=
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (continuousOn_const.mul ((hE.continuousOn (Nat.zero_le (k + 1))).mul
        (hE.continuousOn (Nat.succ_le_succ hi))))).mono
      (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hftc : ∫ a in (0 : ℝ)..t, (g1 a + g2 a) = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((hE.continuousOn (Nat.le_succ_of_le hi)).mono Icc_subset_Ici_self))
      (fun a ha => by
        convert (hasDerivAt_exp_mul c a).mul (hE.hasDerivAt hi ha.1) using 1
        dsimp only [g1, g2, c, r]; ring) (hg1_int.add hg2_int)
  have hint_exp : ∫ a in (0 : ℝ)..t, g1 a = (θ.μ / c) * (Real.exp (c * t) - 1) := by
    have hG : ∀ a : ℝ, HasDerivAt (fun u => (θ.μ / c) * Real.exp (c * u)) (g1 a) a := fun a => by
      convert (hasDerivAt_exp_mul c a).const_mul (θ.μ / c) using 1
      dsimp only [g1]; rw [← mul_assoc, div_mul_cancel₀ _ (θ.exitRate_ne_zero k i), mul_comm]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hG a) hg1_int]; simp [mul_sub]
  have hint_split : ∫ a in (0 : ℝ)..t, (g1 a + g2 a) =
      (∫ a in (0 : ℝ)..t, g1 a) + ∫ a in (0 : ℝ)..t, g2 a :=
    intervalIntegral.integral_add hg1_int hg2_int
  have hF0 : F 0 = 1 := by simp [F, hE.initial hi]
  have hrel : Real.exp (c * t) * E i t =
      1 + (θ.μ / c) * (Real.exp (c * t) - 1) + ∫ a in (0 : ℝ)..t, g2 a := by
    linarith [hftc, hF0, hint_exp, hint_split]
  have hmul := congrArg (fun x => Real.exp (-c * t) * x) hrel
  rw [show Real.exp (-c * t) * (Real.exp (c * t) * E i t) = E i t by
    rw [← mul_assoc, ← Real.exp_add]; simp] at hmul
  rw [hmul, fixedUnobsVolterraStep_def]
  have hc : c ≠ 0 := θ.exitRate_ne_zero k i
  have hce : c = θ.μ + θ.σ + r := by
    dsimp only [c, r]; rw [BranchingParams.exitRate_def, BranchingParams.γ_def]
  have hexp_prod : Real.exp (-c * t) * Real.exp (c * t) = 1 := by rw [← Real.exp_add]; simp
  have hone_sub : 1 - θ.μ / c = (θ.σ + r) / c := by
    rw [← div_self hc, ← sub_div, hce]; congr 1; ring
  have hlin : Real.exp (-c * t) * (1 + θ.μ / c * (Real.exp (c * t) - 1)) =
      θ.μ / c + (θ.σ + r) / c * Real.exp (-c * t) := by
    rw [show Real.exp (-c * t) * (1 + θ.μ / c * (Real.exp (c * t) - 1)) =
        (θ.μ / c) * (Real.exp (-c * t) * Real.exp (c * t)) +
          (1 - θ.μ / c) * Real.exp (-c * t) by ring, hexp_prod, mul_one, hone_sub]
  rw [mul_add, hlin, ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun a _ => ?_
  dsimp only [g2]; rw [show -c * (t - a) = -c * t + c * a by ring, Real.exp_add]; ring

/-! ### Global Existence, Uniqueness, `[0, 1]` Bounds, and Index Monotonicity -/

private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _
private theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_left _ _)

private theorem abs_clamp01_sub_le (x y : ℝ) : |clamp01 x - clamp01 y| ≤ |x - y| := by
  have hle : ∀ a b : ℝ, clamp01 a - clamp01 b ≤ |a - b| := fun a b => by
    refine sub_le_iff_le_add.mpr (max_le (add_nonneg (abs_nonneg _) (clamp01_nonneg b)) ?_)
    rcases le_total b 1 with hb | hb
    · have hmin : min 1 b = b := min_eq_right hb
      have hcb : min 1 b ≤ clamp01 b := by rw [clamp01]; exact le_max_right 0 (min 1 b)
      linarith [min_le_right 1 a, le_abs_self (a - b)]
    · have hcb : clamp01 b = 1 := by rw [clamp01, min_eq_left hb, max_eq_right zero_le_one]
      linarith [min_le_left 1 a, abs_nonneg (a - b)]
  exact abs_le.mpr ⟨by linarith [hle y x, abs_sub_comm x y], hle x y⟩

private theorem abs_clamp01_mul_sub_le (a₁ b₁ a₂ b₂ : ℝ) :
    |clamp01 a₁ * clamp01 b₁ - clamp01 a₂ * clamp01 b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have h1 : |clamp01 b₁| ≤ 1 := abs_le.mpr ⟨by linarith [clamp01_nonneg b₁], clamp01_le_one b₁⟩
  have h2 : |clamp01 a₂| ≤ 1 := abs_le.mpr ⟨by linarith [clamp01_nonneg a₂], clamp01_le_one a₂⟩
  rw [show clamp01 a₁ * clamp01 b₁ - clamp01 a₂ * clamp01 b₂ =
    (clamp01 a₁ - clamp01 a₂) * clamp01 b₁ + clamp01 a₂ * (clamp01 b₁ - clamp01 b₂) by ring]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (abs_clamp01_sub_le a₁ a₂) h1 (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul h2 (abs_clamp01_sub_le b₁ b₂) (abs_nonneg _) zero_le_one) |>.trans_eq (by ring)

private theorem exists_isFixedUnobsSol_bounded (θ : BranchingParams) (k : ℕ) :
    ∃ E : ℕ → ℝ → ℝ, IsFixedUnobsSol θ k E ∧
      (∀ i ≤ k, ∀ t ≥ 0, 0 ≤ E i t ∧ E i t ≤ 1) := by
  let v : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun x i =>
    if h : i.1 < k then
      θ.μ - θ.exitRate k i.1 * clamp01 (x i) +
        θ.infRate k i.1 * clamp01 (x ⟨0, Nat.zero_lt_succ k⟩) *
          clamp01 (x ⟨i.1 + 1, Nat.succ_lt_succ h⟩)
    else θ.μ - θ.exitRate k k * clamp01 (x i)
  let K : ℝ≥0 := ⟨θ.γ + 3 * ((k : ℝ) * θ.β),
    add_nonneg θ.γ_pos.le (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg k) θ.β_nonneg))⟩
  have hv : LipschitzWith K v := by
    refine LipschitzWith.of_dist_le_mul fun u w => ?_
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg dist_nonneg)).mpr fun i => ?_
    have hcomp : ∀ j : Fin (k + 1), |u j - w j| ≤ dist u w := fun j => by
      simpa [Real.dist_eq] using dist_le_pi_dist u w j
    have hK : (K : ℝ) = θ.γ + 3 * ((k : ℝ) * θ.β) := rfl
    have hkβ : 0 ≤ (k : ℝ) * θ.β := mul_nonneg (Nat.cast_nonneg k) θ.β_nonneg
    rw [Pi.sub_apply, Real.norm_eq_abs]; dsimp only [v]; split_ifs with hi
    · set j0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
      set j1 : Fin (k + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
      rw [show (θ.μ - θ.exitRate k i.1 * clamp01 (u i) +
            θ.infRate k i.1 * clamp01 (u j0) * clamp01 (u j1)) -
          (θ.μ - θ.exitRate k i.1 * clamp01 (w i) +
            θ.infRate k i.1 * clamp01 (w j0) * clamp01 (w j1)) =
          -θ.exitRate k i.1 * (clamp01 (u i) - clamp01 (w i)) +
            θ.infRate k i.1 * (clamp01 (u j0) * clamp01 (u j1) -
              clamp01 (w j0) * clamp01 (w j1)) by ring]
      have h1 : |-θ.exitRate k i.1 * (clamp01 (u i) - clamp01 (w i))| ≤
          (θ.γ + (k : ℝ) * θ.β) * dist u w := by
        rw [abs_mul, abs_neg, abs_of_nonneg (θ.exitRate_pos k i.1).le]
        exact mul_le_mul (exitRate_le_add θ k i.1) (le_trans (abs_clamp01_sub_le _ _) (hcomp i))
          (abs_nonneg _) (add_nonneg θ.γ_pos.le hkβ)
      have h2 : |θ.infRate k i.1 * (clamp01 (u j0) * clamp01 (u j1) -
            clamp01 (w j0) * clamp01 (w j1))| ≤ ((k : ℝ) * θ.β) * (2 * dist u w) := by
        rw [abs_mul, abs_of_nonneg (θ.infRate_nonneg k i.1)]
        exact mul_le_mul (infRate_le_mul θ k i.1)
          (le_trans (abs_clamp01_mul_sub_le _ _ _ _) (by linarith [hcomp j0, hcomp j1]))
          (abs_nonneg _) hkβ
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by rw [hK]; ring))
    · rw [show (θ.μ - θ.exitRate k k * clamp01 (u i)) -
          (θ.μ - θ.exitRate k k * clamp01 (w i)) =
          -θ.exitRate k k * (clamp01 (u i) - clamp01 (w i)) by ring,
        abs_mul, abs_neg, BranchingParams.exitRate_self, abs_of_nonneg θ.γ_pos.le]
      have h1 := mul_le_mul_of_nonneg_left (le_trans (abs_clamp01_sub_le _ _) (hcomp i)) θ.γ_pos.le
      nlinarith [dist_nonneg (x := u) (y := w)]
  let sol := ODE.globalSolution v hv (fun _ => 1)
  have hsol_cont : ∀ i : Fin (k + 1), Continuous (fun t => sol t i) := fun i =>
    (continuous_apply i).comp (ODE.continuous_globalSolution_apply v hv (fun _ => 1))
  have hsol_deriv : ∀ i : Fin (k + 1), ∀ t : ℝ, HasDerivAt (fun s => sol s i) (v (sol t) i) t :=
    fun i t => hasDerivAt_pi.mp (ODE.hasDerivAt_globalSolution v hv (fun _ => 1) t) i
  have hsol_nonneg : ∀ {t : ℝ}, 0 ≤ t → ∀ i : Fin (k + 1), 0 ≤ sol t i := by
    intro t ht i
    let f : Fin (k + 1) → ℝ → ℝ := fun j s => -Real.exp (-s) * sol s j
    let f' : Fin (k + 1) → ℝ → ℝ :=
      fun j s => Real.exp (-s) * sol s j + -Real.exp (-s) * v (sol s) j
    have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') ht
      (fun j => ((Real.continuous_exp.comp continuous_neg).neg.continuousOn).mul
        (hsol_cont j).continuousOn)
      (fun j s _ => by
        have hexp : HasDerivAt (fun u : ℝ => -Real.exp (-u)) (Real.exp (-s)) s := by
          convert (hasDerivAt_exp_mul (-1) s).fun_neg using 1 <;> simp
        exact hexp.mul (hsol_deriv j s))
      (fun j => by simp [f, sol, ODE.globalSolution_zero])
      (fun j s _ hpos _ => by
        have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
        have hsol_neg : sol s j < 0 := by dsimp only [f] at hpos; nlinarith
        have hcl0 : clamp01 (sol s j) = 0 := max_eq_left (le_trans (min_le_right _ _) hsol_neg.le)
        have hv_nn : 0 ≤ v (sol s) j := by
          dsimp only [v]; split_ifs with hj <;> simp only [hcl0, mul_zero, sub_zero]
          · exact add_nonneg θ.μ_nonneg (mul_nonneg
              (mul_nonneg (θ.infRate_nonneg k j.1) (clamp01_nonneg _)) (clamp01_nonneg _))
          · exact θ.μ_nonneg
        dsimp only [f']; nlinarith) i t (right_mem_Icc.mpr ht)
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _; dsimp only [f] at hle; nlinarith
  have hsol_le_one : ∀ {t : ℝ}, 0 ≤ t → ∀ i : Fin (k + 1), sol t i ≤ 1 := by
    intro t ht i
    let f : Fin (k + 1) → ℝ → ℝ := fun j s => Real.exp (-s) * (sol s j - 1)
    let f' : Fin (k + 1) → ℝ → ℝ := fun j s =>
      -Real.exp (-s) * (sol s j - 1) + Real.exp (-s) * (v (sol s) j - 0)
    have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') ht
      (fun j => ((Real.continuous_exp.comp continuous_neg).continuousOn).mul
        (((hsol_cont j).sub continuous_const).continuousOn))
      (fun j s _ => by
        have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
          simpa using hasDerivAt_exp_mul (-1) s
        exact hexp.mul ((hsol_deriv j s).sub (hasDerivAt_const s 1)))
      (fun j => by simp [f, sol, ODE.globalSolution_zero])
      (fun j s _ hpos _ => by
        have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
        have hsol_gt : 1 < sol s j := by dsimp only [f] at hpos; nlinarith
        have hcl1 : clamp01 (sol s j) = 1 := by
          rw [clamp01, min_eq_left hsol_gt.le, max_eq_right zero_le_one]
        have hv_np : v (sol s) j ≤ 0 := by
          dsimp only [v]; split_ifs with hj <;> simp only [hcl1, mul_one]
          · have hprod : clamp01 (sol s ⟨0, Nat.zero_lt_succ k⟩) *
                clamp01 (sol s ⟨j.1 + 1, Nat.succ_lt_succ hj⟩) ≤ 1 := by
              nlinarith [clamp01_nonneg (sol s ⟨0, Nat.zero_lt_succ k⟩),
                clamp01_le_one (sol s ⟨0, Nat.zero_lt_succ k⟩),
                clamp01_nonneg (sol s ⟨j.1 + 1, Nat.succ_lt_succ hj⟩),
                clamp01_le_one (sol s ⟨j.1 + 1, Nat.succ_lt_succ hj⟩)]
            have hce : θ.exitRate k j.1 = θ.μ + θ.σ + θ.infRate k j.1 := by
              rw [BranchingParams.exitRate_def, BranchingParams.γ_def]
            have h1 := mul_le_mul_of_nonneg_left hprod (θ.infRate_nonneg k j.1)
            linarith [θ.σ_nonneg]
          · rw [BranchingParams.exitRate_self, BranchingParams.γ_def]; linarith [θ.σ_nonneg]
        dsimp only [f']; nlinarith) i t (right_mem_Icc.mpr ht)
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _; dsimp only [f] at hle; nlinarith
  let E : ℕ → ℝ → ℝ := fun i t => if h : i ≤ k then sol t ⟨i, Nat.lt_succ_of_le h⟩ else 0
  refine ⟨E, ⟨fun t _ => by simp [E], fun i hi => by simp [E, hi, sol, ODE.globalSolution_zero],
    fun i hi => by simpa [E, hi] using (hsol_cont ⟨i, Nat.lt_succ_of_le hi⟩).continuousOn,
    fun i hi t ht => ?_⟩, fun i hi t ht => ?_⟩
  · have hd : HasDerivAt (E i) (v (sol t) ⟨i, Nat.lt_succ_of_le hi⟩) t := by
      have heq : E i = fun s => sol s ⟨i, Nat.lt_succ_of_le hi⟩ := by ext s; simp [E, hi]
      rw [heq]; exact hsol_deriv ⟨i, Nat.lt_succ_of_le hi⟩ t
    have hrhs : v (sol t) ⟨i, Nat.lt_succ_of_le hi⟩ =
        θ.μ - θ.exitRate k i * E i t + θ.infRate k i * E 0 t * E (i + 1) t := by
      have hcl : ∀ j : Fin (k + 1), clamp01 (sol t j) = sol t j := fun j => by
        rw [clamp01, min_eq_right (hsol_le_one ht j), max_eq_right (hsol_nonneg ht j)]
      rcases lt_or_eq_of_le hi with hlt | hik
      · simp only [v, hlt, ↓reduceDIte, hcl, E, hi, Nat.zero_le, Nat.succ_le_of_lt hlt]
      · subst hik
        simp only [v, lt_irrefl i, ↓reduceDIte, hcl, E, le_rfl,
          show ¬ i + 1 ≤ i by omega, BranchingParams.infRate_self, zero_mul, add_zero]
    rw [← hrhs]; exact hd.hasDerivWithinAt
  · simp only [E, hi, ↓reduceDIte]
    exact ⟨hsol_nonneg ht ⟨i, Nat.lt_succ_of_le hi⟩, hsol_le_one ht ⟨i, Nat.lt_succ_of_le hi⟩⟩

/-- Global existence of a solution `E` to `IsFixedUnobsSol θ k E` for arbitrary `k : ℕ`,
constructed via `ODE.globalSolution` from `TauCeti.Analysis.ODE.GlobalSolution` on the
`[0, 1]`-clamped vector field. -/
theorem exists_isFixedUnobsSol (θ : BranchingParams) (k : ℕ) :
    ∃ E : ℕ → ℝ → ℝ, IsFixedUnobsSol θ k E :=
  let ⟨E, hE, _⟩ := exists_isFixedUnobsSol_bounded θ k; ⟨E, hE⟩

/-- Uniqueness of solutions to `IsFixedUnobsSol` on `[0, ∞)` (Proposition `eq:E_fixed`). -/
theorem eq_of_isFixedUnobsSol {θ : BranchingParams} {k : ℕ} {E₁ E₂ : ℕ → ℝ → ℝ}
    (hE₁ : IsFixedUnobsSol θ k E₁) (hE₂ : IsFixedUnobsSol θ k E₂)
    {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    E₁ i t = E₂ i t := by
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_on_Icc ht fun j hj =>
    (hE₁.continuousOn (Nat.le_succ_of_le hj)).mono Icc_subset_Ici_self
  obtain ⟨B₂, _, hB₂⟩ := exists_bound_on_Icc ht fun j hj =>
    (hE₂.continuousOn (Nat.le_succ_of_le hj)).mono Icc_subset_Ici_self
  let B : ℝ := max B₁ B₂
  have hB_nn : 0 ≤ B := le_trans hB₁_nn (le_max_left _ _)
  let A : Bool → ℕ → ℝ → ℝ := fun b => if b then E₁ else E₂
  have hA : ∀ b : Bool, IsFixedUnobsSol θ k (A b) := fun b => by cases b <;> assumption
  have hAB : ∀ b : Bool, ∀ j ≤ k, ∀ s ∈ Icc 0 t, |A b j s| ≤ B := fun b j hj s hs => by
    cases b <;> [exact le_trans (hB₂ j hj s hs) (le_max_right _ _);
      exact le_trans (hB₁ j hj s hs) (le_max_left _ _)]
  let L : ℝ := 2 * ((k : ℝ) * θ.β * B) + 1
  let f : Bool × Fin (k + 1) → ℝ → ℝ :=
    fun p s => Real.exp (-L * s) * (A p.1 p.2.1 s - A (!p.1) p.2.1 s)
  let f' : Bool × Fin (k + 1) → ℝ → ℝ := fun p s =>
    (-L * Real.exp (-L * s)) * (A p.1 p.2.1 s - A (!p.1) p.2.1 s) + Real.exp (-L * s) *
      ((θ.μ - θ.exitRate k p.2.1 * A p.1 p.2.1 s +
          θ.infRate k p.2.1 * A p.1 0 s * A p.1 (p.2.1 + 1) s) -
        (θ.μ - θ.exitRate k p.2.1 * A (!p.1) p.2.1 s +
          θ.infRate k p.2.1 * A (!p.1) 0 s * A (!p.1) (p.2.1 + 1) s))
  have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') ht
    (fun p =>
      let hm : p.2.1 ≤ k + 1 := le_trans (Nat.lt_succ_iff.mp p.2.2) (Nat.le_succ k)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((((hA p.1).continuousOn hm).mono Icc_subset_Ici_self).sub
          (((hA (!p.1)).continuousOn hm).mono Icc_subset_Ici_self)))
    (fun p s hs => by
      convert (hasDerivAt_exp_mul (-L) s).mul
        (((hA p.1).hasDerivAt (Nat.lt_succ_iff.mp p.2.2) hs.1).sub
          ((hA (!p.1)).hasDerivAt (Nat.lt_succ_iff.mp p.2.2) hs.1)) using 1)
    (fun p => by
      have hm : p.2.1 ≤ k := Nat.lt_succ_iff.mp p.2.2
      simp [f, (hA p.1).initial hm, (hA (!p.1)).initial hm])
    (fun p s hs hpos hmax => by
      have hm_le : p.2.1 ≤ k := Nat.lt_succ_iff.mp p.2.2
      set fm := f p s
      have hnonlin : Real.exp (-L * s) * (θ.infRate k p.2.1 *
          (A p.1 0 s * A p.1 (p.2.1 + 1) s - A (!p.1) 0 s * A (!p.1) (p.2.1 + 1) s)) ≤
          (2 * ((k : ℝ) * θ.β * B)) * fm := by
        rcases Nat.eq_or_lt_of_le hm_le with hmk | hmlt
        · simp only [hmk, BranchingParams.infRate_self, zero_mul, mul_zero]
          exact mul_nonneg (mul_nonneg zero_le_two
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) θ.β_nonneg) hB_nn)) hpos.le
        · have habs : ∀ q : Fin (k + 1), |f (p.1, q) s| ≤ fm := fun q => abs_le.mpr
            ⟨by have h := hmax (!p.1, q)
                dsimp only [f] at h ⊢; simp only [Bool.not_not] at h; linarith,
             hmax (p.1, q)⟩
          have hB1 := hAB p.1 (p.2.1 + 1) (Nat.succ_le_of_lt hmlt) s ⟨hs.1.le, hs.2⟩
          have hB2 := hAB (!p.1) 0 (Nat.zero_le k) s ⟨hs.1.le, hs.2⟩
          set d0 := f (p.1, ⟨0, Nat.zero_lt_succ k⟩) s
          set d1 := f (p.1, ⟨p.2.1 + 1, Nat.succ_lt_succ hmlt⟩) s
          have hprod : Real.exp (-L * s) *
              (A p.1 0 s * A p.1 (p.2.1 + 1) s - A (!p.1) 0 s * A (!p.1) (p.2.1 + 1) s) ≤
              2 * B * fm := by
            rw [show Real.exp (-L * s) * (A p.1 0 s * A p.1 (p.2.1 + 1) s -
                A (!p.1) 0 s * A (!p.1) (p.2.1 + 1) s) =
                d0 * A p.1 (p.2.1 + 1) s + A (!p.1) 0 s * d1 by dsimp only [d0, d1, f]; ring]
            refine le_trans (add_le_add (le_abs_self _) (le_abs_self _)) ?_
            rw [abs_mul d0, abs_mul (A (!p.1) 0 s)]
            exact add_le_add
              (mul_le_mul (habs ⟨0, Nat.zero_lt_succ k⟩) hB1 (abs_nonneg _) hpos.le)
              (mul_le_mul hB2 (habs ⟨p.2.1 + 1, Nat.succ_lt_succ hmlt⟩) (abs_nonneg _) hB_nn)
              |>.trans_eq (by ring)
          calc Real.exp (-L * s) * (θ.infRate k p.2.1 *
                (A p.1 0 s * A p.1 (p.2.1 + 1) s - A (!p.1) 0 s * A (!p.1) (p.2.1 + 1) s))
              = θ.infRate k p.2.1 * (Real.exp (-L * s) *
                  (A p.1 0 s * A p.1 (p.2.1 + 1) s - A (!p.1) 0 s * A (!p.1) (p.2.1 + 1) s)) := by
                ring
            _ ≤ θ.infRate k p.2.1 * (2 * B * fm) :=
                mul_le_mul_of_nonneg_left hprod (θ.infRate_nonneg k p.2.1)
            _ = (2 * (θ.infRate k p.2.1 * B)) * fm := by ring
            _ ≤ (2 * ((k : ℝ) * θ.β * B)) * fm := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (infRate_le_mul θ k p.2.1)
                  hB_nn) zero_le_two) hpos.le
      have hexit : 0 < θ.exitRate k p.2.1 := θ.exitRate_pos k p.2.1
      rw [show f' p s = -(θ.exitRate k p.2.1 + L) * fm + Real.exp (-L * s) * (θ.infRate k p.2.1 *
          (A p.1 0 s * A p.1 (p.2.1 + 1) s - A (!p.1) 0 s * A (!p.1) (p.2.1 + 1) s)) by
        dsimp only [f, f', fm]; ring]
      dsimp only [L]; nlinarith)
  have h1 := hle (true, ⟨i, Nat.lt_succ_of_le hi⟩) t (right_mem_Icc.mpr ht)
  have h2 := hle (false, ⟨i, Nat.lt_succ_of_le hi⟩) t (right_mem_Icc.mpr ht)
  dsimp only [f, A] at h1 h2; simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
    Bool.not_false] at h1 h2
  have hexp_pos : 0 < Real.exp (-L * t) := Real.exp_pos _; nlinarith

/-- Every solution `E` of `IsFixedUnobsSol θ k E` satisfies `0 ≤ E i t` for all `i ≤ k` and
`0 ≤ t`. -/
theorem IsFixedUnobsSol.nonneg {θ : BranchingParams} {k : ℕ} {E : ℕ → ℝ → ℝ}
    (hE : IsFixedUnobsSol θ k E) {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ E i t := by
  obtain ⟨E₀, hE₀, hE₀_bnd⟩ := exists_isFixedUnobsSol_bounded θ k
  rw [eq_of_isFixedUnobsSol hE hE₀ hi ht]; exact (hE₀_bnd i hi t ht).1

/-- Every solution `E` of `IsFixedUnobsSol θ k E` satisfies `E i t ≤ 1` for all `i ≤ k` and
`0 ≤ t`. -/
theorem IsFixedUnobsSol.le_one {θ : BranchingParams} {k : ℕ} {E : ℕ → ℝ → ℝ}
    (hE : IsFixedUnobsSol θ k E) {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) : E i t ≤ 1 := by
  obtain ⟨E₀, hE₀, hE₀_bnd⟩ := exists_isFixedUnobsSol_bounded θ k
  rw [eq_of_isFixedUnobsSol hE hE₀ hi ht]; exact (hE₀_bnd i hi t ht).2

/-- Monotonicity in the already-infected contact index: `E_i(t) ≤ E_{i+1}(t)` for `i < k` and
`0 ≤ t` (Section 2.2 of `arXiv:2606.19405v1`). -/
theorem IsFixedUnobsSol.mono_deg_idx {θ : BranchingParams} {k : ℕ} {E : ℕ → ℝ → ℝ}
    (hE : IsFixedUnobsSol θ k E) {i : ℕ} (hi : i < k) {t : ℝ} (ht : 0 ≤ t) :
    E i t ≤ E (i + 1) t := by
  suffices h : ∀ d : ℕ, ∀ m : ℕ, k - m = d → m < k → ∀ s ∈ Icc 0 t, E m s ≤ E (m + 1) s from
    h (k - i) i rfl hi t (right_mem_Icc.mpr ht)
  intro d
  induction d with
  | zero => intro m hm_eq hm_lt; omega
  | succ d ih =>
    intro m hm_eq hm_lt s hs
    have hm_le : m ≤ k := hm_lt.le; have hm1_le : m + 1 ≤ k := Nat.succ_le_of_lt hm_lt
    let f : Unit → ℝ → ℝ := fun _ u => E m u - E (m + 1) u
    let f' : Unit → ℝ → ℝ := fun _ u =>
      (θ.μ - θ.exitRate k m * E m u + θ.infRate k m * E 0 u * E (m + 1) u) -
        (θ.μ - θ.exitRate k (m + 1) * E (m + 1) u + θ.infRate k (m + 1) * E 0 u * E (m + 2) u)
    have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') ht
      (fun _ => ((hE.continuousOn (Nat.le_succ_of_le hm_le)).mono Icc_subset_Ici_self).sub
        ((hE.continuousOn (Nat.le_succ_of_le hm1_le)).mono Icc_subset_Ici_self))
      (fun _ a ha => (hE.hasDerivAt hm_le ha.1).sub (hE.hasDerivAt hm1_le ha.1))
      (fun _ => by simp [f, hE.initial hm_le, hE.initial hm1_le])
      (fun _ a ha hpos _ => by
        have ha_nn : 0 ≤ a := ha.1.le
        have hinf_eq : θ.infRate k m = θ.infRate k (m + 1) + θ.β := by
          rw [BranchingParams.infRate_def, BranchingParams.infRate_def,
            show k - m = (k - (m + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
        have hexit_eq : θ.exitRate k (m + 1) = θ.exitRate k m - θ.β := by
          rw [BranchingParams.exitRate_def, BranchingParams.exitRate_def, hinf_eq]; ring
        rw [show f' () a = -θ.exitRate k m * (E m a - E (m + 1) a) -
            θ.β * E (m + 1) a * (1 - E 0 a) -
            θ.infRate k (m + 1) * E 0 a * (E (m + 2) a - E (m + 1) a) by
          dsimp only [f']; rw [hinf_eq, hexit_eq]; ring]
        have h1 : 0 < θ.exitRate k m * (E m a - E (m + 1) a) := mul_pos (θ.exitRate_pos k m) hpos
        have h2 : 0 ≤ θ.β * E (m + 1) a * (1 - E 0 a) :=
          mul_nonneg (mul_nonneg θ.β_nonneg (hE.nonneg hm1_le ha_nn))
            (sub_nonneg.mpr (hE.le_one (Nat.zero_le k) ha_nn))
        have h3 : 0 ≤ θ.infRate k (m + 1) * E 0 a * (E (m + 2) a - E (m + 1) a) := by
          rcases eq_or_lt_of_le hm1_le with hmk | hmlt
          · simp [hmk]
          · exact mul_nonneg (mul_nonneg (θ.infRate_nonneg k (m + 1))
              (hE.nonneg (Nat.zero_le k) ha_nn))
              (sub_nonneg.mpr (ih (m + 1) (by omega) hmlt a ⟨ha_nn, ha.2⟩))
        linarith) () s hs
    exact sub_nonpos.mp hle

/-! ### Canonical Fixed-Degree Unobserved Solution `fixedUnobs` -/

/-- Canonical global solution `E_i(t)` (`i = 0, ..., k`, `t ≥ 0`) of the fixed-degree
unobserved-clade backward ODE system (`eq:E_fixed`). -/
def fixedUnobs (θ : BranchingParams) (k i : ℕ) (t : ℝ) : ℝ :=
  Classical.choose (exists_isFixedUnobsSol θ k) i t

/-- `fixedUnobs θ k` satisfies `IsFixedUnobsSol θ k`. -/
theorem fixedUnobs_spec (θ : BranchingParams) (k : ℕ) :
    IsFixedUnobsSol θ k (fixedUnobs θ k) := Classical.choose_spec (exists_isFixedUnobsSol θ k)

/-- Any solution `E` to `IsFixedUnobsSol θ k E` agrees with `fixedUnobs θ k` on `[0, ∞)`. -/
theorem fixedUnobs_eq_of_sol {θ : BranchingParams} {k : ℕ} {E : ℕ → ℝ → ℝ}
    (hE : IsFixedUnobsSol θ k E) {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    fixedUnobs θ k i t = E i t := eq_of_isFixedUnobsSol (fixedUnobs_spec θ k) hE hi ht

/-- Boundary condition `fixedUnobs θ k (k + 1) t = 0` for `0 ≤ t`. -/
theorem fixedUnobs_boundary (θ : BranchingParams) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    fixedUnobs θ k (k + 1) t = 0 := (fixedUnobs_spec θ k).boundary ht

/-- Initial condition `fixedUnobs θ k i 0 = 1` for `i ≤ k`. -/
@[simp]
theorem fixedUnobs_zero (θ : BranchingParams) {k i : ℕ} (hi : i ≤ k) :
    fixedUnobs θ k i 0 = 1 := (fixedUnobs_spec θ k).initial hi

/-- Continuity of `fixedUnobs θ k i` on `[0, ∞)` for `i ≤ k + 1`. -/
theorem fixedUnobs_continuousOn (θ : BranchingParams) {k i : ℕ} (hi : i ≤ k + 1) :
    ContinuousOn (fixedUnobs θ k i) (Ici 0) := (fixedUnobs_spec θ k).continuousOn hi

/-- Closed-form saturated identity `fixedUnobs θ k k t = fixedUnobsSat θ t` for `0 ≤ t`. -/
theorem fixedUnobs_sat (θ : BranchingParams) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    fixedUnobs θ k k t = fixedUnobsSat θ t := (fixedUnobs_spec θ k).eq_fixedUnobsSat ht

/-- Non-negativity `0 ≤ fixedUnobs θ k i t` for `i ≤ k` and `0 ≤ t`. -/
theorem fixedUnobs_nonneg (θ : BranchingParams) {k i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ fixedUnobs θ k i t := (fixedUnobs_spec θ k).nonneg hi ht

/-- Upper bound `fixedUnobs θ k i t ≤ 1` for `i ≤ k` and `0 ≤ t`. -/
theorem fixedUnobs_le_one (θ : BranchingParams) {k i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    fixedUnobs θ k i t ≤ 1 := (fixedUnobs_spec θ k).le_one hi ht

/-- Monotonicity `fixedUnobs θ k i t ≤ fixedUnobs θ k (i + 1) t` for `i < k` and `0 ≤ t`. -/
theorem fixedUnobs_mono_idx (θ : BranchingParams) {k i : ℕ} (hi : i < k) {t : ℝ} (ht : 0 ≤ t) :
    fixedUnobs θ k i t ≤ fixedUnobs θ k (i + 1) t := (fixedUnobs_spec θ k).mono_deg_idx hi ht

/-- Volterra integral identity for `fixedUnobs θ k` on `[0, t]`. -/
theorem fixedUnobs_eq_volterraStep (θ : BranchingParams) {k i : ℕ} (hi : i ≤ k)
    {t : ℝ} (ht : 0 ≤ t) :
    fixedUnobs θ k i t =
      fixedUnobsVolterraStep θ k i (fixedUnobs θ k 0) (fixedUnobs θ k (i + 1)) t :=
  (fixedUnobs_spec θ k).eq_fixedUnobsVolterraStep hi ht

/-- Explicit base-degree (`k = 0`) witness: `fixedUnobsSat θ` satisfies `IsFixedUnobsSol θ 0`. -/
theorem isFixedUnobsSol_zero_deg (θ : BranchingParams) :
    IsFixedUnobsSol θ 0 (fun i t => if i = 0 then fixedUnobsSat θ t else 0) := by
  refine ⟨fun t _ => by simp, fun i hi => ?_, fun i hi => ?_, fun i hi t _ => ?_⟩
  · obtain rfl : i = 0 := Nat.le_zero.mp hi; simp
  · obtain rfl : i = 0 := Nat.le_zero.mp hi
    have hcont : Continuous (fixedUnobsSat θ) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        (θ.σ / θ.γ)).const_add (θ.μ / θ.γ) |>.congr fun s => (fixedUnobsSat_def θ s).symm
    simpa using hcont.continuousOn
  · obtain rfl : i = 0 := Nat.le_zero.mp hi
    simpa [BranchingParams.exitRate_self, BranchingParams.infRate_self] using
      (hasDerivAt_fixedUnobsSat θ t).hasDerivWithinAt

end Papers.arxiv_2606_19405
