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
public import Papers.arxiv_2606_19405.FixedUnobsODE

import PaperLib.Analysis.ODE.HilbertAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backward Branching ODEs for Fixed-Degree Observation Probability Densities

This module formalizes the fixed-degree single-tip observation probability density ODE system
`D_j^i(t)` (`i = 0, ..., k`, `t ≥ τ`) from Section 2.1 (`eq:D_fixed`) and Section 2.2 of
`arXiv:2606.19405v1` on `Set.Ici τ`:
1. `typeIndicator`: Kronecker type indicator `χ_i(j) = 1[j = i]`.
2. `IsFixedObsDensitySol`, `fixedObsDensitySat`, and `fixedObsVolterraStep`: differential
   formulation on `Set.Ici τ`, closed-form saturated solution (`i = k`, including vanishing for
   `j ≠ k`), and the Volterra variation-of-constants representation on `[τ, t]`.
3. Uniqueness (`eq_of_isFixedObsDensitySol`) and non-negativity (`IsFixedObsDensitySol.nonneg`,
   `IsFixedObsDensitySol.nonneg_of_isFixedUnobsSol`) on `[τ, ∞)`.
4. Global existence for arbitrary `k, j : ℕ` and `τ ≥ 0` (`exists_isFixedObsDensitySol`) via
   `ODE.existsUnique_isGlobalODESolutionIciOn` from `PaperLib.Analysis.ODE.HilbertAsymptotics`,
   yielding the canonical solution `fixedObsDensity` and its full API.
5. `proof_shifted_volterra_counterexample`: explicit witness showing that the shifted-interval
   Volterra expression written in Section 2.1 (`0` to `t - τ` with unshifted arguments `E_0(c)`
   and `D_j^{i+1}(c)`) differs from the true ODE solution on `[τ, t]` whenever `τ > 0`.

All proofs rely only on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_19405

open MeasureTheory Set Filter
open scoped Topology

/-! ### Calculus Helpers -/

private theorem hasDerivAt_exp_mul' (c t : ℝ) :
    HasDerivAt (fun u => Real.exp (c * u)) (c * Real.exp (c * t)) t := by
  have hd : HasDerivAt (fun u => c * u) c t := by simpa using (hasDerivAt_id t).const_mul c
  convert hd.exp using 1; ring

private theorem hasDerivAt_exp_sub (c τ t : ℝ) :
    HasDerivAt (fun u => Real.exp (c * (u - τ))) (c * Real.exp (c * (t - τ))) t := by
  have hd : HasDerivAt (fun u => c * (u - τ)) c t := by
    simpa using ((hasDerivAt_id t).sub_const τ).const_mul c
  convert hd.exp using 1; ring

private theorem Icc_mem_nhdsWithin_Ici' {a b t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds ht)) fun _ hs => ⟨hs.1, hs.2.le⟩

private theorem infRate_le_mul' (θ : BranchingParams) (k i : ℕ) :
    θ.infRate k i ≤ (k : ℝ) * θ.β := by
  rw [BranchingParams.infRate_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k i)) θ.β_nonneg

private theorem infRate_pair_le {θ : BranchingParams} {k m : ℕ} {B fm r₁ r₂ : ℝ}
    (hB : 0 ≤ B) (hfm : 0 ≤ fm) (hr₁ : r₁ ≤ B * fm) (hr₂ : r₂ ≤ B * fm) :
    θ.infRate k m * (r₁ + r₂) ≤ (2 * ((k : ℝ) * θ.β * B)) * fm := by
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hr₁ hr₂) (θ.infRate_nonneg k m)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (infRate_le_mul' θ k m) hB) zero_le_two) hfm
  linarith

/-! ### Kronecker Type Indicator `χ_i(j)` -/

/-- Kronecker type indicator `χ_i(j) = 1[j = i]` (Section 2.1 of `arXiv:2606.19405v1`). -/
def typeIndicator (i j : ℕ) : ℝ := if j = i then 1 else 0

/-- Defining equality for `typeIndicator`. -/
theorem typeIndicator_def (i j : ℕ) : typeIndicator i j = if j = i then 1 else 0 := by
  unfold typeIndicator; rfl

/-- Evaluation of `typeIndicator` on the diagonal `j = i`. -/
@[simp]
theorem typeIndicator_self (i : ℕ) : typeIndicator i i = 1 := by simp [typeIndicator_def]

/-- Evaluation of `typeIndicator` off the diagonal `j ≠ i`. -/
@[simp]
theorem typeIndicator_of_ne {i j : ℕ} (h : j ≠ i) : typeIndicator i j = 0 := by
  simp [typeIndicator_def, h]

/-- Non-negativity of `typeIndicator`. -/
theorem typeIndicator_nonneg (i j : ℕ) : 0 ≤ typeIndicator i j := by
  rw [typeIndicator_def]; split_ifs <;> norm_num

/-- Upper bound `typeIndicator i j ≤ 1`. -/
theorem typeIndicator_le_one (i j : ℕ) : typeIndicator i j ≤ 1 := by
  rw [typeIndicator_def]; split_ifs <;> norm_num

/-! ### Single-Tip Observation Density `D_j^i(t)` (`eq:D_fixed`) -/

/-- A family `D : ℕ → ℝ → ℝ` solves the fixed-degree single-tip observation density ODE system
(`eq:D_fixed` in Section 2.1 of `arXiv:2606.19405v1`) on `[τ, ∞)` with degree `k`, target tip
type `j`, sampling time `τ`, parameters `θ`, and unobserved probabilities `E` if
`D (k + 1) t = 0` on `Ici τ`, `D i τ = σ * χ_i(j)` for `i ≤ k`, `D i` is continuous on `Ici τ`,
and for all `i ≤ k` and `t ∈ Ici τ`,
`HasDerivWithinAt (D i) (-(γ + (k - i) β) D_j^i(t) + (k - i) β E_0(t) D_j^{i+1}(t) +`
`(k - i) β E_{i+1}(t) D_j^0(t)) (Ici τ) t`.
-/
def IsFixedObsDensitySol (θ : BranchingParams) (k j : ℕ) (τ : ℝ)
    (E D : ℕ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici τ, D (k + 1) t = 0) ∧
  (∀ i ≤ k, D i τ = θ.σ * typeIndicator i j) ∧
  (∀ i ≤ k, ContinuousOn (D i) (Ici τ)) ∧
  (∀ i ≤ k, ∀ t ∈ Ici τ,
    HasDerivWithinAt (D i)
      (-θ.exitRate k i * D i t + θ.infRate k i * E 0 t * D (i + 1) t +
        θ.infRate k i * E (i + 1) t * D 0 t) (Ici τ) t)

/-- Defining equivalence for `IsFixedObsDensitySol`. -/
theorem isFixedObsDensitySol_def (θ : BranchingParams) (k j : ℕ) (τ : ℝ)
    (E D : ℕ → ℝ → ℝ) :
    IsFixedObsDensitySol θ k j τ E D ↔
      (∀ t ∈ Ici τ, D (k + 1) t = 0) ∧
      (∀ i ≤ k, D i τ = θ.σ * typeIndicator i j) ∧
      (∀ i ≤ k, ContinuousOn (D i) (Ici τ)) ∧
      (∀ i ≤ k, ∀ t ∈ Ici τ,
        HasDerivWithinAt (D i)
          (-θ.exitRate k i * D i t + θ.infRate k i * E 0 t * D (i + 1) t +
            θ.infRate k i * E (i + 1) t * D 0 t) (Ici τ) t) := by
  unfold IsFixedObsDensitySol; rfl

namespace IsFixedObsDensitySol

/-- Boundary condition `D_j^{k+1}(t) = 0` for `τ ≤ t`. -/
theorem boundary {θ : BranchingParams} {k j : ℕ} {τ : ℝ} {E D : ℕ → ℝ → ℝ}
    (hD : IsFixedObsDensitySol θ k j τ E D) {t : ℝ} (ht : τ ≤ t) : D (k + 1) t = 0 := hD.1 t ht

/-- Initial condition `D_j^i(τ) = σ * χ_i(j)` for `i ≤ k`. -/
theorem initial {θ : BranchingParams} {k j : ℕ} {τ : ℝ} {E D : ℕ → ℝ → ℝ}
    (hD : IsFixedObsDensitySol θ k j τ E D) {i : ℕ} (hi : i ≤ k) :
    D i τ = θ.σ * typeIndicator i j := hD.2.1 i hi

/-- Continuity of `D_j^i` on `[τ, ∞)` for `i ≤ k + 1`. -/
theorem continuousOn {θ : BranchingParams} {k j : ℕ} {τ : ℝ} {E D : ℕ → ℝ → ℝ}
    (hD : IsFixedObsDensitySol θ k j τ E D) {i : ℕ} (hi : i ≤ k + 1) :
    ContinuousOn (D i) (Ici τ) := by
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · exact hD.2.2.1 i (Nat.lt_succ_iff.mp hlt)
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun t ht => hD.boundary ht

/-- Right-derivative ODE relation within `[τ, ∞)` for `i ≤ k` and `τ ≤ t`. -/
theorem hasDerivWithinAt {θ : BranchingParams} {k j : ℕ} {τ : ℝ} {E D : ℕ → ℝ → ℝ}
    (hD : IsFixedObsDensitySol θ k j τ E D) {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    HasDerivWithinAt (D i)
      (-θ.exitRate k i * D i t + θ.infRate k i * E 0 t * D (i + 1) t +
        θ.infRate k i * E (i + 1) t * D 0 t) (Ici τ) t := hD.2.2.2 i hi t ht

/-- Two-sided derivative ODE relation at interior times `τ < t` for `i ≤ k`. -/
theorem hasDerivAt {θ : BranchingParams} {k j : ℕ} {τ : ℝ} {E D : ℕ → ℝ → ℝ}
    (hD : IsFixedObsDensitySol θ k j τ E D) {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : τ < t) :
    HasDerivAt (D i)
      (-θ.exitRate k i * D i t + θ.infRate k i * E 0 t * D (i + 1) t +
        θ.infRate k i * E (i + 1) t * D 0 t) t :=
  (hD.hasDerivWithinAt hi ht.le).hasDerivAt (Ici_mem_nhds ht)

end IsFixedObsDensitySol

/-- Closed-form saturated observation density `D_j^k(t) = σ * exp(-γ * (t - τ)) * χ_k(j)`
(`i = k`, Section 2.1 of `arXiv:2606.19405v1`). -/
def fixedObsDensitySat (θ : BranchingParams) (k j : ℕ) (τ t : ℝ) : ℝ :=
  θ.σ * Real.exp (-θ.exitRate k k * (t - τ)) * typeIndicator k j

/-- Defining equality for `fixedObsDensitySat`. -/
theorem fixedObsDensitySat_def (θ : BranchingParams) (k j : ℕ) (τ t : ℝ) :
    fixedObsDensitySat θ k j τ t =
      θ.σ * Real.exp (-θ.exitRate k k * (t - τ)) * typeIndicator k j := by
  unfold fixedObsDensitySat; rfl

/-- Initial value `fixedObsDensitySat θ k j τ τ = σ * χ_k(j)`. -/
@[simp]
theorem fixedObsDensitySat_at_tau (θ : BranchingParams) (k j : ℕ) (τ : ℝ) :
    fixedObsDensitySat θ k j τ τ = θ.σ * typeIndicator k j := by simp [fixedObsDensitySat_def]

/-- Saturated density vanishes for `j ≠ k` (Section 2.2 of `arXiv:2606.19405v1`). -/
theorem fixedObsDensitySat_eq_zero_of_ne (θ : BranchingParams) (k : ℕ) {j : ℕ}
    (hj : j ≠ k) (τ t : ℝ) : fixedObsDensitySat θ k j τ t = 0 := by
  simp [fixedObsDensitySat_def, hj]

/-- Non-negativity of `fixedObsDensitySat`. -/
theorem fixedObsDensitySat_nonneg (θ : BranchingParams) (k j : ℕ) (τ t : ℝ) :
    0 ≤ fixedObsDensitySat θ k j τ t := by
  rw [fixedObsDensitySat_def]
  exact mul_nonneg (mul_nonneg θ.σ_nonneg (Real.exp_nonneg _)) (typeIndicator_nonneg k j)

/-- Derivative of `fixedObsDensitySat θ k j τ`. -/
theorem hasDerivAt_fixedObsDensitySat (θ : BranchingParams) (k j : ℕ) (τ t : ℝ) :
    HasDerivAt (fixedObsDensitySat θ k j τ)
      (-θ.exitRate k k * fixedObsDensitySat θ k j τ t) t := by
  rw [show fixedObsDensitySat θ k j τ =
    fun s => θ.σ * Real.exp (-θ.exitRate k k * (s - τ)) * typeIndicator k j from
      funext (fixedObsDensitySat_def θ k j τ)]
  convert ((hasDerivAt_exp_sub (-θ.exitRate k k) τ t).const_mul θ.σ).mul_const
    (typeIndicator k j) using 1; ring

/-- Any solution `D` of `IsFixedObsDensitySol θ k j τ E D` agrees with `fixedObsDensitySat` at
`i = k` for `τ ≤ t`. -/
theorem IsFixedObsDensitySol.eq_fixedObsDensitySat {θ : BranchingParams} {k j : ℕ} {τ : ℝ}
    {E D : ℕ → ℝ → ℝ} (hD : IsFixedObsDensitySol θ k j τ E D) {t : ℝ} (ht : τ ≤ t) :
    D k t = fixedObsDensitySat θ k j τ t := by
  let c := θ.exitRate k k
  let g : ℝ → ℝ := fun s => Real.exp (c * s) * (D k s - fixedObsDensitySat θ k j τ s)
  have hsat_cont : Continuous (fixedObsDensitySat θ k j τ) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_fixedObsDensitySat θ k j τ s).continuousAt
  have hg_cont : ContinuousOn g (Icc τ t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((hD.continuousOn (Nat.le_succ k)).mono Icc_subset_Ici_self |>.sub hsat_cont.continuousOn)
  have hg_deriv : ∀ s ∈ Ioo τ t, HasDerivAt g 0 s := fun s hs => by
    have hDk : HasDerivAt (D k) (-c * D k s) s := by
      simpa [c, BranchingParams.infRate_self] using hD.hasDerivAt le_rfl hs.1
    convert (hasDerivAt_exp_mul' c s).mul (hDk.sub (hasDerivAt_fixedObsDensitySat θ k j τ s))
      using 1
    simp only [Pi.sub_apply]; dsimp only [c]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv
    (continuous_const.intervalIntegrable τ t)
  rw [intervalIntegral.integral_zero] at hftc
  have : g τ = 0 := by simp [g, hD.initial le_rfl]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : g t = 0)).resolve_left (Real.exp_ne_zero _))

/-- Volterra variation-of-constants operator for `D_j^i(t)` on `[τ, t]` given `E_0`, `E_{i+1}`,
`D_j^{i+1}`, and `D_j^0` (Section 2.1 of `arXiv:2606.19405v1`, corrected to integration over
`c ∈ [τ, t]`). -/
def fixedObsVolterraStep (θ : BranchingParams) (k i j : ℕ) (τ : ℝ)
    (E0 Eip1 Dip1 D0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ.σ * Real.exp (-θ.exitRate k i * (t - τ)) * typeIndicator i j +
    ∫ c in τ..t,
      θ.infRate k i * Real.exp (-θ.exitRate k i * (t - c)) * (E0 c * Dip1 c + Eip1 c * D0 c)

/-- Defining equality for `fixedObsVolterraStep`. -/
theorem fixedObsVolterraStep_def (θ : BranchingParams) (k i j : ℕ) (τ : ℝ)
    (E0 Eip1 Dip1 D0 : ℝ → ℝ) (t : ℝ) :
    fixedObsVolterraStep θ k i j τ E0 Eip1 Dip1 D0 t =
      θ.σ * Real.exp (-θ.exitRate k i * (t - τ)) * typeIndicator i j +
        ∫ c in τ..t,
          θ.infRate k i * Real.exp (-θ.exitRate k i * (t - c)) *
            (E0 c * Dip1 c + Eip1 c * D0 c) := by
  unfold fixedObsVolterraStep; rfl

/-- Initial value `fixedObsVolterraStep θ k i j τ E0 Eip1 Dip1 D0 τ = σ * χ_i(j)`. -/
@[simp]
theorem fixedObsVolterraStep_at_tau (θ : BranchingParams) (k i j : ℕ) (τ : ℝ)
    (E0 Eip1 Dip1 D0 : ℝ → ℝ) :
    fixedObsVolterraStep θ k i j τ E0 Eip1 Dip1 D0 τ = θ.σ * typeIndicator i j := by
  simp [fixedObsVolterraStep_def]

/-- Within-`[τ, ∞)` derivative of the Volterra operator `fixedObsVolterraStep`. -/
theorem hasDerivWithinAt_fixedObsVolterraStep (θ : BranchingParams) (k i j : ℕ) (τ : ℝ)
    {E0 Eip1 Dip1 D0 : ℝ → ℝ}
    (hE0 : ContinuousOn E0 (Ici τ)) (hEip1 : ContinuousOn Eip1 (Ici τ))
    (hDip1 : ContinuousOn Dip1 (Ici τ)) (hD0 : ContinuousOn D0 (Ici τ))
    {t : ℝ} (ht : τ ≤ t) :
    HasDerivWithinAt (fixedObsVolterraStep θ k i j τ E0 Eip1 Dip1 D0)
      (-θ.exitRate k i * fixedObsVolterraStep θ k i j τ E0 Eip1 Dip1 D0 t +
        θ.infRate k i * E0 t * Dip1 t + θ.infRate k i * Eip1 t * D0 t) (Ici τ) t := by
  let c₀ := θ.exitRate k i; let r := θ.infRate k i
  let g : ℝ → ℝ := fun c => Real.exp (c₀ * c) * (E0 c * Dip1 c + Eip1 c * D0 c)
  have hg_cont : ContinuousOn g (Ici τ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((hE0.mul hDip1).add (hEip1.mul hD0))
  let F : ℝ → ℝ := fun u => θ.σ * Real.exp (-c₀ * (u - τ)) * typeIndicator i j +
    (r * Real.exp (-c₀ * u)) * ∫ c in τ..u, g c
  have hrew : fixedObsVolterraStep θ k i j τ E0 Eip1 Dip1 D0 = F := by
    ext u; rw [fixedObsVolterraStep_def]; dsimp only [F]; congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun c _ => ?_
    dsimp only [g, c₀, r]
    rw [show -θ.exitRate k i * (u - c) = -θ.exitRate k i * u + θ.exitRate k i * c by ring,
      Real.exp_add]; ring
  rw [hrew]; let T : ℝ := t + 1; have ht_mem : t ∈ Icc τ T := ⟨ht, by linarith⟩
  have : Fact (t ∈ Icc τ T) := ⟨ht_mem⟩
  have hH : HasDerivWithinAt (fun u => ∫ c in τ..u, g c) (g t) (Ici τ) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right
      ((hg_cont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hg_cont.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Icc t)
      ((hg_cont.mono Icc_subset_Ici_self) t ht_mem)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici' (a := τ) (b := T) (by linarith))
  convert ((((hasDerivAt_exp_sub (-c₀) τ t).hasDerivWithinAt).const_mul θ.σ).mul_const
    (typeIndicator i j)).add
    ((((hasDerivAt_exp_mul' (-c₀) t).hasDerivWithinAt).const_mul r).mul hH) using 1
  dsimp only [F, g]
  rw [mul_assoc r (Real.exp (-c₀ * t)) (Real.exp (c₀ * t) * _),
    show ∀ x : ℝ, Real.exp (-c₀ * t) * (Real.exp (c₀ * t) * x) = x from fun x => by
      rw [← mul_assoc, ← Real.exp_add]; simp]
  dsimp only [c₀, r]; ring

/-- Every solution `D` of `IsFixedObsDensitySol θ k j τ E D` satisfies the Volterra integral
identity on `[τ, t]` for all `i ≤ k` and `τ ≤ t`. -/
theorem IsFixedObsDensitySol.eq_fixedObsVolterraStep {θ : BranchingParams} {k j : ℕ} {τ : ℝ}
    {E D : ℕ → ℝ → ℝ} (hD : IsFixedObsDensitySol θ k j τ E D)
    (hE0 : ContinuousOn (E 0) (Ici τ)) {i : ℕ} (hi : i ≤ k)
    (hEip1 : ContinuousOn (E (i + 1)) (Ici τ)) {t : ℝ} (ht : τ ≤ t) :
    D i t = fixedObsVolterraStep θ k i j τ (E 0) (E (i + 1)) (D (i + 1)) (D 0) t := by
  let c₀ := θ.exitRate k i; let r := θ.infRate k i
  let F : ℝ → ℝ := fun c => Real.exp (c₀ * c) * D i c
  let F' : ℝ → ℝ := fun c =>
    Real.exp (c₀ * c) * (r * (E 0 c * D (i + 1) c + E (i + 1) c * D 0 c))
  have hF_cont : ContinuousOn F (Icc τ t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((hD.continuousOn (Nat.le_succ_of_le hi)).mono Icc_subset_Ici_self)
  have hF'_cont : ContinuousOn F' (Ici τ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (continuousOn_const.mul ((hE0.mul (hD.continuousOn (Nat.succ_le_succ hi))).add
        (hEip1.mul (hD.continuousOn (Nat.zero_le (k + 1))))))
  have hftc : ∫ c in τ..t, F' c = F t - F τ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont (fun c hc => by
      convert (hasDerivAt_exp_mul' c₀ c).mul (hD.hasDerivAt hi hc.1) using 1
      dsimp only [F', c₀, r]; ring)
      ((hF'_cont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
  have hrel : Real.exp (c₀ * t) * D i t =
      Real.exp (c₀ * τ) * (θ.σ * typeIndicator i j) + ∫ c in τ..t, F' c := by
    have : F τ = Real.exp (c₀ * τ) * (θ.σ * typeIndicator i j) := by simp [F, hD.initial hi]
    linarith
  have hmul := congrArg (fun x => Real.exp (-c₀ * t) * x) hrel
  rw [show Real.exp (-c₀ * t) * (Real.exp (c₀ * t) * D i t) = D i t by
    rw [← mul_assoc, ← Real.exp_add]; simp] at hmul
  rw [hmul, fixedObsVolterraStep_def, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  · rw [show Real.exp (-c₀ * t) * (Real.exp (c₀ * τ) * (θ.σ * typeIndicator i j)) =
        θ.σ * (Real.exp (-c₀ * t) * Real.exp (c₀ * τ)) * typeIndicator i j by ring,
      ← Real.exp_add]; dsimp only [c₀]; congr 2; ring
  · refine intervalIntegral.integral_congr fun c _ => ?_
    dsimp only [F']; rw [show -c₀ * (t - c) = -c₀ * t + c₀ * c by ring, Real.exp_add]; ring

/-! ### Uniqueness and Non-Negativity on `[τ, ∞)` for `D_j^i(t)` -/

/-- Uniqueness of solutions to `IsFixedObsDensitySol` on `[τ, ∞)` given continuous `E`
(Proposition `eq:D_fixed`). -/
theorem eq_of_isFixedObsDensitySol {θ : BranchingParams} {k j : ℕ} {τ : ℝ}
    {E D₁ D₂ : ℕ → ℝ → ℝ}
    (hE_cont : ∀ m ≤ k + 1, ContinuousOn (E m) (Ici τ))
    (hD₁ : IsFixedObsDensitySol θ k j τ E D₁)
    (hD₂ : IsFixedObsDensitySol θ k j τ E D₂)
    {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    D₁ i t = D₂ i t := by
  let T := t - τ; have hT : 0 ≤ T := sub_nonneg.mpr ht
  obtain ⟨B, hB_nn, hB⟩ :=
    exists_bound_on_Icc ht fun m hm => (hE_cont m hm).mono Icc_subset_Ici_self
  let A : Bool → ℕ → ℝ → ℝ := fun b => if b then D₁ else D₂
  have hA : ∀ b : Bool, IsFixedObsDensitySol θ k j τ E (A b) := fun b => by cases b <;> assumption
  let L : ℝ := 2 * ((k : ℝ) * θ.β * B) + 1
  let f : Bool × Fin (k + 1) → ℝ → ℝ :=
    fun p s => Real.exp (-L * s) * (A p.1 p.2.1 (τ + s) - A (!p.1) p.2.1 (τ + s))
  let f' : Bool × Fin (k + 1) → ℝ → ℝ := fun p s =>
    (-L * Real.exp (-L * s)) * (A p.1 p.2.1 (τ + s) - A (!p.1) p.2.1 (τ + s)) + Real.exp (-L * s) *
      ((-θ.exitRate k p.2.1 * A p.1 p.2.1 (τ + s) + θ.infRate k p.2.1 * E 0 (τ + s) *
          A p.1 (p.2.1 + 1) (τ + s) + θ.infRate k p.2.1 * E (p.2.1 + 1) (τ + s) * A p.1 0 (τ + s)) -
        (-θ.exitRate k p.2.1 * A (!p.1) p.2.1 (τ + s) + θ.infRate k p.2.1 * E 0 (τ + s) *
          A (!p.1) (p.2.1 + 1) (τ + s) +
          θ.infRate k p.2.1 * E (p.2.1 + 1) (τ + s) * A (!p.1) 0 (τ + s)))
  have hmap : MapsTo (fun u : ℝ => τ + u) (Icc 0 T) (Ici τ) := fun _ hu =>
    le_add_of_nonneg_right hu.1
  have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') hT
    (fun p =>
      let hm : p.2.1 ≤ k + 1 := le_trans (Nat.lt_succ_iff.mp p.2.2) (Nat.le_succ k)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((((hA p.1).continuousOn hm).comp (continuousOn_const.add continuousOn_id) hmap).sub
          (((hA (!p.1)).continuousOn hm).comp (continuousOn_const.add continuousOn_id) hmap)))
    (fun p s hs => by
      have hτs : τ < τ + s := by linarith [hs.1]
      have hlin : HasDerivAt (fun u : ℝ => τ + u) 1 s := by
        simpa using (hasDerivAt_id s).const_add τ
      have hd1 := ((hA p.1).hasDerivAt (Nat.lt_succ_iff.mp p.2.2) hτs).comp s hlin
      have hd2 := ((hA (!p.1)).hasDerivAt (Nat.lt_succ_iff.mp p.2.2) hτs).comp s hlin
      have hmul := ((hasDerivAt_exp_mul' (-L) s).mul (hd1.sub hd2)).congr_of_eventuallyEq
        (f := f p) (Eventually.of_forall fun _ => rfl)
      convert hmul using 1; dsimp only [f']; simp only [Function.comp_def, Pi.sub_apply]; ring)
    (fun p => by
      have hm := Nat.lt_succ_iff.mp p.2.2; simp [f, (hA p.1).initial hm, (hA (!p.1)).initial hm])
    (fun p s hs hpos hmax => by
      have hm_le : p.2.1 ≤ k := Nat.lt_succ_iff.mp p.2.2; set fm := f p s
      have hnonlin : Real.exp (-L * s) * (θ.infRate k p.2.1 * E 0 (τ + s) *
            (A p.1 (p.2.1 + 1) (τ + s) - A (!p.1) (p.2.1 + 1) (τ + s)) +
          θ.infRate k p.2.1 * E (p.2.1 + 1) (τ + s) * (A p.1 0 (τ + s) - A (!p.1) 0 (τ + s))) ≤
          (2 * ((k : ℝ) * θ.β * B)) * fm := by
        rcases Nat.eq_or_lt_of_le hm_le with hmk | hmlt
        · simp only [hmk, BranchingParams.infRate_self, zero_mul, add_zero, mul_zero]
          exact mul_nonneg (mul_nonneg zero_le_two
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) θ.β_nonneg) hB_nn)) hpos.le
        · have habs : ∀ q : Fin (k + 1), |f (p.1, q) s| ≤ fm := fun q => abs_le.mpr
            ⟨by have h := hmax (!p.1, q); dsimp only [f] at h ⊢; simp only [Bool.not_not] at h
                linarith, hmax (p.1, q)⟩
          have hmem : τ + s ∈ Icc τ t :=
            ⟨by linarith [hs.1], by dsimp only [T] at hs; linarith [hs.2]⟩
          have hbd : ∀ m ≤ k + 1, ∀ q : Fin (k + 1), E m (τ + s) * f (p.1, q) s ≤ B * fm :=
            fun m hm q => le_trans (le_abs_self _) (by
              rw [abs_mul]; exact mul_le_mul (hB m hm _ hmem) (habs q) (abs_nonneg _) hB_nn)
          rw [show Real.exp (-L * s) * (θ.infRate k p.2.1 * E 0 (τ + s) *
                (A p.1 (p.2.1 + 1) (τ + s) - A (!p.1) (p.2.1 + 1) (τ + s)) +
              θ.infRate k p.2.1 * E (p.2.1 + 1) (τ + s) * (A p.1 0 (τ + s) - A (!p.1) 0 (τ + s))) =
              θ.infRate k p.2.1 * (E 0 (τ + s) * f (p.1, ⟨p.2.1 + 1, Nat.succ_lt_succ hmlt⟩) s +
                E (p.2.1 + 1) (τ + s) * f (p.1, ⟨0, Nat.zero_lt_succ k⟩) s) by
            dsimp only [f]; ring]
          exact infRate_pair_le hB_nn hpos.le
            (hbd 0 (Nat.zero_le _) _) (hbd _ (Nat.succ_le_succ hmlt.le) _)
      have hexit := θ.exitRate_pos k p.2.1
      rw [show f' p s = -(θ.exitRate k p.2.1 + L) * fm + Real.exp (-L * s) *
          (θ.infRate k p.2.1 * E 0 (τ + s) * (A p.1 (p.2.1 + 1) (τ + s) -
              A (!p.1) (p.2.1 + 1) (τ + s)) +
            θ.infRate k p.2.1 * E (p.2.1 + 1) (τ + s) * (A p.1 0 (τ + s) - A (!p.1) 0 (τ + s))) by
        dsimp only [f, f', fm]; ring]
      dsimp only [L]; nlinarith)
  have h1 := hle (true, ⟨i, Nat.lt_succ_of_le hi⟩) T (right_mem_Icc.mpr hT)
  have h2 := hle (false, ⟨i, Nat.lt_succ_of_le hi⟩) T (right_mem_Icc.mpr hT)
  dsimp only [f, A] at h1 h2; simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
    Bool.not_false, show τ + T = t by dsimp only [T]; ring] at h1 h2
  have hexp_pos : 0 < Real.exp (-L * T) := Real.exp_pos _; nlinarith

/-- Every solution `D` of `IsFixedObsDensitySol θ k j τ E D` is non-negative on `[τ, ∞)`
whenever `E` is continuous and non-negative on `[τ, ∞)`. -/
theorem IsFixedObsDensitySol.nonneg {θ : BranchingParams} {k j : ℕ} {τ : ℝ}
    {E D : ℕ → ℝ → ℝ}
    (hE_cont : ∀ m ≤ k + 1, ContinuousOn (E m) (Ici τ))
    (hE_nonneg : ∀ m ≤ k + 1, ∀ u ∈ Ici τ, 0 ≤ E m u)
    (hD : IsFixedObsDensitySol θ k j τ E D)
    {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    0 ≤ D i t := by
  let T := t - τ; have hT : 0 ≤ T := sub_nonneg.mpr ht
  obtain ⟨B, hB_nn, hB⟩ :=
    exists_bound_on_Icc ht fun m hm => (hE_cont m hm).mono Icc_subset_Ici_self
  let L : ℝ := 2 * ((k : ℝ) * θ.β * B) + 1
  let f : Fin (k + 1) → ℝ → ℝ := fun n s => -Real.exp (-L * s) * D n.1 (τ + s)
  let f' : Fin (k + 1) → ℝ → ℝ := fun n s =>
    -(-L * Real.exp (-L * s)) * D n.1 (τ + s) + -Real.exp (-L * s) *
      (-θ.exitRate k n.1 * D n.1 (τ + s) + θ.infRate k n.1 * E 0 (τ + s) * D (n.1 + 1) (τ + s) +
        θ.infRate k n.1 * E (n.1 + 1) (τ + s) * D 0 (τ + s))
  have hmap : MapsTo (fun u : ℝ => τ + u) (Icc 0 T) (Ici τ) := fun _ hu =>
    le_add_of_nonneg_right hu.1
  have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') hT
    (fun n =>
      let hn : n.1 ≤ k + 1 := le_trans (Nat.lt_succ_iff.mp n.2) (Nat.le_succ k)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn).mul
        ((hD.continuousOn hn).comp (continuousOn_const.add continuousOn_id) hmap))
    (fun n s hs => by
      have hτs : τ < τ + s := by linarith [hs.1]
      have hlin : HasDerivAt (fun u : ℝ => τ + u) 1 s := by
        simpa using (hasDerivAt_id s).const_add τ
      have hDs := (hD.hasDerivAt (Nat.lt_succ_iff.mp n.2) hτs).comp s hlin
      have hmul := ((hasDerivAt_exp_mul' (-L) s).neg.mul hDs).congr_of_eventuallyEq
        (f := f n) (Eventually.of_forall fun _ => rfl)
      convert hmul using 1; dsimp only [f']; simp only [Function.comp_def, Pi.neg_apply]; ring)
    (fun n => by
      simp only [f, mul_zero, Real.exp_zero, add_zero, hD.initial (Nat.lt_succ_iff.mp n.2)]
      have := mul_nonneg θ.σ_nonneg (typeIndicator_nonneg n.1 j); linarith)
    (fun n s hs hpos hmax => by
      have hn_le : n.1 ≤ k := Nat.lt_succ_iff.mp n.2; have hτs : τ ≤ τ + s := by linarith [hs.1]
      have hnonlin : -Real.exp (-L * s) * (θ.infRate k n.1 * E 0 (τ + s) * D (n.1 + 1) (τ + s) +
            θ.infRate k n.1 * E (n.1 + 1) (τ + s) * D 0 (τ + s)) ≤
          (2 * ((k : ℝ) * θ.β * B)) * f n s := by
        rcases Nat.eq_or_lt_of_le hn_le with hnk | hnlt
        · simp only [hnk, BranchingParams.infRate_self, zero_mul, add_zero, mul_zero]
          exact mul_nonneg (mul_nonneg zero_le_two
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) θ.β_nonneg) hB_nn)) hpos.le
        · have hmem : τ + s ∈ Icc τ t := ⟨hτs, by dsimp only [T] at hs; linarith [hs.2]⟩
          rw [show -Real.exp (-L * s) * (θ.infRate k n.1 * E 0 (τ + s) * D (n.1 + 1) (τ + s) +
              θ.infRate k n.1 * E (n.1 + 1) (τ + s) * D 0 (τ + s)) =
            θ.infRate k n.1 * (E 0 (τ + s) * f ⟨n.1 + 1, Nat.succ_lt_succ hnlt⟩ s +
              E (n.1 + 1) (τ + s) * f ⟨0, Nat.zero_lt_succ k⟩ s) by dsimp only [f]; ring]
          exact infRate_pair_le hB_nn hpos.le
            (le_trans (mul_le_mul_of_nonneg_left (hmax _) (hE_nonneg 0 (Nat.zero_le _) _ hτs))
              (mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (hB _ (Nat.zero_le _) _ hmem))
                hpos.le))
            (le_trans (mul_le_mul_of_nonneg_left (hmax _)
                (hE_nonneg _ (Nat.succ_le_succ hnlt.le) _ hτs))
              (mul_le_mul_of_nonneg_right
                (le_trans (le_abs_self _) (hB _ (Nat.succ_le_succ hnlt.le) _ hmem)) hpos.le))
      have hexit := θ.exitRate_pos k n.1
      rw [show f' n s = -(θ.exitRate k n.1 + L) * f n s + -Real.exp (-L * s) *
          (θ.infRate k n.1 * E 0 (τ + s) * D (n.1 + 1) (τ + s) +
            θ.infRate k n.1 * E (n.1 + 1) (τ + s) * D 0 (τ + s)) by dsimp only [f, f']; ring]
      dsimp only [L]; nlinarith)
    ⟨i, Nat.lt_succ_of_le hi⟩ T (right_mem_Icc.mpr hT)
  dsimp only [f] at hle; rw [show τ + T = t by dsimp only [T]; ring] at hle
  have hexp_pos : 0 < Real.exp (-L * T) := Real.exp_pos _; nlinarith

/-- Corollary: when `E` solves `IsFixedUnobsSol θ k E` and `0 ≤ τ`, any solution `D` of
`IsFixedObsDensitySol θ k j τ E D` is non-negative on `[τ, ∞)`. -/
theorem IsFixedObsDensitySol.nonneg_of_isFixedUnobsSol {θ : BranchingParams} {k j : ℕ} {τ : ℝ}
    {E D : ℕ → ℝ → ℝ} (hE : IsFixedUnobsSol θ k E) (hτ : 0 ≤ τ)
    (hD : IsFixedObsDensitySol θ k j τ E D) {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    0 ≤ D i t := by
  refine IsFixedObsDensitySol.nonneg (fun m hm => (hE.continuousOn hm).mono (Ici_subset_Ici.mpr hτ))
    (fun m hm u hu => ?_) hD hi ht
  rcases Nat.lt_or_eq_of_le hm with hlt | rfl
  · exact hE.nonneg (Nat.lt_succ_iff.mp hlt) (le_trans hτ hu)
  · simp [hE.boundary (le_trans hτ hu)]

/-! ### Global Existence via `ODE.existsUnique_isGlobalODESolutionIciOn` -/

/-- Global existence of a solution `D` to `IsFixedObsDensitySol θ k j τ E D` for arbitrary
`k, j : ℕ` and `τ : ℝ` whenever `E` is continuous on `[τ, ∞)`, constructed via
`ODE.existsUnique_isGlobalODESolutionIciOn` from `PaperLib.Analysis.ODE.HilbertAsymptotics`. -/
theorem exists_isFixedObsDensitySol_of_continuousOn (θ : BranchingParams) (k j : ℕ) (τ : ℝ)
    {E : ℕ → ℝ → ℝ} (hE_cont : ∀ m ≤ k + 1, ContinuousOn (E m) (Ici τ)) :
    ∃ D : ℕ → ℝ → ℝ, IsFixedObsDensitySol θ k j τ E D := by
  let f : ℝ → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun t x i =>
    if h : i.1 < k then
      -θ.exitRate k i.1 * x i + θ.infRate k i.1 * E 0 t * x ⟨i.1 + 1, Nat.succ_lt_succ h⟩ +
        θ.infRate k i.1 * E (i.1 + 1) t * x ⟨0, Nat.zero_lt_succ k⟩
    else -θ.exitRate k k * x i
  let B : ℝ → ℝ := fun t => ∑ m : Fin (k + 1), |E m.1 t|
  let L : ℝ → ℝ := fun t => θ.γ + (k : ℝ) * θ.β * (1 + 2 * B t)
  have hB_nn : ∀ t : ℝ, 0 ≤ B t := fun t => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_le : ∀ (m : Fin (k + 1)) (t : ℝ), |E m.1 t| ≤ B t := fun m t => Finset.single_le_sum
    (f := fun m : Fin (k + 1) => |E m.1 t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
  have hB_cont : ContinuousOn B (Ici τ) := by
    suffices h : ∀ S : Finset (Fin (k + 1)),
        ContinuousOn (fun t => ∑ m ∈ S, |E m.1 t|) (Ici τ) from h Finset.univ
    intro S; induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousOn_const
    | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hE_cont a.1 (le_trans (Nat.lt_succ_iff.mp a.2) (Nat.le_succ k))).abs).add ih
  have hL_cont : ContinuousOn L (Ici τ) := continuousOn_const.add
    (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hB_cont)))
  have hf_cont : ∀ u : Fin (k + 1) → ℝ, ContinuousOn (fun t => f t u) (Ici τ) := fun u =>
    continuousOn_pi.mpr fun i => by
      dsimp only [f]; split_ifs with hi
      · exact (continuousOn_const.add ((continuousOn_const.mul (hE_cont 0 (Nat.zero_le _))).mul
          continuousOn_const)).add ((continuousOn_const.mul
            (hE_cont (i.1 + 1) (Nat.succ_le_succ hi.le))).mul continuousOn_const)
      · exact continuousOn_const
  have hf_lip : ∀ t ∈ Ici τ, ∀ u v : Fin (k + 1) → ℝ, ‖f t u - f t v‖ ≤ L t * ‖u - v‖ := by
    intro t _ u v
    have hL_nn : 0 ≤ L t := add_nonneg θ.γ_pos.le
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) θ.β_nonneg) (by linarith [hB_nn t]))
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn (norm_nonneg _))).mpr fun i => ?_
    have hcomp : ∀ q : Fin (k + 1), |u q - v q| ≤ ‖u - v‖ := fun q => norm_le_pi_norm (u - v) q
    rw [Pi.sub_apply, Real.norm_eq_abs]; dsimp only [f]; split_ifs with hi
    · set j0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
      set j1 : Fin (k + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
      rw [show (-θ.exitRate k i.1 * u i + θ.infRate k i.1 * E 0 t * u j1 +
            θ.infRate k i.1 * E (i.1 + 1) t * u j0) -
          (-θ.exitRate k i.1 * v i + θ.infRate k i.1 * E 0 t * v j1 +
            θ.infRate k i.1 * E (i.1 + 1) t * v j0) =
          (-θ.exitRate k i.1 * (u i - v i) + θ.infRate k i.1 * E 0 t * (u j1 - v j1)) +
            θ.infRate k i.1 * E (i.1 + 1) t * (u j0 - v j0) by ring]
      have hkβ : 0 ≤ (k : ℝ) * θ.β := mul_nonneg (Nat.cast_nonneg k) θ.β_nonneg
      have h1 : |-θ.exitRate k i.1 * (u i - v i)| ≤ (θ.γ + (k : ℝ) * θ.β) * ‖u - v‖ := by
        rw [abs_mul, abs_neg, abs_of_nonneg (θ.exitRate_pos k i.1).le]
        refine mul_le_mul ?_ (hcomp i) (abs_nonneg _) (add_nonneg θ.γ_pos.le hkβ)
        rw [BranchingParams.exitRate_def]; gcongr; exact infRate_le_mul' θ k i.1
      have hpair : ∀ m q : Fin (k + 1),
          |θ.infRate k i.1 * E m.1 t * (u q - v q)| ≤ ((k : ℝ) * θ.β * B t) * ‖u - v‖ :=
        fun m q => by
          rw [abs_mul, abs_mul, abs_of_nonneg (θ.infRate_nonneg k i.1)]
          exact mul_le_mul (mul_le_mul (infRate_le_mul' θ k i.1) (hB_le m t) (abs_nonneg _) hkβ)
            (hcomp q) (abs_nonneg _) (mul_nonneg hkβ (hB_nn t))
      exact (le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _)
        (add_le_add h1 (hpair j0 j1))) (hpair j1 j0))).trans_eq (by dsimp only [L]; ring)
    · rw [show (-θ.exitRate k k * u i) - (-θ.exitRate k k * v i) = -θ.exitRate k k * (u i - v i) by
          ring, abs_mul, abs_neg, BranchingParams.exitRate_self, abs_of_nonneg θ.γ_pos.le]
      exact le_trans (mul_le_mul_of_nonneg_left (hcomp i) θ.γ_pos.le)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) θ.β_nonneg) (by linarith [hB_nn t])))
          (norm_nonneg _))
  let x₀ : Fin (k + 1) → ℝ := fun i => θ.σ * typeIndicator i.1 j
  obtain ⟨x, hx, -⟩ := ODE.existsUnique_isGlobalODESolutionIciOn hL_cont hf_cont hf_lip x₀
  rcases ODE.isGlobalODESolutionIciOn_iff.mp hx with ⟨hx_cont, hx_init, hx_deriv⟩
  let D : ℕ → ℝ → ℝ := fun i t => if h : i ≤ k then x t ⟨i, Nat.lt_succ_of_le h⟩ else 0
  have hD_fun : ∀ {i : ℕ} (hi : i ≤ k),
      D i = fun s => x s ⟨i, Nat.lt_succ_of_le hi⟩ := fun hi => by ext s; simp [D, hi]
  refine ⟨D, fun t _ => by simp [D], fun i hi => by simp [D, hi, congrFun hx_init, x₀],
    fun i hi => ?_, fun i hi t ht => ?_⟩
  · rw [hD_fun hi]
    exact (continuous_apply ⟨i, Nat.lt_succ_of_le hi⟩).continuousOn.comp hx_cont (mapsTo_univ _ _)
  · have hd : HasDerivWithinAt (D i) (f t (x t) ⟨i, Nat.lt_succ_of_le hi⟩) (Ici τ) t := by
      rw [hD_fun hi]; exact hasDerivWithinAt_pi.mp (hx_deriv t ht) ⟨i, Nat.lt_succ_of_le hi⟩
    rcases lt_or_eq_of_le hi with hlt | hik
    · simpa [f, hlt, D, hi, Nat.succ_le_of_lt hlt] using hd
    · subst hik
      simpa [f, D, show ¬ i + 1 ≤ i by omega, BranchingParams.infRate_self] using hd

/-- Global existence of a solution `D` to `IsFixedObsDensitySol θ k j τ (fixedUnobs θ k) D`
for arbitrary `k, j : ℕ` and `0 ≤ τ`. -/
theorem exists_isFixedObsDensitySol (θ : BranchingParams) (k j : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ D : ℕ → ℝ → ℝ, IsFixedObsDensitySol θ k j τ (fixedUnobs θ k) D :=
  exists_isFixedObsDensitySol_of_continuousOn θ k j τ fun _ hm =>
    (fixedUnobs_continuousOn θ hm).mono (Ici_subset_Ici.mpr hτ)

/-! ### Canonical Fixed-Degree Observation Density `fixedObsDensity` -/

/-- Canonical global solution `D_j^i(t)` (`i = 0, ..., k`, `t ≥ τ ≥ 0`) of the fixed-degree
single-tip observation density ODE system (`eq:D_fixed`). -/
def fixedObsDensity (θ : BranchingParams) (k j : ℕ) (τ : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  if hτ : 0 ≤ τ then Classical.choose (exists_isFixedObsDensitySol θ k j hτ) i t else 0

/-- `fixedObsDensity θ k j τ` solves `IsFixedObsDensitySol θ k j τ (fixedUnobs θ k)` when
`0 ≤ τ`. -/
theorem fixedObsDensity_spec {θ : BranchingParams} {k j : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    IsFixedObsDensitySol θ k j τ (fixedUnobs θ k) (fixedObsDensity θ k j τ) := by
  have heq : fixedObsDensity θ k j τ = Classical.choose (exists_isFixedObsDensitySol θ k j hτ) := by
    ext i t; unfold fixedObsDensity; simp [hτ]
  rw [heq]; exact Classical.choose_spec (exists_isFixedObsDensitySol θ k j hτ)

/-- Any solution `D` to `IsFixedObsDensitySol θ k j τ (fixedUnobs θ k) D` agrees with
`fixedObsDensity θ k j τ` on `[τ, ∞)` when `0 ≤ τ`. -/
theorem fixedObsDensity_eq_of_sol {θ : BranchingParams} {k j : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {D : ℕ → ℝ → ℝ} (hD : IsFixedObsDensitySol θ k j τ (fixedUnobs θ k) D)
    {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    fixedObsDensity θ k j τ i t = D i t :=
  eq_of_isFixedObsDensitySol
    (fun _ hm => (fixedUnobs_continuousOn θ hm).mono (Ici_subset_Ici.mpr hτ))
    (fixedObsDensity_spec hτ) hD hi ht

/-- Boundary condition `fixedObsDensity θ k j τ (k + 1) t = 0` for `0 ≤ τ ≤ t`. -/
theorem fixedObsDensity_boundary (θ : BranchingParams) (k j : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    {t : ℝ} (ht : τ ≤ t) : fixedObsDensity θ k j τ (k + 1) t = 0 :=
  (fixedObsDensity_spec hτ).boundary ht

/-- Initial condition `fixedObsDensity θ k j τ i τ = σ * χ_i(j)` for `0 ≤ τ` and `i ≤ k`. -/
theorem fixedObsDensity_at_tau (θ : BranchingParams) {k j : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {i : ℕ} (hi : i ≤ k) : fixedObsDensity θ k j τ i τ = θ.σ * typeIndicator i j :=
  (fixedObsDensity_spec hτ).initial hi

/-- Continuity of `fixedObsDensity θ k j τ i` on `[τ, ∞)` for `0 ≤ τ` and `i ≤ k + 1`. -/
theorem fixedObsDensity_continuousOn (θ : BranchingParams) (k j : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    {i : ℕ} (hi : i ≤ k + 1) : ContinuousOn (fixedObsDensity θ k j τ i) (Ici τ) :=
  (fixedObsDensity_spec hτ).continuousOn hi

/-- Closed-form saturated identity `fixedObsDensity θ k j τ k t = fixedObsDensitySat θ k j τ t`
for `0 ≤ τ ≤ t`. -/
theorem fixedObsDensity_sat (θ : BranchingParams) (k j : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    {t : ℝ} (ht : τ ≤ t) : fixedObsDensity θ k j τ k t = fixedObsDensitySat θ k j τ t :=
  (fixedObsDensity_spec hτ).eq_fixedObsDensitySat ht

/-- Vanishing of the saturated density `fixedObsDensity θ k j τ k t = 0` for `j ≠ k` and
`0 ≤ τ ≤ t`. -/
theorem fixedObsDensity_sat_of_ne (θ : BranchingParams) (k : ℕ) {j : ℕ} (hj : j ≠ k)
    {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : τ ≤ t) : fixedObsDensity θ k j τ k t = 0 := by
  rw [fixedObsDensity_sat θ k j hτ ht, fixedObsDensitySat_eq_zero_of_ne θ k hj τ t]

/-- Non-negativity `0 ≤ fixedObsDensity θ k j τ i t` for `0 ≤ τ ≤ t` and `i ≤ k`. -/
theorem fixedObsDensity_nonneg (θ : BranchingParams) {k j : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) : 0 ≤ fixedObsDensity θ k j τ i t :=
  (fixedObsDensity_spec hτ).nonneg_of_isFixedUnobsSol (fixedUnobs_spec θ k) hτ hi ht

/-- Volterra integral identity for `fixedObsDensity θ k j τ` on `[τ, t]`. -/
theorem fixedObsDensity_eq_volterraStep (θ : BranchingParams) {k j : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    fixedObsDensity θ k j τ i t =
      fixedObsVolterraStep θ k i j τ (fixedUnobs θ k 0) (fixedUnobs θ k (i + 1))
        (fixedObsDensity θ k j τ (i + 1)) (fixedObsDensity θ k j τ 0) t :=
  (fixedObsDensity_spec hτ).eq_fixedObsVolterraStep
    ((fixedUnobs_continuousOn θ (Nat.zero_le _)).mono (Ici_subset_Ici.mpr hτ)) hi
    ((fixedUnobs_continuousOn θ (Nat.succ_le_succ hi)).mono (Ici_subset_Ici.mpr hτ)) ht

/-- Explicit base-degree (`k = 0`) witness: `fixedObsDensitySat θ 0 j τ` satisfies
`IsFixedObsDensitySol θ 0 j τ E`. -/
theorem isFixedObsDensitySol_zero_deg (θ : BranchingParams) (j : ℕ) (τ : ℝ) (E : ℕ → ℝ → ℝ) :
    IsFixedObsDensitySol θ 0 j τ E
      (fun i t => if i = 0 then fixedObsDensitySat θ 0 j τ t else 0) := by
  refine ⟨fun t _ => by simp, fun i hi => ?_, fun i hi => ?_, fun i hi t _ => ?_⟩
  · obtain rfl : i = 0 := Nat.le_zero.mp hi; simp
  · obtain rfl : i = 0 := Nat.le_zero.mp hi
    simpa using (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_fixedObsDensitySat θ 0 j τ s).continuousAt).continuousOn
  · obtain rfl : i = 0 := Nat.le_zero.mp hi
    simpa [BranchingParams.infRate_self] using
      (hasDerivAt_fixedObsDensitySat θ 0 j τ t).hasDerivWithinAt

/-! ### Shifted-Interval Volterra Discrepancy Counterexample -/

/-- Counterexample witnessing that the shifted-interval Volterra expression written in Section 2.1
of `arXiv:2606.19405v1` (`∫ c in 0..(t - τ), (k - i) β exp(-(γ + (k - i) β)(t - τ - c))
[E_0(c) D_j^{i+1}(c) + E_{i+1}(c) D_j^0(c)] dc`) disagrees with the true solution
`fixedObsDensity θ k j τ i t` on `[τ, t]` for `τ > 0` (`θ = (β=1, μ=0, σ=1)`, `k=1`, `j=1`,
`τ=1`, `t=2`, `i=0`), even for the exact global analytic solution `(E, D)` on `ℝ`. -/
theorem proof_shifted_volterra_counterexample :
    let θ : BranchingParams := ⟨1, 0, 1, zero_le_one, le_rfl, zero_le_one, by norm_num⟩
    ∃ E D : ℕ → ℝ → ℝ,
      IsFixedUnobsSol θ 1 E ∧
      IsFixedObsDensitySol θ 1 1 1 E D ∧
      (∀ t : ℝ, D 1 t = fixedObsDensitySat θ 1 1 1 t) ∧
      (∀ t : ℝ, HasDerivAt (D 0)
        (-θ.exitRate 1 0 * D 0 t + θ.infRate 1 0 * E 0 t * D 1 t +
          θ.infRate 1 0 * E 1 t * D 0 t) t) ∧
      θ.σ * Real.exp (-θ.exitRate 1 0 * (2 - 1)) * typeIndicator 0 1 +
        ∫ c in (0 : ℝ)..(2 - 1),
          θ.infRate 1 0 * Real.exp (-θ.exitRate 1 0 * (2 - 1 - c)) *
            (E 0 c * D 1 c + E 1 c * D 0 c) ≠
      fixedObsDensity θ 1 1 1 0 2 := by
  let θ : BranchingParams := ⟨1, 0, 1, zero_le_one, le_rfl, zero_le_one, by norm_num⟩
  let E : ℕ → ℝ → ℝ := fun i s =>
    if i = 0 then Real.exp (-2 * s + 1 - Real.exp (-s)) else if i = 1 then Real.exp (-s) else 0
  let D : ℕ → ℝ → ℝ := fun i s =>
    if i = 0 then E 0 s * (1 - Real.exp (1 - s)) else if i = 1 then Real.exp (-(s - 1)) else 0
  have hγ : θ.γ = 1 := by simp [θ, BranchingParams.γ_def]
  have hinf0 : θ.infRate 1 0 = 1 := by simp [θ, BranchingParams.infRate_def]
  have hexit0 : θ.exitRate 1 0 = 2 := by rw [BranchingParams.exitRate_def, hγ, hinf0]; norm_num
  have hD1_eq : D 1 = fun u => Real.exp (-1 * (u - 1)) := by ext u; simp [D]
  have hE0_deriv : ∀ s : ℝ, HasDerivAt (E 0) ((-2 + Real.exp (-s)) * E 0 s) s := fun s => by
    have ha : HasDerivAt (fun u : ℝ => -2 * u + 1) (-2) s := by
      simpa using ((hasDerivAt_id s).const_mul (-2 : ℝ)).add_const (1 : ℝ)
    have hb : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
      simpa using hasDerivAt_exp_mul' (-1) s
    change HasDerivAt (fun u => Real.exp (-2 * u + 1 - Real.exp (-u))) _ s
    convert (ha.sub hb).exp using 1; simp only [E, ↓reduceIte, Pi.sub_apply]; ring
  have hE1_deriv : ∀ s : ℝ, HasDerivAt (E 1) (-Real.exp (-s)) s := fun s => by
    simpa [E] using hasDerivAt_exp_mul' (-1) s
  have hE0_cont : Continuous (E 0) :=
    continuous_iff_continuousAt.mpr fun s => (hE0_deriv s).continuousAt
  have hE1_cont : Continuous (E 1) :=
    continuous_iff_continuousAt.mpr fun s => (hE1_deriv s).continuousAt
  have hE : IsFixedUnobsSol θ 1 E := (isFixedUnobsSol_def θ 1 E).mpr
    ⟨fun t _ => by simp [E], fun i hi => by interval_cases i <;> simp [E],
     fun i hi => by interval_cases i <;> [exact hE0_cont.continuousOn; exact hE1_cont.continuousOn],
     fun i hi t _ => by
       interval_cases i
       · convert (hE0_deriv t).hasDerivWithinAt using 1; simp [E, hexit0, hinf0, θ]; ring
       · convert (hE1_deriv t).hasDerivWithinAt using 1
         simp [E, BranchingParams.exitRate_self, BranchingParams.infRate_self, hγ, θ]⟩
  have hD1_sat : ∀ t : ℝ, D 1 t = fixedObsDensitySat θ 1 1 1 t := fun t => by
    simp [D, fixedObsDensitySat_def, BranchingParams.exitRate_self, hγ, θ]
  have hD0_deriv : ∀ t : ℝ, HasDerivAt (D 0)
      (-θ.exitRate 1 0 * D 0 t + θ.infRate 1 0 * E 0 t * D 1 t +
        θ.infRate 1 0 * E 1 t * D 0 t) t := fun t => by
    have h2 : HasDerivAt (fun u : ℝ => 1 - Real.exp (1 - u)) (Real.exp (1 - t)) t := by
      convert ((hasDerivAt_id' t).const_sub (1 : ℝ)).exp.const_sub (1 : ℝ) using 1; ring
    change HasDerivAt (fun u => E 0 u * (1 - Real.exp (1 - u))) _ t
    convert (hE0_deriv t).mul h2 using 1; simp [D, E, hexit0, hinf0]; ring
  have hD0_cont : Continuous (D 0) :=
    continuous_iff_continuousAt.mpr fun s => (hD0_deriv s).continuousAt
  have hD1_cont : Continuous (D 1) := by
    rw [hD1_eq]
    exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_sub (-1) 1 s).continuousAt
  have hD : IsFixedObsDensitySol θ 1 1 1 E D :=
    ⟨fun t _ => by simp [D], fun i hi => by interval_cases i <;> simp [D, θ],
     fun i hi => by interval_cases i <;> [exact hD0_cont.continuousOn; exact hD1_cont.continuousOn],
     fun i hi t _ => by
       interval_cases i
       · exact (hD0_deriv t).hasDerivWithinAt
       · rw [hD1_eq]; convert (hasDerivAt_exp_sub (-1) 1 t).hasDerivWithinAt using 1
         simp [BranchingParams.exitRate_self, BranchingParams.infRate_self, hγ]⟩
  have hD_canon : IsFixedObsDensitySol θ 1 1 1 (fixedUnobs θ 1) D := by
    refine ⟨hD.1, hD.2.1, hD.2.2.1, fun i hi t ht => ?_⟩
    have h0 := fixedUnobs_eq_of_sol hE (Nat.zero_le 1) (le_trans zero_le_one ht)
    have h1 := fixedUnobs_eq_of_sol hE le_rfl (le_trans zero_le_one ht)
    have h2 : fixedUnobs θ 1 2 t = E 2 t :=
      (fixedUnobs_boundary θ 1 (le_trans zero_le_one ht)).trans (by simp [E])
    interval_cases i <;> [simpa [h0, h1] using hD.hasDerivWithinAt hi ht;
      simpa [h0, h2] using hD.hasDerivWithinAt hi ht]
  have hval : fixedObsDensity θ 1 1 1 0 2 = D 0 2 :=
    fixedObsDensity_eq_of_sol zero_le_one hD_canon (Nat.zero_le 1) (by norm_num)
  have hlt : D 0 2 < Real.exp (-3) := by
    rw [show D 0 2 = Real.exp (-3 - Real.exp (-2)) * (1 - Real.exp (-1)) by
      simp only [D, E, ↓reduceIte]; congr 2 <;> ring]
    nlinarith [Real.exp_pos (-3 - Real.exp (-2)), Real.exp_pos (-1),
      Real.exp_lt_exp.mpr (by linarith [Real.exp_pos (-2)] : -3 - Real.exp (-2) < -3)]
  let g : ℝ → ℝ := fun c => Real.exp (-2 * (1 - c)) * (E 0 c * D 1 c + E 1 c * D 0 c)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      ((hE0_cont.mul hD1_cont).add (hE1_cont.mul hD0_cont))
  have hge : Real.exp (-3) ≤ ∫ c in (0 : ℝ)..1, g c := by
    simpa using intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1)
      (by norm_num) ((continuous_const (y := Real.exp (-3))).intervalIntegrable 0 1)
      (hg_cont.intervalIntegrable 0 1) fun c hc => by
        have h1 : Real.exp (-2 * (1 - c)) * (E 0 c * D 1 c) =
            Real.exp (-1 - c - Real.exp (-c)) * Real.exp 1 := by
          simp only [E, D, ↓reduceIte, Nat.one_ne_zero]
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-2 * (1 - c)) * (E 1 c * D 0 c) =
            Real.exp (-1 - c - Real.exp (-c)) * (1 - Real.exp (1 - c)) := by
          simp only [E, D, ↓reduceIte, Nat.one_ne_zero]
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        rw [show g c = Real.exp (-1 - c - Real.exp (-c)) * (Real.exp 1 + 1 - Real.exp (1 - c)) by
          dsimp only [g]; rw [mul_add, h1, h2]; ring]
        have hexp_ec : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hc.1])
        have hexp_ge := Real.exp_le_exp.mpr (by linarith [hc.2] : -3 ≤ -1 - c - Real.exp (-c))
        have hbr_ge : 1 ≤ Real.exp 1 + 1 - Real.exp (1 - c) := by
          linarith [Real.exp_le_exp.mpr (by linarith [hc.1] : 1 - c ≤ 1)]
        nlinarith [Real.exp_pos (-3)]
  refine ⟨E, D, hE, hD, hD1_sat, hD0_deriv, ?_⟩
  rw [hval, hexit0, hinf0, typeIndicator_of_ne (by norm_num : (1 : ℕ) ≠ 0)]
  simp only [mul_zero, zero_add, one_mul, show (2 : ℝ) - 1 = 1 by norm_num]
  exact ne_of_gt (lt_of_lt_of_le hlt hge)

end Papers.arxiv_2606_19405
