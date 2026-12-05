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
public import Papers.arxiv_2606_19405.FixedObsDensityODE
public import Papers.arxiv_2606_19405.RandomUnobsODE
public import Papers.arxiv_2606_19405.PriorModels

import PaperLib.Analysis.ODE.HilbertAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backward Branching ODEs for Random-Degree Observation Probability Densities

This module formalizes the random-degree single-tip observation probability density ODE system
`D^{(i,k)}_j(t)` (`0 ≤ i ≤ k ≤ maxDeg`, `t ≥ τ ≥ 0`) from Section 3.2 (`prop:random-D`,
`eq:D_random`), the general edge-density ODE system from Section 3.1.1, and the rate scaling
and epidemiological reparameterisation ODE identities (`eq:scaling`, `eq:E_reparam`, and repaired
`eq:Dij_reparam`) from Section 2.5 of `arXiv:2606.19405v1` on `Set.Ici τ`:
1. `avgNewbornObsDensity`: degree-averaged newborn observation density `\widehat{D}^0_j(t)`.
2. `IsRandomBranchSol` and `randomBranchSol`: general linear edge-density ODE system for
   arbitrary initial conditions `c i k` at time `τ`, with uniqueness, non-negativity, global
   existence via `ODE.existsUnique_isGlobalODESolutionIciOn`, linearity, and exponential lower
   bounds.
3. `IsRandomObsDensitySol` and `randomObsDensity`: canonical single-tip observation density,
   saturated closed form (`i = k`), strict positivity (`randomObsDensity_diag_pos`,
   `randomObsDensity_pos`), and deterministic specialization to `fixedObsDensity`.
4. Rate scaling (`randomUnobs_scaleRates`, `randomBranchSol_scaleRates`,
   `randomObsDensity_scaleRates`, and `unitRate` versions), reparameterised ODEs
   (`randomUnobs_hasDerivWithinAt_reparam`, `randomObsDensity_hasDerivWithinAt_reparam`), and the
   counterexample `literal_eq_Dij_reparam_false` witnessing the sign error in `eq:Dij_reparam`.

All proofs rely only on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_19405

open MeasureTheory Set Filter
open scoped Topology

/-! ### Private Calculus and Supported-Type Helpers -/

private theorem hasDerivAt_exp_mul'' (c t : ℝ) :
    HasDerivAt (fun u => Real.exp (c * u)) (c * Real.exp (c * t)) t := by
  have h : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  convert h using 1; ring

private theorem hasDerivAt_exp_sub'' (c τ t : ℝ) :
    HasDerivAt (fun u => Real.exp (c * (u - τ))) (c * Real.exp (c * (t - τ))) t := by
  have h : HasDerivAt (fun u => Real.exp (c * (u - τ))) (Real.exp (c * (t - τ)) * c) t := by
    simpa using (((hasDerivAt_id t).sub_const τ).const_mul c).exp
  convert h using 1; ring

private theorem infRate_le_maxDeg_mul' (θ : BranchingParams) {k i n : ℕ} (hk : k ≤ n) :
    θ.infRate k i ≤ (n : ℝ) * θ.β := by
  rw [BranchingParams.infRate_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le k i).trans hk)) θ.β_nonneg

private theorem exitRate_le_add_maxDeg' (θ : BranchingParams) {k i n : ℕ} (hk : k ≤ n) :
    θ.exitRate k i ≤ θ.γ + (n : ℝ) * θ.β := by
  rw [BranchingParams.exitRate_def]; gcongr; exact infRate_le_maxDeg_mul' θ hk

private abbrev SupportedPair (W : DegreeDist) : Type :=
  {p : ℕ × ℕ // p.2 ≤ W.maxDeg ∧ p.1 ≤ p.2}

private instance instNonemptySupportedPair (W : DegreeDist) : Nonempty (SupportedPair W) :=
  ⟨⟨(0, 0), Nat.zero_le _, le_rfl⟩⟩

private instance instFintypeSupportedPair (W : DegreeDist) : Fintype (SupportedPair W) :=
  Fintype.ofInjective
    (fun p : SupportedPair W =>
      (⟨p.1.1, Nat.lt_succ_of_le (p.2.2.trans p.2.1)⟩, ⟨p.1.2, Nat.lt_succ_of_le p.2.1⟩) :
      SupportedPair W → Fin (W.maxDeg + 1) × Fin (W.maxDeg + 1))
    fun p q h => by
      rcases p with ⟨⟨_, _⟩, _⟩; rcases q with ⟨⟨_, _⟩, _⟩
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)

private theorem exists_unif_bound_on_Icc {W : DegreeDist} {τ t : ℝ} (ht : τ ≤ t)
    {F : ℕ → ℕ → ℝ → ℝ}
    (hcont : ∀ k ≤ W.maxDeg, ∀ i ≤ k, ContinuousOn (F i k) (Ici τ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ W.maxDeg, ∀ i ≤ k, ∀ s ∈ Icc τ t, |F i k s| ≤ B := by
  choose fmax hfmax using fun p : SupportedPair W =>
    isCompact_Icc.exists_isMaxOn ⟨τ, left_mem_Icc.mpr ht⟩
      ((hcont p.1.2 p.2.1 p.1.1 p.2.2).mono Icc_subset_Ici_self).norm
  refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty
      fun p : SupportedPair W => |F p.1.1 p.1.2 (fmax p)|), le_max_left _ _,
    fun k hk i hi s hs => ?_⟩
  set p : SupportedPair W := ⟨(i, k), hk, hi⟩
  exact ((hfmax p).2 hs).trans ((Finset.le_sup' (fun q : SupportedPair W =>
    |F q.1.1 q.1.2 (fmax q)|) (Finset.mem_univ p)).trans (le_max_right _ _))

/-! ### Degree-Averaged Newborn Observation Density (`prop:random-D`) -/

/-- Degree-averaged newborn observation density
`\widehat{D}^0_j(t) = ∑_{ℓ=0}^{maxDeg} w_ℓ D^{(0, ℓ)}_j(t)` (Proposition `prop:random-D`). -/
def avgNewbornObsDensity (W : DegreeDist) (D : ℕ → ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * D 0 ℓ t

/-- Defining equality for `avgNewbornObsDensity`. -/
theorem avgNewbornObsDensity_def (W : DegreeDist) (D : ℕ → ℕ → ℝ → ℝ) (t : ℝ) :
    avgNewbornObsDensity W D t = ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * D 0 ℓ t := by
  unfold avgNewbornObsDensity; rfl

/-- Non-negativity of `avgNewbornObsDensity W D t` when `0 ≤ D 0 ℓ t` on the support. -/
theorem avgNewbornObsDensity_nonneg (W : DegreeDist) {D : ℕ → ℕ → ℝ → ℝ} {t : ℝ}
    (hD : ∀ ℓ ≤ W.maxDeg, 0 ≤ D 0 ℓ t) : 0 ≤ avgNewbornObsDensity W D t := by
  rw [avgNewbornObsDensity_def]
  exact Finset.sum_nonneg fun ℓ hℓ =>
    mul_nonneg (W.w_nonneg ℓ) (hD ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))

/-- Continuity of `avgNewbornObsDensity W D` on `s` when each `D 0 ℓ` is continuous on `s`. -/
theorem avgNewbornObsDensity_continuousOn (W : DegreeDist) {D : ℕ → ℕ → ℝ → ℝ} {s : Set ℝ}
    (hD : ∀ ℓ ≤ W.maxDeg, ContinuousOn (D 0 ℓ) s) :
    ContinuousOn (avgNewbornObsDensity W D) s := by
  rw [show avgNewbornObsDensity W D = fun t => ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * D 0 ℓ t
    from funext (avgNewbornObsDensity_def W D)]
  exact continuousOn_finsetSum _ fun ℓ hℓ =>
    continuousOn_const.mul (hD ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))

/-- Under a deterministic degree `k₀`, `avgNewbornObsDensity` collapses to `D 0 k₀ t`. -/
theorem avgNewbornObsDensity_deterministic (k₀ : ℕ) (D : ℕ → ℕ → ℝ → ℝ) (t : ℝ) :
    avgNewbornObsDensity (DegreeDist.deterministic k₀) D t = D 0 k₀ t := by
  rw [avgNewbornObsDensity_def, DegreeDist.deterministic_maxDeg]
  refine (Finset.sum_eq_single k₀ (fun ℓ _ hne => by simp [hne]) (fun h => ?_)).trans (by simp)
  exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k₀)) h

/-- Linearity under scalar multiplication in `D` for `avgNewbornObsDensity`. -/
theorem avgNewbornObsDensity_const_mul (W : DegreeDist) (a : ℝ) (D : ℕ → ℕ → ℝ → ℝ) (t : ℝ) :
    avgNewbornObsDensity W (fun i k u => a * D i k u) t = a * avgNewbornObsDensity W D t := by
  rw [avgNewbornObsDensity_def, avgNewbornObsDensity_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => by ring

/-- Additivity in `D` for `avgNewbornObsDensity`. -/
theorem avgNewbornObsDensity_add (W : DegreeDist) (D₁ D₂ : ℕ → ℕ → ℝ → ℝ) (t : ℝ) :
    avgNewbornObsDensity W (fun i k u => D₁ i k u + D₂ i k u) t =
      avgNewbornObsDensity W D₁ t + avgNewbornObsDensity W D₂ t := by
  rw [avgNewbornObsDensity_def, avgNewbornObsDensity_def, avgNewbornObsDensity_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => by ring

/-! ### General Random-Degree Branch Density ODE (`IsRandomBranchSol`) -/

/-- A family `D : ℕ → ℕ → ℝ → ℝ` solves the random-degree branch density ODE system
(`prop:random-D` and Section 3.1.1 of `arXiv:2606.19405v1`) on `[τ, ∞)` with degree distribution
`W`, parameters `θ`, initial condition `c`, and unobserved probabilities `E`. -/
def IsRandomBranchSol (W : DegreeDist) (θ : BranchingParams) (c : ℕ → ℕ → ℝ) (τ : ℝ)
    (E D : ℕ → ℕ → ℝ → ℝ) : Prop :=
  (∀ k ≤ W.maxDeg, ∀ t ∈ Ici τ, D (k + 1) k t = 0) ∧
  (∀ k ≤ W.maxDeg, ∀ i ≤ k, D i k τ = c i k) ∧
  (∀ k ≤ W.maxDeg, ∀ i ≤ k, ContinuousOn (D i k) (Ici τ)) ∧
  (∀ k ≤ W.maxDeg, ∀ i ≤ k, ∀ t ∈ Ici τ,
    HasDerivWithinAt (D i k)
      (-θ.exitRate k i * D i k t + θ.infRate k i * avgNewbornUnobs W E t * D (i + 1) k t +
        θ.infRate k i * E (i + 1) k t * avgNewbornObsDensity W D t) (Ici τ) t)

/-- Defining equivalence for `IsRandomBranchSol`. -/
theorem isRandomBranchSol_def (W : DegreeDist) (θ : BranchingParams) (c : ℕ → ℕ → ℝ) (τ : ℝ)
    (E D : ℕ → ℕ → ℝ → ℝ) :
    IsRandomBranchSol W θ c τ E D ↔
      (∀ k ≤ W.maxDeg, ∀ t ∈ Ici τ, D (k + 1) k t = 0) ∧
      (∀ k ≤ W.maxDeg, ∀ i ≤ k, D i k τ = c i k) ∧
      (∀ k ≤ W.maxDeg, ∀ i ≤ k, ContinuousOn (D i k) (Ici τ)) ∧
      (∀ k ≤ W.maxDeg, ∀ i ≤ k, ∀ t ∈ Ici τ,
        HasDerivWithinAt (D i k)
          (-θ.exitRate k i * D i k t + θ.infRate k i * avgNewbornUnobs W E t * D (i + 1) k t +
            θ.infRate k i * E (i + 1) k t * avgNewbornObsDensity W D t) (Ici τ) t) := by
  unfold IsRandomBranchSol; rfl

namespace IsRandomBranchSol

/-- Boundary condition `D_{(k+1, k)}(t) = 0` for `k ≤ W.maxDeg` and `τ ≤ t`. -/
theorem boundary {W : DegreeDist} {θ : BranchingParams} {c : ℕ → ℕ → ℝ} {τ : ℝ}
    {E D : ℕ → ℕ → ℝ → ℝ} (hD : IsRandomBranchSol W θ c τ E D) {k : ℕ} (hk : k ≤ W.maxDeg)
    {t : ℝ} (ht : τ ≤ t) : D (k + 1) k t = 0 := hD.1 k hk t ht

/-- Initial condition `D_{(i, k)}(τ) = c i k` for `i ≤ k ≤ W.maxDeg`. -/
theorem initial {W : DegreeDist} {θ : BranchingParams} {c : ℕ → ℕ → ℝ} {τ : ℝ}
    {E D : ℕ → ℕ → ℝ → ℝ} (hD : IsRandomBranchSol W θ c τ E D) {k i : ℕ} (hk : k ≤ W.maxDeg)
    (hi : i ≤ k) : D i k τ = c i k := hD.2.1 k hk i hi

/-- Continuity of `D_{(i, k)}` on `[τ, ∞)` for `k ≤ W.maxDeg` and `i ≤ k + 1`. -/
theorem continuousOn {W : DegreeDist} {θ : BranchingParams} {c : ℕ → ℕ → ℝ} {τ : ℝ}
    {E D : ℕ → ℕ → ℝ → ℝ} (hD : IsRandomBranchSol W θ c τ E D) {k i : ℕ} (hk : k ≤ W.maxDeg)
    (hi : i ≤ k + 1) : ContinuousOn (D i k) (Ici τ) := by
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · exact hD.2.2.1 k hk i (Nat.lt_succ_iff.mp hlt)
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun t ht => hD.boundary hk ht

/-- Right-derivative ODE relation within `[τ, ∞)` for `i ≤ k ≤ W.maxDeg` and `τ ≤ t`. -/
theorem hasDerivWithinAt {W : DegreeDist} {θ : BranchingParams} {c : ℕ → ℕ → ℝ} {τ : ℝ}
    {E D : ℕ → ℕ → ℝ → ℝ} (hD : IsRandomBranchSol W θ c τ E D) {k i : ℕ} (hk : k ≤ W.maxDeg)
    (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    HasDerivWithinAt (D i k)
      (-θ.exitRate k i * D i k t + θ.infRate k i * avgNewbornUnobs W E t * D (i + 1) k t +
        θ.infRate k i * E (i + 1) k t * avgNewbornObsDensity W D t) (Ici τ) t :=
  hD.2.2.2 k hk i hi t ht

/-- Two-sided derivative ODE relation at interior times `τ < t` for `i ≤ k ≤ W.maxDeg`. -/
theorem hasDerivAt {W : DegreeDist} {θ : BranchingParams} {c : ℕ → ℕ → ℝ} {τ : ℝ}
    {E D : ℕ → ℕ → ℝ → ℝ} (hD : IsRandomBranchSol W θ c τ E D) {k i : ℕ} (hk : k ≤ W.maxDeg)
    (hi : i ≤ k) {t : ℝ} (ht : τ < t) :
    HasDerivAt (D i k)
      (-θ.exitRate k i * D i k t + θ.infRate k i * avgNewbornUnobs W E t * D (i + 1) k t +
        θ.infRate k i * E (i + 1) k t * avgNewbornObsDensity W D t) t :=
  (hD.hasDerivWithinAt hk hi ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Closed-form saturated evaluation `D_{(k, k)}(t) = c k k * exp (-exitRate k k * (t - τ))`
for `k ≤ W.maxDeg` and `τ ≤ t`. -/
theorem eq_sat {W : DegreeDist} {θ : BranchingParams} {c : ℕ → ℕ → ℝ} {τ : ℝ}
    {E D : ℕ → ℕ → ℝ → ℝ} (hD : IsRandomBranchSol W θ c τ E D) {k : ℕ} (hk : k ≤ W.maxDeg)
    {t : ℝ} (ht : τ ≤ t) :
    D k k t = c k k * Real.exp (-θ.exitRate k k * (t - τ)) := by
  let r := θ.exitRate k k
  let sat : ℝ → ℝ := fun s => c k k * Real.exp (-r * (s - τ))
  let g : ℝ → ℝ := fun s => Real.exp (r * s) * (D k k s - sat s)
  have hsat_deriv : ∀ s : ℝ, HasDerivAt sat (-r * sat s) s := fun s => by
    convert (hasDerivAt_exp_sub'' (-r) τ s).const_mul (c k k) using 1; dsimp only [sat]; ring
  have hsat_cont : Continuous sat :=
    continuous_iff_continuousAt.mpr fun s => (hsat_deriv s).continuousAt
  have hg_cont : ContinuousOn g (Icc τ t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (((hD.continuousOn hk (Nat.le_succ k)).mono Icc_subset_Ici_self).sub hsat_cont.continuousOn)
  have hg_deriv : ∀ s ∈ Ioo τ t, HasDerivAt g 0 s := fun s hs => by
    have hDk : HasDerivAt (D k k) (-r * D k k s) s := by
      simpa [r, BranchingParams.infRate_self] using hD.hasDerivAt hk le_rfl hs.1
    convert (hasDerivAt_exp_mul'' r s).mul (hDk.sub (hsat_deriv s)) using 1
    simp only [Pi.sub_apply]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv
    (continuous_const.intervalIntegrable τ t)
  rw [intervalIntegral.integral_zero] at hftc
  have hgτ : g τ = 0 := by simp [g, sat, hD.initial hk le_rfl]
  have hgt0 : g t = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hgt0).resolve_left (Real.exp_ne_zero _))

/-- Scalar multiplication preserves `IsRandomBranchSol`. -/
theorem const_mul {W : DegreeDist} {θ : BranchingParams} {c : ℕ → ℕ → ℝ} {τ : ℝ}
    {E D : ℕ → ℕ → ℝ → ℝ} (hD : IsRandomBranchSol W θ c τ E D) (a : ℝ) :
    IsRandomBranchSol W θ (fun i k => a * c i k) τ E (fun i k t => a * D i k t) := by
  refine ⟨fun k hk t ht => by simp [hD.boundary hk ht],
    fun k hk i hi => by simp [hD.initial hk hi],
    fun k hk i hi => continuousOn_const.mul (hD.continuousOn hk (Nat.le_succ_of_le hi)),
    fun k hk i hi t ht => ?_⟩
  convert (hD.hasDerivWithinAt hk hi ht).const_mul a using 1
  rw [avgNewbornObsDensity_const_mul]; ring

/-- Addition preserves `IsRandomBranchSol`. -/
theorem add {W : DegreeDist} {θ : BranchingParams} {c₁ c₂ : ℕ → ℕ → ℝ} {τ : ℝ}
    {E D₁ D₂ : ℕ → ℕ → ℝ → ℝ} (hD₁ : IsRandomBranchSol W θ c₁ τ E D₁)
    (hD₂ : IsRandomBranchSol W θ c₂ τ E D₂) :
    IsRandomBranchSol W θ (fun i k => c₁ i k + c₂ i k) τ E
      (fun i k t => D₁ i k t + D₂ i k t) := by
  refine ⟨fun k hk t ht => by simp [hD₁.boundary hk ht, hD₂.boundary hk ht],
    fun k hk i hi => by simp [hD₁.initial hk hi, hD₂.initial hk hi],
    fun k hk i hi => (hD₁.continuousOn hk (Nat.le_succ_of_le hi)).add
      (hD₂.continuousOn hk (Nat.le_succ_of_le hi)),
    fun k hk i hi t ht => ?_⟩
  convert (hD₁.hasDerivWithinAt hk hi ht).add (hD₂.hasDerivWithinAt hk hi ht) using 1
  rw [avgNewbornObsDensity_add]; ring

/-- Initial-condition congruence on `i ≤ k ≤ W.maxDeg` for `IsRandomBranchSol`. -/
theorem congr_init {W : DegreeDist} {θ : BranchingParams} {c₁ c₂ : ℕ → ℕ → ℝ} {τ : ℝ}
    {E D : ℕ → ℕ → ℝ → ℝ} (hD : IsRandomBranchSol W θ c₁ τ E D)
    (hc : ∀ k ≤ W.maxDeg, ∀ i ≤ k, c₁ i k = c₂ i k) :
    IsRandomBranchSol W θ c₂ τ E D :=
  ⟨hD.1, fun k hk i hi => (hD.initial hk hi).trans (hc k hk i hi), hD.2.2.1, hD.2.2.2⟩

end IsRandomBranchSol

/-- Uniqueness of solutions to `IsRandomBranchSol` on `[τ, ∞)` given continuous `E`. -/
theorem eq_of_isRandomBranchSol {W : DegreeDist} {θ : BranchingParams} {c : ℕ → ℕ → ℝ} {τ : ℝ}
    {E D₁ D₂ : ℕ → ℕ → ℝ → ℝ}
    (hE_cont : ∀ k ≤ W.maxDeg, ∀ i ≤ k + 1, ContinuousOn (E i k) (Ici τ))
    (hD₁ : IsRandomBranchSol W θ c τ E D₁) (hD₂ : IsRandomBranchSol W θ c τ E D₂)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    D₁ i k t = D₂ i k t := by
  let T := t - τ; have hT : 0 ≤ T := sub_nonneg.mpr ht
  obtain ⟨B, hB_nn, hB⟩ := exists_unif_bound_on_Icc ht
    fun k' hk' i' hi' => hE_cont k' hk' i' (Nat.le_succ_of_le hi')
  let A : Bool → ℕ → ℕ → ℝ → ℝ := fun b => if b then D₁ else D₂
  have hA : ∀ b : Bool, IsRandomBranchSol W θ c τ E (A b) := fun b => by cases b <;> assumption
  let L : ℝ := 2 * ((W.maxDeg : ℝ) * θ.β * B) + 1
  let f : Bool × SupportedPair W → ℝ → ℝ := fun p s =>
    Real.exp (-L * s) * (A p.1 p.2.1.1 p.2.1.2 (τ + s) - A (!p.1) p.2.1.1 p.2.1.2 (τ + s))
  let f' : Bool × SupportedPair W → ℝ → ℝ := fun p s =>
    (-L * Real.exp (-L * s)) *
        (A p.1 p.2.1.1 p.2.1.2 (τ + s) - A (!p.1) p.2.1.1 p.2.1.2 (τ + s)) +
      Real.exp (-L * s) *
        ((-θ.exitRate p.2.1.2 p.2.1.1 * A p.1 p.2.1.1 p.2.1.2 (τ + s) +
            θ.infRate p.2.1.2 p.2.1.1 * avgNewbornUnobs W E (τ + s) *
              A p.1 (p.2.1.1 + 1) p.2.1.2 (τ + s) +
            θ.infRate p.2.1.2 p.2.1.1 * E (p.2.1.1 + 1) p.2.1.2 (τ + s) *
              avgNewbornObsDensity W (A p.1) (τ + s)) -
          (-θ.exitRate p.2.1.2 p.2.1.1 * A (!p.1) p.2.1.1 p.2.1.2 (τ + s) +
            θ.infRate p.2.1.2 p.2.1.1 * avgNewbornUnobs W E (τ + s) *
              A (!p.1) (p.2.1.1 + 1) p.2.1.2 (τ + s) +
            θ.infRate p.2.1.2 p.2.1.1 * E (p.2.1.1 + 1) p.2.1.2 (τ + s) *
              avgNewbornObsDensity W (A (!p.1)) (τ + s)))
  have hmap : MapsTo (fun u : ℝ => τ + u) (Icc 0 T) (Ici τ) := fun _ hu =>
    le_add_of_nonneg_right hu.1
  have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') hT
    (fun p => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((((hA p.1).continuousOn p.2.2.1 (Nat.le_succ_of_le p.2.2.2)).comp
          (continuousOn_const.add continuousOn_id) hmap).sub
        (((hA (!p.1)).continuousOn p.2.2.1 (Nat.le_succ_of_le p.2.2.2)).comp
          (continuousOn_const.add continuousOn_id) hmap)))
    (fun p s hs => by
      have hτs : τ < τ + s := by linarith [hs.1]
      have hlin : HasDerivAt (fun u : ℝ => τ + u) 1 s := by
        simpa using (hasDerivAt_id s).const_add τ
      have hd1 := ((hA p.1).hasDerivAt p.2.2.1 p.2.2.2 hτs).comp s hlin
      have hd2 := ((hA (!p.1)).hasDerivAt p.2.2.1 p.2.2.2 hτs).comp s hlin
      have hmul := ((hasDerivAt_exp_mul'' (-L) s).mul (hd1.sub hd2)).congr_of_eventuallyEq
        (f := f p) (Eventually.of_forall fun _ => rfl)
      convert hmul using 1; dsimp only [f']; simp only [Function.comp_def, Pi.sub_apply]; ring)
    (fun p => by simp [f, (hA p.1).initial p.2.2.1 p.2.2.2, (hA (!p.1)).initial p.2.2.1 p.2.2.2])
    (fun p s hs hpos hmax => by
      set i' := p.2.1.1; set k' := p.2.1.2; set fm := f p s
      have hnonlin : Real.exp (-L * s) * (θ.infRate k' i' * avgNewbornUnobs W E (τ + s) *
            (A p.1 (i' + 1) k' (τ + s) - A (!p.1) (i' + 1) k' (τ + s)) +
          θ.infRate k' i' * E (i' + 1) k' (τ + s) *
            (avgNewbornObsDensity W (A p.1) (τ + s) -
              avgNewbornObsDensity W (A (!p.1)) (τ + s))) ≤
          (2 * ((W.maxDeg : ℝ) * θ.β * B)) * fm := by
        rcases Nat.eq_or_lt_of_le (p.2.2.2 : i' ≤ k') with hmk | hmlt
        · rw [show i' = k' from hmk, BranchingParams.infRate_self]
          simp only [zero_mul, add_zero, mul_zero]
          exact mul_nonneg (mul_nonneg zero_le_two
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) θ.β_nonneg) hB_nn)) hpos.le
        · have habs : ∀ q : SupportedPair W, |f (p.1, q) s| ≤ fm := fun q => abs_le.mpr
            ⟨by have h := hmax (!p.1, q); dsimp only [f] at h ⊢
                simp only [Bool.not_not] at h; linarith, hmax (p.1, q)⟩
          have hmem : τ + s ∈ Icc τ t :=
            ⟨by linarith [hs.1], by dsimp only [T] at hs; linarith [hs.2]⟩
          have hBavg : |avgNewbornUnobs W E (τ + s)| ≤ B := by
            rw [avgNewbornUnobs_def]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ ℓ ∈ Finset.range (W.maxDeg + 1), |W.w ℓ * E 0 ℓ (τ + s)|
                ≤ ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * B :=
                  Finset.sum_le_sum fun ℓ hℓ => by
                    rw [abs_mul, abs_of_nonneg (W.w_nonneg ℓ)]
                    exact mul_le_mul_of_nonneg_left
                      (hB ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) 0 (Nat.zero_le ℓ)
                        _ hmem) (W.w_nonneg ℓ)
              _ = B := by rw [← Finset.sum_mul, W.w_sum_one, one_mul]
          have hBE : |E (i' + 1) k' (τ + s)| ≤ B :=
            hB k' p.2.2.1 (i' + 1) (Nat.succ_le_of_lt hmlt) _ hmem
          have havgD : |Real.exp (-L * s) * (avgNewbornObsDensity W (A p.1) (τ + s) -
              avgNewbornObsDensity W (A (!p.1)) (τ + s))| ≤ fm := by
            have heq : Real.exp (-L * s) * (avgNewbornObsDensity W (A p.1) (τ + s) -
                avgNewbornObsDensity W (A (!p.1)) (τ + s)) =
                ∑ ℓ ∈ Finset.range (W.maxDeg + 1), if hℓ : ℓ ≤ W.maxDeg then
                  W.w ℓ * f (p.1, ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩) s else 0 := by
              rw [avgNewbornObsDensity_def, avgNewbornObsDensity_def, ← Finset.sum_sub_distrib,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
              simp only [hℓ', ↓reduceDIte]; dsimp only [f]; ring
            rw [heq]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ ℓ ∈ Finset.range (W.maxDeg + 1), |if hℓ : ℓ ≤ W.maxDeg then
                    W.w ℓ * f (p.1, ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩) s else 0|
                ≤ ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * fm :=
                  Finset.sum_le_sum fun ℓ hℓ => by
                    have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
                    simp only [hℓ', ↓reduceDIte, abs_mul, abs_of_nonneg (W.w_nonneg ℓ)]
                    exact mul_le_mul_of_nonneg_left
                      (habs ⟨(0, ℓ), hℓ', Nat.zero_le ℓ⟩) (W.w_nonneg ℓ)
              _ = fm := by rw [← Finset.sum_mul, W.w_sum_one, one_mul]
          have hd1 := habs ⟨(i' + 1, k'), p.2.2.1, Nat.succ_le_of_lt hmlt⟩
          have hcomb : Real.exp (-L * s) * (avgNewbornUnobs W E (τ + s) *
                (A p.1 (i' + 1) k' (τ + s) - A (!p.1) (i' + 1) k' (τ + s)) +
              E (i' + 1) k' (τ + s) * (avgNewbornObsDensity W (A p.1) (τ + s) -
                avgNewbornObsDensity W (A (!p.1)) (τ + s))) ≤ 2 * B * fm := by
            calc Real.exp (-L * s) * (avgNewbornUnobs W E (τ + s) *
                    (A p.1 (i' + 1) k' (τ + s) - A (!p.1) (i' + 1) k' (τ + s)) +
                  E (i' + 1) k' (τ + s) * (avgNewbornObsDensity W (A p.1) (τ + s) -
                    avgNewbornObsDensity W (A (!p.1)) (τ + s)))
                = avgNewbornUnobs W E (τ + s) *
                      f (p.1, ⟨(i' + 1, k'), p.2.2.1, Nat.succ_le_of_lt hmlt⟩) s +
                    E (i' + 1) k' (τ + s) * (Real.exp (-L * s) *
                      (avgNewbornObsDensity W (A p.1) (τ + s) -
                        avgNewbornObsDensity W (A (!p.1)) (τ + s))) := by
                  dsimp only [f]; ring
              _ ≤ |avgNewbornUnobs W E (τ + s) *
                      f (p.1, ⟨(i' + 1, k'), p.2.2.1, Nat.succ_le_of_lt hmlt⟩) s| +
                    |E (i' + 1) k' (τ + s) * (Real.exp (-L * s) *
                      (avgNewbornObsDensity W (A p.1) (τ + s) -
                        avgNewbornObsDensity W (A (!p.1)) (τ + s)))| :=
                  add_le_add (le_abs_self _) (le_abs_self _)
              _ = |avgNewbornUnobs W E (τ + s)| *
                      |f (p.1, ⟨(i' + 1, k'), p.2.2.1, Nat.succ_le_of_lt hmlt⟩) s| +
                    |E (i' + 1) k' (τ + s)| * |Real.exp (-L * s) *
                      (avgNewbornObsDensity W (A p.1) (τ + s) -
                        avgNewbornObsDensity W (A (!p.1)) (τ + s))| := by
                  rw [abs_mul _ (f (p.1, ⟨(i' + 1, k'), p.2.2.1, Nat.succ_le_of_lt hmlt⟩) s),
                    abs_mul (E (i' + 1) k' (τ + s))]
              _ ≤ B * fm + B * fm := add_le_add (mul_le_mul hBavg hd1 (abs_nonneg _) hB_nn)
                  (mul_le_mul hBE havgD (abs_nonneg _) hB_nn)
              _ = 2 * B * fm := by ring
          calc Real.exp (-L * s) * (θ.infRate k' i' * avgNewbornUnobs W E (τ + s) *
                  (A p.1 (i' + 1) k' (τ + s) - A (!p.1) (i' + 1) k' (τ + s)) +
                θ.infRate k' i' * E (i' + 1) k' (τ + s) *
                  (avgNewbornObsDensity W (A p.1) (τ + s) -
                    avgNewbornObsDensity W (A (!p.1)) (τ + s)))
              = θ.infRate k' i' * (Real.exp (-L * s) * (avgNewbornUnobs W E (τ + s) *
                  (A p.1 (i' + 1) k' (τ + s) - A (!p.1) (i' + 1) k' (τ + s)) +
                E (i' + 1) k' (τ + s) * (avgNewbornObsDensity W (A p.1) (τ + s) -
                  avgNewbornObsDensity W (A (!p.1)) (τ + s)))) := by ring
            _ ≤ θ.infRate k' i' * (2 * B * fm) :=
                mul_le_mul_of_nonneg_left hcomb (θ.infRate_nonneg k' i')
            _ ≤ (2 * ((W.maxDeg : ℝ) * θ.β * B)) * fm := by
                have hle_deg := infRate_le_maxDeg_mul' θ (i := i') p.2.2.1
                have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hle_deg hB_nn) zero_le_two) hpos.le
                linarith
      have hexit := θ.exitRate_pos k' i'
      rw [show f' p s = -(θ.exitRate k' i' + L) * fm + Real.exp (-L * s) *
          (θ.infRate k' i' * avgNewbornUnobs W E (τ + s) *
              (A p.1 (i' + 1) k' (τ + s) - A (!p.1) (i' + 1) k' (τ + s)) +
            θ.infRate k' i' * E (i' + 1) k' (τ + s) *
              (avgNewbornObsDensity W (A p.1) (τ + s) -
                avgNewbornObsDensity W (A (!p.1)) (τ + s))) by
        dsimp only [f, f', fm, i', k']; ring]
      dsimp only [L]; nlinarith)
  have h1 := hle (true, ⟨(i, k), hk, hi⟩) T (right_mem_Icc.mpr hT)
  have h2 := hle (false, ⟨(i, k), hk, hi⟩) T (right_mem_Icc.mpr hT)
  dsimp only [f, A] at h1 h2
  simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false,
    show τ + T = t by dsimp only [T]; ring] at h1 h2
  have hexp_pos : 0 < Real.exp (-L * T) := Real.exp_pos _; nlinarith

/-- Every solution `D` of `IsRandomBranchSol W θ c τ E D` is non-negative on `[τ, ∞)` when `E`
is continuous and non-negative on `[τ, ∞)` and `c i k ≥ 0` for `i ≤ k ≤ W.maxDeg`. -/
theorem IsRandomBranchSol.nonneg {W : DegreeDist} {θ : BranchingParams} {c : ℕ → ℕ → ℝ} {τ : ℝ}
    {E D : ℕ → ℕ → ℝ → ℝ}
    (hE_cont : ∀ k ≤ W.maxDeg, ∀ i ≤ k + 1, ContinuousOn (E i k) (Ici τ))
    (hE_nonneg : ∀ k ≤ W.maxDeg, ∀ i ≤ k + 1, ∀ u ∈ Ici τ, 0 ≤ E i k u)
    (hD : IsRandomBranchSol W θ c τ E D)
    (hc : ∀ k ≤ W.maxDeg, ∀ i ≤ k, 0 ≤ c i k)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    0 ≤ D i k t := by
  let T := t - τ; have hT : 0 ≤ T := sub_nonneg.mpr ht
  obtain ⟨B, hB_nn, hB⟩ := exists_unif_bound_on_Icc ht
    fun k' hk' i' hi' => hE_cont k' hk' i' (Nat.le_succ_of_le hi')
  let L : ℝ := 2 * ((W.maxDeg : ℝ) * θ.β * B) + 1
  let f : SupportedPair W → ℝ → ℝ := fun p s => -Real.exp (-L * s) * D p.1.1 p.1.2 (τ + s)
  let f' : SupportedPair W → ℝ → ℝ := fun p s =>
    -(-L * Real.exp (-L * s)) * D p.1.1 p.1.2 (τ + s) + -Real.exp (-L * s) *
      (-θ.exitRate p.1.2 p.1.1 * D p.1.1 p.1.2 (τ + s) +
        θ.infRate p.1.2 p.1.1 * avgNewbornUnobs W E (τ + s) * D (p.1.1 + 1) p.1.2 (τ + s) +
        θ.infRate p.1.2 p.1.1 * E (p.1.1 + 1) p.1.2 (τ + s) * avgNewbornObsDensity W D (τ + s))
  have hmap : MapsTo (fun u : ℝ => τ + u) (Icc 0 T) (Ici τ) := fun _ hu =>
    le_add_of_nonneg_right hu.1
  have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') hT
    (fun p =>
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn).mul
        ((hD.continuousOn p.2.1 (Nat.le_succ_of_le p.2.2)).comp
          (continuousOn_const.add continuousOn_id) hmap))
    (fun p s hs => by
      have hτs : τ < τ + s := by linarith [hs.1]
      have hlin : HasDerivAt (fun u : ℝ => τ + u) 1 s := by
        simpa using (hasDerivAt_id s).const_add τ
      have hDs := (hD.hasDerivAt p.2.1 p.2.2 hτs).comp s hlin
      have hmul := ((hasDerivAt_exp_mul'' (-L) s).neg.mul hDs).congr_of_eventuallyEq
        (f := f p) (Eventually.of_forall fun _ => rfl)
      convert hmul using 1; dsimp only [f']; simp only [Function.comp_def, Pi.neg_apply]; ring)
    (fun p => by
      simp only [f, mul_zero, Real.exp_zero, add_zero, hD.initial p.2.1 p.2.2]
      linarith [hc p.1.2 p.2.1 p.1.1 p.2.2])
    (fun p s hs hpos hmax => by
      set i' := p.1.1; set k' := p.1.2; set fm := f p s
      have hτs : τ ≤ τ + s := by linarith [hs.1]
      have hnonlin : -Real.exp (-L * s) * (θ.infRate k' i' * avgNewbornUnobs W E (τ + s) *
            D (i' + 1) k' (τ + s) +
          θ.infRate k' i' * E (i' + 1) k' (τ + s) * avgNewbornObsDensity W D (τ + s)) ≤
          (2 * ((W.maxDeg : ℝ) * θ.β * B)) * fm := by
        rcases Nat.eq_or_lt_of_le (p.2.2 : i' ≤ k') with hmk | hmlt
        · rw [show i' = k' from hmk, BranchingParams.infRate_self]
          simp only [zero_mul, add_zero, mul_zero]
          exact mul_nonneg (mul_nonneg zero_le_two
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) θ.β_nonneg) hB_nn)) hpos.le
        · have hmem : τ + s ∈ Icc τ t := ⟨hτs, by dsimp only [T] at hs; linarith [hs.2]⟩
          have havgE_nn : 0 ≤ avgNewbornUnobs W E (τ + s) :=
            avgNewbornUnobs_nonneg W fun ℓ hℓ => hE_nonneg ℓ hℓ 0 (Nat.zero_le _) _ hτs
          have havgE_le : avgNewbornUnobs W E (τ + s) ≤ B := by
            rw [avgNewbornUnobs_def]
            calc ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * E 0 ℓ (τ + s)
                ≤ ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * B :=
                  Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left
                    (le_trans (le_abs_self _) (hB ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
                      0 (Nat.zero_le ℓ) _ hmem)) (W.w_nonneg ℓ)
              _ = B := by rw [← Finset.sum_mul, W.w_sum_one, one_mul]
          have h1 : avgNewbornUnobs W E (τ + s) *
              (-Real.exp (-L * s) * D (i' + 1) k' (τ + s)) ≤ B * fm :=
            le_trans (mul_le_mul_of_nonneg_left
              (hmax ⟨(i' + 1, k'), p.2.1, Nat.succ_le_of_lt hmlt⟩) havgE_nn)
              (mul_le_mul_of_nonneg_right havgE_le hpos.le)
          have havgD_le : -Real.exp (-L * s) * avgNewbornObsDensity W D (τ + s) ≤ fm := by
            have heq : -Real.exp (-L * s) * avgNewbornObsDensity W D (τ + s) =
                ∑ ℓ ∈ Finset.range (W.maxDeg + 1), if hℓ : ℓ ≤ W.maxDeg then
                  W.w ℓ * f ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩ s else 0 := by
              rw [avgNewbornObsDensity_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
              simp only [hℓ', ↓reduceDIte]; dsimp only [f]; ring
            rw [heq]
            calc ∑ ℓ ∈ Finset.range (W.maxDeg + 1),
                    (if hℓ : ℓ ≤ W.maxDeg then W.w ℓ * f ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩ s else 0)
                ≤ ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * fm :=
                  Finset.sum_le_sum fun ℓ hℓ => by
                    have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
                    simp only [hℓ', ↓reduceDIte]
                    exact mul_le_mul_of_nonneg_left
                      (hmax ⟨(0, ℓ), hℓ', Nat.zero_le ℓ⟩) (W.w_nonneg ℓ)
              _ = fm := by rw [← Finset.sum_mul, W.w_sum_one, one_mul]
          have hE_nn : 0 ≤ E (i' + 1) k' (τ + s) :=
            hE_nonneg k' p.2.1 (i' + 1) (Nat.succ_le_succ hmlt.le) _ hτs
          have hE_le : E (i' + 1) k' (τ + s) ≤ B :=
            le_trans (le_abs_self _) (hB k' p.2.1 (i' + 1) (Nat.succ_le_of_lt hmlt) _ hmem)
          have h2 : E (i' + 1) k' (τ + s) *
              (-Real.exp (-L * s) * avgNewbornObsDensity W D (τ + s)) ≤ B * fm :=
            le_trans (mul_le_mul_of_nonneg_left havgD_le hE_nn)
              (mul_le_mul_of_nonneg_right hE_le hpos.le)
          rw [show -Real.exp (-L * s) * (θ.infRate k' i' * avgNewbornUnobs W E (τ + s) *
                  D (i' + 1) k' (τ + s) +
                θ.infRate k' i' * E (i' + 1) k' (τ + s) * avgNewbornObsDensity W D (τ + s)) =
              θ.infRate k' i' * (avgNewbornUnobs W E (τ + s) *
                  (-Real.exp (-L * s) * D (i' + 1) k' (τ + s)) +
                E (i' + 1) k' (τ + s) *
                  (-Real.exp (-L * s) * avgNewbornObsDensity W D (τ + s))) by ring]
          have hsum := add_le_add h1 h2
          have hmul := mul_le_mul_of_nonneg_left hsum (θ.infRate_nonneg k' i')
          have hdeg := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (infRate_le_maxDeg_mul' θ (i := i') p.2.1) hB_nn) zero_le_two) hpos.le
          linarith
      have hexit := θ.exitRate_pos k' i'
      rw [show f' p s = -(θ.exitRate k' i' + L) * fm + -Real.exp (-L * s) *
          (θ.infRate k' i' * avgNewbornUnobs W E (τ + s) * D (i' + 1) k' (τ + s) +
            θ.infRate k' i' * E (i' + 1) k' (τ + s) * avgNewbornObsDensity W D (τ + s)) by
        dsimp only [f, f', fm, i', k']; ring]
      dsimp only [L]; nlinarith)
    ⟨(i, k), hk, hi⟩ T (right_mem_Icc.mpr hT)
  dsimp only [f] at hle; rw [show τ + T = t by dsimp only [T]; ring] at hle
  have hexp_pos : 0 < Real.exp (-L * T) := Real.exp_pos _; nlinarith

/-- Global existence of a solution `D` to `IsRandomBranchSol W θ c τ E D` for arbitrary `τ : ℝ`
whenever `E` is continuous on `[τ, ∞)`, constructed via
`ODE.existsUnique_isGlobalODESolutionIciOn` from `PaperLib.Analysis.ODE.HilbertAsymptotics`. -/
theorem exists_isRandomBranchSol_of_continuousOn (W : DegreeDist) (θ : BranchingParams)
    (c : ℕ → ℕ → ℝ) (τ : ℝ) {E : ℕ → ℕ → ℝ → ℝ}
    (hE_cont : ∀ k ≤ W.maxDeg, ∀ i ≤ k + 1, ContinuousOn (E i k) (Ici τ)) :
    ∃ D : ℕ → ℕ → ℝ → ℝ, IsRandomBranchSol W θ c τ E D := by
  let avgObs : (SupportedPair W → ℝ) → ℝ := fun x =>
    ∑ ℓ ∈ Finset.range (W.maxDeg + 1),
      if hℓ : ℓ ≤ W.maxDeg then W.w ℓ * x ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩ else 0
  let f : ℝ → (SupportedPair W → ℝ) → (SupportedPair W → ℝ) := fun t x p =>
    if h : p.1.1 < p.1.2 then
      -θ.exitRate p.1.2 p.1.1 * x p +
        θ.infRate p.1.2 p.1.1 * avgNewbornUnobs W E t *
          x ⟨(p.1.1 + 1, p.1.2), p.2.1, Nat.succ_le_of_lt h⟩ +
        θ.infRate p.1.2 p.1.1 * E (p.1.1 + 1) p.1.2 t * avgObs x
    else -θ.exitRate p.1.2 p.1.2 * x p
  let B : ℝ → ℝ := fun t => ∑ q : SupportedPair W, |E q.1.1 q.1.2 t|
  let L : ℝ → ℝ := fun t => θ.γ + (W.maxDeg : ℝ) * θ.β * (1 + 2 * B t)
  have hB_nn : ∀ t : ℝ, 0 ≤ B t := fun t => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_le : ∀ (q : SupportedPair W) (t : ℝ), |E q.1.1 q.1.2 t| ≤ B t := fun q t =>
    Finset.single_le_sum (f := fun r : SupportedPair W => |E r.1.1 r.1.2 t|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
  have hB_cont : ContinuousOn B (Ici τ) := by
    suffices h : ∀ S : Finset (SupportedPair W),
        ContinuousOn (fun t => ∑ q ∈ S, |E q.1.1 q.1.2 t|) (Ici τ) from h Finset.univ
    intro S; induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousOn_const
    | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hE_cont a.1.2 a.2.1 a.1.1 (Nat.le_succ_of_le a.2.2)).abs).add ih
  have hL_cont : ContinuousOn L (Ici τ) := continuousOn_const.add
    (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hB_cont)))
  have havgE_cont : ContinuousOn (avgNewbornUnobs W E) (Ici τ) :=
    avgNewbornUnobs_continuousOn W fun ℓ hℓ => hE_cont ℓ hℓ 0 (Nat.zero_le _)
  have hf_cont : ∀ u : SupportedPair W → ℝ, ContinuousOn (fun t => f t u) (Ici τ) := fun u =>
    continuousOn_pi.mpr fun p => by
      dsimp only [f]; split_ifs with hp
      · exact (continuousOn_const.add ((continuousOn_const.mul havgE_cont).mul
          continuousOn_const)).add ((continuousOn_const.mul
            (hE_cont p.1.2 p.2.1 (p.1.1 + 1) (Nat.succ_le_succ hp.le))).mul continuousOn_const)
      · exact continuousOn_const
  have hf_lip : ∀ t ∈ Ici τ, ∀ u v : SupportedPair W → ℝ, ‖f t u - f t v‖ ≤ L t * ‖u - v‖ := by
    intro t _ u v
    have hL_nn : 0 ≤ L t := add_nonneg θ.γ_pos.le
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) θ.β_nonneg) (by linarith [hB_nn t]))
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn (norm_nonneg _))).mpr fun p => ?_
    have hcomp : ∀ q : SupportedPair W, |u q - v q| ≤ ‖u - v‖ := fun q => by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u - v) q
    have havgObs_lip : |avgObs u - avgObs v| ≤ ‖u - v‖ := by
      have hdiff : avgObs u - avgObs v = ∑ ℓ ∈ Finset.range (W.maxDeg + 1),
          if hℓ : ℓ ≤ W.maxDeg then
            W.w ℓ * (u ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩ - v ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩)
          else 0 := by
        dsimp only [avgObs]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        simp only [hℓ', ↓reduceDIte]; ring
      rw [hdiff]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ ℓ ∈ Finset.range (W.maxDeg + 1), |if hℓ : ℓ ≤ W.maxDeg then
              W.w ℓ * (u ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩ - v ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩) else 0|
          ≤ ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * ‖u - v‖ :=
            Finset.sum_le_sum fun ℓ hℓ => by
              have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
              simp only [hℓ', ↓reduceDIte, abs_mul, abs_of_nonneg (W.w_nonneg ℓ)]
              exact mul_le_mul_of_nonneg_left (hcomp ⟨(0, ℓ), hℓ', Nat.zero_le ℓ⟩) (W.w_nonneg ℓ)
        _ = ‖u - v‖ := by rw [← Finset.sum_mul, W.w_sum_one, one_mul]
    have havgE_le : |avgNewbornUnobs W E t| ≤ B t := by
      rw [avgNewbornUnobs_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ ℓ ∈ Finset.range (W.maxDeg + 1), |W.w ℓ * E 0 ℓ t|
          ≤ ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * B t :=
            Finset.sum_le_sum fun ℓ hℓ => by
              have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
              rw [abs_mul, abs_of_nonneg (W.w_nonneg ℓ)]
              exact mul_le_mul_of_nonneg_left
                (hB_le ⟨(0, ℓ), hℓ', Nat.zero_le ℓ⟩ t) (W.w_nonneg ℓ)
        _ = B t := by rw [← Finset.sum_mul, W.w_sum_one, one_mul]
    rw [Pi.sub_apply, Real.norm_eq_abs]; dsimp only [f]; split_ifs with hp
    · set q1 : SupportedPair W := ⟨(p.1.1 + 1, p.1.2), p.2.1, Nat.succ_le_of_lt hp⟩
      rw [show (-θ.exitRate p.1.2 p.1.1 * u p +
            θ.infRate p.1.2 p.1.1 * avgNewbornUnobs W E t * u q1 +
            θ.infRate p.1.2 p.1.1 * E (p.1.1 + 1) p.1.2 t * avgObs u) -
          (-θ.exitRate p.1.2 p.1.1 * v p +
            θ.infRate p.1.2 p.1.1 * avgNewbornUnobs W E t * v q1 +
            θ.infRate p.1.2 p.1.1 * E (p.1.1 + 1) p.1.2 t * avgObs v) =
          (-θ.exitRate p.1.2 p.1.1 * (u p - v p) +
            θ.infRate p.1.2 p.1.1 * avgNewbornUnobs W E t * (u q1 - v q1)) +
            θ.infRate p.1.2 p.1.1 * E (p.1.1 + 1) p.1.2 t * (avgObs u - avgObs v) by ring]
      have hmβ : 0 ≤ (W.maxDeg : ℝ) * θ.β := mul_nonneg (Nat.cast_nonneg _) θ.β_nonneg
      have h1 : |-θ.exitRate p.1.2 p.1.1 * (u p - v p)| ≤
          (θ.γ + (W.maxDeg : ℝ) * θ.β) * ‖u - v‖ := by
        rw [abs_mul, abs_neg, abs_of_nonneg (θ.exitRate_pos p.1.2 p.1.1).le]
        exact mul_le_mul (exitRate_le_add_maxDeg' θ p.2.1) (hcomp p) (abs_nonneg _)
          (add_nonneg θ.γ_pos.le hmβ)
      have h2 : |θ.infRate p.1.2 p.1.1 * avgNewbornUnobs W E t * (u q1 - v q1)| ≤
          ((W.maxDeg : ℝ) * θ.β * B t) * ‖u - v‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (θ.infRate_nonneg p.1.2 p.1.1)]
        exact mul_le_mul (mul_le_mul (infRate_le_maxDeg_mul' θ p.2.1) havgE_le
            (abs_nonneg _) hmβ) (hcomp q1) (abs_nonneg _) (mul_nonneg hmβ (hB_nn t))
      have h3 : |θ.infRate p.1.2 p.1.1 * E (p.1.1 + 1) p.1.2 t * (avgObs u - avgObs v)| ≤
          ((W.maxDeg : ℝ) * θ.β * B t) * ‖u - v‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (θ.infRate_nonneg p.1.2 p.1.1)]
        exact mul_le_mul (mul_le_mul (infRate_le_maxDeg_mul' θ p.2.1) (hB_le q1 t)
            (abs_nonneg _) hmβ) havgObs_lip (abs_nonneg _) (mul_nonneg hmβ (hB_nn t))
      exact (le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _)
        (add_le_add h1 h2)) h3)).trans_eq (by dsimp only [L]; ring)
    · rw [show (-θ.exitRate p.1.2 p.1.2 * u p) - (-θ.exitRate p.1.2 p.1.2 * v p) =
          -θ.exitRate p.1.2 p.1.2 * (u p - v p) by ring,
        abs_mul, abs_neg, BranchingParams.exitRate_self, abs_of_nonneg θ.γ_pos.le]
      exact le_trans (mul_le_mul_of_nonneg_left (hcomp p) θ.γ_pos.le)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) θ.β_nonneg) (by linarith [hB_nn t])))
          (norm_nonneg _))
  let x₀ : SupportedPair W → ℝ := fun p => c p.1.1 p.1.2
  obtain ⟨x, hx, -⟩ := ODE.existsUnique_isGlobalODESolutionIciOn hL_cont hf_cont hf_lip x₀
  rcases ODE.isGlobalODESolutionIciOn_iff.mp hx with ⟨hx_cont, hx_init, hx_deriv⟩
  let D : ℕ → ℕ → ℝ → ℝ := fun i k t =>
    if h : k ≤ W.maxDeg ∧ i ≤ k then x t ⟨(i, k), h⟩ else 0
  have hD_fun : ∀ {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k),
      D i k = fun s => x s ⟨(i, k), hk, hi⟩ := fun hk hi => by ext s; simp [D, hk, hi]
  refine ⟨D, fun k _ t _ => by simp [D],
    fun k hk i hi => by simp [D, hk, hi, congrFun hx_init, x₀],
    fun k hk i hi => ?_, fun k hk i hi t ht => ?_⟩
  · rw [hD_fun hk hi]
    exact (continuous_apply ⟨(i, k), hk, hi⟩).continuousOn.comp hx_cont (mapsTo_univ _ _)
  · have hd : HasDerivWithinAt (D i k) (f t (x t) ⟨(i, k), hk, hi⟩) (Ici τ) t := by
      rw [hD_fun hk hi]; exact hasDerivWithinAt_pi.mp (hx_deriv t ht) ⟨(i, k), hk, hi⟩
    have havgObs_eq : avgObs (x t) = avgNewbornObsDensity W D t := by
      dsimp only [avgObs]; rw [avgNewbornObsDensity_def]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      simp only [hℓ', ↓reduceDIte, D, Nat.zero_le, and_self]
    rcases lt_or_eq_of_le hi with hlt | hik
    · simpa [f, hlt, D, hk, hi, Nat.succ_le_of_lt hlt, havgObs_eq] using hd
    · subst hik
      simpa [f, D, hk, show ¬ i + 1 ≤ i by omega, BranchingParams.infRate_self] using hd

/-- Global existence of a solution `D` to `IsRandomBranchSol W θ c τ (randomUnobs W θ) D`
for `0 ≤ τ`. -/
theorem exists_isRandomBranchSol (W : DegreeDist) (θ : BranchingParams) (c : ℕ → ℕ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ D : ℕ → ℕ → ℝ → ℝ, IsRandomBranchSol W θ c τ (randomUnobs W θ) D :=
  exists_isRandomBranchSol_of_continuousOn W θ c τ fun _ hk _ hi =>
    (randomUnobs_continuousOn W θ hk hi).mono (Ici_subset_Ici.mpr hτ)

/-! ### Canonical Random-Degree Branch Solution `randomBranchSol` -/

/-- Canonical global solution `D_{(i, k)}(t)` (`i ≤ k ≤ W.maxDeg`, `t ≥ τ ≥ 0`) of the
random-degree branch density ODE system with initial condition `c i k` at time `τ`. -/
def randomBranchSol (W : DegreeDist) (θ : BranchingParams) (c : ℕ → ℕ → ℝ) (τ : ℝ)
    (i k : ℕ) (t : ℝ) : ℝ :=
  if hτ : 0 ≤ τ then Classical.choose (exists_isRandomBranchSol W θ c hτ) i k t else 0

/-- `randomBranchSol W θ c τ` satisfies `IsRandomBranchSol W θ c τ (randomUnobs W θ)` when
`0 ≤ τ`. -/
theorem randomBranchSol_spec (W : DegreeDist) (θ : BranchingParams) (c : ℕ → ℕ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsRandomBranchSol W θ c τ (randomUnobs W θ) (randomBranchSol W θ c τ) := by
  have heq : randomBranchSol W θ c τ = Classical.choose (exists_isRandomBranchSol W θ c hτ) := by
    ext i k t; unfold randomBranchSol; simp [hτ]
  rw [heq]; exact Classical.choose_spec (exists_isRandomBranchSol W θ c hτ)

/-- Any solution `D` to `IsRandomBranchSol W θ c τ (randomUnobs W θ) D` agrees with
`randomBranchSol W θ c τ` on `[τ, ∞)` when `0 ≤ τ`. -/
theorem randomBranchSol_eq_of_sol {W : DegreeDist} {θ : BranchingParams} {c : ℕ → ℕ → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {D : ℕ → ℕ → ℝ → ℝ}
    (hD : IsRandomBranchSol W θ c τ (randomUnobs W θ) D)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    randomBranchSol W θ c τ i k t = D i k t :=
  eq_of_isRandomBranchSol (fun _ hk' _ hi' =>
      (randomUnobs_continuousOn W θ hk' hi').mono (Ici_subset_Ici.mpr hτ))
    (randomBranchSol_spec W θ c hτ) hD hk hi ht

/-- Boundary condition `randomBranchSol W θ c τ (k + 1) k t = 0` for `0 ≤ τ ≤ t` and
`k ≤ W.maxDeg`. -/
theorem randomBranchSol_boundary (W : DegreeDist) (θ : BranchingParams) (c : ℕ → ℕ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k : ℕ} (hk : k ≤ W.maxDeg) {t : ℝ} (ht : τ ≤ t) :
    randomBranchSol W θ c τ (k + 1) k t = 0 :=
  (randomBranchSol_spec W θ c hτ).boundary hk ht

/-- Initial condition `randomBranchSol W θ c τ i k τ = c i k` for `0 ≤ τ` and
`i ≤ k ≤ W.maxDeg`. -/
theorem randomBranchSol_at_tau (W : DegreeDist) (θ : BranchingParams) (c : ℕ → ℕ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) :
    randomBranchSol W θ c τ i k τ = c i k :=
  (randomBranchSol_spec W θ c hτ).initial hk hi

/-- Continuity of `randomBranchSol W θ c τ i k` on `[τ, ∞)` for `0 ≤ τ`, `k ≤ W.maxDeg`,
`i ≤ k + 1`. -/
theorem randomBranchSol_continuousOn (W : DegreeDist) (θ : BranchingParams) (c : ℕ → ℕ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k + 1) :
    ContinuousOn (randomBranchSol W θ c τ i k) (Ici τ) :=
  (randomBranchSol_spec W θ c hτ).continuousOn hk hi

/-- Right-derivative ODE relation for `randomBranchSol W θ c τ` within `[τ, ∞)`. -/
theorem randomBranchSol_hasDerivWithinAt (W : DegreeDist) (θ : BranchingParams) (c : ℕ → ℕ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    HasDerivWithinAt (randomBranchSol W θ c τ i k)
      (-θ.exitRate k i * randomBranchSol W θ c τ i k t +
        θ.infRate k i * avgNewbornUnobs W (randomUnobs W θ) t *
          randomBranchSol W θ c τ (i + 1) k t +
        θ.infRate k i * randomUnobs W θ (i + 1) k t *
          avgNewbornObsDensity W (randomBranchSol W θ c τ) t) (Ici τ) t :=
  (randomBranchSol_spec W θ c hτ).hasDerivWithinAt hk hi ht

/-- Two-sided derivative ODE relation for `randomBranchSol W θ c τ` at interior times `τ < t`. -/
theorem randomBranchSol_hasDerivAt (W : DegreeDist) (θ : BranchingParams) (c : ℕ → ℕ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ < t) :
    HasDerivAt (randomBranchSol W θ c τ i k)
      (-θ.exitRate k i * randomBranchSol W θ c τ i k t +
        θ.infRate k i * avgNewbornUnobs W (randomUnobs W θ) t *
          randomBranchSol W θ c τ (i + 1) k t +
        θ.infRate k i * randomUnobs W θ (i + 1) k t *
          avgNewbornObsDensity W (randomBranchSol W θ c τ) t) t :=
  (randomBranchSol_spec W θ c hτ).hasDerivAt hk hi ht

/-- Closed-form saturated evaluation for `randomBranchSol W θ c τ k k t`. -/
theorem randomBranchSol_sat (W : DegreeDist) (θ : BranchingParams) (c : ℕ → ℕ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k : ℕ} (hk : k ≤ W.maxDeg) {t : ℝ} (ht : τ ≤ t) :
    randomBranchSol W θ c τ k k t = c k k * Real.exp (-θ.exitRate k k * (t - τ)) :=
  (randomBranchSol_spec W θ c hτ).eq_sat hk ht

/-- Non-negativity of `randomBranchSol W θ c τ i k t` when `c` is non-negative on
`i ≤ k ≤ W.maxDeg`. -/
theorem randomBranchSol_nonneg (W : DegreeDist) (θ : BranchingParams) {c : ℕ → ℕ → ℝ}
    (hc : ∀ k ≤ W.maxDeg, ∀ i ≤ k, 0 ≤ c i k) {τ : ℝ} (hτ : 0 ≤ τ)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    0 ≤ randomBranchSol W θ c τ i k t :=
  (randomBranchSol_spec W θ c hτ).nonneg
    (fun k' hk' i' hi' => (randomUnobs_continuousOn W θ hk' hi').mono (Ici_subset_Ici.mpr hτ))
    (fun k' hk' i' hi' u hu => by
      rcases Nat.lt_or_eq_of_le hi' with hlt | rfl
      · exact randomUnobs_nonneg W θ hk' (Nat.lt_succ_iff.mp hlt) (le_trans hτ hu)
      · rw [randomUnobs_boundary W θ hk' (le_trans hτ hu)])
    hc hk hi ht

/-- Homogeneity under scalar multiplication of the initial condition for `randomBranchSol`. -/
theorem randomBranchSol_const_mul (W : DegreeDist) (θ : BranchingParams) (a : ℝ)
    (c : ℕ → ℕ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : τ ≤ t) :
    randomBranchSol W θ (fun i' k' => a * c i' k') τ i k t =
      a * randomBranchSol W θ c τ i k t :=
  randomBranchSol_eq_of_sol hτ ((randomBranchSol_spec W θ c hτ).const_mul a) hk hi ht

/-- Additivity in the initial condition for `randomBranchSol`. -/
theorem randomBranchSol_add (W : DegreeDist) (θ : BranchingParams) (c₁ c₂ : ℕ → ℕ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    randomBranchSol W θ (fun i' k' => c₁ i' k' + c₂ i' k') τ i k t =
      randomBranchSol W θ c₁ τ i k t + randomBranchSol W θ c₂ τ i k t :=
  randomBranchSol_eq_of_sol hτ
    ((randomBranchSol_spec W θ c₁ hτ).add (randomBranchSol_spec W θ c₂ hτ)) hk hi ht

/-- Congruence in the initial condition on `i ≤ k ≤ W.maxDeg` for `randomBranchSol`. -/
theorem randomBranchSol_congr_init (W : DegreeDist) (θ : BranchingParams)
    {c₁ c₂ : ℕ → ℕ → ℝ} (hc : ∀ k ≤ W.maxDeg, ∀ i ≤ k, c₁ i k = c₂ i k)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    randomBranchSol W θ c₁ τ i k t = randomBranchSol W θ c₂ τ i k t :=
  (randomBranchSol_eq_of_sol hτ ((randomBranchSol_spec W θ c₁ hτ).congr_init hc) hk hi ht).symm

/-- Exponential lower bound
`c i k * exp (-exitRate k i * (t - τ)) ≤ randomBranchSol W θ c τ i k t`
for non-negative initial conditions `c`, `0 ≤ τ ≤ t`, and `i ≤ k ≤ W.maxDeg`. -/
theorem randomBranchSol_exp_neg_mul_le (W : DegreeDist) (θ : BranchingParams) {c : ℕ → ℕ → ℝ}
    (hc : ∀ k' ≤ W.maxDeg, ∀ i' ≤ k', 0 ≤ c i' k') {τ : ℝ} (hτ : 0 ≤ τ)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    c i k * Real.exp (-θ.exitRate k i * (t - τ)) ≤ randomBranchSol W θ c τ i k t := by
  let D := randomBranchSol W θ c τ
  let r := θ.exitRate k i
  let g : ℝ → ℝ := fun s => Real.exp (r * s) * D i k s
  let g' : ℝ → ℝ := fun s => Real.exp (r * s) *
    (θ.infRate k i * avgNewbornUnobs W (randomUnobs W θ) s * D (i + 1) k s +
      θ.infRate k i * randomUnobs W θ (i + 1) k s * avgNewbornObsDensity W D s)
  have hg'_cont : ContinuousOn g' (Icc τ t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (((continuousOn_const.mul ((randomUnobs_avgNewborn_continuousOn W θ).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ)))).mul
          ((randomBranchSol_continuousOn W θ c hτ hk (Nat.succ_le_succ hi)).mono
            Icc_subset_Ici_self)).add
        ((continuousOn_const.mul ((randomUnobs_continuousOn W θ hk
            (Nat.succ_le_succ hi)).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ)))).mul
          ((avgNewbornObsDensity_continuousOn W fun ℓ hℓ =>
            randomBranchSol_continuousOn W θ c hτ hℓ (Nat.zero_le (ℓ + 1))).mono
              Icc_subset_Ici_self)))
  have hg'_int : IntervalIntegrable g' volume τ t := by
    rw [← uIcc_of_le ht] at hg'_cont; exact hg'_cont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := g) ht
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((randomBranchSol_continuousOn W θ c hτ hk (Nat.le_succ_of_le hi)).mono
        Icc_subset_Ici_self))
    (fun s hs => by
      refine ((hasDerivAt_exp_mul'' r s).mul
        (randomBranchSol_hasDerivAt W θ c hτ hk hi hs.1)).congr_deriv ?_
      dsimp only [g', r]; ring) hg'_int
  have hint_nn : 0 ≤ ∫ s in τ..t, g' s := intervalIntegral.integral_nonneg ht fun s hs => by
    have hs_nn : 0 ≤ s := le_trans hτ hs.1
    have hD1_nn : 0 ≤ D (i + 1) k s := by
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact randomBranchSol_nonneg W θ hc hτ hk (Nat.succ_le_of_lt hlt) hs.1
      · dsimp only [D]; rw [randomBranchSol_boundary W θ c hτ hk hs.1]
    have hE1_nn : 0 ≤ randomUnobs W θ (i + 1) k s := by
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact randomUnobs_nonneg W θ hk (Nat.succ_le_of_lt hlt) hs_nn
      · rw [randomUnobs_boundary W θ hk hs_nn]
    have havgD_nn : 0 ≤ avgNewbornObsDensity W D s :=
      avgNewbornObsDensity_nonneg W fun ℓ hℓ =>
        randomBranchSol_nonneg W θ hc hτ hℓ (Nat.zero_le ℓ) hs.1
    exact mul_nonneg (Real.exp_nonneg _) (add_nonneg
      (mul_nonneg (mul_nonneg (θ.infRate_nonneg k i) (randomUnobs_avgNewborn_nonneg W θ hs_nn))
        hD1_nn)
      (mul_nonneg (mul_nonneg (θ.infRate_nonneg k i) hE1_nn) havgD_nn))
  have hgτ : g τ = Real.exp (r * τ) * c i k := by
    simp [g, D, randomBranchSol_at_tau W θ c hτ hk hi]
  have hgt : Real.exp (r * τ) * c i k ≤ Real.exp (r * t) * D i k t := by linarith
  calc c i k * Real.exp (-r * (t - τ))
      = Real.exp (-r * t) * (Real.exp (r * τ) * c i k) := by
        rw [show Real.exp (-r * t) * (Real.exp (r * τ) * c i k) =
            c i k * (Real.exp (-r * t) * Real.exp (r * τ)) by ring, ← Real.exp_add]
        congr 2; ring
    _ ≤ Real.exp (-r * t) * (Real.exp (r * t) * D i k t) :=
        mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
    _ = D i k t := by rw [← mul_assoc, ← Real.exp_add]; simp

/-! ### Random-Degree Single-Tip Observation Density (`prop:random-D`, `eq:D_random`) -/

/-- A family `D : ℕ → ℕ → ℝ → ℝ` solves the random-degree single-tip observation density ODE
system (`eq:D_random` in Proposition `prop:random-D` of `arXiv:2606.19405v1`) on `[τ, ∞)` with
target tip type `j`. -/
def IsRandomObsDensitySol (W : DegreeDist) (θ : BranchingParams) (j : ℕ) (τ : ℝ)
    (E D : ℕ → ℕ → ℝ → ℝ) : Prop :=
  IsRandomBranchSol W θ (fun i _ => θ.σ * typeIndicator i j) τ E D

/-- Defining equivalence for `IsRandomObsDensitySol`. -/
theorem isRandomObsDensitySol_def (W : DegreeDist) (θ : BranchingParams) (j : ℕ) (τ : ℝ)
    (E D : ℕ → ℕ → ℝ → ℝ) :
    IsRandomObsDensitySol W θ j τ E D ↔
      IsRandomBranchSol W θ (fun i _ => θ.σ * typeIndicator i j) τ E D := by
  unfold IsRandomObsDensitySol; rfl

/-- Canonical global solution `D^{(i, k)}_j(t)` (`i ≤ k ≤ W.maxDeg`, `t ≥ τ ≥ 0`) of the
random-degree single-tip observation density ODE system (`eq:D_random`). -/
def randomObsDensity (W : DegreeDist) (θ : BranchingParams) (j : ℕ) (τ : ℝ)
    (i k : ℕ) (t : ℝ) : ℝ :=
  randomBranchSol W θ (fun i _ => θ.σ * typeIndicator i j) τ i k t

/-- Defining equality for `randomObsDensity`. -/
theorem randomObsDensity_def (W : DegreeDist) (θ : BranchingParams) (j : ℕ) (τ : ℝ)
    (i k : ℕ) (t : ℝ) :
    randomObsDensity W θ j τ i k t =
      randomBranchSol W θ (fun i' _ => θ.σ * typeIndicator i' j) τ i k t := by
  unfold randomObsDensity; rfl

/-- `randomObsDensity W θ j τ` satisfies `IsRandomObsDensitySol W θ j τ (randomUnobs W θ)`
when `0 ≤ τ`. -/
theorem randomObsDensity_spec (W : DegreeDist) (θ : BranchingParams) (j : ℕ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    IsRandomObsDensitySol W θ j τ (randomUnobs W θ) (randomObsDensity W θ j τ) := by
  rw [isRandomObsDensitySol_def, show randomObsDensity W θ j τ =
    randomBranchSol W θ (fun i _ => θ.σ * typeIndicator i j) τ from by
      ext i k t; exact randomObsDensity_def W θ j τ i k t]
  exact randomBranchSol_spec W θ _ hτ

/-- Any solution `D` to `IsRandomObsDensitySol W θ j τ (randomUnobs W θ) D` agrees with
`randomObsDensity W θ j τ` on `[τ, ∞)` when `0 ≤ τ`. -/
theorem randomObsDensity_eq_of_sol {W : DegreeDist} {θ : BranchingParams} {j : ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) {D : ℕ → ℕ → ℝ → ℝ}
    (hD : IsRandomObsDensitySol W θ j τ (randomUnobs W θ) D)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    randomObsDensity W θ j τ i k t = D i k t := by
  rw [randomObsDensity_def]
  exact randomBranchSol_eq_of_sol hτ ((isRandomObsDensitySol_def W θ j τ _ D).mp hD) hk hi ht

/-- Boundary condition `randomObsDensity W θ j τ (k + 1) k t = 0` for `0 ≤ τ ≤ t` and
`k ≤ W.maxDeg`. -/
theorem randomObsDensity_boundary (W : DegreeDist) (θ : BranchingParams) (j : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k : ℕ} (hk : k ≤ W.maxDeg) {t : ℝ} (ht : τ ≤ t) :
    randomObsDensity W θ j τ (k + 1) k t = 0 :=
  (randomObsDensity_spec W θ j hτ).boundary hk ht

/-- Initial condition `randomObsDensity W θ j τ i k τ = σ * χ_i(j)` for `0 ≤ τ` and
`i ≤ k ≤ W.maxDeg`. -/
theorem randomObsDensity_at_tau (W : DegreeDist) (θ : BranchingParams) (j : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) :
    randomObsDensity W θ j τ i k τ = θ.σ * typeIndicator i j :=
  (randomObsDensity_spec W θ j hτ).initial hk hi

/-- Continuity of `randomObsDensity W θ j τ i k` on `[τ, ∞)` for `0 ≤ τ`, `k ≤ W.maxDeg`,
`i ≤ k + 1`. -/
theorem randomObsDensity_continuousOn (W : DegreeDist) (θ : BranchingParams) (j : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k + 1) :
    ContinuousOn (randomObsDensity W θ j τ i k) (Ici τ) :=
  (randomObsDensity_spec W θ j hτ).continuousOn hk hi

/-- Right-derivative ODE relation for `randomObsDensity W θ j τ` within `[τ, ∞)`. -/
theorem randomObsDensity_hasDerivWithinAt (W : DegreeDist) (θ : BranchingParams) (j : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    HasDerivWithinAt (randomObsDensity W θ j τ i k)
      (-θ.exitRate k i * randomObsDensity W θ j τ i k t +
        θ.infRate k i * avgNewbornUnobs W (randomUnobs W θ) t *
          randomObsDensity W θ j τ (i + 1) k t +
        θ.infRate k i * randomUnobs W θ (i + 1) k t *
          avgNewbornObsDensity W (randomObsDensity W θ j τ) t) (Ici τ) t :=
  (randomObsDensity_spec W θ j hτ).hasDerivWithinAt hk hi ht

/-- Two-sided derivative ODE relation for `randomObsDensity W θ j τ` at interior times
`τ < t`. -/
theorem randomObsDensity_hasDerivAt (W : DegreeDist) (θ : BranchingParams) (j : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ < t) :
    HasDerivAt (randomObsDensity W θ j τ i k)
      (-θ.exitRate k i * randomObsDensity W θ j τ i k t +
        θ.infRate k i * avgNewbornUnobs W (randomUnobs W θ) t *
          randomObsDensity W θ j τ (i + 1) k t +
        θ.infRate k i * randomUnobs W θ (i + 1) k t *
          avgNewbornObsDensity W (randomObsDensity W θ j τ) t) t :=
  (randomObsDensity_spec W θ j hτ).hasDerivAt hk hi ht

/-- Closed-form saturated evaluation
`randomObsDensity W θ j τ k k t = fixedObsDensitySat θ k j τ t`
for `0 ≤ τ ≤ t` and `k ≤ W.maxDeg`. -/
theorem randomObsDensity_sat (W : DegreeDist) (θ : BranchingParams) (j : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k : ℕ} (hk : k ≤ W.maxDeg) {t : ℝ} (ht : τ ≤ t) :
    randomObsDensity W θ j τ k k t = fixedObsDensitySat θ k j τ t := by
  rw [randomObsDensity_def, randomBranchSol_sat W θ _ hτ hk ht, fixedObsDensitySat_def]; ring

/-- Vanishing of the saturated density `randomObsDensity W θ j τ k k t = 0` for `j ≠ k`. -/
theorem randomObsDensity_sat_of_ne (W : DegreeDist) (θ : BranchingParams) {j k : ℕ} (hj : j ≠ k)
    {τ : ℝ} (hτ : 0 ≤ τ) (hk : k ≤ W.maxDeg) {t : ℝ} (ht : τ ≤ t) :
    randomObsDensity W θ j τ k k t = 0 := by
  rw [randomObsDensity_sat W θ j hτ hk ht, fixedObsDensitySat_eq_zero_of_ne θ k hj τ t]

/-- Non-negativity `0 ≤ randomObsDensity W θ j τ i k t` for `0 ≤ τ ≤ t` and `i ≤ k ≤ W.maxDeg`. -/
theorem randomObsDensity_nonneg (W : DegreeDist) (θ : BranchingParams) (j : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : τ ≤ t) :
    0 ≤ randomObsDensity W θ j τ i k t := by
  rw [randomObsDensity_def]
  exact randomBranchSol_nonneg W θ
    (fun _ _ i' _ => mul_nonneg θ.σ_nonneg (typeIndicator_nonneg i' j)) hτ hk hi ht

/-- Diagonal strict positivity `0 < randomObsDensity W θ j τ j k t` when `0 < θ.σ`,
`0 ≤ τ ≤ t`, and `j ≤ k ≤ W.maxDeg`. -/
theorem randomObsDensity_diag_pos (W : DegreeDist) (θ : BranchingParams) {j k : ℕ}
    (hσ : 0 < θ.σ) {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : τ ≤ t)
    (hj : j ≤ k) (hk : k ≤ W.maxDeg) :
    0 < randomObsDensity W θ j τ j k t := by
  rw [randomObsDensity_def]
  have hlb := randomBranchSol_exp_neg_mul_le W θ
    (fun _ _ i' _ => mul_nonneg θ.σ_nonneg (typeIndicator_nonneg i' j)) hτ hk hj ht
  simp only [typeIndicator_self, mul_one] at hlb
  exact lt_of_lt_of_le (mul_pos hσ (Real.exp_pos _)) hlb

private theorem randomObsDensity_pos_of_pos_rhs (W : DegreeDist) (θ : BranchingParams) (j : ℕ)
    {τ s' : ℝ} (hτ : 0 ≤ τ) (hs' : τ < s') {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i < k)
    (hrhs : 0 < θ.infRate k i * avgNewbornUnobs W (randomUnobs W θ) ((τ + s') / 2) *
        randomObsDensity W θ j τ (i + 1) k ((τ + s') / 2) +
      θ.infRate k i * randomUnobs W θ (i + 1) k ((τ + s') / 2) *
        avgNewbornObsDensity W (randomObsDensity W θ j τ) ((τ + s') / 2)) :
    0 < randomObsDensity W θ j τ i k s' := by
  let D := randomObsDensity W θ j τ
  let r := θ.exitRate k i
  let g : ℝ → ℝ := fun u => Real.exp (r * u) * D i k u
  let g' : ℝ → ℝ := fun u => Real.exp (r * u) *
    (θ.infRate k i * avgNewbornUnobs W (randomUnobs W θ) u * D (i + 1) k u +
      θ.infRate k i * randomUnobs W θ (i + 1) k u * avgNewbornObsDensity W D u)
  have hg'_cont : ContinuousOn g' (Icc τ s') :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (((continuousOn_const.mul ((randomUnobs_avgNewborn_continuousOn W θ).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ)))).mul
          ((randomObsDensity_continuousOn W θ j hτ hk (Nat.succ_le_succ hi.le)).mono
            Icc_subset_Ici_self)).add
        ((continuousOn_const.mul ((randomUnobs_continuousOn W θ hk
            (Nat.succ_le_succ hi.le)).mono
            (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ)))).mul
          ((avgNewbornObsDensity_continuousOn W fun ℓ hℓ =>
            randomObsDensity_continuousOn W θ j hτ hℓ (Nat.zero_le (ℓ + 1))).mono
              Icc_subset_Ici_self)))
  have hg'_int : IntervalIntegrable g' volume τ s' := by
    rw [← uIcc_of_le hs'.le] at hg'_cont; exact hg'_cont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := g) hs'.le
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((randomObsDensity_continuousOn W θ j hτ hk (Nat.le_succ_of_le hi.le)).mono
        Icc_subset_Ici_self))
    (fun u hu => by
      refine ((hasDerivAt_exp_mul'' r u).mul
        (randomObsDensity_hasDerivAt W θ j hτ hk hi.le hu.1)).congr_deriv ?_
      dsimp only [g', r]; ring) hg'_int
  have hg'_nn : ∀ u ∈ Ioc τ s', 0 ≤ g' u := fun u hu => by
    have hu_nn : 0 ≤ u := le_trans hτ hu.1.le
    exact mul_nonneg (Real.exp_nonneg _) (add_nonneg
      (mul_nonneg (mul_nonneg (θ.infRate_nonneg k i)
        (randomUnobs_avgNewborn_nonneg W θ hu_nn))
        (randomObsDensity_nonneg W θ j hτ hk (Nat.succ_le_of_lt hi) hu.1.le))
      (mul_nonneg (mul_nonneg (θ.infRate_nonneg k i)
        (randomUnobs_nonneg W θ hk (Nat.succ_le_of_lt hi) hu_nn))
        (avgNewbornObsDensity_nonneg W fun ℓ hℓ =>
          randomObsDensity_nonneg W θ j hτ hℓ (Nat.zero_le ℓ) hu.1.le)))
  let u₀ := (τ + s') / 2
  have hu₀_mem : u₀ ∈ Icc τ s' := ⟨by dsimp only [u₀]; linarith, by dsimp only [u₀]; linarith⟩
  have hg'_pos : 0 < g' u₀ := mul_pos (Real.exp_pos _) hrhs
  have hint_pos : 0 < ∫ u in τ..s', g' u :=
    intervalIntegral.integral_pos hs' hg'_cont hg'_nn ⟨u₀, hu₀_mem, hg'_pos⟩
  have hgτ_nn : 0 ≤ g τ :=
    mul_nonneg (Real.exp_nonneg _) (randomObsDensity_nonneg W θ j hτ hk hi.le le_rfl)
  have hgt_pos : 0 < g s' := by linarith
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hgt_pos

private theorem randomObsDensity_pos_of_le (W : DegreeDist) (θ : BranchingParams)
    (hβ : 0 < θ.β) (hσ : 0 < θ.σ) {j : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ {k m : ℕ}, k ≤ W.maxDeg → j ≤ k → m ≤ j → ∀ {s : ℝ}, τ < s →
      0 < randomObsDensity W θ j τ m k s := by
  intro k m hk hj hm s hs
  suffices h : ∀ d : ℕ, ∀ k' m' : ℕ, k' ≤ W.maxDeg → j ≤ k' → m' ≤ j → j - m' = d →
      ∀ s' : ℝ, τ < s' → 0 < randomObsDensity W θ j τ m' k' s' from
    h (j - m) k m hk hj hm rfl s hs
  intro d; induction d with
  | zero =>
    intro k' m' hk' hj' hm' hd s' hs'
    have hmj : m' = j := by omega
    subst hmj; exact randomObsDensity_diag_pos W θ hσ hτ hs'.le hj' hk'
  | succ d ih =>
    intro k' m' hk' hj' hm' hd s' hs'
    have hm_lt_j : m' < j := by omega
    have hm1_le_j : m' + 1 ≤ j := hm_lt_j
    have hm_lt_k : m' < k' := lt_of_lt_of_le hm_lt_j hj'
    let u₀ := (τ + s') / 2
    have hu₀_gt : τ < u₀ := by dsimp only [u₀]; linarith
    have hinf_pos : 0 < θ.infRate k' m' := by
      rw [BranchingParams.infRate_def]
      exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm_lt_k)) hβ
    refine randomObsDensity_pos_of_pos_rhs W θ j hτ hs' hk' hm_lt_k
      (add_pos_of_pos_of_nonneg ?_ ?_)
    · exact mul_pos (mul_pos hinf_pos (randomUnobs_avgNewborn_pos W θ (le_trans hτ hu₀_gt.le)))
        (ih k' (m' + 1) hk' hj' hm1_le_j (by omega) u₀ hu₀_gt)
    · exact mul_nonneg (mul_nonneg hinf_pos.le
        (randomUnobs_nonneg W θ hk' (Nat.succ_le_of_lt hm_lt_k) (le_trans hτ hu₀_gt.le)))
        (avgNewbornObsDensity_nonneg W fun ℓ hℓ =>
          randomObsDensity_nonneg W θ j hτ hℓ (Nat.zero_le ℓ) hu₀_gt.le)

/-- Strict positivity `0 < randomObsDensity W θ j τ i k t` for non-saturated types `i < k` at
`τ < t` when `0 < θ.β`, `0 < θ.σ`, `j ≤ k ≤ W.maxDeg`, and some supported degree `ℓ ≥ j` has
positive weight `0 < W.w ℓ`. -/
theorem randomObsDensity_pos (W : DegreeDist) (θ : BranchingParams)
    (hβ : 0 < θ.β) (hσ : 0 < θ.σ) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ < t)
    {i k j : ℕ} (hi : i < k) (hk : k ≤ W.maxDeg) (hj : j ≤ k)
    (hsupp : ∃ ℓ ≤ W.maxDeg, j ≤ ℓ ∧ 0 < W.w ℓ) :
    0 < randomObsDensity W θ j τ i k t := by
  rcases le_or_gt i j with hij | _
  · exact randomObsDensity_pos_of_le W θ hβ hσ hτ hk hj hij ht
  · rcases hsupp with ⟨ℓ, hℓ_le, hj_le_ℓ, hwℓ⟩
    let u₀ := (τ + t) / 2
    have hu₀_gt : τ < u₀ := by dsimp only [u₀]; linarith
    have hinf_pos : 0 < θ.infRate k i := by
      rw [BranchingParams.infRate_def]
      exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)) hβ
    have hD0ℓ : 0 < randomObsDensity W θ j τ 0 ℓ u₀ :=
      randomObsDensity_pos_of_le W θ hβ hσ hτ hℓ_le hj_le_ℓ (Nat.zero_le j) hu₀_gt
    have havgD_pos : 0 < avgNewbornObsDensity W (randomObsDensity W θ j τ) u₀ := by
      rw [avgNewbornObsDensity_def]
      refine lt_of_lt_of_le (mul_pos hwℓ hD0ℓ)
        (Finset.single_le_sum (fun ℓ' hℓ' => mul_nonneg (W.w_nonneg ℓ')
          (randomObsDensity_nonneg W θ j hτ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ'))
            (Nat.zero_le ℓ') hu₀_gt.le)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ_le)))
    refine randomObsDensity_pos_of_pos_rhs W θ j hτ ht hk hi (add_pos_of_nonneg_of_pos ?_ ?_)
    · exact mul_nonneg (mul_nonneg hinf_pos.le
        (randomUnobs_avgNewborn_nonneg W θ (le_trans hτ hu₀_gt.le)))
        (randomObsDensity_nonneg W θ j hτ hk (Nat.succ_le_of_lt hi) hu₀_gt.le)
    · exact mul_pos (mul_pos hinf_pos
        (randomUnobs_pos W θ hk (Nat.succ_le_of_lt hi) (le_trans hτ hu₀_gt.le))) havgD_pos

/-- Deterministic specialization: `randomObsDensity (DegreeDist.deterministic k₀) θ j τ i k₀ t =
fixedObsDensity θ k₀ j τ i t` for `0 ≤ τ ≤ t` and `i ≤ k₀`. -/
theorem randomObsDensity_deterministic (k₀ : ℕ) (θ : BranchingParams) (j : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) {i : ℕ} (hi : i ≤ k₀) {t : ℝ} (ht : τ ≤ t) :
    randomObsDensity (DegreeDist.deterministic k₀) θ j τ i k₀ t =
      fixedObsDensity θ k₀ j τ i t := by
  have hk0 : k₀ ≤ (DegreeDist.deterministic k₀).maxDeg := by rw [DegreeDist.deterministic_maxDeg]
  have hfixed : IsFixedObsDensitySol θ k₀ j τ (fixedUnobs θ k₀)
      (fun i' t' => randomObsDensity (DegreeDist.deterministic k₀) θ j τ i' k₀ t') :=
    (isFixedObsDensitySol_def _ _ _ _ _ _).mpr
      ⟨fun t' ht' => randomObsDensity_boundary _ θ j hτ hk0 ht',
        fun i' hi' => randomObsDensity_at_tau _ θ j hτ hk0 hi',
        fun i' hi' => randomObsDensity_continuousOn _ θ j hτ hk0 (Nat.le_succ_of_le hi'),
        fun i' hi' t' ht' => by
          have hd :=
            randomObsDensity_hasDerivWithinAt (DegreeDist.deterministic k₀) θ j hτ hk0 hi' ht'
          rw [avgNewbornUnobs_deterministic, avgNewbornObsDensity_deterministic,
            randomUnobs_deterministic k₀ θ (Nat.zero_le k₀) (le_trans hτ ht')] at hd
          rcases lt_or_eq_of_le hi' with hlt | rfl
          · rwa [randomUnobs_deterministic k₀ θ (Nat.succ_le_of_lt hlt) (le_trans hτ ht')] at hd
          · simpa [BranchingParams.infRate_self] using hd⟩
  exact (fixedObsDensity_eq_of_sol hτ hfixed hi ht).symm

/-! ### Rate Scaling (`eq:scaling`) and Epidemiological Reparameterisation (`sec:reparam`) -/

/-- Rate scaling for `randomUnobs`: scaling `(β, μ, σ)` by `c > 0` rescales time by `c`
(`eq:scaling`). -/
theorem randomUnobs_scaleRates (W : DegreeDist) (θ : BranchingParams) {c : ℝ} (hc : 0 < c)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    randomUnobs W (θ.scaleRates c hc) i k t = randomUnobs W θ i k (c * t) := by
  let E' : ℕ → ℕ → ℝ → ℝ := fun i' k' s => randomUnobs W θ i' k' (c * s)
  have hmap : MapsTo (fun s : ℝ => c * s) (Ici 0) (Ici 0) := fun s hs =>
    mul_nonneg hc.le (mem_Ici.mp hs)
  have hE' : IsRandomUnobsSol W (θ.scaleRates c hc) E' := (isRandomUnobsSol_def _ _ _).mpr
    ⟨fun k' hk' s hs => randomUnobs_boundary W θ hk' (mul_nonneg hc.le hs),
      fun k' hk' i' hi' => by simp [E', randomUnobs_zero W θ hk' hi'],
      fun k' hk' i' hi' => (randomUnobs_continuousOn W θ hk' (Nat.le_succ_of_le hi')).comp
        (continuousOn_const.mul continuousOn_id) hmap,
      fun k' hk' i' hi' s hs => by
        have hlin : HasDerivWithinAt (fun u : ℝ => c * u) c (Ici 0) s := by
          simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt
        have hd := (randomUnobs_hasDerivWithinAt W θ hk' hi' (mul_nonneg hc.le hs)).scomp s hlin
          hmap
        have havg : avgNewbornUnobs W E' s = avgNewbornUnobs W (randomUnobs W θ) (c * s) := by
          rw [avgNewbornUnobs_def, avgNewbornUnobs_def]
        convert hd using 1
        · rfl
        · rw [havg, BranchingParams.scaleRates_μ, BranchingParams.scaleRates_exitRate,
            BranchingParams.scaleRates_infRate]
          dsimp only [E']; simp only [smul_eq_mul]; ring⟩
  exact randomUnobs_eq_of_sol hE' hk hi ht

/-- Unit-timescale normalization for `randomUnobs`: `E_{(i,k)}(t) = \tilde{E}_{(i,k)}(γ t)`
(`eq:scaling`). -/
theorem randomUnobs_unitRate (W : DegreeDist) (θ : BranchingParams)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    randomUnobs W θ i k t = randomUnobs W θ.unitRate i k (θ.γ * t) := by
  conv_lhs => rw [← BranchingParams.scaleRates_γ_unitRate θ]
  exact randomUnobs_scaleRates W θ.unitRate θ.γ_pos hk hi ht

/-- Rate scaling for `randomBranchSol` with fixed initial condition `d`. -/
theorem randomBranchSol_scaleRates (W : DegreeDist) (θ : BranchingParams) (d : ℕ → ℕ → ℝ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : τ ≤ t)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) :
    randomBranchSol W (θ.scaleRates c₀ hc₀) d τ i k t =
      randomBranchSol W θ d (c₀ * τ) i k (c₀ * t) := by
  have hcτ : 0 ≤ c₀ * τ := mul_nonneg hc₀.le hτ
  let D' : ℕ → ℕ → ℝ → ℝ := fun i' k' s => randomBranchSol W θ d (c₀ * τ) i' k' (c₀ * s)
  have hmap : MapsTo (fun s : ℝ => c₀ * s) (Ici τ) (Ici (c₀ * τ)) := fun s hs =>
    mul_le_mul_of_nonneg_left (mem_Ici.mp hs) hc₀.le
  have hD' : IsRandomBranchSol W (θ.scaleRates c₀ hc₀) d τ
      (randomUnobs W (θ.scaleRates c₀ hc₀)) D' := by
    refine ⟨fun k' hk' s hs =>
        randomBranchSol_boundary W θ d hcτ hk' (mul_le_mul_of_nonneg_left hs hc₀.le),
      fun k' hk' i' hi' => randomBranchSol_at_tau W θ d hcτ hk' hi',
      fun k' hk' i' hi' => (randomBranchSol_continuousOn W θ d hcτ hk'
        (Nat.le_succ_of_le hi')).comp (continuousOn_const.mul continuousOn_id) hmap,
      fun k' hk' i' hi' s hs => ?_⟩
    have hlin : HasDerivWithinAt (fun u : ℝ => c₀ * u) c₀ (Ici τ) s := by
      simpa using ((hasDerivAt_id s).const_mul c₀).hasDerivWithinAt
    have hd := (randomBranchSol_hasDerivWithinAt W θ d hcτ hk' hi'
      (mul_le_mul_of_nonneg_left hs hc₀.le)).scomp s hlin hmap
    have hs_nn : 0 ≤ s := le_trans hτ hs
    have havgE : avgNewbornUnobs W (randomUnobs W (θ.scaleRates c₀ hc₀)) s =
        avgNewbornUnobs W (randomUnobs W θ) (c₀ * s) := by
      rw [avgNewbornUnobs_def, avgNewbornUnobs_def]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [randomUnobs_scaleRates W θ hc₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
        (Nat.zero_le ℓ) hs_nn]
    have havgD : avgNewbornObsDensity W D' s =
        avgNewbornObsDensity W (randomBranchSol W θ d (c₀ * τ)) (c₀ * s) := by
      rw [avgNewbornObsDensity_def, avgNewbornObsDensity_def]
    convert hd using 1
    · rfl
    · rw [havgE, havgD, BranchingParams.scaleRates_exitRate, BranchingParams.scaleRates_infRate]
      rcases lt_or_eq_of_le hi' with hlt | rfl
      · rw [randomUnobs_scaleRates W θ hc₀ hk' (Nat.succ_le_of_lt hlt) hs_nn]
        dsimp only [D']; simp only [smul_eq_mul]; ring
      · simp only [BranchingParams.infRate_self, zero_mul, add_zero, smul_eq_mul]
        dsimp only [D']; ring
  exact randomBranchSol_eq_of_sol hτ hD' hk hi ht

/-- Unit-timescale normalization for `randomBranchSol`. -/
theorem randomBranchSol_unitRate (W : DegreeDist) (θ : BranchingParams) (d : ℕ → ℕ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : τ ≤ t) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) :
    randomBranchSol W θ d τ i k t = randomBranchSol W θ.unitRate d (θ.γ * τ) i k (θ.γ * t) := by
  conv_lhs => rw [← BranchingParams.scaleRates_γ_unitRate θ]
  exact randomBranchSol_scaleRates W θ.unitRate d θ.γ_pos hτ ht hk hi

/-- Rate scaling for `randomObsDensity`: scaling rates by `c₀ > 0` rescales time by `c₀` and
multiplies the density by the time-Jacobian factor `c₀` (`eq:scaling`). -/
theorem randomObsDensity_scaleRates (W : DegreeDist) (θ : BranchingParams) (j : ℕ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : τ ≤ t)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) :
    randomObsDensity W (θ.scaleRates c₀ hc₀) j τ i k t =
      c₀ * randomObsDensity W θ j (c₀ * τ) i k (c₀ * t) := by
  rw [randomObsDensity_def, randomObsDensity_def]
  have hc_eq : randomBranchSol W (θ.scaleRates c₀ hc₀)
      (fun i' _ => (θ.scaleRates c₀ hc₀).σ * typeIndicator i' j) τ i k t =
      randomBranchSol W (θ.scaleRates c₀ hc₀)
        (fun i' _ => c₀ * (θ.σ * typeIndicator i' j)) τ i k t :=
    randomBranchSol_congr_init W (θ.scaleRates c₀ hc₀)
      (fun _ _ i' _ => by rw [BranchingParams.scaleRates_σ]; ring) hτ hk hi ht
  rw [hc_eq, randomBranchSol_const_mul W (θ.scaleRates c₀ hc₀) c₀
    (fun i' _ => θ.σ * typeIndicator i' j) hτ hk hi ht,
    randomBranchSol_scaleRates W θ _ hc₀ hτ ht hk hi]

/-- Unit-timescale normalization for `randomObsDensity`:
`D^{(i,k)}_j(t) = γ * \tilde{D}^{(i,k)}_j(γ t)` (`eq:scaling`). -/
theorem randomObsDensity_unitRate (W : DegreeDist) (θ : BranchingParams) (j : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : τ ≤ t) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) :
    randomObsDensity W θ j τ i k t =
      θ.γ * randomObsDensity W θ.unitRate j (θ.γ * τ) i k (θ.γ * t) := by
  conv_lhs => rw [← BranchingParams.scaleRates_γ_unitRate θ]
  exact randomObsDensity_scaleRates W θ.unitRate j θ.γ_pos hτ ht hk hi

/-- Reparameterised ODE for `randomUnobs W θ` in terms of `(R_0(k), γ, p_obs)` (`eq:E_reparam`,
for `1 ≤ k ≤ W.maxDeg`). -/
theorem randomUnobs_hasDerivWithinAt_reparam (W : DegreeDist) (θ : BranchingParams)
    {k i : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (randomUnobs W θ i k)
      (θ.γ * ((1 - θ.pObs) -
        (1 + ((k - i : ℕ) : ℝ) * θ.perDegreeR0 k / (k : ℝ)) * randomUnobs W θ i k t +
        (((k - i : ℕ) : ℝ) * θ.perDegreeR0 k / (k : ℝ)) *
          avgNewbornUnobs W (randomUnobs W θ) t * randomUnobs W θ (i + 1) k t))
      (Ici 0) t := by
  convert randomUnobs_hasDerivWithinAt W θ hk hi ht using 1
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hγne : θ.μ + θ.σ ≠ 0 := by rw [← BranchingParams.γ_def]; exact θ.γ_ne_zero
  rw [BranchingParams.one_sub_pObs, BranchingParams.perDegreeR0_def,
    BranchingParams.exitRate_def, BranchingParams.infRate_def, BranchingParams.γ_def]
  field_simp [hkne, hγne]

/-- Reparameterised ODE for `randomObsDensity W θ j τ` in terms of `(R_0(k), γ, p_obs)`
(repaired `eq:Dij_reparam` with `-` signs on the two infection terms inside `-γ * (...)`). -/
theorem randomObsDensity_hasDerivWithinAt_reparam (W : DegreeDist) (θ : BranchingParams) (j : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) {k i : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : τ ≤ t) :
    HasDerivWithinAt (randomObsDensity W θ j τ i k)
      (-θ.γ * ((1 + ((k - i : ℕ) : ℝ) * θ.perDegreeR0 k / (k : ℝ)) *
          randomObsDensity W θ j τ i k t -
        (((k - i : ℕ) : ℝ) * θ.perDegreeR0 k / (k : ℝ)) *
          avgNewbornUnobs W (randomUnobs W θ) t *
          randomObsDensity W θ j τ (i + 1) k t -
        (((k - i : ℕ) : ℝ) * θ.perDegreeR0 k / (k : ℝ)) *
          randomUnobs W θ (i + 1) k t *
          avgNewbornObsDensity W (randomObsDensity W θ j τ) t)) (Ici τ) t := by
  convert randomObsDensity_hasDerivWithinAt W θ j hτ hk hi ht using 1
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hγne : θ.μ + θ.σ ≠ 0 := by rw [← BranchingParams.γ_def]; exact θ.γ_ne_zero
  rw [BranchingParams.perDegreeR0_def, BranchingParams.exitRate_def,
    BranchingParams.infRate_def, BranchingParams.γ_def]
  field_simp [hkne, hγne]
  ring

/-- Counterexample refuting the literal sign in `eq:Dij_reparam` (`Manuscript.tex:962-966`),
where `+` signs were printed instead of `-` signs inside `-γ * (...)`: under
`W = DegreeDist.deterministic 1`, `θ = (β = 1, μ = 1/2, σ = 1/2)`, `k = 1`, `i = 0`, `j = 1`,
`τ = 0`, `t = 0`, the literal RHS evaluates to `-1/2` whereas the true right-derivative is `+1/2`,
so `HasDerivWithinAt (randomObsDensity W θ 1 0 0 1) literalRHS (Ici 0) 0` is false. -/
theorem literal_eq_Dij_reparam_false :
    let W := DegreeDist.deterministic 1
    let θ : BranchingParams := ⟨1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
    let trueDeriv := -θ.γ * ((1 + ((1 - 0 : ℕ) : ℝ) * θ.perDegreeR0 1 / (1 : ℝ)) *
        randomObsDensity W θ 1 0 0 1 0 -
      (((1 - 0 : ℕ) : ℝ) * θ.perDegreeR0 1 / (1 : ℝ)) *
        avgNewbornUnobs W (randomUnobs W θ) 0 * randomObsDensity W θ 1 0 1 1 0 -
      (((1 - 0 : ℕ) : ℝ) * θ.perDegreeR0 1 / (1 : ℝ)) *
        randomUnobs W θ 1 1 0 * avgNewbornObsDensity W (randomObsDensity W θ 1 0) 0)
    let literalRHS := -θ.γ * ((1 + ((1 - 0 : ℕ) : ℝ) * θ.perDegreeR0 1 / (1 : ℝ)) *
        randomObsDensity W θ 1 0 0 1 0 +
      (((1 - 0 : ℕ) : ℝ) * θ.perDegreeR0 1 / (1 : ℝ)) *
        avgNewbornUnobs W (randomUnobs W θ) 0 * randomObsDensity W θ 1 0 1 1 0 +
      (((1 - 0 : ℕ) : ℝ) * θ.perDegreeR0 1 / (1 : ℝ)) *
        randomUnobs W θ 1 1 0 * avgNewbornObsDensity W (randomObsDensity W θ 1 0) 0)
    literalRHS ≠ trueDeriv ∧
      ¬ HasDerivWithinAt (randomObsDensity W θ 1 0 0 1) literalRHS (Ici 0) 0 := by
  intro W θ trueDeriv literalRHS
  have hk1 : (1 : ℕ) ≤ W.maxDeg := by rw [DegreeDist.deterministic_maxDeg]
  have hγ : θ.γ = 1 := by rw [BranchingParams.γ_def]; norm_num [θ]
  have hR0 : θ.perDegreeR0 1 = 1 := by rw [BranchingParams.perDegreeR0_def, hγ]; norm_num [θ]
  have hD0 : randomObsDensity W θ 1 0 0 1 0 = 0 := by
    rw [randomObsDensity_at_tau W θ 1 le_rfl hk1 (Nat.zero_le 1), typeIndicator_of_ne] <;>
      norm_num
  have hD1 : randomObsDensity W θ 1 0 1 1 0 = 1 / 2 := by
    rw [randomObsDensity_at_tau W θ 1 le_rfl hk1 le_rfl, typeIndicator_self]; norm_num [θ]
  have havgE : avgNewbornUnobs W (randomUnobs W θ) 0 = 1 := by
    rw [avgNewbornUnobs_deterministic, randomUnobs_zero W θ hk1 (Nat.zero_le 1)]
  have hE1 : randomUnobs W θ 1 1 0 = 1 := randomUnobs_zero W θ hk1 le_rfl
  have havgD : avgNewbornObsDensity W (randomObsDensity W θ 1 0) 0 = 0 := by
    rw [avgNewbornObsDensity_deterministic, hD0]
  have htrue_val : trueDeriv = 1 / 2 := by
    dsimp only [trueDeriv]; rw [hγ, hR0, hD0, hD1, havgE, hE1, havgD]; norm_num
  have hlit_val : literalRHS = -1 / 2 := by
    dsimp only [literalRHS]; rw [hγ, hR0, hD0, hD1, havgE, hE1, havgD]; norm_num
  have hne : literalRHS ≠ trueDeriv := by rw [htrue_val, hlit_val]; norm_num
  refine ⟨hne, fun hderiv => hne ?_⟩
  have htrue : HasDerivWithinAt (randomObsDensity W θ 1 0 0 1) trueDeriv (Ici 0) 0 := by
    dsimp only [trueDeriv]
    simpa only [Nat.zero_add, Nat.cast_one] using
      randomObsDensity_hasDerivWithinAt_reparam W θ 1 le_rfl le_rfl hk1 (Nat.zero_le 1) le_rfl
  exact UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hderiv htrue

end Papers.arxiv_2606_19405
