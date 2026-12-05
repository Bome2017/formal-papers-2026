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
public import Papers.arxiv_2606_19405.FixedUnobsODE

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Backward Branching ODEs for Random-Degree Unobserved Clade Probabilities

This module formalizes the random-degree unobserved-clade backward ODE system `E_{(i,k)}(t)`
(`0 ≤ i ≤ k ≤ maxDeg`, `t ≥ 0`) from Section 3.2 (`prop:E-random`, `eq:E_random`) of
`arXiv:2606.19405v1` on `Set.Ici (0 : ℝ)`:
1. Degree-averaged newborn extinction probability `avgNewbornUnobs` (`\widehat{E}_0(t)`) and
   conditional mixture `condAvgUnobs` (`\widehat{E}_i(t)`).
2. Differential formulation `IsRandomUnobsSol` (`eq:E_random`), boundary/initial properties,
   and closed-form saturated evaluation `E_{(k,k)}(t) = fixedUnobsSat θ t`.
3. Global existence (`exists_isRandomUnobsSol`) via `ODE.globalSolution`, uniqueness
   (`eq_of_isRandomUnobsSol`), `[0, 1]` bounds, exponential lower/upper bounds, index
   monotonicity `E_{(i,k)}(t) ≤ E_{(i+1,k)}(t)`, and deterministic specialization.
4. Canonical solution `randomUnobs` and its API, plus the explicit `maxDeg = 0` witness.

All proofs rely only on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_19405

open MeasureTheory Set Filter
open scoped NNReal Topology

/-! ### Private Calculus and Clamping Helpers -/

private theorem hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun u => Real.exp (c * u)) (c * Real.exp (c * t)) t := by
  have h : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  convert h using 1; ring

private theorem infRate_le_maxDeg_mul (θ : BranchingParams) {k i n : ℕ} (hk : k ≤ n) :
    θ.infRate k i ≤ (n : ℝ) * θ.β := by
  rw [BranchingParams.infRate_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le k i).trans hk)) θ.β_nonneg

private theorem exitRate_le_add_maxDeg (θ : BranchingParams) {k i n : ℕ} (hk : k ≤ n) :
    θ.exitRate k i ≤ θ.γ + (n : ℝ) * θ.β := by
  rw [BranchingParams.exitRate_def]; gcongr; exact infRate_le_maxDeg_mul θ hk

private theorem condWeight_nonneg (W : DegreeDist) (i ℓ : ℕ) : 0 ≤ W.condWeight i ℓ := by
  rw [DegreeDist.condWeight_def]; split_ifs
  · exact div_nonneg (W.w_nonneg ℓ) (W.tailProb_nonneg i)
  · exact le_rfl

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

private theorem abs_clamp01_mul_sub_le {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 ≤ a₂) (hb₂ : a₂ ≤ 1) :
    |a₁ * clamp01 b₁ - a₂ * clamp01 b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have h1 : |clamp01 b₁| ≤ 1 := abs_le.mpr ⟨by linarith [clamp01_nonneg b₁], clamp01_le_one b₁⟩
  have h2 : |a₂| ≤ 1 := abs_le.mpr ⟨by linarith, hb₂⟩
  rw [show a₁ * clamp01 b₁ - a₂ * clamp01 b₂ =
    (a₁ - a₂) * clamp01 b₁ + a₂ * (clamp01 b₁ - clamp01 b₂) by ring]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) h1)
    ((mul_le_mul h2 (abs_clamp01_sub_le b₁ b₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

/-! ### Degree-Averaged Unobserved Mixtures (`prop:E-random`) -/

/-- Degree-averaged newborn extinction probability
`\widehat{E}_0(t) = ∑_{ℓ=0}^{maxDeg} w_ℓ E_{0,ℓ}(t)` (Proposition `prop:E-random`). -/
def avgNewbornUnobs (W : DegreeDist) (E : ℕ → ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * E 0 ℓ t

/-- Defining equality for `avgNewbornUnobs`. -/
theorem avgNewbornUnobs_def (W : DegreeDist) (E : ℕ → ℕ → ℝ → ℝ) (t : ℝ) :
    avgNewbornUnobs W E t = ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * E 0 ℓ t := by
  unfold avgNewbornUnobs; rfl

/-- Non-negativity of `avgNewbornUnobs W E t` when `E 0 ℓ t ≥ 0` on the support. -/
theorem avgNewbornUnobs_nonneg (W : DegreeDist) {E : ℕ → ℕ → ℝ → ℝ} {t : ℝ}
    (hE : ∀ ℓ ≤ W.maxDeg, 0 ≤ E 0 ℓ t) : 0 ≤ avgNewbornUnobs W E t := by
  rw [avgNewbornUnobs_def]
  exact Finset.sum_nonneg fun ℓ hℓ =>
    mul_nonneg (W.w_nonneg ℓ) (hE ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))

/-- Upper bound `avgNewbornUnobs W E t ≤ 1` when `E 0 ℓ t ≤ 1` on the support. -/
theorem avgNewbornUnobs_le_one {W : DegreeDist} {E : ℕ → ℕ → ℝ → ℝ} {t : ℝ}
    (hE : ∀ ℓ ≤ W.maxDeg, E 0 ℓ t ≤ 1) : avgNewbornUnobs W E t ≤ 1 := by
  rw [avgNewbornUnobs_def]
  calc ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * E 0 ℓ t
      ≤ ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ := Finset.sum_le_sum fun ℓ hℓ =>
        mul_le_of_le_one_right (W.w_nonneg ℓ) (hE ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))
    _ = 1 := W.w_sum_one

/-- Continuity of `avgNewbornUnobs W E` on `s` when each `E 0 ℓ` is continuous on `s`. -/
theorem avgNewbornUnobs_continuousOn (W : DegreeDist) {E : ℕ → ℕ → ℝ → ℝ} {s : Set ℝ}
    (hE : ∀ ℓ ≤ W.maxDeg, ContinuousOn (E 0 ℓ) s) :
    ContinuousOn (avgNewbornUnobs W E) s := by
  rw [show avgNewbornUnobs W E = fun t => ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * E 0 ℓ t
    from funext (avgNewbornUnobs_def W E)]
  exact continuousOn_finsetSum _ fun ℓ hℓ =>
    continuousOn_const.mul (hE ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))

/-- Under a deterministic degree `k₀`, `avgNewbornUnobs` collapses to `E 0 k₀ t`. -/
theorem avgNewbornUnobs_deterministic (k₀ : ℕ) (E : ℕ → ℕ → ℝ → ℝ) (t : ℝ) :
    avgNewbornUnobs (DegreeDist.deterministic k₀) E t = E 0 k₀ t := by
  rw [avgNewbornUnobs_def, DegreeDist.deterministic_maxDeg]
  refine (Finset.sum_eq_single k₀ (fun ℓ _ hne => by simp [hne]) (fun h => ?_)).trans (by simp)
  exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k₀)) h

/-- Conditional degree-averaged unobserved probability
`\widehat{E}_i(t) = ∑_{ℓ=i}^{maxDeg} P(K = ℓ | K ≥ i) E_{i,ℓ}(t)` (`prop:E-random`). -/
def condAvgUnobs (W : DegreeDist) (E : ℕ → ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc i W.maxDeg, W.condWeight i ℓ * E i ℓ t

/-- Defining equality for `condAvgUnobs`. -/
theorem condAvgUnobs_def (W : DegreeDist) (E : ℕ → ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) :
    condAvgUnobs W E i t = ∑ ℓ ∈ Finset.Icc i W.maxDeg, W.condWeight i ℓ * E i ℓ t := by
  unfold condAvgUnobs; rfl

/-- At `i = 0`, `condAvgUnobs W E 0 t` agrees with `avgNewbornUnobs W E t`. -/
theorem condAvgUnobs_zero_eq (W : DegreeDist) (E : ℕ → ℕ → ℝ → ℝ) (t : ℝ) :
    condAvgUnobs W E 0 t = avgNewbornUnobs W E t := by
  rw [condAvgUnobs_def, avgNewbornUnobs_def, Nat.range_succ_eq_Icc_zero]
  exact Finset.sum_congr rfl fun ℓ _ => by rw [DegreeDist.condWeight_zero]

/-- Non-negativity of `condAvgUnobs W E i t` when `E i ℓ t ≥ 0` on `i ≤ ℓ ≤ W.maxDeg`. -/
theorem condAvgUnobs_nonneg (W : DegreeDist) {E : ℕ → ℕ → ℝ → ℝ} {i : ℕ} {t : ℝ}
    (hE : ∀ ℓ, i ≤ ℓ → ℓ ≤ W.maxDeg → 0 ≤ E i ℓ t) : 0 ≤ condAvgUnobs W E i t := by
  rw [condAvgUnobs_def]
  exact Finset.sum_nonneg fun ℓ hℓ =>
    mul_nonneg (condWeight_nonneg W i ℓ) (hE ℓ (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2)

/-- Upper bound `condAvgUnobs W E i t ≤ 1` when `E i ℓ t ≤ 1` on `i ≤ ℓ ≤ W.maxDeg`. -/
theorem condAvgUnobs_le_one (W : DegreeDist) {E : ℕ → ℕ → ℝ → ℝ} {i : ℕ} {t : ℝ}
    (hE : ∀ ℓ, i ≤ ℓ → ℓ ≤ W.maxDeg → E i ℓ t ≤ 1) : condAvgUnobs W E i t ≤ 1 := by
  rw [condAvgUnobs_def]
  have h1 : ∑ ℓ ∈ Finset.Icc i W.maxDeg, W.condWeight i ℓ * E i ℓ t ≤
      ∑ ℓ ∈ Finset.Icc i W.maxDeg, W.condWeight i ℓ := Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_of_le_one_right (condWeight_nonneg W i ℓ)
      (hE ℓ (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2)
  have h2 : ∑ ℓ ∈ Finset.Icc i W.maxDeg, W.condWeight i ℓ = W.tailProb i / W.tailProb i := by
    have hsum : ∑ ℓ ∈ Finset.Icc i W.maxDeg, W.condWeight i ℓ =
        (∑ ℓ ∈ Finset.Icc i W.maxDeg, W.w ℓ) / W.tailProb i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ℓ hℓ => by
        simp only [DegreeDist.condWeight_def, (Finset.mem_Icc.mp hℓ).1, ↓reduceIte]
    rwa [← DegreeDist.tailProb_def] at hsum
  refine h1.trans (h2.trans_le ?_)
  rcases eq_or_lt_of_le (W.tailProb_nonneg i) with h0 | hpos
  · rw [← h0, zero_div]; exact zero_le_one
  · rw [div_self hpos.ne']

/-! ### Random-Degree Unobserved ODE System (`eq:E_random`) -/

/-- A family `E : ℕ → ℕ → ℝ → ℝ` solves the random-degree unobserved-clade backward ODE system
(`eq:E_random` in Section 3.2 of `arXiv:2606.19405v1`) on `[0, ∞)` with degree distribution `W`
and parameters `θ`. -/
def IsRandomUnobsSol (W : DegreeDist) (θ : BranchingParams) (E : ℕ → ℕ → ℝ → ℝ) : Prop :=
  (∀ k ≤ W.maxDeg, ∀ t ∈ Ici (0 : ℝ), E (k + 1) k t = 0) ∧
  (∀ k ≤ W.maxDeg, ∀ i ≤ k, E i k 0 = 1) ∧
  (∀ k ≤ W.maxDeg, ∀ i ≤ k, ContinuousOn (E i k) (Ici 0)) ∧
  (∀ k ≤ W.maxDeg, ∀ i ≤ k, ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt (E i k)
      (θ.μ - θ.exitRate k i * E i k t + θ.infRate k i * avgNewbornUnobs W E t * E (i + 1) k t)
      (Ici 0) t)

/-- Defining equivalence for `IsRandomUnobsSol`. -/
theorem isRandomUnobsSol_def (W : DegreeDist) (θ : BranchingParams) (E : ℕ → ℕ → ℝ → ℝ) :
    IsRandomUnobsSol W θ E ↔
      (∀ k ≤ W.maxDeg, ∀ t ∈ Ici (0 : ℝ), E (k + 1) k t = 0) ∧
      (∀ k ≤ W.maxDeg, ∀ i ≤ k, E i k 0 = 1) ∧
      (∀ k ≤ W.maxDeg, ∀ i ≤ k, ContinuousOn (E i k) (Ici 0)) ∧
      (∀ k ≤ W.maxDeg, ∀ i ≤ k, ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (E i k)
          (θ.μ - θ.exitRate k i * E i k t +
            θ.infRate k i * avgNewbornUnobs W E t * E (i + 1) k t) (Ici 0) t) := by
  unfold IsRandomUnobsSol; rfl

namespace IsRandomUnobsSol

/-- Boundary condition `E_{(k+1, k)}(t) = 0` for `k ≤ W.maxDeg` and `0 ≤ t`. -/
theorem boundary {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k : ℕ} (hk : k ≤ W.maxDeg) {t : ℝ} (ht : 0 ≤ t) :
    E (k + 1) k t = 0 := hE.1 k hk t ht

/-- Initial condition `E_{(i, k)}(0) = 1` for `i ≤ k ≤ W.maxDeg`. -/
theorem initial {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) :
    E i k 0 = 1 := hE.2.1 k hk i hi

/-- Continuity of `E_{(i, k)}` on `[0, ∞)` for `k ≤ W.maxDeg` and `i ≤ k + 1`. -/
theorem continuousOn {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k + 1) :
    ContinuousOn (E i k) (Ici 0) := by
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · exact hE.2.2.1 k hk i (Nat.lt_succ_iff.mp hlt)
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun t ht => hE.boundary hk ht

/-- Right-derivative ODE relation within `[0, ∞)` for `i ≤ k ≤ W.maxDeg` and `0 ≤ t`. -/
theorem hasDerivWithinAt {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (E i k)
      (θ.μ - θ.exitRate k i * E i k t + θ.infRate k i * avgNewbornUnobs W E t * E (i + 1) k t)
      (Ici 0) t := hE.2.2.2 k hk i hi t ht

/-- Two-sided derivative ODE relation at interior times `0 < t` for `i ≤ k ≤ W.maxDeg`. -/
theorem hasDerivAt {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (E i k)
      (θ.μ - θ.exitRate k i * E i k t + θ.infRate k i * avgNewbornUnobs W E t * E (i + 1) k t)
      t := (hE.hasDerivWithinAt hk hi ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Any solution `E` agrees with `fixedUnobsSat θ` at `i = k` for `k ≤ W.maxDeg` and `0 ≤ t`. -/
theorem eq_fixedUnobsSat {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k : ℕ} (hk : k ≤ W.maxDeg) {t : ℝ} (ht : 0 ≤ t) :
    E k k t = fixedUnobsSat θ t := by
  let g : ℝ → ℝ := fun s => Real.exp (θ.γ * s) * (E k k s - fixedUnobsSat θ s)
  have hsat_cont : Continuous (fixedUnobsSat θ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
      (θ.σ / θ.γ)).const_add (θ.μ / θ.γ) |>.congr fun s => (fixedUnobsSat_def θ s).symm
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (((hE.continuousOn hk (Nat.le_succ k)).mono Icc_subset_Ici_self).sub hsat_cont.continuousOn)
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs => by
    have hEk : HasDerivAt (E k k) (θ.μ - θ.γ * E k k s) s := by
      simpa [BranchingParams.exitRate_self, BranchingParams.infRate_self] using
        hE.hasDerivAt hk le_rfl hs.1
    convert (hasDerivAt_exp_mul θ.γ s).mul (hEk.sub (hasDerivAt_fixedUnobsSat θ s)) using 1
    simp only [Pi.sub_apply]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv
    (continuous_const.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_zero] at hftc
  have hg0 : g 0 = 0 := by simp [g, hE.initial hk le_rfl]
  have hgt : g t = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hgt).resolve_left (Real.exp_ne_zero _))

end IsRandomUnobsSol

/-! ### Global Existence, Uniqueness, Bounds, Monotonicity, and Specialization -/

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

private theorem exists_isRandomUnobsSol_bounded (W : DegreeDist) (θ : BranchingParams) :
    ∃ E : ℕ → ℕ → ℝ → ℝ, IsRandomUnobsSol W θ E ∧
      (∀ k ≤ W.maxDeg, ∀ i ≤ k, ∀ t ≥ 0, 0 ≤ E i k t ∧ E i k t ≤ 1) := by
  let avgClamp : (SupportedPair W → ℝ) → ℝ := fun x =>
    ∑ ℓ ∈ Finset.range (W.maxDeg + 1),
      if hℓ : ℓ ≤ W.maxDeg then W.w ℓ * clamp01 (x ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩) else 0
  have havg_nn : ∀ x, 0 ≤ avgClamp x := fun x => Finset.sum_nonneg fun ℓ _ => by
    split_ifs <;> [exact mul_nonneg (W.w_nonneg ℓ) (clamp01_nonneg _); exact le_rfl]
  have havg_le : ∀ x, avgClamp x ≤ 1 := fun x => by
    calc avgClamp x ≤ ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ := Finset.sum_le_sum fun ℓ hℓ => by
          have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
          simp only [hℓ', ↓reduceDIte]
          exact mul_le_of_le_one_right (W.w_nonneg ℓ) (clamp01_le_one _)
      _ = 1 := W.w_sum_one
  have havg_lip : ∀ u w, |avgClamp u - avgClamp w| ≤ dist u w := fun u w => by
    have hcomp : ∀ j : SupportedPair W, |u j - w j| ≤ dist u w := fun j => by
      simpa [Real.dist_eq] using dist_le_pi_dist u w j
    have hdiff : avgClamp u - avgClamp w = ∑ ℓ ∈ Finset.range (W.maxDeg + 1),
        if hℓ : ℓ ≤ W.maxDeg then W.w ℓ * (clamp01 (u ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩) -
          clamp01 (w ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩)) else 0 := by
      dsimp only [avgClamp]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      simp only [hℓ', ↓reduceDIte]; ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ℓ ∈ Finset.range (W.maxDeg + 1),
          |if hℓ : ℓ ≤ W.maxDeg then W.w ℓ * (clamp01 (u ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩) -
            clamp01 (w ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩)) else 0|
        ≤ ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * dist u w := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
          simp only [hℓ', ↓reduceDIte, abs_mul, abs_of_nonneg (W.w_nonneg ℓ)]
          exact mul_le_mul_of_nonneg_left
            (le_trans (abs_clamp01_sub_le _ _) (hcomp ⟨(0, ℓ), hℓ', Nat.zero_le ℓ⟩)) (W.w_nonneg ℓ)
      _ = dist u w := by rw [← Finset.sum_mul, W.w_sum_one, one_mul]
  let v : (SupportedPair W → ℝ) → (SupportedPair W → ℝ) := fun x p =>
    if h : p.1.1 < p.1.2 then
      θ.μ - θ.exitRate p.1.2 p.1.1 * clamp01 (x p) + θ.infRate p.1.2 p.1.1 * avgClamp x *
        clamp01 (x ⟨(p.1.1 + 1, p.1.2), p.2.1, Nat.succ_le_of_lt h⟩)
    else θ.μ - θ.exitRate p.1.2 p.1.2 * clamp01 (x p)
  let K : ℝ≥0 := ⟨θ.γ + 3 * ((W.maxDeg : ℝ) * θ.β),
    add_nonneg θ.γ_pos.le (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) θ.β_nonneg))⟩
  have hv : LipschitzWith K v := by
    refine LipschitzWith.of_dist_le_mul fun u w => ?_
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg dist_nonneg)).mpr fun p => ?_
    have hcomp : ∀ j : SupportedPair W, |u j - w j| ≤ dist u w := fun j => by
      simpa [Real.dist_eq] using dist_le_pi_dist u w j
    have hK : (K : ℝ) = θ.γ + 3 * ((W.maxDeg : ℝ) * θ.β) := rfl
    have hmβ : 0 ≤ (W.maxDeg : ℝ) * θ.β := mul_nonneg (Nat.cast_nonneg _) θ.β_nonneg
    rw [Pi.sub_apply, Real.norm_eq_abs]; dsimp only [v]; split_ifs with hp
    · set q1 : SupportedPair W := ⟨(p.1.1 + 1, p.1.2), p.2.1, Nat.succ_le_of_lt hp⟩
      rw [show (θ.μ - θ.exitRate p.1.2 p.1.1 * clamp01 (u p) +
            θ.infRate p.1.2 p.1.1 * avgClamp u * clamp01 (u q1)) -
          (θ.μ - θ.exitRate p.1.2 p.1.1 * clamp01 (w p) +
            θ.infRate p.1.2 p.1.1 * avgClamp w * clamp01 (w q1)) =
          -θ.exitRate p.1.2 p.1.1 * (clamp01 (u p) - clamp01 (w p)) +
            θ.infRate p.1.2 p.1.1 * (avgClamp u * clamp01 (u q1) -
              avgClamp w * clamp01 (w q1)) by ring]
      have h1 : |-θ.exitRate p.1.2 p.1.1 * (clamp01 (u p) - clamp01 (w p))| ≤
          (θ.γ + (W.maxDeg : ℝ) * θ.β) * dist u w := by
        rw [abs_mul, abs_neg, abs_of_nonneg (θ.exitRate_pos p.1.2 p.1.1).le]
        exact mul_le_mul (exitRate_le_add_maxDeg θ p.2.1)
          (le_trans (abs_clamp01_sub_le _ _) (hcomp p)) (abs_nonneg _) (add_nonneg θ.γ_pos.le hmβ)
      have h2 : |θ.infRate p.1.2 p.1.1 * (avgClamp u * clamp01 (u q1) -
            avgClamp w * clamp01 (w q1))| ≤ ((W.maxDeg : ℝ) * θ.β) * (2 * dist u w) := by
        rw [abs_mul, abs_of_nonneg (θ.infRate_nonneg p.1.2 p.1.1)]
        exact mul_le_mul (infRate_le_maxDeg_mul θ p.2.1)
          ((abs_clamp01_mul_sub_le (havg_nn w) (havg_le w)).trans
            (by linarith [havg_lip u w, hcomp q1])) (abs_nonneg _) hmβ
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by rw [hK]; ring))
    · rw [show (θ.μ - θ.exitRate p.1.2 p.1.2 * clamp01 (u p)) -
          (θ.μ - θ.exitRate p.1.2 p.1.2 * clamp01 (w p)) =
          -θ.exitRate p.1.2 p.1.2 * (clamp01 (u p) - clamp01 (w p)) by ring,
        abs_mul, abs_neg, BranchingParams.exitRate_self, abs_of_nonneg θ.γ_pos.le]
      have h1 := mul_le_mul_of_nonneg_left (le_trans (abs_clamp01_sub_le _ _) (hcomp p)) θ.γ_pos.le
      nlinarith [dist_nonneg (x := u) (y := w)]
  let sol := ODE.globalSolution v hv (fun _ => 1)
  have hsol_cont : ∀ p : SupportedPair W, Continuous (fun t => sol t p) := fun p =>
    (continuous_apply p).comp (ODE.continuous_globalSolution_apply v hv (fun _ => 1))
  have hsol_deriv : ∀ p : SupportedPair W, ∀ t : ℝ, HasDerivAt (fun s => sol s p) (v (sol t) p) t :=
    fun p t => hasDerivAt_pi.mp (ODE.hasDerivAt_globalSolution v hv (fun _ => 1) t) p
  have hsol_nonneg : ∀ {t : ℝ}, 0 ≤ t → ∀ p : SupportedPair W, 0 ≤ sol t p := fun {t} ht p => by
    let f : SupportedPair W → ℝ → ℝ := fun q s => -Real.exp (-s) * sol s q
    let f' : SupportedPair W → ℝ → ℝ :=
      fun q s => Real.exp (-s) * sol s q + -Real.exp (-s) * v (sol s) q
    have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') ht
      (fun q => ((Real.continuous_exp.comp continuous_neg).neg.continuousOn).mul
        (hsol_cont q).continuousOn)
      (fun q s _ => ((by convert (hasDerivAt_exp_mul (-1) s).fun_neg using 1 <;> simp :
        HasDerivAt (fun u : ℝ => -Real.exp (-u)) (Real.exp (-s)) s)).mul (hsol_deriv q s))
      (fun q => by simp [f, sol, ODE.globalSolution_zero])
      (fun q s _ hpos _ => by
        have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
        have hsol_neg : sol s q < 0 := by dsimp only [f] at hpos; nlinarith
        have hcl0 : clamp01 (sol s q) = 0 := max_eq_left (le_trans (min_le_right _ _) hsol_neg.le)
        have hv_nn : 0 ≤ v (sol s) q := by
          dsimp only [v]; split_ifs with hq <;> simp only [hcl0, mul_zero, sub_zero]
          · exact add_nonneg θ.μ_nonneg (mul_nonneg
              (mul_nonneg (θ.infRate_nonneg q.1.2 q.1.1) (havg_nn _)) (clamp01_nonneg _))
          · exact θ.μ_nonneg
        dsimp only [f']; nlinarith) p t (right_mem_Icc.mpr ht)
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _; dsimp only [f] at hle; nlinarith
  have hsol_le_one : ∀ {t : ℝ}, 0 ≤ t → ∀ p : SupportedPair W, sol t p ≤ 1 := fun {t} ht p => by
    let f : SupportedPair W → ℝ → ℝ := fun q s => Real.exp (-s) * (sol s q - 1)
    let f' : SupportedPair W → ℝ → ℝ := fun q s =>
      -Real.exp (-s) * (sol s q - 1) + Real.exp (-s) * (v (sol s) q - 0)
    have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') ht
      (fun q => ((Real.continuous_exp.comp continuous_neg).continuousOn).mul
        (((hsol_cont q).sub continuous_const).continuousOn))
      (fun q s _ => ((by simpa using hasDerivAt_exp_mul (-1) s :
        HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s)).mul
          ((hsol_deriv q s).sub (hasDerivAt_const s 1)))
      (fun q => by simp [f, sol, ODE.globalSolution_zero])
      (fun q s _ hpos _ => by
        have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
        have hsol_gt : 1 < sol s q := by dsimp only [f] at hpos; nlinarith
        have hcl1 : clamp01 (sol s q) = 1 := by
          rw [clamp01, min_eq_left hsol_gt.le, max_eq_right zero_le_one]
        have hv_np : v (sol s) q ≤ 0 := by
          dsimp only [v]; split_ifs with hq <;> simp only [hcl1, mul_one]
          · have hprod : avgClamp (sol s) *
                clamp01 (sol s ⟨(q.1.1 + 1, q.1.2), q.2.1, Nat.succ_le_of_lt hq⟩) ≤ 1 := by
              nlinarith [havg_nn (sol s), havg_le (sol s),
                clamp01_nonneg (sol s ⟨(q.1.1 + 1, q.1.2), q.2.1, Nat.succ_le_of_lt hq⟩),
                clamp01_le_one (sol s ⟨(q.1.1 + 1, q.1.2), q.2.1, Nat.succ_le_of_lt hq⟩)]
            have hce : θ.exitRate q.1.2 q.1.1 = θ.μ + θ.σ + θ.infRate q.1.2 q.1.1 := by
              rw [BranchingParams.exitRate_def, BranchingParams.γ_def]
            have h1 := mul_le_mul_of_nonneg_left hprod (θ.infRate_nonneg q.1.2 q.1.1)
            linarith [θ.σ_nonneg]
          · rw [BranchingParams.exitRate_self, BranchingParams.γ_def]; linarith [θ.σ_nonneg]
        dsimp only [f']; nlinarith) p t (right_mem_Icc.mpr ht)
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _; dsimp only [f] at hle; nlinarith
  let E : ℕ → ℕ → ℝ → ℝ := fun i k t =>
    if h : k ≤ W.maxDeg ∧ i ≤ k then sol t ⟨(i, k), h⟩ else 0
  refine ⟨E, ⟨fun k _ t _ => by simp [E],
    fun k hk i hi => by simp [E, hk, hi, sol, ODE.globalSolution_zero],
    fun k hk i hi => by simpa [E, hk, hi] using (hsol_cont ⟨(i, k), hk, hi⟩).continuousOn,
    fun k hk i hi t ht => ?_⟩, fun k hk i hi t ht => ?_⟩
  · have hd : HasDerivAt (E i k) (v (sol t) ⟨(i, k), hk, hi⟩) t := by
      have heq : E i k = fun s => sol s ⟨(i, k), hk, hi⟩ := by ext s; simp [E, hk, hi]
      rw [heq]; exact hsol_deriv ⟨(i, k), hk, hi⟩ t
    have hcl : ∀ q : SupportedPair W, clamp01 (sol t q) = sol t q := fun q => by
      rw [clamp01, min_eq_right (hsol_le_one ht q), max_eq_right (hsol_nonneg ht q)]
    have havg_eq : avgClamp (sol t) = avgNewbornUnobs W E t := by
      dsimp only [avgClamp]; rw [avgNewbornUnobs_def]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      simp only [hℓ', ↓reduceDIte, hcl, E, Nat.zero_le, and_self]
    have hrhs : v (sol t) ⟨(i, k), hk, hi⟩ =
        θ.μ - θ.exitRate k i * E i k t + θ.infRate k i * avgNewbornUnobs W E t * E (i + 1) k t := by
      rcases lt_or_eq_of_le hi with hlt | hik
      · simp only [v, hlt, ↓reduceDIte, hcl, havg_eq, E, hk, hi, Nat.succ_le_of_lt hlt, and_self]
      · subst hik
        have hEq : E i i t = sol t ⟨(i, i), hk, le_rfl⟩ := by simp [E, hk]
        have hBnd : E (i + 1) i t = 0 := by simp [E]
        simp only [v, lt_irrefl i, ↓reduceDIte, hcl, hEq, hBnd, BranchingParams.infRate_self,
          zero_mul, add_zero]
    rw [← hrhs]; exact hd.hasDerivWithinAt
  · simp only [E, hk, hi, and_self, ↓reduceDIte]
    exact ⟨hsol_nonneg ht ⟨(i, k), hk, hi⟩, hsol_le_one ht ⟨(i, k), hk, hi⟩⟩

/-- Global existence of a solution `E` to `IsRandomUnobsSol W θ E` (`prop:E-random`). -/
theorem exists_isRandomUnobsSol (W : DegreeDist) (θ : BranchingParams) :
    ∃ E : ℕ → ℕ → ℝ → ℝ, IsRandomUnobsSol W θ E :=
  let ⟨E, hE, _⟩ := exists_isRandomUnobsSol_bounded W θ; ⟨E, hE⟩

/-- Uniqueness of solutions to `IsRandomUnobsSol` on `[0, ∞)` (`eq:E_random`). -/
theorem eq_of_isRandomUnobsSol {W : DegreeDist} {θ : BranchingParams} {E₁ E₂ : ℕ → ℕ → ℝ → ℝ}
    (hE₁ : IsRandomUnobsSol W θ E₁) (hE₂ : IsRandomUnobsSol W θ E₂)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    E₁ i k t = E₂ i k t := by
  have hexists_unif : ∀ {E : ℕ → ℕ → ℝ → ℝ},
      (∀ k' ≤ W.maxDeg, ∀ i' ≤ k', ContinuousOn (E i' k') (Icc 0 t)) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k' ≤ W.maxDeg, ∀ i' ≤ k', ∀ s ∈ Icc 0 t, |E i' k' s| ≤ B := by
    intro E hcont
    choose fmax hfmax using fun p : SupportedPair W =>
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht⟩ (hcont p.1.2 p.2.1 p.1.1 p.2.2).norm
    refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty
        fun p : SupportedPair W => |E p.1.1 p.1.2 (fmax p)|), le_max_left _ _,
      fun k' hk' i' hi' s hs => ?_⟩
    set p : SupportedPair W := ⟨(i', k'), hk', hi'⟩
    exact ((hfmax p).2 hs).trans ((Finset.le_sup' (fun q : SupportedPair W =>
      |E q.1.1 q.1.2 (fmax q)|) (Finset.mem_univ p)).trans (le_max_right _ _))
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := hexists_unif fun k' hk' i' hi' =>
    (hE₁.continuousOn hk' (Nat.le_succ_of_le hi')).mono Icc_subset_Ici_self
  obtain ⟨B₂, _, hB₂⟩ := hexists_unif fun k' hk' i' hi' =>
    (hE₂.continuousOn hk' (Nat.le_succ_of_le hi')).mono Icc_subset_Ici_self
  let B : ℝ := max B₁ B₂
  have hB_nn : 0 ≤ B := le_trans hB₁_nn (le_max_left _ _)
  let A : Bool → ℕ → ℕ → ℝ → ℝ := fun b => if b then E₁ else E₂
  have hA : ∀ b : Bool, IsRandomUnobsSol W θ (A b) := fun b => by cases b <;> assumption
  have hAB : ∀ b : Bool, ∀ k' ≤ W.maxDeg, ∀ i' ≤ k', ∀ s ∈ Icc 0 t, |A b i' k' s| ≤ B :=
    fun b k' hk' i' hi' s hs => by
      cases b <;> [exact le_trans (hB₂ k' hk' i' hi' s hs) (le_max_right _ _);
        exact le_trans (hB₁ k' hk' i' hi' s hs) (le_max_left _ _)]
  let L : ℝ := 2 * ((W.maxDeg : ℝ) * θ.β * B) + 1
  let f : Bool × SupportedPair W → ℝ → ℝ :=
    fun p s => Real.exp (-L * s) * (A p.1 p.2.1.1 p.2.1.2 s - A (!p.1) p.2.1.1 p.2.1.2 s)
  let f' : Bool × SupportedPair W → ℝ → ℝ := fun p s =>
    (-L * Real.exp (-L * s)) * (A p.1 p.2.1.1 p.2.1.2 s - A (!p.1) p.2.1.1 p.2.1.2 s) +
      Real.exp (-L * s) *
        ((θ.μ - θ.exitRate p.2.1.2 p.2.1.1 * A p.1 p.2.1.1 p.2.1.2 s +
            θ.infRate p.2.1.2 p.2.1.1 * avgNewbornUnobs W (A p.1) s *
              A p.1 (p.2.1.1 + 1) p.2.1.2 s) -
          (θ.μ - θ.exitRate p.2.1.2 p.2.1.1 * A (!p.1) p.2.1.1 p.2.1.2 s +
            θ.infRate p.2.1.2 p.2.1.1 * avgNewbornUnobs W (A (!p.1)) s *
              A (!p.1) (p.2.1.1 + 1) p.2.1.2 s))
  have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') ht
    (fun p => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((((hA p.1).continuousOn p.2.2.1 (Nat.le_succ_of_le p.2.2.2)).mono Icc_subset_Ici_self).sub
        (((hA (!p.1)).continuousOn p.2.2.1 (Nat.le_succ_of_le p.2.2.2)).mono
          Icc_subset_Ici_self)))
    (fun p s hs => by
      convert (hasDerivAt_exp_mul (-L) s).mul (((hA p.1).hasDerivAt p.2.2.1 p.2.2.2 hs.1).sub
        ((hA (!p.1)).hasDerivAt p.2.2.1 p.2.2.2 hs.1)) using 1)
    (fun p => by simp [f, (hA p.1).initial p.2.2.1 p.2.2.2, (hA (!p.1)).initial p.2.2.1 p.2.2.2])
    (fun p s hs hpos hmax => by
      set i' := p.2.1.1; set k' := p.2.1.2; set fm := f p s
      have hnonlin : Real.exp (-L * s) * (θ.infRate k' i' *
          (avgNewbornUnobs W (A p.1) s * A p.1 (i' + 1) k' s -
            avgNewbornUnobs W (A (!p.1)) s * A (!p.1) (i' + 1) k' s)) ≤
          (2 * ((W.maxDeg : ℝ) * θ.β * B)) * fm := by
        rcases Nat.eq_or_lt_of_le (p.2.2.2 : i' ≤ k') with hmk | hmlt
        · rw [show i' = k' from hmk, BranchingParams.infRate_self, zero_mul, mul_zero]
          exact mul_nonneg (mul_nonneg zero_le_two
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) θ.β_nonneg) hB_nn)) hpos.le
        · have habs : ∀ q : SupportedPair W, |f (p.1, q) s| ≤ fm := fun q => abs_le.mpr
            ⟨by have h := hmax (!p.1, q); dsimp only [f] at h ⊢
                simp only [Bool.not_not] at h; linarith, hmax (p.1, q)⟩
          have hs_mem : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
          have hB1 := hAB p.1 k' p.2.2.1 (i' + 1) (Nat.succ_le_of_lt hmlt) s hs_mem
          have hBavg : |avgNewbornUnobs W (A (!p.1)) s| ≤ B := by
            rw [avgNewbornUnobs_def]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ ℓ ∈ Finset.range (W.maxDeg + 1), |W.w ℓ * A (!p.1) 0 ℓ s|
                ≤ ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * B := Finset.sum_le_sum fun ℓ hℓ => by
                  have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
                  rw [abs_mul, abs_of_nonneg (W.w_nonneg ℓ)]
                  exact mul_le_mul_of_nonneg_left
                    (hAB (!p.1) ℓ hℓ' 0 (Nat.zero_le ℓ) s hs_mem) (W.w_nonneg ℓ)
              _ = B := by rw [← Finset.sum_mul, W.w_sum_one, one_mul]
          have hd0 : |Real.exp (-L * s) *
              (avgNewbornUnobs W (A p.1) s - avgNewbornUnobs W (A (!p.1)) s)| ≤ fm := by
            have heq : Real.exp (-L * s) *
                (avgNewbornUnobs W (A p.1) s - avgNewbornUnobs W (A (!p.1)) s) =
                ∑ ℓ ∈ Finset.range (W.maxDeg + 1), if hℓ : ℓ ≤ W.maxDeg then
                  W.w ℓ * f (p.1, ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩) s else 0 := by
              rw [avgNewbornUnobs_def, avgNewbornUnobs_def, ← Finset.sum_sub_distrib,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
              simp only [hℓ', ↓reduceDIte]; dsimp only [f]; ring
            rw [heq]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ ℓ ∈ Finset.range (W.maxDeg + 1), |if hℓ : ℓ ≤ W.maxDeg then
                    W.w ℓ * f (p.1, ⟨(0, ℓ), hℓ, Nat.zero_le ℓ⟩) s else 0|
                ≤ ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ * fm := Finset.sum_le_sum fun ℓ hℓ => by
                  have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
                  simp only [hℓ', ↓reduceDIte, abs_mul, abs_of_nonneg (W.w_nonneg ℓ)]
                  exact mul_le_mul_of_nonneg_left (habs ⟨(0, ℓ), hℓ', Nat.zero_le ℓ⟩) (W.w_nonneg ℓ)
              _ = fm := by rw [← Finset.sum_mul, W.w_sum_one, one_mul]
          set d1 := f (p.1, ⟨(i' + 1, k'), p.2.2.1, Nat.succ_le_of_lt hmlt⟩) s
          have hprod : Real.exp (-L * s) * (avgNewbornUnobs W (A p.1) s * A p.1 (i' + 1) k' s -
              avgNewbornUnobs W (A (!p.1)) s * A (!p.1) (i' + 1) k' s) ≤ 2 * B * fm := by
            rw [show Real.exp (-L * s) * (avgNewbornUnobs W (A p.1) s * A p.1 (i' + 1) k' s -
                avgNewbornUnobs W (A (!p.1)) s * A (!p.1) (i' + 1) k' s) =
                (Real.exp (-L * s) * (avgNewbornUnobs W (A p.1) s -
                  avgNewbornUnobs W (A (!p.1)) s)) * A p.1 (i' + 1) k' s +
                avgNewbornUnobs W (A (!p.1)) s * d1 by dsimp only [d1, f]; ring]
            calc (Real.exp (-L * s) * (avgNewbornUnobs W (A p.1) s -
                    avgNewbornUnobs W (A (!p.1)) s)) * A p.1 (i' + 1) k' s +
                  avgNewbornUnobs W (A (!p.1)) s * d1
                ≤ |(Real.exp (-L * s) * (avgNewbornUnobs W (A p.1) s -
                    avgNewbornUnobs W (A (!p.1)) s)) * A p.1 (i' + 1) k' s| +
                  |avgNewbornUnobs W (A (!p.1)) s * d1| :=
                  add_le_add (le_abs_self _) (le_abs_self _)
              _ = |Real.exp (-L * s) * (avgNewbornUnobs W (A p.1) s -
                    avgNewbornUnobs W (A (!p.1)) s)| * |A p.1 (i' + 1) k' s| +
                  |avgNewbornUnobs W (A (!p.1)) s| * |d1| := by
                  rw [abs_mul _ (A p.1 (i' + 1) k' s), abs_mul _ d1]
              _ ≤ fm * B + B * fm := add_le_add (mul_le_mul hd0 hB1 (abs_nonneg _) hpos.le)
                  (mul_le_mul hBavg (habs ⟨(i' + 1, k'), p.2.2.1, Nat.succ_le_of_lt hmlt⟩)
                    (abs_nonneg _) hB_nn)
              _ = 2 * B * fm := by ring
          calc Real.exp (-L * s) * (θ.infRate k' i' * (avgNewbornUnobs W (A p.1) s *
                A p.1 (i' + 1) k' s - avgNewbornUnobs W (A (!p.1)) s * A (!p.1) (i' + 1) k' s))
              = θ.infRate k' i' * (Real.exp (-L * s) * (avgNewbornUnobs W (A p.1) s *
                  A p.1 (i' + 1) k' s - avgNewbornUnobs W (A (!p.1)) s *
                  A (!p.1) (i' + 1) k' s)) := by ring
            _ ≤ θ.infRate k' i' * (2 * B * fm) :=
                mul_le_mul_of_nonneg_left hprod (θ.infRate_nonneg k' i')
            _ ≤ (2 * ((W.maxDeg : ℝ) * θ.β * B)) * fm := by
                have hle_deg := infRate_le_maxDeg_mul θ (i := i') p.2.2.1
                have h1 := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_deg hB_nn) zero_le_two)
                  hpos.le
                linarith
      have hexit : 0 < θ.exitRate k' i' := θ.exitRate_pos k' i'
      rw [show f' p s = -(θ.exitRate k' i' + L) * fm + Real.exp (-L * s) * (θ.infRate k' i' *
          (avgNewbornUnobs W (A p.1) s * A p.1 (i' + 1) k' s -
            avgNewbornUnobs W (A (!p.1)) s * A (!p.1) (i' + 1) k' s)) by
        dsimp only [f, f', fm, i', k']; ring]
      dsimp only [L]; nlinarith)
  have h1 := hle (true, ⟨(i, k), hk, hi⟩) t (right_mem_Icc.mpr ht)
  have h2 := hle (false, ⟨(i, k), hk, hi⟩) t (right_mem_Icc.mpr ht)
  dsimp only [f, A] at h1 h2
  simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false] at h1 h2
  have hexp_pos : 0 < Real.exp (-L * t) := Real.exp_pos _; nlinarith

namespace IsRandomUnobsSol

/-- Non-negativity `0 ≤ E i k t` for `i ≤ k ≤ W.maxDeg` and `0 ≤ t`. -/
theorem nonneg {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ E i k t := by
  obtain ⟨E₀, hE₀, hE₀_bnd⟩ := exists_isRandomUnobsSol_bounded W θ
  rw [eq_of_isRandomUnobsSol hE hE₀ hk hi ht]; exact (hE₀_bnd k hk i hi t ht).1

/-- Upper bound `E i k t ≤ 1` for `i ≤ k ≤ W.maxDeg` and `0 ≤ t`. -/
theorem le_one {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : 0 ≤ t) : E i k t ≤ 1 := by
  obtain ⟨E₀, hE₀, hE₀_bnd⟩ := exists_isRandomUnobsSol_bounded W θ
  rw [eq_of_isRandomUnobsSol hE hE₀ hk hi ht]; exact (hE₀_bnd k hk i hi t ht).2

private theorem succ_nonneg {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ E (i + 1) k t := by
  rcases lt_or_eq_of_le hi with hlt | rfl
  · exact hE.nonneg hk (Nat.succ_le_of_lt hlt) ht
  · rw [hE.boundary hk ht]

private theorem succ_le_one {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : 0 ≤ t) : E (i + 1) k t ≤ 1 := by
  rcases lt_or_eq_of_le hi with hlt | rfl
  · exact hE.le_one hk (Nat.succ_le_of_lt hlt) ht
  · rw [hE.boundary hk ht]; exact zero_le_one

/-- Exponential lower bound `exp (-exitRate k i * t) ≤ E i k t` for `i ≤ k ≤ W.maxDeg` and
`0 ≤ t`. -/
theorem exp_neg_le {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : 0 ≤ t) : Real.exp (-θ.exitRate k i * t) ≤ E i k t := by
  let c := θ.exitRate k i
  let g : ℝ → ℝ := fun s => Real.exp (c * s) * E i k s
  let g' : ℝ → ℝ := fun s =>
    Real.exp (c * s) * (θ.μ + θ.infRate k i * avgNewbornUnobs W E s * E (i + 1) k s)
  have havg_cont := avgNewbornUnobs_continuousOn W fun ℓ hℓ => hE.continuousOn hℓ (Nat.zero_le _)
  have hg'_cont : ContinuousOn g' (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (continuousOn_const.add ((continuousOn_const.mul (havg_cont.mono Icc_subset_Ici_self)).mul
        ((hE.continuousOn hk (Nat.succ_le_succ hi)).mono Icc_subset_Ici_self)))
  have hg'_int : IntervalIntegrable g' volume 0 t := by
    rw [← uIcc_of_le ht] at hg'_cont; exact hg'_cont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := g) ht
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((hE.continuousOn hk (Nat.le_succ_of_le hi)).mono Icc_subset_Ici_self))
    (fun s hs => by
      refine ((hasDerivAt_exp_mul c s).mul (hE.hasDerivAt hk hi hs.1)).congr_deriv ?_
      dsimp only [g', c]; ring) hg'_int
  have hg0 : g 0 = 1 := by simp [g, hE.initial hk hi]
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g' s := intervalIntegral.integral_nonneg ht fun s hs =>
    mul_nonneg (Real.exp_nonneg _) (add_nonneg θ.μ_nonneg (mul_nonneg
      (mul_nonneg (θ.infRate_nonneg k i)
        (avgNewbornUnobs_nonneg W fun ℓ hℓ => hE.nonneg hℓ (Nat.zero_le ℓ) hs.1))
      (hE.succ_nonneg hk hi hs.1)))
  have hgt : 1 ≤ Real.exp (c * t) * E i k t := by linarith
  calc Real.exp (-c * t) = Real.exp (-c * t) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-c * t) * (Real.exp (c * t) * E i k t) :=
        mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
    _ = E i k t := by rw [← mul_assoc, ← Real.exp_add]; simp

/-- Strict positivity `0 < E i k t` for `i ≤ k ≤ W.maxDeg` and `0 ≤ t`. -/
theorem pos {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : 0 ≤ t) : 0 < E i k t :=
  lt_of_lt_of_le (Real.exp_pos _) (hE.exp_neg_le hk hi ht)

/-- Quantitative upper bound `(σ / exitRate k i) * (1 - exp (-exitRate k i * t)) ≤ 1 - E i k t`
for `i ≤ k ≤ W.maxDeg` and `0 ≤ t`. -/
theorem sub_le_one_of_pos {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : 0 ≤ t) :
    (θ.σ / θ.exitRate k i) * (1 - Real.exp (-θ.exitRate k i * t)) ≤ 1 - E i k t := by
  let c := θ.exitRate k i
  let h : ℝ → ℝ := fun s => Real.exp (c * s) * (1 - E i k s)
  let h' : ℝ → ℝ := fun s => Real.exp (c * s) *
    (θ.σ + θ.infRate k i * (1 - avgNewbornUnobs W E s * E (i + 1) k s))
  let lb : ℝ → ℝ := fun s => Real.exp (c * s) * θ.σ
  have havg_cont := avgNewbornUnobs_continuousOn W fun ℓ hℓ => hE.continuousOn hℓ (Nat.zero_le _)
  have hh'_cont : ContinuousOn h' (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub
        ((havg_cont.mono Icc_subset_Ici_self).mul
          ((hE.continuousOn hk (Nat.succ_le_succ hi)).mono Icc_subset_Ici_self)))))
  have hh'_int : IntervalIntegrable h' volume 0 t := by
    rw [← uIcc_of_le ht] at hh'_cont; exact hh'_cont.intervalIntegrable
  have hlb_int : IntervalIntegrable lb volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := h) ht
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (continuousOn_const.sub ((hE.continuousOn hk (Nat.le_succ_of_le hi)).mono
        Icc_subset_Ici_self)))
    (fun s hs => by
      refine ((hasDerivAt_exp_mul c s).mul ((hasDerivAt_const s 1).sub
        (hE.hasDerivAt hk hi hs.1))).congr_deriv ?_
      have hce : c = θ.μ + θ.σ + θ.infRate k i := by
        dsimp only [c]; rw [BranchingParams.exitRate_def, BranchingParams.γ_def]
      dsimp only [h']; simp only [Pi.sub_apply]
      rw [hce, show θ.exitRate k i = θ.μ + θ.σ + θ.infRate k i from by
        rw [BranchingParams.exitRate_def, BranchingParams.γ_def]]; ring) hh'_int
  have hh0 : h 0 = 0 := by simp [h, hE.initial hk hi]
  have hlb_eval : ∫ s in (0 : ℝ)..t, lb s = (θ.σ / c) * (Real.exp (c * t) - 1) := by
    have hG : ∀ s : ℝ, HasDerivAt (fun u => (θ.σ / c) * Real.exp (c * u)) (lb s) s := fun s => by
      convert (hasDerivAt_exp_mul c s).const_mul (θ.σ / c) using 1
      dsimp only [lb]; rw [← mul_assoc, div_mul_cancel₀ _ (θ.exitRate_ne_zero k i), mul_comm]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG s) hlb_int]; simp [mul_sub]
  have hmono : ∫ s in (0 : ℝ)..t, lb s ≤ ∫ s in (0 : ℝ)..t, h' s := by
    refine intervalIntegral.integral_mono_on ht hlb_int hh'_int fun s hs => ?_
    have hprod_le : avgNewbornUnobs W E s * E (i + 1) k s ≤ 1 := by
      have ha1 := avgNewbornUnobs_le_one fun ℓ hℓ => hE.le_one hℓ (Nat.zero_le ℓ) hs.1
      have hb0 := hE.succ_nonneg hk hi hs.1
      have hb1 := hE.succ_le_one hk hi hs.1
      exact (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (θ.infRate_nonneg k i) (sub_nonneg.mpr hprod_le)))
      (Real.exp_nonneg _)
  have hrel : (θ.σ / c) * (Real.exp (c * t) - 1) ≤ Real.exp (c * t) * (1 - E i k t) := by
    linarith [hftc, hh0, hlb_eval, hmono]
  calc (θ.σ / c) * (1 - Real.exp (-c * t))
      = Real.exp (-c * t) * ((θ.σ / c) * (Real.exp (c * t) - 1)) := by
        rw [show Real.exp (-c * t) * ((θ.σ / c) * (Real.exp (c * t) - 1)) =
            (θ.σ / c) * (Real.exp (-c * t) * Real.exp (c * t) - Real.exp (-c * t)) by ring,
          ← Real.exp_add]; simp
    _ ≤ Real.exp (-c * t) * (Real.exp (c * t) * (1 - E i k t)) :=
        mul_le_mul_of_nonneg_left hrel (Real.exp_pos _).le
    _ = 1 - E i k t := by rw [← mul_assoc, ← Real.exp_add]; simp

/-- Strict upper bound `E i k t < 1` whenever `0 < θ.σ`, `i ≤ k ≤ W.maxDeg`, and `0 < t`. -/
theorem lt_one {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    (hσ : 0 < θ.σ) {t : ℝ} (ht : 0 < t) : E i k t < 1 := by
  have hpos_ratio : 0 < θ.σ / θ.exitRate k i := div_pos hσ (θ.exitRate_pos k i)
  have hpos_factor : 0 < 1 - Real.exp (-θ.exitRate k i * t) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (θ.exitRate_pos k i)) ht))
  linarith [mul_pos hpos_ratio hpos_factor, hE.sub_le_one_of_pos hk hi ht.le]

/-- Monotonicity in the already-infected contact index: `E_{(i, k)}(t) ≤ E_{(i+1, k)}(t)` for
`i < k ≤ W.maxDeg` and `0 ≤ t`. -/
theorem mono_deg_idx {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i < k)
    {t : ℝ} (ht : 0 ≤ t) : E i k t ≤ E (i + 1) k t := by
  suffices h : ∀ d m : ℕ, k - m = d → m < k → ∀ s ∈ Icc 0 t, E m k s ≤ E (m + 1) k s from
    h (k - i) i rfl hi t (right_mem_Icc.mpr ht)
  intro d; induction d with
  | zero => intro m hm_eq hm_lt; omega
  | succ d ih =>
    intro m hm_eq hm_lt s hs
    have hm_le : m ≤ k := hm_lt.le; have hm1_le : m + 1 ≤ k := Nat.succ_le_of_lt hm_lt
    let f : Unit → ℝ → ℝ := fun _ u => E m k u - E (m + 1) k u
    let f' : Unit → ℝ → ℝ := fun _ u =>
      (θ.μ - θ.exitRate k m * E m k u + θ.infRate k m * avgNewbornUnobs W E u * E (m + 1) k u) -
        (θ.μ - θ.exitRate k (m + 1) * E (m + 1) k u +
          θ.infRate k (m + 1) * avgNewbornUnobs W E u * E (m + 2) k u)
    have hle := forall_le_zero_of_fin_ode_max (f := f) (f' := f') ht
      (fun _ => ((hE.continuousOn hk (Nat.le_succ_of_le hm_le)).mono Icc_subset_Ici_self).sub
        ((hE.continuousOn hk (Nat.le_succ_of_le hm1_le)).mono Icc_subset_Ici_self))
      (fun _ a ha => (hE.hasDerivAt hk hm_le ha.1).sub (hE.hasDerivAt hk hm1_le ha.1))
      (fun _ => by simp [f, hE.initial hk hm_le, hE.initial hk hm1_le])
      (fun _ a ha hpos _ => by
        have ha_nn : 0 ≤ a := ha.1.le
        have hinf_eq : θ.infRate k m = θ.infRate k (m + 1) + θ.β := by
          rw [BranchingParams.infRate_def, BranchingParams.infRate_def,
            show k - m = (k - (m + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
        have hexit_eq : θ.exitRate k (m + 1) = θ.exitRate k m - θ.β := by
          rw [BranchingParams.exitRate_def, BranchingParams.exitRate_def, hinf_eq]; ring
        rw [show f' () a = -θ.exitRate k m * (E m k a - E (m + 1) k a) -
            θ.β * E (m + 1) k a * (1 - avgNewbornUnobs W E a) -
            θ.infRate k (m + 1) * avgNewbornUnobs W E a * (E (m + 2) k a - E (m + 1) k a) by
          dsimp only [f']; rw [hinf_eq, hexit_eq]; ring]
        have h1 : 0 < θ.exitRate k m * (E m k a - E (m + 1) k a) :=
          mul_pos (θ.exitRate_pos k m) hpos
        have h2 : 0 ≤ θ.β * E (m + 1) k a * (1 - avgNewbornUnobs W E a) :=
          mul_nonneg (mul_nonneg θ.β_nonneg (hE.nonneg hk hm1_le ha_nn))
            (sub_nonneg.mpr (avgNewbornUnobs_le_one fun ℓ hℓ => hE.le_one hℓ (Nat.zero_le ℓ) ha_nn))
        have h3 : 0 ≤ θ.infRate k (m + 1) * avgNewbornUnobs W E a *
            (E (m + 2) k a - E (m + 1) k a) := by
          rcases eq_or_lt_of_le hm1_le with hmk | hmlt
          · simp [hmk]
          · exact mul_nonneg (mul_nonneg (θ.infRate_nonneg k (m + 1))
              (avgNewbornUnobs_nonneg W fun ℓ hℓ => hE.nonneg hℓ (Nat.zero_le ℓ) ha_nn))
              (sub_nonneg.mpr (ih (m + 1) (by omega) hmlt a ⟨ha_nn, ha.2⟩))
        linarith) () s hs
    exact sub_nonpos.mp hle

/-- Specialization to `DegreeDist.deterministic k₀`: `fun i t => E i k₀ t` solves
`IsFixedUnobsSol θ k₀`. -/
theorem toFixedUnobsSol_deterministic {k₀ : ℕ} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol (DegreeDist.deterministic k₀) θ E) :
    IsFixedUnobsSol θ k₀ (fun i t => E i k₀ t) := by
  have hk0 : k₀ ≤ (DegreeDist.deterministic k₀).maxDeg := by rw [DegreeDist.deterministic_maxDeg]
  rw [isFixedUnobsSol_def]
  refine ⟨fun t ht => hE.boundary hk0 ht, fun i hi => hE.initial hk0 hi,
    fun i hi => hE.continuousOn hk0 (Nat.le_succ_of_le hi), fun i hi t ht => ?_⟩
  simpa [avgNewbornUnobs_deterministic] using hE.hasDerivWithinAt hk0 hi ht

end IsRandomUnobsSol

/-! ### Canonical Random-Degree Unobserved Solution `randomUnobs` -/

/-- Canonical global solution `E_{(i, k)}(t)` (`i ≤ k ≤ W.maxDeg`, `t ≥ 0`) of `eq:E_random`. -/
def randomUnobs (W : DegreeDist) (θ : BranchingParams) (i k : ℕ) (t : ℝ) : ℝ :=
  Classical.choose (exists_isRandomUnobsSol W θ) i k t

/-- `randomUnobs W θ` satisfies `IsRandomUnobsSol W θ`. -/
theorem randomUnobs_spec (W : DegreeDist) (θ : BranchingParams) :
    IsRandomUnobsSol W θ (randomUnobs W θ) :=
  Classical.choose_spec (exists_isRandomUnobsSol W θ)

/-- Any solution `E` to `IsRandomUnobsSol W θ E` agrees with `randomUnobs W θ`. -/
theorem randomUnobs_eq_of_sol {W : DegreeDist} {θ : BranchingParams} {E : ℕ → ℕ → ℝ → ℝ}
    (hE : IsRandomUnobsSol W θ E) {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k)
    {t : ℝ} (ht : 0 ≤ t) : randomUnobs W θ i k t = E i k t :=
  eq_of_isRandomUnobsSol (randomUnobs_spec W θ) hE hk hi ht

/-- Boundary condition `randomUnobs W θ (k + 1) k t = 0` for `k ≤ W.maxDeg` and `0 ≤ t`. -/
theorem randomUnobs_boundary (W : DegreeDist) (θ : BranchingParams) {k : ℕ}
    (hk : k ≤ W.maxDeg) {t : ℝ} (ht : 0 ≤ t) : randomUnobs W θ (k + 1) k t = 0 :=
  (randomUnobs_spec W θ).boundary hk ht

/-- Initial condition `randomUnobs W θ i k 0 = 1` for `i ≤ k ≤ W.maxDeg`. -/
@[simp]
theorem randomUnobs_zero (W : DegreeDist) (θ : BranchingParams) {k i : ℕ}
    (hk : k ≤ W.maxDeg) (hi : i ≤ k) : randomUnobs W θ i k 0 = 1 :=
  (randomUnobs_spec W θ).initial hk hi

/-- Continuity of `randomUnobs W θ i k` on `[0, ∞)` for `k ≤ W.maxDeg` and `i ≤ k + 1`. -/
theorem randomUnobs_continuousOn (W : DegreeDist) (θ : BranchingParams) {k i : ℕ}
    (hk : k ≤ W.maxDeg) (hi : i ≤ k + 1) : ContinuousOn (randomUnobs W θ i k) (Ici 0) :=
  (randomUnobs_spec W θ).continuousOn hk hi

/-- Right-derivative ODE relation for `randomUnobs W θ` within `[0, ∞)`. -/
theorem randomUnobs_hasDerivWithinAt (W : DegreeDist) (θ : BranchingParams) {k i : ℕ}
    (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (randomUnobs W θ i k)
      (θ.μ - θ.exitRate k i * randomUnobs W θ i k t +
        θ.infRate k i * avgNewbornUnobs W (randomUnobs W θ) t *
          randomUnobs W θ (i + 1) k t) (Ici 0) t :=
  (randomUnobs_spec W θ).hasDerivWithinAt hk hi ht

/-- Two-sided derivative ODE relation for `randomUnobs W θ` at interior times `0 < t`. -/
theorem randomUnobs_hasDerivAt (W : DegreeDist) (θ : BranchingParams) {k i : ℕ}
    (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (randomUnobs W θ i k)
      (θ.μ - θ.exitRate k i * randomUnobs W θ i k t +
        θ.infRate k i * avgNewbornUnobs W (randomUnobs W θ) t *
          randomUnobs W θ (i + 1) k t) t :=
  (randomUnobs_spec W θ).hasDerivAt hk hi ht

/-- Closed-form saturated identity `randomUnobs W θ k k t = fixedUnobsSat θ t`. -/
theorem randomUnobs_sat (W : DegreeDist) (θ : BranchingParams) {k : ℕ}
    (hk : k ≤ W.maxDeg) {t : ℝ} (ht : 0 ≤ t) :
    randomUnobs W θ k k t = fixedUnobsSat θ t :=
  (randomUnobs_spec W θ).eq_fixedUnobsSat hk ht

/-- Non-negativity `0 ≤ randomUnobs W θ i k t` for `i ≤ k ≤ W.maxDeg` and `0 ≤ t`. -/
theorem randomUnobs_nonneg (W : DegreeDist) (θ : BranchingParams) {k i : ℕ}
    (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ randomUnobs W θ i k t := (randomUnobs_spec W θ).nonneg hk hi ht

/-- Upper bound `randomUnobs W θ i k t ≤ 1` for `i ≤ k ≤ W.maxDeg` and `0 ≤ t`. -/
theorem randomUnobs_le_one (W : DegreeDist) (θ : BranchingParams) {k i : ℕ}
    (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    randomUnobs W θ i k t ≤ 1 := (randomUnobs_spec W θ).le_one hk hi ht

/-- Strict positivity `0 < randomUnobs W θ i k t` for `i ≤ k ≤ W.maxDeg` and `0 ≤ t`. -/
theorem randomUnobs_pos (W : DegreeDist) (θ : BranchingParams) {k i : ℕ}
    (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    0 < randomUnobs W θ i k t := (randomUnobs_spec W θ).pos hk hi ht

/-- Strict upper bound `randomUnobs W θ i k t < 1` when `0 < θ.σ`, `i ≤ k ≤ W.maxDeg`, `0 < t`. -/
theorem randomUnobs_lt_one (W : DegreeDist) (θ : BranchingParams) {k i : ℕ}
    (hk : k ≤ W.maxDeg) (hi : i ≤ k) (hσ : 0 < θ.σ) {t : ℝ} (ht : 0 < t) :
    randomUnobs W θ i k t < 1 := (randomUnobs_spec W θ).lt_one hk hi hσ ht

/-- Monotonicity `randomUnobs W θ i k t ≤ randomUnobs W θ (i + 1) k t` for `i < k ≤ W.maxDeg`. -/
theorem randomUnobs_mono_idx (W : DegreeDist) (θ : BranchingParams) {k i : ℕ}
    (hk : k ≤ W.maxDeg) (hi : i < k) {t : ℝ} (ht : 0 ≤ t) :
    randomUnobs W θ i k t ≤ randomUnobs W θ (i + 1) k t :=
  (randomUnobs_spec W θ).mono_deg_idx hk hi ht

/-- Non-negativity of `avgNewbornUnobs W (randomUnobs W θ) t` for `0 ≤ t`. -/
theorem randomUnobs_avgNewborn_nonneg (W : DegreeDist) (θ : BranchingParams) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ avgNewbornUnobs W (randomUnobs W θ) t :=
  avgNewbornUnobs_nonneg W fun ℓ hℓ => randomUnobs_nonneg W θ hℓ (Nat.zero_le ℓ) ht

/-- Upper bound `avgNewbornUnobs W (randomUnobs W θ) t ≤ 1` for `0 ≤ t`. -/
theorem randomUnobs_avgNewborn_le_one (W : DegreeDist) (θ : BranchingParams) {t : ℝ}
    (ht : 0 ≤ t) : avgNewbornUnobs W (randomUnobs W θ) t ≤ 1 :=
  avgNewbornUnobs_le_one fun ℓ hℓ => randomUnobs_le_one W θ hℓ (Nat.zero_le ℓ) ht

private theorem exists_support_pos_w (W : DegreeDist) :
    ∃ ℓ ∈ Finset.range (W.maxDeg + 1), 0 < W.w ℓ := by
  by_contra! hle
  have hsum : ∑ ℓ ∈ Finset.range (W.maxDeg + 1), W.w ℓ = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ => le_antisymm (hle ℓ hℓ) (W.w_nonneg ℓ)
  linarith [W.w_sum_one]

/-- Strict positivity `0 < avgNewbornUnobs W (randomUnobs W θ) t` for `0 ≤ t`. -/
theorem randomUnobs_avgNewborn_pos (W : DegreeDist) (θ : BranchingParams) {t : ℝ}
    (ht : 0 ≤ t) : 0 < avgNewbornUnobs W (randomUnobs W θ) t := by
  obtain ⟨ℓ₀, hℓ₀, hw₀⟩ := exists_support_pos_w W
  have hℓ₀' : ℓ₀ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ₀)
  rw [avgNewbornUnobs_def]
  exact lt_of_lt_of_le (mul_pos hw₀ (randomUnobs_pos W θ hℓ₀' (Nat.zero_le ℓ₀) ht))
    (Finset.single_le_sum (fun ℓ hℓ => mul_nonneg (W.w_nonneg ℓ) (randomUnobs_nonneg W θ
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) (Nat.zero_le ℓ) ht)) hℓ₀)

/-- Strict upper bound `avgNewbornUnobs W (randomUnobs W θ) t < 1` when `0 < θ.σ`, `0 < t`. -/
theorem randomUnobs_avgNewborn_lt_one (W : DegreeDist) (θ : BranchingParams)
    (hσ : 0 < θ.σ) {t : ℝ} (ht : 0 < t) : avgNewbornUnobs W (randomUnobs W θ) t < 1 := by
  obtain ⟨ℓ₀, hℓ₀, hw₀⟩ := exists_support_pos_w W
  have hℓ₀' : ℓ₀ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ₀)
  rw [avgNewbornUnobs_def, ← W.w_sum_one]
  refine Finset.sum_lt_sum (fun ℓ hℓ => mul_le_of_le_one_right (W.w_nonneg ℓ)
    (randomUnobs_le_one W θ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) (Nat.zero_le ℓ) ht.le))
    ⟨ℓ₀, hℓ₀, (mul_lt_mul_of_pos_left (randomUnobs_lt_one W θ hℓ₀' (Nat.zero_le ℓ₀) hσ ht)
      hw₀).trans_eq (mul_one _)⟩

/-- Continuity of `avgNewbornUnobs W (randomUnobs W θ)` on `[0, ∞)`. -/
theorem randomUnobs_avgNewborn_continuousOn (W : DegreeDist) (θ : BranchingParams) :
    ContinuousOn (avgNewbornUnobs W (randomUnobs W θ)) (Ici 0) :=
  avgNewbornUnobs_continuousOn W fun ℓ hℓ => randomUnobs_continuousOn W θ hℓ (Nat.zero_le (ℓ + 1))

/-- Deterministic specialization: `randomUnobs (DegreeDist.deterministic k₀) θ i k₀ t =
fixedUnobs θ k₀ i t` for `i ≤ k₀` and `0 ≤ t`. -/
theorem randomUnobs_deterministic (k₀ : ℕ) (θ : BranchingParams) {i : ℕ}
    (hi : i ≤ k₀) {t : ℝ} (ht : 0 ≤ t) :
    randomUnobs (DegreeDist.deterministic k₀) θ i k₀ t = fixedUnobs θ k₀ i t :=
  (fixedUnobs_eq_of_sol
    (randomUnobs_spec (DegreeDist.deterministic k₀) θ).toFixedUnobsSol_deterministic hi ht).symm

/-- Explicit base-degree (`W.maxDeg = 0`) witness: `fixedUnobsSat θ` solves
`IsRandomUnobsSol W θ`. -/
theorem isRandomUnobsSol_zero_maxDeg {W : DegreeDist} (hW : W.maxDeg = 0) (θ : BranchingParams) :
    IsRandomUnobsSol W θ (fun i k t => if i = 0 ∧ k = 0 then fixedUnobsSat θ t else 0) := by
  refine ⟨fun k hk t _ => ?_, fun k hk i hi => ?_, fun k hk i hi => ?_,
    fun k hk i hi t _ => ?_⟩
  · obtain rfl : k = 0 := Nat.le_zero.mp (hk.trans_eq hW); simp
  · obtain rfl : k = 0 := Nat.le_zero.mp (hk.trans_eq hW)
    obtain rfl : i = 0 := Nat.le_zero.mp hi; simp
  · obtain rfl : k = 0 := Nat.le_zero.mp (hk.trans_eq hW)
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    have hcont : Continuous (fixedUnobsSat θ) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        (θ.σ / θ.γ)).const_add (θ.μ / θ.γ) |>.congr fun s => (fixedUnobsSat_def θ s).symm
    simpa using hcont.continuousOn
  · obtain rfl : k = 0 := Nat.le_zero.mp (hk.trans_eq hW)
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simpa [BranchingParams.exitRate_self, BranchingParams.infRate_self] using
      (hasDerivAt_fixedUnobsSat θ t).hasDerivWithinAt

end Papers.arxiv_2606_19405
