module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. L. O'Neil, F. M. Tangerman, J. J. P.
   Veerman, "Complete Expanding Interval Maps are Mixing", arXiv:2610.36292v1,
   https://arxiv.org/abs/2610.36292v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Complete Expanding Interval Maps and Fundamental Partitions

This module formalizes complete expanding interval maps (CEIMs) on `[0, 1]`, their first-level and
`n`-th level fundamental partitions, smooth branch maps, inverse branches, full-measure partition
identities, and Borel measurability, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36292.extendIcc`: zero-outside-`[0, 1]` ambient extension of a map on
  `unitInterval` to `ℝ → ℝ`.
* `Papers.arxiv_2610_36292.FundamentalPartition`: fundamental branch partition data for a map
  `T : unitInterval → unitInterval`.
* `Papers.arxiv_2610_36292.IsCEIM`: complete expanding interval map predicate.
* `Papers.arxiv_2610_36292.FundamentalPartition.nthInvBranch`: `n`-th level inverse branches.
* `Papers.arxiv_2610_36292.FundamentalPartition.nthInterval`,
  `Papers.arxiv_2610_36292.FundamentalPartition.nthOpenInterval`: `n`-th level closed and open
  fundamental intervals.
* `Papers.arxiv_2610_36292.IsCEIM.measurable`: Borel measurability of every complete expanding
  interval map.

## Source correspondence

* `def:mix-CEIM` and `eq:mix-expanding` (`Mixing.tex`, lines 55–78): `FundamentalPartition`,
  `IsCEIM`, `FundamentalPartition.nthInvBranch`, `FundamentalPartition.nthInterval`,
  `FundamentalPartition.nthOpenInterval`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2610_36292

/-! ### Ambient extension from `unitInterval` to `ℝ` -/

/-- Ambient extension of a self-map `T : unitInterval → unitInterval` to `ℝ → ℝ`, taking the value
`0` outside `Set.Icc (0 : ℝ) 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def extendIcc (T : unitInterval → unitInterval) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Icc (0 : ℝ) 1 then (T ⟨x, hx⟩ : ℝ) else 0

/-- Definitional unfolding of `extendIcc`. -/
theorem extendIcc_def (T : unitInterval → unitInterval) (x : ℝ) :
    extendIcc T x = if hx : x ∈ Set.Icc (0 : ℝ) 1 then (T ⟨x, hx⟩ : ℝ) else 0 :=
  rfl

/-- On points of `unitInterval`, `extendIcc T` agrees with `T`. -/
@[simp, grind =]
theorem extendIcc_coe (T : unitInterval → unitInterval) (x : unitInterval) :
    extendIcc T x = T x := by
  simp [extendIcc, x.2]

/-- On `x ∈ Set.Icc 0 1`, `extendIcc T x` evaluates `T` at `⟨x, hx⟩`. -/
theorem extendIcc_of_mem (T : unitInterval → unitInterval) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    extendIcc T x = (T ⟨x, hx⟩ : ℝ) := by
  simp [extendIcc, hx]

/-- Outside `Set.Icc 0 1`, `extendIcc T x` vanishes. -/
theorem extendIcc_of_notMem (T : unitInterval → unitInterval) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    extendIcc T x = 0 := by
  simp [extendIcc, hx]

/-- Iterates of `extendIcc T` commute with the coercion from `unitInterval` to `ℝ`. -/
@[simp, grind =]
theorem iterate_extendIcc_coe (T : unitInterval → unitInterval) (n : ℕ) (x : unitInterval) :
    (extendIcc T)^[n] x = T^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, extendIcc_coe, ih]

/-! ### Complete expanding interval maps and fundamental partitions -/

/-- Fundamental branch partition of `unitInterval` for an interval map
`T : unitInterval → unitInterval`: pairwise disjoint open intervals `(leftEnd i, rightEnd i)` in
`[0, 1]` with countable complement, `C²` full-branch extensions `branchMap i` onto `[0, 1]`,
uniform exponential expansion along branch orbits, and uniform bounded nonlinearity. -/
structure FundamentalPartition (T : unitInterval → unitInterval) (ι : Type*) where
  /-- Left endpoint of the `i`-th first-level fundamental interval. -/
  leftEnd : ι → ℝ
  /-- Right endpoint of the `i`-th first-level fundamental interval. -/
  rightEnd : ι → ℝ
  /-- Smooth extension of the `i`-th branch of `T` to `ℝ → ℝ` on `[leftEnd i, rightEnd i]`. -/
  branchMap : ι → ℝ → ℝ
  /-- Every left endpoint is nonnegative. -/
  zero_le_leftEnd : ∀ i, 0 ≤ leftEnd i
  /-- Every fundamental interval has strictly positive length. -/
  leftEnd_lt_rightEnd : ∀ i, leftEnd i < rightEnd i
  /-- Every right endpoint is at most `1`. -/
  rightEnd_le_one : ∀ i, rightEnd i ≤ 1
  /-- The open first-level fundamental intervals are pairwise disjoint. -/
  pairwise_disjoint_Ioo :
    Pairwise fun i j ↦
      Disjoint (Set.Ioo (leftEnd i) (rightEnd i)) (Set.Ioo (leftEnd j) (rightEnd j))
  /-- The complement in `[0, 1]` of the union of open first-level fundamental intervals is
  countable. -/
  countable_sdiff_iUnion :
    (Set.Icc (0 : ℝ) 1 \ ⋃ i, Set.Ioo (leftEnd i) (rightEnd i)).Countable
  /-- On each open fundamental interval `(leftEnd i, rightEnd i)`, `T` agrees with `branchMap i`. -/
  eqOn_branchMap :
    ∀ i (x : unitInterval), (x : ℝ) ∈ Set.Ioo (leftEnd i) (rightEnd i) →
      (T x : ℝ) = branchMap i x
  /-- Each branch map is `C²` on its closed fundamental interval `[leftEnd i, rightEnd i]`. -/
  contDiffOn_branchMap :
    ∀ i, ContDiffOn ℝ 2 (branchMap i) (Set.Icc (leftEnd i) (rightEnd i))
  /-- Each closed fundamental interval maps surjectively onto `[0, 1]` under `branchMap i`. -/
  image_branchMap_Icc :
    ∀ i, branchMap i '' Set.Icc (leftEnd i) (rightEnd i) = Set.Icc (0 : ℝ) 1
  /-- Uniform exponential expansion along orbits remaining inside open fundamental intervals. -/
  expanding :
    ∃ C > 0, ∃ Δ > 1, ∀ (n : ℕ), 0 < n → ∀ (w : Fin n → ι) (x : unitInterval),
      (∀ k : Fin n, (T^[k.1] x : ℝ) ∈ Set.Ioo (leftEnd (w k)) (rightEnd (w k))) →
      C * Δ ^ n ≤ |deriv ((extendIcc T)^[n]) (x : ℝ)|
  /-- Bounded nonlinearity of `T` on first-level open fundamental intervals. -/
  bounded_nonlinearity :
    ∃ M > 0, ∀ (i : ι), ∀ z ∈ Set.Ioo (leftEnd i) (rightEnd i),
      ∀ u ∈ Set.Ioo (leftEnd i) (rightEnd i),
      |deriv (deriv (extendIcc T)) z / (deriv (extendIcc T) z * deriv (extendIcc T) u)| ≤ M

attribute [nolint defsWithUnderscore]
  FundamentalPartition.leftEnd
  FundamentalPartition.rightEnd
  FundamentalPartition.branchMap

/-- A map `T : unitInterval → unitInterval` is a complete expanding interval map (CEIM) if it
admits a `FundamentalPartition` indexed by a countable, nontrivial index type (at least two and at
most countably many branches). -/
@[expose, nolint defsWithUnderscore]
def IsCEIM (T : unitInterval → unitInterval) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (_ : Nontrivial ι), Nonempty (FundamentalPartition T ι)

/-- Definitional unfolding of `IsCEIM`. -/
theorem isCEIM_def (T : unitInterval → unitInterval) :
    IsCEIM T =
      ∃ (ι : Type) (_ : Countable ι) (_ : Nontrivial ι), Nonempty (FundamentalPartition T ι) :=
  rfl

/-- Characterization of `IsCEIM` by existence of a countable nontrivial fundamental partition. -/
@[simp, grind =]
theorem isCEIM_iff (T : unitInterval → unitInterval) :
    IsCEIM T ↔
      ∃ (ι : Type) (_ : Countable ι) (_ : Nontrivial ι), Nonempty (FundamentalPartition T ι) :=
  Iff.rfl

/-! ### First-level branch regularity, monotonicity, and inverse branches -/

namespace FundamentalPartition

variable {T : unitInterval → unitInterval} {ι : Type*} (P : FundamentalPartition T ι)

/-- Each closed first-level fundamental interval is contained in `[0, 1]`. -/
theorem Icc_subset_unitInterval (i : ι) :
    Set.Icc (P.leftEnd i) (P.rightEnd i) ⊆ Set.Icc (0 : ℝ) 1 :=
  Icc_subset_Icc (P.zero_le_leftEnd i) (P.rightEnd_le_one i)

/-- Each open first-level fundamental interval is contained in `[0, 1]`. -/
theorem Ioo_subset_unitInterval (i : ι) :
    Set.Ioo (P.leftEnd i) (P.rightEnd i) ⊆ Set.Icc (0 : ℝ) 1 :=
  Ioo_subset_Icc_self.trans (P.Icc_subset_unitInterval i)

/-- Every first-level fundamental interval has strictly smaller left endpoint than right
endpoint, hence weak inequality holds. -/
theorem leftEnd_le_rightEnd (i : ι) : P.leftEnd i ≤ P.rightEnd i :=
  (P.leftEnd_lt_rightEnd i).le

private theorem uniqueDiffOn_branchIcc (i : ι) :
    UniqueDiffOn ℝ (Set.Icc (P.leftEnd i) (P.rightEnd i)) :=
  uniqueDiffOn_Icc (P.leftEnd_lt_rightEnd i)

/-- On the open fundamental interval `(leftEnd i, rightEnd i)`, `extendIcc T` agrees with
`branchMap i`. -/
theorem eqOn_extendIcc_branchMap (i : ι) :
    Set.EqOn (extendIcc T) (P.branchMap i) (Set.Ioo (P.leftEnd i) (rightEnd P i)) := by
  intro x hx
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := P.Ioo_subset_unitInterval i hx
  rw [extendIcc_of_mem T hx01]
  exact P.eqOn_branchMap i ⟨x, hx01⟩ hx

/-- Chosen expansion prefactor `C` from `P.expanding`, clamped via `min C 1` so that
`expConst * expRate ^ n ≤ |deriv ((extendIcc T)^[n]) x|` holds for `n = 0` as well. -/
@[nolint defsWithUnderscore]
noncomputable def expConst : ℝ :=
  min P.expanding.choose 1

/-- Chosen exponential expansion rate `Δ > 1` from `P.expanding`. -/
@[nolint defsWithUnderscore]
noncomputable def expRate : ℝ :=
  P.expanding.choose_spec.2.choose

/-- Chosen nonlinearity bound `M > 0` from `P.bounded_nonlinearity`. -/
@[nolint defsWithUnderscore]
noncomputable def nonlinBound : ℝ :=
  P.bounded_nonlinearity.choose

/-- Positivity of `P.expConst`. -/
theorem expConst_pos : 0 < P.expConst :=
  lt_min P.expanding.choose_spec.1 zero_lt_one

/-- `P.expConst` is at most `1`. -/
theorem expConst_le_one : P.expConst ≤ 1 :=
  min_le_right _ _

/-- Strict expansion `1 < P.expRate`. -/
theorem one_lt_expRate : 1 < P.expRate :=
  P.expanding.choose_spec.2.choose_spec.1

/-- Positivity of `P.expRate`. -/
theorem expRate_pos : 0 < P.expRate :=
  zero_lt_one.trans P.one_lt_expRate

/-- Positivity of `P.nonlinBound`. -/
theorem nonlinBound_pos : 0 < P.nonlinBound :=
  P.bounded_nonlinearity.choose_spec.1

/-- Uniform exponential expansion with `P.expConst` and `P.expRate` for all `n ≥ 0` (including
`n = 0`). -/
theorem expConst_mul_pow_le_abs_deriv (n : ℕ) (w : Fin n → ι) (x : unitInterval)
    (hx : ∀ k : Fin n, (T^[k.1] x : ℝ) ∈ Set.Ioo (P.leftEnd (w k)) (P.rightEnd (w k))) :
    P.expConst * P.expRate ^ n ≤ |deriv ((extendIcc T)^[n]) (x : ℝ)| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [P.expConst_le_one]
  · calc
      P.expConst * P.expRate ^ n ≤ P.expanding.choose * P.expRate ^ n :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg P.expRate_pos.le _)
      _ ≤ |deriv ((extendIcc T)^[n]) (x : ℝ)| :=
        P.expanding.choose_spec.2.choose_spec.2 n hn w x hx

/-- Uniform exponential expansion with the raw prefactor `P.expanding.choose` and `P.expRate` for
`0 < n`. -/
theorem expanding_choose_mul_pow_le_abs_deriv {n : ℕ} (hn : 0 < n) (w : Fin n → ι)
    (x : unitInterval)
    (hx : ∀ k : Fin n, (T^[k.1] x : ℝ) ∈ Set.Ioo (P.leftEnd (w k)) (P.rightEnd (w k))) :
    P.expanding.choose * P.expRate ^ n ≤ |deriv ((extendIcc T)^[n]) (x : ℝ)| :=
  P.expanding.choose_spec.2.choose_spec.2 n hn w x hx

/-- First-level bounded nonlinearity with `P.nonlinBound`. -/
theorem abs_deriv_deriv_div_le_nonlinBound (i : ι) {z u : ℝ}
    (hz : z ∈ Set.Ioo (P.leftEnd i) (P.rightEnd i))
    (hu : u ∈ Set.Ioo (P.leftEnd i) (P.rightEnd i)) :
    |deriv (deriv (extendIcc T)) z / (deriv (extendIcc T) z * deriv (extendIcc T) u)| ≤
      P.nonlinBound :=
  P.bounded_nonlinearity.choose_spec.2 i z hz u hu

/-- Continuity of `derivWithin (P.branchMap i) [leftEnd i, rightEnd i]` on
`[leftEnd i, rightEnd i]`. -/
theorem continuousOn_derivWithin_branchMap (i : ι) :
    ContinuousOn (derivWithin (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)))
      (Set.Icc (P.leftEnd i) (P.rightEnd i)) :=
  (P.contDiffOn_branchMap i).continuousOn_derivWithin (P.uniqueDiffOn_branchIcc i) one_le_two

/-- Differentiability of `P.branchMap i` on `[leftEnd i, rightEnd i]`. -/
theorem differentiableOn_branchMap (i : ι) :
    DifferentiableOn ℝ (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) :=
  (P.contDiffOn_branchMap i).differentiableOn two_ne_zero

/-- On `(leftEnd i, rightEnd i)`, `derivWithin` of `branchMap i` on `[leftEnd i, rightEnd i]`,
`deriv (branchMap i)`, and `deriv (extendIcc T)` all coincide. -/
theorem derivWithin_branchMap_eq_deriv_extendIcc (i : ι) {x : ℝ}
    (hx : x ∈ Set.Ioo (P.leftEnd i) (P.rightEnd i)) :
    derivWithin (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) x =
      deriv (extendIcc T) x := by
  have hnhds : Set.Ioo (P.leftEnd i) (P.rightEnd i) ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have hnhds_Icc : Set.Icc (P.leftEnd i) (P.rightEnd i) ∈ 𝓝 x :=
    Filter.mem_of_superset hnhds Ioo_subset_Icc_self
  rw [derivWithin_of_mem_nhds hnhds_Icc]
  exact Filter.EventuallyEq.deriv_eq ((P.eqOn_extendIcc_branchMap i).eventuallyEq_of_mem hnhds).symm

/-- On `(leftEnd i, rightEnd i)`, `deriv (branchMap i)` agrees with `deriv (extendIcc T)`. -/
theorem deriv_branchMap_eq_deriv_extendIcc (i : ι) {x : ℝ}
    (hx : x ∈ Set.Ioo (P.leftEnd i) (P.rightEnd i)) :
    deriv (P.branchMap i) x = deriv (extendIcc T) x := by
  have hnhds : Set.Ioo (P.leftEnd i) (P.rightEnd i) ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  exact Filter.EventuallyEq.deriv_eq ((P.eqOn_extendIcc_branchMap i).eventuallyEq_of_mem hnhds).symm

/-- On `[leftEnd i, rightEnd i]`, `|derivWithin (branchMap i) [leftEnd i, rightEnd i] x|` is bounded
below by `expConst * expRate > 0`. -/
theorem expConst_mul_expRate_le_abs_derivWithin_branchMap (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc (P.leftEnd i) (P.rightEnd i)) :
    P.expConst * P.expRate ≤
      |derivWithin (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) x| := by
  have hopen : ∀ z ∈ Set.Ioo (P.leftEnd i) (P.rightEnd i),
      P.expConst * P.expRate ≤
        |derivWithin (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) z| := by
    intro z hz
    rw [P.derivWithin_branchMap_eq_deriv_extendIcc i hz]
    have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := P.Ioo_subset_unitInterval i hz
    simpa using P.expConst_mul_pow_le_abs_deriv 1 (fun _ ↦ i) ⟨z, hz01⟩ (fun k ↦ by
      fin_cases k
      simpa using hz)
  have hclos : closure (Set.Ioo (P.leftEnd i) (P.rightEnd i)) =
      Set.Icc (P.leftEnd i) (P.rightEnd i) :=
    closure_Ioo (P.leftEnd_lt_rightEnd i).ne
  have hcont : ContinuousOn
      (fun z ↦ |derivWithin (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) z|)
      (Set.Icc (P.leftEnd i) (P.rightEnd i)) :=
    continuous_abs.comp_continuousOn (P.continuousOn_derivWithin_branchMap i)
  have hx_clos : x ∈ closure (Set.Ioo (P.leftEnd i) (P.rightEnd i)) := hclos.symm ▸ hx
  have : (𝓝[Set.Ioo (P.leftEnd i) (P.rightEnd i)] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hx_clos
  exact ge_of_tendsto ((hcont x hx).mono Ioo_subset_Icc_self)
    (eventually_nhdsWithin_of_forall hopen)

/-- The derivative of `P.branchMap i` within `[leftEnd i, rightEnd i]` never vanishes on
`[leftEnd i, rightEnd i]`. -/
theorem derivWithin_branchMap_ne_zero (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc (P.leftEnd i) (P.rightEnd i)) :
    derivWithin (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) x ≠ 0 := by
  have hpos : 0 < P.expConst * P.expRate := mul_pos P.expConst_pos P.expRate_pos
  have hle := P.expConst_mul_expRate_le_abs_derivWithin_branchMap i hx
  exact abs_pos.mp (hpos.trans_le hle)

/-- On each closed fundamental interval `[leftEnd i, rightEnd i]`, `branchMap i` has constant
derivative sign and is therefore either strictly monotone or strictly antitone. -/
theorem strictMonoOn_or_strictAntiOn_branchMap (i : ι) :
    StrictMonoOn (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) ∨
      StrictAntiOn (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) := by
  set Ii := Set.Icc (P.leftEnd i) (P.rightEnd i)
  set d := derivWithin (P.branchMap i) Ii
  have hconn : IsPreconnected (d '' Ii) :=
    isPreconnected_Icc.image d (P.continuousOn_derivWithin_branchMap i)
  have h0 : (0 : ℝ) ∉ d '' Ii := by
    rintro ⟨x, hx, hdx⟩
    exact P.derivWithin_branchMap_ne_zero i hx hdx
  have hsign : (∀ x ∈ Ii, 0 < d x) ∨ (∀ x ∈ Ii, d x < 0) := by
    by_cases hpos : ∃ x ∈ Ii, 0 < d x
    · left
      rcases hpos with ⟨x₀, hx₀, hdx₀⟩
      intro x hx
      by_contra hle
      push Not at hle
      have hlt : d x < 0 := lt_of_le_of_ne hle (P.derivWithin_branchMap_ne_zero i hx)
      have hmem0 : (0 : ℝ) ∈ Set.Icc (d x) (d x₀) := ⟨hlt.le, hdx₀.le⟩
      exact h0 (hconn.ordConnected.out ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ hmem0)
    · right
      push Not at hpos
      intro x hx
      exact lt_of_le_of_ne (hpos x hx) (P.derivWithin_branchMap_ne_zero i hx)
  have hcont : ContinuousOn (P.branchMap i) Ii := (P.contDiffOn_branchMap i).continuousOn
  have hint : interior Ii = Set.Ioo (P.leftEnd i) (P.rightEnd i) := interior_Icc
  rcases hsign with hpos | hneg
  · left
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx ↦ ?_
    rw [hint] at hx
    have hnhds : Ii ∈ 𝓝 x := Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
    have hdx : deriv (P.branchMap i) x = d x := (derivWithin_of_mem_nhds hnhds).symm
    rw [hdx]
    exact hpos x (Ioo_subset_Icc_self hx)
  · right
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun x hx ↦ ?_
    rw [hint] at hx
    have hnhds : Ii ∈ 𝓝 x := Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
    have hdx : deriv (P.branchMap i) x = d x := (derivWithin_of_mem_nhds hnhds).symm
    rw [hdx]
    exact hneg x (Ioo_subset_Icc_self hx)

/-- Injectivity of `P.branchMap i` on `[leftEnd i, rightEnd i]`. -/
theorem injOn_branchMap (i : ι) :
    Set.InjOn (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) := by
  rcases P.strictMonoOn_or_strictAntiOn_branchMap i with h | h
  · exact h.injOn
  · exact h.injOn

/-- Each `branchMap i` restricts to a bijection from `[leftEnd i, rightEnd i]` onto `[0, 1]`. -/
theorem bijOn_branchMap (i : ι) :
    Set.BijOn (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) (Set.Icc (0 : ℝ) 1) :=
  ⟨mapsTo_iff_image_subset.mpr (P.image_branchMap_Icc i).subset,
    P.injOn_branchMap i, (P.image_branchMap_Icc i).ge⟩

private theorem branchMap_endpoints (i : ι) :
    (P.branchMap i (P.leftEnd i) = 0 ∧ P.branchMap i (P.rightEnd i) = 1) ∨
      (P.branchMap i (P.leftEnd i) = 1 ∧ P.branchMap i (P.rightEnd i) = 0) := by
  have hab : P.leftEnd i ≤ P.rightEnd i := P.leftEnd_le_rightEnd i
  have hcont : ContinuousOn (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) :=
    (P.contDiffOn_branchMap i).continuousOn
  rcases P.strictMonoOn_or_strictAntiOn_branchMap i with hmono | hanti
  · left
    have himg := hcont.image_Icc_of_monotoneOn hab hmono.monotoneOn
    rw [P.image_branchMap_Icc i] at himg
    have h01 : (0 : ℝ) ≤ 1 := zero_le_one
    have hfa_le : P.branchMap i (P.leftEnd i) ≤ P.branchMap i (P.rightEnd i) :=
      hmono.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have h0mem : (0 : ℝ) ∈ Set.Icc (P.branchMap i (P.leftEnd i)) (P.branchMap i (P.rightEnd i)) :=
      himg ▸ left_mem_Icc.mpr h01
    have h1mem : (1 : ℝ) ∈ Set.Icc (P.branchMap i (P.leftEnd i)) (P.branchMap i (P.rightEnd i)) :=
      himg ▸ right_mem_Icc.mpr h01
    have hfa_mem : P.branchMap i (P.leftEnd i) ∈ Set.Icc (0 : ℝ) 1 :=
      himg.symm ▸ left_mem_Icc.mpr hfa_le
    have hfb_mem : P.branchMap i (P.rightEnd i) ∈ Set.Icc (0 : ℝ) 1 :=
      himg.symm ▸ right_mem_Icc.mpr hfa_le
    exact ⟨le_antisymm h0mem.1 hfa_mem.1, le_antisymm hfb_mem.2 h1mem.2⟩
  · right
    have himg := hcont.image_Icc_of_antitoneOn hab hanti.antitoneOn
    rw [P.image_branchMap_Icc i] at himg
    have h01 : (0 : ℝ) ≤ 1 := zero_le_one
    have hfb_le : P.branchMap i (P.rightEnd i) ≤ P.branchMap i (P.leftEnd i) :=
      hanti.antitoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have h0mem : (0 : ℝ) ∈ Set.Icc (P.branchMap i (P.rightEnd i)) (P.branchMap i (P.leftEnd i)) :=
      himg ▸ left_mem_Icc.mpr h01
    have h1mem : (1 : ℝ) ∈ Set.Icc (P.branchMap i (P.rightEnd i)) (P.branchMap i (P.leftEnd i)) :=
      himg ▸ right_mem_Icc.mpr h01
    have hfb_mem : P.branchMap i (P.rightEnd i) ∈ Set.Icc (0 : ℝ) 1 :=
      himg.symm ▸ left_mem_Icc.mpr hfb_le
    have hfa_mem : P.branchMap i (P.leftEnd i) ∈ Set.Icc (0 : ℝ) 1 :=
      himg.symm ▸ right_mem_Icc.mpr hfb_le
    exact ⟨le_antisymm hfa_mem.2 h1mem.2, le_antisymm h0mem.1 hfb_mem.1⟩

/-- Each `branchMap i` maps `(leftEnd i, rightEnd i)` onto `(0, 1)`. -/
theorem image_branchMap_Ioo (i : ι) :
    P.branchMap i '' Set.Ioo (P.leftEnd i) (P.rightEnd i) = Set.Ioo (0 : ℝ) 1 := by
  have hab : P.leftEnd i ≤ P.rightEnd i := P.leftEnd_le_rightEnd i
  have hcont : ContinuousOn (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) :=
    (P.contDiffOn_branchMap i).continuousOn
  rcases P.strictMonoOn_or_strictAntiOn_branchMap i with hmono | hanti
  · rw [hcont.image_Ioo_of_strictMonoOn hab hmono]
    rcases P.branchMap_endpoints i with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · exfalso
      have := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) (P.leftEnd_lt_rightEnd i)
      linarith
  · rw [hcont.image_Ioo_of_strictAntiOn hab hanti]
    rcases P.branchMap_endpoints i with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exfalso
      have := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) (P.leftEnd_lt_rightEnd i)
      linarith
    · rw [hb, ha]

/-- Homeomorphism between `[leftEnd i, rightEnd i]` and `unitInterval` induced by
`P.branchMap i`. -/
@[nolint defsWithUnderscore]
noncomputable def branchHomeomorph (i : ι) :
    Set.Icc (P.leftEnd i) (P.rightEnd i) ≃ₜ unitInterval :=
  let _ : CompactSpace (Set.Icc (P.leftEnd i) (P.rightEnd i)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  Continuous.homeoOfEquivCompactToT2 (f := (P.bijOn_branchMap i).equiv) <| by
    refine Continuous.subtype_mk ?_ _
    exact (P.contDiffOn_branchMap i).continuousOn.comp_continuous continuous_subtype_val
      fun x ↦ x.2

/-- First-level inverse branch `(P.branchMap i)⁻¹ : unitInterval → unitInterval`, mapping `[0, 1]`
onto `[leftEnd i, rightEnd i]`. -/
@[nolint defsWithUnderscore]
noncomputable def invBranch (i : ι) (y : unitInterval) : unitInterval :=
  ⟨((P.branchHomeomorph i).symm y : ℝ),
    P.Icc_subset_unitInterval i ((P.branchHomeomorph i).symm y).2⟩

/-- Every value of `P.invBranch i` lies in `[leftEnd i, rightEnd i]`. -/
theorem invBranch_mem_Icc (i : ι) (y : unitInterval) :
    (P.invBranch i y : ℝ) ∈ Set.Icc (P.leftEnd i) (P.rightEnd i) :=
  ((P.branchHomeomorph i).symm y).2

/-- Continuity of `P.invBranch i : unitInterval → unitInterval`. -/
@[fun_prop]
theorem continuous_invBranch (i : ι) : Continuous (P.invBranch i) :=
  Continuous.subtype_mk (continuous_subtype_val.comp (P.branchHomeomorph i).symm.continuous) _

/-- Right-inverse identity `P.branchMap i (P.invBranch i y) = y`. -/
@[simp, grind =]
theorem branchMap_invBranch (i : ι) (y : unitInterval) :
    P.branchMap i (P.invBranch i y) = y := by
  have h := (P.branchHomeomorph i).apply_symm_apply y
  exact congrArg Subtype.val h

/-- Left-inverse identity `P.invBranch i ⟨P.branchMap i x, ...⟩ = x` on
`[leftEnd i, rightEnd i]`. -/
theorem invBranch_branchMap (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc (P.leftEnd i) (P.rightEnd i)) :
    (P.invBranch i ⟨P.branchMap i x, (P.bijOn_branchMap i).mapsTo hx⟩ : ℝ) = x := by
  have h1 : P.branchMap i (P.invBranch i ⟨P.branchMap i x, (P.bijOn_branchMap i).mapsTo hx⟩) =
      P.branchMap i x := P.branchMap_invBranch i _
  exact P.injOn_branchMap i (P.invBranch_mem_Icc i _) hx h1

/-- Range of `P.invBranch i` in `ℝ` is `[leftEnd i, rightEnd i]`. -/
theorem range_invBranch (i : ι) :
    Set.range (fun y : unitInterval ↦ (P.invBranch i y : ℝ)) =
      Set.Icc (P.leftEnd i) (P.rightEnd i) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact P.invBranch_mem_Icc i y
  · intro hx
    exact ⟨⟨P.branchMap i x, (P.bijOn_branchMap i).mapsTo hx⟩, P.invBranch_branchMap i hx⟩

/-- For `y` in the open unit interval `(0, 1)`, `P.invBranch i y` lies in the open fundamental
interval `(leftEnd i, rightEnd i)`. -/
theorem invBranch_mem_Ioo_of_mem_Ioo (i : ι) {y : unitInterval}
    (hy : (y : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (P.invBranch i y : ℝ) ∈ Set.Ioo (P.leftEnd i) (P.rightEnd i) := by
  have hmem := P.invBranch_mem_Icc i y
  rw [← P.image_branchMap_Ioo i] at hy
  rcases hy with ⟨x, hx, hxy⟩
  have hxeq : (P.invBranch i y : ℝ) = x := by
    apply P.injOn_branchMap i hmem (Ioo_subset_Icc_self hx)
    rw [P.branchMap_invBranch, hxy]
  rwa [hxeq]

/-- On `(0, 1)`, `T (P.invBranch i y) = y`. -/
theorem apply_invBranch_of_mem_Ioo (i : ι) {y : unitInterval}
    (hy : (y : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    T (P.invBranch i y) = y := by
  ext
  rw [P.eqOn_branchMap i (P.invBranch i y) (P.invBranch_mem_Ioo_of_mem_Ioo i hy),
    P.branchMap_invBranch]

/-- Each `P.invBranch i` is strictly monotone or strictly antitone on `unitInterval`. -/
theorem strictMono_or_strictAnti_invBranch (i : ι) :
    StrictMono (P.invBranch i) ∨ StrictAnti (P.invBranch i) := by
  rcases P.strictMonoOn_or_strictAntiOn_branchMap i with hmono | hanti
  · left
    intro y₁ y₂ hy
    by_contra hle
    push Not at hle
    have hle_coe : (P.invBranch i y₂ : ℝ) ≤ (P.invBranch i y₁ : ℝ) := Subtype.coe_le_coe.mpr hle
    have hle' : P.branchMap i (P.invBranch i y₂) ≤ P.branchMap i (P.invBranch i y₁) :=
      hmono.monotoneOn (P.invBranch_mem_Icc i y₂) (P.invBranch_mem_Icc i y₁) hle_coe
    rw [P.branchMap_invBranch, P.branchMap_invBranch] at hle'
    exact not_lt_of_ge hle' (Subtype.coe_lt_coe.mpr hy)
  · right
    intro y₁ y₂ hy
    by_contra hle
    push Not at hle
    have hle_coe : (P.invBranch i y₁ : ℝ) ≤ (P.invBranch i y₂ : ℝ) := Subtype.coe_le_coe.mpr hle
    have hle' : P.branchMap i (P.invBranch i y₂) ≤ P.branchMap i (P.invBranch i y₁) :=
      hanti.antitoneOn (P.invBranch_mem_Icc i y₁) (P.invBranch_mem_Icc i y₂) hle_coe
    rw [P.branchMap_invBranch, P.branchMap_invBranch] at hle'
    exact not_lt_of_ge hle' (Subtype.coe_lt_coe.mpr hy)

/-- Uniform contraction of `P.invBranch i`:
`|invBranch i y - invBranch i y'| ≤ (expConst * expRate)⁻¹ * |y - y'|`. -/
theorem abs_invBranch_sub_le (i : ι) (y y' : unitInterval) :
    |(P.invBranch i y : ℝ) - (P.invBranch i y' : ℝ)| ≤
      (P.expConst * P.expRate)⁻¹ * |(y : ℝ) - (y' : ℝ)| := by
  set x := (P.invBranch i y : ℝ)
  set x' := (P.invBranch i y' : ℝ)
  have hx : x ∈ Set.Icc (P.leftEnd i) (P.rightEnd i) := P.invBranch_mem_Icc i y
  have hx' : x' ∈ Set.Icc (P.leftEnd i) (P.rightEnd i) := P.invBranch_mem_Icc i y'
  have hpos : 0 < P.expConst * P.expRate := mul_pos P.expConst_pos P.expRate_pos
  rcases eq_or_ne x x' with hxx' | hxx'
  · rw [hxx', sub_self, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (abs_nonneg _)
  · wlog hlt : x < x' generalizing y y' x x'
    · have hlt' : x' < x := lt_of_le_of_ne (not_lt.mp hlt) hxx'.symm
      simpa [abs_sub_comm] using this y' y hx' hx hxx'.symm hlt'
    have hsub : Set.Icc x x' ⊆ Set.Icc (P.leftEnd i) (P.rightEnd i) :=
      Icc_subset_Icc hx.1 hx'.2
    have hsub_open : Set.Ioo x x' ⊆ Set.Ioo (P.leftEnd i) (P.rightEnd i) :=
      Ioo_subset_Ioo hx.1 hx'.2
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (P.branchMap i) hlt
      ((P.contDiffOn_branchMap i).continuousOn.mono hsub)
      ((P.differentiableOn_branchMap i).mono (hsub_open.trans Ioo_subset_Icc_self))
    have hc_Ioo : c ∈ Set.Ioo (P.leftEnd i) (P.rightEnd i) := hsub_open hc
    have hnhds : Set.Icc (P.leftEnd i) (P.rightEnd i) ∈ 𝓝 c :=
      Filter.mem_of_superset (Ioo_mem_nhds hc_Ioo.1 hc_Ioo.2) Ioo_subset_Icc_self
    have hc_bound : P.expConst * P.expRate ≤ |deriv (P.branchMap i) c| := by
      rw [← derivWithin_of_mem_nhds hnhds]
      exact P.expConst_mul_expRate_le_abs_derivWithin_branchMap i (Ioo_subset_Icc_self hc_Ioo)
    have hslope : |deriv (P.branchMap i) c| * |x' - x| = |(y' : ℝ) - (y : ℝ)| := by
      rw [hderiv, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hlt.ne')),
        show P.branchMap i x' = (y' : ℝ) from P.branchMap_invBranch i y',
        show P.branchMap i x = (y : ℝ) from P.branchMap_invBranch i y]
    rw [abs_sub_comm x x', le_inv_mul_iff₀ hpos]
    calc
      P.expConst * P.expRate * |x' - x| ≤ |deriv (P.branchMap i) c| * |x' - x| :=
        mul_le_mul_of_nonneg_right hc_bound (abs_nonneg _)
      _ = |(y' : ℝ) - (y : ℝ)| := hslope
      _ = |(y : ℝ) - (y' : ℝ)| := abs_sub_comm _ _

/-! ### Higher-level fundamental intervals, inverse branches, and measurability -/

/-- `n`-th level inverse branch associated to a word `w : Fin n → ι`, defined recursively by
`nthInvBranch 0 _ y = y` and
`nthInvBranch (n + 1) w y = invBranch (w 0) (nthInvBranch n (Fin.tail w) y)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nthInvBranch (P : FundamentalPartition T ι) :
    ∀ (n : ℕ), (Fin n → ι) → unitInterval → unitInterval
  | 0, _, y => y
  | n + 1, w, y => P.invBranch (w 0) (nthInvBranch P n (Fin.tail w) y)

/-- Base case `P.nthInvBranch 0 w y = y`. -/
@[simp, grind =]
theorem nthInvBranch_zero (w : Fin 0 → ι) (y : unitInterval) :
    P.nthInvBranch 0 w y = y :=
  rfl

/-- Step equation for `P.nthInvBranch (n + 1)`. -/
@[simp, grind =]
theorem nthInvBranch_succ (n : ℕ) (w : Fin (n + 1) → ι) (y : unitInterval) :
    P.nthInvBranch (n + 1) w y = P.invBranch (w 0) (P.nthInvBranch n (Fin.tail w) y) :=
  rfl

/-- `n`-th level smooth branch map associated to `w : Fin n → ι`, defined recursively by
`nthBranchMap 0 _ x = x` and
`nthBranchMap (n + 1) w x = nthBranchMap n (Fin.tail w) (branchMap (w 0) x)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nthBranchMap (P : FundamentalPartition T ι) :
    ∀ (n : ℕ), (Fin n → ι) → ℝ → ℝ
  | 0, _, x => x
  | n + 1, w, x => nthBranchMap P n (Fin.tail w) (P.branchMap (w 0) x)

/-- Base case `P.nthBranchMap 0 w x = x`. -/
@[simp, grind =]
theorem nthBranchMap_zero (w : Fin 0 → ι) (x : ℝ) :
    P.nthBranchMap 0 w x = x :=
  rfl

/-- Step equation for `P.nthBranchMap (n + 1)`. -/
@[simp, grind =]
theorem nthBranchMap_succ (n : ℕ) (w : Fin (n + 1) → ι) (x : ℝ) :
    P.nthBranchMap (n + 1) w x = P.nthBranchMap n (Fin.tail w) (P.branchMap (w 0) x) :=
  rfl

/-- Left endpoint of the `n`-th level fundamental interval indexed by `w : Fin n → ι`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nthLeft (n : ℕ) (w : Fin n → ι) : ℝ :=
  min (P.nthInvBranch n w 0 : ℝ) (P.nthInvBranch n w 1 : ℝ)

/-- Right endpoint of the `n`-th level fundamental interval indexed by `w : Fin n → ι`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nthRight (n : ℕ) (w : Fin n → ι) : ℝ :=
  max (P.nthInvBranch n w 0 : ℝ) (P.nthInvBranch n w 1 : ℝ)

/-- Closed `n`-th level fundamental interval `[nthLeft n w, nthRight n w]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nthInterval (n : ℕ) (w : Fin n → ι) : Set ℝ :=
  Set.Icc (P.nthLeft n w) (P.nthRight n w)

/-- Open `n`-th level fundamental interval `(nthLeft n w, nthRight n w)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nthOpenInterval (n : ℕ) (w : Fin n → ι) : Set ℝ :=
  Set.Ioo (P.nthLeft n w) (P.nthRight n w)


/-- Definitional unfolding of `P.nthLeft`. -/
theorem nthLeft_def (n : ℕ) (w : Fin n → ι) :
    P.nthLeft n w = min (P.nthInvBranch n w 0 : ℝ) (P.nthInvBranch n w 1 : ℝ) :=
  rfl

/-- Definitional unfolding of `P.nthRight`. -/
theorem nthRight_def (n : ℕ) (w : Fin n → ι) :
    P.nthRight n w = max (P.nthInvBranch n w 0 : ℝ) (P.nthInvBranch n w 1 : ℝ) :=
  rfl

/-- Definitional unfolding of `P.nthInterval`. -/
theorem nthInterval_def (n : ℕ) (w : Fin n → ι) :
    P.nthInterval n w = Set.Icc (P.nthLeft n w) (P.nthRight n w) :=
  rfl

/-- Definitional unfolding of `P.nthOpenInterval`. -/
theorem nthOpenInterval_def (n : ℕ) (w : Fin n → ι) :
    P.nthOpenInterval n w = Set.Ioo (P.nthLeft n w) (P.nthRight n w) :=
  rfl

/-- At level `0`, `P.nthInterval 0 w = [0, 1]`. -/
@[simp, grind =]
theorem nthInterval_zero (w : Fin 0 → ι) :
    P.nthInterval 0 w = Set.Icc (0 : ℝ) 1 := by
  simp [nthInterval, nthLeft, nthRight]
/-- Continuity of `P.nthInvBranch n w`. -/
@[fun_prop]
theorem continuous_nthInvBranch (n : ℕ) (w : Fin n → ι) : Continuous (P.nthInvBranch n w) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (P.continuous_invBranch (w 0)).comp (ih (Fin.tail w))

/-- Each `P.nthInvBranch n w` is strictly monotone or strictly antitone on `unitInterval`. -/
theorem strictMono_or_strictAnti_nthInvBranch (n : ℕ) (w : Fin n → ι) :
    StrictMono (P.nthInvBranch n w) ∨ StrictAnti (P.nthInvBranch n w) := by
  induction n with
  | zero => exact Or.inl strictMono_id
  | succ n ih =>
    rcases P.strictMono_or_strictAnti_invBranch (w 0) with h0 | h0 <;>
      rcases ih (Fin.tail w) with ht | ht
    · exact Or.inl (h0.comp ht)
    · exact Or.inr (h0.comp_strictAnti ht)
    · exact Or.inr (h0.comp_strictMono ht)
    · exact Or.inl (h0.comp ht)

/-- Injectivity of `P.nthInvBranch n w`. -/
theorem injective_nthInvBranch (n : ℕ) (w : Fin n → ι) :
    Function.Injective (P.nthInvBranch n w) := by
  rcases P.strictMono_or_strictAnti_nthInvBranch n w with h | h
  · exact h.injective
  · exact h.injective

/-- Every `n`-th level fundamental interval has strictly positive length. -/
theorem nthLeft_lt_nthRight (n : ℕ) (w : Fin n → ι) :
    P.nthLeft n w < P.nthRight n w := by
  have h01 : (0 : unitInterval) < (1 : unitInterval) := Subtype.coe_lt_coe.mp zero_lt_one
  rcases P.strictMono_or_strictAnti_nthInvBranch n w with hmono | hanti
  · have hlt : (P.nthInvBranch n w 0 : ℝ) < (P.nthInvBranch n w 1 : ℝ) :=
      Subtype.coe_lt_coe.mpr (hmono h01)
    simp [nthLeft, nthRight, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
  · have hlt : (P.nthInvBranch n w 1 : ℝ) < (P.nthInvBranch n w 0 : ℝ) :=
      Subtype.coe_lt_coe.mpr (hanti h01)
    simp [nthLeft, nthRight, min_eq_right hlt.le, max_eq_left hlt.le, hlt]

/-- Weak inequality `P.nthLeft n w ≤ P.nthRight n w`. -/
theorem nthLeft_le_nthRight (n : ℕ) (w : Fin n → ι) :
    P.nthLeft n w ≤ P.nthRight n w :=
  (P.nthLeft_lt_nthRight n w).le

/-- Nonnegativity of `P.nthLeft n w`. -/
theorem zero_le_nthLeft (n : ℕ) (w : Fin n → ι) : 0 ≤ P.nthLeft n w :=
  le_min (P.nthInvBranch n w 0).2.1 (P.nthInvBranch n w 1).2.1

/-- Upper bound `P.nthRight n w ≤ 1`. -/
theorem nthRight_le_one (n : ℕ) (w : Fin n → ι) : P.nthRight n w ≤ 1 :=
  max_le (P.nthInvBranch n w 0).2.2 (P.nthInvBranch n w 1).2.2

/-- Every closed `n`-th level fundamental interval is contained in `[0, 1]`. -/
theorem nthInterval_subset_unitInterval (n : ℕ) (w : Fin n → ι) :
    P.nthInterval n w ⊆ Set.Icc (0 : ℝ) 1 :=
  Icc_subset_Icc (P.zero_le_nthLeft n w) (P.nthRight_le_one n w)

/-- Every open `n`-th level fundamental interval is contained in `[0, 1]`. -/
theorem nthOpenInterval_subset_unitInterval (n : ℕ) (w : Fin n → ι) :
    P.nthOpenInterval n w ⊆ Set.Icc (0 : ℝ) 1 :=
  Ioo_subset_Icc_self.trans (P.nthInterval_subset_unitInterval n w)

/-- Unique differentiability on every closed `n`-th level fundamental interval. -/
theorem uniqueDiffOn_nthInterval (n : ℕ) (w : Fin n → ι) :
    UniqueDiffOn ℝ (P.nthInterval n w) :=
  uniqueDiffOn_Icc (P.nthLeft_lt_nthRight n w)

/-- At level `1`, `nthLeft 1 w = leftEnd (w 0)` and `nthRight 1 w = rightEnd (w 0)`. -/
theorem nthLeft_one_and_nthRight_one (w : Fin 1 → ι) :
    P.nthLeft 1 w = P.leftEnd (w 0) ∧ P.nthRight 1 w = P.rightEnd (w 0) := by
  have hab : P.leftEnd (w 0) ≤ P.rightEnd (w 0) := P.leftEnd_le_rightEnd (w 0)
  rcases P.branchMap_endpoints (w 0) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h0 : (P.invBranch (w 0) 0 : ℝ) = P.leftEnd (w 0) := by
      have := P.invBranch_branchMap (w 0) (left_mem_Icc.mpr hab)
      simpa [ha] using this
    have h1 : (P.invBranch (w 0) 1 : ℝ) = P.rightEnd (w 0) := by
      have := P.invBranch_branchMap (w 0) (right_mem_Icc.mpr hab)
      simpa [hb] using this
    simp [nthLeft, nthRight, h0, h1, min_eq_left hab, max_eq_right hab]
  · have h1 : (P.invBranch (w 0) 1 : ℝ) = P.leftEnd (w 0) := by
      have := P.invBranch_branchMap (w 0) (left_mem_Icc.mpr hab)
      simpa [ha] using this
    have h0 : (P.invBranch (w 0) 0 : ℝ) = P.rightEnd (w 0) := by
      have := P.invBranch_branchMap (w 0) (right_mem_Icc.mpr hab)
      simpa [hb] using this
    simp [nthLeft, nthRight, h0, h1, min_eq_right hab, max_eq_left hab]

/-- Right-inverse identity `P.nthBranchMap n w (P.nthInvBranch n w y) = y`. -/
@[simp, grind =]
theorem nthBranchMap_nthInvBranch (n : ℕ) (w : Fin n → ι) (y : unitInterval) :
    P.nthBranchMap n w (P.nthInvBranch n w y) = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [P.nthBranchMap_succ, P.nthInvBranch_succ, P.branchMap_invBranch, ih]

/-- Range of `P.nthInvBranch n w` in `ℝ` is `P.nthInterval n w`. -/
theorem range_nthInvBranch (n : ℕ) (w : Fin n → ι) :
    Set.range (fun y : unitInterval ↦ (P.nthInvBranch n w y : ℝ)) = P.nthInterval n w := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have hy0 : (0 : unitInterval) ≤ y := y.2.1
    have hy1 : y ≤ (1 : unitInterval) := y.2.2
    rcases P.strictMono_or_strictAnti_nthInvBranch n w with hmono | hanti
    · have hle : (P.nthInvBranch n w 0 : ℝ) ≤ (P.nthInvBranch n w 1 : ℝ) :=
        Subtype.coe_le_coe.mpr (hmono.monotone (zero_le_one : (0 : unitInterval) ≤ 1))
      refine ⟨?_, ?_⟩
      · rw [nthLeft, min_eq_left hle]
        exact Subtype.coe_le_coe.mpr (hmono.monotone hy0)
      · rw [nthRight, max_eq_right hle]
        exact Subtype.coe_le_coe.mpr (hmono.monotone hy1)
    · have hle : (P.nthInvBranch n w 1 : ℝ) ≤ (P.nthInvBranch n w 0 : ℝ) :=
        Subtype.coe_le_coe.mpr (hanti.antitone (zero_le_one : (0 : unitInterval) ≤ 1))
      refine ⟨?_, ?_⟩
      · rw [nthLeft, min_eq_right hle]
        exact Subtype.coe_le_coe.mpr (hanti.antitone hy1)
      · rw [nthRight, max_eq_left hle]
        exact Subtype.coe_le_coe.mpr (hanti.antitone hy0)
  · intro hx
    let φ : unitInterval → ℝ := fun y ↦ (P.nthInvBranch n w y : ℝ)
    have hφ_cont : Continuous φ := continuous_subtype_val.comp (P.continuous_nthInvBranch n w)
    have hconn : IsPreconnected (Set.range φ) := by
      rw [← image_univ]
      exact isPreconnected_univ.image φ hφ_cont.continuousOn
    have h0 : φ 0 ∈ Set.range φ := ⟨0, rfl⟩
    have h1 : φ 1 ∈ Set.range φ := ⟨1, rfl⟩
    rcases le_total (φ 0) (φ 1) with hle | hle
    · have hx' : x ∈ Set.Icc (φ 0) (φ 1) := by
        simpa [φ, nthInterval, nthLeft, nthRight, min_eq_left hle, max_eq_right hle] using hx
      exact hconn.ordConnected.out h0 h1 hx'
    · have hx' : x ∈ Set.Icc (φ 1) (φ 0) := by
        simpa [φ, nthInterval, nthLeft, nthRight, min_eq_right hle, max_eq_left hle] using hx
      exact hconn.ordConnected.out h1 h0 hx'

/-- Every value of `P.nthInvBranch n w` lies in `P.nthInterval n w`. -/
theorem nthInvBranch_mem_nthInterval (n : ℕ) (w : Fin n → ι) (y : unitInterval) :
    (P.nthInvBranch n w y : ℝ) ∈ P.nthInterval n w := by
  rw [← P.range_nthInvBranch n w]
  exact ⟨y, rfl⟩

/-- Image of the open unit interval `(0, 1)` under `P.nthInvBranch n w` is
`P.nthOpenInterval n w`. -/
theorem image_nthInvBranch_Ioo (n : ℕ) (w : Fin n → ι) :
    (fun y : unitInterval ↦ (P.nthInvBranch n w y : ℝ)) ''
      {y : unitInterval | (y : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = P.nthOpenInterval n w := by
  ext x
  constructor
  · rintro ⟨y, hy : (0 : ℝ) < y ∧ (y : ℝ) < 1, rfl⟩
    have hy0 : (0 : unitInterval) < y := Subtype.coe_lt_coe.mp hy.1
    have hy1 : y < (1 : unitInterval) := Subtype.coe_lt_coe.mp hy.2
    rcases P.strictMono_or_strictAnti_nthInvBranch n w with hmono | hanti
    · have hle : (P.nthInvBranch n w 0 : ℝ) ≤ (P.nthInvBranch n w 1 : ℝ) :=
        Subtype.coe_le_coe.mpr (hmono.monotone (zero_le_one : (0 : unitInterval) ≤ 1))
      refine ⟨?_, ?_⟩
      · rw [nthLeft, min_eq_left hle]
        exact Subtype.coe_lt_coe.mpr (hmono hy0)
      · rw [nthRight, max_eq_right hle]
        exact Subtype.coe_lt_coe.mpr (hmono hy1)
    · have hle : (P.nthInvBranch n w 1 : ℝ) ≤ (P.nthInvBranch n w 0 : ℝ) :=
        Subtype.coe_le_coe.mpr (hanti.antitone (zero_le_one : (0 : unitInterval) ≤ 1))
      refine ⟨?_, ?_⟩
      · rw [nthLeft, min_eq_right hle]
        exact Subtype.coe_lt_coe.mpr (hanti hy1)
      · rw [nthRight, max_eq_left hle]
        exact Subtype.coe_lt_coe.mpr (hanti hy0)
  · intro hx
    have hx_cl : x ∈ P.nthInterval n w := Ioo_subset_Icc_self hx
    rw [← P.range_nthInvBranch n w] at hx_cl
    rcases hx_cl with ⟨y, rfl⟩
    refine ⟨y, ⟨?_, ?_⟩, rfl⟩
    · by_contra hle
      have hy0 : y = 0 := Subtype.ext (le_antisymm (not_lt.mp hle) y.2.1)
      subst hy0
      rcases le_total (P.nthInvBranch n w 0 : ℝ) (P.nthInvBranch n w 1 : ℝ) with h | h
      · have h1 := hx.1
        rw [nthLeft, min_eq_left h] at h1
        exact lt_irrefl _ h1
      · have h2 := hx.2
        rw [nthRight, max_eq_left h] at h2
        exact lt_irrefl _ h2
    · by_contra hge
      have hy1 : y = 1 := Subtype.ext (le_antisymm y.2.2 (not_lt.mp hge))
      subst hy1
      rcases le_total (P.nthInvBranch n w 0 : ℝ) (P.nthInvBranch n w 1 : ℝ) with h | h
      · have h2 := hx.2
        rw [nthRight, max_eq_right h] at h2
        exact lt_irrefl _ h2
      · have h1 := hx.1
        rw [nthLeft, min_eq_right h] at h1
        exact lt_irrefl _ h1

/-- Step inclusion: for `n + 1`, `P.nthInterval (n + 1) w ⊆ [leftEnd (w 0), rightEnd (w 0)]` and
`P.branchMap (w 0)` maps `P.nthInterval (n + 1) w` into `P.nthInterval n (Fin.tail w)`. -/
theorem nthInterval_succ_mapsTo (n : ℕ) (w : Fin (n + 1) → ι) :
    P.nthInterval (n + 1) w ⊆ Set.Icc (P.leftEnd (w 0)) (P.rightEnd (w 0)) ∧
      Set.MapsTo (P.branchMap (w 0)) (P.nthInterval (n + 1) w)
        (P.nthInterval n (Fin.tail w)) := by
  constructor
  · intro x hx
    rw [← P.range_nthInvBranch (n + 1) w] at hx
    rcases hx with ⟨y, rfl⟩
    exact P.invBranch_mem_Icc (w 0) _
  · intro x hx
    rw [← P.range_nthInvBranch (n + 1) w] at hx
    rcases hx with ⟨y, rfl⟩
    simp only [nthInvBranch_succ, P.branchMap_invBranch]
    exact P.nthInvBranch_mem_nthInterval n (Fin.tail w) y

/-- Smoothness (`C²`) of `P.nthBranchMap n w` on `P.nthInterval n w`. -/
theorem contDiffOn_nthBranchMap (n : ℕ) (w : Fin n → ι) :
    ContDiffOn ℝ 2 (P.nthBranchMap n w) (P.nthInterval n w) := by
  induction n with
  | zero => exact contDiffOn_id
  | succ n ih =>
    obtain ⟨hsub, hmaps⟩ := P.nthInterval_succ_mapsTo n w
    exact (ih (Fin.tail w)).comp ((P.contDiffOn_branchMap (w 0)).mono hsub) hmaps

/-- Differentiability of `P.nthBranchMap n w` on `P.nthInterval n w`. -/
theorem differentiableOn_nthBranchMap (n : ℕ) (w : Fin n → ι) :
    DifferentiableOn ℝ (P.nthBranchMap n w) (P.nthInterval n w) :=
  (P.contDiffOn_nthBranchMap n w).differentiableOn two_ne_zero

/-- Continuity of `derivWithin (P.nthBranchMap n w) (P.nthInterval n w)` on `P.nthInterval n w`. -/
theorem continuousOn_derivWithin_nthBranchMap (n : ℕ) (w : Fin n → ι) :
    ContinuousOn (derivWithin (P.nthBranchMap n w) (P.nthInterval n w)) (P.nthInterval n w) :=
  (P.contDiffOn_nthBranchMap n w).continuousOn_derivWithin (P.uniqueDiffOn_nthInterval n w)
    one_le_two

/-- Bijection property of `P.nthBranchMap n w` from `P.nthInterval n w` onto `[0, 1]`. -/
theorem bijOn_nthBranchMap (n : ℕ) (w : Fin n → ι) :
    Set.BijOn (P.nthBranchMap n w) (P.nthInterval n w) (Set.Icc (0 : ℝ) 1) := by
  induction n with
  | zero =>
    have hI : P.nthInterval 0 w = Set.Icc (0 : ℝ) 1 := by
      simp [nthInterval, nthLeft, nthRight]
    rw [hI]
    exact bijOn_id _
  | succ n ih =>
    obtain ⟨hsub, hmaps⟩ := P.nthInterval_succ_mapsTo n w
    refine ⟨?_, ?_, ?_⟩
    · exact (ih (Fin.tail w)).mapsTo.comp hmaps
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : P.branchMap (w 0) x₁ = P.branchMap (w 0) x₂ :=
        (ih (Fin.tail w)).injOn (hmaps hx₁) (hmaps hx₂) heq
      exact P.injOn_branchMap (w 0) (hsub hx₁) (hsub hx₂) h1
    · intro y hy
      exact ⟨(P.nthInvBranch (n + 1) w ⟨y, hy⟩ : ℝ),
        P.nthInvBranch_mem_nthInterval (n + 1) w ⟨y, hy⟩,
        P.nthBranchMap_nthInvBranch (n + 1) w ⟨y, hy⟩⟩

/-- Left-inverse identity `P.nthInvBranch n w ⟨P.nthBranchMap n w x, ...⟩ = x` on
`P.nthInterval n w`. -/
theorem nthInvBranch_nthBranchMap (n : ℕ) (w : Fin n → ι) {x : ℝ}
    (hx : x ∈ P.nthInterval n w) :
    (P.nthInvBranch n w ⟨P.nthBranchMap n w x, (P.bijOn_nthBranchMap n w).mapsTo hx⟩ : ℝ) = x := by
  apply (P.bijOn_nthBranchMap n w).injOn (P.nthInvBranch_mem_nthInterval n w _) hx
  exact P.nthBranchMap_nthInvBranch n w _

/-- Orbit characterization of open `n`-th level fundamental intervals: a point `x ∈ unitInterval`
lies in `P.nthOpenInterval n w` if and only if `T^[k] x ∈ (leftEnd (w k), rightEnd (w k))` for all
`k : Fin n` and `T^[n] x ∈ (0, 1)` (where the final condition is automatic whenever `0 < n`). -/
theorem mem_nthOpenInterval_iff_and (n : ℕ) (w : Fin n → ι) (x : unitInterval) :
    (x : ℝ) ∈ P.nthOpenInterval n w ↔
      (∀ k : Fin n, (T^[k.1] x : ℝ) ∈ Set.Ioo (P.leftEnd (w k)) (P.rightEnd (w k))) ∧
        (T^[n] x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  induction n generalizing x with
  | zero =>
    simp [nthOpenInterval, nthLeft, nthRight]
  | succ n ih =>
    constructor
    · intro hx
      rw [← P.image_nthInvBranch_Ioo (n + 1) w] at hx
      rcases hx with ⟨y, hy : (y : ℝ) ∈ Set.Ioo (0 : ℝ) 1, hxy⟩
      set z := P.nthInvBranch n (Fin.tail w) y
      have hz_Ioo : (z : ℝ) ∈ P.nthOpenInterval n (Fin.tail w) := by
        rw [← P.image_nthInvBranch_Ioo n (Fin.tail w)]
        exact ⟨y, hy, rfl⟩
      have hz_01 : (z : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
        have hl : 0 ≤ P.nthLeft n (Fin.tail w) := P.zero_le_nthLeft n (Fin.tail w)
        have hr : P.nthRight n (Fin.tail w) ≤ 1 := P.nthRight_le_one n (Fin.tail w)
        exact ⟨hl.trans_lt hz_Ioo.1, hz_Ioo.2.trans_le hr⟩
      have hx_eq : x = P.invBranch (w 0) z := Subtype.ext (by simpa [z] using hxy.symm)
      have hx0 : (x : ℝ) ∈ Set.Ioo (P.leftEnd (w 0)) (P.rightEnd (w 0)) := by
        rw [hx_eq]
        exact P.invBranch_mem_Ioo_of_mem_Ioo (w 0) hz_01
      have hTx : T x = z := by
        rw [hx_eq]
        exact P.apply_invBranch_of_mem_Ioo (w 0) hz_01
      obtain ⟨h_orb, h_end⟩ := (ih (Fin.tail w) z).mp hz_Ioo
      refine ⟨?_, ?_⟩
      · intro k
        refine Fin.cases ?_ ?_ k
        · simpa using hx0
        · intro j
          have hj := h_orb j
          simpa [Function.iterate_succ_apply, hTx, Fin.tail] using hj
      · simpa [Function.iterate_succ_apply, hTx] using h_end
    · rintro ⟨h_orb, h_end⟩
      have hx0 : (x : ℝ) ∈ Set.Ioo (P.leftEnd (w 0)) (P.rightEnd (w 0)) := by
        simpa using h_orb 0
      have hTx_coe : (T x : ℝ) = P.branchMap (w 0) x := P.eqOn_branchMap (w 0) x hx0
      have hTx_Ioo : (T x : ℝ) ∈ P.nthOpenInterval n (Fin.tail w) := by
        refine (ih (Fin.tail w) (T x)).mpr ⟨?_, ?_⟩
        · intro j
          have hj := h_orb j.succ
          simpa [Function.iterate_succ_apply, Fin.tail] using hj
        · simpa [Function.iterate_succ_apply] using h_end
      rw [← P.image_nthInvBranch_Ioo n (Fin.tail w)] at hTx_Ioo
      rcases hTx_Ioo with ⟨y, hy, hy_eq⟩
      rw [← P.image_nthInvBranch_Ioo (n + 1) w]
      refine ⟨y, hy, ?_⟩
      simp only [nthInvBranch_succ]
      have hy_sub : P.nthInvBranch n (Fin.tail w) y = T x := Subtype.ext hy_eq
      rw [hy_sub]
      have hx_cl : (x : ℝ) ∈ Set.Icc (P.leftEnd (w 0)) (P.rightEnd (w 0)) :=
        Ioo_subset_Icc_self hx0
      have hsub_eq : T x =
          ⟨P.branchMap (w 0) x, (P.bijOn_branchMap (w 0)).mapsTo hx_cl⟩ :=
        Subtype.ext hTx_coe
      rw [hsub_eq]
      exact P.invBranch_branchMap (w 0) hx_cl

/-- For `0 < n`, `x ∈ P.nthOpenInterval n w` if and only if
`T^[k] x ∈ (leftEnd (w k), rightEnd (w k))` for all `k : Fin n`. -/
theorem mem_nthOpenInterval_iff {n : ℕ} (hn : 0 < n) (w : Fin n → ι) (x : unitInterval) :
    (x : ℝ) ∈ P.nthOpenInterval n w ↔
      ∀ k : Fin n, (T^[k.1] x : ℝ) ∈ Set.Ioo (P.leftEnd (w k)) (P.rightEnd (w k)) := by
  rw [P.mem_nthOpenInterval_iff_and n w x, and_iff_left_iff_imp]
  intro h_orb
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hm := h_orb (Fin.last m)
  have hlast : (T^[m] x : ℝ) ∈ Set.Ioo (P.leftEnd (w (Fin.last m))) (P.rightEnd (w (Fin.last m))) :=
    by simpa using hm
  have hTlast : (T^[m + 1] x : ℝ) = P.branchMap (w (Fin.last m)) (T^[m] x) := by
    rw [Function.iterate_succ_apply']
    exact P.eqOn_branchMap (w (Fin.last m)) (T^[m] x) hlast
  rw [hTlast, ← P.image_branchMap_Ioo (w (Fin.last m))]
  exact ⟨(T^[m] x : ℝ), hlast, rfl⟩

/-- On `P.nthOpenInterval n w`, `(extendIcc T)^[n]` agrees with `P.nthBranchMap n w`. -/
theorem eqOn_iterate_extendIcc_nthBranchMap (n : ℕ) (w : Fin n → ι) :
    Set.EqOn ((extendIcc T)^[n]) (P.nthBranchMap n w) (P.nthOpenInterval n w) := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := P.nthOpenInterval_subset_unitInterval (n + 1) w hx
    obtain ⟨h_orb, h_end⟩ := (P.mem_nthOpenInterval_iff_and (n + 1) w ⟨x, hx01⟩).mp hx
    have hx0 : x ∈ Set.Ioo (P.leftEnd (w 0)) (P.rightEnd (w 0)) := by simpa using h_orb 0
    have hTx : (T ⟨x, hx01⟩ : ℝ) = P.branchMap (w 0) x := P.eqOn_branchMap (w 0) ⟨x, hx01⟩ hx0
    have hTx_open : (T ⟨x, hx01⟩ : ℝ) ∈ P.nthOpenInterval n (Fin.tail w) := by
      refine (P.mem_nthOpenInterval_iff_and n (Fin.tail w) (T ⟨x, hx01⟩)).mpr ⟨?_, ?_⟩
      · intro j
        simpa [Function.iterate_succ_apply, Fin.tail] using h_orb j.succ
      · simpa [Function.iterate_succ_apply] using h_end
    rw [Function.iterate_succ_apply, extendIcc_of_mem T hx01, P.nthBranchMap_succ, ← hTx]
    exact ih (Fin.tail w) hTx_open

/-- For `y ∈ (0, 1)`, `T^[k] (P.nthInvBranch n w y)` visits `(leftEnd (w k), rightEnd (w k))` for
every `k : Fin n`, and `T^[n] (P.nthInvBranch n w y) = y`. -/
theorem iterate_apply_nthInvBranch_of_mem_Ioo (n : ℕ) (w : Fin n → ι) {y : unitInterval}
    (hy : (y : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ k : Fin n,
      (T^[k.1] (P.nthInvBranch n w y) : ℝ) ∈ Set.Ioo (P.leftEnd (w k)) (P.rightEnd (w k))) ∧
      T^[n] (P.nthInvBranch n w y) = y := by
  have hx_open : (P.nthInvBranch n w y : ℝ) ∈ P.nthOpenInterval n w := by
    rw [← P.image_nthInvBranch_Ioo n w]
    exact ⟨y, hy, rfl⟩
  obtain ⟨h_orb, _⟩ := (P.mem_nthOpenInterval_iff_and n w (P.nthInvBranch n w y)).mp hx_open
  refine ⟨h_orb, Subtype.ext ?_⟩
  rw [← iterate_extendIcc_coe, P.eqOn_iterate_extendIcc_nthBranchMap n w hx_open,
    P.nthBranchMap_nthInvBranch]

/-- The open `n`-th level fundamental intervals `P.nthOpenInterval n w` are pairwise disjoint. -/
theorem pairwise_disjoint_nthOpenInterval (n : ℕ) :
    Pairwise fun w₁ w₂ : Fin n → ι ↦
      Disjoint (P.nthOpenInterval n w₁) (P.nthOpenInterval n w₂) := by
  intro w₁ w₂ hw
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := P.nthOpenInterval_subset_unitInterval n w₁ hx₁
  obtain ⟨h₁, _⟩ := (P.mem_nthOpenInterval_iff_and n w₁ ⟨x, hx01⟩).mp hx₁
  obtain ⟨h₂, _⟩ := (P.mem_nthOpenInterval_iff_and n w₂ ⟨x, hx01⟩).mp hx₂
  apply hw
  ext k
  by_contra hwk
  exact Set.disjoint_left.mp (P.pairwise_disjoint_Ioo hwk) (h₁ k) (h₂ k)

/-- Countability of the complement `[0, 1] \ ⋃ w, P.nthOpenInterval n w` when `ι` is countable. -/
theorem countable_sdiff_iUnion_nthOpenInterval [Countable ι] (n : ℕ) :
    (Set.Icc (0 : ℝ) 1 \ ⋃ w : Fin n → ι, P.nthOpenInterval n w).Countable := by
  induction n with
  | zero =>
    have hsub : (Set.Icc (0 : ℝ) 1 \ ⋃ w : Fin 0 → ι, P.nthOpenInterval 0 w) ⊆ {(0 : ℝ), 1} := by
      intro x ⟨hx, hx_not⟩
      have hx_not_Ioo : x ∉ Set.Ioo (0 : ℝ) 1 := by
        intro hx'
        apply hx_not
        refine Set.mem_iUnion.mpr ⟨Fin.elim0, ?_⟩
        simpa [nthOpenInterval, nthLeft, nthRight] using hx'
      rcases eq_or_lt_of_le hx.1 with rfl | h0
      · simp
      · rcases eq_or_lt_of_le hx.2 with rfl | h1
        · simp
        · exact False.elim (hx_not_Ioo ⟨h0, h1⟩)
    exact ((Set.countable_singleton (1 : ℝ)).insert 0).mono hsub
  | succ n ih =>
    set S₀ := Set.Icc (0 : ℝ) 1 \ ⋃ i : ι, Set.Ioo (P.leftEnd i) (P.rightEnd i)
    set Sₙ := Set.Icc (0 : ℝ) 1 \ ⋃ v : Fin n → ι, P.nthOpenInterval n v
    have hsub : (Set.Icc (0 : ℝ) 1 \ ⋃ w : Fin (n + 1) → ι, P.nthOpenInterval (n + 1) w) ⊆
        S₀ ∪ ⋃ i : ι, (fun z : Sₙ ↦ (P.invBranch i ⟨z.1, z.2.1⟩ : ℝ)) '' Set.univ := by
      intro x ⟨hx01, hx_not⟩
      by_cases hx_first : x ∈ ⋃ i : ι, Set.Ioo (P.leftEnd i) (P.rightEnd i)
      · right
        rcases Set.mem_iUnion.mp hx_first with ⟨i, hxi⟩
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        have hTx01 : P.branchMap i x ∈ Set.Icc (0 : ℝ) 1 :=
          (P.bijOn_branchMap i).mapsTo (Ioo_subset_Icc_self hxi)
        have hTx_not : P.branchMap i x ∉ ⋃ v : Fin n → ι, P.nthOpenInterval n v := by
          intro hmem
          rcases Set.mem_iUnion.mp hmem with ⟨v, hv⟩
          apply hx_not
          refine Set.mem_iUnion.mpr ⟨Fin.cons i v, ?_⟩
          have hTx_eq : (T ⟨x, hx01⟩ : ℝ) = P.branchMap i x := P.eqOn_branchMap i ⟨x, hx01⟩ hxi
          obtain ⟨h_orb, h_end⟩ :=
            (P.mem_nthOpenInterval_iff_and n v ⟨P.branchMap i x, hTx01⟩).mp hv
          have hsub_T : T ⟨x, hx01⟩ = ⟨P.branchMap i x, hTx01⟩ := Subtype.ext hTx_eq
          refine (P.mem_nthOpenInterval_iff_and (n + 1) (Fin.cons i v) ⟨x, hx01⟩).mpr ⟨?_, ?_⟩
          · intro k
            refine Fin.cases ?_ ?_ k
            · simpa using hxi
            · intro j
              simpa [Function.iterate_succ_apply, hsub_T] using h_orb j
          · simpa [Function.iterate_succ_apply, hsub_T] using h_end
        have hz : P.branchMap i x ∈ Sₙ := ⟨hTx01, hTx_not⟩
        exact ⟨⟨P.branchMap i x, hz⟩, trivial, P.invBranch_branchMap i (Ioo_subset_Icc_self hxi)⟩
      · left
        exact ⟨hx01, hx_first⟩
    have : Countable Sₙ := ih.to_subtype
    refine (P.countable_sdiff_iUnion.union ?_).mono hsub
    exact Set.countable_iUnion fun i ↦ Set.countable_univ.image _

/-- When `ι` is countable, the lengths of all `n`-th level fundamental intervals sum to `1`. -/
theorem hasSum_nthInterval_length [Countable ι] (n : ℕ) :
    HasSum (fun w : Fin n → ι ↦ P.nthRight n w - P.nthLeft n w) 1 := by
  set U := ⋃ w : Fin n → ι, P.nthOpenInterval n w
  have hU_sub : U ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.iUnion_subset fun w ↦ P.nthOpenInterval_subset_unitInterval n w
  have h_sdiff_null : volume (Set.Icc (0 : ℝ) 1 \ U) = 0 :=
    (P.countable_sdiff_iUnion_nthOpenInterval n).measure_zero volume
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun w ↦ measurableSet_Ioo
  have h_union : U ∪ (Set.Icc (0 : ℝ) 1 \ U) = Set.Icc (0 : ℝ) 1 :=
    Set.union_sdiff_cancel hU_sub
  have hvol_U : volume U = 1 := by
    have h1 : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
    rw [← h_union, measure_union disjoint_sdiff_right (measurableSet_Icc.diff hU_meas),
      h_sdiff_null, add_zero] at h1
    exact h1
  have htsum : (∑' w : Fin n → ι, volume (P.nthOpenInterval n w)) = 1 := by
    rw [← measure_iUnion (P.pairwise_disjoint_nthOpenInterval n) (fun _ ↦ measurableSet_Ioo),
      hvol_U]
  let f : (Fin n → ι) → ℝ≥0 := fun w ↦ ⟨P.nthRight n w - P.nthLeft n w,
    sub_nonneg.mpr (P.nthLeft_le_nthRight n w)⟩
  have hvol_eq : ∀ w : Fin n → ι, volume (P.nthOpenInterval n w) = (f w : ℝ≥0∞) := by
    intro w
    rw [nthOpenInterval, Real.volume_Ioo]
    exact ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (P.nthLeft_le_nthRight n w))
  simp_rw [hvol_eq] at htsum
  have hsum_enn : HasSum (fun w ↦ (f w : ℝ≥0∞)) ((1 : ℝ≥0) : ℝ≥0∞) := by
    have hs : HasSum (fun w ↦ (f w : ℝ≥0∞)) (∑' w, (f w : ℝ≥0∞)) := CompleteLattice.summable.hasSum
    rwa [htsum] at hs
  have hsum_nn : HasSum f 1 := ENNReal.hasSum_coe.mp hsum_enn
  exact NNReal.hasSum_coe.mpr hsum_nn

/-- Summability of the lengths of `n`-th level fundamental intervals. -/
theorem summable_nthInterval_length [Countable ι] (n : ℕ) :
    Summable (fun w : Fin n → ι ↦ P.nthRight n w - P.nthLeft n w) :=
  (P.hasSum_nthInterval_length n).summable

/-- Total sum of the lengths of `n`-th level fundamental intervals equals `1`. -/
theorem tsum_nthInterval_length [Countable ι] (n : ℕ) :
    (∑' w : Fin n → ι, (P.nthRight n w - P.nthLeft n w)) = 1 :=
  (P.hasSum_nthInterval_length n).tsum_eq

/-- Measurability of `T : unitInterval → unitInterval` whenever `T` admits a countable fundamental
partition. -/
theorem measurable [Countable ι] (P : FundamentalPartition T ι) : Measurable T := by
  intro s hs
  let O : ι → Set unitInterval :=
    fun i ↦ (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Ioo (P.leftEnd i) (P.rightEnd i)
  let U : Set unitInterval := ⋃ i : ι, O i
  have hO_meas : ∀ i, MeasurableSet (O i) :=
    fun i ↦ measurableSet_Ioo.preimage measurable_subtype_coe
  have hUc_count : Uᶜ.Countable := by
    have h_img : (Subtype.val : unitInterval → ℝ) '' Uᶜ ⊆
        Set.Icc (0 : ℝ) 1 \ ⋃ i : ι, Set.Ioo (P.leftEnd i) (P.rightEnd i) := by
      rintro x ⟨y, hy, rfl⟩
      exact ⟨y.2, fun hmem ↦ hy (by
        rcases Set.mem_iUnion.mp hmem with ⟨i, hyi⟩
        exact Set.mem_iUnion.mpr ⟨i, hyi⟩)⟩
    have h_img_cnt : ((Subtype.val : unitInterval → ℝ) '' Uᶜ).Countable :=
      P.countable_sdiff_iUnion.mono h_img
    have : Countable ((Subtype.val : unitInterval → ℝ) '' Uᶜ) := h_img_cnt.to_subtype
    have : Countable ↥Uᶜ :=
      Function.Injective.countable (f := fun z : ↥Uᶜ ↦
        (⟨(z.1 : ℝ), ⟨z.1, z.2, rfl⟩⟩ : (Subtype.val : unitInterval → ℝ) '' Uᶜ))
        fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    exact Set.to_countable Uᶜ
  have h_decomp : T ⁻¹' s = (⋃ i : ι, O i ∩ T ⁻¹' s) ∪ (Uᶜ ∩ T ⁻¹' s) := by
    ext x
    constructor
    · intro hxs
      by_cases hx : x ∈ U
      · rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
        exact Or.inl (Set.mem_iUnion.mpr ⟨i, hxi, hxs⟩)
      · exact Or.inr ⟨hx, hxs⟩
    · rintro (h | ⟨_, hxs⟩)
      · rcases Set.mem_iUnion.mp h with ⟨_, _, hxs⟩
        exact hxs
      · exact hxs
  rw [h_decomp]
  refine MeasurableSet.union (MeasurableSet.iUnion fun i ↦ ?_) ?_
  · let rT : O i → unitInterval := fun x ↦
      ⟨P.branchMap i (x.1 : ℝ), (P.bijOn_branchMap i).mapsTo (Ioo_subset_Icc_self x.2)⟩
    have hrT_eq : ∀ x : O i, rT x = T x.1 := fun x ↦
      Subtype.ext (P.eqOn_branchMap i x.1 x.2).symm
    have hrT_cont : Continuous rT :=
      Continuous.subtype_mk
        ((P.contDiffOn_branchMap i).continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun x ↦ Ioo_subset_Icc_self x.2) _
    have hrT_meas : MeasurableSet (rT ⁻¹' s) := hs.preimage hrT_cont.measurable
    have h_img_eq : (Subtype.val : O i → unitInterval) '' (rT ⁻¹' s) = O i ∩ T ⁻¹' s := by
      ext x
      simp [hrT_eq, and_comm]
    rw [← h_img_eq]
    exact (MeasurableEmbedding.subtype_coe (hO_meas i)).measurableSet_image' hrT_meas
  · exact (hUc_count.mono inter_subset_left).measurableSet


end FundamentalPartition

/-- Every complete expanding interval map is Borel measurable on `unitInterval`. -/
theorem IsCEIM.measurable {T : unitInterval → unitInterval} (hT : IsCEIM T) : Measurable T := by
  rcases hT with ⟨ι, _, _, ⟨P⟩⟩
  exact P.measurable

end Papers.arxiv_2610_36292
