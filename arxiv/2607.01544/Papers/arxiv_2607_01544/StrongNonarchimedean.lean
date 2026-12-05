module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Seewoo Lee, Ken Ono, "Formalized
   $q$-series: The Rogers-Ramanujan Identities and Beyond", arXiv:2607.01544,
   https://arxiv.org/abs/2607.01544. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Instances.Int
public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.RingTheory.Huber.Bounded

import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology
import TauCeti.Topology.Algebra.Nonarchimedean.Pi

/-!
# Strongly Non-Archimedean Rings and Power Series Evaluation

This module formalizes the topological-algebraic foundation of Sections 3.1, 3.3, and 3.7 of
Kenny Lau, Seewoo Lee, and Ken Ono, *Formalized $q$-series: The Rogers--Ramanujan Identities and
Beyond* (`arXiv:2607.01544`).

## Main declarations

- `Papers.arxiv_2607_01544.hasProd_unconditional_iff`,
  `Papers.arxiv_2607_01544.hasProd_conditional_nat_iff`: characterizations of unconditional and
  natural-indexed conditional infinite products via summation filters.
- `Papers.arxiv_2607_01544.summable_iff_tendsto_cofinite_zero`,
  `Papers.arxiv_2607_01544.summable_iff_tendsto_atTop_zero`,
  `Papers.arxiv_2607_01544.tendsto_mul_cofinite_zero`,
  `Papers.arxiv_2607_01544.summable_mul_prod_of_summable`,
  `Papers.arxiv_2607_01544.isTopologicallyNilpotent_pow`,
  `Papers.arxiv_2607_01544.isTopologicallyNilpotent_mul_of_commute`,
  `Papers.arxiv_2607_01544.summable_pow_of_isTopologicallyNilpotent`,
  `Papers.arxiv_2607_01544.isUnit_one_sub_of_isTopologicallyNilpotent`,
  `Papers.arxiv_2607_01544.ringInverse_one_sub_eq_tsum_pow`,
  `Papers.arxiv_2607_01544.ringInverse_one_sub_sub_one_mem_of_mem_open_subrng`,
  `Papers.arxiv_2607_01544.tendsto_ringInverse_one_sub_sub_one_zero`:
  complete non-archimedean summability and geometric series inversion toolkit.
- `Papers.arxiv_2607_01544.StrongNonarchimedeanRing`,
  `Papers.arxiv_2607_01544.exists_openAddSubgroup_mul_subset`,
  `Papers.arxiv_2607_01544.strongNonarchimedeanRing_iff_exists_open_subrng`:
  strongly non-archimedean topological rings and their open-subrng basis characterization.
- `Papers.arxiv_2607_01544.instStrongNonarchimedeanRingOfUltrametric`,
  `Papers.arxiv_2607_01544.strongNonarchimedeanRing_padic`,
  `Papers.arxiv_2607_01544.strongNonarchimedeanRing_of_valued`,
  `Papers.arxiv_2607_01544.instStrongNonarchimedeanRingLaurentSeries`,
  `Papers.arxiv_2607_01544.strongNonarchimedeanRing_of_openSubring_linearTopology`,
  `Papers.arxiv_2607_01544.instStrongNonarchimedeanRingOfIsLinearTopology`,
  `Papers.arxiv_2607_01544.instStrongNonarchimedeanRingOfIsHuberRing`,
  `Papers.arxiv_2607_01544.instStrongNonarchimedeanRingPi`,
  `Papers.arxiv_2607_01544.instStrongNonarchimedeanRingPowerSeries`:
  examples of strongly non-archimedean rings.
- `Papers.arxiv_2607_01544.tendsto_finsetProd_cofinite_zero`,
  `Papers.arxiv_2607_01544.prod_tendsto_zero`,
  `Papers.arxiv_2607_01544.tendsto_pow_mul_pow_choose_two_zero`,
  `Papers.arxiv_2607_01544.multipliable_one_add_of_tendsto_zero`,
  `Papers.arxiv_2607_01544.multipliable_one_sub_of_tendsto_zero`:
  convergence of products in strongly non-archimedean rings.
- `Papers.arxiv_2607_01544.isBounded_iff_mul_right`,
  `Papers.arxiv_2607_01544.isBounded_range_intCast`,
  `Papers.arxiv_2607_01544.IsJointlyTopologicallyNilpotent`,
  `Papers.arxiv_2607_01544.isJointlyTopologicallyNilpotent_iff_forall`,
  `Papers.arxiv_2607_01544.mvPowerSeriesEvalHom`,
  `Papers.arxiv_2607_01544.continuous_mvPowerSeriesEvalHom`,
  `Papers.arxiv_2607_01544.powerSeriesEvalHom`,
  `Papers.arxiv_2607_01544.continuous_powerSeriesEvalHom`,
  `Papers.arxiv_2607_01544.powerSeriesEvalInt`,
  `Papers.arxiv_2607_01544.continuous_powerSeriesEvalInt`:
  boundedness and continuous evaluation homomorphisms for formal power series.

## Source correspondence

All references are to `main.tex` (`arXiv:2607.01544`):

- Section 3.1 (lines 595–625), Theorem on unconditional and conditional summation filters:
  `hasProd_unconditional_iff`, `hasProd_conditional_nat_iff`.
- Section 3.3 (lines 494–510, 703–768):
  - Definition of strongly non-archimedean ring (lines 497–501, 710–712):
    `StrongNonarchimedeanRing`, `exists_openAddSubgroup_mul_subset`,
    `strongNonarchimedeanRing_iff_exists_open_subrng`.
  - Examples (lines 715–742):
    `instStrongNonarchimedeanRingOfUltrametric`, `strongNonarchimedeanRing_padic`,
    `strongNonarchimedeanRing_of_valued`, `instStrongNonarchimedeanRingLaurentSeries`,
    `strongNonarchimedeanRing_of_openSubring_linearTopology`,
    `instStrongNonarchimedeanRingOfIsLinearTopology`,
    `instStrongNonarchimedeanRingOfIsHuberRing`, `instStrongNonarchimedeanRingPi`,
    `instStrongNonarchimedeanRingPowerSeries`.
  - Complete non-archimedean summability & geometric series toolkit (lines 744, 1008–1065):
    `summable_iff_tendsto_cofinite_zero`, `summable_iff_tendsto_atTop_zero`,
    `tendsto_mul_cofinite_zero`, `summable_mul_prod_of_summable`,
    `isTopologicallyNilpotent_pow`, `isTopologicallyNilpotent_mul_of_commute`,
    `summable_pow_of_isTopologicallyNilpotent`, `isUnit_one_sub_of_isTopologicallyNilpotent`,
    `ringInverse_one_sub_eq_tsum_pow`, `ringInverse_one_sub_sub_one_eq_tsum`,
    `ringInverse_one_sub_sub_one_mem_of_mem_open_subrng`,
    `tendsto_ringInverse_one_sub_sub_one_zero`.
  - Theorem `\label{thm:strong-prop}` (lines 746–768):
    `tendsto_finsetProd_cofinite_zero`, `prod_tendsto_zero`,
    `tendsto_pow_mul_pow_choose_two_zero`, `multipliable_one_add_of_tendsto_zero`,
    `multipliable_one_sub_of_tendsto_zero`.
- Section 3.7 (lines 1481–1514):
  - Boundedness definition (lines 1488–1498): `isBounded_iff_mul_right`,
    `isBounded_range_intCast`.
  - Joint topological nilpotence (lines 1503–1508): `IsJointlyTopologicallyNilpotent`,
    `isJointlyTopologicallyNilpotent_iff_forall`.
  - Theorem `\label{thm:power-series-eval}` (lines 1501–1514):
    `mvPowerSeriesEvalHom`, `mvPowerSeriesEvalHom_apply`, `mvPowerSeriesEvalHom_C`,
    `mvPowerSeriesEvalHom_X`, `continuous_mvPowerSeriesEvalHom`, `powerSeriesEvalHom`,
    `powerSeriesEvalHom_apply`, `powerSeriesEvalHom_C`, `powerSeriesEvalHom_X`,
    `continuous_powerSeriesEvalHom`, `powerSeriesEvalInt`, `powerSeriesEvalInt_apply`,
    `powerSeriesEvalInt_C`, `powerSeriesEvalInt_X`, `continuous_powerSeriesEvalInt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2607_01544

/-! ### Part A: Summation Filters & Controlled Limits (§3.1) -/

section SummationFilters

/-- Characterization of unconditional infinite products: `y` is the unconditional product of
`f : α → β` if and only if for every neighborhood `U` of `y`, there exists a finite set `S`
such that all finite supersets `T ⊇ S` have product in `U`. -/
theorem hasProd_unconditional_iff {α β : Type*} [CommMonoid β] [TopologicalSpace β]
    {f : α → β} {y : β} :
    HasProd f y (SummationFilter.unconditional α) ↔
      ∀ U ∈ 𝓝 y, ∃ S : Finset α, ∀ T : Finset α, S ⊆ T → (∏ x ∈ T, f x) ∈ U := by
  simp only [HasProd, SummationFilter.unconditional_filter, Filter.tendsto_atTop']

/-- Characterization of conditional infinite products over `ℕ`: `y` is the conditional product
of `f : ℕ → β` if and only if the partial products `∏ i ∈ Finset.range n, f i` converge to `y`
as `n → ∞`. -/
theorem hasProd_conditional_nat_iff {β : Type*} [CommMonoid β] [TopologicalSpace β]
    {f : ℕ → β} {y : β} :
    HasProd f y (SummationFilter.conditional ℕ) ↔
      Filter.Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range n, f i) Filter.atTop (𝓝 y) := by
  simp only [HasProd, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff,
    Function.comp_def]

end SummationFilters

/-! ### Part B: Complete Non-Archimedean Summability & Geometric Series Toolkit -/

section NonarchimedeanSummability

/-- In a complete non-archimedean additive group, a family `f : ι → G` is unconditionally
summable if and only if `f` tends to `0` along the cofinite filter. -/
theorem summable_iff_tendsto_cofinite_zero {ι G : Type*} [AddCommGroup G] [UniformSpace G]
    [IsUniformAddGroup G] [NonarchimedeanAddGroup G] [CompleteSpace G] {f : ι → G} :
    Summable f ↔ Filter.Tendsto f Filter.cofinite (𝓝 0) :=
  NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero f

/-- In a complete non-archimedean additive group, a sequence `f : ℕ → G` is unconditionally
summable if and only if `f n → 0` as `n → ∞`. -/
theorem summable_iff_tendsto_atTop_zero {G : Type*} [AddCommGroup G] [UniformSpace G]
    [IsUniformAddGroup G] [NonarchimedeanAddGroup G] [CompleteSpace G] {f : ℕ → G} :
    Summable f ↔ Filter.Tendsto f Filter.atTop (𝓝 0) :=
  Nat.cofinite_eq_atTop ▸ NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero f

/-- In any topological ring, if `f : α → R` and `g : β → R` both tend to `0` along the cofinite
filter, then their exterior product `(a, b) ↦ f a * g b` tends to `0` along the cofinite filter
on `α × β`. -/
theorem tendsto_mul_cofinite_zero {α β R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] {f : α → R} {g : β → R}
    (hf : Filter.Tendsto f Filter.cofinite (𝓝 0))
    (hg : Filter.Tendsto g Filter.cofinite (𝓝 0)) :
    Filter.Tendsto (fun p : α × β ↦ f p.1 * g p.2) Filter.cofinite (𝓝 0) :=
  tendsto_mul_cofinite_nhds_zero hf hg

/-- In a non-archimedean uniform ring, the exterior product of two summable families is
summable. -/
theorem summable_mul_prod_of_summable {α β R : Type*} [Ring R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] {f : α → R} {g : β → R}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) :=
  hf.mul_of_nonarchimedean hg

/-- A positive power of a topologically nilpotent element is topologically nilpotent. -/
theorem isTopologicallyNilpotent_pow {R : Type*} [MonoidWithZero R] [TopologicalSpace R]
    {x : R} (hx : IsTopologicallyNilpotent x) {k : ℕ} (hk : k ≠ 0) :
    IsTopologicallyNilpotent (x ^ k) :=
  hx.pow hk

/-- The product of two commuting topologically nilpotent elements in a topological monoid with
zero with continuous multiplication is topologically nilpotent. -/
theorem isTopologicallyNilpotent_mul_of_commute {R : Type*} [MonoidWithZero R]
    [TopologicalSpace R] [ContinuousMul R] {x y : R}
    (hx : IsTopologicallyNilpotent x) (hy : IsTopologicallyNilpotent y) (hxy : Commute x y) :
    IsTopologicallyNilpotent (x * y) := by
  have h : Filter.Tendsto (fun n : ℕ ↦ x ^ n * y ^ n) Filter.atTop (𝓝 (0 * 0)) := hx.mul hy
  simpa only [IsTopologicallyNilpotent, hxy.mul_pow, mul_zero] using h

/-- In a complete non-archimedean ring, the geometric series `∑' n, x ^ n` of a topologically
nilpotent element is unconditionally summable. -/
theorem summable_pow_of_isTopologicallyNilpotent {R : Type*} [Ring R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] {x : R}
    (hx : IsTopologicallyNilpotent x) : Summable (fun n : ℕ ↦ x ^ n) :=
  hx.summable_pow

/-- In a complete Hausdorff non-archimedean ring, `1 - x` is a unit whenever `x` is
topologically nilpotent. -/
theorem isUnit_one_sub_of_isTopologicallyNilpotent {R : Type*} [Ring R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T2Space R] {x : R}
    (hx : IsTopologicallyNilpotent x) : IsUnit (1 - x) :=
  hx.isUnit_one_sub

/-- In a complete Hausdorff non-archimedean ring, the inverse of `1 - x` for a topologically
nilpotent element `x` equals the geometric series `∑' n : ℕ, x ^ n`. -/
theorem ringInverse_one_sub_eq_tsum_pow {R : Type*} [Ring R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T2Space R] {x : R}
    (hx : IsTopologicallyNilpotent x) :
    Ring.inverse (1 - x) = ∑' n : ℕ, x ^ n := by
  let u : Rˣ :=
    ⟨1 - x, ∑' n : ℕ, x ^ n,
      hx.summable_pow.one_sub_mul_tsum_pow, hx.summable_pow.tsum_pow_mul_one_sub⟩
  exact Ring.inverse_unit u

/-- In a complete Hausdorff non-archimedean ring, `Ring.inverse (1 - x) - 1 = ∑' n, x ^ (n + 1)`
whenever `x` is topologically nilpotent. -/
theorem ringInverse_one_sub_sub_one_eq_tsum {R : Type*} [Ring R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T2Space R] {x : R}
    (hx : IsTopologicallyNilpotent x) :
    Ring.inverse (1 - x) - 1 = ∑' n : ℕ, x ^ (n + 1) := by
  rw [ringInverse_one_sub_eq_tsum_pow hx, hx.summable_pow.tsum_eq_zero_add, pow_zero,
    add_sub_cancel_left]

/-- If `W` is an open subrng of a complete Hausdorff non-archimedean ring and `x ∈ W` is
topologically nilpotent, then `Ring.inverse (1 - x) - 1 ∈ W`. -/
theorem ringInverse_one_sub_sub_one_mem_of_mem_open_subrng {R : Type*} [Ring R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T2Space R]
    (W : OpenAddSubgroup R) (hWmul : (W : Set R) * (W : Set R) ⊆ W) {x : R}
    (hxW : x ∈ W) (hx : IsTopologicallyNilpotent x) :
    Ring.inverse (1 - x) - 1 ∈ W := by
  rw [ringInverse_one_sub_sub_one_eq_tsum hx]
  have hpow : ∀ n : ℕ, x ^ (n + 1) ∈ W := by
    intro n
    induction n with
    | zero => simpa using hxW
    | succ n ih =>
      rw [pow_succ]
      exact hWmul (Set.mul_mem_mul ih hxW)
  have hsum : Summable (fun n : ℕ ↦ x ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hx.summable_pow
  exact W.isClosed.mem_of_tendsto hsum.hasSum <|
    Filter.Eventually.of_forall fun s ↦ W.toAddSubgroup.sum_mem fun n _ ↦ hpow n

end NonarchimedeanSummability

/-! ### Part C: Strongly Non-Archimedean Rings (§3.3) -/

section StrongNonarchimedeanDef

/-- A topological ring is **strongly non-archimedean** if it is non-archimedean and every
neighborhood of `0` contains a multiplicatively closed open neighborhood of `0` (equivalently,
an open subrng). -/
class StrongNonarchimedeanRing (R : Type*) [Ring R] [TopologicalSpace R] : Prop
    extends NonarchimedeanRing R where
  /-- Every neighborhood of `0` contains an open neighborhood `V` of `0` with `V * V ⊆ V`. -/
  exists_mul_subset_self (U : Set R) (hU : U ∈ 𝓝 (0 : R)) :
    ∃ V : Set R, (0 : R) ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ V * V ⊆ V

/-- In a strongly non-archimedean ring, every neighborhood of `0` contains an open additive
subgroup closed under multiplication (an open subrng). -/
theorem exists_openAddSubgroup_mul_subset {R : Type*} [Ring R] [TopologicalSpace R]
    [StrongNonarchimedeanRing R] (U : Set R) (hU : U ∈ 𝓝 (0 : R)) :
    ∃ V : OpenAddSubgroup R, (V : Set R) ⊆ U ∧ (V : Set R) * (V : Set R) ⊆ V := by
  obtain ⟨W, hWU⟩ := NonarchimedeanRing.is_nonarchimedean U hU
  obtain ⟨V₀, h0, hV₀open, hV₀W, hV₀mul⟩ :=
    StrongNonarchimedeanRing.exists_mul_subset_self (W : Set R) (W.isOpen.mem_nhds W.zero_mem)
  let A : AddSubgroup R := AddSubgroup.closure V₀
  have hAopen : IsOpen (A : Set R) :=
    AddSubgroup.isOpen_of_mem_nhds A <|
      Filter.mem_of_superset (hV₀open.mem_nhds h0) AddSubgroup.subset_closure
  have hAW : (A : Set R) ⊆ (W : Set R) := (AddSubgroup.closure_le (K := W.toAddSubgroup)).mpr hV₀W
  have hmul_left : ∀ x ∈ V₀, ∀ y ∈ A, x * y ∈ A := by
    intro x hx y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact AddSubgroup.subset_closure (hV₀mul (Set.mul_mem_mul hx hy))
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact A.add_mem ih₁ ih₂
    | neg y _ ih => rw [mul_neg]; exact A.neg_mem ih
  have hAmul : (A : Set R) * (A : Set R) ⊆ (A : Set R) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact hmul_left x hx y hy
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact A.add_mem ih₁ ih₂
    | neg x _ ih => rw [neg_mul]; exact A.neg_mem ih
  exact ⟨⟨A, hAopen⟩, hAW.trans hWU, hAmul⟩

/-- A topological ring is strongly non-archimedean if and only if it is non-archimedean and
the open subrngs form a neighborhood basis of `0`. -/
theorem strongNonarchimedeanRing_iff_exists_open_subrng {R : Type*} [Ring R]
    [TopologicalSpace R] :
    StrongNonarchimedeanRing R ↔
      NonarchimedeanRing R ∧
        ∀ U ∈ 𝓝 (0 : R),
          ∃ V : OpenAddSubgroup R, (V : Set R) ⊆ U ∧ (V : Set R) * (V : Set R) ⊆ V := by
  constructor
  · intro h
    exact ⟨h.toNonarchimedeanRing, fun U hU ↦ exists_openAddSubgroup_mul_subset U hU⟩
  · rintro ⟨hNA, h⟩
    refine { toNonarchimedeanRing := hNA, exists_mul_subset_self := fun U hU ↦ ?_ }
    obtain ⟨V, hVU, hVmul⟩ := h U hU
    exact ⟨V, V.zero_mem, V.isOpen, hVU, hVmul⟩

/-- In a complete Hausdorff strongly non-archimedean ring, if a family `a` tends to `0` along a
filter `l` and is eventually topologically nilpotent, then `Ring.inverse (1 - a i) - 1 → 0`
along `l`. -/
theorem tendsto_ringInverse_one_sub_sub_one_zero {ι R : Type*} [Ring R] [UniformSpace R]
    [IsUniformAddGroup R] [StrongNonarchimedeanRing R] [CompleteSpace R] [T2Space R]
    {l : Filter ι} {a : ι → R} (ha : Filter.Tendsto a l (𝓝 0))
    (hnil : ∀ᶠ i in l, IsTopologicallyNilpotent (a i)) :
    Filter.Tendsto (fun i ↦ Ring.inverse (1 - a i) - 1) l (𝓝 0) := by
  rw [Filter.tendsto_def]
  intro U hU
  obtain ⟨W, hWU, hWmul⟩ := exists_openAddSubgroup_mul_subset U hU
  have haW : ∀ᶠ i in l, a i ∈ W := ha (W.isOpen.mem_nhds W.zero_mem)
  filter_upwards [haW, hnil] with i hiW hinil
  exact hWU (ringInverse_one_sub_sub_one_mem_of_mem_open_subrng W hWmul hiW hinil)

end StrongNonarchimedeanDef

section StrongNonarchimedeanExamples

/-- Every ultrametric seminormed ring (in particular, every ultrametric normed ring or field,
such as `ℚ_[p]`) is strongly non-archimedean. -/
instance instStrongNonarchimedeanRingOfUltrametric {R : Type*} [SeminormedRing R]
    [IsUltrametricDist R] : StrongNonarchimedeanRing R where
  is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean
  exists_mul_subset_self U hU := by
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨Metric.ball (0 : R) (min ε 1), Metric.mem_ball_self (lt_min hε zero_lt_one),
      Metric.isOpen_ball, (Metric.ball_subset_ball (min_le_left ε 1)).trans hεU, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rw [mem_ball_zero_iff] at hx hy ⊢
    have hy1 : ‖y‖ ≤ 1 := hy.le.trans (min_le_right ε 1)
    exact (norm_mul_le x y).trans_lt ((mul_le_of_le_one_right (norm_nonneg x) hy1).trans_lt hx)

/-- The field `ℚ_[p]` of `p`-adic numbers is a strongly non-archimedean ring. -/
theorem strongNonarchimedeanRing_padic (p : ℕ) [Fact p.Prime] :
    StrongNonarchimedeanRing ℚ_[p] :=
  inferInstance

/-- Every valued ring (`Valued R Γ₀`) is strongly non-archimedean: open valuation balls of
radius at most `1` form a neighborhood basis of `0` consisting of open subrngs. -/
theorem strongNonarchimedeanRing_of_valued {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued R Γ₀] :
    StrongNonarchimedeanRing R where
  is_nonarchimedean U hU := by
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
    exact ⟨⟨Valuation.ltAddSubgroup hv.v.restrict γ, Valued.isOpen_ball R γ.1⟩, hγ⟩
  exists_mul_subset_self U hU := by
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
    let γ' : hv.v.ValueGroup₀ˣ := min γ 1
    refine ⟨{x : R | hv.v.restrict x < γ'.1}, ?_, Valued.isOpen_ball R γ'.1, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, map_zero]
      exact Units.zero_lt γ'
    · intro x hx
      exact hγ (lt_of_lt_of_le hx (Units.val_le_val.mpr (min_le_left γ 1)))
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢
      have hy1 : hv.v.restrict y ≤ 1 := hy.le.trans (Units.val_le_val.mpr (min_le_right γ 1))
      exact (mul_le_of_le_one_right' hy1).trans_lt hx

/-- Formal Laurent series `LaurentSeries K` over a field `K`, equipped with the `X`-adic
valuation topology, form a strongly non-archimedean ring. -/
instance instStrongNonarchimedeanRingLaurentSeries (K : Type*) [Field K] :
    StrongNonarchimedeanRing (LaurentSeries K) :=
  strongNonarchimedeanRing_of_valued

/-- If a topological ring `R` contains an open subring `R₀` whose subspace topology is
`R₀`-linear (so open ideals of `R₀` pushed forward to `R` form a neighborhood basis of `0`),
then `R` is strongly non-archimedean. -/
theorem strongNonarchimedeanRing_of_openSubring_linearTopology {R : Type*} [Ring R]
    [TopologicalSpace R] [IsTopologicalRing R] (R₀ : Subring R) (hR₀ : IsOpen (R₀ : Set R))
    [IsLinearTopology R₀ R₀] : StrongNonarchimedeanRing R := by
  have hsub : ∀ U ∈ 𝓝 (0 : R),
      ∃ V : OpenAddSubgroup R, (V : Set R) ⊆ U ∧ (V : Set R) * (V : Set R) ⊆ V := by
    intro U hU
    have hpre : ((↑) : R₀ → R) ⁻¹' U ∈ 𝓝 (0 : R₀) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hU
    obtain ⟨I, hIopen, hIU⟩ := (IsLinearTopology.hasBasis_open_ideal (R := R₀)).mem_iff.mp hpre
    let A : AddSubgroup R := I.toAddSubgroup.map R₀.subtype.toAddMonoidHom
    have hAcoe : (A : Set R) = Subtype.val '' (I : Set R₀) := by
      ext x
      simp [A]
    have hAopen : IsOpen (A : Set R) := by
      rw [hAcoe]
      exact hR₀.isOpenEmbedding_subtypeVal.isOpenMap _ hIopen
    refine ⟨⟨A, hAopen⟩, ?_, ?_⟩
    · change (A : Set R) ⊆ U
      rw [hAcoe]
      exact Set.image_subset_iff.mpr hIU
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      change x ∈ (A : Set R) at hx
      change y ∈ (A : Set R) at hy
      change x * y ∈ (A : Set R)
      rw [hAcoe] at hx hy ⊢
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a * b, I.mul_mem_left a hb, rfl⟩
  exact strongNonarchimedeanRing_iff_exists_open_subrng.mpr
    ⟨{ is_nonarchimedean := fun U hU ↦ let ⟨V, hVU, _⟩ := hsub U hU; ⟨V, hVU⟩ }, hsub⟩

/-- Every linearly topologized topological ring is strongly non-archimedean. -/
instance instStrongNonarchimedeanRingOfIsLinearTopology {R : Type*} [Ring R]
    [TopologicalSpace R] [IsTopologicalRing R] [IsLinearTopology R R] :
    StrongNonarchimedeanRing R where
  toNonarchimedeanRing := IsLinearTopology.nonarchimedeanRing R
  exists_mul_subset_self U hU := by
    obtain ⟨I, hIopen, hIU⟩ := (IsLinearTopology.hasBasis_open_ideal (R := R)).mem_iff.mp hU
    refine ⟨(I : Set R), I.zero_mem, hIopen, hIU, ?_⟩
    rintro _ ⟨x, _, y, hy, rfl⟩
    exact I.mul_mem_left x hy

/-- Every Huber ring is strongly non-archimedean: the powers `I^n` of an ideal of definition
form a neighborhood basis of `0` consisting of open subrngs. -/
instance instStrongNonarchimedeanRingOfIsHuberRing {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [TauCeti.Huber.IsHuberRing R] :
    StrongNonarchimedeanRing R := by
  obtain ⟨P⟩ := TauCeti.Huber.IsHuberRing.nonempty_pairOfDefinition (A := R)
  refine
    { toNonarchimedeanRing := P.toNonarchimedeanRing
      exists_mul_subset_self := fun U hU ↦ ?_ }
  obtain ⟨n, -, hnU⟩ := P.hasBasis_nhds_zero.mem_iff.mp hU
  refine ⟨(P.idealImage n : Set R), (P.idealImage n).zero_mem, P.isOpen_idealImage n, hnU, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact P.idealImage_anti (Nat.le_add_right n n) (P.mul_mem_idealImage_add hx hy)

/-- An arbitrary product of strongly non-archimedean rings is strongly non-archimedean. -/
instance instStrongNonarchimedeanRingPi {ι : Type*} {R : ι → Type*}
    [∀ i, Ring (R i)] [∀ i, TopologicalSpace (R i)] [∀ i, StrongNonarchimedeanRing (R i)] :
    StrongNonarchimedeanRing (∀ i, R i) where
  toNonarchimedeanRing := Pi.instNonarchimedeanRing
  exists_mul_subset_self U hU := by
    rw [nhds_pi] at hU
    obtain ⟨I, hI, V, hV, hVU⟩ := Filter.mem_pi.mp hU
    choose W h0 hopen hsub hmul using
      fun i ↦ StrongNonarchimedeanRing.exists_mul_subset_self (V i) (hV i)
    refine ⟨Set.pi I W, fun i _ ↦ h0 i, isOpen_set_pi hI fun i _ ↦ hopen i,
      (Set.pi_mono fun i _ ↦ hsub i).trans hVU, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩ i hi
    exact hmul i (Set.mul_mem_mul (hx i hi) (hy i hi))

end StrongNonarchimedeanExamples

section StrongNonarchimedeanProps

/-- Helper: a nonempty finite product of elements in a multiplicatively closed set stays in it. -/
private lemma finsetProd_mem_of_mul_subset {ι R : Type*} [CommMonoid R] {V : Set R}
    (hVmul : V * V ⊆ V) {s : Finset ι} (hs : s.Nonempty) {a : ι → R}
    (ha : ∀ i ∈ s, a i ∈ V) : (∏ i ∈ s, a i) ∈ V := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using ha i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    rw [Finset.prod_cons]
    exact hVmul (Set.mul_mem_mul (ha i (Finset.mem_cons_self i t))
      (ih fun j hj ↦ ha j (Finset.mem_cons_of_mem hj)))

/-- In a strongly non-archimedean commutative ring, if `a : ι → R` tends to `0` along the
cofinite filter, then the finite-subset products `s ↦ ∏ i ∈ s, a i` tend to `0` along the
cofinite filter on `Finset ι`. -/
theorem tendsto_finsetProd_cofinite_zero_of_cofinite {ι R : Type*} [CommRing R]
    [TopologicalSpace R] [StrongNonarchimedeanRing R] {a : ι → R}
    (ha : Filter.Tendsto a Filter.cofinite (𝓝 0)) :
    Filter.Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, a i) Filter.cofinite (𝓝 0) := by
  classical
  rw [Filter.tendsto_def]
  intro U hU
  obtain ⟨V, h0, hVopen, hVU, hVmul⟩ := StrongNonarchimedeanRing.exists_mul_subset_self U hU
  have hS₁ : {i : ι | a i ∉ V}.Finite := Filter.mem_cofinite.mp (ha (hVopen.mem_nhds h0))
  let S₁ : Finset ι := hS₁.toFinset
  have hWnhds :
      (⋂ t ∈ S₁.powerset, (fun x : R ↦ (∏ i ∈ t, a i) * x) ⁻¹' V) ∈ 𝓝 (0 : R) := by
    refine Filter.biInter_finset_mem S₁.powerset |>.mpr fun t _ ↦ ?_
    exact (continuous_const_mul (∏ i ∈ t, a i)).continuousAt.preimage_mem_nhds
      (by simpa only [mul_zero] using hVopen.mem_nhds h0)
  have hS₂ :
      {i : ι | a i ∉ ⋂ t ∈ S₁.powerset, (fun x : R ↦ (∏ i ∈ t, a i) * x) ⁻¹' V}.Finite :=
    Filter.mem_cofinite.mp (ha hWnhds)
  let S₂ : Finset ι := S₁ ∪ hS₂.toFinset
  rw [Filter.mem_cofinite]
  refine (S₂.powerset.finite_toSet).subset fun s hs ↦ ?_
  by_contra hnot
  rw [Finset.mem_coe, Finset.mem_powerset] at hnot
  obtain ⟨j, hjs, hjS₂⟩ := Finset.not_subset.mp hnot
  have hjS₁ : j ∉ S₁ := fun h ↦ hjS₂ (Finset.mem_union_left _ h)
  have hjW : a j ∈ ⋂ t ∈ S₁.powerset, (fun x : R ↦ (∏ i ∈ t, a i) * x) ⁻¹' V := by
    by_contra hj
    exact hjS₂ (Finset.mem_union_right _ (hS₂.mem_toFinset.mpr hj))
  let t : Finset ι := s ∩ S₁
  let r : Finset ι := (s \ S₁).erase j
  have ht : t ∈ S₁.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hjt : (∏ i ∈ t, a i) * a j ∈ V := Set.mem_iInter₂.mp hjW t ht
  have hjsdiff : j ∈ s \ S₁ := Finset.mem_sdiff.mpr ⟨hjs, hjS₁⟩
  have hprod : ∏ i ∈ s, a i = ((∏ i ∈ t, a i) * a j) * (∏ i ∈ r, a i) := by
    have hsplit : s = t ∪ (s \ S₁) := by
      ext i
      simp only [t, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint t (s \ S₁) :=
      Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj, ← Finset.mul_prod_erase (s \ S₁) a hjsdiff, mul_assoc]
  have hmemV : (∏ i ∈ s, a i) ∈ V := by
    rw [hprod]
    rcases r.eq_empty_or_nonempty with hr | hr
    · simpa [hr] using hjt
    · refine hVmul (Set.mul_mem_mul hjt (finsetProd_mem_of_mul_subset hVmul hr fun i hi ↦ ?_))
      have hiS₁ : i ∉ S₁ := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).2
      by_contra hiV
      exact hiS₁ (hS₁.mem_toFinset.mpr hiV)
  exact hs (hVU hmemV)

/-- In a strongly non-archimedean commutative ring, if `a : ℕ → R` tends to `0`, then the
finite-subset products `s ↦ ∏ i ∈ s, a i` tend to `0` along the cofinite filter on `Finset ℕ`. -/
theorem tendsto_finsetProd_cofinite_zero {R : Type*} [CommRing R] [TopologicalSpace R]
    [StrongNonarchimedeanRing R] {a : ℕ → R} (ha : Filter.Tendsto a Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun s : Finset ℕ ↦ ∏ i ∈ s, a i) Filter.cofinite (𝓝 0) :=
  tendsto_finsetProd_cofinite_zero_of_cofinite (Nat.cofinite_eq_atTop.symm ▸ ha)

/-- Theorem `thm:strong-prop` (part 1): in a strongly non-archimedean commutative ring, if
`a n → 0`, then the partial products `∏ i ∈ Finset.range n, a i` tend to `0`. -/
theorem prod_tendsto_zero {R : Type*} [CommRing R] [TopologicalSpace R]
    [StrongNonarchimedeanRing R] {a : ℕ → R} (ha : Filter.Tendsto a Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ ∏ i ∈ Finset.range n, a i) Filter.atTop (𝓝 0) := by
  have hrange : Function.Injective Finset.range := fun m n h ↦ by
    simpa only [Finset.card_range] using congrArg Finset.card h
  exact (tendsto_finsetProd_cofinite_zero ha).comp (Nat.cofinite_eq_atTop ▸ hrange.tendsto_cofinite)

/-- Theorem `thm:strong-prop` (part 2): in a strongly non-archimedean commutative ring, if `q`
is topologically nilpotent, then `a ^ n * q ^ (n.choose 2) → 0` as `n → ∞` for every `a : R`. -/
theorem tendsto_pow_mul_pow_choose_two_zero {R : Type*} [CommRing R] [TopologicalSpace R]
    [StrongNonarchimedeanRing R] (a : R) {q : R} (hq : IsTopologicallyNilpotent q) :
    Filter.Tendsto (fun n : ℕ ↦ a ^ n * q ^ (n.choose 2)) Filter.atTop (𝓝 0) := by
  have haq : Filter.Tendsto (fun i : ℕ ↦ a * q ^ i) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ((continuous_const_mul a).tendsto 0).comp hq
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, i = n.choose 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have heq : (fun n : ℕ ↦ ∏ i ∈ Finset.range n, (a * q ^ i)) =
      fun n : ℕ ↦ a ^ n * q ^ (n.choose 2) := by
    ext n
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
      hsum n]
  simpa only [heq] using prod_tendsto_zero haq

/-- Theorem `thm:strong-prop` (part 3): in a complete strongly non-archimedean commutative ring,
if `a n → 0`, then `∏' n, (1 + a n)` converges unconditionally. -/
theorem multipliable_one_add_of_tendsto_zero {R : Type*} [CommRing R] [UniformSpace R]
    [CompleteSpace R] [StrongNonarchimedeanRing R] [IsUniformAddGroup R] {a : ℕ → R}
    (ha : Filter.Tendsto a Filter.atTop (𝓝 0)) : Multipliable (fun n ↦ 1 + a n) :=
  multipliable_one_add_of_summable_prod <|
    summable_iff_tendsto_cofinite_zero.mpr (tendsto_finsetProd_cofinite_zero ha)

/-- In a complete strongly non-archimedean commutative ring, if `a n → 0`, then
`∏' n, (1 - a n)` converges unconditionally. -/
theorem multipliable_one_sub_of_tendsto_zero {R : Type*} [CommRing R] [UniformSpace R]
    [CompleteSpace R] [StrongNonarchimedeanRing R] [IsUniformAddGroup R] {a : ℕ → R}
    (ha : Filter.Tendsto a Filter.atTop (𝓝 0)) : Multipliable (fun n ↦ 1 - a n) := by
  have hneg : Filter.Tendsto (fun n ↦ -a n) Filter.atTop (𝓝 0) := by
    simpa only [neg_zero] using ha.neg
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_tendsto_zero hneg

end StrongNonarchimedeanProps

/-! ### Part D: Boundedness & Power Series Evaluation into Non-Archimedean Rings (§3.7) -/

section BoundednessAndNilpotence

/-- In a commutative topological monoid with zero, `TauCeti.Huber.IsBounded S` is equivalent to
the right-multiplication formulation `∀ U ∈ 𝓝 0, ∃ V ∈ 𝓝 0, S * V ⊆ U`. -/
theorem isBounded_iff_mul_right {R : Type*} [CommMonoidWithZero R] [TopologicalSpace R]
    {S : Set R} :
    TauCeti.Huber.IsBounded S ↔ ∀ U ∈ 𝓝 (0 : R), ∃ V ∈ 𝓝 (0 : R), S * V ⊆ U := by
  simp only [TauCeti.Huber.isBounded_iff, mul_comm S]

/-- In any non-archimedean ring, the image of `ℤ` is topologically bounded. -/
theorem isBounded_range_intCast {S : Type*} [Ring S] [TopologicalSpace S] [NonarchimedeanRing S] :
    TauCeti.Huber.IsBounded (Set.range (Int.castRingHom S)) := by
  rw [TauCeti.Huber.isBounded_iff]
  intro U hU
  obtain ⟨W, hWU⟩ := NonarchimedeanRing.is_nonarchimedean U hU
  refine ⟨(W : Set S), W.isOpen.mem_nhds W.zero_mem, ?_⟩
  rintro _ ⟨w, hw, _, ⟨n, rfl⟩, rfl⟩
  apply hWU
  change w * (n : S) ∈ W
  rw [← zsmul_eq_mul']
  exact W.toAddSubgroup.zsmul_mem hw n

/-- A family `q : σ → S` is **jointly topologically nilpotent** if the monomials
`d ↦ ∏ i ∈ d.support, q i ^ d i` tend to `0` along the cofinite filter on `σ →₀ ℕ`. -/
def IsJointlyTopologicallyNilpotent {σ S : Type*} [CommMonoidWithZero S] [TopologicalSpace S]
    (q : σ → S) : Prop :=
  Filter.Tendsto (fun d : σ →₀ ℕ ↦ d.prod fun i k ↦ q i ^ k) Filter.cofinite (𝓝 0)

/-- Helper: monomials of a finite tuple of topologically nilpotent elements tend to `0`
along the cofinite filter on `Fin n → ℕ`. -/
private lemma tendsto_finProd_pow_cofinite {S : Type*} [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] :
    ∀ {n : ℕ} {q : Fin n → S}, (∀ i, IsTopologicallyNilpotent (q i)) →
      Filter.Tendsto (fun d : Fin n → ℕ ↦ ∏ i : Fin n, q i ^ d i) Filter.cofinite (𝓝 0)
  | 0, _, _ => by
      rw [Filter.cofinite_eq_bot]
      exact Filter.tendsto_bot
  | n + 1, q, hq => by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ q 0 ^ k) Filter.cofinite (𝓝 0) :=
        Nat.cofinite_eq_atTop.symm ▸ hq 0
      have htail := tendsto_finProd_pow_cofinite (q := fun i : Fin n ↦ q i.succ)
        (fun i ↦ hq i.succ)
      have hmul := tendsto_mul_cofinite_nhds_zero h0 htail
      have hinj :
          Function.Injective (fun d : Fin (n + 1) → ℕ ↦ (d 0, fun i : Fin n ↦ d i.succ)) := by
        intro d₁ d₂ h
        obtain ⟨h0', htail'⟩ := Prod.mk.inj h
        ext i
        refine Fin.cases h0' (fun j ↦ congrFun htail' j) i
      simpa only [Function.comp_def, Fin.prod_univ_succ] using hmul.comp hinj.tendsto_cofinite

/-- For a finite index type `σ` in a commutative topological ring, a family `q : σ → S` is
jointly topologically nilpotent if and only if each `q i` is topologically nilpotent. -/
theorem isJointlyTopologicallyNilpotent_iff_forall {σ S : Type*} [Finite σ] [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] {q : σ → S} :
    IsJointlyTopologicallyNilpotent q ↔ ∀ i, IsTopologicallyNilpotent (q i) := by
  constructor
  · intro hq i
    have hcomp := hq.comp (Nat.cofinite_eq_atTop ▸ (Finsupp.single_injective i).tendsto_cofinite)
    refine hcomp.congr fun n ↦ ?_
    exact Finsupp.prod_single_index (h := fun j k ↦ q j ^ k) (pow_zero (q i))
  · intro hq
    have _ := Fintype.ofFinite σ
    let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
    have hfin := tendsto_finProd_pow_cofinite (q := q ∘ e.symm) fun j ↦ hq (e.symm j)
    let φ : (σ →₀ ℕ) → (Fin (Fintype.card σ) → ℕ) := fun d j ↦ d (e.symm j)
    have hφ : Function.Injective φ := by
      intro d₁ d₂ h
      ext i
      simpa [φ] using congrFun h (e i)
    have hcomp := hfin.comp hφ.tendsto_cofinite
    refine hcomp.congr fun d ↦ ?_
    change ∏ j : Fin (Fintype.card σ), q (e.symm j) ^ d (e.symm j) =
      d.prod fun i k ↦ q i ^ k
    rw [Finsupp.prod_fintype d _ fun i ↦ pow_zero (q i)]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

end BoundednessAndNilpotence

section MvPowerSeriesEval

variable {σ R S : Type*} [Semiring R] [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
  [NonarchimedeanRing S] [CompleteSpace S] [T2Space S]

omit [T2Space S] in
/-- Helper: every multivariate power series yields a summable evaluation series when `f` has
bounded range and `q` is jointly topologically nilpotent. -/
private lemma summable_mvPowerSeriesEval_term {f : R →+* S}
    (hf : TauCeti.Huber.IsBounded (Set.range f)) {q : σ → S}
    (hq : IsJointlyTopologicallyNilpotent q) (P : MvPowerSeries σ R) :
    Summable (fun d : σ →₀ ℕ ↦ f (MvPowerSeries.coeff d P) * d.prod fun i k ↦ q i ^ k) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  have h := hf.tendsto_mul hq
    (Filter.Eventually.of_forall fun d : σ →₀ ℕ ↦ Set.mem_range_self (MvPowerSeries.coeff d P))
  simpa only [mul_comm] using h

/-- Theorem `thm:power-series-eval`: given a ring homomorphism `f : R →+* S` with bounded range
into a complete Hausdorff non-archimedean commutative ring `S` and a jointly topologically
nilpotent family `q : σ → S`, evaluation at `q` defines a canonical ring homomorphism
`MvPowerSeries σ R →+* S`. -/
noncomputable def mvPowerSeriesEvalHom {f : R →+* S}
    (hf : TauCeti.Huber.IsBounded (Set.range f)) {q : σ → S}
    (hq : IsJointlyTopologicallyNilpotent q) : MvPowerSeries σ R →+* S where
  toFun P := ∑' d : σ →₀ ℕ, f (MvPowerSeries.coeff d P) * d.prod fun i k ↦ q i ^ k
  map_one' := by
    classical
    rw [tsum_eq_single (0 : σ →₀ ℕ)]
    · simp
    · intro d hd
      rw [MvPowerSeries.coeff_one, ite_eq_right hd, map_zero, zero_mul]
  map_mul' P Q := by
    classical
    have hP := summable_mvPowerSeriesEval_term hf hq P
    have hQ := summable_mvPowerSeriesEval_term hf hq Q
    have hPQ := hP.mul_of_nonarchimedean hQ
    rw [hP.tsum_mul_tsum_eq_tsum_sum_antidiagonal hQ hPQ]
    refine tsum_congr fun d ↦ ?_
    rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hprod : (ab.1.prod fun i k ↦ q i ^ k) * (ab.2.prod fun i k ↦ q i ^ k) =
        d.prod fun i k ↦ q i ^ k := by
      rw [← hab', Finsupp.prod_add_index' (fun i ↦ pow_zero (q i)) (fun i k₁ k₂ ↦ pow_add _ k₁ k₂)]
    rw [map_mul, ← hprod]
    ring
  map_zero' := by simp
  map_add' P Q := by
    have hP := summable_mvPowerSeriesEval_term hf hq P
    have hQ := summable_mvPowerSeriesEval_term hf hq Q
    rw [← hP.tsum_add hQ]
    refine tsum_congr fun d ↦ ?_
    rw [map_add, map_add, add_mul]

/-- Unfolding formula for `mvPowerSeriesEvalHom` as an infinite sum over exponent vectors. -/
theorem mvPowerSeriesEvalHom_apply {f : R →+* S}
    (hf : TauCeti.Huber.IsBounded (Set.range f)) {q : σ → S}
    (hq : IsJointlyTopologicallyNilpotent q) (P : MvPowerSeries σ R) :
    mvPowerSeriesEvalHom hf hq P =
      ∑' d : σ →₀ ℕ, f (MvPowerSeries.coeff d P) * d.prod fun i k ↦ q i ^ k :=
  rfl

/-- `mvPowerSeriesEvalHom` evaluates a constant power series `MvPowerSeries.C r` to `f r`. -/
@[simp]
theorem mvPowerSeriesEvalHom_C {f : R →+* S}
    (hf : TauCeti.Huber.IsBounded (Set.range f)) {q : σ → S}
    (hq : IsJointlyTopologicallyNilpotent q) (r : R) :
    mvPowerSeriesEvalHom hf hq (MvPowerSeries.C r) = f r := by
  classical
  rw [mvPowerSeriesEvalHom_apply, tsum_eq_single (0 : σ →₀ ℕ)]
  · simp
  · intro d hd
    rw [MvPowerSeries.coeff_C, ite_eq_right hd, map_zero, zero_mul]

/-- `mvPowerSeriesEvalHom` sends the indeterminate `MvPowerSeries.X i` to `q i`. -/
@[simp]
theorem mvPowerSeriesEvalHom_X {f : R →+* S}
    (hf : TauCeti.Huber.IsBounded (Set.range f)) {q : σ → S}
    (hq : IsJointlyTopologicallyNilpotent q) (i : σ) :
    mvPowerSeriesEvalHom hf hq (MvPowerSeries.X i) = q i := by
  classical
  rw [mvPowerSeriesEvalHom_apply, tsum_eq_single (Finsupp.single i 1)]
  · rw [MvPowerSeries.coeff_X, ite_eq_left rfl, map_one, one_mul,
      Finsupp.prod_single_index (h := fun j k ↦ q j ^ k) (pow_zero (q i)), pow_one]
  · intro d hd
    rw [MvPowerSeries.coeff_X, ite_eq_right hd, map_zero, zero_mul]

section MvContinuity

open scoped MvPowerSeries.WithPiTopology

/-- Theorem `thm:power-series-eval` (continuity): `mvPowerSeriesEvalHom hf hq` is continuous
with respect to the coefficientwise product topology (`MvPowerSeries.WithPiTopology`) when `R`
carries the discrete topology. -/
theorem continuous_mvPowerSeriesEvalHom [TopologicalSpace R] [DiscreteTopology R]
    {f : R →+* S} (hf : TauCeti.Huber.IsBounded (Set.range f)) {q : σ → S}
    (hq : IsJointlyTopologicallyNilpotent q) :
    Continuous (mvPowerSeriesEvalHom hf hq) := by
  classical
  rw [continuous_iff_continuousAt]
  intro P₀ U hU
  have hU0 : (mvPowerSeriesEvalHom hf hq P₀ + ·) ⁻¹' U ∈ 𝓝 (0 : S) :=
    (continuous_const_add _).continuousAt.preimage_mem_nhds (by simpa only [add_zero] using hU)
  obtain ⟨W, hWU⟩ := NonarchimedeanRing.is_nonarchimedean _ hU0
  obtain ⟨V, hV, hVW⟩ :=
    TauCeti.Huber.isBounded_iff.mp hf (W : Set S) (W.isOpen.mem_nhds W.zero_mem)
  have hD : {d : σ →₀ ℕ | (d.prod fun i k ↦ q i ^ k) ∉ V}.Finite := Filter.mem_cofinite.mp (hq hV)
  let D : Finset (σ →₀ ℕ) := hD.toFinset
  let N : Set (MvPowerSeries σ R) :=
    ⋂ d ∈ D, (MvPowerSeries.coeff (R := R) d) ⁻¹' {MvPowerSeries.coeff d P₀}
  have hNopen : IsOpen N :=
    isOpen_biInter_finset fun d _ ↦
      (isOpen_discrete _).preimage (MvPowerSeries.WithPiTopology.continuous_coeff R d)
  have hNP₀ : P₀ ∈ N := by simp [N]
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (hNopen.mem_nhds hNP₀) fun P hP ↦ ?_
  have hPcoeff : ∀ d ∈ D, MvPowerSeries.coeff d P = MvPowerSeries.coeff d P₀ := by
    simpa [N] using hP
  have hsub :
      HasSum
        (fun d : σ →₀ ℕ ↦
          f (MvPowerSeries.coeff d P) * (d.prod fun i k ↦ q i ^ k) -
            f (MvPowerSeries.coeff d P₀) * (d.prod fun i k ↦ q i ^ k))
        (mvPowerSeriesEvalHom hf hq P - mvPowerSeriesEvalHom hf hq P₀) :=
    (summable_mvPowerSeriesEval_term hf hq P).hasSum.sub
      (summable_mvPowerSeriesEval_term hf hq P₀).hasSum
  have hterm :
      ∀ d : σ →₀ ℕ,
        f (MvPowerSeries.coeff d P) * (d.prod fun i k ↦ q i ^ k) -
          f (MvPowerSeries.coeff d P₀) * (d.prod fun i k ↦ q i ^ k) ∈ W := by
    intro d
    by_cases hd : d ∈ D
    · simp [hPcoeff d hd]
    · have hmd : (d.prod fun i k ↦ q i ^ k) ∈ V := by
        by_contra hnot
        exact hd (hD.mem_toFinset.mpr hnot)
      have h1 : f (MvPowerSeries.coeff d P) * (d.prod fun i k ↦ q i ^ k) ∈ W := by
        rw [mul_comm]
        exact hVW (Set.mul_mem_mul hmd (Set.mem_range_self _))
      have h2 : f (MvPowerSeries.coeff d P₀) * (d.prod fun i k ↦ q i ^ k) ∈ W := by
        rw [mul_comm]
        exact hVW (Set.mul_mem_mul hmd (Set.mem_range_self _))
      exact W.sub_mem h1 h2
  have hdiffW : mvPowerSeriesEvalHom hf hq P - mvPowerSeriesEvalHom hf hq P₀ ∈ W :=
    W.isClosed.mem_of_tendsto hsub <|
      Filter.Eventually.of_forall fun s ↦ W.toAddSubgroup.sum_mem fun d _ ↦ hterm d
  have hmemU := hWU hdiffW
  simpa only [Set.mem_preimage, add_sub_cancel] using hmemU

end MvContinuity

/-- One-variable specialization of `mvPowerSeriesEvalHom`: given `f : R →+* S` with bounded
range and a topologically nilpotent element `q : S`, evaluation at `q` defines a ring
homomorphism `PowerSeries R →+* S`. -/
noncomputable def powerSeriesEvalHom {f : R →+* S}
    (hf : TauCeti.Huber.IsBounded (Set.range f)) {q : S}
    (hq : IsTopologicallyNilpotent q) : PowerSeries R →+* S :=
  mvPowerSeriesEvalHom hf (isJointlyTopologicallyNilpotent_iff_forall.mpr fun _ ↦ hq)

/-- Unfolding formula for `powerSeriesEvalHom` as the series `∑' n, f (coeff n P) * q ^ n`. -/
theorem powerSeriesEvalHom_apply {f : R →+* S}
    (hf : TauCeti.Huber.IsBounded (Set.range f)) {q : S}
    (hq : IsTopologicallyNilpotent q) (P : PowerSeries R) :
    powerSeriesEvalHom hf hq P = ∑' n : ℕ, f (PowerSeries.coeff n P) * q ^ n := by
  rw [powerSeriesEvalHom, mvPowerSeriesEvalHom_apply]
  let e : ℕ ≃ (Unit →₀ ℕ) := (Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm
  rw [← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have he : e n = Finsupp.single () n := by
    ext
    simp [e]
  rw [he, Finsupp.prod_single_index (h := fun _ k ↦ q ^ k) (pow_zero q)]
  rfl

/-- `powerSeriesEvalHom` evaluates a constant power series `PowerSeries.C r` to `f r`. -/
@[simp]
theorem powerSeriesEvalHom_C {f : R →+* S}
    (hf : TauCeti.Huber.IsBounded (Set.range f)) {q : S}
    (hq : IsTopologicallyNilpotent q) (r : R) :
    powerSeriesEvalHom hf hq (PowerSeries.C r) = f r :=
  mvPowerSeriesEvalHom_C hf _ r

/-- `powerSeriesEvalHom` sends the indeterminate `PowerSeries.X` to `q`. -/
@[simp]
theorem powerSeriesEvalHom_X {f : R →+* S}
    (hf : TauCeti.Huber.IsBounded (Set.range f)) {q : S}
    (hq : IsTopologicallyNilpotent q) :
    powerSeriesEvalHom hf hq PowerSeries.X = q :=
  mvPowerSeriesEvalHom_X hf _ ()

/-- Canonical evaluation homomorphism `PowerSeries ℤ →+* S` sending `X ↦ q`, defined for any
topologically nilpotent element `q` of a complete Hausdorff non-archimedean commutative ring. -/
noncomputable def powerSeriesEvalInt {q : S} (hq : IsTopologicallyNilpotent q) :
    PowerSeries ℤ →+* S :=
  powerSeriesEvalHom (f := Int.castRingHom S) isBounded_range_intCast hq

/-- Unfolding formula for `powerSeriesEvalInt` as `∑' n, (coeff n P : S) * q ^ n`. -/
theorem powerSeriesEvalInt_apply {q : S} (hq : IsTopologicallyNilpotent q) (P : PowerSeries ℤ) :
    powerSeriesEvalInt hq P = ∑' n : ℕ, ((PowerSeries.coeff n P : ℤ) : S) * q ^ n :=
  powerSeriesEvalHom_apply isBounded_range_intCast hq P

/-- `powerSeriesEvalInt` sends constant integer power series `PowerSeries.C n` to `(n : S)`. -/
theorem powerSeriesEvalInt_C {q : S} (hq : IsTopologicallyNilpotent q) (n : ℤ) :
    powerSeriesEvalInt hq (PowerSeries.C n) = (n : S) :=
  powerSeriesEvalHom_C isBounded_range_intCast hq n

/-- `powerSeriesEvalInt` sends the indeterminate `PowerSeries.X` to `q`. -/
@[simp]
theorem powerSeriesEvalInt_X {q : S} (hq : IsTopologicallyNilpotent q) :
    powerSeriesEvalInt hq PowerSeries.X = q :=
  powerSeriesEvalHom_X isBounded_range_intCast hq

section PowerSeriesContinuity

open scoped PowerSeries.WithPiTopology

/-- Continuity of `powerSeriesEvalHom` with respect to `PowerSeries.WithPiTopology` when `R`
carries the discrete topology. -/
theorem continuous_powerSeriesEvalHom [TopologicalSpace R] [DiscreteTopology R]
    {f : R →+* S} (hf : TauCeti.Huber.IsBounded (Set.range f)) {q : S}
    (hq : IsTopologicallyNilpotent q) :
    Continuous (powerSeriesEvalHom hf hq) :=
  continuous_mvPowerSeriesEvalHom hf (isJointlyTopologicallyNilpotent_iff_forall.mpr fun _ ↦ hq)

/-- Continuity of `powerSeriesEvalInt` with respect to `PowerSeries.WithPiTopology` on
`PowerSeries ℤ`. -/
theorem continuous_powerSeriesEvalInt {q : S} (hq : IsTopologicallyNilpotent q) :
    Continuous (powerSeriesEvalInt hq) :=
  continuous_powerSeriesEvalHom isBounded_range_intCast hq

end PowerSeriesContinuity

end MvPowerSeriesEval

section PowerSeriesStrongInstance

open scoped PowerSeries.WithPiTopology

/-- Formal power series `PowerSeries R` over a discrete ring `R` form a strongly
non-archimedean ring with respect to `PowerSeries.WithPiTopology`. -/
instance instStrongNonarchimedeanRingPowerSeries (R : Type*) [Ring R]
    [TopologicalSpace R] [DiscreteTopology R] : StrongNonarchimedeanRing (PowerSeries R) :=
  instStrongNonarchimedeanRingOfIsLinearTopology

end PowerSeriesStrongInstance

end Papers.arxiv_2607_01544
