module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, Qingyin Ma, John
   Stachurski, "Monotone Mixing and Distribution Dynamics", arXiv:2609.33900,
   https://arxiv.org/abs/2609.33900. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small Open Economy Model: Factor Prices, Bellman Equation, and Euler Equation

Formalization of Sections 5.1 and 5.2 (`\label{s:app}`) of Kamihigashi, Ma, and Stachurski,
*Monotone Mixing and Distribution Dynamics* (`arXiv:2609.33900`).

## Main declarations

- `Papers.«arxiv-2609.33900».SmallOpenEconomy`: primitives of the small open economy with
  neoclassical production `f`, period utility `u`, depreciation `d ∈ (0, 1)`, discount factor
  `β ∈ (0, 1)` satisfying `β * (1 + rMax) < 1`, asset cap `kMax > 0`, and i.i.d. exogenous shock
  law `shockLaw` for `(z_t, r_t)`.
- `Papers.«arxiv-2609.33900».capitalIntensity`, `Papers.«arxiv-2609.33900».wageCurve`,
  `Papers.«arxiv-2609.33900».wMin`, `Papers.«arxiv-2609.33900».wMax`,
  `Papers.«arxiv-2609.33900».priceCurve`: unique capital intensity `ψ(r) > 0` solving
  `f'(ψ(r)) = r + d`, the strictly decreasing factor-price relation `W(r) = f(ψ(r)) - ψ(r)(r + d)`
  with `W'(r) = -ψ(r)`, positivity `0 < wMin`, and the antichain property of `priceCurve`.
- `Papers.«arxiv-2609.33900».StateSpace`, `Papers.«arxiv-2609.33900».cashOnHand`,
  `Papers.«arxiv-2609.33900».nextState`: the compact order-bounded state space
  `[0, kMax] × [zMin, zMax] × [rMin, rMax] × [wMin, wMax]` and positive cash-on-hand.
- `Papers.«arxiv-2609.33900».bellmanOp`, `Papers.«arxiv-2609.33900».contractingWith_bellmanOp`,
  `Papers.«arxiv-2609.33900».valueFn`, `Papers.«arxiv-2609.33900».valueFn_concaveOn`: the
  `β`-contracting Bellman operator, unique continuous value function, and concavity in assets.
- `Papers.«arxiv-2609.33900».savingsPolicy`, `Papers.«arxiv-2609.33900».savingsPolicy_monotone`,
  `Papers.«arxiv-2609.33900».consumptionPolicy`,
  `Papers.«arxiv-2609.33900».exists_minConsumption_pos`,
  `Papers.«arxiv-2609.33900».euler_eq_of_interior`: continuous monotone optimal savings policy,
  strictly positive bounded-away-from-zero consumption policy, and Benveniste–Scheinkman
  interior Euler equation.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_33900

open Filter MeasureTheory Topology

/-! ### Section 5.1: Household Sector and Factor Prices -/

/-- Small open economy parameters, technology, preferences, and exogenous shock law
(Section 5.1 of Kamihigashi, Ma, and Stachurski). -/
structure SmallOpenEconomy where
  /-- Capital depreciation rate `d ∈ (0, 1)`. -/
  d : ℝ
  /-- Lower bound `rMin` of the world interest rate support. -/
  rMin : ℝ
  /-- Upper bound `rMax` of the world interest rate support. -/
  rMax : ℝ
  /-- Lower bound `zMin` of idiosyncratic labor productivity support. -/
  zMin : ℝ
  /-- Upper bound `zMax` of idiosyncratic labor productivity support. -/
  zMax : ℝ
  /-- Household subjective discount factor `β ∈ (0, 1)`. -/
  β : ℝ
  /-- Upper bound `kMax > 0` on individual asset holdings. -/
  kMax : ℝ
  hd_pos : 0 < d
  hd_lt_one : d < 1
  hrMin : -d < rMin
  hr_lt : rMin < rMax
  hzMin_pos : 0 < zMin
  hz_lt : zMin < zMax
  hβ_pos : 0 < β
  hβ_lt_one : β < 1
  himpatience : β * (1 + rMax) < 1
  hkMax_pos : 0 < kMax
  /-- Intensive production function `f(k) = F(k, 1)`. -/
  f : ℝ → ℝ
  hf_cont : ContinuousOn f (Set.Ici 0)
  hf0_nonneg : 0 ≤ f 0
  hf_strictMono : StrictMonoOn f (Set.Ici 0)
  hf_strictConcave : StrictConcaveOn ℝ (Set.Ioi 0) f
  hf_contDiff : ContDiffOn ℝ 2 f (Set.Ioi 0)
  hf_deriv_pos : ∀ k > 0, 0 < deriv f k
  hf_deriv2_neg : ∀ k > 0, deriv (deriv f) k < 0
  hf_inada_zero : Filter.Tendsto (deriv f) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
  hf_inada_top : Filter.Tendsto (deriv f) Filter.atTop (nhds 0)
  /-- Period utility function `u : ℝ₊ → ℝ`. -/
  u : ℝ → ℝ
  hu_cont : ContinuousOn u (Set.Ici 0)
  hu_strictMono : StrictMonoOn u (Set.Ici 0)
  hu_strictConcave : StrictConcaveOn ℝ (Set.Ioi 0) u
  hu_contDiff : ContDiffOn ℝ 2 u (Set.Ioi 0)
  hu_deriv_pos : ∀ c > 0, 0 < deriv u c
  hu_deriv2_neg : ∀ c > 0, deriv (deriv u) c < 0
  hu_inada_zero : Filter.Tendsto (deriv u) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
  hu_inada_top : Filter.Tendsto (deriv u) Filter.atTop (nhds 0)
  /-- Common i.i.d. distribution of `(z_t, r_t)`. -/
  shockLaw : MeasureTheory.ProbabilityMeasure (ℝ × ℝ)
  hshock_supp :
    (shockLaw : MeasureTheory.Measure (ℝ × ℝ)) (Set.Icc zMin zMax ×ˢ Set.Icc rMin rMax) = 1
  hr_noAtoms :
    MeasureTheory.NullSingletonClass ((shockLaw : MeasureTheory.Measure (ℝ × ℝ)).map Prod.snd)

section FactorPrices

variable (E : SmallOpenEconomy)

private lemma hasDerivAt_f {k : ℝ} (hk : 0 < k) : HasDerivAt E.f (deriv E.f k) k :=
  ((E.hf_contDiff.differentiableOn (by norm_num)).differentiableAt
    (isOpen_Ioi.mem_nhds hk)).hasDerivAt

private lemma hasDerivAt_deriv_f {k : ℝ} (hk : 0 < k) :
    HasDerivAt (deriv E.f) (deriv (deriv E.f) k) k := by
  have h1 : ContDiffOn ℝ 1 (deriv E.f) (Set.Ioi 0) :=
    E.hf_contDiff.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact ((h1.differentiableOn (by norm_num)).differentiableAt
    (isOpen_Ioi.mem_nhds hk)).hasDerivAt

private lemma continuousOn_deriv_f : ContinuousOn (deriv E.f) (Set.Ioi 0) :=
  fun _ hk ↦ (hasDerivAt_deriv_f E hk).continuousAt.continuousWithinAt

private lemma strictAntiOn_deriv_f : StrictAntiOn (deriv E.f) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_deriv_f E) ?_
  intro k hk
  rw [isOpen_Ioi.interior_eq] at hk
  exact E.hf_deriv2_neg k hk

/-- For every `r > -d`, there exists a unique capital intensity `k > 0` solving
`f'(k) = r + d`. -/
theorem existsUnique_capitalIntensity {r : ℝ} (hr : -E.d < r) :
    ∃! k : ℝ, 0 < k ∧ deriv E.f k = r + E.d := by
  have hrd_pos : 0 < r + E.d := by linarith
  have h0 : ∀ᶠ k in nhdsWithin 0 (Set.Ioi 0), r + E.d < deriv E.f k :=
    E.hf_inada_zero.eventually_gt_atTop (r + E.d)
  have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨k₁, hk₁_gt, hk₁_pos⟩ := (h0.and self_mem_nhdsWithin).exists
  have htop : ∀ᶠ k in atTop, deriv E.f k < r + E.d :=
    E.hf_inada_top.eventually_lt_const hrd_pos
  obtain ⟨k₂, hk₂_lt, hk₂_ge⟩ := (htop.and (eventually_gt_atTop k₁)).exists
  have hsub : Set.Icc k₁ k₂ ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le hk₁_pos hx.1
  have hmem : r + E.d ∈ Set.Icc (deriv E.f k₂) (deriv E.f k₁) := ⟨hk₂_lt.le, hk₁_gt.le⟩
  obtain ⟨k, hk_icc, hk_eq⟩ :=
    intermediate_value_Icc' hk₂_ge.le ((continuousOn_deriv_f E).mono hsub) hmem
  refine ⟨k, ⟨lt_of_lt_of_le hk₁_pos hk_icc.1, hk_eq⟩, ?_⟩
  rintro y ⟨hy_pos, hy_eq⟩
  exact (strictAntiOn_deriv_f E).injOn hy_pos (lt_of_lt_of_le hk₁_pos hk_icc.1)
    (hy_eq.trans hk_eq.symm)

/-- Optimal capital intensity `ψ(r) > 0` solving `f'(ψ(r)) = r + d` for `r > -d`. -/
noncomputable def capitalIntensity (r : ℝ) : ℝ :=
  if hr : -E.d < r then Classical.choose (existsUnique_capitalIntensity E hr) else 0

theorem capitalIntensity_pos {r : ℝ} (hr : -E.d < r) : 0 < capitalIntensity E r := by
  rw [capitalIntensity, dite_eq_left hr]
  exact (Classical.choose_spec (existsUnique_capitalIntensity E hr)).1.1

theorem deriv_f_capitalIntensity {r : ℝ} (hr : -E.d < r) :
    deriv E.f (capitalIntensity E r) = r + E.d := by
  rw [capitalIntensity, dite_eq_left hr]
  exact (Classical.choose_spec (existsUnique_capitalIntensity E hr)).1.2

theorem capitalIntensity_eq_of_deriv_eq {r k : ℝ} (hr : -E.d < r) (hk : 0 < k)
    (hderiv : deriv E.f k = r + E.d) : capitalIntensity E r = k := by
  rw [capitalIntensity, dite_eq_left hr]
  exact ((Classical.choose_spec (existsUnique_capitalIntensity E hr)).2 k ⟨hk, hderiv⟩).symm

theorem strictAntiOn_capitalIntensity :
    StrictAntiOn (capitalIntensity E) (Set.Ioi (-E.d)) := by
  intro r₁ hr₁ r₂ hr₂ hr
  have hk₁ : 0 < capitalIntensity E r₁ := capitalIntensity_pos E hr₁
  have hk₂ : 0 < capitalIntensity E r₂ := capitalIntensity_pos E hr₂
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h1 := deriv_f_capitalIntensity E hr₁
    have h2 := deriv_f_capitalIntensity E hr₂
    rw [heq] at h1
    linarith
  · have hanti := strictAntiOn_deriv_f E hk₁ hk₂ hlt
    rw [deriv_f_capitalIntensity E hr₁, deriv_f_capitalIntensity E hr₂] at hanti
    linarith

private lemma continuousAt_capitalIntensity {r₀ : ℝ} (hr₀ : -E.d < r₀) :
    ContinuousAt (capitalIntensity E) r₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set k₀ := capitalIntensity E r₀
  have hk₀ : 0 < k₀ := capitalIntensity_pos E hr₀
  set a := max (k₀ / 2) (k₀ - ε / 2)
  set b := k₀ + ε / 2
  have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hk₀) (le_max_left _ _)
  have ha_lt : a < k₀ := max_lt (half_lt_self hk₀) (by linarith)
  have hb_gt : k₀ < b := lt_add_of_pos_right k₀ (half_pos hε)
  have hb_pos : 0 < b := hk₀.trans hb_gt
  have hfa : r₀ + E.d < deriv E.f a := by
    rw [← deriv_f_capitalIntensity E hr₀]
    exact strictAntiOn_deriv_f E ha_pos hk₀ ha_lt
  have hfb : deriv E.f b < r₀ + E.d := by
    rw [← deriv_f_capitalIntensity E hr₀]
    exact strictAntiOn_deriv_f E hk₀ hb_pos hb_gt
  set δ := min ((r₀ + E.d) / 2) (min (deriv E.f a - (r₀ + E.d)) ((r₀ + E.d) - deriv E.f b))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos (by linarith)) (lt_min (sub_pos.mpr hfa) (sub_pos.mpr hfb))
  refine ⟨δ, hδ_pos, fun {r} hr_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hr_dist
  have hδ1 : δ ≤ (r₀ + E.d) / 2 := min_le_left _ _
  have hδ2 : δ ≤ deriv E.f a - (r₀ + E.d) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ (r₀ + E.d) - deriv E.f b := (min_le_right _ _).trans (min_le_right _ _)
  have hr : -E.d < r := by linarith
  have hk_pos : 0 < capitalIntensity E r := capitalIntensity_pos E hr
  have hfk_lt : deriv E.f (capitalIntensity E r) < deriv E.f a := by
    rw [deriv_f_capitalIntensity E hr]; linarith
  have hfk_gt : deriv E.f b < deriv E.f (capitalIntensity E r) := by
    rw [deriv_f_capitalIntensity E hr]; linarith
  have ha_lt_k : a < capitalIntensity E r := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hfk_lt; exact lt_irrefl _ hfk_lt
    · exact absurd (strictAntiOn_deriv_f E hk_pos ha_pos hlt) (not_lt.mpr hfk_lt.le)
  have hk_lt_b : capitalIntensity E r < b := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hfk_gt; exact lt_irrefl _ hfk_gt
    · exact absurd (strictAntiOn_deriv_f E hb_pos hk_pos hlt) (not_lt.mpr hfk_gt.le)
  rw [Real.dist_eq, abs_lt]
  have ha_ge : k₀ - ε / 2 ≤ a := le_max_right _ _
  dsimp [b] at hk_lt_b
  constructor <;> linarith

private lemma hasDerivAt_capitalIntensity {r : ℝ} (hr : -E.d < r) :
    HasDerivAt (capitalIntensity E) ((deriv (deriv E.f) (capitalIntensity E r))⁻¹) r := by
  have hk : 0 < capitalIntensity E r := capitalIntensity_pos E hr
  have hinv : ∀ᶠ y in nhds r, (fun x ↦ deriv E.f x - E.d) (capitalIntensity E y) = y := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with y hy
    rw [deriv_f_capitalIntensity E hy]
    ring
  have hf' : HasDerivAt (fun x ↦ deriv E.f x - E.d)
      (deriv (deriv E.f) (capitalIntensity E r)) (capitalIntensity E r) :=
    (hasDerivAt_deriv_f E hk).sub_const E.d
  exact HasDerivAt.of_local_left_inverse (continuousAt_capitalIntensity E hr) hf'
    (E.hf_deriv2_neg _ hk).ne hinv

/-- Factor-price wage relation `W(r) = f(ψ(r)) - ψ(r)(r + d)`. -/
@[expose] noncomputable def wageCurve (r : ℝ) : ℝ :=
  E.f (capitalIntensity E r) - capitalIntensity E r * (r + E.d)

theorem hasDerivAt_wageCurve {r : ℝ} (hr : -E.d < r) :
    HasDerivAt (wageCurve E) (-capitalIntensity E r) r := by
  have hk : 0 < capitalIntensity E r := capitalIntensity_pos E hr
  have h1 : HasDerivAt (fun y ↦ E.f (capitalIntensity E y))
      (deriv E.f (capitalIntensity E r) * (deriv (deriv E.f) (capitalIntensity E r))⁻¹) r :=
    (hasDerivAt_f E hk).comp r (hasDerivAt_capitalIntensity E hr)
  have h2 : HasDerivAt (fun y ↦ capitalIntensity E y * (y + E.d))
      ((deriv (deriv E.f) (capitalIntensity E r))⁻¹ * (r + E.d) +
        capitalIntensity E r * 1) r :=
    (hasDerivAt_capitalIntensity E hr).mul ((hasDerivAt_id r).add_const E.d)
  have hsub := h1.sub h2
  rw [deriv_f_capitalIntensity E hr] at hsub
  refine hsub.congr_deriv ?_
  ring

theorem strictAntiOn_wageCurve : StrictAntiOn (wageCurve E) (Set.Ioi (-E.d)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (-E.d)) ?_ ?_
  · exact fun r hr ↦ (hasDerivAt_wageCurve E hr).continuousAt.continuousWithinAt
  · intro r hr
    rw [isOpen_Ioi.interior_eq] at hr
    rw [(hasDerivAt_wageCurve E hr).deriv]
    exact neg_lt_zero.mpr (capitalIntensity_pos E hr)

theorem continuousOn_wageCurve : ContinuousOn (wageCurve E) (Set.Icc E.rMin E.rMax) :=
  fun _ hr ↦
    (hasDerivAt_wageCurve E (lt_of_lt_of_le E.hrMin hr.1)).continuousAt.continuousWithinAt

/-- Minimum equilibrium wage `wMin = W(rMax)`. -/
@[expose] noncomputable def wMin : ℝ := wageCurve E E.rMax

/-- Maximum equilibrium wage `wMax = W(rMin)`. -/
@[expose] noncomputable def wMax : ℝ := wageCurve E E.rMin

/-- Equilibrium factor-price curve `D = {(r, W(r)) : r ∈ [rMin, rMax]}`. -/
@[expose] noncomputable def priceCurve : Set (ℝ × ℝ) :=
  (fun r ↦ (r, wageCurve E r)) '' Set.Icc E.rMin E.rMax

theorem wMin_pos : 0 < wMin E := by
  have hrMax : -E.d < E.rMax := E.hrMin.trans E.hr_lt
  set k := capitalIntensity E E.rMax
  have hk : 0 < k := capitalIntensity_pos E hrMax
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope E.f (deriv E.f) hk
    (E.hf_cont.mono Set.Icc_subset_Ici_self) (fun x hx ↦ hasDerivAt_f E hx.1)
  have hanti : deriv E.f k < deriv E.f ξ := strictAntiOn_deriv_f E hξ.1 hk hξ.2
  rw [deriv_f_capitalIntensity E hrMax] at hanti
  have hlt : E.rMax + E.d < (E.f k - E.f 0) / (k - 0) := hslope ▸ hanti
  rw [sub_zero] at hlt
  have hmul : (E.rMax + E.d) * k < E.f k - E.f 0 := (lt_div_iff₀ hk).mp hlt
  unfold wMin wageCurve
  change 0 < E.f k - k * (E.rMax + E.d)
  linarith [E.hf0_nonneg, mul_comm k (E.rMax + E.d)]

theorem wMin_lt_wMax : wMin E < wMax E :=
  strictAntiOn_wageCurve E E.hrMin (E.hrMin.trans E.hr_lt) E.hr_lt

theorem priceCurve_antichain : IsAntichain (· ≤ ·) (priceCurve E) := by
  rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ hne hle
  rcases eq_or_lt_of_le hle.1 with rfl | hlt
  · exact hne rfl
  · have hanti := strictAntiOn_wageCurve E
      (lt_of_lt_of_le E.hrMin hr₁.1) (lt_of_lt_of_le E.hrMin hr₂.1) hlt
    exact not_le_of_gt hanti hle.2

end FactorPrices

/-! ### Section 5.2: State Space and Bellman Equation -/

section Bellman

variable (E : SmallOpenEconomy)

/-- Compact order-bounded household state space
`X = [0, kMax] × [zMin, zMax] × [rMin, rMax] × [wMin, wMax]` (`\eqref{eq:ex_state_space}`). -/
abbrev StateSpace : Type :=
  {x : ℝ × ℝ × ℝ × ℝ //
    x.1 ∈ Set.Icc 0 E.kMax ∧
    x.2.1 ∈ Set.Icc E.zMin E.zMax ∧
    x.2.2.1 ∈ Set.Icc E.rMin E.rMax ∧
    x.2.2.2 ∈ Set.Icc (wMin E) (wMax E)}

instance instNonemptyStateSpace : Nonempty (StateSpace E) :=
  ⟨⟨(0, E.zMin, E.rMin, wMin E),
    ⟨⟨le_rfl, E.hkMax_pos.le⟩, ⟨le_rfl, E.hz_lt.le⟩,
     ⟨le_rfl, E.hr_lt.le⟩, ⟨le_rfl, (wMin_lt_wMax E).le⟩⟩⟩⟩

noncomputable instance instOrderBotStateSpace : OrderBot (StateSpace E) where
  bot := ⟨(0, E.zMin, E.rMin, wMin E),
    ⟨⟨le_rfl, E.hkMax_pos.le⟩, ⟨le_rfl, E.hz_lt.le⟩,
     ⟨le_rfl, E.hr_lt.le⟩, ⟨le_rfl, (wMin_lt_wMax E).le⟩⟩⟩
  bot_le x := ⟨x.2.1.1, x.2.2.1.1, x.2.2.2.1.1, x.2.2.2.2.1⟩

noncomputable instance instOrderTopStateSpace : OrderTop (StateSpace E) where
  top := ⟨(E.kMax, E.zMax, E.rMax, wMax E),
    ⟨⟨E.hkMax_pos.le, le_rfl⟩, ⟨E.hz_lt.le, le_rfl⟩,
     ⟨E.hr_lt.le, le_rfl⟩, ⟨(wMin_lt_wMax E).le, le_rfl⟩⟩⟩
  le_top x := ⟨x.2.1.2, x.2.2.1.2, x.2.2.2.1.2, x.2.2.2.2.2⟩

instance instCompactSpaceStateSpace : CompactSpace (StateSpace E) := by
  let Box := Set.Icc 0 E.kMax ×ˢ Set.Icc E.zMin E.zMax ×ˢ
    Set.Icc E.rMin E.rMax ×ˢ Set.Icc (wMin E) (wMax E)
  have hcomp : CompactSpace Box :=
    isCompact_iff_compactSpace.mp
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  let e : Box ≃ₜ StateSpace E :=
    { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
      invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact e.compactSpace

/-- Household cash-on-hand `wz + (1 + r)k` at state `x = (k, z, r, w)`. -/
@[expose] def cashOnHand (x : StateSpace E) : ℝ :=
  x.1.2.2.2 * x.1.2.1 + (1 + x.1.2.2.1) * x.1.1

theorem cashOnHand_pos (x : StateSpace E) : 0 < cashOnHand E x := by
  have hw : 0 < x.1.2.2.2 := lt_of_lt_of_le (wMin_pos E) x.2.2.2.2.1
  have hz : 0 < x.1.2.1 := lt_of_lt_of_le E.hzMin_pos x.2.2.1.1
  have hr : 0 < 1 + x.1.2.2.1 := by linarith [E.hd_lt_one, E.hrMin, x.2.2.2.1.1]
  have hk : 0 ≤ x.1.1 := x.2.1.1
  unfold cashOnHand
  positivity

private lemma clamp_mem {a b x : ℝ} (hab : a ≤ b) : max a (min b x) ∈ Set.Icc a b :=
  ⟨le_max_left a _, max_le hab (min_le_left b x)⟩

private lemma clamp_eq_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) : max a (min b x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- Next-period state `(k', z', r', W(r'))` (clamped onto `StateSpace E`). -/
noncomputable def nextState (k' z' r' : ℝ) : StateSpace E :=
  ⟨(max 0 (min E.kMax k'), max E.zMin (min E.zMax z'), max E.rMin (min E.rMax r'),
      wageCurve E (max E.rMin (min E.rMax r'))),
    ⟨clamp_mem E.hkMax_pos.le, clamp_mem E.hz_lt.le, clamp_mem E.hr_lt.le,
     ⟨(strictAntiOn_wageCurve E).antitoneOn
        (lt_of_lt_of_le E.hrMin (clamp_mem E.hr_lt.le).1)
        (E.hrMin.trans E.hr_lt) (clamp_mem E.hr_lt.le).2,
      (strictAntiOn_wageCurve E).antitoneOn
        E.hrMin (lt_of_lt_of_le E.hrMin (clamp_mem E.hr_lt.le).1)
        (clamp_mem E.hr_lt.le).1⟩⟩⟩

/-- Coordinate unfolding of `nextState`. -/
theorem nextState_val_eq (k' z' r' : ℝ) :
    (nextState E k' z' r').1 =
      (max 0 (min E.kMax k'), max E.zMin (min E.zMax z'), max E.rMin (min E.rMax r'),
        wageCurve E (max E.rMin (min E.rMax r'))) := by
  simp only [nextState]

/-- When `(k', z', r')` lies in `[0, kMax] × [zMin, zMax] × [rMin, rMax]`, `nextState` takes the
exact unclamped coordinates `(k', z', r', wageCurve E r')`. -/
theorem nextState_eq_of_mem {k' z' r' : ℝ}
    (hk : k' ∈ Set.Icc 0 E.kMax) (hz : z' ∈ Set.Icc E.zMin E.zMax)
    (hr : r' ∈ Set.Icc E.rMin E.rMax) :
    (nextState E k' z' r').1 = (k', z', r', wageCurve E r') := by
  simp only [nextState, clamp_eq_of_mem hk, clamp_eq_of_mem hz, clamp_eq_of_mem hr]

private lemma continuous_cashOnHand : Continuous (cashOnHand E) := by
  unfold cashOnHand
  have hval : Continuous (fun x : StateSpace E ↦ x.1) := continuous_subtype_val
  have hw := continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hval))
  have hz := continuous_fst.comp (continuous_snd.comp hval)
  have hr := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hval))
  exact (hw.mul hz).add ((continuous_const.add hr).mul (continuous_fst.comp hval))

private lemma continuous_nextState_fst (z' r' : ℝ) :
    Continuous (fun k' ↦ nextState E k' z' r') :=
  ((continuous_const.max (continuous_const.min continuous_id)).prodMk continuous_const).subtype_mk _

/-- Continuity of `nextState E k'` in the shock pair `(z', r')`. -/
theorem continuous_nextState_snd (k' : ℝ) :
    Continuous (fun zr : ℝ × ℝ ↦ nextState E k' zr.1 zr.2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_const.prodMk ?_
  refine ((continuous_const.max (continuous_const.min continuous_fst))).prodMk ?_
  have hr : Continuous (fun zr : ℝ × ℝ ↦ max E.rMin (min E.rMax zr.2)) :=
    continuous_const.max (continuous_const.min continuous_snd)
  exact hr.prodMk ((continuousOn_wageCurve E).comp_continuous hr fun _ ↦ clamp_mem E.hr_lt.le)

private lemma integrable_comp_nextState (v : C(StateSpace E, ℝ)) (k' : ℝ) :
    Integrable (fun zr : ℝ × ℝ ↦ v (nextState E k' zr.1 zr.2))
      (E.shockLaw : Measure (ℝ × ℝ)) := by
  obtain ⟨C, hC⟩ := isCompact_range v.continuous |>.bddAbove
  obtain ⟨c, hc⟩ := isCompact_range v.continuous |>.bddBelow
  refine Integrable.of_bound
    ((v.continuous.comp (continuous_nextState_snd E k')).aestronglyMeasurable) (max (|C|) (|c|)) ?_
  filter_upwards with zr
  rw [Real.norm_eq_abs, abs_le]
  have hmem := Set.mem_range_self (f := v) (nextState E k' zr.1 zr.2)
  exact ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le c).trans (hc hmem)),
    (hC hmem).trans ((le_abs_self C).trans (le_max_left _ _))⟩

private lemma continuous_bellmanIntegral (v : C(StateSpace E, ℝ)) :
    Continuous (fun k' : ℝ ↦
      ∫ zr, v (nextState E k' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ))) := by
  obtain ⟨C, hC⟩ := isCompact_range v.continuous |>.bddAbove
  obtain ⟨c, hc⟩ := isCompact_range v.continuous |>.bddBelow
  refine continuous_of_dominated
    (fun k' ↦ (v.continuous.comp (continuous_nextState_snd E k')).aestronglyMeasurable)
    (fun k' ↦ Filter.Eventually.of_forall fun zr ↦ ?_)
    (integrable_const (max (|C|) (|c|)))
    (Filter.Eventually.of_forall fun zr ↦ v.continuous.comp (continuous_nextState_fst E zr.1 zr.2))
  rw [Real.norm_eq_abs, abs_le]
  have hmem := Set.mem_range_self (f := v) (nextState E k' zr.1 zr.2)
  exact ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le c).trans (hc hmem)),
    (hC hmem).trans ((le_abs_self C).trans (le_max_left _ _))⟩

private noncomputable def bellmanObj (v : C(StateSpace E, ℝ)) (x : StateSpace E) (k' : ℝ) : ℝ :=
  E.u (cashOnHand E x - k') +
    E.β * ∫ zr, v (nextState E k' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ))

private lemma continuousOn_cashBellman (v : C(StateSpace E, ℝ)) (m : ℝ) :
    ContinuousOn (fun k' ↦ E.u (m - k') +
        E.β * ∫ zr, v (nextState E k' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)))
      (Set.Icc 0 (min E.kMax m)) := by
  have hu : ContinuousOn (fun k' ↦ E.u (m - k')) (Set.Icc 0 (min E.kMax m)) :=
    E.hu_cont.comp (continuous_const.sub continuous_id).continuousOn
      (fun _ hk ↦ sub_nonneg.mpr (hk.2.trans (min_le_right _ _)))
  exact hu.add (continuous_const.mul (continuous_bellmanIntegral E v)).continuousOn

private lemma continuousOn_bellmanObj (v : C(StateSpace E, ℝ)) :
    ContinuousOn (fun p : StateSpace E × ℝ ↦ bellmanObj E v p.1 p.2)
      {p : StateSpace E × ℝ | p.2 ∈ Set.Icc 0 (min E.kMax (cashOnHand E p.1))} := by
  have hu : ContinuousOn (fun p : StateSpace E × ℝ ↦ E.u (cashOnHand E p.1 - p.2))
      {p : StateSpace E × ℝ | p.2 ∈ Set.Icc 0 (min E.kMax (cashOnHand E p.1))} :=
    E.hu_cont.comp (((continuous_cashOnHand E).comp continuous_fst).sub continuous_snd).continuousOn
      (fun _ hp ↦ sub_nonneg.mpr (hp.2.trans (min_le_right _ _)))
  have hβ : Continuous (fun p : StateSpace E × ℝ ↦
      E.β * ∫ zr, v (nextState E p.2 zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ))) :=
    continuous_const.mul ((continuous_bellmanIntegral E v).comp continuous_snd)
  exact hu.add hβ.continuousOn

private lemma exists_isMaxOn_bellmanObj (v : C(StateSpace E, ℝ)) (x : StateSpace E) :
    ∃ k' ∈ Set.Icc 0 (min E.kMax (cashOnHand E x)),
      IsMaxOn (bellmanObj E v x) (Set.Icc 0 (min E.kMax (cashOnHand E x))) k' :=
  isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, le_min E.hkMax_pos.le (cashOnHand_pos E x).le⟩
    (continuousOn_cashBellman E v (cashOnHand E x))

private lemma sSup_bellmanObj_eq (v : C(StateSpace E, ℝ)) (x : StateSpace E) {k' : ℝ}
    (hk' : k' ∈ Set.Icc 0 (min E.kMax (cashOnHand E x)))
    (hmax : IsMaxOn (bellmanObj E v x) (Set.Icc 0 (min E.kMax (cashOnHand E x))) k') :
    sSup ((bellmanObj E v x) '' Set.Icc 0 (min E.kMax (cashOnHand E x))) =
      bellmanObj E v x k' :=
  le_antisymm (csSup_le (Set.Nonempty.image _ ⟨k', hk'⟩)
    (by rintro _ ⟨k, hk, rfl⟩; exact hmax hk))
    (le_csSup ((isCompact_Icc.image_of_continuousOn
      (continuousOn_cashBellman E v (cashOnHand E x))).bddAbove) ⟨k', hk', rfl⟩)

lemma continuous_bellmanVal (v : C(StateSpace E, ℝ)) :
    Continuous (fun x : StateSpace E ↦
      sSup ((fun k' ↦ E.u (cashOnHand E x - k') +
        E.β * ∫ zr, v (nextState E k' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ))) ''
          Set.Icc 0 (min E.kMax (cashOnHand E x)))) := by
  have hb : Continuous (fun x : StateSpace E ↦ min E.kMax (cashOnHand E x)) :=
    continuous_const.min (continuous_cashOnHand E)
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  let K : Set (StateSpace E × ℝ) := {p | p.2 ∈ Set.Icc 0 (min E.kMax (cashOnHand E p.1))}
  have hK_compact : IsCompact K := by
    have heq : K = (Set.univ ×ˢ Set.Icc 0 E.kMax) ∩
        {p : StateSpace E × ℝ | 0 ≤ p.2 ∧ p.2 ≤ min E.kMax (cashOnHand E p.1)} := by
      ext p; simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
        true_and, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans (min_le_left _ _)⟩, h⟩, fun h ↦ h.2⟩
    rw [heq]
    exact (isCompact_univ.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (hb.comp continuous_fst)))
  have hunif : UniformContinuousOn (fun p : StateSpace E × ℝ ↦ bellmanObj E v p.1 p.2) K :=
    hK_compact.uniformContinuousOn_of_continuous (continuousOn_bellmanObj E v)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuous_iff.mp hb x₀ (δ₁ / 2) (half_pos hδ₁)
  refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂, fun {x} hx ↦ ?_⟩
  have hx₁ : dist x x₀ < δ₁ / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx₂ : dist (min E.kMax (cashOnHand E x)) (min E.kMax (cashOnHand E x₀)) < δ₁ / 2 :=
    hδ₂_spec x (lt_of_lt_of_le hx (min_le_right _ _))
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := exists_isMaxOn_bellmanObj E v x₀
  obtain ⟨kx, hkx_mem, hkx_max⟩ := exists_isMaxOn_bellmanObj E v x
  change dist (sSup ((bellmanObj E v x) '' _)) (sSup ((bellmanObj E v x₀) '' _)) < ε
  rw [sSup_bellmanObj_eq E v x hkx_mem hkx_max, sSup_bellmanObj_eq E v x₀ hk₀_mem hk₀_max,
    Real.dist_eq, abs_lt]
  set k₀' := min (min E.kMax (cashOnHand E x)) k₀
  have hk₀'_mem : k₀' ∈ Set.Icc 0 (min E.kMax (cashOnHand E x)) :=
    ⟨le_min (le_min E.hkMax_pos.le (cashOnHand_pos E x).le) hk₀_mem.1, min_le_left _ _⟩
  have hk₀'_dist : dist (x, k₀') (x₀, k₀) < δ₁ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hx₁.trans (half_lt_self hδ₁), ?_⟩
    rw [Real.dist_eq] at hx₂ ⊢; change |k₀' - k₀| < δ₁; dsimp [k₀']
    rcases le_total (min E.kMax (cashOnHand E x)) k₀ with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      have := sub_le_sub_right hk₀_mem.2 (min E.kMax (cashOnHand E x))
      linarith [(abs_lt.mp hx₂).1]
    · rw [min_eq_right hle, sub_self, abs_zero]; exact hδ₁
  have h1 := hδ₁_spec (x, k₀') hk₀'_mem (x₀, k₀) hk₀_mem hk₀'_dist
  set kx' := min (min E.kMax (cashOnHand E x₀)) kx
  have hkx'_mem : kx' ∈ Set.Icc 0 (min E.kMax (cashOnHand E x₀)) :=
    ⟨le_min (le_min E.hkMax_pos.le (cashOnHand_pos E x₀).le) hkx_mem.1, min_le_left _ _⟩
  have hkx'_dist : dist (x₀, kx') (x, kx) < δ₁ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨(dist_comm x₀ x ▸ hx₁).trans (half_lt_self hδ₁), ?_⟩
    rw [Real.dist_eq] at hx₂ ⊢; change |kx' - kx| < δ₁; dsimp [kx']
    rcases le_total (min E.kMax (cashOnHand E x₀)) kx with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      have := sub_le_sub_right hkx_mem.2 (min E.kMax (cashOnHand E x₀))
      linarith [(abs_lt.mp hx₂).2]
    · rw [min_eq_right hle, sub_self, abs_zero]; exact hδ₁
  have h2 := hδ₁_spec (x₀, kx') hkx'_mem (x, kx) hkx_mem hkx'_dist
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hle1 : bellmanObj E v x k₀' ≤ bellmanObj E v x kx := hkx_max hk₀'_mem
  have hle2 : bellmanObj E v x₀ kx' ≤ bellmanObj E v x₀ k₀ := hk₀_max hkx'_mem
  constructor <;> linarith

/-- Bellman operator `T : C(X, ℝ) → C(X, ℝ)` for `\eqref{eq:bellman}`. -/
@[expose] noncomputable def bellmanOp (v : C(StateSpace E, ℝ)) : C(StateSpace E, ℝ) where
  toFun x := sSup ((fun k' ↦ E.u (cashOnHand E x - k') +
    E.β * ∫ zr, v (nextState E k' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ))) ''
      Set.Icc 0 (min E.kMax (cashOnHand E x)))
  continuous_toFun := continuous_bellmanVal E v

theorem bellmanOp_apply (v : C(StateSpace E, ℝ)) (x : StateSpace E) :
    bellmanOp E v x = sSup ((fun k' ↦ E.u (cashOnHand E x - k') +
      E.β * ∫ zr, v (nextState E k' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ))) ''
        Set.Icc 0 (min E.kMax (cashOnHand E x))) := rfl

private lemma bellmanOp_mono {v w : C(StateSpace E, ℝ)} (hvw : ∀ y, v y ≤ w y)
    (x : StateSpace E) : bellmanOp E v x ≤ bellmanOp E w x := by
  obtain ⟨kv, hkv_mem, hkv_max⟩ := exists_isMaxOn_bellmanObj E v x
  rw [bellmanOp_apply]
  change sSup ((bellmanObj E v x) '' Set.Icc 0 (min E.kMax (cashOnHand E x))) ≤ bellmanOp E w x
  rw [sSup_bellmanObj_eq E v x hkv_mem hkv_max]
  have hint : ∫ zr, v (nextState E kv zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)) ≤
      ∫ zr, w (nextState E kv zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)) :=
    integral_mono (integrable_comp_nextState E v kv) (integrable_comp_nextState E w kv)
      (fun zr ↦ hvw _)
  have hle : bellmanObj E v x kv ≤ bellmanObj E w x kv := by
    unfold bellmanObj
    linarith [mul_le_mul_of_nonneg_left hint E.hβ_pos.le]
  exact hle.trans (le_csSup
    ((isCompact_Icc.image_of_continuousOn
      (continuousOn_cashBellman E w (cashOnHand E x))).bddAbove) ⟨kv, hkv_mem, rfl⟩)

private lemma bellmanOp_add_const (v : C(StateSpace E, ℝ)) (c : ℝ) (x : StateSpace E) :
    bellmanOp E (v + ContinuousMap.const (StateSpace E) c) x = bellmanOp E v x + E.β * c := by
  have hint_eq : ∀ k', ∫ zr, (v + ContinuousMap.const (StateSpace E) c)
      (nextState E k' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)) =
      (∫ zr, v (nextState E k' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ))) + c := by
    intro k'
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    rw [integral_add (integrable_comp_nextState E v k') (integrable_const c)]
    simp [Measure.real, measure_univ]
  have himg : ((fun k' ↦ E.u (cashOnHand E x - k') +
      E.β * ∫ zr, (v + ContinuousMap.const (StateSpace E) c)
        (nextState E k' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ))) ''
        Set.Icc 0 (min E.kMax (cashOnHand E x))) =
      ((fun y ↦ y + E.β * c) '' ((bellmanObj E v x) ''
        Set.Icc 0 (min E.kMax (cashOnHand E x)))) := by
    ext y
    simp only [Set.mem_image, bellmanObj, hint_eq]
    constructor
    · rintro ⟨k', hk', rfl⟩; exact ⟨_, ⟨k', hk', rfl⟩, by ring⟩
    · rintro ⟨_, ⟨k', hk', rfl⟩, rfl⟩; exact ⟨k', hk', by ring⟩
  rw [bellmanOp_apply, himg]
  have hne : ((bellmanObj E v x) '' Set.Icc 0 (min E.kMax (cashOnHand E x))).Nonempty :=
    ⟨bellmanObj E v x 0, 0, ⟨le_rfl, le_min E.hkMax_pos.le (cashOnHand_pos E x).le⟩, rfl⟩
  have hbdd : BddAbove ((bellmanObj E v x) '' Set.Icc 0 (min E.kMax (cashOnHand E x))) :=
    (isCompact_Icc.image_of_continuousOn
      (continuousOn_cashBellman E v (cashOnHand E x))).bddAbove
  exact (Monotone.map_csSup_of_continuousAt (f := fun y ↦ y + E.β * c)
    (continuous_id.add continuous_const).continuousAt
    (fun _ _ h ↦ by linarith) hne hbdd).symm

/-- Blackwell's contraction property: `bellmanOp E` is a `β`-contraction on `C(StateSpace E, ℝ)`. -/
theorem contractingWith_bellmanOp :
    ContractingWith ⟨E.β, E.hβ_pos.le⟩ (bellmanOp E) := by
  refine ⟨E.hβ_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (bellmanOp E v) (bellmanOp E w) ≤ E.β * dist v w
  rw [ContinuousMap.dist_le (mul_nonneg E.hβ_pos.le dist_nonneg)]
  intro x
  have hvw : ∀ y, v y ≤ (w + ContinuousMap.const (StateSpace E) (dist v w)) y := by
    intro y
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    linarith [(abs_le.mp (Real.dist_eq (v y) (w y) ▸ ContinuousMap.dist_apply_le_dist y)).2]
  have hwv : ∀ y, w y ≤ (v + ContinuousMap.const (StateSpace E) (dist v w)) y := by
    intro y
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    rw [dist_comm]
    linarith [(abs_le.mp (Real.dist_eq (w y) (v y) ▸ ContinuousMap.dist_apply_le_dist y)).2]
  have h1 := (bellmanOp_mono E hvw x).trans (bellmanOp_add_const E w (dist v w) x).le
  have h2 := (bellmanOp_mono E hwv x).trans (bellmanOp_add_const E v (dist v w) x).le
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Unique Bellman value function `V ∈ C(X, ℝ)` solving `\eqref{eq:bellman}`. -/
noncomputable def valueFn : C(StateSpace E, ℝ) :=
  (contractingWith_bellmanOp E).fixedPoint (bellmanOp E)

theorem bellmanOp_valueFn : bellmanOp E (valueFn E) = valueFn E :=
  (contractingWith_bellmanOp E).fixedPoint_isFixedPt

private lemma concaveOn_u_Ici : ConcaveOn ℝ (Set.Ici 0) E.u := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab; subst hab; simp
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp only [smul_eq_mul, mul_zero, add_zero]
      have h1 : a * E.u 0 + b * E.u 0 = E.u 0 := by linear_combination E.u 0 * hab
      linarith
    · have h0 : Tendsto (fun n : ℕ ↦ y / ((n : ℝ) + 2)) atTop (nhdsWithin 0 (Set.Ici 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n ↦ div_nonneg hy_pos.le (by positivity)⟩
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0' : Tendsto (fun n : ℕ ↦ a * (y / ((n : ℝ) + 2)) + b * y) atTop
          (nhdsWithin (a * 0 + b * y) (Set.Ici 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n ↦ by
          change 0 ≤ a * (y / ((n : ℝ) + 2)) + b * y; positivity⟩
        refine ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul a).add
          tendsto_const_nhds
      simp only [smul_eq_mul]
      refine le_of_tendsto_of_tendsto'
        (((E.hu_cont 0 le_rfl).tendsto.comp h0).const_mul a |>.add tendsto_const_nhds)
        ((E.hu_cont _ (by change 0 ≤ a * 0 + b * y; positivity)).tendsto.comp h0') fun n ↦ ?_
      have hconc := E.hu_strictConcave.concaveOn.2 (show 0 < y / ((n : ℝ) + 2) by positivity)
        hy_pos ha hb hab
      simpa only [smul_eq_mul, Function.comp_apply] using hconc
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · have h0 : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 2)) atTop (nhdsWithin 0 (Set.Ici 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n ↦ div_nonneg hx_pos.le (by positivity)⟩
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0' : Tendsto (fun n : ℕ ↦ a * x + b * (x / ((n : ℝ) + 2))) atTop
          (nhdsWithin (a * x + b * 0) (Set.Ici 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n ↦ by
          change 0 ≤ a * x + b * (x / ((n : ℝ) + 2)); positivity⟩
        refine tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul b)
      simp only [smul_eq_mul]
      refine le_of_tendsto_of_tendsto'
        (tendsto_const_nhds.add (((E.hu_cont 0 le_rfl).tendsto.comp h0).const_mul b))
        ((E.hu_cont _ (by change 0 ≤ a * x + b * 0; positivity)).tendsto.comp h0') fun n ↦ ?_
      have hconc := E.hu_strictConcave.concaveOn.2 hx_pos
        (show 0 < x / ((n : ℝ) + 2) by positivity) ha hb hab
      simpa only [smul_eq_mul, Function.comp_apply] using hconc
    · exact E.hu_strictConcave.concaveOn.2 hx_pos hy_pos ha hb hab

/-- Constructor for a state `(k, z, r, w) ∈ StateSpace E` from valid coordinates. -/
@[expose] def mkState (k z r w : ℝ) (hk : k ∈ Set.Icc 0 E.kMax) (hz : z ∈ Set.Icc E.zMin E.zMax)
    (hr : r ∈ Set.Icc E.rMin E.rMax) (hw : w ∈ Set.Icc (wMin E) (wMax E)) : StateSpace E :=
  ⟨(k, z, r, w), hk, hz, hr, hw⟩

private lemma wage_clamp_mem (r' : ℝ) :
    wageCurve E (max E.rMin (min E.rMax r')) ∈ Set.Icc (wMin E) (wMax E) :=
  ⟨(strictAntiOn_wageCurve E).antitoneOn
     (lt_of_lt_of_le E.hrMin (clamp_mem E.hr_lt.le).1)
     (E.hrMin.trans E.hr_lt)
     (clamp_mem E.hr_lt.le).2,
   (strictAntiOn_wageCurve E).antitoneOn
     E.hrMin
     (lt_of_lt_of_le E.hrMin (clamp_mem E.hr_lt.le).1)
     (clamp_mem E.hr_lt.le).1⟩

private lemma nextState_eq_mkState {k : ℝ} (hk : k ∈ Set.Icc 0 E.kMax) (zr : ℝ × ℝ) :
    nextState E k zr.1 zr.2 =
      mkState E k (max E.zMin (min E.zMax zr.1)) (max E.rMin (min E.rMax zr.2))
        (wageCurve E (max E.rMin (min E.rMax zr.2))) hk
        (clamp_mem E.hz_lt.le) (clamp_mem E.hr_lt.le) (wage_clamp_mem E zr.2) :=
  Subtype.ext (by simp [nextState, clamp_eq_of_mem hk, mkState])

/-- Concavity of the Bellman value function `k ↦ V(k, z, r, w)` on `[0, kMax]`. -/
theorem valueFn_concaveOn {z r w : ℝ} (hz : z ∈ Set.Icc E.zMin E.zMax)
    (hr : r ∈ Set.Icc E.rMin E.rMax) (hw : w ∈ Set.Icc (wMin E) (wMax E)) :
    ConcaveOn ℝ (Set.Icc 0 E.kMax) (fun k ↦
      if hk : k ∈ Set.Icc 0 E.kMax then valueFn E (mkState E k z r w hk hz hr hw) else 0) := by
  let ConcSet : Set C(StateSpace E, ℝ) :=
    {v | ∀ (z' r' w' : ℝ) (hz' : z' ∈ Set.Icc E.zMin E.zMax)
      (hr' : r' ∈ Set.Icc E.rMin E.rMax) (hw' : w' ∈ Set.Icc (wMin E) (wMax E)),
      ConcaveOn ℝ (Set.Icc 0 E.kMax) (fun k ↦
        if hk : k ∈ Set.Icc 0 E.kMax then v (mkState E k z' r' w' hk hz' hr' hw') else 0)}
  have hclosed : IsClosed ConcSet := by
    refine IsSeqClosed.isClosed fun vn u hvn hu z' r' w' hz' hr' hw' ↦ ?_
    refine ⟨convex_Icc 0 E.kMax, fun k₁ hk₁ k₂ hk₂ a b ha hb hab ↦ ?_⟩
    have hcomb : a * k₁ + b * k₂ ∈ Set.Icc 0 E.kMax :=
      (convex_Icc 0 E.kMax) hk₁ hk₂ ha hb hab
    simp only [smul_eq_mul]
    simp only [dite_eq_left hk₁, dite_eq_left hk₂, dite_eq_left hcomb]
    have ht1 : Tendsto (fun n ↦ vn n (mkState E k₁ z' r' w' hk₁ hz' hr' hw')) atTop
        (nhds (u (mkState E k₁ z' r' w' hk₁ hz' hr' hw'))) :=
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp hu).tendsto_at _
    have ht2 : Tendsto (fun n ↦ vn n (mkState E k₂ z' r' w' hk₂ hz' hr' hw')) atTop
        (nhds (u (mkState E k₂ z' r' w' hk₂ hz' hr' hw'))) :=
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp hu).tendsto_at _
    have ht3 : Tendsto (fun n ↦ vn n (mkState E (a * k₁ + b * k₂) z' r' w' hcomb hz' hr' hw'))
        atTop (nhds (u (mkState E (a * k₁ + b * k₂) z' r' w' hcomb hz' hr' hw'))) :=
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp hu).tendsto_at _
    refine le_of_tendsto_of_tendsto' ((ht1.const_mul a).add (ht2.const_mul b)) ht3 fun n ↦ ?_
    have hconc := (hvn n z' r' w' hz' hr' hw').2 hk₁ hk₂ ha hb hab
    simp only [smul_eq_mul] at hconc
    simpa only [dite_eq_left hk₁, dite_eq_left hk₂, dite_eq_left hcomb] using hconc
  have hmaps : ∀ v ∈ ConcSet, bellmanOp E v ∈ ConcSet := by
    intro v hv z' r' w' hz' hr' hw'
    refine ⟨convex_Icc 0 E.kMax, fun k₁ hk₁ k₂ hk₂ a b ha hb hab ↦ ?_⟩
    have hcomb : a * k₁ + b * k₂ ∈ Set.Icc 0 E.kMax :=
      (convex_Icc 0 E.kMax) hk₁ hk₂ ha hb hab
    simp only [smul_eq_mul]
    simp only [dite_eq_left hk₁, dite_eq_left hk₂, dite_eq_left hcomb]
    set x₁ := mkState E k₁ z' r' w' hk₁ hz' hr' hw'
    set x₂ := mkState E k₂ z' r' w' hk₂ hz' hr' hw'
    set xθ := mkState E (a * k₁ + b * k₂) z' r' w' hcomb hz' hr' hw'
    obtain ⟨k₁', hk₁'_mem, hk₁'_max⟩ := exists_isMaxOn_bellmanObj E v x₁
    obtain ⟨k₂', hk₂'_mem, hk₂'_max⟩ := exists_isMaxOn_bellmanObj E v x₂
    set kθ' := a * k₁' + b * k₂'
    have hcash_aff : cashOnHand E xθ = a * cashOnHand E x₁ + b * cashOnHand E x₂ := by
      simp only [cashOnHand, xθ, x₁, x₂, mkState]
      calc w' * z' + (1 + r') * (a * k₁ + b * k₂)
          = (a + b) * (w' * z') + (1 + r') * (a * k₁ + b * k₂) := by rw [hab, one_mul]
        _ = a * (w' * z' + (1 + r') * k₁) + b * (w' * z' + (1 + r') * k₂) := by ring
    have hkθ'_mem : kθ' ∈ Set.Icc 0 (min E.kMax (cashOnHand E xθ)) := by
      refine ⟨by nlinarith [hk₁'_mem.1, hk₂'_mem.1], le_min ?_ ?_⟩
      · have h1 : k₁' ≤ E.kMax := hk₁'_mem.2.trans (min_le_left _ _)
        have h2 : k₂' ≤ E.kMax := hk₂'_mem.2.trans (min_le_left _ _)
        calc a * k₁' + b * k₂' ≤ a * E.kMax + b * E.kMax := by nlinarith
          _ = E.kMax := by linear_combination E.kMax * hab
      · have h1 : k₁' ≤ cashOnHand E x₁ := hk₁'_mem.2.trans (min_le_right _ _)
        have h2 : k₂' ≤ cashOnHand E x₂ := hk₂'_mem.2.trans (min_le_right _ _)
        rw [hcash_aff]; nlinarith
    have hu_ineq : a * E.u (cashOnHand E x₁ - k₁') + b * E.u (cashOnHand E x₂ - k₂') ≤
        E.u (cashOnHand E xθ - kθ') := by
      have hc_comb : cashOnHand E xθ - kθ' =
          a * (cashOnHand E x₁ - k₁') + b * (cashOnHand E x₂ - k₂') := by
        rw [hcash_aff]; dsimp [kθ']; ring
      rw [hc_comb]
      simpa only [smul_eq_mul] using (concaveOn_u_Ici E).2
        (sub_nonneg.mpr (hk₁'_mem.2.trans (min_le_right _ _)))
        (sub_nonneg.mpr (hk₂'_mem.2.trans (min_le_right _ _))) ha hb hab
    have hk1'_icc : k₁' ∈ Set.Icc 0 E.kMax := ⟨hk₁'_mem.1, hk₁'_mem.2.trans (min_le_left _ _)⟩
    have hk2'_icc : k₂' ∈ Set.Icc 0 E.kMax := ⟨hk₂'_mem.1, hk₂'_mem.2.trans (min_le_left _ _)⟩
    have hkθ'_icc : kθ' ∈ Set.Icc 0 E.kMax := ⟨hkθ'_mem.1, hkθ'_mem.2.trans (min_le_left _ _)⟩
    have hkθ'_icc' : a * k₁' + b * k₂' ∈ Set.Icc 0 E.kMax := hkθ'_icc
    have hv_pt : ∀ zr : ℝ × ℝ,
        a * v (nextState E k₁' zr.1 zr.2) + b * v (nextState E k₂' zr.1 zr.2) ≤
          v (nextState E kθ' zr.1 zr.2) := by
      intro zr
      rw [nextState_eq_mkState E hk1'_icc zr, nextState_eq_mkState E hk2'_icc zr,
        nextState_eq_mkState E hkθ'_icc zr]
      have hconc := (hv (max E.zMin (min E.zMax zr.1)) (max E.rMin (min E.rMax zr.2))
        (wageCurve E (max E.rMin (min E.rMax zr.2))) (clamp_mem E.hz_lt.le)
        (clamp_mem E.hr_lt.le) (wage_clamp_mem E zr.2)).2 hk1'_icc hk2'_icc ha hb hab
      simp only [smul_eq_mul] at hconc
      simpa only [dite_eq_left hk1'_icc, dite_eq_left hk2'_icc, dite_eq_left hkθ'_icc'] using hconc
    have hint_ineq : a * ∫ zr, v (nextState E k₁' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)) +
        b * ∫ zr, v (nextState E k₂' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)) ≤
        ∫ zr, v (nextState E kθ' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)) := by
      have hi1 := integrable_comp_nextState E v k₁'
      have hi2 := integrable_comp_nextState E v k₂'
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi1.const_mul a) (hi2.const_mul b)]
      exact integral_mono ((hi1.const_mul a).add (hi2.const_mul b))
        (integrable_comp_nextState E v kθ') hv_pt
    rw [bellmanOp_apply, bellmanOp_apply, bellmanOp_apply]
    change a * sSup ((bellmanObj E v x₁) '' Set.Icc 0 (min E.kMax (cashOnHand E x₁))) +
        b * sSup ((bellmanObj E v x₂) '' Set.Icc 0 (min E.kMax (cashOnHand E x₂))) ≤
      bellmanOp E v xθ
    rw [sSup_bellmanObj_eq E v x₁ hk₁'_mem hk₁'_max, sSup_bellmanObj_eq E v x₂ hk₂'_mem hk₂'_max]
    have hcomb_obj : a * bellmanObj E v x₁ k₁' + b * bellmanObj E v x₂ k₂' ≤
        bellmanObj E v xθ kθ' := by
      unfold bellmanObj
      nlinarith [E.hβ_pos]
    exact hcomb_obj.trans (le_csSup
      ((isCompact_Icc.image_of_continuousOn
        (continuousOn_cashBellman E v (cashOnHand E xθ))).bddAbove) ⟨kθ', hkθ'_mem, rfl⟩)
  have hzero : (0 : C(StateSpace E, ℝ)) ∈ ConcSet := by
    intro z' r' w' hz' hr' hw'
    refine ⟨convex_Icc 0 E.kMax, fun k₁ hk₁ k₂ hk₂ a b ha hb hab ↦ ?_⟩
    have hcomb : a * k₁ + b * k₂ ∈ Set.Icc 0 E.kMax :=
      (convex_Icc 0 E.kMax) hk₁ hk₂ ha hb hab
    simp only [smul_eq_mul]
    simp only [dite_eq_left hk₁, dite_eq_left hk₂, dite_eq_left hcomb, ContinuousMap.zero_apply,
      mul_zero, add_zero]
    exact le_rfl
  have hlim := (contractingWith_bellmanOp E).tendsto_iterate_fixedPoint (0 : C(StateSpace E, ℝ))
  exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ by
    induction n with
    | zero => exact hzero
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hmaps _ ih) z r w hz hr hw

private lemma strictConcaveOn_u_zero_right {c : ℝ} (hc : 0 < c) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * E.u c + b * E.u 0 < E.u (a * c + b * 0) := by
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hhalf : (1 / 2 : ℝ) * E.u c + (1 / 2 : ℝ) * E.u 0 < E.u (c / 2) := by
    have h1 : (2 / 3 : ℝ) * E.u (3 * c / 4) + (1 / 3 : ℝ) * E.u 0 ≤ E.u (c / 2) := by
      have h := (concaveOn_u_Ici E).2 (show 0 ≤ 3 * c / 4 by linarith) le_rfl
        (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
      convert h using 2; ring
    have h2 : (1 / 2 : ℝ) * E.u (c / 2) + (1 / 2 : ℝ) * E.u c < E.u (3 * c / 4) := by
      have h := E.hu_strictConcave.2 (show 0 < c / 2 by linarith) hc
        (by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      convert h using 2; ring
    linarith
  rcases lt_trichotomy a (1 / 2) with ha_lt | rfl | ha_gt
  · have h := (concaveOn_u_Ici E).2 (show 0 ≤ c / 2 by linarith) le_rfl
      (show 0 ≤ 2 * a by linarith) (show 0 ≤ 1 - 2 * a by linarith) (by ring)
    have h' : (2 * a) * E.u (c / 2) + (1 - 2 * a) * E.u 0 ≤ E.u (a * c + (1 - a) * 0) := by
      convert h using 2; ring
    have hpos_a : 0 < 2 * a := by linarith
    calc a * E.u c + (1 - a) * E.u 0
        = (2 * a) * ((1 / 2 : ℝ) * E.u c + (1 / 2 : ℝ) * E.u 0) + (1 - 2 * a) * E.u 0 := by ring
      _ < (2 * a) * E.u (c / 2) + (1 - 2 * a) * E.u 0 := by nlinarith
      _ ≤ E.u (a * c + (1 - a) * 0) := h'
  · convert hhalf using 2
    · norm_num
    · ring
  · have h := (concaveOn_u_Ici E).2 (show 0 ≤ c / 2 by linarith) (show 0 ≤ c by linarith)
      (show 0 ≤ 2 * (1 - a) by linarith) (show 0 ≤ 1 - 2 * (1 - a) by linarith) (by ring)
    have h' : (2 * (1 - a)) * E.u (c / 2) + (1 - 2 * (1 - a)) * E.u c ≤
        E.u (a * c + (1 - a) * 0) := by
      convert h using 2; ring
    have hpos_b : 0 < 2 * (1 - a) := by linarith
    calc a * E.u c + (1 - a) * E.u 0
        = (2 * (1 - a)) * ((1 / 2 : ℝ) * E.u c + (1 / 2 : ℝ) * E.u 0) +
            (1 - 2 * (1 - a)) * E.u c := by ring
      _ < (2 * (1 - a)) * E.u (c / 2) + (1 - 2 * (1 - a)) * E.u c := by nlinarith
      _ ≤ E.u (a * c + (1 - a) * 0) := h'

private lemma strictConcaveOn_u_Ici : StrictConcaveOn ℝ (Set.Ici 0) E.u := by
  refine ⟨convex_Ici 0, fun c₁ hc₁ c₂ hc₂ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
  · rcases eq_or_lt_of_le hc₂ with rfl | hc₂_pos
    · exact absurd rfl hne
    · have h := strictConcaveOn_u_zero_right E hc₂_pos hb ha (by linarith)
      convert h using 1
      · ring
      · congr 1; ring
  · rcases eq_or_lt_of_le hc₂ with rfl | hc₂_pos
    · exact strictConcaveOn_u_zero_right E hc₁_pos ha hb hab
    · have h := E.hu_strictConcave.2 hc₁_pos hc₂_pos hne ha hb hab
      simpa only [smul_eq_mul] using h

private lemma concaveOn_bellmanIntegral_valueFn :
    ConcaveOn ℝ (Set.Icc 0 E.kMax) (fun k' ↦
      ∫ zr, valueFn E (nextState E k' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ))) := by
  refine ⟨convex_Icc 0 E.kMax, fun k₁ hk₁ k₂ hk₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a * k₁ + b * k₂ ∈ Set.Icc 0 E.kMax :=
    (convex_Icc 0 E.kMax) hk₁ hk₂ ha hb hab
  simp only [smul_eq_mul]
  have hi1 := integrable_comp_nextState E (valueFn E) k₁
  have hi2 := integrable_comp_nextState E (valueFn E) k₂
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi1.const_mul a) (hi2.const_mul b)]
  refine integral_mono ((hi1.const_mul a).add (hi2.const_mul b))
    (integrable_comp_nextState E (valueFn E) (a * k₁ + b * k₂)) fun zr ↦ ?_
  rw [nextState_eq_mkState E hk₁ zr, nextState_eq_mkState E hk₂ zr,
    nextState_eq_mkState E hcomb zr]
  have hconc := (valueFn_concaveOn E (clamp_mem E.hz_lt.le (x := zr.1))
    (clamp_mem E.hr_lt.le (x := zr.2)) (wage_clamp_mem E zr.2)).2 hk₁ hk₂ ha hb hab
  simp only [smul_eq_mul] at hconc
  simpa only [dite_eq_left hk₁, dite_eq_left hk₂, dite_eq_left hcomb] using hconc

private lemma strictConcaveOn_bellmanObj (x : StateSpace E) :
    StrictConcaveOn ℝ (Set.Icc 0 (min E.kMax (cashOnHand E x)))
      (bellmanObj E (valueFn E) x) := by
  refine ⟨convex_Icc 0 (min E.kMax (cashOnHand E x)), fun k₁ hk₁ k₂ hk₂ hne a b ha hb hab ↦ ?_⟩
  simp only [bellmanObj, smul_eq_mul]
  have hc1 : cashOnHand E x - k₁ ∈ Set.Ici 0 := sub_nonneg.mpr (hk₁.2.trans (min_le_right _ _))
  have hc2 : cashOnHand E x - k₂ ∈ Set.Ici 0 := sub_nonneg.mpr (hk₂.2.trans (min_le_right _ _))
  have hu := (strictConcaveOn_u_Ici E).2 hc1 hc2 (fun h ↦ hne (by linarith)) ha hb hab
  have hu' : a * E.u (cashOnHand E x - k₁) + b * E.u (cashOnHand E x - k₂) <
      E.u (cashOnHand E x - (a * k₁ + b * k₂)) := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    convert hu using 2; ring
  have hv := (concaveOn_bellmanIntegral_valueFn E).2
    ⟨hk₁.1, hk₁.2.trans (min_le_left _ _)⟩ ⟨hk₂.1, hk₂.2.trans (min_le_left _ _)⟩
    ha.le hb.le hab
  simp only [smul_eq_mul] at hv
  nlinarith [E.hβ_pos]

/-- Unique optimal next-period asset choice `g(x) ∈ [0, min(kMax, cashOnHand(x))]`. -/
noncomputable def savingsPolicy (x : StateSpace E) : ℝ :=
  Classical.choose (exists_isMaxOn_bellmanObj E (valueFn E) x)

theorem savingsPolicy_mem_Icc (x : StateSpace E) :
    savingsPolicy E x ∈ Set.Icc 0 (min E.kMax (cashOnHand E x)) :=
  (Classical.choose_spec (exists_isMaxOn_bellmanObj E (valueFn E) x)).1

theorem savingsPolicy_isMaxOn (x : StateSpace E) :
    IsMaxOn (fun k' ↦ E.u (cashOnHand E x - k') +
        E.β * ∫ zr, valueFn E (nextState E k' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)))
      (Set.Icc 0 (min E.kMax (cashOnHand E x))) (savingsPolicy E x) :=
  (Classical.choose_spec (exists_isMaxOn_bellmanObj E (valueFn E) x)).2

theorem savingsPolicy_eq_of_isMaxOn {x : StateSpace E} {k' : ℝ}
    (hk' : k' ∈ Set.Icc 0 (min E.kMax (cashOnHand E x)))
    (hmax : IsMaxOn (fun k ↦ E.u (cashOnHand E x - k) +
        E.β * ∫ zr, valueFn E (nextState E k zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)))
      (Set.Icc 0 (min E.kMax (cashOnHand E x))) k') :
    savingsPolicy E x = k' := by
  by_contra hne
  have hmid : (1 / 2 : ℝ) * savingsPolicy E x + (1 / 2 : ℝ) * k' ∈
      Set.Icc 0 (min E.kMax (cashOnHand E x)) :=
    (convex_Icc 0 (min E.kMax (cashOnHand E x))) (savingsPolicy_mem_Icc E x) hk'
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hsc := (strictConcaveOn_bellmanObj E x).2 (savingsPolicy_mem_Icc E x) hk' hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hsc
  have h1 := savingsPolicy_isMaxOn E x hmid
  have h2 := hmax hmid
  dsimp only [Set.mem_ofPred_eq, bellmanObj] at h1 h2 hsc
  linarith

theorem continuous_savingsPolicy : Continuous (savingsPolicy E) := by
  rw [continuous_iff_seqContinuous]
  intro x x₀ hx
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  have hmem : ∀ n, savingsPolicy E (x (φ n)) ∈ Set.Icc 0 E.kMax :=
    fun n ↦ ⟨(savingsPolicy_mem_Icc E _).1, (savingsPolicy_mem_Icc E _).2.trans (min_le_left _ _)⟩
  obtain ⟨kStar, hkStar_icc, ψ, hψ_mono, hkStar_lim⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨ψ, ?_⟩
  have hx_sub : Tendsto (fun n ↦ x (φ (ψ n))) atTop (nhds x₀) :=
    hx.comp (hφ.comp hψ_mono.tendsto_atTop)
  have hb : Continuous (fun y : StateSpace E ↦ min E.kMax (cashOnHand E y)) :=
    continuous_const.min (continuous_cashOnHand E)
  have hkStar_le : kStar ≤ min E.kMax (cashOnHand E x₀) :=
    le_of_tendsto_of_tendsto' hkStar_lim (hb.continuousAt.tendsto.comp hx_sub)
      fun n ↦ (savingsPolicy_mem_Icc E _).2
  have hkStar_mem : kStar ∈ Set.Icc 0 (min E.kMax (cashOnHand E x₀)) := ⟨hkStar_icc.1, hkStar_le⟩
  let S : Set (StateSpace E × ℝ) :=
    {p | p.2 ∈ Set.Icc 0 (min E.kMax (cashOnHand E p.1))}
  let obj : StateSpace E × ℝ → ℝ := fun p ↦ bellmanObj E (valueFn E) p.1 p.2
  have hcont_obj : ContinuousOn obj S := continuousOn_bellmanObj E (valueFn E)
  have hmax : IsMaxOn (bellmanObj E (valueFn E) x₀)
      (Set.Icc 0 (min E.kMax (cashOnHand E x₀))) kStar := by
    intro k' hk'
    let k'_n : ℕ → ℝ := fun n ↦ min (min E.kMax (cashOnHand E (x (φ (ψ n))))) k'
    have hk'_n_mem : ∀ n, (x (φ (ψ n)), k'_n n) ∈ S :=
      fun n ↦ ⟨le_min (le_min E.hkMax_pos.le (cashOnHand_pos E _).le) hk'.1, min_le_left _ _⟩
    have hk'_n_lim : Tendsto k'_n atTop (nhds k') := by
      have h1 := (hb.continuousAt.tendsto.comp hx_sub).min (tendsto_const_nhds (x := k'))
      rwa [min_eq_right hk'.2] at h1
    have hlim_lhs : Tendsto (fun n ↦ obj (x (φ (ψ n)), k'_n n)) atTop (nhds (obj (x₀, k'))) :=
      (hcont_obj (x₀, k') (show (x₀, k') ∈ S from hk')).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hx_sub.prodMk_nhds hk'_n_lim, Filter.Eventually.of_forall hk'_n_mem⟩)
    have hlim_rhs : Tendsto (fun n ↦ obj (x (φ (ψ n)), savingsPolicy E (x (φ (ψ n)))))
        atTop (nhds (obj (x₀, kStar))) :=
      (hcont_obj (x₀, kStar) (show (x₀, kStar) ∈ S from hkStar_mem)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hx_sub.prodMk_nhds hkStar_lim,
           Filter.Eventually.of_forall fun n ↦ savingsPolicy_mem_Icc E _⟩)
    exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs
      fun n ↦ savingsPolicy_isMaxOn E (x (φ (ψ n))) (hk'_n_mem n)
  rwa [savingsPolicy_eq_of_isMaxOn E hkStar_mem hmax]

/-- Optimal consumption policy `c(x) = wz + (1 + r)k - g(x)`. -/
@[expose] noncomputable def consumptionPolicy (x : StateSpace E) : ℝ :=
  cashOnHand E x - savingsPolicy E x

private lemma hasDerivAt_u {c : ℝ} (hc : 0 < c) : HasDerivAt E.u (deriv E.u c) c :=
  ((E.hu_contDiff.differentiableOn (by norm_num)).differentiableAt
    (isOpen_Ioi.mem_nhds hc)).hasDerivAt

private lemma hasDerivAt_deriv_u {c : ℝ} (hc : 0 < c) :
    HasDerivAt (deriv E.u) (deriv (deriv E.u) c) c := by
  have h1 : ContDiffOn ℝ 1 (deriv E.u) (Set.Ioi 0) :=
    E.hu_contDiff.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact ((h1.differentiableOn (by norm_num)).differentiableAt
    (isOpen_Ioi.mem_nhds hc)).hasDerivAt

private lemma continuousOn_deriv_u : ContinuousOn (deriv E.u) (Set.Ioi 0) :=
  fun _ hc ↦ (hasDerivAt_deriv_u E hc).continuousAt.continuousWithinAt

private lemma strictAntiOn_deriv_u : StrictAntiOn (deriv E.u) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_deriv_u E) ?_
  intro c hc
  rw [isOpen_Ioi.interior_eq] at hc
  exact E.hu_deriv2_neg c hc

/-- Optimal consumption is strictly positive at every state `x ∈ StateSpace E` (by the Inada
condition `u'(0) = ∞`). -/
theorem consumptionPolicy_pos (x : StateSpace E) : 0 < consumptionPolicy E x := by
  have hle : savingsPolicy E x ≤ cashOnHand E x :=
    (savingsPolicy_mem_Icc E x).2.trans (min_le_right _ _)
  have hnonneg : 0 ≤ consumptionPolicy E x := sub_nonneg.mpr hle
  rcases eq_or_lt_of_le hnonneg with heq | hpos
  · exfalso
    have hg_eq : savingsPolicy E x = cashOnHand E x := by
      dsimp [consumptionPolicy] at heq; linarith
    set m := cashOnHand E x
    have hm_pos : 0 < m := cashOnHand_pos E x
    have hm_le_kMax : m ≤ E.kMax := by
      rw [← hg_eq]; exact (savingsPolicy_mem_Icc E x).2.trans (min_le_left _ _)
    let W : ℝ → ℝ := fun k' ↦
      E.β * ∫ zr, valueFn E (nextState E k' zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ))
    have hW_conc : ConcaveOn ℝ (Set.Icc 0 E.kMax) W :=
      (concaveOn_bellmanIntegral_valueFn E).smul E.hβ_pos.le
    set slopeBound := max 1 ((W m - W 0) / m) + 1
    have h0 : ∀ᶠ c in nhdsWithin 0 (Set.Ioi 0), slopeBound < deriv E.u c :=
      E.hu_inada_zero.eventually_gt_atTop slopeBound
    have h_lt_m : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0), c < m :=
      nhdsWithin_le_nhds (Iio_mem_nhds hm_pos)
    have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨c, ⟨hc_gt, hc_lt_m⟩, hc_pos⟩ := ((h0.and h_lt_m).and self_mem_nhdsWithin).exists
    obtain ⟨ξ, hξ, hslope_u⟩ := exists_hasDerivAt_eq_slope E.u (deriv E.u) hc_pos
      (E.hu_cont.mono Set.Icc_subset_Ici_self) (fun y hy ↦ hasDerivAt_u E hy.1)
    have hanti_u : deriv E.u c < deriv E.u ξ := strictAntiOn_deriv_u E hξ.1 hc_pos hξ.2
    rw [sub_zero] at hslope_u
    have hu_diff : c * slopeBound < E.u c - E.u 0 := by
      have h1 := (lt_div_iff₀ hc_pos).mp (hslope_u ▸ (hc_gt.trans hanti_u))
      linarith [mul_comm c slopeBound]
    have hW_ineq : W m - W (m - c) ≤ c * ((W m - W 0) / m) := by
      have ha : 0 ≤ 1 - c / m := sub_nonneg.mpr ((div_le_one hm_pos).mpr hc_lt_m.le)
      have hb : 0 ≤ c / m := div_nonneg hc_pos.le hm_pos.le
      have hab : (1 - c / m) + c / m = 1 := sub_add_cancel 1 (c / m)
      have hcomb : (1 - c / m) * m + (c / m) * 0 = m - c := by
        field_simp [hm_pos.ne']; ring
      have hconc := hW_conc.2 ⟨hm_pos.le, hm_le_kMax⟩ ⟨le_rfl, E.hkMax_pos.le⟩ ha hb hab
      simp only [smul_eq_mul] at hconc
      rw [hcomb] at hconc
      have hmul : (1 - c / m) * W m + (c / m) * W 0 = W m - c * ((W m - W 0) / m) := by
        field_simp [hm_pos.ne']; ring
      linarith
    have hsb : (W m - W 0) / m < slopeBound :=
      lt_of_le_of_lt (le_max_right 1 _) (lt_add_one _)
    have hstrict : bellmanObj E (valueFn E) x m < bellmanObj E (valueFn E) x (m - c) := by
      change E.u (m - m) + W m < E.u (m - (m - c)) + W (m - c)
      rw [sub_self, sub_sub_cancel]
      nlinarith [mul_lt_mul_of_pos_left hsb hc_pos]
    have hmc_mem : m - c ∈ Set.Icc 0 (min E.kMax m) :=
      ⟨by linarith, le_min (by linarith) (by linarith)⟩
    have hopt : bellmanObj E (valueFn E) x (m - c) ≤
        bellmanObj E (valueFn E) x (savingsPolicy E x) :=
      savingsPolicy_isMaxOn E x hmc_mem
    rw [hg_eq] at hopt
    linarith
  · exact hpos

/-- Compactness of `StateSpace E` yields a uniform positive lower bound `cMin > 0` on
optimal consumption. -/
theorem exists_minConsumption_pos :
    ∃ cMin > 0, ∀ x, cMin ≤ consumptionPolicy E x := by
  have hcont : Continuous (consumptionPolicy E) :=
    (continuous_cashOnHand E).sub (continuous_savingsPolicy E)
  obtain ⟨x₀, _, hx₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  exact ⟨consumptionPolicy E x₀, consumptionPolicy_pos E x₀, fun x ↦ hx₀_min (Set.mem_univ x)⟩

private lemma cashOnHand_monotone : Monotone (cashOnHand E) := by
  intro x₁ x₂ hle
  unfold cashOnHand
  have hw₁ : 0 ≤ x₁.1.2.2.2 := (wMin_pos E).le.trans x₁.2.2.2.2.1
  have hz₁ : 0 ≤ x₁.1.2.1 := E.hzMin_pos.le.trans x₁.2.2.1.1
  have hr₁ : 0 ≤ 1 + x₁.1.2.2.1 := by linarith [E.hd_lt_one, E.hrMin, x₁.2.2.2.1.1]
  have hr_le : 1 + x₁.1.2.2.1 ≤ 1 + x₂.1.2.2.1 := by linarith [hle.2.2.1]
  have hk₁ : 0 ≤ x₁.1.1 := x₁.2.1.1
  have hprod1 : x₁.1.2.2.2 * x₁.1.2.1 ≤ x₂.1.2.2.2 * x₂.1.2.1 :=
    mul_le_mul hle.2.2.2 hle.2.1 hz₁ (hw₁.trans hle.2.2.2)
  have hprod2 : (1 + x₁.1.2.2.1) * x₁.1.1 ≤ (1 + x₂.1.2.2.1) * x₂.1.1 :=
    mul_le_mul hr_le hle.1 hk₁ (hr₁.trans hr_le)
  linarith

/-- Topkis monotonicity of the optimal savings policy `g : StateSpace E → ℝ` on `(X, ≤)`. -/
theorem savingsPolicy_monotone : Monotone (savingsPolicy E) := by
  intro x₁ x₂ hle
  have hm_le : cashOnHand E x₁ ≤ cashOnHand E x₂ := cashOnHand_monotone E hle
  rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
  · have hmax : IsMaxOn (bellmanObj E (valueFn E) x₁)
        (Set.Icc 0 (min E.kMax (cashOnHand E x₁))) (savingsPolicy E x₂) := by
      intro k hk
      have h2 := savingsPolicy_isMaxOn E x₂ (hm_eq ▸ hk)
      dsimp only [bellmanObj]
      rw [hm_eq]
      exact h2
    exact (savingsPolicy_eq_of_isMaxOn E (hm_eq ▸ savingsPolicy_mem_Icc E x₂) hmax).le
  · set m₁ := cashOnHand E x₁
    set m₂ := cashOnHand E x₂
    have hc₁ : 0 < m₁ - savingsPolicy E x₁ := consumptionPolicy_pos E x₁
    have hc₂ : 0 < m₂ - savingsPolicy E x₂ := consumptionPolicy_pos E x₂
    set c₀ := min (m₁ - savingsPolicy E x₁) (m₂ - savingsPolicy E x₂)
    have hc₀ : 0 < c₀ := lt_min hc₁ hc₂
    set bHi := m₁ - c₀ / 2
    have hbHi_lt_m₁ : bHi < m₁ := by dsimp [bHi]; linarith
    have hg₁_le_bHi : savingsPolicy E x₁ ≤ bHi := by
      have : c₀ ≤ m₁ - savingsPolicy E x₁ := min_le_left _ _
      dsimp [bHi]; linarith
    by_cases hg₂_le_bHi : savingsPolicy E x₂ ≤ bHi
    · by_contra! hlt
      set k₁ := savingsPolicy E x₁
      set k₂ := savingsPolicy E x₂
      have hc₁' : 0 < m₁ - k₁ := hc₁
      have hk₁_mem := savingsPolicy_mem_Icc E x₁
      have hk₂_mem := savingsPolicy_mem_Icc E x₂
      have hk₂_in₁ : k₂ ∈ Set.Icc 0 (min E.kMax m₁) :=
        ⟨hk₂_mem.1, le_min (hk₂_mem.2.trans (min_le_left _ _)) (hg₂_le_bHi.trans hbHi_lt_m₁.le)⟩
      have hk₁_in₂ : k₁ ∈ Set.Icc 0 (min E.kMax m₂) :=
        ⟨hk₁_mem.1, le_min (hk₁_mem.2.trans (min_le_left _ _))
          ((hk₁_mem.2.trans (min_le_right _ _)).trans hm_lt.le)⟩
      have hmax₁ := savingsPolicy_isMaxOn E x₁ hk₂_in₁
      have hmax₂ := savingsPolicy_isMaxOn E x₂ hk₁_in₂
      change E.u (m₁ - k₂) +
          E.β * ∫ zr, valueFn E (nextState E k₂ zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)) ≤
        E.u (m₁ - k₁) +
          E.β * ∫ zr, valueFn E (nextState E k₁ zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)) at hmax₁
      change E.u (m₂ - k₁) +
          E.β * ∫ zr, valueFn E (nextState E k₁ zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)) ≤
        E.u (m₂ - k₂) +
          E.β * ∫ zr, valueFn E (nextState E k₂ zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ)) at hmax₂
      have hsum : E.u (m₂ - k₁) - E.u (m₁ - k₁) ≤ E.u (m₂ - k₂) - E.u (m₁ - k₂) := by
        linarith
      let φ : ℝ → ℝ := fun y ↦ E.u (y + (m₂ - m₁)) - E.u y
      have hφ_anti : StrictAntiOn φ (Set.Icc (m₁ - k₁) (m₁ - k₂)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
        · refine ContinuousOn.sub ?_ ?_
          · exact E.hu_cont.comp (continuous_id.add continuous_const).continuousOn
              fun y hy ↦ Set.mem_Ici.2 (by linarith [(Set.mem_Icc.1 hy).1, hc₁', hm_lt])
          · exact E.hu_cont.comp continuousOn_id
              fun y hy ↦ Set.mem_Ici.2 (by linarith [(Set.mem_Icc.1 hy).1, hc₁'])
        · intro y hy
          rw [interior_Icc] at hy
          have hy_pos : 0 < y := by linarith [hy.1, hc₁']
          have hy2_pos : 0 < y + (m₂ - m₁) := by linarith [hy.1, hc₁', hm_lt]
          have hd : HasDerivAt φ (deriv E.u (y + (m₂ - m₁)) * 1 - deriv E.u y) y :=
            ((hasDerivAt_u E hy2_pos).comp y ((hasDerivAt_id y).add_const (m₂ - m₁))).sub
              (hasDerivAt_u E hy_pos)
          rw [hd.deriv, mul_one]
          exact sub_neg.mpr (strictAntiOn_deriv_u E hy_pos hy2_pos (by linarith [hm_lt]))
      have hlt_y : m₁ - k₁ < m₁ - k₂ := sub_lt_sub_left hlt m₁
      have hφ_lt := hφ_anti ⟨le_rfl, hlt_y.le⟩ ⟨hlt_y.le, le_rfl⟩ hlt_y
      dsimp only [φ] at hφ_lt
      have heq₁ : m₁ - k₁ + (m₂ - m₁) = m₂ - k₁ := by ring
      have heq₂ : m₁ - k₂ + (m₂ - m₁) = m₂ - k₂ := by ring
      rw [heq₁, heq₂] at hφ_lt
      linarith
    · exact hg₁_le_bHi.trans (le_of_not_ge hg₂_le_bHi)

private lemma hasDerivAt_of_concaveOn_of_le {g φ : ℝ → ℝ} {a b m₀ d : ℝ}
    (ha : a < m₀) (hb : m₀ < b) (hg : ConcaveOn ℝ (Set.Ioo a b) g)
    (hle : ∀ m ∈ Set.Ioo a b, φ m ≤ g m) (heq : φ m₀ = g m₀)
    (hφ : HasDerivAt φ d m₀) : HasDerivAt g d m₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hφ ⊢
  rw [Metric.tendsto_nhdsWithin_nhds] at hφ ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hφ_ball⟩ := hφ ε hε
  set δ := min δ₁ (min (m₀ - a) (b - m₀))
  have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
  refine ⟨δ, hδ_pos, fun {m} hm_ne hm_dist ↦ ?_⟩
  rw [Real.dist_eq] at hm_dist ⊢
  have hδ_le1 : δ ≤ δ₁ := min_le_left _ _
  have hδ_le2 : δ ≤ m₀ - a := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le3 : δ ≤ b - m₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hm_mem : m ∈ Set.Ioo a b := by
    rw [abs_lt] at hm_dist
    exact ⟨by linarith, by linarith⟩
  have hm_ne' : m ≠ m₀ := hm_ne
  set m' := 2 * m₀ - m
  have hm'_ne : m' ≠ m₀ := by dsimp [m']; intro h; exact hm_ne' (by linarith)
  have hm'_dist : dist m' m₀ < δ₁ := by
    rw [Real.dist_eq]
    have : |m' - m₀| = |m - m₀| := by
      have : m' - m₀ = -(m - m₀) := by dsimp [m']; ring
      rw [this, abs_neg]
    linarith
  have hm'_mem : m' ∈ Set.Ioo a b := by
    rw [abs_lt] at hm_dist
    exact ⟨by linarith, by linarith⟩
  have hconc := hg.2 hm_mem hm'_mem (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) * m + (1 / 2 : ℝ) * m' = m₀ := by dsimp [m']; ring
  simp only [smul_eq_mul] at hconc
  rw [hmid] at hconc
  have hφ1 := hφ_ball hm_ne' (hm_dist.trans_le hδ_le1)
  have hφ2 := hφ_ball hm'_ne hm'_dist
  rw [Real.dist_eq, slope_def_field, abs_sub_lt_iff] at hφ1 hφ2
  rw [slope_def_field, abs_sub_lt_iff]
  have hle_m : φ m ≤ g m := hle m hm_mem
  have hle_m' : φ m' ≤ g m' := hle m' hm'_mem
  rcases lt_trichotomy m m₀ with hlt | rfl | hgt
  · have hsub_neg : m - m₀ < 0 := sub_neg.mpr hlt
    have hsub'_pos : 0 < m' - m₀ := by dsimp [m']; linarith
    have h_upper : (g m - g m₀) / (m - m₀) < d + ε := by
      have hpos_den : 0 < m₀ - m := by linarith
      have h1 : (g m₀ - g m) / (m₀ - m) ≤ (φ m₀ - φ m) / (m₀ - m) :=
        div_le_div_of_nonneg_right (by linarith) hpos_den.le
      have heq_g : (g m - g m₀) / (m - m₀) = (g m₀ - g m) / (m₀ - m) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      have heq_φ : (φ m - φ m₀) / (m - m₀) = (φ m₀ - φ m) / (m₀ - m) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      linarith [hφ1.1]
    have h_lower : d - ε < (g m - g m₀) / (m - m₀) := by
      have h2 : (d - ε) * (m' - m₀) < φ m' - φ m₀ :=
        (lt_div_iff₀ hsub'_pos).mp (by linarith [hφ2.2])
      have : m' - m₀ = -(m - m₀) := by dsimp [m']; ring
      rw [this] at h2
      have h2' : (d - ε) * (m - m₀) > g m - g m₀ := by linarith
      exact (lt_div_iff_of_neg hsub_neg).mpr h2'
    exact ⟨by linarith, by linarith⟩
  · exact absurd rfl hm_ne'
  · have hsub_pos : 0 < m - m₀ := sub_pos.mpr hgt
    have hsub'_neg : m' - m₀ < 0 := by dsimp [m']; linarith
    have h_lower : d - ε < (g m - g m₀) / (m - m₀) := by
      have h1 : (φ m - φ m₀) / (m - m₀) ≤ (g m - g m₀) / (m - m₀) :=
        div_le_div_of_nonneg_right (by linarith) hsub_pos.le
      linarith [hφ1.2]
    have h_upper : (g m - g m₀) / (m - m₀) < d + ε := by
      have h2 : (φ m' - φ m₀) / (m' - m₀) < d + ε := by linarith [hφ2.1]
      have h2' : (d + ε) * (m' - m₀) < φ m' - φ m₀ := (div_lt_iff_of_neg hsub'_neg).mp h2
      have : m' - m₀ = -(m - m₀) := by dsimp [m']; ring
      rw [this] at h2'
      rw [div_lt_iff₀ hsub_pos]
      linarith
    exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_valueFn_nextState {k' z' r' : ℝ}
    (hk' : k' ∈ Set.Ioo 0 E.kMax) (hz' : z' ∈ Set.Icc E.zMin E.zMax)
    (hr' : r' ∈ Set.Icc E.rMin E.rMax) :
    HasDerivAt (fun k ↦ valueFn E (nextState E k z' r'))
      ((1 + r') * deriv E.u (consumptionPolicy E (nextState E k' z' r'))) k' := by
  let W : ℝ → ℝ := fun k ↦
    E.β * ∫ zr, valueFn E (nextState E k zr.1 zr.2) ∂(E.shockLaw : Measure (ℝ × ℝ))
  let Vcash : ℝ → ℝ := fun m ↦
    sSup ((fun k ↦ E.u (m - k) + W k) '' Set.Icc 0 (min E.kMax m))
  have hVcash_conc : ConcaveOn ℝ (Set.Ioi 0) Vcash := by
    refine ⟨convex_Ioi 0, fun m₁ hm₁ m₂ hm₂ a b ha hb hab ↦ ?_⟩
    obtain ⟨k₁, hk₁_mem, hk₁_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, le_rfl, le_min E.hkMax_pos.le hm₁.out.le⟩ (continuousOn_cashBellman E (valueFn E) m₁)
    obtain ⟨k₂, hk₂_mem, hk₂_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, le_rfl, le_min E.hkMax_pos.le hm₂.out.le⟩ (continuousOn_cashBellman E (valueFn E) m₂)
    have hsup1 : Vcash m₁ = E.u (m₁ - k₁) + W k₁ :=
      le_antisymm (csSup_le (Set.Nonempty.image _ ⟨k₁, hk₁_mem⟩)
        (by rintro _ ⟨k, hk, rfl⟩; exact hk₁_max hk))
        (le_csSup ((isCompact_Icc.image_of_continuousOn
          (continuousOn_cashBellman E (valueFn E) m₁)).bddAbove) ⟨k₁, hk₁_mem, rfl⟩)
    have hsup2 : Vcash m₂ = E.u (m₂ - k₂) + W k₂ :=
      le_antisymm (csSup_le (Set.Nonempty.image _ ⟨k₂, hk₂_mem⟩)
        (by rintro _ ⟨k, hk, rfl⟩; exact hk₂_max hk))
        (le_csSup ((isCompact_Icc.image_of_continuousOn
          (continuousOn_cashBellman E (valueFn E) m₂)).bddAbove) ⟨k₂, hk₂_mem, rfl⟩)
    set kθ := a * k₁ + b * k₂
    have hkθ_mem : kθ ∈ Set.Icc 0 (min E.kMax (a * m₁ + b * m₂)) := by
      refine ⟨by nlinarith [hk₁_mem.1, hk₂_mem.1], le_min ?_ ?_⟩
      · have h1 : k₁ ≤ E.kMax := hk₁_mem.2.trans (min_le_left _ _)
        have h2 : k₂ ≤ E.kMax := hk₂_mem.2.trans (min_le_left _ _)
        calc a * k₁ + b * k₂ ≤ a * E.kMax + b * E.kMax := by nlinarith
          _ = E.kMax := by linear_combination E.kMax * hab
      · have h1 : k₁ ≤ m₁ := hk₁_mem.2.trans (min_le_right _ _)
        have h2 : k₂ ≤ m₂ := hk₂_mem.2.trans (min_le_right _ _)
        nlinarith
    have hu_ineq : a * E.u (m₁ - k₁) + b * E.u (m₂ - k₂) ≤ E.u (a * m₁ + b * m₂ - kθ) := by
      have hc_comb : a * m₁ + b * m₂ - kθ = a * (m₁ - k₁) + b * (m₂ - k₂) := by
        dsimp [kθ]; ring
      rw [hc_comb]
      simpa only [smul_eq_mul] using (concaveOn_u_Ici E).2
        (sub_nonneg.mpr (hk₁_mem.2.trans (min_le_right _ _)))
        (sub_nonneg.mpr (hk₂_mem.2.trans (min_le_right _ _))) ha hb hab
    have hW_ineq : a * W k₁ + b * W k₂ ≤ W kθ := by
      have hW_c := (concaveOn_bellmanIntegral_valueFn E).smul E.hβ_pos.le
      simpa only [smul_eq_mul] using hW_c.2
        ⟨hk₁_mem.1, hk₁_mem.2.trans (min_le_left _ _)⟩
        ⟨hk₂_mem.1, hk₂_mem.2.trans (min_le_left _ _)⟩ ha hb hab
    simp only [smul_eq_mul]
    rw [hsup1, hsup2]
    have hcomb : a * (E.u (m₁ - k₁) + W k₁) + b * (E.u (m₂ - k₂) + W k₂) ≤
        E.u (a * m₁ + b * m₂ - kθ) + W kθ := by linarith
    exact hcomb.trans (le_csSup ((isCompact_Icc.image_of_continuousOn
      (continuousOn_cashBellman E (valueFn E) (a * m₁ + b * m₂))).bddAbove) ⟨kθ, hkθ_mem, rfl⟩)
  set y₀ := nextState E k' z' r'
  set m₀ := cashOnHand E y₀
  set g₀ := savingsPolicy E y₀
  have hc₀ : 0 < consumptionPolicy E y₀ := consumptionPolicy_pos E y₀
  have hg₀_lt : g₀ < m₀ := by dsimp [g₀, m₀, consumptionPolicy] at hc₀ ⊢; linarith
  have hg₀_mem : g₀ ∈ Set.Icc 0 E.kMax :=
    ⟨(savingsPolicy_mem_Icc E y₀).1, (savingsPolicy_mem_Icc E y₀).2.trans (min_le_left _ _)⟩
  have hVcash_m₀ : E.u (m₀ - g₀) + W g₀ = Vcash m₀ :=
    (sSup_bellmanObj_eq E (valueFn E) y₀ (savingsPolicy_mem_Icc E y₀)
      (savingsPolicy_isMaxOn E y₀)).symm
  have hVcash_Ioo : ConcaveOn ℝ (Set.Ioo g₀ (m₀ + 1)) Vcash :=
    ⟨convex_Ioo g₀ (m₀ + 1), fun _ hm₁ _ hm₂ a b ha hb hab ↦
      hVcash_conc.2 (lt_of_le_of_lt hg₀_mem.1 hm₁.1) (lt_of_le_of_lt hg₀_mem.1 hm₂.1) ha hb hab⟩
  have hVcash_deriv : HasDerivAt Vcash (deriv E.u (consumptionPolicy E y₀)) m₀ := by
    refine hasDerivAt_of_concaveOn_of_le (φ := fun m ↦ E.u (m - g₀) + W g₀) (a := g₀) (b := m₀ + 1)
      hg₀_lt (lt_add_one m₀) hVcash_Ioo ?_ hVcash_m₀ ?_
    · intro m hm
      have hg₀_feas : g₀ ∈ Set.Icc 0 (min E.kMax m) := ⟨hg₀_mem.1, le_min hg₀_mem.2 hm.1.le⟩
      exact le_csSup ((isCompact_Icc.image_of_continuousOn
        (continuousOn_cashBellman E (valueFn E) m)).bddAbove) ⟨g₀, hg₀_feas, rfl⟩
    · have hsub : HasDerivAt (fun m ↦ m - g₀) 1 m₀ := (hasDerivAt_id m₀).sub_const g₀
      have hcomp := ((hasDerivAt_u E hc₀).comp m₀ hsub).add_const (W g₀)
      refine hcomp.congr_deriv ?_
      dsimp [g₀, m₀, consumptionPolicy]
      ring
  have haff : ∀ᶠ k in nhds k',
      valueFn E (nextState E k z' r') = Vcash (wageCurve E r' * z' + (1 + r') * k) := by
    filter_upwards [isOpen_Ioo.mem_nhds hk'] with k hk
    have heq := nextState_eq_of_mem E ⟨hk.1.le, hk.2.le⟩ hz' hr'
    have hcash : cashOnHand E (nextState E k z' r') = wageCurve E r' * z' + (1 + r') * k := by
      simp [cashOnHand, heq]
    have hval : valueFn E (nextState E k z' r') = bellmanOp E (valueFn E) (nextState E k z' r') :=
      DFunLike.congr_fun (bellmanOp_valueFn E).symm _
    rw [hval, bellmanOp_apply, hcash]
  have hm₀_eq : wageCurve E r' * z' + (1 + r') * k' = m₀ := by
    have heq := nextState_eq_of_mem E ⟨hk'.1.le, hk'.2.le⟩ hz' hr'
    simp [m₀, y₀, cashOnHand, heq]
  have hlin : HasDerivAt (fun k ↦ wageCurve E r' * z' + (1 + r') * k) (1 + r') k' := by
    have h1 : HasDerivAt (fun k ↦ (1 + r') * k + wageCurve E r' * z') ((1 + r') * 1) k' :=
      ((hasDerivAt_id k').const_mul (1 + r')).add_const (wageCurve E r' * z')
    convert h1 using 1
    · ext k; ring
    · ring
  have hcomp : HasDerivAt (fun k ↦ Vcash (wageCurve E r' * z' + (1 + r') * k))
      (deriv E.u (consumptionPolicy E y₀) * (1 + r')) k' := by
    rw [← hm₀_eq] at hVcash_deriv
    exact hVcash_deriv.comp k' hlin
  refine hcomp.congr_of_eventuallyEq haff |>.congr_deriv ?_
  ring

/-- Benveniste–Scheinkman interior Euler equation: whenever optimal savings `g(x)` lies in
`(0, kMax)`, `u'(c(x)) = β E[(1 + r') u'(c(g(x), z', r', W(r')))]`. -/
theorem euler_eq_of_interior {x : StateSpace E}
    (hlo : 0 < savingsPolicy E x) (hhi : savingsPolicy E x < E.kMax) :
    deriv E.u (consumptionPolicy E x) =
      E.β * ∫ zr, (1 + zr.2) *
        deriv E.u (consumptionPolicy E (nextState E (savingsPolicy E x) zr.1 zr.2))
        ∂(E.shockLaw : Measure (ℝ × ℝ)) := by
  set kStar := savingsPolicy E x
  have hc_x : 0 < consumptionPolicy E x := consumptionPolicy_pos E x
  have hkStar_lt_cash : kStar < cashOnHand E x := by
    dsimp [kStar, consumptionPolicy] at hc_x ⊢; linarith
  have hkStar_mem_Ioo : kStar ∈ Set.Ioo 0 (min E.kMax (cashOnHand E x)) :=
    ⟨hlo, lt_min hhi hkStar_lt_cash⟩
  obtain ⟨cMin, hcMin_pos, hcMin_le⟩ := exists_minConsumption_pos E
  let μ : Measure (ℝ × ℝ) := E.shockLaw
  have hsupp_ae : ∀ᵐ zr ∂μ, zr ∈ Set.Icc E.zMin E.zMax ×ˢ Set.Icc E.rMin E.rMax := by
    have hmeas : MeasurableSet (Set.Icc E.zMin E.zMax ×ˢ Set.Icc E.rMin E.rMax) :=
      measurableSet_Icc.prod measurableSet_Icc
    have h1 := (prob_compl_eq_zero_iff (μ := μ) hmeas).mpr E.hshock_supp
    rw [ae_iff]
    convert h1 using 2
  let F : ℝ → ℝ × ℝ → ℝ := fun k' zr ↦ valueFn E (nextState E k' zr.1 zr.2)
  let F' : ℝ → ℝ × ℝ → ℝ := fun k' zr ↦
    (1 + zr.2) * deriv E.u (consumptionPolicy E (nextState E k' zr.1 zr.2))
  let bound : ℝ × ℝ → ℝ := fun _ ↦ (1 + E.rMax) * deriv E.u cMin
  have hF_meas : ∀ᶠ k' in nhds kStar, AEStronglyMeasurable (F k') μ :=
    Filter.Eventually.of_forall fun k' ↦
      ((valueFn E).continuous.comp (continuous_nextState_snd E k')).aestronglyMeasurable
  have hF_int : Integrable (F kStar) μ := integrable_comp_nextState E (valueFn E) kStar
  have hcont_deriv_u_comp : ∀ k', Continuous (fun zr : ℝ × ℝ ↦
      deriv E.u (consumptionPolicy E (nextState E k' zr.1 zr.2))) := by
    intro k'
    refine (continuousOn_deriv_u E).comp_continuous
      (((continuous_cashOnHand E).sub (continuous_savingsPolicy E)).comp
        (continuous_nextState_snd E k')) fun zr ↦ ?_
    exact lt_of_lt_of_le hcMin_pos (hcMin_le _)
  have hF'_meas : AEStronglyMeasurable (F' kStar) μ :=
    (continuous_const.add continuous_snd |>.mul (hcont_deriv_u_comp kStar)).aestronglyMeasurable
  have h_bound : ∀ᵐ zr ∂μ, ∀ k' ∈ Set.Ioo 0 E.kMax, ‖F' k' zr‖ ≤ bound zr := by
    filter_upwards [hsupp_ae] with zr hzr k' _
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · have hr_pos : 0 < 1 + zr.2 := by linarith [E.hd_lt_one, E.hrMin, hzr.2.1]
      have hr_le : 1 + zr.2 ≤ 1 + E.rMax := by linarith [hzr.2.2]
      have hc_ge : cMin ≤ consumptionPolicy E (nextState E k' zr.1 zr.2) := hcMin_le _
      have hu'_pos : 0 < deriv E.u (consumptionPolicy E (nextState E k' zr.1 zr.2)) :=
        E.hu_deriv_pos _ (lt_of_lt_of_le hcMin_pos hc_ge)
      have hu'_le :
          deriv E.u (consumptionPolicy E (nextState E k' zr.1 zr.2)) ≤ deriv E.u cMin := by
        rcases eq_or_lt_of_le hc_ge with heq | hlt
        · rw [← heq]
        · exact (strictAntiOn_deriv_u E hcMin_pos (lt_of_lt_of_le hcMin_pos hc_ge) hlt).le
      exact mul_le_mul hr_le hu'_le hu'_pos.le (by linarith)
    · have hr_pos : 0 < 1 + zr.2 := by linarith [E.hd_lt_one, E.hrMin, hzr.2.1]
      have hu'_pos : 0 < deriv E.u (consumptionPolicy E (nextState E k' zr.1 zr.2)) :=
        E.hu_deriv_pos _ (lt_of_lt_of_le hcMin_pos (hcMin_le _))
      positivity
  have h_diff : ∀ᵐ zr ∂μ, ∀ k' ∈ Set.Ioo 0 E.kMax, HasDerivAt (F · zr) (F' k' zr) k' := by
    filter_upwards [hsupp_ae] with zr hzr k' hk'
    exact hasDerivAt_valueFn_nextState E hk' hzr.1 hzr.2
  have hInt_deriv : HasDerivAt
      (fun k' ↦ ∫ zr, valueFn E (nextState E k' zr.1 zr.2) ∂μ)
      (∫ zr, (1 + zr.2) *
        deriv E.u (consumptionPolicy E (nextState E kStar zr.1 zr.2)) ∂μ) kStar :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩) hF_meas hF_int hF'_meas
      h_bound (integrable_const _) h_diff).2
  have hu_deriv : HasDerivAt (fun k' ↦ E.u (cashOnHand E x - k'))
      (-deriv E.u (consumptionPolicy E x)) kStar := by
    have hsub : HasDerivAt (fun k' ↦ cashOnHand E x - k') (-1) kStar :=
      (hasDerivAt_id kStar).const_sub (cashOnHand E x)
    refine ((hasDerivAt_u E hc_x).comp kStar hsub).congr_deriv ?_
    dsimp [kStar, consumptionPolicy]
    ring
  have hobj_deriv : HasDerivAt (bellmanObj E (valueFn E) x)
      (-deriv E.u (consumptionPolicy E x) +
        E.β * ∫ zr, (1 + zr.2) *
          deriv E.u (consumptionPolicy E (nextState E kStar zr.1 zr.2)) ∂μ) kStar :=
    hu_deriv.add (hInt_deriv.const_mul E.β)
  have hlocMax : IsLocalMax (bellmanObj E (valueFn E) x) kStar := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [isOpen_Ioo.mem_nhds hkStar_mem_Ioo] with k' hk'
    exact savingsPolicy_isMaxOn E x ⟨hk'.1.le, hk'.2.le⟩
  have hzero := hlocMax.hasDerivAt_eq_zero hobj_deriv
  linarith
end Bellman
end Papers.arxiv_2609_33900
