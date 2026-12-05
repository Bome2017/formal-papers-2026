module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Cyril Aubin-Frankowski, Giacomo
   Enrico Sodini, Ulisse Stefanelli, "The Brezis-Ekeland-Nayroles principle in metric spaces:
   time-continuous setting", arXiv:2606.14432, https://arxiv.org/abs/2606.14432v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2606_14432.Dissipation
public import Papers.arxiv_2606_14432.Slopes

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Section 3: Variational Characterization of the Local Slope

This module formalizes the static variational characterization of the local and `μ`-slopes in
metric spaces, together with lower semicontinuity, Kuratowski–Ryll-Nardzewski Borel measurable
maximizer selection, and `δ`-penalized dissipation minimization, for Aubin-Frankowski, Sodini,
and Stefanelli (`arXiv:2606.14432`), in Lean with standard axioms.

Both the unreduced functional `barE` and the reduced functional `reducedE` are parameterized by
`(q μ : ℝ) (φ : U → EReal)` so that they cover simultaneously Section 3 (`μ = μ₀` under
`localSlope φ = muSlope q μ₀ φ`) and Section 6 (arbitrary `μ ≥ 0`).

## Main declarations

* `Papers.«arxiv-2606.14432».barE` and `Papers.«arxiv-2606.14432».reducedE`:
  the unreduced functional `Ē_μ(α, u, v)` and reduced functional `E_μ(α, u)` (extended by `∞`
  for `α < 0`), together with exact `EReal` supremum representation `coe_reducedE_eq_iSup`.
* `Papers.«arxiv-2606.14432».exists_maximizer_barE`:
  attainment of the supremum defining `reducedE` on `effectiveDomain φ`, plus characterization of
  finiteness (`reducedE_eq_top_iff`), antitonicity, convexity, and continuity on `[0, ∞)` and
  `(0, ∞)` in both `α` and `μ`.
* `Papers.«arxiv-2606.14432».lowerSemicontinuous_reducedE`,
  `Papers.«arxiv-2606.14432».measurable_reducedE`,
  `Papers.«arxiv-2606.14432».exists_measurable_maximizer_barE`, and
  `Papers.«arxiv-2606.14432».exists_measurable_maximizer_barE_real`:
  joint lower semicontinuity, Borel measurability, and Borel measurable maximizer selection on
  Polish metric spaces via the Kuratowski–Ryll-Nardzewski theorem.
* `Papers.«arxiv-2606.14432».muSlope_le_iff_forall_barE_le_zero`,
  `Papers.«arxiv-2606.14432».muSlope_le_iff_reducedE_eq_zero`,
  `Papers.«arxiv-2606.14432».reducedE_eq_zero_iff`,
  `Papers.«arxiv-2606.14432».slopeZeroSet`,
  `Papers.«arxiv-2606.14432».mem_domLocalSlope_iff_slopeZeroSet_nonempty`,
  `Papers.«arxiv-2606.14432».isLeast_slopeZeroSet_localSlope`, and
  `Papers.«arxiv-2606.14432».isMinOn_psiStar_slopeZeroSet_iff`:
  variational characterizations of `muSlope` and `localSlope`.
* `Papers.«arxiv-2606.14432».exists_minimizer_penalized_psiStar`,
  `Papers.«arxiv-2606.14432».tendsto_penalized_minimizer_localSlope`, and
  `Papers.«arxiv-2606.14432».tendsto_penalized_minimizer_localSlope_seq`:
  existence, uniqueness, and convergence as `δ → 0⁺` of unconstrained `δ`-penalized minimizers.

## Source correspondence

* `AFSS26.tex`, Section 3 (`\label{sec:var}`, lines 544–587) and
  Section 6 (lines 1277–1289), Lemma 3.1 (`\label{lemma:v}`, equation `\eqref{eq:argmax}`):
  `barE`, `reducedE`, `coe_reducedE_eq_iSup`, `exists_maximizer_barE`, `reducedE_eq_top_iff`,
  `antitoneOn_reducedE_left`, `antitoneOn_reducedE_mu`, `convexOn_reducedE_toReal_left`,
  `convexOn_reducedE_toReal_mu`, `continuousOn_reducedE_toReal_Ioi_left`,
  `continuousOn_reducedE_toReal_Ioi_mu`.
* Proposition 3.2 (`\label{lemma:lsc}`, lines 589–617):
  `lowerSemicontinuous_reducedE`, `lowerSemicontinuous_reducedE_Ici`, `measurable_reducedE`,
  `exists_measurable_maximizer_barE`, `exists_measurable_maximizer_barE_real`.
* Equations `(3.2)`–`(3.4)` (`\eqref{eq:compare}`, `\eqref{eq:max}`, `\eqref{eq:strong}`),
  `(6.6)` (`\eqref{eq:emu}`), and Proposition 3.3 (`\label{prop:char}`, lines 619–658 & 1290–1292):
  `muSlope_le_iff_forall_barE_le_zero`, `muSlope_le_iff_reducedE_eq_zero`, `reducedE_eq_zero_iff`,
  `localSlope_le_iff_forall_barE_le_zero`, `localSlope_le_iff_reducedE_eq_zero`,
  `reducedE_eq_zero_iff_localSlope_le`, `slopeZeroSet`,
  `mem_domLocalSlope_iff_slopeZeroSet_nonempty`, `isLeast_slopeZeroSet_localSlope`,
  `isMinOn_psiStar_slopeZeroSet_localSlope`, `isMinOn_psiStar_slopeZeroSet_iff`.
* Proposition 3.4 (`\label{prop:pen}`, lines 660–709):
  `exists_minimizer_penalized_psiStar`, `existsUnique_minimizer_penalized_psiStar`,
  `tendsto_penalized_minimizer_localSlope`, `tendsto_penalized_minimizer_localSlope_seq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14432

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section UnreducedAndReducedFunctionals

/-- The unreduced `μ`-penalized slope functional
`-α * dist u v + φ(u) - φ(v) - μ * dist(u, v) ^ q`, extended by `⊤` when `φ u = ⊤` and by `⊥`
when `φ u ≠ ⊤` and `φ v = ⊤`. -/
@[expose]
def barE {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) (α : ℝ) (u v : U) : EReal :=
  if φ u = ⊤ then ⊤
  else if φ v = ⊤ then ⊥
  else (((-α * dist u v + (φ u).toReal - (φ v).toReal - μ * dist u v ^ q : ℝ) : EReal))

/-- Defining formula for `barE`. -/
theorem barE_def {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) (α : ℝ) (u v : U) :
    barE q μ φ α u v =
      if φ u = ⊤ then ⊤
      else if φ v = ⊤ then ⊥
      else (((-α * dist u v + (φ u).toReal - (φ v).toReal - μ * dist u v ^ q : ℝ) : EReal)) :=
  rfl

/-- When `φ u = ⊤`, `barE q μ φ α u v` equals `⊤` for every `v`. -/
@[simp, grind =]
theorem barE_of_left_eq_top {U : Type*} [MetricSpace U] (q μ : ℝ) {φ : U → EReal} (α : ℝ)
    {u : U} (hu : φ u = ⊤) (v : U) :
    barE q μ φ α u v = ⊤ := by
  simp [barE_def, hu]

/-- When `φ u ≠ ⊤` and `φ v = ⊤`, `barE q μ φ α u v` equals `⊥`. -/
@[simp, grind =]
theorem barE_of_right_eq_top {U : Type*} [MetricSpace U] (q μ : ℝ) {φ : U → EReal} (α : ℝ)
    {u v : U} (hu : φ u ≠ ⊤) (hv : φ v = ⊤) :
    barE q μ φ α u v = ⊥ := by
  simp [barE_def, hu, hv]

/-- When `φ u ≠ ⊤` and `φ v ≠ ⊤`, `barE q μ φ α u v` is given by the real difference formula. -/
@[simp, grind =]
theorem barE_of_ne_top {U : Type*} [MetricSpace U] (q μ : ℝ) {φ : U → EReal} (α : ℝ)
    {u v : U} (hu : φ u ≠ ⊤) (hv : φ v ≠ ⊤) :
    barE q μ φ α u v =
      (((-α * dist u v + (φ u).toReal - (φ v).toReal - μ * dist u v ^ q : ℝ) : EReal)) := by
  simp [barE_def, hu, hv]

/-- On the diagonal `v = u` with `φ u ≠ ⊤` and `0 < q`, `barE q μ φ α u u` vanishes. -/
@[grind =]
theorem barE_self {U : Type*} [MetricSpace U] {q : ℝ} (μ : ℝ) {φ : U → EReal} (α : ℝ)
    {u : U} (hu : φ u ≠ ⊤) (hq : 0 < q) :
    barE q μ φ α u u = 0 := by
  rw [barE_of_ne_top q μ α hu hu]
  simp [Real.zero_rpow hq.ne']

/-- For `v ∈ effectiveDomain φ` and any driving energy `φ`, `barE q μ φ α u v` decomposes
unconditionally as `φ u` plus a real perturbation continuous in `(α, u)`. -/
theorem barE_eq_add_of_mem_effectiveDomain {U : Type*} [MetricSpace U] (q μ : ℝ) {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (α : ℝ) (u : U) {v : U} (hv : v ∈ effectiveDomain φ) :
    barE q μ φ α u v =
      φ u + ((-α * dist u v - (φ v).toReal - μ * dist u v ^ q : ℝ) : EReal) := by
  by_cases hu : φ u = ⊤
  · rw [barE_of_left_eq_top q μ α hu, hu, EReal.top_add_coe]
  · rw [barE_of_ne_top q μ α hu ((mem_effectiveDomain_iff φ v).1 hv)]
    have hφu : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu (hφ.ne_bot u)).symm
    conv_rhs => rw [hφu, ← EReal.coe_add]
    congr 1
    ring

/-- The reduced `μ`-penalized slope functional `E_μ(α, u)`, equal to the supremum of
`barE q μ φ α u v` over `v ∈ effectiveDomain φ` for `α ≥ 0` and extended by `∞` for `α < 0`. -/
@[expose]
def reducedE {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) (α : ℝ) (u : U) : ℝ≥0∞ :=
  if α < 0 then ∞
  else (⨆ v ∈ effectiveDomain φ, barE q μ φ α u v).toENNReal

/-- Defining formula for `reducedE`. -/
theorem reducedE_def {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) (α : ℝ) (u : U) :
    reducedE q μ φ α u =
      if α < 0 then ∞
      else (⨆ v ∈ effectiveDomain φ, barE q μ φ α u v).toENNReal :=
  rfl

/-- For `α < 0`, `reducedE q μ φ α u` equals `∞`. -/
@[simp, grind =]
theorem reducedE_of_neg {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) {α : ℝ}
    (hα : α < 0) (u : U) :
    reducedE q μ φ α u = ∞ := by
  simp [reducedE_def, hα]

/-- For `0 ≤ α`, `reducedE q μ φ α u` equals `(⨆ v ∈ effectiveDomain φ, barE q μ φ α u v)`
converted to `ℝ≥0∞`. -/
@[simp, grind =]
theorem reducedE_of_nonneg {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) {α : ℝ}
    (hα : 0 ≤ α) (u : U) :
    reducedE q μ φ α u = (⨆ v ∈ effectiveDomain φ, barE q μ φ α u v).toENNReal := by
  simp [reducedE_def, not_lt.2 hα]

/-- Outside `effectiveDomain φ`, `reducedE q μ φ α u` equals `∞` for every `α : ℝ`. -/
@[grind =]
theorem reducedE_of_eq_top {U : Type*} [MetricSpace U] (q μ : ℝ) {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (α : ℝ) {u : U} (hu : φ u = ⊤) :
    reducedE q μ φ α u = ∞ := by
  rcases lt_or_ge α 0 with hα | hα
  · exact reducedE_of_neg q μ φ hα u
  · rw [reducedE_of_nonneg q μ φ hα u]
    obtain ⟨v₀, hv₀⟩ := hφ.effectiveDomain_nonempty
    have hsup : (⨆ v ∈ effectiveDomain φ, barE q μ φ α u v) = ⊤ :=
      top_unique ((barE_of_left_eq_top q μ α hu v₀).symm.trans_le
        (le_iSup₂ (f := fun v (_ : v ∈ effectiveDomain φ) ↦ barE q μ φ α u v) v₀ hv₀))
    rw [hsup, EReal.toENNReal_top]

/-- Exact `EReal` supremum identity for `reducedE`: when `φ` is a driving energy, `0 < q`, and
`0 ≤ α`, the supremum over `effectiveDomain φ` is nonnegative so `.toENNReal` incurs no
truncation. -/
theorem coe_reducedE_eq_iSup {U : Type*} [MetricSpace U] {q : ℝ} (μ : ℝ) {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) {α : ℝ} (hα : 0 ≤ α) (u : U) :
    ((reducedE q μ φ α u : ℝ≥0∞) : EReal) = ⨆ v ∈ effectiveDomain φ, barE q μ φ α u v := by
  rw [reducedE_of_nonneg q μ φ hα u]
  refine EReal.coe_toENNReal ?_
  by_cases hu : φ u = ⊤
  · obtain ⟨v₀, hv₀⟩ := hφ.effectiveDomain_nonempty
    exact le_iSup₂_of_le v₀ hv₀ (by simp [hu])
  · exact le_iSup₂_of_le u ((mem_effectiveDomain_iff φ u).2 hu) (by rw [barE_self μ α hu hq])

/-- Pointwise bound `barE q μ φ α u v ≤ reducedE q μ φ α u` in `EReal` for `0 ≤ α` and
`v ∈ effectiveDomain φ`. -/
theorem barE_le_coe_reducedE {U : Type*} [MetricSpace U] {q : ℝ} (μ : ℝ) {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) {α : ℝ} (hα : 0 ≤ α) (u : U)
    {v : U} (hv : v ∈ effectiveDomain φ) :
    barE q μ φ α u v ≤ ((reducedE q μ φ α u : ℝ≥0∞) : EReal) := by
  rw [coe_reducedE_eq_iSup μ hφ hq hα u]
  exact le_iSup₂ (f := fun w (_ : w ∈ effectiveDomain φ) ↦ barE q μ φ α u w) v hv

/-- If `v ∈ effectiveDomain φ` achieves `((reducedE q μ φ α u : ℝ≥0∞) : EReal) = barE q μ φ α u v`,
then `v` maximizes `barE q μ φ α u` on `effectiveDomain φ`. -/
theorem isMaxOn_barE_of_coe_reducedE_eq {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) {α : ℝ} (hα : 0 ≤ α) {u v : U}
    (heq : ((reducedE q μ φ α u : ℝ≥0∞) : EReal) = barE q μ φ α u v) :
    IsMaxOn (barE q μ φ α u) (effectiveDomain φ) v :=
  fun _ hw ↦ (barE_le_coe_reducedE μ hφ hq hα u hw).trans_eq heq

/-- Upper bound on `(φ u).toENNReal` in terms of `reducedE q μ φ α u` and distance to any zero
point `u_*` of `φ`. -/
theorem toENNReal_le_reducedE_add {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {α : ℝ} (hα : 0 ≤ α) (u : U)
    {u₀ : U} (hu₀ : φ u₀ = 0) :
    (φ u).toENNReal ≤
      reducedE q μ φ α u + ENNReal.ofReal (α * dist u u₀ + μ * dist u u₀ ^ q) := by
  by_cases hu : φ u = ⊤
  · rw [reducedE_of_eq_top q μ hφ α hu, top_add]
    exact le_top
  · have hu₀_dom : u₀ ∈ effectiveDomain φ := by simp [hu₀]
    have hle := barE_le_coe_reducedE μ hφ hq hα u hu₀_dom
    rw [barE_of_ne_top q μ α hu ((mem_effectiveDomain_iff φ u₀).1 hu₀_dom)] at hle
    have hφu₀ : (φ u₀).toReal = 0 := by simp [hu₀]
    rw [hφu₀, sub_zero] at hle
    rcases eq_or_ne (reducedE q μ φ α u) ∞ with htop | hfin
    · rw [htop, top_add]
      exact le_top
    · have hcoe : ((reducedE q μ φ α u : ℝ≥0∞) : EReal) =
          (((reducedE q μ φ α u).toReal : ℝ) : EReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg]
      rw [hcoe, EReal.coe_le_coe_iff] at hle
      have hpen_nn : 0 ≤ α * dist u u₀ + μ * dist u u₀ ^ q :=
        add_nonneg (mul_nonneg hα dist_nonneg) (mul_nonneg hμ (Real.rpow_nonneg dist_nonneg q))
      have hφu_eq : (φ u).toENNReal = ENNReal.ofReal (φ u).toReal := by
        conv_lhs => rw [← EReal.coe_toReal hu (hφ.ne_bot u), EReal.real_coe_toENNReal]
      rw [hφu_eq, ← ENNReal.ofReal_toReal hfin,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hpen_nn]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Adding a continuous real-valued function to a lower semicontinuous `EReal`-valued function
taking no value `⊥` preserves lower semicontinuity. -/
private lemma lowerSemicontinuous_add_coe_real {X : Type*} [TopologicalSpace X] {f : X → EReal}
    {g : X → ℝ} (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x + (g x : EReal)) := by
  rw [lowerSemicontinuous_iff]
  intro x y hy
  dsimp only at hy
  induction y with
  | bot =>
    refine Eventually.of_forall fun z ↦ lt_of_le_of_ne bot_le (Ne.symm ?_)
    intro h_eq
    rcases EReal.add_eq_bot_iff.1 h_eq with hfb | hgb
    · exact hbot z hfb
    · exact EReal.coe_ne_bot (g z) hgb
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe b =>
    by_cases hfx : f x = ⊤
    · let m : ℝ := b - g x + 1
      have hm_lt : (m : EReal) < f x := hfx ▸ EReal.coe_lt_top m
      have h1 : ∀ᶠ z in 𝓝 x, (m : EReal) < f z := (hf.isOpen_preimage (m : EReal)).mem_nhds hm_lt
      have h2 : ∀ᶠ z in 𝓝 x, g x - 1 < g z :=
        hg.continuousAt.eventually (lt_mem_nhds (sub_one_lt (g x)))
      filter_upwards [h1, h2] with z hz1 hz2
      have hbg : ((b - g z : ℝ) : EReal) < (m : EReal) :=
        EReal.coe_lt_coe_iff.2 (by dsimp [m]; linarith)
      have hlt_fz : ((b - g z : ℝ) : EReal) < f z := hbg.trans hz1
      calc (b : EReal) = ((b - g z + g z : ℝ) : EReal) := by congr 1; ring
        _ = ((b - g z : ℝ) : EReal) + (g z : EReal) := EReal.coe_add _ _
        _ < f z + (g z : EReal) :=
          EReal.add_lt_add_right_coe hlt_fz (g z)
    · have hfx_coe : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hfx (hbot x)).symm
      have hb_lt : b < (f x).toReal + g x := by
        rw [hfx_coe, ← EReal.coe_add] at hy
        exact EReal.coe_lt_coe_iff.1 hy
      let δ : ℝ := ((f x).toReal + g x - b) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have h1_lt : (((f x).toReal - δ : ℝ) : EReal) < f x := by
        conv_rhs => rw [hfx_coe]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      have h1 : ∀ᶠ z in 𝓝 x, (((f x).toReal - δ : ℝ) : EReal) < f z :=
        (hf.isOpen_preimage _).mem_nhds h1_lt
      have h2 : ∀ᶠ z in 𝓝 x, g x - δ < g z :=
        hg.continuousAt.eventually (lt_mem_nhds (by linarith))
      filter_upwards [h1, h2] with z hz1 hz2
      have hbg : ((b - g z : ℝ) : EReal) < (((f x).toReal - δ : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.2 (by dsimp [δ] at hz2 ⊢; linarith)
      have hlt_fz : ((b - g z : ℝ) : EReal) < f z := hbg.trans hz1
      calc (b : EReal) = ((b - g z + g z : ℝ) : EReal) := by congr 1; ring
        _ = ((b - g z : ℝ) : EReal) + (g z : EReal) := EReal.coe_add _ _
        _ < f z + (g z : EReal) := EReal.add_lt_add_right_coe hlt_fz (g z)

/-- Composing a lower semicontinuous `EReal`-valued function with `EReal.toENNReal` preserves
lower semicontinuity. -/
private lemma lowerSemicontinuous_toENNReal {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ (f x).toENNReal) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  change IsClosed {x : X | (f x).toENNReal ≤ y}
  rcases eq_or_ne y ∞ with rfl | hy
  · have hset : {x : X | (f x).toENNReal ≤ ∞} = univ := by ext x; simp
    rw [hset]
    exact isClosed_univ
  · have hset : {x : X | (f x).toENNReal ≤ y} = {x : X | f x ≤ (y : EReal)} := by
      ext x
      simp only [mem_ofPred_eq]
      cases hfx : f x with
      | bot => simp
      | top => simp [hy]
      | coe r =>
        rw [EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal hy, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg, EReal.coe_le_coe_iff]
        exact ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg
    rw [hset]
    exact lowerSemicontinuous_iff_isClosed_preimage.1 hf (y : EReal)

/-- Auxiliary `ℝ≥0∞` minimization functional `α * dist u v + μ * dist u v ^ q + φ(v)` obtained by
cancelling `φ(u)` from `-barE`. -/
private def auxPenalty {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal)
    (α : ℝ) (u v : U) : ℝ≥0∞ :=
  ENNReal.ofReal (α * dist u v + μ * dist u v ^ q) + (φ v).toENNReal

private lemma auxPenalty_eq_toENNReal {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hμ : 0 ≤ μ) {α : ℝ} (hα : 0 ≤ α) (u v : U) :
    auxPenalty q μ φ α u v =
      (φ v + ((α * dist u v + μ * dist u v ^ q : ℝ) : EReal)).toENNReal := by
  dsimp [auxPenalty]
  have hpen : 0 ≤ α * dist u v + μ * dist u v ^ q :=
    add_nonneg (mul_nonneg hα dist_nonneg) (mul_nonneg hμ (Real.rpow_nonneg dist_nonneg q))
  have hcoe : (↑α * ↑(dist u v) + ↑μ * ↑(dist u v ^ q) : EReal) =
      ((α * dist u v + μ * dist u v ^ q : ℝ) : EReal) := by
    push_cast; rfl
  rw [hcoe]
  by_cases hv : φ v = ⊤
  · rw [hv, EReal.top_add_coe, EReal.toENNReal_top, add_top]
  · have hφv : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv (hφ.ne_bot v)).symm
    have hφv_nn : 0 ≤ (φ v).toReal := EReal.coe_le_coe_iff.1 (hφv ▸ hφ.nonneg v)
    rw [hφv, ← EReal.coe_add, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      ENNReal.ofReal_add hφv_nn hpen, add_comm]

private lemma lowerSemicontinuous_auxPenalty {U : Type*} [MetricSpace U] {q μ : ℝ}
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {α : ℝ} (hα : 0 ≤ α)
    (u : U) :
    LowerSemicontinuous (auxPenalty q μ φ α u) := by
  have heq : auxPenalty q μ φ α u =
      fun v ↦ (φ v + ((α * dist u v + μ * dist u v ^ q : ℝ) : EReal)).toENNReal :=
    funext (auxPenalty_eq_toENNReal hφ hμ hα u)
  rw [heq]
  have hcont : Continuous fun v : U ↦ α * dist u v + μ * dist u v ^ q :=
    (continuous_const.mul (continuous_const.dist continuous_id)).add
      (continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
        fun _ ↦ Or.inr hq.le))
  exact lowerSemicontinuous_toENNReal
    (lowerSemicontinuous_add_coe_real hφ.lowerSemicontinuous hφ.ne_bot hcont)

private lemma exists_isMin_auxPenalty {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {α : ℝ} (hα : 0 ≤ α) (u : U) :
    ∃ v ∈ effectiveDomain φ,
      auxPenalty q μ φ α u v < ∞ ∧ ∀ w : U, auxPenalty q μ φ α u v ≤ auxPenalty q μ φ α u w := by
  obtain ⟨u₀, hu₀⟩ := hφ.exists_eq_zero
  let c : ℝ := α * dist u u₀ + μ * dist u u₀ ^ q
  have hc_nn : 0 ≤ c :=
    add_nonneg (mul_nonneg hα dist_nonneg) (mul_nonneg hμ (Real.rpow_nonneg dist_nonneg q))
  let K : Set U := {v : U | φ v ≤ (c : EReal)}
  have hK_comp : IsCompact K := hφ.isCompact_sublevel c
  have hu₀K : u₀ ∈ K := by
    change φ u₀ ≤ (c : EReal)
    rw [hu₀]
    exact EReal.coe_nonneg.2 hc_nn
  have hlsc := lowerSemicontinuous_auxPenalty hφ hq hμ hα u
  obtain ⟨v_min, hv_minK, hmin⟩ :=
    (hlsc.lowerSemicontinuousOn K).exists_isMinOn ⟨u₀, hu₀K⟩ hK_comp
  have hgu₀ : auxPenalty q μ φ α u u₀ = ENNReal.ofReal c := by
    simp [auxPenalty, c, hu₀]
  have hv_le_c : auxPenalty q μ φ α u v_min ≤ ENNReal.ofReal c :=
    (hmin hu₀K).trans_eq hgu₀
  have hv_fin : auxPenalty q μ φ α u v_min < ∞ :=
    hv_le_c.trans_lt ENNReal.ofReal_lt_top
  have hv_dom : v_min ∈ effectiveDomain φ := by
    rw [mem_effectiveDomain_iff]
    intro htop
    have : auxPenalty q μ φ α u v_min = ∞ := by simp [auxPenalty, htop]
    exact hv_fin.ne this
  refine ⟨v_min, hv_dom, hv_fin, fun w ↦ ?_⟩
  by_cases hwK : w ∈ K
  · exact hmin hwK
  · have hcw : (c : EReal) < φ w := lt_of_not_ge hwK
    have hle_φw : ENNReal.ofReal c ≤ (φ w).toENNReal := by
      rw [← EReal.real_coe_toENNReal c]
      exact EReal.toENNReal_le_toENNReal hcw.le
    exact hv_le_c.trans (hle_φw.trans le_add_self)

private lemma coe_reducedE_eq_barE_of_isMin_auxPenalty {U : Type*} [MetricSpace U] {q μ : ℝ}
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {α : ℝ} (hα : 0 ≤ α)
    {u v : U} (hv_dom : v ∈ effectiveDomain φ)
    (hmin : ∀ w : U, auxPenalty q μ φ α u v ≤ auxPenalty q μ φ α u w) :
    IsMaxOn (barE q μ φ α u) (effectiveDomain φ) v ∧
      ((reducedE q μ φ α u : ℝ≥0∞) : EReal) = barE q μ φ α u v := by
  have hv_top : φ v ≠ ⊤ := (mem_effectiveDomain_iff φ v).1 hv_dom
  have hmax : IsMaxOn (barE q μ φ α u) (effectiveDomain φ) v := by
    intro w hw_dom
    dsimp only [Set.mem_ofPred_eq]
    have hw_top : φ w ≠ ⊤ := (mem_effectiveDomain_iff φ w).1 hw_dom
    by_cases hu : φ u = ⊤
    · simp [hu]
    · rw [barE_of_ne_top q μ α hu hw_top, barE_of_ne_top q μ α hu hv_top, EReal.coe_le_coe_iff]
      have hpen_v : 0 ≤ α * dist u v + μ * dist u v ^ q :=
        add_nonneg (mul_nonneg hα dist_nonneg) (mul_nonneg hμ (Real.rpow_nonneg dist_nonneg q))
      have hpen_w : 0 ≤ α * dist u w + μ * dist u w ^ q :=
        add_nonneg (mul_nonneg hα dist_nonneg) (mul_nonneg hμ (Real.rpow_nonneg dist_nonneg q))
      have hφv_nn : 0 ≤ (φ v).toReal :=
        EReal.coe_le_coe_iff.1 ((EReal.coe_toReal hv_top (hφ.ne_bot v)).symm ▸ hφ.nonneg v)
      have hφw_nn : 0 ≤ (φ w).toReal :=
        EReal.coe_le_coe_iff.1 ((EReal.coe_toReal hw_top (hφ.ne_bot w)).symm ▸ hφ.nonneg w)
      have hgv : auxPenalty q μ φ α u v =
          ENNReal.ofReal (α * dist u v + μ * dist u v ^ q + (φ v).toReal) := by
        dsimp [auxPenalty]
        have : (φ v).toENNReal = ENNReal.ofReal (φ v).toReal := by
          conv_lhs => rw [← EReal.coe_toReal hv_top (hφ.ne_bot v), EReal.real_coe_toENNReal]
        rw [this, ← ENNReal.ofReal_add hpen_v hφv_nn]
      have hgw : auxPenalty q μ φ α u w =
          ENNReal.ofReal (α * dist u w + μ * dist u w ^ q + (φ w).toReal) := by
        dsimp [auxPenalty]
        have : (φ w).toENNReal = ENNReal.ofReal (φ w).toReal := by
          conv_lhs => rw [← EReal.coe_toReal hw_top (hφ.ne_bot w), EReal.real_coe_toENNReal]
        rw [this, ← ENNReal.ofReal_add hpen_w hφw_nn]
      have hle := hmin w
      rw [hgv, hgw, ENNReal.ofReal_le_ofReal_iff (add_nonneg hpen_w hφw_nn)] at hle
      linarith
  refine ⟨hmax, le_antisymm ?_ (barE_le_coe_reducedE μ hφ hq hα u hv_dom)⟩
  rw [coe_reducedE_eq_iSup μ hφ hq hα u]
  exact iSup₂_le fun w hw ↦ hmax hw

/-- For every driving energy `φ`, `0 < q`, `0 ≤ μ`, `0 ≤ α`, and `u : U`, the supremum defining
`reducedE q μ φ α u` is attained at some `v ∈ effectiveDomain φ`. -/
theorem exists_maximizer_barE {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {α : ℝ} (hα : 0 ≤ α) (u : U) :
    ∃ v ∈ effectiveDomain φ,
      IsMaxOn (barE q μ φ α u) (effectiveDomain φ) v ∧
        ((reducedE q μ φ α u : ℝ≥0∞) : EReal) = barE q μ φ α u v := by
  obtain ⟨v, hv_dom, -, hmin⟩ := exists_isMin_auxPenalty hφ hq hμ hα u
  exact ⟨v, hv_dom, coe_reducedE_eq_barE_of_isMin_auxPenalty hφ hq hμ hα hv_dom hmin⟩

/-- For `0 ≤ α` (with `0 < q` and `0 ≤ μ`), `reducedE q μ φ α u = ∞` holds if and only if
`u ∉ effectiveDomain φ`. -/
theorem reducedE_eq_top_iff {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {α : ℝ} (hα : 0 ≤ α) (u : U) :
    reducedE q μ φ α u = ∞ ↔ u ∉ effectiveDomain φ := by
  constructor
  · intro htop hu
    obtain ⟨v, hv_dom, -, heq⟩ := exists_maximizer_barE hφ hq hμ hα u
    rw [htop, EReal.coe_ennreal_top,
      barE_of_ne_top q μ α ((mem_effectiveDomain_iff φ u).1 hu)
        ((mem_effectiveDomain_iff φ v).1 hv_dom)] at heq
    exact EReal.coe_ne_top _ heq.symm
  · intro hu
    rw [mem_effectiveDomain_iff, not_not] at hu
    exact reducedE_of_eq_top q μ hφ α hu

/-- For `0 ≤ α` (with `0 < q` and `0 ≤ μ`), `reducedE q μ φ α u ≠ ∞` holds if and only if
`u ∈ effectiveDomain φ`. -/
theorem reducedE_ne_top_iff {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {α : ℝ} (hα : 0 ≤ α) (u : U) :
    reducedE q μ φ α u ≠ ∞ ↔ u ∈ effectiveDomain φ := by
  rw [ne_eq, reducedE_eq_top_iff hφ hq hμ hα u, not_not]

/-- For `0 ≤ α` (with `0 < q` and `0 ≤ μ`), `reducedE q μ φ α u < ∞` holds if and only if
`u ∈ effectiveDomain φ`. -/
theorem reducedE_lt_top_iff {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {α : ℝ} (hα : 0 ≤ α) (u : U) :
    reducedE q μ φ α u < ∞ ↔ u ∈ effectiveDomain φ := by
  rw [lt_top_iff_ne_top, reducedE_ne_top_iff hφ hq hμ hα u]

/-- On `effectiveDomain φ` for `0 ≤ α`, `((reducedE q μ φ α u).toReal : EReal)` coincides with
`((reducedE q μ φ α u : ℝ≥0∞) : EReal)`. -/
theorem coe_reducedE_toReal {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {α : ℝ} (hα : 0 ≤ α)
    {u : U} (hu : u ∈ effectiveDomain φ) :
    (((reducedE q μ φ α u).toReal : ℝ) : EReal) = ((reducedE q μ φ α u : ℝ≥0∞) : EReal) := by
  have hfin : reducedE q μ φ α u ≠ ∞ := (reducedE_ne_top_iff hφ hq hμ hα u).2 hu
  conv_rhs => rw [← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg]

/-- Global antitonicity of `α ↦ reducedE q μ φ α u` on `ℝ`. -/
theorem antitone_reducedE_left {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) (u : U) :
    Antitone (fun α ↦ reducedE q μ φ α u) := by
  intro α₁ α₂ hα
  dsimp only
  rcases lt_or_ge α₁ 0 with h₁ | h₁
  · rw [reducedE_of_neg q μ φ h₁ u]
    exact le_top
  · have h₂ : 0 ≤ α₂ := h₁.trans hα
    rw [reducedE_of_nonneg q μ φ h₁ u, reducedE_of_nonneg q μ φ h₂ u]
    refine EReal.toENNReal_le_toENNReal (iSup₂_mono fun v hv ↦ ?_)
    by_cases hu : φ u = ⊤
    · simp [hu]
    · rw [barE_of_ne_top q μ α₂ hu ((mem_effectiveDomain_iff φ v).1 hv),
        barE_of_ne_top q μ α₁ hu ((mem_effectiveDomain_iff φ v).1 hv), EReal.coe_le_coe_iff]
      have : α₁ * dist u v ≤ α₂ * dist u v := mul_le_mul_of_nonneg_right hα dist_nonneg
      linarith

/-- Antitonicity of `α ↦ reducedE q μ φ α u` on `[0, ∞)`. -/
theorem antitoneOn_reducedE_left {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) (u : U) :
    AntitoneOn (fun α ↦ reducedE q μ φ α u) (Ici 0) :=
  (antitone_reducedE_left q μ φ u).antitoneOn (Ici 0)

/-- Global antitonicity of `μ ↦ reducedE q μ φ α u` on `ℝ`. -/
theorem antitone_reducedE_mu {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal) (α : ℝ) (u : U) :
    Antitone (fun μ ↦ reducedE q μ φ α u) := by
  intro μ₁ μ₂ hμ
  dsimp only
  rcases lt_or_ge α 0 with hα | hα
  · simp [reducedE_of_neg q _ φ hα u]
  · rw [reducedE_of_nonneg q μ₁ φ hα u, reducedE_of_nonneg q μ₂ φ hα u]
    refine EReal.toENNReal_le_toENNReal (iSup₂_mono fun v hv ↦ ?_)
    by_cases hu : φ u = ⊤
    · simp [hu]
    · rw [barE_of_ne_top q μ₂ α hu ((mem_effectiveDomain_iff φ v).1 hv),
        barE_of_ne_top q μ₁ α hu ((mem_effectiveDomain_iff φ v).1 hv), EReal.coe_le_coe_iff]
      have : μ₁ * dist u v ^ q ≤ μ₂ * dist u v ^ q :=
        mul_le_mul_of_nonneg_right hμ (Real.rpow_nonneg dist_nonneg q)
      linarith

/-- Antitonicity of `μ ↦ reducedE q μ φ α u` on `[0, ∞)`. -/
theorem antitoneOn_reducedE_mu {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal) (α : ℝ)
    (u : U) :
    AntitoneOn (fun μ ↦ reducedE q μ φ α u) (Ici 0) :=
  (antitone_reducedE_mu q φ α u).antitoneOn (Ici 0)

/-- Antitonicity of `α ↦ (reducedE q μ φ α u).toReal` on `[0, ∞)` when `u ∈ effectiveDomain φ`. -/
theorem antitoneOn_reducedE_toReal_left {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {u : U} (hu : u ∈ effectiveDomain φ) :
    AntitoneOn (fun α ↦ (reducedE q μ φ α u).toReal) (Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hα
  exact ENNReal.toReal_mono ((reducedE_ne_top_iff hφ hq hμ hα₁ u).2 hu)
    (antitone_reducedE_left q μ φ u hα)

/-- Antitonicity of `μ ↦ (reducedE q μ φ α u).toReal` on `[0, ∞)` when `u ∈ effectiveDomain φ`. -/
theorem antitoneOn_reducedE_toReal_mu {U : Type*} [MetricSpace U] {q : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) {α : ℝ} (hα : 0 ≤ α)
    {u : U} (hu : u ∈ effectiveDomain φ) :
    AntitoneOn (fun μ ↦ (reducedE q μ φ α u).toReal) (Ici 0) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hμ
  exact ENNReal.toReal_mono ((reducedE_ne_top_iff hφ hq hμ₁ hα u).2 hu)
    (antitone_reducedE_mu q φ α u hμ)

/-- Convexity of `α ↦ (reducedE q μ φ α u).toReal` on `[0, ∞)` for `u ∈ effectiveDomain φ`. -/
theorem convexOn_reducedE_toReal_left {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {u : U} (hu : u ∈ effectiveDomain φ) :
    ConvexOn ℝ (Ici 0) (fun α ↦ (reducedE q μ φ α u).toReal) := by
  refine ⟨convex_Ici 0, fun α₁ hα₁ α₂ hα₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hu_top : φ u ≠ ⊤ := (mem_effectiveDomain_iff φ u).1 hu
  let α : ℝ := a • α₁ + b • α₂
  have hα : 0 ≤ α := add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hα₂)
  obtain ⟨v, hv, -, heq⟩ := exists_maximizer_barE hφ hq hμ hα u
  have hv_top : φ v ≠ ⊤ := (mem_effectiveDomain_iff φ v).1 hv
  rw [← coe_reducedE_toReal hφ hq hμ hα hu, barE_of_ne_top q μ α hu_top hv_top,
    EReal.coe_eq_coe_iff] at heq
  have h1 := barE_le_coe_reducedE μ hφ hq hα₁ u hv
  rw [← coe_reducedE_toReal hφ hq hμ hα₁ hu, barE_of_ne_top q μ α₁ hu_top hv_top,
    EReal.coe_le_coe_iff] at h1
  have h2 := barE_le_coe_reducedE μ hφ hq hα₂ u hv
  rw [← coe_reducedE_toReal hφ hq hμ hα₂ hu, barE_of_ne_top q μ α₂ hu_top hv_top,
    EReal.coe_le_coe_iff] at h2
  change (reducedE q μ φ α u).toReal ≤
    a * (reducedE q μ φ α₁ u).toReal + b * (reducedE q μ φ α₂ u).toReal
  have hlin : -α * dist u v + (φ u).toReal - (φ v).toReal - μ * dist u v ^ q =
      a * (-α₁ * dist u v + (φ u).toReal - (φ v).toReal - μ * dist u v ^ q) +
        b * (-α₂ * dist u v + (φ u).toReal - (φ v).toReal - μ * dist u v ^ q) := by
    dsimp [α]
    calc -(a * α₁ + b * α₂) * dist u v + (φ u).toReal - (φ v).toReal - μ * dist u v ^ q
        = -(a * α₁ + b * α₂) * dist u v +
            (a + b) * ((φ u).toReal - (φ v).toReal - μ * dist u v ^ q) := by
              rw [hab, one_mul]; ring
      _ = a * (-α₁ * dist u v + (φ u).toReal - (φ v).toReal - μ * dist u v ^ q) +
            b * (-α₂ * dist u v + (φ u).toReal - (φ v).toReal - μ * dist u v ^ q) := by ring
  rw [heq, hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Convexity of `μ ↦ (reducedE q μ φ α u).toReal` on `[0, ∞)` for `u ∈ effectiveDomain φ`. -/
theorem convexOn_reducedE_toReal_mu {U : Type*} [MetricSpace U] {q : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) {α : ℝ} (hα : 0 ≤ α)
    {u : U} (hu : u ∈ effectiveDomain φ) :
    ConvexOn ℝ (Ici 0) (fun μ ↦ (reducedE q μ φ α u).toReal) := by
  refine ⟨convex_Ici 0, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hu_top : φ u ≠ ⊤ := (mem_effectiveDomain_iff φ u).1 hu
  let μ : ℝ := a • μ₁ + b • μ₂
  have hμ : 0 ≤ μ := add_nonneg (mul_nonneg ha hμ₁) (mul_nonneg hb hμ₂)
  obtain ⟨v, hv, -, heq⟩ := exists_maximizer_barE hφ hq hμ hα u
  have hv_top : φ v ≠ ⊤ := (mem_effectiveDomain_iff φ v).1 hv
  rw [← coe_reducedE_toReal hφ hq hμ hα hu, barE_of_ne_top q μ α hu_top hv_top,
    EReal.coe_eq_coe_iff] at heq
  have h1 := barE_le_coe_reducedE μ₁ hφ hq hα u hv
  rw [← coe_reducedE_toReal hφ hq hμ₁ hα hu, barE_of_ne_top q μ₁ α hu_top hv_top,
    EReal.coe_le_coe_iff] at h1
  have h2 := barE_le_coe_reducedE μ₂ hφ hq hα u hv
  rw [← coe_reducedE_toReal hφ hq hμ₂ hα hu, barE_of_ne_top q μ₂ α hu_top hv_top,
    EReal.coe_le_coe_iff] at h2
  change (reducedE q μ φ α u).toReal ≤
    a * (reducedE q μ₁ φ α u).toReal + b * (reducedE q μ₂ φ α u).toReal
  have hlin : -α * dist u v + (φ u).toReal - (φ v).toReal - μ * dist u v ^ q =
      a * (-α * dist u v + (φ u).toReal - (φ v).toReal - μ₁ * dist u v ^ q) +
        b * (-α * dist u v + (φ u).toReal - (φ v).toReal - μ₂ * dist u v ^ q) := by
    dsimp [μ]
    calc -α * dist u v + (φ u).toReal - (φ v).toReal - (a * μ₁ + b * μ₂) * dist u v ^ q
        = (a + b) * (-α * dist u v + (φ u).toReal - (φ v).toReal) -
            (a * μ₁ + b * μ₂) * dist u v ^ q := by
              rw [hab, one_mul]
      _ = a * (-α * dist u v + (φ u).toReal - (φ v).toReal - μ₁ * dist u v ^ q) +
            b * (-α * dist u v + (φ u).toReal - (φ v).toReal - μ₂ * dist u v ^ q) := by ring
  rw [heq, hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Continuity of `α ↦ (reducedE q μ φ α u).toReal` on `(0, ∞)` when `u ∈ effectiveDomain φ`. -/
theorem continuousOn_reducedE_toReal_Ioi_left {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {u : U} (hu : u ∈ effectiveDomain φ) :
    ContinuousOn (fun α ↦ (reducedE q μ φ α u).toReal) (Ioi 0) :=
  ((convexOn_reducedE_toReal_left hφ hq hμ hu).subset Ioi_subset_Ici_self
    (convex_Ioi 0)).continuousOn isOpen_Ioi

/-- Continuity of `μ ↦ (reducedE q μ φ α u).toReal` on `(0, ∞)` when `u ∈ effectiveDomain φ`. -/
theorem continuousOn_reducedE_toReal_Ioi_mu {U : Type*} [MetricSpace U] {q : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) {α : ℝ} (hα : 0 ≤ α)
    {u : U} (hu : u ∈ effectiveDomain φ) :
    ContinuousOn (fun μ ↦ (reducedE q μ φ α u).toReal) (Ioi 0) :=
  ((convexOn_reducedE_toReal_mu hφ hq hα hu).subset Ioi_subset_Ici_self
    (convex_Ioi 0)).continuousOn isOpen_Ioi

end UnreducedAndReducedFunctionals

section LowerSemicontinuityAndSelection

/-- Joint lower semicontinuity of `(α, u) ↦ reducedE q μ φ α u` on `ℝ × U`. -/
theorem lowerSemicontinuous_reducedE {U : Type*} [MetricSpace U] {q : ℝ} (μ : ℝ) {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) :
    LowerSemicontinuous (fun p : ℝ × U ↦ reducedE q μ φ p.1 p.2) := by
  let S : ℝ × U → EReal := fun p ↦ ⨆ v ∈ effectiveDomain φ, barE q μ φ p.1 p.2 v
  have hS_lsc : LowerSemicontinuous S := by
    refine lowerSemicontinuous_biSup fun v hv ↦ ?_
    have heq : (fun p : ℝ × U ↦ barE q μ φ p.1 p.2 v) =
        fun p : ℝ × U ↦
          φ p.2 + ((-p.1 * dist p.2 v - (φ v).toReal - μ * dist p.2 v ^ q : ℝ) : EReal) :=
      funext fun p ↦ barE_eq_add_of_mem_effectiveDomain q μ hφ p.1 p.2 hv
    rw [heq]
    have hcont : Continuous fun p : ℝ × U ↦
        -p.1 * dist p.2 v - (φ v).toReal - μ * dist p.2 v ^ q :=
      ((continuous_fst.neg.mul (continuous_snd.dist continuous_const)).sub continuous_const).sub
        (continuous_const.mul
          ((continuous_snd.dist continuous_const).rpow_const fun _ ↦ Or.inr hq.le))
    exact lowerSemicontinuous_add_coe_real (hφ.lowerSemicontinuous.comp continuous_snd)
      (fun p ↦ hφ.ne_bot p.2) hcont
  let I : ℝ × U → ℝ≥0∞ := fun p ↦ if p.1 < 0 then ∞ else 0
  have hI_lsc : LowerSemicontinuous I := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    change IsClosed {p : ℝ × U | I p ≤ y}
    rcases eq_or_ne y ∞ with rfl | hy
    · have hset : {p : ℝ × U | I p ≤ ∞} = univ := by ext p; simp
      rw [hset]
      exact isClosed_univ
    · have hset : {p : ℝ × U | I p ≤ y} = Prod.fst ⁻¹' Ici (0 : ℝ) := by
        ext p
        dsimp [I]
        split_ifs with hneg
        · simp [hy, not_le.2 hneg]
        · simp [not_lt.1 hneg]
      rw [hset]
      exact isClosed_Ici.preimage continuous_fst
  have h_eq : (fun p : ℝ × U ↦ reducedE q μ φ p.1 p.2) = fun p ↦ I p ⊔ (S p).toENNReal := by
    ext p
    dsimp [reducedE, I, S]
    split_ifs <;> simp
  rw [h_eq]
  exact hI_lsc.sup (lowerSemicontinuous_toENNReal hS_lsc)

/-- Joint lower semicontinuity of `(α, u) ↦ reducedE q μ φ α u` on `[0, ∞) × U`. -/
theorem lowerSemicontinuous_reducedE_Ici {U : Type*} [MetricSpace U] {q : ℝ} (μ : ℝ)
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 0 < q) :
    LowerSemicontinuous (fun p : Ici (0 : ℝ) × U ↦ reducedE q μ φ p.1 p.2) :=
  (lowerSemicontinuous_reducedE μ hφ hq).comp (continuous_subtype_val.prodMap continuous_id)

/-- Lower semicontinuity of `μ ↦ reducedE q μ φ α u` on `ℝ`. -/
theorem lowerSemicontinuous_reducedE_mu {U : Type*} [MetricSpace U] {q : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (α : ℝ) (u : U) :
    LowerSemicontinuous (fun μ ↦ reducedE q μ φ α u) := by
  rcases lt_or_ge α 0 with hα | hα
  · have : (fun μ ↦ reducedE q μ φ α u) = fun _ ↦ ∞ := funext fun μ ↦ reducedE_of_neg q μ φ hα u
    rw [this]
    exact lowerSemicontinuous_const
  · have heq : (fun μ ↦ reducedE q μ φ α u) =
        fun μ ↦ (⨆ v ∈ effectiveDomain φ, barE q μ φ α u v).toENNReal :=
      funext fun μ ↦ reducedE_of_nonneg q μ φ hα u
    rw [heq]
    refine lowerSemicontinuous_toENNReal (lowerSemicontinuous_biSup fun v hv ↦ ?_)
    have hbar : (fun μ : ℝ ↦ barE q μ φ α u v) =
        fun μ ↦ φ u + ((-α * dist u v - (φ v).toReal - μ * dist u v ^ q : ℝ) : EReal) :=
      funext fun μ ↦ barE_eq_add_of_mem_effectiveDomain q μ hφ α u hv
    rw [hbar]
    have hcont : Continuous fun μ : ℝ ↦ -α * dist u v - (φ v).toReal - μ * dist u v ^ q :=
      continuous_const.sub (continuous_id.mul continuous_const)
    exact lowerSemicontinuous_add_coe_real lowerSemicontinuous_const (fun _ ↦ hφ.ne_bot u) hcont

/-- Any real function on `[0, ∞)` that is antitone on `[0, ∞)`, continuous on `(0, ∞)`, and lower
semicontinuous on `[0, ∞)` is continuous on all of `[0, ∞)`. -/
private lemma continuousOn_Ici_of_antitoneOn_of_lsc {f : ℝ → ℝ} (hant : AntitoneOn f (Ici 0))
    (hcont : ContinuousOn f (Ioi 0)) (hlsc : LowerSemicontinuousOn f (Ici 0)) :
    ContinuousOn f (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl | hx_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hl := hlsc 0 self_mem_Ici (f 0 - ε) (by linarith)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hl
    obtain ⟨δ, hδ, hball⟩ := hl
    refine ⟨δ, hδ, fun y hy_mem hy_dist ↦ ?_⟩
    have hlow : f 0 - ε < f y := hball hy_dist hy_mem
    have hhigh : f y ≤ f 0 := hant self_mem_Ici hy_mem hy_mem
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · exact (hcont.continuousAt (isOpen_Ioi.mem_nhds hx_pos)).continuousWithinAt

/-- Continuity of `α ↦ (reducedE q μ φ α u).toReal` on all of `[0, ∞)` when
`u ∈ effectiveDomain φ`. -/
theorem continuousOn_reducedE_toReal_Ici_left {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {u : U} (hu : u ∈ effectiveDomain φ) :
    ContinuousOn (fun α ↦ (reducedE q μ φ α u).toReal) (Ici 0) := by
  refine continuousOn_Ici_of_antitoneOn_of_lsc
    (antitoneOn_reducedE_toReal_left hφ hq hμ hu)
    (continuousOn_reducedE_toReal_Ioi_left hφ hq hμ hu) ?_
  intro α hα b hb
  rcases lt_or_ge b 0 with hb0 | hb0
  · exact Eventually.of_forall fun _ ↦ hb0.trans_le ENNReal.toReal_nonneg
  · have hfin_α : reducedE q μ φ α u ≠ ∞ := (reducedE_ne_top_iff hφ hq hμ hα u).2 hu
    have hlt_enn : ENNReal.ofReal b < reducedE q μ φ α u :=
      (ENNReal.ofReal_lt_iff_lt_toReal hb0 hfin_α).2 hb
    have hlsc_α : LowerSemicontinuous (fun x : ℝ ↦ reducedE q μ φ x u) :=
      (lowerSemicontinuous_reducedE μ hφ hq).comp (continuous_id.prodMk continuous_const)
    have hev := (hlsc_α.lowerSemicontinuousOn (Ici 0)) α hα (ENNReal.ofReal b) hlt_enn
    refine hev.mp (eventually_nhdsWithin_of_forall fun x hx hlt ↦ ?_)
    exact (ENNReal.ofReal_lt_iff_lt_toReal hb0 ((reducedE_ne_top_iff hφ hq hμ hx u).2 hu)).1 hlt

/-- Continuity of `μ ↦ (reducedE q μ φ α u).toReal` on all of `[0, ∞)` when
`u ∈ effectiveDomain φ`. -/
theorem continuousOn_reducedE_toReal_Ici_mu {U : Type*} [MetricSpace U] {q : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) {α : ℝ} (hα : 0 ≤ α)
    {u : U} (hu : u ∈ effectiveDomain φ) :
    ContinuousOn (fun μ ↦ (reducedE q μ φ α u).toReal) (Ici 0) := by
  refine continuousOn_Ici_of_antitoneOn_of_lsc
    (antitoneOn_reducedE_toReal_mu hφ hq hα hu)
    (continuousOn_reducedE_toReal_Ioi_mu hφ hq hα hu) ?_
  intro μ hμ b hb
  rcases lt_or_ge b 0 with hb0 | hb0
  · exact Eventually.of_forall fun _ ↦ hb0.trans_le ENNReal.toReal_nonneg
  · have hfin_μ : reducedE q μ φ α u ≠ ∞ := (reducedE_ne_top_iff hφ hq hμ hα u).2 hu
    have hlt_enn : ENNReal.ofReal b < reducedE q μ φ α u :=
      (ENNReal.ofReal_lt_iff_lt_toReal hb0 hfin_μ).2 hb
    have hev := ((lowerSemicontinuous_reducedE_mu hφ α u).lowerSemicontinuousOn (Ici 0))
      μ hμ (ENNReal.ofReal b) hlt_enn
    refine hev.mp (eventually_nhdsWithin_of_forall fun x hx hlt ↦ ?_)
    exact (ENNReal.ofReal_lt_iff_lt_toReal hb0 ((reducedE_ne_top_iff hφ hq hx hα u).2 hu)).1 hlt

/-- Joint Borel measurability of `(α, u) ↦ reducedE q μ φ α u` on `ℝ × U`. -/
theorem measurable_reducedE {U : Type*} [MetricSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace U] {q : ℝ} (μ : ℝ) {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) :
    Measurable (fun p : ℝ × U ↦ reducedE q μ φ p.1 p.2) :=
  (lowerSemicontinuous_reducedE μ hφ hq).measurable

/-- Joint Borel measurability of `(α, u) ↦ reducedE q μ φ α u` on `[0, ∞) × U`. -/
theorem measurable_reducedE_Ici {U : Type*} [MetricSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace U] {q : ℝ} (μ : ℝ) {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) :
    Measurable (fun p : Ici (0 : ℝ) × U ↦ reducedE q μ φ p.1 p.2) :=
  (lowerSemicontinuous_reducedE_Ici μ hφ hq).measurable

/-- Borel measurable maximizer selector on `[0, ∞) × U`: on a complete separable metric space
equipped with its Borel σ-algebra, there exists a Borel map `v_hat : Ici (0 : ℝ) × U → U` taking
values in `effectiveDomain φ` that attains `reducedE q μ φ` everywhere. -/
theorem exists_measurable_maximizer_barE {U : Type*} [MetricSpace U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U] [MeasurableSpace U] [BorelSpace U] {q μ : ℝ}
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) :
    ∃ v_hat : Ici (0 : ℝ) × U → U,
      Measurable v_hat ∧
        (∀ p, v_hat p ∈ effectiveDomain φ) ∧
        ∀ p : Ici (0 : ℝ) × U,
          ((reducedE q μ φ p.1 p.2 : ℝ≥0∞) : EReal) = barE q μ φ p.1 p.2 (v_hat p) := by
  let Z := Ici (0 : ℝ) × U
  let G : Z → U → ℝ≥0∞ := fun p v ↦ auxPenalty q μ φ p.1.1 p.2 v
  let g_univ : Z → ℝ≥0∞ := fun p ↦ ⨅ v : U, G p v
  let M : Z → Set U := fun p ↦ {v : U | G p v ≤ g_univ p}
  have hG_cont_param : ∀ {v : U}, v ∈ effectiveDomain φ → Continuous fun p : Z ↦ G p v := by
    intro v _
    dsimp [G, auxPenalty]
    have h1 : Continuous fun p : Z ↦ (p.1 : ℝ) * dist p.2 v + μ * dist p.2 v ^ q :=
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_snd.dist continuous_const)).add
        (continuous_const.mul
          ((continuous_snd.dist continuous_const).rpow_const fun _ ↦ Or.inr hq.le))
    exact (ENNReal.continuous_ofReal.comp h1).add continuous_const
  have hG_lsc_v : ∀ p : Z, LowerSemicontinuous (G p) :=
    fun p ↦ lowerSemicontinuous_auxPenalty hφ hq hμ p.1.2 p.2
  have hM_props : ∀ p : Z,
      (M p).Nonempty ∧ IsClosed (M p) ∧ M p ⊆ effectiveDomain φ ∧
        g_univ p = (⨅ v ∈ effectiveDomain φ, G p v) ∧
        ∀ v ∈ M p, ((reducedE q μ φ p.1 p.2 : ℝ≥0∞) : EReal) = barE q μ φ p.1 p.2 v := by
    intro p
    obtain ⟨v_min, hv_dom, hv_fin, hmin⟩ := exists_isMin_auxPenalty hφ hq hμ p.1.2 p.2
    have hguniv_eq_vmin : g_univ p = G p v_min :=
      le_antisymm (iInf_le (G p) v_min) (le_iInf hmin)
    have hv_mem : v_min ∈ M p := by
      change G p v_min ≤ g_univ p
      rw [hguniv_eq_vmin]
    have hclosed : IsClosed (M p) :=
      lowerSemicontinuous_iff_isClosed_preimage.1 (hG_lsc_v p) (g_univ p)
    have hsub : M p ⊆ effectiveDomain φ := by
      intro v hv
      rw [mem_effectiveDomain_iff]
      intro htop
      have hGv_top : G p v = ∞ := by simp [G, auxPenalty, htop]
      have hlt : G p v < ∞ :=
        (hv : G p v ≤ g_univ p).trans_lt (hguniv_eq_vmin.trans_lt hv_fin)
      exact hlt.ne hGv_top
    have hguniv_dom : g_univ p = ⨅ v ∈ effectiveDomain φ, G p v := by
      refine le_antisymm (le_iInf fun v ↦ le_iInf fun _ ↦ iInf_le (G p) v) (le_iInf fun v ↦ ?_)
      by_cases hv : v ∈ effectiveDomain φ
      · exact iInf₂_le v hv
      · rw [mem_effectiveDomain_iff, not_not] at hv
        have hGv_top : G p v = ∞ := by simp [G, auxPenalty, hv]
        rw [hGv_top]
        exact le_top
    refine ⟨⟨v_min, hv_mem⟩, hclosed, hsub, hguniv_dom, fun v hv ↦ ?_⟩
    have hv_min_all : ∀ w : U, G p v ≤ G p w := fun w ↦ (hv : G p v ≤ g_univ p).trans (iInf_le _ w)
    exact (coe_reducedE_eq_barE_of_isMin_auxPenalty hφ hq hμ p.1.2 (hsub hv) hv_min_all).2
  have hguniv_usc : UpperSemicontinuous g_univ := by
    have heq : g_univ = fun p : Z ↦ ⨅ v ∈ effectiveDomain φ, G p v :=
      funext fun p ↦ (hM_props p).2.2.2.1
    rw [heq]
    exact upperSemicontinuous_biInf fun v hv ↦ (hG_cont_param hv).upperSemicontinuous
  have hK_meas : ∀ {K : Set U}, IsCompact K → K ⊆ effectiveDomain φ →
      MeasurableSet {p : Z | (M p ∩ K).Nonempty} := by
    intro K hK hK_sub
    rcases eq_empty_or_nonempty K with rfl | hKne
    · simp
    · let g_K : Z → ℝ≥0∞ := fun p ↦ ⨅ v ∈ K, G p v
      have hgK_usc : UpperSemicontinuous g_K :=
        upperSemicontinuous_biInf fun v hv ↦ (hG_cont_param (hK_sub hv)).upperSemicontinuous
      have hiff : {p : Z | (M p ∩ K).Nonempty} = {p : Z | g_K p ≤ g_univ p} := by
        ext p
        simp only [mem_ofPred_eq]
        constructor
        · rintro ⟨v, hvM, hvK⟩
          exact (iInf₂_le v hvK).trans hvM
        · intro hle
          obtain ⟨v₀, hv₀K, hv₀_min⟩ :=
            ((hG_lsc_v p).lowerSemicontinuousOn K).exists_isMinOn hKne hK
          have hv₀_le : G p v₀ ≤ g_K p := le_iInf₂ fun w hw ↦ hv₀_min hw
          exact ⟨v₀, hv₀_le.trans hle, hv₀K⟩
      rw [hiff]
      exact measurableSet_le hgK_usc.measurable hguniv_usc.measurable
  have hW_meas : ∀ W : Set U, IsOpen W → MeasurableSet {p : Z | (M p ∩ W).Nonempty} := by
    intro W hW
    obtain ⟨C, hC_closed, -, hCW, -⟩ := hW.exists_iUnion_isClosed
    let K : ℕ → ℕ → Set U := fun n m ↦ {v : U | φ v ≤ (n : ℝ)} ∩ C m
    have hK_comp : ∀ n m, IsCompact (K n m) :=
      fun n m ↦ (hφ.isCompact_sublevel (n : ℝ)).inter_right (hC_closed m)
    have hK_sub : ∀ n m, K n m ⊆ effectiveDomain φ := by
      intro n m v hv
      rw [mem_effectiveDomain_iff]
      intro htop
      have hle : φ v ≤ (n : ℝ) := hv.1
      rw [htop] at hle
      exact not_le_of_gt (EReal.coe_lt_top (n : ℝ)) hle
    have hunion : {p : Z | (M p ∩ W).Nonempty} =
        ⋃ n : ℕ, ⋃ m : ℕ, {p : Z | (M p ∩ K n m).Nonempty} := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨v, hvM, hvW⟩
        have hv_dom : v ∈ effectiveDomain φ := (hM_props p).2.2.1 hvM
        rw [effectiveDomain_eq_iUnion_nat φ, mem_iUnion] at hv_dom
        obtain ⟨n, hn⟩ := hv_dom
        rw [← hCW, mem_iUnion] at hvW
        obtain ⟨m, hm⟩ := hvW
        exact ⟨n, m, v, hvM, hn, hm⟩
      · rintro ⟨n, m, v, hvM, hn, hm⟩
        exact ⟨v, hvM, hCW ▸ mem_iUnion.2 ⟨m, hm⟩⟩
    rw [hunion]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun m ↦
      hK_meas (hK_comp n m) (hK_sub n m)
  obtain ⟨v_hat, hv_meas, hv_mem⟩ := TauCeti.exists_measurable_forall_mem (M := M)
    (fun p ↦ (hM_props p).2.1) (fun p ↦ (hM_props p).1) hW_meas
  exact ⟨v_hat, hv_meas, fun p ↦ (hM_props p).2.2.1 (hv_mem p),
    fun p ↦ (hM_props p).2.2.2.2 (v_hat p) (hv_mem p)⟩

/-- Totalized Borel measurable maximizer selector on `ℝ × U`, obtained by clamping `α` to
`max α 0 ≥ 0` so that it takes values in `effectiveDomain φ` everywhere and attains
`reducedE q μ φ α u` whenever `0 ≤ α`. -/
theorem exists_measurable_maximizer_barE_real {U : Type*} [MetricSpace U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U] [MeasurableSpace U] [BorelSpace U] {q μ : ℝ}
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) :
    ∃ v_hat : ℝ × U → U,
      Measurable v_hat ∧
        (∀ p, v_hat p ∈ effectiveDomain φ) ∧
        ∀ ⦃α : ℝ⦄, 0 ≤ α → ∀ u : U,
          ((reducedE q μ φ α u : ℝ≥0∞) : EReal) = barE q μ φ α u (v_hat (α, u)) := by
  obtain ⟨v₀, hv₀_meas, hv₀_dom, hv₀_eq⟩ := exists_measurable_maximizer_barE hφ hq hμ
  let proj : ℝ × U → Ici (0 : ℝ) × U := fun p ↦ (⟨max p.1 0, le_max_right p.1 0⟩, p.2)
  have hproj_cont : Continuous proj :=
    ((continuous_fst.max continuous_const).subtype_mk _).prodMk continuous_snd
  refine ⟨v₀ ∘ proj, hv₀_meas.comp hproj_cont.measurable, fun p ↦ hv₀_dom (proj p),
    fun α hα u ↦ ?_⟩
  have hproj_eq : proj (α, u) = (⟨α, hα⟩, u) := by
    ext <;> simp [proj, max_eq_left hα]
  simpa [Function.comp_apply, hproj_eq] using hv₀_eq (⟨α, hα⟩, u)

end LowerSemicontinuityAndSelection

section SlopeCharacterization

private lemma forall_barE_le_zero_iff_mem_effectiveDomain {U : Type*} [MetricSpace U] {q μ : ℝ}
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (α : ℝ) (u : U) :
    (∀ v : U, barE q μ φ α u v ≤ 0) ↔ ∀ v ∈ effectiveDomain φ, barE q μ φ α u v ≤ 0 := by
  refine ⟨fun h v _ ↦ h v, fun h v ↦ ?_⟩
  by_cases hu : φ u = ⊤
  · obtain ⟨v₀, hv₀⟩ := hφ.effectiveDomain_nonempty
    have htop := h v₀ hv₀
    rw [barE_of_left_eq_top q μ α hu v₀] at htop
    exact False.elim (not_le_of_gt (EReal.coe_lt_top (0 : ℝ)) htop)
  · by_cases hv : φ v = ⊤
    · simp [barE_of_right_eq_top q μ α hu hv]
    · exact h v ((mem_effectiveDomain_iff φ v).2 hv)

/-- Global pointwise variational characterization of `muSlope`: for `0 < q`, `0 ≤ μ`, and `0 ≤ α`,
`muSlope q μ φ u ≤ ENNReal.ofReal α` holds iff `barE q μ φ α u v ≤ 0` for all `v : U`. -/
theorem muSlope_le_iff_forall_barE_le_zero {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {α : ℝ} (hα : 0 ≤ α) (u : U) :
    muSlope q μ φ u ≤ ENNReal.ofReal α ↔ ∀ v : U, barE q μ φ α u v ≤ 0 := by
  by_cases hu : φ u = ⊤
  · rw [muSlope_of_eq_top q μ hu]
    obtain ⟨v₀, _⟩ := hφ.effectiveDomain_nonempty
    refine ⟨fun h ↦ False.elim (ENNReal.ofReal_lt_top.not_ge h), fun h ↦ ?_⟩
    have htop := h v₀
    rw [barE_of_left_eq_top q μ α hu v₀] at htop
    exact False.elim (not_le_of_gt (EReal.coe_lt_top (0 : ℝ)) htop)
  · rw [muSlope_of_ne_top q μ hu, iSup₂_le_iff]
    constructor
    · intro h v
      by_cases hvu : v = u
      · subst hvu
        simp [barE_self μ α hu hq]
      · by_cases hv : φ v = ⊤
        · simp [barE_of_right_eq_top q μ α hu hv]
        · have hv_le := h v hvu
          simp only [hv, ↓reduceIte] at hv_le
          have hd_pos : 0 < dist u v := dist_pos.2 (Ne.symm hvu)
          have hreal_le : max ((φ u).toReal - (φ v).toReal) 0 / dist u v -
              μ * dist u v ^ (q - 1) ≤ α := by
            rcases le_or_gt (max ((φ u).toReal - (φ v).toReal) 0 / dist u v -
                μ * dist u v ^ (q - 1)) 0 with hnp | hp
            · exact hnp.trans hα
            · exact (ENNReal.ofReal_le_ofReal_iff hα).1 hv_le
          have hmul : max ((φ u).toReal - (φ v).toReal) 0 -
              μ * (dist u v ^ (q - 1) * dist u v) ≤ α * dist u v := by
            have := mul_le_mul_of_nonneg_right hreal_le hd_pos.le
            rwa [sub_mul, div_mul_cancel₀ _ hd_pos.ne', mul_assoc] at this
          have hrpow : dist u v ^ (q - 1) * dist u v = dist u v ^ q := by
            conv_rhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hd_pos, Real.rpow_one]
          rw [hrpow] at hmul
          have hdiff : (φ u).toReal - (φ v).toReal ≤ (max ((φ u).toReal - (φ v).toReal) 0) :=
            le_max_left _ _
          rw [barE_of_ne_top q μ α hu hv]
          exact EReal.coe_nonpos.2 (by linarith)
    · intro h v hvu
      have hd_pos : 0 < dist u v := dist_pos.2 (Ne.symm hvu)
      by_cases hv : φ v = ⊤
      · simp only [hv, ↓reduceIte, zero_div, zero_sub]
        have hnp : -(μ * dist u v ^ (q - 1)) ≤ 0 :=
          neg_nonpos.2 (mul_nonneg hμ (Real.rpow_nonneg hd_pos.le (q - 1)))
        rw [ENNReal.ofReal_of_nonpos hnp]
        exact bot_le
      · simp only [hv, ↓reduceIte]
        have hbar := h v
        rw [barE_of_ne_top q μ α hu hv, EReal.coe_nonpos] at hbar
        have hpen_nn : 0 ≤ α * dist u v + μ * dist u v ^ q :=
          add_nonneg (mul_nonneg hα hd_pos.le) (mul_nonneg hμ (Real.rpow_nonneg hd_pos.le q))
        have hmax_le : max ((φ u).toReal - (φ v).toReal) 0 ≤
            α * dist u v + μ * dist u v ^ q :=
          max_le (by linarith) hpen_nn
        have hrpow : dist u v ^ q / dist u v = dist u v ^ (q - 1) := by
          rw [Real.rpow_sub hd_pos, Real.rpow_one]
        have hdiv : max ((φ u).toReal - (φ v).toReal) 0 / dist u v -
            μ * dist u v ^ (q - 1) ≤ α := by
          have := div_le_div_of_nonneg_right hmax_le hd_pos.le
          rw [add_div, mul_div_cancel_right₀ α hd_pos.ne', mul_div_assoc, hrpow] at this
          linarith
        exact ENNReal.ofReal_le_ofReal hdiv

/-- Reduced variational characterization of `muSlope`: for `0 < q`, `0 ≤ μ`, and `0 ≤ α`,
`muSlope q μ φ u ≤ ENNReal.ofReal α` holds iff `reducedE q μ φ α u = 0`. -/
theorem muSlope_le_iff_reducedE_eq_zero {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {α : ℝ} (hα : 0 ≤ α) (u : U) :
    muSlope q μ φ u ≤ ENNReal.ofReal α ↔ reducedE q μ φ α u = 0 := by
  rw [muSlope_le_iff_forall_barE_le_zero hφ hq hμ hα u,
    forall_barE_le_zero_iff_mem_effectiveDomain hφ α u, ← iSup₂_le_iff,
    ← coe_reducedE_eq_iSup μ hφ hq hα u]
  change ((reducedE q μ φ α u : ℝ≥0∞) : EReal) ≤ ((0 : ℝ≥0∞) : EReal) ↔ reducedE q μ φ α u = 0
  rw [EReal.coe_ennreal_le_coe_ennreal_iff, nonpos_iff_eq_zero]

/-- Full zero-set characterization of `reducedE` for arbitrary `α : ℝ` (including `α < 0`):
`reducedE q μ φ α u = 0` holds iff `0 ≤ α` and `muSlope q μ φ u ≤ ENNReal.ofReal α`. -/
theorem reducedE_eq_zero_iff {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) (α : ℝ) (u : U) :
    reducedE q μ φ α u = 0 ↔ 0 ≤ α ∧ muSlope q μ φ u ≤ ENNReal.ofReal α := by
  rcases lt_or_ge α 0 with hα | hα
  · simp [reducedE_of_neg q μ φ hα u, not_le.2 hα]
  · exact ⟨fun hz ↦ ⟨hα, (muSlope_le_iff_reducedE_eq_zero hφ hq hμ hα u).2 hz⟩,
      fun ⟨_, hle⟩ ↦ (muSlope_le_iff_reducedE_eq_zero hφ hq hμ hα u).1 hle⟩

/-- Under `localSlope φ = muSlope q μ₀ φ` and `0 ≤ α`, `localSlope φ u ≤ ENNReal.ofReal α` holds
iff `barE q μ₀ φ α u v ≤ 0` for all `v : U`. -/
theorem localSlope_le_iff_forall_barE_le_zero {U : Type*} [MetricSpace U] {q μ₀ : ℝ}
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) {α : ℝ} (hα : 0 ≤ α) (u : U) :
    localSlope φ u ≤ ENNReal.ofReal α ↔ ∀ v : U, barE q μ₀ φ α u v ≤ 0 := by
  rw [hA20]
  exact muSlope_le_iff_forall_barE_le_zero hφ hq hμ₀ hα u

/-- Under `localSlope φ = muSlope q μ₀ φ` and `0 ≤ α`, `localSlope φ u ≤ ENNReal.ofReal α` holds
iff `reducedE q μ₀ φ α u = 0`. -/
theorem localSlope_le_iff_reducedE_eq_zero {U : Type*} [MetricSpace U] {q μ₀ : ℝ}
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) {α : ℝ} (hα : 0 ≤ α) (u : U) :
    localSlope φ u ≤ ENNReal.ofReal α ↔ reducedE q μ₀ φ α u = 0 := by
  rw [hA20]
  exact muSlope_le_iff_reducedE_eq_zero hφ hq hμ₀ hα u

/-- Under `localSlope φ = muSlope q μ₀ φ`, for any `α : ℝ`, `reducedE q μ₀ φ α u = 0` holds iff
`0 ≤ α` and `localSlope φ u ≤ ENNReal.ofReal α`. -/
theorem reducedE_eq_zero_iff_localSlope_le {U : Type*} [MetricSpace U] {q μ₀ : ℝ}
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) (α : ℝ) (u : U) :
    reducedE q μ₀ φ α u = 0 ↔ 0 ≤ α ∧ localSlope φ u ≤ ENNReal.ofReal α := by
  rw [hA20]
  exact reducedE_eq_zero_iff hφ hq hμ₀ α u

/-- The zero set `A_u = {α ≥ 0 : E(α, u) = 0}` associated with `reducedE q μ₀ φ · u`. -/
@[expose]
def slopeZeroSet {U : Type*} [MetricSpace U] (q μ₀ : ℝ) (φ : U → EReal) (u : U) : Set ℝ :=
  {α : ℝ | 0 ≤ α ∧ reducedE q μ₀ φ α u = 0}

/-- Defining formula for `slopeZeroSet`. -/
theorem slopeZeroSet_def {U : Type*} [MetricSpace U] (q μ₀ : ℝ) (φ : U → EReal) (u : U) :
    slopeZeroSet q μ₀ φ u = {α : ℝ | 0 ≤ α ∧ reducedE q μ₀ φ α u = 0} :=
  rfl

/-- Membership characterization for `slopeZeroSet`. -/
@[simp, grind =]
theorem mem_slopeZeroSet_iff {U : Type*} [MetricSpace U] (q μ₀ : ℝ) (φ : U → EReal) (u : U)
    (α : ℝ) :
    α ∈ slopeZeroSet q μ₀ φ u ↔ 0 ≤ α ∧ reducedE q μ₀ φ α u = 0 :=
  Iff.rfl

/-- Characterization of `slopeZeroSet` in terms of `muSlope`. -/
theorem mem_slopeZeroSet_iff_muSlope_le {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) (u : U) (α : ℝ) :
    α ∈ slopeZeroSet q μ φ u ↔ 0 ≤ α ∧ muSlope q μ φ u ≤ ENNReal.ofReal α := by
  rw [mem_slopeZeroSet_iff, reducedE_eq_zero_iff hφ hq hμ α u, and_left_comm, and_self_left]

/-- Finiteness of `muSlope q μ φ u` is equivalent to nonemptiness of `slopeZeroSet q μ φ u`. -/
theorem muSlope_lt_top_iff_slopeZeroSet_nonempty {U : Type*} [MetricSpace U] {q μ : ℝ}
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) (u : U) :
    muSlope q μ φ u < ∞ ↔ (slopeZeroSet q μ φ u).Nonempty := by
  constructor
  · intro hfin
    refine ⟨(muSlope q μ φ u).toReal, ENNReal.toReal_nonneg, ?_⟩
    rw [← muSlope_le_iff_reducedE_eq_zero hφ hq hμ ENNReal.toReal_nonneg u,
      ENNReal.ofReal_toReal hfin.ne]
  · rintro ⟨α, hα, hz⟩
    have hle := (muSlope_le_iff_reducedE_eq_zero hφ hq hμ hα u).2 hz
    exact hle.trans_lt ENNReal.ofReal_lt_top

/-- When `muSlope q μ φ u < ∞`, `(muSlope q μ φ u).toReal` is the least element of
`slopeZeroSet q μ φ u`. -/
theorem isLeast_slopeZeroSet_muSlope {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ) {u : U}
    (hu : muSlope q μ φ u < ∞) :
    IsLeast (slopeZeroSet q μ φ u) (muSlope q μ φ u).toReal := by
  refine ⟨⟨ENNReal.toReal_nonneg, ?_⟩, fun α hα ↦ ?_⟩
  · rw [← muSlope_le_iff_reducedE_eq_zero hφ hq hμ ENNReal.toReal_nonneg u,
      ENNReal.ofReal_toReal hu.ne]
  · have hle := (muSlope_le_iff_reducedE_eq_zero hφ hq hμ hα.1 u).2 hα.2
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hα.1)

/-- Under `localSlope φ = muSlope q μ₀ φ`, `u ∈ domLocalSlope φ` holds iff
`slopeZeroSet q μ₀ φ u` is nonempty. -/
theorem mem_domLocalSlope_iff_slopeZeroSet_nonempty {U : Type*} [MetricSpace U] {q μ₀ : ℝ}
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) (u : U) :
    u ∈ domLocalSlope φ ↔ (slopeZeroSet q μ₀ φ u).Nonempty := by
  rw [mem_domLocalSlope_iff, hA20]
  exact muSlope_lt_top_iff_slopeZeroSet_nonempty hφ hq hμ₀ u

/-- Under `localSlope φ = muSlope q μ₀ φ` and `u ∈ domLocalSlope φ`,
`(localSlope φ u).toReal` is the least element of `slopeZeroSet q μ₀ φ u`. -/
theorem isLeast_slopeZeroSet_localSlope {U : Type*} [MetricSpace U] {q μ₀ : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) {u : U} (hu : u ∈ domLocalSlope φ) :
    IsLeast (slopeZeroSet q μ₀ φ u) (localSlope φ u).toReal := by
  have hmu : muSlope q μ₀ φ u < ∞ := hA20 ▸ (mem_domLocalSlope_iff φ u).1 hu
  have hleast := isLeast_slopeZeroSet_muSlope hφ hq hμ₀ hmu
  rwa [← hA20] at hleast

/-- Under `localSlope φ = muSlope q μ₀ φ`, `IsDissipationPotential`, and `u ∈ domLocalSlope φ`,
`(localSlope φ u).toReal` minimizes `psiStar ψ` over `slopeZeroSet q μ₀ φ u`. -/
theorem isMinOn_psiStar_slopeZeroSet_localSlope {U : Type*} [MetricSpace U] {q μ₀ p p' c_ψ : ℝ}
    {φ : U → EReal} {ψ : ℝ → ℝ} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) (hψ : IsDissipationPotential p p' c_ψ ψ)
    {u : U} (hu : u ∈ domLocalSlope φ) :
    IsMinOn (psiStar ψ) (slopeZeroSet q μ₀ φ u) (localSlope φ u).toReal := by
  have hleast := isLeast_slopeZeroSet_localSlope hφ hq hμ₀ hA20 hu
  intro α hα
  exact (strictMonoOn_psiStar_Ici hψ).monotoneOn hleast.1.1 hα.1 (hleast.2 hα)

/-- Uniqueness of `(localSlope φ u).toReal` as the constrained minimizer of `psiStar ψ` on
`slopeZeroSet q μ₀ φ u`. -/
theorem isMinOn_psiStar_slopeZeroSet_iff {U : Type*} [MetricSpace U] {q μ₀ p p' c_ψ : ℝ}
    {φ : U → EReal} {ψ : ℝ → ℝ} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) (hψ : IsDissipationPotential p p' c_ψ ψ)
    {u : U} (hu : u ∈ domLocalSlope φ) {α : ℝ} (hα : α ∈ slopeZeroSet q μ₀ φ u) :
    IsMinOn (psiStar ψ) (slopeZeroSet q μ₀ φ u) α ↔ α = (localSlope φ u).toReal := by
  refine ⟨fun hmin ↦ ?_, fun heq ↦
    heq ▸ isMinOn_psiStar_slopeZeroSet_localSlope hφ hq hμ₀ hA20 hψ hu⟩
  have hleast := isLeast_slopeZeroSet_localSlope hφ hq hμ₀ hA20 hu
  have hle : (localSlope φ u).toReal ≤ α := hleast.2 hα
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq.symm
  · have hstrict : psiStar ψ (localSlope φ u).toReal < psiStar ψ α :=
      strictMonoOn_psiStar_Ici hψ hleast.1.1 hα.1 hlt
    exact False.elim ((not_le_of_gt hstrict) (hmin hleast.1))

/-- Strict convexity of the `δ`-penalized objective
`α ↦ psiStar ψ α + (reducedE q μ₀ φ α u).toReal / δ` on `[0, ∞)` for `u ∈ effectiveDomain φ` and
`0 < δ`. -/
theorem strictConvexOn_penalized_psiStar {U : Type*} [MetricSpace U] {q μ₀ p p' c_ψ : ℝ}
    {φ : U → EReal} {ψ : ℝ → ℝ} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hψ : IsDissipationPotential p p' c_ψ ψ) {u : U} (hu : u ∈ effectiveDomain φ)
    {δ : ℝ} (hδ : 0 < δ) :
    StrictConvexOn ℝ (Ici 0) (fun α ↦ psiStar ψ α + (reducedE q μ₀ φ α u).toReal / δ) := by
  have hstrict : StrictConvexOn ℝ (Ici 0) (psiStar ψ) :=
    (strictConvexOn_psiStar hψ).subset (subset_univ _) (convex_Ici 0)
  have hconv := convexOn_reducedE_toReal_left hφ hq hμ₀ hu
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h1 := hstrict.2 hx hy hxy ha hb hab
  have h2 := hconv.2 hx hy ha.le hb.le hab
  dsimp only at h1 h2 ⊢
  simp only [smul_eq_mul] at h1 h2 ⊢
  have hdiv : (reducedE q μ₀ φ (a * x + b * y) u).toReal / δ ≤
      a * ((reducedE q μ₀ φ x u).toReal / δ) + b * ((reducedE q μ₀ φ y u).toReal / δ) := by
    calc (reducedE q μ₀ φ (a * x + b * y) u).toReal / δ
        ≤ (a * (reducedE q μ₀ φ x u).toReal + b * (reducedE q μ₀ φ y u).toReal) / δ :=
          div_le_div_of_nonneg_right h2 hδ.le
      _ = a * ((reducedE q μ₀ φ x u).toReal / δ) + b * ((reducedE q μ₀ φ y u).toReal / δ) := by
          ring
  linarith

/-- Existence of a minimizer `α_δ ≥ 0` for the unconstrained `δ`-penalized problem
`min_{α ≥ 0} {ψ*(α) + E(α, u) / δ}` whenever `u ∈ effectiveDomain φ` and `0 < δ`. -/
theorem exists_minimizer_penalized_psiStar {U : Type*} [MetricSpace U] {q μ₀ p p' c_ψ : ℝ}
    {φ : U → EReal} {ψ : ℝ → ℝ} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hψ : IsDissipationPotential p p' c_ψ ψ) {u : U} (hu : u ∈ effectiveDomain φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ α_δ ∈ Ici (0 : ℝ),
      IsMinOn (fun α ↦ psiStar ψ α + (reducedE q μ₀ φ α u).toReal / δ) (Ici 0) α_δ := by
  let F : ℝ → ℝ := fun α ↦ psiStar ψ α + (reducedE q μ₀ φ α u).toReal / δ
  have hF_cont : ContinuousOn F (Ici 0) :=
    (continuous_psiStar hψ).continuousOn.add
      ((continuousOn_reducedE_toReal_Ici_left hφ hq hμ₀ hu).div_const δ)
  have hlim : Tendsto (fun α : ℝ ↦ c_ψ * α ^ p' - c_ψ⁻¹) atTop atTop :=
    ((tendsto_rpow_atTop (zero_lt_one.trans hψ.one_lt_p')).const_mul_atTop hψ.c_pos).atTop_add
      tendsto_const_nhds
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (F 0))
  let R : ℝ := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right R₀ 0
  have hRR₀ : R₀ ≤ R := le_max_left R₀ 0
  obtain ⟨α_δ, hα_Icc, hmin_Icc⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hR0⟩ (hF_cont.mono Icc_subset_Ici_self)
  refine ⟨α_δ, hα_Icc.1, fun α hα ↦ ?_⟩
  by_cases hle : α ≤ R
  · exact hmin_Icc ⟨hα, hle⟩
  · have hRα : R < α := lt_of_not_ge hle
    have hF0 : F α_δ ≤ F 0 := hmin_Icc ⟨le_rfl, hR0⟩
    have hcoerc : F 0 ≤ c_ψ * α ^ p' - c_ψ⁻¹ := hR₀ α (hRR₀.trans hRα.le)
    have hpsi : c_ψ * α ^ p' - c_ψ⁻¹ ≤ psiStar ψ α := by
      simpa [abs_of_nonneg (show 0 ≤ α from hα)] using psiStar_ge_rpow hψ α
    have hpen_nn : 0 ≤ (reducedE q μ₀ φ α u).toReal / δ :=
      div_nonneg ENNReal.toReal_nonneg hδ.le
    change F α_δ ≤ F α
    dsimp [F]
    linarith

/-- Existence and uniqueness of the `δ`-penalized minimizer on `[0, ∞)`. -/
theorem existsUnique_minimizer_penalized_psiStar {U : Type*} [MetricSpace U] {q μ₀ p p' c_ψ : ℝ}
    {φ : U → EReal} {ψ : ℝ → ℝ} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hψ : IsDissipationPotential p p' c_ψ ψ) {u : U} (hu : u ∈ effectiveDomain φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃! α_δ : ℝ, α_δ ∈ Ici (0 : ℝ) ∧
      IsMinOn (fun α ↦ psiStar ψ α + (reducedE q μ₀ φ α u).toReal / δ) (Ici 0) α_δ := by
  obtain ⟨α_δ, hα_mem, hmin⟩ := exists_minimizer_penalized_psiStar hφ hq hμ₀ hψ hu hδ
  refine ⟨α_δ, ⟨hα_mem, hmin⟩, ?_⟩
  rintro β ⟨hβ_mem, hβ_min⟩
  by_contra hne
  have hstrict := strictConvexOn_penalized_psiStar hφ hq hμ₀ hψ hu hδ
  have hmid_mem : (1 / 2 : ℝ) • β + (1 / 2 : ℝ) • α_δ ∈ Ici (0 : ℝ) :=
    (convex_Ici 0) hβ_mem hα_mem (by norm_num) (by norm_num) (by norm_num)
  have hlt := hstrict.2 hβ_mem hα_mem hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 := hmin hmid_mem
  have hle2 := hβ_min hmid_mem
  rw [Set.mem_ofPred_eq] at hle1 hle2
  simp only [smul_eq_mul] at hlt hle1 hle2
  linarith

/-- Every `δ`-penalized minimizer `α_δ ≥ 0` satisfies `α_δ ≤ (localSlope φ u).toReal` when
`u ∈ domLocalSlope φ`. -/
theorem penalized_minimizer_le_localSlope {U : Type*} [MetricSpace U] {q μ₀ p p' c_ψ : ℝ}
    {φ : U → EReal} {ψ : ℝ → ℝ} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) (hψ : IsDissipationPotential p p' c_ψ ψ)
    {u : U} (hu : u ∈ domLocalSlope φ) {δ α_δ : ℝ} (hδ : 0 < δ) (hα_mem : α_δ ∈ Ici (0 : ℝ))
    (hmin : IsMinOn (fun α ↦ psiStar ψ α + (reducedE q μ₀ φ α u).toReal / δ) (Ici 0) α_δ) :
    α_δ ≤ (localSlope φ u).toReal := by
  let s₀ : ℝ := (localSlope φ u).toReal
  have hleast := isLeast_slopeZeroSet_localSlope hφ hq hμ₀ hA20 hu
  have hs₀_nn : s₀ ∈ Ici (0 : ℝ) := hleast.1.1
  have hs₀_zero : reducedE q μ₀ φ s₀ u = 0 := hleast.1.2
  have hcomp : psiStar ψ α_δ + (reducedE q μ₀ φ α_δ u).toReal / δ ≤ psiStar ψ s₀ := by
    have h := hmin hs₀_nn
    simpa [hs₀_zero] using h
  have hpen_nn : 0 ≤ (reducedE q μ₀ φ α_δ u).toReal / δ :=
    div_nonneg ENNReal.toReal_nonneg hδ.le
  have hpsi_le : psiStar ψ α_δ ≤ psiStar ψ s₀ := by linarith
  by_contra! hgt
  exact (not_le_of_gt (strictMonoOn_psiStar_Ici hψ hs₀_nn hα_mem hgt)) hpsi_le

private lemma exists_delta_dist_penalized_minimizer_lt {U : Type*} [MetricSpace U]
    {q μ₀ p p' c_ψ : ℝ} {φ : U → EReal} {ψ : ℝ → ℝ} (hφ : IsDrivingEnergy φ) (hq : 0 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ)
    (hψ : IsDissipationPotential p p' c_ψ ψ) {u : U} (hu : u ∈ domLocalSlope φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ ⦃δ α_δ : ℝ⦄, 0 < δ → δ < δ₀ → α_δ ∈ Ici (0 : ℝ) →
      IsMinOn (fun α ↦ psiStar ψ α + (reducedE q μ₀ φ α u).toReal / δ) (Ici 0) α_δ →
      dist α_δ (localSlope φ u).toReal < ε := by
  let s₀ : ℝ := (localSlope φ u).toReal
  have hleast := isLeast_slopeZeroSet_localSlope hφ hq hμ₀ hA20 hu
  have hs₀_nn : 0 ≤ s₀ := hleast.1.1
  have hs₀_zero : reducedE q μ₀ φ s₀ u = 0 := hleast.1.2
  rcases lt_or_ge (s₀ - ε) 0 with hneg | hnonneg
  · refine ⟨1, one_pos, fun δ α_δ hδ _ hα_mem hmin ↦ ?_⟩
    have hle : α_δ ≤ s₀ :=
      penalized_minimizer_le_localSlope hφ hq hμ₀ hA20 hψ hu hδ hα_mem hmin
    have hnn : 0 ≤ α_δ := hα_mem
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · let β : ℝ := s₀ - ε / 2
    have hβ_nn : 0 ≤ β := by dsimp [β]; linarith
    have hβ_lt : β < s₀ := by dsimp [β]; linarith
    have hβ_ne_zero : reducedE q μ₀ φ β u ≠ 0 := fun hz ↦
      (not_le_of_gt hβ_lt) (hleast.2 ⟨hβ_nn, hz⟩)
    have hβ_ne_top : reducedE q μ₀ φ β u ≠ ∞ :=
      (reducedE_ne_top_iff hφ hq hμ₀ hβ_nn u).2 (domLocalSlope_subset_effectiveDomain φ hu)
    let η : ℝ := (reducedE q μ₀ φ β u).toReal
    have hη_pos : 0 < η := ENNReal.toReal_pos hβ_ne_zero hβ_ne_top
    have hdenom_pos : 0 < psiStar ψ s₀ + 1 :=
      add_pos_of_nonneg_of_pos (psiStar_nonneg hψ s₀) one_pos
    let δ₀ : ℝ := η / (psiStar ψ s₀ + 1)
    refine ⟨δ₀, div_pos hη_pos hdenom_pos, fun δ α_δ hδ hδ_lt hα_mem hmin ↦ ?_⟩
    have hle : α_δ ≤ s₀ :=
      penalized_minimizer_le_localSlope hφ hq hμ₀ hA20 hψ hu hδ hα_mem hmin
    have hcomp : psiStar ψ α_δ + (reducedE q μ₀ φ α_δ u).toReal / δ ≤ psiStar ψ s₀ := by
      have h := hmin hs₀_nn
      simpa [hs₀_zero] using h
    have hpsi_nn : 0 ≤ psiStar ψ α_δ := psiStar_nonneg hψ α_δ
    have hdiv_le : (reducedE q μ₀ φ α_δ u).toReal / δ ≤ psiStar ψ s₀ := by linarith
    have hE_le : (reducedE q μ₀ φ α_δ u).toReal ≤ δ * psiStar ψ s₀ := by
      have := mul_le_mul_of_nonneg_left hdiv_le hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at this
    have hδ_mul_lt : δ * (psiStar ψ s₀ + 1) < η := (lt_div_iff₀ hdenom_pos).1 hδ_lt
    have hE_lt : (reducedE q μ₀ φ α_δ u).toReal < η := by linarith
    have hβ_lt_α : β < α_δ := by
      by_contra! hα_le_β
      have hant := antitoneOn_reducedE_toReal_left hφ hq hμ₀
        (domLocalSlope_subset_effectiveDomain φ hu) hα_mem hβ_nn hα_le_β
      exact (not_le_of_gt hE_lt) hant
    rw [Real.dist_eq, abs_lt]
    exact ⟨by dsimp [β] at hβ_lt_α; linarith, by linarith⟩

/-- Convergence of `δ`-penalized minimizers to `(localSlope φ u).toReal` as `δ → 0⁺` for any
point `u ∈ domLocalSlope φ`. -/
theorem tendsto_penalized_minimizer_localSlope {U : Type*} [MetricSpace U] {q μ₀ p p' c_ψ : ℝ}
    {φ : U → EReal} {ψ : ℝ → ℝ} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) (hψ : IsDissipationPotential p p' c_ψ ψ)
    {u : U} (hu : u ∈ domLocalSlope φ) {α_fam : ℝ → ℝ}
    (hα_fam : ∀ δ > 0, α_fam δ ∈ Ici (0 : ℝ) ∧
      IsMinOn (fun α ↦ psiStar ψ α + (reducedE q μ₀ φ α u).toReal / δ) (Ici 0) (α_fam δ)) :
    Tendsto α_fam (𝓝[>] 0) (𝓝 (localSlope φ u).toReal) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hbound⟩ :=
    exists_delta_dist_penalized_minimizer_lt hφ hq hμ₀ hA20 hψ hu hε
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ ⟨hδ_pos, hδ_lt⟩
  obtain ⟨hmem, hmin⟩ := hα_fam δ hδ_pos
  exact hbound hδ_pos hδ_lt hmem hmin

/-- Sequential convergence of `δ_n`-penalized minimizers `α_n ≥ 0` to `(localSlope φ u).toReal`
along any positive sequence `δ_n → 0`. -/
theorem tendsto_penalized_minimizer_localSlope_seq {U : Type*} [MetricSpace U] {q μ₀ p p' c_ψ : ℝ}
    {φ : U → EReal} {ψ : ℝ → ℝ} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) (hψ : IsDissipationPotential p p' c_ψ ψ)
    {u : U} (hu : u ∈ domLocalSlope φ) {δ_seq α_seq : ℕ → ℝ}
    (hδ_pos : ∀ n, 0 < δ_seq n) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    (hα_seq : ∀ n, α_seq n ∈ Ici (0 : ℝ) ∧
      IsMinOn (fun α ↦ psiStar ψ α + (reducedE q μ₀ φ α u).toReal / δ_seq n) (Ici 0) (α_seq n)) :
    Tendsto α_seq atTop (𝓝 (localSlope φ u).toReal) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hbound⟩ :=
    exists_delta_dist_penalized_minimizer_lt hφ hq hμ₀ hA20 hψ hu hε
  filter_upwards [hδ_lim.eventually (gt_mem_nhds hδ₀)] with n hn
  obtain ⟨hmem, hmin⟩ := hα_seq n
  exact hbound (hδ_pos n) hn hmem hmin

end SlopeCharacterization

end Papers.arxiv_2606_14432

end

end
