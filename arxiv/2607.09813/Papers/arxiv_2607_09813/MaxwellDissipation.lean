module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "Bridge
   distances for networks", arXiv:2607.09813, https://arxiv.org/abs/2607.09813. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09813.BridgeDistance
public import Papers.arxiv_2607_09813.PowerConvolution
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Combinatorics.Network.Decomposition
public import TauCeti.Combinatorics.Network.Flow

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Maxwell Minimal Dissipation Principle and Limit Case B ($r = s \to 0^+$)

This module formalizes §3.2 of *Bridge distances for networks*, establishing that the bridge
distance $\mu_{a,b}$ agrees with the limit $r = s \to 0^+$ of the minimal Joule–Lenz dissipation
over unit $(a,b)$-flows, proving existence, uniqueness, acyclicity, and strict non-bridge bounds
($y^*_e < 1$) for optimal flows when $0 < \mu_e < \infty$, matching two-edge parallel and series
minimal dissipations to `PowerConvolution`, and providing a concrete counterexample showing that
$\mu_e > 0$ is necessary for $y^*_e < 1$ on non-bridges.

## Main declarations

* `Papers.arxiv_2607_09813.UnitFlow`: nonnegative real arrow assignments conserved away from
  terminals $a, b$ with net unit flow arriving at $b$.
* `Papers.arxiv_2607_09813.edgeDissipation`, `Papers.arxiv_2607_09813.totalDissipation`:
  the edge dissipation $F^*_e(x) = \mu_e^{s/r} x^{1 + 1/r} / (1 + 1/r)$ and total network
  dissipation $F^*(y)$.
* `Papers.arxiv_2607_09813.strictConvexOn_edgeDissipation`,
  `Papers.arxiv_2607_09813.strictConvexOn_totalDissipation`:
  strict convexity on $\{x \ge 0\}$ and on the positive orthant $\{y \ge 0\}$ when $r > 0$ and
  $0 < \mu_e < \infty$.
* `Papers.arxiv_2607_09813.one_le_of_isBridge`,
  `Papers.arxiv_2607_09813.bridgeDist_le_totalDissipation`,
  `Papers.arxiv_2607_09813.exists_unitFlow_bridges_saturating`,
  `Papers.arxiv_2607_09813.tendsto_sInf_totalDissipation`:
  for any finite-length network with $a \ne b$ and an $(a,b)$-path, every unit flow satisfies
  $\mu_{a,b} \le (1 + 1/r) F^*(y)$ for $r = s > 0$, a bridge-saturating unit flow keeps
  non-bridges strictly below $1$, and the infimal rescaled dissipation converges to $\mu_{a,b}$ as
  $r = s \to 0^+$.
* `Papers.arxiv_2607_09813.existsUnique_isMin_totalDissipation`,
  `Papers.arxiv_2607_09813.unitFlow_le_one_of_cycles_eq_nil`,
  `Papers.arxiv_2607_09813.isMin_totalDissipation_cycles_eq_nil`,
  `Papers.arxiv_2607_09813.isMin_totalDissipation_le_one_and_bridge_eq_one`,
  `Papers.arxiv_2607_09813.isMin_totalDissipation_lt_one_of_not_isBridge`:
  existence and uniqueness of minimal-dissipation unit flows for $0 < \mu_e < \infty$, exact
  acyclicity and unit-bridge saturation, and $y^*_e < 1$ on every non-bridge for every $r > 0$.
* `Papers.arxiv_2607_09813.parallel_sInf_totalDissipation_eq`,
  `Papers.arxiv_2607_09813.series_totalDissipation_eq`:
  explicit evaluation on the two-edge parallel and series networks connecting to `parallelRes` and
  `seriesRes`.
* `Papers.arxiv_2607_09813.counterexample_dissipation_zero_length_nonBridge_eq_one`:
  a loopless two-edge parallel network with $\mu_{e_1} = 0$, $\mu_{e_2} = 1$ having a minimizer
  with $y^*_{e_1} = 1$ on a non-bridge for every $r = s > 0$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2607.09813`):
  * §3.2 (`(\ref{dissipation-e})`, `(\ref{dissipation})`, lines 623–635): `edgeDissipation`,
    `totalDissipation`, `strictConvexOn_edgeDissipation`, `strictConvexOn_totalDissipation`.
  * §3.2 (lines 637–649): `UnitFlow`, `bridgeDist_le_totalDissipation`,
    `exists_unitFlow_bridges_saturating`, `tendsto_sInf_totalDissipation`,
    `existsUnique_isMin_totalDissipation`, `isMin_totalDissipation_cycles_eq_nil`,
    `isMin_totalDissipation_lt_one_of_not_isBridge`.
  * §2 (`(\ref{eq-ps})`) & §3.2 (lines 601–615): `parallel_sInf_totalDissipation_eq`,
    `series_totalDissipation_eq`.

## Formalization Notes

See `README.md#formalization-notes` for the §3.2 line 648 condition requiring strictly
positive edge lengths $\mu_e > 0$ (as well as $\mu_e < \infty$), witnessed by
`counterexample_dissipation_zero_length_nonBridge_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2607_09813

open Filter Finset TauCeti Topology
open scoped ENNReal

section EdgeDissipation

variable {V : Type*} {Q : V → V → Type*}

variable (Q) in
/-- Edge Joule–Lenz dissipation $F^*_e(x) = \frac{\mu_e^{s/r}}{1 + 1/r} x^{1 + 1/r}$. -/
noncomputable def edgeDissipation (μ : Assignment Q ℝ≥0∞) (r s : ℝ) (e : Σ x y, Q x y)
    (x : ℝ) : ℝ :=
  (μ e.2.2).toReal ^ (s / r) / (1 + 1 / r) * x ^ (1 + 1 / r)

theorem edgeDissipation_def (μ : Assignment Q ℝ≥0∞) (r s : ℝ) (e : Σ x y, Q x y) (x : ℝ) :
    edgeDissipation Q μ r s e x =
      (μ e.2.2).toReal ^ (s / r) / (1 + 1 / r) * x ^ (1 + 1 / r) := rfl

@[simp]
theorem edgeDissipation_zero (μ : Assignment Q ℝ≥0∞) {r s : ℝ} (hr : 0 < r)
    (e : Σ x y, Q x y) (hfin : μ e.2.2 < ⊤) : edgeDissipation Q μ r s e 0 = 0 := by
  have hp : (1 + 1 / r : ℝ) ≠ 0 := by positivity
  rw [edgeDissipation_def, ← ENNReal.coe_toNNReal hfin.ne, ENNReal.coe_toReal,
    Real.zero_rpow hp, mul_zero]

/-- Nonnegativity of edge dissipation for $x \ge 0$ when $r > 0$ and $\mu_e < \infty$. -/
theorem edgeDissipation_nonneg (μ : Assignment Q ℝ≥0∞) {r s : ℝ} (hr : 0 < r)
    (e : Σ x y, Q x y) (hfin : μ e.2.2 < ⊤) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ edgeDissipation Q μ r s e x := by
  rw [edgeDissipation_def, ← ENNReal.coe_toNNReal hfin.ne, ENNReal.coe_toReal]
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (by positivity))
    (Real.rpow_nonneg hx _)

/-- Rescaled edge dissipation $(1 + 1/r) F^*_e(x) = \mu_e x^{1 + 1/r}$ at $s = r > 0$. -/
theorem rescaled_edgeDissipation_eq (μ : Assignment Q ℝ≥0∞) {r : ℝ} (hr : 0 < r)
    (e : Σ x y, Q x y) (hfin : μ e.2.2 < ⊤) (x : ℝ) :
    (1 + 1 / r) * edgeDissipation Q μ r r e x = (μ e.2.2).toReal * x ^ (1 + 1 / r) := by
  have hc : 1 + 1 / r ≠ 0 := by positivity
  rw [edgeDissipation_def, ← ENNReal.coe_toNNReal hfin.ne, ENNReal.coe_toReal, div_self hr.ne',
    Real.rpow_one, ← mul_assoc, mul_div_cancel₀ _ hc]

/-- Strict convexity of `edgeDissipation` on $[0, \infty)$ when $0 < \mu_e < \infty$ and $r > 0$.
-/
theorem strictConvexOn_edgeDissipation (μ : Assignment Q ℝ≥0∞) {r s : ℝ} (hr : 0 < r)
    (e : Σ x y, Q x y) (hpos : 0 < μ e.2.2) (hfin : μ e.2.2 < ⊤) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (edgeDissipation Q μ r s e) := by
  have hp : 1 < 1 + 1 / r := lt_add_of_pos_right 1 (one_div_pos.mpr hr)
  have hc : 0 < (μ e.2.2).toReal ^ (s / r) / (1 + 1 / r) :=
    div_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin.ne) _) (by positivity)
  have hsc := strictConvexOn_rpow hp
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simpa only [edgeDissipation_def, smul_eq_mul, mul_add, ← mul_assoc, mul_left_comm a,
    mul_left_comm b] using mul_lt_mul_of_pos_left (hsc.2 hx hy hxy ha hb hab) hc

/-- Convexity of `edgeDissipation` on $[0, \infty)$ for finite lengths $\mu_e < \infty$ (including
$\mu_e = 0$) and $r > 0$. -/
theorem convexOn_edgeDissipation (μ : Assignment Q ℝ≥0∞) {r s : ℝ} (hr : 0 < r)
    (e : Σ x y, Q x y) (hfin : μ e.2.2 < ⊤) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (edgeDissipation Q μ r s e) := by
  have hp : 1 ≤ 1 + 1 / r := (lt_add_of_pos_right 1 (one_div_pos.mpr hr)).le
  have hc : 0 ≤ (μ e.2.2).toReal ^ (s / r) / (1 + 1 / r) :=
    div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity)
  have hcv := (convexOn_rpow hp).smul hc
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hcv.2 hx hy ha hb hab
  simp only [edgeDissipation_def, smul_eq_mul] at h ⊢
  rw [← ENNReal.coe_toNNReal hfin.ne, ENNReal.coe_toReal] at h ⊢
  exact h

end EdgeDissipation

section UnitFlowAndDissipation

variable {V : Type*} [Fintype V] {Q : V → V → Type*} [∀ x y, Fintype (Q x y)]

/-- A unit $(a,b)$-flow on a finite multidigraph `Q`: a nonnegative real arrow assignment that is
conserved at all vertices other than $a$ and $b$ and has net excess $1$ at sink $b$. -/
@[ext]
structure UnitFlow (Q : V → V → Type*) [∀ x y, Fintype (Q x y)] (a b : V) where
  /-- The nonnegative current on each directed edge. -/
  toFun : Assignment Q ℝ
  /-- Current values are nonnegative. -/
  nonneg : 0 ≤ toFun
  /-- Flow conservation at every intermediate vertex. -/
  conserve : ∀ v, v ≠ a → v ≠ b → excessAt toFun v = 0
  /-- Net unit current arriving at sink `b`. -/
  excessAt_sink : excessAt toFun b = 1

namespace UnitFlow

variable {a b : V}

private lemma excessAt_linear_comb (f g : Assignment Q ℝ) (t₁ t₂ : ℝ) (v : V) :
    excessAt (t₁ • f + t₂ • g) v = t₁ * excessAt f v + t₂ * excessAt g v := by
  simp only [excessAt_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- View a `UnitFlow Q a b` as a `TauCeti.Flow` with capacities equal to `y.toFun`. -/
def toFlow (y : UnitFlow Q a b) : TauCeti.Flow y.toFun a b where
  toFun := y.toFun
  mem_Icc := ⟨y.nonneg, le_rfl⟩
  conserve := y.conserve
  excessAt_sink_nonneg := by
    change 0 ≤ excessAt y.toFun b
    rw [y.excessAt_sink]
    exact zero_le_one

@[simp]
theorem toFlow_toFun (y : UnitFlow Q a b) : y.toFlow.toFun = y.toFun := rfl

@[simp]
theorem toFlow_val (y : UnitFlow Q a b) : y.toFlow.val = 1 := by
  rw [BoundedFlow.val_def, toFlow_toFun, y.excessAt_sink]

/-- Convex combination of two unit $(a,b)$-flows with weights $t_1, t_2 \ge 0$, $t_1 + t_2 = 1$. -/
def mix (y₁ y₂ : UnitFlow Q a b) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hsum : t₁ + t₂ = 1) : UnitFlow Q a b where
  toFun := t₁ • y₁.toFun + t₂ • y₂.toFun
  nonneg x y e := add_nonneg (mul_nonneg ht₁ (y₁.nonneg x y e)) (mul_nonneg ht₂ (y₂.nonneg x y e))
  conserve v hva hvb := by
    rw [excessAt_linear_comb, y₁.conserve v hva hvb, y₂.conserve v hva hvb, mul_zero, mul_zero,
      add_zero]
  excessAt_sink := by
    rw [excessAt_linear_comb, y₁.excessAt_sink, y₂.excessAt_sink, mul_one, mul_one, hsum]

@[simp]
theorem mix_apply (y₁ y₂ : UnitFlow Q a b) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hsum : t₁ + t₂ = 1) {x y : V} (e : Q x y) :
    (y₁.mix y₂ ht₁ ht₂ hsum).toFun e = t₁ * y₁.toFun e + t₂ * y₂.toFun e := rfl

end UnitFlow

variable (Q) in
/-- Total network Joule–Lenz dissipation $F^*(y) = \sum_{e \in E} F^*_e(y_e)$. -/
noncomputable def totalDissipation (μ : Assignment Q ℝ≥0∞) (r s : ℝ)
    (y : Assignment Q ℝ) : ℝ :=
  ∑ e : Σ x y, Q x y, edgeDissipation Q μ r s e (y e.2.2)

theorem totalDissipation_def (μ : Assignment Q ℝ≥0∞) (r s : ℝ) (y : Assignment Q ℝ) :
    totalDissipation Q μ r s y = ∑ e : Σ x y, Q x y, edgeDissipation Q μ r s e (y e.2.2) := rfl

/-- Nonnegativity of total dissipation for $y \ge 0$ when $r > 0$ and all $\mu_e < \infty$. -/
theorem totalDissipation_nonneg (μ : Assignment Q ℝ≥0∞)
    (hfin : ∀ ⦃x y : V⦄ (e : Q x y), μ e < ⊤) {r s : ℝ} (hr : 0 < r)
    (y : Assignment Q ℝ) (hy : 0 ≤ y) : 0 ≤ totalDissipation Q μ r s y :=
  Finset.sum_nonneg fun e _ ↦ edgeDissipation_nonneg μ hr e (hfin e.2.2) (hy _ _ e.2.2)

/-- Rescaled total dissipation $(1 + 1/r) F^*(y) = \sum_e \mu_e y_e^{1 + 1/r}$ at $s = r > 0$. -/
theorem rescaled_totalDissipation_eq (μ : Assignment Q ℝ≥0∞)
    (hfin : ∀ ⦃x y : V⦄ (e : Q x y), μ e < ⊤) {r : ℝ} (hr : 0 < r)
    (y : Assignment Q ℝ) :
    (1 + 1 / r) * totalDissipation Q μ r r y =
      ∑ e : Σ x y, Q x y, (μ e.2.2).toReal * (y e.2.2) ^ (1 + 1 / r) := by
  rw [totalDissipation_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ rescaled_edgeDissipation_eq μ hr e (hfin e.2.2) (y e.2.2)

/-- Strict convexity of `totalDissipation` on the positive orthant $\{y : Q \to \mathbb{R} \mid
0 \le y\}$ when $r > 0$ and every edge satisfies $0 < \mu_e < \infty$. -/
theorem strictConvexOn_totalDissipation (μ : Assignment Q ℝ≥0∞) {r s : ℝ} (hr : 0 < r)
    (hμ : ∀ ⦃x y : V⦄ (e : Q x y), 0 < μ e ∧ μ e < ⊤) :
    StrictConvexOn ℝ {y : Assignment Q ℝ | 0 ≤ y} (totalDissipation Q μ r s) := by
  have hcv_set : Convex ℝ {y : Assignment Q ℝ | 0 ≤ y} := by
    intro y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ _ x y e
    exact add_nonneg (mul_nonneg ht₁ (hy₁ x y e)) (mul_nonneg ht₂ (hy₂ x y e))
  refine ⟨hcv_set, fun y₁ hy₁ y₂ hy₂ hne t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  have hex : ∃ e₀ : Σ x y, Q x y, y₁ e₀.2.2 ≠ y₂ e₀.2.2 := by
    by_contra h
    push Not at h
    exact hne (funext fun x ↦ funext fun y ↦ funext fun e ↦ h ⟨x, y, e⟩)
  obtain ⟨e₀, he₀⟩ := hex
  simp only [totalDissipation_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · have hcv := (convexOn_edgeDissipation μ hr e (hμ e.2.2).2 (s := s)).2
      (hy₁ _ _ e.2.2) (hy₂ _ _ e.2.2) ht₁.le ht₂.le hsum
    simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using hcv
  · have hsc := (strictConvexOn_edgeDissipation μ hr e₀ (hμ e₀.2.2).1
        (hμ e₀.2.2).2 (s := s)).2
      (hy₁ _ _ e₀.2.2) (hy₂ _ _ e₀.2.2) he₀ ht₁ ht₂ hsum
    simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using hsc

end UnitFlowAndDissipation

section LimitCaseB

variable {V : Type*} [Fintype V] {Q : V → V → Type*} [∀ x y, Fintype (Q x y)]

/-- Every unit $(a,b)$-flow carries at least unit current on every $(a,b)$-bridge: if $y$ is a unit
flow and $e$ is an $(a,b)$-bridge, then $1 \le y_e$. -/
theorem one_le_of_isBridge {a b : V} (y : UnitFlow Q a b) {e : Σ x y, Q x y}
    (he : IsBridge Q a b e) : 1 ≤ y.toFun e.2.2 := by
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition (f := y.toFun) y.nonneg
  have hbridge : ∀ p ∈ D.paths, e ∈ p.walk.arrows := fun p hp ↦ by
    obtain rfl : p.source = a := D.source_eq_of_mem_paths (f := y.toFlow) hp
    obtain rfl : p.target = b := D.target_eq_of_mem_paths (f := y.toFlow) hp
    exact he p.walk (D.isPath_walk p hp)
  have hsum_path : D.pathAssignment e.2.2 = (D.paths.map WeightedWalk.weight).sum := by
    rw [PathCycleDecomposition.pathAssignment_def]
    simp only [Pi.list_sum_apply, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left fun p hp ↦ D.assignment_apply_of_mem_arrows hp (hbridge p hp)
  have hone : 1 = D.pathAssignment e.2.2 := by
    rw [hsum_path, D.sum_weight_paths_eq_val (f := y.toFlow), y.toFlow_val]
  rw [hone]
  exact D.pathAssignment_le e.1 e.2.1 e.2.2

/-- **Lower bound for Case B ($r = s > 0$)**: for any network with finite edge lengths and any unit
$(a,b)$-flow $y$, $(1 + 1/r) F^*(y) \ge \mu_{a,b}$ when an $(a,b)$-path exists. -/
theorem bridgeDist_le_totalDissipation {a b : V} (μ : Assignment Q ℝ≥0∞)
    (hfin : ∀ ⦃x y : V⦄ (e : Q x y), μ e < ⊤) (hreach : Nonempty (ArrowWalk Q a b))
    {r : ℝ} (hr : 0 < r) (y : UnitFlow Q a b) :
    (bridgeDist Q μ a b).toReal ≤ (1 + 1 / r) * totalDissipation Q μ r r y.toFun := by
  classical
  rw [bridgeDist_of_nonempty μ hreach, ENNReal.toReal_sum (fun e _ ↦ (hfin e.2.2).ne),
    rescaled_totalDissipation_eq μ hfin hr]
  calc ∑ e ∈ bridgeFinset Q a b, (μ e.2.2).toReal
      ≤ ∑ e ∈ bridgeFinset Q a b, (μ e.2.2).toReal * (y.toFun e.2.2) ^ (1 + 1 / r) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have hy1 : 1 ≤ y.toFun e.2.2 := one_le_of_isBridge y (mem_bridgeFinset.1 he)
        have hrpow : 1 ≤ (y.toFun e.2.2) ^ (1 + 1 / r) := Real.one_le_rpow hy1 (by positivity)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow ENNReal.toReal_nonneg
    _ ≤ ∑ e : Σ x y, Q x y, (μ e.2.2).toReal * (y.toFun e.2.2) ^ (1 + 1 / r) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (y.nonneg _ _ e.2.2) _)

private noncomputable def avgPathAssignment {a b : V}
    (L : List (ArrowWalk Q a b)) : Assignment Q ℝ :=
  if L = [] then 0 else ((L.length : ℝ)⁻¹) • (L.map (fun p ↦ walkAssignment p (1 : ℝ))).sum

omit [Fintype V] [∀ x y, Fintype (Q x y)] in
private lemma avgPathAssignment_apply {a b : V} (L : List (ArrowWalk Q a b))
    (hne : L ≠ []) {x y : V} (e : Q x y) :
    avgPathAssignment L e =
      (L.length : ℝ)⁻¹ * (L.map (fun p ↦ walkAssignment p (1 : ℝ) e)).sum := by
  rw [avgPathAssignment]
  simp only [hne, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.list_sum_apply, List.map_map,
    Function.comp_def]

omit [Fintype V] [∀ x y, Fintype (Q x y)] in
private lemma avgPathAssignment_nonneg {a b : V} (L : List (ArrowWalk Q a b)) :
    0 ≤ avgPathAssignment L := by
  by_cases hne : L = []
  · subst hne; simp [avgPathAssignment]
  · intro x y e
    rw [avgPathAssignment_apply L hne]
    refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (List.sum_nonneg fun z hz ↦ ?_)
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
    exact walkAssignment_nonneg p zero_le_one _ _ e

private lemma excessAt_list_sum (l : List (Assignment Q ℝ)) (v : V) :
    excessAt l.sum v = (l.map (fun f ↦ excessAt f v)).sum := by
  induction l with
  | nil => simp [excessAt_zero]
  | cons f l ih => simp [excessAt_add, ih]

private lemma excessAt_smul (c : ℝ) (f : Assignment Q ℝ) (v : V) :
    excessAt (c • f) v = c * excessAt f v := by
  simp only [excessAt_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← mul_sub]

private lemma avgPathAssignment_excessAt {a b : V} (hab : a ≠ b)
    (L : List (ArrowWalk Q a b)) (hne : L ≠ []) :
    (∀ v, v ≠ a → v ≠ b → excessAt (avgPathAssignment L) v = 0) ∧
      excessAt (avgPathAssignment L) b = 1 := by
  classical
  have havg : avgPathAssignment L =
      ((L.length : ℝ)⁻¹) • (L.map (fun p ↦ walkAssignment p (1 : ℝ))).sum := by
    rw [avgPathAssignment]
    simp only [hne, ↓reduceIte]
  have hex : ∀ v, excessAt (avgPathAssignment L) v =
      (L.length : ℝ)⁻¹ * (L.map (fun p ↦ excessAt (walkAssignment p (1 : ℝ)) v)).sum := by
    intro v
    rw [havg, excessAt_smul, excessAt_list_sum, List.map_map]
    rfl
  have hlen : (L.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_pos_of_ne_nil hne).ne'
  refine ⟨fun v hva hvb ↦ ?_, ?_⟩
  · rw [hex v]
    have hz : (L.map fun p ↦ excessAt (walkAssignment p (1 : ℝ)) v).sum = 0 := by
      refine List.sum_eq_zero fun z hz ↦ ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
      simp [excessAt_walkAssignment, hva, hvb]
    rw [hz, mul_zero]
  · rw [hex b]
    have hones : L.map (fun p ↦ excessAt (walkAssignment p (1 : ℝ)) b) =
        List.replicate L.length (1 : ℝ) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp [excessAt_walkAssignment, hab.symm]
    rw [hones, List.sum_replicate, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hlen]

/-- When $a \ne b$ and an $(a,b)$-path exists, there exists a unit $(a,b)$-flow $y_0$ equal to
$1$ on every $(a,b)$-bridge and strictly less than $1$ on every non-bridge. -/
theorem exists_unitFlow_bridges_saturating {a b : V} (hab : a ≠ b)
    (hreach : Nonempty (ArrowWalk Q a b)) :
    ∃ y₀ : UnitFlow Q a b,
      (∀ e : Σ x y, Q x y, IsBridge Q a b e → y₀.toFun e.2.2 = 1) ∧
      (∀ e : Σ x y, Q x y, ¬ IsBridge Q a b e → y₀.toFun e.2.2 < 1) := by
  classical
  obtain ⟨w₀⟩ := hreach
  obtain ⟨p₀, hp₀, -⟩ := w₀.exists_isPath_arrows_subset
  let S : Finset (Σ x y, Q x y) := Finset.univ.filter (fun e ↦ ¬ IsBridge Q a b e)
  have hpath : ∀ e ∈ S, ∃ p : ArrowWalk Q a b, p.IsPath ∧ e ∉ p.arrows := by
    intro e he
    have hnb : ¬ IsBridge Q a b e := (Finset.mem_filter.1 he).2
    rw [isBridge_iff] at hnb
    push Not at hnb
    exact hnb
  choose f hfpath hfnot using hpath
  let L₁ : List (ArrowWalk Q a b) := S.toList.map (fun x ↦ if hx : x ∈ S then f x hx else p₀)
  let L : List (ArrowWalk Q a b) := p₀ :: L₁
  have hne : L ≠ [] := List.cons_ne_nil _ _
  have hL_isPath : ∀ p ∈ L, p.IsPath := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact hp₀
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp'
      split_ifs with hx
      · exact hfpath x hx
      · exact hp₀
  have hlen_pos : (0 : ℝ) < L.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hne)
  obtain ⟨hcon, hsink⟩ := avgPathAssignment_excessAt hab L hne
  refine ⟨⟨avgPathAssignment L, avgPathAssignment_nonneg L, hcon, hsink⟩, ?_, ?_⟩
  · intro e he
    change avgPathAssignment L e.2.2 = 1
    rw [avgPathAssignment_apply L hne]
    have hall : L.map (fun p ↦ walkAssignment p (1 : ℝ) e.2.2) =
        List.replicate L.length (1 : ℝ) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hiL : i < L.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_replicate]
      have hmem : L[i]'hiL ∈ L := List.getElem_mem hiL
      have hp : (L[i]'hiL).IsPath := hL_isPath _ hmem
      exact walkAssignment_eq_of_mem hp.nodup_arrows 1 (he (L[i]'hiL) hp)
    rw [hall, List.sum_replicate, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hlen_pos.ne']
  · intro e he
    change avgPathAssignment L e.2.2 < 1
    have heS : e ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
    have havoid_mem : f e heS ∈ L := by
      refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, Finset.mem_toList.2 heS, ?_⟩)
      simp [heS]
    rw [avgPathAssignment_apply L hne]
    have hlt_sum : (L.map fun p ↦ walkAssignment p (1 : ℝ) e.2.2).sum ≤
        (L.length : ℝ) - 1 := by
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem havoid_mem
      have hsub : ∀ l : List (ArrowWalk Q a b), (∀ p ∈ l, p ∈ L) →
          (l.map fun p ↦ walkAssignment p (1 : ℝ) e.2.2).sum ≤ l.length := fun l hlL ↦ by
        have := List.sum_le_length_nsmul (l.map fun p ↦ walkAssignment p (1 : ℝ) e.2.2) 1
          fun z hz ↦ by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
            exact walkAssignment_le (hL_isPath p (hlL p hp)).nodup_arrows zero_le_one e.2.2
        simpa using this
      have hs1 := hsub l₁ fun p hp ↦ hl ▸ List.mem_append_left _ hp
      have hs2 := hsub l₂ fun p hp ↦ hl ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp)
      have hzero : walkAssignment (f e heS) (1 : ℝ) e.2.2 = 0 :=
        walkAssignment_eq_zero_of_notMem _ 1 (hfnot e heS)
      have hlen_l : L.length = l₁.length + 1 + l₂.length := by
        have hlen := congrArg List.length hl
        simp only [List.length_append, List.length_cons] at hlen
        omega
      have hlen_real : (L.length : ℝ) - 1 = (l₁.length : ℝ) + (l₂.length : ℝ) := by
        rw [hlen_l]; push_cast; ring
      calc (L.map fun p ↦ walkAssignment p (1 : ℝ) e.2.2).sum
          = (l₁.map fun p ↦ walkAssignment p (1 : ℝ) e.2.2).sum + 0 +
              (l₂.map fun p ↦ walkAssignment p (1 : ℝ) e.2.2).sum := by
            rw [hl, List.map_append, List.map_cons, List.sum_append, List.sum_cons, hzero,
              add_assoc]
        _ ≤ (l₁.length : ℝ) + (l₂.length : ℝ) := by linarith
        _ = (L.length : ℝ) - 1 := hlen_real.symm
    have hlt : (L.length : ℝ)⁻¹ * (L.map fun p ↦ walkAssignment p (1 : ℝ) e.2.2).sum ≤
        (L.length : ℝ)⁻¹ * ((L.length : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hlt_sum (inv_nonneg.2 hlen_pos.le)
    refine hlt.trans_lt ?_
    rw [mul_sub, inv_mul_cancel₀ hlen_pos.ne', mul_one, sub_lt_self_iff]
    exact inv_pos.2 hlen_pos

private lemma tendsto_rpow_one_add_inv_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun r : ℝ ↦ x ^ (1 + 1 / r)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ 1 + 1 / r) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hinv : Tendsto (fun r : ℝ ↦ 1 / r) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    exact tendsto_const_nhds.add_atTop hinv
  exact (tendsto_rpow_atTop_of_base_lt_one x (by linarith) hx1).comp h1

/-- **Limit Case B convergence (`r = s → 0⁺`)**: when $a \ne b$, an $(a,b)$-path exists, and
every edge length $\mu_e < \infty$ is finite, the infimum of $(1 + 1/r) F^*(y)$ over all unit
$(a,b)$-flows $y$ converges to $\mu_{a,b}$ as $r = s \to 0^+$. -/
theorem tendsto_sInf_totalDissipation {a b : V} (hab : a ≠ b)
    (hreach : Nonempty (ArrowWalk Q a b)) (μ : Assignment Q ℝ≥0∞)
    (hfin : ∀ ⦃x y : V⦄ (e : Q x y), μ e < ⊤) :
    Tendsto
      (fun r : ℝ ↦
        sInf ((fun y : UnitFlow Q a b ↦
          (1 + 1 / r) * totalDissipation Q μ r r y.toFun) '' Set.univ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (bridgeDist Q μ a b).toReal) := by
  classical
  obtain ⟨y₀, hy0_bridge, hy0_nonbridge⟩ := exists_unitFlow_bridges_saturating hab hreach
  have hupp : Tendsto
      (fun r : ℝ ↦ (1 + 1 / r) * totalDissipation Q μ r r y₀.toFun)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (bridgeDist Q μ a b).toReal) := by
    have hsplit : ∀ e : Σ x y, Q x y,
        Tendsto (fun r : ℝ ↦ (μ e.2.2).toReal * (y₀.toFun e.2.2) ^ (1 + 1 / r))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (if IsBridge Q a b e then (μ e.2.2).toReal else 0)) := by
      intro e
      by_cases he : IsBridge Q a b e
      · simp only [he, ↓reduceIte, hy0_bridge e he, Real.one_rpow, mul_one]
        exact tendsto_const_nhds
      · simp only [he, ↓reduceIte]
        simpa only [mul_zero] using
          tendsto_const_nhds.mul
            (tendsto_rpow_one_add_inv_of_lt_one (y₀.nonneg _ _ e.2.2) (hy0_nonbridge e he))
    have hsum := tendsto_finsetSum Finset.univ fun e _ ↦ hsplit e
    have htarget : (∑ e : Σ x y, Q x y, if IsBridge Q a b e then (μ e.2.2).toReal else 0) =
        (bridgeDist Q μ a b).toReal := by
      rw [bridgeDist_of_nonempty μ hreach, ENNReal.toReal_sum (fun e _ ↦ (hfin e.2.2).ne),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp [mem_bridgeFinset]
    rw [htarget] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (rescaled_totalDissipation_eq μ hfin hr y₀.toFun).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine le_csInf ⟨_, y₀, Set.mem_univ _, rfl⟩ ?_
    rintro _ ⟨y, -, rfl⟩
    exact bridgeDist_le_totalDissipation μ hfin hreach hr y
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    exact csInf_le ⟨0, fun _ ⟨y, _, hy⟩ ↦
      hy ▸ mul_nonneg (by positivity) (totalDissipation_nonneg μ hfin hr' y.toFun y.nonneg)⟩
      ⟨y₀, Set.mem_univ _, rfl⟩

end LimitCaseB

section MinimizerProperties

variable {V : Type*} [Fintype V] {Q : V → V → Type*} [∀ x y, Fintype (Q x y)]

/-- An assignment `y : Assignment Q ℝ` can be flattened to the finite arrow index type
`(Σ x y, Q x y) → ℝ` via a canonical linear equivalence. -/
private def assignmentSigmaEquiv : Assignment Q ℝ ≃ ((Σ x y, Q x y) → ℝ) where
  toFun y a := y a.2.2
  invFun f _ _ e := f ⟨_, _, e⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Existence and uniqueness of minimal-dissipation unit flows**: if $a \ne b$, an $(a,b)$-path
exists, every edge length satisfies $0 < \mu_e < \infty$, and $r, s > 0$, there exists a unique
unit $(a,b)$-flow $y^*$ minimizing `totalDissipation`. -/
theorem existsUnique_isMin_totalDissipation {a b : V} (hab : a ≠ b)
    (hreach : Nonempty (ArrowWalk Q a b)) (μ : Assignment Q ℝ≥0∞)
    (hμ : ∀ ⦃x y : V⦄ (e : Q x y), 0 < μ e ∧ μ e < ⊤) {r s : ℝ} (hr : 0 < r) :
    ∃! ystar : UnitFlow Q a b,
      ∀ y : UnitFlow Q a b,
        totalDissipation Q μ r s ystar.toFun ≤ totalDissipation Q μ r s y.toFun := by
  classical
  obtain ⟨y₀, -, -⟩ := exists_unitFlow_bridges_saturating hab hreach
  let cmin : ℝ := Finset.univ.inf'
    (by
      rw [Finset.univ_nonempty_iff]
      obtain ⟨w⟩ := hreach
      obtain ⟨p, -, -⟩ := w.exists_isPath_arrows_subset
      obtain ⟨e, -⟩ := List.exists_mem_of_ne_nil p.arrows (p.arrows_ne_nil hab)
      exact ⟨e⟩)
    (fun e : Σ x y, Q x y ↦ (μ e.2.2).toReal ^ (s / r) / (1 + 1 / r))
  have hcmin_pos : 0 < cmin := by
    rw [Finset.lt_inf'_iff]
    intro e _
    exact div_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos (hμ e.2.2).1.ne' (hμ e.2.2).2.ne) _)
      (by positivity)
  let M : ℝ := (totalDissipation Q μ r s y₀.toFun / cmin + 1) ^ ((1 + 1 / r)⁻¹ : ℝ)
  let U : Set ((Σ x y, Q x y) → ℝ) :=
    {f | (∀ e, 0 ≤ f e ∧ f e ≤ M) ∧
      (∀ v, v ≠ a → v ≠ b → excessAt (assignmentSigmaEquiv.symm f) v = 0) ∧
      excessAt (assignmentSigmaEquiv.symm f) b = 1}
  have hU_compact : IsCompact U := by
    refine IsCompact.of_isClosed_subset
      (isCompact_Icc (a := fun _ : Σ x y, Q x y ↦ (0 : ℝ)) (b := fun _ ↦ M)) ?_ ?_
    · have hU_eq : U = Set.Icc (fun _ : Σ x y, Q x y ↦ (0 : ℝ)) (fun _ ↦ M) ∩
          ((⋂ (v : V) (_ : v ≠ a) (_ : v ≠ b),
              {f : (Σ x y, Q x y) → ℝ | excessAt (assignmentSigmaEquiv.symm f) v = 0}) ∩
            {f : (Σ x y, Q x y) → ℝ | excessAt (assignmentSigmaEquiv.symm f) b = 1}) := by
        ext f
        simp only [U, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Set.mem_iInter,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨fun e ↦ (h1 e).1, fun e ↦ (h1 e).2⟩, h2, h3⟩,
          fun ⟨⟨h1a, h1b⟩, h2, h3⟩ ↦ ⟨fun e ↦ ⟨h1a e, h1b e⟩, h2, h3⟩⟩
      rw [hU_eq]
      have hcont_ex : ∀ v : V, Continuous (fun f : (Σ x y, Q x y) → ℝ ↦
          excessAt (assignmentSigmaEquiv.symm f) v) := fun v ↦ by
        simp only [excessAt_def]
        exact Continuous.sub
          (continuous_finsetSum Finset.univ fun w _ ↦
            continuous_finsetSum Finset.univ fun e _ ↦ continuous_apply (⟨w, v, e⟩ : Σ x y, Q x y))
          (continuous_finsetSum Finset.univ fun w _ ↦
            continuous_finsetSum Finset.univ fun e _ ↦ continuous_apply (⟨v, w, e⟩ : Σ x y, Q x y))
      refine isClosed_Icc.inter (IsClosed.inter ?_ ?_)
      · exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_eq (hcont_ex v) continuous_const
      · exact isClosed_eq (hcont_ex b) continuous_const
    · intro f hf
      exact ⟨fun e ↦ hf.1 e |>.1, fun e ↦ hf.1 e |>.2⟩
  have hbound : ∀ y : UnitFlow Q a b,
      totalDissipation Q μ r s y.toFun ≤ totalDissipation Q μ r s y₀.toFun →
      ∀ e : Σ x y, Q x y, y.toFun e.2.2 ≤ M := by
    intro y hy e
    have he_le : edgeDissipation Q μ r s e (y.toFun e.2.2) ≤ totalDissipation Q μ r s y.toFun :=
      Finset.single_le_sum
        (fun e' _ ↦ edgeDissipation_nonneg μ hr e' (hμ e'.2.2).2 (y.nonneg _ _ e'.2.2))
        (Finset.mem_univ e)
    have hcoeff : cmin ≤ (μ e.2.2).toReal ^ (s / r) / (1 + 1 / r) :=
      Finset.inf'_le _ (Finset.mem_univ e)
    have hrpow_le : cmin * (y.toFun e.2.2) ^ (1 + 1 / r) ≤
        totalDissipation Q μ r s y₀.toFun := by
      have h1 : cmin * (y.toFun e.2.2) ^ (1 + 1 / r) ≤ edgeDissipation Q μ r s e (y.toFun e.2.2) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (y.nonneg _ _ e.2.2) _)
      exact h1.trans (he_le.trans hy)
    have hyr_le : (y.toFun e.2.2) ^ (1 + 1 / r) ≤ totalDissipation Q μ r s y₀.toFun / cmin + 1 := by
      have hdiv := (le_div_iff₀' hcmin_pos).2 hrpow_le
      linarith
    have hp_pos : 0 < (1 + 1 / r : ℝ) := by positivity
    calc y.toFun e.2.2
        = ((y.toFun e.2.2) ^ (1 + 1 / r)) ^ ((1 + 1 / r)⁻¹ : ℝ) := by
          rw [← Real.rpow_mul (y.nonneg _ _ e.2.2), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
      _ ≤ (totalDissipation Q μ r s y₀.toFun / cmin + 1) ^ ((1 + 1 / r)⁻¹ : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (y.nonneg _ _ e.2.2) _) hyr_le (by positivity)
  have hy0_mem : assignmentSigmaEquiv y₀.toFun ∈ U := by
    refine ⟨fun e ↦ ⟨y₀.nonneg _ _ e.2.2, hbound y₀ le_rfl e⟩, y₀.conserve, y₀.excessAt_sink⟩
  let obj : ((Σ x y, Q x y) → ℝ) → ℝ := fun f ↦
    totalDissipation Q μ r s (assignmentSigmaEquiv.symm f)
  have hobj_cont : Continuous obj := by
    simp only [obj, totalDissipation_def, edgeDissipation_def]
    refine continuous_finsetSum Finset.univ fun e _ ↦ continuous_const.mul ?_
    exact (continuous_apply e).rpow_const (fun _ ↦ Or.inr (by positivity))
  obtain ⟨fstar, hfstarU, hfstar_min⟩ :=
    hU_compact.exists_isMinOn ⟨_, hy0_mem⟩ hobj_cont.continuousOn
  let ystar : UnitFlow Q a b :=
    { toFun := assignmentSigmaEquiv.symm fstar
      nonneg := fun x y e ↦ (hfstarU.1 ⟨x, y, e⟩).1
      conserve := hfstarU.2.1
      excessAt_sink := hfstarU.2.2 }
  refine ⟨ystar, fun y ↦ ?_, fun y' hy' ↦ ?_⟩
  · by_cases hy : totalDissipation Q μ r s y.toFun ≤ totalDissipation Q μ r s y₀.toFun
    · have hyU : assignmentSigmaEquiv y.toFun ∈ U :=
        ⟨fun e ↦ ⟨y.nonneg _ _ e.2.2, hbound y hy e⟩, y.conserve, y.excessAt_sink⟩
      exact hfstar_min hyU
    · have hy0_ge : obj fstar ≤ obj (assignmentSigmaEquiv y₀.toFun) := hfstar_min hy0_mem
      exact hy0_ge.trans (le_of_not_ge hy)
  · have hsc := strictConvexOn_totalDissipation μ hr hμ (s := s)
    by_contra hne
    have hfun_ne : y'.toFun ≠ ystar.toFun := fun h ↦ hne (UnitFlow.ext h)
    let ymid := y'.mix ystar (t₁ := 1 / 2) (t₂ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hlt := hsc.2 y'.nonneg ystar.nonneg hfun_ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmid_ge : totalDissipation Q μ r s ystar.toFun ≤ totalDissipation Q μ r s ymid.toFun := by
      by_cases hy0 : totalDissipation Q μ r s ymid.toFun ≤ totalDissipation Q μ r s y₀.toFun
      · exact hfstar_min ⟨fun e ↦ ⟨ymid.nonneg _ _ e.2.2, hbound ymid hy0 e⟩,
          ymid.conserve, ymid.excessAt_sink⟩
      · exact (hfstar_min hy0_mem).trans (le_of_not_ge hy0)
    have hy'_eq : totalDissipation Q μ r s y'.toFun = totalDissipation Q μ r s ystar.toFun :=
      le_antisymm (hy' ystar) (by
        by_cases hy : totalDissipation Q μ r s y'.toFun ≤ totalDissipation Q μ r s y₀.toFun
        · exact hfstar_min ⟨fun e ↦ ⟨y'.nonneg _ _ e.2.2, hbound y' hy e⟩,
            y'.conserve, y'.excessAt_sink⟩
        · exact (hfstar_min hy0_mem).trans (le_of_not_ge hy))
    have hRHS : (1 / 2 : ℝ) • totalDissipation Q μ r s y'.toFun +
        (1 / 2 : ℝ) • totalDissipation Q μ r s ystar.toFun =
        totalDissipation Q μ r s ystar.toFun := by
      rw [smul_eq_mul, smul_eq_mul, hy'_eq]
      ring
    have hLHS : ymid.toFun = (1 / 2 : ℝ) • y'.toFun + (1 / 2 : ℝ) • ystar.toFun := rfl
    rw [← hLHS, hRHS] at hlt
    exact hlt.not_ge hmid_ge

private lemma unitFlow_eq_pathAssignment_of_cycles_eq_nil {a b : V} {y : UnitFlow Q a b}
    (D : PathCycleDecomposition y.toFun) (hcyc : D.cycles = []) :
    y.toFun = D.pathAssignment := by
  have h := D.pathAssignment_add_cycleAssignment
  rw [PathCycleDecomposition.cycleAssignment_def, hcyc, List.map_nil, List.sum_nil, add_zero] at h
  exact h.symm

/-- If a unit $(a,b)$-flow $y$ has a cycle-free path–cycle decomposition (`D.cycles = []`), then
$y_e \le 1$ on every edge $e$. -/
theorem unitFlow_le_one_of_cycles_eq_nil {a b : V} {y : UnitFlow Q a b}
    (D : PathCycleDecomposition y.toFun) (hcyc : D.cycles = []) {x y' : V} (e : Q x y') :
    y.toFun e ≤ 1 := by
  rw [unitFlow_eq_pathAssignment_of_cycles_eq_nil D hcyc]
  have hle := D.pathAssignment_apply_le_val (f := y.toFlow) e
  rw [UnitFlow.toFlow_val] at hle
  exact hle

private lemma totalDissipation_sub_cycle_lt {a b : V} (μ : Assignment Q ℝ≥0∞)
    (hμ : ∀ ⦃x y : V⦄ (e : Q x y), 0 < μ e ∧ μ e < ⊤) {r s : ℝ} (hr : 0 < r)
    (y : UnitFlow Q a b) {v : V} (c : ArrowWalk Q v v) (hc : c.IsCycle)
    (hc_pos : ∀ e ∈ c.arrows, 0 < y.toFun e.2.2) :
    ∃ y' : UnitFlow Q a b,
      totalDissipation Q μ r s y'.toFun < totalDissipation Q μ r s y.toFun := by
  classical
  have hne : c.arrows ≠ [] := hc.arrows_ne_nil
  let δ : ℝ := c.bottleneck y.toFun hne
  have hδ_pos : 0 < δ := ArrowWalk.lt_bottleneck_iff.2 hc_pos
  have hle_y : walkAssignment c δ ≤ y.toFun :=
    walkAssignment_bottleneck_le y.nonneg hc.nodup_arrows hne
  let y' : UnitFlow Q a b :=
    { toFun := y.toFun - walkAssignment c δ
      nonneg := fun x' y'' e ↦ sub_nonneg.2 (hle_y x' y'' e)
      conserve := fun z hza hzb ↦ by
        rw [excessAt_sub, y.conserve z hza hzb,
          (isCirculation_iff _).1 (isCirculation_walkAssignment c δ) z, sub_zero]
      excessAt_sink := by
        rw [excessAt_sub, y.excessAt_sink,
          (isCirculation_iff _).1 (isCirculation_walkAssignment c δ) b, sub_zero] }
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil c.arrows hne
  refine ⟨y', ?_⟩
  simp only [totalDissipation_def]
  refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · have hle : y'.toFun e.2.2 ≤ y.toFun e.2.2 :=
      sub_le_self _ (walkAssignment_nonneg c hδ_pos.le _ _ e.2.2)
    have hpow : (y'.toFun e.2.2) ^ (1 + 1 / r) ≤ (y.toFun e.2.2) ^ (1 + 1 / r) :=
      Real.rpow_le_rpow (y'.nonneg _ _ e.2.2) hle (by positivity)
    exact mul_le_mul_of_nonneg_left hpow
      (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity))
  · have hy'_lt : y'.toFun e₀.2.2 < y.toFun e₀.2.2 := by
      change y.toFun e₀.2.2 - walkAssignment c δ e₀.2.2 < y.toFun e₀.2.2
      rw [walkAssignment_eq_of_mem hc.nodup_arrows δ he₀]
      linarith
    have hpow_lt : (y'.toFun e₀.2.2) ^ (1 + 1 / r) < (y.toFun e₀.2.2) ^ (1 + 1 / r) :=
      Real.rpow_lt_rpow (y'.nonneg _ _ e₀.2.2) hy'_lt (by positivity)
    have hcoeff_pos : 0 < (μ e₀.2.2).toReal ^ (s / r) / (1 + 1 / r) :=
      div_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos (hμ e₀.2.2).1.ne' (hμ e₀.2.2).2.ne) _)
        (by positivity)
    exact mul_lt_mul_of_pos_left hpow_lt hcoeff_pos

private lemma isMin_totalDissipation_isAcyclic {a b : V} (μ : Assignment Q ℝ≥0∞)
    (hμ : ∀ ⦃x y : V⦄ (e : Q x y), 0 < μ e ∧ μ e < ⊤) {r s : ℝ} (hr : 0 < r)
    {ystar : UnitFlow Q a b}
    (hmin : ∀ y : UnitFlow Q a b,
      totalDissipation Q μ r s ystar.toFun ≤ totalDissipation Q μ r s y.toFun)
    {v : V} (c : ArrowWalk Q v v) (hc : c.IsCycle) :
    ¬ ∀ e ∈ c.arrows, 0 < ystar.toFun e.2.2 := by
  intro hpos
  obtain ⟨y', hy'⟩ := totalDissipation_sub_cycle_lt μ hμ hr ystar c hc hpos
  exact hy'.not_ge (hmin y')

/-- Every unit flow minimizing `totalDissipation` when $0 < \mu_e < \infty$ and $r > 0$ is
acyclic: any path–cycle decomposition has no cycle components, so $y^*_e \le 1$ on every edge. -/
theorem isMin_totalDissipation_cycles_eq_nil {a b : V} (μ : Assignment Q ℝ≥0∞)
    (hμ : ∀ ⦃x y : V⦄ (e : Q x y), 0 < μ e ∧ μ e < ⊤) {r s : ℝ} (hr : 0 < r)
    {ystar : UnitFlow Q a b}
    (hmin : ∀ y : UnitFlow Q a b,
      totalDissipation Q μ r s ystar.toFun ≤ totalDissipation Q μ r s y.toFun)
    (D : PathCycleDecomposition ystar.toFun) :
    D.cycles = [] := by
  by_contra hne
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil D.cycles hne
  exact isMin_totalDissipation_isAcyclic μ hμ hr hmin c.walk (D.isCycle_walk c hc)
    fun _ he ↦ D.pos_of_mem_arrows_of_mem_cycles hc he

/-- Consequently, for $0 < \mu_e < \infty$ and $r > 0$, a minimal-dissipation unit flow satisfies
$y^*_e \le 1$ everywhere and $y^*_e = 1$ on every $(a,b)$-bridge. -/
theorem isMin_totalDissipation_le_one_and_bridge_eq_one {a b : V} (μ : Assignment Q ℝ≥0∞)
    (hμ : ∀ ⦃x y : V⦄ (e : Q x y), 0 < μ e ∧ μ e < ⊤) {r s : ℝ} (hr : 0 < r)
    {ystar : UnitFlow Q a b}
    (hmin : ∀ y : UnitFlow Q a b,
      totalDissipation Q μ r s ystar.toFun ≤ totalDissipation Q μ r s y.toFun) :
    (∀ ⦃x y : V⦄ (e : Q x y), ystar.toFun e ≤ 1) ∧
      (∀ e : Σ x y, Q x y, IsBridge Q a b e → ystar.toFun e.2.2 = 1) := by
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition (f := ystar.toFun) ystar.nonneg
  have hcyc := isMin_totalDissipation_cycles_eq_nil μ hμ hr hmin D
  have hle : ∀ ⦃x y : V⦄ (e : Q x y), ystar.toFun e ≤ 1 :=
    fun x y e ↦ unitFlow_le_one_of_cycles_eq_nil D hcyc e
  exact ⟨hle, fun e he ↦ le_antisymm (hle e.2.2) (one_le_of_isBridge ystar he)⟩

private lemma mem_arrows_of_cycles_eq_nil_eq_one {a b : V} {y : UnitFlow Q a b}
    (D : PathCycleDecomposition y.toFun) (hcyc : D.cycles = [])
    {e₀ : Σ x y, Q x y} (hye0 : y.toFun e₀.2.2 = 1) :
    ∀ p ∈ D.paths, e₀ ∈ p.walk.arrows := by
  have hy_path : y.toFun = D.pathAssignment := unitFlow_eq_pathAssignment_of_cycles_eq_nil D hcyc
  have hsum_one : (D.paths.map WeightedWalk.weight).sum = 1 := by
    rw [D.sum_weight_paths_eq_val (f := y.toFlow), y.toFlow_val]
  intro p hp
  by_contra hp_not
  have hle_w : ∀ q ∈ D.paths, q.assignment e₀.2.2 ≤ q.weight := fun q hq ↦ by
    rw [WeightedWalk.assignment_def]
    exact walkAssignment_le (D.isPath_walk q hq).nodup_arrows
      (D.weight_pos_of_mem_paths q hq).le _
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hp
  have hsum_path : D.pathAssignment e₀.2.2 = (D.paths.map fun q ↦ q.assignment e₀.2.2).sum := by
    rw [PathCycleDecomposition.pathAssignment_def]
    simp only [Pi.list_sum_apply, List.map_map, Function.comp_def]
  have hlt_one : D.pathAssignment e₀.2.2 < 1 := by
    rw [hsum_path, ← hsum_one, hl]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have hs1 : (l₁.map fun q ↦ q.assignment e₀.2.2).sum ≤ (l₁.map WeightedWalk.weight).sum :=
      List.sum_le_sum fun q hq ↦ hle_w q (hl ▸ List.mem_append_left _ hq)
    have hs2 : (l₂.map fun q ↦ q.assignment e₀.2.2).sum ≤ (l₂.map WeightedWalk.weight).sum :=
      List.sum_le_sum fun q hq ↦
        hle_w q (hl ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have hp0 : p.assignment e₀.2.2 = 0 := by
      rw [WeightedWalk.assignment_def]
      exact walkAssignment_eq_zero_of_notMem p.walk p.weight hp_not
    have hpw : 0 < p.weight := D.weight_pos_of_mem_paths p hp
    linarith
  exact hlt_one.ne (by rw [← hy_path, hye0])

private lemma unitFlow_path_pos_of_mem {a b : V} {y : UnitFlow Q a b}
    (D : PathCycleDecomposition y.toFun) {p : WeightedWalk Q ℝ} (hp : p ∈ D.paths)
    {e : Σ x y, Q x y} (he : e ∈ p.walk.arrows) : 0 < y.toFun e.2.2 := by
  refine (D.weight_pos_of_mem_paths p hp).trans_le ?_
  rw [← D.assignment_apply_of_mem_arrows hp he]
  exact D.assignment_le_of_mem_paths hp e.1 e.2.1 e.2.2

private lemma totalDissipation_reroute_lt {a b : V} (μ : Assignment Q ℝ≥0∞)
    (hμ : ∀ ⦃x y : V⦄ (e : Q x y), 0 < μ e ∧ μ e < ⊤) {r s : ℝ} (hr : 0 < r)
    (ystar : UnitFlow Q a b) {u v : V} {a₀ : Q u v} (hye0 : ystar.toFun a₀ = 1)
    {x₁ x₂ : V} {wpath q' : ArrowWalk Q x₁ x₂} (hwpath_isPath : wpath.IsPath)
    (hq' : q'.IsPath) (he0_wpath : (⟨u, v, a₀⟩ : Σ x y, Q x y) ∈ wpath.arrows)
    (he0_not_q' : (⟨u, v, a₀⟩ : Σ x y, Q x y) ∉ q'.arrows)
    (hwpath_pos : ∀ e ∈ wpath.arrows, 0 < ystar.toFun e.2.2)
    (hq'_zero : ∀ e ∈ q'.arrows, ystar.toFun e.2.2 = 0) :
    ∃ y' : UnitFlow Q a b,
      totalDissipation Q μ r s y'.toFun < totalDissipation Q μ r s ystar.toFun := by
  classical
  let coeff : (Σ x y, Q x y) → ℝ := fun e ↦ (μ e.2.2).toReal ^ (s / r) / (1 + 1 / r)
  have hcoeff_pos : ∀ e, 0 < coeff e := fun e ↦
    div_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos (hμ e.2.2).1.ne' (hμ e.2.2).2.ne) _)
      (by positivity)
  let C : ℝ := ∑ e : Σ x y, Q x y, coeff e
  have hC_pos : 0 < C :=
    (hcoeff_pos ⟨u, v, a₀⟩).trans_le
      (Finset.single_le_sum (fun e _ ↦ (hcoeff_pos e).le) (Finset.mem_univ _))
  have hwpath_ne : wpath.arrows ≠ [] := List.ne_nil_of_mem he0_wpath
  let bneck : ℝ := wpath.bottleneck ystar.toFun hwpath_ne
  have hbneck_pos : 0 < bneck := ArrowWalk.lt_bottleneck_iff.2 hwpath_pos
  have hbneck_le : bneck ≤ 1 := by
    simpa only [bneck, hye0] using
      ArrowWalk.bottleneck_le (c := ystar.toFun) (hne := hwpath_ne) he0_wpath
  let δ : ℝ := min bneck ((coeff ⟨u, v, a₀⟩ / (2 * C)) ^ r)
  have hδ_pos : 0 < δ :=
    lt_min hbneck_pos (Real.rpow_pos_of_pos (div_pos (hcoeff_pos _) (mul_pos two_pos hC_pos)) _)
  have hδ_le_bneck : δ ≤ bneck := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := hδ_le_bneck.trans hbneck_le
  have hδ_le_bound : δ ≤ (coeff ⟨u, v, a₀⟩ / (2 * C)) ^ r := min_le_right _ _
  have hwa_le : walkAssignment wpath δ ≤ ystar.toFun := by
    refine (walkAssignment_mem_Icc hwpath_isPath.nodup_arrows hδ_pos.le ystar.nonneg ?_).2
    intro e he
    exact hδ_le_bneck.trans (ArrowWalk.bottleneck_le he)
  let y' : UnitFlow Q a b :=
    { toFun := ystar.toFun - walkAssignment wpath δ + walkAssignment q' δ
      nonneg := fun x y e ↦
        add_nonneg (sub_nonneg.2 (hwa_le x y e)) (walkAssignment_nonneg q' hδ_pos.le x y e)
      conserve := fun z hza hzb ↦ by
        rw [excessAt_add, excessAt_sub, ystar.conserve z hza hzb,
          excessAt_walkAssignment, excessAt_walkAssignment]
        ring
      excessAt_sink := by
        rw [excessAt_add, excessAt_sub, ystar.excessAt_sink,
          excessAt_walkAssignment, excessAt_walkAssignment]
        ring }
  have hdiff_e0 :
      edgeDissipation Q μ r s ⟨u, v, a₀⟩ (y'.toFun a₀) -
        edgeDissipation Q μ r s ⟨u, v, a₀⟩ (ystar.toFun a₀) ≤
        -(coeff ⟨u, v, a₀⟩ * δ) := by
    have hy'0 : y'.toFun a₀ = 1 - δ := by
      change ystar.toFun a₀ - walkAssignment wpath δ a₀ + walkAssignment q' δ a₀ = 1 - δ
      rw [hye0, walkAssignment_eq_of_mem hwpath_isPath.nodup_arrows δ he0_wpath,
        walkAssignment_eq_zero_of_notMem q' δ he0_not_q', add_zero]
    rw [hy'0, hye0, edgeDissipation_def, edgeDissipation_def, Real.one_rpow, mul_one]
    change coeff ⟨u, v, a₀⟩ * (1 - δ) ^ (1 + 1 / r) - coeff ⟨u, v, a₀⟩ ≤
      -(coeff ⟨u, v, a₀⟩ * δ)
    have hrpow_le : (1 - δ) ^ (1 + 1 / r) ≤ 1 - δ := by
      rcases eq_or_lt_of_le (sub_nonneg.2 hδ_le_one) with h0 | hxpos
      · rw [← h0, Real.zero_rpow (by positivity)]
      · rw [Real.rpow_add hxpos, Real.rpow_one]
        calc (1 - δ) * (1 - δ) ^ (1 / r)
            ≤ (1 - δ) * 1 :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_one hxpos.le (sub_le_self _ hδ_pos.le) (by positivity))
                hxpos.le
          _ = 1 - δ := mul_one _
    nlinarith [hcoeff_pos ⟨u, v, a₀⟩]
  have hdiff_other : ∀ e : Σ x y, Q x y,
      edgeDissipation Q μ r s e (y'.toFun e.2.2) -
        edgeDissipation Q μ r s e (ystar.toFun e.2.2) ≤
        coeff e * δ ^ (1 + 1 / r) := by
    intro e
    by_cases heq : e ∈ q'.arrows
    · have henot : e ∉ wpath.arrows := fun h ↦ (hwpath_pos e h).ne' (hq'_zero e heq)
      have hye' : y'.toFun e.2.2 = δ := by
        change ystar.toFun e.2.2 - walkAssignment wpath δ e.2.2 +
          walkAssignment q' δ e.2.2 = δ
        rw [hq'_zero e heq, walkAssignment_eq_zero_of_notMem wpath δ henot,
          walkAssignment_eq_of_mem hq'.nodup_arrows δ heq, sub_zero, zero_add]
      rw [hye', hq'_zero e heq, edgeDissipation_zero μ hr e (hμ e.2.2).2, sub_zero,
        edgeDissipation_def]
    · have hzero : walkAssignment q' δ e.2.2 = 0 := walkAssignment_eq_zero_of_notMem q' δ heq
      have hle_y : y'.toFun e.2.2 ≤ ystar.toFun e.2.2 := by
        change ystar.toFun e.2.2 - walkAssignment wpath δ e.2.2 +
          walkAssignment q' δ e.2.2 ≤ ystar.toFun e.2.2
        rw [hzero, add_zero]
        exact sub_le_self _ (walkAssignment_nonneg wpath hδ_pos.le _ _ e.2.2)
      have hdis_le : edgeDissipation Q μ r s e (y'.toFun e.2.2) ≤
          edgeDissipation Q μ r s e (ystar.toFun e.2.2) := by
        rw [edgeDissipation_def, edgeDissipation_def]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (y'.nonneg _ _ e.2.2) hle_y (by positivity)) (hcoeff_pos e).le
      have hrhs : 0 ≤ coeff e * δ ^ (1 + 1 / r) :=
        mul_nonneg (hcoeff_pos e).le (Real.rpow_nonneg hδ_pos.le _)
      linarith
  have hC_bound : C * δ ^ (1 / r) ≤ coeff ⟨u, v, a₀⟩ / 2 := by
    have hrpow_r : δ ^ (1 / r) ≤ ((coeff ⟨u, v, a₀⟩ / (2 * C)) ^ r) ^ (1 / r) :=
      Real.rpow_le_rpow hδ_pos.le hδ_le_bound (by positivity)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne', Real.rpow_one] at hrpow_r
    calc C * δ ^ (1 / r)
        ≤ C * (coeff ⟨u, v, a₀⟩ / (2 * C)) := mul_le_mul_of_nonneg_left hrpow_r hC_pos.le
      _ = coeff ⟨u, v, a₀⟩ / 2 := by field_simp [hC_pos.ne']
  refine ⟨y', ?_⟩
  have hdiff_sum :
      totalDissipation Q μ r s y'.toFun - totalDissipation Q μ r s ystar.toFun ≤
        -(coeff ⟨u, v, a₀⟩ * δ) +
          (∑ e ∈ Finset.univ.erase (⟨u, v, a₀⟩ : Σ x y, Q x y),
            coeff e * δ ^ (1 + 1 / r)) := by
    rw [totalDissipation_def, totalDissipation_def, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨u, v, a₀⟩ : Σ x y, Q x y))]
    exact add_le_add hdiff_e0 (Finset.sum_le_sum fun e _ ↦ hdiff_other e)
  have herase_le :
      (∑ e ∈ Finset.univ.erase (⟨u, v, a₀⟩ : Σ x y, Q x y), coeff e * δ ^ (1 + 1 / r)) ≤
        C * δ ^ (1 + 1 / r) := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hδ_pos.le _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun e _ _ ↦
      (hcoeff_pos e).le
  have h1 : C * δ ^ (1 + 1 / r) ≤ δ * (coeff ⟨u, v, a₀⟩ / 2) := by
    rw [Real.rpow_add hδ_pos, Real.rpow_one, ← mul_assoc, mul_comm C δ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hC_bound hδ_pos.le
  have hcδ : 0 < coeff ⟨u, v, a₀⟩ * δ := mul_pos (hcoeff_pos ⟨u, v, a₀⟩) hδ_pos
  linarith

/-- **Strict non-bridge bound for minimal-dissipation flows**: whenever every edge length
satisfies $0 < \mu_e < \infty$ and $r > 0$, any minimal-dissipation unit $(a,b)$-flow $y^*$
satisfies $y^*_e < 1$ on every non-bridge $e$. (See
`counterexample_dissipation_zero_length_nonBridge_eq_one` for why $\mu_e > 0$ is necessary.) -/
theorem isMin_totalDissipation_lt_one_of_not_isBridge {a b : V} (μ : Assignment Q ℝ≥0∞)
    (hμ : ∀ ⦃x y : V⦄ (e : Q x y), 0 < μ e ∧ μ e < ⊤) {r s : ℝ} (hr : 0 < r)
    {ystar : UnitFlow Q a b}
    (hmin : ∀ y : UnitFlow Q a b,
      totalDissipation Q μ r s ystar.toFun ≤ totalDissipation Q μ r s y.toFun)
    {e₀ : Σ x y, Q x y} (he₀ : ¬ IsBridge Q a b e₀) :
    ystar.toFun e₀.2.2 < 1 := by
  classical
  rcases e₀ with ⟨u, v, a₀⟩
  have hle1 := (isMin_totalDissipation_le_one_and_bridge_eq_one μ hμ hr hmin).1 a₀
  refine lt_of_le_of_ne hle1 fun hye0 ↦ ?_
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition (f := ystar.toFun) ystar.nonneg
  have hcyc := isMin_totalDissipation_cycles_eq_nil μ hμ hr hmin D
  have hy_path : ystar.toFun = D.pathAssignment :=
    unitFlow_eq_pathAssignment_of_cycles_eq_nil D hcyc
  have hmem_all := mem_arrows_of_cycles_eq_nil_eq_one D hcyc hye0
  have hD_ne : D.paths ≠ [] := by
    have hsum_one : (D.paths.map WeightedWalk.weight).sum = 1 := by
      rw [D.sum_weight_paths_eq_val (f := ystar.toFlow), ystar.toFlow_val]
    intro h
    rw [h, List.map_nil, List.sum_nil] at hsum_one
    linarith
  obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil D.paths hD_ne
  let U : Set V := {z : V | ∃ p ∈ D.paths, ∃ hmem : ⟨u, v, a₀⟩ ∈ p.walk.arrows,
    z ∈ (p.walk.prefixBefore hmem).vertices}
  let W : Set V := {z : V | ∃ p ∈ D.paths, ∃ hmem : ⟨u, v, a₀⟩ ∈ p.walk.arrows,
    z ∈ (p.walk.suffixAfter hmem).vertices}
  have hmem₀ := hmem_all p₀ hp₀
  have hs₀ : p₀.source = a := D.source_eq_of_mem_paths (f := ystar.toFlow) hp₀
  have ht₀ : p₀.target = b := D.target_eq_of_mem_paths (f := ystar.toFlow) hp₀
  have haU : a ∈ U :=
    ⟨p₀, hp₀, hmem₀, hs₀ ▸ @Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ (p₀.walk.prefixBefore hmem₀)⟩
  have hbW : b ∈ W :=
    ⟨p₀, hp₀, hmem₀, ht₀ ▸ @Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ (p₀.walk.suffixAfter hmem₀)⟩
  have hdisj : ∀ z, z ∈ U → z ∉ W := by
    rintro z ⟨p₁, hp₁, hmem₁, hz₁⟩ ⟨p₂, hp₂, hmem₂, hz₂⟩
    obtain ⟨(α₁ : ArrowWalk Q p₁.source z), (β₁ : ArrowWalk Q z u), hpre₁⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ (p₁.walk.prefixBefore hmem₁) z hz₁
    obtain ⟨(α₂ : ArrowWalk Q v z), (β₂ : ArrowWalk Q z p₂.target), hsuf₂⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ (p₂.walk.suffixAfter hmem₂) z hz₂
    have hpre₁' : p₁.walk.prefixBefore hmem₁ = ArrowWalk.comp (Q := Q) α₁ β₁ := hpre₁
    have hsuf₂' : p₂.walk.suffixAfter hmem₂ = ArrowWalk.comp (Q := Q) α₂ β₂ := hsuf₂
    let w : ArrowWalk Q z z := (β₁.cons a₀).comp α₂
    have hw_len : 0 < w.length := by
      have hl := @Quiver.Path.length_comp V ⟨Q⟩ _ _ (β₁.cons a₀) _ α₂
      change w.length = (β₁.cons a₀).length + α₂.length at hl
      rw [hl]
      simp
    obtain ⟨c, hc_cyc, hc_sub⟩ := w.exists_isCycle_arrows_subset hw_len
    refine isMin_totalDissipation_isAcyclic μ hμ hr hmin c hc_cyc fun e he ↦ ?_
    have hew := hc_sub he
    dsimp only [w] at hew
    rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, List.mem_append, List.mem_append,
      List.mem_singleton] at hew
    rcases hew with (hβ | rfl) | hα
    · refine unitFlow_path_pos_of_mem D hp₁ (ArrowWalk.arrows_prefixBefore_subset _ hmem₁ ?_)
      rw [hpre₁', ArrowWalk.arrows_comp]
      exact List.mem_append_right _ hβ
    · simp [hye0]
    · refine unitFlow_path_pos_of_mem D hp₂ (ArrowWalk.arrows_suffixAfter_subset _ hmem₂ ?_)
      rw [hsuf₂', ArrowWalk.arrows_comp]
      exact List.mem_append_left _ hα
  rw [isBridge_iff] at he₀
  push Not at he₀
  obtain ⟨q, -, hqnot⟩ := he₀
  obtain ⟨x₁, hx₁U, x₂, hx₂W, q', hq', -, hq'asub, hq'int⟩ :=
    q.exists_isPath_interior_notMem haU hbW
  have hq'_zero : ∀ e ∈ q'.arrows, ystar.toFun e.2.2 = 0 := by
    rintro ⟨y₁, y₂, a₁⟩ he
    refine le_antisymm ?_ (ystar.nonneg _ _ a₁)
    by_contra hnot
    push Not at hnot
    change 0 < ystar.toFun a₁ at hnot
    rw [hy_path, PathCycleDecomposition.pathAssignment_def] at hnot
    simp only [Pi.list_sum_apply, List.map_map, Function.comp_def] at hnot
    have hex_of_sum : ∀ ps : List (WeightedWalk Q ℝ),
        0 < (ps.map fun p ↦ p.assignment a₁).sum → ∃ p ∈ ps, 0 < p.assignment a₁ := by
      intro ps hps
      induction ps with
      | nil => simp at hps
      | cons r l ih =>
        rw [List.map_cons, List.sum_cons] at hps
        by_cases hrp : 0 < r.assignment a₁
        · exact ⟨r, List.mem_cons_self, hrp⟩
        · obtain ⟨p, hp, hpos⟩ := ih (by linarith)
          exact ⟨p, List.mem_cons_of_mem _ hp, hpos⟩
    obtain ⟨p, hp, hpr⟩ := hex_of_sum D.paths hnot
    have hmem_a1 : ⟨y₁, y₂, a₁⟩ ∈ p.walk.arrows := by
      by_contra hn
      rw [WeightedWalk.assignment_def, walkAssignment_eq_zero_of_notMem _ _ hn] at hpr
      exact lt_irrefl 0 hpr
    have hmem_a0 := hmem_all p hp
    have hne_a0 : (⟨y₁, y₂, a₁⟩ : Σ x y, Q x y) ≠ ⟨u, v, a₀⟩ :=
      fun h ↦ hqnot (hq'asub (h ▸ he))
    rw [ArrowWalk.arrows_eq_prefixBefore_cons_suffixAfter p.walk hmem_a0, List.mem_append,
      List.mem_cons] at hmem_a1
    rcases hmem_a1 with hpre | heq_a0 | hsuf
    · have hy2U : y₂ ∈ U :=
        ⟨p, hp, hmem_a0, ArrowWalk.target_mem_vertices_of_mem_arrows _ hpre⟩
      have hy2_eq2 : y₂ = x₂ := by
        by_contra hy2_ne2
        exact (hq'int y₂ (ArrowWalk.target_mem_vertices_of_mem_arrows q' he)
          (hq'.snd_ne_source_of_mem_arrows he) hy2_ne2).1 hy2U
      exact hdisj x₂ (hy2_eq2 ▸ hy2U) hx₂W
    · exact hne_a0 heq_a0
    · have hy1W : y₁ ∈ W :=
        ⟨p, hp, hmem_a0, ArrowWalk.source_mem_vertices_of_mem_arrows _ hsuf⟩
      have hy1_eq1 : y₁ = x₁ := by
        by_contra hy1_ne1
        exact (hq'int y₁ (ArrowWalk.source_mem_vertices_of_mem_arrows q' he)
          hy1_ne1 (hq'.source_ne_target_of_mem_arrows he)).2 hy1W
      exact hdisj x₁ hx₁U (hy1_eq1 ▸ hy1W)
  obtain ⟨p₁, hp₁, hmem₁, hx₁_pre⟩ := hx₁U
  obtain ⟨p₂, hp₂, hmem₂, hx₂_suf⟩ := hx₂W
  obtain ⟨(pre₁ : ArrowWalk Q p₁.source x₁), (suf₁ : ArrowWalk Q x₁ u), hsplit₁⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ (p₁.walk.prefixBefore hmem₁) x₁ hx₁_pre
  obtain ⟨(pre₂ : ArrowWalk Q v x₂), (suf₂ : ArrowWalk Q x₂ p₂.target), hsplit₂⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ (p₂.walk.suffixAfter hmem₂) x₂ hx₂_suf
  have hsplit₁' : p₁.walk.prefixBefore hmem₁ = ArrowWalk.comp (Q := Q) pre₁ suf₁ := hsplit₁
  have hsplit₂' : p₂.walk.suffixAfter hmem₂ = ArrowWalk.comp (Q := Q) pre₂ suf₂ := hsplit₂
  let wpath : ArrowWalk Q x₁ x₂ := (suf₁.cons a₀).comp pre₂
  have hwpath_isPath : wpath.IsPath := by
    have hsuf₁ : suf₁.IsPath :=
      (hsplit₁' ▸ (D.isPath_walk p₁ hp₁).prefixBefore hmem₁).of_comp_right
    have hpre₂ : pre₂.IsPath :=
      (hsplit₂' ▸ (D.isPath_walk p₂ hp₂).suffixAfter hmem₂).of_comp_left
    have hvert : wpath.vertices = suf₁.vertices ++ pre₂.vertices := by
      dsimp only [wpath]
      rw [ArrowWalk.vertices_comp, ArrowWalk.vertices_cons, List.concat_eq_append,
        List.dropLast_concat]
    have hvdisj : suf₁.vertices.Disjoint pre₂.vertices := by
      intro z hzs hzp
      have hzU : z ∈ U := ⟨p₁, hp₁, hmem₁, hsplit₁' ▸ by
        rw [ArrowWalk.vertices_comp]; exact List.mem_append_right _ hzs⟩
      have hzW : z ∈ W := ⟨p₂, hp₂, hmem₂,
        ArrowWalk.vertices_subset_of_arrows_subset
          (hsplit₂' ▸ by rw [ArrowWalk.arrows_comp]; exact List.subset_append_left _ _) hzp⟩
      exact hdisj z hzU hzW
    rw [ArrowWalk.isPath_def, hvert, List.nodup_append]
    exact ⟨(ArrowWalk.isPath_def _).1 hsuf₁, (ArrowWalk.isPath_def _).1 hpre₂,
      fun _ hzs _ hzp heq ↦ hvdisj hzs (heq ▸ hzp)⟩
  have he0_wpath : (⟨u, v, a₀⟩ : Σ x y, Q x y) ∈ wpath.arrows := by
    dsimp only [wpath]
    rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons]
    simp
  have hwpath_pos : ∀ e ∈ wpath.arrows, 0 < ystar.toFun e.2.2 := by
    intro e he
    dsimp only [wpath] at he
    rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, List.mem_append, List.mem_append,
      List.mem_singleton] at he
    rcases he with (hs | rfl) | hp2
    · refine unitFlow_path_pos_of_mem D hp₁ (ArrowWalk.arrows_prefixBefore_subset _ hmem₁ ?_)
      rw [hsplit₁', ArrowWalk.arrows_comp]
      exact List.mem_append_right _ hs
    · simp [hye0]
    · refine unitFlow_path_pos_of_mem D hp₂ (ArrowWalk.arrows_suffixAfter_subset _ hmem₂ ?_)
      rw [hsplit₂', ArrowWalk.arrows_comp]
      exact List.mem_append_left _ hp2
  obtain ⟨y', hy'⟩ := totalDissipation_reroute_lt μ hμ hr ystar hye0 hwpath_isPath hq'
    he0_wpath (fun h ↦ hqnot (hq'asub h)) hwpath_pos hq'_zero
  exact hy'.not_ge (hmin y')

end MinimizerProperties

section TwoEdgeCorrespondenceAndErratum

/-- The two-edge parallel network of Figure 2 (`0 = a`, `1 = b`, parallel arrows `Bool` from `0`
to `1`). -/
def ParallelTwoHom : Fin 2 → Fin 2 → Type
  | 0, 1 => Bool
  | _, _ => Empty

/-- Fintype instance for arrows of `ParallelTwoHom`. -/
instance (x y : Fin 2) : Fintype (ParallelTwoHom x y) :=
  match x, y with
  | 0, 1 => inferInstanceAs (Fintype Bool)
  | 0, 0 | 1, 0 | 1, 1 => inferInstanceAs (Fintype Empty)

/-- DecidableEq instance for arrows of `ParallelTwoHom`. -/
instance (x y : Fin 2) : DecidableEq (ParallelTwoHom x y) :=
  match x, y with
  | 0, 1 => inferInstanceAs (DecidableEq Bool)
  | 0, 0 | 1, 0 | 1, 1 => inferInstanceAs (DecidableEq Empty)

/-- The two-edge series network of Figure 2 (`0 = a`, `1 = c`, `2 = b`, arrows `(0, 1)` and
`(1, 2)`). -/
def SeriesTwoHom : Fin 3 → Fin 3 → Type
  | 0, 1 => Unit
  | 1, 2 => Unit
  | _, _ => Empty

/-- Fintype instance for arrows of `SeriesTwoHom`. -/
instance (x y : Fin 3) : Fintype (SeriesTwoHom x y) :=
  match x, y with
  | 0, 1 | 1, 2 => inferInstanceAs (Fintype Unit)
  | 0, 0 | 0, 2 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => inferInstanceAs (Fintype Empty)

/-- DecidableEq instance for arrows of `SeriesTwoHom`. -/
instance (x y : Fin 3) : DecidableEq (SeriesTwoHom x y) :=
  match x, y with
  | 0, 1 | 1, 2 => inferInstanceAs (DecidableEq Unit)
  | 0, 0 | 0, 2 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => inferInstanceAs (DecidableEq Empty)

/-- Length assignment on `ParallelTwoHom` assigning $\mu_1$ to `false` and $\mu_2$ to `true`. -/
def parallelLength (μ₁ μ₂ : ℝ≥0∞) : Assignment ParallelTwoHom ℝ≥0∞
  | 0, 1, false => μ₁
  | 0, 1, true => μ₂

/-- Length assignment on `SeriesTwoHom` assigning $\mu_1$ to `(0, 1)` and $\mu_2$ to `(1, 2)`. -/
def seriesLength (μ₁ μ₂ : ℝ≥0∞) : Assignment SeriesTwoHom ℝ≥0∞
  | 0, 1, () => μ₁
  | 1, 2, () => μ₂

private lemma seriesTwo_sum_01 (g : SeriesTwoHom 0 1 → ℝ) :
    (∑ e : SeriesTwoHom 0 1, g e) = g (() : Unit) := by
  have hsub : ∀ e : SeriesTwoHom 0 1, e = (() : Unit) := fun ⟨⟩ ↦ rfl
  exact Fintype.sum_eq_single (() : Unit) fun e he ↦ (he (hsub e)).elim

private lemma seriesTwo_sum_12 (g : SeriesTwoHom 1 2 → ℝ) :
    (∑ e : SeriesTwoHom 1 2, g e) = g (() : Unit) := by
  have hsub : ∀ e : SeriesTwoHom 1 2, e = (() : Unit) := fun ⟨⟩ ↦ rfl
  exact Fintype.sum_eq_single (() : Unit) fun e he ↦ (he (hsub e)).elim

private lemma parallelTwo_sum_01 (g : ParallelTwoHom 0 1 → ℝ) :
    (∑ e : ParallelTwoHom 0 1, g e) = g (false : Bool) + g (true : Bool) := by
  have hne : (false : Bool) ≠ (true : Bool) := by decide
  refine Fintype.sum_eq_add (false : Bool) (true : Bool) hne fun e ⟨hef, het⟩ ↦ ?_
  cases e
  · exact (hef rfl).elim
  · exact (het rfl).elim

private lemma seriesTwo_sum_sigma (g : (Σ x y, SeriesTwoHom x y) → ℝ) :
    (∑ e : Σ x y, SeriesTwoHom x y, g e) =
      g ⟨0, 1, (() : SeriesTwoHom 0 1)⟩ + g ⟨1, 2, (() : SeriesTwoHom 1 2)⟩ := by
  have hne : (⟨0, 1, (() : SeriesTwoHom 0 1)⟩ : Σ x y, SeriesTwoHom x y) ≠
      ⟨1, 2, (() : SeriesTwoHom 1 2)⟩ := fun h ↦ absurd (congrArg Sigma.fst h) (by decide)
  refine Fintype.sum_eq_add _ _ hne fun ⟨x, y, e⟩ ⟨h1, h2⟩ ↦ ?_
  fin_cases x <;> fin_cases y <;> cases e
  · exact (h1 rfl).elim
  · exact (h2 rfl).elim

private lemma parallelTwo_sum_sigma (g : (Σ x y, ParallelTwoHom x y) → ℝ) :
    (∑ e : Σ x y, ParallelTwoHom x y, g e) =
      g ⟨0, 1, (false : ParallelTwoHom 0 1)⟩ + g ⟨0, 1, (true : ParallelTwoHom 0 1)⟩ := by
  have hne : (⟨0, 1, (false : ParallelTwoHom 0 1)⟩ : Σ x y, ParallelTwoHom x y) ≠
      ⟨0, 1, (true : ParallelTwoHom 0 1)⟩ := fun h ↦
    Bool.false_ne_true (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2)
  refine Fintype.sum_eq_add _ _ hne fun ⟨x, y, e⟩ ⟨h1, h2⟩ ↦ ?_
  fin_cases x <;> fin_cases y <;> cases e
  · exact (h1 rfl).elim
  · exact (h2 rfl).elim

private lemma seriesTwo_excessAt_two (f : Assignment SeriesTwoHom ℝ) :
    excessAt f (2 : Fin 3) = f (x := 1) (y := 2) (() : Unit) := by
  rw [excessAt_def, Fin.sum_univ_three, Fin.sum_univ_three]
  have h02 : IsEmpty (SeriesTwoHom 0 2) := inferInstanceAs (IsEmpty Empty)
  have h22 : IsEmpty (SeriesTwoHom 2 2) := inferInstanceAs (IsEmpty Empty)
  have h20 : IsEmpty (SeriesTwoHom 2 0) := inferInstanceAs (IsEmpty Empty)
  have h21 : IsEmpty (SeriesTwoHom 2 1) := inferInstanceAs (IsEmpty Empty)
  simp only [Fintype.sum_empty, seriesTwo_sum_12 (fun e ↦ f e)]
  ring

private lemma seriesTwo_excessAt_one (f : Assignment SeriesTwoHom ℝ) :
    excessAt f (1 : Fin 3) =
      f (x := 0) (y := 1) (() : Unit) - f (x := 1) (y := 2) (() : Unit) := by
  rw [excessAt_def, Fin.sum_univ_three, Fin.sum_univ_three]
  have h11 : IsEmpty (SeriesTwoHom 1 1) := inferInstanceAs (IsEmpty Empty)
  have h21 : IsEmpty (SeriesTwoHom 2 1) := inferInstanceAs (IsEmpty Empty)
  have h10 : IsEmpty (SeriesTwoHom 1 0) := inferInstanceAs (IsEmpty Empty)
  simp only [Fintype.sum_empty, seriesTwo_sum_01 (fun e ↦ f e), seriesTwo_sum_12 (fun e ↦ f e)]
  ring

private lemma seriesTwo_unitFlow_unique (y : UnitFlow SeriesTwoHom 0 2) :
    y.toFun (x := 0) (y := 1) (() : Unit) = 1 ∧
      y.toFun (x := 1) (y := 2) (() : Unit) = 1 := by
  have h2 := y.excessAt_sink
  have h1 := y.conserve 1 (by decide) (by decide)
  rw [seriesTwo_excessAt_two] at h2
  rw [seriesTwo_excessAt_one, h2] at h1
  exact ⟨by linarith, h2⟩

/-- On the two-edge series network `SeriesTwoHom`, every unit $(a,b)$-flow places current $1$ on
both edges, giving $(1 + 1/r) F^*(y) = \mu_1^{s/r} + \mu_2^{s/r} =
(\mathrm{seriesRes}\ \mu_1\ \mu_2\ r\ s)^{s/r}$. -/
theorem series_totalDissipation_eq {μ₁ μ₂ : ℝ≥0∞} (h1 : μ₁ < ⊤) (h2 : μ₂ < ⊤)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (y : UnitFlow SeriesTwoHom 0 2) :
    (1 + 1 / r) * totalDissipation SeriesTwoHom (seriesLength μ₁ μ₂) r s y.toFun =
      ((seriesRes μ₁ μ₂ r s) ^ (s / r)).toReal := by
  obtain ⟨h01, h12⟩ := seriesTwo_unitFlow_unique y
  have hsum_eq : totalDissipation SeriesTwoHom (seriesLength μ₁ μ₂) r s y.toFun =
      (μ₁.toReal ^ (s / r) + μ₂.toReal ^ (s / r)) / (1 + 1 / r) := by
    rw [totalDissipation_def, seriesTwo_sum_sigma, edgeDissipation_def, edgeDissipation_def,
      h01, h12, Real.one_rpow, mul_one, mul_one]
    simp only [seriesLength]
    ring
  rw [hsum_eq, mul_div_cancel₀ _ (by positivity), seriesRes_rpow_div μ₁ μ₂ hr hs]
  have hsr : 0 < s / r := div_pos hs hr
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hsr.le h1.ne)
    (ENNReal.rpow_ne_top_of_nonneg hsr.le h2.ne), ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]

private lemma parallelTwo_excessAt_one (f : Assignment ParallelTwoHom ℝ) :
    excessAt f (1 : Fin 2) =
      f (x := 0) (y := 1) (false : Bool) + f (x := 0) (y := 1) (true : Bool) := by
  rw [excessAt_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have h11 : IsEmpty (ParallelTwoHom 1 1) := inferInstanceAs (IsEmpty Empty)
  have h10 : IsEmpty (ParallelTwoHom 1 0) := inferInstanceAs (IsEmpty Empty)
  simp only [Fintype.sum_empty, parallelTwo_sum_01 (fun e ↦ f e)]
  ring

private lemma parallelTwo_rescaled_eq (μ₁ μ₂ : ℝ≥0∞) {r s : ℝ} (hr : 0 < r)
    (y : Assignment ParallelTwoHom ℝ) :
    (1 + 1 / r) * totalDissipation ParallelTwoHom (parallelLength μ₁ μ₂) r s y =
      μ₁.toReal ^ (s / r) * (y (x := 0) (y := 1) (false : Bool)) ^ (1 + 1 / r) +
        μ₂.toReal ^ (s / r) * (y (x := 0) (y := 1) (true : Bool)) ^ (1 + 1 / r) := by
  have hc : 1 + 1 / r ≠ 0 := by positivity
  rw [totalDissipation_def, Finset.mul_sum, parallelTwo_sum_sigma, edgeDissipation_def,
    edgeDissipation_def]
  simp only [parallelLength]
  rw [← mul_assoc, mul_div_cancel₀ _ hc, ← mul_assoc, mul_div_cancel₀ _ hc]

private lemma rpow_one_add_inv_tangent {r c x : ℝ} (hr : 0 < r) (hc : 0 < c) (hx : 0 ≤ x) :
    c ^ (1 + 1 / r) + (1 + 1 / r) * c ^ (1 / r) * (x - c) ≤ x ^ (1 + 1 / r) := by
  by_cases hxc : x = c
  · subst hxc; ring_nf; rfl
  · have hp_pos : (0 : ℝ) < 1 + 1 / r := by positivity
    have hbern : 1 + (1 + 1 / r) * ((x - c) / c) ≤ (1 + (x - c) / c) ^ (1 + 1 / r) := by
      by_cases hneg : x = 0
      · subst hneg
        have h1 : 1 + (0 - c) / c = 0 := by field_simp [hc.ne']; ring
        have h2 : (0 - c) / c = -1 := by field_simp [hc.ne']; ring
        rw [h1, h2, Real.zero_rpow hp_pos.ne']
        linarith [one_div_pos.2 hr]
      · have hs_gt : -1 ≤ (x - c) / c := by rw [le_div_iff₀ hc]; linarith
        have hs_ne : (x - c) / c ≠ 0 := div_ne_zero (sub_ne_zero.2 hxc) hc.ne'
        exact (one_add_mul_self_lt_rpow_one_add hs_gt hs_ne
          (lt_add_of_pos_right 1 (one_div_pos.2 hr))).le
    have hmul := mul_le_mul_of_nonneg_left hbern (Real.rpow_pos_of_pos hc (1 + 1 / r)).le
    have hleft : c ^ (1 + 1 / r) * (1 + (1 + 1 / r) * ((x - c) / c)) =
        c ^ (1 + 1 / r) + (1 + 1 / r) * c ^ (1 / r) * (x - c) := by
      have hc1 : c ^ (1 + 1 / r) = c * c ^ (1 / r) := by rw [Real.rpow_add hc, Real.rpow_one]
      rw [mul_add, mul_one, hc1]
      have hcne : c ≠ 0 := hc.ne'
      field_simp [hcne]
    have h1nonneg : 0 ≤ 1 + (x - c) / c := by
      rw [show 1 + (x - c) / c = x / c by field_simp [hc.ne']; ring]
      exact div_nonneg hx hc.le
    have hright : c ^ (1 + 1 / r) * (1 + (x - c) / c) ^ (1 + 1 / r) = x ^ (1 + 1 / r) := by
      rw [← Real.mul_rpow hc.le h1nonneg]
      congr 1
      have hcne : c ≠ 0 := hc.ne'
      field_simp [hcne]; ring
    linarith [hmul, hleft, hright]

/-- General $(r, s)$ minimal dissipation on `ParallelTwoHom`: for $r, s > 0$ and
$0 < \mu_1, \mu_2 < \infty$, the infimum of $(1 + 1/r) F^*(y)$ over all unit $(0, 1)$-flows equals
$(\mathrm{parallelRes}\ \mu_1\ \mu_2\ s)^{s/r}$. -/
theorem parallel_sInf_totalDissipation_eq_general {μ₁ μ₂ : ℝ≥0∞}
    (h1pos : 0 < μ₁) (h1top : μ₁ < ⊤) (h2pos : 0 < μ₂) (h2top : μ₂ < ⊤)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    sInf ((fun y : UnitFlow ParallelTwoHom 0 1 ↦
        (1 + 1 / r) * totalDissipation ParallelTwoHom (parallelLength μ₁ μ₂) r s y.toFun) ''
        Set.univ) =
      ((parallelRes μ₁ μ₂ s) ^ (s / r)).toReal := by
  have hfin : ∀ ⦃x y : Fin 2⦄ (e : ParallelTwoHom x y), parallelLength μ₁ μ₂ e < ⊤ :=
    fun x y e ↦ by
      match x, y, e with
      | 0, 1, false => exact h1top
      | 0, 1, true => exact h2top
  have hp_pos : (0 : ℝ) < 1 + 1 / r := by positivity
  have hm1 : 0 < μ₁.toReal := ENNReal.toReal_pos h1pos.ne' h1top.ne
  have hm2 : 0 < μ₂.toReal := ENNReal.toReal_pos h2pos.ne' h2top.ne
  let w₁ : ℝ := μ₁.toReal ^ (-s)
  let w₂ : ℝ := μ₂.toReal ^ (-s)
  have hw1 : 0 < w₁ := Real.rpow_pos_of_pos hm1 _
  have hw2 : 0 < w₂ := Real.rpow_pos_of_pos hm2 _
  have hW : 0 < w₁ + w₂ := by positivity
  let tstar : ℝ := w₁ / (w₁ + w₂)
  have htstar_nonneg : 0 ≤ tstar := by positivity
  have h1sub_eq : 1 - tstar = w₂ / (w₁ + w₂) := by
    rw [show tstar = w₁ / (w₁ + w₂) from rfl]
    field_simp [hW.ne']
    ring
  have h1sub_nonneg : 0 ≤ 1 - tstar := by rw [h1sub_eq]; positivity
  let ystar : UnitFlow ParallelTwoHom 0 1 :=
    { toFun := fun x y e ↦
        match x, y, e with
        | 0, 1, false => tstar
        | 0, 1, true => 1 - tstar
      nonneg := fun x y e ↦ by
        match x, y, e with
        | 0, 1, false => exact htstar_nonneg
        | 0, 1, true => exact h1sub_nonneg
      conserve := fun v hv0 hv1 ↦ by fin_cases v <;> contradiction
      excessAt_sink := by rw [parallelTwo_excessAt_one]; change tstar + (1 - tstar) = 1; ring }
  have hpow_exp : ∀ a : ℝ, 0 < a → a ^ (s / r) * (a ^ (-s)) ^ (1 + 1 / r) = a ^ (-s) :=
    fun a ha ↦ by
      rw [← Real.rpow_mul ha.le, ← Real.rpow_add ha]
      congr 1; field_simp [hr.ne']; ring
  have hval_star :
      (1 + 1 / r) * totalDissipation ParallelTwoHom (parallelLength μ₁ μ₂) r s ystar.toFun =
        ((parallelRes μ₁ μ₂ s) ^ (s / r)).toReal := by
    rw [parallelTwo_rescaled_eq μ₁ μ₂ hr ystar.toFun]
    have hf : ystar.toFun (x := 0) (y := 1) (false : Bool) = w₁ / (w₁ + w₂) := rfl
    have ht : ystar.toFun (x := 0) (y := 1) (true : Bool) = w₂ / (w₁ + w₂) := h1sub_eq
    have hsum_star :
        μ₁.toReal ^ (s / r) * (w₁ / (w₁ + w₂)) ^ (1 + 1 / r) +
          μ₂.toReal ^ (s / r) * (w₂ / (w₁ + w₂)) ^ (1 + 1 / r) = (w₁ + w₂) ^ (-(1 / r)) := by
      rw [Real.div_rpow hw1.le hW.le, Real.div_rpow hw2.le hW.le]
      calc μ₁.toReal ^ (s / r) * (w₁ ^ (1 + 1 / r) / (w₁ + w₂) ^ (1 + 1 / r)) +
              μ₂.toReal ^ (s / r) * (w₂ ^ (1 + 1 / r) / (w₁ + w₂) ^ (1 + 1 / r))
          = (μ₁.toReal ^ (s / r) * w₁ ^ (1 + 1 / r) +
              μ₂.toReal ^ (s / r) * w₂ ^ (1 + 1 / r)) / (w₁ + w₂) ^ (1 + 1 / r) := by ring
        _ = (w₁ + w₂) / (w₁ + w₂) ^ (1 + 1 / r) := by rw [hpow_exp _ hm1, hpow_exp _ hm2]
        _ = (w₁ + w₂) ^ (1 - (1 + 1 / r)) := by rw [Real.rpow_sub hW, Real.rpow_one]
        _ = (w₁ + w₂) ^ (-(1 / r)) := by ring_nf
    rw [hf, ht, hsum_star, parallelRes_def, powerConvolution_def, ← ENNReal.rpow_mul,
      show (-s)⁻¹ * (s / r) = -(1 / r) by field_simp [hr.ne', hs.ne']]
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_add
      (ENNReal.rpow_ne_top_of_ne_zero h1pos.ne' h1top.ne)
      (ENNReal.rpow_ne_top_of_ne_zero h2pos.ne' h2top.ne),
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
  have hmin_star : ∀ y : UnitFlow ParallelTwoHom 0 1,
      (1 + 1 / r) * totalDissipation ParallelTwoHom (parallelLength μ₁ μ₂) r s ystar.toFun ≤
        (1 + 1 / r) * totalDissipation ParallelTwoHom (parallelLength μ₁ μ₂) r s y.toFun := by
    intro y
    have hsum_y : y.toFun (x := 0) (y := 1) (false : Bool) +
        y.toFun (x := 0) (y := 1) (true : Bool) = 1 := by
      have hs' := y.excessAt_sink
      rwa [parallelTwo_excessAt_one] at hs'
    set t := y.toFun (x := 0) (y := 1) (false : ParallelTwoHom 0 1)
    set u := y.toFun (x := 0) (y := 1) (true : ParallelTwoHom 0 1)
    have hc_eq : ∀ a : ℝ, 0 < a → a ^ (s / r) * (a ^ (-s)) ^ (1 / r) = 1 := fun a ha ↦ by
      rw [← Real.rpow_mul ha.le, ← Real.rpow_add ha, show s / r + -s * (1 / r) = 0 by ring,
        Real.rpow_zero]
    have hc1_eq : μ₁.toReal ^ (s / r) * tstar ^ (1 / r) = (w₁ + w₂) ^ (-(1 / r)) := by
      rw [show tstar = w₁ / (w₁ + w₂) from rfl, Real.div_rpow hw1.le hW.le, mul_div_assoc',
        hc_eq _ hm1, one_div, ← Real.rpow_neg hW.le, one_div]
    have hc2_eq : μ₂.toReal ^ (s / r) * (1 - tstar) ^ (1 / r) = (w₁ + w₂) ^ (-(1 / r)) := by
      rw [h1sub_eq, Real.div_rpow hw2.le hW.le, mul_div_assoc', hc_eq _ hm2, one_div,
        ← Real.rpow_neg hW.le, one_div]
    have h1sub_pos : 0 < 1 - tstar := by rw [h1sub_eq]; positivity
    have ht_tan := rpow_one_add_inv_tangent hr (c := tstar) (by positivity) (y.nonneg 0 1 false)
    have hu_tan := rpow_one_add_inv_tangent hr h1sub_pos (y.nonneg 0 1 true)
    rw [parallelTwo_rescaled_eq μ₁ μ₂ hr ystar.toFun, parallelTwo_rescaled_eq μ₁ μ₂ hr y.toFun]
    have h1m := mul_le_mul_of_nonneg_left ht_tan (Real.rpow_nonneg hm1.le (s / r))
    have h2m := mul_le_mul_of_nonneg_left hu_tan (Real.rpow_nonneg hm2.le (s / r))
    simp only [mul_add] at h1m h2m
    have hcancel :
        μ₁.toReal ^ (s / r) * ((1 + 1 / r) * tstar ^ (1 / r) * (t - tstar)) +
          μ₂.toReal ^ (s / r) * ((1 + 1 / r) * (1 - tstar) ^ (1 / r) * (u - (1 - tstar))) = 0 := by
      calc _ = (1 + 1 / r) * (μ₁.toReal ^ (s / r) * tstar ^ (1 / r)) * (t - tstar) +
              (1 + 1 / r) * (μ₂.toReal ^ (s / r) * (1 - tstar) ^ (1 / r)) * (u - (1 - tstar)) := by
            ring
        _ = (1 + 1 / r) * (w₁ + w₂) ^ (-(1 / r)) * (t - tstar + (u - (1 - tstar))) := by
            rw [hc1_eq, hc2_eq]; ring
        _ = 0 := by rw [show t - tstar + (u - (1 - tstar)) = 0 by linarith, mul_zero]
    have hys_f : ystar.toFun (x := 0) (y := 1) (false : Bool) = tstar := rfl
    have hys_t : ystar.toFun (x := 0) (y := 1) (true : Bool) = 1 - tstar := rfl
    rw [hys_f, hys_t]
    change μ₁.toReal ^ (s / r) * tstar ^ (1 + 1 / r) +
        μ₂.toReal ^ (s / r) * (1 - tstar) ^ (1 + 1 / r) ≤
      μ₁.toReal ^ (s / r) * t ^ (1 + 1 / r) + μ₂.toReal ^ (s / r) * u ^ (1 + 1 / r)
    linarith
  refine le_antisymm ?_ ?_
  · rw [← hval_star]
    refine csInf_le ⟨0, fun _ ⟨y, _, hy⟩ ↦ ?_⟩ ⟨ystar, Set.mem_univ _, rfl⟩
    rw [← hy]
    exact mul_nonneg hp_pos.le (totalDissipation_nonneg _ hfin hr y.toFun y.nonneg)
  · rw [← hval_star]
    refine le_csInf ⟨_, ystar, Set.mem_univ _, rfl⟩ ?_
    rintro _ ⟨y, -, rfl⟩
    exact hmin_star y

/-- Specialization to $r = s > 0$ on `ParallelTwoHom`: the infimal rescaled dissipation
$(1 + 1/r) F^*(y)$ equals $(\mu_1^{-r} + \mu_2^{-r})^{-1/r} =
\mathrm{parallelRes}\ \mu_1\ \mu_2\ r$, converging to $0 = \mu_{0,1}$ as $r \to 0^+$. -/
theorem parallel_sInf_totalDissipation_eq {μ₁ μ₂ : ℝ≥0∞}
    (h1pos : 0 < μ₁) (h1top : μ₁ < ⊤) (h2pos : 0 < μ₂) (h2top : μ₂ < ⊤)
    {r : ℝ} (hr : 0 < r) :
    sInf ((fun y : UnitFlow ParallelTwoHom 0 1 ↦
        (1 + 1 / r) * totalDissipation ParallelTwoHom (parallelLength μ₁ μ₂) r r y.toFun) ''
        Set.univ) =
      (parallelRes μ₁ μ₂ r).toReal := by
  have h := parallel_sInf_totalDissipation_eq_general h1pos h1top h2pos h2top hr hr
  rwa [div_self hr.ne', ENNReal.rpow_one] at h

private lemma arrows_cons1 {V : Type*} (Q : V → V → Type*) {v₀ v₁ : V} (e₁ : Q v₀ v₁) :
    ((ArrowWalk.nil v₀).cons e₁).arrows = [⟨v₀, v₁, e₁⟩] := by
  rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append]

/-- **Zero-length minimizer counterexample**: on the loopless two-edge parallel network
`ParallelTwoHom` (`0 = a`, `1 = b`, parallel edges `false` and `true`) with
$\mu_{\mathrm{false}} = 0$ and $\mu_{\mathrm{true}} = 1$, neither edge is an $(a,b)$-bridge, yet the
unit flow with $y^*_{\mathrm{false}} = 1$ and $y^*_{\mathrm{true}} = 0$ minimizes `totalDissipation`
(giving $0$) for every $r = s > 0$ despite carrying $y^*_e = 1$ on a non-bridge. -/
theorem counterexample_dissipation_zero_length_nonBridge_eq_one :
    IsLoopless ParallelTwoHom ∧
      ¬ IsBridge ParallelTwoHom 0 1 ⟨0, 1, false⟩ ∧
      ∃ ystar : UnitFlow ParallelTwoHom 0 1,
        ystar.toFun (x := 0) (y := 1) false = 1 ∧
        ∀ r : ℝ, 0 < r → ∀ y : UnitFlow ParallelTwoHom 0 1,
          totalDissipation ParallelTwoHom (parallelLength 0 1) r r ystar.toFun ≤
            totalDissipation ParallelTwoHom (parallelLength 0 1) r r y.toFun := by
  have hfin01 : ∀ ⦃x y : Fin 2⦄ (e : ParallelTwoHom x y), parallelLength 0 1 e < ⊤ :=
    fun x y e ↦ by
      match x, y, e with
      | 0, 1, false => simp [parallelLength]
      | 0, 1, true => simp [parallelLength]
  have hloop : IsLoopless ParallelTwoHom := by
    rw [isLoopless_iff]
    intro v; fin_cases v <;> exact inferInstanceAs (IsEmpty Empty)
  have hnb : ¬ IsBridge ParallelTwoHom 0 1 ⟨0, 1, (false : Bool)⟩ := by
    intro h
    let ptrue : ArrowWalk ParallelTwoHom 0 1 :=
      (ArrowWalk.nil 0).cons (x := 1) (true : ParallelTwoHom 0 1)
    have hpt : ptrue.IsPath := by
      have hv : ptrue.vertices = [0, 1] := rfl
      rw [ArrowWalk.isPath_def, hv]
      decide
    have hm := h ptrue hpt
    have hpa : ptrue.arrows = [⟨0, 1, (true : ParallelTwoHom 0 1)⟩] :=
      arrows_cons1 ParallelTwoHom (v₀ := 0) (v₁ := 1) (true : ParallelTwoHom 0 1)
    rw [hpa, List.mem_singleton] at hm
    exact Bool.false_ne_true
      (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hm).2)).2)
  let ystar : UnitFlow ParallelTwoHom 0 1 :=
    { toFun := fun x y e ↦
        match x, y, e with
        | 0, 1, false => 1
        | 0, 1, true => 0
      nonneg := fun x y e ↦ by
        match x, y, e with
        | 0, 1, false => exact zero_le_one
        | 0, 1, true => exact le_rfl
      conserve := fun v hv0 hv1 ↦ by fin_cases v <;> contradiction
      excessAt_sink := by rw [parallelTwo_excessAt_one]; change (1 : ℝ) + 0 = 1; norm_num }
  refine ⟨hloop, hnb, ystar, rfl, fun r hr y ↦ ?_⟩
  have hzero : totalDissipation ParallelTwoHom (parallelLength 0 1) r r ystar.toFun = 0 := by
    have h1 := parallelTwo_rescaled_eq 0 1 (s := r) hr ystar.toFun
    have hfalse : ystar.toFun (x := 0) (y := 1) (false : Bool) = 1 := rfl
    have htrue : ystar.toFun (x := 0) (y := 1) (true : Bool) = 0 := rfl
    have hc : (1 + 1 / r : ℝ) ≠ 0 := by positivity
    rw [hfalse, htrue, ENNReal.toReal_zero, div_self hr.ne', Real.rpow_one,
      Real.zero_rpow hc, zero_mul, mul_zero, add_zero, mul_eq_zero] at h1
    exact h1.resolve_left hc
  rw [hzero]
  exact totalDissipation_nonneg _ hfin01 hr y.toFun y.nonneg

end TwoEdgeCorrespondenceAndErratum

end Papers.arxiv_2607_09813
