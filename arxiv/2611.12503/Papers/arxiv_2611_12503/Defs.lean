module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ozer, A.R.M. Wolfert, "Preference-Based
   Constraint Handling for Multi-Objective Design-Decision Optimisation: Acceptability
   Relaxation and Feasibility Guidance", arXiv:2611.12503 (v1),
   https://arxiv.org/abs/2611.12503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preference-Based Constraint Handling: Definitions

Core mathematical definitions and API lemmas for acceptability-limit relaxation and hard
feasibility guidance in multi-objective design-decision optimisation (MODO).

## Main declarations

- `Papers.«arxiv-2611.12503».requiredRelaxation`: minimum required relaxation $\max\{0, y - L\}$.
- `Papers.«arxiv-2611.12503».relaxPref`: linear relaxation preference curve $p_{\Delta}(\Delta)$.
- `Papers.«arxiv-2611.12503».modifiedPref`: piecewise linear/exponential preference curve $q$.
- `Papers.«arxiv-2611.12503».approach1Feasible`, `approach1Obj`: Approach 1 explicit relaxation.
- `Papers.«arxiv-2611.12503».approach2Feasible`, `approach2Obj`: Approach 2 integrated relaxation.
- `Papers.«arxiv-2611.12503».combinedCurve`: equivalent combined preference curve from Approach 1.
- `Papers.«arxiv-2611.12503».scaledViolation`: scaled hard-constraint violation $v(\mathbf{x})$.
- `Papers.«arxiv-2611.12503».infeasibleSearchScore`: infeasible computational search score $\Phi$.
- `Papers.«arxiv-2611.12503».constraintDominance`: modified constraint-dominance relation $\succ$.
- `Papers.«arxiv-2611.12503».constraintWeakPref`: weak preference companion to $\succ$.

## Source correspondence

- `main.tex` (`arXiv:2611.12503v1`), Sections 2.1–2.3
  (`eq:required-relaxations`, `eq:part1`, `sec:part2`, `eq:part2`, `sec:equiv`) and Sections
  4.2–4.3 (`eq:scaled-total-violation`, `eq:infeasible-search-score`, `eq:constraint-dominance`).

## Formalization notes

See `Papers/arxiv-2611.12503/README.md` (`## Formalization Notes`) and `FeasibilityGuidance.lean`
for the strict positivity condition $\alpha_j > 0$ needed for `scaledViolation x = 0` to imply
feasibility.
-/

public section

namespace Papers.arxiv_2611_12503

section RequiredRelaxation

/-- Minimum relaxation $\max\{0, y - L\}$ needed to satisfy a negotiable upper limit $L$. -/
def requiredRelaxation (L y : ℝ) : ℝ := max 0 (y - L)

/-- Evaluation lemma for `requiredRelaxation`. -/
theorem requiredRelaxation_apply (L y : ℝ) :
    requiredRelaxation L y = max 0 (y - L) := by rfl

/-- Minimum required relaxation is always nonnegative. -/
theorem requiredRelaxation_nonneg (L y : ℝ) : 0 ≤ requiredRelaxation L y :=
  le_max_left 0 (y - L)

/-- Minimum required relaxation is zero if and only if $y \le L$. -/
theorem requiredRelaxation_eq_zero_iff (L y : ℝ) :
    requiredRelaxation L y = 0 ↔ y ≤ L := by
  simp only [requiredRelaxation_apply, max_eq_left_iff, sub_nonpos]

/-- A relaxation $r \ge 0$ accommodates performance $y$ against $L$ iff $r \ge \max\{0, y - L\}$. -/
theorem le_add_iff_requiredRelaxation_le (L y r : ℝ) (hr : 0 ≤ r) :
    y ≤ L + r ↔ requiredRelaxation L y ≤ r := by
  simp only [requiredRelaxation_apply, max_le_iff, hr, true_and, sub_le_iff_le_add']

/-- When performance exceeds the limit ($L \le y$), required relaxation equals $y - L$. -/
theorem requiredRelaxation_of_le {L y : ℝ} (h : L ≤ y) :
    requiredRelaxation L y = y - L :=
  max_eq_right (sub_nonneg.mpr h)

end RequiredRelaxation

section RelaxationPreference

/-- Linear relaxation preference function $100 (1 - \Delta / \bar\Delta)$ on $[0, \bar\Delta]$. -/
noncomputable def relaxPref (Δbar Δ : ℝ) : ℝ := 100 * (1 - Δ / Δbar)

/-- Evaluation lemma for `relaxPref`. -/
theorem relaxPref_apply (Δbar Δ : ℝ) :
    relaxPref Δbar Δ = 100 * (1 - Δ / Δbar) := by rfl

/-- For nonzero maximum relaxation $\bar\Delta \ne 0$, zero relaxation receives preference score
$100$. -/
theorem relaxPref_zero {Δbar : ℝ} (hΔ : Δbar ≠ 0) : relaxPref Δbar 0 = 100 := by
  rw [relaxPref_apply, ← div_self hΔ, ← sub_div, sub_zero, div_self hΔ, mul_one]

/-- Maximum relaxation $\bar\Delta > 0$ receives preference score $0$. -/
theorem relaxPref_self {Δbar : ℝ} (hΔ : Δbar ≠ 0) : relaxPref Δbar Δbar = 0 := by
  simp only [relaxPref_apply, div_self hΔ, sub_self, mul_zero]

/-- For positive maximum relaxation $\bar\Delta > 0$, `relaxPref Δbar` is strictly decreasing. -/
theorem relaxPref_strictAnti {Δbar : ℝ} (hΔ : 0 < Δbar) : StrictAnti (relaxPref Δbar) := by
  intro a b hab
  simp only [relaxPref_apply]
  have h1 : a / Δbar < b / Δbar := div_lt_div_of_pos_right hab hΔ
  linarith

/-- For $0 \le \Delta \le \bar\Delta$ with $0 < \bar\Delta$, `relaxPref` lies in $[0, 100]$. -/
theorem relaxPref_mem_Icc {Δbar Δ : ℝ} (hΔbar : 0 < Δbar) (h0 : 0 ≤ Δ) (hle : Δ ≤ Δbar) :
    0 ≤ relaxPref Δbar Δ ∧ relaxPref Δbar Δ ≤ 100 := by
  simp only [relaxPref_apply]
  have hdiv0 : 0 ≤ Δ / Δbar := div_nonneg h0 hΔbar.le
  have hdiv1 : Δ / Δbar ≤ 1 := (div_le_one hΔbar).mpr hle
  constructor <;> linarith

end RelaxationPreference

section ModifiedPreferenceCurve

/-- Approach 2 modified preference curve with anchors $a$ (score 100), $L$ (score $s$),
and $U$ (score 0), linear on $[a, L]$ and normalized exponential with steepness $\kappa$
on $(L, U)$. -/
noncomputable def modifiedPref (a L U s κ y : ℝ) : ℝ :=
  if y ≤ a then 100
  else if y ≤ L then 100 - (100 - s) * ((y - a) / (L - a))
  else if y < U then
    s * ((Real.exp (-κ * ((y - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ)))
  else 0

/-- On $y \le a$, `modifiedPref` equals $100$. -/
theorem modifiedPref_of_le_best {a L U s κ y : ℝ} (hy : y ≤ a) :
    modifiedPref a L U s κ y = 100 := by
  rw [modifiedPref, ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]

/-- On $a < y \le L$, `modifiedPref` interpolates linearly from $100$ to $s$. -/
theorem modifiedPref_of_best_lt_le_limit {a L U s κ y : ℝ} (hya : a < y) (hyL : y ≤ L) :
    modifiedPref a L U s κ y = 100 - (100 - s) * ((y - a) / (L - a)) := by
  rw [modifiedPref, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hya)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hyL h)]

/-- On $L < y < U$, `modifiedPref` decays via the normalized exponential branch. -/
theorem modifiedPref_of_limit_lt_lt_upper {a L U s κ y : ℝ}
    (haL : a < L) (hLy : L < y) (hyU : y < U) :
    modifiedPref a L U s κ y =
      s * ((Real.exp (-κ * ((y - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ))) := by
  have hya : ¬ y ≤ a := not_le.mpr (lt_trans haL hLy)
  have hyL : ¬ y ≤ L := not_le.mpr hLy
  rw [modifiedPref, ite_eq_right_iff.mpr (fun h ↦ absurd h hya),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hyL), ite_eq_left_iff.mpr (fun h ↦ absurd hyU h)]

/-- On $U \le y$, `modifiedPref` equals $0$. -/
theorem modifiedPref_of_upper_le {a L U s κ y : ℝ}
    (haL : a < L) (hLU : L < U) (hUy : U ≤ y) :
    modifiedPref a L U s κ y = 0 := by
  have hya : ¬ y ≤ a := not_le.mpr (lt_trans haL (lt_of_lt_of_le hLU hUy))
  have hyL : ¬ y ≤ L := not_le.mpr (lt_of_lt_of_le hLU hUy)
  have hyU : ¬ y < U := not_lt.mpr hUy
  rw [modifiedPref, ite_eq_right_iff.mpr (fun h ↦ absurd h hya),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hyL), ite_eq_right_iff.mpr (fun h ↦ absurd h hyU)]

/-- At the best anchor $a$, `modifiedPref` evaluates to $100$. -/
@[simp]
theorem modifiedPref_at_best (a L U s κ : ℝ) :
    modifiedPref a L U s κ a = 100 :=
  modifiedPref_of_le_best le_rfl

/-- At the acceptable limit $L > a$, `modifiedPref` evaluates to $s$. -/
@[simp]
theorem modifiedPref_at_limit {a L U s κ : ℝ} (haL : a < L) :
    modifiedPref a L U s κ L = s := by
  rw [modifiedPref_of_best_lt_le_limit haL le_rfl, div_self (sub_ne_zero.mpr haL.ne')]
  ring

/-- At the upper bound $U > L > a$, `modifiedPref` evaluates to $0$. -/
@[simp]
theorem modifiedPref_at_upper {a L U s κ : ℝ} (haL : a < L) (hLU : L < U) :
    modifiedPref a L U s κ U = 0 :=
  modifiedPref_of_upper_le haL hLU le_rfl

end ModifiedPreferenceCurve

section ApproachFormulations

/-- Approach 1 admissible set of design-relaxation pairs $(\mathbf{x}, \Delta)$ satisfying hard
safety constraint $g(\mathbf{x}) \ge g_{\min}$ and $0 \le \Delta_i \le \bar\Delta_i$ with
$y_i(\mathbf{x}) \le L_i + \Delta_i$. -/
def approach1Feasible {X ι : Type*} (g : X → ℝ) (gmin : ℝ) (y : X → ι → ℝ)
    (L Δbar : ι → ℝ) : Set (X × (ι → ℝ)) :=
  {p | gmin ≤ g p.1 ∧ ∀ i, y p.1 i ≤ L i + p.2 i ∧ L i + p.2 i ≤ L i + Δbar i ∧ 0 ≤ p.2 i}

/-- Membership characterization for `approach1Feasible`. -/
theorem mem_approach1Feasible_iff {X ι : Type*} (g : X → ℝ) (gmin : ℝ) (y : X → ι → ℝ)
    (L Δbar : ι → ℝ) (p : X × (ι → ℝ)) :
    p ∈ approach1Feasible g gmin y L Δbar ↔
      gmin ≤ g p.1 ∧ ∀ i, y p.1 i ≤ L i + p.2 i ∧ L i + p.2 i ≤ L i + Δbar i ∧ 0 ≤ p.2 i :=
  by rfl

/-- Approach 1 aggregate preference objective
$\sum_i [w_i p_i(y_i(\mathbf{x})) + w_{\Delta i} p_{\Delta i}(\Delta_i)]$. -/
noncomputable def approach1Obj {X ι : Type*} [Fintype ι] (w wΔ : ι → ℝ)
    (p : ι → ℝ → ℝ) (Δbar : ι → ℝ) (y : X → ι → ℝ) (p' : X × (ι → ℝ)) : ℝ :=
  ∑ i, (w i * p i (y p'.1 i) + wΔ i * relaxPref (Δbar i) (p'.2 i))

/-- Evaluation lemma for `approach1Obj`. -/
theorem approach1Obj_apply {X ι : Type*} [Fintype ι] (w wΔ : ι → ℝ)
    (p : ι → ℝ → ℝ) (Δbar : ι → ℝ) (y : X → ι → ℝ) (p' : X × (ι → ℝ)) :
    approach1Obj w wΔ p Δbar y p' =
      ∑ i, (w i * p i (y p'.1 i) + wΔ i * relaxPref (Δbar i) (p'.2 i)) := by rfl

/-- Approach 2 admissible set of designs satisfying $g(\mathbf{x}) \ge g_{\min}$ and
$y_i(\mathbf{x}) \le U_i$. -/
def approach2Feasible {X ι : Type*} (g : X → ℝ) (gmin : ℝ) (y : X → ι → ℝ)
    (U : ι → ℝ) : Set X :=
  {x | gmin ≤ g x ∧ ∀ i, y x i ≤ U i}

/-- Membership characterization for `approach2Feasible`. -/
theorem mem_approach2Feasible_iff {X ι : Type*} (g : X → ℝ) (gmin : ℝ) (y : X → ι → ℝ)
    (U : ι → ℝ) (x : X) :
    x ∈ approach2Feasible g gmin y U ↔ gmin ≤ g x ∧ ∀ i, y x i ≤ U i := by rfl

/-- Approach 2 aggregate preference objective $\sum_i v_i q_i(y_i(\mathbf{x}))$, expressed via
`Multiobjective.weightedObj`. -/
def approach2Obj {X ι : Type*} [Fintype ι] (v : ι → ℝ) (q : ι → ℝ → ℝ)
    (y : X → ι → ℝ) (x : X) : ℝ :=
  Multiobjective.weightedObj v (fun u i ↦ q i (y u i)) x

/-- Evaluation lemma for `approach2Obj`. -/
theorem approach2Obj_apply {X ι : Type*} [Fintype ι] (v : ι → ℝ) (q : ι → ℝ → ℝ)
    (y : X → ι → ℝ) (x : X) :
    approach2Obj v q y x = ∑ i, v i * q i (y x i) := by
  simp only [approach2Obj, Multiobjective.weightedObj_apply]

/-- Combined criterion curve $q_i(y) = \frac{w_i p_i(y) + w_{\Delta i} p_{\Delta i}
(\max\{0, y - L_i\})}{w_i + w_{\Delta i}}$ matching Approach 1. -/
noncomputable def combinedCurve {ι : Type*} (w wΔ : ι → ℝ) (p : ι → ℝ → ℝ)
    (Δbar L : ι → ℝ) (i : ι) (val : ℝ) : ℝ :=
  (w i * p i val + wΔ i * relaxPref (Δbar i) (requiredRelaxation (L i) val)) / (w i + wΔ i)

/-- Evaluation lemma for `combinedCurve`. -/
theorem combinedCurve_apply {ι : Type*} (w wΔ : ι → ℝ) (p : ι → ℝ → ℝ)
    (Δbar L : ι → ℝ) (i : ι) (val : ℝ) :
    combinedCurve w wΔ p Δbar L i val =
      (w i * p i val + wΔ i * relaxPref (Δbar i) (requiredRelaxation (L i) val)) /
        (w i + wΔ i) := by rfl

end ApproachFormulations

section FeasibilityGuidanceDefs

/-- Scaled total hard-constraint violation
$v(\mathbf{x}) = \sum_j \alpha_j \max\{0, h_j(\mathbf{x}) / s_j\}$. -/
noncomputable def scaledViolation {X ι : Type*} [Fintype ι] (h : X → ι → ℝ)
    (s α : ι → ℝ) (x : X) : ℝ :=
  ∑ j, α j * max 0 (h x j / s j)

/-- Evaluation lemma for `scaledViolation`. -/
theorem scaledViolation_apply {X ι : Type*} [Fintype ι] (h : X → ι → ℝ)
    (s α : ι → ℝ) (x : X) :
    scaledViolation h s α x = ∑ j, α j * max 0 (h x j / s j) := by rfl

/-- Bridge expressing `scaledViolation` as `Multiobjective.normalizedWeightedObj` when all
scale factors are strictly positive. -/
theorem scaledViolation_eq_normalizedWeightedObj {X ι : Type*} [Fintype ι] (h : X → ι → ℝ)
    (s α : ι → ℝ) (hs : ∀ j, 0 < s j) (x : X) :
    scaledViolation h s α x =
      Multiobjective.normalizedWeightedObj α s (fun u j ↦ max 0 (h u j)) x := by
  simp only [scaledViolation_apply, Multiobjective.normalizedWeightedObj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rcases le_total (h x j) 0 with hj | hj
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hj (hs j).le),
      max_eq_left hj, zero_div]
  · rw [max_eq_right (div_nonneg hj (hs j).le), max_eq_right hj]

/-- Infeasible computational search score $\Phi(\mathbf{x}) = (1 - w_v) \widetilde{Z}(\mathbf{x})
+ w_v p_v(v(\mathbf{x}))$. -/
def infeasibleSearchScore {X : Type*} (w_v : ℝ) (Ztilde : X → ℝ) (pv : ℝ → ℝ)
    (v : X → ℝ) (x : X) : ℝ :=
  (1 - w_v) * Ztilde x + w_v * pv (v x)

/-- Evaluation lemma for `infeasibleSearchScore`. -/
theorem infeasibleSearchScore_apply {X : Type*} (w_v : ℝ) (Ztilde : X → ℝ) (pv : ℝ → ℝ)
    (v : X → ℝ) (x : X) :
    infeasibleSearchScore w_v Ztilde pv v x = (1 - w_v) * Ztilde x + w_v * pv (v x) := by rfl

/-- Modified constraint-dominance strict relation $\mathbf{x}_a \succ \mathbf{x}_b$ on design
space $X$: feasible designs dominate infeasible ones, feasible designs compare by $Z$, and
infeasible designs compare by $\Phi$. -/
def constraintDominance {X : Type*} (Sf : Set X) (Z Φ : X → ℝ) (x y : X) : Prop :=
  (x ∈ Sf ∧ y ∉ Sf) ∨ (x ∈ Sf ∧ y ∈ Sf ∧ Z y < Z x) ∨ (x ∉ Sf ∧ y ∉ Sf ∧ Φ y < Φ x)

/-- Characterization lemma for `constraintDominance`. -/
theorem constraintDominance_iff {X : Type*} (Sf : Set X) (Z Φ : X → ℝ) (x y : X) :
    constraintDominance Sf Z Φ x y ↔
      (x ∈ Sf ∧ y ∉ Sf) ∨ (x ∈ Sf ∧ y ∈ Sf ∧ Z y < Z x) ∨
        (x ∉ Sf ∧ y ∉ Sf ∧ Φ y < Φ x) := by rfl

/-- Weak preference relation companion to `constraintDominance`, defined as
$\neg (\mathbf{y} \succ \mathbf{x})$. -/
def constraintWeakPref {X : Type*} (Sf : Set X) (Z Φ : X → ℝ) (x y : X) : Prop :=
  ¬ constraintDominance Sf Z Φ y x

/-- Characterization lemma for `constraintWeakPref`. -/
theorem constraintWeakPref_iff {X : Type*} (Sf : Set X) (Z Φ : X → ℝ) (x y : X) :
    constraintWeakPref Sf Z Φ x y ↔ ¬ constraintDominance Sf Z Φ y x := by rfl

end FeasibilityGuidanceDefs

end Papers.arxiv_2611_12503
