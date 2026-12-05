module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Günlü, "EML-AirComp: Layered
   Over-the-Air Computation from a Single Nomographic Gate", arXiv:2607.16360 (v1),
   https://arxiv.org/abs/2607.16360v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_16360.SingleGate
public import Papers.arxiv_2607_16360.TreeSchedule

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Tree-Level Error Propagation, Positivity, and Reliability

This module formalizes Section 4 of Onur Günlü, *"EML-AirComp: Layered
Over-the-Air Computation from a Single Nomographic Gate"* (`arXiv:2607.16360v1`,
`main_v3.tex`), verified under standard Lean axioms.

It develops:
1. Local left and right input sensitivity bounds $L_q^{\mathrm{L}} = \exp(b_q)$ and
   $L_q^{\mathrm{R}} = 1 / c_q$ on analysis rectangles $\mathcal{R}_q = [a_q, b_q] \times
   [c_q, d_q] \subset \mathbb{R} \times \mathbb{R}_{++}$ (`\eqref{eq:rectangles}`), together with
   the local Lipschitz inequality `eml_local_lipschitz` (`\eqref{eq:local_lipschitz_bound}`).
2. Directed child-to-parent tree edges `ChildDir`, edge sensitivity factors `edgeSensitivity`,
   node-to-root paths `pathToRoot` ($P(p \to \rho)$), path sensitivity products `pathSensitivity`
   ($M(p \to \rho)$), and the recursive node error budget `errorBudget` ($\delta_p$,
   `\eqref{eq:recursive_error_budget}`), including its exact root expansion
   `errorBudget_root_eq_sum`.
3. The deterministic path-product error bound and logarithm-positivity theorem `thm_path_bound`
and its sequential schedule form `thm_path_bound_schedule` along
   any admissible evaluation order.
4. The high-probability additive white Gaussian noise (AWGN) tree reliability bound
   `cor_hp_awgn_tree`.
5. The finite-alphabet and digital gate error interface `leafQuantBound` ($\bar{\Delta}_i$) and
   `cor_digital_interface`.

## Main declarations

- `Papers.arxiv_2607_16360.leftSensitivity`,
  `Papers.arxiv_2607_16360.leftSensitivity_def`,
  `Papers.arxiv_2607_16360.leftSensitivity_pos`,
  `Papers.arxiv_2607_16360.rightSensitivity`,
  `Papers.arxiv_2607_16360.rightSensitivity_def`,
  `Papers.arxiv_2607_16360.rightSensitivity_pos`,
  `Papers.arxiv_2607_16360.eml_local_lipschitz`: local sensitivity factors and rectangle
  Lipschitz bound for the EML gate.
- `Papers.arxiv_2607_16360.ChildDir`,
  `Papers.arxiv_2607_16360.edgeSensitivity`,
  `Papers.arxiv_2607_16360.edgeSensitivity_def`,
  `Papers.arxiv_2607_16360.edgeSensitivity_left`,
  `Papers.arxiv_2607_16360.edgeSensitivity_right`,
  `Papers.arxiv_2607_16360.pathToRoot`,
  `Papers.arxiv_2607_16360.pathToRoot_def`,
  `Papers.arxiv_2607_16360.pathToRoot_root`,
  `Papers.arxiv_2607_16360.pathToRoot_left`,
  `Papers.arxiv_2607_16360.pathToRoot_right`,
  `Papers.arxiv_2607_16360.pathSensitivity`,
  `Papers.arxiv_2607_16360.pathSensitivity_def`,
  `Papers.arxiv_2607_16360.pathSensitivity_root`,
  `Papers.arxiv_2607_16360.pathSensitivity_nonneg`,
  `Papers.arxiv_2607_16360.pathSensitivity_left`,
  `Papers.arxiv_2607_16360.pathSensitivity_right`: directed tree paths and path sensitivity
  products $M(p \to \rho)$.
- `Papers.arxiv_2607_16360.errorBudget`,
  `Papers.arxiv_2607_16360.errorBudget_leaf`,
  `Papers.arxiv_2607_16360.errorBudget_internal`,
  `Papers.arxiv_2607_16360.errorBudget_nonneg`,
  `Papers.arxiv_2607_16360.errorBudget_root_eq_sum`: recursive error budget $\delta_p$ and its
  path-product expansion at the root.
- `Papers.arxiv_2607_16360.thm_path_bound`,
  `Papers.arxiv_2607_16360.thm_path_bound_schedule`: deterministic tree error propagation and
  logarithm-input positivity theorem.
- `Papers.arxiv_2607_16360.cor_hp_awgn_tree`: high-probability AWGN tree reliability bound.
- `Papers.arxiv_2607_16360.leafQuantBound`,
  `Papers.arxiv_2607_16360.leafQuantBound_def`,
  `Papers.arxiv_2607_16360.leafQuantBound_input`,
  `Papers.arxiv_2607_16360.leafQuantBound_one`,
  `Papers.arxiv_2607_16360.leafQuantBound_nonneg`,
  `Papers.arxiv_2607_16360.abs_nodeEval_sub_le_leafQuantBound`,
  `Papers.arxiv_2607_16360.cor_digital_interface`: finite-alphabet and digital gate interface.

## Source correspondence

`main_v3.tex`:
- `\label{sec:tree_error}` (`\eqref{eq:rectangles}`, `\eqref{eq:local_lipschitz_bound}`,
  `\eqref{eq:recursive_error_budget}`): `leftSensitivity`, `rightSensitivity`,
  `eml_local_lipschitz`, `ChildDir`, `edgeSensitivity`, `pathToRoot`, `pathSensitivity`,
  `errorBudget`, `errorBudget_leaf`, `errorBudget_internal`, `errorBudget_root_eq_sum`.
- `\label{thm:path_bound}` (`\eqref{eq:leaf_error_bound}`–`\eqref{eq:computed_positivity}`):
  `thm_path_bound`, `thm_path_bound_schedule`.
- `\label{cor:hp_awgn_tree}` (`\eqref{eq:hp_awgn_tree_bound}`, `\eqref{eq:hp_awgn_tree}`):
  `cor_hp_awgn_tree`.
- `\label{cor:digital_interface}` (`\eqref{eq:digital_combined_bound}`): `leafQuantBound`,
  `abs_nodeEval_sub_le_leafQuantBound`, `cor_digital_interface`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_16360

/-! ### Local sensitivity factors and rectangle Lipschitz bound -/

/-- Left-input sensitivity factor $L_q^{\mathrm{L}} = \exp(b_q)$ at internal node $q$. -/
def leftSensitivity {K : ℕ} {T : EMLTree K} (b : EMLInternalNode T → ℝ)
    (q : EMLInternalNode T) : ℝ :=
  Real.exp (b q)

/-- Definitional unfolding of `leftSensitivity`. -/
theorem leftSensitivity_def {K : ℕ} {T : EMLTree K} (b : EMLInternalNode T → ℝ)
    (q : EMLInternalNode T) :
    leftSensitivity b q = Real.exp (b q) := rfl

/-- `leftSensitivity b q` is strictly positive for every internal node $q$. -/
theorem leftSensitivity_pos {K : ℕ} {T : EMLTree K} (b : EMLInternalNode T → ℝ)
    (q : EMLInternalNode T) :
    0 < leftSensitivity b q :=
  Real.exp_pos (b q)

/-- Right-input sensitivity factor $L_q^{\mathrm{R}} = 1 / c_q$ at internal node $q$. -/
def rightSensitivity {K : ℕ} {T : EMLTree K} (c : EMLInternalNode T → ℝ)
    (q : EMLInternalNode T) : ℝ :=
  (c q)⁻¹

/-- Definitional unfolding of `rightSensitivity`. -/
theorem rightSensitivity_def {K : ℕ} {T : EMLTree K} (c : EMLInternalNode T → ℝ)
    (q : EMLInternalNode T) :
    rightSensitivity c q = (c q)⁻¹ := rfl

/-- `rightSensitivity c q` is strictly positive whenever $c_q > 0$. -/
theorem rightSensitivity_pos {K : ℕ} {T : EMLTree K} {c : EMLInternalNode T → ℝ}
    {q : EMLInternalNode T} (hc : 0 < c q) :
    0 < rightSensitivity c q :=
  inv_pos.mpr hc

private lemma abs_exp_sub_le_of_lt {b u u' : ℝ} (hlt : u < u') (hu' : u' ≤ b) :
    |Real.exp u - Real.exp u'| ≤ Real.exp b * |u - u'| := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope Real.exp hlt
    Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
  rw [Real.deriv_exp] at hslope
  have hdiff : Real.exp u' - Real.exp u = Real.exp ξ * (u' - u) :=
    (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
  have hpos : 0 < u' - u := sub_pos.mpr hlt
  rw [abs_sub_comm (Real.exp u) (Real.exp u'),
    abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hlt)),
    abs_sub_comm u u', abs_of_pos hpos, hdiff]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hξ.2.le.trans hu')) hpos.le

private lemma abs_exp_sub_le {b u u' : ℝ} (hu : u ≤ b) (hu' : u' ≤ b) :
    |Real.exp u - Real.exp u'| ≤ Real.exp b * |u - u'| := by
  rcases lt_trichotomy u u' with hlt | rfl | hgt
  · exact abs_exp_sub_le_of_lt hlt hu'
  · simp
  · rw [abs_sub_comm, abs_sub_comm u u']
    exact abs_exp_sub_le_of_lt hgt hu

private lemma abs_log_sub_le_of_lt {c v v' : ℝ} (hc : 0 < c) (hcv : c ≤ v) (hlt : v < v') :
    |Real.log v - Real.log v'| ≤ (1 / c) * |v - v'| := by
  have hcont : ContinuousOn Real.log (Set.Icc v v') :=
    Real.continuousOn_log.mono (fun x hx ↦ (lt_of_lt_of_le hc (hcv.trans hx.1)).ne')
  have hdiff : DifferentiableOn ℝ Real.log (Set.Ioo v v') :=
    fun x hx ↦ (Real.differentiableAt_log
      (lt_of_lt_of_le hc (hcv.trans hx.1.le)).ne').differentiableWithinAt
  obtain ⟨ζ, hζ, hslope⟩ := exists_deriv_eq_slope Real.log hlt hcont hdiff
  rw [Real.deriv_log] at hslope
  have hsub : Real.log v' - Real.log v = ζ⁻¹ * (v' - v) :=
    (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
  have hpos : 0 < v' - v := sub_pos.mpr hlt
  have hlog_lt : Real.log v < Real.log v' :=
    Real.log_lt_log (lt_of_lt_of_le hc hcv) hlt
  rw [abs_sub_comm (Real.log v) (Real.log v'),
    abs_of_pos (sub_pos.mpr hlog_lt), abs_sub_comm v v', abs_of_pos hpos, hsub, one_div]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hcv.trans hζ.1.le)) hpos.le

private lemma abs_log_sub_le {c v v' : ℝ} (hc : 0 < c) (hcv : c ≤ v) (hcv' : c ≤ v') :
    |Real.log v - Real.log v'| ≤ (1 / c) * |v - v'| := by
  rcases lt_trichotomy v v' with hlt | rfl | hgt
  · exact abs_log_sub_le_of_lt hc hcv hlt
  · simp
  · rw [abs_sub_comm, abs_sub_comm v v']
    exact abs_log_sub_le_of_lt hc hcv' hgt

/-- Local Lipschitz bound for the two-input EML gate on any analysis rectangle
$[a, b] \times [c, d] \subset \mathbb{R} \times \mathbb{R}_{++}$. -/
theorem eml_local_lipschitz {a b c d u v u' v' : ℝ}
    (hc : 0 < c) (hu : u ∈ Set.Icc a b) (hu' : u' ∈ Set.Icc a b)
    (hv : v ∈ Set.Icc c d) (hv' : v' ∈ Set.Icc c d) :
    |eml u v - eml u' v'| ≤ Real.exp b * |u - u'| + (1 / c) * |v - v'| := by
  rw [eml_def, eml_def]
  have hrew : (Real.exp u - Real.log v) - (Real.exp u' - Real.log v') =
      (Real.exp u - Real.exp u') - (Real.log v - Real.log v') := by ring
  rw [hrew]
  exact (abs_sub _ _).trans
    (add_le_add (abs_exp_sub_le hu.2 hu'.2) (abs_log_sub_le hc hv.1 hv'.1))

/-! ### Directed tree paths, path sensitivity products, and error budgets -/

/-- Branch orientation of a child-to-parent edge in a binary EML computation tree. -/
inductive ChildDir : Type
  | left
  | right
  deriving DecidableEq

/-- Local sensitivity factor $L_{p \to q}$ attached to a directed child-to-parent edge
$(q, \mathrm{dir})$, equal to $L_q^{\mathrm{L}}$ on a left branch and $L_q^{\mathrm{R}}$ on a
right branch. -/
def edgeSensitivity {K : ℕ} {T : EMLTree K} (b c : EMLInternalNode T → ℝ) :
    EMLInternalNode T × ChildDir → ℝ
  | (q, .left) => leftSensitivity b q
  | (q, .right) => rightSensitivity c q

/-- Definitional unfolding of `edgeSensitivity`. -/
theorem edgeSensitivity_def {K : ℕ} {T : EMLTree K} (b c : EMLInternalNode T → ℝ)
    (e : EMLInternalNode T × ChildDir) :
    edgeSensitivity b c e = match e with
      | (q, .left) => leftSensitivity b q
      | (q, .right) => rightSensitivity c q := rfl

@[simp]
theorem edgeSensitivity_left {K : ℕ} {T : EMLTree K} (b c : EMLInternalNode T → ℝ)
    (q : EMLInternalNode T) :
    edgeSensitivity b c (q, .left) = leftSensitivity b q := rfl

@[simp]
theorem edgeSensitivity_right {K : ℕ} {T : EMLTree K} (b c : EMLInternalNode T → ℝ)
    (q : EMLInternalNode T) :
    edgeSensitivity b c (q, .right) = rightSensitivity c q := rfl

/-- Unique directed path $P(p \to \rho)$ from node occurrence $p$ to the root $\rho$ of $T$,
represented as the sequence of parent-gate and branch-direction pairs traversed upward. -/
def pathToRoot {K : ℕ} : {T : EMLTree K} → EMLNode T → List (EMLInternalNode T × ChildDir)
  | _, .root => []
  | .gate _ _, .left p =>
      (pathToRoot p).map (fun e ↦ (⟨.left e.1.1, e.1.2⟩, e.2)) ++ [(⟨.root, rfl⟩, .left)]
  | .gate _ _, .right p =>
      (pathToRoot p).map (fun e ↦ (⟨.right e.1.1, e.1.2⟩, e.2)) ++ [(⟨.root, rfl⟩, .right)]

/-- Definitional unfolding of `pathToRoot`. -/
theorem pathToRoot_def {K : ℕ} :
    {T : EMLTree K} → (p : EMLNode T) →
      pathToRoot p = match p with
        | .root => []
        | .left pL =>
            (pathToRoot pL).map (fun e ↦ (⟨.left e.1.1, e.1.2⟩, e.2)) ++ [(⟨.root, rfl⟩, .left)]
        | .right pR =>
            (pathToRoot pR).map (fun e ↦ (⟨.right e.1.1, e.1.2⟩, e.2)) ++
              [(⟨.root, rfl⟩, .right)]
  | _, .root => rfl
  | .gate _ _, .left _ => rfl
  | .gate _ _, .right _ => rfl

@[simp]
theorem pathToRoot_root {K : ℕ} (T : EMLTree K) :
    pathToRoot (.root : EMLNode T) = [] := rfl

@[simp]
theorem pathToRoot_left {K : ℕ} {L R : EMLTree K} (p : EMLNode L) :
    pathToRoot (.left p : EMLNode (.gate L R)) =
      (pathToRoot p).map (fun e ↦ (⟨.left e.1.1, e.1.2⟩, e.2)) ++ [(⟨.root, rfl⟩, .left)] :=
  rfl

@[simp]
theorem pathToRoot_right {K : ℕ} {L R : EMLTree K} (p : EMLNode R) :
    pathToRoot (.right p : EMLNode (.gate L R)) =
      (pathToRoot p).map (fun e ↦ (⟨.right e.1.1, e.1.2⟩, e.2)) ++ [(⟨.root, rfl⟩, .right)] :=
  rfl

/-- Path sensitivity product $M(p \to \rho) = \prod_{e \in P(p \to \rho)} L_e$ from node $p$ to
the root $\rho$, with the empty product at the root equal to $1$. -/
def pathSensitivity {K : ℕ} {T : EMLTree K} (b c : EMLInternalNode T → ℝ)
    (p : EMLNode T) : ℝ :=
  ((pathToRoot p).map (edgeSensitivity b c)).prod

/-- Definitional unfolding of `pathSensitivity`. -/
theorem pathSensitivity_def {K : ℕ} {T : EMLTree K} (b c : EMLInternalNode T → ℝ)
    (p : EMLNode T) :
    pathSensitivity b c p = ((pathToRoot p).map (edgeSensitivity b c)).prod := rfl

@[simp]
theorem pathSensitivity_root {K : ℕ} {T : EMLTree K} (b c : EMLInternalNode T → ℝ) :
    pathSensitivity b c .root = 1 := rfl

/-- `pathSensitivity b c p` is nonnegative whenever $c_q > 0$ at every internal node $q$. -/
theorem pathSensitivity_nonneg {K : ℕ} {T : EMLTree K}
    {b c : EMLInternalNode T → ℝ} (hc : ∀ q, 0 < c q) (p : EMLNode T) :
    0 ≤ pathSensitivity b c p := by
  rw [pathSensitivity_def]
  refine List.prod_nonneg ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨⟨q, dir⟩, _, rfl⟩
  cases dir with
  | left => exact (leftSensitivity_pos b q).le
  | right => exact (rightSensitivity_pos (hc q)).le

@[simp]
theorem pathSensitivity_left {K : ℕ} {L R : EMLTree K}
    (b c : EMLInternalNode (.gate L R) → ℝ) (p : EMLNode L) :
    pathSensitivity b c (.left p) =
      leftSensitivity b ⟨.root, rfl⟩ *
        pathSensitivity (fun q ↦ b ⟨.left q.1, q.2⟩) (fun q ↦ c ⟨.left q.1, q.2⟩) p := by
  rw [pathSensitivity_def, pathToRoot_left, List.map_append, List.prod_append,
    List.map_map, List.map_singleton, List.prod_singleton, edgeSensitivity_left,
    pathSensitivity_def, mul_comm]
  congr 2
  refine List.map_congr_left fun ⟨q, dir⟩ _ ↦ ?_
  cases dir <;> rfl

@[simp]
theorem pathSensitivity_right {K : ℕ} {L R : EMLTree K}
    (b c : EMLInternalNode (.gate L R) → ℝ) (p : EMLNode R) :
    pathSensitivity b c (.right p) =
      rightSensitivity c ⟨.root, rfl⟩ *
        pathSensitivity (fun q ↦ b ⟨.right q.1, q.2⟩) (fun q ↦ c ⟨.right q.1, q.2⟩) p := by
  rw [pathSensitivity_def, pathToRoot_right, List.map_append, List.prod_append,
    List.map_map, List.map_singleton, List.prod_singleton, edgeSensitivity_right,
    pathSensitivity_def, mul_comm]
  congr 2
  refine List.map_congr_left fun ⟨q, dir⟩ _ ↦ ?_
  cases dir <;> rfl

/-- Recursive error budget $\delta_p$ on tree nodes, initialized at leaves by
$\delta_i = \varepsilon_i$ and propagated upward via
$\delta_q = L_q^{\mathrm{L}} \delta_{\ell(q)} + L_q^{\mathrm{R}} \delta_{r(q)} + \eta_q$. -/
def errorBudget {K : ℕ} : {T : EMLTree K} → (b c : EMLInternalNode T → ℝ) →
    (ε : EMLLeaf T → ℝ) → (η : EMLInternalNode T → ℝ) → EMLNode T → ℝ
  | .input _, _, _, ε, _, .root => ε ⟨.root, rfl⟩
  | .one, _, _, ε, _, .root => ε ⟨.root, rfl⟩
  | .gate _ _, b, c, ε, η, .root =>
      let rt : EMLInternalNode (.gate _ _) := ⟨.root, rfl⟩
      leftSensitivity b rt *
        errorBudget (fun q ↦ b ⟨.left q.1, q.2⟩) (fun q ↦ c ⟨.left q.1, q.2⟩)
          (fun i ↦ ε ⟨.left i.1, i.2⟩) (fun q ↦ η ⟨.left q.1, q.2⟩) .root +
        rightSensitivity c rt *
          errorBudget (fun q ↦ b ⟨.right q.1, q.2⟩) (fun q ↦ c ⟨.right q.1, q.2⟩)
            (fun i ↦ ε ⟨.right i.1, i.2⟩) (fun q ↦ η ⟨.right q.1, q.2⟩) .root +
        η rt
  | .gate _ _, b, c, ε, η, .left p =>
      errorBudget (fun q ↦ b ⟨.left q.1, q.2⟩) (fun q ↦ c ⟨.left q.1, q.2⟩)
        (fun i ↦ ε ⟨.left i.1, i.2⟩) (fun q ↦ η ⟨.left q.1, q.2⟩) p
  | .gate _ _, b, c, ε, η, .right p =>
      errorBudget (fun q ↦ b ⟨.right q.1, q.2⟩) (fun q ↦ c ⟨.right q.1, q.2⟩)
        (fun i ↦ ε ⟨.right i.1, i.2⟩) (fun q ↦ η ⟨.right q.1, q.2⟩) p

@[simp]
theorem errorBudget_leaf {K : ℕ} :
    {T : EMLTree K} → (b c : EMLInternalNode T → ℝ) →
    (ε : EMLLeaf T → ℝ) → (η : EMLInternalNode T → ℝ) → (i : EMLLeaf T) →
    errorBudget b c ε η i.1 = ε i
  | .input _, _, _, _, _, ⟨.root, _⟩ => rfl
  | .one, _, _, _, _, ⟨.root, _⟩ => rfl
  | .gate _ _, _, _, _, _, ⟨.root, hp⟩ => absurd hp Bool.false_ne_true
  | .gate _ _, b, c, ε, η, ⟨.left p, hp⟩ =>
      errorBudget_leaf (fun q ↦ b ⟨.left q.1, q.2⟩) (fun q ↦ c ⟨.left q.1, q.2⟩)
        (fun j ↦ ε ⟨.left j.1, j.2⟩) (fun q ↦ η ⟨.left q.1, q.2⟩) ⟨p, hp⟩
  | .gate _ _, b, c, ε, η, ⟨.right p, hp⟩ =>
      errorBudget_leaf (fun q ↦ b ⟨.right q.1, q.2⟩) (fun q ↦ c ⟨.right q.1, q.2⟩)
        (fun j ↦ ε ⟨.right j.1, j.2⟩) (fun q ↦ η ⟨.right q.1, q.2⟩) ⟨p, hp⟩

@[simp]
theorem errorBudget_internal {K : ℕ} :
    {T : EMLTree K} → (b c : EMLInternalNode T → ℝ) →
    (ε : EMLLeaf T → ℝ) → (η : EMLInternalNode T → ℝ) → (q : EMLInternalNode T) →
    errorBudget b c ε η q.1 =
      leftSensitivity b q * errorBudget b c ε η (leftChild q) +
        rightSensitivity c q * errorBudget b c ε η (rightChild q) + η q
  | .input _, _, _, _, _, ⟨.root, hp⟩ => absurd hp Bool.false_ne_true
  | .one, _, _, _, _, ⟨.root, hp⟩ => absurd hp Bool.false_ne_true
  | .gate _ _, _, _, _, _, ⟨.root, _⟩ => rfl
  | .gate _ _, b, c, ε, η, ⟨.left p, hp⟩ =>
      errorBudget_internal (fun q ↦ b ⟨.left q.1, q.2⟩) (fun q ↦ c ⟨.left q.1, q.2⟩)
        (fun i ↦ ε ⟨.left i.1, i.2⟩) (fun q ↦ η ⟨.left q.1, q.2⟩) ⟨p, hp⟩
  | .gate _ _, b, c, ε, η, ⟨.right p, hp⟩ =>
      errorBudget_internal (fun q ↦ b ⟨.right q.1, q.2⟩) (fun q ↦ c ⟨.right q.1, q.2⟩)
        (fun i ↦ ε ⟨.right i.1, i.2⟩) (fun q ↦ η ⟨.right q.1, q.2⟩) ⟨p, hp⟩

/-- `errorBudget b c ε η p` is nonnegative whenever $c_q > 0$, $\varepsilon_i \ge 0$, and
$\eta_q \ge 0$. -/
theorem errorBudget_nonneg {K : ℕ} {T : EMLTree K}
    {b c : EMLInternalNode T → ℝ} {ε : EMLLeaf T → ℝ} {η : EMLInternalNode T → ℝ}
    (hc : ∀ q, 0 < c q) (hε : ∀ i, 0 ≤ ε i) (hη : ∀ q, 0 ≤ η q) (p : EMLNode T) :
    0 ≤ errorBudget b c ε η p := by
  refine node_bottom_up_induction (fun p ↦ 0 ≤ errorBudget b c ε η p) ?_ ?_ p
  · intro i
    rw [errorBudget_leaf]
    exact hε i
  · intro q ihL ihR
    rw [errorBudget_internal]
    have hL : 0 ≤ leftSensitivity b q := (leftSensitivity_pos b q).le
    have hR : 0 ≤ rightSensitivity c q := (rightSensitivity_pos (hc q)).le
    have hηq : 0 ≤ η q := hη q
    positivity

private def leafGateEquiv {K : ℕ} (L R : EMLTree K) :
    EMLLeaf (.gate L R) ≃ EMLLeaf L ⊕ EMLLeaf R where
  toFun
    | ⟨.left p, hp⟩ => Sum.inl ⟨p, hp⟩
    | ⟨.right p, hp⟩ => Sum.inr ⟨p, hp⟩
  invFun
    | Sum.inl ⟨p, hp⟩ => ⟨.left p, hp⟩
    | Sum.inr ⟨p, hp⟩ => ⟨.right p, hp⟩
  left_inv
    | ⟨.left _, _⟩ => rfl
    | ⟨.right _, _⟩ => rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

private def intGateEquiv {K : ℕ} (L R : EMLTree K) :
    EMLInternalNode (.gate L R) ≃ Unit ⊕ EMLInternalNode L ⊕ EMLInternalNode R where
  toFun
    | ⟨.root, _⟩ => Sum.inl ()
    | ⟨.left p, hp⟩ => Sum.inr (Sum.inl ⟨p, hp⟩)
    | ⟨.right p, hp⟩ => Sum.inr (Sum.inr ⟨p, hp⟩)
  invFun
    | Sum.inl () => ⟨.root, rfl⟩
    | Sum.inr (Sum.inl ⟨p, hp⟩) => ⟨.left p, hp⟩
    | Sum.inr (Sum.inr ⟨p, hp⟩) => ⟨.right p, hp⟩
  left_inv
    | ⟨.root, _⟩ => rfl
    | ⟨.left _, _⟩ => rfl
    | ⟨.right _, _⟩ => rfl
  right_inv
    | Sum.inl () => rfl
    | Sum.inr (Sum.inl ⟨_, _⟩) => rfl
    | Sum.inr (Sum.inr ⟨_, _⟩) => rfl

/-- Exact expansion of the root error budget $\delta_\rho$ as the path-sensitivity-weighted sum
of leaf bounds $\varepsilon_i$ and internal gate tolerances $\eta_q$. -/
theorem errorBudget_root_eq_sum {K : ℕ} :
    {T : EMLTree K} → (b c : EMLInternalNode T → ℝ) →
    (ε : EMLLeaf T → ℝ) → (η : EMLInternalNode T → ℝ) →
    errorBudget b c ε η .root =
      (∑ i : EMLLeaf T, pathSensitivity b c i.1 * ε i) +
        ∑ q : EMLInternalNode T, pathSensitivity b c q.1 * η q
  | .input k, b, c, ε, η => by
      have hunivL : (Finset.univ : Finset (EMLLeaf (.input k))) = {⟨.root, rfl⟩} := by
        ext ⟨p, hp⟩
        cases p
        simp only [Finset.mem_univ, Finset.mem_singleton]
      have hemp : IsEmpty (EMLInternalNode (.input k)) :=
        ⟨by rintro ⟨p, hp⟩; cases p; exact absurd hp Bool.false_ne_true⟩
      rw [hunivL, Finset.sum_singleton, pathSensitivity_root, one_mul,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rfl
  | .one, b, c, ε, η => by
      have hunivL : (Finset.univ : Finset (EMLLeaf (.one : EMLTree K))) = {⟨.root, rfl⟩} := by
        ext ⟨p, hp⟩
        cases p
        simp only [Finset.mem_univ, Finset.mem_singleton]
      have hemp : IsEmpty (EMLInternalNode (.one : EMLTree K)) :=
        ⟨by rintro ⟨p, hp⟩; cases p; exact absurd hp Bool.false_ne_true⟩
      rw [hunivL, Finset.sum_singleton, pathSensitivity_root, one_mul,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rfl
  | .gate L R, b, c, ε, η => by
      let rt : EMLInternalNode (.gate L R) := ⟨.root, rfl⟩
      let bL : EMLInternalNode L → ℝ := fun q ↦ b ⟨.left q.1, q.2⟩
      let cL : EMLInternalNode L → ℝ := fun q ↦ c ⟨.left q.1, q.2⟩
      let εL : EMLLeaf L → ℝ := fun i ↦ ε ⟨.left i.1, i.2⟩
      let ηL : EMLInternalNode L → ℝ := fun q ↦ η ⟨.left q.1, q.2⟩
      let bR : EMLInternalNode R → ℝ := fun q ↦ b ⟨.right q.1, q.2⟩
      let cR : EMLInternalNode R → ℝ := fun q ↦ c ⟨.right q.1, q.2⟩
      let εR : EMLLeaf R → ℝ := fun i ↦ ε ⟨.right i.1, i.2⟩
      let ηR : EMLInternalNode R → ℝ := fun q ↦ η ⟨.right q.1, q.2⟩
      have hroot : errorBudget b c ε η .root =
          leftSensitivity b rt * errorBudget bL cL εL ηL .root +
            rightSensitivity c rt * errorBudget bR cR εR ηR .root + η rt := rfl
      have hsumL_gate :
          (∑ i : EMLLeaf (.gate L R), pathSensitivity b c i.1 * ε i) =
            (∑ iL : EMLLeaf L, leftSensitivity b rt * (pathSensitivity bL cL iL.1 * εL iL)) +
              ∑ iR : EMLLeaf R, rightSensitivity c rt * (pathSensitivity bR cR iR.1 * εR iR) := by
        rw [← Equiv.sum_comp (leafGateEquiv L R).symm, Fintype.sum_sum_type]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun iL _ ↦ ?_
          change pathSensitivity b c (.left iL.1) * εL iL = _
          rw [pathSensitivity_left b c iL.1, mul_assoc]
        · refine Finset.sum_congr rfl fun iR _ ↦ ?_
          change pathSensitivity b c (.right iR.1) * εR iR = _
          rw [pathSensitivity_right b c iR.1, mul_assoc]
      have hsumI_gate :
          (∑ q : EMLInternalNode (.gate L R), pathSensitivity b c q.1 * η q) =
            η rt +
              ((∑ qL : EMLInternalNode L,
                  leftSensitivity b rt * (pathSensitivity bL cL qL.1 * ηL qL)) +
                ∑ qR : EMLInternalNode R,
                  rightSensitivity c rt * (pathSensitivity bR cR qR.1 * ηR qR)) := by
        rw [← Equiv.sum_comp (intGateEquiv L R).symm, Fintype.sum_sum_type,
          Fintype.sum_unique, Fintype.sum_sum_type]
        refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
        · change pathSensitivity b c .root * η rt = η rt
          rw [pathSensitivity_root, one_mul]
        · refine Finset.sum_congr rfl fun qL _ ↦ ?_
          change pathSensitivity b c (.left qL.1) * ηL qL = _
          rw [pathSensitivity_left b c qL.1, mul_assoc]
        · refine Finset.sum_congr rfl fun qR _ ↦ ?_
          change pathSensitivity b c (.right qR.1) * ηR qR = _
          rw [pathSensitivity_right b c qR.1, mul_assoc]
      rw [hroot, errorBudget_root_eq_sum bL cL εL ηL, errorBudget_root_eq_sum bR cR εR ηR,
        hsumL_gate, hsumI_gate, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring

/-! ### Deterministic path-product error bound and positivity -/

private lemma mem_Icc_and_approx_mem_Icc {lo hi δ x xhat : ℝ}
    (hx : x ∈ Set.Icc (lo + δ) (hi - δ)) (herr : |xhat - x| ≤ δ) :
    xhat ∈ Set.Icc lo hi ∧ x ∈ Set.Icc lo hi := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans herr
  obtain ⟨hlo, hhi⟩ := abs_le.mp herr
  exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
    ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

private lemma path_bound_at {K : ℕ} (T : EMLTree K)
    (a b c d : EMLInternalNode T → ℝ) (hc : ∀ q, 0 < c q)
    (ε : EMLLeaf T → ℝ) (η : EMLInternalNode T → ℝ)
    (s : Fin K → ℝ) (fhat : EMLNode T → ℝ) (ξs : EMLInternalNode T → ℝ)
    (hleaf : ∀ i : EMLLeaf T, |fhat i.1 - nodeEval i.1 s| ≤ ε i)
    (hint : ∀ q : EMLInternalNode T,
      fhat q.1 = eml (fhat (leftChild q)) (fhat (rightChild q)) + ξs q ∧ |ξs q| ≤ η q)
    (hbufL : ∀ q : EMLInternalNode T,
      nodeEval (leftChild q) s ∈
        Set.Icc (a q + errorBudget b c ε η (leftChild q))
          (b q - errorBudget b c ε η (leftChild q)))
    (hbufR : ∀ q : EMLInternalNode T,
      nodeEval (rightChild q) s ∈
        Set.Icc (c q + errorBudget b c ε η (rightChild q))
          (d q - errorBudget b c ε η (rightChild q))) :
    (∀ q : EMLInternalNode T,
      fhat (leftChild q) ∈ Set.Icc (a q) (b q) ∧
        fhat (rightChild q) ∈ Set.Icc (c q) (d q) ∧
        0 < fhat (rightChild q)) ∧
      (∀ q : EMLInternalNode T, |fhat q.1 - nodeEval q.1 s| ≤ errorBudget b c ε η q.1) ∧
      |fhat .root - eval T s| ≤
        (∑ i : EMLLeaf T, pathSensitivity b c i.1 * ε i) +
          ∑ q : EMLInternalNode T, pathSensitivity b c q.1 * η q := by
  have hnode : ∀ p : EMLNode T, |fhat p - nodeEval p s| ≤ errorBudget b c ε η p := by
    refine node_bottom_up_induction
      (fun p ↦ |fhat p - nodeEval p s| ≤ errorBudget b c ε η p) ?_ ?_
    · intro i
      rw [errorBudget_leaf]
      exact hleaf i
    · intro q ihL ihR
      obtain ⟨hu_hat, hu_ex⟩ := mem_Icc_and_approx_mem_Icc (hbufL q) ihL
      obtain ⟨hv_hat, hv_ex⟩ := mem_Icc_and_approx_mem_Icc (hbufR q) ihR
      have hlip := eml_local_lipschitz (hc q) hu_hat hu_ex hv_hat hv_ex
      rw [← leftSensitivity_def b q, one_div, ← rightSensitivity_def c q] at hlip
      have hsplit : fhat q.1 - nodeEval q.1 s =
          (eml (fhat (leftChild q)) (fhat (rightChild q)) -
            eml (nodeEval (leftChild q) s) (nodeEval (rightChild q) s)) + ξs q := by
        rw [(hint q).1, nodeEval_internal]
        ring
      rw [hsplit, errorBudget_internal]
      have hL_nonneg : 0 ≤ leftSensitivity b q := (leftSensitivity_pos b q).le
      have hR_nonneg : 0 ≤ rightSensitivity c q := (rightSensitivity_pos (hc q)).le
      calc
        |(eml (fhat (leftChild q)) (fhat (rightChild q)) -
            eml (nodeEval (leftChild q) s) (nodeEval (rightChild q) s)) + ξs q|
            ≤ |eml (fhat (leftChild q)) (fhat (rightChild q)) -
                eml (nodeEval (leftChild q) s) (nodeEval (rightChild q) s)| + |ξs q| :=
              abs_add_le _ _
        _ ≤ (leftSensitivity b q * |fhat (leftChild q) - nodeEval (leftChild q) s| +
              rightSensitivity c q * |fhat (rightChild q) - nodeEval (rightChild q) s|) + η q :=
              add_le_add hlip (hint q).2
        _ ≤ (leftSensitivity b q * errorBudget b c ε η (leftChild q) +
              rightSensitivity c q * errorBudget b c ε η (rightChild q)) + η q :=
              add_le_add_left
                (add_le_add (mul_le_mul_of_nonneg_left ihL hL_nonneg)
                  (mul_le_mul_of_nonneg_left ihR hR_nonneg)) (η q)
  refine ⟨fun q ↦ ?_, fun q ↦ hnode q.1, ?_⟩
  · obtain ⟨hu_hat, _⟩ := mem_Icc_and_approx_mem_Icc (hbufL q) (hnode (leftChild q))
    obtain ⟨hv_hat, _⟩ := mem_Icc_and_approx_mem_Icc (hbufR q) (hnode (rightChild q))
    exact ⟨hu_hat, hv_hat, lt_of_lt_of_le (hc q) hv_hat.1⟩
  · have hroot := hnode .root
    rwa [nodeEval_root, errorBudget_root_eq_sum] at hroot

/-- Deterministic path-product error bound and logarithm-argument positivity for a perturbed
EML computation tree on a domain $D \subseteq \mathbb{R}^K$ satisfying the buffered range
conditions (generalizing the compact real-admissible setting). -/
theorem thm_path_bound {K : ℕ} (T : EMLTree K) {D : Set (Fin K → ℝ)}
    (a b c d : EMLInternalNode T → ℝ) (hc : ∀ q, 0 < c q)
    (ε : EMLLeaf T → ℝ) (η : EMLInternalNode T → ℝ)
    (Fhat : EMLNode T → (Fin K → ℝ) → ℝ)
    (ξ : EMLInternalNode T → (Fin K → ℝ) → ℝ)
    (hleaf : ∀ s ∈ D, ∀ i : EMLLeaf T, |Fhat i.1 s - nodeEval i.1 s| ≤ ε i)
    (hint : ∀ s ∈ D, ∀ q : EMLInternalNode T,
      Fhat q.1 s = eml (Fhat (leftChild q) s) (Fhat (rightChild q) s) + ξ q s ∧ |ξ q s| ≤ η q)
    (hbufL : ∀ q : EMLInternalNode T,
      nodeEval (leftChild q) '' D ⊆
        Set.Icc (a q + errorBudget b c ε η (leftChild q))
          (b q - errorBudget b c ε η (leftChild q)))
    (hbufR : ∀ q : EMLInternalNode T,
      nodeEval (rightChild q) '' D ⊆
        Set.Icc (c q + errorBudget b c ε η (rightChild q))
          (d q - errorBudget b c ε η (rightChild q))) :
    ∀ s ∈ D,
      (∀ q : EMLInternalNode T,
        Fhat (leftChild q) s ∈ Set.Icc (a q) (b q) ∧
          Fhat (rightChild q) s ∈ Set.Icc (c q) (d q) ∧
          0 < Fhat (rightChild q) s) ∧
        (∀ q : EMLInternalNode T, |Fhat q.1 s - nodeEval q.1 s| ≤ errorBudget b c ε η q.1) ∧
        |Fhat .root s - eval T s| ≤
          (∑ i : EMLLeaf T, pathSensitivity b c i.1 * ε i) +
            ∑ q : EMLInternalNode T, pathSensitivity b c q.1 * η q := by
  intro s hs
  exact path_bound_at T a b c d hc ε η s (fun p ↦ Fhat p s) (fun q ↦ ξ q s)
    (hleaf s hs) (hint s hs) (fun q ↦ hbufL q ⟨s, hs, rfl⟩) (fun q ↦ hbufR q ⟨s, hs, rfl⟩)

/-- Sequential schedule form of `thm_path_bound` when node values are produced by
`runSchedule` along an arbitrary admissible evaluation order `order`. -/
theorem thm_path_bound_schedule {K : ℕ} (T : EMLTree K) {D : Set (Fin K → ℝ)}
    (a b c d : EMLInternalNode T → ℝ) (hc : ∀ q, 0 < c q)
    (ε : EMLLeaf T → ℝ) (η : EMLInternalNode T → ℝ)
    (FhatLeaf : EMLLeaf T → (Fin K → ℝ) → ℝ)
    (ξ : EMLInternalNode T → (Fin K → ℝ) → ℝ)
    {order : List (EMLInternalNode T)} (hord : IsAdmissibleOrder T order)
    (hleaf : ∀ s ∈ D, ∀ i : EMLLeaf T, |FhatLeaf i s - nodeEval i.1 s| ≤ ε i)
    (hξ : ∀ s ∈ D, ∀ q : EMLInternalNode T, |ξ q s| ≤ η q)
    (hbufL : ∀ q : EMLInternalNode T,
      nodeEval (leftChild q) '' D ⊆
        Set.Icc (a q + errorBudget b c ε η (leftChild q))
          (b q - errorBudget b c ε η (leftChild q)))
    (hbufR : ∀ q : EMLInternalNode T,
      nodeEval (rightChild q) '' D ⊆
        Set.Icc (c q + errorBudget b c ε η (rightChild q))
          (d q - errorBudget b c ε η (rightChild q))) :
    ∀ s ∈ D,
      let Fhat : EMLNode T → ℝ :=
        runSchedule (fun i ↦ FhatLeaf i s) (fun q u v ↦ eml u v + ξ q s) order
      (∀ q : EMLInternalNode T,
        Fhat (leftChild q) ∈ Set.Icc (a q) (b q) ∧
          Fhat (rightChild q) ∈ Set.Icc (c q) (d q) ∧
          0 < Fhat (rightChild q)) ∧
        (∀ q : EMLInternalNode T, |Fhat q.1 - nodeEval q.1 s| ≤ errorBudget b c ε η q.1) ∧
        |Fhat .root - eval T s| ≤
          (∑ i : EMLLeaf T, pathSensitivity b c i.1 * ε i) +
            ∑ q : EMLInternalNode T, pathSensitivity b c q.1 * η q := by
  let FhatFull : EMLNode T → (Fin K → ℝ) → ℝ :=
    fun p s ↦ runSchedule (fun i ↦ FhatLeaf i s) (fun q u v ↦ eml u v + ξ q s) order p
  have hleaf' : ∀ s ∈ D, ∀ i : EMLLeaf T, |FhatFull i.1 s - nodeEval i.1 s| ≤ ε i := by
    intro s hs i
    have hrun := (runSchedule_eq_of_isAdmissibleOrder
      (fun j ↦ FhatLeaf j s) (fun q u v ↦ eml u v + ξ q s) hord).1 i
    change |runSchedule (fun j ↦ FhatLeaf j s) (fun q u v ↦ eml u v + ξ q s) order i.1 -
      nodeEval i.1 s| ≤ ε i
    rw [hrun]
    exact hleaf s hs i
  have hint' : ∀ s ∈ D, ∀ q : EMLInternalNode T,
      FhatFull q.1 s = eml (FhatFull (leftChild q) s) (FhatFull (rightChild q) s) + ξ q s ∧
        |ξ q s| ≤ η q := by
    intro s hs q
    exact ⟨(runSchedule_eq_of_isAdmissibleOrder
      (fun j ↦ FhatLeaf j s) (fun q' u v ↦ eml u v + ξ q' s) hord).2 q, hξ s hs q⟩
  exact thm_path_bound T a b c d hc ε η FhatFull ξ hleaf' hint' hbufL hbufR

/-! ### High-probability AWGN tree reliability bound -/

/-- High-probability AWGN tree error and logarithm-positivity bound under independent
centered Gaussian gate errors $\xi_q \sim \mathcal{N}(0, \sigma_q^2 / A_q^2)$. -/
theorem cor_hp_awgn_tree {K : ℕ} (T : EMLTree K) {D : Set (Fin K → ℝ)}
    (a b c d : EMLInternalNode T → ℝ) (hc : ∀ q, 0 < c q)
    (ε : EMLLeaf T → ℝ) (η σ A : EMLInternalNode T → ℝ)
    (hη : ∀ q, 0 < η q) (hσ : ∀ q, 0 < σ q) (hA : ∀ q, 0 < A q)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ξ : EMLInternalNode T → Ω → ℝ)
    (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ q : EMLInternalNode T,
      HasLaw (ξ q) (gaussianReal 0 ⟨(σ q / A q) ^ 2, sq_nonneg _⟩) P)
    {s : Fin K → ℝ} (hs : s ∈ D)
    (Fhat : EMLNode T → (Fin K → ℝ) → Ω → ℝ)
    (hleaf : ∀ ω, ∀ i : EMLLeaf T, |Fhat i.1 s ω - nodeEval i.1 s| ≤ ε i)
    (hint : ∀ ω, ∀ q : EMLInternalNode T,
      Fhat q.1 s ω = eml (Fhat (leftChild q) s ω) (Fhat (rightChild q) s ω) + ξ q ω)
    (hbufL : ∀ q : EMLInternalNode T,
      nodeEval (leftChild q) '' D ⊆
        Set.Icc (a q + errorBudget b c ε η (leftChild q))
          (b q - errorBudget b c ε η (leftChild q)))
    (hbufR : ∀ q : EMLInternalNode T,
      nodeEval (rightChild q) '' D ⊆
        Set.Icc (c q + errorBudget b c ε η (rightChild q))
          (d q - errorBudget b c ε η (rightChild q))) :
    ∏ q : EMLInternalNode T, (1 - 2 * ProbabilityTheory.gaussianQ (A q * η q / σ q)) ≤
      P.real {ω |
        |Fhat .root s ω - eval T s| ≤
          (∑ i : EMLLeaf T, pathSensitivity b c i.1 * ε i) +
            ∑ q : EMLInternalNode T, pathSensitivity b c q.1 * η q ∧
        ∀ q : EMLInternalNode T,
          Fhat (leftChild q) s ω ∈ Set.Icc (a q) (b q) ∧
            Fhat (rightChild q) s ω ∈ Set.Icc (c q) (d q) ∧
            0 < Fhat (rightChild q) s ω} := by
  let E_good : Set Ω := ⋂ q : EMLInternalNode T, {ω | |ξ q ω| ≤ η q}
  have hmeas_q : ∀ q : EMLInternalNode T,
      MeasurableSet[MeasurableSpace.comap (ξ q) inferInstance] {ω | |ξ q ω| ≤ η q} :=
    fun q ↦ ⟨{x : ℝ | |x| ≤ η q},
      measurableSet_le continuous_abs.measurable measurable_const, rfl⟩
  have hindep_prod : P E_good = ∏ q : EMLInternalNode T, P {ω | |ξ q ω| ≤ η q} :=
    hξ_indep.meas_iInter hmeas_q
  have hreal_prod :
      P.real E_good =
        ∏ q : EMLInternalNode T, (1 - 2 * ProbabilityTheory.gaussianQ (A q * η q / σ q)) := by
    rw [measureReal_def, hindep_prod, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← measureReal_def]
    let v : ℝ≥0 := ⟨(σ q / A q) ^ 2, sq_nonneg _⟩
    have hv : 0 < v := NNReal.coe_pos.mp (sq_pos_of_pos (div_pos (hσ q) (hA q)))
    have hlaw_q : HasLaw (ξ q) (gaussianReal 0 v) P := hξ_law q
    rw [hlaw_q.measureReal_eq (measurableSet_le continuous_abs.measurable measurable_const),
      gaussianReal_real_abs_le v hv (hη q).le]
    congr 2
    have hv_coe : (v : ℝ) = (σ q / A q) ^ 2 := rfl
    rw [hv_coe, Real.sqrt_sq (div_pos (hσ q) (hA q)).le]
    field_simp [(hA q).ne', (hσ q).ne']
  have hsub : E_good ⊆
      {ω |
        |Fhat .root s ω - eval T s| ≤
          (∑ i : EMLLeaf T, pathSensitivity b c i.1 * ε i) +
            ∑ q : EMLInternalNode T, pathSensitivity b c q.1 * η q ∧
        ∀ q : EMLInternalNode T,
          Fhat (leftChild q) s ω ∈ Set.Icc (a q) (b q) ∧
            Fhat (rightChild q) s ω ∈ Set.Icc (c q) (d q) ∧
            0 < Fhat (rightChild q) s ω} := by
    intro ω hω
    have hξ_le : ∀ q : EMLInternalNode T, |ξ q ω| ≤ η q := by
      intro q
      exact (Set.mem_iInter.mp hω q : |ξ q ω| ≤ η q)
    obtain ⟨hrect, _, hroot⟩ :=
      path_bound_at T a b c d hc ε η s (fun p ↦ Fhat p s ω) (fun q ↦ ξ q ω)
        (hleaf ω) (fun q ↦ ⟨hint ω q, hξ_le q⟩)
        (fun q ↦ hbufL q ⟨s, hs, rfl⟩) (fun q ↦ hbufR q ⟨s, hs, rfl⟩)
    exact ⟨hroot, hrect⟩
  rw [← hreal_prod]
  exact measureReal_mono hsub (measure_ne_top P _)

/-! ### Finite-alphabet and digital gate interface -/

/-- Leaf quantization error bound $\bar{\Delta}_i$, equal to $\Delta_k$ when leaf $i$ reads
coordinate $k \in \mathrm{Fin}\,K$ and $0$ when leaf $i$ is the constant $1$. -/
def leafQuantBound {K : ℕ} (T : EMLTree K) (Δ : Fin K → ℝ) (i : EMLLeaf T) : ℝ :=
  match i.1.subtree with
  | .input k => Δ k
  | .one => 0
  | .gate _ _ => 0

/-- Definitional unfolding of `leafQuantBound`. -/
theorem leafQuantBound_def {K : ℕ} (T : EMLTree K) (Δ : Fin K → ℝ) (i : EMLLeaf T) :
    leafQuantBound T Δ i = match i.1.subtree with
      | .input k => Δ k
      | .one => 0
      | .gate _ _ => 0 := rfl

@[simp]
theorem leafQuantBound_input {K : ℕ} (T : EMLTree K) (Δ : Fin K → ℝ) (i : EMLLeaf T)
    {k : Fin K} (h : i.1.subtree = .input k) :
    leafQuantBound T Δ i = Δ k := by
  rw [leafQuantBound_def, h]

@[simp]
theorem leafQuantBound_one {K : ℕ} (T : EMLTree K) (Δ : Fin K → ℝ) (i : EMLLeaf T)
    (h : i.1.subtree = .one) :
    leafQuantBound T Δ i = 0 := by
  rw [leafQuantBound_def, h]

/-- `leafQuantBound T Δ i` is nonnegative whenever every coordinate quantization bound
$\Delta_k \ge 0$. -/
theorem leafQuantBound_nonneg {K : ℕ} (T : EMLTree K) {Δ : Fin K → ℝ}
    (hΔ : ∀ k, 0 ≤ Δ k) (i : EMLLeaf T) :
    0 ≤ leafQuantBound T Δ i := by
  rcases subtree_leaf_eq i with ⟨k, hk⟩ | hone
  · rw [leafQuantBound_input T Δ i hk]
    exact hΔ k
  · rw [leafQuantBound_one T Δ i hone]

/-- Quantizing input $s$ to $s^{\mathcal{Q}}$ perturbs each leaf value $F_i(s)$ by at most
$\bar{\Delta}_i$. -/
theorem abs_nodeEval_sub_le_leafQuantBound {K : ℕ} (T : EMLTree K) {Δ : Fin K → ℝ}
    {s sQ : Fin K → ℝ} (herr : ∀ k, |s k - sQ k| ≤ Δ k) (i : EMLLeaf T) :
    |nodeEval i.1 sQ - nodeEval i.1 s| ≤ leafQuantBound T Δ i := by
  rcases subtree_leaf_eq i with ⟨k, hk⟩ | hone
  · rw [nodeEval_leaf_input hk sQ, nodeEval_leaf_input hk s,
      leafQuantBound_input T Δ i hk, abs_sub_comm]
    exact herr k
  · rw [nodeEval_leaf_one hone sQ, nodeEval_leaf_one hone s,
      leafQuantBound_one T Δ i hone]
    simp

/-- End-to-end error propagation, logarithm-input positivity, and union-bound reliability
for quantized leaf inputs and finite-alphabet or digital EML gate implementations. -/
theorem cor_digital_interface {K : ℕ} (T : EMLTree K) {D : Set (Fin K → ℝ)}
    (a b c d : EMLInternalNode T → ℝ) (hc : ∀ q, 0 < c q)
    (η : EMLInternalNode T → ℝ)
    (Q : (Fin K → ℝ) → (Fin K → ℝ))
    (Δ : Fin K → ℝ)
    (hbufL : ∀ q : EMLInternalNode T,
      nodeEval (leftChild q) '' D ⊆
        Set.Icc (a q + errorBudget b c (leafQuantBound T Δ) η (leftChild q))
          (b q - errorBudget b c (leafQuantBound T Δ) η (leftChild q)))
    (hbufR : ∀ q : EMLInternalNode T,
      nodeEval (rightChild q) '' D ⊆
        Set.Icc (c q + errorBudget b c (leafQuantBound T Δ) η (rightChild q))
          (d q - errorBudget b c (leafQuantBound T Δ) η (rightChild q)))
    {s : Fin K → ℝ} (hs : s ∈ D) (hQ_err : ∀ k, |s k - Q s k| ≤ Δ k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (E : EMLInternalNode T → Set Ω) (hE_meas : ∀ q, MeasurableSet (E q))
    (p : EMLInternalNode T → ℝ) (hp : ∀ q, P.real (E q)ᶜ ≤ p q)
    (Fhat : EMLNode T → (Fin K → ℝ) → Ω → ℝ)
    (ξ : EMLInternalNode T → Ω → ℝ)
    (hleaf : ∀ ω, ∀ i : EMLLeaf T, Fhat i.1 (Q s) ω = nodeEval i.1 (Q s))
    (hint : ∀ ω, ∀ q : EMLInternalNode T,
      Fhat q.1 (Q s) ω = eml (Fhat (leftChild q) (Q s) ω) (Fhat (rightChild q) (Q s) ω) + ξ q ω)
    (hξ_event : ∀ q : EMLInternalNode T, ∀ ω ∈ E q, |ξ q ω| ≤ η q) :
    (∀ ω ∈ ⋂ q : EMLInternalNode T, E q,
      |Fhat .root (Q s) ω - eval T s| ≤
        (∑ i : EMLLeaf T, pathSensitivity b c i.1 * leafQuantBound T Δ i) +
          ∑ q : EMLInternalNode T, pathSensitivity b c q.1 * η q ∧
      ∀ q : EMLInternalNode T,
        Fhat (leftChild q) (Q s) ω ∈ Set.Icc (a q) (b q) ∧
          Fhat (rightChild q) (Q s) ω ∈ Set.Icc (c q) (d q) ∧
          0 < Fhat (rightChild q) (Q s) ω) ∧
    (1 - ∑ q : EMLInternalNode T, p q ≤ P.real (⋂ q : EMLInternalNode T, E q) ∧
      1 - ∑ q : EMLInternalNode T, p q ≤
        P.real {ω |
          |Fhat .root (Q s) ω - eval T s| ≤
            (∑ i : EMLLeaf T, pathSensitivity b c i.1 * leafQuantBound T Δ i) +
              ∑ q : EMLInternalNode T, pathSensitivity b c q.1 * η q ∧
          ∀ q : EMLInternalNode T,
            Fhat (leftChild q) (Q s) ω ∈ Set.Icc (a q) (b q) ∧
              Fhat (rightChild q) (Q s) ω ∈ Set.Icc (c q) (d q) ∧
              0 < Fhat (rightChild q) (Q s) ω}) := by
  have hevent : ∀ ω ∈ ⋂ q : EMLInternalNode T, E q,
      |Fhat .root (Q s) ω - eval T s| ≤
        (∑ i : EMLLeaf T, pathSensitivity b c i.1 * leafQuantBound T Δ i) +
          ∑ q : EMLInternalNode T, pathSensitivity b c q.1 * η q ∧
      ∀ q : EMLInternalNode T,
        Fhat (leftChild q) (Q s) ω ∈ Set.Icc (a q) (b q) ∧
          Fhat (rightChild q) (Q s) ω ∈ Set.Icc (c q) (d q) ∧
          0 < Fhat (rightChild q) (Q s) ω := by
    intro ω hω
    have hleaf_ω : ∀ i : EMLLeaf T,
        |Fhat i.1 (Q s) ω - nodeEval i.1 s| ≤ leafQuantBound T Δ i := by
      intro i
      rw [hleaf ω i]
      exact abs_nodeEval_sub_le_leafQuantBound T hQ_err i
    have hint_ω : ∀ q : EMLInternalNode T,
        Fhat q.1 (Q s) ω =
          eml (Fhat (leftChild q) (Q s) ω) (Fhat (rightChild q) (Q s) ω) + ξ q ω ∧
          |ξ q ω| ≤ η q := by
      intro q
      exact ⟨hint ω q, hξ_event q ω (Set.mem_iInter.mp hω q)⟩
    obtain ⟨hrect, _, hroot⟩ :=
      path_bound_at T a b c d hc (leafQuantBound T Δ) η s
        (fun node ↦ Fhat node (Q s) ω) (fun q ↦ ξ q ω)
        hleaf_ω hint_ω (fun q ↦ hbufL q ⟨s, hs, rfl⟩) (fun q ↦ hbufR q ⟨s, hs, rfl⟩)
    exact ⟨hroot, hrect⟩
  have hmeas : MeasurableSet (⋂ q : EMLInternalNode T, E q) := MeasurableSet.iInter hE_meas
  have hcompl : (⋂ q : EMLInternalNode T, E q)ᶜ = ⋃ q : EMLInternalNode T, (E q)ᶜ :=
    Set.compl_iInter E
  have hunion : P.real (⋃ q : EMLInternalNode T, (E q)ᶜ) ≤ ∑ q : EMLInternalNode T, p q :=
    (measureReal_iUnion_fintype_le (fun q : EMLInternalNode T ↦ (E q)ᶜ)).trans
      (Finset.sum_le_sum (fun q _ ↦ hp q))
  have hprob : 1 - ∑ q : EMLInternalNode T, p q ≤ P.real (⋂ q : EMLInternalNode T, E q) := by
    have hcompl_eq :
        P.real (⋂ q : EMLInternalNode T, E q)ᶜ = 1 - P.real (⋂ q : EMLInternalNode T, E q) := by
      rw [measureReal_compl hmeas, probReal_univ]
    rw [hcompl] at hcompl_eq
    linarith
  exact ⟨hevent, hprob, hprob.trans (measureReal_mono hevent (measure_ne_top P _))⟩

end Papers.arxiv_2607_16360
