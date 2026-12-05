module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Salil Parth Tripathi, Bertrand Chapron,
Fabrice Collard, Nicolas Courty, and Ronan Fablet, "Take It or Leave It: Intent-Controlled
Partial Optimal Transport", arXiv:2605.20030 (v1), https://arxiv.org/abs/2605.20030.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2605_20030.SlackAndSubcoupling
import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# IC-POT Dual Caps, Complementary Slackness, and Dominated Edges

This module formalizes the dual linear programming formulation of Intent-Controlled Partial Optimal
Transport (IC-POT) with local side-specific caps, its Lagrangian infimum derivation, weak and strong
LP duality, complementary slackness, and admissible-support edge domination (`C i j > c_s i + c_t j`
and tie removal when `C i j = c_s i + c_t j`) from `arXiv:2605.20030v1`, proved under standard Lean
axioms.

## Main declarations

- **Dual Formulation and Strong Duality** (Section 3.2, Proposition 3 `\label{prop:dual}`,
  `\eqref{eq:apot-dual}`, Appendix D): `IsICPOTDualFeasible`, `icpotLagrangian`, `icpotDualObj`,
  `IsICPOTDualOptimal`, `icpotDualOptValue`, `bddBelow_icpotLagrangian_nonneg_iff`,
  `sInf_icpotLagrangian_nonneg_eq_icpotDualObj`, `icpot_weak_duality`,
  `exists_isICPOTDualOptimal_of_isICPOTSlackOptimal`, `icpotSlackOptValue_eq_icpotDualOptValue`.
- **Complementary Slackness** (Section 3.2, Proposition 4 `\label{prop:cs}`, Appendix D):
  `icpot_complementary_slackness_iff`, `mul_eq_zero_of_primal_dual_optimal`,
  `icpot_complementary_slackness`.
- **Admissible Support and Dominated Edges** (Section 3.2, Proposition 5 `\label{prop:dominated}`,
  Appendix D): `dropEdgePlan`, `dropEdgeSourceSlack`, `dropEdgeTargetSlack`,
  `isICPOTSlackFeasible_dropEdge`, `icpotSlackObj_dropEdge_sub`,
  `apply_eq_zero_of_isICPOTSlackOptimal_of_gt`, `isICPOTSlackOptimal_dropEdge_of_eq`,
  `exists_isICPOTSlackOptimal_apply_eq_zero_of_eq`.

## Source correspondence

- `main.tex` (`arXiv:2605.20030v1`): Section 3.2 and Appendix D
  (`\label{app:dual-structure-proofs}`, lines 787–865): Propositions 3 (`\label{prop:dual}`,
  `\eqref{eq:apot-dual}`), 4, and 5.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_20030

/-! ### Proposition 3: Dual Formulation, Lagrangian Infimum, and Strong Duality -/

section DualFeasibleDefs

variable {ι κ : Type*}

/-- A pair of dual potentials `(f, g)` is feasible for the IC-POT dual problem
`\eqref{eq:apot-dual}` if `f i + g j ≤ C i j`, `f i ≤ c_s i`, and `g j ≤ c_t j` for all `i, j`. -/
def IsICPOTDualFeasible (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (f : ι → ℝ) (g : κ → ℝ) : Prop :=
  (∀ i j, f i + g j ≤ C i j) ∧ (∀ i, f i ≤ c_s i) ∧ (∀ j, g j ≤ c_t j)

/-- Definitional unfolding lemma for `IsICPOTDualFeasible`. -/
theorem isICPOTDualFeasible_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (f : ι → ℝ) (g : κ → ℝ) :
    IsICPOTDualFeasible C c_s c_t f g =
      ((∀ i j, f i + g j ≤ C i j) ∧ (∀ i, f i ≤ c_s i) ∧ (∀ j, g j ≤ c_t j)) := by rfl

/-- Characterization of `IsICPOTDualFeasible` by its pairwise and side-specific cap bounds. -/
@[simp, grind =]
theorem isICPOTDualFeasible_iff (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (f : ι → ℝ) (g : κ → ℝ) :
    IsICPOTDualFeasible C c_s c_t f g ↔
      (∀ i j, f i + g j ≤ C i j) ∧ (∀ i, f i ≤ c_s i) ∧ (∀ j, g j ≤ c_t j) := Iff.rfl

/-- Pairwise transport cost bound `f i + g j ≤ C i j` for a dual-feasible pair `(f, g)`. -/
theorem IsICPOTDualFeasible.add_le_cost {C : Matrix ι κ ℝ} {c_s f : ι → ℝ} {c_t g : κ → ℝ}
    (h : IsICPOTDualFeasible C c_s c_t f g) (i : ι) (j : κ) : f i + g j ≤ C i j := h.1 i j

/-- Source unmatched cap `f i ≤ c_s i` for a dual-feasible pair `(f, g)`. -/
theorem IsICPOTDualFeasible.le_sourceCost {C : Matrix ι κ ℝ} {c_s f : ι → ℝ} {c_t g : κ → ℝ}
    (h : IsICPOTDualFeasible C c_s c_t f g) (i : ι) : f i ≤ c_s i := h.2.1 i

/-- Target unmatched cap `g j ≤ c_t j` for a dual-feasible pair `(f, g)`. -/
theorem IsICPOTDualFeasible.le_targetCost {C : Matrix ι κ ℝ} {c_s f : ι → ℝ} {c_t g : κ → ℝ}
    (h : IsICPOTDualFeasible C c_s c_t f g) (j : κ) : g j ≤ c_t j := h.2.2 j

/-- Nonnegativity of the pairwise dual slack `0 ≤ C i j - f i - g j` for a dual-feasible pair. -/
theorem IsICPOTDualFeasible.cost_sub_nonneg {C : Matrix ι κ ℝ} {c_s f : ι → ℝ} {c_t g : κ → ℝ}
    (h : IsICPOTDualFeasible C c_s c_t f g) (i : ι) (j : κ) : 0 ≤ C i j - f i - g j := by
  linarith [h.add_le_cost i j]

/-- Nonnegativity of the source cap slack `0 ≤ c_s i - f i` for a dual-feasible pair. -/
theorem IsICPOTDualFeasible.sourceCost_sub_nonneg {C : Matrix ι κ ℝ} {c_s f : ι → ℝ}
    {c_t g : κ → ℝ} (h : IsICPOTDualFeasible C c_s c_t f g) (i : ι) : 0 ≤ c_s i - f i :=
  sub_nonneg.mpr (h.le_sourceCost i)

/-- Nonnegativity of the target cap slack `0 ≤ c_t j - g j` for a dual-feasible pair. -/
theorem IsICPOTDualFeasible.targetCost_sub_nonneg {C : Matrix ι κ ℝ} {c_s f : ι → ℝ}
    {c_t g : κ → ℝ} (h : IsICPOTDualFeasible C c_s c_t f g) (j : κ) : 0 ≤ c_t j - g j :=
  sub_nonneg.mpr (h.le_targetCost j)

/-- The IC-POT dual feasible set is always nonempty for any cost matrix `C` and unmatched cost
profiles `c_s, c_t`. -/
theorem exists_isICPOTDualFeasible [Finite κ] (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) :
    ∃ f g, IsICPOTDualFeasible C c_s c_t f g := by
  have := Fintype.ofFinite κ
  refine ⟨fun i ↦ c_s i - ∑ j : κ, |C i j - c_s i - c_t j|, c_t,
    fun i j ↦ ?_, fun i ↦ ?_, fun _ ↦ le_rfl⟩
  · have hle : |C i j - c_s i - c_t j| ≤ ∑ j' : κ, |C i j' - c_s i - c_t j'| :=
      Finset.single_le_sum (f := fun j' : κ ↦ |C i j' - c_s i - c_t j'|)
        (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have habs : -(C i j - c_s i - c_t j) ≤ |C i j - c_s i - c_t j| := neg_le_abs _
    linarith
  · have hsum : 0 ≤ ∑ j : κ, |C i j - c_s i - c_t j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith

end DualFeasibleDefs

section DualAndComplementarySlackness

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Lagrangian `L(P, u, v; f, g)` for the IC-POT slack problem (Appendix D, proof of
Proposition 3), introducing dual multipliers `f : ι → ℝ` and `g : κ → ℝ` for the marginal balance
constraints `P 1 + u = μ` and `Pᵀ 1 + v = ν`. -/
def icpotLagrangian (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) : ℝ :=
  (∑ i, ∑ j, C i j * P i j) + (∑ i, c_s i * u i) + (∑ j, c_t j * v j) +
    (∑ i, f i * (μ i - (∑ j, P i j) - u i)) + (∑ j, g j * (ν j - (∑ i, P i j) - v j))

/-- Definitional unfolding lemma for `icpotLagrangian`. -/
theorem icpotLagrangian_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (f : ι → ℝ) (g : κ → ℝ) :
    icpotLagrangian C c_s c_t μ ν P u v f g =
      (∑ i, ∑ j, C i j * P i j) + (∑ i, c_s i * u i) + (∑ j, c_t j * v j) +
        (∑ i, f i * (μ i - (∑ j, P i j) - u i)) + (∑ j, g j * (ν j - (∑ i, P i j) - v j)) := by
  rfl

/-- The IC-POT dual objective `(∑ i, f i * μ i) + (∑ j, g j * ν j)`. -/
def icpotDualObj (μ : ι → ℝ) (ν : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) : ℝ :=
  (∑ i, f i * μ i) + (∑ j, g j * ν j)

/-- Definitional unfolding lemma for `icpotDualObj`. -/
theorem icpotDualObj_def (μ : ι → ℝ) (ν : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    icpotDualObj μ ν f g = (∑ i, f i * μ i) + (∑ j, g j * ν j) := by rfl

/-- Evaluating `icpotDualObj` at zero potentials yields `0`. -/
@[simp, grind =]
theorem icpotDualObj_zero_right (μ : ι → ℝ) (ν : κ → ℝ) : icpotDualObj μ ν 0 0 = 0 := by
  simp [icpotDualObj_def]

/-- Evaluating `icpotDualObj` on zero marginals yields `0`. -/
@[simp, grind =]
theorem icpotDualObj_zero_left (f : ι → ℝ) (g : κ → ℝ) :
    icpotDualObj (0 : ι → ℝ) (0 : κ → ℝ) f g = 0 := by
  simp [icpotDualObj_def]

/-- Rearranged form of the IC-POT Lagrangian grouping coefficients of `P`, `u`, and `v`
(Appendix D, proof of Proposition 3). -/
theorem icpotLagrangian_eq_rearranged (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (f : ι → ℝ) (g : κ → ℝ) :
    icpotLagrangian C c_s c_t μ ν P u v f g =
      icpotDualObj μ ν f g + (∑ i, ∑ j, (C i j - f i - g j) * P i j) +
        (∑ i, (c_s i - f i) * u i) + (∑ j, (c_t j - g j) * v j) := by
  simp only [icpotLagrangian_def, icpotDualObj_def, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum]
  have hcol_comm : (∑ j, ∑ i, g j * P i j) = ∑ i, ∑ j, g j * P i j := Finset.sum_comm
  linarith [hcol_comm]

/-- A pair `(f, g)` is dual optimal for the IC-POT dual formulation if it is dual feasible and
maximizes `icpotDualObj μ ν` among all dual-feasible pairs. -/
def IsICPOTDualOptimal (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) : Prop :=
  IsICPOTDualFeasible C c_s c_t f g ∧
    ∀ f' g', IsICPOTDualFeasible C c_s c_t f' g' →
      icpotDualObj μ ν f' g' ≤ icpotDualObj μ ν f g

/-- Definitional unfolding lemma for `IsICPOTDualOptimal`. -/
theorem isICPOTDualOptimal_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    IsICPOTDualOptimal C c_s c_t μ ν f g =
      (IsICPOTDualFeasible C c_s c_t f g ∧
        ∀ f' g', IsICPOTDualFeasible C c_s c_t f' g' →
          icpotDualObj μ ν f' g' ≤ icpotDualObj μ ν f g) := by rfl

/-- Characterization of `IsICPOTDualOptimal`. -/
@[simp, grind =]
theorem isICPOTDualOptimal_iff (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    IsICPOTDualOptimal C c_s c_t μ ν f g ↔
      IsICPOTDualFeasible C c_s c_t f g ∧
        ∀ f' g', IsICPOTDualFeasible C c_s c_t f' g' →
          icpotDualObj μ ν f' g' ≤ icpotDualObj μ ν f g := Iff.rfl

/-- The optimal value of the IC-POT dual problem, defined as the supremum of `icpotDualObj μ ν`
over all dual-feasible pairs `(f, g)`. -/
noncomputable def icpotDualOptValue (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) : ℝ :=
  sSup ((fun p : (ι → ℝ) × (κ → ℝ) ↦ icpotDualObj μ ν p.1 p.2) ''
    {p | IsICPOTDualFeasible C c_s c_t p.1 p.2})

/-- Definitional unfolding lemma for `icpotDualOptValue`. -/
theorem icpotDualOptValue_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) :
    icpotDualOptValue C c_s c_t μ ν =
      sSup ((fun p : (ι → ℝ) × (κ → ℝ) ↦ icpotDualObj μ ν p.1 p.2) ''
        {p | IsICPOTDualFeasible C c_s c_t p.1 p.2}) := by rfl

/-- At any optimal dual pair `(f, g)`, the dual objective equals
`icpotDualOptValue C c_s c_t μ ν`. -/
theorem IsICPOTDualOptimal.icpotDualObj_eq_optValue {C : Matrix ι κ ℝ} {c_s μ f : ι → ℝ}
    {c_t ν g : κ → ℝ} (h : IsICPOTDualOptimal C c_s c_t μ ν f g) :
    icpotDualObj μ ν f g = icpotDualOptValue C c_s c_t μ ν := by
  symm
  rw [icpotDualOptValue_def]
  refine IsGreatest.csSup_eq ⟨⟨(f, g), h.1, rfl⟩, ?_⟩
  rintro _ ⟨⟨f', g'⟩, hfeas, rfl⟩
  exact h.2 f' g' hfeas

/-- At `P = 0`, `u = 0`, `v = 0`, the IC-POT Lagrangian equals `icpotDualObj μ ν f g`. -/
@[simp, grind =]
theorem icpotLagrangian_zero (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    icpotLagrangian C c_s c_t μ ν 0 0 0 f g = icpotDualObj μ ν f g := by
  simp [icpotLagrangian_eq_rearranged]

/-- If `(f, g)` is dual feasible and `P, u, v ≥ 0`, then `icpotDualObj μ ν f g` is a lower bound on
`icpotLagrangian C c_s c_t μ ν P u v f g`. -/
theorem icpotDualObj_le_icpotLagrangian_of_isICPOTDualFeasible
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u f : ι → ℝ} {v g : κ → ℝ}
    (hfg : IsICPOTDualFeasible C c_s c_t f g)
    (hP : ∀ i j, 0 ≤ P i j) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    icpotDualObj μ ν f g ≤ icpotLagrangian C c_s c_t μ ν P u v f g := by
  rw [icpotLagrangian_eq_rearranged]
  have h1 : 0 ≤ ∑ i, ∑ j, (C i j - f i - g j) * P i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hfg.cost_sub_nonneg i j) (hP i j)
  have h2 : 0 ≤ ∑ i, (c_s i - f i) * u i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hfg.sourceCost_sub_nonneg i) (hu i)
  have h3 : 0 ≤ ∑ j, (c_t j - g j) * v j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hfg.targetCost_sub_nonneg j) (hv j)
  linarith

private lemma nonneg_of_forall_nonneg_add_mul_ge {a d B : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → B ≤ a + d * t) : 0 ≤ d := by
  by_contra hd
  have hd' : d < 0 := lt_of_not_ge hd
  let t := max 0 ((a - B + 1) / (-d))
  have hmul : a - B + 1 ≤ t * (-d) := (div_le_iff₀ (neg_pos.mpr hd')).mp (le_max_right _ _)
  linarith [h t (le_max_left _ _)]

/-- The IC-POT Lagrangian is bounded below over the nonnegative cone `P, u, v ≥ 0` if and only if
`(f, g)` is dual feasible (Appendix D, proof of Proposition 3). -/
theorem bddBelow_icpotLagrangian_nonneg_iff (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    BddBelow ((fun q : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦
      icpotLagrangian C c_s c_t μ ν q.1 q.2.1 q.2.2 f g) ''
        {q | (∀ i j, 0 ≤ q.1 i j) ∧ (∀ i, 0 ≤ q.2.1 i) ∧ (∀ j, 0 ≤ q.2.2 j)}) ↔
      IsICPOTDualFeasible C c_s c_t f g := by
  classical
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨fun i₀ j₀ ↦ ?_, fun i₀ ↦ ?_, fun j₀ ↦ ?_⟩
    · have hd : 0 ≤ C i₀ j₀ - f i₀ - g j₀ :=
        nonneg_of_forall_nonneg_add_mul_ge (a := icpotDualObj μ ν f g) (B := B) fun t ht ↦ by
          let P : Matrix ι κ ℝ := Matrix.of fun i j ↦ if i = i₀ then if j = j₀ then t else 0 else 0
          simpa [P, icpotLagrangian_eq_rearranged, mul_ite] using hB ⟨(P, 0, 0),
            ⟨fun i j ↦ by dsimp [P]; split_ifs <;> linarith, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, rfl⟩
      linarith
    · have hd : 0 ≤ c_s i₀ - f i₀ :=
        nonneg_of_forall_nonneg_add_mul_ge (a := icpotDualObj μ ν f g) (B := B) fun t ht ↦ by
          let u : ι → ℝ := fun i ↦ if i = i₀ then t else 0
          simpa [u, icpotLagrangian_eq_rearranged, mul_ite] using hB ⟨(0, u, 0),
            ⟨fun _ _ ↦ le_rfl, fun i ↦ by dsimp [u]; split_ifs <;> linarith, fun _ ↦ le_rfl⟩, rfl⟩
      linarith
    · have hd : 0 ≤ c_t j₀ - g j₀ :=
        nonneg_of_forall_nonneg_add_mul_ge (a := icpotDualObj μ ν f g) (B := B) fun t ht ↦ by
          let v : κ → ℝ := fun j ↦ if j = j₀ then t else 0
          simpa [v, icpotLagrangian_eq_rearranged, mul_ite] using hB ⟨(0, 0, v),
            ⟨fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun j ↦ by dsimp [v]; split_ifs <;> linarith⟩, rfl⟩
      linarith
  · exact fun hfg ↦ ⟨icpotDualObj μ ν f g, fun _ ⟨⟨_, _, _⟩, ⟨hP, hu, hv⟩, hEq⟩ ↦
      hEq ▸ icpotDualObj_le_icpotLagrangian_of_isICPOTDualFeasible hfg hP hu hv⟩

/-- For any dual-feasible pair `(f, g)`, the infimum of the IC-POT Lagrangian over `P, u, v ≥ 0` is
attained at `(0, 0, 0)` and equals `icpotDualObj μ ν f g` (Appendix D, proof of Proposition 3). -/
theorem sInf_icpotLagrangian_nonneg_eq_icpotDualObj {C : Matrix ι κ ℝ} {c_s : ι → ℝ}
    {c_t : κ → ℝ} (μ : ι → ℝ) (ν : κ → ℝ) {f : ι → ℝ} {g : κ → ℝ}
    (hfg : IsICPOTDualFeasible C c_s c_t f g) :
    sInf ((fun q : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦
      icpotLagrangian C c_s c_t μ ν q.1 q.2.1 q.2.2 f g) ''
        {q | (∀ i j, 0 ≤ q.1 i j) ∧ (∀ i, 0 ≤ q.2.1 i) ∧ (∀ j, 0 ≤ q.2.2 j)}) =
      icpotDualObj μ ν f g :=
  IsLeast.csInf_eq
    ⟨⟨(0, 0, 0), ⟨fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
      icpotLagrangian_zero C c_s c_t μ ν f g⟩,
      fun _ ⟨⟨_, _, _⟩, ⟨hP, hu, hv⟩, hEq⟩ ↦
        hEq ▸ icpotDualObj_le_icpotLagrangian_of_isICPOTDualFeasible hfg hP hu hv⟩

/-- For any slack-feasible triplet `(P, u, v)`, the IC-POT Lagrangian coincides with the primal
slack objective `icpotSlackObj C c_s c_t P u v`. -/
theorem icpotLagrangian_eq_icpotSlackObj_of_isICPOTSlackFeasible
    {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ)
    (h : IsICPOTSlackFeasible μ ν P u v) :
    icpotLagrangian C c_s c_t μ ν P u v f g = icpotSlackObj C c_s c_t P u v := by
  rw [icpotLagrangian_def, icpotSlackObj_def]
  have hf : (∑ i, f i * (μ i - (∑ j, P i j) - u i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [show μ i - (∑ j, P i j) - u i = 0 by linarith [h.row_eq i], mul_zero]
  have hg : (∑ j, g j * (ν j - (∑ i, P i j) - v j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [show ν j - (∑ i, P i j) - v j = 0 by linarith [h.col_eq j], mul_zero]
  linarith

/-- Exact primal-dual duality gap decomposition for any slack-feasible triplet `(P, u, v)` and any
potentials `(f, g)`. -/
theorem icpotSlackObj_sub_icpotDualObj_eq {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (f : ι → ℝ) (g : κ → ℝ) (h : IsICPOTSlackFeasible μ ν P u v) :
    icpotSlackObj C c_s c_t P u v - icpotDualObj μ ν f g =
      (∑ i, ∑ j, (C i j - f i - g j) * P i j) +
        (∑ i, (c_s i - f i) * u i) + (∑ j, (c_t j - g j) * v j) := by
  linarith [icpotLagrangian_eq_icpotSlackObj_of_isICPOTSlackFeasible C c_s c_t f g h,
    icpotLagrangian_eq_rearranged C c_s c_t μ ν P u v f g]

/-- **Weak LP Duality for IC-POT**: for any slack-feasible `(P, u, v)` and dual-feasible `(f, g)`,
the dual objective is bounded above by the primal slack objective. -/
theorem icpot_weak_duality {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u f : ι → ℝ} {v g : κ → ℝ}
    (hP : IsICPOTSlackFeasible μ ν P u v) (hfg : IsICPOTDualFeasible C c_s c_t f g) :
    icpotDualObj μ ν f g ≤ icpotSlackObj C c_s c_t P u v := by
  rw [← icpotLagrangian_eq_icpotSlackObj_of_isICPOTSlackFeasible C c_s c_t f g hP]
  exact icpotDualObj_le_icpotLagrangian_of_isICPOTDualFeasible hfg
    hP.plan_nonneg hP.sourceSlack_nonneg hP.targetSlack_nonneg

/-! #### Standard-form LP encoding for Strong Duality -/

private noncomputable def icpotLPMatrix : Matrix (ι ⊕ κ) ((ι × κ) ⊕ (ι ⊕ κ)) ℝ :=
  let _ := Classical.decEq ι; let _ := Classical.decEq κ
  Matrix.of fun r col ↦ match r, col with
    | .inl i, .inl (i', _) => if i = i' then 1 else 0
    | .inl i, .inr (.inl i') => if i = i' then 1 else 0
    | .inl _, .inr (.inr _) => 0
    | .inr j, .inl (_, j') => if j = j' then 1 else 0
    | .inr _, .inr (.inl _) => 0
    | .inr j, .inr (.inr j') => if j = j' then 1 else 0

private def icpotLPRhs (μ : ι → ℝ) (ν : κ → ℝ) : ι ⊕ κ → ℝ := Sum.elim μ ν

private def icpotLPCost (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) :
    (ι × κ) ⊕ (ι ⊕ κ) → ℝ := Sum.elim (fun p ↦ C p.1 p.2) (Sum.elim c_s c_t)

private def toICPOTPrimalVec (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    (ι × κ) ⊕ (ι ⊕ κ) → ℝ := Sum.elim (fun p ↦ P p.1 p.2) (Sum.elim u v)

private lemma icpotLPMatrix_mulVec_inl (x : (ι × κ) ⊕ (ι ⊕ κ) → ℝ) (i : ι) :
    (icpotLPMatrix *ᵥ x) (.inl i) = (∑ j : κ, x (.inl (i, j))) + x (.inr (.inl i)) := by
  classical
  simp only [icpotLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, add_zero]
  have h1 : ∀ i' : ι, (∑ j : κ, if i = i' then x (.inl (i', j)) else 0) =
      if i = i' then ∑ j : κ, x (.inl (i', j)) else 0 := fun i' ↦ by split_ifs <;> simp
  simp [h1]

private lemma icpotLPMatrix_mulVec_inr (x : (ι × κ) ⊕ (ι ⊕ κ) → ℝ) (j : κ) :
    (icpotLPMatrix *ᵥ x) (.inr j) = (∑ i : ι, x (.inl (i, j))) + x (.inr (.inr j)) := by
  classical
  simp only [icpotLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type_right, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add]
  have h1 : ∀ j' : κ, (∑ i : ι, if j = j' then x (.inl (i, j')) else 0) =
      if j = j' then ∑ i : ι, x (.inl (i, j')) else 0 := fun j' ↦ by split_ifs <;> simp
  simp [h1]

private lemma isPrimalFeasible_icpotLPMatrix_iff (μ : ι → ℝ) (ν : κ → ℝ)
    (x : (ι × κ) ⊕ (ι ⊕ κ) → ℝ) :
    LinearProgramming.IsPrimalFeasible icpotLPMatrix (icpotLPRhs μ ν) x ↔
      IsICPOTSlackFeasible μ ν (Matrix.of fun i j ↦ x (.inl (i, j)))
        (fun i ↦ x (.inr (.inl i))) (fun j ↦ x (.inr (.inr j))) := by
  rw [LinearProgramming.isPrimalFeasible_iff, isICPOTSlackFeasible_iff]
  constructor
  · rintro ⟨hAx, hx0⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ hx0 (.inl (i, j)),
      fun i ↦ hx0 (.inr (.inl i)), fun j ↦ hx0 (.inr (.inr j))⟩
    · have hi := congrFun hAx (.inl i); rwa [icpotLPMatrix_mulVec_inl] at hi
    · have hj := congrFun hAx (.inr j); rwa [icpotLPMatrix_mulVec_inr] at hj
  · rintro ⟨hrow, hcol, hP, hu, hv⟩
    refine ⟨funext fun r ↦ ?_, fun c ↦ ?_⟩
    · rcases r with i | j
      · rw [icpotLPMatrix_mulVec_inl]; exact hrow i
      · rw [icpotLPMatrix_mulVec_inr]; exact hcol j
    · rcases c with ⟨i, j⟩ | (i | j)
      · exact hP i j
      · exact hu i
      · exact hv j

private lemma icpotLPCost_dotProduct (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (x : (ι × κ) ⊕ (ι ⊕ κ) → ℝ) :
    icpotLPCost C c_s c_t ⬝ᵥ x =
      icpotSlackObj C c_s c_t (Matrix.of fun i j ↦ x (.inl (i, j)))
        (fun i ↦ x (.inr (.inl i))) (fun j ↦ x (.inr (.inr j))) := by
  simp only [icpotLPCost, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
    Sum.elim_inr, icpotSlackObj_def, Matrix.of_apply]; ring

private lemma isDualFeasible_icpotLPMatrix_iff (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (y : ι ⊕ κ → ℝ) :
    LinearProgramming.IsDualFeasible icpotLPMatrix (icpotLPCost C c_s c_t) y ↔
      IsICPOTDualFeasible C c_s c_t (fun i ↦ y (.inl i)) (fun j ↦ y (.inr j)) := by
  classical
  rw [LinearProgramming.isDualFeasible_iff, isICPOTDualFeasible_iff]
  constructor
  · intro hy
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [icpotLPMatrix, icpotLPCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        hy (.inl (i, j))
    · simpa [icpotLPMatrix, icpotLPCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        hy (.inr (.inl i))
    · simpa [icpotLPMatrix, icpotLPCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        hy (.inr (.inr j))
  · rintro ⟨hC, hs, ht⟩ (⟨i, j⟩ | (i | j)) <;>
      simpa [icpotLPMatrix, icpotLPCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        (by first | exact hC i j | exact hs i | exact ht j)

private lemma icpotLPRhs_dotProduct (μ : ι → ℝ) (ν : κ → ℝ) (y : ι ⊕ κ → ℝ) :
    icpotLPRhs μ ν ⬝ᵥ y = icpotDualObj μ ν (fun i ↦ y (.inl i)) (fun j ↦ y (.inr j)) := by
  simp only [icpotLPRhs, icpotDualObj_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Strong LP Duality for IC-POT (dual feasible attainment)**: every primal optimal triplet
`(P, u, v)` admits a dual-feasible pair `(f, g)` attaining equal objective value. -/
theorem exists_isICPOTDualFeasible_eq_of_isICPOTSlackOptimal
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hP : IsICPOTSlackOptimal C c_s c_t μ ν P u v) :
    ∃ f g, IsICPOTDualFeasible C c_s c_t f g ∧
      icpotSlackObj C c_s c_t P u v = icpotDualObj μ ν f g := by
  rw [isICPOTSlackOptimal_iff] at hP
  have hLP :
      LinearProgramming.IsPrimalOptimal icpotLPMatrix (icpotLPRhs μ ν)
        (icpotLPCost C c_s c_t) (toICPOTPrimalVec P u v) := by
    refine ⟨(isPrimalFeasible_icpotLPMatrix_iff μ ν (toICPOTPrimalVec P u v)).mpr hP.1,
      fun x' hx' ↦ ?_⟩
    rw [icpotLPCost_dotProduct, icpotLPCost_dotProduct]
    exact hP.2 _ _ _ ((isPrimalFeasible_icpotLPMatrix_iff μ ν x').mp hx')
  obtain ⟨y, hy, hEq⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hLP
  rw [icpotLPRhs_dotProduct, icpotLPCost_dotProduct] at hEq
  exact ⟨fun i ↦ y (.inl i), fun j ↦ y (.inr j),
    (isDualFeasible_icpotLPMatrix_iff C c_s c_t y).mp hy, hEq.symm⟩

/-- **Strong LP Duality for IC-POT (dual optimal attainment)**: every primal optimal triplet
`(P, u, v)` admits a dual-optimal pair `(f, g)` attaining equal objective value. -/
theorem exists_isICPOTDualOptimal_of_isICPOTSlackOptimal
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hP : IsICPOTSlackOptimal C c_s c_t μ ν P u v) :
    ∃ f g, IsICPOTDualOptimal C c_s c_t μ ν f g ∧
      icpotSlackObj C c_s c_t P u v = icpotDualObj μ ν f g := by
  obtain ⟨f, g, hfg, hEq⟩ := exists_isICPOTDualFeasible_eq_of_isICPOTSlackOptimal hP
  have hfeas : IsICPOTSlackFeasible μ ν P u v := ((isICPOTSlackOptimal_iff _ _ _ _ _ _ _ _).mp hP).1
  refine ⟨f, g, ⟨hfg, fun f' g' hfg' ↦ ?_⟩, hEq⟩
  exact (icpot_weak_duality hfeas hfg').trans_eq hEq

/-- For any primal-optimal triplet `(P, u, v)` and any dual-optimal pair `(f, g)`, the primal and
dual objective values are equal. -/
theorem icpotSlackObj_eq_icpotDualObj_of_optimal
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u f : ι → ℝ} {v g : κ → ℝ}
    (hP : IsICPOTSlackOptimal C c_s c_t μ ν P u v)
    (hfg : IsICPOTDualOptimal C c_s c_t μ ν f g) :
    icpotSlackObj C c_s c_t P u v = icpotDualObj μ ν f g := by
  obtain ⟨f₀, g₀, hfg₀, hEq⟩ := exists_isICPOTDualFeasible_eq_of_isICPOTSlackOptimal hP
  have hfeas : IsICPOTSlackFeasible μ ν P u v := ((isICPOTSlackOptimal_iff _ _ _ _ _ _ _ _).mp hP).1
  exact le_antisymm (hEq.trans_le (hfg.2 f₀ g₀ hfg₀)) (icpot_weak_duality hfeas hfg.1)

/-- For nonnegative marginals `μ` and `ν`, both the IC-POT slack primal and dual problems attain
optimality with equal objective values. -/
theorem exists_isICPOTSlackOptimal_and_isICPOTDualOptimal
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    ∃ P u v f g,
      IsICPOTSlackOptimal C c_s c_t μ ν P u v ∧
        IsICPOTDualOptimal C c_s c_t μ ν f g ∧
        icpotSlackObj C c_s c_t P u v = icpotDualObj μ ν f g := by
  obtain ⟨P, u, v, hP⟩ := exists_isICPOTSlackOptimal C c_s c_t hμ hν
  obtain ⟨f, g, hfg, hEq⟩ := exists_isICPOTDualOptimal_of_isICPOTSlackOptimal hP
  exact ⟨P, u, v, f, g, hP, hfg, hEq⟩

/-- For nonnegative marginals `μ` and `ν`, the primal optimal value `icpotSlackOptValue` equals the
dual optimal value `icpotDualOptValue`. -/
theorem icpotSlackOptValue_eq_icpotDualOptValue
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    icpotSlackOptValue C c_s c_t μ ν = icpotDualOptValue C c_s c_t μ ν := by
  obtain ⟨P, u, v, f, g, hP, hfg, hEq⟩ :=
    exists_isICPOTSlackOptimal_and_isICPOTDualOptimal C c_s c_t hμ hν
  rw [← hP.icpotSlackObj_eq_optValue, ← hfg.icpotDualObj_eq_optValue, hEq]

/-! ### Proposition 4: Complementary Slackness -/

/-- **IC-POT Complementary Slackness Characterization**: for slack-feasible `(P, u, v)` and
dual-feasible `(f, g)`, the primal and dual objectives are equal if and only if all pairwise and
unmatched complementarity products vanish. -/
theorem icpot_complementary_slackness_iff
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u f : ι → ℝ} {v g : κ → ℝ}
    (hP : IsICPOTSlackFeasible μ ν P u v) (hfg : IsICPOTDualFeasible C c_s c_t f g) :
    icpotSlackObj C c_s c_t P u v = icpotDualObj μ ν f g ↔
      (∀ i j, (C i j - f i - g j) * P i j = 0) ∧
        (∀ i, (c_s i - f i) * u i = 0) ∧
        (∀ j, (c_t j - g j) * v j = 0) := by
  have h1 : 0 ≤ ∑ i, ∑ j, (C i j - f i - g j) * P i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hfg.cost_sub_nonneg i j) (hP.plan_nonneg i j)
  have h2 : 0 ≤ ∑ i, (c_s i - f i) * u i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hfg.sourceCost_sub_nonneg i) (hP.sourceSlack_nonneg i)
  have h3 : 0 ≤ ∑ j, (c_t j - g j) * v j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hfg.targetCost_sub_nonneg j) (hP.targetSlack_nonneg j)
  rw [← sub_eq_zero, icpotSlackObj_sub_icpotDualObj_eq C c_s c_t f g hP,
    add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3,
    add_eq_zero_iff_of_nonneg h1 h2,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hfg.cost_sub_nonneg i j) (hP.plan_nonneg i j),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hfg.sourceCost_sub_nonneg i) (hP.sourceSlack_nonneg i),
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hfg.targetCost_sub_nonneg j) (hP.targetSlack_nonneg j)]
  simp only [Finset.mem_univ, forall_true_left, and_assoc]
  refine and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (hfg.cost_sub_nonneg i j) (hP.plan_nonneg i j)]
  simp

/-- For any primal-optimal `(P, u, v)` and dual-optimal `(f, g)`, the product complementarity
equations `(C i j - f i - g j) * P i j = 0`, `(c_s i - f i) * u i = 0`, and
`(c_t j - g j) * v j = 0` hold everywhere (Appendix D, proof of Proposition 4). -/
theorem mul_eq_zero_of_primal_dual_optimal
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u f : ι → ℝ} {v g : κ → ℝ}
    (hP : IsICPOTSlackOptimal C c_s c_t μ ν P u v)
    (hfg : IsICPOTDualOptimal C c_s c_t μ ν f g) :
    (∀ i j, (C i j - f i - g j) * P i j = 0) ∧
      (∀ i, (c_s i - f i) * u i = 0) ∧
      (∀ j, (c_t j - g j) * v j = 0) :=
  (icpot_complementary_slackness_iff ((isICPOTSlackOptimal_iff _ _ _ _ _ _ _ _).mp hP).1 hfg.1).mp
    (icpotSlackObj_eq_icpotDualObj_of_optimal hP hfg)

/-- **Complementary Slackness on Active Transport Edges** (Proposition 4): if `(P, u, v)` and
`(f, g)` are primal-dual optimal and `0 < P i j`, then `f i + g j = C i j`. -/
theorem add_eq_cost_of_pos_of_primal_dual_optimal
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u f : ι → ℝ} {v g : κ → ℝ} {i : ι} {j : κ}
    (hP : IsICPOTSlackOptimal C c_s c_t μ ν P u v)
    (hfg : IsICPOTDualOptimal C c_s c_t μ ν f g) (hpos : 0 < P i j) :
    f i + g j = C i j := by
  rcases mul_eq_zero.mp ((mul_eq_zero_of_primal_dual_optimal hP hfg).1 i j) with hsub | hzero
  · linarith
  · exact False.elim (hpos.ne' hzero)

/-- **Complementary Slackness on Unmatched Source Mass** (Proposition 4): if `(P, u, v)` and
`(f, g)` are primal-dual optimal and `0 < u i`, then `f i = c_s i`. -/
theorem eq_sourceCost_of_pos_of_primal_dual_optimal
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u f : ι → ℝ} {v g : κ → ℝ} {i : ι}
    (hP : IsICPOTSlackOptimal C c_s c_t μ ν P u v)
    (hfg : IsICPOTDualOptimal C c_s c_t μ ν f g) (hpos : 0 < u i) :
    f i = c_s i := by
  rcases mul_eq_zero.mp ((mul_eq_zero_of_primal_dual_optimal hP hfg).2.1 i) with hsub | hzero
  · linarith
  · exact False.elim (hpos.ne' hzero)

/-- **Complementary Slackness on Unmatched Target Mass** (Proposition 4): if `(P, u, v)` and
`(f, g)` are primal-dual optimal and `0 < v j`, then `g j = c_t j`. -/
theorem eq_targetCost_of_pos_of_primal_dual_optimal
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u f : ι → ℝ} {v g : κ → ℝ} {j : κ}
    (hP : IsICPOTSlackOptimal C c_s c_t μ ν P u v)
    (hfg : IsICPOTDualOptimal C c_s c_t μ ν f g) (hpos : 0 < v j) :
    g j = c_t j := by
  rcases mul_eq_zero.mp ((mul_eq_zero_of_primal_dual_optimal hP hfg).2.2 j) with hsub | hzero
  · linarith
  · exact False.elim (hpos.ne' hzero)

/-- **Proposition 4 (Complementary Slackness)**: for any primal-optimal
`(P, u, v)` and dual-optimal `(f, g)`, active transport edges saturate `f i + g j = C i j` and
rejected source/target mass saturates the side-specific caps `f i = c_s i` and `g j = c_t j`. -/
theorem icpot_complementary_slackness
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u f : ι → ℝ} {v g : κ → ℝ}
    (hP : IsICPOTSlackOptimal C c_s c_t μ ν P u v)
    (hfg : IsICPOTDualOptimal C c_s c_t μ ν f g) :
    (∀ i j, 0 < P i j → f i + g j = C i j) ∧
      (∀ i, 0 < u i → f i = c_s i) ∧
      (∀ j, 0 < v j → g j = c_t j) :=
  ⟨fun _ _ ↦ add_eq_cost_of_pos_of_primal_dual_optimal hP hfg,
    fun _ ↦ eq_sourceCost_of_pos_of_primal_dual_optimal hP hfg,
    fun _ ↦ eq_targetCost_of_pos_of_primal_dual_optimal hP hfg⟩

end DualAndComplementarySlackness

/-! ### Proposition 5: Admissible Support and Local Edge Removal -/

section AdmissibleSupport

variable {ι κ : Type*}

/-- Transport plan obtained from `P` by zeroing out the single entry `(i₀, j₀)` (Appendix D,
proof of Proposition 5). -/
noncomputable def dropEdgePlan (P : Matrix ι κ ℝ) (i₀ : ι) (j₀ : κ) : Matrix ι κ ℝ :=
  by classical exact Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 0 else P i j

/-- Definitional unfolding lemma for `dropEdgePlan`. -/
theorem dropEdgePlan_def (P : Matrix ι κ ℝ) (i₀ : ι) (j₀ : κ) :
    dropEdgePlan P i₀ j₀ =
      by classical exact Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 0 else P i j := by rfl

/-- Entrywise evaluation of `dropEdgePlan`. -/
@[simp, grind =]
theorem dropEdgePlan_apply (P : Matrix ι κ ℝ) (i₀ : ι) (j₀ : κ) (i : ι) (j : κ) :
    dropEdgePlan P i₀ j₀ i j =
      by classical exact if i = i₀ ∧ j = j₀ then 0 else P i j := by rfl

/-- The dropped entry `(i₀, j₀)` vanishes in `dropEdgePlan P i₀ j₀`. -/
theorem dropEdgePlan_apply_self (P : Matrix ι κ ℝ) (i₀ : ι) (j₀ : κ) :
    dropEdgePlan P i₀ j₀ i₀ j₀ = 0 := by simp [dropEdgePlan_apply]

/-- Source slack vector obtained from `u` by redirecting the removed edge mass `P i₀ j₀` into
coordinate `i₀` (`u' i₀ = u i₀ + P i₀ j₀`). -/
noncomputable def dropEdgeSourceSlack (P : Matrix ι κ ℝ) (u : ι → ℝ) (i₀ : ι) (j₀ : κ) :
    ι → ℝ :=
  by classical exact fun i ↦ if i = i₀ then u i + P i₀ j₀ else u i

/-- Definitional unfolding lemma for `dropEdgeSourceSlack`. -/
theorem dropEdgeSourceSlack_def (P : Matrix ι κ ℝ) (u : ι → ℝ) (i₀ : ι) (j₀ : κ) :
    dropEdgeSourceSlack P u i₀ j₀ =
      by classical exact fun i ↦ if i = i₀ then u i + P i₀ j₀ else u i := by rfl

/-- Coordinatewise evaluation of `dropEdgeSourceSlack`. -/
@[simp, grind =]
theorem dropEdgeSourceSlack_apply (P : Matrix ι κ ℝ) (u : ι → ℝ) (i₀ : ι) (j₀ : κ) (i : ι) :
    dropEdgeSourceSlack P u i₀ j₀ i =
      by classical exact if i = i₀ then u i + P i₀ j₀ else u i := by rfl

/-- Target slack vector obtained from `v` by redirecting the removed edge mass `P i₀ j₀` into
coordinate `j₀` (`v' j₀ = v j₀ + P i₀ j₀`). -/
noncomputable def dropEdgeTargetSlack (P : Matrix ι κ ℝ) (v : κ → ℝ) (i₀ : ι) (j₀ : κ) :
    κ → ℝ :=
  by classical exact fun j ↦ if j = j₀ then v j + P i₀ j₀ else v j

/-- Definitional unfolding lemma for `dropEdgeTargetSlack`. -/
theorem dropEdgeTargetSlack_def (P : Matrix ι κ ℝ) (v : κ → ℝ) (i₀ : ι) (j₀ : κ) :
    dropEdgeTargetSlack P v i₀ j₀ =
      by classical exact fun j ↦ if j = j₀ then v j + P i₀ j₀ else v j := by rfl

/-- Coordinatewise evaluation of `dropEdgeTargetSlack`. -/
@[simp, grind =]
theorem dropEdgeTargetSlack_apply (P : Matrix ι κ ℝ) (v : κ → ℝ) (i₀ : ι) (j₀ : κ) (j : κ) :
    dropEdgeTargetSlack P v i₀ j₀ j =
      by classical exact if j = j₀ then v j + P i₀ j₀ else v j := by rfl

private lemma dropEdgePlan_add_ite (P : Matrix ι κ ℝ) (i₀ : ι) (j₀ : κ) (i : ι) (j : κ) :
    dropEdgePlan P i₀ j₀ i j +
      (by classical exact if i = i₀ then if j = j₀ then P i₀ j₀ else 0 else 0) = P i j := by
  classical
  simp only [dropEdgePlan_apply]
  by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj]

variable [Fintype ι] [Fintype κ]

/-- Removing edge `(i₀, j₀)` and redirecting its mass `P i₀ j₀` into `u i₀` and `v j₀` preserves
IC-POT slack feasibility (Appendix D, proof of Proposition 5). -/
theorem isICPOTSlackFeasible_dropEdge {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (h : IsICPOTSlackFeasible μ ν P u v) (i₀ : ι) (j₀ : κ) :
    IsICPOTSlackFeasible μ ν (dropEdgePlan P i₀ j₀) (dropEdgeSourceSlack P u i₀ j₀)
      (dropEdgeTargetSlack P v i₀ j₀) := by
  classical
  rw [isICPOTSlackFeasible_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hrow : (∑ j : κ, dropEdgePlan P i₀ j₀ i j) + (if i = i₀ then P i₀ j₀ else 0) =
        ∑ j : κ, P i j := by
      conv_rhs => arg 2; ext j; rw [← dropEdgePlan_add_ite P i₀ j₀ i j]
      rw [Finset.sum_add_distrib]; congr 1; by_cases hi : i = i₀ <;> simp [hi]
    have hu : dropEdgeSourceSlack P u i₀ j₀ i = u i + if i = i₀ then P i₀ j₀ else 0 := by
      simp only [dropEdgeSourceSlack_apply]; split_ifs <;> ring
    linarith [h.row_eq i]
  · have hcol : (∑ i : ι, dropEdgePlan P i₀ j₀ i j) + (if j = j₀ then P i₀ j₀ else 0) =
        ∑ i : ι, P i j := by
      conv_rhs => arg 2; ext i; rw [← dropEdgePlan_add_ite P i₀ j₀ i j]
      rw [Finset.sum_add_distrib]; congr 1; by_cases hj : j = j₀ <;> simp [hj]
    have hv : dropEdgeTargetSlack P v i₀ j₀ j = v j + if j = j₀ then P i₀ j₀ else 0 := by
      simp only [dropEdgeTargetSlack_apply]; split_ifs <;> ring
    linarith [h.col_eq j]
  · simp only [dropEdgePlan_apply]; split_ifs; exacts [le_rfl, h.plan_nonneg i j]
  · simp only [dropEdgeSourceSlack_apply]
    split_ifs; exacts [add_nonneg (h.sourceSlack_nonneg i) (h.plan_nonneg i₀ j₀),
      h.sourceSlack_nonneg i]
  · simp only [dropEdgeTargetSlack_apply]
    split_ifs; exacts [add_nonneg (h.targetSlack_nonneg j) (h.plan_nonneg i₀ j₀),
      h.targetSlack_nonneg j]

/-- Exact objective variation under local edge removal (Appendix D, proof of Proposition 5):
`Δ = P i₀ j₀ * (c_s i₀ + c_t j₀ - C i₀ j₀)`. -/
theorem icpotSlackObj_dropEdge_sub (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (i₀ : ι) (j₀ : κ) :
    icpotSlackObj C c_s c_t (dropEdgePlan P i₀ j₀) (dropEdgeSourceSlack P u i₀ j₀)
      (dropEdgeTargetSlack P v i₀ j₀) - icpotSlackObj C c_s c_t P u v =
      P i₀ j₀ * (c_s i₀ + c_t j₀ - C i₀ j₀) := by
  classical
  rw [icpotSlackObj_def, icpotSlackObj_def]
  have hP : (∑ i, ∑ j, C i j * dropEdgePlan P i₀ j₀ i j) + C i₀ j₀ * P i₀ j₀ =
      ∑ i, ∑ j, C i j * P i j := by
    have h1 : ∀ i j, C i j * P i j = C i j * dropEdgePlan P i₀ j₀ i j +
        if i = i₀ then if j = j₀ then C i₀ j₀ * P i₀ j₀ else 0 else 0 := fun i j ↦ by
      simp only [dropEdgePlan_apply]
      by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj]
    conv_rhs => arg 2; ext i; arg 2; ext j; rw [h1 i j]
    simp only [Finset.sum_add_distrib]; congr 1
    have h2 : ∀ i : ι,
        (∑ j : κ, if i = i₀ then if j = j₀ then C i₀ j₀ * P i₀ j₀ else 0 else 0) =
          if i = i₀ then C i₀ j₀ * P i₀ j₀ else 0 := fun i ↦ by by_cases hi : i = i₀ <;> simp [hi]
    simp [h2]
  have hu : (∑ i, c_s i * dropEdgeSourceSlack P u i₀ j₀ i) =
      (∑ i, c_s i * u i) + c_s i₀ * P i₀ j₀ := by
    have hdiff : ∀ i : ι, c_s i * dropEdgeSourceSlack P u i₀ j₀ i =
        c_s i * u i + if i = i₀ then c_s i₀ * P i₀ j₀ else 0 := fun i ↦ by
      simp only [dropEdgeSourceSlack_apply]; split_ifs with hi <;> [subst hi; skip] <;> ring
    simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hv : (∑ j, c_t j * dropEdgeTargetSlack P v i₀ j₀ j) =
      (∑ j, c_t j * v j) + c_t j₀ * P i₀ j₀ := by
    have hdiff : ∀ j : κ, c_t j * dropEdgeTargetSlack P v i₀ j₀ j =
        c_t j * v j + if j = j₀ then c_t j₀ * P i₀ j₀ else 0 := fun j ↦ by
      simp only [dropEdgeTargetSlack_apply]; split_ifs with hj <;> [subst hj; skip] <;> ring
    simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linarith

/-- **Proposition 5, Part 1 (Dominated Edges Have Zero Mass)**: if
`c_s i + c_t j < C i j`, then every optimal solution `(P, u, v)` of the IC-POT slack problem
satisfies `P i j = 0`. -/
theorem apply_eq_zero_of_isICPOTSlackOptimal_of_gt
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {i : ι} {j : κ}
    (hP : IsICPOTSlackOptimal C c_s c_t μ ν P u v) (h : c_s i + c_t j < C i j) : P i j = 0 := by
  rw [isICPOTSlackOptimal_iff] at hP
  have hle := hP.2 _ _ _ (isICPOTSlackFeasible_dropEdge hP.1 i j)
  have hdiff := icpotSlackObj_dropEdge_sub C c_s c_t P u v i j
  have hP0 : 0 ≤ P i j := hP.1.plan_nonneg i j
  nlinarith

/-- **Proposition 5, Part 2 (Boundary Edge Removal Preserves Optimality)**: if `(P, u, v)` is
optimal for the IC-POT slack problem and `C i j = c_s i + c_t j`, then dropping edge `(i, j)`
yields an optimal solution with zero mass on `(i, j)`. -/
theorem isICPOTSlackOptimal_dropEdge_of_eq
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {i : ι} {j : κ}
    (hP : IsICPOTSlackOptimal C c_s c_t μ ν P u v) (h : C i j = c_s i + c_t j) :
    IsICPOTSlackOptimal C c_s c_t μ ν (dropEdgePlan P i j) (dropEdgeSourceSlack P u i j)
      (dropEdgeTargetSlack P v i j) ∧ dropEdgePlan P i j i j = 0 := by
  rw [isICPOTSlackOptimal_iff] at hP ⊢
  have hdiff := icpotSlackObj_dropEdge_sub C c_s c_t P u v i j
  have hobj : icpotSlackObj C c_s c_t (dropEdgePlan P i j) (dropEdgeSourceSlack P u i j)
      (dropEdgeTargetSlack P v i j) = icpotSlackObj C c_s c_t P u v := by
    linarith [show P i j * (c_s i + c_t j - C i j) = 0 by rw [h, sub_self, mul_zero]]
  refine ⟨⟨isICPOTSlackFeasible_dropEdge hP.1 i j, fun P' u' v' hfeas' ↦
    hobj.le.trans (hP.2 P' u' v' hfeas')⟩, dropEdgePlan_apply_self P i j⟩

/-- **Proposition 5, Part 2 (Existence of Optimal Solution Zeroing a Boundary Edge)**: for
nonnegative marginals `μ` and `ν`, if `C i j = c_s i + c_t j`, there exists an optimal IC-POT
slack solution `(P, u, v)` with `P i j = 0`. -/
theorem exists_isICPOTSlackOptimal_apply_eq_zero_of_eq
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    {i : ι} {j : κ} (hμ : ∀ i', 0 ≤ μ i') (hν : ∀ j', 0 ≤ ν j') (h : C i j = c_s i + c_t j) :
    ∃ P u v, IsICPOTSlackOptimal C c_s c_t μ ν P u v ∧ P i j = 0 := by
  obtain ⟨P₀, u₀, v₀, hP₀⟩ := exists_isICPOTSlackOptimal C c_s c_t hμ hν
  exact ⟨dropEdgePlan P₀ i j, dropEdgeSourceSlack P₀ u₀ i j, dropEdgeTargetSlack P₀ v₀ i j,
    isICPOTSlackOptimal_dropEdge_of_eq hP₀ h⟩

end AdmissibleSupport

end Papers.arxiv_2605_20030
