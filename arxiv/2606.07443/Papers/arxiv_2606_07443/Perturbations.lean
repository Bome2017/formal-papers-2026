module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Ghazi, Jawad Nasser, Flavio Calmon,
   and Ibrahim Issa, "Sort, Partition, Randomize: Optimal Binary Hypothesis Testing under Local
   Differential Privacy", arXiv:2606.07443 (v1), https://arxiv.org/abs/2606.07443v1. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2606_07443.Defs
public import Papers.arxiv_2606_07443.Reduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Staircase Obstructions and Non-Extremality Perturbations

This module identifies the local staircase configurations (zigzag and $3$-cycle) that obstruct
likelihood-ratio contiguity of high sets, proves that any non-LR-contiguous active staircase column
forces one of these two configurations on the witnessing triple, establishes a general first-order
perturbation criterion for staircase $\varepsilon$-LDP channels, and constructs explicit midpoint
decompositions in the joint range showing that channels containing a zigzag or $3$-cycle cannot
induce extreme points:

1. **Zigzag and $3$-cycle obstructions**:
   `Papers.arxiv_2606_07443.HasZigzag` (with `Papers.arxiv_2606_07443.hasZigzag_def`,
   `Papers.arxiv_2606_07443.hasZigzag_iff`,
   `Papers.arxiv_2606_07443.not_subset_highSet_of_zigzag_cols`, and
   `Papers.arxiv_2606_07443.HasZigzag.exists_not_subset_highSet`) and
   `Papers.arxiv_2606_07443.HasThreeCycle` (with `Papers.arxiv_2606_07443.hasThreeCycle_def`,
   `Papers.arxiv_2606_07443.hasThreeCycle_iff`,
   `Papers.arxiv_2606_07443.not_subset_highSet_of_threeCycle_cols`, and
   `Papers.arxiv_2606_07443.HasThreeCycle.exists_not_subset_highSet`).
2. **Combinatorial forcing of obstructions**:
   `Papers.arxiv_2606_07443.any_101_triple_forces_zigzag_or_3_cycle` and
   `Papers.arxiv_2606_07443.not_isLRContiguous_highSet_forces_zigzag_or_3_cycle`.
3. **Perturbation criterion and non-extremality in the joint range**:
   `Papers.arxiv_2606_07443.perturbation_criterion_staircase`,
   `Papers.arxiv_2606_07443.midpoint_eq_not_extreme`,
   `Papers.arxiv_2606_07443.zigzag_implies_non_extremality`,
   `Papers.arxiv_2606_07443.HasZigzag.not_mem_extremePoints_jointRange`,
   `Papers.arxiv_2606_07443.three_cycle_implies_non_extremality`, and
   `Papers.arxiv_2606_07443.HasThreeCycle.not_mem_extremePoints_jointRange`.

## Main declarations

- `Papers.arxiv_2606_07443.HasZigzag`, `Papers.arxiv_2606_07443.HasThreeCycle`:
  local $(101)/(010)$ zigzag and $(101)/(110)/(011)$ $3$-cycle staircase configurations and
  pairwise non-nestedness of their high sets.
- `Papers.arxiv_2606_07443.any_101_triple_forces_zigzag_or_3_cycle`,
  `Papers.arxiv_2606_07443.not_isLRContiguous_highSet_forces_zigzag_or_3_cycle`:
  row-stochastic weight-sum dichotomy showing any $(101)$ triple forces either a zigzag or a
  $3$-cycle.
- `Papers.arxiv_2606_07443.perturbation_criterion_staircase`:
  feasibility of small perturbations $Q + \gamma D \in \mathcal{Q}_{\varepsilon, m}$ for staircase
  channels under zero row sums and high-to-low perturbation inequalities.
- `Papers.arxiv_2606_07443.midpoint_eq_not_extreme`,
  `Papers.arxiv_2606_07443.zigzag_implies_non_extremality`,
  `Papers.arxiv_2606_07443.three_cycle_implies_non_extremality`:
  midpoint decompositions of $(Q^\top p, Q^\top q)$ in $\mathcal{R}_m(p, q)$ under strict extended
  likelihood-ratio ordering, ruling out extremality in the presence of a zigzag or $3$-cycle.

## Source correspondence

From `arXiv:2606.07443v1`
(`appendix/A_extreme_refinements/A0_overview.tex`,
`appendix/A_extreme_refinements/perturbation_zigzag_proof.tex`, and
`appendix/A_extreme_refinements/perturbation_3_cycle_proof.tex`),
proved under standard Lean axioms:
- Appendix A, Section `\label{sec:staircase-obstructions}` (Zigzag and $3$-Cycle definitions):
  `HasZigzag`, `HasThreeCycle`.
- Appendix A, Lemma `\label{lemma:any-101-triple-forces-zigzag-or-3-cycle}`:
  `any_101_triple_forces_zigzag_or_3_cycle`,
  `not_isLRContiguous_highSet_forces_zigzag_or_3_cycle`.
- Appendix A, Section `\label{sec:perturbation-lemmas}`,
  Lemma `\label{lemma:perturbation-criterion-staircase}`:
  `perturbation_criterion_staircase`.
- Appendix A, Lemma `\label{lemma:zigzag-implies-non-extremality}`:
  `zigzag_implies_non_extremality`, `HasZigzag.not_mem_extremePoints_jointRange`.
- Appendix A, Lemma `\label{lemma:3-cycle-implies-non-extremality-in-joint-range}`:
  `three_cycle_implies_non_extremality`, `HasThreeCycle.not_mem_extremePoints_jointRange`.

## Implementation notes

- In `perturbation_zigzag_proof.tex` and `perturbation_3_cycle_proof.tex`, the proofs write
  $r_i := p_i / q_i$ on rows $a < b < c$ (where $q_a, q_b > 0$ by strict extended LR order, while
  $q_c$ may be $0$ or positive); we express $q_a(r_b - r_a)$ directly as $p_b (q_a / q_b) - p_a$
  and $r_b$ as $p_b / q_b$, avoiding division by $q_a$ or $q_c$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07443

open scoped BigOperators
open InformationTheory MeasureTheory ProbabilityTheory Set

section StaircaseObstructions

/-- A channel $Q : \mathrm{Fin}\,k \to \mathrm{Fin}\,m \to \mathbb{R}$ contains a *zigzag
configuration* (at privacy parameter $\varepsilon$) if there exist rows $a < b < c$, distinct
columns $j \ne j'$, and positive scales $\theta_1, \theta_2 > 0$ such that column $j$ takes values
$(e^\varepsilon \theta_1, \theta_1, e^\varepsilon \theta_1)$ on $(a, b, c)$ while column $j'$
takes values $(\theta_2, e^\varepsilon \theta_2, \theta_2)$ on $(a, b, c)$. -/
def HasZigzag {k m : ℕ} (ε : ℝ) (Q : Fin k → Fin m → ℝ) : Prop :=
  ∃ (a b c : Fin k) (j j' : Fin m) (θ₁ θ₂ : ℝ),
    a < b ∧ b < c ∧ j ≠ j' ∧ 0 < θ₁ ∧ 0 < θ₂ ∧
    Q a j = Real.exp ε * θ₁ ∧ Q b j = θ₁ ∧ Q c j = Real.exp ε * θ₁ ∧
    Q a j' = θ₂ ∧ Q b j' = Real.exp ε * θ₂ ∧ Q c j' = θ₂

/-- Unfolding formula for `Papers.arxiv_2606_07443.HasZigzag`. -/
lemma hasZigzag_def {k m : ℕ} (ε : ℝ) (Q : Fin k → Fin m → ℝ) :
    HasZigzag ε Q =
      (∃ (a b c : Fin k) (j j' : Fin m) (θ₁ θ₂ : ℝ),
        a < b ∧ b < c ∧ j ≠ j' ∧ 0 < θ₁ ∧ 0 < θ₂ ∧
        Q a j = Real.exp ε * θ₁ ∧ Q b j = θ₁ ∧ Q c j = Real.exp ε * θ₁ ∧
        Q a j' = θ₂ ∧ Q b j' = Real.exp ε * θ₂ ∧ Q c j' = θ₂) := by rfl

/-- Characterization of `Papers.arxiv_2606_07443.HasZigzag`. -/
@[simp, grind =]
lemma hasZigzag_iff {k m : ℕ} {ε : ℝ} {Q : Fin k → Fin m → ℝ} :
    HasZigzag ε Q ↔
      ∃ (a b c : Fin k) (j j' : Fin m) (θ₁ θ₂ : ℝ),
        a < b ∧ b < c ∧ j ≠ j' ∧ 0 < θ₁ ∧ 0 < θ₂ ∧
        Q a j = Real.exp ε * θ₁ ∧ Q b j = θ₁ ∧ Q c j = Real.exp ε * θ₁ ∧
        Q a j' = θ₂ ∧ Q b j' = Real.exp ε * θ₂ ∧ Q c j' = θ₂ := by rfl

/-- A channel $Q : \mathrm{Fin}\,k \to \mathrm{Fin}\,m \to \mathbb{R}$ contains a *$3$-cycle
configuration* (at privacy parameter $\varepsilon$) if there exist rows $a < b < c$, pairwise
distinct columns $j_1, j_2, j_3$, and positive scales $\theta_1, \theta_2, \theta_3 > 0$ realizing
the patterns $(101)$, $(110)$, and $(011)$ on $(a, b, c)$. -/
def HasThreeCycle {k m : ℕ} (ε : ℝ) (Q : Fin k → Fin m → ℝ) : Prop :=
  ∃ (a b c : Fin k) (j₁ j₂ j₃ : Fin m) (θ₁ θ₂ θ₃ : ℝ),
    a < b ∧ b < c ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
    0 < θ₁ ∧ 0 < θ₂ ∧ 0 < θ₃ ∧
    Q a j₁ = Real.exp ε * θ₁ ∧ Q b j₁ = θ₁ ∧ Q c j₁ = Real.exp ε * θ₁ ∧
    Q a j₂ = Real.exp ε * θ₂ ∧ Q b j₂ = Real.exp ε * θ₂ ∧ Q c j₂ = θ₂ ∧
    Q a j₃ = θ₃ ∧ Q b j₃ = Real.exp ε * θ₃ ∧ Q c j₃ = Real.exp ε * θ₃

/-- Unfolding formula for `Papers.arxiv_2606_07443.HasThreeCycle`. -/
lemma hasThreeCycle_def {k m : ℕ} (ε : ℝ) (Q : Fin k → Fin m → ℝ) :
    HasThreeCycle ε Q =
      (∃ (a b c : Fin k) (j₁ j₂ j₃ : Fin m) (θ₁ θ₂ θ₃ : ℝ),
        a < b ∧ b < c ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
        0 < θ₁ ∧ 0 < θ₂ ∧ 0 < θ₃ ∧
        Q a j₁ = Real.exp ε * θ₁ ∧ Q b j₁ = θ₁ ∧ Q c j₁ = Real.exp ε * θ₁ ∧
        Q a j₂ = Real.exp ε * θ₂ ∧ Q b j₂ = Real.exp ε * θ₂ ∧ Q c j₂ = θ₂ ∧
        Q a j₃ = θ₃ ∧ Q b j₃ = Real.exp ε * θ₃ ∧ Q c j₃ = Real.exp ε * θ₃) := by rfl

/-- Characterization of `Papers.arxiv_2606_07443.HasThreeCycle`. -/
@[simp, grind =]
lemma hasThreeCycle_iff {k m : ℕ} {ε : ℝ} {Q : Fin k → Fin m → ℝ} :
    HasThreeCycle ε Q ↔
      ∃ (a b c : Fin k) (j₁ j₂ j₃ : Fin m) (θ₁ θ₂ θ₃ : ℝ),
        a < b ∧ b < c ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
        0 < θ₁ ∧ 0 < θ₂ ∧ 0 < θ₃ ∧
        Q a j₁ = Real.exp ε * θ₁ ∧ Q b j₁ = θ₁ ∧ Q c j₁ = Real.exp ε * θ₁ ∧
        Q a j₂ = Real.exp ε * θ₂ ∧ Q b j₂ = Real.exp ε * θ₂ ∧ Q c j₂ = θ₂ ∧
        Q a j₃ = θ₃ ∧ Q b j₃ = Real.exp ε * θ₃ ∧ Q c j₃ = Real.exp ε * θ₃ := by rfl

private lemma mem_highSet_and_notMem_of_ldp {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {Q : Fin k → Fin m → ℝ} (hLDP : IsLDPChannel ε Q)
    {x_hi x_lo : Fin k} {y : Fin m} {θ : ℝ} (hθ : 0 < θ)
    (hhi : Q x_hi y = Real.exp ε * θ) (hlo : Q x_lo y = θ) :
    x_hi ∈ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y ∧
      x_lo ∉ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Q x y) = Real.exp ε * θ := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
      exact (isLDPChannel_iff.mp hLDP x x_lo y).trans_eq (by rw [hlo])
    · exact hhi.symm.trans_le (Finset.le_sup' (fun x ↦ Q x y) (Finset.mem_univ x_hi))
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  refine ⟨?_, ?_⟩
  · rw [mem_highSet_iff, hsup, hhi]
  · rw [mem_highSet_iff, hsup, hlo]
    nlinarith

/-- The high sets of two columns witnessing a zigzag configuration in an $\varepsilon$-LDP channel
($\varepsilon > 0$) are not nested in either direction. -/
lemma not_subset_highSet_of_zigzag_cols {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {Q : Fin k → Fin m → ℝ} (hLDP : IsLDPChannel ε Q)
    {a b : Fin k} {j j' : Fin m} {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (haj : Q a j = Real.exp ε * θ₁) (hbj : Q b j = θ₁)
    (haj' : Q a j' = θ₂) (hbj' : Q b j' = Real.exp ε * θ₂) :
    ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j ⊆
        @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j') ∧
      ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j' ⊆
        @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j) := by
  obtain ⟨ha_j, hb_j⟩ := mem_highSet_and_notMem_of_ldp hk hε hLDP hθ₁ haj hbj
  obtain ⟨hb_j', ha_j'⟩ := mem_highSet_and_notMem_of_ldp hk hε hLDP hθ₂ hbj' haj'
  exact ⟨fun hsub ↦ ha_j' (hsub ha_j), fun hsub ↦ hb_j (hsub hb_j')⟩

/-- Any $\varepsilon$-LDP channel ($\varepsilon > 0$) containing a zigzag configuration admits two
distinct columns whose high sets are non-nested. -/
theorem HasZigzag.exists_not_subset_highSet {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {Q : Fin k → Fin m → ℝ} (hLDP : IsLDPChannel ε Q) (hzz : HasZigzag ε Q) :
    ∃ j j' : Fin m, j ≠ j' ∧
      ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j ⊆
        @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j') ∧
      ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j' ⊆
        @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j) := by
  obtain ⟨_, _, _, j, j', _, _, _, _, hne, hθ₁, hθ₂, haj, hbj, _, haj', hbj', _⟩ := hzz
  exact ⟨j, j', hne, not_subset_highSet_of_zigzag_cols hk hε hLDP hθ₁ hθ₂ haj hbj haj' hbj'⟩

/-- The high sets of three columns witnessing a $3$-cycle configuration in an $\varepsilon$-LDP
channel ($\varepsilon > 0$) are pairwise non-nested. -/
lemma not_subset_highSet_of_threeCycle_cols {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {Q : Fin k → Fin m → ℝ} (hLDP : IsLDPChannel ε Q)
    {a b c : Fin k} {j₁ j₂ j₃ : Fin m} {θ₁ θ₂ θ₃ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃)
    (haj₁ : Q a j₁ = Real.exp ε * θ₁) (hbj₁ : Q b j₁ = θ₁) (hcj₁ : Q c j₁ = Real.exp ε * θ₁)
    (haj₂ : Q a j₂ = Real.exp ε * θ₂) (hbj₂ : Q b j₂ = Real.exp ε * θ₂) (hcj₂ : Q c j₂ = θ₂)
    (haj₃ : Q a j₃ = θ₃) (hbj₃ : Q b j₃ = Real.exp ε * θ₃) (hcj₃ : Q c j₃ = Real.exp ε * θ₃) :
    (¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁ ⊆
          @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂) ∧
       ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂ ⊆
          @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁)) ∧
    (¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁ ⊆
          @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₃) ∧
       ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₃ ⊆
          @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁)) ∧
    (¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂ ⊆
          @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₃) ∧
       ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₃ ⊆
          @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂)) := by
  obtain ⟨ha₁, hb₁⟩ := mem_highSet_and_notMem_of_ldp hk hε hLDP hθ₁ haj₁ hbj₁
  obtain ⟨hc₁, _⟩ := mem_highSet_and_notMem_of_ldp hk hε hLDP hθ₁ hcj₁ hbj₁
  obtain ⟨ha₂, hc₂⟩ := mem_highSet_and_notMem_of_ldp hk hε hLDP hθ₂ haj₂ hcj₂
  obtain ⟨hb₂, _⟩ := mem_highSet_and_notMem_of_ldp hk hε hLDP hθ₂ hbj₂ hcj₂
  obtain ⟨hb₃, ha₃⟩ := mem_highSet_and_notMem_of_ldp hk hε hLDP hθ₃ hbj₃ haj₃
  obtain ⟨hc₃, _⟩ := mem_highSet_and_notMem_of_ldp hk hε hLDP hθ₃ hcj₃ haj₃
  exact ⟨⟨fun h ↦ hc₂ (h hc₁), fun h ↦ hb₁ (h hb₂)⟩,
    ⟨fun h ↦ ha₃ (h ha₁), fun h ↦ hb₁ (h hb₃)⟩,
    ⟨fun h ↦ ha₃ (h ha₂), fun h ↦ hc₂ (h hc₃)⟩⟩

/-- Any $\varepsilon$-LDP channel ($\varepsilon > 0$) containing a $3$-cycle configuration admits
three pairwise distinct columns whose high sets are pairwise non-nested. -/
theorem HasThreeCycle.exists_not_subset_highSet {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {Q : Fin k → Fin m → ℝ} (hLDP : IsLDPChannel ε Q) (h3c : HasThreeCycle ε Q) :
    ∃ j₁ j₂ j₃ : Fin m, (j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃) ∧
      (¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁ ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂) ∧
       ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂ ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁)) ∧
      (¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁ ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₃) ∧
       ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₃ ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁)) ∧
      (¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂ ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₃) ∧
       ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₃ ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂)) := by
  obtain ⟨_, _, _, j₁, j₂, j₃, _, _, _, _, _, hj₁₂, hj₁₃, hj₂₃, hθ₁, hθ₂, hθ₃,
    haj₁, hbj₁, hcj₁, haj₂, hbj₂, hcj₂, haj₃, hbj₃, hcj₃⟩ := h3c
  exact ⟨j₁, j₂, j₃, ⟨hj₁₂, hj₁₃, hj₂₃⟩,
    not_subset_highSet_of_threeCycle_cols hk hε hLDP hθ₁ hθ₂ hθ₃
      haj₁ hbj₁ hcj₁ haj₂ hbj₂ hcj₂ haj₃ hbj₃ hcj₃⟩

private lemma any_101_triple_forces_zigzag_or_3_cycle_weights (w : Bool × Bool × Bool → ℝ)
    (hw_nonneg : ∀ s, 0 ≤ w s)
    (heq₁ : w (true, false, false) + w (true, false, true) =
      w (false, true, false) + w (false, true, true))
    (heq₂ : w (false, false, true) + w (true, false, true) =
      w (false, true, false) + w (true, true, false))
    (h101 : 0 < w (true, false, true)) :
    0 < w (false, true, false) ∨
      (0 < w (true, true, false) ∧ 0 < w (false, true, true)) := by
  by_cases h010 : 0 < w (false, true, false)
  · exact Or.inl h010
  · push Not at h010
    exact Or.inr ⟨by linarith [hw_nonneg (false, false, true)],
      by linarith [hw_nonneg (true, false, false)]⟩

private lemma entry_eq_of_isActiveCol_staircase {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {Q : Fin k → Fin m → ℝ} (hM : InformationTheory.IsDiscreteMarkovKernel Q)
    (hS : IsStaircase ε Q) {y : Fin m} (hy : IsActiveCol Q y) (i : Fin k) :
    (i ∈ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y →
      Q i y = Real.exp ε * @colScale (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ ε Q y) ∧
    (i ∉ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y →
      Q i y = @colScale (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ ε Q y) := by
  let _inst : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · rw [hS.eq_colScale_highSet hε hM hy i, Set.indicator_of_mem hi, Pi.one_apply]
    ring
  · rw [hS.eq_colScale_highSet hε hM hy i, Set.indicator_of_notMem hi]
    ring

private lemma exists_active_col_of_pat {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {Q : Fin k → Fin m → ℝ} (hM : InformationTheory.IsDiscreteMarkovKernel Q)
    (hLDP : IsLDPChannel ε Q) (hS : IsStaircase ε Q) (a b c : Fin k)
    (pat : Fin m → Bool × Bool × Bool)
    (hpat_iff : ∀ y : Fin m,
      ((pat y).1 = true ↔ a ∈ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y) ∧
      ((pat y).2.1 = true ↔ b ∈ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y) ∧
      ((pat y).2.2 = true ↔ c ∈ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y))
    {b₁ b₂ b₃ : Bool}
    (hw : 0 < ∑ y : Fin m,
      @ite ℝ (IsActiveCol Q y) (Classical.propDecidable _)
        (if pat y = (b₁, b₂, b₃) then @colScale (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ ε Q y else 0) 0) :
    ∃ y : Fin m, IsActiveCol Q y ∧ pat y = (b₁, b₂, b₃) ∧
      0 < @colScale (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ ε Q y ∧
      Q a y = (if b₁ then Real.exp ε * @colScale (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ ε Q y
        else @colScale (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ ε Q y) ∧
      Q b y = (if b₂ then Real.exp ε * @colScale (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ ε Q y
        else @colScale (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ ε Q y) ∧
      Q c y = (if b₃ then Real.exp ε * @colScale (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ ε Q y
        else @colScale (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ ε Q y) := by
  classical
  let _inst : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hex : ∃ y : Fin m, IsActiveCol Q y ∧ pat y = (b₁, b₂, b₃) := by
    by_contra! hall
    have hzero : (∑ y : Fin m,
        @ite ℝ (IsActiveCol Q y) (Classical.propDecidable _)
          (if pat y = (b₁, b₂, b₃) then colScale ε Q y else 0) 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : IsActiveCol Q y
      · rw [ite_eq_left hy, ite_eq_right (hall y hy)]
      · exact ite_eq_right hy
    have hzero' : (∑ y : Fin m,
        @ite ℝ (IsActiveCol Q y) (Classical.propDecidable _)
          (if pat y = (b₁, b₂, b₃) then colScale ε Q y else 0) 0) = 0 := hzero
    convert False.elim (lt_irrefl 0 (hzero' ▸ hw))
  obtain ⟨y, hy, hpat⟩ := hex
  have hθ : 0 < colScale ε Q y := colScale_pos_of_isActiveCol hM hLDP hy
  have hb₁ : (pat y).1 = b₁ := congrArg Prod.fst hpat
  have hb₂ : (pat y).2.1 = b₂ := congrArg (Prod.fst ∘ Prod.snd) hpat
  have hb₃ : (pat y).2.2 = b₃ := congrArg (Prod.snd ∘ Prod.snd) hpat
  have hentry : ∀ (x : Fin k) (bx : Bool),
      (bx = true ↔ x ∈ highSet Q y) →
      Q x y = (if bx then Real.exp ε * colScale ε Q y else colScale ε Q y) := by
    intro x bx hiff
    cases bx
    · have hx : x ∉ highSet Q y := fun hmem ↦ Bool.false_ne_true (hiff.mpr hmem)
      exact (entry_eq_of_isActiveCol_staircase hk hε hM hS hy x).2 hx
    · exact (entry_eq_of_isActiveCol_staircase hk hε hM hS hy x).1 (hiff.mp rfl)
  exact ⟨y, hy, hpat, hθ,
    hentry a b₁ (hb₁ ▸ (hpat_iff y).1),
    hentry b b₂ (hb₂ ▸ (hpat_iff y).2.1),
    hentry c b₃ (hb₃ ▸ (hpat_iff y).2.2)⟩

private lemma ite_fst_eq_sum4 (b₁ b₂ b₃ : Bool) (r : ℝ) :
    (if b₁ = true then r else 0) =
      (if (b₁, b₂, b₃) = (true, false, false) then r else 0) +
      (if (b₁, b₂, b₃) = (true, false, true) then r else 0) +
      (if (b₁, b₂, b₃) = (true, true, false) then r else 0) +
      (if (b₁, b₂, b₃) = (true, true, true) then r else 0) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp

private lemma ite_snd_eq_sum4 (b₁ b₂ b₃ : Bool) (r : ℝ) :
    (if b₂ = true then r else 0) =
      (if (b₁, b₂, b₃) = (false, true, false) then r else 0) +
      (if (b₁, b₂, b₃) = (false, true, true) then r else 0) +
      (if (b₁, b₂, b₃) = (true, true, false) then r else 0) +
      (if (b₁, b₂, b₃) = (true, true, true) then r else 0) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp

private lemma ite_trd_eq_sum4 (b₁ b₂ b₃ : Bool) (r : ℝ) :
    (if b₃ = true then r else 0) =
      (if (b₁, b₂, b₃) = (false, false, true) then r else 0) +
      (if (b₁, b₂, b₃) = (false, true, true) then r else 0) +
      (if (b₁, b₂, b₃) = (true, false, true) then r else 0) +
      (if (b₁, b₂, b₃) = (true, true, true) then r else 0) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp

/-- **Any $(1, 0, 1)$ triple forces a $(0, 1, 0)$ column or both $(1, 1, 0)$ and $(0, 1, 1)$
columns**: given a row-stochastic $\varepsilon$-LDP channel $Q$ ($\varepsilon > 0$) admitting a
staircase column representation $Q(i, y) = \theta_y (1 + (e^\varepsilon - 1)\mathbf{1}\{i \in
H_y\})$ with $\theta_y \ge 0$, and rows $a, b, c \in [k]$ (in particular $a < b < c$), if the
$(1, 0, 1)$ pattern weight $w_{101}$ is positive, then either $w_{010} > 0$ or both $w_{110} > 0$
and $w_{011} > 0$. -/
theorem any_101_triple_forces_zigzag_or_3_cycle {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {Q : Fin k → Fin m → ℝ} (hQ : Q ∈ ldpChannelSet (Fin k) (Fin m) ε)
    (θ : Fin m → ℝ) (hθ : ∀ y, 0 ≤ θ y) (H : Fin m → Set (Fin k))
    (hrep : ∀ i y, Q i y = θ y * (1 + (Real.exp ε - 1) * (H y).indicator 1 i))
    {a b c : Fin k} :
    let w : Bool × Bool × Bool → ℝ := fun s ↦
      ∑ y : Fin m,
        @ite ℝ
          ((@decide (a ∈ H y) (Classical.propDecidable _),
            @decide (b ∈ H y) (Classical.propDecidable _),
            @decide (c ∈ H y) (Classical.propDecidable _)) = s)
          (Classical.propDecidable _) (θ y) 0
    0 < w (true, false, true) →
      0 < w (false, true, false) ∨
        (0 < w (true, true, false) ∧ 0 < w (false, true, true)) := by
  classical
  obtain ⟨hQM, _⟩ := mem_ldpChannelSet_iff.mp hQ
  let pat : Fin m → Bool × Bool × Bool := fun y ↦
    (@decide (a ∈ H y) (Classical.propDecidable _),
     @decide (b ∈ H y) (Classical.propDecidable _),
     @decide (c ∈ H y) (Classical.propDecidable _))
  let w : Bool × Bool × Bool → ℝ := fun s ↦
    ∑ y : Fin m, @ite ℝ (pat y = s) (Classical.propDecidable _) (θ y) 0
  change 0 < w (true, false, true) →
    0 < w (false, true, false) ∨ (0 < w (true, true, false) ∧ 0 < w (false, true, true))
  intro h101
  have hw_nonneg : ∀ s, 0 ≤ w s := fun s ↦
    Finset.sum_nonneg fun y _ ↦ by split_ifs; exacts [hθ y, le_rfl]
  let h : Fin k → ℝ := fun i ↦
    ∑ y : Fin m, @ite ℝ (i ∈ H y) (Classical.propDecidable _) (θ y) 0
  have hrow_eq : ∀ i : Fin k, (∑ y : Fin m, θ y) + (Real.exp ε - 1) * h i = 1 := by
    intro i
    have hsum : (∑ y : Fin m, θ y) + (Real.exp ε - 1) * h i = ∑ y : Fin m, Q i y := by
      simp only [h, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hrep i y]
      by_cases hi : i ∈ H y
      · simp [hi]; ring
      · simp [hi]
    exact hsum.trans (hQM.sum_eq_one i)
  have hexp_ne : Real.exp ε - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hε).ne'
  have h_ab : h a = h b :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith [hrow_eq a, hrow_eq b])).resolve_left hexp_ne)
  have h_cb : h c = h b :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith [hrow_eq c, hrow_eq b])).resolve_left hexp_ne)
  have ha_sum : h a = w (true, false, false) + w (true, false, true) +
      w (true, true, false) + w (true, true, true) := by
    simp only [h, w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hdec := ite_fst_eq_sum4 (@decide (a ∈ H y) (Classical.propDecidable _))
      (@decide (b ∈ H y) (Classical.propDecidable _))
      (@decide (c ∈ H y) (Classical.propDecidable _)) (θ y)
    simpa [pat, decide_eq_true_eq] using hdec
  have hb_sum : h b = w (false, true, false) + w (false, true, true) +
      w (true, true, false) + w (true, true, true) := by
    simp only [h, w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hdec := ite_snd_eq_sum4 (@decide (a ∈ H y) (Classical.propDecidable _))
      (@decide (b ∈ H y) (Classical.propDecidable _))
      (@decide (c ∈ H y) (Classical.propDecidable _)) (θ y)
    simpa [pat, decide_eq_true_eq] using hdec
  have hc_sum : h c = w (false, false, true) + w (false, true, true) +
      w (true, false, true) + w (true, true, true) := by
    simp only [h, w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hdec := ite_trd_eq_sum4 (@decide (a ∈ H y) (Classical.propDecidable _))
      (@decide (b ∈ H y) (Classical.propDecidable _))
      (@decide (c ∈ H y) (Classical.propDecidable _)) (θ y)
    simpa [pat, decide_eq_true_eq] using hdec
  exact any_101_triple_forces_zigzag_or_3_cycle_weights w hw_nonneg
    (by linarith) (by linarith) h101

/-- If an active column of a row-stochastic staircase $\varepsilon$-LDP channel ($\varepsilon > 0$)
does not have an LR-contiguous high set, then the channel contains either a zigzag configuration
or a $3$-cycle configuration. -/
theorem not_isLRContiguous_highSet_forces_zigzag_or_3_cycle {k m : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε) {Q : Fin k → Fin m → ℝ}
    (hQ : Q ∈ ldpChannelSet (Fin k) (Fin m) ε) (hS : IsStaircase ε Q)
    {y₀ : Fin m} (hy₀_act : IsActiveCol Q y₀)
    (hy₀_not : ¬ IsLRContiguous (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y₀)) :
    HasZigzag ε Q ∨ HasThreeCycle ε Q := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨hQM, hQLDP⟩ := mem_ldpChannelSet_iff.mp hQ
  rw [isLRContiguous_iff_no_101] at hy₀_not
  push Not at hy₀_not
  obtain ⟨a, b, c, hab, hbc, ha₀, hc₀, hb₀⟩ := hy₀_not
  let pat : Fin m → Bool × Bool × Bool := fun y ↦
    (decide (a ∈ highSet Q y), decide (b ∈ highSet Q y), decide (c ∈ highSet Q y))
  have hpat_iff : ∀ y : Fin m,
      ((pat y).1 = true ↔ a ∈ highSet Q y) ∧
      ((pat y).2.1 = true ↔ b ∈ highSet Q y) ∧
      ((pat y).2.2 = true ↔ c ∈ highSet Q y) :=
    fun y ↦ ⟨decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff⟩
  let f : Fin m → ℝ := fun y ↦ if IsActiveCol Q y then colScale ε Q y else 0
  let w : Bool × Bool × Bool → ℝ := fun s ↦ ∑ y : Fin m, if pat y = s then f y else 0
  have hf_nonneg : ∀ y : Fin m, 0 ≤ f y := by
    intro y
    dsimp [f]
    by_cases hy : IsActiveCol Q y
    · rw [ite_eq_left hy]
      exact (colScale_pos_of_isActiveCol hQM hQLDP hy).le
    · rw [ite_eq_right hy]
  have hw_eq : ∀ s, w s = ∑ y : Fin m,
      if IsActiveCol Q y then (if pat y = s then colScale ε Q y else 0) else 0 := by
    intro s
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [f]
    by_cases hy : IsActiveCol Q y
    · by_cases hps : pat y = s
      · rw [ite_eq_left hps, ite_eq_left hy, ite_eq_left hy, ite_eq_left hps]
      · rw [ite_eq_right hps, ite_eq_left hy, ite_eq_right hps]
    · by_cases hps : pat y = s
      · rw [ite_eq_left hps, ite_eq_right hy, ite_eq_right hy]
      · rw [ite_eq_right hps, ite_eq_right hy]
  have hw_nonneg : ∀ s, 0 ≤ w s := fun s ↦
    Finset.sum_nonneg fun y _ ↦ by
      by_cases hps : pat y = s
      · rw [ite_eq_left hps]; exact hf_nonneg y
      · rw [ite_eq_right hps]
  have hpat₀ : pat y₀ = (true, false, true) := by
    dsimp [pat]
    rw [decide_eq_true ha₀, decide_eq_false hb₀, decide_eq_true hc₀]
  have hθ₀ : 0 < colScale ε Q y₀ := colScale_pos_of_isActiveCol hQM hQLDP hy₀_act
  have h101 : 0 < w (true, false, true) := by
    have hterm : (if pat y₀ = (true, false, true) then f y₀ else 0) = colScale ε Q y₀ := by
      dsimp [f]
      rw [ite_eq_left hpat₀, ite_eq_left hy₀_act]
    have hle : colScale ε Q y₀ ≤ w (true, false, true) := by
      rw [← hterm]
      exact Finset.single_le_sum
        (f := fun y ↦ if pat y = (true, false, true) then f y else 0)
        (fun y _ ↦ by
          by_cases hps : pat y = (true, false, true)
          · rw [ite_eq_left hps]; exact hf_nonneg y
          · rw [ite_eq_right hps])
        (Finset.mem_univ y₀)
    exact lt_of_lt_of_le hθ₀ hle
  let h : Fin k → ℝ := fun i ↦ ∑ y : Fin m, if i ∈ highSet Q y then f y else 0
  have hrow_eq : ∀ i : Fin k, (∑ y : Fin m, f y) + (Real.exp ε - 1) * h i = 1 := by
    intro i
    have hsum : (∑ y : Fin m, f y) + (Real.exp ε - 1) * h i = ∑ y : Fin m, Q i y := by
      simp only [h, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [f]
      by_cases hy : IsActiveCol Q y
      · rw [ite_eq_left hy]
        by_cases hi : i ∈ highSet Q y
        · rw [ite_eq_left hi, (entry_eq_of_isActiveCol_staircase hk hε hQM hS hy i).1 hi]
          ring
        · rw [ite_eq_right hi, (entry_eq_of_isActiveCol_staircase hk hε hQM hS hy i).2 hi]
          ring
      · rw [ite_eq_right hy, eq_zero_of_not_isActiveCol hy i]
        by_cases hi : i ∈ highSet Q y
        · rw [ite_eq_left hi]; ring
        · rw [ite_eq_right hi]; ring
    exact hsum.trans (hQM.sum_eq_one i)
  have hexp_ne : Real.exp ε - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hε).ne'
  have h_ab : h a = h b := by
    have h1 := hrow_eq a
    have h2 := hrow_eq b
    have hdiff : (Real.exp ε - 1) * (h a - h b) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hexp_ne)
  have h_cb : h c = h b := by
    have h1 := hrow_eq c
    have h2 := hrow_eq b
    have hdiff : (Real.exp ε - 1) * (h c - h b) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hexp_ne)
  have ha_sum : h a = w (true, false, false) + w (true, false, true) +
      w (true, true, false) + w (true, true, true) := by
    simp only [h, w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simpa only [decide_eq_true_eq] using
      ite_fst_eq_sum4 (decide (a ∈ highSet Q y)) (decide (b ∈ highSet Q y))
        (decide (c ∈ highSet Q y)) (f y)
  have hb_sum : h b = w (false, true, false) + w (false, true, true) +
      w (true, true, false) + w (true, true, true) := by
    simp only [h, w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simpa only [decide_eq_true_eq] using
      ite_snd_eq_sum4 (decide (a ∈ highSet Q y)) (decide (b ∈ highSet Q y))
        (decide (c ∈ highSet Q y)) (f y)
  have hc_sum : h c = w (false, false, true) + w (false, true, true) +
      w (true, false, true) + w (true, true, true) := by
    simp only [h, w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simpa only [decide_eq_true_eq] using
      ite_trd_eq_sum4 (decide (a ∈ highSet Q y)) (decide (b ∈ highSet Q y))
        (decide (c ∈ highSet Q y)) (f y)
  have heq₁ : w (true, false, false) + w (true, false, true) =
      w (false, true, false) + w (false, true, true) := by linarith
  have heq₂ : w (false, false, true) + w (true, false, true) =
      w (false, true, false) + w (true, true, false) := by linarith
  have ha₀' : Q a y₀ = Real.exp ε * colScale ε Q y₀ :=
    (entry_eq_of_isActiveCol_staircase hk hε hQM hS hy₀_act a).1 ha₀
  have hb₀' : Q b y₀ = colScale ε Q y₀ :=
    (entry_eq_of_isActiveCol_staircase hk hε hQM hS hy₀_act b).2 hb₀
  have hc₀' : Q c y₀ = Real.exp ε * colScale ε Q y₀ :=
    (entry_eq_of_isActiveCol_staircase hk hε hQM hS hy₀_act c).1 hc₀
  rcases any_101_triple_forces_zigzag_or_3_cycle_weights w hw_nonneg heq₁ heq₂ h101 with
    h010 | ⟨h110, h011⟩
  · rw [hw_eq] at h010
    obtain ⟨y₁, _, hpat₁, hθ₁, ha₁, hb₁, hc₁⟩ :=
      exists_active_col_of_pat hk hε hQM hQLDP hS a b c pat hpat_iff h010
    have hy_ne : y₀ ≠ y₁ := fun heq ↦ by
      have hcontra : (true, false, true) = (false, true, false) := by
        rw [← hpat₀, heq]; exact hpat₁
      exact absurd hcontra (by decide)
    exact Or.inl ⟨a, b, c, y₀, y₁, colScale ε Q y₀, colScale ε Q y₁,
      hab, hbc, hy_ne, hθ₀, hθ₁, ha₀', hb₀', hc₀', ha₁, hb₁, hc₁⟩
  · rw [hw_eq] at h110 h011
    obtain ⟨y₁, _, hpat₁, hθ₁, ha₁, hb₁, hc₁⟩ :=
      exists_active_col_of_pat hk hε hQM hQLDP hS a b c pat hpat_iff h110
    obtain ⟨y₂, _, hpat₂, hθ₂, ha₂, hb₂, hc₂⟩ :=
      exists_active_col_of_pat hk hε hQM hQLDP hS a b c pat hpat_iff h011
    have hy₀₁ : y₀ ≠ y₁ := fun heq ↦ by
      have hcontra : (true, false, true) = (true, true, false) := by
        rw [← hpat₀, heq]; exact hpat₁
      exact absurd hcontra (by decide)
    have hy₀₂ : y₀ ≠ y₂ := fun heq ↦ by
      have hcontra : (true, false, true) = (false, true, true) := by
        rw [← hpat₀, heq]; exact hpat₂
      exact absurd hcontra (by decide)
    have hy₁₂ : y₁ ≠ y₂ := fun heq ↦ by
      have hcontra : (true, true, false) = (false, true, true) := by
        rw [← hpat₁, heq]; exact hpat₂
      exact absurd hcontra (by decide)
    exact Or.inr ⟨a, b, c, y₀, y₁, y₂, colScale ε Q y₀, colScale ε Q y₁, colScale ε Q y₂,
      hab, hbc, hy₀₁, hy₀₂, hy₁₂, hθ₀, hθ₁, hθ₂,
      ha₀', hb₀', hc₀', ha₁, hb₁, hc₁, ha₂, hb₂, hc₂⟩

end StaircaseObstructions

section PerturbationLemmas

/-- **First-order perturbation criterion for staircase channels**: if $Q$ is a row-stochastic
staircase $\varepsilon$-LDP channel ($\varepsilon > 0$) and $D$ is supported on active columns of
$Q$ with zero row sums and $D(h, y) \le e^\varepsilon D(\ell, y)$ whenever $h \in H_y$ and
$\ell \notin H_y$ in an active column $y$, then $Q + \gamma D \in \mathcal{Q}_{\varepsilon, m}$
for all sufficiently small $\gamma > 0$. -/
theorem perturbation_criterion_staircase {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {Q : Fin k → Fin m → ℝ} (hQ : Q ∈ ldpChannelSet (Fin k) (Fin m) ε)
    (hS : IsStaircase ε Q) {D : Fin k → Fin m → ℝ}
    (hD_supp : ∀ i y, ¬ IsActiveCol Q y → D i y = 0)
    (hD_row : ∀ i, ∑ y, D i y = 0)
    (hD_hl : ∀ y, IsActiveCol Q y →
      ∀ h ∈ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y,
      ∀ ℓ ∉ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y,
        D h y ≤ Real.exp ε * D ℓ y) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ < γ₀ → Q + γ • D ∈ ldpChannelSet (Fin k) (Fin m) ε := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨hQM, hQLDP⟩ := mem_ldpChannelSet_iff.mp hQ
  let actCols : Finset (Fin m) := Finset.univ.filter (fun y ↦ IsActiveCol Q y)
  have hact_ne : actCols.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := exists_isActiveCol hQM
    exact ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩⟩
  let θ_min : ℝ := actCols.inf' hact_ne (fun y ↦ colScale ε Q y)
  have hθ_min_pos : 0 < θ_min := by
    rw [Finset.lt_inf'_iff]
    intro y hy
    exact colScale_pos_of_isActiveCol hQM hQLDP (Finset.mem_filter.mp hy).2
  let M : ℝ := 1 + ∑ i : Fin k, ∑ y : Fin m, |D i y|
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ i : Fin k, ∑ y : Fin m, |D i y| :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun y _ ↦ abs_nonneg _
    linarith
  have hD_le_M : ∀ i y, |D i y| ≤ M := by
    intro i y
    have hy_le : |D i y| ≤ ∑ y' : Fin m, |D i y'| :=
      Finset.single_le_sum (f := fun y' ↦ |D i y'|) (fun y' _ ↦ abs_nonneg _)
        (Finset.mem_univ y)
    have hi_le : (∑ y' : Fin m, |D i y'|) ≤ ∑ i' : Fin k, ∑ y' : Fin m, |D i' y'| :=
      Finset.single_le_sum (f := fun i' ↦ ∑ y' : Fin m, |D i' y'|)
        (fun i' _ ↦ Finset.sum_nonneg fun y' _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  let slack : ℝ := (Real.exp ε - 1) * θ_min
  let denom : ℝ := (1 + Real.exp ε) * M
  have hslack_pos : 0 < slack := mul_pos (sub_pos.mpr hexp_gt) hθ_min_pos
  have hdenom_pos : 0 < denom := mul_pos (by linarith) hM_pos
  let γ₀ : ℝ := min (θ_min / M) (slack / denom)
  have hγ₀_pos : 0 < γ₀ := lt_min (div_pos hθ_min_pos hM_pos) (div_pos hslack_pos hdenom_pos)
  refine ⟨γ₀, hγ₀_pos, fun γ hγ_pos hγ_lt ↦ ?_⟩
  have hγ_nonneg : γ * M < θ_min :=
    (lt_div_iff₀ hM_pos).mp (lt_of_lt_of_le hγ_lt (min_le_left _ _))
  have hγ_ldp : γ * denom < slack :=
    (lt_div_iff₀ hdenom_pos).mp (lt_of_lt_of_le hγ_lt (min_le_right _ _))
  rw [mem_ldpChannelSet_iff]
  refine ⟨?_, ?_⟩
  · rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun i y ↦ ?_, fun i ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hy : IsActiveCol Q y
      · have hθ_le : θ_min ≤ colScale ε Q y :=
          Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
        have hQ_ge : colScale ε Q y ≤ Q i y := by
          by_cases hi : i ∈ highSet Q y
          · rw [(entry_eq_of_isActiveCol_staircase hk hε hQM hS hy i).1 hi]
            exact le_mul_of_one_le_left (colScale_pos_of_isActiveCol hQM hQLDP hy).le hexp_gt.le
          · rw [(entry_eq_of_isActiveCol_staircase hk hε hQM hS hy i).2 hi]
        have hneg_D : -M ≤ D i y := (abs_le.mp (hD_le_M i y)).1
        have hmul_D : γ * (-M) ≤ γ * D i y := mul_le_mul_of_nonneg_left hneg_D hγ_pos.le
        linarith
      · rw [eq_zero_of_not_isActiveCol hy i, hD_supp i y hy, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hQM.sum_eq_one i, hD_row i, mul_zero, add_zero]
  · rw [isLDPChannel_iff]
    intro i i' y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hy : IsActiveCol Q y
    · have hθ_pos : 0 < colScale ε Q y := colScale_pos_of_isActiveCol hQM hQLDP hy
      have hθ_le : θ_min ≤ colScale ε Q y :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
      have hdiff_le : D i y - Real.exp ε * D i' y ≤ denom := by
        have h1 : D i y ≤ M := (abs_le.mp (hD_le_M i y)).2
        have h2 : -D i' y ≤ M := by linarith [(abs_le.mp (hD_le_M i' y)).1]
        have h3 : Real.exp ε * (-D i' y) ≤ Real.exp ε * M :=
          mul_le_mul_of_nonneg_left h2 hexp_pos.le
        dsimp [denom]
        linarith
      have hγ_diff : γ * (D i y - Real.exp ε * D i' y) < slack :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdiff_le hγ_pos.le) hγ_ldp
      by_cases hi : i ∈ highSet Q y <;> by_cases hi' : i' ∈ highSet Q y
      · rw [(entry_eq_of_isActiveCol_staircase hk hε hQM hS hy i).1 hi,
          (entry_eq_of_isActiveCol_staircase hk hε hQM hS hy i').1 hi']
        have h1 : θ_min ≤ Real.exp ε * colScale ε Q y :=
          hθ_le.trans (le_mul_of_one_le_left hθ_pos.le hexp_gt.le)
        have h2 : slack ≤ (Real.exp ε - 1) * (Real.exp ε * colScale ε Q y) :=
          mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hexp_gt.le)
        nlinarith
      · rw [(entry_eq_of_isActiveCol_staircase hk hε hQM hS hy i).1 hi,
          (entry_eq_of_isActiveCol_staircase hk hε hQM hS hy i').2 hi']
        have hhl := mul_le_mul_of_nonneg_left (hD_hl y hy i hi i' hi') hγ_pos.le
        linarith
      · rw [(entry_eq_of_isActiveCol_staircase hk hε hQM hS hy i).2 hi,
          (entry_eq_of_isActiveCol_staircase hk hε hQM hS hy i').1 hi']
        have h1 : θ_min ≤ (Real.exp ε + 1) * colScale ε Q y := by nlinarith
        have h2 : slack ≤ (Real.exp ε - 1) * ((Real.exp ε + 1) * colScale ε Q y) :=
          mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hexp_gt.le)
        nlinarith
      · rw [(entry_eq_of_isActiveCol_staircase hk hε hQM hS hy i).2 hi,
          (entry_eq_of_isActiveCol_staircase hk hε hQM hS hy i').2 hi']
        have h2 : slack ≤ (Real.exp ε - 1) * colScale ε Q y :=
          mul_le_mul_of_nonneg_left hθ_le (sub_nonneg.mpr hexp_gt.le)
        nlinarith
    · rw [eq_zero_of_not_isActiveCol hy i, eq_zero_of_not_isActiveCol hy i',
        hD_supp i y hy, hD_supp i' y hy]
      simp

/-- If $(u, v)$ is the midpoint of two distinct points $(u_1, v_1), (u_2, v_2) \in S$, then
$(u, v)$ is not an extreme point of $S$. -/
lemma midpoint_eq_not_extreme {U V : Type*} [AddCommMonoid U] [AddCommMonoid V]
    [Module ℝ U] [Module ℝ V] {S : Set (U × V)} {u u₁ u₂ : U} {v v₁ v₂ : V}
    (h₁ : (u₁, v₁) ∈ S) (h₂ : (u₂, v₂) ∈ S) (hne : (u₁, v₁) ≠ (u₂, v₂))
    (hmid : (u, v) = (1 / 2 : ℝ) • (u₁, v₁) + (1 / 2 : ℝ) • (u₂, v₂)) :
    (u, v) ∉ extremePoints ℝ S := by
  intro hext
  have hseg : (u, v) ∈ openSegment ℝ (u₁, v₁) (u₂, v₂) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid.symm⟩
  obtain ⟨heq₁, heq₂⟩ := (mem_extremePoints.mp hext).2 (u₁, v₁) h₁ (u₂, v₂) h₂ hseg
  exact hne (heq₁.trans heq₂.symm)

private lemma perturbation_criterion_of_sign {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {Q : Fin k → Fin m → ℝ} (hQ : Q ∈ ldpChannelSet (Fin k) (Fin m) ε)
    (hS : IsStaircase ε Q) {D : Fin k → Fin m → ℝ}
    (hsupp : ∀ i y, ¬ IsActiveCol Q y → D i y = 0)
    (hrow : ∀ i, ∑ y, D i y = 0)
    (hhi : ∀ y, IsActiveCol Q y → ∀ h ∈ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y, D h y ≤ 0)
    (hlo : ∀ y, IsActiveCol Q y → ∀ ℓ ∉ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y, 0 ≤ D ℓ y) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ < γ₀ → Q + γ • D ∈ ldpChannelSet (Fin k) (Fin m) ε := by
  refine perturbation_criterion_staircase hk hε hQ hS hsupp hrow fun y hy h hh ℓ hℓ ↦ ?_
  exact (hhi y hy h hh).trans (mul_nonneg (Real.exp_nonneg ε) (hlo y hy ℓ hℓ))

private lemma sum_mul_ite_two {k : ℕ} {a b : Fin k} (hab : a ≠ b) (v : Fin k → ℝ) (va vb : ℝ) :
    ∑ i : Fin k, v i * (if i = a then va else if i = b then vb else 0) =
      v a * va + v b * vb := by
  classical
  have hpt : ∀ i : Fin k,
      v i * (if i = a then va else if i = b then vb else 0) =
        (if i = a then v a * va else 0) + (if i = b then v b * vb else 0) := by
    intro i
    by_cases hia : i = a
    · rw [hia, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hab, add_zero]
    · by_cases hib : i = b
      · rw [hib, ite_eq_right hab.symm, ite_eq_left rfl, ite_eq_right hab.symm,
          ite_eq_left rfl, zero_add]
      · rw [ite_eq_right hia, ite_eq_right hib, ite_eq_right hia, ite_eq_right hib,
          mul_zero, zero_add]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma sum_mul_ite_one {k : ℕ} (a : Fin k) (v : Fin k → ℝ) (va : ℝ) :
    ∑ i : Fin k, v i * (if i = a then va else 0) = v a * va := by
  classical
  have hpt : ∀ i : Fin k,
      v i * (if i = a then va else 0) = if i = a then v a * va else 0 := by
    intro i
    by_cases hia : i = a
    · rw [hia, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hia, ite_eq_right hia, mul_zero]
  simp_rw [hpt, Finset.sum_ite_eq']
  simp

private lemma colSign_sum_eq_zero {m : ℕ} {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    ∑ y : Fin m, (if y = j₁ then (1 : ℝ) else if y = j₂ then -1 else 0) = 0 := by
  have h := sum_mul_ite_two hne (fun _ : Fin m ↦ (1 : ℝ)) 1 (-1)
  simpa using h

private lemma rankOne_row_sum_eq_zero {k m : ℕ} (r : Fin k → ℝ) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (i : Fin k) :
    ∑ y : Fin m, r i * (if y = j₁ then (1 : ℝ) else if y = j₂ then -1 else 0) = 0 := by
  rw [← Finset.mul_sum, colSign_sum_eq_zero hne, mul_zero]

private lemma rankOne_sign_of_col_bounds {k m : ℕ} (hk : 0 < k) {Q : Fin k → Fin m → ℝ}
    (r : Fin k → ℝ) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (hj₁_act : IsActiveCol Q j₁) (hj₂_act : IsActiveCol Q j₂)
    (h₁_hi : ∀ h ∈ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁, r h ≤ 0)
    (h₁_lo : ∀ ℓ ∉ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁, 0 ≤ r ℓ)
    (h₂_hi : ∀ h ∈ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂, 0 ≤ r h)
    (h₂_lo : ∀ ℓ ∉ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂, r ℓ ≤ 0) :
    (∀ i y, ¬ IsActiveCol Q y →
      r i * (if y = j₁ then 1 else if y = j₂ then -1 else 0) = 0) ∧
    (∀ i, ∑ y : Fin m, r i * (if y = j₁ then 1 else if y = j₂ then -1 else 0) = 0) ∧
    (∀ y, IsActiveCol Q y → ∀ h ∈ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y,
      r h * (if y = j₁ then 1 else if y = j₂ then -1 else 0) ≤ 0) ∧
    (∀ y, IsActiveCol Q y → ∀ ℓ ∉ @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q y,
      0 ≤ r ℓ * (if y = j₁ then 1 else if y = j₂ then -1 else 0)) := by
  refine ⟨?_, rankOne_row_sum_eq_zero r hne, ?_, ?_⟩
  · intro i y hy
    have hy₁ : y ≠ j₁ := fun heq ↦ hy (heq ▸ hj₁_act)
    have hy₂ : y ≠ j₂ := fun heq ↦ hy (heq ▸ hj₂_act)
    rw [ite_eq_right hy₁, ite_eq_right hy₂, mul_zero]
  · intro y _ h hh
    by_cases hy₁ : y = j₁
    · rw [hy₁, ite_eq_left rfl, mul_one]
      exact h₁_hi h (hy₁ ▸ hh)
    · by_cases hy₂ : y = j₂
      · rw [hy₂, ite_eq_right hne.symm, ite_eq_left rfl, mul_neg_one, neg_nonpos]
        exact h₂_hi h (hy₂ ▸ hh)
      · rw [ite_eq_right hy₁, ite_eq_right hy₂, mul_zero]
  · intro y _ ℓ hℓ
    by_cases hy₁ : y = j₁
    · rw [hy₁, ite_eq_left rfl, mul_one]
      exact h₁_lo ℓ (hy₁ ▸ hℓ)
    · by_cases hy₂ : y = j₂
      · rw [hy₂, ite_eq_right hne.symm, ite_eq_left rfl, mul_neg_one, neg_nonneg]
        exact h₂_lo ℓ (hy₂ ▸ hℓ)
      · rw [ite_eq_right hy₁, ite_eq_right hy₂, mul_zero]

private lemma pushforwardDist_rankOne {k m : ℕ} (r v : Fin k → ℝ) (c : Fin m → ℝ) (y : Fin m) :
    pushforwardDist (fun i y' ↦ r i * c y') v y = (∑ i : Fin k, v i * r i) * c y := by
  rw [pushforwardDist_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma exists_midpoint_perturbations_of_opposite_increments {k m : ℕ} {ε : ℝ}
    {p q : Fin k → ℝ} {Q D₁ D₂ : Fin k → Fin m → ℝ}
    (hγ₁ : ∃ γ₁ > 0, ∀ γ : ℝ, 0 < γ → γ < γ₁ → Q + γ • D₁ ∈ ldpChannelSet (Fin k) (Fin m) ε)
    (hγ₂ : ∃ γ₂ > 0, ∀ γ : ℝ, 0 < γ → γ < γ₂ → Q + γ • D₂ ∈ ldpChannelSet (Fin k) (Fin m) ε)
    (hopp_p : pushforwardDist D₂ p = -pushforwardDist D₁ p)
    (hopp_q : pushforwardDist D₂ q = -pushforwardDist D₁ q)
    (hne_inc : (pushforwardDist D₁ p, pushforwardDist D₁ q) ≠ 0) :
    ∃ Q₁ Q₂ : Fin k → Fin m → ℝ,
      Q₁ ∈ ldpChannelSet (Fin k) (Fin m) ε ∧
      Q₂ ∈ ldpChannelSet (Fin k) (Fin m) ε ∧
      (∀ i y, D₁ i y = 0 → D₂ i y = 0 → Q₁ i y = Q i y ∧ Q₂ i y = Q i y) ∧
      (pushforwardDist Q₁ p, pushforwardDist Q₁ q) ≠
        (pushforwardDist Q₂ p, pushforwardDist Q₂ q) ∧
      (pushforwardDist Q p, pushforwardDist Q q) =
        (1 / 2 : ℝ) • (pushforwardDist Q₁ p, pushforwardDist Q₁ q) +
          (1 / 2 : ℝ) • (pushforwardDist Q₂ p, pushforwardDist Q₂ q) := by
  obtain ⟨γ₁, hγ₁_pos, hQ₁_mem⟩ := hγ₁
  obtain ⟨γ₂, hγ₂_pos, hQ₂_mem⟩ := hγ₂
  let γ : ℝ := min γ₁ γ₂ / 2
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt₁ : γ < γ₁ :=
    lt_of_lt_of_le (half_lt_self (lt_min hγ₁_pos hγ₂_pos)) (min_le_left _ _)
  have hγ_lt₂ : γ < γ₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min hγ₁_pos hγ₂_pos)) (min_le_right _ _)
  refine ⟨Q + γ • D₁, Q + γ • D₂, hQ₁_mem γ hγ_pos hγ_lt₁, hQ₂_mem γ hγ_pos hγ_lt₂,
    fun i y h1 h2 ↦ by simp [h1, h2], ?_, ?_⟩
  · intro heq
    rw [Prod.mk.injEq] at heq
    obtain ⟨heq_p, heq_q⟩ := heq
    simp only [pushforwardDist_add, pushforwardDist_smul, hopp_p, hopp_q, smul_neg] at heq_p heq_q
    have hp_zero : pushforwardDist D₁ p = 0 := by
      ext y
      have hy := congrFun heq_p y
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hy
      have hmul : γ * pushforwardDist D₁ p y = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hγ_pos.ne'
    have hq_zero : pushforwardDist D₁ q = 0 := by
      ext y
      have hy := congrFun heq_q y
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hy
      have hmul : γ * pushforwardDist D₁ q y = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hγ_pos.ne'
    exact hne_inc (Prod.ext hp_zero hq_zero)
  · rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq]
    simp only [pushforwardDist_add, pushforwardDist_smul, hopp_p, hopp_q, smul_neg]
    refine ⟨?_, ?_⟩ <;> ext y <;> simp <;> ring

/-- **Zigzag implies non-extremality**: under strict extended likelihood-ratio ordering of $p, q$,
any row-stochastic staircase $\varepsilon$-LDP channel ($\varepsilon > 0$) containing a zigzag
configuration admits two distinct feasible channels $Q', Q''$ differing from $Q$ only in the two
zigzag columns whose induced pairs have distinct images and midpoint $(Q^\top p, Q^\top q)$. -/
theorem zigzag_implies_non_extremality {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hlr : IsStrictLROrdered p q)
    {Q : Fin k → Fin m → ℝ} (hQ : Q ∈ ldpChannelSet (Fin k) (Fin m) ε)
    (hS : IsStaircase ε Q) (hzz : HasZigzag ε Q) :
    ∃ (j j' : Fin m) (Q' Q'' : Fin k → Fin m → ℝ),
      j ≠ j' ∧
      IsActiveCol Q j ∧ IsActiveCol Q j' ∧
      (¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j') ∧
        ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j' ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j)) ∧
      Q' ∈ ldpChannelSet (Fin k) (Fin m) ε ∧
      Q'' ∈ ldpChannelSet (Fin k) (Fin m) ε ∧
      (∀ i y, y ≠ j → y ≠ j' → Q' i y = Q i y ∧ Q'' i y = Q i y) ∧
      (pushforwardDist Q' p, pushforwardDist Q' q) ≠
        (pushforwardDist Q'' p, pushforwardDist Q'' q) ∧
      (pushforwardDist Q p, pushforwardDist Q q) =
        (1 / 2 : ℝ) • (pushforwardDist Q' p, pushforwardDist Q' q) +
          (1 / 2 : ℝ) • (pushforwardDist Q'' p, pushforwardDist Q'' q) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨_, hQLDP⟩ := mem_ldpChannelSet_iff.mp hQ
  obtain ⟨a, b, c, j, j', θ₁, θ₂, hab, hbc, hj_ne, hθ₁, hθ₂,
    haj, hbj, hcj, haj', hbj', hcj'⟩ := hzz
  have hqa_pos : 0 < q a := hlr.q_pos_of_lt hp.nonneg hq.nonneg hab
  have hqb_pos : 0 < q b := hlr.q_pos_of_lt hp.nonneg hq.nonneg hbc
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  obtain ⟨ha_j, hb_j⟩ := mem_highSet_and_notMem_of_ldp hk hε hQLDP hθ₁ haj hbj
  obtain ⟨hc_j, _⟩ := mem_highSet_and_notMem_of_ldp hk hε hQLDP hθ₁ hcj hbj
  obtain ⟨hb_j', ha_j'⟩ := mem_highSet_and_notMem_of_ldp hk hε hQLDP hθ₂ hbj' haj'
  obtain ⟨_, hc_j'⟩ := mem_highSet_and_notMem_of_ldp hk hε hQLDP hθ₂ hbj' hcj'
  have hj_act : IsActiveCol Q j := isActiveCol_iff.mpr ⟨a, by rw [haj]; positivity⟩
  have hj'_act : IsActiveCol Q j' := isActiveCol_iff.mpr ⟨a, by rw [haj']; positivity⟩
  let colSign : Fin m → ℝ := fun y ↦ if y = j then 1 else if y = j' then -1 else 0
  let rowA : Fin k → ℝ := fun i ↦ if i = a then -1 else if i = b then q a / q b else 0
  let rowB : Fin k → ℝ := fun i ↦ if i = b then q c else if i = c then -q b else 0
  let A : Fin k → Fin m → ℝ := fun i y ↦ rowA i * colSign y
  let B : Fin k → Fin m → ℝ := fun i y ↦ rowB i * colSign y
  obtain ⟨hA_supp, hA_row, hA_hi, hA_lo⟩ :=
    rankOne_sign_of_col_bounds hk rowA hj_ne hj_act hj'_act
      (fun h hh ↦ by
        have hhb : h ≠ b := fun heq ↦ hb_j (heq ▸ hh)
        dsimp [rowA]; by_cases hha : h = a <;> simp [hha, hhb])
      (fun ℓ hℓ ↦ by
        have hℓa : ℓ ≠ a := fun heq ↦ hℓ (heq ▸ ha_j)
        dsimp [rowA]; by_cases hℓb : ℓ = b
        · rw [ite_eq_right hℓa, ite_eq_left hℓb]; exact div_nonneg hqa_pos.le hqb_pos.le
        · rw [ite_eq_right hℓa, ite_eq_right hℓb])
      (fun h hh ↦ by
        have hha : h ≠ a := fun heq ↦ ha_j' (heq ▸ hh)
        dsimp [rowA]; by_cases hhb : h = b
        · rw [ite_eq_right hha, ite_eq_left hhb]; exact div_nonneg hqa_pos.le hqb_pos.le
        · rw [ite_eq_right hha, ite_eq_right hhb])
      (fun ℓ hℓ ↦ by
        have hℓb : ℓ ≠ b := fun heq ↦ hℓ (heq ▸ hb_j')
        dsimp [rowA]; by_cases hℓa : ℓ = a <;> simp [hℓa, hℓb])
  obtain ⟨hB_supp, hB_row, hB_hi, hB_lo⟩ :=
    rankOne_sign_of_col_bounds hk rowB hj_ne hj_act hj'_act
      (fun h hh ↦ by
        have hhb : h ≠ b := fun heq ↦ hb_j (heq ▸ hh)
        dsimp [rowB]; by_cases hhc : h = c
        · rw [ite_eq_right hhb, ite_eq_left hhc, neg_nonpos]; exact hqb_pos.le
        · rw [ite_eq_right hhb, ite_eq_right hhc])
      (fun ℓ hℓ ↦ by
        have hℓc : ℓ ≠ c := fun heq ↦ hℓ (heq ▸ hc_j)
        dsimp [rowB]; by_cases hℓb : ℓ = b
        · rw [ite_eq_left hℓb]; exact hq.nonneg c
        · rw [ite_eq_right hℓb, ite_eq_right hℓc])
      (fun h hh ↦ by
        have hhc : h ≠ c := fun heq ↦ hc_j' (heq ▸ hh)
        dsimp [rowB]; by_cases hhb : h = b
        · rw [ite_eq_left hhb]; exact hq.nonneg c
        · rw [ite_eq_right hhb, ite_eq_right hhc])
      (fun ℓ hℓ ↦ by
        have hℓb : ℓ ≠ b := fun heq ↦ hℓ (heq ▸ hb_j')
        dsimp [rowB]; by_cases hℓc : ℓ = c
        · rw [ite_eq_right hℓb, ite_eq_left hℓc, neg_nonpos]; exact hqb_pos.le
        · rw [ite_eq_right hℓb, ite_eq_right hℓc])
  let Δ_ab : ℝ := p b * (q a / q b) - p a
  let Δ_bc : ℝ := q b * p c - q c * p b
  have hΔab_pos : 0 < Δ_ab := by
    have hlt := (isStrictLROrdered_iff.mp hlr).2 a b hab
    dsimp [Δ_ab]
    rw [← mul_div_assoc, sub_pos, lt_div_iff₀ hqb_pos]
    linarith
  have hΔbc_pos : 0 < Δ_bc := by
    have hlt := (isStrictLROrdered_iff.mp hlr).2 b c hbc
    dsimp [Δ_bc]
    linarith
  let lam : ℝ := Δ_ab / Δ_bc
  have hlam_pos : 0 < lam := div_pos hΔab_pos hΔbc_pos
  have hAq : pushforwardDist A q = 0 := by
    ext y
    rw [pushforwardDist_rankOne, sum_mul_ite_two hab_ne q (-1) (q a / q b)]
    have hzero : q a * (-1) + q b * (q a / q b) = 0 := by
      field_simp [hqb_pos.ne']
      ring
    rw [hzero, zero_mul, Pi.zero_apply]
  have hBq : pushforwardDist B q = 0 := by
    ext y
    rw [pushforwardDist_rankOne, sum_mul_ite_two hbc_ne q (q c) (-q b)]
    have hzero : q b * q c + q c * (-q b) = 0 := by ring
    rw [hzero, zero_mul, Pi.zero_apply]
  have hAp : ∀ y, pushforwardDist A p y = Δ_ab * colSign y := by
    intro y
    rw [pushforwardDist_rankOne, sum_mul_ite_two hab_ne p (-1) (q a / q b)]
    dsimp [Δ_ab]
    ring
  have hBp : ∀ y, pushforwardDist B p y = -Δ_bc * colSign y := by
    intro y
    rw [pushforwardDist_rankOne, sum_mul_ite_two hbc_ne p (q c) (-q b)]
    dsimp [Δ_bc]
    ring
  have hlamB_supp : ∀ i y, ¬ IsActiveCol Q y → (lam • B) i y = 0 :=
    fun i y hy ↦ mul_eq_zero_of_right lam (hB_supp i y hy)
  have hlamB_row : ∀ i, ∑ y, (lam • B) i y = 0 := by
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hB_row i, mul_zero]
  have hlamB_hi : ∀ y, IsActiveCol Q y → ∀ h ∈ highSet Q y, (lam • B) h y ≤ 0 := by
    intro y hy h hh
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (hB_hi y hy h hh)
  have hlamB_lo : ∀ y, IsActiveCol Q y → ∀ ℓ ∉ highSet Q y, 0 ≤ (lam • B) ℓ y := by
    intro y hy ℓ hℓ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hlam_pos.le (hB_lo y hy ℓ hℓ)
  have hγA := perturbation_criterion_of_sign hk hε hQ hS hA_supp hA_row hA_hi hA_lo
  have hγB := perturbation_criterion_of_sign hk hε hQ hS hlamB_supp
    hlamB_row hlamB_hi hlamB_lo
  have hopp_p : pushforwardDist (lam • B) p = -pushforwardDist A p := by
    ext y
    rw [pushforwardDist_smul, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hBp y, hAp y]
    have hcancel : lam * -Δ_bc = -Δ_ab := by
      dsimp [lam]
      field_simp [hΔbc_pos.ne']
    rw [← mul_assoc, hcancel, neg_mul]
  have hopp_q : pushforwardDist (lam • B) q = -pushforwardDist A q := by
    rw [pushforwardDist_smul, hBq, smul_zero, hAq, neg_zero]
  have hne_inc : (pushforwardDist A p, pushforwardDist A q) ≠ 0 := by
    intro heq
    have heq_p : pushforwardDist A p = 0 := congrArg Prod.fst heq
    have hp_j := congrFun heq_p j
    rw [hAp j] at hp_j
    dsimp [colSign] at hp_j
    rw [ite_eq_left rfl, mul_one] at hp_j
    exact hΔab_pos.ne' hp_j
  obtain ⟨Q', Q'', hQ', hQ'', hdiff, hne, hmid⟩ :=
    exists_midpoint_perturbations_of_opposite_increments hγA hγB hopp_p hopp_q hne_inc
  refine ⟨j, j', Q', Q'', hj_ne, hj_act, hj'_act,
    not_subset_highSet_of_zigzag_cols hk hε hQLDP hθ₁ hθ₂ haj hbj haj' hbj',
    hQ', hQ'', fun i y hyj hyj' ↦ ?_, hne, hmid⟩
  have hA0 : A i y = 0 := by
    dsimp [A, colSign]
    rw [ite_eq_right hyj, ite_eq_right hyj', mul_zero]
  have hB0 : (lam • B) i y = 0 := by
    change lam * B i y = 0
    dsimp [B, colSign]
    rw [ite_eq_right hyj, ite_eq_right hyj', mul_zero, mul_zero]
  exact hdiff i y hA0 hB0

/-- Any row-stochastic staircase $\varepsilon$-LDP channel ($\varepsilon > 0$) containing a zigzag
configuration induces a non-extreme point of `jointRange ε p q (Fin m)`. -/
theorem HasZigzag.not_mem_extremePoints_jointRange {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hlr : IsStrictLROrdered p q)
    {Q : Fin k → Fin m → ℝ} (hQ : Q ∈ ldpChannelSet (Fin k) (Fin m) ε)
    (hS : IsStaircase ε Q) (hzz : HasZigzag ε Q) :
    (pushforwardDist Q p, pushforwardDist Q q) ∉ extremePoints ℝ (jointRange ε p q (Fin m)) := by
  obtain ⟨_, _, Q', Q'', _, _, _, _, hQ', hQ'', _, hne, hmid⟩ :=
    zigzag_implies_non_extremality hk hε hp hq hlr hQ hS hzz
  exact midpoint_eq_not_extreme
    (mem_jointRange_iff.mpr ⟨Q', hQ', rfl, rfl⟩)
    (mem_jointRange_iff.mpr ⟨Q'', hQ'', rfl, rfl⟩)
    hne hmid

/-- **$3$-cycle implies non-extremality**: under strict extended likelihood-ratio ordering of
$p, q$, any row-stochastic staircase $\varepsilon$-LDP channel ($\varepsilon > 0$) containing a
$3$-cycle configuration admits two distinct feasible channels $Q_1, Q_2$ differing from $Q$ only
in the three $3$-cycle columns whose induced pairs have distinct images and midpoint
$(Q^\top p, Q^\top q)$. -/
theorem three_cycle_implies_non_extremality {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hlr : IsStrictLROrdered p q)
    {Q : Fin k → Fin m → ℝ} (hQ : Q ∈ ldpChannelSet (Fin k) (Fin m) ε)
    (hS : IsStaircase ε Q) (h3c : HasThreeCycle ε Q) :
    ∃ (j₁ j₂ j₃ : Fin m) (Qp Qm : Fin k → Fin m → ℝ),
      (j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃) ∧
      (IsActiveCol Q j₁ ∧ IsActiveCol Q j₂ ∧ IsActiveCol Q j₃) ∧
      ((¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁ ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂) ∧
        ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂ ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁)) ∧
       (¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁ ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₃) ∧
        ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₃ ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₁)) ∧
       (¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂ ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₃) ∧
        ¬ (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₃ ⊆
            @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q j₂))) ∧
      Qp ∈ ldpChannelSet (Fin k) (Fin m) ε ∧
      Qm ∈ ldpChannelSet (Fin k) (Fin m) ε ∧
      (∀ i y, y ≠ j₁ → y ≠ j₂ → y ≠ j₃ → Qp i y = Q i y ∧ Qm i y = Q i y) ∧
      (pushforwardDist Qp p, pushforwardDist Qp q) ≠
        (pushforwardDist Qm p, pushforwardDist Qm q) ∧
      (pushforwardDist Q p, pushforwardDist Q q) =
        (1 / 2 : ℝ) • (pushforwardDist Qp p, pushforwardDist Qp q) +
          (1 / 2 : ℝ) • (pushforwardDist Qm p, pushforwardDist Qm q) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨_, hQLDP⟩ := mem_ldpChannelSet_iff.mp hQ
  obtain ⟨a, b, c, j₁, j₂, j₃, θ₁, θ₂, θ₃, hab, hbc, hj₁₂, hj₁₃, hj₂₃, hθ₁, hθ₂, hθ₃,
    haj₁, hbj₁, hcj₁, haj₂, hbj₂, hcj₂, haj₃, hbj₃, hcj₃⟩ := h3c
  have hqa_pos : 0 < q a := hlr.q_pos_of_lt hp.nonneg hq.nonneg hab
  have hqb_pos : 0 < q b := hlr.q_pos_of_lt hp.nonneg hq.nonneg hbc
  obtain ⟨ha₁, hb₁⟩ := mem_highSet_and_notMem_of_ldp hk hε hQLDP hθ₁ haj₁ hbj₁
  obtain ⟨hc₁, _⟩ := mem_highSet_and_notMem_of_ldp hk hε hQLDP hθ₁ hcj₁ hbj₁
  obtain ⟨hb₂, hc₂⟩ := mem_highSet_and_notMem_of_ldp hk hε hQLDP hθ₂ hbj₂ hcj₂
  obtain ⟨hb₃, ha₃⟩ := mem_highSet_and_notMem_of_ldp hk hε hQLDP hθ₃ hbj₃ haj₃
  have hj₁_act : IsActiveCol Q j₁ := isActiveCol_iff.mpr ⟨a, by rw [haj₁]; positivity⟩
  have hj₂_act : IsActiveCol Q j₂ := isActiveCol_iff.mpr ⟨a, by rw [haj₂]; positivity⟩
  have hj₃_act : IsActiveCol Q j₃ := isActiveCol_iff.mpr ⟨a, by rw [haj₃]; positivity⟩
  let α : Fin k → ℝ := fun i ↦ if i ∈ highSet Q j₁ then 1 else Real.exp (-ε)
  have hα_pos : ∀ i : Fin k, 0 < α i := fun i ↦ by
    dsimp [α]; split_ifs; exacts [zero_lt_one, Real.exp_pos (-ε)]
  have hα_le_one : ∀ i : Fin k, α i ≤ 1 := by
    intro i
    dsimp [α]
    split_ifs
    · exact le_rfl
    · exact Real.exp_le_one_iff.mpr (by linarith)
  have hexp_le_α : ∀ i : Fin k, Real.exp (-ε) ≤ α i := by
    intro i
    dsimp [α]
    split_ifs
    · exact Real.exp_le_one_iff.mpr (by linarith)
    · exact le_rfl
  let qbar : ℝ := ∑ i : Fin k, q i * α i
  let pbar : ℝ := ∑ i : Fin k, p i * α i
  have hqbar_pos : 0 < qbar := by
    have ha_pos : 0 < q a * α a := mul_pos hqa_pos (hα_pos a)
    exact lt_of_lt_of_le ha_pos
      (Finset.single_le_sum (f := fun i ↦ q i * α i)
        (fun i _ ↦ mul_nonneg (hq.nonneg i) (hα_pos i).le) (Finset.mem_univ a))
  let rb : ℝ := p b / q b
  have hcases : ∃ (x : Fin k) (z : Fin m) (lam : ℝ),
      (z = j₂ ∨ z = j₃) ∧ j₁ ≠ z ∧ x ≠ b ∧
      x ∈ highSet Q j₁ ∧ x ∉ highSet Q z ∧ b ∈ highSet Q z ∧
      0 ≤ lam ∧ lam * (q x * rb - p x) = pbar - rb * qbar := by
    by_cases hcase : rb * qbar ≤ pbar
    · let Δ : ℝ := q a * rb - p a
      have hΔ_pos : 0 < Δ := by
        have hlt := (isStrictLROrdered_iff.mp hlr).2 a b hab
        dsimp [Δ, rb]
        rw [← mul_div_assoc, sub_pos, lt_div_iff₀ hqb_pos]
        linarith
      refine ⟨a, j₃, (pbar - rb * qbar) / Δ, Or.inr rfl, hj₁₃, hab.ne,
        ha₁, ha₃, hb₃, div_nonneg (sub_nonneg.mpr hcase) hΔ_pos.le, ?_⟩
      exact div_mul_cancel₀ _ hΔ_pos.ne'
    · push Not at hcase
      let Δ : ℝ := p c - q c * rb
      have hΔ_pos : 0 < Δ := by
        have hlt := (isStrictLROrdered_iff.mp hlr).2 b c hbc
        dsimp [Δ, rb]
        rw [← mul_div_assoc, sub_pos, div_lt_iff₀ hqb_pos]
        linarith
      refine ⟨c, j₂, (rb * qbar - pbar) / Δ, Or.inl rfl, hj₁₂, hbc.ne',
        hc₁, hc₂, hb₂, div_nonneg (sub_nonneg.mpr hcase.le) hΔ_pos.le, ?_⟩
      have hneg : q c * rb - p c = -Δ := by dsimp [Δ]; ring
      rw [hneg, mul_neg, div_mul_cancel₀ _ hΔ_pos.ne']
      ring
  obtain ⟨x, z, lam, hz_mem, hj₁z, hxb, hx_j₁, hx_z, hb_z, hlam_nn, hlam_eq⟩ := hcases
  have hz_act : IsActiveCol Q z := by
    rcases hz_mem with rfl | rfl
    · exact hj₂_act
    · exact hj₃_act
  let colSign : Fin m → ℝ := fun y ↦ if y = j₁ then 1 else if y = z then -1 else 0
  let rowDp : Fin k → ℝ := fun i ↦ if i = b then qbar / q b else 0
  let rowG : Fin k → ℝ := fun i ↦ -α i
  let rowC : Fin k → ℝ := fun i ↦ if i = x then -1 else if i = b then q x / q b else 0
  let Dp : Fin k → Fin m → ℝ := fun i y ↦ rowDp i * colSign y
  let G : Fin k → Fin m → ℝ := fun i y ↦ rowG i * colSign y
  let C : Fin k → Fin m → ℝ := fun i y ↦ rowC i * colSign y
  let Dm : Fin k → Fin m → ℝ := G + lam • C
  obtain ⟨hDp_supp, hDp_row, hDp_hi, hDp_lo⟩ :=
    rankOne_sign_of_col_bounds hk rowDp hj₁z hj₁_act hz_act
      (fun h hh ↦ by
        have hhb : h ≠ b := fun heq ↦ hb₁ (heq ▸ hh)
        dsimp [rowDp]; rw [ite_eq_right hhb])
      (fun ℓ _ ↦ by
        dsimp [rowDp]; by_cases hℓb : ℓ = b
        · rw [ite_eq_left hℓb]; exact div_nonneg hqbar_pos.le hqb_pos.le
        · rw [ite_eq_right hℓb])
      (fun h _ ↦ by
        dsimp [rowDp]; by_cases hhb : h = b
        · rw [ite_eq_left hhb]; exact div_nonneg hqbar_pos.le hqb_pos.le
        · rw [ite_eq_right hhb])
      (fun ℓ hℓ ↦ by
        have hℓb : ℓ ≠ b := fun heq ↦ hℓ (heq ▸ hb_z)
        dsimp [rowDp]; rw [ite_eq_right hℓb])
  obtain ⟨hC_supp, hC_row, hC_hi, hC_lo⟩ :=
    rankOne_sign_of_col_bounds hk rowC hj₁z hj₁_act hz_act
      (fun h hh ↦ by
        have hhb : h ≠ b := fun heq ↦ hb₁ (heq ▸ hh)
        dsimp [rowC]; by_cases hhx : h = x <;> simp [hhx, hhb])
      (fun ℓ hℓ ↦ by
        have hℓx : ℓ ≠ x := fun heq ↦ hℓ (heq ▸ hx_j₁)
        dsimp [rowC]; by_cases hℓb : ℓ = b
        · rw [ite_eq_right hℓx, ite_eq_left hℓb]; exact div_nonneg (hq.nonneg x) hqb_pos.le
        · rw [ite_eq_right hℓx, ite_eq_right hℓb])
      (fun h hh ↦ by
        have hhx : h ≠ x := fun heq ↦ hx_z (heq ▸ hh)
        dsimp [rowC]; by_cases hhb : h = b
        · rw [ite_eq_right hhx, ite_eq_left hhb]; exact div_nonneg (hq.nonneg x) hqb_pos.le
        · rw [ite_eq_right hhx, ite_eq_right hhb])
      (fun ℓ hℓ ↦ by
        have hℓb : ℓ ≠ b := fun heq ↦ hℓ (heq ▸ hb_z)
        dsimp [rowC]; by_cases hℓx : ℓ = x <;> simp [hℓx, hℓb])
  have hDm_hl : ∀ y, IsActiveCol Q y →
      ∀ h ∈ highSet Q y, ∀ ℓ ∉ highSet Q y, Dm h y ≤ Real.exp ε * Dm ℓ y := by
    intro y hy h hh ℓ hℓ
    have hG_hl : G h y ≤ Real.exp ε * G ℓ y := by
      by_cases hy₁ : y = j₁
      · rw [hy₁]
        have hαh : α h = 1 := ite_eq_left (hy₁ ▸ hh)
        have hαℓ : α ℓ = Real.exp (-ε) := ite_eq_right (hy₁ ▸ hℓ)
        dsimp [G, rowG, colSign]
        rw [ite_eq_left rfl, mul_one, mul_one, hαh, hαℓ]
        have hcancel : Real.exp ε * -Real.exp (-ε) = -1 := by
          rw [mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linarith
      · by_cases hyz : y = z
        · rw [hyz]
          dsimp [G, rowG, colSign]
          rw [ite_eq_right hj₁z.symm, ite_eq_left rfl, mul_neg_one, neg_neg,
            mul_neg_one, neg_neg]
          have h1 : α h ≤ 1 := hα_le_one h
          have h2 : 1 ≤ Real.exp ε * α ℓ := by
            calc
              (1 : ℝ) = Real.exp ε * Real.exp (-ε) := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              _ ≤ Real.exp ε * α ℓ :=
                mul_le_mul_of_nonneg_left (hexp_le_α ℓ) (Real.exp_nonneg ε)
          exact h1.trans h2
        · dsimp [G, colSign]
          rw [ite_eq_right hy₁, ite_eq_right hyz, mul_zero, mul_zero, mul_zero]
    have hC_hl : C h y ≤ Real.exp ε * C ℓ y :=
      (hC_hi y hy h hh).trans (mul_nonneg (Real.exp_nonneg ε) (hC_lo y hy ℓ hℓ))
    simp only [Dm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hC_hl hlam_nn
    linarith
  have hDm_supp : ∀ i y, ¬ IsActiveCol Q y → Dm i y = 0 := by
    intro i y hy
    have hy₁ : y ≠ j₁ := fun h ↦ hy (h ▸ hj₁_act)
    have hyz : y ≠ z := fun h ↦ hy (h ▸ hz_act)
    dsimp [Dm, G, C, colSign]
    rw [ite_eq_right hy₁, ite_eq_right hyz, mul_zero, mul_zero, mul_zero, add_zero]
  have hDm_row : ∀ i, ∑ y, Dm i y = 0 := by
    intro i
    simp only [Dm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [rankOne_row_sum_eq_zero rowG hj₁z i, hC_row i, mul_zero, add_zero]
  have hγDp := perturbation_criterion_of_sign hk hε hQ hS hDp_supp hDp_row hDp_hi hDp_lo
  have hγDm := perturbation_criterion_staircase hk hε hQ hS hDm_supp hDm_row hDm_hl
  have hDpq : ∀ y, pushforwardDist Dp q y = qbar * colSign y := by
    intro y
    rw [pushforwardDist_rankOne, sum_mul_ite_one b q (qbar / q b),
      mul_div_cancel₀ _ hqb_pos.ne']
  have hDpp : ∀ y, pushforwardDist Dp p y = (rb * qbar) * colSign y := by
    intro y
    rw [pushforwardDist_rankOne, sum_mul_ite_one b p (qbar / q b)]
    dsimp [rb]
    ring
  have hGq : ∀ y, pushforwardDist G q y = -qbar * colSign y := by
    intro y
    rw [pushforwardDist_rankOne]
    have hsum : ∑ i : Fin k, q i * rowG i = -qbar := by
      simp only [rowG, qbar, mul_neg, Finset.sum_neg_distrib]
    rw [hsum]
  have hGp : ∀ y, pushforwardDist G p y = -pbar * colSign y := by
    intro y
    rw [pushforwardDist_rankOne]
    have hsum : ∑ i : Fin k, p i * rowG i = -pbar := by
      simp only [rowG, pbar, mul_neg, Finset.sum_neg_distrib]
    rw [hsum]
  have hCq : pushforwardDist C q = 0 := by
    ext y
    rw [pushforwardDist_rankOne, sum_mul_ite_two hxb q (-1) (q x / q b)]
    have hzero : q x * (-1) + q b * (q x / q b) = 0 := by
      field_simp [hqb_pos.ne']
      ring
    rw [hzero, zero_mul, Pi.zero_apply]
  have hCp : ∀ y, pushforwardDist C p y = (q x * rb - p x) * colSign y := by
    intro y
    rw [pushforwardDist_rankOne, sum_mul_ite_two hxb p (-1) (q x / q b)]
    dsimp [rb]
    ring
  have hopp_p : pushforwardDist Dm p = -pushforwardDist Dp p := by
    ext y
    simp only [Dm, pushforwardDist_add, pushforwardDist_smul, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, hGp y, hCp y, hDpp y]
    have hlin : -pbar + lam * (q x * rb - p x) = -(rb * qbar) := by linarith
    calc
      -pbar * colSign y + lam * ((q x * rb - p x) * colSign y) =
          (-pbar + lam * (q x * rb - p x)) * colSign y := by ring
      _ = -(rb * qbar) * colSign y := by rw [hlin]
      _ = -(rb * qbar * colSign y) := by ring
  have hopp_q : pushforwardDist Dm q = -pushforwardDist Dp q := by
    ext y
    simp only [Dm, pushforwardDist_add, pushforwardDist_smul, hCq, smul_zero, add_zero,
      Pi.neg_apply, hGq y, hDpq y]
    ring
  have hne_inc : (pushforwardDist Dp p, pushforwardDist Dp q) ≠ 0 := by
    intro heq
    have heq_q : pushforwardDist Dp q = 0 := congrArg Prod.snd heq
    have hq_j₁ := congrFun heq_q j₁
    rw [hDpq j₁] at hq_j₁
    dsimp [colSign] at hq_j₁
    rw [ite_eq_left rfl, mul_one] at hq_j₁
    linarith
  obtain ⟨Qp, Qm, hQp, hQm, hdiff, hne, hmid⟩ :=
    exists_midpoint_perturbations_of_opposite_increments hγDp hγDm hopp_p hopp_q hne_inc
  refine ⟨j₁, j₂, j₃, Qp, Qm, ⟨hj₁₂, hj₁₃, hj₂₃⟩, ⟨hj₁_act, hj₂_act, hj₃_act⟩,
    not_subset_highSet_of_threeCycle_cols hk hε hQLDP hθ₁ hθ₂ hθ₃
      haj₁ hbj₁ hcj₁ haj₂ hbj₂ hcj₂ haj₃ hbj₃ hcj₃,
    hQp, hQm, fun i y hy₁ hy₂ hy₃ ↦ ?_, hne, hmid⟩
  have hyz : y ≠ z := by
    rcases hz_mem with rfl | rfl
    · exact hy₂
    · exact hy₃
  have hDp0 : Dp i y = 0 := by
    dsimp [Dp, colSign]
    rw [ite_eq_right hy₁, ite_eq_right hyz, mul_zero]
  have hDm0 : Dm i y = 0 := by
    dsimp [Dm, G, C, colSign]
    rw [ite_eq_right hy₁, ite_eq_right hyz, mul_zero, mul_zero, mul_zero, add_zero]
  exact hdiff i y hDp0 hDm0

/-- Any row-stochastic staircase $\varepsilon$-LDP channel ($\varepsilon > 0$) containing a
$3$-cycle configuration induces a non-extreme point of `jointRange ε p q (Fin m)`. -/
theorem HasThreeCycle.not_mem_extremePoints_jointRange {k m : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hlr : IsStrictLROrdered p q)
    {Q : Fin k → Fin m → ℝ} (hQ : Q ∈ ldpChannelSet (Fin k) (Fin m) ε)
    (hS : IsStaircase ε Q) (h3c : HasThreeCycle ε Q) :
    (pushforwardDist Q p, pushforwardDist Q q) ∉ extremePoints ℝ (jointRange ε p q (Fin m)) := by
  obtain ⟨_, _, _, Qp, Qm, _, _, _, hQp, hQm, _, hne, hmid⟩ :=
    three_cycle_implies_non_extremality hk hε hp hq hlr hQ hS h3c
  exact midpoint_eq_not_extreme
    (mem_jointRange_iff.mpr ⟨Qp, hQp, rfl, rfl⟩)
    (mem_jointRange_iff.mpr ⟨Qm, hQm, rfl, rfl⟩)
    hne hmid

end PerturbationLemmas

end Papers.arxiv_2606_07443
