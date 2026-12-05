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

public import PaperLib.InformationTheory.Divergence.Contraction.HockeyStick
public import PaperLib.InformationTheory.Renyi.Divergence
public import Papers.arxiv_2606_07443.Defs
public import Papers.arxiv_2606_07443.Reduction

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form $E_\gamma$-Divergence and Rényi Reduction under $\varepsilon$-LDP

This module formalizes the closed-form optimality theory for hockey-stick ($E_\gamma$) divergences
and the monotone $f$-divergence reduction for Rényi divergences under pure $\varepsilon$-local
differential privacy:

1. **Hockey-stick ($E_\gamma$) divergence and Neyman–Pearson characterization**:
   `Papers.arxiv_2606_07443.eGammaDiv`,
   `Papers.arxiv_2606_07443.eGammaDiv_eq_hockeyStickDivReal`,
   `Papers.arxiv_2606_07443.ofReal_eGammaDiv_eq_hockeyStickDiv`,
   `Papers.arxiv_2606_07443.npThresholdSet`, `Papers.arxiv_2606_07443.npThresholdFinset`,
   `Papers.arxiv_2606_07443.eGammaDiv_eq_npThreshold`,
   `Papers.arxiv_2606_07443.sum_compl_npThreshold_eq`,
   `Papers.arxiv_2606_07443.isGreatest_eGammaDiv`, `Papers.arxiv_2606_07443.eGammaDiv_eq_sSup`,
   `Papers.arxiv_2606_07443.eGammaDiv_eq_testing_risk`,
   `Papers.arxiv_2606_07443.eGammaDiv_eq_discreteFDiv_of_ac`,
   `Papers.arxiv_2606_07443.convexOn_eGammaGen`, and `Papers.arxiv_2606_07443.eGammaGen_one`.
2. **Generalized binary mechanism and $E_\gamma$ optimality**:
   `Papers.arxiv_2606_07443.genBinaryMech`,
   `Papers.arxiv_2606_07443.genBinaryMech_mem_ldpChannelSet`,
   `Papers.arxiv_2606_07443.genBinaryMech_eq_sprChannel`,
   `Papers.arxiv_2606_07443.eGammaDiv_pushforward_le`,
   `Papers.arxiv_2606_07443.genBinaryMech_eGammaDiv_eq`,
   `Papers.arxiv_2606_07443.genBinaryMech_isMaxOn_eGammaDiv`,
   `Papers.arxiv_2606_07443.hockeyStickDivReal_pushforward_le`,
   `Papers.arxiv_2606_07443.genBinaryMech_hockeyStickDivReal_eq`, and
   `Papers.arxiv_2606_07443.genBinaryMech_isMaxOn_hockeyStickDivReal`.
3. **Rényi divergence reduction to discrete $f$-divergences**:
   `Papers.arxiv_2606_07443.renyiGen`, `Papers.arxiv_2606_07443.klGen`,
   `Papers.arxiv_2606_07443.convexOn_renyiGen`, `Papers.arxiv_2606_07443.renyiGen_one`,
   `Papers.arxiv_2606_07443.renyiDiv_toPMF_le_iff_discreteFDiv_renyiGen_le`, and
   `Papers.arxiv_2606_07443.klDiv_toPMF_eq_ofReal_discreteFDiv`.

## Main declarations

- `Papers.arxiv_2606_07443.eGammaDiv`,
  `Papers.arxiv_2606_07443.eGammaDiv_eq_hockeyStickDivReal`,
  `Papers.arxiv_2606_07443.npThresholdSet`, `Papers.arxiv_2606_07443.npThresholdFinset`:
  hockey-stick divergence $E_\gamma(P_0 \| P_1)$, its bridge to canonical
  `InformationTheory.hockeyStickDivReal` / `InformationTheory.hockeyStickDiv`, and the
  Neyman–Pearson threshold set $S_\gamma = \{x : \gamma P_1(x) \le P_0(x)\}$.
- `Papers.arxiv_2606_07443.eGammaDiv_eq_npThreshold`,
  `Papers.arxiv_2606_07443.sum_compl_npThreshold_eq`,
  `Papers.arxiv_2606_07443.isGreatest_eGammaDiv`, `Papers.arxiv_2606_07443.eGammaDiv_eq_sSup`,
  `Papers.arxiv_2606_07443.eGammaDiv_eq_testing_risk`,
  `Papers.arxiv_2606_07443.eGammaDiv_eq_discreteFDiv_of_ac`,
  `Papers.arxiv_2606_07443.convexOn_eGammaGen`, `Papers.arxiv_2606_07443.eGammaGen_one`:
  Neyman–Pearson, supremum, testing-risk, and Csiszár $f$-divergence representations of $E_\gamma$.
- `Papers.arxiv_2606_07443.genBinaryMech`,
  `Papers.arxiv_2606_07443.genBinaryMech_mem_ldpChannelSet`,
  `Papers.arxiv_2606_07443.genBinaryMech_eq_sprChannel`,
  `Papers.arxiv_2606_07443.eGammaDiv_pushforward_le`,
  `Papers.arxiv_2606_07443.genBinaryMech_eGammaDiv_eq`,
  `Papers.arxiv_2606_07443.genBinaryMech_isMaxOn_eGammaDiv`,
  `Papers.arxiv_2606_07443.hockeyStickDivReal_pushforward_le`,
  `Papers.arxiv_2606_07443.genBinaryMech_hockeyStickDivReal_eq`,
  `Papers.arxiv_2606_07443.genBinaryMech_isMaxOn_hockeyStickDivReal`: generalized binary mechanism
  $Q_\gamma$, its SPR identification up to output relabeling, the $\varepsilon$-LDP $E_\gamma$
  contraction upper bound, exact attainment, and global optimality (both for `eGammaDiv` and
  `InformationTheory.hockeyStickDivReal`).
- `Papers.arxiv_2606_07443.renyiGen`, `Papers.arxiv_2606_07443.klGen`,
  `Papers.arxiv_2606_07443.convexOn_renyiGen`, `Papers.arxiv_2606_07443.renyiGen_one`,
  `Papers.arxiv_2606_07443.renyiDiv_toPMF_le_iff_discreteFDiv_renyiGen_le`,
  `Papers.arxiv_2606_07443.klDiv_toPMF_eq_ofReal_discreteFDiv`: monotone equivalence between
  Rényi divergence (`InformationTheory.renyiDiv`) and convex $f$-divergences on the joint range,
  together with the $\alpha = 1$ Kullback–Leibler case.

## Source correspondence

From `arXiv:2606.07443v1` (`sections/03_main_results.tex` and
`appendix/D_egamma_proofs.tex`), proved under standard Lean axioms:
- Section 3.3: `eGammaDiv`, `eGammaDiv_eq_hockeyStickDivReal`,
  `npThresholdSet`, `eGammaDiv_eq_testing_risk`, `genBinaryMech`, `eGammaDiv_pushforward_le`,
  `genBinaryMech_eGammaDiv_eq`, `genBinaryMech_isMaxOn_eGammaDiv`,
  `hockeyStickDivReal_pushforward_le`, `genBinaryMech_hockeyStickDivReal_eq`,
  `genBinaryMech_isMaxOn_hockeyStickDivReal`.
- Appendix D: `eGammaDiv_eq_npThreshold`, `sum_compl_npThreshold_eq`.
- Section 3.4:
  `renyiGen`, `klGen`, `convexOn_renyiGen`, `renyiDiv_toPMF_le_iff_discreteFDiv_renyiGen_le`,
  `klDiv_toPMF_eq_ofReal_discreteFDiv`.

## Implementation notes

- On the reduced LR-sorted alphabet (no $(0, 0)$ zero-mass symbols, matching Section 2), because
  `LRPartition` orders blocks from lowest to highest likelihood ratio while `genBinaryMech` places
  $S_\gamma$ on output `0`, `genBinaryMech` coincides with `sprChannel` up to swapping outputs `0`
  and `1` (`IsRelabeledZeroPadded`).
- For probability distributions and $\gamma \ge 1$, `eGammaDiv` coincides with
  `InformationTheory.hockeyStickDivReal` (`eGammaDiv_eq_hockeyStickDivReal`).

## Formalization Notes

None.
-/

public section

namespace InformationTheory
export PaperLib.InformationTheory (hockeyStickDivReal hockeyStickDiv)
end InformationTheory

namespace Papers.arxiv_2606_07443

open scoped BigOperators ENNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

section EGammaDivergence

variable {X : Type*}

/-- The hockey-stick ($E_\gamma$) divergence
$E_\gamma(P_0 \| P_1) = \sum_{x \in X} \max(0, P_0(x) - \gamma P_1(x))$ on a finite alphabet $X$.
-/
def eGammaDiv [Fintype X] (γ : ℝ) (P₀ P₁ : X → ℝ) : ℝ :=
  ∑ x : X, max 0 (P₀ x - γ * P₁ x)

/-- Unfolding formula for `Papers.arxiv_2606_07443.eGammaDiv`. -/
lemma eGammaDiv_def [Fintype X] (γ : ℝ) (P₀ P₁ : X → ℝ) :
    eGammaDiv γ P₀ P₁ = ∑ x : X, max 0 (P₀ x - γ * P₁ x) := by rfl

/-- Pointwise sum evaluation of `Papers.arxiv_2606_07443.eGammaDiv`. -/
@[simp, grind =]
lemma eGammaDiv_apply [Fintype X] (γ : ℝ) (P₀ P₁ : X → ℝ) :
    eGammaDiv γ P₀ P₁ = ∑ x : X, max 0 (P₀ x - γ * P₁ x) := by rfl

/-- Nonnegativity of `eGammaDiv`. -/
lemma eGammaDiv_nonneg [Fintype X] (γ : ℝ) (P₀ P₁ : X → ℝ) : 0 ≤ eGammaDiv γ P₀ P₁ := by
  rw [eGammaDiv_def]
  exact Finset.sum_nonneg fun x _ ↦ le_max_left 0 _

/-- Exact bridge between `eGammaDiv` and canonical `InformationTheory.hockeyStickDivReal` for
probability distributions $P_0, P_1$ and $\gamma \ge 1$. -/
theorem eGammaDiv_eq_hockeyStickDivReal [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {γ : ℝ} (hγ : 1 ≤ γ) {P₀ P₁ : X → ℝ}
    (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁) :
    eGammaDiv γ P₀ P₁ =
      InformationTheory.hockeyStickDivReal γ hP₀.toPMF.toMeasure hP₁.toPMF.toMeasure := by
  rw [PaperLib.InformationTheory.hockeyStickDivReal_pmf_eq_sum_sub_of_one_le _ _ hγ,
    eGammaDiv_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [IsProbDist.toPMF_apply, IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hP₀.nonneg x),
    ENNReal.toReal_ofReal (hP₁.nonneg x), max_comm]

/-- Exact bridge between `ENNReal.ofReal (eGammaDiv γ P₀ P₁)` and canonical
`InformationTheory.hockeyStickDiv` for probability distributions $P_0, P_1$ and $\gamma \ge 1$. -/
theorem ofReal_eGammaDiv_eq_hockeyStickDiv [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {γ : ℝ} (hγ : 1 ≤ γ) {P₀ P₁ : X → ℝ}
    (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁) :
    ENNReal.ofReal (eGammaDiv γ P₀ P₁) =
      InformationTheory.hockeyStickDiv γ hP₀.toPMF.toMeasure hP₁.toPMF.toMeasure := by
  rw [PaperLib.InformationTheory.hockeyStickDiv_def, eGammaDiv_eq_hockeyStickDivReal hγ hP₀ hP₁]

/-- The Neyman–Pearson threshold set $S_\gamma = \{x \in X : \gamma P_1(x) \le P_0(x)\}$. -/
def npThresholdSet (γ : ℝ) (P₀ P₁ : X → ℝ) : Set X :=
  {x : X | γ * P₁ x ≤ P₀ x}

/-- Unfolding formula for `Papers.arxiv_2606_07443.npThresholdSet`. -/
lemma npThresholdSet_def (γ : ℝ) (P₀ P₁ : X → ℝ) :
    npThresholdSet γ P₀ P₁ = {x : X | γ * P₁ x ≤ P₀ x} := by rfl

/-- Membership characterization for `Papers.arxiv_2606_07443.npThresholdSet`. -/
@[simp, grind =]
lemma mem_npThresholdSet_iff {γ : ℝ} {P₀ P₁ : X → ℝ} {x : X} :
    x ∈ npThresholdSet γ P₀ P₁ ↔ γ * P₁ x ≤ P₀ x := by rfl

/-- The Neyman–Pearson threshold finset $S_\gamma = \{x \in X : \gamma P_1(x) \le P_0(x)\}$ on a
finite alphabet $X$. -/
def npThresholdFinset [Fintype X] (γ : ℝ) (P₀ P₁ : X → ℝ)
    [DecidablePred (fun x ↦ γ * P₁ x ≤ P₀ x)] : Finset X :=
  Finset.univ.filter (fun x ↦ γ * P₁ x ≤ P₀ x)

/-- Unfolding formula for `Papers.arxiv_2606_07443.npThresholdFinset`. -/
lemma npThresholdFinset_def [Fintype X] (γ : ℝ) (P₀ P₁ : X → ℝ)
    [DecidablePred (fun x ↦ γ * P₁ x ≤ P₀ x)] :
    npThresholdFinset γ P₀ P₁ = Finset.univ.filter (fun x ↦ γ * P₁ x ≤ P₀ x) := by rfl

/-- Membership characterization for `Papers.arxiv_2606_07443.npThresholdFinset`. -/
@[simp, grind =]
lemma mem_npThresholdFinset_iff [Fintype X] {γ : ℝ} {P₀ P₁ : X → ℝ}
    [DecidablePred (fun x ↦ γ * P₁ x ≤ P₀ x)] {x : X} :
    x ∈ npThresholdFinset γ P₀ P₁ ↔ γ * P₁ x ≤ P₀ x := by
  simp [npThresholdFinset_def]

/-- Neyman–Pearson threshold identity:
$E_\gamma(P_0 \| P_1) = P_0(S_\gamma) - \gamma P_1(S_\gamma)$. -/
theorem eGammaDiv_eq_npThreshold [Fintype X] (γ : ℝ) (P₀ P₁ : X → ℝ)
    [DecidablePred (fun x ↦ γ * P₁ x ≤ P₀ x)] :
    eGammaDiv γ P₀ P₁ =
      (∑ x ∈ Finset.univ.filter (fun x ↦ γ * P₁ x ≤ P₀ x), P₀ x) -
        γ * (∑ x ∈ Finset.univ.filter (fun x ↦ γ * P₁ x ≤ P₀ x), P₁ x) := by
  rw [eGammaDiv_def]
  have hterm : ∀ x : X,
      max 0 (P₀ x - γ * P₁ x) = if γ * P₁ x ≤ P₀ x then P₀ x - γ * P₁ x else 0 := by
    intro x
    by_cases hx : γ * P₁ x ≤ P₀ x
    · rw [ite_eq_left hx, max_eq_right (sub_nonneg.mpr hx)]
    · rw [ite_eq_right hx, max_eq_left (sub_nonpos.mpr (le_of_not_ge hx))]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Complement threshold identity for probability distributions $P_0, P_1$:
$P_0(S_\gamma^c) - \gamma P_1(S_\gamma^c) = (1 - \gamma) - E_\gamma(P_0 \| P_1)$. -/
theorem sum_compl_npThreshold_eq [Fintype X] [DecidableEq X] (γ : ℝ) {P₀ P₁ : X → ℝ}
    [DecidablePred (fun x ↦ γ * P₁ x ≤ P₀ x)]
    (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁) :
    (∑ x ∈ (Finset.univ.filter (fun x ↦ γ * P₁ x ≤ P₀ x))ᶜ, P₀ x) -
        γ * (∑ x ∈ (Finset.univ.filter (fun x ↦ γ * P₁ x ≤ P₀ x))ᶜ, P₁ x) =
      (1 - γ) - eGammaDiv γ P₀ P₁ := by
  set S := Finset.univ.filter (fun x ↦ γ * P₁ x ≤ P₀ x)
  have h0 : ∑ x ∈ S, P₀ x + ∑ x ∈ Sᶜ, P₀ x = 1 := by
    rw [Finset.sum_add_sum_compl, hP₀.sum_eq_one]
  have h1 : ∑ x ∈ S, P₁ x + ∑ x ∈ Sᶜ, P₁ x = 1 := by
    rw [Finset.sum_add_sum_compl, hP₁.sum_eq_one]
  have hE := eGammaDiv_eq_npThreshold γ P₀ P₁
  change eGammaDiv γ P₀ P₁ = ∑ x ∈ S, P₀ x - γ * ∑ x ∈ S, P₁ x at hE
  change (∑ x ∈ Sᶜ, P₀ x) - γ * (∑ x ∈ Sᶜ, P₁ x) = (1 - γ) - eGammaDiv γ P₀ P₁
  rw [hE]
  have h0' : ∑ x ∈ Sᶜ, P₀ x = 1 - ∑ x ∈ S, P₀ x := by linarith
  have h1' : ∑ x ∈ Sᶜ, P₁ x = 1 - ∑ x ∈ S, P₁ x := by linarith
  rw [h0', h1']
  ring

/-- The Neyman–Pearson value `eGammaDiv γ P₀ P₁` is the greatest value of
$P_0(A) - \gamma P_1(A)$ over all subsets $A \subseteq X$. -/
theorem isGreatest_eGammaDiv [Fintype X] (γ : ℝ) (P₀ P₁ : X → ℝ) :
    IsGreatest (Set.range fun A : Finset X ↦ (∑ x ∈ A, P₀ x) - γ * (∑ x ∈ A, P₁ x))
      (eGammaDiv γ P₀ P₁) := by
  classical
  refine ⟨⟨npThresholdFinset γ P₀ P₁, ?_⟩, ?_⟩
  · exact (eGammaDiv_eq_npThreshold γ P₀ P₁).symm
  · rintro _ ⟨A, rfl⟩
    dsimp only
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, eGammaDiv_def]
    calc
      ∑ x ∈ A, (P₀ x - γ * P₁ x) ≤ ∑ x ∈ A, max 0 (P₀ x - γ * P₁ x) :=
        Finset.sum_le_sum fun x _ ↦ le_max_right 0 _
      _ ≤ ∑ x : X, max 0 (P₀ x - γ * P₁ x) :=
        Finset.sum_le_univ_sum_of_nonneg fun x ↦ le_max_left 0 _

/-- Supremum characterization of $E_\gamma$-divergence:
$E_\gamma(P_0 \| P_1) = \sup_{A \subseteq X} (P_0(A) - \gamma P_1(A))$. -/
theorem eGammaDiv_eq_sSup [Fintype X] (γ : ℝ) (P₀ P₁ : X → ℝ) :
    eGammaDiv γ P₀ P₁ =
      sSup (Set.range fun A : Finset X ↦ (∑ x ∈ A, P₀ x) - γ * (∑ x ∈ A, P₁ x)) :=
  (isGreatest_eGammaDiv γ P₀ P₁).csSup_eq.symm

/-- Binary hypothesis-testing risk representation when $P_0$ is a probability distribution:
$E_\gamma(P_0 \| P_1) = 1 - \inf_{A \subseteq X} (P_0(A^c) + \gamma P_1(A))$. -/
theorem eGammaDiv_eq_testing_risk [Fintype X] [DecidableEq X] (γ : ℝ) {P₀ P₁ : X → ℝ}
    (hP₀ : IsProbDist P₀) :
    eGammaDiv γ P₀ P₁ =
      1 - sInf (Set.range fun A : Finset X ↦ (∑ x ∈ Aᶜ, P₀ x) + γ * (∑ x ∈ A, P₁ x)) := by
  have hrewrite : ∀ A : Finset X,
      (∑ x ∈ Aᶜ, P₀ x) + γ * (∑ x ∈ A, P₁ x) = 1 - ((∑ x ∈ A, P₀ x) - γ * (∑ x ∈ A, P₁ x)) := by
    intro A
    have hsum : ∑ x ∈ A, P₀ x + ∑ x ∈ Aᶜ, P₀ x = 1 := by
      rw [Finset.sum_add_sum_compl, hP₀.sum_eq_one]
    linarith
  have hleast :
      IsLeast (Set.range fun A : Finset X ↦ (∑ x ∈ Aᶜ, P₀ x) + γ * (∑ x ∈ A, P₁ x))
        (1 - eGammaDiv γ P₀ P₁) := by
    obtain ⟨⟨A₀, hA₀⟩, hmax⟩ := isGreatest_eGammaDiv γ P₀ P₁
    refine ⟨⟨A₀, ?_⟩, ?_⟩
    · dsimp only at hA₀ ⊢
      rw [hrewrite A₀, hA₀]
    · rintro _ ⟨A, rfl⟩
      dsimp only
      rw [hrewrite A]
      exact sub_le_sub_left (hmax ⟨A, rfl⟩) 1
  rw [hleast.csInf_eq]
  ring

/-- When $P_1$ is nonnegative and $P_0 \ll P_1$, `eGammaDiv γ P₀ P₁` coincides with the
discrete $f$-divergence generated by $t \mapsto \max(0, t - \gamma)$. -/
theorem eGammaDiv_eq_discreteFDiv_of_ac [Fintype X] (γ : ℝ) {P₀ P₁ : X → ℝ}
    (hP₁ : ∀ x, 0 ≤ P₁ x) (hac : ∀ x, P₁ x = 0 → P₀ x = 0) :
    eGammaDiv γ P₀ P₁ = discreteFDiv (fun t ↦ max 0 (t - γ)) P₀ P₁ := by
  rw [eGammaDiv_def, discreteFDiv_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : P₁ x = 0
  · rw [ite_eq_left hx, hx, hac x hx]
    simp
  · rw [ite_eq_right hx]
    have hx_pos : 0 < P₁ x := lt_of_le_of_ne (hP₁ x) (Ne.symm hx)
    rw [mul_max_of_nonneg _ _ hx_pos.le, mul_zero, mul_sub, mul_div_cancel₀ _ hx_pos.ne',
      mul_comm (P₁ x) γ]

/-- Convexity of the hockey-stick generator $t \mapsto \max(0, t - \gamma)$ on $[0, \infty)$. -/
theorem convexOn_eGammaGen (γ : ℝ) : ConvexOn ℝ (Set.Ici 0) (fun t ↦ max 0 (t - γ)) := by
  refine (convexOn_const (0 : ℝ) (convex_Ici 0)).sup ?_
  refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h : a * x + b * y - γ = a * (x - γ) + b * (y - γ) := by
    calc
      a * x + b * y - γ = a * x + b * y - (a + b) * γ := by rw [hab, one_mul]
      _ = a * (x - γ) + b * (y - γ) := by ring
  exact le_of_eq h

/-- Normalization of the hockey-stick generator at $t = 1$ for $\gamma \ge 1$. -/
theorem eGammaGen_one {γ : ℝ} (hγ : 1 ≤ γ) : max 0 (1 - γ) = 0 :=
  max_eq_left (sub_nonpos.mpr hγ)

end EGammaDivergence

section GeneralizedBinaryMechanism

variable {X Y : Type*}

/-- The generalized binary mechanism $Q_\gamma : X \to \mathrm{Fin}\,2 \to \mathbb{R}$, applying
binary randomized response to the indicator of the Neyman–Pearson threshold set
$S_\gamma = \{x \in X : \gamma P_1(x) \le P_0(x)\}$. -/
noncomputable def genBinaryMech (ε γ : ℝ) (P₀ P₁ : X → ℝ) (x : X) (j : Fin 2) : ℝ :=
  if j = 0 then
    if γ * P₁ x ≤ P₀ x then Real.exp ε / (1 + Real.exp ε) else 1 / (1 + Real.exp ε)
  else
    if γ * P₁ x ≤ P₀ x then 1 / (1 + Real.exp ε) else Real.exp ε / (1 + Real.exp ε)

/-- Unfolding formula for `Papers.arxiv_2606_07443.genBinaryMech`. -/
lemma genBinaryMech_def (ε γ : ℝ) (P₀ P₁ : X → ℝ) :
    genBinaryMech ε γ P₀ P₁ = fun x j ↦
      if j = 0 then
        if γ * P₁ x ≤ P₀ x then Real.exp ε / (1 + Real.exp ε) else 1 / (1 + Real.exp ε)
      else
        if γ * P₁ x ≤ P₀ x then 1 / (1 + Real.exp ε) else Real.exp ε / (1 + Real.exp ε) := by
  rfl

/-- Evaluation of `genBinaryMech` at output `0`. -/
@[simp, grind =]
lemma genBinaryMech_apply_zero (ε γ : ℝ) (P₀ P₁ : X → ℝ) (x : X) :
    genBinaryMech ε γ P₀ P₁ x 0 =
      if γ * P₁ x ≤ P₀ x then Real.exp ε / (1 + Real.exp ε) else 1 / (1 + Real.exp ε) := by
  simp [genBinaryMech_def]

/-- Evaluation of `genBinaryMech` at output `1`. -/
@[simp, grind =]
lemma genBinaryMech_apply_one (ε γ : ℝ) (P₀ P₁ : X → ℝ) (x : X) :
    genBinaryMech ε γ P₀ P₁ x 1 =
      if γ * P₁ x ≤ P₀ x then 1 / (1 + Real.exp ε) else Real.exp ε / (1 + Real.exp ε) := by
  simp [genBinaryMech_def]

/-- Complement relation $Q_\gamma(1 \mid x) = 1 - Q_\gamma(0 \mid x)$. -/
lemma genBinaryMech_one_sub_zero (ε γ : ℝ) (P₀ P₁ : X → ℝ) (x : X) :
    1 - genBinaryMech ε γ P₀ P₁ x 0 = genBinaryMech ε γ P₀ P₁ x 1 := by
  have hden : 1 + Real.exp ε ≠ 0 := by positivity
  rw [genBinaryMech_apply_zero, genBinaryMech_apply_one]
  split_ifs <;> field_simp [hden] <;> ring

/-- For $\varepsilon \ge 0$, the generalized binary mechanism belongs to
`ldpChannelSet X (Fin 2) ε`. -/
theorem genBinaryMech_mem_ldpChannelSet {ε : ℝ} (hε : 0 ≤ ε) (γ : ℝ) (P₀ P₁ : X → ℝ) :
    genBinaryMech ε γ P₀ P₁ ∈ ldpChannelSet X (Fin 2) ε := by
  have hden_pos : 0 < 1 + Real.exp ε := by positivity
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [mem_ldpChannelSet_iff]
  refine ⟨?_, ?_⟩
  · rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x j ↦ ?_, fun x ↦ ?_⟩
    · have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hj with rfl | rfl
      · rw [genBinaryMech_apply_zero]
        split_ifs <;> positivity
      · rw [genBinaryMech_apply_one]
        split_ifs <;> positivity
    · rw [Fin.sum_univ_two, genBinaryMech_apply_zero, genBinaryMech_apply_one]
      split_ifs
      · field_simp [hden_pos.ne']
        ring
      · field_simp [hden_pos.ne']
  · rw [isLDPChannel_iff]
    intro x x' j
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rw [genBinaryMech_apply_zero, genBinaryMech_apply_zero]
      split_ifs
      · rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right
          (le_mul_of_one_le_left (Real.exp_nonneg ε) hexp_ge) hden_pos.le
      · rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
      · rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        calc
          (1 : ℝ) ≤ Real.exp ε * 1 := by linarith
          _ ≤ Real.exp ε * Real.exp ε := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_nonneg ε)
      · rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    · rw [genBinaryMech_apply_one, genBinaryMech_apply_one]
      split_ifs
      · rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
      · rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        calc
          (1 : ℝ) ≤ Real.exp ε * 1 := by linarith
          _ ≤ Real.exp ε * Real.exp ε := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_nonneg ε)
      · rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
      · rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right
          (le_mul_of_one_le_left (Real.exp_nonneg ε) hexp_ge) hden_pos.le

private lemma npThreshold_upward_closed {k : ℕ} {P₀ P₁ : Fin k → ℝ} (γ : ℝ)
    (hP₀ : ∀ i, 0 ≤ P₀ i) (hP₁ : ∀ i, 0 ≤ P₁ i)
    (hnz : ∀ i, P₀ i ≠ 0 ∨ P₁ i ≠ 0) (hsrt : IsLRSorted P₀ P₁)
    {i j : Fin k} (hij : i < j) (hi : γ * P₁ i ≤ P₀ i) : γ * P₁ j ≤ P₀ j := by
  rw [isLRSorted_iff] at hsrt
  rcases eq_or_lt_of_le (hP₁ i) with h1i | h1i_pos
  · have h0i_ne : P₀ i ≠ 0 := (hnz i).resolve_right (not_not.mpr h1i.symm)
    have h0i_pos : 0 < P₀ i := lt_of_le_of_ne (hP₀ i) h0i_ne.symm
    have hle := hsrt i j hij
    rw [← h1i, mul_zero] at hle
    have h1j : P₁ j = 0 := by nlinarith [hP₁ j]
    rw [h1j, mul_zero]
    exact hP₀ j
  · have hmul1 : (γ * P₁ i) * P₁ j ≤ P₀ i * P₁ j :=
      mul_le_mul_of_nonneg_right hi (hP₁ j)
    have hmul2 : P₀ i * P₁ j ≤ P₀ j * P₁ i := hsrt i j hij
    have hle : (γ * P₁ j) * P₁ i ≤ P₀ j * P₁ i := by linarith
    exact le_of_mul_le_mul_right hle h1i_pos

/-- On a reduced LR-sorted alphabet `Fin k` (no symbol with $P_0(i) = P_1(i) = 0$) where the
Neyman–Pearson threshold set $S_\gamma$ is neither empty nor `Set.univ`, `genBinaryMech` is
an SPR mechanism up to swapping the two binary outputs. -/
theorem genBinaryMech_eq_sprChannel {k : ℕ} (ε γ : ℝ) {P₀ P₁ : Fin k → ℝ}
    (hP₀ : ∀ i, 0 ≤ P₀ i) (hP₁ : ∀ i, 0 ≤ P₁ i)
    (hnz : ∀ i, P₀ i ≠ 0 ∨ P₁ i ≠ 0) (hsrt : IsLRSorted P₀ P₁)
    (hne_empty : (npThresholdSet γ P₀ P₁).Nonempty)
    (hne_univ : npThresholdSet γ P₀ P₁ ≠ Set.univ) :
    ∃ π : LRPartition k 2,
      (∀ x j, genBinaryMech ε γ P₀ P₁ x j = sprChannel ε π x (Equiv.swap (0 : Fin 2) 1 j)) ∧
      IsRelabeledZeroPadded (sprChannel ε π) (genBinaryMech ε γ P₀ P₁) := by
  classical
  let B₀ : Finset (Fin k) := (npThresholdFinset γ P₀ P₁)ᶜ
  let B₁ : Finset (Fin k) := npThresholdFinset γ P₀ P₁
  have hB₁_ne : B₁.Nonempty := by
    obtain ⟨x, hx⟩ := hne_empty
    exact ⟨x, mem_npThresholdFinset_iff.mpr (mem_npThresholdSet_iff.mp hx)⟩
  have hB₀_ne : B₀.Nonempty := by
    have hsub : ∃ x : Fin k, x ∉ npThresholdSet γ P₀ P₁ := by
      by_contra! hall
      apply hne_univ
      ext x
      exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ hall x⟩
    obtain ⟨x, hx⟩ := hsub
    refine ⟨x, Finset.mem_compl.mpr ?_⟩
    simpa [mem_npThresholdFinset_iff, mem_npThresholdSet_iff] using hx
  have hB₁_int : ∃ a b : Fin k, a ≤ b ∧ B₁ = Finset.Icc a b := by
    have hcontig : IsLRContiguous (B₁ : Set (Fin k)) := by
      rw [isLRContiguous_iff]
      intro a ha b c _ hab _
      simp only [Finset.mem_coe, B₁, mem_npThresholdFinset_iff] at ha ⊢
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact ha
      · exact npThreshold_upward_closed γ hP₀ hP₁ hnz hsrt hlt ha
    obtain ⟨a, b, hab, hset⟩ :=
      (isLRContiguous_iff_exists_Icc (Finset.coe_nonempty.mpr hB₁_ne)).mp hcontig
    refine ⟨a, b, hab, ?_⟩
    ext x
    have hx := Set.ext_iff.mp hset x
    simpa using hx
  have hB₀_int : ∃ a b : Fin k, a ≤ b ∧ B₀ = Finset.Icc a b := by
    have hcontig : IsLRContiguous (B₀ : Set (Fin k)) := by
      rw [isLRContiguous_iff]
      intro a _ b c hc _ hbc
      simp only [Finset.mem_coe, B₀, Finset.mem_compl, mem_npThresholdFinset_iff] at hc ⊢
      rcases eq_or_lt_of_le hbc with rfl | hlt
      · exact hc
      · intro hb
        exact hc (npThreshold_upward_closed γ hP₀ hP₁ hnz hsrt hlt hb)
    obtain ⟨a, b, hab, hset⟩ :=
      (isLRContiguous_iff_exists_Icc (Finset.coe_nonempty.mpr hB₀_ne)).mp hcontig
    refine ⟨a, b, hab, ?_⟩
    ext x
    have hx := Set.ext_iff.mp hset x
    simpa using hx
  let π : LRPartition k 2 :=
    { block j := if j = 0 then B₀ else B₁
      nonempty j := by fin_cases j <;> simp [hB₀_ne, hB₁_ne]
      interval j := by fin_cases j <;> simp [hB₀_int, hB₁_int]
      ordered j₁ j₂ hlt x hx y hy := by
        have hj₁ : j₁ = 0 := by omega
        have hj₂ : j₂ = 1 := by omega
        subst hj₁ hj₂
        simp only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at hx hy
        have hx' : ¬ γ * P₁ x ≤ P₀ x := by simpa [B₀, mem_npThresholdFinset_iff] using hx
        have hy' : γ * P₁ y ≤ P₀ y := by simpa [B₁, mem_npThresholdFinset_iff] using hy
        by_contra! hle
        rcases eq_or_lt_of_le hle with rfl | hgt
        · exact hx' hy'
        · exact hx' (npThreshold_upward_closed γ hP₀ hP₁ hnz hsrt hgt hy')
      cover x := by
        by_cases hx : x ∈ B₁
        · exact ⟨1, by simp [hx]⟩
        · have hx' : ¬ γ * P₁ x ≤ P₀ x := by
            simpa [B₁, mem_npThresholdFinset_iff] using hx
          exact ⟨0, by simp [B₀, hx']⟩ }
  have heq :
      ∀ x j, genBinaryMech ε γ P₀ P₁ x j = sprChannel ε π x (Equiv.swap (0 : Fin 2) 1 j) := by
    intro x j
    have hcast : Real.exp ε + 2 - 1 = 1 + Real.exp ε := by ring
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rw [genBinaryMech_apply_zero, Equiv.swap_apply_left, sprChannel_apply]
      dsimp [π]
      norm_num
      rw [hcast]
      by_cases hx : γ * P₁ x ≤ P₀ x
      · rw [ite_eq_left hx, ite_eq_left (mem_npThresholdFinset_iff.mpr hx)]
      · rw [ite_eq_right hx, ite_eq_right (by simpa [B₁, mem_npThresholdFinset_iff] using hx),
          one_div]
    · rw [genBinaryMech_apply_one, Equiv.swap_apply_right, sprChannel_apply]
      dsimp [π]
      norm_num
      rw [hcast]
      by_cases hx : γ * P₁ x ≤ P₀ x
      · rw [ite_eq_left hx, ite_eq_right (by simp [B₀, mem_npThresholdFinset_iff, hx]), one_div]
      · rw [ite_eq_right hx, ite_eq_left (by simp [B₀, mem_npThresholdFinset_iff, hx])]
  refine ⟨π, heq, ?_⟩
  rw [isRelabeledZeroPadded_def]
  refine ⟨(Equiv.swap (0 : Fin 2) 1).toEmbedding, fun x j ↦ ?_, fun x y hy ↦ ?_⟩
  · simp only [Equiv.coe_toEmbedding, heq x (Equiv.swap 0 1 j), Equiv.swap_apply_self]
  · exfalso
    exact hy ⟨Equiv.swap (0 : Fin 2) 1 y, by simp⟩

private lemma eGammaDiv_pushforward_upper_aux [Fintype X] [Fintype Y] {ε γ : ℝ}
    (hε : 0 ≤ ε) (hγ : 1 ≤ γ) {P₀ P₁ : X → ℝ} (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁)
    {Q : X → Y → ℝ} (hQ : Q ∈ ldpChannelSet X Y ε) (A : Finset Y) :
    (∑ y ∈ A, pushforwardDist Q P₀ y) - γ * (∑ y ∈ A, pushforwardDist Q P₁ y) ≤
      max 0 (((Real.exp ε - 1) / (Real.exp ε + 1)) * eGammaDiv γ P₀ P₁ +
        (1 - γ) / (Real.exp ε + 1)) := by
  classical
  rw [mem_ldpChannelSet_iff] at hQ
  obtain ⟨x₀, _⟩ := hP₀.exists_pos
  have hX_ne : (Finset.univ : Finset X).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
  let q : X → ℝ := fun x ↦ ∑ y ∈ A, Q x y
  let m : ℝ := Finset.univ.inf' hX_ne q
  let M : ℝ := Finset.univ.sup' hX_ne q
  obtain ⟨x_m, _, hxm⟩ := Finset.exists_mem_eq_inf' hX_ne q
  obtain ⟨x_M, _, hxM⟩ := Finset.exists_mem_eq_sup' hX_ne q
  have hm_nonneg : 0 ≤ m := by
    dsimp only [m]
    rw [hxm]
    exact Finset.sum_nonneg fun y _ ↦ hQ.1.nonneg x_m y
  have hm_le_q : ∀ x : X, m ≤ q x := fun x ↦ Finset.inf'_le q (Finset.mem_univ x)
  have hq_le_M : ∀ x : X, q x ≤ M := fun x ↦ Finset.le_sup' q (Finset.mem_univ x)
  have hM_le_m : M ≤ Real.exp ε * m := by
    dsimp only [M, m]
    rw [hxM, hxm]
    simp only [q, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦ (isLDPChannel_iff.mp hQ.2) x_M x_m y
  have h1m_le_1M : 1 - m ≤ Real.exp ε * (1 - M) := by
    have hcomp : ∀ x : X, 1 - q x = ∑ y ∈ Aᶜ, Q x y := by
      intro x
      have htot : ∑ y ∈ A, Q x y + ∑ y ∈ Aᶜ, Q x y = 1 := by
        rw [Finset.sum_add_sum_compl, hQ.1.sum_eq_one x]
      dsimp [q]
      linarith
    dsimp only [m, M]
    rw [hxm, hxM, hcomp x_m, hcomp x_M, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦ (isLDPChannel_iff.mp hQ.2) x_m x_M y
  set S := Finset.univ.filter (fun x : X ↦ γ * P₁ x ≤ P₀ x)
  set E := eGammaDiv γ P₀ P₁
  have hE_nonneg : 0 ≤ E := eGammaDiv_nonneg γ P₀ P₁
  have hLHS :
      (∑ y ∈ A, pushforwardDist Q P₀ y) - γ * (∑ y ∈ A, pushforwardDist Q P₁ y) =
        ∑ x : X, (P₀ x - γ * P₁ x) * q x := by
    simp only [pushforwardDist_apply, q]
    rw [Finset.sum_comm, Finset.sum_comm (s := A), Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [← Finset.mul_sum]
    ring
  have hsplit :
      ∑ x : X, (P₀ x - γ * P₁ x) * q x ≤ M * E + m * ((1 - γ) - E) := by
    rw [← Finset.sum_add_sum_compl S (fun x ↦ (P₀ x - γ * P₁ x) * q x)]
    have hS :
        ∑ x ∈ S, (P₀ x - γ * P₁ x) * q x ≤ M * ∑ x ∈ S, (P₀ x - γ * P₁ x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hx' : 0 ≤ P₀ x - γ * P₁ x := sub_nonneg.mpr (Finset.mem_filter.mp hx).2
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hq_le_M x) hx'
    have hSc :
        ∑ x ∈ Sᶜ, (P₀ x - γ * P₁ x) * q x ≤ m * ∑ x ∈ Sᶜ, (P₀ x - γ * P₁ x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hx' : P₀ x - γ * P₁ x ≤ 0 := by
        have hnot : ¬ γ * P₁ x ≤ P₀ x := by
          simpa [S, Finset.mem_compl, Finset.mem_filter] using hx
        linarith
      rw [mul_comm m]
      exact mul_le_mul_of_nonpos_left (hm_le_q x) hx'
    have hSE : ∑ x ∈ S, (P₀ x - γ * P₁ x) = E := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      exact (eGammaDiv_eq_npThreshold γ P₀ P₁).symm
    have hScE : ∑ x ∈ Sᶜ, (P₀ x - γ * P₁ x) = (1 - γ) - E := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      exact sum_compl_npThreshold_eq γ hP₀ hP₁
    rw [hSE] at hS
    rw [hScE] at hSc
    linarith
  have hRHS_bound :
      M * E + m * ((1 - γ) - E) ≤
        max 0 (((Real.exp ε - 1) / (Real.exp ε + 1)) * E + (1 - γ) / (Real.exp ε + 1)) := by
    have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
    have hden_pos : 0 < Real.exp ε + 1 := by positivity
    by_cases hsign : (Real.exp ε - 1) * E + (1 - γ) ≤ 0
    · refine le_trans ?_ (le_max_left 0 _)
      have h1 : M * E ≤ (Real.exp ε * m) * E :=
        mul_le_mul_of_nonneg_right hM_le_m hE_nonneg
      have h2 : (Real.exp ε * m) * E + m * ((1 - γ) - E) =
          m * ((Real.exp ε - 1) * E + (1 - γ)) := by ring
      have h3 : m * ((Real.exp ε - 1) * E + (1 - γ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hm_nonneg hsign
      linarith
    · push Not at hsign
      rcases eq_or_lt_of_le hε with rfl | hε_pos
      · simp only [Real.exp_zero, sub_self, zero_mul, zero_add] at hsign
        linarith
      · have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε_pos
        have hsub_pos : 0 < Real.exp ε - 1 := sub_pos.mpr hexp_gt
        have hprod_pos : 0 < (Real.exp ε + 1) * (Real.exp ε - 1) := mul_pos hden_pos hsub_pos
        have hc1_nonneg : 0 ≤ (Real.exp ε - 1) * E + Real.exp ε * (γ - 1) := by nlinarith
        have hc2_nonneg : 0 ≤ (Real.exp ε - 1) * E + (1 - γ) := hsign.le
        have hid :
            ((Real.exp ε + 1) * (Real.exp ε - 1)) * (M * E + m * ((1 - γ) - E)) =
              ((Real.exp ε - 1) * E + Real.exp ε * (γ - 1)) * (M - Real.exp ε * m) +
              ((Real.exp ε - 1) * E + (1 - γ)) * (Real.exp ε * M - m) := by ring
        have ht1 : ((Real.exp ε - 1) * E + Real.exp ε * (γ - 1)) * (M - Real.exp ε * m) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hc1_nonneg (sub_nonpos.mpr hM_le_m)
        have ht2 :
            ((Real.exp ε - 1) * E + (1 - γ)) * (Real.exp ε * M - m) ≤
              ((Real.exp ε - 1) * E + (1 - γ)) * (Real.exp ε - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hc2_nonneg
        have hcomb :
            ((Real.exp ε + 1) * (Real.exp ε - 1)) * (M * E + m * ((1 - γ) - E)) ≤
              ((Real.exp ε - 1) * E + (1 - γ)) * (Real.exp ε - 1) := by linarith
        have hdiv :
            M * E + m * ((1 - γ) - E) ≤
              ((Real.exp ε - 1) * E + (1 - γ)) / (Real.exp ε + 1) := by
          rw [le_div_iff₀ hden_pos]
          nlinarith
        refine le_trans ?_ (le_max_right 0 _)
        calc
          M * E + m * ((1 - γ) - E) ≤ ((Real.exp ε - 1) * E + (1 - γ)) / (Real.exp ε + 1) := hdiv
          _ = ((Real.exp ε - 1) / (Real.exp ε + 1)) * E + (1 - γ) / (Real.exp ε + 1) := by ring
  linarith

/-- **Optimal $E_\gamma$ contraction upper bound**: for any $\gamma \ge 1$, $\varepsilon \ge 0$,
probability distributions $P_0, P_1$ on $X$, and $\varepsilon$-LDP channel $Q$,
$E_\gamma(Q^\top P_0 \| Q^\top P_1) \le
\max\!\left(0, \frac{e^\varepsilon - 1}{e^\varepsilon + 1} E_\gamma(P_0 \| P_1) +
\frac{1 - \gamma}{e^\varepsilon + 1}\right)$. -/
theorem eGammaDiv_pushforward_le [Fintype X] [Fintype Y] {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 1 ≤ γ)
    {P₀ P₁ : X → ℝ} (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁)
    {Q : X → Y → ℝ} (hQ : Q ∈ ldpChannelSet X Y ε) :
    eGammaDiv γ (pushforwardDist Q P₀) (pushforwardDist Q P₁) ≤
      max 0 (((Real.exp ε - 1) / (Real.exp ε + 1)) * eGammaDiv γ P₀ P₁ +
        (1 - γ) / (Real.exp ε + 1)) := by
  classical
  rw [eGammaDiv_eq_npThreshold]
  exact eGammaDiv_pushforward_upper_aux hε hγ hP₀ hP₁ hQ _

/-- Exact $E_\gamma$ value attained by the generalized binary mechanism
`genBinaryMech ε γ P₀ P₁`. -/
theorem genBinaryMech_eGammaDiv_eq [Fintype X] {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 1 ≤ γ)
    {P₀ P₁ : X → ℝ} (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁) :
    eGammaDiv γ (pushforwardDist (genBinaryMech ε γ P₀ P₁) P₀)
        (pushforwardDist (genBinaryMech ε γ P₀ P₁) P₁) =
      max 0 (((Real.exp ε - 1) / (Real.exp ε + 1)) * eGammaDiv γ P₀ P₁ +
        (1 - γ) / (Real.exp ε + 1)) := by
  classical
  refine le_antisymm ?_ ?_
  · exact eGammaDiv_pushforward_le hε hγ hP₀ hP₁ (genBinaryMech_mem_ldpChannelSet hε γ P₀ P₁)
  · set Q := genBinaryMech ε γ P₀ P₁
    set M₀ := pushforwardDist Q P₀
    set M₁ := pushforwardDist Q P₁
    set S := Finset.univ.filter (fun x : X ↦ γ * P₁ x ≤ P₀ x)
    have hden_ne : 1 + Real.exp ε ≠ 0 := by positivity
    have hdiff0 :
        M₀ 0 - γ * M₁ 0 =
          ((Real.exp ε - 1) / (Real.exp ε + 1)) * eGammaDiv γ P₀ P₁ +
            (1 - γ) / (Real.exp ε + 1) := by
      have hexpand : M₀ 0 - γ * M₁ 0 = ∑ x : X, (P₀ x - γ * P₁ x) * Q x 0 := by
        simp only [M₀, M₁, pushforwardDist_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hexpand, ← Finset.sum_add_sum_compl S (fun x ↦ (P₀ x - γ * P₁ x) * Q x 0)]
      have hS_sum :
          ∑ x ∈ S, (P₀ x - γ * P₁ x) * Q x 0 =
            (Real.exp ε / (1 + Real.exp ε)) * eGammaDiv γ P₀ P₁ := by
        have hcongr :
            ∑ x ∈ S, (P₀ x - γ * P₁ x) * Q x 0 =
              ∑ x ∈ S, (P₀ x - γ * P₁ x) * (Real.exp ε / (1 + Real.exp ε)) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx' : γ * P₁ x ≤ P₀ x := (Finset.mem_filter.mp hx).2
          rw [show Q x 0 = genBinaryMech ε γ P₀ P₁ x 0 from rfl,
            genBinaryMech_apply_zero, ite_eq_left hx']
        rw [hcongr, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← eGammaDiv_eq_npThreshold γ P₀ P₁, mul_comm]
      have hSc_sum :
          ∑ x ∈ Sᶜ, (P₀ x - γ * P₁ x) * Q x 0 =
            (1 / (1 + Real.exp ε)) * ((1 - γ) - eGammaDiv γ P₀ P₁) := by
        have hcongr :
            ∑ x ∈ Sᶜ, (P₀ x - γ * P₁ x) * Q x 0 =
              ∑ x ∈ Sᶜ, (P₀ x - γ * P₁ x) * (1 / (1 + Real.exp ε)) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx' : ¬ γ * P₁ x ≤ P₀ x := by
            simpa [S, Finset.mem_compl, Finset.mem_filter] using hx
          rw [show Q x 0 = genBinaryMech ε γ P₀ P₁ x 0 from rfl,
            genBinaryMech_apply_zero, ite_eq_right hx']
        rw [hcongr, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_compl_npThreshold_eq γ hP₀ hP₁, mul_comm]
      rw [hS_sum, hSc_sum]
      field_simp [hden_ne]
      ring
    rw [← hdiff0, eGammaDiv_def, Fin.sum_univ_two]
    exact le_add_of_nonneg_right (le_max_left 0 _)

/-- Global $E_\gamma$-optimality of the generalized binary mechanism over all finite-output
$\varepsilon$-LDP channels `ldpChannelSet X Y ε`. -/
theorem genBinaryMech_isMaxOn_eGammaDiv [Fintype X] [Fintype Y] {ε γ : ℝ}
    (hε : 0 ≤ ε) (hγ : 1 ≤ γ) {P₀ P₁ : X → ℝ} (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁) :
    ∀ Q ∈ ldpChannelSet X Y ε,
      eGammaDiv γ (pushforwardDist Q P₀) (pushforwardDist Q P₁) ≤
        eGammaDiv γ (pushforwardDist (genBinaryMech ε γ P₀ P₁) P₀)
          (pushforwardDist (genBinaryMech ε γ P₀ P₁) P₁) := by
  intro Q hQ
  rw [genBinaryMech_eGammaDiv_eq hε hγ hP₀ hP₁]
  exact eGammaDiv_pushforward_le hε hγ hP₀ hP₁ hQ

/-- `IsMaxOn` formulation of $E_\gamma$-optimality for `genBinaryMech` on binary outputs `Fin 2`. -/
theorem genBinaryMech_isMaxOn_eGammaDiv_finTwo [Fintype X] {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 1 ≤ γ)
    {P₀ P₁ : X → ℝ} (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁) :
    IsMaxOn (fun Q ↦ eGammaDiv γ (pushforwardDist Q P₀) (pushforwardDist Q P₁))
      (ldpChannelSet X (Fin 2) ε) (genBinaryMech ε γ P₀ P₁) :=
  fun Q hQ ↦ genBinaryMech_isMaxOn_eGammaDiv hε hγ hP₀ hP₁ Q hQ

/-- **$\varepsilon$-LDP upper bound (`eq:upper_bound_e_gamma`) in canonical
`InformationTheory.hockeyStickDivReal`**: for every $\varepsilon \ge 0$, $\gamma \ge 1$,
probability distributions $P_0, P_1$ on $X$, and $Q \in \mathcal{Q}_\varepsilon(X, Y)$,
$E_\gamma(Q^\top P_0 \| Q^\top P_1) \le
\max\!\left(0, \frac{e^\varepsilon - 1}{e^\varepsilon + 1} E_\gamma(P_0 \| P_1) +
\frac{1 - \gamma}{e^\varepsilon + 1}\right)$. -/
theorem hockeyStickDivReal_pushforward_le [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 1 ≤ γ) {P₀ P₁ : X → ℝ} (hP₀ : IsProbDist P₀)
    (hP₁ : IsProbDist P₁) {Q : X → Y → ℝ} (hQ : Q ∈ ldpChannelSet X Y ε) :
    InformationTheory.hockeyStickDivReal γ
        (isProbDist_pushforwardDist hP₀ (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure
        (isProbDist_pushforwardDist hP₁ (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure ≤
      max 0 (((Real.exp ε - 1) / (Real.exp ε + 1)) *
          InformationTheory.hockeyStickDivReal γ hP₀.toPMF.toMeasure hP₁.toPMF.toMeasure +
        (1 - γ) / (Real.exp ε + 1)) := by
  have hM₀ := isProbDist_pushforwardDist hP₀ (mem_ldpChannelSet_iff.mp hQ).1
  have hM₁ := isProbDist_pushforwardDist hP₁ (mem_ldpChannelSet_iff.mp hQ).1
  rw [← eGammaDiv_eq_hockeyStickDivReal hγ hM₀ hM₁,
    ← eGammaDiv_eq_hockeyStickDivReal hγ hP₀ hP₁]
  exact eGammaDiv_pushforward_le hε hγ hP₀ hP₁ hQ

/-- Exact `InformationTheory.hockeyStickDivReal` attainment for `genBinaryMech ε γ P₀ P₁`. -/
theorem genBinaryMech_hockeyStickDivReal_eq [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 1 ≤ γ) {P₀ P₁ : X → ℝ}
    (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁) :
    InformationTheory.hockeyStickDivReal γ
        (isProbDist_pushforwardDist hP₀
          (mem_ldpChannelSet_iff.mp
            (genBinaryMech_mem_ldpChannelSet hε γ P₀ P₁)).1).toPMF.toMeasure
        (isProbDist_pushforwardDist hP₁
          (mem_ldpChannelSet_iff.mp
            (genBinaryMech_mem_ldpChannelSet hε γ P₀ P₁)).1).toPMF.toMeasure =
      max 0 (((Real.exp ε - 1) / (Real.exp ε + 1)) *
          InformationTheory.hockeyStickDivReal γ hP₀.toPMF.toMeasure hP₁.toPMF.toMeasure +
        (1 - γ) / (Real.exp ε + 1)) := by
  have hM := (mem_ldpChannelSet_iff.mp (genBinaryMech_mem_ldpChannelSet hε γ P₀ P₁)).1
  rw [← eGammaDiv_eq_hockeyStickDivReal hγ
      (isProbDist_pushforwardDist hP₀ hM) (isProbDist_pushforwardDist hP₁ hM),
    ← eGammaDiv_eq_hockeyStickDivReal hγ hP₀ hP₁]
  exact genBinaryMech_eGammaDiv_eq hε hγ hP₀ hP₁

/-- Global `InformationTheory.hockeyStickDivReal` optimality (`thm:optimal-egamma`) of
`genBinaryMech ε γ P₀ P₁` over all finite-output $\varepsilon$-LDP channels. -/
theorem genBinaryMech_isMaxOn_hockeyStickDivReal [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 1 ≤ γ) {P₀ P₁ : X → ℝ} (hP₀ : IsProbDist P₀)
    (hP₁ : IsProbDist P₁) :
    ∀ (Q : X → Y → ℝ) (hQ : Q ∈ ldpChannelSet X Y ε),
      InformationTheory.hockeyStickDivReal γ
          (isProbDist_pushforwardDist hP₀ (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hP₁ (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure ≤
        InformationTheory.hockeyStickDivReal γ
          (isProbDist_pushforwardDist hP₀
            (mem_ldpChannelSet_iff.mp
              (genBinaryMech_mem_ldpChannelSet hε γ P₀ P₁)).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hP₁
            (mem_ldpChannelSet_iff.mp
              (genBinaryMech_mem_ldpChannelSet hε γ P₀ P₁)).1).toPMF.toMeasure := by
  classical
  intro Q hQ
  have hMb := (mem_ldpChannelSet_iff.mp (genBinaryMech_mem_ldpChannelSet hε γ P₀ P₁)).1
  rw [← eGammaDiv_eq_hockeyStickDivReal hγ
      (isProbDist_pushforwardDist hP₀ (mem_ldpChannelSet_iff.mp hQ).1)
      (isProbDist_pushforwardDist hP₁ (mem_ldpChannelSet_iff.mp hQ).1),
    ← eGammaDiv_eq_hockeyStickDivReal hγ
      (isProbDist_pushforwardDist hP₀ hMb) (isProbDist_pushforwardDist hP₁ hMb)]
  exact genBinaryMech_isMaxOn_eGammaDiv hε hγ hP₀ hP₁ Q hQ

end GeneralizedBinaryMechanism

section RenyiOptimality

variable {X Y : Type*}

/-- Convex $f$-divergence generator corresponding monotonically to Rényi divergence of finite
order $\alpha \ne 1$: $t^\alpha - 1$ for $\alpha > 1$ and $1 - t^\alpha$ for $\alpha < 1$. -/
noncomputable def renyiGen (α t : ℝ) : ℝ :=
  if 1 < α then t ^ α - 1 else 1 - t ^ α

/-- Unfolding formula for `Papers.arxiv_2606_07443.renyiGen`. -/
lemma renyiGen_def (α t : ℝ) :
    renyiGen α t = if 1 < α then t ^ α - 1 else 1 - t ^ α := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.renyiGen`. -/
@[simp, grind =]
lemma renyiGen_apply (α t : ℝ) :
    renyiGen α t = if 1 < α then t ^ α - 1 else 1 - t ^ α := by rfl

/-- Evaluation of `renyiGen α 1`. -/
theorem renyiGen_one (α : ℝ) : renyiGen α 1 = 0 := by
  rw [renyiGen_def]
  split_ifs <;> simp

/-- Convexity of `renyiGen α` on $(0, \infty)$ for every $\alpha > 0$ with $\alpha \ne 1$. -/
theorem convexOn_renyiGen {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    ConvexOn ℝ (Set.Ioi 0) (renyiGen α) := by
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ α) :=
      Real.concaveOn_rpow hα₀.le hlt.le
    have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ 1 - t ^ α) := by
      refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb huv ↦ ?_⟩
      have hc := hconc.2 (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le) ha hb huv
      simp only [smul_eq_mul] at hc ⊢
      linarith
    have hfun : renyiGen α = fun t : ℝ ↦ 1 - t ^ α := by
      ext t
      rw [renyiGen_def, ite_eq_right (not_lt.mpr hlt.le)]
    rw [hfun]
    exact hcvx
  · have hcvx0 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ α) :=
      convexOn_rpow hgt.le
    have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ α - 1) := by
      refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb huv ↦ ?_⟩
      have hc := hcvx0.2 (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le) ha hb huv
      simp only [smul_eq_mul] at hc ⊢
      linarith
    have hfun : renyiGen α = fun t : ℝ ↦ t ^ α - 1 := by
      ext t
      rw [renyiGen_def, ite_eq_left hgt]
    rw [hfun]
    exact hcvx

/-- Convex $f$-divergence generator $t \mapsto t \log t$ for Kullback–Leibler divergence
($\alpha = 1$). -/
noncomputable def klGen (t : ℝ) : ℝ :=
  t * Real.log t

/-- Unfolding formula for `Papers.arxiv_2606_07443.klGen`. -/
lemma klGen_def (t : ℝ) : klGen t = t * Real.log t := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.klGen`. -/
@[simp, grind =]
lemma klGen_apply (t : ℝ) : klGen t = t * Real.log t := by rfl

/-- Evaluation of `klGen 1`. -/
theorem klGen_one : klGen 1 = 0 := by simp

/-- Convexity of `klGen` on $(0, \infty)$. -/
theorem convexOn_klGen : ConvexOn ℝ (Set.Ioi 0) klGen := by
  have hfun : klGen = fun t : ℝ ↦ t * Real.log t := rfl
  rw [hfun]
  exact Real.convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))

/-- Hellinger integral evaluation on `jointRange ε p q Y`. -/
lemma hellingerIntegral_toPMF_eq_ofReal_jointRange [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {α ε : ℝ} (hα₀ : 0 < α)
    {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {u v : Y → ℝ} (huv : (u, v) ∈ jointRange ε p q Y) :
    let hu := (isProbDist_of_mem_jointRange hp hq huv).1
    let hv := (isProbDist_of_mem_jointRange hp hq huv).2
    let H : ℝ := ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < v y), v y * (u y / v y) ^ α
    0 < H ∧ InformationTheory.hellingerIntegral α hu.toPMF.toMeasure hv.toPMF.toMeasure =
      ENNReal.ofReal H := by
  classical
  obtain ⟨Q, hQ, rfl, rfl⟩ := mem_jointRange_iff.mp huv
  rw [mem_ldpChannelSet_iff] at hQ
  set hu := isProbDist_pushforwardDist hp hQ.1
  set hv := isProbDist_pushforwardDist hq hQ.1
  have hsupp : ∀ y : Y,
      (pushforwardDist Q p y = 0 ∧ pushforwardDist Q q y = 0) ∨
        (0 < pushforwardDist Q p y ∧ 0 < pushforwardDist Q q y) := by
    intro y
    by_cases hy : IsActiveCol Q y
    · exact Or.inr ⟨pushforwardDist_pos_of_isActiveCol hp hQ.1 hQ.2 hy,
        pushforwardDist_pos_of_isActiveCol hq hQ.1 hQ.2 hy⟩
    · exact Or.inl ⟨pushforwardDist_eq_zero_of_not_isActiveCol hy,
        pushforwardDist_eq_zero_of_not_isActiveCol hy⟩
  have hμν : hu.toPMF.toMeasure ≪ hv.toPMF.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hνy : hv.toPMF.toMeasure {y} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hy)) hs
    have hv0 : pushforwardDist Q q y = 0 := by
      rw [hv.toMeasure_toPMF_singleton y, ENNReal.ofReal_eq_zero] at hνy
      exact le_antisymm hνy (hv.nonneg y)
    have hu0 : pushforwardDist Q p y = 0 := by
      rcases hsupp y with ⟨hpu, _⟩ | ⟨_, hqv⟩
      · exact hpu
      · exact absurd hv0 hqv.ne'
    rw [hu.toMeasure_toPMF_singleton y, hu0, ENNReal.ofReal_zero]
  let S : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < pushforwardDist Q q y)
  have hS_filter :
      Finset.univ.filter (fun y : Y ↦ 0 < hv.toPMF.toMeasure {y}) = S := by
    ext y
    rw [Finset.mem_filter, Finset.mem_filter, hv.toMeasure_toPMF_singleton y, ENNReal.ofReal_pos]
  let H : ℝ := ∑ y ∈ S, pushforwardDist Q q y * (pushforwardDist Q p y / pushforwardDist Q q y) ^ α
  have hH_pos : 0 < H := by
    obtain ⟨y₀, hy₀⟩ := hv.exists_pos
    have hy₀S : y₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩
    have hpu₀ : 0 < pushforwardDist Q p y₀ := by
      rcases hsupp y₀ with ⟨_, hqv⟩ | ⟨hpu, _⟩
      · exact absurd hqv hy₀.ne'
      · exact hpu
    have hterm_pos :
        0 < pushforwardDist Q q y₀ * (pushforwardDist Q p y₀ / pushforwardDist Q q y₀) ^ α :=
      mul_pos hy₀ (Real.rpow_pos_of_pos (div_pos hpu₀ hy₀) α)
    have hnonneg : ∀ y ∈ S,
        0 ≤ pushforwardDist Q q y * (pushforwardDist Q p y / pushforwardDist Q q y) ^ α := by
      intro y hy
      have hqy : 0 < pushforwardDist Q q y := (Finset.mem_filter.mp hy).2
      exact mul_nonneg hqy.le (Real.rpow_nonneg (div_nonneg (hu.nonneg y) hqy.le) α)
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg hy₀S)
  refine ⟨hH_pos, ?_⟩
  rw [InformationTheory.hellingerIntegral_fintype_of_ac hα₀ hμν, hS_filter]
  have hterm_eq : ∀ y ∈ S,
      hu.toPMF.toMeasure {y} ^ α * hv.toPMF.toMeasure {y} ^ (1 - α) =
        ENNReal.ofReal
          (pushforwardDist Q q y * (pushforwardDist Q p y / pushforwardDist Q q y) ^ α) := by
    intro y hy
    have hqy : 0 < pushforwardDist Q q y := (Finset.mem_filter.mp hy).2
    have hpy : 0 < pushforwardDist Q p y := by
      rcases hsupp y with ⟨_, hqv⟩ | ⟨hpu, _⟩
      · exact absurd hqv hqy.ne'
      · exact hpu
    rw [hu.toMeasure_toPMF_singleton y, hv.toMeasure_toPMF_singleton y,
      ENNReal.ofReal_rpow_of_pos hpy, ENNReal.ofReal_rpow_of_pos hqy,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hpy.le α)]
    congr 1
    calc
      pushforwardDist Q p y ^ α * pushforwardDist Q q y ^ (1 - α) =
          pushforwardDist Q p y ^ α * (pushforwardDist Q q y / pushforwardDist Q q y ^ α) := by
        rw [Real.rpow_sub hqy, Real.rpow_one]
      _ = pushforwardDist Q q y * (pushforwardDist Q p y / pushforwardDist Q q y) ^ α := by
        rw [Real.div_rpow hpy.le hqy.le]
        ring
  rw [Finset.sum_congr rfl hterm_eq, ← ENNReal.ofReal_sum_of_nonneg]
  intro y hy
  have hqy : 0 < pushforwardDist Q q y := (Finset.mem_filter.mp hy).2
  exact mul_nonneg hqy.le (Real.rpow_nonneg (div_nonneg (hu.nonneg y) hqy.le) α)

/-- Relation between the Hellinger sum and `discreteFDiv (renyiGen α)` for $\alpha \ne 1$. -/
lemma hellingerSum_eq_discreteFDiv_renyiGen [Fintype Y] {α : ℝ} (hα₁ : α ≠ 1)
    {u v : Y → ℝ} (hv : IsProbDist v) :
    (∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < v y), v y * (u y / v y) ^ α) =
      if 1 < α then 1 + discreteFDiv (renyiGen α) u v else 1 - discreteFDiv (renyiGen α) u v := by
  classical
  let S : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < v y)
  have hS_sum : ∑ y ∈ S, v y = 1 := by
    have htot : ∑ y : Y, (if 0 < v y then v y else 0) = ∑ y : Y, v y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rcases eq_or_lt_of_le (hv.nonneg y) with h0 | hpos
      · simp [← h0]
      · simp [hpos]
    rw [← hv.sum_eq_one, ← htot, Finset.sum_filter]
  have hdisc :
      discreteFDiv (renyiGen α) u v = ∑ y ∈ S, v y * renyiGen α (u y / v y) := by
    rw [discreteFDiv_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases eq_or_lt_of_le (hv.nonneg y) with h0 | hpos
    · simp [← h0]
    · rw [ite_eq_right hpos.ne', ite_eq_left hpos]
  rw [hdisc]
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le)]
    have hcongr :
        ∑ y ∈ S, v y * renyiGen α (u y / v y) =
          ∑ y ∈ S, (v y - v y * (u y / v y) ^ α) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [renyiGen_def, ite_eq_right (not_lt.mpr hlt.le)]
      ring
    rw [hcongr, Finset.sum_sub_distrib, hS_sum]
    ring
  · rw [ite_eq_left hgt]
    have hcongr :
        ∑ y ∈ S, v y * renyiGen α (u y / v y) =
          ∑ y ∈ S, (v y * (u y / v y) ^ α - v y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [renyiGen_def, ite_eq_left hgt]
      ring
    rw [hcongr, Finset.sum_sub_distrib, hS_sum]
    ring

private lemma renyiDiv_toPMF_eq_ofReal_jointRange [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {α ε : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {u v : Y → ℝ} (huv : (u, v) ∈ jointRange ε p q Y) :
    let hu := (isProbDist_of_mem_jointRange hp hq huv).1
    let hv := (isProbDist_of_mem_jointRange hp hq huv).2
    let H : ℝ := ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < v y), v y * (u y / v y) ^ α
    0 < H ∧
      InformationTheory.renyiDiv (ENNReal.ofReal α) hu.toPMF.toMeasure hv.toPMF.toMeasure =
        ENNReal.ofReal ((α - 1)⁻¹ * Real.log H) := by
  classical
  obtain ⟨hH_pos, hHI⟩ := hellingerIntegral_toPMF_eq_ofReal_jointRange hα₀ hp hq huv
  set hu := (isProbDist_of_mem_jointRange hp hq huv).1
  set hv := (isProbDist_of_mem_jointRange hp hq huv).2
  set H : ℝ := ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < v y), v y * (u y / v y) ^ α
  refine ⟨hH_pos, ?_⟩
  rw [InformationTheory.renyiDiv_ofReal hα₀ hα₁, hHI, ENNReal.log_ofReal_of_pos hH_pos,
    ← EReal.coe_mul, EReal.real_coe_toENNReal]

/-- Monotone equivalence between `InformationTheory.renyiDiv` at order `α ∈ (0, 1) ∪ (1, ∞)` and
the convex $f$-divergence `discreteFDiv (renyiGen α)` on the achievable joint range
`jointRange ε p q Y`. -/
theorem renyiDiv_toPMF_le_iff_discreteFDiv_renyiGen_le [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {α ε : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {u₁ v₁ u₂ v₂ : Y → ℝ} (huv₁ : (u₁, v₁) ∈ jointRange ε p q Y)
    (huv₂ : (u₂, v₂) ∈ jointRange ε p q Y) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (isProbDist_of_mem_jointRange hp hq huv₁).1.toPMF.toMeasure
        (isProbDist_of_mem_jointRange hp hq huv₁).2.toPMF.toMeasure ≤
      InformationTheory.renyiDiv (ENNReal.ofReal α)
        (isProbDist_of_mem_jointRange hp hq huv₂).1.toPMF.toMeasure
        (isProbDist_of_mem_jointRange hp hq huv₂).2.toPMF.toMeasure ↔
      discreteFDiv (renyiGen α) u₁ v₁ ≤ discreteFDiv (renyiGen α) u₂ v₂ := by
  classical
  obtain ⟨hH₁_pos, hD₁⟩ := renyiDiv_toPMF_eq_ofReal_jointRange hα₀ hα₁ hp hq huv₁
  obtain ⟨hH₂_pos, hD₂⟩ := renyiDiv_toPMF_eq_ofReal_jointRange hα₀ hα₁ hp hq huv₂
  let hu₁ := (isProbDist_of_mem_jointRange hp hq huv₁).1
  let hv₁ := (isProbDist_of_mem_jointRange hp hq huv₁).2
  let hu₂ := (isProbDist_of_mem_jointRange hp hq huv₂).1
  let hv₂ := (isProbDist_of_mem_jointRange hp hq huv₂).2
  set H₁ : ℝ := ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < v₁ y), v₁ y * (u₁ y / v₁ y) ^ α
  set H₂ : ℝ := ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < v₂ y), v₂ y * (u₂ y / v₂ y) ^ α
  have hH₁_eq : H₁ = if 1 < α then 1 + discreteFDiv (renyiGen α) u₁ v₁
      else 1 - discreteFDiv (renyiGen α) u₁ v₁ :=
    hellingerSum_eq_discreteFDiv_renyiGen hα₁ hv₁
  have hH₂_eq : H₂ = if 1 < α then 1 + discreteFDiv (renyiGen α) u₂ v₂
      else 1 - discreteFDiv (renyiGen α) u₂ v₂ :=
    hellingerSum_eq_discreteFDiv_renyiGen hα₁ hv₂
  have hnn₁ : 0 ≤ (α - 1)⁻¹ * Real.log H₁ := by
    have hnn := discreteFDiv_nonneg_of_pos_support (convexOn_renyiGen hα₀ hα₁)
      (renyiGen_one α) hu₁ hv₁ fun y ↦ by
        obtain ⟨Q, hQ, rfl, rfl⟩ := mem_jointRange_iff.mp huv₁
        rw [mem_ldpChannelSet_iff] at hQ
        by_cases hy : IsActiveCol Q y
        · exact Or.inr ⟨pushforwardDist_pos_of_isActiveCol hp hQ.1 hQ.2 hy,
            pushforwardDist_pos_of_isActiveCol hq hQ.1 hQ.2 hy⟩
        · exact Or.inl ⟨pushforwardDist_eq_zero_of_not_isActiveCol hy,
            pushforwardDist_eq_zero_of_not_isActiveCol hy⟩
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le)] at hH₁_eq
      have hH₁_le : H₁ ≤ 1 := by linarith
      have hlog_le : Real.log H₁ ≤ 0 := Real.log_nonpos hH₁_pos.le hH₁_le
      have hinv_neg : (α - 1)⁻¹ ≤ 0 := (inv_lt_zero.mpr (sub_lt_zero.mpr hlt)).le
      exact mul_nonneg_of_nonpos_of_nonpos hinv_neg hlog_le
    · rw [ite_eq_left hgt] at hH₁_eq
      have hH₁_ge : 1 ≤ H₁ := by linarith
      have hlog_ge : 0 ≤ Real.log H₁ := Real.log_nonneg hH₁_ge
      have hinv_pos : 0 ≤ (α - 1)⁻¹ := (inv_pos.mpr (sub_pos.mpr hgt)).le
      exact mul_nonneg hinv_pos hlog_ge
  have hnn₂ : 0 ≤ (α - 1)⁻¹ * Real.log H₂ := by
    have hnn := discreteFDiv_nonneg_of_pos_support (convexOn_renyiGen hα₀ hα₁)
      (renyiGen_one α) hu₂ hv₂ fun y ↦ by
        obtain ⟨Q, hQ, rfl, rfl⟩ := mem_jointRange_iff.mp huv₂
        rw [mem_ldpChannelSet_iff] at hQ
        by_cases hy : IsActiveCol Q y
        · exact Or.inr ⟨pushforwardDist_pos_of_isActiveCol hp hQ.1 hQ.2 hy,
            pushforwardDist_pos_of_isActiveCol hq hQ.1 hQ.2 hy⟩
        · exact Or.inl ⟨pushforwardDist_eq_zero_of_not_isActiveCol hy,
            pushforwardDist_eq_zero_of_not_isActiveCol hy⟩
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le)] at hH₂_eq
      have hH₂_le : H₂ ≤ 1 := by linarith
      have hlog_le : Real.log H₂ ≤ 0 := Real.log_nonpos hH₂_pos.le hH₂_le
      have hinv_neg : (α - 1)⁻¹ ≤ 0 := (inv_lt_zero.mpr (sub_lt_zero.mpr hlt)).le
      exact mul_nonneg_of_nonpos_of_nonpos hinv_neg hlog_le
    · rw [ite_eq_left hgt] at hH₂_eq
      have hH₂_ge : 1 ≤ H₂ := by linarith
      have hlog_ge : 0 ≤ Real.log H₂ := Real.log_nonneg hH₂_ge
      have hinv_pos : 0 ≤ (α - 1)⁻¹ := (inv_pos.mpr (sub_pos.mpr hgt)).le
      exact mul_nonneg hinv_pos hlog_ge
  rw [hD₁, hD₂, ENNReal.ofReal_le_ofReal_iff hnn₂]
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · have hinv_neg : (α - 1)⁻¹ < 0 := inv_lt_zero.mpr (sub_lt_zero.mpr hlt)
    rw [mul_le_mul_left_of_neg hinv_neg, Real.log_le_log_iff hH₂_pos hH₁_pos]
    rw [ite_eq_right (not_lt.mpr hlt.le)] at hH₁_eq hH₂_eq
    rw [hH₁_eq, hH₂_eq]
    constructor <;> intro h <;> linarith
  · have hinv_pos : 0 < (α - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hgt)
    rw [mul_le_mul_iff_of_pos_left hinv_pos, Real.log_le_log_iff hH₁_pos hH₂_pos]
    rw [ite_eq_left hgt] at hH₁_eq hH₂_eq
    rw [hH₁_eq, hH₂_eq]
    constructor <;> intro h <;> linarith

/-- Exact bridge at $\alpha = 1$ between `InformationTheory.klDiv` (and
`InformationTheory.renyiDiv 1`) on the joint range and the discrete $f$-divergence
`discreteFDiv klGen`. -/
theorem klDiv_toPMF_eq_ofReal_discreteFDiv [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {ε : ℝ} {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q)
    {u v : Y → ℝ} (huv : (u, v) ∈ jointRange ε p q Y) :
    InformationTheory.klDiv
        (isProbDist_of_mem_jointRange hp hq huv).1.toPMF.toMeasure
        (isProbDist_of_mem_jointRange hp hq huv).2.toPMF.toMeasure =
      ENNReal.ofReal (discreteFDiv klGen u v) := by
  rw [← InformationTheory.fDiv_mul_log]
  exact fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange hp hq convexOn_klGen klGen_one huv

/-- Order-one Rényi divergence evaluation on `jointRange ε p q Y` via `discreteFDiv klGen`. -/
theorem renyiDiv_one_toPMF_eq_ofReal_discreteFDiv [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {ε : ℝ} {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q)
    {u v : Y → ℝ} (huv : (u, v) ∈ jointRange ε p q Y) :
    InformationTheory.renyiDiv 1
        (isProbDist_of_mem_jointRange hp hq huv).1.toPMF.toMeasure
        (isProbDist_of_mem_jointRange hp hq huv).2.toPMF.toMeasure =
      ENNReal.ofReal (discreteFDiv klGen u v) := by
  rw [InformationTheory.renyiDiv_one]
  exact klDiv_toPMF_eq_ofReal_discreteFDiv hp hq huv

end RenyiOptimality

end Papers.arxiv_2606_07443
