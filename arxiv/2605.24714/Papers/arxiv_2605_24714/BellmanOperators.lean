module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zanni, Mohamad Assaad, Touraj
   Soleymani, "Age of Information Optimization for Status Updates in Integrated Sensing and
   Communication Systems", arXiv:2605.24714 (v1), https://arxiv.org/abs/2605.24714v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.WeightedSupSpace
public import Papers.arxiv_2605_24714.DiscountedMDP

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Weighted Banach Space, Bellman Contraction, Value Iteration, and Invariant Class `F`

This module formalizes the weighted supremum-norm Banach space `ℬ_w` (`WeightedSupFun` with weight
`w(α^m, α^b) = ρ^(α^m)` for `ρ ∈ (1, γ⁻¹)`), the Bellman optimality operator `T` and action-value
operators `Q_u`, the `γρ`-contraction property on `ℬ_w`, value-iteration convergence to the unique
Bellman fixed point `V^*`, optimality of any greedy policy (and in particular the canonical
tie-broken greedy rule `u^*`), and invariance of the monotone rowwise-discretely-concave class `ℱ`
under `T` and at `V^*`.

## Main declarations

* `Papers.arxiv_2605_24714.aoiWeight`: exponential AoI weight `w(α^m, α^b) = ρ^(α^m)`.
* `Papers.arxiv_2605_24714.bellmanQ`, `Papers.arxiv_2605_24714.bellmanFun`: action-value
  operator `Q_u V(s)` and Bellman optimality operator `T V(s) = min_u Q_u V(s)`.
* `Papers.arxiv_2605_24714.bellmanWeightedOp`: `T` as a `(γ * ρ)`-contraction on
  `WeightedSupFun ReachableState (aoiWeight ρ)` for `1 < ρ` and `γ * ρ < 1`.
* `Papers.arxiv_2605_24714.optVal`, `Papers.arxiv_2605_24714.optQ`,
  `Papers.arxiv_2605_24714.optPolicy`: optimal value function `V^*`, optimal action-value
  function `Q^*_u`, and canonical greedy stationary policy `u^*`, together with value-iteration
  convergence and Bellman optimality over all causal and stationary policies.
* `Papers.arxiv_2605_24714.IsCoordNondecreasing`,
  `Papers.arxiv_2605_24714.IsRowwiseDiscretelyConcave`, `Papers.arxiv_2605_24714.InClassF`:
  function class `ℱ` and its preservation under `T` and at `V^*`.

## Source correspondence

* `Journal.tex` (`arXiv:2605.24714v1`):
  * Section 3.2 opening: `aoiWeight`, `bellmanQ`, `bellmanFun`, `bellmanWeightedOp`, `optVal`,
    `optQ`, `optPolicy`, `optPolicy_isOptimal`.
  * Lemma 1: `bellmanFun_isCoordNondecreasing`.
  * Lemma 2: `bellmanFun_isRowwiseDiscretelyConcave`.
  * Lemma 3: `optVal_inClassF`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2605_24714

/-! ### Exponential AoI Weight and Elementary Min/Max Helpers -/

/-- Exponential AoI weight `w(α^m, α^b) = ρ^(α^m)` defining the Banach space `ℬ_w`. -/
def aoiWeight (ρ : ℝ) (s : ReachableState) : ℝ :=
  ρ ^ s.αm

/-- Equational unfolding of `aoiWeight`. -/
theorem aoiWeight_def (ρ : ℝ) (s : ReachableState) : aoiWeight ρ s = ρ ^ s.αm := rfl

@[simp, grind =]
theorem aoiWeight_apply (ρ : ℝ) (s : ReachableState) : aoiWeight ρ s = ρ ^ s.αm := rfl

/-- Positivity of the exponential AoI weight `aoiWeight ρ` when `0 < ρ`. -/
theorem isPosWeight_aoiWeight {ρ : ℝ} (hρ : 0 < ρ) : IsPosWeight (aoiWeight ρ) :=
  ⟨fun s ↦ pow_pos hρ s.αm⟩

private lemma aoiWeight_succState_le {ρ : ℝ} (hρ : 1 ≤ ρ) (s : ReachableState) (u : ISACAction) :
    aoiWeight ρ (succState s u) ≤ ρ * aoiWeight ρ s := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hm : (succState s u).αm ≤ s.αm + 1 := by
    cases u
    · simp
    · exact Nat.add_le_add_right s.αb_le_αm 1
    · exact Nat.add_le_add_right s.αb_le_αm 1
  rw [aoiWeight_apply, aoiWeight_apply]
  calc
    ρ ^ (succState s u).αm ≤ ρ ^ (s.αm + 1) := pow_le_pow_right₀ hρ hm
    _ = ρ * ρ ^ s.αm := pow_succ' ρ s.αm

private lemma aoiWeight_failState {ρ : ℝ} (s : ReachableState) :
    aoiWeight ρ (failState s) = ρ * aoiWeight ρ s := by
  simp only [aoiWeight_apply, αm_failState, pow_succ']

private lemma add_const_le_mul_aoiWeight {ρ : ℝ} (hρ : 1 < ρ) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ReachableState, (s.αm : ℝ) + C ≤ K * aoiWeight ρ s := by
  have hδ : 0 < ρ - 1 := sub_pos.mpr hρ
  have hρ0 : 0 ≤ ρ := (zero_lt_one.trans hρ).le
  refine ⟨(ρ - 1)⁻¹ + max C 0, add_nonneg (inv_nonneg.mpr hδ.le) (le_max_right C 0), fun s ↦ ?_⟩
  have hpow1 : (1 : ℝ) ≤ ρ ^ s.αm := one_le_pow₀ hρ.le
  have hbern : 1 + (s.αm : ℝ) * (ρ - 1) ≤ ρ ^ s.αm := by
    have ha2 : (-2 : ℝ) ≤ ρ - 1 := by linarith
    have h := one_add_mul_le_pow ha2 s.αm
    simpa [add_sub_cancel] using h
  have hm_le : (s.αm : ℝ) ≤ (ρ - 1)⁻¹ * ρ ^ s.αm := by
    rw [← div_eq_inv_mul, le_div_iff₀ hδ]
    linarith
  have hC_le : C ≤ max C 0 * ρ ^ s.αm := by
    calc
      C ≤ max C 0 := le_max_left C 0
      _ = max C 0 * 1 := (mul_one _).symm
      _ ≤ max C 0 * ρ ^ s.αm := mul_le_mul_of_nonneg_left hpow1 (le_max_right C 0)
  rw [aoiWeight_apply]
  linarith

private lemma inf'_sub_inf'_le {α : Type*} [Fintype α] (hne : (Finset.univ : Finset α).Nonempty)
    (f g : α → ℝ) :
    Finset.univ.inf' hne f - Finset.univ.inf' hne g ≤
      Finset.univ.sup' hne (fun a ↦ f a - g a) := by
  suffices Finset.univ.inf' hne f - Finset.univ.sup' hne (fun a ↦ f a - g a) ≤
      Finset.univ.inf' hne g by linarith
  rw [Finset.le_inf'_iff]
  intro a ha
  have h1 : Finset.univ.inf' hne f ≤ f a := Finset.inf'_le f ha
  have h2 : f a - g a ≤ Finset.univ.sup' hne (fun x ↦ f x - g x) :=
    Finset.le_sup' (fun x ↦ f x - g x) ha
  linarith

private lemma le_inf'_sub_inf' {α : Type*} [Fintype α] (hne : (Finset.univ : Finset α).Nonempty)
    (f g : α → ℝ) :
    Finset.univ.inf' hne (fun a ↦ f a - g a) ≤
      Finset.univ.inf' hne f - Finset.univ.inf' hne g := by
  have h := inf'_sub_inf'_le hne g f
  have hsym : Finset.univ.sup' hne (fun a ↦ g a - f a) =
      -Finset.univ.inf' hne (fun a ↦ f a - g a) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro a ha
      linarith [Finset.inf'_le (fun x ↦ f x - g x) ha]
    · rw [neg_le, Finset.le_inf'_iff]
      intro a ha
      linarith [Finset.le_sup' (fun x ↦ g x - f x) ha]
  linarith

private lemma abs_inf'_sub_inf'_le {α : Type*} [Fintype α]
    (hne : (Finset.univ : Finset α).Nonempty) (f g : α → ℝ) {B : ℝ}
    (hB : ∀ a, |f a - g a| ≤ B) :
    |Finset.univ.inf' hne f - Finset.univ.inf' hne g| ≤ B := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · exact (inf'_sub_inf'_le hne f g).trans
      ((Finset.sup'_le_iff hne _).mpr fun a _ ↦ (abs_sub_le_iff.mp (hB a)).1)
  · exact (inf'_sub_inf'_le hne g f).trans
      ((Finset.sup'_le_iff hne _).mpr fun a _ ↦ (abs_sub_le_iff.mp (hB a)).2)

/-! ### Action-Value and Bellman Optimality Operators -/

/-- One-step action-value expression
`Q_u V(s) = g(s, u) + γ * (lam_u * V(s'_u) + (1 - lam_u) * V(s^{+1}))`. -/
def bellmanQ (p : ISACParams) (V : ReachableState → ℝ) (s : ReachableState)
    (u : ISACAction) : ℝ :=
  stageCost p s u +
    p.γ * (p.actionProb u * V (succState s u) + (1 - p.actionProb u) * V (failState s))

/-- Equational unfolding of `bellmanQ`. -/
theorem bellmanQ_def (p : ISACParams) (V : ReachableState → ℝ) (s : ReachableState)
    (u : ISACAction) :
    bellmanQ p V s u =
      stageCost p s u +
        p.γ * (p.actionProb u * V (succState s u) + (1 - p.actionProb u) * V (failState s)) := rfl

@[simp, grind =]
theorem bellmanQ_apply (p : ISACParams) (V : ReachableState → ℝ) (s : ReachableState)
    (u : ISACAction) :
    bellmanQ p V s u =
      stageCost p s u +
        p.γ * (p.actionProb u * V (succState s u) + (1 - p.actionProb u) * V (failState s)) := rfl

@[simp]
theorem bellmanQ_sense (p : ISACParams) (V : ReachableState → ℝ) (s : ReachableState) :
    bellmanQ p V s .sense =
      (s.αm : ℝ) + p.c₀ +
        p.γ * (p.lam₀ * V (succState s .sense) + (1 - p.lam₀) * V (failState s)) := by
  simp [bellmanQ]

@[simp]
theorem bellmanQ_comm (p : ISACParams) (V : ReachableState → ℝ) (s : ReachableState) :
    bellmanQ p V s .comm =
      (s.αm : ℝ) + p.c₁ +
        p.γ * (p.lam₁ * V (succState s .comm) + (1 - p.lam₁) * V (failState s)) := by
  simp [bellmanQ]

@[simp]
theorem bellmanQ_joint (p : ISACParams) (V : ReachableState → ℝ) (s : ReachableState) :
    bellmanQ p V s .joint =
      (s.αm : ℝ) + p.c₂ +
        p.γ * (p.lam₂ * V (succState s .joint) + (1 - p.lam₂) * V (failState s)) := by
  simp [bellmanQ]

/-- Integral representation of `bellmanQ` with respect to `slotProb`. -/
theorem bellmanQ_eq_integral {p : ISACParams} (hp : IsOrderedISAC p) (V : ReachableState → ℝ)
    (s : ReachableState) (u : ISACAction) :
    bellmanQ p V s u =
      stageCost p s u +
        p.γ * ∫ w : ℝ, V (stepState s u (decide (w ≤ p.actionProb u))) ∂slotProb := by
  rw [bellmanQ_apply, integral_slotProb_stepState hp s u V]

/-- Bellman optimality operator `(T V)(s) = min_{u ∈ {0, 1, 2}} Q_u V(s)`. -/
noncomputable def bellmanFun (p : ISACParams) (V : ReachableState → ℝ)
    (s : ReachableState) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (bellmanQ p V s)

/-- Equational unfolding of `bellmanFun`. -/
theorem bellmanFun_def (p : ISACParams) (V : ReachableState → ℝ) (s : ReachableState) :
    bellmanFun p V s = Finset.univ.inf' Finset.univ_nonempty (bellmanQ p V s) := rfl

/-- Upper bound `bellmanFun p V s ≤ bellmanQ p V s u` for every action `u`. -/
theorem bellmanFun_le (p : ISACParams) (V : ReachableState → ℝ) (s : ReachableState)
    (u : ISACAction) :
    bellmanFun p V s ≤ bellmanQ p V s u :=
  Finset.inf'_le (bellmanQ p V s) (Finset.mem_univ u)

/-- Lower-bound characterization `r ≤ bellmanFun p V s ↔ ∀ u, r ≤ bellmanQ p V s u`. -/
theorem le_bellmanFun_iff (p : ISACParams) (V : ReachableState → ℝ) (s : ReachableState)
    {r : ℝ} :
    r ≤ bellmanFun p V s ↔ ∀ u : ISACAction, r ≤ bellmanQ p V s u := by
  rw [bellmanFun_def, Finset.le_inf'_iff]
  simp

/-- Explicit three-way `min` formula for `bellmanFun p V s`. -/
theorem bellmanFun_eq_min (p : ISACParams) (V : ReachableState → ℝ) (s : ReachableState) :
    bellmanFun p V s =
      min (bellmanQ p V s .sense) (min (bellmanQ p V s .comm) (bellmanQ p V s .joint)) := by
  apply le_antisymm
  · exact le_min (bellmanFun_le p V s .sense)
      (le_min (bellmanFun_le p V s .comm) (bellmanFun_le p V s .joint))
  · rw [le_bellmanFun_iff]
    intro u
    cases u <;> simp

/-- Existence of an action attaining `bellmanFun p V s`. -/
theorem exists_eq_bellmanFun (p : ISACParams) (V : ReachableState → ℝ) (s : ReachableState) :
    ∃ u : ISACAction, bellmanFun p V s = bellmanQ p V s u := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (bellmanQ p V s)
  exact ⟨u, hu⟩

/-- Upper difference bound `bellmanFun p V s - bellmanFun p W s ≤ max_u (Q_u V(s) - Q_u W(s))`. -/
theorem bellmanFun_sub_bellmanFun_le (p : ISACParams) (V W : ReachableState → ℝ)
    (s : ReachableState) :
    bellmanFun p V s - bellmanFun p W s ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u ↦ bellmanQ p V s u - bellmanQ p W s u) :=
  inf'_sub_inf'_le Finset.univ_nonempty (bellmanQ p V s) (bellmanQ p W s)

/-- Lower difference bound `min_u (Q_u V(s) - Q_u W(s)) ≤ bellmanFun p V s - bellmanFun p W s`. -/
theorem le_bellmanFun_sub_bellmanFun (p : ISACParams) (V W : ReachableState → ℝ)
    (s : ReachableState) :
    Finset.univ.inf' Finset.univ_nonempty (fun u ↦ bellmanQ p V s u - bellmanQ p W s u) ≤
      bellmanFun p V s - bellmanFun p W s :=
  le_inf'_sub_inf' Finset.univ_nonempty (bellmanQ p V s) (bellmanQ p W s)

/-- Monotonicity of `bellmanQ p V s u` with respect to pointwise order on `V`. -/
theorem bellmanQ_mono {p : ISACParams} (hp : IsOrderedISAC p) {V W : ReachableState → ℝ}
    (hVW : ∀ s, V s ≤ W s) (s : ReachableState) (u : ISACAction) :
    bellmanQ p V s u ≤ bellmanQ p W s u := by
  simp only [bellmanQ_apply]
  have h1 : p.actionProb u * V (succState s u) ≤ p.actionProb u * W (succState s u) :=
    mul_le_mul_of_nonneg_left (hVW _) (hp.actionProb_nonneg u)
  have h2 : (1 - p.actionProb u) * V (failState s) ≤ (1 - p.actionProb u) * W (failState s) :=
    mul_le_mul_of_nonneg_left (hVW _) (hp.one_sub_actionProb_nonneg u)
  have h3 : p.γ * (p.actionProb u * V (succState s u) + (1 - p.actionProb u) * V (failState s)) ≤
      p.γ * (p.actionProb u * W (succState s u) + (1 - p.actionProb u) * W (failState s)) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp.γ_pos.le
  linarith

/-- Monotonicity of `bellmanFun p V` with respect to pointwise order on `V`. -/
theorem bellmanFun_mono {p : ISACParams} (hp : IsOrderedISAC p) {V W : ReachableState → ℝ}
    (hVW : ∀ s, V s ≤ W s) (s : ReachableState) :
    bellmanFun p V s ≤ bellmanFun p W s := by
  rw [le_bellmanFun_iff]
  intro u
  exact (bellmanFun_le p V s u).trans (bellmanQ_mono hp hVW s u)

/-! ### Weighted Banach Contraction, Value Iteration, and Fixed Point `V^*` -/

/-- Weighted growth preservation of `bellmanFun p` in `ℬ_w` for `1 < ρ`. -/
theorem bellmanFun_weighted_bdd {p : ISACParams} (hp : IsOrderedISAC p)
    {ρ : ℝ} (hρ : 1 < ρ) (V : WeightedSupFun ReachableState (aoiWeight ρ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ReachableState, |bellmanFun p V s| ≤ C * aoiWeight ρ s := by
  obtain ⟨CV, hCV0, hCV⟩ := V.bdd
  obtain ⟨Kg, hKg0, hKg⟩ := add_const_le_mul_aoiWeight hρ p.c₂
  have hρ1 : 1 ≤ ρ := hρ.le
  have hC0 : 0 ≤ Kg + p.γ * ρ * CV :=
    add_nonneg hKg0 (mul_nonneg (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hCV0)
  refine ⟨Kg + p.γ * ρ * CV, hC0, fun s ↦ ?_⟩
  have hQ : ∀ u : ISACAction, |bellmanQ p V s u| ≤ (Kg + p.γ * ρ * CV) * aoiWeight ρ s := by
    intro u
    have hsucc : |V (succState s u)| ≤ CV * (ρ * aoiWeight ρ s) :=
      (hCV (succState s u)).trans
        (mul_le_mul_of_nonneg_left (aoiWeight_succState_le hρ1 s u) hCV0)
    have hfail : |V (failState s)| ≤ CV * (ρ * aoiWeight ρ s) :=
      (hCV (failState s)).trans
        (le_of_eq (congrArg (CV * ·) (aoiWeight_failState s)))
    have hg : |stageCost p s u| ≤ Kg * aoiWeight ρ s := by
      rw [abs_of_nonneg (stageCost_nonneg hp s u)]
      exact (stageCost_le hp s u).trans (hKg s)
    calc
      |bellmanQ p V s u|
          ≤ |stageCost p s u| +
              |p.γ * (p.actionProb u * V (succState s u) +
                (1 - p.actionProb u) * V (failState s))| := abs_add_le _ _
      _ ≤ Kg * aoiWeight ρ s +
            p.γ * (p.actionProb u * |V (succState s u)| +
              (1 - p.actionProb u) * |V (failState s)|) := by
          refine add_le_add hg ?_
          rw [abs_mul, abs_of_pos hp.γ_pos]
          refine mul_le_mul_of_nonneg_left ?_ hp.γ_pos.le
          calc
            |p.actionProb u * V (succState s u) + (1 - p.actionProb u) * V (failState s)|
                ≤ |p.actionProb u * V (succState s u)| +
                    |(1 - p.actionProb u) * V (failState s)| := abs_add_le _ _
            _ = p.actionProb u * |V (succState s u)| +
                  (1 - p.actionProb u) * |V (failState s)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hp.actionProb_nonneg u),
                  abs_of_nonneg (hp.one_sub_actionProb_nonneg u)]
      _ ≤ Kg * aoiWeight ρ s +
            p.γ * (p.actionProb u * (CV * (ρ * aoiWeight ρ s)) +
              (1 - p.actionProb u) * (CV * (ρ * aoiWeight ρ s))) := by
          gcongr
          · exact hp.γ_pos.le
          · exact hp.actionProb_nonneg u
          · exact hp.one_sub_actionProb_nonneg u
      _ = (Kg + p.γ * ρ * CV) * aoiWeight ρ s := by ring
  obtain ⟨u, hu⟩ := exists_eq_bellmanFun p V s
  rw [hu]
  exact hQ u

/-- Bellman operator `T` acting on the weighted supremum-norm Banach space
`WeightedSupFun ReachableState (aoiWeight ρ)` for `1 < ρ`. -/
noncomputable def bellmanWeightedOp (p : ISACParams) (hp : IsOrderedISAC p)
    (ρ : ℝ) (hρ : 1 < ρ)
    (V : WeightedSupFun ReachableState (aoiWeight ρ)) :
    WeightedSupFun ReachableState (aoiWeight ρ) :=
  let h := bellmanFun_weighted_bdd hp hρ V
  WeightedSupFun.ofFun (bellmanFun p V) h.choose_spec.1 h.choose_spec.2

@[simp, grind =]
theorem bellmanWeightedOp_apply (p : ISACParams) (hp : IsOrderedISAC p)
    (ρ : ℝ) (hρ : 1 < ρ) (V : WeightedSupFun ReachableState (aoiWeight ρ))
    (s : ReachableState) :
    bellmanWeightedOp p hp ρ hρ V s = bellmanFun p V s := by
  rw [bellmanWeightedOp, WeightedSupFun.ofFun_apply]

/-- Contraction estimate `‖T V - T W‖_w ≤ (γ * ρ) * ‖V - W‖_w` on `ℬ_w`. -/
theorem norm_bellmanWeightedOp_sub_le {p : ISACParams} (hp : IsOrderedISAC p)
    {ρ : ℝ} (hρ : 1 < ρ) (V W : WeightedSupFun ReachableState (aoiWeight ρ)) :
    let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
    ‖bellmanWeightedOp p hp ρ hρ V - bellmanWeightedOp p hp ρ hρ W‖ ≤ (p.γ * ρ) * ‖V - W‖ := by
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  have hγρ0 : 0 ≤ (p.γ * ρ) * ‖V - W‖ :=
    mul_nonneg (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) (norm_nonneg (V - W))
  refine (WeightedSupFun.norm_le_iff hγρ0).mpr fun s ↦ ?_
  rw [WeightedSupFun.coe_sub, bellmanWeightedOp_apply, bellmanWeightedOp_apply,
    bellmanFun_def, bellmanFun_def]
  refine abs_inf'_sub_inf'_le (Finset.univ_nonempty (α := ISACAction))
    (bellmanQ p V s) (bellmanQ p W s) fun u ↦ ?_
  have hQdiff : bellmanQ p V s u - bellmanQ p W s u =
      p.γ * (p.actionProb u * (V (succState s u) - W (succState s u)) +
        (1 - p.actionProb u) * (V (failState s) - W (failState s))) := by
    simp only [bellmanQ_apply]
    ring
  have hsucc : |V (succState s u) - W (succState s u)| ≤ ‖V - W‖ * (ρ * aoiWeight ρ s) := by
    have h1 := WeightedSupFun.abs_apply_le_norm_mul (V - W) (succState s u)
    rw [WeightedSupFun.coe_sub] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (aoiWeight_succState_le hρ.le s u)
      (norm_nonneg (V - W)))
  have hfail : |V (failState s) - W (failState s)| ≤ ‖V - W‖ * (ρ * aoiWeight ρ s) := by
    have h1 := WeightedSupFun.abs_apply_le_norm_mul (V - W) (failState s)
    rw [WeightedSupFun.coe_sub, aoiWeight_failState s] at h1
    exact h1
  rw [hQdiff, abs_mul, abs_of_pos hp.γ_pos]
  calc
    p.γ * |p.actionProb u * (V (succState s u) - W (succState s u)) +
        (1 - p.actionProb u) * (V (failState s) - W (failState s))|
        ≤ p.γ * (p.actionProb u * |V (succState s u) - W (succState s u)| +
            (1 - p.actionProb u) * |V (failState s) - W (failState s)|) := by
          refine mul_le_mul_of_nonneg_left ?_ hp.γ_pos.le
          calc
            |p.actionProb u * (V (succState s u) - W (succState s u)) +
                (1 - p.actionProb u) * (V (failState s) - W (failState s))|
                ≤ |p.actionProb u * (V (succState s u) - W (succState s u))| +
                    |(1 - p.actionProb u) * (V (failState s) - W (failState s))| :=
                  abs_add_le _ _
            _ = p.actionProb u * |V (succState s u) - W (succState s u)| +
                  (1 - p.actionProb u) * |V (failState s) - W (failState s)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hp.actionProb_nonneg u),
                  abs_of_nonneg (hp.one_sub_actionProb_nonneg u)]
      _ ≤ p.γ * (p.actionProb u * (‖V - W‖ * (ρ * aoiWeight ρ s)) +
            (1 - p.actionProb u) * (‖V - W‖ * (ρ * aoiWeight ρ s))) := by
          gcongr
          · exact hp.γ_pos.le
          · exact hp.actionProb_nonneg u
          · exact hp.one_sub_actionProb_nonneg u
      _ = (p.γ * ρ) * ‖V - W‖ * aoiWeight ρ s := by ring

/-- Fixed point of `bellmanWeightedOp` in `WeightedSupFun ReachableState (aoiWeight ρ)` for any
`ρ > 1` with `p.γ * ρ < 1`. -/
noncomputable def optValWeighted (p : ISACParams) (hp : IsOrderedISAC p)
    (ρ : ℝ) (hρ : 1 < ρ) (hγρ : p.γ * ρ < 1) :
    WeightedSupFun ReachableState (aoiWeight ρ) :=
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  closedContractingFixedPoint Set.univ_nonempty isClosed_univ (Set.mapsTo_univ _ _)
    (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hγρ
    (dist_le_of_norm_sub_le fun V _ W _ ↦ norm_bellmanWeightedOp_sub_le hp hρ V W)

/-- Canonical exponential weight base `ρ₀ = (1 + γ⁻¹) / 2 ∈ (1, γ⁻¹)`. -/
noncomputable def canonicalRho (p : ISACParams) : ℝ :=
  (1 + p.γ⁻¹) / 2

/-- Strict inequality `1 < canonicalRho p` for `0 < p.γ < 1`. -/
theorem one_lt_canonicalRho {p : ISACParams} (hp : IsOrderedISAC p) :
    1 < canonicalRho p := by
  have hinv : 1 < p.γ⁻¹ := one_lt_inv₀ hp.γ_pos |>.mpr hp.γ_lt_one
  rw [canonicalRho]
  linarith

/-- Strict contraction inequality `p.γ * canonicalRho p < 1` for `p.γ < 1`. -/
theorem γ_mul_canonicalRho_lt_one {p : ISACParams} (hp : IsOrderedISAC p) :
    p.γ * canonicalRho p < 1 := by
  rw [canonicalRho]
  have hcancel : p.γ * p.γ⁻¹ = 1 := mul_inv_cancel₀ hp.γ_pos.ne'
  have hprod : p.γ * ((1 + p.γ⁻¹) / 2) = (p.γ + 1) / 2 := by
    calc
      p.γ * ((1 + p.γ⁻¹) / 2) = (p.γ + p.γ * p.γ⁻¹) / 2 := by ring
      _ = (p.γ + 1) / 2 := by rw [hcancel]
  rw [hprod]
  linarith [hp.γ_lt_one]

/-- Optimal infinite-horizon discounted value function `V^*(s)` on `ReachableState`. -/
noncomputable def optVal (p : ISACParams) (s : ReachableState) : ℝ := by
  classical
  exact if hp : IsOrderedISAC p then
    optValWeighted p hp (canonicalRho p) (one_lt_canonicalRho hp)
      (γ_mul_canonicalRho_lt_one hp) s
  else 0

private lemma optValWeighted_eq_of_le {p : ISACParams} (hp : IsOrderedISAC p)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 1 < ρ₁) (hρ₂ : 1 < ρ₂) (hγρ₁ : p.γ * ρ₁ < 1) (hγρ₂ : p.γ * ρ₂ < 1)
    (h12 : ρ₁ ≤ ρ₂) (s : ReachableState) :
    optValWeighted p hp ρ₁ hρ₁ hγρ₁ s = optValWeighted p hp ρ₂ hρ₂ hγρ₂ s := by
  let V₁ := optValWeighted p hp ρ₁ hρ₁ hγρ₁
  obtain ⟨C, hC0, hC⟩ := V₁.bdd
  have hρ₁0 : 0 ≤ ρ₁ := (zero_lt_one.trans hρ₁).le
  have hC₂ : ∀ x : ReachableState, |V₁ x| ≤ C * aoiWeight ρ₂ x := fun x ↦
    (hC x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁0 h12 x.αm) hC0)
  let V₁' : WeightedSupFun ReachableState (aoiWeight ρ₂) :=
    WeightedSupFun.ofFun V₁ hC0 hC₂
  have hfix₁ : bellmanWeightedOp p hp ρ₁ hρ₁ V₁ = V₁ := by
    let _ : IsPosWeight (aoiWeight ρ₁) := isPosWeight_aoiWeight (zero_lt_one.trans hρ₁)
    exact closedContractingFixedPoint_isFixedPt Set.univ_nonempty isClosed_univ
      (Set.mapsTo_univ _ _) (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ₁).le) hγρ₁
      (dist_le_of_norm_sub_le fun V _ W _ ↦ norm_bellmanWeightedOp_sub_le hp hρ₁ V W)
  have hfix₁' : bellmanWeightedOp p hp ρ₂ hρ₂ V₁' = V₁' := by
    ext x
    have hx := congrArg (fun f : WeightedSupFun ReachableState (aoiWeight ρ₁) ↦ f x) hfix₁
    rw [bellmanWeightedOp_apply] at hx ⊢
    exact hx
  have huniq : V₁' = optValWeighted p hp ρ₂ hρ₂ hγρ₂ := by
    let _ : IsPosWeight (aoiWeight ρ₂) := isPosWeight_aoiWeight (zero_lt_one.trans hρ₂)
    exact closedContractingFixedPoint_unique Set.univ_nonempty isClosed_univ
      (Set.mapsTo_univ _ _) (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ₂).le) hγρ₂
      (dist_le_of_norm_sub_le fun V _ W _ ↦ norm_bellmanWeightedOp_sub_le hp hρ₂ V W)
      (Set.mem_univ _) hfix₁'
  exact congrArg (fun f : WeightedSupFun ReachableState (aoiWeight ρ₂) ↦ f s) huniq

/-- Independence of `optValWeighted` from the auxiliary weight base `ρ ∈ (1, γ⁻¹)`. -/
theorem optVal_eq_optValWeighted {p : ISACParams} (hp : IsOrderedISAC p)
    {ρ : ℝ} (hρ : 1 < ρ) (hγρ : p.γ * ρ < 1) (s : ReachableState) :
    optVal p s = optValWeighted p hp ρ hρ hγρ s := by
  have hopt : optVal p s =
      optValWeighted p hp (canonicalRho p) (one_lt_canonicalRho hp)
        (γ_mul_canonicalRho_lt_one hp) s := by
    simp only [optVal]
    split_ifs
    rfl
  rw [hopt]
  set ρmin := min (canonicalRho p) ρ
  have hρmin1 : 1 < ρmin := lt_min (one_lt_canonicalRho hp) hρ
  have hγρmin : p.γ * ρmin < 1 := by
    calc
      p.γ * ρmin ≤ p.γ * canonicalRho p :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hp.γ_pos.le
      _ < 1 := γ_mul_canonicalRho_lt_one hp
  exact (optValWeighted_eq_of_le hp hρmin1 (one_lt_canonicalRho hp) hγρmin
    (γ_mul_canonicalRho_lt_one hp) (min_le_left _ _) s).symm.trans
    (optValWeighted_eq_of_le hp hρmin1 hρ hγρmin hγρ (min_le_right _ _) s)

/-- Bellman fixed-point equation `T V^*(s) = V^*(s)` for `optVal p`. -/
theorem bellmanFun_optVal {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState) :
    bellmanFun p (optVal p) s = optVal p s := by
  let ρ := canonicalRho p
  have hρ : 1 < ρ := one_lt_canonicalRho hp
  have hγρ : p.γ * ρ < 1 := γ_mul_canonicalRho_lt_one hp
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  have hfix : bellmanWeightedOp p hp ρ hρ (optValWeighted p hp ρ hρ hγρ) =
      optValWeighted p hp ρ hρ hγρ :=
    closedContractingFixedPoint_isFixedPt Set.univ_nonempty isClosed_univ
      (Set.mapsTo_univ _ _) (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hγρ
      (dist_le_of_norm_sub_le fun V _ W _ ↦ norm_bellmanWeightedOp_sub_le hp hρ V W)
  have hfun : optVal p = optValWeighted p hp ρ hρ hγρ := by
    ext x
    exact optVal_eq_optValWeighted hp hρ hγρ x
  have hx := congrArg (fun f : WeightedSupFun ReachableState (aoiWeight ρ) ↦ f s) hfix
  rw [bellmanWeightedOp_apply, ← hfun] at hx
  exact hx

/-- Uniqueness of the Bellman fixed point in `ℬ_w`: any `V` satisfying `T V = V` and weighted
growth `|V(s)| ≤ C * ρ^(s.αm)` for some `ρ > 1` with `γ * ρ < 1` equals `optVal p`. -/
theorem eq_optVal_of_fixedPt {p : ISACParams} (hp : IsOrderedISAC p)
    {ρ : ℝ} (hρ : 1 < ρ) (hγρ : p.γ * ρ < 1) {V : ReachableState → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ s : ReachableState, |V s| ≤ C * aoiWeight ρ s)
    (hfix : ∀ s : ReachableState, bellmanFun p V s = V s) (s : ReachableState) :
    V s = optVal p s := by
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  let Vw : WeightedSupFun ReachableState (aoiWeight ρ) := WeightedSupFun.ofFun V hC hbdd
  have hfixw : bellmanWeightedOp p hp ρ hρ Vw = Vw := by
    ext x
    rw [bellmanWeightedOp_apply]
    exact hfix x
  have huniq : Vw = optValWeighted p hp ρ hρ hγρ :=
    closedContractingFixedPoint_unique Set.univ_nonempty isClosed_univ
      (Set.mapsTo_univ _ _) (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hγρ
      (dist_le_of_norm_sub_le fun V₁ _ V₂ _ ↦ norm_bellmanWeightedOp_sub_le hp hρ V₁ V₂)
      (Set.mem_univ _) hfixw
  rw [optVal_eq_optValWeighted hp hρ hγρ s]
  exact congrArg (fun f : WeightedSupFun ReachableState (aoiWeight ρ) ↦ f s) huniq

/-- Pointwise convergence of value iteration `(T^[n] V₀)(s) → V^*(s)` for any initial
`V₀ ∈ ℬ_w`. -/
theorem tendsto_bellmanIterate_optVal {p : ISACParams} (hp : IsOrderedISAC p)
    {ρ : ℝ} (hρ : 1 < ρ) (hγρ : p.γ * ρ < 1)
    (V₀ : WeightedSupFun ReachableState (aoiWeight ρ)) (s : ReachableState) :
    Tendsto (fun n : ℕ ↦ ((bellmanWeightedOp p hp ρ hρ)^[n] V₀) s) atTop
      (𝓝 (optVal p s)) := by
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  rw [optVal_eq_optValWeighted hp hρ hγρ s]
  exact WeightedSupFun.tendsto_apply_of_tendsto
    (tendsto_iterate_closedContractingFixedPoint Set.univ_nonempty isClosed_univ
      (Set.mapsTo_univ _ _) (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hγρ
      (dist_le_of_norm_sub_le fun V₁ _ V₂ _ ↦ norm_bellmanWeightedOp_sub_le hp hρ V₁ V₂)
      (Set.mem_univ V₀)) s

/-- Nonnegativity `0 ≤ optVal p s` for every reachable state `s`. -/
theorem optVal_nonneg {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState) :
    0 ≤ optVal p s := by
  let ρ := canonicalRho p
  have hρ : 1 < ρ := one_lt_canonicalRho hp
  have hγρ : p.γ * ρ < 1 := γ_mul_canonicalRho_lt_one hp
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  have hiter : ∀ n : ℕ, ∀ x : ReachableState,
      0 ≤ ((bellmanWeightedOp p hp ρ hρ)^[n] (0 : WeightedSupFun ReachableState (aoiWeight ρ)))
        x := by
    intro n
    induction n with
    | zero =>
      intro x
      simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', bellmanWeightedOp_apply, le_bellmanFun_iff]
      intro u
      simp only [bellmanQ_apply]
      exact add_nonneg (stageCost_nonneg hp x u)
        (mul_nonneg hp.γ_pos.le
          (add_nonneg (mul_nonneg (hp.actionProb_nonneg u) (ih _))
            (mul_nonneg (hp.one_sub_actionProb_nonneg u) (ih _))))
  exact ge_of_tendsto (tendsto_bellmanIterate_optVal hp hρ hγρ 0 s)
    (Eventually.of_forall fun n ↦ hiter n s)

/-- Linear upper bound `optVal p s ≤ ((s.αm : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2`. -/
theorem optVal_le_linear {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState) :
    optVal p s ≤ ((s.αm : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 := by
  let ρ := canonicalRho p
  have hρ : 1 < ρ := one_lt_canonicalRho hp
  have hγρ : p.γ * ρ < 1 := γ_mul_canonicalRho_lt_one hp
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  let L : ReachableState → ℝ := fun x ↦
    ((x.αm : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2
  have h1γ : 0 < 1 - p.γ := hp.one_sub_γ_pos
  have hLnn : ∀ x : ReachableState, 0 ≤ L x := fun x ↦
    add_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _) hp.c₂_nonneg) h1γ.le)
      (div_nonneg hp.γ_pos.le (sq_nonneg _))
  obtain ⟨K, hK0, hK⟩ := add_const_le_mul_aoiWeight hρ (p.c₂ + p.γ / (1 - p.γ))
  have hLbdd : ∀ x : ReachableState, |L x| ≤ (K / (1 - p.γ)) * aoiWeight ρ x := fun x ↦ by
    rw [abs_of_nonneg (hLnn x)]
    have heq : L x = ((x.αm : ℝ) + (p.c₂ + p.γ / (1 - p.γ))) / (1 - p.γ) := by
      dsimp only [L]
      field_simp [h1γ.ne']
      ring
    rw [heq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h1γ]
    exact hK x
  let Lw : WeightedSupFun ReachableState (aoiWeight ρ) :=
    WeightedSupFun.ofFun L (div_nonneg hK0 h1γ.le) hLbdd
  have hsub : bellmanWeightedOp p hp ρ hρ Lw ≤ Lw := by
    intro x
    rw [bellmanWeightedOp_apply]
    refine (bellmanFun_le p Lw x .sense).trans ?_
    rw [bellmanQ_sense]
    simp only [Lw, WeightedSupFun.ofFun_apply]
    dsimp only [L]
    rw [αm_succState_sense, αm_failState]
    push_cast
    have hcomb : p.lam₀ * ((((x.αm : ℝ) + 1 + p.c₂) / (1 - p.γ)) + p.γ / (1 - p.γ) ^ 2) +
        (1 - p.lam₀) * ((((x.αm : ℝ) + 1 + p.c₂) / (1 - p.γ)) + p.γ / (1 - p.γ) ^ 2) =
        ((x.αm : ℝ) + 1 + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 := by ring
    rw [hcomb]
    have hstep : (x.αm : ℝ) + p.c₀ +
        p.γ * (((x.αm : ℝ) + 1 + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2) ≤
        (x.αm : ℝ) + p.c₂ +
        p.γ * (((x.αm : ℝ) + 1 + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2) := by
      gcongr
      exact hp.c₀_le_c₂
    have hid : (x.αm : ℝ) + p.c₂ +
        p.γ * (((x.αm : ℝ) + 1 + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2) =
        ((x.αm : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 := by
      field_simp [h1γ.ne']
      ring
    exact hstep.trans_eq hid
  have hfix : bellmanWeightedOp p hp ρ hρ (optValWeighted p hp ρ hρ hγρ) =
      optValWeighted p hp ρ hρ hγρ :=
    closedContractingFixedPoint_isFixedPt Set.univ_nonempty isClosed_univ
      (Set.mapsTo_univ _ _) (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hγρ
      (dist_le_of_norm_sub_le fun V₁ _ V₂ _ ↦ norm_bellmanWeightedOp_sub_le hp hρ V₁ V₂)
  have hle : optValWeighted p hp ρ hρ hγρ ≤ Lw :=
    WeightedSupFun.fixedPoint_le_of_le_self isClosed_univ
      (fun J _ c _ ↦ Set.mem_univ _)
      (Set.mapsTo_univ _ _)
      (fun J₁ _ J₂ _ h12 x ↦ by
        rw [bellmanWeightedOp_apply, bellmanWeightedOp_apply]
        exact bellmanFun_mono hp h12 x)
      (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hγρ
      (fun J₁ _ J₂ _ ↦ norm_bellmanWeightedOp_sub_le hp hρ J₁ J₂)
      (Set.mem_univ _) hfix (Set.mem_univ _) hsub
  rw [optVal_eq_optValWeighted hp hρ hγρ s]
  exact hle s

/-! ### Optimal Action-Value Function `Q^*_u`, Canonical Greedy Policy `u^*`, and Optimality -/

/-- Optimal action-value function `Q^*_u(s) = bellmanQ p (optVal p) s u`. -/
noncomputable def optQ (p : ISACParams) (s : ReachableState) (u : ISACAction) : ℝ :=
  bellmanQ p (optVal p) s u

/-- Equational unfolding of `optQ`. -/
theorem optQ_def (p : ISACParams) (s : ReachableState) (u : ISACAction) :
    optQ p s u = bellmanQ p (optVal p) s u := rfl

@[simp, grind =]
theorem optQ_apply (p : ISACParams) (s : ReachableState) (u : ISACAction) :
    optQ p s u =
      stageCost p s u +
        p.γ * (p.actionProb u * optVal p (succState s u) +
          (1 - p.actionProb u) * optVal p (failState s)) := rfl

@[simp]
theorem optQ_sense (p : ISACParams) (s : ReachableState) :
    optQ p s .sense =
      (s.αm : ℝ) + p.c₀ +
        p.γ * (p.lam₀ * optVal p (succState s .sense) +
          (1 - p.lam₀) * optVal p (failState s)) := by
  simp [optQ]

@[simp]
theorem optQ_comm (p : ISACParams) (s : ReachableState) :
    optQ p s .comm =
      (s.αm : ℝ) + p.c₁ +
        p.γ * (p.lam₁ * optVal p (succState s .comm) +
          (1 - p.lam₁) * optVal p (failState s)) := by
  simp [optQ]

@[simp]
theorem optQ_joint (p : ISACParams) (s : ReachableState) :
    optQ p s .joint =
      (s.αm : ℝ) + p.c₂ +
        p.γ * (p.lam₂ * optVal p (succState s .joint) +
          (1 - p.lam₂) * optVal p (failState s)) := by
  simp [optQ]

/-- Bellman optimality equation `V^*(s) = min_u Q^*_u(s)` as a finite infimum. -/
theorem optVal_eq_inf_optQ {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState) :
    optVal p s = Finset.univ.inf' Finset.univ_nonempty (optQ p s) :=
  (bellmanFun_optVal hp s).symm

/-- Bellman optimality equation `V^*(s) = min(Q^*_0(s), min(Q^*_1(s), Q^*_2(s)))`. -/
theorem optVal_eq_min_optQ {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState) :
    optVal p s = min (optQ p s .sense) (min (optQ p s .comm) (optQ p s .joint)) := by
  rw [← bellmanFun_optVal hp s, bellmanFun_eq_min]
  rfl

/-- Lower bound `V^*(s) ≤ Q^*_u(s)` for every action `u`. -/
theorem optVal_le_optQ {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState)
    (u : ISACAction) :
    optVal p s ≤ optQ p s u := by
  rw [← bellmanFun_optVal hp s]
  exact bellmanFun_le p (optVal p) s u

/-- Canonical greedy stationary policy `u^*(s)` breaking ties in the order `sense ≺ comm ≺ joint`:
`sense` if `Q^*_0 ≤ Q^*_1` and `Q^*_0 ≤ Q^*_2`; `comm` if `Q^*_1 < Q^*_0` and `Q^*_1 ≤ Q^*_2`;
and `joint` otherwise. -/
noncomputable def optPolicy (p : ISACParams) (s : ReachableState) : ISACAction :=
  if optQ p s .sense ≤ optQ p s .comm ∧ optQ p s .sense ≤ optQ p s .joint then
    .sense
  else if optQ p s .comm < optQ p s .sense ∧ optQ p s .comm ≤ optQ p s .joint then
    .comm
  else
    .joint

/-- Equational unfolding of `optPolicy`. -/
theorem optPolicy_def (p : ISACParams) (s : ReachableState) :
    optPolicy p s =
      if optQ p s .sense ≤ optQ p s .comm ∧ optQ p s .sense ≤ optQ p s .joint then
        .sense
      else if optQ p s .comm < optQ p s .sense ∧ optQ p s .comm ≤ optQ p s .joint then
        .comm
      else
        .joint := rfl

/-- Characterization of `optPolicy p s = .sense`. -/
theorem optPolicy_eq_sense_iff (p : ISACParams) (s : ReachableState) :
    optPolicy p s = .sense ↔
      optQ p s .sense ≤ optQ p s .comm ∧ optQ p s .sense ≤ optQ p s .joint := by
  rw [optPolicy_def]
  split_ifs <;> simp_all

/-- Characterization of `optPolicy p s = .comm`. -/
theorem optPolicy_eq_comm_iff (p : ISACParams) (s : ReachableState) :
    optPolicy p s = .comm ↔
      optQ p s .comm < optQ p s .sense ∧ optQ p s .comm ≤ optQ p s .joint := by
  rw [optPolicy_def]
  split_ifs with h0 h1
  · constructor
    · rintro ⟨⟩
    · intro h
      exact absurd h0.1 (not_le.mpr h.1)
  · simp only [h1, and_self]
  · constructor
    · rintro ⟨⟩
    · intro h
      exact absurd h h1

/-- Characterization of `optPolicy p s = .joint`. -/
theorem optPolicy_eq_joint_iff (p : ISACParams) (s : ReachableState) :
    optPolicy p s = .joint ↔
      ¬ (optQ p s .sense ≤ optQ p s .comm ∧ optQ p s .sense ≤ optQ p s .joint) ∧
      ¬ (optQ p s .comm < optQ p s .sense ∧ optQ p s .comm ≤ optQ p s .joint) := by
  rw [optPolicy_def]
  split_ifs with h0 h1
  · constructor
    · rintro ⟨⟩
    · intro h
      exact absurd h0 h.1
  · constructor
    · rintro ⟨⟩
    · intro h
      exact absurd h1 h.2
  · simp only [h0, h1, not_false_eq_true, and_self]

/-- At every reachable state `s`, `optPolicy p s` attains the minimum `optVal p s`. -/
theorem optQ_optPolicy {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState) :
    optQ p s (optPolicy p s) = optVal p s := by
  rw [optVal_eq_min_optQ hp s, optPolicy_def]
  split_ifs with h0 h1
  · exact (min_eq_left (le_min h0.1 h0.2)).symm
  · have hle : optQ p s .comm ≤ min (optQ p s .sense) (optQ p s .joint) :=
      le_min h1.1.le h1.2
    rw [min_left_comm (optQ p s .sense), min_eq_left hle]
  · by_cases hs : optQ p s .sense ≤ optQ p s .comm
    · have hlt : optQ p s .joint < optQ p s .sense := by
        by_contra hle
        exact h0 ⟨hs, not_lt.mp hle⟩
      have hmin1 : min (optQ p s .comm) (optQ p s .joint) = optQ p s .joint :=
        min_eq_right (hlt.le.trans hs)
      rw [hmin1, min_eq_right hlt.le]
    · have hlt_cs : optQ p s .comm < optQ p s .sense := not_le.mp hs
      have hlt_jc : optQ p s .joint < optQ p s .comm := by
        by_contra hle
        exact h1 ⟨hlt_cs, not_lt.mp hle⟩
      rw [min_eq_right hlt_jc.le, min_eq_right (hlt_jc.le.trans hlt_cs.le)]

private lemma integrable_decide_le_slotProb (q : ℝ) (g : Bool → ℝ) :
    Integrable (fun w : ℝ ↦ g (decide (w ≤ q))) slotProb := by
  have hsplit : (fun w : ℝ ↦ g (decide (w ≤ q))) =
      fun w : ℝ ↦ Set.indicator {x : ℝ | x ≤ q} (fun _ ↦ g true) w +
        Set.indicator {x : ℝ | q < x} (fun _ ↦ g false) w := by
    ext w
    by_cases hw : w ≤ q
    · simp [hw, not_lt.mpr hw]
    · simp [hw, lt_of_not_ge hw]
  rw [hsplit]
  exact ((integrable_const _).indicator (measurableSet_le measurable_id measurable_const)).add
    ((integrable_const _).indicator (measurableSet_lt measurable_const measurable_id))

private lemma measurable_of_countable_dom {α β : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) :
    Measurable f := by
  intro s _
  rw [← Set.biUnion_of_singleton (f ⁻¹' s)]
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ ↦ measurableSet_singleton a

private lemma integrable_optVal_rolloutStatePrefix {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (s₀ : ReachableState) (N : ℕ) :
    Integrable (fun v : Fin N → ℝ ↦ optVal p (rolloutStatePrefix p π s₀ N v))
      (Measure.pi (fun _ : Fin N ↦ slotProb)) := by
  have hm : Measurable (fun v : Fin N → ℝ ↦ optVal p (rolloutStatePrefix p π s₀ N v)) :=
    (measurable_of_countable_dom (optVal p)).comp (measurable_rolloutStatePrefix p π s₀ N)
  refine Integrable.of_bound hm.aestronglyMeasurable
    (((s₀.αm + N : ℕ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hnn := optVal_nonneg hp (rolloutStatePrefix p π s₀ N v)
  have hle := optVal_le_linear hp (rolloutStatePrefix p π s₀ N v)
  have hα : ((rolloutStatePrefix p π s₀ N v).αm : ℝ) ≤ ((s₀.αm + N : ℕ) : ℝ) :=
    Nat.cast_le.mpr (αm_rolloutStatePrefix_le p π s₀ N v)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have h1γ : 0 ≤ 1 - p.γ := hp.one_sub_γ_pos.le
  calc
    optVal p (rolloutStatePrefix p π s₀ N v)
        ≤ (((rolloutStatePrefix p π s₀ N v).αm : ℝ) + p.c₂) / (1 - p.γ) +
            p.γ / (1 - p.γ) ^ 2 := hle
    _ ≤ (((s₀.αm + N : ℕ) : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 := by
        gcongr

private lemma integral_sum_range_slotProb (N : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ k, Integrable (f k) slotProb) :
    (∫ w₀ : ℝ, ∑ k ∈ Finset.range N, f k w₀ ∂slotProb) =
      ∑ k ∈ Finset.range N, ∫ w₀ : ℝ, f k w₀ ∂slotProb := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    have hsum_int : Integrable (fun w₀ : ℝ ↦ ∑ k ∈ Finset.range N, f k w₀) slotProb := by
      clear ih
      induction N with
      | zero => simp
      | succ m ihm =>
        simp_rw [Finset.sum_range_succ]
        exact ihm.add (hf m)
    rw [integral_add hsum_int (hf N), ih]

private lemma optVal_le_partial_sum_add {p : ISACParams} (hp : IsOrderedISAC p) :
    ∀ (N : ℕ) (π : CausalPolicy) (s₀ : ReachableState),
      optVal p s₀ ≤
        (∑ k ∈ Finset.range N, p.γ ^ k * expectedStepCost p π s₀ k) +
          p.γ ^ N * ∫ v : Fin N → ℝ, optVal p (rolloutStatePrefix p π s₀ N v)
            ∂(Measure.pi (fun _ : Fin N ↦ slotProb))
  | 0, π, s₀ => by
    simp
  | N + 1, π, s₀ => by
    set u₀ := π 0 (fun _ ↦ s₀)
    set s₁ : ℝ → ReachableState := fun w₀ ↦ stepState s₀ u₀ (decide (w₀ ≤ p.actionProb u₀))
    have hbell : optVal p s₀ ≤
        stageCost p s₀ u₀ + p.γ * ∫ w₀ : ℝ, optVal p (s₁ w₀) ∂slotProb := by
      calc
        optVal p s₀ ≤ optQ p s₀ u₀ := optVal_le_optQ hp s₀ u₀
        _ = stageCost p s₀ u₀ + p.γ * ∫ w₀ : ℝ, optVal p (s₁ w₀) ∂slotProb := by
          rw [optQ_def, bellmanQ_eq_integral hp (optVal p) s₀ u₀]
    have hpt : ∀ w₀ : ℝ, optVal p (s₁ w₀) ≤
        (∑ k ∈ Finset.range N, p.γ ^ k * expectedStepCost p (π.shift s₀) (s₁ w₀) k) +
          p.γ ^ N * ∫ v : Fin N → ℝ,
            optVal p (rolloutStatePrefix p (π.shift s₀) (s₁ w₀) N v)
            ∂(Measure.pi (fun _ : Fin N ↦ slotProb)) :=
      fun w₀ ↦ optVal_le_partial_sum_add hp N (π.shift s₀) (s₁ w₀)
    have hintL : Integrable (fun w₀ : ℝ ↦ optVal p (s₁ w₀)) slotProb :=
      integrable_decide_le_slotProb (p.actionProb u₀) fun b ↦ optVal p (stepState s₀ u₀ b)
    have hintSum : Integrable (fun w₀ : ℝ ↦
        ∑ k ∈ Finset.range N, p.γ ^ k * expectedStepCost p (π.shift s₀) (s₁ w₀) k) slotProb :=
      integrable_decide_le_slotProb (p.actionProb u₀) fun b ↦
        ∑ k ∈ Finset.range N, p.γ ^ k * expectedStepCost p (π.shift s₀) (stepState s₀ u₀ b) k
    have hintTail : Integrable (fun w₀ : ℝ ↦
        p.γ ^ N * ∫ v : Fin N → ℝ,
          optVal p (rolloutStatePrefix p (π.shift s₀) (s₁ w₀) N v)
          ∂(Measure.pi (fun _ : Fin N ↦ slotProb))) slotProb :=
      integrable_decide_le_slotProb (p.actionProb u₀) fun b ↦
        p.γ ^ N * ∫ v : Fin N → ℝ,
          optVal p (rolloutStatePrefix p (π.shift s₀) (stepState s₀ u₀ b) N v)
          ∂(Measure.pi (fun _ : Fin N ↦ slotProb))
    have hintMono : (∫ w₀ : ℝ, optVal p (s₁ w₀) ∂slotProb) ≤
        (∫ w₀ : ℝ, ∑ k ∈ Finset.range N,
          p.γ ^ k * expectedStepCost p (π.shift s₀) (s₁ w₀) k ∂slotProb) +
        (∫ w₀ : ℝ, p.γ ^ N * ∫ v : Fin N → ℝ,
          optVal p (rolloutStatePrefix p (π.shift s₀) (s₁ w₀) N v)
          ∂(Measure.pi (fun _ : Fin N ↦ slotProb)) ∂slotProb) :=
      (integral_mono hintL (hintSum.add hintTail) hpt).trans_eq (integral_add hintSum hintTail)
    have hsum_eq : (∫ w₀ : ℝ, ∑ k ∈ Finset.range N,
          p.γ ^ k * expectedStepCost p (π.shift s₀) (s₁ w₀) k ∂slotProb) =
        ∑ k ∈ Finset.range N, p.γ ^ k * expectedStepCost p π s₀ (k + 1) := by
      rw [integral_sum_range_slotProb N
        (fun k w₀ ↦ p.γ ^ k * expectedStepCost p (π.shift s₀) (s₁ w₀) k)
        (fun k ↦ integrable_decide_le_slotProb (p.actionProb u₀) fun b ↦
          p.γ ^ k * expectedStepCost p (π.shift s₀) (stepState s₀ u₀ b) k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, ← expectedStepCost_succ hp π s₀ k]
    have htail_eq : (∫ w₀ : ℝ, p.γ ^ N * ∫ v : Fin N → ℝ,
          optVal p (rolloutStatePrefix p (π.shift s₀) (s₁ w₀) N v)
          ∂(Measure.pi (fun _ : Fin N ↦ slotProb)) ∂slotProb) =
        p.γ ^ N * ∫ v : Fin (N + 1) → ℝ, optVal p (rolloutStatePrefix p π s₀ (N + 1) v)
          ∂(Measure.pi (fun _ : Fin (N + 1) ↦ slotProb)) := by
      rw [integral_const_mul]
      congr 1
      have hint_pi := integrable_optVal_rolloutStatePrefix hp π s₀ (N + 1)
      rw [TauCeti.integral_pi_succ (fun _ : Fin (N + 1) ↦ slotProb),
        integral_prod _ (TauCeti.integrable_pi_succ (fun _ : Fin (N + 1) ↦ slotProb) hint_pi)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w₀ ↦ ?_)
      simp_rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, rolloutStatePrefix_cons]
      rfl
    rw [hsum_eq, htail_eq] at hintMono
    have hmul : stageCost p s₀ u₀ + p.γ * (∫ w₀ : ℝ, optVal p (s₁ w₀) ∂slotProb) ≤
        stageCost p s₀ u₀ + p.γ *
          ((∑ k ∈ Finset.range N, p.γ ^ k * expectedStepCost p π s₀ (k + 1)) +
            p.γ ^ N * ∫ v : Fin (N + 1) → ℝ, optVal p (rolloutStatePrefix p π s₀ (N + 1) v)
              ∂(Measure.pi (fun _ : Fin (N + 1) ↦ slotProb))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hintMono hp.γ_pos.le)
    have hgoal := hbell.trans hmul
    have halg : stageCost p s₀ u₀ + p.γ *
        ((∑ k ∈ Finset.range N, p.γ ^ k * expectedStepCost p π s₀ (k + 1)) +
          p.γ ^ N * ∫ v : Fin (N + 1) → ℝ, optVal p (rolloutStatePrefix p π s₀ (N + 1) v)
            ∂(Measure.pi (fun _ : Fin (N + 1) ↦ slotProb))) =
        (∑ k ∈ Finset.range (N + 1), p.γ ^ k * expectedStepCost p π s₀ k) +
          p.γ ^ (N + 1) * ∫ v : Fin (N + 1) → ℝ, optVal p (rolloutStatePrefix p π s₀ (N + 1) v)
            ∂(Measure.pi (fun _ : Fin (N + 1) ↦ slotProb)) := by
      have hterm : p.γ * (∑ k ∈ Finset.range N, p.γ ^ k * expectedStepCost p π s₀ (k + 1)) =
          ∑ k ∈ Finset.range N, p.γ ^ (k + 1) * expectedStepCost p π s₀ (k + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ', mul_assoc]
      rw [Finset.sum_range_succ', pow_zero, one_mul, expectedStepCost_zero, mul_add, hterm,
        pow_succ' p.γ N, mul_assoc]
      ring
    exact hgoal.trans_eq halg

/-- Bellman lower bound: for every causal policy `π` and reachable state `s`,
`optVal p s ≤ expectedDiscountedCost p π s`. -/
theorem optVal_le_expectedDiscountedCost {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (s : ReachableState) :
    optVal p s ≤ expectedDiscountedCost p π s := by
  let tail : ℕ → ℝ := fun N ↦ p.γ ^ N *
    ∫ v : Fin N → ℝ, optVal p (rolloutStatePrefix p π s N v)
      ∂(Measure.pi (fun _ : Fin N ↦ slotProb))
  have htail_nn : ∀ N : ℕ, 0 ≤ tail N := fun N ↦
    mul_nonneg (pow_nonneg hp.γ_pos.le N)
      (integral_nonneg fun v ↦ optVal_nonneg hp _)
  have htail_le : ∀ N : ℕ, tail N ≤
      p.γ ^ N * (((s.αm : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 +
        (N : ℝ) / (1 - p.γ)) := fun N ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.γ_pos.le N)
    set B : ℝ := ((s.αm : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 + (N : ℝ) / (1 - p.γ)
    have hconst : B = ∫ _ : Fin N → ℝ, B ∂(Measure.pi (fun _ : Fin N ↦ slotProb)) := by simp
    rw [hconst]
    refine integral_mono (integrable_optVal_rolloutStatePrefix hp π s N) (integrable_const B)
      fun v ↦ ?_
    have h1 := optVal_le_linear hp (rolloutStatePrefix p π s N v)
    have h2 : ((rolloutStatePrefix p π s N v).αm : ℝ) ≤ (s.αm : ℝ) + N := by
      exact_mod_cast αm_rolloutStatePrefix_le p π s N v
    have h1γ : 0 < 1 - p.γ := hp.one_sub_γ_pos
    have hdiv : (((rolloutStatePrefix p π s N v).αm : ℝ) + p.c₂) / (1 - p.γ) ≤
        ((s.αm : ℝ) + p.c₂) / (1 - p.γ) + (N : ℝ) / (1 - p.γ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) h1γ.le
    dsimp only [B]
    linarith
  have htail_sum : Summable (fun N : ℕ ↦
      p.γ ^ N * (((s.αm : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 +
        (N : ℝ) / (1 - p.γ))) := by
    have h1 : Summable (fun N : ℕ ↦
        (((s.αm : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2) * p.γ ^ N) :=
      (summable_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one).mul_left _
    have hnorm : ‖p.γ‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hp.γ_pos.le]
      exact hp.γ_lt_one
    have h2_base : Summable (fun N : ℕ ↦ (N : ℝ) * p.γ ^ N) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have h2 : Summable (fun N : ℕ ↦ (1 - p.γ)⁻¹ * ((N : ℝ) * p.γ ^ N)) :=
      h2_base.mul_left _
    refine (h1.add h2).congr fun N ↦ ?_
    ring
  have htail_zero : Tendsto tail atTop (𝓝 0) :=
    squeeze_zero htail_nn htail_le htail_sum.tendsto_atTop_zero
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, p.γ ^ k * expectedStepCost p π s k)
      atTop (𝓝 (expectedDiscountedCost p π s)) :=
    (summable_discount_expectedStepCost hp π s).hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.range N, p.γ ^ k * expectedStepCost p π s k) + tail N)
      atTop (𝓝 (expectedDiscountedCost p π s + 0)) :=
    hsum_lim.add htail_zero
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun N ↦ optVal_le_partial_sum_add hp N π s)

/-- Bellman lower bound for stationary policies: `optVal p s ≤ stationaryExpectedCost p π s`. -/
theorem optVal_le_stationaryExpectedCost {p : ISACParams} (hp : IsOrderedISAC p)
    (π : StationaryPolicy) (s : ReachableState) :
    optVal p s ≤ stationaryExpectedCost p π s :=
  optVal_le_expectedDiscountedCost hp π.toCausal s

private lemma policyBellman_weighted_bdd {p : ISACParams} (hp : IsOrderedISAC p)
    (π : StationaryPolicy) {ρ : ℝ} (hρ : 1 < ρ)
    (V : WeightedSupFun ReachableState (aoiWeight ρ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ReachableState,
      |stageCost p s (π s) + p.γ * (p.actionProb (π s) * V (succState s (π s)) +
        (1 - p.actionProb (π s)) * V (failState s))| ≤ C * aoiWeight ρ s := by
  obtain ⟨CV, hCV0, hCV⟩ := V.bdd
  obtain ⟨Kg, hKg0, hKg⟩ := add_const_le_mul_aoiWeight hρ p.c₂
  have hC0 : 0 ≤ Kg + p.γ * ρ * CV :=
    add_nonneg hKg0 (mul_nonneg (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hCV0)
  refine ⟨Kg + p.γ * ρ * CV, hC0, fun s ↦ ?_⟩
  have hsucc : |V (succState s (π s))| ≤ CV * (ρ * aoiWeight ρ s) :=
    (hCV (succState s (π s))).trans
      (mul_le_mul_of_nonneg_left (aoiWeight_succState_le hρ.le s (π s)) hCV0)
  have hfail : |V (failState s)| ≤ CV * (ρ * aoiWeight ρ s) :=
    (hCV (failState s)).trans (le_of_eq (congrArg (CV * ·) (aoiWeight_failState s)))
  have hg : |stageCost p s (π s)| ≤ Kg * aoiWeight ρ s := by
    rw [abs_of_nonneg (stageCost_nonneg hp s (π s))]
    exact (stageCost_le hp s (π s)).trans (hKg s)
  calc
    |stageCost p s (π s) + p.γ * (p.actionProb (π s) * V (succState s (π s)) +
        (1 - p.actionProb (π s)) * V (failState s))|
        ≤ |stageCost p s (π s)| + |p.γ * (p.actionProb (π s) * V (succState s (π s)) +
            (1 - p.actionProb (π s)) * V (failState s))| := abs_add_le _ _
    _ ≤ Kg * aoiWeight ρ s + p.γ * (p.actionProb (π s) * |V (succState s (π s))| +
          (1 - p.actionProb (π s)) * |V (failState s)|) := by
        refine add_le_add hg ?_
        rw [abs_mul, abs_of_pos hp.γ_pos]
        refine mul_le_mul_of_nonneg_left ?_ hp.γ_pos.le
        calc
          |p.actionProb (π s) * V (succState s (π s)) +
              (1 - p.actionProb (π s)) * V (failState s)|
              ≤ |p.actionProb (π s) * V (succState s (π s))| +
                  |(1 - p.actionProb (π s)) * V (failState s)| := abs_add_le _ _
          _ = p.actionProb (π s) * |V (succState s (π s))| +
                (1 - p.actionProb (π s)) * |V (failState s)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hp.actionProb_nonneg (π s)),
                abs_of_nonneg (hp.one_sub_actionProb_nonneg (π s))]
    _ ≤ Kg * aoiWeight ρ s + p.γ * (p.actionProb (π s) * (CV * (ρ * aoiWeight ρ s)) +
          (1 - p.actionProb (π s)) * (CV * (ρ * aoiWeight ρ s))) := by
        gcongr
        · exact hp.γ_pos.le
        · exact hp.actionProb_nonneg (π s)
        · exact hp.one_sub_actionProb_nonneg (π s)
    _ = (Kg + p.γ * ρ * CV) * aoiWeight ρ s := by ring

/-- Verification theorem: any stationary policy `π` attaining `optQ p s (π s) = optVal p s`
everywhere achieves `stationaryExpectedCost p π s = optVal p s`. -/
theorem stationaryExpectedCost_eq_optVal_of_greedy {p : ISACParams} (hp : IsOrderedISAC p)
    (π : StationaryPolicy) (hgreedy : ∀ s : ReachableState, optQ p s (π s) = optVal p s)
    (s : ReachableState) :
    stationaryExpectedCost p π s = optVal p s := by
  let ρ := canonicalRho p
  have hρ : 1 < ρ := one_lt_canonicalRho hp
  have hγρ : p.γ * ρ < 1 := γ_mul_canonicalRho_lt_one hp
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  let Tπ : WeightedSupFun ReachableState (aoiWeight ρ) →
      WeightedSupFun ReachableState (aoiWeight ρ) := fun V ↦
    let h := policyBellman_weighted_bdd hp π hρ V
    WeightedSupFun.ofFun
      (fun x ↦ stageCost p x (π x) + p.γ * (p.actionProb (π x) * V (succState x (π x)) +
        (1 - p.actionProb (π x)) * V (failState x)))
      h.choose_spec.1 h.choose_spec.2
  have hcontr : ∀ V W : WeightedSupFun ReachableState (aoiWeight ρ),
      ‖Tπ V - Tπ W‖ ≤ (p.γ * ρ) * ‖V - W‖ := by
    intro V W
    have hγρ0 : 0 ≤ (p.γ * ρ) * ‖V - W‖ :=
      mul_nonneg (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) (norm_nonneg (V - W))
    refine (WeightedSupFun.norm_le_iff hγρ0).mpr fun x ↦ ?_
    change |Tπ V x - Tπ W x| ≤ (p.γ * ρ) * ‖V - W‖ * aoiWeight ρ x
    have hdiff : Tπ V x - Tπ W x =
        p.γ * (p.actionProb (π x) * (V (succState x (π x)) - W (succState x (π x))) +
          (1 - p.actionProb (π x)) * (V (failState x) - W (failState x))) := by
      dsimp only [Tπ, WeightedSupFun.ofFun_apply]
      ring
    have hsucc : |V (succState x (π x)) - W (succState x (π x))| ≤
        ‖V - W‖ * (ρ * aoiWeight ρ x) := by
      have h1 := WeightedSupFun.abs_apply_le_norm_mul (V - W) (succState x (π x))
      rw [WeightedSupFun.coe_sub] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (aoiWeight_succState_le hρ.le x (π x))
        (norm_nonneg (V - W)))
    have hfail : |V (failState x) - W (failState x)| ≤ ‖V - W‖ * (ρ * aoiWeight ρ x) := by
      have h1 := WeightedSupFun.abs_apply_le_norm_mul (V - W) (failState x)
      rw [WeightedSupFun.coe_sub, aoiWeight_failState x] at h1
      exact h1
    rw [hdiff, abs_mul, abs_of_pos hp.γ_pos]
    calc
      p.γ * |p.actionProb (π x) * (V (succState x (π x)) - W (succState x (π x))) +
          (1 - p.actionProb (π x)) * (V (failState x) - W (failState x))|
          ≤ p.γ * (p.actionProb (π x) * |V (succState x (π x)) - W (succState x (π x))| +
              (1 - p.actionProb (π x)) * |V (failState x) - W (failState x)|) := by
            refine mul_le_mul_of_nonneg_left ?_ hp.γ_pos.le
            calc
              |p.actionProb (π x) * (V (succState x (π x)) - W (succState x (π x))) +
                  (1 - p.actionProb (π x)) * (V (failState x) - W (failState x))|
                  ≤ |p.actionProb (π x) * (V (succState x (π x)) - W (succState x (π x)))| +
                      |(1 - p.actionProb (π x)) * (V (failState x) - W (failState x))| :=
                    abs_add_le _ _
              _ = p.actionProb (π x) * |V (succState x (π x)) - W (succState x (π x))| +
                    (1 - p.actionProb (π x)) * |V (failState x) - W (failState x)| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (hp.actionProb_nonneg (π x)),
                    abs_of_nonneg (hp.one_sub_actionProb_nonneg (π x))]
        _ ≤ p.γ * (p.actionProb (π x) * (‖V - W‖ * (ρ * aoiWeight ρ x)) +
              (1 - p.actionProb (π x)) * (‖V - W‖ * (ρ * aoiWeight ρ x))) := by
            gcongr
            · exact hp.γ_pos.le
            · exact hp.actionProb_nonneg (π x)
            · exact hp.one_sub_actionProb_nonneg (π x)
        _ = (p.γ * ρ) * ‖V - W‖ * aoiWeight ρ x := by ring
  obtain ⟨K, hK0, hK⟩ := add_const_le_mul_aoiWeight hρ (p.c₂ + p.γ / (1 - p.γ))
  have h1γ : 0 < 1 - p.γ := hp.one_sub_γ_pos
  have hJ_bdd : ∀ x : ReachableState,
      |stationaryExpectedCost p π x| ≤ (K / (1 - p.γ)) * aoiWeight ρ x := fun x ↦ by
    have hnn := expectedDiscountedCost_nonneg hp π.toCausal x
    have hle := expectedDiscountedCost_le hp π.toCausal x
    rw [stationaryExpectedCost_def, abs_of_nonneg hnn]
    have heq : ((x.αm : ℝ) + p.c₂) / (1 - p.γ) + p.γ / (1 - p.γ) ^ 2 =
        ((x.αm : ℝ) + (p.c₂ + p.γ / (1 - p.γ))) / (1 - p.γ) := by
      field_simp [h1γ.ne']
      ring
    rw [heq, le_div_iff₀ h1γ] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ h1γ]
    exact hle.trans (hK x)
  let Jw : WeightedSupFun ReachableState (aoiWeight ρ) :=
    WeightedSupFun.ofFun (stationaryExpectedCost p π) (div_nonneg hK0 h1γ.le) hJ_bdd
  have hfix_J : Tπ Jw = Jw := by
    ext x
    exact (stationaryExpectedCost_eq_bellman hp π x).symm
  let Vw := optValWeighted p hp ρ hρ hγρ
  have hfix_V : Tπ Vw = Vw := by
    ext x
    dsimp only [Tπ, Vw]
    rw [WeightedSupFun.ofFun_apply]
    simp_rw [← optVal_eq_optValWeighted hp hρ hγρ]
    rw [← optQ_apply, hgreedy x]
  have hJ_uniq := closedContractingFixedPoint_unique Set.univ_nonempty isClosed_univ
    (Set.mapsTo_univ _ _) (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hγρ
    (dist_le_of_norm_sub_le fun V _ W _ ↦ hcontr V W) (Set.mem_univ _) hfix_J
  have hV_uniq := closedContractingFixedPoint_unique Set.univ_nonempty isClosed_univ
    (Set.mapsTo_univ _ _) (mul_nonneg hp.γ_pos.le (zero_lt_one.trans hρ).le) hγρ
    (dist_le_of_norm_sub_le fun V _ W _ ↦ hcontr V W) (Set.mem_univ _) hfix_V
  have hJV : Jw = Vw := hJ_uniq.trans hV_uniq.symm
  rw [optVal_eq_optValWeighted hp hρ hγρ s]
  exact congrArg (fun f : WeightedSupFun ReachableState (aoiWeight ρ) ↦ f s) hJV

/-- Optimal value achieved by the canonical greedy policy `optPolicy p`:
`stationaryExpectedCost p (optPolicy p) s = optVal p s`. -/
theorem stationaryExpectedCost_optPolicy {p : ISACParams} (hp : IsOrderedISAC p)
    (s : ReachableState) :
    stationaryExpectedCost p (optPolicy p) s = optVal p s :=
  stationaryExpectedCost_eq_optVal_of_greedy hp (optPolicy p) (optQ_optPolicy hp) s

/-- Global optimality of `optPolicy p` over all causal policies `π`. -/
theorem optPolicy_isOptimal {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (s : ReachableState) :
    stationaryExpectedCost p (optPolicy p) s ≤ expectedDiscountedCost p π s := by
  rw [stationaryExpectedCost_optPolicy hp s]
  exact optVal_le_expectedDiscountedCost hp π s

/-- Optimality of `optPolicy p` over all stationary deterministic policies `π`. -/
theorem optPolicy_isOptimal_stationary {p : ISACParams} (hp : IsOrderedISAC p)
    (π : StationaryPolicy) (s : ReachableState) :
    stationaryExpectedCost p (optPolicy p) s ≤ stationaryExpectedCost p π s :=
  optPolicy_isOptimal hp π.toCausal s

/-! ### Invariant Function Class `ℱ` and Preservation Lemmas (Lemmas 1–3) -/

/-- Coordinatewise monotonicity on `ReachableState`: `s ≤ t → V s ≤ V t`. -/
def IsCoordNondecreasing (V : ReachableState → ℝ) : Prop :=
  ∀ ⦃s t : ReachableState⦄, s ≤ t → V s ≤ V t

/-- Equational unfolding of `IsCoordNondecreasing`. -/
theorem isCoordNondecreasing_def (V : ReachableState → ℝ) :
    IsCoordNondecreasing V ↔ ∀ ⦃s t : ReachableState⦄, s ≤ t → V s ≤ V t := Iff.rfl

/-- Rowwise discrete concavity in `α^m` for every fixed `α^b ≥ 1`:
`V(m + 2, b) - 2 * V(m + 1, b) + V(m, b) ≤ 0` for all `1 ≤ b ≤ m`. -/
def IsRowwiseDiscretelyConcave (V : ReachableState → ℝ) : Prop :=
  ∀ (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m),
    V (ReachableState.mkState (m + 2) b hb (by omega)) -
      2 * V (ReachableState.mkState (m + 1) b hb (by omega)) +
      V (ReachableState.mkState m b hb hbm) ≤ 0

/-- Equational unfolding of `IsRowwiseDiscretelyConcave`. -/
theorem isRowwiseDiscretelyConcave_def (V : ReachableState → ℝ) :
    IsRowwiseDiscretelyConcave V ↔
      ∀ (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m),
        V (ReachableState.mkState (m + 2) b hb (by omega)) -
          2 * V (ReachableState.mkState (m + 1) b hb (by omega)) +
          V (ReachableState.mkState m b hb hbm) ≤ 0 := Iff.rfl

/-- Antitonicity of horizontal one-step differences for a rowwise discretely concave function:
for `1 ≤ b ≤ m₁ ≤ m₂`, `V(m₂ + 1, b) - V(m₂, b) ≤ V(m₁ + 1, b) - V(m₁, b)`. -/
theorem IsRowwiseDiscretelyConcave.diff_antitone {V : ReachableState → ℝ}
    (hV : IsRowwiseDiscretelyConcave V) {m₁ m₂ b : ℕ} (hb : 1 ≤ b) (hbm₁ : b ≤ m₁)
    (h12 : m₁ ≤ m₂) :
    V (ReachableState.mkState (m₂ + 1) b hb (by omega)) -
      V (ReachableState.mkState m₂ b hb (by omega)) ≤
      V (ReachableState.mkState (m₁ + 1) b hb (by omega)) -
        V (ReachableState.mkState m₁ b hb hbm₁) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep :
        V (ReachableState.mkState (m₁ + (k + 1) + 1) b hb (by omega)) -
          2 * V (ReachableState.mkState (m₁ + (k + 1)) b hb (by omega)) +
          V (ReachableState.mkState (m₁ + k) b hb (by omega)) ≤ 0 := by
      simpa only [Nat.add_assoc] using hV (m₁ + k) b hb (by omega)
    have ihk := ih (by omega)
    simp only [Nat.add_assoc] at ihk
    linarith

/-- Function class `ℱ` of coordinatewise nondecreasing, rowwise discretely concave functions
on `ReachableState`. -/
def InClassF (V : ReachableState → ℝ) : Prop :=
  IsCoordNondecreasing V ∧ IsRowwiseDiscretelyConcave V

/-- Equational unfolding of `InClassF`. -/
theorem inClassF_def (V : ReachableState → ℝ) :
    InClassF V ↔ IsCoordNondecreasing V ∧ IsRowwiseDiscretelyConcave V := Iff.rfl

/-- Lemma 1: If `V` is coordinatewise nondecreasing,
then `T V` is also coordinatewise nondecreasing. -/
theorem bellmanFun_isCoordNondecreasing {p : ISACParams} (hp : IsOrderedISAC p)
    {V : ReachableState → ℝ} (hV : IsCoordNondecreasing V) :
    IsCoordNondecreasing (bellmanFun p V) := by
  intro s t hst
  rw [le_bellmanFun_iff]
  intro u
  refine (bellmanFun_le p V s u).trans ?_
  simp only [bellmanQ_apply]
  have hg : stageCost p s u ≤ stageCost p t u := stageCost_mono p hst u
  have h1 : p.actionProb u * V (succState s u) ≤ p.actionProb u * V (succState t u) :=
    mul_le_mul_of_nonneg_left (hV (succState_mono hst u)) (hp.actionProb_nonneg u)
  have h2 : (1 - p.actionProb u) * V (failState s) ≤ (1 - p.actionProb u) * V (failState t) :=
    mul_le_mul_of_nonneg_left (hV (failState_mono hst)) (hp.one_sub_actionProb_nonneg u)
  have h3 : p.γ * (p.actionProb u * V (succState s u) + (1 - p.actionProb u) * V (failState s)) ≤
      p.γ * (p.actionProb u * V (succState t u) + (1 - p.actionProb u) * V (failState t)) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp.γ_pos.le
  linarith

/-- Lemma 2: If `V` is discretely concave in
`α^m` for every fixed `α^b`, then `T V` is also discretely concave in `α^m`. -/
theorem bellmanFun_isRowwiseDiscretelyConcave {p : ISACParams} (hp : IsOrderedISAC p)
    {V : ReachableState → ℝ} (hV : IsRowwiseDiscretelyConcave V) :
    IsRowwiseDiscretelyConcave (bellmanFun p V) := by
  intro m b hb hbm
  let s0 := ReachableState.mkState m b hb hbm
  let s1 := ReachableState.mkState (m + 1) b hb (by omega)
  let s2 := ReachableState.mkState (m + 2) b hb (by omega)
  obtain ⟨u, hu⟩ := exists_eq_bellmanFun p V s1
  have hle0 : bellmanFun p V s0 ≤ bellmanQ p V s0 u := bellmanFun_le p V s0 u
  have hle2 : bellmanFun p V s2 ≤ bellmanQ p V s2 u := bellmanFun_le p V s2 u
  have hq : bellmanQ p V s2 u - 2 * bellmanQ p V s1 u + bellmanQ p V s0 u ≤ 0 := by
    have hV1 : V (ReachableState.mkState (m + 3) 1 le_rfl (by omega)) -
        2 * V (ReachableState.mkState (m + 2) 1 le_rfl (by omega)) +
        V (ReachableState.mkState (m + 1) 1 le_rfl (by omega)) ≤ 0 := by
      simpa using hV (m + 1) 1 le_rfl (by omega)
    have hVb : V (ReachableState.mkState (m + 3) (b + 1) (by omega) (by omega)) -
        2 * V (ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega)) +
        V (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega)) ≤ 0 := by
      simpa using hV (m + 1) (b + 1) (by omega) (by omega)
    have hγ : 0 ≤ p.γ := hp.γ_pos.le
    cases u
    · have hlam0 : 0 ≤ p.lam₀ := hp.lam₀_pos.le
      have h1lam0 : 0 ≤ 1 - p.lam₀ := sub_nonneg.mpr hp.lam₀_lt_one.le
      have hγlam0 : 0 ≤ p.γ * p.lam₀ := mul_nonneg hγ hlam0
      have hγ1lam0 : 0 ≤ p.γ * (1 - p.lam₀) := mul_nonneg hγ h1lam0
      have hsucc0 : succState s0 .sense =
          ReachableState.mkState (m + 1) 1 le_rfl (by omega) := by ext <;> rfl
      have hsucc1 : succState s1 .sense =
          ReachableState.mkState (m + 2) 1 le_rfl (by omega) := by ext <;> rfl
      have hsucc2 : succState s2 .sense =
          ReachableState.mkState (m + 3) 1 le_rfl (by omega) := by ext <;> rfl
      have hfail0 : failState s0 =
          ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega) := by ext <;> rfl
      have hfail1 : failState s1 =
          ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega) := by ext <;> rfl
      have hfail2 : failState s2 =
          ReachableState.mkState (m + 3) (b + 1) (by omega) (by omega) := by ext <;> rfl
      rw [bellmanQ_sense, bellmanQ_sense, bellmanQ_sense,
        hsucc0, hsucc1, hsucc2, hfail0, hfail1, hfail2]
      simp only [s0, s1, s2, ReachableState.αm_mkState, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      nlinarith
    · have h1lam1 : 0 ≤ 1 - p.lam₁ := sub_nonneg.mpr hp.lam₁_lt_one.le
      have hγ1lam1 : 0 ≤ p.γ * (1 - p.lam₁) := mul_nonneg hγ h1lam1
      have hsucc0 : succState s0 .comm =
          ReachableState.mkState (b + 1) (b + 1) (by omega) (by omega) := by ext <;> rfl
      have hsucc1 : succState s1 .comm =
          ReachableState.mkState (b + 1) (b + 1) (by omega) (by omega) := by ext <;> rfl
      have hsucc2 : succState s2 .comm =
          ReachableState.mkState (b + 1) (b + 1) (by omega) (by omega) := by ext <;> rfl
      have hfail0 : failState s0 =
          ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega) := by ext <;> rfl
      have hfail1 : failState s1 =
          ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega) := by ext <;> rfl
      have hfail2 : failState s2 =
          ReachableState.mkState (m + 3) (b + 1) (by omega) (by omega) := by ext <;> rfl
      rw [bellmanQ_comm, bellmanQ_comm, bellmanQ_comm,
        hsucc0, hsucc1, hsucc2, hfail0, hfail1, hfail2]
      simp only [s0, s1, s2, ReachableState.αm_mkState, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      nlinarith
    · have h1lam2 : 0 ≤ 1 - p.lam₂ := sub_nonneg.mpr hp.lam₂_lt_one.le
      have hγ1lam2 : 0 ≤ p.γ * (1 - p.lam₂) := mul_nonneg hγ h1lam2
      have hsucc0 : succState s0 .joint =
          ReachableState.mkState (b + 1) 1 le_rfl (by omega) := by ext <;> rfl
      have hsucc1 : succState s1 .joint =
          ReachableState.mkState (b + 1) 1 le_rfl (by omega) := by ext <;> rfl
      have hsucc2 : succState s2 .joint =
          ReachableState.mkState (b + 1) 1 le_rfl (by omega) := by ext <;> rfl
      have hfail0 : failState s0 =
          ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega) := by ext <;> rfl
      have hfail1 : failState s1 =
          ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega) := by ext <;> rfl
      have hfail2 : failState s2 =
          ReachableState.mkState (m + 3) (b + 1) (by omega) (by omega) := by ext <;> rfl
      rw [bellmanQ_joint, bellmanQ_joint, bellmanQ_joint,
        hsucc0, hsucc1, hsucc2, hfail0, hfail1, hfail2]
      simp only [s0, s1, s2, ReachableState.αm_mkState, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      nlinarith
  linarith

/-- Invariance of the function class `ℱ` under the Bellman operator `T`. -/
theorem bellmanFun_inClassF {p : ISACParams} (hp : IsOrderedISAC p)
    {V : ReachableState → ℝ} (hV : InClassF V) :
    InClassF (bellmanFun p V) :=
  ⟨bellmanFun_isCoordNondecreasing hp hV.1, bellmanFun_isRowwiseDiscretelyConcave hp hV.2⟩

/-- Pointwise convergence preserves membership in `ℱ`. -/
theorem inClassF_of_tendsto {Vseq : ℕ → ReachableState → ℝ} {V : ReachableState → ℝ}
    (hF : ∀ n : ℕ, InClassF (Vseq n))
    (htend : ∀ s : ReachableState, Tendsto (fun n ↦ Vseq n s) atTop (𝓝 (V s))) :
    InClassF V := by
  refine ⟨fun s t hst ↦ le_of_tendsto_of_tendsto (htend s) (htend t)
    (Eventually.of_forall fun n ↦ (hF n).1 hst), fun m b hb hbm ↦ ?_⟩
  set s0 := ReachableState.mkState m b hb hbm
  set s1 := ReachableState.mkState (m + 1) b hb (by omega)
  set s2 := ReachableState.mkState (m + 2) b hb (by omega)
  have hlim : Tendsto (fun n ↦ Vseq n s2 - 2 * Vseq n s1 + Vseq n s0) atTop
      (𝓝 (V s2 - 2 * V s1 + V s0)) :=
    ((htend s2).sub (tendsto_const_nhds.mul (htend s1))).add (htend s0)
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ (hF n).2 m b hb hbm)

/-- Lemma 3: The optimal value function `V^*` belongs to `ℱ`. -/
theorem optVal_inClassF {p : ISACParams} (hp : IsOrderedISAC p) :
    InClassF (optVal p) := by
  let ρ := canonicalRho p
  have hρ : 1 < ρ := one_lt_canonicalRho hp
  have hγρ : p.γ * ρ < 1 := γ_mul_canonicalRho_lt_one hp
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  let V0 : WeightedSupFun ReachableState (aoiWeight ρ) := 0
  have hV0 : InClassF (V0 : ReachableState → ℝ) :=
    ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ by simp [V0]⟩
  have hiter : ∀ n : ℕ, InClassF (((bellmanWeightedOp p hp ρ hρ)^[n] V0 :
      WeightedSupFun ReachableState (aoiWeight ρ)) : ReachableState → ℝ) := by
    intro n
    induction n with
    | zero => exact hV0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hsub := bellmanFun_inClassF hp ih
      have hcoe : ⇑(bellmanWeightedOp p hp ρ hρ ((bellmanWeightedOp p hp ρ hρ)^[n] V0)) =
          bellmanFun p ⇑((bellmanWeightedOp p hp ρ hρ)^[n] V0) := by
        ext x
        exact bellmanWeightedOp_apply p hp ρ hρ _ x
      rw [hcoe]
      exact hsub
  exact inClassF_of_tendsto hiter fun s ↦ tendsto_bellmanIterate_optVal hp hρ hγρ V0 s

end Papers.arxiv_2605_24714
