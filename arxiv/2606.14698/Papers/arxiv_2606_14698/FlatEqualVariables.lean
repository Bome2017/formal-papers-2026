module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvan Arulandu, "Resolving the Edge of a
   Quantum Pyramid", arXiv:2606.14698 (v1), https://arxiv.org/abs/2606.14698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.EqualVariables
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Equal Variables Theorem and Discrepancy Analysis (`flat.tex:100-118`)

This module exposes Cîrtoaje's Equal Variables Theorem (Theorem 9) and its extremizer
pattern uniqueness proposition (Proposition 10) from Section 3.2 of `arXiv:2606.14698v1`
(*Resolving the Edge of a Quantum Pyramid* by Alvan Arulandu) inside `Papers.arxiv_2606_14698`,
alongside supporting witnesses and repairs for the statement discrepancies in
`flat.tex:100-118`, proved strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_14698.eqv_neg`: repaired Theorem 9 (Part 1, $k < 0$) and
  Proposition 10 on $(0, \infty)^d$.
- `Papers.arxiv_2606_14698.eqv_zero`: Theorem 9 (Part 1, $k = 0$ fixed product)
  and Proposition 10.
- `Papers.arxiv_2606_14698.eqv_pos_atBot`: repaired Theorem 9 (Part 2,
  $k > 0, k \neq 1$, $\lim_{t \to 0^+} f(t) = -\infty$) and Proposition 10 on
  $(0, \infty)^d$.
- `Papers.arxiv_2606_14698.eqv_pos_continuous_max`,
  `Papers.arxiv_2606_14698.eqv_pos_continuous_min`: repaired Theorem 9 (Parts 2
  and 3 under the right-continuity waiver at $0$, $k > 0, k \neq 1$) and Proposition
  10 on $[0, \infty)^d$.
- `Papers.arxiv_2606_14698.eqv_pos_tendsto_atTop_unsatisfiable`: disproof showing the literal
  hypothesis $\lim_{t \to 0^+} f(t) = +\infty$ of `flat.tex:109` cannot hold when $k > 0$,
  $k \neq 1$, and $u \mapsto f'(u^{1/(k-1)})$ is strictly convex on $(0, \infty)$.
- `Papers.arxiv_2606_14698.eqv_pos_atBot_zero_boundary_counterexample`: total-function
  boundary-zero obstruction on $d = 3$, $k = 2$, $a = (0, 1, 1)$ showing why strict positivity
  $a_i > 0$ and $x_i > 0$ is needed in `flat.tex:101, 108` when $\lim_{t \to 0^+} f(t) = -\infty$.
- `Papers.arxiv_2606_14698.eqv_repaired_witnesses`: joint non-vacuity and strict separation
  witnesses across all repaired regimes.

## Source correspondence

- `flat.tex`: lines 100–118 (Theorem 9, Proposition 10).

## Formalization notes

See `README.md#formalization-notes` for the domain and hypothesis repairs on `flat.tex:100-118`
(`eqv_pos_tendsto_atTop_unsatisfiable` and `eqv_pos_atBot_zero_boundary_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Real Set
open scoped Topology

/-- Repaired Theorem 9 (Part 1, `k < 0`) and Proposition 10
(`flat.tex:100-118`): on the positive ordered level set `S ⊆ (0, ∞)^d`, `∑ i, f (x i)` attains
both a global maximum (in `x₀ = ⋯ = x_{d-2} ≤ x_{d-1}`) and a global minimum (in
`x₀ ≤ x₁ = ⋯ = x_{d-1}`), and every global extremizer lies in the corresponding family. -/
theorem eqv_neg {d : ℕ} (hd : 3 ≤ d) {k : ℝ} (hk : k < 0) {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    let S : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 < x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∑ i, x i ^ k = ∑ i, a i ^ k)}
    (∃ x_max ∈ S, (∀ y ∈ S, ∑ i, f (y i) ≤ ∑ i, f (x_max i)) ∧
        ∀ i : Fin d, i.1 + 1 < d → x_max i = x_max ⟨0, by omega⟩) ∧
      (∃ x_min ∈ S, (∀ y ∈ S, ∑ i, f (x_min i) ≤ ∑ i, f (y i)) ∧
        ∀ i : Fin d, 0 < i.1 → x_min i = x_min ⟨d - 1, by omega⟩) ∧
      (∀ x ∈ S, (∀ y ∈ S, ∑ i, f (y i) ≤ ∑ i, f (x i)) →
        ∀ i : Fin d, i.1 + 1 < d → x i = x ⟨0, by omega⟩) ∧
      (∀ x ∈ S, (∀ y ∈ S, ∑ i, f (x i) ≤ ∑ i, f (y i)) →
        ∀ i : Fin d, 0 < i.1 → x i = x ⟨d - 1, by omega⟩) := by
  intro S
  obtain ⟨⟨x_max, hx_max_mem, hx_max_opt⟩, huniq_max⟩ :=
    Real.equalVariables_neg_max hd hk hf_diff hg_conv ha
  obtain ⟨⟨x_min, hx_min_mem, hx_min_opt⟩, huniq_min⟩ :=
    Real.equalVariables_neg_min hd hk hf_diff hg_conv ha
  exact ⟨⟨x_max, hx_max_mem, hx_max_opt, huniq_max x_max hx_max_mem hx_max_opt⟩,
    ⟨x_min, hx_min_mem, hx_min_opt, huniq_min x_min hx_min_mem hx_min_opt⟩,
    huniq_max, huniq_min⟩

/-- Theorem 9 (Part 1, fixed-product case `k = 0`) and Proposition 10
(`flat.tex:100-118`): assuming `a_i ≥ 0` and `∏ i, a i > 0`, on
`S₀ = {x ∈ [0, ∞)^d | Monotone x, ∑ x = ∑ a, ∏ x = ∏ a}`, `∑ i, f (x i)` attains both a global
maximum (in `x₀ = ⋯ = x_{d-2} ≤ x_{d-1}`) and a global minimum (in `x₀ ≤ x₁ = ⋯ = x_{d-1}`), and
every global extremizer lies in the corresponding family. -/
theorem eqv_zero {d : ℕ} (hd : 3 ≤ d) {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f u⁻¹))
    {a : Fin d → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha_prod : 0 < ∏ i, a i) :
    let S₀ : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 ≤ x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∏ i, x i = ∏ i, a i)}
    (∃ x_max ∈ S₀, (∀ y ∈ S₀, ∑ i, f (y i) ≤ ∑ i, f (x_max i)) ∧
        ∀ i : Fin d, i.1 + 1 < d → x_max i = x_max ⟨0, by omega⟩) ∧
      (∃ x_min ∈ S₀, (∀ y ∈ S₀, ∑ i, f (x_min i) ≤ ∑ i, f (y i)) ∧
        ∀ i : Fin d, 0 < i.1 → x_min i = x_min ⟨d - 1, by omega⟩) ∧
      (∀ x ∈ S₀, (∀ y ∈ S₀, ∑ i, f (y i) ≤ ∑ i, f (x i)) →
        ∀ i : Fin d, i.1 + 1 < d → x i = x ⟨0, by omega⟩) ∧
      (∀ x ∈ S₀, (∀ y ∈ S₀, ∑ i, f (x i) ≤ ∑ i, f (y i)) →
        ∀ i : Fin d, 0 < i.1 → x i = x ⟨d - 1, by omega⟩) := by
  intro S₀
  have ha_pos : ∀ i : Fin d, 0 < a i := fun i ↦ by
    refine lt_of_le_of_ne (ha_nn i) fun h0 ↦ ?_
    have hp0 : ∏ j, a j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
    linarith [ha_prod]
  let S₀_pos : Set (Fin d → ℝ) :=
    {x | (∀ i, 0 < x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∏ i, x i = ∏ i, a i)}
  have hS_eq : S₀ = S₀_pos := by
    ext x
    refine ⟨fun ⟨hx_nn, hm, hs, hp⟩ ↦ ⟨fun i ↦ ?_, hm, hs, hp⟩,
      fun ⟨hx_pos, hm, hs, hp⟩ ↦ ⟨fun i ↦ (hx_pos i).le, hm, hs, hp⟩⟩
    refine lt_of_le_of_ne (hx_nn i) fun h0 ↦ ?_
    have hp0 : ∏ j, x j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
    linarith [ha_prod, hp]
  rw [hS_eq]
  obtain ⟨⟨x_max, hx_max_mem, hx_max_opt⟩, huniq_max⟩ :=
    Real.equalVariables_zero_max hd hf_diff hg_conv ha_pos
  obtain ⟨⟨x_min, hx_min_mem, hx_min_opt⟩, huniq_min⟩ :=
    Real.equalVariables_zero_min hd hf_diff hg_conv ha_pos
  exact ⟨⟨x_max, hx_max_mem, hx_max_opt, huniq_max x_max hx_max_mem hx_max_opt⟩,
    ⟨x_min, hx_min_mem, hx_min_opt, huniq_min x_min hx_min_mem hx_min_opt⟩,
    huniq_max, huniq_min⟩

/-- Repaired Theorem 9 (Part 2, `0 < k`, `k ≠ 1`, `lim_{0⁺} f = -∞`) and
Proposition 10 (`flat.tex:100-118`): on the positive ordered level set
`S ⊆ (0, ∞)^d`, `∑ i, f (x i)` attains a global maximum in `x₀ = ⋯ = x_{d-2} ≤ x_{d-1}`, and
every global maximizer lies in this family. -/
theorem eqv_pos_atBot {d : ℕ} (hd : 3 ≤ d) {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hlim : Tendsto f (nhdsWithin 0 (Ioi 0)) atBot)
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    let S : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 < x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∑ i, x i ^ k = ∑ i, a i ^ k)}
    (∃ x_max ∈ S, (∀ y ∈ S, ∑ i, f (y i) ≤ ∑ i, f (x_max i)) ∧
        ∀ i : Fin d, i.1 + 1 < d → x_max i = x_max ⟨0, by omega⟩) ∧
      ∀ x ∈ S, (∀ y ∈ S, ∑ i, f (y i) ≤ ∑ i, f (x i)) →
        ∀ i : Fin d, i.1 + 1 < d → x i = x ⟨0, by omega⟩ := by
  intro S
  obtain ⟨⟨x_max, hx_max_mem, hx_max_opt⟩, huniq_max⟩ :=
    Real.equalVariables_pos_max_of_tendsto_atBot hd hk hk1 hf_diff hlim hg_conv ha
  exact ⟨⟨x_max, hx_max_mem, hx_max_opt, huniq_max x_max hx_max_mem hx_max_opt⟩, huniq_max⟩

/-- Repaired Theorem 9 (Part 2 with continuity-at-0 waiver) and Proposition 10
(`flat.tex:100-118`): for `0 < k`, `k ≠ 1`, and `f` right-continuous at
`0`, `∑ i, f (x i)` attains a global maximum on `S ⊆ [0, ∞)^d` in `x₀ = ⋯ = x_{d-2} ≤ x_{d-1}`
(with `0 < x₀` when `a` has two positive coordinates), and every maximizer has this form. -/
theorem eqv_pos_continuous_max {d : ℕ} (hd : 3 ≤ d) {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1)
    {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) :
    let S : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 ≤ x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∑ i, x i ^ k = ∑ i, a i ^ k)}
    (∃ x_max ∈ S, (∀ y ∈ S, ∑ i, f (y i) ≤ ∑ i, f (x_max i)) ∧
        (∀ i : Fin d, i.1 + 1 < d → x_max i = x_max ⟨0, by omega⟩) ∧
          ((∃ i j : Fin d, i ≠ j ∧ 0 < a i ∧ 0 < a j) → 0 < x_max ⟨0, by omega⟩)) ∧
      ∀ x ∈ S, (∀ y ∈ S, ∑ i, f (y i) ≤ ∑ i, f (x i)) →
        (∀ i : Fin d, i.1 + 1 < d → x i = x ⟨0, by omega⟩) ∧
          ((∃ i j : Fin d, i ≠ j ∧ 0 < a i ∧ 0 < a j) → 0 < x ⟨0, by omega⟩) := by
  intro S
  obtain ⟨⟨x_max, hx_max_mem, hx_max_opt⟩, huniq_max⟩ :=
    Real.equalVariables_pos_max_of_continuousWithinAt hd hk hk1 hf_diff hf0 hg_conv ha
  exact ⟨⟨x_max, hx_max_mem, hx_max_opt, huniq_max x_max hx_max_mem hx_max_opt⟩, huniq_max⟩

/-- Repaired Theorem 9 (Part 3 with continuity-at-0 waiver) and Proposition 10
(`flat.tex:109-118`): for `0 < k`, `k ≠ 1`, and `f` right-continuous at
`0`, `∑ i, f (x i)` attains a global minimum on `S ⊆ [0, ∞)^d` with a zero prefix followed by at
most one intermediate entry and equal upper entries, and every minimizer has this form. -/
theorem eqv_pos_continuous_min {d : ℕ} (hd : 3 ≤ d) {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1)
    {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) :
    let S : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 ≤ x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∑ i, x i ^ k = ∑ i, a i ^ k)}
    (∃ x_min ∈ S, (∀ y ∈ S, ∑ i, f (x_min i) ≤ ∑ i, f (y i)) ∧
        ∃ j : Fin d, (∀ i : Fin d, i < j → x_min i = 0) ∧
          ∀ i : Fin d, j < i → x_min i = x_min ⟨d - 1, by omega⟩) ∧
      ∀ x ∈ S, (∀ y ∈ S, ∑ i, f (x i) ≤ ∑ i, f (y i)) →
        ∃ j : Fin d, (∀ i : Fin d, i < j → x i = 0) ∧
          ∀ i : Fin d, j < i → x i = x ⟨d - 1, by omega⟩ := by
  intro S
  obtain ⟨⟨x_min, hx_min_mem, hx_min_opt⟩, huniq_min⟩ :=
    Real.equalVariables_pos_min_of_continuousWithinAt hd hk hk1 hf_diff hf0 hg_conv ha
  exact ⟨⟨x_min, hx_min_mem, hx_min_opt, huniq_min x_min hx_min_mem hx_min_opt⟩, huniq_min⟩

/-- Disproof of the literal `lim_{t → 0⁺} f(t) = +∞` hypothesis in Part 3 of Theorem 9
(`flat.tex:109`): for every `0 < k` (`k ≠ 1`) and every `f` differentiable on `(0, ∞)` with
`u ↦ deriv f (u ^ (1 / (k - 1)))` strictly convex on `(0, ∞)`, `f` cannot diverge to `+∞` as
`t → 0⁺`. -/
theorem eqv_pos_tendsto_atTop_unsatisfiable {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1))))) :
    ¬ Tendsto f (nhdsWithin 0 (Ioi 0)) atTop :=
  Real.not_tendsto_atTop_of_convexOn_deriv_rpow hk hk1 hf_diff hg_conv.convexOn

/-- Total-function boundary-zero witness (`d = 3`, `k = 2`, `a = ![0, 1, 1]`, `f(t) = -t⁻¹` on
`(0, ∞)` with `f(0) = 0`) showing why strict positivity `0 < a i` and `0 < x i` is necessary in
Theorem 9 Part 2 (`flat.tex:101, 108`) under a total real-valued encoding when
`lim_{t → 0⁺} f(t) = -∞`: all stated hypotheses on `f` and `0 ≤ a_i` hold, yet `a` is the unique
global maximizer on `[0, ∞)^3` and strictly beats every feasible point satisfying `x 0 = x 1`
(despite `a 0 ≠ a 1`). -/
theorem eqv_pos_atBot_zero_boundary_counterexample :
    let a : Fin 3 → ℝ := ![0, 1, 1]
    let S : Set (Fin 3 → ℝ) :=
      {x | (∀ i, 0 ≤ x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧
        (∑ i, x i ^ (2 : ℝ) = ∑ i, a i ^ (2 : ℝ))}
    let f : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else -t⁻¹
    DifferentiableOn ℝ f (Ioi 0) ∧
      Tendsto f (nhdsWithin 0 (Ioi 0)) atBot ∧
      StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / ((2 : ℝ) - 1)))) ∧
      (∀ i, 0 ≤ a i) ∧ a ∈ S ∧
      (∀ x ∈ S, ∑ i, f (x i) ≤ ∑ i, f (a i)) ∧
      (∀ x ∈ S, x 0 = x 1 → ∑ i, f (x i) < ∑ i, f (a i)) ∧
      a 0 ≠ a 1 := by
  intro a S f
  have hf_eq : EqOn f (fun t : ℝ ↦ -t⁻¹) (Ioi 0) := fun t ht ↦ by
    dsimp [f]; rw [ite_eq_right_iff]; intro hle; exact absurd (mem_Ioi.mp ht) hle.not_gt
  have hf_diff : DifferentiableOn ℝ f (Ioi 0) :=
    DifferentiableOn.congr
      (show DifferentiableOn ℝ (fun t : ℝ ↦ -t⁻¹) (Ioi 0) from fun t ht ↦
        ((differentiableAt_inv (mem_Ioi.mp ht).ne').neg).differentiableWithinAt)
      (fun t ht ↦ hf_eq ht)
  have hlim : Tendsto f (nhdsWithin 0 (Ioi 0)) atBot :=
    (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero).congr'
      (eventually_nhdsWithin_of_forall fun _ ht ↦ (hf_eq ht).symm)
  have hg_conv :
      StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / ((2 : ℝ) - 1)))) := by
    have hz : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ u ^ (-2 : ℝ)) := by
      refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
        (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne') ?_
      rw [interior_Ioi]
      intro u hu v hv huv
      have hdu : deriv (fun w : ℝ ↦ w ^ (-2 : ℝ)) u = -2 * u ^ (-3 : ℝ) := by
        convert ((hasDerivAt_id' u).rpow_const (Or.inl hu.ne')).deriv using 2 <;> norm_num
      have hdv : deriv (fun w : ℝ ↦ w ^ (-2 : ℝ)) v = -2 * v ^ (-3 : ℝ) := by
        convert ((hasDerivAt_id' v).rpow_const (Or.inl hv.ne')).deriv using 2 <;> norm_num
      rw [hdu, hdv]
      have hpow : v ^ (-3 : ℝ) < u ^ (-3 : ℝ) := by
        have hpos : u ^ (3 : ℝ) < v ^ (3 : ℝ) :=
          Real.rpow_lt_rpow hu.le huv (by norm_num)
        have hinv := (inv_lt_inv₀ (Real.rpow_pos_of_pos hv _) (Real.rpow_pos_of_pos hu _)).mpr hpos
        simpa [Real.rpow_neg hu.le, Real.rpow_neg hv.le] using hinv
      linarith
    refine ⟨hz.1, fun u hu v hv huv p q hp hq hpq ↦ ?_⟩
    have hmem : p • u + q • v ∈ Ioi (0 : ℝ) := hz.1 hu hv hp.le hq.le hpq
    have hd_eq : ∀ w ∈ Ioi (0 : ℝ),
        deriv f (w ^ (1 / ((2 : ℝ) - 1))) = w ^ (-2 : ℝ) := fun w hw ↦ by
      rw [show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
      have hcongr : f =ᶠ[𝓝 w] fun t : ℝ ↦ -t⁻¹ :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hw) fun t ht ↦ hf_eq ht
      have hder : HasDerivAt (fun t : ℝ ↦ -t⁻¹) (w ^ (-2 : ℝ)) w := by
        convert (hasDerivAt_inv (mem_Ioi.mp hw).ne').neg using 1
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
          neg_neg]; ring
      exact (hcongr.deriv_eq).trans hder.deriv
    change deriv f ((p • u + q • v) ^ (1 / ((2 : ℝ) - 1))) <
      p • deriv f (u ^ (1 / ((2 : ℝ) - 1))) + q • deriv f (v ^ (1 / ((2 : ℝ) - 1)))
    rw [hd_eq _ hmem, hd_eq u hu, hd_eq v hv]
    exact hz.2 hu hv huv hp hq hpq
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have ha_mono : Monotone a := fun i j hij ↦ by
    rw [Fin.le_def] at hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [a]
  have ha_mem : a ∈ S := ⟨ha_nn, ha_mono, rfl, rfl⟩
  have hfa : ∑ i, f (a i) = -2 := by
    simp [Fin.sum_univ_three, a, f]; norm_num
  have ha_sum : ∑ i, a i = 2 := by simp [Fin.sum_univ_three, a]; norm_num
  have ha_sq : ∑ i, a i ^ (2 : ℝ) = 2 := by simp [Fin.sum_univ_three, a]; norm_num
  have hbound : ∀ x ∈ S, (∑ i, f (x i) ≤ -2) ∧ (x 0 = x 1 → ∑ i, f (x i) < -2) := by
    intro x ⟨hx_nn, hx_mono, hx_sum, hx_sq⟩
    rw [ha_sum, Fin.sum_univ_three] at hx_sum
    rw [ha_sq, Fin.sum_univ_three] at hx_sq
    simp only [Real.rpow_two] at hx_sq
    have h01 : x 0 ≤ x 1 := hx_mono (by decide)
    have h12 : x 1 ≤ x 2 := hx_mono (by decide)
    rcases eq_or_lt_of_le (hx_nn 0) with hx0 | hx0
    · have h12_eq : x 1 = x 2 := by
        have hdiff : (x 1 - x 2) ^ 2 = 0 := by nlinarith
        linarith [sq_eq_zero_iff.1 hdiff]
      have hx1 : x 1 = 1 := by linarith
      have hx2 : x 2 = 1 := by linarith
      have hsum_f : ∑ i, f (x i) = -2 := by
        rw [Fin.sum_univ_three, ← hx0, hx1, hx2]; simp [f]; norm_num
      refine ⟨hsum_f.le, fun h01_eq ↦ False.elim (by linarith)⟩
    · have hx1 : 0 < x 1 := hx0.trans_le h01
      have hx2 : 0 < x 2 := hx1.trans_le h12
      have hinv_ge : (9 : ℝ) / 2 ≤ (x 0)⁻¹ + (x 1)⁻¹ + (x 2)⁻¹ := by
        have h01_le : 2 ≤ x 0 / x 1 + x 1 / x 0 := by
          have : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg _
          have hmul : 0 ≤ (x 0 - x 1) ^ 2 / (x 0 * x 1) :=
            div_nonneg this (mul_pos hx0 hx1).le
          have hid : x 0 / x 1 + x 1 / x 0 - 2 = (x 0 - x 1) ^ 2 / (x 0 * x 1) := by
            field_simp [hx0.ne', hx1.ne']; ring
          linarith
        have h02_le : 2 ≤ x 0 / x 2 + x 2 / x 0 := by
          have : 0 ≤ (x 0 - x 2) ^ 2 := sq_nonneg _
          have hmul : 0 ≤ (x 0 - x 2) ^ 2 / (x 0 * x 2) :=
            div_nonneg this (mul_pos hx0 hx2).le
          have hid : x 0 / x 2 + x 2 / x 0 - 2 = (x 0 - x 2) ^ 2 / (x 0 * x 2) := by
            field_simp [hx0.ne', hx2.ne']; ring
          linarith
        have h12_le : 2 ≤ x 1 / x 2 + x 2 / x 1 := by
          have : 0 ≤ (x 1 - x 2) ^ 2 := sq_nonneg _
          have hmul : 0 ≤ (x 1 - x 2) ^ 2 / (x 1 * x 2) :=
            div_nonneg this (mul_pos hx1 hx2).le
          have hid : x 1 / x 2 + x 2 / x 1 - 2 = (x 1 - x 2) ^ 2 / (x 1 * x 2) := by
            field_simp [hx1.ne', hx2.ne']; ring
          linarith
        have hprod : (x 0 + x 1 + x 2) * ((x 0)⁻¹ + (x 1)⁻¹ + (x 2)⁻¹) =
            3 + (x 0 / x 1 + x 1 / x 0) + (x 0 / x 2 + x 2 / x 0) + (x 1 / x 2 + x 2 / x 1) := by
          field_simp [hx0.ne', hx1.ne', hx2.ne']; ring
        rw [hx_sum] at hprod
        linarith
      have hsum_f : ∑ i, f (x i) = -((x 0)⁻¹ + (x 1)⁻¹ + (x 2)⁻¹) := by
        rw [Fin.sum_univ_three, hf_eq hx0, hf_eq hx1, hf_eq hx2]; ring
      exact ⟨by linarith, fun _ ↦ by linarith⟩
  refine ⟨hf_diff, hlim, hg_conv, ha_nn, ha_mem,
    fun x hx ↦ (hbound x hx).1.trans_eq hfa.symm,
    fun x hx h01 ↦ (hbound x hx).2 h01 |>.trans_eq hfa.symm,
    by norm_num [a]⟩

/-- Joint non-vacuity and strict separation witnesses across all repaired cases of Theorem 9
and Proposition 10 (`k < 0`, `k = 0`, `k > 0` with `-∞` barrier, and `k > 0` with
continuity at `0` for both maximization and minimization). -/
theorem eqv_repaired_witnesses :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    (∃ x_min : Fin 3 → ℝ, (∀ i, 0 < x_min i) ∧ Monotone x_min ∧
        (∑ i, x_min i = ∑ i, a i) ∧ (∑ i, x_min i ^ (-1 : ℝ) = ∑ i, a i ^ (-1 : ℝ)) ∧
        x_min 1 = x_min 2 ∧ ∑ i, -(x_min i ^ (-2 : ℝ)) < ∑ i, -(a i ^ (-2 : ℝ))) ∧
      (∃ x₀ : Fin 3 → ℝ, (∀ i, 0 < x₀ i) ∧ Monotone x₀ ∧
        (∑ i, x₀ i = ∑ i, a i) ∧ (∏ i, x₀ i = ∏ i, a i) ∧
        x₀ 1 = x₀ 0 ∧ ∑ i, -(a i)⁻¹ < ∑ i, -(x₀ i)⁻¹) ∧
      (∃ x_bot : Fin 3 → ℝ, (∀ i, 0 < x_bot i) ∧ Monotone x_bot ∧
        (∑ i, x_bot i = ∑ i, a i) ∧ (∑ i, x_bot i ^ (2 : ℝ) = ∑ i, a i ^ (2 : ℝ)) ∧
        x_bot 1 = x_bot 0 ∧ ∑ i, -(a i)⁻¹ < ∑ i, -(x_bot i)⁻¹) ∧
      (∃ x_cmax : Fin 3 → ℝ, (∀ i, 0 ≤ x_cmax i) ∧ Monotone x_cmax ∧
        (∑ i, x_cmax i = ∑ i, a i) ∧ (∑ i, x_cmax i ^ (2 : ℝ) = ∑ i, a i ^ (2 : ℝ)) ∧
        0 < x_cmax 0 ∧ x_cmax 1 = x_cmax 0 ∧ (98 : ℝ) < ∑ i, x_cmax i ^ 4) ∧
      (∃ x_cmin : Fin 3 → ℝ, (∀ i, 0 ≤ x_cmin i) ∧ Monotone x_cmin ∧
        (∑ i, x_cmin i = ∑ i, a i) ∧ (∑ i, x_cmin i ^ (2 : ℝ) = ∑ i, a i ^ (2 : ℝ)) ∧
        (∃ j : Fin 3, (∀ i : Fin 3, i < j → x_cmin i = 0) ∧
          ∀ i : Fin 3, j < i → x_cmin i = x_cmin 2) ∧
        ∑ i, x_cmin i ^ 4 < (98 : ℝ)) := by
  intro a
  obtain ⟨x_neg, hx_neg, h12_neg, hlt_neg⟩ := Real.equalVariables_neg_rpow_witness
  obtain ⟨x_zero, hx_zero, h10_zero, hlt_zero⟩ := Real.equalVariables_zero_neg_inv_witness
  obtain ⟨x_bot, hx_bot, h10_bot, hlt_bot⟩ := Real.equalVariables_pos_neg_inv_atBot_witness
  obtain ⟨x_cmax, hx_cmax, h0_cmax, h10_cmax, hgt_cmax⟩ := Real.equalVariables_pos_quartic_witness
  have hg_conv : StrictConvexOn ℝ (Ioi 0)
      (fun u : ℝ ↦ deriv (fun t : ℝ ↦ t ^ 4) (u ^ (1 / ((2 : ℝ) - 1)))) := by
    have h3 : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ u ^ (3 : ℝ)) :=
      (strictConvexOn_rpow (by norm_num : (1 : ℝ) < 3)).subset Ioi_subset_Ici_self (convex_Ioi 0)
    refine ⟨h3.1, fun u hu v hv huv p q hp hq hpq ↦ ?_⟩
    have hmem : p • u + q • v ∈ Ioi (0 : ℝ) := h3.1 hu hv hp.le hq.le hpq
    have hd_eq : ∀ w : ℝ, deriv (fun t : ℝ ↦ t ^ 4) (w ^ (1 / ((2 : ℝ) - 1))) = 4 * w ^ (3 : ℝ) :=
      fun w ↦ by
        rw [show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one,
          (hasDerivAt_pow 4 w).deriv]
        norm_num
    change deriv (fun t ↦ t ^ 4) ((p • u + q • v) ^ (1 / ((2 : ℝ) - 1))) <
      p • deriv (fun t ↦ t ^ 4) (u ^ (1 / ((2 : ℝ) - 1))) +
        q • deriv (fun t ↦ t ^ 4) (v ^ (1 / ((2 : ℝ) - 1)))
    rw [hd_eq _, hd_eq u, hd_eq v]
    have hsc := h3.2 hu hv huv hp hq hpq
    simp only [smul_eq_mul] at hsc ⊢
    nlinarith
  have hf_diff4 : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ 4) (Ioi 0) :=
    fun t _ ↦ (differentiableAt_id.pow 4).differentiableWithinAt
  have ha_nn : ∀ i : Fin 3, 0 ≤ a i := fun i ↦ by fin_cases i <;> norm_num [a]
  obtain ⟨⟨x_cmin, hx_cmin, hmin_cmin, hpat_cmin⟩, huniq_cmin⟩ :=
    eqv_pos_continuous_min (a := a) le_rfl zero_lt_two (by norm_num) hf_diff4
      (continuous_pow 4).continuousWithinAt hg_conv ha_nn
  have ha_mono : Monotone a := fun i j hij ↦ by
    rw [Fin.le_def] at hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [a]
  have ha_mem : a ∈ {x : Fin 3 → ℝ | (∀ i, 0 ≤ x i) ∧ Monotone x ∧
      (∑ i, x i = ∑ i, a i) ∧ (∑ i, x i ^ (2 : ℝ) = ∑ i, a i ^ (2 : ℝ))} :=
    ⟨ha_nn, ha_mono, rfl, rfl⟩
  have hlt_cmin : ∑ i, x_cmin i ^ 4 < 98 := by
    have ha_sum : ∑ i, a i ^ 4 = 98 := by simp [Fin.sum_univ_three, a]; norm_num
    rw [← ha_sum]
    refine lt_of_le_of_ne (hmin_cmin a ha_mem) fun heq ↦ ?_
    obtain ⟨j, hj_lt, hj_gt⟩ := huniq_cmin a ha_mem fun y hy ↦ heq ▸ hmin_cmin y hy
    fin_cases j
    · have := hj_gt 1 (by decide); norm_num [a] at this
    · have := hj_lt 0 (by decide); norm_num [a] at this
    · have := hj_lt 0 (by decide); norm_num [a] at this
  exact ⟨⟨x_neg, hx_neg.1, hx_neg.2.1, hx_neg.2.2.1, hx_neg.2.2.2, h12_neg, hlt_neg⟩,
    ⟨x_zero, hx_zero.1, hx_zero.2.1, hx_zero.2.2.1, hx_zero.2.2.2, h10_zero, hlt_zero⟩,
    ⟨x_bot, hx_bot.1, hx_bot.2.1, hx_bot.2.2.1, hx_bot.2.2.2, h10_bot, hlt_bot⟩,
    ⟨x_cmax, hx_cmax.1, hx_cmax.2.1, hx_cmax.2.2.1, hx_cmax.2.2.2, h0_cmax, h10_cmax, hgt_cmax⟩,
    ⟨x_cmin, hx_cmin.1, hx_cmin.2.1, hx_cmin.2.2.1, hx_cmin.2.2.2, hpat_cmin, hlt_cmin⟩⟩

end Papers.arxiv_2606_14698

end
