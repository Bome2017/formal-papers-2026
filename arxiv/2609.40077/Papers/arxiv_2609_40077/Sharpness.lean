module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_40077.Bellman

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Sharpness for General Misspecification

This module formalizes Section 4 (and the four-vertex rational verification in Section 8) of
Gałązka and Wdowicka, *Robust and Learned Online Matching in Growing Trees* (`arXiv:2609.40077v1`).

We construct the four-vertex uniform attachment forecast `uniformForecast4` and the pair of
history-dependent perturbed four-vertex tree-growth laws `sharpPlusLaw` (`P_+`) and
`sharpMinusLaw` (`P_-`), establishing two complementary sharpness results for online matching
under general model misspecification:

1. **Tightness of the factor `2` for the plug-in threshold policy**: For every `0 < ε ≤ 1 / 3`,
   the perturbed growth law `sharpPlusLaw ε` has cumulative conditional total-variation error
   `cumTVError 4 (sharpPlusLaw ε) uniformForecast4.toGrowthLaw = ε`, while the threshold policy
   `thresholdPolicy uniformForecast4` incurs online regret
   `onlineRegret 4 (sharpPlusLaw ε) uniformForecast4 = 2 * ε`. We also formalize the explicit
   rational check at `ε = 1 / 12` yielding oracle optimum `17 / 12`, plug-in policy value `5 / 4`,
   model error `1 / 12`, and online regret `1 / 6`.
2. **Minimax linear lower bound for arbitrary randomized online policies**: For every
   `0 < ε ≤ 1 / 3`, every behavioral policy `π : OnlinePolicy`, and every measure-theoretic
   randomized nonanticipating policy `π : RandOnlinePolicy Ω` on any probability space `(Ω, μ)`,
   at least one law `P ∈ {sharpPlusLaw ε, sharpMinusLaw ε}` satisfies
   `cumTVError 4 P uniformForecast4.toGrowthLaw = ε` and regret at least `ε` (measured against
   `expectedMatchingCard P π 4` and `randExpectedMatchingCard P μ π 4`, respectively).

## Main declarations

* `Papers.arxiv_2609_40077.uniformForecast4`: the four-vertex uniform attachment forecast
  `mixtureForecast 4 0`.
* `Papers.arxiv_2609_40077.bellmanB_uniformForecast4_three_one`,
  `Papers.arxiv_2609_40077.bellmanB_uniformForecast4_three_two`,
  `Papers.arxiv_2609_40077.bellmanB_uniformForecast4_two_one`,
  `Papers.arxiv_2609_40077.bellmanC_uniformForecast4_three`,
  `Papers.arxiv_2609_40077.bellmanC_uniformForecast4_two`,
  `Papers.arxiv_2609_40077.bellmanInitValue_uniformForecast4`: exact Bellman prices and values for
  `uniformForecast4`.
* `Papers.arxiv_2609_40077.sharpPlusParentProb`, `Papers.arxiv_2609_40077.sharpPlusLaw`,
  `Papers.arxiv_2609_40077.sharpMinusParentProb`, `Papers.arxiv_2609_40077.sharpMinusLaw`:
  the perturbed four-vertex growth laws `P_+` and `P_-`.
* `Papers.arxiv_2609_40077.finTvDist_sharpPlusLaw_two`,
  `Papers.arxiv_2609_40077.finTvDist_sharpPlusLaw_three`,
  `Papers.arxiv_2609_40077.cumTVError_sharpPlusLaw`,
  `Papers.arxiv_2609_40077.expectedMatchingCard_sharpPlusLaw_thresholdPolicy`,
  `Papers.arxiv_2609_40077.optOn_sharpPlusLaw`,
  `Papers.arxiv_2609_40077.onlineRegret_sharpPlusLaw`,
  `Papers.arxiv_2609_40077.exists_four_vertex_sharp_example`: tightness of the factor-two regret
  bound for the plug-in threshold policy.
* `Papers.arxiv_2609_40077.optOn_sharpPlusLaw_one_twelfth`,
  `Papers.arxiv_2609_40077.expectedMatchingCard_sharpPlusLaw_one_twelfth`,
  `Papers.arxiv_2609_40077.cumTVError_sharpPlusLaw_one_twelfth`,
  `Papers.arxiv_2609_40077.onlineRegret_sharpPlusLaw_one_twelfth`: exact rational verification at
  `ε = 1 / 12`.
* `Papers.arxiv_2609_40077.finTvDist_sharpMinusLaw_two`,
  `Papers.arxiv_2609_40077.finTvDist_sharpMinusLaw_three`,
  `Papers.arxiv_2609_40077.cumTVError_sharpMinusLaw`,
  `Papers.arxiv_2609_40077.optOn_sharpMinusLaw`,
  `Papers.arxiv_2609_40077.regret_sharpPlusLaw_ge_two_mul_seedProb`,
  `Papers.arxiv_2609_40077.regret_sharpMinusLaw_ge_two_mul_one_sub_seedProb`,
  `Papers.arxiv_2609_40077.max_regret_sharpPlus_sharpMinus_ge`,
  `Papers.arxiv_2609_40077.exists_sharpPair_regret_ge`,
  `Papers.arxiv_2609_40077.regret_sharpPlusLaw_ge_two_mul_integral_seed_rand`,
  `Papers.arxiv_2609_40077.regret_sharpMinusLaw_ge_two_mul_one_sub_integral_seed_rand`,
  `Papers.arxiv_2609_40077.max_regret_sharpPlus_sharpMinus_ge_rand`,
  `Papers.arxiv_2609_40077.exists_sharpPair_regret_ge_rand`: minimax linear lower bound across
  `{sharpPlusLaw, sharpMinusLaw}` for behavioral policies and general randomized policies.

## Source correspondence

* `\label{sec:sharpness}` (Section 4): `uniformForecast4`, `sharpPlusLaw`, `sharpMinusLaw`.
* `\label{eq:lowerlaw}`: `sharpPlusParentProb`, `sharpPlusLaw`, `sharpMinusParentProb`,
  `sharpMinusLaw`.
* `\label{prop:sharp}` (Proposition 4.1): `cumTVError_sharpPlusLaw`,
  `expectedMatchingCard_sharpPlusLaw_thresholdPolicy`, `optOn_sharpPlusLaw`,
  `onlineRegret_sharpPlusLaw`, `exists_four_vertex_sharp_example`.
* `\label{prop:minimax}` (Proposition 4.2): `cumTVError_sharpMinusLaw`, `optOn_sharpMinusLaw`,
  `regret_sharpPlusLaw_ge_two_mul_seedProb`,
  `regret_sharpMinusLaw_ge_two_mul_one_sub_seedProb`,
  `max_regret_sharpPlus_sharpMinus_ge`, `exists_sharpPair_regret_ge`,
  `regret_sharpPlusLaw_ge_two_mul_integral_seed_rand`,
  `regret_sharpMinusLaw_ge_two_mul_one_sub_integral_seed_rand`,
  `max_regret_sharpPlus_sharpMinus_ge_rand`, `exists_sharpPair_regret_ge_rand`.
* `\label{sec:computations}` (Section 8, four-vertex rational verification at `ε = 1 / 12`):
  `optOn_sharpPlusLaw_one_twelfth`, `expectedMatchingCard_sharpPlusLaw_one_twelfth`,
  `cumTVError_sharpPlusLaw_one_twelfth`, `onlineRegret_sharpPlusLaw_one_twelfth`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Four-vertex uniform forecast and its exact Bellman coefficients -/

/-- The four-vertex uniform attachment forecast `Q`, obtained as the `θ = 0` instance of
`mixtureForecast 4`. -/
noncomputable def uniformForecast4 : AffineForecast 4 :=
  mixtureForecast 4 0 le_rfl zero_le_one

/-- Unfolding lemma for `uniformForecast4`. -/
theorem uniformForecast4_def :
    uniformForecast4 = mixtureForecast 4 0 le_rfl zero_le_one := by
  unfold uniformForecast4; rfl

/-- The attachment kernel of `uniformForecast4` at time `t` and degree `d` is `1 / t`. -/
@[simp]
theorem uniformForecast4_kernel (t d : ℕ) :
    uniformForecast4.kernel t d = 1 / (t : ℝ) := by
  rw [uniformForecast4_def, mixtureForecast_kernel]
  ring

/-- The growth law induced by `uniformForecast4` assigns uniform conditional parent probability
`1 / t` at every step `2 ≤ t < 4`. -/
theorem uniformForecast4_toGrowthLaw_parentProb {t : ℕ} (ht2 : 2 ≤ t) (ht4 : t < 4)
    (h : TreeHistory t) (v : Fin t) :
    uniformForecast4.toGrowthLaw.parentProb t h v = 1 / (t : ℝ) := by
  rw [AffineForecast.toGrowthLaw_parentProb uniformForecast4 ht2 ht4, uniformForecast4_kernel]

/-- Under `uniformForecast4`, the Bellman vertex price at time `3` is `1 / 3` for every degree
`d`. -/
@[simp]
theorem bellmanB_uniformForecast4_three (d : ℕ) :
    bellmanB uniformForecast4 3 d = 1 / 3 := by
  rw [bellmanB_of_lt uniformForecast4 (by decide : 3 < 4) d]
  simp only [uniformForecast4_kernel, Nat.cast_ofNat,
    bellmanB_of_le uniformForecast4 (le_rfl : 4 ≤ 4)]
  norm_num

/-- Under `uniformForecast4`, the Bellman vertex price `b_3(1)` equals `1 / 3`. -/
theorem bellmanB_uniformForecast4_three_one :
    bellmanB uniformForecast4 3 1 = 1 / 3 :=
  bellmanB_uniformForecast4_three 1

/-- Under `uniformForecast4`, the Bellman vertex price `b_3(2)` equals `1 / 3`. -/
theorem bellmanB_uniformForecast4_three_two :
    bellmanB uniformForecast4 3 2 = 1 / 3 :=
  bellmanB_uniformForecast4_three 2

/-- Under `uniformForecast4`, the Bellman vertex price `b_2(1)` equals `1 / 2`. -/
@[simp]
theorem bellmanB_uniformForecast4_two_one :
    bellmanB uniformForecast4 2 1 = 1 / 2 := by
  rw [bellmanB_of_lt uniformForecast4 (by decide : 2 < 4) 1,
    bellmanB_uniformForecast4_three, bellmanB_uniformForecast4_three, uniformForecast4_kernel]
  norm_num

/-- Under `uniformForecast4`, the Bellman base constant `c_3` equals `0`. -/
@[simp]
theorem bellmanC_uniformForecast4_three :
    bellmanC uniformForecast4 3 = 0 := by
  rw [bellmanC_of_lt uniformForecast4 (by decide : 3 < 4)]
  simp

/-- Under `uniformForecast4`, the Bellman base constant `c_2` equals `1 / 3`. -/
@[simp]
theorem bellmanC_uniformForecast4_two :
    bellmanC uniformForecast4 2 = 1 / 3 := by
  rw [bellmanC_of_lt uniformForecast4 (by decide : 2 < 4),
    bellmanC_uniformForecast4_three, bellmanB_uniformForecast4_three_one, zero_add]

/-- Under `uniformForecast4`, the initial Bellman value `V_{\mathrm{init}}^Q` equals `4 / 3`. -/
@[simp]
theorem bellmanInitValue_uniformForecast4 :
    bellmanInitValue uniformForecast4 = 4 / 3 := by
  rw [bellmanInitValue_def, bellmanC_uniformForecast4_two, bellmanB_uniformForecast4_two_one]
  norm_num

/-- Under `uniformForecast4`, `2 * b_2(1) = 1 ≤ 1`, so the tie-breaking threshold policy
`thresholdPolicy uniformForecast4` accepts the seed edge with probability `1`. -/
theorem thresholdPolicy_uniformForecast4_seedProb :
    (thresholdPolicy uniformForecast4).seedProb = 1 := by
  rw [thresholdPolicy_seedProb, bellmanB_uniformForecast4_two_one]
  norm_num

/-- At the final arrival step `t = 3`, the terminal Bellman prices at time `4` vanish, so
`thresholdPolicy uniformForecast4` accepts every feasible arrival with probability `1`. -/
theorem thresholdPolicy_uniformForecast4_acceptProb_three
    (h : TreeHistory 3) (U : Finset (Fin 3)) (v : Fin 3) :
    (thresholdPolicy uniformForecast4).acceptProb 3 h U v = 1 := by
  rw [thresholdPolicy_acceptProb]
  simp

/-! ### 2. Perturbed four-vertex growth laws `P_+` and `P_-` -/

/-- Every parent index `p : Fin 2` is either `0` or `1`. -/
theorem fin_two_eq_zero_or_eq_one (p : Fin 2) : p = 0 ∨ p = 1 := by
  revert p; decide

/-- Conditional parent probability distribution for the perturbed four-vertex growth law `P_+`
with perturbation parameter `ε`: at step `t = 3`, given history `h = (h₀, i)` where
`i = h.2 : Fin 2` is the seed vertex chosen by vertex `3` (`Fin.last 2`), the newborn vertex
`Fin.last 2` receives probability `1 / 3 - ε`, the degree-two seed vertex `i.castSucc` receives
`1 / 3`, and the other seed vertex receives `1 / 3 + ε`; at all other steps `t`, parent
probabilities are uniform `1 / t`. -/
noncomputable def sharpPlusParentProb (ε : ℝ) : ∀ (t : ℕ), TreeHistory t → Fin t → ℝ
  | 3, h, v =>
    if v = Fin.last 2 then 1 / 3 - ε
    else if v = h.2.castSucc then 1 / 3
    else 1 / 3 + ε
  | t, _, _ => 1 / (t : ℝ)

/-- Unfolding formula for `sharpPlusParentProb`. -/
theorem sharpPlusParentProb_def (ε : ℝ) (t : ℕ) (h : TreeHistory t) (v : Fin t) :
    sharpPlusParentProb ε t h v =
      match t, h, v with
      | 3, h, v =>
        if v = Fin.last 2 then 1 / 3 - ε
        else if v = h.2.castSucc then 1 / 3
        else 1 / 3 + ε
      | t, _, _ => 1 / (t : ℝ) := by
  rcases t with _ | _ | _ | _ | _ <;> rfl

/-- At time `2`, `sharpPlusParentProb ε` assigns probability `1 / 2` to each seed vertex. -/
@[simp]
theorem sharpPlusParentProb_two (ε : ℝ) (h : TreeHistory 2) (v : Fin 2) :
    sharpPlusParentProb ε 2 h v = 1 / 2 := by
  change (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2
  norm_num

/-- Explicit formula for `sharpPlusParentProb ε` at time `3`. -/
theorem sharpPlusParentProb_three (ε : ℝ) (h : TreeHistory 3) (v : Fin 3) :
    sharpPlusParentProb ε 3 h v =
      if v = Fin.last 2 then 1 / 3 - ε
      else if v = h.2.castSucc then 1 / 3
      else 1 / 3 + ε := by
  unfold sharpPlusParentProb; rfl

/-- For every step `t ≠ 3`, `sharpPlusParentProb ε` assigns uniform parent probability `1 / t`. -/
theorem sharpPlusParentProb_of_ne_three (ε : ℝ) {t : ℕ} (ht : t ≠ 3)
    (h : TreeHistory t) (v : Fin t) :
    sharpPlusParentProb ε t h v = 1 / (t : ℝ) := by
  rcases t with _ | _ | _ | _ | _ <;> first | rfl | exact (ht rfl).elim

/-- Under `sharpPlusParentProb ε`, the newborn vertex `2 : Fin 3` receives conditional parent
probability `1 / 3 - ε` at time `3`. -/
@[simp]
theorem sharpPlusParentProb_three_two (ε : ℝ) (h : TreeHistory 3) :
    sharpPlusParentProb ε 3 h 2 = 1 / 3 - ε := by
  rw [sharpPlusParentProb_three]; rfl

/-- Under `sharpPlusParentProb ε`, when vertex `3` attached to seed vertex `0` (`h.2 = 0`), seed
vertex `0 : Fin 3` receives conditional parent probability `1 / 3` at time `3`. -/
theorem sharpPlusParentProb_three_zero_of_snd_eq_zero (ε : ℝ) {h : TreeHistory 3}
    (hp : h.2 = 0) : sharpPlusParentProb ε 3 h 0 = 1 / 3 := by
  rw [sharpPlusParentProb_three, hp]; rfl

/-- Under `sharpPlusParentProb ε`, when vertex `3` attached to seed vertex `0` (`h.2 = 0`), the
other seed vertex `1 : Fin 3` receives conditional parent probability `1 / 3 + ε` at time `3`. -/
theorem sharpPlusParentProb_three_one_of_snd_eq_zero (ε : ℝ) {h : TreeHistory 3}
    (hp : h.2 = 0) : sharpPlusParentProb ε 3 h 1 = 1 / 3 + ε := by
  rw [sharpPlusParentProb_three, hp]; rfl

/-- Under `sharpPlusParentProb ε`, when vertex `3` attached to seed vertex `1` (`h.2 = 1`), the
other seed vertex `0 : Fin 3` receives conditional parent probability `1 / 3 + ε` at time `3`. -/
theorem sharpPlusParentProb_three_zero_of_snd_eq_one (ε : ℝ) {h : TreeHistory 3}
    (hp : h.2 = 1) : sharpPlusParentProb ε 3 h 0 = 1 / 3 + ε := by
  rw [sharpPlusParentProb_three, hp]; rfl

/-- Under `sharpPlusParentProb ε`, when vertex `3` attached to seed vertex `1` (`h.2 = 1`), seed
vertex `1 : Fin 3` receives conditional parent probability `1 / 3` at time `3`. -/
theorem sharpPlusParentProb_three_one_of_snd_eq_one (ε : ℝ) {h : TreeHistory 3}
    (hp : h.2 = 1) : sharpPlusParentProb ε 3 h 1 = 1 / 3 := by
  rw [sharpPlusParentProb_three, hp]; rfl

/-- Conditional parent probabilities under `sharpPlusParentProb ε` at time `3` sum to `1`. -/
theorem sum_sharpPlusParentProb_three (ε : ℝ) (h : TreeHistory 3) :
    ∑ v : Fin 3, sharpPlusParentProb ε 3 h v = 1 := by
  rw [Fin.sum_univ_three, sharpPlusParentProb_three_two]
  rcases fin_two_eq_zero_or_eq_one h.2 with hp | hp
  · rw [sharpPlusParentProb_three_zero_of_snd_eq_zero ε hp,
      sharpPlusParentProb_three_one_of_snd_eq_zero ε hp]; ring
  · rw [sharpPlusParentProb_three_zero_of_snd_eq_one ε hp,
      sharpPlusParentProb_three_one_of_snd_eq_one ε hp]; ring

/-- Conditional parent probabilities under `sharpPlusParentProb ε` are nonnegative for
`0 ≤ ε ≤ 1 / 3` and `t ≥ 2`. -/
theorem sharpPlusParentProb_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {t : ℕ} (ht2 : 2 ≤ t) (h : TreeHistory t) (v : Fin t) :
    0 ≤ sharpPlusParentProb ε t h v := by
  rcases t with _ | _ | _ | _ | s <;> first
    | omega | (rw [sharpPlusParentProb_two]; norm_num)
    | (rw [sharpPlusParentProb_three]; split_ifs <;> linarith)
    | (rw [sharpPlusParentProb_of_ne_three ε (by omega)]; positivity)

/-- Conditional parent probabilities under `sharpPlusParentProb ε` sum to `1` for `t ≥ 2`. -/
theorem sum_sharpPlusParentProb (ε : ℝ) {t : ℕ} (ht2 : 2 ≤ t) (h : TreeHistory t) :
    ∑ v : Fin t, sharpPlusParentProb ε t h v = 1 := by
  rcases t with _ | _ | _ | _ | s
  · omega
  · omega
  · rw [Fin.sum_univ_two, sharpPlusParentProb_two, sharpPlusParentProb_two]; norm_num
  · exact sum_sharpPlusParentProb_three ε h
  · rw [Finset.sum_congr rfl (fun v _ ↦ sharpPlusParentProb_of_ne_three ε (by omega) h v),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (by positivity)

/-- The perturbed four-vertex tree-growth law `P_+` for `0 ≤ ε ≤ 1 / 3`. -/
noncomputable def sharpPlusLaw (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) : GrowthLaw where
  parentProb := sharpPlusParentProb ε
  parentProb_nonneg ht2 h v := sharpPlusParentProb_nonneg hε0 hε1 ht2 h v
  sum_parentProb ht2 h := sum_sharpPlusParentProb ε ht2 h

/-- Unfolding formula for the conditional parent probabilities of `sharpPlusLaw`. -/
theorem sharpPlusLaw_parentProb_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    (t : ℕ) (h : TreeHistory t) (v : Fin t) :
    (sharpPlusLaw ε hε0 hε1).parentProb t h v = sharpPlusParentProb ε t h v := by
  unfold sharpPlusLaw; rfl

/-- At time `2`, `sharpPlusLaw` chooses each of the two seed vertices with probability `1 / 2`. -/
@[simp]
theorem sharpPlusLaw_parentProb_two (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    (h : TreeHistory 2) (v : Fin 2) :
    (sharpPlusLaw ε hε0 hε1).parentProb 2 h v = 1 / 2 :=
  sharpPlusParentProb_two ε h v

/-- At time `3`, `sharpPlusLaw` coincides with `sharpPlusParentProb ε 3`. -/
@[simp]
theorem sharpPlusLaw_parentProb_three (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    (h : TreeHistory 3) (v : Fin 3) :
    (sharpPlusLaw ε hε0 hε1).parentProb 3 h v = sharpPlusParentProb ε 3 h v := by
  unfold sharpPlusLaw; rfl

/-- Conditional parent probability distribution for the complementary perturbed four-vertex
growth law `P_-` with perturbation parameter `ε`, obtained by reversing the signs of `ε` in
`sharpPlusParentProb`. -/
noncomputable def sharpMinusParentProb (ε : ℝ) : ∀ (t : ℕ), TreeHistory t → Fin t → ℝ
  | 3, h, v =>
    if v = Fin.last 2 then 1 / 3 + ε
    else if v = h.2.castSucc then 1 / 3
    else 1 / 3 - ε
  | t, _, _ => 1 / (t : ℝ)

/-- Unfolding formula for `sharpMinusParentProb`. -/
theorem sharpMinusParentProb_def (ε : ℝ) (t : ℕ) (h : TreeHistory t) (v : Fin t) :
    sharpMinusParentProb ε t h v =
      match t, h, v with
      | 3, h, v =>
        if v = Fin.last 2 then 1 / 3 + ε
        else if v = h.2.castSucc then 1 / 3
        else 1 / 3 - ε
      | t, _, _ => 1 / (t : ℝ) := by
  rcases t with _ | _ | _ | _ | _ <;> rfl

/-- At time `2`, `sharpMinusParentProb ε` assigns probability `1 / 2` to each seed vertex. -/
@[simp]
theorem sharpMinusParentProb_two (ε : ℝ) (h : TreeHistory 2) (v : Fin 2) :
    sharpMinusParentProb ε 2 h v = 1 / 2 := by
  change (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2
  norm_num

/-- Explicit formula for `sharpMinusParentProb ε` at time `3`. -/
theorem sharpMinusParentProb_three (ε : ℝ) (h : TreeHistory 3) (v : Fin 3) :
    sharpMinusParentProb ε 3 h v =
      if v = Fin.last 2 then 1 / 3 + ε
      else if v = h.2.castSucc then 1 / 3
      else 1 / 3 - ε := by
  unfold sharpMinusParentProb; rfl

private lemma sharpMinusParentProb_eq_sharpPlusParentProb_neg (ε : ℝ) (t : ℕ)
    (h : TreeHistory t) (v : Fin t) :
    sharpMinusParentProb ε t h v = sharpPlusParentProb (-ε) t h v := by
  rcases t with _ | _ | _ | _ | s
  · rfl
  · rfl
  · rfl
  · rw [sharpMinusParentProb_three, sharpPlusParentProb_three]; split_ifs <;> ring
  · rfl

/-- For every step `t ≠ 3`, `sharpMinusParentProb ε` assigns uniform parent probability `1 / t`. -/
theorem sharpMinusParentProb_of_ne_three (ε : ℝ) {t : ℕ} (ht : t ≠ 3)
    (h : TreeHistory t) (v : Fin t) :
    sharpMinusParentProb ε t h v = 1 / (t : ℝ) := by
  rw [sharpMinusParentProb_eq_sharpPlusParentProb_neg,
    sharpPlusParentProb_of_ne_three (-ε) ht]

/-- Under `sharpMinusParentProb ε`, the newborn vertex `2 : Fin 3` receives conditional parent
probability `1 / 3 + ε` at time `3`. -/
@[simp]
theorem sharpMinusParentProb_three_two (ε : ℝ) (h : TreeHistory 3) :
    sharpMinusParentProb ε 3 h 2 = 1 / 3 + ε := by
  rw [sharpMinusParentProb_three]; rfl

/-- Under `sharpMinusParentProb ε`, when vertex `3` attached to seed vertex `0` (`h.2 = 0`), seed
vertex `0 : Fin 3` receives conditional parent probability `1 / 3` at time `3`. -/
theorem sharpMinusParentProb_three_zero_of_snd_eq_zero (ε : ℝ) {h : TreeHistory 3}
    (hp : h.2 = 0) : sharpMinusParentProb ε 3 h 0 = 1 / 3 := by
  rw [sharpMinusParentProb_three, hp]; rfl

/-- Under `sharpMinusParentProb ε`, when vertex `3` attached to seed vertex `0` (`h.2 = 0`), the
other seed vertex `1 : Fin 3` receives conditional parent probability `1 / 3 - ε` at time `3`. -/
theorem sharpMinusParentProb_three_one_of_snd_eq_zero (ε : ℝ) {h : TreeHistory 3}
    (hp : h.2 = 0) : sharpMinusParentProb ε 3 h 1 = 1 / 3 - ε := by
  rw [sharpMinusParentProb_three, hp]; rfl

/-- Under `sharpMinusParentProb ε`, when vertex `3` attached to seed vertex `1` (`h.2 = 1`), the
other seed vertex `0 : Fin 3` receives conditional parent probability `1 / 3 - ε` at time `3`. -/
theorem sharpMinusParentProb_three_zero_of_snd_eq_one (ε : ℝ) {h : TreeHistory 3}
    (hp : h.2 = 1) : sharpMinusParentProb ε 3 h 0 = 1 / 3 - ε := by
  rw [sharpMinusParentProb_three, hp]; rfl

/-- Under `sharpMinusParentProb ε`, when vertex `3` attached to seed vertex `1` (`h.2 = 1`), seed
vertex `1 : Fin 3` receives conditional parent probability `1 / 3` at time `3`. -/
theorem sharpMinusParentProb_three_one_of_snd_eq_one (ε : ℝ) {h : TreeHistory 3}
    (hp : h.2 = 1) : sharpMinusParentProb ε 3 h 1 = 1 / 3 := by
  rw [sharpMinusParentProb_three, hp]; rfl

/-- Conditional parent probabilities under `sharpMinusParentProb ε` at time `3` sum to `1`. -/
theorem sum_sharpMinusParentProb_three (ε : ℝ) (h : TreeHistory 3) :
    ∑ v : Fin 3, sharpMinusParentProb ε 3 h v = 1 := by
  simp only [sharpMinusParentProb_eq_sharpPlusParentProb_neg]
  exact sum_sharpPlusParentProb_three (-ε) h

/-- Conditional parent probabilities under `sharpMinusParentProb ε` are nonnegative for
`0 ≤ ε ≤ 1 / 3` and `t ≥ 2`. -/
theorem sharpMinusParentProb_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {t : ℕ} (ht2 : 2 ≤ t) (h : TreeHistory t) (v : Fin t) :
    0 ≤ sharpMinusParentProb ε t h v := by
  rcases t with _ | _ | _ | _ | s <;> first
    | omega | (rw [sharpMinusParentProb_two]; norm_num)
    | (rw [sharpMinusParentProb_three]; split_ifs <;> linarith)
    | (rw [sharpMinusParentProb_of_ne_three ε (by omega)]; positivity)

/-- Conditional parent probabilities under `sharpMinusParentProb ε` sum to `1` for `t ≥ 2`. -/
theorem sum_sharpMinusParentProb (ε : ℝ) {t : ℕ} (ht2 : 2 ≤ t) (h : TreeHistory t) :
    ∑ v : Fin t, sharpMinusParentProb ε t h v = 1 := by
  simp only [sharpMinusParentProb_eq_sharpPlusParentProb_neg]
  exact sum_sharpPlusParentProb (-ε) ht2 h

/-- The complementary perturbed four-vertex tree-growth law `P_-` for `0 ≤ ε ≤ 1 / 3`. -/
noncomputable def sharpMinusLaw (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) : GrowthLaw where
  parentProb := sharpMinusParentProb ε
  parentProb_nonneg ht2 h v := sharpMinusParentProb_nonneg hε0 hε1 ht2 h v
  sum_parentProb ht2 h := sum_sharpMinusParentProb ε ht2 h

/-- Unfolding formula for the conditional parent probabilities of `sharpMinusLaw`. -/
theorem sharpMinusLaw_parentProb_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    (t : ℕ) (h : TreeHistory t) (v : Fin t) :
    (sharpMinusLaw ε hε0 hε1).parentProb t h v = sharpMinusParentProb ε t h v := by
  unfold sharpMinusLaw; rfl

/-- At time `2`, `sharpMinusLaw` chooses each of the two seed vertices with probability `1 / 2`. -/
@[simp]
theorem sharpMinusLaw_parentProb_two (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    (h : TreeHistory 2) (v : Fin 2) :
    (sharpMinusLaw ε hε0 hε1).parentProb 2 h v = 1 / 2 :=
  sharpMinusParentProb_two ε h v

/-- At time `3`, `sharpMinusLaw` coincides with `sharpMinusParentProb ε 3`. -/
@[simp]
theorem sharpMinusLaw_parentProb_three (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    (h : TreeHistory 3) (v : Fin 3) :
    (sharpMinusLaw ε hε0 hε1).parentProb 3 h v = sharpMinusParentProb ε 3 h v := by
  unfold sharpMinusLaw; rfl

/-! ### 3. Tight plug-in example (`sharpPlusLaw`) and rational verification -/

/-- At step `t = 2`, the conditional total variation distance between `sharpPlusLaw` and
`uniformForecast4.toGrowthLaw` is `0`. -/
@[simp]
theorem finTvDist_sharpPlusLaw_two (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (h : TreeHistory 2) :
    ProbabilityTheory.finTvDist ((sharpPlusLaw ε hε0 hε1).parentProb 2 h)
      (uniformForecast4.toGrowthLaw.parentProb 2 h) = 0 := by
  rw [ProbabilityTheory.finTvDist_apply, Fin.sum_univ_two,
    uniformForecast4_toGrowthLaw_parentProb (by decide : 2 ≤ 2) (by decide : 2 < 4)]
  simp

/-- At step `t = 3`, the conditional total variation distance between `sharpPlusLaw` and
`uniformForecast4.toGrowthLaw` equals `ε` on every history `h : TreeHistory 3`. -/
@[simp]
theorem finTvDist_sharpPlusLaw_three (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    (h : TreeHistory 3) :
    ProbabilityTheory.finTvDist ((sharpPlusLaw ε hε0 hε1).parentProb 3 h)
      (uniformForecast4.toGrowthLaw.parentProb 3 h) = ε := by
  rw [ProbabilityTheory.finTvDist_apply, Fin.sum_univ_three]
  simp only [sharpPlusLaw_parentProb_three,
    uniformForecast4_toGrowthLaw_parentProb (by decide : 2 ≤ 3) (by decide : 3 < 4),
    Nat.cast_ofNat, sharpPlusParentProb_three_two]
  have ha : |1 / 3 - ε - 1 / 3| = ε := by
    rw [show (1 : ℝ) / 3 - ε - 1 / 3 = -ε by ring, abs_neg, abs_of_nonneg hε0]
  have hb : |1 / 3 + ε - 1 / 3| = ε := by
    rw [show (1 : ℝ) / 3 + ε - 1 / 3 = ε by ring, abs_of_nonneg hε0]
  rcases fin_two_eq_zero_or_eq_one h.2 with hp | hp
  · rw [sharpPlusParentProb_three_zero_of_snd_eq_zero ε hp,
      sharpPlusParentProb_three_one_of_snd_eq_zero ε hp, sub_self, abs_zero, ha, hb]
    ring
  · rw [sharpPlusParentProb_three_zero_of_snd_eq_one ε hp,
      sharpPlusParentProb_three_one_of_snd_eq_one ε hp, sub_self, abs_zero, ha, hb]
    ring

/-- The cumulative expected conditional total-variation error of `uniformForecast4` under
`sharpPlusLaw ε` on four-vertex trees equals `ε`. -/
theorem cumTVError_sharpPlusLaw (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    cumTVError 4 (sharpPlusLaw ε hε0 hε1) uniformForecast4.toGrowthLaw = ε := by
  rw [cumTVError_def]
  have hIco : Finset.Ico 2 4 = {2, 3} := by decide
  rw [hIco, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  simp [finTvDist_sharpPlusLaw_two, finTvDist_sharpPlusLaw_three]

/-- At the final step `t = 3` on a four-vertex horizon `n = 4`, the optimal continuation value
from state `(h, U)` equals the total parent probability of the unmatched set `U`. -/
theorem optContValue_four_three (P : GrowthLaw) (h : TreeHistory 3) (U : Finset (Fin 3)) :
    optContValue P 4 3 h U = ∑ v : Fin 3, P.parentProb 3 h v * (if v ∈ U then 1 else 0) := by
  rw [optContValue_of_lt P (by decide : 3 < 4) h U]
  refine Finset.sum_congr rfl (fun v _ ↦ congrArg (P.parentProb 3 h v * ·) ?_)
  simp only [optContValue_of_le P (le_rfl : 4 ≤ 4), add_zero]
  split_ifs <;> norm_num

private lemma mem_rejectUnmatched_empty_iff (w : Fin 3) :
    w ∈ rejectUnmatched (∅ : Finset (Fin 2)) ↔ w = 2 := by
  rw [rejectUnmatched_def]; fin_cases w <;> simp

private lemma mem_rejectUnmatched_univ (w : Fin 3) :
    w ∈ rejectUnmatched (Finset.univ : Finset (Fin 2)) := by
  rw [rejectUnmatched_def]; fin_cases w <;> simp

private lemma mem_acceptUnmatched_univ_zero_iff (w : Fin 3) :
    w ∈ acceptUnmatched (Finset.univ : Finset (Fin 2)) 0 ↔ w = 1 := by
  rw [acceptUnmatched_def]; fin_cases w <;> simp

private lemma mem_acceptUnmatched_univ_one_iff (w : Fin 3) :
    w ∈ acceptUnmatched (Finset.univ : Finset (Fin 2)) 1 ↔ w = 0 := by
  rw [acceptUnmatched_def]; fin_cases w <;> simp

private lemma optContValue_four_three_reject_empty (P : GrowthLaw) (h : TreeHistory 3) :
    optContValue P 4 3 h (rejectUnmatched (∅ : Finset (Fin 2))) = P.parentProb 3 h 2 := by
  rw [optContValue_four_three, Fin.sum_univ_three]
  simp only [mem_rejectUnmatched_empty_iff, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, mul_one]; ring

private lemma optContValue_four_three_reject_univ (P : GrowthLaw) (h : TreeHistory 3) :
    optContValue P 4 3 h (rejectUnmatched (Finset.univ : Finset (Fin 2))) = 1 := by
  rw [optContValue_four_three]
  simp only [mem_rejectUnmatched_univ, ↓reduceIte, mul_one]
  exact P.sum_parentProb (by decide : 2 ≤ 3) _

private lemma optContValue_four_three_accept_zero (P : GrowthLaw) (h : TreeHistory 3) :
    optContValue P 4 3 h (acceptUnmatched (Finset.univ : Finset (Fin 2)) 0) =
      P.parentProb 3 h 1 := by
  rw [optContValue_four_three, Fin.sum_univ_three]
  simp only [mem_acceptUnmatched_univ_zero_iff, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, mul_one]; ring

private lemma optContValue_four_three_accept_one (P : GrowthLaw) (h : TreeHistory 3) :
    optContValue P 4 3 h (acceptUnmatched (Finset.univ : Finset (Fin 2)) 1) =
      P.parentProb 3 h 0 := by
  rw [optContValue_four_three, Fin.sum_univ_three]
  simp only [mem_acceptUnmatched_univ_one_iff, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, mul_one]; ring

/-- Under `sharpPlusLaw ε`, the continuation value of `thresholdPolicy uniformForecast4` from time
`2` after accepting the seed edge (`U = ∅`) equals `1 / 3 - ε`. -/
theorem policyContValue_sharpPlusLaw_thresholdPolicy_two_empty
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    policyContValue (sharpPlusLaw ε hε0 hε1) (thresholdPolicy uniformForecast4) 4 2
      initHistory ∅ = 1 / 3 - ε := by
  rw [policyContValue_of_lt _ _ (by decide : 2 < 4), Fin.sum_univ_two]
  have hstep : ∀ v : Fin 2,
      policyContValue (sharpPlusLaw ε hε0 hε1) (thresholdPolicy uniformForecast4) 4 3
        (extendHistory initHistory v) (rejectUnmatched (∅ : Finset (Fin 2))) = 1 / 3 - ε := by
    intro v
    rw [policyContValue_of_lt _ _ (by decide : 3 < 4), Fin.sum_univ_three]
    simp only [policyContValue_of_le _ _ (le_rfl : 4 ≤ 4), mem_rejectUnmatched_empty_iff,
      Fin.isValue, Fin.reduceEq, ↓reduceIte,
      thresholdPolicy_uniformForecast4_acceptProb_three, add_zero, sub_self, mul_one, mul_zero,
      sharpPlusLaw_parentProb_three, sharpPlusParentProb_three_two]
    ring
  simp [hstep]; ring

/-- Under `sharpPlusLaw ε`, the plug-in threshold policy `thresholdPolicy uniformForecast4`
achieves expected matching cardinality `4 / 3 - ε`. -/
theorem expectedMatchingCard_sharpPlusLaw_thresholdPolicy
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    expectedMatchingCard (sharpPlusLaw ε hε0 hε1) (thresholdPolicy uniformForecast4) 4 =
      4 / 3 - ε := by
  rw [expectedMatchingCard_def _ _ (by decide : 2 ≤ 4),
    thresholdPolicy_uniformForecast4_seedProb,
    policyContValue_sharpPlusLaw_thresholdPolicy_two_empty]
  ring

/-- Under `sharpPlusLaw ε`, the optimal continuation value from time `2` after accepting the seed
edge (`U = ∅`) equals `1 / 3 - ε`. -/
theorem optContValue_sharpPlusLaw_two_empty (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    optContValue (sharpPlusLaw ε hε0 hε1) 4 2 initHistory ∅ = 1 / 3 - ε := by
  rw [optContValue_of_lt _ (by decide : 2 < 4), Fin.sum_univ_two]
  simp [optContValue_four_three_reject_empty]; ring

/-- Under `sharpPlusLaw ε`, the optimal continuation value from time `2` after rejecting the seed
edge (`U = Finset.univ`) equals `4 / 3 + ε`. -/
theorem optContValue_sharpPlusLaw_two_univ (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    optContValue (sharpPlusLaw ε hε0 hε1) 4 2 initHistory Finset.univ = 4 / 3 + ε := by
  rw [optContValue_of_lt _ (by decide : 2 < 4), Fin.sum_univ_two]
  simp only [Fin.isValue, sharpPlusLaw_parentProb_two, one_div, Finset.mem_univ, ↓reduceIte,
    Nat.reduceAdd, optContValue_four_three_accept_zero, sharpPlusLaw_parentProb_three,
    sharpPlusParentProb_three_one_of_snd_eq_zero ε (rfl : (extendHistory initHistory 0).2 = 0),
    optContValue_four_three_reject_univ, optContValue_four_three_accept_one,
    sharpPlusParentProb_three_zero_of_snd_eq_one ε (rfl : (extendHistory initHistory 1).2 = 1)]
  rw [max_eq_left (by linarith)]; ring

/-- Under `sharpPlusLaw ε`, the online oracle benchmark on four-vertex trees equals `4 / 3 + ε`. -/
theorem optOn_sharpPlusLaw (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    optOn (sharpPlusLaw ε hε0 hε1) 4 = 4 / 3 + ε := by
  rw [optOn_eq_optInitValue', optInitValue_def _ (by decide : 2 ≤ 4),
    optContValue_sharpPlusLaw_two_empty, optContValue_sharpPlusLaw_two_univ]
  exact max_eq_right (by linarith)

/-- Under `sharpPlusLaw ε`, the online regret of `thresholdPolicy uniformForecast4` equals
`2 * ε`, attaining twice the cumulative conditional total-variation error. -/
theorem onlineRegret_sharpPlusLaw (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    onlineRegret 4 (sharpPlusLaw ε hε0 hε1) uniformForecast4 = 2 * ε := by
  rw [onlineRegret_def, optOn_sharpPlusLaw, expectedMatchingCard_sharpPlusLaw_thresholdPolicy]
  ring

/-- For every error budget `0 < ε ≤ 1 / 3`, there exist a true tree-growth law `P` on four-vertex
trees and an affine forecast `Q` such that `cumTVError 4 P Q.toGrowthLaw = ε` and
`onlineRegret 4 P Q = 2 * ε`. -/
theorem exists_four_vertex_sharp_example {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    ∃ (P : GrowthLaw) (Q : AffineForecast 4),
      cumTVError 4 P Q.toGrowthLaw = ε ∧ onlineRegret 4 P Q = 2 * ε :=
  ⟨sharpPlusLaw ε (le_of_lt hε0) hε1, uniformForecast4,
    cumTVError_sharpPlusLaw ε (le_of_lt hε0) hε1,
    onlineRegret_sharpPlusLaw ε (le_of_lt hε0) hε1⟩

/-- Exact rational evaluation for `ε = 1 / 12`: the online oracle optimum under
`sharpPlusLaw (1 / 12)` on four-vertex trees is `17 / 12`. -/
theorem optOn_sharpPlusLaw_one_twelfth :
    optOn (sharpPlusLaw (1 / 12) (by norm_num) (by norm_num)) 4 = 17 / 12 := by
  rw [optOn_sharpPlusLaw]; norm_num

/-- Exact rational evaluation for `ε = 1 / 12`: the expected matching cardinality of
`thresholdPolicy uniformForecast4` under `sharpPlusLaw (1 / 12)` is `5 / 4`. -/
theorem expectedMatchingCard_sharpPlusLaw_one_twelfth :
    expectedMatchingCard (sharpPlusLaw (1 / 12) (by norm_num) (by norm_num))
      (thresholdPolicy uniformForecast4) 4 = 5 / 4 := by
  rw [expectedMatchingCard_sharpPlusLaw_thresholdPolicy]; norm_num

/-- Exact rational evaluation for `ε = 1 / 12`: the cumulative expected conditional total-variation
error of `uniformForecast4` under `sharpPlusLaw (1 / 12)` is `1 / 12`. -/
theorem cumTVError_sharpPlusLaw_one_twelfth :
    cumTVError 4 (sharpPlusLaw (1 / 12) (by norm_num) (by norm_num))
      uniformForecast4.toGrowthLaw = 1 / 12 :=
  cumTVError_sharpPlusLaw (1 / 12) (by norm_num) (by norm_num)

/-- Exact rational evaluation for `ε = 1 / 12`: the online regret of `uniformForecast4` under
`sharpPlusLaw (1 / 12)` is `1 / 6`. -/
theorem onlineRegret_sharpPlusLaw_one_twelfth :
    onlineRegret 4 (sharpPlusLaw (1 / 12) (by norm_num) (by norm_num))
      uniformForecast4 = 1 / 6 := by
  rw [onlineRegret_sharpPlusLaw]; norm_num

/-! ### 4. Minimax linear lower bound for arbitrary randomized policies (`sharpMinusLaw`) -/

/-- At step `t = 2`, the conditional total variation distance between `sharpMinusLaw` and
`uniformForecast4.toGrowthLaw` is `0`. -/
@[simp]
theorem finTvDist_sharpMinusLaw_two (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (h : TreeHistory 2) :
    ProbabilityTheory.finTvDist ((sharpMinusLaw ε hε0 hε1).parentProb 2 h)
      (uniformForecast4.toGrowthLaw.parentProb 2 h) = 0 := by
  rw [ProbabilityTheory.finTvDist_apply, Fin.sum_univ_two,
    uniformForecast4_toGrowthLaw_parentProb (by decide : 2 ≤ 2) (by decide : 2 < 4)]
  simp

/-- At step `t = 3`, the conditional total variation distance between `sharpMinusLaw` and
`uniformForecast4.toGrowthLaw` equals `ε` on every history `h : TreeHistory 3`. -/
@[simp]
theorem finTvDist_sharpMinusLaw_three (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    (h : TreeHistory 3) :
    ProbabilityTheory.finTvDist ((sharpMinusLaw ε hε0 hε1).parentProb 3 h)
      (uniformForecast4.toGrowthLaw.parentProb 3 h) = ε := by
  rw [ProbabilityTheory.finTvDist_apply, Fin.sum_univ_three]
  simp only [sharpMinusLaw_parentProb_three,
    uniformForecast4_toGrowthLaw_parentProb (by decide : 2 ≤ 3) (by decide : 3 < 4),
    Nat.cast_ofNat, sharpMinusParentProb_three_two]
  have ha : |1 / 3 - ε - 1 / 3| = ε := by
    rw [show (1 : ℝ) / 3 - ε - 1 / 3 = -ε by ring, abs_neg, abs_of_nonneg hε0]
  have hb : |1 / 3 + ε - 1 / 3| = ε := by
    rw [show (1 : ℝ) / 3 + ε - 1 / 3 = ε by ring, abs_of_nonneg hε0]
  rcases fin_two_eq_zero_or_eq_one h.2 with hp | hp
  · rw [sharpMinusParentProb_three_zero_of_snd_eq_zero ε hp,
      sharpMinusParentProb_three_one_of_snd_eq_zero ε hp, sub_self, abs_zero, ha, hb]; ring
  · rw [sharpMinusParentProb_three_zero_of_snd_eq_one ε hp,
      sharpMinusParentProb_three_one_of_snd_eq_one ε hp, sub_self, abs_zero, ha, hb]; ring

/-- The cumulative expected conditional total-variation error of `uniformForecast4` under
`sharpMinusLaw ε` on four-vertex trees equals `ε`. -/
theorem cumTVError_sharpMinusLaw (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    cumTVError 4 (sharpMinusLaw ε hε0 hε1) uniformForecast4.toGrowthLaw = ε := by
  rw [cumTVError_def]
  have hIco : Finset.Ico 2 4 = {2, 3} := by decide
  rw [hIco, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  simp [finTvDist_sharpMinusLaw_two, finTvDist_sharpMinusLaw_three]

/-- Under `sharpMinusLaw ε`, the optimal continuation value from time `2` after accepting the seed
edge (`U = ∅`) equals `1 / 3 + ε`. -/
theorem optContValue_sharpMinusLaw_two_empty (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    optContValue (sharpMinusLaw ε hε0 hε1) 4 2 initHistory ∅ = 1 / 3 + ε := by
  rw [optContValue_of_lt _ (by decide : 2 < 4), Fin.sum_univ_two]
  simp [optContValue_four_three_reject_empty]; ring

/-- Under `sharpMinusLaw ε`, the optimal continuation value from time `2` after rejecting the seed
edge (`U = Finset.univ`) equals `4 / 3 - ε`. -/
theorem optContValue_sharpMinusLaw_two_univ (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    optContValue (sharpMinusLaw ε hε0 hε1) 4 2 initHistory Finset.univ = 4 / 3 - ε := by
  rw [optContValue_of_lt _ (by decide : 2 < 4), Fin.sum_univ_two]
  simp only [Fin.isValue, sharpMinusLaw_parentProb_two, one_div, Finset.mem_univ, ↓reduceIte,
    Nat.reduceAdd, optContValue_four_three_accept_zero, sharpMinusLaw_parentProb_three,
    sharpMinusParentProb_three_one_of_snd_eq_zero ε (rfl : (extendHistory initHistory 0).2 = 0),
    optContValue_four_three_reject_univ, optContValue_four_three_accept_one,
    sharpMinusParentProb_three_zero_of_snd_eq_one ε (rfl : (extendHistory initHistory 1).2 = 1)]
  rw [max_eq_left (by linarith)]; ring

/-- Under `sharpMinusLaw ε`, the online oracle benchmark on four-vertex trees equals `4 / 3 + ε`. -/
theorem optOn_sharpMinusLaw (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    optOn (sharpMinusLaw ε hε0 hε1) 4 = 4 / 3 + ε := by
  rw [optOn_eq_optInitValue', optInitValue_def _ (by decide : 2 ≤ 4),
    optContValue_sharpMinusLaw_two_empty, optContValue_sharpMinusLaw_two_univ,
    max_eq_left (by linarith)]
  ring

/-- For any nonanticipating online policy `π : OnlinePolicy`, its regret under `sharpPlusLaw ε`
is at least `2 * π.seedProb * ε`. -/
theorem regret_sharpPlusLaw_ge_two_mul_seedProb
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (π : OnlinePolicy) :
    2 * π.seedProb * ε ≤
      optOn (sharpPlusLaw ε hε0 hε1) 4 -
        expectedMatchingCard (sharpPlusLaw ε hε0 hε1) π 4 := by
  rw [optOn_sharpPlusLaw, expectedMatchingCard_def _ _ (by decide : 2 ≤ 4)]
  have h1 := policyContValue_le_optContValue (sharpPlusLaw ε hε0 hε1) π 4 le_rfl initHistory ∅
  have h2 := policyContValue_le_optContValue (sharpPlusLaw ε hε0 hε1) π 4 le_rfl
    initHistory Finset.univ
  rw [optContValue_sharpPlusLaw_two_empty] at h1
  rw [optContValue_sharpPlusLaw_two_univ] at h2
  have := π.seedProb_nonneg; have := π.seedProb_le_one
  nlinarith

/-- For any nonanticipating online policy `π : OnlinePolicy`, its regret under `sharpMinusLaw ε`
is at least `2 * (1 - π.seedProb) * ε`. -/
theorem regret_sharpMinusLaw_ge_two_mul_one_sub_seedProb
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (π : OnlinePolicy) :
    2 * (1 - π.seedProb) * ε ≤
      optOn (sharpMinusLaw ε hε0 hε1) 4 -
        expectedMatchingCard (sharpMinusLaw ε hε0 hε1) π 4 := by
  rw [optOn_sharpMinusLaw, expectedMatchingCard_def _ _ (by decide : 2 ≤ 4)]
  have h1 := policyContValue_le_optContValue (sharpMinusLaw ε hε0 hε1) π 4 le_rfl initHistory ∅
  have h2 := policyContValue_le_optContValue (sharpMinusLaw ε hε0 hε1) π 4 le_rfl
    initHistory Finset.univ
  rw [optContValue_sharpMinusLaw_two_empty] at h1
  rw [optContValue_sharpMinusLaw_two_univ] at h2
  have := π.seedProb_nonneg; have := π.seedProb_le_one
  nlinarith

/-- For every nonanticipating online policy `π : OnlinePolicy` and `0 ≤ ε ≤ 1 / 3`, the maximum
regret of `π` across `sharpPlusLaw ε` and `sharpMinusLaw ε` is at least `ε`. -/
theorem max_regret_sharpPlus_sharpMinus_ge
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (π : OnlinePolicy) :
    ε ≤ max
      (optOn (sharpPlusLaw ε hε0 hε1) 4 -
        expectedMatchingCard (sharpPlusLaw ε hε0 hε1) π 4)
      (optOn (sharpMinusLaw ε hε0 hε1) 4 -
        expectedMatchingCard (sharpMinusLaw ε hε0 hε1) π 4) := by
  by_cases hr : (1 / 2 : ℝ) ≤ π.seedProb
  · refine le_trans ?_ (le_max_left _ _)
    have hplus := regret_sharpPlusLaw_ge_two_mul_seedProb ε hε0 hε1 π
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    have hminus := regret_sharpMinusLaw_ge_two_mul_one_sub_seedProb ε hε0 hε1 π
    nlinarith

/-- For every error budget `0 < ε ≤ 1 / 3` and every behavioral nonanticipating policy
`π : OnlinePolicy`, some growth law `P ∈ {sharpPlusLaw ε, sharpMinusLaw ε}` has cumulative
conditional total-variation error `cumTVError 4 P uniformForecast4.toGrowthLaw = ε` relative to
the four-vertex uniform forecast and incurs regret `optOn P 4 - expectedMatchingCard P π 4 ≥ ε`. -/
theorem exists_sharpPair_regret_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) (π : OnlinePolicy) :
    ∃ P ∈ ({sharpPlusLaw ε (le_of_lt hε0) hε1,
            sharpMinusLaw ε (le_of_lt hε0) hε1} : Set GrowthLaw),
      cumTVError 4 P uniformForecast4.toGrowthLaw = ε ∧
      ε ≤ optOn P 4 - expectedMatchingCard P π 4 := by
  have hε0' : 0 ≤ ε := le_of_lt hε0
  by_cases hr : (1 / 2 : ℝ) ≤ π.seedProb
  · refine ⟨sharpPlusLaw ε hε0' hε1, Set.mem_insert _ _,
      cumTVError_sharpPlusLaw ε hε0' hε1, ?_⟩
    have hplus := regret_sharpPlusLaw_ge_two_mul_seedProb ε hε0' hε1 π
    nlinarith
  · refine ⟨sharpMinusLaw ε hε0' hε1, Set.mem_insert_of_mem _ (Set.mem_singleton _),
      cumTVError_sharpMinusLaw ε hε0' hε1, ?_⟩
    have hminus := regret_sharpMinusLaw_ge_two_mul_one_sub_seedProb ε hε0' hε1 π
    nlinarith

private lemma integrable_seedInd {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (π : RandOnlinePolicy Ω) :
    MeasureTheory.Integrable (fun ω : Ω ↦ if π.seedDec ω = true then (1 : ℝ) else 0) μ :=
  MeasureTheory.Integrable.of_bound
    (Measurable.ite (π.measurable_seedDec (MeasurableSet.singleton true))
      measurable_const measurable_const).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)

private lemma integrable_matchCardSum {Ω : Type*} [MeasurableSpace Ω]
    (P : GrowthLaw) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (π : RandOnlinePolicy Ω) (n : ℕ) :
    MeasureTheory.Integrable
      (fun ω : Ω ↦ ∑ h : TreeHistory n, P.histProb h * (matchCard (π.atOutcome ω) h : ℝ)) μ := by
  let f : Ω → ℝ := fun ω ↦ ∑ h : TreeHistory n, P.histProb h * (matchCard (π.atOutcome ω) h : ℝ)
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ (fun h _ ↦
      measurable_const.mul (measurable_matchCard_atOutcome π h))
  refine MeasureTheory.Integrable.of_bound hf_meas.aestronglyMeasurable (optInitValue P n)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hf_nonneg : 0 ≤ f ω :=
    Finset.sum_nonneg (fun h _ ↦ mul_nonneg (histProb_nonneg P h) (Nat.cast_nonneg _))
  have hf_eq : f ω = expectedMatchingCard P (π.atOutcome ω).toOnlinePolicy n := by
    have heq := expect_matchCard_eq_expectedMatchingCard P (π.atOutcome ω) n
    rw [expect_def] at heq
    exact heq
  rw [Real.norm_of_nonneg hf_nonneg, hf_eq]
  exact expectedMatchingCard_le_optInitValue P (π.atOutcome ω).toOnlinePolicy n

private lemma regret_rand_of_pointwise (P : GrowthLaw) {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (π : RandOnlinePolicy Ω) (a b : ℝ)
    (hpoint : ∀ ω : Ω, a + b * (if π.seedDec ω = true then (1 : ℝ) else 0) ≤
      optOn P 4 - expectedMatchingCard P (π.atOutcome ω).toOnlinePolicy 4) :
    a + b * (∫ ω : Ω, (if π.seedDec ω = true then (1 : ℝ) else 0) ∂μ) ≤
      optOn P 4 - randExpectedMatchingCard P μ π 4 := by
  let g : Ω → ℝ := fun ω ↦ if π.seedDec ω = true then 1 else 0
  let f : Ω → ℝ := fun ω ↦ ∑ h : TreeHistory 4, P.histProb h * (matchCard (π.atOutcome ω) h : ℝ)
  have hg_int : MeasureTheory.Integrable g μ := integrable_seedInd μ π
  have hf_int : MeasureTheory.Integrable f μ := integrable_matchCardSum P μ π 4
  have hpoint' : ∀ ω : Ω, a + b * g ω ≤ optOn P 4 - f ω := fun ω ↦ by
    have heq := expect_matchCard_eq_expectedMatchingCard P (π.atOutcome ω) 4
    rw [expect_def] at heq
    simpa [f, g, ← heq] using hpoint ω
  have hint_l : MeasureTheory.Integrable (fun ω : Ω ↦ a + b * g ω) μ :=
    (MeasureTheory.integrable_const a).add (hg_int.const_mul b)
  have hint_r : MeasureTheory.Integrable (fun ω : Ω ↦ optOn P 4 - f ω) μ :=
    (MeasureTheory.integrable_const _).sub hf_int
  have hint := MeasureTheory.integral_mono hint_l hint_r hpoint'
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_const a) (hg_int.const_mul b),
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (MeasureTheory.integrable_const _) hf_int] at hint
  dsimp only [f, g] at hint
  simpa [randExpectedMatchingCard_def] using hint

/-- For any measure-theoretic randomized nonanticipating policy `π : RandOnlinePolicy Ω` on a
probability space `(Ω, μ)`, its regret under `sharpPlusLaw ε` is at least `2 * r * ε`, where
`r = μ {ω | π.seedDec ω = true}` is the seed-edge acceptance probability. -/
theorem regret_sharpPlusLaw_ge_two_mul_integral_seed_rand
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (π : RandOnlinePolicy Ω) :
    2 * (∫ ω : Ω, (if π.seedDec ω = true then (1 : ℝ) else 0) ∂μ) * ε ≤
      optOn (sharpPlusLaw ε hε0 hε1) 4 -
        randExpectedMatchingCard (sharpPlusLaw ε hε0 hε1) μ π 4 := by
  have h := regret_rand_of_pointwise (sharpPlusLaw ε hε0 hε1) μ π 0 (2 * ε) (fun ω ↦ by
    have hreg := regret_sharpPlusLaw_ge_two_mul_seedProb ε hε0 hε1 (π.atOutcome ω).toOnlinePolicy
    simp only [DetOnlinePolicy.toOnlinePolicy_seedProb, RandOnlinePolicy.atOutcome_seedDec] at hreg
    linarith)
  linarith

/-- For any measure-theoretic randomized nonanticipating policy `π : RandOnlinePolicy Ω` on a
probability space `(Ω, μ)`, its regret under `sharpMinusLaw ε` is at least `2 * (1 - r) * ε`,
where `r = μ {ω | π.seedDec ω = true}` is the seed-edge acceptance probability. -/
theorem regret_sharpMinusLaw_ge_two_mul_one_sub_integral_seed_rand
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (π : RandOnlinePolicy Ω) :
    2 * (1 - ∫ ω : Ω, (if π.seedDec ω = true then (1 : ℝ) else 0) ∂μ) * ε ≤
      optOn (sharpMinusLaw ε hε0 hε1) 4 -
        randExpectedMatchingCard (sharpMinusLaw ε hε0 hε1) μ π 4 := by
  have h := regret_rand_of_pointwise (sharpMinusLaw ε hε0 hε1) μ π (2 * ε) (-(2 * ε)) (fun ω ↦ by
    have hreg := regret_sharpMinusLaw_ge_two_mul_one_sub_seedProb ε hε0 hε1
      (π.atOutcome ω).toOnlinePolicy
    simp only [DetOnlinePolicy.toOnlinePolicy_seedProb, RandOnlinePolicy.atOutcome_seedDec] at hreg
    linarith)
  linarith

/-- For every measure-theoretic randomized nonanticipating policy `π : RandOnlinePolicy Ω` on a
probability space `(Ω, μ)` and `0 ≤ ε ≤ 1 / 3`, the maximum regret of `π` across `sharpPlusLaw ε`
and `sharpMinusLaw ε` is at least `ε`. -/
theorem max_regret_sharpPlus_sharpMinus_ge_rand
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (π : RandOnlinePolicy Ω) :
    ε ≤ max
      (optOn (sharpPlusLaw ε hε0 hε1) 4 -
        randExpectedMatchingCard (sharpPlusLaw ε hε0 hε1) μ π 4)
      (optOn (sharpMinusLaw ε hε0 hε1) 4 -
        randExpectedMatchingCard (sharpMinusLaw ε hε0 hε1) μ π 4) := by
  by_cases hr : (1 / 2 : ℝ) ≤ ∫ ω : Ω, (if π.seedDec ω = true then (1 : ℝ) else 0) ∂μ
  · refine le_trans ?_ (le_max_left _ _)
    have hplus := regret_sharpPlusLaw_ge_two_mul_integral_seed_rand ε hε0 hε1 μ π
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    have hminus := regret_sharpMinusLaw_ge_two_mul_one_sub_integral_seed_rand ε hε0 hε1 μ π
    nlinarith

/-- For every error budget `0 < ε ≤ 1 / 3` and every measure-theoretic randomized nonanticipating
policy `π : RandOnlinePolicy Ω` on any probability space `(Ω, μ)`, some growth law
`P ∈ {sharpPlusLaw ε, sharpMinusLaw ε}` has cumulative conditional total-variation error
`cumTVError 4 P uniformForecast4.toGrowthLaw = ε` relative to the four-vertex uniform forecast and
incurs regret `optOn P 4 - randExpectedMatchingCard P μ π 4 ≥ ε`. -/
theorem exists_sharpPair_regret_ge_rand {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (π : RandOnlinePolicy Ω) :
    ∃ P ∈ ({sharpPlusLaw ε (le_of_lt hε0) hε1,
            sharpMinusLaw ε (le_of_lt hε0) hε1} : Set GrowthLaw),
      cumTVError 4 P uniformForecast4.toGrowthLaw = ε ∧
      ε ≤ optOn P 4 - randExpectedMatchingCard P μ π 4 := by
  have hε0' : 0 ≤ ε := le_of_lt hε0
  by_cases hr : (1 / 2 : ℝ) ≤ ∫ ω : Ω, (if π.seedDec ω = true then (1 : ℝ) else 0) ∂μ
  · refine ⟨sharpPlusLaw ε hε0' hε1, Set.mem_insert _ _,
      cumTVError_sharpPlusLaw ε hε0' hε1, ?_⟩
    have hplus := regret_sharpPlusLaw_ge_two_mul_integral_seed_rand ε hε0' hε1 μ π
    nlinarith
  · refine ⟨sharpMinusLaw ε hε0' hε1, Set.mem_insert_of_mem _ (Set.mem_singleton _),
      cumTVError_sharpMinusLaw ε hε0' hε1, ?_⟩
    have hminus := regret_sharpMinusLaw_ge_two_mul_one_sub_integral_seed_rand ε hε0' hε1 μ π
    nlinarith

end Papers.arxiv_2609_40077

end
