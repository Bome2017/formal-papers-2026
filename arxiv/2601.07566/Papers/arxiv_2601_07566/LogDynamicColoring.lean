module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Benson-Tilsen, "Dynamic $(Δ+ 1)$
   Vertex Coloring", arXiv:2601.07566, https://arxiv.org/abs/2601.07566. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_07566/README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2601_07566.LevelDataStructure
public import Papers.arxiv_2601_07566.Preliminaries
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Logarithmic-Time Dynamic $(\Delta + 1)$-Coloring ($\mathcal{A}_{\log}$, BCHN 2018)

This module formalizes Algorithms 1, 2, and 3 (`alg:insert_log`, `alg:UL`, `alg:recolor_log`)
and the probabilistic analysis of Section 3.1 (`subsec:log_dyn_d+1`) of Noam Benson-Tilsen,
*Dynamic $(\Delta + 1)$ Vertex Coloring* (`arXiv:2601.07566`).

## Main definitions

- `Papers.arxiv_2601_07566.LevelRange`: valid level range $\{4, \ldots, L\}$.
- `Papers.arxiv_2601_07566.levelPotential`: exact integer potential function proving
  termination of Algorithm 2 (`alg:UL`).
- `Papers.arxiv_2601_07566.updateLevelsStep` and `updateLevels`: Algorithm 2 (`alg:UL`).
- `Papers.arxiv_2601_07566.recolorLog`: Algorithm 3 (`alg:recolor_log`).
- `Papers.arxiv_2601_07566.edgeInsertLog`: Algorithm 1 (`alg:insert_log`).

## Main results

- `Papers.arxiv_2601_07566.levelPotential_lt_of_upMove` and
  `levelPotential_lt_of_downMove`: strict potential decrease on every promotion and demotion.
- `Papers.arxiv_2601_07566.updateLevels_spec`: unconditional termination and restoration of
  both Invariant 3.1 (`InvDown`) and Invariant 3.2 (`InvUp`) for all $\beta \ge 2$ and
  $\Delta \le \beta^L$.
- `Papers.arxiv_2601_07566.recolorLog_valid` and `edgeInsertLog_valid`: termination and
  proper-coloring restoration for Algorithms 3 and 1.
- `Papers.arxiv_2601_07566.recolorLog_conflictProb_le` and
  `recolorLog_expected_work_le`: uniform-sampling conflict probability and $O(1)$ expected
  local cascade-work bound using `CslibFrontier.Probability.PMF.Uniform`.
-/

public section

namespace Papers.arxiv_2601_07566

open SimpleGraph

section UpdateLevels

variable {V : Type*}

/-- Valid level range `ℓ(v) ∈ {4, ..., L}` for `A_log` (`arXiv:2601.07566`, Section 3.1). -/
def LevelRange (L : ℕ) (ℓ : V → ℕ) : Prop :=
  ∀ v : V, 4 ≤ ℓ v ∧ ℓ v ≤ L

/-- A constant level assignment at level `4` satisfies `LevelRange L` when `4 ≤ L`. -/
theorem levelRange_const_four {L : ℕ} (hL : 4 ≤ L) :
    LevelRange L (fun _ : V ↦ 4) :=
  fun _ ↦ ⟨le_refl _, hL⟩

/-- Exact natural-number potential function proving unconditional termination of Algorithm 2
(`alg:UL`, `Update levels`) for all `β ≥ 2` and `L ≥ 4`:
`Φ(ℓ) = 2(β - 1)β^{L - 1} ∑_v (ℓ v - 4) + ∑_u ∑_w β^{L - max (ℓ u) (ℓ w)}`. -/
def levelPotential [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β L : ℕ) (ℓ : V → ℕ) : ℕ :=
  2 * (β - 1) * β ^ (L - 1) * (∑ v : V, (ℓ v - 4)) +
    ∑ u : V, ∑ w ∈ G.neighborFinset u, β ^ (L - max (ℓ u) (ℓ w))

private theorem pow_sub_eq_sum_range {β L a b : ℕ}
    (hβ : 1 ≤ β) (hab : a ≤ b) (hbL : b ≤ L) :
    β ^ (L - a) - β ^ (L - b) =
      (β - 1) * ∑ j ∈ Finset.Ico a b, β ^ (L - j - 1) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ k ih =>
    by_cases hak : a ≤ k
    · rw [Finset.sum_Ico_succ_top hak, Nat.mul_add, ← ih hak (by omega)]
      have hstep : β ^ (L - k) - β ^ (L - (k + 1)) = (β - 1) * β ^ (L - k - 1) := by
        have h1 : L - k = (L - k - 1) + 1 := by omega
        have h2 : L - (k + 1) = L - k - 1 := by omega
        have h3 : β ^ (L - k) = β * β ^ (L - k - 1) := by
          conv_lhs => rw [h1]
          rw [pow_succ']
        rw [h2, h3, Nat.sub_mul, one_mul]
      have hle1 : β ^ (L - (k + 1)) ≤ β ^ (L - k) := Nat.pow_le_pow_right hβ (by omega)
      have hle2 : β ^ (L - k) ≤ β ^ (L - a) := Nat.pow_le_pow_right hβ (by omega)
      omega
    · have ha : a = k + 1 := by omega
      subst ha
      simp

private theorem neighbor_edge_diff_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {β L : ℕ} (hβ : 1 ≤ β) (ℓ : V → ℕ) (x : V) {a b : ℕ}
    (hab : a ≤ b) (hbL : b ≤ L) :
    ∑ w ∈ G.neighborFinset x, (β ^ (L - max a (ℓ w)) - β ^ (L - max b (ℓ w))) =
      (β - 1) * ∑ j ∈ Finset.Ico a b,
        β ^ (L - j - 1) * ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card := by
  have hterm : ∀ w ∈ G.neighborFinset x,
      β ^ (L - max a (ℓ w)) - β ^ (L - max b (ℓ w)) =
        (β - 1) * ∑ j ∈ Finset.Ico a b, if ℓ w ≤ j then β ^ (L - j - 1) else 0 := by
    intro w _
    by_cases hwb : ℓ w < b
    · have hmax_b : max b (ℓ w) = b := max_eq_left (by omega)
      have hmax_a_le : max a (ℓ w) ≤ b := max_le hab (by omega)
      rw [hmax_b, pow_sub_eq_sum_range hβ hmax_a_le hbL]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext j
      simp only [Finset.mem_Ico, Finset.mem_filter, max_le_iff]
      omega
    · have hge : b ≤ ℓ w := not_lt.mp hwb
      have hmax_a : max a (ℓ w) = ℓ w := max_eq_right (by omega)
      have hmax_b : max b (ℓ w) = ℓ w := max_eq_right hge
      rw [hmax_a, hmax_b, Nat.sub_self]
      symm
      rw [mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjb : j < b := (Finset.mem_Ico.mp hj).2
      have hnot : ¬ ℓ w ≤ j := by omega
      simp [hnot]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem double_edge_sum_update [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {β L : ℕ} (ℓ : V → ℕ) (x : V) (b : ℕ) :
    (∑ u : V, ∑ w ∈ G.neighborFinset u, β ^ (L - max (ℓ u) (ℓ w))) +
      2 * (∑ w ∈ G.neighborFinset x, β ^ (L - max b (ℓ w))) =
    (∑ u : V, ∑ w ∈ G.neighborFinset u,
      β ^ (L - max (Function.update ℓ x b u) (Function.update ℓ x b w))) +
      2 * (∑ w ∈ G.neighborFinset x, β ^ (L - max (ℓ x) (ℓ w))) := by
  let f : (V → ℕ) → V → V → ℕ := fun g u w ↦ β ^ (L - max (g u) (g w))
  let ℓ' := Function.update ℓ x b
  have houter : ∀ g : V → ℕ,
      ∑ u : V, ∑ w ∈ G.neighborFinset u, f g u w =
        (∑ w ∈ G.neighborFinset x, f g x w) +
        ∑ u ∈ Finset.univ.erase x, ∑ w ∈ G.neighborFinset u, f g u w := by
    intro g
    rw [← Finset.add_sum_erase Finset.univ (fun u ↦ ∑ w ∈ G.neighborFinset u, f g u w)
      (Finset.mem_univ x)]
  rw [houter ℓ, houter ℓ']
  have hx_inner_ℓ : ∑ w ∈ G.neighborFinset x, f ℓ x w =
      ∑ w ∈ G.neighborFinset x, β ^ (L - max (ℓ x) (ℓ w)) := rfl
  have hx_inner_ℓ' : ∑ w ∈ G.neighborFinset x, f ℓ' x w =
      ∑ w ∈ G.neighborFinset x, β ^ (L - max b (ℓ w)) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwx : w ≠ x := ((G.mem_neighborFinset x w).mp hw).ne.symm
    simp [f, ℓ', Function.update_of_ne hwx]
  have hrest :
      (∑ u ∈ Finset.univ.erase x, ∑ w ∈ G.neighborFinset u, f ℓ u w) +
        (∑ w ∈ G.neighborFinset x, β ^ (L - max b (ℓ w))) =
      (∑ u ∈ Finset.univ.erase x, ∑ w ∈ G.neighborFinset u, f ℓ' u w) +
        (∑ w ∈ G.neighborFinset x, β ^ (L - max (ℓ x) (ℓ w))) := by
    have hsplit : ∀ g : V → ℕ,
        ∑ u ∈ Finset.univ.erase x, ∑ w ∈ G.neighborFinset u, f g u w =
          (∑ u ∈ G.neighborFinset x, f g u x) +
          ∑ u ∈ Finset.univ.erase x, ∑ w ∈ (G.neighborFinset u).erase x, f g u w := by
      intro g
      have h1 : ∀ u ∈ Finset.univ.erase x,
          ∑ w ∈ G.neighborFinset u, f g u w =
            (if x ∈ G.neighborFinset u then f g u x else 0) +
            ∑ w ∈ (G.neighborFinset u).erase x, f g u w := by
        intro u _
        by_cases hxu : x ∈ G.neighborFinset u
        · simp only [hxu, ↓reduceIte]
          rw [Finset.add_sum_erase _ _ hxu]
        · simp [hxu]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h.ne.symm, h.symm⟩⟩
    rw [hsplit ℓ, hsplit ℓ']
    have hother :
        ∑ u ∈ Finset.univ.erase x, ∑ w ∈ (G.neighborFinset u).erase x, f ℓ u w =
        ∑ u ∈ Finset.univ.erase x, ∑ w ∈ (G.neighborFinset u).erase x, f ℓ' u w := by
      refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun w hw ↦ ?_
      have hux : u ≠ x := (Finset.mem_erase.mp hu).1
      have hwx : w ≠ x := (Finset.mem_erase.mp hw).1
      simp [f, ℓ', Function.update_of_ne hux, Function.update_of_ne hwx]
    have hsym_ℓ : ∑ u ∈ G.neighborFinset x, f ℓ u x =
        ∑ w ∈ G.neighborFinset x, β ^ (L - max (ℓ x) (ℓ w)) :=
      Finset.sum_congr rfl fun w _ ↦ by simp [f, max_comm]
    have hsym_ℓ' : ∑ u ∈ G.neighborFinset x, f ℓ' u x =
        ∑ w ∈ G.neighborFinset x, β ^ (L - max b (ℓ w)) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwx : w ≠ x := ((G.mem_neighborFinset x w).mp hw).ne.symm
      simp [f, ℓ', Function.update_of_ne hwx, max_comm]
    rw [hother, hsym_ℓ, hsym_ℓ']
    omega
  rw [hx_inner_ℓ, hx_inner_ℓ']
  omega

/-- Strictly decreases `levelPotential` when promoting `x` from `ℓ x` to `b > ℓ x` across
levels violating Invariant 3.2 (`arXiv:2601.07566`, Algorithm 2 `alg:UL`). -/
theorem levelPotential_lt_of_upMove [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {β L : ℕ} (hβ : 2 ≤ β) {ℓ : V → ℕ} (hrng : LevelRange L ℓ)
    {x : V} {b : ℕ} (hlt : ℓ x < b) (hbL : b ≤ L)
    (hviol : ∀ j, ℓ x ≤ j → j < b →
      β ^ j < ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card) :
    levelPotential G β L (Function.update ℓ x b) < levelPotential G β L ℓ := by
  have h1 : ∀ w ∈ G.neighborFinset x,
      β ^ (L - max b (ℓ w)) ≤ β ^ (L - max (ℓ x) (ℓ w)) := fun w _ ↦
    Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (max_le_max_right _ (le_of_lt hlt)) L)
  have hdiff_eq :
      (∑ w ∈ G.neighborFinset x, β ^ (L - max (ℓ x) (ℓ w))) -
      (∑ w ∈ G.neighborFinset x, β ^ (L - max b (ℓ w))) =
        ∑ w ∈ G.neighborFinset x,
          (β ^ (L - max (ℓ x) (ℓ w)) - β ^ (L - max b (ℓ w))) := by
    have hadd :
        (∑ w ∈ G.neighborFinset x, β ^ (L - max b (ℓ w))) +
        (∑ w ∈ G.neighborFinset x,
          (β ^ (L - max (ℓ x) (ℓ w)) - β ^ (L - max b (ℓ w)))) =
        ∑ w ∈ G.neighborFinset x, β ^ (L - max (ℓ x) (ℓ w)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w hw ↦ Nat.add_sub_of_le (h1 w hw)
    omega
  have hsum_ge :
      (β - 1) * ((b - ℓ x) * β ^ (L - 1) + 1) ≤
        ∑ w ∈ G.neighborFinset x,
          (β ^ (L - max (ℓ x) (ℓ w)) - β ^ (L - max b (ℓ w))) := by
    rw [neighbor_edge_diff_sum G (by omega) ℓ x (le_of_lt hlt) hbL]
    refine Nat.mul_le_mul_left (β - 1) ?_
    have hterm : ∀ j ∈ Finset.Ico (ℓ x) b,
        β ^ (L - 1) + 1 ≤
          β ^ (L - j - 1) * ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card := by
      intro j hj
      have hj_lo : ℓ x ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_hi : j < b := (Finset.mem_Ico.mp hj).2
      have hcard_ge : β ^ j + 1 ≤ ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card :=
        hviol j hj_lo hj_hi
      have hpow_mul : β ^ (L - j - 1) * β ^ j = β ^ (L - 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hpow_pos : 1 ≤ β ^ (L - j - 1) := Nat.one_le_pow _ _ (by omega)
      calc
        β ^ (L - 1) + 1 ≤ β ^ (L - j - 1) * β ^ j + β ^ (L - j - 1) := by omega
        _ = β ^ (L - j - 1) * (β ^ j + 1) := by ring
        _ ≤ β ^ (L - j - 1) * ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card :=
          Nat.mul_le_mul_left _ hcard_ge
    calc
      (b - ℓ x) * β ^ (L - 1) + 1
          ≤ (b - ℓ x) * (β ^ (L - 1) + 1) := by
            have hne : 1 ≤ b - ℓ x := by omega
            have hexp :
                (b - ℓ x) * (β ^ (L - 1) + 1) = (b - ℓ x) * β ^ (L - 1) + (b - ℓ x) := by
              ring
            omega
      _ = ∑ _j ∈ Finset.Ico (ℓ x) b, (β ^ (L - 1) + 1) := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico (ℓ x) b,
            β ^ (L - j - 1) * ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card :=
        Finset.sum_le_sum hterm
  have hsum_le_orig :
      ∑ w ∈ G.neighborFinset x, β ^ (L - max b (ℓ w)) ≤
        ∑ w ∈ G.neighborFinset x, β ^ (L - max (ℓ x) (ℓ w)) := Finset.sum_le_sum h1
  have hv_sum :
      (∑ v : V, (Function.update ℓ x b v - 4)) = (∑ v : V, (ℓ v - 4)) + (b - ℓ x) := by
    rw [← Finset.add_sum_erase Finset.univ
        (fun v ↦ Function.update ℓ x b v - 4) (Finset.mem_univ x),
      ← Finset.add_sum_erase Finset.univ (fun v ↦ ℓ v - 4) (Finset.mem_univ x)]
    have hrest :
        ∑ v ∈ Finset.univ.erase x, (Function.update ℓ x b v - 4) =
          ∑ v ∈ Finset.univ.erase x, (ℓ v - 4) :=
      Finset.sum_congr rfl fun v hv ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]
    rw [hrest, Function.update_self]
    have hx4 : 4 ≤ ℓ x := (hrng x).1
    omega
  have hedge_rel := double_edge_sum_update G (β := β) (L := L) ℓ x b
  simp only [levelPotential, hv_sum]
  have hmul_eq :
      2 * (β - 1) * β ^ (L - 1) * ((∑ v : V, (ℓ v - 4)) + (b - ℓ x)) =
      2 * (β - 1) * β ^ (L - 1) * (∑ v : V, (ℓ v - 4)) +
        2 * ((β - 1) * ((b - ℓ x) * β ^ (L - 1))) := by ring
  have hmul_pos : 1 ≤ (β - 1) := by omega
  have hdrop3 :
      2 * ((β - 1) * ((b - ℓ x) * β ^ (L - 1))) + 2 ≤
        2 * ((∑ w ∈ G.neighborFinset x, β ^ (L - max (ℓ x) (ℓ w))) -
          (∑ w ∈ G.neighborFinset x, β ^ (L - max b (ℓ w)))) := by
    rw [hdiff_eq]
    have h2 := Nat.mul_le_mul_left 2 hsum_ge
    have : 2 * ((β - 1) * ((b - ℓ x) * β ^ (L - 1) + 1)) =
        2 * ((β - 1) * ((b - ℓ x) * β ^ (L - 1))) + 2 * (β - 1) := by ring
    omega
  omega

/-- Strictly decreases `levelPotential` when demoting `x` from `ℓ x` to `b < ℓ x` across
levels with `< β^j` lower-or-equal neighbors (`arXiv:2601.07566`, Algorithm 2 `alg:UL`). -/
theorem levelPotential_lt_of_downMove [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {β L : ℕ} (hβ : 2 ≤ β) {ℓ : V → ℕ} (hrng : LevelRange L ℓ)
    {x : V} {b : ℕ} (hb4 : 4 ≤ b) (hlt : b < ℓ x)
    (hlow : ∀ j, b ≤ j → j < ℓ x →
      ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card < β ^ j) :
    levelPotential G β L (Function.update ℓ x b) < levelPotential G β L ℓ := by
  have hxL : ℓ x ≤ L := (hrng x).2
  have h1 : ∀ w ∈ G.neighborFinset x,
      β ^ (L - max (ℓ x) (ℓ w)) ≤ β ^ (L - max b (ℓ w)) := fun w _ ↦
    Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (max_le_max_right _ (le_of_lt hlt)) L)
  have hdiff_eq :
      (∑ w ∈ G.neighborFinset x, β ^ (L - max b (ℓ w))) -
      (∑ w ∈ G.neighborFinset x, β ^ (L - max (ℓ x) (ℓ w))) =
        ∑ w ∈ G.neighborFinset x,
          (β ^ (L - max b (ℓ w)) - β ^ (L - max (ℓ x) (ℓ w))) := by
    have hadd :
        (∑ w ∈ G.neighborFinset x, β ^ (L - max (ℓ x) (ℓ w))) +
        (∑ w ∈ G.neighborFinset x,
          (β ^ (L - max b (ℓ w)) - β ^ (L - max (ℓ x) (ℓ w)))) =
        ∑ w ∈ G.neighborFinset x, β ^ (L - max b (ℓ w)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w hw ↦ Nat.add_sub_of_le (h1 w hw)
    omega
  have hsum_le :
      ∑ w ∈ G.neighborFinset x, (β ^ (L - max b (ℓ w)) - β ^ (L - max (ℓ x) (ℓ w))) +
        (β - 1) ≤
      (β - 1) * ((ℓ x - b) * β ^ (L - 1)) := by
    rw [neighbor_edge_diff_sum G (by omega) ℓ x (le_of_lt hlt) hxL]
    have hterm : ∀ j ∈ Finset.Ico b (ℓ x),
        β ^ (L - j - 1) * ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card + 1 ≤
          β ^ (L - 1) := by
      intro j hj
      have hj_lo : b ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_hi : j < ℓ x := (Finset.mem_Ico.mp hj).2
      have hcard_lt : ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card + 1 ≤ β ^ j :=
        hlow j hj_lo hj_hi
      have hpow_mul : β ^ (L - j - 1) * β ^ j = β ^ (L - 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hpow_pos : 1 ≤ β ^ (L - j - 1) := Nat.one_le_pow _ _ (by omega)
      calc
        β ^ (L - j - 1) * ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card + 1
            ≤ β ^ (L - j - 1) * ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card +
              β ^ (L - j - 1) := by omega
        _ = β ^ (L - j - 1) * (((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card + 1) := by
          ring
        _ ≤ β ^ (L - j - 1) * β ^ j := Nat.mul_le_mul_left _ hcard_lt
        _ = β ^ (L - 1) := hpow_mul
    have hinner :
        (∑ j ∈ Finset.Ico b (ℓ x),
          β ^ (L - j - 1) * ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card) + 1 ≤
        (ℓ x - b) * β ^ (L - 1) := by
      have hsum_add :
          (∑ j ∈ Finset.Ico b (ℓ x),
            β ^ (L - j - 1) * ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card) +
          (ℓ x - b) ≤
          (ℓ x - b) * β ^ (L - 1) := by
        calc
          (∑ j ∈ Finset.Ico b (ℓ x),
              β ^ (L - j - 1) * ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card) +
            (ℓ x - b)
              = ∑ j ∈ Finset.Ico b (ℓ x),
                  (β ^ (L - j - 1) *
                    ((G.neighborFinset x).filter fun w ↦ ℓ w ≤ j).card + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
          _ ≤ ∑ _j ∈ Finset.Ico b (ℓ x), β ^ (L - 1) := Finset.sum_le_sum hterm
          _ = (ℓ x - b) * β ^ (L - 1) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      omega
    have hmul := Nat.mul_le_mul_left (β - 1) hinner
    rw [Nat.mul_add, mul_one] at hmul
    exact hmul
  have hsum_le_new :
      ∑ w ∈ G.neighborFinset x, β ^ (L - max (ℓ x) (ℓ w)) ≤
        ∑ w ∈ G.neighborFinset x, β ^ (L - max b (ℓ w)) := Finset.sum_le_sum h1
  have hv_sum :
      (∑ v : V, (Function.update ℓ x b v - 4)) + (ℓ x - b) = ∑ v : V, (ℓ v - 4) := by
    rw [← Finset.add_sum_erase Finset.univ
        (fun v ↦ Function.update ℓ x b v - 4) (Finset.mem_univ x),
      ← Finset.add_sum_erase Finset.univ (fun v ↦ ℓ v - 4) (Finset.mem_univ x)]
    have hrest :
        ∑ v ∈ Finset.univ.erase x, (Function.update ℓ x b v - 4) =
          ∑ v ∈ Finset.univ.erase x, (ℓ v - 4) :=
      Finset.sum_congr rfl fun v hv ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]
    rw [hrest, Function.update_self]
    omega
  have hedge_rel := double_edge_sum_update G (β := β) (L := L) ℓ x b
  simp only [levelPotential]
  have hmul_eq :
      2 * (β - 1) * β ^ (L - 1) * (∑ v : V, (ℓ v - 4)) =
      2 * (β - 1) * β ^ (L - 1) * (∑ v : V, (Function.update ℓ x b v - 4)) +
        2 * ((β - 1) * ((ℓ x - b) * β ^ (L - 1))) := by
    rw [← hv_sum]
    ring
  have hmul_pos : 1 ≤ β - 1 := by omega
  omega

/-- One iteration of Algorithm 2 (`alg:UL`, `Update levels`, `arXiv:2601.07566`, Section 3.1):
if any vertex violates Invariant 3.2, promote one such vertex to the minimal level `k > ℓ(x)`
restoring Invariant 3.2; otherwise, if any vertex with `ℓ(x) > 4` violates Invariant 3.1,
demote it to the maximal `k' < ℓ(x)` having at least `β^{k' - 1}` down-neighbors (or `4`). -/
noncomputable def updateLevelsStep [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β L : ℕ) (ℓ : V → ℕ) : V → ℕ := by
  classical
  let upBad : Finset V :=
    Finset.univ.filter fun x ↦
      β ^ (ℓ x) < ((G.neighborFinset x).filter fun u ↦ ℓ u ≤ ℓ x).card
  let downBad : Finset V :=
    Finset.univ.filter fun x ↦ 4 < ℓ x ∧ (downNeighbors G ℓ x).card < β ^ (ℓ x - 5)
  exact if hup : upBad.Nonempty then
    let x := hup.choose
    let validUp : Finset ℕ :=
      (Finset.Icc (ℓ x + 1) L).filter fun k ↦
        ((G.neighborFinset x).filter fun u ↦ ℓ u ≤ k).card ≤ β ^ k
    if hv : validUp.Nonempty then
      Function.update ℓ x (validUp.min' hv)
    else ℓ
  else if hdn : downBad.Nonempty then
    let x := hdn.choose
    let validDown : Finset ℕ :=
      (Finset.Ico 4 (ℓ x)).filter fun k ↦
        β ^ (k - 1) ≤ ((G.neighborFinset x).filter fun u ↦ ℓ u < k).card
    let k' := if hvd : validDown.Nonempty then validDown.max' hvd else 4
    Function.update ℓ x k'
  else ℓ

/-- Every active iteration of `updateLevelsStep` preserves `LevelRange L` and strictly
decreases `levelPotential G β L`. -/
theorem updateLevelsStep_spec [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {β L : ℕ} (hβ : 2 ≤ β) (hdeg : ∀ v : V, G.degree v ≤ β ^ L)
    {ℓ : V → ℕ} (hrng : LevelRange L ℓ)
    (hbad : ¬ (InvDown G β ℓ ∧ InvUp G β ℓ)) :
    LevelRange L (updateLevelsStep G β L ℓ) ∧
    levelPotential G β L (updateLevelsStep G β L ℓ) < levelPotential G β L ℓ := by
  classical
  let upBad : Finset V :=
    Finset.univ.filter fun x ↦
      β ^ (ℓ x) < ((G.neighborFinset x).filter fun u ↦ ℓ u ≤ ℓ x).card
  let downBad : Finset V :=
    Finset.univ.filter fun x ↦ 4 < ℓ x ∧ (downNeighbors G ℓ x).card < β ^ (ℓ x - 5)
  by_cases hup : upBad.Nonempty
  · let x := hup.choose
    have hx_mem : x ∈ upBad := hup.choose_spec
    have hx_viol : β ^ (ℓ x) < ((G.neighborFinset x).filter fun u ↦ ℓ u ≤ ℓ x).card :=
      (Finset.mem_filter.mp hx_mem).2
    have hx_lt_L : ℓ x < L := by
      have hxL := (hrng x).2
      by_contra hge
      have heq : ℓ x = L := by omega
      have hcard : ((G.neighborFinset x).filter fun u ↦ ℓ u ≤ ℓ x).card ≤ β ^ L :=
        (Finset.card_filter_le _ _).trans
          ((G.card_neighborFinset_eq_degree x).le.trans (hdeg x))
      rw [heq] at hx_viol hcard
      omega
    let validUp : Finset ℕ :=
      (Finset.Icc (ℓ x + 1) L).filter fun k ↦
        ((G.neighborFinset x).filter fun u ↦ ℓ u ≤ k).card ≤ β ^ k
    have hv : validUp.Nonempty := by
      refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, ?_⟩⟩
      exact (Finset.card_filter_le _ _).trans
        ((G.card_neighborFinset_eq_degree x).le.trans (hdeg x))
    have hstep_eq : updateLevelsStep G β L ℓ = Function.update ℓ x (validUp.min' hv) := by
      unfold updateLevelsStep
      simp only [upBad, hup, ↓reduceDIte, x, validUp, hv]
    rw [hstep_eq]
    have hmin_mem : validUp.min' hv ∈ validUp := Finset.min'_mem validUp hv
    have hmin_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmin_mem).1
    refine ⟨?_, ?_⟩
    · intro v
      by_cases hvx : v = x
      · subst hvx
        rw [Function.update_self]
        have hx4 := (hrng x).1
        omega
      · rw [Function.update_of_ne hvx]
        exact hrng v
    · refine levelPotential_lt_of_upMove G hβ hrng (by omega) hmin_icc.2 ?_
      intro j hj_lo hj_hi
      by_cases hjeq : j = ℓ x
      · exact hjeq ▸ hx_viol
      · have hj_not : j ∉ validUp :=
          fun hjm ↦ not_lt_of_ge (Finset.min'_le validUp j hjm) hj_hi
        simp only [validUp, Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hj_not
        exact hj_not ⟨by omega, by omega⟩
  · have hinvUp : InvUp G β ℓ := invUp_iff.mpr fun x ↦ by
      by_contra hlt
      push Not at hlt
      exact hup ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    have hdn : downBad.Nonempty := by
      by_contra hnone
      apply hbad
      refine ⟨invDown_iff.mpr fun x hx4 ↦ ?_, hinvUp⟩
      by_contra hlt
      push Not at hlt
      exact hnone ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx4, hlt⟩⟩
    let x := hdn.choose
    have hx_mem : x ∈ downBad := hdn.choose_spec
    have hx_gt4 : 4 < ℓ x := (Finset.mem_filter.mp hx_mem).2.1
    have hx_viol : (downNeighbors G ℓ x).card < β ^ (ℓ x - 5) :=
      (Finset.mem_filter.mp hx_mem).2.2
    let validDown : Finset ℕ :=
      (Finset.Ico 4 (ℓ x)).filter fun k ↦
        β ^ (k - 1) ≤ ((G.neighborFinset x).filter fun u ↦ ℓ u < k).card
    let k' := if hvd : validDown.Nonempty then validDown.max' hvd else 4
    have hstep_eq : updateLevelsStep G β L ℓ = Function.update ℓ x k' := by
      unfold updateLevelsStep
      simp only [upBad, hup, ↓reduceDIte, downBad, hdn, x, validDown, k']
    rw [hstep_eq]
    have hk'_range : 4 ≤ k' ∧ k' < ℓ x := by
      dsimp only [k']
      split_ifs with hvd
      · exact Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem validDown hvd)).1
      · omega
    refine ⟨?_, ?_⟩
    · intro v
      by_cases hvx : v = x
      · subst hvx
        rw [Function.update_self]
        have hxL := (hrng x).2
        omega
      · rw [Function.update_of_ne hvx]
        exact hrng v
    · refine levelPotential_lt_of_downMove G hβ hrng hk'_range.1 hk'_range.2 ?_
      intro j hj_lo hj_hi
      by_cases hjtop : j + 1 = ℓ x
      · have hfilt :
            ((G.neighborFinset x).filter fun u ↦ ℓ u ≤ j) = downNeighbors G ℓ x := by
          ext u
          simp only [Finset.mem_filter, mem_downNeighbors_iff, SimpleGraph.mem_neighborFinset]
          exact and_congr_right fun _ ↦ by omega
        rw [hfilt]
        have hpow : β ^ (ℓ x - 5) ≤ β ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hk_lt : j + 1 < ℓ x := by omega
        have hk_not : j + 1 ∉ validDown := by
          intro hmem
          dsimp only [k'] at hj_lo
          split_ifs at hj_lo with hvd
          · have hle : j + 1 ≤ validDown.max' hvd := Finset.le_max' validDown (j + 1) hmem
            omega
          · exact hvd ⟨j + 1, hmem⟩
        simp only [validDown, Finset.mem_filter, Finset.mem_Ico, not_and, not_le] at hk_not
        have hlt' := hk_not ⟨by omega, hk_lt⟩
        have hfilt :
            ((G.neighborFinset x).filter fun u ↦ ℓ u ≤ j) =
              ((G.neighborFinset x).filter fun u ↦ ℓ u < j + 1) := by
          ext u
          simp only [Finset.mem_filter]
          exact and_congr_right fun _ ↦ by omega
        rw [hfilt]
        simpa [Nat.add_sub_cancel] using hlt'

/-- Algorithm 2 (`alg:UL`, `Update levels`, `arXiv:2601.07566`, Section 3.1): iterates
`updateLevelsStep` until both Invariant 3.1 (`InvDown`) and Invariant 3.2 (`InvUp`) hold.
Termination is proved unconditionally via `levelPotential`. -/
noncomputable def updateLevels [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {β L : ℕ} (hβ : 2 ≤ β) (hdeg : ∀ v : V, G.degree v ≤ β ^ L)
    (ℓ : V → ℕ) (hrng : LevelRange L ℓ) : V → ℕ := by
  classical
  exact if hok : InvDown G β ℓ ∧ InvUp G β ℓ then
    ℓ
  else
    have hstep := updateLevelsStep_spec G hβ hdeg hrng hok
    updateLevels G hβ hdeg (updateLevelsStep G β L ℓ) hstep.1
termination_by levelPotential G β L ℓ
decreasing_by exact hstep.2

/-- Correctness of Algorithm 2 (`alg:UL`, `arXiv:2601.07566`, Section 3.1): `updateLevels`
terminates and outputs a level assignment in `{4, ..., L}` satisfying both Invariant 3.1
(`InvDown`) and Invariant 3.2 (`InvUp`). -/
theorem updateLevels_spec [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {β L : ℕ} (hβ : 2 ≤ β) (hdeg : ∀ v : V, G.degree v ≤ β ^ L)
    (ℓ : V → ℕ) (hrng : LevelRange L ℓ) :
    let ℓ' := updateLevels G hβ hdeg ℓ hrng
    LevelRange L ℓ' ∧ InvDown G β ℓ' ∧ InvUp G β ℓ' := by
  classical
  unfold updateLevels
  split_ifs with hok
  · exact ⟨hrng, hok.1, hok.2⟩
  · have hstep := updateLevelsStep_spec G hβ hdeg hrng hok
    exact updateLevels_spec G hβ hdeg (updateLevelsStep G β L ℓ) hstep.1
termination_by levelPotential G β L ℓ
decreasing_by exact hstep.2

end UpdateLevels

section RecolorLogAndProbability

variable {V : Type*}

/-- Algorithm 3 (`alg:recolor_log`, `arXiv:2601.07566`, Section 3.1) parameterized by any
subpalette selection oracle `pick` (representing the random draw `c ~ D_{N(v)}`): assigns
`χ(v) ← c`, and if a (necessarily unique) down-neighbor `w ∈ L(v)` has color `c`, recurses on
`w`. Termination follows immediately because `ℓ(w) < ℓ(v)`. -/
noncomputable def recolorLog [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (ℓ : V → ℕ)
    (pick : ∀ (χ : V → Fin (Δ + 1)) (v : V),
      (subpalette G χ ℓ v).Nonempty → Fin (Δ + 1))
    (χ : V → Fin (Δ + 1)) (v : V) : V → Fin (Δ + 1) := by
  classical
  have hne : (subpalette G χ ℓ v).Nonempty :=
    subpalette_nonempty χ ℓ (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le (hdeg v))
  let c := pick χ v hne
  let χ₁ := Function.update χ v c
  let conflicts := downColorPreimage G χ ℓ v c
  exact if hconf : conflicts.Nonempty then
    let w := hconf.choose
    recolorLog G hdeg ℓ pick χ₁ w
  else χ₁
termination_by ℓ v
decreasing_by
  have hw_mem : w ∈ conflicts := hconf.choose_spec
  exact (mem_downColorPreimage_iff.mp hw_mem).2.1

/-- Correctness of Algorithm 3 (`alg:recolor_log`, `arXiv:2601.07566`, Section 3.1): whenever
every pre-existing monochromatic edge (if any) is incident to `v`, `recolorLog` terminates and
produces a proper `(Δ + 1)`-coloring of `G`. -/
theorem recolorLog_valid [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (ℓ : V → ℕ)
    (pick : ∀ (χ : V → Fin (Δ + 1)) (v : V),
      (subpalette G χ ℓ v).Nonempty → Fin (Δ + 1))
    (hpick : ∀ χ v hne, pick χ v hne ∈ subpalette G χ ℓ v)
    (χ : V → Fin (Δ + 1)) (v : V)
    (hother : ∀ ⦃x y : V⦄, G.Adj x y → x ≠ v → y ≠ v → χ x ≠ χ y) :
    IsProperColoring G (recolorLog G hdeg ℓ pick χ v) := by
  classical
  rw [recolorLog]
  dsimp only
  have hne : (subpalette G χ ℓ v).Nonempty :=
    subpalette_nonempty χ ℓ (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le (hdeg v))
  let c := pick χ v hne
  let χ₁ := Function.update χ v c
  let conflicts := downColorPreimage G χ ℓ v c
  have hc_sub : c ∈ subpalette G χ ℓ v := hpick χ v hne
  have hfan := fanout_le_one_of_mem_subpalette hc_sub
  split_ifs with hconf
  · let w := hconf.choose
    have hw_mem : w ∈ conflicts := hconf.choose_spec
    have hw_lt : ℓ w < ℓ v := (mem_downColorPreimage_iff.mp hw_mem).2.1
    refine recolorLog_valid G hdeg ℓ pick hpick χ₁ w ?_
    intro x y hxy hxw hyw
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hxy.ne.symm
      simp only [χ₁, Function.update_self, Function.update_of_ne hyv]
      intro heq
      rcases lt_or_ge (ℓ y) (ℓ x) with hylt | hyge
      · have hy_mem : y ∈ conflicts := mem_downColorPreimage_iff.mpr ⟨hxy, hylt, heq.symm⟩
        have huniq := Finset.card_le_one.mp hfan.2 y hy_mem w hw_mem
        exact hyw huniq
      · exact hfan.1 y (mem_upNeighbors_iff.mpr ⟨hxy, hyge⟩) heq.symm
    · by_cases hyv : y = v
      · subst hyv
        simp only [χ₁, Function.update_self, Function.update_of_ne hxv]
        intro heq
        rcases lt_or_ge (ℓ x) (ℓ y) with hxlt | hxge
        · have hx_mem : x ∈ conflicts := mem_downColorPreimage_iff.mpr ⟨hxy.symm, hxlt, heq⟩
          have huniq := Finset.card_le_one.mp hfan.2 x hx_mem w hw_mem
          exact hxw huniq
        · exact hfan.1 x (mem_upNeighbors_iff.mpr ⟨hxy.symm, hxge⟩) heq
      · simp only [χ₁, Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hother hxy hxv hyv
  · refine IsProperColoring.of_forall fun x y hxy ↦ ?_
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hxy.ne.symm
      simp only [Function.update_self, Function.update_of_ne hyv]
      intro heq
      rcases lt_or_ge (ℓ y) (ℓ x) with hylt | hyge
      · exact hconf ⟨y, mem_downColorPreimage_iff.mpr ⟨hxy, hylt, heq.symm⟩⟩
      · exact hfan.1 y (mem_upNeighbors_iff.mpr ⟨hxy, hyge⟩) heq.symm
    · by_cases hyv : y = v
      · subst hyv
        simp only [Function.update_self, Function.update_of_ne hxv]
        intro heq
        rcases lt_or_ge (ℓ x) (ℓ y) with hxlt | hxge
        · exact hconf ⟨x, mem_downColorPreimage_iff.mpr ⟨hxy.symm, hxlt, heq⟩⟩
        · exact hfan.1 x (mem_upNeighbors_iff.mpr ⟨hxy.symm, hxge⟩) heq
      · simp only [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hother hxy hxv hyv
termination_by ℓ v
decreasing_by exact hw_lt

/-- Algorithm 1 (`alg:insert_log`, `Edge insertion_log`, `arXiv:2601.07566`, Section 3.1):
repairs the level structure on `G' = insertEdge G u v` via `updateLevels`, and if `{u, v}`
creates a color conflict (`u ≠ v ∧ χ u = χ v`), invokes `recolorLog` on the more-recently
recolored endpoint (`argmax_{w ∈ {u, v}} τ_w`). -/
noncomputable def edgeInsertLog [Fintype V] [DecidableEq V] {Δ β L : ℕ}
    (G : SimpleGraph V) (u v : V) [DecidableRel (insertEdge G u v).Adj]
    (hβ : 2 ≤ β)
    (hdeg : ∀ w : V, (insertEdge G u v).degree w ≤ Δ)
    (hΔL : Δ ≤ β ^ L)
    (ℓ : V → ℕ) (hrng : LevelRange L ℓ)
    (τ : V → ℕ)
    (pick : ∀ (ℓ' : V → ℕ) (χ : V → Fin (Δ + 1)) (x : V),
      (subpalette (insertEdge G u v) χ ℓ' x).Nonempty → Fin (Δ + 1))
    (χ : V → Fin (Δ + 1)) : (V → ℕ) × (V → Fin (Δ + 1)) :=
  let G' := insertEdge G u v
  let ℓ' := updateLevels G' hβ (fun w ↦ (hdeg w).trans hΔL) ℓ hrng
  let x := if τ v ≤ τ u then u else v
  let χ' := if u ≠ v ∧ χ u = χ v then recolorLog G' hdeg ℓ' (pick ℓ') χ x else χ
  (ℓ', χ')

/-- Correctness of Algorithm 1 (`alg:insert_log`, `arXiv:2601.07566`, Section 3.1): after
inserting `{u, v}`, `edgeInsertLog` restores both Invariant 3.1 (`InvDown`) and Invariant 3.2
(`InvUp`) on the updated graph and produces a proper `(Δ + 1)`-coloring. -/
theorem edgeInsertLog_valid [Fintype V] [DecidableEq V] {Δ β L : ℕ}
    (G : SimpleGraph V) (u v : V) [DecidableRel (insertEdge G u v).Adj]
    (hβ : 2 ≤ β)
    (hdeg : ∀ w : V, (insertEdge G u v).degree w ≤ Δ)
    (hΔL : Δ ≤ β ^ L)
    (ℓ : V → ℕ) (hrng : LevelRange L ℓ)
    (τ : V → ℕ)
    (pick : ∀ (ℓ' : V → ℕ) (χ : V → Fin (Δ + 1)) (x : V),
      (subpalette (insertEdge G u v) χ ℓ' x).Nonempty → Fin (Δ + 1))
    (hpick : ∀ ℓ' χ x hne,
      pick ℓ' χ x hne ∈ subpalette (insertEdge G u v) χ ℓ' x)
    (χ : V → Fin (Δ + 1)) (hχ : IsProperColoring G χ) :
    let res := edgeInsertLog G u v hβ hdeg hΔL ℓ hrng τ pick χ
    LevelRange L res.1 ∧
    InvDown (insertEdge G u v) β res.1 ∧
    InvUp (insertEdge G u v) β res.1 ∧
    IsProperColoring (insertEdge G u v) res.2 := by
  let G' := insertEdge G u v
  have hul := updateLevels_spec G' hβ (fun w ↦ (hdeg w).trans hΔL) ℓ hrng
  refine ⟨hul.1, hul.2.1, hul.2.2, ?_⟩
  dsimp only [edgeInsertLog]
  split_ifs with hconf hτ
  · refine recolorLog_valid G' hdeg _ (pick _) (hpick _) χ u ?_
    intro a b hab ha hb
    rcases insertEdge_adj.mp hab with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact hχ.ne_of_adj hG
    · exact absurd rfl ha
    · exact absurd rfl hb
  · refine recolorLog_valid G' hdeg _ (pick _) (hpick _) χ v ?_
    intro a b hab ha hb
    rcases insertEdge_adj.mp hab with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact hχ.ne_of_adj hG
    · exact absurd rfl hb
    · exact absurd rfl ha
  · refine IsProperColoring.of_forall fun a b hab ↦ ?_
    rcases insertEdge_adj.mp hab with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩
    · exact hχ.ne_of_adj hG
    · intro heq; exact hconf ⟨hne, heq⟩
    · intro heq; exact hconf ⟨hne.symm, heq.symm⟩

/-- Single-step conflict probability bound for Algorithm 3 (`alg:recolor_log`,
`arXiv:2601.07566`, Section 3.1.3): sampling `c ~ Unif(D_{N(v)})`, the probability that `c`
conflicts with any fixed down-neighbor `w ∈ L(v)` is at most `1 / |D_{N(v)}| ≤ 2 / (|L(v)| + 2)`
(and under `InvDown` with `4 < ℓ v`, at most `2 / (β^{ℓ(v) - 5} + 2)`). -/
theorem recolorLog_conflictProb_le [Fintype V] {Δ : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (χ : V → Fin (Δ + 1)) (ℓ : V → ℕ)
    {v : V} (hdeg : G.degree v ≤ Δ) (w : V) :
    let hne : (subpalette G χ ℓ v).Nonempty :=
      subpalette_nonempty χ ℓ (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le hdeg)
    let μ := Cslib.Probability.PMF.uniformOfFinset (subpalette G χ ℓ v) hne
    (μ.toOuterMeasure {c | χ w = c}).toReal ≤
      2 / (((downNeighbors G ℓ v).card : ℝ) + 2) := by
  classical
  intro hne μ
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  have hfilt_le : ((subpalette G χ ℓ v).filter (· ∈ {c | χ w = c})).card ≤ 1 := by
    have hsub : (subpalette G χ ℓ v).filter (· ∈ {c | χ w = c}) ⊆ {χ w} := by
      intro c hc
      simp only [Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_singleton] at hc ⊢
      exact hc.2.symm
    exact (Finset.card_le_card hsub).trans (by simp)
  have hcard_pos : (0 : ℝ) < ((subpalette G χ ℓ v).card : ℝ) :=
    Nat.cast_pos.mpr hne.card_pos
  have h2card := two_mul_card_subpalette_ge χ ℓ (v := v)
    (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le hdeg)
  have hlb :
      ((downNeighbors G ℓ v).card : ℝ) + 2 ≤ 2 * ((subpalette G χ ℓ v).card : ℝ) := by
    have : (downNeighbors G ℓ v).card + 2 ≤ 2 * (subpalette G χ ℓ v).card := by omega
    exact_mod_cast this
  have hnum : (((subpalette G χ ℓ v).filter (· ∈ {c | χ w = c})).card : ℝ) ≤ 1 := by
    exact_mod_cast hfilt_le
  calc
    (((subpalette G χ ℓ v).filter (· ∈ {c | χ w = c})).card : ℝ) /
        ((subpalette G χ ℓ v).card : ℝ)
        ≤ 1 / ((subpalette G χ ℓ v).card : ℝ) :=
      div_le_div_of_nonneg_right hnum hcard_pos.le
    _ ≤ 2 / (((downNeighbors G ℓ v).card : ℝ) + 2) := by
      rw [div_le_div_iff₀ hcard_pos (by positivity)]
      linarith

/-- Expected local cascade work bound for `recolor_log` (`arXiv:2601.07566`, Section 3.1.3):
under repaired Invariant 3.1 (`InvDown`, `4 < ℓ v`) and Invariant 3.2 (`InvUp`), the product
of a fixed down-neighbor's conflict probability and the `O(β^{ℓ(v)})` scan cost is bounded by
the constant `2 * β^5` (i.e., `O(1)` for constant `β`). -/
theorem recolorLog_expected_work_le [Fintype V] {Δ β : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (χ : V → Fin (Δ + 1)) (ℓ : V → ℕ)
    (hβ : 0 < β) (hdown : InvDown G β ℓ) {v : V} (hdeg : G.degree v ≤ Δ)
    (hl : 5 ≤ ℓ v) (w : V) :
    let hne : (subpalette G χ ℓ v).Nonempty :=
      subpalette_nonempty χ ℓ (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le hdeg)
    let μ := Cslib.Probability.PMF.uniformOfFinset (subpalette G χ ℓ v) hne
    (μ.toOuterMeasure {c | χ w = c}).toReal * ((β ^ (ℓ v) : ℕ) : ℝ) ≤
      2 * (β : ℝ) ^ 5 := by
  intro hne μ
  have hprob := recolorLog_conflictProb_le χ ℓ hdeg w
  have hdn : ((β ^ (ℓ v - 5) : ℕ) : ℝ) ≤ ((downNeighbors G ℓ v).card : ℝ) := by
    exact_mod_cast (invDown_iff.mp hdown) v (by omega)
  have hβ_pos : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr hβ
  have hpow_nat : β ^ (ℓ v) = β ^ (ℓ v - 5) * β ^ 5 := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  have hpow_r :
      ((β ^ (ℓ v) : ℕ) : ℝ) = ((β ^ (ℓ v - 5) : ℕ) : ℝ) * (β : ℝ) ^ 5 := by
    exact_mod_cast hpow_nat
  have hden_pos : (0 : ℝ) < ((downNeighbors G ℓ v).card : ℝ) + 2 := by positivity
  calc
    (μ.toOuterMeasure {c | χ w = c}).toReal * ((β ^ (ℓ v) : ℕ) : ℝ)
        ≤ (2 / (((downNeighbors G ℓ v).card : ℝ) + 2)) * ((β ^ (ℓ v) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg _)
    _ = 2 * (((β ^ (ℓ v - 5) : ℕ) : ℝ) / (((downNeighbors G ℓ v).card : ℝ) + 2)) *
          (β : ℝ) ^ 5 := by
      rw [hpow_r]
      ring
    _ ≤ 2 * 1 * (β : ℝ) ^ 5 := by
      have hfrac :
          ((β ^ (ℓ v - 5) : ℕ) : ℝ) / (((downNeighbors G ℓ v).card : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hden_pos]
        linarith
      have hβ5_nonneg : (0 : ℝ) ≤ (β : ℝ) ^ 5 := by positivity
      nlinarith
    _ = 2 * (β : ℝ) ^ 5 := by ring

end RecolorLogAndProbability

section Witness

/-- Non-vacuity witness instantiating `updateLevels_spec` on `K₄` with `β = 2`, `L = 6`. -/
theorem witness_logDynamicColoring :
    let G : SimpleGraph (Fin 4) := ⊤
    let ℓ₀ : Fin 4 → ℕ := fun _ ↦ 4
    have hdeg : ∀ v : Fin 4, G.degree v ≤ 2 ^ 6 := fun v ↦ by fin_cases v <;> decide
    let ℓ' := updateLevels G (β := 2) (L := 6) (by omega) hdeg ℓ₀
      (levelRange_const_four (by omega))
    LevelRange 6 ℓ' ∧ InvDown G 2 ℓ' ∧ InvUp G 2 ℓ' :=
  updateLevels_spec (⊤ : SimpleGraph (Fin 4)) (β := 2) (L := 6) (by omega)
    (fun v ↦ by fin_cases v <;> decide) (fun _ ↦ 4) (levelRange_const_four (by omega))

end Witness

end Papers.arxiv_2601_07566

end
