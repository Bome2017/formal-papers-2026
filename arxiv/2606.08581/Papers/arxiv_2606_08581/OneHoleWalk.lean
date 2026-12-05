module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Eric Shellef, "The Pile
   Process on a Cycle", arXiv:2606.08581, https://arxiv.org/abs/2606.08581v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_08581/README.md.
-/

public import Papers.arxiv_2606_08581.Potential
public import Papers.arxiv_2606_08581.LowerBound

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Hole Birth-Death Lyapunov Bound

Formalizes the single-hole (`M_0(η) = 1`) nearest-neighbor birth-death Lyapunov estimate from the
proof of Theorem `\label{thm:upper}` (`Pile2.tex`, lines 487–490):

* `oneHoleLyapunov`: the quadratic distance Lyapunov function `h(d) = 4 d (n - d)` on valid
  single-hole configurations (`IsValidPileState n η` with `holeCount η = 1`), where
  `d = dist_{C_n}(u, v)` is the cycle distance between the unique hole `u` (`η u = 0`) and the
  unique height-`2` vertex `v` (`η v = 2`), vanishing elsewhere.
* `oneHoleLyapunov_nonneg` and `oneHoleLyapunov_le_sq`: `0 ≤ oneHoleLyapunov n η ≤ n ^ 2`.
* `oneHole_expected_step_le` and `oneHole_lintegral_step_le`: exact single-step transition analysis
  for `n = 2`, adjacent `(u, v)` (`d = 1`, `n = 3` and `n ≥ 4`), and separated `(u, v)` (`d ≥ 2`),
  establishing `1 + 𝔼[oneHoleLyapunov n η' | η] ≤ oneHoleLyapunov n η` whenever `M_0(η) = 1`, which
  yields the `O(n^2)` expected stabilization bound from the single-hole regime under standard Lean
  axioms.

## Main declarations

* `Papers.arxiv_2606_08581.oneHoleLyapunov`: single-hole quadratic cycle-distance Lyapunov
  function `4 d (n - d)`.
* `Papers.arxiv_2606_08581.oneHoleLyapunov_def`,
  `Papers.arxiv_2606_08581.oneHoleLyapunov_eq_of_unique`,
  `Papers.arxiv_2606_08581.oneHoleLyapunov_eq_zero_of_holeCount_ne_one`,
  `Papers.arxiv_2606_08581.oneHoleLyapunov_nonneg`,
  `Papers.arxiv_2606_08581.oneHoleLyapunov_le_sq`: evaluation and bounds on `oneHoleLyapunov`.
* `Papers.arxiv_2606_08581.oneHole_expected_step_le`,
  `Papers.arxiv_2606_08581.oneHole_lintegral_step_le`: one-step supermartingale drift
  inequalities `1 + 𝔼[Φ(η') | η] ≤ Φ(η)` on valid single-hole states.

## Source correspondence

* `\label{thm:upper}` (`Pile2.tex`, lines 487–490): single-hole
  regime `M_0(σ) = 1` where the unique hole and unique height-`2` vertex evolve as a
  nearest-neighbor birth-death chain on `C_n` absorbed upon meeting (`M_0 = 0`), with expected
  absorption time bounded by `4 d (n - d) ≤ n^2 = O(n^2)`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_08581

section CycleDistance

private lemma fin_sub_val_cases {n : ℕ} (a b : Fin n) :
    (b.val ≤ a.val ∧ (a - b).val = a.val - b.val) ∨
      (a.val < b.val ∧ (a - b).val = n + a.val - b.val) := by
  rcases le_or_gt b.val a.val with h | h
  · exact Or.inl ⟨h, Fin.sub_val_of_le h⟩
  · exact Or.inr ⟨h, Fin.coe_sub_iff_lt.mpr h⟩

private lemma fin_sub_self_val {n : ℕ} (a : Fin n) : (a - a).val = 0 := by
  rcases fin_sub_val_cases a a with ⟨_, h⟩ | ⟨h, _⟩ <;> omega

private lemma fin_sub_val_add_symm {n : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    (y - x).val + (x - y).val = n := by
  have hx := x.isLt
  have hy := y.isLt
  have hne : x.val ≠ y.val := Fin.val_ne_of_ne hxy
  rcases fin_sub_val_cases y x with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    rcases fin_sub_val_cases x y with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega

private lemma cycleGraph_adj_iff_add_three (m : ℕ) (x y : Fin (m + 3)) :
    (SimpleGraph.cycleGraph (m + 3)).Adj x y ↔ y = x + 1 ∨ y = x - 1 := by
  have h1 : (1 : Fin (m + 3)).val = 1 :=
    (Fin.val_one' (m + 3)).trans (Nat.mod_eq_of_lt (by omega))
  rw [SimpleGraph.cycleGraph_adj']
  constructor
  · rintro (hxy | hyx)
    · right
      have hsub : x - y = 1 := Fin.ext (hxy.trans h1.symm)
      calc y = x - (x - y) := (sub_sub_self x y).symm
        _ = x - 1 := by rw [hsub]
    · left
      have hsub : y - x = 1 := Fin.ext (hyx.trans h1.symm)
      calc y = x + (y - x) := (add_sub_cancel x y).symm
        _ = x + 1 := by rw [hsub]
  · rintro (rfl | rfl)
    · right
      rw [add_sub_cancel_left]
      exact h1
    · left
      rw [sub_sub_cancel]
      exact h1

private lemma add_one_ne_sub_one_add_three (m : ℕ) (x : Fin (m + 3)) :
    x + 1 ≠ x - 1 := by
  intro h
  have h2 : (2 : Fin (m + 3)) = 0 := by
    calc (2 : Fin (m + 3)) = (x + 1) - (x - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have hval : (2 : Fin (m + 3)).val = 2 := Fin.val_two
  rw [h2, Fin.val_zero] at hval
  omega

private def cycleRotIso {m : ℕ} (o : Fin (m + 1)) :
    SimpleGraph.cycleGraph (m + 1) ≃g SimpleGraph.cycleGraph (m + 1) where
  toEquiv := Equiv.addRight o
  map_rel_iff' {u v} := by
    change (SimpleGraph.cycleGraph (m + 1)).Adj (u + o) (v + o) ↔
      (SimpleGraph.cycleGraph (m + 1)).Adj u v
    simp only [SimpleGraph.cycleGraph_adj', add_sub_add_right_eq_sub]

private def cycleNegIso (m : ℕ) :
    SimpleGraph.cycleGraph (m + 1) ≃g SimpleGraph.cycleGraph (m + 1) where
  toEquiv := Equiv.neg (Fin (m + 1))
  map_rel_iff' {u v} := by
    change (SimpleGraph.cycleGraph (m + 1)).Adj (-u) (-v) ↔
      (SimpleGraph.cycleGraph (m + 1)).Adj u v
    have h1 : -v - -u = u - v := by abel
    have h2 : -u - -v = v - u := by abel
    simp only [SimpleGraph.cycleGraph_adj', h1, h2, or_comm]

private theorem cycleGraph_dist_zero_le (m k : ℕ) (hk : k < m + 3) :
    (SimpleGraph.cycleGraph (m + 3)).dist 0 ⟨k, hk⟩ ≤ k := by
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin (m + 3)) = 0 := rfl
    rw [h0, SimpleGraph.dist_self]
  | succ k ih =>
    have hk' : k < m + 3 := by omega
    let a : Fin (m + 3) := ⟨k, hk'⟩
    let b : Fin (m + 3) := ⟨k + 1, hk⟩
    have hba : b = a + 1 := by
      apply Fin.ext
      have h1 : (1 : Fin (m + 3)).val = 1 :=
        (Fin.val_one' (m + 3)).trans (Nat.mod_eq_of_lt (by omega))
      change k + 1 = (k + (1 : Fin (m + 3)).val) % (m + 3)
      rw [h1]
      exact (Nat.mod_eq_of_lt hk).symm
    have hadj : (SimpleGraph.cycleGraph (m + 3)).Adj a b :=
      (cycleGraph_adj_iff_add_three m a b).mpr (Or.inl hba)
    have h1 : (SimpleGraph.cycleGraph (m + 3)).dist a b = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    calc (SimpleGraph.cycleGraph (m + 3)).dist 0 b
        ≤ (SimpleGraph.cycleGraph (m + 3)).dist 0 a +
            (SimpleGraph.cycleGraph (m + 3)).dist a b :=
          hadj.reachable.dist_triangle_right 0
      _ ≤ k + 1 := by rw [h1]; exact Nat.add_le_add_right (ih hk') 1

private theorem cycleGraph_dist_zero_eq (m : ℕ) (w : Fin (m + 3)) :
    (SimpleGraph.cycleGraph (m + 3)).dist 0 w = min w.val (m + 3 - w.val) := by
  apply le_antisymm
  · apply le_min
    · exact cycleGraph_dist_zero_le m w.val w.isLt
    · by_cases hw0 : w = 0
      · subst hw0
        simp
      · have hw_pos : 0 < w.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw0)
        have hk_lt : m + 3 - w.val < m + 3 := by omega
        let u : Fin (m + 3) := ⟨m + 3 - w.val, hk_lt⟩
        have huw : u + w = 0 := by
          apply Fin.ext
          change (m + 3 - w.val + w.val) % (m + 3) = 0
          have hsum : m + 3 - w.val + w.val = m + 3 := by omega
          rw [hsum, Nat.mod_self]
        have hw_neg : w = -u := eq_neg_of_add_eq_zero_right huw
        have hneg_dist :
            (SimpleGraph.cycleGraph (m + 3)).dist 0 (-u) =
              (SimpleGraph.cycleGraph (m + 3)).dist 0 u := by
          simpa [cycleNegIso] using (cycleNegIso (m + 2)).dist_eq 0 u
        calc (SimpleGraph.cycleGraph (m + 3)).dist 0 w
            = (SimpleGraph.cycleGraph (m + 3)).dist 0 (-u) := by rw [hw_neg]
          _ = (SimpleGraph.cycleGraph (m + 3)).dist 0 u := hneg_dist
          _ ≤ m + 3 - w.val := cycleGraph_dist_zero_le m (m + 3 - w.val) hk_lt
  · let f : Fin (m + 3) → ℕ := fun x ↦ min x.val (m + 3 - x.val)
    have hstep_one : ∀ {a b : Fin (m + 3)}, (a - b).val = 1 →
        f a ≤ f b + 1 ∧ f b ≤ f a + 1 := by
      intro a b hab
      rw [Fin.val_sub] at hab
      have hlt : m + 3 - b.val + a.val < 2 * (m + 3) := by omega
      dsimp only [f]
      by_cases hge : m + 3 ≤ m + 3 - b.val + a.val
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hab
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hab
        omega
    have hadj_lip : ∀ {x y : Fin (m + 3)}, (SimpleGraph.cycleGraph (m + 3)).Adj x y →
        f y ≤ f x + 1 := by
      intro x y hadj
      rcases SimpleGraph.cycleGraph_adj'.mp hadj with h1 | h2
      · exact (hstep_one h1).2
      · exact (hstep_one h2).1
    have hwalk : ∀ {x y : Fin (m + 3)} (p : (SimpleGraph.cycleGraph (m + 3)).Walk x y),
        f y ≤ f x + p.length := by
      intro x y p
      induction p with
      | nil => simp
      | @cons a b c hadj p' ih =>
        have hstep := hadj_lip hadj
        simp only [SimpleGraph.Walk.length_cons]
        omega
    have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected :=
      SimpleGraph.connected_cycleGraph_add_one (n := m + 2)
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 0 w
    have h0 : f 0 = 0 := by simp [f]
    have hfw := hwalk p
    dsimp only [f] at hfw h0
    omega

private theorem cycleGraph_dist_eq (n : ℕ) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).dist u v = min (v - u).val (n - (v - u).val) := by
  rcases n with _ | _ | _ | m
  · exact Fin.elim0 u
  · have huv : u = v := Fin.ext (by omega)
    subst huv
    rw [SimpleGraph.dist_self, fin_sub_self_val]
    simp
  · by_cases huv : u = v
    · subst huv
      rw [SimpleGraph.dist_self, fin_sub_self_val]
      simp
    · have hadj : (SimpleGraph.cycleGraph 2).Adj u v := by
        rw [SimpleGraph.cycleGraph_two_eq_top]
        exact huv
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      fin_cases u <;> fin_cases v <;> simp_all
  · have hrot :
        (SimpleGraph.cycleGraph (m + 3)).dist u v =
          (SimpleGraph.cycleGraph (m + 3)).dist 0 (v - u) := by
      have h := (cycleRotIso (-u)).dist_eq u v
      have hu0 : u + -u = 0 := add_neg_cancel u
      have hv0 : v + -u = v - u := (sub_eq_add_neg v u).symm
      simpa [cycleRotIso, hu0, hv0] using h.symm
    rw [hrot, cycleGraph_dist_zero_eq m (v - u)]

private lemma two_mul_cycleGraph_dist_le (n : ℕ) (u v : Fin n) :
    2 * (SimpleGraph.cycleGraph n).dist u v ≤ n := by
  rw [cycleGraph_dist_eq]
  have h1 : (v - u).val < n := (v - u).isLt
  omega

end CycleDistance

section OneHoleLyapunov

/-- Single-hole quadratic cycle-distance Lyapunov function `4 d (n - d)` on valid single-hole
states (`IsValidPileState n η` with `holeCount η = 1`), where `d = dist_{C_n}(u, v)` is the
cycle distance between the unique hole `u` (`η u = 0`) and unique height-`2` vertex `v`
(`η v = 2`), and `0` otherwise. -/
@[expose] noncomputable def oneHoleLyapunov (n : ℕ) (η : Fin n → ℕ) : ℝ :=
  @dite ℝ (IsValidPileState n η ∧ holeCount η = 1) (Classical.propDecidable _)
    (fun _ ↦
      let holes := Finset.univ.filter fun u : Fin n ↦ η u = 0
      let twos := Finset.univ.filter fun v : Fin n ↦ η v = 2
      if hu : holes.Nonempty then
        if hv : twos.Nonempty then
          let d := (SimpleGraph.cycleGraph n).dist hu.choose hv.choose
          4 * (d : ℝ) * ((n : ℝ) - (d : ℝ))
        else 0
      else 0)
    (fun _ ↦ 0)

/-- Definitional unfolding of `oneHoleLyapunov`. -/
theorem oneHoleLyapunov_def (n : ℕ) (η : Fin n → ℕ) :
    oneHoleLyapunov n η =
      @dite ℝ (IsValidPileState n η ∧ holeCount η = 1) (Classical.propDecidable _)
        (fun _ ↦
          let holes := Finset.univ.filter fun u : Fin n ↦ η u = 0
          let twos := Finset.univ.filter fun v : Fin n ↦ η v = 2
          if hu : holes.Nonempty then
            if hv : twos.Nonempty then
              let d := (SimpleGraph.cycleGraph n).dist hu.choose hv.choose
              4 * (d : ℝ) * ((n : ℝ) - (d : ℝ))
            else 0
          else 0)
        (fun _ ↦ 0) :=
  rfl

/-- Exact formula `oneHoleLyapunov n η = 4 d (n - d)` when `u ≠ v` are the unique height-`0` and
height-`2` vertices and all other vertices have height `1`. -/
theorem oneHoleLyapunov_eq_of_unique {n : ℕ} {η : Fin n → ℕ} {u v : Fin n}
    (huv : u ≠ v) (hu : η u = 0) (hv : η v = 2)
    (hrest : ∀ z : Fin n, z ≠ u → z ≠ v → η z = 1) :
    oneHoleLyapunov n η =
      4 * (((SimpleGraph.cycleGraph n).dist u v : ℕ) : ℝ) *
        ((n : ℝ) - (((SimpleGraph.cycleGraph n).dist u v : ℕ) : ℝ)) := by
  have hn2 : 2 ≤ n := by
    have hcard : ({u, v} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    rw [Finset.card_pair huv, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hmass : totalParticles η = n := by
    rw [totalParticles_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ _ hv_mem, hu, hv]
    have hrest_sum : ∑ z ∈ (Finset.univ.erase u).erase v, η z = n - 2 := by
      have hcongr : ∑ z ∈ (Finset.univ.erase u).erase v, η z =
          ∑ _z ∈ (Finset.univ.erase u).erase v, 1 := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
        have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
        exact hrest z hzu hzv
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hv_mem,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      omega
    rw [hrest_sum]
    omega
  have hvalid : IsValidPileState n η := by
    rw [isValidPileState_def]
    refine ⟨hmass, fun x y hxy hmin ↦ ?_⟩
    exfalso
    have hxv : x = v := by
      by_contra hxv
      by_cases hxu : x = u
      · rw [hxu, hu] at hmin; omega
      · rw [hrest x hxu hxv] at hmin; omega
    have hyv : y = v := by
      by_contra hyv
      by_cases hyu : y = u
      · rw [hyu, hu] at hmin; omega
      · rw [hrest y hyu hyv] at hmin; omega
    exact hxy (hxv.trans hyv.symm)
  have hholes_eq : (Finset.univ.filter fun z : Fin n ↦ η z = 0) = {u} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hz0 ↦ ?_, fun hzu ↦ hzu ▸ hu⟩
    by_contra hzu
    by_cases hzv : z = v
    · rw [hzv, hv] at hz0; omega
    · rw [hrest z hzu hzv] at hz0; omega
  have htwos_eq : (Finset.univ.filter fun z : Fin n ↦ η z = 2) = {v} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hz2 ↦ ?_, fun hzv ↦ hzv ▸ hv⟩
    by_contra hzv
    by_cases hzu : z = u
    · rw [hzu, hu] at hz2; omega
    · rw [hrest z hzu hzv] at hz2; omega
  have hhole1 : holeCount η = 1 := by
    rw [holeCount_def, hholes_eq, Finset.card_singleton]
  have hcond : IsValidPileState n η ∧ holeCount η = 1 := ⟨hvalid, hhole1⟩
  have hu_ne : (Finset.univ.filter fun z : Fin n ↦ η z = 0).Nonempty := by
    rw [hholes_eq]; exact Finset.singleton_nonempty u
  have hv_ne : (Finset.univ.filter fun z : Fin n ↦ η z = 2).Nonempty := by
    rw [htwos_eq]; exact Finset.singleton_nonempty v
  have hu_ch : hu_ne.choose = u := Finset.mem_singleton.mp (hholes_eq ▸ hu_ne.choose_spec)
  have hv_ch : hv_ne.choose = v := Finset.mem_singleton.mp (htwos_eq ▸ hv_ne.choose_spec)
  rw [oneHoleLyapunov_def]
  simp only [dite_eq_left hcond, dite_eq_left hu_ne, dite_eq_left hv_ne, hu_ch, hv_ch]

/-- `oneHoleLyapunov n η = 0` whenever `holeCount η ≠ 1`. -/
theorem oneHoleLyapunov_eq_zero_of_holeCount_ne_one {n : ℕ} {η : Fin n → ℕ}
    (hhole : holeCount η ≠ 1) :
    oneHoleLyapunov n η = 0 := by
  rw [oneHoleLyapunov_def]
  exact dite_eq_right (fun h ↦ False.elim (hhole h.2))

/-- `0 ≤ oneHoleLyapunov n η` for all `n` and `η`. -/
theorem oneHoleLyapunov_nonneg (n : ℕ) (η : Fin n → ℕ) :
    0 ≤ oneHoleLyapunov n η := by
  rw [oneHoleLyapunov_def]
  split_ifs with hcond
  · dsimp only
    split_ifs with hu hv
    · set d := (SimpleGraph.cycleGraph n).dist hu.choose hv.choose
      have hd_le : d ≤ n := by
        have h2 := two_mul_cycleGraph_dist_le n hu.choose hv.choose
        omega
      have hd_real : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hd_le
      have hsub_nn : 0 ≤ (n : ℝ) - (d : ℝ) := sub_nonneg.mpr hd_real
      positivity
    · exact le_rfl
    · exact le_rfl
  · exact le_rfl

/-- Global upper bound `oneHoleLyapunov n η ≤ n ^ 2`. -/
theorem oneHoleLyapunov_le_sq (n : ℕ) (η : Fin n → ℕ) :
    oneHoleLyapunov n η ≤ (n : ℝ) ^ 2 := by
  rw [oneHoleLyapunov_def]
  split_ifs with hcond
  · dsimp only
    split_ifs with hu hv
    · set d := (SimpleGraph.cycleGraph n).dist hu.choose hv.choose
      have hsq : 0 ≤ ((n : ℝ) - 2 * (d : ℝ)) ^ 2 := sq_nonneg _
      linarith
    · positivity
    · positivity
  · positivity

end OneHoleLyapunov

section FiniteKernelIntegral

private lemma integrableOn_finset_of_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (S : Finset α) (f : α → ℝ) :
    IntegrableOn f (S : Set α) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    exact IntegrableOn.union integrableOn_singleton ih

private lemma setIntegral_finset_eq_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (S : Finset α) (f : α → ℝ) :
    ∫ a in (S : Set α), f a ∂μ = ∑ a ∈ S, μ.real {a} * f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hdisj : Disjoint ({x} : Set α) (s : Set α) :=
      Set.disjoint_singleton_left.mpr (Finset.mem_coe.not.mpr hx)
    rw [Finset.coe_insert, Set.insert_eq,
      setIntegral_union hdisj s.measurableSet integrableOn_singleton
        (integrableOn_finset_of_finite μ s f),
      Finset.sum_insert hx, ih, integral_singleton, smul_eq_mul]

private lemma integrable_of_pmf_finite_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (S : Finset α) (hsupp : ∀ a ∉ S, p a = 0)
    (f : α → ℝ) :
    Integrable f p.toMeasure := by
  have hzero : p.toMeasure (S : Set α)ᶜ = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ (S.measurableSet.compl), Set.disjoint_left]
    intro a ha hmem
    rw [PMF.mem_support_iff] at ha
    exact ha (hsupp a (Finset.mem_coe.not.mp hmem))
  have hae : (S : Set α) =ᵐ[p.toMeasure] Set.univ := ae_eq_univ.mpr hzero
  rw [← integrableOn_univ]
  exact (integrableOn_congr_set_ae hae).mp (integrableOn_finset_of_finite p.toMeasure S f)

private lemma integral_pmf_toMeasure_of_finite_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (S : Finset α) (hsupp : ∀ a ∉ S, p a = 0)
    (f : α → ℝ) :
    ∫ a, f a ∂p.toMeasure = ∑ a ∈ S, (p a).toReal * f a := by
  have hzero : p.toMeasure (S : Set α)ᶜ = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ (S.measurableSet.compl), Set.disjoint_left]
    intro a ha hmem
    rw [PMF.mem_support_iff] at ha
    exact ha (hsupp a (Finset.mem_coe.not.mp hmem))
  have hae : (S : Set α) =ᵐ[p.toMeasure] Set.univ := ae_eq_univ.mpr hzero
  rw [← setIntegral_univ, ← setIntegral_congr_set hae, setIntegral_finset_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

private theorem integrable_cyclePileKernel (n : ℕ) (η : Fin n → ℕ)
    (f : (Fin n → ℕ) → ℝ) :
    Integrable f (cyclePileKernel n η) := by
  let Gc := SimpleGraph.cycleGraph n
  let S : Finset (Fin n → ℕ) := (pileStepWeight_support_finite Gc η).toFinset
  have hsupp : ∀ η' ∉ S, pilePMF Gc η η' = 0 := by
    intro η' hnot
    have hw : pileStepWeight Gc η η' = 0 := by
      by_contra hne
      exact hnot ((pileStepWeight_support_finite Gc η).mem_toFinset.mpr hne)
    simp [pilePMF_apply, hw]
  rw [cyclePileKernel_def, pileKernel_def, Kernel.ofPMF_apply]
  exact integrable_of_pmf_finite_support (pilePMF Gc η) S hsupp f

private theorem integral_cyclePileKernel_eq (n : ℕ) (η : Fin n → ℕ)
    (f : (Fin n → ℕ) → ℝ) :
    ∫ η', f η' ∂(cyclePileKernel n η) =
      if (freeVertices (SimpleGraph.cycleGraph n) η).Nonempty then
        (1 / (freeMass (SimpleGraph.cycleGraph n) η : ℝ)) *
          ∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
            ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x,
              ((η x : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η x).card : ℝ)) *
                f (stepConfig η x y)
      else f η := by
  let Gc := SimpleGraph.cycleGraph n
  let S : Finset (Fin n → ℕ) := (pileStepWeight_support_finite Gc η).toFinset
  have hsupp : ∀ η' ∉ S, pilePMF Gc η η' = 0 := by
    intro η' hnot
    have hw : pileStepWeight Gc η η' = 0 := by
      by_contra hne
      exact hnot ((pileStepWeight_support_finite Gc η).mem_toFinset.mpr hne)
    simp [pilePMF_apply, hw]
  rw [cyclePileKernel_def, pileKernel_def, Kernel.ofPMF_apply,
    integral_pmf_toMeasure_of_finite_support (pilePMF Gc η) S hsupp f]
  by_cases hne : (freeVertices Gc η).Nonempty
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hne)]
    have hterm_eq : ∀ η' ∈ S,
        (pilePMF Gc η η').toReal * f η' =
          (1 / (freeMass Gc η : ℝ)) *
            ∑ x ∈ freeVertices Gc η, ∑ y ∈ minNeighbors Gc η x,
              if stepConfig η x y = η' then
                ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * f (stepConfig η x y)
              else 0 := by
      intro η' _
      rw [pilePMF_apply, ENNReal.coe_toReal, NNReal.coe_div,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hne), NNReal.coe_natCast,
        pileStepWeight_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hne),
        NNReal.coe_sum, div_eq_inv_mul, one_div,
        mul_comm ((freeMass Gc η : ℝ)⁻¹), mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [NNReal.coe_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hstep
      · subst hstep
        simp only [NNReal.coe_div, NNReal.coe_natCast]
        ring
      · simp
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg ((1 / (freeMass Gc η : ℝ)) * ·) (Finset.sum_congr rfl fun x hx ↦ ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hmemS : stepConfig η x y ∈ S := by
      rw [Set.Finite.mem_toFinset, Function.mem_support, pileStepWeight_def,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hne)]
      intro hzero
      have hx_zero :
          (∑ y' ∈ minNeighbors Gc η x,
            if stepConfig η x y' = stepConfig η x y then
              (η x : ℝ≥0) / ((minNeighbors Gc η x).card : ℝ≥0)
            else 0) = 0 :=
        Finset.sum_eq_zero_iff.mp hzero x hx
      have hy_zero := Finset.sum_eq_zero_iff.mp hx_zero y hy
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at hy_zero
      have hxpos : (η x : ℝ≥0) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pos_of_mem_freeVertices Gc hx).ne'
      have hcard : ((minNeighbors Gc η x).card : ℝ≥0) ≠ 0 :=
        Nat.cast_ne_zero.mpr (minNeighbors_nonempty_of_mem_freeVertices Gc hx).card_pos.ne'
      exact div_ne_zero hxpos hcard hy_zero
    rw [Finset.sum_eq_single (stepConfig η x y)]
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    · intro η' _ hne'
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne' h.symm)
    · intro hnot
      exact False.elim (hnot hmemS)
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
    have hmem_eta : η ∈ S := by
      rw [Set.Finite.mem_toFinset, Function.mem_support, pileStepWeight_def,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
      simp
    rw [Finset.sum_eq_single η]
    · rw [pilePMF_eq_pure_of_not_nonempty Gc hne, PMF.pure_apply_self]
      simp
    · intro η' _ hne'
      rw [pilePMF_eq_pure_of_not_nonempty Gc hne, PMF.pure_apply]
      simp [hne']
    · intro hnot
      exact False.elim (hnot hmem_eta)

end FiniteKernelIntegral

section DriftEstimate

private theorem oneHole_expected_step_le_two {η : Fin 2 → ℕ} {u v : Fin 2}
    (huv : u ≠ v) (hu0 : η u = 0) (hv2 : η v = 2)
    (hrest : ∀ z : Fin 2, z ≠ u → z ≠ v → η z = 1) :
    1 + ∫ η', oneHoleLyapunov 2 η' ∂(cyclePileKernel 2 η) ≤ oneHoleLyapunov 2 η := by
  let Gc := SimpleGraph.cycleGraph 2
  have huniv2 : ∀ z : Fin 2, z = u ∨ z = v := by
    intro z
    fin_cases u <;> fin_cases v <;> fin_cases z <;> simp_all
  have hadj_vu : Gc.Adj v u := by
    dsimp only [Gc]
    rw [SimpleGraph.cycleGraph_two_eq_top]
    exact huv.symm
  have hfv : freeVertices Gc η = {v} := by
    ext z
    rw [mem_freeVertices, Finset.mem_singleton]
    refine ⟨fun ⟨w, hzw, hwlt⟩ ↦ ?_, fun hzv ↦ hzv ▸ ⟨u, hadj_vu, by omega⟩⟩
    rcases huniv2 z with rfl | rfl
    · omega
    · rfl
  have hmn : minNeighbors Gc η v = {u} := by
    ext y
    rw [mem_minNeighbors, Finset.mem_singleton]
    refine ⟨fun ⟨hvy, _⟩ ↦ ?_, fun hyu ↦ ?_⟩
    · rcases huniv2 y with rfl | rfl
      · rfl
      · exact False.elim (Gc.ne_of_adj hvy rfl)
    · subst hyu
      refine ⟨hadj_vu, fun z hvz ↦ ?_⟩
      rcases huniv2 z with rfl | rfl
      · exact le_rfl
      · exact False.elim (Gc.ne_of_adj hvz rfl)
  have hstep : stepConfig η v u = uniformOne 2 := by
    ext z
    rw [uniformOne_def]
    rcases huniv2 z with rfl | rfl
    · rw [stepConfig_apply_right_of_ne huv.symm, hu0]
    · rw [stepConfig_apply_left huv.symm, hv2]
  have hlyap_step : oneHoleLyapunov 2 (stepConfig η v u) = 0 := by
    rw [hstep]
    refine oneHoleLyapunov_eq_zero_of_holeCount_ne_one ?_
    have hmass2 : totalParticles (uniformOne 2) = 2 := by
      simp [totalParticles_def, uniformOne_def]
    rw [(holeCount_eq_zero_iff hmass2).mpr rfl]
    norm_num
  have hne : (freeVertices Gc η).Nonempty := by rw [hfv]; exact Finset.singleton_nonempty v
  rw [integral_cyclePileKernel_eq, ite_eq_left_iff.mpr fun h ↦ False.elim (h hne),
    hfv, Finset.sum_singleton, hmn, Finset.sum_singleton, hlyap_step, mul_zero, mul_zero]
  rw [oneHoleLyapunov_eq_of_unique huv hu0 hv2 hrest]
  have hdist : Gc.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_vu.symm
  rw [hdist]
  norm_num

private lemma quad_step_identity (n d : ℕ) (hd : 1 ≤ d) :
    (1 / 2 : ℝ) *
        (4 * ((d + 1 : ℕ) : ℝ) * ((n : ℝ) - ((d + 1 : ℕ) : ℝ)) +
          4 * ((d - 1 : ℕ) : ℝ) * ((n : ℝ) - ((d - 1 : ℕ) : ℝ))) =
      4 * (d : ℝ) * ((n : ℝ) - (d : ℝ)) - 4 := by
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [Nat.cast_add_one, hd_sub]
  ring

private lemma quad_mid_odd_identity (d : ℕ) (hd : 1 ≤ d) :
    (1 / 2 : ℝ) *
        (4 * (d : ℝ) * (((2 * d + 1 : ℕ) : ℝ) - (d : ℝ)) +
          4 * ((d - 1 : ℕ) : ℝ) * (((2 * d + 1 : ℕ) : ℝ) - ((d - 1 : ℕ) : ℝ))) =
      4 * (d : ℝ) * (((2 * d + 1 : ℕ) : ℝ) - (d : ℝ)) - 4 := by
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [hd_sub, Nat.cast_add_one, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma quad_mid_even_identity (d : ℕ) (hd : 1 ≤ d) :
    (1 / 2 : ℝ) *
        (4 * ((d - 1 : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) - ((d - 1 : ℕ) : ℝ)) +
          4 * ((d - 1 : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) - ((d - 1 : ℕ) : ℝ))) =
      4 * (d : ℝ) * (((2 * d : ℕ) : ℝ) - (d : ℝ)) - 4 := by
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [hd_sub, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem oneHole_expected_step_le_adj {m : ℕ} {η : Fin (m + 3) → ℕ} {u v : Fin (m + 3)}
    (huv : u ≠ v) (hu0 : η u = 0) (hv2 : η v = 2)
    (hrest : ∀ z : Fin (m + 3), z ≠ u → z ≠ v → η z = 1)
    (hadj_uv : (SimpleGraph.cycleGraph (m + 3)).Adj u v) :
    1 + ∫ η', oneHoleLyapunov (m + 3) η' ∂(cyclePileKernel (m + 3) η) ≤
      oneHoleLyapunov (m + 3) η := by
  let Gc := SimpleGraph.cycleGraph (m + 3)
  have hu_ne_add : u ≠ u + 1 :=
    Gc.ne_of_adj ((cycleGraph_adj_iff_add_three m u (u + 1)).mpr (Or.inl rfl))
  have hu_ne_sub : u ≠ u - 1 :=
    Gc.ne_of_adj ((cycleGraph_adj_iff_add_three m u (u - 1)).mpr (Or.inr rfl))
  have hadd_ne_sub : u + 1 ≠ u - 1 := add_one_ne_sub_one_add_three m u
  have hv_cases : v = u + 1 ∨ v = u - 1 :=
    (cycleGraph_adj_iff_add_three m u v).mp hadj_uv
  let w : Fin (m + 3) := if v = u + 1 then u - 1 else u + 1
  have hwu : w ≠ u := by
    dsimp only [w]; split_ifs
    · exact hu_ne_sub.symm
    · exact hu_ne_add.symm
  have hwv : w ≠ v := by
    dsimp only [w]
    rcases hv_cases with rfl | rfl
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
      exact hadd_ne_sub.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadd_ne_sub h.symm)]
      exact hadd_ne_sub
  have hw_adj : Gc.Adj u w := by
    dsimp only [w]; split_ifs
    · exact (cycleGraph_adj_iff_add_three m u (u - 1)).mpr (Or.inr rfl)
    · exact (cycleGraph_adj_iff_add_three m u (u + 1)).mpr (Or.inl rfl)
  have hw1 : η w = 1 := hrest w hwu hwv
  have hnbr_u : ∀ z : Fin (m + 3), Gc.Adj u z → z = v ∨ z = w := by
    intro z hzu
    dsimp only [w]
    rcases hv_cases with rfl | rfl
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
      exact (cycleGraph_adj_iff_add_three m u z).mp hzu
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadd_ne_sub h.symm)]
      exact ((cycleGraph_adj_iff_add_three m u z).mp hzu).symm
  have hfv : freeVertices Gc η = {v, w} := by
    ext z
    rw [mem_freeVertices, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨y, hzy, hylt⟩ ↦ ?_, ?_⟩
    · by_cases hzu : z = u
      · rw [hzu, hu0] at hylt; omega
      · by_cases hzv : z = v
        · exact Or.inl hzv
        · rw [hrest z hzu hzv] at hylt
          have hy0 : η y = 0 := by omega
          have hyu : y = u := by
            by_contra hyu
            by_cases hyv : y = v
            · rw [hyv, hv2] at hy0; omega
            · rw [hrest y hyu hyv] at hy0; omega
          rw [hyu] at hzy
          rcases hnbr_u z hzy.symm with h1 | h2
          · exact Or.inl h1
          · exact Or.inr h2
    · rintro (rfl | rfl)
      · exact ⟨u, hadj_uv.symm, by omega⟩
      · exact ⟨u, hw_adj.symm, by omega⟩
  have hmass_free : freeMass Gc η = 3 := by
    rw [freeMass_def, hfv, Finset.sum_pair hwv.symm, hv2, hw1]
  have hmn_v : minNeighbors Gc η v = {u} := by
    ext y
    rw [mem_minNeighbors, Finset.mem_singleton]
    refine ⟨fun ⟨hvy, hmin⟩ ↦ ?_, fun hyu ↦ by rw [hyu]; exact ⟨hadj_uv.symm, fun z _ ↦ by omega⟩⟩
    by_contra hyu
    have hy_pos : 1 ≤ η y := by
      by_cases hyv : y = v
      · exact False.elim (Gc.ne_of_adj hvy hyv.symm)
      · rw [hrest y hyu hyv]
    have := hmin u hadj_uv.symm
    omega
  have hmn_w : minNeighbors Gc η w = {u} := by
    ext y
    rw [mem_minNeighbors, Finset.mem_singleton]
    refine ⟨fun ⟨hwy, hmin⟩ ↦ ?_, fun hyu ↦ by rw [hyu]; exact ⟨hw_adj.symm, fun z _ ↦ by omega⟩⟩
    by_contra hyu
    have hy_pos : 1 ≤ η y := by
      by_cases hyw : y = w
      · exact False.elim (Gc.ne_of_adj hwy hyw.symm)
      · by_cases hyv : y = v
        · rw [hyv, hv2]; omega
        · rw [hrest y hyu hyv]
    have := hmin u hw_adj.symm
    omega
  have hstep_v : stepConfig η v u = uniformOne (m + 3) := by
    ext z
    rw [uniformOne_def]
    by_cases hzv : z = v
    · rw [hzv, stepConfig_apply_left huv.symm, hv2]
    · by_cases hzu : z = u
      · rw [hzu, stepConfig_apply_right_of_ne huv.symm, hu0]
      · rw [stepConfig_apply_of_ne hzv hzu, hrest z hzu hzv]
  have hlyap_v : oneHoleLyapunov (m + 3) (stepConfig η v u) = 0 := by
    rw [hstep_v]
    refine oneHoleLyapunov_eq_zero_of_holeCount_ne_one ?_
    have hmass3 : totalParticles (uniformOne (m + 3)) = m + 3 := by
      simp [totalParticles_def, uniformOne_def]
    rw [(holeCount_eq_zero_iff hmass3).mpr rfl]
    norm_num
  have hlyap_w :
      oneHoleLyapunov (m + 3) (stepConfig η w u) =
        4 * ((Gc.dist w v : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - ((Gc.dist w v : ℕ) : ℝ)) := by
    refine oneHoleLyapunov_eq_of_unique hwv ?_ ?_ ?_
    · rw [stepConfig_apply_left hwu, hw1]
    · rw [stepConfig_apply_of_ne hwv.symm huv.symm, hv2]
    · intro z hzw hzv
      by_cases hzu : z = u
      · rw [hzu, stepConfig_apply_right_of_ne hwu, hu0]
      · rw [stepConfig_apply_of_ne hzw hzu, hrest z hzu hzv]
  have hne : (freeVertices Gc η).Nonempty := ⟨v, by rw [hfv]; simp⟩
  rw [integral_cyclePileKernel_eq, ite_eq_left_iff.mpr fun h ↦ False.elim (h hne),
    hfv, Finset.sum_pair hwv.symm, hmn_v, hmn_w, Finset.sum_singleton, Finset.sum_singleton,
    hmass_free, Finset.card_singleton, hv2, hw1, hlyap_v, hlyap_w]
  rw [oneHoleLyapunov_eq_of_unique huv hu0 hv2 hrest]
  have hdist_uv : Gc.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_uv
  have hdist_wv : Gc.dist w v = min 2 (m + 3 - 2) := by
    rw [cycleGraph_dist_eq]
    have hdiff_cases : (v - w).val = 2 ∨ (w - v).val = 2 := by
      dsimp only [w]
      rcases hv_cases with rfl | rfl
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        left
        have h2eq : (u + 1) - (u - 1) = (2 : Fin (m + 3)) := by abel
        rw [h2eq, Fin.val_two]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadd_ne_sub h.symm)]
        right
        have h2eq : (u + 1) - (u - 1) = (2 : Fin (m + 3)) := by abel
        rw [h2eq, Fin.val_two]
    have hsum := fin_sub_val_add_symm hwv
    rcases hdiff_cases with h2 | h2
    · rw [h2]
    · have hv_w : (v - w).val = m + 3 - 2 := by omega
      rw [hv_w]
      have hsub2 : m + 3 - (m + 3 - 2) = 2 := by omega
      rw [hsub2, min_comm]
  rw [hdist_uv, hdist_wv]
  rcases m with _ | m'
  · norm_num
  · have hmin2 : min 2 (m' + 1 + 3 - 2) = 2 := Nat.min_eq_left (by omega)
    rw [hmin2]
    push_cast
    have hm_nn : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
    linarith

private theorem oneHole_expected_step_le_sep {m : ℕ} {η : Fin (m + 3) → ℕ} {u v : Fin (m + 3)}
    (huv : u ≠ v) (hu0 : η u = 0) (hv2 : η v = 2)
    (hrest : ∀ z : Fin (m + 3), z ≠ u → z ≠ v → η z = 1)
    (hnadj_uv : ¬ (SimpleGraph.cycleGraph (m + 3)).Adj u v) :
    1 + ∫ η', oneHoleLyapunov (m + 3) η' ∂(cyclePileKernel (m + 3) η) ≤
      oneHoleLyapunov (m + 3) η := by
  let Gc := SimpleGraph.cycleGraph (m + 3)
  have hu_ne_add : u ≠ u + 1 :=
    Gc.ne_of_adj ((cycleGraph_adj_iff_add_three m u (u + 1)).mpr (Or.inl rfl))
  have hu_ne_sub : u ≠ u - 1 :=
    Gc.ne_of_adj ((cycleGraph_adj_iff_add_three m u (u - 1)).mpr (Or.inr rfl))
  have hv_ne_add : v ≠ v + 1 :=
    Gc.ne_of_adj ((cycleGraph_adj_iff_add_three m v (v + 1)).mpr (Or.inl rfl))
  have hv_ne_sub : v ≠ v - 1 :=
    Gc.ne_of_adj ((cycleGraph_adj_iff_add_three m v (v - 1)).mpr (Or.inr rfl))
  have hu_add_ne_sub : u + 1 ≠ u - 1 := add_one_ne_sub_one_add_three m u
  have hv_add_ne_sub : v + 1 ≠ v - 1 := add_one_ne_sub_one_add_three m v
  have hv_ne_u_add : v ≠ u + 1 := fun h ↦
    hnadj_uv ((cycleGraph_adj_iff_add_three m u v).mpr (Or.inl h))
  have hv_ne_u_sub : v ≠ u - 1 := fun h ↦
    hnadj_uv ((cycleGraph_adj_iff_add_three m u v).mpr (Or.inr h))
  have hu_ne_v_add : u ≠ v + 1 := fun h ↦
    hnadj_uv ((cycleGraph_adj_iff_add_three m v u).mpr (Or.inl h)).symm
  have hu_ne_v_sub : u ≠ v - 1 := fun h ↦
    hnadj_uv ((cycleGraph_adj_iff_add_three m v u).mpr (Or.inr h)).symm
  have hfv : freeVertices Gc η = insert v {u + 1, u - 1} := by
    ext z
    rw [mem_freeVertices, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨y, hzy, hylt⟩ ↦ ?_, ?_⟩
    · by_cases hzu : z = u
      · rw [hzu, hu0] at hylt; omega
      · by_cases hzv : z = v
        · exact Or.inl hzv
        · rw [hrest z hzu hzv] at hylt
          have hy0 : η y = 0 := by omega
          have hyu : y = u := by
            by_contra hyu
            by_cases hyv : y = v
            · rw [hyv, hv2] at hy0; omega
            · rw [hrest y hyu hyv] at hy0; omega
          rw [hyu] at hzy
          exact Or.inr ((cycleGraph_adj_iff_add_three m u z).mp hzy.symm)
    · rintro (hzv | hzu1 | hzu2)
      · rw [hzv]
        refine ⟨v + 1, (cycleGraph_adj_iff_add_three m v (v + 1)).mpr (Or.inl rfl), ?_⟩
        rw [hv2, hrest (v + 1) hu_ne_v_add.symm hv_ne_add.symm]
        omega
      · rw [hzu1]
        refine ⟨u, (cycleGraph_adj_iff_add_three m (u + 1) u).mpr (Or.inr (by abel)), ?_⟩
        rw [hu0, hrest (u + 1) hu_ne_add.symm hv_ne_u_add.symm]
        omega
      · rw [hzu2]
        refine ⟨u, (cycleGraph_adj_iff_add_three m (u - 1) u).mpr (Or.inl (by abel)), ?_⟩
        rw [hu0, hrest (u - 1) hu_ne_sub.symm hv_ne_u_sub.symm]
        omega
  have hv_not_pair : v ∉ ({u + 1, u - 1} : Finset (Fin (m + 3))) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hv_ne_u_add, hv_ne_u_sub⟩
  have hmass_free : freeMass Gc η = 4 := by
    rw [freeMass_def, hfv, Finset.sum_insert hv_not_pair, Finset.sum_pair hu_add_ne_sub,
      hv2, hrest (u + 1) hu_ne_add.symm hv_ne_u_add.symm,
      hrest (u - 1) hu_ne_sub.symm hv_ne_u_sub.symm]
    norm_num
  have hmn_v : minNeighbors Gc η v = {v + 1, v - 1} := by
    ext y
    rw [mem_minNeighbors, Finset.mem_insert, Finset.mem_singleton,
      cycleGraph_adj_iff_add_three m v y]
    refine ⟨fun ⟨hy, _⟩ ↦ hy, fun hy ↦ ⟨hy, fun z hvz ↦ ?_⟩⟩
    have hy1 : η y = 1 := by
      rcases hy with rfl | rfl
      · exact hrest (v + 1) hu_ne_v_add.symm hv_ne_add.symm
      · exact hrest (v - 1) hu_ne_v_sub.symm hv_ne_sub.symm
    have hz1 : η z = 1 := by
      rcases (cycleGraph_adj_iff_add_three m v z).mp hvz with rfl | rfl
      · exact hrest (v + 1) hu_ne_v_add.symm hv_ne_add.symm
      · exact hrest (v - 1) hu_ne_v_sub.symm hv_ne_sub.symm
    omega
  have hmn_u_add : minNeighbors Gc η (u + 1) = {u} := by
    have hadj1 : Gc.Adj (u + 1) u :=
      (cycleGraph_adj_iff_add_three m (u + 1) u).mpr (Or.inr (by abel))
    ext y
    rw [mem_minNeighbors, Finset.mem_singleton]
    refine ⟨fun ⟨hy, hmin⟩ ↦ ?_, fun hyu ↦ by rw [hyu]; exact ⟨hadj1, fun z _ ↦ by omega⟩⟩
    by_contra hyu
    have hy_pos : 1 ≤ η y := by
      by_cases hyv : y = v
      · rw [hyv, hv2]; omega
      · rw [hrest y hyu hyv]
    have := hmin u hadj1
    omega
  have hmn_u_sub : minNeighbors Gc η (u - 1) = {u} := by
    have hadj1 : Gc.Adj (u - 1) u :=
      (cycleGraph_adj_iff_add_three m (u - 1) u).mpr (Or.inl (by abel))
    ext y
    rw [mem_minNeighbors, Finset.mem_singleton]
    refine ⟨fun ⟨hy, hmin⟩ ↦ ?_, fun hyu ↦ by rw [hyu]; exact ⟨hadj1, fun z _ ↦ by omega⟩⟩
    by_contra hyu
    have hy_pos : 1 ≤ η y := by
      by_cases hyv : y = v
      · rw [hyv, hv2]; omega
      · rw [hrest y hyu hyv]
    have := hmin u hadj1
    omega
  let h : ℕ → ℝ := fun k ↦ 4 * (k : ℝ) * (((m + 3 : ℕ) : ℝ) - (k : ℝ))
  have hlyap_v_add :
      oneHoleLyapunov (m + 3) (stepConfig η v (v + 1)) = h (Gc.dist u (v + 1)) := by
    refine oneHoleLyapunov_eq_of_unique hu_ne_v_add ?_ ?_ ?_
    · rw [stepConfig_apply_of_ne huv hu_ne_v_add, hu0]
    · rw [stepConfig_apply_right_of_ne hv_ne_add,
        hrest (v + 1) hu_ne_v_add.symm hv_ne_add.symm]
    · intro z hzu hzv1
      by_cases hzv : z = v
      · rw [hzv, stepConfig_apply_left hv_ne_add, hv2]
      · rw [stepConfig_apply_of_ne hzv hzv1, hrest z hzu hzv]
  have hlyap_v_sub :
      oneHoleLyapunov (m + 3) (stepConfig η v (v - 1)) = h (Gc.dist u (v - 1)) := by
    refine oneHoleLyapunov_eq_of_unique hu_ne_v_sub ?_ ?_ ?_
    · rw [stepConfig_apply_of_ne huv hu_ne_v_sub, hu0]
    · rw [stepConfig_apply_right_of_ne hv_ne_sub,
        hrest (v - 1) hu_ne_v_sub.symm hv_ne_sub.symm]
    · intro z hzu hzv1
      by_cases hzv : z = v
      · rw [hzv, stepConfig_apply_left hv_ne_sub, hv2]
      · rw [stepConfig_apply_of_ne hzv hzv1, hrest z hzu hzv]
  have hlyap_u_add :
      oneHoleLyapunov (m + 3) (stepConfig η (u + 1) u) = h (Gc.dist (u + 1) v) := by
    refine oneHoleLyapunov_eq_of_unique hv_ne_u_add.symm ?_ ?_ ?_
    · rw [stepConfig_apply_left hu_ne_add.symm,
        hrest (u + 1) hu_ne_add.symm hv_ne_u_add.symm]
    · rw [stepConfig_apply_of_ne hv_ne_u_add huv.symm, hv2]
    · intro z hzu1 hzv
      by_cases hzu : z = u
      · rw [hzu, stepConfig_apply_right_of_ne hu_ne_add.symm, hu0]
      · rw [stepConfig_apply_of_ne hzu1 hzu, hrest z hzu hzv]
  have hlyap_u_sub :
      oneHoleLyapunov (m + 3) (stepConfig η (u - 1) u) = h (Gc.dist (u - 1) v) := by
    refine oneHoleLyapunov_eq_of_unique hv_ne_u_sub.symm ?_ ?_ ?_
    · rw [stepConfig_apply_left hu_ne_sub.symm,
        hrest (u - 1) hu_ne_sub.symm hv_ne_u_sub.symm]
    · rw [stepConfig_apply_of_ne hv_ne_u_sub huv.symm, hv2]
    · intro z hzu1 hzv
      by_cases hzu : z = u
      · rw [hzu, stepConfig_apply_right_of_ne hu_ne_sub.symm, hu0]
      · rw [stepConfig_apply_of_ne hzu1 hzu, hrest z hzu hzv]
  have hdist_symm_add : Gc.dist (u + 1) v = Gc.dist u (v - 1) := by
    rw [cycleGraph_dist_eq, cycleGraph_dist_eq]
    have heq : v - (u + 1) = (v - 1) - u := by abel
    rw [heq]
  have hdist_symm_sub : Gc.dist (u - 1) v = Gc.dist u (v + 1) := by
    rw [cycleGraph_dist_eq, cycleGraph_dist_eq]
    have heq : v - (u - 1) = (v + 1) - u := by abel
    rw [heq]
  have hne : (freeVertices Gc η).Nonempty := ⟨v, by rw [hfv]; simp⟩
  rw [integral_cyclePileKernel_eq, ite_eq_left_iff.mpr fun h ↦ False.elim (h hne),
    hfv, Finset.sum_insert hv_not_pair, Finset.sum_pair hu_add_ne_sub,
    hmn_v, hmn_u_add, hmn_u_sub, Finset.sum_pair hv_add_ne_sub,
    Finset.sum_singleton, Finset.sum_singleton, hmass_free,
    Finset.card_pair hv_add_ne_sub, Finset.card_singleton,
    hv2, hrest (u + 1) hu_ne_add.symm hv_ne_u_add.symm,
    hrest (u - 1) hu_ne_sub.symm hv_ne_u_sub.symm,
    hlyap_v_add, hlyap_v_sub, hlyap_u_add, hlyap_u_sub, hdist_symm_add, hdist_symm_sub]
  rw [oneHoleLyapunov_eq_of_unique huv hu0 hv2 hrest]
  norm_num only [Nat.cast_ofNat, Nat.cast_one]
  change 1 +
      (1 / (4 : ℝ)) *
        (1 * h (Gc.dist u (v + 1)) + 1 * h (Gc.dist u (v - 1)) +
          (1 * h (Gc.dist u (v - 1)) + 1 * h (Gc.dist u (v + 1)))) ≤
    h (Gc.dist u v)
  have havg_eq :
      (1 / (4 : ℝ)) *
        (1 * h (Gc.dist u (v + 1)) + 1 * h (Gc.dist u (v - 1)) +
          (1 * h (Gc.dist u (v - 1)) + 1 * h (Gc.dist u (v + 1)))) =
      (1 / 2) * (h (Gc.dist u (v + 1)) + h (Gc.dist u (v - 1))) := by
    ring
  rw [havg_eq]
  set k := (v - u).val
  have hk_lt : k < m + 3 := (v - u).isLt
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    have hvu0 : v - u = 0 := Fin.ext hk0
    exact huv (sub_eq_zero.mp hvu0).symm
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    exact hnadj_uv (SimpleGraph.cycleGraph_adj'.mpr (Or.inr hk1))
  have hk_ne_sub1 : k ≠ m + 2 := by
    intro hkn1
    have hsum := fin_sub_val_add_symm huv
    have huv1 : (u - v).val = 1 := by omega
    exact hnadj_uv (SimpleGraph.cycleGraph_adj'.mpr (Or.inl huv1))
  have hk_ge2 : 2 ≤ k := by omega
  have hk_le_sub2 : k ≤ m + 1 := by omega
  have h1_val : (1 : Fin (m + 3)).val = 1 :=
    (Fin.val_one' (m + 3)).trans (Nat.mod_eq_of_lt (by omega))
  have hvp_val : ((v + 1) - u).val = k + 1 := by
    have heq : (v + 1) - u = (v - u) + 1 := by abel
    rw [heq, Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
  have hvm_val : ((v - 1) - u).val = k - 1 := by
    have heq : (v - 1) - u = (v - u) - 1 := by abel
    have hle : (1 : Fin (m + 3)) ≤ v - u := by
      change (1 : Fin (m + 3)).val ≤ (v - u).val
      rw [h1_val]
      omega
    rw [heq, Fin.sub_val_of_le hle, h1_val]
  have hd_eq : Gc.dist u v = min k (m + 3 - k) := cycleGraph_dist_eq (m + 3) u v
  have hdp_eq : Gc.dist u (v + 1) = min (k + 1) (m + 3 - (k + 1)) := by
    rw [cycleGraph_dist_eq, hvp_val]
  have hdm_eq : Gc.dist u (v - 1) = min (k - 1) (m + 3 - (k - 1)) := by
    rw [cycleGraph_dist_eq, hvm_val]
  suffices hmid : (1 / 2) * (h (Gc.dist u (v + 1)) + h (Gc.dist u (v - 1))) =
      h (Gc.dist u v) - 4 by
    linarith
  dsimp only [h]
  rw [hd_eq, hdp_eq, hdm_eq]
  rcases lt_trichotomy (2 * k) (m + 3) with hlt | heq | hgt
  · have hd : min k (m + 3 - k) = k := Nat.min_eq_left (by omega)
    have hdm : min (k - 1) (m + 3 - (k - 1)) = k - 1 := Nat.min_eq_left (by omega)
    rw [hd, hdm]
    rcases Nat.eq_or_lt_of_le (show 2 * k + 1 ≤ m + 3 by omega) with hn_odd | hn_even
    · have hdp : min (k + 1) (m + 3 - (k + 1)) = k := by
        rw [Nat.min_eq_right (by omega)]; omega
      rw [hdp, ← hn_odd]
      exact quad_mid_odd_identity k (by omega)
    · have hdp : min (k + 1) (m + 3 - (k + 1)) = k + 1 := Nat.min_eq_left (by omega)
      rw [hdp]
      exact quad_step_identity (m + 3) k (by omega)
  · have hd : min k (m + 3 - k) = k := Nat.min_eq_left (by omega)
    have hdp : min (k + 1) (m + 3 - (k + 1)) = k - 1 := by
      rw [Nat.min_eq_right (by omega)]; omega
    have hdm : min (k - 1) (m + 3 - (k - 1)) = k - 1 := Nat.min_eq_left (by omega)
    rw [hd, hdp, hdm, ← heq]
    exact quad_mid_even_identity k (by omega)
  · set r := m + 3 - k
    have hr_ge2 : 2 ≤ r := by omega
    have hr_lt : 2 * r < m + 3 := by omega
    have hd : min k (m + 3 - k) = r := Nat.min_eq_right (by omega)
    have hdp : min (k + 1) (m + 3 - (k + 1)) = r - 1 := by
      rw [Nat.min_eq_right (by omega)]; omega
    rw [hd, hdp]
    rcases Nat.eq_or_lt_of_le (show 2 * r + 1 ≤ m + 3 by omega) with hn_odd | hn_even
    · have hdm : min (k - 1) (m + 3 - (k - 1)) = r := by
        rw [Nat.min_eq_left (by omega)]; omega
      rw [hdm, add_comm, ← hn_odd]
      exact quad_mid_odd_identity r (by omega)
    · have hdm : min (k - 1) (m + 3 - (k - 1)) = r + 1 := by
        rw [Nat.min_eq_right (by omega)]; omega
      rw [hdm, add_comm]
      exact quad_step_identity (m + 3) r (by omega)

/-- Single-hole birth-death Lyapunov drift estimate (`\label{thm:upper}`, lines 487–490): on any
valid pile state `η` with `M_0(η) = 1`, the expected value of `oneHoleLyapunov n` after one step
satisfies `1 + 𝔼[oneHoleLyapunov n η' | η] ≤ oneHoleLyapunov n η`. -/
theorem oneHole_expected_step_le {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hhole : holeCount η = 1) :
    1 + ∫ η', oneHoleLyapunov n η' ∂(cyclePileKernel n η) ≤ oneHoleLyapunov n η := by
  have hmass : totalParticles η = n := ((isValidPileState_def n η).mp hvalid).1
  obtain ⟨u, v, huv, hu0, hv2, hrest⟩ :=
    exists_unique_hole_and_two_of_holeCount_eq_one hmass hhole
  rcases n with _ | _ | _ | m
  · exact Fin.elim0 u
  · exact False.elim (huv (Fin.ext (by omega)))
  · exact oneHole_expected_step_le_two huv hu0 hv2 hrest
  · by_cases hadj : (SimpleGraph.cycleGraph (m + 3)).Adj u v
    · exact oneHole_expected_step_le_adj huv hu0 hv2 hrest hadj
    · exact oneHole_expected_step_le_sep huv hu0 hv2 hrest hadj

/-- `ℝ≥0∞`-valued Lebesgue integral version of `oneHole_expected_step_le`:
`1 + ∫⁻ η', ENNReal.ofReal (oneHoleLyapunov n η') ∂(cyclePileKernel n η) ≤
ENNReal.ofReal (oneHoleLyapunov n η)`. -/
theorem oneHole_lintegral_step_le {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hhole : holeCount η = 1) :
    1 + ∫⁻ η', ENNReal.ofReal (oneHoleLyapunov n η') ∂(cyclePileKernel n η) ≤
      ENNReal.ofReal (oneHoleLyapunov n η) := by
  have hint : Integrable (oneHoleLyapunov n) (cyclePileKernel n η) :=
    integrable_cyclePileKernel n η (oneHoleLyapunov n)
  have hae_nn : 0 ≤ᵐ[cyclePileKernel n η] oneHoleLyapunov n :=
    Filter.Eventually.of_forall fun η' ↦ oneHoleLyapunov_nonneg n η'
  have hint_nn : 0 ≤ ∫ η', oneHoleLyapunov n η' ∂(cyclePileKernel n η) :=
    integral_nonneg fun η' ↦ oneHoleLyapunov_nonneg n η'
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae_nn, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one hint_nn]
  exact ENNReal.ofReal_le_ofReal (oneHole_expected_step_le hvalid hhole)

end DriftEstimate

end Papers.arxiv_2606_08581
