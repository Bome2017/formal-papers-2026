module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah Gold, "Adversarial Configurations for
   the ReCom Transition Function", arXiv:2606.01333, https://arxiv.org/abs/2606.01333. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_01333/README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Basic
public import Papers.arxiv_2606_01333.HighwayGraph

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Square Grid Graphs, Balanced Partitions, and Reversible ReCom

This module formalizes Section 2.1 and Appendix A (Algorithm 2, `alg:recom`) of Micah Gold's
*"Adversarial Configurations for the ReCom Transition Function"* (`arXiv:2606.01333`), together
with Conjecture 1.1 (`charikarLiuLiuVuongConjecture`) and the general 3-partition stall theorem
connecting Corollary 7 (`cor:no-balanced-cut`) to Reversible ReCom's escape probability and
expected time to leave a state.

## Main definitions

- `Papers.arxiv_2606_01333.squareGridGraph`: the `h × w` rectangular (and `n × n` square)
  grid graph on `Fin h × Fin w`, together with its canonical non-crossing planar coordinate drawing.
- `Papers.arxiv_2606_01333.GraphPartition`, `Papers.arxiv_2606_01333.IsEpsBalancedPart`,
  `Papers.arxiv_2606_01333.BalancedPartition`: connected `k`-partitions and `ε`-balanced
  `k`-partitions of a finite graph.
- `Papers.arxiv_2606_01333.charikarLiuLiuVuongConjecture`: Conjecture 1.1
  (Charikar–Liu–Liu–Vuong 2022) stated as a `Prop`.
- `Papers.arxiv_2606_01333.reversibleReComChain`: Algorithm 2 (`alg:recom`), the Reversible
  ReCom transition kernel as a `Cslib.Probability.MarkovChain (BalancedPartition G k ε)`.
- `Papers.arxiv_2606_01333.escapeProb`, `Papers.arxiv_2606_01333.expectedStepsToLeave`:
  one-step escape probability `ℙ[X₁ ≠ x | X₀ = x]` and expected number of steps `∑' t, (M x x)^t`
  for a Markov chain `M` to leave state `x`.

## Main results

- `Papers.arxiv_2606_01333.squareGridGraph_connected`: every nonempty rectangular grid graph is
  connected.
- `Papers.arxiv_2606_01333.expectedStepsToLeave_eq_inv_escapeProb`: the expected time to leave
  state `x` equals `(1 - M x x)⁻¹`.
- `Papers.arxiv_2606_01333.escapeProb_reversibleReCom_le_of_two_highways` and
  `Papers.arxiv_2606_01333.expectedStepsToLeave_reversibleReCom_ge_of_two_highways`:
  a balanced 3-partition with one non-adjacent pair and two highway merges stalls Reversible ReCom
  with escape probability at most `(4 / 3) * (8 / 9)^⌊m / 2⌋` and expected waiting time at least
  `(3 / 4) * (9 / 8)^⌊m / 2⌋`.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2606_01333

section SquareGrid

/-- The `h × w` rectangular grid graph on `Fin h × Fin w`, where two grid points are adjacent iff
they differ by `1` in one coordinate and agree in the other. -/
def squareGridGraph (h w : ℕ) : SimpleGraph (Fin h × Fin w) where
  Adj u v :=
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))
  symm := ⟨fun _ _ huv => by
    rcases huv with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨fun u hu => by rcases hu with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩

theorem squareGridGraph_adj_iff (h w : ℕ) (u v : Fin h × Fin w) :
    (squareGridGraph h w).Adj u v ↔
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := Iff.rfl

instance instDecidableRelSquareGridGraphAdj (h w : ℕ) :
    DecidableRel (squareGridGraph h w).Adj := fun u v =>
  decidable_of_iff' _ (squareGridGraph_adj_iff h w u v)

/-- Horizontal segment reachability inside a subset `S` of `squareGridGraph h w`. -/
theorem squareGridGraph_induce_reachable_horiz {h w : ℕ} {S : Set (Fin h × Fin w)}
    {y : Fin w} {x₁ x₂ : ℕ} (hle : x₁ ≤ x₂) (hx₂ : x₂ < h)
    (hmem : ∀ (x : ℕ) (_hx1 : x₁ ≤ x) (_hx2 : x ≤ x₂), (⟨x, by omega⟩, y) ∈ S) :
    ((squareGridGraph h w).induce S).Reachable
      ⟨(⟨x₁, by omega⟩, y), hmem x₁ le_rfl hle⟩
      ⟨(⟨x₂, hx₂⟩, y), hmem x₂ hle le_rfl⟩ := by
  induction x₂ with
  | zero =>
    have hx₁ : x₁ = 0 := by omega
    subst hx₁
    exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    by_cases hEq : x₁ = k + 1
    · subst hEq
      exact SimpleGraph.Reachable.refl _
    · have hle' : x₁ ≤ k := by omega
      have hstep := ih hle' (by omega) (fun x h1 h2 => hmem x h1 (by omega))
      refine hstep.trans (SimpleGraph.Adj.reachable ?_)
      exact Or.inr ⟨rfl, Or.inl rfl⟩

/-- Vertical segment reachability inside a subset `S` of `squareGridGraph h w`. -/
theorem squareGridGraph_induce_reachable_vert {h w : ℕ} {S : Set (Fin h × Fin w)}
    {x : Fin h} {y₁ y₂ : ℕ} (hle : y₁ ≤ y₂) (hy₂ : y₂ < w)
    (hmem : ∀ (y : ℕ) (_hy1 : y₁ ≤ y) (_hy2 : y ≤ y₂), (x, ⟨y, by omega⟩) ∈ S) :
    ((squareGridGraph h w).induce S).Reachable
      ⟨(x, ⟨y₁, by omega⟩), hmem y₁ le_rfl hle⟩
      ⟨(x, ⟨y₂, hy₂⟩), hmem y₂ hle le_rfl⟩ := by
  induction y₂ with
  | zero =>
    have hy₁ : y₁ = 0 := by omega
    subst hy₁
    exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    by_cases hEq : y₁ = k + 1
    · subst hEq
      exact SimpleGraph.Reachable.refl _
    · have hle' : y₁ ≤ k := by omega
      have hstep := ih hle' (by omega) (fun y h1 h2 => hmem y h1 (by omega))
      refine hstep.trans (SimpleGraph.Adj.reachable ?_)
      exact Or.inl ⟨rfl, Or.inl rfl⟩

/-- Every nonempty rectangular grid graph `squareGridGraph h w` is connected. -/
theorem squareGridGraph_connected {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    (squareGridGraph h w).Connected := by
  have : Nonempty (Fin h × Fin w) := ⟨(⟨0, hh⟩, ⟨0, hw⟩)⟩
  have hreach0 : ∀ p : Fin h × Fin w,
      (squareGridGraph h w).Reachable (⟨0, hh⟩, ⟨0, hw⟩) p := by
    intro ⟨x, y⟩
    have h1 := squareGridGraph_induce_reachable_horiz (h := h) (w := w) (S := Set.univ)
      (y := ⟨0, hw⟩) (x₁ := 0) (x₂ := x.val) (Nat.zero_le _) x.isLt (fun _ _ _ => trivial)
    have h2 := squareGridGraph_induce_reachable_vert (h := h) (w := w) (S := Set.univ)
      (x := x) (y₁ := 0) (y₂ := y.val) (Nat.zero_le _) y.isLt (fun _ _ _ => trivial)
    exact (h1.map (SimpleGraph.Embedding.induce Set.univ).toHom).trans
      (h2.map (SimpleGraph.Embedding.induce Set.univ).toHom)
  exact SimpleGraph.Connected.mk fun u v => (hreach0 u).symm.trans (hreach0 v)

/-- Canonical straight-line planar embedding of `squareGridGraph h w` into `ℝ × ℝ`. -/
def gridPlanarEmbedding {h w : ℕ} (p : Fin h × Fin w) : ℝ × ℝ :=
  (p.1.val, p.2.val)

theorem gridPlanarEmbedding_injective (h w : ℕ) :
    Function.Injective (gridPlanarEmbedding (h := h) (w := w)) := by
  intro u v huv
  simp only [gridPlanarEmbedding, Prod.mk.injEq, Nat.cast_inj] at huv
  exact Prod.ext (Fin.ext huv.1) (Fin.ext huv.2)

/-- Distinct edges of `squareGridGraph h w` have disjoint open straight-line segments in `ℝ × ℝ`
(planar straight-line drawing witness). -/
theorem gridPlanarEmbedding_edges_noncrossing {h w : ℕ}
    {u₁ v₁ u₂ v₂ : Fin h × Fin w}
    (h₁ : (squareGridGraph h w).Adj u₁ v₁) (h₂ : (squareGridGraph h w).Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁ ∧ t₁ < 1) (ht₂ : 0 < t₂ ∧ t₂ < 1) :
    ((1 - t₁) * (u₁.1.val : ℝ) + t₁ * (v₁.1.val : ℝ),
      (1 - t₁) * (u₁.2.val : ℝ) + t₁ * (v₁.2.val : ℝ)) ≠
    ((1 - t₂) * (u₂.1.val : ℝ) + t₂ * (v₂.1.val : ℝ),
      (1 - t₂) * (u₂.2.val : ℝ) + t₂ * (v₂.2.val : ℝ)) := by
  intro hEq
  simp only [Prod.mk.injEq] at hEq
  rcases hEq with ⟨hx, hy⟩
  have hconst : ∀ (t x : ℝ), (1 - t) * x + t * x = x := fun t x => by ring
  have hinc : ∀ (t x : ℝ), (1 - t) * x + t * (x + 1) = x + t := fun t x => by ring
  have hdec : ∀ (t x : ℝ), (1 - t) * (x + 1) + t * x = x + (1 - t) := fun t x => by ring
  have hno_nat_strict : ∀ (a b : ℕ) (s : ℝ), 0 < s → s < 1 → (a : ℝ) ≠ (b : ℝ) + s := by
    intro a b s hs0 hs1 h
    have hlt : b < a := by exact_mod_cast (by linarith : (b : ℝ) < a)
    have hgt : a < b + 1 := by exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ) + 1)
    omega
  have hnat_eq_of_frac : ∀ (a b : ℕ) (s₁ s₂ : ℝ),
      0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 → (a : ℝ) + s₁ = (b : ℝ) + s₂ → a = b := by
    intro a b s₁ s₂ h10 h11 h20 h21 h
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      linarith
  rcases h₁ with ⟨hu1x, h1y | h1y⟩ | ⟨hu1y, h1x | h1x⟩ <;>
    rcases h₂ with ⟨hu2x, h2y | h2y⟩ | ⟨hu2y, h2x | h2x⟩
  · have hx' : (u₁.1.val : ℝ) = (u₂.1.val : ℝ) := by
      rw [← hu1x, ← hu2x, hconst, hconst] at hx; exact hx
    have h1y' : (v₁.2.val : ℝ) = (u₁.2.val : ℝ) + 1 := by exact_mod_cast h1y.symm
    have h2y' : (v₂.2.val : ℝ) = (u₂.2.val : ℝ) + 1 := by exact_mod_cast h2y.symm
    rw [h1y', h2y', hinc, hinc] at hy
    have hxEq : u₁.1 = u₂.1 := Fin.ext (Nat.cast_injective hx')
    have hyEq : u₁.2.val = u₂.2.val := hnat_eq_of_frac _ _ _ _ ht₁.1 ht₁.2 ht₂.1 ht₂.2 hy
    exact hne (by
      have : u₁ = u₂ := Prod.ext hxEq (Fin.ext hyEq)
      have : v₁ = v₂ := Prod.ext (hu1x.symm.trans (hxEq.trans hu2x)) (Fin.ext (by omega))
      simp_all)
  · have hx' : (u₁.1.val : ℝ) = (u₂.1.val : ℝ) := by
      rw [← hu1x, ← hu2x, hconst, hconst] at hx; exact hx
    have h1y' : (v₁.2.val : ℝ) = (u₁.2.val : ℝ) + 1 := by exact_mod_cast h1y.symm
    have h2y' : (u₂.2.val : ℝ) = (v₂.2.val : ℝ) + 1 := by exact_mod_cast h2y.symm
    rw [h1y', h2y', hinc, hdec] at hy
    have hxEq : u₁.1 = u₂.1 := Fin.ext (Nat.cast_injective hx')
    have hyEq : u₁.2.val = v₂.2.val :=
      hnat_eq_of_frac _ _ _ _ ht₁.1 ht₁.2 (by linarith) (by linarith) hy
    exact hne (by
      have hA : u₁ = v₂ := Prod.ext (hxEq.trans hu2x) (Fin.ext hyEq)
      have hB : v₁ = u₂ := Prod.ext (hu1x.symm.trans hxEq) (Fin.ext (by omega))
      rw [hA, hB, Sym2.eq_swap])
  · have h2x' : (v₂.1.val : ℝ) = (u₂.1.val : ℝ) + 1 := by exact_mod_cast h2x.symm
    rw [← hu1x, h2x', hconst, hinc] at hx
    exact hno_nat_strict _ _ _ ht₂.1 ht₂.2 hx
  · have h2x' : (u₂.1.val : ℝ) = (v₂.1.val : ℝ) + 1 := by exact_mod_cast h2x.symm
    rw [← hu1x, h2x', hconst, hdec] at hx
    exact hno_nat_strict _ _ _ (by linarith) (by linarith) hx
  · have hx' : (u₁.1.val : ℝ) = (u₂.1.val : ℝ) := by
      rw [← hu1x, ← hu2x, hconst, hconst] at hx; exact hx
    have h1y' : (u₁.2.val : ℝ) = (v₁.2.val : ℝ) + 1 := by exact_mod_cast h1y.symm
    have h2y' : (v₂.2.val : ℝ) = (u₂.2.val : ℝ) + 1 := by exact_mod_cast h2y.symm
    rw [h1y', h2y', hdec, hinc] at hy
    have hxEq : u₁.1 = u₂.1 := Fin.ext (Nat.cast_injective hx')
    have hyEq : v₁.2.val = u₂.2.val :=
      hnat_eq_of_frac _ _ _ _ (by linarith) (by linarith) ht₂.1 ht₂.2 hy
    exact hne (by
      have hA : v₁ = u₂ := Prod.ext (hu1x.symm.trans hxEq) (Fin.ext hyEq)
      have hB : u₁ = v₂ := Prod.ext (hxEq.trans hu2x) (Fin.ext (by omega))
      rw [hA, hB, Sym2.eq_swap])
  · have hx' : (u₁.1.val : ℝ) = (u₂.1.val : ℝ) := by
      rw [← hu1x, ← hu2x, hconst, hconst] at hx; exact hx
    have h1y' : (u₁.2.val : ℝ) = (v₁.2.val : ℝ) + 1 := by exact_mod_cast h1y.symm
    have h2y' : (u₂.2.val : ℝ) = (v₂.2.val : ℝ) + 1 := by exact_mod_cast h2y.symm
    rw [h1y', h2y', hdec, hdec] at hy
    have hxEq : u₁.1 = u₂.1 := Fin.ext (Nat.cast_injective hx')
    have hyEq : v₁.2.val = v₂.2.val :=
      hnat_eq_of_frac _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) hy
    exact hne (by
      have : v₁ = v₂ := Prod.ext (hu1x.symm.trans (hxEq.trans hu2x)) (Fin.ext hyEq)
      have : u₁ = u₂ := Prod.ext hxEq (Fin.ext (by omega))
      simp_all)
  · have h2x' : (v₂.1.val : ℝ) = (u₂.1.val : ℝ) + 1 := by exact_mod_cast h2x.symm
    rw [← hu1x, h2x', hconst, hinc] at hx
    exact hno_nat_strict _ _ _ ht₂.1 ht₂.2 hx
  · have h2x' : (u₂.1.val : ℝ) = (v₂.1.val : ℝ) + 1 := by exact_mod_cast h2x.symm
    rw [← hu1x, h2x', hconst, hdec] at hx
    exact hno_nat_strict _ _ _ (by linarith) (by linarith) hx
  · have h1x' : (v₁.1.val : ℝ) = (u₁.1.val : ℝ) + 1 := by exact_mod_cast h1x.symm
    rw [← hu2x, h1x', hinc, hconst] at hx
    exact hno_nat_strict _ _ _ ht₁.1 ht₁.2 hx.symm
  · have h1x' : (v₁.1.val : ℝ) = (u₁.1.val : ℝ) + 1 := by exact_mod_cast h1x.symm
    rw [← hu2x, h1x', hinc, hconst] at hx
    exact hno_nat_strict _ _ _ ht₁.1 ht₁.2 hx.symm
  · have hy' : (u₁.2.val : ℝ) = (u₂.2.val : ℝ) := by
      rw [← hu1y, ← hu2y, hconst, hconst] at hy; exact hy
    have h1x' : (v₁.1.val : ℝ) = (u₁.1.val : ℝ) + 1 := by exact_mod_cast h1x.symm
    have h2x' : (v₂.1.val : ℝ) = (u₂.1.val : ℝ) + 1 := by exact_mod_cast h2x.symm
    rw [h1x', h2x', hinc, hinc] at hx
    have hyEq : u₁.2 = u₂.2 := Fin.ext (Nat.cast_injective hy')
    have hxEq : u₁.1.val = u₂.1.val := hnat_eq_of_frac _ _ _ _ ht₁.1 ht₁.2 ht₂.1 ht₂.2 hx
    exact hne (by
      have : u₁ = u₂ := Prod.ext (Fin.ext hxEq) hyEq
      have : v₁ = v₂ := Prod.ext (Fin.ext (by omega)) (hu1y.symm.trans (hyEq.trans hu2y))
      simp_all)
  · have hy' : (u₁.2.val : ℝ) = (u₂.2.val : ℝ) := by
      rw [← hu1y, ← hu2y, hconst, hconst] at hy; exact hy
    have h1x' : (v₁.1.val : ℝ) = (u₁.1.val : ℝ) + 1 := by exact_mod_cast h1x.symm
    have h2x' : (u₂.1.val : ℝ) = (v₂.1.val : ℝ) + 1 := by exact_mod_cast h2x.symm
    rw [h1x', h2x', hinc, hdec] at hx
    have hyEq : u₁.2 = u₂.2 := Fin.ext (Nat.cast_injective hy')
    have hxEq : u₁.1.val = v₂.1.val :=
      hnat_eq_of_frac _ _ _ _ ht₁.1 ht₁.2 (by linarith) (by linarith) hx
    exact hne (by
      have hA : u₁ = v₂ := Prod.ext (Fin.ext hxEq) (hyEq.trans hu2y)
      have hB : v₁ = u₂ := Prod.ext (Fin.ext (by omega)) (hu1y.symm.trans hyEq)
      rw [hA, hB, Sym2.eq_swap])
  · have h1x' : (u₁.1.val : ℝ) = (v₁.1.val : ℝ) + 1 := by exact_mod_cast h1x.symm
    rw [← hu2x, h1x', hdec, hconst] at hx
    exact hno_nat_strict _ _ _ (by linarith) (by linarith) hx.symm
  · have h1x' : (u₁.1.val : ℝ) = (v₁.1.val : ℝ) + 1 := by exact_mod_cast h1x.symm
    rw [← hu2x, h1x', hdec, hconst] at hx
    exact hno_nat_strict _ _ _ (by linarith) (by linarith) hx.symm
  · have hy' : (u₁.2.val : ℝ) = (u₂.2.val : ℝ) := by
      rw [← hu1y, ← hu2y, hconst, hconst] at hy; exact hy
    have h1x' : (u₁.1.val : ℝ) = (v₁.1.val : ℝ) + 1 := by exact_mod_cast h1x.symm
    have h2x' : (v₂.1.val : ℝ) = (u₂.1.val : ℝ) + 1 := by exact_mod_cast h2x.symm
    rw [h1x', h2x', hdec, hinc] at hx
    have hyEq : u₁.2 = u₂.2 := Fin.ext (Nat.cast_injective hy')
    have hxEq : v₁.1.val = u₂.1.val :=
      hnat_eq_of_frac _ _ _ _ (by linarith) (by linarith) ht₂.1 ht₂.2 hx
    exact hne (by
      have hA : v₁ = u₂ := Prod.ext (Fin.ext hxEq) (hu1y.symm.trans hyEq)
      have hB : u₁ = v₂ := Prod.ext (Fin.ext (by omega)) (hyEq.trans hu2y)
      rw [hA, hB, Sym2.eq_swap])
  · have hy' : (u₁.2.val : ℝ) = (u₂.2.val : ℝ) := by
      rw [← hu1y, ← hu2y, hconst, hconst] at hy; exact hy
    have h1x' : (u₁.1.val : ℝ) = (v₁.1.val : ℝ) + 1 := by exact_mod_cast h1x.symm
    have h2x' : (u₂.1.val : ℝ) = (v₂.1.val : ℝ) + 1 := by exact_mod_cast h2x.symm
    rw [h1x', h2x', hdec, hdec] at hx
    have hyEq : u₁.2 = u₂.2 := Fin.ext (Nat.cast_injective hy')
    have hxEq : v₁.1.val = v₂.1.val :=
      hnat_eq_of_frac _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) hx
    exact hne (by
      have : v₁ = v₂ := Prod.ext (Fin.ext hxEq) (hu1y.symm.trans (hyEq.trans hu2y))
      have : u₁ = u₂ := Prod.ext (Fin.ext (by omega)) hyEq
      simp_all)

end SquareGrid

section GraphPartitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A connected **`k`-partition** of a finite graph `G` (Section 2.1): a collection
`P = {P₁, …, P_k}` of `k` pairwise-disjoint vertex subsets covering `V` such that each induced
subgraph `G[P_i]` is connected. -/
@[ext]
structure GraphPartition (G : SimpleGraph V) (k : ℕ) where
  /-- The set of `k` districts `{P₁, …, P_k}`. -/
  parts : Finset (Finset V)
  /-- There are exactly `k` parts. -/
  card_parts : parts.card = k
  /-- Distinct parts are pairwise disjoint. -/
  pairwiseDisjoint : (parts : Set (Finset V)).PairwiseDisjoint id
  /-- The parts cover all vertices of `V`. -/
  biUnion_eq_univ : parts.biUnion id = Finset.univ
  /-- Each part induces a connected subgraph of `G`. -/
  connected_part : ∀ A ∈ parts, (G.induce (A : Set V)).Connected

noncomputable instance instFintypeGraphPartition (G : SimpleGraph V) (k : ℕ) :
    Fintype (GraphPartition G k) :=
  Fintype.ofInjective (fun P : GraphPartition G k => P.parts)
    (fun _ _ h => GraphPartition.ext h)

/-- A vertex subset `A` is **`ε`-balanced** for a `k`-partition of `V` if
`| |A| - |V| / k | ≤ ε * (|V| / k)` (Section 2.1). -/
def IsEpsBalancedPart (k : ℕ) (ε : ℝ) (A : Finset V) : Prop :=
  |(A.card : ℝ) - (Fintype.card V : ℝ) / (k : ℝ)| ≤ ε * ((Fintype.card V : ℝ) / (k : ℝ))

omit [DecidableEq V] in
theorem isEpsBalancedPart_iff (k : ℕ) (ε : ℝ) (A : Finset V) :
    IsEpsBalancedPart k ε A ↔
      |(A.card : ℝ) - (Fintype.card V : ℝ) / (k : ℝ)| ≤ ε * ((Fintype.card V : ℝ) / (k : ℝ)) :=
  Iff.rfl

/-- A `k`-partition `P` is **`ε`-balanced** if every part satisfies `IsEpsBalancedPart`. -/
def GraphPartition.IsEpsBalanced {G : SimpleGraph V} {k : ℕ} (P : GraphPartition G k)
    (ε : ℝ) : Prop :=
  ∀ A ∈ P.parts, IsEpsBalancedPart k ε A

theorem GraphPartition.isEpsBalanced_iff {G : SimpleGraph V} {k : ℕ} (P : GraphPartition G k)
    (ε : ℝ) : P.IsEpsBalanced ε ↔ ∀ A ∈ P.parts, IsEpsBalancedPart k ε A :=
  Iff.rfl

/-- The type of `ε`-balanced `k`-partitions of `G` (state space of Reversible ReCom). -/
abbrev BalancedPartition (G : SimpleGraph V) (k : ℕ) (ε : ℝ) : Type _ :=
  {P : GraphPartition G k // P.IsEpsBalanced ε}

/-- Two vertex subsets `A, B` are **adjacent** in `G` if some edge of `G` has one endpoint in `A`
and one in `B`. -/
def PartsAdjacent (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ B, G.Adj u v

omit [Fintype V] [DecidableEq V] in
theorem partsAdjacent_iff (G : SimpleGraph V) (A B : Finset V) :
    PartsAdjacent G A B ↔ ∃ u ∈ A, ∃ v ∈ B, G.Adj u v := Iff.rfl

/-- The number of edges `E(A, B)` of `G` crossing between disjoint sets `A` and `B`. -/
noncomputable def cutEdgeCount (G : SimpleGraph V) (A B : Finset V) : ℕ := by
  classical
  exact #(Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2)

theorem cutEdgeCount_pos_of_partsAdjacent {G : SimpleGraph V} {A B : Finset V}
    (h : PartsAdjacent G A B) : 0 < cutEdgeCount G A B := by
  classical
  rcases h with ⟨u, hu, v, hv, huv⟩
  rw [cutEdgeCount]
  exact Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, huv⟩⟩

omit [Fintype V] in
/-- If `G[A]` and `G[B]` are connected and `A` is adjacent to `B` in `G`, then `G[A ∪ B]` is
connected. -/
theorem connected_union_of_partsAdjacent {G : SimpleGraph V} {A B : Finset V}
    (hA : (G.induce (A : Set V)).Connected) (hB : (G.induce (B : Set V)).Connected)
    (hadj : PartsAdjacent G A B) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Connected := by
  rcases hadj with ⟨u₀, hu₀, v₀, hv₀, huv₀⟩
  have hu₀AB : u₀ ∈ ((A ∪ B : Finset V) : Set V) :=
    Finset.mem_coe.mpr (Finset.mem_union_left B hu₀)
  have hv₀AB : v₀ ∈ ((A ∪ B : Finset V) : Set V) :=
    Finset.mem_coe.mpr (Finset.mem_union_right A hv₀)
  have : Nonempty ((A ∪ B : Finset V) : Set V) := ⟨⟨u₀, hu₀AB⟩⟩
  have hbridge : (G.induce ((A ∪ B : Finset V) : Set V)).Reachable ⟨u₀, hu₀AB⟩ ⟨v₀, hv₀AB⟩ :=
    SimpleGraph.Adj.reachable huv₀
  let hincA : G.induce (A : Set V) →g G.induce ((A ∪ B : Finset V) : Set V) :=
    { toFun := fun x => ⟨x.1, Finset.mem_coe.mpr (Finset.mem_union_left B (Finset.mem_coe.mp x.2))⟩
      map_rel' := fun h => h }
  let hincB : G.induce (B : Set V) →g G.induce ((A ∪ B : Finset V) : Set V) :=
    { toFun := fun x => ⟨x.1, Finset.mem_coe.mpr (Finset.mem_union_right A (Finset.mem_coe.mp x.2))⟩
      map_rel' := fun h => h }
  have hreach : ∀ x : ((A ∪ B : Finset V) : Set V),
      (G.induce ((A ∪ B : Finset V) : Set V)).Reachable ⟨u₀, hu₀AB⟩ x := by
    intro ⟨x, hx⟩
    rw [Finset.mem_coe, Finset.mem_union] at hx
    rcases hx with hxA | hxB
    · exact (hA.preconnected ⟨u₀, Finset.mem_coe.mpr hu₀⟩ ⟨x, Finset.mem_coe.mpr hxA⟩).map hincA
    · exact hbridge.trans
        ((hB.preconnected ⟨v₀, Finset.mem_coe.mpr hv₀⟩ ⟨x, Finset.mem_coe.mpr hxB⟩).map hincB)
  exact SimpleGraph.Connected.mk fun x y => (hreach x).symm.trans (hreach y)

/-- **Spanning-tree partition weight** `∏_{i=1}^k τ(G[P_i])` (the unnormalized weight of a
`k`-partition under the spanning-tree distribution). -/
noncomputable def spanningTreePartitionWeight (G : SimpleGraph V) {k : ℕ}
    (P : GraphPartition G k) : ℕ :=
  ∏ A ∈ P.parts, #(simpleSpanningTrees (G.induce (A : Set V)))

/-- **Conjecture 1.1 (Charikar, Liu, Liu, and Vuong 2022)** (`main.tex:53-55`), stated as a `Prop`
(not an axiom): for fixed `k ≥ 1`, on the `m × n` grid graph with `k ∣ m * n`, the proportion of
`0`-balanced (exact) `k`-partitions under the spanning-tree distribution is at least
`1 / poly(m, n)`. -/
def charikarLiuLiuVuongConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → k ∣ m * n →
        let G := squareGridGraph m n
        (C / ((m + n : ℝ) ^ d)) *
            (∑ P : GraphPartition G k, (spanningTreePartitionWeight G P : ℝ)) ≤
          ∑ P ∈ @Finset.filter _ (fun P : GraphPartition G k => P.IsEpsBalanced 0)
              (Classical.decPred _) Finset.univ,
            (spanningTreePartitionWeight G P : ℝ)

end GraphPartitions

section ReversibleReCom

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper extracting the two distinct elements of a 2-element finset `pair` with `pair.card = 2`.
-/
private noncomputable def extractPair {α : Type*} [DecidableEq α] (pair : Finset α)
    (h : pair.card = 2) :
    {p : α × α // p.1 ≠ p.2 ∧ pair = {p.1, p.2}} := by
  have hex : ∃ a b : α, a ≠ b ∧ pair = {a, b} := Finset.card_eq_two.mp h
  let a := Classical.choose hex
  let b := Classical.choose (Classical.choose_spec hex)
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  exact ⟨(a, b), hspec⟩

/-- Helper characterizing equality of unordered pairs of distinct elements. -/
private theorem pair_eq_pair_iff {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

/-- Outer measure of a `PMF.bind` equals the expectation of the inner outer measure. -/
private theorem pmf_bind_toOuterMeasure {α β : Type*} (p : PMF α) (g : α → PMF β) (s : Set β) :
    (p.bind g).toOuterMeasure s = ∑' a, p a * (g a).toOuterMeasure s := by
  rw [PMF.toOuterMeasure_apply]
  trans ∑' b, ∑' a, p a * s.indicator (fun y => g a y) b
  · refine tsum_congr fun b => ?_
    by_cases hb : b ∈ s
    · simp [Set.indicator_of_mem hb, PMF.bind_apply]
    · simp [Set.indicator_of_notMem hb]
  · rw [tsum_comm]
    refine tsum_congr fun a => ?_
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_left]

/-- Predicate: a spanning tree `T` of `G[A ∪ B]` has an edge `s(u, v)` whose removal splits `T`
into two `ε`-balanced components `A'` and `B'` (Algorithm 2, line 6). -/
def HasBalancedCutEdge (k : ℕ) (ε : ℝ) (A B : Finset V)
    (T : SimpleGraph ((A ∪ B : Finset V) : Set V)) : Prop :=
  ∃ u v : ((A ∪ B : Finset V) : Set V),
    T.Adj u v ∧
    IsEpsBalancedPart k ε ((SimpleGraph.edgeSide T u v).map ⟨Subtype.val, Subtype.val_injective⟩) ∧
    IsEpsBalancedPart k ε ((SimpleGraph.edgeSide T v u).map ⟨Subtype.val, Subtype.val_injective⟩)

/-- Replacing an adjacent pair `{A, B}` in an `ε`-balanced `k`-partition `P` by the two sides
`A', B'` of an `ε`-balanced cut edge `s(u, v)` of a spanning tree `T` of `G[A ∪ B]` yields a valid
`ε`-balanced `k`-partition. -/
private noncomputable def replacePairPartition {G : SimpleGraph V} {k : ℕ} {ε : ℝ}
    (P : BalancedPartition G k ε) {A B : Finset V}
    (hA : A ∈ P.1.parts) (hB : B ∈ P.1.parts) (hAB : A ≠ B)
    {T : SimpleGraph ((A ∪ B : Finset V) : Set V)}
    (hTle : T ≤ G.induce ((A ∪ B : Finset V) : Set V)) (hT : T.IsTree)
    {u v : ((A ∪ B : Finset V) : Set V)} (huv : T.Adj u v)
    (hbal1 : IsEpsBalancedPart k ε
      ((SimpleGraph.edgeSide T u v).map ⟨Subtype.val, Subtype.val_injective⟩))
    (hbal2 : IsEpsBalancedPart k ε
      ((SimpleGraph.edgeSide T v u).map ⟨Subtype.val, Subtype.val_injective⟩)) :
    BalancedPartition G k ε := by
  let S₁ : Finset ((A ∪ B : Finset V) : Set V) := SimpleGraph.edgeSide T u v
  let S₂ : Finset ((A ∪ B : Finset V) : Set V) := SimpleGraph.edgeSide T v u
  let A' : Finset V := S₁.map ⟨Subtype.val, Subtype.val_injective⟩
  let B' : Finset V := S₂.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS₂ : S₂ = S₁ᶜ := SimpleGraph.edgeSide_swap hT huv
  have hA'ne : A'.Nonempty := ⟨u.1, Finset.mem_map.mpr ⟨u, SimpleGraph.mem_edgeSide_self u v, rfl⟩⟩
  have hB'ne : B'.Nonempty := ⟨v.1, Finset.mem_map.mpr ⟨v, SimpleGraph.mem_edgeSide_self v u, rfl⟩⟩
  have hA'B'_disj : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨b, hb, hab⟩
    have hab' : a = b := Subtype.ext hab.symm
    subst hab'
    rw [hS₂] at hb
    exact Finset.disjoint_left.mp disjoint_compl_right ha hb
  have hA'neB' : A' ≠ B' := fun h => by
    rcases hA'ne with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hA'B'_disj hx (h ▸ hx)
  have hA'B'_union : A' ∪ B' = A ∪ B := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩; exact Finset.mem_coe.mp a.2
      · rcases Finset.mem_map.mp h2 with ⟨b, _, rfl⟩; exact Finset.mem_coe.mp b.2
    · intro hx
      let y : ((A ∪ B : Finset V) : Set V) := ⟨x, Finset.mem_coe.mpr hx⟩
      by_cases hy : y ∈ S₁
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨y, (SimpleGraph.mem_edgeSide_swap hT huv y).mpr hy, rfl⟩)
  let rest : Finset (Finset V) := (P.1.parts.erase A).erase B
  have hrest_disj : ∀ Q ∈ rest, Disjoint Q (A ∪ B) := by
    intro Q hQ
    have hQneB : Q ≠ B := (Finset.mem_erase.mp hQ).1
    have hQ' := Finset.mem_erase.mp (Finset.mem_erase.mp hQ).2
    have hQneA : Q ≠ A := hQ'.1
    have hQp : Q ∈ P.1.parts := hQ'.2
    exact Finset.disjoint_union_right.mpr
      ⟨P.1.pairwiseDisjoint hQp hA hQneA, P.1.pairwiseDisjoint hQp hB hQneB⟩
  have hA'_notMem_rest : A' ∉ rest := by
    intro h
    rcases hA'ne with ⟨x, hx⟩
    exact Finset.disjoint_left.mp (hrest_disj A' h) hx
      (hA'B'_union ▸ Finset.mem_union_left _ hx)
  have hB'_notMem_rest : B' ∉ rest := by
    intro h
    rcases hB'ne with ⟨x, hx⟩
    exact Finset.disjoint_left.mp (hrest_disj B' h) hx
      (hA'B'_union ▸ Finset.mem_union_right _ hx)
  let newParts : Finset (Finset V) := insert A' (insert B' rest)
  have hcard : newParts.card = k := by
    have hB_in : B ∈ P.1.parts.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
    have hrest_card : rest.card + 2 = P.1.parts.card := by
      dsimp only [rest]
      have h1 := Finset.card_erase_add_one hB_in
      have h2 := Finset.card_erase_add_one hA
      omega
    rw [Finset.card_insert_of_notMem (by simp [hA'neB', hA'_notMem_rest]),
      Finset.card_insert_of_notMem hB'_notMem_rest]
    have := P.1.card_parts
    omega
  have hconn_side : ∀ (x y : ((A ∪ B : Finset V) : Set V)),
      (G.induce (((SimpleGraph.edgeSide T x y).map
        ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).Connected := by
    intro x y
    set SX := (SimpleGraph.edgeSide T x y).map ⟨Subtype.val, Subtype.val_injective⟩
    have hxSX : x.1 ∈ (SX : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, SimpleGraph.mem_edgeSide_self x y, rfl⟩)
    have : Nonempty (SX : Set V) := ⟨⟨x.1, hxSX⟩⟩
    have hreach : ∀ z : (SX : Set V), (G.induce (SX : Set V)).Reachable ⟨x.1, hxSX⟩ z := by
      intro ⟨z, hz⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hz) with ⟨z', hz', rfl⟩
      have hwalk := SimpleGraph.mem_edgeSide.mp hz'
      rw [SimpleGraph.reachable_iff_reflTransGen] at hwalk
      have hlift : ∀ a : ((A ∪ B : Finset V) : Set V),
          Relation.ReflTransGen (T.deleteEdges {s(x, y)}).Adj x a →
          ∃ ha : a.1 ∈ (SX : Set V), (G.induce (SX : Set V)).Reachable ⟨x.1, hxSX⟩ ⟨a.1, ha⟩ := by
        intro a ha
        induction ha with
        | refl => exact ⟨hxSX, SimpleGraph.Reachable.refl _⟩
        | @tail b c hxb hbc ih =>
          rcases ih with ⟨hbSX, hreach_b⟩
          have hc_side : c ∈ SimpleGraph.edgeSide T x y :=
            SimpleGraph.mem_edgeSide.mpr
              ((by rw [SimpleGraph.reachable_iff_reflTransGen]; exact hxb :
                (T.deleteEdges {s(x, y)}).Reachable x b).trans hbc.reachable)
          have hcSX : c.1 ∈ (SX : Set V) :=
            Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨c, hc_side, rfl⟩)
          have hadjG : (G.induce (SX : Set V)).Adj ⟨b.1, hbSX⟩ ⟨c.1, hcSX⟩ :=
            hTle ((SimpleGraph.deleteEdges_le _) hbc)
          exact ⟨hcSX, hreach_b.trans hadjG.reachable⟩
      rcases hlift z' hwalk with ⟨_, hr⟩
      exact hr
    exact SimpleGraph.Connected.mk fun a b => (hreach a).symm.trans (hreach b)
  refine ⟨{
    parts := newParts
    card_parts := hcard
    pairwiseDisjoint := by
      intro X hX Y hY hne
      simp only [Finset.mem_coe, newParts, Finset.mem_insert] at hX hY
      rcases hX with rfl | rfl | hXr <;> rcases hY with rfl | rfl | hYr
      · exact absurd rfl hne
      · exact hA'B'_disj
      · exact (Finset.disjoint_of_subset_right (hA'B'_union ▸ Finset.subset_union_left)
          (hrest_disj Y hYr)).symm
      · exact hA'B'_disj.symm
      · exact absurd rfl hne
      · exact (Finset.disjoint_of_subset_right (hA'B'_union ▸ Finset.subset_union_right)
          (hrest_disj Y hYr)).symm
      · exact Finset.disjoint_of_subset_right (hA'B'_union ▸ Finset.subset_union_left)
          (hrest_disj X hXr)
      · exact Finset.disjoint_of_subset_right (hA'B'_union ▸ Finset.subset_union_right)
          (hrest_disj X hXr)
      · exact P.1.pairwiseDisjoint (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hXr))
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hYr)) hne
    biUnion_eq_univ := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, newParts, Finset.mem_insert]
      have hx : x ∈ P.1.parts.biUnion id := by rw [P.1.biUnion_eq_univ]; exact Finset.mem_univ x
      rcases Finset.mem_biUnion.mp hx with ⟨Q, hQ, hxQ⟩
      by_cases hQA : Q = A
      · subst hQA
        have hxAB : x ∈ A' ∪ B' := hA'B'_union.symm ▸ Finset.mem_union_left B hxQ
        rcases Finset.mem_union.mp hxAB with h1 | h2
        · exact ⟨A', Or.inl rfl, h1⟩
        · exact ⟨B', Or.inr (Or.inl rfl), h2⟩
      · by_cases hQB : Q = B
        · subst hQB
          have hxAB : x ∈ A' ∪ B' := hA'B'_union.symm ▸ Finset.mem_union_right A hxQ
          rcases Finset.mem_union.mp hxAB with h1 | h2
          · exact ⟨A', Or.inl rfl, h1⟩
          · exact ⟨B', Or.inr (Or.inl rfl), h2⟩
        · exact ⟨Q, Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hQB, Finset.mem_erase.mpr ⟨hQA, hQ⟩⟩)),
            hxQ⟩
    connected_part := by
      intro X hX
      simp only [newParts, Finset.mem_insert] at hX
      rcases hX with rfl | rfl | hXr
      · exact hconn_side u v
      · exact hconn_side v u
      · exact P.1.connected_part X (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hXr))
  }, ?_⟩
  intro X hX
  simp only [newParts, Finset.mem_insert] at hX
  rcases hX with rfl | rfl | hXr
  · exact hbal1
  · exact hbal2
  · exact P.2 X (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hXr))

/-- One-step proposal/acceptance PMF for a fixed chosen pair `{A, B}` and spanning tree `T` of
`G[A ∪ B]` in Reversible ReCom (Algorithm 2, lines 6–12). -/
private noncomputable def recomTreeStep {G : SimpleGraph V} {k : ℕ} {ε : ℝ}
    (P : BalancedPartition G k ε) {A B : Finset V}
    (hA : A ∈ P.1.parts) (hB : B ∈ P.1.parts) (hAB : A ≠ B)
    (T : SimpleGraph ((A ∪ B : Finset V) : Set V)) : PMF (BalancedPartition G k ε) := by
  classical
  exact if hT : T ≤ G.induce ((A ∪ B : Finset V) : Set V) ∧ T.IsTree then
    if hcut : HasBalancedCutEdge k ε A B T then
      let u := Classical.choose hcut
      let v := Classical.choose (Classical.choose_spec hcut)
      have hspec := Classical.choose_spec (Classical.choose_spec hcut)
      let A' : Finset V :=
        (SimpleGraph.edgeSide T u v).map ⟨Subtype.val, Subtype.val_injective⟩
      let B' : Finset V :=
        (SimpleGraph.edgeSide T v u).map ⟨Subtype.val, Subtype.val_injective⟩
      let P' := replacePairPartition P hA hB hAB hT.1 hT.2 hspec.1 hspec.2.1 hspec.2.2
      let c : ℕ := cutEdgeCount G A' B'
      have hc_pos : 1 ≤ c := cutEdgeCount_pos_of_partsAdjacent
        ⟨u.1, Finset.mem_map.mpr ⟨u, SimpleGraph.mem_edgeSide_self u v, rfl⟩,
         v.1, Finset.mem_map.mpr ⟨v, SimpleGraph.mem_edgeSide_self v u, rfl⟩,
         hT.1 hspec.1⟩
      let p : NNReal := ((c : NNReal))⁻¹
      have hp1 : p ≤ 1 := by
        have hc1 : (1 : NNReal) ≤ (c : NNReal) := Nat.one_le_cast.mpr hc_pos
        exact inv_le_one_of_one_le₀ hc1
      (coinPMF p hp1).bind fun acc => if acc then PMF.pure P' else PMF.pure P
    else
      PMF.pure P
  else
    PMF.pure P

/-- **Algorithm 2 (`alg:recom`, Cannon–Duchin–Randall–Rule 2022)**: the **Reversible ReCom**
Markov chain on `ε`-balanced `k`-partitions of `G` (`k ≥ 2`).

At each step from state `P`:
1. Select an unordered pair `{A, B} ∈ P.parts.powersetCard 2` uniformly at random.
2. If `A` and `B` are not adjacent in `G`, return `P` unchanged.
3. Otherwise sample a uniform spanning tree `T` of `G[A ∪ B]`.
4. If `T` has an `ε`-balanced cut edge `e` splitting `T` into `A', B'`, accept the replacement
   with probability `1 / E(A', B')`; otherwise return `P` unchanged. -/
noncomputable def reversibleReComChain (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) :
    Cslib.Probability.MarkovChain (BalancedPartition G k ε) where
  step P := by
    classical
    exact
      have hne : (P.1.parts.powersetCard 2).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by rw [P.1.card_parts]; exact hk)
    (Cslib.Probability.PMF.uniformOfFinset (P.1.parts.powersetCard 2) hne).bind fun pair =>
      if hpair : pair ∈ P.1.parts.powersetCard 2 then
        let hcard := (Finset.mem_powersetCard.mp hpair).2
        let hsub := (Finset.mem_powersetCard.mp hpair).1
        let ab := extractPair pair hcard
        let A := ab.1.1
        let B := ab.1.2
        have hA : A ∈ P.1.parts := hsub (by rw [ab.2.2]; exact Finset.mem_insert_self A {B})
        have hB : B ∈ P.1.parts :=
          hsub (by rw [ab.2.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
        if hadj : PartsAdjacent G A B then
          have hconn : (G.induce ((A ∪ B : Finset V) : Set V)).Connected :=
            connected_union_of_partsAdjacent (P.1.connected_part A hA) (P.1.connected_part B hB)
              hadj
          (simpleUniformSpanningTreePMF hconn).bind fun T =>
            recomTreeStep P hA hB ab.2.1 T
        else
          PMF.pure P
      else
        PMF.pure P

/-- One-step **escape probability** of a Markov chain `M` from state `x`: `ℙ[X₁ ≠ x | X₀ = x]`. -/
noncomputable def escapeProb {S : Type*} (M : Cslib.Probability.MarkovChain S) (x : S) : ℝ :=
  ((M x).toOuterMeasure {y | y ≠ x}).toReal

/-- **Expected number of steps** for a Markov chain `M` starting at `x` to leave state `x`:
`𝔼_x[τ_leave] = ∑' t : ℕ, ℙ_x[τ_leave > t] = ∑' t : ℕ, (M x x)^t ∈ ℝ≥0∞`. -/
noncomputable def expectedStepsToLeave {S : Type*} (M : Cslib.Probability.MarkovChain S)
    (x : S) : ENNReal :=
  ∑' t : ℕ, (M x x) ^ t

/-- The expected number of steps to leave state `x` equals the reciprocal `(1 - M x x)⁻¹` of the
one-step escape probability. -/
theorem expectedStepsToLeave_eq_inv_escapeProb {S : Type*}
    (M : Cslib.Probability.MarkovChain S) (x : S) :
    expectedStepsToLeave M x = ((M x).toOuterMeasure {y | y ≠ x})⁻¹ := by
  rw [expectedStepsToLeave, ENNReal.tsum_geometric]
  congr 1
  have hcomp : ({y : S | y ≠ x} : Set S) = ({x} : Set S)ᶜ := by ext y; simp
  have hadd := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal (M x) {x}
  rw [PMF.toOuterMeasure_apply_singleton, ← hcomp] at hadd
  have hfin : M x x ≠ ⊤ := PMF.apply_ne_top (M x) x
  exact (ENNReal.eq_sub_of_add_eq hfin (by rw [add_comm]; exact hadd)).symm

/-- If the one-step escape probability from `x` is at most `q > 0`, then the expected number of
steps to leave `x` is at least `q⁻¹`. -/
theorem expectedStepsToLeave_ge_of_escapeProb_le {S : Type*}
    (M : Cslib.Probability.MarkovChain S) (x : S) {q : ℝ} (hq : 0 < q)
    (hle : escapeProb M x ≤ q) :
    ENNReal.ofReal q⁻¹ ≤ expectedStepsToLeave M x := by
  rw [expectedStepsToLeave_eq_inv_escapeProb]
  have hle' : (M x).toOuterMeasure {y | y ≠ x} ≤ ENNReal.ofReal q := by
    have hfin : (M x).toOuterMeasure {y | y ≠ x} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc (M x).toOuterMeasure {y | y ≠ x} ≤ (M x).toOuterMeasure Set.univ :=
            MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
        _ = 1 := by
          rw [PMF.toOuterMeasure_apply]
          simpa only [Set.indicator_univ] using (M x).tsum_coe
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hle
  rw [ENNReal.ofReal_inv_of_pos hq]
  exact ENNReal.inv_le_inv.mpr hle'

/-- Transfer of Corollary 7 (`cor:no-balanced-cut`) across a graph isomorphism
`G[A ∪ B] ≃g H.graph`: when `|A| = |B| = |V| / 3` and `3 ∣ |V|`, the probability that a uniform
spanning tree of `G[A ∪ B]` has an `ε`-balanced cut edge (with respect to target district size
`|V| / 3`) is at most `2 * (8 / 9)^⌊m / 2⌋`. -/
theorem prob_hasBalancedCutEdge_le_of_iso_highway
    {G : SimpleGraph V} {W : Type*} [Fintype W] [DecidableEq W]
    {m : ℕ} {ε : ℝ} (H : HighwayGraph W m ε)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hdiv : 3 ∣ Fintype.card V)
    (hcardA : A.card = Fintype.card V / 3) (hcardB : B.card = Fintype.card V / 3)
    (hconn : (G.induce ((A ∪ B : Finset V) : Set V)).Connected)
    (eIso : G.induce ((A ∪ B : Finset V) : Set V) ≃g H.graph) :
    ((simpleUniformSpanningTreePMF hconn).toOuterMeasure
      {T | HasBalancedCutEdge 3 ε A B T}).toReal ≤
      2 * ((8 : ℝ) / 9) ^ (m / 2) := by
  classical
  set G_AB := G.induce ((A ∪ B : Finset V) : Set V)
  have hcard_eq : Fintype.card ((A ∪ B : Finset V) : Set V) = Fintype.card W :=
    Fintype.card_congr eIso.toEquiv
  have hcard_coe_set : Fintype.card ((A ∪ B : Finset V) : Set V) = (A ∪ B).card := by
    simp
  have hcard_AB : (A ∪ B).card = 2 * (Fintype.card V / 3) := by
    rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB]; omega
  have hcardW : (Fintype.card W : ℝ) = 2 * ((Fintype.card V : ℝ) / 3) := by
    rw [← hcard_eq, hcard_coe_set, hcard_AB]
    rcases hdiv with ⟨q, hq⟩
    rw [hq]
    have hq3 : (3 * q) / 3 = q := Nat.mul_div_right q (by decide)
    rw [hq3]
    push_cast
    ring
  -- Transport spanning trees along `eIso`
  let mapTree (T : SimpleGraph ((A ∪ B : Finset V) : Set V)) : SimpleGraph W :=
    T.map eIso.toEquiv.toEmbedding
  have hmap_adj : ∀ T x y, (mapTree T).Adj (eIso x) (eIso y) ↔ T.Adj x y := by
    intro T x y
    simp only [mapTree, SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      exact (eIso.injective ha ▸ eIso.injective hb ▸ hab)
    · intro h; exact ⟨x, y, h, rfl, rfl⟩
  have hmap_tree : ∀ T ∈ simpleSpanningTrees G_AB, mapTree T ∈ simpleSpanningTrees H.graph := by
    intro T hT
    rcases mem_simpleSpanningTrees.mp hT with ⟨hTle, hTtree⟩
    refine mem_simpleSpanningTrees.mpr ⟨?_, ?_⟩
    · intro x y hxy
      have hxy' := (hmap_adj T (eIso.symm x) (eIso.symm y)).mp (by simpa using hxy)
      have := eIso.map_rel_iff.mpr (hTle hxy')
      simpa using this
    · let isoT : T ≃g mapTree T :=
        { toEquiv := eIso.toEquiv
          map_rel_iff' := by intro x y; exact hmap_adj T x y }
      exact ⟨isoT.connected_iff.mp hTtree.connected, by
        intro w p hp
        have hpre := hTtree.isAcyclic (p.map isoT.symm.toHom)
        exact hpre (hp.map isoT.symm.injective)⟩
  have hmap_inj : Function.Injective mapTree := by
    intro T₁ T₂ hEq
    ext x y
    rw [← hmap_adj T₁ x y, ← hmap_adj T₂ x y, hEq]
  have hcard_trees : #(simpleSpanningTrees G_AB) = #(simpleSpanningTrees H.graph) := by
    refine Finset.card_bij (fun T _ => mapTree T) hmap_tree (fun _ _ _ _ h => hmap_inj h) ?_
    intro T' hT'
    rcases mem_simpleSpanningTrees.mp hT' with ⟨hT'le, hT'tree⟩
    let T : SimpleGraph ((A ∪ B : Finset V) : Set V) := T'.map eIso.symm.toEquiv.toEmbedding
    have hmapT : mapTree T = T' := by
      ext x y
      simp only [mapTree, T, SimpleGraph.map_adj]
      constructor
      · rintro ⟨a, b, ⟨c, d, hcd, rfl, rfl⟩, ha, hb⟩
        simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
          RelIso.apply_symm_apply] at ha hb
        exact ha ▸ hb ▸ hcd
      · intro hxy
        exact ⟨eIso.symm x, eIso.symm y, ⟨x, y, hxy, rfl, rfl⟩,
          by simp, by simp⟩
    refine ⟨T, mem_simpleSpanningTrees.mpr ⟨?_, ?_⟩, hmapT⟩
    · intro x y hxy
      have hxy' : T'.Adj (eIso x) (eIso y) := by rw [← hmapT, hmap_adj]; exact hxy
      exact eIso.map_rel_iff.mp (hT'le hxy')
    · let isoT : T' ≃g T :=
        { toEquiv := eIso.symm.toEquiv
          map_rel_iff' := by
            intro x y
            have := hmap_adj T (eIso.symm x) (eIso.symm y)
            simpa [hmapT] using this.symm }
      exact ⟨isoT.connected_iff.mp hT'tree.connected, by
        intro w p hp
        exact hT'tree.isAcyclic (p.map isoT.symm.toHom) (hp.map isoT.symm.injective)⟩
  have hmap_cut : ∀ T ∈ simpleSpanningTrees G_AB,
      HasBalancedCutEdge 3 ε A B T → H.AdmitsEpsBalancedCut (mapTree T) := by
    intro T _ ⟨u, v, huv, hbal1, _⟩
    rw [HighwayGraph.admitsEpsBalancedCut_iff]
    refine ⟨eIso u, eIso v, (hmap_adj T u v).mpr huv, ?_⟩
    have hside_card : (SimpleGraph.edgeSide (mapTree T) (eIso u) (eIso v)).card =
        ((SimpleGraph.edgeSide T u v).map ⟨Subtype.val, Subtype.val_injective⟩).card := by
      rw [Finset.card_map]
      refine Finset.card_bij (fun x _ => eIso.symm x) ?_ (fun _ _ _ _ h => eIso.symm.injective h) ?_
      · intro x hx
        rw [SimpleGraph.mem_edgeSide] at hx ⊢
        let isoDel : (mapTree T).deleteEdges {s(eIso u, eIso v)} →g T.deleteEdges {s(u, v)} :=
          { toFun := eIso.symm
            map_rel' := by
              intro a b hab
              rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab ⊢
              refine ⟨(hmap_adj T _ _).mp (by simpa using hab.1), fun h => hab.2 ?_⟩
              have := congr_arg (Sym2.map eIso) h
              simpa using this }
        have := hx.map isoDel
        simpa [isoDel] using this
      · intro x hx
        refine ⟨eIso x, ?_, by simp⟩
        rw [SimpleGraph.mem_edgeSide] at hx ⊢
        let isoDel : T.deleteEdges {s(u, v)} →g (mapTree T).deleteEdges {s(eIso u, eIso v)} :=
          { toFun := eIso
            map_rel' := by
              intro a b hab
              rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab ⊢
              refine ⟨(hmap_adj T a b).mpr hab.1, fun h => hab.2 ?_⟩
              have := congr_arg (Sym2.map eIso.symm) h
              simpa using this }
        exact hx.map isoDel
    rw [HighwayGraph.isEpsBalancedTwoPartition_iff, hside_card, hcardW]
    rw [IsEpsBalancedPart, abs_le] at hbal1
    have hε : 0 ≤ ε := H.eps_nonneg
    have hV : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    constructor <;> nlinarith
  have hcard_cut_le :
      #((simpleSpanningTrees G_AB).filter fun T => HasBalancedCutEdge 3 ε A B T) ≤
        #((simpleSpanningTrees H.graph).filter fun T' => H.AdmitsEpsBalancedCut T') := by
    refine Finset.card_le_card_of_injOn mapTree ?_ (fun _ _ _ _ h => hmap_inj h)
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTst, hTcut⟩
    exact Finset.mem_filter.mpr ⟨hmap_tree T hTst, hmap_cut T hTst hTcut⟩
  rw [simpleUniformSpanningTreePMF_toOuterMeasure_toReal]
  have hHbound := H.prob_admitsEpsBalancedCut_le
  rw [simpleUniformSpanningTreePMF_toOuterMeasure_toReal] at hHbound
  have hpos : (0 : ℝ) ≤ (#(simpleSpanningTrees H.graph) : ℝ) := Nat.cast_nonneg _
  rw [hcard_trees]
  calc (#((simpleSpanningTrees G_AB).filter fun T => HasBalancedCutEdge 3 ε A B T) : ℝ) /
        (#(simpleSpanningTrees H.graph) : ℝ)
      ≤ (#((simpleSpanningTrees H.graph).filter fun T' => H.AdmitsEpsBalancedCut T') : ℝ) /
          (#(simpleSpanningTrees H.graph) : ℝ) := by
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_cut_le) hpos
    _ ≤ 2 * ((8 : ℝ) / 9) ^ (m / 2) := hHbound

/-- **3-partition stall theorem (Section 6, `main.tex:309-313`)**:
For an `ε`-balanced 3-partition `P = {R₁, R₂, R₃}` of `G` with equal piece sizes `|V| / 3`
(`3 ∣ |V|`), if `R₁` and `R₃` are non-adjacent while both `G[R₁ ∪ R₂]` and `G[R₂ ∪ R₃]` are
isomorphic to highway graphs of parameter `(m, ε)`, then Reversible ReCom escapes `P` with
probability at most `(4 / 3) * (8 / 9)^⌊m / 2⌋`. -/
theorem escapeProb_reversibleReCom_le_of_two_highways
    {G : SimpleGraph V} {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂]
    {m : ℕ} {ε : ℝ} (H₁ : HighwayGraph W₁ m ε) (H₂ : HighwayGraph W₂ m ε)
    (P : BalancedPartition G 3 ε)
    {R₁ R₂ R₃ : Finset V} (hparts : P.1.parts = {R₁, R₂, R₃})
    (h12 : R₁ ≠ R₂) (h13 : R₁ ≠ R₃) (h23 : R₂ ≠ R₃)
    (hdiv : 3 ∣ Fintype.card V)
    (hcard₁ : R₁.card = Fintype.card V / 3) (hcard₂ : R₂.card = Fintype.card V / 3)
    (hcard₃ : R₃.card = Fintype.card V / 3)
    (hno13 : ¬PartsAdjacent G R₁ R₃)
    (hiso12 : G.induce ((R₁ ∪ R₂ : Finset V) : Set V) ≃g H₁.graph)
    (hiso23 : G.induce ((R₂ ∪ R₃ : Finset V) : Set V) ≃g H₂.graph) :
    escapeProb (reversibleReComChain G 3 (by decide) ε) P ≤
      (4 / 3 : ℝ) * ((8 : ℝ) / 9) ^ (m / 2) := by
  classical
  set M := reversibleReComChain G 3 (by decide) ε
  have hpairSet : P.1.parts.powersetCard 2 = {{R₁, R₂}, {R₁, R₃}, {R₂, R₃}} := by
    rw [hparts]
    ext s
    simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
      have ha := hsub (Finset.mem_insert_self a {b})
      have hb := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab ⊢
      · exact absurd rfl hab
      · left; rfl
      · right; left; rfl
      · left; exact Finset.pair_comm R₂ R₁
      · exact absurd rfl hab
      · right; right; rfl
      · right; left; exact Finset.pair_comm R₃ R₁
      · right; right; exact Finset.pair_comm R₃ R₂
      · exact absurd rfl hab
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair h12⟩
      · exact ⟨fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair h13⟩
      · exact ⟨fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair h23⟩
  have hpairNe1 : ({R₁, R₂} : Finset (Finset V)) ≠ {R₁, R₃} := fun h => by
    have : R₂ ∈ ({R₁, R₃} : Finset (Finset V)) := h ▸ (by simp)
    simp [h12.symm, h23] at this
  have hpairNe2 : ({R₁, R₂} : Finset (Finset V)) ≠ {R₂, R₃} := fun h => by
    have : R₁ ∈ ({R₂, R₃} : Finset (Finset V)) := h ▸ (by simp)
    simp [h12, h13] at this
  have hpairNe3 : ({R₁, R₃} : Finset (Finset V)) ≠ {R₂, R₃} := fun h => by
    have : R₁ ∈ ({R₂, R₃} : Finset (Finset V)) := h ▸ (by simp)
    simp [h12, h13] at this
  have hpairCard : (P.1.parts.powersetCard 2).card = 3 := by
    rw [hpairSet, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hpairNe3]
    · simp [hpairNe1, hpairNe2]
  -- Helper: for any tree `T`, `recomTreeStep` escapes `P` with probability `≤ 1` if
  -- `HasBalancedCutEdge`,
  -- and `0` otherwise.
  have htree_esc : ∀ (A B : Finset V) (hA : A ∈ P.1.parts) (hB : B ∈ P.1.parts) (hAB : A ≠ B)
      (T : SimpleGraph ((A ∪ B : Finset V) : Set V)),
      ((recomTreeStep P hA hB hAB T).toOuterMeasure {Q | Q ≠ P}).toReal ≤
        if HasBalancedCutEdge 3 ε A B T then 1 else 0 := by
    intro A B hA hB hAB T
    by_cases hcut : HasBalancedCutEdge 3 ε A B T
    · simp only [hcut, ↓reduceIte]
      have hle : (recomTreeStep P hA hB hAB T).toOuterMeasure {Q | Q ≠ P} ≤ 1 := by
        calc _ ≤ (recomTreeStep P hA hB hAB T).toOuterMeasure Set.univ :=
              MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
          _ = 1 := by
            rw [PMF.toOuterMeasure_apply]
            simpa only [Set.indicator_univ] using (recomTreeStep P hA hB hAB T).tsum_coe
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    · simp only [hcut, ↓reduceIte]
      have hpure : recomTreeStep P hA hB hAB T = PMF.pure P := by
        unfold recomTreeStep
        split_ifs <;> rfl
      rw [hpure]
      have hzero : (PMF.pure P).toOuterMeasure {Q | Q ≠ P} = 0 := by
        rw [PMF.toOuterMeasure_pure_apply]
        simp
      simp [hzero]
  -- Evaluate `escapeProb M P` as the average over the 3 pairs in `P.1.parts.powersetCard 2`.
  have hstep_def : M P =
      (Cslib.Probability.PMF.uniformOfFinset (P.1.parts.powersetCard 2)
        (Finset.powersetCard_nonempty.mpr (by rw [P.1.card_parts]; decide))).bind
        (fun pair =>
          if hpair : pair ∈ P.1.parts.powersetCard 2 then
            let hcard := (Finset.mem_powersetCard.mp hpair).2
            let hsub := (Finset.mem_powersetCard.mp hpair).1
            let ab := extractPair pair hcard
            let A := ab.1.1
            let B := ab.1.2
            have hA : A ∈ P.1.parts := hsub (by rw [ab.2.2]; exact Finset.mem_insert_self A {B})
            have hB : B ∈ P.1.parts :=
              hsub (by rw [ab.2.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
            if hadj : PartsAdjacent G A B then
              have hconn : (G.induce ((A ∪ B : Finset V) : Set V)).Connected :=
                connected_union_of_partsAdjacent (P.1.connected_part A hA)
                  (P.1.connected_part B hB) hadj
              (simpleUniformSpanningTreePMF hconn).bind fun T =>
                recomTreeStep P hA hB ab.2.1 T
            else
              PMF.pure P
          else
            PMF.pure P) := rfl
  let fPair (pair : Finset (Finset V)) : PMF (BalancedPartition G 3 ε) :=
    if hpair : pair ∈ P.1.parts.powersetCard 2 then
      let hcard := (Finset.mem_powersetCard.mp hpair).2
      let hsub := (Finset.mem_powersetCard.mp hpair).1
      let ab := extractPair pair hcard
      let A := ab.1.1
      let B := ab.1.2
      have hA : A ∈ P.1.parts := hsub (by rw [ab.2.2]; exact Finset.mem_insert_self A {B})
      have hB : B ∈ P.1.parts :=
        hsub (by rw [ab.2.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
      if hadj : PartsAdjacent G A B then
        have hconn : (G.induce ((A ∪ B : Finset V) : Set V)).Connected :=
          connected_union_of_partsAdjacent (P.1.connected_part A hA)
            (P.1.connected_part B hB) hadj
        (simpleUniformSpanningTreePMF hconn).bind fun T =>
          recomTreeStep P hA hB ab.2.1 T
      else
        PMF.pure P
    else
      PMF.pure P
  have hfPair_le : ∀ (pair : Finset (Finset V)) (hpair : pair ∈ P.1.parts.powersetCard 2),
      ((fPair pair).toOuterMeasure {Q | Q ≠ P}).toReal ≤
        if pair = {R₁, R₃} then 0 else 2 * ((8 : ℝ) / 9) ^ (m / 2) := by
    intro pair hpair
    dsimp only [fPair]
    simp only [hpair, ↓reduceDIte]
    set hcard := (Finset.mem_powersetCard.mp hpair).2
    set hsub := (Finset.mem_powersetCard.mp hpair).1
    set ab := extractPair pair hcard
    set A := ab.1.1
    set B := ab.1.2
    have hpair_eq : pair = {A, B} := ab.2.2
    have hAB : A ≠ B := ab.2.1
    have hA : A ∈ P.1.parts := hsub (by rw [hpair_eq]; exact Finset.mem_insert_self A {B})
    have hB : B ∈ P.1.parts := hsub (by rw [hpair_eq]; simp)
    have hdisjAB : Disjoint A B := P.1.pairwiseDisjoint hA hB hAB
    have hmem3 : pair = {R₁, R₂} ∨ pair = {R₁, R₃} ∨ pair = {R₂, R₃} := by
      rw [hpairSet] at hpair
      simpa using hpair
    rcases hmem3 with hEq12 | hEq13 | hEq23
    · have hne13 : pair ≠ {R₁, R₃} := hEq12 ▸ hpairNe1
      simp only [hne13, ↓reduceIte]
      split_ifs with hadj
      · have hunion : A ∪ B = R₁ ∪ R₂ := by
          have : ({A, B} : Finset (Finset V)) = {R₁, R₂} := hpair_eq.symm.trans hEq12
          rcases (pair_eq_pair_iff hAB h12).mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Finset.union_comm _ _
        have hcards : A.card = Fintype.card V / 3 ∧ B.card = Fintype.card V / 3 := by
          have : ({A, B} : Finset (Finset V)) = {R₁, R₂} := hpair_eq.symm.trans hEq12
          rcases (pair_eq_pair_iff hAB h12).mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hcard₁, hcard₂⟩
          · exact ⟨hcard₂, hcard₁⟩
        have hiso : G.induce ((A ∪ B : Finset V) : Set V) ≃g H₁.graph := by
          rw [hunion]; exact hiso12
        set hconn := connected_union_of_partsAdjacent (P.1.connected_part A hA)
          (P.1.connected_part B hB) hadj
        have hstep_le :
            (((simpleUniformSpanningTreePMF hconn).bind
                (fun T => recomTreeStep P hA hB hAB T)).toOuterMeasure {Q | Q ≠ P}) ≤
              (simpleUniformSpanningTreePMF hconn).toOuterMeasure
                {T | HasBalancedCutEdge 3 ε A B T} := by
          rw [pmf_bind_toOuterMeasure, PMF.toOuterMeasure_apply]
          refine tsum_le_tsum (fun T => ?_)
          by_cases hcut : HasBalancedCutEdge 3 ε A B T
          · rw [Set.indicator_of_mem (show T ∈ {T | HasBalancedCutEdge 3 ε A B T} from hcut)]
            have hle1 : (recomTreeStep P hA hB hAB T).toOuterMeasure {Q | Q ≠ P} ≤ 1 := by
              calc _ ≤ (recomTreeStep P hA hB hAB T).toOuterMeasure Set.univ :=
                    MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
                _ = 1 := by
                  rw [PMF.toOuterMeasure_apply]
                  simpa only [Set.indicator_univ] using (recomTreeStep P hA hB hAB T).tsum_coe
            calc (simpleUniformSpanningTreePMF hconn) T *
                    (recomTreeStep P hA hB hAB T).toOuterMeasure {Q | Q ≠ P}
                ≤ (simpleUniformSpanningTreePMF hconn) T * 1 := by gcongr
              _ = (simpleUniformSpanningTreePMF hconn) T := mul_one _
          · rw [Set.indicator_of_notMem (show T ∉ {T | HasBalancedCutEdge 3 ε A B T} from hcut)]
            have hpure : recomTreeStep P hA hB hAB T = PMF.pure P := by
              unfold recomTreeStep
              split_ifs <;> rfl
            rw [hpure]
            have hzero : (PMF.pure P).toOuterMeasure {Q | Q ≠ P} = 0 := by
              rw [PMF.toOuterMeasure_pure_apply]; simp
            simp [hzero]
        have hne_top :
            (simpleUniformSpanningTreePMF hconn).toOuterMeasure
              {T | HasBalancedCutEdge 3 ε A B T} ≠ ⊤ := by
          refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
          calc _ ≤ (simpleUniformSpanningTreePMF hconn).toOuterMeasure Set.univ :=
                MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
            _ = 1 := by
              rw [PMF.toOuterMeasure_apply]
              simpa only [Set.indicator_univ] using (simpleUniformSpanningTreePMF hconn).tsum_coe
        exact le_trans (ENNReal.toReal_mono hne_top hstep_le)
          (prob_hasBalancedCutEdge_le_of_iso_highway H₁ hdisjAB hdiv hcards.1 hcards.2 hconn hiso)
      · have hzero : (PMF.pure P).toOuterMeasure {Q | Q ≠ P} = 0 := by
          rw [PMF.toOuterMeasure_pure_apply]; simp
        rw [hzero, ENNReal.toReal_zero]
        positivity
    · simp only [hEq13, ↓reduceIte]
      have hnot_adj : ¬PartsAdjacent G A B := by
        have : ({A, B} : Finset (Finset V)) = {R₁, R₃} := hpair_eq.symm.trans hEq13
        rcases (pair_eq_pair_iff hAB h13).mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hno13
        · rintro ⟨u, hu, v, hv, huv⟩
          exact hno13 ⟨v, hv, u, hu, huv.symm⟩
      dsimp only [A, B] at hnot_adj
      simp only [hnot_adj, ↓reduceDIte]
      have hzero : (PMF.pure P).toOuterMeasure {Q | Q ≠ P} = 0 := by
        rw [PMF.toOuterMeasure_pure_apply]; simp
      simp [hzero]
    · have hne13 : pair ≠ {R₁, R₃} := hEq23 ▸ hpairNe3.symm
      simp only [hne13, ↓reduceIte]
      split_ifs with hadj
      · have hunion : A ∪ B = R₂ ∪ R₃ := by
          have : ({A, B} : Finset (Finset V)) = {R₂, R₃} := hpair_eq.symm.trans hEq23
          rcases (pair_eq_pair_iff hAB h23).mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Finset.union_comm _ _
        have hcards : A.card = Fintype.card V / 3 ∧ B.card = Fintype.card V / 3 := by
          have : ({A, B} : Finset (Finset V)) = {R₂, R₃} := hpair_eq.symm.trans hEq23
          rcases (pair_eq_pair_iff hAB h23).mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hcard₂, hcard₃⟩
          · exact ⟨hcard₃, hcard₂⟩
        have hiso : G.induce ((A ∪ B : Finset V) : Set V) ≃g H₂.graph := by
          rw [hunion]; exact hiso23
        set hconn := connected_union_of_partsAdjacent (P.1.connected_part A hA)
          (P.1.connected_part B hB) hadj
        have hstep_le :
            (((simpleUniformSpanningTreePMF hconn).bind
                (fun T => recomTreeStep P hA hB hAB T)).toOuterMeasure {Q | Q ≠ P}) ≤
              (simpleUniformSpanningTreePMF hconn).toOuterMeasure
                {T | HasBalancedCutEdge 3 ε A B T} := by
          rw [pmf_bind_toOuterMeasure, PMF.toOuterMeasure_apply]
          refine tsum_le_tsum (fun T => ?_)
          by_cases hcut : HasBalancedCutEdge 3 ε A B T
          · rw [Set.indicator_of_mem (show T ∈ {T | HasBalancedCutEdge 3 ε A B T} from hcut)]
            have hle1 : (recomTreeStep P hA hB hAB T).toOuterMeasure {Q | Q ≠ P} ≤ 1 := by
              calc _ ≤ (recomTreeStep P hA hB hAB T).toOuterMeasure Set.univ :=
                    MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
                _ = 1 := by
                  rw [PMF.toOuterMeasure_apply]
                  simpa only [Set.indicator_univ] using (recomTreeStep P hA hB hAB T).tsum_coe
            calc (simpleUniformSpanningTreePMF hconn) T *
                    (recomTreeStep P hA hB hAB T).toOuterMeasure {Q | Q ≠ P}
                ≤ (simpleUniformSpanningTreePMF hconn) T * 1 := by gcongr
              _ = (simpleUniformSpanningTreePMF hconn) T := mul_one _
          · rw [Set.indicator_of_notMem (show T ∉ {T | HasBalancedCutEdge 3 ε A B T} from hcut)]
            have hpure : recomTreeStep P hA hB hAB T = PMF.pure P := by
              unfold recomTreeStep
              split_ifs <;> rfl
            rw [hpure]
            have hzero : (PMF.pure P).toOuterMeasure {Q | Q ≠ P} = 0 := by
              rw [PMF.toOuterMeasure_pure_apply]; simp
            simp [hzero]
        have hne_top :
            (simpleUniformSpanningTreePMF hconn).toOuterMeasure
              {T | HasBalancedCutEdge 3 ε A B T} ≠ ⊤ := by
          refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
          calc _ ≤ (simpleUniformSpanningTreePMF hconn).toOuterMeasure Set.univ :=
                MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
            _ = 1 := by
              rw [PMF.toOuterMeasure_apply]
              simpa only [Set.indicator_univ] using (simpleUniformSpanningTreePMF hconn).tsum_coe
        exact le_trans (ENNReal.toReal_mono hne_top hstep_le)
          (prob_hasBalancedCutEdge_le_of_iso_highway H₂ hdisjAB hdiv hcards.1 hcards.2 hconn hiso)
      · have hzero : (PMF.pure P).toOuterMeasure {Q | Q ≠ P} = 0 := by
          rw [PMF.toOuterMeasure_pure_apply]; simp
        rw [hzero, ENNReal.toReal_zero]
        positivity
  -- Sum over the 3 pairs in `P.1.parts.powersetCard 2`
  rw [escapeProb, hstep_def, pmf_bind_toOuterMeasure]
  rw [tsum_eq_sum (s := P.1.parts.powersetCard 2)]
  · rw [ENNReal.toReal_sum]
    · have hsum_le :
          ∑ pair ∈ P.1.parts.powersetCard 2,
              ((Cslib.Probability.PMF.uniformOfFinset (P.1.parts.powersetCard 2)
                (Finset.powersetCard_nonempty.mpr (by rw [P.1.card_parts]; decide)) pair) *
                (fPair pair).toOuterMeasure {Q | Q ≠ P}).toReal ≤
            ∑ pair ∈ P.1.parts.powersetCard 2,
              (1 / 3 : ℝ) * (if pair = {R₁, R₃} then 0 else 2 * ((8 : ℝ) / 9) ^ (m / 2)) := by
        refine Finset.sum_le_sum fun pair hpair => ?_
        rw [Cslib.Probability.PMF.uniformOfFinset_apply]
        simp only [hpair, ↓reduceIte, hpairCard, ENNReal.toReal_mul, ENNReal.toReal_inv, one_div]
        exact mul_le_mul_of_nonneg_left (hfPair_le pair hpair) (by positivity)
      have hrhs :
          ∑ pair ∈ P.1.parts.powersetCard 2,
              (1 / 3 : ℝ) * (if pair = {R₁, R₃} then 0 else 2 * ((8 : ℝ) / 9) ^ (m / 2)) =
            (4 / 3 : ℝ) * ((8 : ℝ) / 9) ^ (m / 2) := by
        rw [hpairSet, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · simp only [hpairNe1, hpairNe3.symm, ↓reduceIte]
          ring
        · simp [hpairNe3]
        · simp [hpairNe1, hpairNe2]
      exact hsum_le.trans_eq hrhs
    · intro pair _
      refine ENNReal.mul_ne_top (PMF.apply_ne_top _ pair) ?_
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc (fPair pair).toOuterMeasure {Q | Q ≠ P} ≤ (fPair pair).toOuterMeasure Set.univ :=
            MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
        _ = 1 := by
          rw [PMF.toOuterMeasure_apply]
          simpa only [Set.indicator_univ] using (fPair pair).tsum_coe
  · intro pair hpair
    simp [Cslib.Probability.PMF.uniformOfFinset_apply, hpair]

/-- Expected waiting-time corollary of `escapeProb_reversibleReCom_le_of_two_highways`:
`𝔼[steps to leave P] ≥ (3 / 4) * (9 / 8)^⌊m / 2⌋`. -/
theorem expectedStepsToLeave_reversibleReCom_ge_of_two_highways
    {G : SimpleGraph V} {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂]
    {m : ℕ} {ε : ℝ} (H₁ : HighwayGraph W₁ m ε) (H₂ : HighwayGraph W₂ m ε)
    (P : BalancedPartition G 3 ε)
    {R₁ R₂ R₃ : Finset V} (hparts : P.1.parts = {R₁, R₂, R₃})
    (h12 : R₁ ≠ R₂) (h13 : R₁ ≠ R₃) (h23 : R₂ ≠ R₃)
    (hdiv : 3 ∣ Fintype.card V)
    (hcard₁ : R₁.card = Fintype.card V / 3) (hcard₂ : R₂.card = Fintype.card V / 3)
    (hcard₃ : R₃.card = Fintype.card V / 3)
    (hno13 : ¬PartsAdjacent G R₁ R₃)
    (hiso12 : G.induce ((R₁ ∪ R₂ : Finset V) : Set V) ≃g H₁.graph)
    (hiso23 : G.induce ((R₂ ∪ R₃ : Finset V) : Set V) ≃g H₂.graph) :
    ENNReal.ofReal ((3 / 4 : ℝ) * ((9 : ℝ) / 8) ^ (m / 2)) ≤
      expectedStepsToLeave (reversibleReComChain G 3 (by decide) ε) P := by
  have hesc := escapeProb_reversibleReCom_le_of_two_highways H₁ H₂ P hparts h12 h13 h23 hdiv
    hcard₁ hcard₂ hcard₃ hno13 hiso12 hiso23
  have hpos : (0 : ℝ) < (4 / 3 : ℝ) * ((8 : ℝ) / 9) ^ (m / 2) := by positivity
  have hge := expectedStepsToLeave_ge_of_escapeProb_le _ P hpos hesc
  have hinv : ((4 / 3 : ℝ) * ((8 : ℝ) / 9) ^ (m / 2))⁻¹ =
      (3 / 4 : ℝ) * ((9 : ℝ) / 8) ^ (m / 2) := by
    rw [mul_inv, inv_div, ← inv_pow, inv_div]
  rwa [hinv] at hge

end ReversibleReCom

end Papers.arxiv_2606_01333
