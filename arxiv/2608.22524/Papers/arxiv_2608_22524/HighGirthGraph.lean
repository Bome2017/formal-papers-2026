module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Baligacs, Bartłomiej Bosek, Paweł
   Putra, Marek Sokołowski, Anna Zych-Pawlewicz, "A tight lower bound for malicious online
   bipartite matching with limited recourse budget", arXiv:2608.22524,
   https://arxiv.org/abs/2608.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22524.MatchingAddition
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inductive Construction of High-Girth Graphs with Partitioned Chords (Proposition 3)

This module formalizes Proposition 3 (`prop:construction_G`) of Baligács, Bosek, Putra,
Sokołowski, and Zych-Pawlewicz (`arXiv:2608.22524`):

## Main definitions

- `cycleWithChords`: the graph on `Fin N` given by `SimpleGraph.cycleGraph N` together with a
  finite set of chords `D`.
- `scalePow`, `liftPow`: the vertex-doubling embeddings `Fin (2 ^ L) → Fin (2 ^ (L + d))`
  (`v ↦ 2 ^ d * v`) and corresponding chord lifts.

## Main results

- `prop_construction_G`: Proposition (`prop:construction_G`), establishing constants `α = 1 / 4`
  and `β = 1 / 8` and, for every `L ≥ 2`, a graph `G` on `2 ^ L` vertices with Hamiltonian cycle
  `H` whose chord set `D = E(G) \ E(H)` is a matching partitioned into `F_1, ..., F_{L-1}` with
  `|F_i| ≥ α * 2 ^ i` and `girth(H ∪ ⋃_{j=1}^i F_j) ≥ β * i * 2 ^ (L - i)`.
-/

public section

namespace Papers.arxiv_2608_22524

open Finset SimpleGraph

/-! ### Cycle graphs with chords and subdivision isomorphisms -/

/-- The cyclic successor permutation `i ↦ (i + 1) mod N` on `Fin N` for `0 < N`. -/
def finAddOne (N : ℕ) (hN : 0 < N) : Fin N ≃ Fin N where
  toFun i := ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩
  invFun i := ⟨(i.val + N - 1) % N, Nat.mod_lt _ hN⟩
  left_inv i := Fin.ext (by
    dsimp only
    by_cases hlast : i.val + 1 = N
    · simp [hlast, Nat.mod_eq_of_lt (show N - 1 < N by omega)]
      omega
    · have hlt : i.val + 1 < N := by omega
      rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + N - 1 = N + i.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt])
  right_inv i := Fin.ext (by
    dsimp only
    by_cases h0 : i.val = 0
    · simp [h0, Nat.mod_eq_of_lt (show N - 1 < N by omega), show N - 1 + 1 = N by omega]
    · have hlt : i.val - 1 < N := by have := i.isLt; omega
      rw [show i.val + N - 1 = N + (i.val - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hlt, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt])

private theorem finAddOne_ne {N : ℕ} (hN : 2 ≤ N) (u : Fin N) :
    finAddOne N (by omega) u ≠ u := by
  intro h
  have hv : (u.val + 1) % N = u.val := congrArg Fin.val h
  by_cases hlast : u.val + 1 = N
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private theorem finAddOne_two_ne {N : ℕ} (hN : 3 ≤ N) (u : Fin N) :
    finAddOne N (by omega) (finAddOne N (by omega) u) ≠ u := by
  intro h
  have hv : ((u.val + 1) % N + 1) % N = u.val := congrArg Fin.val h
  rw [Nat.mod_add_mod, show u.val + 1 + 1 = u.val + 2 by omega] at hv
  by_cases hlt : u.val + 2 < N
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show u.val + 2 = N + (u.val + 2 - N) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at hv
    omega

private theorem cycleGraph_adj_iff_finAddOne {N : ℕ} (hN : 3 ≤ N) (u v : Fin N) :
    (SimpleGraph.cycleGraph N).Adj u v ↔
      v = finAddOne N (by omega) u ∨ u = finAddOne N (by omega) v := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  have hstep : ∀ x y : Fin (m + 3),
      y - x = 1 ↔ y = finAddOne (m + 3) (by omega) x := by
    intro x y
    have hadd : x + 1 = finAddOne (m + 3) (by omega) x := by
      apply Fin.ext
      have h1 : (1 : Fin (m + 3)).val = 1 := Nat.mod_eq_of_lt (show 1 < m + 3 by omega)
      change (x.val + (1 : Fin (m + 3)).val) % (m + 3) = (x.val + 1) % (m + 3)
      rw [h1]
    rw [sub_eq_iff_eq_add', hadd]
  rw [hstep v u, hstep u v, or_comm]

/-- The graph on `Fin N` formed by the canonical Hamiltonian cycle `cycleGraph N` together with
a finite set of chords `D`. -/
def cycleWithChords (N : ℕ) (D : Finset (Sym2 (Fin N))) : SimpleGraph (Fin N) :=
  SimpleGraph.cycleGraph N ⊔ SimpleGraph.fromEdgeSet (D : Set (Sym2 (Fin N)))

/-- Scaling embedding `v ↦ 2 ^ (L₂ - L₁) * v` from `Fin (2 ^ L₁)` into `Fin (2 ^ L₂)`. -/
def scalePow (L₁ L₂ : ℕ) (h : L₁ ≤ L₂) (v : Fin (2 ^ L₁)) : Fin (2 ^ L₂) :=
  ⟨2 ^ (L₂ - L₁) * v.val, by
    have hpow : 2 ^ (L₂ - L₁) * 2 ^ L₁ = 2 ^ L₂ := by
      rw [← Nat.pow_add, Nat.sub_add_cancel h]
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_left v.isLt (Nat.two_pow_pos _)⟩

private theorem scalePow_injective (L₁ L₂ : ℕ) (h : L₁ ≤ L₂) :
    Function.Injective (scalePow L₁ L₂ h) := by
  intro u v heq
  have hv : 2 ^ (L₂ - L₁) * u.val = 2 ^ (L₂ - L₁) * v.val := congrArg Fin.val heq
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hv)

/-- Lift a chord set `D` on `Fin (2 ^ L₁)` to `Fin (2 ^ L₂)` via `scalePow L₁ L₂ h`. -/
def liftPow (L₁ L₂ : ℕ) (h : L₁ ≤ L₂) (D : Finset (Sym2 (Fin (2 ^ L₁)))) :
    Finset (Sym2 (Fin (2 ^ L₂))) :=
  D.image (Sym2.map (scalePow L₁ L₂ h))

private theorem liftPow_card (L₁ L₂ : ℕ) (h : L₁ ≤ L₂) (D : Finset (Sym2 (Fin (2 ^ L₁)))) :
    (liftPow L₁ L₂ h D).card = D.card :=
  Finset.card_image_of_injective D (Sym2.map.injective (scalePow_injective L₁ L₂ h))

private theorem liftPow_refl (L : ℕ) (D : Finset (Sym2 (Fin (2 ^ L)))) :
    liftPow L L le_rfl D = D := by
  have hscale : scalePow L L le_rfl = id := by
    funext v
    apply Fin.ext
    simp [scalePow]
  simp [liftPow, hscale]

private theorem scalePow_comp {L₁ L₂ L₃ : ℕ} (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃)
    (v : Fin (2 ^ L₁)) :
    scalePow L₂ L₃ h₂₃ (scalePow L₁ L₂ h₁₂ v) = scalePow L₁ L₃ (h₁₂.trans h₂₃) v := by
  apply Fin.ext
  change 2 ^ (L₃ - L₂) * (2 ^ (L₂ - L₁) * v.val) = 2 ^ (L₃ - L₁) * v.val
  rw [← mul_assoc, ← Nat.pow_add, show (L₃ - L₂) + (L₂ - L₁) = L₃ - L₁ by omega]

private theorem liftPow_comp {L₁ L₂ L₃ : ℕ} (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃)
    (D : Finset (Sym2 (Fin (2 ^ L₁)))) :
    liftPow L₂ L₃ h₂₃ (liftPow L₁ L₂ h₁₂ D) = liftPow L₁ L₃ (h₁₂.trans h₂₃) D := by
  simp only [liftPow, Finset.image_image]
  refine Finset.image_congr fun e _ ↦ ?_
  change (e.map (scalePow L₁ L₂ h₁₂)).map (scalePow L₂ L₃ h₂₃) =
    e.map (scalePow L₁ L₃ (h₁₂.trans h₂₃))
  rw [Sym2.map_map]
  congr 1
  funext v
  exact scalePow_comp h₁₂ h₂₃ v

private theorem liftPow_biUnion {ι : Type*} (L₁ L₂ : ℕ) (h : L₁ ≤ L₂) (s : Finset ι)
    (f : ι → Finset (Sym2 (Fin (2 ^ L₁)))) :
    liftPow L₁ L₂ h (s.biUnion f) = s.biUnion (fun i ↦ liftPow L₁ L₂ h (f i)) := by
  ext e
  simp only [liftPow, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, ⟨i, hi, hx⟩, rfl⟩
    exact ⟨i, hi, x, hx, rfl⟩
  · rintro ⟨i, hi, x, hx, rfl⟩
    exact ⟨x, ⟨i, hi, hx⟩, rfl⟩

private theorem liftPow_isEdgeMatching {L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    {D : Finset (Sym2 (Fin (2 ^ L₁)))}
    (hM : IsEdgeMatching (D : Set (Sym2 (Fin (2 ^ L₁))))) :
    IsEdgeMatching (liftPow L₁ L₂ h D : Set (Sym2 (Fin (2 ^ L₂)))) := by
  refine IsEdgeMatching.mk fun e₁ h₁ e₂ h₂ x hx₁ hx₂ ↦ ?_
  rw [Finset.mem_coe, liftPow, Finset.mem_image] at h₁ h₂
  rcases h₁ with ⟨d₁, hd₁, rfl⟩
  rcases h₂ with ⟨d₂, hd₂, rfl⟩
  rw [Sym2.mem_map] at hx₁ hx₂
  rcases hx₁ with ⟨u₁, hu₁, hux₁⟩
  rcases hx₂ with ⟨u₂, hu₂, hux₂⟩
  have hu_eq : u₁ = u₂ := scalePow_injective L₁ L₂ h (hux₁.trans hux₂.symm)
  subst hu_eq
  rw [hM.eq_of_mem hd₁ hd₂ hu₁ hu₂]

private theorem liftPow_valid {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (h : L₁ ≤ L₂)
    {D : Finset (Sym2 (Fin (2 ^ L₁)))}
    (hD : ∀ e ∈ D, ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph (2 ^ L₁)).edgeSet) :
    ∀ e ∈ liftPow L₁ L₂ h D, ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph (2 ^ L₂)).edgeSet := by
  set d := L₂ - L₁
  have hprod : 2 ^ d * 2 ^ L₁ = 2 ^ L₂ := by rw [← Nat.pow_add, show d + L₁ = L₂ by omega]
  have h2L₁ : 4 ≤ 2 ^ L₁ := by
    have : 2 ^ 2 ≤ 2 ^ L₁ := Nat.pow_le_pow_right (by omega) hL₁
    omega
  have h2L₂ : 4 ≤ 2 ^ L₂ := by
    have : 2 ^ 2 ≤ 2 ^ L₂ := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  intro e he
  rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
  obtain ⟨hnd, hnc⟩ := hD e₀ he₀
  refine ⟨by rwa [Sym2.isDiag_map (scalePow_injective L₁ L₂ h)], ?_⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    change ¬ (SimpleGraph.cycleGraph (2 ^ L₂)).Adj (scalePow L₁ L₂ h u) (scalePow L₁ L₂ h v)
    rw [cycleGraph_adj_iff_finAddOne (by omega : 3 ≤ 2 ^ L₂)]
    intro hcyc
    by_cases hd0 : d = 0
    · have hL_eq : L₁ = L₂ := by omega
      subst hL_eq
      have hscale : scalePow L₁ L₁ h = id := by funext w; apply Fin.ext; simp [scalePow]
      rw [hscale] at hcyc
      exact hnc ((cycleGraph_adj_iff_finAddOne (by omega : 3 ≤ 2 ^ L₁) u v).mpr hcyc)
    · have h2d_ge2 : 2 ≤ 2 ^ d := by
        have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hmod2 : ∀ a b : Fin (2 ^ L₁),
          scalePow L₁ L₂ h b ≠ finAddOne (2 ^ L₂) (by omega) (scalePow L₁ L₂ h a) := by
        intro a b heq
        have hv : 2 ^ d * b.val = (2 ^ d * a.val + 1) % 2 ^ L₂ := congrArg Fin.val heq
        have hlt : 2 ^ d * a.val + 1 < 2 ^ L₂ := by
          have ha := a.isLt
          have : 2 ^ d * (a.val + 1) ≤ 2 ^ d * 2 ^ L₁ := Nat.mul_le_mul_left _ ha
          nlinarith
        rw [Nat.mod_eq_of_lt hlt] at hv
        have hdiv : 2 ^ d ∣ 1 := by
          have h1 : 2 ^ d * b.val = 2 ^ d * a.val + 1 := hv
          have : 2 ^ d ∣ 2 ^ d * b.val := dvd_mul_right _ _
          have : 2 ^ d ∣ 2 ^ d * a.val := dvd_mul_right _ _
          exact (Nat.dvd_add_right ‹2 ^ d ∣ 2 ^ d * a.val›).mp (h1 ▸ ‹2 ^ d ∣ 2 ^ d * b.val›)
        have hle := Nat.le_of_dvd Nat.one_pos hdiv
        omega
      rcases hcyc with hc | hc
      · exact hmod2 u v hc
      · exact hmod2 v u hc

/-- Explicit graph isomorphism identifying `subdivideCycleGraph (cycleWithChords (2 ^ L₁) D)`
(with `s = 2 ^ (L₂ - L₁)`) with `cycleWithChords (2 ^ L₂) (liftPow L₁ L₂ h D)`. -/
private def subdivideCycleGraphIsoLiftPow (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (h : L₁ ≤ L₂)
    (D : Finset (Sym2 (Fin (2 ^ L₁))))
    (hD : ∀ e ∈ D, ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph (2 ^ L₁)).edgeSet) :
    subdivideCycleGraph (cycleWithChords (2 ^ L₁) D)
        (finAddOne (2 ^ L₁) (Nat.two_pow_pos L₁)) (2 ^ (L₂ - L₁)) ≃g
      cycleWithChords (2 ^ L₂) (liftPow L₁ L₂ h D) := by
  set d := L₂ - L₁
  have h2L : 4 ≤ 2 ^ L₁ := by
    have : 2 ^ 2 ≤ 2 ^ L₁ := Nat.pow_le_pow_right (by omega) hL₁
    omega
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2Ld : 4 ≤ 2 ^ L₂ := by
    have : 2 ^ 2 ≤ 2 ^ L₂ := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hprod : 2 ^ d * 2 ^ L₁ = 2 ^ L₂ := by rw [← Nat.pow_add, show d + L₁ = L₂ by omega]
  let φ : Fin (2 ^ L₁) × Fin (2 ^ d) ≃ Fin (2 ^ L₂) :=
    { toFun := fun p ↦ ⟨2 ^ d * p.1.val + p.2.val, by
        have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
      invFun := fun x ↦
        (⟨x.val / 2 ^ d, by
          have hx := x.isLt
          exact Nat.div_lt_of_lt_mul (by linarith)⟩,
         ⟨x.val % 2 ^ d, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨u, j⟩ ↦ Prod.ext
        (Fin.ext (by
          dsimp only
          rw [Nat.mul_add_div (by omega : 0 < 2 ^ d), Nat.div_eq_of_lt j.isLt, add_zero]))
        (Fin.ext (by
          dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]))
      right_inv := fun x ↦ Fin.ext (by dsimp only; exact Nat.div_add_mod x.val (2 ^ d)) }
  have hnext_phi : ∀ (u : Fin (2 ^ L₁)) (j : Fin (2 ^ d)),
      finAddOne (2 ^ L₂) (Nat.two_pow_pos _) (φ (u, j)) =
        if hlt : j.val + 1 < 2 ^ d then φ (u, ⟨j.val + 1, hlt⟩)
        else φ (finAddOne (2 ^ L₁) (Nat.two_pow_pos L₁) u, ⟨0, by omega⟩) := by
    intro u j
    split_ifs with hlt
    · apply Fin.ext
      change (2 ^ d * u.val + j.val + 1) % 2 ^ L₂ = 2 ^ d * u.val + (j.val + 1)
      have hlt' : 2 ^ d * u.val + j.val + 1 < 2 ^ L₂ := by
        have hu := u.isLt; nlinarith
      rw [Nat.mod_eq_of_lt hlt']; omega
    · apply Fin.ext
      have hj : j.val = 2 ^ d - 1 := by have := j.isLt; omega
      change (2 ^ d * u.val + j.val + 1) % 2 ^ L₂ =
        2 ^ d * ((u.val + 1) % 2 ^ L₁) + 0
      have hmul : 2 ^ d * u.val + j.val + 1 = 2 ^ d * (u.val + 1) := by
        rw [hj, mul_add, mul_one]; omega
      rw [add_zero, hmul, ← hprod, Nat.mul_mod_mul_left]
  refine ⟨φ, ?_⟩
  intro ⟨u, j⟩ ⟨v, k⟩
  change (cycleWithChords (2 ^ L₂) (liftPow L₁ L₂ h D)).Adj (φ (u, j)) (φ (v, k)) ↔
    (subdivideCycleGraph (cycleWithChords (2 ^ L₁) D)
      (finAddOne (2 ^ L₁) (Nat.two_pow_pos L₁)) (2 ^ d)).Adj (u, j) (v, k)
  simp only [cycleWithChords, SimpleGraph.sup_adj,
    cycleGraph_adj_iff_finAddOne (by omega : 3 ≤ 2 ^ L₂),
    SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, subdivideCycleGraph_adj_iff]
  have hstep_iff : ∀ (a b : Fin (2 ^ L₁)) (ia ib : Fin (2 ^ d)),
      φ (b, ib) = finAddOne (2 ^ L₂) (Nat.two_pow_pos _) (φ (a, ia)) ↔
        (a = b ∧ ia.val + 1 = ib.val) ∨
        (b = finAddOne (2 ^ L₁) (Nat.two_pow_pos L₁) a ∧ a ≠ b ∧
          ia.val = 2 ^ d - 1 ∧ ib.val = 0) := by
    intro a b ia ib
    rw [hnext_phi a ia]
    split_ifs with hlt
    · rw [φ.injective.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hib⟩; exact Or.inl ⟨rfl, (congrArg Fin.val hib).symm⟩
      · rintro (⟨rfl, hib⟩ | ⟨_, _, hia, _⟩)
        · exact ⟨rfl, Fin.ext hib.symm⟩
        · omega
    · rw [φ.injective.eq_iff, Prod.mk.injEq]
      have hia : ia.val = 2 ^ d - 1 := by have := ia.isLt; omega
      constructor
      · rintro ⟨rfl, hib⟩
        exact Or.inr ⟨rfl, (finAddOne_ne (by omega : 2 ≤ 2 ^ L₁) a).symm, hia,
          congrArg Fin.val hib⟩
      · rintro (⟨rfl, hib⟩ | ⟨rfl, _, _, hib⟩)
        · have := ib.isLt; omega
        · exact ⟨rfl, Fin.ext hib⟩
  have hchord_iff :
      (s(φ (u, j), φ (v, k)) ∈ liftPow L₁ L₂ h D ∧ φ (u, j) ≠ φ (v, k)) ↔
      (j.val = 0 ∧ k.val = 0 ∧
        ((SimpleGraph.cycleGraph (2 ^ L₁)).Adj u v ∨ s(u, v) ∈ D ∧ u ≠ v) ∧
        v ≠ finAddOne (2 ^ L₁) (Nat.two_pow_pos L₁) u ∧
        u ≠ finAddOne (2 ^ L₁) (Nat.two_pow_pos L₁) v) := by
    constructor
    · rintro ⟨hmem, hne⟩
      rcases Finset.mem_image.mp hmem with ⟨e₀, he₀, heq⟩
      induction e₀ using Sym2.ind with
      | _ a b =>
        change s(scalePow L₁ L₂ h a, scalePow L₁ L₂ h b) = s(φ (u, j), φ (v, k)) at heq
        rw [Sym2.eq_iff] at heq
        have hzero : ∀ (w : Fin (2 ^ L₁)) (x : Fin (2 ^ L₁)) (ix : Fin (2 ^ d)),
            scalePow L₁ L₂ h w = φ (x, ix) → x = w ∧ ix.val = 0 := by
          intro w x ix he
          have h1 : φ (w, ⟨0, by omega⟩) = φ (x, ix) := by
            apply Fin.ext; exact (congrArg Fin.val he).trans rfl
          have h2 := φ.injective h1
          exact ⟨(Prod.mk.inj h2).1.symm, (congrArg Fin.val (Prod.mk.inj h2).2).symm⟩
        have hnd : a ≠ b := fun heq' ↦ (hD s(a, b) he₀).1 (by rw [heq', Sym2.mk_isDiag_iff])
        have hnc := (hD s(a, b) he₀).2
        rw [SimpleGraph.mem_edgeSet, cycleGraph_adj_iff_finAddOne (by omega : 3 ≤ 2 ^ L₁)] at hnc
        push Not at hnc
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨rfl, hj0⟩ := hzero a u j h1
          obtain ⟨rfl, hk0⟩ := hzero b v k h2
          exact ⟨hj0, hk0, Or.inr ⟨he₀, hnd⟩, hnc.1, hnc.2⟩
        · obtain ⟨rfl, hk0⟩ := hzero a v k h1
          obtain ⟨rfl, hj0⟩ := hzero b u j h2
          exact ⟨hj0, hk0, Or.inr ⟨Sym2.eq_swap ▸ he₀, hnd.symm⟩, hnc.2, hnc.1⟩
    · rintro ⟨hj0, hk0, hGadj, hne1, hne2⟩
      have hDmem : s(u, v) ∈ D ∧ u ≠ v := by
        rcases hGadj with hcyc | hD'
        · rw [cycleGraph_adj_iff_finAddOne (by omega : 3 ≤ 2 ^ L₁)] at hcyc
          rcases hcyc with h1 | h2
          · exact (hne1 h1).elim
          · exact (hne2 h2).elim
        · exact hD'
      have hphi_u : φ (u, j) = scalePow L₁ L₂ h u := by
        apply Fin.ext; change 2 ^ d * u.val + j.val = 2 ^ d * u.val; omega
      have hphi_v : φ (v, k) = scalePow L₁ L₂ h v := by
        apply Fin.ext; change 2 ^ d * v.val + k.val = 2 ^ d * v.val; omega
      refine ⟨Finset.mem_image.mpr ⟨s(u, v), hDmem.1, ?_⟩, ?_⟩
      · simp [hphi_u, hphi_v]
      · intro heq; exact hDmem.2 (congrArg Prod.fst (φ.injective heq))
  rw [hstep_iff u v j k, hstep_iff v u k j, hchord_iff]
  constructor
  · rintro (((⟨h1, h2⟩ | h) | (⟨h1, h2⟩ | h)) | h)
    · exact Or.inl ⟨h1, Or.inl h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1.symm, h.2.2.1, h.2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (⟨h1, h2 | h2⟩ | h | h | h)
    · exact Or.inl (Or.inl (Or.inl ⟨h1, h2⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨h1.symm, h2⟩))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr (Or.inr ⟨h.1, h.2.1.symm, h.2.2.1, h.2.2.2⟩))
    · exact Or.inr h

/-! ### Degrees and canonical Hamiltonian cycles of `cycleWithChords` -/

private theorem degree_cycleWithChords {N : ℕ} (hN : 3 ≤ N)
    (D : Finset (Sym2 (Fin N)))
    (hD_valid : ∀ e ∈ D, ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph N).edgeSet)
    (hD_match : IsEdgeMatching (D : Set (Sym2 (Fin N))))
    (v : Fin N) :
    have := Classical.decRel (cycleWithChords N D).Adj
    ((cycleWithChords N D).degree v = 3 ∧ ∃ e ∈ D, v ∈ e) ∨
    ((cycleWithChords N D).degree v = 2 ∧ ∀ e ∈ D, v ∉ e) := by
  classical
  have hcyc_deg : (SimpleGraph.cycleGraph N).degree v = 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
    exact SimpleGraph.cycleGraph_degree_three_le
  by_cases hinc : ∃ e ∈ D, v ∈ e
  · left
    refine ⟨?_, hinc⟩
    obtain ⟨e, heD, hve⟩ := hinc
    obtain ⟨u, hvu_eq⟩ : ∃ u, e = s(v, u) := Sym2.mem_iff_exists.mp hve
    have hne_vu : v ≠ u := by
      intro h; subst h
      exact (hD_valid e heD).1 (by rw [hvu_eq, Sym2.mk_isDiag_iff])
    have hnot_cyc : ¬ (SimpleGraph.cycleGraph N).Adj v u := by
      intro hadj; exact (hD_valid e heD).2 (by rw [hvu_eq]; exact hadj)
    have hnbr_eq : (cycleWithChords N D).neighborFinset v =
        insert u ((SimpleGraph.cycleGraph N).neighborFinset v) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, mem_insert, SimpleGraph.mem_neighborFinset]
      simp only [cycleWithChords, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
      constructor
      · rintro (hC | ⟨hwD, hvw⟩)
        · right; exact hC
        · left
          have he_eq := hD_match.eq_of_mem hwD heD (Sym2.mem_mk_left v w) hve
          rw [hvu_eq, Sym2.eq_iff] at he_eq
          rcases he_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · rfl
          · exact (hvw rfl).elim
      · rintro (rfl | hC)
        · right; exact ⟨hvu_eq ▸ heD, hne_vu⟩
        · left; exact hC
    have hdeg_eq : (cycleWithChords N D).degree v = (SimpleGraph.cycleGraph N).degree v + 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr_eq,
        Finset.card_insert_of_notMem (by simpa [SimpleGraph.mem_neighborFinset] using hnot_cyc),
        SimpleGraph.card_neighborFinset_eq_degree]
    have hcongr : (have := Classical.decRel (cycleWithChords N D).Adj;
        (cycleWithChords N D).degree v) = (cycleWithChords N D).degree v := by
      congr 1
    rw [hcongr, hdeg_eq, hcyc_deg]
  · right
    push Not at hinc
    refine ⟨?_, hinc⟩
    have hnbr_eq : (cycleWithChords N D).neighborFinset v =
        (SimpleGraph.cycleGraph N).neighborFinset v := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      simp only [cycleWithChords, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
      constructor
      · rintro (hC | ⟨hwD, _⟩)
        · exact hC
        · exact (hinc s(v, w) hwD (Sym2.mem_mk_left v w)).elim
      · exact Or.inl
    have hdeg_eq : (cycleWithChords N D).degree v = (SimpleGraph.cycleGraph N).degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr_eq,
        SimpleGraph.card_neighborFinset_eq_degree]
    have hcongr : (have := Classical.decRel (cycleWithChords N D).Adj;
        (cycleWithChords N D).degree v) = (cycleWithChords N D).degree v := by
      congr 1
    rw [hcongr, hdeg_eq, hcyc_deg]

private theorem exists_hamCycle_cycleWithChords {N : ℕ} (hN : 3 ≤ N)
    (D : Finset (Sym2 (Fin N)))
    (hD : ∀ e ∈ D, ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph N).edgeSet) :
    ∃ (a : Fin N) (H : (cycleWithChords N D).Walk a a),
      H.IsHamiltonianCycle ∧
      H.edges.toFinset = (SimpleGraph.cycleGraph N).edgeFinset ∧
      (have := Classical.decRel (cycleWithChords N D).Adj;
        chordFinset (cycleWithChords N D) H = D) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  let H₀ : (SimpleGraph.cycleGraph (m + 3)).Walk 0 0 := SimpleGraph.cycleGraph.cycle m
  have hH₀ : H₀.IsHamiltonianCycle := SimpleGraph.Walk.IsHamiltonianCycle.cycleGraph_cycle m
  let H : (cycleWithChords (m + 3) D).Walk 0 0 := H₀.mapLe le_sup_left
  have hH_cyc : H.IsCycle := hH₀.isCycle.mapLe le_sup_left
  have hH_len : H.length = Fintype.card (Fin (m + 3)) := by
    have h1 : H.length = H₀.length := SimpleGraph.Walk.length_map _ _
    rw [h1, SimpleGraph.cycleGraph.length_cycle, Fintype.card_fin]
  have hH_ham : H.IsHamiltonianCycle :=
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hH_cyc, hH_len⟩
  have hH_edges_eq : H.edges = H₀.edges := by
    have hmap_edges : ∀ {a b : Fin (m + 3)} (p : (SimpleGraph.cycleGraph (m + 3)).Walk a b),
        (p.mapLe (le_sup_left :
          SimpleGraph.cycleGraph (m + 3) ≤ cycleWithChords (m + 3) D)).edges = p.edges := by
      intro a b p
      induction p with
      | nil => rfl
      | cons h q ih =>
        simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons]
        rw [← SimpleGraph.Walk.mapLe, ih]
        rfl
    exact hmap_edges H₀
  have hsub : H₀.edges.toFinset ⊆ (SimpleGraph.cycleGraph (m + 3)).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    exact H₀.edges_subset_edgeSet (List.mem_toFinset.mp he)
  have hcard_cyc : (SimpleGraph.cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.cycleGraph (m + 3))
    have hdeg2 : ∑ v : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
      simp [SimpleGraph.cycleGraph_degree_three_le, mul_comm]
    omega
  have hcard_H₀ : H₀.edges.toFinset.card = m + 3 := by
    rw [List.toFinset_card_of_nodup hH₀.isCycle.edges_nodup, SimpleGraph.Walk.length_edges,
      SimpleGraph.cycleGraph.length_cycle]
  have hfin_eq : H.edges.toFinset = (SimpleGraph.cycleGraph (m + 3)).edgeFinset := by
    rw [hH_edges_eq]
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨0, H, hH_ham, hfin_eq, ?_⟩
  ext e
  rw [mem_chordFinset]
  have hmemH : e ∈ H.edges ↔ e ∈ (SimpleGraph.cycleGraph (m + 3)).edgeSet := by
    rw [← List.mem_toFinset, hfin_eq, SimpleGraph.mem_edgeFinset]
  rw [hmemH]
  induction e using Sym2.ind with
  | _ u v =>
    simp only [cycleWithChords, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj,
      SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    constructor
    · rintro ⟨hC | ⟨heD, _⟩, hnotC⟩
      · exact (hnotC hC).elim
      · exact heD
    · intro heD
      obtain ⟨hnd, hnc⟩ := hD s(u, v) heD
      exact ⟨Or.inr ⟨heD, by rwa [Sym2.mk_isDiag_iff] at hnd⟩, hnc⟩

private theorem three_le_girth_cycleWithChords {N : ℕ} (hN : 3 ≤ N)
    (D : Finset (Sym2 (Fin N))) :
    3 ≤ (cycleWithChords N D).girth := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have hcyc : ((SimpleGraph.cycleGraph.cycle m).mapLe
      (le_sup_left : SimpleGraph.cycleGraph (m + 3) ≤ cycleWithChords (m + 3) D)).IsCycle :=
    (SimpleGraph.cycleGraph.isCycle_cycle).mapLe le_sup_left
  have hnot_acyc : ¬ (cycleWithChords (m + 3) D).IsAcyclic := fun h ↦ h _ hcyc
  obtain ⟨w, c, hc, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hnot_acyc
  rw [hlen]
  exact hc.three_le_length

/-! ### Inductive construction of the tower `G_L` (`L = k + 2`) -/

/-- Inductive state at level `k` (`L = k + 2`, `|V| = 2 ^ (k + 2)`), carrying the chord
partition `F_1, ..., F_{k+1}` with all invariants of Proposition 3. -/
private structure ChordTower (k : ℕ) where
  parts : Fin (k + 1) → Finset (Sym2 (Fin (2 ^ (k + 2))))
  disjoint : Pairwise (fun i j ↦ Disjoint (parts i) (parts j))
  valid : ∀ i, ∀ e ∈ parts i,
    ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph (2 ^ (k + 2))).edgeSet
  isMatching : IsEdgeMatching
    ((Finset.univ.biUnion parts : Finset (Sym2 (Fin (2 ^ (k + 2))))) :
      Set (Sym2 (Fin (2 ^ (k + 2)))))
  card_ge : ∀ i : Fin (k + 1), 2 ^ (i.val + 1) ≤ 4 * (parts i).card
  girth_ge : k + 2 ≤ 2 * (cycleWithChords (2 ^ (k + 2)) (Finset.univ.biUnion parts)).girth

/-- Base case `k = 0` (`L = 2`, `G_2 = K_4` on `Fin 4`, `F_1 = {s(0, 2), s(1, 3)}`). -/
private def towerBase : ChordTower 0 where
  parts _ := {s((0 : Fin 4), 2), s((1 : Fin 4), 3)}
  disjoint i j hij := (hij (Fin.ext (by omega))).elim
  valid _ e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  isMatching := IsEdgeMatching.mk fun e₁ h₁ e₂ h₂ v hv₁ hv₂ ↦ by
    simp only [Finset.mem_coe, Finset.mem_biUnion, mem_univ, true_and, mem_insert,
      mem_singleton] at h₁ h₂
    rcases h₁ with ⟨_, rfl | rfl⟩ <;> rcases h₂ with ⟨_, rfl | rfl⟩
    · rfl
    · exfalso; rw [Sym2.mem_iff] at hv₁ hv₂; rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
        exact absurd h (by decide)
    · exfalso; rw [Sym2.mem_iff] at hv₁ hv₂; rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
        exact absurd h (by decide)
    · rfl
  card_ge i := by
    have hi : i.val = 0 := by omega
    rw [hi]
    have hcard : ({s((0 : Fin 4), 2), s((1 : Fin 4), 3)} : Finset (Sym2 (Fin 4))).card = 2 := by
      decide
    rw [hcard]; omega
  girth_ge := by
    change 0 + 2 ≤ 2 * (cycleWithChords 4 _).girth
    have h3 := three_le_girth_cycleWithChords (N := 4) (by omega)
      (Finset.univ.biUnion (fun _ : Fin (0 + 1) ↦ ({s((0 : Fin 4), 2), s((1 : Fin 4), 3)} :
        Finset (Sym2 (Fin 4)))))
    omega

/-- Special step `k = 0 → 1` (`L = 3`, `N = 8`): subdivide `G_2` once and add the matching
`F_2 = {s(1, 3), s(5, 7)}` on the four odd vertices. -/
private def towerOne : ChordTower 1 := by
  let F1 : Finset (Sym2 (Fin 8)) := liftPow 2 3 (by omega) (towerBase.parts 0)
  let F2 : Finset (Sym2 (Fin 8)) := {s((1 : Fin 8), 3), s((5 : Fin 8), 7)}
  let parts : Fin 2 → Finset (Sym2 (Fin 8)) := fun i ↦ if i.val = 0 then F1 else F2
  have hF1_even : ∀ e ∈ F1, ∀ v ∈ e, v.val % 2 = 0 := by
    intro e he v hv
    rcases Finset.mem_image.mp he with ⟨e₀, _, rfl⟩
    rcases Sym2.mem_map.mp hv with ⟨u, _, rfl⟩
    change (2 ^ (3 - 2) * u.val) % 2 = 0
    omega
  have hF2_odd : ∀ e ∈ F2, ∀ v ∈ e, v.val % 2 = 1 := by
    intro e he v hv
    simp only [F2, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> rw [Sym2.mem_iff] at hv <;> rcases hv with rfl | rfl <;> decide
  have hF1_valid : ∀ e ∈ F1, ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph 8).edgeSet :=
    liftPow_valid (L₁ := 2) (L₂ := 3) le_rfl (by omega) (towerBase.valid 0)
  have hF2_valid : ∀ e ∈ F2, ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph 8).edgeSet := by
    intro e he
    simp only [F2, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  have hF1_match : IsEdgeMatching (F1 : Set (Sym2 (Fin 8))) := by
    have hbase : Finset.univ.biUnion towerBase.parts = towerBase.parts 0 := by
      ext e; simp
    have hM := towerBase.isMatching
    rw [hbase] at hM
    exact liftPow_isEdgeMatching (L₁ := 2) (L₂ := 3) (by omega) hM
  have hF2_match : IsEdgeMatching (F2 : Set (Sym2 (Fin 8))) :=
    IsEdgeMatching.mk fun e₁ h₁ e₂ h₂ v hv₁ hv₂ ↦ by
      simp only [F2, Finset.mem_coe, mem_insert, mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · rfl
      · exfalso
        rw [Sym2.mem_iff] at hv₁ hv₂
        rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> exact absurd h (by decide)
      · exfalso
        rw [Sym2.mem_iff] at hv₁ hv₂
        rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> exact absurd h (by decide)
      · rfl
  refine
    { parts := parts
      disjoint := fun i j hij ↦ by
        dsimp only
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := by omega
          simp only [parts, hi, hj, ↓reduceIte] at he₁ he₂
          induction e using Sym2.ind with
          | _ u w =>
            have h0 := hF1_even _ he₁ u (Sym2.mem_mk_left u w)
            have h1 := hF2_odd _ he₂ u (Sym2.mem_mk_left u w)
            omega
        · have hj : j.val = 0 := by omega
          simp only [parts, hi, hj, ↓reduceIte] at he₁ he₂
          induction e using Sym2.ind with
          | _ u w =>
            have h0 := hF1_even _ he₂ u (Sym2.mem_mk_left u w)
            have h1 := hF2_odd _ he₁ u (Sym2.mem_mk_left u w)
            omega
      valid := fun i e he ↦ by
        by_cases hi : i.val = 0
        · simp only [parts, hi, ↓reduceIte] at he; exact hF1_valid e he
        · simp only [parts, hi, ↓reduceIte] at he; exact hF2_valid e he
      isMatching := IsEdgeMatching.mk fun e₁ h₁ e₂ h₂ v hv₁ hv₂ ↦ by
        simp only [Finset.mem_coe, Finset.mem_biUnion, mem_univ, true_and] at h₁ h₂
        rcases h₁ with ⟨i₁, hi₁⟩
        rcases h₂ with ⟨i₂, hi₂⟩
        by_cases h01 : i₁.val = 0 <;> by_cases h02 : i₂.val = 0
        · simp only [parts, h01, h02, ↓reduceIte] at hi₁ hi₂
          exact hF1_match.eq_of_mem hi₁ hi₂ hv₁ hv₂
        · simp only [parts, h01, h02, ↓reduceIte] at hi₁ hi₂
          have ha := hF1_even e₁ hi₁ v hv₁; have hb := hF2_odd e₂ hi₂ v hv₂; omega
        · simp only [parts, h01, h02, ↓reduceIte] at hi₁ hi₂
          have ha := hF2_odd e₁ hi₁ v hv₁; have hb := hF1_even e₂ hi₂ v hv₂; omega
        · simp only [parts, h01, h02, ↓reduceIte] at hi₁ hi₂
          exact hF2_match.eq_of_mem hi₁ hi₂ hv₁ hv₂
      card_ge := fun i ↦ by
        by_cases hi : i.val = 0
        · simp only [parts, hi, ↓reduceIte, F1, liftPow_card]
          simpa [hi] using towerBase.card_ge 0
        · have hi1 : i.val = 1 := by omega
          simp only [parts, hi, ↓reduceIte]
          rw [hi1]
          have hcard : F2.card = 2 := by decide
          rw [hcard]; omega
      girth_ge := by
        change 1 + 2 ≤ 2 * (cycleWithChords 8 (Finset.univ.biUnion parts)).girth
        have h3 := three_le_girth_cycleWithChords (N := 8) (by omega) (Finset.univ.biUnion parts)
        omega }

/-- General inductive step `k → k + 1` for `k ≥ 1` (`L = k + 2 ≥ 3`, `L + 1 ≥ 4`, `N ≥ 16`),
using `two_mul_girth_subdivideCycleGraph_ge` (`s = 2`) and `lem_add_matching`. -/
private noncomputable def towerStep {k : ℕ} (hk : 1 ≤ k) (T : ChordTower k) :
    ChordTower (k + 1) := by
  classical
  let L := k + 2
  have hL3 : 3 ≤ L := by omega
  have h2L : 8 ≤ 2 ^ L := by
    have : 2 ^ 3 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL3
    omega
  have h2L1 : 16 ≤ 2 ^ (L + 1) := by
    have : 2 ^ 4 ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let D_old : Finset (Sym2 (Fin (2 ^ L))) := Finset.univ.biUnion T.parts
  have hD_old_valid : ∀ e ∈ D_old, ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph (2 ^ L)).edgeSet := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
    exact T.valid i e hi
  let D_lift : Finset (Sym2 (Fin (2 ^ (L + 1)))) := liftPow L (L + 1) (by omega) D_old
  have hD_lift_valid : ∀ e ∈ D_lift,
      ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph (2 ^ (L + 1))).edgeSet :=
    liftPow_valid (L₁ := L) (L₂ := L + 1) (by omega) (by omega) hD_old_valid
  have hD_lift_match : IsEdgeMatching (D_lift : Set (Sym2 (Fin (2 ^ (L + 1))))) :=
    liftPow_isEdgeMatching (by omega) T.isMatching
  -- `Ghat = cycleWithChords (2 ^ (L + 1)) D_lift` has girth `≥ (L + 1) / 2 = log₂(2^(L+1)) / 2`.
  let Ghat := cycleWithChords (2 ^ (L + 1)) D_lift
  have hiso := subdivideCycleGraphIsoLiftPow L (L + 1) (by omega) (by omega) D_old hD_old_valid
  have hsub_girth : 3 * (cycleWithChords (2 ^ L) D_old).girth ≤ 2 * Ghat.girth := by
    rw [← hiso.girth_eq]
    have hne : Nonempty (Fin (2 ^ L)) := ⟨⟨0, by omega⟩⟩
    have hnext_adj : ∀ u : Fin (2 ^ L),
        (cycleWithChords (2 ^ L) D_old).Adj u (finAddOne (2 ^ L) (Nat.two_pow_pos L) u) := by
      intro u
      left
      rw [cycleGraph_adj_iff_finAddOne (by omega : 3 ≤ 2 ^ L)]
      exact Or.inl rfl
    have hchords_match : IsEdgeMatching
        {e ∈ (cycleWithChords (2 ^ L) D_old).edgeSet |
          ∀ u v, e = s(u, v) →
            v ≠ finAddOne (2 ^ L) (Nat.two_pow_pos L) u ∧
            u ≠ finAddOne (2 ^ L) (Nat.two_pow_pos L) v} := by
      refine IsEdgeMatching.mk fun e₁ h₁ e₂ h₂ v hv₁ hv₂ ↦ ?_
      have hsub : ∀ e, e ∈ {e ∈ (cycleWithChords (2 ^ L) D_old).edgeSet |
          ∀ u w, e = s(u, w) →
            w ≠ finAddOne (2 ^ L) (Nat.two_pow_pos L) u ∧
            u ≠ finAddOne (2 ^ L) (Nat.two_pow_pos L) w} → e ∈ (D_old : Set _) := by
        intro e he
        induction e using Sym2.ind with
        | _ u w =>
          rcases he.1 with hC | ⟨hD, _⟩
          · rw [cycleGraph_adj_iff_finAddOne (by omega : 3 ≤ 2 ^ L)] at hC
            rcases hC with h1 | h2
            · exact ((he.2 u w rfl).1 h1).elim
            · exact ((he.2 u w rfl).2 h2).elim
          · exact hD
      exact T.isMatching.eq_of_mem (hsub e₁ h₁) (hsub e₂ h₂) hv₁ hv₂
    have h2eq : 2 ^ (L + 1 - L) + 1 = 3 := by rw [Nat.add_sub_cancel_left]; rfl
    have hsub := two_mul_girth_subdivideCycleGraph_ge hnext_adj
      (finAddOne_ne (by omega)) (finAddOne_two_ne (by omega)) hchords_match
      (s := 2 ^ (L + 1 - L)) Nat.one_le_two_pow
    rwa [h2eq] at hsub
  have hGhat_girth_nat : L + 1 ≤ 2 * Ghat.girth := by
    have hIH : L ≤ 2 * (cycleWithChords (2 ^ L) D_old).girth := T.girth_ge
    omega
  have hlog_eq : Real.logb 2 (Fintype.card (Fin (2 ^ (L + 1))) : ℝ) = ((L + 1 : ℕ) : ℝ) := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    ring
  have hGhat_girth_real :
      Real.logb 2 (Fintype.card (Fin (2 ^ (L + 1))) : ℝ) / 2 ≤ (Ghat.girth : ℝ) := by
    rw [hlog_eq]
    have hcast : ((L + 1 : ℕ) : ℝ) ≤ 2 * (Ghat.girth : ℝ) := by exact_mod_cast hGhat_girth_nat
    linarith
  have hGhat_deg : ∀ v : Fin (2 ^ (L + 1)), Ghat.degree v = 2 ∨ Ghat.degree v = 3 := by
    intro v
    rcases degree_cycleWithChords (by omega : 3 ≤ 2 ^ (L + 1)) D_lift hD_lift_valid
      hD_lift_match v with ⟨h3, _⟩ | ⟨h2, _⟩
    · right; convert h3
    · left; convert h2
  -- Apply `lem_add_matching` to `Ghat`.
  have hadd := lem_add_matching Ghat (by rw [Fintype.card_fin]; exact h2L1) hGhat_deg
    hGhat_girth_real
  let M : Finset (Sym2 (Fin (2 ^ (L + 1)))) := hadd.choose
  have hM_spec := hadd.choose_spec
  obtain ⟨hM_match, hM_edges, hM_girth, hM_deg2⟩ := hM_spec
  -- Every edge of `M` is disjoint from `D_lift` (its endpoints have degree 2 in `Ghat`).
  have hM_disj_lift : ∀ e ∈ M, ∀ v ∈ e, ∀ d ∈ D_lift, v ∉ d := by
    intro e heM v hve d hdL hvd
    have hv2 : Ghat.degree v = 2 := (hM_edges e heM).2.2 v hve
    rcases degree_cycleWithChords (by omega : 3 ≤ 2 ^ (L + 1)) D_lift hD_lift_valid
      hD_lift_match v with ⟨h3, _⟩ | ⟨_, hno⟩
    · have hv3 : Ghat.degree v = 3 := by convert h3
      omega
    · exact hno d hdL hvd
  have hM_valid : ∀ e ∈ M, ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph (2 ^ (L + 1))).edgeSet := by
    intro e heM
    obtain ⟨hnd, hnotGhat, _⟩ := hM_edges e heM
    exact ⟨hnd, fun hC ↦ hnotGhat
      (SimpleGraph.edgeSet_mono (le_sup_left : SimpleGraph.cycleGraph (2 ^ (L + 1)) ≤ Ghat) hC)⟩
  -- `Ghat ⊔ fromEdgeSet M = cycleWithChords (2 ^ (L + 1)) (D_lift ∪ M)`.
  have hG'_eq : Ghat ⊔ SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin (2 ^ (L + 1))))) =
      cycleWithChords (2 ^ (L + 1)) (D_lift ∪ M) := by
    ext u v
    simp only [Ghat, cycleWithChords, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
      Finset.coe_union, Set.mem_union, Finset.mem_coe]
    tauto
  -- Lower bound `4 * M.card ≥ 2 ^ L`.
  have hM_card : 2 ^ L ≤ 4 * M.card := by
    let oddVerts : Finset (Fin (2 ^ (L + 1))) :=
      Finset.univ.filter fun v : Fin (2 ^ (L + 1)) ↦ v.val % 2 = 1
    have hodd_card : oddVerts.card = 2 ^ L := by
      have hpow2 : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
      let f : Fin (2 ^ L) → Fin (2 ^ (L + 1)) := fun u ↦ ⟨2 * u.val + 1, by
        have := u.isLt; omega⟩
      have hf_inj : Function.Injective f := fun u v h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
      have heq : oddVerts = Finset.univ.image f := by
        ext v
        simp only [oddVerts, mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro hodd
          refine ⟨⟨v.val / 2, by have := v.isLt; omega⟩, ?_⟩
          apply Fin.ext; dsimp [f]; omega
        · rintro ⟨u, rfl⟩; dsimp [f]; omega
      rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hodd_deg2 : ∀ v ∈ oddVerts, Ghat.degree v = 2 := by
      intro v hv
      have hodd : v.val % 2 = 1 := (mem_filter.mp hv).2
      rcases degree_cycleWithChords (by omega : 3 ≤ 2 ^ (L + 1)) D_lift hD_lift_valid
        hD_lift_match v with ⟨_, e, heL, hve⟩ | ⟨h2, _⟩
      · rcases Finset.mem_image.mp heL with ⟨e₀, _, rfl⟩
        rcases Sym2.mem_map.mp hve with ⟨u, _, hvu⟩
        have hv_val : v.val = 2 ^ (L + 1 - L) * u.val := (congrArg Fin.val hvu).symm
        have h21 : 2 ^ (L + 1 - L) = 2 := by rw [Nat.add_sub_cancel_left]; rfl
        rw [h21] at hv_val
        omega
      · convert h2
    let G' := Ghat ⊔ SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin (2 ^ (L + 1)))))
    let deg2After : Finset (Fin (2 ^ (L + 1))) :=
      Finset.univ.filter fun v ↦
        have := Classical.decRel G'.Adj
        G'.degree v = 2
    have hodd_sub : oddVerts ⊆ deg2After ∪ M.biUnion Sym2.toFinset := by
      intro v hv
      rw [mem_union]
      by_cases hinc : ∃ e ∈ M, v ∈ e
      · right
        rcases hinc with ⟨e, heM, hve⟩
        exact mem_biUnion.mpr ⟨e, heM, Sym2.mem_toFinset.mpr hve⟩
      · left
        push Not at hinc
        rw [mem_filter]
        refine ⟨mem_univ v, ?_⟩
        have hnbr_eq : G'.neighborFinset v = Ghat.neighborFinset v := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.sup_adj,
            SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
          constructor
          · rintro (hG | ⟨hwM, _⟩)
            · exact hG
            · exact (hinc s(v, w) hwM (Sym2.mem_mk_left v w)).elim
          · exact Or.inl
        have hdeg_eq : G'.degree v = Ghat.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr_eq,
            SimpleGraph.card_neighborFinset_eq_degree]
        have hcongr : (have := Classical.decRel G'.Adj; G'.degree v = 2) ↔ G'.degree v = 2 := by
          convert Iff.rfl
        rw [hcongr, hdeg_eq, hodd_deg2 v hv]
    have hcov_card : (M.biUnion Sym2.toFinset).card ≤ 2 * M.card := by
      calc
        (M.biUnion Sym2.toFinset).card
            ≤ ∑ e ∈ M, e.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ M, 2 := Finset.sum_le_sum fun e he ↦ by
            rw [Sym2.card_toFinset_of_not_isDiag e (hM_edges e he).1]
        _ = 2 * M.card := by simp [mul_comm]
    have hsqrt_le : Real.sqrt (Fintype.card (Fin (2 ^ (L + 1))) : ℝ) ≤ ((2 ^ (L - 1) : ℕ) : ℝ) := by
      rw [Fintype.card_fin]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have hnat : 2 ^ (L + 1) ≤ 2 ^ (L - 1) * 2 ^ (L - 1) := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hcast : ((2 ^ (L + 1) : ℕ) : ℝ) ≤ ((2 ^ (L - 1) : ℕ) : ℝ) * ((2 ^ (L - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      nlinarith
    have hdeg2_le : deg2After.card ≤ 2 ^ (L - 1) := by
      have hreal : (deg2After.card : ℝ) ≤ ((2 ^ (L - 1) : ℕ) : ℝ) := hM_deg2.trans hsqrt_le
      exact_mod_cast hreal
    have hcard_le : oddVerts.card ≤ deg2After.card + (M.biUnion Sym2.toFinset).card :=
      (Finset.card_le_card hodd_sub).trans (Finset.card_union_le _ _)
    have hpow_split : 2 ^ L = 2 * 2 ^ (L - 1) := by
      rw [← Nat.pow_succ', Nat.succ_eq_add_one, show L - 1 + 1 = L by omega]
    omega
  -- Assemble the new partition `parts' : Fin (k + 2) → Finset (Sym2 (Fin (2 ^ (L + 1))))`.
  let parts' : Fin (k + 2) → Finset (Sym2 (Fin (2 ^ (L + 1)))) := fun i ↦
    if hi : i.val < k + 1 then liftPow L (L + 1) (by omega) (T.parts ⟨i.val, hi⟩) else M
  have hunion_eq : Finset.univ.biUnion parts' = D_lift ∪ M := by
    ext e
    simp only [Finset.mem_biUnion, mem_univ, true_and, mem_union, D_lift, D_old, liftPow_biUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < k + 1
      · simp only [parts', hlt, ↓reduceDIte] at hi
        exact Or.inl ⟨⟨i.val, hlt⟩, hi⟩
      · simp only [parts', hlt, ↓reduceDIte] at hi
        exact Or.inr hi
    · rintro (hL_mem | hM_mem)
      · rcases hL_mem with ⟨i, hi⟩
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        simp only [parts', show i.val < k + 1 from i.isLt, ↓reduceDIte]
        exact hi
      · refine ⟨⟨k + 1, by omega⟩, ?_⟩
        simp [parts', hM_mem]
  have hgirth_new : k + 3 ≤ 2 * (cycleWithChords (2 ^ (L + 1)) (D_lift ∪ M)).girth := by
    rw [← hG'_eq]
    have hM_girth' : ((L + 1 : ℕ) : ℝ) / 2 ≤
        ((Ghat ⊔ SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin (2 ^ (L + 1)))))).girth : ℝ) := by
      have htmp := hM_girth
      rw [← hlog_eq]
      exact htmp
    have hreal : ((k + 3 : ℕ) : ℝ) ≤
        2 * ((Ghat ⊔ SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin (2 ^ (L + 1)))))).girth : ℝ) := by
      have : ((L + 1 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) := by push_cast [L]; ring
      linarith
    exact_mod_cast hreal
  refine
    { parts := parts'
      disjoint := fun i j hij ↦ by
        dsimp only
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        by_cases hi : i.val < k + 1 <;> by_cases hj : j.val < k + 1
        · simp only [parts', hi, hj, ↓reduceDIte] at he₁ he₂
          rcases Finset.mem_image.mp he₁ with ⟨e₁, h₁, rfl⟩
          rcases Finset.mem_image.mp he₂ with ⟨e₂, h₂, heq⟩
          have he12 : e₁ = e₂ := Sym2.map.injective (scalePow_injective L (L + 1) (by omega))
            heq.symm
          subst he12
          have hne_fin : (⟨i.val, hi⟩ : Fin (k + 1)) ≠ ⟨j.val, hj⟩ := fun h ↦
            hij (Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) h))
          exact Finset.disjoint_left.mp (T.disjoint hne_fin) h₁ h₂
        · simp only [parts', hi, hj, ↓reduceDIte] at he₁ he₂
          have heL : e ∈ D_lift := by
            dsimp only [D_lift, D_old]
            rw [liftPow_biUnion]; exact Finset.mem_biUnion.mpr ⟨⟨i.val, hi⟩, mem_univ _, he₁⟩
          induction e using Sym2.ind with
          | _ u w => exact hM_disj_lift _ he₂ u (Sym2.mem_mk_left u w) _ heL (Sym2.mem_mk_left u w)
        · simp only [parts', hi, hj, ↓reduceDIte] at he₁ he₂
          have heL : e ∈ D_lift := by
            dsimp only [D_lift, D_old]
            rw [liftPow_biUnion]; exact Finset.mem_biUnion.mpr ⟨⟨j.val, hj⟩, mem_univ _, he₂⟩
          induction e using Sym2.ind with
          | _ u w => exact hM_disj_lift _ he₁ u (Sym2.mem_mk_left u w) _ heL (Sym2.mem_mk_left u w)
        · exact hij (Fin.ext (by omega))
      valid := fun i e he ↦ by
        by_cases hi : i.val < k + 1
        · simp only [parts', hi, ↓reduceDIte] at he
          exact liftPow_valid (L₁ := L) (L₂ := L + 1) (by omega) (by omega)
            (T.valid ⟨i.val, hi⟩) e he
        · simp only [parts', hi, ↓reduceDIte] at he
          exact hM_valid e he
      isMatching := by
        rw [hunion_eq]
        refine IsEdgeMatching.mk fun e₁ h₁ e₂ h₂ v hv₁ hv₂ ↦ ?_
        rw [Finset.mem_coe, mem_union] at h₁ h₂
        rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2
        · exact hD_lift_match.eq_of_mem h1 h2 hv₁ hv₂
        · exact (hM_disj_lift e₂ h2 v hv₂ e₁ h1 hv₁).elim
        · exact (hM_disj_lift e₁ h1 v hv₁ e₂ h2 hv₂).elim
        · exact hM_match.eq_of_mem h1 h2 hv₁ hv₂
      card_ge := fun i ↦ by
        by_cases hi : i.val < k + 1
        · simp only [parts', hi, ↓reduceDIte, liftPow_card]
          exact T.card_ge ⟨i.val, hi⟩
        · have hi_eq : i.val = k + 1 := by omega
          simp only [parts', hi, ↓reduceDIte]
          rw [hi_eq]
          exact hM_card
      girth_ge := by
        rw [hunion_eq]
        exact hgirth_new }

/-- Recursive family of chord towers for all `k : ℕ` (`L = k + 2`). -/
private noncomputable def chordTower : (k : ℕ) → ChordTower k
  | 0 => towerBase
  | 1 => towerOne
  | k + 2 => towerStep (k := k + 1) (by omega) (chordTower (k + 1))

/-- At step `k → k + 1`, old parts (`i < k + 1`) are lifted via `liftPow (k + 2) (k + 3)`. -/
private theorem chordTower_parts_succ (k : ℕ) (i : Fin (k + 1)) :
    (chordTower (k + 1)).parts ⟨i.val, by omega⟩ =
      liftPow (k + 2) (k + 3) (by omega) ((chordTower k).parts i) := by
  cases k with
  | zero =>
    have hi : i.val = 0 := by omega
    have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp [chordTower, towerOne]
  | succ m =>
    simp only [chordTower, towerStep, show i.val < m + 1 + 1 from i.isLt, ↓reduceDIte]

/-- The union of the first `m + 1` parts of `chordTower k` (`m ≤ k`) equals the lift of all
chords of `chordTower m` from `2 ^ (m + 2)` to `2 ^ (k + 2)`. -/
private theorem chordTower_prefix_eq_liftPow (m : ℕ) :
    ∀ (k : ℕ) (hmk : m ≤ k),
      (Finset.univ.filter fun j : Fin (k + 1) ↦ j.val ≤ m).biUnion (chordTower k).parts =
        liftPow (m + 2) (k + 2) (by omega) (Finset.univ.biUnion (chordTower m).parts) := by
  intro k
  induction k with
  | zero =>
    intro hmk
    have hm0 : m = 0 := by omega
    subst hm0
    rw [liftPow_refl]
    ext e
    simp
  | succ r ih =>
    intro hmk
    by_cases hmeq : m = r + 1
    · subst hmeq
      rw [liftPow_refl]
      ext e
      simp only [Finset.mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, Nat.le_of_lt_succ a.isLt, ha⟩⟩
    · have hmr : m ≤ r := by omega
      have heq_step :
          (Finset.univ.filter fun j : Fin (r + 2) ↦ j.val ≤ m).biUnion
              (chordTower (r + 1)).parts =
            liftPow (r + 2) (r + 3) (by omega)
              ((Finset.univ.filter fun j : Fin (r + 1) ↦ j.val ≤ m).biUnion
                (chordTower r).parts) := by
        rw [liftPow_biUnion]
        ext e
        simp only [Finset.mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, he⟩
          refine ⟨⟨j.val, by omega⟩, hj, ?_⟩
          have hpart := chordTower_parts_succ r ⟨j.val, by omega⟩
          change e ∈ (chordTower (r + 1)).parts ⟨j.val, by omega⟩ at he
          rwa [hpart] at he
        · rintro ⟨j, hj, he⟩
          refine ⟨⟨j.val, by omega⟩, hj, ?_⟩
          have hpart := chordTower_parts_succ r j
          change e ∈ (chordTower (r + 1)).parts ⟨j.val, by omega⟩
          rwa [hpart]
      rw [heq_step, ih hmr, liftPow_comp]

/-- **Proposition (`prop:construction_G`)**: There exist universal constants `α, β > 0`
(specifically `α = 1 / 4` and `β = 1 / 8`) such that for every integer `L ≥ 2`, there exists a
graph `G` on `2 ^ L` vertices containing a Hamiltonian cycle `H` whose chord set
`D = E(G) \ E(H)` is a matching and admits a disjoint partition `D = F_1 ∪ ... ∪ F_{L-1}`
satisfying:
1. `|F_i| ≥ α * 2 ^ i` for every `i ∈ {1, ..., L - 1}`, and
2. `girth(H ∪ ⋃_{j=1}^i F_j) ≥ β * i * 2 ^ (L - i)` for every `i ∈ {1, ..., L - 1}`. -/
theorem prop_construction_G :
    ∃ (α β : ℝ), 0 < α ∧ 0 < β ∧
      ∀ (L : ℕ), 2 ≤ L →
        ∃ (G : SimpleGraph (Fin (2 ^ L))) (_ : DecidableRel G.Adj)
          (a : Fin (2 ^ L)) (H : G.Walk a a)
          (F : Fin (L - 1) → Finset (Sym2 (Fin (2 ^ L)))),
          H.IsHamiltonianCycle ∧
          IsEdgeMatching (chordFinset G H : Set (Sym2 (Fin (2 ^ L)))) ∧
          Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
          Finset.univ.biUnion F = chordFinset G H ∧
          (∀ i : Fin (L - 1), α * (2 : ℝ) ^ (i.val + 1) ≤ ((F i).card : ℝ)) ∧
          (∀ i : Fin (L - 1),
            β * ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L - (i.val + 1)) ≤
              ((SimpleGraph.fromEdgeSet (H.edges.toFinset : Set (Sym2 (Fin (2 ^ L)))) ⊔
                SimpleGraph.fromEdgeSet
                  (((Finset.univ.filter fun j : Fin (L - 1) ↦ j.val ≤ i.val).biUnion F :
                    Finset (Sym2 (Fin (2 ^ L)))) : Set (Sym2 (Fin (2 ^ L))))).girth : ℝ)) := by
  classical
  refine ⟨1 / 4, 1 / 8, by norm_num, by norm_num, ?_⟩
  intro L hL
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  have hsub1 : k + 2 - 1 = k + 1 := by omega
  let T := chordTower k
  let D : Finset (Sym2 (Fin (2 ^ (k + 2)))) := Finset.univ.biUnion T.parts
  let G := cycleWithChords (2 ^ (k + 2)) D
  have h2L : 4 ≤ 2 ^ (k + 2) := by
    have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hD_valid : ∀ e ∈ D, ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph (2 ^ (k + 2))).edgeSet := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
    exact T.valid i e hi
  obtain ⟨a, H, hH_ham, hH_edges, hchord_eq⟩ :=
    exists_hamCycle_cycleWithChords (by omega : 3 ≤ 2 ^ (k + 2)) D hD_valid
  let F : Fin (k + 2 - 1) → Finset (Sym2 (Fin (2 ^ (k + 2)))) := fun i ↦
    T.parts ⟨i.val, by omega⟩
  have hunion_F : Finset.univ.biUnion F = D := by
    ext e
    simp only [Finset.mem_biUnion, mem_univ, true_and, F, D]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by omega⟩, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by omega⟩, hi⟩⟩
  have hfromH : SimpleGraph.fromEdgeSet (H.edges.toFinset : Set (Sym2 (Fin (2 ^ (k + 2))))) =
      SimpleGraph.cycleGraph (2 ^ (k + 2)) := by
    rw [hH_edges, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
  refine ⟨G, Classical.decRel G.Adj, a, H, F, hH_ham, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hchord_eq]; exact T.isMatching
  · intro i j hij
    exact T.disjoint (fun h ↦ hij (Fin.ext (congrArg Fin.val h)))
  · rw [hunion_F, hchord_eq]
  · intro i
    have hnat : 2 ^ (i.val + 1) ≤ 4 * (F i).card := T.card_ge ⟨i.val, by omega⟩
    have hreal : ((2 : ℝ) ^ (i.val + 1)) ≤ 4 * ((F i).card : ℝ) := by exact_mod_cast hnat
    linarith
  · intro i
    rw [hfromH]
    set m := i.val
    set d := k - m
    have hmd : m + d = k := by omega
    have hpref_eq : (Finset.univ.filter fun j : Fin (k + 2 - 1) ↦ j.val ≤ i.val).biUnion F =
        (Finset.univ.filter fun j : Fin (k + 1) ↦ j.val ≤ m).biUnion T.parts := by
      ext e
      simp only [Finset.mem_biUnion, mem_filter, mem_univ, true_and, F]
      exact ⟨fun ⟨j, hj, he⟩ ↦ ⟨⟨j.val, by omega⟩, hj, he⟩,
        fun ⟨j, hj, he⟩ ↦ ⟨⟨j.val, by omega⟩, hj, he⟩⟩
    rw [hpref_eq]
    -- Identify prefix subgraph with `cycleWithChords (2 ^ (k + 2)) (liftPow (m + 2) (k + 2) _ D_m)`
    let D_m : Finset (Sym2 (Fin (2 ^ (m + 2)))) := Finset.univ.biUnion (chordTower m).parts
    have hD_m_valid : ∀ e ∈ D_m,
        ¬ e.IsDiag ∧ e ∉ (SimpleGraph.cycleGraph (2 ^ (m + 2))).edgeSet := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨j, _, hj⟩
      exact (chordTower m).valid j e hj
    have hmk : m ≤ k := by omega
    have hpref_lift :
        (Finset.univ.filter fun j : Fin (k + 1) ↦ j.val ≤ m).biUnion (chordTower k).parts =
          liftPow (m + 2) (k + 2) (by omega) D_m :=
      chordTower_prefix_eq_liftPow m k hmk
    have hpref_girth_nat :
        (m + 1) * 2 ^ (k + 2 - (m + 1)) ≤
          8 * (cycleWithChords (2 ^ (k + 2))
            ((Finset.univ.filter fun j : Fin (k + 1) ↦ j.val ≤ m).biUnion T.parts)).girth := by
      change (m + 1) * 2 ^ (k + 2 - (m + 1)) ≤
        8 * (cycleWithChords (2 ^ (k + 2))
          ((Finset.univ.filter fun j : Fin (k + 1) ↦ j.val ≤ m).biUnion
            (chordTower k).parts)).girth
      rw [hpref_lift]
      have h2m : 4 ≤ 2 ^ (m + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hiso := subdivideCycleGraphIsoLiftPow (m + 2) (k + 2) (by omega) (by omega) D_m
        hD_m_valid
      have hsub_ge : (2 ^ (k + 2 - (m + 2)) + 1) * (cycleWithChords (2 ^ (m + 2)) D_m).girth ≤
          2 * (cycleWithChords (2 ^ (k + 2))
            (liftPow (m + 2) (k + 2) (by omega) D_m)).girth := by
        rw [← hiso.girth_eq]
        have hne : Nonempty (Fin (2 ^ (m + 2))) := ⟨⟨0, by omega⟩⟩
        have hnext_adj : ∀ u : Fin (2 ^ (m + 2)),
            (cycleWithChords (2 ^ (m + 2)) D_m).Adj u
              (finAddOne (2 ^ (m + 2)) (Nat.two_pow_pos _) u) := by
          intro u; left
          rw [cycleGraph_adj_iff_finAddOne (by omega : 3 ≤ 2 ^ (m + 2))]
          exact Or.inl rfl
        have hchords_match : IsEdgeMatching
            {e ∈ (cycleWithChords (2 ^ (m + 2)) D_m).edgeSet |
              ∀ u v, e = s(u, v) →
                v ≠ finAddOne (2 ^ (m + 2)) (Nat.two_pow_pos _) u ∧
                u ≠ finAddOne (2 ^ (m + 2)) (Nat.two_pow_pos _) v} := by
          refine IsEdgeMatching.mk fun e₁ h₁ e₂ h₂ v hv₁ hv₂ ↦ ?_
          have hsub : ∀ e, e ∈ {e ∈ (cycleWithChords (2 ^ (m + 2)) D_m).edgeSet |
              ∀ u w, e = s(u, w) →
                w ≠ finAddOne (2 ^ (m + 2)) (Nat.two_pow_pos _) u ∧
                u ≠ finAddOne (2 ^ (m + 2)) (Nat.two_pow_pos _) w} → e ∈ (D_m : Set _) := by
            intro e he
            induction e using Sym2.ind with
            | _ u w =>
              rcases he.1 with hC | ⟨hD, _⟩
              · rw [cycleGraph_adj_iff_finAddOne (by omega : 3 ≤ 2 ^ (m + 2))] at hC
                rcases hC with h1 | h2
                · exact ((he.2 u w rfl).1 h1).elim
                · exact ((he.2 u w rfl).2 h2).elim
              · exact hD
          exact (chordTower m).isMatching.eq_of_mem (hsub e₁ h₁) (hsub e₂ h₂) hv₁ hv₂
        exact two_mul_girth_subdivideCycleGraph_ge hnext_adj
          (finAddOne_ne (by omega)) (finAddOne_two_ne (by omega)) hchords_match
          (s := 2 ^ (k + 2 - (m + 2))) Nat.one_le_two_pow
      have hgm : m + 2 ≤ 2 * (cycleWithChords (2 ^ (m + 2)) D_m).girth := (chordTower m).girth_ge
      have hstep1 : (2 ^ (k + 2 - (m + 2)) + 1) * (m + 2) ≤
          4 * (cycleWithChords (2 ^ (k + 2))
            (liftPow (m + 2) (k + 2) (by omega) D_m)).girth := by
        calc
          (2 ^ (k + 2 - (m + 2)) + 1) * (m + 2)
              ≤ (2 ^ (k + 2 - (m + 2)) + 1) * (2 * (cycleWithChords (2 ^ (m + 2)) D_m).girth) :=
                Nat.mul_le_mul_left _ hgm
          _ = 2 * ((2 ^ (k + 2 - (m + 2)) + 1) * (cycleWithChords (2 ^ (m + 2)) D_m).girth) := by
                ring
          _ ≤ 2 * (2 * (cycleWithChords (2 ^ (k + 2))
                (liftPow (m + 2) (k + 2) (by omega) D_m)).girth) :=
                Nat.mul_le_mul_left 2 hsub_ge
          _ = 4 * (cycleWithChords (2 ^ (k + 2))
                (liftPow (m + 2) (k + 2) (by omega) D_m)).girth := by ring
      have h1 : (m + 1) * 2 ^ (k + 2 - (m + 1)) = 2 * (2 ^ (k + 2 - (m + 2)) * (m + 1)) := by
        rw [show k + 2 - (m + 1) = (k + 2 - (m + 2)) + 1 by omega, Nat.pow_succ]; ring
      have h2 : 2 ^ (k + 2 - (m + 2)) * (m + 1) ≤ (2 ^ (k + 2 - (m + 2)) + 1) * (m + 2) :=
        Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
      omega
    have hreal : (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2 - (m + 1))) ≤
        8 * ((cycleWithChords (2 ^ (k + 2))
          ((Finset.univ.filter fun j : Fin (k + 1) ↦ j.val ≤ m).biUnion T.parts)).girth : ℝ) := by
      exact_mod_cast hpref_girth_nat
    change (1 / 8 : ℝ) * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2 - (m + 1)) ≤
      ((cycleWithChords (2 ^ (k + 2))
        ((Finset.univ.filter fun j : Fin (k + 1) ↦ j.val ≤ m).biUnion T.parts)).girth : ℝ)
    linarith

end Papers.arxiv_2608_22524
