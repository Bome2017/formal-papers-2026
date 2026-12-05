module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emre, Daniel C. Jerison, Ellen
   Veomett, "Connectivity of Districting Metagraphs", arXiv:2606.10152,
   https://arxiv.org/abs/2606.10152, DOI: https://doi.org/10.1007/s44007-026-00252-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10152.LockedSixGraph
public import PaperLib.Combinatorics.SimpleGraph.Districting.MonotoneLadder

import all Papers.arxiv_2606_10152.LockedSixGraph
import all Papers.arxiv_2606_10152.LockedSixCore

/-!
# Rotational Symmetry, Degree `8`, and the `6`-District Partition of `lockedSixGraph k`

This module constructs the `3`-fold rotational automorphism, exact maximum degree `8`, and
balanced connected `6`-district partition of `lockedSixGraph k` (`k ≥ 2`) for Theorem 2 of
`arXiv:2606.10152`:

* `lockedSixRotIso`: the `3`-fold rotational graph automorphism of `lockedSixGraph k`.
* `lockedSixNbrs`, `mem_lockedSixNbrs_of_adj`, `degree_lockedSixGraph_le_eight`,
  `degree_lockedSixGraph_R0`, `maxDegree_lockedSixGraph`: exact neighbor lists and maximum
  degree `8` for all `k ≥ 2`.
* `lockedSixColor`, `lockedSixPart`, `card_lockedSixPart`, `connected_lockedSixPart`,
  `lockedSixDistricting`, `card_lockedSixDistricting_parts`,
  `isDistricting_lockedSixDistricting`: the `6`-district partition into connected parts of size
  `2 * k ^ 2`.
-/

public section

namespace Papers.arxiv_2606_10152

open SimpleGraph
open scoped Papers.arxiv_2606_10152

/-! ### 1. `3`-Fold Rotational Automorphism -/

/-- `120°` cyclic permutation of the `15` core vertices (`c ↦ c + 1` in `Fin 3`). -/
def rotCore : CoreVertex → CoreVertex
  | .R0 c => .R0 (c + 1)
  | .R1 c => .R1 (c + 1)
  | .Y0 c => .Y0 (c + 1)
  | .Y1 c => .Y1 (c + 1)
  | .Y2 c => .Y2 (c + 1)

/-- `120°` cyclic permutation of `LockedSixVertex k` (`c ↦ c + 1` in `Fin 3`). -/
def rotVertex {k : ℕ} : LockedSixVertex k → LockedSixVertex k
  | .core v => .core (rotCore v)
  | .yout s c => .yout s (c + 1)
  | .gt t c => .gt t (c + 1)
  | .rt t c => .rt t (c + 1)
  | .yt t c => .yt t (c + 1)
  | .ycap c => .ycap (c + 1)
  | .rcap1 c => .rcap1 (c + 1)
  | .rcap2 c => .rcap2 (c + 1)

private lemma fin3_add3 (c : Fin 3) : c + 1 + 1 + 1 = c := by fin_cases c <;> decide
private lemma fin3_add1_add2 (c : Fin 3) : c + 1 + 2 = c := by fin_cases c <;> decide

private lemma rotCore_iter3 (v : CoreVertex) : rotCore (rotCore (rotCore v)) = v := by
  cases v <;> simp [rotCore, fin3_add3]

/-- Applying `rotVertex` three times is the identity. -/
theorem rotVertex_iter3 {k : ℕ} (v : LockedSixVertex k) :
    rotVertex (rotVertex (rotVertex v)) = v := by
  cases v <;> simp [rotVertex, rotCore_iter3, fin3_add3]

private lemma rotVertex_tubeMap {k : ℕ} (c : Fin 3) (w : TubeVertex (k ^ 2 - 2)) :
    rotVertex (tubeMap k c w) = tubeMap k (c + 1) w := by
  cases w with
  | base j => fin_cases j <;> simp [tubeMap, rotVertex, rotCore]
  | ring t j => fin_cases j <;> simp [tubeMap, rotVertex]
  | ycap | rcap1 | rcap2 => rfl

private lemma rotVertex_youtStep {k : ℕ} (s : ℕ) (c : Fin 3) :
    rotVertex (youtStep k s c) = youtStep k s (c + 1) := by
  by_cases hs : s + 1 < k ^ 2 - 2
  · simp [youtStep, dite_eq_left hs, rotVertex]
  · simp [youtStep, dite_eq_right hs, rotVertex, rotCore]

private lemma mem_prismChainEdges_iff {V : Type*} (f : ℕ → Fin 3 → V) (b₀ b₁ b₂ : V) :
    ∀ {m : ℕ} {p : V × V}, 1 ≤ m →
      (p ∈ prismChainEdges f b₀ b₁ b₂ m ↔
        ∃ n < m,
          let a : Fin 3 → V := match n with
            | 0 => fun j ↦ match j with | 0 => b₀ | 1 => b₁ | 2 => b₂
            | n' + 1 => f n'
          p ∈ prismEdges (a 0) (a 1) (a 2) (f n 0) (f n 1) (f n 2))
  | 0, _, hm => by omega
  | 1, p, _ => by
    simp only [prismChainEdges]
    exact ⟨fun hp ↦ ⟨0, zero_lt_one, hp⟩, fun ⟨n, hn, hp⟩ ↦ by
      have : n = 0 := by omega
      subst this; exact hp⟩
  | m + 2, p, _ => by
    simp only [prismChainEdges, List.mem_append]
    rw [mem_prismChainEdges_iff f b₀ b₁ b₂ (by omega)]
    constructor
    · rintro (hp | ⟨n, hn, hp⟩)
      · exact ⟨m + 1, Nat.lt_succ_self _, hp⟩
      · exact ⟨n, Nat.lt_succ_of_lt hn, hp⟩
    · rintro ⟨n, hn, hp⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hlt
      · exact .inl hp
      · exact .inr ⟨n, hlt, hp⟩

private lemma prismEdges_eq {V : Type*} (a₀ a₁ a₂ b₀ b₁ b₂ : V) :
    prismEdges a₀ a₁ a₂ b₀ b₁ b₂ =
      [(a₀, b₂), (b₀, b₂), (b₁, b₂), (a₁, b₁), (a₂, b₁), (b₀, b₁), (a₀, b₀), (a₁, b₀),
        (a₂, b₂)] := rfl

private lemma coreIntEdges_eq :
    coreIntEdges =
      [(.Y2 1, .Y1 1), (.R0 2, .Y0 2), (.Y0 2, .Y1 1), (.R0 2, .R1 0), (.Y2 2, .Y1 2),
       (.Y2 0, .Y1 0), (.Y1 1, .Y0 1), (.Y1 0, .Y0 0), (.Y1 2, .Y0 2), (.Y1 1, .R1 2),
       (.R1 2, .Y0 1), (.Y1 0, .R1 1), (.R1 1, .Y0 0), (.Y1 2, .R1 0), (.R0 0, .Y1 2),
       (.Y2 1, .Y1 2), (.Y0 0, .Y1 2), (.Y2 0, .Y1 1), (.R0 2, .Y1 1), (.R0 1, .Y1 0),
       (.Y2 2, .Y1 0), (.Y0 1, .Y1 0), (.Y2 1, .Y0 2), (.R1 0, .Y0 2), (.Y2 0, .Y0 1),
       (.R0 1, .Y0 1), (.Y2 2, .Y0 0), (.R0 0, .Y0 0), (.R0 1, .R1 2), (.R0 2, .R1 2),
       (.R0 0, .R1 1), (.R0 1, .R1 1), (.R0 0, .R1 0), (.R0 0, .R0 2), (.R0 1, .R0 2),
       (.R0 0, .R0 1)] := rfl

private lemma mem_prismEdges_rot {V : Type*} (rot : V → V) (a b : Fin 3 → V)
    (ha : ∀ i : Fin 3, rot (a i) = a (i + 1)) (hb : ∀ i : Fin 3, rot (b i) = b (i + 1))
    {u v : V} (hp : (u, v) ∈ prismEdges (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)) :
    (rot u, rot v) ∈ prismEdges (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) ∨
      (rot v, rot u) ∈ prismEdges (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) := by
  simp only [prismEdges_eq, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
  rcases hp with h | h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h <;>
    simp [ha 0, ha 1, ha 2, hb 0, hb 1, hb 2]

private lemma mem_coreIntEdges_rot {p : CoreVertex × CoreVertex} (hp : p ∈ coreIntEdges) :
    (rotCore p.1, rotCore p.2) ∈ coreIntEdges ∨
      (rotCore p.2, rotCore p.1) ∈ coreIntEdges := by
  simp only [coreIntEdges_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma mem_lockedSixEdgesOf_rot {k : ℕ} (hk : 2 ≤ k) {u v : LockedSixVertex k}
    (hp : (u, v) ∈ lockedSixEdgesOf k hk) :
    (rotVertex u, rotVertex v) ∈ lockedSixEdgesOf k hk ∨
      (rotVertex v, rotVertex u) ∈ lockedSixEdgesOf k hk := by
  have hM : 1 ≤ k ^ 2 - 2 := two_le_sq hk
  simp only [lockedSixEdgesOf, List.mem_append, List.mem_map] at hp ⊢
  rcases hp with ((((⟨p, hp, heq⟩ | ⟨p, hp, heq⟩) | ⟨p, hp, heq⟩) | ⟨p, hp, heq⟩) | (hp | hp))
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
    exact .inl (.inl (.inl (.inr
      ⟨p, hp, Prod.ext (rotVertex_tubeMap 2 p.1).symm (rotVertex_tubeMap 2 p.2).symm⟩)))
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
    exact .inl (.inl (.inl (.inl (.inl
      ⟨p, hp, Prod.ext (rotVertex_tubeMap 1 p.1).symm (rotVertex_tubeMap 1 p.2).symm⟩))))
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
    exact .inl (.inl (.inl (.inl (.inr
      ⟨p, hp, Prod.ext (rotVertex_tubeMap 0 p.1).symm (rotVertex_tubeMap 0 p.2).symm⟩))))
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
    rcases mem_coreIntEdges_rot hp with h1 | h1
    · exact .inl (.inl (.inr ⟨(rotCore p.1, rotCore p.2), h1, rfl⟩))
    · exact .inr (.inl (.inr ⟨(rotCore p.2, rotCore p.1), h1, rfl⟩))
  · rw [mem_prismChainEdges_iff _ _ _ _ hM] at hp
    obtain ⟨n, hn, hpe⟩ := hp
    have hrot : (rotVertex u, rotVertex v) ∈ prismChainEdges (youtStep k)
        (.yout ⟨0, hM⟩ 0) (.yout ⟨0, hM⟩ 1) (.yout ⟨0, hM⟩ 2) (k ^ 2 - 2) ∨
        (rotVertex v, rotVertex u) ∈ prismChainEdges (youtStep k)
        (.yout ⟨0, hM⟩ 0) (.yout ⟨0, hM⟩ 1) (.yout ⟨0, hM⟩ 2) (k ^ 2 - 2) := by
      rcases n with _ | n'
      · exact (mem_prismEdges_rot rotVertex (fun j ↦ LockedSixVertex.yout ⟨0, hM⟩ j)
          (youtStep k 0) (fun _ ↦ rfl) (fun j ↦ rotVertex_youtStep 0 j) hpe).imp
          (fun h ↦ (mem_prismChainEdges_iff _ _ _ _ hM).mpr ⟨0, hn, h⟩)
          (fun h ↦ (mem_prismChainEdges_iff _ _ _ _ hM).mpr ⟨0, hn, h⟩)
      · exact (mem_prismEdges_rot rotVertex (youtStep k n') (youtStep k (n' + 1))
          (fun j ↦ rotVertex_youtStep n' j) (fun j ↦ rotVertex_youtStep (n' + 1) j) hpe).imp
          (fun h ↦ (mem_prismChainEdges_iff _ _ _ _ hM).mpr ⟨n' + 1, hn, h⟩)
          (fun h ↦ (mem_prismChainEdges_iff _ _ _ _ hM).mpr ⟨n' + 1, hn, h⟩)
    exact hrot.imp (fun h ↦ .inr (.inl h)) (fun h ↦ .inr (.inl h))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h <;> simp [rotVertex]

private lemma adj_rotVertex {k : ℕ} {u v : LockedSixVertex k}
    (h : (lockedSixGraph k).Adj u v) :
    (lockedSixGraph k).Adj (rotVertex u) (rotVertex v) := by
  by_cases hk : 2 ≤ k
  · have hE := (lockedSixGraph_adj_iff_edges hk u v).mp h
    refine (lockedSixGraph_adj_iff_edges hk _ _).mpr ?_
    rcases hE with h1 | h1
    · exact mem_lockedSixEdgesOf_rot hk h1
    · exact (mem_lockedSixEdgesOf_rot hk h1).symm
  · have hnil : lockedSixEdgeList k = [] := dite_eq_right hk
    rcases h with ⟨_, h1 | h1⟩ <;> simp [hnil] at h1

/-- The `3`-fold rotational graph automorphism of `lockedSixGraph k` cycling `c ↦ c + 1`. -/
def lockedSixRotIso (k : ℕ) : lockedSixGraph k ≃g lockedSixGraph k where
  toFun := rotVertex
  invFun v := rotVertex (rotVertex v)
  left_inv v := rotVertex_iter3 v
  right_inv v := rotVertex_iter3 v
  map_rel_iff' {u v} := by
    refine ⟨fun h ↦ ?_, adj_rotVertex⟩
    have h' : (lockedSixGraph k).Adj (rotVertex u) (rotVertex v) := h
    have h3 := adj_rotVertex (adj_rotVertex h')
    rwa [rotVertex_iter3, rotVertex_iter3] at h3

@[simp]
theorem lockedSixRotIso_apply (k : ℕ) (v : LockedSixVertex k) :
    lockedSixRotIso k v = rotVertex v := by rfl

/-! ### 2. Exact Neighbor Lists and Maximum Degree `8` -/

/-- Core-internal neighbor list of each of the `15` core vertices. -/
def coreNbrs : CoreVertex → List CoreVertex
  | .R0 c => [.R0 (c + 1), .R0 (c + 2), .R1 c, .R1 (c + 1), .Y0 c, .Y1 (c + 2)]
  | .R1 c => [.R0 c, .R0 (c + 2), .Y0 (c + 2), .Y1 (c + 2)]
  | .Y0 c => [.R0 c, .R1 (c + 1), .Y1 c, .Y1 (c + 2), .Y2 (c + 2)]
  | .Y1 c => [.R0 (c + 1), .R1 (c + 1), .Y0 c, .Y0 (c + 1), .Y2 c, .Y2 (c + 2)]
  | .Y2 c => [.Y0 (c + 1), .Y1 c, .Y1 (c + 1), .Y2 (c + 1), .Y2 (c + 2)]

@[simp] theorem coreNbrs_R0 (c : Fin 3) :
    coreNbrs (.R0 c) = [.R0 (c + 1), .R0 (c + 2), .R1 c, .R1 (c + 1), .Y0 c, .Y1 (c + 2)] := by rfl
@[simp] theorem coreNbrs_R1 (c : Fin 3) :
    coreNbrs (.R1 c) = [.R0 c, .R0 (c + 2), .Y0 (c + 2), .Y1 (c + 2)] := by rfl
@[simp] theorem coreNbrs_Y0 (c : Fin 3) :
    coreNbrs (.Y0 c) = [.R0 c, .R1 (c + 1), .Y1 c, .Y1 (c + 2), .Y2 (c + 2)] := by rfl
@[simp] theorem coreNbrs_Y1 (c : Fin 3) :
    coreNbrs (.Y1 c) = [.R0 (c + 1), .R1 (c + 1), .Y0 c, .Y0 (c + 1), .Y2 c, .Y2 (c + 2)] := by rfl
@[simp] theorem coreNbrs_Y2 (c : Fin 3) :
    coreNbrs (.Y2 c) = [.Y0 (c + 1), .Y1 c, .Y1 (c + 1), .Y2 (c + 1), .Y2 (c + 2)] := by rfl

private lemma mem_coreNbrs_of_coreIntEdges {p : CoreVertex × CoreVertex} (hp : p ∈ coreIntEdges) :
    p.2 ∈ coreNbrs p.1 ∧ p.1 ∈ coreNbrs p.2 := by
  simp only [coreIntEdges_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- For `k ≥ 2`, the tube depth `k ^ 2 - 2` is positive. -/
theorem zero_lt_lockedSixM {k : ℕ} (hk : 2 ≤ k) : 0 < k ^ 2 - 2 := two_le_sq hk

/-- Exact duplicate-free neighbor list of every vertex of `lockedSixGraph k` (`k ≥ 2`). -/
def lockedSixNbrs (k : ℕ) (hk : 2 ≤ k) : LockedSixVertex k → List (LockedSixVertex k)
  | .core u =>
    let h0 : 0 < k ^ 2 - 2 := zero_lt_lockedSixM hk
    let last : Fin (k ^ 2 - 2) := ⟨k ^ 2 - 2 - 1, Nat.sub_lt h0 zero_lt_one⟩
    (coreNbrs u).map .core ++ match u with
      | .R0 c => [.gt ⟨0, h0⟩ c, .rt ⟨0, h0⟩ c]
      | .R1 c => [.gt ⟨0, h0⟩ (c + 2), .yt ⟨0, h0⟩ (c + 2)]
      | .Y0 c => [.rt ⟨0, h0⟩ c, .yt ⟨0, h0⟩ c]
      | .Y1 _ => []
      | .Y2 c => [.yout last c, .yout last (c + 1)]
  | .yout s c =>
    [.yout s (c + 1), .yout s (c + 2)] ++
    (if hs : 0 < s.1 then
      [.yout ⟨s.1 - 1, by omega⟩ c, .yout ⟨s.1 - 1, by omega⟩ (c + 1)]
     else []) ++
    (if hs : s.1 + 1 < k ^ 2 - 2 then
      [.yout ⟨s.1 + 1, hs⟩ c, .yout ⟨s.1 + 1, hs⟩ (c + 2)]
     else [.core (.Y2 c), .core (.Y2 (c + 2))])
  | .gt t c =>
    [.rt t c, .yt t c] ++
    (if ht : 0 < t.1 then
      [.gt ⟨t.1 - 1, by omega⟩ c, .rt ⟨t.1 - 1, by omega⟩ c]
     else [.core (.R1 (c + 1)), .core (.R0 c)]) ++
    (if ht : t.1 + 1 < k ^ 2 - 2 then
      [.gt ⟨t.1 + 1, ht⟩ c, .yt ⟨t.1 + 1, ht⟩ c]
     else [.ycap c, .rcap1 c, .rcap2 c])
  | .rt t c =>
    [.gt t c, .yt t c] ++
    (if ht : 0 < t.1 then
      [.rt ⟨t.1 - 1, by omega⟩ c, .yt ⟨t.1 - 1, by omega⟩ c]
     else [.core (.R0 c), .core (.Y0 c)]) ++
    (if ht : t.1 + 1 < k ^ 2 - 2 then
      [.gt ⟨t.1 + 1, ht⟩ c, .rt ⟨t.1 + 1, ht⟩ c]
     else [.ycap c, .rcap1 c])
  | .yt t c =>
    [.gt t c, .rt t c] ++
    (if ht : 0 < t.1 then
      [.gt ⟨t.1 - 1, by omega⟩ c, .yt ⟨t.1 - 1, by omega⟩ c]
     else [.core (.R1 (c + 1)), .core (.Y0 c)]) ++
    (if ht : t.1 + 1 < k ^ 2 - 2 then
      [.rt ⟨t.1 + 1, ht⟩ c, .yt ⟨t.1 + 1, ht⟩ c]
     else [.ycap c])
  | .ycap c =>
    let last : Fin (k ^ 2 - 2) := ⟨k ^ 2 - 2 - 1, Nat.sub_lt (zero_lt_lockedSixM hk) zero_lt_one⟩
    [.gt last c, .rt last c, .yt last c, .rcap1 c, .rcap2 c]
  | .rcap1 c =>
    let last : Fin (k ^ 2 - 2) := ⟨k ^ 2 - 2 - 1, Nat.sub_lt (zero_lt_lockedSixM hk) zero_lt_one⟩
    [.gt last c, .rt last c, .ycap c, .rcap2 c]
  | .rcap2 c =>
    let last : Fin (k ^ 2 - 2) := ⟨k ^ 2 - 2 - 1, Nat.sub_lt (zero_lt_lockedSixM hk) zero_lt_one⟩
    [.gt last c, .ycap c, .rcap1 c]

@[simp] theorem lockedSixNbrs_core {k : ℕ} (hk : 2 ≤ k) (u : CoreVertex) :
    lockedSixNbrs k hk (.core u) =
      let h0 : 0 < k ^ 2 - 2 := zero_lt_lockedSixM hk
      let last : Fin (k ^ 2 - 2) := ⟨k ^ 2 - 2 - 1, Nat.sub_lt h0 zero_lt_one⟩
      (coreNbrs u).map .core ++ match u with
        | .R0 c => [.gt ⟨0, h0⟩ c, .rt ⟨0, h0⟩ c]
        | .R1 c => [.gt ⟨0, h0⟩ (c + 2), .yt ⟨0, h0⟩ (c + 2)]
        | .Y0 c => [.rt ⟨0, h0⟩ c, .yt ⟨0, h0⟩ c]
        | .Y1 _ => []
        | .Y2 c => [.yout last c, .yout last (c + 1)] := by rfl

@[simp] theorem lockedSixNbrs_yout {k : ℕ} (hk : 2 ≤ k) (s : Fin (k ^ 2 - 2)) (c : Fin 3) :
    lockedSixNbrs k hk (.yout s c) =
      [.yout s (c + 1), .yout s (c + 2)] ++
      (if hs : 0 < s.1 then
        [.yout ⟨s.1 - 1, by omega⟩ c, .yout ⟨s.1 - 1, by omega⟩ (c + 1)]
       else []) ++
      (if hs : s.1 + 1 < k ^ 2 - 2 then
        [.yout ⟨s.1 + 1, hs⟩ c, .yout ⟨s.1 + 1, hs⟩ (c + 2)]
       else [.core (.Y2 c), .core (.Y2 (c + 2))]) := by rfl

@[simp] theorem lockedSixNbrs_gt {k : ℕ} (hk : 2 ≤ k) (t : Fin (k ^ 2 - 2)) (c : Fin 3) :
    lockedSixNbrs k hk (.gt t c) =
      [.rt t c, .yt t c] ++
      (if ht : 0 < t.1 then
        [.gt ⟨t.1 - 1, by omega⟩ c, .rt ⟨t.1 - 1, by omega⟩ c]
       else [.core (.R1 (c + 1)), .core (.R0 c)]) ++
      (if ht : t.1 + 1 < k ^ 2 - 2 then
        [.gt ⟨t.1 + 1, ht⟩ c, .yt ⟨t.1 + 1, ht⟩ c]
       else [.ycap c, .rcap1 c, .rcap2 c]) := by rfl

@[simp] theorem lockedSixNbrs_rt {k : ℕ} (hk : 2 ≤ k) (t : Fin (k ^ 2 - 2)) (c : Fin 3) :
    lockedSixNbrs k hk (.rt t c) =
      [.gt t c, .yt t c] ++
      (if ht : 0 < t.1 then
        [.rt ⟨t.1 - 1, by omega⟩ c, .yt ⟨t.1 - 1, by omega⟩ c]
       else [.core (.R0 c), .core (.Y0 c)]) ++
      (if ht : t.1 + 1 < k ^ 2 - 2 then
        [.gt ⟨t.1 + 1, ht⟩ c, .rt ⟨t.1 + 1, ht⟩ c]
       else [.ycap c, .rcap1 c]) := by rfl

@[simp] theorem lockedSixNbrs_yt {k : ℕ} (hk : 2 ≤ k) (t : Fin (k ^ 2 - 2)) (c : Fin 3) :
    lockedSixNbrs k hk (.yt t c) =
      [.gt t c, .rt t c] ++
      (if ht : 0 < t.1 then
        [.gt ⟨t.1 - 1, by omega⟩ c, .yt ⟨t.1 - 1, by omega⟩ c]
       else [.core (.R1 (c + 1)), .core (.Y0 c)]) ++
      (if ht : t.1 + 1 < k ^ 2 - 2 then
        [.rt ⟨t.1 + 1, ht⟩ c, .yt ⟨t.1 + 1, ht⟩ c]
       else [.ycap c]) := by rfl

@[simp] theorem lockedSixNbrs_ycap {k : ℕ} (hk : 2 ≤ k) (c : Fin 3) :
    lockedSixNbrs k hk (.ycap c) =
      let last : Fin (k ^ 2 - 2) := ⟨k ^ 2 - 2 - 1, Nat.sub_lt (zero_lt_lockedSixM hk) zero_lt_one⟩
      [.gt last c, .rt last c, .yt last c, .rcap1 c, .rcap2 c] := by rfl

@[simp] theorem lockedSixNbrs_rcap1 {k : ℕ} (hk : 2 ≤ k) (c : Fin 3) :
    lockedSixNbrs k hk (.rcap1 c) =
      let last : Fin (k ^ 2 - 2) := ⟨k ^ 2 - 2 - 1, Nat.sub_lt (zero_lt_lockedSixM hk) zero_lt_one⟩
      [.gt last c, .rt last c, .ycap c, .rcap2 c] := by rfl

@[simp] theorem lockedSixNbrs_rcap2 {k : ℕ} (hk : 2 ≤ k) (c : Fin 3) :
    lockedSixNbrs k hk (.rcap2 c) =
      let last : Fin (k ^ 2 - 2) := ⟨k ^ 2 - 2 - 1, Nat.sub_lt (zero_lt_lockedSixM hk) zero_lt_one⟩
      [.gt last c, .ycap c, .rcap1 c] := by rfl

private lemma lockedSixNbrs_length_le_eight {k : ℕ} (hk : 2 ≤ k) (v : LockedSixVertex k) :
    (lockedSixNbrs k hk v).length ≤ 8 := by
  cases v with
  | core u => cases u <;> simp [lockedSixNbrs, coreNbrs]
  | yout s c => simp only [lockedSixNbrs, List.length_append]; split_ifs <;> simp
  | gt t c => simp only [lockedSixNbrs, List.length_append]; split_ifs <;> simp
  | rt t c => simp only [lockedSixNbrs, List.length_append]; split_ifs <;> simp
  | yt t c => simp only [lockedSixNbrs, List.length_append]; split_ifs <;> simp
  | ycap c | rcap1 c | rcap2 c => simp [lockedSixNbrs]

private lemma mem_lockedSixNbrs_of_tubeEdge {k : ℕ} (hk : 2 ≤ k) (c : Fin 3)
    {p : TubeVertex (k ^ 2 - 2) × TubeVertex (k ^ 2 - 2)}
    (hp : p ∈ tubeIntEdges (k ^ 2 - 2)) :
    tubeMap k c p.2 ∈ lockedSixNbrs k hk (tubeMap k c p.1) ∧
      tubeMap k c p.1 ∈ lockedSixNbrs k hk (tubeMap k c p.2) := by
  have hM : 0 < k ^ 2 - 2 := two_le_sq hk
  have hlast_not : ¬ ((k ^ 2 - 2 - 1) + 1 < k ^ 2 - 2) := by omega
  simp only [tubeIntEdges, dite_eq_left hM, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hp
  · simp [tubeMap, lockedSixNbrs]
  · simp [tubeMap, lockedSixNbrs, dite_eq_right hlast_not]
  · simp [tubeMap, lockedSixNbrs]
  · simp [tubeMap, lockedSixNbrs, dite_eq_right hlast_not]
  · simp [tubeMap, lockedSixNbrs, dite_eq_right hlast_not]
  · simp [tubeMap, lockedSixNbrs]
  · simp [tubeMap, lockedSixNbrs, dite_eq_right hlast_not]
  · simp [tubeMap, lockedSixNbrs, dite_eq_right hlast_not]
  · simp [tubeMap, lockedSixNbrs, dite_eq_right hlast_not]
  · rw [mem_prismChainEdges_iff _ _ _ _ hM] at hp
    obtain ⟨n, hn, hpe⟩ := hp
    rcases n with _ | n'
    · have h0 : ∀ j : Fin 3, tubeStep (k ^ 2 - 2) 0 j = .ring ⟨0, hM⟩ j :=
        fun _ ↦ dite_eq_left hM
      simp only [h0, prismEdges_eq, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [tubeMap, lockedSixNbrs, fin3_add1_add2]
    · have hn' : n' < k ^ 2 - 2 := by omega
      have h1 : ∀ j : Fin 3, tubeStep (k ^ 2 - 2) n' j = .ring ⟨n', hn'⟩ j :=
        fun _ ↦ dite_eq_left hn'
      have h2 : ∀ j : Fin 3, tubeStep (k ^ 2 - 2) (n' + 1) j = .ring ⟨n' + 1, hn⟩ j :=
        fun _ ↦ dite_eq_left hn
      simp only [h1, h2, prismEdges_eq, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [tubeMap, lockedSixNbrs, dite_eq_left hn]
      · simp [tubeMap, lockedSixNbrs]
      · simp [tubeMap, lockedSixNbrs]
      · simp [tubeMap, lockedSixNbrs, dite_eq_left hn]
      · simp [tubeMap, lockedSixNbrs, dite_eq_left hn]
      · simp [tubeMap, lockedSixNbrs]
      · simp [tubeMap, lockedSixNbrs, dite_eq_left hn]
      · simp [tubeMap, lockedSixNbrs, dite_eq_left hn]
      · simp [tubeMap, lockedSixNbrs, dite_eq_left hn]

private lemma mem_lockedSixNbrs_of_youtPrism {k : ℕ} (hk : 2 ≤ k)
    {p : LockedSixVertex k × LockedSixVertex k}
    (hp : p ∈ prismChainEdges (youtStep k) (.yout ⟨0, two_le_sq hk⟩ 0)
      (.yout ⟨0, two_le_sq hk⟩ 1) (.yout ⟨0, two_le_sq hk⟩ 2) (k ^ 2 - 2)) :
    p.2 ∈ lockedSixNbrs k hk p.1 ∧ p.1 ∈ lockedSixNbrs k hk p.2 := by
  have hM : 0 < k ^ 2 - 2 := two_le_sq hk
  rw [mem_prismChainEdges_iff _ _ _ _ hM] at hp
  obtain ⟨n, hn, hpe⟩ := hp
  have hpe' : p ∈ prismEdges (.yout ⟨n, hn⟩ 0) (.yout ⟨n, hn⟩ 1) (.yout ⟨n, hn⟩ 2)
      (youtStep k n 0) (youtStep k n 1) (youtStep k n 2) := by
    rcases n with _ | n'
    · exact hpe
    · simpa only [youtStep, dite_eq_left hn] using hpe
  by_cases hs : n + 1 < k ^ 2 - 2
  · have hb : ∀ j, youtStep k n j = .yout ⟨n + 1, hs⟩ j := fun _ ↦ dite_eq_left hs
    simp only [hb, prismEdges_eq, List.mem_cons, List.not_mem_nil, or_false] at hpe'
    rcases hpe' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [lockedSixNbrs, dite_eq_left hs]
    · simp [lockedSixNbrs]
    · simp [lockedSixNbrs]
    · simp [lockedSixNbrs, dite_eq_left hs]
    · simp [lockedSixNbrs, dite_eq_left hs]
    · simp [lockedSixNbrs]
    · simp [lockedSixNbrs, dite_eq_left hs]
    · simp [lockedSixNbrs, dite_eq_left hs]
    · simp [lockedSixNbrs, dite_eq_left hs]
  · have hn_eq : n = k ^ 2 - 2 - 1 := by omega
    have hfin : (⟨n, hn⟩ : Fin (k ^ 2 - 2)) = ⟨k ^ 2 - 2 - 1, Nat.sub_lt hM zero_lt_one⟩ :=
      Fin.ext hn_eq
    have hb : ∀ j, youtStep k n j = .core (.Y2 j) := fun _ ↦ dite_eq_right hs
    simp only [hb, prismEdges_eq, List.mem_cons, List.not_mem_nil, or_false] at hpe'
    rcases hpe' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [lockedSixNbrs, dite_eq_right hs, hfin]
    · simp [lockedSixNbrs, coreNbrs]
    · simp [lockedSixNbrs, coreNbrs]
    · simp [lockedSixNbrs, dite_eq_right hs, hfin]
    · simp [lockedSixNbrs, dite_eq_right hs, hfin]
    · simp [lockedSixNbrs, coreNbrs]
    · simp [lockedSixNbrs, dite_eq_right hs, hfin]
    · simp [lockedSixNbrs, dite_eq_right hs, hfin]
    · simp [lockedSixNbrs, dite_eq_right hs, hfin]

private lemma mem_lockedSixNbrs_of_mem_edges {k : ℕ} (hk : 2 ≤ k) {u v : LockedSixVertex k}
    (hp : (u, v) ∈ lockedSixEdgesOf k hk) :
    v ∈ lockedSixNbrs k hk u ∧ u ∈ lockedSixNbrs k hk v := by
  simp only [lockedSixEdgesOf, List.mem_append, List.mem_map] at hp
  rcases hp with ((((⟨p, hp, heq⟩ | ⟨p, hp, heq⟩) | ⟨p, hp, heq⟩) | ⟨p, hp, heq⟩) | (hp | hp))
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact mem_lockedSixNbrs_of_tubeEdge hk 2 hp
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact mem_lockedSixNbrs_of_tubeEdge hk 1 hp
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact mem_lockedSixNbrs_of_tubeEdge hk 0 hp
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
    obtain ⟨h1, h2⟩ := mem_coreNbrs_of_coreIntEdges hp
    exact ⟨List.mem_append_left _ (List.mem_map_of_mem h1),
      List.mem_append_left _ (List.mem_map_of_mem h2)⟩
  · exact mem_lockedSixNbrs_of_youtPrism hk hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h <;> simp [lockedSixNbrs]

/-- Every neighbor of `u` in `lockedSixGraph k` (`k ≥ 2`) belongs to `lockedSixNbrs k hk u`. -/
theorem mem_lockedSixNbrs_of_adj {k : ℕ} (hk : 2 ≤ k) {u v : LockedSixVertex k}
    (h : (lockedSixGraph k).Adj u v) : v ∈ lockedSixNbrs k hk u := by
  rcases (lockedSixGraph_adj_iff_edges hk u v).mp h with h1 | h1
  · exact (mem_lockedSixNbrs_of_mem_edges hk h1).1
  · exact (mem_lockedSixNbrs_of_mem_edges hk h1).2

/-- Every vertex of `lockedSixGraph k` (`k ≥ 2`) has degree at most `8`. -/
theorem degree_lockedSixGraph_le_eight {k : ℕ} (hk : 2 ≤ k) (v : LockedSixVertex k) :
    (lockedSixGraph k).degree v ≤ 8 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (lockedSixGraph k).neighborFinset v ⊆ (lockedSixNbrs k hk v).toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr
      (mem_lockedSixNbrs_of_adj hk ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
  exact (Finset.card_le_card hsub).trans
    ((List.toFinset_card_le _).trans (lockedSixNbrs_length_le_eight hk v))

private lemma adj_of_coreIntEdge {k : ℕ} (hk : 2 ≤ k) {a b : CoreVertex}
    (hab : (a, b) ∈ coreIntEdges ∨ (b, a) ∈ coreIntEdges) :
    (lockedSixGraph k).Adj (.core a) (.core b) := by
  refine (lockedSixGraph_adj_iff_edges hk _ _).mpr ?_
  have hmem : ∀ {x y : CoreVertex}, (x, y) ∈ coreIntEdges →
      (LockedSixVertex.core x, LockedSixVertex.core y) ∈ lockedSixEdgesOf k hk := fun {x y} h ↦ by
    simp only [lockedSixEdgesOf, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨(x, y), h, rfl⟩)
  exact hab.imp hmem hmem

private lemma adj_of_tubeIntEdge {k : ℕ} (hk : 2 ≤ k) (c : Fin 3)
    {a b : TubeVertex (k ^ 2 - 2)}
    (hab : (a, b) ∈ tubeIntEdges (k ^ 2 - 2) ∨ (b, a) ∈ tubeIntEdges (k ^ 2 - 2)) :
    (lockedSixGraph k).Adj (tubeMap k c a) (tubeMap k c b) := by
  refine (lockedSixGraph_adj_iff_edges hk _ _).mpr ?_
  have hmem : ∀ {x y : TubeVertex (k ^ 2 - 2)}, (x, y) ∈ tubeIntEdges (k ^ 2 - 2) →
      (tubeMap k c x, tubeMap k c y) ∈ lockedSixEdgesOf k hk := fun {x y} h ↦ by
    fin_cases c <;> simp only [lockedSixEdgesOf, List.mem_append, List.mem_map]
    · exact .inl (.inl (.inr ⟨(x, y), h, rfl⟩))
    · exact .inl (.inl (.inl (.inr ⟨(x, y), h, rfl⟩)))
    · exact .inl (.inl (.inl (.inl ⟨(x, y), h, rfl⟩)))
  exact hab.imp hmem hmem

private lemma adj_of_youtPrism {k : ℕ} (hk : 2 ≤ k) {u v : LockedSixVertex k}
    (h : (u, v) ∈ prismChainEdges (youtStep k) (.yout ⟨0, two_le_sq hk⟩ 0)
      (.yout ⟨0, two_le_sq hk⟩ 1) (.yout ⟨0, two_le_sq hk⟩ 2) (k ^ 2 - 2)) :
    (lockedSixGraph k).Adj u v := by
  refine (lockedSixGraph_adj_iff_edges hk _ _).mpr (.inl ?_)
  simp only [lockedSixEdgesOf, List.mem_append]
  exact .inr (.inl h)

private lemma adj_tube_base_step {k : ℕ} (hk : 2 ≤ k) (c : Fin 3) (j : Fin 3) :
    (lockedSixGraph k).Adj (tubeMap k c (.base j))
      (tubeMap k c (.ring ⟨0, two_le_sq hk⟩ j)) := by
  have h0 : 0 < k ^ 2 - 2 := two_le_sq hk
  have hpe : (TubeVertex.base j, TubeVertex.ring ⟨0, h0⟩ j) ∈ tubeIntEdges (k ^ 2 - 2) := by
    simp only [tubeIntEdges, List.mem_append]; right
    rw [mem_prismChainEdges_iff _ _ _ _ h0]
    refine ⟨0, h0, ?_⟩
    have h1 : ∀ l : Fin 3, tubeStep (k ^ 2 - 2) 0 l = .ring ⟨0, h0⟩ l := fun _ ↦ dite_eq_left h0
    fin_cases j <;> simp [h1, prismEdges_eq]
  exact adj_of_tubeIntEdge hk c (.inl hpe)

private lemma adj_tube_ring_step {k : ℕ} (hk : 2 ≤ k) (c : Fin 3) (j : Fin 3)
    {t : ℕ} (ht : t + 1 < k ^ 2 - 2) :
    (lockedSixGraph k).Adj (tubeMap k c (.ring ⟨t, by omega⟩ j))
      (tubeMap k c (.ring ⟨t + 1, ht⟩ j)) := by
  have h0 : 0 < k ^ 2 - 2 := two_le_sq hk
  have hpe : (TubeVertex.ring ⟨t, by omega⟩ j, TubeVertex.ring ⟨t + 1, ht⟩ j) ∈
      tubeIntEdges (k ^ 2 - 2) := by
    simp only [tubeIntEdges, List.mem_append]; right
    rw [mem_prismChainEdges_iff _ _ _ _ h0]
    refine ⟨t + 1, ht, ?_⟩
    have h1 : ∀ l : Fin 3, tubeStep (k ^ 2 - 2) t l = .ring ⟨t, by omega⟩ l :=
      fun _ ↦ dite_eq_left (by omega)
    have h2 : ∀ l : Fin 3, tubeStep (k ^ 2 - 2) (t + 1) l = .ring ⟨t + 1, ht⟩ l :=
      fun _ ↦ dite_eq_left ht
    fin_cases j <;> simp [h1, h2, prismEdges_eq]
  exact adj_of_tubeIntEdge hk c (.inl hpe)

/-- The core vertex `.core (.R0 0)` has exact degree `8` in `lockedSixGraph k` (`k ≥ 2`). -/
theorem degree_lockedSixGraph_R0 {k : ℕ} (hk : 2 ≤ k) :
    (lockedSixGraph k).degree (.core (.R0 0)) = 8 := by
  have h0 : 0 < k ^ 2 - 2 := two_le_sq hk
  apply le_antisymm (degree_lockedSixGraph_le_eight hk _)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let L : List (LockedSixVertex k) :=
    [.core (.R0 1), .core (.R0 2), .core (.R1 0), .core (.R1 1),
     .core (.Y0 0), .core (.Y1 2), .gt ⟨0, h0⟩ 0, .rt ⟨0, h0⟩ 0]
  have hnd : L.Nodup := by simp [L]
  have hsub : L.toFinset ⊆ (lockedSixGraph k).neighborFinset (.core (.R0 0)) := by
    intro w hw
    rw [List.mem_toFinset] at hw
    rw [SimpleGraph.mem_neighborFinset]
    have hgt : (lockedSixGraph k).Adj (.core (.R0 0)) (.gt ⟨0, h0⟩ 0) := by
      have hpe : (TubeVertex.base 1, TubeVertex.ring ⟨0, h0⟩ 0) ∈ tubeIntEdges (k ^ 2 - 2) := by
        simp only [tubeIntEdges, List.mem_append]; right
        rw [mem_prismChainEdges_iff _ _ _ _ h0]
        refine ⟨0, h0, ?_⟩
        have h1 : ∀ l : Fin 3, tubeStep (k ^ 2 - 2) 0 l = .ring ⟨0, h0⟩ l :=
          fun _ ↦ dite_eq_left h0
        simp [h1, prismEdges_eq]
      exact adj_of_tubeIntEdge hk 0 (.inl hpe)
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact adj_of_coreIntEdge hk (by decide)
    · exact adj_of_coreIntEdge hk (by decide)
    · exact adj_of_coreIntEdge hk (by decide)
    · exact adj_of_coreIntEdge hk (by decide)
    · exact adj_of_coreIntEdge hk (by decide)
    · exact adj_of_coreIntEdge hk (by decide)
    · exact hgt
    · exact adj_tube_base_step hk 0 1
  have hcard : L.toFinset.card = 8 := by rw [List.toFinset_card_of_nodup hnd]; rfl
  exact hcard ▸ Finset.card_le_card hsub

/-- The maximum degree of `lockedSixGraph k` is exactly `8` for every `k ≥ 2`. -/
theorem maxDegree_lockedSixGraph {k : ℕ} (hk : 2 ≤ k) :
    (lockedSixGraph k).maxDegree = 8 := by
  apply le_antisymm
  · exact (lockedSixGraph k).maxDegree_le_of_forall_degree_le 8 (degree_lockedSixGraph_le_eight hk)
  · rw [← degree_lockedSixGraph_R0 hk]
    exact (lockedSixGraph k).degree_le_maxDegree (.core (.R0 0))

/-! ### 3. The `6`-District Balanced Connected Partition -/

/-- `6`-coloring assigning each vertex of `lockedSixGraph k` to one of the three `R`-districts
(`0, 1, 2`) or three `Y`-districts (`3, 4, 5`). -/
def lockedSixColor (k : ℕ) : LockedSixVertex k → Fin 6
  | .core (.R0 c) => ⟨c.1, by omega⟩
  | .core (.R1 c) => ⟨c.1, by omega⟩
  | .core (.Y0 c) => ⟨3 + c.1, by omega⟩
  | .core (.Y1 c) => ⟨3 + c.1, by omega⟩
  | .core (.Y2 c) => ⟨3 + c.1, by omega⟩
  | .yout _ c => ⟨3 + c.1, by omega⟩
  | .gt _ c => ⟨(c + 1).1, by omega⟩
  | .rt _ c => ⟨c.1, by omega⟩
  | .yt _ c => ⟨3 + c.1, by omega⟩
  | .ycap c => ⟨3 + c.1, by omega⟩
  | .rcap1 c => ⟨c.1, by omega⟩
  | .rcap2 c => ⟨c.1, by omega⟩

@[simp] theorem lockedSixColor_R0 (k : ℕ) (c : Fin 3) :
    lockedSixColor k (.core (.R0 c)) = ⟨c.1, by omega⟩ := by rfl
@[simp] theorem lockedSixColor_R1 (k : ℕ) (c : Fin 3) :
    lockedSixColor k (.core (.R1 c)) = ⟨c.1, by omega⟩ := by rfl
@[simp] theorem lockedSixColor_Y0 (k : ℕ) (c : Fin 3) :
    lockedSixColor k (.core (.Y0 c)) = ⟨3 + c.1, by omega⟩ := by rfl
@[simp] theorem lockedSixColor_Y1 (k : ℕ) (c : Fin 3) :
    lockedSixColor k (.core (.Y1 c)) = ⟨3 + c.1, by omega⟩ := by rfl
@[simp] theorem lockedSixColor_Y2 (k : ℕ) (c : Fin 3) :
    lockedSixColor k (.core (.Y2 c)) = ⟨3 + c.1, by omega⟩ := by rfl
@[simp] theorem lockedSixColor_yout (k : ℕ) (s : Fin (k ^ 2 - 2)) (c : Fin 3) :
    lockedSixColor k (.yout s c) = ⟨3 + c.1, by omega⟩ := by rfl
@[simp] theorem lockedSixColor_gt (k : ℕ) (t : Fin (k ^ 2 - 2)) (c : Fin 3) :
    lockedSixColor k (.gt t c) = ⟨(c + 1).1, by omega⟩ := by rfl
@[simp] theorem lockedSixColor_rt (k : ℕ) (t : Fin (k ^ 2 - 2)) (c : Fin 3) :
    lockedSixColor k (.rt t c) = ⟨c.1, by omega⟩ := by rfl
@[simp] theorem lockedSixColor_yt (k : ℕ) (t : Fin (k ^ 2 - 2)) (c : Fin 3) :
    lockedSixColor k (.yt t c) = ⟨3 + c.1, by omega⟩ := by rfl
@[simp] theorem lockedSixColor_ycap (k : ℕ) (c : Fin 3) :
    lockedSixColor k (.ycap c) = ⟨3 + c.1, by omega⟩ := by rfl
@[simp] theorem lockedSixColor_rcap1 (k : ℕ) (c : Fin 3) :
    lockedSixColor k (.rcap1 c) = ⟨c.1, by omega⟩ := by rfl
@[simp] theorem lockedSixColor_rcap2 (k : ℕ) (c : Fin 3) :
    lockedSixColor k (.rcap2 c) = ⟨c.1, by omega⟩ := by rfl

/-- Cyclic action `(0 → 1 → 2 → 0)(3 → 4 → 5 → 3)` of `lockedSixRotIso` on district indices. -/
def rotFin6 : Fin 6 → Fin 6
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 3

@[simp] theorem rotFin6_zero : rotFin6 0 = 1 := by rfl
@[simp] theorem rotFin6_one : rotFin6 1 = 2 := by rfl
@[simp] theorem rotFin6_two : rotFin6 2 = 0 := by rfl
@[simp] theorem rotFin6_three : rotFin6 3 = 4 := by rfl
@[simp] theorem rotFin6_four : rotFin6 4 = 5 := by rfl
@[simp] theorem rotFin6_five : rotFin6 5 = 3 := by rfl

private lemma rotFin6_iter3 (i : Fin 6) : rotFin6 (rotFin6 (rotFin6 i)) = i := by
  fin_cases i <;> decide

private lemma rotFin6_injective : Function.Injective rotFin6 := fun _ _ h ↦ by
  have := congrArg (fun x ↦ rotFin6 (rotFin6 x)) h
  simpa [rotFin6_iter3] using this

private lemma lockedSixColor_rotVertex (k : ℕ) (v : LockedSixVertex k) :
    lockedSixColor k (rotVertex v) = rotFin6 (lockedSixColor k v) := by
  cases v with
  | core u =>
    cases u with
    | R0 c | R1 c | Y0 c | Y1 c | Y2 c => fin_cases c <;> rfl
  | yout _ c | gt _ c | rt _ c | yt _ c | ycap c | rcap1 c | rcap2 c =>
    fin_cases c <;> rfl

/-- The `i`-th district (`i : Fin 6`) of the locked `6`-districting of `lockedSixGraph k`. -/
def lockedSixPart (k : ℕ) (i : Fin 6) : Finset (LockedSixVertex k) :=
  Finset.univ.filter fun v ↦ lockedSixColor k v = i

@[simp]
theorem mem_lockedSixPart {k : ℕ} {i : Fin 6} {v : LockedSixVertex k} :
    v ∈ lockedSixPart k i ↔ lockedSixColor k v = i := by
  simp [lockedSixPart]

/-- `lockedSixRotIso k` permutes the `6` districts according to `rotFin6`. -/
theorem lockedSixPart_map_rot (k : ℕ) (i : Fin 6) :
    (lockedSixPart k i).map (lockedSixRotIso k).toEquiv.toEmbedding =
      lockedSixPart k (rotFin6 i) := by
  ext v
  simp only [Finset.mem_map, mem_lockedSixPart, RelIso.coe_fn_toEquiv,
    Function.Embedding.coeFn_mk, lockedSixRotIso_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [lockedSixColor_rotVertex, hu]
  · intro hv
    refine ⟨rotVertex (rotVertex v), ?_, rotVertex_iter3 v⟩
    apply rotFin6_injective
    rw [← lockedSixColor_rotVertex, rotVertex_iter3, hv]

/-- Explicit vertex decomposition of district `R(c)` (`i = c.1`, `c : Fin 3`). -/
theorem lockedSixPart_R_eq (k : ℕ) (c : Fin 3) :
    lockedSixPart k ⟨c.1, by omega⟩ =
      ({.core (.R0 c), .core (.R1 c), .rcap1 c, .rcap2 c} : Finset (LockedSixVertex k)) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.rt t c) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.gt t (c + 2)) := by
  ext v
  simp only [mem_lockedSixPart, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  cases v with
  | core u =>
    cases u with
    | R0 d | R1 d | Y0 d | Y1 d | Y2 d => fin_cases c <;> fin_cases d <;> simp [lockedSixColor]
  | yout _ d | yt _ d | ycap d => fin_cases c <;> fin_cases d <;> simp [lockedSixColor]
  | gt _ d | rt _ d | rcap1 d | rcap2 d => fin_cases c <;> fin_cases d <;> simp [lockedSixColor]

/-- Explicit vertex decomposition of district `Y(c)` (`i = 3 + c.1`, `c : Fin 3`). -/
theorem lockedSixPart_Y_eq (k : ℕ) (c : Fin 3) :
    lockedSixPart k ⟨3 + c.1, by omega⟩ =
      ({.core (.Y0 c), .core (.Y1 c), .core (.Y2 c), .ycap c} : Finset (LockedSixVertex k)) ∪
        Finset.univ.image (fun s ↦ LockedSixVertex.yout s c) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.yt t c) := by
  ext v
  simp only [mem_lockedSixPart, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  cases v with
  | core u =>
    cases u with
    | R0 d | R1 d | Y0 d | Y1 d | Y2 d => fin_cases c <;> fin_cases d <;> simp [lockedSixColor]
  | yout _ d | yt _ d | ycap d => fin_cases c <;> fin_cases d <;> simp [lockedSixColor]
  | gt _ d | rt _ d | rcap1 d | rcap2 d => fin_cases c <;> fin_cases d <;> simp [lockedSixColor]

private lemma card_lockedSixPart_zero {k : ℕ} (hk : 2 ≤ k) :
    (lockedSixPart k 0).card = 2 * k ^ 2 := by
  have h2 : 2 ≤ k ^ 2 := by nlinarith
  have heq : lockedSixPart k 0 =
      ({.core (.R0 0), .core (.R1 0), .rcap1 0, .rcap2 0} : Finset (LockedSixVertex k)) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.rt t 0) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.gt t 2) := lockedSixPart_R_eq k 0
  rw [heq]
  have hd1 : Disjoint
      ({.core (.R0 0), .core (.R1 0), .rcap1 0, .rcap2 0} : Finset (LockedSixVertex k))
      (Finset.univ.image (fun t ↦ LockedSixVertex.rt t 0)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx2
    rcases hx1 with h | h | h | h <;> cases h
  have hd2 : Disjoint
      (({.core (.R0 0), .core (.R1 0), .rcap1 0, .rcap2 0} : Finset (LockedSixVertex k)) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.rt t 0))
      (Finset.univ.image (fun t ↦ LockedSixVertex.gt t 2)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hx1
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx2
    rcases hx1 with (h | h | h | h) | ⟨_, _, h⟩ <;> cases h
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h), Finset.card_fin]
  have h4 : ({.core (.R0 0), .core (.R1 0), .rcap1 0, .rcap2 0} :
      Finset (LockedSixVertex k)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  rw [h4]; omega

private lemma card_lockedSixPart_three {k : ℕ} (hk : 2 ≤ k) :
    (lockedSixPart k 3).card = 2 * k ^ 2 := by
  have h2 : 2 ≤ k ^ 2 := by nlinarith
  have heq : lockedSixPart k 3 =
      ({.core (.Y0 0), .core (.Y1 0), .core (.Y2 0), .ycap 0} : Finset (LockedSixVertex k)) ∪
        Finset.univ.image (fun s ↦ LockedSixVertex.yout s 0) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.yt t 0) := lockedSixPart_Y_eq k 0
  rw [heq]
  have hd1 : Disjoint
      ({.core (.Y0 0), .core (.Y1 0), .core (.Y2 0), .ycap 0} : Finset (LockedSixVertex k))
      (Finset.univ.image (fun s ↦ LockedSixVertex.yout s 0)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx2
    rcases hx1 with h | h | h | h <;> cases h
  have hd2 : Disjoint
      (({.core (.Y0 0), .core (.Y1 0), .core (.Y2 0), .ycap 0} : Finset (LockedSixVertex k)) ∪
        Finset.univ.image (fun s ↦ LockedSixVertex.yout s 0))
      (Finset.univ.image (fun t ↦ LockedSixVertex.yt t 0)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hx1
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx2
    rcases hx1 with (h | h | h | h) | ⟨_, _, h⟩ <;> cases h
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h), Finset.card_fin]
  have h4 : ({.core (.Y0 0), .core (.Y1 0), .core (.Y2 0), .ycap 0} :
      Finset (LockedSixVertex k)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  rw [h4]; omega

/-- Each of the `6` districts has cardinality `2 * k ^ 2` for `k ≥ 2`. -/
theorem card_lockedSixPart {k : ℕ} (hk : 2 ≤ k) (i : Fin 6) :
    (lockedSixPart k i).card = 2 * k ^ 2 := by
  have hstep : ∀ j : Fin 6, (lockedSixPart k (rotFin6 j)).card = (lockedSixPart k j).card :=
    fun j ↦ by rw [← lockedSixPart_map_rot, Finset.card_map]
  fin_cases i
  · exact card_lockedSixPart_zero hk
  · exact (hstep 0).trans (card_lockedSixPart_zero hk)
  · exact (hstep 1).trans ((hstep 0).trans (card_lockedSixPart_zero hk))
  · exact card_lockedSixPart_three hk
  · exact (hstep 3).trans (card_lockedSixPart_three hk)
  · exact (hstep 4).trans ((hstep 3).trans (card_lockedSixPart_three hk))

private lemma connected_lockedSixPart_zero {k : ℕ} (hk : 2 ≤ k) :
    ((lockedSixGraph k).induce (lockedSixPart k 0 : Set (LockedSixVertex k))).Connected := by
  have h0 : 0 < k ^ 2 - 2 := two_le_sq hk
  have h2 : 2 < k ^ 2 := by nlinarith
  let G0 := (lockedSixGraph k).induce (lockedSixPart k 0 : Set (LockedSixVertex k))
  let a : ↥(lockedSixPart k 0 : Set (LockedSixVertex k)) :=
    ⟨.core (.R0 0), mem_lockedSixPart.mpr rfl⟩
  have hR1 : G0.Reachable a ⟨.core (.R1 0), mem_lockedSixPart.mpr rfl⟩ :=
    (show G0.Adj a ⟨.core (.R1 0), _⟩ from adj_of_coreIntEdge hk (by decide)).reachable
  have hgt : ∀ (t : ℕ) (ht : t < k ^ 2 - 2),
      G0.Reachable a ⟨.gt ⟨t, ht⟩ 2, mem_lockedSixPart.mpr rfl⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      have he : (lockedSixGraph k).Adj (.core (.R1 0)) (.gt ⟨0, ht⟩ 2) :=
        adj_tube_base_step hk 2 0
      exact hR1.trans (show G0.Adj ⟨.core (.R1 0), _⟩ ⟨.gt ⟨0, ht⟩ 2, _⟩ from he).reachable
    | succ t ih =>
      intro ht
      have he : (lockedSixGraph k).Adj (.gt ⟨t, by omega⟩ 2) (.gt ⟨t + 1, ht⟩ 2) :=
        adj_tube_ring_step hk 2 0 ht
      exact (ih (by omega)).trans
        (show G0.Adj ⟨.gt ⟨t, by omega⟩ 2, _⟩ ⟨.gt ⟨t + 1, ht⟩ 2, _⟩ from he).reachable
  have hrt : ∀ (t : ℕ) (ht : t < k ^ 2 - 2),
      G0.Reachable a ⟨.rt ⟨t, ht⟩ 0, mem_lockedSixPart.mpr rfl⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      have he : (lockedSixGraph k).Adj (.core (.R0 0)) (.rt ⟨0, ht⟩ 0) :=
        adj_tube_base_step hk 0 1
      exact (show G0.Adj a ⟨.rt ⟨0, ht⟩ 0, _⟩ from he).reachable
    | succ t ih =>
      intro ht
      have he : (lockedSixGraph k).Adj (.rt ⟨t, by omega⟩ 0) (.rt ⟨t + 1, ht⟩ 0) :=
        adj_tube_ring_step hk 0 1 ht
      exact (ih (by omega)).trans
        (show G0.Adj ⟨.rt ⟨t, by omega⟩ 0, _⟩ ⟨.rt ⟨t + 1, ht⟩ 0, _⟩ from he).reachable
  have hlast : k ^ 2 - 2 - 1 < k ^ 2 - 2 := Nat.sub_lt h0 zero_lt_one
  have hrc1 : G0.Reachable a ⟨.rcap1 0, mem_lockedSixPart.mpr rfl⟩ := by
    have he : (lockedSixGraph k).Adj (.rt ⟨k ^ 2 - 2 - 1, hlast⟩ 0) (.rcap1 0) := by
      have hp : (TubeVertex.ring ⟨k ^ 2 - 2 - 1, hlast⟩ 1, TubeVertex.rcap1) ∈
          tubeIntEdges (k ^ 2 - 2) := by
        simp [tubeIntEdges, h2]
      exact adj_of_tubeIntEdge hk 0 (.inl hp)
    exact (hrt _ hlast).trans
      (show G0.Adj ⟨.rt ⟨k ^ 2 - 2 - 1, hlast⟩ 0, mem_lockedSixPart.mpr rfl⟩
        ⟨.rcap1 0, mem_lockedSixPart.mpr rfl⟩ from he).reachable
  have hrc2 : G0.Reachable a ⟨.rcap2 0, mem_lockedSixPart.mpr rfl⟩ := by
    have he : (lockedSixGraph k).Adj (.rcap1 0) (.rcap2 0) := by
      have hp : (TubeVertex.rcap1, TubeVertex.rcap2) ∈ tubeIntEdges (k ^ 2 - 2) := by
        simp [tubeIntEdges]
      exact adj_of_tubeIntEdge hk 0 (.inl hp)
    exact hrc1.trans
      (show G0.Adj ⟨.rcap1 0, mem_lockedSixPart.mpr rfl⟩
        ⟨.rcap2 0, mem_lockedSixPart.mpr rfl⟩ from he).reachable
  refine (SimpleGraph.connected_iff_exists_forall_reachable G0).mpr ⟨a, fun ⟨v, hv⟩ ↦ ?_⟩
  have hv' : v ∈ lockedSixPart k 0 := hv
  have heq : lockedSixPart k 0 =
      ({.core (.R0 0), .core (.R1 0), .rcap1 0, .rcap2 0} : Finset (LockedSixVertex k)) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.rt t 0) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.gt t 2) := lockedSixPart_R_eq k 0
  rw [heq] at hv'
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and] at hv'
  rcases hv' with ((rfl | rfl | rfl | rfl) | ⟨t, rfl⟩) | ⟨t, rfl⟩
  · exact .rfl
  · exact hR1
  · exact hrc1
  · exact hrc2
  · exact hrt t.1 t.2
  · exact hgt t.1 t.2

private lemma connected_lockedSixPart_three {k : ℕ} (hk : 2 ≤ k) :
    ((lockedSixGraph k).induce (lockedSixPart k 3 : Set (LockedSixVertex k))).Connected := by
  have h0 : 0 < k ^ 2 - 2 := two_le_sq hk
  have h2 : 2 < k ^ 2 := by nlinarith
  let G3 := (lockedSixGraph k).induce (lockedSixPart k 3 : Set (LockedSixVertex k))
  let a : ↥(lockedSixPart k 3 : Set (LockedSixVertex k)) :=
    ⟨.core (.Y0 0), mem_lockedSixPart.mpr rfl⟩
  have hY1 : G3.Reachable a ⟨.core (.Y1 0), mem_lockedSixPart.mpr rfl⟩ :=
    (show G3.Adj a ⟨.core (.Y1 0), _⟩ from adj_of_coreIntEdge hk (by decide)).reachable
  have hY2 : G3.Reachable a ⟨.core (.Y2 0), mem_lockedSixPart.mpr rfl⟩ :=
    hY1.trans (show G3.Adj ⟨.core (.Y1 0), _⟩ ⟨.core (.Y2 0), _⟩ from
      adj_of_coreIntEdge hk (by decide)).reachable
  have hyt : ∀ (t : ℕ) (ht : t < k ^ 2 - 2),
      G3.Reachable a ⟨.yt ⟨t, ht⟩ 0, mem_lockedSixPart.mpr rfl⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      have he : (lockedSixGraph k).Adj (.core (.Y0 0)) (.yt ⟨0, ht⟩ 0) :=
        adj_tube_base_step hk 0 2
      exact (show G3.Adj a ⟨.yt ⟨0, ht⟩ 0, _⟩ from he).reachable
    | succ t ih =>
      intro ht
      have he : (lockedSixGraph k).Adj (.yt ⟨t, by omega⟩ 0) (.yt ⟨t + 1, ht⟩ 0) :=
        adj_tube_ring_step hk 0 2 ht
      exact (ih (by omega)).trans
        (show G3.Adj ⟨.yt ⟨t, by omega⟩ 0, _⟩ ⟨.yt ⟨t + 1, ht⟩ 0, _⟩ from he).reachable
  have hlast : k ^ 2 - 2 - 1 < k ^ 2 - 2 := Nat.sub_lt h0 zero_lt_one
  have hycap : G3.Reachable a ⟨.ycap 0, mem_lockedSixPart.mpr rfl⟩ := by
    have he : (lockedSixGraph k).Adj (.yt ⟨k ^ 2 - 2 - 1, hlast⟩ 0) (.ycap 0) := by
      have hp : (TubeVertex.ring ⟨k ^ 2 - 2 - 1, hlast⟩ 2, TubeVertex.ycap) ∈
          tubeIntEdges (k ^ 2 - 2) := by
        simp [tubeIntEdges, h2]
      exact adj_of_tubeIntEdge hk 0 (.inl hp)
    exact (hyt _ hlast).trans
      (show G3.Adj ⟨.yt ⟨k ^ 2 - 2 - 1, hlast⟩ 0, mem_lockedSixPart.mpr rfl⟩
        ⟨.ycap 0, mem_lockedSixPart.mpr rfl⟩ from he).reachable
  have hyout_step : ∀ (n : ℕ) (hn : n < k ^ 2 - 2),
      (lockedSixGraph k).Adj (.yout ⟨n, hn⟩ 0) (youtStep k n 0) := fun n hn ↦ by
    apply adj_of_youtPrism hk
    rw [mem_prismChainEdges_iff _ _ _ _ h0]
    refine ⟨n, hn, ?_⟩
    rcases n with _ | n'
    · simp [prismEdges_eq]
    · simp [youtStep, dite_eq_left hn, prismEdges_eq]
  have hyout : ∀ (d : ℕ) (hd : d < k ^ 2 - 2),
      G3.Reachable a ⟨.yout ⟨k ^ 2 - 2 - 1 - d, by omega⟩ 0, mem_lockedSixPart.mpr rfl⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      have he : (lockedSixGraph k).Adj (.yout ⟨k ^ 2 - 2 - 1, hlast⟩ 0) (.core (.Y2 0)) := by
        have h := hyout_step (k ^ 2 - 2 - 1) hlast
        rwa [youtStep, dite_eq_right (by omega)] at h
      exact hY2.trans
        (show G3.Adj ⟨.core (.Y2 0), _⟩ ⟨.yout ⟨k ^ 2 - 2 - 1, hlast⟩ 0, _⟩ from he.symm).reachable
    | succ d ih =>
      intro hd
      have hs : k ^ 2 - 2 - 1 - (d + 1) < k ^ 2 - 2 := by omega
      have hs1 : (k ^ 2 - 2 - 1 - (d + 1)) + 1 < k ^ 2 - 2 := by omega
      have he : (lockedSixGraph k).Adj (.yout ⟨k ^ 2 - 2 - 1 - (d + 1), hs⟩ 0)
          (.yout ⟨k ^ 2 - 2 - 1 - d, by omega⟩ 0) := by
        have h := hyout_step (k ^ 2 - 2 - 1 - (d + 1)) hs
        rw [youtStep, dite_eq_left hs1] at h
        convert h using 2
        exact Fin.ext (by dsimp; omega)
      exact (ih (by omega)).trans
        (show G3.Adj ⟨.yout ⟨k ^ 2 - 2 - 1 - d, by omega⟩ 0, _⟩
          ⟨.yout ⟨k ^ 2 - 2 - 1 - (d + 1), hs⟩ 0, _⟩ from he.symm).reachable
  refine (SimpleGraph.connected_iff_exists_forall_reachable G3).mpr ⟨a, fun ⟨v, hv⟩ ↦ ?_⟩
  have hv' : v ∈ lockedSixPart k 3 := hv
  have heq : lockedSixPart k 3 =
      ({.core (.Y0 0), .core (.Y1 0), .core (.Y2 0), .ycap 0} : Finset (LockedSixVertex k)) ∪
        Finset.univ.image (fun s ↦ LockedSixVertex.yout s 0) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.yt t 0) := lockedSixPart_Y_eq k 0
  rw [heq] at hv'
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and] at hv'
  rcases hv' with ((rfl | rfl | rfl | rfl) | ⟨s, rfl⟩) | ⟨t, rfl⟩
  · exact .rfl
  · exact hY1
  · exact hY2
  · exact hycap
  · have h := hyout (k ^ 2 - 2 - 1 - s.1) (by omega)
    have hs_eq : (⟨k ^ 2 - 2 - 1 - (k ^ 2 - 2 - 1 - s.1), by omega⟩ : Fin (k ^ 2 - 2)) = s :=
      Fin.ext (by dsimp; omega)
    simpa only [hs_eq] using h
  · exact hyt t.1 t.2

/-- Every district `lockedSixPart k i` induces a connected subgraph of `lockedSixGraph k`. -/
theorem connected_lockedSixPart {k : ℕ} (hk : 2 ≤ k) (i : Fin 6) :
    ((lockedSixGraph k).induce (lockedSixPart k i : Set (LockedSixVertex k))).Connected := by
  have hstep : ∀ j : Fin 6,
      ((lockedSixGraph k).induce (lockedSixPart k j : Set (LockedSixVertex k))).Connected →
      ((lockedSixGraph k).induce
        (lockedSixPart k (rotFin6 j) : Set (LockedSixVertex k))).Connected := fun j hj ↦ by
    rw [← lockedSixPart_map_rot]
    exact (induceMapIso (lockedSixRotIso k) (lockedSixPart k j)).connected_iff.mp hj
  fin_cases i
  · exact connected_lockedSixPart_zero hk
  · exact hstep 0 (connected_lockedSixPart_zero hk)
  · exact hstep 1 (hstep 0 (connected_lockedSixPart_zero hk))
  · exact connected_lockedSixPart_three hk
  · exact hstep 3 (connected_lockedSixPart_three hk)
  · exact hstep 4 (hstep 3 (connected_lockedSixPart_three hk))

private lemma lockedSixPart_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (lockedSixPart k) := fun i j hij ↦ by
  have hne : (lockedSixPart k i).Nonempty := Finset.card_pos.mp (by
    rw [card_lockedSixPart hk i]; positivity)
  obtain ⟨v, hv⟩ := hne
  have hvj : v ∈ lockedSixPart k j := hij ▸ hv
  exact (mem_lockedSixPart.mp hv).symm.trans (mem_lockedSixPart.mp hvj)

/-- The `6`-district partition of `LockedSixVertex k` (`k ≥ 2`). -/
def lockedSixDistricting (k : ℕ) (hk : 2 ≤ k) :
    Finpartition (Finset.univ : Finset (LockedSixVertex k)) :=
  Finpartition.ofExistsUnique (Finset.univ.image (lockedSixPart k))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun v _ ↦ ⟨lockedSixPart k (lockedSixColor k v),
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), mem_lockedSixPart.mpr rfl⟩,
      fun D ⟨hD, hvD⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hD
        rw [mem_lockedSixPart.mp hvD]⟩)
    (fun h ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      have hc := card_lockedSixPart hk i
      rw [hi, Finset.card_empty] at hc
      have : 0 < 2 * k ^ 2 := by positivity
      omega)

@[simp]
theorem lockedSixDistricting_parts (k : ℕ) (hk : 2 ≤ k) :
    (lockedSixDistricting k hk).parts = Finset.univ.image (lockedSixPart k) := by rfl

/-- `lockedSixDistricting k hk` has exactly `6` parts. -/
theorem card_lockedSixDistricting_parts {k : ℕ} (hk : 2 ≤ k) :
    (lockedSixDistricting k hk).parts.card = 6 := by
  rw [lockedSixDistricting_parts, Finset.card_image_of_injective _ (lockedSixPart_injective hk),
    Finset.card_fin]

/-- `lockedSixDistricting k hk` is a valid `(2 * k ^ 2)`-districting of `lockedSixGraph k`. -/
theorem isDistricting_lockedSixDistricting {k : ℕ} (hk : 2 ≤ k) :
    (lockedSixGraph k).IsDistricting Finset.univ (2 * k ^ 2) (lockedSixDistricting k hk) := by
  intro D hD
  rw [lockedSixDistricting_parts] at hD
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
  exact ⟨connected_lockedSixPart hk i, card_lockedSixPart hk i⟩

end Papers.arxiv_2606_10152
