module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.Defs
public import Papers.arxiv_2602_09585.ConcreteGraphs
public import Papers.arxiv_2602_09585.MaxDegreeTools
public import Papers.arxiv_2602_09585.MaxDegreeBounds
public import Papers.arxiv_2602_09585.MaxDegreeLocalBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First Three Minima of the Degree Growth Constant and Characterizations of `𝒢₁` and `𝒢₂`

This module formalizes Section 3.2 of Aryan Sanghi, Anubhav Dhar, and Sudeshna Kolay,
*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs"*
(`arXiv:2602.09585v1`), in Lean with standard Lean axioms.

## Main declarations

- **First minimum (`G1M`, `c₁ = 3`) and `𝒢₁` characterization**: `g1Graph_dgc`, `lemma_g1_min`,
  `min_dgc_eq_three`, `theorem_g1_char`.
- **Second minimum (`G2M`, `c₂ = 4`) and `𝒢₂` characterization (`G2G`)**:
  `dgc_four_of_lineGraph_max3`, `g21Graph_dgc`, `g22Graph_dgc`, `lemma_g2_min`,
  `min_dgc_diff_g1_eq_four`, `theorem_g2_char`.
- **Third minimum (`G3M`, `c₃ = 11/2`)**: `g3Graph_dgc`, `lemma_g3_min`,
  `min_dgc_diff_g1_g2_eq`.

## Source correspondence

- `Maximum_degree.tex` (`\label{G1M}` through `\label{G2G}`).

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

/-! ### 1. Shared Graph-Embedding and Tree Longest-Path Helpers -/

section SharedHelpers

universe u

private lemma two_zpow_ne_zero : (2 : ℚ) ≠ 0 := by norm_num

private lemma sym2_fin_ne {n : ℕ} {a b c d : Fin n} (hs : s(a, b) = s(c, d))
    (h : ¬ ((a.1 = c.1 ∧ b.1 = d.1) ∨ (a.1 = d.1 ∧ b.1 = c.1))) : False :=
  h (by rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)

private lemma walk_exists_exit {W : Type*} {G : SimpleGraph W} (S : Finset W)
    {x y : W} (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ f ∉ S, ∃ g ∈ S, G.Adj g f := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b _ hab _ ih => exact if hb : b ∈ S then ih hb hy else ⟨b, hb, a, hx, hab⟩

private lemma cp4_copy_of_adj {V : Type*} {G : SimpleGraph V} {v x y z : V}
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (avx : G.Adj v x) (avy : G.Adj v y) (avz : G.Adj v z) (axy : G.Adj x y) :
    cpGraph 4 ⊑ G := by
  let f : Fin 4 → V | 0 => v | 1 => x | 2 => y | 3 => z
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, fun {a b} hab ↦ ?_⟩⟩
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | assumption | (symm; assumption)
  · fin_cases a <;> fin_cases b <;> dsimp only [f] at hab <;>
      first | rfl | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)

private lemma g1_copy_of_adj {V : Type*} {G : SimpleGraph V} {v x y z u : V}
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) (hvu : v ≠ u)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hyz : y ≠ z) (hyu : y ≠ u) (hzu : z ≠ u)
    (avx : G.Adj v x) (avy : G.Adj v y) (avz : G.Adj v z) (axu : G.Adj x u) :
    g1Graph ⊑ G := by
  let f : Fin 5 → V | 0 => v | 1 => x | 2 => y | 3 => z | 4 => u
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, fun {a b} hab ↦ ?_⟩⟩
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | assumption | (symm; assumption)
  · fin_cases a <;> fin_cases b <;> dsimp only [f] at hab <;>
      first | rfl | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)

private lemma g3_copy_of_adj {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (v : Fin n → V) (hv_inj : Function.Injective v) {u : V} (hu : ∀ j, v j ≠ u)
    (i : Fin n) (hi2 : 2 ≤ i.1) (hi3 : i.1 + 2 < n)
    (hadj : ∀ j k : Fin n, G.Adj (v j) (v k) ↔ j.1 + 1 = k.1 ∨ k.1 + 1 = j.1)
    (hiu : G.Adj (v i) u) : g3Graph ⊑ G := by
  let f : Fin 6 → V
    | 0 => v ⟨i.1 - 2, by omega⟩ | 1 => v ⟨i.1 - 1, by omega⟩ | 2 => v i
    | 3 => v ⟨i.1 + 1, by omega⟩ | 4 => v ⟨i.1 + 2, by omega⟩ | 5 => u
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd (Fin.val_eq_of_eq (hv_inj hab)) (by dsimp; omega) |
        exact absurd hab (hu _) | exact absurd hab.symm (hu _)
  have a01 : G.Adj (f 0) (f 1) := (hadj _ _).mpr (.inl (by dsimp [f]; omega))
  have a12 : G.Adj (f 1) (f 2) := (hadj _ _).mpr (.inl (by dsimp [f]; omega))
  have a23 : G.Adj (f 2) (f 3) := (hadj _ _).mpr (.inl rfl)
  have a34 : G.Adj (f 3) (f 4) := (hadj _ _).mpr (.inl rfl)
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hf_inj⟩⟩
  fin_cases a <;> fin_cases b <;>
    first | exact absurd hab (by decide) | assumption | (symm; assumption)

private lemma iso_g1Graph_of_pendant {V : Type*} {G : SimpleGraph V}
    (v : Fin 4 → V) (hv_inj : Function.Injective v) (u : V) (hu_not : u ∉ Set.range v)
    (hcover : ∀ x : V, x ∈ Set.range v ∨ x = u)
    (hadj_p : ∀ i j : Fin 4, G.Adj (v i) (v j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hadj_u : ∀ x : V, G.Adj u x ↔ x = v 1) : Nonempty (G ≃g g1Graph) := by
  classical
  let f : Fin 5 → V | 0 => v 1 | 1 => v 2 | 2 => v 0 | 3 => u | 4 => v 3
  have hv_ne : ∀ {i : Fin 4}, v i ≠ u := fun {i} h ↦ hu_not ⟨i, h⟩
  have hadj_u' : ∀ x : V, G.Adj x u ↔ x = v 1 := fun x ↦ (G.adj_comm x u).trans (hadj_u x)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd (hv_inj hij) (by decide) |
        exact absurd hij hv_ne | exact absurd hij.symm hv_ne
  have hf_surj : Function.Surjective f := fun x ↦ by
    rcases hcover x with ⟨i, rfl⟩ | rfl
    · fin_cases i <;> [exact ⟨2, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨4, rfl⟩]
    · exact ⟨3, rfl⟩
  refine ⟨Iso.symm ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun {a b} ↦ ?_⟩⟩
  change G.Adj (f a) (f b) ↔ g1Graph.Adj a b
  fin_cases a <;> fin_cases b <;> simp [f, g1Graph_adj, hadj_p, hadj_u, hadj_u', hv_inj.eq_iff]

private lemma iso_g21Graph_of_pendant {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 5 ≤ n)
    (v : Fin n → V) (hv_inj : Function.Injective v) (u : V) (hu_not : u ∉ Set.range v)
    (hcover : ∀ x : V, x ∈ Set.range v ∨ x = u)
    (hadj_p : ∀ i j : Fin n, G.Adj (v i) (v j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hadj_u : ∀ x : V, G.Adj u x ↔ x = v ⟨1, by omega⟩) :
    Nonempty (G ≃g g21Graph (n + 1)) := by
  classical
  let f : Fin (n + 1) → V := fun i ↦ if hi : i.1 < n then v ⟨i.1, hi⟩ else u
  have hf_lt : ∀ {i : Fin (n + 1)} (hi : i.1 < n), f i = v ⟨i.1, hi⟩ := fun hi ↦ by simp [f, hi]
  have hf_eq : ∀ {i : Fin (n + 1)}, ¬ i.1 < n → f i = u := fun hi ↦ by simp [f, hi]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have := i.isLt; have := j.isLt
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
    · rw [hf_lt hi, hf_lt hj] at hij; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (hv_inj hij))
    · rw [hf_lt hi, hf_eq hj] at hij; exact (hu_not ⟨⟨i.1, hi⟩, hij⟩).elim
    · rw [hf_lt hj, hf_eq hi] at hij; exact (hu_not ⟨⟨j.1, hj⟩, hij.symm⟩).elim
    · exact Fin.ext (by omega)
  have hf_surj : Function.Surjective f := fun x ↦ by
    rcases hcover x with ⟨i, rfl⟩ | rfl
    · exact ⟨⟨i.1, by omega⟩, hf_lt i.2⟩
    · exact ⟨⟨n, by omega⟩, hf_eq (by dsimp; omega)⟩
  refine ⟨Iso.symm ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun {a b} ↦ ?_⟩⟩
  change G.Adj (f a) (f b) ↔ (g21Graph (n + 1)).Adj a b
  wlog hab : a.1 ≤ b.1 generalizing a b
  · exact (G.adj_comm _ _).trans
      ((this (a := b) (b := a) (by omega)).trans ((g21Graph (n + 1)).adj_comm _ _))
  have := b.isLt; have := a.isLt
  by_cases hb : b.1 < n
  · rw [hf_lt (by omega), hf_lt hb, hadj_p, g21Graph_adj]; dsimp
    exact ⟨fun h ↦ ⟨by omega, .inl ⟨by omega, hb, h⟩⟩,
      fun ⟨_, h⟩ ↦ by rcases h with ⟨_, _, h⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
  · by_cases ha : a.1 < n
    · rw [hf_lt ha, hf_eq hb, G.adj_comm _ u, hadj_u, hv_inj.eq_iff, Fin.ext_iff, g21Graph_adj]
      dsimp; exact ⟨fun h ↦ ⟨by omega, .inr (.inl ⟨h, by omega⟩)⟩,
        fun ⟨_, h⟩ ↦ by rcases h with ⟨_, _, _⟩ | ⟨h, _⟩ | ⟨_, _⟩ <;> omega⟩
    · have : a = b := Fin.ext (by omega); subst this
      exact iff_of_false (G.loopless.irrefl _) ((g21Graph (n + 1)).loopless.irrefl _)

private lemma iso_g22Graph_of_pendants {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 5 ≤ n)
    (v : Fin n → V) (hv_inj : Function.Injective v) (u₁ u₂ : V)
    (hu1_not : u₁ ∉ Set.range v) (hu2_not : u₂ ∉ Set.range v) (hu12 : u₁ ≠ u₂)
    (hcover : ∀ x : V, x ∈ Set.range v ∨ x = u₁ ∨ x = u₂)
    (hadj_p : ∀ i j : Fin n, G.Adj (v i) (v j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hadj_u1 : ∀ x : V, G.Adj u₁ x ↔ x = v ⟨1, by omega⟩)
    (hadj_u2 : ∀ x : V, G.Adj u₂ x ↔ x = v ⟨n - 2, by omega⟩) :
    Nonempty (G ≃g g22Graph (n + 2)) := by
  classical
  let f : Fin (n + 2) → V := fun i ↦
    if hi : i.1 < n then v ⟨i.1, hi⟩ else if i.1 = n then u₁ else u₂
  have hf_lt : ∀ {i : Fin (n + 2)} (hi : i.1 < n), f i = v ⟨i.1, hi⟩ := fun hi ↦ by simp [f, hi]
  have hf_n : ∀ {i : Fin (n + 2)}, i.1 = n → f i = u₁ := fun h ↦ by simp [f, h]
  have hf_n1 : ∀ {i : Fin (n + 2)}, i.1 = n + 1 → f i = u₂ := fun h ↦ by simp [f, h]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have := i.isLt; have := j.isLt
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
    · rw [hf_lt hi, hf_lt hj] at hij; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (hv_inj hij))
    · rw [hf_lt hi] at hij; simp only [f, hj, ↓reduceDIte] at hij
      split_ifs at hij <;> [exact (hu1_not ⟨_, hij⟩).elim; exact (hu2_not ⟨_, hij⟩).elim]
    · rw [hf_lt hj] at hij; simp only [f, hi, ↓reduceDIte] at hij
      split_ifs at hij <;> [exact (hu1_not ⟨_, hij.symm⟩).elim; exact (hu2_not ⟨_, hij.symm⟩).elim]
    · simp only [f, hi, hj, ↓reduceDIte] at hij
      split_ifs at hij <;>
        (first | exact Fin.ext (by omega) | exact (hu12 hij).elim | exact (hu12 hij.symm).elim)
  have hf_surj : Function.Surjective f := fun x ↦ by
    rcases hcover x with ⟨i, rfl⟩ | rfl | rfl
    · exact ⟨⟨i.1, by omega⟩, hf_lt i.2⟩
    · exact ⟨⟨n, by omega⟩, hf_n rfl⟩
    · exact ⟨⟨n + 1, by omega⟩, hf_n1 rfl⟩
  refine ⟨Iso.symm ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun {a b} ↦ ?_⟩⟩
  change G.Adj (f a) (f b) ↔ (g22Graph (n + 2)).Adj a b
  have hn12 : ¬ G.Adj u₁ u₂ := fun h ↦ hu2_not ⟨⟨1, by omega⟩, ((hadj_u1 u₂).mp h).symm⟩
  wlog hab : a.1 ≤ b.1 generalizing a b
  · exact (G.adj_comm _ _).trans
      ((this (a := b) (b := a) (by omega)).trans ((g22Graph (n + 2)).adj_comm _ _))
  have := b.isLt; have := a.isLt
  by_cases hb : b.1 < n
  · rw [hf_lt (by omega), hf_lt hb, hadj_p, g22Graph_adj]; dsimp
    exact ⟨fun h ↦ ⟨by omega, .inl ⟨by omega, hb, h⟩⟩,
      fun ⟨_, h⟩ ↦ by rcases h with ⟨_, _, h⟩ | _ | _ | _ | _ <;> omega⟩
  · by_cases ha : a.1 < n
    · rcases (by omega : b.1 = n ∨ b.1 = n + 1) with hbn | hb1
      · rw [hf_lt ha, hf_n hbn, G.adj_comm _ u₁, hadj_u1, hv_inj.eq_iff, Fin.ext_iff,
          g22Graph_adj]; dsimp
        exact ⟨fun h ↦ ⟨by omega, .inr (.inl ⟨h, by omega⟩)⟩,
          fun ⟨_, h⟩ ↦ by rcases h with ⟨_, _, _⟩ | ⟨h, _⟩ | _ | _ | _ <;> omega⟩
      · rw [hf_lt ha, hf_n1 hb1, G.adj_comm _ u₂, hadj_u2, hv_inj.eq_iff, Fin.ext_iff,
          g22Graph_adj]; dsimp
        exact ⟨fun h ↦ ⟨by omega, .inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))⟩,
          fun ⟨_, h⟩ ↦ by rcases h with ⟨_, _, _⟩ | _ | _ | ⟨h, _⟩ | _ <;> omega⟩
    · by_cases heq : a = b
      · subst heq; exact iff_of_false (G.loopless.irrefl _) ((g22Graph (n + 2)).loopless.irrefl _)
      · have hne := Fin.val_ne_of_ne heq
        rw [hf_n (by omega), hf_n1 (by omega), g22Graph_adj]
        exact iff_of_false hn12 fun ⟨_, h⟩ ↦ by
          rcases h with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma isPath_append_of_disjoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z ∈ q.support, z ≠ v → z ∉ p.support) : (p.append q).IsPath := by
  cases q with
  | nil => simpa using hp
  | @cons _ b _ hvw q' =>
    rw [Walk.isPath_def, Walk.support_append]
    have hq_nodup := hq.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hq_nodup
    simp only [Walk.support_cons, List.tail_cons]
    exact hp.support_nodup.append hq_nodup.2 fun z hz_p hz_q ↦
      hdisj z (List.mem_cons_of_mem _ hz_q) (fun h ↦ hq_nodup.1 (h ▸ hz_q)) hz_p

private lemma exists_tree_attach_walk {V : Type*} {G : SimpleGraph V} (S : Finset V) :
    ∀ {w a : V}, G.Walk w a → w ∉ S → a ∈ S →
      ∃ (x : V) (q : G.Walk x w), x ∈ S ∧ q.IsPath ∧ 1 ≤ q.length ∧
        ∀ z ∈ q.support, z ≠ x → z ∉ S
  | _, _, .nil, hw, ha => (hw ha).elim
  | w, a, .cons (v := u) hwu r', hw, ha => by
    classical
    by_cases hu : u ∈ S
    · refine ⟨u, .cons hwu.symm .nil, hu, by simp [Walk.isPath_def, hwu.ne.symm], by simp,
        fun z hz hzx ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz; rcases hz with rfl | rfl <;> [exact (hzx rfl).elim; exact hw]
    · obtain ⟨x, q', hxS, _, _, hq'_supp⟩ := exists_tree_attach_walk S r' hu ha
      let q₀ := q'.concat hwu.symm; let q : G.Walk x w := q₀.toPath
      have hlen : 1 ≤ q.length := by
        cases hq : q with | nil => exact (hw hxS).elim | cons _ _ => simp
      refine ⟨x, q, hxS, q₀.toPath.isPath, hlen, fun z hz hzx ↦ ?_⟩
      have hsub := Walk.support_toPath_subset_support q₀ hz; rw [Walk.support_concat] at hsub
      rcases List.mem_append.mp hsub with hmem | hmem
      · exact hq'_supp z hmem hzx
      · simp only [List.mem_singleton] at hmem; exact hmem ▸ hw

private lemma prolific_isAcyclic_maxDeg3_cases {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hprof : IsProlific G) (hacyc : G.IsAcyclic) (hmax3 : G.maxDegree = 3) :
    IsInG1 G ∨ IsInG2 G ∨ g3Graph ⊑ G ∨ Nonempty (G ≃g g4Graph) ∨
      ∃ v₁ v₂ : V, G.Adj v₁ v₂ ∧ 3 ≤ G.degree v₁ ∧ 3 ≤ G.degree v₂ := by
  classical
  obtain ⟨hconn, _, hedge4⟩ := isProlific_iff.mp hprof
  have : Nonempty V := hconn.nonempty
  obtain ⟨a, b, P, hP, hPmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  let n : ℕ := P.length + 1; let v : Fin n → V := fun i ↦ P.getVert i.1
  have hv_inj : Function.Injective v := fun i j hij ↦ Fin.ext <|
    hP.getVert_injOn (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) hij
  have hv_mem : ∀ i : Fin n, v i ∈ P.support := fun i ↦ P.getVert_mem_support i.1
  have htake_len : ∀ i : Fin n, (P.takeUntil (v i) (hv_mem i)).length = i.1 := fun i ↦
    hP.getVert_injOn (P.length_takeUntil_le_length (hv_mem i)) (Nat.lt_succ_iff.mp i.isLt)
      (P.getVert_length_takeUntil (hv_mem i))
  have hdrop_len : ∀ i : Fin n, (P.dropUntil (v i) (hv_mem i)).length = n - 1 - i.1 := fun i ↦ by
    have hlen := congrArg Walk.length (P.take_spec (hv_mem i))
    rw [Walk.length_append, htake_len i] at hlen; have := i.isLt; omega
  let S : Finset V := P.support.toFinset
  have hv_memS : ∀ i : Fin n, v i ∈ S := fun i ↦ List.mem_toFinset.mpr (hv_mem i)
  have hneS : ∀ (k : Fin n) {y : V}, y ∉ S → v k ≠ y := fun k _ hy h ↦ hy (h ▸ hv_memS k)
  have hS_eq : ∀ x : V, x ∈ S ↔ x ∈ Set.range v := fun x ↦ by
    simp only [S, List.mem_toFinset, Set.mem_range]
    exact ⟨fun hx ↦ let ⟨k, hk, hkn⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      ⟨⟨k, by omega⟩, hk⟩, fun ⟨i, hi⟩ ↦ hi ▸ hv_mem i⟩
  have hpath_between : ∀ i j : Fin n, ∃ q : G.Walk (v i) (v j),
      q.IsPath ∧ ∀ z ∈ q.support, z ∈ P.support := fun i j ↦ by
    wlog hij : i.1 ≤ j.1 generalizing i j
    · obtain ⟨q, hq, hqs⟩ := this j i (by omega)
      exact ⟨q.reverse, hq.reverse, fun z hz ↦
        hqs z (by rwa [Walk.support_reverse, List.mem_reverse] at hz)⟩
    let Pj := P.takeUntil (v j) (hv_mem j)
    have hi_mem : v i ∈ Pj.support := by
      rw [show v i = Pj.getVert i.1 from
        (P.getVert_takeUntil (hv_mem j) (by rw [htake_len j]; exact hij)).symm]
      exact Pj.getVert_mem_support i.1
    exact ⟨Pj.dropUntil (v i) hi_mem, (hP.takeUntil _).dropUntil _, fun z hz ↦
      P.support_takeUntil_subset_support _ (Pj.support_dropUntil_subset_support _ hz)⟩
  have hadj_p : ∀ i j : Fin n, G.Adj (v i) (v j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    intro i j; refine ⟨fun hadj ↦ ?_, ?_⟩
    · have hstep : ∀ {p₁ p₂ : Fin n}, p₁.1 < p₂.1 → G.Adj (v p₁) (v p₂) → p₁.1 + 1 = p₂.1 :=
          fun {p₁ p₂} hp12 hp_adj ↦ by
        let P2 := P.takeUntil (v p₂) (hv_mem p₂)
        have hp1_mem : v p₁ ∈ P2.support := by
          rw [show v p₁ = P2.getVert p₁.1 from
            (P.getVert_takeUntil (hv_mem p₂) (by rw [htake_len p₂]; omega)).symm]
          exact P2.getVert_mem_support p₁.1
        have hle1 := P2.length_takeUntil_le_length hp1_mem
        have htake2 : (P2.takeUntil (v p₁) hp1_mem).length = p₁.1 := by
          apply hP.getVert_injOn (hle1.trans (P.length_takeUntil_le_length (hv_mem p₂)))
            (Nat.lt_succ_iff.mp p₁.isLt)
          rw [← P.getVert_takeUntil (hv_mem p₂) hle1]; exact P2.getVert_length_takeUntil hp1_mem
        have hsp := congrArg Walk.length (P2.take_spec hp1_mem)
        rw [Walk.length_append, htake2, htake_len p₂] at hsp
        let q_edge : G.Walk (v p₁) (v p₂) := .cons hp_adj .nil
        have heq := congrArg (fun p : G.Path (v p₁) (v p₂) ↦ (p : G.Walk (v p₁) (v p₂)).length)
          ((hacyc.subsingleton_path _ _).elim
            ⟨P2.dropUntil (v p₁) hp1_mem, (hP.takeUntil _).dropUntil _⟩
            ⟨q_edge, by rw [Walk.isPath_def]; simp [q_edge, hp_adj.ne]⟩)
        simp only [q_edge, Walk.length_cons, Walk.length_nil] at heq; omega
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact .inl (hstep hlt hadj)
      · exact (hadj.ne (congrArg v (Fin.ext heq))).elim
      · exact .inr (hstep hgt hadj.symm)
    · rintro (h | h) <;> change G.Adj (P.getVert i.1) (P.getVert j.1) <;> rw [← h]
      · exact P.adj_getVert_succ (by have := j.isLt; omega)
      · exact (P.adj_getVert_succ (by have := i.isLt; omega)).symm
  have hattach_bounds : ∀ (i : Fin n) {w : V} (q : G.Walk (v i) w), q.IsPath → 1 ≤ q.length →
      (∀ z ∈ q.support, z ≠ v i → z ∉ S) → q.length ≤ n - 1 - i.1 ∧ q.length ≤ i.1 :=
      fun i w q hq _ hq_supp ↦ by
    have hL := hPmax _ _ _ <| isPath_append_of_disjoint (hP.takeUntil (hv_mem i)) hq
      fun z hz hne hmem ↦ hq_supp z hz hne
        (List.mem_toFinset.mpr (P.support_takeUntil_subset_support _ hmem))
    have hR := hPmax _ _ _ <| isPath_append_of_disjoint hq.reverse (hP.dropUntil (hv_mem i))
      fun z hz hne hmem ↦ hq_supp z (by rwa [Walk.support_reverse, List.mem_reverse] at hmem) hne
        (List.mem_toFinset.mpr (P.support_dropUntil_subset_support _ hz))
    rw [Walk.length_append, htake_len i] at hL
    rw [Walk.length_append, Walk.length_reverse, hdrop_len i] at hR; have := i.isLt; omega
  have hattach : ∀ {w : V}, w ∉ S → ∃ (i : Fin n) (q : G.Walk (v i) w), q.IsPath ∧ 1 ≤ q.length ∧
      q.length ≤ n - 1 - i.1 ∧ q.length ≤ i.1 ∧ ∀ z ∈ q.support, z ≠ v i → z ∉ S := fun hw ↦ by
    obtain ⟨x, q, hxS, hq, hq1, hqs⟩ := exists_tree_attach_walk S (hconn _ a).some hw
      (List.mem_toFinset.mpr P.start_mem_support)
    obtain ⟨i, rfl⟩ := (hS_eq x).mp hxS; have hb := hattach_bounds i q hq hq1 hqs
    exact ⟨i, q, hq, hq1, hb.1, hb.2, hqs⟩
  have hext_exists : ∃ (i : Fin n) (u : V), 1 ≤ i.1 ∧ i.1 ≤ n - 2 ∧ u ∉ S ∧ G.Adj (v i) u := by
    by_contra hno; push Not at hno
    have hno' : ∀ (i : Fin n) (u : V), u ∉ S → ¬ G.Adj (v i) u := fun i u hu hadj ↦ by
      have hb := hattach_bounds i (.cons hadj .nil) (by rw [Walk.isPath_def]; simp [hadj.ne])
        (by simp) fun z hz hne ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz; rcases hz with rfl | rfl <;> [exact (hne rfl).elim; exact hu]
      simp only [Walk.length_cons, Walk.length_nil] at hb
      exact hno i u (by omega) (by omega) hu hadj
    have hallS : ∀ w : V, w ∈ S := fun w ↦ by
      by_contra hw; obtain ⟨i, q, _, hq1, _, _, hqs⟩ := hattach hw
      cases q with
      | nil => simp at hq1
      | @cons _ u _ hvu _ => exact hno' i u (hqs u (by simp) hvu.ne.symm) hvu
    have hdeg_le2 : ∀ x : V, G.degree x ≤ 2 := fun x ↦ by
      obtain ⟨i, rfl⟩ := (hS_eq x).mp (hallS x)
      have hsub : G.neighborFinset (v i) ⊆
          ({v ⟨i.1 - 1, by omega⟩, v ⟨min (i.1 + 1) (n - 1), by omega⟩} : Finset V) := by
        intro y hy; obtain ⟨j, rfl⟩ := (hS_eq y).mp (hallS y)
        rw [mem_neighborFinset, hadj_p] at hy; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hy with h | h <;> [right; left] <;> congr 1 <;> exact Fin.ext (by dsimp; omega)
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    obtain ⟨v₀, _⟩ := G.exists_maximal_degree_vertex; have := hdeg_le2 v₀; omega
  have hn4 : 4 ≤ n := by
    by_contra hlt4; obtain ⟨_, _, _, _, _, _⟩ := hext_exists; have hn3 : n = 3 := by omega
    have hsub_V : Finset.univ ⊆ insert (v ⟨1, by omega⟩)
        (G.neighborFinset (v ⟨1, by omega⟩)) := fun w _ ↦ by
      by_cases hw : w ∈ S
      · obtain ⟨j, rfl⟩ := (hS_eq w).mp hw; have := j.isLt
        by_cases hj1 : j.1 = 1
        · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ((mem_neighborFinset G _ _).mpr ((hadj_p _ j).mpr ?_))
          rcases (by omega : j.1 = 0 ∨ j.1 = 2) with h | h <;> [right; left] <;> (dsimp; omega)
      · refine Finset.mem_insert_of_mem ((mem_neighborFinset G _ _).mpr ?_)
        obtain ⟨i, q, _, hq1, hbR, hbL, _⟩ := hattach hw
        have hi1 : i.1 = 1 := by have := i.isLt; omega
        cases q with
        | nil => simp at hq1
        | @cons _ _ _ hvw q' =>
          cases q' with
          | nil => rwa [show v i = v ⟨1, by omega⟩ from congrArg v (Fin.ext hi1)] at hvw
          | cons _ _ => simp at hbR hbL; omega
    have hdeg1 : (G.neighborFinset (v ⟨1, by omega⟩)).card ≤ 3 := by
      rw [card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree _).trans hmax3.le
    have := Finset.card_le_card hsub_V
    have := (Finset.card_insert_le (v ⟨1, by omega⟩) _).trans (Nat.add_le_add_right hdeg1 1)
    have := Finset.card_univ (α := V); have := (⟨hconn, hacyc⟩ : G.IsTree).card_edgeFinset; omega
  by_cases hmid : ∃ (i : Fin n) (u : V), 2 ≤ i.1 ∧ i.1 ≤ n - 3 ∧ u ∉ S ∧ G.Adj (v i) u
  · obtain ⟨i, u, hi2, hi3, hu_not, hiu⟩ := hmid
    exact .inr (.inr (.inl (g3_copy_of_adj v hv_inj (fun j ↦ hneS j hu_not)
      i hi2 (by omega) hadj_p hiu)))
  · push Not at hmid
    have hattach_ends : ∀ w ∉ S, ∃ i : Fin n, (i.1 = 1 ∨ i.1 = n - 2) ∧ G.Adj (v i) w :=
        fun w hw ↦ by
      obtain ⟨i, q, _, hq1, hbR, hbL, hqs⟩ := hattach hw
      cases q with
      | nil => simp at hq1
      | @cons _ w' _ hvw q' =>
        have hi_end : i.1 = 1 ∨ i.1 = n - 2 := by
          by_contra hnot
          exact hmid i w' (by omega) (by omega) (hqs w' (by simp) hvw.ne.symm) hvw
        cases q' with
        | nil => exact ⟨i, hi_end, hvw⟩
        | cons _ _ => simp only [Walk.length_cons] at hbR hbL; rcases hi_end with h | h <;> omega
    have hw_uniq_adj : ∀ {w : V} (hw : w ∉ S) {i : Fin n} (hi : G.Adj (v i) w) (x : V),
        G.Adj w x ↔ x = v i := fun {w} hw {i} hi x ↦ by
      refine ⟨fun hwx ↦ ?_, fun h ↦ h ▸ hi.symm⟩
      by_cases hxS : x ∈ S
      · obtain ⟨j, rfl⟩ := (hS_eq x).mp hxS; by_contra hne
        obtain ⟨qp, hqp, hqp_supp⟩ := hpath_between i j
        let qw : G.Walk (v i) (v j) := .cons hi (.cons hwx .nil)
        have heq := congrArg (fun p : G.Path (v i) (v j) ↦ (p : G.Walk (v i) (v j)).support)
          ((hacyc.subsingleton_path _ _).elim
            ⟨qw, by simp [Walk.isPath_def, qw, hi.ne, hwx.ne, Ne.symm hne]⟩ ⟨qp, hqp⟩)
        exact hw (List.mem_toFinset.mpr (hqp_supp w (by rw [← heq]; simp [qw])))
      · obtain ⟨k, _, hk⟩ := hattach_ends x hxS
        by_cases hik : i = k
        · subst hik; let cyc : G.Walk (v i) (v i) := .cons hi (.cons hwx (.cons hk.symm .nil))
          exact ((isAcyclic_iff_forall_not_isCycle.mp hacyc) cyc <|
            (Walk.cons_isCycle_iff _ _).mpr ⟨by simp [Walk.isPath_def, hwx.ne,
              (hneS i hw).symm, hk.ne.symm], by simp [hi.ne, hwx.ne, hk.ne]⟩).elim
        · obtain ⟨qp, hqp, hqp_supp⟩ := hpath_between i k
          let qw : G.Walk (v i) (v k) := .cons hi (.cons hwx (.cons hk.symm .nil))
          have heq := congrArg (fun p : G.Path (v i) (v k) ↦ (p : G.Walk (v i) (v k)).support)
            ((hacyc.subsingleton_path _ _).elim ⟨qw, by
              simp [Walk.isPath_def, qw, hi.ne, hwx.ne, hk.ne.symm, hv_inj.ne hik,
                (hneS k hw).symm, hneS i hxS]⟩ ⟨qp, hqp⟩)
          exact (hw (List.mem_toFinset.mpr (hqp_supp w (by rw [← heq]; simp [qw])))).elim
    have huniq_ext : ∀ (i : Fin n), 1 ≤ i.1 → i.1 ≤ n - 2 →
        ∀ u u' : V, u ∉ S → u' ∉ S → G.Adj (v i) u → G.Adj (v i) u' → u = u' := by
      intro i hi1 hi2 u u' hu hu' hiu hiu'; by_contra hne
      let ip : Fin n := ⟨i.1 - 1, by omega⟩; let isuc : Fin n := ⟨i.1 + 1, by omega⟩
      have hsub : ({v ip, v isuc, u, u'} : Finset V) ⊆ G.neighborFinset (v i) := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_neighborFinset]
        rcases hz with rfl | rfl | rfl | rfl
        · exact (hadj_p _ _).mpr (.inr (by dsimp [ip]; omega))
        · exact (hadj_p _ _).mpr (.inl rfl)
        · exact hiu
        · exact hiu'
      have hne12 : v ip ≠ v isuc := hv_inj.ne (Fin.ne_of_val_ne (by dsimp [ip, isuc]; omega))
      have hcard4 : ({v ip, v isuc, u, u'} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12, hneS ip hu, hneS ip hu']),
          Finset.card_insert_of_notMem (by simp [hneS isuc hu, hneS isuc hu']),
          Finset.card_pair hne]
      have hd := G.degree_le_maxDegree (v i); rw [← card_neighborFinset_eq_degree, hmax3] at hd
      have := hcard4 ▸ Finset.card_le_card hsub; omega
    let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨n - 2, by omega⟩
    have hv1_b : 1 ≤ v1.1 ∧ v1.1 ≤ n - 2 := by dsimp [v1]; omega
    have hv2_b : 1 ≤ v2.1 ∧ v2.1 ≤ n - 2 := by dsimp [v2]; omega
    have hex1_or_hex2 : (∃ u₁ ∉ S, G.Adj (v v1) u₁) ∨ (∃ u₂ ∉ S, G.Adj (v v2) u₂) := by
      obtain ⟨i, u, hi1, hi2, hu, hiu⟩ := hext_exists
      have hnot_mid : ¬ (2 ≤ i.1 ∧ i.1 ≤ n - 3) := fun ⟨h1, h2⟩ ↦ hmid i u h1 h2 hu hiu
      rcases (by omega : i.1 = 1 ∨ i.1 = n - 2) with h | h
      · exact .inl ⟨u, hu, by rwa [show v1 = i from Fin.ext h.symm]⟩
      · exact .inr ⟨u, hu, by rwa [show v2 = i from Fin.ext h.symm]⟩
    have hsingle : ∀ (w : Fin n → V), Function.Injective w → (∀ x : V, x ∈ Set.range w ↔ x ∈ S) →
        (∀ i j : Fin n, G.Adj (w i) (w j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) →
        ∀ {u : V} (hu : u ∉ S), (∀ x : V, G.Adj u x ↔ x = w ⟨1, by omega⟩) →
        (∀ x ∉ S, x = u) → IsInG1 G ∨ IsInG2 G ∨ g3Graph ⊑ G ∨ Nonempty (G ≃g g4Graph) ∨
          ∃ v₁ v₂ : V, G.Adj v₁ v₂ ∧ 3 ≤ G.degree v₁ ∧ 3 ≤ G.degree v₂ :=
        fun w hw_inj hw_rng hadj_w u hu hadj_u honly ↦
      let hc : ∀ x, x ∈ Set.range w ∨ x = u := fun x ↦
        if hx : x ∈ S then .inl ((hw_rng x).mpr hx) else .inr (honly x hx)
      if hn4_eq : n = 4 then .inl (iso_g1Graph_of_pendant (fun i : Fin 4 ↦ w ⟨i.1, by omega⟩)
        (fun i j h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) (hw_inj h))) u
        (fun ⟨i, hi⟩ ↦ hu ((hw_rng u).mp ⟨_, hi⟩))
        (fun x ↦ (hc x).elim (fun ⟨i, hi⟩ ↦ .inl ⟨⟨i.1, by omega⟩, hi⟩) (fun h ↦ .inr h))
        (fun i j ↦ hadj_w ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) hadj_u)
      else .inr (.inl (.inl ⟨n + 1, by omega, iso_g21Graph_of_pendant (by omega) w hw_inj u
        (fun hm ↦ hu ((hw_rng u).mp hm)) hc hadj_w hadj_u⟩))
    have hattach_v12 : ∀ y ∉ S, G.Adj (v v1) y ∨ G.Adj (v v2) y := fun y hy ↦ by
      obtain ⟨j, hj | hj, hjy⟩ := hattach_ends y hy
      · exact .inl (by rwa [show v1 = j from Fin.ext hj.symm])
      · exact .inr (by rwa [show v2 = j from Fin.ext hj.symm])
    by_cases h1 : ∃ u₁ ∉ S, G.Adj (v v1) u₁ <;> by_cases h2 : ∃ u₂ ∉ S, G.Adj (v v2) u₂
    · obtain ⟨u₁, hu1, h1u1⟩ := h1; obtain ⟨u₂, hu2, h2u2⟩ := h2
      by_cases hn4_eq : n = 4
      · have hdeg3 : ∀ {x : V} (y₁ y₂ y₃ : V), y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
            G.Adj x y₁ → G.Adj x y₂ → G.Adj x y₃ → 3 ≤ G.degree x :=
            fun {x} y₁ y₂ y₃ h12 h13 h23 a1 a2 a3 ↦ by
          rw [← card_neighborFinset_eq_degree,
            ← (by rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] :
              ({y₁, y₂, y₃} : Finset V).card = 3)]
          exact Finset.card_le_card fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_neighborFinset]
            rcases hz with rfl | rfl | rfl <;> assumption
        refine .inr (.inr (.inr (.inr ⟨v v1, v v2,
          (hadj_p v1 v2).mpr (.inl (by dsimp [v1, v2]; omega)),
          hdeg3 (v ⟨0, by omega⟩) (v ⟨2, by omega⟩) u₁
            (hv_inj.ne (Fin.ne_of_val_ne (by dsimp; omega))) (hneS _ hu1) (hneS _ hu1)
            ((hadj_p v1 ⟨0, by omega⟩).mpr (.inr rfl))
            ((hadj_p v1 ⟨2, by omega⟩).mpr (.inl rfl)) h1u1,
          hdeg3 (v ⟨n - 3, by omega⟩) (v ⟨n - 1, by omega⟩) u₂
            (hv_inj.ne (Fin.ne_of_val_ne (by dsimp; omega))) (hneS _ hu2) (hneS _ hu2)
            ((hadj_p v2 ⟨n - 3, by omega⟩).mpr (.inr (by dsimp [v2]; omega)))
            ((hadj_p v2 ⟨n - 1, by omega⟩).mpr (.inl (by dsimp [v2]; omega))) h2u2⟩)))
      · have hu12 : u₁ ≠ u₂ := fun h ↦ by
          have hfin := Fin.val_eq_of_eq (hv_inj ((hw_uniq_adj hu1 h1u1 (v v2)).mp (h ▸ h2u2.symm)))
          dsimp [v1, v2] at hfin; omega
        have hcover : ∀ x : V, x ∈ Set.range v ∨ x = u₁ ∨ x = u₂ := fun x ↦ by
          by_cases hxS : x ∈ S
          · exact .inl ((hS_eq x).mp hxS)
          · rcases hattach_v12 x hxS with hx1 | hx2
            · exact .inr (.inl (huniq_ext v1 hv1_b.1 hv1_b.2 x u₁ hxS hu1 hx1 h1u1))
            · exact .inr (.inr (huniq_ext v2 hv2_b.1 hv2_b.2 x u₂ hxS hu2 hx2 h2u2))
        obtain ⟨iso⟩ := iso_g22Graph_of_pendants (by omega) v hv_inj u₁ u₂
          (fun ⟨i, hi⟩ ↦ hu1 (hi ▸ hv_memS i)) (fun ⟨i, hi⟩ ↦ hu2 (hi ▸ hv_memS i))
          hu12 hcover hadj_p (fun x ↦ hw_uniq_adj hu1 h1u1 x) (fun x ↦ hw_uniq_adj hu2 h2u2 x)
        by_cases hn5_eq : n = 5
        · exact .inr (.inr (.inr (.inl ⟨(by rw [hn5_eq] at iso; exact iso : G ≃g g22Graph 7).trans
            g4GraphIsoG22GraphSeven.symm⟩)))
        · exact .inr (.inl (.inr ⟨n + 2, by omega, ⟨iso⟩⟩))
    · obtain ⟨u₁, hu1, h1u1⟩ := h1
      refine hsingle v hv_inj (fun x ↦ (hS_eq x).symm) hadj_p hu1
        (fun x ↦ hw_uniq_adj hu1 h1u1 x) fun x hxS ↦ ?_
      rcases hattach_v12 x hxS with hx1 | hx2
      · exact huniq_ext v1 hv1_b.1 hv1_b.2 x u₁ hxS hu1 hx1 h1u1
      · exact (h2 ⟨x, hxS, hx2⟩).elim
    · obtain ⟨u₂, hu2, h2u2⟩ := h2
      let vr : Fin n → V := fun i ↦ v ⟨n - 1 - i.1, by omega⟩
      refine hsingle vr
        (fun i j h ↦ Fin.ext (by have := Fin.val_eq_of_eq (hv_inj h); dsimp at this; omega))
        (fun x ↦ by rw [hS_eq]; exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨i, hi⟩ ↦
          ⟨⟨n - 1 - i.1, by omega⟩, (congrArg v (Fin.ext (by dsimp; omega))).trans hi⟩⟩)
        (fun i j ↦ by dsimp [vr]; rw [hadj_p]; dsimp only; have := i.isLt; have := j.isLt; omega)
        hu2 (fun x ↦ by rw [hw_uniq_adj hu2 h2u2 x, show vr ⟨1, by omega⟩ = v v2 from
          congrArg v (Fin.ext (by dsimp [vr, v2]; omega))]) fun x hxS ↦ ?_
      rcases hattach_v12 x hxS with hx1 | hx2
      · exact (h1 ⟨x, hxS, hx1⟩).elim
      · exact huniq_ext v2 hv2_b.1 hv2_b.2 x u₂ hxS hu2 hx2 h2u2
    · exfalso; rcases hex1_or_hex2 with h | h <;> tauto

end SharedHelpers

/-! ### 2. First Minimum `c₁ = 3` (`G1M`) and `𝒢₁` Characterization -/

section FirstMinimum

universe u

/-- Exact degree growth constant `dgc g1Graph = 3` and asymptotic maximum-degree formula for
`k ≥ 4`. -/
theorem g1Graph_dgc :
    dgc g1Graph = 3 ∧
      ∀ k : ℕ, k ≥ 4 → ((iterLineGraph g1Graph k).maxDegree : ℚ) =
        3 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  obtain ⟨_, _, _, hk_cp⟩ := dgc_cpGraph (by omega : 4 ≤ 4)
  have hk_eq : ∀ k : ℕ, k ≥ 4 → ((iterLineGraph g1Graph k).maxDegree : ℚ) =
      3 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hiso : iterLineGraph g1Graph (m + 4) ≃g iterLineGraph (cpGraph 4) (m + 3) := by
      rw [show m + 4 = (m + 3) + 1 by omega]
      exact (iterLineGraphLineGraphIso g1Graph (m + 3)).trans
        (isoIterLineGraph cpGraph_four_iso_lineGraph_g1Graph.symm (m + 3))
    rw [hiso.maxDegree_eq, hk_cp (m + 3) (by omega),
      show ((m + 3 : ℕ) : ℤ) - 4 = (((m + 4 : ℕ) : ℤ) - 4) - 1 by omega,
      zpow_sub₀ two_zpow_ne_zero, zpow_one]; ring
  exact ⟨dgc_eq_of_eventually (isProlific_iff.mp isProlific_g1Graph).1
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp isProlific_g1Graph).2.1) hk_eq, hk_eq⟩

/-- **Lemma `G1M` (lower bound)**: every prolific graph `G` satisfies `3 ≤ dgc G`. -/
theorem lemma_g1_min {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G) : 3 ≤ dgc G := by
  classical
  by_cases h4 : 4 ≤ G.maxDegree
  · exact le_trans (by norm_num : (3 : ℚ) ≤ 8) (lemma_deg4_above hprof h4).2
  · obtain ⟨hconn, _, hedge4⟩ := isProlific_iff.mp hprof
    have hmax3 : G.maxDegree = 3 := by have := (isProlific_iff.mp hprof).2.1; omega
    have : Nonempty V := hconn.nonempty
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hdeg_v : (G.neighborFinset v).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, ← hv, hmax3]
    obtain ⟨v₁, v₂, v₃, h12, h13, h23, hnbr⟩ := Finset.card_eq_three.mp hdeg_v
    have hadj_v : ∀ x ∈ ({v₁, v₂, v₃} : Finset V), G.Adj v x := fun x hx ↦
      (SimpleGraph.mem_neighborFinset G v x).mp (hnbr ▸ hx)
    have h3T : ({v₁, v₂, v₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    let S : Finset V := {v, v₁, v₂, v₃}
    have hScard : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by
        simp [(hadj_v v₁ (by simp)).ne, (hadj_v v₂ (by simp)).ne, (hadj_v v₃ (by simp)).ne]), h3T]
    have h4V : 4 ≤ Fintype.card V := hScard ▸ Finset.card_le_univ S
    by_cases hV4 : Fintype.card V ≤ 4
    · have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
      let E₃ : Finset (Sym2 V) := {s(v, v₁), s(v, v₂), s(v, v₃)}
      have hE3_sub : E₃ ⊆ G.edgeFinset := fun e he ↦ by
        simp only [E₃, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> exact SimpleGraph.mem_edgeFinset.mpr (hadj_v _ (by simp))
      have hE3_card : E₃.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      obtain ⟨e, he⟩ := Finset.card_pos.mp
        (show 0 < (G.edgeFinset \ E₃).card by rw [Finset.card_sdiff_of_subset hE3_sub]; omega)
      obtain ⟨he_mem, he_not⟩ := Finset.mem_sdiff.mp he
      induction e using Sym2.ind with | _ a b =>
        have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he_mem
        have hnotv : ∀ {x y : V}, G.Adj x y → s(x, y) = s(a, b) → x ≠ v := fun hxy hseq hx ↦ by
          subst hx; have hy := hnbr ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> exact he_not (hseq ▸ by simp [E₃])
        have hav : a ≠ v := hnotv hab rfl; have hbv : b ≠ v := hnotv hab.symm Sym2.eq_swap
        have haS : a ∈ ({v₁, v₂, v₃} : Finset V) := by
          simpa [S, hav] using (hS_univ ▸ Finset.mem_univ a : a ∈ S)
        have hbS : b ∈ ({v₁, v₂, v₃} : Finset V) := by
          simpa [S, hbv] using (hS_univ ▸ Finset.mem_univ b : b ∈ S)
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (({v₁, v₂, v₃} : Finset V) \ {a, b}).card by
          rw [Finset.card_sdiff_of_subset (Finset.insert_subset_iff.mpr
            ⟨haS, Finset.singleton_subset_iff.mpr hbS⟩)]
          have : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two; omega)
        obtain ⟨hcT, hc_ab⟩ := Finset.mem_sdiff.mp hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_ab
        have hcp : cpGraph 4 ⊑ G := cp4_copy_of_adj hav.symm hbv.symm (hadj_v c hcT).ne hab.ne
          (Ne.symm hc_ab.1) (Ne.symm hc_ab.2) (hadj_v a haS) (hadj_v b hbS) (hadj_v c hcT) hab
        rw [← g1Graph_dgc.1]
        exact observation_r2_to_dgc isProlific_g1Graph hprof ⟨by omega,
          (iterLineGraphSuccIso g1Graph 0).isContained.trans
            (cpGraph_four_iso_lineGraph_g1Graph.symm.isContained.trans
              (hcp.trans (iterLineGraphZeroIso G).symm.isContained))⟩
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ S).card by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]; omega)
      obtain ⟨u, hu_not, x, hx_in, hxu⟩ :=
        walk_exists_exit S (hconn v w).some (by simp [S]) (Finset.mem_sdiff.mp hw).2
      have hxv : x ≠ v := fun h ↦ by
        subst h; have : u ∈ ({v₁, v₂, v₃} : Finset V) :=
          hnbr ▸ (SimpleGraph.mem_neighborFinset G x u).mpr hxu
        exact hu_not (by simp only [S, Finset.mem_insert, Finset.mem_singleton] at *; tauto)
      have hxS : x ∈ ({v₁, v₂, v₃} : Finset V) := by simpa [S, hxv] using hx_in
      obtain ⟨y, z, hyz, hT⟩ := Finset.card_eq_two.mp
        (show (({v₁, v₂, v₃} : Finset V).erase x).card = 2 by
          rw [Finset.card_erase_of_mem hxS, h3T])
      obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp (hT ▸ Finset.mem_insert_self y {z})
      obtain ⟨hzx, hzS⟩ := Finset.mem_erase.mp
        (hT ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
      have hmem : ∀ q ∈ S, q ≠ u := fun q hq heq ↦ hu_not (heq ▸ hq)
      have hg1 : g1Graph ⊑ G := g1_copy_of_adj (hadj_v x hxS).ne (hadj_v y hyS).ne
        (hadj_v z hzS).ne (hmem v (by simp [S])) (Ne.symm hyx) (Ne.symm hzx)
        (hmem x (Finset.mem_insert_of_mem hxS)) hyz (hmem y (Finset.mem_insert_of_mem hyS))
        (hmem z (Finset.mem_insert_of_mem hzS)) (hadj_v x hxS) (hadj_v y hyS) (hadj_v z hzS) hxu
      rw [← g1Graph_dgc.1]
      exact observation_r2_to_dgc isProlific_g1Graph hprof ⟨le_rfl,
        (iterLineGraphZeroIso g1Graph).isContained.trans
          (hg1.trans (iterLineGraphZeroIso G).symm.isContained)⟩

/-- **Corollary `G1M` (`min = 3`)**: the minimum degree growth constant among prolific graphs is
`3`, attained by `g1Graph`. -/
theorem min_dgc_eq_three :
    (∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      IsProlific G → (3 : ℚ) ≤ dgc G) ∧ dgc g1Graph = 3 :=
  ⟨fun {_} _ _ _ _ hp ↦ lemma_g1_min hp, g1Graph_dgc.1⟩

end FirstMinimum

/-! ### 3. Second Minimum `c₂ = 4` (`G2M`) and Third Minimum `c₃ = 11/2` (`G3M`) -/

section SecondAndThirdMinima

universe u

/-- Reusable helper for `dgc G = 4`: if `L(G)` has maximum degree at most `3` with no two
adjacent degree-`3` vertices, and some degree-`3` vertex `e₁` in `L(G)` has three distinct
neighbors `f₁, f₂, f₃` of degree at least `2`, then `dgc G = 4` and
`Δ(L^k(G)) = 4 * 2^{k - 4} + 2` for all `k ≥ 2`. -/
theorem dgc_four_of_lineGraph_max3 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G)
    (hle : ∀ {e f : G.edgeSet}, G.lineGraph.Adj e f →
      G.lineGraph.degree e + G.lineGraph.degree f ≤ 5)
    (e₁ f₁ f₂ f₃ : G.edgeSet) (he1 : G.lineGraph.degree e₁ = 3)
    (h12 : f₁ ≠ f₂) (h13 : f₁ ≠ f₃) (h23 : f₂ ≠ f₃)
    (hadj1 : G.lineGraph.Adj e₁ f₁) (hadj2 : G.lineGraph.Adj e₁ f₂)
    (hadj3 : G.lineGraph.Adj e₁ f₃)
    (hf1 : 2 ≤ G.lineGraph.degree f₁) (hf2 : 2 ≤ G.lineGraph.degree f₂)
    (hf3 : 2 ≤ G.lineGraph.degree f₃) :
    dgc G = 4 ∧
      ∀ k : ℕ, k ≥ 2 → ((iterLineGraph G k).maxDegree : ℚ) =
        4 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  classical
  have hL2_le3 : G.lineGraph.lineGraph.maxDegree ≤ 3 :=
    G.lineGraph.lineGraph.maxDegree_le_of_forall_degree_le 3 fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ a b =>
        have hab : G.lineGraph.Adj a b := by rwa [SimpleGraph.mem_edgeSet] at he
        rw [degree_lineGraph_edge hab]; have := hle hab; omega
  let x₁ : G.lineGraph.edgeSet := ⟨s(e₁, f₁), hadj1⟩
  let x₂ : G.lineGraph.edgeSet := ⟨s(e₁, f₂), hadj2⟩
  let x₃ : G.lineGraph.edgeSet := ⟨s(e₁, f₃), hadj3⟩
  have hdeg_x : ∀ {f : G.edgeSet} (hadj : G.lineGraph.Adj e₁ f), 2 ≤ G.lineGraph.degree f →
      G.lineGraph.lineGraph.degree ⟨s(e₁, f), hadj⟩ = 3 := fun {f} hadj hf ↦ by
    have h1 := G.lineGraph.lineGraph.degree_le_maxDegree ⟨s(e₁, f), hadj⟩
    rw [degree_lineGraph_edge hadj, he1] at h1 ⊢; omega
  have hx1 := hdeg_x hadj1 hf1; have hx2 := hdeg_x hadj2 hf2; have hx3 := hdeg_x hadj3 hf3
  have hL2_max3 : G.lineGraph.lineGraph.maxDegree = 3 :=
    le_antisymm hL2_le3 (hx1 ▸ G.lineGraph.lineGraph.degree_le_maxDegree x₁)
  have x_adj : ∀ {a b : G.edgeSet} (hab : a ≠ b) (ha : G.lineGraph.Adj e₁ a)
      (hb : G.lineGraph.Adj e₁ b), G.lineGraph.lineGraph.Adj ⟨s(e₁, a), ha⟩ ⟨s(e₁, b), hb⟩ :=
      fun hab ha hb ↦ lineGraph_adj_iff_exists.mpr ⟨fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
      [exact hab h2; exact hb.ne h1], e₁, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have hiso2 : iterLineGraph G 2 ≃g G.lineGraph.lineGraph :=
    (iterLineGraphSuccIso G 1).trans (iterLineGraphSuccIso G 0).lineGraph
  have htri2 : HasDeltaTriangle (iterLineGraph G 2) := (iso_hasDeltaTriangle_iff hiso2).mpr <|
    hasDeltaTriangle_iff_exists_triple.mpr ⟨x₁, x₂, x₃, x_adj h12 hadj1 hadj2,
      x_adj h23 hadj2 hadj3, x_adj h13.symm hadj3 hadj1,
      by rw [hx1, hL2_max3], by rw [hx2, hL2_max3], by rw [hx3, hL2_max3]⟩
  have hmax2 : (iterLineGraph G 2).maxDegree = 3 := by rw [hiso2.maxDegree_eq, hL2_max3]
  have hk_eq : ∀ k : ℕ, k ≥ 2 → ((iterLineGraph G k).maxDegree : ℚ) =
      4 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := fun k hk ↦ by
    have hdf := observation_direct_formula htri2 hk; rw [hmax2] at hdf
    have hq : ((iterLineGraph G k).maxDegree : ℚ) = (((2 : ℤ) ^ (k - 2) + 2 : ℤ) : ℚ) :=
      congrArg Int.cast (by norm_num at hdf; exact hdf)
    push_cast at hq
    have hpow : (4 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 4) = (2 : ℚ) ^ (k - 2) := by
      rw [← zpow_natCast 2 (k - 2), Int.ofNat_sub hk,
        show (4 : ℚ) = (2 : ℚ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_zpow_ne_zero]; congr 1; omega
    linarith
  exact ⟨dgc_eq_of_eventually (isProlific_iff.mp hprof).1
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp hprof).2.1) hk_eq, hk_eq⟩

private lemma deg_fin_one {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (x y : Fin n)
    (h : ∀ z : Fin n, G.Adj x z ↔ z = y) : G.degree x = 1 := by
  rw [← card_neighborFinset_eq_degree, show G.neighborFinset x = {y} from by
    ext z; rw [mem_neighborFinset, Finset.mem_singleton, h z], Finset.card_singleton]

private lemma deg_fin_two {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (x y₁ y₂ : Fin n)
    (hne : y₁ ≠ y₂) (h : ∀ z : Fin n, G.Adj x z ↔ z = y₁ ∨ z = y₂) : G.degree x = 2 := by
  rw [← card_neighborFinset_eq_degree, show G.neighborFinset x = {y₁, y₂} from by
    ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, h z],
    Finset.card_pair hne]

private lemma deg_fin_three {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (x y₁ y₂ y₃ : Fin n) (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃)
    (h : ∀ z : Fin n, G.Adj x z ↔ z = y₁ ∨ z = y₂ ∨ z = y₃) : G.degree x = 3 := by
  rw [← card_neighborFinset_eq_degree, show G.neighborFinset x = {y₁, y₂, y₃} from by
    ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, h z],
    Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

private lemma edge_deg_sum_le_five {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {e₁ e₂ : G.edgeSet} (h1 : G.lineGraph.degree e₁ = 3)
    (h2 : G.lineGraph.degree e₂ = 3) (hnot : ¬ G.lineGraph.Adj e₁ e₂)
    (hle2 : ∀ e : G.edgeSet, e ≠ e₁ → e ≠ e₂ → G.lineGraph.degree e ≤ 2)
    {e f : G.edgeSet} (hef : G.lineGraph.Adj e f) :
    G.lineGraph.degree e + G.lineGraph.degree f ≤ 5 := by
  by_cases he1 : e = e₁
  · subst he1; have := hle2 f hef.ne.symm fun hf2 ↦ hnot (hf2 ▸ hef); omega
  · by_cases he2 : e = e₂
    · subst he2; have := hle2 f (fun hf1 ↦ hnot (hf1 ▸ hef.symm)) hef.ne.symm; omega
    · have := hle2 e he1 he2
      by_cases hf1 : f = e₁
      · rw [hf1, h1]; omega
      · by_cases hf2 : f = e₂
        · rw [hf2, h2]; omega
        · have := hle2 f hf1 hf2; omega

private lemma dgc_four_of_fin_anchor {n : ℕ} (hn : 6 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (p : Fin n) (hp : 3 < p.1)
    (ha01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (ha12 : G.Adj ⟨1, by omega⟩ ⟨2, by omega⟩)
    (ha23 : G.Adj ⟨2, by omega⟩ ⟨3, by omega⟩) (ha1p : G.Adj ⟨1, by omega⟩ p)
    (hd0 : G.degree ⟨0, by omega⟩ = 1) (hd1 : G.degree ⟨1, by omega⟩ = 3)
    (hd2 : G.degree ⟨2, by omega⟩ = 2) (hd3 : G.degree ⟨3, by omega⟩ = 2) (hdp : G.degree p = 1)
    (hle : ∀ {e f : G.edgeSet}, G.lineGraph.Adj e f →
      G.lineGraph.degree e + G.lineGraph.degree f ≤ 5) :
    IsProlific G ∧ dgc G = 4 ∧
      ∀ k : ℕ, k ≥ 2 → ((iterLineGraph G k).maxDegree : ℚ) =
        4 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  classical
  let e₁ : G.edgeSet := ⟨s(⟨1, by omega⟩, ⟨2, by omega⟩), ha12⟩
  let f₁ : G.edgeSet := ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ha01⟩
  let f₂ : G.edgeSet := ⟨s(⟨1, by omega⟩, p), ha1p⟩
  let f₃ : G.edgeSet := ⟨s(⟨2, by omega⟩, ⟨3, by omega⟩), ha23⟩
  have h12 : f₁ ≠ f₂ := fun h ↦ sym2_fin_ne (congrArg Subtype.val h) (by dsimp [f₁, f₂]; omega)
  have h13 : f₁ ≠ f₃ := fun h ↦ sym2_fin_ne (congrArg Subtype.val h) (by dsimp [f₁, f₃]; omega)
  have h23 : f₂ ≠ f₃ := fun h ↦ sym2_fin_ne (congrArg Subtype.val h) (by dsimp [f₂, f₃]; omega)
  have hedge4 : 4 ≤ G.edgeFinset.card := by
    let g : Fin 4 → G.edgeFinset
      | 0 => ⟨f₁.1, mem_edgeFinset.mpr ha01⟩ | 1 => ⟨e₁.1, mem_edgeFinset.mpr ha12⟩
      | 2 => ⟨f₃.1, mem_edgeFinset.mpr ha23⟩ | 3 => ⟨f₂.1, mem_edgeFinset.mpr ha1p⟩
    have hg : Function.Injective g := fun i j hij ↦ by
      have hv := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> first | rfl |
        exact absurd hv (fun h ↦ sym2_fin_ne h (by dsimp [g, f₁, e₁, f₃, f₂]; omega))
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective g hg
  have hprof : IsProlific G := ⟨hconn, hd1 ▸ G.degree_le_maxDegree ⟨1, by omega⟩, hedge4⟩
  have ladj : ∀ {a b : G.edgeSet} {w : Fin n}, a.1 ≠ b.1 → w ∈ a.1 → w ∈ b.1 →
      G.lineGraph.Adj a b := fun hne h1 h2 ↦
    lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), _, h1, h2⟩
  refine ⟨hprof, dgc_four_of_lineGraph_max3 hprof hle e₁ f₁ f₂ f₃
    (by rw [degree_lineGraph_edge ha12, hd1, hd2]) h12 h13 h23
    (ladj (fun h ↦ sym2_fin_ne h (by dsimp [e₁, f₁]; omega))
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _))
    (ladj (fun h ↦ sym2_fin_ne h (by dsimp [e₁, f₂]; omega))
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
    (ladj (fun h ↦ sym2_fin_ne h (by dsimp [e₁, f₃]; omega))
      (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _))
    (by rw [degree_lineGraph_edge ha01, hd0, hd1])
    (by rw [degree_lineGraph_edge ha1p, hd1, hdp])
    (by rw [degree_lineGraph_edge ha23, hd2, hd3])⟩

private lemma g21Graph_degrees {a : ℕ} (ha : 6 ≤ a) :
    (g21Graph a).degree ⟨0, by omega⟩ = 1 ∧ (g21Graph a).degree ⟨1, by omega⟩ = 3 ∧
      (g21Graph a).degree ⟨a - 2, by omega⟩ = 1 ∧ (g21Graph a).degree ⟨a - 1, by omega⟩ = 1 ∧
      ∀ i : Fin a, 2 ≤ i.1 → i.1 ≤ a - 3 → (g21Graph a).degree i = 2 := by
  refine ⟨deg_fin_one _ ⟨1, by omega⟩ fun z ↦ ?_,
    deg_fin_three _ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨a - 1, by omega⟩
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)) fun z ↦ ?_,
    deg_fin_one _ ⟨a - 3, by omega⟩ fun z ↦ ?_, deg_fin_one _ ⟨1, by omega⟩ fun z ↦ ?_,
    fun i hi2 hi3 ↦ deg_fin_two _ ⟨i.1 - 1, by omega⟩ ⟨i.1 + 1, by omega⟩
      (Fin.ne_of_val_ne (by dsimp; omega)) fun z ↦ ?_⟩ <;>
    (have := z.isLt; simp only [g21Graph_adj]
     refine ⟨fun h ↦ by simp only [Fin.ext_iff]; omega, fun h ↦ ⟨ha, ?_⟩⟩) <;>
    simp only [Fin.ext_iff] at h
  · exact .inl ⟨by omega, by omega, .inl (by omega)⟩
  · rcases h with h | h | h
    · exact .inl ⟨by omega, by omega, .inr (by omega)⟩
    · exact .inl ⟨by omega, by omega, .inl (by omega)⟩
    · exact .inr (.inl ⟨trivial, h⟩)
  · exact .inl ⟨by omega, by omega, .inr (by omega)⟩
  · exact .inr (.inr ⟨h, trivial⟩)
  · exact .inl ⟨by omega, by omega, by rcases h with h | h <;> [right; left] <;> omega⟩

/-- Prolificness and exact `dgc = 4` formula for `g21Graph a` (`a ≥ 6`). -/
theorem g21Graph_dgc {a : ℕ} (ha : 6 ≤ a) :
    IsProlific (g21Graph a) ∧ dgc (g21Graph a) = 4 ∧
      ∀ k : ℕ, k ≥ 2 → ((iterLineGraph (g21Graph a) k).maxDegree : ℚ) =
        4 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  classical
  let G := g21Graph a; obtain ⟨hd0, hd1, hda2, hda1, hdmid⟩ := g21Graph_degrees ha
  have ha01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp [G, g21Graph_adj, ha]; omega
  have ha12 : G.Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := by simp [G, g21Graph_adj, ha]; omega
  have ha23 : G.Adj ⟨2, by omega⟩ ⟨3, by omega⟩ := by simp [G, g21Graph_adj, ha]; omega
  have ha1p : G.Adj ⟨1, by omega⟩ ⟨a - 1, by omega⟩ := by simp [G, g21Graph_adj, ha]
  have hdeg_le2 : ∀ x : Fin a, x.1 ≠ 1 → G.degree x ≤ 2 := fun x hx1 ↦ by
    have := x.isLt
    rcases (by omega : x.1 = 0 ∨ x.1 = a - 2 ∨ x.1 = a - 1 ∨ (2 ≤ x.1 ∧ x.1 ≤ a - 3)) with
      h | h | h | ⟨h2, h3⟩ <;> (first | rw [show x = ⟨0, by omega⟩ from Fin.ext h, hd0] |
        rw [show x = ⟨a - 2, by omega⟩ from Fin.ext h, hda2] |
        rw [show x = ⟨a - 1, by omega⟩ from Fin.ext h, hda1] | rw [hdmid x h2 h3]) <;> omega
  have hdeg_nbr1 : ∀ {u v : Fin a}, G.Adj u v → u.1 = 1 → v.1 ≠ 2 → G.degree v = 1 :=
      fun {u v} huv hu1 hv2 ↦ by
    rcases (g21Graph_adj.mp huv).2 with ⟨_, _, _⟩ | ⟨_, hv⟩ | ⟨_, _⟩ <;>
      first | omega | rw [show v = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega), hd0] |
        rw [show v = ⟨a - 1, by omega⟩ from Fin.ext hv, hda1]
  let e₁ : G.edgeSet := ⟨s(⟨1, by omega⟩, ⟨2, by omega⟩), ha12⟩
  have he1 : G.lineGraph.degree e₁ = 3 := by
    rw [degree_lineGraph_edge ha12, hd1, hdmid ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
  have hside : ∀ {u v : Fin a}, G.Adj u v → s(u, v) ≠ e₁.1 → u.1 = 1 →
      G.degree u + G.degree v ≤ 4 := fun {u v} huv hne hu1 ↦ by
    have hv2 : v.1 ≠ 2 := fun h ↦ hne (Sym2.eq_iff.mpr (.inl ⟨Fin.ext hu1, Fin.ext h⟩))
    rw [show u = ⟨1, by omega⟩ from Fin.ext hu1, hd1, hdeg_nbr1 huv hu1 hv2]
  have he_le2 : ∀ e : G.edgeSet, e ≠ e₁ → e ≠ e₁ → G.lineGraph.degree e ≤ 2 :=
      fun ⟨f, hf⟩ hne _ ↦ by
    induction f using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := by rwa [SimpleGraph.mem_edgeSet] at hf
      rw [degree_lineGraph_edge huv]
      by_cases hu1 : u.1 = 1
      · have := hside huv (Subtype.coe_ne_coe.mpr hne) hu1; omega
      · by_cases hv1 : v.1 = 1
        · rw [Nat.add_comm]
          have := hside huv.symm (by rw [Sym2.eq_swap]; exact Subtype.coe_ne_coe.mpr hne) hv1; omega
        · have := hdeg_le2 u hu1; have := hdeg_le2 v hv1; omega
  exact dgc_four_of_fin_anchor ha G (g21Graph_connected ha) ⟨a - 1, by omega⟩ (by dsimp; omega)
    ha01 ha12 ha23 ha1p hd0 hd1 (hdmid ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    (hdmid ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)) hda1
    (edge_deg_sum_le_five he1 he1 (G.lineGraph.loopless.irrefl e₁) he_le2)

private lemma g22Graph_degrees {b : ℕ} (hb : 8 ≤ b) :
    (g22Graph b).degree ⟨0, by omega⟩ = 1 ∧ (g22Graph b).degree ⟨1, by omega⟩ = 3 ∧
      (g22Graph b).degree ⟨b - 4, by omega⟩ = 3 ∧ (g22Graph b).degree ⟨b - 3, by omega⟩ = 1 ∧
      (g22Graph b).degree ⟨b - 2, by omega⟩ = 1 ∧ (g22Graph b).degree ⟨b - 1, by omega⟩ = 1 ∧
      ∀ i : Fin b, 2 ≤ i.1 → i.1 ≤ b - 5 → (g22Graph b).degree i = 2 := by
  have hb7 : 7 ≤ b := by omega
  refine ⟨deg_fin_one _ ⟨1, by omega⟩ fun z ↦ ?_,
    deg_fin_three _ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨b - 2, by omega⟩
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)) fun z ↦ ?_,
    deg_fin_three _ ⟨b - 5, by omega⟩ ⟨b - 3, by omega⟩ ⟨b - 1, by omega⟩
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)) fun z ↦ ?_,
    deg_fin_one _ ⟨b - 4, by omega⟩ fun z ↦ ?_, deg_fin_one _ ⟨1, by omega⟩ fun z ↦ ?_,
    deg_fin_one _ ⟨b - 4, by omega⟩ fun z ↦ ?_, fun i hi2 hi5 ↦
      deg_fin_two _ ⟨i.1 - 1, by omega⟩ ⟨i.1 + 1, by omega⟩
        (Fin.ne_of_val_ne (by dsimp; omega)) fun z ↦ ?_⟩ <;>
    (have := z.isLt; simp only [g22Graph_adj]
     refine ⟨fun h ↦ by simp only [Fin.ext_iff]; omega, fun h ↦ ⟨hb7, ?_⟩⟩) <;>
    simp only [Fin.ext_iff] at h
  · exact .inl ⟨by omega, by omega, .inl (by omega)⟩
  · rcases h with h | h | h
    · exact .inl ⟨by omega, by omega, .inr (by omega)⟩
    · exact .inl ⟨by omega, by omega, .inl (by omega)⟩
    · exact .inr (.inl ⟨trivial, h⟩)
  · rcases h with h | h | h
    · exact .inl ⟨by omega, by omega, .inr (by omega)⟩
    · exact .inl ⟨by omega, by omega, .inl (by omega)⟩
    · exact .inr (.inr (.inr (.inl ⟨trivial, h⟩)))
  · exact .inl ⟨by omega, by omega, .inr (by omega)⟩
  · exact .inr (.inr (.inl ⟨h, trivial⟩))
  · exact .inr (.inr (.inr (.inr ⟨h, trivial⟩)))
  · exact .inl ⟨by omega, by omega, by rcases h with h | h <;> [right; left] <;> omega⟩

/-- Prolificness and exact `dgc = 4` formula for `g22Graph b` (`b ≥ 8`). -/
theorem g22Graph_dgc {b : ℕ} (hb : 8 ≤ b) :
    IsProlific (g22Graph b) ∧ dgc (g22Graph b) = 4 ∧
      ∀ k : ℕ, k ≥ 2 → ((iterLineGraph (g22Graph b) k).maxDegree : ℚ) =
        4 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  classical
  let G := g22Graph b; obtain ⟨hd0, hd1, hd4, hd3, hd2', hd1', hdmid⟩ := g22Graph_degrees hb
  have hb7 : 7 ≤ b := by omega
  have ha01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp [G, g22Graph_adj, hb7]; omega
  have ha12 : G.Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := by simp [G, g22Graph_adj, hb7]; omega
  have ha23 : G.Adj ⟨2, by omega⟩ ⟨3, by omega⟩ := by simp [G, g22Graph_adj, hb7]; omega
  have ha1p : G.Adj ⟨1, by omega⟩ ⟨b - 2, by omega⟩ := by simp [G, g22Graph_adj, hb7]
  have ha54 : G.Adj ⟨b - 5, by omega⟩ ⟨b - 4, by omega⟩ := by simp [G, g22Graph_adj, hb7]; omega
  have hdeg_le2 : ∀ x : Fin b, x.1 ≠ 1 → x.1 ≠ b - 4 → G.degree x ≤ 2 := fun x hx1 hx4 ↦ by
    have := x.isLt
    rcases (by omega : x.1 = 0 ∨ x.1 = b - 3 ∨ x.1 = b - 2 ∨ x.1 = b - 1 ∨
        (2 ≤ x.1 ∧ x.1 ≤ b - 5)) with h | h | h | h | ⟨h2, h5⟩ <;>
      (first | rw [show x = ⟨0, by omega⟩ from Fin.ext h, hd0] |
        rw [show x = ⟨b - 3, by omega⟩ from Fin.ext h, hd3] |
        rw [show x = ⟨b - 2, by omega⟩ from Fin.ext h, hd2'] |
        rw [show x = ⟨b - 1, by omega⟩ from Fin.ext h, hd1'] | rw [hdmid x h2 h5]) <;> omega
  have hdeg_nbr1 : ∀ {u v : Fin b}, G.Adj u v → u.1 = 1 → v.1 ≠ 2 → G.degree v = 1 :=
      fun {u v} huv hu1 hv2 ↦ by
    rcases (g22Graph_adj.mp huv).2 with ⟨_, _, _⟩ | ⟨_, hv⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      first | omega | rw [show v = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega), hd0] |
        rw [show v = ⟨b - 2, by omega⟩ from Fin.ext hv, hd2']
  have hdeg_nbr4 : ∀ {u v : Fin b}, G.Adj u v → u.1 = b - 4 → v.1 ≠ b - 5 → G.degree v = 1 :=
      fun {u v} huv hu4 hv5 ↦ by
    rcases (g22Graph_adj.mp huv).2 with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hv⟩ | ⟨_, _⟩ <;>
      first | omega | rw [show v = ⟨b - 3, by omega⟩ from Fin.ext (by dsimp; omega), hd3] |
        rw [show v = ⟨b - 1, by omega⟩ from Fin.ext hv, hd1']
  let e₁ : G.edgeSet := ⟨s(⟨1, by omega⟩, ⟨2, by omega⟩), ha12⟩
  let e₂ : G.edgeSet := ⟨s(⟨b - 5, by omega⟩, ⟨b - 4, by omega⟩), ha54⟩
  have he1_deg : G.lineGraph.degree e₁ = 3 := by
    rw [degree_lineGraph_edge ha12, hd1, hdmid ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
  have he2_deg : G.lineGraph.degree e₂ = 3 := by
    rw [degree_lineGraph_edge ha54,
      hdmid ⟨b - 5, by omega⟩ (by dsimp; omega) (by dsimp; omega), hd4]
  have hside : ∀ {u v : Fin b}, G.Adj u v → s(u, v) ≠ e₁.1 → s(u, v) ≠ e₂.1 →
      u.1 = 1 ∨ u.1 = b - 4 → G.degree u + G.degree v ≤ 4 := by
    rintro u v huv h1 h2 (hu1 | hu4)
    · rw [show u = ⟨1, by omega⟩ from Fin.ext hu1, hd1, hdeg_nbr1 huv hu1
        (fun h ↦ h1 (Sym2.eq_iff.mpr (.inl ⟨Fin.ext hu1, Fin.ext h⟩)))]
    · rw [show u = ⟨b - 4, by omega⟩ from Fin.ext hu4, hd4, hdeg_nbr4 huv hu4
        (fun h ↦ h2 (Sym2.eq_iff.mpr (.inr ⟨Fin.ext hu4, Fin.ext h⟩)))]
  have he_le2 : ∀ e : G.edgeSet, e ≠ e₁ → e ≠ e₂ → G.lineGraph.degree e ≤ 2 :=
      fun ⟨f, hf⟩ hne1 hne2 ↦ by
    induction f using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := by rwa [SimpleGraph.mem_edgeSet] at hf
      rw [degree_lineGraph_edge huv]
      by_cases hu : u.1 = 1 ∨ u.1 = b - 4
      · have := hside huv (Subtype.coe_ne_coe.mpr hne1) (Subtype.coe_ne_coe.mpr hne2) hu; omega
      · by_cases hv : v.1 = 1 ∨ v.1 = b - 4
        · rw [Nat.add_comm]
          have := hside huv.symm (by rw [Sym2.eq_swap]; exact Subtype.coe_ne_coe.mpr hne1)
            (by rw [Sym2.eq_swap]; exact Subtype.coe_ne_coe.mpr hne2) hv; omega
        · push Not at hu hv; have := hdeg_le2 u hu.1 hu.2; have := hdeg_le2 v hv.1 hv.2; omega
  have hnot_adj12 : ¬ G.lineGraph.Adj e₁ e₂ := by
    rintro ⟨_, w, hw1, hw2⟩
    simp only [Sym2.coe_mk, Set.mem_insert_iff, Set.mem_singleton_iff, e₁, e₂] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;>
      have hval := congrArg Fin.val h <;> dsimp at hval <;> omega
  exact dgc_four_of_fin_anchor (by omega) G (g22Graph_connected hb7) ⟨b - 2, by omega⟩
    (by dsimp; omega) ha01 ha12 ha23 ha1p hd0 hd1
    (hdmid ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    (hdmid ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)) hd2'
    (edge_deg_sum_le_five he1_deg he2_deg hnot_adj12 he_le2)

private abbrev boolGraph {n : ℕ} (p : Fin n → Fin n → Bool)
    (hsym : ∀ u v, p u v = true → p v u = true) (hloop : ∀ u, p u u = false) :
    SimpleGraph (Fin n) where
  Adj u v := p u v = true
  symm := ⟨fun {u v} h ↦ hsym u v h⟩
  loopless := ⟨fun u h ↦ Bool.false_ne_true (hloop u ▸ h)⟩

private abbrev g3L1 : SimpleGraph (Fin 5) :=
  boolGraph (fun u v ↦ (u == 0 && v == 1) || (v == 0 && u == 1) ||
    (u == 1 && (v == 2 || v == 4)) || (v == 1 && (u == 2 || u == 4)) ||
    (u == 2 && (v == 3 || v == 4)) || (v == 2 && (u == 3 || u == 4))) (by decide) (by decide)

private abbrev g3L2 : SimpleGraph (Fin 5) :=
  boolGraph (fun u v ↦ (u == 0 && (v == 1 || v == 2)) || (v == 0 && (u == 1 || u == 2)) ||
    (u == 1 && (v == 2 || v == 3 || v == 4)) || (v == 1 && (u == 2 || u == 3 || u == 4)) ||
    (u == 2 && v == 4) || (v == 2 && u == 4) || (u == 3 && v == 4) || (v == 3 && u == 4))
    (by decide) (by decide)

private abbrev g3L3 : SimpleGraph (Fin 7) :=
  boolGraph (fun u v ↦ u != v &&
    (((u == 0 || u == 1 || u == 2 || u == 3) && (v == 0 || v == 1 || v == 2 || v == 3)) ||
     ((u == 0 || u == 4 || u == 5) && (v == 0 || v == 4 || v == 5)) ||
     ((u == 1 || u == 4 || u == 6) && (v == 1 || v == 4 || v == 6)) ||
     ((u == 2 || u == 5) && (v == 2 || v == 5)) || ((u == 3 || u == 6) && (v == 3 || v == 6))))
    (by decide) (by decide)

private def finLineGraphIso {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (e : Fin m → G.edgeSet) (inv : Sym2 (Fin n) → Fin m)
    (hL : ∀ i, inv (e i).1 = i) (hR : ∀ a b : Fin n, G.Adj a b → (e (inv s(a, b))).1 = s(a, b))
    (hM : ∀ i j : Fin m, H.Adj i j ↔
      (e i).1 ≠ (e j).1 ∧ ∃ w : Fin n, w ∈ (e i).1 ∧ w ∈ (e j).1) : H ≃g G.lineGraph where
  toFun := e; invFun x := inv x.1; left_inv := hL
  right_inv x := Subtype.ext <| by
    rcases x with ⟨f, hf⟩
    induction f using Sym2.ind with | _ a b => exact hR a b (by rwa [SimpleGraph.mem_edgeSet] at hf)
  map_rel_iff' {a b} := Iff.symm <| (hM a b).trans <| by
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (congrArg Subtype.val h), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (Subtype.ext h), h2⟩⟩

private def g3L1Iso : g3L1 ≃g g3Graph.lineGraph :=
  finLineGraphIso
    (fun | 0 => ⟨s(0, 1), by simp [g3Graph_adj]⟩ | 1 => ⟨s(1, 2), by simp [g3Graph_adj]⟩
         | 2 => ⟨s(2, 3), by simp [g3Graph_adj]⟩ | 3 => ⟨s(3, 4), by simp [g3Graph_adj]⟩
         | 4 => ⟨s(2, 5), by simp [g3Graph_adj]⟩)
    (fun f ↦ if f = s(0, 1) then 0 else if f = s(1, 2) then 1 else
      if f = s(2, 3) then 2 else if f = s(3, 4) then 3 else 4) (by decide) (by decide) (by decide)

private def g3L2Iso : g3L2 ≃g g3L1.lineGraph :=
  finLineGraphIso
    (fun | 0 => ⟨s(0, 1), by decide⟩ | 1 => ⟨s(1, 2), by decide⟩
         | 2 => ⟨s(1, 4), by decide⟩ | 3 => ⟨s(2, 3), by decide⟩ | 4 => ⟨s(2, 4), by decide⟩)
    (fun f ↦ if f = s(0, 1) then 0 else if f = s(1, 2) then 1 else
      if f = s(1, 4) then 2 else if f = s(2, 3) then 3 else 4) (by decide) (by decide) (by decide)

private def g3L3Iso : g3L3 ≃g g3L2.lineGraph :=
  finLineGraphIso
    (fun | 0 => ⟨s(1, 2), by decide⟩ | 1 => ⟨s(1, 4), by decide⟩
         | 2 => ⟨s(0, 1), by decide⟩ | 3 => ⟨s(1, 3), by decide⟩ | 4 => ⟨s(2, 4), by decide⟩
         | 5 => ⟨s(0, 2), by decide⟩ | 6 => ⟨s(3, 4), by decide⟩)
    (fun f ↦ if f = s(1, 2) then 0 else if f = s(1, 4) then 1 else
      if f = s(0, 1) then 2 else if f = s(1, 3) then 3 else
      if f = s(2, 4) then 4 else if f = s(0, 2) then 5 else 6) (by decide) (by decide) (by decide)

private lemma g3L3_long_delta_data :
    g3L3.maxDegree = 5 ∧
      Nonempty (g3L3.induce {v | IsDeltaVertex g3L3 v} ≃g SimpleGraph.pathGraph 2) ∧
      3 ≤ deltaToPredEdgeCount g3L3 := by
  have hmax : g3L3.maxDegree = 5 := by decide
  have hdelta_iff : ∀ x : Fin 7, IsDeltaVertex g3L3 x ↔ x = 0 ∨ x = 1 := fun x ↦ by
    rw [isDeltaVertex_def, hmax]; fin_cases x <;> decide
  let toF : {v : Fin 7 // v ∈ {w | IsDeltaVertex g3L3 w}} → Fin 2 := fun x ↦
    if x.1 = 0 then 0 else 1
  let isoDelta : g3L3.induce {v | IsDeltaVertex g3L3 v} ≃g SimpleGraph.pathGraph 2 :=
    { toFun := toF
      invFun := fun | 0 => ⟨0, (hdelta_iff 0).mpr (.inl rfl)⟩
                    | 1 => ⟨1, (hdelta_iff 1).mpr (.inr rfl)⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        rcases (hdelta_iff x).mp hx with h | h <;> simp [toF, h])
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        rcases (hdelta_iff a).mp ha with rfl | rfl <;>
          rcases (hdelta_iff b).mp hb with rfl | rfl <;>
          (change (SimpleGraph.pathGraph 2).Adj (toF ⟨_, ha⟩) (toF ⟨_, hb⟩) ↔ g3L3.Adj _ _
           dsimp [toF]; decide) }
  have hd0 : IsDeltaVertex g3L3 0 := by rw [isDeltaVertex_def, hmax]; decide
  have hp : ∀ {v : Fin 7}, v = 2 ∨ v = 3 ∨ v = 4 → IsDeltaPredVertex g3L3 v := by
    rintro v (rfl | rfl | rfl) <;> rw [isDeltaPredVertex_def, hmax] <;> decide
  let DPE := {e : g3L3.edgeSet // ∃ u v : Fin 7,
    (e : Sym2 (Fin 7)) = s(u, v) ∧ IsDeltaVertex g3L3 u ∧ IsDeltaPredVertex g3L3 v}
  let mkD : Fin 3 → DPE
    | 0 => ⟨⟨s(0, 2), by decide⟩, ⟨0, 2, rfl, hd0, hp (.inl rfl)⟩⟩
    | 1 => ⟨⟨s(0, 3), by decide⟩, ⟨0, 3, rfl, hd0, hp (.inr (.inl rfl))⟩⟩
    | 2 => ⟨⟨s(0, 4), by decide⟩, ⟨0, 4, rfl, hd0, hp (.inr (.inr rfl))⟩⟩
  have hmkD_inj : Function.Injective mkD := fun i j hij ↦ by
    have hv := congrArg (fun x : DPE ↦ (x.1 : Sym2 (Fin 7))) hij
    fin_cases i <;> fin_cases j <;> simp only [mkD] at hv <;> simp at hv ⊢
  refine ⟨hmax, ⟨isoDelta⟩, ?_⟩; rw [deltaToPredEdgeCount_def]
  exact (by simp : 3 = Nat.card (Fin 3)).trans_le (Nat.card_le_card_of_injective mkD hmkD_inj)

/-- Prolificness and exact `dgc = 11 / 2` formula for `g3Graph` (`G3M`). -/
theorem g3Graph_dgc :
    IsProlific g3Graph ∧ dgc g3Graph = 11 / 2 ∧
      ∀ k : ℕ, k ≥ 5 → ((iterLineGraph g3Graph k).maxDegree : ℚ) =
        (11 / 2) * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  classical
  have hiso1 : iterLineGraph g3Graph 1 ≃g g3L1 :=
    (iterLineGraphSuccIso g3Graph 0).trans g3L1Iso.symm
  have hiso2 : iterLineGraph g3Graph 2 ≃g g3L2 :=
    (iterLineGraphSuccIso g3Graph 1).trans (hiso1.lineGraph.trans g3L2Iso.symm)
  have hiso3 : iterLineGraph g3Graph 3 ≃g g3L3 :=
    (iterLineGraphSuccIso g3Graph 2).trans (hiso2.lineGraph.trans g3L3Iso.symm)
  obtain ⟨hmax_g3L3, hdelta_iso, hedges3⟩ := g3L3_long_delta_data
  obtain ⟨_, _, htri_g3L3, hmax_g3L3_2⟩ :=
    lemma_long_delta_path (by omega : 1 ≤ 2) hdelta_iso hedges3
  have hiso5 : iterLineGraph g3Graph 5 ≃g iterLineGraph g3L3 2 :=
    (iterLineGraphAddIso g3Graph 3 2).trans (isoIterLineGraph hiso3 2)
  have hmax5 : (iterLineGraph g3Graph 5).maxDegree = 13 := by
    rw [hiso5.maxDegree_eq, hmax_g3L3_2, hmax_g3L3]; norm_num
  have hk_eq : ∀ k : ℕ, k ≥ 5 → ((iterLineGraph g3Graph k).maxDegree : ℚ) =
      (11 / 2) * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := fun k hk ↦ by
    have hdf := observation_direct_formula ((iso_hasDeltaTriangle_iff hiso5).mpr htri_g3L3) hk
    rw [hmax5] at hdf
    have hq : ((iterLineGraph g3Graph k).maxDegree : ℚ) =
        (((11 : ℤ) * (2 : ℤ) ^ (k - 5) + 2 : ℤ) : ℚ) :=
      congrArg Int.cast (by norm_num at hdf; exact hdf)
    push_cast at hq
    have hpow : (11 / 2 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 4) = 11 * (2 : ℚ) ^ (k - 5) := by
      rw [← zpow_natCast 2 (k - 5), Int.ofNat_sub hk,
        show (k : ℤ) - 4 = ((k : ℤ) - (5 : ℕ)) + 1 by omega,
        zpow_add₀ two_zpow_ne_zero, zpow_one]; ring
    linarith
  exact ⟨isProlific_g3Graph, dgc_eq_of_eventually (isProlific_iff.mp isProlific_g3Graph).1
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp isProlific_g3Graph).2.1) hk_eq, hk_eq⟩

private lemma dgc_ge_11_2_of_not_g1_g2 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G) (h1 : ¬ IsInG1 G) (h2 : ¬ IsInG2 G) :
    11 / 2 ≤ dgc G := by
  by_cases h4 : 4 ≤ G.maxDegree
  · exact le_trans (by norm_num : (11 / 2 : ℚ) ≤ 8) (lemma_deg4_above hprof h4).2
  · by_cases hacyc : G.IsAcyclic
    · have hmax3 : G.maxDegree = 3 := by have := (isProlific_iff.mp hprof).2.1; omega
      rcases prolific_isAcyclic_maxDeg3_cases hprof hacyc hmax3 with hg1 | hg2 | hg3 | hiso | hadj3
      · exact (h1 hg1).elim
      · exact (h2 hg2).elim
      · have hle := observation_r2_to_dgc isProlific_g3Graph hprof ⟨le_rfl,
          (iterLineGraphZeroIso g3Graph).isContained.trans
            (hg3.trans (iterLineGraphZeroIso G).symm.isContained)⟩
        rwa [g3Graph_dgc.2.1] at hle
      · obtain ⟨iso⟩ := hiso; rw [iso_dgc_eq iso, g4Graph_dgc.1]; norm_num
      · exact le_trans (by norm_num : (11 / 2 : ℚ) ≤ 8) (lemma_deg3_to_deg3 hprof hadj3).2
    · exact le_trans (by norm_num : (11 / 2 : ℚ) ≤ 6) (lemma_cyc_pen_of_not_isAcyclic hprof hacyc).2

/-- **Lemma `G2M` (lower bound)**: every prolific graph `G ∉ 𝒢₁` satisfies `4 ≤ dgc G`. -/
theorem lemma_g2_min {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G) (hnot : ¬ IsInG1 G) : 4 ≤ dgc G := by
  by_cases h2 : IsInG2 G
  · rcases h2 with ⟨a, ha, ⟨iso⟩⟩ | ⟨b, hb, ⟨iso⟩⟩
    · rw [iso_dgc_eq iso, (g21Graph_dgc ha).2.1]
    · rw [iso_dgc_eq iso, (g22Graph_dgc hb).2.1]
  · exact le_trans (by norm_num) (dgc_ge_11_2_of_not_g1_g2 hprof hnot h2)

/-- **Corollary `G2M` (`min = 4`)**: the minimum degree growth constant among prolific graphs other
than `G₁` is `4`, attained by `g21Graph a` (`a ≥ 6`) and `g22Graph b` (`b ≥ 8`). -/
theorem min_dgc_diff_g1_eq_four :
    (∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      IsProlific G → ¬ IsInG1 G → (4 : ℚ) ≤ dgc G) ∧
      (∀ {a : ℕ}, 6 ≤ a → IsProlific (g21Graph a) ∧ ¬ IsInG1 (g21Graph a) ∧
        dgc (g21Graph a) = 4) ∧
      (∀ {b : ℕ}, 8 ≤ b → IsProlific (g22Graph b) ∧ ¬ IsInG1 (g22Graph b) ∧
        dgc (g22Graph b) = 4) := by
  refine ⟨fun {_} _ _ _ _ hp hn ↦ lemma_g2_min hp hn,
    fun {a} ha ↦ ⟨(g21Graph_dgc ha).1, ?_, (g21Graph_dgc ha).2.1⟩,
    fun {b} hb ↦ ⟨(g22Graph_dgc hb).1, ?_, (g22Graph_dgc hb).2.1⟩⟩ <;>
    (rintro ⟨e⟩; have := Fintype.card_congr e.toEquiv; simp only [Fintype.card_fin] at this; omega)

/-- **Theorem `𝒢₁`**: `IsInG1 G ↔ IsProlific G ∧ dgc G = 3`. -/
theorem theorem_g1_char {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : IsInG1 G ↔ IsProlific G ∧ dgc G = 3 := by
  refine ⟨fun ⟨e⟩ ↦ ⟨(iso_isProlific_iff e).mpr isProlific_g1Graph,
    (iso_dgc_eq e).trans g1Graph_dgc.1⟩, fun ⟨hprof, hdgc⟩ ↦ ?_⟩
  by_contra hnot; have := lemma_g2_min hprof hnot; linarith

/-- **Lemma `G3M` (lower bound)**: every prolific graph `G ∉ 𝒢₁ ∪ 𝒢₂` satisfies `11 / 2 ≤ dgc G`. -/
theorem lemma_g3_min {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G) (h1 : ¬ IsInG1 G) (h2 : ¬ IsInG2 G) :
    11 / 2 ≤ dgc G := dgc_ge_11_2_of_not_g1_g2 hprof h1 h2

/-- **Corollary `G3M` (`min = 11 / 2`)**: the minimum degree growth constant among prolific graphs
outside `𝒢₁ ∪ 𝒢₂` is `11 / 2`, attained by `g3Graph`. -/
theorem min_dgc_diff_g1_g2_eq :
    (∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      IsProlific G → ¬ IsInG1 G → ¬ IsInG2 G → (11 / 2 : ℚ) ≤ dgc G) ∧
      (IsProlific g3Graph ∧ ¬ IsInG1 g3Graph ∧ ¬ IsInG2 g3Graph ∧ dgc g3Graph = 11 / 2) := by
  refine ⟨fun {_} _ _ _ _ hp h1 h2 ↦ lemma_g3_min hp h1 h2, isProlific_g3Graph, ?_, ?_,
    g3Graph_dgc.2.1⟩
  · rintro ⟨e⟩; have := Fintype.card_congr e.toEquiv; simp only [Fintype.card_fin] at this; omega
  · rintro (⟨a, ha, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩) <;>
      have h := (iso_dgc_eq e).symm.trans g3Graph_dgc.2.1
    · rw [(g21Graph_dgc ha).2.1] at h; norm_num at h
    · rw [(g22Graph_dgc hb).2.1] at h; norm_num at h

/-- **Theorem `G2G` (`𝒢₂` characterization)**: `IsInG2 G ↔ IsProlific G ∧ dgc G = 4`. -/
theorem theorem_g2_char {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : IsInG2 G ↔ IsProlific G ∧ dgc G = 4 := by
  refine ⟨?_, fun ⟨hprof, hdgc⟩ ↦ ?_⟩
  · rintro (⟨a, ha, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩)
    · exact ⟨(iso_isProlific_iff e).mpr (g21Graph_dgc ha).1,
        (iso_dgc_eq e).trans (g21Graph_dgc ha).2.1⟩
    · exact ⟨(iso_isProlific_iff e).mpr (g22Graph_dgc hb).1,
        (iso_dgc_eq e).trans (g22Graph_dgc hb).2.1⟩
  · have h1 : ¬ IsInG1 G := fun hg1 ↦ by have := (theorem_g1_char.mp hg1).2; linarith
    by_contra h2; have := lemma_g3_min hprof h1 h2; linarith

end SecondAndThirdMinima

end Papers.arxiv_2602_09585
