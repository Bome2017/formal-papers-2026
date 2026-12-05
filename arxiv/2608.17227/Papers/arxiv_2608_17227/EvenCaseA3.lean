module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Pournader, "Completing the Boundary
   Case of the Mahmoodian-Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions
   of Complete Tripartite Graphs", arXiv:2608.17227 (arXiv:2608.17227v1),
   https://arxiv.org/abs/2608.17227v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17227.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even-Boundary Case `a = 3`: Cyclic 5-Cycle Decomposition of `K_{2 G₀ a, 2 G₀ b, 2 a b}`

This module constructs an explicit $5$-cycle decomposition of $K_{2 G_0 a, 2 G_0 b, 2 a b}$ for
even $G_0 \ge 2$ and odd $a, b \ge 3$ satisfying $a + b = 4 G_0$ and $G_0 \le a \le b$.

## Main declarations

* `Papers.arxiv_2608_17227.evenCaseA3_hasFiveCycleDecomposition`: unconditional existence of a
  $5$-cycle decomposition of `completeTripartiteGraph (2 * G₀ * a) (2 * G₀ * b) (2 * a * b)` when
  `G₀ ≥ 2` is even, `a, b ≥ 3` are odd, `a + b = 4 * G₀`, and `G₀ ≤ a ≤ b`.

## Source correspondence

* Supports the third structural family of `evenBoundary_classification`
  (`Papers/arxiv_2608_17227/Param.lean`) in the all-even boundary case referenced in
  `tripartite_5_cycle.tex` (`arXiv:2608.17227v1`)
  lines 448–461.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17227

open SimpleGraph Finset

section Helpers

private lemma fin3_cases (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by
  have h : s.val < 3 := s.isLt
  rcases hval : s.val with _ | _ | _ | k
  · exact Or.inl (Fin.ext hval)
  · exact Or.inr (Or.inl (Fin.ext hval))
  · exact Or.inr (Or.inr (Fin.ext hval))
  · omega

private lemma zmod2_cases (α : ZMod 2) : α = 0 ∨ α = 1 := by
  have h : α.val < 2 := ZMod.val_lt α
  rcases hval : α.val with _ | _ | k
  · exact Or.inl (by rw [← ZMod.natCast_zmod_val α, hval]; rfl)
  · exact Or.inr (by rw [← ZMod.natCast_zmod_val α, hval]; rfl)
  · omega

private lemma zmod_self_ne_sub_one {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i ≠ i - 1 := by
  intro h
  have : Fact (1 < n) := ⟨by omega⟩
  apply one_ne_zero (α := ZMod n)
  calc (1 : ZMod n) = i - (i - 1) := by ring
    _ = i - i := by rw [← h]
    _ = 0 := sub_self i

private lemma zmod_add_nat_ne_add_succ {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) (m : ℕ) :
    i + (m : ZMod n) ≠ i + ((m + 1 : ℕ) : ZMod n) := by
  intro h
  have : Fact (1 < n) := ⟨by omega⟩
  apply one_ne_zero (α := ZMod n)
  have hc : ((m + 1 : ℕ) : ZMod n) = (m : ZMod n) + 1 := Nat.cast_add_one m
  calc (1 : ZMod n) = (i + ((m : ZMod n) + 1)) - (i + (m : ZMod n)) := by ring
    _ = (i + ((m + 1 : ℕ) : ZMod n)) - (i + (m : ZMod n)) := by rw [hc]
    _ = 0 := sub_eq_zero.mpr h.symm

private lemma zmod_add_val_sub {n : ℕ} [NeZero n] (x y : ZMod n) :
    x + (((y - x).val : ℕ) : ZMod n) = y := by
  rw [ZMod.natCast_zmod_val]
  ring

private lemma zmod_add_one_add_nat {n : ℕ} (i : ZMod n) (m : ℕ) :
    i + 1 + (m : ZMod n) = i + ((m + 1 : ℕ) : ZMod n) := by
  rw [Nat.cast_add_one]
  ring

end Helpers

section Construction

private def A3Part (G₀ a b : ℕ) : Fin 3 → Type
  | 0 => ZMod G₀ × ZMod 2 × ZMod a
  | 1 => ZMod G₀ × ZMod 2 × ZMod b
  | 2 => ZMod 2 × ZMod a × ZMod b

private instance instFintypeA3Part (G₀ a b : ℕ) [NeZero G₀] [NeZero a] [NeZero b] (s : Fin 3) :
    Fintype (A3Part G₀ a b s) :=
  match s with
  | 0 => inferInstanceAs (Fintype (ZMod G₀ × ZMod 2 × ZMod a))
  | 1 => inferInstanceAs (Fintype (ZMod G₀ × ZMod 2 × ZMod b))
  | 2 => inferInstanceAs (Fintype (ZMod 2 × ZMod a × ZMod b))

private instance instDecidableEqA3Part (G₀ a b : ℕ) (s : Fin 3) :
    DecidableEq (A3Part G₀ a b s) :=
  match s with
  | 0 => inferInstanceAs (DecidableEq (ZMod G₀ × ZMod 2 × ZMod a))
  | 1 => inferInstanceAs (DecidableEq (ZMod G₀ × ZMod 2 × ZMod b))
  | 2 => inferInstanceAs (DecidableEq (ZMod 2 × ZMod a × ZMod b))

private abbrev A3Graph (G₀ a b : ℕ) : SimpleGraph (Σ s : Fin 3, A3Part G₀ a b s) :=
  completeMultipartiteGraph (A3Part G₀ a b)

private abbrev vA {G₀ a b : ℕ} (x : ZMod G₀) (α : ZMod 2) (i : ZMod a) :
    Σ s : Fin 3, A3Part G₀ a b s :=
  ⟨0, (x, α, i)⟩

private abbrev vB {G₀ a b : ℕ} (y : ZMod G₀) (β : ZMod 2) (j : ZMod b) :
    Σ s : Fin 3, A3Part G₀ a b s :=
  ⟨1, (y, β, j)⟩

private abbrev vC {G₀ a b : ℕ} (γ : ZMod 2) (z : ZMod a) (k : ZMod b) :
    Σ s : Fin 3, A3Part G₀ a b s :=
  ⟨2, (γ, z, k)⟩

private lemma sigma_mk_ne_of_ne_fst {α : Fin 3 → Type*} {s₁ s₂ : Fin 3} (h : s₁ ≠ s₂)
    (x : α s₁) (y : α s₂) : (⟨s₁, x⟩ : Σ s, α s) ≠ ⟨s₂, y⟩ :=
  fun heq ↦ h (congrArg Sigma.fst heq)

private lemma sigma_mk_ne_of_ne_snd {α : Fin 3 → Type*} {s : Fin 3} {x y : α s}
    (h : x ≠ y) : (⟨s, x⟩ : Σ s, α s) ≠ ⟨s, y⟩ :=
  fun heq ↦ h (eq_of_heq (Sigma.ext_iff.mp heq).2)

private lemma nodup_BACAC {G₀ a b : ℕ} (p₀ : ZMod G₀ × ZMod 2 × ZMod b)
    {a₁ a₂ : ZMod G₀ × ZMod 2 × ZMod a} {c₁ c₂ : ZMod 2 × ZMod a × ZMod b}
    (ha : a₁ ≠ a₂) (hc : c₁ ≠ c₂) :
    [(⟨0, a₁⟩ : Σ s : Fin 3, A3Part G₀ a b s), ⟨2, c₁⟩, ⟨0, a₂⟩, ⟨2, c₂⟩, ⟨1, p₀⟩].Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr
    ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h)
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
    · exact sigma_mk_ne_of_ne_snd ha h
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h)
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
    · exact sigma_mk_ne_of_ne_snd hc h
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h)
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
  · simp only [List.mem_singleton]
    exact sigma_mk_ne_of_ne_fst (by decide) _ _

private lemma nodup_ABCBC {G₀ a b : ℕ} (p₀ : ZMod G₀ × ZMod 2 × ZMod a)
    {b₁ b₂ : ZMod G₀ × ZMod 2 × ZMod b} {c₁ c₂ : ZMod 2 × ZMod a × ZMod b}
    (hb : b₁ ≠ b₂) (hc : c₁ ≠ c₂) :
    [(⟨1, b₁⟩ : Σ s : Fin 3, A3Part G₀ a b s), ⟨2, c₁⟩, ⟨1, b₂⟩, ⟨2, c₂⟩, ⟨0, p₀⟩].Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr
    ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h)
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
    · exact sigma_mk_ne_of_ne_snd hb h
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h)
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
    · exact sigma_mk_ne_of_ne_snd hc h
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h)
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
    · exact sigma_mk_ne_of_ne_fst (by decide) _ _ h
  · simp only [List.mem_singleton]
    exact sigma_mk_ne_of_ne_fst (by decide) _ _

private def fam1Walk {G₀ a b u₀ : ℕ} (q : Fin u₀) (s t : ZMod 2)
    (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    (A3Graph G₀ a b).Walk (vB (x + (q.1 : ZMod G₀)) s j) (vB (x + (q.1 : ZMod G₀)) s j) :=
  Walk.cons (v := vA x t i) (by simp)
    (Walk.cons (v := vC (s + t) (i + ((3 * q.1 : ℕ) : ZMod a)) j) (by simp)
      (Walk.cons (v := vA x s (i - 1)) (by simp)
        (Walk.cons (v := vC (s + t) (i + ((3 * q.1 + 1 : ℕ) : ZMod a)) (j + (q.1 : ZMod b)))
          (by simp)
          (Walk.cons (v := vB (x + (q.1 : ZMod G₀)) s j) (by simp) Walk.nil))))

private lemma fam1Walk_isCycle {G₀ a b u₀ : ℕ} (ha3 : 3 ≤ a) (q : Fin u₀) (s t : ZMod 2)
    (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    (fam1Walk q s t x i j).IsCycle ∧ (fam1Walk q s t x i j).length = 5 := by
  refine fiveWalk_isCycle _ _ _ _ _ (nodup_BACAC _ ?_ ?_)
  · intro h
    exact zmod_self_ne_sub_one ha3 i
      (Prod.mk.injEq _ _ _ _ |>.mp (Prod.mk.injEq _ _ _ _ |>.mp h).2).2
  · intro h
    exact zmod_add_nat_ne_add_succ ha3 i (3 * q.1)
      (Prod.mk.injEq _ _ _ _ |>.mp (Prod.mk.injEq _ _ _ _ |>.mp h).2).1

private def fam2Walk {G₀ a b u₀ v₀ : ℕ} (p : Fin v₀) (s t : ZMod 2)
    (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    (A3Graph G₀ a b).Walk (vA x s i) (vA x s i) :=
  Walk.cons (v := vB (x + ((u₀ + 1 + p.1 : ℕ) : ZMod G₀)) t j) (by simp)
    (Walk.cons (v := vC (s + t) i (j + ((u₀ + 2 + 3 * p.1 : ℕ) : ZMod b))) (by simp)
      (Walk.cons (v := vB (x + ((u₀ + 1 + p.1 : ℕ) : ZMod G₀)) s (j - 1)) (by simp)
        (Walk.cons (v := vC (s + t) (i + ((3 * u₀ + 2 + p.1 : ℕ) : ZMod a))
          (j + ((u₀ + 2 + 3 * p.1 + 1 : ℕ) : ZMod b))) (by simp)
          (Walk.cons (v := vA x s i) (by simp) Walk.nil))))

private lemma fam2Walk_isCycle {G₀ a b u₀ v₀ : ℕ} (hb3 : 3 ≤ b) (p : Fin v₀) (s t : ZMod 2)
    (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    (fam2Walk (u₀ := u₀) p s t x i j).IsCycle ∧
      (fam2Walk (u₀ := u₀) p s t x i j).length = 5 := by
  refine fiveWalk_isCycle _ _ _ _ _ (nodup_ABCBC _ ?_ ?_)
  · intro h
    exact zmod_self_ne_sub_one hb3 j
      (Prod.mk.injEq _ _ _ _ |>.mp (Prod.mk.injEq _ _ _ _ |>.mp h).2).2
  · intro h
    exact zmod_add_nat_ne_add_succ hb3 j (u₀ + 2 + 3 * p.1)
      (Prod.mk.injEq _ _ _ _ |>.mp (Prod.mk.injEq _ _ _ _ |>.mp h).2).2

private def fam3Start {G₀ a b : ℕ} (u₀ : ℕ) (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    Fin 4 → Σ s : Fin 3, A3Part G₀ a b s
  | 0 => vB (x + (u₀ : ZMod G₀)) 0 j
  | 1 => vB (x + (u₀ : ZMod G₀)) 1 j
  | 2 => vA x 0 i
  | 3 => vA x 1 i

@[simp]
private lemma fam3Start_zero {G₀ a b : ℕ} (u₀ : ℕ) (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    fam3Start u₀ x i j 0 = vB (x + (u₀ : ZMod G₀)) 0 j := rfl

@[simp]
private lemma fam3Start_one {G₀ a b : ℕ} (u₀ : ℕ) (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    fam3Start u₀ x i j 1 = vB (x + (u₀ : ZMod G₀)) 1 j := rfl

@[simp]
private lemma fam3Start_two {G₀ a b : ℕ} (u₀ : ℕ) (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    fam3Start u₀ x i j 2 = vA x 0 i := rfl

@[simp]
private lemma fam3Start_three {G₀ a b : ℕ} (u₀ : ℕ) (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    fam3Start u₀ x i j 3 = vA x 1 i := rfl

private def fam3Walk {G₀ a b : ℕ} (u₀ : ℕ) (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    ∀ r : Fin 4, (A3Graph G₀ a b).Walk (fam3Start u₀ x i j r) (fam3Start u₀ x i j r)
  | 0 => Walk.cons (v := vA x 0 i) (by simp)
      (Walk.cons (v := vC 0 (i + ((3 * u₀ : ℕ) : ZMod a)) j) (by simp)
        (Walk.cons (v := vA x 1 i) (by simp)
          (Walk.cons (v := vC 1 (i + ((3 * u₀ : ℕ) : ZMod a)) (j + (u₀ : ZMod b))) (by simp)
            (Walk.cons (v := vB (x + (u₀ : ZMod G₀)) 0 j) (by simp) Walk.nil))))
  | 1 => Walk.cons (v := vA x 1 i) (by simp)
      (Walk.cons (v := vC 0 (i + ((3 * u₀ + 1 : ℕ) : ZMod a)) j) (by simp)
        (Walk.cons (v := vA x 0 i) (by simp)
          (Walk.cons (v := vC 1 (i + ((3 * u₀ : ℕ) : ZMod a)) (j + (u₀ : ZMod b))) (by simp)
            (Walk.cons (v := vB (x + (u₀ : ZMod G₀)) 1 j) (by simp) Walk.nil))))
  | 2 => Walk.cons (v := vB (x + (u₀ : ZMod G₀)) 1 j) (by simp)
      (Walk.cons (v := vC 0 i (j + (u₀ : ZMod b))) (by simp)
        (Walk.cons (v := vB (x + (u₀ : ZMod G₀)) 0 j) (by simp)
          (Walk.cons (v := vC 1 (i + ((3 * u₀ + 1 : ℕ) : ZMod a))
            (j + ((u₀ + 1 : ℕ) : ZMod b))) (by simp)
            (Walk.cons (v := vA x 0 i) (by simp) Walk.nil))))
  | 3 => Walk.cons (v := vB (x + (u₀ : ZMod G₀)) 0 j) (by simp)
      (Walk.cons (v := vC 0 i (j + ((u₀ + 1 : ℕ) : ZMod b))) (by simp)
        (Walk.cons (v := vB (x + (u₀ : ZMod G₀)) 1 j) (by simp)
          (Walk.cons (v := vC 1 (i + ((3 * u₀ + 1 : ℕ) : ZMod a))
            (j + ((u₀ + 1 : ℕ) : ZMod b))) (by simp)
            (Walk.cons (v := vA x 1 i) (by simp) Walk.nil))))

private lemma fam3Walk_isCycle {G₀ a b : ℕ} (u₀ : ℕ) (x : ZMod G₀) (i : ZMod a) (j : ZMod b)
    (r : Fin 4) : (fam3Walk u₀ x i j r).IsCycle ∧ (fam3Walk u₀ x i j r).length = 5 := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  fin_cases r
  · exact fiveWalk_isCycle _ _ _ _ _ (nodup_BACAC _ (by simp [h01]) (by simp [h01]))
  · exact fiveWalk_isCycle _ _ _ _ _ (nodup_BACAC _ (by simp [h01.symm]) (by simp [h01]))
  · exact fiveWalk_isCycle _ _ _ _ _ (nodup_ABCBC _ (by simp [h01.symm]) (by simp [h01]))
  · exact fiveWalk_isCycle _ _ _ _ _ (nodup_ABCBC _ (by simp [h01]) (by simp [h01]))

private abbrev A3Idx (G₀ a b u₀ v₀ : ℕ) : Type :=
  (Fin u₀ × ZMod 2 × ZMod 2 × ZMod G₀ × ZMod a × ZMod b) ⊕
  (Fin v₀ × ZMod 2 × ZMod 2 × ZMod G₀ × ZMod a × ZMod b) ⊕
  (Fin 4 × ZMod G₀ × ZMod a × ZMod b)

private def a3Start {G₀ a b u₀ v₀ : ℕ} :
    A3Idx G₀ a b u₀ v₀ → Σ s : Fin 3, A3Part G₀ a b s
  | .inl (q, s, _, x, _, j) => vB (x + (q.1 : ZMod G₀)) s j
  | .inr (.inl (_, s, _, x, i, _)) => vA x s i
  | .inr (.inr (r, x, i, j)) => fam3Start u₀ x i j r

@[simp]
private lemma a3Start_inl {G₀ a b u₀ v₀ : ℕ} (q : Fin u₀) (s t : ZMod 2)
    (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    a3Start (v₀ := v₀) (.inl (q, s, t, x, i, j)) = vB (x + (q.1 : ZMod G₀)) s j := rfl

@[simp]
private lemma a3Start_inr_inl {G₀ a b u₀ v₀ : ℕ} (p : Fin v₀) (s t : ZMod 2)
    (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    a3Start (u₀ := u₀) (.inr (.inl (p, s, t, x, i, j))) = vA x s i := rfl

@[simp]
private lemma a3Start_inr_inr {G₀ a b u₀ v₀ : ℕ} (r : Fin 4)
    (x : ZMod G₀) (i : ZMod a) (j : ZMod b) :
    a3Start (u₀ := u₀) (v₀ := v₀) (.inr (.inr (r, x, i, j))) = fam3Start u₀ x i j r := rfl

private def a3Walk {G₀ a b u₀ v₀ : ℕ} :
    ∀ ι : A3Idx G₀ a b u₀ v₀, (A3Graph G₀ a b).Walk (a3Start ι) (a3Start ι)
  | .inl (q, s, t, x, i, j) => fam1Walk q s t x i j
  | .inr (.inl (p, s, t, x, i, j)) => fam2Walk (u₀ := u₀) p s t x i j
  | .inr (.inr (r, x, i, j)) => fam3Walk u₀ x i j r

private lemma a3Walk_isCycle {G₀ a b u₀ v₀ : ℕ} (ha3 : 3 ≤ a) (hb3 : 3 ≤ b)
    (ι : A3Idx G₀ a b u₀ v₀) :
    (a3Walk ι).IsCycle ∧ (a3Walk ι).length = 5 := by
  rcases ι with ⟨q, s, t, x, i, j⟩ | ⟨p, s, t, x, i, j⟩ | ⟨r, x, i, j⟩
  · exact fam1Walk_isCycle ha3 q s t x i j
  · exact fam2Walk_isCycle (u₀ := u₀) hb3 p s t x i j
  · exact fam3Walk_isCycle u₀ x i j r

private lemma evenCaseA3_cover_AB {G₀ a b u₀ v₀ : ℕ} [NeZero G₀]
    (hu_v : u₀ + v₀ + 1 = G₀)
    (x y : ZMod G₀) (α β : ZMod 2) (i : ZMod a) (j : ZMod b) :
    ∃ ι : A3Idx G₀ a b u₀ v₀, s(vA x α i, vB y β j) ∈ (a3Walk ι).edgeSet := by
  have hdx_lt : (y - x).val < G₀ := ZMod.val_lt (y - x)
  by_cases hdx_u : (y - x).val < u₀
  · let q : Fin u₀ := ⟨(y - x).val, hdx_u⟩
    refine ⟨.inl (q, β, α, x, i, j), ?_⟩
    have hy : x + (q.1 : ZMod G₀) = y := zmod_add_val_sub x y
    rw [Sym2.eq_swap]
    simp [a3Walk, fam1Walk, hy]
  · by_cases hdx_eq : (y - x).val = u₀
    · have hy : x + (u₀ : ZMod G₀) = y := by
        rw [← hdx_eq]
        exact zmod_add_val_sub x y
      rcases zmod2_cases α with rfl | rfl <;> rcases zmod2_cases β with rfl | rfl
      · refine ⟨.inr (.inr (0, x, i, j)), ?_⟩
        rw [Sym2.eq_swap]; simp [a3Walk, fam3Walk, hy]
      · refine ⟨.inr (.inr (2, x, i, j)), ?_⟩
        simp [a3Walk, fam3Walk, hy]
      · refine ⟨.inr (.inr (3, x, i, j)), ?_⟩
        simp [a3Walk, fam3Walk, hy]
      · refine ⟨.inr (.inr (1, x, i, j)), ?_⟩
        rw [Sym2.eq_swap]; simp [a3Walk, fam3Walk, hy]
    · let p : Fin v₀ := ⟨(y - x).val - (u₀ + 1), by omega⟩
      refine ⟨.inr (.inl (p, α, β, x, i, j)), ?_⟩
      have hy : x + ((u₀ + 1 + p.1 : ℕ) : ZMod G₀) = y := by
        have hsum : u₀ + 1 + p.1 = (y - x).val := by dsimp [p]; omega
        rw [hsum]
        exact zmod_add_val_sub x y
      push_cast at hy
      simp [a3Walk, fam2Walk, hy]

private lemma evenCaseA3_cover_AC {G₀ a b u₀ v₀ : ℕ} [NeZero a]
    (ha_eq : 3 * u₀ + v₀ + 2 = a)
    (x : ZMod G₀) (α γ : ZMod 2) (i z : ZMod a) (k : ZMod b) :
    ∃ ι : A3Idx G₀ a b u₀ v₀, s(vA x α i, vC γ z k) ∈ (a3Walk ι).edgeSet := by
  have hdz_lt : (z - i).val < a := ZMod.val_lt (z - i)
  by_cases hdz_u : (z - i).val < 3 * u₀
  · let q : Fin u₀ := ⟨(z - i).val / 3, by omega⟩
    have hrem : (z - i).val % 3 = 0 ∨ (z - i).val % 3 = 1 ∨ (z - i).val % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · refine ⟨.inl (q, γ - α, α, x, i, k), ?_⟩
      have hz : i + ((3 * q.1 : ℕ) : ZMod a) = z := by
        have hsum : 3 * q.1 = (z - i).val := by dsimp [q]; omega
        rw [hsum]
        exact zmod_add_val_sub i z
      push_cast at hz
      have hγ : γ - α + α = γ := sub_add_cancel γ α
      simp [a3Walk, fam1Walk, hz, hγ]
    · refine ⟨.inl (q, α, γ - α, x, i + 1, k), ?_⟩
      have hi1 : i + 1 - 1 = i := by ring
      have hz : i + 1 + ((3 * q.1 : ℕ) : ZMod a) = z := by
        rw [zmod_add_one_add_nat]
        have hsum : 3 * q.1 + 1 = (z - i).val := by dsimp [q]; omega
        rw [hsum]
        exact zmod_add_val_sub i z
      push_cast at hz
      have hγ : α + (γ - α) = γ := add_sub_cancel α γ
      rw [Sym2.eq_swap]
      simp [a3Walk, fam1Walk, hi1, hz, hγ]
    · refine ⟨.inl (q, α, γ - α, x, i + 1, k - (q.1 : ZMod b)), ?_⟩
      have hi1 : i + 1 - 1 = i := by ring
      have hz : i + 1 + ((3 * q.1 + 1 : ℕ) : ZMod a) = z := by
        rw [zmod_add_one_add_nat]
        have hsum : 3 * q.1 + 1 + 1 = (z - i).val := by dsimp [q]; omega
        rw [hsum]
        exact zmod_add_val_sub i z
      push_cast at hz
      have hk : k - (q.1 : ZMod b) + (q.1 : ZMod b) = k := sub_add_cancel k _
      have hγ : α + (γ - α) = γ := add_sub_cancel α γ
      simp [a3Walk, fam1Walk, hi1, hz, hk, hγ]
  · by_cases hdz_0 : (z - i).val = 3 * u₀
    · have hz : i + ((3 * u₀ : ℕ) : ZMod a) = z := by
        rw [← hdz_0]
        exact zmod_add_val_sub i z
      push_cast at hz
      have hk : k - (u₀ : ZMod b) + (u₀ : ZMod b) = k := sub_add_cancel k _
      rcases zmod2_cases α with rfl | rfl <;> rcases zmod2_cases γ with rfl | rfl
      · refine ⟨.inr (.inr (0, x, i, k)), ?_⟩
        simp [a3Walk, fam3Walk, hz]
      · refine ⟨.inr (.inr (1, x, i, k - (u₀ : ZMod b))), ?_⟩
        simp [a3Walk, fam3Walk, hz, hk]
      · refine ⟨.inr (.inr (0, x, i, k)), ?_⟩
        rw [Sym2.eq_swap]; simp [a3Walk, fam3Walk, hz]
      · refine ⟨.inr (.inr (0, x, i, k - (u₀ : ZMod b))), ?_⟩
        simp [a3Walk, fam3Walk, hz, hk]
    · by_cases hdz_1 : (z - i).val = 3 * u₀ + 1
      · have hz : i + ((3 * u₀ + 1 : ℕ) : ZMod a) = z := by
          rw [← hdz_1]
          exact zmod_add_val_sub i z
        push_cast at hz
        have hk : k - ((u₀ : ZMod b) + 1) + ((u₀ : ZMod b) + 1) = k := sub_add_cancel k _
        rcases zmod2_cases α with rfl | rfl <;> rcases zmod2_cases γ with rfl | rfl
        · refine ⟨.inr (.inr (1, x, i, k)), ?_⟩
          rw [Sym2.eq_swap]; simp [a3Walk, fam3Walk, hz]
        · refine ⟨.inr (.inr (2, x, i, k - ((u₀ : ZMod b) + 1))), ?_⟩
          rw [Sym2.eq_swap]; simp [a3Walk, fam3Walk, hz, hk]
        · refine ⟨.inr (.inr (1, x, i, k)), ?_⟩
          simp [a3Walk, fam3Walk, hz]
        · refine ⟨.inr (.inr (3, x, i, k - ((u₀ : ZMod b) + 1))), ?_⟩
          rw [Sym2.eq_swap]; simp [a3Walk, fam3Walk, hz, hk]
      · let p : Fin v₀ := ⟨(z - i).val - (3 * u₀ + 2), by omega⟩
        refine ⟨.inr (.inl (p, α, γ - α, x, i,
          k - ((u₀ : ZMod b) + 2 + 3 * (p.1 : ZMod b) + 1))), ?_⟩
        have hz : i + ((3 * u₀ + 2 + p.1 : ℕ) : ZMod a) = z := by
          have hsum : 3 * u₀ + 2 + p.1 = (z - i).val := by dsimp [p]; omega
          rw [hsum]
          exact zmod_add_val_sub i z
        push_cast at hz
        have hk : k - ((u₀ : ZMod b) + 2 + 3 * (p.1 : ZMod b) + 1) +
            ((u₀ : ZMod b) + 2 + 3 * (p.1 : ZMod b) + 1) = k := sub_add_cancel k _
        have hγ : α + (γ - α) = γ := add_sub_cancel α γ
        rw [Sym2.eq_swap]
        simp [a3Walk, fam2Walk, hz, hk, hγ]

private lemma evenCaseA3_cover_BC {G₀ a b u₀ v₀ : ℕ} [NeZero b]
    (hb_eq : u₀ + 3 * v₀ + 2 = b)
    (y : ZMod G₀) (β γ : ZMod 2) (z : ZMod a) (j k : ZMod b) :
    ∃ ι : A3Idx G₀ a b u₀ v₀, s(vB y β j, vC γ z k) ∈ (a3Walk ι).edgeSet := by
  have hdk_lt : (k - j).val < b := ZMod.val_lt (k - j)
  by_cases hdk_u : (k - j).val < u₀
  · let q : Fin u₀ := ⟨(k - j).val, hdk_u⟩
    refine ⟨.inl (q, β, γ - β, y - (q.1 : ZMod G₀), z - (3 * (q.1 : ZMod a) + 1), j), ?_⟩
    have hy : y - (q.1 : ZMod G₀) + (q.1 : ZMod G₀) = y := sub_add_cancel y _
    have hz : z - (3 * (q.1 : ZMod a) + 1) + (3 * (q.1 : ZMod a) + 1) = z :=
      sub_add_cancel z _
    have hk : j + (q.1 : ZMod b) = k := zmod_add_val_sub j k
    have hγ : β + (γ - β) = γ := add_sub_cancel β γ
    rw [Sym2.eq_swap]
    simp [a3Walk, fam1Walk, hy, hz, hk, hγ]
  · by_cases hdk_0 : (k - j).val = u₀
    · have hk : j + (u₀ : ZMod b) = k := by
        rw [← hdk_0]
        exact zmod_add_val_sub j k
      have hy : y - (u₀ : ZMod G₀) + (u₀ : ZMod G₀) = y := sub_add_cancel y _
      have hz : z - 3 * (u₀ : ZMod a) + 3 * (u₀ : ZMod a) = z := sub_add_cancel z _
      rcases zmod2_cases β with rfl | rfl <;> rcases zmod2_cases γ with rfl | rfl
      · refine ⟨.inr (.inr (2, y - (u₀ : ZMod G₀), z, j)), ?_⟩
        rw [Sym2.eq_swap]; simp [a3Walk, fam3Walk, hy, hk]
      · refine ⟨.inr (.inr (0, y - (u₀ : ZMod G₀), z - 3 * (u₀ : ZMod a), j)), ?_⟩
        rw [Sym2.eq_swap]; simp [a3Walk, fam3Walk, hy, hz, hk]
      · refine ⟨.inr (.inr (2, y - (u₀ : ZMod G₀), z, j)), ?_⟩
        simp [a3Walk, fam3Walk, hy, hk]
      · refine ⟨.inr (.inr (1, y - (u₀ : ZMod G₀), z - 3 * (u₀ : ZMod a), j)), ?_⟩
        rw [Sym2.eq_swap]; simp [a3Walk, fam3Walk, hy, hz, hk]
    · by_cases hdk_1 : (k - j).val = u₀ + 1
      · have hk : j + ((u₀ + 1 : ℕ) : ZMod b) = k := by
          rw [← hdk_1]
          exact zmod_add_val_sub j k
        push_cast at hk
        have hy : y - (u₀ : ZMod G₀) + (u₀ : ZMod G₀) = y := sub_add_cancel y _
        have hz : z - (3 * (u₀ : ZMod a) + 1) + (3 * (u₀ : ZMod a) + 1) = z :=
          sub_add_cancel z _
        rcases zmod2_cases β with rfl | rfl <;> rcases zmod2_cases γ with rfl | rfl
        · refine ⟨.inr (.inr (3, y - (u₀ : ZMod G₀), z, j)), ?_⟩
          simp [a3Walk, fam3Walk, hy, hk]
        · refine ⟨.inr (.inr (2, y - (u₀ : ZMod G₀), z - (3 * (u₀ : ZMod a) + 1), j)), ?_⟩
          simp [a3Walk, fam3Walk, hy, hz, hk]
        · refine ⟨.inr (.inr (3, y - (u₀ : ZMod G₀), z, j)), ?_⟩
          rw [Sym2.eq_swap]; simp [a3Walk, fam3Walk, hy, hk]
        · refine ⟨.inr (.inr (3, y - (u₀ : ZMod G₀), z - (3 * (u₀ : ZMod a) + 1), j)), ?_⟩
          simp [a3Walk, fam3Walk, hy, hz, hk]
      · let p : Fin v₀ := ⟨((k - j).val - (u₀ + 2)) / 3, by omega⟩
        have hy : y - ((u₀ : ZMod G₀) + 1 + (p.1 : ZMod G₀)) +
            ((u₀ : ZMod G₀) + 1 + (p.1 : ZMod G₀)) = y := sub_add_cancel y _
        have hrem : ((k - j).val - (u₀ + 2)) % 3 = 0 ∨
            ((k - j).val - (u₀ + 2)) % 3 = 1 ∨ ((k - j).val - (u₀ + 2)) % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · refine ⟨.inr (.inl (p, γ - β, β,
            y - ((u₀ : ZMod G₀) + 1 + (p.1 : ZMod G₀)), z, j)), ?_⟩
          have hk : j + ((u₀ + 2 + 3 * p.1 : ℕ) : ZMod b) = k := by
            have hsum : u₀ + 2 + 3 * p.1 = (k - j).val := by dsimp [p]; omega
            rw [hsum]
            exact zmod_add_val_sub j k
          push_cast at hk
          have hγ : γ - β + β = γ := sub_add_cancel γ β
          simp [a3Walk, fam2Walk, hy, hk, hγ]
        · refine ⟨.inr (.inl (p, β, γ - β,
            y - ((u₀ : ZMod G₀) + 1 + (p.1 : ZMod G₀)), z, j + 1)), ?_⟩
          have hj1 : j + 1 - 1 = j := by ring
          have hk : j + 1 + ((u₀ + 2 + 3 * p.1 : ℕ) : ZMod b) = k := by
            rw [zmod_add_one_add_nat]
            have hsum : u₀ + 2 + 3 * p.1 + 1 = (k - j).val := by dsimp [p]; omega
            rw [hsum]
            exact zmod_add_val_sub j k
          push_cast at hk
          have hγ : β + (γ - β) = γ := add_sub_cancel β γ
          rw [Sym2.eq_swap]
          simp [a3Walk, fam2Walk, hy, hj1, hk, hγ]
        · refine ⟨.inr (.inl (p, β, γ - β,
            y - ((u₀ : ZMod G₀) + 1 + (p.1 : ZMod G₀)),
            z - (3 * (u₀ : ZMod a) + 2 + (p.1 : ZMod a)), j + 1)), ?_⟩
          have hj1 : j + 1 - 1 = j := by ring
          have hz : z - (3 * (u₀ : ZMod a) + 2 + (p.1 : ZMod a)) +
              (3 * (u₀ : ZMod a) + 2 + (p.1 : ZMod a)) = z := sub_add_cancel z _
          have hk : j + 1 + ((u₀ + 2 + 3 * p.1 + 1 : ℕ) : ZMod b) = k := by
            rw [zmod_add_one_add_nat]
            have hsum : u₀ + 2 + 3 * p.1 + 1 + 1 = (k - j).val := by dsimp [p]; omega
            rw [hsum]
            exact zmod_add_val_sub j k
          push_cast at hk
          have hγ : β + (γ - β) = γ := add_sub_cancel β γ
          simp [a3Walk, fam2Walk, hy, hj1, hz, hk, hγ]

end Construction

/-- For even `G₀ ≥ 2` and odd `a, b ≥ 3` satisfying `a + b = 4 * G₀` and `G₀ ≤ a ≤ b`, the
complete tripartite graph `K_{2 * G₀ * a, 2 * G₀ * b, 2 * a * b}` admits a $5$-cycle
decomposition. -/
theorem evenCaseA3_hasFiveCycleDecomposition {G₀ a b : ℕ} (hG₀ : Even G₀) (hG₀2 : 2 ≤ G₀)
    (ha : Odd a) (hb : Odd b) (hab : a + b = 4 * G₀) (hGa : G₀ ≤ a) (hle : a ≤ b)
    (ha3 : 3 ≤ a) (hb3 : 3 ≤ b) :
    HasFiveCycleDecomposition (completeTripartiteGraph (2 * G₀ * a) (2 * G₀ * b) (2 * a * b)) := by
  have : NeZero G₀ := ⟨by omega⟩
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  let u₀ := (a - G₀ - 1) / 2
  let v₀ := (b - G₀ - 1) / 2
  obtain ⟨mG, hmG⟩ := hG₀
  obtain ⟨ma, hma⟩ := ha
  obtain ⟨mb, hmb⟩ := hb
  have hu_v : u₀ + v₀ + 1 = G₀ := by omega
  have ha_eq : 3 * u₀ + v₀ + 2 = a := by omega
  have hb_eq : u₀ + 3 * v₀ + 2 = b := by omega
  have h0 : Fintype.card (A3Part G₀ a b 0) = 2 * G₀ * a := by
    change Fintype.card (ZMod G₀ × ZMod 2 × ZMod a) = 2 * G₀ * a
    simp only [Fintype.card_prod, ZMod.card]; ring
  have h1 : Fintype.card (A3Part G₀ a b 1) = 2 * G₀ * b := by
    change Fintype.card (ZMod G₀ × ZMod 2 × ZMod b) = 2 * G₀ * b
    simp only [Fintype.card_prod, ZMod.card]; ring
  have h2 : Fintype.card (A3Part G₀ a b 2) = 2 * a * b := by
    change Fintype.card (ZMod 2 × ZMod a × ZMod b) = 2 * a * b
    simp only [Fintype.card_prod, ZMod.card]; ring
  let iso :
      completeTripartiteGraph (2 * G₀ * a) (2 * G₀ * b) (2 * a * b) ≃g A3Graph G₀ a b :=
    completeTripartiteGraphIsoCompleteMultipartite h0 h1 h2
  have hG : HasFiveCycleDecomposition (A3Graph G₀ a b) := by
    classical
    refine hasFiveCycleDecomposition_of_cover_and_card
      (a3Start (u₀ := u₀) (v₀ := v₀)) (a3Walk (u₀ := u₀) (v₀ := v₀))
      (a3Walk_isCycle ha3 hb3) ?_ ?_
    · intro e he
      rcases e with ⟨⟨s₁, p₁⟩, ⟨s₂, p₂⟩⟩
      rcases fin3_cases s₁ with rfl | rfl | rfl <;> rcases fin3_cases s₂ with rfl | rfl | rfl
      · exact absurd rfl (he : (0 : Fin 3) ≠ 0)
      · exact evenCaseA3_cover_AB hu_v p₁.1 p₂.1 p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2
      · exact evenCaseA3_cover_AC ha_eq p₁.1 p₁.2.1 p₂.1 p₁.2.2 p₂.2.1 p₂.2.2
      · change ∃ ι : A3Idx G₀ a b u₀ v₀,
            s((⟨1, p₁⟩ : Σ s : Fin 3, A3Part G₀ a b s), ⟨0, p₂⟩) ∈ (a3Walk ι).edgeSet
        rw [Sym2.eq_swap]
        exact evenCaseA3_cover_AB hu_v p₂.1 p₁.1 p₂.2.1 p₁.2.1 p₂.2.2 p₁.2.2
      · exact absurd rfl (he : (1 : Fin 3) ≠ 1)
      · exact evenCaseA3_cover_BC hb_eq p₁.1 p₁.2.1 p₂.1 p₂.2.1 p₁.2.2 p₂.2.2
      · change ∃ ι : A3Idx G₀ a b u₀ v₀,
            s((⟨2, p₁⟩ : Σ s : Fin 3, A3Part G₀ a b s), ⟨0, p₂⟩) ∈ (a3Walk ι).edgeSet
        rw [Sym2.eq_swap]
        exact evenCaseA3_cover_AC ha_eq p₂.1 p₂.2.1 p₁.1 p₂.2.2 p₁.2.1 p₁.2.2
      · change ∃ ι : A3Idx G₀ a b u₀ v₀,
            s((⟨2, p₁⟩ : Σ s : Fin 3, A3Part G₀ a b s), ⟨1, p₂⟩) ∈ (a3Walk ι).edgeSet
        rw [Sym2.eq_swap]
        exact evenCaseA3_cover_BC hb_eq p₂.1 p₂.2.1 p₁.1 p₁.2.1 p₂.2.2 p₁.2.2
      · exact absurd rfl (he : (2 : Fin 3) ≠ 2)
    · rw [card_edgeFinset_eq_of_iso iso, card_edgeFinset_completeTripartiteGraph]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      calc (2 * G₀ * a) * (2 * G₀ * b) + (2 * G₀ * a) * (2 * a * b) +
            (2 * G₀ * b) * (2 * a * b)
          = 4 * G₀ * a * b * (G₀ + (a + b)) := by ring
        _ = 4 * G₀ * a * b * (G₀ + 4 * G₀) := by rw [hab]
        _ = 5 * (4 * (u₀ + v₀ + 1) * G₀ * a * b) := by rw [hu_v]; ring
        _ = 5 * (u₀ * (2 * (2 * (G₀ * (a * b)))) +
              (v₀ * (2 * (2 * (G₀ * (a * b)))) + 4 * (G₀ * (a * b)))) := by ring
  exact (hasFiveCycleDecomposition_iff_of_iso iso).mpr hG

end Papers.arxiv_2608_17227
