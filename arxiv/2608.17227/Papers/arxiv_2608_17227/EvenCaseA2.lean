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
# Even-Boundary Case `a = 2`: Cyclic 5-Cycle Decomposition of `K_{2ga, 2gb, 4ab}`

This module constructs an explicit $5$-cycle decomposition of $K_{2 g a, 2 g b, 4 a b}$ for odd
positive integers $g, a, b$ satisfying $a + b = 2 g$, $a \le b$, and $g < 2 a$.

## Main declarations

* `Papers.arxiv_2608_17227.evenCaseA2_hasFiveCycleDecomposition`: unconditional existence of a
  $5$-cycle decomposition of `completeTripartiteGraph (2 * g * a) (2 * g * b) (4 * a * b)` when
  `g, a, b` are odd positive integers with `a + b = 2 * g`, `a ≤ b`, and `g < 2 * a`.

## Source correspondence

* Supports the second structural family of `evenBoundary_classification`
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

private lemma fin2_cases (t : Fin 2) : t = 0 ∨ t = 1 := by
  have h : t.val < 2 := t.isLt
  rcases hval : t.val with _ | _ | k
  · exact Or.inl (Fin.ext hval)
  · exact Or.inr (Fin.ext hval)
  · omega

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

private lemma zmod4_cases (r : ZMod 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
  have h : r.val < 4 := ZMod.val_lt r
  rcases hval : r.val with _ | _ | _ | _ | k
  · exact Or.inl (by rw [← ZMod.natCast_zmod_val r, hval]; rfl)
  · exact Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val r, hval]; rfl))
  · exact Or.inr (Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val r, hval]; rfl)))
  · exact Or.inr (Or.inr (Or.inr (by rw [← ZMod.natCast_zmod_val r, hval]; rfl)))
  · omega

private lemma zmod2_add_one_ne (α : ZMod 2) : α ≠ α + 1 := by
  rcases zmod2_cases α with rfl | rfl <;> decide

private lemma zmod2_add_one_add_one (α : ZMod 2) : α + 1 + 1 = α := by
  rcases zmod2_cases α with rfl | rfl <;> decide

private lemma two_mul_val_add_one (α : ZMod 2) :
    (2 : ZMod 4) * ((α + 1).val : ZMod 4) = 2 * (α.val : ZMod 4) + 2 := by
  rcases zmod2_cases α with rfl | rfl <;> decide

private lemma zmod4_two_add_two_val (α : ZMod 2) :
    (2 : ZMod 4) + 2 * ((α + 1).val : ZMod 4) = 2 * (α.val : ZMod 4) := by
  rcases zmod2_cases α with rfl | rfl <;> decide

private lemma zmod4_one_add_two_val (α : ZMod 2) :
    (1 : ZMod 4) + 2 * ((α + 1).val : ZMod 4) = 3 + 2 * (α.val : ZMod 4) := by
  rcases zmod2_cases α with rfl | rfl <;> decide

private lemma zmod4_zero_add_two_val (α : ZMod 2) :
    (0 : ZMod 4) + 2 * ((α + 1).val : ZMod 4) = 2 + 2 * (α.val : ZMod 4) := by
  rcases zmod2_cases α with rfl | rfl <;> decide

end Helpers

section Construction

private def A2Part (g a b : ℕ) : Fin 3 → Type
  | 0 => ZMod g × ZMod 2 × ZMod a
  | 1 => ZMod g × ZMod 2 × ZMod b
  | 2 => ZMod 4 × ZMod a × ZMod b

private instance instFintypeA2Part (g a b : ℕ) [NeZero g] [NeZero a] [NeZero b] (s : Fin 3) :
    Fintype (A2Part g a b s) :=
  match s with
  | 0 => inferInstanceAs (Fintype (ZMod g × ZMod 2 × ZMod a))
  | 1 => inferInstanceAs (Fintype (ZMod g × ZMod 2 × ZMod b))
  | 2 => inferInstanceAs (Fintype (ZMod 4 × ZMod a × ZMod b))

private instance instDecidableEqA2Part (g a b : ℕ) (s : Fin 3) :
    DecidableEq (A2Part g a b s) :=
  match s with
  | 0 => inferInstanceAs (DecidableEq (ZMod g × ZMod 2 × ZMod a))
  | 1 => inferInstanceAs (DecidableEq (ZMod g × ZMod 2 × ZMod b))
  | 2 => inferInstanceAs (DecidableEq (ZMod 4 × ZMod a × ZMod b))

private abbrev A2Graph (g a b : ℕ) : SimpleGraph (Σ s : Fin 3, A2Part g a b s) :=
  completeMultipartiteGraph (A2Part g a b)

private abbrev vA {g a b : ℕ} (x : ZMod g) (α : ZMod 2) (i : ZMod a) :
    Σ s : Fin 3, A2Part g a b s :=
  ⟨0, (x, α, i)⟩

private abbrev vB {g a b : ℕ} (y : ZMod g) (β : ZMod 2) (j : ZMod b) :
    Σ s : Fin 3, A2Part g a b s :=
  ⟨1, (y, β, j)⟩

private abbrev vC {g a b : ℕ} (r : ZMod 4) (z : ZMod a) (k : ZMod b) :
    Σ s : Fin 3, A2Part g a b s :=
  ⟨2, (r, z, k)⟩

private lemma sigma_mk_ne_of_ne_fst {α : Fin 3 → Type*} {s₁ s₂ : Fin 3} (h : s₁ ≠ s₂)
    (x : α s₁) (y : α s₂) : (⟨s₁, x⟩ : Σ s, α s) ≠ ⟨s₂, y⟩ :=
  fun heq ↦ h (congrArg Sigma.fst heq)

private lemma sigma_mk_ne_of_ne_snd {α : Fin 3 → Type*} {s : Fin 3} {x y : α s}
    (h : x ≠ y) : (⟨s, x⟩ : Σ s, α s) ≠ ⟨s, y⟩ :=
  fun heq ↦ h (eq_of_heq (Sigma.ext_iff.mp heq).2)

private lemma nodup_BACAC {g a b : ℕ} (p₀ : ZMod g × ZMod 2 × ZMod b)
    {a₁ a₂ : ZMod g × ZMod 2 × ZMod a} {c₁ c₂ : ZMod 4 × ZMod a × ZMod b}
    (ha : a₁ ≠ a₂) (hc : c₁ ≠ c₂) :
    [(⟨0, a₁⟩ : Σ s : Fin 3, A2Part g a b s), ⟨2, c₁⟩, ⟨0, a₂⟩, ⟨2, c₂⟩, ⟨1, p₀⟩].Nodup := by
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

private lemma nodup_ABCBC {g a b : ℕ} (p₀ : ZMod g × ZMod 2 × ZMod a)
    {b₁ b₂ : ZMod g × ZMod 2 × ZMod b} {c₁ c₂ : ZMod 4 × ZMod a × ZMod b}
    (hb : b₁ ≠ b₂) (hc : c₁ ≠ c₂) :
    [(⟨1, b₁⟩ : Σ s : Fin 3, A2Part g a b s), ⟨2, c₁⟩, ⟨1, b₂⟩, ⟨2, c₂⟩, ⟨0, p₀⟩].Nodup := by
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

private abbrev baseStart {g a b : ℕ} (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    Fin 4 → Σ s : Fin 3, A2Part g a b s
  | 0 => vB x 0 j
  | 1 => vB x 1 j
  | 2 => vA x 0 i
  | 3 => vA x 1 i

private def baseWalk {g a b : ℕ} (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    ∀ t : Fin 4, (A2Graph g a b).Walk (baseStart x i j t) (baseStart x i j t)
  | 0 => Walk.cons (v := vA x 0 i) (by simp)
      (Walk.cons (v := vC 0 i j) (by simp)
        (Walk.cons (v := vA x 1 i) (by simp)
          (Walk.cons (v := vC 1 i j) (by simp)
            (Walk.cons (v := vB x 0 j) (by simp) Walk.nil))))
  | 1 => Walk.cons (v := vA x 1 i) (by simp)
      (Walk.cons (v := vC 2 i j) (by simp)
        (Walk.cons (v := vA x 0 i) (by simp)
          (Walk.cons (v := vC 1 i j) (by simp)
            (Walk.cons (v := vB x 1 j) (by simp) Walk.nil))))
  | 2 => Walk.cons (v := vB x 1 j) (by simp)
      (Walk.cons (v := vC 0 i j) (by simp)
        (Walk.cons (v := vB x 0 j) (by simp)
          (Walk.cons (v := vC 3 i j) (by simp)
            (Walk.cons (v := vA x 0 i) (by simp) Walk.nil))))
  | 3 => Walk.cons (v := vB x 0 j) (by simp)
      (Walk.cons (v := vC 2 i j) (by simp)
        (Walk.cons (v := vB x 1 j) (by simp)
          (Walk.cons (v := vC 3 i j) (by simp)
            (Walk.cons (v := vA x 1 i) (by simp) Walk.nil))))

private lemma baseWalk_isCycle {g a b : ℕ} (x : ZMod g) (i : ZMod a) (j : ZMod b)
    (t : Fin 4) : (baseWalk x i j t).IsCycle ∧ (baseWalk x i j t).length = 5 := by
  have h01_2 : (0 : ZMod 2) ≠ 1 := by decide
  have h01_4 : (0 : ZMod 4) ≠ 1 := by decide
  have h21_4 : (2 : ZMod 4) ≠ 1 := by decide
  have h03_4 : (0 : ZMod 4) ≠ 3 := by decide
  have h23_4 : (2 : ZMod 4) ≠ 3 := by decide
  fin_cases t
  · exact fiveWalk_isCycle _ _ _ _ _
      (nodup_BACAC _ (by simp [h01_2]) (by simp [h01_4]))
  · exact fiveWalk_isCycle _ _ _ _ _
      (nodup_BACAC _ (by simp [h01_2.symm]) (by simp [h21_4]))
  · exact fiveWalk_isCycle _ _ _ _ _
      (nodup_ABCBC _ (by simp [h01_2.symm]) (by simp [h03_4]))
  · exact fiveWalk_isCycle _ _ _ _ _
      (nodup_ABCBC _ (by simp [h01_2]) (by simp [h23_4]))

private def fam1Walk {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (z12 z3 : ZMod a) (k4 : ZMod b)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    (A2Graph g a b).Walk (vB (x + dx) (α + dbeta) j) (vB (x + dx) (α + dbeta) j) :=
  Walk.cons (v := vA x α i) (by simp)
    (Walk.cons (v := vC (r1 + 2 * α.val) (i + z12) j) (by simp)
      (Walk.cons (v := vA x (α + 1) i) (by simp)
        (Walk.cons (v := vC (r3 + 2 * (α + 1).val) (i + z3) (j + k4)) (by simp)
          (Walk.cons (v := vB (x + dx) (α + dbeta) j) (by simp) Walk.nil))))

private lemma fam1Walk_isCycle {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (z12 z3 : ZMod a) (k4 : ZMod b)
    (hdiff : (r1 + 2, z12) ≠ (r3, z3))
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).IsCycle ∧
      (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).length = 5 := by
  refine fiveWalk_isCycle _ _ _ _ _ (nodup_BACAC _ ?_ ?_)
  · simp only [ne_eq, Prod.mk.injEq, true_and, and_true]
    exact zmod2_add_one_ne α
  · intro hc
    simp only [Prod.mk.injEq] at hc
    apply hdiff
    have hr : r1 + 2 = r3 := by
      have h1 := hc.1
      rw [two_mul_val_add_one] at h1
      have h4 : (2 : ZMod 4) + 2 = 0 := by decide
      calc r1 + 2 = (r1 + 2 * (α.val : ZMod 4)) - 2 * (α.val : ZMod 4) + 2 := by ring
        _ = (r3 + (2 * (α.val : ZMod 4) + 2)) - 2 * (α.val : ZMod 4) + 2 := by rw [h1]
        _ = r3 + ((2 : ZMod 4) + 2) := by ring
        _ = r3 := by rw [h4, add_zero]
    have hz : z12 = z3 := add_left_cancel hc.2.1
    exact Prod.ext hr hz

private def fam2Walk {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (k12 k3 : ZMod b) (z4 : ZMod a)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    (A2Graph g a b).Walk (vA x α i) (vA x α i) :=
  Walk.cons (v := vB (x + dx) (α + dbeta) j) (by simp)
    (Walk.cons (v := vC (r1 + 2 * (α + dbeta).val) i (j + k12)) (by simp)
      (Walk.cons (v := vB (x + dx) (α + dbeta + 1) j) (by simp)
        (Walk.cons (v := vC (r3 + 2 * (α + dbeta + 1).val) (i + z4) (j + k3)) (by simp)
          (Walk.cons (v := vA x α i) (by simp) Walk.nil))))

private lemma fam2Walk_isCycle {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (k12 k3 : ZMod b) (z4 : ZMod a)
    (hdiff : (r1 + 2, k12) ≠ (r3, k3))
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).IsCycle ∧
      (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).length = 5 := by
  refine fiveWalk_isCycle _ _ _ _ _ (nodup_ABCBC _ ?_ ?_)
  · simp only [ne_eq, Prod.mk.injEq, true_and, and_true]
    exact zmod2_add_one_ne (α + dbeta)
  · intro hc
    simp only [Prod.mk.injEq] at hc
    apply hdiff
    have hr : r1 + 2 = r3 := by
      have h1 := hc.1
      rw [two_mul_val_add_one] at h1
      have h4 : (2 : ZMod 4) + 2 = 0 := by decide
      calc r1 + 2 = (r1 + 2 * ((α + dbeta).val : ZMod 4)) -
            2 * ((α + dbeta).val : ZMod 4) + 2 := by ring
        _ = (r3 + (2 * ((α + dbeta).val : ZMod 4) + 2)) -
            2 * ((α + dbeta).val : ZMod 4) + 2 := by rw [h1]
        _ = r3 + ((2 : ZMod 4) + 2) := by ring
        _ = r3 := by rw [h4, add_zero]
    have hk : k12 = k3 := add_left_cancel hc.2.2
    exact Prod.ext hr hk

private lemma mem_edgeSet_fam1Walk_0 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (z12 z3 : ZMod a) (k4 : ZMod b)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vA x α i, vB (x + dx) (α + dbeta) j) ∈
      (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).edgeSet := by
  rw [Sym2.eq_swap]
  simp [fam1Walk]

private lemma mem_edgeSet_fam1Walk_1 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (z12 z3 : ZMod a) (k4 : ZMod b)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vA x α i, vC (r1 + 2 * α.val) (i + z12) j) ∈
      (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).edgeSet := by
  simp [fam1Walk]

private lemma mem_edgeSet_fam1Walk_2 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (z12 z3 : ZMod a) (k4 : ZMod b)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vA x (α + 1) i, vC (r1 + 2 * α.val) (i + z12) j) ∈
      (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).edgeSet := by
  rw [Sym2.eq_swap]
  simp [fam1Walk]

private lemma mem_edgeSet_fam1Walk_3 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (z12 z3 : ZMod a) (k4 : ZMod b)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vA x (α + 1) i, vC (r3 + 2 * (α + 1).val) (i + z3) (j + k4)) ∈
      (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).edgeSet := by
  simp [fam1Walk]

private lemma mem_edgeSet_fam1Walk_4 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (z12 z3 : ZMod a) (k4 : ZMod b)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vB (x + dx) (α + dbeta) j, vC (r3 + 2 * (α + 1).val) (i + z3) (j + k4)) ∈
      (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).edgeSet := by
  rw [Sym2.eq_swap]
  simp [fam1Walk]

private lemma mem_edgeSet_fam2Walk_0 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (k12 k3 : ZMod b) (z4 : ZMod a)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vA x α i, vB (x + dx) (α + dbeta) j) ∈
      (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).edgeSet := by
  simp [fam2Walk]

private lemma mem_edgeSet_fam2Walk_1 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (k12 k3 : ZMod b) (z4 : ZMod a)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vB (x + dx) (α + dbeta) j, vC (r1 + 2 * (α + dbeta).val) i (j + k12)) ∈
      (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).edgeSet := by
  simp [fam2Walk]

private lemma mem_edgeSet_fam2Walk_2 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (k12 k3 : ZMod b) (z4 : ZMod a)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vB (x + dx) (α + dbeta + 1) j, vC (r1 + 2 * (α + dbeta).val) i (j + k12)) ∈
      (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).edgeSet := by
  rw [Sym2.eq_swap]
  simp [fam2Walk]

private lemma mem_edgeSet_fam2Walk_3 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (k12 k3 : ZMod b) (z4 : ZMod a)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vB (x + dx) (α + dbeta + 1) j,
      vC (r3 + 2 * (α + dbeta + 1).val) (i + z4) (j + k3)) ∈
      (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).edgeSet := by
  simp [fam2Walk]

private lemma mem_edgeSet_fam2Walk_4 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 4) (k12 k3 : ZMod b) (z4 : ZMod a)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vA x α i, vC (r3 + 2 * (α + dbeta + 1).val) (i + z4) (j + k3)) ∈
      (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).edgeSet := by
  rw [Sym2.eq_swap]
  simp [fam2Walk]

private abbrev A2Idx (g a b uHalf mBound : ℕ) : Type :=
  (ZMod g × ZMod a × ZMod b × Fin 4) ⊕
  (Fin uHalf × Fin 2 × ZMod g × ZMod 2 × ZMod a × ZMod b) ⊕
  (Fin (mBound - uHalf) × Fin 2 × ZMod g × ZMod 2 × ZMod a × ZMod b) ⊕
  (Fin mBound × Fin 2 × ZMod g × ZMod 2 × ZMod a × ZMod b)

private abbrev a2Start {g a b uHalf mBound : ℕ} :
    A2Idx g a b uHalf mBound → Σ s : Fin 3, A2Part g a b s
  | .inl (x, i, j, t) => baseStart x i j t
  | .inr (.inl (q, t, x, α, _, j)) =>
    let dx : ZMod g := if t = 0 then (2 * q.1 + 1 : ℕ) else (2 * q.1 + 2 : ℕ)
    vB (x + dx) (α + 0) j
  | .inr (.inr (.inl (_, _, x, α, i, _))) => vA x α i
  | .inr (.inr (.inr (_, _, x, α, i, _))) => vA x α i

private def a2Walk {g a b : ℕ} (uHalf vHalf mBound : ℕ) :
    ∀ ι : A2Idx g a b uHalf mBound,
      (A2Graph g a b).Walk (a2Start ι) (a2Start ι)
  | .inl (x, i, j, t) => baseWalk x i j t
  | .inr (.inl (q, t, x, α, i, j)) =>
    let dx : ZMod g := if t = 0 then (2 * q.1 + 1 : ℕ) else (2 * q.1 + 2 : ℕ)
    let r1 : ZMod 4 := if t = 0 then 0 else 1
    let r3 : ZMod 4 := if t = 0 then 0 else 2
    fam1Walk dx 0 r1 r3 ((q.1 + 1 : ℕ) : ZMod a) ((uHalf + 1 + q.1 : ℕ) : ZMod a)
      ((vHalf + 1 + q.1 : ℕ) : ZMod b) x α i j
  | .inr (.inr (.inl (idx, t, x, α, i, j))) =>
    let m : ℕ := uHalf + idx.1
    let dx : ZMod g := if t = 0 then (2 * m + 1 : ℕ) else (2 * m + 2 : ℕ)
    let r1 : ZMod 4 := if t = 0 then 0 else 1
    let r3 : ZMod 4 := if t = 0 then 2 else 0
    fam2Walk dx 0 r1 r3 ((idx.1 + 1 : ℕ) : ZMod b) ((vHalf + 1 + m : ℕ) : ZMod b)
      ((uHalf + 1 + m : ℕ) : ZMod a) x α i j
  | .inr (.inr (.inr (m, t, x, α, i, j))) =>
    let idx : ℕ := (mBound - uHalf) + m.1
    let dx : ZMod g := if t = 0 then (2 * m.1 + 1 : ℕ) else (2 * m.1 + 2 : ℕ)
    let r1 : ZMod 4 := if t = 0 then 0 else 1
    let r3 : ZMod 4 := if t = 0 then 1 else 3
    fam2Walk dx 1 r1 r3 ((idx + 1 : ℕ) : ZMod b) ((vHalf + 1 + m.1 : ℕ) : ZMod b)
      ((uHalf + 1 + m.1 : ℕ) : ZMod a) x α i j

private lemma a2Walk_isCycle {g a b uHalf vHalf mBound : ℕ}
    (hb_eq : b = vHalf + mBound + 1) (hu_le : uHalf ≤ mBound)
    (huv : uHalf + vHalf = 2 * mBound) (ι : A2Idx g a b uHalf mBound) :
    (a2Walk uHalf vHalf mBound ι).IsCycle ∧ (a2Walk uHalf vHalf mBound ι).length = 5 := by
  rcases ι with ⟨x, i, j, t⟩ | ⟨q, t, x, α, i, j⟩ | ⟨idx, t, x, α, i, j⟩ | ⟨m, t, x, α, i, j⟩
  · exact baseWalk_isCycle x i j t
  · rcases fin2_cases t with rfl | rfl
    · refine fam1Walk_isCycle _ _ _ _ _ _ _ ?_ x α i j
      intro h
      have h1 : (2 : ZMod 4) = 0 := congrArg Prod.fst h
      exact absurd h1 (by decide)
    · refine fam1Walk_isCycle _ _ _ _ _ _ _ ?_ x α i j
      intro h
      have h1 : (3 : ZMod 4) = 2 := congrArg Prod.fst h
      exact absurd h1 (by decide)
  · rcases fin2_cases t with rfl | rfl
    · refine fam2Walk_isCycle _ _ _ _ _ _ _ ?_ x α i j
      simp only [Fin.isValue, ↓reduceIte, zero_add]
      intro h
      have hk := (Prod.mk.injEq _ _ _ _).mp h |>.2
      have hidx := idx.isLt
      have h1_lt : idx.1 + 1 < b := by omega
      have h3_lt : vHalf + 1 + (uHalf + idx.1) < b := by omega
      have hval := congrArg ZMod.val hk
      rw [ZMod.val_natCast_of_lt h1_lt, ZMod.val_natCast_of_lt h3_lt] at hval
      omega
    · refine fam2Walk_isCycle _ _ _ _ _ _ _ ?_ x α i j
      intro h
      have h1 : (3 : ZMod 4) = 0 := congrArg Prod.fst h
      exact absurd h1 (by decide)
  · rcases fin2_cases t with rfl | rfl
    · refine fam2Walk_isCycle _ _ _ _ _ _ _ ?_ x α i j
      intro h
      have h1 : (2 : ZMod 4) = 1 := congrArg Prod.fst h
      exact absurd h1 (by decide)
    · refine fam2Walk_isCycle _ _ _ _ _ _ _ ?_ x α i j
      simp only [Fin.isValue, Fin.one_eq_zero_iff]
      intro h
      have hk := (Prod.mk.injEq _ _ _ _).mp h |>.2
      have hm := m.isLt
      have h1_lt : (mBound - uHalf) + m.1 + 1 < b := by omega
      have h3_lt : vHalf + 1 + m.1 < b := by omega
      have hval := congrArg ZMod.val hk
      rw [ZMod.val_natCast_of_lt h1_lt, ZMod.val_natCast_of_lt h3_lt] at hval
      omega

private lemma baseWalk_cover_AB {g a b : ℕ} (x : ZMod g) (α β : ZMod 2)
    (i : ZMod a) (j : ZMod b) :
    ∃ t : Fin 4, s(vA x α i, vB x β j) ∈ (baseWalk x i j t).edgeSet := by
  rcases zmod2_cases α with rfl | rfl <;> rcases zmod2_cases β with rfl | rfl
  · exact ⟨0, by simp [baseWalk]⟩
  · exact ⟨2, by simp [baseWalk]⟩
  · exact ⟨3, by simp [baseWalk]⟩
  · exact ⟨1, by simp [baseWalk]⟩

private lemma baseWalk_cover_AC {g a b : ℕ} (x : ZMod g) (α : ZMod 2) (r : ZMod 4)
    (i : ZMod a) (k : ZMod b) :
    ∃ t : Fin 4, s(vA x α i, vC r i k) ∈ (baseWalk x i k t).edgeSet := by
  rcases zmod2_cases α with rfl | rfl <;> rcases zmod4_cases r with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp [baseWalk]⟩
  · exact ⟨1, by simp [baseWalk]⟩
  · exact ⟨1, by simp [baseWalk]⟩
  · exact ⟨2, by simp [baseWalk]⟩
  · exact ⟨0, by simp [baseWalk]⟩
  · exact ⟨0, by simp [baseWalk]⟩
  · exact ⟨1, by simp [baseWalk]⟩
  · exact ⟨3, by simp [baseWalk]⟩

private lemma baseWalk_cover_BC {g a b : ℕ} (y : ZMod g) (β : ZMod 2) (r : ZMod 4)
    (z : ZMod a) (j : ZMod b) :
    ∃ t : Fin 4, s(vB y β j, vC r z j) ∈ (baseWalk y z j t).edgeSet := by
  rcases zmod2_cases β with rfl | rfl <;> rcases zmod4_cases r with rfl | rfl | rfl | rfl
  · exact ⟨2, by simp [baseWalk]⟩
  · exact ⟨0, by simp [baseWalk]⟩
  · exact ⟨3, by simp [baseWalk]⟩
  · exact ⟨2, by simp [baseWalk]⟩
  · exact ⟨2, by simp [baseWalk]⟩
  · exact ⟨1, by simp [baseWalk]⟩
  · exact ⟨3, by simp [baseWalk]⟩
  · exact ⟨3, by simp [baseWalk]⟩

private lemma evenCaseA2_cover_AB {g a b uHalf vHalf mBound : ℕ} [NeZero g]
    (hg_eq : g = 2 * mBound + 1) (hu_le : uHalf ≤ mBound)
    (x y : ZMod g) (α β : ZMod 2) (i : ZMod a) (j : ZMod b) :
    ∃ ι : A2Idx g a b uHalf mBound,
      s(vA x α i, vB y β j) ∈ (a2Walk uHalf vHalf mBound ι).edgeSet := by
  have hdx_lt : (y - x).val < g := ZMod.val_lt (y - x)
  by_cases hdx0 : (y - x).val = 0
  · have hyx : y = x := sub_eq_zero.mp
      (by rw [← ZMod.natCast_zmod_val (y - x), hdx0, Nat.cast_zero])
    rw [hyx]
    obtain ⟨t, ht⟩ := baseWalk_cover_AB x α β i j
    exact ⟨.inl (x, i, j, t), ht⟩
  · have hdx_pos : 0 < (y - x).val := Nat.pos_of_ne_zero hdx0
    let m : ℕ := ((y - x).val - 1) / 2
    have hm_lt : m < mBound := by omega
    by_cases hodd : (y - x).val % 2 = 1
    · have hx_add : x + ((2 * m + 1 : ℕ) : ZMod g) = y := by
        rw [show 2 * m + 1 = (y - x).val by omega, ZMod.natCast_zmod_val]
        ring
      by_cases hαβ : α = β
      · subst hαβ
        by_cases hm_u : m < uHalf
        · refine ⟨.inr (.inl (⟨m, hm_u⟩, 0, x, α, i, j)), ?_⟩
          have hmem := mem_edgeSet_fam1Walk_0
            ((2 * m + 1 : ℕ) : ZMod g) 0 0 0 ((m + 1 : ℕ) : ZMod a)
            ((uHalf + 1 + m : ℕ) : ZMod a) ((vHalf + 1 + m : ℕ) : ZMod b) x α i j
          have he_eq : s(vA x α i, vB (x + (2 * m + 1 : ℕ)) (α + 0) j) =
              s(vA x α i, vB y α j) := by rw [hx_add, add_zero]
          exact he_eq ▸ hmem
        · refine ⟨.inr (.inr (.inl (⟨m - uHalf, by omega⟩, 0, x, α, i, j))), ?_⟩
          have hm_sum : uHalf + (m - uHalf) = m := by omega
          have hmem := mem_edgeSet_fam2Walk_0
            ((2 * (uHalf + (m - uHalf)) + 1 : ℕ) : ZMod g) 0 0 2
            ((m - uHalf + 1 : ℕ) : ZMod b) ((vHalf + 1 + (uHalf + (m - uHalf)) : ℕ) : ZMod b)
            ((uHalf + 1 + (uHalf + (m - uHalf)) : ℕ) : ZMod a) x α i j
          have he_eq : s(vA x α i,
                vB (x + (2 * (uHalf + (m - uHalf)) + 1 : ℕ)) (α + 0) j) =
              s(vA x α i, vB y α j) := by rw [hm_sum, hx_add, add_zero]
          exact he_eq ▸ hmem
      · have hβα : α + 1 = β := by
          rcases zmod2_cases α with rfl | rfl <;> rcases zmod2_cases β with rfl | rfl
          · exact absurd rfl hαβ
          · decide
          · decide
          · exact absurd rfl hαβ
        refine ⟨.inr (.inr (.inr (⟨m, hm_lt⟩, 0, x, α, i, j))), ?_⟩
        have hmem := mem_edgeSet_fam2Walk_0
          ((2 * m + 1 : ℕ) : ZMod g) 1 0 1 (((mBound - uHalf) + m + 1 : ℕ) : ZMod b)
          ((vHalf + 1 + m : ℕ) : ZMod b) ((uHalf + 1 + m : ℕ) : ZMod a) x α i j
        have he_eq : s(vA x α i, vB (x + (2 * m + 1 : ℕ)) (α + 1) j) =
            s(vA x α i, vB y β j) := by rw [hx_add, hβα]
        exact he_eq ▸ hmem
    · have hx_add : x + ((2 * m + 2 : ℕ) : ZMod g) = y := by
        rw [show 2 * m + 2 = (y - x).val by omega, ZMod.natCast_zmod_val]
        ring
      by_cases hαβ : α = β
      · subst hαβ
        by_cases hm_u : m < uHalf
        · refine ⟨.inr (.inl (⟨m, hm_u⟩, 1, x, α, i, j)), ?_⟩
          have hmem := mem_edgeSet_fam1Walk_0
            ((2 * m + 2 : ℕ) : ZMod g) 0 1 2 ((m + 1 : ℕ) : ZMod a)
            ((uHalf + 1 + m : ℕ) : ZMod a) ((vHalf + 1 + m : ℕ) : ZMod b) x α i j
          have he_eq : s(vA x α i, vB (x + (2 * m + 2 : ℕ)) (α + 0) j) =
              s(vA x α i, vB y α j) := by rw [hx_add, add_zero]
          exact he_eq ▸ hmem
        · refine ⟨.inr (.inr (.inl (⟨m - uHalf, by omega⟩, 1, x, α, i, j))), ?_⟩
          have hm_sum : uHalf + (m - uHalf) = m := by omega
          have hmem := mem_edgeSet_fam2Walk_0
            ((2 * (uHalf + (m - uHalf)) + 2 : ℕ) : ZMod g) 0 1 0
            ((m - uHalf + 1 : ℕ) : ZMod b) ((vHalf + 1 + (uHalf + (m - uHalf)) : ℕ) : ZMod b)
            ((uHalf + 1 + (uHalf + (m - uHalf)) : ℕ) : ZMod a) x α i j
          have he_eq : s(vA x α i,
                vB (x + (2 * (uHalf + (m - uHalf)) + 2 : ℕ)) (α + 0) j) =
              s(vA x α i, vB y α j) := by rw [hm_sum, hx_add, add_zero]
          exact he_eq ▸ hmem
      · have hβα : α + 1 = β := by
          rcases zmod2_cases α with rfl | rfl <;> rcases zmod2_cases β with rfl | rfl
          · exact absurd rfl hαβ
          · decide
          · decide
          · exact absurd rfl hαβ
        refine ⟨.inr (.inr (.inr (⟨m, hm_lt⟩, 1, x, α, i, j))), ?_⟩
        have hmem := mem_edgeSet_fam2Walk_0
          ((2 * m + 2 : ℕ) : ZMod g) 1 1 3 (((mBound - uHalf) + m + 1 : ℕ) : ZMod b)
          ((vHalf + 1 + m : ℕ) : ZMod b) ((uHalf + 1 + m : ℕ) : ZMod a) x α i j
        have he_eq : s(vA x α i, vB (x + (2 * m + 2 : ℕ)) (α + 1) j) =
            s(vA x α i, vB y β j) := by rw [hx_add, hβα]
        exact he_eq ▸ hmem

private lemma evenCaseA2_cover_AC {g a b uHalf vHalf mBound : ℕ} [NeZero a]
    (ha_eq : a = uHalf + mBound + 1) (hu_le : uHalf ≤ mBound)
    (x : ZMod g) (α : ZMod 2) (r : ZMod 4) (i : ZMod a) (z : ZMod a) (k : ZMod b) :
    ∃ ι : A2Idx g a b uHalf mBound,
      s(vA x α i, vC r z k) ∈ (a2Walk uHalf vHalf mBound ι).edgeSet := by
  have hdz_lt : (z - i).val < a := ZMod.val_lt (z - i)
  by_cases hdz0 : (z - i).val = 0
  · have hzi : z = i := sub_eq_zero.mp
      (by rw [← ZMod.natCast_zmod_val (z - i), hdz0, Nat.cast_zero])
    rw [hzi]
    obtain ⟨t, ht⟩ := baseWalk_cover_AC x α r i k
    exact ⟨.inl (x, i, k, t), ht⟩
  · obtain ⟨rA, hrA⟩ : ∃ rA : ZMod 4, r = rA + 2 * (α.val : ZMod 4) :=
      ⟨r - 2 * (α.val : ZMod 4), by ring⟩
    rw [hrA]
    by_cases hdz_u : (z - i).val ≤ uHalf
    · have hq : (z - i).val - 1 < uHalf := by omega
      have hzi : i + (((z - i).val - 1 + 1 : ℕ) : ZMod a) = z := by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hdz0), ZMod.natCast_zmod_val]
        ring
      rcases zmod4_cases rA with rfl | rfl | rfl | rfl
      · refine ⟨.inr (.inl (⟨(z - i).val - 1, hq⟩, 0, x, α, i, k)), ?_⟩
        have hmem := mem_edgeSet_fam1Walk_1
          ((2 * ((z - i).val - 1) + 1 : ℕ) : ZMod g) 0 0 0
          (((z - i).val - 1 + 1 : ℕ) : ZMod a) ((uHalf + 1 + ((z - i).val - 1) : ℕ) : ZMod a)
          ((vHalf + 1 + ((z - i).val - 1) : ℕ) : ZMod b) x α i k
        have he_eq : s(vA x α i, vC (0 + 2 * α.val) (i + ((z - i).val - 1 + 1 : ℕ)) k) =
            s(vA x α i, vC (0 + 2 * α.val) z k) := by rw [hzi]
        exact he_eq ▸ hmem
      · refine ⟨.inr (.inl (⟨(z - i).val - 1, hq⟩, 1, x, α, i, k)), ?_⟩
        have hmem := mem_edgeSet_fam1Walk_1
          ((2 * ((z - i).val - 1) + 2 : ℕ) : ZMod g) 0 1 2
          (((z - i).val - 1 + 1 : ℕ) : ZMod a) ((uHalf + 1 + ((z - i).val - 1) : ℕ) : ZMod a)
          ((vHalf + 1 + ((z - i).val - 1) : ℕ) : ZMod b) x α i k
        have he_eq : s(vA x α i, vC (1 + 2 * α.val) (i + ((z - i).val - 1 + 1 : ℕ)) k) =
            s(vA x α i, vC (1 + 2 * α.val) z k) := by rw [hzi]
        exact he_eq ▸ hmem
      · refine ⟨.inr (.inl (⟨(z - i).val - 1, hq⟩, 0, x, α + 1, i, k)), ?_⟩
        have hmem := mem_edgeSet_fam1Walk_2
          ((2 * ((z - i).val - 1) + 1 : ℕ) : ZMod g) 0 0 0
          (((z - i).val - 1 + 1 : ℕ) : ZMod a) ((uHalf + 1 + ((z - i).val - 1) : ℕ) : ZMod a)
          ((vHalf + 1 + ((z - i).val - 1) : ℕ) : ZMod b) x (α + 1) i k
        have he_eq : s(vA x (α + 1 + 1) i,
              vC (0 + 2 * (α + 1).val) (i + ((z - i).val - 1 + 1 : ℕ)) k) =
            s(vA x α i, vC (2 + 2 * α.val) z k) := by
          rw [zmod2_add_one_add_one, zmod4_zero_add_two_val, hzi]
        exact he_eq ▸ hmem
      · refine ⟨.inr (.inl (⟨(z - i).val - 1, hq⟩, 1, x, α + 1, i, k)), ?_⟩
        have hmem := mem_edgeSet_fam1Walk_2
          ((2 * ((z - i).val - 1) + 2 : ℕ) : ZMod g) 0 1 2
          (((z - i).val - 1 + 1 : ℕ) : ZMod a) ((uHalf + 1 + ((z - i).val - 1) : ℕ) : ZMod a)
          ((vHalf + 1 + ((z - i).val - 1) : ℕ) : ZMod b) x (α + 1) i k
        have he_eq : s(vA x (α + 1 + 1) i,
              vC (1 + 2 * (α + 1).val) (i + ((z - i).val - 1 + 1 : ℕ)) k) =
            s(vA x α i, vC (3 + 2 * α.val) z k) := by
          rw [zmod2_add_one_add_one, zmod4_one_add_two_val, hzi]
        exact he_eq ▸ hmem
    · let m : ℕ := (z - i).val - uHalf - 1
      have hm_lt : m < mBound := by omega
      have hzi : i + ((uHalf + 1 + m : ℕ) : ZMod a) = z := by
        rw [show uHalf + 1 + m = (z - i).val by omega, ZMod.natCast_zmod_val]
        ring
      rcases zmod4_cases rA with rfl | rfl | rfl | rfl
      · by_cases hm_u : m < uHalf
        · let k4 : ZMod b := ((vHalf + 1 + m : ℕ) : ZMod b)
          refine ⟨.inr (.inl (⟨m, hm_u⟩, 0, x, α + 1, i, k - k4)), ?_⟩
          have hmem := mem_edgeSet_fam1Walk_3
            ((2 * m + 1 : ℕ) : ZMod g) 0 0 0 ((m + 1 : ℕ) : ZMod a)
            ((uHalf + 1 + m : ℕ) : ZMod a) k4 x (α + 1) i (k - k4)
          have he_eq : s(vA x (α + 1 + 1) i,
                vC (0 + 2 * (α + 1 + 1).val) (i + (uHalf + 1 + m : ℕ)) (k - k4 + k4)) =
              s(vA x α i, vC (0 + 2 * α.val) z k) := by
            rw [zmod2_add_one_add_one, hzi, sub_add_cancel]
          exact he_eq ▸ hmem
        · let idx : Fin (mBound - uHalf) := ⟨m - uHalf, by omega⟩
          let k3 : ZMod b := ((vHalf + 1 + (uHalf + idx.1) : ℕ) : ZMod b)
          refine ⟨.inr (.inr (.inl (idx, 0, x, α, i, k - k3))), ?_⟩
          have hm_sum : uHalf + idx.1 = m := by dsimp [idx]; omega
          have hmem := mem_edgeSet_fam2Walk_4
            ((2 * (uHalf + idx.1) + 1 : ℕ) : ZMod g) 0 0 2
            ((idx.1 + 1 : ℕ) : ZMod b) k3 ((uHalf + 1 + (uHalf + idx.1) : ℕ) : ZMod a)
            x α i (k - k3)
          have he_eq : s(vA x α i,
                vC (2 + 2 * (α + 0 + 1).val) (i + (uHalf + 1 + (uHalf + idx.1) : ℕ))
                  (k - k3 + k3)) =
              s(vA x α i, vC (0 + 2 * α.val) z k) := by
            rw [hm_sum, add_zero, zmod4_two_add_two_val, hzi, sub_add_cancel, zero_add]
          exact he_eq ▸ hmem
      · let k3 : ZMod b := ((vHalf + 1 + m : ℕ) : ZMod b)
        refine ⟨.inr (.inr (.inr (⟨m, hm_lt⟩, 0, x, α, i, k - k3))), ?_⟩
        have hmem := mem_edgeSet_fam2Walk_4
          ((2 * m + 1 : ℕ) : ZMod g) 1 0 1 (((mBound - uHalf) + m + 1 : ℕ) : ZMod b)
          k3 ((uHalf + 1 + m : ℕ) : ZMod a) x α i (k - k3)
        have he_eq : s(vA x α i,
              vC (1 + 2 * (α + 1 + 1).val) (i + (uHalf + 1 + m : ℕ)) (k - k3 + k3)) =
            s(vA x α i, vC (1 + 2 * α.val) z k) := by
          rw [zmod2_add_one_add_one, hzi, sub_add_cancel]
        exact he_eq ▸ hmem
      · by_cases hm_u : m < uHalf
        · let k4 : ZMod b := ((vHalf + 1 + m : ℕ) : ZMod b)
          refine ⟨.inr (.inl (⟨m, hm_u⟩, 1, x, α + 1, i, k - k4)), ?_⟩
          have hmem := mem_edgeSet_fam1Walk_3
            ((2 * m + 2 : ℕ) : ZMod g) 0 1 2 ((m + 1 : ℕ) : ZMod a)
            ((uHalf + 1 + m : ℕ) : ZMod a) k4 x (α + 1) i (k - k4)
          have he_eq : s(vA x (α + 1 + 1) i,
                vC (2 + 2 * (α + 1 + 1).val) (i + (uHalf + 1 + m : ℕ)) (k - k4 + k4)) =
              s(vA x α i, vC (2 + 2 * α.val) z k) := by
            rw [zmod2_add_one_add_one, hzi, sub_add_cancel]
          exact he_eq ▸ hmem
        · let idx : Fin (mBound - uHalf) := ⟨m - uHalf, by omega⟩
          let k3 : ZMod b := ((vHalf + 1 + (uHalf + idx.1) : ℕ) : ZMod b)
          refine ⟨.inr (.inr (.inl (idx, 1, x, α, i, k - k3))), ?_⟩
          have hm_sum : uHalf + idx.1 = m := by dsimp [idx]; omega
          have hmem := mem_edgeSet_fam2Walk_4
            ((2 * (uHalf + idx.1) + 2 : ℕ) : ZMod g) 0 1 0
            ((idx.1 + 1 : ℕ) : ZMod b) k3 ((uHalf + 1 + (uHalf + idx.1) : ℕ) : ZMod a)
            x α i (k - k3)
          have he_eq : s(vA x α i,
                vC (0 + 2 * (α + 0 + 1).val) (i + (uHalf + 1 + (uHalf + idx.1) : ℕ))
                  (k - k3 + k3)) =
              s(vA x α i, vC (2 + 2 * α.val) z k) := by
            rw [hm_sum, add_zero, zmod4_zero_add_two_val, hzi, sub_add_cancel]
          exact he_eq ▸ hmem
      · let k3 : ZMod b := ((vHalf + 1 + m : ℕ) : ZMod b)
        refine ⟨.inr (.inr (.inr (⟨m, hm_lt⟩, 1, x, α, i, k - k3))), ?_⟩
        have hmem := mem_edgeSet_fam2Walk_4
          ((2 * m + 2 : ℕ) : ZMod g) 1 1 3 (((mBound - uHalf) + m + 1 : ℕ) : ZMod b)
          k3 ((uHalf + 1 + m : ℕ) : ZMod a) x α i (k - k3)
        have he_eq : s(vA x α i,
              vC (3 + 2 * (α + 1 + 1).val) (i + (uHalf + 1 + m : ℕ)) (k - k3 + k3)) =
            s(vA x α i, vC (3 + 2 * α.val) z k) := by
          rw [zmod2_add_one_add_one, hzi, sub_add_cancel]
        exact he_eq ▸ hmem

private lemma evenCaseA2_cover_BC_tail {g a b uHalf vHalf mBound : ℕ} [NeZero b]
    (hb_eq : b = vHalf + mBound + 1) (hu_le : uHalf ≤ mBound)
    (y : ZMod g) (β : ZMod 2) (rB : ZMod 4) (z : ZMod a) (j k : ZMod b)
    (hk_gt : vHalf < (k - j).val) :
    ∃ ι : A2Idx g a b uHalf mBound,
      s(vB y β j, vC (rB + 2 * (β.val : ZMod 4)) z k) ∈
        (a2Walk uHalf vHalf mBound ι).edgeSet := by
  have hdk_lt : (k - j).val < b := ZMod.val_lt (k - j)
  let m : ℕ := (k - j).val - vHalf - 1
  have hm_lt : m < mBound := by omega
  have hkj : j + ((vHalf + 1 + m : ℕ) : ZMod b) = k := by
    rw [show vHalf + 1 + m = (k - j).val by omega, ZMod.natCast_zmod_val]
    ring
  rcases zmod4_cases rB with rfl | rfl | rfl | rfl
  · by_cases hm_u : m < uHalf
    · let dx : ZMod g := ((2 * m + 2 : ℕ) : ZMod g)
      let z3 : ZMod a := ((uHalf + 1 + m : ℕ) : ZMod a)
      refine ⟨.inr (.inl (⟨m, hm_u⟩, 1, y - dx, β, z - z3, j)), ?_⟩
      have hmem := mem_edgeSet_fam1Walk_4 dx 0 1 2 ((m + 1 : ℕ) : ZMod a) z3
        ((vHalf + 1 + m : ℕ) : ZMod b) (y - dx) β (z - z3) j
      have he_eq : s(vB (y - dx + dx) (β + 0) j,
            vC (2 + 2 * (β + 1).val) (z - z3 + z3) (j + (vHalf + 1 + m : ℕ))) =
          s(vB y β j, vC (0 + 2 * β.val) z k) := by
        rw [sub_add_cancel, add_zero, zmod4_two_add_two_val, sub_add_cancel, hkj, zero_add]
      exact he_eq ▸ hmem
    · let idx : Fin (mBound - uHalf) := ⟨m - uHalf, by omega⟩
      let mNat : ℕ := uHalf + idx.1
      let dx : ZMod g := ((2 * mNat + 2 : ℕ) : ZMod g)
      let z4 : ZMod a := ((uHalf + 1 + mNat : ℕ) : ZMod a)
      refine ⟨.inr (.inr (.inl (idx, 1, y - dx, β + 1, z - z4, j))), ?_⟩
      have hm_sum : mNat = m := by dsimp [mNat, idx]; omega
      have hmem := mem_edgeSet_fam2Walk_3 dx 0 1 0 ((idx.1 + 1 : ℕ) : ZMod b)
        ((vHalf + 1 + mNat : ℕ) : ZMod b) z4 (y - dx) (β + 1) (z - z4) j
      have he_eq : s(vB (y - dx + dx) (β + 1 + 0 + 1) j,
            vC (0 + 2 * (β + 1 + 0 + 1).val) (z - z4 + z4) (j + (vHalf + 1 + mNat : ℕ))) =
          s(vB y β j, vC (0 + 2 * β.val) z k) := by
        rw [add_zero, zmod2_add_one_add_one, sub_add_cancel, sub_add_cancel, hm_sum, hkj]
      exact he_eq ▸ hmem
  · let mFin : Fin mBound := ⟨m, hm_lt⟩
    let dx : ZMod g := ((2 * m + 1 : ℕ) : ZMod g)
    let z4 : ZMod a := ((uHalf + 1 + m : ℕ) : ZMod a)
    refine ⟨.inr (.inr (.inr (mFin, 0, y - dx, β, z - z4, j))), ?_⟩
    have hmem := mem_edgeSet_fam2Walk_3 dx 1 0 1
      (((mBound - uHalf) + m + 1 : ℕ) : ZMod b) ((vHalf + 1 + m : ℕ) : ZMod b) z4
      (y - dx) β (z - z4) j
    have he_eq : s(vB (y - dx + dx) (β + 1 + 1) j,
          vC (1 + 2 * (β + 1 + 1).val) (z - z4 + z4) (j + (vHalf + 1 + m : ℕ))) =
        s(vB y β j, vC (1 + 2 * β.val) z k) := by
      rw [sub_add_cancel, zmod2_add_one_add_one, sub_add_cancel, hkj]
    exact he_eq ▸ hmem
  · by_cases hm_u : m < uHalf
    · let dx : ZMod g := ((2 * m + 1 : ℕ) : ZMod g)
      let z3 : ZMod a := ((uHalf + 1 + m : ℕ) : ZMod a)
      refine ⟨.inr (.inl (⟨m, hm_u⟩, 0, y - dx, β, z - z3, j)), ?_⟩
      have hmem := mem_edgeSet_fam1Walk_4 dx 0 0 0 ((m + 1 : ℕ) : ZMod a) z3
        ((vHalf + 1 + m : ℕ) : ZMod b) (y - dx) β (z - z3) j
      have he_eq : s(vB (y - dx + dx) (β + 0) j,
            vC (0 + 2 * (β + 1).val) (z - z3 + z3) (j + (vHalf + 1 + m : ℕ))) =
          s(vB y β j, vC (2 + 2 * β.val) z k) := by
        rw [sub_add_cancel, add_zero, zmod4_zero_add_two_val, sub_add_cancel, hkj]
      exact he_eq ▸ hmem
    · let idx : Fin (mBound - uHalf) := ⟨m - uHalf, by omega⟩
      let mNat : ℕ := uHalf + idx.1
      let dx : ZMod g := ((2 * mNat + 1 : ℕ) : ZMod g)
      let z4 : ZMod a := ((uHalf + 1 + mNat : ℕ) : ZMod a)
      refine ⟨.inr (.inr (.inl (idx, 0, y - dx, β + 1, z - z4, j))), ?_⟩
      have hm_sum : mNat = m := by dsimp [mNat, idx]; omega
      have hmem := mem_edgeSet_fam2Walk_3 dx 0 0 2 ((idx.1 + 1 : ℕ) : ZMod b)
        ((vHalf + 1 + mNat : ℕ) : ZMod b) z4 (y - dx) (β + 1) (z - z4) j
      have he_eq : s(vB (y - dx + dx) (β + 1 + 0 + 1) j,
            vC (2 + 2 * (β + 1 + 0 + 1).val) (z - z4 + z4) (j + (vHalf + 1 + mNat : ℕ))) =
          s(vB y β j, vC (2 + 2 * β.val) z k) := by
        rw [add_zero, zmod2_add_one_add_one, sub_add_cancel, sub_add_cancel, hm_sum, hkj]
      exact he_eq ▸ hmem
  · let mFin : Fin mBound := ⟨m, hm_lt⟩
    let dx : ZMod g := ((2 * m + 2 : ℕ) : ZMod g)
    let z4 : ZMod a := ((uHalf + 1 + m : ℕ) : ZMod a)
    refine ⟨.inr (.inr (.inr (mFin, 1, y - dx, β, z - z4, j))), ?_⟩
    have hmem := mem_edgeSet_fam2Walk_3 dx 1 1 3
      (((mBound - uHalf) + m + 1 : ℕ) : ZMod b) ((vHalf + 1 + m : ℕ) : ZMod b) z4
      (y - dx) β (z - z4) j
    have he_eq : s(vB (y - dx + dx) (β + 1 + 1) j,
          vC (3 + 2 * (β + 1 + 1).val) (z - z4 + z4) (j + (vHalf + 1 + m : ℕ))) =
        s(vB y β j, vC (3 + 2 * β.val) z k) := by
      rw [sub_add_cancel, zmod2_add_one_add_one, sub_add_cancel, hkj]
    exact he_eq ▸ hmem

private lemma evenCaseA2_cover_BC {g a b uHalf vHalf mBound : ℕ} [NeZero b]
    (hb_eq : b = vHalf + mBound + 1) (hu_le : uHalf ≤ mBound)
    (huv : uHalf + vHalf = 2 * mBound)
    (y : ZMod g) (β : ZMod 2) (r : ZMod 4) (z : ZMod a) (j k : ZMod b) :
    ∃ ι : A2Idx g a b uHalf mBound,
      s(vB y β j, vC r z k) ∈ (a2Walk uHalf vHalf mBound ι).edgeSet := by
  have hdk_lt : (k - j).val < b := ZMod.val_lt (k - j)
  by_cases hdk0 : (k - j).val = 0
  · have hkj : k = j := sub_eq_zero.mp
      (by rw [← ZMod.natCast_zmod_val (k - j), hdk0, Nat.cast_zero])
    rw [hkj]
    obtain ⟨t, ht⟩ := baseWalk_cover_BC y β r z j
    exact ⟨.inl (y, z, j, t), ht⟩
  · obtain ⟨rB, hrB⟩ : ∃ rB : ZMod 4, r = rB + 2 * (β.val : ZMod 4) :=
      ⟨r - 2 * (β.val : ZMod 4), by ring⟩
    rw [hrB]
    by_cases hdk_m : (k - j).val ≤ mBound - uHalf
    · let idx : Fin (mBound - uHalf) := ⟨(k - j).val - 1, by omega⟩
      have hkj : j + ((idx.1 + 1 : ℕ) : ZMod b) = k := by
        dsimp only [idx]
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hdk0), ZMod.natCast_zmod_val]
        ring
      let mNat : ℕ := uHalf + idx.1
      rcases zmod4_cases rB with rfl | rfl | rfl | rfl
      · let dx : ZMod g := ((2 * mNat + 1 : ℕ) : ZMod g)
        refine ⟨.inr (.inr (.inl (idx, 0, y - dx, β, z, j))), ?_⟩
        have hmem := mem_edgeSet_fam2Walk_1 dx 0 0 2 ((idx.1 + 1 : ℕ) : ZMod b)
          ((vHalf + 1 + mNat : ℕ) : ZMod b) ((uHalf + 1 + mNat : ℕ) : ZMod a)
          (y - dx) β z j
        have he_eq : s(vB (y - dx + dx) (β + 0) j,
              vC (0 + 2 * (β + 0).val) z (j + (idx.1 + 1 : ℕ))) =
            s(vB y β j, vC (0 + 2 * β.val) z k) := by
          rw [sub_add_cancel, add_zero, hkj]
        exact he_eq ▸ hmem
      · let dx : ZMod g := ((2 * mNat + 2 : ℕ) : ZMod g)
        refine ⟨.inr (.inr (.inl (idx, 1, y - dx, β, z, j))), ?_⟩
        have hmem := mem_edgeSet_fam2Walk_1 dx 0 1 0 ((idx.1 + 1 : ℕ) : ZMod b)
          ((vHalf + 1 + mNat : ℕ) : ZMod b) ((uHalf + 1 + mNat : ℕ) : ZMod a)
          (y - dx) β z j
        have he_eq : s(vB (y - dx + dx) (β + 0) j,
              vC (1 + 2 * (β + 0).val) z (j + (idx.1 + 1 : ℕ))) =
            s(vB y β j, vC (1 + 2 * β.val) z k) := by
          rw [sub_add_cancel, add_zero, hkj]
        exact he_eq ▸ hmem
      · let dx : ZMod g := ((2 * mNat + 1 : ℕ) : ZMod g)
        refine ⟨.inr (.inr (.inl (idx, 0, y - dx, β + 1, z, j))), ?_⟩
        have hmem := mem_edgeSet_fam2Walk_2 dx 0 0 2 ((idx.1 + 1 : ℕ) : ZMod b)
          ((vHalf + 1 + mNat : ℕ) : ZMod b) ((uHalf + 1 + mNat : ℕ) : ZMod a)
          (y - dx) (β + 1) z j
        have he_eq : s(vB (y - dx + dx) (β + 1 + 0 + 1) j,
              vC (0 + 2 * (β + 1 + 0).val) z (j + (idx.1 + 1 : ℕ))) =
            s(vB y β j, vC (2 + 2 * β.val) z k) := by
          rw [add_zero, sub_add_cancel, zmod2_add_one_add_one, zmod4_zero_add_two_val, hkj]
        exact he_eq ▸ hmem
      · let dx : ZMod g := ((2 * mNat + 2 : ℕ) : ZMod g)
        refine ⟨.inr (.inr (.inl (idx, 1, y - dx, β + 1, z, j))), ?_⟩
        have hmem := mem_edgeSet_fam2Walk_2 dx 0 1 0 ((idx.1 + 1 : ℕ) : ZMod b)
          ((vHalf + 1 + mNat : ℕ) : ZMod b) ((uHalf + 1 + mNat : ℕ) : ZMod a)
          (y - dx) (β + 1) z j
        have he_eq : s(vB (y - dx + dx) (β + 1 + 0 + 1) j,
              vC (1 + 2 * (β + 1 + 0).val) z (j + (idx.1 + 1 : ℕ))) =
            s(vB y β j, vC (3 + 2 * β.val) z k) := by
          rw [add_zero, sub_add_cancel, zmod2_add_one_add_one, zmod4_one_add_two_val, hkj]
        exact he_eq ▸ hmem
    · by_cases hdk_v : (k - j).val ≤ vHalf
      · let m : Fin mBound := ⟨(k - j).val - (mBound - uHalf) - 1, by omega⟩
        have hkj : j + (((mBound - uHalf) + m.1 + 1 : ℕ) : ZMod b) = k := by
          dsimp only [m]
          rw [show (mBound - uHalf) + ((k - j).val - (mBound - uHalf) - 1) + 1 =
              (k - j).val by omega, ZMod.natCast_zmod_val]
          ring
        rcases zmod4_cases rB with rfl | rfl | rfl | rfl
        · let dx : ZMod g := ((2 * m.1 + 1 : ℕ) : ZMod g)
          refine ⟨.inr (.inr (.inr (m, 0, y - dx, β + 1, z, j))), ?_⟩
          have hmem := mem_edgeSet_fam2Walk_1 dx 1 0 1
            (((mBound - uHalf) + m.1 + 1 : ℕ) : ZMod b) ((vHalf + 1 + m.1 : ℕ) : ZMod b)
            ((uHalf + 1 + m.1 : ℕ) : ZMod a) (y - dx) (β + 1) z j
          have he_eq : s(vB (y - dx + dx) (β + 1 + 1) j,
                vC (0 + 2 * (β + 1 + 1).val) z (j + ((mBound - uHalf) + m.1 + 1 : ℕ))) =
              s(vB y β j, vC (0 + 2 * β.val) z k) := by
            rw [sub_add_cancel, zmod2_add_one_add_one, hkj]
          exact he_eq ▸ hmem
        · let dx : ZMod g := ((2 * m.1 + 2 : ℕ) : ZMod g)
          refine ⟨.inr (.inr (.inr (m, 1, y - dx, β + 1, z, j))), ?_⟩
          have hmem := mem_edgeSet_fam2Walk_1 dx 1 1 3
            (((mBound - uHalf) + m.1 + 1 : ℕ) : ZMod b) ((vHalf + 1 + m.1 : ℕ) : ZMod b)
            ((uHalf + 1 + m.1 : ℕ) : ZMod a) (y - dx) (β + 1) z j
          have he_eq : s(vB (y - dx + dx) (β + 1 + 1) j,
                vC (1 + 2 * (β + 1 + 1).val) z (j + ((mBound - uHalf) + m.1 + 1 : ℕ))) =
              s(vB y β j, vC (1 + 2 * β.val) z k) := by
            rw [sub_add_cancel, zmod2_add_one_add_one, hkj]
          exact he_eq ▸ hmem
        · let dx : ZMod g := ((2 * m.1 + 1 : ℕ) : ZMod g)
          refine ⟨.inr (.inr (.inr (m, 0, y - dx, β, z, j))), ?_⟩
          have hmem := mem_edgeSet_fam2Walk_2 dx 1 0 1
            (((mBound - uHalf) + m.1 + 1 : ℕ) : ZMod b) ((vHalf + 1 + m.1 : ℕ) : ZMod b)
            ((uHalf + 1 + m.1 : ℕ) : ZMod a) (y - dx) β z j
          have he_eq : s(vB (y - dx + dx) (β + 1 + 1) j,
                vC (0 + 2 * (β + 1).val) z (j + ((mBound - uHalf) + m.1 + 1 : ℕ))) =
              s(vB y β j, vC (2 + 2 * β.val) z k) := by
            rw [sub_add_cancel, zmod2_add_one_add_one, zmod4_zero_add_two_val, hkj]
          exact he_eq ▸ hmem
        · let dx : ZMod g := ((2 * m.1 + 2 : ℕ) : ZMod g)
          refine ⟨.inr (.inr (.inr (m, 1, y - dx, β, z, j))), ?_⟩
          have hmem := mem_edgeSet_fam2Walk_2 dx 1 1 3
            (((mBound - uHalf) + m.1 + 1 : ℕ) : ZMod b) ((vHalf + 1 + m.1 : ℕ) : ZMod b)
            ((uHalf + 1 + m.1 : ℕ) : ZMod a) (y - dx) β z j
          have he_eq : s(vB (y - dx + dx) (β + 1 + 1) j,
                vC (1 + 2 * (β + 1).val) z (j + ((mBound - uHalf) + m.1 + 1 : ℕ))) =
              s(vB y β j, vC (3 + 2 * β.val) z k) := by
            rw [sub_add_cancel, zmod2_add_one_add_one, zmod4_one_add_two_val, hkj]
          exact he_eq ▸ hmem
      · exact evenCaseA2_cover_BC_tail hb_eq hu_le y β rB z j k (by omega)

end Construction

/-- For odd positive integers `g, a, b` satisfying `a + b = 2 * g`, `a ≤ b`, and `g < 2 * a`,
the complete tripartite graph `K_{2 * g * a, 2 * g * b, 4 * a * b}` admits a $5$-cycle
decomposition. -/
theorem evenCaseA2_hasFiveCycleDecomposition {g a b : ℕ} (hg : Odd g) (ha : Odd a)
    (hb : Odd b) (hg0 : 0 < g) (ha0 : 0 < a) (hab : a + b = 2 * g) (hle : a ≤ b)
    (hgt : g < 2 * a) :
    HasFiveCycleDecomposition (completeTripartiteGraph (2 * g * a) (2 * g * b) (4 * a * b)) := by
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hle
  have : NeZero g := ⟨Nat.ne_of_gt hg0⟩
  have : NeZero a := ⟨Nat.ne_of_gt ha0⟩
  have : NeZero b := ⟨Nat.ne_of_gt hb0⟩
  let mBound := (g - 1) / 2
  let uHalf := (2 * a - g - 1) / 2
  let vHalf := (2 * b - g - 1) / 2
  obtain ⟨mg, hmg⟩ := hg
  obtain ⟨ma, hma⟩ := ha
  obtain ⟨mb, hmb⟩ := hb
  have hg_eq : g = 2 * mBound + 1 := by omega
  have ha_eq : a = uHalf + mBound + 1 := by omega
  have hb_eq : b = vHalf + mBound + 1 := by omega
  have hu_le : uHalf ≤ mBound := by omega
  have huv : uHalf + vHalf = 2 * mBound := by omega
  have h0 : Fintype.card (A2Part g a b 0) = 2 * g * a := by
    change Fintype.card (ZMod g × ZMod 2 × ZMod a) = 2 * g * a
    simp only [Fintype.card_prod, ZMod.card]; ring
  have h1 : Fintype.card (A2Part g a b 1) = 2 * g * b := by
    change Fintype.card (ZMod g × ZMod 2 × ZMod b) = 2 * g * b
    simp only [Fintype.card_prod, ZMod.card]; ring
  have h2 : Fintype.card (A2Part g a b 2) = 4 * a * b := by
    change Fintype.card (ZMod 4 × ZMod a × ZMod b) = 4 * a * b
    simp only [Fintype.card_prod, ZMod.card]; ring
  let iso :
      completeTripartiteGraph (2 * g * a) (2 * g * b) (4 * a * b) ≃g A2Graph g a b :=
    completeTripartiteGraphIsoCompleteMultipartite h0 h1 h2
  have hG : HasFiveCycleDecomposition (A2Graph g a b) := by
    classical
    refine hasFiveCycleDecomposition_of_cover_and_card a2Start (a2Walk uHalf vHalf mBound)
      (a2Walk_isCycle hb_eq hu_le huv) ?_ ?_
    · intro e he
      rcases e with ⟨⟨s₁, p₁⟩, ⟨s₂, p₂⟩⟩
      rcases fin3_cases s₁ with rfl | rfl | rfl <;> rcases fin3_cases s₂ with rfl | rfl | rfl
      · exact absurd rfl (he : (0 : Fin 3) ≠ 0)
      · exact evenCaseA2_cover_AB hg_eq hu_le p₁.1 p₂.1 p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2
      · exact evenCaseA2_cover_AC ha_eq hu_le p₁.1 p₁.2.1 p₂.1 p₁.2.2 p₂.2.1 p₂.2.2
      · change ∃ ι, s((⟨1, p₁⟩ : Σ s : Fin 3, A2Part g a b s), ⟨0, p₂⟩) ∈
            (a2Walk uHalf vHalf mBound ι).edgeSet
        rw [Sym2.eq_swap]
        exact evenCaseA2_cover_AB hg_eq hu_le p₂.1 p₁.1 p₂.2.1 p₁.2.1 p₂.2.2 p₁.2.2
      · exact absurd rfl (he : (1 : Fin 3) ≠ 1)
      · exact evenCaseA2_cover_BC hb_eq hu_le huv p₁.1 p₁.2.1 p₂.1 p₂.2.1 p₁.2.2 p₂.2.2
      · change ∃ ι, s((⟨2, p₁⟩ : Σ s : Fin 3, A2Part g a b s), ⟨0, p₂⟩) ∈
            (a2Walk uHalf vHalf mBound ι).edgeSet
        rw [Sym2.eq_swap]
        exact evenCaseA2_cover_AC ha_eq hu_le p₂.1 p₂.2.1 p₁.1 p₂.2.2 p₁.2.1 p₁.2.2
      · change ∃ ι, s((⟨2, p₁⟩ : Σ s : Fin 3, A2Part g a b s), ⟨1, p₂⟩) ∈
            (a2Walk uHalf vHalf mBound ι).edgeSet
        rw [Sym2.eq_swap]
        exact evenCaseA2_cover_BC hb_eq hu_le huv p₂.1 p₂.2.1 p₁.1 p₁.2.1 p₂.2.2 p₁.2.2
      · exact absurd rfl (he : (2 : Fin 3) ≠ 2)
    · rw [card_edgeFinset_eq_of_iso iso, card_edgeFinset_completeTripartiteGraph]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      have h_mul_add : uHalf + (mBound - uHalf) = mBound := by omega
      calc (2 * g * a) * (2 * g * b) + (2 * g * a) * (4 * a * b) +
            (2 * g * b) * (4 * a * b)
          = 4 * g * a * b * (g + 2 * (a + b)) := by ring
        _ = 4 * g * a * b * (g + 2 * (2 * g)) := by rw [hab]
        _ = 5 * (4 * g * a * b * (1 + 2 * mBound)) := by rw [hg_eq]; ring
        _ = 5 * (4 * g * a * b * (1 + (uHalf + (mBound - uHalf)) + mBound)) := by
            rw [h_mul_add]; ring
        _ = 5 * (g * (a * (b * 4)) +
              (uHalf * (2 * (g * (2 * (a * b)))) +
                ((mBound - uHalf) * (2 * (g * (2 * (a * b)))) +
                  mBound * (2 * (g * (2 * (a * b))))))) := by ring
  exact (hasFiveCycleDecomposition_iff_of_iso iso).mpr hG

end Papers.arxiv_2608_17227
