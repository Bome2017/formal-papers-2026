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
# Even-Boundary Odd-Sum Case: Cyclic 5-Cycle Decomposition of `K_{2ga, 2gb, 8ab}`

This module constructs an explicit $5$-cycle decomposition of $K_{2 g a, 2 g b, 8 a b}$ for
positive integers $a < b \le 3 a$ whose sum $g = a + b$ is odd.

## Main declarations

* `Papers.arxiv_2608_17227.evenCaseOddSum_hasFiveCycleDecomposition`: unconditional existence
  of a $5$-cycle decomposition of `completeTripartiteGraph (2 * g * a) (2 * g * b) (8 * a * b)`
  when `0 < a`, `a < b`, `b ≤ 3 * a`, `a + b = g`, and `Odd g`.

## Source correspondence

* Supports the fourth structural family of `evenBoundary_classification`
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

private lemma zmod2_add_one_ne (α : ZMod 2) : α ≠ α + 1 := by
  rcases zmod2_cases α with rfl | rfl <;> decide

private lemma zmod2_add_one_add_one (α : ZMod 2) : α + 1 + 1 = α := by
  rcases zmod2_cases α with rfl | rfl <;> decide

private lemma four_mul_val_add_one (α : ZMod 2) :
    (4 : ZMod 8) * ((α + 1).val : ZMod 8) = 4 * (α.val : ZMod 8) + 4 := by
  rcases zmod2_cases α with rfl | rfl <;> decide

private lemma four_mul_val_sub_one (β : ZMod 2) :
    (4 : ZMod 8) * ((β - 1).val : ZMod 8) = 4 * (β.val : ZMod 8) + 4 := by
  rcases zmod2_cases β with rfl | rfl <;> decide

private lemma zmod8_decomp (r : ZMod 8) :
    (((r.val % 4 + 4 * (r.val / 4) : ℕ) : ZMod 8)) = r := by
  rw [show r.val % 4 + 4 * (r.val / 4) = r.val by omega, ZMod.natCast_zmod_val]

private lemma zmod8_flip_bit {r0 hBit : ℕ} (hh : hBit < 2) :
    (((r0 + 4 * (1 - hBit) : ℕ) : ZMod 8)) + 4 = ((r0 + 4 * hBit : ℕ) : ZMod 8) := by
  have h8 : (4 : ZMod 8) + 4 = 0 := by decide
  rcases (show hBit = 0 ∨ hBit = 1 by omega) with rfl | rfl
  · simp only [Nat.sub_zero, mul_one, mul_zero, add_zero]
    push_cast
    rw [add_assoc, h8, add_zero]
  · simp only [Nat.sub_self, mul_zero, add_zero, mul_one]
    push_cast
    rfl

private lemma zmod8_base_mem {r0 hBit : ℕ} (hr0 : r0 < 2) (hh : hBit < 2) (α : ZMod 2) :
    let γ : ZMod 8 := ((r0 + 4 * hBit : ℕ) : ZMod 8) + 4 * (α.val : ZMod 8)
    γ = 0 ∨ γ = 1 ∨ γ = 4 ∨ γ = 5 := by
  dsimp only
  rcases (show r0 = 0 ∨ r0 = 1 by omega) with rfl | rfl <;>
    rcases (show hBit = 0 ∨ hBit = 1 by omega) with rfl | rfl <;>
    rcases zmod2_cases α with rfl | rfl <;> decide

private lemma zmod8_add_four_ne_of_lt {u v h : ℕ} (hu : u < 4) (hv : v < 4) (hh : h < 2)
    (hne : u ≠ v) : ((u : ZMod 8) + 4) ≠ ((v + 4 * h : ℕ) : ZMod 8) := by
  intro heq
  have hlhs : ((u : ZMod 8) + 4) = ((u + 4 : ℕ) : ZMod 8) := by push_cast; rfl
  rw [hlhs] at heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  omega

private lemma pair_ne_of_lt_four_mul {c m1 m2 h : ℕ}
    (hlt : m1 < m2) (hm2 : m2 < 4 * c) (hh : h < 2) :
    (((m1 % 4 : ℕ) : ZMod 8) + 4, ((m1 / 4 : ℕ) : ZMod c)) ≠
      (((m2 % 4 + 4 * h : ℕ) : ZMod 8), ((m2 / 4 : ℕ) : ZMod c)) := by
  intro heq
  rcases (Prod.mk.injEq _ _ _ _).mp heq with ⟨hr, hq⟩
  by_cases hdiv : m1 / 4 = m2 / 4
  · exact zmod8_add_four_ne_of_lt (by omega) (by omega) hh (by omega) hr
  · have hq_val := congrArg ZMod.val hq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hq_val
    exact hdiv hq_val

end Helpers

section Construction

private def OddSumPart (g a b : ℕ) : Fin 3 → Type
  | 0 => ZMod g × ZMod 2 × ZMod a
  | 1 => ZMod g × ZMod 2 × ZMod b
  | 2 => ZMod 8 × ZMod a × ZMod b

private instance instFintypeOddSumPart (g a b : ℕ) [NeZero g] [NeZero a] [NeZero b]
    (s : Fin 3) : Fintype (OddSumPart g a b s) :=
  match s with
  | 0 => inferInstanceAs (Fintype (ZMod g × ZMod 2 × ZMod a))
  | 1 => inferInstanceAs (Fintype (ZMod g × ZMod 2 × ZMod b))
  | 2 => inferInstanceAs (Fintype (ZMod 8 × ZMod a × ZMod b))

private instance instDecidableEqOddSumPart (g a b : ℕ) (s : Fin 3) :
    DecidableEq (OddSumPart g a b s) :=
  match s with
  | 0 => inferInstanceAs (DecidableEq (ZMod g × ZMod 2 × ZMod a))
  | 1 => inferInstanceAs (DecidableEq (ZMod g × ZMod 2 × ZMod b))
  | 2 => inferInstanceAs (DecidableEq (ZMod 8 × ZMod a × ZMod b))

private abbrev OddSumGraph (g a b : ℕ) : SimpleGraph (Σ s : Fin 3, OddSumPart g a b s) :=
  completeMultipartiteGraph (OddSumPart g a b)

private abbrev vA {g a b : ℕ} (x : ZMod g) (α : ZMod 2) (i : ZMod a) :
    Σ s : Fin 3, OddSumPart g a b s :=
  ⟨0, (x, α, i)⟩

private abbrev vB {g a b : ℕ} (y : ZMod g) (β : ZMod 2) (j : ZMod b) :
    Σ s : Fin 3, OddSumPart g a b s :=
  ⟨1, (y, β, j)⟩

private abbrev vC {g a b : ℕ} (γ : ZMod 8) (z : ZMod a) (k : ZMod b) :
    Σ s : Fin 3, OddSumPart g a b s :=
  ⟨2, (γ, z, k)⟩

private lemma sigma_mk_ne_of_ne_fst {α : Fin 3 → Type*} {s₁ s₂ : Fin 3} (h : s₁ ≠ s₂)
    (x : α s₁) (y : α s₂) : (⟨s₁, x⟩ : Σ s, α s) ≠ ⟨s₂, y⟩ :=
  fun heq ↦ h (congrArg Sigma.fst heq)

private lemma sigma_mk_ne_of_ne_snd {α : Fin 3 → Type*} {s : Fin 3} {x y : α s}
    (h : x ≠ y) : (⟨s, x⟩ : Σ s, α s) ≠ ⟨s, y⟩ :=
  fun heq ↦ h (eq_of_heq (Sigma.ext_iff.mp heq).2)

private lemma nodup_BACAC {g a b : ℕ} (p₀ : ZMod g × ZMod 2 × ZMod b)
    {a₁ a₂ : ZMod g × ZMod 2 × ZMod a} {c₁ c₂ : ZMod 8 × ZMod a × ZMod b}
    (ha : a₁ ≠ a₂) (hc : c₁ ≠ c₂) :
    [(⟨0, a₁⟩ : Σ s : Fin 3, OddSumPart g a b s), ⟨2, c₁⟩, ⟨0, a₂⟩, ⟨2, c₂⟩, ⟨1, p₀⟩].Nodup := by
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
    {b₁ b₂ : ZMod g × ZMod 2 × ZMod b} {c₁ c₂ : ZMod 8 × ZMod a × ZMod b}
    (hb : b₁ ≠ b₂) (hc : c₁ ≠ c₂) :
    [(⟨1, b₁⟩ : Σ s : Fin 3, OddSumPart g a b s), ⟨2, c₁⟩, ⟨1, b₂⟩, ⟨2, c₂⟩, ⟨0, p₀⟩].Nodup := by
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
    Fin 4 → Σ s : Fin 3, OddSumPart g a b s
  | 0 => vB x 0 j
  | 1 => vB x 1 j
  | 2 => vA x 0 i
  | 3 => vA x 1 i

private def baseWalk {g a b : ℕ} (x : ZMod g) (i : ZMod a) (j : ZMod b) :
    ∀ t : Fin 4, (OddSumGraph g a b).Walk (baseStart x i j t) (baseStart x i j t)
  | 0 => Walk.cons (v := vA x 0 i) (by simp)
      (Walk.cons (v := vC 0 i j) (by simp)
        (Walk.cons (v := vA x 1 i) (by simp)
          (Walk.cons (v := vC 1 i j) (by simp)
            (Walk.cons (v := vB x 0 j) (by simp) Walk.nil))))
  | 1 => Walk.cons (v := vA x 1 i) (by simp)
      (Walk.cons (v := vC 4 i j) (by simp)
        (Walk.cons (v := vA x 0 i) (by simp)
          (Walk.cons (v := vC 1 i j) (by simp)
            (Walk.cons (v := vB x 1 j) (by simp) Walk.nil))))
  | 2 => Walk.cons (v := vB x 1 j) (by simp)
      (Walk.cons (v := vC 0 i j) (by simp)
        (Walk.cons (v := vB x 0 j) (by simp)
          (Walk.cons (v := vC 5 i j) (by simp)
            (Walk.cons (v := vA x 0 i) (by simp) Walk.nil))))
  | 3 => Walk.cons (v := vB x 0 j) (by simp)
      (Walk.cons (v := vC 4 i j) (by simp)
        (Walk.cons (v := vB x 1 j) (by simp)
          (Walk.cons (v := vC 5 i j) (by simp)
            (Walk.cons (v := vA x 1 i) (by simp) Walk.nil))))

private lemma baseWalk_isCycle {g a b : ℕ} (x : ZMod g) (i : ZMod a) (j : ZMod b)
    (t : Fin 4) : (baseWalk x i j t).IsCycle ∧ (baseWalk x i j t).length = 5 := by
  have h01_2 : (0 : ZMod 2) ≠ 1 := by decide
  have h01_8 : (0 : ZMod 8) ≠ 1 := by decide
  have h41_8 : (4 : ZMod 8) ≠ 1 := by decide
  have h05_8 : (0 : ZMod 8) ≠ 5 := by decide
  have h45_8 : (4 : ZMod 8) ≠ 5 := by decide
  fin_cases t
  · exact fiveWalk_isCycle _ _ _ _ _
      (nodup_BACAC _ (by simp [h01_2]) (by simp [h01_8]))
  · exact fiveWalk_isCycle _ _ _ _ _
      (nodup_BACAC _ (by simp [h01_2.symm]) (by simp [h41_8]))
  · exact fiveWalk_isCycle _ _ _ _ _
      (nodup_ABCBC _ (by simp [h01_2.symm]) (by simp [h05_8]))
  · exact fiveWalk_isCycle _ _ _ _ _
      (nodup_ABCBC _ (by simp [h01_2]) (by simp [h45_8]))

private def fam1Walk {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (z12 z3 : ZMod a) (k4 : ZMod b)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    (OddSumGraph g a b).Walk (vB (x + dx) (α + dbeta) j) (vB (x + dx) (α + dbeta) j) :=
  Walk.cons (v := vA x α i) (by simp)
    (Walk.cons (v := vC (r1 + 4 * α.val) (i + z12) j) (by simp)
      (Walk.cons (v := vA x (α + 1) i) (by simp)
        (Walk.cons (v := vC (r3 + 4 * (α + 1).val) (i + z3) (j + k4)) (by simp)
          (Walk.cons (v := vB (x + dx) (α + dbeta) j) (by simp) Walk.nil))))

private lemma fam1Walk_isCycle {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (z12 z3 : ZMod a) (k4 : ZMod b)
    (hdiff : (r1 + 4, z12) ≠ (r3, z3))
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).IsCycle ∧
      (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).length = 5 := by
  refine fiveWalk_isCycle _ _ _ _ _ (nodup_BACAC _ ?_ ?_)
  · simp only [ne_eq, Prod.mk.injEq, true_and, and_true]
    exact zmod2_add_one_ne α
  · intro hc
    simp only [Prod.mk.injEq] at hc
    apply hdiff
    have hr : r1 + 4 = r3 := by
      have h1 := hc.1
      rw [four_mul_val_add_one] at h1
      have h8 : (4 : ZMod 8) + 4 = 0 := by decide
      calc r1 + 4 = (r1 + 4 * (α.val : ZMod 8)) - 4 * (α.val : ZMod 8) + 4 := by ring
        _ = (r3 + (4 * (α.val : ZMod 8) + 4)) - 4 * (α.val : ZMod 8) + 4 := by rw [h1]
        _ = r3 + ((4 : ZMod 8) + 4) := by ring
        _ = r3 := by rw [h8, add_zero]
    have hz : z12 = z3 := add_left_cancel hc.2.1
    exact Prod.ext hr hz

private def fam2Walk {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (k12 k3 : ZMod b) (z4 : ZMod a)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    (OddSumGraph g a b).Walk (vA x α i) (vA x α i) :=
  Walk.cons (v := vB (x + dx) (α + dbeta) j) (by simp)
    (Walk.cons (v := vC (r1 + 4 * (α + dbeta).val) i (j + k12)) (by simp)
      (Walk.cons (v := vB (x + dx) (α + dbeta + 1) j) (by simp)
        (Walk.cons (v := vC (r3 + 4 * (α + dbeta + 1).val) (i + z4) (j + k3)) (by simp)
          (Walk.cons (v := vA x α i) (by simp) Walk.nil))))

private lemma fam2Walk_isCycle {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (k12 k3 : ZMod b) (z4 : ZMod a)
    (hdiff : (r1 + 4, k12) ≠ (r3, k3))
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).IsCycle ∧
      (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).length = 5 := by
  refine fiveWalk_isCycle _ _ _ _ _ (nodup_ABCBC _ ?_ ?_)
  · simp only [ne_eq, Prod.mk.injEq, true_and, and_true]
    exact zmod2_add_one_ne (α + dbeta)
  · intro hc
    simp only [Prod.mk.injEq] at hc
    apply hdiff
    have hr : r1 + 4 = r3 := by
      have h1 := hc.1
      rw [four_mul_val_add_one] at h1
      have h8 : (4 : ZMod 8) + 4 = 0 := by decide
      calc r1 + 4 = (r1 + 4 * ((α + dbeta).val : ZMod 8)) -
            4 * ((α + dbeta).val : ZMod 8) + 4 := by ring
        _ = (r3 + (4 * ((α + dbeta).val : ZMod 8) + 4)) -
            4 * ((α + dbeta).val : ZMod 8) + 4 := by rw [h1]
        _ = r3 + ((4 : ZMod 8) + 4) := by ring
        _ = r3 := by rw [h8, add_zero]
    have hk : k12 = k3 := add_left_cancel hc.2.2
    exact Prod.ext hr hk

private lemma mem_edgeSet_fam1Walk_0 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (z12 z3 : ZMod a) (k4 : ZMod b)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vA x α i, vB (x + dx) (α + dbeta) j) ∈
      (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).edgeSet := by
  rw [Sym2.eq_swap]
  simp [fam1Walk]

private lemma mem_edgeSet_fam1Walk_1 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (z12 z3 : ZMod a) (k4 : ZMod b)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vA x α i, vC (r1 + 4 * α.val) (i + z12) j) ∈
      (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).edgeSet := by
  simp [fam1Walk]

private lemma mem_edgeSet_fam1Walk_2 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (z12 z3 : ZMod a) (k4 : ZMod b)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vA x (α + 1) i, vC (r1 + 4 * α.val) (i + z12) j) ∈
      (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).edgeSet := by
  rw [Sym2.eq_swap]
  simp [fam1Walk]

private lemma mem_edgeSet_fam1Walk_3 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (z12 z3 : ZMod a) (k4 : ZMod b)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vA x (α + 1) i, vC (r3 + 4 * (α + 1).val) (i + z3) (j + k4)) ∈
      (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).edgeSet := by
  simp [fam1Walk]

private lemma mem_edgeSet_fam1Walk_4 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (z12 z3 : ZMod a) (k4 : ZMod b)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vB (x + dx) (α + dbeta) j, vC (r3 + 4 * (α + 1).val) (i + z3) (j + k4)) ∈
      (fam1Walk dx dbeta r1 r3 z12 z3 k4 x α i j).edgeSet := by
  rw [Sym2.eq_swap]
  simp [fam1Walk]

private lemma mem_edgeSet_fam2Walk_0 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (k12 k3 : ZMod b) (z4 : ZMod a)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vA x α i, vB (x + dx) (α + dbeta) j) ∈
      (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).edgeSet := by
  simp [fam2Walk]

private lemma mem_edgeSet_fam2Walk_1 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (k12 k3 : ZMod b) (z4 : ZMod a)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vB (x + dx) (α + dbeta) j, vC (r1 + 4 * (α + dbeta).val) i (j + k12)) ∈
      (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).edgeSet := by
  simp [fam2Walk]

private lemma mem_edgeSet_fam2Walk_2 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (k12 k3 : ZMod b) (z4 : ZMod a)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vB (x + dx) (α + dbeta + 1) j, vC (r1 + 4 * (α + dbeta).val) i (j + k12)) ∈
      (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).edgeSet := by
  rw [Sym2.eq_swap]
  simp [fam2Walk]

private lemma mem_edgeSet_fam2Walk_3 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (k12 k3 : ZMod b) (z4 : ZMod a)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vB (x + dx) (α + dbeta + 1) j,
      vC (r3 + 4 * (α + dbeta + 1).val) (i + z4) (j + k3)) ∈
      (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).edgeSet := by
  simp [fam2Walk]

private lemma mem_edgeSet_fam2Walk_4 {g a b : ℕ} (dx : ZMod g) (dbeta : ZMod 2)
    (r1 r3 : ZMod 8) (k12 k3 : ZMod b) (z4 : ZMod a)
    (x : ZMod g) (α : ZMod 2) (i : ZMod a) (j : ZMod b) :
    s(vA x α i, vC (r3 + 4 * (α + dbeta + 1).val) (i + z4) (j + k3)) ∈
      (fam2Walk dx dbeta r1 r3 k12 k3 z4 x α i j).edgeSet := by
  rw [Sym2.eq_swap]
  simp [fam2Walk]

private abbrev shiftDbeta (mB s : ℕ) : ZMod 2 :=
  if s < mB then 0 else 1

private abbrev shiftDx (g mB s half : ℕ) : ZMod g :=
  (((if s < mB then 2 * s + 1 else 2 * (s - mB) + 1) + half : ℕ) : ZMod g)

private abbrev OddSumIdx (g a b u₀ mB : ℕ) : Type :=
  (ZMod g × ZMod a × ZMod b × Fin 4) ⊕
  (Fin u₀ × Fin 2 × ZMod g × ZMod 2 × ZMod a × ZMod b) ⊕
  (Fin (2 * mB - u₀) × Fin 2 × ZMod g × ZMod 2 × ZMod a × ZMod b)

private abbrev oddSumStart {g a b u₀ mB : ℕ} :
    OddSumIdx g a b u₀ mB → Σ s : Fin 3, OddSumPart g a b s
  | .inl (x, i, j, t) => baseStart x i j t
  | .inr (.inl (q, half, x, α, _, j)) =>
    vB (x + ((2 * q.1 + 1 + half.1 : ℕ) : ZMod g)) (α + 0) j
  | .inr (.inr (_, _, x, α, i, _)) => vA x α i

private def oddSumWalk {g a b : ℕ} (u₀ v₀ mB : ℕ) :
    ∀ ι : OddSumIdx g a b u₀ mB,
      (OddSumGraph g a b).Walk (oddSumStart ι) (oddSumStart ι)
  | .inl (x, i, j, t) => baseWalk x i j t
  | .inr (.inl (q, half, x, α, i, j)) =>
    let mPair : ℕ := 2 + 2 * q.1 + half.1
    let mSingA : ℕ := 2 * u₀ + 2 + q.1
    let nSingB : ℕ := 2 * v₀ + 2 + q.1
    fam1Walk ((2 * q.1 + 1 + half.1 : ℕ) : ZMod g) 0
      ((mPair % 4 : ℕ) : ZMod 8) (((mSingA % 4 + 4 * half.1) : ℕ) : ZMod 8)
      ((mPair / 4 : ℕ) : ZMod a) ((mSingA / 4 : ℕ) : ZMod a) ((nSingB / 4 : ℕ) : ZMod b)
      x α i j
  | .inr (.inr (q, half, x, α, i, j)) =>
    let s : ℕ := u₀ + q.1
    let nPair : ℕ := 2 + 2 * q.1 + half.1
    let mSingA : ℕ := 2 * u₀ + 2 + s
    let nSingB : ℕ := 2 * v₀ + 2 + s
    fam2Walk (shiftDx g mB s half.1) (shiftDbeta mB s)
      ((nPair % 4 : ℕ) : ZMod 8) (((mSingA % 4 + 4 * half.1) : ℕ) : ZMod 8)
      ((nPair / 4 : ℕ) : ZMod b) ((nSingB / 4 : ℕ) : ZMod b) ((mSingA / 4 : ℕ) : ZMod a)
      x α i j

private lemma oddSumWalk_isCycle {g a b u₀ v₀ mB : ℕ}
    (ha4 : 2 * u₀ + 2 + 2 * mB = 4 * a)
    (hb4 : 2 * v₀ + 2 + 2 * mB = 4 * b)
    (huv : u₀ + v₀ = 2 * mB)
    (hmod : ∀ s : ℕ, (2 * u₀ + 2 + s) % 4 = (2 * v₀ + 2 + s) % 4)
    (ι : OddSumIdx g a b u₀ mB) :
    (oddSumWalk u₀ v₀ mB ι).IsCycle ∧ (oddSumWalk u₀ v₀ mB ι).length = 5 := by
  rcases ι with ⟨x, i, j, t⟩ | ⟨q, half, x, α, i, j⟩ | ⟨q, half, x, α, i, j⟩
  · exact baseWalk_isCycle x i j t
  · have hq := q.isLt
    have hhalf := half.isLt
    refine fam1Walk_isCycle _ _ _ _ _ _ _ ?_ x α i j
    exact pair_ne_of_lt_four_mul (by omega) (by omega) hhalf
  · have hq := q.isLt
    have hhalf := half.isLt
    refine fam2Walk_isCycle _ _ _ _ _ _ _ ?_ x α i j
    rw [hmod (u₀ + q.1)]
    exact pair_ne_of_lt_four_mul (by omega) (by omega) hhalf

private lemma baseWalk_cover_AB {g a b : ℕ} (x : ZMod g) (α β : ZMod 2)
    (i : ZMod a) (j : ZMod b) :
    ∃ t : Fin 4, s(vA x α i, vB x β j) ∈ (baseWalk x i j t).edgeSet := by
  rcases zmod2_cases α with rfl | rfl <;> rcases zmod2_cases β with rfl | rfl
  · exact ⟨0, by simp [baseWalk]⟩
  · exact ⟨2, by simp [baseWalk]⟩
  · exact ⟨3, by simp [baseWalk]⟩
  · exact ⟨1, by simp [baseWalk]⟩

private lemma baseWalk_cover_AC {g a b : ℕ} (x : ZMod g) (α : ZMod 2) (γ : ZMod 8)
    (hγ : γ = 0 ∨ γ = 1 ∨ γ = 4 ∨ γ = 5) (i : ZMod a) (k : ZMod b) :
    ∃ t : Fin 4, s(vA x α i, vC γ i k) ∈ (baseWalk x i k t).edgeSet := by
  rcases zmod2_cases α with rfl | rfl <;> rcases hγ with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp [baseWalk]⟩
  · exact ⟨1, by simp [baseWalk]⟩
  · exact ⟨1, by simp [baseWalk]⟩
  · exact ⟨2, by simp [baseWalk]⟩
  · exact ⟨0, by simp [baseWalk]⟩
  · exact ⟨0, by simp [baseWalk]⟩
  · exact ⟨1, by simp [baseWalk]⟩
  · exact ⟨3, by simp [baseWalk]⟩

private lemma baseWalk_cover_BC {g a b : ℕ} (y : ZMod g) (β : ZMod 2) (γ : ZMod 8)
    (hγ : γ = 0 ∨ γ = 1 ∨ γ = 4 ∨ γ = 5) (z : ZMod a) (j : ZMod b) :
    ∃ t : Fin 4, s(vB y β j, vC γ z j) ∈ (baseWalk y z j t).edgeSet := by
  rcases zmod2_cases β with rfl | rfl <;> rcases hγ with rfl | rfl | rfl | rfl
  · exact ⟨2, by simp [baseWalk]⟩
  · exact ⟨0, by simp [baseWalk]⟩
  · exact ⟨3, by simp [baseWalk]⟩
  · exact ⟨2, by simp [baseWalk]⟩
  · exact ⟨2, by simp [baseWalk]⟩
  · exact ⟨1, by simp [baseWalk]⟩
  · exact ⟨3, by simp [baseWalk]⟩
  · exact ⟨3, by simp [baseWalk]⟩

private lemma oddSum_cover_AB {g a b u₀ v₀ mB : ℕ} [NeZero g]
    (hg_eq : g = 2 * mB + 1) (hu_lt : u₀ < mB)
    (x y : ZMod g) (α β : ZMod 2) (i : ZMod a) (j : ZMod b) :
    ∃ ι : OddSumIdx g a b u₀ mB,
      s(vA x α i, vB y β j) ∈ (oddSumWalk u₀ v₀ mB ι).edgeSet := by
  have hdx_lt : (y - x).val < g := ZMod.val_lt (y - x)
  by_cases hdx0 : (y - x).val = 0
  · have hyx : y = x := sub_eq_zero.mp
      (by rw [← ZMod.natCast_zmod_val (y - x), hdx0, Nat.cast_zero])
    rw [hyx]
    obtain ⟨t, ht⟩ := baseWalk_cover_AB x α β i j
    exact ⟨.inl (x, i, j, t), ht⟩
  · let d0 : ℕ := ((y - x).val - 1) / 2
    let half : Fin 2 := ⟨((y - x).val - 1) % 2, by omega⟩
    have hd0_lt : d0 < mB := by omega
    have hx_add : x + ((2 * d0 + 1 + half.1 : ℕ) : ZMod g) = y := by
      rw [show 2 * d0 + 1 + half.1 = (y - x).val by dsimp [d0, half]; omega,
        ZMod.natCast_zmod_val]
      ring
    by_cases hαβ : α = β
    · subst hαβ
      by_cases hd0_u : d0 < u₀
      · refine ⟨.inr (.inl (⟨d0, hd0_u⟩, half, x, α, i, j)), ?_⟩
        have hmem := mem_edgeSet_fam1Walk_0
          ((2 * d0 + 1 + half.1 : ℕ) : ZMod g) 0
          (((2 + 2 * d0 + half.1) % 4 : ℕ) : ZMod 8)
          ((((2 * u₀ + 2 + d0) % 4 + 4 * half.1) : ℕ) : ZMod 8)
          (((2 + 2 * d0 + half.1) / 4 : ℕ) : ZMod a)
          (((2 * u₀ + 2 + d0) / 4 : ℕ) : ZMod a)
          (((2 * v₀ + 2 + d0) / 4 : ℕ) : ZMod b) x α i j
        have he_eq : s(vA x α i, vB (x + ((2 * d0 + 1 + half.1 : ℕ) : ZMod g)) (α + 0) j) =
            s(vA x α i, vB y α j) := by rw [hx_add, add_zero]
        exact he_eq ▸ hmem
      · let q : Fin (2 * mB - u₀) := ⟨d0 - u₀, by omega⟩
        refine ⟨.inr (.inr (q, half, x, α, i, j)), ?_⟩
        have hs_eq : u₀ + q.1 = d0 := by dsimp [q]; omega
        have hmem := mem_edgeSet_fam2Walk_0
          (shiftDx g mB (u₀ + q.1) half.1) (shiftDbeta mB (u₀ + q.1))
          (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8)
          ((((2 * u₀ + 2 + (u₀ + q.1)) % 4 + 4 * half.1) : ℕ) : ZMod 8)
          (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod b)
          (((2 * v₀ + 2 + (u₀ + q.1)) / 4 : ℕ) : ZMod b)
          (((2 * u₀ + 2 + (u₀ + q.1)) / 4 : ℕ) : ZMod a) x α i j
        have hdx_eq : shiftDx g mB (u₀ + q.1) half.1 =
            ((2 * d0 + 1 + half.1 : ℕ) : ZMod g) := by
          simp [shiftDx, hs_eq, hd0_lt]
        have hdb_eq : shiftDbeta mB (u₀ + q.1) = 0 := by
          simp [shiftDbeta, hs_eq, hd0_lt]
        have he_eq : s(vA x α i,
              vB (x + shiftDx g mB (u₀ + q.1) half.1) (α + shiftDbeta mB (u₀ + q.1)) j) =
            s(vA x α i, vB y α j) := by
          rw [hdx_eq, hdb_eq, hx_add, add_zero]
        exact he_eq ▸ hmem
    · have hβα : α + 1 = β := by
        rcases zmod2_cases α with rfl | rfl <;> rcases zmod2_cases β with rfl | rfl
        · exact absurd rfl hαβ
        · decide
        · decide
        · exact absurd rfl hαβ
      let q : Fin (2 * mB - u₀) := ⟨mB + d0 - u₀, by omega⟩
      refine ⟨.inr (.inr (q, half, x, α, i, j)), ?_⟩
      have hs_eq : u₀ + q.1 = mB + d0 := by dsimp [q]; omega
      have hnot_lt : ¬ mB + d0 < mB := by omega
      have hsub : mB + d0 - mB = d0 := by omega
      have hmem := mem_edgeSet_fam2Walk_0
        (shiftDx g mB (u₀ + q.1) half.1) (shiftDbeta mB (u₀ + q.1))
        (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8)
        ((((2 * u₀ + 2 + (u₀ + q.1)) % 4 + 4 * half.1) : ℕ) : ZMod 8)
        (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod b)
        (((2 * v₀ + 2 + (u₀ + q.1)) / 4 : ℕ) : ZMod b)
        (((2 * u₀ + 2 + (u₀ + q.1)) / 4 : ℕ) : ZMod a) x α i j
      have hdx_eq : shiftDx g mB (u₀ + q.1) half.1 =
          ((2 * d0 + 1 + half.1 : ℕ) : ZMod g) := by
        simp [shiftDx, hs_eq, hnot_lt, hsub]
      have hdb_eq : shiftDbeta mB (u₀ + q.1) = 1 := by
        simp [shiftDbeta, hs_eq, hnot_lt]
      have he_eq : s(vA x α i,
            vB (x + shiftDx g mB (u₀ + q.1) half.1) (α + shiftDbeta mB (u₀ + q.1)) j) =
          s(vA x α i, vB y β j) := by
        rw [hdx_eq, hdb_eq, hx_add, hβα]
      exact he_eq ▸ hmem

private lemma oddSum_cover_AC {g a b u₀ v₀ mB : ℕ} [NeZero a]
    (ha4 : 2 * u₀ + 2 + 2 * mB = 4 * a)
    (x : ZMod g) (α : ZMod 2) (γ : ZMod 8) (i z : ZMod a) (k : ZMod b) :
    ∃ ι : OddSumIdx g a b u₀ mB,
      s(vA x α i, vC γ z k) ∈ (oddSumWalk u₀ v₀ mB ι).edgeSet := by
  let rA : ZMod 8 := γ - 4 * (α.val : ZMod 8)
  have hγ_eq : γ = rA + 4 * (α.val : ZMod 8) := by dsimp [rA]; ring
  let dz : ℕ := (z - i).val
  have hdz_lt : dz < a := ZMod.val_lt (z - i)
  have hzi : i + ((dz : ℕ) : ZMod a) = z := by
    dsimp [dz]
    rw [ZMod.natCast_zmod_val]
    ring
  let r0 : ℕ := rA.val % 4
  let hBit : ℕ := rA.val / 4
  have hrA_val : rA.val < 8 := ZMod.val_lt rA
  have hr0_lt : r0 < 4 := by dsimp [r0]; omega
  have hhBit_lt : hBit < 2 := by dsimp [hBit]; omega
  have hrA_decomp : ((r0 + 4 * hBit : ℕ) : ZMod 8) = rA := zmod8_decomp rA
  let mCode : ℕ := 4 * dz + r0
  have hm_lt : mCode < 4 * a := by dsimp [mCode]; omega
  have hm_mod : mCode % 4 = r0 := by dsimp [mCode]; omega
  have hm_div : mCode / 4 = dz := by dsimp [mCode]; omega
  by_cases hm2 : mCode < 2
  · have hdz0 : dz = 0 := by dsimp [mCode] at hm2; omega
    have hr0_2 : r0 < 2 := by dsimp [mCode] at hm2; omega
    have hzi0 : z = i := by
      rw [← hzi, hdz0, Nat.cast_zero, add_zero]
    have hγ_mem : γ = 0 ∨ γ = 1 ∨ γ = 4 ∨ γ = 5 := by
      rw [hγ_eq, ← hrA_decomp]
      exact zmod8_base_mem hr0_2 hhBit_lt α
    rw [hzi0]
    obtain ⟨t, ht⟩ := baseWalk_cover_AC x α γ hγ_mem i k
    exact ⟨.inl (x, i, k, t), ht⟩
  · rw [hγ_eq]
    by_cases hm_pair : mCode < 2 * u₀ + 2
    · let t : ℕ := mCode - 2
      let q : Fin u₀ := ⟨t / 2, by omega⟩
      let half : Fin 2 := ⟨t % 2, by omega⟩
      have hpair_eq : 2 + 2 * q.1 + half.1 = mCode := by dsimp [q, half, t]; omega
      rcases (show hBit = 0 ∨ hBit = 1 by omega) with hh0 | hh1
      · refine ⟨.inr (.inl (q, half, x, α, i, k)), ?_⟩
        have hmem := mem_edgeSet_fam1Walk_1
          ((2 * q.1 + 1 + half.1 : ℕ) : ZMod g) 0
          (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8)
          ((((2 * u₀ + 2 + q.1) % 4 + 4 * half.1) : ℕ) : ZMod 8)
          (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod a)
          (((2 * u₀ + 2 + q.1) / 4 : ℕ) : ZMod a)
          (((2 * v₀ + 2 + q.1) / 4 : ℕ) : ZMod b) x α i k
        have hr1_eq : (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8) = rA := by
          rw [hpair_eq, hm_mod, ← hrA_decomp, hh0, mul_zero, add_zero]
        have hz12_eq : i + (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod a) = z := by
          rw [hpair_eq, hm_div, hzi]
        have he_eq : s(vA x α i,
              vC ((((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8) + 4 * α.val)
                (i + (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod a)) k) =
            s(vA x α i, vC (rA + 4 * α.val) z k) := by
          rw [hr1_eq, hz12_eq]
        exact he_eq ▸ hmem
      · refine ⟨.inr (.inl (q, half, x, α + 1, i, k)), ?_⟩
        have hmem := mem_edgeSet_fam1Walk_2
          ((2 * q.1 + 1 + half.1 : ℕ) : ZMod g) 0
          (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8)
          ((((2 * u₀ + 2 + q.1) % 4 + 4 * half.1) : ℕ) : ZMod 8)
          (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod a)
          (((2 * u₀ + 2 + q.1) / 4 : ℕ) : ZMod a)
          (((2 * v₀ + 2 + q.1) / 4 : ℕ) : ZMod b) x (α + 1) i k
        have hr1_eq : (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8) +
            4 * ((α + 1).val : ZMod 8) = rA + 4 * (α.val : ZMod 8) := by
          rw [hpair_eq, hm_mod, four_mul_val_add_one, ← hrA_decomp, hh1, mul_one]
          push_cast
          ring
        have hz12_eq : i + (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod a) = z := by
          rw [hpair_eq, hm_div, hzi]
        have he_eq : s(vA x (α + 1 + 1) i,
              vC ((((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8) + 4 * (α + 1).val)
                (i + (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod a)) k) =
            s(vA x α i, vC (rA + 4 * α.val) z k) := by
          rw [zmod2_add_one_add_one, hr1_eq, hz12_eq]
        exact he_eq ▸ hmem
    · let sNat : ℕ := mCode - (2 * u₀ + 2)
      have hs_lt : sNat < 2 * mB := by omega
      have hsing_eq : 2 * u₀ + 2 + sNat = mCode := by dsimp [sNat]; omega
      by_cases hs_u : sNat < u₀
      · let q : Fin u₀ := ⟨sNat, hs_u⟩
        let half : Fin 2 := ⟨hBit, hhBit_lt⟩
        let k4 : ZMod b := (((2 * v₀ + 2 + q.1) / 4 : ℕ) : ZMod b)
        refine ⟨.inr (.inl (q, half, x, α + 1, i, k - k4)), ?_⟩
        have hmem := mem_edgeSet_fam1Walk_3
          ((2 * q.1 + 1 + half.1 : ℕ) : ZMod g) 0
          (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8)
          ((((2 * u₀ + 2 + q.1) % 4 + 4 * half.1) : ℕ) : ZMod 8)
          (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod a)
          (((2 * u₀ + 2 + q.1) / 4 : ℕ) : ZMod a) k4 x (α + 1) i (k - k4)
        have hr3_eq : ((((2 * u₀ + 2 + q.1) % 4 + 4 * half.1) : ℕ) : ZMod 8) = rA := by
          dsimp [q, half]
          rw [hsing_eq, hm_mod, hrA_decomp]
        have hz3_eq : i + (((2 * u₀ + 2 + q.1) / 4 : ℕ) : ZMod a) = z := by
          dsimp [q]
          rw [hsing_eq, hm_div, hzi]
        have he_eq : s(vA x (α + 1 + 1) i,
              vC (((((2 * u₀ + 2 + q.1) % 4 + 4 * half.1) : ℕ) : ZMod 8) +
                  4 * (α + 1 + 1).val)
                (i + (((2 * u₀ + 2 + q.1) / 4 : ℕ) : ZMod a)) (k - k4 + k4)) =
            s(vA x α i, vC (rA + 4 * α.val) z k) := by
          rw [zmod2_add_one_add_one, hr3_eq, hz3_eq, sub_add_cancel k k4]
        exact he_eq ▸ hmem
      · let q : Fin (2 * mB - u₀) := ⟨sNat - u₀, by omega⟩
        have hq_eq : u₀ + q.1 = sNat := by dsimp [q]; omega
        let k3 : ZMod b := (((2 * v₀ + 2 + (u₀ + q.1)) / 4 : ℕ) : ZMod b)
        by_cases hs_mB : sNat < mB
        · let half : Fin 2 := ⟨1 - hBit, by omega⟩
          refine ⟨.inr (.inr (q, half, x, α, i, k - k3)), ?_⟩
          have hmem := mem_edgeSet_fam2Walk_4
            (shiftDx g mB (u₀ + q.1) half.1) (shiftDbeta mB (u₀ + q.1))
            (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8)
            ((((2 * u₀ + 2 + (u₀ + q.1)) % 4 + 4 * half.1) : ℕ) : ZMod 8)
            (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod b) k3
            (((2 * u₀ + 2 + (u₀ + q.1)) / 4 : ℕ) : ZMod a) x α i (k - k3)
          have hdb_eq : shiftDbeta mB (u₀ + q.1) = 0 := by
            simp [shiftDbeta, hq_eq, hs_mB]
          have hr3_eq : ((((2 * u₀ + 2 + (u₀ + q.1)) % 4 + 4 * half.1) : ℕ) : ZMod 8) +
              4 * ((α + 0 + 1).val : ZMod 8) = rA + 4 * (α.val : ZMod 8) := by
            dsimp [half]
            rw [hq_eq, hsing_eq, hm_mod, add_zero, four_mul_val_add_one]
            calc (((r0 + 4 * (1 - hBit) : ℕ) : ZMod 8)) + (4 * (α.val : ZMod 8) + 4)
                = ((((r0 + 4 * (1 - hBit) : ℕ) : ZMod 8)) + 4) + 4 * (α.val : ZMod 8) := by ring
              _ = rA + 4 * (α.val : ZMod 8) := by rw [zmod8_flip_bit hhBit_lt, hrA_decomp]
          have hz4_eq : i + (((2 * u₀ + 2 + (u₀ + q.1)) / 4 : ℕ) : ZMod a) = z := by
            rw [hq_eq, hsing_eq, hm_div, hzi]
          have he_eq : s(vA x α i,
                vC (((((2 * u₀ + 2 + (u₀ + q.1)) % 4 + 4 * half.1) : ℕ) : ZMod 8) +
                    4 * (α + shiftDbeta mB (u₀ + q.1) + 1).val)
                  (i + (((2 * u₀ + 2 + (u₀ + q.1)) / 4 : ℕ) : ZMod a)) (k - k3 + k3)) =
              s(vA x α i, vC (rA + 4 * α.val) z k) := by
            rw [hdb_eq, hr3_eq, hz4_eq, sub_add_cancel k k3]
          exact he_eq ▸ hmem
        · let half : Fin 2 := ⟨hBit, hhBit_lt⟩
          refine ⟨.inr (.inr (q, half, x, α, i, k - k3)), ?_⟩
          have hmem := mem_edgeSet_fam2Walk_4
            (shiftDx g mB (u₀ + q.1) half.1) (shiftDbeta mB (u₀ + q.1))
            (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8)
            ((((2 * u₀ + 2 + (u₀ + q.1)) % 4 + 4 * half.1) : ℕ) : ZMod 8)
            (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod b) k3
            (((2 * u₀ + 2 + (u₀ + q.1)) / 4 : ℕ) : ZMod a) x α i (k - k3)
          have hdb_eq : shiftDbeta mB (u₀ + q.1) = 1 := by
            simp [shiftDbeta, hq_eq, hs_mB]
          have hr3_eq : ((((2 * u₀ + 2 + (u₀ + q.1)) % 4 + 4 * half.1) : ℕ) : ZMod 8) = rA := by
            dsimp [half]
            rw [hq_eq, hsing_eq, hm_mod, hrA_decomp]
          have hz4_eq : i + (((2 * u₀ + 2 + (u₀ + q.1)) / 4 : ℕ) : ZMod a) = z := by
            rw [hq_eq, hsing_eq, hm_div, hzi]
          have he_eq : s(vA x α i,
                vC (((((2 * u₀ + 2 + (u₀ + q.1)) % 4 + 4 * half.1) : ℕ) : ZMod 8) +
                    4 * (α + shiftDbeta mB (u₀ + q.1) + 1).val)
                  (i + (((2 * u₀ + 2 + (u₀ + q.1)) / 4 : ℕ) : ZMod a)) (k - k3 + k3)) =
              s(vA x α i, vC (rA + 4 * α.val) z k) := by
            rw [hdb_eq, zmod2_add_one_add_one, hr3_eq, hz4_eq, sub_add_cancel k k3]
          exact he_eq ▸ hmem

private lemma oddSum_cover_BC {g a b u₀ v₀ mB : ℕ} [NeZero b]
    (hb4 : 2 * v₀ + 2 + 2 * mB = 4 * b)
    (huv : u₀ + v₀ = 2 * mB)
    (hmod : ∀ s : ℕ, (2 * u₀ + 2 + s) % 4 = (2 * v₀ + 2 + s) % 4)
    (y : ZMod g) (β : ZMod 2) (γ : ZMod 8) (z : ZMod a) (j k : ZMod b) :
    ∃ ι : OddSumIdx g a b u₀ mB,
      s(vB y β j, vC γ z k) ∈ (oddSumWalk u₀ v₀ mB ι).edgeSet := by
  let rB : ZMod 8 := γ - 4 * (β.val : ZMod 8)
  have hγ_eq : γ = rB + 4 * (β.val : ZMod 8) := by dsimp [rB]; ring
  let dk : ℕ := (k - j).val
  have hdk_lt : dk < b := ZMod.val_lt (k - j)
  have hkj : j + ((dk : ℕ) : ZMod b) = k := by
    dsimp [dk]
    rw [ZMod.natCast_zmod_val]
    ring
  let r0 : ℕ := rB.val % 4
  let hBit : ℕ := rB.val / 4
  have hrB_val : rB.val < 8 := ZMod.val_lt rB
  have hr0_lt : r0 < 4 := by dsimp [r0]; omega
  have hhBit_lt : hBit < 2 := by dsimp [hBit]; omega
  have hrB_decomp : ((r0 + 4 * hBit : ℕ) : ZMod 8) = rB := zmod8_decomp rB
  let nCode : ℕ := 4 * dk + r0
  have hn_lt : nCode < 4 * b := by dsimp [nCode]; omega
  have hn_mod : nCode % 4 = r0 := by dsimp [nCode]; omega
  have hn_div : nCode / 4 = dk := by dsimp [nCode]; omega
  by_cases hn2 : nCode < 2
  · have hdk0 : dk = 0 := by dsimp [nCode] at hn2; omega
    have hr0_2 : r0 < 2 := by dsimp [nCode] at hn2; omega
    have hkj0 : k = j := by
      rw [← hkj, hdk0, Nat.cast_zero, add_zero]
    have hγ_mem : γ = 0 ∨ γ = 1 ∨ γ = 4 ∨ γ = 5 := by
      rw [hγ_eq, ← hrB_decomp]
      exact zmod8_base_mem hr0_2 hhBit_lt β
    rw [hkj0]
    obtain ⟨t, ht⟩ := baseWalk_cover_BC y β γ hγ_mem z j
    exact ⟨.inl (y, z, j, t), ht⟩
  · rw [hγ_eq]
    by_cases hn_pair : nCode < 2 * v₀ + 2
    · let p : ℕ := nCode - 2
      let q : Fin (2 * mB - u₀) := ⟨p / 2, by omega⟩
      let half : Fin 2 := ⟨p % 2, by omega⟩
      have hpair_eq : 2 + 2 * q.1 + half.1 = nCode := by dsimp [q, half, p]; omega
      let s : ℕ := u₀ + q.1
      let dx : ZMod g := shiftDx g mB s half.1
      let db : ZMod 2 := shiftDbeta mB s
      rcases (show hBit = 0 ∨ hBit = 1 by omega) with hh0 | hh1
      · refine ⟨.inr (.inr (q, half, y - dx, β - db, z, j)), ?_⟩
        have hmem := mem_edgeSet_fam2Walk_1 dx db
          (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8)
          ((((2 * u₀ + 2 + s) % 4 + 4 * half.1) : ℕ) : ZMod 8)
          (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod b)
          (((2 * v₀ + 2 + s) / 4 : ℕ) : ZMod b)
          (((2 * u₀ + 2 + s) / 4 : ℕ) : ZMod a) (y - dx) (β - db) z j
        have hr1_eq : (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8) = rB := by
          rw [hpair_eq, hn_mod, ← hrB_decomp, hh0, mul_zero, add_zero]
        have hk12_eq : j + (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod b) = k := by
          rw [hpair_eq, hn_div, hkj]
        have he_eq : s(vB (y - dx + dx) (β - db + db) j,
              vC ((((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8) + 4 * (β - db + db).val)
                z (j + (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod b))) =
            s(vB y β j, vC (rB + 4 * β.val) z k) := by
          rw [sub_add_cancel, sub_add_cancel, hr1_eq, hk12_eq]
        exact he_eq ▸ hmem
      · refine ⟨.inr (.inr (q, half, y - dx, β - 1 - db, z, j)), ?_⟩
        have hmem := mem_edgeSet_fam2Walk_2 dx db
          (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8)
          ((((2 * u₀ + 2 + s) % 4 + 4 * half.1) : ℕ) : ZMod 8)
          (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod b)
          (((2 * v₀ + 2 + s) / 4 : ℕ) : ZMod b)
          (((2 * u₀ + 2 + s) / 4 : ℕ) : ZMod a) (y - dx) (β - 1 - db) z j
        have hr1_eq : (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8) +
            4 * ((β - 1).val : ZMod 8) = rB + 4 * (β.val : ZMod 8) := by
          rw [hpair_eq, hn_mod, four_mul_val_sub_one, ← hrB_decomp, hh1, mul_one]
          push_cast
          ring
        have hk12_eq : j + (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod b) = k := by
          rw [hpair_eq, hn_div, hkj]
        have he_eq : s(vB (y - dx + dx) (β - 1 - db + db + 1) j,
              vC ((((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8) +
                  4 * (β - 1 - db + db).val)
                z (j + (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod b))) =
            s(vB y β j, vC (rB + 4 * β.val) z k) := by
          rw [sub_add_cancel, sub_add_cancel, sub_add_cancel, hr1_eq, hk12_eq]
        exact he_eq ▸ hmem
    · let sNat : ℕ := nCode - (2 * v₀ + 2)
      have hs_lt : sNat < 2 * mB := by omega
      have hsing_eq : 2 * v₀ + 2 + sNat = nCode := by dsimp [sNat]; omega
      by_cases hs_u : sNat < u₀
      · let q : Fin u₀ := ⟨sNat, hs_u⟩
        let half : Fin 2 := ⟨1 - hBit, by omega⟩
        let dx : ZMod g := ((2 * q.1 + 1 + half.1 : ℕ) : ZMod g)
        let z3 : ZMod a := (((2 * u₀ + 2 + q.1) / 4 : ℕ) : ZMod a)
        refine ⟨.inr (.inl (q, half, y - dx, β, z - z3, j)), ?_⟩
        have hmem := mem_edgeSet_fam1Walk_4 dx 0
          (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8)
          ((((2 * u₀ + 2 + q.1) % 4 + 4 * half.1) : ℕ) : ZMod 8)
          (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod a) z3
          (((2 * v₀ + 2 + q.1) / 4 : ℕ) : ZMod b) (y - dx) β (z - z3) j
        have hr3_eq : ((((2 * u₀ + 2 + q.1) % 4 + 4 * half.1) : ℕ) : ZMod 8) +
            4 * ((β + 1).val : ZMod 8) = rB + 4 * (β.val : ZMod 8) := by
          dsimp [q, half]
          rw [hmod sNat, hsing_eq, hn_mod, four_mul_val_add_one]
          calc (((r0 + 4 * (1 - hBit) : ℕ) : ZMod 8)) + (4 * (β.val : ZMod 8) + 4)
              = ((((r0 + 4 * (1 - hBit) : ℕ) : ZMod 8)) + 4) + 4 * (β.val : ZMod 8) := by ring
            _ = rB + 4 * (β.val : ZMod 8) := by rw [zmod8_flip_bit hhBit_lt, hrB_decomp]
        have hk4_eq : j + (((2 * v₀ + 2 + q.1) / 4 : ℕ) : ZMod b) = k := by
          dsimp [q]
          rw [hsing_eq, hn_div, hkj]
        have he_eq : s(vB (y - dx + dx) (β + 0) j,
              vC (((((2 * u₀ + 2 + q.1) % 4 + 4 * half.1) : ℕ) : ZMod 8) + 4 * (β + 1).val)
                (z - z3 + z3) (j + (((2 * v₀ + 2 + q.1) / 4 : ℕ) : ZMod b))) =
            s(vB y β j, vC (rB + 4 * β.val) z k) := by
          rw [sub_add_cancel y dx, add_zero, hr3_eq, sub_add_cancel z z3, hk4_eq]
        exact he_eq ▸ hmem
      · let q : Fin (2 * mB - u₀) := ⟨sNat - u₀, by omega⟩
        have hq_eq : u₀ + q.1 = sNat := by dsimp [q]; omega
        let half : Fin 2 := ⟨hBit, hhBit_lt⟩
        let s : ℕ := u₀ + q.1
        let dx : ZMod g := shiftDx g mB s half.1
        let db : ZMod 2 := shiftDbeta mB s
        let z4 : ZMod a := (((2 * u₀ + 2 + s) / 4 : ℕ) : ZMod a)
        refine ⟨.inr (.inr (q, half, y - dx, β - 1 - db, z - z4, j)), ?_⟩
        have hmem := mem_edgeSet_fam2Walk_3 dx db
          (((2 + 2 * q.1 + half.1) % 4 : ℕ) : ZMod 8)
          ((((2 * u₀ + 2 + s) % 4 + 4 * half.1) : ℕ) : ZMod 8)
          (((2 + 2 * q.1 + half.1) / 4 : ℕ) : ZMod b)
          (((2 * v₀ + 2 + s) / 4 : ℕ) : ZMod b) z4 (y - dx) (β - 1 - db) (z - z4) j
        have hr3_eq : ((((2 * u₀ + 2 + s) % 4 + 4 * half.1) : ℕ) : ZMod 8) = rB := by
          dsimp [s, half]
          rw [hq_eq, hmod sNat, hsing_eq, hn_mod, hrB_decomp]
        have hk3_eq : j + (((2 * v₀ + 2 + s) / 4 : ℕ) : ZMod b) = k := by
          dsimp [s]
          rw [hq_eq, hsing_eq, hn_div, hkj]
        have he_eq : s(vB (y - dx + dx) (β - 1 - db + db + 1) j,
              vC (((((2 * u₀ + 2 + s) % 4 + 4 * half.1) : ℕ) : ZMod 8) +
                  4 * (β - 1 - db + db + 1).val)
                (z - z4 + z4) (j + (((2 * v₀ + 2 + s) / 4 : ℕ) : ZMod b))) =
            s(vB y β j, vC (rB + 4 * β.val) z k) := by
          rw [sub_add_cancel y dx, sub_add_cancel (β - 1) db, sub_add_cancel β 1,
            hr3_eq, sub_add_cancel z z4, hk3_eq]
        exact he_eq ▸ hmem

end Construction

/-- For positive integers `a < b ≤ 3 * a` whose sum `g = a + b` is odd, the complete tripartite
graph `K_{2 * g * a, 2 * g * b, 8 * a * b}` admits a $5$-cycle decomposition. -/
theorem evenCaseOddSum_hasFiveCycleDecomposition {g a b : ℕ} (hg : Odd g) (ha0 : 0 < a)
    (hab_lt : a < b) (hb3a : b ≤ 3 * a) (hab : a + b = g) :
    HasFiveCycleDecomposition (completeTripartiteGraph (2 * g * a) (2 * g * b) (8 * a * b)) := by
  have hb0 : 0 < b := lt_trans ha0 hab_lt
  have hg0 : 0 < g := by omega
  have : NeZero g := ⟨Nat.ne_of_gt hg0⟩
  have : NeZero a := ⟨Nat.ne_of_gt ha0⟩
  have : NeZero b := ⟨Nat.ne_of_gt hb0⟩
  let mB := (g - 1) / 2
  let u₀ := (3 * a - b - 1) / 2
  let v₀ := (3 * b - a - 1) / 2
  obtain ⟨mg, hmg⟩ := hg
  have hg_eq : g = 2 * mB + 1 := by omega
  have hu_lt : u₀ < mB := by omega
  have huv : u₀ + v₀ = 2 * mB := by omega
  have ha4 : 2 * u₀ + 2 + 2 * mB = 4 * a := by omega
  have hb4 : 2 * v₀ + 2 + 2 * mB = 4 * b := by omega
  have hmod : ∀ s : ℕ, (2 * u₀ + 2 + s) % 4 = (2 * v₀ + 2 + s) % 4 := by
    intro s
    have hdiff : 2 * v₀ + 2 + s = (2 * u₀ + 2 + s) + 4 * (b - a) := by omega
    omega
  have h0 : Fintype.card (OddSumPart g a b 0) = 2 * g * a := by
    change Fintype.card (ZMod g × ZMod 2 × ZMod a) = 2 * g * a
    simp only [Fintype.card_prod, ZMod.card]; ring
  have h1 : Fintype.card (OddSumPart g a b 1) = 2 * g * b := by
    change Fintype.card (ZMod g × ZMod 2 × ZMod b) = 2 * g * b
    simp only [Fintype.card_prod, ZMod.card]; ring
  have h2 : Fintype.card (OddSumPart g a b 2) = 8 * a * b := by
    change Fintype.card (ZMod 8 × ZMod a × ZMod b) = 8 * a * b
    simp only [Fintype.card_prod, ZMod.card]; ring
  let iso :
      completeTripartiteGraph (2 * g * a) (2 * g * b) (8 * a * b) ≃g OddSumGraph g a b :=
    completeTripartiteGraphIsoCompleteMultipartite h0 h1 h2
  have hG : HasFiveCycleDecomposition (OddSumGraph g a b) := by
    classical
    refine hasFiveCycleDecomposition_of_cover_and_card oddSumStart (oddSumWalk u₀ v₀ mB)
      (oddSumWalk_isCycle ha4 hb4 huv hmod) ?_ ?_
    · intro e he
      rcases e with ⟨⟨s₁, p₁⟩, ⟨s₂, p₂⟩⟩
      rcases fin3_cases s₁ with rfl | rfl | rfl <;> rcases fin3_cases s₂ with rfl | rfl | rfl
      · exact absurd rfl (he : (0 : Fin 3) ≠ 0)
      · exact oddSum_cover_AB hg_eq hu_lt p₁.1 p₂.1 p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2
      · exact oddSum_cover_AC ha4 p₁.1 p₁.2.1 p₂.1 p₁.2.2 p₂.2.1 p₂.2.2
      · change ∃ ι, s((⟨1, p₁⟩ : Σ s : Fin 3, OddSumPart g a b s), ⟨0, p₂⟩) ∈
            (oddSumWalk u₀ v₀ mB ι).edgeSet
        rw [Sym2.eq_swap]
        exact oddSum_cover_AB hg_eq hu_lt p₂.1 p₁.1 p₂.2.1 p₁.2.1 p₂.2.2 p₁.2.2
      · exact absurd rfl (he : (1 : Fin 3) ≠ 1)
      · exact oddSum_cover_BC hb4 huv hmod p₁.1 p₁.2.1 p₂.1 p₂.2.1 p₁.2.2 p₂.2.2
      · change ∃ ι, s((⟨2, p₁⟩ : Σ s : Fin 3, OddSumPart g a b s), ⟨0, p₂⟩) ∈
            (oddSumWalk u₀ v₀ mB ι).edgeSet
        rw [Sym2.eq_swap]
        exact oddSum_cover_AC ha4 p₂.1 p₂.2.1 p₁.1 p₂.2.2 p₁.2.1 p₁.2.2
      · change ∃ ι, s((⟨2, p₁⟩ : Σ s : Fin 3, OddSumPart g a b s), ⟨1, p₂⟩) ∈
            (oddSumWalk u₀ v₀ mB ι).edgeSet
        rw [Sym2.eq_swap]
        exact oddSum_cover_BC hb4 huv hmod p₂.1 p₂.2.1 p₁.1 p₁.2.1 p₂.2.2 p₁.2.2
      · exact absurd rfl (he : (2 : Fin 3) ≠ 2)
    · rw [card_edgeFinset_eq_of_iso iso, card_edgeFinset_completeTripartiteGraph]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      have hu_add : u₀ + (2 * mB - u₀) = 2 * mB := by omega
      calc (2 * g * a) * (2 * g * b) + (2 * g * a) * (8 * a * b) +
            (2 * g * b) * (8 * a * b)
          = 4 * g * a * b * (g + 4 * (a + b)) := by ring
        _ = 4 * g * a * b * (g + 4 * g) := by rw [hab]
        _ = 5 * (4 * g * a * b * (1 + 2 * mB)) := by rw [hg_eq]; ring
        _ = 5 * (4 * g * a * b * (1 + (u₀ + (2 * mB - u₀)))) := by rw [hu_add]
        _ = 5 * (g * (a * (b * 4)) +
              (u₀ * (2 * (g * (2 * (a * b)))) +
                (2 * mB - u₀) * (2 * (g * (2 * (a * b)))))) := by ring
  exact (hasFiveCycleDecomposition_iff_of_iso iso).mpr hG

end Papers.arxiv_2608_17227
