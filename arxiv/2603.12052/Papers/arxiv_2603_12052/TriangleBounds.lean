module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Mikkel Thorup, Shuyi
   Yan, "Pivot based correlation clustering in the presence of good clusters", arXiv:2603.12052,
   https://arxiv.org/abs/2603.12052. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12052.TriangleAmortization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bad-Triangle Counting Bounds for Pivot Without Good Clusters

This file formalizes Definitions `def:ppm-count-ri` (L387–399), Claims
`clm:r1r2r3-bound-r1c/r2c/r3c`, Lemmas `lem:r1r2r3-bound`, `lem:g-ge-r3` (repaired with
coefficient `3`), `lem:g-ge-r2`, `lem:g-ge-r1`, `lem:cost-to-ri`, `lem:avg-sqr`, and the
strengthened symmetric triangle bound `sum_g_ge_a_add_three_symm` of Section 3 of Lolck, Thorup,
and Yan (`arXiv:2603.12052`).
-/

public section

namespace Papers.arxiv_2603_12052

open Finset SimpleGraph
open scoped symmDiff

section TriangleCountDefs

variable {V : Type*} [DecidableEq V]

/-- **Definition `def:ppm-count-ri` (L387)**: Ordered `++-` triangles with all 3 vertices in the
same cluster of `P` (each unordered triangle counted `6` times). -/
def r3PPM (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finpartition S) : ℕ :=
  ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C, if isBadTri G u v w then 1 else 0

/-- **Definition `def:ppm-count-ri` (L387)**: Ordered `++-` triangles with 2 vertices in a
cluster `C ∈ P` connected by a `+` edge and 1 vertex outside `C` (each unordered triangle
counted `4` times). -/
def r2PPM (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finpartition S) : ℕ :=
  2 * ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C,
    if isBadTri G u v w ∧ G.Adj u v then 1 else 0

/-- **Definition `def:ppm-count-ri` (L387)**: Ordered `++-` triangles with `u ∈ C`, `v, w ∉ C`,
and `(v, w)` a `+` edge (`2` times per 2+1 triangle, `4` times per 1+1+1 triangle). -/
def r1PPM (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finpartition S) : ℕ :=
  ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C,
    if isBadTri G u v w ∧ G.Adj v w then 1 else 0

/-- **Definition `def:ppm-count-ri` (L390)**: `r^{++-} = r_3^{++-} + r_2^{++-} + r_1^{++-}`. -/
def rPPM (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finpartition S) : ℕ :=
  r3PPM G S P + r2PPM G S P + r1PPM G S P

/-- **Definition (L395)**: Ordered `(-++)` triangles with 2 vertices in `C ∈ P` connected by a
`-` edge and 1 vertex outside `C` (counted with multiplicity `4`). -/
def s2MPP (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finpartition S) : ℕ :=
  2 * ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C,
    if isBadTri G u v w ∧ ¬ G.Adj u v then 1 else 0

/-- **Definition (L395)**: Ordered `(+-+)` triangles with `u ∈ C` incident to both `+` edges and
`v, w ∉ C` connected by the `-` edge (counted with multiplicity `2`). -/
def s1PMP (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finpartition S) : ℕ :=
  ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C,
    if isBadTri G u v w ∧ ¬ G.Adj v w then 1 else 0

/-- **Definition (L398)**: Total bad-triangle count `a^{++-} = r^{++-} + s_1^{+-+} + s_2^{-++}`. -/
def aPPM (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finpartition S) : ℕ :=
  rPPM G S P + s1PMP G S P + s2MPP G S P


/-- Evaluation of `r3PPM` as a 4-fold sum over parts and triples. -/
theorem r3PPM_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finpartition S) :
    r3PPM G S P =
      ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C, if isBadTri G u v w then 1 else 0 := by
  simp [r3PPM]

/-- Exact additive decomposition of `aPPM` into the three triangle blocks. -/
theorem aPPM_eq_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    aPPM G S P = r3PPM G S P + (r2PPM G S P + s2MPP G S P) + (r1PPM G S P + s1PMP G S P) := by
  unfold aPPM rPPM; omega

end TriangleCountDefs

section TriangleBoundsLemmas

variable {V : Type*} [DecidableEq V]

private theorem sum_parts_eq_sum_base {S : Finset V} (P : Finpartition S) (f : V → ℕ) :
    ∑ C ∈ P.parts, ∑ u ∈ C, f u = ∑ u ∈ S, f u := by
  calc
    ∑ C ∈ P.parts, ∑ u ∈ C, f u = ∑ u ∈ P.parts.biUnion id, f u :=
      (Finset.sum_biUnion P.supIndep.pairwiseDisjoint).symm
    _ = ∑ u ∈ S, f u := Finset.sum_congr P.biUnion_parts fun _ _ ↦ rfl

private theorem sum_rot3 {α : Type*} (T : Finset α) (f : α → α → α → ℕ) :
    3 * (∑ u ∈ T, ∑ v ∈ T, ∑ w ∈ T, f u v w) =
    ∑ u ∈ T, ∑ v ∈ T, ∑ w ∈ T, (f u v w + f v w u + f w u v) := by
  simp_rw [Finset.sum_add_distrib]
  have h1 : ∑ u ∈ T, ∑ v ∈ T, ∑ w ∈ T, f v w u = ∑ u ∈ T, ∑ v ∈ T, ∑ w ∈ T, f u v w := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h2 : ∑ u ∈ T, ∑ v ∈ T, ∑ w ∈ T, f w u v = ∑ u ∈ T, ∑ v ∈ T, ∑ w ∈ T, f u v w := by
    calc
      ∑ u ∈ T, ∑ v ∈ T, ∑ w ∈ T, f w u v
          = ∑ u ∈ T, ∑ w ∈ T, ∑ v ∈ T, f w u v := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ w ∈ T, ∑ u ∈ T, ∑ v ∈ T, f w u v := Finset.sum_comm
  rw [h1, h2]; ring

private theorem bool_eq_trans3 {α : Type*} [DecidableEq α] (a b c : α) :
    ((!(decide (a = b) && decide (b = c)) || decide (c = a)) &&
     (!(decide (b = c) && decide (c = a)) || decide (a = b)) &&
     (!(decide (c = a) && decide (a = b)) || decide (b = c))) = true := by
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : a = c
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · by_cases h2 : b = c
    · subst h2; simp [h1, Ne.symm h1]
    · by_cases h3 : c = a <;> simp [h1, h2, h3, Ne.symm h1]

private def boolBadTri (b1 b2 b3 : Bool) : Bool :=
  (b1 && b2 && !b3) || (b1 && !b2 && b3) || (!b1 && b2 && b3)

private def boolOptv (b1 b2 b3 p1 p2 p3 : Bool) : ℕ :=
  (if (b2 != p2) && (b1 || b3) then 1 else 0) +
  (if (b3 != p3) && (b1 || b2) then 1 else 0) +
  (if (b1 != p1) && (b3 || b2) then 1 else 0)

private def boolAmortG (b1 b2 b3 p1 p2 p3 : Bool) : ℕ :=
  if p1 && p2 then
    if !b1 && !b2 && !b3 then 3
    else if (b1 && !b2 && !b3) || (!b1 && b2 && !b3) || (!b1 && !b2 && b3) then 1
    else boolOptv b1 b2 b3 p1 p2 p3
  else boolOptv b1 b2 b3 p1 p2 p3

private theorem isBadTri_iff_boolBadTri {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    isBadTri G u v w ↔
      boolBadTri (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u)) = true := by
  simp only [isBadTri_iff, boolBadTri, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  tauto

private theorem pairDisagree_iff_bne (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) {a b : V} (hab : a ≠ b) :
    pairDisagree G P a b ↔ (decide (G.Adj a b) != decide (P.part a = P.part b)) = true := by
  rw [pairDisagree_iff]
  by_cases ha : G.Adj a b <;> by_cases hp : P.part a = P.part b <;> simp [hab, ha, hp]

private theorem optvOn_distinct_eq_bool (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    optvOn G P u v w = boolOptv (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u))
      (decide (P.part u = P.part v)) (decide (P.part v = P.part w))
      (decide (P.part w = P.part u)) := by
  rw [optvOn_of_distinct G P huv hvw hwu]
  unfold boolOptv
  have h1 : (pairDisagree G P v w ∧ (G.Adj u v ∨ G.Adj u w)) ↔
      ((decide (G.Adj v w) != decide (P.part v = P.part w)) &&
       (decide (G.Adj u v) || decide (G.Adj w u))) = true := by
    rw [pairDisagree_iff_bne G P hvw, G.adj_comm u w]
    simp [Bool.and_eq_true, Bool.or_eq_true]
  have h2 : (pairDisagree G P u w ∧ (G.Adj v u ∨ G.Adj v w)) ↔
      ((decide (G.Adj w u) != decide (P.part w = P.part u)) &&
       (decide (G.Adj u v) || decide (G.Adj v w))) = true := by
    have hcomm : pairDisagree G P u w ↔ pairDisagree G P w u :=
      ⟨pairDisagree_symm, pairDisagree_symm⟩
    rw [hcomm, pairDisagree_iff_bne G P hwu, G.adj_comm v u]
    simp [Bool.and_eq_true, Bool.or_eq_true]
  have h3 : (pairDisagree G P u v ∧ (G.Adj w u ∨ G.Adj w v)) ↔
      ((decide (G.Adj u v) != decide (P.part u = P.part v)) &&
       (decide (G.Adj w u) || decide (G.Adj v w))) = true := by
    rw [pairDisagree_iff_bne G P huv, G.adj_comm w v]
    simp [Bool.and_eq_true, Bool.or_eq_true]
  simp only [h1, h2, h3]

private theorem amortGOn_distinct_eq_bool (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    amortGOn G P u v w = boolAmortG (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u))
      (decide (P.part u = P.part v)) (decide (P.part v = P.part w))
      (decide (P.part w = P.part u)) := by
  by_cases hp : P.part u = P.part v ∧ P.part v = P.part w
  · rw [amortGOn_of_same_part G P huv hvw hwu hp.1 hp.2, optvOn_distinct_eq_bool G P huv hvw hwu]
    unfold boolAmortG
    have hp' : (decide (P.part u = P.part v) && decide (P.part v = P.part w)) = true := by
      simp [hp.1, hp.2]
    simp only [hp', ↓reduceIte]
    have hmmm : (¬ G.Adj u v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w u) ↔
        (!decide (G.Adj u v) && !decide (G.Adj v w) && !decide (G.Adj w u)) = true := by
      simp [and_assoc]
    have hpmm : ((G.Adj u v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w u) ∨
        (¬ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj w u) ∨
        (¬ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj w u)) ↔
        ((decide (G.Adj u v) && !decide (G.Adj v w) && !decide (G.Adj w u)) ||
         (!decide (G.Adj u v) && decide (G.Adj v w) && !decide (G.Adj w u)) ||
         (!decide (G.Adj u v) && !decide (G.Adj v w) && decide (G.Adj w u))) = true := by
      simp [and_assoc, or_assoc]
    exact if_congr hmmm rfl (if_congr hpmm rfl rfl)
  · have hnc : ¬ (u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ P.part u = P.part v ∧ P.part v = P.part w) :=
      fun h ↦ hp ⟨h.2.2.2.1, h.2.2.2.2⟩
    rw [amortGOn_of_not_same_part G P hnc, optvOn_distinct_eq_bool G P huv hvw hwu]
    unfold boolAmortG
    have hp' : (decide (P.part u = P.part v) && decide (P.part v = P.part w)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      tauto
    simp [hp']

private theorem amortGOn_diag (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) (u : V) : amortGOn G P u u u = 0 := by
  rw [amortGOn_of_not_same_part G P (by simp), optvOn_diag]

private theorem amortGOn_eq_left (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) {u w : V} (huw : u ≠ w) :
    amortGOn G P u u w = if pairDisagree G P u w then 2 else 0 := by
  rw [amortGOn_of_not_same_part G P (by simp), optvOn_of_eq_left G P huw]

private theorem amortGOn_eq_right (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) {u v : V} (huv : u ≠ v) :
    amortGOn G P u v v = if pairDisagree G P u v then 2 else 0 := by
  rw [amortGOn_of_not_same_part G P (by simp), optvOn_of_eq_right G P huv]

private theorem amortGOn_eq_ends (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) {u v : V} (huv : u ≠ v) :
    amortGOn G P u v u = if pairDisagree G P u v then 2 else 0 := by
  rw [amortGOn_of_not_same_part G P (by simp), optvOn_of_eq_ends G P huv]

/-- Exact partition of `aPPM` as the total count of ordered bad triangles in `S^3`. -/
theorem aPPM_eq_sum_isBadTri (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    aPPM G S P = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, if isBadTri G u v w then 1 else 0 := by
  unfold aPPM rPPM r3PPM r2PPM r1PPM s1PMP s2MPP
  have hpart_S : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (if isBadTri G u v w then 1 else 0) =
      ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S, if isBadTri G u v w then 1 else 0 :=
    (sum_parts_eq_sum_base P _).symm
  rw [hpart_S]
  have hsplit_C : ∀ C ∈ P.parts,
      (∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S, if isBadTri G u v w then 1 else 0) =
      (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C, if isBadTri G u v w then 1 else 0) +
      2 * (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0) +
      (∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0) := by
    intro C hC
    have hCS : C ⊆ S := P.subset hC
    have hinner : ∀ u ∈ C,
        (∑ v ∈ S, ∑ w ∈ S, if isBadTri G u v w then 1 else 0) =
        (∑ v ∈ C, ∑ w ∈ C, if isBadTri G u v w then 1 else 0) +
        (∑ v ∈ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0) +
        (∑ v ∈ S \ C, ∑ w ∈ C, if isBadTri G u v w then 1 else 0) +
        (∑ v ∈ S \ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0) := by
      intro u _
      rw [← Finset.sum_sdiff hCS]
      have hA : ∑ v ∈ S \ C, ∑ w ∈ S, (if isBadTri G u v w then 1 else 0) =
          (∑ v ∈ S \ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0) +
          (∑ v ∈ S \ C, ∑ w ∈ C, if isBadTri G u v w then 1 else 0) := by
        simp_rw [← Finset.sum_sdiff hCS, Finset.sum_add_distrib]
      have hB : ∑ v ∈ C, ∑ w ∈ S, (if isBadTri G u v w then 1 else 0) =
          (∑ v ∈ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0) +
          (∑ v ∈ C, ∑ w ∈ C, if isBadTri G u v w then 1 else 0) := by
        simp_rw [← Finset.sum_sdiff hCS, Finset.sum_add_distrib]
      rw [hA, hB]; ring
    have hsymm : ∀ u ∈ C,
        (∑ v ∈ S \ C, ∑ w ∈ C, if isBadTri G u v w then 1 else 0) =
        (∑ v ∈ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0) := by
      intro u _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦
        if_congr (isBadTri_swap_vw G u w v) rfl rfl
    calc
      ∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S, (if isBadTri G u v w then 1 else 0)
          = ∑ u ∈ C, ((∑ v ∈ C, ∑ w ∈ C, if isBadTri G u v w then 1 else 0) +
              (∑ v ∈ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0) +
              (∑ v ∈ S \ C, ∑ w ∈ C, if isBadTri G u v w then 1 else 0) +
              (∑ v ∈ S \ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0)) :=
            Finset.sum_congr rfl hinner
      _ = (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C, if isBadTri G u v w then 1 else 0) +
          2 * (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0) +
          (∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0) := by
            simp_rw [Finset.sum_add_distrib]
            have h := Finset.sum_congr rfl hsymm
            omega
  rw [Finset.sum_congr rfl hsplit_C]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : (∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C,
      if isBadTri G u v w ∧ G.Adj u v then 1 else 0) +
    (∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C,
      if isBadTri G u v w ∧ ¬ G.Adj u v then 1 else 0) =
    ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h1 : isBadTri G u v w <;> by_cases h2 : G.Adj u v <;> simp [h1, h2]
  have h1 : (∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C,
      if isBadTri G u v w ∧ G.Adj v w then 1 else 0) +
    (∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C,
      if isBadTri G u v w ∧ ¬ G.Adj v w then 1 else 0) =
    ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C, if isBadTri G u v w then 1 else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h1 : isBadTri G u v w <;> by_cases h2 : G.Adj v w <;> simp [h1, h2]
  omega

/-- **Lemma `lem:cost-to-ri` (L463)**: `∑_{u, v, w ∈ S} cost(u, v, w) ≤ 3 a^{++-}` (in fact
equality). -/
theorem cost_to_ri (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, triCost G u v w ≤ 3 * aPPM G S P := by
  rw [aPPM_eq_sum_isBadTri]
  have heq : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, triCost G u v w =
      3 * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, if isBadTri G u v w then 1 else 0 := by
    simp only [triCost_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  exact le_of_eq heq

/-- **Claim `clm:r1r2r3-bound-r1c` (L408)**:
`r_1^{++-} + s_1^{+-+} ≤ (1/2) r_2^{++-} + 3 ∑_{C ∈ P} ∑_{u ∈ C} |N(u) \ C|^2`. -/
theorem clm_r1r2r3_bound_r1c (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    2 * (r1PPM G S P + s1PMP G S P) ≤
      r2PPM G S P + 6 * ∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborOn G S u \ C) ^ 2 := by
  -- Express `r1 + s1` as a single triple sum over `S^3`, and use cyclic 3-symmetrization.
  have hr1s1 : r1PPM G S P + s1PMP G S P =
      ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if isBadTri G u v w ∧ P.part v ≠ P.part u ∧ P.part w ≠ P.part u then 1 else 0 := by
    unfold r1PPM s1PMP
    simp_rw [← Finset.sum_add_distrib]
    calc
      ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C,
          ((if isBadTri G u v w ∧ G.Adj v w then 1 else 0) +
           (if isBadTri G u v w ∧ ¬ G.Adj v w then 1 else 0))
          = ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C,
              if isBadTri G u v w then 1 else 0 := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun u _ ↦
              Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
            by_cases h1 : isBadTri G u v w <;> by_cases h2 : G.Adj v w <;> simp [h1, h2]
      _ = ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S,
            if isBadTri G u v w ∧ P.part v ≠ P.part u ∧ P.part w ≠ P.part u then 1 else 0 := by
            refine Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun u hu ↦ ?_
            have hpu : P.part u = C := P.part_eq_of_mem hC hu
            calc
              ∑ v ∈ S \ C, ∑ w ∈ S \ C, (if isBadTri G u v w then 1 else 0)
                  = ∑ v ∈ S \ C, ∑ w ∈ S,
                      if isBadTri G u v w ∧ P.part v ≠ P.part u ∧ P.part w ≠ P.part u
                      then 1 else 0 := by
                    refine Finset.sum_congr rfl fun v hv ↦ ?_
                    have hpv : P.part v ≠ C := fun h ↦
                      (Finset.mem_sdiff.mp hv).2 (h ▸ P.mem_part (Finset.mem_sdiff.mp hv).1)
                    calc
                      ∑ w ∈ S \ C, (if isBadTri G u v w then 1 else 0)
                          = ∑ w ∈ S \ C,
                              if isBadTri G u v w ∧ P.part v ≠ P.part u ∧ P.part w ≠ P.part u
                              then 1 else 0 := by
                            refine Finset.sum_congr rfl fun w hw ↦ ?_
                            have hpw : P.part w ≠ C := fun h ↦
                              (Finset.mem_sdiff.mp hw).2 (h ▸ P.mem_part (Finset.mem_sdiff.mp hw).1)
                            simp [hpu, hpv, hpw]
                      _ = ∑ w ∈ S,
                            if isBadTri G u v w ∧ P.part v ≠ P.part u ∧ P.part w ≠ P.part u
                            then 1 else 0 := by
                            refine Finset.sum_subset sdiff_subset fun w hwS hw_not ↦ ?_
                            have hwC : w ∈ C := by
                              by_contra h; exact hw_not (Finset.mem_sdiff.mpr ⟨hwS, h⟩)
                            simp [hpu, P.part_eq_of_mem hC hwC]
              _ = ∑ v ∈ S, ∑ w ∈ S,
                    if isBadTri G u v w ∧ P.part v ≠ P.part u ∧ P.part w ≠ P.part u
                    then 1 else 0 := by
                    refine Finset.sum_subset sdiff_subset fun v hvS hv_not ↦ ?_
                    have hvC : v ∈ C := by
                      by_contra h; exact hv_not (Finset.mem_sdiff.mpr ⟨hvS, h⟩)
                    refine Finset.sum_eq_zero fun w _ ↦ ?_
                    simp [hpu, P.part_eq_of_mem hC hvC]
      _ = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
            if isBadTri G u v w ∧ P.part v ≠ P.part u ∧ P.part w ≠ P.part u then 1 else 0 :=
            sum_parts_eq_sum_base P _
  have hr2 : r2PPM G S P =
      2 * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if isBadTri G u v w ∧ G.Adj u v ∧ P.part v = P.part u ∧ P.part w ≠ P.part u
        then 1 else 0 := by
    unfold r2PPM
    congr 1
    calc
      ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C,
          (if isBadTri G u v w ∧ G.Adj u v then 1 else 0)
          = ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S,
              if isBadTri G u v w ∧ G.Adj u v ∧ P.part v = P.part u ∧ P.part w ≠ P.part u
              then 1 else 0 := by
            refine Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun u hu ↦ ?_
            have hpu : P.part u = C := P.part_eq_of_mem hC hu
            calc
              ∑ v ∈ C, ∑ w ∈ S \ C, (if isBadTri G u v w ∧ G.Adj u v then 1 else 0)
                  = ∑ v ∈ C, ∑ w ∈ S,
                      if isBadTri G u v w ∧ G.Adj u v ∧ P.part v = P.part u ∧ P.part w ≠ P.part u
                      then 1 else 0 := by
                    refine Finset.sum_congr rfl fun v hv ↦ ?_
                    have hpv : P.part v = C := P.part_eq_of_mem hC hv
                    calc
                      ∑ w ∈ S \ C, (if isBadTri G u v w ∧ G.Adj u v then 1 else 0)
                          = ∑ w ∈ S \ C,
                              if isBadTri G u v w ∧ G.Adj u v ∧
                                P.part v = P.part u ∧ P.part w ≠ P.part u then 1 else 0 := by
                            refine Finset.sum_congr rfl fun w hw ↦ ?_
                            have hpw : P.part w ≠ C := fun h ↦
                              (Finset.mem_sdiff.mp hw).2 (h ▸ P.mem_part (Finset.mem_sdiff.mp hw).1)
                            simp [hpu, hpv, hpw]
                      _ = ∑ w ∈ S,
                            if isBadTri G u v w ∧ G.Adj u v ∧
                              P.part v = P.part u ∧ P.part w ≠ P.part u then 1 else 0 := by
                            refine Finset.sum_subset sdiff_subset fun w hwS hw_not ↦ ?_
                            have hwC : w ∈ C := by
                              by_contra h; exact hw_not (Finset.mem_sdiff.mpr ⟨hwS, h⟩)
                            simp [hpu, P.part_eq_of_mem hC hwC]
              _ = ∑ v ∈ S, ∑ w ∈ S,
                    if isBadTri G u v w ∧ G.Adj u v ∧ P.part v = P.part u ∧ P.part w ≠ P.part u
                    then 1 else 0 := by
                    refine Finset.sum_subset (P.subset hC) fun v hvS hvC ↦ ?_
                    have hpv : P.part v ≠ C := fun h ↦ hvC (h ▸ P.mem_part hvS)
                    refine Finset.sum_eq_zero fun w _ ↦ ?_
                    simp [hpu, hpv]
      _ = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
            if isBadTri G u v w ∧ G.Adj u v ∧ P.part v = P.part u ∧ P.part w ≠ P.part u
            then 1 else 0 := sum_parts_eq_sum_base P _
  have hy2 : ∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborOn G S u \ C) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ G.Adj u v ∧ G.Adj u w then 1 else 0 := by
    calc
      ∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborOn G S u \ C) ^ 2
          = ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S,
              if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ G.Adj u v ∧ G.Adj u w
              then 1 else 0 := by
            refine Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun u hu ↦ ?_
            have hpu : P.part u = C := P.part_eq_of_mem hC hu
            have hfil : ∀ x ∈ S, (x ∈ closedNeighborOn G S u \ C) ↔
                P.part x ≠ P.part u ∧ G.Adj u x := by
              intro x hxS
              rw [Finset.mem_sdiff, mem_closedNeighborOn, hpu]
              have hpx : P.part x = C ↔ x ∈ C := P.part_eq_iff_mem hC
              by_cases hxu : x = u
              · subst hxu; simp [hu, hpx]
              · simp [hxS, hxu, hpx, and_comm]
            have hcard : #(closedNeighborOn G S u \ C) =
                ∑ x ∈ S, if x ∈ closedNeighborOn G S u \ C then 1 else 0 := by
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext x
              simp only [Finset.mem_filter]
              exact ⟨fun hx ↦ ⟨closedNeighborOn_subset (Finset.mem_sdiff.mp hx).1, hx⟩,
                fun h ↦ h.2⟩
            rw [sq, hcard, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            simp only [hfil v hv, hfil w hw]
            by_cases h1 : P.part v ≠ P.part u <;> by_cases h2 : G.Adj u v <;>
              by_cases h3 : P.part w ≠ P.part u <;> by_cases h4 : G.Adj u w <;>
              simp [h1, h2, h3, h4]
      _ = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
            if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ G.Adj u v ∧ G.Adj u w
            then 1 else 0 := sum_parts_eq_sum_base P _
  -- Symmetrize both sides over cyclic rotations `(u, v, w), (v, w, u), (w, u, v)`.
  let A : V → V → V → ℕ := fun u v w ↦
    if isBadTri G u v w ∧ P.part v ≠ P.part u ∧ P.part w ≠ P.part u then 1 else 0
  let B : V → V → V → ℕ := fun u v w ↦
    if isBadTri G u v w ∧ G.Adj u v ∧ P.part v = P.part u ∧ P.part w ≠ P.part u then 1 else 0
  let Y : V → V → V → ℕ := fun u v w ↦
    if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ G.Adj u v ∧ G.Adj u w then 1 else 0
  suffices hpt : ∀ u v w : V,
      2 * (A u v w + A v w u + A w u v) ≤
      2 * (B u v w + B v w u + B w u v) + 6 * (Y u v w + Y v w u + Y w u v) by
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ S) ↦
      Finset.sum_le_sum fun v (_ : v ∈ S) ↦
        Finset.sum_le_sum fun w (_ : w ∈ S) ↦ hpt u v w
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [← sum_rot3 S A, ← sum_rot3 S B, ← sum_rot3 S Y] at hsum
    rw [hr1s1, hr2, hy2]
    have hA : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, A u v w =
        ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
          if isBadTri G u v w ∧ P.part v ≠ P.part u ∧ P.part w ≠ P.part u then 1 else 0 := rfl
    have hB : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, B u v w =
        ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
          if isBadTri G u v w ∧ G.Adj u v ∧ P.part v = P.part u ∧ P.part w ≠ P.part u
          then 1 else 0 := rfl
    have hY : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, Y u v w =
        ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
          if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ G.Adj u v ∧ G.Adj u w
          then 1 else 0 := rfl
    omega
  intro u v w
  by_cases hb : isBadTri G u v w
  · have hb2 : isBadTri G v w u := (isBadTri_rot G u v w).mp hb
    have hb3 : isBadTri G w u v := (isBadTri_rot G v w u).mp hb2
    have hbt : boolBadTri (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u)) = true :=
      (isBadTri_iff_boolBadTri G hb.1 hb.2.1 hb.2.2.1).mp hb
    have hbool : ∀ b1 b2 b3 p1 p2 p3 : Bool,
        boolBadTri b1 b2 b3 = true →
        ((!(p1 && p2) || p3) && (!(p2 && p3) || p1) && (!(p3 && p1) || p2)) = true →
        2 * ((if (!p1 && !p3) = true then 1 else 0) +
             (if (!p2 && !p1) = true then 1 else 0) +
             (if (!p3 && !p2) = true then 1 else 0)) ≤
        2 * ((if (b1 && p1 && !p3) = true then 1 else 0) +
             (if (b2 && p2 && !p1) = true then 1 else 0) +
             (if (b3 && p3 && !p2) = true then 1 else 0)) +
        6 * ((if (!p1 && !p3 && b1 && b3) = true then 1 else 0) +
             (if (!p2 && !p1 && b2 && b1) = true then 1 else 0) +
             (if (!p3 && !p2 && b3 && b2) = true then 1 else 0)) := by decide
    have hspec := hbool (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u))
      (decide (P.part u = P.part v)) (decide (P.part v = P.part w))
      (decide (P.part w = P.part u)) hbt (bool_eq_trans3 (P.part u) (P.part v) (P.part w))
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, and_assoc] at hspec
    have hn1 : (P.part v ≠ P.part u) ↔ P.part u ≠ P.part v := ne_comm
    have hn2 : (P.part w ≠ P.part v) ↔ P.part v ≠ P.part w := ne_comm
    have hn3 : (P.part u ≠ P.part w) ↔ P.part w ≠ P.part u := ne_comm
    have hq1 : (P.part v = P.part u) ↔ P.part u = P.part v := eq_comm
    have hq2 : (P.part w = P.part v) ↔ P.part v = P.part w := eq_comm
    have hq3 : (P.part u = P.part w) ↔ P.part w = P.part u := eq_comm
    have he1 : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
    have he2 : G.Adj w v ↔ G.Adj v w := G.adj_comm w v
    have he3 : G.Adj u w ↔ G.Adj w u := G.adj_comm u w
    simp only [A, B, Y, hb, hb2, hb3, true_and, hn1, hn2, hn3, hq1, hq2, hq3, he1, he2, he3]
    exact hspec
  · have hb2 : ¬ isBadTri G v w u := fun h ↦ hb ((isBadTri_rot G u v w).mpr h)
    have hb3 : ¬ isBadTri G w u v := fun h ↦ hb2 ((isBadTri_rot G v w u).mpr h)
    simp [A, B, hb, hb2, hb3]

/-- **Claim `clm:r1r2r3-bound-r2c` (L414)**:
`r_2^{++-} + s_2^{-++} ≤ ∑_{C ∈ P} ∑_{u ∈ C} (4 |C| |N(u) \ C| + 2 |C \ N(u)| |N(u) \ C|)`. -/
theorem clm_r1r2r3_bound_r2c (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    r2PPM G S P + s2MPP G S P ≤
      ∑ C ∈ P.parts, ∑ u ∈ C,
        (4 * #C * #(closedNeighborOn G S u \ C) +
         2 * #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C)) := by
  unfold r2PPM s2MPP
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun C hC ↦ ?_
  rw [mul_add]
  have h1 : 2 * (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C,
        if isBadTri G u v w ∧ G.Adj u v then 1 else 0) ≤
      ∑ u ∈ C, 4 * #C * #(closedNeighborOn G S u \ C) := by
    have hsplit : ∀ u ∈ C, ∀ v ∈ C, ∀ w ∈ S \ C,
        (if isBadTri G u v w ∧ G.Adj u v then 1 else 0) ≤
        (if G.Adj u w then 1 else 0) + (if G.Adj v w then 1 else 0) := by
      intro u _ v _ w _
      by_cases h : isBadTri G u v w ∧ G.Adj u v
      · rcases h.1.2.2.2 with ⟨_, e2, _⟩ | ⟨_, _, e3⟩ | ⟨e1, _, _⟩
        · simp [h, e2]
        · simp [h, e3.symm]
        · exact absurd h.2 e1
      · simp [h]
    have hsum := Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
      Finset.sum_le_sum fun w hw ↦ hsplit u hu v hv w hw
    simp_rw [Finset.sum_add_distrib] at hsum
    have hA : ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, (if G.Adj u w then 1 else 0) =
        ∑ u ∈ C, #C * #(closedNeighborOn G S u \ C) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.sum_const, smul_eq_mul]
      congr 1
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_closedNeighborOn]
      constructor
      · rintro ⟨⟨hwS, hwC⟩, hadj⟩
        exact ⟨⟨hwS, Or.inr hadj⟩, hwC⟩
      · rintro ⟨⟨hwS, hwu | hadj⟩, hwC⟩
        · exact absurd (hwu ▸ hu) hwC
        · exact ⟨⟨hwS, hwC⟩, hadj⟩
    have hB : ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, (if G.Adj v w then 1 else 0) =
        ∑ u ∈ C, #C * #(closedNeighborOn G S u \ C) := by
      rw [Finset.sum_comm, hA]
    rw [hA, hB] at hsum
    calc
      2 * (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, if isBadTri G u v w ∧ G.Adj u v then 1 else 0)
          ≤ 2 * ((∑ u ∈ C, #C * #(closedNeighborOn G S u \ C)) +
              (∑ u ∈ C, #C * #(closedNeighborOn G S u \ C))) := Nat.mul_le_mul_left 2 hsum
      _ = ∑ u ∈ C, 4 * #C * #(closedNeighborOn G S u \ C) := by
            rw [← two_mul, ← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
  have h2 : 2 * (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C,
        if isBadTri G u v w ∧ ¬ G.Adj u v then 1 else 0) ≤
      ∑ u ∈ C, 2 * #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C) := by
    have hpt : ∀ u ∈ C, ∀ v ∈ C, ∀ w ∈ S \ C,
        (if isBadTri G u v w ∧ ¬ G.Adj u v then 1 else 0) ≤
        if v ∈ C \ closedNeighborOn G S u ∧ w ∈ closedNeighborOn G S u \ C then 1 else 0 := by
      intro u hu v hv w hw
      by_cases h : isBadTri G u v w ∧ ¬ G.Adj u v
      · have ⟨⟨huv, _, _, hedges⟩, hnadj⟩ := h
        rcases hedges with ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨_, _, e3⟩
        · exact absurd e1 hnadj
        · exact absurd e1 hnadj
        · have hv_mem : v ∈ C \ closedNeighborOn G S u := by
            rw [Finset.mem_sdiff, mem_closedNeighborOn]
            exact ⟨hv, fun hm ↦ hm.2.elim huv.symm hnadj⟩
          have hw_mem : w ∈ closedNeighborOn G S u \ C := by
            rw [Finset.mem_sdiff, mem_closedNeighborOn]
            exact ⟨⟨(Finset.mem_sdiff.mp hw).1, Or.inr e3.symm⟩, (Finset.mem_sdiff.mp hw).2⟩
          simp [h, hv_mem, hw_mem]
      · simp [h]
    have hsum := Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
      Finset.sum_le_sum fun w hw ↦ hpt u hu v hv w hw
    have hR : ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C,
          (if v ∈ C \ closedNeighborOn G S u ∧ w ∈ closedNeighborOn G S u \ C then 1 else 0) =
        ∑ u ∈ C, #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have h1 : ∀ v ∈ C,
          (∑ w ∈ S \ C,
            if v ∈ C \ closedNeighborOn G S u ∧ w ∈ closedNeighborOn G S u \ C then 1 else 0) =
          if v ∈ C \ closedNeighborOn G S u then #(closedNeighborOn G S u \ C) else 0 := by
        intro v _
        split_ifs with hv
        · simp only [hv, true_and, Finset.sum_boole, Nat.cast_id]
          congr 1; ext w
          simp only [Finset.mem_filter, Finset.mem_sdiff, and_iff_right_iff_imp]
          exact fun ⟨hwN, hwC⟩ ↦ ⟨closedNeighborOn_subset hwN, hwC⟩
        · simp [hv]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 2; ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun hv ↦ ⟨(Finset.mem_sdiff.mp hv).1, hv⟩⟩
    rw [hR] at hsum
    calc
      2 * (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, if isBadTri G u v w ∧ ¬ G.Adj u v then 1 else 0)
          ≤ 2 * ∑ u ∈ C, #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C) :=
            Nat.mul_le_mul_left 2 hsum
      _ = ∑ u ∈ C, 2 * #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [Finset.sum_add_distrib]
  linarith

/-- **Claim `clm:r1r2r3-bound-r3c` (L420)**:
`r_3^{++-} ≤ 3 ∑_{C ∈ P} ∑_{u ∈ C} |C| |C \ N(u)|`. -/
theorem clm_r1r2r3_bound_r3c (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    r3PPM G S P ≤ 3 * ∑ C ∈ P.parts, ∑ u ∈ C, #C * #(C \ closedNeighborOn G S u) := by
  unfold r3PPM
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun C hC ↦ ?_
  have hpt : ∀ u ∈ C, ∀ v ∈ C, ∀ w ∈ C,
      (if isBadTri G u v w then 1 else 0) ≤
      (if v ∈ C \ closedNeighborOn G S u then 1 else 0) +
      (if w ∈ C \ closedNeighborOn G S u then 1 else 0) +
      (if w ∈ C \ closedNeighborOn G S v then 1 else 0) := by
    intro u hu v hv w hw
    by_cases h : isBadTri G u v w
    · have ⟨huv, hvw, hwu, hedges⟩ := h
      rcases hedges with ⟨_, _, e3⟩ | ⟨_, e2, _⟩ | ⟨e1, _, _⟩
      · have hw' : w ∈ C \ closedNeighborOn G S u := by
          rw [Finset.mem_sdiff, mem_closedNeighborOn]
          exact ⟨hw, fun hm ↦ hm.2.elim hwu (fun ha ↦ e3 ha.symm)⟩
        simp only [h, hw', ↓reduceIte]; omega
      · have hw' : w ∈ C \ closedNeighborOn G S v := by
          rw [Finset.mem_sdiff, mem_closedNeighborOn]
          exact ⟨hw, fun hm ↦ hm.2.elim hvw.symm e2⟩
        simp only [h, hw', ↓reduceIte]; omega
      · have hv' : v ∈ C \ closedNeighborOn G S u := by
          rw [Finset.mem_sdiff, mem_closedNeighborOn]
          exact ⟨hv, fun hm ↦ hm.2.elim huv.symm e1⟩
        simp only [h, hv', ↓reduceIte]; omega
    · simp [h]
  have hsum := Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
    Finset.sum_le_sum fun w hw ↦ hpt u hu v hv w hw
  simp_rw [Finset.sum_add_distrib] at hsum
  have h1 : ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C, (if v ∈ C \ closedNeighborOn G S u then 1 else 0) =
      ∑ u ∈ C, #C * #(C \ closedNeighborOn G S u) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    calc
      ∑ v ∈ C, ∑ _w ∈ C, (if v ∈ C \ closedNeighborOn G S u then 1 else 0)
          = ∑ v ∈ C, if v ∈ C \ closedNeighborOn G S u then #C else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> simp
      _ = #C * #(C \ closedNeighborOn G S u) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            congr 2; ext v
            simp only [Finset.mem_filter, Finset.mem_sdiff, and_iff_right_iff_imp]
            exact fun hv ↦ hv.1
  have h2 : ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C, (if w ∈ C \ closedNeighborOn G S u then 1 else 0) =
      ∑ u ∈ C, #C * #(C \ closedNeighborOn G S u) := by
    have hsw : ∀ u ∈ C,
        (∑ v ∈ C, ∑ w ∈ C, if w ∈ C \ closedNeighborOn G S u then 1 else 0) =
        ∑ w ∈ C, ∑ v ∈ C, if w ∈ C \ closedNeighborOn G S u then 1 else 0 :=
      fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl hsw, h1]
  have h3 : ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C, (if w ∈ C \ closedNeighborOn G S v then 1 else 0) =
      ∑ u ∈ C, #C * #(C \ closedNeighborOn G S u) := by
    rw [Finset.sum_comm]
    have hsw : ∀ v ∈ C,
        (∑ u ∈ C, ∑ w ∈ C, if w ∈ C \ closedNeighborOn G S v then 1 else 0) =
        ∑ w ∈ C, ∑ u ∈ C, if w ∈ C \ closedNeighborOn G S v then 1 else 0 :=
      fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl hsw, h1]
  rw [h1, h2, h3] at hsum
  omega

/-- **Lemma `lem:r1r2r3-bound` (L400)**:
Upper bound on `a^{++-}` in terms of `|C|`, `|C \ N(u)|`, and `|N(u) \ C|`. -/
theorem r1r2r3_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    aPPM G S P ≤
      ∑ C ∈ P.parts, ∑ u ∈ C,
        (3 * #(closedNeighborOn G S u \ C) ^ 2 +
         6 * #C * #(closedNeighborOn G S u \ C) +
         3 * #C * #(C \ closedNeighborOn G S u) +
         3 * #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C)) := by
  have h1 := clm_r1r2r3_bound_r1c G S P
  have h2 := clm_r1r2r3_bound_r2c G S P
  have h3 := clm_r1r2r3_bound_r3c G S P
  have ha : 2 * aPPM G S P =
      2 * r3PPM G S P + 2 * (r2PPM G S P + s2MPP G S P) + 2 * (r1PPM G S P + s1PMP G S P) := by
    unfold aPPM rPPM; omega
  have hcomb : 2 * aPPM G S P ≤
      2 * r3PPM G S P + 3 * (r2PPM G S P + s2MPP G S P) +
      6 * ∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborOn G S u \ C) ^ 2 := by
    omega
  have hrhs :
      2 * (3 * ∑ C ∈ P.parts, ∑ u ∈ C, #C * #(C \ closedNeighborOn G S u)) +
      3 * (∑ C ∈ P.parts, ∑ u ∈ C,
        (4 * #C * #(closedNeighborOn G S u \ C) +
         2 * #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C))) +
      6 * (∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborOn G S u \ C) ^ 2) =
      2 * ∑ C ∈ P.parts, ∑ u ∈ C,
        (3 * #(closedNeighborOn G S u \ C) ^ 2 +
         6 * #C * #(closedNeighborOn G S u \ C) +
         3 * #C * #(C \ closedNeighborOn G S u) +
         3 * #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  omega

/-- **Repaired Lemma `lem:g-ge-r3` (L430, coefficient `3` instead of `6`)**:
`∑_{C ∈ P} ∑_{u, v, w ∈ C} g(u, v, w) ≥ r_3^{++-} + 3 ∑_{C ∈ P} ∑_{u ∈ C} |C \ N(u)|^2`.
(See `counterexample_g_ge_r3_coeff_six` below showing that the source paper's stated
coefficient `6` fails on `K_7 - K_3`.) -/
theorem g_ge_r3_repaired (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C, amortGOn G P u v w ≥
      r3PPM G S P + 3 * ∑ C ∈ P.parts, ∑ u ∈ C, #(C \ closedNeighborOn G S u) ^ 2 := by
  unfold r3PPM
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun C hC ↦ ?_
  -- Express `∑_{u ∈ C} |C \ N(u)|^2` as a triple sum over `C^3`, and 3-symmetrize.
  let Q : V → V → V → ℕ := fun u v w ↦
    if v ∈ C \ closedNeighborOn G S u ∧ w ∈ C \ closedNeighborOn G S u then 1 else 0
  have hx2 : ∑ u ∈ C, #(C \ closedNeighborOn G S u) ^ 2 =
      ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C, Q u v w := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcard : #(C \ closedNeighborOn G S u) =
        ∑ v ∈ C, if v ∈ C \ closedNeighborOn G S u then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext v
      simp only [Finset.mem_filter]
      exact ⟨fun hv ↦ ⟨(Finset.mem_sdiff.mp hv).1, hv⟩, fun h ↦ h.2⟩
    rw [sq, hcard, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Q]
    by_cases hv : v ∈ C \ closedNeighborOn G S u <;>
      by_cases hw : w ∈ C \ closedNeighborOn G S u <;> simp [hv, hw]
  rw [hx2]
  suffices hpt : ∀ u ∈ C, ∀ v ∈ C, ∀ w ∈ C,
      3 * (if isBadTri G u v w then 1 else 0) + 3 * (Q u v w + Q v w u + Q w u v) ≤
      3 * amortGOn G P u v w by
    have hsum := Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
      Finset.sum_le_sum fun w hw ↦ hpt u hu v hv w hw
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [← sum_rot3 C Q] at hsum
    omega
  intro u hu v hv w hw
  have hpu : P.part u = C := P.part_eq_of_mem hC hu
  have hpv : P.part v = C := P.part_eq_of_mem hC hv
  have hpw : P.part w = C := P.part_eq_of_mem hC hw
  have hQmem : ∀ a ∈ C, ∀ b ∈ C, (b ∈ C \ closedNeighborOn G S a) ↔ a ≠ b ∧ ¬ G.Adj a b := by
    intro a ha b hb
    rw [Finset.mem_sdiff, mem_closedNeighborOn]
    simp only [hb, P.subset hC hb, true_and]
    exact ⟨fun h ↦ ⟨fun heq ↦ h (Or.inl heq.symm), fun hadj ↦ h (Or.inr hadj)⟩,
      fun ⟨hne, hnadj⟩ h ↦ h.elim (fun heq ↦ hne heq.symm) hnadj⟩
  have hQv : Q u v w = if (u ≠ v ∧ ¬ G.Adj u v) ∧ (u ≠ w ∧ ¬ G.Adj u w) then 1 else 0 := by
    simp only [Q, hQmem u hu v hv, hQmem u hu w hw]
  have hQw : Q v w u = if (v ≠ w ∧ ¬ G.Adj v w) ∧ (v ≠ u ∧ ¬ G.Adj v u) then 1 else 0 := by
    simp only [Q, hQmem v hv w hw, hQmem v hv u hu]
  have hQu : Q w u v = if (w ≠ u ∧ ¬ G.Adj w u) ∧ (w ≠ v ∧ ¬ G.Adj w v) then 1 else 0 := by
    simp only [Q, hQmem w hw u hu, hQmem w hw v hv]
  rw [hQv, hQw, hQu]
  by_cases huv : u = v
  · subst huv
    by_cases huw : u = w
    · subst huw; simp [isBadTri_iff, amortGOn_diag]
    · rw [amortGOn_eq_left G P huw]
      simp only [pairDisagree_iff]
      have hnb : ¬ isBadTri G u u w := fun h ↦ h.1 rfl
      by_cases e : G.Adj u w
      · have e' : G.Adj w u := e.symm
        simp [hnb, huw, Ne.symm huw, hpu, hpw, e, e']
      · have e' : ¬ G.Adj w u := fun h ↦ e h.symm
        simp [hnb, huw, Ne.symm huw, hpu, hpw, e, e']
  · by_cases hvw : v = w
    · subst hvw
      rw [amortGOn_eq_right G P huv]
      simp only [pairDisagree_iff]
      have hnb : ¬ isBadTri G u v v := fun h ↦ h.2.1 rfl
      by_cases e : G.Adj u v
      · have e' : G.Adj v u := e.symm
        simp [hnb, huv, Ne.symm huv, hpu, hpv, e, e']
      · have e' : ¬ G.Adj v u := fun h ↦ e h.symm
        simp [hnb, huv, Ne.symm huv, hpu, hpv, e, e']
    · by_cases hwu : w = u
      · subst hwu
        rw [amortGOn_eq_ends G P huv]
        simp only [pairDisagree_iff]
        have hnb : ¬ isBadTri G w v w := fun h ↦ h.2.2.1 rfl
        by_cases e : G.Adj w v
        · have e' : G.Adj v w := e.symm
          simp [hnb, huv, Ne.symm huv, hpu, hpv, e, e']
        · have e' : ¬ G.Adj v w := fun h ↦ e h.symm
          simp [hnb, huv, Ne.symm huv, hpu, hpv, e, e']
      · simp only [isBadTri_iff_boolBadTri G huv hvw hwu, amortGOn_distinct_eq_bool G P huv hvw hwu]
        have hp1 : decide (P.part u = P.part v) = true := by simp [hpu, hpv]
        have hp2 : decide (P.part v = P.part w) = true := by simp [hpv, hpw]
        have hp3 : decide (P.part w = P.part u) = true := by simp [hpw, hpu]
        rw [hp1, hp2, hp3]
        have hQ1 : (if (u ≠ v ∧ ¬ G.Adj u v) ∧ (u ≠ w ∧ ¬ G.Adj u w) then 1 else 0) =
            if !decide (G.Adj u v) && !decide (G.Adj w u) then 1 else 0 := by
          refine if_congr ?_ rfl rfl
          rw [G.adj_comm u w]; simp [huv, Ne.symm hwu]
        have hQ2 : (if (v ≠ w ∧ ¬ G.Adj v w) ∧ (v ≠ u ∧ ¬ G.Adj v u) then 1 else 0) =
            if !decide (G.Adj v w) && !decide (G.Adj u v) then 1 else 0 := by
          refine if_congr ?_ rfl rfl
          rw [G.adj_comm v u]; simp [hvw, Ne.symm huv]
        have hQ3 : (if (w ≠ u ∧ ¬ G.Adj w u) ∧ (w ≠ v ∧ ¬ G.Adj w v) then 1 else 0) =
            if !decide (G.Adj w u) && !decide (G.Adj v w) then 1 else 0 := by
          refine if_congr ?_ rfl rfl
          rw [G.adj_comm w v]; simp [hwu, Ne.symm hvw]
        rw [hQ1, hQ2, hQ3]
        have hbool : ∀ b1 b2 b3 : Bool,
            3 * (if boolBadTri b1 b2 b3 = true then 1 else 0) +
            3 * ((if (!b1 && !b3) = true then 1 else 0) +
                 (if (!b2 && !b1) = true then 1 else 0) +
                 (if (!b3 && !b2) = true then 1 else 0)) ≤
            3 * boolAmortG b1 b2 b3 true true true := by decide
        exact hbool (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u))

/-- **Lemma `lem:g-ge-r2` (L440)**:
Lower bound on `2 ∑_{C ∈ P} ∑_{u, v ∈ C} ∑_{w ∈ S \ C} g(u, v, w)` in terms of `r_2^{++-}`,
`s_2^{-++}`, and `|C \ N(u)| |N(u) \ C|`. -/
theorem g_ge_r2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    2 * ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, amortGOn G P u v w ≥
      r2PPM G S P + s2MPP G S P +
        4 * ∑ C ∈ P.parts, ∑ u ∈ C,
          #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C) := by
  unfold r2PPM s2MPP
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun C hC ↦ ?_
  have hxy : ∑ u ∈ C, #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C) =
      ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C,
        if v ∈ C \ closedNeighborOn G S u ∧ w ∈ closedNeighborOn G S u \ C then 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have h1 : ∀ v ∈ C,
        (∑ w ∈ S \ C,
          if v ∈ C \ closedNeighborOn G S u ∧ w ∈ closedNeighborOn G S u \ C then 1 else 0) =
        if v ∈ C \ closedNeighborOn G S u then #(closedNeighborOn G S u \ C) else 0 := by
      intro v _
      split_ifs with hv
      · simp only [hv, true_and, Finset.sum_boole, Nat.cast_id]
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_sdiff, and_iff_right_iff_imp]
        exact fun ⟨hwN, hwC⟩ ↦ ⟨closedNeighborOn_subset hwN, hwC⟩
      · simp [hv]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 2; ext v
    simp only [Finset.mem_filter]
    exact ⟨fun hv ↦ ⟨(Finset.mem_sdiff.mp hv).1, hv⟩, fun h ↦ h.2⟩
  rw [hxy]
  -- Symmetrize over swapping `(u, v)` inside `C`.
  let M : V → V → V → ℕ := fun u v w ↦
    if v ∈ C \ closedNeighborOn G S u ∧ w ∈ closedNeighborOn G S u \ C then 1 else 0
  have hswap : 2 * (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, M u v w) =
      ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, (M u v w + M v u w) := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, M v u w =
        ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, M u v w := Finset.sum_comm
    rw [h1]; ring
  suffices hpt : ∀ u ∈ C, ∀ v ∈ C, ∀ w ∈ S \ C,
      2 * ((if isBadTri G u v w ∧ G.Adj u v then 1 else 0) +
           (if isBadTri G u v w ∧ ¬ G.Adj u v then 1 else 0)) +
      2 * (M u v w + M v u w) ≤ 2 * amortGOn G P u v w by
    have hsum := Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
      Finset.sum_le_sum fun w hw ↦ hpt u hu v hv w hw
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [← hswap] at hsum
    simp_rw [Finset.sum_add_distrib] at hsum
    have hM_def : ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, M u v w =
        ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C,
          if v ∈ C \ closedNeighborOn G S u ∧ w ∈ closedNeighborOn G S u \ C then 1 else 0 := rfl
    omega
  intro u hu v hv w hw
  have hpu : P.part u = C := P.part_eq_of_mem hC hu
  have hpv : P.part v = C := P.part_eq_of_mem hC hv
  have hpw : P.part w ≠ C := fun h ↦
    (Finset.mem_sdiff.mp hw).2 (h ▸ P.mem_part (Finset.mem_sdiff.mp hw).1)
  have huw : u ≠ w := fun h ↦ (Finset.mem_sdiff.mp hw).2 (h ▸ hu)
  have hvw : v ≠ w := fun h ↦ (Finset.mem_sdiff.mp hw).2 (h ▸ hv)
  have hM : ∀ a ∈ C, ∀ b ∈ C,
      M a b w = if a ≠ b ∧ ¬ G.Adj a b ∧ G.Adj a w then 1 else 0 := by
    intro a ha b hb
    simp only [M, Finset.mem_sdiff, mem_closedNeighborOn, hb, P.subset hC hb, true_and,
      (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2, not_false_eq_true, and_true]
    have haw : w ≠ a := fun h ↦ (Finset.mem_sdiff.mp hw).2 (h ▸ ha)
    refine if_congr ?_ rfl rfl
    simp only [haw, false_or]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun heq ↦ h1 (Or.inl heq.symm), fun hadj ↦ h1 (Or.inr hadj), h2⟩,
      fun ⟨hne, hnadj, hadj⟩ ↦ ⟨fun h ↦ h.elim (fun heq ↦ hne heq.symm) hnadj, hadj⟩⟩
  rw [hM u hu v hv, hM v hv u hu]
  by_cases huv : u = v
  · subst huv
    have hnb : ¬ isBadTri G u u w := fun h ↦ h.1 rfl
    simp [hnb]
  · have hwu : w ≠ u := huw.symm
    simp only [isBadTri_iff_boolBadTri G huv hvw hwu, amortGOn_distinct_eq_bool G P huv hvw hwu]
    have hp1 : decide (P.part u = P.part v) = true := by simp [hpu, hpv]
    have hp2 : decide (P.part v = P.part w) = false := by
      simp [hpv, Ne.symm hpw]
    have hp3 : decide (P.part w = P.part u) = false := by
      simp [hpu, hpw]
    rw [hp1, hp2, hp3]
    have hT1 : (if boolBadTri (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u)) =
          true ∧ G.Adj u v then 1 else 0) =
        if (boolBadTri (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u)) &&
          decide (G.Adj u v)) = true then 1 else 0 := by
      refine if_congr ?_ rfl rfl; simp
    have hT2 : (if boolBadTri (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u)) =
          true ∧ ¬ G.Adj u v then 1 else 0) =
        if (boolBadTri (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u)) &&
          !decide (G.Adj u v)) = true then 1 else 0 := by
      refine if_congr ?_ rfl rfl; simp
    have hM1 : (if u ≠ v ∧ ¬ G.Adj u v ∧ G.Adj u w then 1 else 0) =
        if (!decide (G.Adj u v) && decide (G.Adj w u)) = true then 1 else 0 := by
      refine if_congr ?_ rfl rfl; rw [G.adj_comm u w]; simp [huv]
    have hM2 : (if v ≠ u ∧ ¬ G.Adj v u ∧ G.Adj v w then 1 else 0) =
        if (!decide (G.Adj u v) && decide (G.Adj v w)) = true then 1 else 0 := by
      refine if_congr ?_ rfl rfl; rw [G.adj_comm v u]; simp [Ne.symm huv]
    rw [hT1, hT2, hM1, hM2]
    have hbool : ∀ b1 b2 b3 : Bool,
        2 * ((if (boolBadTri b1 b2 b3 && b1) = true then 1 else 0) +
             (if (boolBadTri b1 b2 b3 && !b1) = true then 1 else 0)) +
        2 * ((if (!b1 && b3) = true then 1 else 0) +
             (if (!b1 && b2) = true then 1 else 0)) ≤
        2 * boolAmortG b1 b2 b3 true false false := by decide
    exact hbool (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u))

/-- **Lemma `lem:g-ge-r1` (L451)**:
Lower bound on `∑_{C ∈ P} ∑_{u ∈ C} ∑_{v, w ∈ S \ C} g(u, v, w)` in terms of `r_1^{++-}`,
`s_1^{+-+}`, and `|N(u) \ C|^2`. -/
theorem g_ge_r1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C, amortGOn G P u v w ≥
      r1PPM G S P + s1PMP G S P +
        2 * ∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborOn G S u \ C) ^ 2 := by
  -- Express every term as a triple sum over `S^3` and 3-symmetrize!
  have hLHS : ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C, amortGOn G P u v w =
      ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if P.part v ≠ P.part u ∧ P.part w ≠ P.part u then amortGOn G P u v w else 0 := by
    calc
      ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C, amortGOn G P u v w
          = ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S,
              if P.part v ≠ P.part u ∧ P.part w ≠ P.part u then amortGOn G P u v w else 0 := by
            refine Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun u hu ↦ ?_
            have hpu : P.part u = C := P.part_eq_of_mem hC hu
            calc
              ∑ v ∈ S \ C, ∑ w ∈ S \ C, amortGOn G P u v w
                  = ∑ v ∈ S \ C, ∑ w ∈ S,
                      if P.part v ≠ P.part u ∧ P.part w ≠ P.part u
                      then amortGOn G P u v w else 0 := by
                    refine Finset.sum_congr rfl fun v hv ↦ ?_
                    have hpv : P.part v ≠ C := fun h ↦
                      (Finset.mem_sdiff.mp hv).2 (h ▸ P.mem_part (Finset.mem_sdiff.mp hv).1)
                    calc
                      ∑ w ∈ S \ C, amortGOn G P u v w
                          = ∑ w ∈ S \ C,
                              if P.part v ≠ P.part u ∧ P.part w ≠ P.part u
                              then amortGOn G P u v w else 0 := by
                            refine Finset.sum_congr rfl fun w hw ↦ ?_
                            have hpw : P.part w ≠ C := fun h ↦
                              (Finset.mem_sdiff.mp hw).2 (h ▸ P.mem_part (Finset.mem_sdiff.mp hw).1)
                            simp [hpu, hpv, hpw]
                      _ = ∑ w ∈ S,
                            if P.part v ≠ P.part u ∧ P.part w ≠ P.part u
                            then amortGOn G P u v w else 0 := by
                            refine Finset.sum_subset sdiff_subset fun w hwS hw_not ↦ ?_
                            have hwC : w ∈ C := by
                              by_contra h; exact hw_not (Finset.mem_sdiff.mpr ⟨hwS, h⟩)
                            simp [hpu, P.part_eq_of_mem hC hwC]
              _ = ∑ v ∈ S, ∑ w ∈ S,
                    if P.part v ≠ P.part u ∧ P.part w ≠ P.part u
                    then amortGOn G P u v w else 0 := by
                    refine Finset.sum_subset sdiff_subset fun v hvS hv_not ↦ ?_
                    have hvC : v ∈ C := by
                      by_contra h; exact hv_not (Finset.mem_sdiff.mpr ⟨hvS, h⟩)
                    refine Finset.sum_eq_zero fun w _ ↦ ?_
                    simp [hpu, P.part_eq_of_mem hC hvC]
      _ = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
            if P.part v ≠ P.part u ∧ P.part w ≠ P.part u then amortGOn G P u v w else 0 :=
            sum_parts_eq_sum_base P _
  have hr1s1 : r1PPM G S P + s1PMP G S P =
      ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ isBadTri G u v w then 1 else 0 := by
    unfold r1PPM s1PMP
    simp_rw [← Finset.sum_add_distrib]
    calc
      ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C,
          ((if isBadTri G u v w ∧ G.Adj v w then 1 else 0) +
           (if isBadTri G u v w ∧ ¬ G.Adj v w then 1 else 0))
          = ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C,
              if isBadTri G u v w then 1 else 0 := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun u _ ↦
              Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
            by_cases h1 : isBadTri G u v w <;> by_cases h2 : G.Adj v w <;> simp [h1, h2]
      _ = ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S,
            if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ isBadTri G u v w then 1 else 0 := by
            refine Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun u hu ↦ ?_
            have hpu : P.part u = C := P.part_eq_of_mem hC hu
            calc
              ∑ v ∈ S \ C, ∑ w ∈ S \ C, (if isBadTri G u v w then 1 else 0)
                  = ∑ v ∈ S \ C, ∑ w ∈ S,
                      if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ isBadTri G u v w
                      then 1 else 0 := by
                    refine Finset.sum_congr rfl fun v hv ↦ ?_
                    have hpv : P.part v ≠ C := fun h ↦
                      (Finset.mem_sdiff.mp hv).2 (h ▸ P.mem_part (Finset.mem_sdiff.mp hv).1)
                    calc
                      ∑ w ∈ S \ C, (if isBadTri G u v w then 1 else 0)
                          = ∑ w ∈ S \ C,
                              if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ isBadTri G u v w
                              then 1 else 0 := by
                            refine Finset.sum_congr rfl fun w hw ↦ ?_
                            have hpw : P.part w ≠ C := fun h ↦
                              (Finset.mem_sdiff.mp hw).2 (h ▸ P.mem_part (Finset.mem_sdiff.mp hw).1)
                            simp [hpu, hpv, hpw]
                      _ = ∑ w ∈ S,
                            if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ isBadTri G u v w
                            then 1 else 0 := by
                            refine Finset.sum_subset sdiff_subset fun w hwS hw_not ↦ ?_
                            have hwC : w ∈ C := by
                              by_contra h; exact hw_not (Finset.mem_sdiff.mpr ⟨hwS, h⟩)
                            simp [hpu, P.part_eq_of_mem hC hwC]
              _ = ∑ v ∈ S, ∑ w ∈ S,
                    if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ isBadTri G u v w
                    then 1 else 0 := by
                    refine Finset.sum_subset sdiff_subset fun v hvS hv_not ↦ ?_
                    have hvC : v ∈ C := by
                      by_contra h; exact hv_not (Finset.mem_sdiff.mpr ⟨hvS, h⟩)
                    refine Finset.sum_eq_zero fun w _ ↦ ?_
                    simp [hpu, P.part_eq_of_mem hC hvC]
      _ = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
            if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ isBadTri G u v w then 1 else 0 :=
            sum_parts_eq_sum_base P _
  have hy2 : ∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborOn G S u \ C) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ G.Adj u v ∧ G.Adj u w then 1 else 0 := by
    calc
      ∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborOn G S u \ C) ^ 2
          = ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S,
              if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ G.Adj u v ∧ G.Adj u w
              then 1 else 0 := by
            refine Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun u hu ↦ ?_
            have hpu : P.part u = C := P.part_eq_of_mem hC hu
            have hfil : ∀ x ∈ S, (x ∈ closedNeighborOn G S u \ C) ↔
                P.part x ≠ P.part u ∧ G.Adj u x := by
              intro x hxS
              rw [Finset.mem_sdiff, mem_closedNeighborOn, hpu]
              have hpx : P.part x = C ↔ x ∈ C := P.part_eq_iff_mem hC
              by_cases hxu : x = u
              · subst hxu; simp [hu, hpx]
              · simp [hxS, hxu, hpx, and_comm]
            have hcard : #(closedNeighborOn G S u \ C) =
                ∑ x ∈ S, if x ∈ closedNeighborOn G S u \ C then 1 else 0 := by
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext x
              simp only [Finset.mem_filter]
              exact ⟨fun hx ↦ ⟨closedNeighborOn_subset (Finset.mem_sdiff.mp hx).1, hx⟩,
                fun h ↦ h.2⟩
            rw [sq, hcard, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            simp only [hfil v hv, hfil w hw]
            by_cases h1 : P.part v ≠ P.part u <;> by_cases h2 : G.Adj u v <;>
              by_cases h3 : P.part w ≠ P.part u <;> by_cases h4 : G.Adj u w <;>
              simp [h1, h2, h3, h4]
      _ = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
            if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ G.Adj u v ∧ G.Adj u w
            then 1 else 0 := sum_parts_eq_sum_base P _
  rw [hLHS, hr1s1, hy2]
  let L : V → V → V → ℕ := fun u v w ↦
    if P.part v ≠ P.part u ∧ P.part w ≠ P.part u then amortGOn G P u v w else 0
  let R : V → V → V → ℕ := fun u v w ↦
    (if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ isBadTri G u v w then 1 else 0) +
    2 * (if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ G.Adj u v ∧ G.Adj u w then 1 else 0)
  suffices hpt : ∀ u v w : V,
      R u v w + R v w u + R w u v ≤ L u v w + L v w u + L w u v by
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ S) ↦
      Finset.sum_le_sum fun v (_ : v ∈ S) ↦
        Finset.sum_le_sum fun w (_ : w ∈ S) ↦ hpt u v w
    have hRrot := sum_rot3 S R
    have hLrot := sum_rot3 S L
    simp_rw [Finset.sum_add_distrib] at hsum hRrot hLrot
    have hR_exp : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, R u v w =
        (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
          if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ isBadTri G u v w then 1 else 0) +
        2 * (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
          if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧ G.Adj u v ∧ G.Adj u w
          then 1 else 0) := by
      simp only [R, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hL_exp : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, L u v w =
        ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
          if P.part v ≠ P.part u ∧ P.part w ≠ P.part u then amortGOn G P u v w else 0 := rfl
    omega
  intro u v w
  by_cases huv : u = v
  · subst huv
    by_cases huw : u = w
    · subst huw; simp [R, L]
    · have hnb3 : ¬ isBadTri G w u u := fun h ↦ h.2.1 rfl
      by_cases p : P.part u = P.part w
      · simp [R, L, p]
      · rw [show L w u u = amortGOn G P w u u by simp [L, p]]
        rw [amortGOn_eq_right G P (Ne.symm huw)]
        simp only [pairDisagree_iff]
        by_cases e : G.Adj w u
        · simp [R, L, hnb3, Ne.symm huw, p, Ne.symm p, e]
        · simp [R, L, hnb3, Ne.symm huw, p, Ne.symm p, e]
  · by_cases hvw : v = w
    · subst hvw
      have hnb1 : ¬ isBadTri G u v v := fun h ↦ h.2.1 rfl
      by_cases p : P.part v = P.part u
      · simp [R, L, p]
      · rw [show L u v v = amortGOn G P u v v by simp [L, p]]
        rw [amortGOn_eq_right G P huv]
        simp only [pairDisagree_iff]
        by_cases e : G.Adj u v
        · simp [R, L, hnb1, huv, p, Ne.symm p, e]
        · simp [R, L, hnb1, huv, p, Ne.symm p, e]
    · by_cases hwu : w = u
      · subst hwu
        have hnb2 : ¬ isBadTri G v w w := fun h ↦ h.2.1 rfl
        by_cases p : P.part w = P.part v
        · simp [R, L, p]
        · rw [show L v w w = amortGOn G P v w w by simp [L, p]]
          rw [amortGOn_eq_right G P (Ne.symm huv)]
          simp only [pairDisagree_iff]
          by_cases e : G.Adj v w
          · simp [R, L, hnb2, Ne.symm huv, p, Ne.symm p, e]
          · simp [R, L, hnb2, Ne.symm huv, p, Ne.symm p, e]
      · have hrotG1 : amortGOn G P v w u = amortGOn G P u v w := (amortGOn_rot G P u v w).symm
        have hrotG2 : amortGOn G P w u v = amortGOn G P u v w :=
          (amortGOn_rot G P v w u).symm.trans hrotG1
        have hrotB1 : isBadTri G v w u ↔ isBadTri G u v w := (isBadTri_rot G u v w).symm
        have hrotB2 : isBadTri G w u v ↔ isBadTri G u v w :=
          (isBadTri_rot G v w u).symm.trans hrotB1
        simp only [R, L, hrotG1, hrotG2, hrotB1, hrotB2,
          isBadTri_iff_boolBadTri G huv hvw hwu, amortGOn_distinct_eq_bool G P huv hvw hwu]
        have hbool : ∀ b1 b2 b3 p1 p2 p3 : Bool,
            ((!(p1 && p2) || p3) && (!(p2 && p3) || p1) && (!(p3 && p1) || p2)) = true →
            ((if (!p1 && !p3 && boolBadTri b1 b2 b3) = true then 1 else 0) +
             2 * (if (!p1 && !p3 && b1 && b3) = true then 1 else 0)) +
            ((if (!p2 && !p1 && boolBadTri b1 b2 b3) = true then 1 else 0) +
             2 * (if (!p2 && !p1 && b2 && b1) = true then 1 else 0)) +
            ((if (!p3 && !p2 && boolBadTri b1 b2 b3) = true then 1 else 0) +
             2 * (if (!p3 && !p2 && b3 && b2) = true then 1 else 0)) ≤
            (if (!p1 && !p3) = true then boolAmortG b1 b2 b3 p1 p2 p3 else 0) +
            (if (!p2 && !p1) = true then boolAmortG b1 b2 b3 p1 p2 p3 else 0) +
            (if (!p3 && !p2) = true then boolAmortG b1 b2 b3 p1 p2 p3 else 0) := by decide
        have hspec := hbool (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u))
          (decide (P.part u = P.part v)) (decide (P.part v = P.part w))
          (decide (P.part w = P.part u)) (bool_eq_trans3 (P.part u) (P.part v) (P.part w))
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, and_assoc] at hspec
        have hn1 : (P.part v ≠ P.part u) ↔ P.part u ≠ P.part v := ne_comm
        have hn2 : (P.part w ≠ P.part v) ↔ P.part v ≠ P.part w := ne_comm
        have hn3 : (P.part u ≠ P.part w) ↔ P.part w ≠ P.part u := ne_comm
        have he1 : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
        have he2 : G.Adj w v ↔ G.Adj v w := G.adj_comm w v
        have he3 : G.Adj u w ↔ G.Adj w u := G.adj_comm u w
        simp only [hn1, hn2, hn3, he1, he2, he3]
        exact hspec

/-- Partition of `∑_{u, v, w ∈ S} amortGOn G P u v w` into the three blocks of
Figure `tab:costs-and-amortisation`. -/
theorem sum_amortGOn_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, amortGOn G P u v w) =
      (∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C, amortGOn G P u v w) +
      2 * (∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, amortGOn G P u v w) +
      (∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C, amortGOn G P u v w) := by
  have h1 : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, amortGOn G P u v w =
      ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S, amortGOn G P u v w := by
    calc
      ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, amortGOn G P u v w
          = ∑ u ∈ P.parts.biUnion id, ∑ v ∈ S, ∑ w ∈ S, amortGOn G P u v w :=
            Finset.sum_congr P.biUnion_parts.symm fun _ _ ↦ rfl
      _ = ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S, amortGOn G P u v w :=
            Finset.sum_biUnion P.supIndep.pairwiseDisjoint
  rw [h1]
  have hC : ∀ C ∈ P.parts,
      (∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S, amortGOn G P u v w) =
      (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C, amortGOn G P u v w) +
      2 * (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, amortGOn G P u v w) +
      (∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C, amortGOn G P u v w) := by
    intro C hC
    have hCS : C ⊆ S := P.subset hC
    have hinner : ∀ u ∈ C,
        (∑ v ∈ S, ∑ w ∈ S, amortGOn G P u v w) =
        (∑ v ∈ C, ∑ w ∈ C, amortGOn G P u v w) +
        (∑ v ∈ C, ∑ w ∈ S \ C, amortGOn G P u v w) +
        (∑ v ∈ S \ C, ∑ w ∈ C, amortGOn G P u v w) +
        (∑ v ∈ S \ C, ∑ w ∈ S \ C, amortGOn G P u v w) := by
      intro u _
      rw [← Finset.sum_sdiff hCS]
      have hA : ∑ v ∈ S \ C, ∑ w ∈ S, amortGOn G P u v w =
          (∑ v ∈ S \ C, ∑ w ∈ S \ C, amortGOn G P u v w) +
          (∑ v ∈ S \ C, ∑ w ∈ C, amortGOn G P u v w) := by
        simp_rw [← Finset.sum_sdiff hCS, Finset.sum_add_distrib]
      have hB : ∑ v ∈ C, ∑ w ∈ S, amortGOn G P u v w =
          (∑ v ∈ C, ∑ w ∈ S \ C, amortGOn G P u v w) +
          (∑ v ∈ C, ∑ w ∈ C, amortGOn G P u v w) := by
        simp_rw [← Finset.sum_sdiff hCS, Finset.sum_add_distrib]
      rw [hA, hB]; ring
    have hsym : ∀ u ∈ C,
        (∑ v ∈ S \ C, ∑ w ∈ C, amortGOn G P u v w) =
        (∑ v ∈ C, ∑ w ∈ S \ C, amortGOn G P u v w) := by
      intro u _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦
        amortGOn_swap_vw G P u w v
    calc
      ∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S, amortGOn G P u v w
          = ∑ u ∈ C, ((∑ v ∈ C, ∑ w ∈ C, amortGOn G P u v w) +
              (∑ v ∈ C, ∑ w ∈ S \ C, amortGOn G P u v w) +
              (∑ v ∈ S \ C, ∑ w ∈ C, amortGOn G P u v w) +
              (∑ v ∈ S \ C, ∑ w ∈ S \ C, amortGOn G P u v w)) := Finset.sum_congr rfl hinner
      _ = (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C, amortGOn G P u v w) +
          2 * (∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ S \ C, amortGOn G P u v w) +
          (∑ u ∈ C, ∑ v ∈ S \ C, ∑ w ∈ S \ C, amortGOn G P u v w) := by
            simp_rw [Finset.sum_add_distrib]
            have h := Finset.sum_congr rfl hsym
            omega
  rw [Finset.sum_congr rfl hC]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Strengthened symmetric global lower bound on `∑ g(u, v, w)`:
`∑_{u, v, w ∈ S} g(u, v, w) ≥ a^{++-} + ∑_{C ∈ P} ∑_{u ∈ C} (3 x_u^2 + 3 x_u y_u + 3 y_u^2)`. -/
theorem sum_g_ge_a_add_three_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, amortGOn G P u v w ≥
      aPPM G S P +
        ∑ C ∈ P.parts, ∑ u ∈ C,
          (3 * #(C \ closedNeighborOn G S u) ^ 2 +
           3 * #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C) +
           3 * #(closedNeighborOn G S u \ C) ^ 2) := by
  rw [aPPM_eq_sum_isBadTri]
  let Q : V → V → V → ℕ := fun u v w ↦
    (if u ≠ v ∧ u ≠ w ∧ P.part v = P.part u ∧ P.part w = P.part u ∧
        ¬ G.Adj u v ∧ ¬ G.Adj u w then 1 else 0) +
    (if u ≠ v ∧ P.part v = P.part u ∧ P.part w ≠ P.part u ∧
        ¬ G.Adj u v ∧ G.Adj u w then 1 else 0) +
    (if P.part v ≠ P.part u ∧ P.part w ≠ P.part u ∧
        G.Adj u v ∧ G.Adj u w then 1 else 0)
  have hQ_sum :
      (∑ C ∈ P.parts, ∑ u ∈ C,
        (#(C \ closedNeighborOn G S u) ^ 2 +
         #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C) +
         #(closedNeighborOn G S u \ C) ^ 2)) =
      ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, Q u v w := by
    calc
      ∑ C ∈ P.parts, ∑ u ∈ C,
          (#(C \ closedNeighborOn G S u) ^ 2 +
           #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C) +
           #(closedNeighborOn G S u \ C) ^ 2)
          = ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ S, ∑ w ∈ S, Q u v w := by
            refine Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun u hu ↦ ?_
            have hpu : P.part u = C := P.part_eq_of_mem hC hu
            have hX : ∀ x ∈ S, (x ∈ C \ closedNeighborOn G S u) ↔
                u ≠ x ∧ P.part x = P.part u ∧ ¬ G.Adj u x := by
              intro x hxS
              rw [Finset.mem_sdiff, mem_closedNeighborOn, hpu, P.part_eq_iff_mem hC]
              simp only [hxS, true_and]
              exact ⟨fun ⟨hxC, hn⟩ ↦ ⟨fun heq ↦ hn (Or.inl heq.symm), hxC, fun ha ↦ hn (Or.inr ha)⟩,
                fun ⟨hne, hxC, hna⟩ ↦ ⟨hxC, fun h ↦ h.elim (fun heq ↦ hne heq.symm) hna⟩⟩
            have hY : ∀ x ∈ S, (x ∈ closedNeighborOn G S u \ C) ↔
                P.part x ≠ P.part u ∧ G.Adj u x := by
              intro x hxS
              rw [Finset.mem_sdiff, mem_closedNeighborOn, hpu]
              have hpx : P.part x = C ↔ x ∈ C := P.part_eq_iff_mem hC
              by_cases hxu : x = u
              · subst hxu; simp [hu, hpx]
              · simp [hxS, hxu, hpx, and_comm]
            have hprod : ∀ (A B : Finset V), A ⊆ S → B ⊆ S →
                #A * #B = ∑ v ∈ S, ∑ w ∈ S, if v ∈ A ∧ w ∈ B then 1 else 0 := by
              intro A B hA hB
              have cA : #A = ∑ v ∈ S, if v ∈ A then 1 else 0 := by
                rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext x
                simp only [Finset.mem_filter]
                exact ⟨fun hx ↦ ⟨hA hx, hx⟩, fun h ↦ h.2⟩
              have cB : #B = ∑ w ∈ S, if w ∈ B then 1 else 0 := by
                rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext x
                simp only [Finset.mem_filter]
                exact ⟨fun hx ↦ ⟨hB hx, hx⟩, fun h ↦ h.2⟩
              rw [cA, cB, Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              by_cases hv : v ∈ A <;> by_cases hw : w ∈ B <;> simp [hv, hw]
            have hsubX : C \ closedNeighborOn G S u ⊆ S := sdiff_subset.trans (P.subset hC)
            have hsubY : closedNeighborOn G S u \ C ⊆ S :=
              sdiff_subset.trans closedNeighborOn_subset
            rw [sq, sq, hprod _ _ hsubX hsubX, hprod _ _ hsubX hsubY, hprod _ _ hsubY hsubY]
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun w hw ↦ ?_
            simp only [Q, hX v hv, hX w hw, hY v hv, hY w hw]
            congr 1
            · congr 1
              · exact if_congr (by tauto) rfl rfl
              · exact if_congr (by tauto) rfl rfl
            · exact if_congr (by tauto) rfl rfl
      _ = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, Q u v w := sum_parts_eq_sum_base P _
  have hQ_mul :
      (∑ C ∈ P.parts, ∑ u ∈ C,
        (3 * #(C \ closedNeighborOn G S u) ^ 2 +
         3 * #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C) +
         3 * #(closedNeighborOn G S u \ C) ^ 2)) =
      3 * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, Q u v w := by
    rw [← hQ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hQ_mul]
  -- Symmetrize over all 6 permutations of `(u, v, w)`!
  have hsym6 : ∀ (f : V → V → V → ℕ),
      6 * (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u v w) =
      ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        (f u v w + f v w u + f w u v + f u w v + f w v u + f v u w) := by
    intro f
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f v w u = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u v w := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have h2 : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f w u v = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u v w := by
      calc
        ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f w u v
            = ∑ u ∈ S, ∑ w ∈ S, ∑ v ∈ S, f w u v := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, f w u v := Finset.sum_comm
    have h3 : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u w v = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u v w :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have h4 : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f w v u = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u v w := by
      calc
        ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f w v u
            = ∑ v ∈ S, ∑ u ∈ S, ∑ w ∈ S, f w v u := Finset.sum_comm
        _ = ∑ v ∈ S, ∑ w ∈ S, ∑ u ∈ S, f w v u := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ w ∈ S, ∑ v ∈ S, ∑ u ∈ S, f w v u := Finset.sum_comm
    have h5 : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f v u w = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u v w :=
      Finset.sum_comm
    rw [h1, h2, h3, h4, h5]; ring
  suffices hpt : ∀ u v w : V,
      2 * (if isBadTri G u v w then 1 else 0) +
      (Q u v w + Q v w u + Q w u v + Q u w v + Q w v u + Q v u w) ≤
      2 * amortGOn G P u v w by
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ S) ↦
      Finset.sum_le_sum fun v (_ : v ∈ S) ↦
        Finset.sum_le_sum fun w (_ : w ∈ S) ↦ hpt u v w
    have h6 := hsym6 Q
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum h6
    omega
  intro u v w
  have hdeg : ∀ a b : V, a ≠ b →
      (Q a a b + Q a b a + Q b a a + Q a b a + Q b a a + Q a a b) ≤
      2 * (if pairDisagree G P a b then 2 else 0) := by
    intro a b hab
    simp only [pairDisagree_iff]
    by_cases p : P.part a = P.part b <;> by_cases e : G.Adj a b
    · have e' : G.Adj b a := e.symm
      simp [Q, hab, Ne.symm hab, p, e, e']
    · have e' : ¬ G.Adj b a := fun h ↦ e h.symm
      simp [Q, hab, Ne.symm hab, p, e, e']
    · have e' : G.Adj b a := e.symm
      simp [Q, hab, Ne.symm hab, p, Ne.symm p, e, e']
    · have e' : ¬ G.Adj b a := fun h ↦ e h.symm
      simp [Q, hab, Ne.symm hab, p, Ne.symm p, e, e']
  by_cases huv : u = v
  · subst huv
    by_cases huw : u = w
    · subst huw; simp [Q, isBadTri_iff, amortGOn_diag]
    · have hnb : ¬ isBadTri G u u w := fun h ↦ h.1 rfl
      rw [amortGOn_eq_left G P huw]
      have h := hdeg u w huw
      simp only [hnb, ↓reduceIte, mul_zero, zero_add]; omega
  · by_cases hvw : v = w
    · subst hvw
      have hnb : ¬ isBadTri G u v v := fun h ↦ h.2.1 rfl
      rw [amortGOn_eq_right G P huv]
      have h := hdeg v u (Ne.symm huv)
      have hcomm : pairDisagree G P v u ↔ pairDisagree G P u v :=
        ⟨pairDisagree_symm, pairDisagree_symm⟩
      simp only [hcomm] at h
      simp only [hnb, ↓reduceIte, mul_zero, zero_add]; omega
    · by_cases hwu : w = u
      · subst hwu
        have hnb : ¬ isBadTri G w v w := fun h ↦ h.2.2.1 rfl
        rw [amortGOn_eq_ends G P huv]
        have h := hdeg w v huv
        simp only [hnb, ↓reduceIte, mul_zero, zero_add]; omega
      · simp only [isBadTri_iff_boolBadTri G huv hvw hwu, amortGOn_distinct_eq_bool G P huv hvw hwu]
        let boolQ : Bool → Bool → Bool → Bool → ℕ := fun e1 e2 q1 q2 ↦
          (if (q1 && q2 && !e1 && !e2) = true then 1 else 0) +
          (if (q1 && !q2 && !e1 && e2) = true then 1 else 0) +
          (if (!q1 && !q2 && e1 && e2) = true then 1 else 0)
        have hQ_eval : ∀ a b c : V, a ≠ b → a ≠ c →
            Q a b c = boolQ (decide (G.Adj a b)) (decide (G.Adj a c))
              (decide (P.part a = P.part b)) (decide (P.part a = P.part c)) := by
          intro a b c hab hac
          simp only [Q, boolQ]
          have hp1 : (P.part b = P.part a) ↔ P.part a = P.part b := eq_comm
          have hp2 : (P.part c = P.part a) ↔ P.part a = P.part c := eq_comm
          have hne1 : (P.part b ≠ P.part a) ↔ P.part a ≠ P.part b := ne_comm
          have hne2 : (P.part c ≠ P.part a) ↔ P.part a ≠ P.part c := ne_comm
          congr 1
          · congr 1
            · refine if_congr ?_ rfl rfl; simp [hab, hac, hp1, hp2, and_assoc]
            · refine if_congr ?_ rfl rfl; simp [hab, hp1, hne2, and_assoc]
          · refine if_congr ?_ rfl rfl; simp [hne1, hne2, and_assoc]
        rw [hQ_eval u v w huv (Ne.symm hwu), hQ_eval v w u hvw (Ne.symm huv),
            hQ_eval w u v hwu (Ne.symm hvw), hQ_eval u w v (Ne.symm hwu) huv,
            hQ_eval w v u (Ne.symm hvw) hwu, hQ_eval v u w (Ne.symm huv) hvw]
        have he1 : decide (G.Adj v u) = decide (G.Adj u v) := by
          rw [decide_eq_decide]; exact G.adj_comm v u
        have he2 : decide (G.Adj w v) = decide (G.Adj v w) := by
          rw [decide_eq_decide]; exact G.adj_comm w v
        have he3 : decide (G.Adj u w) = decide (G.Adj w u) := by
          rw [decide_eq_decide]; exact G.adj_comm u w
        have hp1 : decide (P.part v = P.part u) = decide (P.part u = P.part v) := by
          rw [decide_eq_decide]; exact eq_comm
        have hp2 : decide (P.part w = P.part v) = decide (P.part v = P.part w) := by
          rw [decide_eq_decide]; exact eq_comm
        have hp3 : decide (P.part u = P.part w) = decide (P.part w = P.part u) := by
          rw [decide_eq_decide]; exact eq_comm
        rw [he1, he2, he3, hp1, hp2, hp3]
        have hbool : ∀ b1 b2 b3 p1 p2 p3 : Bool,
            ((!(p1 && p2) || p3) && (!(p2 && p3) || p1) && (!(p3 && p1) || p2)) = true →
            2 * (if boolBadTri b1 b2 b3 = true then 1 else 0) +
            (boolQ b1 b3 p1 p3 + boolQ b2 b1 p2 p1 + boolQ b3 b2 p3 p2 +
             boolQ b3 b1 p3 p1 + boolQ b2 b3 p2 p3 + boolQ b1 b2 p1 p2) ≤
            2 * boolAmortG b1 b2 b3 p1 p2 p3 := by decide
        exact hbool (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj w u))
          (decide (P.part u = P.part v)) (decide (P.part v = P.part w))
          (decide (P.part w = P.part u)) (bool_eq_trans3 (P.part u) (P.part v) (P.part w))

/-- **Lemma `lem:avg-sqr` (L470)**: Cauchy–Schwarz on a finite set `C`:
`∑_{i ∈ C} a_i^2 ≥ (1 / |C|) (∑_{i ∈ C} a_i)^2`. -/
theorem avg_sqr {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ∑ i ∈ s, (a i) ^ 2 ≥ (#s : ℝ)⁻¹ * (∑ i ∈ s, a i) ^ 2 := by
  by_cases hs : s.Nonempty
  · have hpos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    rw [ge_iff_le, inv_mul_le_iff₀ hpos]
    have hnn : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
        2 * (#s : ℝ) * (∑ i ∈ s, (a i) ^ 2) - 2 * (∑ i ∈ s, a i) ^ 2 := by
      have h1 : ∀ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
          (#s : ℝ) * (a i) ^ 2 - 2 * a i * (∑ j ∈ s, a j) + ∑ j ∈ s, (a j) ^ 2 := by
        intro i _
        have hsub : ∀ j ∈ s, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * a i * a j + (a j) ^ 2 :=
          fun j _ ↦ by ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ i ∈ s, 2 * a i * ∑ j ∈ s, a j = 2 * (∑ i ∈ s, a i) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [hmid]; ring
    linarith
  · have hemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst hemp; simp

end TriangleBoundsLemmas

end Papers.arxiv_2603_12052

end
