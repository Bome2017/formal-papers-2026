module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Lozano, Shahla Nasserasr, Thomas
   Wall, "Claw-free cubic graphs and zero forcing", arXiv:2607.12890v1,
   https://arxiv.org/abs/2607.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12890.BasicBounds

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Counterexample Family $G_k$ for $Z(G) \leq \frac{3}{4}\alpha(G)$ (`arXiv:2607.12890v1`)

Formalization of the 14-vertex building block $F_1$ (Lemma 2.5) and the
infinite family $G_k$ ($k \ge 2$, Lemma 2.7) from Section 2.2 of
*Claw-free cubic graphs and zero forcing* (`arXiv:2607.12890v1`) by Jorge Lozano, Shahla Nasserasr,
and Thomas Wall, proving $Z(F_1) = 5$, $\alpha(F_1) = 5$, $Z(G_k) = 4k$, and
$\alpha(G_k) = 5k$, hence $Z(G_k) = \frac{4}{5}\alpha(G_k) > \frac{3}{4}\alpha(G_k)$.

## Main declarations

- **Building block $F_1$**: `graphF1`, `graphF1_isClawFree`, `matrixF1`,
  `matrixF1_mem_symmPattern`, `matrixF1_rank_le_nine`,
  `graphF1_zeroForcingNumber_eq_five`, `graphF1_indepNum_eq_five`.
- **Infinite family $G_k$ ($k \ge 2$)**: `graphGk`, `graphGk_card`, `graphGk_connected`,
  `graphGk_isClawFree`, `graphGk_isRegularOfDegree_three`, `graphGk_zeroForcingNumber`,
  `graphGk_indepNum`, `graphGk_counterexample_three_fourths`.

## Source correspondence

Corresponds to Section 2.2.1 (lines 672–952) of
`ClawFreeCubic-Lozano-Nasserasr-Wall.tex`:
- Graph $F_1$ and matrix $A \in \mathcal{S}(F_1)$ (`686–779`, Figures `\ref{fig:F1}`,
  `\ref{fig:matrix}`, `\ref{nullvec}`): `graphF1`, `matrixF1`,
  `graphF1_zeroForcingNumber_eq_five`.
- Graph family $G_k$ (`781–951`, Figure `\ref{fig:Gk}`, Lemma `\ref{lem:Gk}`): `graphGk`,
  `graphGk_zeroForcingNumber`, `graphGk_indepNum`, `graphGk_counterexample_three_fourths`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

section GraphF1

/-- Undirected edge list of the 14-vertex graph $F_1$ (`i : Fin 14` corresponds to $v^{i+1}$). -/
def adjF1Bool (u v : Fin 14) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 10) || (a == 1 && b == 10) ||
  (a == 1 && b == 2) ||
  (a == 2 && b == 3) || (a == 2 && b == 11) || (a == 3 && b == 11) ||
  (a == 3 && b == 4) || (a == 9 && b == 11) ||
  (a == 4 && b == 5) || (a == 4 && b == 12) || (a == 5 && b == 6) ||
  (a == 5 && b == 12) || (a == 6 && b == 12) ||
  (a == 6 && b == 7) ||
  (a == 7 && b == 8) || (a == 7 && b == 13) || (a == 8 && b == 9) ||
  (a == 8 && b == 13) || (a == 9 && b == 13)

/-- The 14-vertex graph $F_1$ from Figure 5, with `i : Fin 14` representing
$v^{i+1}$. -/
def graphF1 : SimpleGraph (Fin 14) where
  Adj u v := adjF1Bool u v = true
  symm := ⟨by
    intro u v h
    fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨by
    intro u h
    fin_cases u <;> revert h <;> decide⟩

/-- Decidable adjacency instance for `graphF1`. -/
instance instDecidableRelGraphF1 : DecidableRel graphF1.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adjF1Bool u v = true))

/-- Adjacency characterization for `graphF1`. -/
@[simp, grind =]
lemma graphF1_adj (u v : Fin 14) : graphF1.Adj u v ↔ adjF1Bool u v = true := Iff.rfl

/-- `graphF1` is claw-free. -/
theorem graphF1_isClawFree : graphF1.IsClawFree := by
  have hcheck : (List.finRange 14).all (fun v ↦
      (List.finRange 14).all (fun a ↦
        (List.finRange 14).all (fun b ↦
          (List.finRange 14).all (fun c ↦
            !(adjF1Bool v a && adjF1Bool v b && adjF1Bool v c &&
              decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c)) ||
            (adjF1Bool a b || adjF1Bool a c || adjF1Bool b c))))) = true := by decide
  simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at hcheck
  intro v s hs hind
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hind.2
  have hind' := hind.1
  have h1 := hcheck v trivial a trivial b trivial c trivial
  rcases h1 with (((((hva | hvb) | hvc) | h1) | h2) | h3) | ((hab' | hac') | hbc')
  · exact Bool.false_ne_true (hva.symm.trans (hs (by simp)))
  · exact Bool.false_ne_true (hvb.symm.trans (hs (by simp)))
  · exact Bool.false_ne_true (hvc.symm.trans (hs (by simp)))
  · exact absurd hab h1
  · exact absurd hac h2
  · exact absurd hbc h3
  · exact hind' (by simp) (by simp) hab hab'
  · exact hind' (by simp) (by simp) hac hac'
  · exact hind' (by simp) (by simp) hbc hbc'

/-- Degree characterization for `graphF1`: vertices `0` ($v^1$) and `10` ($v^{11}$) have degree `2`,
and all other vertices have degree `3`. -/
theorem graphF1_degree_eq (v : Fin 14) :
    graphF1.degree v = if v = 0 ∨ v = 10 then 2 else 3 := by
  fin_cases v <;> decide

/-- Integer-scaled witness matrix $10 A$ for $F_1$ from Figure 6. -/
def matrixF1Z : Matrix (Fin 14) (Fin 14) ℤ :=
  Matrix.of fun i j ↦
    if i = j then
      if i = 9 ∨ i = 11 then 9 else 20
    else
      let a := min i.val j.val
      let b := max i.val j.val
      if (a = 0 ∧ b = 10) ∨ (a = 5 ∧ b = 12) ∨ (a = 8 ∧ b = 13) then 20
      else if a = 3 ∧ b = 11 then 10
      else if a = 9 ∧ b = 11 then -1
      else if adjF1Bool i j then -10
      else 0

/-- Real symmetric matrix $A \in \mathcal{S}(F_1)$ of rank `9`. -/
noncomputable def matrixF1 : Matrix (Fin 14) (Fin 14) ℝ :=
  ((1 : ℝ) / 10) • matrixF1Z.map (algebraMap ℤ ℝ)

private lemma matrixF1Z_symm : matrixF1Z.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma matrixF1Z_pattern (i j : Fin 14) (hij : i ≠ j) :
    matrixF1Z i j ≠ 0 ↔ graphF1.Adj i j := by
  have hall : (List.finRange 14).all (fun a ↦ (List.finRange 14).all (fun b ↦
      decide (a = b) || decide (matrixF1Z a b ≠ 0 ↔ graphF1.Adj a b))) = true := by decide
  simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, decide_eq_true_eq] at hall
  exact (hall i trivial j trivial).resolve_left hij

/-- `matrixF1` belongs to `graphF1.symmPattern ℝ`. -/
theorem matrixF1_mem_symmPattern : matrixF1 ∈ graphF1.symmPattern ℝ := by
  have h10 : ((1 : ℝ) / 10) ≠ 0 := by norm_num
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · ext i j
    simp only [matrixF1, Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have hs : matrixF1Z j i = matrixF1Z i j := congrFun (congrFun matrixF1Z_symm i) j
    exact congrArg (fun x : ℤ ↦ (1 : ℝ) / 10 * algebraMap ℤ ℝ x) hs
  · simp only [matrixF1, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ne_eq,
      mul_eq_zero, h10, false_or]
    refine ⟨fun h ↦ (matrixF1Z_pattern i j hij).mp fun h0 ↦ h (by rw [h0, map_zero]),
      fun h hadj0 ↦ (matrixF1Z_pattern i j hij).mpr h
        (Int.cast_injective (hadj0.trans (map_zero (algebraMap ℤ ℝ)).symm))⟩

/-- Integer-scaled null-vectors $2 w_r$ of $A$ from Figure 7. -/
def nullVecF1Z : Fin 5 → Fin 14 → ℤ
  | 0 => ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0]
  | 1 => ![0, 2, 3, 0, 1, 0, 3, 4, 0, 6, 1, 4, 2, 5]
  | 2 => ![0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, -2, 2, 2]
  | 3 => ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -2, 0]
  | 4 => ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -2]

private lemma nullVecF1Z_mulVec (r : Fin 5) (i : Fin 14) :
    (matrixF1Z.mulVec (nullVecF1Z r)) i = 0 := by
  fin_cases r <;> fin_cases i <;> decide

/-- `matrixF1` has rank at most `9`. -/
theorem matrixF1_rank_le_nine : matrixF1.rank ≤ 9 := by
  let w : Fin 5 → Fin 14 → ℝ := fun r i ↦ algebraMap ℤ ℝ (nullVecF1Z r i)
  have hker : ∀ r : Fin 5, w r ∈ LinearMap.ker matrixF1.mulVecLin := by
    intro r
    rw [LinearMap.mem_ker]
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixF1, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, w, Pi.zero_apply]
    have hq : ∑ j : Fin 14, matrixF1Z i j * nullVecF1Z r j = 0 := nullVecF1Z_mulVec r i
    have hmap : ∑ j : Fin 14,
        algebraMap ℤ ℝ (matrixF1Z i j) * algebraMap ℤ ℝ (nullVecF1Z r j) = 0 := by
      simpa [map_sum, map_mul] using congrArg (algebraMap ℤ ℝ) hq
    calc ∑ j : Fin 14, ((1 : ℝ) / 10 * algebraMap ℤ ℝ (matrixF1Z i j)) *
          algebraMap ℤ ℝ (nullVecF1Z r j)
        = ((1 : ℝ) / 10) *
            ∑ j : Fin 14, algebraMap ℤ ℝ (matrixF1Z i j) * algebraMap ℤ ℝ (nullVecF1Z r j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hmap, mul_zero]
  have hlin : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let idx : Fin 5 → Fin 14 := ![0, 1, 3, 5, 8]
    have hcoord : ∀ r : Fin 5, ∑ s : Fin 5, c s * w s (idx r) = 0 := fun r ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc (idx r)
    have hdiag : ∀ r s : Fin 5, w s (idx r) = if s = r then (2 : ℝ) else 0 := by
      intro r s
      fin_cases r <;> fin_cases s <;> norm_num [w, idx, nullVecF1Z]
    intro r
    have hr := hcoord r
    simp_rw [hdiag r] at hr
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_eq_zero,
      OfNat.ofNat_ne_zero, or_false] at hr
    exact hr
  let wK : Fin 5 → LinearMap.ker matrixF1.mulVecLin := fun r ↦ ⟨w r, hker r⟩
  have hlinK : LinearIndependent ℝ wK :=
    LinearIndependent.of_comp (LinearMap.ker matrixF1.mulVecLin).subtype hlin
  have hfive_le : 5 ≤ Module.finrank ℝ (LinearMap.ker matrixF1.mulVecLin) := by
    have hc := hlinK.fintype_card_le_finrank
    rwa [Fintype.card_fin] at hc
  have hrn := matrixF1.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  change matrixF1.rank + Module.finrank ℝ (LinearMap.ker matrixF1.mulVecLin) = 14 at hrn
  omega

/-- `maxNullity graphF1` is at least `5`. -/
theorem five_le_maxNullity_graphF1 : 5 ≤ maxNullity graphF1 := by
  have hmr : graphF1.minRank ℝ ≤ 9 :=
    (SimpleGraph.minRank_le matrixF1_mem_symmPattern).trans matrixF1_rank_le_nine
  rw [maxNullity_eq, Fintype.card_fin]
  omega

private lemma mem_zeroForcingClosure_of_unique_uncolored {V : Type*} [Finite V]
    {G : SimpleGraph V} {B : Set V} {u v : V}
    (hu : u ∈ G.zeroForcingClosure B) (hadj : G.Adj u v)
    (hother : ∀ w : V, G.Adj u w → w ≠ v → w ∈ G.zeroForcingClosure B) :
    v ∈ G.zeroForcingClosure B := by
  by_cases hv : v ∈ G.zeroForcingClosure B
  · exact hv
  · rw [← G.zeroForcingStep_zeroForcingClosure B]
    exact Or.inr ⟨u, hu, hv, hadj, fun w haw hwC ↦ by_contra fun hne ↦ hwC (hother w haw hne)⟩

/-- **Lemma 2.5 (`\label{lem:F1}`, lines 686–688)**: the graph $F_1$ satisfies $Z(F_1) = 5$. -/
theorem graphF1_zeroForcingNumber_eq_five : graphF1.zeroForcingNumber = 5 := by
  refine le_antisymm ?_ ?_
  · let B0 : Finset (Fin 14) := {4, 5, 6, 10, 13}
    let cl := graphF1.zeroForcingClosure (B0 : Set (Fin 14))
    have hmem0 : ∀ b ∈ B0, b ∈ cl :=
      fun b hb ↦ graphF1.subset_zeroForcingClosure _ hb
    have hstep : ∀ (u v : Fin 14) (S : Finset (Fin 14)),
        u ∈ S → graphF1.Adj u v → (∀ w : Fin 14, graphF1.Adj u w → w ≠ v → w ∈ S) →
        (∀ w ∈ S, w ∈ cl) → v ∈ cl := by
      intro u v S huS huv hoth hS
      exact mem_zeroForcingClosure_of_unique_uncolored (hS u huS) huv
        fun w haw hne ↦ hS w (hoth w haw hne)
    have c12 := hstep 5 12 {4, 5, 6, 10, 13} (by decide) (by decide) (by decide) hmem0
    have c3 := hstep 4 3 {4, 5, 6, 10, 12, 13} (by decide) (by decide) (by decide)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first | exact c12 | exact hmem0 _ (by decide))
    have c7 := hstep 6 7 {3, 4, 5, 6, 10, 12, 13} (by decide) (by decide) (by decide)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first | exact c3 | exact c12 | exact hmem0 _ (by decide))
    have c8 := hstep 7 8 {3, 4, 5, 6, 7, 10, 12, 13} (by decide) (by decide) (by decide)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first | exact c7 | exact c3 | exact c12 | exact hmem0 _ (by decide))
    have c9 := hstep 13 9 {3, 4, 5, 6, 7, 8, 10, 12, 13} (by decide) (by decide) (by decide)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first | exact c8 | exact c7 | exact c3 | exact c12 | exact hmem0 _ (by decide))
    have c11 := hstep 9 11 {3, 4, 5, 6, 7, 8, 9, 10, 12, 13} (by decide) (by decide) (by decide)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first | exact c9 | exact c8 | exact c7 | exact c3 | exact c12 | exact hmem0 _ (by decide))
    have c2 := hstep 3 2 {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} (by decide) (by decide) (by decide)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first | exact c11 | exact c9 | exact c8 | exact c7 | exact c3 | exact c12 |
            exact hmem0 _ (by decide))
    have c1 := hstep 2 1 {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13}
      (by decide) (by decide) (by decide)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first | exact c2 | exact c11 | exact c9 | exact c8 | exact c7 | exact c3 |
            exact c12 | exact hmem0 _ (by decide))
    have c0 := hstep 1 0 {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13}
      (by decide) (by decide) (by decide)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first | exact c1 | exact c2 | exact c11 | exact c9 | exact c8 | exact c7 |
            exact c3 | exact c12 | exact hmem0 _ (by decide))
    have hzf : graphF1.IsZeroForcingSet (B0 : Set (Fin 14)) := by
      rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]
      intro b
      fin_cases b
      all_goals
        first | exact c0 | exact c1 | exact c2 | exact c3 | exact c7 | exact c8 |
          exact c9 | exact c11 | exact c12 | exact hmem0 _ (by decide)
    have hB_card : (B0 : Set (Fin 14)).ncard = 5 := by
      rw [Set.ncard_coe_finset]
      decide
    exact (graphF1.zeroForcingNumber_le_of_isZeroForcingSet hzf).trans_eq hB_card
  · exact five_le_maxNullity_graphF1.trans (maxNullity_le_zeroForcingNumber graphF1)

/-- The graph $F_1$ has independence number $\alpha(F_1) = 5$. -/
theorem graphF1_indepNum_eq_five : graphF1.indepNum = 5 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := graphF1.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    by_contra hgt
    have hind := hs.isIndepSet
    have hcard_le_one : ∀ t : Finset (Fin 14),
        (∀ x ∈ t, ∀ y ∈ t, x ≠ y → graphF1.Adj x y) → (s ∩ t).card ≤ 1 := by
      intro t ht
      by_contra h2
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (s ∩ t).card)
      rw [Finset.mem_inter] at hx hy
      exact hind hx.1 hy.1 hxy (ht x hx.2 y hy.2 hxy)
    have h1 := hcard_le_one {0, 1, 10} (by decide)
    have h2 := hcard_le_one {2, 3, 11} (by decide)
    have h3 := hcard_le_one {4, 5, 12} (by decide)
    have h4 := hcard_le_one {7, 8, 13} (by decide)
    have hcov : s ⊆ ({0, 1, 10} : Finset (Fin 14)) ∪ {2, 3, 11} ∪
        {4, 5, 12} ∪ {7, 8, 13} ∪ {6, 9} := by
      intro x _
      fin_cases x <;> simp
    have hsum : s.card ≤ (s ∩ {0, 1, 10}).card + (s ∩ {2, 3, 11}).card +
        (s ∩ {4, 5, 12}).card + (s ∩ {7, 8, 13}).card + (s ∩ {6, 9}).card := by
      have hdecomp : s = (s ∩ {0, 1, 10}) ∪ (s ∩ {2, 3, 11}) ∪
          (s ∩ {4, 5, 12}) ∪ (s ∩ {7, 8, 13}) ∪ (s ∩ {6, 9}) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
        · have hc := hcov hx
          simp only [Finset.mem_union] at hc
          tauto
        · tauto
      conv_lhs => rw [hdecomp]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            (Finset.card_union_le _ _) _)) _)) _)
    have h69 : (s ∩ {6, 9}).card = 2 := by
      have hle2 : (s ∩ {6, 9}).card ≤ ({6, 9} : Finset (Fin 14)).card :=
        Finset.card_le_card Finset.inter_subset_right
      simp only [Finset.card_pair (by decide : (6 : Fin 14) ≠ 9)] at hle2
      omega
    have h6_mem : (6 : Fin 14) ∈ s := by
      by_contra hn6
      have hsub : s ∩ {6, 9} ⊆ {9} := by
        intro x hx
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.2 with rfl | rfl
        · exact absurd hx.1 hn6
        · simp
      have hc := (Finset.card_le_card hsub).trans (by simp : ({9} : Finset (Fin 14)).card ≤ 1)
      omega
    have h9_mem : (9 : Fin 14) ∈ s := by
      by_contra hn9
      have hsub : s ∩ {6, 9} ⊆ {6} := by
        intro x hx
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.2 with rfl | rfl
        · simp
        · exact absurd hx.1 hn9
      have hc := (Finset.card_le_card hsub).trans (by simp : ({6} : Finset (Fin 14)).card ≤ 1)
      omega
    have h5_not : (5 : Fin 14) ∉ s := fun h5 ↦
      hind h5 h6_mem (by decide) (by decide)
    have h12_not : (12 : Fin 14) ∉ s := fun h12 ↦
      hind h12 h6_mem (by decide) (by decide)
    have h8_not : (8 : Fin 14) ∉ s := fun h8 ↦
      hind h8 h9_mem (by decide) (by decide)
    have h13_not : (13 : Fin 14) ∉ s := fun h13 ↦
      hind h13 h9_mem (by decide) (by decide)
    have h3_eq1 : (s ∩ {4, 5, 12}).card = 1 := by omega
    have h4_mem : (4 : Fin 14) ∈ s := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h3_eq1
      have hxm : x ∈ s ∩ {4, 5, 12} := by rw [hx]; simp
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxm
      rcases hxm.2 with rfl | rfl | rfl
      · exact hxm.1
      · exact absurd hxm.1 h5_not
      · exact absurd hxm.1 h12_not
    have h4_eq1 : (s ∩ {7, 8, 13}).card = 1 := by omega
    have h7_mem : (7 : Fin 14) ∈ s := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h4_eq1
      have hxm : x ∈ s ∩ {7, 8, 13} := by rw [hx]; simp
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxm
      rcases hxm.2 with rfl | rfl | rfl
      · exact hxm.1
      · exact absurd hxm.1 h8_not
      · exact absurd hxm.1 h13_not
    exact hind h6_mem h7_mem (by decide) (by decide)
  · let I : Finset (Fin 14) := {1, 3, 5, 7, 9}
    have hind : graphF1.IsIndepSet (I : Set (Fin 14)) := by
      have hind_I : ∀ x ∈ I, ∀ y ∈ I, ¬ graphF1.Adj x y := by decide
      intro x hx y hy _
      exact hind_I x hx y hy
    exact le_trans (by decide : 5 ≤ I.card) hind.card_le_indepNum

end GraphF1

section GraphGk

/-- The counterexample graph $G_k$ on `Fin k × Fin 14` (`k ≥ 2`, Figure `\ref{fig:Gk}`): `k`
copies of $F_1$ linked cyclically via edges `{(i, 10), ((i + 1) % k, 0)}`. -/
def graphGk (k : ℕ) : SimpleGraph (Fin k × Fin 14) where
  Adj u v :=
    (u.1 = v.1 ∧ graphF1.Adj u.2 v.2) ∨
      (u.1 ≠ v.1 ∧
        ((v.1.val = (u.1.val + 1) % k ∧ u.2 = 10 ∧ v.2 = 0) ∨
          (u.1.val = (v.1.val + 1) % k ∧ v.2 = 10 ∧ u.2 = 0)))
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨hne, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨hne.symm, Or.inr ⟨h1, h2, h3⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨h1, h2, h3⟩⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, h2⟩ | ⟨hne, _⟩
    · exact graphF1.loopless.irrefl _ h2
    · exact hne rfl⟩

/-- Decidable adjacency instance for `graphGk k`. -/
instance instDecidableRelGraphGk (k : ℕ) : DecidableRel (graphGk k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u.1 = v.1 ∧ graphF1.Adj u.2 v.2) ∨
      (u.1 ≠ v.1 ∧
        ((v.1.val = (u.1.val + 1) % k ∧ u.2 = 10 ∧ v.2 = 0) ∨
          (u.1.val = (v.1.val + 1) % k ∧ v.2 = 10 ∧ u.2 = 0)))))

/-- Adjacency characterization for `graphGk k`. -/
@[simp, grind =]
lemma graphGk_adj (k : ℕ) (u v : Fin k × Fin 14) :
    (graphGk k).Adj u v ↔
      (u.1 = v.1 ∧ graphF1.Adj u.2 v.2) ∨
        (u.1 ≠ v.1 ∧
          ((v.1.val = (u.1.val + 1) % k ∧ u.2 = 10 ∧ v.2 = 0) ∨
            (u.1.val = (v.1.val + 1) % k ∧ v.2 = 10 ∧ u.2 = 0))) := Iff.rfl

/-- `graphGk k` has `14 * k` vertices. -/
theorem graphGk_card (k : ℕ) : Fintype.card (Fin k × Fin 14) = 14 * k := by
  simp [mul_comm]

/-- `graphGk k` is 3-regular for all `k ≥ 2`. -/
theorem graphGk_isRegularOfDegree_three {k : ℕ} (hk : 2 ≤ k) :
    (graphGk k).IsRegularOfDegree 3 := by
  have h_internal : ∀ (i : Fin k) (m : Fin 14), m ≠ 0 → m ≠ 10 →
      ((graphGk k).neighborFinset (i, m)).card = 3 := by
    intro i m hm0 hm10
    let S : Finset (Fin 14) := graphF1.neighborFinset m
    have hnb : (graphGk k).neighborFinset (i, m) =
        S.map ⟨fun b ↦ (i, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨a, b⟩
      simp only [mem_neighborFinset, graphGk_adj, Finset.mem_map, S]
      refine ⟨fun h ↦ ?_, fun ⟨b', hb', hpair⟩ ↦ ?_⟩
      · rcases h with ⟨rfl, hb⟩ | ⟨_, ⟨_, h2, _⟩ | ⟨_, _, h3⟩⟩
        · exact ⟨b, hb, rfl⟩
        · exact absurd h2 hm10
        · exact absurd h3 hm0
      · exact Or.inl ⟨(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2 ▸ hb'⟩
    rw [hnb, Finset.card_map]
    dsimp only [S]
    rw [graphF1.card_neighborFinset_eq_degree, graphF1_degree_eq]
    simp [hm0, hm10]
  intro ⟨i, j⟩
  rw [← (graphGk k).card_neighborFinset_eq_degree]
  by_cases hj0 : j = 0
  · subst hj0
    let prev : Fin k := ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
    have hprev_ne : i ≠ prev := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [prev] at hv
      by_cases hi0 : i.val = 0
      · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have : i.val + (k - 1) = (i.val - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hprev_step : (prev.val + 1) % k = i.val := by
      dsimp [prev]
      rw [Nat.mod_add_mod, show i.val + (k - 1) + 1 = i.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hprev_uniq : ∀ a : Fin k, (a.val + 1) % k = i.val → a = prev := by
      intro a ha
      ext
      dsimp [prev]
      have hstep : (a.val + 1 + (k - 1)) % k = (i.val + (k - 1)) % k :=
        calc (a.val + 1 + (k - 1)) % k
            = ((a.val + 1) % k + (k - 1)) % k := (Nat.mod_add_mod _ _ _).symm
          _ = (i.val + (k - 1)) % k := by rw [← ha]
      rwa [show a.val + 1 + (k - 1) = a.val + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt a.isLt] at hstep
    have hnb : (graphGk k).neighborFinset (i, 0) = {(i, 1), (i, 10), (prev, 10)} := by
      ext ⟨a, b⟩
      simp only [mem_neighborFinset, graphGk_adj, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨rfl, hb⟩ | ⟨hne, ⟨_, h2, _⟩ | ⟨hmod, rfl, _⟩⟩
        · fin_cases b
          all_goals first
            | exact absurd hb (by decide)
            | exact Or.inl ⟨rfl, rfl⟩
            | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · cases h2
        · exact Or.inr (Or.inr ⟨hprev_uniq a hmod.symm, rfl⟩)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, by decide⟩
        · exact Or.inl ⟨rfl, by decide⟩
        · exact Or.inr ⟨hprev_ne, Or.inr ⟨hprev_step.symm, rfl, trivial⟩⟩
    rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hprev_ne]
    · simp [hprev_ne]
  · by_cases hj10 : j = 10
    · subst hj10
      let next : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hnext_ne : i ≠ next := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [next] at hv
        by_cases hi1 : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt hi1] at hv; omega
        · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega
      have hnb : (graphGk k).neighborFinset (i, 10) = {(i, 0), (i, 1), (next, 0)} := by
        ext ⟨a, b⟩
        simp only [mem_neighborFinset, graphGk_adj, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with ⟨rfl, hb⟩ | ⟨hne, ⟨hmod, _, rfl⟩ | ⟨_, _, h3⟩⟩
          · fin_cases b
            all_goals first
              | exact absurd hb (by decide)
              | exact Or.inl ⟨rfl, rfl⟩
              | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨Fin.ext hmod, rfl⟩)
          · cases h3
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, by decide⟩
          · exact Or.inl ⟨rfl, by decide⟩
          · exact Or.inr ⟨hnext_ne, Or.inl ⟨rfl, trivial, rfl⟩⟩
      rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hnext_ne]
      · simp [hnext_ne]
    · exact h_internal i j hj0 hj10

/-- `graphGk k` is connected for all `k ≥ 2`. -/
theorem graphGk_connected {k : ℕ} (hk : 2 ≤ k) : (graphGk k).Connected := by
  have : Nonempty (Fin k × Fin 14) := ⟨⟨⟨0, by omega⟩, 0⟩⟩
  have hF1_conn : ∀ b : Fin 14, graphF1.Reachable 0 b := by
    intro b
    fin_cases b
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : graphF1.Adj 0 1)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : graphF1.Adj 0 1)).trans
        ((Adj.reachable (by decide : graphF1.Adj 1 2)).trans (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide : graphF1.Adj 0 1)).trans
        ((Adj.reachable (by decide : graphF1.Adj 1 2)).trans
          ((Adj.reachable (by decide : graphF1.Adj 2 3)).trans (Adj.reachable (by decide))))
    · exact (Adj.reachable (by decide : graphF1.Adj 0 1)).trans
        ((Adj.reachable (by decide : graphF1.Adj 1 2)).trans
          ((Adj.reachable (by decide : graphF1.Adj 2 3)).trans
            ((Adj.reachable (by decide : graphF1.Adj 3 4)).trans (Adj.reachable (by decide)))))
    · exact (Adj.reachable (by decide : graphF1.Adj 0 1)).trans
        ((Adj.reachable (by decide : graphF1.Adj 1 2)).trans
          ((Adj.reachable (by decide : graphF1.Adj 2 3)).trans
            ((Adj.reachable (by decide : graphF1.Adj 3 4)).trans
              ((Adj.reachable (by decide : graphF1.Adj 4 5)).trans (Adj.reachable (by decide))))))
    · exact (Adj.reachable (by decide : graphF1.Adj 0 1)).trans
        ((Adj.reachable (by decide : graphF1.Adj 1 2)).trans
          ((Adj.reachable (by decide : graphF1.Adj 2 3)).trans
            ((Adj.reachable (by decide : graphF1.Adj 3 4)).trans
              ((Adj.reachable (by decide : graphF1.Adj 4 5)).trans
                ((Adj.reachable (by decide : graphF1.Adj 5 6)).trans
                  (Adj.reachable (by decide)))))))
    · exact (Adj.reachable (by decide : graphF1.Adj 0 1)).trans
        ((Adj.reachable (by decide : graphF1.Adj 1 2)).trans
          ((Adj.reachable (by decide : graphF1.Adj 2 3)).trans
            ((Adj.reachable (by decide : graphF1.Adj 3 4)).trans
              ((Adj.reachable (by decide : graphF1.Adj 4 5)).trans
                ((Adj.reachable (by decide : graphF1.Adj 5 6)).trans
                  ((Adj.reachable (by decide : graphF1.Adj 6 7)).trans
                    (Adj.reachable (by decide))))))))
    · exact (Adj.reachable (by decide : graphF1.Adj 0 1)).trans
        ((Adj.reachable (by decide : graphF1.Adj 1 2)).trans
          ((Adj.reachable (by decide : graphF1.Adj 2 11)).trans (Adj.reachable (by decide))))
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : graphF1.Adj 0 1)).trans
        ((Adj.reachable (by decide : graphF1.Adj 1 2)).trans (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide : graphF1.Adj 0 1)).trans
        ((Adj.reachable (by decide : graphF1.Adj 1 2)).trans
          ((Adj.reachable (by decide : graphF1.Adj 2 3)).trans
            ((Adj.reachable (by decide : graphF1.Adj 3 4)).trans (Adj.reachable (by decide)))))
    · exact (Adj.reachable (by decide : graphF1.Adj 0 1)).trans
        ((Adj.reachable (by decide : graphF1.Adj 1 2)).trans
          ((Adj.reachable (by decide : graphF1.Adj 2 11)).trans
            ((Adj.reachable (by decide : graphF1.Adj 11 9)).trans (Adj.reachable (by decide)))))
  let rec walkLift {i : Fin k} {u v : Fin 14} (p : graphF1.Walk u v) :
      (graphGk k).Reachable (i, u) (i, v) :=
    match p with
    | .nil => .refl _
    | .cons h q => (Adj.reachable (Or.inl ⟨rfl, h⟩)).trans (walkLift q)
  have hcopy : ∀ (i : Fin k) (b : Fin 14), (graphGk k).Reachable (i, 0) (i, b) := by
    intro i b
    obtain ⟨p⟩ := hF1_conn b
    exact walkLift p
  have hstep : ∀ n : ℕ, (hn : n < k) →
      (graphGk k).Reachable (⟨0, by omega⟩, 0) (⟨n, hn⟩, 0) := by
    intro n
    induction n with
    | zero => intro _; exact Reachable.refl _
    | succ n ih =>
      intro hn
      have h10 := (ih (by omega)).trans (hcopy ⟨n, by omega⟩ 10)
      have hne : (⟨n, by omega⟩ : Fin k) ≠ ⟨n + 1, hn⟩ := by simp
      refine h10.trans (Adj.reachable (Or.inr ⟨hne, Or.inl ⟨?_, rfl, rfl⟩⟩))
      dsimp only
      rw [Nat.mod_eq_of_lt hn]
  refine Connected.mk fun ⟨i, b⟩ ⟨j, c⟩ ↦ ?_
  have hi : (graphGk k).Reachable (⟨0, by omega⟩, 0) (i, b) :=
    (hstep i.val i.isLt).trans (hcopy i b)
  have hj : (graphGk k).Reachable (⟨0, by omega⟩, 0) (j, c) :=
    (hstep j.val j.isLt).trans (hcopy j c)
  exact hi.symm.trans hj

/-- `graphGk k` is claw-free for all `k ≥ 2`. -/
theorem graphGk_isClawFree {k : ℕ} (hk : 2 ≤ k) : (graphGk k).IsClawFree := by
  intro ⟨i, j⟩ s hs hind
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hind.2
  have ha : (graphGk k).Adj (i, j) a := hs (by simp)
  have hb : (graphGk k).Adj (i, j) b := hs (by simp)
  have hc : (graphGk k).Adj (i, j) c := hs (by simp)
  have hcl := hind.1
  have hsame : ∀ x : Fin k × Fin 14, (graphGk k).Adj (i, j) x → x.1 ≠ i →
      (j = 0 ∧ x.2 = 10 ∧ x.1.val = (i.val + (k - 1)) % k) ∨
      (j = 10 ∧ x.2 = 0 ∧ x.1.val = (i.val + 1) % k) := by
    intro x hxj hxi
    rcases hxj with ⟨h1, _⟩ | ⟨_, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · exact absurd h1.symm hxi
    · exact Or.inr ⟨h2, h3, h1⟩
    · refine Or.inl ⟨h3, h2, ?_⟩
      have hstep : (x.1.val + 1 + (k - 1)) % k = (i.val + (k - 1)) % k :=
        calc (x.1.val + 1 + (k - 1)) % k
            = ((x.1.val + 1) % k + (k - 1)) % k := (Nat.mod_add_mod _ _ _).symm
          _ = (i.val + (k - 1)) % k := by rw [← h1]
      rwa [show x.1.val + 1 + (k - 1) = x.1.val + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt x.1.isLt] at hstep
  have hout_eq : ∀ x y : Fin k × Fin 14, (graphGk k).Adj (i, j) x →
      (graphGk k).Adj (i, j) y → x.1 ≠ i → y.1 ≠ i → x = y := by
    intro x y hx hy hxi hyi
    rcases hsame x hx hxi with ⟨rfl, hx2, hx1⟩ | ⟨rfl, hx2, hx1⟩ <;>
      rcases hsame y hy hyi with ⟨h0, hy2, hy1⟩ | ⟨h0, hy2, hy1⟩
    · exact Prod.ext (Fin.ext (hx1.trans hy1.symm)) (hx2.trans hy2.symm)
    · cases h0
    · cases h0
    · exact Prod.ext (Fin.ext (hx1.trans hy1.symm)) (hx2.trans hy2.symm)
  by_cases hai : a.1 = i
  · by_cases hbi : b.1 = i
    · by_cases hci : c.1 = i
      · let t' : Finset (Fin 14) := {a.2, b.2, c.2}
        have ha2b2 : a.2 ≠ b.2 := fun h ↦ hab (Prod.ext (hai.trans hbi.symm) h)
        have ha2c2 : a.2 ≠ c.2 := fun h ↦ hac (Prod.ext (hai.trans hci.symm) h)
        have hb2c2 : b.2 ≠ c.2 := fun h ↦ hbc (Prod.ext (hbi.trans hci.symm) h)
        have hsub' : (t' : Set (Fin 14)) ⊆ graphF1.neighborSet j := by
          intro w hw
          simp only [t', Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl | rfl
          · rcases ha with ⟨_, h⟩ | ⟨hne, _⟩
            · exact h
            · exact absurd hai.symm hne
          · rcases hb with ⟨_, h⟩ | ⟨hne, _⟩
            · exact h
            · exact absurd hbi.symm hne
          · rcases hc with ⟨_, h⟩ | ⟨hne, _⟩
            · exact h
            · exact absurd hci.symm hne
        have hind' : graphF1.IsNIndepSet 3 t' := by
          refine ⟨fun x hx y hy hxy hadj ↦ ?_, by simp [t', ha2b2, ha2c2, hb2c2]⟩
          simp only [t', Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact hxy rfl
          · exact hcl (by simp) (by simp) hab (Or.inl ⟨hai.trans hbi.symm, hadj⟩)
          · exact hcl (by simp) (by simp) hac (Or.inl ⟨hai.trans hci.symm, hadj⟩)
          · exact hcl (by simp) (by simp) hab.symm (Or.inl ⟨hbi.trans hai.symm, hadj⟩)
          · exact hxy rfl
          · exact hcl (by simp) (by simp) hbc (Or.inl ⟨hbi.trans hci.symm, hadj⟩)
          · exact hcl (by simp) (by simp) hac.symm (Or.inl ⟨hci.trans hai.symm, hadj⟩)
          · exact hcl (by simp) (by simp) hbc.symm (Or.inl ⟨hci.trans hbi.symm, hadj⟩)
          · exact hxy rfl
        exact graphF1_isClawFree j hsub' hind'
      · have ha2 : graphF1.Adj j a.2 := by
          rcases ha with ⟨_, h⟩ | ⟨hne, _⟩
          · exact h
          · exact absurd hai.symm hne
        have hb2 : graphF1.Adj j b.2 := by
          rcases hb with ⟨_, h⟩ | ⟨hne, _⟩
          · exact h
          · exact absurd hbi.symm hne
        have ha2b2 : a.2 ≠ b.2 := fun h ↦ hab (Prod.ext (hai.trans hbi.symm) h)
        have hadj0_F1 : ∀ x y : Fin 14, graphF1.Adj 0 x → graphF1.Adj 0 y → x ≠ y →
            graphF1.Adj x y := by decide
        have hadj10_F1 : ∀ x y : Fin 14, graphF1.Adj 10 x → graphF1.Adj 10 y → x ≠ y →
            graphF1.Adj x y := by decide
        rcases hsame c hc hci with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
        · exact hcl (by simp) (by simp) hab
            (Or.inl ⟨hai.trans hbi.symm, hadj0_F1 _ _ ha2 hb2 ha2b2⟩)
        · exact hcl (by simp) (by simp) hab
            (Or.inl ⟨hai.trans hbi.symm, hadj10_F1 _ _ ha2 hb2 ha2b2⟩)
    · by_cases hci : c.1 = i
      · have ha2 : graphF1.Adj j a.2 := by
          rcases ha with ⟨_, h⟩ | ⟨hne, _⟩
          · exact h
          · exact absurd hai.symm hne
        have hc2 : graphF1.Adj j c.2 := by
          rcases hc with ⟨_, h⟩ | ⟨hne, _⟩
          · exact h
          · exact absurd hci.symm hne
        have ha2c2 : a.2 ≠ c.2 := fun h ↦ hac (Prod.ext (hai.trans hci.symm) h)
        have hadj0_F1 : ∀ x y : Fin 14, graphF1.Adj 0 x → graphF1.Adj 0 y → x ≠ y →
            graphF1.Adj x y := by decide
        have hadj10_F1 : ∀ x y : Fin 14, graphF1.Adj 10 x → graphF1.Adj 10 y → x ≠ y →
            graphF1.Adj x y := by decide
        rcases hsame b hb hbi with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
        · exact hcl (by simp) (by simp) hac
            (Or.inl ⟨hai.trans hci.symm, hadj0_F1 _ _ ha2 hc2 ha2c2⟩)
        · exact hcl (by simp) (by simp) hac
            (Or.inl ⟨hai.trans hci.symm, hadj10_F1 _ _ ha2 hc2 ha2c2⟩)
      · exact hbc (hout_eq b c hb hc hbi hci)
  · by_cases hbi : b.1 = i
    · by_cases hci : c.1 = i
      · have hb2 : graphF1.Adj j b.2 := by
          rcases hb with ⟨_, h⟩ | ⟨hne, _⟩
          · exact h
          · exact absurd hbi.symm hne
        have hc2 : graphF1.Adj j c.2 := by
          rcases hc with ⟨_, h⟩ | ⟨hne, _⟩
          · exact h
          · exact absurd hci.symm hne
        have hb2c2 : b.2 ≠ c.2 := fun h ↦ hbc (Prod.ext (hbi.trans hci.symm) h)
        have hadj0_F1 : ∀ x y : Fin 14, graphF1.Adj 0 x → graphF1.Adj 0 y → x ≠ y →
            graphF1.Adj x y := by decide
        have hadj10_F1 : ∀ x y : Fin 14, graphF1.Adj 10 x → graphF1.Adj 10 y → x ≠ y →
            graphF1.Adj x y := by decide
        rcases hsame a ha hai with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
        · exact hcl (by simp) (by simp) hbc
            (Or.inl ⟨hbi.trans hci.symm, hadj0_F1 _ _ hb2 hc2 hb2c2⟩)
        · exact hcl (by simp) (by simp) hbc
            (Or.inl ⟨hbi.trans hci.symm, hadj10_F1 _ _ hb2 hc2 hb2c2⟩)
      · exact hac (hout_eq a c ha hc hai hci)
    · exact hab (hout_eq a b ha hb hai hbi)

private lemma graphGk_copy0_colored {k : ℕ} (hk : 2 ≤ k) {B : Set (Fin k × Fin 14)}
    (hB0 : ∀ b ∈ ({4, 5, 6, 10, 13} : Finset (Fin 14)), (⟨0, by omega⟩, b) ∈ B) :
    ∀ b : Fin 14, (⟨0, by omega⟩, b) ∈ (graphGk k).zeroForcingClosure B := by
  let i0 : Fin k := ⟨0, by omega⟩
  have hmem0 : ∀ b ∈ ({4, 5, 6, 10, 13} : Finset (Fin 14)),
      (i0, b) ∈ (graphGk k).zeroForcingClosure B :=
    fun b hb ↦ (graphGk k).subset_zeroForcingClosure B (hB0 b hb)
  have hstep : ∀ (u v : Fin 14) (S : Finset (Fin 14)),
      u ≠ 10 → u ≠ 0 →
      u ∈ S → graphF1.Adj u v → (∀ w : Fin 14, graphF1.Adj u w → w ≠ v → w ∈ S) →
      (∀ w ∈ S, (i0, w) ∈ (graphGk k).zeroForcingClosure B) →
      (i0, v) ∈ (graphGk k).zeroForcingClosure B := by
    intro u v S hu10 hu0 huS huv hoth hS
    refine mem_zeroForcingClosure_of_unique_uncolored (hS u huS) (Or.inl ⟨rfl, huv⟩) ?_
    rintro ⟨a, b⟩ hadj hne
    rcases hadj with ⟨rfl, hab⟩ | ⟨_, ⟨_, h2, _⟩ | ⟨_, _, h3⟩⟩
    · exact hS b (hoth b hab fun h ↦ hne (Prod.ext rfl h))
    · exact absurd h2 hu10
    · exact absurd h3 hu0
  have c12 := hstep 5 12 {4, 5, 6, 10, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ hmem0 w hw)
  have c3 := hstep 4 3 {4, 5, 6, 10, 12, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c12 | exact hmem0 4 (by decide) | exact hmem0 5 (by decide) |
          exact hmem0 6 (by decide) | exact hmem0 10 (by decide) | exact hmem0 13 (by decide))
  have c7 := hstep 6 7 {3, 4, 5, 6, 10, 12, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c3 | exact c12 | exact hmem0 4 (by decide) | exact hmem0 5 (by decide) |
          exact hmem0 6 (by decide) | exact hmem0 10 (by decide) | exact hmem0 13 (by decide))
  have c8 := hstep 7 8 {3, 4, 5, 6, 7, 10, 12, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c7 | exact c3 | exact c12 | exact hmem0 4 (by decide) |
          exact hmem0 5 (by decide) | exact hmem0 6 (by decide) | exact hmem0 10 (by decide) |
          exact hmem0 13 (by decide))
  have c9 := hstep 13 9 {3, 4, 5, 6, 7, 8, 10, 12, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c8 | exact c7 | exact c3 | exact c12 | exact hmem0 4 (by decide) |
          exact hmem0 5 (by decide) | exact hmem0 6 (by decide) | exact hmem0 10 (by decide) |
          exact hmem0 13 (by decide))
  have c11 := hstep 9 11 {3, 4, 5, 6, 7, 8, 9, 10, 12, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c9 | exact c8 | exact c7 | exact c3 | exact c12 |
          exact hmem0 4 (by decide) | exact hmem0 5 (by decide) | exact hmem0 6 (by decide) |
          exact hmem0 10 (by decide) | exact hmem0 13 (by decide))
  have c2 := hstep 3 2 {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c11 | exact c9 | exact c8 | exact c7 | exact c3 | exact c12 |
          exact hmem0 4 (by decide) | exact hmem0 5 (by decide) | exact hmem0 6 (by decide) |
          exact hmem0 10 (by decide) | exact hmem0 13 (by decide))
  have c1 := hstep 2 1 {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c2 | exact c11 | exact c9 | exact c8 | exact c7 | exact c3 |
          exact c12 | exact hmem0 4 (by decide) | exact hmem0 5 (by decide) |
          exact hmem0 6 (by decide) | exact hmem0 10 (by decide) | exact hmem0 13 (by decide))
  have c0 := hstep 1 0 {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c1 | exact c2 | exact c11 | exact c9 | exact c8 | exact c7 |
          exact c3 | exact c12 | exact hmem0 4 (by decide) | exact hmem0 5 (by decide) |
          exact hmem0 6 (by decide) | exact hmem0 10 (by decide) | exact hmem0 13 (by decide))
  intro b
  fin_cases b
  all_goals
    first | exact c0 | exact c1 | exact c2 | exact c3 | exact c7 | exact c8 |
      exact c9 | exact c11 | exact c12 | exact hmem0 4 (by decide) | exact hmem0 5 (by decide) |
      exact hmem0 6 (by decide) | exact hmem0 10 (by decide) | exact hmem0 13 (by decide)

private lemma graphGk_copy_tail_colored {k : ℕ} (hk : 2 ≤ k) {B : Set (Fin k × Fin 14)}
    (i : Fin k) (hi0 : i.val ≠ 0)
    (h0 : (i, 0) ∈ (graphGk k).zeroForcingClosure B)
    (h10 : (i, 10) ∈ (graphGk k).zeroForcingClosure B)
    (h5 : (i, 5) ∈ (graphGk k).zeroForcingClosure B)
    (h11 : (i, 11) ∈ (graphGk k).zeroForcingClosure B)
    (h13 : (i, 13) ∈ (graphGk k).zeroForcingClosure B)
    (hprev : (⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩, 10) ∈
      (graphGk k).zeroForcingClosure B) :
    ∀ b : Fin 14, (i, b) ∈ (graphGk k).zeroForcingClosure B := by
  let prev : Fin k := ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
  have hprev_ne : prev ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [prev] at hv
    have : i.val + (k - 1) = (i.val - 1) + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hprev_step : (prev.val + 1) % k = i.val := by
    dsimp [prev]
    rw [Nat.mod_add_mod, show i.val + (k - 1) + 1 = i.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have c1 : (i, 1) ∈ (graphGk k).zeroForcingClosure B := by
    refine mem_zeroForcingClosure_of_unique_uncolored
      h0 (Or.inl ⟨rfl, (by decide : graphF1.Adj 0 1)⟩) ?_
    rintro ⟨a, b⟩ hadj hne
    rcases hadj with ⟨rfl, hb⟩ | ⟨_, ⟨_, h2, _⟩ | ⟨hmod, rfl, _⟩⟩
    · have hb10 : b = 10 := by
        have hiff : ∀ x : Fin 14, graphF1.Adj 0 x → x ≠ 1 → x = 10 := by decide
        exact hiff b hb (fun h ↦ hne (Prod.ext rfl h))
      subst hb10; exact h10
    · cases h2
    · have ha_prev : a = prev := by
        ext; dsimp [prev]
        have hstep : (a.val + 1 + (k - 1)) % k = (i.val + (k - 1)) % k :=
          calc (a.val + 1 + (k - 1)) % k
              = ((a.val + 1) % k + (k - 1)) % k := (Nat.mod_add_mod _ _ _).symm
            _ = (i.val + (k - 1)) % k := by rw [← hmod]
        rwa [show a.val + 1 + (k - 1) = a.val + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt a.isLt] at hstep
      subst ha_prev; exact hprev
  have hstep : ∀ (u v : Fin 14) (S : Finset (Fin 14)),
      u ≠ 10 → u ≠ 0 →
      u ∈ S → graphF1.Adj u v → (∀ w : Fin 14, graphF1.Adj u w → w ≠ v → w ∈ S) →
      (∀ w ∈ S, (i, w) ∈ (graphGk k).zeroForcingClosure B) →
      (i, v) ∈ (graphGk k).zeroForcingClosure B := by
    intro u v S hu10 hu0 huS huv hoth hS
    refine mem_zeroForcingClosure_of_unique_uncolored (hS u huS) (Or.inl ⟨rfl, huv⟩) ?_
    rintro ⟨a, b⟩ hadj hne
    rcases hadj with ⟨rfl, hab⟩ | ⟨_, ⟨_, h2, _⟩ | ⟨_, _, h3⟩⟩
    · exact hS b (hoth b hab fun h ↦ hne (Prod.ext rfl h))
    · exact absurd h2 hu10
    · exact absurd h3 hu0
  have c2 := hstep 1 2 {0, 1, 5, 10, 11, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact h0 | exact c1 | exact h5 | exact h10 | exact h11 | exact h13)
  have c3 := hstep 2 3 {0, 1, 2, 5, 10, 11, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c2 | exact h0 | exact c1 | exact h5 | exact h10 | exact h11 | exact h13)
  have c4 := hstep 3 4 {0, 1, 2, 3, 5, 10, 11, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c3 | exact c2 | exact h0 | exact c1 | exact h5 | exact h10 |
          exact h11 | exact h13)
  have c9 := hstep 11 9 {0, 1, 2, 3, 4, 5, 10, 11, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c4 | exact c3 | exact c2 | exact h0 | exact c1 | exact h5 |
          exact h10 | exact h11 | exact h13)
  have c8 := hstep 9 8 {0, 1, 2, 3, 4, 5, 9, 10, 11, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c9 | exact c4 | exact c3 | exact c2 | exact h0 | exact c1 |
          exact h5 | exact h10 | exact h11 | exact h13)
  have c7 := hstep 13 7 {0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c8 | exact c9 | exact c4 | exact c3 | exact c2 | exact h0 |
          exact c1 | exact h5 | exact h10 | exact h11 | exact h13)
  have c6 := hstep 7 6 {0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c7 | exact c8 | exact c9 | exact c4 | exact c3 | exact c2 |
          exact h0 | exact c1 | exact h5 | exact h10 | exact h11 | exact h13)
  have c12 := hstep 5 12 {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | exact c6 | exact c7 | exact c8 | exact c9 | exact c4 | exact c3 |
          exact c2 | exact h0 | exact c1 | exact h5 | exact h10 | exact h11 | exact h13)
  intro b
  fin_cases b
  all_goals
    first | exact h0 | exact c1 | exact c2 | exact c3 | exact c4 | exact h5 |
      exact c6 | exact c7 | exact c8 | exact c9 | exact h10 | exact h11 | exact c12 | exact h13

/-- **Lemma 2.7 (`\label{lem:Gk}`, lines 942–949)**: for every $k \ge 2$, $Z(G_k) = 4k$. -/
theorem graphGk_zeroForcingNumber {k : ℕ} (hk : 2 ≤ k) :
    (graphGk k).zeroForcingNumber = 4 * k := by
  refine le_antisymm ?_ ?_
  · let fib (i : Fin k) : Finset (Fin 14) :=
      if i.val = 0 then {4, 5, 6, 10, 13}
      else if i.val + 1 < k then {5, 10, 11, 13}
      else {5, 11, 13}
    let B : Finset (Fin k × Fin 14) := Finset.univ.filter fun u ↦ u.2 ∈ fib u.1
    have hzf : (graphGk k).IsZeroForcingSet (B : Set (Fin k × Fin 14)) := by
      have hcopy0 : ∀ b : Fin 14,
          (⟨0, by omega⟩, b) ∈ (graphGk k).zeroForcingClosure (B : Set (Fin k × Fin 14)) := by
        refine graphGk_copy0_colored hk fun b hb ↦ ?_
        simp [B, fib, hb]
      have hlast10 :
          (⟨k - 1, by omega⟩, 10) ∈ (graphGk k).zeroForcingClosure (B : Set (Fin k × Fin 14)) := by
        let i0 : Fin k := ⟨0, by omega⟩
        let ilast : Fin k := ⟨k - 1, by omega⟩
        have hne : i0 ≠ ilast := by
          intro h; have hv := congrArg Fin.val h; dsimp [i0, ilast] at hv; omega
        have hmod : (ilast.val + 1) % k = i0.val := by
          dsimp [i0, ilast]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        refine mem_zeroForcingClosure_of_unique_uncolored (hcopy0 0)
          (Or.inr ⟨hne, Or.inr ⟨hmod.symm, rfl, rfl⟩⟩) ?_
        rintro ⟨a, b⟩ hadj hne_ab
        rcases hadj with ⟨rfl, _⟩ | ⟨_, ⟨_, h2, _⟩ | ⟨hmoda, rfl, _⟩⟩
        · exact hcopy0 b
        · cases h2
        · have ha_last : a = ilast := by
            ext; dsimp [i0, ilast] at hmoda ⊢
            have hstep : (a.val + 1 + (k - 1)) % k = (0 + (k - 1)) % k :=
              calc (a.val + 1 + (k - 1)) % k
                  = ((a.val + 1) % k + (k - 1)) % k := (Nat.mod_add_mod _ _ _).symm
                _ = (0 + (k - 1)) % k := by rw [← hmoda]
            rw [show a.val + 1 + (k - 1) = a.val + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt a.isLt, zero_add, Nat.mod_eq_of_lt (by omega)] at hstep
            exact hstep
          subst ha_last; exact absurd rfl hne_ab
      have hprop : ∀ n : ℕ, (hn : n < k) → ∀ b : Fin 14,
          (⟨n, hn⟩, b) ∈ (graphGk k).zeroForcingClosure (B : Set (Fin k × Fin 14)) := by
        intro n
        induction n with
        | zero => intro _; exact hcopy0
        | succ n ih =>
          intro hn
          let prev : Fin k := ⟨n, by omega⟩
          let curr : Fin k := ⟨n + 1, hn⟩
          have hne_pc : prev ≠ curr := by simp [prev, curr]
          have hmod_pc : (prev.val + 1) % k = curr.val := by
            dsimp [prev, curr]; rw [Nat.mod_eq_of_lt hn]
          have hcurr0 : (curr, 0) ∈ (graphGk k).zeroForcingClosure (B : Set (Fin k × Fin 14)) := by
            refine mem_zeroForcingClosure_of_unique_uncolored (ih (by omega) 10)
              (Or.inr ⟨hne_pc, Or.inl ⟨hmod_pc.symm, rfl, rfl⟩⟩) ?_
            rintro ⟨a, b⟩ hadj hne
            rcases hadj with ⟨rfl, _⟩ | ⟨_, ⟨hmoda, _, rfl⟩ | ⟨_, _, h3⟩⟩
            · exact ih (by omega) b
            · have ha_curr : a = curr := by
                ext; dsimp [curr] at hmoda ⊢; rwa [Nat.mod_eq_of_lt hn] at hmoda
              subst ha_curr; exact absurd rfl hne
            · cases h3
          have hcurr10 :
              (curr, 10) ∈ (graphGk k).zeroForcingClosure (B : Set (Fin k × Fin 14)) := by
            by_cases hlt : n + 1 + 1 < k
            · apply (graphGk k).subset_zeroForcingClosure
              simp [B, fib, curr, hlt]
            · have heq_last : curr = ⟨k - 1, by omega⟩ := by ext; dsimp [curr]; omega
              rwa [heq_last]
          have hprev_eq : (⟨(curr.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = prev := by
            ext; dsimp [curr, prev]
            have : n + 1 + (k - 1) = n + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hcurr_ne0 : curr.val ≠ 0 := by dsimp only [curr]; omega
          refine graphGk_copy_tail_colored hk curr (by simp [curr]) hcurr0 hcurr10
            ((graphGk k).subset_zeroForcingClosure _
              (by simp only [B, fib, hcurr_ne0, ↓reduceIte, Finset.mem_coe, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  split_ifs <;> decide))
            ((graphGk k).subset_zeroForcingClosure _
              (by simp only [B, fib, hcurr_ne0, ↓reduceIte, Finset.mem_coe, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  split_ifs <;> decide))
            ((graphGk k).subset_zeroForcingClosure _
              (by simp only [B, fib, hcurr_ne0, ↓reduceIte, Finset.mem_coe, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  split_ifs <;> decide))
            (hprev_eq ▸ ih (by omega) 10)
      rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]
      rintro ⟨i, b⟩
      exact hprop i.val i.isLt b
    have hcard : B.card = 4 * k := by
      have hsplit : B.card = ∑ i : Fin k, (fib i).card := by
        simp only [B, Finset.card_filter]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      rw [hsplit]
      have hterm : ∀ i : Fin k, (fib i).card + (if i.val = k - 1 then 1 else 0) =
          4 + (if i.val = 0 then 1 else 0) := by
        intro i
        dsimp only [fib]
        split_ifs <;> first | omega | decide
      have hsum_eq := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ hterm i)
      rw [Finset.sum_add_distrib] at hsum_eq
      have hlast_sum : (∑ i : Fin k, if i.val = k - 1 then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
        · simp
        · intro i _ hne
          have hv : i.val ≠ k - 1 := fun h ↦ hne (Fin.ext h)
          simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfirst_sum : (∑ i : Fin k, if i.val = 0 then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro i _ hne
          have hv : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [hlast_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm _ 4, hfirst_sum] at hsum_eq
      omega
    calc (graphGk k).zeroForcingNumber
        ≤ (B : Set (Fin k × Fin 14)).ncard :=
          (graphGk k).zeroForcingNumber_le_of_isZeroForcingSet hzf
      _ = B.card := Set.ncard_coe_finset B
      _ = 4 * k := hcard
  · let bridged : Finset (Sym2 (Fin k × Fin 14)) :=
      Finset.univ.image fun i : Fin k ↦
        s((i, 10), (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩, 0))
    have hdel_iso : ((graphGk k).deleteEdges (bridged : Set (Sym2 (Fin k × Fin 14)))) ≃g
        SimpleGraph.disjointUnion (fun _ : Fin k ↦ graphF1) :=
      { toEquiv :=
          { toFun := fun u ↦ ⟨u.1, u.2⟩
            invFun := fun u ↦ (u.1, u.2)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := by
          rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
          simp only [Equiv.coe_fn_mk, disjointUnion_adj,
            deleteEdges_adj, graphGk_adj, Finset.mem_coe,
            Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff, Prod.mk.injEq, bridged]
          refine ⟨fun ⟨hij, hb⟩ ↦ ⟨Or.inl ⟨hij, by subst hij; exact hb⟩, ?_⟩, fun ⟨hadj, hnot⟩ ↦ ?_⟩
          · subst hij
            rintro ⟨i, ⟨⟨rfl, rfl⟩, ⟨hi_eq, rfl⟩⟩ | ⟨⟨hi_eq, rfl⟩, ⟨rfl, rfl⟩⟩⟩
            · have hval := congrArg Fin.val hi_eq
              dsimp only at hval
              rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hlt | heq
              · rw [Nat.mod_eq_of_lt hlt] at hval; omega
              · have hzero : (i.val + 1) % k = 0 := Nat.mod_eq_zero_of_dvd ⟨1, by omega⟩; omega
            · have hval := congrArg Fin.val hi_eq
              dsimp only at hval
              rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hlt | heq
              · rw [Nat.mod_eq_of_lt hlt] at hval; omega
              · have hzero : (i.val + 1) % k = 0 := Nat.mod_eq_zero_of_dvd ⟨1, by omega⟩; omega
          · rcases hadj with ⟨rfl, hb⟩ | ⟨_, ⟨hmod, rfl, rfl⟩ | ⟨hmod, rfl, rfl⟩⟩
            · exact ⟨rfl, hb⟩
            · exfalso
              apply hnot
              refine ⟨i₁, Or.inl ⟨⟨rfl, rfl⟩, ⟨Fin.ext hmod.symm, rfl⟩⟩⟩
            · exfalso
              apply hnot
              refine ⟨i₂, Or.inr ⟨⟨rfl, rfl⟩, ⟨Fin.ext hmod.symm, rfl⟩⟩⟩ }
    have hdel_zf :
        ((graphGk k).deleteEdges (bridged : Set (Sym2 (Fin k × Fin 14)))).zeroForcingNumber =
          5 * k := by
      rw [hdel_iso.zeroForcingNumber_eq, zeroForcingNumber_disjointUnion]
      simp [graphF1_zeroForcingNumber_eq_five, mul_comm]
    have hbridged_le : bridged.card ≤ k :=
      (Finset.card_image_le).trans (by simp)
    have hbound := zeroForcingNumber_deleteEdges_le_add_card (graphGk k) bridged
    rw [hdel_zf] at hbound
    omega

/-- For every $k \ge 2$, the graph $G_k$ has independence number $\alpha(G_k) = 5k$. -/
theorem graphGk_indepNum {k : ℕ} (_hk : 2 ≤ k) : (graphGk k).indepNum = 5 * k := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (graphGk k).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    have hsplit : s.card = ∑ i : Fin k, (Finset.univ.filter fun b : Fin 14 ↦ (i, b) ∈ s).card := by
      have heq : s = (Finset.univ.biUnion fun i : Fin k ↦
          (Finset.univ.filter fun b : Fin 14 ↦ (i, b) ∈ s).map
            ⟨fun b ↦ (i, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
        ext ⟨i, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨i, b, h, rfl⟩, fun ⟨_, _, h, hpair⟩ ↦ hpair ▸ h⟩
      conv_lhs => rw [heq]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      · intro i _ j _ hij
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_map]
        rintro ⟨a, b⟩ ⟨b₁, _, hb₁⟩ ⟨b₂, _, hb₂⟩
        have hi1 : i = a := congrArg Prod.fst hb₁
        have hi2 : j = a := congrArg Prod.fst hb₂
        exact hij (hi1.trans hi2.symm)
    rw [hsplit]
    have hcopy_le : ∀ i : Fin k,
        (Finset.univ.filter fun b : Fin 14 ↦ (i, b) ∈ s).card ≤ 5 := by
      intro i
      let si : Finset (Fin 14) := Finset.univ.filter fun b : Fin 14 ↦ (i, b) ∈ s
      have hind_i : graphF1.IsIndepSet (si : Set (Fin 14)) := by
        intro x hx y hy hxy hadj
        simp only [si, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
        exact hs.isIndepSet hx hy (fun h ↦ hxy (congrArg Prod.snd h)) (Or.inl ⟨rfl, hadj⟩)
      exact hind_i.card_le_indepNum.trans_eq graphF1_indepNum_eq_five
    exact (Finset.sum_le_sum fun i _ ↦ hcopy_le i).trans (by simp [mul_comm])
  · let I : Finset (Fin k × Fin 14) :=
      Finset.univ.filter fun u : Fin k × Fin 14 ↦ u.2 ∈ ({1, 3, 5, 7, 9} : Finset (Fin 14))
    have hind : (graphGk k).IsIndepSet (I : Set (Fin k × Fin 14)) := by
      have hind_F1 : ∀ x ∈ ({1, 3, 5, 7, 9} : Finset (Fin 14)),
          ∀ y ∈ ({1, 3, 5, 7, 9} : Finset (Fin 14)), ¬ graphF1.Adj x y := by decide
      intro u hu v hv huv hadj
      simp only [I, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      rcases hadj with ⟨_, h2⟩ | ⟨_, ⟨_, hu10, _⟩ | ⟨_, _, hu0⟩⟩
      · exact hind_F1 u.2 hu v.2 hv h2
      · rw [hu10] at hu; revert hu; decide
      · rw [hu0] at hu; revert hu; decide
    have hcard : I.card = 5 * k := by
      have hsplit : I.card = ∑ _i : Fin k, ({1, 3, 5, 7, 9} : Finset (Fin 14)).card := by
        simp only [I, Finset.card_filter]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.sum_boole, Nat.cast_id]
        rfl
      rw [hsplit]
      have hc5 : ({1, 3, 5, 7, 9} : Finset (Fin 14)).card = 5 := by decide
      simp [hc5, mul_comm]
    exact hcard ▸ hind.card_le_indepNum

/-- **Counterexample to Question 2 (`\eqref{z<3/4alpha}`, lines 672–951)**: for every $k \ge 2$,
$G_k$ is a connected claw-free cubic graph satisfying $Z(G_k) = \frac{4}{5}\alpha(G_k) >
\frac{3}{4}\alpha(G_k)$. -/
theorem graphGk_counterexample_three_fourths {k : ℕ} (hk : 2 ≤ k) :
    3 * (graphGk k).indepNum < 4 * (graphGk k).zeroForcingNumber := by
  rw [graphGk_indepNum hk, graphGk_zeroForcingNumber hk]
  omega

end GraphGk

end Papers.arxiv_2607_12890
