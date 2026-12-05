module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Del Gaudio, Manos Chatzakis,
   Gayathiri Ravendirane, Botao Peng, Themis Palpanas, "DaiSy: A Library for Scalable Data
   Series Similarity Search", arXiv:2603.27719, https://arxiv.org/abs/2603.27719. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27719.DataSeries

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Time Warping (DTW), DP Optimality, and Envelope Lower-Bounding (`LB_Keogh`)

This module formalizes valid Dynamic Time Warping (DTW) alignment paths, dynamic programming
computation and exact optimality over all valid warping paths, band-constrained DTW, and the
exact Keogh envelope lower bound (`LB_Keogh`), corresponding to Sections 2 and 3.2 of Del Gaudio
et al., *DaiSy: A Library for Scalable Data Series Similarity Search* (`arXiv:2603.27719`,
`main.tex:148, 238–241`).

## Main definitions

- `Papers.arxiv_2603_27719.IsWarpingStep`, `Papers.arxiv_2603_27719.IsWarpingChain`, and
  `Papers.arxiv_2603_27719.WarpingPathTo`: valid DTW warping paths from `(0, 0)` to `(i, j)`
  (`main.tex:148`).
- `Papers.arxiv_2603_27719.pathCost`: cumulative squared cost along a warping path.
- `Papers.arxiv_2603_27719.dtwDP` and `Papers.arxiv_2603_27719.dtwSq`: exact dynamic
  programming DTW squared distance (`main.tex:148`).
- `Papers.arxiv_2603_27719.InWarpingBand`, `Papers.arxiv_2603_27719.bandUpper`,
  `Papers.arxiv_2603_27719.bandLower`, and `Papers.arxiv_2603_27719.lbKeoghSq`:
  Sakoe-Chiba band constraint and Keogh envelope lower bound (`main.tex:241`).

## Main results

- `dtwSq_le_pathCost` and `exists_optimal_warpingPath`: `dtwSq` equals the exact minimum
  cumulative cost over all valid warping paths (`main.tex:148`).
- `dtwSq_nonneg`, `dtwSq_self`, `dtwSq_symm`, and `dtwSq_le_l2Sq`: core metric-like
  properties and domination by `L2 Squared`.
- `lbKeoghSq_le_pathCost`: exact lower-bound guarantee of `LB_Keogh` for every valid
  band-constrained warping path (`main.tex:241`).
- `lbKeoghPrefix_mono` and `lbKeoghPrefix_le_lbKeoghSq`: monotonicity of partial sums for
  early termination (`main.tex:240`).
-/

public section

namespace Papers.arxiv_2603_27719

/-! ### Valid Warping Paths (`main.tex:148`) -/

/-- A valid single DTW warping step on the `m × n` alignment grid: vertical `(1, 0)`,
horizontal `(0, 1)`, or diagonal `(1, 1)` (`main.tex:148`). -/
public def IsWarpingStep {m n : ℕ} (a b : Fin m × Fin n) : Prop :=
  (b.1.1 = a.1.1 + 1 ∧ b.2.1 = a.2.1) ∨
  (b.1.1 = a.1.1 ∧ b.2.1 = a.2.1 + 1) ∨
  (b.1.1 = a.1.1 + 1 ∧ b.2.1 = a.2.1 + 1)

/-- Vertical warping step `(i, j) → (i + 1, j)`. -/
public theorem isWarpingStep_vert {m n : ℕ} {a b : Fin m × Fin n}
    (h1 : b.1.1 = a.1.1 + 1) (h2 : b.2.1 = a.2.1) : IsWarpingStep a b := by
  exact Or.inl ⟨h1, h2⟩

/-- Horizontal warping step `(i, j) → (i, j + 1)`. -/
public theorem isWarpingStep_horiz {m n : ℕ} {a b : Fin m × Fin n}
    (h1 : b.1.1 = a.1.1) (h2 : b.2.1 = a.2.1 + 1) : IsWarpingStep a b := by
  exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- Diagonal warping step `(i, j) → (i + 1, j + 1)`. -/
public theorem isWarpingStep_diag {m n : ℕ} {a b : Fin m × Fin n}
    (h1 : b.1.1 = a.1.1 + 1) (h2 : b.2.1 = a.2.1 + 1) : IsWarpingStep a b := by
  exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- Consecutive cells in a warping path satisfy `IsWarpingStep`. -/
public inductive IsWarpingChain {m n : ℕ} : List (Fin m × Fin n) → Prop
  | nil : IsWarpingChain []
  | singleton (a : Fin m × Fin n) : IsWarpingChain [a]
  | cons {a b : Fin m × Fin n} {l : List (Fin m × Fin n)}
      (hstep : IsWarpingStep a b) (htail : IsWarpingChain (b :: l)) :
      IsWarpingChain (a :: b :: l)

private theorem isWarpingStep_sum_lt {m n : ℕ} {a b : Fin m × Fin n}
    (h : IsWarpingStep a b) : a.1.1 + a.2.1 < b.1.1 + b.2.1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private theorem isWarpingChain_append_singleton {m n : ℕ} :
    ∀ {l : List (Fin m × Fin n)}, IsWarpingChain l → (hne : l ≠ []) →
      {b : Fin m × Fin n} → IsWarpingStep (l.getLast hne) b →
      IsWarpingChain (l ++ [b])
  | [], _, hne, _, _ => absurd rfl hne
  | [a], _, _, b, hstep => by
      simp only [List.getLast_singleton] at hstep
      exact IsWarpingChain.cons hstep (IsWarpingChain.singleton b)
  | a :: c :: rest, IsWarpingChain.cons h1 h2, _, b, hstep => by
      have hne' : c :: rest ≠ [] := List.cons_ne_nil c rest
      have hlast : (a :: c :: rest).getLast (List.cons_ne_nil a _) = (c :: rest).getLast hne' :=
        List.getLast_cons hne'
      rw [hlast] at hstep
      have htail := isWarpingChain_append_singleton h2 hne' hstep
      simpa using IsWarpingChain.cons h1 htail

private theorem isWarpingChain_snoc_cases {m n : ℕ} :
    ∀ {l : List (Fin m × Fin n)}, IsWarpingChain l → (hne : l ≠ []) →
      l = [l.head hne] ∨
      ∃ (pre : List (Fin m × Fin n)) (hpre : pre ≠ []),
        l = pre ++ [l.getLast hne] ∧
        pre.head hpre = l.head hne ∧
        IsWarpingChain pre ∧
        IsWarpingStep (pre.getLast hpre) (l.getLast hne)
  | [], _, hne => absurd rfl hne
  | [a], _, _ => Or.inl rfl
  | a :: b :: rest, IsWarpingChain.cons hstep htail, _ => by
      have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
      have hlast : (a :: b :: rest).getLast (List.cons_ne_nil a _) = (b :: rest).getLast hne' :=
        List.getLast_cons hne'
      rcases isWarpingChain_snoc_cases htail hne' with hsing | ⟨pre', hpre', heq, hhd, hch, hst⟩
      · simp only [List.head_cons] at hsing
        cases hsing
        refine Or.inr ⟨[a], List.cons_ne_nil a [], rfl, rfl, IsWarpingChain.singleton a, ?_⟩
        simpa using hstep
      · refine Or.inr ⟨a :: pre', List.cons_ne_nil a pre', ?_, rfl, ?_, ?_⟩
        · rw [hlast]
          simpa using congrArg (List.cons a) heq
        · cases hpre_cases : pre' with
          | nil => exact absurd hpre_cases hpre'
          | cons p ps =>
              simp only [hpre_cases, List.head_cons] at hhd
              subst hhd
              rw [hpre_cases] at hch
              exact IsWarpingChain.cons hstep hch
        · rw [hlast, List.getLast_cons hpre']
          exact hst

private theorem isWarpingChain_strictMono_sum {m n : ℕ} :
    ∀ {l : List (Fin m × Fin n)}, IsWarpingChain l →
      l.Pairwise (fun a b ↦ a.1.1 + a.2.1 < b.1.1 + b.2.1)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, IsWarpingChain.cons hstep htail => by
      have hpw := isWarpingChain_strictMono_sum htail
      refine List.Pairwise.cons ?_ hpw
      intro c hc
      have hab : a.1.1 + a.2.1 < b.1.1 + b.2.1 := isWarpingStep_sum_lt hstep
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hab
      · exact lt_trans hab (List.rel_of_pairwise_cons hpw hc')

private theorem isWarpingChain_nodup {m n : ℕ} {l : List (Fin m × Fin n)}
    (hc : IsWarpingChain l) : l.Nodup :=
  (isWarpingChain_strictMono_sum hc).imp fun h heq ↦ by
    subst heq
    exact lt_irrefl _ h

private theorem isWarpingChain_exists_fst_eq {m n : ℕ} :
    ∀ {l : List (Fin m × Fin n)}, IsWarpingChain l → (hne : l ≠ []) → {k : ℕ} →
      (l.head hne).1.1 ≤ k → k ≤ (l.getLast hne).1.1 →
      ∃ c ∈ l, c.1.1 = k
  | [], _, hne, _, _, _ => absurd rfl hne
  | [a], _, _, k, hlo, hhi => by
      simp only [List.head_cons, List.getLast_singleton] at hlo hhi
      exact ⟨a, List.mem_singleton_self a, by omega⟩
  | a :: b :: rest, IsWarpingChain.cons hstep htail, _, k, hlo, hhi => by
      simp only [List.head_cons] at hlo
      have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
      rw [List.getLast_cons hne'] at hhi
      by_cases hka : k = a.1.1
      · exact ⟨a, List.mem_cons_self, hka.symm⟩
      · have hb_le : b.1.1 ≤ a.1.1 + 1 := by
          rcases hstep with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        have hbk : b.1.1 ≤ k := by omega
        rcases isWarpingChain_exists_fst_eq htail hne' hbk hhi with ⟨c, hc, hck⟩
        exact ⟨c, List.mem_cons_of_mem a hc, hck⟩

/-- A valid DTW warping path from `(0, 0)` to `(i, j)` on the `m × n` alignment grid
(`main.tex:148`). -/
@[ext] public structure WarpingPathTo (m n : ℕ) (i : Fin m) (j : Fin n) where
  /-- Sequence of grid alignment cells. -/
  cells : List (Fin m × Fin n)
  /-- The cell list is nonempty. -/
  nonempty : cells ≠ []
  /-- Boundary condition: starts at `(0, 0)`. -/
  head_eq : cells.head nonempty = (⟨0, Nat.zero_lt_of_lt i.2⟩, ⟨0, Nat.zero_lt_of_lt j.2⟩)
  /-- Boundary condition: ends at `(i, j)`. -/
  last_eq : cells.getLast nonempty = (i, j)
  /-- Continuity and monotonicity along consecutive cells. -/
  chain : IsWarpingChain cells

/-- A complete valid DTW warping path between series of lengths `m > 0` and `n > 0`, running
from `(0, 0)` to `(m - 1, n - 1)` (`main.tex:148`). -/
public abbrev WarpingPath (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Type :=
  WarpingPathTo m n ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- Pointwise squared alignment cost at cell `c = (i, j)`. -/
public def cellCost {m n : ℕ} (T : DataSeries m) (S : DataSeries n) (c : Fin m × Fin n) : ℝ :=
  (T c.1 - S c.2) ^ 2

/-- Cumulative squared cost along a warping path (`main.tex:148`). -/
public def pathCost {m n : ℕ} {i : Fin m} {j : Fin n}
    (T : DataSeries m) (S : DataSeries n) (p : WarpingPathTo m n i j) : ℝ :=
  (p.cells.map (cellCost T S)).sum

/-- Explicit list-sum formula for `pathCost`. -/
public theorem pathCost_eq_sum {m n : ℕ} {i : Fin m} {j : Fin n}
    (T : DataSeries m) (S : DataSeries n) (p : WarpingPathTo m n i j) :
    pathCost T S p = (p.cells.map (fun c ↦ (T c.1 - S c.2) ^ 2)).sum := by
  rfl

/-- Every warping path has nonnegative cumulative cost. -/
public theorem pathCost_nonneg {m n : ℕ} {i : Fin m} {j : Fin n}
    (T : DataSeries m) (S : DataSeries n) (p : WarpingPathTo m n i j) :
    0 ≤ pathCost T S p := by
  unfold pathCost
  refine List.sum_nonneg ?_
  intro r hr
  rcases List.mem_map.mp hr with ⟨c, _, rfl⟩
  exact sq_nonneg _

/-- Every valid warping path visits pairwise distinct grid cells. -/
public theorem WarpingPathTo.nodup {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : WarpingPathTo m n i j) : p.cells.Nodup :=
  isWarpingChain_nodup p.chain

private def appendCell {m n : ℕ} {i' i : Fin m} {j' j : Fin n}
    (p : WarpingPathTo m n i' j') (hstep : IsWarpingStep (i', j') (i, j)) :
    WarpingPathTo m n i j where
  cells := p.cells ++ [(i, j)]
  nonempty := by simp
  head_eq := by
    rw [List.head_append_of_ne_nil p.nonempty, p.head_eq]
  last_eq := by
    simp
  chain := isWarpingChain_append_singleton p.chain p.nonempty (by rw [p.last_eq]; exact hstep)

private theorem pathCost_appendCell {m n : ℕ} {i' i : Fin m} {j' j : Fin n}
    (T : DataSeries m) (S : DataSeries n)
    (p : WarpingPathTo m n i' j') (hstep : IsWarpingStep (i', j') (i, j)) :
    pathCost T S (appendCell p hstep) = pathCost T S p + (T i - S j) ^ 2 := by
  unfold pathCost appendCell cellCost
  simp

/-! ### Dynamic Programming DTW and Exact Optimality (`main.tex:148`) -/

/-- Dynamic programming table for squared Dynamic Time Warping cost up to `(i, j)`. -/
public noncomputable def dtwDP {m n : ℕ} (T : DataSeries m) (S : DataSeries n)
    (i : Fin m) (j : Fin n) : ℝ :=
  (T i - S j) ^ 2 +
    if hi : 0 < i.1 then
      if hj : 0 < j.1 then
        min (dtwDP T S ⟨i.1 - 1, by omega⟩ j)
          (min (dtwDP T S i ⟨j.1 - 1, by omega⟩)
            (dtwDP T S ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩))
      else
        dtwDP T S ⟨i.1 - 1, by omega⟩ j
    else if hj : 0 < j.1 then
      dtwDP T S i ⟨j.1 - 1, by omega⟩
    else
      0
termination_by i.1 + j.1

/-- Dynamic Time Warping squared distance between two nonempty data series `T` and `S`
(`main.tex:148`). -/
public noncomputable def dtwSq {m n : ℕ} (T : DataSeries m) (S : DataSeries n)
    (hm : 0 < m) (hn : 0 < n) : ℝ :=
  dtwDP T S ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

private theorem dtwDP_nonneg_aux {m n : ℕ} (T : DataSeries m) (S : DataSeries n) :
    ∀ (k : ℕ) (i : Fin m) (j : Fin n), i.1 + j.1 = k → 0 ≤ dtwDP T S i j := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro i j hk
      unfold dtwDP
      have hsq : 0 ≤ (T i - S j) ^ 2 := sq_nonneg _
      split_ifs with hi hj hj'
      · have h1 := ih (i.1 - 1 + j.1) (by omega) ⟨i.1 - 1, by omega⟩ j rfl
        have h2 := ih (i.1 + (j.1 - 1)) (by omega) i ⟨j.1 - 1, by omega⟩ rfl
        have h3 := ih (i.1 - 1 + (j.1 - 1)) (by omega)
          ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ rfl
        have hmin : 0 ≤ min (dtwDP T S ⟨i.1 - 1, by omega⟩ j)
            (min (dtwDP T S i ⟨j.1 - 1, by omega⟩)
              (dtwDP T S ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩)) :=
          le_min h1 (le_min h2 h3)
        linarith
      · have h1 := ih (i.1 - 1 + j.1) (by omega) ⟨i.1 - 1, by omega⟩ j rfl
        linarith
      · have h2 := ih (i.1 + (j.1 - 1)) (by omega) i ⟨j.1 - 1, by omega⟩ rfl
        linarith
      · linarith

/-- `dtwSq` is nonnegative. -/
public theorem dtwSq_nonneg {m n : ℕ} (T : DataSeries m) (S : DataSeries n)
    (hm : 0 < m) (hn : 0 < n) : 0 ≤ dtwSq T S hm hn :=
  dtwDP_nonneg_aux T S _ _ _ rfl

private theorem dtwDP_le_pathCost_aux {m n : ℕ} (T : DataSeries m) (S : DataSeries n) :
    ∀ (k : ℕ) (i : Fin m) (j : Fin n) (p : WarpingPathTo m n i j),
      i.1 + j.1 = k → dtwDP T S i j ≤ pathCost T S p := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro i j p hk
      rcases isWarpingChain_snoc_cases p.chain p.nonempty with
        hsing | ⟨pre, hpre, heq, hhd, hch, hst⟩
      · have hlast := p.last_eq
        have hhead := p.head_eq
        have hpair : (i, j) = (⟨0, Nat.zero_lt_of_lt i.2⟩, ⟨0, Nat.zero_lt_of_lt j.2⟩) := by
          rw [← hlast, ← hhead]
          have hgl := congrArg List.getLast? hsing
          simp only [List.getLast?_eq_some_getLast p.nonempty, List.getLast?_singleton,
            Option.some.injEq] at hgl
          exact hgl
        have hi0 : i.1 = 0 := congrArg (fun x ↦ x.1.1) hpair
        have hj0 : j.1 = 0 := congrArg (fun x ↦ x.2.1) hpair
        have hcost : pathCost T S p = (T i - S j) ^ 2 := by
          unfold pathCost cellCost
          rw [hsing, hhead, ← hpair]
          simp
        rw [hcost]
        unfold dtwDP
        simp [hi0, hj0]
      · set c' := pre.getLast hpre
        have hst' : IsWarpingStep c' (i, j) := by
          rw [← p.last_eq]
          exact hst
        let p' : WarpingPathTo m n c'.1 c'.2 :=
          { cells := pre
            nonempty := hpre
            head_eq := by
              rw [hhd, p.head_eq]
            last_eq := rfl
            chain := hch }
        have hsum_lt : c'.1.1 + c'.2.1 < k := by
          rw [← hk]
          exact isWarpingStep_sum_lt hst'
        have hih : dtwDP T S c'.1 c'.2 ≤ pathCost T S p' :=
          ih (c'.1.1 + c'.2.1) hsum_lt c'.1 c'.2 p' rfl
        have hcost : pathCost T S p = pathCost T S p' + (T i - S j) ^ 2 := by
          unfold pathCost cellCost
          rw [heq, p.last_eq]
          simp [p']
        rw [hcost]
        unfold dtwDP
        dsimp only [IsWarpingStep] at hst'
        rcases hst' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi : 0 < i.1 := by omega
          have hc1 : c'.1 = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hc2 : c'.2 = j := Fin.ext h2.symm
          have hdp_eq : dtwDP T S ⟨i.1 - 1, by omega⟩ j = dtwDP T S c'.1 c'.2 := by
            rw [hc1, hc2]
          simp only [hi, ↓reduceDIte]
          split_ifs with hj
          · have hmin : min (dtwDP T S ⟨i.1 - 1, by omega⟩ j)
                (min (dtwDP T S i ⟨j.1 - 1, by omega⟩)
                  (dtwDP T S ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩)) ≤
                dtwDP T S ⟨i.1 - 1, by omega⟩ j := min_le_left _ _
            linarith
          · linarith
        · have hj : 0 < j.1 := by omega
          have hc1 : c'.1 = i := Fin.ext h1.symm
          have hc2 : c'.2 = ⟨j.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hdp_eq : dtwDP T S i ⟨j.1 - 1, by omega⟩ = dtwDP T S c'.1 c'.2 := by
            rw [hc1, hc2]
          split_ifs with hi
          · have hmin : min (dtwDP T S ⟨i.1 - 1, by omega⟩ j)
                (min (dtwDP T S i ⟨j.1 - 1, by omega⟩)
                  (dtwDP T S ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩)) ≤
                dtwDP T S i ⟨j.1 - 1, by omega⟩ :=
              le_trans (min_le_right _ _) (min_le_left _ _)
            linarith
          · linarith
        · have hi : 0 < i.1 := by omega
          have hj : 0 < j.1 := by omega
          have hc1 : c'.1 = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hc2 : c'.2 = ⟨j.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hdp_eq :
              dtwDP T S ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ = dtwDP T S c'.1 c'.2 := by
            rw [hc1, hc2]
          simp only [hi, hj, ↓reduceDIte]
          have hmin : min (dtwDP T S ⟨i.1 - 1, by omega⟩ j)
              (min (dtwDP T S i ⟨j.1 - 1, by omega⟩)
                (dtwDP T S ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩)) ≤
              dtwDP T S ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          linarith

/-- DTW Optimality Lower Bound (`main.tex:148`): `dtwSq T S` is at most the cumulative cost of
every valid warping path. -/
public theorem dtwSq_le_pathCost {m n : ℕ} (T : DataSeries m) (S : DataSeries n)
    {hm : 0 < m} {hn : 0 < n} (p : WarpingPath m n hm hn) :
    dtwSq T S hm hn ≤ pathCost T S p :=
  dtwDP_le_pathCost_aux T S _ _ _ p rfl

private theorem exists_optimal_warpingPathTo_aux {m n : ℕ}
    (T : DataSeries m) (S : DataSeries n) :
    ∀ (k : ℕ) (i : Fin m) (j : Fin n), i.1 + j.1 = k →
      ∃ p : WarpingPathTo m n i j, pathCost T S p = dtwDP T S i j := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro i j hk
      by_cases hi : 0 < i.1
      · by_cases hj : 0 < j.1
        · let i' : Fin m := ⟨i.1 - 1, by omega⟩
          let j' : Fin n := ⟨j.1 - 1, by omega⟩
          have hi' : i'.1 = i.1 - 1 := rfl
          have hj' : j'.1 = j.1 - 1 := rfl
          rcases ih (i'.1 + j.1) (by omega) i' j rfl with ⟨p₁, hp₁⟩
          rcases ih (i.1 + j'.1) (by omega) i j' rfl with ⟨p₂, hp₂⟩
          rcases ih (i'.1 + j'.1) (by omega) i' j' rfl with ⟨p₃, hp₃⟩
          have hdp :
              dtwDP T S i j =
                (T i - S j) ^ 2 +
                  min (dtwDP T S i' j) (min (dtwDP T S i j') (dtwDP T S i' j')) := by
            conv_lhs => unfold dtwDP
            simp [hi, hj, i', j']
          by_cases h12 : dtwDP T S i' j ≤ min (dtwDP T S i j') (dtwDP T S i' j')
          · refine ⟨appendCell p₁ (isWarpingStep_vert (by dsimp only; omega) rfl), ?_⟩
            rw [pathCost_appendCell, hp₁, hdp, min_eq_left h12]
            ring
          · by_cases h23 : dtwDP T S i j' ≤ dtwDP T S i' j'
            · refine ⟨appendCell p₂ (isWarpingStep_horiz rfl (by dsimp only; omega)), ?_⟩
              rw [pathCost_appendCell, hp₂, hdp, min_eq_right (le_of_not_ge h12),
                min_eq_left h23]
              ring
            · refine ⟨appendCell p₃
                (isWarpingStep_diag (by dsimp only; omega) (by dsimp only; omega)), ?_⟩
              rw [pathCost_appendCell, hp₃, hdp, min_eq_right (le_of_not_ge h12),
                min_eq_right (le_of_not_ge h23)]
              ring
        · let i' : Fin m := ⟨i.1 - 1, by omega⟩
          have hi' : i'.1 = i.1 - 1 := rfl
          rcases ih (i'.1 + j.1) (by omega) i' j rfl with ⟨p₁, hp₁⟩
          refine ⟨appendCell p₁ (isWarpingStep_vert (by dsimp only; omega) rfl), ?_⟩
          rw [pathCost_appendCell, hp₁]
          conv_rhs => unfold dtwDP
          simp only [hi, hj, ↓reduceDIte, i']
          ring
      · by_cases hj : 0 < j.1
        · let j' : Fin n := ⟨j.1 - 1, by omega⟩
          have hj' : j'.1 = j.1 - 1 := rfl
          rcases ih (i.1 + j'.1) (by omega) i j' rfl with ⟨p₂, hp₂⟩
          refine ⟨appendCell p₂ (isWarpingStep_horiz rfl (by dsimp only; omega)), ?_⟩
          rw [pathCost_appendCell, hp₂]
          conv_rhs => unfold dtwDP
          simp only [hi, hj, ↓reduceDIte, j']
          ring
        · have hi0 : i = ⟨0, Nat.zero_lt_of_lt i.2⟩ := Fin.ext (by dsimp only; omega)
          have hj0 : j = ⟨0, Nat.zero_lt_of_lt j.2⟩ := Fin.ext (by dsimp only; omega)
          refine ⟨{
            cells := [(i, j)]
            nonempty := List.cons_ne_nil _ _
            head_eq := by simp [hi0, hj0]
            last_eq := rfl
            chain := IsWarpingChain.singleton (i, j) }, ?_⟩
          unfold pathCost cellCost
          conv_rhs => unfold dtwDP
          simp [hi, hj]

/-- Existence of an Optimal Warping Path (`main.tex:148`): there exists a valid warping path
whose cumulative squared cost attains `dtwSq T S`. Combined with `dtwSq_le_pathCost`, this
proves `dtwSq` is the exact minimum cumulative cost over all valid warping paths. -/
public theorem exists_optimal_warpingPath {m n : ℕ} (T : DataSeries m) (S : DataSeries n)
    (hm : 0 < m) (hn : 0 < n) :
    ∃ p : WarpingPath m n hm hn, pathCost T S p = dtwSq T S hm hn :=
  exists_optimal_warpingPathTo_aux T S _ _ _ rfl

private theorem dtwDP_symm_aux {m n : ℕ} (T : DataSeries m) (S : DataSeries n) :
    ∀ (k : ℕ) (i : Fin m) (j : Fin n), i.1 + j.1 = k →
      dtwDP T S i j = dtwDP S T j i := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro i j hk
      conv_lhs => unfold dtwDP
      conv_rhs => unfold dtwDP
      have hsq : (T i - S j) ^ 2 = (S j - T i) ^ 2 := by ring
      rw [hsq]
      by_cases hi : 0 < i.1 <;> by_cases hj : 0 < j.1
      · simp only [hi, hj, ↓reduceDIte]
        have h1 := ih (i.1 - 1 + j.1) (by omega) ⟨i.1 - 1, by omega⟩ j rfl
        have h2 := ih (i.1 + (j.1 - 1)) (by omega) i ⟨j.1 - 1, by omega⟩ rfl
        have h3 := ih (i.1 - 1 + (j.1 - 1)) (by omega)
          ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ rfl
        rw [h1, h2, h3, min_left_comm]
      · simp only [hi, hj, ↓reduceDIte]
        rw [ih (i.1 - 1 + j.1) (by omega) ⟨i.1 - 1, by omega⟩ j rfl]
      · simp only [hi, hj, ↓reduceDIte]
        rw [ih (i.1 + (j.1 - 1)) (by omega) i ⟨j.1 - 1, by omega⟩ rfl]
      · simp [hi, hj]

/-- Dynamic Time Warping squared distance is symmetric. -/
public theorem dtwSq_symm {m n : ℕ} (T : DataSeries m) (S : DataSeries n)
    (hm : 0 < m) (hn : 0 < n) :
    dtwSq T S hm hn = dtwSq S T hn hm :=
  dtwDP_symm_aux T S _ _ _ rfl

private def diagPathAux {n : ℕ} (hn : 0 < n) :
    ∀ (k : ℕ) (hk : k < n), WarpingPathTo n n ⟨k, hk⟩ ⟨k, hk⟩
  | 0, hk =>
      { cells := [(⟨0, hk⟩, ⟨0, hk⟩)]
        nonempty := List.cons_ne_nil _ _
        head_eq := rfl
        last_eq := rfl
        chain := IsWarpingChain.singleton _ }
  | k + 1, hk =>
      appendCell (diagPathAux hn k (by omega))
        (show IsWarpingStep (⟨k, by omega⟩, ⟨k, by omega⟩) (⟨k + 1, hk⟩, ⟨k + 1, hk⟩) from
          Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem pathCost_diagPathAux {n : ℕ} (hn : 0 < n) (T S : DataSeries n) :
    ∀ (k : ℕ) (hk : k < n),
      pathCost T S (diagPathAux hn k hk) = l2SqPrefix T S (k + 1)
  | 0, hk => by
      unfold diagPathAux pathCost cellCost
      rw [l2SqPrefix_succ_of_lt T S hk, l2SqPrefix_zero]
      simp
  | k + 1, hk => by
      unfold diagPathAux
      rw [pathCost_appendCell, pathCost_diagPathAux hn T S k (by omega),
        l2SqPrefix_succ_of_lt T S hk]

/-- The diagonal warping path `[(0, 0), (1, 1), …, (n - 1, n - 1)]` for equal-length series. -/
public def diagonalWarpingPath {n : ℕ} (hn : 0 < n) : WarpingPath n n hn hn :=
  diagPathAux hn (n - 1) (Nat.sub_lt hn Nat.one_pos)

/-- Cumulative cost along the diagonal warping path equals `L2 Squared` distance. -/
public theorem pathCost_diagonalWarpingPath {n : ℕ} (hn : 0 < n) (T S : DataSeries n) :
    pathCost T S (diagonalWarpingPath hn) = l2Sq T S := by
  unfold diagonalWarpingPath
  rw [pathCost_diagPathAux hn T S (n - 1) (Nat.sub_lt hn Nat.one_pos)]
  have hlen : n ≤ n - 1 + 1 := by omega
  exact l2SqPrefix_eq_l2Sq T S hlen

/-- Dynamic Time Warping squared distance is bounded above by `L2 Squared` distance
(since linear alignment is a valid warping path). -/
public theorem dtwSq_le_l2Sq {n : ℕ} (T S : DataSeries n) (hn : 0 < n) :
    dtwSq T S hn hn ≤ l2Sq T S := by
  calc
    dtwSq T S hn hn ≤ pathCost T S (diagonalWarpingPath hn) :=
      dtwSq_le_pathCost T S (diagonalWarpingPath hn)
    _ = l2Sq T S := pathCost_diagonalWarpingPath hn T S

/-- Dynamic Time Warping distance from a series to itself is zero. -/
@[simp] public theorem dtwSq_self {n : ℕ} (S : DataSeries n) (hn : 0 < n) :
    dtwSq S S hn hn = 0 := by
  have hle : dtwSq S S hn hn ≤ 0 := by
    calc
      dtwSq S S hn hn ≤ l2Sq S S := dtwSq_le_l2Sq S S hn
      _ = 0 := l2Sq_self S
  exact le_antisymm hle (dtwSq_nonneg S S hn hn)

/-! ### Sakoe-Chiba Band & Keogh Envelope Lower Bound (`LB_Keogh`, `main.tex:240–241`) -/

/-- Sakoe-Chiba warping band constraint of radius `r`: every cell `(i, j)` of `p` satisfies
`|i - j| ≤ r`. -/
public def InWarpingBand {m n : ℕ} {i : Fin m} {j : Fin n} (r : ℕ)
    (p : WarpingPathTo m n i j) : Prop :=
  ∀ c ∈ p.cells, Int.natAbs ((c.1.1 : ℤ) - (c.2.1 : ℤ)) ≤ r

/-- Construct `InWarpingBand r p` from a cellwise bound over `p.cells`. -/
public theorem inWarpingBand_of_forall {m n : ℕ} {i : Fin m} {j : Fin n} {r : ℕ}
    {p : WarpingPathTo m n i j}
    (h : ∀ c ∈ p.cells, Int.natAbs ((c.1.1 : ℤ) - (c.2.1 : ℤ)) ≤ r) :
    InWarpingBand r p := by
  exact h

/-- Window of indices `j : Fin n` within band radius `r` of index `i : Fin n`. -/
public def bandWindow {n : ℕ} (r : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) ≤ r)

/-- The band window around `i` always contains `i` itself and is therefore nonempty. -/
public theorem bandWindow_nonempty {n : ℕ} (r : ℕ) (i : Fin n) :
    (bandWindow r i).Nonempty := by
  refine ⟨i, ?_⟩
  simp [bandWindow]

/-- Upper warping envelope `U_i = max_{|i - j| ≤ r} Q_j` of query `Q` (`main.tex:241`). -/
public noncomputable def bandUpper {n : ℕ} (Q : DataSeries n) (r : ℕ) (i : Fin n) : ℝ :=
  (bandWindow r i).sup' (bandWindow_nonempty r i) (fun j ↦ Q j)

/-- `bandUpper Q r i ≤ M` whenever every `Q j` in the band window satisfies `Q j ≤ M`. -/
public theorem bandUpper_le {n : ℕ} (Q : DataSeries n) (r : ℕ) (i : Fin n) {M : ℝ}
    (h : ∀ j ∈ bandWindow r i, Q j ≤ M) :
    bandUpper Q r i ≤ M :=
  Finset.sup'_le (bandWindow_nonempty r i) (fun j ↦ Q j) h

/-- Lower warping envelope `L_i = min_{|i - j| ≤ r} Q_j` of query `Q` (`main.tex:241`). -/
public noncomputable def bandLower {n : ℕ} (Q : DataSeries n) (r : ℕ) (i : Fin n) : ℝ :=
  (bandWindow r i).inf' (bandWindow_nonempty r i) (fun j ↦ Q j)

/-- Pointwise `LB_Keogh` squared penalty at coordinate `i`. -/
public noncomputable def lbKeoghTerm {n : ℕ} (T Q : DataSeries n) (r : ℕ) (i : Fin n) : ℝ :=
  if bandUpper Q r i < T i then
    (T i - bandUpper Q r i) ^ 2
  else if T i < bandLower Q r i then
    (bandLower Q r i - T i) ^ 2
  else
    0

/-- Above the upper warping envelope, `lbKeoghTerm` equals `(T i - bandUpper Q r i) ^ 2`. -/
public theorem lbKeoghTerm_of_gt_upper {n : ℕ} (T Q : DataSeries n) (r : ℕ) (i : Fin n)
    (h : bandUpper Q r i < T i) :
    lbKeoghTerm T Q r i = (T i - bandUpper Q r i) ^ 2 := by
  unfold lbKeoghTerm
  simp [h]

/-- Exact Keogh envelope lower bound `LB_Keogh` (squared) for band-constrained DTW
(`main.tex:241`). -/
public noncomputable def lbKeoghSq {n : ℕ} (T Q : DataSeries n) (r : ℕ) : ℝ :=
  ∑ i : Fin n, lbKeoghTerm T Q r i

/-- Each `lbKeoghTerm` is nonnegative. -/
public theorem lbKeoghTerm_nonneg {n : ℕ} (T Q : DataSeries n) (r : ℕ) (i : Fin n) :
    0 ≤ lbKeoghTerm T Q r i := by
  unfold lbKeoghTerm
  split_ifs <;> positivity

/-- Each pointwise penalty `lbKeoghTerm T Q r i` is at most the total `lbKeoghSq T Q r`. -/
public theorem lbKeoghTerm_le_lbKeoghSq {n : ℕ} (T Q : DataSeries n) (r : ℕ) (i : Fin n) :
    lbKeoghTerm T Q r i ≤ lbKeoghSq T Q r := by
  unfold lbKeoghSq
  exact Finset.single_le_sum (fun j _ ↦ lbKeoghTerm_nonneg T Q r j) (Finset.mem_univ i)

/-- `lbKeoghSq` is nonnegative. -/
public theorem lbKeoghSq_nonneg {n : ℕ} (T Q : DataSeries n) (r : ℕ) :
    0 ≤ lbKeoghSq T Q r :=
  Finset.sum_nonneg fun i _ ↦ lbKeoghTerm_nonneg T Q r i

private theorem lbKeoghTerm_le_sq_of_mem_band {n : ℕ} (T Q : DataSeries n) (r : ℕ)
    {i j : Fin n} (hij : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) ≤ r) :
    lbKeoghTerm T Q r i ≤ (T i - Q j) ^ 2 := by
  have hjmem : j ∈ bandWindow r i := by
    simp only [bandWindow, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hij
  have hle_u : Q j ≤ bandUpper Q r i := Finset.le_sup' (fun k ↦ Q k) hjmem
  have hl_le : bandLower Q r i ≤ Q j := Finset.inf'_le (fun k ↦ Q k) hjmem
  unfold lbKeoghTerm
  split_ifs with hgt hlt
  · have h1 : 0 ≤ T i - bandUpper Q r i := by linarith
    have h2 : T i - bandUpper Q r i ≤ T i - Q j := by linarith
    exact pow_le_pow_left₀ h1 h2 2
  · have h1 : 0 ≤ bandLower Q r i - T i := by linarith
    have h2 : bandLower Q r i - T i ≤ Q j - T i := by linarith
    calc
      (bandLower Q r i - T i) ^ 2 ≤ (Q j - T i) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = (T i - Q j) ^ 2 := by ring
  · exact sq_nonneg _

private theorem sum_toFinset_eq_map_sum {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ {l : List α}, l.Nodup → ∑ c ∈ l.toFinset, f c = (l.map f).sum
  | [], _ => by simp
  | a :: l, hnd => by
      rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd'⟩
      have hnot : a ∉ l.toFinset := by
        simpa [List.mem_toFinset] using hnotmem
      rw [List.toFinset_cons, Finset.sum_insert hnot, sum_toFinset_eq_map_sum f hnd',
        List.map_cons, List.sum_cons]

/-- Exact DTW Lower-Bounding Theorem (`LB_Keogh`, `main.tex:241`): for every nonempty series
`T, Q` of length `n` and every valid warping path `p` lying inside the Sakoe-Chiba band of
radius `r`, `lbKeoghSq T Q r ≤ pathCost T Q p`. -/
public theorem lbKeoghSq_le_pathCost {n : ℕ} (hn : 0 < n) (T Q : DataSeries n) (r : ℕ)
    (p : WarpingPath n n hn hn) (hband : InWarpingBand r p) :
    lbKeoghSq T Q r ≤ pathCost T Q p := by
  classical
  have hex : ∀ i : Fin n, ∃ c ∈ p.cells, c.1 = i := by
    intro i
    have hlo : (p.cells.head p.nonempty).1.1 ≤ i.1 := by
      rw [p.head_eq]
      exact Nat.zero_le _
    have hhi : i.1 ≤ (p.cells.getLast p.nonempty).1.1 := by
      rw [p.last_eq]
      change i.1 ≤ n - 1
      omega
    rcases isWarpingChain_exists_fst_eq p.chain p.nonempty hlo hhi with ⟨c, hc, hci⟩
    exact ⟨c, hc, Fin.ext hci⟩
  choose φ hφ_mem hφ_fst using hex
  have hφ_inj : Function.Injective φ := by
    intro i₁ i₂ heq
    have h := congrArg Prod.fst heq
    rw [hφ_fst i₁, hφ_fst i₂] at h
    exact h
  have hsum_cells :
      ∑ c ∈ p.cells.toFinset, cellCost T Q c = pathCost T Q p := by
    unfold pathCost
    exact sum_toFinset_eq_map_sum (cellCost T Q) p.nodup
  rw [← hsum_cells]
  unfold lbKeoghSq
  calc
    ∑ i : Fin n, lbKeoghTerm T Q r i
        ≤ ∑ i : Fin n, cellCost T Q (φ i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hb := hband (φ i) (hφ_mem i)
          rw [hφ_fst i] at hb
          unfold cellCost
          rw [hφ_fst i]
          exact lbKeoghTerm_le_sq_of_mem_band T Q r hb
    _ = ∑ c ∈ Finset.univ.image φ, cellCost T Q c := by
          rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ hφ_inj h)]
    _ ≤ ∑ c ∈ p.cells.toFinset, cellCost T Q c := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun c _ _ ↦ sq_nonneg _)
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
          exact List.mem_toFinset.mpr (hφ_mem i)

/-- Partial prefix sum of `lbKeoghSq` over the first `m` coordinates (`main.tex:240`). -/
public noncomputable def lbKeoghPrefix {n : ℕ} (T Q : DataSeries n) (r m : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), lbKeoghTerm T Q r i

/-- Partial `LB_Keogh` sums are monotonically non-decreasing in the prefix length
(enabling safe early termination, `main.tex:240`). -/
public theorem lbKeoghPrefix_mono {n : ℕ} (T Q : DataSeries n) (r : ℕ) {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) :
    lbKeoghPrefix T Q r m₁ ≤ lbKeoghPrefix T Q r m₂ := by
  unfold lbKeoghPrefix
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ lbKeoghTerm_nonneg T Q r i)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- Every partial `LB_Keogh` sum is bounded above by the full `lbKeoghSq`. -/
public theorem lbKeoghPrefix_le_lbKeoghSq {n : ℕ} (T Q : DataSeries n) (r m : ℕ) :
    lbKeoghPrefix T Q r m ≤ lbKeoghSq T Q r := by
  unfold lbKeoghPrefix lbKeoghSq
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ ↦ lbKeoghTerm_nonneg T Q r i)

private theorem diagPathAux_inWarpingBand {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ∀ (k : ℕ) (hk : k < n), InWarpingBand r (diagPathAux hn k hk)
  | 0, hk => by
      intro c hc
      unfold diagPathAux at hc
      simp only [List.mem_singleton] at hc
      subst hc
      simp
  | k + 1, hk => by
      intro c hc
      unfold diagPathAux appendCell at hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact diagPathAux_inWarpingBand hn r k (by omega) c hc
      · simp

/-- The diagonal warping path satisfies every Sakoe-Chiba band constraint `r ≥ 0`. -/
public theorem diagonalWarpingPath_inWarpingBand {n : ℕ} (hn : 0 < n) (r : ℕ) :
    InWarpingBand r (diagonalWarpingPath hn) :=
  diagPathAux_inWarpingBand hn r (n - 1) (Nat.sub_lt hn Nat.one_pos)

/-- Band-constrained squared DTW distance with Sakoe-Chiba band radius `r`, defined as the
infimum of cumulative squared costs over all valid warping paths inside band `r`. -/
public noncomputable def bandDtwSq {n : ℕ} (hn : 0 < n) (T Q : DataSeries n) (r : ℕ) : ℝ :=
  sInf { c : ℝ | ∃ p : WarpingPath n n hn hn, InWarpingBand r p ∧ pathCost T Q p = c }

/-- Band-constrained DTW is bounded above by the cost of any valid band-constrained path `p`. -/
public theorem bandDtwSq_le_pathCost {n : ℕ} (hn : 0 < n) (T Q : DataSeries n) (r : ℕ)
    {p : WarpingPath n n hn hn} (hband : InWarpingBand r p) :
    bandDtwSq hn T Q r ≤ pathCost T Q p := by
  unfold bandDtwSq
  refine csInf_le ?_ ⟨p, hband, rfl⟩
  refine ⟨0, ?_⟩
  rintro c ⟨q, _, rfl⟩
  exact pathCost_nonneg T Q q

/-- Exact `LB_Keogh` Lower-Bounding Theorem for band-constrained DTW (`main.tex:241`):
`lbKeoghSq T Q r ≤ bandDtwSq hn T Q r`. -/
public theorem lbKeoghSq_le_bandDtwSq {n : ℕ} (hn : 0 < n) (T Q : DataSeries n) (r : ℕ) :
    lbKeoghSq T Q r ≤ bandDtwSq hn T Q r := by
  unfold bandDtwSq
  refine le_csInf ?_ ?_
  · exact ⟨pathCost T Q (diagonalWarpingPath hn),
      diagonalWarpingPath hn, diagonalWarpingPath_inWarpingBand hn r, rfl⟩
  · rintro c ⟨p, hband, rfl⟩
    exact lbKeoghSq_le_pathCost hn T Q r p hband

/-- Unconstrained DTW lower-bounds band-constrained DTW. -/
public theorem dtwSq_le_bandDtwSq {n : ℕ} (hn : 0 < n) (T Q : DataSeries n) (r : ℕ) :
    dtwSq T Q hn hn ≤ bandDtwSq hn T Q r := by
  unfold bandDtwSq
  refine le_csInf ?_ ?_
  · exact ⟨pathCost T Q (diagonalWarpingPath hn),
      diagonalWarpingPath hn, diagonalWarpingPath_inWarpingBand hn r, rfl⟩
  · rintro c ⟨p, _, rfl⟩
    exact dtwSq_le_pathCost T Q p

/-- Band-constrained DTW is bounded above by `L2 Squared` (via the diagonal warping path). -/
public theorem bandDtwSq_le_l2Sq {n : ℕ} (hn : 0 < n) (T Q : DataSeries n) (r : ℕ) :
    bandDtwSq hn T Q r ≤ l2Sq T Q := by
  unfold bandDtwSq
  rw [← pathCost_diagonalWarpingPath hn T Q]
  refine csInf_le ?_ ⟨diagonalWarpingPath hn, diagonalWarpingPath_inWarpingBand hn r, rfl⟩
  refine ⟨0, ?_⟩
  rintro c ⟨p, _, rfl⟩
  exact pathCost_nonneg T Q p

end Papers.arxiv_2603_27719
