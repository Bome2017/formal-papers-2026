module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.SubmultGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid block factorization and cell-by-cell DP DAG engine

This module provides:

* `isProjection_permTensor_pad`, `circuitComplexity_permTensor_mono`: permanent padding (`n ≤ M`).
* `BlockIntraEdge`, `gridEdgeBlockEquiv`, `cellIncToBlock`, `gridBlockPoly`, `grid_block_factor`:
  exact factorization of a `(k * m) × (k * m)` grid evaluation across `(gridGraph k k).smul m`.
* `blockRowEndDP`, `blockRowEndDP_eq_blockSum`, `ArithDAG.extend`, `exists_block_dp_dag`:
  unified cell-by-cell DP DAG engine parameterized by a reflexive transitive compatibility
  relation `R` on `Fin b`.
-/

public section

namespace Papers.arxiv_2602_11975

open Finset

private theorem val_finProdFinEquiv {a b : ℕ} (p : Fin a × Fin b) :
    (finProdFinEquiv p).1 = p.1.1 * b + p.2.1 := by
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  ring

/-! ### Block decomposition of `(k * m) × (k * m)` grids -/

/-- Internal edges of a single `m × m` subgrid block. -/
inductive BlockIntraEdge (m : ℕ) where
  | h (r : Fin m) (s : Fin (m - 1)) : BlockIntraEdge m
  | v (r : Fin (m - 1)) (s : Fin m) : BlockIntraEdge m
  deriving DecidableEq

/-- Equivalence between `BlockIntraEdge m` and the explicit sum type. -/
def blockIntraEdgeEquiv (m : ℕ) :
    BlockIntraEdge m ≃ (Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m) where
  toFun
    | .h r s => .inl (r, s)
    | .v r s => .inr (r, s)
  invFun
    | .inl (r, s) => .h r s
    | .inr (r, s) => .v r s
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance instFintypeBlockIntraEdge (m : ℕ) : Fintype (BlockIntraEdge m) :=
  Fintype.ofEquiv _ (blockIntraEdgeEquiv m).symm

/-- Partition of `GridEdge (k * m) (k * m)` into inter-block edges `Fin m × GridEdge k k`
(the edges of `(gridGraph k k).smul m`) and per-block internal edges
`(Fin k × Fin k) × BlockIntraEdge m`. -/
@[expose] def gridEdgeBlockEquiv (k m : ℕ) (hm : 0 < m) :
    GridEdge (k * m) (k * m) ≃
      (Fin m × GridEdge k k) ⊕ ((Fin k × Fin k) × BlockIntraEdge m) where
  toFun
    | .horiz gi gj =>
      let bi : Fin k := ⟨gi.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr gi.2⟩
      let r : Fin m := ⟨gi.1 % m, Nat.mod_lt gi.1 hm⟩
      let bjVal := gj.1 / m
      let sVal := gj.1 % m
      have hgj_lt : gj.1 < k * m := by have := gj.2; omega
      have hbj : bjVal < k := (Nat.div_lt_iff_lt_mul hm).mpr hgj_lt
      if hs : sVal < m - 1 then
        .inr ((bi, ⟨bjVal, hbj⟩), .h r ⟨sVal, hs⟩)
      else
        have hbj' : bjVal < k - 1 := by
          have hs_eq : sVal = m - 1 := by
            have := Nat.mod_lt gj.1 hm; omega
          have hdiv := Nat.div_add_mod gj.1 m
          have hgj2 := gj.2
          have hprod : (bjVal + 1) * m ≤ k * m - 1 := by
            have hm1 : (m - 1) + 1 = m := by omega
            have hlt : m * bjVal + (m - 1) < k * m - 1 := by
              rw [← hs_eq]; dsimp only [bjVal, sVal]; rw [hdiv]; exact hgj2
            nlinarith
          by_contra hge
          have h1 : k ≤ bjVal + 1 := by omega
          have h2 : k * m ≤ (bjVal + 1) * m := Nat.mul_le_mul_right m h1
          omega
        .inl (r, .horiz bi ⟨bjVal, hbj'⟩)
    | .vert gi gj =>
      let bj : Fin k := ⟨gj.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr gj.2⟩
      let s : Fin m := ⟨gj.1 % m, Nat.mod_lt gj.1 hm⟩
      let biVal := gi.1 / m
      let rVal := gi.1 % m
      have hgi_lt : gi.1 < k * m := by have := gi.2; omega
      have hbi : biVal < k := (Nat.div_lt_iff_lt_mul hm).mpr hgi_lt
      if hr : rVal < m - 1 then
        .inr ((⟨biVal, hbi⟩, bj), .v ⟨rVal, hr⟩ s)
      else
        have hbi' : biVal < k - 1 := by
          have hr_eq : rVal = m - 1 := by
            have := Nat.mod_lt gi.1 hm; omega
          have hdiv := Nat.div_add_mod gi.1 m
          have hgi2 := gi.2
          have hprod : (biVal + 1) * m ≤ k * m - 1 := by
            have hm1 : (m - 1) + 1 = m := by omega
            have hlt : m * biVal + (m - 1) < k * m - 1 := by
              rw [← hr_eq]; dsimp only [biVal, rVal]; rw [hdiv]; exact hgi2
            nlinarith
          by_contra hge
          have h1 : k ≤ biVal + 1 := by omega
          have h2 : k * m ≤ (biVal + 1) * m := Nat.mul_le_mul_right m h1
          omega
        .inl (s, .vert ⟨biVal, hbi'⟩ bj)
  invFun
    | .inl (r, .horiz bi bj) =>
      .horiz (finProdFinEquiv (bi, r))
        ⟨bj.1 * m + (m - 1), by
          have hm1 : (m - 1) + 1 = m := by omega
          have h1 : bj.1 + 1 < k := by have := bj.2; omega
          have h2 : (bj.1 + 2) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
          have hkm : 1 ≤ k * m := by nlinarith
          have hkm1 : (k * m - 1) + 1 = k * m := by omega
          nlinarith⟩
    | .inl (s, .vert bi bj) =>
      .vert
        ⟨bi.1 * m + (m - 1), by
          have hm1 : (m - 1) + 1 = m := by omega
          have h1 : bi.1 + 1 < k := by have := bi.2; omega
          have h2 : (bi.1 + 2) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
          have hkm : 1 ≤ k * m := by nlinarith
          have hkm1 : (k * m - 1) + 1 = k * m := by omega
          nlinarith⟩
        (finProdFinEquiv (bj, s))
    | .inr ((bi, bj), .h r s) =>
      .horiz (finProdFinEquiv (bi, r))
        ⟨bj.1 * m + s.1, by
          have hm1 : (m - 1) + 1 = m := by omega
          have h1 : (bj.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
          have hkm : 1 ≤ k * m := by nlinarith
          have hkm1 : (k * m - 1) + 1 = k * m := by omega
          have hs := s.2
          nlinarith⟩
    | .inr ((bi, bj), .v r s) =>
      .vert
        ⟨bi.1 * m + r.1, by
          have hm1 : (m - 1) + 1 = m := by omega
          have h1 : (bi.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
          have hkm : 1 ≤ k * m := by nlinarith
          have hkm1 : (k * m - 1) + 1 = k * m := by omega
          have hr := r.2
          nlinarith⟩
        (finProdFinEquiv (bj, s))
  left_inv e := by
    cases e with
    | horiz gi gj =>
      dsimp only
      split_ifs with hs
      · refine congrArg₂ GridEdge.horiz (Fin.ext ?_) (Fin.ext ?_)
        · rw [val_finProdFinEquiv]; have := Nat.div_add_mod gi.1 m; dsimp only; linarith
        · have := Nat.div_add_mod gj.1 m; dsimp only; linarith
      · refine congrArg₂ GridEdge.horiz (Fin.ext ?_) (Fin.ext ?_)
        · rw [val_finProdFinEquiv]; have := Nat.div_add_mod gi.1 m; dsimp only; linarith
        · have hmod := Nat.mod_lt gj.1 hm
          have hdiv := Nat.div_add_mod gj.1 m
          have hseq : gj.1 % m = m - 1 := by omega
          dsimp only; linarith
    | vert gi gj =>
      dsimp only
      split_ifs with hr
      · refine congrArg₂ GridEdge.vert (Fin.ext ?_) (Fin.ext ?_)
        · have := Nat.div_add_mod gi.1 m; dsimp only; linarith
        · rw [val_finProdFinEquiv]; have := Nat.div_add_mod gj.1 m; dsimp only; linarith
      · refine congrArg₂ GridEdge.vert (Fin.ext ?_) (Fin.ext ?_)
        · have hmod := Nat.mod_lt gi.1 hm
          have hdiv := Nat.div_add_mod gi.1 m
          have hreq : gi.1 % m = m - 1 := by omega
          dsimp only; linarith
        · rw [val_finProdFinEquiv]; have := Nat.div_add_mod gj.1 m; dsimp only; linarith
  right_inv s := by
    rcases s with ⟨c, e⟩ | ⟨⟨bi, bj⟩, e⟩
    · cases e with
      | horiz bi bj =>
        dsimp only
        have hq : (bj.1 * m + (m - 1)) / m = bj.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        have hr : (bj.1 * m + (m - 1)) % m = m - 1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hnot : ¬ (bj.1 * m + (m - 1)) % m < m - 1 := by rw [hr]; omega
        simp only [hnot, ↓reduceDIte]
        have hqi : (finProdFinEquiv (bi, c)).1 / m = bi.1 := by
          rw [val_finProdFinEquiv, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt c.2, add_zero]
        have hri : (finProdFinEquiv (bi, c)).1 % m = c.1 := by
          rw [val_finProdFinEquiv, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
        exact congrArg Sum.inl
          (Prod.ext (Fin.ext hri) (congrArg₂ GridEdge.horiz (Fin.ext hqi) (Fin.ext hq)))
      | vert bi bj =>
        dsimp only
        have hq : (bi.1 * m + (m - 1)) / m = bi.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        have hr : (bi.1 * m + (m - 1)) % m = m - 1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hnot : ¬ (bi.1 * m + (m - 1)) % m < m - 1 := by rw [hr]; omega
        simp only [hnot, ↓reduceDIte]
        have hqj : (finProdFinEquiv (bj, c)).1 / m = bj.1 := by
          rw [val_finProdFinEquiv, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt c.2, add_zero]
        have hrj : (finProdFinEquiv (bj, c)).1 % m = c.1 := by
          rw [val_finProdFinEquiv, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
        exact congrArg Sum.inl
          (Prod.ext (Fin.ext hrj) (congrArg₂ GridEdge.vert (Fin.ext hq) (Fin.ext hqj)))
    · cases e with
      | h r s =>
        dsimp only
        have hq : (bj.1 * m + s.1) / m = bj.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        have hr : (bj.1 * m + s.1) % m = s.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hlt : (bj.1 * m + s.1) % m < m - 1 := by rw [hr]; exact s.2
        simp only [hlt, ↓reduceDIte]
        have hqi : (finProdFinEquiv (bi, r)).1 / m = bi.1 := by
          rw [val_finProdFinEquiv, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
        have hri : (finProdFinEquiv (bi, r)).1 % m = r.1 := by
          rw [val_finProdFinEquiv, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
        exact congrArg Sum.inr
          (Prod.ext (Prod.ext (Fin.ext hqi) (Fin.ext hq))
            (congrArg₂ BlockIntraEdge.h (Fin.ext hri) (Fin.ext hr)))
      | v r s =>
        dsimp only
        have hq : (bi.1 * m + r.1) / m = bi.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        have hr : (bi.1 * m + r.1) % m = r.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hlt : (bi.1 * m + r.1) % m < m - 1 := by rw [hr]; exact r.2
        simp only [hlt, ↓reduceDIte]
        have hqj : (finProdFinEquiv (bj, s)).1 / m = bj.1 := by
          rw [val_finProdFinEquiv, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, add_zero]
        have hrj : (finProdFinEquiv (bj, s)).1 % m = s.1 := by
          rw [val_finProdFinEquiv, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
        exact congrArg Sum.inr
          (Prod.ext (Prod.ext (Fin.ext hq) (Fin.ext hqj))
            (congrArg₂ BlockIntraEdge.v (Fin.ext hr) (Fin.ext hrj)))

theorem gridEdgeBlockEquiv_horiz {k m : ℕ} (hm : 0 < m) (gi : Fin (k * m))
    (gj : Fin (k * m - 1)) :
    (gridEdgeBlockEquiv k m hm (.horiz gi gj) =
      if hs : gj.1 % m < m - 1 then
        .inr ((⟨gi.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr gi.2⟩,
          ⟨gj.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr (by have := gj.2; omega)⟩),
          .h ⟨gi.1 % m, Nat.mod_lt gi.1 hm⟩ ⟨gj.1 % m, hs⟩)
      else
        .inl (⟨gi.1 % m, Nat.mod_lt gi.1 hm⟩,
          .horiz ⟨gi.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr gi.2⟩
            ⟨gj.1 / m, by
              have hdiv := Nat.div_add_mod gj.1 m; have hmod := Nat.mod_lt gj.1 hm
              have hgj2 := gj.2; have hseq : gj.1 % m = m - 1 := by omega
              have hm1 : (m - 1) + 1 = m := by omega
              have h1 : (gj.1 / m + 1) * m ≤ k * m - 1 := by nlinarith
              by_contra hge
              have h2 : k * m ≤ (gj.1 / m + 1) * m := Nat.mul_le_mul_right m (by omega)
              omega⟩)) := rfl

theorem gridEdgeBlockEquiv_vert {k m : ℕ} (hm : 0 < m) (gi : Fin (k * m - 1))
    (gj : Fin (k * m)) :
    (gridEdgeBlockEquiv k m hm (.vert gi gj) =
      if hr : gi.1 % m < m - 1 then
        .inr ((⟨gi.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr (by have := gi.2; omega)⟩,
          ⟨gj.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr gj.2⟩),
          .v ⟨gi.1 % m, hr⟩ ⟨gj.1 % m, Nat.mod_lt gj.1 hm⟩)
      else
        .inl (⟨gj.1 % m, Nat.mod_lt gj.1 hm⟩,
          .vert ⟨gi.1 / m, by
              have hdiv := Nat.div_add_mod gi.1 m; have hmod := Nat.mod_lt gi.1 hm
              have hgi2 := gi.2; have hreq : gi.1 % m = m - 1 := by omega
              have hm1 : (m - 1) + 1 = m := by omega
              have h1 : (gi.1 / m + 1) * m ≤ k * m - 1 := by nlinarith
              by_contra hge
              have h2 : k * m ≤ (gi.1 / m + 1) * m := Nat.mul_le_mul_right m (by omega)
              omega⟩
            ⟨gj.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr gj.2⟩)) := rfl

/-- Lift an edge incident to `(finProdFinEquiv (bi, r), finProdFinEquiv (bj, s))` in
`gridGraph (k * m) (k * m)` to either an edge incident to `(bi, bj)` in `(gridGraph k k).smul m` or
an internal edge of block `(bi, bj)`. -/
@[expose] def cellIncToBlock {k m : ℕ} (hm : 0 < m) (bi bj : Fin k) (r s : Fin m)
    (e : (gridGraph (k * m) (k * m)).Incident
      (finProdFinEquiv (bi, r), finProdFinEquiv (bj, s))) :
    ((gridGraph k k).smul m).Incident (bi, bj) ⊕ BlockIntraEdge m :=
  match h : gridEdgeBlockEquiv k m hm e.1 with
  | .inl extE =>
    .inl ⟨extE, by
      have heq : e.1 = (gridEdgeBlockEquiv k m hm).symm (.inl extE) := by
        rw [← h, Equiv.symm_apply_apply]
      have hinc := e.2
      rw [heq] at hinc
      rcases extE with ⟨c, ge⟩
      cases ge with
      | horiz bi' bj' =>
        simp only [gridEdgeBlockEquiv, Equiv.coe_fn_symm_mk, gridGraph_u, gridGraph_v,
          FinMultigraph.smul_u, FinMultigraph.smul_v] at hinc ⊢
        rcases hinc with h1 | h2
        · have hbi : bi' = bi :=
            congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.fst h1))
          have hbj' : bj'.1 * m + (m - 1) = bj.1 * m + s.1 := by
            have := congrArg Fin.val (congrArg Prod.snd h1)
            dsimp only at this
            rwa [val_finProdFinEquiv] at this
          have hbj : bj'.1 = bj.1 := by
            have hq1 : (bj'.1 * m + (m - 1)) / m = bj'.1 := by
              rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
            have hq2 : (bj.1 * m + s.1) / m = bj.1 := by
              rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, add_zero]
            rw [← hq1, hbj', hq2]
          exact Or.inl (Prod.ext hbi (Fin.ext hbj))
        · have hbi : bi' = bi :=
            congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.fst h2))
          have hbj' : bj'.1 * m + (m - 1) + 1 = bj.1 * m + s.1 := by
            have := congrArg Fin.val (congrArg Prod.snd h2)
            dsimp only at this
            rwa [val_finProdFinEquiv] at this
          have hbj : bj'.1 + 1 = bj.1 := by
            have hq1 : (bj'.1 * m + (m - 1) + 1) / m = bj'.1 + 1 := by
              have : bj'.1 * m + (m - 1) + 1 = m * (bj'.1 + 1) := by
                have hm1 : (m - 1) + 1 = m := by omega
                nlinarith
              rw [this, Nat.mul_div_right _ hm]
            have hq2 : (bj.1 * m + s.1) / m = bj.1 := by
              rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, add_zero]
            rw [← hq1, hbj', hq2]
          exact Or.inr (Prod.ext hbi (Fin.ext hbj))
      | vert bi' bj' =>
        simp only [gridEdgeBlockEquiv, Equiv.coe_fn_symm_mk, gridGraph_u, gridGraph_v,
          FinMultigraph.smul_u, FinMultigraph.smul_v] at hinc ⊢
        rcases hinc with h1 | h2
        · have hbj : bj' = bj :=
            congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.snd h1))
          have hbi' : bi'.1 * m + (m - 1) = bi.1 * m + r.1 := by
            have := congrArg Fin.val (congrArg Prod.fst h1)
            dsimp only at this
            rwa [val_finProdFinEquiv] at this
          have hbi : bi'.1 = bi.1 := by
            have hq1 : (bi'.1 * m + (m - 1)) / m = bi'.1 := by
              rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
            have hq2 : (bi.1 * m + r.1) / m = bi.1 := by
              rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
            rw [← hq1, hbi', hq2]
          exact Or.inl (Prod.ext (Fin.ext hbi) hbj)
        · have hbj : bj' = bj :=
            congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.snd h2))
          have hbi' : bi'.1 * m + (m - 1) + 1 = bi.1 * m + r.1 := by
            have := congrArg Fin.val (congrArg Prod.fst h2)
            dsimp only at this
            rwa [val_finProdFinEquiv] at this
          have hbi : bi'.1 + 1 = bi.1 := by
            have hq1 : (bi'.1 * m + (m - 1) + 1) / m = bi'.1 + 1 := by
              have : bi'.1 * m + (m - 1) + 1 = m * (bi'.1 + 1) := by
                have hm1 : (m - 1) + 1 = m := by omega
                nlinarith
              rw [this, Nat.mul_div_right _ hm]
            have hq2 : (bi.1 * m + r.1) / m = bi.1 := by
              rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
            rw [← hq1, hbi', hq2]
          exact Or.inr (Prod.ext (Fin.ext hbi) hbj)⟩
  | .inr (_, ie) => .inr ie

/-- If `e` is incident to `(finProdFinEquiv (bi, r), finProdFinEquiv (bj, s))` and maps to an
internal edge `.inr (B', ie)`, then `B' = (bi, bj)`. -/
private theorem cellIncToBlock_block_eq {k m : ℕ} (hm : 0 < m) (bi bj : Fin k) (r s : Fin m)
    (e : (gridGraph (k * m) (k * m)).Incident
      (finProdFinEquiv (bi, r), finProdFinEquiv (bj, s)))
    {B' : Fin k × Fin k} {ie : BlockIntraEdge m}
    (h : gridEdgeBlockEquiv k m hm e.1 = .inr (B', ie)) :
    B' = (bi, bj) := by
  have heq : e.1 = (gridEdgeBlockEquiv k m hm).symm (.inr (B', ie)) := by
    rw [← h, Equiv.symm_apply_apply]
  have hinc := e.2
  rw [heq] at hinc
  rcases B' with ⟨bi', bj'⟩
  cases ie with
  | h r' s' =>
    simp only [gridEdgeBlockEquiv, Equiv.coe_fn_symm_mk, gridGraph_u, gridGraph_v] at hinc
    rcases hinc with h1 | h2
    · have hbi : bi' = bi := congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.fst h1))
      have hbj' : bj'.1 * m + s'.1 = bj.1 * m + s.1 := by
        have := congrArg Fin.val (congrArg Prod.snd h1)
        dsimp only at this
        rwa [val_finProdFinEquiv] at this
      have hbj : bj' = bj := Fin.ext (by
        have hq1 : (bj'.1 * m + s'.1) / m = bj'.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        have hq2 : (bj.1 * m + s.1) / m = bj.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, add_zero]
        rw [← hq1, hbj', hq2])
      exact Prod.ext hbi hbj
    · have hbi : bi' = bi := congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.fst h2))
      have hbj' : bj'.1 * m + (s'.1 + 1) = bj.1 * m + s.1 := by
        have := congrArg Fin.val (congrArg Prod.snd h2)
        dsimp only at this
        rw [val_finProdFinEquiv, add_assoc] at this
        exact this
      have hbj : bj' = bj := Fin.ext (by
        have hq1 : (bj'.1 * m + (s'.1 + 1)) / m = bj'.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        have hq2 : (bj.1 * m + s.1) / m = bj.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, add_zero]
        rw [← hq1, hbj', hq2])
      exact Prod.ext hbi hbj
  | v r' s' =>
    simp only [gridEdgeBlockEquiv, Equiv.coe_fn_symm_mk, gridGraph_u, gridGraph_v] at hinc
    rcases hinc with h1 | h2
    · have hbj : bj' = bj := congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.snd h1))
      have hbi' : bi'.1 * m + r'.1 = bi.1 * m + r.1 := by
        have := congrArg Fin.val (congrArg Prod.fst h1)
        dsimp only at this
        rwa [val_finProdFinEquiv] at this
      have hbi : bi' = bi := Fin.ext (by
        have hq1 : (bi'.1 * m + r'.1) / m = bi'.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        have hq2 : (bi.1 * m + r.1) / m = bi.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
        rw [← hq1, hbi', hq2])
      exact Prod.ext hbi hbj
    · have hbj : bj' = bj := congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.snd h2))
      have hbi' : bi'.1 * m + (r'.1 + 1) = bi.1 * m + r.1 := by
        have := congrArg Fin.val (congrArg Prod.fst h2)
        dsimp only at this
        rw [val_finProdFinEquiv, add_assoc] at this
        exact this
      have hbi : bi' = bi := Fin.ext (by
        have hq1 : (bi'.1 * m + (r'.1 + 1)) / m = bi'.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        have hq2 : (bi.1 * m + r.1) / m = bi.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
        rw [← hq1, hbi', hq2])
      exact Prod.ext hbi hbj

/-- Block polynomial of `(bi, bj)` for a vertex evaluation `V` on `gridGraph (k * m) (k * m)`. -/
@[expose] noncomputable def gridBlockPoly {F σ : Type*} [CommSemiring F] (k m b : ℕ) (hm : 0 < m)
    (V : ∀ x : Fin (k * m) × Fin (k * m),
      ((gridGraph (k * m) (k * m)).Incident x → Fin b) → MvPolynomial σ F)
    (B : Fin k × Fin k) (g : ((gridGraph k k).smul m).Incident B → Fin b) :
    MvPolynomial σ F :=
  ∑ fInt : BlockIntraEdge m → Fin b,
    ∏ loc : Fin m × Fin m,
      V (finProdFinEquiv (B.1, loc.1), finProdFinEquiv (B.2, loc.2))
        (fun e => Sum.elim g fInt (cellIncToBlock hm B.1 B.2 loc.1 loc.2 e))

theorem cellIncToBlock_eq_inl_of {k m : ℕ} (hm : 0 < m) (bi bj : Fin k) (r s : Fin m)
    (e : (gridGraph (k * m) (k * m)).Incident
      (finProdFinEquiv (bi, r), finProdFinEquiv (bj, s)))
    (extE : ((gridGraph k k).smul m).Incident (bi, bj))
    (h : gridEdgeBlockEquiv k m hm e.1 = .inl extE.1) :
    cellIncToBlock hm bi bj r s e = .inl extE := by
  unfold cellIncToBlock; split <;> rename_i h'
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (h'.symm.trans h)))
  · exact absurd (h'.symm.trans h) (by simp)

theorem cellIncToBlock_eq_inr_of {k m : ℕ} (hm : 0 < m) (bi bj : Fin k) (r s : Fin m)
    (e : (gridGraph (k * m) (k * m)).Incident
      (finProdFinEquiv (bi, r), finProdFinEquiv (bj, s)))
    (B : Fin k × Fin k) (intra : BlockIntraEdge m)
    (h : gridEdgeBlockEquiv k m hm e.1 = .inr (B, intra)) :
    cellIncToBlock hm bi bj r s e = .inr intra := by
  unfold cellIncToBlock; split <;> rename_i h'
  · exact absurd (h'.symm.trans h) (by simp)
  · exact congrArg (fun p => Sum.inr p.2) (Sum.inr.inj (h'.symm.trans h))

theorem gridBlockPoly_eq_sum {F σ : Type*} [CommSemiring F] (k m b : ℕ) (hm : 0 < m)
    (V : ∀ x : Fin (k * m) × Fin (k * m),
      ((gridGraph (k * m) (k * m)).Incident x → Fin b) → MvPolynomial σ F)
    (B : Fin k × Fin k) (g : ((gridGraph k k).smul m).Incident B → Fin b) :
    gridBlockPoly k m b hm V B g = ∑ fInt : BlockIntraEdge m → Fin b,
      ∏ loc : Fin m × Fin m,
        V (finProdFinEquiv (B.1, loc.1), finProdFinEquiv (B.2, loc.2))
          (fun e => Sum.elim g fInt (cellIncToBlock hm B.1 B.2 loc.1 loc.2 e)) := rfl

/-- Exact block factorization of a `(k * m) × (k * m)` grid sum-of-products across the block grid
graph tensor `T_{m · G_{k, k}, b}`. -/
theorem grid_block_factor {F σ : Type*} [CommSemiring F] (k m b : ℕ) (hm : 0 < m)
    (V : ∀ x : Fin (k * m) × Fin (k * m),
      ((gridGraph (k * m) (k * m)).Incident x → Fin b) → MvPolynomial σ F) :
    MvPolynomial.eval₂ MvPolynomial.C
      (fun v : Σ B : Fin k × Fin k, ((gridGraph k k).smul m).Incident B → Fin b =>
        gridBlockPoly k m b hm V v.1 v.2)
      (graphTensor F ((gridGraph k k).smul m) b).toMvPolynomial =
    ∑ f : GridEdge (k * m) (k * m) → Fin b,
      ∏ x : Fin (k * m) × Fin (k * m), V x (fun e => f e.1) := by
  classical
  rw [toMvPolynomial_graphTensor, MvPolynomial.eval₂_sum]
  let eAll : (GridEdge (k * m) (k * m) → Fin b) ≃
      ((Fin m × GridEdge k k → Fin b) × (Fin k × Fin k → BlockIntraEdge m → Fin b)) :=
    (Equiv.arrowCongr (gridEdgeBlockEquiv k m hm) (Equiv.refl (Fin b))).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _)))
  have hsumEq :
      (∑ p : (Fin m × GridEdge k k → Fin b) × (Fin k × Fin k → BlockIntraEdge m → Fin b),
        ∏ x : Fin (k * m) × Fin (k * m), V x (fun e => eAll.symm p e.1)) =
      ∑ f : GridEdge (k * m) (k * m) → Fin b,
        ∏ x : Fin (k * m) × Fin (k * m), V x (fun e => f e.1) :=
    Fintype.sum_equiv eAll.symm _ _ fun _ => rfl
  rw [← hsumEq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun fExt _ => ?_
  rw [MvPolynomial.eval₂_prod]
  have hev : ∀ B : Fin k × Fin k,
      MvPolynomial.eval₂ MvPolynomial.C
        (fun v : Σ B : Fin k × Fin k, ((gridGraph k k).smul m).Incident B → Fin b =>
          gridBlockPoly k m b hm V v.1 v.2)
        (MvPolynomial.X ⟨B, fun e => fExt e.1⟩) =
      gridBlockPoly k m b hm V B (fun e => fExt e.1) := fun _ => MvPolynomial.eval₂_X _ _ _
  simp_rw [hev]
  unfold gridBlockPoly
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun fInt _ => ?_
  let eVert : (Fin k × Fin k) × (Fin m × Fin m) ≃ Fin (k * m) × Fin (k * m) :=
    { toFun := fun p => (finProdFinEquiv (p.1.1, p.2.1), finProdFinEquiv (p.1.2, p.2.2))
      invFun := fun x =>
        let p1 := finProdFinEquiv.symm x.1
        let p2 := finProdFinEquiv.symm x.2
        ((p1.1, p2.1), (p1.2, p2.2))
      left_inv := fun ⟨⟨bi, bj⟩, ⟨r, s⟩⟩ => by simp
      right_inv := fun ⟨x1, x2⟩ =>
        Prod.ext (finProdFinEquiv.apply_symm_apply x1) (finProdFinEquiv.apply_symm_apply x2) }
  rw [← Fintype.prod_prod_type',
    Fintype.prod_equiv eVert _
      (fun x => V x (fun e => eAll.symm (fExt, fInt) e.1))
      (fun ⟨⟨bi, bj⟩, ⟨r, s⟩⟩ => ?_)]
  dsimp only [eVert, Equiv.coe_fn_mk]
  congr 1
  funext e
  change Sum.elim (fun e => fExt e.1) (fInt (bi, bj)) (cellIncToBlock hm bi bj r s e) =
    Sum.elim fExt (Function.uncurry fInt) (gridEdgeBlockEquiv k m hm e.1)
  unfold cellIncToBlock
  split
  · rename_i extE h
    dsimp only [Sum.elim_inl]
    rw [h]; rfl
  · rename_i B' ie h
    have hB : B' = (bi, bj) := cellIncToBlock_block_eq hm bi bj r s e h
    subst hB
    dsimp only [Sum.elim_inr]
    rw [h]; rfl

/-! ### Unified cell-by-cell block DP (`rowEndDP`, `midDP`) -/

/-- Recursive row-end DP polynomial for an `m × m` block with cell evaluation `Vcell`. -/
private noncomputable def blockMidDP {F σ : Type*} [CommSemiring F] {m b : ℕ}
    (Vcell : Fin m → Fin m → Fin b → Fin b → Fin b → Fin b → MvPolynomial σ F)
    (rowEnd : (Fin m → Fin b) → (Fin m → Fin b) → MvPolynomial σ F)
    (r : Fin m) :
    ∀ (s : ℕ), s ≤ m → (Fin m → Fin b) → (Fin m → Fin b) → Fin b → Fin b → MvPolynomial σ F
  | 0, _, top, cur, lcur, hcur =>
    if lcur = hcur then rowEnd top cur else 0
  | s + 1, hs, top, cur, lcur, hcur =>
    ∑ t_in : Fin b, ∑ l_in : Fin b,
      blockMidDP Vcell rowEnd r s (Nat.le_of_succ_le hs) top
        (Function.update cur ⟨s, hs⟩ t_in) lcur l_in *
      Vcell r ⟨s, hs⟩ t_in (cur ⟨s, hs⟩) l_in hcur

/-- Recursive row-end DP polynomial for an `m × m` block after processing the first `r` rows. -/
noncomputable def blockRowEndDP {F σ : Type*} [CommSemiring F] {m b : ℕ}
    (Vcell : Fin m → Fin m → Fin b → Fin b → Fin b → Fin b → MvPolynomial σ F) :
    ∀ (r : ℕ), r ≤ m →
      (Fin m → Fin b) → (Fin m → Fin b) → (Fin r → Fin b) → (Fin r → Fin b) → MvPolynomial σ F
  | 0, _, top, cur, _, _ =>
    if top = cur then 1 else 0
  | r + 1, hr, top, cur, left, right =>
    blockMidDP Vcell
      (fun top' cur' => blockRowEndDP Vcell r (Nat.le_of_succ_le hr) top' cur'
        (fun i => left ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i => right ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      ⟨r, hr⟩ m le_rfl top cur (left ⟨r, Nat.lt_succ_self r⟩) (right ⟨r, Nat.lt_succ_self r⟩)

/-- Monotonicity/compatibility invariant for `blockMidDP`. -/
private theorem blockMidDP_eq_zero_of_not_rel {F σ : Type*} [CommSemiring F] {m b : ℕ}
    (R : Fin b → Fin b → Prop)
    (hR_refl : ∀ x, R x x)
    (hR_trans : ∀ x y z, R x y → R y z → R x z)
    (Vcell : Fin m → Fin m → Fin b → Fin b → Fin b → Fin b → MvPolynomial σ F)
    (hV_R : ∀ r s t b' l r', Vcell r s t b' l r' ≠ 0 → R t b' ∧ R l r')
    (rowEnd : (Fin m → Fin b) → (Fin m → Fin b) → MvPolynomial σ F)
    (hRow : ∀ top cur, (¬ ∀ c, R (top c) (cur c)) → rowEnd top cur = 0)
    (r : Fin m) :
    ∀ (s : ℕ) (hs : s ≤ m) (top cur : Fin m → Fin b) (lcur hcur : Fin b),
      (¬ ((∀ c, R (top c) (cur c)) ∧ R lcur hcur)) →
      blockMidDP Vcell rowEnd r s hs top cur lcur hcur = 0 := by
  intro s
  induction s with
  | zero =>
    intro _ top cur lcur hcur hnot
    dsimp only [blockMidDP]
    split_ifs with heq
    · subst heq
      exact hRow top cur fun hc => hnot ⟨hc, hR_refl lcur⟩
    · rfl
  | succ s ih =>
    intro hs top cur lcur hcur hnot
    dsimp only [blockMidDP]
    refine Finset.sum_eq_zero fun t_in _ => Finset.sum_eq_zero fun l_in _ => ?_
    by_cases hv : Vcell r ⟨s, hs⟩ t_in (cur ⟨s, hs⟩) l_in hcur = 0
    · rw [hv, mul_zero]
    · obtain ⟨htb, hlr⟩ := hV_R r ⟨s, hs⟩ t_in (cur ⟨s, hs⟩) l_in hcur hv
      have hnot' : ¬ ((∀ c, R (top c) (Function.update cur ⟨s, hs⟩ t_in c)) ∧ R lcur l_in) := by
        rintro ⟨hc, hl⟩
        apply hnot
        refine ⟨fun c => ?_, hR_trans _ _ _ hl hlr⟩
        by_cases hcs : c = ⟨s, hs⟩
        · subst hcs
          have h1 := hc ⟨s, hs⟩
          simp only [Function.update_self] at h1
          exact hR_trans _ _ _ h1 htb
        · have h1 := hc c
          simpa [Function.update_of_ne hcs] using h1
      rw [ih (Nat.le_of_succ_le hs) top _ lcur l_in hnot', zero_mul]

private theorem blockMidDP_zero_of_rowEnd_zero {F σ : Type*} [CommSemiring F] {m b : ℕ}
    (Vcell : Fin m → Fin m → Fin b → Fin b → Fin b → Fin b → MvPolynomial σ F)
    (rowEnd : (Fin m → Fin b) → (Fin m → Fin b) → MvPolynomial σ F)
    (h0 : ∀ top cur, rowEnd top cur = 0) (r : Fin m) :
    ∀ (s : ℕ) (hs : s ≤ m) (top cur : Fin m → Fin b) (lcur hcur : Fin b),
      blockMidDP Vcell rowEnd r s hs top cur lcur hcur = 0 := by
  intro s
  induction s with
  | zero =>
    intro _ top cur lcur hcur
    dsimp only [blockMidDP]
    split_ifs <;> simp [h0]
  | succ s ih =>
    intro hs top cur lcur hcur
    dsimp only [blockMidDP]
    refine Finset.sum_eq_zero fun t_in _ => Finset.sum_eq_zero fun l_in _ => ?_
    rw [ih (Nat.le_of_succ_le hs), zero_mul]

/-- Monotonicity/compatibility invariant for `blockRowEndDP`. -/
theorem blockRowEndDP_eq_zero_of_not_rel {F σ : Type*} [CommSemiring F] {m b : ℕ}
    (R : Fin b → Fin b → Prop)
    (hR_refl : ∀ x, R x x)
    (hR_trans : ∀ x y z, R x y → R y z → R x z)
    (Vcell : Fin m → Fin m → Fin b → Fin b → Fin b → Fin b → MvPolynomial σ F)
    (hV_R : ∀ r s t b' l r', Vcell r s t b' l r' ≠ 0 → R t b' ∧ R l r') :
    ∀ (r : ℕ) (hr : r ≤ m) (top cur : Fin m → Fin b) (left right : Fin r → Fin b),
      (¬ ((∀ c, R (top c) (cur c)) ∧ (∀ i, R (left i) (right i)))) →
      blockRowEndDP Vcell r hr top cur left right = 0 := by
  intro r
  induction r with
  | zero =>
    intro _ top cur _ _ hnot
    dsimp only [blockRowEndDP]
    split_ifs with heq
    · subst heq
      exfalso
      exact hnot ⟨fun c => hR_refl (top c), fun i => Fin.elim0 i⟩
    · rfl
  | succ r ih =>
    intro hr top cur left right hnot
    dsimp only [blockRowEndDP]
    by_cases hprev : ∀ i : Fin r, R (left ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (right ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    · refine blockMidDP_eq_zero_of_not_rel R hR_refl hR_trans Vcell hV_R _
        (fun top' cur' hnc => ih (Nat.le_of_succ_le hr) top' cur' _ _ fun h => hnc h.1)
        ⟨r, hr⟩ m le_rfl top cur (left ⟨r, Nat.lt_succ_self r⟩) (right ⟨r, Nat.lt_succ_self r⟩) ?_
      rintro ⟨hc, hlr⟩
      apply hnot
      refine ⟨hc, fun i => ?_⟩
      by_cases hi : i.1 < r
      · exact hprev ⟨i.1, hi⟩
      · have hieq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; have := i.2; omega)
        rw [hieq]; exact hlr
    · exact blockMidDP_zero_of_rowEnd_zero Vcell _
        (fun top' cur' => ih (Nat.le_of_succ_le hr) top' cur' _ _ fun h => hprev h.2)
        ⟨r, hr⟩ m le_rfl top cur (left ⟨r, Nat.lt_succ_self r⟩) (right ⟨r, Nat.lt_succ_self r⟩)

/-- Explicit closed form of a single row's horizontal sum-of-products on the first `s` columns. -/
private noncomputable def rowPrefixPoly {F σ : Type*} [CommSemiring F] {m b : ℕ}
    (Vcell : Fin m → Fin m → Fin b → Fin b → Fin b → Fin b → MvPolynomial σ F)
    (r : Fin m) :
    ∀ (s : ℕ), s ≤ m → (Fin m → Fin b) → (Fin m → Fin b) → Fin b → Fin b → MvPolynomial σ F
  | 0, _, prev, cur, lcur, hcur =>
    if prev = cur ∧ lcur = hcur then 1 else 0
  | s + 1, hs, prev, cur, lcur, hcur =>
    if ∀ c : Fin m, s + 1 ≤ c.1 → prev c = cur c then
      ∑ h : Fin s → Fin b,
        ∏ j : Fin (s + 1),
          Vcell r ⟨j.1, by omega⟩
            (prev ⟨j.1, by omega⟩) (cur ⟨j.1, by omega⟩)
            (if hj : j.1 = 0 then lcur else h ⟨j.1 - 1, by omega⟩)
            (if hj : j.1 < s then h ⟨j.1, hj⟩ else hcur)
    else 0

private theorem rowPrefixPoly_step {F σ : Type*} [CommSemiring F] {m b : ℕ}
    (Vcell : Fin m → Fin m → Fin b → Fin b → Fin b → Fin b → MvPolynomial σ F)
    (r : Fin m) (s : ℕ) (hs : s < m) (prev cur : Fin m → Fin b) (lcur hcur : Fin b) :
    (∑ t_in : Fin b, ∑ l_in : Fin b,
      rowPrefixPoly Vcell r s (le_of_lt hs) prev
        (Function.update cur ⟨s, hs⟩ t_in) lcur l_in *
      Vcell r ⟨s, hs⟩ t_in (cur ⟨s, hs⟩) l_in hcur) =
    rowPrefixPoly Vcell r (s + 1) hs prev cur lcur hcur := by
  classical
  cases s with
  | zero =>
    dsimp only [rowPrefixPoly]
    split_ifs with htail
    · have huniq : ∀ t_in : Fin b,
          prev = Function.update cur ⟨0, hs⟩ t_in ↔ t_in = prev ⟨0, hs⟩ := by
        intro t_in
        constructor
        · intro heq
          have := congrFun heq ⟨0, hs⟩
          simpa using this.symm
        · intro heq
          funext c
          by_cases hc : c = ⟨0, hs⟩
          · subst hc; simp [heq]
          · have hge : 0 + 1 ≤ c.1 := by
              have : c.1 ≠ 0 := fun h0 => hc (Fin.ext h0)
              omega
            rw [Function.update_of_ne hc, htail c hge]
      rw [Finset.sum_eq_single (prev ⟨0, hs⟩)]
      · rw [Finset.sum_eq_single lcur]
        · have h1 : prev = Function.update cur ⟨0, hs⟩ (prev ⟨0, hs⟩) := (huniq _).mpr rfl
          split_ifs with hif
          · rw [one_mul]
            rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin b)]
            · rw [Fin.prod_univ_one]
              simp
            · intro h _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · exact absurd ⟨h1, rfl⟩ hif
        · intro l_in _ hne
          have hnot : ¬ (prev = Function.update cur ⟨0, hs⟩ (prev ⟨0, hs⟩) ∧ lcur = l_in) :=
            fun h => hne h.2.symm
          simp only [hnot, ↓reduceIte, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro t_in _ hne
        refine Finset.sum_eq_zero fun l_in _ => ?_
        have hnot : ¬ (prev = Function.update cur ⟨0, hs⟩ t_in ∧ lcur = l_in) :=
          fun h => hne ((huniq t_in).mp h.1)
        simp only [hnot, ↓reduceIte, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine Finset.sum_eq_zero fun t_in _ => Finset.sum_eq_zero fun l_in _ => ?_
      have hnot : ¬ (prev = Function.update cur ⟨0, hs⟩ t_in ∧ lcur = l_in) := by
        rintro ⟨heq, _⟩
        apply htail
        intro c hc
        have hne : c ≠ ⟨0, hs⟩ := fun h0 => by
          have := congrArg Fin.val h0; dsimp at this; omega
        have := congrFun heq c
        rwa [Function.update_of_ne hne] at this
      simp only [hnot, ↓reduceIte, zero_mul]
  | succ s =>
    dsimp only [rowPrefixPoly]
    split_ifs with htail
    · have hcond : ∀ t_in : Fin b,
          (∀ c : Fin m, s + 1 ≤ c.1 → prev c = Function.update cur ⟨s + 1, hs⟩ t_in c) ↔
          t_in = prev ⟨s + 1, hs⟩ := by
        intro t_in
        constructor
        · intro h
          have := h ⟨s + 1, hs⟩ le_rfl
          simpa using this.symm
        · intro heq c hc
          by_cases hcs : c = ⟨s + 1, hs⟩
          · subst hcs; simp [heq]
          · have hge : s + 1 + 1 ≤ c.1 := by
              have : c.1 ≠ s + 1 := fun h0 => hcs (Fin.ext h0)
              omega
            rw [Function.update_of_ne hcs, htail c hge]
      rw [Finset.sum_eq_single (prev ⟨s + 1, hs⟩)]
      · have hcOk : ∀ c : Fin m, s + 1 ≤ c.1 →
            prev c = Function.update cur ⟨s + 1, hs⟩ (prev ⟨s + 1, hs⟩) c := (hcond _).mpr rfl
        simp only [iff_true_intro hcOk, ↓reduceIte]
        let eH : (Fin b × (Fin s → Fin b)) ≃ (Fin (s + 1) → Fin b) :=
          { toFun := fun p i =>
              if hi : i.1 < s then p.2 ⟨i.1, hi⟩ else p.1
            invFun := fun h => (h ⟨s, Nat.lt_succ_self s⟩, fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            left_inv := fun ⟨l_in, h⟩ => by
              refine Prod.ext ?_ (funext fun i => ?_)
              · simp
              · simp [i.2]
            right_inv := fun h => by
              funext i
              by_cases hi : i.1 < s
              · simp [hi]
              · have hieq : i = ⟨s, Nat.lt_succ_self s⟩ :=
                  Fin.ext (by dsimp only; have := i.2; omega)
                simp [hieq] }
        simp_rw [Finset.sum_mul]
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv eH _ _ fun ⟨l_in, h⟩ => ?_
        symm
        rw [Fin.prod_univ_castSucc]
        symm
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_congr rfl fun j _ => ?_
          dsimp only [Fin.val_castSucc]
          have hne : (⟨j.1, by omega⟩ : Fin m) ≠ ⟨s + 1, hs⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          rw [Function.update_of_ne hne]
          congr 1
          · split_ifs with h0
            · rfl
            · dsimp only [eH, Equiv.coe_fn_mk]
              have hlt : j.1 - 1 < s := by have := j.2; omega
              simp [hlt]
          · dsimp only [eH, Equiv.coe_fn_mk]
            have hlt1 : j.1 < s + 1 := j.2
            simp only [hlt1, ↓reduceDIte]
        · dsimp only [eH, Equiv.coe_fn_mk, Fin.val_last]
          have hne0 : ¬ s + 1 = 0 := by omega
          have hnotlt : ¬ s + 1 < s + 1 := Nat.lt_irrefl _
          have hnotlt' : ¬ s < s := Nat.lt_irrefl _
          simp only [hne0, hnotlt, hnotlt', ↓reduceDIte, Nat.add_sub_cancel]
      · intro t_in _ hne
        refine Finset.sum_eq_zero fun l_in _ => ?_
        have hnot : ¬ ∀ c : Fin m, s + 1 ≤ c.1 → prev c = Function.update cur ⟨s + 1, hs⟩ t_in c :=
          fun hc => hne ((hcond t_in).mp hc)
        simp only [hnot, ↓reduceIte, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine Finset.sum_eq_zero fun t_in _ => Finset.sum_eq_zero fun l_in _ => ?_
      have hnot : ¬ ∀ c : Fin m, s + 1 ≤ c.1 → prev c = Function.update cur ⟨s + 1, hs⟩ t_in c := by
        intro hc
        apply htail
        intro c hge
        have hne : c ≠ ⟨s + 1, hs⟩ := fun h0 => by
          have := congrArg Fin.val h0; dsimp at this; omega
        have := hc c (by omega)
        rwa [Function.update_of_ne hne] at this
      simp only [hnot, ↓reduceIte, zero_mul]

private theorem blockMidDP_eq_sum_rowPrefix {F σ : Type*} [CommSemiring F] {m b : ℕ}
    (Vcell : Fin m → Fin m → Fin b → Fin b → Fin b → Fin b → MvPolynomial σ F)
    (rowEnd : (Fin m → Fin b) → (Fin m → Fin b) → MvPolynomial σ F)
    (r : Fin m) :
    ∀ (s : ℕ) (hs : s ≤ m) (top cur : Fin m → Fin b) (lcur hcur : Fin b),
      blockMidDP Vcell rowEnd r s hs top cur lcur hcur =
        ∑ prev : Fin m → Fin b,
          rowEnd top prev * rowPrefixPoly Vcell r s hs prev cur lcur hcur := by
  classical
  intro s
  induction s with
  | zero =>
    intro _ top cur lcur hcur
    dsimp only [blockMidDP, rowPrefixPoly]
    split_ifs with hl
    · symm
      rw [Finset.sum_eq_single cur]
      · simp [hl]
      · intro prev _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ cur) hm
    · symm
      exact Finset.sum_eq_zero fun prev _ => by simp [hl]
  | succ s ih =>
    intro hs top cur lcur hcur
    dsimp only [blockMidDP]
    simp_rw [ih (Nat.le_of_succ_le hs), Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap : ∀ t_in : Fin b,
        (∑ l_in : Fin b, ∑ prev : Fin m → Fin b,
          rowEnd top prev *
            rowPrefixPoly Vcell r s (Nat.le_of_succ_le hs) prev
              (Function.update cur ⟨s, hs⟩ t_in) lcur l_in *
            Vcell r ⟨s, hs⟩ t_in (cur ⟨s, hs⟩) l_in hcur) =
        ∑ prev : Fin m → Fin b, ∑ l_in : Fin b,
          rowEnd top prev *
            (rowPrefixPoly Vcell r s (Nat.le_of_succ_le hs) prev
              (Function.update cur ⟨s, hs⟩ t_in) lcur l_in *
              Vcell r ⟨s, hs⟩ t_in (cur ⟨s, hs⟩) l_in hcur) := fun t_in => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun prev _ => Finset.sum_congr rfl fun l_in _ => mul_assoc _ _ _
    rw [Finset.sum_comm]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun prev _ => ?_
    simp_rw [← Finset.mul_sum]
    rw [rowPrefixPoly_step Vcell r s hs prev cur lcur hcur]

/-- Explicit closed form of `blockRowEndDP` over the first `r` rows (`1 ≤ r ≤ m`, `1 ≤ m`). -/
private theorem blockRowEndDP_eq_partialSum {F σ : Type*} [CommSemiring F] {m b : ℕ}
    (hm : 0 < m)
    (Vcell : Fin m → Fin m → Fin b → Fin b → Fin b → Fin b → MvPolynomial σ F) :
    ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ m)
      (top cur : Fin m → Fin b) (left right : Fin r → Fin b),
      blockRowEndDP Vcell r hr top cur left right =
        ∑ v : Fin (r - 1) → Fin m → Fin b, ∑ h : Fin r → Fin (m - 1) → Fin b,
          ∏ i : Fin r, ∏ j : Fin m,
            Vcell ⟨i.1, by omega⟩ j
              (if hi : i.1 = 0 then top j else v ⟨i.1 - 1, by omega⟩ j)
              (if hi : i.1 + 1 < r then v ⟨i.1, by omega⟩ j else cur j)
              (if hj : j.1 = 0 then left i else h i ⟨j.1 - 1, by omega⟩)
              (if hj : j.1 + 1 < m then h i ⟨j.1, by omega⟩ else right i) := by
  classical
  have hm1 : m = (m - 1) + 1 := by omega
  have hrowFull : ∀ (r0 : Fin m) (prev cur : Fin m → Fin b) (lcur hcur : Fin b),
      rowPrefixPoly Vcell r0 m le_rfl prev cur lcur hcur =
        ∑ h : Fin (m - 1) → Fin b, ∏ j : Fin m,
          Vcell r0 j (prev j) (cur j)
            (if hj : j.1 = 0 then lcur else h ⟨j.1 - 1, by omega⟩)
            (if hj : j.1 + 1 < m then h ⟨j.1, by omega⟩ else hcur) := by
    intro r0 prev cur lcur hcur
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    dsimp only [rowPrefixPoly]
    split_ifs with hvac
    · refine Finset.sum_congr rfl fun h _ => Finset.prod_congr rfl fun j _ => ?_
      congr 1
      by_cases hlt : j.1 < m'
      · have hlt' : j.1 + 1 < m' + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ j.1 + 1 < m' + 1 := by omega
        simp [hlt, hlt']
    · exfalso
      exact hvac fun c hc => absurd c.2 (by omega)
  intro r
  induction r with
  | zero => intro hr1; omega
  | succ r ih =>
    intro _ hr top cur left right
    dsimp only [blockRowEndDP]
    rw [blockMidDP_eq_sum_rowPrefix]
    simp_rw [hrowFull]
    cases r with
    | zero =>
      dsimp only [blockRowEndDP]
      rw [Finset.sum_eq_single top]
      · simp only [↓reduceIte, one_mul]
        let eV : Unit ≃ (Fin 0 → Fin m → Fin b) :=
          { toFun := fun _ i => Fin.elim0 i
            invFun := fun _ => ()
            left_inv := fun _ => rfl
            right_inv := fun _ => funext fun i => Fin.elim0 i }
        let eH : (Fin (m - 1) → Fin b) ≃ (Fin 1 → Fin (m - 1) → Fin b) :=
          { toFun := fun h _ => h
            invFun := fun h => h 0
            left_inv := fun _ => rfl
            right_inv := fun h => funext fun i => by fin_cases i; rfl }
        symm
        rw [← Fintype.sum_equiv eV (fun _ => _) _ (fun _ => rfl), Fintype.sum_unique]
        symm
        refine Fintype.sum_equiv eH _ _ fun h => ?_
        rw [Fin.prod_univ_one]
        refine Finset.prod_congr rfl fun j _ => by simp [eH]
      · intro prev _ hne
        have hne' : top ≠ prev := hne.symm
        simp [hne']
      · intro hm'; exact absurd (Finset.mem_univ top) hm'
    | succ r =>
      have ihr := ih (by omega) (Nat.le_of_succ_le hr)
      simp_rw [ihr, Finset.sum_mul, Finset.mul_sum]
      let eVH : ((Fin m → Fin b) × (Fin r → Fin m → Fin b)) ≃
          (Fin (r + 1) → Fin m → Fin b) :=
        { toFun := fun p i =>
            if hi : i.1 < r then p.2 ⟨i.1, hi⟩ else p.1
          invFun := fun v =>
            (v ⟨r, Nat.lt_succ_self r⟩, fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          left_inv := fun ⟨prev, v⟩ => Prod.ext (by simp) (funext fun i => by simp [i.2])
          right_inv := fun v => funext fun i => by
            by_cases hi : i.1 < r
            · simp [hi]
            · have hieq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; have := i.2; omega)
              simp [hieq] }
      let eHH : ((Fin (r + 1) → Fin (m - 1) → Fin b) × (Fin (m - 1) → Fin b)) ≃
          (Fin (r + 2) → Fin (m - 1) → Fin b) :=
        { toFun := fun p i =>
            if hi : i.1 < r + 1 then p.1 ⟨i.1, hi⟩ else p.2
          invFun := fun h =>
            (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩, h ⟨r + 1, Nat.lt_succ_self _⟩)
          left_inv := fun ⟨h1, h2⟩ => Prod.ext (funext fun i => by simp [i.2]) (by simp)
          right_inv := fun h => funext fun i => by
            by_cases hi : i.1 < r + 1
            · simp [hi]
            · have hieq : i = ⟨r + 1, Nat.lt_succ_self _⟩ :=
                Fin.ext (by dsimp; have := i.2; omega)
              simp [hieq] }
      have hswap : ∀ prev : Fin m → Fin b,
          (∑ v : Fin r → Fin m → Fin b, ∑ h1 : Fin (r + 1) → Fin (m - 1) → Fin b,
            ∑ h2 : Fin (m - 1) → Fin b,
              (∏ i : Fin (r + 1), ∏ j : Fin m,
                Vcell ⟨i.1, by omega⟩ j
                  (if hi : i.1 = 0 then top j else v ⟨i.1 - 1, by omega⟩ j)
                  (if hi : i.1 + 1 < r + 1 then v ⟨i.1, by omega⟩ j else prev j)
                  (if hj : j.1 = 0 then left ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else
                    h1 i ⟨j.1 - 1, by omega⟩)
                  (if hj : j.1 + 1 < m then h1 i ⟨j.1, by omega⟩ else
                    right ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) *
              (∏ j : Fin m,
                Vcell ⟨r + 1, hr⟩ j (prev j) (cur j)
                  (if hj : j.1 = 0 then left ⟨r + 1, Nat.lt_succ_self _⟩ else
                    h2 ⟨j.1 - 1, by omega⟩)
                  (if hj : j.1 + 1 < m then h2 ⟨j.1, by omega⟩ else
                    right ⟨r + 1, Nat.lt_succ_self _⟩))) =
          ∑ v : Fin r → Fin m → Fin b, ∑ h : Fin (r + 2) → Fin (m - 1) → Fin b,
            ∏ i : Fin (r + 2), ∏ j : Fin m,
              Vcell ⟨i.1, by omega⟩ j
                (if hi : i.1 = 0 then top j else eVH (prev, v) ⟨i.1 - 1, by omega⟩ j)
                (if hi : i.1 + 1 < r + 2 then eVH (prev, v) ⟨i.1, by omega⟩ j else cur j)
                (if hj : j.1 = 0 then left i else h i ⟨j.1 - 1, by omega⟩)
                (if hj : j.1 + 1 < m then h i ⟨j.1, by omega⟩ else right i) := by
        intro prev
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv eHH _ _ fun ⟨h1, h2⟩ => ?_
        symm
        rw [Fin.prod_univ_castSucc]
        symm
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
          have hi1 : i.1 < r + 1 := i.2
          have hi2 : i.1 + 1 < r + 2 := by omega
          dsimp only [Fin.val_castSucc, eVH, eHH, Equiv.coe_fn_mk]
          simp only [hi1, hi2, ↓reduceDIte]
          have h1Eq : (if hi : i.1 = 0 then top j else v ⟨i.1 - 1, by omega⟩ j) =
              if hi : i.1 = 0 then top j
              else (if hlt : i.1 - 1 < r then v ⟨i.1 - 1, hlt⟩ else prev) j := by
            split_ifs with h0 hlt
            · rfl
            · rfl
            · exfalso; omega
          have h2Eq : (if hi : i.1 + 1 < r + 1 then v ⟨i.1, by omega⟩ j else prev j) =
              (if hlt : i.1 < r then v ⟨i.1, hlt⟩ else prev) j := by
            split_ifs with h1 h2
            · rfl
            · exfalso; omega
            · exfalso; omega
            · rfl
          have hiEq : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (r + 2)) = i.castSucc := Fin.ext rfl
          rw [h1Eq, h2Eq, hiEq]
        · refine Finset.prod_congr rfl fun j _ => ?_
          dsimp only [Fin.val_last, eVH, eHH, Equiv.coe_fn_mk]
          have hne0 : ¬ r + 1 = 0 := by omega
          have hnotlt1 : ¬ r + 1 < r + 1 := Nat.lt_irrefl _
          have hnotlt2 : ¬ r + 1 + 1 < r + 2 := Nat.lt_irrefl _
          have hnotr : ¬ r < r := Nat.lt_irrefl _
          have hlast : (⟨r + 1, Nat.lt_succ_self (r + 1)⟩ : Fin (r + 2)) = Fin.last (r + 1) :=
            Fin.ext rfl
          simp only [hne0, hnotlt1, hnotlt2, hnotr, ↓reduceDIte, Nat.add_sub_cancel, hlast]
      refine (Finset.sum_congr rfl fun prev _ => hswap prev).trans ?_
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv eVH _ _ fun ⟨_, _⟩ => rfl

/-- Exact identity between `blockRowEndDP Vcell m` and the sum over all `BlockIntraEdge m → Fin b`.
-/
theorem blockRowEndDP_eq_blockSum {F σ : Type*} [CommSemiring F] {m b : ℕ} (hm : 0 < m)
    (Vcell : Fin m → Fin m → Fin b → Fin b → Fin b → Fin b → MvPolynomial σ F)
    (top bot left right : Fin m → Fin b) :
    blockRowEndDP Vcell m le_rfl top bot left right =
      ∑ fInt : BlockIntraEdge m → Fin b, ∏ p : Fin m × Fin m,
        Vcell p.1 p.2
          (if hp : p.1.1 = 0 then top p.2 else fInt (.v ⟨p.1.1 - 1, by omega⟩ p.2))
          (if hp : p.1.1 + 1 < m then fInt (.v ⟨p.1.1, by omega⟩ p.2) else bot p.2)
          (if hp : p.2.1 = 0 then left p.1 else fInt (.h p.1 ⟨p.2.1 - 1, by omega⟩))
          (if hp : p.2.1 + 1 < m then fInt (.h p.1 ⟨p.2.1, by omega⟩) else right p.1) := by
  rw [blockRowEndDP_eq_partialSum hm Vcell m hm le_rfl top bot left right]
  let eInt : ((Fin (m - 1) → Fin m → Fin b) × (Fin m → Fin (m - 1) → Fin b)) ≃
      (BlockIntraEdge m → Fin b) :=
    { toFun := fun p e => match e with
        | .v r s => p.1 r s
        | .h r s => p.2 r s
      invFun := fun f => (fun r s => f (.v r s), fun r s => f (.h r s))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext fun e => by cases e <;> rfl }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eInt _ _ fun ⟨v, h⟩ => ?_
  rw [← Fintype.prod_prod_type']
  exact Finset.prod_congr rfl fun ⟨i, j⟩ _ => rfl

/-! ### Extending `ArithDAG` layer by layer and building the unified block DP DAG -/

/-- Append `k` new gates to an existing `ArithDAG F σ`, allowing each new gate `j` to reference
both existing gates (`0 .. D.numGates - 1`) and earlier new gates (`D.numGates ..`). -/
@[expose] def ArithDAG.extend {F σ : Type*} (D : ArithDAG F σ) (k : ℕ)
    (newGates : ∀ j : Fin k, ArithGate F σ (D.numGates + j.1)) : ArithDAG F σ where
  numGates := D.numGates + k
  gates i :=
    if h : i.1 < D.numGates then D.gates ⟨i.1, h⟩
    else
      let j : Fin k := ⟨i.1 - D.numGates, by omega⟩
      (newGates j).cast (by dsimp [j]; omega)

theorem ArithDAG.size_extend {F σ : Type*} (D : ArithDAG F σ) (k : ℕ)
    (newGates : ∀ j : Fin k, ArithGate F σ (D.numGates + j.1)) :
    (D.extend k newGates).size = D.size + ∑ j : Fin k, (newGates j).wireCount := by
  simp only [ArithDAG.size_eq_sum]
  change (∑ i : Fin (D.numGates + k), ((D.extend k newGates).gates i).wireCount) = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by simp [ArithDAG.extend, i.2]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ D.numGates + j.1 < D.numGates := by omega
    simp only [ArithDAG.extend, Fin.val_natAdd, hnot, ↓reduceDIte, ArithGate.wireCount_cast]
    exact congrArg (fun x : Fin k => (newGates x).wireCount) (Fin.ext (Nat.add_sub_cancel_left _ _))

theorem ArithDAG.evalGate_extend_left {F σ : Type*} [CommSemiring F] (D : ArithDAG F σ) (k : ℕ)
    (newGates : ∀ j : Fin k, ArithGate F σ (D.numGates + j.1)) :
    ∀ (i : Fin D.numGates),
      (D.extend k newGates).evalGate ⟨i.1, Nat.lt_add_right k i.2⟩ = D.evalGate i := by
  intro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hgate : (D.extend k newGates).gates ⟨n, Nat.lt_add_right k hn⟩ = D.gates ⟨n, hn⟩ := by
      simp [ArithDAG.extend, hn]
    cases hg : D.gates ⟨n, hn⟩ with
    | input x =>
      rw [hg] at hgate
      rw [ArithDAG.evalGate_input _ _ hgate, ArithDAG.evalGate_input _ _ hg]
    | const c =>
      rw [hg] at hgate
      rw [ArithDAG.evalGate_const _ _ hgate, ArithDAG.evalGate_const _ _ hg]
    | add ws =>
      rw [hg] at hgate
      rw [ArithDAG.evalGate_add _ _ hgate, ArithDAG.evalGate_add _ _ hg]
      congr 1
      refine List.map_congr_left fun p _ =>
        congrArg (MvPolynomial.C p.2 * ·) (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hn))
    | mul ws =>
      rw [hg] at hgate
      rw [ArithDAG.evalGate_mul _ _ hgate, ArithDAG.evalGate_mul _ _ hg]
      congr 1
      refine List.map_congr_left fun p _ =>
        congrArg (MvPolynomial.C p.2 * ·) (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hn))

theorem ArithDAG.gates_extend_right {F σ : Type*} (D : ArithDAG F σ) (k : ℕ)
    (newGates : ∀ j : Fin k, ArithGate F σ (D.numGates + j.1)) (j : Fin k) :
    (D.extend k newGates).gates ⟨D.numGates + j.1, Nat.add_lt_add_left j.2 D.numGates⟩ =
      newGates j := by
  have hnot : ¬ D.numGates + j.1 < D.numGates := by omega
  simp only [ArithDAG.extend, hnot, ↓reduceDIte]
  have hEq : ∀ (j' : Fin k) (heq : D.numGates + j'.1 = D.numGates + j.1),
      j' = j → (newGates j').cast heq = newGates j := by
    rintro _ _ rfl; rfl
  exact hEq _ _ (Fin.ext (Nat.add_sub_cancel_left _ _))

/-- Single cell transition on an existing `ArithDAG`: adds at most `3 * b ^ 2 * |MidState|` wires
to advance `blockMidDP` from column `s` to column `s + 1`. -/
private theorem extend_cell_step {F σ : Type*} [CommSemiring F] {m b : ℕ}
    (R : Fin b → Fin b → Prop) [DecidableRel R]
    (hR_refl : ∀ x, R x x) (hR_trans : ∀ x y z, R x y → R y z → R x z)
    (Vcell : Fin m → Fin m → Fin b → Fin b → Fin b → Fin b → MvPolynomial σ F)
    (hV_R : ∀ r s t b' l r', Vcell r s t b' l r' ≠ 0 → R t b' ∧ R l r')
    (hV_atom : ∀ r s t b' l r',
      (∃ c : F, Vcell r s t b' l r' = MvPolynomial.C c) ∨
      (∃ v : σ, Vcell r s t b' l r' = MvPolynomial.X v))
    {ι : Type*} [Fintype ι]
    (rowEnd : ι → (Fin m → Fin b) → (Fin m → Fin b) → MvPolynomial σ F)
    (hRow : ∀ i top cur, (¬ ∀ c, R (top c) (cur c)) → rowEnd i top cur = 0)
    (r : Fin m) (s : ℕ) (hs : s < m)
    (D₀ : ArithDAG F σ) (z₀ : Fin D₀.numGates) (hz₀ : D₀.evalGate z₀ = 0)
    (out₀ : ι → (Fin m → {p : Fin b × Fin b // R p.1 p.2}) →
      {p : Fin b × Fin b // R p.1 p.2} → Fin D₀.numGates)
    (hout₀ : ∀ (i : ι) col cur,
      D₀.evalGate (out₀ i col cur) =
        blockMidDP Vcell (rowEnd i) r s (le_of_lt hs)
          (fun c => (col c).1.1) (fun c => (col c).1.2) cur.1.1 cur.1.2) :
    ∃ (D₁ : ArithDAG F σ) (z₁ : Fin D₁.numGates)
      (out₁ : ι → (Fin m → {p : Fin b × Fin b // R p.1 p.2}) →
        {p : Fin b × Fin b // R p.1 p.2} → Fin D₁.numGates),
      D₁.size ≤ D₀.size +
        3 * b ^ 2 * (Fintype.card ι *
          (Fintype.card {p : Fin b × Fin b // R p.1 p.2}) ^ (m + 1)) ∧
      D₁.evalGate z₁ = 0 ∧
      ∀ (i : ι) col cur,
        D₁.evalGate (out₁ i col cur) =
          blockMidDP Vcell (rowEnd i) r (s + 1) hs
            (fun c => (col c).1.1) (fun c => (col c).1.2) cur.1.1 cur.1.2 := by
  classical
  let PairR := {p : Fin b × Fin b // R p.1 p.2}
  let MidState := ι × (Fin m → PairR) × PairR
  let Quad := Fin b × Fin b × Fin b × Fin b
  let eQuad : Quad ≃ Fin (Fintype.card Quad) := Fintype.equivFin Quad
  let eMid : MidState ≃ Fin (Fintype.card MidState) := Fintype.equivFin MidState
  let eIn : (Fin b × Fin b) ≃ Fin (b * b) := finProdFinEquiv
  let eMul : (MidState × (Fin b × Fin b)) ≃ Fin (Fintype.card MidState * (b * b)) :=
    (Equiv.prodCongr eMid eIn).trans finProdFinEquiv
  -- Layer 1: one atom gate (0 wires) for each `(t, b', l, r') : Quad`.
  let atomGateOf (q : Quad) (N : ℕ) : ArithGate F σ N :=
    if h : ∃ c : F, Vcell r ⟨s, hs⟩ q.1 q.2.1 q.2.2.1 q.2.2.2 = MvPolynomial.C c then
      .const h.choose
    else
      .input ((hV_atom r ⟨s, hs⟩ q.1 q.2.1 q.2.2.1 q.2.2.2).resolve_left h).choose
  let D1 : ArithDAG F σ := D₀.extend (Fintype.card Quad) fun j =>
    atomGateOf (eQuad.symm j) (D₀.numGates + j.1)
  have hD1_size : D1.size = D₀.size := by
    rw [ArithDAG.size_extend]
    have h0 : ∑ j : Fin (Fintype.card Quad),
        (atomGateOf (eQuad.symm j) (D₀.numGates + j.1)).wireCount = 0 :=
      Finset.sum_eq_zero fun j _ => by
        dsimp only [atomGateOf]; split_ifs <;> rfl
    omega
  have hD1_atom : ∀ q : Quad,
      D1.evalGate ⟨D₀.numGates + (eQuad q).1, Nat.add_lt_add_left (eQuad q).2 _⟩ =
        Vcell r ⟨s, hs⟩ q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    intro q
    have hgt := ArithDAG.gates_extend_right D₀ _ (fun j => atomGateOf (eQuad.symm j) _) (eQuad q)
    rw [Equiv.symm_apply_apply] at hgt
    dsimp only [atomGateOf] at hgt
    split_ifs at hgt with hc
    · rw [ArithDAG.evalGate_const _ _ hgt, ← hc.choose_spec]
    · rw [ArithDAG.evalGate_input _ _ hgt,
        ← ((hV_atom r ⟨s, hs⟩ q.1 q.2.1 q.2.2.1 q.2.2.2).resolve_left hc).choose_spec]
  -- Layer 2: one `.mul` gate (≤ 2 wires) for each `(st, (t_in, l_in))`.
  let mulGateFn (k : Fin (Fintype.card MidState * (b * b))) :
      ArithGate F σ (D1.numGates + k.1) :=
    let ⟨⟨i, col, cur⟩, ⟨t_in, l_in⟩⟩ := eMul.symm k
    if hok : R (col ⟨s, hs⟩).1.1 t_in ∧ R cur.1.1 l_in then
      let col' : Fin m → PairR :=
        Function.update col ⟨s, hs⟩ ⟨((col ⟨s, hs⟩).1.1, t_in), hok.1⟩
      let cur' : PairR := ⟨(cur.1.1, l_in), hok.2⟩
      let gPrev : Fin (D1.numGates + k.1) :=
        ⟨(out₀ i col' cur').1,
          lt_of_lt_of_le (out₀ i col' cur').2
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
      let q : Quad := (t_in, (col ⟨s, hs⟩).1.2, l_in, cur.1.2)
      let gAtom : Fin (D1.numGates + k.1) :=
        ⟨D₀.numGates + (eQuad q).1,
          lt_of_lt_of_le (Nat.add_lt_add_left (eQuad q).2 D₀.numGates) (Nat.le_add_right _ _)⟩
      .mul [(gPrev, 1), (gAtom, 1)]
    else .const 0
  let D2 : ArithDAG F σ := D1.extend (Fintype.card MidState * (b * b)) mulGateFn
  have hD2_size : D2.size ≤ D₀.size + 2 * (Fintype.card MidState * (b * b)) := by
    rw [ArithDAG.size_extend, hD1_size]
    refine Nat.add_le_add_left ?_ _
    calc ∑ j : Fin (Fintype.card MidState * (b * b)), (mulGateFn j).wireCount
        ≤ ∑ _j : Fin (Fintype.card MidState * (b * b)), 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          dsimp only [mulGateFn]
          rcases h : eMul.symm j with ⟨⟨i, col, cur⟩, ⟨t_in, l_in⟩⟩
          dsimp only
          split_ifs <;> simp
      _ = 2 * (Fintype.card MidState * (b * b)) := by simp [mul_comm]
  have hD2_mul : ∀ (i : ι) (col : Fin m → PairR) (cur : PairR) (t_in l_in : Fin b),
      D2.evalGate ⟨D1.numGates + (eMul ((i, col, cur), (t_in, l_in))).1,
        Nat.add_lt_add_left (eMul _).2 _⟩ =
      blockMidDP Vcell (rowEnd i) r s (le_of_lt hs)
        (fun c => (col c).1.1) (Function.update (fun c => (col c).1.2) ⟨s, hs⟩ t_in)
        cur.1.1 l_in *
      Vcell r ⟨s, hs⟩ t_in (col ⟨s, hs⟩).1.2 l_in cur.1.2 := by
    intro i col cur t_in l_in
    let k := eMul ((i, col, cur), (t_in, l_in))
    have hgt := ArithDAG.gates_extend_right D1 _ mulGateFn k
    dsimp only [mulGateFn] at hgt
    rw [Equiv.symm_apply_apply] at hgt
    by_cases hok : R (col ⟨s, hs⟩).1.1 t_in ∧ R cur.1.1 l_in
    · simp only [hok, and_self, ↓reduceDIte] at hgt
      rw [ArithDAG.evalGate_mul _ _ hgt]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, map_one, one_mul,
        mul_one]
      let col' : Fin m → PairR :=
        Function.update col ⟨s, hs⟩ ⟨((col ⟨s, hs⟩).1.1, t_in), hok.1⟩
      let cur' : PairR := ⟨(cur.1.1, l_in), hok.2⟩
      have h1 : D2.evalGate ⟨(out₀ i col' cur').1,
            lt_of_lt_of_le (out₀ i col' cur').2
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩ =
          blockMidDP Vcell (rowEnd i) r s (le_of_lt hs)
            (fun c => (col c).1.1) (Function.update (fun c => (col c).1.2) ⟨s, hs⟩ t_in)
            cur.1.1 l_in := by
        have hstep1 := ArithDAG.evalGate_extend_left D1 _ mulGateFn
          ⟨(out₀ i col' cur').1, Nat.lt_add_right _ (out₀ i col' cur').2⟩
        have hstep0 := ArithDAG.evalGate_extend_left D₀ (Fintype.card Quad)
          (fun j => atomGateOf (eQuad.symm j) (D₀.numGates + j.1)) (out₀ i col' cur')
        rw [hstep1, hstep0, hout₀]
        congr 1
        · funext c
          dsimp only [col']
          by_cases hc : c = ⟨s, hs⟩
          · subst hc; simp
          · simp [Function.update_of_ne hc]
        · funext c
          dsimp only [col']
          by_cases hc : c = ⟨s, hs⟩
          · subst hc; simp
          · simp [Function.update_of_ne hc]
      have h2 : D2.evalGate ⟨D₀.numGates + (eQuad (t_in, (col ⟨s, hs⟩).1.2, l_in, cur.1.2)).1,
            lt_of_lt_of_le (Nat.add_lt_add_left (eQuad _).2 _) (Nat.le_add_right _ _)⟩ =
          Vcell r ⟨s, hs⟩ t_in (col ⟨s, hs⟩).1.2 l_in cur.1.2 := by
        have hstep := ArithDAG.evalGate_extend_left D1 _ mulGateFn
          ⟨D₀.numGates + (eQuad (t_in, (col ⟨s, hs⟩).1.2, l_in, cur.1.2)).1,
            Nat.add_lt_add_left (eQuad _).2 _⟩
        exact hstep.trans (hD1_atom _)
      rw [h1, h2]
    · simp only [hok, ↓reduceDIte] at hgt
      rw [ArithDAG.evalGate_const _ _ hgt, map_zero]
      symm
      have hmid0 : blockMidDP Vcell (rowEnd i) r s (le_of_lt hs)
          (fun c => (col c).1.1) (Function.update (fun c => (col c).1.2) ⟨s, hs⟩ t_in)
          cur.1.1 l_in = 0 := by
        refine blockMidDP_eq_zero_of_not_rel R hR_refl hR_trans Vcell hV_R (rowEnd i) (hRow i) r s
          (le_of_lt hs) _ _ _ _ ?_
        rintro ⟨hc, hl⟩
        have hcs := hc ⟨s, hs⟩
        simp only [Function.update_self] at hcs
        exact hok ⟨hcs, hl⟩
      rw [hmid0, zero_mul]
  -- Layer 3: one `.add` gate (`b * b` wires) for each `st : MidState`.
  let addGateFn (j : Fin (Fintype.card MidState)) : ArithGate F σ (D2.numGates + j.1) :=
    let st := eMid.symm j
    .add ((List.finRange (b * b)).map fun p =>
      (⟨D1.numGates + (eMul (st, eIn.symm p)).1,
        lt_of_lt_of_le (Nat.add_lt_add_left (eMul _).2 D1.numGates) (Nat.le_add_right _ _)⟩, 1))
  let D3 : ArithDAG F σ := D2.extend (Fintype.card MidState) addGateFn
  refine ⟨D3, ⟨z₀.1, lt_of_lt_of_le z₀.2 (by dsimp [D3, D2, D1, ArithDAG.extend]; omega)⟩,
      fun i col cur =>
        ⟨D2.numGates + (eMid (i, col, cur)).1, Nat.add_lt_add_left (eMid _).2 _⟩, ?_, ?_, ?_⟩
  · have hD3_size : D3.size = D2.size + Fintype.card MidState * (b * b) := by
      rw [ArithDAG.size_extend]
      congr 1
      calc ∑ j : Fin (Fintype.card MidState), (addGateFn j).wireCount
          = ∑ _j : Fin (Fintype.card MidState), b * b :=
            Finset.sum_congr rfl fun j _ => by simp [addGateFn]
        _ = Fintype.card MidState * (b * b) := by simp
    have hcard : Fintype.card MidState = Fintype.card ι * (Fintype.card PairR) ^ (m + 1) := by
      dsimp only [MidState]
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ]
    rw [hD3_size]
    have hsq : b * b = b ^ 2 := (sq b).symm
    calc D2.size + Fintype.card MidState * (b * b)
        ≤ D₀.size + 3 * (b * b) * Fintype.card MidState := by nlinarith
      _ = D₀.size + 3 * b ^ 2 * (Fintype.card ι * Fintype.card PairR ^ (m + 1)) := by
          rw [hsq, hcard]
  · have h1 := ArithDAG.evalGate_extend_left D2 _ addGateFn
      ⟨z₀.1, lt_of_lt_of_le z₀.2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
    have h2 := ArithDAG.evalGate_extend_left D1 _ mulGateFn
      ⟨z₀.1, Nat.lt_add_right _ z₀.2⟩
    have h3 := ArithDAG.evalGate_extend_left D₀ (Fintype.card Quad)
      (fun j => atomGateOf (eQuad.symm j) (D₀.numGates + j.1)) z₀
    exact h1.trans (h2.trans (h3.trans hz₀))
  · intro i col cur
    have hgt := ArithDAG.gates_extend_right D2 _ addGateFn (eMid (i, col, cur))
    dsimp only [addGateFn] at hgt
    rw [Equiv.symm_apply_apply] at hgt
    rw [ArithDAG.evalGate_add _ _ hgt, List.map_map]
    have hlist :
        ((List.finRange (b * b)).map fun p =>
          MvPolynomial.C (1 : F) *
            D3.evalGate ⟨D1.numGates + (eMul ((i, col, cur), eIn.symm p)).1,
              lt_of_lt_of_le (Nat.add_lt_add_left (eMul _).2 _) (Nat.le_add_right _ _)⟩).sum =
        ∑ p : Fin (b * b),
          D2.evalGate ⟨D1.numGates + (eMul ((i, col, cur), eIn.symm p)).1,
            Nat.add_lt_add_left (eMul _).2 _⟩ := by
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_one, one_mul]
      exact ArithDAG.evalGate_extend_left D2 _ addGateFn
        ⟨D1.numGates + (eMul ((i, col, cur), eIn.symm p)).1, Nat.add_lt_add_left (eMul _).2 _⟩
    refine hlist.trans ?_
    rw [← Fintype.sum_equiv eIn
      (fun x => D2.evalGate ⟨D1.numGates + (eMul ((i, col, cur), x)).1,
        Nat.add_lt_add_left (eMul _).2 _⟩)
      _ (fun _ => by simp)]
    rw [Fintype.sum_prod_type]
    dsimp only [blockMidDP]
    refine Finset.sum_congr rfl fun t_in _ => Finset.sum_congr rfl fun l_in _ =>
      hD2_mul i col cur t_in l_in

/-- Unified cell-by-cell block DP DAG theorem: builds a single `ArithDAG F σ` computing
`blockRowEndDP Vcell m` on all `R`-compatible boundary pairs with wire count at most
`3 * b ^ 2 * m * ∑ r : Fin m, q ^ (m + r + 1)`, where `q = |{p : Fin b × Fin b // R p.1 p.2}|`.
-/
theorem exists_block_dp_dag {F σ : Type*} [CommSemiring F] {m b : ℕ}
    (R : Fin b → Fin b → Prop) [DecidableRel R]
    (hR_refl : ∀ x, R x x) (hR_trans : ∀ x y z, R x y → R y z → R x z)
    (Vcell : Fin m → Fin m → Fin b → Fin b → Fin b → Fin b → MvPolynomial σ F)
    (hV_R : ∀ r s t b' l r', Vcell r s t b' l r' ≠ 0 → R t b' ∧ R l r')
    (hV_atom : ∀ r s t b' l r',
      (∃ c : F, Vcell r s t b' l r' = MvPolynomial.C c) ∨
      (∃ v : σ, Vcell r s t b' l r' = MvPolynomial.X v)) :
    ∃ (D : ArithDAG F σ) (z : Fin D.numGates)
      (out : (Fin m → {p : Fin b × Fin b // R p.1 p.2}) →
        (Fin m → {p : Fin b × Fin b // R p.1 p.2}) → Fin D.numGates),
      D.size ≤ 3 * b ^ 2 * m *
        ∑ r : Fin m, (Fintype.card {p : Fin b × Fin b // R p.1 p.2}) ^ (m + r.1 + 1) ∧
      D.evalGate z = 0 ∧
      ∀ col row,
        D.evalGate (out col row) =
          blockRowEndDP Vcell m le_rfl
            (fun c => (col c).1.1) (fun c => (col c).1.2)
            (fun i => (row i).1.1) (fun i => (row i).1.2) := by
  classical
  let PairR := {p : Fin b × Fin b // R p.1 p.2}
  let q := Fintype.card PairR
  have hrow : ∀ (r : ℕ) (hr : r ≤ m),
      ∃ (D : ArithDAG F σ) (z : Fin D.numGates)
        (out : (Fin m → PairR) → (Fin r → PairR) → Fin D.numGates),
        D.size ≤ 3 * b ^ 2 * m * ∑ i : Fin r, q ^ (m + i.1 + 1) ∧
        D.evalGate z = 0 ∧
        ∀ col row,
          D.evalGate (out col row) =
            blockRowEndDP Vcell r hr
              (fun c => (col c).1.1) (fun c => (col c).1.2)
              (fun i => (row i).1.1) (fun i => (row i).1.2) := by
    intro r
    induction r with
    | zero =>
      intro _
      let D0 : ArithDAG F σ :=
        { numGates := 2
          gates := fun i => if i.1 = 0 then .const 0 else .const 1 }
      refine ⟨D0, ⟨0, Nat.zero_lt_two⟩, fun col _ =>
          if (fun c => (col c).1.1) = (fun c => (col c).1.2) then ⟨1, Nat.one_lt_two⟩
          else ⟨0, Nat.zero_lt_two⟩, ?_, ?_, ?_⟩
      · have hs : D0.size = 0 := by
          simp only [ArithDAG.size_eq_sum]
          rw [Fin.sum_univ_two]
          simp [D0]
        omega
      · exact (ArithDAG.evalGate_const D0 ⟨0, Nat.zero_lt_two⟩ rfl).trans MvPolynomial.C.map_zero
      · intro col row
        dsimp only [blockRowEndDP]
        split_ifs with heq
        · exact (ArithDAG.evalGate_const D0 ⟨1, Nat.one_lt_two⟩ rfl).trans MvPolynomial.C.map_one
        · exact (ArithDAG.evalGate_const D0 ⟨0, Nat.zero_lt_two⟩ rfl).trans MvPolynomial.C.map_zero
    | succ r ih =>
      intro hr
      obtain ⟨D₀, z₀, out₀, hsize₀, hz₀, hout₀⟩ := ih (Nat.le_of_succ_le hr)
      -- Inner induction on `s ≤ m` to sweep row `r`.
      have hcol : ∀ (s : ℕ) (hs : s ≤ m),
          ∃ (D : ArithDAG F σ) (z : Fin D.numGates)
            (out : (Fin r → PairR) → (Fin m → PairR) → PairR → Fin D.numGates),
            D.size ≤ D₀.size + 3 * b ^ 2 * s * q ^ (m + r + 1) ∧
            D.evalGate z = 0 ∧
            ∀ rowPrev col cur,
              D.evalGate (out rowPrev col cur) =
                blockMidDP Vcell
                  (fun top' cur' => blockRowEndDP Vcell r (Nat.le_of_succ_le hr) top' cur'
                    (fun i => (rowPrev i).1.1) (fun i => (rowPrev i).1.2))
                  ⟨r, hr⟩ s hs
                  (fun c => (col c).1.1) (fun c => (col c).1.2) cur.1.1 cur.1.2 := by
        intro s
        induction s with
        | zero =>
          intro _
          refine ⟨D₀, z₀, fun rowPrev col cur =>
              if cur.1.1 = cur.1.2 then out₀ col rowPrev else z₀,
            by simp, hz₀, fun rowPrev col cur => ?_⟩
          dsimp only [blockMidDP]
          split_ifs with heq
          · exact hout₀ col rowPrev
          · exact hz₀
        | succ s ihs =>
          intro hs
          obtain ⟨Ds, zs, outs, hsizes, hzs, houts⟩ := ihs (Nat.le_of_succ_le hs)
          obtain ⟨Ds', zs', outs', hsizes', hzs', houts'⟩ :=
            extend_cell_step R hR_refl hR_trans Vcell hV_R hV_atom
              (fun (rowPrev : Fin r → PairR) top' cur' =>
                blockRowEndDP Vcell r (Nat.le_of_succ_le hr) top' cur'
                  (fun i => (rowPrev i).1.1) (fun i => (rowPrev i).1.2))
              (fun _ top' cur' hnc =>
                blockRowEndDP_eq_zero_of_not_rel R hR_refl hR_trans Vcell hV_R r
                  (Nat.le_of_succ_le hr) top' cur' _ _ fun h => hnc h.1)
              ⟨r, hr⟩ s hs Ds zs hzs outs houts
          refine ⟨Ds', zs', outs', ?_, hzs', houts'⟩
          have hcard : Fintype.card (Fin r → PairR) * q ^ (m + 1) = q ^ (m + r + 1) := by
            rw [Fintype.card_fun, Fintype.card_fin, ← pow_add]
            congr 1; omega
          rw [hcard] at hsizes'
          calc Ds'.size ≤ Ds.size + 3 * b ^ 2 * q ^ (m + r + 1) := hsizes'
            _ ≤ (D₀.size + 3 * b ^ 2 * s * q ^ (m + r + 1)) +
                  3 * b ^ 2 * q ^ (m + r + 1) := Nat.add_le_add_right hsizes _
            _ = D₀.size + 3 * b ^ 2 * (s + 1) * q ^ (m + r + 1) := by ring
      obtain ⟨Dm, zm, outm, hsizem, hzm, houtm⟩ := hcol m le_rfl
      refine ⟨Dm, zm, fun col row =>
          outm (fun i => row ⟨i.1, Nat.lt_succ_of_lt i.2⟩) col (row ⟨r, Nat.lt_succ_self r⟩),
        ?_, hzm, fun col row => ?_⟩
      · rw [Fin.sum_univ_castSucc, mul_add]
        calc Dm.size ≤ D₀.size + 3 * b ^ 2 * m * q ^ (m + r + 1) := hsizem
          _ ≤ 3 * b ^ 2 * m * ∑ i : Fin r, q ^ (m + i.1 + 1) +
                3 * b ^ 2 * m * q ^ (m + r + 1) := Nat.add_le_add_right hsize₀ _
      · exact houtm _ _ _
  exact hrow m le_rfl

end Papers.arxiv_2602_11975
