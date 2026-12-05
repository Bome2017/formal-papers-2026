module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "An Improved Lower Bound for
   the de Bruijn–Erdős Consecutive Gap Problem", arXiv:2605.30959 (v1),
   https://arxiv.org/abs/2605.30959v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Consecutive Circle Gaps, Block Sums, and Rotation Invariance

This module formalizes the unit-circle partition geometry, consecutive `r`-block sum functionals,
and translation/rotation invariance from Section 1 of Samuel Korsky, *An Improved Lower Bound for
the de Bruijn–Erdős Consecutive Gap Problem* (`arXiv:2605.30959v1`).

Given a sequence `x : ℕ → UnitAddCircle` of distinct points on the unit circle `ℝ ⧸ ℤ` and an
integer `r ≥ 1`, inserting the first `n` points partitions the circle into `n` intervals with
cyclic lengths `g_0^{(n)}, …, g_{n-1}^{(n)}`. We define the maximum `r`-block sum `maxBlockSum`
(`M_n^{(r)}`), the minimum `r`-block sum `minBlockSum` (`m_n^{(r)}`), and their ratio `blockRatio`
(`R_n^{(r)} = M_n^{(r)} / m_n^{(r)}`) directly on `UnitAddCircle`, develop the finite-set and
sequence cyclic gap APIs, and prove invariance under circle rotations.

## Main declarations

* `Papers.arxiv_2605_30959.icoRep`: canonical representative in `[0, 1)` of a point on
  `UnitAddCircle`.
* `Papers.arxiv_2605_30959.finsetCircleGap`, `Papers.arxiv_2605_30959.finsetBlockSum`:
  cyclic consecutive gap lengths and `r`-block sums of a finite subset of `UnitAddCircle`.
* `Papers.arxiv_2605_30959.maxBlockSum`, `Papers.arxiv_2605_30959.minBlockSum`,
  `Papers.arxiv_2605_30959.blockRatio`: maximum `r`-block length `M_n^{(r)}`, minimum `r`-block
  length `m_n^{(r)}`, and consecutive gap ratio `R_n^{(r)} = M_n^{(r)} / m_n^{(r)}`.
* `Papers.arxiv_2605_30959.circleGap`, `Papers.arxiv_2605_30959.blockSum`: indexed cyclic gap
  lengths and `r`-block sums along an injective sequence `x : ℕ → UnitAddCircle`.
* `Papers.arxiv_2605_30959.maxBlockSum_add_const`,
  `Papers.arxiv_2605_30959.minBlockSum_add_const`,
  `Papers.arxiv_2605_30959.blockRatio_add_const`: rotation invariance on `UnitAddCircle`.

## Source correspondence

* Section 1 (`Stick_Breaking.tex`, lines 43–85): `prefixFinset`, `circleGap`, `blockSum`,
  `maxBlockSum`, `minBlockSum`, `blockRatio`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_30959

/-! ### Canonical `[0, 1)` Representatives and Finite Partition Gaps on `UnitAddCircle` -/

/-- The canonical representative in `[0, 1)` of a point on `UnitAddCircle = ℝ ⧸ ℤ`. -/
def icoRep (p : UnitAddCircle) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 p : ℝ)

theorem icoRep_def (p : UnitAddCircle) :
    icoRep p = (AddCircle.equivIco (1 : ℝ) 0 p : ℝ) := by rfl

/-- Every canonical representative `icoRep p` lies in `[0, 1)`. -/
theorem icoRep_mem_Ico (p : UnitAddCircle) : icoRep p ∈ Set.Ico (0 : ℝ) 1 := by
  simpa [icoRep] using (AddCircle.equivIco (1 : ℝ) 0 p).2

/-- Every canonical representative `icoRep p` is nonnegative. -/
theorem icoRep_nonneg (p : UnitAddCircle) : 0 ≤ icoRep p := (icoRep_mem_Ico p).1

/-- Every canonical representative `icoRep p` is strictly less than `1`. -/
theorem icoRep_lt_one (p : UnitAddCircle) : icoRep p < 1 := (icoRep_mem_Ico p).2

/-- The canonical representative map `icoRep : UnitAddCircle → ℝ` is injective. -/
theorem injective_icoRep : Function.Injective icoRep := fun _ _ h ↦
  (AddCircle.equivIco (1 : ℝ) 0).injective (Subtype.ext h)

@[simp, grind =]
theorem coe_icoRep (p : UnitAddCircle) : (icoRep p : UnitAddCircle) = p := AddCircle.coe_equivIco

/-- The canonical representative of the quotient class of `t ∈ [0, 1)` is `t` itself. -/
theorem icoRep_coe_of_mem_Ico {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    icoRep (t : UnitAddCircle) = t := by
  have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
  simpa [icoRep] using AddCircle.equivIco_coe_of_mem ht'

@[simp, grind =]
theorem icoRep_zero : icoRep (0 : UnitAddCircle) = 0 := by
  rw [← AddCircle.coe_zero, icoRep_coe_of_mem_Ico ⟨le_rfl, zero_lt_one⟩]

private theorem icoRep_coe_sub_eq {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (c : UnitAddCircle) :
    icoRep ((s : UnitAddCircle) - c) =
      if icoRep c ≤ s then s - icoRep c else s - icoRep c + 1 := by
  set d := icoRep c
  have hd := icoRep_mem_Ico c
  rw [← coe_icoRep c]
  split_ifs with hds
  · rw [← AddCircle.coe_sub,
      icoRep_coe_of_mem_Ico ⟨by linarith [hs.1, hd.1], by linarith [hs.2, hd.1]⟩]
  · push Not at hds
    have hcoe : ((s - d + 1 : ℝ) : UnitAddCircle) = (s : UnitAddCircle) - (d : UnitAddCircle) := by
      rw [← AddCircle.coe_sub, ← AddCircle.coe_add_period (1 : ℝ) (s - d)]
    rw [← hcoe, icoRep_coe_of_mem_Ico ⟨by linarith [hs.1, hd.2], by linarith [hds]⟩]

/-- The image of a finite subset `S ⊆ UnitAddCircle` in `[0, 1)` under `icoRep`. -/
def icoFinset (S : Finset UnitAddCircle) : Finset ℝ := S.image icoRep

theorem icoFinset_def (S : Finset UnitAddCircle) : icoFinset S = S.image icoRep := by rfl

/-- `icoFinset S` has the same cardinality as `S`. -/
@[simp, grind =]
theorem card_icoFinset (S : Finset UnitAddCircle) : (icoFinset S).card = S.card :=
  Finset.card_image_of_injective S injective_icoRep

/-- The `i`-th point of `icoFinset S` in strictly increasing order on `[0, 1)`. -/
def sortedFinsetPt (S : Finset UnitAddCircle) (i : Fin S.card) : ℝ :=
  ((icoFinset S).orderIsoOfFin (card_icoFinset S) i : ℝ)

theorem sortedFinsetPt_def (S : Finset UnitAddCircle) (i : Fin S.card) :
    sortedFinsetPt S i = ((icoFinset S).orderIsoOfFin (card_icoFinset S) i : ℝ) := by rfl

theorem sortedFinsetPt_eq_orderEmb (S : Finset UnitAddCircle) (i : Fin S.card) :
    sortedFinsetPt S i = (icoFinset S).orderEmbOfFin (card_icoFinset S) i := by rfl

/-- The map `sortedFinsetPt S` is strictly monotone on `Fin S.card`. -/
theorem strictMono_sortedFinsetPt (S : Finset UnitAddCircle) : StrictMono (sortedFinsetPt S) :=
  ((icoFinset S).orderEmbOfFin (card_icoFinset S)).strictMono

/-- Every sorted representative `sortedFinsetPt S i` belongs to `icoFinset S`. -/
theorem sortedFinsetPt_mem_icoFinset (S : Finset UnitAddCircle) (i : Fin S.card) :
    sortedFinsetPt S i ∈ icoFinset S :=
  (icoFinset S).orderEmbOfFin_mem (card_icoFinset S) i

/-- Every sorted representative `sortedFinsetPt S i` lies in `[0, 1)`. -/
theorem sortedFinsetPt_mem_Ico (S : Finset UnitAddCircle) (i : Fin S.card) :
    sortedFinsetPt S i ∈ Set.Ico (0 : ℝ) 1 := by
  rcases Finset.mem_image.mp (sortedFinsetPt_mem_icoFinset S i) with ⟨p, _, hp⟩
  exact hp ▸ icoRep_mem_Ico p

/-- Every sorted representative `sortedFinsetPt S i` is nonnegative. -/
theorem sortedFinsetPt_nonneg (S : Finset UnitAddCircle) (i : Fin S.card) :
    0 ≤ sortedFinsetPt S i := (sortedFinsetPt_mem_Ico S i).1

/-- Every sorted representative `sortedFinsetPt S i` is strictly less than `1`. -/
theorem sortedFinsetPt_lt_one (S : Finset UnitAddCircle) (i : Fin S.card) :
    sortedFinsetPt S i < 1 := (sortedFinsetPt_mem_Ico S i).2

/-- When `0 ∈ S`, the initial sorted representative `sortedFinsetPt S 0` equals `0`. -/
theorem sortedFinsetPt_zero_eq_zero_of_zero_mem {S : Finset UnitAddCircle}
    (h0 : (0 : UnitAddCircle) ∈ S) :
    sortedFinsetPt S ⟨0, Finset.card_pos.mpr ⟨0, h0⟩⟩ = 0 := by
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
  rw [sortedFinsetPt_eq_orderEmb, Finset.orderEmbOfFin_zero (card_icoFinset S) hpos]
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨0, h0, icoRep_zero⟩)) ?_
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem (icoFinset S) _)
  exact hp ▸ icoRep_nonneg p

/-- The `i`-th cyclic gap length of a finite subset `S ⊆ UnitAddCircle`, equal to
`s_{i+1} - s_i` for `i + 1 < |S|` and `1 + s_0 - s_i` at the wrap-around index `i = |S| - 1`. -/
def finsetCircleGap (S : Finset UnitAddCircle) (i : Fin S.card) : ℝ :=
  if h : i.val + 1 < S.card then
    sortedFinsetPt S ⟨i.val + 1, h⟩ - sortedFinsetPt S i
  else
    1 + sortedFinsetPt S ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - sortedFinsetPt S i

theorem finsetCircleGap_def (S : Finset UnitAddCircle) (i : Fin S.card) :
    finsetCircleGap S i =
      if h : i.val + 1 < S.card then
        sortedFinsetPt S ⟨i.val + 1, h⟩ - sortedFinsetPt S i
      else
        1 + sortedFinsetPt S ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - sortedFinsetPt S i := by rfl

theorem finsetCircleGap_of_succ_lt {T : Finset UnitAddCircle} {u : Fin T.card}
    (hu : u.val + 1 < T.card) :
    finsetCircleGap T u = sortedFinsetPt T ⟨u.val + 1, hu⟩ - sortedFinsetPt T u := by
  rw [finsetCircleGap_def, dite_eq_left_of_eq_true (eq_true hu)]

theorem finsetCircleGap_of_not_succ_lt {T : Finset UnitAddCircle} {u : Fin T.card}
    (hu : ¬ u.val + 1 < T.card) :
    finsetCircleGap T u =
      1 + sortedFinsetPt T ⟨0, Nat.zero_lt_of_lt u.isLt⟩ - sortedFinsetPt T u := by
  rw [finsetCircleGap_def, dite_eq_right_of_eq_false (eq_false hu)]

/-- Every cyclic gap of a finite subset `S ⊆ UnitAddCircle` has strictly positive length. -/
theorem finsetCircleGap_pos (S : Finset UnitAddCircle) (i : Fin S.card) :
    0 < finsetCircleGap S i := by
  rw [finsetCircleGap_def]
  split_ifs with h
  · exact sub_pos.mpr (strictMono_sortedFinsetPt S (Nat.lt_succ_self i.val))
  · linarith [sortedFinsetPt_nonneg S ⟨0, Nat.zero_lt_of_lt i.isLt⟩, sortedFinsetPt_lt_one S i]

/-- The sum of `r` consecutive cyclic gaps of `S` starting at index `i`. -/
def finsetBlockSum (S : Finset UnitAddCircle) (r : ℕ) (i : Fin S.card) : ℝ :=
  ∑ k ∈ Finset.range r,
    finsetCircleGap S ⟨(i.val + k) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem finsetBlockSum_def (S : Finset UnitAddCircle) (r : ℕ) (i : Fin S.card) :
    finsetBlockSum S r i =
      ∑ k ∈ Finset.range r,
        finsetCircleGap S ⟨(i.val + k) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by rfl

private theorem sum_fin_succ_sub {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ j : Fin m, (f j.succ - f j.castSucc)) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => rw [Finset.univ_eq_empty, Finset.sum_empty, Fin.last_zero, sub_self]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [← Fin.castSucc_succ]
    rw [ih (fun j ↦ f j.castSucc), Fin.castSucc_zero, Fin.succ_last]; ring

/-- The cyclic gap lengths of any nonempty finite subset `S ⊆ UnitAddCircle` sum to `1`. -/
theorem sum_finsetCircleGap_eq_one {S : Finset UnitAddCircle} (hS : S.Nonempty) :
    ∑ i : Fin S.card, finsetCircleGap S i = 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hS).ne'
  let e : Fin (m + 1) ≃ Fin S.card := finCongr hm.symm
  rw [← Equiv.sum_comp e (finsetCircleGap S), Fin.sum_univ_castSucc]
  let f : Fin (m + 1) → ℝ := fun j ↦ sortedFinsetPt S (e j)
  have hinit : ∀ j : Fin m, finsetCircleGap S (e j.castSucc) = f j.succ - f j.castSucc := fun j ↦ by
    have hj : (e j.castSucc).val + 1 < S.card := by simp [e, hm]
    rw [finsetCircleGap_def]; split_ifs; rfl
  have hlast : finsetCircleGap S (e (Fin.last m)) = 1 + f 0 - f (Fin.last m) := by
    have hj : ¬ (e (Fin.last m)).val + 1 < S.card := by simp [e, hm]
    rw [finsetCircleGap_def]; split_ifs; rfl
  simp_rw [hinit, hlast]; rw [sum_fin_succ_sub]; ring

private def cyclicShiftEquiv {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.val + (n - k % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext; dsimp
    have hlt := Nat.mod_lt k hn
    rw [(Nat.add_mod_mod i.val k n).symm, Nat.mod_add_mod]
    have hsum : i.val + k % n + (n - k % n) = i.val + 1 * n := by omega
    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  right_inv j := by
    ext; dsimp
    have hlt := Nat.mod_lt k hn
    rw [← Nat.add_mod_mod, Nat.mod_add_mod]
    have hsum : j.val + (n - k % n) + k % n = j.val + 1 * n := by omega
    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- The sum of all `r`-block sums of a nonempty finite subset `S ⊆ UnitAddCircle` equals `r`. -/
theorem sum_finsetBlockSum_eq {S : Finset UnitAddCircle} (hS : S.Nonempty) (r : ℕ) :
    ∑ i : Fin S.card, finsetBlockSum S r i = r := by
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  simp_rw [finsetBlockSum_def]
  rw [Finset.sum_comm]
  have hinner : ∀ k : ℕ,
      (∑ i : Fin S.card, finsetCircleGap S ⟨(i.val + k) % S.card, Nat.mod_lt _ hpos⟩) = 1 :=
    fun k ↦ (Equiv.sum_comp (cyclicShiftEquiv hpos k) (finsetCircleGap S)).trans
      (sum_finsetCircleGap_eq_one hS)
  simp [hinner]

/-! ### Core Paper Functionals (`M_n^{(r)}`, `m_n^{(r)}`, `R_n^{(r)}`) and Sequence Gap API -/

/-- The finite set `{x 0, …, x (n - 1)}` of the first `n` points of `x : ℕ → UnitAddCircle`. -/
def prefixFinset (x : ℕ → UnitAddCircle) (n : ℕ) : Finset UnitAddCircle :=
  (Finset.range n).image x

theorem prefixFinset_def (x : ℕ → UnitAddCircle) (n : ℕ) :
    prefixFinset x n = (Finset.range n).image x := by rfl

@[simp, grind =]
theorem prefixFinset_zero (x : ℕ → UnitAddCircle) : prefixFinset x 0 = ∅ := by simp [prefixFinset]

theorem prefixFinset_succ (x : ℕ → UnitAddCircle) (n : ℕ) :
    prefixFinset x (n + 1) = insert (x n) (prefixFinset x n) := by
  simp [prefixFinset, Finset.range_add_one]

/-- When `x` is injective, `prefixFinset x n` has cardinality `n`. -/
theorem card_prefixFinset {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (n : ℕ) :
    (prefixFinset x n).card = n := by
  rw [prefixFinset, Finset.card_image_of_injective _ hx, Finset.card_range]

theorem prefixFinset_nonempty {x : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) :
    (prefixFinset x n).Nonempty :=
  ⟨x 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩⟩

theorem zero_mem_prefixFinset_sub (x : ℕ → UnitAddCircle) {n : ℕ} (hn : 1 ≤ n) :
    (0 : UnitAddCircle) ∈ prefixFinset (fun m ↦ x m - x 0) n :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, sub_self _⟩

/-- The maximum total length `M_n^{(r)}` of `r` consecutive intervals determined by the first `n`
points of `x` on `UnitAddCircle`. -/
def maxBlockSum (x : ℕ → UnitAddCircle) (r n : ℕ) : ℝ :=
  sSup (Set.range (finsetBlockSum (prefixFinset x n) r))

theorem maxBlockSum_def (x : ℕ → UnitAddCircle) (r n : ℕ) :
    maxBlockSum x r n = sSup (Set.range (finsetBlockSum (prefixFinset x n) r)) := by rfl

/-- The minimum total length `m_n^{(r)}` of `r` consecutive intervals determined by the first `n`
points of `x` on `UnitAddCircle`. -/
def minBlockSum (x : ℕ → UnitAddCircle) (r n : ℕ) : ℝ :=
  sInf (Set.range (finsetBlockSum (prefixFinset x n) r))

theorem minBlockSum_def (x : ℕ → UnitAddCircle) (r n : ℕ) :
    minBlockSum x r n = sInf (Set.range (finsetBlockSum (prefixFinset x n) r)) := by rfl

/-- The consecutive gap ratio `R_n^{(r)} = M_n^{(r)} / m_n^{(r)}` after inserting the first `n`
points of `x` on `UnitAddCircle`. -/
def blockRatio (x : ℕ → UnitAddCircle) (r n : ℕ) : ℝ :=
  maxBlockSum x r n / minBlockSum x r n

theorem blockRatio_def (x : ℕ → UnitAddCircle) (r n : ℕ) :
    blockRatio x r n = maxBlockSum x r n / minBlockSum x r n := by rfl

/-- The `i`-th cyclic gap length `g_i^{(n)}` of an injective sequence `x : ℕ → UnitAddCircle`
after inserting the first `n` points. -/
def circleGap (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (n : ℕ) (i : Fin n) : ℝ :=
  finsetCircleGap (prefixFinset x n) ((finCongr (card_prefixFinset hx n)).symm i)

theorem circleGap_def (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (n : ℕ) (i : Fin n) :
    circleGap x hx n i =
      finsetCircleGap (prefixFinset x n) ((finCongr (card_prefixFinset hx n)).symm i) := by rfl

/-- The `r`-block sum `g_i^{(n)} + ⋯ + g_{i+r-1}^{(n)}` starting at cyclic index `i : Fin n`. -/
def blockSum (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (r n : ℕ) (i : Fin n) : ℝ :=
  finsetBlockSum (prefixFinset x n) r ((finCongr (card_prefixFinset hx n)).symm i)

theorem blockSum_def (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (r n : ℕ) (i : Fin n) :
    blockSum x hx r n i =
      finsetBlockSum (prefixFinset x n) r ((finCongr (card_prefixFinset hx n)).symm i) := by rfl

/-- Every cyclic gap `circleGap x hx n i` is strictly positive. -/
theorem circleGap_pos {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {n : ℕ} (i : Fin n) :
    0 < circleGap x hx n i := finsetCircleGap_pos _ _

/-- For `1 ≤ n`, the `n` cyclic gaps of an injective sequence sum to `1`. -/
theorem sum_circleGap_eq_one {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {n : ℕ}
    (hn : 1 ≤ n) : ∑ i : Fin n, circleGap x hx n i = 1 := by
  simp_rw [circleGap_def]
  rw [Equiv.sum_comp (finCongr (card_prefixFinset hx n)).symm]
  exact sum_finsetCircleGap_eq_one (prefixFinset_nonempty hn)

/-- Explicit sum representation of `blockSum` in terms of `circleGap`. -/
theorem blockSum_eq_sum {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r n : ℕ)
    (i : Fin n) :
    blockSum x hx r n i =
      ∑ k ∈ Finset.range r, circleGap x hx n ⟨(i.val + k) % n,
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  rw [blockSum_def, finsetBlockSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [circleGap_def]; congr 1; ext; simp [card_prefixFinset hx n]

theorem range_blockSum_eq {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r n : ℕ) :
    Set.range (blockSum x hx r n) = Set.range (finsetBlockSum (prefixFinset x n) r) := by
  ext y; simp only [Set.mem_range, blockSum_def]
  exact (finCongr (card_prefixFinset hx n)).symm.exists_congr_left

/-- Every `r`-block sum is at most `maxBlockSum x r n`. -/
theorem blockSum_le_maxBlockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r n : ℕ)
    (i : Fin n) : blockSum x hx r n i ≤ maxBlockSum x r n := by
  rw [maxBlockSum_def, ← range_blockSum_eq hx]
  exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- `minBlockSum x r n` is at most every `r`-block sum. -/
theorem minBlockSum_le_blockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r n : ℕ)
    (i : Fin n) : minBlockSum x r n ≤ blockSum x hx r n i := by
  rw [minBlockSum_def, ← range_blockSum_eq hx]
  exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩

/-- For `1 ≤ n`, some `r`-block attains `maxBlockSum x r n`. -/
theorem exists_blockSum_eq_maxBlockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ i : Fin n, blockSum x hx r n i = maxBlockSum x r n := by
  have hne : (Set.range (blockSum x hx r n)).Nonempty := ⟨blockSum x hx r n ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩
  rw [maxBlockSum_def, ← range_blockSum_eq hx]
  exact hne.csSup_mem (Set.finite_range _)

/-- For `1 ≤ n`, some `r`-block attains `minBlockSum x r n`. -/
theorem exists_blockSum_eq_minBlockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ i : Fin n, blockSum x hx r n i = minBlockSum x r n := by
  have hne : (Set.range (blockSum x hx r n)).Nonempty := ⟨blockSum x hx r n ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩
  rw [minBlockSum_def, ← range_blockSum_eq hx]
  exact hne.csInf_mem (Set.finite_range _)

/-- Characterization `maxBlockSum x r n ≤ c` for `1 ≤ n`. -/
theorem maxBlockSum_le_iff {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) {c : ℝ} :
    maxBlockSum x r n ≤ c ↔ ∀ i : Fin n, blockSum x hx r n i ≤ c :=
  ⟨fun hc i ↦ (blockSum_le_maxBlockSum hx r n i).trans hc,
   fun hc ↦ let ⟨i, hi⟩ := exists_blockSum_eq_maxBlockSum hx r hn; hi ▸ hc i⟩

/-- Characterization `c ≤ minBlockSum x r n` for `1 ≤ n`. -/
theorem le_minBlockSum_iff {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) {c : ℝ} :
    c ≤ minBlockSum x r n ↔ ∀ i : Fin n, c ≤ blockSum x hx r n i :=
  ⟨fun hc i ↦ hc.trans (minBlockSum_le_blockSum hx r n i),
   fun hc ↦ let ⟨i, hi⟩ := exists_blockSum_eq_minBlockSum hx r hn; hi ▸ hc i⟩

/-- Every `r`-block sum for `1 ≤ r` is strictly positive. -/
theorem blockSum_pos {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {r : ℕ} (hr : 1 ≤ r)
    {n : ℕ} (i : Fin n) : 0 < blockSum x hx r n i := by
  rw [blockSum_eq_sum]
  exact Finset.sum_pos (fun _ _ ↦ circleGap_pos hx _) ⟨0, Finset.mem_range.mpr hr⟩

/-- For `1 ≤ r` and `1 ≤ n`, `minBlockSum x r n` is strictly positive. -/
theorem minBlockSum_pos {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {r : ℕ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 1 ≤ n) : 0 < minBlockSum x r n := by
  obtain ⟨i, hi⟩ := exists_blockSum_eq_minBlockSum hx r hn
  exact hi ▸ blockSum_pos hx hr i

/-- For `1 ≤ n`, `minBlockSum x r n ≤ maxBlockSum x r n`. -/
theorem minBlockSum_le_maxBlockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r : ℕ)
    {n : ℕ} (hn : 1 ≤ n) : minBlockSum x r n ≤ maxBlockSum x r n :=
  (minBlockSum_le_blockSum hx r n ⟨0, hn⟩).trans (blockSum_le_maxBlockSum hx r n ⟨0, hn⟩)

/-- For `1 ≤ r` and `1 ≤ n`, `maxBlockSum x r n` is strictly positive. -/
theorem maxBlockSum_pos {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {r : ℕ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 1 ≤ n) : 0 < maxBlockSum x r n :=
  (minBlockSum_pos hx hr hn).trans_le (minBlockSum_le_maxBlockSum hx r hn)

/-- For `1 ≤ r` and `1 ≤ n`, the consecutive gap ratio satisfies `1 ≤ R_n^{(r)}`. -/
theorem one_le_blockRatio {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {r : ℕ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ blockRatio x r n := by
  rw [blockRatio_def, one_le_div (minBlockSum_pos hx hr hn)]
  exact minBlockSum_le_maxBlockSum hx r hn

/-- Characterization `blockRatio x r n ≤ ρ ↔ maxBlockSum x r n ≤ ρ * minBlockSum x r n`. -/
theorem blockRatio_le_iff {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {r : ℕ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} :
    blockRatio x r n ≤ ρ ↔ maxBlockSum x r n ≤ ρ * minBlockSum x r n := by
  rw [blockRatio_def, div_le_iff₀ (minBlockSum_pos hx hr hn)]

/-! ### Translation and Rotation Invariance on `UnitAddCircle` -/

theorem mod_eq_sub_of_ge_of_lt_two {a n : ℕ} (hge : n ≤ a) (hlt : a < n + n) :
    a % n = a - n := by
  have ha : a = (a - n) + 1 * n := by omega
  have hsub : a - n < n := by omega
  calc a % n = ((a - n) + 1 * n) % n := congrArg (· % n) ha
    _ = (a - n) % n := Nat.add_mul_mod_self_right _ _ _
    _ = a - n := Nat.mod_eq_of_lt hsub

private theorem card_filter_val_le {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun a : Fin n ↦ a.val ≤ j.val)).card = j.val + 1 := by
  rw [← Finset.card_range (j.val + 1)]
  refine Finset.card_bij (fun a _ ↦ a.val)
    (fun a ha ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2))
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
  have hm' : m ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact ⟨⟨m, Nat.lt_of_le_of_lt hm' j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩

private theorem card_filter_val_lt {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun a : Fin n ↦ a.val < j.val)).card = j.val := by
  refine (Finset.card_bij (fun a _ ↦ a.val)
    (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_).trans (Finset.card_range j.val)
  have hm' : m < j.val := Finset.mem_range.mp hm
  exact ⟨⟨m, hm'.trans j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩

/-- Translating a finite subset `S ⊆ UnitAddCircle` by `-c` cyclically permutes its gap lengths. -/
theorem exists_shift_finsetCircleGap_image_sub (S : Finset UnitAddCircle) (c : UnitAddCircle) :
    ∃ k : ℕ, ∀ i : Fin S.card,
      finsetCircleGap (S.image (fun p ↦ p - c))
          ((finCongr (Finset.card_image_of_injective S sub_left_injective)).symm i) =
        finsetCircleGap S ⟨(i.val + k) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  by_cases hS : S.Nonempty
  · classical
    have hpos : 0 < S.card := Finset.card_pos.mpr hS
    let S' := S.image (fun p ↦ p - c)
    have hcard' : S'.card = S.card := Finset.card_image_of_injective S sub_left_injective
    let s := sortedFinsetPt S
    let d := icoRep c
    let lowIdx : Finset (Fin S.card) := Finset.univ.filter (fun j ↦ s j < d)
    let k : ℕ := lowIdx.card
    refine ⟨k, ?_⟩
    have hk_le : k ≤ S.card :=
      (Finset.card_le_univ lowIdx).trans_eq (Fintype.card_fin S.card)
    have hlow_down : ∀ a b : Fin S.card, a < b → b ∈ lowIdx → a ∈ lowIdx := fun a b hab hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (strictMono_sortedFinsetPt S hab).trans (Finset.mem_filter.mp hb).2⟩
    have hs_lt_iff : ∀ j : Fin S.card, s j < d ↔ j.val < k := fun j ↦ by
      have hmem : (s j < d) ↔ j ∈ lowIdx := by simp [lowIdx]
      rw [hmem]
      refine ⟨fun hj ↦ ?_, fun hjk ↦ ?_⟩
      · have hsub : Finset.univ.filter (fun a : Fin S.card ↦ a.val ≤ j.val) ⊆ lowIdx := fun a ha ↦
          (lt_or_eq_of_le (Finset.mem_filter.mp ha).2).elim
            (fun hlt ↦ hlow_down a j hlt hj) (fun heq ↦ Fin.ext heq ▸ hj)
        have hcard := (card_filter_val_le j).symm.trans_le (Finset.card_le_card hsub)
        omega
      · by_contra hj
        have hsub : lowIdx ⊆ Finset.univ.filter (fun a : Fin S.card ↦ a.val < j.val) :=
            fun a ha ↦ by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases lt_trichotomy a j with hlt | rfl | hgt
          · exact hlt
          · exact (hj ha).elim
          · exact (hj (hlow_down j a hgt ha)).elim
        have hle := (Finset.card_le_card hsub).trans_eq (card_filter_val_lt j)
        omega
    let f : Fin S.card → ℝ := fun i ↦
      let j : Fin S.card := ⟨(i.val + k) % S.card, Nat.mod_lt _ hpos⟩
      if i.val + k < S.card then s j - d else s j - d + 1
    have hf_mem : ∀ i : Fin S.card, f i ∈ icoFinset S' := fun i ↦ by
      let j : Fin S.card := ⟨(i.val + k) % S.card, Nat.mod_lt _ hpos⟩
      obtain ⟨p, hpS, hp_eq⟩ := Finset.mem_image.mp (sortedFinsetPt_mem_icoFinset S j)
      have hp_coe : (s j : UnitAddCircle) = p := by
        change (sortedFinsetPt S j : UnitAddCircle) = p; rw [← hp_eq, coe_icoRep]
      refine Finset.mem_image.mpr ⟨p - c, Finset.mem_image.mpr ⟨p, hpS, rfl⟩, ?_⟩
      rw [← hp_coe, icoRep_coe_sub_eq (sortedFinsetPt_mem_Ico S j) c]
      by_cases hik : i.val + k < S.card
      · have hj_val : j.val = i.val + k := Nat.mod_eq_of_lt hik
        have hd_le : icoRep c ≤ s j := not_lt.mp fun hlt ↦ by have := (hs_lt_iff j).mp hlt; omega
        change (if icoRep c ≤ s j then s j - icoRep c else s j - icoRep c + 1) =
          if i.val + k < S.card then s j - d else s j - d + 1
        rw [ite_eq_left hd_le, ite_eq_left hik]
      · have hj_val : j.val = i.val + k - S.card :=
          mod_eq_sub_of_ge_of_lt_two (by omega) (by omega)
        have hnot_le : ¬ icoRep c ≤ s j := not_le.mpr ((hs_lt_iff j).mpr (by omega))
        change (if icoRep c ≤ s j then s j - icoRep c else s j - icoRep c + 1) =
          if i.val + k < S.card then s j - d else s j - d + 1
        rw [ite_eq_right hnot_le, ite_eq_right hik]
    have hf_mono : StrictMono f := fun i₁ i₂ hi ↦ by
      let j₁ : Fin S.card := ⟨(i₁.val + k) % S.card, Nat.mod_lt _ hpos⟩
      let j₂ : Fin S.card := ⟨(i₂.val + k) % S.card, Nat.mod_lt _ hpos⟩
      by_cases h2 : i₂.val + k < S.card
      · have h1 : i₁.val + k < S.card := by omega
        have hjlt : j₁ < j₂ := by
          change (i₁.val + k) % S.card < (i₂.val + k) % S.card
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
        have hs_lt := strictMono_sortedFinsetPt S hjlt
        simp only [f, h1, h2, ↓reduceIte]; linarith
      · by_cases h1 : i₁.val + k < S.card
        · have hs1 := sortedFinsetPt_lt_one S j₁
          have hs2 := sortedFinsetPt_nonneg S j₂
          simp only [f, h1, h2, ↓reduceIte]; linarith
        · have hj1 := mod_eq_sub_of_ge_of_lt_two (a := i₁.val + k) (n := S.card)
            (by omega) (by omega)
          have hj2 := mod_eq_sub_of_ge_of_lt_two (a := i₂.val + k) (n := S.card)
            (by omega) (by omega)
          have hjlt : j₁ < j₂ := by change (i₁.val + k) % S.card < (i₂.val + k) % S.card; omega
          have hs_lt := strictMono_sortedFinsetPt S hjlt
          simp only [f, h1, h2, ↓reduceIte]; linarith
    have hcard_eq : (icoFinset S').card = S.card := (card_icoFinset S').trans hcard'
    have hf_eq := Finset.orderEmbOfFin_unique hcard_eq hf_mem hf_mono
    let e := (finCongr hcard').symm
    have hsorted : ∀ i : Fin S.card, sortedFinsetPt S' (e i) = f i := fun i ↦ by
      rw [sortedFinsetPt_eq_orderEmb]
      have hcongr : (icoFinset S').orderEmbOfFin (card_icoFinset S') (e i) =
          (icoFinset S').orderEmbOfFin hcard_eq i := by simp [Finset.orderEmbOfFin_apply, e]
      rw [hcongr, ← hf_eq]
    have hgap_eq : ∀ i : Fin S.card,
        finsetCircleGap S' (e i) =
          finsetCircleGap S ⟨(i.val + k) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
      intro i
      let j : Fin S.card := ⟨(i.val + k) % S.card, Nat.mod_lt _ hpos⟩
      change finsetCircleGap S' (e i) = finsetCircleGap S j
      by_cases hi1 : i.val + 1 < S.card
      · have hi1' : (e i).val + 1 < S'.card := by simpa [e, hcard'] using hi1
        have hsucc : (⟨(e i).val + 1, hi1'⟩ : Fin S'.card) = e ⟨i.val + 1, hi1⟩ := by ext; rfl
        rw [finsetCircleGap_of_succ_lt hi1', hsucc, hsorted, hsorted]
        by_cases hwrap : i.val + k + 1 = S.card
        · have hik : i.val + k < S.card := by omega
          have hik1 : ¬ (i.val + 1) + k < S.card := by omega
          have hj_val : j.val = S.card - 1 := by
            change (i.val + k) % S.card = S.card - 1; rw [Nat.mod_eq_of_lt hik]; omega
          have hj_not : ¬ j.val + 1 < S.card := by omega
          have hnext : (⟨(i.val + 1 + k) % S.card, Nat.mod_lt _ hpos⟩ : Fin S.card) =
              ⟨0, Nat.zero_lt_of_lt j.isLt⟩ := by
            ext; dsimp; rw [show i.val + 1 + k = S.card by omega, Nat.mod_self]
          rw [finsetCircleGap_of_not_succ_lt hj_not]
          simp only [f, hik, hik1, ↓reduceIte]
          change (s ⟨(i.val + 1 + k) % S.card, Nat.mod_lt _ hpos⟩ - d + 1) - (s j - d) =
            1 + s ⟨0, Nat.zero_lt_of_lt j.isLt⟩ - s j
          rw [hnext]; ring
        · by_cases hik1 : (i.val + 1) + k < S.card
          · have hik : i.val + k < S.card := by omega
            have hj_val : j.val = i.val + k := Nat.mod_eq_of_lt hik
            have hj1 : j.val + 1 < S.card := by omega
            have hnext : (⟨(i.val + 1 + k) % S.card, Nat.mod_lt _ hpos⟩ : Fin S.card) =
                ⟨j.val + 1, hj1⟩ := by ext; dsimp; rw [Nat.mod_eq_of_lt hik1, hj_val]; omega
            rw [finsetCircleGap_of_succ_lt hj1]; simp only [f, hik, hik1, ↓reduceIte]
            change (s ⟨(i.val + 1 + k) % S.card, Nat.mod_lt _ hpos⟩ - d) - (s j - d) =
              s ⟨j.val + 1, hj1⟩ - s j
            rw [hnext]; ring
          · have hik : ¬ i.val + k < S.card := by omega
            have hj_val : j.val = i.val + k - S.card :=
              mod_eq_sub_of_ge_of_lt_two (by omega) (by omega)
            have hj1 : j.val + 1 < S.card := by omega
            have hnext : (⟨(i.val + 1 + k) % S.card, Nat.mod_lt _ hpos⟩ : Fin S.card) =
                ⟨j.val + 1, hj1⟩ := by
              ext; dsimp; rw [mod_eq_sub_of_ge_of_lt_two (by omega) (by omega)]; omega
            rw [finsetCircleGap_of_succ_lt hj1]; simp only [f, hik, hik1, ↓reduceIte]
            change (s ⟨(i.val + 1 + k) % S.card, Nat.mod_lt _ hpos⟩ - d + 1) - (s j - d + 1) =
              s ⟨j.val + 1, hj1⟩ - s j
            rw [hnext]; ring
      · have hi1' : ¬ (e i).val + 1 < S'.card := by simpa [e, hcard'] using hi1
        have hzero : (⟨0, Nat.zero_lt_of_lt (e i).isLt⟩ : Fin S'.card) = e ⟨0, hpos⟩ := by ext; rfl
        rw [finsetCircleGap_of_not_succ_lt hi1', hzero, hsorted, hsorted]
        rcases eq_or_ne k 0 with hk0 | hk0
        · have h0k : (0 : ℕ) + k < S.card := by omega
          have hik : i.val + k < S.card := by omega
          have hj_not : ¬ j.val + 1 < S.card := by
            have : j.val = i.val := by
              change (i.val + k) % S.card = i.val
              rw [hk0, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
            omega
          have hnext : (⟨((0 : ℕ) + k) % S.card, Nat.mod_lt _ hpos⟩ : Fin S.card) =
              ⟨0, Nat.zero_lt_of_lt j.isLt⟩ := by ext; simp [hk0]
          rw [finsetCircleGap_of_not_succ_lt hj_not]; simp only [f, h0k, hik, ↓reduceIte]
          change 1 + (s ⟨((0 : ℕ) + k) % S.card, Nat.mod_lt _ hpos⟩ - d) - (s j - d) =
            1 + s ⟨0, Nat.zero_lt_of_lt j.isLt⟩ - s j
          rw [hnext]; ring
        · rcases eq_or_lt_of_le hk_le with hkS | hk_lt
          · have h0k : ¬ (0 : ℕ) + k < S.card := by omega
            have hik : ¬ i.val + k < S.card := by omega
            have hj_not : ¬ j.val + 1 < S.card := by
              have : j.val = i.val := by
                change (i.val + k) % S.card = i.val
                rw [hkS, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              omega
            have hnext : (⟨((0 : ℕ) + k) % S.card, Nat.mod_lt _ hpos⟩ : Fin S.card) =
                ⟨0, Nat.zero_lt_of_lt j.isLt⟩ := by ext; simp [hkS]
            rw [finsetCircleGap_of_not_succ_lt hj_not]; simp only [f, h0k, hik, ↓reduceIte]
            change 1 + (s ⟨((0 : ℕ) + k) % S.card, Nat.mod_lt _ hpos⟩ - d + 1) -
                (s j - d + 1) = 1 + s ⟨0, Nat.zero_lt_of_lt j.isLt⟩ - s j
            rw [hnext]; ring
          · have h0k : (0 : ℕ) + k < S.card := by omega
            have hik : ¬ i.val + k < S.card := by omega
            have hj_val : j.val = k - 1 := by
              change (i.val + k) % S.card = k - 1
              rw [mod_eq_sub_of_ge_of_lt_two (by omega) (by omega)]; omega
            have hj1 : j.val + 1 < S.card := by omega
            have hnext : (⟨((0 : ℕ) + k) % S.card, Nat.mod_lt _ hpos⟩ : Fin S.card) =
                ⟨j.val + 1, hj1⟩ := by ext; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt hk_lt]; omega
            rw [finsetCircleGap_of_succ_lt hj1]; simp only [f, h0k, hik, ↓reduceIte]
            change 1 + (s ⟨((0 : ℕ) + k) % S.card, Nat.mod_lt _ hpos⟩ - d) - (s j - d + 1) =
              s ⟨j.val + 1, hj1⟩ - s j
            rw [hnext]; ring
    exact hgap_eq
  · exact ⟨0, fun i ↦ (hS (Finset.card_pos.mp (Nat.zero_lt_of_lt i.isLt))).elim⟩

private theorem finsetCircleGap_congr {S₁ S₂ : Finset UnitAddCircle} (h : S₁ = S₂)
    (i : Fin S₁.card) :
    finsetCircleGap S₁ i = finsetCircleGap S₂ (finCongr (congrArg Finset.card h) i) := by
  subst h; rfl

private theorem range_finsetBlockSum_image_sub (S : Finset UnitAddCircle)
    (c : UnitAddCircle) (r : ℕ) :
    Set.range (finsetBlockSum (S.image (fun p ↦ p - c)) r) = Set.range (finsetBlockSum S r) := by
  let S' := S.image (fun p ↦ p - c)
  have hcard' : S'.card = S.card := Finset.card_image_of_injective S sub_left_injective
  by_cases hS : S.Nonempty
  · have hpos : 0 < S.card := Finset.card_pos.mpr hS
    obtain ⟨k, hk⟩ := exists_shift_finsetCircleGap_image_sub S c
    let e := (finCongr hcard').symm
    have hblock : ∀ i : Fin S.card,
        finsetBlockSum S' r (e i) = finsetBlockSum S r (cyclicShiftEquiv hpos k i) := fun i ↦ by
      rw [finsetBlockSum_def, finsetBlockSum_def]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have he_mod : (⟨((e i).val + m) % S'.card, Nat.mod_lt _ (Nat.zero_lt_of_lt (e i).isLt)⟩ :
          Fin S'.card) = e ⟨(i.val + m) % S.card, Nat.mod_lt _ hpos⟩ := by
        ext; dsimp [e]; rw [hcard']
      rw [he_mod, hk]; congr 1; ext; dsimp [cyclicShiftEquiv]
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      have hcomm : i.val + m + k = i.val + k + m := by omega
      rw [hcomm]
    ext y; simp only [Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ let ⟨i, hi⟩ := e.surjective j; ⟨_, (hblock i).symm.trans (hi ▸ hj)⟩,
           fun ⟨j, hj⟩ ↦ let ⟨i, hi⟩ := (cyclicShiftEquiv hpos k).surjective j
             ⟨e i, (hblock i).trans (hi ▸ hj)⟩⟩
  · have hcard0 : S.card = 0 := Finset.not_nonempty_iff_eq_empty.mp hS ▸ Finset.card_empty
    have hcard0' : S'.card = 0 := hcard'.trans hcard0
    ext y; simp only [Set.mem_range]
    exact ⟨fun ⟨i, _⟩ ↦ (Nat.not_lt_zero i.val (hcard0' ▸ i.isLt)).elim,
           fun ⟨i, _⟩ ↦ (Nat.not_lt_zero i.val (hcard0 ▸ i.isLt)).elim⟩

private theorem prefixFinset_sub_const (x : ℕ → UnitAddCircle) (c : UnitAddCircle) (n : ℕ) :
    prefixFinset (fun m ↦ x m - c) n = (prefixFinset x n).image (fun p ↦ p - c) := by
  rw [prefixFinset, prefixFinset, Finset.image_image]; rfl

private theorem prefixFinset_add_const (x : ℕ → UnitAddCircle) (c : UnitAddCircle) (n : ℕ) :
    prefixFinset (fun m ↦ x m + c) n = (prefixFinset x n).image (fun p ↦ p - (-c)) := by
  rw [prefixFinset, prefixFinset, Finset.image_image]
  congr 1; funext m; exact (sub_neg_eq_add (x m) c).symm

/-- Translating an injective sequence by `-c` cyclically shifts `circleGap`. -/
theorem exists_shift_circleGap_sub_const {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (c : UnitAddCircle) (n : ℕ) :
    ∃ k : ℕ, ∀ i : Fin n,
      circleGap (fun m ↦ x m - c) (fun _ _ h ↦ hx (sub_left_injective h)) n i =
        circleGap x hx n ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  obtain ⟨k, hk⟩ := exists_shift_finsetCircleGap_image_sub (prefixFinset x n) c
  refine ⟨k, fun i ↦ ?_⟩
  have hx' : Function.Injective (fun m ↦ x m - c) := fun _ _ h ↦ hx (sub_left_injective h)
  let i' : Fin (prefixFinset x n).card := (finCongr (card_prefixFinset hx n)).symm i
  have hpref := prefixFinset_sub_const x c n
  rw [circleGap_def (fun m ↦ x m - c) hx' n i]
  refine (finsetCircleGap_congr hpref ((finCongr (card_prefixFinset hx' n)).symm i)).trans ?_
  have hidx : finCongr (congrArg Finset.card hpref) ((finCongr (card_prefixFinset hx' n)).symm i) =
      (finCongr (Finset.card_image_of_injective (prefixFinset x n) sub_left_injective)).symm i' :=
    by ext; rfl
  rw [hidx, hk i', circleGap_def]; congr 1; ext; simp [i', card_prefixFinset hx n]

private theorem circleGap_congr {x₁ x₂ : ℕ → UnitAddCircle} (h : x₁ = x₂)
    (hx₁ : Function.Injective x₁) (hx₂ : Function.Injective x₂) (n : ℕ) (i : Fin n) :
    circleGap x₁ hx₁ n i = circleGap x₂ hx₂ n i := by subst h; rfl

/-- Translating an injective sequence by `+c` cyclically shifts `circleGap`. -/
theorem exists_shift_circleGap_add_const {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (c : UnitAddCircle) (n : ℕ) :
    ∃ k : ℕ, ∀ i : Fin n,
      circleGap (fun m ↦ x m + c) (fun _ _ h ↦ hx (add_left_injective c h)) n i =
        circleGap x hx n ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  have hfun : (fun m ↦ x m + c) = (fun m ↦ x m - (-c)) := funext fun m ↦ (sub_neg_eq_add _ _).symm
  obtain ⟨k, hk⟩ := exists_shift_circleGap_sub_const hx (-c) n
  exact ⟨k, fun i ↦ (circleGap_congr hfun _ _ n i).trans (hk i)⟩

/-- Translating a sequence by `-c` preserves `maxBlockSum`. -/
@[simp]
theorem maxBlockSum_sub_const (x : ℕ → UnitAddCircle) (c : UnitAddCircle) (r n : ℕ) :
    maxBlockSum (fun m ↦ x m - c) r n = maxBlockSum x r n := by
  rw [maxBlockSum_def, maxBlockSum_def, prefixFinset_sub_const, range_finsetBlockSum_image_sub]

/-- Translating a sequence by `+c` preserves `maxBlockSum`. -/
@[simp]
theorem maxBlockSum_add_const (x : ℕ → UnitAddCircle) (c : UnitAddCircle) (r n : ℕ) :
    maxBlockSum (fun m ↦ x m + c) r n = maxBlockSum x r n := by
  rw [maxBlockSum_def, maxBlockSum_def, prefixFinset_add_const, range_finsetBlockSum_image_sub]

/-- Translating a sequence by `-c` preserves `minBlockSum`. -/
@[simp]
theorem minBlockSum_sub_const (x : ℕ → UnitAddCircle) (c : UnitAddCircle) (r n : ℕ) :
    minBlockSum (fun m ↦ x m - c) r n = minBlockSum x r n := by
  rw [minBlockSum_def, minBlockSum_def, prefixFinset_sub_const, range_finsetBlockSum_image_sub]

/-- Translating a sequence by `+c` preserves `minBlockSum`. -/
@[simp]
theorem minBlockSum_add_const (x : ℕ → UnitAddCircle) (c : UnitAddCircle) (r n : ℕ) :
    minBlockSum (fun m ↦ x m + c) r n = minBlockSum x r n := by
  rw [minBlockSum_def, minBlockSum_def, prefixFinset_add_const, range_finsetBlockSum_image_sub]

/-- Translating a sequence by `-c` preserves `blockRatio`. -/
@[simp]
theorem blockRatio_sub_const (x : ℕ → UnitAddCircle) (c : UnitAddCircle) (r n : ℕ) :
    blockRatio (fun m ↦ x m - c) r n = blockRatio x r n := by
  rw [blockRatio_def, blockRatio_def, maxBlockSum_sub_const, minBlockSum_sub_const]

/-- Translating a sequence by `+c` preserves `blockRatio`. -/
@[simp]
theorem blockRatio_add_const (x : ℕ → UnitAddCircle) (c : UnitAddCircle) (r n : ℕ) :
    blockRatio (fun m ↦ x m + c) r n = blockRatio x r n := by
  rw [blockRatio_def, blockRatio_def, maxBlockSum_add_const, minBlockSum_add_const]

end Papers.arxiv_2605_30959
