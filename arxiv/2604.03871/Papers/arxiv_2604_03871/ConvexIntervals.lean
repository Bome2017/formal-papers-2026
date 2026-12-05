module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianwei Li, Daniel Ovalle, Barnabas Poczos,
   Carl Laird, Ignacio Grossmann, Javier Pena, "Efficient Convexification of Kolmogorov-Arnold
   Networks with Polynomial Functional Forms Via a Continuous Graham Scan Approach",
   arXiv:2604.03871, https://arxiv.org/abs/2604.03871. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03871.Basic
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convex Intervals of a Univariate Polynomial

Formalizes Section 3.1 of `arXiv:2604.03871`:
- `ClosedInterval` representing compact bounded real intervals `[lo, hi]`.
- `rootsInOpen` extracting the ascending real roots of `p''` in `(xL, xU)`.
- `computeConvexIntervals` and `convexIntervals`
  partitioning `[xL, xU]` into maximal closed subintervals on which `p'' ≥ 0`.
- Decomposition identity `convexIntervals_union_eq`, convexity on each
  interval (`convexOn_of_mem_convexIntervals`), concavity on each gap between adjacent convex
  intervals (`concaveOn_gap_convexIntervals`), and operation bound.
-/

public section

namespace Papers.arxiv_2604_03871

open Set Filter Topology Polynomial

/-! ### 1. Closed Bounded Real Intervals -/

/-- A closed bounded real interval `[lo, hi]`. -/
@[ext]
structure ClosedInterval where
  /-- Lower endpoint of the closed interval. -/
  lo : ℝ
  /-- Upper endpoint of the closed interval. -/
  hi : ℝ
  /-- Proof that `lo ≤ hi`. -/
  le : lo ≤ hi

/-- Underlying subset `Set.Icc I.lo I.hi` of a `ClosedInterval`. -/
@[expose] def ClosedInterval.toSet (I : ClosedInterval) : Set ℝ :=
  Set.Icc I.lo I.hi

theorem ClosedInterval.toSet_def (I : ClosedInterval) :
    I.toSet = Set.Icc I.lo I.hi := rfl

@[simp, grind =]
theorem ClosedInterval.mem_toSet_iff (I : ClosedInterval) (x : ℝ) :
    x ∈ I.toSet ↔ I.lo ≤ x ∧ x ≤ I.hi := Iff.rfl

theorem ClosedInterval.nonempty (I : ClosedInterval) : I.toSet.Nonempty :=
  ⟨I.lo, le_rfl, I.le⟩

theorem ClosedInterval.lo_mem (I : ClosedInterval) : I.lo ∈ I.toSet :=
  ⟨le_rfl, I.le⟩

theorem ClosedInterval.hi_mem (I : ClosedInterval) : I.hi ∈ I.toSet :=
  ⟨I.le, le_rfl⟩

theorem ClosedInterval.isCompact (I : ClosedInterval) : IsCompact I.toSet :=
  isCompact_Icc

theorem ClosedInterval.convex (I : ClosedInterval) : Convex ℝ I.toSet :=
  convex_Icc I.lo I.hi

theorem ClosedInterval.continuousOn_poly (I : ClosedInterval) (p : Polynomial ℝ) :
    ContinuousOn (fun x ↦ p.eval x) I.toSet :=
  p.continuous.continuousOn

/-! ### 2. Open-Interval Roots of the Second Derivative -/

/-- Sorted list of distinct real roots of `p''` in `(xL, xU)`, or `[]` when `p'' = 0`. -/
noncomputable def rootsInOpen (p : Polynomial ℝ) (xL xU : ℝ) : List ℝ :=
  let p2 := Polynomial.derivative (Polynomial.derivative p)
  if p2 = 0 then []
  else (p2.roots.toFinset.filter (fun r ↦ xL < r ∧ r < xU)).sort (· ≤ ·)

theorem rootsInOpen_pairwise_lt (p : Polynomial ℝ) (xL xU : ℝ) :
    (rootsInOpen p xL xU).Pairwise (· < ·) := by
  dsimp only [rootsInOpen]
  split_ifs with hp2
  · exact List.Pairwise.nil
  · set s := (Polynomial.derivative (Polynomial.derivative p)).roots.toFinset.filter
      (fun r ↦ xL < r ∧ r < xU)
    have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
    have hnd : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup s (· ≤ ·)
    exact (hle.and hnd).imp fun {a b} ⟨hab, hne⟩ ↦ lt_of_le_of_ne hab hne

theorem mem_rootsInOpen_iff {p : Polynomial ℝ}
    (hp2 : Polynomial.derivative (Polynomial.derivative p) ≠ 0) (xL xU r : ℝ) :
    r ∈ rootsInOpen p xL xU ↔
      xL < r ∧ r < xU ∧ (Polynomial.derivative (Polynomial.derivative p)).eval r = 0 := by
  simp only [rootsInOpen, hp2, ↓reduceIte, Finset.mem_sort, Finset.mem_filter,
    Multiset.mem_toFinset, Polynomial.mem_roots hp2, Polynomial.IsRoot.def]
  tauto

theorem rootsInOpen_length_le_deriv2 (p : Polynomial ℝ) (xL xU : ℝ) :
    (rootsInOpen p xL xU).length ≤ (Polynomial.derivative (Polynomial.derivative p)).natDegree := by
  dsimp only [rootsInOpen]
  split_ifs with hp2
  · simp
  · set p2 := Polynomial.derivative (Polynomial.derivative p)
    set s := p2.roots.toFinset.filter (fun r ↦ xL < r ∧ r < xU)
    have h1 : (s.sort (· ≤ ·)).length = s.card := Finset.length_sort _
    have h2 : s.card ≤ p2.roots.toFinset.card := Finset.card_filter_le _ _
    have h3 : p2.roots.toFinset.card ≤ Multiset.card p2.roots := Multiset.toFinset_card_le _
    have h4 : Multiset.card p2.roots ≤ p2.natDegree := Polynomial.card_roots' _
    omega

theorem rootsInOpen_length_le (p : Polynomial ℝ) (xL xU : ℝ) :
    (rootsInOpen p xL xU).length ≤ p.natDegree - 2 := by
  have h1 := rootsInOpen_length_le_deriv2 p xL xU
  have h2 := Polynomial.natDegree_derivative_le (Polynomial.derivative p)
  have h3 := Polynomial.natDegree_derivative_le p
  omega

/-! ### 3. Convex Interval Computation (`\label{alg:ci}` and `\label{def:ci}`) -/

/-- Output of Algorithm `\label{alg:ci}` (`computeConvexIntervals`): the maximal convex closed
subintervals together with the number of midpoint evaluations of `p''` performed. -/
structure ConvexIntervalResult where
  /-- Maximal closed subintervals on which `p` is convex. -/
  intervals : List ClosedInterval
  /-- Number of midpoint evaluations `p''((r_j + r_{j+1}) / 2)` performed. -/
  evalCount : ℕ

private noncomputable def scanPartition (p2 : Polynomial ℝ) :
    (curLo curHi : ℝ) → curLo ≤ curHi → (rest : List ℝ) → (curHi :: rest).Pairwise (· < ·) →
      List ClosedInterval → ℕ → ConvexIntervalResult
  | curLo, curHi, hle, [], _, acc, evalCount =>
      ⟨(⟨curLo, curHi, hle⟩ :: acc).reverse, evalCount⟩
  | curLo, curHi, hle, rNext :: tl, hrest, acc, evalCount =>
      have hlt : curHi < rNext :=
        (List.pairwise_cons.mp hrest).1 rNext (List.mem_cons_self ..)
      have hrest' : (rNext :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hrest).2
      if p2.eval ((curHi + rNext) / 2) < 0 then
        scanPartition p2 rNext rNext le_rfl tl hrest' (⟨curLo, curHi, hle⟩ :: acc) (evalCount + 1)
      else
        scanPartition p2 curLo rNext (hle.trans hlt.le) tl hrest' acc (evalCount + 1)

private theorem partition_pairwise_lt (p : Polynomial ℝ) {xL xU : ℝ} (hlt : xL < xU) :
    (xL :: (rootsInOpen p xL xU ++ [xU])).Pairwise (· < ·) := by
  have hrs := rootsInOpen_pairwise_lt p xL xU
  by_cases hp2 : Polynomial.derivative (Polynomial.derivative p) = 0
  · have hnil : rootsInOpen p xL xU = [] := by simp [rootsInOpen, hp2]
    rw [hnil]
    simp [hlt]
  · have hmem : ∀ r ∈ rootsInOpen p xL xU, xL < r ∧ r < xU := fun r hr ↦
      ⟨((mem_rootsInOpen_iff hp2 xL xU r).mp hr).1, ((mem_rootsInOpen_iff hp2 xL xU r).mp hr).2.1⟩
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact (hmem r hr).1
      · exact hlt
    · rw [List.pairwise_append]
      refine ⟨hrs, List.pairwise_singleton _ _, ?_⟩
      intro r hr y hy
      rw [List.mem_singleton] at hy
      subst hy
      exact (hmem r hr).2

/-- Algorithm `\label{alg:ci}`: computes the convex intervals of `p` on `[xL, xU]` together with
the exact count of midpoint evaluations of `p''`. -/
noncomputable def computeConvexIntervals (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    ConvexIntervalResult :=
  if hlt : xL < xU then
    scanPartition (Polynomial.derivative (Polynomial.derivative p)) xL xL le_rfl
      (rootsInOpen p xL xU ++ [xU]) (partition_pairwise_lt p hlt) [] 0
  else
    ⟨[⟨xL, xU, h⟩], 0⟩

/-- Definition `\label{def:ci}`: the ordered list `CI_{[xL, xU]}(p)` of maximal closed
subintervals of `[xL, xU]` on which `p` is convex. -/
@[expose] noncomputable def convexIntervals (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    List ClosedInterval :=
  (computeConvexIntervals p xL xU h).intervals

theorem computeConvexIntervals_intervals_eq (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    (computeConvexIntervals p xL xU h).intervals = convexIntervals p xL xU h := rfl

/-! ### 4. Structural Invariants, Decomposition Identity, and Bounds -/

private def AccValid (acc : List ClosedInterval) (bound : ℝ) : Prop :=
  acc.reverse.Pairwise (fun I₁ I₂ ↦ I₁.hi < I₂.lo) ∧ ∀ I ∈ acc, I.hi < bound

private def AccHeadLo (acc : List ClosedInterval) (curLo xL : ℝ) : Prop :=
  match acc.reverse with
  | [] => curLo = xL
  | I₀ :: _ => I₀.lo = xL

private def lastPt (curHi : ℝ) (rest : List ℝ) : ℝ :=
  (curHi :: rest).getLast (List.cons_ne_nil _ _)

private theorem lastPt_cons (curHi rNext : ℝ) (tl : List ℝ) :
    lastPt curHi (rNext :: tl) = lastPt rNext tl := rfl

private theorem curHi_le_lastPt :
    ∀ (curHi : ℝ) (rest : List ℝ), (curHi :: rest).Pairwise (· < ·) → curHi ≤ lastPt curHi rest
  | _, [], _ => le_rfl
  | curHi, rNext :: tl, hrest => by
      have hlt : curHi < rNext := (List.pairwise_cons.mp hrest).1 rNext (List.mem_cons_self ..)
      have hrest' : (rNext :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hrest).2
      rw [lastPt_cons]
      exact hlt.le.trans (curHi_le_lastPt rNext tl hrest')

private theorem scanPartition_structure (p2 : Polynomial ℝ) :
    ∀ (curLo curHi : ℝ) (hle : curLo ≤ curHi) (rest : List ℝ)
      (hrest : (curHi :: rest).Pairwise (· < ·)) (acc : List ClosedInterval) (evalCount : ℕ)
      {xL : ℝ}, AccValid acc curLo → AccHeadLo acc curLo xL →
      let res := scanPartition p2 curLo curHi hle rest hrest acc evalCount
      res.intervals ≠ [] ∧
      (∀ hne : res.intervals ≠ [], (res.intervals.head hne).lo = xL) ∧
      (∀ hne : res.intervals ≠ [], (res.intervals.getLast hne).hi = lastPt curHi rest) ∧
      res.intervals.Pairwise (fun I₁ I₂ ↦ I₁.hi < I₂.lo) ∧
      res.evalCount = evalCount + rest.length ∧
      res.intervals.length ≤ acc.length + 1 + rest.length
  | curLo, curHi, hle, [], hrest, acc, evalCount, xL, hacc, hhead => by
      dsimp only [scanPartition, lastPt]
      have hne : (⟨curLo, curHi, hle⟩ :: acc).reverse ≠ [] := by simp
      refine ⟨hne, ?_, ?_, ?_, by simp, by simp⟩
      · intro _
        cases hrev : acc.reverse with
        | nil =>
            dsimp [AccHeadLo] at hhead
            rw [hrev] at hhead
            simp [List.reverse_cons, hrev, hhead]
        | cons I₀ tl =>
            dsimp [AccHeadLo] at hhead
            rw [hrev] at hhead
            simp [List.reverse_cons, hrev, hhead]
      · intro _
        simp [List.reverse_cons]
      · rw [List.reverse_cons, List.pairwise_append]
        refine ⟨hacc.1, List.pairwise_singleton _ _, fun I hI J hJ ↦ ?_⟩
        rw [List.mem_singleton] at hJ
        subst hJ
        exact hacc.2 I (List.mem_reverse.mp hI)
  | curLo, curHi, hle, rNext :: tl, hrest, acc, evalCount, xL, hacc, hhead => by
      have hlt : curHi < rNext := (List.pairwise_cons.mp hrest).1 rNext (List.mem_cons_self ..)
      have hrest' : (rNext :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hrest).2
      dsimp only [scanPartition]
      split_ifs with hneg
      · have hacc' : AccValid (⟨curLo, curHi, hle⟩ :: acc) rNext := by
          refine ⟨?_, ?_⟩
          · rw [List.reverse_cons, List.pairwise_append]
            refine ⟨hacc.1, List.pairwise_singleton _ _, fun I hI J hJ ↦ ?_⟩
            rw [List.mem_singleton] at hJ
            subst hJ
            exact hacc.2 I (List.mem_reverse.mp hI)
          · intro I hI
            simp only [List.mem_cons] at hI
            rcases hI with rfl | hI
            · exact hlt
            · exact (hacc.2 I hI).trans (hle.trans_lt hlt)
        have hhead' : AccHeadLo (⟨curLo, curHi, hle⟩ :: acc) rNext xL := by
          dsimp [AccHeadLo] at hhead ⊢
          rw [List.reverse_cons]
          cases hrev : acc.reverse with
          | nil =>
              rw [hrev] at hhead
              simp [hhead]
          | cons I₀ restAcc =>
              rw [hrev] at hhead
              simp [hhead]
        obtain ⟨hne, hhd, hlast, hpw, heval, hlen⟩ :=
          scanPartition_structure p2 rNext rNext le_rfl tl hrest'
            (⟨curLo, curHi, hle⟩ :: acc) (evalCount + 1) hacc' hhead'
        rw [lastPt_cons]
        refine ⟨hne, hhd, hlast, hpw, by simp [heval]; omega, ?_⟩
        simp only [List.length_cons] at hlen ⊢
        omega
      · obtain ⟨hne, hhd, hlast, hpw, heval, hlen⟩ :=
          scanPartition_structure p2 curLo rNext (hle.trans hlt.le) tl hrest'
            acc (evalCount + 1) hacc hhead
        rw [lastPt_cons]
        refine ⟨hne, hhd, hlast, hpw, by simp [heval]; omega, ?_⟩
        simp only [List.length_cons] at hlen ⊢
        omega

private theorem scanPartition_zero_length :
    ∀ (curLo curHi : ℝ) (hle : curLo ≤ curHi) (rest : List ℝ)
      (hrest : (curHi :: rest).Pairwise (· < ·)) (acc : List ClosedInterval) (evalCount : ℕ),
      (scanPartition 0 curLo curHi hle rest hrest acc evalCount).intervals.length = acc.length + 1
  | _, _, _, [], _, acc, _ => by
      simp [scanPartition]
  | curLo, curHi, hle, rNext :: tl, hrest, acc, evalCount => by
      have hlt : curHi < rNext := (List.pairwise_cons.mp hrest).1 rNext (List.mem_cons_self ..)
      have hrest' : (rNext :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hrest).2
      dsimp only [scanPartition]
      simp only [Polynomial.eval_zero, lt_irrefl, ↓reduceIte]
      exact scanPartition_zero_length curLo rNext (hle.trans hlt.le) tl hrest' acc (evalCount + 1)

private noncomputable def concaveSubintervals (p2 : Polynomial ℝ) :
    (curHi : ℝ) → (rest : List ℝ) → Set ℝ
  | _, [] => ∅
  | curHi, rNext :: tl =>
      (if p2.eval ((curHi + rNext) / 2) < 0 then Set.Ioo curHi rNext else ∅) ∪
        concaveSubintervals p2 rNext tl

private theorem concaveSubintervals_subset_Ioo (p2 : Polynomial ℝ) :
    ∀ (curHi : ℝ) (rest : List ℝ), (curHi :: rest).Pairwise (· < ·) →
      concaveSubintervals p2 curHi rest ⊆ Set.Ioo curHi (lastPt curHi rest)
  | _, [], _ => Set.empty_subset _
  | curHi, rNext :: tl, hrest => by
      have hlt : curHi < rNext := (List.pairwise_cons.mp hrest).1 rNext (List.mem_cons_self ..)
      have hrest' : (rNext :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hrest).2
      have hlast : rNext ≤ lastPt rNext tl := curHi_le_lastPt rNext tl hrest'
      rw [lastPt_cons]
      dsimp only [concaveSubintervals]
      refine Set.union_subset ?_ ?_
      · split_ifs
        · intro x hx
          exact ⟨hx.1, hx.2.trans_le hlast⟩
        · exact Set.empty_subset _
      · intro x hx
        have hx' := concaveSubintervals_subset_Ioo p2 rNext tl hrest' hx
        exact ⟨hlt.trans hx'.1, hx'.2⟩

private theorem biUnion_cons_toSet (I : ClosedInterval) (acc : List ClosedInterval) :
    (⋃ J ∈ (I :: acc), J.toSet) = I.toSet ∪ ⋃ J ∈ acc, J.toSet := by
  ext x
  simp

private theorem biUnion_reverse_toSet (acc : List ClosedInterval) :
    (⋃ J ∈ acc.reverse, J.toSet) = ⋃ J ∈ acc, J.toSet := by
  ext x
  simp

private theorem scanPartition_union (p2 : Polynomial ℝ) :
    ∀ (curLo curHi : ℝ) (hle : curLo ≤ curHi) (rest : List ℝ)
      (hrest : (curHi :: rest).Pairwise (· < ·)) (acc : List ClosedInterval) (evalCount : ℕ),
      (∀ I ∈ acc, I.hi < curLo) →
      (⋃ I ∈ (scanPartition p2 curLo curHi hle rest hrest acc evalCount).intervals, I.toSet) =
        (⋃ I ∈ acc, I.toSet) ∪
          (Set.Icc curLo (lastPt curHi rest) \ concaveSubintervals p2 curHi rest)
  | curLo, curHi, hle, [], hrest, acc, evalCount, _ => by
      dsimp only [scanPartition, concaveSubintervals, lastPt]
      rw [Set.sdiff_empty, biUnion_reverse_toSet, biUnion_cons_toSet, Set.union_comm]
      simp [ClosedInterval.toSet]
  | curLo, curHi, hle, rNext :: tl, hrest, acc, evalCount, hacc => by
      have hlt : curHi < rNext := (List.pairwise_cons.mp hrest).1 rNext (List.mem_cons_self ..)
      have hrest' : (rNext :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hrest).2
      have hlast : rNext ≤ lastPt rNext tl := curHi_le_lastPt rNext tl hrest'
      rw [lastPt_cons]
      dsimp only [scanPartition, concaveSubintervals]
      split_ifs with hneg
      · have hacc' : ∀ I ∈ (⟨curLo, curHi, hle⟩ :: acc), I.hi < rNext := by
          intro I hI
          simp only [List.mem_cons] at hI
          rcases hI with rfl | hI
          · exact hlt
          · exact (hacc I hI).trans (hle.trans_lt hlt)
        rw [scanPartition_union p2 rNext rNext le_rfl tl hrest'
          (⟨curLo, curHi, hle⟩ :: acc) (evalCount + 1) hacc',
          biUnion_cons_toSet, ClosedInterval.toSet_def]
        have hCsub : concaveSubintervals p2 rNext tl ⊆ Set.Ioo rNext (lastPt rNext tl) :=
          concaveSubintervals_subset_Ioo p2 rNext tl hrest'
        ext x
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo]
        constructor
        · rintro ((hx1 | hxAcc) | ⟨⟨hrx, hxM⟩, hnotC⟩)
          · right
            refine ⟨⟨hx1.1, hx1.2.trans (hlt.le.trans hlast)⟩, ?_⟩
            rintro (hxMid | hxC)
            · linarith [hx1.2, hxMid.1]
            · have := hCsub hxC
              linarith [hx1.2, this.1]
          · exact Or.inl hxAcc
          · right
            refine ⟨⟨hle.trans (hlt.le.trans hrx), hxM⟩, ?_⟩
            rintro (hxMid | hxC)
            · linarith [hrx, hxMid.2]
            · exact hnotC hxC
        · rintro (hxAcc | ⟨⟨hlo, hxM⟩, hnotMidC⟩)
          · exact Or.inl (Or.inr hxAcc)
          · by_cases hxhi : x ≤ curHi
            · exact Or.inl (Or.inl ⟨hlo, hxhi⟩)
            · push Not at hxhi
              have hrx : rNext ≤ x := by
                by_contra hlt'
                push Not at hlt'
                exact hnotMidC (Or.inl ⟨hxhi, hlt'⟩)
              exact Or.inr ⟨⟨hrx, hxM⟩, fun hxC ↦ hnotMidC (Or.inr hxC)⟩
      · rw [scanPartition_union p2 curLo rNext (hle.trans hlt.le) tl hrest'
          acc (evalCount + 1) hacc]
        simp only [Set.empty_union]

private theorem poly_eval_neg_iff_midpoint {p2 : Polynomial ℝ} {a b x : ℝ}
    (hx : x ∈ Set.Ioo a b) (hno : ∀ r ∈ Set.Ioo a b, p2.eval r ≠ 0) :
    p2.eval x < 0 ↔ p2.eval ((a + b) / 2) < 0 := by
  have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have haux : ∀ {u v : ℝ}, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b →
      p2.eval u < 0 → p2.eval v < 0 := by
    intro u v hu hv hu_neg
    by_contra hv_nonneg
    push Not at hv_nonneg
    have hv_pos : 0 < p2.eval v := lt_of_le_of_ne hv_nonneg (hno v hv).symm
    rcases le_total u v with huv | hvu
    · have h0 : (0 : ℝ) ∈ Set.Icc (p2.eval u) (p2.eval v) := ⟨hu_neg.le, hv_pos.le⟩
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc huv p2.continuous.continuousOn h0
      exact hno r ⟨hu.1.trans_le hr.1, hr.2.trans_lt hv.2⟩ hr0
    · have h0 : (0 : ℝ) ∈ Set.Icc (p2.eval u) (p2.eval v) := ⟨hu_neg.le, hv_pos.le⟩
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hvu p2.continuous.continuousOn h0
      exact hno r ⟨hv.1.trans_le hr.1, hr.2.trans_lt hu.2⟩ hr0
  exact ⟨haux hx hm, haux hm hx⟩

private theorem concaveSubintervals_eq_setOf_neg (p2 : Polynomial ℝ) :
    ∀ (curHi : ℝ) (rest : List ℝ), (curHi :: rest).Pairwise (· < ·) →
      (∀ r ∈ Set.Ioo curHi (lastPt curHi rest), p2.eval r = 0 → r ∈ rest) →
      (∀ r ∈ rest, r = lastPt curHi rest ∨ p2.eval r = 0) →
      concaveSubintervals p2 curHi rest =
        {x ∈ Set.Ioo curHi (lastPt curHi rest) | p2.eval x < 0}
  | _, [], _, _, _ => by
      dsimp only [concaveSubintervals, lastPt]
      ext x
      simp
  | curHi, rNext :: tl, hrest, hroots_in, hrest_spec => by
      have hlt : curHi < rNext := (List.pairwise_cons.mp hrest).1 rNext (List.mem_cons_self ..)
      have hrest' : (rNext :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hrest).2
      have hlast : rNext ≤ lastPt rNext tl := curHi_le_lastPt rNext tl hrest'
      rw [lastPt_cons]
      dsimp only [concaveSubintervals]
      have hno : ∀ r ∈ Set.Ioo curHi rNext, p2.eval r ≠ 0 := by
        intro r hr hr0
        have hr_in := hroots_in r ⟨hr.1, hr.2.trans_le hlast⟩ hr0
        simp only [List.mem_cons] at hr_in
        rcases hr_in with rfl | hrtl
        · linarith [hr.2]
        · have := (List.pairwise_cons.mp hrest').1 r hrtl
          linarith [hr.2]
      have hroots_tl : ∀ r ∈ Set.Ioo rNext (lastPt rNext tl), p2.eval r = 0 → r ∈ tl := by
        intro r hr hr0
        have hr_in := hroots_in r ⟨hlt.trans hr.1, hr.2⟩ hr0
        simp only [List.mem_cons] at hr_in
        rcases hr_in with rfl | hrtl
        · linarith [hr.1]
        · exact hrtl
      have hspec_tl : ∀ r ∈ tl, r = lastPt rNext tl ∨ p2.eval r = 0 := fun r hr ↦
        hrest_spec r (List.mem_cons_of_mem _ hr)
      rw [concaveSubintervals_eq_setOf_neg p2 rNext tl hrest' hroots_tl hspec_tl]
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro (hx1 | ⟨hx2, hp2⟩)
        · split_ifs at hx1 with hmid
          · refine ⟨⟨hx1.1, hx1.2.trans_le hlast⟩, ?_⟩
            exact (poly_eval_neg_iff_midpoint hx1 hno).mpr hmid
          · simp at hx1
        · exact ⟨⟨hlt.trans hx2.1, hx2.2⟩, hp2⟩
      · rintro ⟨⟨hcx, hxM⟩, hp2⟩
        rcases lt_trichotomy x rNext with hxr | rfl | hrx
        · left
          have hmid : p2.eval ((curHi + rNext) / 2) < 0 :=
            (poly_eval_neg_iff_midpoint ⟨hcx, hxr⟩ hno).mp hp2
          simp [hmid, hcx, hxr]
        · exfalso
          rcases hrest_spec x (List.mem_cons_self ..) with heq | hx0
          · rw [lastPt_cons] at heq
            linarith
          · linarith
        · exact Or.inr ⟨⟨hrx, hxM⟩, hp2⟩

/-! ### 5. Main Theorems on `convexIntervals` and `computeConvexIntervals` -/

theorem convexIntervals_nonempty (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    convexIntervals p xL xU h ≠ [] := by
  dsimp only [convexIntervals, computeConvexIntervals]
  split_ifs with hlt
  · exact (scanPartition_structure (Polynomial.derivative (Polynomial.derivative p))
      xL xL le_rfl (rootsInOpen p xL xU ++ [xU]) (partition_pairwise_lt p hlt) [] 0
      ⟨List.Pairwise.nil, by simp⟩ rfl).1
  · simp

theorem convexIntervals_head_lo (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    ((convexIntervals p xL xU h).head (convexIntervals_nonempty p xL xU h)).lo = xL := by
  dsimp only [convexIntervals, computeConvexIntervals]
  split_ifs with hlt
  · exact (scanPartition_structure (Polynomial.derivative (Polynomial.derivative p))
      xL xL le_rfl (rootsInOpen p xL xU ++ [xU]) (partition_pairwise_lt p hlt) [] 0
      ⟨List.Pairwise.nil, by simp⟩ rfl).2.1 _
  · rfl

theorem convexIntervals_last_hi (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    ((convexIntervals p xL xU h).getLast (convexIntervals_nonempty p xL xU h)).hi = xU := by
  dsimp only [convexIntervals, computeConvexIntervals]
  split_ifs with hlt
  · obtain ⟨hne, _, hlast, _, _, _⟩ := scanPartition_structure
      (Polynomial.derivative (Polynomial.derivative p))
      xL xL le_rfl (rootsInOpen p xL xU ++ [xU]) (partition_pairwise_lt p hlt) [] 0
      ⟨List.Pairwise.nil, by simp⟩ rfl
    rw [hlast hne]
    dsimp only [lastPt]
    simp
  · rfl

theorem convexIntervals_pairwise_lt (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    (convexIntervals p xL xU h).Pairwise (fun I₁ I₂ ↦ I₁.hi < I₂.lo) := by
  dsimp only [convexIntervals, computeConvexIntervals]
  split_ifs with hlt
  · exact (scanPartition_structure (Polynomial.derivative (Polynomial.derivative p))
      xL xL le_rfl (rootsInOpen p xL xU ++ [xU]) (partition_pairwise_lt p hlt) [] 0
      ⟨List.Pairwise.nil, by simp⟩ rfl).2.2.2.1
  · exact List.pairwise_singleton _ _

theorem convexIntervals_subset_Icc (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    ∀ I ∈ convexIntervals p xL xU h, I.toSet ⊆ Set.Icc xL xU := by
  set ls := convexIntervals p xL xU h
  have hne : ls ≠ [] := convexIntervals_nonempty p xL xU h
  have hpw : ls.Pairwise (fun I₁ I₂ ↦ I₁.hi < I₂.lo) := convexIntervals_pairwise_lt p xL xU h
  have hhd : (ls.head hne).lo = xL := convexIntervals_head_lo p xL xU h
  have hlast : (ls.getLast hne).hi = xU := convexIntervals_last_hi p xL xU h
  rw [List.pairwise_iff_getElem] at hpw
  intro I hI x hx
  rw [List.mem_iff_getElem] at hI
  obtain ⟨i, hi, rfl⟩ := hI
  have hlo : xL ≤ ls[i].lo := by
    rw [← hhd, List.head_eq_getElem]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact le_rfl
    · exact (ls[0].le.trans (hpw 0 i (by omega) hi hipos).le)
  have hhi : ls[i].hi ≤ xU := by
    rw [← hlast, List.getLast_eq_getElem]
    rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi) with heq | hilt
    · simp only [heq, Nat.pred_eq_sub_one, le_rfl]
    · exact (hpw i (ls.length - 1) hi (by omega) hilt).le.trans ls[ls.length - 1].le
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private theorem concaveSubintervals_zero :
    ∀ (curHi : ℝ) (rest : List ℝ), concaveSubintervals 0 curHi rest = ∅
  | _, [] => rfl
  | _, rNext :: tl => by
      dsimp only [concaveSubintervals]
      simp [concaveSubintervals_zero rNext tl]

/-- Lemma `\label{lemma.roots}` and Definition `\label{def:ci}`: the union of `convexIntervals`
equals `[xL, xU] \ {x ∈ (xL, xU) : p''(x) < 0}`. -/
theorem convexIntervals_union_eq (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    (⋃ I ∈ convexIntervals p xL xU h, I.toSet) =
      Set.Icc xL xU \ {x ∈ Set.Ioo xL xU |
        (Polynomial.derivative (Polynomial.derivative p)).eval x < 0} := by
  set p2 := Polynomial.derivative (Polynomial.derivative p)
  dsimp only [convexIntervals, computeConvexIntervals]
  split_ifs with hlt
  · rw [scanPartition_union p2 xL xL le_rfl (rootsInOpen p xL xU ++ [xU])
      (partition_pairwise_lt p hlt) [] 0 (by simp)]
    simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, Set.empty_union]
    have hlast : lastPt xL (rootsInOpen p xL xU ++ [xU]) = xU := by
      dsimp only [lastPt]; simp
    by_cases hp2 : p2 = 0
    · rw [hp2, hlast, concaveSubintervals_zero]
      have hset : {x ∈ Set.Ioo xL xU | (0 : Polynomial ℝ).eval x < 0} = ∅ := by ext x; simp
      rw [hset]
    · rw [hlast, concaveSubintervals_eq_setOf_neg p2 xL (rootsInOpen p xL xU ++ [xU])
        (partition_pairwise_lt p hlt)]
      · rw [hlast]
      · intro r hr hr0
        rw [hlast] at hr
        exact List.mem_append.mpr (Or.inl ((mem_rootsInOpen_iff hp2 xL xU r).mpr ⟨hr.1, hr.2, hr0⟩))
      · intro r hr
        rw [hlast]
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · right; exact ((mem_rootsInOpen_iff hp2 xL xU r).mp hr).2.2
        · left; rfl
  · have heq : xL = xU := le_antisymm h (not_lt.mp hlt)
    subst heq
    ext x
    simp [ClosedInterval.toSet]

/-- Theorem `\label{thm:ci}` (midpoint evaluation bound): Algorithm `\label{alg:ci}` performs
at most `max 1 (deg p - 1)` evaluations of `p''`. -/
theorem computeConvexIntervals_evalCount_le (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    (computeConvexIntervals p xL xU h).evalCount ≤ max 1 (p.natDegree - 1) := by
  dsimp only [computeConvexIntervals]
  split_ifs with hlt
  · have heval := (scanPartition_structure (Polynomial.derivative (Polynomial.derivative p))
      xL xL le_rfl (rootsInOpen p xL xU ++ [xU]) (partition_pairwise_lt p hlt) [] 0
      ⟨List.Pairwise.nil, by simp⟩ rfl).2.2.2.2.1
    rw [heval]
    have hlen := rootsInOpen_length_le p xL xU
    simp only [zero_add, List.length_append, List.length_singleton]
    omega
  · simp

private theorem deriv2_eq_zero_of_natDegree_le_one {p : Polynomial ℝ} (hdeg : p.natDegree ≤ 1) :
    Polynomial.derivative (Polynomial.derivative p) = 0 := by
  have h1 : (Polynomial.derivative p).natDegree ≤ 0 := by
    have := Polynomial.natDegree_derivative_le p
    omega
  exact Polynomial.derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero h1)

/-- Cardinality bound on `convexIntervals`: `|CI_{[xL, xU]}(p)| ≤ max 1 (deg p)`. -/
theorem convexIntervals_length_le (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    (convexIntervals p xL xU h).length ≤ max 1 p.natDegree := by
  dsimp only [convexIntervals, computeConvexIntervals]
  split_ifs with hlt
  · by_cases hdeg : p.natDegree ≤ 1
    · have hp2 : Polynomial.derivative (Polynomial.derivative p) = 0 :=
        deriv2_eq_zero_of_natDegree_le_one hdeg
      simp only [hp2]
      rw [scanPartition_zero_length]
      simp
    · have hlen := (scanPartition_structure (Polynomial.derivative (Polynomial.derivative p))
        xL xL le_rfl (rootsInOpen p xL xU ++ [xU]) (partition_pairwise_lt p hlt) [] 0
        ⟨List.Pairwise.nil, by simp⟩ rfl).2.2.2.2.2
      have hr := rootsInOpen_length_le p xL xU
      simp only [List.length_nil, zero_add, List.length_append, List.length_singleton] at hlen
      omega
  · simp

/-! ### 6. Convexity on `convexIntervals` and Concavity on Adjacent Gaps -/

private theorem deriv_poly_eval (p : Polynomial ℝ) :
    deriv (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ (Polynomial.derivative p).eval x :=
  funext fun x ↦ (p.hasDerivAt x).deriv

theorem convexOn_of_mem_convexIntervals (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU)
    {I : ClosedInterval} (hI : I ∈ convexIntervals p xL xU h) :
    ConvexOn ℝ I.toSet (fun x ↦ p.eval x) := by
  refine convexOn_of_deriv2_nonneg I.convex (I.continuousOn_poly p)
    p.differentiable.differentiableOn ?_ ?_
  · rw [deriv_poly_eval]
    exact (Polynomial.derivative p).differentiable.differentiableOn
  · intro x hx
    rw [ClosedInterval.toSet_def, interior_Icc] at hx
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [deriv_poly_eval, deriv_poly_eval]
    have hsub := convexIntervals_subset_Icc p xL xU h I hI
    have hx_in : x ∈ ⋃ J ∈ convexIntervals p xL xU h, J.toSet := by
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨I, hI, Ioo_subset_Icc_self hx⟩
    rw [convexIntervals_union_eq] at hx_in
    have hx_oo : x ∈ Set.Ioo xL xU :=
      ⟨(hsub I.lo_mem).1.trans_lt hx.1, hx.2.trans_le (hsub I.hi_mem).2⟩
    have hnot : ¬ (x ∈ Set.Ioo xL xU ∧
        (Polynomial.derivative (Polynomial.derivative p)).eval x < 0) := hx_in.2
    push Not at hnot
    exact hnot hx_oo

theorem concaveOn_gap_convexIntervals (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    (convexIntervals p xL xU h).IsChain
      (fun I₁ I₂ ↦ ConcaveOn ℝ (Set.Icc I₁.hi I₂.lo) (fun x ↦ p.eval x)) := by
  set ls := convexIntervals p xL xU h
  have hpw : ls.Pairwise (fun I₁ I₂ ↦ I₁.hi < I₂.lo) := convexIntervals_pairwise_lt p xL xU h
  have hsub : ∀ I ∈ ls, I.toSet ⊆ Set.Icc xL xU := convexIntervals_subset_Icc p xL xU h
  have hunion : (⋃ I ∈ ls, I.toSet) = Set.Icc xL xU \ {x ∈ Set.Ioo xL xU |
      (Polynomial.derivative (Polynomial.derivative p)).eval x < 0} :=
    convexIntervals_union_eq p xL xU h
  rw [List.isChain_iff_getElem]
  intro i hi
  set I₁ := ls[i]
  set I₂ := ls[i + 1]
  have hI₁ : I₁ ∈ ls := List.getElem_mem _
  have hI₂ : I₂ ∈ ls := List.getElem_mem _
  refine concaveOn_of_deriv2_nonpos (convex_Icc I₁.hi I₂.lo) p.continuous.continuousOn
    p.differentiable.differentiableOn ?_ ?_
  · rw [deriv_poly_eval]
    exact (Polynomial.derivative p).differentiable.differentiableOn
  · intro x hx
    rw [interior_Icc] at hx
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [deriv_poly_eval, deriv_poly_eval]
    have hx_oo : x ∈ Set.Ioo xL xU :=
      ⟨(hsub I₁ hI₁ I₁.hi_mem).1.trans_lt hx.1, hx.2.trans_le (hsub I₂ hI₂ I₂.lo_mem).2⟩
    have hx_not_union : x ∉ ⋃ J ∈ ls, J.toSet := by
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro J hJ hxJ
      rw [List.mem_iff_getElem] at hJ
      obtain ⟨j, hj, rfl⟩ := hJ
      rw [List.pairwise_iff_getElem] at hpw
      rcases lt_trichotomy j i with hji | rfl | hij
      · have h1 := hpw j i hj (by omega) hji
        linarith [hxJ.2, hx.1, I₁.le]
      · linarith [hxJ.2, hx.1]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hi1j
        · linarith [hxJ.1, hx.2]
        · have h3 := hpw (i + 1) j hi hj hi1j
          linarith [hxJ.1, hx.2, I₂.le]
    rw [hunion] at hx_not_union
    have hx_icc : x ∈ Set.Icc xL xU := Ioo_subset_Icc_self hx_oo
    simp only [Set.mem_sdiff, hx_icc, true_and, Set.mem_ofPred_eq, hx_oo, not_lt] at hx_not_union
    exact (not_le.mp hx_not_union).le

end Papers.arxiv_2604_03871
