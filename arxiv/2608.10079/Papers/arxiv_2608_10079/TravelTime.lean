module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, "Thread Scaling of
   Hexaly on the TDVRPTW across Two Model Encodings. An Experimental Report: Binding Choice,
   Slice-Count Choice, and Two Thread Ladders", arXiv:2608.10079 (v3),
   https://arxiv.org/abs/2608.10079. Original paper copyright (c) 2026 Florian Rascoussier,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Piecewise-Linear Arrival Evaluation and Continuous Speed-Law Integration for TDVRPTW

This module formalizes under standard Lean axioms the time-dependent travel-time foundation of
`arXiv:2608.10079v3`: the TDVRPTW vertex carrier `Option (Fin n)` of cardinality `n + 1`,
piecewise-linear arrival-time evaluation with the duplicate-abscissa minimum convention, FIFO and
strict-FIFO properties with travel-time slope characterization, and continuous
Ichoua--Gendreau--Potvin speed-law integration with strict FIFO preservation, Lipschitz regularity,
and exact piecewise-linear representation on two-zone piecewise-constant speed laws.

## Main declarations

* `Papers.«arxiv-2608.10079».card_vertexSet`: `Fintype.card (Option (Fin n)) = n + 1`.
* `Papers.«arxiv-2608.10079».pwlMinEval`: piecewise-linear arrival evaluation taking the minimum
  ordinate at duplicate abscissas, with continuity, Lipschitz, and FIFO monotonicity theorems.
* `Papers.«arxiv-2608.10079».IsFIFOArrival`, `Papers.«arxiv-2608.10079».IsStrictFIFOArrival`,
  `Papers.«arxiv-2608.10079».travelTimeOfArrival`: FIFO properties and travel-time slope bound.
* `Papers.«arxiv-2608.10079».speedIntegralArrival`, `Papers.«arxiv-2608.10079».twoZoneSpeed`:
  speed-integral arrival time, strict FIFO, Lipschitz bound, and exact two-zone PWL representation.

## Source correspondence

* `\label{sec:protocol}`, `\label{sec:instances}`, `\label{tab:instances}`: benchmark families,
  piecewise-linear travel-time artifacts, and duplicate-abscissa minimum convention.
* `\label{sec:model}`: vertex set `Option (Fin n)` of size `n + 1` and continuous speed-law
  integration vs travel-time discretization.
-/

@[expose] public section

namespace Papers.arxiv_2608_10079

/-! ### 1. Vertex Carrier and Cardinality -/

/-- Cardinality of the TDVRPTW vertex carrier `Option (Fin n)` (`none` depot, `some i` clients). -/
@[grind =]
theorem card_vertexSet (n : ℕ) : Fintype.card (Option (Fin n)) = n + 1 := by simp

/-! ### 2. Piecewise-Linear Arrival Evaluation with Duplicate-Abscissa Minimum Convention -/

/-- Minimum ordinate attained among all knots whose abscissa equals `x` (`0` if none match). -/
noncomputable def knotMinOrdinate {m : ℕ} (xs ys : Fin (m + 1) → ℝ) (x : ℝ) : ℝ :=
  let eqSet := @Finset.filter (Fin (m + 1)) (fun i ↦ xs i = x)
    (fun _ ↦ Classical.dec _) Finset.univ
  if hEq : eqSet.Nonempty then eqSet.inf' hEq ys else 0

/-- Unfolding equation for `knotMinOrdinate`. -/
theorem knotMinOrdinate_def {m : ℕ} (xs ys : Fin (m + 1) → ℝ) (x : ℝ) :
    knotMinOrdinate xs ys x =
      let eqSet := @Finset.filter (Fin (m + 1)) (fun i ↦ xs i = x)
        (fun _ ↦ Classical.dec _) Finset.univ
      if hEq : eqSet.Nonempty then eqSet.inf' hEq ys else 0 := rfl

/-- Piecewise-linear arrival-time evaluation on `m + 1` knots `(xs, ys)` following the reference
checker's duplicate-abscissa minimum convention: takes the minimum ordinate among knots with
`xs i = t`, clamps to the minimum ordinate at the outer knot outside `[xs 0, xs (Fin.last m)]`, and
linearly interpolates on the rightmost active open interval `xs k.castSucc < t < xs k.succ`. -/
noncomputable def pwlMinEval {m : ℕ} (xs ys : Fin (m + 1) → ℝ) (t : ℝ) : ℝ :=
  let eqSet := @Finset.filter (Fin (m + 1)) (fun i ↦ xs i = t)
    (fun _ ↦ Classical.dec _) Finset.univ
  if hEq : eqSet.Nonempty then eqSet.inf' hEq ys
  else if t < xs 0 then knotMinOrdinate xs ys (xs 0)
  else if xs (Fin.last m) < t then knotMinOrdinate xs ys (xs (Fin.last m))
  else
    let leftSet := @Finset.filter (Fin m) (fun k ↦ xs k.castSucc < t)
      (fun _ ↦ Classical.dec _) Finset.univ
    if hLeft : leftSet.Nonempty then
      let k := leftSet.max' hLeft
      ys k.castSucc +
        (ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc) * (t - xs k.castSucc)
    else knotMinOrdinate xs ys (xs 0)

/-- Unfolding equation for `pwlMinEval`. -/
theorem pwlMinEval_def {m : ℕ} (xs ys : Fin (m + 1) → ℝ) (t : ℝ) :
    pwlMinEval xs ys t =
      let eqSet := @Finset.filter (Fin (m + 1)) (fun i ↦ xs i = t)
        (fun _ ↦ Classical.dec _) Finset.univ
      if hEq : eqSet.Nonempty then eqSet.inf' hEq ys
      else if t < xs 0 then knotMinOrdinate xs ys (xs 0)
      else if xs (Fin.last m) < t then knotMinOrdinate xs ys (xs (Fin.last m))
      else
        let leftSet := @Finset.filter (Fin m) (fun k ↦ xs k.castSucc < t)
          (fun _ ↦ Classical.dec _) Finset.univ
        if hLeft : leftSet.Nonempty then
          let k := leftSet.max' hLeft
          ys k.castSucc +
            (ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc) * (t - xs k.castSucc)
        else knotMinOrdinate xs ys (xs 0) := rfl

/-- At any knot index `i` with `xs i = t`, `pwlMinEval xs ys t` is bounded above by `ys i`. -/
theorem pwlMinEval_le_of_eq {m : ℕ} {xs ys : Fin (m + 1) → ℝ} {i : Fin (m + 1)} {t : ℝ}
    (hi : xs i = t) : pwlMinEval xs ys t ≤ ys i := by
  dsimp only [pwlMinEval]
  let eqSet := @Finset.filter (Fin (m + 1)) (fun j ↦ xs j = t)
    (fun _ ↦ Classical.dec _) Finset.univ
  have hmem : i ∈ eqSet := by simp [eqSet, hi]
  rw [dite_eq_left ⟨i, hmem⟩]; exact Finset.inf'_le ys hmem

/-- Whenever `t` matches at least one knot abscissa, `pwlMinEval xs ys t` is attained at some knot
sharing abscissa `t`. -/
theorem exists_eq_pwlMinEval_of_eq {m : ℕ} (xs ys : Fin (m + 1) → ℝ) {t : ℝ}
    (ht : ∃ i, xs i = t) : ∃ j, xs j = t ∧ pwlMinEval xs ys t = ys j := by
  rcases ht with ⟨i, hi⟩
  dsimp only [pwlMinEval]
  let eqSet := @Finset.filter (Fin (m + 1)) (fun j ↦ xs j = t)
    (fun _ ↦ Classical.dec _) Finset.univ
  have hEq : eqSet.Nonempty := ⟨i, by simp [eqSet, hi]⟩
  rw [dite_eq_left hEq]
  rcases Finset.exists_mem_eq_inf' hEq ys with ⟨j, hj_mem, hj_eq⟩
  exact ⟨j, (Finset.mem_filter.mp hj_mem).2, hj_eq⟩

/-- Concrete nondecreasing knot abscissas `![0, 1, 1, 2]` with a duplicate abscissa at `1`. -/
def dupJumpXs : Fin 4 → ℝ := ![0, 1, 1, 2]

/-- Concrete knot ordinates `![0, 5, 3, 6]` exhibiting a downward jump at abscissa `1`. -/
def dupJumpYs : Fin 4 → ℝ := ![0, 5, 3, 6]

/-- The duplicate-abscissa witness `dupJumpXs` has nondecreasing abscissas. -/
theorem monotone_dupJumpXs : Monotone dupJumpXs := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [dupJumpXs] at hij ⊢

/-- At duplicate abscissa `t = 1`, `pwlMinEval` selects the minimum ordinate `3` rather than `5`. -/
theorem pwlMinEval_dupJump_at_one : pwlMinEval dupJumpXs dupJumpYs 1 = 3 := by
  have hle : pwlMinEval dupJumpXs dupJumpYs 1 ≤ 3 := by
    have h2 : dupJumpXs 2 = 1 := by simp [dupJumpXs]
    simpa [dupJumpYs] using pwlMinEval_le_of_eq (ys := dupJumpYs) h2
  have hex : ∃ i, dupJumpXs i = (1 : ℝ) := ⟨2, by simp [dupJumpXs]⟩
  rcases exists_eq_pwlMinEval_of_eq dupJumpXs dupJumpYs hex with ⟨j, hjx, hjy⟩
  fin_cases j
  · simp [dupJumpXs] at hjx
  · have hy : dupJumpYs ((fun i ↦ i) ⟨1, by omega⟩) = 5 := by simp [dupJumpYs]
    rw [hy] at hjy; linarith
  · have hy : dupJumpYs ((fun i ↦ i) ⟨2, by omega⟩) = 3 := by simp [dupJumpYs]
    rwa [hy] at hjy
  · simp [dupJumpXs] at hjx

private theorem knotMinOrdinate_of_strictMono {m : ℕ} {xs ys : Fin (m + 1) → ℝ}
    (hxs : StrictMono xs) (i : Fin (m + 1)) : knotMinOrdinate xs ys (xs i) = ys i := by
  dsimp only [knotMinOrdinate]
  split_ifs with hEq
  · refine le_antisymm (Finset.inf'_le ys (by simp)) (Finset.le_inf' hEq _ fun j hj ↦ ?_)
    exact (hxs.injective (Finset.mem_filter.mp hj).2) ▸ le_rfl
  · exact (hEq ⟨i, by simp⟩).elim

/-- Under strictly increasing abscissas, `pwlMinEval` evaluates to `ys i` at every knot `xs i`. -/
@[simp]
theorem pwlMinEval_knot_of_strictMono {m : ℕ} {xs ys : Fin (m + 1) → ℝ} (hxs : StrictMono xs)
    (i : Fin (m + 1)) : pwlMinEval xs ys (xs i) = ys i := by
  rcases exists_eq_pwlMinEval_of_eq xs ys ⟨i, rfl⟩ with ⟨j, hjx, hjy⟩
  exact hxs.injective hjx ▸ hjy

/-- Under strictly increasing abscissas, `pwlMinEval` clamps to `ys 0` to the left of `xs 0`. -/
theorem pwlMinEval_of_le_first {m : ℕ} {xs ys : Fin (m + 1) → ℝ} (hxs : StrictMono xs) {t : ℝ}
    (ht : t ≤ xs 0) : pwlMinEval xs ys t = ys 0 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact pwlMinEval_knot_of_strictMono hxs 0
  · dsimp only [pwlMinEval]
    have hemp : ¬ (@Finset.filter (Fin (m + 1)) (fun j ↦ xs j = t)
        (fun _ ↦ Classical.dec _) Finset.univ).Nonempty := by
      rintro ⟨j, hj⟩; linarith [(Finset.mem_filter.mp hj).2, hxs.monotone (Fin.zero_le j)]
    rw [dite_eq_right hemp, ite_eq_left hlt]; exact knotMinOrdinate_of_strictMono hxs 0

/-- Under strictly increasing abscissas, `pwlMinEval` clamps to `ys (Fin.last m)` to the right of
`xs (Fin.last m)`. -/
theorem pwlMinEval_of_last_le {m : ℕ} {xs ys : Fin (m + 1) → ℝ} (hxs : StrictMono xs) {t : ℝ}
    (ht : xs (Fin.last m) ≤ t) : pwlMinEval xs ys t = ys (Fin.last m) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact pwlMinEval_knot_of_strictMono hxs (Fin.last m)
  · dsimp only [pwlMinEval]
    have hemp : ¬ (@Finset.filter (Fin (m + 1)) (fun j ↦ xs j = t)
        (fun _ ↦ Classical.dec _) Finset.univ).Nonempty := by
      rintro ⟨j, hj⟩; linarith [(Finset.mem_filter.mp hj).2, hxs.monotone (Fin.le_last j)]
    have hnot0 : ¬ t < xs 0 := by linarith [hxs.monotone (Fin.zero_le (Fin.last m))]
    rw [dite_eq_right hemp, ite_eq_right hnot0, ite_eq_left hlt]
    exact knotMinOrdinate_of_strictMono hxs (Fin.last m)

/-- Under strictly increasing abscissas, on each closed segment `[xs k.castSucc, xs k.succ]`,
`pwlMinEval` agrees with affine linear interpolation between the segment endpoints. -/
theorem pwlMinEval_eq_affine_of_mem_Icc {m : ℕ} {xs ys : Fin (m + 1) → ℝ} (hxs : StrictMono xs)
    (k : Fin m) {t : ℝ} (hlo : xs k.castSucc ≤ t) (hhi : t ≤ xs k.succ) :
    pwlMinEval xs ys t =
      ys k.castSucc +
        (ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc) * (t - xs k.castSucc) := by
  have hseg : xs k.castSucc < xs k.succ := hxs Fin.castSucc_lt_succ
  rcases eq_or_lt_of_le hlo with rfl | hlo_lt
  · simp [pwlMinEval_knot_of_strictMono hxs]
  · rcases eq_or_lt_of_le hhi with rfl | hhi_lt
    · rw [pwlMinEval_knot_of_strictMono hxs, div_mul_cancel₀ _ (sub_ne_zero.mpr hseg.ne')]; ring
    · dsimp only [pwlMinEval]
      have hemp : ¬ (@Finset.filter (Fin (m + 1)) (fun j ↦ xs j = t)
          (fun _ ↦ Classical.dec _) Finset.univ).Nonempty := by
        rintro ⟨j, hj⟩
        have hjx : xs j = t := (Finset.mem_filter.mp hj).2
        have h1 : (k : ℕ) < (j : ℕ) := Fin.lt_def.mp (hxs.lt_iff_lt.mp (hjx ▸ hlo_lt))
        have h2 : (j : ℕ) < (k : ℕ) + 1 := Fin.lt_def.mp (hxs.lt_iff_lt.mp (hjx.symm ▸ hhi_lt))
        omega
      have hnot0 : ¬ t < xs 0 := by linarith [hxs.monotone (Fin.zero_le k.castSucc)]
      have hnotl : ¬ xs (Fin.last m) < t := by linarith [hxs.monotone (Fin.le_last k.succ)]
      let leftSet := @Finset.filter (Fin m) (fun j ↦ xs j.castSucc < t)
        (fun _ ↦ Classical.dec _) Finset.univ
      have hk_mem : k ∈ leftSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlo_lt⟩
      have hLeft : leftSet.Nonempty := ⟨k, hk_mem⟩
      have hmax_eq : leftSet.max' hLeft = k := by
        refine le_antisymm (Finset.max'_le _ _ _ fun j hj ↦ ?_) (Finset.le_max' leftSet k hk_mem)
        exact Fin.castSucc_lt_succ_iff.mp
          (hxs.lt_iff_lt.mp (((Finset.mem_filter.mp hj).2).trans hhi_lt))
      rw [dite_eq_right hemp, ite_eq_right hnot0, ite_eq_right hnotl, dite_eq_left hLeft, hmax_eq]

private theorem pwlMinEval_clamp {m : ℕ} {xs ys : Fin (m + 1) → ℝ} (hxs : StrictMono xs) (t : ℝ) :
    pwlMinEval xs ys (max (xs 0) (min (xs (Fin.last m)) t)) = pwlMinEval xs ys t := by
  by_cases h0 : t ≤ xs 0
  · rw [max_eq_left (min_le_of_right_le h0), pwlMinEval_knot_of_strictMono hxs 0,
      pwlMinEval_of_le_first hxs h0]
  · push Not at h0
    by_cases hl : xs (Fin.last m) ≤ t
    · rw [min_eq_left hl, max_eq_right (hxs.monotone (Fin.zero_le _)),
        pwlMinEval_knot_of_strictMono hxs, pwlMinEval_of_last_le hxs hl]
    · push Not at hl; rw [min_eq_right hl.le, max_eq_right h0.le]

private theorem pwl_interval_induction {m : ℕ} {xs : Fin (m + 1) → ℝ} (hxs : StrictMono xs)
    (P : ℝ → ℝ → Prop) (h_refl : ∀ u, P u u) (h_trans : ∀ u v w, P u v → P v w → P u w)
    (h_seg : ∀ (k : Fin m) u v, xs k.castSucc ≤ u → u < v → v ≤ xs k.succ → P u v) :
    ∀ {s t}, xs 0 ≤ s → s ≤ t → t ≤ xs (Fin.last m) → P s t := by
  induction m with
  | zero =>
    intro s t hs hst ht
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    have hs_eq : s = xs 0 := le_antisymm (hst.trans (hlast ▸ ht)) hs
    have ht_eq : t = xs 0 := le_antisymm (hlast ▸ ht) (hs.trans hst)
    rw [hs_eq, ht_eq]; exact h_refl _
  | succ m ih =>
    let kL : Fin (m + 1) := Fin.last m
    have hd_eq : kL.succ = Fin.last (m + 1) := Fin.succ_last m
    have hxs_init : StrictMono (Fin.init xs) :=
      fun i j hij ↦ hxs (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have h_seg_init : ∀ (k : Fin m) u v,
        (Fin.init xs) k.castSucc ≤ u → u < v → v ≤ (Fin.init xs) k.succ → P u v := by
      intro k u v hlo huv hhi
      have hhi' : v ≤ xs k.castSucc.succ := by
        rw [Fin.succ_castSucc]; simpa only [Fin.init] using hhi
      exact h_seg k.castSucc u v (by simpa only [Fin.init] using hlo) huv hhi'
    intro s t hs hst ht
    have htd : t ≤ xs kL.succ := hd_eq.symm ▸ ht
    by_cases htc : t ≤ xs kL.castSucc
    · exact ih hxs_init h_seg_init (by simpa [Fin.init] using hs) hst
        (by simpa [Fin.init] using htc)
    · push Not at htc
      by_cases hsc : xs kL.castSucc ≤ s
      · rcases eq_or_lt_of_le hst with rfl | hlt
        · exact h_refl s
        · exact h_seg kL s t hsc hlt htd
      · push Not at hsc
        have h1 : P s (xs kL.castSucc) :=
          ih hxs_init h_seg_init (by simpa [Fin.init] using hs) hsc.le le_rfl
        exact h_trans _ _ _ h1 (h_seg kL _ t le_rfl htc htd)

/-- Maximum absolute segment slope across all segments `[xs k.castSucc, xs k.succ]`. -/
noncomputable def pwlMaxSlope {m : ℕ} (xs ys : Fin (m + 1) → ℝ) : NNReal :=
  Finset.univ.sup fun k : Fin m ↦
    ‖(ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc)‖₊

/-- Unfolding equation for `pwlMaxSlope`. -/
theorem pwlMaxSlope_def {m : ℕ} (xs ys : Fin (m + 1) → ℝ) :
    pwlMaxSlope xs ys =
      Finset.univ.sup fun k : Fin m ↦
        ‖(ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc)‖₊ := rfl

private theorem abs_pwlMinEval_sub_le_on_Icc {m : ℕ} {xs ys : Fin (m + 1) → ℝ}
    (hxs : StrictMono xs) {s t : ℝ} (hs : xs 0 ≤ s) (hst : s ≤ t) (ht : t ≤ xs (Fin.last m)) :
    |pwlMinEval xs ys t - pwlMinEval xs ys s| ≤ (pwlMaxSlope xs ys : ℝ) * (t - s) := by
  refine pwl_interval_induction hxs
    (fun u v ↦ |pwlMinEval xs ys v - pwlMinEval xs ys u| ≤ (pwlMaxSlope xs ys : ℝ) * (v - u))
    (fun u ↦ by simp) (fun u v w huv hvw ↦ ?_) (fun k u v hlo huv hhi ↦ ?_) hs hst ht
  · calc
      |pwlMinEval xs ys w - pwlMinEval xs ys u|
        = |(pwlMinEval xs ys w - pwlMinEval xs ys v) +
            (pwlMinEval xs ys v - pwlMinEval xs ys u)| := by ring_nf
      _ ≤ |pwlMinEval xs ys w - pwlMinEval xs ys v| +
            |pwlMinEval xs ys v - pwlMinEval xs ys u| := abs_add_le _ _
      _ ≤ (pwlMaxSlope xs ys : ℝ) * (w - v) + (pwlMaxSlope xs ys : ℝ) * (v - u) :=
            add_le_add hvw huv
      _ = (pwlMaxSlope xs ys : ℝ) * (w - u) := by ring
  · rw [pwlMinEval_eq_affine_of_mem_Icc hxs k hlo (huv.le.trans hhi),
      pwlMinEval_eq_affine_of_mem_Icc hxs k (hlo.trans huv.le) hhi]
    have hdiff :
        (ys k.castSucc + (ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc) *
            (v - xs k.castSucc)) -
          (ys k.castSucc + (ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc) *
            (u - xs k.castSucc)) =
          (ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc) * (v - u) := by ring
    change |(ys k.castSucc + (ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc) *
        (v - xs k.castSucc)) -
      (ys k.castSucc + (ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc) *
        (u - xs k.castSucc))| ≤ _
    rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr huv.le)]
    have hsup : |(ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc)| ≤
        (pwlMaxSlope xs ys : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun j : Fin m ↦
        ‖(ys j.succ - ys j.castSucc) / (xs j.succ - xs j.castSucc)‖₊) (Finset.mem_univ k)
    exact mul_le_mul_of_nonneg_right hsup (sub_nonneg.mpr huv.le)

private theorem clamp_sub_le (a b s t : ℝ) (hst : s ≤ t) :
    max a (min b t) - max a (min b s) ≤ t - s := by
  have hmin : min b t - min b s ≤ t - s := by
    rcases le_total b t with hbt | htb <;> rcases le_total b s with hbs | hsb
    · rw [min_eq_left hbt, min_eq_left hbs]; linarith
    · rw [min_eq_left hbt, min_eq_right hsb]; linarith
    · rw [min_eq_right htb, min_eq_left hbs]; linarith
    · rw [min_eq_right htb, min_eq_right hsb]
  rcases le_total a (min b t) with hat | hta <;> rcases le_total a (min b s) with has | hsa
  · rw [max_eq_right hat, max_eq_right has]; exact hmin
  · rw [max_eq_right hat, max_eq_left hsa]
    rcases le_total b s with hbs | hsb
    · rw [min_eq_left hbs] at hsa; linarith [min_le_left b t]
    · rw [min_eq_right hsb] at hsa; linarith [min_le_right b t]
  · rw [max_eq_left hta, max_eq_right has]; linarith
  · rw [max_eq_left hta, max_eq_left hsa]; linarith

/-- Under strictly increasing knot abscissas, `pwlMinEval xs ys` is globally Lipschitz with
constant `pwlMaxSlope xs ys`. -/
theorem lipschitzWith_pwlMinEval {m : ℕ} {xs ys : Fin (m + 1) → ℝ} (hxs : StrictMono xs) :
    LipschitzWith (pwlMaxSlope xs ys) (pwlMinEval xs ys) := by
  have hstep : ∀ s t, s ≤ t →
      |pwlMinEval xs ys t - pwlMinEval xs ys s| ≤ (pwlMaxSlope xs ys : ℝ) * (t - s) := by
    intro s t hst
    let cl := fun u ↦ max (xs 0) (min (xs (Fin.last m)) u)
    have hcl_mono : cl s ≤ cl t := max_le_max le_rfl (min_le_min le_rfl hst)
    have hcl_diff : cl t - cl s ≤ t - s := clamp_sub_le (xs 0) (xs (Fin.last m)) s t hst
    rw [← pwlMinEval_clamp hxs t, ← pwlMinEval_clamp hxs s]
    exact (abs_pwlMinEval_sub_le_on_Icc hxs (le_max_left _ _) hcl_mono
      (max_le (hxs.monotone (Fin.zero_le _)) (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_left hcl_diff (NNReal.coe_nonneg _))
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rcases le_total s t with hst | hts
  · rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm s t,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hstep s t hst
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hstep t s hts

/-- Under strictly increasing knot abscissas, `pwlMinEval xs ys` is globally continuous. -/
theorem continuous_pwlMinEval {m : ℕ} {xs ys : Fin (m + 1) → ℝ} (hxs : StrictMono xs) :
    Continuous (pwlMinEval xs ys) := (lipschitzWith_pwlMinEval hxs).continuous

/-- Under strictly increasing knot abscissas and nondecreasing knot ordinates, `pwlMinEval xs ys`
is globally monotone (satisfies FIFO). -/
theorem monotone_pwlMinEval {m : ℕ} {xs ys : Fin (m + 1) → ℝ} (hxs : StrictMono xs)
    (hys : Monotone ys) : Monotone (pwlMinEval xs ys) := by
  have hIcc : ∀ {s t}, xs 0 ≤ s → s ≤ t → t ≤ xs (Fin.last m) →
      pwlMinEval xs ys s ≤ pwlMinEval xs ys t := by
    refine pwl_interval_induction hxs (fun u v ↦ pwlMinEval xs ys u ≤ pwlMinEval xs ys v)
      (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_trans) fun k u v hlo huv hhi ↦ ?_
    rw [pwlMinEval_eq_affine_of_mem_Icc hxs k hlo (huv.le.trans hhi),
      pwlMinEval_eq_affine_of_mem_Icc hxs k (hlo.trans huv.le) hhi]
    have hsl : 0 ≤ (ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc) :=
      div_nonneg (sub_nonneg.mpr (hys Fin.castSucc_lt_succ.le))
        (sub_pos.mpr (hxs Fin.castSucc_lt_succ)).le
    have hdx : u - xs k.castSucc ≤ v - xs k.castSucc := by linarith
    linarith [mul_le_mul_of_nonneg_left hdx hsl]
  intro s t hst
  rw [← pwlMinEval_clamp hxs s, ← pwlMinEval_clamp hxs t]
  exact hIcc (le_max_left _ _) (max_le_max le_rfl (min_le_min le_rfl hst))
    (max_le (hxs.monotone (Fin.zero_le _)) (min_le_left _ _))

/-- Under strictly increasing knot abscissas and strictly increasing knot ordinates,
`pwlMinEval xs ys` is strictly increasing on `[xs 0, xs (Fin.last m)]`. -/
theorem strictMonoOn_pwlMinEval {m : ℕ} {xs ys : Fin (m + 1) → ℝ} (hxs : StrictMono xs)
    (hys : StrictMono ys) :
    StrictMonoOn (pwlMinEval xs ys) (Set.Icc (xs 0) (xs (Fin.last m))) := by
  have hIcc : ∀ {s t}, xs 0 ≤ s → s ≤ t → t ≤ xs (Fin.last m) →
      s = t ∨ pwlMinEval xs ys s < pwlMinEval xs ys t := by
    refine pwl_interval_induction hxs
      (fun u v ↦ u = v ∨ pwlMinEval xs ys u < pwlMinEval xs ys v)
      (fun _ ↦ Or.inl rfl)
      (fun u v w h1 h2 ↦ h1.elim (fun huv ↦ huv ▸ h2) fun hlt1 ↦
        Or.inr (h2.elim (fun hvw ↦ hvw ▸ hlt1) (lt_trans hlt1)))
      fun k u v hlo huv hhi ↦ Or.inr ?_
    rw [pwlMinEval_eq_affine_of_mem_Icc hxs k hlo (huv.le.trans hhi),
      pwlMinEval_eq_affine_of_mem_Icc hxs k (hlo.trans huv.le) hhi]
    have hsl : 0 < (ys k.succ - ys k.castSucc) / (xs k.succ - xs k.castSucc) :=
      div_pos (sub_pos.mpr (hys Fin.castSucc_lt_succ)) (sub_pos.mpr (hxs Fin.castSucc_lt_succ))
    linarith [mul_lt_mul_of_pos_left (show u - xs k.castSucc < v - xs k.castSucc by linarith) hsl]
  intro s hs t ht hst
  exact (hIcc hs.1 hst.le ht.2).resolve_left hst.ne

/-! ### 3. Continuous Speed-Law Integration and FIFO Exactness -/

/-- First-in-first-out (FIFO) property of an arrival-time function `α : ℝ → ℝ` (`Monotone α`). -/
def IsFIFOArrival (α : ℝ → ℝ) : Prop := Monotone α

/-- Unfolding equation for `IsFIFOArrival`. -/
theorem isFIFOArrival_def (α : ℝ → ℝ) : IsFIFOArrival α = Monotone α := rfl

/-- Characterization of `IsFIFOArrival` as monotonicity of `α`. -/
@[simp, grind =]
theorem isFIFOArrival_iff {α : ℝ → ℝ} : IsFIFOArrival α ↔ Monotone α := Iff.rfl

/-- Strict FIFO property of an arrival-time function `α : ℝ → ℝ` (`StrictMono α`). -/
def IsStrictFIFOArrival (α : ℝ → ℝ) : Prop := StrictMono α

/-- Unfolding equation for `IsStrictFIFOArrival`. -/
theorem isStrictFIFOArrival_def (α : ℝ → ℝ) : IsStrictFIFOArrival α = StrictMono α := rfl

/-- Characterization of `IsStrictFIFOArrival` as strict monotonicity of `α`. -/
@[simp, grind =]
theorem isStrictFIFOArrival_iff {α : ℝ → ℝ} : IsStrictFIFOArrival α ↔ StrictMono α := Iff.rfl

/-- Strict FIFO implies FIFO. -/
theorem IsStrictFIFOArrival.isFIFOArrival {α : ℝ → ℝ} (h : IsStrictFIFOArrival α) :
    IsFIFOArrival α := h.monotone

/-- Travel time `α t - t` induced by an arrival-time function `α` at departure `t`. -/
def travelTimeOfArrival (α : ℝ → ℝ) (t : ℝ) : ℝ := α t - t

/-- Unfolding equation for `travelTimeOfArrival`. -/
theorem travelTimeOfArrival_def (α : ℝ → ℝ) (t : ℝ) : travelTimeOfArrival α t = α t - t := rfl

/-- Pointwise evaluation of `travelTimeOfArrival`. -/
@[simp, grind =]
theorem travelTimeOfArrival_apply (α : ℝ → ℝ) (t : ℝ) : travelTimeOfArrival α t = α t - t := rfl

/-- FIFO holds iff travel-time decrease over `[s, t]` never exceeds `t - s` (slope ≥ `-1`). -/
theorem isFIFOArrival_iff_travelTime_slope {α : ℝ → ℝ} :
    IsFIFOArrival α ↔
      ∀ s t, s ≤ t → travelTimeOfArrival α s - travelTimeOfArrival α t ≤ t - s := by
  refine ⟨fun h s t hst ↦ ?_, fun h s t hst ↦ ?_⟩
  · have hmono : α s ≤ α t := h hst; simp only [travelTimeOfArrival_apply]; linarith
  · have hsl := h s t hst; simp only [travelTimeOfArrival_apply] at hsl; linarith

/-- Measurable speed function bounded strictly away from zero and bounded above. -/
def IsBoundedPositiveSpeed (v : ℝ → ℝ) : Prop :=
  Measurable v ∧ (∃ vmin > 0, ∀ t, vmin ≤ v t) ∧ (∃ vmax, ∀ t, v t ≤ vmax)

/-- Unfolding equation for `IsBoundedPositiveSpeed`. -/
theorem isBoundedPositiveSpeed_def (v : ℝ → ℝ) :
    IsBoundedPositiveSpeed v =
      (Measurable v ∧ (∃ vmin > 0, ∀ t, vmin ≤ v t) ∧ (∃ vmax, ∀ t, v t ≤ vmax)) := rfl

/-- Characterization of `IsBoundedPositiveSpeed`. -/
@[simp, grind =]
theorem isBoundedPositiveSpeed_iff {v : ℝ → ℝ} :
    IsBoundedPositiveSpeed v ↔
      Measurable v ∧ (∃ vmin > 0, ∀ t, vmin ≤ v t) ∧ (∃ vmax, ∀ t, v t ≤ vmax) := Iff.rfl

private theorem intervalIntegrable_of_boundedPositiveSpeed {v : ℝ → ℝ}
    (hv : IsBoundedPositiveSpeed v) (a b : ℝ) :
    IntervalIntegrable v MeasureTheory.volume a b := by
  rcases hv with ⟨hmeas, ⟨vmin, hvmin_pos, hvmin⟩, ⟨vmax, hvmax⟩⟩
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := vmax))
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  change ‖v x‖ ≤ vmax
  rw [Real.norm_eq_abs, abs_of_nonneg (hvmin_pos.le.trans (hvmin x))]; exact hvmax x

private theorem integral_bounds_of_boundedPositiveSpeed {v : ℝ → ℝ}
    (hvmeas : Measurable v) {vmin vmax : ℝ} (hvmin_pos : 0 < vmin)
    (hvmin : ∀ t, vmin ≤ v t) (hvmax : ∀ t, v t ≤ vmax) {a b : ℝ} (hab : a ≤ b) :
    vmin * (b - a) ≤ (∫ τ in a..b, v τ) ∧ (∫ τ in a..b, v τ) ≤ vmax * (b - a) := by
  have hint := intervalIntegrable_of_boundedPositiveSpeed
    ⟨hvmeas, ⟨vmin, hvmin_pos, hvmin⟩, ⟨vmax, hvmax⟩⟩ a b
  exact ⟨by simpa [intervalIntegral.integral_const, mul_comm] using
      intervalIntegral.integral_mono_on hab intervalIntegrable_const hint (fun x _ ↦ hvmin x),
    by simpa [intervalIntegral.integral_const, mul_comm] using
      intervalIntegral.integral_mono_on hab hint intervalIntegrable_const (fun x _ ↦ hvmax x)⟩

private theorem strictMono_primitive_of_boundedPositiveSpeed {v : ℝ → ℝ}
    (hv : IsBoundedPositiveSpeed v) (t : ℝ) : StrictMono (fun u ↦ ∫ τ in t..u, v τ) := by
  have hv' := hv
  rcases hv with ⟨hmeas, ⟨vmin, hvmin_pos, hvmin⟩, ⟨vmax, hvmax⟩⟩
  intro x y hxy
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_boundedPositiveSpeed hv' t x)
    (intervalIntegrable_of_boundedPositiveSpeed hv' x y)
  have hlo := (integral_bounds_of_boundedPositiveSpeed hmeas hvmin_pos hvmin hvmax hxy.le).1
  linarith [mul_pos hvmin_pos (sub_pos.mpr hxy)]

private theorem dist_primitive_le {v : ℝ → ℝ} (hv : IsBoundedPositiveSpeed v)
    {vmin vmax : ℝ} (hvmin_pos : 0 < vmin) (hvmin : ∀ t, vmin ≤ v t) (hvmax : ∀ t, v t ≤ vmax)
    (t x y : ℝ) (hxy : x ≤ y) :
    |(∫ τ in t..y, v τ) - (∫ τ in t..x, v τ)| ≤ vmax * (y - x) := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_boundedPositiveSpeed hv t x)
    (intervalIntegrable_of_boundedPositiveSpeed hv x y)
  have hbds := integral_bounds_of_boundedPositiveSpeed hv.1 hvmin_pos hvmin hvmax hxy
  have hnonneg : 0 ≤ ∫ τ in x..y, v τ :=
    (mul_nonneg hvmin_pos.le (sub_nonneg.mpr hxy)).trans hbds.1
  rw [show (∫ τ in t..y, v τ) - (∫ τ in t..x, v τ) = ∫ τ in x..y, v τ by linarith,
    abs_of_nonneg hnonneg]
  exact hbds.2

private theorem continuous_primitive_of_boundedPositiveSpeed {v : ℝ → ℝ}
    (hv : IsBoundedPositiveSpeed v) (t : ℝ) : Continuous (fun u ↦ ∫ τ in t..u, v τ) := by
  have hv' := hv
  rcases hv with ⟨_, ⟨vmin, hvmin_pos, hvmin⟩, ⟨vmax, hvmax⟩⟩
  let K : NNReal := ⟨vmax, (hvmin_pos.le.trans (hvmin 0)).trans (hvmax 0)⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun x y ↦ ?_).continuous
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact dist_primitive_le hv' hvmin_pos hvmin hvmax t x y hxy
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact dist_primitive_le hv' hvmin_pos hvmin hvmax t y x hyx

/-- For any nonnegative arc distance `0 ≤ d` and bounded positive measurable speed function `v`,
every departure time `t` admits a unique arrival time `u ≥ t` such that `∫ τ in t..u, v τ = d`. -/
theorem existsUnique_speedIntegralArrival {v : ℝ → ℝ} (hv : IsBoundedPositiveSpeed v) {d : ℝ}
    (hd : 0 ≤ d) (t : ℝ) : ∃! u : ℝ, t ≤ u ∧ (∫ τ in t..u, v τ) = d := by
  have hv' := hv
  rcases hv with ⟨hmeas, ⟨vmin, hvmin_pos, hvmin⟩, ⟨vmax, hvmax⟩⟩
  let uHi := t + d / vmin
  have htuHi : t ≤ uHi := by dsimp [uHi]; linarith [div_nonneg hd hvmin_pos.le]
  have hhi_int : d ≤ ∫ τ in t..uHi, v τ := by
    have hlo := (integral_bounds_of_boundedPositiveSpeed hmeas hvmin_pos hvmin hvmax htuHi).1
    have hmul : vmin * (uHi - t) = d := by
      dsimp [uHi]; rw [show t + d / vmin - t = d / vmin by ring, mul_div_cancel₀ _ hvmin_pos.ne']
    linarith
  have hcont : ContinuousOn (fun u ↦ ∫ τ in t..u, v τ) (Set.Icc t uHi) :=
    (continuous_primitive_of_boundedPositiveSpeed hv' t).continuousOn
  have hmem : d ∈ Set.Icc (∫ τ in t..t, v τ) (∫ τ in t..uHi, v τ) := by
    simpa [intervalIntegral.integral_same] using And.intro hd hhi_int
  rcases intermediate_value_Icc htuHi hcont hmem with ⟨u, hu_mem, hu_eq⟩
  exact ⟨u, ⟨hu_mem.1, hu_eq⟩, fun u' ⟨_, hu'_eq⟩ ↦
    (strictMono_primitive_of_boundedPositiveSpeed hv' t).injective (hu'_eq.trans hu_eq.symm)⟩

/-- Ichoua--Gendreau--Potvin continuous speed-law arrival-time function: returns `t` when `d ≤ 0`
(or if no valid upper limit exists), and otherwise the unique `u ≥ t` satisfying
`∫ τ in t..u, v τ = d`. -/
noncomputable def speedIntegralArrival (v : ℝ → ℝ) (d : ℝ) (t : ℝ) : ℝ :=
  if d ≤ 0 then t
  else @dite ℝ (∃ u : ℝ, t ≤ u ∧ (∫ τ in t..u, v τ) = d) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ t)

/-- Unfolding equation for `speedIntegralArrival`. -/
theorem speedIntegralArrival_def (v : ℝ → ℝ) (d : ℝ) (t : ℝ) :
    speedIntegralArrival v d t =
      if d ≤ 0 then t
      else @dite ℝ (∃ u : ℝ, t ≤ u ∧ (∫ τ in t..u, v τ) = d) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ t) := rfl

/-- At nonpositive distance `d ≤ 0`, `speedIntegralArrival v d t` equals `t`. -/
@[simp]
theorem speedIntegralArrival_of_nonpos (v : ℝ → ℝ) {d : ℝ} (hd : d ≤ 0) (t : ℝ) :
    speedIntegralArrival v d t = t := by
  dsimp only [speedIntegralArrival]; exact ite_eq_left hd

/-- Defining specification of `speedIntegralArrival` for `0 ≤ d` and bounded positive measurable
speed `v`. -/
theorem speedIntegralArrival_spec {v : ℝ → ℝ} (hv : IsBoundedPositiveSpeed v) {d : ℝ} (hd : 0 ≤ d)
    (t : ℝ) :
    t ≤ speedIntegralArrival v d t ∧ (∫ τ in t..(speedIntegralArrival v d t), v τ) = d := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp [speedIntegralArrival_of_nonpos]
  · have hex := (existsUnique_speedIntegralArrival hv hd t).exists
    dsimp only [speedIntegralArrival]
    rw [ite_eq_right (not_le.mpr hd_pos), dite_eq_left hex]
    exact Classical.choose_spec hex

/-- Arrival time under `speedIntegralArrival` is at least `t` for `0 ≤ d`. -/
theorem le_speedIntegralArrival {v : ℝ → ℝ} (hv : IsBoundedPositiveSpeed v) {d : ℝ} (hd : 0 ≤ d)
    (t : ℝ) : t ≤ speedIntegralArrival v d t := (speedIntegralArrival_spec hv hd t).1

/-- Unique characterization of `speedIntegralArrival v d t` via its integral equation. -/
theorem speedIntegralArrival_eq_iff {v : ℝ → ℝ} (hv : IsBoundedPositiveSpeed v) {d : ℝ}
    (hd : 0 ≤ d) {t u : ℝ} :
    speedIntegralArrival v d t = u ↔ t ≤ u ∧ (∫ τ in t..u, v τ) = d :=
  ⟨fun h ↦ h ▸ speedIntegralArrival_spec hv hd t, fun hu ↦
    (existsUnique_speedIntegralArrival hv hd t).unique (speedIntegralArrival_spec hv hd t) hu⟩

private theorem integral_arrival_eq_integral_dep {v : ℝ → ℝ} (hv : IsBoundedPositiveSpeed v)
    {d : ℝ} (hd : 0 ≤ d) (s t : ℝ) :
    (∫ τ in (speedIntegralArrival v d s)..(speedIntegralArrival v d t), v τ) =
      ∫ τ in s..t, v τ := by
  have hs := (speedIntegralArrival_spec hv hd s).2
  have ht := (speedIntegralArrival_spec hv hd t).2
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_boundedPositiveSpeed hv s t)
    (intervalIntegrable_of_boundedPositiveSpeed hv t (speedIntegralArrival v d t))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_boundedPositiveSpeed hv s (speedIntegralArrival v d s))
    (intervalIntegrable_of_boundedPositiveSpeed hv (speedIntegralArrival v d s)
      (speedIntegralArrival v d t))
  linarith

/-- Integrating any bounded positive measurable speed function strictly preserves FIFO. -/
theorem strictMono_speedIntegralArrival {v : ℝ → ℝ} (hv : IsBoundedPositiveSpeed v) {d : ℝ}
    (hd : 0 ≤ d) : StrictMono (speedIntegralArrival v d) := by
  have hv' := hv
  rcases hv with ⟨hmeas, ⟨vmin, hvmin_pos, hvmin⟩, ⟨vmax, hvmax⟩⟩
  intro s t hst
  have heq := integral_arrival_eq_integral_dep hv' hd s t
  have hst_pos : 0 < ∫ τ in s..t, v τ := by
    have hlo := (integral_bounds_of_boundedPositiveSpeed hmeas hvmin_pos hvmin hvmax hst.le).1
    linarith [mul_pos hvmin_pos (sub_pos.mpr hst)]
  by_contra hnot; push Not at hnot
  have hnonneg : 0 ≤ ∫ τ in (speedIntegralArrival v d t)..(speedIntegralArrival v d s), v τ :=
    (mul_nonneg hvmin_pos.le (sub_nonneg.mpr hnot)).trans
      (integral_bounds_of_boundedPositiveSpeed hmeas hvmin_pos hvmin hvmax hnot).1
  rw [intervalIntegral.integral_symm] at hnonneg; linarith

/-- Integrating any bounded positive measurable speed function yields a strict-FIFO arrival map. -/
theorem isStrictFIFOArrival_speedIntegralArrival {v : ℝ → ℝ} (hv : IsBoundedPositiveSpeed v)
    {d : ℝ} (hd : 0 ≤ d) : IsStrictFIFOArrival (speedIntegralArrival v d) :=
  strictMono_speedIntegralArrival hv hd

/-- Lipschitz regularity of `speedIntegralArrival v d` with Lipschitz constant `vmax / vmin`. -/
theorem lipschitzWith_speedIntegralArrival {v : ℝ → ℝ} (hvmeas : Measurable v) {vmin vmax : ℝ}
    (hvmin_pos : 0 < vmin) (hvmin : ∀ t, vmin ≤ v t) (hvmax : ∀ t, v t ≤ vmax) {d : ℝ}
    (hd : 0 ≤ d) :
    LipschitzWith (Real.toNNReal (vmax / vmin)) (speedIntegralArrival v d) := by
  have hv : IsBoundedPositiveSpeed v := ⟨hvmeas, ⟨vmin, hvmin_pos, hvmin⟩, ⟨vmax, hvmax⟩⟩
  have hratio_nonneg : 0 ≤ vmax / vmin :=
    div_nonneg ((hvmin_pos.le.trans (hvmin 0)).trans (hvmax 0)) hvmin_pos.le
  have hstep : ∀ s t, s ≤ t →
      speedIntegralArrival v d t - speedIntegralArrival v d s ≤ (vmax / vmin) * (t - s) := by
    intro s t hst
    have hus_le_ut := (strictMono_speedIntegralArrival hv hd).monotone hst
    have heq := integral_arrival_eq_integral_dep hv hd s t
    have hlo := (integral_bounds_of_boundedPositiveSpeed hvmeas hvmin_pos hvmin hvmax hus_le_ut).1
    have hhi := (integral_bounds_of_boundedPositiveSpeed hvmeas hvmin_pos hvmin hvmax hst).2
    rw [div_mul_eq_mul_div, le_div_iff₀ hvmin_pos, mul_comm]; linarith
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [Real.coe_toNNReal _ hratio_nonneg]
  rcases le_total s t with hst | hts
  · have hus_le_ut := (strictMono_speedIntegralArrival hv hd).monotone hst
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm s t,
      abs_of_nonneg (sub_nonneg.mpr hus_le_ut), abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hstep s t hst
  · have hut_le_us := (strictMono_speedIntegralArrival hv hd).monotone hts
    rw [Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hut_le_us), abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hstep t s hts

/-- Two-zone piecewise-constant speed function (`v₀` on `(-∞, τ)` and `v₁` on `[τ, ∞)`). -/
noncomputable def twoZoneSpeed (v₀ v₁ τ : ℝ) (s : ℝ) : ℝ := if s < τ then v₀ else v₁

/-- Unfolding equation for `twoZoneSpeed`. -/
theorem twoZoneSpeed_def (v₀ v₁ τ s : ℝ) :
    twoZoneSpeed v₀ v₁ τ s = if s < τ then v₀ else v₁ := rfl

/-- Pointwise evaluation of `twoZoneSpeed`. -/
@[simp, grind =]
theorem twoZoneSpeed_apply (v₀ v₁ τ s : ℝ) :
    twoZoneSpeed v₀ v₁ τ s = if s < τ then v₀ else v₁ := rfl

/-- For `0 < v₀` and `0 < v₁`, `twoZoneSpeed v₀ v₁ τ` is a bounded positive measurable speed. -/
theorem isBoundedPositiveSpeed_twoZoneSpeed {v₀ v₁ : ℝ} (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (τ : ℝ) :
    IsBoundedPositiveSpeed (twoZoneSpeed v₀ v₁ τ) := by
  refine ⟨Measurable.ite measurableSet_Iio measurable_const measurable_const,
    ⟨min v₀ v₁, lt_min hv₀ hv₁, fun s ↦ ?_⟩, ⟨max v₀ v₁, fun s ↦ ?_⟩⟩
  · dsimp [twoZoneSpeed]; split_ifs; exacts [min_le_left _ _, min_le_right _ _]
  · dsimp [twoZoneSpeed]; split_ifs; exacts [le_max_left _ _, le_max_right _ _]

/-- Closed-form three-branch piecewise-linear arrival-time formula for `twoZoneSpeed v₀ v₁ τ`. -/
noncomputable def twoZoneArrivalFormula (v₀ v₁ τ d t : ℝ) : ℝ :=
  if t + d / v₀ ≤ τ then t + d / v₀
  else if τ ≤ t then t + d / v₁
  else τ + (d - v₀ * (τ - t)) / v₁

/-- Unfolding equation for `twoZoneArrivalFormula`. -/
theorem twoZoneArrivalFormula_def (v₀ v₁ τ d t : ℝ) :
    twoZoneArrivalFormula v₀ v₁ τ d t =
      if t + d / v₀ ≤ τ then t + d / v₀
      else if τ ≤ t then t + d / v₁
      else τ + (d - v₀ * (τ - t)) / v₁ := rfl

/-- Exact closed-form evaluation of `speedIntegralArrival` on `twoZoneSpeed v₀ v₁ τ`. -/
theorem speedIntegralArrival_twoZoneSpeed {v₀ v₁ : ℝ} (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (τ : ℝ)
    {d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    speedIntegralArrival (twoZoneSpeed v₀ v₁ τ) d t = twoZoneArrivalFormula v₀ v₁ τ d t := by
  have hv := isBoundedPositiveSpeed_twoZoneSpeed hv₀ hv₁ τ
  rw [speedIntegralArrival_eq_iff hv hd]
  dsimp only [twoZoneArrivalFormula]
  split_ifs with h1 h2
  · have hle : t ≤ t + d / v₀ := by linarith [div_nonneg hd hv₀.le]
    refine ⟨hle, ?_⟩
    have hc : (∫ s in t..(t + d / v₀), twoZoneSpeed v₀ v₁ τ s) = ∫ _ in t..(t + d / v₀), v₀ :=
      intervalIntegral.integral_congr_Ioo_of_le hle fun s hs ↦ by
        simp [twoZoneSpeed, hs.2.trans_le h1]
    rw [hc, intervalIntegral.integral_const, smul_eq_mul,
      show t + d / v₀ - t = d / v₀ by ring, div_mul_cancel₀ _ hv₀.ne']
  · have hle : t ≤ t + d / v₁ := by linarith [div_nonneg hd hv₁.le]
    refine ⟨hle, ?_⟩
    have hc : (∫ s in t..(t + d / v₁), twoZoneSpeed v₀ v₁ τ s) = ∫ _ in t..(t + d / v₁), v₁ :=
      intervalIntegral.integral_congr_Ioo_of_le hle fun s hs ↦ by
        simp [twoZoneSpeed, not_lt.mpr (h2.trans hs.1.le)]
    rw [hc, intervalIntegral.integral_const, smul_eq_mul,
      show t + d / v₁ - t = d / v₁ by ring, div_mul_cancel₀ _ hv₁.ne']
  · push Not at h1 h2
    have hrem_pos : 0 < d - v₀ * (τ - t) := by
      have hmul : v₀ * (τ - t) < v₀ * (d / v₀) := mul_lt_mul_of_pos_left (by linarith) hv₀
      rw [mul_div_cancel₀ _ hv₀.ne'] at hmul; linarith
    let u := τ + (d - v₀ * (τ - t)) / v₁
    have hτu : τ ≤ u := by dsimp [u]; linarith [div_pos hrem_pos hv₁]
    refine ⟨h2.le.trans hτu, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_boundedPositiveSpeed hv t τ)
      (intervalIntegrable_of_boundedPositiveSpeed hv τ u)]
    have hc1 : (∫ s in t..τ, twoZoneSpeed v₀ v₁ τ s) = ∫ _ in t..τ, v₀ :=
      intervalIntegral.integral_congr_Ioo_of_le h2.le fun s hs ↦ by simp [twoZoneSpeed, hs.2]
    have hc2 : (∫ s in τ..u, twoZoneSpeed v₀ v₁ τ s) = ∫ _ in τ..u, v₁ :=
      intervalIntegral.integral_congr_Ioo_of_le hτu fun s hs ↦ by
        simp [twoZoneSpeed, not_lt.mpr hs.1.le]
    rw [hc1, hc2, intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul]
    dsimp [u]
    rw [show τ + (d - v₀ * (τ - t)) / v₁ - τ = (d - v₀ * (τ - t)) / v₁ by ring,
      div_mul_cancel₀ _ hv₁.ne']; ring

/-- Explicit four-knot abscissa sequence `![h₀, τ - d / v₀, τ, h₁]` for `twoZoneSpeed`. -/
noncomputable def twoZoneKnotsX (v₀ τ d h₀ h₁ : ℝ) : Fin 4 → ℝ := ![h₀, τ - d / v₀, τ, h₁]

/-- Explicit four-knot ordinate sequence `![h₀ + d / v₀, τ, τ + d / v₁, h₁ + d / v₁]`. -/
noncomputable def twoZoneKnotsY (v₀ v₁ τ d h₀ h₁ : ℝ) : Fin 4 → ℝ :=
  ![h₀ + d / v₀, τ, τ + d / v₁, h₁ + d / v₁]

/-- When `h₀ < τ - d / v₀`, `0 < d`, `0 < v₀`, and `τ < h₁`, `twoZoneKnotsX` is strictly
increasing. -/
theorem strictMono_twoZoneKnotsX {v₀ τ d h₀ h₁ : ℝ} (hv₀ : 0 < v₀) (hd : 0 < d)
    (hh₀ : h₀ < τ - d / v₀) (hh₁ : τ < h₁) :
    StrictMono (twoZoneKnotsX v₀ τ d h₀ h₁) := by
  have hd_div : 0 < d / v₀ := div_pos hd hv₀
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [twoZoneKnotsX] at hij ⊢ <;> linarith

/-- Exact piecewise-linear representation theorem: on any horizon `[h₀, h₁]` strictly enclosing
`[τ - d / v₀, τ]`, `speedIntegralArrival` for `twoZoneSpeed` equals `pwlMinEval` on
`(twoZoneKnotsX, twoZoneKnotsY)`. -/
theorem speedIntegralArrival_twoZoneSpeed_eq_pwlMinEval {v₀ v₁ τ d h₀ h₁ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hd : 0 < d) (hh₀ : h₀ < τ - d / v₀) (hh₁ : τ < h₁) {t : ℝ}
    (ht : t ∈ Set.Icc h₀ h₁) :
    speedIntegralArrival (twoZoneSpeed v₀ v₁ τ) d t =
      pwlMinEval (twoZoneKnotsX v₀ τ d h₀ h₁) (twoZoneKnotsY v₀ v₁ τ d h₀ h₁) t := by
  have hxs := strictMono_twoZoneKnotsX hv₀ hd hh₀ hh₁
  rw [speedIntegralArrival_twoZoneSpeed hv₀ hv₁ τ hd.le t]
  dsimp only [twoZoneArrivalFormula]
  split_ifs with h1 h2
  · have hhi : t ≤ twoZoneKnotsX v₀ τ d h₀ h₁ (0 : Fin 3).succ := by
      change t ≤ τ - d / v₀; linarith
    rw [pwlMinEval_eq_affine_of_mem_Icc hxs 0 ht.1 hhi]
    change t + d / v₀ = (h₀ + d / v₀) + (τ - (h₀ + d / v₀)) / (τ - d / v₀ - h₀) * (t - h₀)
    rw [show τ - (h₀ + d / v₀) = τ - d / v₀ - h₀ by ring, div_self (by linarith)]; ring
  · rw [pwlMinEval_eq_affine_of_mem_Icc hxs 2 h2 ht.2]
    change t + d / v₁ = (τ + d / v₁) + (h₁ + d / v₁ - (τ + d / v₁)) / (h₁ - τ) * (t - τ)
    rw [show h₁ + d / v₁ - (τ + d / v₁) = h₁ - τ by ring, div_self (by linarith)]; ring
  · push Not at h1 h2
    have hlo : twoZoneKnotsX v₀ τ d h₀ h₁ (1 : Fin 3).castSucc ≤ t := by
      change τ - d / v₀ ≤ t; linarith
    rw [pwlMinEval_eq_affine_of_mem_Icc hxs 1 hlo h2.le]
    change τ + (d - v₀ * (τ - t)) / v₁ =
      τ + (τ + d / v₁ - τ) / (τ - (τ - d / v₀)) * (t - (τ - d / v₀))
    have hv₀_ne := hv₀.ne'; have hv₁_ne := hv₁.ne'; have hd_ne := hd.ne'
    field_simp [hv₀_ne, hv₁_ne, hd_ne]; ring

end Papers.arxiv_2608_10079
