module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14499.Rounding

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalProbability

/-!
# Unweighted `(1 + 1/(e - 1))`-Approximation (Section 2.2)

Formalizes the improved unweighted block analysis from Section 2.2 of Rajiv Raman, Siddhartha
Sarkar, and Jatin Yadav, "Hitting Axis-Parallel Segments with Weighted Points"
(`arXiv:2605.14499`).

## Main definitions

- `initRunSet`, `initRunMass`: sentinel unselected block `B(0)` and its LP mass `x(B(0))`.

## Main results

- `vertLinePhase2Cost_le_unweighted_blocks`: sentinel block decomposition upper bound on a
  vertical line (`main.tex:518-534`).
- `unweighted_condExp_blockCost_le`: Lemma `lem:yi` (`𝔼[Y_i | i selected] ≤ 1 / (e - 1)`).
- `unweighted_line_phase2_expected_cost_le`: per-line expected Phase II bound
  `≤ (1 / (e - 1)) * ∑_{i=1}^m x_i` (`main.tex:577-607`).
- `unweighted_axis_parallel_approx`: Theorem `thm:unwt` (`(1 + 1 / (e - 1))`-approximation).
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set

/-! ### 1. Sentinel Block Decomposition & Tail-Sum Helpers -/

/-- Indices in `Fin m` forming the initial maximal unselected run `B(0)` starting at `0`. -/
def initRunSet {m : ℕ} (sel : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun j => ∀ k : Fin m, k ≤ j → sel k = false

/-- LP mass `x(B(0))` of the initial maximal unselected run `B(0)`. -/
def initRunMass {m : ℕ} (x : Fin m → ℝ) (sel : Fin m → Bool) : ℝ :=
  ∑ j ∈ initRunSet sel, x j

/-- Membership characterization of `initRunSet`. -/
theorem mem_initRunSet {m : ℕ} {sel : Fin m → Bool} {j : Fin m} :
    j ∈ initRunSet sel ↔ ∀ k : Fin m, k ≤ j → sel k = false := by
  simp [initRunSet]

/-- Expansion of `initRunMass` as a finite sum. -/
theorem initRunMass_eq {m : ℕ} (x : Fin m → ℝ) (sel : Fin m → Bool) :
    initRunMass x sel = ∑ j ∈ initRunSet sel, x j := by
  rfl

/-- Deterministic prefix-witness implication for `initRunMass ≥ t`. -/
theorem exists_prefix_of_initRunMass_ge {m : ℕ} {x : Fin m → ℝ} {t : ℝ} (ht : 0 < t) :
    (∀ sel : Fin m → Bool, ¬ t ≤ initRunMass x sel) ∨
      ∃ r₀ : Fin m, t ≤ ∑ i ∈ Finset.Iic r₀, x i ∧
        ∀ sel : Fin m → Bool, t ≤ initRunMass x sel →
          ∀ i ∈ Finset.Iic r₀, sel i = false := by
  let C : Finset (Fin m) := Finset.univ.filter fun r => t ≤ ∑ i ∈ Finset.Iic r, x i
  by_cases hC : C.Nonempty
  · right
    let r₀ := C.min' hC
    have hr₀C : r₀ ∈ C := Finset.min'_mem C hC
    have hr₀mass : t ≤ ∑ i ∈ Finset.Iic r₀, x i := (Finset.mem_filter.mp hr₀C).2
    refine ⟨r₀, hr₀mass, fun sel hmass i hi => ?_⟩
    have hne : (initRunSet sel).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [initRunMass_eq, hempty, Finset.sum_empty] at hmass
      linarith
    let rmax := (initRunSet sel).max' hne
    have hrmax_mem : rmax ∈ initRunSet sel := Finset.max'_mem _ hne
    have hinit_eq : initRunSet sel = Finset.Iic rmax := by
      ext k
      simp only [mem_initRunSet, Finset.mem_Iic]
      constructor
      · intro hk; exact Finset.le_max' _ k (mem_initRunSet.mpr hk)
      · intro hk u huk
        exact (mem_initRunSet.mp hrmax_mem) u (le_trans huk hk)
    have hrmaxC : rmax ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [initRunMass_eq, hinit_eq] at hmass
    have hr₀_le : r₀ ≤ rmax := Finset.min'_le C rmax hrmaxC
    exact (mem_initRunSet.mp hrmax_mem) i (le_trans (Finset.mem_Iic.mp hi) hr₀_le)
  · left
    intro sel hmass
    have hne : (initRunSet sel).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [initRunMass_eq, hempty, Finset.sum_empty] at hmass
      linarith
    let rmax := (initRunSet sel).max' hne
    have hrmax_mem : rmax ∈ initRunSet sel := Finset.max'_mem _ hne
    have hinit_eq : initRunSet sel = Finset.Iic rmax := by
      ext k
      simp only [mem_initRunSet, Finset.mem_Iic]
      constructor
      · intro hk; exact Finset.le_max' _ k (mem_initRunSet.mpr hk)
      · intro hk u huk
        exact (mem_initRunSet.mp hrmax_mem) u (le_trans huk hk)
    have hrmaxC : rmax ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [initRunMass_eq, hinit_eq] at hmass
    exact hC ⟨rmax, hrmaxC⟩

/-- **Deterministic Unweighted Block Decomposition (`main.tex:518-534`)**: on any vertical line
`xv` of an unweighted instance, the Phase II cost is at most
`⌊x(B(0))⌋ + ∑_{i : i selected} ⌊x(B(i))⌋`. -/
theorem vertLinePhase2Cost_le_unweighted_blocks (inst : AxisParallelInstance)
    (hUnwt : ∀ p ∈ inst.points, inst.weight p = 1)
    {x : (ℝ × ℝ) → ℝ} (hx : inst.IsLPFeasible x) (Q₁ : Finset (ℝ × ℝ)) (xv : ℝ) :
    let L := vertLinePts inst.points xv
    let sel : Fin L.length → Bool := fun i => decide (L[i] ∈ Q₁)
    let xl : Fin L.length → ℝ := fun i => x L[i]
    vertLinePhase2Cost inst Q₁ xv ≤
      (⌊initRunMass xl sel⌋₊ : ℝ) +
        ∑ i : Fin L.length, if sel i = true then (⌊upRunMass xl sel i⌋₊ : ℝ) else 0 := by
  classical
  have hx' := (AxisParallelInstance.isLPFeasible_iff inst x).mp hx
  intro L sel xl
  have hxl0 : ∀ j : Fin L.length, 0 ≤ xl j := fun j =>
    (hx'.1 _ (mem_vertLinePts.mp (List.getElem_mem j.isLt)).1).1
  let blockSol (B : Finset (Fin L.length)) : Finset (Fin L.length) :=
    let xb : Fin L.length → ℝ := fun j => if j ∈ B then xl j else 0
    lineSelect xb (Int.fract (∑ j : Fin L.length, xb j))
  have hblockSol_card (B : Finset (Fin L.length)) :
      (blockSol B).card ≤ ⌊∑ j ∈ B, xl j⌋₊ := by
    let xb : Fin L.length → ℝ := fun j => if j ∈ B then xl j else 0
    have hxb0 : ∀ j, 0 ≤ xb j := fun j => by
      dsimp only [xb]; split_ifs
      · exact hxl0 j
      · exact le_rfl
    have hsum_eq : ∑ j : Fin L.length, xb j = ∑ j ∈ B, xl j := by
      simp only [xb, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hc := card_lineSelect_fract_le_floor hxb0
    exact hc.trans_eq (congrArg Nat.floor hsum_eq)
  have hblockSol_hits (B : Finset (Fin L.length)) {l r : Fin L.length} (hlr : l ≤ r)
      (hsub : Finset.Icc l r ⊆ B) (hmass : 1 ≤ ∑ j ∈ Finset.Icc l r, xl j) :
      ∃ j ∈ blockSol B, l ≤ j ∧ j ≤ r := by
    let xb : Fin L.length → ℝ := fun j => if j ∈ B then xl j else 0
    have hfe : 1 ≤ ∑ j ∈ Finset.Icc l r, xb j := by
      refine hmass.trans_eq (Finset.sum_congr rfl fun j hj => ?_)
      simp [xb, hsub hj]
    exact lineSelect_hits_interval hlr hfe (Int.fract (∑ j : Fin L.length, xb j))
  let Q₀ : Finset (Fin L.length) := blockSol (initRunSet sel)
  let Qsel : Finset (Fin L.length) :=
    (Finset.univ.filter fun i : Fin L.length => sel i = true).biUnion fun i =>
      blockSol (upRunSet sel i)
  let Qtot : Finset (Fin L.length) := Q₀ ∪ Qsel
  have hhit : Is1DHittingSet (residualVertIntervals inst Q₁ xv) Qtot := by
    rw [is1DHittingSet_iff]
    intro iv hiv
    obtain ⟨s, hsV, hsx, hsunhit, hSne, rfl⟩ :=
      (mem_residualVertIntervals inst Q₁ xv iv).mp hiv
    let S : Finset (Fin L.length) := Finset.univ.filter fun i => s.contains L[i]
    have hlr : S.min' hSne ≤ S.max' hSne := Finset.min'_le S _ (Finset.max'_mem S hSne)
    have hIcc : Finset.Icc (S.min' hSne) (S.max' hSne) = S := by
      ext i
      simp only [Finset.mem_Icc, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        have hls := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
        have hrs := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
        have hix := (mem_vertLinePts.mp (List.getElem_mem i.isLt)).2
        exact ⟨hsx ▸ hix, le_trans hls.2.1 (vertLinePts_snd_mono h1),
          le_trans (vertLinePts_snd_mono h2) hrs.2.2⟩
      · intro his
        exact ⟨Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩),
          Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩)⟩
    have hmass_ge : 1 ≤ ∑ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne), xl j := by
      have hsum_xl : ∑ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne), xl j =
          segSum inst.points s.contains x := by
        rw [hIcc, segSum_eq_sum_filter]
        have himg : S.image (fun i : Fin L.length => L[i]) =
            inst.points.filter (fun p => s.contains p) := by
          ext p
          simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨(mem_vertLinePts.mp (List.getElem_mem i.isLt)).1, hi⟩
          · rintro ⟨hpP, hps⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp
              (mem_vertLinePts.mpr ⟨hpP, hsx ▸ hps.1⟩)
            exact ⟨⟨i, hi⟩, hps, rfl⟩
        rw [← himg]
        exact (Finset.sum_image (f := x) (g := fun i : Fin L.length => L[i]) fun i _ j _ hij =>
          Fin.ext ((List.Nodup.getElem_inj_iff (nodup_vertLinePts inst.points xv)).mp hij)).symm
      rw [hsum_xl]; exact hx'.2.2 s hsV
    have hall_un : ∀ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne), sel j = false := by
      intro j hj
      have hjS : j ∈ S := hIcc ▸ hj
      have hjs : s.contains L[j] := (Finset.mem_filter.mp hjS).2
      simp only [sel, decide_eq_false_iff_not]
      intro hmem; exact hsunhit L[j] hmem hjs
    let beforeSel : Finset (Fin L.length) :=
      Finset.univ.filter fun k => k < S.min' hSne ∧ sel k = true
    by_cases hb : beforeSel.Nonempty
    · let i₀ := beforeSel.max' hb
      have hi₀_mem := Finset.mem_filter.mp (Finset.max'_mem beforeSel hb)
      have hsub : Finset.Icc (S.min' hSne) (S.max' hSne) ⊆ upRunSet sel i₀ := by
        intro j hj
        rw [mem_upRunSet]
        refine ⟨lt_of_lt_of_le hi₀_mem.2.1 (Finset.mem_Icc.mp hj).1, fun k hik hkj => ?_⟩
        by_cases hkl : k < S.min' hSne
        · by_contra hne
          have hkt : sel k = true := Bool.eq_true_of_not_eq_false hne
          have hk_mem : k ∈ beforeSel := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl, hkt⟩
          exact not_lt_of_ge (Finset.le_max' beforeSel k hk_mem) hik
        · exact hall_un k (Finset.mem_Icc.mpr
            ⟨not_lt.mp hkl, le_trans hkj (Finset.mem_Icc.mp hj).2⟩)
      obtain ⟨j, hj, h1, h2⟩ := hblockSol_hits (upRunSet sel i₀) hlr hsub hmass_ge
      refine ⟨j, Finset.mem_union_right _ ?_, h1, h2⟩
      simp only [Qsel, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i₀, hi₀_mem.2.2, hj⟩
    · have hsub : Finset.Icc (S.min' hSne) (S.max' hSne) ⊆ initRunSet sel := by
        intro j hj
        rw [mem_initRunSet]
        intro k hkj
        by_cases hkl : k < S.min' hSne
        · by_contra hne
          have hkt : sel k = true := Bool.eq_true_of_not_eq_false hne
          exact hb ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl, hkt⟩⟩
        · exact hall_un k (Finset.mem_Icc.mpr
            ⟨not_lt.mp hkl, le_trans hkj (Finset.mem_Icc.mp hj).2⟩)
      obtain ⟨j, hj, h1, h2⟩ := hblockSol_hits (initRunSet sel) hlr hsub hmass_ge
      exact ⟨j, Finset.mem_union_left _ hj, h1, h2⟩
  have hw : ∀ j : Fin L.length, 0 ≤ inst.weight L[j] := fun j =>
    inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem j.isLt)).1
  have hcost_le : vertLinePhase2Cost inst Q₁ xv ≤ ∑ j ∈ Qtot, inst.weight L[j] := by
    rw [vertLinePhase2Cost_eq]
    exact opt1D_le_of_is1DHittingSet hw hhit
  have hsum_w : ∑ j ∈ Qtot, inst.weight L[j] = (Qtot.card : ℝ) := by
    have h1 : ∑ j ∈ Qtot, inst.weight L[j] = ∑ _j ∈ Qtot, (1 : ℝ) :=
      Finset.sum_congr rfl fun j _ =>
        hUnwt _ (mem_vertLinePts.mp (List.getElem_mem j.isLt)).1
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_le : Qtot.card ≤ ⌊initRunMass xl sel⌋₊ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin L.length => sel i = true),
        ⌊upRunMass xl sel i⌋₊ := by
    calc Qtot.card
        ≤ Q₀.card + Qsel.card := Finset.card_union_le Q₀ Qsel
      _ ≤ Q₀.card + ∑ i ∈ Finset.univ.filter (fun i : Fin L.length => sel i = true),
            (blockSol (upRunSet sel i)).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ ⌊initRunMass xl sel⌋₊ +
            ∑ i ∈ Finset.univ.filter (fun i : Fin L.length => sel i = true),
              ⌊upRunMass xl sel i⌋₊ :=
          Nat.add_le_add (hblockSol_card (initRunSet sel))
            (Finset.sum_le_sum fun i _ => by
              rw [upRunMass_eq]; exact hblockSol_card (upRunSet sel i))
  have hcast : (Qtot.card : ℝ) ≤ (⌊initRunMass xl sel⌋₊ : ℝ) +
      ∑ i : Fin L.length, if sel i = true then (⌊upRunMass xl sel i⌋₊ : ℝ) else 0 := by
    have hc : (Qtot.card : ℝ) ≤ (⌊initRunMass xl sel⌋₊ : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin L.length => sel i = true),
          (⌊upRunMass xl sel i⌋₊ : ℝ) := by exact_mod_cast hcard_le
    rwa [Finset.sum_filter] at hc
  exact hcost_le.trans (hsum_w.le.trans hcast)

/-- Finite tail-sum identity for bounded `ℕ`-valued random variables (`main.tex:561`). -/
theorem integral_natCast_eq_sum_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {N : Ω → ℕ} {M : ℕ} (hmeas : Measurable N) (hle : ∀ ω, N ω ≤ M) :
    ∫ ω, (N ω : ℝ) ∂μ = ∑ k ∈ Finset.Icc 1 M, μ.real {ω | k ≤ N ω} := by
  have hpt : ∀ ω, (N ω : ℝ) =
      ∑ k ∈ Finset.Icc 1 M, if k ≤ N ω then (1 : ℝ) else 0 := by
    intro ω
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : (Finset.Icc 1 M).filter (· ≤ N ω) = Finset.Icc 1 (N ω) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := hle ω
      omega
    rw [hflt, Nat.card_Icc]
    simp
  have hfun : (fun ω => (N ω : ℝ)) =
      fun ω => ∑ k ∈ Finset.Icc 1 M, if k ≤ N ω then (1 : ℝ) else 0 := funext hpt
  have hmeas_k (k : ℕ) : MeasurableSet {ω | k ≤ N ω} :=
    hmeas (MeasurableSet.of_discrete (s := {n : ℕ | k ≤ n}))
  rw [hfun, integral_finsetSum _ fun k _ => integrable_ite_const (hmeas_k k) 1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_ite_const (hmeas_k k) 1, mul_one]

/-- Finite geometric tail sum bound: `∑_{k=1}^M e^{-k} ≤ 1 / (e - 1)` (`main.tex:570-572`). -/
theorem sum_exp_neg_nat_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, Real.exp (-(k : ℝ)) ≤ 1 / (Real.exp 1 - 1) := by
  set r : ℝ := Real.exp (-1)
  have hr_pos : 0 < r := Real.exp_pos (-1)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, r ^ k = r * (1 - r ^ n) / (1 - r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      have hne : 1 - r ≠ 0 := ne_of_gt h1mr_pos
      field_simp [hne]
      ring
  have hpow : ∀ k : ℕ, Real.exp (-(k : ℝ)) = r ^ k := fun k => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsum_eq : ∑ k ∈ Finset.Icc 1 M, Real.exp (-(k : ℝ)) = r * (1 - r ^ M) / (1 - r) := by
    rw [Finset.sum_congr rfl fun k _ => hpow k, hgeom M]
  rw [hsum_eq]
  have hle : r * (1 - r ^ M) / (1 - r) ≤ r / (1 - r) := by
    refine div_le_div_of_nonneg_right ?_ h1mr_pos.le
    nlinarith [pow_nonneg hr_pos.le M]
  have htarget : r / (1 - r) = 1 / (Real.exp 1 - 1) := by
    have he1 : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    have he1m : Real.exp 1 - 1 ≠ 0 := ne_of_gt (by linarith [Real.add_one_lt_exp (one_ne_zero)])
    have h1mr_ne : 1 - r ≠ 0 := ne_of_gt h1mr_pos
    have hprod : r * Real.exp 1 = 1 := by
      dsimp only [r]; rw [← Real.exp_add]; simp
    field_simp [h1mr_ne, he1m]
    linarith
  exact hle.trans_eq htarget

/-! ### 2. Lemma `lem:yi`, Per-Line Lemma, and Theorem `thm:unwt` -/

/-- **Lemma `lem:yi` (`main.tex:535-575`), sentinel case `i = 0`**:
`𝔼[⌊x(B(0))⌋] ≤ 1 / (e - 1)`. -/
theorem expected_floor_initRunMass_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {x : Fin m → ℝ}
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) {sel : Fin m → Ω → Bool}
    (hmeas : ∀ j, Measurable (sel j)) (hind : iIndepFun sel μ)
    (hsurv : ∀ j, μ.real {ω | sel j ω = false} = 1 - x j) :
    ∫ ω, (⌊initRunMass x (fun j => sel j ω)⌋₊ : ℝ) ∂μ ≤ 1 / (Real.exp 1 - 1) := by
  let N : Ω → ℕ := fun ω => ⌊initRunMass x (fun j => sel j ω)⌋₊
  have hN_meas : Measurable N :=
    (measurable_of_finite (fun f : Fin m → Bool => ⌊initRunMass x f⌋₊)).comp
      (Measurable.of_eval hmeas)
  have hN_le : ∀ ω, N ω ≤ m := fun ω => by
    refine Nat.floor_le_of_le ?_
    calc initRunMass x (fun j => sel j ω)
        = ∑ j ∈ initRunSet (fun j => sel j ω), x j := initRunMass_eq _ _
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => (hx j).1)).trans (Finset.sum_le_sum fun j _ => (hx j).2)
      _ = (m : ℝ) := by simp
  rw [integral_natCast_eq_sum_tail hN_meas hN_le]
  have htail : ∀ k ∈ Finset.Icc 1 m, μ.real {ω | k ≤ N ω} ≤ Real.exp (-(k : ℝ)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hsub : {ω | k ≤ N ω} ⊆ {ω | (k : ℝ) ≤ initRunMass x (fun j => sel j ω)} := by
      intro ω hω
      exact (Nat.le_floor_iff (Finset.sum_nonneg fun j _ => (hx j).1)).mp hω
    refine (measureReal_mono hsub).trans ?_
    rcases exists_prefix_of_initRunMass_ge (x := x) hk_pos with hnone | ⟨r₀, hmass, hpref⟩
    · have hemp : {ω | (k : ℝ) ≤ initRunMass x (fun j => sel j ω)} = ∅ := by
        ext ω; simp [hnone]
      rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
    · have hsub2 : {ω | (k : ℝ) ≤ initRunMass x (fun j => sel j ω)} ⊆
          ⋂ i ∈ Finset.Iic r₀, sel i ⁻¹' {false} := by
        intro ω hω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
        exact fun i hi => hpref _ hω i hi
      have hfact := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) (Finset.Iic r₀)
        (sets := fun _ => {false}) (fun _ _ => measurableSet_singleton false)
      calc μ.real {ω | (k : ℝ) ≤ initRunMass x (fun j => sel j ω)}
          ≤ μ.real (⋂ i ∈ Finset.Iic r₀, sel i ⁻¹' {false}) := measureReal_mono hsub2
        _ = ∏ i ∈ Finset.Iic r₀, μ.real {ω | sel i ω = false} := by
            rw [Measure.real, hfact, ENNReal.toReal_prod]; rfl
        _ = ∏ i ∈ Finset.Iic r₀, (1 - x i) := Finset.prod_congr rfl fun i _ => hsurv i
        _ ≤ ∏ i ∈ Finset.Iic r₀, Real.exp (-x i) :=
            Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hx i).2)
              (fun i _ => by linarith [Real.add_one_le_exp (-x i)])
        _ = Real.exp (∑ i ∈ Finset.Iic r₀, -x i) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (-(k : ℝ)) := by
            rw [Finset.sum_neg_distrib]; exact Real.exp_le_exp.mpr (neg_le_neg hmass)
  exact (Finset.sum_le_sum htail).trans (sum_exp_neg_nat_le m)

/-- Product-expectation form of Lemma `lem:yi` for any point `i : Fin m`:
`𝔼[1[i selected] * ⌊x(B(i))⌋] ≤ x_i / (e - 1)`. -/
theorem expected_sel_mul_floor_upRunMass_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {x : Fin m → ℝ}
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) {sel : Fin m → Ω → Bool}
    (hmeas : ∀ j, Measurable (sel j)) (hind : iIndepFun sel μ)
    (hsurv : ∀ j, μ.real {ω | sel j ω = false} = 1 - x j) (i : Fin m) :
    ∫ ω, (if sel i ω = true then (⌊upRunMass x (fun j => sel j ω) i⌋₊ : ℝ) else 0) ∂μ ≤
      x i / (Real.exp 1 - 1) := by
  let N : Ω → ℕ := fun ω => ⌊upRunMass x (fun j => sel j ω) i⌋₊
  have hN_le : ∀ ω, N ω ≤ m := fun ω => by
    refine Nat.floor_le_of_le ?_
    calc upRunMass x (fun j => sel j ω) i
        = ∑ j ∈ upRunSet (fun j => sel j ω) i, x j := upRunMass_eq _ _ _
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => (hx j).1)).trans (Finset.sum_le_sum fun j _ => (hx j).2)
      _ = (m : ℝ) := by simp
  let S₁ : Finset (Fin m) := {i}
  let S₂ : Finset (Fin m) := Finset.univ.filter fun j => i < j
  have hSdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [S₁, Finset.mem_singleton] at hj1
    subst hj1
    exact lt_irrefl _ (Finset.mem_filter.mp hj2).2
  let φ₁ : (S₁ → Bool) → Bool := fun f => f ⟨i, Finset.mem_singleton_self i⟩
  let φ₂ : (S₂ → Bool) → ℕ := fun f =>
    ⌊upRunMass x (fun j => if h : j ∈ S₂ then f ⟨j, h⟩ else false) i⌋₊
  have hsel_eq : sel i = φ₁ ∘ (fun ω (j : S₁) => sel j.1 ω) := rfl
  have hN_eq : N = φ₂ ∘ (fun ω (j : S₂) => sel j.1 ω) := by
    funext ω
    dsimp only [N, φ₂, Function.comp]
    congr 1
    exact upRunMass_eq_of_eq_on_gt x _ _ i fun j hij => by
      have hj : j ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      simp [hj]
  have hInd_selN : IndepFun (sel i) N μ := by
    rw [hsel_eq, hN_eq]
    exact (hind.indepFun_finset S₁ S₂ hSdisj hmeas).comp
      (measurable_of_finite φ₁) (measurable_of_finite φ₂)
  have hN_meas : Measurable N := by
    rw [hN_eq]
    exact (measurable_of_finite φ₂).comp (Measurable.of_eval fun j : S₂ => hmeas j.1)
  have hsel_prob : μ.real {ω | sel i ω = true} = x i := by
    have hcompl : {ω | sel i ω = true} = {ω | sel i ω = false}ᶜ := by
      ext ω; simp
    have hm_f : MeasurableSet {ω | sel i ω = false} :=
      (hmeas i) (measurableSet_singleton false)
    rw [hcompl, Measure.real, prob_compl_eq_one_sub hm_f,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have hs := hsurv i
    rw [Measure.real] at hs
    linarith
  have hpt : ∀ ω, (if sel i ω = true then (N ω : ℝ) else 0) =
      ∑ k ∈ Finset.Icc 1 m, if sel i ω = true ∧ k ≤ N ω then (1 : ℝ) else 0 := by
    intro ω
    by_cases hs : sel i ω = true
    · simp only [hs, true_and, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hflt : (Finset.Icc 1 m).filter (· ≤ N ω) = Finset.Icc 1 (N ω) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; have := hN_le ω; omega
      rw [hflt, Nat.card_Icc]; simp
    · simp [hs]
  have hmeas_ev (k : ℕ) : MeasurableSet {ω | sel i ω = true ∧ k ≤ N ω} :=
    ((hmeas i) (measurableSet_singleton true)).inter
      (hN_meas (MeasurableSet.of_discrete (s := {n : ℕ | k ≤ n})))
  have hfun : (fun ω => if sel i ω = true then (N ω : ℝ) else 0) =
      fun ω => ∑ k ∈ Finset.Icc 1 m, if sel i ω = true ∧ k ≤ N ω then (1 : ℝ) else 0 :=
    funext hpt
  rw [hfun, integral_finsetSum _ fun k _ => integrable_ite_const (hmeas_ev k) 1]
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      ∫ ω, (if sel i ω = true ∧ k ≤ N ω then (1 : ℝ) else 0) ∂μ ≤
        x i * Real.exp (-(k : ℝ)) := by
    intro k hk
    rw [integral_ite_const (hmeas_ev k) 1, mul_one]
    have hinter : {ω | sel i ω = true ∧ k ≤ N ω} =
        sel i ⁻¹' {true} ∩ N ⁻¹' {n : ℕ | k ≤ n} := rfl
    have hmul : μ.real {ω | sel i ω = true ∧ k ≤ N ω} =
        μ.real {ω | sel i ω = true} * μ.real {ω | k ≤ N ω} := by
      have h := (indepFun_iff_measure_inter_preimage_eq_mul.mp hInd_selN) {true} {n : ℕ | k ≤ n}
        (measurableSet_singleton true) (MeasurableSet.of_discrete)
      rw [Measure.real, hinter, h, ENNReal.toReal_mul]; rfl
    rw [hmul, hsel_prob]
    refine mul_le_mul_of_nonneg_left ?_ (hx i).1
    have hsurv_exp : ∀ j : Fin m, μ.real {ω | sel j ω = false} ≤ Real.exp (-(1 * x j)) :=
      fun j => by rw [hsurv j, one_mul]; linarith [Real.add_one_le_exp (-x j)]
    have hup := (runMass_bounds_of_indep (r := 1) one_pos hmeas hind hsurv_exp i).2.1
      (k : ℝ) (Nat.cast_nonneg k)
    rw [one_mul] at hup
    have hsub : {ω | k ≤ N ω} ⊆ {ω | (k : ℝ) ≤ upRunMass x (fun j => sel j ω) i} := fun ω hω => by
      have hnn : 0 ≤ upRunMass x (fun j => sel j ω) i := by
        rw [upRunMass_eq]; exact Finset.sum_nonneg fun j _ => (hx j).1
      exact (Nat.le_floor_iff hnn).mp hω
    exact (measureReal_mono hsub).trans hup
  calc ∑ k ∈ Finset.Icc 1 m, ∫ ω, (if sel i ω = true ∧ k ≤ N ω then (1 : ℝ) else 0) ∂μ
      ≤ ∑ k ∈ Finset.Icc 1 m, x i * Real.exp (-(k : ℝ)) := Finset.sum_le_sum hterm
    _ = x i * ∑ k ∈ Finset.Icc 1 m, Real.exp (-(k : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ x i * (1 / (Real.exp 1 - 1)) :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_nat_le m) (hx i).1
    _ = x i / (Real.exp 1 - 1) := by ring

/-- **Lemma `lem:yi` (`main.tex:535-575`), conditional expectation form**:
for every point `i : Fin m`, `𝔼[Y_i | i selected] ≤ 1 / (e - 1)`. -/
theorem unweighted_condExp_blockCost_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {x : Fin m → ℝ}
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) {sel : Fin m → Ω → Bool}
    (hmeas : ∀ j, Measurable (sel j)) (hind : iIndepFun sel μ)
    (hsurv : ∀ j, μ.real {ω | sel j ω = false} = 1 - x j) (i : Fin m) :
    ∫ ω, (⌊upRunMass x (fun j => sel j ω) i⌋₊ : ℝ) ∂(μ[|{ω | sel i ω = true}]) ≤
      1 / (Real.exp 1 - 1) := by
  set A : Set Ω := {ω | sel i ω = true}
  have hAm : MeasurableSet A := (hmeas i) (measurableSet_singleton true)
  have hA_prob : μ.real A = x i := by
    have hcompl : A = {ω | sel i ω = false}ᶜ := by ext ω; simp [A]
    have hm_f : MeasurableSet {ω | sel i ω = false} :=
      (hmeas i) (measurableSet_singleton false)
    rw [hcompl, Measure.real, prob_compl_eq_one_sub hm_f,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have hs := hsurv i
    rw [Measure.real] at hs
    linarith
  have he_pos : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  by_cases hxi : x i = 0
  · have hμA : μ A = 0 := by
      have h0 : (μ A).toReal = 0 := hA_prob.trans hxi
      exact (ENNReal.toReal_eq_zero_iff (μ A)).mp h0 |>.resolve_right (measure_ne_top μ A)
    have hcond0 : μ[|A] = 0 := by simp [ProbabilityTheory.cond, hμA]
    rw [hcond0, integral_zero_measure]
    positivity
  · have hxi_pos : 0 < x i := lt_of_le_of_ne (hx i).1 (Ne.symm hxi)
    have hmul := expected_sel_mul_floor_upRunMass_le hx hmeas hind hsurv i
    have hint_eq : ∫ ω in A, (⌊upRunMass x (fun j => sel j ω) i⌋₊ : ℝ) ∂μ =
        ∫ ω, (if sel i ω = true then (⌊upRunMass x (fun j => sel j ω) i⌋₊ : ℝ) else 0) ∂μ := by
      rw [← integral_indicator hAm]
      congr 1; funext ω; simp [Set.indicator_apply, A]
    have hcond_int : ∫ ω, (⌊upRunMass x (fun j => sel j ω) i⌋₊ : ℝ) ∂(μ[|A]) =
        (x i)⁻¹ * ∫ ω in A, (⌊upRunMass x (fun j => sel j ω) i⌋₊ : ℝ) ∂μ := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        ← Measure.real, hA_prob]
    rw [hcond_int, hint_eq]
    calc (x i)⁻¹ * ∫ ω,
            (if sel i ω = true then (⌊upRunMass x (fun j => sel j ω) i⌋₊ : ℝ) else 0) ∂μ
        ≤ (x i)⁻¹ * (x i / (Real.exp 1 - 1)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hxi_pos.le)
      _ = 1 / (Real.exp 1 - 1) := by field_simp [hxi]

/-- **Unweighted Per-Line Lemma (`main.tex:577-607`)**: for every vertical line `xv` of an
unweighted instance, `𝔼[cost(Phase II on xv)] ≤ (1 / (e - 1)) * ∑_{p ∈ P, p.1 = xv} x p`. -/
theorem unweighted_line_phase2_expected_cost_le (inst : AxisParallelInstance)
    (hUnwt : ∀ p ∈ inst.points, inst.weight p = 1)
    {x : (ℝ × ℝ) → ℝ} (hx : inst.IsLPFeasible x) (xv : ℝ) :
    ∫ ω, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv
        ∂(piUnitUniform (horY inst.points)) ≤
      (1 / (Real.exp 1 - 1)) * ∑ p ∈ inst.points with p.1 = xv, x p := by
  classical
  have hx' := (AxisParallelInstance.isLPFeasible_iff inst x).mp hx
  let Ω := horY inst.points → ℝ
  let μ : Measure Ω := piUnitUniform (horY inst.points)
  let L := vertLinePts inst.points xv
  let xl : Fin L.length → ℝ := fun i => x L[i]
  have hxl : ∀ i, 0 ≤ xl i ∧ xl i ≤ 1 := fun i =>
    hx'.1 _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
  have hsum_xl : ∑ i : Fin L.length, xl i = ∑ p ∈ inst.points with p.1 = xv, x p := by
    have himg : (Finset.univ : Finset (Fin L.length)).image (fun i => L[i]) =
        inst.points.filter (fun p => p.1 = xv) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩; exact mem_vertLinePts.mp (List.getElem_mem i.isLt)
      · intro hp
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (mem_vertLinePts.mpr hp)
        exact ⟨⟨i, hi⟩, heq⟩
    rw [← himg]
    exact (Finset.sum_image (f := x) (g := fun i : Fin L.length => L[i]) fun i _ j _ hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff (nodup_vertLinePts inst.points xv)).mp hij)).symm
  by_cases hhasSeg : ∃ s ∈ inst.vertSegs, s.x = xv
  · obtain ⟨s₀, hs₀V, hs₀x⟩ := hhasSeg
    have hmass_ge1 : 1 ≤ ∑ i : Fin L.length, xl i := by
      rw [hsum_xl]
      have hseg := hx'.2.2 s₀ hs₀V
      rw [segSum_eq_sum_filter] at hseg
      refine hseg.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
        (hx'.1 p (Finset.mem_filter.mp hp).1).1))
      intro p hp
      obtain ⟨hpP, hps⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpP, hs₀x ▸ hps.1⟩
    have hL_pos : 0 < L.length := by
      by_contra h0
      have hlen0 : L.length = 0 := Nat.eq_zero_of_not_pos h0
      have : ∑ i : Fin L.length, xl i = 0 := by
        rw [Finset.sum_eq_zero]; intro i; exact absurd i.isLt (by omega)
      linarith
    let T : Finset (Fin L.length) := Finset.univ.filter fun j => 1 ≤ ∑ k ∈ Finset.Ici j, xl k
    have hTne : T.Nonempty := by
      refine ⟨⟨0, hL_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hIci : Finset.Ici (⟨0, hL_pos⟩ : Fin L.length) = Finset.univ := by
        ext j; simp [Fin.le_iff_val_le_val]
      rwa [hIci]
    let t : Fin L.length := T.max' hTne
    have ht_mass : 1 ≤ ∑ k ∈ Finset.Ici t, xl k :=
      (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
    have hzero_above (i : Fin L.length) (hit : t ≤ i) (sel : Fin L.length → Bool) :
        ⌊upRunMass xl sel i⌋₊ = 0 := by
      refine Nat.floor_eq_zero.mpr ?_
      have hsub : upRunSet sel i ⊆ Finset.Ioi i := fun j hj =>
        Finset.mem_Ioi.mpr (mem_upRunSet.mp hj).1
      have hle_tail : upRunMass xl sel i ≤ ∑ k ∈ Finset.Ioi i, xl k := by
        rw [upRunMass_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (hxl k).1
      by_cases hlast : i.val + 1 < L.length
      · let i1 : Fin L.length := ⟨i.val + 1, hlast⟩
        have hIoi_eq : Finset.Ioi i = Finset.Ici i1 := by
          ext k; simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def,
            Fin.le_iff_val_le_val, i1]; omega
        have hi1_gt : t < i1 := lt_of_le_of_lt hit (by simp [Fin.lt_def, i1])
        have hi1_notT : i1 ∉ T := fun hmem => not_lt_of_ge (Finset.le_max' T i1 hmem) hi1_gt
        have hlt1 : ∑ k ∈ Finset.Ici i1, xl k < 1 := by
          by_contra hge
          push Not at hge
          exact hi1_notT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        linarith [hIoi_eq ▸ hle_tail]
      · have hemp : Finset.Ioi i = ∅ := by
          ext k; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, Fin.lt_def]
          omega
        rw [hemp, Finset.sum_empty] at hle_tail
        linarith
    obtain ⟨hm, hind, hsurv⟩ := vertLine_phase1_indep inst.points hx'.1 xv
    let sel : Fin L.length → Ω → Bool := fun i ω => decide (L[i] ∈ phase1Select inst.points x ω)
    let U : Ω → ℝ := fun ω =>
      (⌊initRunMass xl (fun j => sel j ω)⌋₊ : ℝ) +
        ∑ i ∈ Finset.Iio t,
          if sel i ω = true then (⌊upRunMass xl (fun j => sel j ω) i⌋₊ : ℝ) else 0
    have hle_U : ∀ ω, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ≤ U ω := fun ω => by
      have hb := vertLinePhase2Cost_le_unweighted_blocks inst hUnwt hx
        (phase1Select inst.points x ω) xv
      refine hb.trans_eq ?_
      dsimp only [U]
      congr 1
      have hsplit : (Finset.univ : Finset (Fin L.length)) = Finset.Iio t ∪ Finset.Ici t := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici,
          true_iff]; exact lt_or_ge i t
      have hdisj : Disjoint (Finset.Iio t) (Finset.Ici t) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        exact not_le_of_gt (Finset.mem_Iio.mp hi1) (Finset.mem_Ici.mp hi2)
      rw [hsplit, Finset.sum_union hdisj]
      have hz : ∑ i ∈ Finset.Ici t,
          (if sel i ω = true then (⌊upRunMass xl (fun j => sel j ω) i⌋₊ : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [hzero_above i (Finset.mem_Ici.mp hi)]
        simp
      rw [hz, add_zero]
    have hmeas_lhs : Measurable
        (fun ω => vertLinePhase2Cost inst (phase1Select inst.points x ω) xv) :=
      measurable_comp_phase1Select inst.points x fun Q₁ => vertLinePhase2Cost inst Q₁ xv
    have hint_lhs : Integrable
        (fun ω => vertLinePhase2Cost inst (phase1Select inst.points x ω) xv) μ := by
      refine Integrable.of_bound hmeas_lhs.aestronglyMeasurable (L.length : ℝ)
        (Filter.Eventually.of_forall fun ω => ?_)
      have hnn : 0 ≤ vertLinePhase2Cost inst (phase1Select inst.points x ω) xv := by
        obtain ⟨Q, _, hQ⟩ := exists_opt1D
          (residualVertIntervals inst (phase1Select inst.points x ω) xv)
          (fun i => inst.weight L[i])
          (fun i => inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1)
          (residualVertIntervals_valid inst _ xv)
        rw [vertLinePhase2Cost_eq, ← hQ]
        exact Finset.sum_nonneg fun i _ =>
          inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
      have hle_len : vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ≤
          (L.length : ℝ) := by
        have hhit : Is1DHittingSet (residualVertIntervals inst (phase1Select inst.points x ω) xv)
            Finset.univ := by
          rw [is1DHittingSet_iff]
          intro iv hiv; exact ⟨iv.1, Finset.mem_univ _, le_rfl,
            residualVertIntervals_valid inst _ xv iv hiv⟩
        have hle := opt1D_le_of_is1DHittingSet
          (fun i => inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1) hhit
        have h1 : ∑ i : Fin L.length, inst.weight L[i] = (L.length : ℝ) := by
          have hc : ∑ i : Fin L.length, inst.weight L[i] = ∑ _i : Fin L.length, (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ =>
              hUnwt _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
          rw [hc]; simp
        rw [vertLinePhase2Cost_eq]
        exact hle.trans_eq h1
      rwa [Real.norm_of_nonneg hnn]
    have hint_0 : Integrable (fun ω => (⌊initRunMass xl (fun j => sel j ω)⌋₊ : ℝ)) μ := by
      have hm0 : Measurable (fun ω => (⌊initRunMass xl (fun j => sel j ω)⌋₊ : ℝ)) :=
        (measurable_of_finite (fun f : Fin L.length → Bool => (⌊initRunMass xl f⌋₊ : ℝ))).comp
          (Measurable.of_eval hm)
      refine Integrable.of_bound hm0.aestronglyMeasurable (L.length : ℝ)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hbound : initRunMass xl (fun j => sel j ω) ≤ (L.length : ℝ) := by
        calc initRunMass xl (fun j => sel j ω)
            = ∑ j ∈ initRunSet (fun j => sel j ω), xl j := initRunMass_eq _ _
          _ ≤ ∑ _j : Fin L.length, (1 : ℝ) :=
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun j _ _ => (hxl j).1)).trans (Finset.sum_le_sum fun j _ => (hxl j).2)
          _ = (L.length : ℝ) := by simp
      exact_mod_cast Nat.floor_le_of_le hbound
    have hint_i (i : Fin L.length) : Integrable
        (fun ω => if sel i ω = true then (⌊upRunMass xl (fun j => sel j ω) i⌋₊ : ℝ) else 0) μ := by
      have hmi : Measurable (fun ω =>
          if sel i ω = true then (⌊upRunMass xl (fun j => sel j ω) i⌋₊ : ℝ) else 0) :=
        (measurable_of_finite (fun f : Fin L.length → Bool =>
          if f i = true then (⌊upRunMass xl f i⌋₊ : ℝ) else 0)).comp (Measurable.of_eval hm)
      refine Integrable.of_bound hmi.aestronglyMeasurable (L.length : ℝ)
        (Filter.Eventually.of_forall fun ω => ?_)
      split_ifs
      · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        have hbound : upRunMass xl (fun j => sel j ω) i ≤ (L.length : ℝ) := by
          calc upRunMass xl (fun j => sel j ω) i
              = ∑ j ∈ upRunSet (fun j => sel j ω) i, xl j := upRunMass_eq _ _ _
            _ ≤ ∑ _j : Fin L.length, (1 : ℝ) :=
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun j _ _ => (hxl j).1)).trans (Finset.sum_le_sum fun j _ => (hxl j).2)
            _ = (L.length : ℝ) := by simp
        exact_mod_cast Nat.floor_le_of_le hbound
      · simp
    have hEU : ∫ ω, U ω ∂μ ≤ (1 / (Real.exp 1 - 1)) * ∑ i : Fin L.length, xl i := by
      change ∫ ω, ((⌊initRunMass xl (fun j => sel j ω)⌋₊ : ℝ) + _) ∂μ ≤ _
      rw [integral_add hint_0 (integrable_finsetSum _ fun i _ => hint_i i),
        integral_finsetSum _ fun i _ => hint_i i]
      have h0 := expected_floor_initRunMass_le hxl hm hind hsurv
      have hi : ∑ i ∈ Finset.Iio t, ∫ ω,
            (if sel i ω = true then (⌊upRunMass xl (fun j => sel j ω) i⌋₊ : ℝ) else 0) ∂μ ≤
          ∑ i ∈ Finset.Iio t, xl i / (Real.exp 1 - 1) :=
        Finset.sum_le_sum fun i _ => expected_sel_mul_floor_upRunMass_le hxl hm hind hsurv i
      have hsum_split : ∑ i : Fin L.length, xl i =
          (∑ i ∈ Finset.Iio t, xl i) + ∑ i ∈ Finset.Ici t, xl i := by
        have hsplit : (Finset.univ : Finset (Fin L.length)) = Finset.Iio t ∪ Finset.Ici t := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici,
            true_iff]; exact lt_or_ge i t
        have hdisj : Disjoint (Finset.Iio t) (Finset.Ici t) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          exact not_le_of_gt (Finset.mem_Iio.mp hi1) (Finset.mem_Ici.mp hi2)
        rw [hsplit, Finset.sum_union hdisj]
      have he_pos : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
      have hfactor : ∑ i ∈ Finset.Iio t, xl i / (Real.exp 1 - 1) =
          (1 / (Real.exp 1 - 1)) * ∑ i ∈ Finset.Iio t, xl i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have hcomb : 1 / (Real.exp 1 - 1) + (1 / (Real.exp 1 - 1)) * ∑ i ∈ Finset.Iio t, xl i ≤
          (1 / (Real.exp 1 - 1)) * ∑ i : Fin L.length, xl i := by
        rw [hsum_split]
        have h1 : 1 + ∑ i ∈ Finset.Iio t, xl i ≤
            (∑ i ∈ Finset.Iio t, xl i) + ∑ i ∈ Finset.Ici t, xl i := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (Real.exp 1 - 1))
        linarith
      linarith
    rw [← hsum_xl]
    exact (integral_mono hint_lhs (hint_0.add (integrable_finsetSum _ fun i _ => hint_i i))
      hle_U).trans hEU
  · push Not at hhasSeg
    have hzero : ∀ ω, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv = 0 := fun ω => by
      have hemp : residualVertIntervals inst (phase1Select inst.points x ω) xv = ∅ := by
        ext iv
        rw [mem_residualVertIntervals]
        simp only [Finset.notMem_empty, iff_false]
        rintro ⟨s, hsV, hsx, -⟩
        exact hhasSeg s hsV hsx
      rw [vertLinePhase2Cost_eq, hemp]
      exact opt1D_empty fun i =>
        inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
    simp only [hzero, integral_zero]
    have he_pos : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun p hp => (hx'.1 p (Finset.mem_filter.mp hp).1).1)

/-- **Theorem `thm:unwt` (`main.tex:164-172`, proof `main.tex:609-627`)**:
there is a randomized `(1 + 1 / (e - 1))`-approximation algorithm for the unweighted Hitting Set
problem on axis-parallel segments. -/
theorem unweighted_axis_parallel_approx (inst : AxisParallelInstance)
    (hUnwt : ∀ p ∈ inst.points, inst.weight p = 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (alg : Ω → Finset (ℝ × ℝ)),
      (∀ ω, inst.IsHittingSet (alg ω)) ∧
      Integrable (fun ω => inst.setWeight (alg ω)) μ ∧
      (∫ ω, inst.setWeight (alg ω) ∂μ) ≤ (1 + 1 / (Real.exp 1 - 1)) * inst.lpOpt ∧
      (∫ ω, inst.setWeight (alg ω) ∂μ) ≤ (1 + 1 / (Real.exp 1 - 1)) * inst.optCost := by
  classical
  obtain ⟨x, hx, hxlp⟩ := inst.exists_lpOpt
  have hx' := (AxisParallelInstance.isLPFeasible_iff inst x).mp hx
  let Ω := horY inst.points → ℝ
  let μ : Measure Ω := piUnitUniform (horY inst.points)
  let alg : Ω → Finset (ℝ × ℝ) := twoPhaseSelect inst x
  have hvalid : ∀ ω, inst.IsHittingSet (alg ω) := fun ω => twoPhaseSelect_isHittingSet inst hx ω
  have hmeas_alg : Measurable (fun ω => inst.setWeight (alg ω)) := by
    have heq : (fun ω => inst.setWeight (alg ω)) =
        fun ω => inst.setWeight (phase1Select inst.points x ω ∪
          phase2Select inst (phase1Select inst.points x ω)) := by
      funext ω; simp only [alg, twoPhaseSelect_eq]
    rw [heq]
    exact measurable_comp_phase1Select inst.points x
      (fun Q₁ => inst.setWeight (Q₁ ∪ phase2Select inst Q₁))
  have hint_alg : Integrable (fun ω => inst.setWeight (alg ω)) μ :=
    Integrable.of_bound hmeas_alg.aestronglyMeasurable (inst.setWeight inst.points)
      (Filter.Eventually.of_forall fun ω => by
        have hsub := ((AxisParallelInstance.isHittingSet_iff _ _).mp (hvalid ω)).1
        rw [Real.norm_of_nonneg (inst.setWeight_nonneg hsub)]
        exact inst.setWeight_mono hsub (Finset.Subset.refl _))
  have hint_ph1 : Integrable (fun ω => inst.setWeight (phase1Select inst.points x ω)) μ :=
    Integrable.of_bound
      (measurable_comp_phase1Select inst.points x inst.setWeight).aestronglyMeasurable
      (inst.setWeight inst.points)
      (Filter.Eventually.of_forall fun ω => by
        have hsub := phase1Select_subset inst.points x ω
        rw [Real.norm_of_nonneg (inst.setWeight_nonneg hsub)]
        exact inst.setWeight_mono hsub (Finset.Subset.refl _))
  have hint_line (xv : ℝ) : Integrable
      (fun ω => vertLinePhase2Cost inst (phase1Select inst.points x ω) xv) μ := by
    have hml := measurable_comp_phase1Select inst.points x fun Q₁ => vertLinePhase2Cost inst Q₁ xv
    refine Integrable.of_bound hml.aestronglyMeasurable ((vertLinePts inst.points xv).length : ℝ)
      (Filter.Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ vertLinePhase2Cost inst (phase1Select inst.points x ω) xv := by
      obtain ⟨Q, _, hQ⟩ := exists_opt1D
        (residualVertIntervals inst (phase1Select inst.points x ω) xv)
        (fun i => inst.weight (vertLinePts inst.points xv)[i])
        (fun i => inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1)
        (residualVertIntervals_valid inst _ xv)
      rw [vertLinePhase2Cost_eq, ← hQ]
      exact Finset.sum_nonneg fun i _ =>
        inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
    have hle_len : vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ≤
        ((vertLinePts inst.points xv).length : ℝ) := by
      have hhit : Is1DHittingSet (residualVertIntervals inst (phase1Select inst.points x ω) xv)
          Finset.univ := by
        rw [is1DHittingSet_iff]
        intro iv hiv; exact ⟨iv.1, Finset.mem_univ _, le_rfl,
          residualVertIntervals_valid inst _ xv iv hiv⟩
      have hle := opt1D_le_of_is1DHittingSet
        (fun i => inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1) hhit
      have h1 : ∑ i : Fin (vertLinePts inst.points xv).length,
          inst.weight (vertLinePts inst.points xv)[i] =
          ((vertLinePts inst.points xv).length : ℝ) := by
        have hc : ∑ i : Fin (vertLinePts inst.points xv).length,
            inst.weight (vertLinePts inst.points xv)[i] =
            ∑ _i : Fin (vertLinePts inst.points xv).length, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ =>
            hUnwt _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
        rw [hc]; simp
      rw [vertLinePhase2Cost_eq]
      exact hle.trans_eq h1
    rwa [Real.norm_of_nonneg hnn]
  have hint_ph2 : Integrable (fun ω =>
      ∑ xv ∈ vertX inst.points, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv) μ :=
    integrable_finsetSum _ fun xv _ => hint_line xv
  have hle_U : ∀ ω, inst.setWeight (alg ω) ≤
      inst.setWeight (phase1Select inst.points x ω) +
        ∑ xv ∈ vertX inst.points, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv :=
    fun ω => by
      dsimp only [alg]; rw [twoPhaseSelect_eq]
      exact (inst.setWeight_union_le (phase1Select_subset inst.points x ω)).trans
        (add_le_add le_rfl (setWeight_phase2Select_le inst _))
  have hEU : ∫ ω, (inst.setWeight (phase1Select inst.points x ω) +
      ∑ xv ∈ vertX inst.points, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv) ∂μ ≤
      (1 + 1 / (Real.exp 1 - 1)) * inst.lpValue x := by
    rw [integral_add hint_ph1 hint_ph2, integral_finsetSum _ fun xv _ => hint_line xv]
    have hph1_eq : ∫ ω, inst.setWeight (phase1Select inst.points x ω) ∂μ = inst.lpValue x := by
      rw [AxisParallelInstance.lpValue_eq]
      simpa only [AxisParallelInstance.setWeight_eq] using
        phase1_expected_cost_eq_lp inst.points inst.weight hx'.1
    have hph2_le : ∑ xv ∈ vertX inst.points,
        ∫ ω, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ∂μ ≤
        (1 / (Real.exp 1 - 1)) * inst.lpValue x := by
      calc ∑ xv ∈ vertX inst.points,
            ∫ ω, vertLinePhase2Cost inst (phase1Select inst.points x ω) xv ∂μ
          ≤ ∑ xv ∈ vertX inst.points,
              (1 / (Real.exp 1 - 1)) * ∑ p ∈ inst.points with p.1 = xv, x p :=
            Finset.sum_le_sum fun xv _ =>
              unweighted_line_phase2_expected_cost_le inst hUnwt hx xv
        _ = (1 / (Real.exp 1 - 1)) *
              ∑ xv ∈ vertX inst.points, ∑ p ∈ inst.points with p.1 = xv, x p :=
            (Finset.mul_sum _ _ _).symm
        _ = (1 / (Real.exp 1 - 1)) * ∑ p ∈ inst.points, x p := by
            rw [sum_vertX_fiberwise]
        _ = (1 / (Real.exp 1 - 1)) * inst.lpValue x := by
            rw [AxisParallelInstance.lpValue_eq]
            congr 1; refine Finset.sum_congr rfl fun p hp => by rw [hUnwt p hp, one_mul]
    linarith
  have hEalg : ∫ ω, inst.setWeight (alg ω) ∂μ ≤ (1 + 1 / (Real.exp 1 - 1)) * inst.lpOpt := by
    rw [← hxlp]
    exact (integral_mono hint_alg (hint_ph1.add hint_ph2) hle_U).trans hEU
  have he_pos : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hratio_nn : (0 : ℝ) ≤ 1 + 1 / (Real.exp 1 - 1) := by positivity
  exact ⟨Ω, inferInstance, μ, inferInstance, alg, hvalid, hint_alg, hEalg,
    hEalg.trans (mul_le_mul_of_nonneg_left inst.lpOpt_le_optCost hratio_nn)⟩

end Papers.arxiv_2605_14499
