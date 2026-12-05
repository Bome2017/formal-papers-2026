module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Tardón, Pablo Martín-Santamaría,
   "Proliferating series by Jean Barraqué: a study and classification in mathematical terms",
   arXiv:2601.22176 (v1), https://arxiv.org/abs/2601.22176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22176.Classification
public import Papers.arxiv_2601_22176.Defs
public import Papers.arxiv_2601_22176.PrimesInversion
public import Papers.arxiv_2601_22176.RetrogradeInversion
import Mathlib.Tactic.IntervalCases

/-!
# Concrete Examples, Dodecaphonic Classification, and Errata

Formal verification of all concrete musical and mathematical examples, the complete dodecaphonic
(`n = 12`, `t = 0`) retrograde-inversion classification of Figure 7, the explicit `R` (`t = n / 2`)
corollary, and formal disproofs and repairs for the two minor errata identified in
`arXiv:2601.22176v1`:

* Figure 1 (Section 3): Webern Symphony Op. 21 and String Quartet Op. 28, giving cycle
  `(0 1 5 9)`, cycle structure `[{4}, {8}]`, and order `8`.
* Figure 2 (Section 3.1 / 4.3.2): Barraqué's *...Au Delà du Hasard* under `RI` with `t = 6`,
  giving cycle structure `[{2}, {2}, {8}]` and order `8`.
* Figure 3 (Section 4.3): `n = 7`, `A = [0, 3, 4, 2, 1, 6, 5]` under `RI` (`t = 2`) and
  `B = [4, 3, 1, 0, 5, 6, 2]` under `IR` (`t' = 5`), giving `[{1}, {1}, {5}]` and central cycle
  of length `5`.
* Section 4.3.1–4.3.4 illustrative examples (`n = 24, 12, 9, 15`).
* Section 4.4.2 explicit corollary characterizing `ppR (n / 2)` via `IsRIStructureEvenOdd`.
* Figure 7 (`fig:Classification`): exact enumeration of all 16 obtainable `RI` cycle structures
  of order `> 2` for `n = 12, t = 0`, verification of the 15 accurate base series, disproof of
  the duplicated printed Row 5 series, and a repaired base series realizing `[{4}, {4}, {4}]`.
* Section 4.3.1 (`SeriesProliferantes2.tex:326`) disproof showing that for even `n` and even `t`,
  a note and its inverse can share a cycle (clarifying the literal prose slip for odd `t`).
-/

namespace Papers.arxiv_2601_22176

public section

open Equiv Equiv.Perm

/-! ### Helpers for constructing concrete finite series and computing cycle types -/

private def mkSeries12 (f g : Fin 12 → Fin 12)
    (hfg : ∀ x : Fin 12, g (f x) = x) (hgf : ∀ x : Fin 12, f (g x) = x) : Series 12 where
  toFun := f
  invFun := g
  left_inv := hfg
  right_inv := hgf

private def mkSeries7 (f g : Fin 7 → Fin 7)
    (hfg : ∀ x : Fin 7, g (f x) = x) (hgf : ∀ x : Fin 7, f (g x) = x) : Series 7 where
  toFun := f
  invFun := g
  left_inv := hfg
  right_inv := hgf

private def orbitMinAux {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) :
    ℕ → Fin (n + 1) → Fin (n + 1) → Fin (n + 1)
  | 0, _, best => best
  | k + 1, cur, best => orbitMinAux f k (f cur) (min best (f cur))

private def orbitMin {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) (x : Fin (n + 1)) : Fin (n + 1) :=
  orbitMinAux f n x x

private lemma orbitMinAux_le {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) :
    ∀ (k : ℕ) (cur best : Fin (n + 1)),
      orbitMinAux f k cur best ≤ best ∧
        ∀ j, 1 ≤ j → j ≤ k → orbitMinAux f k cur best ≤ f^[j] cur
  | 0, _, _ => ⟨le_rfl, fun _ hj1 hj0 => by omega⟩
  | k + 1, cur, best => by
    obtain ⟨h1, h2⟩ := orbitMinAux_le f k (f cur) (min best (f cur))
    refine ⟨h1.trans (min_le_left _ _), fun j hj1 hjk => ?_⟩
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero =>
        simpa [orbitMinAux, Function.iterate_one] using h1.trans (min_le_right _ _)
      | succ j'' =>
        change orbitMinAux f k (f cur) (min best (f cur)) ≤ f^[j'' + 2] cur
        have hstep := h2 (j'' + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_of_succ_le_succ hjk)
        simpa [Function.iterate_succ_apply] using hstep

private lemma orbitMinAux_mem {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) :
    ∀ (k : ℕ) (cur best : Fin (n + 1)),
      orbitMinAux f k cur best = best ∨
        ∃ j, 1 ≤ j ∧ j ≤ k ∧ orbitMinAux f k cur best = f^[j] cur
  | 0, _, _ => Or.inl rfl
  | k + 1, cur, best => by
    simp only [orbitMinAux]
    rcases orbitMinAux_mem f k (f cur) (min best (f cur)) with h | ⟨j, _, hjk, hj⟩
    · rw [h]
      rcases min_cases best (f cur) with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Or.inl hm
      · exact Or.inr ⟨1, le_rfl, Nat.succ_le_succ (Nat.zero_le k), by simpa using hm⟩
    · refine Or.inr ⟨j + 1, Nat.succ_le_succ (Nat.zero_le j), Nat.succ_le_succ hjk, ?_⟩
      simpa [Function.iterate_succ_apply] using hj

private lemma orbitMin_sameCycle {n : ℕ} (σ : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    σ.SameCycle x (orbitMin σ x) := by
  rcases orbitMinAux_mem σ n x x with h | ⟨j, _, _, hj⟩
  · rw [orbitMin, h]
  · rw [orbitMin, hj]
    exact ⟨(j : ℤ), by simp [zpow_natCast, Equiv.Perm.coe_pow]⟩

private lemma orbitMin_le_of_sameCycle {n : ℕ} (σ : Perm (Fin (n + 1))) {x y : Fin (n + 1)}
    (hxy : σ.SameCycle x y) : orbitMin σ x ≤ y := by
  have hper : Function.minimalPeriod σ x ≤ n + 1 := by
    have hle : Function.minimalPeriod σ x ≤ Fintype.card (Fin (n + 1)) := by
      have hcard :
          (Finset.image (fun j : Fin (Function.minimalPeriod σ x) => σ^[j.1] x)
            Finset.univ).card ≤ Fintype.card (Fin (n + 1)) := Finset.card_le_univ _
      rw [Finset.card_image_of_injective] at hcard
      · simpa using hcard
      · intro a b hab
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.isLt b.isLt hab)
    simpa using hle
  obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
  have hmod : σ^[k % Function.minimalPeriod σ x] x = y := by
    rw [Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hk]
  have hpos : 0 < Function.minimalPeriod σ x := by
    refine Function.minimalPeriod_pos_of_mem_periodicPts ?_
    exact ⟨orderOf σ, orderOf_pos σ, by
      change (σ ^ orderOf σ) x = x
      simp [pow_orderOf_eq_one]⟩
  have hlt : k % Function.minimalPeriod σ x < n + 1 :=
    (Nat.mod_lt k hpos).trans_le hper
  have hle_n : k % Function.minimalPeriod σ x ≤ n := Nat.lt_succ_iff.mp hlt
  have hstep : orbitMinAux σ n x x ≤ σ^[k % Function.minimalPeriod σ x] x := by
    rcases Nat.eq_zero_or_pos (k % Function.minimalPeriod σ x) with h0 | hp
    · rw [h0]
      simpa using (orbitMinAux_le σ n x x).1
    · exact (orbitMinAux_le σ n x x).2 _ hp hle_n
  rw [hmod] at hstep
  exact hstep

private lemma orbitMin_eq_iff_sameCycle {n : ℕ} (σ : Perm (Fin (n + 1))) (x y : Fin (n + 1)) :
    σ.SameCycle x y ↔ orbitMin σ x = orbitMin σ y := by
  constructor
  · intro hxy
    exact le_antisymm
      (orbitMin_le_of_sameCycle σ (hxy.trans (orbitMin_sameCycle σ y)))
      (orbitMin_le_of_sameCycle σ (hxy.symm.trans (orbitMin_sameCycle σ x)))
  · intro heq
    have hx := orbitMin_sameCycle σ x
    have hy := orbitMin_sameCycle σ y
    rw [heq] at hx
    exact hx.trans hy.symm

private def orbitCycleType {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) : Multiset ℕ :=
  (Finset.univ.image (orbitMin f)).val.map fun c =>
    (Finset.univ.filter fun x => orbitMin f x = c).card

private lemma fullCycleType_fin_eq {n : ℕ} (σ : Perm (Fin (n + 1))) (μ : Multiset ℕ)
    (h : orbitCycleType σ = μ) : σ.fullCycleType = μ := by
  rw [Equiv.Perm.fullCycleType_eq_map_card_filter σ (orbitMin σ)
    (orbitMin_eq_iff_sameCycle σ), ← h]
  unfold orbitCycleType
  congr 1
  · ext c
    congr 1
    ext x
    simp
  · exact congrArg Finset.val (by ext c; simp)

private def ppRIExplicit {n : ℕ} (t : ZMod (n + 1)) (s : Series (n + 1)) : Perm (Fin (n + 1)) where
  toFun := fun x : ZMod (n + 1) => -(s (Fin.rev (s.symm x))) + t
  invFun := fun x : ZMod (n + 1) => s (Fin.rev (s.symm (-x + t)))
  left_inv := fun x : ZMod (n + 1) => by
    have hring : -(-(s (Fin.rev (s.symm x))) + t) + t = s (Fin.rev (s.symm x)) := by ring
    dsimp only
    rw [hring, Equiv.symm_apply_apply, Fin.rev_rev, Equiv.apply_symm_apply]
  right_inv := fun x : ZMod (n + 1) => by
    dsimp only
    rw [Equiv.symm_apply_apply, Fin.rev_rev, Equiv.apply_symm_apply]
    have hring : -(-x + t) + t = x := by ring
    exact hring

private lemma fullCycleType_ppRI_fin {n : ℕ} (t : ZMod (n + 1)) (s : Series (n + 1))
    (hs : IsNormalizedSeries s) (μ : Multiset ℕ)
    (h : orbitCycleType (ppRIExplicit t s) = μ) :
    (ppRI t s).fullCycleType = μ := by
  have hEq : ppRI t s = ppRIExplicit t s := by
    rw [ppRI_eq_of_normalized t hs]
    ext x
    simp only [Equiv.Perm.mul_apply, invTransPerm_apply, mirrorInvolution_apply]
    rfl
  rw [hEq]
  exact fullCycleType_fin_eq _ μ h

/-! ### Section 4.4.2 Corollary: Explicit characterization for `R` with `t = n / 2` -/

/-- Explicit characterization of obtainable cycle structures for retrogradation `R` with `n` even
and `t = n / 2` (Section 4.4.2, combining `ppR_half_equiv_ppRI_odd` with Section 4.3.1). -/
theorem obtainable_fullCycleType_ppR_half_iff {n : ℕ} [NeZero n] (hn : Even n) (μ : Multiset ℕ) :
    (∃ s : Series n, IsNormalizedSeries s ∧ (ppR ((n / 2 : ℕ) : ZMod n) s).fullCycleType = μ) ↔
      IsRIStructureEvenOdd n μ := by
  have hn2 : 2 ≤ n := by
    rcases hn with ⟨m, rfl⟩
    have hm : m ≠ 0 := by
      intro h0
      subst h0
      exact NeZero.ne 0 rfl
    omega
  have h1val : (1 : ZMod n).val = 1 := by
    have hlt : 1 < n := by omega
    simpa using ZMod.val_natCast_of_lt (a := 1) hlt
  have hodd1 : Odd (1 : ZMod n).val := by
    rw [h1val]
    exact ⟨0, rfl⟩
  rw [obtainable_fullCycleType_ppR_half_iff_ppRI_odd hn (1 : ZMod n) hodd1 μ]
  exact obtainable_fullCycleType_ppRI_even_odd_iff hn (1 : ZMod n) hodd1 μ

/-! ### Figure 1: Webern Symphony Op. 21 and String Quartet Op. 28 (Section 3) -/

/-- Webern Symphony Op. 21 series: `[0, 9, 10, 11, 7, 8, 2, 1, 5, 4, 3, 6]`. -/
def webernOp21 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 9 | 2 => 10 | 3 => 11 | 4 => 7 | 5 => 8
      | 6 => 2 | 7 => 1 | 8 => 5 | 9 => 4 | 10 => 3 | _ => 6)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 7 | 2 => 6 | 3 => 10 | 4 => 9 | 5 => 8
      | 6 => 11 | 7 => 4 | 8 => 5 | 9 => 1 | 10 => 2 | _ => 3)
    (by decide) (by decide)

/-- Webern String Quartet Op. 28 series: `[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 11, 10]`. -/
def webernOp28 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 6 | 5 => 7
      | 6 => 4 | 7 => 5 | 8 => 9 | 9 => 8 | 10 => 11 | _ => 10)
    (fun x => match x.1 with
      | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 6 | 5 => 7
      | 6 => 4 | 7 => 5 | 8 => 9 | 9 => 8 | 10 => 11 | _ => 10)
    (by decide) (by decide)

/-- `webernOp21` is normalized (starts at `0`). -/
theorem isNormalizedSeries_webernOp21 : IsNormalizedSeries webernOp21 := by
  rw [isNormalizedSeries_iff]
  decide

/-- The Webern proliferating permutation contains the 4-cycle `(0 1 5 9)` (Section 3, line 163). -/
theorem webern_cycle_0_1_5_9 :
    proliferatingPerm webernOp21 webernOp28 0 = 1 ∧
      proliferatingPerm webernOp21 webernOp28 1 = 5 ∧
      proliferatingPerm webernOp21 webernOp28 5 = 9 ∧
      proliferatingPerm webernOp21 webernOp28 9 = 0 := by
  simp only [proliferatingPerm_apply]
  decide

/-- The Webern proliferating permutation has cycle structure `[{4}, {8}]` (Figure 1, line 166). -/
theorem webern_fullCycleType :
    (proliferatingPerm webernOp21 webernOp28).fullCycleType = {4, 8} := by
  rw [proliferatingPerm_def]
  exact fullCycleType_fin_eq (webernOp21.symm.trans webernOp28) {4, 8} (by decide)

/-- The Webern proliferating permutation has order `8` (Figure 1, line 150). -/
theorem webern_orderOf : orderOf (proliferatingPerm webernOp21 webernOp28) = 8 := by
  rw [orderOf_eq_lcm_fullCycleType, webern_fullCycleType]
  decide

/-! ### Figure 2: Barraqué's "...Au Delà du Hasard" (Section 3.1 / 4.3.2) -/

/-- Base series from Jean Barraqué's *...Au Delà du Hasard*:
`[0, 8, 7, 1, 4, 2, 10, 3, 11, 5, 6, 9]`. -/
def barraqueSeries : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 8 | 2 => 7 | 3 => 1 | 4 => 4 | 5 => 2
      | 6 => 10 | 7 => 3 | 8 => 11 | 9 => 5 | 10 => 6 | _ => 9)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 4 | 5 => 9
      | 6 => 10 | 7 => 2 | 8 => 1 | 9 => 11 | 10 => 6 | _ => 8)
    (by decide) (by decide)

/-- `barraqueSeries` is normalized. -/
theorem isNormalizedSeries_barraqueSeries : IsNormalizedSeries barraqueSeries := by
  rw [isNormalizedSeries_iff]
  decide

/-- Applying `RI` with `t = 6` to Barraqué's series gives cycle structure `[{2}, {2}, {8}]`
(Figure 2 and Section 4.3.2, line 360). -/
theorem barraque_fullCycleType :
    (ppRI 6 barraqueSeries).fullCycleType = {2, 2, 8} :=
  fullCycleType_ppRI_fin 6 barraqueSeries isNormalizedSeries_barraqueSeries {2, 2, 8} (by decide)

/-- Barraqué's proliferating permutation has order `8` (Figure 2). -/
theorem barraque_orderOf : orderOf (ppRI 6 barraqueSeries) = 8 := by
  rw [orderOf_eq_lcm_fullCycleType, barraque_fullCycleType]
  decide

/-! ### Figure 3: RI vs IR comparison for `n = 7` (Section 4.3, lines 268–320) -/

/-- Series `A = [0, 3, 4, 2, 1, 6, 5]` from Section 4.3 (Figure 3). -/
def riVsIrSeriesA : Series 7 :=
  mkSeries7
    (fun i => match i.1 with
      | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 1 | 5 => 6 | _ => 5)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 1 | 4 => 2 | 5 => 6 | _ => 5)
    (by decide) (by decide)

/-- Series `B = [4, 3, 1, 0, 5, 6, 2]` from Section 4.3 (Figure 3). -/
def riVsIrSeriesB : Series 7 :=
  mkSeries7
    (fun i => match i.1 with
      | 0 => 4 | 1 => 3 | 2 => 1 | 3 => 0 | 4 => 5 | 5 => 6 | _ => 2)
    (fun x => match x.1 with
      | 0 => 3 | 1 => 2 | 2 => 6 | 3 => 1 | 4 => 0 | 5 => 4 | _ => 5)
    (by decide) (by decide)

/-- `riVsIrSeriesA` is normalized. -/
theorem isNormalizedSeries_riVsIrSeriesA : IsNormalizedSeries riVsIrSeriesA := by
  rw [isNormalizedSeries_iff]
  decide

/-- `RI` with `t = 2` maps `A` to `B` (Section 4.3, line 268). -/
theorem riVsIr_RI_eq : retrogradeInversionSeries 2 riVsIrSeriesA = riVsIrSeriesB := by
  refine Equiv.ext fun i => ?_
  rw [retrogradeInversionSeries_apply]
  fin_cases i <;> decide

/-- `IR` with `t' = 5 = 7 - 2` maps `B` back to `A` (Section 4.3, line 268). -/
theorem riVsIr_IR_eq : inversionRetrogradeSeries 5 riVsIrSeriesB = riVsIrSeriesA := by
  refine Equiv.ext fun i => ?_
  rw [inversionRetrogradeSeries_apply]
  fin_cases i <;> decide

/-- The proliferating permutation of `A` under `RI` (`t = 2`) has cycle structure
`[{1}, {1}, {5}]` (Section 4.3, line 320). -/
theorem riVsIr_fullCycleType : (ppRI 2 riVsIrSeriesA).fullCycleType = {1, 1, 5} :=
  fullCycleType_ppRI_fin 2 riVsIrSeriesA isNormalizedSeries_riVsIrSeriesA {1, 1, 5} (by decide)

/-- Its central cycle (containing the central note `2 = A[3]`) is the 5-cycle `(0 4 1 5 2)`
(Section 4.3, line 320). -/
theorem riVsIr_central_cycle :
    riVsIrSeriesA ⟨3, by omega⟩ = 2 ∧
      ppRI 2 riVsIrSeriesA 0 = 4 ∧
      ppRI 2 riVsIrSeriesA 4 = 1 ∧
      ppRI 2 riVsIrSeriesA 1 = 5 ∧
      ppRI 2 riVsIrSeriesA 5 = 2 ∧
      ppRI 2 riVsIrSeriesA 2 = 0 := by
  rw [ppRI_eq_of_normalized 2 isNormalizedSeries_riVsIrSeriesA]
  simp only [Equiv.Perm.mul_apply, invTransPerm_apply, mirrorInvolution_apply]
  decide

/-- The proliferating permutation of `B` under `IR` (`t' = 5`) is the inverse of that of `A`
under `RI` (`t = 2`). -/
theorem riVsIr_inv_relation : ppIR 5 riVsIrSeriesB = (ppRI 2 riVsIrSeriesA)⁻¹ := by
  have h5 : (5 : ZMod 7) = -(2 : ZMod 7) := by decide
  rw [h5, ← riVsIr_RI_eq, ppIR_retrogradeInversionSeries]

/-! ### Section 4.3.1–4.3.4 illustrative examples (lines 340, 360, 378, 388) -/

/-- Section 4.3.1 example (line 340): for `n = 24` and `t` odd, `[{1},{1},{1},{1},{3},{3},{7},{7}]`
is obtainable, while `[{2},{2},{2},{9},{9}]` is not. -/
theorem example_sec431 :
    IsRIStructureEvenOdd 24 {1, 1, 1, 1, 3, 3, 7, 7} ∧
      ¬ IsRIStructureEvenOdd 24 {2, 2, 2, 9, 9} := by
  constructor
  · rw [isRIStructureEvenOdd_iff]
    refine ⟨{1, 1, 3, 7}, ?_, by decide⟩
    rw [isPartitionOf_iff]
    exact ⟨by decide, by decide⟩
  · rw [isRIStructureEvenOdd_iff]
    rintro ⟨ν, _, hEq⟩
    have hc := congrArg (Multiset.count 2) hEq
    simp only [Multiset.count_add] at hc
    have h3 : Multiset.count 2 ({2, 2, 2, 9, 9} : Multiset ℕ) = 3 := by decide
    omega

/-- Section 4.3.2 example (line 360): for `n = 12` and `t` even, `[{2},{2},{8}]` is obtainable,
while `[{6},{6}]` is not. -/
theorem example_sec432 :
    IsRIStructureEvenEven 12 {2, 2, 8} ∧ ¬ IsRIStructureEvenEven 12 {6, 6} := by
  constructor
  · rw [isRIStructureEvenEven_iff]
    refine ⟨8, {2}, ⟨4, rfl⟩, by omega, by omega, ?_, by decide⟩
    rw [isPartitionOf_iff]
    exact ⟨by decide, by decide⟩
  · rw [isRIStructureEvenEven_iff]
    rintro ⟨k, ν, _, _, _, _, hEq⟩
    have hk : k ∈ ({6, 6} : Multiset ℕ) := by rw [hEq]; exact Multiset.mem_cons_self k _
    have hk6 : k = 6 := by
      have : ∀ x ∈ ({6, 6} : Multiset ℕ), x = 6 := by decide
      exact this k hk
    subst hk6
    have hc := congrArg (Multiset.count 6) hEq
    have h6 : Multiset.count 6 ({6, 6} : Multiset ℕ) = 2 := by decide
    simp only [Multiset.count_cons_self, Multiset.count_add] at hc
    omega

/-- Section 4.3.3 example (line 378): for `n = 9` and `t = 0`, `[{2},{2},{5}]` is obtainable,
while `[{4},{5}]` is not. -/
theorem example_sec433 :
    IsRIStructureOddZero 9 {2, 2, 5} ∧ ¬ IsRIStructureOddZero 9 {4, 5} := by
  constructor
  · rw [isRIStructureOddZero_iff]
    right
    refine ⟨5, {2}, ⟨2, rfl⟩, by omega, by omega, ?_, by decide⟩
    rw [isPartitionOf_iff]
    exact ⟨by decide, by decide⟩
  · rw [isRIStructureOddZero_iff]
    rintro (⟨h1, _⟩ | ⟨k, ν, hodd, _, _, _, hEq⟩)
    · omega
    · have hk : k ∈ ({4, 5} : Multiset ℕ) := by rw [hEq]; exact Multiset.mem_cons_self k _
      have hk45 : k = 4 ∨ k = 5 := by
        have : ∀ x ∈ ({4, 5} : Multiset ℕ), x = 4 ∨ x = 5 := by decide
        exact this k hk
      rcases hk45 with rfl | rfl
      · rcases hodd with ⟨m, hm⟩
        omega
      · have hc := congrArg (Multiset.count 4) hEq
        have h4 : Multiset.count 4 ({4, 5} : Multiset ℕ) = 1 := by decide
        have hne : (4 : ℕ) ≠ 5 := by omega
        simp only [Multiset.count_cons_of_ne hne, Multiset.count_add] at hc
        omega

/-- Section 4.3.4 example (line 388): for `n = 15` and `t ≠ 0`, `[{1},{7},{7}]` is obtainable,
while `[{2},{2},{3},{8}]` is not. -/
theorem example_sec434 :
    IsRIStructureOddNonzero 15 {1, 7, 7} ∧ ¬ IsRIStructureOddNonzero 15 {2, 2, 3, 8} := by
  constructor
  · rw [isRIStructureOddNonzero_iff]
    refine ⟨1, {7}, ⟨0, rfl⟩, by omega, ?_, by decide⟩
    rw [isPartitionOf_iff]
    exact ⟨by decide, by decide⟩
  · rw [isRIStructureOddNonzero_iff]
    rintro ⟨k, ν, hodd, _, _, hEq⟩
    have hk : k ∈ ({2, 2, 3, 8} : Multiset ℕ) := by rw [hEq]; exact Multiset.mem_cons_self k _
    have hk_mem : k = 2 ∨ k = 3 ∨ k = 8 := by
      have : ∀ x ∈ ({2, 2, 3, 8} : Multiset ℕ), x = 2 ∨ x = 3 ∨ x = 8 := by decide
      exact this k hk
    rcases hk_mem with rfl | rfl | rfl
    · rcases hodd with ⟨m, hm⟩; omega
    · have hc := congrArg (Multiset.count 8) hEq
      have h8 : Multiset.count 8 ({2, 2, 3, 8} : Multiset ℕ) = 1 := by decide
      have hne : (8 : ℕ) ≠ 3 := by omega
      simp only [Multiset.count_cons_of_ne hne, Multiset.count_add] at hc
      omega
    · rcases hodd with ⟨m, hm⟩; omega

/-! ### Figure 7 (`fig:Classification`): Dodecaphonic `RI` classification (`n = 12, t = 0`) -/

/-- Row 1 of Figure 7: `[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]` for `[{1}^8, {4}]`. -/
def classRow1 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 7 | 7 => 8 | 8 => 9 | 9 => 10 | 10 => 6 | _ => 11)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 10 | 7 => 6 | 8 => 7 | 9 => 8 | 10 => 9 | _ => 11)
    (by decide) (by decide)

/-- Row 2 of Figure 7: `[0, 1, 2, 3, 4, 5, 7, 8, 10, 9, 6, 11]` for `[{1}^4, {2}^2, {4}]`. -/
def classRow2 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 7 | 7 => 8 | 8 => 10 | 9 => 9 | 10 => 6 | _ => 11)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 10 | 7 => 6 | 8 => 7 | 9 => 9 | 10 => 8 | _ => 11)
    (by decide) (by decide)

/-- Row 3 of Figure 7: `[0, 1, 2, 3, 4, 5, 7, 11, 8, 9, 10, 6]` for `[{1}^2, {2}, {4}^2]`. -/
def classRow3 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 7 | 7 => 11 | 8 => 8 | 9 => 9 | 10 => 10 | _ => 6)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 11 | 7 => 6 | 8 => 8 | 9 => 9 | 10 => 10 | _ => 7)
    (by decide) (by decide)

/-- Row 4 of Figure 7: `[0, 1, 2, 3, 4, 5, 8, 7, 10, 9, 6, 11]` for `[{2}^4, {4}]`. -/
def classRow4 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 8 | 7 => 7 | 8 => 10 | 9 => 9 | 10 => 6 | _ => 11)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 10 | 7 => 7 | 8 => 6 | 9 => 9 | 10 => 8 | _ => 11)
    (by decide) (by decide)

/-- Printed Row 5 of Figure 7: duplicates Row 4 (`[0, 1, 2, 3, 4, 5, 8, 7, 10, 9, 6, 11]`). -/
abbrev classRow5Printed : Series 12 := classRow4

/-- Repaired Row 5 base series: `[0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6, 11]` for `[{4}, {4}, {4}]`. -/
def classRow5Repaired : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 10 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 6 | _ => 11)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 10 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 6 | _ => 11)
    (by decide) (by decide)

/-- Row 6 of Figure 7: `[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]` for `[{1}^6, {6}]`. -/
def classRow6 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 7 | 7 => 8 | 8 => 9 | 9 => 6 | 10 => 10 | _ => 11)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 9 | 7 => 6 | 8 => 7 | 9 => 8 | 10 => 10 | _ => 11)
    (by decide) (by decide)

/-- Row 7 of Figure 7: `[0, 1, 2, 3, 4, 5, 7, 8, 11, 9, 10, 6]` for `[{1}^4, {2}, {3}^2]`. -/
def classRow7 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 7 | 7 => 8 | 8 => 11 | 9 => 9 | 10 => 10 | _ => 6)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 11 | 7 => 6 | 8 => 7 | 9 => 9 | 10 => 10 | _ => 8)
    (by decide) (by decide)

/-- Row 8 of Figure 7: `[0, 1, 2, 3, 4, 5, 7, 9, 8, 6, 10, 11]` for `[{1}^2, {2}^2, {6}]`. -/
def classRow8 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 7 | 7 => 9 | 8 => 8 | 9 => 6 | 10 => 10 | _ => 11)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 9 | 7 => 6 | 8 => 8 | 9 => 7 | 10 => 10 | _ => 11)
    (by decide) (by decide)

/-- Row 9 of Figure 7: `[0, 1, 2, 3, 4, 5, 8, 7, 11, 9, 10, 6]` for `[{2}^3, {3}^2]`. -/
def classRow9 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 8 | 7 => 7 | 8 => 11 | 9 => 9 | 10 => 10 | _ => 6)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 11 | 7 => 7 | 8 => 6 | 9 => 9 | 10 => 10 | _ => 8)
    (by decide) (by decide)

/-- Row 10 of Figure 7: `[0, 1, 2, 3, 4, 5, 9, 7, 8, 6, 10, 11]` for `[{3}, {3}, {6}]`. -/
def classRow10 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 9 | 7 => 7 | 8 => 8 | 9 => 6 | 10 => 10 | _ => 11)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 9 | 7 => 7 | 8 => 8 | 9 => 6 | 10 => 10 | _ => 11)
    (by decide) (by decide)

/-- Row 11 of Figure 7: `[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]` for `[{1}^4, {8}]`. -/
def classRow11 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 7 | 7 => 8 | 8 => 6 | 9 => 9 | 10 => 10 | _ => 11)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 8 | 7 => 6 | 8 => 7 | 9 => 9 | 10 => 10 | _ => 11)
    (by decide) (by decide)

/-- Row 12 of Figure 7: `[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11]` for `[{2}, {2}, {8}]`. -/
def classRow12 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 8 | 7 => 7 | 8 => 6 | 9 => 9 | 10 => 10 | _ => 11)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 8 | 7 => 7 | 8 => 6 | 9 => 9 | 10 => 10 | _ => 11)
    (by decide) (by decide)

/-- Row 13 of Figure 7: `[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]` for `[{1}, {1}, {10}]`. -/
def classRow13 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 7 | 7 => 6 | 8 => 8 | 9 => 9 | 10 => 10 | _ => 11)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 7 | 7 => 6 | 8 => 8 | 9 => 9 | 10 => 10 | _ => 11)
    (by decide) (by decide)

/-- Row 14 of Figure 7: `[0, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 6]` for `[{2}, {5}, {5}]`. -/
def classRow14 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 11 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | _ => 6)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 11 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | _ => 6)
    (by decide) (by decide)

/-- Row 15 of Figure 7: `[0, 1, 2, 3, 4, 5, 7, 10, 8, 9, 6, 11]` for `[{1}^2, {3}^2, {4}]`. -/
def classRow15 : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 7 | 7 => 10 | 8 => 8 | 9 => 9 | 10 => 6 | _ => 11)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 10 | 7 => 6 | 8 => 8 | 9 => 9 | 10 => 7 | _ => 11)
    (by decide) (by decide)

/-- Row 16 of Figure 7: `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]` for `[{12}]`. -/
def classRow16 : Series 12 := Equiv.refl (Fin 12)

/-- Verification of all 15 accurate base series in Figure 7 (`n = 12, t = 0`). -/
theorem fig7_accurate_rows :
    (ppRI 0 classRow1).fullCycleType = {1, 1, 1, 1, 1, 1, 1, 1, 4} ∧
    (ppRI 0 classRow2).fullCycleType = {1, 1, 1, 1, 2, 2, 4} ∧
    (ppRI 0 classRow3).fullCycleType = {1, 1, 2, 4, 4} ∧
    (ppRI 0 classRow4).fullCycleType = {2, 2, 2, 2, 4} ∧
    (ppRI 0 classRow6).fullCycleType = {1, 1, 1, 1, 1, 1, 6} ∧
    (ppRI 0 classRow7).fullCycleType = {1, 1, 1, 1, 2, 3, 3} ∧
    (ppRI 0 classRow8).fullCycleType = {1, 1, 2, 2, 6} ∧
    (ppRI 0 classRow9).fullCycleType = {2, 2, 2, 3, 3} ∧
    (ppRI 0 classRow10).fullCycleType = {3, 3, 6} ∧
    (ppRI 0 classRow11).fullCycleType = {1, 1, 1, 1, 8} ∧
    (ppRI 0 classRow12).fullCycleType = {2, 2, 8} ∧
    (ppRI 0 classRow13).fullCycleType = {1, 1, 10} ∧
    (ppRI 0 classRow14).fullCycleType = {2, 5, 5} ∧
    (ppRI 0 classRow15).fullCycleType = {1, 1, 3, 3, 4} ∧
    (ppRI 0 classRow16).fullCycleType = {12} := by
  refine ⟨
    fullCycleType_ppRI_fin 0 classRow1 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow2 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow3 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow4 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow6 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow7 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow8 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow9 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow10 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow11 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow12 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow13 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow14 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow15 (by rw [isNormalizedSeries_iff]; decide) _ (by decide),
    fullCycleType_ppRI_fin 0 classRow16 (by rw [isNormalizedSeries_iff]; decide) _ (by decide)⟩

/-- **Erratum 1 (disproof)**: Row 5 of Figure 7 (`classification_fix_fix.pdf`) duplicates the
Row 4 series `[0, 1, 2, 3, 4, 5, 8, 7, 10, 9, 6, 11]`, whose `RI` (`t = 0`) proliferating
permutation has cycle structure `[{2}, {2}, {2}, {2}, {4}]` rather than `[{4}, {4}, {4}]`. -/
theorem erratum_fig7_row5_disproof :
    (ppRI 0 classRow5Printed).fullCycleType = {2, 2, 2, 2, 4} ∧
      (ppRI 0 classRow5Printed).fullCycleType ≠ {4, 4, 4} := by
  have h4 : (ppRI 0 classRow5Printed).fullCycleType = {2, 2, 2, 2, 4} :=
    fullCycleType_ppRI_fin 0 classRow5Printed (by rw [isNormalizedSeries_iff]; decide) _ (by decide)
  refine ⟨h4, ?_⟩
  rw [h4]
  decide

/-- **Erratum 1 (sharp repair)**: `[0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6, 11]` is a normalized
dodecaphonic series whose `RI` (`t = 0`) proliferating permutation realizes `[{4}, {4}, {4}]`. -/
theorem erratum_fig7_row5_repair :
    IsNormalizedSeries classRow5Repaired ∧
      (ppRI 0 classRow5Repaired).fullCycleType = {4, 4, 4} :=
  ⟨by rw [isNormalizedSeries_iff]; decide,
    fullCycleType_ppRI_fin 0 classRow5Repaired
      (by rw [isNormalizedSeries_iff]; decide) _ (by decide)⟩

/-- **Erratum 2 (disproof)**: Section 4.3.1 (`SeriesProliferantes2.tex:326`) states in prose
"applying IR and an even number of transpositions to a series with an even number of notes cannot
have two inverses in the same cycle" (slip for odd `t`). At `n = 4` and `t = 0`, the normalized
series `[0, 1, 2, 3]` puts the non-self-inverse note `1` and its inverse `3 = -1` in the same
cycle of `ppRI 0`. -/
theorem erratum_sec431_even_t_disproof :
    ∃ s : Series 4, IsNormalizedSeries s ∧
      ∃ x : ZMod 4, invTransPerm (0 : ZMod 4) x ≠ x ∧
        (ppRI 0 s).SameCycle x (invTransPerm (0 : ZMod 4) x) := by
  let s : Series 4 := Equiv.refl (Fin 4)
  have hs : IsNormalizedSeries s := by
    rw [isNormalizedSeries_iff]
    rfl
  refine ⟨s, hs, (1 : ZMod 4), ?_, ?_⟩
  · rw [invTransPerm_apply]
    decide
  · refine ⟨(2 : ℤ), ?_⟩
    rw [ppRI_eq_of_normalized 0 hs]
    change (((invTransPerm (0 : ZMod 4) * mirrorInvolution s) : Perm (ZMod 4)) ^ (2 : ℕ))
      (1 : ZMod 4) = invTransPerm (0 : ZMod 4) (1 : ZMod 4)
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      invTransPerm_apply, invTransPerm_apply, invTransPerm_apply,
      mirrorInvolution_apply, mirrorInvolution_apply]
    decide

/-- The complete list of the 16 obtainable `RI` cycle structures of order `> 2` for `n = 12, t = 0`
displayed in Figure 7 (`fig:Classification`). -/
def dodecaphonicRIOrderGt2Structures : Finset (Multiset ℕ) :=
  { {1, 1, 1, 1, 1, 1, 1, 1, 4},
    {1, 1, 1, 1, 2, 2, 4},
    {1, 1, 2, 4, 4},
    {2, 2, 2, 2, 4},
    {4, 4, 4},
    {1, 1, 1, 1, 1, 1, 6},
    {1, 1, 1, 1, 2, 3, 3},
    {1, 1, 2, 2, 6},
    {2, 2, 2, 3, 3},
    {3, 3, 6},
    {1, 1, 1, 1, 8},
    {2, 2, 8},
    {1, 1, 10},
    {2, 5, 5},
    {1, 1, 3, 3, 4},
    {12} }

/-- There are exactly 16 structures in `dodecaphonicRIOrderGt2Structures`. -/
theorem card_dodecaphonicRIOrderGt2Structures :
    dodecaphonicRIOrderGt2Structures.card = 16 := by
  decide

private lemma partitions_of_le_five (m : ℕ) (hm : m ≤ 5) (ν : Multiset ℕ)
    (hν : IsPartitionOf m ν) :
    (m = 0 ∧ ν = 0) ∨
    (m = 1 ∧ ν = {1}) ∨
    (m = 2 ∧ (ν = {2} ∨ ν = {1, 1})) ∨
    (m = 3 ∧ (ν = {3} ∨ ν = {2, 1} ∨ ν = {1, 1, 1})) ∨
    (m = 4 ∧ (ν = {4} ∨ ν = {3, 1} ∨ ν = {2, 2} ∨ ν = {2, 1, 1} ∨ ν = {1, 1, 1, 1})) ∨
    (m = 5 ∧ (ν = {5} ∨ ν = {4, 1} ∨ ν = {3, 2} ∨ ν = {3, 1, 1} ∨
      ν = {2, 2, 1} ∨ ν = {2, 1, 1, 1} ∨ ν = {1, 1, 1, 1, 1})) := by
  rw [isPartitionOf_iff] at hν
  rcases hν with ⟨hsum, hpos⟩
  induction ν using Multiset.induction generalizing m with
  | empty =>
    simp at hsum
    left
    exact ⟨hsum.symm, rfl⟩
  | cons a s ih =>
    simp only [Multiset.sum_cons] at hsum
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hs_pos : ∀ c ∈ s, 0 < c := fun c hc => hpos c (Multiset.mem_cons_of_mem hc)
    have hsm : s.sum ≤ 5 := by omega
    have hrec := ih s.sum hsm rfl hs_pos
    have ha5 : a ≤ 5 := by omega
    rcases hrec with ⟨h0, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl | rfl⟩ |
      ⟨h3, rfl | rfl | rfl⟩ | ⟨h4, rfl | rfl | rfl | rfl | rfl⟩ |
      ⟨h5, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
    all_goals
      interval_cases a <;>
        (try omega) <;>
        (try simp only [Multiset.sum_zero] at hsum) <;>
        (try simp only [Multiset.sum_singleton] at hsum) <;>
        subst hsum <;>
        decide

/-- Complete enumeration of Figure 7 (`n = 12, t = 0`): a cycle structure `μ` is obtainable by `RI`
at `n = 12, t = 0` with order `> 2` if and only if it belongs to the 16-element list
`dodecaphonicRIOrderGt2Structures`. -/
theorem mem_dodecaphonicRIOrderGt2Structures_iff (μ : Multiset ℕ) :
    μ ∈ dodecaphonicRIOrderGt2Structures ↔
      (∃ s : Series 12, IsNormalizedSeries s ∧ (ppRI 0 s).fullCycleType = μ) ∧ 2 < μ.lcm := by
  have heven12 : Even 12 := ⟨6, rfl⟩
  have heven0 : Even (0 : ZMod 12).val := ⟨0, rfl⟩
  rw [obtainable_fullCycleType_ppRI_even_even_iff heven12 0 heven0 μ, isRIStructureEvenEven_iff]
  constructor
  · intro hmem
    have hcheck :
        ∀ μ ∈ dodecaphonicRIOrderGt2Structures,
          (∃ k ∈ ({2, 4, 6, 8, 10, 12} : Finset ℕ),
            ∃ ν ∈ ({0, {1}, {2}, {1, 1}, {3}, {2, 1}, {1, 1, 1},
              {4}, {3, 1}, {2, 2}, {2, 1, 1}, {1, 1, 1, 1},
              {5}, {4, 1}, {3, 2}, {3, 1, 1}, {2, 2, 1}, {2, 1, 1, 1},
              {1, 1, 1, 1, 1}} : Finset (Multiset ℕ)),
              ν.sum = (12 - k) / 2 ∧ (∀ c ∈ ν, 0 < c) ∧ μ = k ::ₘ (ν + ν)) ∧
          2 < μ.lcm := by
      decide
    rcases hcheck μ hmem with ⟨⟨k, hk, ν, _, hsum, hpos, hEq⟩, hlcm⟩
    refine ⟨⟨k, ν, ?_, ?_, ?_, (isPartitionOf_iff _ _).mpr ⟨hsum, hpos⟩, hEq⟩, hlcm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro ⟨⟨k, ν, ⟨m, hm⟩, hkpos, hkle, hν, rfl⟩, hlcm⟩
    have hm_le : m ≤ 6 := by omega
    have hm_pos : 1 ≤ m := by omega
    have hdiv : (12 - k) / 2 ≤ 5 := by omega
    have hpart := partitions_of_le_five ((12 - k) / 2) hdiv ν hν
    subst hm
    interval_cases m
    all_goals
      rcases hpart with ⟨h0, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl | rfl⟩ |
        ⟨h3, rfl | rfl | rfl⟩ | ⟨h4, rfl | rfl | rfl | rfl | rfl⟩ |
        ⟨h5, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
      all_goals
        first | omega | exact absurd hlcm (by decide) | decide

/-! ### Figure 8 (`fig:Classification_use`): "Accent in Pink" (Section 5, line 652) -/

/-- The dodecaphonic series `[0, 5, 11, 1, 8, 9, 2, 6, 7, 10, 4, 3]` from Isabel Tardón's
*"Accent in Pink"* (Figure 8, `use_clasification_fix_fix.pdf`), obtained from the Row 16 base
series `[0, 1, ..., 11]` via the classification operations of Section 5. -/
def accentInPink : Series 12 :=
  mkSeries12
    (fun i => match i.1 with
      | 0 => 0 | 1 => 5 | 2 => 11 | 3 => 1 | 4 => 8 | 5 => 9
      | 6 => 2 | 7 => 6 | 8 => 7 | 9 => 10 | 10 => 4 | _ => 3)
    (fun x => match x.1 with
      | 0 => 0 | 1 => 3 | 2 => 6 | 3 => 11 | 4 => 10 | 5 => 1
      | 6 => 7 | 7 => 8 | 8 => 4 | 9 => 5 | 10 => 9 | _ => 2)
    (by decide) (by decide)

/-- `accentInPink` is normalized. -/
theorem isNormalizedSeries_accentInPink : IsNormalizedSeries accentInPink := by
  rw [isNormalizedSeries_iff]
  decide

/-- The `"Accent in Pink"` series generates a single 12-cycle under `RI` with `t = 0`
(Figure 8, line 652). -/
theorem accentInPink_fullCycleType : (ppRI 0 accentInPink).fullCycleType = {12} :=
  fullCycleType_ppRI_fin 0 accentInPink isNormalizedSeries_accentInPink {12} (by decide)

/-- The `"Accent in Pink"` proliferating permutation has order `12`. -/
theorem accentInPink_orderOf : orderOf (ppRI 0 accentInPink) = 12 := by
  rw [orderOf_eq_lcm_fullCycleType, accentInPink_fullCycleType]
  decide

/-- The `"Accent in Pink"` series is equivalent to the Row 16 base series `classRow16` under
normalized `RI` classification moves at `t = 0` (Figure 8). -/
theorem riEquivNormalized_classRow16_accentInPink :
    RIEquivNormalized 0 classRow16 accentInPink := by
  have h16 : IsNormalizedSeries classRow16 := by
    rw [isNormalizedSeries_iff]
    decide
  rw [riEquivNormalized_zero_iff h16 isNormalizedSeries_accentInPink, accentInPink_fullCycleType]
  exact fig7_accurate_rows.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end Papers.arxiv_2601_22176
