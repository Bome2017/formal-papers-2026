module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enkai Zhang, "Exact diameter compression
   for four-point sumset cardinalities", arXiv:2610.02216, https://arxiv.org/abs/2610.02216.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02216.FiniteCertificates
public import Papers.arxiv_2610_02216.Rigidity
public import Papers.arxiv_2610_02216.RulerLowerBound
public import Papers.arxiv_2610_02216.SpecialRealizations

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# The Finite Calculation and Coverage Criterion

Formalizes the finite calculation (`computation.tex` and
`computed_table.tex`) under standard Lean axioms.

## Main declarations

* `tailCardList`, `tailCardList_def`, `mem_tailCardList_iff`: the rank-at-most-one tail
  cardinality list `{M_h} ∪ {M_h - M_{h-r} : 2 ≤ r ≤ h}`.
* `minCardDiam`, `minCardDiam_def`, `minCardDiam_le`,
  `mem_intervalSumsetCardSpectrum_minCardDiam`, `minCardDiam_eq_sInf_le`: least diameter `D` such
  that `n ∈ intervalSumsetCardSpectrum h 4 D`.
* `cor_coverage`: the finite coverage criterion: for `h ^ 2 ≤ C`, if
  `(tailCardList h : Set ℕ) ⊆ intervalSumsetCardSpectrum h 4 C`, then
  `sumsetCardSpectrum h 4 = intervalSumsetCardSpectrum h 4 C`, `universalDiameter h 4 ≤ C`, and
  `universalDiameter h 4` equals the maximum of `minCardDiam h n` over all `n` in the enumerated
  spectrum `intervalSumsetCardSpectrum h 4 C`.
* `bitsetIter`, `bitsetIter_def`, `bitsetIter_zero`, `bitsetIter_succ`,
  `testBit_bitsetIter_iff`, `card_filter_testBit_bitsetIter`: the bitwise sumset recurrence and
  its correctness theorem relating bit `t` of `bitsetIter a b D j` to
  membership `(t : ℤ) ∈ j • fourSet a b D`.
* `searchCap`, `searchCap_def`, `universalDiameter_le_max_sq_maxRulerDiam`: Shin's search cap
  `C_h = max (h ^ 2) (maxRulerDiam h)` and the upper bound `\label{eq:shinbounds}`.
* `theorem_finite`, `theorem_finite_le_ten`, `theorem_finite_eleven_to_twenty`: exact values of
  `universalDiameter h 4` for `2 ≤ h ≤ 20`.

## Source correspondence

* `computation.tex`: `\label{sec:computation}`,
  `\label{eq:shinbounds}`.
* `computed_table.tex`: `\label{tab:finite}`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2610_02216

/-! ### Finite Coverage Criterion -/

section CoverageCriterion

/-- Tail cardinality list `{M_h} ∪ {M_h - M_{h - r} : 2 ≤ r ≤ h}` arising from four-element sets
of active rank at most one. -/
def tailCardList (h : ℕ) : Finset ℕ :=
  insert (multisetCount h)
    ((Finset.Icc 2 h).image (fun r ↦ multisetCount h - multisetCount (h - r)))

/-- Definitional unfolding of `tailCardList`. -/
theorem tailCardList_def (h : ℕ) :
    tailCardList h =
      insert (multisetCount h)
        ((Finset.Icc 2 h).image (fun r ↦ multisetCount h - multisetCount (h - r))) := by
  rfl

/-- Membership characterization for `tailCardList`. -/
@[simp]
theorem mem_tailCardList_iff {h n : ℕ} :
    n ∈ tailCardList h ↔
      n = multisetCount h ∨ ∃ r, 2 ≤ r ∧ r ≤ h ∧ n = multisetCount h - multisetCount (h - r) := by
  simp only [tailCardList, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (rfl | ⟨r, ⟨hr2, hrh⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr2, hrh, rfl⟩
  · rintro (rfl | ⟨r, hr2, hrh, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨r, ⟨hr2, hrh⟩, rfl⟩

/-- Least interval diameter `D : ℕ` realizing cardinality `n` at order `h` for four-point sets
(`0` if `n` is never realized). -/
noncomputable def minCardDiam (h n : ℕ) : ℕ :=
  sInf {D : ℕ | n ∈ intervalSumsetCardSpectrum h 4 D}

/-- Definitional unfolding of `minCardDiam`. -/
theorem minCardDiam_def (h n : ℕ) :
    minCardDiam h n = sInf {D : ℕ | n ∈ intervalSumsetCardSpectrum h 4 D} := by
  rfl

/-- Any interval `[0, D] ∩ ℤ` realizing `n` gives an upper bound `minCardDiam h n ≤ D`. -/
theorem minCardDiam_le {h D n : ℕ} (hn : n ∈ intervalSumsetCardSpectrum h 4 D) :
    minCardDiam h n ≤ D :=
  Nat.sInf_le hn

/-- If `n ∈ intervalSumsetCardSpectrum h 4 C`, then `minCardDiam h n` itself realizes `n`. -/
theorem mem_intervalSumsetCardSpectrum_minCardDiam {h C n : ℕ}
    (hn : n ∈ intervalSumsetCardSpectrum h 4 C) :
    n ∈ intervalSumsetCardSpectrum h 4 (minCardDiam h n) :=
  Nat.sInf_mem (s := {D : ℕ | n ∈ intervalSumsetCardSpectrum h 4 D}) ⟨C, hn⟩

/-- If `n ∈ intervalSumsetCardSpectrum h 4 C`, then `minCardDiam h n` equals the minimum realizing
diameter restricted to `D ≤ C`. -/
theorem minCardDiam_eq_sInf_le {h C n : ℕ} (hn : n ∈ intervalSumsetCardSpectrum h 4 C) :
    minCardDiam h n = sInf {D : ℕ | D ≤ C ∧ n ∈ intervalSumsetCardSpectrum h 4 D} := by
  have hle : minCardDiam h n ≤ C := minCardDiam_le hn
  have hmem : minCardDiam h n ∈ {D : ℕ | D ≤ C ∧ n ∈ intervalSumsetCardSpectrum h 4 D} :=
    ⟨hle, mem_intervalSumsetCardSpectrum_minCardDiam hn⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  exact le_csInf ⟨C, le_rfl, hn⟩ fun D hD ↦ minCardDiam_le hD.2

private lemma fourSet_mem_intervalSumsetCardSpectrum {a b D C h : ℕ}
    (ha : 0 < a) (hab : a < b) (hbD : b < D) (hDC : D ≤ C) :
    (h • fourSet a b D).card ∈ intervalSumsetCardSpectrum h 4 C := by
  refine mem_intervalSumsetCardSpectrum_iff.mpr ⟨fourSet a b D, ?_, fourSet_card ha hab hbD, rfl⟩
  intro x hx
  rw [Finset.mem_Icc]
  rcases mem_fourSet.mp hx with rfl | rfl | rfl | rfl <;> omega

/-- Finite coverage criterion: let `h ^ 2 ≤ C`. If every cardinality in
`tailCardList h` occurs in `intervalSumsetCardSpectrum h 4 C`, then
`sumsetCardSpectrum h 4 = intervalSumsetCardSpectrum h 4 C`, `universalDiameter h 4 ≤ C`, and
`universalDiameter h 4` equals the maximum of the minimum realizing diameters `minCardDiam h n`
over all `n` in the enumerated spectrum `intervalSumsetCardSpectrum h 4 C`. -/
theorem cor_coverage {h C : ℕ} (hC : h ^ 2 ≤ C)
    (htail : (tailCardList h : Set ℕ) ⊆ intervalSumsetCardSpectrum h 4 C) :
    sumsetCardSpectrum h 4 = intervalSumsetCardSpectrum h 4 C ∧
    universalDiameter h 4 ≤ C ∧
    universalDiameter h 4 =
      (@Finset.filter ℕ (fun n ↦ n ∈ intervalSumsetCardSpectrum h 4 C) (Classical.decPred _)
        (Finset.range (multisetCount h + 1))).sup (minCardDiam h) := by
  have hspec_eq : sumsetCardSpectrum h 4 = intervalSumsetCardSpectrum h 4 C := by
    refine Set.Subset.antisymm ?_ (intervalSumsetCardSpectrum_subset h 4 C)
    intro n hn
    obtain ⟨A, hA, rfl⟩ := mem_sumsetCardSpectrum_iff.mp hn
    obtain ⟨a, b, D, ha, hab, hbD, hgcd, _, _, hcard_eq⟩ :=
      exists_normalized_fourSet_eq_card_nsmul A hA h
    rw [← hcard_eq]
    by_cases hDC : D ≤ C
    · exact fourSet_mem_intervalSumsetCardSpectrum ha hab hbD hDC
    · have hrank_le : activeRank h (fourVec a b D) ≤ 2 := activeRank_fourVec_le_two hab h
      have hrank_ne2 : activeRank h (fourVec a b D) ≠ 2 := fun h2 ↦
        hDC ((diam_le_sq_of_activeRank_eq_two ha hab hgcd h2).trans hC)
      rcases (by omega : activeRank h (fourVec a b D) = 0 ∨
          activeRank h (fourVec a b D) = 1) with h0 | h1
      · rw [(rank_le_one_card ha hab hbD).1 h0]
        exact htail (Finset.mem_coe.mpr (mem_tailCardList_iff.mpr (Or.inl rfl)))
      · obtain ⟨r, hr2, hrh, hrcard⟩ := (rank_le_one_card ha hab hbD).2 h1
        rw [hrcard]
        exact htail (Finset.mem_coe.mpr
          (mem_tailCardList_iff.mpr (Or.inr ⟨r, hr2, hrh, rfl⟩)))
  have hleC : universalDiameter h 4 ≤ C := universalDiameter_le_iff.mpr hspec_eq
  let S : Finset ℕ :=
    @Finset.filter ℕ (fun n ↦ n ∈ intervalSumsetCardSpectrum h 4 C) (Classical.decPred _)
      (Finset.range (multisetCount h + 1))
  have heq_sup : universalDiameter h 4 = S.sup (minCardDiam h) := by
    refine le_antisymm ?_ ?_
    · rw [universalDiameter_le_iff]
      refine Set.Subset.antisymm ?_
        (intervalSumsetCardSpectrum_subset h 4 (S.sup (minCardDiam h)))
      intro n hn
      have hnC : n ∈ intervalSumsetCardSpectrum h 4 C := hspec_eq ▸ hn
      obtain ⟨A, hA, rfl⟩ := mem_sumsetCardSpectrum_iff.mp hn
      have hn_le : (h • A).card ≤ multisetCount h := card_nsmul_le_multisetCount hA h
      have hnS : (h • A).card ∈ S := by
        simp only [S, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le hn_le, hnC⟩
      exact intervalSumsetCardSpectrum_mono (Finset.le_sup hnS)
        (mem_intervalSumsetCardSpectrum_minCardDiam hnC)
    · refine Finset.sup_le fun n hnS ↦ ?_
      simp only [S, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_range] at hnS
      have hn_spec : n ∈ intervalSumsetCardSpectrum h 4 (universalDiameter h 4) := by
        rw [← universalDiameter_spec h 4, hspec_eq]
        exact hnS.2
      exact minCardDiam_le hn_spec
  exact ⟨hspec_eq, hleC, heq_sup⟩

end CoverageCriterion

/-! ### Bitset Sumset Recurrence -/

section BitsetRecurrence

/-- Bitset recurrence tracking attainable sums in `j • fourSet a b D`:
`bitsetIter a b D 0 = 1` and
`bitsetIter a b D (j + 1) = B ||| (B <<< a) ||| (B <<< b) ||| (B <<< D)`. -/
def bitsetIter (a b D : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    let B := bitsetIter a b D j
    B ||| (B <<< a) ||| (B <<< b) ||| (B <<< D)

/-- Definitional unfolding of `bitsetIter`. -/
theorem bitsetIter_def (a b D : ℕ) :
    bitsetIter a b D = fun j ↦ match j with
      | 0 => 1
      | j + 1 =>
        let B := bitsetIter a b D j
        B ||| (B <<< a) ||| (B <<< b) ||| (B <<< D) := by
  funext j; cases j <;> rfl

/-- Base case of `bitsetIter`. -/
@[simp]
theorem bitsetIter_zero (a b D : ℕ) : bitsetIter a b D 0 = 1 := by
  rfl

/-- Recursive step of `bitsetIter`. -/
@[simp]
theorem bitsetIter_succ (a b D j : ℕ) :
    bitsetIter a b D (j + 1) =
      bitsetIter a b D j ||| (bitsetIter a b D j <<< a) |||
        (bitsetIter a b D j <<< b) ||| (bitsetIter a b D j <<< D) := by
  rfl

private lemma testBit_shiftLeft_eq (B s t : ℕ) :
    (B <<< s).testBit t = (decide (s ≤ t) && B.testBit (t - s)) := by
  rw [Nat.shiftLeft_eq]
  by_cases h : s ≤ t
  · rw [decide_eq_true h, Bool.true_and, Nat.testBit_mul_two_pow]
    simp [h]
  · rw [decide_eq_false h, Bool.false_and, Nat.testBit_mul_two_pow]
    simp [h]

private lemma mem_succ_nsmul_fourSet_iff {a b D j : ℕ} {x : ℤ} :
    x ∈ (j + 1) • fourSet a b D ↔
      x ∈ j • fourSet a b D ∨ (x - (a : ℤ)) ∈ j • fourSet a b D ∨
      (x - (b : ℤ)) ∈ j • fourSet a b D ∨ (x - (D : ℤ)) ∈ j • fourSet a b D := by
  rw [succ_nsmul, Finset.mem_add]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    rcases mem_fourSet.mp hz with rfl | rfl | rfl | rfl
    · exact Or.inl (by simpa using hy)
    · exact Or.inr (Or.inl (by simpa using hy))
    · exact Or.inr (Or.inr (Or.inl (by simpa using hy)))
    · exact Or.inr (Or.inr (Or.inr (by simpa using hy)))
  · rintro (h0 | ha | hb | hD)
    · exact ⟨x, h0, 0, by simp, by omega⟩
    · exact ⟨x - (a : ℤ), ha, (a : ℤ), by simp, by omega⟩
    · exact ⟨x - (b : ℤ), hb, (b : ℤ), by simp, by omega⟩
    · exact ⟨x - (D : ℤ), hD, (D : ℤ), by simp, by omega⟩

private lemma nonneg_of_mem_nsmul_fourSet {a b D j : ℕ} {x : ℤ}
    (hx : x ∈ j • fourSet a b D) : 0 ≤ x := by
  induction j generalizing x with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero] at hx
    omega
  | succ j ih =>
    rw [succ_nsmul, Finset.mem_add] at hx
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    have hy0 := ih hy
    rcases mem_fourSet.mp hz with rfl | rfl | rfl | rfl <;> omega

private lemma le_mul_of_mem_nsmul_fourSet {a b D j : ℕ} (haD : a ≤ D) (hbD : b ≤ D) {x : ℤ}
    (hx : x ∈ j • fourSet a b D) : x ≤ (j : ℤ) * (D : ℤ) := by
  induction j generalizing x with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero] at hx
    simp [hx]
  | succ j ih =>
    rw [succ_nsmul, Finset.mem_add] at hx
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    have hyD := ih hy
    push_cast
    rcases mem_fourSet.mp hz with rfl | rfl | rfl | rfl <;> nlinarith

/-- Correctness of the bitset recurrence: for all `a, b, D, j, t : ℕ`,
bit `t` of `bitsetIter a b D j` is `true` if and only if `(t : ℤ) ∈ j • fourSet a b D`. -/
theorem testBit_bitsetIter_iff {a b D j t : ℕ} :
    (bitsetIter a b D j).testBit t = true ↔ (t : ℤ) ∈ j • fourSet a b D := by
  induction j generalizing t with
  | zero =>
    rw [bitsetIter_zero, zero_nsmul, Finset.mem_zero]
    cases t with
    | zero => simp
    | succ t => simp [Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
  | succ j ih =>
    rw [bitsetIter_succ, mem_succ_nsmul_fourSet_iff]
    simp only [Nat.testBit_or, Bool.or_eq_true, testBit_shiftLeft_eq, Bool.and_eq_true,
      decide_eq_true_eq]
    have hshift : ∀ s : ℕ,
        (s ≤ t ∧ (bitsetIter a b D j).testBit (t - s) = true) ↔
          ((t : ℤ) - (s : ℤ)) ∈ j • fourSet a b D := fun s ↦ by
      constructor
      · rintro ⟨hst, hbit⟩
        have hmem := (ih (t := t - s)).mp hbit
        rwa [Nat.cast_sub hst] at hmem
      · intro hmem
        have hnn : 0 ≤ (t : ℤ) - (s : ℤ) := nonneg_of_mem_nsmul_fourSet hmem
        have hst : s ≤ t := by omega
        refine ⟨hst, (ih (t := t - s)).mpr ?_⟩
        rwa [Nat.cast_sub hst]
    rw [ih, hshift a, hshift b, hshift D]
    tauto

/-- Sumset cardinality from the bitset recurrence: when `a ≤ D` and `b ≤ D`,
the cardinality of `j • fourSet a b D` equals the number of set bits of `bitsetIter a b D j`
below `j * D + 1`. -/
theorem card_filter_testBit_bitsetIter {a b D j : ℕ} (haD : a ≤ D) (hbD : b ≤ D) :
    ((Finset.range (j * D + 1)).filter (fun t ↦ (bitsetIter a b D j).testBit t)).card =
      (j • fourSet a b D).card := by
  have himg :
      ((Finset.range (j * D + 1)).filter (fun t ↦ (bitsetIter a b D j).testBit t)).image
        (fun t : ℕ ↦ (t : ℤ)) = j • fourSet a b D := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨t, ⟨_, hbit⟩, rfl⟩
      exact testBit_bitsetIter_iff.mp hbit
    · intro hx
      have hnn := nonneg_of_mem_nsmul_fourSet hx
      have hle := le_mul_of_mem_nsmul_fourSet haD hbD hx
      refine ⟨x.toNat, ⟨?_, testBit_bitsetIter_iff.mpr ?_⟩, Int.toNat_of_nonneg hnn⟩
      · omega
      · rwa [Int.toNat_of_nonneg hnn]
  rw [← himg, Finset.card_image_of_injective _ Nat.cast_injective]

end BitsetRecurrence

/-! ### Finite Evaluation Theorem -/

section FiniteTheorem

/-- Search cap `C_h = max (h ^ 2) (maxRulerDiam h)` used in the finite computation and Shin's
upper bound. -/
def searchCap (h : ℕ) : ℕ :=
  max (h ^ 2) (maxRulerDiam h)

/-- Definitional unfolding of `searchCap`. -/
theorem searchCap_def (h : ℕ) : searchCap h = max (h ^ 2) (maxRulerDiam h) := by
  rfl

/-- Exact universal four-point diameter for all `2 ≤ h ≤ 20`: `universalDiameter h 4 =
maxRulerDiam h` for `2 ≤ h ≤ 10` and
`universalDiameter h 4 = rigidityDiam h = (h - 3) * (h - 1)` for `11 ≤ h ≤ 20`. -/
theorem theorem_finite {h : ℕ} (hh : 2 ≤ h) (hh20 : h ≤ 20) :
    universalDiameter h 4 = if h ≤ 10 then maxRulerDiam h else rigidityDiam h := by
  by_cases h10 : h ≤ 10
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h10).elim)]
    have hub := universalDiameter_le_target_of_le_sixteen hh (by omega)
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h10).elim)] at hub
    exact le_antisymm hub (maxRulerDiam_le_universalDiameter hh h10)
  · rw [ite_eq_right_iff.mpr (fun hp ↦ (h10 hp).elim)]
    have hlb : rigidityDiam h ≤ universalDiameter h 4 :=
      rigidityDiam_le_universalDiameter (by omega)
    by_cases h16 : h ≤ 16
    · have hub := universalDiameter_le_target_of_le_sixteen hh h16
      rw [ite_eq_right_iff.mpr (fun hp ↦ (h10 hp).elim)] at hub
      exact le_antisymm hub hlb
    · exact le_antisymm (theorem_uniform_upper (by omega)) hlb

/-- First branch of `\label{thm:finite}`: for `2 ≤ h ≤ 10`,
`universalDiameter h 4 = maxRulerDiam h`. -/
theorem theorem_finite_le_ten {h : ℕ} (hh : 2 ≤ h) (hh10 : h ≤ 10) :
    universalDiameter h 4 = maxRulerDiam h := by
  rw [theorem_finite hh (by omega), ite_eq_left_iff.mpr (fun hn ↦ (hn hh10).elim)]

/-- Second branch of `\label{thm:finite}`: for `11 ≤ h ≤ 20`,
`universalDiameter h 4 = rigidityDiam h = (h - 3) * (h - 1)`. -/
theorem theorem_finite_eleven_to_twenty {h : ℕ} (hh11 : 11 ≤ h) (hh20 : h ≤ 20) :
    universalDiameter h 4 = rigidityDiam h := by
  rw [theorem_finite (by omega) hh20, ite_eq_right_iff.mpr (fun hp ↦ by omega)]

/-- Shin's upper bound: for every `h ≥ 2`,
`universalDiameter h 4 ≤ max (h ^ 2) (maxRulerDiam h)`. -/
theorem universalDiameter_le_max_sq_maxRulerDiam {h : ℕ} (hh : 2 ≤ h) :
    universalDiameter h 4 ≤ max (h ^ 2) (maxRulerDiam h) := by
  by_cases h10 : h ≤ 10
  · rw [theorem_finite_le_ten hh h10]
    exact le_max_right _ _
  · by_cases h16 : h ≤ 16
    · rw [theorem_finite_eleven_to_twenty (by omega) (by omega), rigidityDiam_def]
      refine le_trans ?_ (le_max_left _ _)
      have h1 : h - 3 ≤ h := Nat.sub_le h 3
      have h2 : h - 1 ≤ h := Nat.sub_le h 1
      calc (h - 3) * (h - 1) ≤ h * h := Nat.mul_le_mul h1 h2
        _ = h ^ 2 := (sq h).symm
    · refine (theorem_uniform_upper (by omega)).trans (le_trans ?_ (le_max_left _ _))
      rw [rigidityDiam_def]
      calc (h - 3) * (h - 1) ≤ h * h := Nat.mul_le_mul (Nat.sub_le h 3) (Nat.sub_le h 1)
        _ = h ^ 2 := (sq h).symm

end FiniteTheorem

end Papers.arxiv_2610_02216

end
