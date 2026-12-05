module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Ashley, Håvard Bakke Bjerkevik,
   Justin Curry, Riley Decker, Robert Green, "Counting Barcodes with the same Betti Curve",
   arXiv:2602.09011, https://arxiv.org/abs/2602.09011v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09011.Barcodes
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

/-!
# Schmidt–Bincer Recursive Formula and Concrete Barcode Counts

This module formalizes Section 2.3 and the concrete fiber-cardinality
evaluations of *Counting Barcodes with the same Betti Curve* (`arXiv:2602.09011v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_09011.FitsUnder`, `Papers.arxiv_2602_09011.fitsUnder_def`, and
  `Papers.arxiv_2602_09011.fitsUnder_iff_ne_zero`: the Young-diagram containment relation
  $Y \sqsubset X$ on `BettiCurve (n + 1)` (`Antitone Y`, `Y 0 = X 0`, and `∀ i, Y i ≤ X i`,
  equivalently `∀ i ≠ 0, Y i ≤ X i`), together with decidability and `Fintype` instances for
  `{Y : BettiCurve (n + 1) // FitsUnder Y β}`.
* `Papers.arxiv_2602_09011.initialIntervalsBarcode` and
  `Papers.arxiv_2602_09011.eq_initialIntervalsBarcode_of_startsAtZero`: construction and
  uniqueness of the initial-interval multiset $\overline{Y}$ supported on $[0, k + 1)$ with
  Betti curve $Y$.
* `Papers.arxiv_2602_09011.barcFiberEquivSigma` and
  `Papers.arxiv_2602_09011.schmidt_bincer_recursion`: fiber decomposition equivalence and
  Theorem 2.7 (Schmidt–Bincer recursion, Equation 4.21):
  $|\mathbf{Barc}(\beta)| = \sum_{Y \sqsubset \beta} |\mathbf{Barc}(\beta - Y)|$.
* `Papers.arxiv_2602_09011.tailBetti`, `Papers.arxiv_2602_09011.barcFiberEquivTail`, and
  `Papers.arxiv_2602_09011.schmidt_bincer_recursion_tail`: reduction of Betti curves with
  $\beta(0) = 0$ to length $n$ and the shifted recursion.
* `Papers.arxiv_2602_09011.card_barcFiber_121`,
  `Papers.arxiv_2602_09011.card_barcFiber_232`, and
  `Papers.arxiv_2602_09011.card_barcFiber_23111`: exact counts $|\mathbf{Barc}(1,2,1)| = 5$,
  $|\mathbf{Barc}(2,3,2)| = 13$, and $|\mathbf{Barc}(2,3,1,1,1)| = 32$.

## Source correspondence

`arxiv-version-v1.tex`:
* Example 2.6 (`card_barcFiber_121`: $K(\alpha_1 + 2\alpha_2 + \alpha_3) = 5$).
* Section 2.3: definition of $Y \sqsubset X$ (`FitsUnder`,
  `fitsUnder_iff_ne_zero`), Theorem 2.7 (Schmidt–Bincer Equation 4.21,
  `schmidt_bincer_recursion`), fiber partition proof (`barcFiberEquivSigma`), and length-reduction
  remark (`tailBetti`, `schmidt_bincer_recursion_tail`).
* Section 1.2 / Figure 1 and Section 4: concrete counts
  `card_barcFiber_232` ($13$) and `card_barcFiber_23111` ($32$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_09011

open Multiset

/-! ### Young-Diagram Containment `FitsUnder` -/

/-- Young-diagram containment `Y sqsubset X` on Betti curves of length `n + 1`: `Y` is
non-increasing (`Antitone Y`), agrees with `X` at index `0`, and satisfies `Y i ≤ X i` at all
indices `i : Fin (n + 1)`. -/
@[expose] def FitsUnder {n : ℕ} (Y X : BettiCurve (n + 1)) : Prop :=
  Antitone Y ∧ Y 0 = X 0 ∧ ∀ i : Fin (n + 1), Y i ≤ X i

theorem fitsUnder_def {n : ℕ} (Y X : BettiCurve (n + 1)) :
    FitsUnder Y X ↔ Antitone Y ∧ Y 0 = X 0 ∧ ∀ i : Fin (n + 1), Y i ≤ X i :=
  Iff.rfl

/-- Characterization of `FitsUnder Y X` matching the three conditions of `Y ⊏ X` in the source:
`Y` is antitone, `Y 0 = X 0`, and `Y i ≤ X i` for all `i ≠ 0`. -/
theorem fitsUnder_iff_ne_zero {n : ℕ} (Y X : BettiCurve (n + 1)) :
    FitsUnder Y X ↔ Antitone Y ∧ Y 0 = X 0 ∧ ∀ i : Fin (n + 1), i ≠ 0 → Y i ≤ X i := by
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i _ ↦ h3 i⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i ↦ ?_⟩⟩
  by_cases hi : i = 0
  · subst hi
    exact le_of_eq h2
  · exact h3 i hi

instance instDecidablePredFitsUnder {n : ℕ} (β : BettiCurve (n + 1)) :
    DecidablePred (FitsUnder · β) :=
  fun Y ↦ inferInstanceAs (Decidable (Antitone Y ∧ Y 0 = β 0 ∧ ∀ i, Y i ≤ β i))

instance instFintypeFitsUnder {n : ℕ} (β : BettiCurve (n + 1)) :
    Fintype {Y : BettiCurve (n + 1) // FitsUnder Y β} where
  elems := ((Fintype.piFinset fun i : Fin (n + 1) ↦ Finset.Iic (β i)).filter
    (fun Y ↦ FitsUnder Y β)).subtype (fun Y ↦ FitsUnder Y β)
  complete Y := by
    simp only [Finset.mem_subtype, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
    exact ⟨Y.2.2.2, Y.2⟩

/-! ### Initial Intervals and `initialIntervalsBarcode` -/

/-- The initial interval `[0, k + 1)` in `Interval (n + 1)` for `k : Fin (n + 1)`. -/
@[expose] def initInterval {n : ℕ} (k : Fin (n + 1)) : Interval (n + 1) :=
  Interval.mk' 0 k.succ (Fin.succ_pos k)

@[simp]
theorem initInterval_birth {n : ℕ} (k : Fin (n + 1)) : (initInterval k).birth = 0 := rfl

@[simp]
theorem initInterval_death {n : ℕ} (k : Fin (n + 1)) : (initInterval k).death = k.succ := rfl

@[simp]
theorem initInterval_contains_iff {n : ℕ} (k i : Fin (n + 1)) :
    (initInterval k).contains i ↔ i ≤ k := by
  simp only [initInterval, Interval.mk'_contains_iff, Fin.le_def, Fin.lt_def, Fin.val_zero,
    Fin.val_castSucc, Fin.val_succ]
  omega

/-- The right-endpoint index `death - 1 : Fin (n + 1)` of an interval in `Interval (n + 1)`. -/
@[expose] def deathPred {n : ℕ} (I : Interval (n + 1)) : Fin (n + 1) :=
  ⟨I.death.val - 1, by
    have h1 : I.death.val ≤ n + 1 := Nat.lt_succ_iff.mp I.death.isLt
    have h2 : 0 < I.death.val := lt_of_le_of_lt (Nat.zero_le _) I.birth_lt_death
    omega⟩

@[simp]
theorem deathPred_initInterval {n : ℕ} (k : Fin (n + 1)) :
    deathPred (initInterval k) = k := by
  ext
  simp [deathPred]

private theorem interval_ext {n : ℕ} {I J : Interval n}
    (hb : I.birth = J.birth) (hd : I.death = J.death) : I = J := by
  apply Subtype.ext
  exact Prod.ext hb hd

theorem initInterval_deathPred_of_birth_eq_zero {n : ℕ} {I : Interval (n + 1)}
    (hI : I.birth = 0) : initInterval (deathPred I) = I := by
  apply interval_ext
  · exact hI.symm
  · ext
    simp only [initInterval_death, deathPred, Fin.val_succ]
    have h2 : 0 < I.death.val := lt_of_le_of_lt (Nat.zero_le _) I.birth_lt_death
    omega

theorem contains_iff_le_deathPred_of_birth_eq_zero {n : ℕ} {I : Interval (n + 1)}
    (hI : I.birth = 0) (i : Fin (n + 1)) :
    I.contains i ↔ i ≤ deathPred I := by
  conv_lhs => rw [← initInterval_deathPred_of_birth_eq_zero hI]
  exact initInterval_contains_iff (deathPred I) i

theorem contains_zero_iff_birth_eq_zero {n : ℕ} (I : Interval (n + 1)) :
    I.contains 0 ↔ I.birth = 0 := by
  simp only [Interval.contains_def, Fin.castSucc_zero, Fin.le_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ I.birth_lt_death⟩⟩

/-- Multiplicity of `[0, k + 1)` in `initialIntervalsBarcode Y`: `Y k - Y (k + 1)` for `k < n`,
and `Y (Fin.last n)` for `k = Fin.last n`. -/
@[expose] def initMultiplicity {n : ℕ} (Y : BettiCurve (n + 1)) (k : Fin (n + 1)) : ℕ :=
  if hk : k.val < n then Y k - Y ⟨k.val + 1, Nat.succ_lt_succ hk⟩ else Y k

/-- The barcode `Ȳ` supported on initial intervals `[0, k + 1)` with Betti curve `Y` whenever
`Y` is antitone. -/
@[expose] def initialIntervalsBarcode {n : ℕ} (Y : BettiCurve (n + 1)) : Barcode (n + 1) :=
  ∑ k : Fin (n + 1), initMultiplicity Y k • ({initInterval k} : Barcode (n + 1))

theorem birth_eq_zero_of_mem_initialIntervalsBarcode {n : ℕ} (Y : BettiCurve (n + 1))
    {I : Interval (n + 1)} (hI : I ∈ initialIntervalsBarcode Y) : I.birth = 0 := by
  rw [initialIntervalsBarcode, Multiset.mem_sum] at hI
  rcases hI with ⟨k, _, hk⟩
  rw [Multiset.mem_nsmul] at hk
  rcases hk with ⟨_, hmem⟩
  rw [Multiset.mem_singleton] at hmem
  subst hmem
  rfl

private theorem sum_initMultiplicity_ge {n : ℕ} {Y : BettiCurve (n + 1)} (hY : Antitone Y)
    (d : ℕ) : ∀ (i : Fin (n + 1)), n - i.val = d →
    (∑ k : Fin (n + 1), if i ≤ k then initMultiplicity Y k else 0) = Y i := by
  induction d with
  | zero =>
    intro i hi
    have hin : i = Fin.last n := by
      ext
      simp only [Fin.val_last]
      omega
    subst hin
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [initMultiplicity]
    · intro k _ hk
      have hnot : ¬ Fin.last n ≤ k := fun hle ↦ hk (le_antisymm (Fin.le_last k) hle)
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  | succ d ih =>
    intro i hi
    have hlt : i.val < n := by omega
    let i' : Fin (n + 1) := ⟨i.val + 1, Nat.succ_lt_succ hlt⟩
    have hsplit : ∀ k : Fin (n + 1),
        (if i ≤ k then initMultiplicity Y k else 0) =
          (if k = i then initMultiplicity Y k else 0) +
            (if i' ≤ k then initMultiplicity Y k else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki
        have hnot : ¬ i' ≤ k := by simp [i', Fin.le_def]
        simp [hnot]
      · have heq : (i ≤ k) ↔ (i' ≤ k) := by
          simp only [i', Fin.le_def, Fin.ext_iff] at hki ⊢
          omega
        by_cases hik : i ≤ k
        · have hi'k : i' ≤ k := heq.mp hik
          simp [hki, hik, hi'k]
        · have hi'k : ¬ i' ≤ k := fun h ↦ hik (heq.mpr h)
          simp [hki, hik, hi'k]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hfirst : (∑ k : Fin (n + 1), if k = i then initMultiplicity Y k else 0) =
        initMultiplicity Y i := by simp
    have hsecond : (∑ k : Fin (n + 1), if i' ≤ k then initMultiplicity Y k else 0) = Y i' :=
      ih i' (by simp [i']; omega)
    rw [hfirst, hsecond]
    simp only [initMultiplicity, hlt, ↓reduceDIte]
    have hle : Y i' ≤ Y i := hY (by simp [i', Fin.le_def])
    change (Y i - Y i') + Y i' = Y i
    omega

@[simp]
theorem bettiCurve_initialIntervalsBarcode {n : ℕ} {Y : BettiCurve (n + 1)} (hY : Antitone Y) :
    bettiCurve (initialIntervalsBarcode Y) = Y := by
  ext i
  rw [initialIntervalsBarcode, bettiCurve_sum]
  simp only [Finset.sum_apply, bettiCurve_nsmul, Pi.smul_apply, bettiCurve_singleton,
    initInterval_contains_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact sum_initMultiplicity_ge hY (n - i.val) i rfl

/-- Uniqueness of the initial-interval representation: any barcode `B` supported on intervals
starting at `0` equals `initialIntervalsBarcode (bettiCurve B)`. -/
theorem eq_initialIntervalsBarcode_of_startsAtZero {n : ℕ} {B : Barcode (n + 1)}
    (hB : ∀ I ∈ B, I.birth = 0) :
    B = initialIntervalsBarcode (bettiCurve B) := by
  ext I
  rw [initialIntervalsBarcode, Multiset.count_sum']
  by_cases hI0 : I.birth = 0
  · have hI : I = initInterval (deathPred I) := (initInterval_deathPred_of_birth_eq_zero hI0).symm
    set k := deathPred I
    rw [hI]
    have hsum : (∑ j : Fin (n + 1),
        (initMultiplicity (bettiCurve B) j • ({initInterval j} : Barcode (n + 1))).count
          (initInterval k)) = initMultiplicity (bettiCurve B) k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        have hne : initInterval j ≠ initInterval k := fun h ↦ hjk (by
          simpa using congrArg deathPred h)
        simp [hne.symm]
      · intro hmem
        exact absurd (Finset.mem_univ k) hmem
    rw [hsum]
    simp only [initMultiplicity, bettiCurve_apply]
    split_ifs with hk
    · set k' : Fin (n + 1) := ⟨k.val + 1, Nat.succ_lt_succ hk⟩
      have hsub : B.filter (fun J ↦ J.contains k') ≤ B.filter (fun J ↦ J.contains k) := by
        rw [Multiset.le_iff_count]
        intro J
        by_cases hJ : J ∈ B
        · have hJ0 := hB J hJ
          simp only [Multiset.count_filter, contains_iff_le_deathPred_of_birth_eq_zero hJ0]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (le_trans (by simp [k', Fin.le_def]) h1) h2
          · exact Nat.zero_le _
          · exact le_rfl
        · simp [Multiset.count_filter, Multiset.count_eq_zero.mpr hJ]
      have hcard : (B.filter (fun J ↦ J.contains k) - B.filter (fun J ↦ J.contains k')).card =
          (B.filter (fun J ↦ J.contains k)).card -
            (B.filter (fun J ↦ J.contains k')).card := by
        have h := congrArg Multiset.card (tsub_add_cancel_of_le hsub)
        rw [Multiset.card_add] at h
        omega
      rw [← hcard, Multiset.count_eq_card_filter_eq]
      congr 1
      ext J
      by_cases hJ : J ∈ B
      · have hJ0 := hB J hJ
        have hiff : initInterval k = J ↔ deathPred J = k := by
          constructor
          · intro h
            subst h
            simp
          · intro h
            rw [← h, initInterval_deathPred_of_birth_eq_zero hJ0]
        simp only [Multiset.count_sub, Multiset.count_filter,
          contains_iff_le_deathPred_of_birth_eq_zero hJ0, hiff, k', Fin.le_def, Fin.ext_iff]
        split_ifs <;> omega
      · simp [Multiset.count_sub, Multiset.count_filter, Multiset.count_eq_zero.mpr hJ]
    · rw [Multiset.count_eq_card_filter_eq]
      congr 1
      ext J
      by_cases hJ : J ∈ B
      · have hJ0 := hB J hJ
        have hiff : initInterval k = J ↔ deathPred J = k := by
          constructor
          · intro h
            subst h
            simp
          · intro h
            rw [← h, initInterval_deathPred_of_birth_eq_zero hJ0]
        have hkn : k.val = n := by
          have := k.isLt
          omega
        have hJle := Nat.lt_succ_iff.mp (deathPred J).isLt
        simp only [Multiset.count_filter, contains_iff_le_deathPred_of_birth_eq_zero hJ0,
          hiff, Fin.le_def, Fin.ext_iff, hkn]
        split_ifs <;> omega
      · simp [Multiset.count_filter, Multiset.count_eq_zero.mpr hJ]
  · have hleft : B.count I = 0 :=
      Multiset.count_eq_zero.mpr fun hmem ↦ hI0 (hB I hmem)
    rw [hleft, eq_comm, Finset.sum_eq_zero]
    intro j _
    have hne : initInterval j ≠ I := fun h ↦ hI0 (h ▸ initInterval_birth j)
    simp only [Multiset.count_nsmul, Multiset.count_singleton, mul_eq_zero, ite_eq_right_iff,
      one_ne_zero, imp_false]
    exact Or.inr hne.symm

/-- Existence and uniqueness of the initial-interval barcode `Ȳ`: for any antitone Betti curve `Y`,
there is a unique barcode `B` whose intervals all start at `0` and satisfy `bettiCurve B = Y`. -/
theorem existsUnique_barcode_startsAtZero {n : ℕ} {Y : BettiCurve (n + 1)} (hY : Antitone Y) :
    ∃! B : Barcode (n + 1), (∀ I ∈ B, I.birth = 0) ∧ bettiCurve B = Y :=
  ⟨initialIntervalsBarcode Y,
    ⟨fun _ hI ↦ birth_eq_zero_of_mem_initialIntervalsBarcode Y hI,
      bettiCurve_initialIntervalsBarcode hY⟩,
    fun _ ⟨hB0, hBY⟩ ↦ hBY ▸ eq_initialIntervalsBarcode_of_startsAtZero hB0⟩

/-! ### Theorem 2.7: Schmidt–Bincer Recursion -/

/-- The sub-multiset of intervals in `B` that start at `0`. -/
@[expose] def initialSubbarcode {n : ℕ} (B : Barcode (n + 1)) : Barcode (n + 1) :=
  B.filter (fun I ↦ I.birth = 0)

theorem initialSubbarcode_le {n : ℕ} (B : Barcode (n + 1)) :
    initialSubbarcode B ≤ B :=
  Multiset.filter_le _ B

theorem fitsUnder_bettiCurve_initialSubbarcode {n : ℕ} {β : BettiCurve (n + 1)}
    (X : BarcFiber β) :
    FitsUnder (bettiCurve (initialSubbarcode X.1)) β := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [bettiCurve_apply]
    refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun I ↦ ?_)
    by_cases hI : I ∈ initialSubbarcode X.1
    · have hI0 : I.birth = 0 := (Multiset.mem_filter.mp hI).2
      simp only [Multiset.count_filter, contains_iff_le_deathPred_of_birth_eq_zero hI0]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (le_trans hij h1) h2
      · exact Nat.zero_le _
      · exact le_rfl
    · simp [Multiset.count_filter, Multiset.count_eq_zero.mpr hI]
  · rw [← congrFun X.2 0]
    simp only [bettiCurve_apply, initialSubbarcode, Multiset.filter_filter]
    congr 2
    ext I
    simp [contains_zero_iff_birth_eq_zero]
  · intro i
    rw [← congrFun X.2 i]
    simp only [bettiCurve_apply]
    exact Multiset.card_le_card (Multiset.filter_le_filter _ (initialSubbarcode_le X.1))

theorem initialSubbarcode_eq_initialIntervalsBarcode {n : ℕ} (B : Barcode (n + 1)) :
    initialSubbarcode B = initialIntervalsBarcode (bettiCurve (initialSubbarcode B)) :=
  eq_initialIntervalsBarcode_of_startsAtZero fun _ hI ↦ (Multiset.mem_filter.mp hI).2

/-- Equivalence classes of `~` on `BarcFiber β` (sharing the same `initialSubbarcode`) are in
bijection with `{Y : BettiCurve (n + 1) // FitsUnder Y β}` via `Y ↦ initialIntervalsBarcode Y`. -/
theorem initialSubbarcode_eq_initialIntervalsBarcode_iff {n : ℕ} {β : BettiCurve (n + 1)}
    (X : BarcFiber β) (Y : {Y : BettiCurve (n + 1) // FitsUnder Y β}) :
    initialSubbarcode X.1 = initialIntervalsBarcode Y.1 ↔
      bettiCurve (initialSubbarcode X.1) = Y.1 :=
  ⟨fun h ↦ by rw [h, bettiCurve_initialIntervalsBarcode Y.2.1],
    fun h ↦ by rw [initialSubbarcode_eq_initialIntervalsBarcode X.1, h]⟩

/-- The fiber decomposition equivalence of Theorem 2.7: partitioning `BarcFiber β` according to
the Betti curve `Y` of the sub-multiset of intervals starting at `0` identifies `BarcFiber β`
with `Σ Y : {Y : BettiCurve (n + 1) // FitsUnder Y β}, BarcFiber (β - Y.1)`. -/
def barcFiberEquivSigma {n : ℕ} (β : BettiCurve (n + 1)) :
    BarcFiber β ≃
      Σ Y : {Y : BettiCurve (n + 1) // FitsUnder Y β}, BarcFiber (β - Y.1) where
  toFun X :=
    ⟨⟨bettiCurve (initialSubbarcode X.1), fitsUnder_bettiCurve_initialSubbarcode X⟩,
      ⟨X.1 - initialIntervalsBarcode (bettiCurve (initialSubbarcode X.1)), by
        have hle : initialIntervalsBarcode (bettiCurve (initialSubbarcode X.1)) ≤ X.1 := by
          rw [← initialSubbarcode_eq_initialIntervalsBarcode X.1]
          exact initialSubbarcode_le X.1
        rw [bettiCurve_sub hle, X.2]
        exact congrArg (β - ·)
          (bettiCurve_initialIntervalsBarcode (fitsUnder_bettiCurve_initialSubbarcode X).1)⟩⟩
  invFun p :=
    ⟨p.2.1 + initialIntervalsBarcode p.1.1, by
      rw [bettiCurve_add, p.2.2, bettiCurve_initialIntervalsBarcode p.1.2.1]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply]
      have hle := p.1.2.2.2 i
      omega⟩
  left_inv X := by
    ext : 1
    dsimp only
    have hle : initialIntervalsBarcode (bettiCurve (initialSubbarcode X.1)) ≤ X.1 := by
      rw [← initialSubbarcode_eq_initialIntervalsBarcode X.1]
      exact initialSubbarcode_le X.1
    exact tsub_add_cancel_of_le hle
  right_inv p := by
    rcases p with ⟨⟨Y, hY⟩, ⟨Z, hZ⟩⟩
    have hZ0 : initialSubbarcode Z = 0 := by
      rw [← Multiset.card_eq_zero]
      have hcard : (initialSubbarcode Z).card = bettiCurve Z 0 := by
        simp [initialSubbarcode, bettiCurve_apply, contains_zero_iff_birth_eq_zero]
      rw [hcard, hZ]
      simp [Pi.sub_apply, hY.2.1]
    have hinit : initialSubbarcode (Z + initialIntervalsBarcode Y) =
        initialIntervalsBarcode Y := by
      rw [initialSubbarcode, Multiset.filter_add, ← initialSubbarcode, hZ0, zero_add,
        Multiset.filter_eq_self.mpr fun I hI ↦ birth_eq_zero_of_mem_initialIntervalsBarcode Y hI]
    have hY' : bettiCurve (initialSubbarcode (Z + initialIntervalsBarcode Y)) = Y := by
      rw [hinit, bettiCurve_initialIntervalsBarcode hY.1]
    refine Sigma.ext (Subtype.ext hY') ?_
    dsimp only
    rw [Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hY'])]
    dsimp only
    rw [hY', add_tsub_cancel_right]

/-- **Theorem 2.7** (Schmidt–Bincer recursion, Equation 4.21): for any Betti curve `β` of
length `n + 1`, the fiber cardinality decomposes as a sum over all `Y` fitting under `β`. -/
theorem schmidt_bincer_recursion {n : ℕ} (β : BettiCurve (n + 1)) :
    Fintype.card (BarcFiber β) =
      ∑ Y : {Y : BettiCurve (n + 1) // FitsUnder Y β},
        Fintype.card (BarcFiber (β - Y.1)) := by
  rw [Fintype.card_congr (barcFiberEquivSigma β), Fintype.card_sigma]

/-! ### Length Reduction via `tailBetti` -/

/-- Drop the initial entry `β 0` of a Betti curve of length `n + 1`, yielding a Betti curve of
length `n`. -/
@[expose] def tailBetti {n : ℕ} (β : BettiCurve (n + 1)) : BettiCurve n :=
  fun k ↦ β k.succ

/-- Shift an interval `[a, b)` in `Interval n` right by `1` to `[a + 1, b + 1)` in
`Interval (n + 1)`. -/
@[expose] def succInterval {n : ℕ} (J : Interval n) : Interval (n + 1) :=
  Interval.mk' J.birth.succ J.death.succ (Fin.succ_lt_succ_iff.mpr J.birth_lt_death)

/-- Shift an interval `[a, b)` in `Interval (n + 1)` with `a ≠ 0` left by `1` to `[a - 1, b - 1)`
in `Interval n`. -/
@[expose] def predInterval {n : ℕ} (I : Interval (n + 1)) (hI : I.birth ≠ 0) : Interval n :=
  Interval.mk' (I.birth.pred hI)
    (I.death.pred (Fin.ne_of_gt ((Fin.pos_iff_ne_zero.mpr hI).trans I.birth_lt_death)))
    (by
      simp only [Fin.lt_def, Fin.val_pred]
      have h1 : 0 < I.birth.val := Fin.pos_iff_ne_zero.mpr hI
      have h2 : I.birth.val < I.death.val := I.birth_lt_death
      omega)

@[simp]
theorem predInterval_succInterval {n : ℕ} (J : Interval n) :
    predInterval (succInterval J) (Fin.succ_ne_zero _) = J := by
  apply interval_ext <;> ext <;> simp [predInterval, succInterval]

@[simp]
theorem succInterval_predInterval {n : ℕ} (I : Interval (n + 1)) (hI : I.birth ≠ 0) :
    succInterval (predInterval I hI) = I := by
  apply interval_ext <;> ext <;> simp [predInterval, succInterval]

@[simp]
theorem succInterval_contains_zero {n : ℕ} (J : Interval n) :
    ¬ (succInterval J).contains 0 := by
  simp [succInterval, Interval.contains_def]

@[simp]
theorem succInterval_contains_succ {n : ℕ} (J : Interval n) (k : Fin n) :
    (succInterval J).contains k.succ ↔ J.contains k := by
  simp [succInterval, Interval.contains_def]

theorem predInterval_contains_iff {n : ℕ} (I : Interval (n + 1)) (hI : I.birth ≠ 0) (k : Fin n) :
    (predInterval I hI).contains k ↔ I.contains k.succ := by
  rw [← succInterval_contains_succ, succInterval_predInterval]

private theorem birth_ne_zero_of_bettiCurve_zero {n : ℕ} {B : Barcode (n + 1)}
    (h0 : bettiCurve B 0 = 0) {I : Interval (n + 1)} (hI : I ∈ B) : I.birth ≠ 0 := by
  intro hI0
  have hpos : 1 ≤ bettiCurve B 0 := by
    rw [bettiCurve_apply]
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨I, Multiset.mem_filter.mpr
      ⟨hI, (contains_zero_iff_birth_eq_zero I).mpr hI0⟩⟩
  omega

private theorem bettiCurve_pmap_predInterval {n : ℕ} (B : Barcode (n + 1))
    (hB : ∀ I ∈ B, I.birth ≠ 0) (k : Fin n) :
    bettiCurve (B.pmap predInterval hB) k = bettiCurve B k.succ := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons I B ih =>
    have hI : I.birth ≠ 0 := hB I (Multiset.mem_cons_self I B)
    have hB' : ∀ J ∈ B, J.birth ≠ 0 := fun J hJ ↦ hB J (Multiset.mem_cons_of_mem hJ)
    rw [Multiset.pmap_cons, bettiCurve_cons, bettiCurve_cons, ih hB']
    simp only [predInterval_contains_iff I hI k]

private theorem map_succInterval_pmap_predInterval {n : ℕ} (B : Barcode (n + 1))
    (hB : ∀ I ∈ B, I.birth ≠ 0) :
    (B.pmap predInterval hB).map succInterval = B := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons I B ih =>
    have hI : I.birth ≠ 0 := hB I (Multiset.mem_cons_self I B)
    have hB' : ∀ J ∈ B, J.birth ≠ 0 := fun J hJ ↦ hB J (Multiset.mem_cons_of_mem hJ)
    rw [Multiset.pmap_cons, Multiset.map_cons, succInterval_predInterval I hI, ih hB']

private theorem pmap_predInterval_map_succInterval {n : ℕ} (B' : Barcode n)
    (hB : ∀ I ∈ B'.map succInterval, I.birth ≠ 0) :
    (B'.map succInterval).pmap predInterval hB = B' := by
  induction B' using Multiset.induction_on with
  | empty => simp
  | cons J B' ih =>
    have hB'' : ∀ I ∈ B'.map succInterval, I.birth ≠ 0 :=
      fun I hI ↦ hB I (by simp [hI])
    simp only [Multiset.map_cons, Multiset.pmap_cons, predInterval_succInterval, ih hB'']

/-- When `β 0 = 0`, no interval in a barcode of `BarcFiber β` can start at `0`, so shifting
endpoints by `1` gives a bijection `BarcFiber β ≃ BarcFiber (tailBetti β)`. -/
def barcFiberEquivTail {n : ℕ} {β : BettiCurve (n + 1)} (h0 : β 0 = 0) :
    BarcFiber β ≃ BarcFiber (tailBetti β) where
  toFun B :=
    ⟨B.1.pmap predInterval
      (fun _ hI ↦ birth_ne_zero_of_bettiCurve_zero (B.2.symm ▸ h0) hI), by
      ext k
      rw [bettiCurve_pmap_predInterval]
      exact congrFun B.2 k.succ⟩
  invFun B' :=
    ⟨B'.1.map succInterval, by
      ext i
      refine Fin.cases ?_ ?_ i
      · rw [h0, bettiCurve_apply, Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro I hI
        rcases Multiset.mem_map.mp hI with ⟨J, _, rfl⟩
        exact succInterval_contains_zero J
      · intro k
        change bettiCurve (B'.1.map succInterval) k.succ = tailBetti β k
        rw [← congrFun B'.2 k]
        simp [bettiCurve_apply, Multiset.filter_map]⟩
  left_inv B := by
    ext : 1
    exact map_succInterval_pmap_predInterval B.1 _
  right_inv B' := by
    ext : 1
    exact pmap_predInterval_map_succInterval B'.1 _

/-- Shifted Schmidt–Bincer recursion reducing a Betti curve of length `n + 1` to Betti curves of
length `n` via `tailBetti (β - Y)`. -/
theorem schmidt_bincer_recursion_tail {n : ℕ} (β : BettiCurve (n + 1)) :
    Fintype.card (BarcFiber β) =
      ∑ Y : {Y : BettiCurve (n + 1) // FitsUnder Y β},
        Fintype.card (BarcFiber (tailBetti (β - Y.1))) := by
  rw [schmidt_bincer_recursion]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  have h0 : (β - Y.1) 0 = 0 := by simp [Pi.sub_apply, Y.2.2.1]
  exact Fintype.card_congr (barcFiberEquivTail h0)

/-! ### Base Cases and Concrete Evaluations -/

@[simp]
theorem card_barcFiber_zero (β : BettiCurve 0) : Fintype.card (BarcFiber β) = 1 := by
  have huniv : (Finset.univ : Finset (BarcFiber β)) =
      {⟨0, by ext i; exact Fin.elim0 i⟩} := by
    ext B
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext I : 2
    exfalso
    have hlt := I.birth_lt_death
    have hd := I.death.isLt
    omega
  rw [← Finset.card_univ, huniv, Finset.card_singleton]

@[simp]
theorem card_barcFiber_one (β : BettiCurve 1) : Fintype.card (BarcFiber β) = 1 := by
  rw [schmidt_bincer_recursion_tail]
  rw [Fintype.sum_eq_single
    ⟨β, ⟨fun i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j], rfl, fun _ ↦ le_rfl⟩⟩]
  · exact card_barcFiber_zero _
  · intro ⟨Y, hY⟩ hne
    exfalso
    apply hne
    ext i
    rw [Fin.eq_zero i]
    exact hY.2.1

theorem card_barcFiber_two (β : BettiCurve 2) :
    Fintype.card (BarcFiber β) = min (β 0) (β 1) + 1 := by
  rw [schmidt_bincer_recursion_tail]
  simp only [card_barcFiber_one, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [← Fintype.card_fin (min (β 0) (β 1) + 1)]
  refine Fintype.card_congr (Equiv.mk
    (fun Y ↦ ⟨Y.1 1, Nat.lt_succ_of_le
      (le_min (Y.2.2.1 ▸ Y.2.1 (show (0 : Fin 2) ≤ 1 by decide)) (Y.2.2.2 1))⟩)
    (fun k ↦ ⟨![β 0, k.1], by
      refine ⟨?_, rfl, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all only [Fin.isValue, Nat.reduceAdd, Fin.mk_one, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Fin.zero_eta, Matrix.cons_val_zero,
            Fin.zero_lt_one, not_le_of_gt, le_rfl]
        exact le_trans (Nat.le_of_lt_succ k.2) (min_le_left _ _)
      · intro i
        fin_cases i
        · exact le_rfl
        · exact le_trans (Nat.le_of_lt_succ k.2) (min_le_right _ _)⟩)
    (fun ⟨Y, hY⟩ ↦ by
      ext i
      fin_cases i
      · exact hY.2.1.symm
      · rfl)
    (fun k ↦ by ext; rfl))

/-- Example 2.6: `|\mathbf{Barc}(1, 2, 1)| = 5` (corresponding to
$K(\alpha_1 + 2\alpha_2 + \alpha_3) = 5$). -/
theorem card_barcFiber_121 : Fintype.card (BarcFiber ![1, 2, 1]) = 5 := by
  rw [schmidt_bincer_recursion_tail]
  simp only [card_barcFiber_two]
  decide

/-- Section 1.2 / Figure 1: `|\mathbf{Barc}(2, 3, 2)| = 13`. -/
theorem card_barcFiber_232 : Fintype.card (BarcFiber ![2, 3, 2]) = 13 := by
  rw [schmidt_bincer_recursion_tail]
  simp only [card_barcFiber_two]
  decide

/-- Section 4: `|\mathbf{Barc}(2, 3, 1, 1, 1)| = 32`. -/
theorem card_barcFiber_23111 : Fintype.card (BarcFiber ![2, 3, 1, 1, 1]) = 32 := by
  rw [schmidt_bincer_recursion_tail]
  simp only [schmidt_bincer_recursion_tail]
  decide

end Papers.arxiv_2602_09011
