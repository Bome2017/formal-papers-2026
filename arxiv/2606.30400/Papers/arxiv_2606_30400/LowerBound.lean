module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Whitmeyer, "What to Expect When
   You're Expecting", arXiv:2606.30400 (2026-06-29), https://arxiv.org/abs/2606.30400.
   Original paper copyright (c) 2026 Mark Whitmeyer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2606_30400.Defs
public import Papers.arxiv_2606_30400.FiniteExtension
public import Papers.arxiv_2606_30400.StableRealization

import PaperLib.Combinatorics.Enumerative.Multinomial.Deficient

/-!
# Odd- and Even-Dimensional Lower Bounds and the Main Theorem

Formalization of Section 1.4 (`expecting.tex`, lines 367–428) and the main theorem in Section 1
(`expecting.tex`, lines 56–59) of Mark Whitmeyer, *What to Expect When You're Expecting*
(`arXiv:2606.30400`). Assembling the zero-sum exchangeable signed measure `oddSignedMeasure k W`
from `exists_weights_finex`, computing its hypergeometric `k`-marginal projections, and applying
`sum_mul_coeffD_eq` with `exists_stableRealization_ne_sum` yields `σ(2k + 1) > k` and
`σ(2k + 2) > k`, hence `σ(n) = ⌈n / 2⌉` for every `n ≥ 2`.

## Main declarations

* `wordCount`, `wordSetOn`, `card_wordSetOn`, `wordRealVec`, and `wordUniformMeasure` — letter
  counts, multinomial word shells, injective real embeddings, and uniform word measures `[N]`.
* `oddPosMeasure`, `oddNegMeasure`, `mutuallySingular_oddPosMeasure_oddNegMeasure`,
  `oddSignedMeasure`, `oddSupportSet`, `exists_finset_zero_sum_support_oddSignedMeasure`, and
  `signedIntegral_oddSignedMeasure` — signed exchangeable measure `Λ` on `{a | ∑ i, a i = 0}`.
* `signedIntegral_oddSignedMeasure_proj`, `signedIntegral_oddSignedMeasure_abs_eq_zero`, and
  `signedIntegral_oddSignedMeasure_mul_log_eq` — hypergeometric `k`-projection formulas.
* `exists_odd_counterexample`, `not_isSumExpectationDeterminedByMarginals_two_mul_add_one`,
  `odd_lower_bound`, `exists_even_counterexample`,
  `not_isSumExpectationDeterminedByMarginals_two_mul_add_two`, and `even_lower_bound` — lower bounds
  in odd and even dimensions.
* `marginalDegreeOfSums_eq_ceil_half`, `marginalDegreeOfSums_eq_natCeil`,
  `isSumExpectationDeterminedByMarginals_iff`, `marginalDegreeOfSums_three`, and
  `marginalDegreeOfSums_four` — exact marginal degree `σ(n) = ⌈n / 2⌉` (`n ≥ 2`) and `n = 3, 4`.

## Source correspondence

* Section 1.4 (`expecting.tex`, lines 369–412): odd-dimensional lower bound
  (`exists_odd_counterexample`, `not_isSumExpectationDeterminedByMarginals_two_mul_add_one`,
  `odd_lower_bound`).
* Section 1.4 (`expecting.tex`, lines 414–420): even-dimensional lower bound
  (`exists_even_counterexample`, `not_isSumExpectationDeterminedByMarginals_two_mul_add_two`,
  `even_lower_bound`).
* Section 1 (`expecting.tex`, lines 56–59) and Section 1.4 (`expecting.tex`, lines 422–428): exact
  marginal degree of sums (`marginalDegreeOfSums_eq_ceil_half`, `marginalDegreeOfSums_eq_natCeil`,
  `isSumExpectationDeterminedByMarginals_iff`, `marginalDegreeOfSums_three`,
  `marginalDegreeOfSums_four`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

namespace Papers.arxiv_2606_30400

/-! ### Word counting, multinomial word shells, and uniform word measures -/

/-- Number of coordinates of a word `w : ι → Fin 5` equal to the alphabet symbol `a : Fin 5`. -/
def wordCount (ι : Type*) [Fintype ι] (w : ι → Fin 5) (a : Fin 5) : ℕ :=
  (Finset.univ.filter fun i ↦ w i = a).card
theorem wordCount_def (ι : Type*) [Fintype ι] (w : ι → Fin 5) (a : Fin 5) :
    wordCount ι w a = (Finset.univ.filter fun i ↦ w i = a).card := wordCount.eq_def ι w a

/-- The sum of all letter counts of `w : ι → Fin 5` equals `Fintype.card ι`. -/
@[simp, grind =] theorem sum_wordCount {ι : Type*} [Fintype ι] (w : ι → Fin 5) :
    ∑ a : Fin 5, wordCount ι w a = Fintype.card ι := by
  simp only [wordCount_def]
  exact (Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ) (t := Finset.univ)
    fun i _ ↦ Finset.mem_univ (w i)).symm.trans Finset.card_univ

/-- `countLength` of `wordCount ι w` equals `Fintype.card ι`. -/
@[simp, grind =] theorem countLength_wordCount {ι : Type*} [Fintype ι] (w : ι → Fin 5) :
    countLength (wordCount ι w) = Fintype.card ι := by rw [countLength_def, sum_wordCount]

/-- Summing `alphabetVal (w i)` across `i : ι` equals `countWeight (wordCount ι w)`. -/
theorem sum_alphabetVal_eq_countWeight_wordCount {ι : Type*} [Fintype ι] (w : ι → Fin 5) :
    ∑ i : ι, alphabetVal (w i) = countWeight (wordCount ι w) := by
  rw [countWeight_def, ← Finset.sum_fiberwise_of_maps_to (g := w) (t := Finset.univ)
    (fun i _ ↦ Finset.mem_univ (w i))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hconst : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ w i = a), alphabetVal (w i) =
      ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ w i = a), alphabetVal a :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, wordCount_def]

/-- The finite shell of all words `w : ι → Fin 5` whose letter-count profile is `N`. -/
def wordSetOn (ι : Type*) [Fintype ι] [DecidableEq ι] (N : Fin 5 → ℕ) : Finset (ι → Fin 5) :=
  Finset.univ.filter fun w ↦ wordCount ι w = N
theorem wordSetOn_def (ι : Type*) [Fintype ι] [DecidableEq ι] (N : Fin 5 → ℕ) :
    wordSetOn ι N = Finset.univ.filter fun w ↦ wordCount ι w = N := wordSetOn.eq_def ι N
@[simp, grind =] theorem mem_wordSetOn {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Fin 5 → ℕ}
    {w : ι → Fin 5} : w ∈ wordSetOn ι N ↔ wordCount ι w = N := by simp [wordSetOn_def]

/-- Distinct count vectors determine disjoint word shells `wordSetOn ι N`. -/
theorem disjoint_wordSetOn {ι : Type*} [Fintype ι] [DecidableEq ι] {N₁ N₂ : Fin 5 → ℕ}
    (h : N₁ ≠ N₂) : Disjoint (wordSetOn ι N₁) (wordSetOn ι N₂) :=
  Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
    h ((mem_wordSetOn.mp hw₁).symm.trans (mem_wordSetOn.mp hw₂))

/-- If `∑ a, N a ≠ Fintype.card ι`, then `wordSetOn ι N` is empty. -/
theorem wordSetOn_eq_empty_of_sum_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Fin 5 → ℕ}
    (hN : ∑ a, N a ≠ Fintype.card ι) : wordSetOn ι N = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hN ((mem_wordSetOn.mp hw) ▸ sum_wordCount w)

private def invAlphabetVal (z : ℤ) : Fin 5 :=
  if z = -2 then 0 else if z = -1 then 1 else if z = 1 then 3 else if z = 2 then 4 else 2
private lemma invAlphabetVal_zero : invAlphabetVal 0 = 2 := by decide
private lemma invAlphabetVal_alphabetVal (a : Fin 5) : invAlphabetVal (alphabetVal a) = a := by
  fin_cases a <;> simp [invAlphabetVal]
private lemma alphabetPalette_disjoint :
    PaperLib.Finset.IsDisjointNonzeroPalettes
      (fun a : {a : Fin 5 // a ≠ 2} ↦ ({alphabetVal a.1} : Finset ℤ)) := by
  rw [PaperLib.Finset.isDisjointNonzeroPalettes_iff]
  refine ⟨fun a ha ↦ a.2 (alphabetVal_injective
    ((Finset.mem_singleton.mp ha).symm.trans alphabetVal_two.symm)), fun a b hab ↦ ?_⟩
  dsimp only; rw [Finset.disjoint_singleton]
  exact fun heq ↦ hab (Subtype.ext (alphabetVal_injective heq))

/-- **Multinomial cardinality of `wordSetOn`.** Whenever `∑ a, N a = Fintype.card ι`, the number of
words in `wordSetOn ι N` equals `Nat.multinomial Finset.univ N`. -/
theorem card_wordSetOn {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Fin 5 → ℕ}
    (hN : ∑ a, N a = Fintype.card ι) : (wordSetOn ι N).card = Nat.multinomial Finset.univ N := by
  let L : {a : Fin 5 // a ≠ 2} → Finset ℤ := fun a ↦ {alphabetVal a.1}
  let k : {a : Fin 5 // a ≠ 2} → ℕ := fun a ↦ N a.1
  have hsum_sub : ∑ a : {a : Fin 5 // a ≠ 2}, k a + N 2 = Fintype.card ι := by
    have hsplit := (Finset.add_sum_erase Finset.univ N (Finset.mem_univ (2 : Fin 5))).symm
    have herase : ∑ a : {a : Fin 5 // a ≠ 2}, N a.1 = ∑ b ∈ Finset.univ.erase 2, N b :=
      Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ a.1⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    dsimp only [k]; omega
  have hbij : (wordSetOn ι N).card = (PaperLib.Finset.multiPaletteVectors ι L k).card := by
    refine Finset.card_nbij' (fun w i ↦ alphabetVal (w i)) (fun v i ↦ invAlphabetVal (v i))
      ?_ ?_ ?_ ?_
    · intro w hw; have hwN := mem_wordSetOn.mp (Finset.mem_coe.mp hw)
      refine Finset.mem_coe.mpr
        (PaperLib.Finset.mem_multiPaletteVectors.mpr ⟨fun i ↦ ?_, fun a ↦ ?_⟩)
      · dsimp only; exact if hi : w i = 2 then Or.inl (by rw [hi, alphabetVal_two])
          else Or.inr ⟨⟨w i, hi⟩, Finset.mem_singleton_self _⟩
      · have hfilt : (Finset.univ.filter fun i : ι ↦ alphabetVal (w i) ∈ L a) =
            Finset.univ.filter fun i : ι ↦ w i = a.1 := by
          ext i; simp [L, alphabetVal_injective.eq_iff]
        dsimp only; rw [hfilt, ← wordCount_def, hwN]
    · intro v hv
      obtain ⟨hvals, hcnt⟩ := PaperLib.Finset.mem_multiPaletteVectors.mp (Finset.mem_coe.mp hv)
      have hinv : ∀ i : ι, alphabetVal (invAlphabetVal (v i)) = v i := fun i ↦
        (hvals i).elim (fun h0 ↦ by rw [h0, invAlphabetVal_zero, alphabetVal_two])
          fun ⟨a, ha⟩ ↦ by rw [Finset.mem_singleton.mp ha, invAlphabetVal_alphabetVal]
      refine Finset.mem_coe.mpr (mem_wordSetOn.mpr ?_)
      have hne2 : ∀ b : Fin 5, b ≠ 2 → wordCount ι (fun i ↦ invAlphabetVal (v i)) b = N b := by
        intro b hb
        have hfilt : (Finset.univ.filter fun i : ι ↦ invAlphabetVal (v i) = b) =
            Finset.univ.filter fun i : ι ↦ v i ∈ L ⟨b, hb⟩ := by
          ext i; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ by rw [← hinv i, h], fun h ↦ by rw [h, invAlphabetVal_alphabetVal]⟩
        rw [wordCount_def, hfilt, hcnt ⟨b, hb⟩]
      dsimp only; funext b; by_cases hb : b = 2
      · subst hb; have htot := sum_wordCount (fun i : ι ↦ invAlphabetVal (v i))
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (2 : Fin 5))] at htot
        have hNtot : N 2 + ∑ x ∈ Finset.univ.erase 2, N x = Fintype.card ι := by
          rw [Finset.add_sum_erase Finset.univ N (Finset.mem_univ (2 : Fin 5)), hN]
        have hrest : ∑ x ∈ Finset.univ.erase 2, wordCount ι (fun i ↦ invAlphabetVal (v i)) x =
            ∑ x ∈ Finset.univ.erase 2, N x :=
          Finset.sum_congr rfl fun x hx ↦ hne2 x (Finset.ne_of_mem_erase hx)
        omega
      · exact hne2 b hb
    · exact fun w _ ↦ funext fun i ↦ invAlphabetVal_alphabetVal (w i)
    · intro v hv
      obtain ⟨hvals, _⟩ := PaperLib.Finset.mem_multiPaletteVectors.mp (Finset.mem_coe.mp hv)
      exact funext fun i ↦ (hvals i).elim
        (fun h0 ↦ by dsimp only; rw [h0, invAlphabetVal_zero, alphabetVal_two])
        fun ⟨a, ha⟩ ↦ by dsimp only; rw [Finset.mem_singleton.mp ha, invAlphabetVal_alphabetVal]
  rw [hbij, PaperLib.Finset.card_multiPaletteVectors alphabetPalette_disjoint k,
    show (∏ a : {a : Fin 5 // a ≠ 2}, (L a).card ^ k a) = 1 from
      Finset.prod_eq_one fun a _ ↦ by simp [L],
    mul_one, PaperLib.Nat.deficientMultinomial_eq_multinomial (by omega),
    show Fintype.card ι - ∑ a : {a : Fin 5 // a ≠ 2}, k a = N 2 by omega]
  let e : Option {a : Fin 5 // a ≠ 2} ≃ Fin 5 := Equiv.optionSubtypeNe (2 : Fin 5)
  rw [show Option.elim' (N 2) k = N ∘ e from funext fun o ↦ by cases o <;> rfl,
    Nat.multinomial, Nat.multinomial]
  simp only [Function.comp_apply, e.sum_comp N, e.prod_comp fun b ↦ (N b)!]

/-- Whenever `∑ a, N a = Fintype.card ι`, the word shell `wordSetOn ι N` is nonempty. -/
theorem wordSetOn_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Fin 5 → ℕ}
    (hN : ∑ a, N a = Fintype.card ι) : (wordSetOn ι N).Nonempty := by
  rw [← Finset.card_pos, card_wordSetOn hN]; exact Nat.multinomial_pos _ _

/-- Real vector realization `i ↦ (alphabetVal (w i) : ℝ)` of a word `w : Fin n → Fin 5`. -/
def wordRealVec {n : ℕ} (w : Fin n → Fin 5) : Fin n → ℝ := fun i ↦ (alphabetVal (w i) : ℝ)
theorem wordRealVec_def {n : ℕ} (w : Fin n → Fin 5) :
    wordRealVec w = fun i ↦ (alphabetVal (w i) : ℝ) := funext (wordRealVec.eq_def w)
@[simp, grind =] theorem wordRealVec_apply {n : ℕ} (w : Fin n → Fin 5) (i : Fin n) :
    wordRealVec w i = (alphabetVal (w i) : ℝ) := wordRealVec.eq_def w i

/-- `wordRealVec` is injective on `Fin n → Fin 5`. -/
theorem wordRealVec_injective (n : ℕ) : Function.Injective (@wordRealVec n) := fun w₁ w₂ h ↦
  funext fun i ↦ alphabetVal_injective (by simpa [wordRealVec_apply] using congrFun h i)

/-- Coordinate sum of `wordRealVec w` equals `(countWeight (wordCount (Fin n) w) : ℝ)`. -/
theorem sum_wordRealVec {n : ℕ} (w : Fin n → Fin 5) :
    ∑ i : Fin n, wordRealVec w i = (countWeight (wordCount (Fin n) w) : ℝ) := by
  simp only [wordRealVec_apply]; exact_mod_cast sum_alphabetVal_eq_countWeight_wordCount w

/-- Every word in `wordSetOn (Fin n) N` for `N ∈ zeroSumCountVectors n` maps under `wordRealVec` to
a zero-sum vector in `ℝⁿ`. -/
theorem sum_wordRealVec_eq_zero {n : ℕ} {N : Fin 5 → ℕ} (hN : N ∈ zeroSumCountVectors n)
    {w : Fin n → Fin 5} (hw : w ∈ wordSetOn (Fin n) N) :
    ∑ i : Fin n, wordRealVec w i = 0 := by
  rw [sum_wordRealVec, mem_wordSetOn.mp hw, (mem_zeroSumCountVectors.mp hN).2, Int.cast_zero]

/-- The uniform measure `[N]` on real realizations of length-`n` words with count vector `N`. -/
noncomputable def wordUniformMeasure (n : ℕ) (N : Fin 5 → ℕ) : Measure (Fin n → ℝ) :=
  ENNReal.ofReal (((wordSetOn (Fin n) N).card : ℝ)⁻¹) •
    ∑ w ∈ wordSetOn (Fin n) N, Measure.dirac (wordRealVec w)
theorem wordUniformMeasure_def (n : ℕ) (N : Fin 5 → ℕ) :
    wordUniformMeasure n N = ENNReal.ofReal (((wordSetOn (Fin n) N).card : ℝ)⁻¹) •
      ∑ w ∈ wordSetOn (Fin n) N, Measure.dirac (wordRealVec w) := wordUniformMeasure.eq_def n N

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (t : Set α) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
private lemma finset_sum_measure_univ_lt_top {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (hμ : ∀ i ∈ s, μ i Set.univ < ⊤) : (∑ i ∈ s, μ i) Set.univ < ⊤ := by
  rw [finset_sum_measure_apply]; exact ENNReal.sum_lt_top.mpr fun i hi ↦ hμ i hi
private lemma wordUniformMeasure_apply_eq_zero {n : ℕ} {N : Fin 5 → ℕ} {t : Set (Fin n → ℝ)}
    (ht : MeasurableSet t) (h : ∀ w ∈ wordSetOn (Fin n) N, wordRealVec w ∉ t) :
    wordUniformMeasure n N t = 0 := by
  rw [wordUniformMeasure_def, smul_apply, finset_sum_measure_apply, smul_eq_mul]
  suffices hsum0 : ∑ w ∈ wordSetOn (Fin n) N, Measure.dirac (wordRealVec w) t = 0 by
    rw [hsum0, mul_zero]
  exact Finset.sum_eq_zero fun w hw ↦ by
    rw [Measure.dirac_apply' _ ht, Set.indicator_of_notMem (h w hw)]

/-- `wordUniformMeasure n N` is a finite measure for every `n` and `N`. -/
instance instIsFiniteMeasureWordUniformMeasure (n : ℕ) (N : Fin 5 → ℕ) :
    IsFiniteMeasure (wordUniformMeasure n N) :=
  ⟨by rw [wordUniformMeasure_def, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (finset_sum_measure_univ_lt_top _ _ fun _ _ ↦ by simp)⟩

/-- Whenever `countLength N = n`, `wordUniformMeasure n N` is a probability measure. -/
theorem isProbabilityMeasure_wordUniformMeasure {n : ℕ} {N : Fin 5 → ℕ} (hN : countLength N = n) :
    IsProbabilityMeasure (wordUniformMeasure n N) := by
  refine ⟨?_⟩
  have hsum : ∑ a, N a = Fintype.card (Fin n) := by rw [← countLength_def, hN, Fintype.card_fin]
  have hc_ne : ((wordSetOn (Fin n) N).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (wordSetOn_nonempty hsum).card_pos.ne'
  rw [wordUniformMeasure_def, smul_apply, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    inv_mul_cancel₀ hc_ne, ENNReal.ofReal_one]

private lemma integrable_finset_sum_measure {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) {μ : ι → Measure α} {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact integrable_zero_measure
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integral_finset_sum_measure {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) {μ : ι → Measure α} {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_measure s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]
private lemma integrable_wordUniformMeasure (n : ℕ) (N : Fin 5 → ℕ) (f : (Fin n → ℝ) → ℝ) :
    Integrable f (wordUniformMeasure n N) := by
  rw [wordUniformMeasure_def]
  exact (integrable_finset_sum_measure _ fun _ _ ↦ integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top

/-- Bochner integral against `wordUniformMeasure n N` for any `f : (Fin n → ℝ) → ℝ`. -/
theorem integral_wordUniformMeasure (n : ℕ) (N : Fin 5 → ℕ) (f : (Fin n → ℝ) → ℝ) :
    ∫ a, f a ∂(wordUniformMeasure n N) =
      ((wordSetOn (Fin n) N).card : ℝ)⁻¹ * ∑ w ∈ wordSetOn (Fin n) N, f (wordRealVec w) := by
  rw [wordUniformMeasure_def, integral_smul_measure,
    integral_finset_sum_measure _ (fun _ _ ↦ integrable_dirac (by simp)),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _)), smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun w _ ↦ integral_dirac f (wordRealVec w))

/-! ### Signed exchangeable measure `Λ = binom(2k+1, k) ∑_{N ∈ Z_{2k+1}} W_N [N]` -/

/-- Positive part `binom(2k + 1, k) ∑_{N ∈ Z_{2k + 1}} max(W_N, 0) [N]` of the odd-dimensional
signed exchangeable measure. -/
noncomputable def oddPosMeasure (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) : Measure (Fin (2 * k + 1) → ℝ) :=
  ∑ N ∈ zeroSumCountVectors (2 * k + 1),
    ENNReal.ofReal (((2 * k + 1).choose k : ℝ) * max (W N) 0) • wordUniformMeasure (2 * k + 1) N
theorem oddPosMeasure_def (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) :
    oddPosMeasure k W = ∑ N ∈ zeroSumCountVectors (2 * k + 1),
      ENNReal.ofReal (((2 * k + 1).choose k : ℝ) * max (W N) 0) •
        wordUniformMeasure (2 * k + 1) N := oddPosMeasure.eq_def k W

/-- Negative part `binom(2k + 1, k) ∑_{N ∈ Z_{2k + 1}} max(-W_N, 0) [N]` of the odd-dimensional
signed exchangeable measure. -/
noncomputable def oddNegMeasure (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) : Measure (Fin (2 * k + 1) → ℝ) :=
  ∑ N ∈ zeroSumCountVectors (2 * k + 1),
    ENNReal.ofReal (((2 * k + 1).choose k : ℝ) * max (-W N) 0) • wordUniformMeasure (2 * k + 1) N
theorem oddNegMeasure_def (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) :
    oddNegMeasure k W = ∑ N ∈ zeroSumCountVectors (2 * k + 1),
      ENNReal.ofReal (((2 * k + 1).choose k : ℝ) * max (-W N) 0) •
        wordUniformMeasure (2 * k + 1) N := oddNegMeasure.eq_def k W

/-- `oddPosMeasure k W` is a finite measure. -/
instance instIsFiniteMeasureOddPosMeasure (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) :
    IsFiniteMeasure (oddPosMeasure k W) :=
  ⟨by rw [oddPosMeasure_def]; refine finset_sum_measure_univ_lt_top _ _ fun _ _ ↦ ?_
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- `oddNegMeasure k W` is a finite measure. -/
instance instIsFiniteMeasureOddNegMeasure (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) :
    IsFiniteMeasure (oddNegMeasure k W) :=
  ⟨by rw [oddNegMeasure_def]; refine finset_sum_measure_univ_lt_top _ _ fun _ _ ↦ ?_
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- `oddPosMeasure k W` and `oddNegMeasure k W` are mutually singular because distinct count
vectors `N` produce disjoint word shells under the injective map `wordRealVec`. -/
theorem mutuallySingular_oddPosMeasure_oddNegMeasure (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) :
    oddPosMeasure k W ⟂ₘ oddNegMeasure k W := by
  classical
  set n := 2 * k + 1
  let posSupp : Finset (Fin n → ℝ) := ((zeroSumCountVectors n).filter fun N ↦ 0 < W N).biUnion
    fun N ↦ (wordSetOn (Fin n) N).image wordRealVec
  refine ⟨(posSupp : Set (Fin n → ℝ))ᶜ, posSupp.measurableSet.compl, ?_, ?_⟩
  · rw [oddPosMeasure_def, finset_sum_measure_apply]; refine Finset.sum_eq_zero fun N hN ↦ ?_
    rw [smul_apply, smul_eq_mul]
    rcases le_or_gt (W N) 0 with hWN | hWN
    · rw [max_eq_right hWN, mul_zero, ENNReal.ofReal_zero, zero_mul]
    · rw [wordUniformMeasure_apply_eq_zero posSupp.measurableSet.compl fun w hw ↦ ?_, mul_zero]
      have hmem : wordRealVec w ∈ posSupp := Finset.mem_biUnion.mpr
        ⟨N, Finset.mem_filter.mpr ⟨hN, hWN⟩, Finset.mem_image_of_mem wordRealVec hw⟩
      simpa using hmem
  · rw [compl_compl, oddNegMeasure_def, finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun N _ ↦ ?_; rw [smul_apply, smul_eq_mul]
    rcases le_or_gt 0 (W N) with hWN | hWN
    · rw [max_eq_right (neg_nonpos.mpr hWN), mul_zero, ENNReal.ofReal_zero, zero_mul]
    · rw [wordUniformMeasure_apply_eq_zero posSupp.measurableSet fun w hw hmem ↦ ?_, mul_zero]
      obtain ⟨N', hN', hw'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hmem)
      obtain ⟨_, hWN'⟩ := Finset.mem_filter.mp hN'
      obtain ⟨w', hw'N', heq⟩ := Finset.mem_image.mp hw'
      have hww' : w' = w := wordRealVec_injective n heq; subst hww'
      have hNN' : N = N' := (mem_wordSetOn.mp hw).symm.trans (mem_wordSetOn.mp hw'N')
      subst hNN'; linarith

/-- The odd-dimensional signed exchangeable measure
`Λ = binom(2k + 1, k) ∑_{N ∈ Z_{2k + 1}} W_N [N]` on `Fin (2 * k + 1) → ℝ`. -/
noncomputable def oddSignedMeasure (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) :
    SignedMeasure (Fin (2 * k + 1) → ℝ) :=
  ({ posPart := oddPosMeasure k W, negPart := oddNegMeasure k W
     posPart_finite := inferInstance, negPart_finite := inferInstance
     mutuallySingular := mutuallySingular_oddPosMeasure_oddNegMeasure k W } :
    JordanDecomposition (Fin (2 * k + 1) → ℝ)).toSignedMeasure
theorem oddSignedMeasure_def (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) :
    oddSignedMeasure k W =
      ({ posPart := oddPosMeasure k W, negPart := oddNegMeasure k W
         posPart_finite := inferInstance, negPart_finite := inferInstance
         mutuallySingular := mutuallySingular_oddPosMeasure_oddNegMeasure k W } :
        JordanDecomposition (Fin (2 * k + 1) → ℝ)).toSignedMeasure := oddSignedMeasure.eq_def k W
@[simp, grind =] theorem posPart_oddSignedMeasure (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) :
    (oddSignedMeasure k W).toJordanDecomposition.posPart = oddPosMeasure k W := by
  rw [oddSignedMeasure_def, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
@[simp, grind =] theorem negPart_oddSignedMeasure (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) :
    (oddSignedMeasure k W).toJordanDecomposition.negPart = oddNegMeasure k W := by
  rw [oddSignedMeasure_def, JordanDecomposition.toJordanDecomposition_toSignedMeasure]

/-- Finite support set on `{a : Fin (2 * k + 1) → ℝ | ∑ i, a i = 0}` containing all zero-sum
alphabet vectors in dimension `2 * k + 1`. -/
noncomputable def oddSupportSet (k : ℕ) : Finset (Fin (2 * k + 1) → ℝ) :=
  (zeroSumCountVectors (2 * k + 1)).biUnion fun N ↦
    (wordSetOn (Fin (2 * k + 1)) N).image wordRealVec
theorem oddSupportSet_def (k : ℕ) :
    oddSupportSet k = (zeroSumCountVectors (2 * k + 1)).biUnion fun N ↦
      (wordSetOn (Fin (2 * k + 1)) N).image wordRealVec := oddSupportSet.eq_def k

/-- Every vector in `oddSupportSet k` lies in the zero-sum hyperplane `∑ i, a i = 0`. -/
theorem sum_eq_zero_of_mem_oddSupportSet {k : ℕ} {a : Fin (2 * k + 1) → ℝ}
    (ha : a ∈ oddSupportSet k) : ∑ i, a i = 0 := by
  rw [oddSupportSet_def] at ha; obtain ⟨N, hN, hw⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨w, hwN, rfl⟩ := Finset.mem_image.mp hw; exact sum_wordRealVec_eq_zero hN hwN

/-- The total variation of `oddSignedMeasure k W` vanishes outside `oddSupportSet k`. -/
theorem totalVariation_oddSignedMeasure_compl_oddSupportSet (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) :
    (oddSignedMeasure k W).totalVariation (oddSupportSet k : Set (Fin (2 * k + 1) → ℝ))ᶜ = 0 := by
  have htv : (oddSignedMeasure k W).totalVariation ≪ oddPosMeasure k W + oddNegMeasure k W := by
    rw [(oddSignedMeasure k W).totalVariation_absolutelyContinuous_iff,
      posPart_oddSignedMeasure, negPart_oddSignedMeasure]
    exact ⟨(Measure.le_add_right le_rfl).absolutelyContinuous,
      (Measure.le_add_left le_rfl).absolutelyContinuous⟩
  refine htv ?_
  have hnull : ∀ N ∈ zeroSumCountVectors (2 * k + 1),
      wordUniformMeasure (2 * k + 1) N (oddSupportSet k : Set (Fin (2 * k + 1) → ℝ))ᶜ = 0 :=
    fun N hN ↦ wordUniformMeasure_apply_eq_zero (oddSupportSet k).measurableSet.compl fun w hw ↦ by
      have hmem : wordRealVec w ∈ oddSupportSet k := by
        rw [oddSupportSet_def]
        exact Finset.mem_biUnion.mpr ⟨N, hN, Finset.mem_image_of_mem wordRealVec hw⟩
      simpa using hmem
  rw [add_apply, add_eq_zero]; refine ⟨?_, ?_⟩
  · rw [oddPosMeasure_def, finset_sum_measure_apply]
    exact Finset.sum_eq_zero fun N hN ↦ by rw [smul_apply, smul_eq_mul, hnull N hN, mul_zero]
  · rw [oddNegMeasure_def, finset_sum_measure_apply]
    exact Finset.sum_eq_zero fun N hN ↦ by rw [smul_apply, smul_eq_mul, hnull N hN, mul_zero]

/-- `oddSignedMeasure k W` is supported on the finite zero-sum set `oddSupportSet k`. -/
theorem exists_finset_zero_sum_support_oddSignedMeasure (k : ℕ) (W : (Fin 5 → ℕ) → ℝ) :
    ∃ S : Finset (Fin (2 * k + 1) → ℝ), (∀ a ∈ S, ∑ i, a i = 0) ∧
      (oddSignedMeasure k W).totalVariation (S : Set (Fin (2 * k + 1) → ℝ))ᶜ = 0 :=
  ⟨oddSupportSet k, fun _ ha ↦ sum_eq_zero_of_mem_oddSupportSet ha,
    totalVariation_oddSignedMeasure_compl_oddSupportSet k W⟩

private lemma integral_sum_nonneg_wordUniformMeasure (k : ℕ) (g : (Fin 5 → ℕ) → ℝ)
    (hg : ∀ N, 0 ≤ g N) (f : (Fin (2 * k + 1) → ℝ) → ℝ) :
    ∫ a, f a ∂(∑ N ∈ zeroSumCountVectors (2 * k + 1),
        ENNReal.ofReal (((2 * k + 1).choose k : ℝ) * g N) • wordUniformMeasure (2 * k + 1) N) =
      ∑ N ∈ zeroSumCountVectors (2 * k + 1), (((2 * k + 1).choose k : ℝ) * g N) *
        (((wordSetOn (Fin (2 * k + 1)) N).card : ℝ)⁻¹ *
          ∑ w ∈ wordSetOn (Fin (2 * k + 1)) N, f (wordRealVec w)) := by
  rw [integral_finset_sum_measure _ fun N _ ↦
    (integrable_wordUniformMeasure _ N f).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (hg N)),
    smul_eq_mul, integral_wordUniformMeasure]

/-- Explicit signed-integral formula for `oddSignedMeasure k W` against any test function `f`. -/
theorem signedIntegral_oddSignedMeasure (k : ℕ) (W : (Fin 5 → ℕ) → ℝ)
    (f : (Fin (2 * k + 1) → ℝ) → ℝ) :
    signedIntegral (oddSignedMeasure k W) f = ∑ N ∈ zeroSumCountVectors (2 * k + 1),
      (((2 * k + 1).choose k : ℝ) * W N) * ((wordSetOn (Fin (2 * k + 1)) N).card : ℝ)⁻¹ *
        ∑ w ∈ wordSetOn (Fin (2 * k + 1)) N, f (wordRealVec w) := by
  rw [signedIntegral_def, posPart_oddSignedMeasure, negPart_oddSignedMeasure,
    oddPosMeasure_def, oddNegMeasure_def,
    integral_sum_nonneg_wordUniformMeasure k (fun N ↦ max (W N) 0) (fun _ ↦ le_max_right _ _) f,
    integral_sum_nonneg_wordUniformMeasure k (fun N ↦ max (-W N) 0) (fun _ ↦ le_max_right _ _) f,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  have hdiff : max (W N) 0 - max (-W N) 0 = W N := by
    rcases le_total 0 (W N) with h | h <;> simp [h]
  rw [← sub_mul, ← mul_sub, hdiff, ← mul_assoc]

/-! ### Hypergeometric `k`-coordinate projection and `prop:stable` hypotheses -/

private def glueWords {n : ℕ} (T : Finset (Fin n)) (u : T → Fin 5) (v : ↥Tᶜ → Fin 5) :
    Fin n → Fin 5 := fun i ↦ if hi : i ∈ T then u ⟨i, hi⟩ else v ⟨i, Finset.mem_compl.mpr hi⟩
private lemma card_filter_subtype {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = (Finset.univ.filter fun x : S ↦ p x.1).card := by
  symm; refine Finset.card_bij (fun (x : S) _ ↦ x.1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ?_
  obtain ⟨hxS, hpx⟩ := Finset.mem_filter.mp hx
  exact ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpx⟩, rfl⟩
private lemma wordCount_split {n : ℕ} (T : Finset (Fin n)) (w : Fin n → Fin 5) :
    wordCount (Fin n) w =
      wordCount T (fun i : T ↦ w i.1) + wordCount (↥Tᶜ) (fun j : ↥Tᶜ ↦ w j.1) := by
  funext a; simp only [Pi.add_apply, wordCount_def]
  have hunion : (Finset.univ.filter fun i : Fin n ↦ w i = a) =
      (T.filter fun i ↦ w i = a) ∪ (Tᶜ.filter fun i ↦ w i = a) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_compl]; tauto
  have hdisj : Disjoint (T.filter fun i ↦ w i = a) (Tᶜ.filter fun i ↦ w i = a) :=
    Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
      Finset.mem_compl.mp (Finset.mem_filter.mp hi₂).1 (Finset.mem_filter.mp hi₁).1
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_filter_subtype T (fun i ↦ w i = a), card_filter_subtype Tᶜ (fun i ↦ w i = a)]

private lemma card_filter_restrict_wordSetOn {n k : ℕ} {T : Finset (Fin n)} (hT : T.card = k)
    {N m : Fin 5 → ℕ} (hN : ∑ a, N a = n) (hm : ∑ a, m a = k)
    {u : T → Fin 5} (hu : u ∈ wordSetOn T m) :
    n.choose k * (wordSetOn T m).card *
        ((wordSetOn (Fin n) N).filter fun w ↦ (fun i : T ↦ w i.1) = u).card =
      (wordSetOn (Fin n) N).card * ∏ a : Fin 5, (N a).choose (m a) := by
  have hum : wordCount T u = m := mem_wordSetOn.mp hu
  have hk_le_n : k ≤ n := by simpa [hT] using Finset.card_le_univ T
  have hfib_eq : ((wordSetOn (Fin n) N).filter fun w ↦ (fun i : T ↦ w i.1) = u).card =
      (Finset.univ.filter fun v : ↥Tᶜ → Fin 5 ↦ m + wordCount (↥Tᶜ) v = N).card := by
    refine Finset.card_nbij' (fun w j ↦ w j.1) (fun v ↦ glueWords T u v) ?_ ?_ ?_ ?_
    · intro w hw; obtain ⟨hwN, hwu⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hsp := wordCount_split T w; rw [mem_wordSetOn.mp hwN, hwu, hum] at hsp; exact hsp.symm
    · intro v hv
      have hmv : m + wordCount (↥Tᶜ) v = N := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      have hresT : (fun i : T ↦ glueWords T u v i.1) = u := funext fun i ↦ by simp [glueWords, i.2]
      have hresTc : (fun j : ↥Tᶜ ↦ glueWords T u v j.1) = v := funext fun j ↦ by
        simp [glueWords, Finset.mem_compl.mp j.2]
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_wordSetOn.mpr ?_, hresT⟩)
      dsimp only; rw [wordCount_split T (glueWords T u v), hresT, hresTc, hum, hmv]
    · intro w hw; have hwu := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2; funext i; dsimp only
      exact if hi : i ∈ T then by simpa [glueWords, hi] using (congrFun hwu ⟨i, hi⟩).symm
        else by simp [glueWords, hi]
    · exact fun _ _ ↦ funext fun j ↦ by simp [glueWords, Finset.mem_compl.mp j.2]
  rw [hfib_eq]
  by_cases hle : ∀ a : Fin 5, m a ≤ N a
  · have hfilt_sub : (Finset.univ.filter fun v : ↥Tᶜ → Fin 5 ↦ m + wordCount (↥Tᶜ) v = N) =
        wordSetOn (↥Tᶜ) (N - m) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_wordSetOn]
      refine ⟨fun h ↦ funext fun a ↦ ?_, fun h ↦ funext fun a ↦ ?_⟩
      · have ha := congrFun h a; simp only [Pi.add_apply, Pi.sub_apply] at ha ⊢; omega
      · have ha := congrFun h a; have hma := hle a
        simp only [Pi.add_apply, Pi.sub_apply] at ha ⊢; omega
    have hTc : Fintype.card (↥Tᶜ) = n - k := by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hT]
    have hsum_sub : ∑ a : Fin 5, (N - m) a = n - k := by
      have hadd : ∑ a : Fin 5, (N a - m a) + ∑ a : Fin 5, m a = ∑ a : Fin 5, N a := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ Nat.sub_add_cancel (hle a)
      simp only [Pi.sub_apply]; omega
    rw [hfilt_sub, card_wordSetOn (by rw [hm, Fintype.card_coe, hT]),
      card_wordSetOn (by rw [hsum_sub, hTc]), card_wordSetOn (by rw [hN, Fintype.card_fin])]
    set D : ℕ := (∏ a : Fin 5, (m a)!) * (∏ a : Fin 5, ((N - m) a)!)
    have hD_pos : 0 < D := Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right hD_pos ?_
    have hm_spec : (∏ a : Fin 5, (m a)!) * Nat.multinomial Finset.univ m = k ! := by
      rw [Nat.multinomial_spec, hm]
    have hNm_spec : (∏ a : Fin 5, ((N - m) a)!) * Nat.multinomial Finset.univ (N - m) =
        (n - k)! := by rw [Nat.multinomial_spec, hsum_sub]
    have hN_spec : (∏ a : Fin 5, (N a)!) * Nat.multinomial Finset.univ N = n ! := by
      rw [Nat.multinomial_spec, hN]
    have hlhs : n.choose k * Nat.multinomial Finset.univ m *
        Nat.multinomial Finset.univ (N - m) * D = n ! := by
      calc n.choose k * Nat.multinomial Finset.univ m * Nat.multinomial Finset.univ (N - m) * D
          = n.choose k * ((∏ a : Fin 5, (m a)!) * Nat.multinomial Finset.univ m) *
              ((∏ a : Fin 5, ((N - m) a)!) * Nat.multinomial Finset.univ (N - m)) := by
            dsimp only [D]; ring
        _ = n.choose k * k ! * (n - k)! := by rw [hm_spec, hNm_spec]
        _ = n ! := Nat.choose_mul_factorial_mul_factorial hk_le_n
    have hprod_choose : (∏ a : Fin 5, (N a).choose (m a)) * D = ∏ a : Fin 5, (N a)! := by
      dsimp only [D]; rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ ↦ Nat.choose_mul_factorial_mul_factorial (hle a)
    exact hlhs.trans (by rw [mul_assoc, hprod_choose, mul_comm, hN_spec] :
      Nat.multinomial Finset.univ N * (∏ a : Fin 5, (N a).choose (m a)) * D = n !).symm
  · push Not at hle; obtain ⟨a₀, ha₀⟩ := hle
    have hemp : (Finset.univ.filter fun v : ↥Tᶜ → Fin 5 ↦ m + wordCount (↥Tᶜ) v = N) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        have ha := congrFun (Finset.mem_filter.mp hv).2 a₀; simp only [Pi.add_apply] at ha; omega
    rw [hemp, Finset.card_empty, mul_zero,
      Finset.prod_eq_zero (Finset.mem_univ a₀) (Nat.choose_eq_zero_of_lt ha₀), mul_zero]
private lemma sum_wordSetOn_proj_eq_sum_countTypes {n k : ℕ} {T : Finset (Fin n)}
    (hT : T.card = k) {N : Fin 5 → ℕ} (hN : countLength N = n) (f : (T → ℝ) → ℝ) :
    ((n.choose k : ℝ) * ((wordSetOn (Fin n) N).card : ℝ)⁻¹) *
        ∑ w ∈ wordSetOn (Fin n) N, f (fun i : T ↦ wordRealVec w i.1) =
      ∑ m ∈ countTypes k, (∏ a : Fin 5, ((N a).choose (m a) : ℝ)) *
        (((wordSetOn T m).card : ℝ)⁻¹ *
          ∑ u ∈ wordSetOn T m, f (fun i : T ↦ (alphabetVal (u i) : ℝ))) := by
  have hN_sum : ∑ a, N a = n := by rwa [← countLength_def]
  have hcardN_ne : ((wordSetOn (Fin n) N).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (wordSetOn_nonempty (by rw [hN_sum, Fintype.card_fin])).card_pos.ne'
  have hfib : ∑ w ∈ wordSetOn (Fin n) N, f (fun i : T ↦ wordRealVec w i.1) =
      ∑ u : T → Fin 5,
        (((wordSetOn (Fin n) N).filter fun w ↦ (fun i : T ↦ w i.1) = u).card : ℝ) *
          f (fun i : T ↦ (alphabetVal (u i) : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin n → Fin 5 ↦ fun i : T ↦ w i.1)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hconst : ∑ w ∈ (wordSetOn (Fin n) N).filter (fun w ↦ (fun i : T ↦ w i.1) = u),
        f (fun i : T ↦ wordRealVec w i.1) =
          ∑ _w ∈ (wordSetOn (Fin n) N).filter (fun w ↦ (fun i : T ↦ w i.1) = u),
            f (fun i : T ↦ (alphabetVal (u i) : ℝ)) :=
      Finset.sum_congr rfl fun w hw ↦ by
        congr 1; funext i; rw [wordRealVec_apply, congrFun (Finset.mem_filter.mp hw).2 i]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hpartT : (Finset.univ : Finset (T → Fin 5)) = (countTypes k).biUnion (wordSetOn T) := by
    ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, mem_countTypes, mem_wordSetOn, true_iff]
    exact ⟨wordCount T u, by rw [countLength_wordCount, Fintype.card_coe, hT], rfl⟩
  have hdisjT : ((countTypes k : Finset (Fin 5 → ℕ)) : Set (Fin 5 → ℕ)).PairwiseDisjoint
      (wordSetOn T) := fun _ _ _ _ hne ↦ disjoint_wordSetOn hne
  rw [hfib]
  change ((n.choose k : ℝ) * ((wordSetOn (Fin n) N).card : ℝ)⁻¹) *
      ∑ u ∈ (Finset.univ : Finset (T → Fin 5)),
        (((wordSetOn (Fin n) N).filter fun w ↦ (fun i : T ↦ w i.1) = u).card : ℝ) *
          f (fun i : T ↦ (alphabetVal (u i) : ℝ)) = _
  rw [hpartT, Finset.sum_biUnion hdisjT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_sum : ∑ a, m a = k := by rw [← countLength_def, mem_countTypes.mp hm]
  have hcardT_ne : ((wordSetOn T m).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (wordSetOn_nonempty (by rw [hm_sum, Fintype.card_coe, hT])).card_pos.ne'
  rw [Finset.mul_sum]
  have hterm : ∀ u ∈ wordSetOn T m, ((n.choose k : ℝ) * ((wordSetOn (Fin n) N).card : ℝ)⁻¹) *
      ((((wordSetOn (Fin n) N).filter fun w ↦ (fun i : T ↦ w i.1) = u).card : ℝ) *
        f (fun i : T ↦ (alphabetVal (u i) : ℝ))) =
      ((∏ a : Fin 5, ((N a).choose (m a) : ℝ)) * ((wordSetOn T m).card : ℝ)⁻¹) *
        f (fun i : T ↦ (alphabetVal (u i) : ℝ)) := fun u hu ↦ by
    have hreal : (n.choose k : ℝ) * ((wordSetOn T m).card : ℝ) *
        (((wordSetOn (Fin n) N).filter fun w ↦ (fun i : T ↦ w i.1) = u).card : ℝ) =
          ((wordSetOn (Fin n) N).card : ℝ) * ∏ a : Fin 5, ((N a).choose (m a) : ℝ) := by
      exact_mod_cast card_filter_restrict_wordSetOn hT hN_sum hm_sum hu
    have hcoef : (n.choose k : ℝ) * ((wordSetOn (Fin n) N).card : ℝ)⁻¹ *
        (((wordSetOn (Fin n) N).filter fun w ↦ (fun i : T ↦ w i.1) = u).card : ℝ) =
          (∏ a : Fin 5, ((N a).choose (m a) : ℝ)) * ((wordSetOn T m).card : ℝ)⁻¹ := by
      field_simp [hcardN_ne, hcardT_ne]; linarith
    rw [← mul_assoc, hcoef]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_assoc]
private lemma card_and_sum_wordSetOn_two_letter {n k r : ℕ} {T : Finset (Fin n)}
    (hT : T.card = k) {c : Fin 5} (hc : c ≠ 2) {m : Fin 5 → ℕ}
    (hmc : m c = r) (hm2 : m 2 = k - r) (hm0 : ∀ a : Fin 5, a ≠ c → a ≠ 2 → m a = 0)
    (f : (T → ℝ) → ℝ) :
    ((wordSetOn T m).card : ℝ)⁻¹ *
        ∑ u ∈ wordSetOn T m, f (fun i : T ↦ (alphabetVal (u i) : ℝ)) =
      (k.choose r : ℝ)⁻¹ *
        ∑ R ∈ T.powersetCard r, f (fun i : T ↦ if i.1 ∈ R then (alphabetVal c : ℝ) else 0) := by
  let toWord (R : Finset (Fin n)) : T → Fin 5 := fun i ↦ if i.1 ∈ R then c else 2
  let toSet (u : T → Fin 5) : Finset (Fin n) :=
    (Finset.univ.filter fun i : T ↦ u i = c).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmaps_toWord : ∀ R ∈ T.powersetCard r, toWord R ∈ wordSetOn T m := by
    intro R hR; obtain ⟨hRT, hRcard⟩ := Finset.mem_powersetCard.mp hR; rw [mem_wordSetOn]
    have hc_set : (Finset.univ.filter fun i : T ↦ i.1 ∈ R).card = r := by
      rw [← card_filter_subtype T (fun j ↦ j ∈ R), Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hRT, hRcard]
    funext a; rw [wordCount_def]
    by_cases hac : a = c
    · subst hac; rw [show (Finset.univ.filter fun i : T ↦ toWord R i = a) =
          Finset.univ.filter fun i : T ↦ i.1 ∈ R by ext i; simp [toWord, hc.symm], hc_set, hmc]
    · by_cases ha2 : a = 2
      · subst ha2; rw [show (Finset.univ.filter fun i : T ↦ toWord R i = 2) =
            (Finset.univ.filter fun i : T ↦ i.1 ∈ R)ᶜ by ext i; simp [toWord, hc],
          Finset.card_compl, Fintype.card_coe, hT, hc_set, hm2]
      · have hf : (Finset.univ.filter fun i : T ↦ toWord R i = a) = ∅ := by
          ext i; simp only [toWord, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          split_ifs <;> [exact Ne.symm hac; exact Ne.symm ha2]
        rw [hf, Finset.card_empty, hm0 a hac ha2]
  have hmaps_toSet : ∀ u ∈ wordSetOn T m, toSet u ∈ T.powersetCard r := fun u hu ↦
    Finset.mem_powersetCard.mpr ⟨fun j hj ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj; exact i.2,
      by simp only [toSet, Finset.card_map]; rw [← wordCount_def, mem_wordSetOn.mp hu, hmc]⟩
  have hleft : ∀ R ∈ T.powersetCard r, toSet (toWord R) = R := by
    intro R hR; have hRT := (Finset.mem_powersetCard.mp hR).1; ext j
    simp only [toSet, toWord, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    refine ⟨?_, fun hjR ↦ ⟨⟨j, hRT hjR⟩, by simp [hjR], rfl⟩⟩
    rintro ⟨i, hi, rfl⟩; by_cases hjR : i.1 ∈ R <;> [exact hjR; simp [hjR, hc.symm] at hi]
  have hright : ∀ u ∈ wordSetOn T m, toWord (toSet u) = u := by
    intro u hu; have hum := mem_wordSetOn.mp hu; funext i
    have hmem_toSet : i.1 ∈ toSet u ↔ u i = c := by simp [toSet]
    by_cases huic : u i = c
    · simp [toWord, hmem_toSet.mpr huic, huic]
    · have hui2 : u i = 2 := by
        by_contra hui2
        have hpos : 0 < wordCount T u (u i) := by
          rw [wordCount_def]
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        rw [hum, hm0 (u i) huic hui2] at hpos; exact Nat.lt_irrefl 0 hpos
      have hnot : i.1 ∉ toSet u := fun h ↦ huic (hmem_toSet.mp h)
      simp [toWord, hnot, hui2]
  have hcard : (wordSetOn T m).card = k.choose r := by
    rw [← Finset.card_nbij' toWord toSet
        (fun R hR ↦ Finset.mem_coe.mpr (hmaps_toWord R (Finset.mem_coe.mp hR)))
        (fun u hu ↦ Finset.mem_coe.mpr (hmaps_toSet u (Finset.mem_coe.mp hu)))
        (fun R hR ↦ hleft R (Finset.mem_coe.mp hR))
        (fun u hu ↦ hright u (Finset.mem_coe.mp hu)),
      Finset.card_powersetCard, hT]
  have hsum : ∑ R ∈ T.powersetCard r,
        f (fun i : T ↦ if i.1 ∈ R then (alphabetVal c : ℝ) else 0) =
      ∑ u ∈ wordSetOn T m, f (fun i : T ↦ (alphabetVal (u i) : ℝ)) := by
    refine Finset.sum_nbij' toWord toSet hmaps_toWord hmaps_toSet hleft hright fun R _ ↦ ?_
    congr 1; funext i; simp only [toWord]; split_ifs <;> simp [alphabetVal_two]
  rw [hcard, hsum]

/-- **Hypergeometric projection identity.** For any `T : Finset (Fin (2 * k + 1))` with
`T.card = k`, weights `W` realizing `signedPatternQ k` on `countTypes k`, and `f : (T → ℝ) → ℝ`,
integrating `a ↦ f (fun i : T ↦ a i.1)` against `oddSignedMeasure k W` yields the alternating
two-scale difference over `r`-subsets `R ⊆ T`. -/
theorem signedIntegral_oddSignedMeasure_proj {k : ℕ} {W : (Fin 5 → ℕ) → ℝ}
    (hW : ∀ m ∈ countTypes k, signedPatternQ k m =
      ∑ N ∈ zeroSumCountVectors (2 * k + 1), W N * ∏ a : Fin 5, ((N a).choose (m a) : ℝ))
    {T : Finset (Fin (2 * k + 1))} (hT : T.card = k) (f : (T → ℝ) → ℝ) :
    signedIntegral (oddSignedMeasure k W) (fun a ↦ f (fun i : T ↦ a i.1)) =
      ∑ r ∈ Finset.Icc 1 k, (coeffD k r / (k.choose r : ℝ)) *
        ∑ R ∈ T.powersetCard r,
          (f (fun i ↦ if i.1 ∈ R then 2 else 0) - 2 * f (fun i ↦ if i.1 ∈ R then 1 else 0)) := by
  rw [signedIntegral_oddSignedMeasure]
  let psi : (Fin 5 → ℕ) → ℝ := fun m ↦
    ((wordSetOn T m).card : ℝ)⁻¹ * ∑ u ∈ wordSetOn T m, f (fun i : T ↦ (alphabetVal (u i) : ℝ))
  have hN_term : ∀ N ∈ zeroSumCountVectors (2 * k + 1),
      (((2 * k + 1).choose k : ℝ) * W N) * ((wordSetOn (Fin (2 * k + 1)) N).card : ℝ)⁻¹ *
          ∑ w ∈ wordSetOn (Fin (2 * k + 1)) N, f (fun i : T ↦ wordRealVec w i.1) =
        ∑ m ∈ countTypes k, (W N * ∏ a : Fin 5, ((N a).choose (m a) : ℝ)) * psi m := fun N hN ↦ by
    have hproj := sum_wordSetOn_proj_eq_sum_countTypes hT (mem_zeroSumCountVectors.mp hN).1 f
    calc (((2 * k + 1).choose k : ℝ) * W N) * ((wordSetOn (Fin (2 * k + 1)) N).card : ℝ)⁻¹ *
          ∑ w ∈ wordSetOn (Fin (2 * k + 1)) N, f (fun i : T ↦ wordRealVec w i.1)
        = W N * ((((2 * k + 1).choose k : ℝ) * ((wordSetOn (Fin (2 * k + 1)) N).card : ℝ)⁻¹) *
            ∑ w ∈ wordSetOn (Fin (2 * k + 1)) N, f (fun i : T ↦ wordRealVec w i.1)) := by ring
      _ = W N * ∑ m ∈ countTypes k, (∏ a : Fin 5, ((N a).choose (m a) : ℝ)) * psi m := by rw [hproj]
      _ = ∑ m ∈ countTypes k, (W N * ∏ a : Fin 5, ((N a).choose (m a) : ℝ)) * psi m := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [Finset.sum_congr rfl hN_term, Finset.sum_comm]
  have hm_term : ∀ m ∈ countTypes k, (∑ N ∈ zeroSumCountVectors (2 * k + 1),
      (W N * ∏ a : Fin 5, ((N a).choose (m a) : ℝ)) * psi m) =
        signedPatternQ k m * psi m := fun m hm ↦ by rw [← Finset.sum_mul, ← hW m hm]
  rw [Finset.sum_congr rfl hm_term, sum_countTypes_signedPatternQ_mul]
  have htwo : ∀ r ∈ Finset.Icc 1 k, psi (countTypeTwo k r) = (k.choose r : ℝ)⁻¹ *
      ∑ R ∈ T.powersetCard r, f (fun i : T ↦ if i.1 ∈ R then 2 else 0) := fun r _ ↦ by
    simpa [psi, alphabetVal_four] using card_and_sum_wordSetOn_two_letter hT (c := 4) (by decide)
      (countTypeTwo_four k r) (countTypeTwo_two k r)
      (fun a ha4 ha2 ↦ by fin_cases a <;> simp_all) f
  have hone : ∀ r ∈ Finset.Icc 1 k, psi (countTypeOne k r) = (k.choose r : ℝ)⁻¹ *
      ∑ R ∈ T.powersetCard r, f (fun i : T ↦ if i.1 ∈ R then 1 else 0) := fun r _ ↦ by
    simpa [psi, alphabetVal_three] using card_and_sum_wordSetOn_two_letter hT (c := 3) (by decide)
      (countTypeOne_three k r) (countTypeOne_two k r)
      (fun a ha3 ha2 ↦ by fin_cases a <;> simp_all) f
  have hsum2 : ∑ r ∈ Finset.Icc 1 k, coeffD k r * psi (countTypeTwo k r) =
      ∑ r ∈ Finset.Icc 1 k, (coeffD k r / (k.choose r : ℝ)) *
        ∑ R ∈ T.powersetCard r, f (fun i : T ↦ if i.1 ∈ R then 2 else 0) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [htwo r hr, div_eq_mul_inv, mul_assoc]
  have hsum1 : 2 * ∑ r ∈ Finset.Icc 1 k, coeffD k r * psi (countTypeOne k r) =
      ∑ r ∈ Finset.Icc 1 k, (coeffD k r / (k.choose r : ℝ)) *
        ∑ R ∈ T.powersetCard r, 2 * f (fun i : T ↦ if i.1 ∈ R then 1 else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hone r hr, div_eq_mul_inv, ← Finset.mul_sum]; ring
  rw [hsum2, hsum1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_sub, ← Finset.sum_sub_distrib]
private lemma sum_mul_ite_mem_eq {n : ℕ} (T R : Finset (Fin n)) (t : T → ℝ) (c : ℝ) :
    ∑ i : T, t i * (if i.1 ∈ R then c else 0) = c * ∑ i : T, if i.1 ∈ R then t i else 0 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
private lemma two_mul_log_abs_sub (x : ℝ) :
    (2 * x) * Real.log |2 * x| - 2 * (x * Real.log |x|) = 2 * Real.log 2 * x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [show |2 * x| = 2 * |x| by rw [abs_mul, abs_of_pos two_pos],
      Real.log_mul two_ne_zero (abs_ne_zero.mpr hx)]; ring
private lemma sum_powersetCard_ite_mem {n k r : ℕ} {T : Finset (Fin n)} (hT : T.card = k)
    (hr1 : 1 ≤ r) (t : T → ℝ) :
    ∑ R ∈ T.powersetCard r, (∑ i : T, if i.1 ∈ R then t i else 0) =
      ((k - 1).choose (r - 1) : ℝ) * ∑ i : T, t i := by
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
  have hbij : ((T.powersetCard r).filter fun R ↦ i.1 ∈ R).card =
      ((T.erase i.1).powersetCard (r - 1)).card := by
    refine Finset.card_nbij' (fun R ↦ R.erase i.1) (fun S ↦ insert i.1 S) ?_ ?_ ?_ ?_
    · intro R hR; obtain ⟨hRT, hiR⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hR)
      obtain ⟨hsub, hcardR⟩ := Finset.mem_powersetCard.mp hRT
      refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase i.1 hsub, ?_⟩)
      rw [Finset.card_erase_of_mem hiR, hcardR]
    · intro S hS; obtain ⟨hsub, hcardS⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)
      have hiS : i.1 ∉ S := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩, Finset.mem_insert_self i.1 S⟩)
      · exact (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ i.2) fun hxS ↦
          (Finset.mem_erase.mp (hsub hxS)).2
      · rw [Finset.card_insert_of_notMem hiS, hcardS, Nat.sub_add_cancel hr1]
    · exact fun R hR ↦ Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hR)).2
    · exact fun S hS ↦ Finset.erase_insert fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)).1 h)).1 rfl
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem i.2, hT]

/-- Vanishing of the `k`-marginal absolute-value linear projection integral against
`oddSignedMeasure k W`. -/
theorem signedIntegral_oddSignedMeasure_abs_eq_zero {k : ℕ} {W : (Fin 5 → ℕ) → ℝ}
    (hW : ∀ m ∈ countTypes k, signedPatternQ k m =
      ∑ N ∈ zeroSumCountVectors (2 * k + 1), W N * ∏ a : Fin 5, ((N a).choose (m a) : ℝ))
    {T : Finset (Fin (2 * k + 1))} (hT : T.card = k) (t : T → ℝ) :
    signedIntegral (oddSignedMeasure k W) (fun a ↦ |∑ i : T, t i * a i|) = 0 := by
  have hproj := signedIntegral_oddSignedMeasure_proj hW hT (fun y : T → ℝ ↦ |∑ i : T, t i * y i|)
  dsimp only at hproj; rw [hproj]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  suffices h0 : ∑ R ∈ T.powersetCard r,
      (|∑ i : T, t i * (if i.1 ∈ R then (2 : ℝ) else 0)| -
        2 * |∑ i : T, t i * (if i.1 ∈ R then (1 : ℝ) else 0)|) = 0 by rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun R _ ↦ ?_
  rw [sum_mul_ite_mem_eq T R t 2, sum_mul_ite_mem_eq T R t 1, one_mul,
    abs_mul, abs_of_pos two_pos, sub_self]

/-- Evaluation of the `k`-marginal logarithmic linear projection integral against
`oddSignedMeasure k W` via the anomaly sum `sum_mul_coeffD_eq`. -/
theorem signedIntegral_oddSignedMeasure_mul_log_eq {k : ℕ} (hk : 1 ≤ k) {W : (Fin 5 → ℕ) → ℝ}
    (hW : ∀ m ∈ countTypes k, signedPatternQ k m =
      ∑ N ∈ zeroSumCountVectors (2 * k + 1), W N * ∏ a : Fin 5, ((N a).choose (m a) : ℝ))
    {T : Finset (Fin (2 * k + 1))} (hT : T.card = k) (t : T → ℝ) :
    signedIntegral (oddSignedMeasure k W)
        (fun a ↦ (∑ i : T, t i * a i) * Real.log |∑ i : T, t i * a i|) =
      ((2 * ((k : ℝ) + 2) / ((k : ℝ) * (2 * k + 1))) * Real.log 2) * ∑ i : T, t i := by
  have hproj := signedIntegral_oddSignedMeasure_proj hW hT
    (fun y : T → ℝ ↦ (∑ i : T, t i * y i) * Real.log |∑ i : T, t i * y i|)
  dsimp only at hproj; rw [hproj]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hr_term : ∀ r ∈ Finset.Icc 1 k, (coeffD k r / (k.choose r : ℝ)) *
      ∑ R ∈ T.powersetCard r,
        ((∑ i : T, t i * (if i.1 ∈ R then (2 : ℝ) else 0)) *
            Real.log |∑ i : T, t i * (if i.1 ∈ R then (2 : ℝ) else 0)| -
          2 * ((∑ i : T, t i * (if i.1 ∈ R then (1 : ℝ) else 0)) *
            Real.log |∑ i : T, t i * (if i.1 ∈ R then (1 : ℝ) else 0)|)) =
        ((2 * Real.log 2 / (k : ℝ)) * ((r : ℝ) * coeffD k r)) * ∑ i : T, t i := by
    intro r hr; obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
    have hR_term : ∀ R ∈ T.powersetCard r,
        (∑ i : T, t i * (if i.1 ∈ R then (2 : ℝ) else 0)) *
            Real.log |∑ i : T, t i * (if i.1 ∈ R then (2 : ℝ) else 0)| -
          2 * ((∑ i : T, t i * (if i.1 ∈ R then (1 : ℝ) else 0)) *
            Real.log |∑ i : T, t i * (if i.1 ∈ R then (1 : ℝ) else 0)|) =
        2 * Real.log 2 * ∑ i : T, if i.1 ∈ R then t i else 0 := fun R _ ↦ by
      rw [sum_mul_ite_mem_eq T R t 2, sum_mul_ite_mem_eq T R t 1, one_mul]
      exact two_mul_log_abs_sub _
    rw [Finset.sum_congr rfl hR_term, ← Finset.mul_sum, sum_powersetCard_ite_mem hT hr1 t]
    have hch_ne : (k.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrk).ne'
    have hch_nat : k * (k - 1).choose (r - 1) = k.choose r * r := by
      have h := Nat.add_one_mul_choose_eq (k - 1) (r - 1)
      rwa [Nat.sub_add_cancel hk, Nat.sub_add_cancel hr1] at h
    have hch_real : (k : ℝ) * ((k - 1).choose (r - 1) : ℝ) = (k.choose r : ℝ) * (r : ℝ) := by
      exact_mod_cast hch_nat
    have hdiv : ((k - 1).choose (r - 1) : ℝ) / (k.choose r : ℝ) = (r : ℝ) / (k : ℝ) := by
      rw [div_eq_div_iff hch_ne hk0]; linarith [hch_real]
    calc (coeffD k r / (k.choose r : ℝ)) *
          (2 * Real.log 2 * (((k - 1).choose (r - 1) : ℝ) * ∑ i : T, t i))
        = (2 * Real.log 2 * coeffD k r * ∑ i : T, t i) *
            (((k - 1).choose (r - 1) : ℝ) / (k.choose r : ℝ)) := by ring
      _ = (2 * Real.log 2 * coeffD k r * ∑ i : T, t i) * ((r : ℝ) / (k : ℝ)) := by rw [hdiv]
      _ = ((2 * Real.log 2 / (k : ℝ)) * ((r : ℝ) * coeffD k r)) * ∑ i : T, t i := by ring
  rw [Finset.sum_congr rfl hr_term, ← Finset.sum_mul, ← Finset.mul_sum, sum_mul_coeffD_eq hk]
  field_simp [hk0, h2k1]

/-! ### Odd-dimensional lower bound (`σ(2k + 1) > k`) -/

/-- **Odd-dimensional counterexample.** For every `k ≥ 1`, there exist two probability spaces and
measurable random vectors `X₁, X₂ : Ω → Fin (2 * k + 1) → ℝ` whose marginal distributions agree on
every coordinate subset of cardinality at most `k`, while their coordinate sums are unequal
deterministic constants. -/
theorem exists_odd_counterexample {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (X₁ : Ω₁ → Fin (2 * k + 1) → ℝ)
      (X₂ : Ω₂ → Fin (2 * k + 1) → ℝ), Measurable X₁ ∧ Measurable X₂ ∧
      (∀ S : Finset (Fin (2 * k + 1)), S.card ≤ k →
        IdentDistrib (fun ω (i : S) ↦ X₁ ω i) (fun ω (i : S) ↦ X₂ ω i) P₁ P₂) ∧
      ∃ c₁ c₂ : ℝ, c₁ ≠ c₂ ∧ (∀ ω, ∑ i, X₁ ω i = c₁) ∧ (∀ ω, ∑ i, X₂ ω i = c₂) := by
  obtain ⟨W, hW⟩ := exists_weights_finex hk
  let lam : ℝ := (2 * ((k : ℝ) + 2) / ((k : ℝ) * (2 * k + 1))) * Real.log 2
  let ℓ : Fin (2 * k + 1) → ℝ := fun _ ↦ lam
  have hlam_pos : 0 < lam := by
    dsimp only [lam]; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity
  have hℓ : ∑ i : Fin (2 * k + 1), ℓ i ≠ 0 := by
    simp only [ℓ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; positivity
  obtain ⟨Ω₁, Ω₂, m₁, m₂, P₁, P₂, hP₁, hP₂, X₁, X₂, hX₁, hX₂, hT_eq, hc⟩ :=
    exists_stableRealization_ne_sum (oddSignedMeasure k W)
      (exists_finset_zero_sum_support_oddSignedMeasure k W) ℓ
      (fun T hT t ↦ signedIntegral_oddSignedMeasure_abs_eq_zero hW hT t)
      (fun T hT t ↦ by
        rw [signedIntegral_oddSignedMeasure_mul_log_eq hk hW hT t]
        simp only [ℓ, lam, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _) hℓ
  exact ⟨Ω₁, Ω₂, m₁, m₂, P₁, P₂, hP₁, hP₂, X₁, X₂, hX₁, hX₂,
    (forall_identDistrib_card_le_iff_card_eq (by omega)).mpr hT_eq, hc⟩

/-- In odd dimension `2 * k + 1` (`k ≥ 1`), `k`-marginals do not determine the extended expectation
of the coordinate sum. -/
theorem not_isSumExpectationDeterminedByMarginals_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsSumExpectationDeterminedByMarginals (2 * k + 1) k := by
  obtain ⟨Ω₁, Ω₂, _, _, P₁, P₂, _, _, X₁, X₂, hX₁, hX₂, h_marg, c₁, c₂, hne, hs₁, hs₂⟩ :=
    exists_odd_counterexample hk
  refine not_isSumExpectationDeterminedByMarginals_of_integral_sum_ne (by omega)
    hX₁.aemeasurable hX₂.aemeasurable (fun T hT ↦ h_marg T hT.le)
    (by simp only [hs₁]; exact integrable_const c₁)
    (by simp only [hs₂]; exact integrable_const c₂)
    (by simpa only [hs₁, hs₂, integral_const, probReal_univ, one_smul] using hne)

/-- **Odd-dimensional lower bound.** For every `k ≥ 1`, `k < marginalDegreeOfSums (2 * k + 1)`. -/
theorem odd_lower_bound {k : ℕ} (hk : 1 ≤ k) : k < marginalDegreeOfSums (2 * k + 1) :=
  lt_marginalDegreeOfSums_of_not_isSumExpectationDeterminedByMarginals (by omega) (by omega)
    (not_isSumExpectationDeterminedByMarginals_two_mul_add_one hk)

/-! ### Even-dimensional lower bound (`σ(2k + 2) > k`) -/

private lemma measurable_snoc_zero {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {X : Ω → Fin m → ℝ}
    (hX : Measurable X) : Measurable (fun ω ↦ Fin.snoc (α := fun _ ↦ ℝ) (X ω) 0) := by
  refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]; exact measurable_const
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp hX
private lemma sum_snoc_zero {m : ℕ} (x : Fin m → ℝ) :
    ∑ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ ℝ) x 0 i = ∑ j : Fin m, x j := by
  rw [Fin.sum_univ_castSucc]; simp

/-- **Even-dimensional counterexample.** Appending a deterministic `0` coordinate via `Fin.snoc`
to the odd-dimensional counterexample produces two random vectors in `Fin (2 * k + 2) → ℝ` with
matching marginals of size at most `k` and unequal deterministic coordinate sums. -/
theorem exists_even_counterexample {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (Y₁ : Ω₁ → Fin (2 * k + 2) → ℝ)
      (Y₂ : Ω₂ → Fin (2 * k + 2) → ℝ), Measurable Y₁ ∧ Measurable Y₂ ∧
      (∀ S : Finset (Fin (2 * k + 2)), S.card ≤ k →
        IdentDistrib (fun ω (i : S) ↦ Y₁ ω i) (fun ω (i : S) ↦ Y₂ ω i) P₁ P₂) ∧
      ∃ c₁ c₂ : ℝ, c₁ ≠ c₂ ∧ (∀ ω, ∑ i, Y₁ ω i = c₁) ∧ (∀ ω, ∑ i, Y₂ ω i = c₂) := by
  obtain ⟨Ω₁, Ω₂, m₁, m₂, P₁, P₂, hP₁, hP₂, X₁, X₂, hX₁, hX₂, h_marg, c₁, c₂, hne, hs₁, hs₂⟩ :=
    exists_odd_counterexample hk
  let Y₁ : Ω₁ → Fin (2 * k + 2) → ℝ := fun ω ↦ Fin.snoc (α := fun _ ↦ ℝ) (X₁ ω) 0
  let Y₂ : Ω₂ → Fin (2 * k + 2) → ℝ := fun ω ↦ Fin.snoc (α := fun _ ↦ ℝ) (X₂ ω) 0
  refine ⟨Ω₁, Ω₂, m₁, m₂, P₁, P₂, hP₁, hP₂, Y₁, Y₂,
    measurable_snoc_zero hX₁, measurable_snoc_zero hX₂, ?_,
    ⟨c₁, c₂, hne, fun ω ↦ (sum_snoc_zero (X₁ ω)).trans (hs₁ ω),
      fun ω ↦ (sum_snoc_zero (X₂ ω)).trans (hs₂ ω)⟩⟩
  intro S hS
  let S₀ : Finset (Fin (2 * k + 1)) :=
    Finset.univ.filter fun j : Fin (2 * k + 1) ↦ j.castSucc ∈ S
  have hS₀_card : S₀.card ≤ k := by
    have hsub : S₀.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ ⊆ S := fun i hi ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi; exact (Finset.mem_filter.mp hj).2
    exact (Finset.card_map _).symm.trans_le ((Finset.card_le_card hsub).trans hS)
  let extMap : (S₀ → ℝ) → (S → ℝ) := fun z i ↦
    Fin.lastCases (motive := fun idx : Fin ((2 * k + 1) + 1) ↦ idx ∈ S → ℝ)
      (fun _ ↦ 0) (fun j hj ↦ z ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) i.1 i.2
  have hmeas_ext : Measurable extMap := measurable_pi_iff.mpr fun ⟨i, hi⟩ ↦ by
    cases i using Fin.lastCases with
    | last => simp only [extMap, Fin.lastCases_last]; exact measurable_const
    | cast _ => simp only [extMap, Fin.lastCases_castSucc]; exact measurable_pi_apply _
  have hext_snoc : ∀ x : Fin (2 * k + 1) → ℝ,
      extMap (fun j : S₀ ↦ x j.1) = fun i : S ↦ Fin.snoc (α := fun _ ↦ ℝ) x 0 i.1 := fun x ↦
    funext fun ⟨i, _⟩ ↦ by cases i using Fin.lastCases <;> simp [extMap]
  have hcomp := (h_marg S₀ hS₀_card).comp hmeas_ext
  have h₁ : (extMap ∘ fun ω (j : S₀) ↦ X₁ ω j.1) = fun ω (i : S) ↦ Y₁ ω i.1 :=
    funext fun ω ↦ hext_snoc (X₁ ω)
  have h₂ : (extMap ∘ fun ω (j : S₀) ↦ X₂ ω j.1) = fun ω (i : S) ↦ Y₂ ω i.1 :=
    funext fun ω ↦ hext_snoc (X₂ ω)
  rwa [h₁, h₂] at hcomp

/-- In even dimension `2 * k + 2` (`k ≥ 1`), `k`-marginals do not determine the extended
expectation of the coordinate sum. -/
theorem not_isSumExpectationDeterminedByMarginals_two_mul_add_two {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsSumExpectationDeterminedByMarginals (2 * k + 2) k := by
  obtain ⟨Ω₁, Ω₂, _, _, P₁, P₂, _, _, Y₁, Y₂, hY₁, hY₂, h_marg, c₁, c₂, hne, hs₁, hs₂⟩ :=
    exists_even_counterexample hk
  refine not_isSumExpectationDeterminedByMarginals_of_integral_sum_ne (by omega)
    hY₁.aemeasurable hY₂.aemeasurable (fun T hT ↦ h_marg T hT.le)
    (by simp only [hs₁]; exact integrable_const c₁)
    (by simp only [hs₂]; exact integrable_const c₂)
    (by simpa only [hs₁, hs₂, integral_const, probReal_univ, one_smul] using hne)

/-- **Even-dimensional lower bound.** For every `k ≥ 1`, `k < marginalDegreeOfSums (2 * k + 2)`. -/
theorem even_lower_bound {k : ℕ} (hk : 1 ≤ k) : k < marginalDegreeOfSums (2 * k + 2) :=
  lt_marginalDegreeOfSums_of_not_isSumExpectationDeterminedByMarginals (by omega) (by omega)
    (not_isSumExpectationDeterminedByMarginals_two_mul_add_two hk)

/-! ### Main theorem: `σ(n) = ⌈n / 2⌉` for every `n ≥ 2` -/

/-- **Exact marginal degree of sums (`ℕ` floor form).** For every `n ≥ 2`,
`marginalDegreeOfSums n = (n + 1) / 2`. -/
theorem marginalDegreeOfSums_eq_ceil_half {n : ℕ} (hn : 2 ≤ n) :
    marginalDegreeOfSums n = (n + 1) / 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact marginalDegreeOfSums_two
  · refine le_antisymm (marginalDegreeOfSums_le_ceil_half hn) ?_
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have heven := even_lower_bound (k := m - 1) (by omega)
      rw [show 2 * (m - 1) + 2 = 2 * m by omega] at heven; omega
    · have hodd := odd_lower_bound (k := m) (by omega); omega

/-- **Exact marginal degree of sums (`Nat.ceil` form).** For every `n ≥ 2`,
`marginalDegreeOfSums n = ⌈(n : ℝ) / 2⌉₊`. -/
theorem marginalDegreeOfSums_eq_natCeil {n : ℕ} (hn : 2 ≤ n) :
    marginalDegreeOfSums n = Nat.ceil ((n : ℝ) / 2) := by
  rw [marginalDegreeOfSums_eq_ceil_half hn, ceil_half_eq_nat_ceil]

/-- Necessary and sufficient marginal-order characterization: for `n ≥ 2`, `k`-marginals determine
the extended expectation of the coordinate sum if and only if `(n + 1) / 2 ≤ k` and `k ≤ n`. -/
theorem isSumExpectationDeterminedByMarginals_iff {n k : ℕ} (hn : 2 ≤ n) :
    IsSumExpectationDeterminedByMarginals n k ↔ (n + 1) / 2 ≤ k ∧ k ≤ n := by
  refine ⟨fun hk ↦ ⟨?_, hk.le_dim⟩, fun ⟨hlo, hhi⟩ ↦
    isSumExpectationDeterminedByMarginals_mono (isSumExpectationDeterminedByMarginals_ceil_half hn)
      hlo hhi⟩
  rw [← marginalDegreeOfSums_eq_ceil_half hn]
  exact marginalDegreeOfSums_le_of_isSumExpectationDeterminedByMarginals hk

/-- Concrete evaluation in dimension `3`: `marginalDegreeOfSums 3 = 2` (Simons's three-variable
phenomenon). -/
@[simp, grind =] theorem marginalDegreeOfSums_three : marginalDegreeOfSums 3 = 2 := by
  simpa using marginalDegreeOfSums_eq_ceil_half (n := 3) (by omega)

/-- Concrete evaluation in dimension `4`: `marginalDegreeOfSums 4 = 2`. -/
@[simp, grind =] theorem marginalDegreeOfSums_four : marginalDegreeOfSums 4 = 2 := by
  simpa using marginalDegreeOfSums_eq_ceil_half (n := 4) (by omega)

end Papers.arxiv_2606_30400
