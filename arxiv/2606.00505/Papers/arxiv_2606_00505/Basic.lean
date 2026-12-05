module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wai Lee, "Prescribed realisation of
   longest runs in continued fractions", arXiv:2606.00505, https://arxiv.org/abs/2606.00505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Periodic

/-!
# Longest Runs, Admissibility, and Continued-Fraction Prefix Maps

Formalizes the foundational definitions and basic properties of Ying Wai Lee,
*Prescribed realisation of longest runs in continued fractions* (`arXiv:2606.00505`, Sections 1–3),
built on canonical continued-fraction objects (`GenContFract.continuant`, `GenContFract.cfDigit`,
`GenContFract.closedCylinder`, `GenContFract.cylinderParamEval`, `GenContFract.metallicMean`):

1. **Longest-run functions and admissibility**: `seqLongestRun`, `longestRun` ($L_n(x, \lambda)$),
   `overallLongestRun` ($R_n(x)$), `IsAdmissible` (Definition 1).
2. **Continued-fraction words, cylinders, and prefix maps**: `wordToSeq`, `wordCyl`
   ($\mathcal{I}(\omega)$), `prefixMap` ($T_\omega$), `boundedSet` ($\mathcal{F}_B$).

## Main declarations

- `Papers.arxiv_2606_00505.seqLongestRun`, `Papers.arxiv_2606_00505.longestRun`,
  `Papers.arxiv_2606_00505.overallLongestRun`, `Papers.arxiv_2606_00505.IsAdmissible`
- `Papers.arxiv_2606_00505.wordToSeq`, `Papers.arxiv_2606_00505.wordCyl`,
  `Papers.arxiv_2606_00505.prefixMap`, `Papers.arxiv_2606_00505.boundedSet`

## Source correspondence

`main.tex` (`arXiv:2606.00505`), Sections 1–3:
longest-run functions $L_n(x, \lambda)$ and $R_n(x)$, Definition 1 (`IsAdmissible`), cylinders
$\mathcal{I}(\omega)$, prefix maps $T_\omega$, and bounded-quotient sets $\mathcal{F}_B$.

## Formalization Notes

See `Papers/arxiv_2606_00505/BasicLemmas.lean` (`erratum_cylinder_closure_counterexample`) for the
cylinder closure convention note in `main.tex` (lines 196–200).
-/

public section

open Filter GenContFract Set Topology
open scoped ENNReal

namespace Papers.arxiv_2606_00505

/-! ### Longest-Run Functions and Admissibility -/

section LongestRun

private def runPrefixInd (a : ℕ → ℕ) (lam j k : ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 k, if a (j + i) = lam then 1 else 0

private lemma runPrefixInd_eq_one_iff {a : ℕ → ℕ} {lam j k : ℕ} :
    runPrefixInd a lam j k = 1 ↔ ∀ i, 1 ≤ i → i ≤ k → a (j + i) = lam := by
  classical
  simp only [runPrefixInd, Finset.prod_eq_one_iff, Finset.mem_Icc, and_imp]
  refine ⟨fun h i hi1 hik ↦ ?_, fun h i hi1 hik ↦ by simp [h i hi1 hik]⟩
  by_contra hne
  have := h i hi1 hik
  simp [hne] at this

private lemma runPrefixInd_eq_zero_or_one (a : ℕ → ℕ) (lam j k : ℕ) :
    runPrefixInd a lam j k = 0 ∨ runPrefixInd a lam j k = 1 := by
  classical
  by_cases h : ∀ i, 1 ≤ i → i ≤ k → a (j + i) = lam
  · exact Or.inr (runPrefixInd_eq_one_iff.mpr h)
  · left
    push Not at h
    rcases h with ⟨i, hi1, hik, hne⟩
    exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hi1, hik⟩) (ite_eq_right hne)

/-- Length of the longest `lam`-run starting immediately after position `j` inside `1..n`. -/
def seqRunFrom (a : ℕ → ℕ) (n lam j : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 (n - j), runPrefixInd a lam j k

/-- Definitional equation for `seqRunFrom`. -/
theorem seqRunFrom_def (a : ℕ → ℕ) (n lam j : ℕ) :
    seqRunFrom a n lam j =
      ∑ k ∈ Finset.Icc 1 (n - j), ∏ i ∈ Finset.Icc 1 k, if a (j + i) = lam then 1 else 0 := by
  rfl

private lemma le_seqRunFrom_iff {a : ℕ → ℕ} {n lam j k : ℕ} (hjn : j ≤ n) :
    k ≤ seqRunFrom a n lam j ↔ j + k ≤ n ∧ ∀ i, 1 ≤ i → i ≤ k → a (j + i) = lam := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 (n - j)).filter fun m ↦ runPrefixInd a lam j m = 1
  have hsum : seqRunFrom a n lam j = S.card := by
    rw [seqRunFrom, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases runPrefixInd_eq_zero_or_one a lam j m with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsum]
  constructor
  · intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨hjn, fun _ hi1 hi0 ↦ by omega⟩
    · by_contra hfail
      have hlt : ∀ m ∈ S, m < k := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmI, hpm⟩
        have hm_le : m ≤ n - j := (Finset.mem_Icc.mp hmI).2
        by_contra hmk
        have hkm : k ≤ m := Nat.le_of_not_lt hmk
        have hpk := runPrefixInd_eq_one_iff.mpr fun i hi1 hik ↦
          runPrefixInd_eq_one_iff.mp hpm i hi1 (hik.trans hkm)
        exact hfail ⟨by omega, runPrefixInd_eq_one_iff.mp hpk⟩
      have hsub : S ⊆ Finset.Icc 1 (k - 1) := fun m hm ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
          Nat.le_sub_one_of_lt (hlt m hm)⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      omega
  · rintro ⟨hjk, hrun⟩
    have hsub : Finset.Icc 1 k ⊆ S := fun m hm ↦ by
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩,
        runPrefixInd_eq_one_iff.mpr fun i hi1 him ↦ hrun i hi1 (him.trans hmk)⟩
    have hcard := Finset.card_le_card hsub
    simpa [Nat.card_Icc] using hcard

/-- Maximum length of a consecutive run of symbol `lam` in `a 1, …, a n`. -/
def seqLongestRun (a : ℕ → ℕ) (n lam : ℕ) : ℕ :=
  (Finset.range n).sup (seqRunFrom a n lam)

/-- Definitional equation for `seqLongestRun`. -/
theorem seqLongestRun_def (a : ℕ → ℕ) (n lam : ℕ) :
    seqLongestRun a n lam = (Finset.range n).sup (seqRunFrom a n lam) := by rfl

/-- Exact run-existence characterization of `k ≤ seqLongestRun a n lam`. -/
theorem le_seqLongestRun_iff {a : ℕ → ℕ} {n lam k : ℕ} :
    k ≤ seqLongestRun a n lam ↔
      k = 0 ∨ ∃ j, j + k ≤ n ∧ ∀ i, 1 ≤ i → i ≤ k → a (j + i) = lam := by
  rw [seqLongestRun_def]
  constructor
  · intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact Or.inl rfl
    · right
      have hn_ne : (Finset.range n).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sup_empty] at hk
        change k ≤ 0 at hk
        omega
      obtain ⟨j, hj_mem, hjeq⟩ := Finset.exists_mem_eq_sup' hn_ne (seqRunFrom a n lam)
      have hj_lt : j < n := Finset.mem_range.mp hj_mem
      rw [← Finset.sup'_eq_sup hn_ne, hjeq] at hk
      exact ⟨j, (le_seqRunFrom_iff hj_lt.le).mp hk⟩
  · rintro (rfl | ⟨j, hjk, hrun⟩)
    · exact Nat.zero_le _
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact Nat.zero_le _
      · have hj_mem : j ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        exact ((le_seqRunFrom_iff (by omega)).mpr ⟨hjk, hrun⟩).trans
          (Finset.le_sup (f := seqRunFrom a n lam) hj_mem)

/-- `seqLongestRun a n lam` never exceeds the prefix length `n`. -/
theorem seqLongestRun_le (a : ℕ → ℕ) (n lam : ℕ) : seqLongestRun a n lam ≤ n := by
  by_contra hlt
  have hgt : n + 1 ≤ seqLongestRun a n lam := Nat.lt_of_not_le hlt
  rcases le_seqLongestRun_iff.mp hgt with h0 | ⟨j, hjk, _⟩
  · omega
  · omega

/-- `seqLongestRun a n lam` is monotone in `n`. -/
theorem seqLongestRun_mono (a : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) (lam : ℕ) :
    seqLongestRun a m lam ≤ seqLongestRun a n lam := by
  rw [le_seqLongestRun_iff]
  rcases Nat.eq_zero_or_pos (seqLongestRun a m lam) with h0 | hpos
  · exact Or.inl h0
  · right
    rcases le_seqLongestRun_iff.mp (le_rfl (a := seqLongestRun a m lam)) with h0' | ⟨j, hjm, hrun⟩
    · omega
    · exact ⟨j, hjm.trans hmn, hrun⟩

/-- `seqLongestRun a n lam` depends only on `a 1, …, a n`. -/
theorem seqLongestRun_congr {a b : ℕ → ℕ} {n lam : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) :
    seqLongestRun a n lam = seqLongestRun b n lam := by
  apply le_antisymm
  · rw [le_seqLongestRun_iff]
    rcases Nat.eq_zero_or_pos (seqLongestRun a n lam) with h0 | _
    · exact Or.inl h0
    · right
      rcases le_seqLongestRun_iff.mp (le_rfl (a := seqLongestRun a n lam)) with
        h0' | ⟨j, hjn, hrun⟩
      · omega
      · exact ⟨j, hjn,
          fun i hi1 hik ↦ (h (j + i) (by omega) (by omega)).symm.trans (hrun i hi1 hik)⟩
  · rw [le_seqLongestRun_iff]
    rcases Nat.eq_zero_or_pos (seqLongestRun b n lam) with h0 | _
    · exact Or.inl h0
    · right
      rcases le_seqLongestRun_iff.mp (le_rfl (a := seqLongestRun b n lam)) with
        h0' | ⟨j, hjn, hrun⟩
      · omega
      · exact ⟨j, hjn, fun i hi1 hik ↦ (h (j + i) (by omega) (by omega)).trans (hrun i hi1 hik)⟩

/-- On a constant sequence equal to `lam`, `seqLongestRun` equals `n`. -/
theorem seqLongestRun_const_eq (n lam : ℕ) :
    seqLongestRun (fun _ ↦ lam) n lam = n := by
  apply le_antisymm (seqLongestRun_le _ n lam)
  rw [le_seqLongestRun_iff]
  exact Or.inr ⟨0, by omega, fun _ _ _ ↦ rfl⟩

/-- If `lam` does not occur among `a 1, …, a n`, then `seqLongestRun a n lam = 0`. -/
theorem seqLongestRun_eq_zero_of_forall_ne {a : ℕ → ℕ} {n lam : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → a i ≠ lam) :
    seqLongestRun a n lam = 0 := by
  by_contra hne
  have h1 : 1 ≤ seqLongestRun a n lam := Nat.pos_of_ne_zero hne
  rcases le_seqLongestRun_iff.mp h1 with h0 | ⟨j, hjn, hrun⟩
  · omega
  · exact h (j + 1) (by omega) (by omega) (hrun 1 le_rfl le_rfl)

/-- Fixed-symbol longest-run function $L_n(x, \lambda)$ for continued-fraction partial
quotients of `x`. -/
noncomputable def longestRun (x : ℝ) (n lam : ℕ) : ℕ :=
  seqLongestRun (cfDigit x) n lam

/-- Definitional equation for `longestRun`. -/
theorem longestRun_def (x : ℝ) (n lam : ℕ) :
    longestRun x n lam = seqLongestRun (cfDigit x) n lam := by rfl

/-- Exact run-existence characterization of `k ≤ longestRun x n lam`. -/
theorem le_longestRun_iff {x : ℝ} {n lam k : ℕ} :
    k ≤ longestRun x n lam ↔
      k = 0 ∨ ∃ j, j + k ≤ n ∧ ∀ i, 1 ≤ i → i ≤ k → cfDigit x (j + i) = lam := by
  rw [longestRun_def, le_seqLongestRun_iff]

/-- `longestRun x n lam` is at most `n`. -/
theorem longestRun_le (x : ℝ) (n lam : ℕ) : longestRun x n lam ≤ n :=
  seqLongestRun_le (cfDigit x) n lam

/-- `longestRun x n lam` is monotone in `n`. -/
theorem longestRun_mono (x : ℝ) {m n : ℕ} (hmn : m ≤ n) (lam : ℕ) :
    longestRun x m lam ≤ longestRun x n lam :=
  seqLongestRun_mono (cfDigit x) hmn lam

/-- Congruence of `longestRun` when partial quotients agree up to index `n`. -/
theorem longestRun_congr_cfDigit {x y : ℝ} {n lam : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → cfDigit x i = cfDigit y i) :
    longestRun x n lam = longestRun y n lam :=
  seqLongestRun_congr h

/-- Extended nonnegative quotient form of dominance: `(a : ℝ≥0∞) / b > 1 ↔ b < a`. -/
theorem one_lt_ennreal_div_iff_lt (a b : ℕ) :
    (1 : ℝ≥0∞) < (a : ℝ≥0∞) / (b : ℝ≥0∞) ↔ b < a := by
  rcases eq_or_ne b 0 with rfl | hb0
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · simp [ha0, Nat.pos_of_ne_zero ha0, ENNReal.div_zero]
  · have hb_pos : (0 : ℝ≥0∞) < (b : ℝ≥0∞) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
    have hb_top : (b : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top b
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hb_pos.ne') (Or.inl hb_top), one_mul]
    exact Nat.cast_lt

/-- Overall longest-run function $R_n(x) = \max_{\lambda \in \mathbb{N}} L_n(x, \lambda)$. -/
noncomputable def overallLongestRun (x : ℝ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).image (cfDigit x)).sup (longestRun x n)

/-- Definitional equation for `overallLongestRun`. -/
theorem overallLongestRun_def (x : ℝ) (n : ℕ) :
    overallLongestRun x n = ((Finset.Icc 1 n).image (cfDigit x)).sup (longestRun x n) := by rfl

/-- `longestRun x n lam ≤ overallLongestRun x n` for every symbol `lam`. -/
theorem longestRun_le_overallLongestRun (x : ℝ) (n lam : ℕ) :
    longestRun x n lam ≤ overallLongestRun x n := by
  rcases Nat.eq_zero_or_pos (longestRun x n lam) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · rcases le_longestRun_iff.mp hpos with h0 | ⟨j, hjn, hrun⟩
    · omega
    · have hmem : lam ∈ (Finset.Icc 1 n).image (cfDigit x) :=
        Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, hjn⟩, hrun 1 le_rfl le_rfl⟩
      exact Finset.le_sup hmem

/-- For `1 ≤ n` and `x ∈ [0, 1)` irrational, `overallLongestRun x n` is attained at some
symbol `lam ≥ 1` and bounds all `longestRun x n lam`. -/
theorem isGreatest_overallLongestRun {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational x) {n : ℕ} (hn : 1 ≤ n) :
    (∃ lam, 1 ≤ lam ∧ longestRun x n lam = overallLongestRun x n) ∧
      ∀ lam, longestRun x n lam ≤ overallLongestRun x n := by
  have hne : ((Finset.Icc 1 n).image (cfDigit x)).Nonempty :=
    ⟨cfDigit x 1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, rfl⟩⟩
  obtain ⟨lam, hmem, hsup⟩ := Finset.exists_mem_eq_sup' hne (longestRun x n)
  rcases Finset.mem_image.mp hmem with ⟨i, hi, rfl⟩
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hpos : 1 ≤ cfDigit x i := (irrational_iff_forall_one_le_cfDigit hx).mp hirr i hi1
  refine ⟨⟨cfDigit x i, hpos, ?_⟩, longestRun_le_overallLongestRun x n⟩
  rw [overallLongestRun_def, ← Finset.sup'_eq_sup hne]
  exact hsup.symm

/-- Admissibility of a growth scale `f : ℕ → ℕ` (Definition 1 of `arXiv:2606.00505`). -/
def IsAdmissible (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 1 ≤ f n) ∧
    (∀ ⦃m n⦄, 1 ≤ m → m ≤ n → f m ≤ f n) ∧
    Tendsto f atTop atTop ∧
    Tendsto (fun n ↦ (f (n + f n) : ℝ) / (f n : ℝ)) atTop (𝓝 1)

/-- Definitional equation for `IsAdmissible`. -/
theorem isAdmissible_def (f : ℕ → ℕ) :
    IsAdmissible f =
      ((∀ n, 1 ≤ n → 1 ≤ f n) ∧
        (∀ ⦃m n⦄, 1 ≤ m → m ≤ n → f m ≤ f n) ∧
        Tendsto f atTop atTop ∧
        Tendsto (fun n ↦ (f (n + f n) : ℝ) / (f n : ℝ)) atTop (𝓝 1)) := by rfl

/-- Characterization of `IsAdmissible`. -/
@[simp, grind =]
theorem isAdmissible_iff {f : ℕ → ℕ} :
    IsAdmissible f ↔
      (∀ n, 1 ≤ n → 1 ≤ f n) ∧
        (∀ ⦃m n⦄, 1 ≤ m → m ≤ n → f m ≤ f n) ∧
        Tendsto f atTop atTop ∧
        Tendsto (fun n ↦ (f (n + f n) : ℝ) / (f n : ℝ)) atTop (𝓝 1) := Iff.rfl

/-- An admissible function takes values `≥ 1` on `n ≥ 1`. -/
theorem IsAdmissible.one_le {f : ℕ → ℕ} (hf : IsAdmissible f) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ f n := hf.1 n hn

/-- An admissible function is non-decreasing on `n ≥ 1`. -/
theorem IsAdmissible.mono {f : ℕ → ℕ} (hf : IsAdmissible f) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : f m ≤ f n := hf.2.1 hm hmn

/-- An admissible function is unbounded. -/
theorem IsAdmissible.tendsto_atTop {f : ℕ → ℕ} (hf : IsAdmissible f) :
    Tendsto f atTop atTop := hf.2.2.1

/-- An admissible function satisfies the self-neglecting limit `f(n + f(n)) / f(n) → 1`. -/
theorem IsAdmissible.selfNeglecting {f : ℕ → ℕ} (hf : IsAdmissible f) :
    Tendsto (fun n ↦ (f (n + f n) : ℝ) / (f n : ℝ)) atTop (𝓝 1) := hf.2.2.2

end LongestRun

/-! ### Words, Cylinders, Prefix Maps, and Bounded Partial Quotients -/

section WordsAndCylinders

/-- Extension of a finite digit word `ω : List ℕ` to a `1`-indexed sequence defaulting to `1`. -/
def wordToSeq (ω : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ω[i]?.getD 1

/-- Definitional equation for `wordToSeq`. -/
theorem wordToSeq_def (ω : List ℕ) (n : ℕ) :
    wordToSeq ω n = match n with | 0 => 0 | i + 1 => ω[i]?.getD 1 := by
  cases n <;> rfl

/-- `wordToSeq ω 0 = 0`. -/
@[simp, grind =]
theorem wordToSeq_zero (ω : List ℕ) : wordToSeq ω 0 = 0 := by rfl

/-- At `1 ≤ j ≤ ω.length`, `wordToSeq ω j` equals `ω[j - 1]`. -/
theorem wordToSeq_getElem (ω : List ℕ) {i : ℕ} (hi : i < ω.length) :
    wordToSeq ω (i + 1) = ω[i] := by
  simp [wordToSeq_def, List.getElem?_eq_getElem hi]

/-- Every entry `wordToSeq ω n` (`1 ≤ n`) is at least `1` whenever all entries of `ω` are `≥ 1`. -/
theorem wordToSeq_one_le {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ wordToSeq ω n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases hi : i < ω.length
  · rw [wordToSeq_getElem ω hi]; exact hω ω[i] (List.getElem_mem hi)
  · simp [wordToSeq_def, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

/-- Continuant denominator of `wordToSeq ω` at `ω.length` equals `GenContFract.continuant ω`. -/
theorem continuant_eq_cfDenSeq_wordToSeq (ω : List ℕ) :
    continuant ω = cfDenSeq (wordToSeq ω) ω.length := by
  rw [cfDenSeq_eq_continuant]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi : i < ω.length := by simpa using hi2
    simp [wordToSeq_getElem ω hi]

/-- Positivity of `continuant ω` when all entries of `ω` are at least `1`. -/
theorem continuant_word_pos {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) : 0 < continuant ω :=
  continuant_pos (R := ℕ) hω

/-- Closed fundamental continued-fraction cylinder $\mathcal{I}(\omega)$ of a finite word
`ω : List ℕ`. -/
noncomputable def wordCyl (ω : List ℕ) : Set ℝ :=
  closedCylinder (wordToSeq ω) ω.length

/-- Definitional equation for `wordCyl`. -/
theorem wordCyl_def (ω : List ℕ) :
    wordCyl ω = closedCylinder (wordToSeq ω) ω.length := by rfl

/-- `wordCyl [] = [0, 1]`. -/
@[simp, grind =]
theorem wordCyl_nil : wordCyl [] = Set.Icc (0 : ℝ) 1 := by
  simp [wordCyl_def]

/-- `wordCyl ω` is the closure of the set of irrationals in `[0, 1)` matching prefix `ω`. -/
theorem wordCyl_eq_closure_irrational {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) :
    wordCyl ω =
      closure {x ∈ Set.Ico (0 : ℝ) 1 |
        Irrational x ∧ ∀ (i : ℕ) (hi : i < ω.length), cfDigit x (i + 1) = ω[i]} := by
  have ha : ∀ j, 1 ≤ j → j ≤ ω.length → 1 ≤ wordToSeq ω j :=
    fun _ hj _ ↦ wordToSeq_one_le hω hj
  let S : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 |
    Irrational x ∧ ∀ (i : ℕ) (hi : i < ω.length), cfDigit x (i + 1) = ω[i]}
  have hsub_closed : S ⊆ wordCyl ω := by
    rintro x ⟨hx, hirr, hdig⟩
    rw [wordCyl_def, mem_closedCylinder_iff_of_irrational hx hirr ha]
    intro k hk1 hkn
    rw [show k = (k - 1) + 1 by omega, wordToSeq_getElem ω (by omega)]
    exact hdig (k - 1) (by omega)
  have hopen_sub : openCylinder (wordToSeq ω) ω.length ⊆ closure S := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx_left := (openCylinder_def _ _ ▸ hx).1
    have hx_right := (openCylinder_def _ _ ▸ hx).2
    let lo : ℝ := max (cylinderLeft (wordToSeq ω) ω.length) (x - ε / 2)
    let hi : ℝ := min (cylinderRight (wordToSeq ω) ω.length) (x + ε / 2)
    have hlohi : lo < hi := by
      dsimp only [lo, hi]
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨hx_left.trans hx_right, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨y, hy_irr, hyl, hyh⟩ := exists_irrational_btwn hlohi
    have hy_open : y ∈ openCylinder (wordToSeq ω) ω.length := by
      rw [openCylinder_def]
      exact ⟨(le_max_left _ _).trans_lt hyl, hyh.trans_le (min_le_left _ _)⟩
    have hy_dig := cfDigit_eq_of_mem_openCylinder ha hy_open
    have hyS : y ∈ S := ⟨hy_dig.1, hy_irr, fun i hi' ↦ by
      have := hy_dig.2 (i + 1) (by omega) (by omega)
      rwa [wordToSeq_getElem ω hi'] at this⟩
    have hdist : dist x y < ε := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have hlo2 : x - ε / 2 < y := (le_max_right _ _).trans_lt hyl
      have hhi2 : y < x + ε / 2 := hyh.trans_le (min_le_right _ _)
      constructor <;> linarith
    exact ⟨y, hyS, hdist⟩
  apply le_antisymm
  · rw [wordCyl_def, ← closure_openCylinder ha]
    exact closure_minimal hopen_sub isClosed_closure
  · exact closure_minimal hsub_closed (isClosed_closedCylinder _ _)

/-- Irrational points in `[0, 1)` belong to `wordCyl ω` iff their initial digits match `ω`. -/
theorem mem_wordCyl_iff_of_irrational {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hirr : Irrational x) :
    x ∈ wordCyl ω ↔ ∀ (i : ℕ) (hi : i < ω.length), cfDigit x (i + 1) = ω[i] := by
  have ha : ∀ j, 1 ≤ j → j ≤ ω.length → 1 ≤ wordToSeq ω j :=
    fun _ hj _ ↦ wordToSeq_one_le hω hj
  rw [wordCyl_def, mem_closedCylinder_iff_of_irrational hx hirr ha]
  refine ⟨fun h i hi ↦ ?_, fun h k hk1 hkn ↦ ?_⟩
  · simpa [wordToSeq_getElem ω hi] using h (i + 1) (by omega) hi
  · rw [show k = (k - 1) + 1 by omega, wordToSeq_getElem ω (by omega)]
    exact h (k - 1) (by omega)

/-- Appending a suffix shrinks `wordCyl`: `wordCyl (u ++ v) ⊆ wordCyl u`. -/
theorem wordCyl_append_subset {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) :
    wordCyl (u ++ v) ⊆ wordCyl u := by
  have huv : ∀ d ∈ u ++ v, 1 ≤ d := fun d hd ↦
    (List.mem_append.mp hd).elim (hu d) (hv d)
  have hcongr :
      closedCylinder (wordToSeq (u ++ v)) u.length = closedCylinder (wordToSeq u) u.length :=
    closedCylinder_congr fun j hj1 hj2 ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      rw [wordToSeq_getElem (u ++ v) (by simp; omega), wordToSeq_getElem u (by omega),
        List.getElem_append_left (by omega)]
  rw [wordCyl_def, wordCyl_def, ← hcongr]
  exact closedCylinder_mono_subset (by simp) fun _ hj _ ↦ wordToSeq_one_le huv hj

/-- Diameter of `wordCyl ω` is at most `1 / K(ω) ^ 2`. -/
theorem diam_wordCyl_le_one_div_sq {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) :
    Metric.diam (wordCyl ω) ≤ 1 / ((continuant ω : ℕ) : ℝ) ^ 2 := by
  have ha : ∀ j, 1 ≤ j → j ≤ ω.length → 1 ≤ wordToSeq ω j :=
    fun _ hj _ ↦ wordToSeq_one_le hω hj
  rw [wordCyl_def, continuant_eq_cfDenSeq_wordToSeq]
  exact diam_closedCylinder_le_one_div_sq ha

/-- Continued-fraction prefix map $T_\omega(\xi) = (p_n + \xi p_{n-1}) / (q_n + \xi q_{n-1})$. -/
noncomputable def prefixMap (ω : List ℕ) (ξ : ℝ) : ℝ :=
  cylinderParamEval (wordToSeq ω) ω.length ξ

/-- Definitional equation for `prefixMap`. -/
theorem prefixMap_def (ω : List ℕ) (ξ : ℝ) :
    prefixMap ω ξ = cylinderParamEval (wordToSeq ω) ω.length ξ := by rfl

/-- `prefixMap [] ξ = ξ`. -/
@[simp, grind =]
theorem prefixMap_nil (ξ : ℝ) : prefixMap [] ξ = ξ := by
  simp [prefixMap_def]

/-- Composition compatibility `prefixMap (u ++ v) ξ = prefixMap u (prefixMap v ξ)` for `ξ ≥ 0`. -/
theorem prefixMap_append {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    prefixMap (u ++ v) ξ = prefixMap u (prefixMap v ξ) := by
  have huv : ∀ d ∈ u ++ v, 1 ≤ d := fun d hd ↦
    (List.mem_append.mp hd).elim (hu d) (hv d)
  have h1 : ∀ j, 1 ≤ j → j ≤ (u ++ v).length → 1 ≤ wordToSeq (u ++ v) j :=
    fun _ hj _ ↦ wordToSeq_one_le huv hj
  have h2 : ∀ j, 1 ≤ j → j ≤ u.length → 1 ≤ wordToSeq u j :=
    fun _ hj _ ↦ wordToSeq_one_le hu hj
  have h3 : ∀ j, 1 ≤ j → j ≤ v.length → 1 ≤ wordToSeq v j :=
    fun _ hj _ ↦ wordToSeq_one_le hv hj
  have hden_v : 0 ≤ prefixMap v ξ := by
    rw [prefixMap_def]
    have hden := cylinderParamEval_den_pos h3 hξ
    rw [cylinderParamEval_def]
    refine div_nonneg (add_nonneg (by exact_mod_cast cfNumSeqInt_zero_nonneg _ _)
      (mul_nonneg hξ (by exact_mod_cast cfNumZeroPrev_nonneg _ _))) hden.le
  rw [prefixMap_def (u ++ v), prefixMap_def u, cylinderParamEval_eq_foldr h1 hξ,
    cylinderParamEval_eq_foldr h2 hden_v,
    prefixMap_def v, cylinderParamEval_eq_foldr h3 hξ]
  have hmap_uv :
      ((List.range (u ++ v).length).map fun i ↦ (wordToSeq (u ++ v) (i + 1) : ℝ)) =
        ((List.range u.length).map fun i ↦ (wordToSeq u (i + 1) : ℝ)) ++
          ((List.range v.length).map fun i ↦ (wordToSeq v (i + 1) : ℝ)) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < u.length + v.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range]
      by_cases hiu : i < u.length
      · rw [List.getElem_append_left (by simpa using hiu)]
        simp [wordToSeq_getElem (u ++ v) (by simp; omega), wordToSeq_getElem u hiu,
          List.getElem_append_left hiu]
      · rw [List.getElem_append_right (by simpa using hiu)]
        simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
        rw [wordToSeq_getElem (u ++ v) (by simp; omega), wordToSeq_getElem v (by omega),
          List.getElem_append_right (Nat.le_of_not_lt hiu)]
  rw [hmap_uv, List.foldr_append]

/-- Image of `[0, 1]` under `prefixMap ω` is `wordCyl ω`. -/
theorem prefixMap_image_Icc {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) :
    prefixMap ω '' Set.Icc (0 : ℝ) 1 = wordCyl ω := by
  have ha : ∀ j, 1 ≤ j → j ≤ ω.length → 1 ≤ wordToSeq ω j :=
    fun _ hj _ ↦ wordToSeq_one_le hω hj
  rw [wordCyl_def, closedCylinder_eq_image ha]
  rfl

/-- `prefixMap ω ξ ∈ wordCyl ω` and hence in `[0, 1]` for `ξ ∈ [0, 1]`. -/
theorem prefixMap_mem_Icc {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    prefixMap ω ξ ∈ Set.Icc (0 : ℝ) 1 := by
  have ha : ∀ j, 1 ≤ j → j ≤ ω.length → 1 ≤ wordToSeq ω j :=
    fun _ hj _ ↦ wordToSeq_one_le hω hj
  refine closedCylinder_subset_Icc_zero_one ha ?_
  rw [← wordCyl_def, ← prefixMap_image_Icc hω]
  exact Set.mem_image_of_mem _ hξ

/-- Exact difference identity for `prefixMap ω` on `[0, ∞)`. -/
theorem prefixMap_sub {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) {ξ₁ ξ₂ : ℝ}
    (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) :
    prefixMap ω ξ₁ - prefixMap ω ξ₂ =
      (-1 : ℝ) ^ ω.length * (ξ₁ - ξ₂) /
        (((cfDenSeq (wordToSeq ω) ω.length : ℝ) + ξ₁ * (cfDenPrev (wordToSeq ω) ω.length : ℝ)) *
          ((cfDenSeq (wordToSeq ω) ω.length : ℝ) +
            ξ₂ * (cfDenPrev (wordToSeq ω) ω.length : ℝ))) := by
  have ha : ∀ j, 1 ≤ j → j ≤ ω.length → 1 ≤ wordToSeq ω j :=
    fun _ hj _ ↦ wordToSeq_one_le hω hj
  exact cylinderParamEval_sub ha hξ₂ hξ₁

/-- For `ξ ∈ [0, 1)` irrational, `prefixMap ω ξ` is irrational and recovers `ω` as its first
`ω.length` partial quotients, followed by those of `ξ`. -/
theorem prefixMap_irrational_and_digits {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ico (0 : ℝ) 1) (hirr : Irrational ξ) :
    prefixMap ω ξ ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational (prefixMap ω ξ) ∧
      (∀ (i : ℕ) (hi : i < ω.length), cfDigit (prefixMap ω ξ) (i + 1) = ω[i]) ∧
      (∀ n, 1 ≤ n → cfDigit (prefixMap ω ξ) (ω.length + n) = cfDigit ξ n) := by
  let b : ℕ → ℕ := fun k ↦
    if k = 0 then 0 else if hk : k - 1 < ω.length then ω[k - 1] else cfDigit ξ (k - ω.length)
  have hb_pos : ∀ i, 1 ≤ i → 1 ≤ b i := fun i hi ↦ by
    have hi0 : i ≠ 0 := by omega
    by_cases hlt : i - 1 < ω.length
    · simp only [b, hi0, ↓reduceIte, hlt, ↓reduceDIte]
      exact hω ω[i - 1] (List.getElem_mem hlt)
    · simp only [b, hi0, ↓reduceIte, hlt, ↓reduceDIte]
      exact (irrational_iff_forall_one_le_cfDigit hξ).mp hirr (i - ω.length) (by omega)
  have hξ_dig : ∀ i, 1 ≤ i → 1 ≤ cfDigit ξ i :=
    (irrational_iff_forall_one_le_cfDigit hξ).mp hirr
  have hξ_eval : ξ = infEvalInt 0 (cfDigit ξ) := eq_infEvalInt_of_one_le_cfDigit hξ hξ_dig
  have hfin_congr : finEvalInt 0 (fun i ↦ b (ω.length + i)) = finEvalInt 0 (cfDigit ξ) := by
    ext k
    rw [finEvalInt_def, finEvalInt_def]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    have hne : ω.length + (i + 1) ≠ 0 := by omega
    have hnot : ¬ (ω.length + (i + 1) - 1 < ω.length) := by omega
    dsimp only [b]
    rw [ite_eq_right hne, dite_eq_right hnot, show ω.length + (i + 1) - ω.length = i + 1 by omega]
  have hinf_congr : infEvalInt 0 (fun i ↦ b (ω.length + i)) = infEvalInt 0 (cfDigit ξ) := by
    rw [infEvalInt_def, infEvalInt_def, hfin_congr]
  have hmap_pre :
      ((List.range ω.length).map fun i ↦ (wordToSeq ω (i + 1) : ℝ)) =
        ((List.range ω.length).map fun i ↦ (b (i + 1) : ℝ)) := by
    apply List.map_congr_left
    intro i hi
    have hil : i < ω.length := List.mem_range.mp hi
    rw [wordToSeq_getElem ω hil]
    simp [b, hil]
  have ha : ∀ j, 1 ≤ j → j ≤ ω.length → 1 ≤ wordToSeq ω j :=
    fun _ hj _ ↦ wordToSeq_one_le hω hj
  have hfold : prefixMap ω ξ = infEvalInt 0 b := by
    rw [prefixMap_def, cylinderParamEval_eq_foldr ha hξ.1, hmap_pre, hξ_eval,
      ← hinf_congr, ← infEvalInt_zero_eq_foldr hb_pos ω.length]
  rw [hfold]
  refine ⟨⟨(infEvalInt_zero_pos hb_pos).le, infEvalInt_zero_lt_one hb_pos⟩,
    irrational_infEvalInt 0 hb_pos, fun i hi ↦ ?_, fun n hn ↦ ?_⟩
  · rw [cfDigit_infEvalInt_zero hb_pos (by omega)]
    dsimp only [b]
    rw [ite_eq_right (by omega), dite_eq_left (by omega)]
    simp
  · rw [cfDigit_infEvalInt_zero hb_pos (by omega)]
    dsimp only [b]
    rw [ite_eq_right (by omega), dite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Set $\mathcal{F}_B$ of irrational numbers in $[0, 1)$ with partial quotients in `{1, …, B}`. -/
def boundedSet (B : ℕ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | Irrational x ∧ ∀ n, 1 ≤ n → cfDigit x n ∈ Set.Icc 1 B}

/-- Definitional equation for `boundedSet`. -/
theorem boundedSet_def (B : ℕ) :
    boundedSet B =
      {x ∈ Set.Ico (0 : ℝ) 1 | Irrational x ∧ ∀ n, 1 ≤ n → cfDigit x n ∈ Set.Icc 1 B} := by
  rfl

/-- Membership characterization for `boundedSet`. -/
@[simp, grind =]
theorem mem_boundedSet_iff {B : ℕ} {x : ℝ} :
    x ∈ boundedSet B ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational x ∧ ∀ n, 1 ≤ n → 1 ≤ cfDigit x n ∧ cfDigit x n ≤ B := by
  rfl

/-- `boundedSet B` is monotone in `B`. -/
theorem boundedSet_mono {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) : boundedSet B₁ ⊆ boundedSet B₂ := by
  rintro x ⟨hx, hirr, hb⟩
  exact ⟨hx, hirr, fun n hn ↦ ⟨(hb n hn).1, (hb n hn).2.trans h⟩⟩

/-- `prefixMap ν` preserves `boundedSet B` whenever all entries of `ν` lie in `{1, …, B}`. -/
theorem prefixMap_mem_boundedSet {B : ℕ} {ν : List ℕ}
    (hν : ∀ d ∈ ν, 1 ≤ d ∧ d ≤ B) {ξ : ℝ} (hξ : ξ ∈ boundedSet B) :
    prefixMap ν ξ ∈ boundedSet B := by
  rcases hξ with ⟨hξ01, hirr, hdig⟩
  obtain ⟨hx01, hirr_x, hpre, hsh⟩ :=
    prefixMap_irrational_and_digits (fun d hd ↦ (hν d hd).1) hξ01 hirr
  refine ⟨hx01, hirr_x, fun n hn ↦ ?_⟩
  by_cases hle : n ≤ ν.length
  · have hlt : n - 1 < ν.length := by omega
    have h_eq := hpre (n - 1) hlt
    rw [show n - 1 + 1 = n by omega] at h_eq
    rw [h_eq]
    exact hν ν[n - 1] (List.getElem_mem hlt)
  · obtain ⟨m, hm⟩ : ∃ m, n = ν.length + m := ⟨n - ν.length, by omega⟩
    rw [hm, hsh m (by omega)]
    exact hdig m (by omega)

end WordsAndCylinders

end Papers.arxiv_2606_00505
