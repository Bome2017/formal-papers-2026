module

/- Source paper attribution (adapted work):
   Creator: Nikola Veselinov.
   Title: "Extremal densities for forbidden configurations in S-smooth numbers",
   arXiv:2604.15515 (v1, https://arxiv.org/abs/2604.15515v1).
   Copyright © 2026 Nikola Veselinov.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original author is implied. -/

public import PaperLib.NumberTheory.SmoothNumbers.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.Nat.Nth

/-!
# $S$-Smooth Numbers, Weighted Lattice Simplices, and Forbidden Configurations

This module formalizes the foundational objects, exponent-coordinate bijection, and lattice-point
counting asymptotics for $S$-smooth numbers and weighted lattice simplices from Sections 1–2 of
Nikola Veselinov, *"Extremal densities for forbidden configurations in $S$-smooth numbers"*
(`arXiv:2604.15515v1`):
* the counting function `smoothCount S X` ($\Psi_S(X) = |M(S) \cap [1, X]|$) and the 1-indexed
  increasing enumeration `smoothSeq S k` ($d^{(S)}_1 < d^{(S)}_2 < \cdots$) of positive $S$-smooth
  numbers;
* the weighted lattice simplex `weightedSimplex S u`
  ($\Sigma_S(u) = \{a \in \mathbb{N}^S : \sum_{p \in S} a(p) \log p \le u\}$) and
  its volume constant `simplexConst S` ($\kappa_S = (|S|! \prod_{p \in S} \log p)^{-1}$);
* the forbidden-configuration predicate `IsConfigFree S A` avoiding $\{n\} \cup \{p n : p \in S\}$,
  the unit-corner-free predicate `IsCornerFree S A` avoiding
  $\{a\} \cup \{a + e_p : p \in S\}$, and the extremal counting functions `extremalSmoothReal S X`
  ($F_S(X)$), `extremalSmoothSeq S k` ($f_S(k)$), and `extremalSimplex S u` ($g_S(u)$);
* the canonical exponent bijection `weightedSimplexEquivFactoredNumbersIcc` identifying
  $\Sigma_S(u)$ with $M(S) \cap [1, e^u]$, yielding $\Psi_S(e^u) = |\Sigma_S(u)|$,
  $F_S(e^u) = g_S(u)$, and $F_S(d^{(S)}_k) = f_S(k)$;
* the asymptotic lattice-point count $|\Sigma_S(u)| = \kappa_S u^{|S|} + O_S(u^{|S|-1})$ and the
  smooth-number asymptotic formula $\Psi_S(X) = \kappa_S (\log X)^{|S|} + O_S((\log X)^{|S|-1})$.

## Main declarations

- `smoothCount`, `smoothCount_def`, `smoothCount_eq_card_factoredNumbersIcc`,
  `smoothCount_of_lt_one`, `monotone_smoothCount`: counting function $\Psi_S(X)$ of $S$-smooth
  integers in $[1, X]$
- `smoothSeq`, `smoothSeq_def`, `infinite_factoredNumbers`, `smoothSeq_zero`, `smoothSeq_one`,
  `smoothSeq_mem_factoredNumbers`, `smoothSeq_pos`, `strictMonoOn_smoothSeq`,
  `smoothSeq_le_iff_le_smoothCount`, `smoothSeq_le_real_iff_le_smoothCount`,
  `smoothCount_smoothSeq`, `smoothCount_eq_of_mem_Ico`,
  `factoredNumbersIcc_smoothSeq_eq_image`: increasing enumeration $d^{(S)}_k$ of positive
  $S$-smooth integers
- `weightedSimplex`, `weightedSimplex_def`, `mem_weightedSimplex`, `weightedSimplex_of_lt_zero`,
  `weightedSimplex_empty_card`, `monotone_weightedSimplex`, `simplexConst`, `simplexConst_def`,
  `simplexConst_pos`, `simplexConst_empty`, `simplexConst_insert`: weighted lattice simplex
  $\Sigma_S(u)$ and volume constant $\kappa_S$
- `IsConfigFree`, `IsCornerFree`, `extremalSmoothReal`, `extremalSmoothSeq`, `extremalSimplex`:
  configuration-free and corner-free predicates and extremal functions $F_S(X)$, $f_S(k)$,
  $g_S(u)$
- `weightedSimplexEquivFactoredNumbersIcc`, `smoothCount_exp`, `extremalSmoothReal_exp`,
  `extremalSmoothReal_smoothSeq`: exponent bijection and extremal equivalences
- `weightedSimplex_card_isBigO`, `weightedSimplex_card_isTheta`, `smoothCount_isBigO`:
  asymptotic counting formulas for $|\Sigma_S(u)|$ and $\Psi_S(X)$

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.15515v1`, Sections 1–2):
- Section 1 (`\label{thm:intro-smooth}`, smooth counting formula): `smoothCount`, `smoothSeq`,
  `extremalSmoothReal`, `extremalSmoothSeq`, `smoothCount_isBigO`
- Section 2: `weightedSimplex`, `simplexConst`,
  `weightedSimplexEquivFactoredNumbersIcc`, `smoothCount_exp`, `weightedSimplex_card_isBigO`,
  `weightedSimplex_card_isTheta`, `IsCornerFree`, `extremalSimplex`, `extremalSmoothReal_exp`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15515

/-! ### Counting Function and Increasing Enumeration of $S$-Smooth Numbers -/

section SmoothCounting

/-- The counting function $\Psi_S(X) = |M(S) \cap [1, X]|$ of positive $S$-smooth integers not
exceeding `X`. -/
noncomputable def smoothCount (S : Finset ℕ) (X : ℝ) : ℕ :=
  if 1 ≤ X then (Nat.factoredNumbersIcc S ⌊X⌋₊).card else 0

/-- Explicit definition of `smoothCount`. -/
theorem smoothCount_def (S : Finset ℕ) (X : ℝ) :
    smoothCount S X = if 1 ≤ X then (Nat.factoredNumbersIcc S ⌊X⌋₊).card else 0 := by
  rfl

/-- For `X < 1`, there are no positive $S$-smooth integers in `[1, X]`. -/
@[simp, grind =]
theorem smoothCount_of_lt_one (S : Finset ℕ) {X : ℝ} (hX : X < 1) :
    smoothCount S X = 0 := by
  exact ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (not_le.mpr hX)

/-- For all `0 ≤ X`, `smoothCount S X` equals the cardinality of `Nat.factoredNumbersIcc S ⌊X⌋₊`. -/
@[simp, grind =]
theorem smoothCount_eq_card_factoredNumbersIcc (S : Finset ℕ) {X : ℝ} (hX : 0 ≤ X) :
    smoothCount S X = (Nat.factoredNumbersIcc S ⌊X⌋₊).card := by
  have h1 : 1 ≤ X ↔ 1 ≤ ⌊X⌋₊ := by
    simp [Nat.le_floor_iff hX]
  rw [smoothCount_def]
  split_ifs with hX1
  · rfl
  · have hfl_not : ¬ 1 ≤ ⌊X⌋₊ := fun h ↦ hX1 (h1.mpr h)
    have hfl0 : ⌊X⌋₊ = 0 := by omega
    rw [hfl0, Nat.factoredNumbersIcc_def]
    simp

/-- `smoothCount S` is monotone in the upper bound `X`. -/
theorem monotone_smoothCount (S : Finset ℕ) : Monotone (smoothCount S) := by
  intro X Y hXY
  rw [smoothCount_def, smoothCount_def]
  split_ifs with hX hY hY
  · exact Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hXY)))
  · exact absurd (hX.trans hXY) hY
  · exact Nat.zero_le _
  · exact le_rfl

/-- Every nonempty finite set `S` of primes generates an infinite set `Nat.factoredNumbers S` of
$S$-smooth positive integers. -/
theorem infinite_factoredNumbers {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty) :
    (Nat.factoredNumbers S).Infinite := by
  obtain ⟨p, hpS⟩ := hS_ne
  have hp : p.Prime := hS p hpS
  have hinj : Function.Injective (fun n : ℕ ↦ p ^ n) := Nat.pow_right_injective hp.two_le
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  refine ⟨pow_ne_zero n hp.ne_zero, fun q hq ↦ ?_⟩
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ p := hq_prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq)
  have hpq : p = q := (hp.dvd_iff_eq hq_prime.ne_one).mp hq_dvd
  exact hpq ▸ hpS

/-- The 1-indexed increasing enumeration $d^{(S)}_1 < d^{(S)}_2 < \cdots$ of positive $S$-smooth
numbers, with $d^{(S)}_0 = 0$ by convention. -/
noncomputable def smoothSeq (S : Finset ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.nth (· ∈ Nat.factoredNumbers S) (k - 1)

/-- Explicit definition of `smoothSeq`. -/
theorem smoothSeq_def (S : Finset ℕ) (k : ℕ) :
    smoothSeq S k = if k = 0 then 0 else Nat.nth (· ∈ Nat.factoredNumbers S) (k - 1) := by
  rfl

/-- At index `0`, `smoothSeq S 0` is `0`. -/
@[simp, grind =]
theorem smoothSeq_zero (S : Finset ℕ) : smoothSeq S 0 = 0 := by
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- The first positive $S$-smooth number $d^{(S)}_1$ is `1`. -/
theorem smoothSeq_one (S : Finset ℕ) :
    smoothSeq S 1 = 1 := by
  rw [smoothSeq_def, ite_eq_right_iff.mpr (by omega), Nat.nth_zero]
  have h1 : (1 : ℕ) ∈ Nat.factoredNumbers S := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
    exact ⟨one_ne_zero, by simp⟩
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨1, h1⟩ fun m hm ↦ ?_)
  change m ∈ Nat.factoredNumbers S at hm
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset] at hm
  exact Nat.one_le_iff_ne_zero.mpr hm.1

/-- For `1 ≤ k`, `smoothSeq S k` belongs to `Nat.factoredNumbers S`. -/
theorem smoothSeq_mem_factoredNumbers {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) : smoothSeq S k ∈ Nat.factoredNumbers S := by
  rw [smoothSeq_def, ite_eq_right_iff.mpr (by omega)]
  exact Nat.nth_mem_of_infinite (infinite_factoredNumbers hS hS_ne) (k - 1)

/-- For `1 ≤ k`, `smoothSeq S k` is strictly positive. -/
theorem smoothSeq_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) : 0 < smoothSeq S k := by
  have hm := smoothSeq_mem_factoredNumbers hS hS_ne hk
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset] at hm
  exact Nat.pos_of_ne_zero hm.1

/-- `smoothSeq S` is strictly increasing on `{k | 1 ≤ k}`. -/
theorem strictMonoOn_smoothSeq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty) :
    StrictMonoOn (smoothSeq S) {k | 1 ≤ k} := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  rw [smoothSeq_def, ite_eq_right_iff.mpr (by omega), smoothSeq_def,
    ite_eq_right_iff.mpr (by omega)]
  exact Nat.nth_strictMono (infinite_factoredNumbers hS hS_ne) (by omega)

private lemma card_factoredNumbersIcc_eq_count (S : Finset ℕ) (H : ℕ) :
    (Nat.factoredNumbersIcc S H).card = Nat.count (· ∈ Nat.factoredNumbers S) (H + 1) := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext e
  simp only [Nat.mem_factoredNumbersIcc, Finset.mem_filter, Finset.mem_range,
    Nat.mem_factoredNumbers_iff_primeFactors_subset]
  exact ⟨fun ⟨⟨he1, heH⟩, hsub⟩ ↦ ⟨by omega, ⟨by omega, hsub⟩⟩,
    fun ⟨heH, ⟨he0, hsub⟩⟩ ↦ ⟨⟨by omega, by omega⟩, hsub⟩⟩

/-- For `1 ≤ k` and `1 ≤ X`, $d^{(S)}_k \le \lfloor X \rfloor$ if and only if
$k \le \Psi_S(X)$. -/
theorem smoothSeq_le_iff_le_smoothCount {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 1 ≤ X) :
    smoothSeq S k ≤ ⌊X⌋₊ ↔ k ≤ smoothCount S X := by
  have hinf : (Set.ofPred fun m ↦ m ∈ Nat.factoredNumbers S).Infinite :=
    infinite_factoredNumbers hS hS_ne
  have hnth := Nat.lt_nth_iff_count_lt hinf (a := k - 1) (b := ⌊X⌋₊ + 1)
  rw [smoothSeq_def, ite_eq_right_iff.mpr (by omega), smoothCount_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hX h), card_factoredNumbersIcc_eq_count,
    ← Nat.lt_succ_iff, ← hnth]
  omega

/-- For `1 ≤ k` and `1 ≤ X`, $d^{(S)}_k \le X$ if and only if $k \le \Psi_S(X)$. -/
theorem smoothSeq_le_real_iff_le_smoothCount {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 1 ≤ X) :
    (smoothSeq S k : ℝ) ≤ X ↔ k ≤ smoothCount S X := by
  rw [← Nat.le_floor_iff (zero_le_one.trans hX), smoothSeq_le_iff_le_smoothCount hS hS_ne hk hX]

/-- Evaluating $\Psi_S$ at the $k$-th positive $S$-smooth number gives $k$:
$\Psi_S(d^{(S)}_k) = k$ for all `1 ≤ k`. -/
theorem smoothCount_smoothSeq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) : smoothCount S (smoothSeq S k) = k := by
  have hpos : 1 ≤ (smoothSeq S k : ℝ) := by
    exact_mod_cast smoothSeq_pos hS hS_ne hk
  refine le_antisymm ?_ ((smoothSeq_le_real_iff_le_smoothCount hS hS_ne hk hpos).mp le_rfl)
  by_contra hgt
  have hk1 : k + 1 ≤ smoothCount S (smoothSeq S k) := by omega
  have hle := (smoothSeq_le_real_iff_le_smoothCount hS hS_ne (by omega : 1 ≤ k + 1) hpos).mpr hk1
  have hlt : (smoothSeq S k : ℝ) < (smoothSeq S (k + 1) : ℝ) := by
    exact_mod_cast strictMonoOn_smoothSeq hS hS_ne hk (by omega : 1 ≤ k + 1) (by omega)
  linarith

/-- For $d^{(S)}_k \le X < d^{(S)}_{k+1}$ with `1 ≤ k`, $\Psi_S(X) = k$. -/
theorem smoothCount_eq_of_mem_Ico {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hlo : (smoothSeq S k : ℝ) ≤ X)
    (hhi : X < (smoothSeq S (k + 1) : ℝ)) : smoothCount S X = k := by
  have hpos : 1 ≤ (smoothSeq S k : ℝ) := by
    exact_mod_cast smoothSeq_pos hS hS_ne hk
  have hX : 1 ≤ X := hpos.trans hlo
  refine le_antisymm ?_ ((smoothSeq_le_real_iff_le_smoothCount hS hS_ne hk hX).mp hlo)
  by_contra hgt
  have hk1 : k + 1 ≤ smoothCount S X := by omega
  have hle := (smoothSeq_le_real_iff_le_smoothCount hS hS_ne (by omega : 1 ≤ k + 1) hX).mpr hk1
  linarith

/-- The set of positive $S$-smooth integers up to $d^{(S)}_k$ is the image of `{1, ..., k}`
under `smoothSeq S`. -/
theorem factoredNumbersIcc_smoothSeq_eq_image {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (k : ℕ) :
    Nat.factoredNumbersIcc S (smoothSeq S k) = (Finset.Icc 1 k).image (smoothSeq S) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Nat.factoredNumbersIcc_def]
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hsub : (Finset.Icc 1 k).image (smoothSeq S) ⊆ Nat.factoredNumbersIcc S (smoothSeq S k) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    rw [Nat.mem_factoredNumbersIcc_iff_mem_factoredNumbers]
    refine ⟨smoothSeq_mem_factoredNumbers hS hS_ne hj.1, ?_⟩
    exact (strictMonoOn_smoothSeq hS hS_ne).monotoneOn hj.1 hk hj.2
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_image_of_injOn ((strictMonoOn_smoothSeq hS hS_ne).injOn.mono fun j hj ↦
    (Finset.mem_Icc.mp hj).1), Nat.card_Icc, Nat.add_sub_cancel]
  have hpos : 1 ≤ (smoothSeq S k : ℝ) := by
    exact_mod_cast smoothSeq_pos hS hS_ne hk
  have hsc := smoothCount_smoothSeq hS hS_ne hk
  rw [smoothCount_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), Nat.floor_natCast] at hsc
  omega

end SmoothCounting

/-! ### Weighted Lattice Simplices and Volume Constants -/

section WeightedSimplex

/-- The weighted lattice simplex
$\Sigma_S(u) = \{a \in \mathbb{N}^S : \sum_{p \in S} a(p) \log p \le u\}$
of exponent vectors whose weighted logarithmic sum is at most `u`. -/
noncomputable def weightedSimplex (S : Finset ℕ) (u : ℝ) : Finset (S → ℕ) :=
  if 0 ≤ u ∧ ∀ p ∈ S, 2 ≤ p then
    (Fintype.piFinset fun p : S ↦ Finset.Iic ⌊u / Real.log (p : ℝ)⌋₊).filter fun a ↦
      ∑ p : S, (a p : ℝ) * Real.log (p : ℝ) ≤ u
  else ∅

/-- Explicit definition of `weightedSimplex`. -/
theorem weightedSimplex_def (S : Finset ℕ) (u : ℝ) :
    weightedSimplex S u =
      if 0 ≤ u ∧ ∀ p ∈ S, 2 ≤ p then
        (Fintype.piFinset fun p : S ↦ Finset.Iic ⌊u / Real.log (p : ℝ)⌋₊).filter fun a ↦
          ∑ p : S, (a p : ℝ) * Real.log (p : ℝ) ≤ u
      else ∅ := by
  rfl

/-- For `u < 0`, the weighted lattice simplex `weightedSimplex S u` is empty. -/
@[simp, grind =]
theorem weightedSimplex_of_lt_zero (S : Finset ℕ) {u : ℝ} (hu : u < 0) :
    weightedSimplex S u = ∅ := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hu)

/-- Membership characterization for `weightedSimplex S u` when `S` consists of primes and
`0 ≤ u`. -/
@[simp, grind =]
theorem mem_weightedSimplex {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {u : ℝ} (hu : 0 ≤ u)
    {a : S → ℕ} :
    a ∈ weightedSimplex S u ↔ ∑ p : S, (a p : ℝ) * Real.log (p : ℝ) ≤ u := by
  have h2 : ∀ p ∈ S, 2 ≤ p := fun p hp ↦ (hS p hp).two_le
  rw [weightedSimplex_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hu, h2⟩ h), Finset.mem_filter,
    Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun ha ↦ ⟨fun p ↦ ?_, ha⟩⟩
  rw [Finset.mem_Iic]
  have hp_gt : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (hS p.1 p.2).one_lt
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  have hterm_le : (a p : ℝ) * Real.log (p : ℝ) ≤ ∑ q : S, (a q : ℝ) * Real.log (q : ℝ) :=
    Finset.single_le_sum (f := fun q : S ↦ (a q : ℝ) * Real.log (q : ℝ)) (fun q _ ↦ by
      have hq_gt : (1 : ℝ) < (q : ℝ) := by
        exact_mod_cast (hS q.1 q.2).one_lt
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hq_gt).le) (Finset.mem_univ p)
  exact Nat.le_floor ((le_div_iff₀ hlog_pos).mpr (hterm_le.trans ha))

/-- For `0 ≤ u`, `weightedSimplex ∅ u` has cardinality `1`. -/
theorem weightedSimplex_empty_card {u : ℝ} (hu : 0 ≤ u) :
    (weightedSimplex ∅ u).card = 1 := by
  have hempty : ∀ p ∈ (∅ : Finset ℕ), p.Prime := by simp
  have huniv : weightedSimplex ∅ u = Finset.univ := by
    ext a
    simp only [mem_weightedSimplex hempty hu, Finset.mem_univ, iff_true]
    exact hu
  rw [huniv, Finset.card_univ, Fintype.card_unique]

/-- `weightedSimplex S` is monotone in `u`. -/
theorem monotone_weightedSimplex (S : Finset ℕ) {u v : ℝ} (huv : u ≤ v) :
    weightedSimplex S u ⊆ weightedSimplex S v := by
  by_cases hu : 0 ≤ u ∧ ∀ p ∈ S, 2 ≤ p
  · have hv : 0 ≤ v ∧ ∀ p ∈ S, 2 ≤ p := ⟨hu.1.trans huv, hu.2⟩
    intro a ha
    rw [weightedSimplex_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu h), Finset.mem_filter,
      Fintype.mem_piFinset] at ha
    rw [weightedSimplex_def, ite_eq_left_iff.mpr (fun h ↦ absurd hv h), Finset.mem_filter,
      Fintype.mem_piFinset]
    refine ⟨fun p ↦ ?_, ha.2.trans huv⟩
    have hp_gt : (1 : ℝ) < (p : ℝ) := by
      have := hu.2 p.1 p.2
      exact_mod_cast (by omega : 1 < (p : ℕ))
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
    exact Finset.mem_Iic.mpr ((Finset.mem_Iic.mp (ha.1 p)).trans
      (Nat.floor_mono (div_le_div_of_nonneg_right huv hlog_pos.le)))
  · rw [weightedSimplex_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
    exact Finset.empty_subset _

/-- The leading asymptotic volume constant
$\kappa_S = \left(|S|! \prod_{p \in S} \log p\right)^{-1}$ of the weighted simplex $\Sigma_S(u)$. -/
noncomputable def simplexConst (S : Finset ℕ) : ℝ :=
  ((S.card.factorial : ℝ) * ∏ p ∈ S, Real.log (p : ℝ))⁻¹

/-- Explicit definition of `simplexConst`. -/
theorem simplexConst_def (S : Finset ℕ) :
    simplexConst S = ((S.card.factorial : ℝ) * ∏ p ∈ S, Real.log (p : ℝ))⁻¹ := by
  rfl

/-- For any finite set `S` of primes, `simplexConst S` is strictly positive. -/
theorem simplexConst_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < simplexConst S := by
  rw [simplexConst_def, inv_pos]
  refine mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Finset.prod_pos fun p hp ↦ ?_)
  have hp_gt : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (hS p hp).one_lt
  exact Real.log_pos hp_gt

/-- On the empty set, `simplexConst ∅ = 1`. -/
@[simp]
theorem simplexConst_empty : simplexConst ∅ = 1 := by
  simp [simplexConst_def]

/-- Recurrence for `simplexConst` under inserting a new element `p ∉ S`. -/
theorem simplexConst_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) :
    simplexConst (insert p S) =
      simplexConst S / (((S.card + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
  rw [simplexConst_def, simplexConst_def, Finset.card_insert_of_notMem hp, Nat.factorial_succ,
    Finset.prod_insert hp, Nat.cast_mul, div_eq_mul_inv, mul_inv, mul_inv]
  ring

end WeightedSimplex

/-! ### Configuration-Free Sets, Corner-Free Sets, and Extremal Functions -/

section Extremal

/-- A finite set `A : Finset ℕ` is `S`-*configuration-free* (`IsConfigFree S A`) if it contains
no multiplicative homothetic copy $\{n\} \cup \{p n : p \in S\}$ with $n > 0$. -/
def IsConfigFree (S : Finset ℕ) (A : Finset ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ∈ A → ¬ ∀ p ∈ S, p * n ∈ A

/-- Explicit definition of `IsConfigFree`. -/
theorem isConfigFree_def (S : Finset ℕ) (A : Finset ℕ) :
    IsConfigFree S A = ∀ n : ℕ, 0 < n → n ∈ A → ¬ ∀ p ∈ S, p * n ∈ A := by
  rfl

/-- Equivalence characterization of `IsConfigFree`. -/
@[simp, grind =]
theorem isConfigFree_iff {S : Finset ℕ} {A : Finset ℕ} :
    IsConfigFree S A ↔ ∀ n : ℕ, 0 < n → n ∈ A → ¬ ∀ p ∈ S, p * n ∈ A := by
  rfl

/-- Any subset of an `S`-configuration-free set is `S`-configuration-free. -/
theorem IsConfigFree.subset {S : Finset ℕ} {A B : Finset ℕ} (hB : IsConfigFree S B)
    (hAB : A ⊆ B) : IsConfigFree S A := by
  rw [isConfigFree_iff] at hB ⊢
  exact fun n hn0 hnA hpn ↦ hB n hn0 (hAB hnA) fun p hp ↦ hAB (hpn p hp)

/-- The empty set is `S`-configuration-free. -/
theorem isConfigFree_empty (S : Finset ℕ) : IsConfigFree S ∅ := by
  intro _ _ hn
  simp at hn

instance instDecidableIsConfigFree (S A : Finset ℕ) : Decidable (IsConfigFree S A) :=
  decidable_of_iff (∀ n ∈ A, 0 < n → ¬ ∀ p ∈ S, p * n ∈ A)
    (by rw [isConfigFree_iff]; exact ⟨fun h n hn0 hnA ↦ h n hnA hn0, fun h n hnA hn0 ↦ h n hn0 hnA⟩)

/-- A finite set `A : Finset (S → ℕ)` is *unit-corner-free* (`IsCornerFree S A`) if it contains no
unit corner $\{a\} \cup \{a + e_p : p \in S\}$. -/
def IsCornerFree (S : Finset ℕ) (A : Finset (S → ℕ)) : Prop :=
  ∀ a : S → ℕ, ¬ (a ∈ A ∧ ∀ p : S, a + Pi.single p 1 ∈ A)

/-- Explicit definition of `IsCornerFree`. -/
theorem isCornerFree_def (S : Finset ℕ) (A : Finset (S → ℕ)) :
    IsCornerFree S A = ∀ a : S → ℕ, ¬ (a ∈ A ∧ ∀ p : S, a + Pi.single p 1 ∈ A) := by
  rfl

/-- Equivalence characterization of `IsCornerFree`. -/
@[simp, grind =]
theorem isCornerFree_iff {S : Finset ℕ} {A : Finset (S → ℕ)} :
    IsCornerFree S A ↔ ∀ a : S → ℕ, ¬ (a ∈ A ∧ ∀ p : S, a + Pi.single p 1 ∈ A) := by
  rfl

/-- Any subset of a unit-corner-free set is unit-corner-free. -/
theorem IsCornerFree.subset {S : Finset ℕ} {A B : Finset (S → ℕ)} (hB : IsCornerFree S B)
    (hAB : A ⊆ B) : IsCornerFree S A :=
  by rw [isCornerFree_iff] at hB ⊢; exact fun a ⟨ha, hpa⟩ ↦ hB a ⟨hAB ha, fun p ↦ hAB (hpa p)⟩

/-- The empty set of exponent vectors is unit-corner-free. -/
theorem isCornerFree_empty (S : Finset ℕ) : IsCornerFree S ∅ := by
  intro _ ⟨ha, _⟩
  simp at ha

instance instDecidableIsCornerFree (S : Finset ℕ) (A : Finset (S → ℕ)) :
    Decidable (IsCornerFree S A) :=
  decidable_of_iff (∀ a ∈ A, ¬ ∀ p : S, a + Pi.single p 1 ∈ A) (by
    rw [isCornerFree_iff]
    exact ⟨fun h a ⟨ha, hpa⟩ ↦ h a ha hpa, fun h a ha hpa ↦ h a ⟨ha, hpa⟩⟩)

/-- The extremal function $F_S(X)$: the maximum cardinality of an $S$-configuration-free subset
of $M(S) \cap [1, X]$. -/
noncomputable def extremalSmoothReal (S : Finset ℕ) (X : ℝ) : ℕ :=
  if 1 ≤ X then
    ((Nat.factoredNumbersIcc S ⌊X⌋₊).powerset.filter (IsConfigFree S)).sup Finset.card
  else 0

/-- Explicit definition of `extremalSmoothReal`. -/
theorem extremalSmoothReal_def (S : Finset ℕ) (X : ℝ) :
    extremalSmoothReal S X =
      if 1 ≤ X then
        ((Nat.factoredNumbersIcc S ⌊X⌋₊).powerset.filter (IsConfigFree S)).sup Finset.card
      else 0 := by
  rfl

/-- For `X < 1`, `extremalSmoothReal S X = 0`. -/
@[simp, grind =]
theorem extremalSmoothReal_of_lt_one (S : Finset ℕ) {X : ℝ} (hX : X < 1) :
    extremalSmoothReal S X = 0 := by
  exact ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (not_le.mpr hX)

/-- Any `S`-configuration-free subset of `Nat.factoredNumbersIcc S ⌊X⌋₊` has cardinality at most
`extremalSmoothReal S X`. -/
theorem le_extremalSmoothReal {S : Finset ℕ} {X : ℝ} {A : Finset ℕ}
    (hA_sub : A ⊆ Nat.factoredNumbersIcc S ⌊X⌋₊) (hA_free : IsConfigFree S A) :
    A.card ≤ extremalSmoothReal S X := by
  by_cases hX : 1 ≤ X
  · rw [extremalSmoothReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hX h)]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hA_free⟩)
  · have hfl : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr (not_le.mp hX)
    rw [hfl, Nat.factoredNumbersIcc_def] at hA_sub
    have hA0 : A = ∅ := Finset.subset_empty.mp (by simpa using hA_sub)
    simp [hA0]

/-- There exists an `S`-configuration-free subset of `Nat.factoredNumbersIcc S ⌊X⌋₊` achieving
cardinality `extremalSmoothReal S X`. -/
theorem exists_isConfigFree_card_eq_extremalSmoothReal (S : Finset ℕ) (X : ℝ) :
    ∃ A ⊆ Nat.factoredNumbersIcc S ⌊X⌋₊, IsConfigFree S A ∧ A.card = extremalSmoothReal S X := by
  by_cases hX : 1 ≤ X
  · have hne : ((Nat.factoredNumbersIcc S ⌊X⌋₊).powerset.filter (IsConfigFree S)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, isConfigFree_empty S⟩⟩
    obtain ⟨A, hA_mem, hA_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
    rw [Finset.mem_filter, Finset.mem_powerset] at hA_mem
    rw [extremalSmoothReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hX h)]
    exact ⟨A, hA_mem.1, hA_mem.2, hA_eq.symm⟩
  · refine ⟨∅, Finset.empty_subset _, isConfigFree_empty S, ?_⟩
    rw [extremalSmoothReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hX), Finset.card_empty]

/-- `extremalSmoothReal S X` is bounded above by `smoothCount S X`. -/
theorem extremalSmoothReal_le_smoothCount (S : Finset ℕ) (X : ℝ) :
    extremalSmoothReal S X ≤ smoothCount S X := by
  obtain ⟨A, hA_sub, _, hA_card⟩ := exists_isConfigFree_card_eq_extremalSmoothReal S X
  rw [← hA_card]
  by_cases hX : 1 ≤ X
  · rw [smoothCount_def, ite_eq_left_iff.mpr (fun h ↦ absurd hX h)]
    exact Finset.card_le_card hA_sub
  · have hfl : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr (not_le.mp hX)
    rw [hfl, Nat.factoredNumbersIcc_def] at hA_sub
    have hA0 : A = ∅ := Finset.subset_empty.mp (by simpa using hA_sub)
    simp [hA0]

/-- The extremal function $f_S(k)$: the maximum cardinality of an $S$-configuration-free subset
of $\{d^{(S)}_1, \dots, d^{(S)}_k\}$, with $f_S(0) = 0$. -/
noncomputable def extremalSmoothSeq (S : Finset ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0
  else
    (((Finset.Icc 1 k).image (smoothSeq S)).powerset.filter (IsConfigFree S)).sup Finset.card

/-- Explicit definition of `extremalSmoothSeq`. -/
theorem extremalSmoothSeq_def (S : Finset ℕ) (k : ℕ) :
    extremalSmoothSeq S k =
      if k = 0 then 0
      else
        (((Finset.Icc 1 k).image (smoothSeq S)).powerset.filter
          (IsConfigFree S)).sup Finset.card := by
  rfl

/-- At `k = 0`, `extremalSmoothSeq S 0 = 0`. -/
@[simp, grind =]
theorem extremalSmoothSeq_zero (S : Finset ℕ) : extremalSmoothSeq S 0 = 0 := by
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Any `S`-configuration-free subset of `(Finset.Icc 1 k).image (smoothSeq S)` has cardinality at
most `extremalSmoothSeq S k`. -/
theorem le_extremalSmoothSeq {S : Finset ℕ} {k : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ (Finset.Icc 1 k).image (smoothSeq S)) (hA_free : IsConfigFree S A) :
    A.card ≤ extremalSmoothSeq S k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.image_empty,
      Finset.subset_empty] at hA_sub
    simp [hA_sub]
  · rw [extremalSmoothSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hA_free⟩)

/-- There exists an `S`-configuration-free subset of `(Finset.Icc 1 k).image (smoothSeq S)`
achieving cardinality `extremalSmoothSeq S k`. -/
theorem exists_isConfigFree_card_eq_extremalSmoothSeq (S : Finset ℕ) (k : ℕ) :
    ∃ A ⊆ (Finset.Icc 1 k).image (smoothSeq S),
      IsConfigFree S A ∧ A.card = extremalSmoothSeq S k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨∅, Finset.empty_subset _, isConfigFree_empty S, rfl⟩
  · have hne : (((Finset.Icc 1 k).image (smoothSeq S)).powerset.filter (IsConfigFree S)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, isConfigFree_empty S⟩⟩
    obtain ⟨A, hA_mem, hA_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
    rw [Finset.mem_filter, Finset.mem_powerset] at hA_mem
    rw [extremalSmoothSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
    exact ⟨A, hA_mem.1, hA_mem.2, hA_eq.symm⟩

/-- `extremalSmoothSeq S k` is bounded above by `k`. -/
theorem extremalSmoothSeq_le (S : Finset ℕ) (k : ℕ) :
    extremalSmoothSeq S k ≤ k := by
  obtain ⟨A, hA_sub, _, hA_card⟩ := exists_isConfigFree_card_eq_extremalSmoothSeq S k
  rw [← hA_card]
  calc
    A.card ≤ ((Finset.Icc 1 k).image (smoothSeq S)).card := Finset.card_le_card hA_sub
    _ ≤ (Finset.Icc 1 k).card := Finset.card_image_le
    _ = k := by simp

/-- The extremal function $g_S(u)$: the maximum cardinality of a unit-corner-free subset of the
weighted lattice simplex $\Sigma_S(u)$. -/
noncomputable def extremalSimplex (S : Finset ℕ) (u : ℝ) : ℕ :=
  if 0 ≤ u then ((weightedSimplex S u).powerset.filter (IsCornerFree S)).sup Finset.card else 0

/-- Explicit definition of `extremalSimplex`. -/
theorem extremalSimplex_def (S : Finset ℕ) (u : ℝ) :
    extremalSimplex S u =
      if 0 ≤ u then ((weightedSimplex S u).powerset.filter (IsCornerFree S)).sup Finset.card
      else 0 := by
  rfl

/-- For `u < 0`, `extremalSimplex S u = 0`. -/
@[simp, grind =]
theorem extremalSimplex_of_lt_zero (S : Finset ℕ) {u : ℝ} (hu : u < 0) :
    extremalSimplex S u = 0 := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)

/-- For `0 ≤ u`, any unit-corner-free subset of `weightedSimplex S u` has cardinality at most
`extremalSimplex S u`. -/
theorem le_extremalSimplex {S : Finset ℕ} {u : ℝ} (hu : 0 ≤ u) {A : Finset (S → ℕ)}
    (hA_sub : A ⊆ weightedSimplex S u) (hA_free : IsCornerFree S A) :
    A.card ≤ extremalSimplex S u := by
  classical
  rw [extremalSimplex_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
  convert Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hA_free⟩)

/-- For `0 ≤ u`, there exists a unit-corner-free subset of `weightedSimplex S u` achieving
cardinality `extremalSimplex S u`. -/
theorem exists_isCornerFree_card_eq_extremalSimplex (S : Finset ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∃ A ⊆ weightedSimplex S u, IsCornerFree S A ∧ A.card = extremalSimplex S u := by
  classical
  have hne : ((weightedSimplex S u).powerset.filter (IsCornerFree S)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, isCornerFree_empty S⟩⟩
  obtain ⟨A, hA_mem, hA_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA_mem
  rw [extremalSimplex_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
  exact ⟨A, hA_mem.1, hA_mem.2, by convert hA_eq.symm⟩

/-- `extremalSimplex S u` is bounded above by `(weightedSimplex S u).card`. -/
theorem extremalSimplex_le_weightedSimplex_card (S : Finset ℕ) (u : ℝ) :
    extremalSimplex S u ≤ (weightedSimplex S u).card := by
  by_cases hu : 0 ≤ u
  · obtain ⟨A, hA_sub, _, hA_card⟩ := exists_isCornerFree_card_eq_extremalSimplex S hu
    rw [← hA_card]
    exact Finset.card_le_card hA_sub
  · rw [extremalSimplex_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
    exact Nat.zero_le _

/-! ### Exponent Bijection and Extremal Equivalences -/

private lemma finsupp_sum_apply_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (q : ℕ) :
    (∑ i ∈ s, f i) q = ∑ i ∈ s, f i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha => simp [Finset.sum_insert ha]

private lemma factorization_prod_prime_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (a : S → ℕ) (q : S) :
    (∏ p : S, (p : ℕ) ^ a p).factorization q = a q := by
  rw [Nat.factorization_prod fun (p : S) _ ↦ pow_ne_zero _ (hS p.1 p.2).ne_zero,
    finsupp_sum_apply_nat]
  simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single q]
  · rw [(hS q.1 q.2).factorization_self, mul_one]
  · intro p _ hpq
    have hpq' : (p : ℕ) ≠ (q : ℕ) := Subtype.coe_ne_coe.mpr hpq
    rw [(hS p.1 p.2).factorization, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hpq'), mul_zero]
  · intro hq_not
    exact absurd (Finset.mem_univ q) hq_not

/-- The canonical exponential bijection
$(a_p)_{p \in S} \mapsto \prod_{p \in S} p^{a_p}$
identifying the weighted lattice simplex $\Sigma_S(u)$ with $M(S) \cap [1, e^u]$. -/
noncomputable def weightedSimplexEquivFactoredNumbersIcc {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {u : ℝ} (hu : 0 ≤ u) :
    weightedSimplex S u ≃ Nat.factoredNumbersIcc S ⌊Real.exp u⌋₊ where
  toFun a :=
    ⟨∏ p : S, (p : ℕ) ^ a.1 p, by
      have ha := (mem_weightedSimplex hS hu).mp a.2
      rw [Nat.mem_factoredNumbersIcc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Finset.one_le_prod fun (p : S) _ ↦ Nat.one_le_pow _ _ (hS p.1 p.2).pos
      · rw [Nat.le_floor_iff (Real.exp_nonneg u)]
        have hpos : (0 : ℝ) < ((∏ p : S, (p : ℕ) ^ a.1 p : ℕ) : ℝ) := by
          exact_mod_cast Finset.prod_pos fun (p : S) _ ↦ pow_pos (hS p.1 p.2).pos _
        rw [← Real.log_le_iff_le_exp hpos, Nat.cast_prod,
          Real.log_prod fun (p : S) _ ↦
            Nat.cast_ne_zero.mpr (pow_ne_zero _ (hS p.1 p.2).ne_zero)]
        simpa [Nat.cast_pow, Real.log_pow] using ha
      · intro q hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd : q ∣ ∏ p : S, (p : ℕ) ^ a.1 p := Nat.dvd_of_mem_primeFactors hq
        have hdvd_ex : ∀ T : Finset S,
            q ∣ ∏ p ∈ T, (p : ℕ) ^ a.1 p → ∃ p ∈ T, q ∣ (p : ℕ) ^ a.1 p := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            intro h1
            simp only [Finset.prod_empty, Nat.dvd_one] at h1
            exact absurd h1 hq_prime.ne_one
          | @insert b T hb ih =>
            intro hmul
            rw [Finset.prod_insert hb] at hmul
            rcases hq_prime.dvd_mul.mp hmul with h1 | h2
            · exact ⟨b, Finset.mem_insert_self b T, h1⟩
            · obtain ⟨p, hpT, hqp⟩ := ih h2
              exact ⟨p, Finset.mem_insert_of_mem hpT, hqp⟩
        obtain ⟨p, _, hp_dvd⟩ := hdvd_ex Finset.univ hq_dvd
        have hp_prime : (p : ℕ).Prime := hS p.1 p.2
        have hpq : (p : ℕ) = q :=
          (hp_prime.dvd_iff_eq hq_prime.ne_one).mp (hq_prime.dvd_of_dvd_pow hp_dvd)
        exact hpq ▸ p.2⟩
  invFun m :=
    ⟨fun p : S ↦ m.1.factorization p, by
      rw [mem_weightedSimplex hS hu]
      have hm := Nat.mem_factoredNumbersIcc.mp m.2
      have hm0 : m.1 ≠ 0 := by omega
      have hsupp : m.1.factorization.support = m.1.primeFactors := Nat.support_factorization m.1
      have hprime_supp : ∀ p ∈ m.1.factorization.support, p.Prime := fun p hp ↦
        Nat.prime_of_mem_primeFactors (hsupp ▸ hp)
      have hprod_ne : (∏ p ∈ m.1.primeFactors, p ^ m.1.factorization p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp ↦
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hfac_eq : (∏ p ∈ m.1.primeFactors, p ^ m.1.factorization p).factorization =
          m.1.factorization := by
        rw [← hsupp]
        exact Nat.factorization_prod_pow_eq_self hprime_supp
      have hpf : (∏ p ∈ m.1.primeFactors, p ^ m.1.factorization p) = m.1 :=
        Nat.factorization_inj hprod_ne hm0 hfac_eq
      have hprod : (∏ p : S, (p : ℕ) ^ m.1.factorization p) = m.1 := by
        have h1 : (∏ p ∈ S, p ^ m.1.factorization p) = m.1 := by
          rw [← Finset.prod_subset hm.2]
          · exact hpf
          · intro p _ hp_not
            have hf0 : m.1.factorization p = 0 := by
              by_contra hne
              exact hp_not (hsupp ▸ Finsupp.mem_support_iff.mpr hne)
            simp [hf0]
        rwa [← Finset.prod_coe_sort S (fun p ↦ p ^ m.1.factorization p)] at h1
      have hm_pos : (0 : ℝ) < (m.1 : ℝ) := by
        exact_mod_cast hm.1.1
      have hm_le : (m.1 : ℝ) ≤ Real.exp u := (Nat.le_floor_iff (Real.exp_nonneg u)).mp hm.1.2
      have hlog : Real.log (m.1 : ℝ) ≤ u := (Real.log_le_iff_le_exp hm_pos).mpr hm_le
      have hcast : (m.1 : ℝ) = ((∏ p : S, (p : ℕ) ^ m.1.factorization p : ℕ) : ℝ) := by
        rw [hprod]
      rw [hcast, Nat.cast_prod,
        Real.log_prod fun (p : S) _ ↦
          Nat.cast_ne_zero.mpr (pow_ne_zero _ (hS p.1 p.2).ne_zero)] at hlog
      simpa [Nat.cast_pow, Real.log_pow] using hlog⟩
  left_inv a := by
    ext q
    exact factorization_prod_prime_pow hS a.1 q
  right_inv m := by
    ext
    have hm := Nat.mem_factoredNumbersIcc.mp m.2
    have hm0 : m.1 ≠ 0 := by omega
    have hsupp : m.1.factorization.support = m.1.primeFactors := Nat.support_factorization m.1
    have hprime_supp : ∀ p ∈ m.1.factorization.support, p.Prime := fun p hp ↦
      Nat.prime_of_mem_primeFactors (hsupp ▸ hp)
    have hprod_ne : (∏ p ∈ m.1.primeFactors, p ^ m.1.factorization p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hfac_eq : (∏ p ∈ m.1.primeFactors, p ^ m.1.factorization p).factorization =
        m.1.factorization := by
      rw [← hsupp]
      exact Nat.factorization_prod_pow_eq_self hprime_supp
    have hpf : (∏ p ∈ m.1.primeFactors, p ^ m.1.factorization p) = m.1 :=
      Nat.factorization_inj hprod_ne hm0 hfac_eq
    have h1 : (∏ p ∈ S, p ^ m.1.factorization p) = m.1 := by
      rw [← Finset.prod_subset hm.2]
      · exact hpf
      · intro p _ hp_not
        have hf0 : m.1.factorization p = 0 := by
          by_contra hne
          exact hp_not (hsupp ▸ Finsupp.mem_support_iff.mpr hne)
        simp [hf0]
    rwa [← Finset.prod_coe_sort S (fun p ↦ p ^ m.1.factorization p)] at h1

/-- The identity $\Psi_S(e^u) = |\Sigma_S(u)|$ for all `0 ≤ u`. -/
theorem smoothCount_exp {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {u : ℝ} (hu : 0 ≤ u) :
    smoothCount S (Real.exp u) = (weightedSimplex S u).card := by
  rw [smoothCount_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Real.one_le_exp hu) h),
    ← Fintype.card_coe (Nat.factoredNumbersIcc S ⌊Real.exp u⌋₊),
    Fintype.card_congr (weightedSimplexEquivFactoredNumbersIcc hS hu).symm, Fintype.card_coe]

private lemma prod_prime_pow_add_single {S : Finset ℕ} (a : S → ℕ) (p : S) :
    (∏ q : S, (q : ℕ) ^ (a q + Pi.single (M := fun _ ↦ ℕ) p 1 q)) =
      (p : ℕ) * ∏ q : S, (q : ℕ) ^ a q := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  simp only [Pi.single_eq_same, pow_succ', mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
  simp [Pi.single_eq_of_ne hqp]

private lemma prod_prime_pow_inj {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Function.Injective (fun a : S → ℕ ↦ ∏ p : S, (p : ℕ) ^ a p) := by
  intro a b hab
  ext q
  have hq : (∏ p : S, (p : ℕ) ^ a p).factorization q =
      (∏ p : S, (p : ℕ) ^ b p).factorization q :=
    congrArg (fun m : ℕ ↦ m.factorization q) hab
  rwa [factorization_prod_prime_pow hS, factorization_prod_prime_pow hS] at hq

private lemma isConfigFree_image_prod_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {A : Finset (S → ℕ)} :
    IsConfigFree S (A.image fun a ↦ ∏ p : S, (p : ℕ) ^ a p) ↔ IsCornerFree S A := by
  constructor
  · intro hfree a ⟨ha, hpa⟩
    have hm_pos : 0 < ∏ p : S, (p : ℕ) ^ a p :=
      Finset.prod_pos fun p _ ↦ pow_pos (hS p.1 p.2).pos _
    refine hfree _ hm_pos (Finset.mem_image_of_mem _ ha) fun p hp ↦ ?_
    have hstep := prod_prime_pow_add_single a ⟨p, hp⟩
    simp only [← Pi.add_apply] at hstep
    rw [← hstep]
    exact Finset.mem_image_of_mem _ (hpa ⟨p, hp⟩)
  · intro hfree n hn0 hn_mem hpn
    rcases Finset.mem_image.mp hn_mem with ⟨a, haA, rfl⟩
    refine hfree a ⟨haA, fun p ↦ ?_⟩
    obtain ⟨b, hbA, hb_eq⟩ := Finset.mem_image.mp (hpn p.1 p.2)
    have hstep := prod_prime_pow_add_single a p
    simp only [← Pi.add_apply] at hstep
    rw [← hstep] at hb_eq
    have hab : b = a + Pi.single p 1 := prod_prime_pow_inj hS hb_eq
    rwa [← hab]

/-- The extremal identity $F_S(e^u) = g_S(u)$ for all `0 ≤ u`. -/
theorem extremalSmoothReal_exp {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {u : ℝ} (hu : 0 ≤ u) :
    extremalSmoothReal S (Real.exp u) = extremalSimplex S u := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB_sub, hB_free, hB_card⟩ :=
      exists_isConfigFree_card_eq_extremalSmoothReal S (Real.exp u)
    let e := weightedSimplexEquivFactoredNumbersIcc hS hu
    let A : Finset (S → ℕ) :=
      B.attach.image fun m ↦ (e.symm ⟨m.1, hB_sub m.2⟩).1
    have hA_sub : A ⊆ weightedSimplex S u := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨m, _, rfl⟩
      exact (e.symm ⟨m.1, hB_sub m.2⟩).2
    have hA_img : (A.image fun a ↦ ∏ p : S, (p : ℕ) ^ a p) = B := by
      ext n
      simp only [A, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨m, hmB, rfl⟩, rfl⟩
        have hval : (e (e.symm ⟨m, hB_sub hmB⟩)).1 = m :=
          congrArg Subtype.val (e.right_inv ⟨m, hB_sub hmB⟩)
        change ∏ p : S, (p : ℕ) ^ (e.symm ⟨m, hB_sub hmB⟩).1 p = m at hval
        rw [hval]
        exact hmB
      · intro hnB
        refine ⟨(e.symm ⟨n, hB_sub hnB⟩).1, ⟨n, hnB, rfl⟩, ?_⟩
        exact congrArg Subtype.val (e.right_inv ⟨n, hB_sub hnB⟩)
    have hA_free : IsCornerFree S A :=
      (isConfigFree_image_prod_iff hS).mp (hA_img ▸ hB_free)
    have hA_card : A.card = B.card := by
      rw [← hA_img, Finset.card_image_of_injective _ (prod_prime_pow_inj hS)]
    rw [← hB_card, ← hA_card]
    exact le_extremalSimplex hu hA_sub hA_free
  · obtain ⟨A, hA_sub, hA_free, hA_card⟩ :=
      exists_isCornerFree_card_eq_extremalSimplex S hu
    let B : Finset ℕ := A.image fun a ↦ ∏ p : S, (p : ℕ) ^ a p
    have hB_sub : B ⊆ Nat.factoredNumbersIcc S ⌊Real.exp u⌋₊ := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨a, haA, rfl⟩
      exact (weightedSimplexEquivFactoredNumbersIcc hS hu ⟨a, hA_sub haA⟩).2
    have hB_free : IsConfigFree S B :=
      (isConfigFree_image_prod_iff hS).mpr hA_free
    have hB_card : B.card = A.card :=
      Finset.card_image_of_injective _ (prod_prime_pow_inj hS)
    rw [← hA_card, ← hB_card]
    exact le_extremalSmoothReal hB_sub hB_free

/-- Evaluating $F_S$ at the $k$-th positive $S$-smooth number recovers $f_S(k)$:
$F_S(d^{(S)}_k) = f_S(k)$ for all `1 ≤ k`. -/
theorem extremalSmoothReal_smoothSeq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    extremalSmoothReal S (smoothSeq S k) = extremalSmoothSeq S k := by
  have hpos : 1 ≤ (smoothSeq S k : ℝ) := by
    exact_mod_cast smoothSeq_pos hS hS_ne hk
  rw [extremalSmoothReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h),
    extremalSmoothSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    Nat.floor_natCast, factoredNumbersIcc_smoothSeq_eq_image hS hS_ne k]

end Extremal

/-! ### Asymptotic Lattice-Point Count in $\Sigma_S(u)$ and Smooth-Number Count $\Psi_S(X)$ -/

section Asymptotics

private lemma weightedSimplex_insert_card_eq_sum {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) {u : ℝ} (hu : 0 ≤ u) :
    (weightedSimplex (insert p S) u).card =
      ∑ j ∈ Finset.range (⌊u / Real.log (p : ℝ)⌋₊ + 1),
        (weightedSimplex S (u - (j : ℝ) * Real.log (p : ℝ))).card := by
  classical
  let S₁ : Finset ℕ := insert p S
  have hS₁ : ∀ q ∈ S₁, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact hp
    · exact hS q hqS
  have hp_gt : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast hp.one_lt
  have hlam : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  let M := ⌊u / Real.log (p : ℝ)⌋₊
  let p0 : S₁ := ⟨p, Finset.mem_insert_self p S⟩
  let emb : S ↪ S₁ :=
    ⟨fun q ↦ ⟨q.1, Finset.mem_insert_of_mem q.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S₁ → ℕ) h)⟩
  have huniv_erase : Finset.univ.erase p0 = Finset.univ.map emb := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Subtype.exists]
    constructor
    · intro hq
      have hqp : q.1 ≠ p := fun h ↦ hq (Subtype.ext h)
      have hqS : q.1 ∈ S := (Finset.mem_insert.mp q.2).resolve_left hqp
      exact ⟨q.1, hqS, ⟨trivial, Subtype.ext rfl⟩⟩
    · rintro ⟨x, hxS, ⟨_, hqx⟩⟩ hq
      have hxp : x = p :=
        (congrArg (Subtype.val : S₁ → ℕ) hqx).trans (congrArg (Subtype.val : S₁ → ℕ) hq)
      exact hpS (hxp ▸ hxS)
  have hsum_split : ∀ a : S₁ → ℕ,
      (∑ q : S₁, (a q : ℝ) * Real.log (q : ℝ)) =
        (a p0 : ℝ) * Real.log (p : ℝ) +
          ∑ q : S, (a ⟨q.1, Finset.mem_insert_of_mem q.2⟩ : ℝ) * Real.log (q : ℝ) := by
    intro a
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0), huniv_erase, Finset.sum_map]
    rfl
  let cons : ℕ → (S → ℕ) → (S₁ → ℕ) := fun j b q ↦
    if h : q.1 = p then j else b ⟨q.1, (Finset.mem_insert.mp q.2).resolve_left h⟩
  have hcons_p0 : ∀ j b, cons j b p0 = j := fun j b ↦
    dite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hcons_tail : ∀ j b (q : S), cons j b ⟨q.1, Finset.mem_insert_of_mem q.2⟩ = b q := by
    intro j b q
    have hne : q.1 ≠ p := fun hq ↦ hpS (hq ▸ q.2)
    dsimp only [cons]
    split_ifs with h
    · exact absurd h hne
    · rfl
  have hcons_inj : ∀ j, Function.Injective (cons j) := by
    intro j b₁ b₂ h
    ext q
    have hq := congrFun h ⟨q.1, Finset.mem_insert_of_mem q.2⟩
    simpa only [hcons_tail] using hq
  have hpart : weightedSimplex S₁ u =
      (Finset.range (M + 1)).biUnion fun j ↦
        (weightedSimplex S (u - (j : ℝ) * Real.log (p : ℝ))).image (cons j) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · intro ha
      have ha_le := (mem_weightedSimplex hS₁ hu).mp ha
      have hj_le_u : (a p0 : ℝ) * Real.log (p : ℝ) ≤ u := by
        have hnonneg : 0 ≤ ∑ q : S,
            (a ⟨q.1, Finset.mem_insert_of_mem q.2⟩ : ℝ) * Real.log (q : ℝ) :=
          Finset.sum_nonneg fun q _ ↦ by
            have hq_gt : (1 : ℝ) < (q : ℝ) := by
              exact_mod_cast (hS q.1 q.2).one_lt
            exact mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hq_gt).le
        linarith [hsum_split a]
      have hj_lt : a p0 < M + 1 :=
        Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hlam).mpr hj_le_u))
      have hv : 0 ≤ u - (a p0 : ℝ) * Real.log (p : ℝ) := sub_nonneg.mpr hj_le_u
      refine ⟨a p0, hj_lt, fun q : S ↦ a ⟨q.1, Finset.mem_insert_of_mem q.2⟩, ?_, ?_⟩
      · rw [mem_weightedSimplex hS hv]
        have hsp := hsum_split a
        calc
          ∑ q : S, (a ⟨q.1, Finset.mem_insert_of_mem q.2⟩ : ℝ) * Real.log (q : ℝ) =
              ((a p0 : ℝ) * Real.log (p : ℝ) +
                ∑ q : S, (a ⟨q.1, Finset.mem_insert_of_mem q.2⟩ : ℝ) * Real.log (q : ℝ)) -
                (a p0 : ℝ) * Real.log (p : ℝ) := by ring
          _ ≤ u - (a p0 : ℝ) * Real.log (p : ℝ) := sub_le_sub_right (hsp ▸ ha_le) _
      · ext q
        dsimp only [cons]
        split_ifs with hq
        · exact congrArg a (Subtype.ext hq.symm)
        · rfl
    · rintro ⟨j, hj_lt, b, hb, rfl⟩
      have hj_div : (j : ℝ) ≤ u / Real.log (p : ℝ) :=
        (Nat.le_floor_iff (div_nonneg hu hlam.le)).mp (Nat.lt_succ_iff.mp hj_lt)
      have hj_le : (j : ℝ) * Real.log (p : ℝ) ≤ u := (le_div_iff₀ hlam).mp hj_div
      have hv : 0 ≤ u - (j : ℝ) * Real.log (p : ℝ) := sub_nonneg.mpr hj_le
      rw [mem_weightedSimplex hS₁ hu]
      have hb_le := (mem_weightedSimplex hS hv).mp hb
      rw [hsum_split (cons j b), hcons_p0]
      simp only [hcons_tail]
      linarith
  have hdisj : Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) fun j ↦
      (weightedSimplex S (u - (j : ℝ) * Real.log (p : ℝ))).image (cons j) := by
    intro j₁ _ j₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    rcases Finset.mem_image.mp ha₁ with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨b₂, _, h_eq⟩
    have hp0 := congrFun h_eq p0
    rw [hcons_p0, hcons_p0] at hp0
    exact hne hp0.symm
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.card_image_of_injective _ (hcons_inj j)

private lemma pow_succ_sub_bounds {x lam : ℝ} (hx : 0 ≤ x) (hlam : 0 ≤ lam) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * lam * x ^ r ≤ (x + lam) ^ (r + 1) - x ^ (r + 1) ∧
      (x + lam) ^ (r + 1) - x ^ (r + 1) ≤ ((r + 1 : ℕ) : ℝ) * lam * (x + lam) ^ r := by
  have hgeom : (x + lam) ^ (r + 1) - x ^ (r + 1) =
      lam * ∑ i ∈ Finset.range (r + 1), (x + lam) ^ i * x ^ (r - i) := by
    have h := geom_sum₂_mul (x + lam) x (r + 1)
    have hsub : (x + lam) - x = lam := by ring
    rw [hsub, Nat.add_sub_cancel, mul_comm] at h
    exact h.symm
  rw [hgeom]
  have hsum_lo : ((r + 1 : ℕ) : ℝ) * x ^ r ≤
      ∑ i ∈ Finset.range (r + 1), (x + lam) ^ i * x ^ (r - i) := by
    calc
      ((r + 1 : ℕ) : ℝ) * x ^ r = ∑ _i ∈ Finset.range (r + 1), x ^ r := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range (r + 1), (x + lam) ^ i * x ^ (r - i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc
          x ^ r = x ^ i * x ^ (r - i) := by rw [← pow_add, Nat.add_sub_cancel' hir]
          _ ≤ (x + lam) ^ i * x ^ (r - i) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hx (le_add_of_nonneg_right hlam) i)
              (pow_nonneg hx _)
  have hsum_hi : ∑ i ∈ Finset.range (r + 1), (x + lam) ^ i * x ^ (r - i) ≤
      ((r + 1 : ℕ) : ℝ) * (x + lam) ^ r := by
    calc
      ∑ i ∈ Finset.range (r + 1), (x + lam) ^ i * x ^ (r - i) ≤
          ∑ _i ∈ Finset.range (r + 1), (x + lam) ^ r := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc
          (x + lam) ^ i * x ^ (r - i) ≤ (x + lam) ^ i * (x + lam) ^ (r - i) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hx (le_add_of_nonneg_right hlam) (r - i))
              (pow_nonneg (add_nonneg hx hlam) _)
          _ = (x + lam) ^ r := by rw [← pow_add, Nat.add_sub_cancel' hir]
      _ = ((r + 1 : ℕ) : ℝ) * (x + lam) ^ r := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc
      ((r + 1 : ℕ) : ℝ) * lam * x ^ r = lam * (((r + 1 : ℕ) : ℝ) * x ^ r) := by ring
      _ ≤ lam * ∑ i ∈ Finset.range (r + 1), (x + lam) ^ i * x ^ (r - i) :=
        mul_le_mul_of_nonneg_left hsum_lo hlam
  · calc
      lam * ∑ i ∈ Finset.range (r + 1), (x + lam) ^ i * x ^ (r - i) ≤
          lam * (((r + 1 : ℕ) : ℝ) * (x + lam) ^ r) :=
        mul_le_mul_of_nonneg_left hsum_hi hlam
      _ = ((r + 1 : ℕ) : ℝ) * lam * (x + lam) ^ r := by ring

private lemma riemann_sum_pow_bound {u lam : ℝ} (hu : 0 ≤ u) (hlam : 0 < lam) (r : ℕ) :
    let M := ⌊u / lam⌋₊
    |∑ j ∈ Finset.range (M + 1), (u - (j : ℝ) * lam) ^ r -
        u ^ (r + 1) / (((r + 1 : ℕ) : ℝ) * lam)| ≤ (u + lam) ^ r := by
  intro M
  let v : ℕ → ℝ := fun j ↦ u - (j : ℝ) * lam
  have hv_nonneg : ∀ j ≤ M, 0 ≤ v j := by
    intro j hj
    dsimp [v]
    have hj_le : (j : ℝ) ≤ u / lam :=
      (Nat.le_floor_iff (div_nonneg hu hlam.le)).mp hj
    have := (le_div_iff₀ hlam).mp hj_le
    linarith
  have hvM_lt : v M < lam := by
    dsimp [v]
    have hlt : u / lam < (M : ℝ) + 1 := Nat.lt_floor_add_one (u / lam)
    have hlt' := (div_lt_iff₀ hlam).mp hlt
    linarith
  have hden_pos : 0 < ((r + 1 : ℕ) : ℝ) * lam :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos r)) hlam
  -- Upper bound
  have hupper_tel : ∑ j ∈ Finset.range (M + 1), ((v j + lam) ^ (r + 1) - (v j) ^ (r + 1)) =
      (u + lam) ^ (r + 1) - (v M) ^ (r + 1) := by
    have hshift : ∀ j ∈ Finset.range (M + 1),
        (v j + lam) ^ (r + 1) - (v j) ^ (r + 1) =
          (if j = 0 then u + lam else v (j - 1)) ^ (r + 1) - (v j) ^ (r + 1) := by
      intro j _
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [v]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
        have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj0), Nat.cast_one]
        dsimp [v]
        rw [hj1]
        ring_nf
    rw [Finset.sum_congr rfl hshift]
    let f : ℕ → ℝ := fun j ↦ (if j = 0 then u + lam else v (j - 1)) ^ (r + 1)
    have hf_step : ∀ j ∈ Finset.range (M + 1),
        (if j = 0 then u + lam else v (j - 1)) ^ (r + 1) - (v j) ^ (r + 1) =
          f j - f (j + 1) := by
      intro j _
      simp [f]
    rw [Finset.sum_congr rfl hf_step, Finset.sum_range_sub' f (M + 1)]
    simp [f, v]
  have hupper_sum : ((r + 1 : ℕ) : ℝ) * lam * ∑ j ∈ Finset.range (M + 1), (v j) ^ r ≤
      u ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * lam * (u + lam) ^ r := by
    calc
      ((r + 1 : ℕ) : ℝ) * lam * ∑ j ∈ Finset.range (M + 1), (v j) ^ r =
          ∑ j ∈ Finset.range (M + 1), ((r + 1 : ℕ) : ℝ) * lam * (v j) ^ r := by
        rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range (M + 1), ((v j + lam) ^ (r + 1) - (v j) ^ (r + 1)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact (pow_succ_sub_bounds (hv_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          hlam.le r).1
      _ = (u + lam) ^ (r + 1) - (v M) ^ (r + 1) := hupper_tel
      _ ≤ (u + lam) ^ (r + 1) :=
        sub_le_self _ (pow_nonneg (hv_nonneg M le_rfl) _)
      _ ≤ u ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * lam * (u + lam) ^ r := by
        linarith [(pow_succ_sub_bounds hu hlam.le r).2]
  -- Lower bound
  have hlower_tel : ∑ j ∈ Finset.range M, ((v j) ^ (r + 1) - (v (j + 1)) ^ (r + 1)) =
      u ^ (r + 1) - (v M) ^ (r + 1) := by
    rw [Finset.sum_range_sub' (fun j ↦ (v j) ^ (r + 1)) M]
    simp [v]
  have hlower_sum : u ^ (r + 1) ≤
      ((r + 1 : ℕ) : ℝ) * lam * ∑ j ∈ Finset.range (M + 1), (v j) ^ r +
        ((r + 1 : ℕ) : ℝ) * lam * (u + lam) ^ r := by
    have hsplit : ∑ j ∈ Finset.range (M + 1), (v j) ^ r =
        (∑ j ∈ Finset.range M, (v j) ^ r) + (v M) ^ r := Finset.sum_range_succ _ M
    have hmain : u ^ (r + 1) - (v M) ^ (r + 1) ≤
        ((r + 1 : ℕ) : ℝ) * lam * ∑ j ∈ Finset.range M, (v j) ^ r := by
      calc
        u ^ (r + 1) - (v M) ^ (r + 1) =
            ∑ j ∈ Finset.range M, ((v j) ^ (r + 1) - (v (j + 1)) ^ (r + 1)) := hlower_tel.symm
        _ ≤ ∑ j ∈ Finset.range M, ((r + 1 : ℕ) : ℝ) * lam * (v j) ^ r := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjM : j + 1 ≤ M := Finset.mem_range.mp hj
          have hvj1 : v (j + 1) + lam = v j := by
            dsimp [v]
            push_cast
            ring
          have hb := (pow_succ_sub_bounds (hv_nonneg (j + 1) hjM) hlam.le r).2
          rwa [hvj1] at hb
        _ = ((r + 1 : ℕ) : ℝ) * lam * ∑ j ∈ Finset.range M, (v j) ^ r := by
          rw [Finset.mul_sum]
    have hvM_pow : (v M) ^ (r + 1) ≤ ((r + 1 : ℕ) : ℝ) * lam * (u + lam) ^ r := by
      have h1 : (v M) ^ (r + 1) ≤ lam * (u + lam) ^ r := by
        rw [pow_succ']
        refine mul_le_mul hvM_lt.le
          (pow_le_pow_left₀ (hv_nonneg M le_rfl) (by linarith [hv_nonneg 0 (Nat.zero_le M)]) r)
          (pow_nonneg (hv_nonneg M le_rfl) r) hlam.le
      have h2 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos r
      calc
        (v M) ^ (r + 1) ≤ lam * (u + lam) ^ r := h1
        _ = 1 * (lam * (u + lam) ^ r) := (one_mul _).symm
        _ ≤ ((r + 1 : ℕ) : ℝ) * (lam * (u + lam) ^ r) :=
          mul_le_mul_of_nonneg_right h2
            (mul_nonneg hlam.le (pow_nonneg (add_nonneg hu hlam.le) r))
        _ = ((r + 1 : ℕ) : ℝ) * lam * (u + lam) ^ r := by ring
    rw [hsplit]
    linarith [mul_nonneg hden_pos.le (pow_nonneg (hv_nonneg M le_rfl) r)]
  have hdiv_lo : u ^ (r + 1) / (((r + 1 : ℕ) : ℝ) * lam) ≤
      ∑ j ∈ Finset.range (M + 1), (v j) ^ r + (u + lam) ^ r := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have hdiv_hi : ∑ j ∈ Finset.range (M + 1), (v j) ^ r ≤
      u ^ (r + 1) / (((r + 1 : ℕ) : ℝ) * lam) + (u + lam) ^ r := by
    have hmul : ∑ j ∈ Finset.range (M + 1), (v j) ^ r ≤
        (u ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * lam * (u + lam) ^ r) /
          (((r + 1 : ℕ) : ℝ) * lam) :=
      (le_div_iff₀ hden_pos).mpr (by linarith)
    have hadd : (u ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * lam * (u + lam) ^ r) /
        (((r + 1 : ℕ) : ℝ) * lam) =
        u ^ (r + 1) / (((r + 1 : ℕ) : ℝ) * lam) + (u + lam) ^ r := by
      rw [add_div, mul_div_cancel_left₀ _ hden_pos.ne']
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma exists_weightedSimplex_card_sub_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      |((weightedSimplex S u).card : ℝ) - simplexConst S * u ^ S.card| ≤
        C * (u + 1) ^ (S.card - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun u hu ↦ ?_⟩
    simp [weightedSimplex_empty_card hu]
  | @insert p S' hpS' ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨C', hC'_nonneg, hC'⟩ := ih hS'
    have hp_gt : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast hp.one_lt
    have hlam : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
    let r := S'.card
    let κ' := simplexConst S'
    have hκ'_pos : 0 < κ' := simplexConst_pos hS'
    let B := max 1 (Real.log (p : ℝ))
    have hB_one : 1 ≤ B := le_max_left _ _
    have hB_lam : Real.log (p : ℝ) ≤ B := le_max_right _ _
    refine ⟨(1 / Real.log (p : ℝ) + 1) * C' + κ' * B ^ r, by positivity, fun u hu ↦ ?_⟩
    rw [Finset.card_insert_of_notMem hpS', Nat.add_sub_cancel,
      weightedSimplex_insert_card_eq_sum hS' hp hpS' hu, simplexConst_insert hpS']
    let M := ⌊u / Real.log (p : ℝ)⌋₊
    let v : ℕ → ℝ := fun j ↦ u - (j : ℝ) * Real.log (p : ℝ)
    have hv_nonneg : ∀ j ∈ Finset.range (M + 1), 0 ≤ v j := by
      intro j hj
      dsimp [v]
      have hj_le : (j : ℝ) ≤ u / Real.log (p : ℝ) :=
        (Nat.le_floor_iff (div_nonneg hu hlam.le)).mp
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have := (le_div_iff₀ hlam).mp hj_le
      linarith
    have hv_le_u : ∀ j ∈ Finset.range (M + 1), v j ≤ u := by
      intro j _
      dsimp [v]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    -- Error from inductive hypothesis
    have herr1 : |((∑ j ∈ Finset.range (M + 1), (weightedSimplex S' (v j)).card : ℕ) : ℝ) -
        κ' * ∑ j ∈ Finset.range (M + 1), (v j) ^ r| ≤
        (1 / Real.log (p : ℝ) + 1) * C' * (u + 1) ^ r := by
      have hcast_sum : ((∑ j ∈ Finset.range (M + 1), (weightedSimplex S' (v j)).card : ℕ) : ℝ) -
          κ' * ∑ j ∈ Finset.range (M + 1), (v j) ^ r =
          ∑ j ∈ Finset.range (M + 1),
            (((weightedSimplex S' (v j)).card : ℝ) - κ' * (v j) ^ r) := by
        rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hcast_sum]
      rcases eq_or_ne r 0 with hr0 | hr0
      · have hS'_empty : S' = ∅ := Finset.card_eq_zero.mp hr0
        have hzero : ∑ j ∈ Finset.range (M + 1),
            (((weightedSimplex S' (v j)).card : ℝ) - κ' * (v j) ^ r) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hcard1 : (weightedSimplex S' (v j)).card = 1 := by
            rw [hS'_empty]
            exact weightedSimplex_empty_card (hv_nonneg j hj)
          rw [hcard1]
          simp [κ', hS'_empty, hr0]
        rw [hzero, abs_zero]
        positivity
      · have hpow : (u + 1) * (u + 1) ^ (r - 1) = (u + 1) ^ r := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr0)]
        calc
          |∑ j ∈ Finset.range (M + 1),
              (((weightedSimplex S' (v j)).card : ℝ) - κ' * (v j) ^ r)| ≤
              ∑ j ∈ Finset.range (M + 1),
                |((weightedSimplex S' (v j)).card : ℝ) - κ' * (v j) ^ r| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (M + 1), C' * (u + 1) ^ (r - 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            exact (hC' (v j) (hv_nonneg j hj)).trans
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith [hv_nonneg j hj]) (by linarith [hv_le_u j hj]) _)
                hC'_nonneg)
          _ = ((M + 1 : ℕ) : ℝ) * C' * (u + 1) ^ (r - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
          _ ≤ (1 / Real.log (p : ℝ) + 1) * (u + 1) * C' * (u + 1) ^ (r - 1) := by
            have hM_le : (M : ℝ) ≤ u / Real.log (p : ℝ) :=
              Nat.floor_le (div_nonneg hu hlam.le)
            have hM1 : ((M + 1 : ℕ) : ℝ) ≤ (1 / Real.log (p : ℝ) + 1) * (u + 1) := by
              push_cast
              have : u / Real.log (p : ℝ) = (1 / Real.log (p : ℝ)) * u := by ring
              nlinarith [div_nonneg zero_le_one hlam.le]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM1 hC'_nonneg)
              (pow_nonneg (by linarith) _)
          _ = (1 / Real.log (p : ℝ) + 1) * C' * (u + 1) ^ r := by
            calc
              (1 / Real.log (p : ℝ) + 1) * (u + 1) * C' * (u + 1) ^ (r - 1) =
                  (1 / Real.log (p : ℝ) + 1) * C' * ((u + 1) * (u + 1) ^ (r - 1)) := by ring
              _ = (1 / Real.log (p : ℝ) + 1) * C' * (u + 1) ^ r := by rw [hpow]
    -- Error from Riemann sum approximation
    have herr2 : |κ' * ∑ j ∈ Finset.range (M + 1), (v j) ^ r -
        κ' / (((r + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) * u ^ (r + 1)| ≤
        κ' * B ^ r * (u + 1) ^ r := by
      have hfactor : κ' * ∑ j ∈ Finset.range (M + 1), (v j) ^ r -
          κ' / (((r + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) * u ^ (r + 1) =
          κ' * (∑ j ∈ Finset.range (M + 1), (v j) ^ r -
            u ^ (r + 1) / (((r + 1 : ℕ) : ℝ) * Real.log (p : ℝ))) := by ring
      rw [hfactor, abs_mul, abs_of_pos hκ'_pos]
      calc
        κ' * |∑ j ∈ Finset.range (M + 1), (v j) ^ r -
            u ^ (r + 1) / (((r + 1 : ℕ) : ℝ) * Real.log (p : ℝ))| ≤
            κ' * (u + Real.log (p : ℝ)) ^ r :=
          mul_le_mul_of_nonneg_left (riemann_sum_pow_bound hu hlam r) hκ'_pos.le
        _ ≤ κ' * (B * (u + 1)) ^ r := by
          refine mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (add_nonneg hu hlam.le) ?_ r) hκ'_pos.le
          nlinarith
        _ = κ' * B ^ r * (u + 1) ^ r := by
          rw [mul_pow, mul_assoc]
    have htri := abs_add_le
      (((∑ j ∈ Finset.range (M + 1), (weightedSimplex S' (v j)).card : ℕ) : ℝ) -
        κ' * ∑ j ∈ Finset.range (M + 1), (v j) ^ r)
      (κ' * ∑ j ∈ Finset.range (M + 1), (v j) ^ r -
        κ' / (((r + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) * u ^ (r + 1))
    rw [sub_add_sub_cancel] at htri
    calc
      |((∑ j ∈ Finset.range (M + 1), (weightedSimplex S' (v j)).card : ℕ) : ℝ) -
          κ' / (((r + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) * u ^ (r + 1)| ≤
          (1 / Real.log (p : ℝ) + 1) * C' * (u + 1) ^ r + κ' * B ^ r * (u + 1) ^ r :=
        htri.trans (add_le_add herr1 herr2)
      _ = ((1 / Real.log (p : ℝ) + 1) * C' + κ' * B ^ r) * (u + 1) ^ r := by ring

/-- Asymptotic lattice-point count in the weighted simplex $\Sigma_S(u)$ as $u \to \infty$:
$|\Sigma_S(u)| = \kappa_S u^{|S|} + O_S(u^{|S|-1})$. -/
theorem weightedSimplex_card_isBigO {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (fun u : ℝ ↦ ((weightedSimplex S u).card : ℝ) - simplexConst S * u ^ S.card)
      =O[Filter.atTop] (fun u : ℝ ↦ u ^ (S.card - 1)) := by
  obtain ⟨C, hC, hbound⟩ := exists_weightedSimplex_card_sub_bound hS
  rw [Asymptotics.isBigO_iff]
  refine ⟨C * (2 : ℝ) ^ (S.card - 1), Filter.eventually_atTop.mpr ⟨1, fun u hu ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (zero_le_one.trans hu) _)]
  calc
    |((weightedSimplex S u).card : ℝ) - simplexConst S * u ^ S.card| ≤
        C * (u + 1) ^ (S.card - 1) := hbound u (zero_le_one.trans hu)
    _ ≤ C * (2 * u) ^ (S.card - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hC
    _ = C * (2 : ℝ) ^ (S.card - 1) * u ^ (S.card - 1) := by
      rw [mul_pow, mul_assoc]

private lemma pow_sub_one_isLittleO_pow {r : ℕ} (hr : 1 ≤ r) :
    (fun u : ℝ ↦ u ^ (r - 1)) =o[Filter.atTop] (fun u : ℝ ↦ u ^ r) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  refine Filter.eventually_atTop.mpr ⟨max 1 c⁻¹, fun u hu ↦ ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have huc : c⁻¹ ≤ u := (le_max_right _ _).trans hu
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu_pos.le _),
    abs_of_nonneg (pow_nonneg hu_pos.le _)]
  have h1 : 1 ≤ c * u := (inv_le_iff_one_le_mul₀' hc).mp huc
  calc
    u ^ (r - 1) = 1 * u ^ (r - 1) := (one_mul _).symm
    _ ≤ (c * u) * u ^ (r - 1) :=
      mul_le_mul_of_nonneg_right h1 (pow_nonneg hu_pos.le _)
    _ = c * (u * u ^ (r - 1)) := by ring
    _ = c * u ^ r := by rw [← pow_succ', Nat.sub_add_cancel hr]

/-- Order-of-magnitude bound $|\Sigma_S(u)| \asymp_S u^{|S|}$ as $u \to \infty$ for any nonempty
finite set `S` of primes. -/
theorem weightedSimplex_card_isTheta {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) :
    (fun u : ℝ ↦ ((weightedSimplex S u).card : ℝ))
      =Θ[Filter.atTop] (fun u : ℝ ↦ u ^ S.card) := by
  have hr : 1 ≤ S.card := Finset.one_le_card.mpr hS_ne
  have hκ_pos : 0 < simplexConst S := simplexConst_pos hS
  have ho_diff : (fun u : ℝ ↦ ((weightedSimplex S u).card : ℝ) - simplexConst S * u ^ S.card)
      =o[Filter.atTop] (fun u : ℝ ↦ u ^ S.card) :=
    (weightedSimplex_card_isBigO hS).trans_isLittleO (pow_sub_one_isLittleO_pow hr)
  have hlead : (fun u : ℝ ↦ simplexConst S * u ^ S.card)
      =Θ[Filter.atTop] (fun u : ℝ ↦ u ^ S.card) :=
    (Asymptotics.isTheta_refl (fun u : ℝ ↦ u ^ S.card) Filter.atTop).const_mul_left hκ_pos.ne'
  have hsum := hlead.add_isLittleO ho_diff
  exact ⟨hsum.1.congr' (Filter.Eventually.of_forall fun u ↦ add_sub_cancel _ _)
    Filter.EventuallyEq.rfl, hsum.2.congr' Filter.EventuallyEq.rfl
    (Filter.Eventually.of_forall fun u ↦ add_sub_cancel _ _)⟩

/-- Asymptotic counting formula for $S$-smooth integers as $X \to \infty$:
$\Psi_S(X) = \kappa_S (\log X)^{|S|} + O_S((\log X)^{|S|-1})$. -/
theorem smoothCount_isBigO {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (fun X : ℝ ↦ (smoothCount S X : ℝ) - simplexConst S * (Real.log X) ^ S.card)
      =O[Filter.atTop] (fun X : ℝ ↦ (Real.log X) ^ (S.card - 1)) := by
  have hcomp := (weightedSimplex_card_isBigO hS).comp_tendsto Real.tendsto_log_atTop
  refine hcomp.congr' ?_ Filter.EventuallyEq.rfl
  refine Filter.eventually_atTop.mpr ⟨1, fun X hX ↦ ?_⟩
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  dsimp only [Function.comp_apply]
  rw [← smoothCount_exp hS hlog, Real.exp_log (zero_lt_one.trans_le hX)]

end Asymptotics

end Papers.arxiv_2604_15515
