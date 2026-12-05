module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Van Khu Vu, "Near-Optimal
   Covering Sequences", arXiv:2606.29236, https://arxiv.org/abs/2606.29236. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.DeBruijnCycle
public import PaperLib.InformationTheory.Coding.CoveringSequence
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Preliminaries, Covering Sequence Codes, Sphere-Covering Bound, and Concatenation

This module formalizes the core definitions and foundational results from Section 1.1
(`sec:preliminaries`) and Lemma 3.3 (`lem:concatenation`) of Hoang Ta and Van Khu Vu,
*Near-Optimal Covering Sequences* (`arXiv:2606.29236`), built on canonical shared carriers
`InformationTheory.IsCoveringSequence`, `InformationTheory.cyclicTuple`,
`InformationTheory.cyclicTuples`, `InformationTheory.extendedWord`, `TauCeti.coveringRadius`,
`TauCeti.hammingBallVolume`, and `List.exists_isDeBruijnSequence`.

## Main declarations

* `coveringSequenceMinLength` ($\mathcal{L}_q(n, R)$) and `coveringCodeMinSize` ($K_q(n, R)$).
* `IsIndexedCSC`, `totalCyclicLength` ($Q(\mathcal{F})$), and `numComponents` ($D(\mathcal{F})$)
  (Definition 1.2).
* `exampleCSC`, `isIndexedCSC_exampleCSC`, `totalCyclicLength_exampleCSC`,
  `numComponents_exampleCSC` (Example 1.3).
* `sphere_covering_lower_bound_code`, `sphere_covering_lower_bound` (sphere-covering bound),
  `hammingBallVolume_asymptotic`, `tendsto_hammingBallVolume_div` (`eq:ball-asymptotic`).
* `exists_isCoveringSequence_of_isIndexedCSC`, `coveringSequenceMinLength_le_of_isIndexedCSC`
  (Lemma 3.3, `lem:concatenation`).
-/

public section

namespace Papers.arxiv_2606_29236

open Asymptotics Filter Finset InformationTheory TauCeti

/-! ### Covering sequences and minimum lengths -/

section MinimumLength

/-- For every `q ≥ 1`, `n`, and `R`, there exists a `q`-ary `(n, R)`-covering sequence over
`ZMod q`, witnessed by a de Bruijn sequence of order `n`. -/
theorem exists_isCoveringSequence (q n R : ℕ) [NeZero q] :
    ∃ S : List (ZMod q), InformationTheory.IsCoveringSequence S n R := by
  obtain ⟨u, _, hupos, hbij⟩ := List.exists_isDeBruijnSequence (ZMod q) n
  refine ⟨u, (InformationTheory.isCoveringSequence_iff).mpr ⟨List.ne_nil_of_length_pos hupos, ?_⟩⟩
  intro y
  obtain ⟨i, hi⟩ := hbij.2 y
  refine ⟨InformationTheory.cyclicTuple u n i, ⟨i, rfl⟩, ?_⟩
  have heq : y = InformationTheory.cyclicTuple u n i := by
    funext j
    exact (congrFun hi j).symm
  rw [heq, hammingDist_self]
  exact Nat.zero_le R

/-- The minimum length $\mathcal{L}_q(n, R)$ of a `q`-ary `(n, R)`-covering sequence over `ZMod q`
(Definition 1.1; set to `0` for the degenerate modulus `q = 0`). -/
noncomputable def coveringSequenceMinLength (q n R : ℕ) : ℕ :=
  if hq : q = 0 then 0
  else
    have : NeZero q := ⟨hq⟩
    sInf { ℓ : ℕ | ∃ S : List (ZMod q), S.length = ℓ ∧ InformationTheory.IsCoveringSequence S n R }

/-- Characterization of `coveringSequenceMinLength` for `[NeZero q]`. -/
theorem coveringSequenceMinLength_eq_sInf (q n R : ℕ) [NeZero q] :
    coveringSequenceMinLength q n R =
      sInf { ℓ : ℕ | ∃ S : List (ZMod q),
        S.length = ℓ ∧ InformationTheory.IsCoveringSequence S n R } := by
  simp [coveringSequenceMinLength, NeZero.ne q]

/-- Any `q`-ary `(n, R)`-covering sequence `S` gives an upper bound on $\mathcal{L}_q(n, R)$. -/
theorem coveringSequenceMinLength_le {q n R : ℕ} [NeZero q] {S : List (ZMod q)}
    (hS : InformationTheory.IsCoveringSequence S n R) :
    coveringSequenceMinLength q n R ≤ S.length := by
  rw [coveringSequenceMinLength_eq_sInf]
  exact Nat.sInf_le ⟨S, rfl, hS⟩

/-- For `[NeZero q]`, the minimum length $\mathcal{L}_q(n, R)$ is attained by some covering
sequence. -/
theorem exists_isCoveringSequence_length_eq (q n R : ℕ) [NeZero q] :
    ∃ S : List (ZMod q), S.length = coveringSequenceMinLength q n R ∧
      InformationTheory.IsCoveringSequence S n R := by
  rw [coveringSequenceMinLength_eq_sInf]
  obtain ⟨S₀, hS₀⟩ := exists_isCoveringSequence q n R
  exact Nat.sInf_mem (s := { ℓ : ℕ | ∃ S : List (ZMod q),
    S.length = ℓ ∧ InformationTheory.IsCoveringSequence S n R }) ⟨S₀.length, S₀, rfl, hS₀⟩

/-- For `q ≥ 1`, the minimum covering sequence length $\mathcal{L}_q(n, R)$ is positive. -/
theorem coveringSequenceMinLength_pos {q n R : ℕ} (hq : 1 ≤ q) :
    0 < coveringSequenceMinLength q n R := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨S, hlen, hS⟩ := exists_isCoveringSequence_length_eq q n R
  rw [← hlen]
  exact List.length_pos_of_ne_nil hS.1

/-- The minimum size $K_q(n, R)$ of a `q`-ary covering code of length `n` and radius `R` over
`ZMod q` (set to `0` for `q = 0`). -/
noncomputable def coveringCodeMinSize (q n R : ℕ) : ℕ :=
  if hq : q = 0 then 0
  else
    have : NeZero q := ⟨hq⟩
    sInf { k : ℕ | ∃ C : Set (Fin n → ZMod q),
      C.Nonempty ∧ Nat.card C = k ∧ TauCeti.coveringRadius C ≤ R }

/-- Characterization of `coveringCodeMinSize` for `[NeZero q]`. -/
theorem coveringCodeMinSize_eq_sInf (q n R : ℕ) [NeZero q] :
    coveringCodeMinSize q n R =
      sInf { k : ℕ | ∃ C : Set (Fin n → ZMod q),
        C.Nonempty ∧ Nat.card C = k ∧ TauCeti.coveringRadius C ≤ R } := by
  simp [coveringCodeMinSize, NeZero.ne q]

/-- The length-`n` windows of an `(n, R)`-covering sequence form an `(n, R)`-covering code, hence
$K_q(n, R) \le \mathcal{L}_q(n, R)$. -/
theorem coveringCodeMinSize_le_coveringSequenceMinLength {q n R : ℕ} (hq : 1 ≤ q) :
    coveringCodeMinSize q n R ≤ coveringSequenceMinLength q n R := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨S, hlen, hS⟩ := exists_isCoveringSequence_length_eq q n R
  have hne : (InformationTheory.cyclicTuples S n).Nonempty :=
    InformationTheory.cyclicTuples_nonempty_iff.mpr hS.1
  have hle : coveringCodeMinSize q n R ≤ Nat.card (InformationTheory.cyclicTuples S n) := by
    rw [coveringCodeMinSize_eq_sInf]
    exact Nat.sInf_le ⟨InformationTheory.cyclicTuples S n, hne, rfl, hS.2⟩
  have hcard : Nat.card (InformationTheory.cyclicTuples S n) ≤ S.length := by
    have hsurj : Function.Surjective
        (fun i : Fin S.length ↦ (⟨InformationTheory.cyclicTuple S n i, ⟨i, rfl⟩⟩ :
          InformationTheory.cyclicTuples S n)) := by
      rintro ⟨w, i, rfl⟩
      exact ⟨i, rfl⟩
    calc Nat.card (InformationTheory.cyclicTuples S n)
        ≤ Nat.card (Fin S.length) := Nat.card_le_card_of_surjective _ hsurj
      _ = S.length := by simp
  omega

/-- The sphere-covering lower bound for covering codes:
$q^n / V_q(n, R) \le K_q(n, R)$. -/
theorem sphere_covering_lower_bound_code {q n R : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ) ≤ (coveringCodeMinSize q n R : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hnonempty : { k : ℕ | ∃ C : Set (Fin n → ZMod q),
      C.Nonempty ∧ Nat.card C = k ∧ TauCeti.coveringRadius C ≤ R }.Nonempty := by
    refine ⟨Nat.card (Set.univ : Set (Fin n → ZMod q)), Set.univ, Set.univ_nonempty, rfl, ?_⟩
    rw [TauCeti.coveringRadius_le_iff Set.univ_nonempty]
    intro y
    exact ⟨y, Set.mem_univ y, TauCeti.mem_hammingBall.mpr (by simp)⟩
  obtain ⟨C, hCne, hCcard, hCrad⟩ := Nat.sInf_mem hnonempty
  have hbound := InformationTheory.sphere_covering_bound_real (α := ZMod q) hCne hCrad
    (by simpa [ZMod.card] using TauCeti.hammingBallVolume_pos q n R)
  rw [coveringCodeMinSize_eq_sInf]
  simpa [ZMod.card, hCcard] using hbound

/-- The sphere-covering lower bound for covering sequences:
$q^n / V_q(n, R) \le \mathcal{L}_q(n, R)$. -/
theorem sphere_covering_lower_bound {q n R : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ) ≤
      (coveringSequenceMinLength q n R : ℝ) :=
  (sphere_covering_lower_bound_code hq).trans
    (Nat.cast_le.mpr (coveringCodeMinSize_le_coveringSequenceMinLength hq))

end MinimumLength

/-! ### Indexed covering sequence codes (Definition 1.2) and Example 1.3 -/

section IndexedCSC

/-- An indexed finite family `F : ι → List α` of nonempty cyclic sequences is an `(n, R)`-covering
sequence code (`(n, R)`-CSC) if every target word `y : Fin n → α` lies within Hamming distance
`R` of some cyclic `n`-window of at least one member of `F` (Definition 1.2). -/
def IsIndexedCSC {ι α : Type*} [DecidableEq α] (F : ι → List α) (n R : ℕ) : Prop :=
  (∀ i : ι, F i ≠ []) ∧
    ∀ y : Fin n → α, ∃ i : ι, ∃ w ∈ InformationTheory.cyclicTuples (F i) n, hammingDist y w ≤ R

/-- Definitional unfolding of `IsIndexedCSC`. -/
theorem isIndexedCSC_def {ι α : Type*} [DecidableEq α] (F : ι → List α) (n R : ℕ) :
    IsIndexedCSC F n R ↔
      (∀ i : ι, F i ≠ []) ∧
        ∀ y : Fin n → α, ∃ i : ι, ∃ w ∈ InformationTheory.cyclicTuples (F i) n,
          hammingDist y w ≤ R := by
  rfl

/-- Characterization of `IsIndexedCSC` in terms of `TauCeti.coveringRadius` on the union of
cyclic windows (when `ι` is nonempty). -/
theorem isIndexedCSC_iff_coveringRadius {ι α : Type*} [Nonempty ι]
    [Fintype α] [DecidableEq α] {F : ι → List α} {n R : ℕ} :
    IsIndexedCSC F n R ↔
      (∀ i : ι, F i ≠ []) ∧
        TauCeti.coveringRadius (⋃ i : ι, InformationTheory.cyclicTuples (F i) n) ≤ R := by
  rw [isIndexedCSC_def]
  refine and_congr_right fun hne ↦ ?_
  have hunion : (⋃ i : ι, InformationTheory.cyclicTuples (F i) n).Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨w, hw⟩ := InformationTheory.cyclicTuples_nonempty_iff.mpr (hne i₀)
    exact ⟨w, Set.mem_iUnion.mpr ⟨i₀, hw⟩⟩
  rw [TauCeti.coveringRadius_le_iff hunion]
  simp only [Set.mem_iUnion, TauCeti.mem_hammingBall, hammingDist_comm]
  constructor
  · intro h y
    obtain ⟨i, w, hw, hd⟩ := h y
    exact ⟨w, ⟨i, hw⟩, hd⟩
  · intro h y
    obtain ⟨w, ⟨i, hw⟩, hd⟩ := h y
    exact ⟨i, w, hw, hd⟩

/-- The total cyclic length $Q(\mathcal{F}) = \sum_{i \in \iota} \mathrm{len}(F_i)$ of an
indexed finite family of cyclic sequences (Definition 1.2). -/
def totalCyclicLength {ι α : Type*} [Fintype ι] (F : ι → List α) : ℕ :=
  ∑ i : ι, (F i).length

/-- Definitional unfolding of `totalCyclicLength`. -/
theorem totalCyclicLength_def {ι α : Type*} [Fintype ι] (F : ι → List α) :
    totalCyclicLength F = ∑ i : ι, (F i).length := by
  rfl

/-- The number of components $D(\mathcal{F}) = |\iota|$ of an indexed finite family of cyclic
sequences (Definition 1.2). -/
def numComponents {ι α : Type*} [Fintype ι] (_F : ι → List α) : ℕ :=
  Fintype.card ι

/-- Definitional unfolding of `numComponents`. -/
theorem numComponents_def {ι α : Type*} [Fintype ι] (F : ι → List α) :
    numComponents F = Fintype.card ι := by
  rfl

/-- Example 1.3: the binary indexed family $\mathcal{F} = (A_0, A_1)$ with $A_0 = (0, 0, 1)$
and $A_1 = (0, 1, 1)$ over $\mathbb{Z}_2$. -/
def exampleCSC : Fin 2 → List (ZMod 2) :=
  ![[0, 0, 1], [0, 1, 1]]

/-- Evaluation of `exampleCSC` at `0`. -/
@[simp]
theorem exampleCSC_zero : exampleCSC 0 = [0, 0, 1] := by rfl

/-- Evaluation of `exampleCSC` at `1`. -/
@[simp]
theorem exampleCSC_one : exampleCSC 1 = [0, 1, 1] := by rfl

/-- Example 1.3: `exampleCSC` is a binary `(3, 1)`-CSC. -/
theorem isIndexedCSC_exampleCSC : IsIndexedCSC exampleCSC 3 1 := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun y ↦ ?_⟩
  have hdec : ∀ z : Fin 3 → ZMod 2,
      ∃ i : Fin 2, ∃ j : Fin (exampleCSC i).length,
        hammingDist z (InformationTheory.cyclicTuple (exampleCSC i) 3 j) ≤ 1 := by
    decide
  obtain ⟨i, j, hj⟩ := hdec y
  exact ⟨i, InformationTheory.cyclicTuple (exampleCSC i) 3 j, ⟨j, rfl⟩, hj⟩

/-- Example 1.3: `totalCyclicLength exampleCSC = 6`. -/
theorem totalCyclicLength_exampleCSC : totalCyclicLength exampleCSC = 6 := by
  decide

/-- Example 1.3: `numComponents exampleCSC = 2`. -/
theorem numComponents_exampleCSC : numComponents exampleCSC = 2 := by
  decide

end IndexedCSC

/-! ### Hamming-ball volume asymptotic (`eq:ball-asymptotic`) -/

section BallVolumeAsymptotic

private lemma pow_sub_pow_le_mul (a b R : ℕ) (hba : b ≤ a) :
    (a : ℝ) ^ R - (b : ℝ) ^ R ≤ (R : ℝ) * ((a : ℝ) - (b : ℝ)) * (a : ℝ) ^ (R - 1) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · have hsub : (a : ℝ) ^ R - (b : ℝ) ^ R =
        ((a : ℝ) - (b : ℝ)) * ∑ k ∈ Finset.range R, (a : ℝ) ^ k * (b : ℝ) ^ (R - 1 - k) := by
      rw [mul_comm, geom_sum₂_mul]
    rw [hsub]
    have hab : (0 : ℝ) ≤ (a : ℝ) - (b : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hba)
    have hsum : ∑ k ∈ Finset.range R, (a : ℝ) ^ k * (b : ℝ) ^ (R - 1 - k) ≤
        (R : ℝ) * (a : ℝ) ^ (R - 1) := by
      calc ∑ k ∈ Finset.range R, (a : ℝ) ^ k * (b : ℝ) ^ (R - 1 - k)
          ≤ ∑ k ∈ Finset.range R, (a : ℝ) ^ k * (a : ℝ) ^ (R - 1 - k) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg b) (Nat.cast_le.mpr hba) _) (by positivity)
        _ = ∑ _k ∈ Finset.range R, (a : ℝ) ^ (R - 1) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        _ = (R : ℝ) * (a : ℝ) ^ (R - 1) := by simp
    nlinarith

private lemma choose_mul_factorial_ge_sub_pow (n R : ℕ) (hn : R ≤ n) :
    ((n - R : ℕ) : ℝ) ^ R ≤ (n.choose R : ℝ) * (Nat.factorial R : ℝ) := by
  have hdesc : n.descFactorial R = n.choose R * Nat.factorial R := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  rw [← Nat.cast_mul, ← hdesc]
  have hnat : (n - R) ^ R ≤ n.descFactorial R := by
    rw [Nat.descFactorial_eq_prod_range]
    calc (n - R) ^ R
        = ∏ _k ∈ Finset.range R, (n - R) := by simp
      _ ≤ ∏ k ∈ Finset.range R, (n - k) :=
          Finset.prod_le_prod fun k hk ↦ by
            rw [Finset.mem_range] at hk; omega
  exact_mod_cast hnat

private lemma choose_mul_factorial_le_pow (n R : ℕ) :
    (n.choose R : ℝ) * (Nat.factorial R : ℝ) ≤ (n : ℝ) ^ R := by
  have hdesc : n.descFactorial R = n.choose R * Nat.factorial R := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  rw [← Nat.cast_mul, ← hdesc]
  have hnat : n.descFactorial R ≤ n ^ R := Nat.descFactorial_le_pow n R
  exact_mod_cast hnat

private lemma choose_le_pow_nat (n j : ℕ) : n.choose j ≤ n ^ j := by
  have h1 : n.choose j * Nat.factorial j = n.descFactorial j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have h2 : n.choose j ≤ n.choose j * Nat.factorial j :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
  exact h2.trans (h1.le.trans (Nat.descFactorial_le_pow n j))

/-- Equation (`eq:ball-asymptotic`): for fixed `q ≥ 2` and `R ≥ 1`,
$V_q(n, R) = \frac{(q - 1)^R}{R!} n^R + O_{q, R}(n^{R - 1})$ as $n \to \infty$. -/
theorem hammingBallVolume_asymptotic (q R : ℕ) (hq : 2 ≤ q) (hR : 1 ≤ R) :
    (fun n : ℕ ↦ (TauCeti.hammingBallVolume q n R : ℝ) -
      ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (R - 1)) := by
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hq_sub_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial R : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  refine Asymptotics.IsBigO.of_bound
    (((q : ℝ) - 1) ^ R * (R : ℝ) ^ 2 / (Nat.factorial R : ℝ) +
      ∑ j ∈ Finset.range R, ((q : ℝ) - 1) ^ j) ?_
  filter_upwards [Filter.eventually_ge_atTop (max R 1)] with n hn
  have hnR : R ≤ n := le_trans (le_max_left R 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right R 1) hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (a := (n : ℝ) ^ (R - 1)) (pow_nonneg (Nat.cast_nonneg n) (R - 1))]
  have hvol : (TauCeti.hammingBallVolume q n R : ℝ) =
      (n.choose R : ℝ) * ((q : ℝ) - 1) ^ R +
        ∑ j ∈ Finset.range R, (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j := by
    rw [TauCeti.hammingBallVolume_def, Finset.sum_range_succ, add_comm]
    push_cast
    simp [hq1]
  rw [hvol]
  have htop_abs :
      |(n.choose R : ℝ) * ((q : ℝ) - 1) ^ R -
        ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R| ≤
        ((q : ℝ) - 1) ^ R * (R : ℝ) ^ 2 / (Nat.factorial R : ℝ) * (n : ℝ) ^ (R - 1) := by
    have hlow := choose_mul_factorial_ge_sub_pow n R hnR
    have hhigh := choose_mul_factorial_le_pow n R
    have hdiff_nonneg : 0 ≤ (n : ℝ) ^ R / (Nat.factorial R : ℝ) - (n.choose R : ℝ) := by
      rw [sub_nonneg, le_div_iff₀ hfac_pos]
      exact hhigh
    have hdiff_le : (n : ℝ) ^ R / (Nat.factorial R : ℝ) - (n.choose R : ℝ) ≤
        (R : ℝ) ^ 2 / (Nat.factorial R : ℝ) * (n : ℝ) ^ (R - 1) := by
      have h1 : (n : ℝ) ^ R - (n.choose R : ℝ) * (Nat.factorial R : ℝ) ≤
          (n : ℝ) ^ R - ((n - R : ℕ) : ℝ) ^ R := by linarith
      have h2 := pow_sub_pow_le_mul n (n - R) R (Nat.sub_le n R)
      have hcast_sub : (n : ℝ) - ((n - R : ℕ) : ℝ) = (R : ℝ) := by
        rw [Nat.cast_sub hnR]; ring
      rw [hcast_sub] at h2
      have h3 : (n : ℝ) ^ R - (n.choose R : ℝ) * (Nat.factorial R : ℝ) ≤
          (R : ℝ) ^ 2 * (n : ℝ) ^ (R - 1) := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos]
      have : ((n : ℝ) ^ R / (Nat.factorial R : ℝ) - (n.choose R : ℝ)) * (Nat.factorial R : ℝ) =
          (n : ℝ) ^ R - (n.choose R : ℝ) * (Nat.factorial R : ℝ) := by
        field_simp [hfac_pos.ne']
      linarith
    have hfactor : (n.choose R : ℝ) * ((q : ℝ) - 1) ^ R -
        ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R =
        -(((q : ℝ) - 1) ^ R * ((n : ℝ) ^ R / (Nat.factorial R : ℝ) - (n.choose R : ℝ))) := by
      ring
    rw [hfactor, abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg hq_sub_nonneg R) hdiff_nonneg)]
    calc ((q : ℝ) - 1) ^ R * ((n : ℝ) ^ R / (Nat.factorial R : ℝ) - (n.choose R : ℝ))
        ≤ ((q : ℝ) - 1) ^ R * ((R : ℝ) ^ 2 / (Nat.factorial R : ℝ) * (n : ℝ) ^ (R - 1)) :=
          mul_le_mul_of_nonneg_left hdiff_le (pow_nonneg hq_sub_nonneg R)
      _ = ((q : ℝ) - 1) ^ R * (R : ℝ) ^ 2 / (Nat.factorial R : ℝ) * (n : ℝ) ^ (R - 1) := by ring
  have htail_nonneg :
      0 ≤ ∑ j ∈ Finset.range R, (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_sub_nonneg j)
  have htail_le :
      ∑ j ∈ Finset.range R, (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j ≤
        (∑ j ∈ Finset.range R, ((q : ℝ) - 1) ^ j) * (n : ℝ) ^ (R - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hch : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast choose_le_pow_nat n j
    have hpow : (n : ℝ) ^ j ≤ (n : ℝ) ^ (R - 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hn1) (by omega)
    have hq_nonneg : (0 : ℝ) ≤ ((q : ℝ) - 1) ^ j := pow_nonneg hq_sub_nonneg j
    nlinarith
  have htri :
      |(n.choose R : ℝ) * ((q : ℝ) - 1) ^ R +
        (∑ j ∈ Finset.range R, (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j) -
        ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R| ≤
        |(n.choose R : ℝ) * ((q : ℝ) - 1) ^ R -
          ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R| +
        |∑ j ∈ Finset.range R, (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j| := by
    have heq : (n.choose R : ℝ) * ((q : ℝ) - 1) ^ R +
        (∑ j ∈ Finset.range R, (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j) -
        ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R =
        ((n.choose R : ℝ) * ((q : ℝ) - 1) ^ R -
          ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R) +
        (∑ j ∈ Finset.range R, (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j) := by ring
    rw [heq]
    exact abs_add_le _ _
  rw [abs_of_nonneg htail_nonneg] at htri
  nlinarith

/-- For fixed `q ≥ 2` and `R ≥ 1`, the ratio
$V_q(n, R) / \bigl(\frac{(q - 1)^R}{R!} n^R\bigr)$ tends to `1` as $n \to \infty$. -/
theorem tendsto_hammingBallVolume_div (q R : ℕ) (hq : 2 ≤ q) (hR : 1 ≤ R) :
    Filter.Tendsto
      (fun n : ℕ ↦ (TauCeti.hammingBallVolume q n R : ℝ) /
        (((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R))
      Filter.atTop (nhds 1) := by
  have hc_pos : 0 < ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_pos (pow_pos (by linarith) R) (Nat.cast_pos.mpr (Nat.factorial_pos R))
  obtain ⟨C, hC⟩ := (hammingBallVolume_asymptotic q R hq hR).bound
  have herr : Filter.Tendsto
      (fun n : ℕ ↦ ((TauCeti.hammingBallVolume q n R : ℝ) -
        ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R) /
        (((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_
      (show Filter.Tendsto (fun n : ℕ ↦ (C / (((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ))) *
          ((n : ℝ)⁻¹)) Filter.atTop (nhds 0) by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (C / (((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ))))
    filter_upwards [hC, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hden_pos : 0 < ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R :=
      mul_pos hc_pos (pow_pos hn_pos R)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (a := (n : ℝ) ^ (R - 1)) (pow_nonneg (Nat.cast_nonneg n) (R - 1))] at hn
    have hpow_eq : (n : ℝ) ^ R = (n : ℝ) ^ (R - 1) * (n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hR]
    calc |(TauCeti.hammingBallVolume q n R : ℝ) -
            ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R| /
            (((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R)
        ≤ (C * (n : ℝ) ^ (R - 1)) /
            (((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R) :=
          div_le_div_of_nonneg_right hn hden_pos.le
      _ = C / (((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ)) * (n : ℝ)⁻¹ := by
          rw [hpow_eq]
          have h1 : (n : ℝ) ^ (R - 1) ≠ 0 := (pow_pos hn_pos (R - 1)).ne'
          field_simp [hc_pos.ne', hn_pos.ne', h1]
  have h1 : Filter.Tendsto
      (fun n : ℕ ↦ 1 + ((TauCeti.hammingBallVolume q n R : ℝ) -
        ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R) /
        (((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R))
      Filter.atTop (nhds 1) := by
    simpa using herr.const_add 1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hden : ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ) * (n : ℝ) ^ R ≠ 0 :=
    (mul_pos hc_pos (pow_pos (Nat.cast_pos.mpr hn1) R)).ne'
  rw [one_add_div hden, add_sub_cancel]

end BallVolumeAsymptotic

/-! ### Linearisation and concatenation (Lemma 3.3, `lem:concatenation`) -/

section Concatenation

private lemma contiguousTuples_subset_cyclicTuples {α : Type*} {S : List α} (hS : S ≠ []) (n : ℕ) :
    InformationTheory.contiguousTuples S n ⊆ InformationTheory.cyclicTuples S n := by
  have hpref : S <+: (List.replicate 1 S).flatten := by simp
  exact InformationTheory.contiguousTuples_subset_cyclicTuples_of_isPrefix_replicate hS 1 hpref n

private lemma contiguousTuples_subset_of_isInfix {α : Type*} {b S : List α} (h : b <:+: S)
    (n : ℕ) : InformationTheory.contiguousTuples b n ⊆ InformationTheory.contiguousTuples S n := by
  rintro w ⟨i, hi, rfl⟩
  obtain ⟨l, r, rfl⟩ := h
  refine ⟨l.length + i, by simp only [List.length_append]; omega, funext fun j ↦ ?_⟩
  simp only [InformationTheory.contiguousTuple_apply]
  have h1 : l.length + i + j.1 = l.length + (i + j.1) := by omega
  have h2 : i + j.1 < b.length := by omega
  symm
  calc (l ++ b ++ r)[l.length + i + j.1]'(by simp only [List.length_append]; omega)
      = (l ++ b)[l.length + i + j.1]'(by simp only [List.length_append]; omega) :=
        List.getElem_append_left (by simp only [List.length_append]; omega)
    _ = (l ++ b)[l.length + (i + j.1)]'(by simp only [List.length_append]; omega) := by
        congr 1
    _ = b[i + j.1]'h2 := by rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp

private lemma isInfix_flatten_of_mem {α : Type*} :
    ∀ {L : List (List α)} {b : List α}, b ∈ L → b <:+: L.flatten
  | [], _, h => absurd h (List.not_mem_nil)
  | a :: rest, b, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact ⟨[], rest.flatten, by simp⟩
    · obtain ⟨l, r, hlr⟩ := isInfix_flatten_of_mem hmem
      exact ⟨a ++ l, r, by simp [hlr, List.append_assoc]⟩

/-- Lemma 3.3 (`lem:concatenation`): every `(n, R)`-CSC $\mathcal{F}$ (for `n ≥ 1` over a nonempty
finite alphabet `α`) can be linearised and concatenated into a single `(n, R)`-covering sequence
of length equal to $Q(\mathcal{F}) + (n - 1) D(\mathcal{F})$. -/
theorem exists_isCoveringSequence_length_eq_of_isIndexedCSC {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
    {F : ι → List α} {n R : ℕ} (hn : 1 ≤ n) (hF : IsIndexedCSC F n R) :
    ∃ S : List α, InformationTheory.IsCoveringSequence S n R ∧
      S.length = totalCyclicLength F + (n - 1) * numComponents F := by
  have hne_ι : Nonempty ι := by
    obtain ⟨a⟩ := ‹Nonempty α›
    obtain ⟨i, _⟩ := hF.2 (fun _ ↦ a)
    exact ⟨i⟩
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let block : Fin (Fintype.card ι) → List α := fun j ↦
    InformationTheory.extendedWord (F (e j)) (F (e j)).length n
      (List.length_pos_of_ne_nil (hF.1 (e j))) le_rfl
  let blocks : List (List α) := List.ofFn block
  let S : List α := blocks.flatten
  have hlen_block : ∀ j : Fin (Fintype.card ι), (block j).length = (F (e j)).length + (n - 1) := by
    intro j
    have hpos : 0 < (F (e j)).length := List.length_pos_of_ne_nil (hF.1 (e j))
    dsimp only [block]
    rw [InformationTheory.length_extendedWord]
    omega
  have hSlen : S.length = totalCyclicLength F + (n - 1) * numComponents F := by
    dsimp only [S, blocks]
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    calc ∑ j : Fin (Fintype.card ι), (block j).length
        = ∑ j : Fin (Fintype.card ι), ((F (e j)).length + (n - 1)) :=
          Finset.sum_congr rfl fun j _ ↦ hlen_block j
      _ = (∑ j : Fin (Fintype.card ι), (F (e j)).length) +
            ∑ _j : Fin (Fintype.card ι), (n - 1) := Finset.sum_add_distrib
      _ = (∑ i : ι, (F i).length) + Fintype.card ι * (n - 1) := by
          rw [Equiv.sum_comp e (fun i ↦ (F i).length)]
          simp
      _ = totalCyclicLength F + (n - 1) * numComponents F := by
          rw [totalCyclicLength_def, numComponents_def, Nat.mul_comm]
  have hSne : S ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [hSlen]
    obtain ⟨i₀⟩ := hne_ι
    have hpos : 0 < (F i₀).length := List.length_pos_of_ne_nil (hF.1 i₀)
    have hle : (F i₀).length ≤ totalCyclicLength F := by
      rw [totalCyclicLength_def]
      exact Finset.single_le_sum (f := fun i ↦ (F i).length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    omega
  refine ⟨S, (InformationTheory.isCoveringSequence_iff).mpr ⟨hSne, fun y ↦ ?_⟩, hSlen⟩
  obtain ⟨i, w, hw, hdist⟩ := hF.2 y
  let j : Fin (Fintype.card ι) := e.symm i
  have hej : e j = i := e.apply_symm_apply i
  have hw_block : w ∈ InformationTheory.contiguousTuples (block j) n := by
    have hper := InformationTheory.hasPeriod_length (hF.1 (e j))
    have hsub := InformationTheory.cyclicTuples_subset_contiguousTuples_extendedWord hper le_rfl hn
    exact hsub (hej ▸ hw)
  have hblock_mem : block j ∈ blocks := List.mem_ofFn.mpr ⟨j, rfl⟩
  have hw_S : w ∈ InformationTheory.cyclicTuples S n :=
    contiguousTuples_subset_cyclicTuples hSne n
      (contiguousTuples_subset_of_isInfix (isInfix_flatten_of_mem hblock_mem) n hw_block)
  exact ⟨w, hw_S, hdist⟩

/-- Lemma 3.3 (`lem:concatenation`): every `(n, R)`-CSC $\mathcal{F}$ (for `n ≥ 1`) yields a single
`(n, R)`-covering sequence of length at most $Q(\mathcal{F}) + (n - 1) D(\mathcal{F})$. -/
theorem exists_isCoveringSequence_of_isIndexedCSC {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
    {F : ι → List α} {n R : ℕ} (hn : 1 ≤ n) (hF : IsIndexedCSC F n R) :
    ∃ S : List α, InformationTheory.IsCoveringSequence S n R ∧
      S.length ≤ totalCyclicLength F + (n - 1) * numComponents F := by
  obtain ⟨S, hS, hlen⟩ := exists_isCoveringSequence_length_eq_of_isIndexedCSC hn hF
  exact ⟨S, hS, hlen.le⟩

/-- Corollary of Lemma 3.3 (`lem:concatenation`): for any `(n, R)`-CSC $\mathcal{F}$ over `ZMod q`
(`[NeZero q]`, `n ≥ 1`), $\mathcal{L}_q(n, R) \le Q(\mathcal{F}) + (n - 1) D(\mathcal{F})$. -/
theorem coveringSequenceMinLength_le_of_isIndexedCSC {ι : Type*} [Fintype ι]
    {q n R : ℕ} [NeZero q] (hn : 1 ≤ n) {F : ι → List (ZMod q)} (hF : IsIndexedCSC F n R) :
    coveringSequenceMinLength q n R ≤ totalCyclicLength F + (n - 1) * numComponents F := by
  obtain ⟨S, hS, hlen⟩ := exists_isCoveringSequence_of_isIndexedCSC hn hF
  exact (coveringSequenceMinLength_le hS).trans hlen

end Concatenation

end Papers.arxiv_2606_29236
