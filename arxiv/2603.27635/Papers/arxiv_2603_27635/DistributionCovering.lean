module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea Catalina Chitu, Gabriela Ileana
   Sebe, Dan Lascu, "Sharp Hausdorff Dimension Bounds for Sets with Bounded and Growing Digits
   in $N$-expansions", arXiv:2603.27635, https://arxiv.org/abs/2603.27635. Original paper
   Copyright © 2026 Andreea Catalina Chitu, Gabriela Ileana Sebe, Dan Lascu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import PaperLib.Dynamics.IntervalMap.AffineCantorSet
public import Papers.arxiv_2603_27635.FundamentalIntervals

import PaperLib.MeasureTheory.Geometric.SymbolicFrostman
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Tactic.Positivity

/-!
# Mass Distribution Principle and Covering Argument for $N$-Expansions

This module formalizes Section 4.1 of `arXiv:2603.27635`:

- The classical **Mass Distribution Principle** (unnumbered theorem at lines 424–430)
  on any Borel extended metric space and specialized to `EuclideanSpace ℝ (Fin d)`.
- **Lemma 4.1**: mass distribution lower bound for
  `digitRangeSet N A B` and `boundedDigitsSet N M` via a Borel probability measure constructed as
  the pushforward of a weak cluster point on symbolic space and bounded on arbitrary small sets
  using a branch-wise Moran stopping cutset.
- **Lemma 4.2**: covering upper bound for `boundedDigitsSet N M` and
  `digitRangeSet N A B`.
- Compiling counterexamples to the two proof-level gaps in Section 4.1 (single uniform order `n`
  in the proof of Lemma 4.1 and the `N^{-n} → 0` decay step in the proof of Lemma 4.2 at `N = 1`).

## Main declarations

- `mass_distribution_principle`, `mass_distribution_principle_euclidean`
- `le_dimH_digitRangeSet_of_sum_rpow_ge`, `le_dimH_boundedDigitsSet_of_sum_rpow_ge`
- `dimH_boundedDigitsSet_le_of_sum_rpow_le`, `dimH_digitRangeSet_le_of_sum_rpow_le`
- `not_exists_uniform_order_diam_split`, `not_tendsto_inv_pow_one`

## Source correspondence

- Section 4.1, Theorem (Mass Distribution Principle, lines 424–430):
  `mass_distribution_principle`, `mass_distribution_principle_euclidean`.
- Section 4.1, Lemma 4.1 (`\label{lem:mass-distribution}`, lines 434–521):
  `le_dimH_boundedDigitsSet_of_sum_rpow_ge`, `le_dimH_digitRangeSet_of_sum_rpow_ge`.
- Section 4.1, Lemma 4.2 (`\label{lem:covering}`, lines 523–590):
  `dimH_boundedDigitsSet_le_of_sum_rpow_le`, `dimH_digitRangeSet_le_of_sum_rpow_le`.

## Formalization Notes

See `README.md#formalization-notes` (Section 4.1, lines 487–491 and line 585):
`not_exists_uniform_order_diam_split` and `not_tendsto_inv_pow_one` document the two proof-step
discrepancies, repaired via a branch-wise Moran stopping cutset and uniform `2^{-(n-1)}` decay.
-/

public section

namespace Papers.arxiv_2603_27635

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Classical Mass Distribution Principle -/

/-- Classical Mass Distribution Principle on any Borel extended metric space: if `μ` is a
probability measure supported on `E` (i.e. `μ Eᶜ = 0`) and `μ U ≤ c * (ediam U) ^ s` for all
sets `U` with `ediam U ≤ δ` (`c > 0`, `δ > 0`, `s ≥ 0`), then `ENNReal.ofReal s ≤ dimH E`. -/
theorem mass_distribution_principle {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set X} {μ : Measure X} [IsProbabilityMeasure μ] (hsupp : μ Eᶜ = 0)
    {s c δ : ℝ} (hs : 0 ≤ s) (hc : 0 < c) (hδ : 0 < δ)
    (hbound : ∀ U : Set X, Metric.ediam U ≤ ENNReal.ofReal δ →
      μ U ≤ ENNReal.ofReal c * Metric.ediam U ^ s) :
    ENNReal.ofReal s ≤ dimH E := by
  have hμE : μ E ≠ 0 := by
    have h1 : μ E = 1 := by
      have hadd : μ E + μ Eᶜ = μ Set.univ := by
        have hle : μ Set.univ ≤ μ E + μ Eᶜ := by
          simpa [Set.union_compl_self] using measure_union_le (μ := μ) E Eᶜ
        have hge : μ E + μ Eᶜ ≤ μ Set.univ := by
          rw [hsupp, add_zero]; exact measure_mono (Set.subset_univ E)
        exact le_antisymm hge hle
      rw [hsupp, add_zero, measure_univ] at hadd
      exact hadd
    simp [h1]
  let C : ℝ≥0 := Real.toNNReal c
  have hC_ne : C ≠ 0 := by
    intro h0
    have : c ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith
  have hC_coe : (C : ℝ≥0∞) = ENNReal.ofReal c := by
    simp [C, ENNReal.ofReal]
  exact Dynamics.le_dimH_of_forall_ediam_le hs μ hμE hC_ne (ENNReal.ofReal_pos.mpr hδ)
    fun U hU ↦ by rw [hC_coe]; exact hbound U hU

/-- Euclidean specialization of the Mass Distribution Principle on `ℝ^d` (`EuclideanSpace`). -/
theorem mass_distribution_principle_euclidean {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    {E : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hsupp : μ Eᶜ = 0)
    {s c δ : ℝ} (hs : 0 ≤ s) (hc : 0 < c) (hδ : 0 < δ)
    (hbound : ∀ U : Set (EuclideanSpace ℝ (Fin d)), Metric.ediam U ≤ ENNReal.ofReal δ →
      μ U ≤ ENNReal.ofReal c * Metric.ediam U ^ s) :
    ENNReal.ofReal s ≤ dimH E :=
  mass_distribution_principle hsupp hs hc hδ hbound

/-! ### Symbolic mass distribution on `[A, B]^ℕ` (Lemma 4.1) -/

private abbrev DigitSym (A B : ℕ) := Fin (B - A + 1)

private def symToDigit (A B : ℕ) (a : DigitSym A B) : ℕ := A + a.1

private def wordToFin {A B : ℕ} (w : List (DigitSym A B)) : Fin w.length → ℕ :=
  fun i ↦ symToDigit A B (w[i.1]'i.2)

private lemma symToDigit_mem {A B : ℕ} (hAB : A ≤ B) (a : DigitSym A B) :
    A ≤ symToDigit A B a ∧ symToDigit A B a ≤ B := by
  dsimp [symToDigit]
  omega

private lemma wordToFin_ge {N A B : ℕ} (hNA : N ≤ A) (w : List (DigitSym A B)) :
    ∀ i : Fin w.length, N ≤ wordToFin w i := fun i ↦ by
  dsimp [wordToFin, symToDigit]
  omega

private lemma wordToFin_concat {A B : ℕ} (w : List (DigitSym A B)) (a : DigitSym A B)
    (i : Fin (w ++ [a]).length) :
    wordToFin (w ++ [a]) i =
      (Fin.snoc (wordToFin w) (symToDigit A B a) : Fin (w.length + 1) → ℕ)
        ⟨i.1, by simpa using i.2⟩ := by
  dsimp [wordToFin]
  by_cases hi : i.1 < w.length
  · have h1 : (w ++ [a])[i.1]'i.2 = w[i.1]'hi := List.getElem_append_left hi
    have h2 : (⟨i.1, by simpa using i.2⟩ : Fin (w.length + 1)) =
        (⟨i.1, hi⟩ : Fin w.length).castSucc := by ext; rfl
    rw [h1, h2, Fin.snoc_castSucc]
    rfl
  · have heq : i.1 = w.length := by
      have hlt : i.1 < w.length + 1 := by simpa using i.2
      omega
    have h1 : (w ++ [a])[i.1]'i.2 = a := by simp [heq]
    have h2 : (⟨i.1, by simpa using i.2⟩ : Fin (w.length + 1)) = Fin.last w.length := by
      ext; exact heq
    rw [h1, h2, Fin.snoc_last]

private lemma fundamentalInterval_wordToFin_concat {N A B : ℕ} (w : List (DigitSym A B))
    (a : DigitSym A B) :
    fundamentalInterval N (wordToFin (w ++ [a])) =
      fundamentalInterval N (Fin.snoc (wordToFin w) (symToDigit A B a)) := by
  ext x
  simp only [mem_fundamentalInterval_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun j ↦ ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i ↦ ?_⟩⟩
  · have hj : j.1 < (w ++ [a]).length := by simpa using j.2
    have h := h3 ⟨j.1, hj⟩
    rw [wordToFin_concat] at h
    exact h
  · have h := h3 ⟨i.1, by simpa using i.2⟩
    rw [wordToFin_concat]
    exact h

private noncomputable def symCoding (N A B : ℕ) (ω : ℕ → DigitSym A B) : ℝ :=
  digitSeqToReal N (fun i ↦ symToDigit A B (ω i))

private lemma continuous_symCoding {N A B : ℕ} (hN : 1 ≤ N) (hNA : N ≤ A) :
    Continuous (symCoding N A B) := by
  refine Dynamics.continuous_of_dist_le_mul_pow (L₀ := 2) (r := (2 : ℝ)⁻¹)
    (by norm_num) (by norm_num) fun α β n hagree ↦ ?_
  cases n with
  | zero =>
    have h1 := (digitSeqToReal_spec hN (ω := fun i ↦ symToDigit A B (α i))
      (fun i ↦ by dsimp [symToDigit]; omega)).1
    have h2 := (digitSeqToReal_spec hN (ω := fun i ↦ symToDigit A B (β i))
      (fun i ↦ by dsimp [symToDigit]; omega)).1
    rw [pow_zero, mul_one, Real.dist_eq, symCoding, symCoding]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  | succ m =>
    have hdist := dist_digitSeqToReal_le hN (Nat.succ_pos m)
      (ω₁ := fun i ↦ symToDigit A B (α i)) (ω₂ := fun i ↦ symToDigit A B (β i))
      (fun i ↦ by dsimp [symToDigit]; omega) (fun i ↦ by dsimp [symToDigit]; omega)
      (fun i hi ↦ congrArg (symToDigit A B) (hagree i hi))
    have heq : ((2 : ℝ)⁻¹) ^ m = 2 * ((2 : ℝ)⁻¹) ^ (m + 1) := by rw [pow_succ']; ring
    simpa [symCoding, heq] using hdist

private lemma symCoding_mem_digitRangeSet {N A B : ℕ} (hN : 1 ≤ N) (hNA : N ≤ A) (hAB : A ≤ B)
    (ω : ℕ → DigitSym A B) : symCoding N A B ω ∈ digitRangeSet N A B := by
  obtain ⟨hx01, hirr, hdig⟩ := digitSeqToReal_spec hN (ω := fun i ↦ symToDigit A B (ω i))
    (fun i ↦ by dsimp [symToDigit]; omega)
  refine mem_digitRangeSet_iff.mpr ⟨hx01, hirr, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp only [symCoding]
  rw [hdig k]
  exact symToDigit_mem hAB (ω k)

private lemma symCoding_mem_wordCylinder_iff {N A B : ℕ} (hN : 1 ≤ N) (hNA : N ≤ A)
    {w : List (DigitSym A B)} {ω : ℕ → DigitSym A B} :
    ω ∈ PiNat.wordCylinder w ↔
      symCoding N A B ω ∈ fundamentalInterval N (wordToFin w) := by
  obtain ⟨hx01, hirr, hdig⟩ := digitSeqToReal_spec hN (ω := fun i ↦ symToDigit A B (ω i))
    (fun i ↦ by dsimp [symToDigit]; omega)
  rw [PiNat.mem_wordCylinder_iff, mem_fundamentalInterval_iff]
  constructor
  · intro h
    refine ⟨hx01, hirr, fun i ↦ ?_⟩
    rw [symCoding, hdig i.1]
    dsimp [wordToFin]
    rw [h i.1 i.2]
  · rintro ⟨-, -, h⟩ i hi
    have h1 := h ⟨i, hi⟩
    rw [symCoding, hdig i] at h1
    dsimp [wordToFin, symToDigit] at h1
    ext; omega

private noncomputable def cylMass (N A B : ℕ) (s : ℝ) : List (DigitSym A B) → ℝ
  | [] => 1
  | a :: w =>
    let w' := (a :: w).dropLast
    let last := (a :: w).getLast (List.cons_ne_nil a w)
    cylMass N A B s w' *
      (Metric.diam (fundamentalInterval N (wordToFin (w' ++ [last]))) ^ s /
        ∑ b : DigitSym A B, Metric.diam (fundamentalInterval N (wordToFin (w' ++ [b]))) ^ s)
termination_by l => l.length
decreasing_by
  simp

private lemma cylMass_nil (N A B : ℕ) (s : ℝ) : cylMass N A B s [] = 1 := by
  rw [cylMass]

private lemma cylMass_concat (N A B : ℕ) (s : ℝ) (w : List (DigitSym A B)) (a : DigitSym A B) :
    cylMass N A B s (w ++ [a]) =
      cylMass N A B s w *
        (Metric.diam (fundamentalInterval N (wordToFin (w ++ [a]))) ^ s /
          ∑ b : DigitSym A B, Metric.diam (fundamentalInterval N (wordToFin (w ++ [b]))) ^ s) := by
  cases h : w ++ [a] with
  | nil => exact absurd h (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a []))
  | cons x xs =>
    rw [cylMass]
    have hdrop : (x :: xs).dropLast = w := by rw [← h]; exact List.dropLast_concat
    have hlast : (x :: xs).getLast (List.cons_ne_nil x xs) = a := by
      simp only [← h, List.getLast_append_singleton]
    rw [hdrop, hlast, h]

private lemma cylMass_nonneg {N A B : ℕ} {s : ℝ} (w : List (DigitSym A B)) :
    0 ≤ cylMass N A B s w := by
  induction w using List.reverseRecOn with
  | nil => rw [cylMass_nil]; exact zero_le_one
  | append_singleton w a ih =>
    rw [cylMass_concat]
    refine mul_nonneg ih (div_nonneg ?_ ?_)
    · exact Real.rpow_nonneg Metric.diam_nonneg s
    · exact Finset.sum_nonneg fun b _ ↦ Real.rpow_nonneg Metric.diam_nonneg s

private lemma cylMass_sum_children {N A B : ℕ} (hN : 1 ≤ N) (hNA : N ≤ A) {s : ℝ}
    (w : List (DigitSym A B)) :
    ∑ a : DigitSym A B, cylMass N A B s (w ++ [a]) = cylMass N A B s w := by
  simp_rw [cylMass_concat, ← Finset.mul_sum, ← Finset.sum_div]
  have hsum_pos : 0 < ∑ b : DigitSym A B,
      Metric.diam (fundamentalInterval N (wordToFin (w ++ [b]))) ^ s := by
    refine Finset.sum_pos (fun b _ ↦ Real.rpow_pos_of_pos
      (diam_fundamentalInterval_pos hN (wordToFin_ge hNA (w ++ [b]))) s) Finset.univ_nonempty
  rw [div_self hsum_pos.ne', mul_one]

private lemma cylMass_le_diam_rpow {N A B : ℕ} (hN : 1 ≤ N) (hNA : N ≤ A) (hAB : A ≤ B) {s : ℝ}
    (hcond : ∀ (n : ℕ) (w : Fin n → ℕ), (∀ i, A ≤ w i ∧ w i ≤ B) →
      Metric.diam (fundamentalInterval N w) ^ s ≤
        ∑ k ∈ Finset.Icc A B, Metric.diam (fundamentalInterval N (Fin.snoc w k)) ^ s)
    (w : List (DigitSym A B)) :
    cylMass N A B s w ≤ Metric.diam (fundamentalInterval N (wordToFin w)) ^ s := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [cylMass_nil]
    have h0 : Metric.diam (fundamentalInterval N (wordToFin ([] : List (DigitSym A B)))) = 1 :=
      diam_fundamentalInterval_zero hN (wordToFin ([] : List (DigitSym A B)))
    rw [h0, Real.one_rpow]
  | append_singleton w a ih =>
    rw [cylMass_concat]
    have hsum_eq : ∑ b : DigitSym A B,
        Metric.diam (fundamentalInterval N (wordToFin (w ++ [b]))) ^ s =
        ∑ k ∈ Finset.Icc A B,
          Metric.diam (fundamentalInterval N (Fin.snoc (wordToFin w) k)) ^ s := by
      refine Finset.sum_bij (fun (b : DigitSym A B) _ ↦ symToDigit A B b) ?_ ?_ ?_ ?_
      · intro b _; rw [Finset.mem_Icc]; exact symToDigit_mem hAB b
      · intro b₁ _ b₂ _ heq; ext; dsimp [symToDigit] at heq; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨⟨k - A, by omega⟩, Finset.mem_univ _, by dsimp [symToDigit]; omega⟩
      · intro b _
        rw [fundamentalInterval_wordToFin_concat]
    have hge : Metric.diam (fundamentalInterval N (wordToFin w)) ^ s ≤
        ∑ b : DigitSym A B, Metric.diam (fundamentalInterval N (wordToFin (w ++ [b]))) ^ s := by
      rw [hsum_eq]
      exact hcond w.length (wordToFin w) fun i ↦ symToDigit_mem hAB _
    have hdp : 0 < Metric.diam (fundamentalInterval N (wordToFin w)) ^ s :=
      Real.rpow_pos_of_pos (diam_fundamentalInterval_pos hN (wordToFin_ge hNA w)) s
    have hsum_pos : 0 < ∑ b : DigitSym A B,
        Metric.diam (fundamentalInterval N (wordToFin (w ++ [b]))) ^ s := lt_of_lt_of_le hdp hge
    have ha_nn : 0 ≤ Metric.diam (fundamentalInterval N (wordToFin (w ++ [a]))) ^ s :=
      Real.rpow_nonneg Metric.diam_nonneg s
    calc cylMass N A B s w *
            (Metric.diam (fundamentalInterval N (wordToFin (w ++ [a]))) ^ s /
              ∑ b : DigitSym A B, Metric.diam (fundamentalInterval N (wordToFin (w ++ [b]))) ^ s)
        ≤ Metric.diam (fundamentalInterval N (wordToFin w)) ^ s *
            (Metric.diam (fundamentalInterval N (wordToFin (w ++ [a]))) ^ s /
              ∑ b : DigitSym A B, Metric.diam (fundamentalInterval N (wordToFin (w ++ [b]))) ^ s) :=
          mul_le_mul_of_nonneg_right ih (div_nonneg ha_nn hsum_pos.le)
      _ ≤ Metric.diam (fundamentalInterval N (wordToFin w)) ^ s *
            (Metric.diam (fundamentalInterval N (wordToFin (w ++ [a]))) ^ s /
              Metric.diam (fundamentalInterval N (wordToFin w)) ^ s) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ha_nn hdp hge) hdp.le
      _ = Metric.diam (fundamentalInterval N (wordToFin (w ++ [a]))) ^ s :=
          mul_div_cancel₀ _ hdp.ne'

private def prefixList {α : Type*} (ω : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n ↦ ω i.1

private def padWord {A B : ℕ} (w : List (DigitSym A B)) : ℕ → DigitSym A B :=
  fun i ↦ if h : i < w.length then w[i]'h else ⟨0, Nat.succ_pos _⟩

private lemma padWord_mem_wordCylinder {A B : ℕ} (w : List (DigitSym A B)) :
    padWord w ∈ PiNat.wordCylinder w := by
  rw [PiNat.mem_wordCylinder_iff]
  intro i hi
  simp [padWord, hi]

private lemma sum_finWords_cylMass {N A B : ℕ} (hN : 1 ≤ N) (hNA : N ≤ A) (s : ℝ) :
    ∀ n : ℕ, ∑ u : Fin n → DigitSym A B, cylMass N A B s (List.ofFn u) = 1
  | 0 => by
    have huniq : (Finset.univ : Finset (Fin 0 → DigitSym A B)) = {Fin.elim0} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim u Fin.elim0
    rw [huniq, Finset.sum_singleton]
    have hnil : List.ofFn (Fin.elim0 : Fin 0 → DigitSym A B) = [] := by simp
    rw [hnil, cylMass_nil]
  | n + 1 => by
    let hequiv : (Fin (n + 1) → DigitSym A B) ≃ (Fin n → DigitSym A B) × DigitSym A B :=
      { toFun := fun u ↦ (fun i ↦ u i.castSucc, u (Fin.last n))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun u ↦ by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨u, a⟩ ↦ by
          ext i <;> simp }
    rw [Fintype.sum_equiv hequiv _ (fun p ↦ cylMass N A B s (List.ofFn p.1 ++ [p.2])) fun u ↦ ?_]
    · rw [Fintype.sum_prod_type]
      simp_rw [cylMass_sum_children hN hNA]
      exact sum_finWords_cylMass hN hNA s n
    · congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        by_cases hin : i < n
        · rw [List.getElem_append_left (by simp [hin]), List.getElem_ofFn]
          rfl
        · have heq : i = n := by simp at hi1; omega
          subst heq
          rw [List.getElem_append_right (by simp)]
          simp [hequiv]; rfl

private lemma sum_finWords_prefix_cylMass {N A B : ℕ} (hN : 1 ≤ N) (hNA : N ≤ A) (s : ℝ)
    (w : List (DigitSym A B)) :
    ∀ m : ℕ, ∑ u : Fin m → DigitSym A B, cylMass N A B s (w ++ List.ofFn u) = cylMass N A B s w
  | 0 => by
    have huniq : (Finset.univ : Finset (Fin 0 → DigitSym A B)) = {Fin.elim0} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim u Fin.elim0
    rw [huniq, Finset.sum_singleton]
    simp
  | m + 1 => by
    let hequiv : (Fin (m + 1) → DigitSym A B) ≃ (Fin m → DigitSym A B) × DigitSym A B :=
      { toFun := fun u ↦ (fun i ↦ u i.castSucc, u (Fin.last m))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun u ↦ by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨u, a⟩ ↦ by
          ext i <;> simp }
    rw [Fintype.sum_equiv hequiv _ (fun p ↦ cylMass N A B s ((w ++ List.ofFn p.1) ++ [p.2]))
      fun u ↦ ?_]
    · rw [Fintype.sum_prod_type]
      simp_rw [cylMass_sum_children hN hNA]
      exact sum_finWords_prefix_cylMass hN hNA s w m
    · rw [List.append_assoc]
      congr 2
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        by_cases him : i < m
        · rw [List.getElem_append_left (by simp [him]), List.getElem_ofFn]
          rfl
        · have heq : i = m := by simp at hi1; omega
          subst heq
          rw [List.getElem_append_right (by simp)]
          simp [hequiv]; rfl

private lemma exists_symbolic_cylMass_measure {N A B : ℕ} (hN : 1 ≤ N) (hNA : N ≤ A) (s : ℝ) :
    ∃ ν : Measure (ℕ → DigitSym A B), IsProbabilityMeasure ν ∧
      ∀ w : List (DigitSym A B), ν (PiNat.wordCylinder w) ≤ ENNReal.ofReal (cylMass N A B s w) := by
  classical
  let μn : ℕ → Measure (ℕ → DigitSym A B) := fun n ↦
    ∑ u : Fin n → DigitSym A B,
      ENNReal.ofReal (cylMass N A B s (List.ofFn u)) • Measure.dirac (padWord (List.ofFn u))
  have hprob : ∀ n, IsProbabilityMeasure (μn n) := fun n ↦ by
    refine ⟨?_⟩
    have heval : μn n Set.univ =
        ∑ u : Fin n → DigitSym A B, ENNReal.ofReal (cylMass N A B s (List.ofFn u)) := by
      simp [μn]
    rw [heval, ← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ cylMass_nonneg _),
      sum_finWords_cylMass hN hNA s n, ENNReal.ofReal_one]
  obtain ⟨ν, hνprob, -, hνle⟩ := MeasureTheory.exists_probabilityMeasure_clusterPt_wordCylinder
    (A := DigitSym A B) isCompact_univ μn hprob (fun n ↦ by simp)
  refine ⟨ν, hνprob, fun w ↦ hνle w _ (Filter.eventually_atTop.mpr ⟨w.length, fun n hn ↦ ?_⟩)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hmeas_cyl : MeasurableSet (PiNat.wordCylinder w) :=
    (PiNat.isClopen_wordCylinder w).isOpen.measurableSet
  have hμn_eval : μn (w.length + m) (PiNat.wordCylinder w) =
      ∑ u : Fin (w.length + m) → DigitSym A B,
        ENNReal.ofReal (cylMass N A B s (List.ofFn u)) *
          (PiNat.wordCylinder w).indicator 1 (padWord (List.ofFn u)) := by
    simp [μn, Measure.dirac_apply' _ hmeas_cyl]
  rw [hμn_eval]
  have heq_set : ∀ u : Fin (w.length + m) → DigitSym A B,
      padWord (List.ofFn u) ∈ PiNat.wordCylinder w ↔
        ∀ i : Fin w.length, u ⟨i.1, by omega⟩ = w[i.1]'i.2 := fun u ↦ by
    rw [PiNat.mem_wordCylinder_iff]
    constructor
    · intro h i
      have hi := h i.1 i.2
      have hlt : i.1 < w.length + m := by omega
      dsimp only [padWord] at hi
      simp only [List.length_ofFn, hlt, ↓reduceDIte, List.getElem_ofFn] at hi
      exact hi
    · intro h i hi
      have hlt : i < w.length + m := by omega
      dsimp only [padWord]
      simp only [List.length_ofFn, hlt, ↓reduceDIte, List.getElem_ofFn]
      exact h ⟨i, hi⟩
  let embed : (Fin m → DigitSym A B) → (Fin (w.length + m) → DigitSym A B) :=
    fun v i ↦ if h : i.1 < w.length then w[i.1]'h else v ⟨i.1 - w.length, by omega⟩
  have hsum_le :
      (∑ u : Fin (w.length + m) → DigitSym A B,
        ENNReal.ofReal (cylMass N A B s (List.ofFn u)) *
          (PiNat.wordCylinder w).indicator 1 (padWord (List.ofFn u))) =
      ∑ v : Fin m → DigitSym A B,
        ENNReal.ofReal (cylMass N A B s (w ++ List.ofFn v)) := by
    rw [← Finset.sum_filter_of_ne (p := fun u ↦ padWord (List.ofFn u) ∈ PiNat.wordCylinder w)]
    · refine Finset.sum_bij (fun u hu ↦ fun j : Fin m ↦ u ⟨w.length + j.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (heq_set u₁).mp (Finset.mem_filter.mp hu₁).2
        have h2 := (heq_set u₂).mp (Finset.mem_filter.mp hu₂).2
        funext i
        by_cases hi : i.1 < w.length
        · exact (h1 ⟨i.1, hi⟩).trans (h2 ⟨i.1, hi⟩).symm
        · have h := congrFun heq ⟨i.1 - w.length, by omega⟩
          have hidx : (⟨w.length + (i.1 - w.length), by omega⟩ : Fin (w.length + m)) = i :=
            Fin.ext (by dsimp; omega)
          simpa [hidx] using h
      · intro v _
        refine ⟨embed v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heq_set _).mpr fun i ↦ ?_⟩, ?_⟩
        · simp [embed, i.2]
        · ext j
          have hnot : ¬ (w.length + j.1 < w.length) := by omega
          simp [embed, hnot]
      · intro u hu
        have h1 := (heq_set u).mp (Finset.mem_filter.mp hu).2
        rw [Set.indicator_of_mem (Finset.mem_filter.mp hu).2, Pi.one_apply, mul_one]
        congr 2
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          by_cases hi : i < w.length
          · rw [List.getElem_append_left hi, List.getElem_ofFn]
            exact h1 ⟨i, hi⟩
          · rw [List.getElem_append_right (by omega), List.getElem_ofFn, List.getElem_ofFn]
            have hi_lt : i < w.length + m := by simpa using hi1
            have hidx : (⟨w.length + (i - w.length), by omega⟩ : Fin (w.length + m)) =
                ⟨i, hi_lt⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]
    · intro u _ hne
      by_contra hnot
      exact hne (by simp [Set.indicator_of_notMem hnot])
  rw [hsum_le, ← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ cylMass_nonneg _),
    sum_finWords_prefix_cylMass hN hNA s w m]

/-- Branch-wise Moran stopping cutset for `digitRangeSet N A B`: every point of `U ∩ F_{A,B}`
falls in a finite prefix cylinder `w` with `η * |U| ≤ |I(w)| ≤ |U|` (where `η = N / (3 B^2)`),
and all such intersecting closed intervals lie within distance `|U|` of any fixed point of `U`,
forcing at most `3 / η` distinct pairwise-disjoint intervals to meet `U`. -/
private lemma moran_bound_digitRangeSet {N A B : ℕ} (hN : 1 ≤ N) (hNA : N ≤ A) (hAB : A ≤ B)
    {s : ℝ} (hs0 : 0 ≤ s) {ν : Measure (ℕ → DigitSym A B)}
    (hν : ∀ w : List (DigitSym A B),
      ν (PiNat.wordCylinder w) ≤
        ENNReal.ofReal (Metric.diam (fundamentalInterval N (wordToFin w)) ^ s))
    {U : Set ℝ} (hU_pos : 0 < Metric.ediam U)
    (hU_lt : Metric.ediam U < ENNReal.ofReal (N / (3 * (B : ℝ) ^ 2))) :
    (ν.map (symCoding N A B)) U ≤
      ENNReal.ofReal ((3 * (3 * (B : ℝ) ^ 2 / (N : ℝ)) + 2) * (Metric.ediam U).toReal ^ s) := by
  classical
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (hN.trans (hNA.trans hAB))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set η : ℝ := (N : ℝ) / (3 * (B : ℝ) ^ 2)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 := by
    have hNB : (N : ℝ) ≤ (B : ℝ) := by exact_mod_cast hNA.trans hAB
    have h1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (hN.trans (hNA.trans hAB))
    rw [div_le_one (by positivity)]
    nlinarith
  have hU_ne_top : Metric.ediam U ≠ ⊤ := (hU_lt.trans ENNReal.ofReal_lt_top).ne
  set d : ℝ := (Metric.ediam U).toReal
  have hd_pos : 0 < d := ENNReal.toReal_pos hU_pos.ne' hU_ne_top
  have hd_lt_η : d < η := by
    have := (ENNReal.toReal_lt_toReal hU_ne_top ENNReal.ofReal_ne_top).mpr hU_lt
    rwa [ENNReal.toReal_ofReal hη_pos.le] at this
  have hd_lt_one : d < 1 := lt_of_lt_of_le hd_lt_η hη_le
  -- Enclose U in the closed (hence measurable) interval J = [sInf U, sInf U + d] of diameter d.
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_iff_ediam_ne_top.mpr hU_ne_top
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · simp
  let uMin : ℝ := sInf U
  let J : Set ℝ := Set.Icc uMin (uMin + d)
  have hU_sub_J : U ⊆ J := fun y hy ↦ by
    refine ⟨csInf_le hU_bdd.bddBelow hy, ?_⟩
    have hle_all : ∀ z ∈ U, y - d ≤ z := fun z hz ↦ by
      have hed := Metric.edist_le_ediam_of_mem hy hz
      rw [edist_dist] at hed
      have hdist : dist y z ≤ d := by
        have := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hU_ne_top).mpr hed
        rwa [ENNReal.toReal_ofReal dist_nonneg] at this
      rw [Real.dist_eq] at hdist
      linarith [(abs_le.mp hdist).2]
    linarith [le_csInf hU_ne hle_all]
  have hdec_pref : ∀ (ω : ℕ → DigitSym A B) (m : ℕ),
      Metric.diam (fundamentalInterval N (wordToFin (prefixList ω (m + 1)))) ≤ ((2 : ℝ)⁻¹) ^ m := by
    intro ω m
    have hlen : (prefixList ω (m + 1)).length = m + 1 := by simp [prefixList]
    have hdec := diam_fundamentalInterval_le_inv_two_pow hN
      (by omega : 1 ≤ (prefixList ω (m + 1)).length)
      (w := wordToFin (prefixList ω (m + 1))) (wordToFin_ge hNA _)
    simpa [hlen] using hdec
  have hex_stop : ∀ ω : ℕ → DigitSym A B,
      ∃ n : ℕ, 1 ≤ n ∧ Metric.diam (fundamentalInterval N (wordToFin (prefixList ω n))) ≤ d := by
    intro ω
    have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hd_pos)).exists
    exact ⟨m + 1, Nat.succ_pos m, (hdec_pref ω m).trans hm.le⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ((2 : ℝ)⁻¹) ^ M < d := by
    have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (htend.eventually (gt_mem_nhds hd_pos)).exists
  let stopDepth (ω : ℕ → DigitSym A B) : ℕ := Nat.find (hex_stop ω)
  have hstop_spec : ∀ ω, 1 ≤ stopDepth ω ∧
      Metric.diam (fundamentalInterval N (wordToFin (prefixList ω (stopDepth ω)))) ≤ d :=
    fun ω ↦ Nat.find_spec (hex_stop ω)
  have hstop_le : ∀ ω, stopDepth ω ≤ M + 1 := fun ω ↦
    Nat.find_le ⟨Nat.succ_pos M, (hdec_pref ω M).trans hM.le⟩
  have hstop_lower : ∀ ω, η * d <
      Metric.diam (fundamentalInterval N (wordToFin (prefixList ω (stopDepth ω)))) := by
    intro ω
    have hge1 := (hstop_spec ω).1
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge1
    have hprev_gt : d < Metric.diam (fundamentalInterval N (wordToFin (prefixList ω m))) := by
      by_cases hm0 : m = 0
      · subst hm0
        have h0 : Metric.diam (fundamentalInterval N (wordToFin (prefixList ω 0))) = 1 :=
          diam_fundamentalInterval_zero hN _
        linarith
      · have hm_lt : m < Nat.find (hex_stop ω) := by change m < stopDepth ω; omega
        have hmin := Nat.find_min (hex_stop ω) hm_lt
        push Not at hmin
        exact hmin (by omega)
    have hpref : prefixList ω (m + 1) = prefixList ω m ++ [ω m] := by
      unfold prefixList
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        by_cases him : i < m
        · rw [List.getElem_append_left (by simp [him]), List.getElem_ofFn]
        · have heq : i = m := by simp at hi1; omega
          subst heq
          rw [List.getElem_append_right (by simp)]
          simp
    have hratio := (fundamentalInterval_diam_ratio_bounds hN (wordToFin_ge hNA (prefixList ω m))
      (k := symToDigit A B (ω m)) (by dsimp [symToDigit]; omega)).1
    rw [← fundamentalInterval_wordToFin_concat, ← hpref, ← hm] at hratio
    have hB_le : (symToDigit A B (ω m) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (symToDigit_mem hAB (ω m)).2
    have hsym_pos : (0 : ℝ) < (symToDigit A B (ω m) : ℝ) := by
      have : 1 ≤ symToDigit A B (ω m) := by dsimp [symToDigit]; omega
      exact_mod_cast this
    have hη_le_ratio : η ≤ (N : ℝ) / (3 * (symToDigit A B (ω m) : ℝ) ^ 2) := by
      dsimp [η]
      exact div_le_div_of_nonneg_left hN_pos.le (by positivity) (by nlinarith)
    have hdp := diam_fundamentalInterval_pos hN (wordToFin_ge hNA (prefixList ω m))
    have hmul := (le_div_iff₀ hdp).mp (hη_le_ratio.trans hratio)
    calc η * d < η * Metric.diam (fundamentalInterval N (wordToFin (prefixList ω m))) :=
          mul_lt_mul_of_pos_left hprev_gt hη_pos
      _ ≤ Metric.diam (fundamentalInterval N (wordToFin (prefixList ω (stopDepth ω)))) := hmul
  let f := symCoding N A B
  have hf_meas : Measurable f := (continuous_symCoding hN hNA).measurable
  have hmap_J : (ν.map f) U ≤ ν (f ⁻¹' J) := by
    calc (ν.map f) U ≤ (ν.map f) J := measure_mono hU_sub_J
      _ = ν (f ⁻¹' J) := Measure.map_apply hf_meas measurableSet_Icc
  let allWords : Finset (List (DigitSym A B)) :=
    (Finset.range (M + 2)).biUnion fun n ↦
      (Finset.univ : Finset (Fin n → DigitSym A B)).image List.ofFn
  let W : Finset (List (DigitSym A B)) :=
    allWords.filter fun w ↦ ∃ ω ∈ f ⁻¹' J, prefixList ω (stopDepth ω) = w
  have hcov : f ⁻¹' J ⊆ ⋃ w ∈ W, PiNat.wordCylinder w := by
    intro ω hω
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨?_, ω, hω, rfl⟩) ?_
    · refine Finset.mem_biUnion.mpr ⟨stopDepth ω,
        Finset.mem_range.mpr (by have := hstop_le ω; omega),
        Finset.mem_image.mpr ⟨fun i : Fin (stopDepth ω) ↦ ω i.1, Finset.mem_univ _, rfl⟩⟩
    · rw [PiNat.mem_wordCylinder_iff]
      intro i hi
      simp [prefixList]
  have hW_disj : Set.PairwiseDisjoint (W : Set (List (DigitSym A B)))
      (fun w ↦ fundamentalInterval N (wordToFin w)) := by
    intro w₁ hw₁ w₂ hw₂ hne_w
    obtain ⟨ω₁, -, rfl⟩ := (Finset.mem_filter.mp hw₁).2
    obtain ⟨ω₂, -, rfl⟩ := (Finset.mem_filter.mp hw₂).2
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (mem_fundamentalInterval_iff.mp hx₁).2.2
    have h2 := (mem_fundamentalInterval_iff.mp hx₂).2.2
    have hmin_eq : ∀ i < min (stopDepth ω₁) (stopDepth ω₂), ω₁ i = ω₂ i := by
      intro i hi
      have ha := h1 ⟨i, by simp [prefixList]; omega⟩
      have hb := h2 ⟨i, by simp [prefixList]; omega⟩
      dsimp [wordToFin, prefixList, symToDigit] at ha hb
      simp only [List.getElem_ofFn] at ha hb
      have hval : (ω₁ i).1 = (ω₂ i).1 := by omega
      exact Fin.ext hval
    have hdepth_eq : stopDepth ω₁ = stopDepth ω₂ := by
      rcases lt_trichotomy (stopDepth ω₁) (stopDepth ω₂) with hlt | heq | hgt
      · exfalso
        have hpref_eq : prefixList ω₂ (stopDepth ω₁) = prefixList ω₁ (stopDepth ω₁) := by
          apply List.ext_getElem
          · simp [prefixList]
          · intro i hi1 hi2
            simp only [prefixList, List.getElem_ofFn]
            have hi : i < stopDepth ω₁ := by simpa [prefixList] using hi1
            exact (hmin_eq i (lt_min hi (hi.trans hlt))).symm
        have hle2 : stopDepth ω₂ ≤ stopDepth ω₁ :=
          Nat.find_le ⟨(hstop_spec ω₁).1, hpref_eq ▸ (hstop_spec ω₁).2⟩
        omega
      · exact heq
      · exfalso
        have hpref_eq : prefixList ω₁ (stopDepth ω₂) = prefixList ω₂ (stopDepth ω₂) := by
          apply List.ext_getElem
          · simp [prefixList]
          · intro i hi1 hi2
            simp only [prefixList, List.getElem_ofFn]
            have hi : i < stopDepth ω₂ := by simpa [prefixList] using hi1
            exact hmin_eq i (lt_min (hi.trans hgt) hi)
        have hle1 : stopDepth ω₁ ≤ stopDepth ω₂ :=
          Nat.find_le ⟨(hstop_spec ω₂).1, hpref_eq ▸ (hstop_spec ω₂).2⟩
        omega
    apply hne_w
    apply List.ext_getElem
    · simp [prefixList, hdepth_eq]
    · intro i hi1 hi2
      simp only [prefixList, List.getElem_ofFn]
      exact hmin_eq i (by simp [prefixList] at hi1; omega)
  have hW_sub3 : ∀ w ∈ W, fundamentalInterval N (wordToFin w) ⊆
      Set.Icc (uMin - d) (uMin + 2 * d) := by
    intro w hw x hx
    obtain ⟨ω, hωJ, rfl⟩ := (Finset.mem_filter.mp hw).2
    have hω_mem : f ω ∈ fundamentalInterval N (wordToFin (prefixList ω (stopDepth ω))) :=
      (symCoding_mem_wordCylinder_iff hN hNA).mp (by
        rw [PiNat.mem_wordCylinder_iff]; intro i hi; simp [prefixList])
    have hbd :
        Bornology.IsBounded (fundamentalInterval N (wordToFin (prefixList ω (stopDepth ω)))) :=
      (Metric.isBounded_Icc 0 1).subset
        ((fundamentalInterval_subset_Ioo N _).trans Set.Ioo_subset_Icc_self)
    have hdist_x : |x - f ω| ≤ d := by
      rw [← Real.dist_eq]
      exact (Metric.dist_le_diam_of_mem hbd hx hω_mem).trans (hstop_spec ω).2
    have hJmem : uMin ≤ f ω ∧ f ω ≤ uMin + d := hωJ
    rw [Set.mem_Icc]
    exact ⟨by linarith [(abs_le.mp hdist_x).1], by linarith [(abs_le.mp hdist_x).2]⟩
  have hmeas_I : ∀ w : List (DigitSym A B),
      MeasurableSet (fundamentalInterval N (wordToFin w)) := by
    intro w
    rw [fundamentalInterval_eq_Ioo_inter_irrational hN (wordToFin_ge hNA w)]
    have hrat : MeasurableSet {x : ℝ | ¬ Irrational x} := by
      have hset : {x : ℝ | ¬ Irrational x} = Set.range ((↑) : ℚ → ℝ) := by
        ext x; simp [Irrational]
      rw [hset]
      exact (Set.countable_range _).measurableSet
    have hirr_eq : {x : ℝ | Irrational x} = {x : ℝ | ¬ Irrational x}ᶜ := by
      ext x; simp
    rw [hirr_eq]
    exact measurableSet_Ioo.inter hrat.compl
  have hvol_sum : ∑ w ∈ W, volume (fundamentalInterval N (wordToFin w)) ≤
      volume (Set.Icc (uMin - d) (uMin + 2 * d)) := by
    rw [← measure_biUnion_finset hW_disj (fun w _ ↦ hmeas_I w)]
    exact measure_mono (Set.iUnion₂_subset hW_sub3)
  have hcard_bound : (W.card : ℝ) ≤ 3 / η := by
    have hvol_lb : ENNReal.ofReal ((W.card : ℝ) * (η * d)) ≤
        ∑ w ∈ W, volume (fundamentalInterval N (wordToFin w)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      calc ENNReal.ofReal (W.card : ℝ) * ENNReal.ofReal (η * d)
          = ∑ _w ∈ W, ENNReal.ofReal (η * d) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
        _ ≤ ∑ w ∈ W, volume (fundamentalInterval N (wordToFin w)) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            obtain ⟨ω, -, rfl⟩ := (Finset.mem_filter.mp hw).2
            rw [volume_fundamentalInterval hN (wordToFin_ge hNA _)]
            exact ENNReal.ofReal_le_ofReal (hstop_lower ω).le
    have hvol_ub : volume (Set.Icc (uMin - d) (uMin + 2 * d)) = ENNReal.ofReal (3 * d) := by
      rw [Real.volume_Icc]; congr 1; ring
    have hle_enn : ENNReal.ofReal ((W.card : ℝ) * (η * d)) ≤ ENNReal.ofReal (3 * d) :=
      hvol_lb.trans (hvol_sum.trans_eq hvol_ub)
    have hle_real : (W.card : ℝ) * (η * d) ≤ 3 * d :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
    rw [le_div_iff₀ hη_pos]
    nlinarith
  calc (ν.map f) U
      ≤ ν (f ⁻¹' J) := hmap_J
    _ ≤ ν (⋃ w ∈ W, PiNat.wordCylinder w) := measure_mono hcov
    _ ≤ ∑ w ∈ W, ν (PiNat.wordCylinder w) := measure_biUnion_finset_le W _
    _ ≤ ∑ w ∈ W, ENNReal.ofReal (d ^ s) := by
        refine Finset.sum_le_sum fun w hw ↦ (hν w).trans (ENNReal.ofReal_le_ofReal ?_)
        obtain ⟨ω, -, rfl⟩ := (Finset.mem_filter.mp hw).2
        exact Real.rpow_le_rpow Metric.diam_nonneg (hstop_spec ω).2 hs0
    _ = ENNReal.ofReal ((W.card : ℝ) * d ^ s) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((3 * (3 * (B : ℝ) ^ 2 / (N : ℝ)) + 2) * d ^ s) := by
        refine ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd_pos.le s))
        have h3η : 3 / η = 3 * (3 * (B : ℝ) ^ 2 / (N : ℝ)) := by
          dsimp [η]; field_simp [hN_pos.ne', hB_pos.ne']
        linarith

/-- Mass distribution principle for `digitRangeSet N A B`: let `1 ≤ N ≤ A ≤ B` and
`s ∈ (0, 1)`. If for every `n : ℕ` and every word `w : Fin n → ℕ` with digits in `[A, B]`,
`|I_n(w)|^s ≤ ∑_{k=A}^B |I_{n+1}(w, k)|^s`, then `ENNReal.ofReal s ≤ dimH (digitRangeSet N A B)`. -/
theorem le_dimH_digitRangeSet_of_sum_rpow_ge {N A B : ℕ} (hN : 1 ≤ N) (hNA : N ≤ A) (hAB : A ≤ B)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hcond : ∀ (n : ℕ) (w : Fin n → ℕ), (∀ i, A ≤ w i ∧ w i ≤ B) →
      Metric.diam (fundamentalInterval N w) ^ s ≤
        ∑ k ∈ Finset.Icc A B, Metric.diam (fundamentalInterval N (Fin.snoc w k)) ^ s) :
    ENNReal.ofReal s ≤ dimH (digitRangeSet N A B) := by
  obtain ⟨ν, hνprob, hνcyl⟩ := exists_symbolic_cylMass_measure (N := N) (A := A) (B := B) hN hNA s
  have hν_diam : ∀ w : List (DigitSym A B),
      ν (PiNat.wordCylinder w) ≤
        ENNReal.ofReal (Metric.diam (fundamentalInterval N (wordToFin w)) ^ s) := fun w ↦
    (hνcyl w).trans (ENNReal.ofReal_le_ofReal (cylMass_le_diam_rpow hN hNA hAB hcond w))
  let f := symCoding N A B
  have hf_meas : Measurable f := (continuous_symCoding hN hNA).measurable
  let μ : Measure ℝ := ν.map f
  have hμprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hrange_sub : Set.range f ⊆ digitRangeSet N A B := by
    rintro _ ⟨ω, rfl⟩; exact symCoding_mem_digitRangeSet hN hNA hAB ω
  have hK_comp : IsCompact (Set.range f) :=
    isCompact_range (continuous_symCoding hN hNA)
  have hsupp : μ (digitRangeSet N A B)ᶜ = 0 := by
    have hsub : (digitRangeSet N A B)ᶜ ⊆ (Set.range f)ᶜ := Set.compl_subset_compl.mpr hrange_sub
    have hzero : μ (Set.range f)ᶜ = 0 := by
      rw [Measure.map_apply hf_meas hK_comp.isClosed.measurableSet.compl]
      have hemp : f ⁻¹' (Set.range f)ᶜ = ∅ := by ext ω; simp
      rw [hemp, measure_empty]
    exact le_antisymm ((measure_mono hsub).trans_eq hzero) (bot_le)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (hN.trans (hNA.trans hAB))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let δ : ℝ := (N : ℝ) / (6 * (B : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  let c : ℝ := 3 * (3 * (B : ℝ) ^ 2 / (N : ℝ)) + 2
  have hc_pos : 0 < c := by positivity
  refine mass_distribution_principle (μ := μ) hsupp hs.1.le hc_pos hδ_pos fun U hU ↦ ?_
  have hU_lt : Metric.ediam U < ENNReal.ofReal ((N : ℝ) / (3 * (B : ℝ) ^ 2)) :=
    hU.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
      dsimp [δ]
      exact div_lt_div_of_pos_left hN_pos (by positivity) (by nlinarith)))
  rcases eq_zero_or_pos (Metric.ediam U) with hd0 | hd_pos
  · rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hsub : U = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ by
        have hed := Metric.edist_le_ediam_of_mem hy hx
        rw [hd0, nonpos_iff_eq_zero, edist_eq_zero] at hed
        exact hed⟩
      have hμ_zero : μ {x} = 0 := by
        refine le_antisymm ?_ bot_le
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        have hr : Tendsto (fun n : ℕ ↦ c * (((2 : ℝ)⁻¹) ^ n) ^ s) atTop (nhds 0) := by
          have h0 : Tendsto (fun n : ℕ ↦ (((2 : ℝ)⁻¹) ^ n) ^ s) atTop (nhds ((0 : ℝ) ^ s)) :=
            (Real.continuous_rpow_const hs.1.le).continuousAt.tendsto.comp
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
          rw [Real.zero_rpow hs.1.ne'] at h0
          simpa using h0.const_mul c
        have htend : Tendsto (fun n : ℕ ↦
            ENNReal.ofReal (c * (((2 : ℝ)⁻¹) ^ n) ^ s)) atTop (nhds 0) := by
          have hc_t := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
          simpa [Function.comp_def, ENNReal.ofReal_zero] using hc_t
        have htend2 : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        obtain ⟨n, hn1, hn2⟩ := ((htend.eventually (gt_mem_nhds hε)).and
          (htend2.eventually (gt_mem_nhds hδ_pos))).exists
        let V : Set ℝ := Set.Icc x (x + ((2 : ℝ)⁻¹) ^ n)
        have hV_ediam : Metric.ediam V = ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n) := by
          have hpos : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
          have hbd : Bornology.IsBounded V := Metric.isBounded_Icc _ _
          rw [← ENNReal.ofReal_toReal hbd.ediam_ne_top]
          change ENNReal.ofReal (Metric.diam V) = _
          rw [Real.diam_Icc (by linarith)]
          ring_nf
        have hV_pos : 0 < Metric.ediam V := by
          rw [hV_ediam]; exact ENNReal.ofReal_pos.mpr (by positivity)
        have hV_lt : Metric.ediam V < ENNReal.ofReal ((N : ℝ) / (3 * (B : ℝ) ^ 2)) := by
          rw [hV_ediam]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hn2.trans (by
            dsimp [δ]; exact div_lt_div_of_pos_left hN_pos (by positivity) (by nlinarith)))
        have hmb := moran_bound_digitRangeSet hN hNA hAB hs.1.le hν_diam hV_pos hV_lt
        have htoReal : (Metric.ediam V).toReal = ((2 : ℝ)⁻¹) ^ n := by
          rw [hV_ediam, ENNReal.toReal_ofReal (by positivity)]
        rw [htoReal] at hmb
        have hxV : ({x} : Set ℝ) ⊆ V := Set.singleton_subset_iff.mpr
          ⟨le_rfl, by linarith [show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n by positivity]⟩
        calc μ {x} ≤ μ V := measure_mono hxV
          _ ≤ ENNReal.ofReal (c * (((2 : ℝ)⁻¹) ^ n) ^ s) := hmb
          _ ≤ ε := hn1.le
      rw [hsub, hμ_zero]
      exact bot_le
  · have hmb := moran_bound_digitRangeSet hN hNA hAB hs.1.le hν_diam hd_pos hU_lt
    have hU_ne_top : Metric.ediam U ≠ ⊤ := (hU_lt.trans ENNReal.ofReal_lt_top).ne
    have hrpow : ENNReal.ofReal ((Metric.ediam U).toReal ^ s) = Metric.ediam U ^ s := by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs.1.le,
        ENNReal.ofReal_toReal hU_ne_top]
    simpa [c, ENNReal.ofReal_mul hc_pos.le, hrpow] using hmb

/-- Mass distribution lower bound for `boundedDigitsSet N M`: for `1 ≤ N ≤ M` and `s ∈ (0, 1)`,
if every admissible prefix word `w : Fin n → ℕ` with digits in `[N, M]` satisfies
`|I_n(w)|^s ≤ ∑_{k=N}^M |I_{n+1}(w, k)|^s`, then `ENNReal.ofReal s ≤ dimH (boundedDigitsSet N M)`.
-/
theorem le_dimH_boundedDigitsSet_of_sum_rpow_ge {N M : ℕ} (hN : 1 ≤ N) (hM : N ≤ M)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hcond : ∀ (n : ℕ) (w : Fin n → ℕ), (∀ i, N ≤ w i ∧ w i ≤ M) →
      Metric.diam (fundamentalInterval N w) ^ s ≤
        ∑ k ∈ Finset.Icc N M, Metric.diam (fundamentalInterval N (Fin.snoc w k)) ^ s) :
    ENNReal.ofReal s ≤ dimH (boundedDigitsSet N M) := by
  rw [← digitRangeSet_self_left]
  exact le_dimH_digitRangeSet_of_sum_rpow_ge hN le_rfl hM hs hcond

/-! ### Covering Argument -/

/-- Covering upper bound on `[A, B]`: if `1 ≤ N ≤ A ≤ B`, `0 < s`, and
`|I_n(w)|^s ≥ ∑_{k=A}^B |I_{n+1}(w, k)|^s` for all words `w` with digits in `[A, B]`, then
`dimH (digitRangeSet N A B) ≤ ENNReal.ofReal s`. -/
theorem dimH_digitRangeSet_le_of_sum_rpow_le {N A B : ℕ} (hN : 1 ≤ N) (hNA : N ≤ A) (hAB : A ≤ B)
    {s : ℝ} (hs : 0 < s)
    (hcond : ∀ (n : ℕ) (w : Fin n → ℕ), (∀ i, A ≤ w i ∧ w i ≤ B) →
      ∑ k ∈ Finset.Icc A B, Metric.diam (fundamentalInterval N (Fin.snoc w k)) ^ s ≤
        Metric.diam (fundamentalInterval N w) ^ s) :
    dimH (digitRangeSet N A B) ≤ ENNReal.ofReal s := by
  let ι : ℕ → Type := fun n ↦ Fin (n + 1) → DigitSym A B
  let t : ∀ n, ι n → Set ℝ := fun n u ↦ fundamentalInterval N (fun i ↦ symToDigit A B (u i))
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n)
  have hr : Tendsto r atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    simpa [r, Function.comp_def, ENNReal.ofReal_zero] using hc
  have hsum_le : ∀ n : ℕ, ∑ u : ι n, Metric.diam (t n u) ^ s ≤ 1 := by
    intro n
    induction n with
    | zero =>
      let hequiv : ι 0 ≃ DigitSym A B :=
        { toFun := fun u ↦ u 0
          invFun := fun a _ ↦ a
          left_inv := fun u ↦ by ext i; fin_cases i; rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv hequiv _ (fun a ↦ Metric.diam (fundamentalInterval N
        (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) (symToDigit A B a))) ^ s) fun u ↦ ?_]
      · have hbij : ∑ a : DigitSym A B, Metric.diam (fundamentalInterval N
            (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) (symToDigit A B a))) ^ s =
            ∑ k ∈ Finset.Icc A B, Metric.diam (fundamentalInterval N
              (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) k)) ^ s := by
          refine Finset.sum_bij (fun a _ ↦ symToDigit A B a) ?_ ?_ ?_ ?_
          · intro a _; rw [Finset.mem_Icc]; exact symToDigit_mem hAB a
          · intro a₁ _ a₂ _ h; ext; dsimp [symToDigit] at h; omega
          · intro k hk; rw [Finset.mem_Icc] at hk
            exact ⟨⟨k - A, by omega⟩, Finset.mem_univ _, by dsimp [symToDigit]; omega⟩
          · intro _ _; rfl
        rw [hbij]
        calc ∑ k ∈ Finset.Icc A B, Metric.diam (fundamentalInterval N
                (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) k)) ^ s
            ≤ Metric.diam (fundamentalInterval N (Fin.elim0 : Fin 0 → ℕ)) ^ s :=
              hcond 0 Fin.elim0 fun i ↦ Fin.elim0 i
          _ = 1 := by rw [diam_fundamentalInterval_zero hN, Real.one_rpow]
      · have hword : (fun i : Fin 1 ↦ symToDigit A B (u i)) =
            Fin.snoc (Fin.elim0 : Fin 0 → ℕ) (symToDigit A B (hequiv u)) := by
          ext i
          fin_cases i
          change symToDigit A B (u 0) =
            (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) (symToDigit A B (u 0)) : Fin 1 → ℕ) (Fin.last 0)
          rw [Fin.snoc_last]
        simp only [t, hword]
    | succ m ih =>
      let hequiv : ι (m + 1) ≃ ι m × DigitSym A B :=
        { toFun := fun u ↦ (fun i ↦ u i.castSucc, u (Fin.last (m + 1)))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun u ↦ by
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
          right_inv := fun ⟨u, a⟩ ↦ by ext i <;> simp }
      rw [Fintype.sum_equiv hequiv _ (fun p ↦ Metric.diam (fundamentalInterval N
        (Fin.snoc (fun i ↦ symToDigit A B (p.1 i)) (symToDigit A B p.2))) ^ s) fun u ↦ ?_]
      · rw [Fintype.sum_prod_type]
        calc ∑ v : ι m, ∑ a : DigitSym A B, Metric.diam (fundamentalInterval N
                (Fin.snoc (fun i ↦ symToDigit A B (v i)) (symToDigit A B a))) ^ s
            ≤ ∑ v : ι m, Metric.diam (t m v) ^ s := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              have hbij : ∑ a : DigitSym A B, Metric.diam (fundamentalInterval N
                  (Fin.snoc (fun i ↦ symToDigit A B (v i)) (symToDigit A B a))) ^ s =
                  ∑ k ∈ Finset.Icc A B, Metric.diam (fundamentalInterval N
                    (Fin.snoc (fun i ↦ symToDigit A B (v i)) k)) ^ s := by
                refine Finset.sum_bij (fun a _ ↦ symToDigit A B a) ?_ ?_ ?_ ?_
                · intro a _; rw [Finset.mem_Icc]; exact symToDigit_mem hAB a
                · intro a₁ _ a₂ _ h; ext; dsimp [symToDigit] at h; omega
                · intro k hk; rw [Finset.mem_Icc] at hk
                  exact ⟨⟨k - A, by omega⟩, Finset.mem_univ _, by dsimp [symToDigit]; omega⟩
                · intro _ _; rfl
              rw [hbij]
              exact hcond (m + 1) (fun i ↦ symToDigit A B (v i)) fun i ↦ symToDigit_mem hAB (v i)
          _ ≤ 1 := ih
      · have hword : (fun i : Fin (m + 2) ↦ symToDigit A B (u i)) =
            Fin.snoc (fun i : Fin (m + 1) ↦ symToDigit A B ((hequiv u).1 i))
              (symToDigit A B (hequiv u).2) := by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hequiv]
        simp only [t, hword]
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum hs.le hr t (M := 1) ENNReal.one_ne_top ?_ ?_ ?_
  · intro n u
    rw [ediam_fundamentalInterval]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using diam_fundamentalInterval_le_inv_two_pow hN (Nat.succ_pos n)
      (w := fun i ↦ symToDigit A B (u i)) (fun i ↦ by dsimp [symToDigit]; omega)
  · intro n x hx
    rcases mem_digitRangeSet_iff.mp hx with ⟨hx01, hirr, hdig⟩
    refine Set.mem_iUnion.mpr ⟨fun i : Fin (n + 1) ↦
      ⟨nExpansionDigit N (i.1 + 1) x - A, by
        have h := hdig (i.1 + 1) (Nat.succ_pos i.1)
        omega⟩, mem_fundamentalInterval_iff.mpr ⟨hx01, hirr, fun i ↦ ?_⟩⟩
    have h := hdig (i.1 + 1) (Nat.succ_pos i.1)
    dsimp [symToDigit]
    omega
  · intro n
    rw [tsum_fintype]
    have hterm : ∀ u : ι n, Metric.ediam (t n u) ^ s = ENNReal.ofReal (Metric.diam (t n u) ^ s) :=
      fun u ↦ by
        rw [ediam_fundamentalInterval, ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs.le]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ Real.rpow_nonneg Metric.diam_nonneg s),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hsum_le n)

/-- Covering upper bound for `boundedDigitsSet N M`: for `1 ≤ N ≤ M` and `s ∈ (0, 1)`, if every
admissible word `w : Fin n → ℕ` with digits in `[N, M]` satisfies
`∑_{k=N}^M |I_{n+1}(w, k)|^s ≤ |I_n(w)|^s`, then
`dimH (boundedDigitsSet N M) ≤ ENNReal.ofReal s`. -/
theorem dimH_boundedDigitsSet_le_of_sum_rpow_le {N M : ℕ} (hN : 1 ≤ N) (hM : N ≤ M)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hcond : ∀ (n : ℕ) (w : Fin n → ℕ), (∀ i, N ≤ w i ∧ w i ≤ M) →
      ∑ k ∈ Finset.Icc N M, Metric.diam (fundamentalInterval N (Fin.snoc w k)) ^ s ≤
        Metric.diam (fundamentalInterval N w) ^ s) :
    dimH (boundedDigitsSet N M) ≤ ENNReal.ofReal s := by
  rw [← digitRangeSet_self_left]
  exact dimH_digitRangeSet_le_of_sum_rpow_le hN le_rfl hM hs.1 hcond

/-! ### Counterexamples to uniform-order splitting and `N = 1` decay rate -/

/-- For `N = 1`, `M = 2`, and threshold `1 / 4`, there is no single uniform order `n ≥ 1` such that
every order-`n` fundamental interval has diameter `< 1 / 4` while every order-`(n - 1)` fundamental
interval has diameter `≥ 1 / 4`. -/
theorem not_exists_uniform_order_diam_split :
    ¬ ∃ n ≥ 1,
      (∀ w : Fin n → ℕ, (∀ i, 1 ≤ w i ∧ w i ≤ 2) →
        Metric.diam (fundamentalInterval 1 w) < (1 : ℝ) / 4) ∧
      (∀ w : Fin (n - 1) → ℕ, (∀ i, 1 ≤ w i ∧ w i ≤ 2) →
        (1 : ℝ) / 4 ≤ Metric.diam (fundamentalInterval 1 w)) := by
  rintro ⟨n, hn, hlt, hge⟩
  rcases eq_or_lt_of_le hn with rfl | hgt1
  · have h1 := hlt (fun _ ↦ 1) (fun _ ↦ ⟨le_rfl, by decide⟩)
    rw [diam_fundamentalInterval (by omega) (fun _ ↦ le_rfl)] at h1
    simp only [Nat.cast_one, one_pow, nExpansionDen_one, extendWord_of_lt _ Nat.zero_lt_one,
      nExpansionDenAux_succ, nExpansionDen_zero] at h1
    norm_num at h1
  · rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hgt2
    · have h2 := hge (fun _ ↦ 2) (fun _ ↦ ⟨by decide, le_rfl⟩)
      rw [diam_fundamentalInterval (by omega) (fun _ ↦ by decide)] at h2
      have hden1 : nExpansionDen 1 (extendWord (fun _ : Fin (2 - 1) ↦ 2)) (2 - 1) = 2 := by
        simp
      have hden0 : nExpansionDenAux 1 (extendWord (fun _ : Fin (2 - 1) ↦ 2)) (2 - 1) = 1 := by
        simp
      rw [hden1, hden0] at h2
      norm_num at h2
    · have hm : 2 ≤ n - 1 := by omega
      have h3 := hge (fun _ ↦ 2) (fun _ ↦ ⟨by decide, le_rfl⟩)
      have hup := (fundamentalInterval_diam_bounds (N := 1) (by omega)
        (w := fun _ : Fin (n - 1) ↦ 2) (fun _ ↦ by decide)).2
      have hq : 2 ^ (n - 1) ≤ nExpansionDen 1 (extendWord (fun _ : Fin (n - 1) ↦ 2)) (n - 1) := by
        have hstep : ∀ k ≤ n - 1,
            2 ^ k ≤ nExpansionDen 1 (extendWord (fun _ : Fin (n - 1) ↦ 2)) k := by
          intro k hk
          induction k with
          | zero => simp
          | succ j ih =>
            rw [pow_succ']
            have hle := mul_nExpansionDen_le_succ (N := 1) (k := 2)
              (ε := extendWord (fun _ : Fin (n - 1) ↦ 2)) (n := j)
              (by simp [extendWord_of_lt _ (by omega : j < n - 1)])
            exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans hle
        exact hstep (n - 1) le_rfl
      have h4 : 4 ≤ nExpansionDen 1 (extendWord (fun _ : Fin (n - 1) ↦ 2)) (n - 1) :=
        le_trans (show 4 ≤ 2 ^ (n - 1) from
          le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hm)) hq
      have h4r : (4 : ℝ) ≤
          (nExpansionDen 1 (extendWord (fun _ : Fin (n - 1) ↦ 2)) (n - 1) : ℝ) := by
        exact_mod_cast h4
      have h16 : (1 : ℝ) /
          (nExpansionDen 1 (extendWord (fun _ : Fin (n - 1) ↦ 2)) (n - 1) : ℝ) ^ 2 ≤ 1 / 16 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
      simp only [Nat.cast_one, one_pow] at hup
      linarith

/-- For `N = 1`, the sequence `(N : ℝ) ^ (-(n : ℤ))` equals `1` identically and does not tend to
`0` as `n → ∞`. -/
theorem not_tendsto_inv_pow_one :
    ¬ Tendsto (fun n : ℕ ↦ ((1 : ℕ) : ℝ) ^ (-(n : ℤ))) atTop (nhds 0) := by
  intro h
  have h1 : (fun n : ℕ ↦ ((1 : ℕ) : ℝ) ^ (-(n : ℤ))) = fun _ ↦ (1 : ℝ) := by
    funext n; simp
  rw [h1] at h
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at h01

end Papers.arxiv_2603_27635

end
