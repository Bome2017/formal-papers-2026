module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Ramani, "Spectral Theory of the
   Toroidal 3D Queen Graph", arXiv:2604.03842, https://arxiv.org/abs/2604.03842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03842.Eigenvalues
public import Papers.arxiv_2604_03842.Graph
public import Papers.arxiv_2604_03842.Orbits

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Eigenvalue Multiplicities and Worked Example for the Toroidal 3D Queen Graph

This module formalizes the exact eigenvalue multiplicity polynomials in the generic odd regime
($n \ge 5$ odd with $3 \nmid n$) and the worked example $n = 5$ for the toroidal three-dimensional
queen graph $G_n$ on $(\mathbb{Z}/n\mathbb{Z})^3$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_03842.muFiber`: the fiber of frequencies $a \in (\mathbb{Z}/n\mathbb{Z})^3$
  with $\mu(a) = k$.
* `Papers.arxiv_2604_03842.sum_queenMu_eq`: global double-counting identity
  $\sum_{a \in (\mathbb{Z}/n\mathbb{Z})^3} \mu(a) = 13 n^2$.
* `Papers.arxiv_2604_03842.queenMu_mem_allowedValues`,
  `Papers.arxiv_2604_03842.card_muFiber_thirteen`, `Papers.arxiv_2604_03842.card_muFiber_four`,
  `Papers.arxiv_2604_03842.card_muFiber_three`, `Papers.arxiv_2604_03842.card_muFiber_two`,
  `Papers.arxiv_2604_03842.card_muFiber_one`, `Papers.arxiv_2604_03842.card_muFiber_zero`:
  exact fiber cardinalities for $\mu(a) \in \{0, 1, 2, 3, 4, 13\}$.
* `Papers.arxiv_2604_03842.mult13`, `Papers.arxiv_2604_03842.mult4`,
  `Papers.arxiv_2604_03842.mult3`, `Papers.arxiv_2604_03842.mult2`,
  `Papers.arxiv_2604_03842.mult1`, `Papers.arxiv_2604_03842.mult0`: polynomial multiplicity
  formulas $M_k(n)$ for $k \in \{0, 1, 2, 3, 4, 13\}$.
* `Papers.arxiv_2604_03842.eigenvalueMultiplicity_queenGraph_lambda13` ..
  `Papers.arxiv_2604_03842.eigenvalueMultiplicity_queenGraph_lambda0`,
  `Papers.arxiv_2604_03842.eigenvalueMultiplicity_five_neg_thirteen`,
  `Papers.arxiv_2604_03842.eigenvalueMultiplicity_seven_neg_thirteen`,
  `Papers.arxiv_2604_03842.eigenvalueMultiplicity_pos_of_seven_lt`,
  `Papers.arxiv_2604_03842.exact_multiplicities_generic_odd`: exact eigenvalue multiplicities,
  vanishing of the $-13$ multiplicity at $n = 5$ and $n = 7$, and positivity of all six
  multiplicities for $n > 7$.
* `Papers.arxiv_2604_03842.example_n5_neg_thirteen_notMem`,
  `Papers.arxiv_2604_03842.example_n5_multiplicities`,
  `Papers.arxiv_2604_03842.example_n5_spectrumMultiset`,
  `Papers.arxiv_2604_03842.example_n5_identities`: complete spectral verification for $n = 5$.

## Source correspondence

* Section 4 (`sec:orbits`), `thm:mult`: `muFiber`, `sum_queenMu_eq`,
  `queenMu_mem_allowedValues`, `muFiber_thirteen_eq`, `card_muFiber_thirteen`,
  `card_muFiber_four`, `card_muFiber_three`, `card_muFiber_two`, `card_muFiber_one_int`,
  `card_muFiber_one`, `card_muFiber_zero_int`, `card_muFiber_zero`, `mult13`..`mult0`,
  `eigenvalueMultiplicity_queenGraph_eq_card_muFiber`,
  `mem_spectrumMultiset_queenGraph_generic`, `eigenvalueMultiplicity_queenGraph_lambda13`,
  `eigenvalueMultiplicity_queenGraph_lambda4`, `eigenvalueMultiplicity_queenGraph_lambda3`,
  `eigenvalueMultiplicity_queenGraph_lambda2`, `eigenvalueMultiplicity_queenGraph_lambda1`,
  `eigenvalueMultiplicity_queenGraph_lambda0`,
  `mult0_five_eq_zero`, `mult0_seven_eq_zero`, `eigenvalueMultiplicity_five_neg_thirteen`,
  `eigenvalueMultiplicity_seven_neg_thirteen`, `mult_pos_of_seven_lt`,
  `eigenvalueMultiplicity_pos_of_seven_lt`, `exact_multiplicities_generic_odd`.
* Section 5 (`sec:examples`): `example_n5_neg_thirteen_notMem`, `example_n5_multiplicities`,
  `example_n5_spectrumMultiset`, `example_n5_identities`.

## Formalization Notes

No mathematical errors occur in the multiplicity formulas or worked example.
-/

@[expose] public section

namespace Papers.arxiv_2604_03842

/-! ### Frequency Fibers and Global Double-Counting Identity -/

/-- The fiber of frequencies in `(ZMod n) ^ 3` having orthogonality count `queenMu n a = k`. -/
def muFiber (n k : ℕ) [NeZero n] : Finset (Fin 3 → ZMod n) :=
  Finset.univ.filter fun a ↦ queenMu n a = k

/-- Definitional unfolding of `muFiber`. -/
theorem muFiber_def (n k : ℕ) [NeZero n] :
    muFiber n k = Finset.univ.filter fun a ↦ queenMu n a = k :=
  rfl

/-- Membership characterization for `muFiber`. -/
@[simp, grind =]
theorem mem_muFiber (n k : ℕ) [NeZero n] (a : Fin 3 → ZMod n) :
    a ∈ muFiber n k ↔ queenMu n a = k := by
  simp [muFiber_def]

/-- Global double-counting identity: summing `queenMu n a` over all frequencies `a` gives
`13 * n ^ 2`. -/
theorem sum_queenMu_eq (n : ℕ) [NeZero n] :
    (∑ a : Fin 3 → ZMod n, queenMu n a) = 13 * n ^ 2 := by
  calc
    (∑ a : Fin 3 → ZMod n, queenMu n a)
        = ∑ a : Fin 3 → ZMod n, ∑ u ∈ queenDirections,
            (if a ⬝ᵥ castVec n u = 0 then 1 else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [queenMu_def, Finset.card_filter]
    _ = ∑ u ∈ queenDirections, ∑ a : Fin 3 → ZMod n,
            (if a ⬝ᵥ castVec n u = 0 then 1 else 0) :=
          Finset.sum_comm
    _ = ∑ u ∈ queenDirections, (hyperplaneFinset n u).card := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hyperplaneFinset_def, Finset.card_filter]
    _ = ∑ _u ∈ queenDirections, n ^ 2 :=
          Finset.sum_congr rfl fun u hu ↦ card_hyperplaneFinset n hu
    _ = 13 * n ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul, queenDirections_card]

/-- In the generic odd regime (`5 ≤ n`, `Odd n`, `¬ 3 ∣ n`), the only possible values of
`queenMu n a` are `0`, `1`, `2`, `3`, `4`, and `13`. -/
theorem queenMu_mem_allowedValues (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    (a : Fin 3 → ZMod n) :
    queenMu n a ∈ ({0, 1, 2, 3, 4, 13} : Finset ℕ) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [queenMu_zero]
    decide
  · by_cases hmu : 2 ≤ queenMu n a
    · obtain ⟨L, hL, haL⟩ := (mem_prototypeLines_iff_two_le_queenMu n hn hodd h3 ha0).mpr hmu
      rw [mem_prototypeLines] at hL
      rcases hL with hL | hL | hL | hL
      · rw [queenMu_of_mem_axisLines n hn hodd h3 hL haL ha0]; decide
      · rw [queenMu_of_mem_faceDiagLines n hn hodd h3 hL haL ha0]; decide
      · rw [queenMu_of_mem_spaceDiagLines n hn hodd h3 hL haL ha0]; decide
      · rw [queenMu_of_mem_skewLines n hn hodd h3 hL haL ha0]; decide
    · have hle : queenMu n a ≤ 1 := by omega
      interval_cases queenMu n a <;> decide

/-- For `n ≥ 5` odd with `3 ∤ n`, the fiber `muFiber n 13` consists solely of the origin `0`. -/
theorem muFiber_thirteen_eq (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    muFiber n 13 = {0} := by
  ext a
  rw [mem_muFiber, Finset.mem_singleton]
  constructor
  · intro ha
    by_contra ha0
    obtain ⟨L, hL, haL⟩ :=
      (mem_prototypeLines_iff_two_le_queenMu n hn hodd h3 ha0).mpr (by omega)
    rw [mem_prototypeLines] at hL
    rcases hL with hL | hL | hL | hL
    · have h := queenMu_of_mem_axisLines n hn hodd h3 hL haL ha0; omega
    · have h := queenMu_of_mem_faceDiagLines n hn hodd h3 hL haL ha0; omega
    · have h := queenMu_of_mem_spaceDiagLines n hn hodd h3 hL haL ha0; omega
    · have h := queenMu_of_mem_skewLines n hn hodd h3 hL haL ha0; omega
  · rintro rfl
    exact queenMu_zero n

/-- For `n ≥ 5` odd with `3 ∤ n`, there is a unique frequency with `queenMu n a = 13`. -/
theorem card_muFiber_thirteen (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    (muFiber n 13).card = 1 := by
  rw [muFiber_thirteen_eq n hn hodd h3, Finset.card_singleton]

private noncomputable def puncturedLine (n : ℕ) [NeZero n]
    (L : Submodule (ZMod n) (Fin 3 → ZMod n)) : Finset (Fin 3 → ZMod n) := by
  classical exact Finset.univ.filter fun a ↦ a ∈ L ∧ a ≠ 0

private lemma mem_puncturedLine (n : ℕ) [NeZero n]
    (L : Submodule (ZMod n) (Fin 3 → ZMod n)) (a : Fin 3 → ZMod n) :
    a ∈ puncturedLine n L ↔ a ∈ L ∧ a ≠ 0 := by
  classical simp [puncturedLine]

private lemma card_biUnion_puncturedLine (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) (S : Finset (Submodule (ZMod n) (Fin 3 → ZMod n)))
    (hS : S ⊆ prototypeLines n) :
    (S.biUnion (puncturedLine n)).card = S.card * (n - 1) := by
  classical
  have hdisj : (S : Set (Submodule (ZMod n) (Fin 3 → ZMod n))).PairwiseDisjoint
      (puncturedLine n) := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [mem_puncturedLine] at ha₁ ha₂
    have hbot : L₁ ⊓ L₂ = ⊥ :=
      prototypeLines_inf_eq_bot n hn hodd h3 L₁ (hS hL₁) L₂ (hS hL₂) hne
    have hainf : a ∈ L₁ ⊓ L₂ := ⟨ha₁.1, ha₂.1⟩
    rw [hbot, Submodule.mem_bot] at hainf
    exact ha₁.2 hainf
  rw [Finset.card_biUnion hdisj]
  have hcard : ∀ L ∈ S, (puncturedLine n L).card = n - 1 := by
    intro L hL
    have hL' : L ∈ prototypeLines n := hS hL
    have heq : puncturedLine n L = Finset.univ.filter fun a : Fin 3 → ZMod n ↦ a ∈ L ∧ a ≠ 0 := by
      ext a
      simp [mem_puncturedLine]
    rw [heq]
    exact card_filter_mem_prototypeLine_ne_zero n hn hodd h3 hL'
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]

private lemma muFiber_eq_biUnion_puncturedLine (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) (k : ℕ) (hk : 2 ≤ k) (hk13 : k ≠ 13)
    (S : Finset (Submodule (ZMod n) (Fin 3 → ZMod n)))
    (hfwd : ∀ L ∈ prototypeLines n, ∀ a ∈ L, a ≠ 0 → queenMu n a = k → L ∈ S)
    (hbwd : ∀ L ∈ S, ∀ a ∈ L, a ≠ 0 → queenMu n a = k) :
    muFiber n k = S.biUnion (puncturedLine n) := by
  ext a
  rw [mem_muFiber, Finset.mem_biUnion]
  constructor
  · intro hmu
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [queenMu_zero] at hmu
      exact hk13 hmu.symm
    obtain ⟨L, hL, haL⟩ :=
      (mem_prototypeLines_iff_two_le_queenMu n hn hodd h3 ha0).mpr (by omega)
    exact ⟨L, hfwd L hL a haL ha0 hmu, (mem_puncturedLine n L a).mpr ⟨haL, ha0⟩⟩
  · rintro ⟨L, hL, ha⟩
    rw [mem_puncturedLine] at ha
    exact hbwd L hL a ha.1 ha.2

/-- For `n ≥ 5` odd with `3 ∤ n`, the fiber `muFiber n 4` has cardinality `9 * (n - 1)`. -/
theorem card_muFiber_four (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    (muFiber n 4).card = 9 * (n - 1) := by
  classical
  let S := axisLines n ∪ faceDiagLines n
  have hsub : S ⊆ prototypeLines n := by
    intro L hL
    rw [mem_prototypeLines]
    rcases Finset.mem_union.mp hL with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hfib : muFiber n 4 = S.biUnion (puncturedLine n) := by
    refine muFiber_eq_biUnion_puncturedLine n hn hodd h3 4 (by omega) (by omega) S ?_ ?_
    · intro L hL a ha ha0 hmu
      rw [mem_prototypeLines] at hL
      rcases hL with h | h | h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
      · have h3m := queenMu_of_mem_spaceDiagLines n hn hodd h3 h ha ha0; omega
      · have h2m := queenMu_of_mem_skewLines n hn hodd h3 h ha ha0; omega
    · intro L hL a ha ha0
      rcases Finset.mem_union.mp hL with h | h
      · exact queenMu_of_mem_axisLines n hn hodd h3 h ha ha0
      · exact queenMu_of_mem_faceDiagLines n hn hodd h3 h ha ha0
  rw [hfib, card_biUnion_puncturedLine n hn hodd h3 S hsub,
    Finset.card_union_of_disjoint (disjoint_axisLines_faceDiagLines n hn hodd h3),
    card_axisLines n hn hodd h3, card_faceDiagLines n hn hodd h3]

/-- For `n ≥ 5` odd with `3 ∤ n`, the fiber `muFiber n 3` has cardinality `4 * (n - 1)`. -/
theorem card_muFiber_three (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    (muFiber n 3).card = 4 * (n - 1) := by
  have hsub : spaceDiagLines n ⊆ prototypeLines n := fun L hL ↦
    (mem_prototypeLines n L).mpr (Or.inr (Or.inr (Or.inl hL)))
  have hfib : muFiber n 3 = (spaceDiagLines n).biUnion (puncturedLine n) := by
    refine muFiber_eq_biUnion_puncturedLine n hn hodd h3 3 (by omega) (by omega)
      (spaceDiagLines n) ?_ ?_
    · intro L hL a ha ha0 hmu
      rw [mem_prototypeLines] at hL
      rcases hL with h | h | h | h
      · have h4m := queenMu_of_mem_axisLines n hn hodd h3 h ha ha0; omega
      · have h4m := queenMu_of_mem_faceDiagLines n hn hodd h3 h ha ha0; omega
      · exact h
      · have h2m := queenMu_of_mem_skewLines n hn hodd h3 h ha ha0; omega
    · intro L hL a ha ha0
      exact queenMu_of_mem_spaceDiagLines n hn hodd h3 hL ha ha0
  rw [hfib, card_biUnion_puncturedLine n hn hodd h3 (spaceDiagLines n) hsub,
    card_spaceDiagLines n hn hodd h3]

/-- For `n ≥ 5` odd with `3 ∤ n`, the fiber `muFiber n 2` has cardinality `12 * (n - 1)`. -/
theorem card_muFiber_two (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    (muFiber n 2).card = 12 * (n - 1) := by
  have hsub : skewLines n ⊆ prototypeLines n := fun L hL ↦
    (mem_prototypeLines n L).mpr (Or.inr (Or.inr (Or.inr hL)))
  have hfib : muFiber n 2 = (skewLines n).biUnion (puncturedLine n) := by
    refine muFiber_eq_biUnion_puncturedLine n hn hodd h3 2 (by omega) (by omega)
      (skewLines n) ?_ ?_
    · intro L hL a ha ha0 hmu
      rw [mem_prototypeLines] at hL
      rcases hL with h | h | h | h
      · have h4m := queenMu_of_mem_axisLines n hn hodd h3 h ha ha0; omega
      · have h4m := queenMu_of_mem_faceDiagLines n hn hodd h3 h ha ha0; omega
      · have h3m := queenMu_of_mem_spaceDiagLines n hn hodd h3 h ha ha0; omega
      · exact h
    · intro L hL a ha ha0
      exact queenMu_of_mem_skewLines n hn hodd h3 hL ha ha0
  rw [hfib, card_biUnion_puncturedLine n hn hodd h3 (skewLines n) hsub,
    card_skewLines n hn hodd h3]

private lemma sum_fiberwise_allowedValues (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) (f : ℕ → ℕ) :
    (∑ a : Fin 3 → ZMod n, f (queenMu n a)) =
      (muFiber n 0).card * f 0 + (muFiber n 1).card * f 1 + (muFiber n 2).card * f 2 +
      (muFiber n 3).card * f 3 + (muFiber n 4).card * f 4 + (muFiber n 13).card * f 13 := by
  let K : Finset ℕ := {0, 1, 2, 3, 4, 13}
  have huniv : (Finset.univ : Finset (Fin 3 → ZMod n)) = K.biUnion (fun k ↦ muFiber n k) := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
    exact ⟨queenMu n a, queenMu_mem_allowedValues n hn hodd h3 a, (mem_muFiber n _ a).mpr rfl⟩
  have hdisj : (K : Set ℕ).PairwiseDisjoint (fun k ↦ muFiber n k) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a hi hj
    rw [mem_muFiber] at hi hj
    exact hij (hi.symm.trans hj)
  have hsum :
      (∑ a : Fin 3 → ZMod n, f (queenMu n a)) =
        ∑ k ∈ K, (muFiber n k).card * f k := by
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcon : ∀ a ∈ muFiber n k, f (queenMu n a) = f k := fun a ha ↦ by
      rw [(mem_muFiber n k a).mp ha]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
  rw [hsum]
  simp only [K, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  ring

/-- Integer-valued cardinality of `muFiber n 1` in the generic odd regime. -/
theorem card_muFiber_one_int (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    ((muFiber n 1).card : ℤ) = 13 * (n : ℤ) ^ 2 - 72 * (n : ℤ) + 59 := by
  have hsum := sum_fiberwise_allowedValues n hn hodd h3 id
  dsimp only [id_eq] at hsum
  rw [sum_queenMu_eq n, card_muFiber_two n hn hodd h3, card_muFiber_three n hn hodd h3,
    card_muFiber_four n hn hodd h3, card_muFiber_thirteen n hn hodd h3] at hsum
  have hZ : (((muFiber n 0).card * 0 + (muFiber n 1).card * 1 +
      12 * (n - 1) * 2 + 4 * (n - 1) * 3 + 9 * (n - 1) * 4 + 1 * 13 : ℕ) : ℤ) =
      ((13 * n ^ 2 : ℕ) : ℤ) :=
    congrArg Nat.cast hsum.symm
  have hn1 : 1 ≤ n := by omega
  push_cast [Nat.cast_sub hn1] at hZ
  linear_combination hZ

/-- Natural-number cardinality of `muFiber n 1` in the generic odd regime. -/
theorem card_muFiber_one (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    (muFiber n 1).card = (13 * (n : ℤ) ^ 2 - 72 * (n : ℤ) + 59).toNat := by
  rw [← card_muFiber_one_int n hn hodd h3, Int.toNat_natCast]

/-- Integer-valued cardinality of `muFiber n 0` in the generic odd regime. -/
theorem card_muFiber_zero_int (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    ((muFiber n 0).card : ℤ) = (n : ℤ) ^ 3 - 13 * (n : ℤ) ^ 2 + 47 * (n : ℤ) - 35 := by
  have hsum := sum_fiberwise_allowedValues n hn hodd h3 (fun _ ↦ 1)
  have huniv : (∑ _a : Fin 3 → ZMod n, 1) = n ^ 3 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  rw [huniv, card_muFiber_two n hn hodd h3, card_muFiber_three n hn hodd h3,
    card_muFiber_four n hn hodd h3, card_muFiber_thirteen n hn hodd h3] at hsum
  have hZ : (((muFiber n 0).card * 1 + (muFiber n 1).card * 1 +
      12 * (n - 1) * 1 + 4 * (n - 1) * 1 + 9 * (n - 1) * 1 + 1 * 1 : ℕ) : ℤ) =
      ((n ^ 3 : ℕ) : ℤ) :=
    congrArg Nat.cast hsum.symm
  have hn1 : 1 ≤ n := by omega
  push_cast [Nat.cast_sub hn1] at hZ
  have h1 := card_muFiber_one_int n hn hodd h3
  linear_combination hZ - h1

/-- Natural-number cardinality of `muFiber n 0` in the generic odd regime. -/
theorem card_muFiber_zero (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    (muFiber n 0).card = ((n : ℤ) ^ 3 - 13 * (n : ℤ) ^ 2 + 47 * (n : ℤ) - 35).toNat := by
  rw [← card_muFiber_zero_int n hn hodd h3, Int.toNat_natCast]

/-! ### Polynomial Multiplicities and Generic Odd Spectral Classification -/

/-- Multiplicity polynomial for `μ = 13` (`λ = 13 * n - 13`). -/
def mult13 (_n : ℕ) : ℤ := 1

/-- Definitional unfolding of `mult13`. -/
theorem mult13_def (n : ℕ) : mult13 n = 1 := rfl

/-- Multiplicity polynomial for `μ = 4` (`λ = 4 * n - 13`). -/
def mult4 (n : ℕ) : ℤ := 9 * ((n : ℤ) - 1)

/-- Definitional unfolding of `mult4`. -/
theorem mult4_def (n : ℕ) : mult4 n = 9 * ((n : ℤ) - 1) := rfl

/-- Multiplicity polynomial for `μ = 3` (`λ = 3 * n - 13`). -/
def mult3 (n : ℕ) : ℤ := 4 * ((n : ℤ) - 1)

/-- Definitional unfolding of `mult3`. -/
theorem mult3_def (n : ℕ) : mult3 n = 4 * ((n : ℤ) - 1) := rfl

/-- Multiplicity polynomial for `μ = 2` (`λ = 2 * n - 13`). -/
def mult2 (n : ℕ) : ℤ := 12 * ((n : ℤ) - 1)

/-- Definitional unfolding of `mult2`. -/
theorem mult2_def (n : ℕ) : mult2 n = 12 * ((n : ℤ) - 1) := rfl

/-- Multiplicity polynomial for `μ = 1` (`λ = n - 13`). -/
def mult1 (n : ℕ) : ℤ := 13 * (n : ℤ) ^ 2 - 72 * (n : ℤ) + 59

/-- Definitional unfolding of `mult1`. -/
theorem mult1_def (n : ℕ) : mult1 n = 13 * (n : ℤ) ^ 2 - 72 * (n : ℤ) + 59 := rfl

/-- Multiplicity polynomial for `μ = 0` (`λ = -13`). -/
def mult0 (n : ℕ) : ℤ := (n : ℤ) ^ 3 - 13 * (n : ℤ) ^ 2 + 47 * (n : ℤ) - 35

/-- Definitional unfolding of `mult0`. -/
theorem mult0_def (n : ℕ) :
    mult0 n = (n : ℤ) ^ 3 - 13 * (n : ℤ) ^ 2 + 47 * (n : ℤ) - 35 := rfl

/-- For odd `n ≥ 1`, the algebraic multiplicity of `k * n - 13` in `queenGraph n` equals the
cardinality of `muFiber n k`. -/
theorem eigenvalueMultiplicity_queenGraph_eq_card_muFiber (n : ℕ) [NeZero n] (hodd : Odd n)
    (k : ℕ) :
    (queenGraph n).eigenvalueMultiplicity ((k : ℝ) * (n : ℝ) - 13) = (muFiber n k).card := by
  rw [eigenvalueMultiplicity_queenGraph n hodd, muFiber_def]
  refine congrArg Finset.card (Finset.filter_congr fun a _ ↦ ?_)
  rw [queenEig_def]
  push_cast
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  constructor
  · intro h
    have hmul : (queenMu n a : ℝ) * (n : ℝ) = (k : ℝ) * (n : ℝ) := by linear_combination h
    exact Nat.cast_injective (mul_right_cancel₀ hn0 hmul)
  · intro h
    rw [h]
    ring

/-- Every real eigenvalue in `(queenGraph n).spectrumMultiset` has the form `k * n - 13` for some
`k ∈ {0, 1, 2, 3, 4, 13}` in the generic odd regime. -/
theorem mem_spectrumMultiset_queenGraph_generic (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) {θ : ℝ} (hθ : θ ∈ (queenGraph n).spectrumMultiset) :
    ∃ k ∈ ({0, 1, 2, 3, 4, 13} : Finset ℕ), θ = (k : ℝ) * (n : ℝ) - 13 := by
  obtain ⟨a, rfl⟩ := (mem_spectrumMultiset_queenGraph_iff n hodd θ).mp hθ
  refine ⟨queenMu n a, queenMu_mem_allowedValues n hn hodd h3 a, ?_⟩
  rw [queenEig_def]
  push_cast
  ring

/-- Exact multiplicity of the eigenvalue `13 * n - 13` in `queenGraph n`. -/
theorem eigenvalueMultiplicity_queenGraph_lambda13 (n : ℕ) [NeZero n] (hn : 5 ≤ n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    ((queenGraph n).eigenvalueMultiplicity (13 * (n : ℝ) - 13) : ℤ) = mult13 n := by
  have h13 : (13 : ℝ) * (n : ℝ) - 13 = ((13 : ℕ) : ℝ) * (n : ℝ) - 13 := by norm_num
  rw [h13, eigenvalueMultiplicity_queenGraph_eq_card_muFiber n hodd 13,
    card_muFiber_thirteen n hn hodd h3, mult13_def]
  rfl

/-- Exact multiplicity of the eigenvalue `4 * n - 13` in `queenGraph n`. -/
theorem eigenvalueMultiplicity_queenGraph_lambda4 (n : ℕ) [NeZero n] (hn : 5 ≤ n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    ((queenGraph n).eigenvalueMultiplicity (4 * (n : ℝ) - 13) : ℤ) = mult4 n := by
  have h4 : (4 : ℝ) * (n : ℝ) - 13 = ((4 : ℕ) : ℝ) * (n : ℝ) - 13 := by norm_num
  rw [h4, eigenvalueMultiplicity_queenGraph_eq_card_muFiber n hodd 4,
    card_muFiber_four n hn hodd h3, mult4_def]
  have hn1 : 1 ≤ n := by omega
  push_cast [Nat.cast_sub hn1]
  rfl

/-- Exact multiplicity of the eigenvalue `3 * n - 13` in `queenGraph n`. -/
theorem eigenvalueMultiplicity_queenGraph_lambda3 (n : ℕ) [NeZero n] (hn : 5 ≤ n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    ((queenGraph n).eigenvalueMultiplicity (3 * (n : ℝ) - 13) : ℤ) = mult3 n := by
  have h3r : (3 : ℝ) * (n : ℝ) - 13 = ((3 : ℕ) : ℝ) * (n : ℝ) - 13 := by norm_num
  rw [h3r, eigenvalueMultiplicity_queenGraph_eq_card_muFiber n hodd 3,
    card_muFiber_three n hn hodd h3, mult3_def]
  have hn1 : 1 ≤ n := by omega
  push_cast [Nat.cast_sub hn1]
  rfl

/-- Exact multiplicity of the eigenvalue `2 * n - 13` in `queenGraph n`. -/
theorem eigenvalueMultiplicity_queenGraph_lambda2 (n : ℕ) [NeZero n] (hn : 5 ≤ n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    ((queenGraph n).eigenvalueMultiplicity (2 * (n : ℝ) - 13) : ℤ) = mult2 n := by
  have h2 : (2 : ℝ) * (n : ℝ) - 13 = ((2 : ℕ) : ℝ) * (n : ℝ) - 13 := by norm_num
  rw [h2, eigenvalueMultiplicity_queenGraph_eq_card_muFiber n hodd 2,
    card_muFiber_two n hn hodd h3, mult2_def]
  have hn1 : 1 ≤ n := by omega
  push_cast [Nat.cast_sub hn1]
  rfl

/-- Exact multiplicity of the eigenvalue `n - 13` in `queenGraph n`. -/
theorem eigenvalueMultiplicity_queenGraph_lambda1 (n : ℕ) [NeZero n] (hn : 5 ≤ n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    ((queenGraph n).eigenvalueMultiplicity ((n : ℝ) - 13) : ℤ) = mult1 n := by
  have h1 : (n : ℝ) - 13 = ((1 : ℕ) : ℝ) * (n : ℝ) - 13 := by ring
  rw [h1, eigenvalueMultiplicity_queenGraph_eq_card_muFiber n hodd 1,
    card_muFiber_one_int n hn hodd h3, mult1_def]

/-- Exact multiplicity of the eigenvalue `-13` in `queenGraph n`. -/
theorem eigenvalueMultiplicity_queenGraph_lambda0 (n : ℕ) [NeZero n] (hn : 5 ≤ n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    ((queenGraph n).eigenvalueMultiplicity (-13 : ℝ) : ℤ) = mult0 n := by
  have h0 : (-13 : ℝ) = ((0 : ℕ) : ℝ) * (n : ℝ) - 13 := by ring
  rw [h0, eigenvalueMultiplicity_queenGraph_eq_card_muFiber n hodd 0,
    card_muFiber_zero_int n hn hodd h3, mult0_def]

/-- Vanishing of `mult0` at `n = 5`. -/
theorem mult0_five_eq_zero : mult0 5 = 0 := by
  rw [mult0_def]
  norm_num

/-- Vanishing of `mult0` at `n = 7`. -/
theorem mult0_seven_eq_zero : mult0 7 = 0 := by
  rw [mult0_def]
  norm_num

/-- At `n = 5`, the eigenvalue `-13` has multiplicity `0` in `queenGraph 5`. -/
theorem eigenvalueMultiplicity_five_neg_thirteen :
    (queenGraph 5).eigenvalueMultiplicity (-13) = 0 := by
  have h := eigenvalueMultiplicity_queenGraph_lambda0 5 (by decide) (by decide) (by decide)
  rw [mult0_five_eq_zero] at h
  omega

/-- At `n = 7`, the eigenvalue `-13` has multiplicity `0` in `queenGraph 7`. -/
theorem eigenvalueMultiplicity_seven_neg_thirteen :
    (queenGraph 7).eigenvalueMultiplicity (-13) = 0 := by
  have h := eigenvalueMultiplicity_queenGraph_lambda0 7 (by decide) (by decide) (by decide)
  rw [mult0_seven_eq_zero] at h
  omega

/-- All six multiplicity polynomials `mult13`, `mult4`, `mult3`, `mult2`, `mult1`, and `mult0` are
strictly positive whenever `7 < n`. -/
theorem mult_pos_of_seven_lt (n : ℕ) (hn : 7 < n) :
    0 < mult13 n ∧ 0 < mult4 n ∧ 0 < mult3 n ∧ 0 < mult2 n ∧ 0 < mult1 n ∧ 0 < mult0 n := by
  have hnZ : (7 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mult13_def]; omega
  · rw [mult4_def]; omega
  · rw [mult3_def]; omega
  · rw [mult2_def]; omega
  · rw [mult1_def]
    have hfac : 13 * (n : ℤ) ^ 2 - 72 * (n : ℤ) + 59 = ((n : ℤ) - 1) * (13 * (n : ℤ) - 59) := by
      ring
    rw [hfac]
    exact mul_pos (by omega) (by omega)
  · rw [mult0_def]
    have hfac :
        (n : ℤ) ^ 3 - 13 * (n : ℤ) ^ 2 + 47 * (n : ℤ) - 35 =
          ((n : ℤ) - 1) * ((n : ℤ) - 5) * ((n : ℤ) - 7) := by
      ring
    rw [hfac]
    exact mul_pos (mul_pos (by omega) (by omega)) (by omega)

/-- For every admissible odd `n > 7` with `3 ∤ n`, all six eigenvalues `k * n - 13`
(`k ∈ {0, 1, 2, 3, 4, 13}`) have strictly positive multiplicity in `queenGraph n`. -/
theorem eigenvalueMultiplicity_pos_of_seven_lt (n : ℕ) [NeZero n] (hn : 7 < n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) :
    ∀ k ∈ ({0, 1, 2, 3, 4, 13} : Finset ℕ),
      0 < (queenGraph n).eigenvalueMultiplicity ((k : ℝ) * (n : ℝ) - 13) := by
  intro k hk
  obtain ⟨h13, h4, h3m, h2, h1, h0⟩ := mult_pos_of_seven_lt n hn
  have hn5 : 5 ≤ n := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · have heq := eigenvalueMultiplicity_queenGraph_lambda0 n hn5 hodd h3
    have hr : ((0 : ℕ) : ℝ) * (n : ℝ) - 13 = (-13 : ℝ) := by ring
    rw [hr]
    omega
  · have heq := eigenvalueMultiplicity_queenGraph_lambda1 n hn5 hodd h3
    have hr : ((1 : ℕ) : ℝ) * (n : ℝ) - 13 = (n : ℝ) - 13 := by ring
    rw [hr]
    omega
  · have heq := eigenvalueMultiplicity_queenGraph_lambda2 n hn5 hodd h3
    have hr : ((2 : ℕ) : ℝ) * (n : ℝ) - 13 = 2 * (n : ℝ) - 13 := by ring
    rw [hr]
    omega
  · have heq := eigenvalueMultiplicity_queenGraph_lambda3 n hn5 hodd h3
    have hr : ((3 : ℕ) : ℝ) * (n : ℝ) - 13 = 3 * (n : ℝ) - 13 := by ring
    rw [hr]
    omega
  · have heq := eigenvalueMultiplicity_queenGraph_lambda4 n hn5 hodd h3
    have hr : ((4 : ℕ) : ℝ) * (n : ℝ) - 13 = 4 * (n : ℝ) - 13 := by ring
    rw [hr]
    omega
  · have heq := eigenvalueMultiplicity_queenGraph_lambda13 n hn5 hodd h3
    have hr : ((13 : ℕ) : ℝ) * (n : ℝ) - 13 = 13 * (n : ℝ) - 13 := by ring
    rw [hr]
    omega

/-- Combined generic odd multiplicity theorem: for `n ≥ 5` odd with `3 ∤ n`, the allowed values of
`queenMu n a` are `{0, 1, 2, 3, 4, 13}`, the spectrum consists of `k * n - 13` with exact
polynomial multiplicities `mult13 n` .. `mult0 n`, the multiplicity of `-13` vanishes at `n = 5`
and `n = 7`, and all six multiplicities are strictly positive whenever `7 < n`. -/
theorem exact_multiplicities_generic_odd (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) :
    (∀ a : Fin 3 → ZMod n, queenMu n a ∈ ({0, 1, 2, 3, 4, 13} : Finset ℕ)) ∧
    (∀ θ ∈ (queenGraph n).spectrumMultiset,
      ∃ k ∈ ({0, 1, 2, 3, 4, 13} : Finset ℕ), θ = (k : ℝ) * (n : ℝ) - 13) ∧
    ((queenGraph n).eigenvalueMultiplicity (13 * (n : ℝ) - 13) : ℤ) = mult13 n ∧
    ((queenGraph n).eigenvalueMultiplicity (4 * (n : ℝ) - 13) : ℤ) = mult4 n ∧
    ((queenGraph n).eigenvalueMultiplicity (3 * (n : ℝ) - 13) : ℤ) = mult3 n ∧
    ((queenGraph n).eigenvalueMultiplicity (2 * (n : ℝ) - 13) : ℤ) = mult2 n ∧
    ((queenGraph n).eigenvalueMultiplicity ((n : ℝ) - 13) : ℤ) = mult1 n ∧
    ((queenGraph n).eigenvalueMultiplicity (-13 : ℝ) : ℤ) = mult0 n ∧
    (mult0 5 = 0 ∧ mult0 7 = 0) ∧
    ((queenGraph 5).eigenvalueMultiplicity (-13) = 0 ∧
      (queenGraph 7).eigenvalueMultiplicity (-13) = 0) ∧
    (7 < n → ∀ k ∈ ({0, 1, 2, 3, 4, 13} : Finset ℕ),
      0 < (queenGraph n).eigenvalueMultiplicity ((k : ℝ) * (n : ℝ) - 13)) :=
  ⟨queenMu_mem_allowedValues n hn hodd h3,
   fun _ hθ ↦ mem_spectrumMultiset_queenGraph_generic n hn hodd h3 hθ,
   eigenvalueMultiplicity_queenGraph_lambda13 n hn hodd h3,
   eigenvalueMultiplicity_queenGraph_lambda4 n hn hodd h3,
   eigenvalueMultiplicity_queenGraph_lambda3 n hn hodd h3,
   eigenvalueMultiplicity_queenGraph_lambda2 n hn hodd h3,
   eigenvalueMultiplicity_queenGraph_lambda1 n hn hodd h3,
   eigenvalueMultiplicity_queenGraph_lambda0 n hn hodd h3,
   ⟨mult0_five_eq_zero, mult0_seven_eq_zero⟩,
   ⟨eigenvalueMultiplicity_five_neg_thirteen, eigenvalueMultiplicity_seven_neg_thirteen⟩,
   fun hn7 ↦ eigenvalueMultiplicity_pos_of_seven_lt n hn7 hodd h3⟩

/-! ### Worked Example `n = 5` -/

/-- For `n = 5`, `-13` does not belong to `(queenGraph 5).spectrumMultiset`. -/
theorem example_n5_neg_thirteen_notMem :
    (-13 : ℝ) ∉ (queenGraph 5).spectrumMultiset := by
  rw [← Multiset.count_eq_zero, ← SimpleGraph.eigenvalueMultiplicity_def,
    eigenvalueMultiplicity_five_neg_thirteen]

/-- Exact eigenvalue multiplicities for `queenGraph 5`. -/
theorem example_n5_multiplicities :
    (queenGraph 5).eigenvalueMultiplicity 52 = 1 ∧
    (queenGraph 5).eigenvalueMultiplicity 7 = 36 ∧
    (queenGraph 5).eigenvalueMultiplicity 2 = 16 ∧
    (queenGraph 5).eigenvalueMultiplicity (-3) = 48 ∧
    (queenGraph 5).eigenvalueMultiplicity (-8) = 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := eigenvalueMultiplicity_queenGraph_lambda13 5 (by decide) (by decide) (by decide)
    have h52 : (13 : ℝ) * ((5 : ℕ) : ℝ) - 13 = 52 := by norm_num
    rw [h52, mult13_def] at h
    omega
  · have h := eigenvalueMultiplicity_queenGraph_lambda4 5 (by decide) (by decide) (by decide)
    have h7 : (4 : ℝ) * ((5 : ℕ) : ℝ) - 13 = 7 := by norm_num
    rw [h7, mult4_def] at h
    omega
  · have h := eigenvalueMultiplicity_queenGraph_lambda3 5 (by decide) (by decide) (by decide)
    have h2 : (3 : ℝ) * ((5 : ℕ) : ℝ) - 13 = 2 := by norm_num
    rw [h2, mult3_def] at h
    omega
  · have h := eigenvalueMultiplicity_queenGraph_lambda2 5 (by decide) (by decide) (by decide)
    have hm3 : (2 : ℝ) * ((5 : ℕ) : ℝ) - 13 = -3 := by norm_num
    rw [hm3, mult2_def] at h
    omega
  · have h := eigenvalueMultiplicity_queenGraph_lambda1 5 (by decide) (by decide) (by decide)
    have hm8 : ((5 : ℕ) : ℝ) - 13 = -8 := by norm_num
    rw [hm8, mult1_def] at h
    omega

/-- Complete real spectrum multiset of `queenGraph 5`. -/
theorem example_n5_spectrumMultiset :
    (queenGraph 5).spectrumMultiset =
      {52} + 36 • {7} + 16 • {2} + 48 • {-3} + 24 • {-8} := by
  obtain ⟨hm52, hm7, hm2, hmm3, hmm8⟩ := example_n5_multiplicities
  ext θ
  simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton]
  by_cases h52 : (52 : ℝ) = θ
  · subst h52
    rw [← SimpleGraph.eigenvalueMultiplicity_def, hm52]
    norm_num
  · by_cases h7 : (7 : ℝ) = θ
    · subst h7
      rw [← SimpleGraph.eigenvalueMultiplicity_def, hm7]
      norm_num
    · by_cases h2 : (2 : ℝ) = θ
      · subst h2
        rw [← SimpleGraph.eigenvalueMultiplicity_def, hm2]
        norm_num
      · by_cases hm3 : (-3 : ℝ) = θ
        · subst hm3
          rw [← SimpleGraph.eigenvalueMultiplicity_def, hmm3]
          norm_num
        · by_cases hm8 : (-8 : ℝ) = θ
          · subst hm8
            rw [← SimpleGraph.eigenvalueMultiplicity_def, hmm8]
            norm_num
          · have hnot : θ ∉ (queenGraph 5).spectrumMultiset := by
              intro hmem
              obtain ⟨k, hk, rfl⟩ :=
                mem_spectrumMultiset_queenGraph_generic 5 (by decide) (by decide) (by decide) hmem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
              · have hm13 : ((0 : ℕ) : ℝ) * ((5 : ℕ) : ℝ) - 13 = (-13 : ℝ) := by norm_num
                rw [hm13] at hmem
                exact example_n5_neg_thirteen_notMem hmem
              · apply hm8; norm_num
              · apply hm3; norm_num
              · apply h2; norm_num
              · apply h7; norm_num
              · apply h52; norm_num
            rw [Multiset.count_eq_zero.mpr hnot]
            simp [Ne.symm h52, Ne.symm h7, Ne.symm h2, Ne.symm hm3, Ne.symm hm8]

/-- Consistency identities for `n = 5`: total vertex count `125 = 5 ^ 3`, double-counted
orthogonality sum `325 = 13 * 5 ^ 2`, and zero trace of the adjacency matrix. -/
theorem example_n5_identities :
    1 + 36 + 16 + 48 + 24 = 5 ^ 3 ∧
    (∑ a : Fin 3 → ZMod 5, queenMu 5 a) = 13 * 5 ^ 2 ∧
    13 * 1 + 4 * 36 + 3 * 16 + 2 * 48 + 1 * 24 = 325 ∧
    (queenGraph 5).spectrumMultiset.sum = 0 ∧
    (52 : ℝ) + 36 * 7 + 16 * 2 + 48 * (-3) + 24 * (-8) = 0 := by
  refine ⟨by norm_num, sum_queenMu_eq 5, by norm_num, ?_, by norm_num⟩
  rw [example_n5_spectrumMultiset]
  simp only [Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_singleton, nsmul_eq_mul]
  norm_num

end Papers.arxiv_2604_03842
