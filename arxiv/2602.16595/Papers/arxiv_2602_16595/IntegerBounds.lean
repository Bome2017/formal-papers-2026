module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "Anticoncentration of Random
   Sums in $\mathbb{Z}_p$", arXiv:2602.16595 (v1), https://arxiv.org/abs/2602.16595. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2602_16595.Defs

import PaperLib.Combinatorics.Additive.SymmetricIntervalMajorization
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.SharpConstant
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Integer Anticoncentration Inequalities for Sums of Independent Uniform Variables

This module formalizes the integer anticoncentration results and supporting tools of Section 2
of Simone Costa, *Anticoncentration of Random Sums in $\mathbb{Z}_p$* (`arXiv:2602.16595v1`):

1. **Leader–Radcliffe interval rearrangement inequality** (`leader_radcliffe_le`,
   `leader_radcliffe_mode_eq`, `leader_radcliffe`): for independent random variables uniform on a
   nonempty finite integer set `A : Finset ℤ`, the maximum point mass of their `ℓ`-fold sum is
   bounded above by the maximum real point mass of the `ℓ`-fold sum of independent variables
   uniform on `centeredProgression A.card`, which is attained at `leaderRadcliffeMode A.card ℓ`
   (proved under standard Lean axioms). We also prove
   `not_leader_radcliffe_max_int_even_card_odd_len`, showing on `A = {1, 2}` and `ℓ = 3` that
   restricting the middle supremum to integer values collapses it to `0` while the left and right
   sides equal `3 / 8`.
2. **Quantitative i.i.d. Berry–Esseen bound with Shevtsova's `0.4748` constant** (`berry_esseen`,
   `exists_berry_esseen_constant`): derived from the published Shevtsova `megatheorem` pillar
   `ProbabilityTheory.abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova`.
3. **General-`ℓ` integer anticoncentration bound** (`intAnticoncentrationConst`,
   `anticoncentration_int_uniform`, `exists_anticoncentration_int_uniform`,
   `anticoncentration_int_uniform_eventually`): for `2 ≤ A.card` and `2 ≤ ℓ`, the maximum point
   mass of the `ℓ`-fold sum is bounded by `D / (|A| * √(ℓ - 1))` with explicit constant
   `intAnticoncentrationConst = 112`, proved unconditionally under standard Lean axioms via
   `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate` (zero megatheorem dependencies),
   together with the single-point counterexample `not_exists_anticoncentration_int_card_one` for
   `A.card = 1`.
4. **Sharp three-summand integer anticoncentration bound** (`tupleSumCount_int_three_le`,
   `anticoncentration_int_three`): for any nonempty `A : Finset ℤ`, the maximum point mass of a
   `3`-fold independent uniform sum on `A` is at most `(3 + 1 / |A| ^ 2) / (4 * |A|)`, proved
   under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_16595.leader_radcliffe_mode_eq`,
  `Papers.arxiv_2602_16595.leader_radcliffe_le`,
  `Papers.arxiv_2602_16595.leader_radcliffe`,
  `Papers.arxiv_2602_16595.not_leader_radcliffe_max_int_even_card_odd_len`
* `Papers.arxiv_2602_16595.berry_esseen`,
  `Papers.arxiv_2602_16595.exists_berry_esseen_constant`
* `Papers.arxiv_2602_16595.intAnticoncentrationConst`,
  `Papers.arxiv_2602_16595.anticoncentration_int_uniform`,
  `Papers.arxiv_2602_16595.exists_anticoncentration_int_uniform`,
  `Papers.arxiv_2602_16595.anticoncentration_int_uniform_eventually`,
  `Papers.arxiv_2602_16595.not_exists_anticoncentration_int_card_one`
* `Papers.arxiv_2602_16595.tupleSumCount_int_three_le`,
  `Papers.arxiv_2602_16595.anticoncentration_int_three`

## Source correspondence

* `Anticoncentration.tex`, lines 134–138:
  `leader_radcliffe_le`, `leader_radcliffe_mode_eq`, `leader_radcliffe`,
  `not_leader_radcliffe_max_int_even_card_odd_len`.
* `Anticoncentration.tex`, lines 140–151:
  `berry_esseen`, `exists_berry_esseen_constant`.
* `Anticoncentration.tex`, lines 153–194:
  `intAnticoncentrationConst`, `anticoncentration_int_uniform`,
  `exists_anticoncentration_int_uniform`, `anticoncentration_int_uniform_eventually`,
  `not_exists_anticoncentration_int_card_one`.
* `Anticoncentration.tex`, lines 196–218:
  `tupleSumCount_int_three_le`, `anticoncentration_int_three`.

## Formalization Notes

See `README.md#formalization-notes` for:
* Restriction of the middle maximum in `\label{LRthm}` (line 135) to `x ∈ ℤ` when `|A|` is even
  and `ℓ` is odd (`not_leader_radcliffe_max_int_even_card_odd_len`).
* Omission of `|A| ≥ 2` in `\label{Z,ell,epsilon}` (lines 153–157) at singleton support
  `A = {0}` (`not_exists_anticoncentration_int_card_one`).
-/

public section

namespace Papers.arxiv_2602_16595

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

universe u

/-! ### 1. Leader–Radcliffe Inequality and Half-Integer Counterexample -/

private lemma measureReal_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma bddAbove_range_measureReal {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : α → Set Ω) :
    BddAbove (Set.range fun x : α ↦ P.real (E x)) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact measureReal_le_one P (E x)⟩

private lemma aemeasurable_uniformTupleCoord {α : Type*} [MeasurableSpace α] {ℓ : ℕ}
    (μ : Measure (Fin ℓ → α)) (i : Fin ℓ) :
    AEMeasurable (uniformTupleCoord (α := α) ℓ i) μ := by
  have heq : uniformTupleCoord (α := α) ℓ i = fun ω ↦ ω i :=
    funext (uniformTupleCoord_apply ℓ i)
  rw [heq]
  exact (measurable_pi_apply i).aemeasurable

private lemma tupleSumCount_int_eq (A : Finset ℤ) (ℓ : ℕ) (x : ℤ) :
    tupleSumCount A ℓ x = Finset.intTupleSumCount A ℓ x := by
  rw [tupleSumCount_eq_card_tupleSumFinset, tupleSumFinset_def, Finset.intTupleSumCount_def]

private lemma tupleSumCount_centeredProgression_eq (n ℓ : ℕ) (k : ℤ) :
    tupleSumCount (centeredProgression n) ℓ ((k : ℝ) - (ℓ : ℝ) * ((n : ℝ) - 1) / 2) =
      Finset.intTupleSumCount (Ico (0 : ℤ) n) ℓ k := by
  classical
  rw [tupleSumCount_eq_card_tupleSumFinset, tupleSumFinset_def, Finset.intTupleSumCount_def]
  symm
  let c : ℝ := ((n : ℝ) - 1) / 2
  refine Finset.card_bij (fun a _ i ↦ (a i : ℝ) - c) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Fintype.mem_piFinset] at ha ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := Finset.mem_Ico.mp (ha.1 i)
      rw [mem_centeredProgression_iff]
      refine ⟨(a i).toNat, by omega, ?_⟩
      have hcast : (((a i).toNat : ℕ) : ℝ) = (a i : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hi.1
      rw [hcast]
    · calc
        ∑ i : Fin ℓ, ((a i : ℝ) - c)
          = (∑ i : Fin ℓ, (a i : ℝ)) - ∑ _i : Fin ℓ, c := Finset.sum_sub_distrib _ _
        _ = ((∑ i : Fin ℓ, a i : ℤ) : ℝ) - (ℓ : ℝ) * c := by simp
        _ = (k : ℝ) - (ℓ : ℝ) * ((n : ℝ) - 1) / 2 := by
            rw [ha.2]; dsimp [c]; ring
  · intro a₁ _ a₂ _ h
    funext i
    have hi := congr_fun h i
    exact Int.cast_injective (α := ℝ) (by linarith)
  · intro b hb
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hb
    have hex : ∀ i : Fin ℓ, ∃ j < n, (j : ℝ) - c = b i := fun i ↦
      mem_centeredProgression_iff.mp (hb.1 i)
    let a : Fin ℓ → ℤ := fun i ↦ Int.ofNat (Classical.choose (hex i))
    have ha_lt : ∀ i, Classical.choose (hex i) < n := fun i ↦
      (Classical.choose_spec (hex i)).1
    have ha_eq : ∀ i, (a i : ℝ) - c = b i := fun i ↦ by
      simpa [a] using (Classical.choose_spec (hex i)).2
    refine ⟨a, ?_, funext ha_eq⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ha_lt i)⟩, ?_⟩
    apply Int.cast_injective (α := ℝ)
    have hsum : ∑ i : Fin ℓ, ((a i : ℝ) - c) = ∑ i : Fin ℓ, b i :=
      Finset.sum_congr rfl fun i _ ↦ ha_eq i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Int.cast_sum, hb.2] at hsum
    dsimp [c] at hsum
    linarith

private lemma tupleSumCount_centeredProgression_le_mode {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) (x : ℝ) :
    tupleSumCount (centeredProgression n) ℓ x ≤
      tupleSumCount (centeredProgression n) ℓ (leaderRadcliffeMode n ℓ) := by
  have hmode : tupleSumCount (centeredProgression n) ℓ (leaderRadcliffeMode n ℓ) =
      Finset.intTupleSumCount (Ico (0 : ℤ) n) ℓ ((ℓ * (n - 1) / 2 : ℕ) : ℤ) := by
    rw [leaderRadcliffeMode_eq_floor_sub n ℓ hn, ← Int.cast_natCast (ℓ * (n - 1) / 2)]
    exact tupleSumCount_centeredProgression_eq n ℓ ((ℓ * (n - 1) / 2 : ℕ) : ℤ)
  rw [hmode]
  by_cases hpos : 0 < tupleSumCount (centeredProgression n) ℓ x
  · classical
    rw [tupleSumCount_eq_card_tupleSumFinset, Finset.card_pos] at hpos
    obtain ⟨b, hb⟩ := hpos
    rw [mem_tupleSumFinset_iff] at hb
    have hex : ∀ i : Fin ℓ, ∃ j < n, (j : ℝ) - ((n : ℝ) - 1) / 2 = b i := fun i ↦
      mem_centeredProgression_iff.mp (hb.1 i)
    let k : ℤ := ∑ i : Fin ℓ, Int.ofNat (Classical.choose (hex i))
    have hx : x = (k : ℝ) - (ℓ : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [← hb.2, ← Finset.sum_congr rfl fun i _ ↦ (Classical.choose_spec (hex i)).2,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [k, Int.ofNat_eq_natCast, Int.cast_sum, Int.cast_natCast]
      ring
    rw [hx, tupleSumCount_centeredProgression_eq]
    exact Finset.card_pi_sum_range_eq_le_mid hn ℓ k
  · omega

/-- For `ℓ` independent random variables uniform on `centeredProgression n` (`1 ≤ n`), the
supremum of real point masses of their sum equals the point mass at `leaderRadcliffeMode n ℓ`. -/
theorem leader_radcliffe_mode_eq {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n ℓ : ℕ} (hn : 1 ≤ n)
    {Ytilde : Fin ℓ → Ω' → ℝ} (hind' : iIndepFun Ytilde P')
    (hY' : ∀ i : Fin ℓ, AEMeasurable (Ytilde i) P')
    (hmap' : ∀ i : Fin ℓ, P'.map (Ytilde i) = uniformOn (centeredProgression n : Set ℝ)) :
    sSup (Set.range fun x : ℝ ↦ P'.real {ω' | ∑ i : Fin ℓ, Ytilde i ω' = x}) =
      P'.real {ω' | ∑ i : Fin ℓ, Ytilde i ω' = leaderRadcliffeMode n ℓ} := by
  have hne : (centeredProgression n).Nonempty := centeredProgression_nonempty hn
  refine le_antisymm ?_
    (le_csSup (bddAbove_range_measureReal P' _) ⟨leaderRadcliffeMode n ℓ, rfl⟩)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [measureReal_sum_eq_card_div_of_uniformOn hne hind' hY' hmap' x,
    measureReal_sum_eq_card_div_of_uniformOn hne hind' hY' hmap' (leaderRadcliffeMode n ℓ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast tupleSumCount_centeredProgression_le_mode hn ℓ x

/-- **Leader–Radcliffe rearrangement upper bound**: for `ℓ` independent random variables `Y`
uniform on a nonempty `A : Finset ℤ` and `ℓ` independent random variables `Ytilde` uniform on
`centeredProgression A.card`, the supremum of integer point masses of `∑ Y i` is at most the
supremum of real point masses of `∑ Ytilde i`. -/
theorem leader_radcliffe_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {A : Finset ℤ} (hA : A.Nonempty) {ℓ : ℕ}
    {Y : Fin ℓ → Ω → ℤ} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set ℤ))
    {Ytilde : Fin ℓ → Ω' → ℝ} (hind' : iIndepFun Ytilde P')
    (hY' : ∀ i : Fin ℓ, AEMeasurable (Ytilde i) P')
    (hmap' : ∀ i : Fin ℓ,
      P'.map (Ytilde i) = uniformOn (centeredProgression A.card : Set ℝ)) :
    sSup (Set.range fun x : ℤ ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
      sSup (Set.range fun x : ℝ ↦ P'.real {ω' | ∑ i : Fin ℓ, Ytilde i ω' = x}) := by
  have hn : 1 ≤ A.card := Finset.card_pos.mpr hA
  have hne' : (centeredProgression A.card).Nonempty := centeredProgression_nonempty hn
  rw [leader_radcliffe_mode_eq hn hind' hY' hmap']
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [measureReal_sum_eq_card_div_of_uniformOn hA hind hY hmap x,
    measureReal_sum_eq_card_div_of_uniformOn hne' hind' hY' hmap' (leaderRadcliffeMode A.card ℓ),
    card_centeredProgression, tupleSumCount_int_eq,
    leaderRadcliffeMode_eq_floor_sub A.card ℓ hn, ← Int.cast_natCast (ℓ * (A.card - 1) / 2),
    tupleSumCount_centeredProgression_eq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_pi_sum_eq_le_range_mid hA ℓ x

/-- **Leader–Radcliffe theorem**: combined majorization bound and explicit mode equality for
sums of independent uniform random variables on `A : Finset ℤ` against
`centeredProgression |A|`. -/
theorem leader_radcliffe {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {A : Finset ℤ} (hA : A.Nonempty) {ℓ : ℕ}
    {Y : Fin ℓ → Ω → ℤ} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set ℤ))
    {Ytilde : Fin ℓ → Ω' → ℝ} (hind' : iIndepFun Ytilde P')
    (hY' : ∀ i : Fin ℓ, AEMeasurable (Ytilde i) P')
    (hmap' : ∀ i : Fin ℓ,
      P'.map (Ytilde i) = uniformOn (centeredProgression A.card : Set ℝ)) :
    sSup (Set.range fun x : ℤ ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
        sSup (Set.range fun x : ℝ ↦ P'.real {ω' | ∑ i : Fin ℓ, Ytilde i ω' = x}) ∧
      sSup (Set.range fun x : ℝ ↦ P'.real {ω' | ∑ i : Fin ℓ, Ytilde i ω' = x}) =
        P'.real {ω' | ∑ i : Fin ℓ, Ytilde i ω' = leaderRadcliffeMode A.card ℓ} :=
  ⟨leader_radcliffe_le hA hind hY hmap hind' hY' hmap',
    leader_radcliffe_mode_eq (Finset.card_pos.mpr hA) hind' hY' hmap'⟩

/-- Counterexample showing that when `|A| = 2` (`A = {1, 2}`) and `ℓ = 3`, restricting the
supremum of `P'[∑ Ytilde i = x]` to integer targets `x : ℤ` yields `0`, whereas both
`sSup_{x : ℤ} P[∑ Y i = x]` and `P'[∑ Ytilde i = leaderRadcliffeMode 2 3]` equal `3 / 8`. -/
theorem not_leader_radcliffe_max_int_even_card_odd_len :
    let A : Finset ℤ := {1, 2}
    let P := uniformTupleMeasure A 3
    let Y := uniformTupleCoord (α := ℤ) 3
    let P' := uniformTupleMeasure (centeredProgression 2) 3
    let Ytilde := uniformTupleCoord (α := ℝ) 3
    sSup (Set.range fun x : ℤ ↦ P'.real {ω' | ∑ i : Fin 3, Ytilde i ω' = (x : ℝ)}) = 0 ∧
      sSup (Set.range fun x : ℤ ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) = 3 / 8 ∧
      P'.real {ω' | ∑ i : Fin 3, Ytilde i ω' = leaderRadcliffeMode 2 3} = 3 / 8 ∧
      ¬ (sSup (Set.range fun x : ℤ ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
          sSup (Set.range fun x : ℤ ↦ P'.real {ω' | ∑ i : Fin 3, Ytilde i ω' = (x : ℝ)})) := by
  dsimp only
  let A : Finset ℤ := {1, 2}
  have hA : A.Nonempty := by simp [A]
  have hA_card : A.card = 2 := by decide
  have hcp : (centeredProgression 2).Nonempty := centeredProgression_nonempty (by omega)
  have hP : IsProbabilityMeasure (uniformTupleMeasure A 3) :=
    isProbabilityMeasure_uniformTupleMeasure hA 3
  have hP' : IsProbabilityMeasure (uniformTupleMeasure (centeredProgression 2) 3) :=
    isProbabilityMeasure_uniformTupleMeasure hcp 3
  have hY_meas : ∀ i : Fin 3,
      AEMeasurable (uniformTupleCoord (α := ℤ) 3 i) (uniformTupleMeasure A 3) :=
    fun i ↦ aemeasurable_uniformTupleCoord _ i
  have hYt_meas : ∀ i : Fin 3,
      AEMeasurable (uniformTupleCoord (α := ℝ) 3 i)
        (uniformTupleMeasure (centeredProgression 2) 3) :=
    fun i ↦ aemeasurable_uniformTupleCoord _ i
  have hzero_int : ∀ x : ℤ,
      (uniformTupleMeasure (centeredProgression 2) 3).real
        {ω' | ∑ i : Fin 3, uniformTupleCoord (α := ℝ) 3 i ω' = (x : ℝ)} = 0 := by
    intro x
    rw [measureReal_sum_eq_card_div_of_uniformOn hcp (iIndepFun_uniformTupleCoord hcp 3)
      hYt_meas (map_uniformTupleCoord hcp 3) (x : ℝ)]
    have hcnt0 : tupleSumCount (centeredProgression 2) 3 (x : ℝ) = 0 := by
      classical
      rw [tupleSumCount_eq_card_tupleSumFinset, tupleSumFinset_def, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro b hb hsum
      rw [Fintype.mem_piFinset] at hb
      obtain ⟨j0, hj0, h0⟩ := mem_centeredProgression_iff.mp (hb 0)
      obtain ⟨j1, hj1, h1⟩ := mem_centeredProgression_iff.mp (hb 1)
      obtain ⟨j2, hj2, h2⟩ := mem_centeredProgression_iff.mp (hb 2)
      rw [Fin.sum_univ_three, ← h0, ← h1, ← h2] at hsum
      have h2x : ((2 * ((j0 : ℤ) + (j1 : ℤ) + (j2 : ℤ)) - 3 : ℤ) : ℝ) = ((2 * x : ℤ) : ℝ) := by
        push_cast
        linarith
      have hint := Int.cast_injective h2x
      omega
    simp [hcnt0]
  have hsSup_int_zero :
      sSup (Set.range fun x : ℤ ↦
        (uniformTupleMeasure (centeredProgression 2) 3).real
          {ω' | ∑ i : Fin 3, uniformTupleCoord (α := ℝ) 3 i ω' = (x : ℝ)}) = 0 := by
    have hrange : (Set.range fun x : ℤ ↦
        (uniformTupleMeasure (centeredProgression 2) 3).real
          {ω' | ∑ i : Fin 3, uniformTupleCoord (α := ℝ) 3 i ω' = (x : ℝ)}) = {0} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact Set.mem_singleton_iff.mpr (hzero_int x)
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        exact ⟨0, (hzero_int 0).trans hy.symm⟩
    rw [hrange, csSup_singleton]
  have hmode_val :
      (uniformTupleMeasure (centeredProgression 2) 3).real
        {ω' | ∑ i : Fin 3, uniformTupleCoord (α := ℝ) 3 i ω' = leaderRadcliffeMode 2 3} =
        3 / 8 := by
    rw [measureReal_sum_eq_card_div_of_uniformOn hcp (iIndepFun_uniformTupleCoord hcp 3)
      hYt_meas (map_uniformTupleCoord hcp 3) (leaderRadcliffeMode 2 3),
      card_centeredProgression, leaderRadcliffeMode_eq_floor_sub 2 3 (by omega),
      ← Int.cast_natCast (3 * (2 - 1) / 2), tupleSumCount_centeredProgression_eq]
    have hico :
        Finset.intTupleSumCount (Ico (0 : ℤ) (2 : ℕ)) 3 ((3 * (2 - 1) / 2 : ℕ) : ℤ) = 3 := by
      rw [Finset.intTupleSumCount_def]
      decide
    rw [hico]
    norm_num
  have hsSup_A :
      sSup (Set.range fun x : ℤ ↦
        (uniformTupleMeasure A 3).real
          {ω | ∑ i : Fin 3, uniformTupleCoord (α := ℤ) 3 i ω = x}) = 3 / 8 := by
    refine le_antisymm ?_ ?_
    · have hcpA : (centeredProgression A.card).Nonempty :=
        centeredProgression_nonempty (by omega)
      have hP'A : IsProbabilityMeasure (uniformTupleMeasure (centeredProgression A.card) 3) :=
        isProbabilityMeasure_uniformTupleMeasure hcpA 3
      have hle := leader_radcliffe_le hA (iIndepFun_uniformTupleCoord hA 3) hY_meas
        (map_uniformTupleCoord hA 3)
        (Ytilde := uniformTupleCoord (α := ℝ) 3)
        (P' := uniformTupleMeasure (centeredProgression A.card) 3)
        (iIndepFun_uniformTupleCoord hcpA 3)
        (fun i ↦ aemeasurable_uniformTupleCoord _ i)
        (map_uniformTupleCoord hcpA 3)
      rw [leader_radcliffe_mode_eq (by omega)
        (iIndepFun_uniformTupleCoord hcpA 3)
        (fun i ↦ aemeasurable_uniformTupleCoord _ i)
        (map_uniformTupleCoord hcpA 3)] at hle
      rw [hA_card] at hle
      exact hle.trans_eq hmode_val
    · refine le_trans ?_
        (le_csSup (bddAbove_range_measureReal (uniformTupleMeasure A 3) _) ⟨4, rfl⟩)
      dsimp only
      rw [measureReal_sum_eq_card_div_of_uniformOn hA (iIndepFun_uniformTupleCoord hA 3)
        hY_meas (map_uniformTupleCoord hA 3) 4, tupleSumCount_int_eq, hA_card]
      have hc4 : Finset.intTupleSumCount A 3 4 = 3 := by
        rw [Finset.intTupleSumCount_def]
        decide
      rw [hc4]
      norm_num
  refine ⟨hsSup_int_zero, hsSup_A, hmode_val, ?_⟩
  rw [hsSup_A, hsSup_int_zero]
  norm_num

/-! ### 2. Quantitative i.i.d. Berry–Esseen Bound -/

/-- **Berry–Esseen inequality with Shevtsova's `0.4748` constant**: for `ℓ' ≥ 1` mutually
independent, identically distributed centered real random variables `Y : Fin ℓ' → Ω → ℝ` with
second moment `σ ^ 2` (`0 < σ`) and integrable third absolute moment, the Kolmogorov distance
between `(1 / (σ * √ℓ')) * ∑ j, Y j` and the standard normal distribution is at most
`(4748 / 10000) * (E[|Y_0| ^ 3] / σ ^ 3) / √ℓ'`. -/
theorem berry_esseen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℓ' : ℕ} (hℓ' : 1 ≤ ℓ') {Y : Fin ℓ' → Ω → ℝ} {σ : ℝ}
    (hind : iIndepFun Y P)
    (hident : ∀ j : Fin ℓ', IdentDistrib (Y j) (Y ⟨0, hℓ'⟩) P P)
    (hmean : ∫ ω, Y ⟨0, hℓ'⟩ ω ∂P = 0)
    (hσ : 0 < σ) (hvar : ∫ ω, (Y ⟨0, hℓ'⟩ ω) ^ 2 ∂P = σ ^ 2)
    (hint3 : Integrable (fun ω ↦ |Y ⟨0, hℓ'⟩ ω| ^ 3) P) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | 1 / (σ * Real.sqrt (ℓ' : ℝ)) * ∑ j : Fin ℓ', Y j ω ≤ x} -
          cdf (gaussianReal 0 1) x|) ≤
      (4748 / 10000 : ℝ) * ((∫ ω, |Y ⟨0, hℓ'⟩ ω| ^ 3 ∂P) / σ ^ 3) / Real.sqrt (ℓ' : ℝ) := by
  have h :=
    ProbabilityTheory.sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova_of_sigma
      hℓ' hind hident hmean hσ hvar hint3
  simp only [one_div]
  exact h.trans_eq (by ring)

/-- Existential formulation of the i.i.d. Berry–Esseen theorem asserting an absolute constant
`0 < C ≤ 4748 / 10000` uniformly valid across all probability spaces and sample sizes `1 ≤ ℓ'`. -/
theorem exists_berry_esseen_constant :
    ∃ C : ℝ, 0 < C ∧ C ≤ 4748 / 10000 ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {ℓ' : ℕ} (hℓ' : 1 ≤ ℓ') (Y : Fin ℓ' → Ω → ℝ) {σ : ℝ},
        iIndepFun Y P →
        (∀ j : Fin ℓ', IdentDistrib (Y j) (Y ⟨0, hℓ'⟩) P P) →
        ∫ ω, Y ⟨0, hℓ'⟩ ω ∂P = 0 →
        0 < σ →
        ∫ ω, (Y ⟨0, hℓ'⟩ ω) ^ 2 ∂P = σ ^ 2 →
        Integrable (fun ω ↦ |Y ⟨0, hℓ'⟩ ω| ^ 3) P →
        sSup (Set.range fun x : ℝ ↦
            |P.real {ω | 1 / (σ * Real.sqrt (ℓ' : ℝ)) * ∑ j : Fin ℓ', Y j ω ≤ x} -
              cdf (gaussianReal 0 1) x|) ≤
          C * ((∫ ω, |Y ⟨0, hℓ'⟩ ω| ^ 3 ∂P) / σ ^ 3) / Real.sqrt (ℓ' : ℝ) := by
  refine ⟨4748 / 10000, by norm_num, le_rfl, ?_⟩
  intro Ω _ P _ ℓ' hℓ' Y σ hind hident hmean hσ hvar hint3
  exact berry_esseen hℓ' hind hident hmean hσ hvar hint3

/-! ### 3. General-`ℓ` Integer Anticoncentration Bound -/

/-- Explicit absolute constant `D = 112` in the integer uniform anticoncentration bound
`max_{x ∈ ℤ} P[∑ Y_i = x] ≤ D / (|A| * √(ℓ - 1))` proved under standard Lean axioms. -/
noncomputable def intAnticoncentrationConst : ℝ := 112

/-- Definitional value `intAnticoncentrationConst = 112`. -/
theorem intAnticoncentrationConst_def : intAnticoncentrationConst = 112 := by
  rfl

/-- Positivity of `intAnticoncentrationConst`. -/
theorem intAnticoncentrationConst_pos : 0 < intAnticoncentrationConst := by
  rw [intAnticoncentrationConst_def]
  norm_num

private lemma sum_range_cast_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_cast_sq_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_Ico_centered_eq_zero (n : ℕ) :
    ∑ z ∈ Ico (0 : ℤ) n, ((z : ℝ) - ((n : ℝ) - 1) / 2) = 0 := by
  have hmap : Ico (0 : ℤ) n = (Finset.range n).map ⟨Nat.cast, Nat.cast_injective⟩ := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h0, hn⟩ ↦ ⟨z.toNat, by omega, Int.toNat_of_nonneg h0⟩,
      fun ⟨k, hk, hkz⟩ ↦ by subst hkz; omega⟩
  rw [hmap, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Int.cast_natCast, Finset.sum_sub_distrib,
    sum_range_cast_real, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private lemma sum_Ico_centered_sq (n : ℕ) :
    ∑ z ∈ Ico (0 : ℤ) n, ((z : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  have hmap : Ico (0 : ℤ) n = (Finset.range n).map ⟨Nat.cast, Nat.cast_injective⟩ := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h0, hn⟩ ↦ ⟨z.toNat, by omega, Int.toNat_of_nonneg h0⟩,
      fun ⟨k, hk, hkz⟩ ↦ by subst hkz; omega⟩
  rw [hmap, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Int.cast_natCast]
  let c : ℝ := ((n : ℝ) - 1) / 2
  have hexp : ∀ k ∈ Finset.range n,
      ((k : ℝ) - c) ^ 2 = (k : ℝ) ^ 2 - 2 * c * (k : ℝ) + c ^ 2 := fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_range_cast_sq_real, sum_range_cast_real, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  dsimp [c]
  ring

private lemma abs_cdf_gaussianReal_zero_one_sub_le (x y : ℝ) :
    |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y| ≤ |x - y| := by
  have h := ProbabilityTheory.abs_cdf_gaussianReal_sub_le 0 (v := 1) one_ne_zero x y
  refine h.trans ?_
  have hpi : (1 : ℝ) ≤ 2 * Real.pi * (1 : NNReal) := by
    push_cast
    linarith [Real.pi_gt_three]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (1 : NNReal)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hpi
  have hinv : (Real.sqrt (2 * Real.pi * (1 : NNReal)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hsqrt
  nlinarith [abs_nonneg (x - y)]

private lemma intTupleSumCount_Ico_succ_le_const_div_sqrt {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (K : ℤ) :
    (Finset.intTupleSumCount (Ico (0 : ℤ) n) (m + 1) K : ℝ) / (n : ℝ) ^ (m + 1) ≤
      intAnticoncentrationConst / ((n : ℝ) * Real.sqrt (m : ℝ)) := by
  let I₀ : Finset ℤ := Ico (0 : ℤ) n
  have hI₀_card : I₀.card = n := by
    simp [I₀, Int.card_Ico]
  have hI₀_ne : I₀.Nonempty := by
    rw [← Finset.card_pos, hI₀_card]
    omega
  let Q : Measure (Fin m → ℤ) := uniformTupleMeasure I₀ m
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_uniformTupleMeasure hI₀_ne m
  have hZ_indep : iIndepFun (uniformTupleCoord (α := ℤ) m) Q :=
    iIndepFun_uniformTupleCoord hI₀_ne m
  have hZ_meas : ∀ j : Fin m, AEMeasurable (uniformTupleCoord (α := ℤ) m j) Q :=
    fun j ↦ aemeasurable_uniformTupleCoord Q j
  have hZ_map : ∀ j : Fin m, Q.map (uniformTupleCoord (α := ℤ) m j) = uniformOn (I₀ : Set ℤ) :=
    map_uniformTupleCoord hI₀_ne m
  -- Step 1: Convolution identity reducing `(m + 1)`-sum to `m`-sum interval
  have hconv : (Finset.intTupleSumCount I₀ (m + 1) K : ℝ) / (n : ℝ) ^ (m + 1) =
      (1 / (n : ℝ)) *
        Q.real {ω | (K : ℝ) - (n : ℝ) < ∑ j : Fin m, (ω j : ℝ) ∧
          ∑ j : Fin m, (ω j : ℝ) ≤ (K : ℝ)} := by
    rw [Finset.intTupleSumCount_succ, Nat.cast_sum, pow_succ, div_mul_eq_div_div,
      one_div_mul_eq_div]
    congr 1
    rw [Finset.sum_div]
    have hterm : ∀ b ∈ I₀,
        (Finset.intTupleSumCount I₀ m (K - b) : ℝ) / (n : ℝ) ^ m =
          Q.real {ω | ∑ j : Fin m, ω j = K - b} := fun b _ ↦ by
      have hm_eq :=
        measureReal_sum_eq_card_div_of_uniformOn hI₀_ne hZ_indep hZ_meas hZ_map (K - b)
      simp only [uniformTupleCoord_apply, tupleSumCount_int_eq, hI₀_card] at hm_eq
      exact hm_eq.symm
    rw [Finset.sum_congr rfl hterm]
    have hdisj : (I₀ : Set ℤ).PairwiseDisjoint
        (fun b : ℤ ↦ ({ω : Fin m → ℤ | ∑ j : Fin m, ω j = K - b} : Set (Fin m → ℤ))) := by
      intro b₁ _ b₂ _ hne
      refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
      simp only [Set.mem_ofPred_eq] at h₁ h₂
      omega
    have hmeas_cell : ∀ b ∈ I₀,
        MeasurableSet ({ω : Fin m → ℤ | ∑ j : Fin m, ω j = K - b} : Set (Fin m → ℤ)) :=
      fun _ _ ↦ (Set.to_countable _).measurableSet
    rw [← measureReal_biUnion_finset hdisj hmeas_cell]
    congr 1
    ext ω
    simp only [Set.mem_iUnion, exists_prop, I₀, Finset.mem_Ico, Set.mem_ofPred_eq, ← Int.cast_sum]
    constructor
    · rintro ⟨b, ⟨hb0, hbn⟩, hsum⟩
      have h1 : K - (n : ℤ) < ∑ j : Fin m, ω j := by omega
      have h2 : ∑ j : Fin m, ω j ≤ K := by omega
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨hgt, hle⟩
      have h1 : K - (n : ℤ) < ∑ j : Fin m, ω j := by exact_mod_cast hgt
      have h2 : ∑ j : Fin m, ω j ≤ K := by exact_mod_cast hle
      exact ⟨K - ∑ j : Fin m, ω j, ⟨by omega, by omega⟩, by omega⟩
  -- Step 2: Centered coordinates `X : ℕ → (Fin m → ℤ) → ℝ` and their exact moments
  let c : ℝ := ((n : ℝ) - 1) / 2
  let shift : ℤ → ℝ := fun z ↦ (z : ℝ) - c
  let X : ℕ → (Fin m → ℤ) → ℝ := fun j ω ↦ if hj : j < m then shift (ω ⟨j, hj⟩) else 0
  have hX_meas : ∀ j < m, AEMeasurable (X j) Q := fun j _ ↦
    (measurable_of_countable (X j)).aemeasurable
  have hind_X : iIndepFun ((Finset.range m).restrict X) Q := by
    let emb : Finset.range m → Fin m := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hemb : Function.Injective emb := fun j₁ j₂ h ↦
      Subtype.ext (congrArg Fin.val h)
    have hcomp := (hZ_indep.comp (fun _ : Fin m ↦ shift)
      (fun _ ↦ measurable_of_countable shift)).precomp hemb
    convert hcomp using 1
    ext ⟨j, hj⟩ ω
    have hjm : j < m := Finset.mem_range.mp hj
    simp [Finset.restrict, X, hjm, emb]
  have hint_g : ∀ (g : ℝ → ℝ) (j : ℕ) (_hj : j < m),
      Integrable (fun ω ↦ g (X j ω)) Q ∧
        ∫ ω, g (X j ω) ∂Q = (n : ℝ)⁻¹ * ∑ z ∈ I₀, g (shift z) := by
    intro g j hj
    have heq : (fun ω : Fin m → ℤ ↦ g (X j ω)) =
        fun ω ↦ (g ∘ shift) (uniformTupleCoord (α := ℤ) m ⟨j, hj⟩ ω) := by
      ext ω; simp [X, hj]
    rw [heq]
    have hmeas_gs : AEMeasurable (g ∘ shift) (Q.map (uniformTupleCoord (α := ℤ) m ⟨j, hj⟩)) :=
      (measurable_of_countable (g ∘ shift)).aemeasurable
    have hint_u : Integrable (g ∘ shift) (uniformOn (I₀ : Set ℤ)) :=
      Finset.integrable_uniformOn_finset I₀ (g ∘ shift)
    refine ⟨?_, ?_⟩
    · rw [← hZ_map ⟨j, hj⟩] at hint_u
      exact hint_u.comp_aemeasurable (hZ_meas ⟨j, hj⟩)
    · rw [← integral_map (hZ_meas ⟨j, hj⟩) hmeas_gs.aestronglyMeasurable, hZ_map ⟨j, hj⟩,
        Finset.integral_uniformOn_finset, hI₀_card, smul_eq_mul]
      rfl
  have hint3 : ∀ j < m, Integrable (fun ω ↦ |X j ω| ^ 3) Q :=
    fun j hj ↦ (hint_g (fun y ↦ |y| ^ 3) j hj).1
  have hmean : ∀ j < m, ∫ ω, X j ω ∂Q = 0 := fun j hj ↦ by
    rw [(hint_g (fun y ↦ y) j hj).2]
    dsimp [I₀, shift, c]
    rw [sum_Ico_centered_eq_zero, mul_zero]
  let σ2 : ℝ := ((n : ℝ) ^ 2 - 1) / 12
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hvar_j : ∀ j < m, ∫ ω, X j ω ^ 2 ∂Q = σ2 := fun j hj ↦ by
    rw [(hint_g (fun y ↦ y ^ 2) j hj).2]
    dsimp [shift, c, σ2]
    rw [sum_Ico_centered_sq]
    field_simp
  have hσ2_ge : (n : ℝ) ^ 2 / 16 ≤ σ2 := by
    dsimp [σ2]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (by positivity) hσ2_ge
  let B : ℝ := ∑ j ∈ Finset.range m, ∫ ω, X j ω ^ 2 ∂Q
  have hB_eq : B = (m : ℝ) * σ2 := by
    dsimp [B]
    rw [Finset.sum_congr rfl fun j hj ↦ hvar_j j (Finset.mem_range.mp hj), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hB_pos : 0 < B := by
    rw [hB_eq]
    positivity
  have hsqrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hsqrtB_ge : (n : ℝ) / 4 * Real.sqrt (m : ℝ) ≤ Real.sqrt B := by
    have hle : ((n : ℝ) / 4) ^ 2 * (m : ℝ) ≤ B := by
      rw [hB_eq]
      nlinarith
    calc
      (n : ℝ) / 4 * Real.sqrt (m : ℝ)
        = Real.sqrt (((n : ℝ) / 4) ^ 2) * Real.sqrt (m : ℝ) := by
            rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (((n : ℝ) / 4) ^ 2 * (m : ℝ)) :=
            (Real.sqrt_mul (by positivity) (m : ℝ)).symm
      _ ≤ Real.sqrt B := Real.sqrt_le_sqrt hle
  have hmom3_le : ∑ j ∈ Finset.range m, ∫ ω, |X j ω| ^ 3 ∂Q ≤ (n : ℝ) / 2 * B := by
    have hj_le : ∀ j ∈ Finset.range m,
        ∫ ω, |X j ω| ^ 3 ∂Q ≤ (n : ℝ) / 2 * ∫ ω, X j ω ^ 2 ∂Q := by
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      rw [(hint_g (fun y ↦ |y| ^ 3) j hjm).2, (hint_g (fun y ↦ y ^ 2) j hjm).2]
      rw [show (n : ℝ) / 2 * ((n : ℝ)⁻¹ * ∑ z ∈ I₀, shift z ^ 2) =
          (n : ℝ)⁻¹ * ∑ z ∈ I₀, ((n : ℝ) / 2 * shift z ^ 2) by
        rw [← Finset.mul_sum]; ring]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz ↦ ?_) (by positivity)
      have hz_mem := Finset.mem_Ico.mp hz
      have hz0 : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_mem.1
      have hzn : (z : ℝ) ≤ (n : ℝ) - 1 := by
        have hlt : z ≤ (n : ℤ) - 1 := by omega
        exact_mod_cast hlt
      have habs : |shift z| ≤ (n : ℝ) / 2 := by
        rw [abs_le]
        dsimp [shift, c]
        constructor <;> linarith
      calc
        |shift z| ^ 3 = |shift z| * shift z ^ 2 := by
          rw [pow_succ', sq_abs]
        _ ≤ (n : ℝ) / 2 * shift z ^ 2 :=
          mul_le_mul_of_nonneg_right habs (sq_nonneg _)
    calc
      ∑ j ∈ Finset.range m, ∫ ω, |X j ω| ^ 3 ∂Q
        ≤ ∑ j ∈ Finset.range m, (n : ℝ) / 2 * ∫ ω, X j ω ^ 2 ∂Q := Finset.sum_le_sum hj_le
      _ = (n : ℝ) / 2 * B := by rw [← Finset.mul_sum]
  -- Step 3: Berry–Esseen error bound (`54 / √m`) and normal CDF increment bound (`4 / √m`)
  have hBE_bound : ∀ z : ℝ,
      |Q.real {ω | (Real.sqrt B)⁻¹ * ∑ j ∈ Finset.range m, X j ω ≤ z} -
          cdf (gaussianReal 0 1) z| ≤ 54 / Real.sqrt (m : ℝ) := by
    intro z
    have hbe := ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le
      hX_meas hind_X hint3 hmean hB_pos z
    have hrpow : B ^ (-(3 / 2 : ℝ)) = (B * Real.sqrt B)⁻¹ := by
      have h32 : (-(3 / 2 : ℝ)) = -((1 : ℝ) + 1 / 2) := by norm_num
      rw [h32, Real.rpow_neg hB_pos.le, Real.rpow_add hB_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    change |Q.real {ω | (Real.sqrt B)⁻¹ * ∑ j ∈ Finset.range m, X j ω ≤ z} -
        cdf (gaussianReal 0 1) z| ≤ _ at hbe
    refine hbe.trans ?_
    change 27 * B ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range m, ∫ ω, |X j ω| ^ 3 ∂Q ≤ _
    rw [hrpow]
    calc
      27 * (B * Real.sqrt B)⁻¹ * ∑ j ∈ Finset.range m, ∫ ω, |X j ω| ^ 3 ∂Q
        ≤ 27 * (B * Real.sqrt B)⁻¹ * ((n : ℝ) / 2 * B) := by
            refine mul_le_mul_of_nonneg_left hmom3_le (by positivity)
      _ = 27 / 2 * (n : ℝ) / Real.sqrt B := by
            field_simp [hB_pos.ne', hsqrtB_pos.ne']
      _ ≤ 27 / 2 * (n : ℝ) / ((n : ℝ) / 4 * Real.sqrt (m : ℝ)) := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrtB_ge
      _ = 54 / Real.sqrt (m : ℝ) := by
            field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
            ring
  -- Step 4: Decompose `{K - n < ∑ ω_j ≤ K}` as `E_hi \ E_lo` (`\label{Spezzata1}`–`Spezzata2`)
  let μsum : ℝ := (m : ℝ) * c
  let b_lo : ℝ := (Real.sqrt B)⁻¹ * ((K : ℝ) - (n : ℝ) - μsum)
  let b_hi : ℝ := (Real.sqrt B)⁻¹ * ((K : ℝ) - μsum)
  have hsum_X : ∀ ω : Fin m → ℤ,
      ∑ j ∈ Finset.range m, X j ω = (∑ j : Fin m, (ω j : ℝ)) - μsum := by
    intro ω
    rw [← Fin.sum_univ_eq_sum_range]
    have hcongr : ∑ j : Fin m, X j.1 ω = ∑ j : Fin m, ((ω j : ℝ) - c) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [X, j.2, shift]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  let E_lo : Set (Fin m → ℤ) := {ω | (Real.sqrt B)⁻¹ * ∑ j ∈ Finset.range m, X j ω ≤ b_lo}
  let E_hi : Set (Fin m → ℤ) := {ω | (Real.sqrt B)⁻¹ * ∑ j ∈ Finset.range m, X j ω ≤ b_hi}
  have hblo_le_bhi : b_lo ≤ b_hi :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsub_E : E_lo ⊆ E_hi := fun ω hω ↦ le_trans hω hblo_le_bhi
  have hmeas_Elo : MeasurableSet E_lo :=
    (Set.to_countable E_lo).measurableSet
  have hevent_eq :
      ({ω : Fin m → ℤ | (K : ℝ) - (n : ℝ) < ∑ j : Fin m, (ω j : ℝ) ∧
        ∑ j : Fin m, (ω j : ℝ) ≤ (K : ℝ)} : Set (Fin m → ℤ)) = E_hi \ E_lo := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, E_hi, E_lo, not_le, hsum_X, b_hi, b_lo]
    have hinv_pos : 0 < (Real.sqrt B)⁻¹ := inv_pos.mpr hsqrtB_pos
    exact ⟨fun ⟨hgt, hle⟩ ↦ ⟨mul_le_mul_of_nonneg_left (by linarith) hinv_pos.le,
        mul_lt_mul_of_pos_left (by linarith) hinv_pos⟩,
      fun ⟨hle, hgt⟩ ↦ ⟨by linarith [lt_of_mul_lt_mul_left hgt hinv_pos.le],
        by linarith [le_of_mul_le_mul_left hle hinv_pos]⟩⟩
  have hcdf_diff : |cdf (gaussianReal 0 1) b_hi - cdf (gaussianReal 0 1) b_lo| ≤
      4 / Real.sqrt (m : ℝ) := by
    have h1 := abs_cdf_gaussianReal_zero_one_sub_le b_hi b_lo
    have hdiff : b_hi - b_lo = (n : ℝ) / Real.sqrt B := by
      dsimp [b_hi, b_lo]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr hblo_le_bhi), hdiff] at h1
    refine h1.trans ?_
    calc
      (n : ℝ) / Real.sqrt B
        ≤ (n : ℝ) / ((n : ℝ) / 4 * Real.sqrt (m : ℝ)) :=
            div_le_div_of_nonneg_left hn_pos.le (by positivity) hsqrtB_ge
      _ = 4 / Real.sqrt (m : ℝ) := by
            field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
  have hQ_bound :
      Q.real {ω | (K : ℝ) - (n : ℝ) < ∑ j : Fin m, (ω j : ℝ) ∧
        ∑ j : Fin m, (ω j : ℝ) ≤ (K : ℝ)} ≤
        intAnticoncentrationConst / Real.sqrt (m : ℝ) := by
    rw [hevent_eq, measureReal_sdiff hsub_E hmeas_Elo]
    have htri : Q.real E_hi - Q.real E_lo ≤
        |Q.real E_hi - cdf (gaussianReal 0 1) b_hi| +
          |Q.real E_lo - cdf (gaussianReal 0 1) b_lo| +
          |cdf (gaussianReal 0 1) b_hi - cdf (gaussianReal 0 1) b_lo| := by
      linarith [le_abs_self (Q.real E_hi - cdf (gaussianReal 0 1) b_hi),
        neg_le_abs (Q.real E_lo - cdf (gaussianReal 0 1) b_lo),
        le_abs_self (cdf (gaussianReal 0 1) b_hi - cdf (gaussianReal 0 1) b_lo)]
    rw [intAnticoncentrationConst_def]
    calc
      Q.real E_hi - Q.real E_lo
        ≤ 54 / Real.sqrt (m : ℝ) + 54 / Real.sqrt (m : ℝ) + 4 / Real.sqrt (m : ℝ) :=
            htri.trans (add_le_add (add_le_add (hBE_bound b_hi) (hBE_bound b_lo)) hcdf_diff)
      _ = 112 / Real.sqrt (m : ℝ) := by ring
  rw [hconv]
  calc
    (1 / (n : ℝ)) * Q.real {ω | (K : ℝ) - (n : ℝ) < ∑ j : Fin m, (ω j : ℝ) ∧
        ∑ j : Fin m, (ω j : ℝ) ≤ (K : ℝ)}
      ≤ (1 / (n : ℝ)) * (intAnticoncentrationConst / Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ_bound (by positivity)
    _ = intAnticoncentrationConst / ((n : ℝ) * Real.sqrt (m : ℝ)) := by ring

/-- **Integer uniform anticoncentration bound**: for `ℓ ≥ 2` mutually independent random variables
`Y : Fin ℓ → Ω → ℤ` uniformly distributed on `A : Finset ℤ` with `2 ≤ A.card`, the supremum over
`x : ℤ` of `P[∑ Y_i = x]` is at most `intAnticoncentrationConst / (|A| * √(ℓ - 1))` under standard
Lean axioms. -/
theorem anticoncentration_int_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Finset ℤ} (hA : 2 ≤ A.card)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {Y : Fin ℓ → Ω → ℤ} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set ℤ)) :
    sSup (Set.range fun x : ℤ ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
      intAnticoncentrationConst / ((A.card : ℝ) * Real.sqrt ((ℓ : ℝ) - 1)) := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [measureReal_sum_eq_card_div_of_uniformOn hA_ne hind hY hmap x, tupleSumCount_int_eq]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let K : ℤ := (((m + 1) * (A.card - 1) / 2 : ℕ) : ℤ)
  have hmaj : (Finset.intTupleSumCount A (m + 1) x : ℝ) / (A.card : ℝ) ^ (m + 1) ≤
      (Finset.intTupleSumCount (Ico (0 : ℤ) A.card) (m + 1) K : ℝ) /
        (A.card : ℝ) ^ (m + 1) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_pi_sum_eq_le_range_mid hA_ne (m + 1) x
  have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [hsub]
  exact hmaj.trans (intTupleSumCount_Ico_succ_le_const_div_sqrt hA hm K)

/-- Existential absolute-constant form of the integer uniform anticoncentration theorem. -/
theorem exists_anticoncentration_int_uniform :
    ∃ D : ℝ, 0 < D ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {A : Finset ℤ}, 2 ≤ A.card → ∀ {ℓ : ℕ}, 2 ≤ ℓ → ∀ (Y : Fin ℓ → Ω → ℤ),
        iIndepFun Y P →
        (∀ i : Fin ℓ, AEMeasurable (Y i) P) →
        (∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set ℤ)) →
        sSup (Set.range fun x : ℤ ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
          D / ((A.card : ℝ) * Real.sqrt ((ℓ : ℝ) - 1)) := by
  refine ⟨intAnticoncentrationConst, intAnticoncentrationConst_pos, ?_⟩
  intro Ω _ P _ A hA ℓ hℓ Y hind hY hmap
  exact anticoncentration_int_uniform hA hℓ hind hY hmap

/-- Quantitative `ε / |A|` corollary: for every `ε > 0`, there exists a threshold `ℓ₀ ≥ 2`
depending only on `ε` such that for all `ℓ ≥ ℓ₀` and `2 ≤ |A|`, the maximum point mass of the
`ℓ`-fold uniform sum on `A` is at most `ε / |A|`. -/
theorem anticoncentration_int_uniform_eventually {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ₀ : ℕ, 2 ≤ ℓ₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {A : Finset ℤ}, 2 ≤ A.card → ∀ {ℓ : ℕ}, ℓ₀ ≤ ℓ → ∀ (Y : Fin ℓ → Ω → ℤ),
        iIndepFun Y P →
        (∀ i : Fin ℓ, AEMeasurable (Y i) P) →
        (∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set ℤ)) →
        sSup (Set.range fun x : ℤ ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
          ε / (A.card : ℝ) := by
  obtain ⟨ℓ₀, hℓ₀_gt⟩ := exists_nat_gt ((intAnticoncentrationConst / ε) ^ 2 + 2)
  have hsq_nn : 0 ≤ (intAnticoncentrationConst / ε) ^ 2 := sq_nonneg _
  have hℓ₀_two : 2 ≤ ℓ₀ := by
    have hlt : (2 : ℝ) < (ℓ₀ : ℝ) := by linarith
    exact_mod_cast hlt.le
  refine ⟨ℓ₀, hℓ₀_two, ?_⟩
  intro Ω _ P _ A hA ℓ hℓ Y hind hY hmap
  have hℓ2 : 2 ≤ ℓ := le_trans hℓ₀_two hℓ
  refine (anticoncentration_int_uniform hA hℓ2 hind hY hmap).trans ?_
  have hℓ_cast : (ℓ₀ : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ
  have hsub_gt : (intAnticoncentrationConst / ε) ^ 2 < (ℓ : ℝ) - 1 := by linarith
  have hD_div_pos : 0 < intAnticoncentrationConst / ε :=
    div_pos intAnticoncentrationConst_pos hε
  have hsqrt_ge : intAnticoncentrationConst / ε ≤ Real.sqrt ((ℓ : ℝ) - 1) := by
    rw [← Real.sqrt_sq hD_div_pos.le]
    exact Real.sqrt_le_sqrt hsub_gt.le
  have hsqrt_pos : 0 < Real.sqrt ((ℓ : ℝ) - 1) := lt_of_lt_of_le hD_div_pos hsqrt_ge
  have hD_le : intAnticoncentrationConst / Real.sqrt ((ℓ : ℝ) - 1) ≤ ε := by
    rw [div_le_iff₀ hsqrt_pos]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at hmul
  have hn_pos : (0 : ℝ) < (A.card : ℝ) := by positivity
  calc
    intAnticoncentrationConst / ((A.card : ℝ) * Real.sqrt ((ℓ : ℝ) - 1))
      = (intAnticoncentrationConst / Real.sqrt ((ℓ : ℝ) - 1)) / (A.card : ℝ) := by ring
    _ ≤ ε / (A.card : ℝ) := div_le_div_of_nonneg_right hD_le hn_pos.le

/-- Counterexample at singleton support `A = {0}` (`|A| = 1`): for every `ℓ : ℕ`, the maximum
point mass of the `ℓ`-fold independent uniform sum on `{0}` equals `1`, so no constant `D : ℝ`
satisfies `sSup_x P[∑ Y_i = x] ≤ D / (|A| * √(ℓ - 1))` for all `ℓ ≥ 2`, and for `ε = 1 / 2` the
bound `ε / |A|` fails for every `ℓ : ℕ`. -/
theorem not_exists_anticoncentration_int_card_one :
    let A : Finset ℤ := {0}
    (¬ ∃ D : ℝ, ∀ ℓ : ℕ, 2 ≤ ℓ →
      sSup (Set.range fun x : ℤ ↦
        (uniformTupleMeasure A ℓ).real
          {ω | ∑ i : Fin ℓ, uniformTupleCoord (α := ℤ) ℓ i ω = x}) ≤
        D / ((A.card : ℝ) * Real.sqrt ((ℓ : ℝ) - 1))) ∧
    (∀ ℓ : ℕ, ¬ (sSup (Set.range fun x : ℤ ↦
        (uniformTupleMeasure A ℓ).real
          {ω | ∑ i : Fin ℓ, uniformTupleCoord (α := ℤ) ℓ i ω = x}) ≤
        (1 / 2 : ℝ) / (A.card : ℝ))) := by
  dsimp only
  let A : Finset ℤ := {0}
  have hA_ne : A.Nonempty := Finset.singleton_nonempty 0
  have hA_card : A.card = 1 := Finset.card_singleton 0
  have hsSup_one : ∀ ℓ : ℕ,
      sSup (Set.range fun x : ℤ ↦
        (uniformTupleMeasure A ℓ).real
          {ω | ∑ i : Fin ℓ, uniformTupleCoord (α := ℤ) ℓ i ω = x}) = 1 := by
    intro ℓ
    have hP : IsProbabilityMeasure (uniformTupleMeasure A ℓ) :=
      isProbabilityMeasure_uniformTupleMeasure hA_ne ℓ
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨_, rfl⟩
      exact measureReal_le_one _ _
    · refine le_trans ?_
        (le_csSup (bddAbove_range_measureReal (uniformTupleMeasure A ℓ) _) ⟨0, rfl⟩)
      dsimp only
      rw [measureReal_sum_eq_card_div_of_uniformOn hA_ne (iIndepFun_uniformTupleCoord hA_ne ℓ)
        (fun i ↦ aemeasurable_uniformTupleCoord _ i) (map_uniformTupleCoord hA_ne ℓ) 0,
        tupleSumCount_int_eq, hA_card]
      have hcnt1 : 1 ≤ Finset.intTupleSumCount A ℓ 0 := by
        rw [Finset.intTupleSumCount_def]
        exact Finset.card_pos.mpr ⟨fun _ ↦ 0,
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_singleton_self 0,
            by simp⟩⟩
      have hge : (1 : ℝ) ≤ (Finset.intTupleSumCount A ℓ 0 : ℝ) := by exact_mod_cast hcnt1
      simpa using hge
  refine ⟨?_, fun ℓ hle ↦ ?_⟩
  · rintro ⟨D, hD⟩
    obtain ⟨ℓ, hℓ_gt⟩ := exists_nat_gt ((max D 0) ^ 2 + 2)
    have hsq_nn : 0 ≤ (max D 0) ^ 2 := sq_nonneg _
    have hℓ2 : 2 ≤ ℓ := by
      have hlt : (2 : ℝ) < (ℓ : ℝ) := by linarith
      exact_mod_cast hlt.le
    have hle := hD ℓ hℓ2
    rw [hsSup_one ℓ, hA_card, Nat.cast_one, one_mul] at hle
    have hsub_gt : (max D 0) ^ 2 < (ℓ : ℝ) - 1 := by linarith
    have hsqrt_gt : max D 0 < Real.sqrt ((ℓ : ℝ) - 1) := by
      rw [← Real.sqrt_sq (le_max_right D 0)]
      exact Real.sqrt_lt_sqrt hsq_nn hsub_gt
    have hsqrt_pos : 0 < Real.sqrt ((ℓ : ℝ) - 1) :=
      lt_of_le_of_lt (le_max_right D 0) hsqrt_gt
    rw [le_div_iff₀ hsqrt_pos, one_mul] at hle
    linarith [le_max_left D 0]
  · rw [hsSup_one ℓ, hA_card, Nat.cast_one] at hle
    norm_num at hle

/-! ### 4. Sharp Three-Summand Integer Anticoncentration Bound -/

private lemma intTupleSumCount_Ico_two (n : ℕ) (s : ℤ) :
    Finset.intTupleSumCount (Ico (0 : ℤ) n) 2 s =
      (min (n : ℤ) (s + 1) - max (0 : ℤ) (s - (n : ℤ) + 1)).toNat := by
  rw [Finset.intTupleSumCount_succ,
    Finset.sum_congr rfl fun b _ ↦ Finset.intTupleSumCount_one _ _,
    Finset.sum_boole, Nat.cast_id]
  have hfilt : (Ico (0 : ℤ) n).filter (fun b ↦ s - b ∈ Ico (0 : ℤ) n) =
      Ico (max (0 : ℤ) (s - (n : ℤ) + 1)) (min (n : ℤ) (s + 1)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [hfilt, Int.card_Ico]

private lemma four_mul_intTupleSumCount_Ico_three_mid_le {n : ℕ} (hn : 1 ≤ n) :
    4 * Finset.intTupleSumCount (Ico (0 : ℤ) n) 3 ((3 * (n - 1) / 2 : ℕ) : ℤ) ≤
      3 * n ^ 2 + 1 := by
  have hsum_Ico : ∀ f : ℤ → ℕ,
      ∑ b ∈ Ico (0 : ℤ) n, f b = ∑ j ∈ Finset.range n, f (j : ℤ) := by
    intro f
    have hmap : Ico (0 : ℤ) n = (Finset.range n).map ⟨Nat.cast, Nat.cast_injective⟩ := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h0, hnlt⟩ ↦ ⟨z.toNat, by omega, Int.toNat_of_nonneg h0⟩,
        fun ⟨k, hk, hkz⟩ ↦ by subst hkz; omega⟩
    rw [hmap, Finset.sum_map]
    rfl
  rw [Finset.intTupleSumCount_succ, hsum_Ico]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · -- Even cardinality `n = k + k` (`k ≥ 1`)
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    let N : ℕ := m + 1 + (m + 1)
    change 4 * ∑ j ∈ Finset.range N,
        Finset.intTupleSumCount (Ico (0 : ℤ) N) 2 (((3 * (N - 1) / 2 : ℕ) : ℤ) - (j : ℤ)) ≤
      3 * N ^ 2 + 1
    have hmid : (3 * (N - 1) / 2 : ℕ) = 3 * m + 1 := by dsimp [N]; omega
    have hrng : Finset.range N = Finset.range (m + (m + 2)) :=
      congrArg Finset.range (by dsimp [N]; omega)
    rw [hmid, hrng, Finset.sum_range_add]
    have hsum1 : ∑ j ∈ Finset.range m,
        Finset.intTupleSumCount (Ico (0 : ℤ) N) 2 (((3 * m + 1 : ℕ) : ℤ) - (j : ℤ)) =
        ∑ j ∈ Finset.range m, (m + 2 + j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      rw [intTupleSumCount_Ico_two]
      dsimp [N]
      omega
    have hsum2 : ∑ r ∈ Finset.range (m + 2),
        Finset.intTupleSumCount (Ico (0 : ℤ) N) 2 (((3 * m + 1 : ℕ) : ℤ) - ((m + r : ℕ) : ℤ)) =
        ∑ r ∈ Finset.range (m + 2), (2 * m + 2 - r) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < m + 2 := Finset.mem_range.mp hr
      rw [intTupleSumCount_Ico_two]
      dsimp [N]
      omega
    have hrefl : ∑ r ∈ Finset.range (m + 2), (2 * m + 2 - r) =
        ∑ r ∈ Finset.range (m + 2), (m + 1 + r) := by
      rw [← Finset.sum_range_reflect (fun r ↦ 2 * m + 2 - r) (m + 2)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < m + 2 := Finset.mem_range.mp hr
      omega
    rw [hsum1, hsum2, hrefl]
    have hlin1 : 2 * ∑ j ∈ Finset.range m, (m + 2 + j) = 2 * m * (m + 2) + m * (m - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_add,
        mul_comm 2 (∑ _ ∈ _, _), Finset.sum_range_id_mul_two]
      ring
    have hlin2 : 2 * ∑ r ∈ Finset.range (m + 2), (m + 1 + r) =
        2 * (m + 2) * (m + 1) + (m + 2) * (m + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_add,
        mul_comm 2 (∑ _ ∈ _, _), Finset.sum_range_id_mul_two]
      simp
      ring
    have h2 : 2 * ((∑ j ∈ Finset.range m, (m + 2 + j)) +
        ∑ r ∈ Finset.range (m + 2), (m + 1 + r)) = 6 * (m + 1) ^ 2 := by
      rcases m with _ | m
      · simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hlin2 ⊢
        omega
      · simp only [Nat.add_sub_cancel] at hlin1
        linarith
    dsimp [N]
    nlinarith
  · -- Odd cardinality `n = 2 * k + 1` (exact equality `4 * T = 3 * n ^ 2 + 1`)
    let N : ℕ := 2 * k + 1
    change 4 * ∑ j ∈ Finset.range N,
        Finset.intTupleSumCount (Ico (0 : ℤ) N) 2 (((3 * (N - 1) / 2 : ℕ) : ℤ) - (j : ℤ)) ≤
      3 * N ^ 2 + 1
    have hmid : (3 * (N - 1) / 2 : ℕ) = 3 * k := by dsimp [N]; omega
    have hrng : Finset.range N = Finset.range (k + (k + 1)) :=
      congrArg Finset.range (by dsimp [N]; omega)
    rw [hmid, hrng, Finset.sum_range_add]
    have hsum1 : ∑ j ∈ Finset.range k,
        Finset.intTupleSumCount (Ico (0 : ℤ) N) 2 (((3 * k : ℕ) : ℤ) - (j : ℤ)) =
        ∑ j ∈ Finset.range k, (k + 1 + j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      rw [intTupleSumCount_Ico_two]
      dsimp [N]
      omega
    have hsum2 : ∑ r ∈ Finset.range (k + 1),
        Finset.intTupleSumCount (Ico (0 : ℤ) N) 2 (((3 * k : ℕ) : ℤ) - ((k + r : ℕ) : ℤ)) =
        ∑ r ∈ Finset.range (k + 1), (2 * k + 1 - r) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < k + 1 := Finset.mem_range.mp hr
      rw [intTupleSumCount_Ico_two]
      dsimp [N]
      omega
    have hrefl : ∑ r ∈ Finset.range (k + 1), (2 * k + 1 - r) =
        ∑ r ∈ Finset.range (k + 1), (k + 1 + r) := by
      rw [← Finset.sum_range_reflect (fun r ↦ 2 * k + 1 - r) (k + 1)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < k + 1 := Finset.mem_range.mp hr
      omega
    rw [hsum1, hsum2, hrefl]
    have hlin1 : 2 * ∑ j ∈ Finset.range k, (k + 1 + j) = 2 * k * (k + 1) + k * (k - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_add,
        mul_comm 2 (∑ _ ∈ _, _), Finset.sum_range_id_mul_two]
      ring
    have hlin2 : 2 * ∑ r ∈ Finset.range (k + 1), (k + 1 + r) =
        2 * (k + 1) * (k + 1) + (k + 1) * k := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_add,
        mul_comm 2 (∑ _ ∈ _, _), Finset.sum_range_id_mul_two]
      simp
      ring
    have h2 : 2 * ((∑ j ∈ Finset.range k, (k + 1 + j)) +
        ∑ r ∈ Finset.range (k + 1), (k + 1 + r)) = 6 * k ^ 2 + 6 * k + 2 := by
      rcases k with _ | k
      · simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hlin2 ⊢
        omega
      · simp only [Nat.add_sub_cancel] at hlin1
        linarith
    dsimp [N]
    nlinarith

/-- **Three-tuple representation bound over `ℤ`**: for any nonempty `A : Finset ℤ` and target
`x : ℤ`, the normalized `3`-tuple representation count `tupleSumCount A 3 x / |A| ^ 3` is at most
`(3 + 1 / |A| ^ 2) / (4 * |A|)`. -/
theorem tupleSumCount_int_three_le {A : Finset ℤ} (hA : A.Nonempty) (x : ℤ) :
    (tupleSumCount A 3 x : ℝ) / (A.card : ℝ) ^ 3 ≤
      (3 + 1 / (A.card : ℝ) ^ 2) / (4 * (A.card : ℝ)) := by
  have hn : 1 ≤ A.card := Finset.card_pos.mpr hA
  have hn_pos : (0 : ℝ) < (A.card : ℝ) := by positivity
  rw [tupleSumCount_int_eq]
  have hcnt : Finset.intTupleSumCount A 3 x ≤
      Finset.intTupleSumCount (Ico (0 : ℤ) A.card) 3 ((3 * (A.card - 1) / 2 : ℕ) : ℤ) :=
    Finset.card_pi_sum_eq_le_range_mid hA 3 x
  have h4 : 4 * (Finset.intTupleSumCount A 3 x : ℝ) ≤ 3 * (A.card : ℝ) ^ 2 + 1 := by
    have hnat :=
      le_trans (Nat.mul_le_mul_left 4 hcnt) (four_mul_intTupleSumCount_Ico_three_mid_le hn)
    exact_mod_cast hnat
  calc
    (Finset.intTupleSumCount A 3 x : ℝ) / (A.card : ℝ) ^ 3
      = (4 * (Finset.intTupleSumCount A 3 x : ℝ)) / (4 * (A.card : ℝ) ^ 3) := by
          field_simp
    _ ≤ (3 * (A.card : ℝ) ^ 2 + 1) / (4 * (A.card : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right h4 (by positivity)
    _ = (3 + 1 / (A.card : ℝ) ^ 2) / (4 * (A.card : ℝ)) := by
          field_simp [hn_pos.ne']

/-- **Sharp three-summand integer anticoncentration bound**: for `3` mutually independent random
variables `Y : Fin 3 → Ω → ℤ` uniformly distributed on a nonempty `A : Finset ℤ`, the supremum
over `x : ℤ` of `P[Y_0 + Y_1 + Y_2 = x]` is at most `(3 + 1 / |A| ^ 2) / (4 * |A|)` under
standard Lean axioms. -/
theorem anticoncentration_int_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Finset ℤ} (hA : A.Nonempty)
    {Y : Fin 3 → Ω → ℤ} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin 3, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin 3, P.map (Y i) = uniformOn (A : Set ℤ)) :
    sSup (Set.range fun x : ℤ ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
      (3 + 1 / (A.card : ℝ) ^ 2) / (4 * (A.card : ℝ)) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [measureReal_sum_eq_card_div_of_uniformOn hA hind hY hmap x]
  exact tupleSumCount_int_three_le hA x

end Papers.arxiv_2602_16595
