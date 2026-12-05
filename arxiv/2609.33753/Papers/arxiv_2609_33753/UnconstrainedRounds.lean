module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Yuan Shen, "Concurrent Coded
   Signal-Multiplexing Ranging for Half-Duplex Asynchronous Networks", arXiv:2609.33753 (v1),
   https://arxiv.org/abs/2609.33753. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.33753/README.md.
-/

public import Papers.arxiv_2609_33753.Defs
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Analysis.SpecialFunctions.CentralBinom

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconstrained Transmit--Listen Round Counts

This module formalizes Section IV-A of Zhang and Shen (`arXiv:2609.33753v1`), establishing the
antichain characterization of bidirectional feasibility, the Sperner-optimal unconstrained minimum
round count `R^\star_\infty`, its logarithmic asymptotic scaling law, and the exact benchmark
round counts in Table II under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.33753».dirObsCount_eq_card_sdiff_support`:
  `dirObsCount X j₁ j₂` equals `#(supp(χ_{j₁}) \ supp(χ_{j₂}))`.
* `Papers.«arxiv-2609.33753».isBidirectionallyFeasible_iff_supports_incomparable` and
  `Papers.«arxiv-2609.33753».isBidirectionallyFeasible_iff_scheduleFamily_antichain`:
  Lemma 1 (`\label{lem:antichain}`), characterizing bidirectional feasibility via pairwise
  incomparability of codeword supports and antichain cardinality.
* `Papers.«arxiv-2609.33753».exists_bidirectionallyFeasible_iff_le_choose_half` and
  `Papers.«arxiv-2609.33753».unconstrainedMinRounds_spec`:
  Theorem 1 (`\label{thm:sperner}`, `\label{eq:R_opt_inf}`), characterizing schedule feasibility
  via `M ≤ R.choose (R / 2)` and proving optimality of `unconstrainedMinRounds N`.
* `Papers.«arxiv-2609.33753».choose_half_isTheta` and
  `Papers.«arxiv-2609.33753».unconstrainedMinRounds_asymptotic`:
  Corollary 1 (`\label{eq:asymptotic_round}`), proving `R.choose (R / 2) =Θ(2^R / √R)` and
  `R^\star_\infty = logb 2 (N - 1) + (1/2) * logb 2 (logb 2 (N - 1)) + O(1)`.
* `Papers.«arxiv-2609.33753».tableII_round_scaling`:
  exact Table II values for `N ∈ {5, 10, 20, 50, 100, 1000}` (`\label{tab:round_scaling}`).

## Source correspondence

* `arXiv:2609.33753v1`, `CC_SMNR_v8.tex`, Section IV-A (`subsec:unrestricted_rounds`,
  lines 429--544): Lemma 1 (`lem:antichain`), Theorem 1 (`thm:sperner`, `eq:R_opt_inf`),
  Corollary 1 (`eq:asymptotic_round`), and Table II (`tab:round_scaling`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_33753

open Filter Finset

/-! ### Lemma 1: Antichain Characterization of Bidirectional Feasibility -/

/-- Directional observation count `Γ_{j₁ → j₂}(X)` equals the cardinality of the support
difference `supp(χ_{j₁}) \ supp(χ_{j₂})`. -/
theorem dirObsCount_eq_card_sdiff_support {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (j₁ j₂ : Fin M) :
    dirObsCount X j₁ j₂ =
      #(codewordSupport (nodeCodeword X j₁) \ codewordSupport (nodeCodeword X j₂)) :=
  dirObsCount_eq_card_sdiff X j₁ j₂

private theorem one_le_dirObsCount_iff_not_subset {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (j₁ j₂ : Fin M) :
    1 ≤ dirObsCount X j₁ j₂ ↔
      ¬ (codewordSupport (nodeCodeword X j₁) ⊆ codewordSupport (nodeCodeword X j₂)) := by
  rw [dirObsCount_eq_card_sdiff_support, Nat.one_le_iff_ne_zero, Finset.card_ne_zero,
    Finset.sdiff_nonempty]

/-- Lemma 1 (`\label{lem:antichain}`, pointwise form): schedule `X` is bidirectionally feasible
iff the codeword supports of all distinct pairs of non-reference nodes are pairwise incomparable.
-/
theorem isBidirectionallyFeasible_iff_supports_incomparable {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    IsBidirectionallyFeasible X ↔
      ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ →
        ¬ (codewordSupport (nodeCodeword X j₁) ⊆ codewordSupport (nodeCodeword X j₂)) ∧
          ¬ (codewordSupport (nodeCodeword X j₂) ⊆ codewordSupport (nodeCodeword X j₁)) := by
  rw [isBidirectionallyFeasible_iff]
  constructor
  · intro hX j₁ j₂ hne
    exact ⟨(one_le_dirObsCount_iff_not_subset X j₁ j₂).mp (hX j₁ j₂ hne),
      (one_le_dirObsCount_iff_not_subset X j₂ j₁).mp (hX j₂ j₁ hne.symm)⟩
  · intro hX j₁ j₂ hne
    exact (one_le_dirObsCount_iff_not_subset X j₁ j₂).mpr (hX j₁ j₂ hne).1

/-- Lemma 1 (`\label{lem:antichain}`, family form): schedule `X` is bidirectionally feasible iff
its codeword-support family `ℱ(X)` has size `M` and forms an antichain under inclusion. -/
theorem isBidirectionallyFeasible_iff_scheduleFamily_antichain {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    IsBidirectionallyFeasible X ↔
      #(scheduleFamily X) = M ∧
        IsAntichain (· ⊆ ·) (scheduleFamily X : Set (Finset (Fin R))) := by
  let supp : Fin M → Finset (Fin R) := fun j ↦ codewordSupport (nodeCodeword X j)
  constructor
  · intro hX
    have hinc := (isBidirectionallyFeasible_iff_supports_incomparable X).mp hX
    have hinj : Function.Injective supp := by
      intro j₁ j₂ heq
      by_contra hne
      have heq' : codewordSupport (nodeCodeword X j₁) = codewordSupport (nodeCodeword X j₂) :=
        heq
      exact (hinc j₁ j₂ hne).1 (by rw [heq'])
    have hcard : #(scheduleFamily X) = M := by
      rw [scheduleFamily_def, card_image_of_injective _ hinj, card_fin]
    refine ⟨hcard, ?_⟩
    intro S₁ hS₁ S₂ hS₂ hne hsub
    rcases mem_scheduleFamily.mp hS₁ with ⟨j₁, rfl⟩
    rcases mem_scheduleFamily.mp hS₂ with ⟨j₂, rfl⟩
    have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg supp h)
    exact (hinc j₁ j₂ hj).1 hsub
  · rintro ⟨hcard, hant⟩
    rw [scheduleFamily_def] at hcard
    have hinjOn : Set.InjOn supp (Finset.univ : Finset (Fin M)) := by
      rw [← card_image_iff]
      simpa using hcard
    have hinj : Function.Injective supp := fun j₁ j₂ h ↦
      hinjOn (mem_univ j₁) (mem_univ j₂) h
    rw [isBidirectionallyFeasible_iff_supports_incomparable]
    intro j₁ j₂ hne
    have hneSupp : supp j₁ ≠ supp j₂ := fun h ↦ hne (hinj h)
    have h1 : supp j₁ ∈ (scheduleFamily X : Set (Finset (Fin R))) :=
      mem_coe.mpr (mem_scheduleFamily.mpr ⟨j₁, rfl⟩)
    have h2 : supp j₂ ∈ (scheduleFamily X : Set (Finset (Fin R))) :=
      mem_coe.mpr (mem_scheduleFamily.mpr ⟨j₂, rfl⟩)
    exact ⟨hant h1 h2 hneSupp, hant h2 h1 hneSupp.symm⟩

/-! ### Theorem 1: Sperner-Optimal Unconstrained Round Count -/

/-- For any `R` rounds and `M` non-reference nodes, a bidirectionally feasible constant-weight
schedule of weight `R / 2` exists whenever `M ≤ R.choose (R / 2)`. -/
theorem exists_constantWeight_bidirectionallyFeasible_of_le_choose_half {R M : ℕ}
    (hM : M ≤ R.choose (R / 2)) :
    ∃ X : Matrix (Fin R) (Fin M) (Fin 2),
      IsConstantWeight (R / 2) X ∧ IsBidirectionallyFeasible X := by
  let layer : Finset (Finset (Fin R)) :=
    (Finset.univ : Finset (Fin R)).powersetCard (R / 2)
  have hlayer : M ≤ #layer := by
    simpa [layer, card_powersetCard, card_fin] using hM
  obtain ⟨𝒜, h𝒜sub, h𝒜card⟩ := Finset.exists_subset_card_eq hlayer
  let e : Fin M ≃ {S : Finset (Fin R) // S ∈ 𝒜} :=
    (Finset.equivFinOfCardEq h𝒜card).symm
  let A : Fin M → Finset (Fin R) := fun j ↦ (e j).1
  have hAinj : Function.Injective A := fun j₁ j₂ h ↦
    e.injective (Subtype.ext h)
  have hAcard : ∀ j : Fin M, #(A j) = R / 2 := fun j ↦
    (mem_powersetCard.mp (h𝒜sub (e j).2)).2
  refine ⟨scheduleOfSupports A, ?_, ?_⟩
  · rw [isConstantWeight_iff]
    intro j
    rw [codewordSupport_nodeCodeword_scheduleOfSupports]
    exact hAcard j
  · rw [isBidirectionallyFeasible_iff_supports_incomparable]
    intro j₁ j₂ hne
    simp only [codewordSupport_nodeCodeword_scheduleOfSupports]
    have hneq : A j₁ ≠ A j₂ := fun h ↦ hne (hAinj h)
    refine ⟨fun hsub ↦ hneq (Finset.eq_of_subset_of_card_le hsub ?_),
      fun hsub ↦ hneq.symm (Finset.eq_of_subset_of_card_le hsub ?_)⟩ <;>
      rw [hAcard j₁, hAcard j₂]

/-- Feasibility characterization for unconstrained schedules: a bidirectionally feasible
`R × M` schedule exists iff `M ≤ R.choose (R / 2)`. -/
theorem exists_bidirectionallyFeasible_iff_le_choose_half {R M : ℕ} :
    (∃ X : Matrix (Fin R) (Fin M) (Fin 2), IsBidirectionallyFeasible X) ↔
      M ≤ R.choose (R / 2) := by
  constructor
  · rintro ⟨X, hX⟩
    obtain ⟨hcard, hant⟩ :=
      (isBidirectionallyFeasible_iff_scheduleFamily_antichain X).mp hX
    have hsperner := hant.sperner
    simpa [hcard] using hsperner
  · intro hM
    obtain ⟨X, _, hX⟩ := exists_constantWeight_bidirectionallyFeasible_of_le_choose_half hM
    exact ⟨X, hX⟩

/-- The central binomial map `R ↦ R.choose (R / 2)` is monotone on `ℕ`. -/
theorem monotone_choose_half : Monotone (fun R : ℕ ↦ R.choose (R / 2)) := by
  refine monotone_nat_of_le_succ fun R ↦ ?_
  rcases Nat.even_or_odd' R with ⟨m, rfl | rfl⟩
  · have hdiv1 : 2 * m / 2 = m := by omega
    have hdiv2 : (2 * m + 1) / 2 = m := by omega
    rw [hdiv1, hdiv2]
    exact Nat.choose_le_choose m (Nat.le_succ (2 * m))
  · have hdiv1 : (2 * m + 1) / 2 = m := by omega
    have hdiv2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv1, hdiv2, Nat.choose_succ_succ (2 * m + 1) m]
    exact Nat.le_add_right _ _

private theorem unconstrainedMinRounds_set_nonempty (N : ℕ) :
    {R : ℕ | 1 ≤ R ∧ N - 1 ≤ R.choose (R / 2)}.Nonempty := by
  refine ⟨N + 1, by omega, ?_⟩
  have h1 : N - 1 ≤ (N + 1).choose 1 := by
    rw [Nat.choose_one_right]
    omega
  exact h1.trans (Nat.choose_le_middle 1 (N + 1))

/-- Membership characterization of `unconstrainedMinRounds N`: `1 ≤ R^\star_\infty` and
`N - 1 ≤ R^\star_\infty.choose (R^\star_\infty / 2)`. -/
theorem unconstrainedMinRounds_mem (N : ℕ) :
    1 ≤ unconstrainedMinRounds N ∧
      N - 1 ≤ (unconstrainedMinRounds N).choose (unconstrainedMinRounds N / 2) := by
  rw [unconstrainedMinRounds_def]
  exact Nat.sInf_mem (unconstrainedMinRounds_set_nonempty N)

/-- Upper bound on `unconstrainedMinRounds N` from any `R ≥ 1` satisfying
`N - 1 ≤ R.choose (R / 2)`. -/
theorem unconstrainedMinRounds_le_of_le_choose_half {N R : ℕ}
    (hR : 1 ≤ R) (h : N - 1 ≤ R.choose (R / 2)) :
    unconstrainedMinRounds N ≤ R := by
  rw [unconstrainedMinRounds_def]
  exact Nat.sInf_le ⟨hR, h⟩

/-- Strict lower-round values `1 ≤ R < unconstrainedMinRounds N` cannot achieve `N - 1` nodes. -/
theorem choose_half_lt_of_lt_unconstrainedMinRounds {N R : ℕ}
    (hR : 1 ≤ R) (hlt : R < unconstrainedMinRounds N) :
    R.choose (R / 2) < N - 1 := by
  by_contra hle
  push Not at hle
  exact (not_lt_of_ge (unconstrainedMinRounds_le_of_le_choose_half hR hle)) hlt

/-- Exact equality characterization for `unconstrainedMinRounds N = R` when `2 ≤ R`. -/
theorem unconstrainedMinRounds_eq_iff_of_two_le {N R : ℕ} (hR : 2 ≤ R) :
    unconstrainedMinRounds N = R ↔
      (R - 1).choose ((R - 1) / 2) < N - 1 ∧ N - 1 ≤ R.choose (R / 2) := by
  constructor
  · rintro rfl
    exact ⟨choose_half_lt_of_lt_unconstrainedMinRounds (by omega) (Nat.sub_lt (by omega) one_pos),
      (unconstrainedMinRounds_mem N).2⟩
  · rintro ⟨hlt, hle⟩
    refine le_antisymm (unconstrainedMinRounds_le_of_le_choose_half (by omega) hle) ?_
    by_contra hlt'
    push Not at hlt'
    have hmem := unconstrainedMinRounds_mem N
    have hmono : (unconstrainedMinRounds N).choose (unconstrainedMinRounds N / 2) ≤
        (R - 1).choose ((R - 1) / 2) :=
      monotone_choose_half (by omega)
    omega

/-- Theorem 1 (`\label{thm:sperner}`, `\label{eq:R_opt_inf}`): `unconstrainedMinRounds N` is the
exact minimum number of transmit--listen rounds `R ≥ 1` admitting a bidirectionally feasible
schedule for an `N`-node network (`M = N - 1` non-reference nodes). -/
theorem unconstrainedMinRounds_spec (N : ℕ) :
    1 ≤ unconstrainedMinRounds N ∧
      (∃ X : Matrix (Fin (unconstrainedMinRounds N)) (Fin (N - 1)) (Fin 2),
        IsBidirectionallyFeasible X) ∧
      ∀ {R : ℕ}, 1 ≤ R →
        (∃ X : Matrix (Fin R) (Fin (N - 1)) (Fin 2), IsBidirectionallyFeasible X) →
          unconstrainedMinRounds N ≤ R := by
  obtain ⟨h1, hchoose⟩ := unconstrainedMinRounds_mem N
  refine ⟨h1, exists_bidirectionallyFeasible_iff_le_choose_half.mpr hchoose, ?_⟩
  intro R hR hX
  exact unconstrainedMinRounds_le_of_le_choose_half hR
    (exists_bidirectionallyFeasible_iff_le_choose_half.mp hX)

/-! ### Corollary 1: Central-Binomial Theta Law and Logarithmic Round Scaling -/

private theorem choose_half_upper_bound {R : ℕ} (hR : 1 ≤ R) :
    (R.choose (R / 2) : ℝ) ≤ 2 * ((2 : ℝ) ^ R / Real.sqrt R) := by
  rcases Nat.even_or_odd' R with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    have hw := Real.centralBinomHalf_le_inv_sqrt m
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose] at hw
    have hpow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hw
    have hsqrt : Real.sqrt (2 * m : ℕ) ≤ Real.sqrt (2 * (m : ℝ) + 1) := by
      refine Real.sqrt_le_sqrt ?_
      push_cast
      linarith
    have hpos : (0 : ℝ) < Real.sqrt (2 * m : ℕ) := by positivity
    have hmul : ((2 * m).choose m : ℝ) * Real.sqrt (2 * m : ℕ) ≤ (2 : ℝ) ^ (2 * m) := by
      calc ((2 * m).choose m : ℝ) * Real.sqrt (2 * m : ℕ)
          ≤ ((2 * m).choose m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1) := by
            gcongr
        _ ≤ (2 : ℝ) ^ (2 * m) := hw
    have hdiv_le : ((2 * m).choose m : ℝ) ≤ (2 : ℝ) ^ (2 * m) / Real.sqrt (2 * m : ℕ) :=
      (le_div_iff₀ hpos).mpr hmul
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m) / Real.sqrt (2 * m : ℕ) := by positivity
    linarith
  · have hmono : (2 * m + 1).choose ((2 * m + 1) / 2) ≤
        (2 * (m + 1)).choose (2 * (m + 1) / 2) :=
      monotone_choose_half (by omega)
    have hdiv : 2 * (m + 1) / 2 = m + 1 := by omega
    rw [hdiv] at hmono
    have hmonoR : ((2 * m + 1).choose ((2 * m + 1) / 2) : ℝ) ≤
        ((2 * (m + 1)).choose (m + 1) : ℝ) := by exact_mod_cast hmono
    have hw := Real.centralBinomHalf_le_inv_sqrt (m + 1)
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose] at hw
    have hpow : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * m + 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_add, mul_one]
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hw
    have hsqrt : Real.sqrt (2 * m + 1 : ℕ) ≤ Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
      refine Real.sqrt_le_sqrt ?_
      push_cast
      linarith
    have hpos : (0 : ℝ) < Real.sqrt (2 * m + 1 : ℕ) := by positivity
    have hmul : ((2 * (m + 1)).choose (m + 1) : ℝ) * Real.sqrt (2 * m + 1 : ℕ) ≤
        (2 : ℝ) ^ (2 * m + 2) := by
      calc ((2 * (m + 1)).choose (m + 1) : ℝ) * Real.sqrt (2 * m + 1 : ℕ)
          ≤ ((2 * (m + 1)).choose (m + 1) : ℝ) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
            gcongr
        _ ≤ (2 : ℝ) ^ (2 * m + 2) := hw
    have hdiv_le : ((2 * (m + 1)).choose (m + 1) : ℝ) ≤
        (2 : ℝ) ^ (2 * m + 2) / Real.sqrt (2 * m + 1 : ℕ) :=
      (le_div_iff₀ hpos).mpr hmul
    have hpow_eq : (2 : ℝ) ^ (2 * m + 2) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
      rw [pow_succ']
    rw [hpow_eq, mul_div_assoc] at hdiv_le
    exact hmonoR.trans hdiv_le

private theorem choose_half_lower_bound {R : ℕ} (hR : 2 ≤ R) :
    (1 / 4 : ℝ) * ((2 : ℝ) ^ R / Real.sqrt R) ≤ (R.choose (R / 2) : ℝ) := by
  rcases Nat.even_or_odd' R with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    have hw := Real.inv_two_mul_sqrt_le_centralBinomHalf hm
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose] at hw
    have hpow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hw
    have hsqrt : Real.sqrt m ≤ Real.sqrt (2 * m : ℕ) := by
      refine Real.sqrt_le_sqrt ?_
      exact_mod_cast (by omega : m ≤ 2 * m)
    have hm_pos : (0 : ℝ) < 2 * Real.sqrt m := by positivity
    have hbound : (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt (2 * m : ℕ)) ≤
        ((2 * m).choose m : ℝ) := by
      calc (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt (2 * m : ℕ))
          ≤ (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt m) := by
            gcongr
        _ ≤ ((2 * m).choose m : ℝ) := by
            rw [div_le_iff₀ hm_pos]
            exact hw
    have hhalf : (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt (2 * m : ℕ)) =
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * m) / Real.sqrt (2 * m : ℕ)) := by ring
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m) / Real.sqrt (2 * m : ℕ) := by positivity
    have hquarter : (1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * m) / Real.sqrt (2 * m : ℕ)) ≤
        (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt (2 * m : ℕ)) := by
      rw [hhalf]
      linarith
    exact hquarter.trans hbound
  · have hm : 1 ≤ m := by omega
    have hmono : (2 * m).choose (2 * m / 2) ≤ (2 * m + 1).choose ((2 * m + 1) / 2) :=
      monotone_choose_half (by omega)
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv] at hmono
    have hmonoR : ((2 * m).choose m : ℝ) ≤
        ((2 * m + 1).choose ((2 * m + 1) / 2) : ℝ) := by exact_mod_cast hmono
    have hw := Real.inv_two_mul_sqrt_le_centralBinomHalf hm
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose] at hw
    have hpow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hw
    have hsqrt : Real.sqrt m ≤ Real.sqrt (2 * m + 1 : ℕ) := by
      refine Real.sqrt_le_sqrt ?_
      exact_mod_cast (by omega : m ≤ 2 * m + 1)
    have hm_pos : (0 : ℝ) < 2 * Real.sqrt m := by positivity
    have hbound : (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt (2 * m + 1 : ℕ)) ≤
        ((2 * m).choose m : ℝ) := by
      calc (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt (2 * m + 1 : ℕ))
          ≤ (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt m) := by
            gcongr
        _ ≤ ((2 * m).choose m : ℝ) := by
            rw [div_le_iff₀ hm_pos]
            exact hw
    have hrew : (1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * m + 1) / Real.sqrt (2 * m + 1 : ℕ)) =
        (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt (2 * m + 1 : ℕ)) := by
      rw [pow_succ']
      ring
    rw [hrew]
    exact hbound.trans hmonoR

/-- Central binomial asymptotic (`\label{eq:asymptotic_round}` prerequisite):
`R.choose (R / 2) =Θ[atTop] (2 ^ R / √R)`. -/
theorem choose_half_isTheta :
    (fun R : ℕ ↦ (R.choose (R / 2) : ℝ)) =Θ[atTop] (fun R : ℕ ↦ (2 : ℝ) ^ R / Real.sqrt R) := by
  refine Asymptotics.IsBigO.antisymm ?_ ?_
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hle := choose_half_upper_bound hR
    have hpos1 : (0 : ℝ) ≤ (R.choose (R / 2) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ R / Real.sqrt R := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpos1, Real.norm_eq_abs, abs_of_nonneg hpos2]
    exact hle
  · refine Asymptotics.IsBigO.of_bound 4 ?_
    filter_upwards [eventually_ge_atTop 2] with R hR
    have hle := choose_half_lower_bound hR
    have hpos1 : (0 : ℝ) ≤ (R.choose (R / 2) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ R / Real.sqrt R := by positivity
    have hmul : (2 : ℝ) ^ R / Real.sqrt R ≤ 4 * (R.choose (R / 2) : ℝ) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hpos2, Real.norm_eq_abs, abs_of_nonneg hpos1]
    exact hmul

/-- Corollary 1 (`\label{eq:asymptotic_round}`): as `N → ∞`, the unconstrained minimum round count
satisfies `R^\star_\infty = logb 2 (N - 1) + (1 / 2) * logb 2 (logb 2 (N - 1)) + O(1)`. -/
theorem unconstrainedMinRounds_asymptotic :
    (fun N : ℕ ↦ (unconstrainedMinRounds N : ℝ) -
      (Real.logb 2 (N - 1 : ℝ) +
        (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (N - 1 : ℝ)))) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 17] with N hN
  set R : ℕ := unconstrainedMinRounds N
  set L : ℝ := Real.logb 2 ((N : ℝ) - 1)
  have h16 : (16 : ℕ) ≤ N - 1 := by omega
  have h5_lt_R : 5 < R := by
    by_contra hle
    push Not at hle
    have hR10 : R.choose (R / 2) ≤ Nat.choose 5 (5 / 2) := monotone_choose_half hle
    have h5val : Nat.choose 5 (5 / 2) = 10 := by decide
    have hmem : N - 1 ≤ R.choose (R / 2) := (unconstrainedMinRounds_mem N).2
    omega
  have hR6 : 6 ≤ R := by omega
  have hRm1_2 : 2 ≤ R - 1 := by omega
  have hlt : ((R - 1).choose ((R - 1) / 2) : ℝ) < (N : ℝ) - 1 := by
    have hnat := choose_half_lt_of_lt_unconstrainedMinRounds (N := N) (R := R - 1)
      (by omega) (Nat.sub_lt (by omega) one_pos)
    have hnatR : (((R - 1).choose ((R - 1) / 2) : ℕ) : ℝ) < ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hnatR
  have hle : (N : ℝ) - 1 ≤ (R.choose (R / 2) : ℝ) := by
    have hnat := (unconstrainedMinRounds_mem N).2
    have hnatR : ((N - 1 : ℕ) : ℝ) ≤ ((R.choose (R / 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hnatR
  have hN_ge : (16 : ℝ) ≤ (N : ℝ) - 1 := by
    have : ((16 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h16
    rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this
  have hN_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt R := by positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  have hlow_N : (1 / 8 : ℝ) * ((2 : ℝ) ^ R / Real.sqrt R) ≤ (N : ℝ) - 1 := by
    have hlow1 := choose_half_lower_bound hRm1_2
    have hsqrt_mono : Real.sqrt ((R - 1 : ℕ) : ℝ) ≤ Real.sqrt (R : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le R 1))
    have hpow_eq : (2 : ℝ) ^ (R - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ R := by
      have hR1 : R = (R - 1) + 1 := by omega
      conv_rhs => rw [hR1, pow_succ']
      ring
    have hsqrt_m1_pos : (0 : ℝ) < Real.sqrt ((R - 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((R - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < R - 1)
      exact Real.sqrt_pos.mpr this
    have hstep : (1 / 8 : ℝ) * ((2 : ℝ) ^ R / Real.sqrt R) ≤
        (1 / 4 : ℝ) * ((2 : ℝ) ^ (R - 1) / Real.sqrt ((R - 1 : ℕ) : ℝ)) := by
      rw [hpow_eq]
      have hdiv : (2 : ℝ) ^ R / Real.sqrt R ≤ (2 : ℝ) ^ R / Real.sqrt ((R - 1 : ℕ) : ℝ) := by
        gcongr
      have hrew : (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ R / Real.sqrt ((R - 1 : ℕ) : ℝ)) =
          (1 / 8 : ℝ) * ((2 : ℝ) ^ R / Real.sqrt ((R - 1 : ℕ) : ℝ)) := by ring
      rw [hrew]
      linarith
    exact hstep.trans (hlow1.trans hlt.le)
  have hup_N : (N : ℝ) - 1 ≤ 2 * ((2 : ℝ) ^ R / Real.sqrt R) :=
    hle.trans (choose_half_upper_bound (by omega))
  have hlog_pow_sqrt :
      Real.logb 2 ((2 : ℝ) ^ R / Real.sqrt R) = (R : ℝ) - (1 / 2 : ℝ) * Real.logb 2 R := by
    rw [Real.logb_div hpow_pos.ne' hsqrt_pos.ne', Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, Real.sqrt_eq_rpow,
      Real.logb_rpow_eq_mul_logb_of_pos hR_pos]
  have hlog_low :
      (R : ℝ) - (1 / 2 : ℝ) * Real.logb 2 R - 3 ≤ L := by
    have hmono := Real.logb_le_logb_of_le one_lt_two (by positivity) hlow_N
    have h18 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
      rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) by norm_num,
        Real.logb_rpow zero_lt_two (by norm_num)]
    rw [Real.logb_mul (by norm_num) (by positivity), h18, hlog_pow_sqrt] at hmono
    linarith
  have hlog_up :
      L ≤ (R : ℝ) - (1 / 2 : ℝ) * Real.logb 2 R + 1 := by
    have hmono := Real.logb_le_logb_of_le one_lt_two hN_pos hup_N
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two,
      hlog_pow_sqrt] at hmono
    linarith
  have hL_ge4 : 4 ≤ L := by
    have hmono := Real.logb_le_logb_of_le one_lt_two (by norm_num : (0 : ℝ) < 16) hN_ge
    have h16pow : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one]
      norm_num
    linarith
  have hL_pos : 0 < L := by linarith
  have hL_le_R : L ≤ R := by
    have hN_pow : (N : ℝ) - 1 ≤ (2 : ℝ) ^ (R : ℝ) := by
      have hchoose_pow : R.choose (R / 2) ≤ 2 ^ R := Nat.choose_le_two_pow R (R / 2)
      have hR_pow : ((R.choose (R / 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ R := by exact_mod_cast hchoose_pow
      rw [← Real.rpow_natCast] at hR_pow
      exact hle.trans hR_pow
    exact (Real.logb_le_iff_le_rpow one_lt_two hN_pos).mpr hN_pow
  have hlogR_le_R : Real.logb 2 R ≤ R := by
    have hlt2 : R < 2 ^ R := Nat.lt_two_pow_self
    have hlt2R : (R : ℝ) ≤ (2 : ℝ) ^ (R : ℝ) := by
      have hcast : (R : ℝ) < ((2 ^ R : ℕ) : ℝ) := by exact_mod_cast hlt2
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hcast
      exact hcast.le
    exact (Real.logb_le_iff_le_rpow one_lt_two hR_pos).mpr hlt2R
  have hR_le_4L : (R : ℝ) ≤ 4 * L := by
    have hhalf : (1 / 2 : ℝ) * R - 3 ≤ L := by linarith
    linarith
  have hlog_R_L : |Real.logb 2 R - Real.logb 2 L| ≤ 2 := by
    have h1 : Real.logb 2 L ≤ Real.logb 2 R :=
      Real.logb_le_logb_of_le one_lt_two hL_pos hL_le_R
    have h2 : Real.logb 2 R ≤ 2 + Real.logb 2 L := by
      have hle4 := Real.logb_le_logb_of_le one_lt_two hR_pos hR_le_4L
      have h4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two, mul_one]
        norm_num
      rw [Real.logb_mul (by norm_num) hL_pos.ne', h4] at hle4
      exact hle4
    rw [abs_le]
    constructor <;> linarith
  have hdiff1 : |(R : ℝ) - (L + (1 / 2 : ℝ) * Real.logb 2 R)| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith
  have htri : |(R : ℝ) - (L + (1 / 2 : ℝ) * Real.logb 2 L)| ≤
      |(R : ℝ) - (L + (1 / 2 : ℝ) * Real.logb 2 R)| +
        |(1 / 2 : ℝ) * (Real.logb 2 R - Real.logb 2 L)| := by
    have heq : (R : ℝ) - (L + (1 / 2 : ℝ) * Real.logb 2 L) =
        ((R : ℝ) - (L + (1 / 2 : ℝ) * Real.logb 2 R)) +
          ((1 / 2 : ℝ) * (Real.logb 2 R - Real.logb 2 L)) := by ring
    rw [heq]
    exact abs_add_le _ _
  have hhalf_abs : |(1 / 2 : ℝ) * (Real.logb 2 R - Real.logb 2 L)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hfinal : |(R : ℝ) - (L + (1 / 2 : ℝ) * Real.logb 2 L)| ≤ 4 := by linarith
  simpa [Real.norm_eq_abs] using hfinal

/-! ### Table II: Exact Round-Count Benchmarks -/

/-- Table II exact round-count benchmarks (`\label{tab:round_scaling}`) for
`N ∈ {5, 10, 20, 50, 100, 1000}`. -/
theorem tableII_round_scaling :
    (unconstrainedMinRounds 5 = 4 ∧ protocolCycleRounds (unconstrainedMinRounds 5) = 6 ∧
      smnrCycleRounds 4 1 = 6) ∧
    (unconstrainedMinRounds 10 = 5 ∧ protocolCycleRounds (unconstrainedMinRounds 10) = 7 ∧
      smnrCycleRounds 9 1 = 11) ∧
    (unconstrainedMinRounds 20 = 6 ∧ protocolCycleRounds (unconstrainedMinRounds 20) = 8 ∧
      smnrCycleRounds 19 1 = 21) ∧
    (unconstrainedMinRounds 50 = 8 ∧ protocolCycleRounds (unconstrainedMinRounds 50) = 10 ∧
      smnrCycleRounds 49 1 = 51) ∧
    (unconstrainedMinRounds 100 = 9 ∧ protocolCycleRounds (unconstrainedMinRounds 100) = 11 ∧
      smnrCycleRounds 99 1 = 101) ∧
    (unconstrainedMinRounds 1000 = 13 ∧ protocolCycleRounds (unconstrainedMinRounds 1000) = 15 ∧
      smnrCycleRounds 999 1 = 1001) := by
  have h5 : unconstrainedMinRounds 5 = 4 :=
    (unconstrainedMinRounds_eq_iff_of_two_le (by norm_num)).mpr (by decide)
  have h10 : unconstrainedMinRounds 10 = 5 :=
    (unconstrainedMinRounds_eq_iff_of_two_le (by norm_num)).mpr (by decide)
  have h20 : unconstrainedMinRounds 20 = 6 :=
    (unconstrainedMinRounds_eq_iff_of_two_le (by norm_num)).mpr (by decide)
  have h50 : unconstrainedMinRounds 50 = 8 :=
    (unconstrainedMinRounds_eq_iff_of_two_le (by norm_num)).mpr (by decide)
  have h100 : unconstrainedMinRounds 100 = 9 :=
    (unconstrainedMinRounds_eq_iff_of_two_le (by norm_num)).mpr (by decide)
  have h1000 : unconstrainedMinRounds 1000 = 13 :=
    (unconstrainedMinRounds_eq_iff_of_two_le (by norm_num)).mpr (by decide)
  simp only [h5, h10, h20, h50, h100, h1000, protocolCycleRounds_apply, smnrCycleRounds_apply]
  decide

end Papers.arxiv_2609_33753
