module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, Kristopher Tapp, "An
   autocomplete model for elections", arXiv:2610.33035 (v1), https://arxiv.org/abs/2610.33035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33035.Defs
public import Papers.arxiv_2610_33035.MaxEntropy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import PaperLib.InformationTheory.Coding.RankModulation.DiaconisGraham

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.MetricSpace.Polish

/-!
# Profile Metrics, Coverage, Novelty, Frequency Spectrum, and Positionwise Distance

This module formalizes the empirical profile distributions, evaluation metrics, combinatorial
frequency-spectrum identities, and positionwise distance from Section 7 (`sec:empirics`),
Table `tab:spectrum-pentland`, and Appendix C (`sec:empirical-details`) of Duchin and Tapp
(`arXiv:2610.33035v1`).

## Main declarations

- `empiricalDist`, `distMentionFreq_empiricalDist`, `distSuccessionMatrix_empiricalDist`,
  `empiricalDist_mem_maxEntropyFeasible`: the empirical ballot distribution on `P ≠ 0` and its
  compatibility with succession matrices and `maxEntropyFeasible`.
- `impartialCultureDist`, `impartialCultureAllDist`: impartial culture distributions over complete
  ballots (`m!`) and over all nonempty ballots.
- `footruleDiam`, `perm_footruleDist_le_diam`, `exists_perm_footruleDist_eq_diam`: the complete
  ballot diameter `⌊m^2 / 2⌋ / 2` under half Spearman footrule distance.
- `pessimisticBordaScore`, `pessimisticBordaDist`, `FootruleBallot`, `ballotDistMeasure`,
  `normalizedWassersteinDist`: pessimistic Borda metric on partial ballots and normalized
  Wasserstein earth-mover distance on `BallotDist C`.
- `expectedCoverage`, `empiricalCoverage`, `expectedNovelty`, `bootstrap_novelty_zero`,
  `heldOut_empirical_coverage`: coverage and novelty metrics for train-test profile evaluation.
- `expectedFreqSpectrum`, `expectedFreqSpectrumGe`, `expectedDistinctTypes`,
  `sum_expectedFreqSpectrum_eq_card`, `sum_pos_expectedFreqSpectrum_eq_distinct`,
  `sum_mul_expectedFreqSpectrum_eq_N`: frequency-spectrum expectations and identities.
- `ballotPositionProb`, `positionwiseMatrix`, `sum_positionwiseMatrix_col`,
  `sum_positionwiseMatrix_row`, `RankSlot`, `colMeasure`, `positionwiseDist`: random-completion
  frequency matrix (doubly stochastic) and `W₁`-column-sum positionwise distance.

## Source correspondence

- Section 7 (`sec:empirics`, L573–635), Table `tab:spectrum-pentland`, and Appendix C
  (`sec:empirical-details`, L937–952).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

open MeasureTheory
open scoped ENNReal BigOperators

section ProfileDistributions

variable {C : Type*}

private lemma sum_ite_count_eq_card_filter [Fintype C] [DecidableEq C]
    (p : NonemptyBallot C → Prop) [DecidablePred p] (P : Profile C) :
    (∑ σ : NonemptyBallot C, if p σ then Multiset.count σ P else 0) = (P.filter p).card := by
  induction P using Multiset.induction_on with
  | empty => simp
  | @cons τ Q ih =>
    rw [Multiset.filter_cons]
    have hsplit : ∀ σ : NonemptyBallot C,
        (if p σ then Multiset.count σ (τ ::ₘ Q) else 0) =
          (if p σ then Multiset.count σ Q else 0) +
            (if τ = σ then (if p σ then 1 else 0) else 0) := fun σ ↦ by
      by_cases hp : p σ
      · by_cases h : τ = σ <;> simp [hp, h, eq_comm]
      · simp [hp]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [ih]
    have hsingle : (∑ σ : NonemptyBallot C, if τ = σ then (if p σ then 1 else 0) else 0) =
        if p τ then 1 else 0 := by
      rw [Finset.sum_eq_single τ]
      · simp
      · intro σ _ hne
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
      · intro hmem
        exact absurd (Finset.mem_univ τ) hmem
    rw [hsingle]
    split_ifs <;> simp [Nat.add_comm]

private lemma sum_count_eq_card [Fintype C] [DecidableEq C] (P : Profile C) :
    ∑ σ : NonemptyBallot C, Multiset.count σ P = Multiset.card P := by
  have h := sum_ite_count_eq_card_filter (fun _ ↦ True) P
  simp only [↓reduceIte, Multiset.filter_true] at h
  exact h

/-- The empirical ballot distribution `ν_P ∈ Δ(ℬ)` of a nonempty profile `P`. -/
noncomputable def empiricalDist [Fintype C] [DecidableEq C] (P : Profile C) (hP : P ≠ 0) :
    BallotDist C :=
  PMF.ofFintype (fun σ : NonemptyBallot C ↦ (Multiset.count σ P : ℝ≥0∞) / (Multiset.card P : ℝ≥0∞))
    (by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_count_eq_card,
        ← div_eq_mul_inv]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hP).ne')
        (ENNReal.natCast_ne_top _))

@[simp]
lemma empiricalDist_apply [Fintype C] [DecidableEq C] (P : Profile C) (hP : P ≠ 0)
    (σ : NonemptyBallot C) :
    empiricalDist P hP σ = (Multiset.count σ P : ℝ≥0∞) / (Multiset.card P : ℝ≥0∞) := by
  unfold empiricalDist; rw [PMF.ofFintype_apply]

lemma empiricalDist_toReal [Fintype C] [DecidableEq C] (P : Profile C) (hP : P ≠ 0)
    (σ : NonemptyBallot C) :
    (empiricalDist P hP σ).toReal = (Multiset.count σ P : ℝ) / (Multiset.card P : ℝ) := by
  simp [empiricalDist_apply, ENNReal.toReal_div]

lemma empiricalDist_pos_iff [Fintype C] [DecidableEq C] (P : Profile C) (hP : P ≠ 0)
    (σ : NonemptyBallot C) :
    0 < empiricalDist P hP σ ↔ σ ∈ P := by
  rw [empiricalDist_apply, ENNReal.div_pos_iff]
  simp only [Nat.cast_ne_zero, Multiset.count_ne_zero, ENNReal.natCast_ne_top, ne_eq,
    not_false_eq_true, and_true]

private lemma sum_ite_empiricalDist_toReal [Fintype C] [DecidableEq C] (P : Profile C)
    (hP : P ≠ 0) (p : NonemptyBallot C → Prop) [DecidablePred p] :
    (∑ σ : NonemptyBallot C, if p σ then (empiricalDist P hP σ).toReal else 0) =
      ((P.filter p).card : ℝ) / (Multiset.card P : ℝ) := by
  have hterm : ∀ σ : NonemptyBallot C,
      (if p σ then (empiricalDist P hP σ).toReal else 0) =
        ((if p σ then Multiset.count σ P else 0 : ℕ) : ℝ) / (Multiset.card P : ℝ) := fun σ ↦ by
    rw [empiricalDist_toReal]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_div, ← Nat.cast_sum, sum_ite_count_eq_card_filter]

/-- Mention frequency of candidate `i` under `empiricalDist P hP` equals `mentionFreq P i`. -/
theorem distMentionFreq_empiricalDist [Fintype C] [DecidableEq C] (P : Profile C) (hP : P ≠ 0)
    (i : C) :
    distMentionFreq (empiricalDist P hP) i = mentionFreq P i := by
  rw [distMentionFreq_def, sum_ite_empiricalDist_toReal, mentionFreq_def, mentionCount_def]

/-- Pair occurrence frequency under `empiricalDist P hP` equals `pairFreq P x y`. -/
theorem distPairFreq_empiricalDist [Fintype C] [DecidableEq C] (P : Profile C) (hP : P ≠ 0)
    (x y : Option C) :
    distPairFreq (empiricalDist P hP) x y = pairFreq P x y := by
  rw [distPairFreq_def, sum_ite_empiricalDist_toReal, pairFreq_def, pairCount_def]

private lemma sum_length_mul_count [Fintype C] [DecidableEq C] (P : Profile C) :
    ∑ σ : NonemptyBallot C, (σ.1.length : ℝ) * (Multiset.count σ P : ℝ) =
      ((P.map (fun σ ↦ σ.1.length)).sum : ℝ) := by
  induction P using Multiset.induction_on with
  | empty => simp
  | @cons τ Q ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    have hsplit : ∀ σ : NonemptyBallot C,
        (σ.1.length : ℝ) * (Multiset.count σ (τ ::ₘ Q) : ℝ) =
          (σ.1.length : ℝ) * (Multiset.count σ Q : ℝ) +
            (if τ = σ then (σ.1.length : ℝ) else 0) := fun σ ↦ by
      by_cases h : τ = σ <;> simp [h, eq_comm, mul_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [ih]
    have hsingle : (∑ σ : NonemptyBallot C, if τ = σ then (σ.1.length : ℝ) else 0) =
        (τ.1.length : ℝ) := by
      rw [Finset.sum_eq_single τ]
      · simp
      · intro σ _ hne
        split_ifs with h
        · exact absurd h.symm hne
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ τ) hmem
    rw [hsingle, add_comm]

/-- Expected ballot length under `empiricalDist P hP` equals `avgBallotLength P`. -/
theorem distAvgLength_empiricalDist [Fintype C] [DecidableEq C] (P : Profile C) (hP : P ≠ 0) :
    distAvgLength (empiricalDist P hP) = avgBallotLength P := by
  rw [distAvgLength_def, avgBallotLength_def]
  simp_rw [empiricalDist_toReal, mul_div_assoc', ← Finset.sum_div, sum_length_mul_count]

/-- The succession matrix induced by `empiricalDist P hP` equals `successionMatrix P`. -/
theorem distSuccessionMatrix_empiricalDist [Fintype C] [DecidableEq C] (P : Profile C)
    (hP : P ≠ 0) :
    distSuccessionMatrix (empiricalDist P hP) = successionMatrix P := by
  ext x y
  rcases x with _ | i
  · rw [distSuccessionMatrix_apply, distExtMentionFreq_none, div_one,
      distPairFreq_empiricalDist, successionMatrix_none]
  · rw [distSuccessionMatrix_apply, distExtMentionFreq_some, distPairFreq_empiricalDist,
      distMentionFreq_empiricalDist, pairFreq_def, mentionFreq_def, successionMatrix_some]
    have hcard_ne : (Multiset.card P : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hP).ne'
    exact div_div_div_cancel_right₀ hcard_ne _ _

/-- `empiricalDist P hP` has positive mentions iff every candidate is ranked on some ballot in
`P`. -/
theorem hasPositiveMentions_empiricalDist_iff [Fintype C] [DecidableEq C] (P : Profile C)
    (hP : P ≠ 0) :
    HasPositiveMentions (empiricalDist P hP) ↔ ∀ i : C, ∃ σ ∈ P, i ∈ σ.1 := by
  rw [hasPositiveMentions_iff]
  refine forall_congr' fun i ↦ ?_
  rw [distMentionFreq_empiricalDist, mentionFreq_def]
  have hcard_pos : (0 : ℝ) < Multiset.card P := Nat.cast_pos.mpr (Multiset.card_pos.mpr hP)
  rw [div_pos_iff_of_pos_right hcard_pos, Nat.cast_pos, mentionCount_pos_iff]

/-- If `P` is nonempty and mentions every candidate, `empiricalDist P hP` belongs to
`maxEntropyFeasible (successionMatrix P)`. -/
theorem empiricalDist_mem_maxEntropyFeasible [Fintype C] [DecidableEq C] (P : Profile C)
    (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) :
    empiricalDist P hP ∈ maxEntropyFeasible (successionMatrix P) :=
  (mem_maxEntropyFeasible_iff (successionMatrix P) (empiricalDist P hP)).mpr
    ⟨(hasPositiveMentions_empiricalDist_iff P hP).mpr hment,
      distSuccessionMatrix_empiricalDist P hP⟩

instance instDecidableIsCompleteBallot [Fintype C] (σ : NonemptyBallot C) :
    Decidable (IsCompleteBallot σ) :=
  decidable_of_iff (σ.1.length = Fintype.card C) (isCompleteBallot_iff σ).symm

/-- The finite set of all complete ballots on `C`. -/
def completeBallots (C : Type*) [Fintype C] : Finset (NonemptyBallot C) :=
  Finset.univ.filter fun σ ↦ IsCompleteBallot σ

@[simp]
lemma mem_completeBallots_iff [Fintype C] (σ : NonemptyBallot C) :
    σ ∈ completeBallots C ↔ IsCompleteBallot σ := by
  unfold completeBallots; simp

/-- Construct a complete ballot on `C` from an enumeration `e : C ≃ Fin (Fintype.card C)` and a
permutation `π : Equiv.Perm (Fin (Fintype.card C))` where candidate `i` occupies rank `π (e i)`. -/
def ballotOfPerm [Fintype C] [Nonempty C] (e : C ≃ Fin (Fintype.card C))
    (π : Equiv.Perm (Fin (Fintype.card C))) : NonemptyBallot C :=
  ⟨List.ofFn (fun r : Fin (Fintype.card C) ↦ e.symm (π.symm r)),
    List.nodup_ofFn.mpr (e.symm.injective.comp π.symm.injective),
    by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_ofFn, List.length_nil] at hlen
      exact Fintype.card_ne_zero hlen⟩

lemma ballotOfPerm_val [Fintype C] [Nonempty C] (e : C ≃ Fin (Fintype.card C))
    (π : Equiv.Perm (Fin (Fintype.card C))) :
    (ballotOfPerm e π).1 = List.ofFn (fun r : Fin (Fintype.card C) ↦ e.symm (π.symm r)) := by
  unfold ballotOfPerm; rfl

lemma isCompleteBallot_ballotOfPerm [Fintype C] [Nonempty C] (e : C ≃ Fin (Fintype.card C))
    (π : Equiv.Perm (Fin (Fintype.card C))) :
    IsCompleteBallot (ballotOfPerm e π) := by
  rw [isCompleteBallot_iff, ballotOfPerm_val, List.length_ofFn]

lemma nonempty_completeBallots (C : Type*) [Fintype C] [Nonempty C] :
    (completeBallots C).Nonempty := by
  let e := Fintype.equivFin C
  exact ⟨ballotOfPerm e 1, (mem_completeBallots_iff _).mpr (isCompleteBallot_ballotOfPerm e 1)⟩

private lemma mem_of_isCompleteBallot [Fintype C] {σ : NonemptyBallot C}
    (hσ : IsCompleteBallot σ) (i : C) : i ∈ σ.1 := by
  classical
  have hcard : σ.1.toFinset.card = Fintype.card C := by
    rw [List.toFinset_card_of_nodup σ.2.1, (isCompleteBallot_iff σ).mp hσ]
  have huniv : σ.1.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ i)

lemma exists_perm_eq_of_isCompleteBallot [Fintype C] [Nonempty C]
    (e : C ≃ Fin (Fintype.card C)) {σ : NonemptyBallot C} (hσ : IsCompleteBallot σ) :
    ∃ π : Equiv.Perm (Fin (Fintype.card C)), ballotOfPerm e π = σ := by
  have hlen : σ.1.length = Fintype.card C := (isCompleteBallot_iff σ).mp hσ
  let f : Fin (Fintype.card C) → Fin (Fintype.card C) :=
    fun r ↦ e (σ.1[r.1]'(by omega))
  have hinj : Function.Injective f := by
    intro r₁ r₂ heq
    have hget : σ.1[r₁.1]'(by omega) = σ.1[r₂.1]'(by omega) := e.injective heq
    exact Fin.ext (List.Nodup.getElem_inj_iff σ.2.1 |>.mp hget)
  let eqv : Equiv.Perm (Fin (Fintype.card C)) :=
    (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)).symm
  refine ⟨eqv, Subtype.ext ?_⟩
  rw [ballotOfPerm_val]
  refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_
  have hk_lt : k < Fintype.card C := by simpa [hlen] using hk2
  simp only [List.getElem_ofFn, eqv, Equiv.symm_symm, Equiv.ofBijective_apply, f,
    Equiv.symm_apply_apply]

lemma card_completeBallots (C : Type*) [Fintype C] [Nonempty C] :
    (completeBallots C).card = Nat.factorial (Fintype.card C) := by
  let e := Fintype.equivFin C
  have hcard : (completeBallots C).card =
      Fintype.card {σ : NonemptyBallot C // IsCompleteBallot σ} := by
    unfold completeBallots; rw [Fintype.card_subtype]
  rw [hcard]
  let eqv : Equiv.Perm (Fin (Fintype.card C)) ≃
      {σ : NonemptyBallot C // IsCompleteBallot σ} :=
    { toFun := fun π ↦ ⟨ballotOfPerm e π, isCompleteBallot_ballotOfPerm e π⟩
      invFun := fun b ↦ Classical.choose (exists_perm_eq_of_isCompleteBallot e b.2)
      left_inv := fun π ↦ by
        have hspec := Classical.choose_spec
          (exists_perm_eq_of_isCompleteBallot e (isCompleteBallot_ballotOfPerm e π))
        have hval := congrArg Subtype.val hspec
        rw [ballotOfPerm_val, ballotOfPerm_val] at hval
        have hsymm_eq : (Classical.choose
            (exists_perm_eq_of_isCompleteBallot e (isCompleteBallot_ballotOfPerm e π))).symm =
            π.symm := by
          ext r
          have hget := congrArg (fun l : List C ↦ l[r.1]?) hval
          simp only [List.getElem?_ofFn, r.isLt, ↓reduceDIte, Option.some.injEq] at hget
          simpa using congrArg Fin.val (congrArg e hget)
        simpa using congrArg Equiv.symm hsymm_eq
      right_inv := fun b ↦ Subtype.ext
        (Classical.choose_spec (exists_perm_eq_of_isCompleteBallot e b.2)) }
  rw [← Fintype.card_congr eqv, Fintype.card_perm, Fintype.card_fin]

/-- Impartial culture distribution (`IC`): uniform over all `m!` complete ballots. -/
noncomputable def impartialCultureDist [Fintype C] [Nonempty C] : BallotDist C :=
  PMF.ofFintype
    (fun σ : NonemptyBallot C ↦
      if IsCompleteBallot σ then ((completeBallots C).card : ℝ≥0∞)⁻¹ else 0)
    (by
      have hcard_ne : (completeBallots C).card ≠ 0 :=
        Finset.card_ne_zero.mpr (nonempty_completeBallots C)
      have hsum : (∑ σ : NonemptyBallot C,
          if IsCompleteBallot σ then ((completeBallots C).card : ℝ≥0∞)⁻¹ else 0) =
          ∑ σ ∈ completeBallots C, ((completeBallots C).card : ℝ≥0∞)⁻¹ := by
        unfold completeBallots; rw [Finset.sum_filter]
      rw [hsum, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard_ne) (ENNReal.natCast_ne_top _)])

@[simp]
lemma impartialCultureDist_apply [Fintype C] [Nonempty C] (σ : NonemptyBallot C) :
    impartialCultureDist σ =
      if IsCompleteBallot σ then ((completeBallots C).card : ℝ≥0∞)⁻¹ else 0 := by
  unfold impartialCultureDist; rw [PMF.ofFintype_apply]

lemma impartialCultureDist_toReal [Fintype C] [Nonempty C] (σ : NonemptyBallot C) :
    (impartialCultureDist σ).toReal =
      if IsCompleteBallot σ then (1 : ℝ) / (Nat.factorial (Fintype.card C) : ℝ) else 0 := by
  rw [impartialCultureDist_apply, card_completeBallots]
  split_ifs <;> simp [ENNReal.toReal_inv, one_div]

lemma impartialCultureDist_pos_iff [Fintype C] [Nonempty C] (σ : NonemptyBallot C) :
    0 < impartialCultureDist σ ↔ IsCompleteBallot σ := by
  rw [impartialCultureDist_apply, card_completeBallots]
  split_ifs with h
  · simp only [h, iff_true]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  · simp only [lt_self_iff_false, false_iff]
    exact h

private lemma nonempty_nonemptyBallot [Nonempty C] : Nonempty (NonemptyBallot C) :=
  ⟨bulletBallot (Classical.arbitrary C)⟩

/-- Impartial culture over all ballots (`IC-all`): uniform over all nonempty duplicate-free
ballots on `C`. -/
noncomputable def impartialCultureAllDist [Fintype C] [Nonempty C] : BallotDist C :=
  PMF.ofFintype (fun _ : NonemptyBallot C ↦ (Fintype.card (NonemptyBallot C) : ℝ≥0∞)⁻¹)
    (by
      have : Nonempty (NonemptyBallot C) := nonempty_nonemptyBallot
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])

@[simp]
lemma impartialCultureAllDist_apply [Fintype C] [Nonempty C] (σ : NonemptyBallot C) :
    impartialCultureAllDist σ = (Fintype.card (NonemptyBallot C) : ℝ≥0∞)⁻¹ := by
  unfold impartialCultureAllDist; rw [PMF.ofFintype_apply]

lemma impartialCultureAllDist_toReal [Fintype C] [Nonempty C] (σ : NonemptyBallot C) :
    (impartialCultureAllDist σ).toReal = (1 : ℝ) / (Fintype.card (NonemptyBallot C) : ℝ) := by
  simp [impartialCultureAllDist_apply, ENNReal.toReal_inv, one_div]

end ProfileDistributions

section FootruleAndWasserstein

variable {C : Type*}

abbrev _root_.Equiv.Perm.footruleDist {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) : ℕ :=
  PaperLib.Equiv.Perm.footruleDist σ₁ σ₂

/-- Diameter of the complete-ballot space on `m` candidates under half Spearman footrule distance:
`⌊m^2 / 2⌋ / 2`. -/
noncomputable def footruleDiam (m : ℕ) : ℝ :=
  ((m * m / 2 : ℕ) : ℝ) / 2

lemma footruleDiam_def (m : ℕ) : footruleDiam m = ((m * m / 2 : ℕ) : ℝ) / 2 := by
  unfold footruleDiam; rfl

lemma footruleDiam_nonneg (m : ℕ) : 0 ≤ footruleDiam m := by
  rw [footruleDiam_def]; positivity

lemma footruleDiam_pos {m : ℕ} (hm : 2 ≤ m) : 0 < footruleDiam m := by
  rw [footruleDiam_def]
  have h1 : 1 ≤ m * m / 2 := by have : 4 ≤ m * m := Nat.mul_le_mul hm hm; omega
  have hcast : (0 : ℝ) < (m * m / 2 : ℕ) := Nat.cast_pos.mpr h1
  linarith

private lemma sum_natAbs_two_mul_sub (m : ℕ) :
    (∑ i : Fin m, (2 * (i.1 : ℤ) - ((m : ℤ) - 1)).natAbs) = m * m / 2 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp
    · simp
    · rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0 : (2 * ((0 : Fin (k + 2)).1 : ℤ) - (((k + 2 : ℕ) : ℤ) - 1)).natAbs = k + 1 := by
        simp only [Fin.val_zero, Nat.cast_add, Nat.cast_ofNat]; omega
      have hlast : (2 * ((Fin.last k : Fin (k + 1)).succ.1 : ℤ) -
          (((k + 2 : ℕ) : ℤ) - 1)).natAbs = k + 1 := by
        simp only [Fin.val_succ, Fin.val_last, Nat.cast_add, Nat.cast_ofNat]; omega
      have hmid : (∑ i : Fin k, (2 * ((i.castSucc.succ : Fin (k + 2)).1 : ℤ) -
            (((k + 2 : ℕ) : ℤ) - 1)).natAbs) =
          ∑ i : Fin k, (2 * (i.1 : ℤ) - ((k : ℤ) - 1)).natAbs := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        omega
      have hmul : (k + 2) * (k + 2) = k * k + 2 * (2 * k + 2) := by ring
      have hdiv : (k + 2) * (k + 2) / 2 = k * k / 2 + 2 * k + 2 := by
        rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]; omega
      rw [h0, hlast, hmid, ih k (by omega), hdiv]
      omega

private lemma perm_footruleDist_le_nat (m : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin m)) :
    σ₁.footruleDist σ₂ ≤ m * m / 2 := by
  have h2 : 2 * σ₁.footruleDist σ₂ ≤ 2 * (m * m / 2) := by
    dsimp only [Equiv.Perm.footruleDist]
    rw [PaperLib.Equiv.Perm.footruleDist_def, Finset.mul_sum]
    have hbound : ∀ i : Fin m,
        2 * ((σ₁ i : ℤ) - (σ₂ i : ℤ)).natAbs ≤
          (2 * ((σ₁ i : ℤ)) - ((m : ℤ) - 1)).natAbs +
          (2 * ((σ₂ i : ℤ)) - ((m : ℤ) - 1)).natAbs := fun i ↦ by
      have hnat : 2 * ((σ₁ i : ℤ) - (σ₂ i : ℤ)).natAbs =
          ((2 * (σ₁ i : ℤ) - ((m : ℤ) - 1)) - (2 * (σ₂ i : ℤ) - ((m : ℤ) - 1))).natAbs := by
        have h2' : (2 : ℤ).natAbs = 2 := rfl
        rw [← h2', ← Int.natAbs_mul]; congr 1; ring
      rw [hnat]
      exact Int.natAbs_sub_le _ _
    calc
      ∑ i : Fin m, 2 * ((σ₁ i : ℤ) - (σ₂ i : ℤ)).natAbs
          ≤ ∑ i : Fin m, ((2 * (σ₁ i : ℤ) - ((m : ℤ) - 1)).natAbs +
              (2 * (σ₂ i : ℤ) - ((m : ℤ) - 1)).natAbs) :=
            Finset.sum_le_sum fun i _ ↦ hbound i
      _ = (∑ i : Fin m, (2 * (σ₁ i : ℤ) - ((m : ℤ) - 1)).natAbs) +
            (∑ i : Fin m, (2 * (σ₂ i : ℤ) - ((m : ℤ) - 1)).natAbs) :=
            Finset.sum_add_distrib
      _ = m * m / 2 + m * m / 2 := by
            rw [Equiv.sum_comp σ₁ (fun j : Fin m ↦ (2 * (j.1 : ℤ) - ((m : ℤ) - 1)).natAbs),
              Equiv.sum_comp σ₂ (fun j : Fin m ↦ (2 * (j.1 : ℤ) - ((m : ℤ) - 1)).natAbs),
              sum_natAbs_two_mul_sub]
      _ = 2 * (m * m / 2) := (two_mul _).symm
  omega

/-- Half Spearman footrule distance on `Equiv.Perm (Fin m)` is at most `footruleDiam m`. -/
theorem perm_footruleDist_le_diam (m : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin m)) :
    (σ₁.footruleDist σ₂ : ℝ) / 2 ≤ footruleDiam m := by
  rw [footruleDiam_def]
  have hle : (σ₁.footruleDist σ₂ : ℝ) ≤ ((m * m / 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (perm_footruleDist_le_nat m σ₁ σ₂)
  linarith

/-- The diameter `footruleDiam m` is attained by `1` and `Fin.revPerm`. -/
theorem exists_perm_footruleDist_eq_diam (m : ℕ) :
    ∃ σ₁ σ₂ : Equiv.Perm (Fin m), (σ₁.footruleDist σ₂ : ℝ) / 2 = footruleDiam m := by
  refine ⟨1, Fin.revPerm, ?_⟩
  dsimp only [Equiv.Perm.footruleDist]
  rw [footruleDiam_def, PaperLib.Equiv.Perm.footruleDist_def]
  have hsum : (∑ i : Fin m, (((1 : Equiv.Perm (Fin m)) i : ℤ) - (Fin.revPerm i : ℤ)).natAbs) =
      m * m / 2 := by
    rw [← sum_natAbs_two_mul_sub m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.Perm.one_apply, Fin.revPerm_apply, Fin.val_rev]
    have hi : i.1 + 1 ≤ m := i.isLt
    omega
  rw [hsum]

/-- Pessimistic Borda score of candidate `i` on ballot `σ` with `m` total candidates:
`m - idxOf i` when `i` is ranked on `σ`, and `0` when `i` is unranked. -/
def pessimisticBordaScore [DecidableEq C] (m : ℕ) (σ : NonemptyBallot C) (i : C) : ℝ :=
  if i ∈ σ.1 then (m : ℝ) - (σ.1.idxOf i : ℝ) else 0

lemma pessimisticBordaScore_def [DecidableEq C] (m : ℕ) (σ : NonemptyBallot C) (i : C) :
    pessimisticBordaScore m σ i = if i ∈ σ.1 then (m : ℝ) - (σ.1.idxOf i : ℝ) else 0 := by
  unfold pessimisticBordaScore; rfl

lemma pessimisticBordaScore_of_mem [DecidableEq C] {m : ℕ} {σ : NonemptyBallot C} {i : C}
    (hi : i ∈ σ.1) :
    pessimisticBordaScore m σ i = (m : ℝ) - (σ.1.idxOf i : ℝ) := by
  simp [pessimisticBordaScore_def, hi]

lemma pessimisticBordaScore_of_notMem [DecidableEq C] {m : ℕ} {σ : NonemptyBallot C} {i : C}
    (hi : i ∉ σ.1) :
    pessimisticBordaScore m σ i = 0 := by
  simp [pessimisticBordaScore_def, hi]

lemma pessimisticBordaScore_pos_of_mem [Fintype C] [DecidableEq C]
    {σ : NonemptyBallot C} {i : C} (hi : i ∈ σ.1) :
    0 < pessimisticBordaScore (Fintype.card C) σ i := by
  rw [pessimisticBordaScore_of_mem hi]
  have hlt : σ.1.idxOf i < σ.1.length := List.idxOf_lt_length_of_mem hi
  have hle : σ.1.length ≤ Fintype.card C := σ.2.1.length_le_card
  have hlt' : (σ.1.idxOf i : ℝ) < (Fintype.card C : ℝ) := Nat.cast_lt.mpr (lt_of_lt_of_le hlt hle)
  linarith

lemma pessimisticBordaScore_nonneg [Fintype C] [DecidableEq C] (σ : NonemptyBallot C) (i : C) :
    0 ≤ pessimisticBordaScore (Fintype.card C) σ i := by
  by_cases hi : i ∈ σ.1
  · exact (pessimisticBordaScore_pos_of_mem hi).le
  · rw [pessimisticBordaScore_of_notMem hi]

lemma pessimisticBordaScore_pos_iff [Fintype C] [DecidableEq C]
    (σ : NonemptyBallot C) (i : C) :
    0 < pessimisticBordaScore (Fintype.card C) σ i ↔ i ∈ σ.1 := by
  constructor
  · intro hpos; by_contra hi
    rw [pessimisticBordaScore_of_notMem hi] at hpos; exact lt_irrefl 0 hpos
  · exact pessimisticBordaScore_pos_of_mem

/-- Extended Spearman footrule / pessimistic Borda distance between two nonempty ballots:
`(1 / 2) ∑_{i ∈ C} |score(σ₁, i) - score(σ₂, i)|`. -/
noncomputable def pessimisticBordaDist [Fintype C] [DecidableEq C] (σ₁ σ₂ : NonemptyBallot C) :
    ℝ :=
  (∑ i : C, |pessimisticBordaScore (Fintype.card C) σ₁ i -
      pessimisticBordaScore (Fintype.card C) σ₂ i|) / 2

lemma pessimisticBordaDist_def [Fintype C] [DecidableEq C] (σ₁ σ₂ : NonemptyBallot C) :
    pessimisticBordaDist σ₁ σ₂ =
      (∑ i : C, |pessimisticBordaScore (Fintype.card C) σ₁ i -
          pessimisticBordaScore (Fintype.card C) σ₂ i|) / 2 := by
  unfold pessimisticBordaDist; rfl

lemma pessimisticBordaDist_nonneg [Fintype C] [DecidableEq C] (σ₁ σ₂ : NonemptyBallot C) :
    0 ≤ pessimisticBordaDist σ₁ σ₂ := by
  rw [pessimisticBordaDist_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

@[simp]
lemma pessimisticBordaDist_self [Fintype C] [DecidableEq C] (σ : NonemptyBallot C) :
    pessimisticBordaDist σ σ = 0 := by
  simp [pessimisticBordaDist_def]

lemma pessimisticBordaDist_comm [Fintype C] [DecidableEq C] (σ₁ σ₂ : NonemptyBallot C) :
    pessimisticBordaDist σ₁ σ₂ = pessimisticBordaDist σ₂ σ₁ := by
  rw [pessimisticBordaDist_def, pessimisticBordaDist_def]
  exact congrArg (· / 2) (Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _)

lemma pessimisticBordaDist_triangle [Fintype C] [DecidableEq C]
    (σ₁ σ₂ σ₃ : NonemptyBallot C) :
    pessimisticBordaDist σ₁ σ₃ ≤
      pessimisticBordaDist σ₁ σ₂ + pessimisticBordaDist σ₂ σ₃ := by
  rw [pessimisticBordaDist_def, pessimisticBordaDist_def, pessimisticBordaDist_def, ← add_div,
    ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ abs_sub_le _ _ _) (by norm_num)

lemma pessimisticBordaDist_eq_zero_iff [Fintype C] [DecidableEq C]
    (σ₁ σ₂ : NonemptyBallot C) :
    pessimisticBordaDist σ₁ σ₂ = 0 ↔ σ₁ = σ₂ := by
  constructor
  · intro hzero
    rw [pessimisticBordaDist_def, div_eq_zero_iff] at hzero
    rcases hzero with hsum | h2
    · have hpt : ∀ i : C,
          pessimisticBordaScore (Fintype.card C) σ₁ i =
            pessimisticBordaScore (Fintype.card C) σ₂ i := fun i ↦ by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _).mp hsum i
          (Finset.mem_univ i)
        exact sub_eq_zero.mp (abs_eq_zero.mp hi)
      have hmem : ∀ i : C, i ∈ σ₁.1 ↔ i ∈ σ₂.1 := fun i ↦ by
        rw [← pessimisticBordaScore_pos_iff σ₁ i, ← pessimisticBordaScore_pos_iff σ₂ i, hpt i]
      have hidx : ∀ i ∈ σ₁.1, σ₁.1.idxOf i = σ₂.1.idxOf i := fun i hi₁ ↦ by
        have hi₂ : i ∈ σ₂.1 := (hmem i).mp hi₁
        have heq := hpt i
        rw [pessimisticBordaScore_of_mem hi₁, pessimisticBordaScore_of_mem hi₂] at heq
        exact Nat.cast_injective (by linarith : (σ₁.1.idxOf i : ℝ) = (σ₂.1.idxOf i : ℝ))
      have hfinset : σ₁.1.toFinset = σ₂.1.toFinset := Finset.ext fun i ↦ by
        simpa [List.mem_toFinset] using hmem i
      have hlen : σ₁.1.length = σ₂.1.length := by
        rw [← List.toFinset_card_of_nodup σ₁.2.1, ← List.toFinset_card_of_nodup σ₂.2.1, hfinset]
      refine Subtype.ext (List.ext_getElem hlen fun k hk1 hk2 ↦ ?_)
      have hidx_eq : σ₂.1.idxOf (σ₁.1[k]) = k := by
        rw [← hidx _ (List.getElem_mem hk1), σ₁.2.1.idxOf_getElem k hk1]
      have hk_lt : σ₂.1.idxOf (σ₁.1[k]) < σ₂.1.length := by rw [hidx_eq]; exact hk2
      calc
        σ₁.1[k] = σ₂.1[σ₂.1.idxOf (σ₁.1[k])]'hk_lt := (List.getElem_idxOf hk_lt).symm
        _ = σ₂.1[k] := by simp only [hidx_eq]
    · norm_num at h2
  · rintro rfl; exact pessimisticBordaDist_self σ₁

/-- On complete ballots induced by permutations `π₁, π₂ : Equiv.Perm (Fin (Fintype.card C))`,
`pessimisticBordaDist` equals `(π₁.footruleDist π₂ : ℝ) / 2`. -/
theorem pessimisticBordaDist_complete_eq_perm_footrule [Fintype C] [DecidableEq C] [Nonempty C]
    (e : C ≃ Fin (Fintype.card C)) (π₁ π₂ : Equiv.Perm (Fin (Fintype.card C))) :
    pessimisticBordaDist (ballotOfPerm e π₁) (ballotOfPerm e π₂) =
      (π₁.footruleDist π₂ : ℝ) / 2 := by
  dsimp only [Equiv.Perm.footruleDist]
  rw [pessimisticBordaDist_def, PaperLib.Equiv.Perm.footruleDist_def]
  congr 1
  have hidx : ∀ (π : Equiv.Perm (Fin (Fintype.card C))) (i : C),
      i ∈ (ballotOfPerm e π).1 ∧ (ballotOfPerm e π).1.idxOf i = (π (e i)).1 := by
    intro π i
    refine ⟨mem_of_isCompleteBallot (isCompleteBallot_ballotOfPerm e π) i, ?_⟩
    have hlt : (π (e i)).1 < (ballotOfPerm e π).1.length := by
      rw [ballotOfPerm_val, List.length_ofFn]; exact (π (e i)).isLt
    have hget : (ballotOfPerm e π).1[(π (e i)).1]'hlt = i := by
      simp [ballotOfPerm_val, List.getElem_ofFn]
    calc
      (ballotOfPerm e π).1.idxOf i
          = (ballotOfPerm e π).1.idxOf ((ballotOfPerm e π).1[(π (e i)).1]'hlt) := by rw [hget]
      _ = (π (e i)).1 := (ballotOfPerm e π).2.1.idxOf_getElem (π (e i)).1 hlt
  have hterm : ∀ i : C,
      |pessimisticBordaScore (Fintype.card C) (ballotOfPerm e π₁) i -
        pessimisticBordaScore (Fintype.card C) (ballotOfPerm e π₂) i| =
        (((π₁ (e i) : ℤ) - (π₂ (e i) : ℤ)).natAbs : ℝ) := fun i ↦ by
    obtain ⟨hm1, hi1⟩ := hidx π₁ i
    obtain ⟨hm2, hi2⟩ := hidx π₂ i
    rw [pessimisticBordaScore_of_mem hm1, pessimisticBordaScore_of_mem hm2, hi1, hi2]
    have hsub : ((Fintype.card C : ℝ) - ((π₁ (e i)).1 : ℝ)) -
        ((Fintype.card C : ℝ) - ((π₂ (e i)).1 : ℝ)) =
        ((π₂ (e i)).1 : ℝ) - ((π₁ (e i)).1 : ℝ) := by ring
    rw [hsub]
    rcases le_total (π₁ (e i)).1 (π₂ (e i)).1 with hle | hle
    · have habs : |((π₂ (e i)).1 : ℝ) - ((π₁ (e i)).1 : ℝ)| =
          (((π₂ (e i)).1 - (π₁ (e i)).1 : ℕ) : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)), Nat.cast_sub hle]
      have hnat : ((π₁ (e i) : ℤ) - (π₂ (e i) : ℤ)).natAbs = (π₂ (e i)).1 - (π₁ (e i)).1 := by
        omega
      rw [habs, hnat]
    · have habs : |((π₂ (e i)).1 : ℝ) - ((π₁ (e i)).1 : ℝ)| =
          (((π₁ (e i)).1 - (π₂ (e i)).1 : ℕ) : ℝ) := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle)), neg_sub, Nat.cast_sub hle]
      have hnat : ((π₁ (e i) : ℤ) - (π₂ (e i) : ℤ)).natAbs = (π₁ (e i)).1 - (π₂ (e i)).1 := by
        omega
      rw [habs, hnat]
  simp_rw [hterm]
  rw [Nat.cast_sum]
  exact Equiv.sum_comp e (fun r : Fin (Fintype.card C) ↦ (((π₁ r : ℤ) - (π₂ r : ℤ)).natAbs : ℝ))

/-- For any two complete ballots on `C`,
`pessimisticBordaDist σ₁ σ₂ ≤ footruleDiam (Fintype.card C)`. -/
theorem pessimisticBordaDist_le_diam_of_complete [Fintype C] [DecidableEq C]
    {σ₁ σ₂ : NonemptyBallot C} (h₁ : IsCompleteBallot σ₁) (h₂ : IsCompleteBallot σ₂) :
    pessimisticBordaDist σ₁ σ₂ ≤ footruleDiam (Fintype.card C) := by
  have hcard_pos : 0 < Fintype.card C := by
    rw [← (isCompleteBallot_iff σ₁).mp h₁]
    exact List.length_pos_iff.mpr σ₁.2.2
  have : Nonempty C := Fintype.card_pos_iff.mp hcard_pos
  let e := Fintype.equivFin C
  obtain ⟨π₁, rfl⟩ := exists_perm_eq_of_isCompleteBallot e h₁
  obtain ⟨π₂, rfl⟩ := exists_perm_eq_of_isCompleteBallot e h₂
  rw [pessimisticBordaDist_complete_eq_perm_footrule]
  exact perm_footruleDist_le_diam (Fintype.card C) π₁ π₂

/-- Wrapper around `NonemptyBallot C` carrying the pessimistic Borda / extended Spearman footrule
metric so no orphan instances are registered on `NonemptyBallot C`. -/
@[ext]
structure FootruleBallot (C : Type*) where
  /-- Underlying nonempty ballot. -/
  val : NonemptyBallot C
  deriving DecidableEq

instance instFintypeFootruleBallot [Fintype C] : Fintype (FootruleBallot C) :=
  Fintype.ofEquiv (NonemptyBallot C)
    { toFun := FootruleBallot.mk
      invFun := FootruleBallot.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

noncomputable instance instMetricSpaceFootruleBallot [Fintype C] [DecidableEq C] :
    MetricSpace (FootruleBallot C) where
  dist x y := pessimisticBordaDist x.val y.val
  dist_self x := pessimisticBordaDist_self x.val
  dist_comm x y := pessimisticBordaDist_comm x.val y.val
  dist_triangle x y z := pessimisticBordaDist_triangle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h :=
    FootruleBallot.ext ((pessimisticBordaDist_eq_zero_iff _ _).mp h)
  edist_dist x y := by
    rw [ENNReal.ofReal_eq_coe_nnreal (pessimisticBordaDist_nonneg _ _)]

@[simp]
lemma footruleBallot_dist_eq [Fintype C] [DecidableEq C] (x y : FootruleBallot C) :
    dist x y = pessimisticBordaDist x.val y.val := by
  unfold dist PseudoMetricSpace.toDist MetricSpace.toPseudoMetricSpace
    instMetricSpaceFootruleBallot
  rfl

noncomputable instance instMeasurableSpaceFootruleBallot [Fintype C] [DecidableEq C] :
    MeasurableSpace (FootruleBallot C) :=
  borel (FootruleBallot C)

instance instBorelSpaceFootruleBallot [Fintype C] [DecidableEq C] :
    BorelSpace (FootruleBallot C) :=
  ⟨rfl⟩

/-- The Borel probability measure on `FootruleBallot C` induced by a ballot distribution `ν`. -/
noncomputable def ballotDistMeasure [Fintype C] [DecidableEq C] (ν : BallotDist C) :
    Measure (FootruleBallot C) :=
  (ν.map FootruleBallot.mk).toMeasure

lemma ballotDistMeasure_def [Fintype C] [DecidableEq C] (ν : BallotDist C) :
    ballotDistMeasure ν = (ν.map FootruleBallot.mk).toMeasure := by
  unfold ballotDistMeasure; rfl

instance instIsProbabilityMeasureBallotDistMeasure [Fintype C] [DecidableEq C]
    (ν : BallotDist C) : IsProbabilityMeasure (ballotDistMeasure ν) := by
  rw [ballotDistMeasure_def]; infer_instance

lemma ballotDistMeasure_injective [Fintype C] [DecidableEq C] :
    Function.Injective (ballotDistMeasure (C := C)) := by
  intro ν₁ ν₂ h
  have hpmf : ν₁.map FootruleBallot.mk = ν₂.map FootruleBallot.mk := PMF.toMeasure_injective h
  ext σ
  have h1 := congrArg (fun p : PMF (FootruleBallot C) ↦ p ⟨σ⟩) hpmf
  simp only [PMF.map_apply, FootruleBallot.mk.injEq] at h1
  simpa using h1

/-- Normalized Wasserstein earth-mover distance `D(ν₁, ν₂) = W₁(ν₁, ν₂) / diam` on ballot
distributions over `C` (and `0` when `Fintype.card C ≤ 1`, where only one ballot exists). -/
noncomputable def normalizedWassersteinDist [Fintype C] [DecidableEq C]
    (ν₁ ν₂ : BallotDist C) : ℝ :=
  if 2 ≤ Fintype.card C then
    (TauCeti.wassersteinEDist 1 (ballotDistMeasure ν₁) (ballotDistMeasure ν₂)).toReal /
      footruleDiam (Fintype.card C)
  else 0

lemma normalizedWassersteinDist_def [Fintype C] [DecidableEq C] (ν₁ ν₂ : BallotDist C) :
    normalizedWassersteinDist ν₁ ν₂ =
      if 2 ≤ Fintype.card C then
        (TauCeti.wassersteinEDist 1 (ballotDistMeasure ν₁) (ballotDistMeasure ν₂)).toReal /
          footruleDiam (Fintype.card C)
      else 0 := by
  unfold normalizedWassersteinDist; rfl

private lemma measurable_edist_footruleBallot [Fintype C] [DecidableEq C] :
    Measurable fun z : FootruleBallot C × FootruleBallot C ↦ edist z.1 z.2 :=
  measurable_edist

/-- Finiteness of the unnormalized `W₁` Wasserstein distance between ballot distributions. -/
theorem wassersteinEDist_ballotDistMeasure_ne_top [Fintype C] [DecidableEq C]
    (ν₁ ν₂ : BallotDist C) :
    TauCeti.wassersteinEDist 1 (ballotDistMeasure ν₁) (ballotDistMeasure ν₂) ≠ ∞ := by
  have hne : Nonempty (NonemptyBallot C) := by
    obtain ⟨σ, _⟩ := ν₁.support_nonempty; exact ⟨σ⟩
  have : Nonempty (FootruleBallot C) := ⟨⟨Classical.arbitrary (NonemptyBallot C)⟩⟩
  have hμ₁ : TauCeti.HasFiniteMoment 1 (ballotDistMeasure ν₁) :=
    TauCeti.hasFiniteMoment_of_boundedSpace (ballotDistMeasure ν₁)
  have hμ₂ : TauCeti.HasFiniteMoment 1 (ballotDistMeasure ν₂) :=
    TauCeti.hasFiniteMoment_of_boundedSpace (ballotDistMeasure ν₂)
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist_footruleBallot hμ₁).mp hμ₂

theorem normalizedWassersteinDist_nonneg [Fintype C] [DecidableEq C] (ν₁ ν₂ : BallotDist C) :
    0 ≤ normalizedWassersteinDist ν₁ ν₂ := by
  rw [normalizedWassersteinDist_def]
  split_ifs
  · exact div_nonneg ENNReal.toReal_nonneg (footruleDiam_nonneg _)
  · exact le_rfl

@[simp]
theorem normalizedWassersteinDist_self [Fintype C] [DecidableEq C] (ν : BallotDist C) :
    normalizedWassersteinDist ν ν = 0 := by
  rw [normalizedWassersteinDist_def]
  split_ifs <;> simp [TauCeti.wassersteinEDist_self]

theorem normalizedWassersteinDist_comm [Fintype C] [DecidableEq C] (ν₁ ν₂ : BallotDist C) :
    normalizedWassersteinDist ν₁ ν₂ = normalizedWassersteinDist ν₂ ν₁ := by
  rw [normalizedWassersteinDist_def, normalizedWassersteinDist_def]
  split_ifs
  · rw [TauCeti.wassersteinEDist_comm measurable_edist_footruleBallot]
  · rfl

theorem normalizedWassersteinDist_triangle [Fintype C] [DecidableEq C]
    (ν₁ ν₂ ν₃ : BallotDist C) :
    normalizedWassersteinDist ν₁ ν₃ ≤
      normalizedWassersteinDist ν₁ ν₂ + normalizedWassersteinDist ν₂ ν₃ := by
  rw [normalizedWassersteinDist_def, normalizedWassersteinDist_def,
    normalizedWassersteinDist_def]
  split_ifs with hc
  · rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (footruleDiam_nonneg _)
    have htri := TauCeti.wassersteinEDist_triangle measurable_edist_footruleBallot le_rfl
      (ballotDistMeasure ν₁) (ballotDistMeasure ν₂) (ballotDistMeasure ν₃)
    have h12 := wassersteinEDist_ballotDistMeasure_ne_top ν₁ ν₂
    have h23 := wassersteinEDist_ballotDistMeasure_ne_top ν₂ ν₃
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h12, h23⟩) htri
    rwa [ENNReal.toReal_add h12 h23] at hto
  · norm_num

private lemma subsingleton_ballotDist_of_card_le_one [Fintype C]
    (hc : Fintype.card C ≤ 1) : Subsingleton (BallotDist C) := by
  have hsubB : Subsingleton (NonemptyBallot C) := ⟨fun σ₁ σ₂ ↦ by
    have hlen₁ : σ₁.1.length = 1 := by
      have hpos : 0 < σ₁.1.length := List.length_pos_iff.mpr σ₁.2.2
      have hle : σ₁.1.length ≤ Fintype.card C := σ₁.2.1.length_le_card
      omega
    have hlen₂ : σ₂.1.length = 1 := by
      have hpos : 0 < σ₂.1.length := List.length_pos_iff.mpr σ₂.2.2
      have hle : σ₂.1.length ≤ Fintype.card C := σ₂.2.1.length_le_card
      omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen₁
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen₂
    have : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hc
    exact Subtype.ext (by rw [ha, hb, Subsingleton.elim a b])⟩
  refine ⟨fun ν₁ ν₂ ↦ PMF.ext fun σ ↦ ?_⟩
  have h1 := ν₁.tsum_coe
  have h2 := ν₂.tsum_coe
  rw [tsum_eq_single σ (fun τ hne ↦ absurd (hsubB.elim τ σ) hne)] at h1 h2
  exact h1.trans h2.symm

theorem normalizedWassersteinDist_eq_zero_iff [Fintype C] [DecidableEq C]
    (ν₁ ν₂ : BallotDist C) :
    normalizedWassersteinDist ν₁ ν₂ = 0 ↔ ν₁ = ν₂ := by
  rw [normalizedWassersteinDist_def]
  split_ifs with hc
  · have hdiam : 0 < footruleDiam (Fintype.card C) := footruleDiam_pos hc
    rw [div_eq_zero_iff, or_iff_left hdiam.ne',
      ENNReal.toReal_eq_zero_iff, or_iff_left (wassersteinEDist_ballotDistMeasure_ne_top ν₁ ν₂),
      TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top]
    exact ballotDistMeasure_injective.eq_iff
  · have hc1 : Fintype.card C ≤ 1 := by omega
    have := subsingleton_ballotDist_of_card_le_one hc1
    simp [Subsingleton.elim ν₁ ν₂]

private lemma ae_isCompleteBallot_of_support [Fintype C] [DecidableEq C] {ν : BallotDist C}
    (hsupp : ∀ σ : NonemptyBallot C, 0 < ν σ → IsCompleteBallot σ) :
    ∀ᵐ x ∂ballotDistMeasure ν, IsCompleteBallot x.val := by
  rw [ae_iff]
  have hs : {x : FootruleBallot C | ¬IsCompleteBallot x.val} =
      ((Finset.univ.filter fun x : FootruleBallot C ↦ ¬IsCompleteBallot x.val :
        Finset (FootruleBallot C)) : Set (FootruleBallot C)) := by
    ext x; simp
  rw [hs, ballotDistMeasure_def, PMF.toMeasure_apply_finset]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hnot : ¬IsCompleteBallot x.val := (Finset.mem_filter.mp hx).2
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  split_ifs with heq
  · subst heq
    by_contra hne
    exact hnot (hsupp σ (pos_iff_ne_zero.mpr hne))
  · rfl

/-- Whenever `ν₁` and `ν₂` are supported on complete ballots,
`normalizedWassersteinDist ν₁ ν₂ ≤ 1`. -/
theorem normalizedWassersteinDist_le_one_of_complete [Fintype C] [DecidableEq C]
    {ν₁ ν₂ : BallotDist C}
    (h₁ : ∀ σ : NonemptyBallot C, 0 < ν₁ σ → IsCompleteBallot σ)
    (h₂ : ∀ σ : NonemptyBallot C, 0 < ν₂ σ → IsCompleteBallot σ) :
    normalizedWassersteinDist ν₁ ν₂ ≤ 1 := by
  rw [normalizedWassersteinDist_def]
  split_ifs with hc
  · have hdiam : 0 < footruleDiam (Fintype.card C) := footruleDiam_pos hc
    refine (div_le_one hdiam).mpr ?_
    let μ₁ := ballotDistMeasure ν₁
    let μ₂ := ballotDistMeasure ν₂
    let π := μ₁.prod μ₂
    have hπ : TauCeti.IsCoupling π μ₁ μ₂ := TauCeti.isCoupling_prod μ₁ μ₂
    have hle := TauCeti.wassersteinEDist_le hπ 1
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist_footruleBallot.aestronglyMeasurable] at hle
    have hae_prod : ∀ᵐ z ∂π,
        ‖edist z.1 z.2‖ₑ ≤ ENNReal.ofReal (footruleDiam (Fintype.card C)) := by
      have hae1' : ∀ᵐ z ∂π, IsCompleteBallot z.1.val :=
        hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_isCompleteBallot_of_support h₁)
      have hae2' : ∀ᵐ z ∂π, IsCompleteBallot z.2.val :=
        hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_isCompleteBallot_of_support h₂)
      filter_upwards [hae1', hae2'] with z hz1 hz2
      simp only [eNorm_eq_self, edist_dist, footruleBallot_dist_eq]
      exact ENNReal.ofReal_le_ofReal (pessimisticBordaDist_le_diam_of_complete hz1 hz2)
    have hint : ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂π ≤ ENNReal.ofReal (footruleDiam (Fintype.card C)) := by
      calc
        ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂π
            ≤ ∫⁻ _, ENNReal.ofReal (footruleDiam (Fintype.card C)) ∂π :=
              lintegral_mono_ae hae_prod
        _ = ENNReal.ofReal (footruleDiam (Fintype.card C)) * π Set.univ := lintegral_const _
        _ = ENNReal.ofReal (footruleDiam (Fintype.card C)) := by
              have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
              simp
    exact ENNReal.toReal_le_of_le_ofReal hdiam.le (hle.trans hint)
  · norm_num

end FootruleAndWasserstein

section CoverageNoveltySpectrum

variable {C : Type*}

/-- Expected held-out coverage of distribution `ν` relative to test profile `P_test` at sample
size `N` (`L601`): average over `σ ∈ P_test` of `1 - (1 - ν(σ))^N`. -/
noncomputable def expectedCoverage (ν : BallotDist C) (P_test : Profile C) (N : ℕ) : ℝ :=
  ((P_test.map (fun σ ↦ 1 - (1 - (ν σ).toReal) ^ N)).sum) / (Multiset.card P_test : ℝ)

lemma expectedCoverage_def (ν : BallotDist C) (P_test : Profile C) (N : ℕ) :
    expectedCoverage ν P_test N =
      ((P_test.map (fun σ ↦ 1 - (1 - (ν σ).toReal) ^ N)).sum) /
        (Multiset.card P_test : ℝ) := by
  unfold expectedCoverage; rfl

private lemma pmf_toReal_le_one {α : Type*} (ν : PMF α) (a : α) : (ν a).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (ν.coe_le_one a)

private lemma multiset_map_sum_le {α : Type*} (P : Multiset α) (f g : α → ℝ)
    (h : ∀ x ∈ P, f x ≤ g x) : (P.map f).sum ≤ (P.map g).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | @cons a Q ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self a Q))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

theorem expectedCoverage_nonneg (ν : BallotDist C) (P_test : Profile C) (N : ℕ) :
    0 ≤ expectedCoverage ν P_test N := by
  rw [expectedCoverage_def]
  refine div_nonneg (Multiset.sum_nonneg fun x hx ↦ ?_) (Nat.cast_nonneg _)
  obtain ⟨σ, _, rfl⟩ := Multiset.mem_map.mp hx
  have h0 : 0 ≤ (ν σ).toReal := ENNReal.toReal_nonneg
  have h1 : (ν σ).toReal ≤ 1 := pmf_toReal_le_one ν σ
  have hpow : (1 - (ν σ).toReal) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

theorem expectedCoverage_le_one (ν : BallotDist C) (P_test : Profile C) (N : ℕ) :
    expectedCoverage ν P_test N ≤ 1 := by
  rw [expectedCoverage_def]
  by_cases hP : P_test = 0
  · simp [hP]
  · have hpos : (0 : ℝ) < Multiset.card P_test := Nat.cast_pos.mpr (Multiset.card_pos.mpr hP)
    refine (div_le_one hpos).mpr ?_
    calc
      (P_test.map (fun σ ↦ 1 - (1 - (ν σ).toReal) ^ N)).sum
          ≤ (P_test.map (fun _ ↦ (1 : ℝ))).sum := multiset_map_sum_le P_test _ _ fun σ _ ↦ by
            have h0 : 0 ≤ (ν σ).toReal := ENNReal.toReal_nonneg
            have h1 : (ν σ).toReal ≤ 1 := pmf_toReal_le_one ν σ
            have hpow : 0 ≤ (1 - (ν σ).toReal) ^ N := pow_nonneg (by linarith) N
            linarith
      _ = (Multiset.card P_test : ℝ) := by simp

/-- Empirical coverage of a generated sample `P_gen` relative to held-out profile `P_test`: the
share of ballots in `P_test` whose ballot type occurs in `P_gen`. -/
noncomputable def empiricalCoverage [DecidableEq C] (P_gen P_test : Profile C) : ℝ :=
  ((P_test.map (fun σ ↦ if σ ∈ P_gen then (1 : ℝ) else 0)).sum) / (Multiset.card P_test : ℝ)

lemma empiricalCoverage_def [DecidableEq C] (P_gen P_test : Profile C) :
    empiricalCoverage P_gen P_test =
      ((P_test.map (fun σ ↦ if σ ∈ P_gen then (1 : ℝ) else 0)).sum) /
        (Multiset.card P_test : ℝ) := by
  unfold empiricalCoverage; rfl

/-- Any nonempty held-out profile `P_test` has empirical coverage `1` against itself (`L602`). -/
theorem heldOut_empirical_coverage [DecidableEq C] {P_test : Profile C} (hP : P_test ≠ 0) :
    empiricalCoverage P_test P_test = 1 := by
  rw [empiricalCoverage_def]
  have hcongr : P_test.map (fun σ ↦ if σ ∈ P_test then (1 : ℝ) else 0) =
      P_test.map (fun _ ↦ (1 : ℝ)) :=
    Multiset.map_congr rfl fun σ hσ ↦ by simp [hσ]
  rw [hcongr]
  simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hP).ne')

/-- Expected novelty of distribution `ν` relative to training profile `P_train` (`L601`): the
expected share of generated ballots whose type is absent from `P_train`. -/
def expectedNovelty [Fintype C] [DecidableEq C] (ν : BallotDist C) (P_train : Profile C) : ℝ :=
  ∑ σ : NonemptyBallot C, if σ ∉ P_train then (ν σ).toReal else 0

lemma expectedNovelty_def [Fintype C] [DecidableEq C] (ν : BallotDist C) (P_train : Profile C) :
    expectedNovelty ν P_train =
      ∑ σ : NonemptyBallot C, if σ ∉ P_train then (ν σ).toReal else 0 := by
  unfold expectedNovelty; rfl

theorem expectedNovelty_nonneg [Fintype C] [DecidableEq C] (ν : BallotDist C)
    (P_train : Profile C) :
    0 ≤ expectedNovelty ν P_train := by
  rw [expectedNovelty_def]
  refine Finset.sum_nonneg fun σ _ ↦ ?_
  by_cases hmem : σ ∈ P_train
  · simp [hmem]
  · simp [hmem, ENNReal.toReal_nonneg]

theorem expectedNovelty_le_one [Fintype C] [DecidableEq C] (ν : BallotDist C)
    (P_train : Profile C) :
    expectedNovelty ν P_train ≤ 1 := by
  rw [expectedNovelty_def, ← sum_pmf_toReal_eq_one ν]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  by_cases hmem : σ ∈ P_train
  · simp [hmem, ENNReal.toReal_nonneg]
  · simp [hmem]

/-- Resampling from the training profile (`empiricalDist P_train hP`, the bootstrap benchmark)
produces zero novelty (`L604`). -/
theorem bootstrap_novelty_zero [Fintype C] [DecidableEq C] (P_train : Profile C)
    (hP : P_train ≠ 0) :
    expectedNovelty (empiricalDist P_train hP) P_train = 0 := by
  rw [expectedNovelty_def]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases hmem : σ ∈ P_train
  · simp [hmem]
  · simp only [hmem, not_false_eq_true, ↓reduceIte]
    rw [empiricalDist_toReal, Multiset.count_eq_zero.mpr hmem, Nat.cast_zero, zero_div]

/-- Expected number of ballot types occurring exactly `k` times in `N` i.i.d. draws from `ν`
(Table `tab:spectrum-pentland`). -/
def expectedFreqSpectrum [Fintype C] (ν : BallotDist C) (N k : ℕ) : ℝ :=
  ∑ σ : NonemptyBallot C, (Nat.choose N k : ℝ) * (ν σ).toReal ^ k * (1 - (ν σ).toReal) ^ (N - k)

lemma expectedFreqSpectrum_def [Fintype C] (ν : BallotDist C) (N k : ℕ) :
    expectedFreqSpectrum ν N k =
      ∑ σ : NonemptyBallot C,
        (Nat.choose N k : ℝ) * (ν σ).toReal ^ k * (1 - (ν σ).toReal) ^ (N - k) := by
  unfold expectedFreqSpectrum; rfl

theorem expectedFreqSpectrum_nonneg [Fintype C] (ν : BallotDist C) (N k : ℕ) :
    0 ≤ expectedFreqSpectrum ν N k := by
  rw [expectedFreqSpectrum_def]
  refine Finset.sum_nonneg fun σ _ ↦ ?_
  have h0 : 0 ≤ (ν σ).toReal := ENNReal.toReal_nonneg
  have h1 : (ν σ).toReal ≤ 1 := pmf_toReal_le_one ν σ
  positivity

/-- Expected number of ballot types occurring at least `k` times in `N` i.i.d. draws from `ν`
(e.g. `k ≥ 6` in Table `tab:spectrum-pentland`). -/
def expectedFreqSpectrumGe [Fintype C] (ν : BallotDist C) (N k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc k N, expectedFreqSpectrum ν N j

lemma expectedFreqSpectrumGe_def [Fintype C] (ν : BallotDist C) (N k : ℕ) :
    expectedFreqSpectrumGe ν N k = ∑ j ∈ Finset.Icc k N, expectedFreqSpectrum ν N j := by
  unfold expectedFreqSpectrumGe; rfl

/-- Expected number of distinct ballot types observed in `N` i.i.d. draws from `ν` (the `types`
column of Table `tab:spectrum-pentland`). -/
def expectedDistinctTypes [Fintype C] (ν : BallotDist C) (N : ℕ) : ℝ :=
  ∑ σ : NonemptyBallot C, (1 - (1 - (ν σ).toReal) ^ N)

lemma expectedDistinctTypes_def [Fintype C] (ν : BallotDist C) (N : ℕ) :
    expectedDistinctTypes ν N = ∑ σ : NonemptyBallot C, (1 - (1 - (ν σ).toReal) ^ N) := by
  unfold expectedDistinctTypes; rfl

private lemma sum_binom_real (p : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) = 1 := by
  calc
    ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)
        = ∑ k ∈ Finset.range (N + 1), p ^ k * (1 - p) ^ (N - k) * (Nat.choose N k : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (p + (1 - p)) ^ N := (add_pow p (1 - p) N).symm
    _ = 1 := by simp

/-- Summing `expectedFreqSpectrum ν N k` over `k = 0, …, N` equals the total number of nonempty
ballot types `Fintype.card (NonemptyBallot C)`. -/
theorem sum_expectedFreqSpectrum_eq_card [Fintype C] (ν : BallotDist C) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), expectedFreqSpectrum ν N k =
      (Fintype.card (NonemptyBallot C) : ℝ) := by
  simp_rw [expectedFreqSpectrum_def]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : NonemptyBallot C,
      (∑ k ∈ Finset.range (N + 1),
        (Nat.choose N k : ℝ) * (ν σ).toReal ^ k * (1 - (ν σ).toReal) ^ (N - k)) = 1 :=
    fun σ ↦ sum_binom_real (ν σ).toReal N
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Summing `expectedFreqSpectrum ν N k` over `k = 1, …, N` equals `expectedDistinctTypes ν N`. -/
theorem sum_pos_expectedFreqSpectrum_eq_distinct [Fintype C] (ν : BallotDist C) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, expectedFreqSpectrum ν N k = expectedDistinctTypes ν N := by
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
  have htot := sum_expectedFreqSpectrum_eq_card ν N
  rw [hrange, Finset.sum_insert hnot0] at htot
  have h0 : expectedFreqSpectrum ν N 0 = ∑ σ : NonemptyBallot C, (1 - (ν σ).toReal) ^ N := by
    simp [expectedFreqSpectrum_def]
  rw [expectedDistinctTypes_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← h0]
  linarith

/-- The expected total count across all ballot types in `N` draws equals `N`:
`∑_{k=0}^N k · expectedFreqSpectrum ν N k = N`. -/
theorem sum_mul_expectedFreqSpectrum_eq_N [Fintype C] (ν : BallotDist C) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) * expectedFreqSpectrum ν N k = (N : ℝ) := by
  simp_rw [expectedFreqSpectrum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  cases N with
  | zero => simp
  | succ M =>
    have hinner : ∀ σ : NonemptyBallot C,
        (∑ k ∈ Finset.range (M + 2),
          (k : ℝ) * ((Nat.choose (M + 1) k : ℝ) * (ν σ).toReal ^ k *
            (1 - (ν σ).toReal) ^ (M + 1 - k))) =
          ((M + 1 : ℕ) : ℝ) * (ν σ).toReal := fun σ ↦ by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ j ∈ Finset.range (M + 1),
          ((j + 1 : ℕ) : ℝ) * ((Nat.choose (M + 1) (j + 1) : ℝ) * (ν σ).toReal ^ (j + 1) *
            (1 - (ν σ).toReal) ^ (M + 1 - (j + 1))) =
            ((M + 1 : ℕ) : ℝ) * (ν σ).toReal *
              ((Nat.choose M j : ℝ) * (ν σ).toReal ^ j * (1 - (ν σ).toReal) ^ (M - j)) := by
        intro j _
        have hch : (M + 1) * Nat.choose M j = Nat.choose (M + 1) (j + 1) * (j + 1) :=
          Nat.add_one_mul_choose_eq M j
        have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose (M + 1) (j + 1) : ℝ) =
            ((M + 1 : ℕ) : ℝ) * (Nat.choose M j : ℝ) := by
          exact_mod_cast (Nat.mul_comm _ _).trans hch.symm
        calc
          ((j + 1 : ℕ) : ℝ) * ((Nat.choose (M + 1) (j + 1) : ℝ) * (ν σ).toReal ^ (j + 1) *
              (1 - (ν σ).toReal) ^ (M + 1 - (j + 1)))
              = (((j + 1 : ℕ) : ℝ) * (Nat.choose (M + 1) (j + 1) : ℝ)) *
                  ((ν σ).toReal * (ν σ).toReal ^ j) * (1 - (ν σ).toReal) ^ (M - j) := by
                rw [pow_succ', Nat.succ_sub_succ]; ring
          _ = ((M + 1 : ℕ) : ℝ) * (ν σ).toReal *
                ((Nat.choose M j : ℝ) * (ν σ).toReal ^ j * (1 - (ν σ).toReal) ^ (M - j)) := by
                rw [hchR]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binom_real, mul_one]
    simp_rw [hinner, ← Finset.mul_sum, sum_pmf_toReal_eq_one, mul_one]

end CoverageNoveltySpectrum

section PositionwiseDistance

variable {C : Type*}

/-- Probability that candidate `j` occupies rank `r` under a uniformly random completion of
ballot `σ` (`Appendix C`, `L942`). -/
noncomputable def ballotPositionProb [Fintype C] [DecidableEq C] (σ : NonemptyBallot C)
    (r : Fin (Fintype.card C)) (j : C) : ℝ :=
  if j ∈ σ.1 then
    if σ.1.idxOf j = r.1 then 1 else 0
  else
    if σ.1.length ≤ r.1 then 1 / ((Fintype.card C - σ.1.length : ℕ) : ℝ) else 0

lemma ballotPositionProb_def [Fintype C] [DecidableEq C] (σ : NonemptyBallot C)
    (r : Fin (Fintype.card C)) (j : C) :
    ballotPositionProb σ r j =
      if j ∈ σ.1 then
        if σ.1.idxOf j = r.1 then 1 else 0
      else
        if σ.1.length ≤ r.1 then 1 / ((Fintype.card C - σ.1.length : ℕ) : ℝ) else 0 := by
  unfold ballotPositionProb; rfl

lemma ballotPositionProb_of_mem [Fintype C] [DecidableEq C] {σ : NonemptyBallot C}
    (r : Fin (Fintype.card C)) {j : C} (hj : j ∈ σ.1) :
    ballotPositionProb σ r j = if σ.1.idxOf j = r.1 then 1 else 0 := by
  simp [ballotPositionProb_def, hj]

lemma ballotPositionProb_of_notMem [Fintype C] [DecidableEq C] {σ : NonemptyBallot C}
    (r : Fin (Fintype.card C)) {j : C} (hj : j ∉ σ.1) :
    ballotPositionProb σ r j =
      if σ.1.length ≤ r.1 then 1 / ((Fintype.card C - σ.1.length : ℕ) : ℝ) else 0 := by
  simp [ballotPositionProb_def, hj]

private lemma length_lt_card_of_notMem [Fintype C] {σ : NonemptyBallot C} {j : C}
    (hj : j ∉ σ.1) : σ.1.length < Fintype.card C := by
  classical
  have hsub : σ.1.toFinset ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨j, Finset.mem_univ j, by simp [hj]⟩
  have hlt := Finset.card_lt_card hsub
  rwa [List.toFinset_card_of_nodup σ.2.1, Finset.card_univ] at hlt

lemma ballotPositionProb_nonneg [Fintype C] [DecidableEq C] (σ : NonemptyBallot C)
    (r : Fin (Fintype.card C)) (j : C) :
    0 ≤ ballotPositionProb σ r j := by
  rw [ballotPositionProb_def]; split_ifs <;> positivity

lemma ballotPositionProb_le_one [Fintype C] [DecidableEq C] (σ : NonemptyBallot C)
    (r : Fin (Fintype.card C)) (j : C) :
    ballotPositionProb σ r j ≤ 1 := by
  rw [ballotPositionProb_def]
  split_ifs with hmem _ hle
  · norm_num
  · norm_num
  · have hlt := length_lt_card_of_notMem hmem
    have hge : (1 : ℝ) ≤ ((Fintype.card C - σ.1.length : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Fintype.card C - σ.1.length)
    exact div_le_one_of_le₀ hge (by positivity)
  · norm_num

lemma sum_ballotPositionProb_col [Fintype C] [DecidableEq C] (σ : NonemptyBallot C) (j : C) :
    ∑ r : Fin (Fintype.card C), ballotPositionProb σ r j = 1 := by
  by_cases hj : j ∈ σ.1
  · simp_rw [ballotPositionProb_of_mem _ hj]
    have hlt : σ.1.idxOf j < Fintype.card C :=
      lt_of_lt_of_le (List.idxOf_lt_length_of_mem hj) σ.2.1.length_le_card
    let r₀ : Fin (Fintype.card C) := ⟨σ.1.idxOf j, hlt⟩
    rw [Finset.sum_eq_single r₀]
    · simp [r₀]
    · intro r _ hne
      have hv : σ.1.idxOf j ≠ r.1 := fun h ↦ hne (Fin.ext h.symm)
      simp [hv]
    · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
  · simp_rw [ballotPositionProb_of_notMem _ hj]
    have hlt : σ.1.length < Fintype.card C := length_lt_card_of_notMem hj
    have hfilter : (Finset.univ.filter fun r : Fin (Fintype.card C) ↦ σ.1.length ≤ r.1).card =
        Fintype.card C - σ.1.length := by
      let eqv : Fin (Fintype.card C - σ.1.length) →
          {r : Fin (Fintype.card C) // σ.1.length ≤ r.1} :=
        fun k ↦ ⟨⟨σ.1.length + k.1, by omega⟩, by simp⟩
      have heqv : Function.Bijective eqv := by
        refine ⟨fun k₁ k₂ h ↦ Fin.ext (by
          have hv := congrArg (fun x ↦ x.1.1) h; dsimp [eqv] at hv; omega), fun r ↦ ?_⟩
        refine ⟨⟨r.1.1 - σ.1.length, by have hr := r.1.isLt; have hle := r.2; omega⟩, ?_⟩
        ext; dsimp [eqv]; have hle := r.2; omega
      rw [← Fintype.card_subtype]
      exact (Fintype.card_of_bijective heqv).symm.trans (Fintype.card_fin _)
    rw [← Finset.sum_filter, Finset.sum_const, hfilter, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

lemma sum_ballotPositionProb_row [Fintype C] [DecidableEq C] (σ : NonemptyBallot C)
    (r : Fin (Fintype.card C)) :
    ∑ j : C, ballotPositionProb σ r j = 1 := by
  by_cases hr : r.1 < σ.1.length
  · let j₀ : C := σ.1[r.1]'hr
    have hj₀_mem : j₀ ∈ σ.1 := List.getElem_mem hr
    have hj₀_idx : σ.1.idxOf j₀ = r.1 := σ.2.1.idxOf_getElem r.1 hr
    rw [Finset.sum_eq_single j₀]
    · simp [ballotPositionProb_of_mem r hj₀_mem, hj₀_idx]
    · intro j _ hne
      by_cases hj : j ∈ σ.1
      · rw [ballotPositionProb_of_mem r hj]
        have hidx_ne : σ.1.idxOf j ≠ r.1 := fun h ↦ by
          have hk : σ.1.idxOf j < σ.1.length := List.idxOf_lt_length_of_mem hj
          have hget : j = j₀ := by
            calc
              j = σ.1[σ.1.idxOf j]'hk := (List.getElem_idxOf hk).symm
              _ = σ.1[r.1]'hr := by simp only [h]
          exact hne hget
        simp [hidx_ne]
      · rw [ballotPositionProb_of_notMem r hj]
        have hnle : ¬(σ.1.length ≤ r.1) := by omega
        simp [hnle]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  · have hge : σ.1.length ≤ r.1 := by omega
    have hterm : ∀ j : C, ballotPositionProb σ r j =
        if j ∉ σ.1 then 1 / ((Fintype.card C - σ.1.length : ℕ) : ℝ) else 0 := fun j ↦ by
      by_cases hj : j ∈ σ.1
      · have hlt : σ.1.idxOf j < σ.1.length := List.idxOf_lt_length_of_mem hj
        have hne : σ.1.idxOf j ≠ r.1 := by omega
        simp [ballotPositionProb_of_mem r hj, hj, hne]
      · simp [ballotPositionProb_of_notMem r hj, hj, hge]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, one_div]
    have hfilt : (Finset.univ.filter fun j : C ↦ j ∉ σ.1) = Finset.univ \ σ.1.toFinset := by
      ext j; simp
    have hcard : (Finset.univ \ σ.1.toFinset).card = Fintype.card C - σ.1.length := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        List.toFinset_card_of_nodup σ.2.1]
    rw [hfilt, hcard]
    have hrlt := r.isLt
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- The `m × m` positionwise frequency matrix of a ballot distribution `ν` (`Appendix C`, `L942`):
entry `(r, j)` is the probability that candidate `j` is ranked in position `r` by a random
completion of a ballot drawn from `ν`. -/
noncomputable def positionwiseMatrix [Fintype C] [DecidableEq C] (ν : BallotDist C) :
    Matrix (Fin (Fintype.card C)) C ℝ :=
  Matrix.of fun r j ↦ ∑ σ : NonemptyBallot C, (ν σ).toReal * ballotPositionProb σ r j

@[simp]
lemma positionwiseMatrix_apply [Fintype C] [DecidableEq C] (ν : BallotDist C)
    (r : Fin (Fintype.card C)) (j : C) :
    positionwiseMatrix ν r j =
      ∑ σ : NonemptyBallot C, (ν σ).toReal * ballotPositionProb σ r j := by
  unfold positionwiseMatrix; rfl

theorem positionwiseMatrix_nonneg [Fintype C] [DecidableEq C] (ν : BallotDist C)
    (r : Fin (Fintype.card C)) (j : C) :
    0 ≤ positionwiseMatrix ν r j := by
  rw [positionwiseMatrix_apply]
  exact Finset.sum_nonneg fun σ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (ballotPositionProb_nonneg σ r j)

theorem positionwiseMatrix_le_one [Fintype C] [DecidableEq C] (ν : BallotDist C)
    (r : Fin (Fintype.card C)) (j : C) :
    positionwiseMatrix ν r j ≤ 1 := by
  rw [positionwiseMatrix_apply, ← sum_pmf_toReal_eq_one ν]
  exact Finset.sum_le_sum fun σ _ ↦
    mul_le_of_le_one_right ENNReal.toReal_nonneg (ballotPositionProb_le_one σ r j)

/-- Every column of `positionwiseMatrix ν` sums to `1` (column-stochastic). -/
theorem sum_positionwiseMatrix_col [Fintype C] [DecidableEq C] (ν : BallotDist C) (j : C) :
    ∑ r : Fin (Fintype.card C), positionwiseMatrix ν r j = 1 := by
  simp_rw [positionwiseMatrix_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_ballotPositionProb_col, mul_one, sum_pmf_toReal_eq_one]

/-- Every row of `positionwiseMatrix ν` sums to `1` (row-stochastic; hence doubly stochastic). -/
theorem sum_positionwiseMatrix_row [Fintype C] [DecidableEq C] (ν : BallotDist C)
    (r : Fin (Fintype.card C)) :
    ∑ j : C, positionwiseMatrix ν r j = 1 := by
  simp_rw [positionwiseMatrix_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_ballotPositionProb_row, mul_one, sum_pmf_toReal_eq_one]

/-- Wrapper around `Fin m` carrying the linear position metric `|r₁ - r₂|` so no orphan
`MetricSpace` instance is registered on `Fin m`. -/
@[ext]
structure RankSlot (m : ℕ) where
  /-- Rank slot index. -/
  val : Fin m
  deriving DecidableEq

instance instFintypeRankSlot (m : ℕ) : Fintype (RankSlot m) :=
  Fintype.ofEquiv (Fin m)
    { toFun := RankSlot.mk
      invFun := RankSlot.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

noncomputable instance instMetricSpaceRankSlot (m : ℕ) : MetricSpace (RankSlot m) where
  dist x y := |(x.val.1 : ℝ) - (y.val.1 : ℝ)|
  dist_self x := by simp
  dist_comm x y := abs_sub_comm _ _
  dist_triangle x y z := abs_sub_le _ _ _
  eq_of_dist_eq_zero {x y} h := by
    have hsub : (x.val.1 : ℝ) = (y.val.1 : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp h)
    exact RankSlot.ext (Fin.ext (Nat.cast_injective hsub))
  edist_dist x y := by rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]

noncomputable instance instMeasurableSpaceRankSlot (m : ℕ) : MeasurableSpace (RankSlot m) :=
  borel (RankSlot m)

instance instBorelSpaceRankSlot (m : ℕ) : BorelSpace (RankSlot m) :=
  ⟨rfl⟩

/-- The finite column measure on `RankSlot m` associated to column `j` of a matrix `M`. -/
noncomputable def colMeasure {m : ℕ} (M : Matrix (Fin m) C ℝ) (j : C) :
    Measure (RankSlot m) :=
  Measure.sum fun r : RankSlot m ↦ ENNReal.ofReal (M r.val j) • Measure.dirac r

lemma colMeasure_def {m : ℕ} (M : Matrix (Fin m) C ℝ) (j : C) :
    colMeasure M j =
      Measure.sum fun r : RankSlot m ↦ ENNReal.ofReal (M r.val j) • Measure.dirac r := by
  unfold colMeasure; rfl

instance instIsFiniteMeasureColMeasure {m : ℕ} (M : Matrix (Fin m) C ℝ) (j : C) :
    IsFiniteMeasure (colMeasure M j) := by
  refine ⟨?_⟩
  rw [colMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.sum_lt_top.mpr fun r _ ↦ ENNReal.ofReal_lt_top

private lemma colMeasure_apply_singleton {m : ℕ} (M : Matrix (Fin m) C ℝ) (j : C)
    (r₀ : RankSlot m) :
    colMeasure M j {r₀} = ENNReal.ofReal (M r₀.val j) := by
  rw [colMeasure_def, Measure.sum_apply _ (measurableSet_singleton r₀), tsum_fintype]
  simp only [smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r₀]
  · simp
  · intro r _ hne
    simp [Measure.dirac_apply' _ (measurableSet_singleton r₀), hne.symm]
  · intro hmem
    exact absurd (Finset.mem_univ r₀) hmem

/-- Positionwise distance `d_pos(ν₁, ν₂)` (`Appendix C`, `L942–943`): sum over candidates `j` of
the `W₁` Wasserstein distance between the `j`-th columns of `positionwiseMatrix ν₁` and
`positionwiseMatrix ν₂` on `RankSlot (Fintype.card C)`. -/
noncomputable def positionwiseDist [Fintype C] [DecidableEq C] (ν₁ ν₂ : BallotDist C) : ℝ :=
  ∑ j : C,
    (TauCeti.wassersteinEDist 1
      (colMeasure (positionwiseMatrix ν₁) j)
      (colMeasure (positionwiseMatrix ν₂) j)).toReal

lemma positionwiseDist_def [Fintype C] [DecidableEq C] (ν₁ ν₂ : BallotDist C) :
    positionwiseDist ν₁ ν₂ =
      ∑ j : C,
        (TauCeti.wassersteinEDist 1
          (colMeasure (positionwiseMatrix ν₁) j)
          (colMeasure (positionwiseMatrix ν₂) j)).toReal := by
  unfold positionwiseDist; rfl

private lemma measurable_edist_rankSlot (m : ℕ) :
    Measurable fun z : RankSlot m × RankSlot m ↦ edist z.1 z.2 :=
  measurable_edist

private lemma colMeasure_positionwiseMatrix_univ [Fintype C] [DecidableEq C]
    (ν : BallotDist C) (j : C) :
    (colMeasure (positionwiseMatrix ν) j) Set.univ = 1 := by
  rw [colMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun (r : RankSlot (Fintype.card C)) _ ↦
    positionwiseMatrix_nonneg ν r.val j]
  let heqv : RankSlot (Fintype.card C) ≃ Fin (Fintype.card C) :=
    ⟨RankSlot.val, RankSlot.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum : ∑ r : RankSlot (Fintype.card C), positionwiseMatrix ν r.val j = 1 :=
    (Equiv.sum_comp heqv (fun r ↦ positionwiseMatrix ν r j)).trans
      (sum_positionwiseMatrix_col ν j)
  rw [hsum, ENNReal.ofReal_one]

/-- Every column-wise `W₁` Wasserstein distance between `positionwiseMatrix ν₁` and
`positionwiseMatrix ν₂` is finite. -/
theorem wassersteinEDist_colMeasure_ne_top [Fintype C] [DecidableEq C]
    (ν₁ ν₂ : BallotDist C) (j : C) :
    TauCeti.wassersteinEDist 1
      (colMeasure (positionwiseMatrix ν₁) j)
      (colMeasure (positionwiseMatrix ν₂) j) ≠ ∞ := by
  let μ₁ := colMeasure (positionwiseMatrix ν₁) j
  let μ₂ := colMeasure (positionwiseMatrix ν₂) j
  have : IsProbabilityMeasure μ₁ := ⟨colMeasure_positionwiseMatrix_univ ν₁ j⟩
  have : IsProbabilityMeasure μ₂ := ⟨colMeasure_positionwiseMatrix_univ ν₂ j⟩
  have hpos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨j⟩
  have : Nonempty (RankSlot (Fintype.card C)) := ⟨⟨⟨0, hpos⟩⟩⟩
  have hμ₁ : TauCeti.HasFiniteMoment 1 μ₁ := TauCeti.hasFiniteMoment_of_boundedSpace μ₁
  have hμ₂ : TauCeti.HasFiniteMoment 1 μ₂ := TauCeti.hasFiniteMoment_of_boundedSpace μ₂
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    (measurable_edist_rankSlot (Fintype.card C)) hμ₁).mp hμ₂

theorem positionwiseDist_nonneg [Fintype C] [DecidableEq C] (ν₁ ν₂ : BallotDist C) :
    0 ≤ positionwiseDist ν₁ ν₂ := by
  rw [positionwiseDist_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

@[simp]
theorem positionwiseDist_self [Fintype C] [DecidableEq C] (ν : BallotDist C) :
    positionwiseDist ν ν = 0 := by
  simp [positionwiseDist_def, TauCeti.wassersteinEDist_self]

theorem positionwiseDist_comm [Fintype C] [DecidableEq C] (ν₁ ν₂ : BallotDist C) :
    positionwiseDist ν₁ ν₂ = positionwiseDist ν₂ ν₁ := by
  rw [positionwiseDist_def, positionwiseDist_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.wassersteinEDist_comm (measurable_edist_rankSlot (Fintype.card C))]

theorem positionwiseDist_triangle [Fintype C] [DecidableEq C] (ν₁ ν₂ ν₃ : BallotDist C) :
    positionwiseDist ν₁ ν₃ ≤ positionwiseDist ν₁ ν₂ + positionwiseDist ν₂ ν₃ := by
  rw [positionwiseDist_def, positionwiseDist_def, positionwiseDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have htri := TauCeti.wassersteinEDist_triangle (measurable_edist_rankSlot (Fintype.card C))
    le_rfl
    (colMeasure (positionwiseMatrix ν₁) j)
    (colMeasure (positionwiseMatrix ν₂) j)
    (colMeasure (positionwiseMatrix ν₃) j)
  have h12 := wassersteinEDist_colMeasure_ne_top ν₁ ν₂ j
  have h23 := wassersteinEDist_colMeasure_ne_top ν₂ ν₃ j
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h12, h23⟩) htri
  rwa [ENNReal.toReal_add h12 h23] at hto

theorem positionwiseDist_eq_zero_iff [Fintype C] [DecidableEq C] (ν₁ ν₂ : BallotDist C) :
    positionwiseDist ν₁ ν₂ = 0 ↔ positionwiseMatrix ν₁ = positionwiseMatrix ν₂ := by
  rw [positionwiseDist_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
  constructor
  · intro hzero
    ext r j
    have hj := hzero j (Finset.mem_univ j)
    rw [ENNReal.toReal_eq_zero_iff,
      or_iff_left (wassersteinEDist_colMeasure_ne_top ν₁ ν₂ j),
      TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top] at hj
    have hsing := congrArg (fun μ : Measure (RankSlot (Fintype.card C)) ↦ μ {⟨r⟩}) hj
    rw [colMeasure_apply_singleton, colMeasure_apply_singleton,
      ENNReal.ofReal_eq_ofReal_iff (positionwiseMatrix_nonneg ν₁ r j)
        (positionwiseMatrix_nonneg ν₂ r j)] at hsing
    exact hsing
  · intro hmat j _
    rw [hmat, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]

end PositionwiseDistance

end Papers.arxiv_2610_33035

end
