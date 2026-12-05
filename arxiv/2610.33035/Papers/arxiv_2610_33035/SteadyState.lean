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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2610_33035.Defs

import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Order.Extension.Linear
import Mathlib.Topology.Algebra.Polynomial

/-!
# Steady State and Cyclicity of Succession Matrices

This module formalizes Sections 4.1 and 4.2 of Duchin and Tapp (`arXiv:2610.33035v1`), establishing
ergodicity conditions (irreducibility, `Matrix.IsAperiodic`, and `Matrix.IsPrimitive`) for the
Markov chain governed by the succession matrix `M(P)`, uniqueness and total-variation attraction to
the explicit closed-form steady-state distribution `π = μ / (L + 1)` along with recovery formulas
for `L` and `μ`, the characterization of ordered profiles via acyclic succession matrices, and the
`α`-cyclicity statistic
`cycl(M, α) = -log det(I - α M̂) = ∑_{k ≥ 1} (α^k / k) trace(M̂^k)`.

## Main declarations

- `irreducible_successionMatrix`, `aperiodic_successionMatrix`,
  `matrixPeriod_successionMatrix_eq_one`, `primitive_successionMatrix`:
  irreducibility when every candidate is mentioned in `P` and aperiodicity/primitivity when `P`
  contains ballots of lengths `1` and `2` (Section 4.1, Remark on ergodicity).
- `steadyStateVec`, `steadyStateVec_nonneg`, `sum_steadyStateVec_eq_one`,
  `steadyState_isStationary`, `existsUnique_stationary_of_irreducible_successionMatrix`,
  `tendsto_maxTvDist_steadyState`, `tendsto_tvDistVec_steadyState`: the explicit stationary
  distribution `π = μ / (L + 1)`, its uniqueness among probability distributions, and
  total-variation convergence under ergodicity (Section 2, Remark on ergodicity, and Proposition
  `prop:steady_state`).
- `steadyStateVec_none_eq`, `avgBallotLength_eq_inv_steadyState_none`,
  `mentionFreq_eq_steadyState_div`, `steadyStateVec_eq_uniform_of_all_complete`,
  `uniform_isStationary_of_all_complete`: recovery of `L` and `μ_i`, start/stop weight
  `π_⋆ = 1 / (L + 1)` (Remark `rem:shrink`), and uniformity when all ballots are complete.
- `candidateSubmatrix`, `cyclicity`, `summable_cyclicity_series`, `cyclicity_nonneg`,
  `cyclicity_eq_neg_log_det`, `candidateSubmatrix_pow_card_eq_zero_of_isAcyclic`,
  `cyclicity_eq_zero_iff_isAcyclic`, `isOrderedProfile_iff_isAcyclicMatrix`:
  equivalence of ordered profiles and acyclic succession matrices, Definition `D:cyclicity`, and
  vanishing of `α`-cyclicity iff `M` is acyclic (Section 4.2).

## Source correspondence

- Section 2 (`sec:prelims`, Markov chains) and Section 4.1 (`sec:properties`, Steady state):
  Remark on ergodicity, Proposition `prop:steady_state`, Remark `rem:shrink`, and the
  complete-ballots remark.
- Section 4.2 (`sec:properties`, Generated ballots and profiles): Characterization of ordered
  profiles via acyclic succession matrices and Definition `D:cyclicity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

section Ergodicity

variable {C : Type*}

private lemma successionMatrix_nonneg [DecidableEq C] (P : Profile C) (x y : Option C) :
    0 ≤ successionMatrix P x y := by
  cases x with
  | none =>
    simp only [successionMatrix_none, pairFreq_def]
    positivity
  | some i =>
    simp only [successionMatrix_some]
    positivity

private lemma mem_of_hasAdj_some_left {σ : NonemptyBallot C} {i : C} {y : Option C}
    (hadj : HasAdj σ (some i) y) : i ∈ σ.1 := by
  cases y with
  | none => exact List.mem_of_getLast? ((hasAdj_some_none_iff σ i).mp hadj)
  | some j =>
    obtain ⟨l₁, l₂, h_eq⟩ := (hasAdj_some_some_iff σ i j).mp hadj
    rw [h_eq]; simp

private lemma successionMatrix_pos_of_mem_hasAdj [DecidableEq C] {P : Profile C}
    {σ : NonemptyBallot C} (hσ : σ ∈ P) {x y : Option C} (hadj : HasAdj σ x y) :
    0 < successionMatrix P x y := by
  have hP : P ≠ 0 := fun h0 => Multiset.notMem_zero σ (h0 ▸ hσ)
  have hcard_pos : (0 : ℝ) < Multiset.card P := Nat.cast_pos.mpr (Multiset.card_pos.mpr hP)
  have hpair_pos : (0 : ℝ) < pairCount P x y :=
    Nat.cast_pos.mpr ((pairCount_pos_iff P x y).mpr ⟨σ, hσ, hadj⟩)
  cases x with
  | none =>
    rw [successionMatrix_none, pairFreq_def]
    exact div_pos hpair_pos hcard_pos
  | some i =>
    have hi : i ∈ σ.1 := mem_of_hasAdj_some_left hadj
    have hm_pos : (0 : ℝ) < mentionCount P i := Nat.cast_pos.mpr (mentionCount_pos_of_mem hσ hi)
    rw [successionMatrix_some]
    exact div_pos hpair_pos hm_pos

private lemma quiverPath_length_comp {V : Type*} (q : Quiver V) {a b c : V}
    (p₁ : @Quiver.Path V q a b) (p₂ : @Quiver.Path V q b c) :
    @Quiver.Path.length V q a c (@Quiver.Path.comp V q a b c p₁ p₂) =
      @Quiver.Path.length V q a b p₁ + @Quiver.Path.length V q b c p₂ := by
  induction p₂ with
  | nil => rfl
  | cons _ _ ih => simp only [Quiver.Path.comp_cons, Quiver.Path.length_cons, ih, Nat.add_assoc]

private lemma quiverPath_length_toPath {V : Type*} (q : Quiver V) {a b : V}
    (e : @Quiver.Hom V q a b) :
    @Quiver.Path.length V q a b (@Quiver.Hom.toPath V q a b e) = 1 :=
  rfl

private lemma ballot_path_from_none [DecidableEq C] {P : Profile C}
    {σ : NonemptyBallot C} (hσ : σ ∈ P) :
    ∀ {n : ℕ} {l₁ l₂ : List C} {j : C}, l₁.length = n → σ.1 = l₁ ++ j :: l₂ →
      ∃ p : @Quiver.Path (Option C) (Matrix.toQuiver (successionMatrix P)) none (some j),
        0 < @Quiver.Path.length (Option C) (Matrix.toQuiver (successionMatrix P)) none (some j) p
  | 0, l₁, l₂, j, hlen, h_eq => by
    obtain rfl : l₁ = [] := List.length_eq_zero_iff.mp hlen
    have hhead : σ.1.head? = some j := by rw [h_eq]; rfl
    have hadj : HasAdj σ none (some j) := (hasAdj_none_some_iff σ j).mpr hhead
    have hpos : 0 < successionMatrix P none (some j) :=
      successionMatrix_pos_of_mem_hasAdj hσ hadj
    exact ⟨@Quiver.Hom.toPath (Option C) (Matrix.toQuiver (successionMatrix P))
      none (some j) (PLift.up hpos), by simp⟩
  | n + 1, l₁, l₂, j, hlen, h_eq => by
    have hne : l₁ ≠ [] := by intro h0; simp [h0] at hlen
    obtain ⟨l₁', u, hu⟩ := List.eq_nil_or_concat l₁ |>.resolve_left hne
    rw [List.concat_eq_append] at hu
    have hlen' : l₁'.length = n := by
      have := congrArg List.length hu
      simp only [List.length_append, List.length_singleton] at this
      omega
    have h_eq' : σ.1 = l₁' ++ u :: j :: l₂ := by
      simpa [hu, List.append_assoc] using h_eq
    obtain ⟨p₁, hp₁⟩ := ballot_path_from_none hσ hlen' h_eq'
    have hadj : HasAdj σ (some u) (some j) :=
      (hasAdj_some_some_iff σ u j).mpr ⟨l₁', l₂, h_eq'⟩
    have hpos : 0 < successionMatrix P (some u) (some j) :=
      successionMatrix_pos_of_mem_hasAdj hσ hadj
    refine ⟨@Quiver.Path.comp (Option C) (Matrix.toQuiver (successionMatrix P))
      none (some u) (some j) p₁
      (@Quiver.Hom.toPath (Option C) (Matrix.toQuiver (successionMatrix P))
        (some u) (some j) (PLift.up hpos)), ?_⟩
    rw [quiverPath_length_comp, quiverPath_length_toPath]
    omega

private lemma ballot_path_to_none [DecidableEq C] {P : Profile C}
    {σ : NonemptyBallot C} (hσ : σ ∈ P) :
    ∀ {n : ℕ} {l₂ l₁ : List C} {i : C}, l₂.length = n → σ.1 = l₁ ++ i :: l₂ →
      ∃ p : @Quiver.Path (Option C) (Matrix.toQuiver (successionMatrix P)) (some i) none,
        0 < @Quiver.Path.length (Option C) (Matrix.toQuiver (successionMatrix P)) (some i) none p
  | 0, l₂, l₁, i, hlen, h_eq => by
    obtain rfl : l₂ = [] := List.length_eq_zero_iff.mp hlen
    have hlast : σ.1.getLast? = some i := by
      rw [h_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp
    have hadj : HasAdj σ (some i) none := (hasAdj_some_none_iff σ i).mpr hlast
    have hpos : 0 < successionMatrix P (some i) none :=
      successionMatrix_pos_of_mem_hasAdj hσ hadj
    exact ⟨@Quiver.Hom.toPath (Option C) (Matrix.toQuiver (successionMatrix P))
      (some i) none (PLift.up hpos), by simp⟩
  | n + 1, l₂, l₁, i, hlen, h_eq => by
    cases l₂ with
    | nil => simp at hlen
    | cons v r =>
      have hlen' : r.length = n := by simpa using hlen
      have h_eq' : σ.1 = (l₁ ++ [i]) ++ v :: r := by simpa [List.append_assoc] using h_eq
      obtain ⟨p₂, hp₂⟩ := ballot_path_to_none hσ hlen' h_eq'
      have hadj : HasAdj σ (some i) (some v) :=
        (hasAdj_some_some_iff σ i v).mpr ⟨l₁, r, h_eq⟩
      have hpos : 0 < successionMatrix P (some i) (some v) :=
        successionMatrix_pos_of_mem_hasAdj hσ hadj
      refine ⟨@Quiver.Path.comp (Option C) (Matrix.toQuiver (successionMatrix P))
        (some i) (some v) none
        (@Quiver.Hom.toPath (Option C) (Matrix.toQuiver (successionMatrix P))
          (some i) (some v) (PLift.up hpos)) p₂, ?_⟩
      rw [quiverPath_length_comp, quiverPath_length_toPath]
      omega

/-- **Ergodicity (irreducibility)** (Section 4.1, L383): if `P` is nonempty and every candidate is
ranked on at least one ballot in `P`, then `successionMatrix P` is irreducible. -/
theorem irreducible_successionMatrix [DecidableEq C] {P : Profile C}
    (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) :
    Matrix.IsIrreducible (successionMatrix P) := by
  refine ⟨successionMatrix_nonneg P, ?_⟩
  have hfrom_none : ∀ j : C,
      ∃ p : @Quiver.Path (Option C) (Matrix.toQuiver (successionMatrix P)) none (some j),
        0 < @Quiver.Path.length
          (Option C) (Matrix.toQuiver (successionMatrix P)) none (some j) p := by
    intro j
    obtain ⟨σ, hσ, hj⟩ := hment j
    obtain ⟨l₁, l₂, h_eq⟩ := List.append_of_mem hj
    exact ballot_path_from_none hσ rfl h_eq
  have hto_none : ∀ i : C,
      ∃ p : @Quiver.Path (Option C) (Matrix.toQuiver (successionMatrix P)) (some i) none,
        0 < @Quiver.Path.length
          (Option C) (Matrix.toQuiver (successionMatrix P)) (some i) none p := by
    intro i
    obtain ⟨σ, hσ, hi⟩ := hment i
    obtain ⟨l₁, l₂, h_eq⟩ := List.append_of_mem hi
    exact ballot_path_to_none hσ rfl h_eq
  intro x y
  cases x with
  | none =>
    cases y with
    | none =>
      obtain ⟨σ, hσ⟩ := Multiset.exists_mem_of_ne_zero hP
      obtain ⟨a, l₂, h_eq⟩ := List.exists_cons_of_ne_nil σ.2.2
      have h_eq' : σ.1 = [] ++ a :: l₂ := by simpa using h_eq
      obtain ⟨p₁, hp₁⟩ := ballot_path_from_none hσ rfl h_eq'
      obtain ⟨p₂, hp₂⟩ := ballot_path_to_none hσ rfl h_eq'
      refine ⟨@Quiver.Path.comp (Option C) (Matrix.toQuiver (successionMatrix P))
        none (some a) none p₁ p₂, ?_⟩
      rw [quiverPath_length_comp]
      omega
    | some j => exact hfrom_none j
  | some i =>
    cases y with
    | none => exact hto_none i
    | some j =>
      obtain ⟨p₁, hp₁⟩ := hto_none i
      obtain ⟨p₂, hp₂⟩ := hfrom_none j
      refine ⟨@Quiver.Path.comp (Option C) (Matrix.toQuiver (successionMatrix P))
        (some i) none (some j) p₁ p₂, ?_⟩
      rw [quiverPath_length_comp]
      omega

private lemma successionMatrix_pow_two_none_pos [Fintype C] [DecidableEq C] {P : Profile C}
    {σ : NonemptyBallot C} (hσ : σ ∈ P) (hlen : σ.1.length = 1) :
    0 < (successionMatrix P ^ 2) none none := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  have h1 : 0 < successionMatrix P none (some a) :=
    successionMatrix_pos_of_mem_hasAdj hσ ((hasAdj_none_some_iff σ a).mpr (by simp [ha]))
  have h2 : 0 < successionMatrix P (some a) none :=
    successionMatrix_pos_of_mem_hasAdj hσ ((hasAdj_some_none_iff σ a).mpr (by simp [ha]))
  rw [pow_two, Matrix.mul_apply]
  have hterm_nonneg : ∀ x ∈ (Finset.univ : Finset (Option C)),
      0 ≤ successionMatrix P none x * successionMatrix P x none :=
    fun x _ => mul_nonneg (successionMatrix_nonneg P none x) (successionMatrix_nonneg P x none)
  exact (Finset.sum_pos_iff_of_nonneg hterm_nonneg).mpr
    ⟨some a, Finset.mem_univ _, mul_pos h1 h2⟩

private lemma successionMatrix_pow_three_none_pos [Fintype C] [DecidableEq C] {P : Profile C}
    {σ : NonemptyBallot C} (hσ : σ ∈ P) (hlen : σ.1.length = 2) :
    0 < (successionMatrix P ^ 3) none none := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  have h1 : 0 < successionMatrix P none (some a) :=
    successionMatrix_pos_of_mem_hasAdj hσ ((hasAdj_none_some_iff σ a).mpr (by simp [hab]))
  have h2 : 0 < successionMatrix P (some a) (some b) :=
    successionMatrix_pos_of_mem_hasAdj hσ
      ((hasAdj_some_some_iff σ a b).mpr ⟨[], [], by simp [hab]⟩)
  have h3 : 0 < successionMatrix P (some b) none :=
    successionMatrix_pos_of_mem_hasAdj hσ ((hasAdj_some_none_iff σ b).mpr (by simp [hab]))
  have h2_pos : 0 < (successionMatrix P ^ 2) none (some b) := by
    rw [pow_two, Matrix.mul_apply]
    have hterm_nonneg : ∀ x ∈ (Finset.univ : Finset (Option C)),
        0 ≤ successionMatrix P none x * successionMatrix P x (some b) :=
      fun x _ => mul_nonneg (successionMatrix_nonneg P none x)
        (successionMatrix_nonneg P x (some b))
    exact (Finset.sum_pos_iff_of_nonneg hterm_nonneg).mpr
      ⟨some a, Finset.mem_univ _, mul_pos h1 h2⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Matrix.mul_apply]
  have hterm_nonneg : ∀ x ∈ (Finset.univ : Finset (Option C)),
      0 ≤ (successionMatrix P ^ 2) none x * successionMatrix P x none :=
    fun x _ => mul_nonneg (Matrix.pow_apply_nonneg (successionMatrix_nonneg P) 2 none x)
      (successionMatrix_nonneg P x none)
  exact (Finset.sum_pos_iff_of_nonneg hterm_nonneg).mpr
    ⟨some b, Finset.mem_univ _, mul_pos h2_pos h3⟩

/-- **Ergodicity (aperiodicity)** (Section 4.1, L384): if every candidate is mentioned in `P` and
`P` contains both a ballot of length `1` and a ballot of length `2`, then `successionMatrix P` has
matrix period `1` and is aperiodic (`Matrix.IsAperiodic`). -/
theorem matrixPeriod_successionMatrix_eq_one [Fintype C] [DecidableEq C] {P : Profile C}
    (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1)
    (hlen1 : ∃ σ₁ ∈ P, σ₁.1.length = 1) (hlen2 : ∃ σ₂ ∈ P, σ₂.1.length = 2) :
    Matrix.matrixPeriod (successionMatrix P) = 1 := by
  obtain ⟨σ₁, hσ₁, hl₁⟩ := hlen1
  obtain ⟨σ₂, hσ₂, hl₂⟩ := hlen2
  have hP : P ≠ 0 := fun h0 => Multiset.notMem_zero σ₁ (h0 ▸ hσ₁)
  have hirr : Matrix.IsIrreducible (successionMatrix P) :=
    irreducible_successionMatrix hP hment
  have hpow2 : 0 < (successionMatrix P ^ 2) none none :=
    successionMatrix_pow_two_none_pos hσ₁ hl₁
  have hpow3 : 0 < (successionMatrix P ^ 3) none none :=
    successionMatrix_pow_three_none_pos hσ₂ hl₂
  have hdvd2 : Matrix.statePeriod (successionMatrix P) none ∣ 2 :=
    Matrix.statePeriod_dvd_of_pow_pos (by omega) hpow2
  have hdvd3 : Matrix.statePeriod (successionMatrix P) none ∣ 3 :=
    Matrix.statePeriod_dvd_of_pow_pos (by omega) hpow3
  rw [Matrix.matrixPeriod_eq_statePeriod hirr none]
  exact Nat.dvd_one.mp ((Nat.dvd_add_right hdvd2).mp hdvd3)

/-- **Ergodicity (aperiodicity)** (Section 4.1, L384): if every candidate is mentioned in `P` and
`P` contains both a ballot of length `1` and a ballot of length `2`, then `successionMatrix P` is
aperiodic (`Matrix.IsAperiodic`). -/
theorem aperiodic_successionMatrix [Fintype C] [DecidableEq C] {P : Profile C}
    (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1)
    (hlen1 : ∃ σ₁ ∈ P, σ₁.1.length = 1) (hlen2 : ∃ σ₂ ∈ P, σ₂.1.length = 2) :
    (successionMatrix P).IsAperiodic := by
  have hP : P ≠ 0 := by
    obtain ⟨σ₁, hσ₁, _⟩ := hlen1
    exact fun h0 => Multiset.notMem_zero σ₁ (h0 ▸ hσ₁)
  have hirr : Matrix.IsIrreducible (successionMatrix P) :=
    irreducible_successionMatrix hP hment
  exact (Matrix.isAperiodic_iff_matrixPeriod_eq_one hirr).mpr
    (matrixPeriod_successionMatrix_eq_one hment hlen1 hlen2)

/-- **Ergodicity (primitivity)** (Section 4.1, L382–385): if every candidate is mentioned in `P`
and `P` contains ballots of lengths `1` and `2`, then `successionMatrix P` is primitive
(irreducible and aperiodic, hence ergodic). -/
theorem primitive_successionMatrix [Fintype C] [DecidableEq C] {P : Profile C}
    (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1)
    (hlen1 : ∃ σ₁ ∈ P, σ₁.1.length = 1) (hlen2 : ∃ σ₂ ∈ P, σ₂.1.length = 2) :
    (successionMatrix P).IsPrimitive := by
  have hP : P ≠ 0 := by
    obtain ⟨σ₁, hσ₁, _⟩ := hlen1
    exact fun h0 => Multiset.notMem_zero σ₁ (h0 ▸ hσ₁)
  exact (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (successionMatrix P)).mpr
    ⟨irreducible_successionMatrix hP hment, aperiodic_successionMatrix hment hlen1 hlen2⟩

end Ergodicity

section SteadyState

variable {C : Type*}

/-- The steady-state probability vector `π = μ / (L + 1)` on `Option C` for a profile `P`. -/
noncomputable def steadyStateVec [DecidableEq C] (P : Profile C) (x : Option C) : ℝ :=
  extMentionFreq P x / (avgBallotLength P + 1)

lemma steadyStateVec_def [DecidableEq C] (P : Profile C) (x : Option C) :
    steadyStateVec P x = extMentionFreq P x / (avgBallotLength P + 1) := by
  unfold steadyStateVec; rfl

private lemma avgBallotLength_nonneg (P : Profile C) : 0 ≤ avgBallotLength P := by
  rw [avgBallotLength_def]
  refine div_nonneg (Multiset.sum_nonneg ?_) (Nat.cast_nonneg _)
  intro r hr
  rcases Multiset.mem_map.mp hr with ⟨σ, _, rfl⟩
  positivity

private lemma avgBallotLength_add_one_pos (P : Profile C) : 0 < avgBallotLength P + 1 := by
  linarith [avgBallotLength_nonneg P]

/-- Every entry of `steadyStateVec P` is nonnegative. -/
lemma steadyStateVec_nonneg [DecidableEq C] (P : Profile C) (x : Option C) :
    0 ≤ steadyStateVec P x := by
  rw [steadyStateVec_def]
  refine div_nonneg ?_ (avgBallotLength_add_one_pos P).le
  cases x with
  | none =>
    rw [extMentionFreq_none]
    exact zero_le_one
  | some i =>
    rw [extMentionFreq_some, mentionFreq_def]
    positivity

/-- The entries of `steadyStateVec P` sum to `1` whenever `P ≠ 0`. -/
theorem sum_steadyStateVec_eq_one [Fintype C] [DecidableEq C] {P : Profile C} (hP : P ≠ 0) :
    ∑ x : Option C, steadyStateVec P x = 1 := by
  have _ := hP
  have hsum_mu : ∑ i : C, mentionFreq P i = avgBallotLength P := by
    simp only [mentionFreq_def, avgBallotLength_def, ← Finset.sum_div]
    rw [← Nat.cast_sum, sum_mentionCount_eq_sum_length]
    congr 1
    simp
  rw [Fintype.sum_option]
  simp only [steadyStateVec_def, extMentionFreq_none, extMentionFreq_some, ← Finset.sum_div,
    ← add_div, hsum_mu, add_comm 1 (avgBallotLength P)]
  exact div_self (avgBallotLength_add_one_pos P).ne'

/-- The flow-conservation identity `μ_x · m_{xy} = y_{xy}` holds for all `x, y : Option C`, even
when `mentionCount P i = 0`. -/
lemma extMentionFreq_mul_successionMatrix [DecidableEq C] (P : Profile C) (x y : Option C) :
    extMentionFreq P x * successionMatrix P x y = pairFreq P x y := by
  cases x with
  | none =>
    rw [extMentionFreq_none, one_mul, successionMatrix_none]
  | some i =>
    rw [extMentionFreq_some, mentionFreq_def, successionMatrix_some, pairFreq_def]
    by_cases hm : mentionCount P i = 0
    · have hpair0 : pairCount P (some i) y = 0 := by
        by_contra hne
        obtain ⟨σ, hσ, hadj⟩ := (pairCount_pos_iff P (some i) y).mp (Nat.pos_of_ne_zero hne)
        have hi : i ∈ σ.1 := mem_of_hasAdj_some_left hadj
        exact absurd (mentionCount_pos_of_mem hσ hi) (by omega)
      simp [hm, hpair0]
    · have hm_pos : (0 : ℝ) < mentionCount P i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [div_mul_div_comm, mul_comm (mentionCount P i : ℝ) (pairCount P (some i) y : ℝ),
        mul_div_mul_right _ _ hm_pos.ne']

/-- **Proposition `prop:steady_state`** (Section 4.1, L389–403): for any nonempty profile `P`,
`π = μ / (L + 1)` is a stationary probability vector for `M(P)`, i.e., `π ᵥ* M(P) = π`. -/
theorem steadyState_isStationary [Fintype C] [DecidableEq C] {P : Profile C} (hP : P ≠ 0) :
    ProbabilityTheory.IsStationaryMeasure (successionMatrix P) (steadyStateVec P) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  ext y
  simp only [Matrix.vecMul, dotProduct, steadyStateVec_def]
  calc
    ∑ x : Option C, (extMentionFreq P x / (avgBallotLength P + 1)) * successionMatrix P x y
      = (∑ x : Option C, extMentionFreq P x * successionMatrix P x y) /
          (avgBallotLength P + 1) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ = (∑ x : Option C, pairFreq P x y) / (avgBallotLength P + 1) := by
        congr 1
        refine Finset.sum_congr rfl fun x _ => extMentionFreq_mul_successionMatrix P x y
    _ = extMentionFreq P y / (avgBallotLength P + 1) := by
        congr 1
        cases y with
        | none =>
          have hcard_pos : (0 : ℝ) < Multiset.card P := Nat.cast_pos.mpr (Multiset.card_pos.mpr hP)
          simp only [pairFreq_def, ← Finset.sum_div, ← Nat.cast_sum, sum_pairCount_none_right,
            extMentionFreq_none]
          exact div_self hcard_pos.ne'
        | some j =>
          simp only [pairFreq_def, ← Finset.sum_div, ← Nat.cast_sum, sum_pairCount_some_right,
            extMentionFreq_some, mentionFreq_def]

/-- When every candidate is mentioned in `P`, every entry of `steadyStateVec P` is strictly
positive. -/
lemma steadyStateVec_pos [DecidableEq C] {P : Profile C}
    (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) (x : Option C) :
    0 < steadyStateVec P x := by
  rw [steadyStateVec_def]
  refine div_pos ?_ (avgBallotLength_add_one_pos P)
  cases x with
  | none =>
    rw [extMentionFreq_none]
    exact zero_lt_one
  | some i =>
    obtain ⟨σ, hσ, hi⟩ := hment i
    have hP : P ≠ 0 := fun h0 => Multiset.notMem_zero σ (h0 ▸ hσ)
    have hcard_pos : (0 : ℝ) < Multiset.card P := Nat.cast_pos.mpr (Multiset.card_pos.mpr hP)
    have hm_pos : (0 : ℝ) < mentionCount P i := Nat.cast_pos.mpr (mentionCount_pos_of_mem hσ hi)
    rw [extMentionFreq_some, mentionFreq_def]
    exact div_pos hm_pos hcard_pos

/-- When `P ≠ 0`, `steadyStateVec P` is a probability distribution (`IsProbDist`). -/
lemma isProbDist_steadyStateVec [Fintype C] [DecidableEq C] {P : Profile C} (hP : P ≠ 0) :
    ProbabilityTheory.IsProbDist (steadyStateVec P) :=
  (ProbabilityTheory.isProbDist_iff).mpr ⟨steadyStateVec_nonneg P, sum_steadyStateVec_eq_one hP⟩

/-- Any probability distribution stationary for `successionMatrix P` equals `steadyStateVec P`
whenever every candidate is mentioned in `P`. -/
theorem eq_steadyStateVec_of_isStationaryMeasure [Fintype C] [DecidableEq C] {P : Profile C}
    (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) {ν : Option C → ℝ}
    (hν_prob : ProbabilityTheory.IsProbDist ν)
    (hν_stat : ProbabilityTheory.IsStationaryMeasure (successionMatrix P) ν) :
    ν = steadyStateVec P := by
  have hirr := irreducible_successionMatrix hP hment
  have hν0 : ν ≠ 0 := fun h0 => by
    have hsum := hν_prob.sum_eq_one
    simp [h0] at hsum
  have hpiM : Matrix.vecMul (steadyStateVec P) (successionMatrix P) = steadyStateVec P :=
    (ProbabilityTheory.isStationaryMeasure_iff _ _).mp (steadyState_isStationary hP)
  have hνM : Matrix.vecMul ν (successionMatrix P) = ν :=
    (ProbabilityTheory.isStationaryMeasure_iff _ _).mp hν_stat
  have hres := Matrix.stationaryVec_eq_inv_sum_smul_of_vecMul_eq hirr
    (steadyStateVec_pos hment) (sum_steadyStateVec_eq_one hP) hpiM hν0 hνM
  simpa [hν_prob.sum_eq_one] using hres.2

/-- **Uniqueness of stationary distribution under irreducibility** (Section 2 & Section 4.1, Remark
on ergodicity): whenever `P` is nonempty and mentions every candidate, `successionMatrix P` admits
a unique stationary probability distribution, given by `steadyStateVec P`. -/
theorem existsUnique_stationary_of_irreducible_successionMatrix [Fintype C] [DecidableEq C]
    {P : Profile C} (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) :
    ∃! π : Option C → ℝ,
      ProbabilityTheory.IsProbDist π ∧
      ProbabilityTheory.IsStationaryMeasure (successionMatrix P) π :=
  ⟨steadyStateVec P, ⟨isProbDist_steadyStateVec hP, steadyState_isStationary hP⟩,
    fun _ ⟨hprob, hstat⟩ => eq_steadyStateVec_of_isStationaryMeasure hP hment hprob hstat⟩

/-- **Ergodicity (uniform total-variation convergence)** (Section 2 & Section 4.1, Remark on
ergodicity): when every candidate is mentioned in `P` and `P` has ballots of lengths `1` and `2`,
the worst-case total-variation distance to `steadyStateVec P` tends to `0`. -/
theorem tendsto_maxTvDist_steadyState [Fintype C] [DecidableEq C] {P : Profile C}
    (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1)
    (hlen1 : ∃ σ₁ ∈ P, σ₁.1.length = 1) (hlen2 : ∃ σ₂ ∈ P, σ₂.1.length = 2) :
    Filter.Tendsto ((successionMatrix P).maxTvDist (steadyStateVec P)) Filter.atTop (nhds 0) := by
  have hP : P ≠ 0 := by
    obtain ⟨σ₁, hσ₁, _⟩ := hlen1
    exact fun h0 => Multiset.notMem_zero σ₁ (h0 ▸ hσ₁)
  exact (primitive_successionMatrix hment hlen1 hlen2).tendsto_maxTvDist
    (isStochasticMatrix_successionMatrix hP hment)
    (steadyState_isStationary hP) (isProbDist_steadyStateVec hP)

/-- **Ergodicity (attraction of all probability vectors)** (Section 2 & Section 4.1, Remark on
ergodicity): for every initial probability vector `ν` on `Option C`,
`Matrix.vecMul ν (successionMatrix P ^ t)` converges in total-variation distance to
`steadyStateVec P`. -/
theorem tendsto_tvDistVec_steadyState [Fintype C] [DecidableEq C] {P : Profile C}
    (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1)
    (hlen1 : ∃ σ₁ ∈ P, σ₁.1.length = 1) (hlen2 : ∃ σ₂ ∈ P, σ₂.1.length = 2)
    {ν : Option C → ℝ} (hν : ProbabilityTheory.IsProbDist ν) :
    Filter.Tendsto
      (fun t : ℕ => ProbabilityTheory.tvDistVec
        (Matrix.vecMul ν (successionMatrix P ^ t)) (steadyStateVec P))
      Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_maxTvDist_steadyState hment hlen1 hlen2)
    (fun _ => ProbabilityTheory.tvDistVec_nonneg _ _)
    (fun t => Matrix.tvDistVec_vecMul_pow_le_maxTvDist (successionMatrix P)
      (steadyStateVec P) t hν)

/-- **Remark `rem:shrink`** (Section 4.1, L405–407): `π_⋆ = 1 / (L + 1)`. -/
lemma steadyStateVec_none_eq [DecidableEq C] (P : Profile C) :
    steadyStateVec P none = 1 / (avgBallotLength P + 1) := by
  rw [steadyStateVec_def, extMentionFreq_none]

/-- Recovery formula for average ballot length (Section 4.1, L394): `L = 1 / π_⋆ - 1`. -/
theorem avgBallotLength_eq_inv_steadyState_none [DecidableEq C] (P : Profile C) :
    avgBallotLength P = 1 / steadyStateVec P none - 1 := by
  rw [steadyStateVec_none_eq, one_div_one_div]
  ring

/-- Recovery formula for candidate mention frequencies (Section 4.1, L394): `μ_i = π_i / π_⋆`. -/
theorem mentionFreq_eq_steadyState_div [DecidableEq C] (P : Profile C) (i : C) :
    mentionFreq P i = steadyStateVec P (some i) / steadyStateVec P none := by
  have hpos : (avgBallotLength P + 1) ≠ 0 := (avgBallotLength_add_one_pos P).ne'
  rw [steadyStateVec_def, steadyStateVec_none_eq, extMentionFreq_some]
  field_simp [hpos]

/-- If every ballot in `P` is complete, then `mentionFreq P i = 1` for every `i : C` and
`avgBallotLength P = Fintype.card C`, so `steadyStateVec P x = 1 / (Fintype.card C + 1)`. -/
lemma steadyStateVec_eq_uniform_of_all_complete [Fintype C] [DecidableEq C] {P : Profile C}
    (hP : P ≠ 0) (hcomp : ∀ σ ∈ P, IsCompleteBallot σ) (x : Option C) :
    steadyStateVec P x = 1 / ((Fintype.card C : ℝ) + 1) := by
  have hcard_pos : (0 : ℝ) < Multiset.card P := Nat.cast_pos.mpr (Multiset.card_pos.mpr hP)
  have hall_len : P.map (fun σ => σ.1.length) = Multiset.replicate (Multiset.card P)
      (Fintype.card C) := by
    rw [Multiset.eq_replicate]
    refine ⟨by simp, fun n hn => ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.mp hn
    exact (isCompleteBallot_iff σ).mp (hcomp σ hσ)
  have hL : avgBallotLength P = Fintype.card C := by
    rw [avgBallotLength_def]
    have hsum_eq : (P.map (fun σ => σ.1.length)).sum = Multiset.card P * Fintype.card C := by
      rw [hall_len, Multiset.sum_replicate, smul_eq_mul]
    have hsum_eq' : (P.map (fun σ => (σ.1.length : ℝ))).sum =
        (Multiset.card P : ℝ) * (Fintype.card C : ℝ) := by
      have hc := congrArg (Nat.cast : ℕ → ℝ) hsum_eq
      simpa using hc
    rw [hsum_eq']
    exact mul_div_cancel_left₀ _ hcard_pos.ne'
  rw [steadyStateVec_def, hL]
  cases x with
  | none => rw [extMentionFreq_none]
  | some i =>
    have hmem : ∀ σ ∈ P, i ∈ σ.1 := by
      intro σ hσ
      have hlen : σ.1.length = Fintype.card C := (isCompleteBallot_iff σ).mp (hcomp σ hσ)
      have hsub : σ.1.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup σ.2.1, hlen])
      have hi_fin : i ∈ σ.1.toFinset := hsub ▸ Finset.mem_univ i
      exact List.mem_toFinset.mp hi_fin
    have hfilt : P.filter (fun σ => i ∈ σ.1) = P :=
      Multiset.filter_eq_self.mpr hmem
    have hmu : mentionFreq P i = 1 := by
      rw [mentionFreq_def, mentionCount_def, hfilt]
      exact div_self hcard_pos.ne'
    rw [extMentionFreq_some, hmu]

/-- **Remark (complete ballots)** (Section 4.1, L409–411): if `P` is nonempty and every ballot
in `P` is complete, then the uniform distribution on `Option C` is stationary for
`successionMatrix P`. -/
theorem uniform_isStationary_of_all_complete [Fintype C] [DecidableEq C] {P : Profile C}
    (hP : P ≠ 0) (hcomp : ∀ σ ∈ P, IsCompleteBallot σ) :
    ProbabilityTheory.IsStationaryMeasure (successionMatrix P)
      (fun _ : Option C => (1 : ℝ) / ((Fintype.card C : ℝ) + 1)) := by
  have heq : steadyStateVec P = fun _ : Option C => (1 : ℝ) / ((Fintype.card C : ℝ) + 1) :=
    funext (steadyStateVec_eq_uniform_of_all_complete hP hcomp)
  rw [← heq]
  exact steadyState_isStationary hP

end SteadyState

section Cyclicity

variable {C : Type*}

/-- The `m × m` candidate submatrix `M̂` obtained from a transition matrix `M` on `Option C` by
removing the row and column of `none` (`\star`). -/
def candidateSubmatrix (M : Matrix (Option C) (Option C) ℝ) : Matrix C C ℝ :=
  Matrix.of fun i j => M (some i) (some j)

@[simp]
lemma candidateSubmatrix_apply (M : Matrix (Option C) (Option C) ℝ) (i j : C) :
    candidateSubmatrix M i j = M (some i) (some j) := by
  unfold candidateSubmatrix; rfl

/-- **Definition `D:cyclicity`** (Section 4.2): for discount parameter `0 < α < 1`, the
`α`-cyclicity of a transition matrix `M` on `Option C` is
`cycl(M, α) = ∑_{k ≥ 1} (α^k / k) trace(M̂^k)`. -/
noncomputable def cyclicity [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (α : ℝ) : ℝ :=
  ∑' k : ℕ, (α ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Matrix.trace (candidateSubmatrix M ^ (k + 1))

private lemma candidateSubmatrix_nonneg [Fintype C] {M : Matrix (Option C) (Option C) ℝ}
    (hM : ProbabilityTheory.IsStochasticMatrix M) (i j : C) :
    0 ≤ candidateSubmatrix M i j :=
  hM.nonneg (some i) (some j)

private lemma candidateSubmatrix_row_sum_le_one [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ}
    (hM : ProbabilityTheory.IsStochasticMatrix M) (i : C) :
    ∑ j : C, candidateSubmatrix M i j ≤ 1 := by
  have hrow := hM.row_sum (some i)
  rw [Fintype.sum_option] at hrow
  have hnone : 0 ≤ M (some i) none := hM.nonneg (some i) none
  simp only [candidateSubmatrix_apply]
  linarith

private lemma candidateSubmatrix_pow_bounds [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M) (k : ℕ) :
    (∀ i j : C, 0 ≤ (candidateSubmatrix M ^ k) i j) ∧
    (∀ i : C, ∑ j : C, (candidateSubmatrix M ^ k) i j ≤ 1) := by
  induction k with
  | zero =>
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp only [pow_zero, Matrix.one_apply]
      simp
  | succ k ih =>
    rcases ih with ⟨hnonneg, hrow⟩
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ =>
        mul_nonneg (hnonneg i l) (candidateSubmatrix_nonneg hM l j)
    · rw [pow_succ]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc
        ∑ l : C, ∑ j : C, (candidateSubmatrix M ^ k) i l * candidateSubmatrix M l j
          = ∑ l : C, (candidateSubmatrix M ^ k) i l * (∑ j : C, candidateSubmatrix M l j) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.mul_sum]
        _ ≤ ∑ l : C, (candidateSubmatrix M ^ k) i l * 1 := by
            refine Finset.sum_le_sum fun l _ => ?_
            exact mul_le_mul_of_nonneg_left (candidateSubmatrix_row_sum_le_one hM l) (hnonneg i l)
        _ = ∑ l : C, (candidateSubmatrix M ^ k) i l := by simp
        _ ≤ 1 := hrow i

private lemma candidateSubmatrix_pow_entry_le_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    (k : ℕ) (i j : C) :
    (candidateSubmatrix M ^ k) i j ≤ 1 := by
  rcases candidateSubmatrix_pow_bounds hM k with ⟨hnonneg, hrow⟩
  calc
    (candidateSubmatrix M ^ k) i j
      ≤ ∑ l : C, (candidateSubmatrix M ^ k) i l :=
        Finset.single_le_sum (fun l _ => hnonneg i l) (Finset.mem_univ j)
    _ ≤ 1 := hrow i

private lemma trace_candidateSubmatrix_pow_nonneg [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M) (k : ℕ) :
    0 ≤ Matrix.trace (candidateSubmatrix M ^ k) := by
  rcases candidateSubmatrix_pow_bounds hM k with ⟨hnonneg, _⟩
  exact Finset.sum_nonneg fun i _ => hnonneg i i

private lemma trace_candidateSubmatrix_pow_le_card [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M) (k : ℕ) :
    Matrix.trace (candidateSubmatrix M ^ k) ≤ Fintype.card C := by
  calc
    Matrix.trace (candidateSubmatrix M ^ k)
      = ∑ i : C, (candidateSubmatrix M ^ k) i i := rfl
    _ ≤ ∑ _i : C, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => candidateSubmatrix_pow_entry_le_one hM k i i
    _ = Fintype.card C := by simp

/-- For `0 ≤ α < 1` and any row-stochastic matrix `M`, the `α`-cyclicity series
`∑_{k ≥ 1} (α^k / k) trace(M̂^k)` is summable. -/
theorem summable_cyclicity_series [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable fun k : ℕ =>
      (α ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Matrix.trace (candidateSubmatrix M ^ (k + 1)) := by
  have hgeom : Summable fun k : ℕ => (α ^ k * α) * (Fintype.card C : ℝ) :=
    ((summable_geometric_of_lt_one hα0 hα1).mul_right α).mul_right (Fintype.card C : ℝ)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeom
  · exact mul_nonneg (by positivity) (trace_candidateSubmatrix_pow_nonneg hM (k + 1))
  · have hdiv : α ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ α ^ (k + 1) := by
      refine div_le_self (by positivity) ?_
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    calc
      (α ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Matrix.trace (candidateSubmatrix M ^ (k + 1))
        ≤ α ^ (k + 1) * (Fintype.card C : ℝ) :=
          mul_le_mul hdiv (trace_candidateSubmatrix_pow_le_card hM (k + 1))
            (trace_candidateSubmatrix_pow_nonneg hM (k + 1)) (by positivity)
      _ = (α ^ k * α) * (Fintype.card C : ℝ) := by rw [pow_succ]

/-- For `0 ≤ α` and any row-stochastic matrix `M`, `cyclicity M α ≥ 0`. -/
theorem cyclicity_nonneg [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    {α : ℝ} (hα0 : 0 ≤ α) :
    0 ≤ cyclicity M α := by
  refine tsum_nonneg fun k => ?_
  exact mul_nonneg (by positivity) (trace_candidateSubmatrix_pow_nonneg hM (k + 1))

private noncomputable def neumannInv [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (t : ℝ) : Matrix C C ℝ :=
  Matrix.of fun i j => ∑' k : ℕ, t ^ k * (candidateSubmatrix M ^ k) i j

private lemma summable_neumann_entry [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    {t : ℝ} (ht : |t| < 1) (i j : C) :
    Summable fun k : ℕ => t ^ k * (candidateSubmatrix M ^ k) i j := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg t) ht) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hnonneg : 0 ≤ (candidateSubmatrix M ^ k) i j :=
    (candidateSubmatrix_pow_bounds hM k).1 i j
  have hle : (candidateSubmatrix M ^ k) i j ≤ 1 :=
    candidateSubmatrix_pow_entry_le_one hM k i j
  calc
    |t| ^ k * |(candidateSubmatrix M ^ k) i j|
      = |t| ^ k * (candidateSubmatrix M ^ k) i j := by rw [abs_of_nonneg hnonneg]
    _ ≤ |t| ^ k * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = |t| ^ k := mul_one _

private lemma one_sub_smul_mul_neumannInv [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    {t : ℝ} (ht : |t| < 1) :
    (1 - t • candidateSubmatrix M) * neumannInv M t = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, neumannInv,
    Matrix.of_apply]
  have hsum : ∀ l : C, Summable fun k : ℕ => t ^ k * (candidateSubmatrix M ^ k) l j :=
    fun l => summable_neumann_entry hM ht l j
  have hmul : ∀ l : C,
      candidateSubmatrix M i l * (∑' k : ℕ, t ^ k * (candidateSubmatrix M ^ k) l j) =
        ∑' k : ℕ, candidateSubmatrix M i l * (t ^ k * (candidateSubmatrix M ^ k) l j) :=
    fun l => ((hsum l).tsum_mul_left (candidateSubmatrix M i l)).symm
  simp_rw [hmul]
  rw [← Summable.tsum_finsetSum (fun l _ => (hsum l).mul_left (candidateSubmatrix M i l)),
    ← (summable_sum fun l _ => (hsum l).mul_left (candidateSubmatrix M i l)).tsum_mul_left t]
  have hshift :
      (∑' k : ℕ, t * ∑ l : C, candidateSubmatrix M i l * (t ^ k * (candidateSubmatrix M ^ k) l j)) =
      ∑' k : ℕ, t ^ (k + 1) * (candidateSubmatrix M ^ (k + 1)) i j := by
    refine tsum_congr fun k => ?_
    calc
      t * ∑ l : C, candidateSubmatrix M i l * (t ^ k * (candidateSubmatrix M ^ k) l j)
        = t * (t ^ k * ∑ l : C, candidateSubmatrix M i l * (candidateSubmatrix M ^ k) l j) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
      _ = t ^ (k + 1) * (candidateSubmatrix M * candidateSubmatrix M ^ k) i j := by
          rw [pow_succ', ← mul_assoc, Matrix.mul_apply]
      _ = t ^ (k + 1) * (candidateSubmatrix M ^ (k + 1)) i j := by rw [← pow_succ']
  rw [hshift, (summable_neumann_entry hM ht i j).tsum_eq_zero_add]
  simp [pow_zero]

private lemma trace_neumannInv_mul [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    {t : ℝ} (ht : |t| < 1) :
    Matrix.trace (neumannInv M t * candidateSubmatrix M) =
      ∑' k : ℕ, t ^ k * Matrix.trace (candidateSubmatrix M ^ (k + 1)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, neumannInv, Matrix.of_apply]
  have hsum : ∀ i l : C,
      Summable fun k : ℕ => (t ^ k * (candidateSubmatrix M ^ k) i l) * candidateSubmatrix M l i :=
    fun i l => (summable_neumann_entry hM ht i l).mul_right (candidateSubmatrix M l i)
  have hmul : ∀ i l : C,
      (∑' k : ℕ, t ^ k * (candidateSubmatrix M ^ k) i l) * candidateSubmatrix M l i =
        ∑' k : ℕ, (t ^ k * (candidateSubmatrix M ^ k) i l) * candidateSubmatrix M l i :=
    fun i l => ((summable_neumann_entry hM ht i l).tsum_mul_right (candidateSubmatrix M l i)).symm
  simp_rw [hmul]
  have hinner : ∀ i : C,
      (∑ l : C, ∑' k : ℕ, (t ^ k * (candidateSubmatrix M ^ k) i l) * candidateSubmatrix M l i) =
        ∑' k : ℕ, ∑ l : C, (t ^ k * (candidateSubmatrix M ^ k) i l) * candidateSubmatrix M l i :=
    fun i => (Summable.tsum_finsetSum fun l _ => hsum i l).symm
  simp_rw [hinner]
  rw [← Summable.tsum_finsetSum fun i _ => summable_sum fun l _ => hsum i l]
  refine tsum_congr fun k => ?_
  calc
    ∑ i : C, ∑ l : C, (t ^ k * (candidateSubmatrix M ^ k) i l) * candidateSubmatrix M l i
      = t ^ k * ∑ i : C, ∑ l : C, (candidateSubmatrix M ^ k) i l * candidateSubmatrix M l i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = t ^ k * ∑ i : C, (candidateSubmatrix M ^ k * candidateSubmatrix M) i i := by
        simp [Matrix.mul_apply]
    _ = t ^ k * Matrix.trace (candidateSubmatrix M ^ (k + 1)) := by
        rw [← pow_succ]; rfl

private lemma hasDerivAt_det_one_add_smul [Fintype C] [DecidableEq C] (N : Matrix C C ℝ) :
    HasDerivAt (fun h : ℝ => Matrix.det (1 + h • N)) (Matrix.trace N) 0 := by
  let Q : Polynomial ℝ :=
    (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • N.map Polynomial.C)).divX.divX
  have hfun : (fun h : ℝ => Matrix.det (1 + h • N)) =
      fun h : ℝ => 1 + Matrix.trace N * h + Q.eval h * h ^ 2 := by
    funext h
    exact Matrix.det_one_add_smul h N
  rw [hfun]
  have h1 : HasDerivAt (fun h : ℝ => 1 + Matrix.trace N * h) (Matrix.trace N) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Matrix.trace N)).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun h : ℝ => Q.eval h * h ^ 2) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous fun x : ℝ => Q.eval x := Q.continuous
    have hlim : Filter.Tendsto (fun h : ℝ => Q.eval h * h) (nhds 0) (nhds (Q.eval 0 * 0)) :=
      (hcont.tendsto 0).mul Filter.tendsto_id
    rw [mul_zero] at hlim
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h ≠ 0 := hh
    simp only [smul_eq_mul, zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    field_simp [hh']
  have hadd := h1.add h2
  have hadd' : HasDerivAt (fun h : ℝ => 1 + Matrix.trace N * h + Q.eval h * h ^ 2)
      (Matrix.trace N + 0) 0 := hadd
  rwa [add_zero] at hadd'

private lemma hasDerivAt_det_one_sub_smul [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun s : ℝ => Matrix.det (1 - s • candidateSubmatrix M))
      (-Matrix.det (1 - t • candidateSubmatrix M) *
        Matrix.trace (neumannInv M t * candidateSubmatrix M)) t := by
  let A := candidateSubmatrix M
  let U := neumannInv M t
  have hinv : (1 - t • A) * U = 1 := one_sub_smul_mul_neumannInv hM ht
  have hsplit : ∀ s : ℝ,
      Matrix.det (1 - s • A) =
        Matrix.det (1 - t • A) * Matrix.det (1 + (s - t) • (-(U * A))) := by
    intro s
    have hmat : 1 - s • A = (1 - t • A) * (1 + (s - t) • (-(U * A))) := by
      symm
      calc
        (1 - t • A) * (1 + (s - t) • (-(U * A)))
          = (1 - t • A) * 1 + (s - t) • ((1 - t • A) * (-(U * A))) := by
            rw [mul_add, Algebra.mul_smul_comm]
        _ = (1 - t • A) - (s - t) • (((1 - t • A) * U) * A) := by
            rw [mul_one, mul_neg, smul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
        _ = (1 - t • A) - (s - t) • A := by rw [hinv, Matrix.one_mul]
        _ = 1 - s • A := by
            ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
    rw [hmat, Matrix.det_mul]
  have h0 : HasDerivAt (fun h : ℝ => Matrix.det (1 + h • (-(U * A))))
      (Matrix.trace (-(U * A))) 0 :=
    hasDerivAt_det_one_add_smul (-(U * A))
  have hsub_t : HasDerivAt (fun s : ℝ => s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hcomp0 : HasDerivAt ((fun h : ℝ => Matrix.det (1 + h • (-(U * A)))) ∘ fun s : ℝ => s - t)
      (Matrix.trace (-(U * A)) * 1) t :=
    HasDerivAt.comp t (by simpa [sub_self] using h0) hsub_t
  rw [mul_one] at hcomp0
  have hmul := hcomp0.const_mul (Matrix.det (1 - t • A))
  have hfun : (fun s : ℝ => Matrix.det (1 - t • A) *
      ((fun h : ℝ => Matrix.det (1 + h • (-(U * A)))) ∘ fun s : ℝ => s - t) s) =
      fun s : ℝ => Matrix.det (1 - s • candidateSubmatrix M) :=
    funext fun s => (hsplit s).symm
  rw [hfun, Matrix.trace_neg] at hmul
  have hval : Matrix.det (1 - t • A) * -(U * A).trace =
      -Matrix.det (1 - t • candidateSubmatrix M) *
        Matrix.trace (neumannInv M t * candidateSubmatrix M) := by
    dsimp only [A, U]
    ring
  rwa [hval] at hmul

/-- For `0 ≤ α < 1` and any row-stochastic matrix `M`, `det(I - α M̂) > 0`. -/
theorem det_one_sub_smul_candidateSubmatrix_pos [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    0 < Matrix.det (1 - α • candidateSubmatrix M) := by
  let d : ℝ → ℝ := fun t => Matrix.det (1 - t • candidateSubmatrix M)
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) α, d t ≠ 0 := by
    intro t ht
    have habs : |t| < 1 := by
      rw [abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hα1
    have hinv : (1 - t • candidateSubmatrix M) * neumannInv M t = 1 :=
      one_sub_smul_mul_neumannInv hM habs
    intro hd0
    dsimp only [d] at hd0
    have hdet1 := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one, hd0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  have hcont : ContinuousOn d (Set.Icc (0 : ℝ) α) := by
    intro t ht
    have habs : |t| < 1 := by
      rw [abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hα1
    exact (hasDerivAt_det_one_sub_smul hM habs).continuousAt.continuousWithinAt
  by_contra! hle
  have hd0 : d 0 = 1 := by simp [d]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (d α) (d 0) := ⟨hle, by linarith⟩
  obtain ⟨s, hs, hds⟩ := intermediate_value_Icc' hα0 hcont h0_mem
  exact hne s hs hds

/-- **Definition `D:cyclicity` (determinant identity)** (Section 4.2): for `0 ≤ α < 1` and any
row-stochastic matrix `M`, `cycl(M, α) = -log det(I - α M̂)`. -/
theorem cyclicity_eq_neg_log_det [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    cyclicity M α = -Real.log (Matrix.det (1 - α • candidateSubmatrix M)) := by
  let r : ℝ := (α + 1) / 2
  have hr : r = (α + 1) / 2 := rfl
  have hr0 : 0 < r := by linarith
  have hαr : α < r := by linarith
  have hr1 : r < 1 := by linarith
  let f : ℝ → ℝ := fun t => -Real.log (Matrix.det (1 - t • candidateSubmatrix M))
  let g : ℝ → ℝ := fun t => cyclicity M t
  have hf_deriv : ∀ t ∈ Set.Ioo (-r) r,
      HasDerivAt f (∑' k : ℕ, t ^ k * Matrix.trace (candidateSubmatrix M ^ (k + 1))) t := by
    intro t ht
    rw [Set.mem_Ioo] at ht
    have habs : |t| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hdet_ne : Matrix.det (1 - t • candidateSubmatrix M) ≠ 0 := by
      have hinv := one_sub_smul_mul_neumannInv hM habs
      intro hd0
      have hdet1 := congrArg Matrix.det hinv
      rw [Matrix.det_mul, Matrix.det_one, hd0, zero_mul] at hdet1
      exact zero_ne_one hdet1
    have hlog := ((hasDerivAt_det_one_sub_smul hM habs).log hdet_ne).neg
    have hval : -((-Matrix.det (1 - t • candidateSubmatrix M) *
        Matrix.trace (neumannInv M t * candidateSubmatrix M)) /
          Matrix.det (1 - t • candidateSubmatrix M)) =
        ∑' k : ℕ, t ^ k * Matrix.trace (candidateSubmatrix M ^ (k + 1)) := by
      rw [← trace_neumannInv_mul hM habs]
      field_simp [hdet_ne]
    rwa [hval] at hlog
  have hg_deriv : ∀ t ∈ Set.Ioo (-r) r,
      HasDerivAt g (∑' k : ℕ, t ^ k * Matrix.trace (candidateSubmatrix M ^ (k + 1))) t := by
    intro t ht
    have hu : Summable fun k : ℕ => r ^ k * (Fintype.card C : ℝ) :=
      (summable_geometric_of_lt_one hr0.le hr1).mul_right (Fintype.card C : ℝ)
    have hg_term : ∀ (k : ℕ) (y : ℝ), y ∈ Set.Ioo (-r) r →
        HasDerivAt
          (fun z : ℝ =>
            (z ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Matrix.trace (candidateSubmatrix M ^ (k + 1)))
          (y ^ k * Matrix.trace (candidateSubmatrix M ^ (k + 1))) y := by
      intro k y _
      have hpow : HasDerivAt (fun z : ℝ => z ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * y ^ k) y := hasDerivAt_pow (k + 1) y
      have hdiv := hpow.div_const ((k + 1 : ℕ) : ℝ)
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hsimpl : (((k + 1 : ℕ) : ℝ) * y ^ k) / ((k + 1 : ℕ) : ℝ) = y ^ k :=
        mul_div_cancel_left₀ _ hne
      rw [hsimpl] at hdiv
      exact hdiv.mul_const (Matrix.trace (candidateSubmatrix M ^ (k + 1)))
    have hbound : ∀ (k : ℕ) (y : ℝ), y ∈ Set.Ioo (-r) r →
        ‖y ^ k * Matrix.trace (candidateSubmatrix M ^ (k + 1))‖ ≤
          r ^ k * (Fintype.card C : ℝ) := by
      intro k y hy
      rw [Set.mem_Ioo] at hy
      have hy_abs : |y| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (trace_candidateSubmatrix_pow_nonneg hM (k + 1))]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy_abs k)
        (trace_candidateSubmatrix_pow_le_card hM (k + 1))
        (trace_candidateSubmatrix_pow_nonneg hM (k + 1)) (by positivity)
    exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg_term hbound
      ⟨by linarith, hr0⟩ (by simp) ht
  let h : ℝ → ℝ := fun t => f t - g t
  have hdiff : DifferentiableOn ℝ h (Set.Ioo (-r) r) := fun t ht =>
    ((hf_deriv t ht).sub (hg_deriv t ht)).differentiableAt.differentiableWithinAt
  have hderiv0 : (Set.Ioo (-r) r).EqOn (deriv h) 0 := by
    intro t ht
    have hsub := (hf_deriv t ht).sub (hg_deriv t ht)
    have hzero :
        (∑' k : ℕ, t ^ k * Matrix.trace (candidateSubmatrix M ^ (k + 1))) -
          (∑' k : ℕ, t ^ k * Matrix.trace (candidateSubmatrix M ^ (k + 1))) = 0 := sub_self _
    rw [hzero] at hsub
    exact hsub.deriv
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hderiv0
    (⟨by linarith, hαr⟩ : α ∈ Set.Ioo (-r) r) (⟨by linarith, hr0⟩ : (0 : ℝ) ∈ Set.Ioo (-r) r)
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g, cyclicity]
  have hconst' : f α - g α = f 0 - g 0 := hconst
  rw [hf0, hg0, sub_zero] at hconst'
  exact (sub_eq_zero.mp hconst').symm

private lemma exists_walk_of_pow_pos [Fintype C] [DecidableEq C]
    {A : Matrix C C ℝ} (hnonneg : ∀ i j : C, 0 ≤ A i j) :
    ∀ (m : ℕ) (u v : C), 0 < (A ^ m) u v →
      ∃ w : Fin (m + 1) → C, w 0 = u ∧ w ⟨m, Nat.lt_succ_self m⟩ = v ∧
        ∀ t : Fin m, 0 < A (w t.castSucc) (w t.succ)
  | 0, u, v, hpos => by
    have huv : u = v := by
      by_contra hne
      simp only [pow_zero, Matrix.one_apply, hne, ↓reduceIte, lt_self_iff_false] at hpos
    subst huv
    refine ⟨fun _ => u, rfl, rfl, fun t => Fin.elim0 t⟩
  | m + 1, u, v, hpos => by
    rw [pow_succ, Matrix.mul_apply] at hpos
    have hterm_nonneg : ∀ x ∈ (Finset.univ : Finset C), 0 ≤ (A ^ m) u x * A x v :=
      fun x _ => mul_nonneg (Matrix.pow_apply_nonneg hnonneg m u x) (hnonneg x v)
    obtain ⟨x, _, hx⟩ := (Finset.sum_pos_iff_of_nonneg hterm_nonneg).mp hpos
    have hAm_nonneg : 0 ≤ (A ^ m) u x := Matrix.pow_apply_nonneg hnonneg m u x
    have hA_nonneg : 0 ≤ A x v := hnonneg x v
    have hAm_pos : 0 < (A ^ m) u x := by
      by_contra! hle
      have h0 : (A ^ m) u x = 0 := le_antisymm hle hAm_nonneg
      simp [h0] at hx
    have hA_pos : 0 < A x v := by
      by_contra! hle
      have h0 : A x v = 0 := le_antisymm hle hA_nonneg
      simp [h0] at hx
    obtain ⟨w, hw0, hwm, hwstep⟩ := exists_walk_of_pow_pos hnonneg m u x hAm_pos
    refine ⟨Fin.snoc w v, ?_, ?_, ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact hw0
    · exact Fin.snoc_last _ _
    · intro t
      refine Fin.lastCases ?_ ?_ t
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        exact hwm ▸ hA_pos
      · intro s
        rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hwstep s

private lemma hasCandidateCycle_of_walk_dup {M : Matrix (Option C) (Option C) ℝ}
    {n : ℕ} (w : Fin (n + 1) → C)
    (hw : ∀ t : Fin n, 0 < M (some (w t.castSucc)) (some (w t.succ)))
    {a b : Fin (n + 1)} (hab : a < b) (hwab : w a = w b) :
    HasCandidateCycle M := by
  have hab_nat : a.1 < b.1 := hab
  let d : ℕ := b.1 - a.1 - 1
  have hd_eq : a.1 + (d + 1) = b.1 := by omega
  let γ : Fin (d + 1) → C := fun t => w ⟨a.1 + t.1, by omega⟩
  rw [hasCandidateCycle_iff]
  refine ⟨w a, ?_⟩
  rw [hasCandidateCycleThrough_iff]
  refine ⟨d, γ, rfl, fun t => ?_, ?_⟩
  · have hstep := hw ⟨a.1 + t.1, by omega⟩
    exact hstep
  · have hsucc_eq : (⟨a.1 + d, by omega⟩ : Fin n).succ = b := by
      ext
      dsimp [Fin.succ]
      omega
    have hstep := hw ⟨a.1 + d, by omega⟩
    rw [hsucc_eq, ← hwab] at hstep
    exact hstep

/-- If `M` is acyclic (`IsAcyclicMatrix M`), then `M̂ ^ m = 0` where `m = Fintype.card C`. -/
theorem candidateSubmatrix_pow_card_eq_zero_of_isAcyclic [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hnonneg : ∀ i j : C, 0 ≤ M (some i) (some j))
    (hacyc : IsAcyclicMatrix M) :
    candidateSubmatrix M ^ Fintype.card C = 0 := by
  rw [isAcyclicMatrix_iff] at hacyc
  ext u v
  rw [Matrix.zero_apply]
  have hge : 0 ≤ (candidateSubmatrix M ^ Fintype.card C) u v :=
    Matrix.pow_apply_nonneg hnonneg (Fintype.card C) u v
  refine le_antisymm ?_ hge
  by_contra! hpos
  obtain ⟨w, _, _, hwstep⟩ := exists_walk_of_pow_pos hnonneg (Fintype.card C) u v hpos
  have hcard : Fintype.card C < Fintype.card (Fin (Fintype.card C + 1)) := by simp
  obtain ⟨a, b, hne, hwab⟩ := Fintype.exists_ne_map_eq_of_card_lt w hcard
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hacyc (hasCandidateCycle_of_walk_dup w hwstep hab hwab)
  · exact hne rfl
  · exact hacyc (hasCandidateCycle_of_walk_dup w hwstep hba hwab.symm)

/-- **Cyclicity vanishes iff acyclic** (Section 4.2, L438): for `0 < α < 1` and any row-stochastic
matrix `M`, `cycl(M, α) = 0` if and only if `M` is acyclic. -/
theorem cyclicity_eq_zero_iff_isAcyclic [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    cyclicity M α = 0 ↔ IsAcyclicMatrix M := by
  constructor
  · intro hcyc
    rw [isAcyclicMatrix_iff]
    intro hnot
    rw [hasCandidateCycle_iff] at hnot
    obtain ⟨i, hcyci⟩ := hnot
    rw [hasCandidateCycleThrough_iff] at hcyci
    obtain ⟨k, γ, hγ0, hγstep, hγclose⟩ := hcyci
    have hwalk : ∀ m (hm : m ≤ k),
        0 < (candidateSubmatrix M ^ m) i (γ ⟨m, Nat.lt_succ_of_le hm⟩) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [pow_zero, ← hγ0]
        simp [Matrix.one_apply]
      | succ m ih =>
        intro hm
        have hm' : m ≤ k := Nat.le_of_succ_le hm
        have hprev := ih hm'
        have hstep : 0 < candidateSubmatrix M
            (γ ⟨m, Nat.lt_succ_of_le hm'⟩) (γ ⟨m + 1, Nat.lt_succ_of_le hm⟩) :=
          hγstep ⟨m, hm⟩
        rw [pow_succ, Matrix.mul_apply]
        have hterm_nonneg : ∀ x ∈ (Finset.univ : Finset C),
            0 ≤ (candidateSubmatrix M ^ m) i x *
              candidateSubmatrix M x (γ ⟨m + 1, Nat.lt_succ_of_le hm⟩) :=
          fun x _ => mul_nonneg ((candidateSubmatrix_pow_bounds hM m).1 i x)
            (candidateSubmatrix_nonneg hM x _)
        exact (Finset.sum_pos_iff_of_nonneg hterm_nonneg).mpr
          ⟨γ ⟨m, Nat.lt_succ_of_le hm'⟩, Finset.mem_univ _, mul_pos hprev hstep⟩
    have hk_pos := hwalk k le_rfl
    have hloop : 0 < (candidateSubmatrix M ^ (k + 1)) i i := by
      rw [pow_succ, Matrix.mul_apply]
      have hterm_nonneg : ∀ x ∈ (Finset.univ : Finset C),
          0 ≤ (candidateSubmatrix M ^ k) i x * candidateSubmatrix M x i :=
        fun x _ => mul_nonneg ((candidateSubmatrix_pow_bounds hM k).1 i x)
          (candidateSubmatrix_nonneg hM x i)
      have hclose' : 0 < candidateSubmatrix M (γ ⟨k, Nat.lt_succ_self k⟩) i := by
        simpa [hγ0] using hγclose
      exact (Finset.sum_pos_iff_of_nonneg hterm_nonneg).mpr
        ⟨γ ⟨k, Nat.lt_succ_self k⟩, Finset.mem_univ _, mul_pos hk_pos hclose'⟩
    have htr_pos : 0 < Matrix.trace (candidateSubmatrix M ^ (k + 1)) := by
      have hdiag_nonneg : ∀ u ∈ (Finset.univ : Finset C),
          0 ≤ (candidateSubmatrix M ^ (k + 1)) u u :=
        fun u _ => (candidateSubmatrix_pow_bounds hM (k + 1)).1 u u
      exact (Finset.sum_pos_iff_of_nonneg hdiag_nonneg).mpr ⟨i, Finset.mem_univ i, hloop⟩
    have hterm_pos :
        0 < (α ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
          Matrix.trace (candidateSubmatrix M ^ (k + 1)) :=
      mul_pos (by positivity) htr_pos
    have hsum_pos : 0 < cyclicity M α :=
      (summable_cyclicity_series hM hα0.le hα1).tsum_pos
        (fun n => mul_nonneg (by positivity) (trace_candidateSubmatrix_pow_nonneg hM (n + 1)))
        k hterm_pos
    linarith
  · intro hacyc
    rw [isAcyclicMatrix_iff] at hacyc
    have hterm_zero : ∀ k : ℕ,
        (α ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
          Matrix.trace (candidateSubmatrix M ^ (k + 1)) = 0 := by
      intro k
      suffices htr : Matrix.trace (candidateSubmatrix M ^ (k + 1)) = 0 by simp [htr]
      refine le_antisymm ?_ (trace_candidateSubmatrix_pow_nonneg hM (k + 1))
      by_contra! htr_pos
      have hdiag_nonneg : ∀ u ∈ (Finset.univ : Finset C),
          0 ≤ (candidateSubmatrix M ^ (k + 1)) u u :=
        fun u _ => (candidateSubmatrix_pow_bounds hM (k + 1)).1 u u
      obtain ⟨u, _, hu_pos⟩ := (Finset.sum_pos_iff_of_nonneg hdiag_nonneg).mp htr_pos
      obtain ⟨w, hw0, hwk, hwstep⟩ :=
        exists_walk_of_pow_pos (candidateSubmatrix_nonneg hM) (k + 1) u u hu_pos
      have hab : (0 : Fin (k + 2)) < ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ :=
        Fin.mk_lt_mk.mpr (Nat.succ_pos k)
      exact hacyc (hasCandidateCycle_of_walk_dup w hwstep hab (hw0.trans hwk.symm))
    rw [cyclicity]
    simp_rw [hterm_zero, tsum_zero]

private lemma adj_implies_transGen_rel {C : Type*} (rel : C → C → Prop)
    (l : List C) (hl : l.Pairwise rel) :
    ∀ {u v : C}, (∃ l₁ l₂, l = l₁ ++ u :: v :: l₂) → rel u v := by
  rintro u v ⟨l₁, l₂, h_eq⟩
  rw [h_eq, List.pairwise_append] at hl
  have h1 := (List.pairwise_cons.mp hl.2.1).1 v (List.mem_cons_self ..)
  exact h1

private lemma transGen_of_hasCandidateCycle {M : Matrix (Option C) (Option C) ℝ}
    {edge : C → C → Prop} (hedge : ∀ i j : C, edge i j ↔ 0 < M (some i) (some j))
    (hcyc : HasCandidateCycle M) :
    ∃ x : C, Relation.TransGen edge x x := by
  rw [hasCandidateCycle_iff] at hcyc
  obtain ⟨i, hcyci⟩ := hcyc
  rw [hasCandidateCycleThrough_iff] at hcyci
  obtain ⟨k, γ, _, hγstep, hγclose⟩ := hcyci
  have hreach : ∀ m (hm : m ≤ k),
      Relation.ReflTransGen edge (γ 0) (γ ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      have hprev := ih hm'
      have hstep : edge (γ ⟨m, Nat.lt_succ_of_le hm'⟩) (γ ⟨m + 1, Nat.lt_succ_of_le hm⟩) :=
        (hedge _ _).mpr (hγstep ⟨m, hm⟩)
      exact Relation.ReflTransGen.tail hprev hstep
  have hlast : Relation.ReflTransGen edge (γ 0) (γ ⟨k, Nat.lt_succ_self k⟩) :=
    hreach k le_rfl
  have hclose' : edge (γ ⟨k, Nat.lt_succ_self k⟩) (γ 0) :=
    (hedge _ _).mpr hγclose
  exact ⟨γ 0, Relation.TransGen.tail' hlast hclose'⟩

private lemma hasCandidateCycle_of_transGen_self {M : Matrix (Option C) (Option C) ℝ}
    {edge : C → C → Prop} (hedge : ∀ i j : C, edge i j ↔ 0 < M (some i) (some j))
    {x : C} (hx : Relation.TransGen edge x x) :
    HasCandidateCycle M := by
  have hex : ∀ u v : C, Relation.TransGen edge u v →
      ∃ (k : ℕ) (γ : Fin (k + 1) → C),
        γ 0 = u ∧ γ ⟨k, Nat.lt_succ_self k⟩ = v ∧
        ∀ t : Fin k, 0 < M (some (γ t.castSucc)) (some (γ t.succ)) := by
    intro u v huv
    induction huv using Relation.TransGen.head_induction_on with
    | @single a ha =>
      refine ⟨1, ![a, v], rfl, rfl, fun t => ?_⟩
      fin_cases t
      exact (hedge a v).mp ha
    | @head a b h_ab hbc ih =>
      obtain ⟨k, γ, hγ0, hγk, hγstep⟩ := ih
      refine ⟨k + 1, Fin.cons a γ, rfl, ?_, fun t => ?_⟩
      · rw [show (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) =
          Fin.succ ⟨k, Nat.lt_succ_self k⟩ from rfl, Fin.cons_succ]
        exact hγk
      · refine Fin.cases ?_ ?_ t
        · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one]
          rw [hγ0]
          exact (hedge a b).mp h_ab
        · intro s
          simp only [Fin.castSucc_succ, Fin.cons_succ]
          exact hγstep s
  cases hx with
  | single hx1 =>
    rw [hasCandidateCycle_iff]
    refine ⟨x, ?_⟩
    rw [hasCandidateCycleThrough_iff]
    exact ⟨0, fun _ => x, rfl, fun t => Fin.elim0 t, (hedge x x).mp hx1⟩
  | tail hxb hbx =>
    obtain ⟨k, γ, hγ0, hγk, hγstep⟩ := hex x _ hxb
    rw [hasCandidateCycle_iff]
    refine ⟨x, ?_⟩
    rw [hasCandidateCycleThrough_iff]
    refine ⟨k, γ, hγ0, hγstep, ?_⟩
    rw [hγ0, hγk]
    exact (hedge _ x).mp hbx

private lemma list_pairwise_of_isChain {α : Type*} {r : α → α → Prop}
    (htrans : ∀ a b c : α, r a b → r b c → r a c) :
    ∀ {l : List α}, l.IsChain r → l.Pairwise r
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton r a
  | a :: b :: t, hc => by
    have hbc : (b :: t).IsChain r := (List.isChain_cons_cons.mp hc).2
    have hab : r a b := (List.isChain_cons_cons.mp hc).1
    have hpair : (b :: t).Pairwise r := list_pairwise_of_isChain htrans hbc
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hpair⟩
    rcases List.mem_cons.mp hz with rfl | hzt
    · exact hab
    · exact htrans a b z hab ((List.pairwise_cons.mp hpair).1 z hzt)

private lemma list_isChain_imp {α : Type*} {r s : α → α → Prop} (hrs : ∀ a b, r a b → s a b) :
    ∀ {l : List α}, l.IsChain r → l.IsChain s
  | [], _ => List.IsChain.nil
  | [a], _ => List.IsChain.singleton a
  | a :: b :: _, hc =>
    List.isChain_cons_cons.mpr ⟨hrs a b (List.isChain_cons_cons.mp hc).1,
      list_isChain_imp hrs (List.isChain_cons_cons.mp hc).2⟩

private lemma list_pairwise_imp {α : Type*} {r s : α → α → Prop} (hrs : ∀ a b, r a b → s a b) :
    ∀ {l : List α}, l.Pairwise r → l.Pairwise s
  | [], _ => List.Pairwise.nil
  | a :: t, hp => by
    have h1 := List.pairwise_cons.mp hp
    exact List.pairwise_cons.mpr ⟨fun z hz => hrs a z (h1.1 z hz), list_pairwise_imp hrs h1.2⟩

private lemma list_pairwise_and_pair {α : Type*} {r s : α → α → Prop} {l : List α}
    (hr : l.Pairwise r) (hs : l.Pairwise s) : l.Pairwise (fun a b => r a b ∧ s a b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    have hr' := List.pairwise_cons.mp hr
    have hs' := List.pairwise_cons.mp hs
    exact List.pairwise_cons.mpr ⟨fun z hz => ⟨hr'.1 z hz, hs'.1 z hz⟩, ih hr'.2 hs'.2⟩

private lemma transGen_comp_reflTransGen {α : Type*} {r : α → α → Prop} {a b c : α}
    (hab : Relation.TransGen r a b) (hbc : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction hbc with
  | refl => exact hab
  | tail _ hxy ih => exact Relation.TransGen.tail ih hxy

/-- **Ordered profile characterization** (Section 4.2, L426): a profile `P` is ordered if and
only if its succession matrix `successionMatrix P` is acyclic (`IsAcyclicMatrix`). -/
theorem isOrderedProfile_iff_isAcyclicMatrix [DecidableEq C] (P : Profile C) :
    IsOrderedProfile P ↔ IsAcyclicMatrix (successionMatrix P) := by
  let edge : C → C → Prop := fun i j => 0 < successionMatrix P (some i) (some j)
  have hedge : ∀ i j : C, edge i j ↔ 0 < successionMatrix P (some i) (some j) := fun _ _ => Iff.rfl
  constructor
  · intro hord
    rw [isOrderedProfile_iff] at hord
    obtain ⟨r, hr_sto, hr_ballots⟩ := hord
    rw [isAcyclicMatrix_iff]
    intro hcyc
    obtain ⟨x, hx⟩ := transGen_of_hasCandidateCycle hedge hcyc
    have hedge_le_r : ∀ a b : C, edge a b → r a b := by
      intro a b hab
      have hpos : 0 < pairCount P (some a) (some b) := by
        by_contra h0
        have hcnt0 : pairCount P (some a) (some b) = 0 := Nat.eq_zero_of_not_pos h0
        have hab' : 0 < (pairCount P (some a) (some b) : ℝ) / (mentionCount P a : ℝ) := by
          simpa [edge, successionMatrix_some] using hab
        simp [hcnt0] at hab'
      obtain ⟨σ, hσ, hadj⟩ := (pairCount_pos_iff P (some a) (some b)).mp hpos
      have hex := (hasAdj_some_some_iff σ a b).mp hadj
      exact adj_implies_transGen_rel r σ.1 (hr_ballots σ hσ) hex
    have hrx : r x x := Relation.transGen_minimal hedge_le_r x x hx
    exact hr_sto.irrefl x hrx
  · intro hacyc
    rw [isAcyclicMatrix_iff] at hacyc
    let reach : C → C → Prop := Relation.ReflTransGen edge
    have hpo : IsPartialOrder C reach :=
      { refl := fun _ => Relation.ReflTransGen.refl
        trans := fun _ _ _ h₁ h₂ => Relation.ReflTransGen.trans h₁ h₂
        antisymm := fun a b hab hba => by
          rcases Relation.ReflTransGen.cases_head hab with rfl | ⟨c, hac, hcb⟩
          · rfl
          · exfalso
            have htg_ab : Relation.TransGen edge a b := Relation.TransGen.head' hac hcb
            have htg_aa : Relation.TransGen edge a a := transGen_comp_reflTransGen htg_ab hba
            exact hacyc (hasCandidateCycle_of_transGen_self hedge htg_aa) }
    obtain ⟨s, hs_lin, hrs⟩ := @extend_partialOrder C reach hpo
    let r : C → C → Prop := fun a b => a ≠ b ∧ s a b
    have hr_irrefl : Std.Irrefl r := ⟨fun a ha => ha.1 rfl⟩
    have hr_trans : IsTrans C r :=
      ⟨fun a b c hab hbc =>
        ⟨fun hac => by
          subst hac
          exact hab.1 (hs_lin.antisymm a b hab.2 hbc.2),
         hs_lin.trans a b c hab.2 hbc.2⟩⟩
    have hr_trich : Std.Trichotomous r :=
      ⟨fun a b hnab hnba => by
        by_contra hne
        rcases hs_lin.total a b with hsab | hsba
        · exact hnab ⟨hne, hsab⟩
        · exact hnba ⟨fun hba => hne hba.symm, hsba⟩⟩
    have hr_sto : IsStrictTotalOrder C r :=
      { toTrichotomous := hr_trich
        toIsStrictOrder := { toIrrefl := hr_irrefl, toIsTrans := hr_trans } }
    rw [isOrderedProfile_iff]
    refine ⟨r, hr_sto, fun σ hσ => ?_⟩
    have hchain : σ.1.IsChain edge := by
      have haux : ∀ (l : List C) (p₁ : List C), σ.1 = p₁ ++ l → l.IsChain edge := by
        intro l
        induction l with
        | nil => intro _ _; exact List.IsChain.nil
        | cons u t ih =>
          intro p₁ h_eq
          cases t with
          | nil => exact List.IsChain.singleton u
          | cons v l₂ =>
            have ih' := ih (p₁ ++ [u]) (by simpa [List.append_assoc] using h_eq)
            refine List.IsChain.cons ih' fun w hw => ?_
            have hvw : v = w := by simpa using hw
            subst hvw
            have hadj : HasAdj σ (some u) (some v) :=
              (hasAdj_some_some_iff σ u v).mpr ⟨p₁, l₂, h_eq⟩
            exact (hedge u v).mpr (successionMatrix_pos_of_mem_hasAdj hσ hadj)
      exact haux σ.1 [] rfl
    have hpair_reach : σ.1.Pairwise reach :=
      list_pairwise_of_isChain (fun _ _ _ => Relation.ReflTransGen.trans)
        (list_isChain_imp (fun _ _ h => Relation.ReflTransGen.single h) hchain)
    have hpair_s : σ.1.Pairwise s := list_pairwise_imp (fun a b hab => hrs a b hab) hpair_reach
    exact list_pairwise_and_pair σ.2.1 hpair_s

end Cyclicity

end Papers.arxiv_2610_33035

end
