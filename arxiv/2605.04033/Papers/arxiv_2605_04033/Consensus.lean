module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melki Bino, "Probabilistic-bit Guided CDCL
   for SAT Solving using Ising Consensus Assumptions", arXiv:2605.04033,
   https://arxiv.org/abs/2605.04033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04033.IsingEnergy
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Top-k Consensus Scoring, Quality-Weighted Magnetization, and Suitability Gate

Formalizes the replica ranking, top-`k` agreement score, quality-weighted magnetization,
top-`H` consensus assumption selection, mean absolute weighted magnetization `q_abs`, and
suitability-gate label `y` from Sections 3.2–3.3 of Melki Bino, *"Probabilistic-bit Guided CDCL
for SAT Solving using Ising Consensus Assumptions"* (`arXiv:2605.04033`, `main.tex:533-559`,
`602-649`).

## Main definitions

* `sortedReplicas`, `topKReplicas`: ranking `R` replicas by direct CNF violation count `V(s)`
  and taking the top-`k` lowest-violation subset `𝒯` (`main.tex:528-535`).
* `topAgreementScore`: top-`k` sample agreement score
  `s̄_i^(k) = (1/k) ∑_{r ∈ 𝒯} s_i^(r)` (`main.tex:538`, Eq. 12).
* `rawQualityWeight`, `replicaWeight`, `weightedMagnetization`: quality weights
  `w_r = (1 + V(s^(r)))⁻¹ / ∑_q (1 + V(s^(q)))⁻¹` and weighted magnetization
  `m_i = ∑_r w_r s_i^(r)` (`main.tex:548-552`, Eq. 13).
* `consensusAssumptions`: top-`H` high-agreement literals ranked by `|m_i|` forming `ρ_pbit`
  (`main.tex:554-559`, Eq. 14).
* `meanAbsMagnetization`: mean absolute weighted magnetization `q_abs = (1/n) ∑_i |m_i|`
  (`main.tex:638`, Eq. 17).
* `suitabilityLabel`: binary suitability label `y = 1[1 - C_h/C_p ≥ 0.20 ∧ 1 - P_h/P_p ≥ 0.20]`
  (`main.tex:609-613`, Eq. 16).

## Main results

* `topKReplicas_card`, `topKReplicas_optimal`: `𝒯` has cardinality `min k R` and contains the
  lowest-violation replicas.
* `abs_topAgreementScore_le_one`, `abs_topAgreementScore_eq_one_iff`: `|s̄_i^(k)| = 1` iff all
  top-`k` replicas assign the exact same Boolean value to variable `i` (`main.tex:540-542`).
* `replicaWeight_pos`, `sum_replicaWeight_eq_one`, `replicaWeight_lt_iff`: quality weights form
  a strictly positive probability distribution giving strictly larger influence to replicas with
  fewer violated CNF clauses (`main.tex:553`).
* `abs_weightedMagnetization_le_one`, `abs_weightedMagnetization_eq_one_iff`: `|m_i| ≤ 1` with
  equality iff all `R` replicas agree on variable `i`.
* `consensusAssumptions_length_le`, `consensusAssumptions_nodup_vars`,
  `consensusAssumptions_agrees_topK`, `consensusAssumptions_no_contradiction`: `ρ_pbit` has at
  most `H` literals over distinct variables, agrees with every top-`k` replica, and is
  contradiction-free.
* `meanAbsMagnetization_nonneg`, `meanAbsMagnetization_le_one`,
  `meanAbsMagnetization_eq_one_iff`: `q_abs ∈ [0, 1]` with `q_abs = 1` iff all replicas collapse
  to a single assignment.
* `suitabilityLabel_eq_true_iff`, `suitabilityLabel_anti`: equivalent `≤ (4/5)` threshold
  characterization and monotonicity of the suitability gate label.
-/

public section

namespace Papers.arxiv_2605_04033

open Cslib.Logic.PL
open scoped BigOperators

/-! ### Top-k replica ranking by direct CNF violation count (`main.tex:528-535`) -/

/-- Replicas in `Fin R` sorted in non-decreasing order of direct CNF violation count `V(s^(r))`.
-/
@[expose] def sortedReplicas {V : Type*} {R : ℕ} (φ : CNF V)
    (samples : Fin R → (V → Bool)) : List (Fin R) :=
  (List.finRange R).mergeSort fun r₁ r₂ ↦
    decide (totalViolation (samples r₁) φ ≤ totalViolation (samples r₂) φ)

/-- The top-`k` replicas `𝒯` with smallest direct CNF violation counts (`main.tex:534-535`). -/
@[expose] def topKReplicas {V : Type*} {R : ℕ} (φ : CNF V)
    (samples : Fin R → (V → Bool)) (k : ℕ) : Finset (Fin R) :=
  ((sortedReplicas φ samples).take k).toFinset

/-- `sortedReplicas` is a permutation of `List.finRange R`. -/
theorem sortedReplicas_perm {V : Type*} {R : ℕ} (φ : CNF V) (samples : Fin R → (V → Bool)) :
    (sortedReplicas φ samples).Perm (List.finRange R) :=
  List.mergeSort_perm _ _

/-- `sortedReplicas` has no duplicate replica indices. -/
theorem sortedReplicas_nodup {V : Type*} {R : ℕ} (φ : CNF V) (samples : Fin R → (V → Bool)) :
    (sortedReplicas φ samples).Nodup :=
  (sortedReplicas_perm φ samples).nodup_iff.mpr (List.nodup_finRange R)

/-- `sortedReplicas` has length `R`. -/
@[simp] theorem sortedReplicas_length {V : Type*} {R : ℕ} (φ : CNF V)
    (samples : Fin R → (V → Bool)) :
    (sortedReplicas φ samples).length = R := by
  rw [(sortedReplicas_perm φ samples).length_eq, List.length_finRange]

/-- `sortedReplicas` is pairwise ordered by non-decreasing direct violation count `V(s^(r))`. -/
theorem sortedReplicas_pairwise {V : Type*} {R : ℕ} (φ : CNF V)
    (samples : Fin R → (V → Bool)) :
    (sortedReplicas φ samples).Pairwise fun r₁ r₂ ↦
      totalViolation (samples r₁) φ ≤ totalViolation (samples r₂) φ := by
  have hp := List.pairwise_mergeSort
    (le := fun r₁ r₂ : Fin R ↦
      decide (totalViolation (samples r₁) φ ≤ totalViolation (samples r₂) φ))
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (fun a b ↦ by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact le_total _ _)
    (List.finRange R)
  exact hp.imp fun h ↦ decide_eq_true_eq.mp h

/-- The top-`k` replica set `𝒯` has cardinality `min k R`. -/
theorem topKReplicas_card {V : Type*} {R : ℕ} (φ : CNF V)
    (samples : Fin R → (V → Bool)) (k : ℕ) :
    (topKReplicas φ samples k).card = min k R := by
  unfold topKReplicas
  rw [List.toFinset_card_of_nodup ((sortedReplicas_nodup φ samples).take),
    List.length_take, sortedReplicas_length]

/-- For `0 < k` and `0 < R`, the top-`k` replica set `𝒯` is nonempty. -/
theorem topKReplicas_nonempty {V : Type*} {R : ℕ} (φ : CNF V)
    (samples : Fin R → (V → Bool)) {k : ℕ} (hk : 0 < k) (hR : 0 < R) :
    (topKReplicas φ samples k).Nonempty := by
  rw [← Finset.card_pos, topKReplicas_card]
  exact lt_min hk hR

/-- Optimality of `topKReplicas`: every replica inside `𝒯` has violation count at most that of
every replica outside `𝒯`. -/
theorem topKReplicas_optimal {V : Type*} {R : ℕ} (φ : CNF V)
    (samples : Fin R → (V → Bool)) (k : ℕ) {r₁ r₂ : Fin R}
    (hr₁ : r₁ ∈ topKReplicas φ samples k) (hr₂ : r₂ ∉ topKReplicas φ samples k) :
    totalViolation (samples r₁) φ ≤ totalViolation (samples r₂) φ := by
  have hmem₁ : r₁ ∈ (sortedReplicas φ samples).take k := List.mem_toFinset.mp hr₁
  have hmem₂_not : r₂ ∉ (sortedReplicas φ samples).take k := fun h ↦ hr₂ (List.mem_toFinset.mpr h)
  have hmem₂_all : r₂ ∈ sortedReplicas φ samples :=
    (sortedReplicas_perm φ samples).mem_iff.mpr (List.mem_finRange r₂)
  have hsplit := List.take_append_drop k (sortedReplicas φ samples)
  have hmem₂ : r₂ ∈ (sortedReplicas φ samples).drop k := by
    rw [← hsplit, List.mem_append] at hmem₂_all
    exact hmem₂_all.resolve_left hmem₂_not
  have hpw := sortedReplicas_pairwise φ samples
  rw [← hsplit, List.pairwise_append] at hpw
  exact hpw.2.2 r₁ hmem₁ r₂ hmem₂

/-! ### Top-k sample agreement score (`main.tex:535-544`, Eq. 12) -/

/-- Top-sample agreement score `s̄_i^(k) = (1 / |𝒯|) ∑_{r ∈ 𝒯} s_i^(r)` (`main.tex:538`, Eq. 12).
-/
noncomputable def topAgreementScore {V : Type*} {R : ℕ}
    (samples : Fin R → (V → Bool)) (topK : Finset (Fin R)) (i : V) : ℝ :=
  (topK.card : ℝ)⁻¹ * ∑ r ∈ topK, boolToSpin (samples r i)

/-- The top-sample agreement score always lies in `[-1, 1]`. -/
theorem abs_topAgreementScore_le_one {V : Type*} {R : ℕ}
    (samples : Fin R → (V → Bool)) {topK : Finset (Fin R)} (htop : topK.Nonempty) (i : V) :
    |topAgreementScore samples topK i| ≤ 1 := by
  have hpos : (0 : ℝ) < (topK.card : ℝ) := Nat.cast_pos.mpr htop.card_pos
  unfold topAgreementScore
  rw [abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_one]
  calc |∑ r ∈ topK, boolToSpin (samples r i)|
      ≤ ∑ r ∈ topK, |boolToSpin (samples r i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _r ∈ topK, (1 : ℝ) := Finset.sum_congr rfl fun r _ ↦ abs_boolToSpin (samples r i)
    _ = (topK.card : ℝ) := by simp

/-- Helper: a sum of `{-1, +1}` spins over `topK` equals `|topK|` iff all spins are `true`. -/
private theorem sum_boolToSpin_eq_card_iff {V : Type*} {R : ℕ}
    (samples : Fin R → (V → Bool)) (topK : Finset (Fin R)) (i : V) :
    (∑ r ∈ topK, boolToSpin (samples r i)) = (topK.card : ℝ) ↔
      ∀ r ∈ topK, samples r i = true := by
  have hle : ∀ r ∈ topK, boolToSpin (samples r i) ≤ 1 := fun r _ ↦ by
    cases samples r i <;> norm_num
  have hcard : (topK.card : ℝ) = ∑ _r ∈ topK, (1 : ℝ) := by simp
  rw [hcard, Finset.sum_eq_sum_iff_of_le hle]
  refine forall₂_congr fun r _ ↦ ?_
  cases samples r i <;> norm_num

/-- Helper: a sum of `{-1, +1}` spins over `topK` equals `-|topK|` iff all spins are `false`. -/
private theorem sum_boolToSpin_eq_neg_card_iff {V : Type*} {R : ℕ}
    (samples : Fin R → (V → Bool)) (topK : Finset (Fin R)) (i : V) :
    (∑ r ∈ topK, boolToSpin (samples r i)) = -(topK.card : ℝ) ↔
      ∀ r ∈ topK, samples r i = false := by
  have hge : ∀ r ∈ topK, (-1 : ℝ) ≤ boolToSpin (samples r i) := fun r _ ↦ by
    cases samples r i <;> norm_num
  have hcard : -(topK.card : ℝ) = ∑ _r ∈ topK, (-1 : ℝ) := by simp
  rw [hcard, eq_comm, Finset.sum_eq_sum_iff_of_le hge]
  refine forall₂_congr fun r _ ↦ ?_
  cases samples r i <;> norm_num

/-- `s̄_i^(k) = 1` iff every top-`k` replica assigns `true` to variable `i`. -/
theorem topAgreementScore_eq_one_iff {V : Type*} {R : ℕ}
    (samples : Fin R → (V → Bool)) {topK : Finset (Fin R)} (htop : topK.Nonempty) (i : V) :
    topAgreementScore samples topK i = 1 ↔ ∀ r ∈ topK, samples r i = true := by
  have hpos : (0 : ℝ) < (topK.card : ℝ) := Nat.cast_pos.mpr htop.card_pos
  unfold topAgreementScore
  rw [inv_mul_eq_one₀ hpos.ne', eq_comm, sum_boolToSpin_eq_card_iff]

/-- `s̄_i^(k) = -1` iff every top-`k` replica assigns `false` to variable `i`. -/
theorem topAgreementScore_eq_neg_one_iff {V : Type*} {R : ℕ}
    (samples : Fin R → (V → Bool)) {topK : Finset (Fin R)} (htop : topK.Nonempty) (i : V) :
    topAgreementScore samples topK i = -1 ↔ ∀ r ∈ topK, samples r i = false := by
  have hpos : (0 : ℝ) < (topK.card : ℝ) := Nat.cast_pos.mpr htop.card_pos
  unfold topAgreementScore
  have heq : (topK.card : ℝ)⁻¹ * ∑ r ∈ topK, boolToSpin (samples r i) = -1 ↔
      ∑ r ∈ topK, boolToSpin (samples r i) = -(topK.card : ℝ) := by
    constructor
    · intro h
      have := congrArg ((topK.card : ℝ) * ·) h
      field_simp at this
      linarith
    · intro h
      rw [h]
      field_simp
  rw [heq, sum_boolToSpin_eq_neg_card_iff]

/-- Exact characterization of high-agreement candidates (`main.tex:540-542`):
`|s̄_i^(k)| = 1` if and only if all top-`k` replicas assign the same Boolean value to `i`. -/
theorem abs_topAgreementScore_eq_one_iff {V : Type*} {R : ℕ}
    (samples : Fin R → (V → Bool)) {topK : Finset (Fin R)} (htop : topK.Nonempty) (i : V) :
    |topAgreementScore samples topK i| = 1 ↔ ∃ b : Bool, ∀ r ∈ topK, samples r i = b := by
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1),
    topAgreementScore_eq_one_iff samples htop i,
    topAgreementScore_eq_neg_one_iff samples htop i]
  constructor
  · rintro (ht | hf)
    · exact ⟨true, ht⟩
    · exact ⟨false, hf⟩
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inr hb
    · exact Or.inl hb

/-- Pairwise unanimity form of high-agreement candidacy: `|s̄_i^(k)| = 1` iff every pair of
top-`k` replicas agrees on variable `i`. -/
theorem abs_topAgreementScore_eq_one_iff_all_eq {V : Type*} {R : ℕ}
    (samples : Fin R → (V → Bool)) {topK : Finset (Fin R)} (htop : topK.Nonempty) (i : V) :
    |topAgreementScore samples topK i| = 1 ↔
      ∀ r₁ ∈ topK, ∀ r₂ ∈ topK, samples r₁ i = samples r₂ i := by
  rw [abs_topAgreementScore_eq_one_iff samples htop i]
  constructor
  · rintro ⟨b, hb⟩ r₁ hr₁ r₂ hr₂
    rw [hb r₁ hr₁, hb r₂ hr₂]
  · intro hall
    obtain ⟨r₀, hr₀⟩ := htop
    exact ⟨samples r₀ i, fun r hr ↦ hall r hr r₀ hr₀⟩

/-! ### Quality-weighted magnetization (`main.tex:546-554`, Eq. 13) -/

/-- Unnormalized replica quality weight `(1 + V(s))⁻¹` (`main.tex:550`, Eq. 13). -/
noncomputable def rawQualityWeight {V : Type*} (φ : CNF V) (σ : V → Bool) : ℝ :=
  ((1 : ℝ) + (totalViolation σ φ : ℝ))⁻¹

/-- Normalized quality weight `w_r = (1 + V(s^(r)))⁻¹ / ∑_q (1 + V(s^(q)))⁻¹`
(`main.tex:550-551`, Eq. 13). -/
noncomputable def replicaWeight {V : Type*} {R : ℕ} (φ : CNF V)
    (samples : Fin R → (V → Bool)) (r : Fin R) : ℝ :=
  rawQualityWeight φ (samples r) / ∑ q : Fin R, rawQualityWeight φ (samples q)

/-- Quality-weighted magnetization `m_i = ∑_{r=1}^R w_r s_i^(r)` (`main.tex:549`, Eq. 13). -/
noncomputable def weightedMagnetization {V : Type*} {R : ℕ} (φ : CNF V)
    (samples : Fin R → (V → Bool)) (i : V) : ℝ :=
  ∑ r : Fin R, replicaWeight φ samples r * boolToSpin (samples r i)

/-- Every raw quality weight is strictly positive. -/
theorem rawQualityWeight_pos {V : Type*} (φ : CNF V) (σ : V → Bool) :
    0 < rawQualityWeight φ σ := by
  unfold rawQualityWeight
  positivity

/-- Every raw quality weight is at most `1`, with equality iff `σ` satisfies `φ`. -/
theorem rawQualityWeight_le_one {V : Type*} (φ : CNF V) (σ : V → Bool) :
    rawQualityWeight φ σ ≤ 1 := by
  unfold rawQualityWeight
  have h1 : (1 : ℝ) ≤ 1 + (totalViolation σ φ : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (totalViolation σ φ)]
  exact inv_le_one_of_one_le₀ h1

/-- `rawQualityWeight φ σ = 1` iff `σ` satisfies `φ`. -/
theorem rawQualityWeight_eq_one_iff {V : Type*} (φ : CNF V) (σ : V → Bool) :
    rawQualityWeight φ σ = 1 ↔ φ.eval σ = true := by
  unfold rawQualityWeight
  rw [inv_eq_one, add_eq_left, Nat.cast_eq_zero, totalViolation_eq_zero_iff]

/-- Helper: total denominator of quality weights is strictly positive when `0 < R`. -/
private theorem sum_rawQualityWeight_pos {V : Type*} {R : ℕ} (hR : 0 < R) (φ : CNF V)
    (samples : Fin R → (V → Bool)) :
    0 < ∑ q : Fin R, rawQualityWeight φ (samples q) := by
  have hne : (Finset.univ : Finset (Fin R)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hR⟩⟩
  exact Finset.sum_pos (fun q _ ↦ rawQualityWeight_pos φ (samples q)) hne

/-- Every normalized quality weight `w_r` is strictly positive when `0 < R`. -/
theorem replicaWeight_pos {V : Type*} {R : ℕ} (hR : 0 < R) (φ : CNF V)
    (samples : Fin R → (V → Bool)) (r : Fin R) :
    0 < replicaWeight φ samples r :=
  div_pos (rawQualityWeight_pos φ (samples r)) (sum_rawQualityWeight_pos hR φ samples)

/-- The normalized quality weights sum to `1` (`∑_r w_r = 1`) when `0 < R`. -/
theorem sum_replicaWeight_eq_one {V : Type*} {R : ℕ} (hR : 0 < R) (φ : CNF V)
    (samples : Fin R → (V → Bool)) :
    ∑ r : Fin R, replicaWeight φ samples r = 1 := by
  unfold replicaWeight
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ (sum_rawQualityWeight_pos hR φ samples).ne']

/-- Weight monotonicity (`main.tex:553`): a replica with strictly fewer violated CNF clauses
receives strictly larger quality weight `w_r`. -/
theorem replicaWeight_lt_iff {V : Type*} {R : ℕ} (hR : 0 < R) (φ : CNF V)
    (samples : Fin R → (V → Bool)) (r₁ r₂ : Fin R) :
    replicaWeight φ samples r₂ < replicaWeight φ samples r₁ ↔
      totalViolation (samples r₁) φ < totalViolation (samples r₂) φ := by
  have hden := sum_rawQualityWeight_pos hR φ samples
  unfold replicaWeight
  rw [div_lt_div_iff_of_pos_right hden]
  unfold rawQualityWeight
  have hp₁ : (0 : ℝ) < 1 + (totalViolation (samples r₁) φ : ℝ) := by positivity
  have hp₂ : (0 : ℝ) < 1 + (totalViolation (samples r₂) φ : ℝ) := by positivity
  rw [inv_lt_inv₀ hp₂ hp₁]
  constructor
  · intro h
    have hlt : (totalViolation (samples r₁) φ : ℝ) < (totalViolation (samples r₂) φ : ℝ) := by
      linarith
    exact_mod_cast hlt
  · intro h
    have hlt : (totalViolation (samples r₁) φ : ℝ) < (totalViolation (samples r₂) φ : ℝ) := by
      exact_mod_cast h
    linarith

/-- Non-strict weight monotonicity: `w_{r₂} ≤ w_{r₁} ↔ V(s^(r₁)) ≤ V(s^(r₂))`. -/
theorem replicaWeight_le_iff {V : Type*} {R : ℕ} (hR : 0 < R) (φ : CNF V)
    (samples : Fin R → (V → Bool)) (r₁ r₂ : Fin R) :
    replicaWeight φ samples r₂ ≤ replicaWeight φ samples r₁ ↔
      totalViolation (samples r₁) φ ≤ totalViolation (samples r₂) φ := by
  rw [← not_lt, replicaWeight_lt_iff hR φ samples r₂ r₁, not_lt]

/-- Weighted magnetization always satisfies `|m_i| ≤ 1` when `0 < R`. -/
theorem abs_weightedMagnetization_le_one {V : Type*} {R : ℕ} (hR : 0 < R) (φ : CNF V)
    (samples : Fin R → (V → Bool)) (i : V) :
    |weightedMagnetization φ samples i| ≤ 1 := by
  unfold weightedMagnetization
  calc |∑ r : Fin R, replicaWeight φ samples r * boolToSpin (samples r i)|
      ≤ ∑ r : Fin R, |replicaWeight φ samples r * boolToSpin (samples r i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin R, replicaWeight φ samples r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [abs_mul, abs_of_pos (replicaWeight_pos hR φ samples r), abs_boolToSpin, mul_one]
    _ = 1 := sum_replicaWeight_eq_one hR φ samples

/-- `m_i = 1` iff every replica assigns `true` to variable `i`. -/
theorem weightedMagnetization_eq_one_iff {V : Type*} {R : ℕ} (hR : 0 < R) (φ : CNF V)
    (samples : Fin R → (V → Bool)) (i : V) :
    weightedMagnetization φ samples i = 1 ↔ ∀ r : Fin R, samples r i = true := by
  rw [← sum_replicaWeight_eq_one hR φ samples]
  unfold weightedMagnetization
  have hle : ∀ r ∈ (Finset.univ : Finset (Fin R)),
      replicaWeight φ samples r * boolToSpin (samples r i) ≤ replicaWeight φ samples r :=
    fun r _ ↦ by
      have hw := (replicaWeight_pos hR φ samples r).le
      cases samples r i
      · simp; linarith
      · simp
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h r
    have hr := h r (Finset.mem_univ r)
    have hw := replicaWeight_pos hR φ samples r
    cases hb : samples r i
    · rw [hb] at hr
      simp at hr
      linarith
    · rfl
  · intro h r _
    simp [h r]

/-- `m_i = -1` iff every replica assigns `false` to variable `i`. -/
theorem weightedMagnetization_eq_neg_one_iff {V : Type*} {R : ℕ} (hR : 0 < R) (φ : CNF V)
    (samples : Fin R → (V → Bool)) (i : V) :
    weightedMagnetization φ samples i = -1 ↔ ∀ r : Fin R, samples r i = false := by
  have hneg : (-1 : ℝ) = ∑ r : Fin R, -(replicaWeight φ samples r) := by
    rw [Finset.sum_neg_distrib, sum_replicaWeight_eq_one hR φ samples]
  rw [hneg]
  unfold weightedMagnetization
  have hge : ∀ r ∈ (Finset.univ : Finset (Fin R)),
      -(replicaWeight φ samples r) ≤ replicaWeight φ samples r * boolToSpin (samples r i) :=
    fun r _ ↦ by
      have hw := (replicaWeight_pos hR φ samples r).le
      cases samples r i
      · simp
      · simp; linarith
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le hge]
  constructor
  · intro h r
    have hr := h r (Finset.mem_univ r)
    have hw := replicaWeight_pos hR φ samples r
    cases hb : samples r i
    · rfl
    · rw [hb] at hr
      simp at hr
      linarith
  · intro h r _
    simp [h r]

/-- `|m_i| = 1` iff all `R` replicas agree unanimously on variable `i`. -/
theorem abs_weightedMagnetization_eq_one_iff {V : Type*} {R : ℕ} (hR : 0 < R) (φ : CNF V)
    (samples : Fin R → (V → Bool)) (i : V) :
    |weightedMagnetization φ samples i| = 1 ↔ ∃ b : Bool, ∀ r : Fin R, samples r i = b := by
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1),
    weightedMagnetization_eq_one_iff hR φ samples i,
    weightedMagnetization_eq_neg_one_iff hR φ samples i]
  constructor
  · rintro (ht | hf)
    · exact ⟨true, ht⟩
    · exact ⟨false, hf⟩
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inr hb
    · exact Or.inl hb

/-! ### Top-H consensus assumption set `ρ_pbit` (`main.tex:554-559`, Eq. 14) -/

/-- The consensus literal for variable `i` determined by the sign of its top-`k` agreement score.
-/
noncomputable def consensusLiteral {V : Type*} {R : ℕ}
    (samples : Fin R → (V → Bool)) (topK : Finset (Fin R)) (i : V) : Literal V :=
  (i, decide (0 ≤ topAgreementScore samples topK i))

/-- Top-`H` high-agreement variables over `Fin n`, filtered by `|s̄_i^(k)| = 1` and ranked in
non-increasing order of `|m_i|` (`main.tex:540-559`). -/
noncomputable def consensusVars {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) (topK : Finset (Fin R)) (H : ℕ) : List (Fin n) :=
  let cands := (List.finRange n).filter fun i ↦ decide (|topAgreementScore samples topK i| = 1)
  let ranked := cands.mergeSort fun i j ↦
    decide (|weightedMagnetization φ samples j| ≤ |weightedMagnetization φ samples i|)
  ranked.take H

/-- Top-`H` consensus assumption set `ρ_pbit = {ℓ_1, …, ℓ_H}` passed to CDCL
(`main.tex:554-559`, Eq. 14). -/
noncomputable def consensusAssumptions {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) (topK : Finset (Fin R)) (H : ℕ) :
    List (Literal (Fin n)) :=
  (consensusVars φ samples topK H).map (consensusLiteral samples topK)

/-- `ρ_pbit` contains at most `H` literals. -/
theorem consensusAssumptions_length_le {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) (topK : Finset (Fin R)) (H : ℕ) :
    (consensusAssumptions φ samples topK H).length ≤ H := by
  simp only [consensusAssumptions, consensusVars, List.length_map, List.length_take]
  exact Nat.min_le_left _ _

/-- Every variable appears at most once in `ρ_pbit`. -/
theorem consensusAssumptions_nodup_vars {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) (topK : Finset (Fin R)) (H : ℕ) :
    ((consensusAssumptions φ samples topK H).map Prod.fst).Nodup := by
  have hmap : (consensusAssumptions φ samples topK H).map Prod.fst =
      consensusVars φ samples topK H := by
    simp [consensusAssumptions, consensusLiteral, List.map_map, Function.comp_def]
  rw [hmap]
  unfold consensusVars
  have hnd : ((List.finRange n).filter fun i ↦
      decide (|topAgreementScore samples topK i| = 1)).Nodup :=
    (List.nodup_finRange n).filter _
  exact ((List.mergeSort_perm _ _).nodup_iff.mpr hnd).take

/-- Every literal in `ρ_pbit` comes from a high-agreement variable `|s̄_i^(k)| = 1`. -/
theorem consensusAssumptions_mem_highAgreement {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) (topK : Finset (Fin R)) (H : ℕ)
    {l : Literal (Fin n)} (hl : l ∈ consensusAssumptions φ samples topK H) :
    |topAgreementScore samples topK l.1| = 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  have htake : i ∈ ((List.finRange n).filter fun i ↦
      decide (|topAgreementScore samples topK i| = 1)).mergeSort _ :=
    List.mem_of_mem_take hi
  have hfilt : i ∈ (List.finRange n).filter fun i ↦
      decide (|topAgreementScore samples topK i| = 1) :=
    (List.mergeSort_perm _ _).mem_iff.mp htake
  exact decide_eq_true_eq.mp (List.mem_filter.mp hfilt).2

/-- Every literal in `ρ_pbit` agrees with every replica in the top-`k` subset `𝒯`. -/
theorem consensusAssumptions_agrees_topK {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) {topK : Finset (Fin R)} (htop : topK.Nonempty) (H : ℕ)
    {l : Literal (Fin n)} (hl : l ∈ consensusAssumptions φ samples topK H)
    {r : Fin R} (hr : r ∈ topK) :
    samples r l.1 = l.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  have hha : |topAgreementScore samples topK i| = 1 :=
    consensusAssumptions_mem_highAgreement φ samples topK H
      (List.mem_map.mpr ⟨i, hi, rfl⟩)
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hha
  rcases hha with h1 | hm1
  · have hall := (topAgreementScore_eq_one_iff samples htop i).mp h1
    simp [consensusLiteral, h1, hall r hr]
  · have hall := (topAgreementScore_eq_neg_one_iff samples htop i).mp hm1
    have hnot : ¬((0 : ℝ) ≤ -1) := by norm_num
    simp [consensusLiteral, hm1, hnot, hall r hr]

/-- `ρ_pbit` never contains both a literal and its negation. -/
theorem consensusAssumptions_no_contradiction {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) (topK : Finset (Fin R)) (H : ℕ)
    {l : Literal (Fin n)} (hl : l ∈ consensusAssumptions φ samples topK H) :
    l.negate ∉ consensusAssumptions φ samples topK H := by
  intro hneg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hneg
  have hij : j = i := by
    have := congrArg Prod.fst hjeq
    simpa [consensusLiteral, Std.Sat.Literal.negate] using this
  subst hij
  have hpol := congrArg Prod.snd hjeq
  simp [consensusLiteral, Std.Sat.Literal.negate] at hpol

/-- The literals in `ρ_pbit` are ordered by non-increasing `|m_i|`. -/
theorem consensusAssumptions_pairwise_magnetization {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) (topK : Finset (Fin R)) (H : ℕ) :
    (consensusAssumptions φ samples topK H).Pairwise fun l₁ l₂ ↦
      |weightedMagnetization φ samples l₂.1| ≤ |weightedMagnetization φ samples l₁.1| := by
  unfold consensusAssumptions consensusVars
  rw [List.pairwise_map]
  have hpw := List.pairwise_mergeSort
    (le := fun i j : Fin n ↦
      decide (|weightedMagnetization φ samples j| ≤ |weightedMagnetization φ samples i|))
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hbc hab)
    (fun a b ↦ by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact le_total _ _)
    ((List.finRange n).filter fun i ↦ decide (|topAgreementScore samples topK i| = 1))
  exact (hpw.take).imp fun h ↦ by
    simpa [consensusLiteral] using decide_eq_true_eq.mp h

/-- When every variable in `Fin n` is a high-agreement candidate, `ρ_pbit` contains exactly
`min H n` literals. -/
theorem consensusAssumptions_length_of_all_highAgreement {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) (topK : Finset (Fin R)) (H : ℕ)
    (hall : ∀ i : Fin n, |topAgreementScore samples topK i| = 1) :
    (consensusAssumptions φ samples topK H).length = min H n := by
  have hfilt : ((List.finRange n).filter fun i ↦
      decide (|topAgreementScore samples topK i| = 1)) = List.finRange n :=
    List.filter_eq_self.mpr fun i _ ↦ decide_eq_true (hall i)
  simp only [consensusAssumptions, consensusVars, List.length_map, List.length_take, hfilt]
  rw [(List.mergeSort_perm _ _).length_eq, List.length_finRange]

/-- When `n ≤ H`, `topK` is nonempty, and every variable is a high-agreement candidate, each
variable `i` appears in `ρ_pbit` with the common Boolean value assigned by `topK`. -/
theorem mem_consensusAssumptions_of_all_highAgreement {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) {topK : Finset (Fin R)} (htop : topK.Nonempty)
    {H : ℕ} (hH : n ≤ H) (hall : ∀ i : Fin n, |topAgreementScore samples topK i| = 1)
    {i : Fin n} {b : Bool} (hb : ∀ r ∈ topK, samples r i = b) :
    (i, b) ∈ consensusAssumptions φ samples topK H := by
  have hfilt : ((List.finRange n).filter fun j ↦
      decide (|topAgreementScore samples topK j| = 1)) = List.finRange n :=
    List.filter_eq_self.mpr fun j _ ↦ decide_eq_true (hall j)
  have hlen_sort : (((List.finRange n).filter fun j ↦
      decide (|topAgreementScore samples topK j| = 1)).mergeSort
      (fun j₁ j₂ ↦ decide (|weightedMagnetization φ samples j₂| ≤
        |weightedMagnetization φ samples j₁|))).length = n := by
    rw [hfilt, (List.mergeSort_perm _ _).length_eq, List.length_finRange]
  have hi_in : i ∈ consensusVars φ samples topK H := by
    unfold consensusVars
    rw [List.take_of_length_le (hlen_sort.le.trans hH), (List.mergeSort_perm _ _).mem_iff, hfilt]
    exact List.mem_finRange i
  have hlit : consensusLiteral samples topK i = (i, b) := by
    unfold consensusLiteral
    cases b with
    | true =>
      have h1 := (topAgreementScore_eq_one_iff samples htop i).mpr hb
      simp [h1]
    | false =>
      have hm1 := (topAgreementScore_eq_neg_one_iff samples htop i).mpr hb
      have hnot : ¬((0 : ℝ) ≤ -1) := by norm_num
      simp [hm1, hnot]
  rw [← hlit]
  exact List.mem_map.mpr ⟨i, hi_in, rfl⟩

/-! ### Mean absolute weighted magnetization `q_abs` (`main.tex:636-643`, Eq. 17) -/

/-- Mean absolute weighted magnetization `q_abs = (1/n) ∑_{i=1}^n |m_i|`
(`main.tex:638`, Eq. 17). -/
noncomputable def meanAbsMagnetization {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, |weightedMagnetization φ samples i|

/-- `q_abs ≥ 0`. -/
theorem meanAbsMagnetization_nonneg {n R : ℕ} (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) :
    0 ≤ meanAbsMagnetization φ samples := by
  unfold meanAbsMagnetization
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _

/-- For `0 < n` and `0 < R`, `q_abs ≤ 1`. -/
theorem meanAbsMagnetization_le_one {n R : ℕ} (hn : 0 < n) (hR : 0 < R) (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) :
    meanAbsMagnetization φ samples ≤ 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold meanAbsMagnetization
  rw [inv_mul_le_iff₀ hnR, mul_one]
  calc ∑ i : Fin n, |weightedMagnetization φ samples i|
      ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ abs_weightedMagnetization_le_one hR φ samples i
    _ = (n : ℝ) := by simp

/-- For `0 < n` and `0 < R`, `q_abs = 1` iff all `R` replicas assign the identical Boolean vector
(complete polarization). -/
theorem meanAbsMagnetization_eq_one_iff {n R : ℕ} (hn : 0 < n) (hR : 0 < R) (φ : CNF (Fin n))
    (samples : Fin R → (Fin n → Bool)) :
    meanAbsMagnetization φ samples = 1 ↔ ∀ r₁ r₂ : Fin R, samples r₁ = samples r₂ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold meanAbsMagnetization
  have hcard : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
  rw [inv_mul_eq_one₀ hnR.ne', eq_comm, hcard,
    Finset.sum_eq_sum_iff_of_le (fun i _ ↦ abs_weightedMagnetization_le_one hR φ samples i)]
  constructor
  · intro hall r₁ r₂
    funext i
    obtain ⟨b, hb⟩ :=
      (abs_weightedMagnetization_eq_one_iff hR φ samples i).mp (hall i (Finset.mem_univ i))
    rw [hb r₁, hb r₂]
  · intro heq i _
    rw [abs_weightedMagnetization_eq_one_iff hR φ samples i]
    exact ⟨samples ⟨0, hR⟩ i, fun r ↦ congrFun (heq r ⟨0, hR⟩) i⟩

/-! ### Suitability gate binary label `y` (`main.tex:607-618`, Eq. 16) -/

/-- Strict binary suitability label
`y = 1[1 - C_h/C_p ≥ 0.20 ∧ 1 - P_h/P_p ≥ 0.20]` (`main.tex:609-613`, Eq. 16). -/
@[expose] noncomputable def suitabilityLabel (C_p C_h P_p P_h : ℝ) : Bool :=
  decide (1 - C_h / C_p ≥ (1 / 5 : ℝ) ∧ 1 - P_h / P_p ≥ (1 / 5 : ℝ))

/-- For positive baseline counters `C_p > 0` and `P_p > 0`, a formula is labeled suitable iff both
hybrid conflicts and hybrid propagations are at most `80%` (`4/5`) of pure CDCL. -/
theorem suitabilityLabel_eq_true_iff {C_p C_h P_p P_h : ℝ} (hC : 0 < C_p) (hP : 0 < P_p) :
    suitabilityLabel C_p C_h P_p P_h = true ↔
      C_h ≤ (4 / 5 : ℝ) * C_p ∧ P_h ≤ (4 / 5 : ℝ) * P_p := by
  unfold suitabilityLabel
  simp only [decide_eq_true_eq, ge_iff_le]
  have hc : (1 / 5 : ℝ) ≤ 1 - C_h / C_p ↔ C_h ≤ (4 / 5 : ℝ) * C_p := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hC]
    constructor <;> intro h <;> linarith
  have hp : (1 / 5 : ℝ) ≤ 1 - P_h / P_p ↔ P_h ≤ (4 / 5 : ℝ) * P_p := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hP]
    constructor <;> intro h <;> linarith
  exact and_congr hc hp

/-- Decreasing either hybrid conflict count or hybrid propagation count preserves suitability. -/
theorem suitabilityLabel_anti {C_p C_h C_h' P_p P_h P_h' : ℝ}
    (hC : 0 < C_p) (hP : 0 < P_p) (hC' : C_h' ≤ C_h) (hP' : P_h' ≤ P_h)
    (h : suitabilityLabel C_p C_h P_p P_h = true) :
    suitabilityLabel C_p C_h' P_p P_h' = true := by
  rw [suitabilityLabel_eq_true_iff hC hP] at h ⊢
  exact ⟨le_trans hC' h.1, le_trans hP' h.2⟩

end Papers.arxiv_2605_04033
