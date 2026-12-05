module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kebande, "Stringology Based
   Cryptology", arXiv:2604.16669, https://arxiv.org/abs/2604.16669. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16669.Defs
public import Papers.arxiv_2604_16669.PatternAnalysis
public import Papers.arxiv_2604_16669.ThreatModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pattern Entropy, Maximum-Entropy Uniqueness, Support Bounds, and Pinsker (`arXiv:2604.16669`)

Formal proofs of the information-theoretic properties of the base-2 pattern Shannon entropy
`H = - ∑_P p(P) log₂ p(P)` (Equation (8), `main.tex:479–481`) and its quantitative relationship
with the `L¹` pattern deviation metric `D` (Equation (7), `main.tex:384–386`), backing the
theoretical observations in §VII–§VIII (`main.tex:479–564`, Figure 5).

## Main results

- `patternEntropy_nonneg`: `0 ≤ H(p)` for every finite probability distribution `p`.
- `patternEntropy_uniform`, `patternEntropy_uniform_bitSeq`: uniform distributions achieve
  `H(u_α) = log₂ |α|` and `H(u_m) = m` (yielding `8, 16, 32` for `m ∈ {8, 16, 32}`, Fig. 5).
- `discreteKLDiv_nonneg`, `discreteKLDiv_eq_zero_iff`, `discreteKLDiv_uniform_eq`,
  `discreteKLDiv_uniform_bitSeq_eq`: Gibbs' inequality and exact identity
  `D_KL(p ‖ u_m) = (m - H(p)) * ln 2`.
- `patternEntropy_le_log2_card`, `patternEntropy_bitSeq_le`,
  `patternEntropy_bitSeq_eq_iff_uniform`, `patternEntropy_bitSeq_lt_of_deviation_pos`:
  `H(p) ≤ m` with equality iff `p = u_m`, so any non-zero deviation `D(p, u_m) > 0` forces
  strictly lower entropy `H(p) < m` (§VIII, `main.tex:557–564`).
- `patternEntropy_le_log2_support_card`, `empiricalPatternEntropy_le_log2_windows`: any
  distribution supported on a nonempty finset `S` satisfies `H(p) ≤ log₂ |S|`, hence any single
  length-`n` sequence satisfies `H(f̂(·, S)) ≤ log₂ (n - m + 1)`.
- `pinsker_deviation_sq_le_two_mul_klDiv`, `pinsker_deviation_sq_le_entropy_gap`: sharp finite
  Pinsker inequality `D(p, q)² ≤ 2 * D_KL(p ‖ q)` and its specialization
  `D(p, u_m)² / (2 * ln 2) ≤ m - H(p)` connecting Equations (7) and (8).
-/

public section

namespace Papers.arxiv_2604_16669

open scoped BigOperators

/-! ### Basic properties and uniform evaluation of `patternEntropy` (Equation (8)) -/

/-- Pattern Shannon entropy `H(p)` is nonnegative for every finite probability distribution `p`. -/
theorem patternEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    0 ≤ patternEntropy p := by
  rw [patternEntropy_eq_neg_sum, neg_nonneg]
  refine Finset.sum_nonpos fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hp.nonneg x) with hx | hx
  · simp [← hx]
  · have hlog : Real.log (p x) ≤ 0 := Real.log_nonpos (le_of_lt hx) (hp.le_one x)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogb : Real.logb 2 (p x) ≤ 0 := by
      rw [Real.logb]
      exact div_nonpos_of_nonpos_of_nonneg hlog (le_of_lt hlog2)
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hx) hlogb

/-- The uniform distribution on a nonempty finite alphabet `α` has pattern entropy `log₂ |α|`. -/
theorem patternEntropy_uniform (α : Type*) [Fintype α] [Nonempty α] :
    patternEntropy (uniformDist α) = Real.logb 2 (Fintype.card α : ℝ) := by
  rw [patternEntropy_eq_neg_sum]
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hterm : ∀ x : α,
      uniformDist α x * Real.logb 2 (uniformDist α x) =
        - ((Fintype.card α : ℝ)⁻¹ * Real.logb 2 (Fintype.card α : ℝ)) := by
    intro x
    rw [uniformDist_apply, Real.logb_inv, mul_neg]
  simp_rw [hterm, Finset.sum_neg_distrib, neg_neg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]

/-- The uniform distribution over `{0, 1}^m` has exact base-2 Shannon entropy `m` bits
(matching the random baselines `8, 16, 32` in Figure 5, `main.tex:514`). -/
theorem patternEntropy_uniform_bitSeq (m : ℕ) :
    patternEntropy (uniformDist (BitSeq m)) = (m : ℝ) := by
  rw [patternEntropy_uniform (BitSeq m)]
  have hcard : (Fintype.card (BitSeq m) : ℝ) = (2 : ℝ) ^ m := by
    rw [card_bitSeq, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-! ### Gibbs' inequality and KL divergence to uniform -/

private lemma sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsupp : b = 0 → a = 0) :
    a - b ≤ a * Real.log (a / b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hb]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h ↦ absurd (hsupp h.symm) (ne_of_gt ha_pos))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt ha_pos)
    have hdiv_log : Real.log (b / a) = - Real.log (a / b) := by
      rw [Real.log_div (ne_of_gt hb_pos) (ne_of_gt ha_pos),
        Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb_pos), neg_sub]
    have hrhs : a * (b / a - 1) = b - a := by
      field_simp [ne_of_gt ha_pos]
    rw [hdiv_log, hrhs] at hmul
    linarith

private lemma sub_eq_mul_log_div_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsupp : b = 0 → a = 0) :
    a * Real.log (a / b) - (a - b) = 0 ↔ a = b := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_sub, zero_sub, neg_neg] at heq
      linarith
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h ↦ absurd (hsupp h.symm) (ne_of_gt ha_pos))
      by_contra hne
      have hratio_ne : b / a ≠ 1 := by
        intro hr
        exact hne ((div_eq_one_iff_eq (ne_of_gt ha_pos)).mp hr).symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hb_pos ha_pos) hratio_ne
      have hmul := mul_lt_mul_of_pos_left hlt ha_pos
      have hdiv_log : Real.log (b / a) = - Real.log (a / b) := by
        rw [Real.log_div (ne_of_gt hb_pos) (ne_of_gt ha_pos),
          Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb_pos), neg_sub]
      have hrhs : a * (b / a - 1) = b - a := by
        field_simp [ne_of_gt ha_pos]
      rw [hdiv_log, hrhs] at hmul
      linarith
  · rintro rfl
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · simp [div_self (ne_of_gt ha_pos)]

/-- Gibbs' inequality: discrete KL divergence `D_KL(p ‖ q)` is nonnegative whenever `p` is
absolutely continuous with respect to `q`. -/
theorem discreteKLDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ x, q x = 0 → p x = 0) :
    0 ≤ discreteKLDiv p q := by
  have hsum : ∑ x : α, (p x - q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
  rw [discreteKLDiv_eq_sum, ← hsum]
  exact Finset.sum_le_sum fun x _ ↦ sub_le_mul_log_div (hp.nonneg x) (hq.nonneg x) (hsupp x)

/-- Equality characterization for Gibbs' inequality: `D_KL(p ‖ q) = 0` iff `p = q`. -/
theorem discreteKLDiv_eq_zero_iff {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ x, q x = 0 → p x = 0) :
    discreteKLDiv p q = 0 ↔ p = q := by
  have hrew : discreteKLDiv p q = ∑ x : α, (p x * Real.log (p x / q x) - (p x - q x)) := by
    rw [discreteKLDiv_eq_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hp.sum_eq_one, hq.sum_eq_one, sub_self, sub_zero]
  rw [hrew, Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
    sub_nonneg.mpr (sub_le_mul_log_div (hp.nonneg x) (hq.nonneg x) (hsupp x)))]
  constructor
  · intro h
    funext x
    exact (sub_eq_mul_log_div_iff (hp.nonneg x) (hq.nonneg x) (hsupp x)).mp
      (h x (Finset.mem_univ x))
  · rintro rfl x _
    exact (sub_eq_mul_log_div_iff (hp.nonneg x) (hq.nonneg x) (hsupp x)).mpr rfl

/-- Exact identity expressing discrete KL divergence to the uniform distribution in terms of
base-2 pattern Shannon entropy: `D_KL(p ‖ u_α) = (log₂ |α| - H(p)) * ln 2`. -/
theorem discreteKLDiv_uniform_eq {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp : IsProbDist p) :
    discreteKLDiv p (uniformDist α) =
      (Real.logb 2 (Fintype.card α : ℝ) - patternEntropy p) * Real.log 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have hterm : ∀ x : α,
      p x * Real.log (p x / uniformDist α x) =
        p x * Real.log (p x) + p x * Real.log (Fintype.card α : ℝ) := by
    intro x
    rcases eq_or_lt_of_le (hp.nonneg x) with hx | hx
    · simp [← hx]
    · rw [uniformDist_apply, div_inv_eq_mul, Real.log_mul (ne_of_gt hx) hcard_ne, mul_add]
  rw [discreteKLDiv_eq_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
  have hent : patternEntropy p * Real.log 2 = - ∑ x : α, p x * Real.log (p x) := by
    rw [patternEntropy_eq_neg_sum, neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.logb, mul_assoc, div_mul_cancel₀ _ hlog2_ne]
  have hlogb : Real.logb 2 (Fintype.card α : ℝ) * Real.log 2 = Real.log (Fintype.card α : ℝ) := by
    rw [Real.logb, div_mul_cancel₀ _ hlog2_ne]
  linarith

/-- Specialization of `discreteKLDiv_uniform_eq` to binary patterns `{0, 1}^m`:
`D_KL(p ‖ u_m) = (m - H(p)) * ln 2`. -/
theorem discreteKLDiv_uniform_bitSeq_eq {m : ℕ} {p : BitSeq m → ℝ} (hp : IsProbDist p) :
    discreteKLDiv p (uniformDist (BitSeq m)) = ((m : ℝ) - patternEntropy p) * Real.log 2 := by
  rw [discreteKLDiv_uniform_eq hp]
  have hcard : (Fintype.card (BitSeq m) : ℝ) = (2 : ℝ) ^ m := by
    rw [card_bitSeq, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-! ### Maximum-entropy bound and strict deviation gap (§VIII, `main.tex:557–564`) -/

/-- Every probability distribution on a nonempty finite alphabet `α` has entropy at most
`log₂ |α|`. -/
theorem patternEntropy_le_log2_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp : IsProbDist p) :
    patternEntropy p ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  have hsupp : ∀ x : α, uniformDist α x = 0 → p x = 0 := by
    intro x hx
    exfalso
    have hpos : (0 : ℝ) < uniformDist α x := by
      rw [uniformDist_apply]
      exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    linarith
  have hkl := discreteKLDiv_nonneg hp (isProbDist_uniformDist α) hsupp
  rw [discreteKLDiv_uniform_eq hp] at hkl
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

/-- Maximum-entropy equality characterization: `H(p) = log₂ |α|` iff `p` is uniform. -/
theorem patternEntropy_eq_log2_card_iff {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp : IsProbDist p) :
    patternEntropy p = Real.logb 2 (Fintype.card α : ℝ) ↔ p = uniformDist α := by
  have hsupp : ∀ x : α, uniformDist α x = 0 → p x = 0 := by
    intro x hx
    exfalso
    have hpos : (0 : ℝ) < uniformDist α x := by
      rw [uniformDist_apply]
      exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    linarith
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  rw [← discreteKLDiv_eq_zero_iff hp (isProbDist_uniformDist α) hsupp,
    discreteKLDiv_uniform_eq hp, mul_eq_zero, or_iff_left hlog2, sub_eq_zero, eq_comm]

/-- Maximum-entropy bound on `{0, 1}^m`: every probability distribution over length-`m` binary
patterns satisfies `H(p) ≤ m` (§VIII, `main.tex:557–564`). -/
theorem patternEntropy_bitSeq_le {m : ℕ} {p : BitSeq m → ℝ} (hp : IsProbDist p) :
    patternEntropy p ≤ (m : ℝ) := by
  have h := patternEntropy_le_log2_card hp
  have hcard : (Fintype.card (BitSeq m) : ℝ) = (2 : ℝ) ^ m := by
    rw [card_bitSeq, Nat.cast_pow, Nat.cast_ofNat]
  rwa [hcard, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h

/-- Strict uniqueness of maximum entropy on `{0, 1}^m`: `H(p) = m` iff `p = u_m`. -/
theorem patternEntropy_bitSeq_eq_iff_uniform {m : ℕ} {p : BitSeq m → ℝ} (hp : IsProbDist p) :
    patternEntropy p = (m : ℝ) ↔ p = uniformDist (BitSeq m) := by
  have h := patternEntropy_eq_log2_card_iff hp
  have hcard : (Fintype.card (BitSeq m) : ℝ) = (2 : ℝ) ^ m := by
    rw [card_bitSeq, Nat.cast_pow, Nat.cast_ofNat]
  rwa [hcard, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h

/-- Any non-zero `L¹` deviation `D(p, u_m) > 0` from the uniform distribution forces strictly
lower pattern entropy `H(p) < m` (§VIII, `main.tex:557–564`). -/
theorem patternEntropy_bitSeq_lt_of_deviation_pos {m : ℕ} {p : BitSeq m → ℝ} (hp : IsProbDist p)
    (hdev : 0 < deviationMetric p (uniformDist (BitSeq m))) :
    patternEntropy p < (m : ℝ) := by
  refine lt_of_le_of_ne (patternEntropy_bitSeq_le hp) ?_
  intro heq
  have hunif : p = uniformDist (BitSeq m) := (patternEntropy_bitSeq_eq_iff_uniform hp).mp heq
  rw [hunif, deviationMetric_self] at hdev
  exact lt_irrefl 0 hdev

/-! ### Support-cardinality upper bound on empirical pattern entropy -/

/-- Any probability distribution `p` vanishing outside a nonempty finset `S` has entropy at most
`log₂ |S|`. -/
theorem patternEntropy_le_log2_support_card {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : IsProbDist p) (S : Finset α) (hS : S.Nonempty) (hsupp : ∀ x, x ∉ S → p x = 0) :
    patternEntropy p ≤ Real.logb 2 (S.card : ℝ) := by
  classical
  have : Nonempty { x : α // x ∈ S } := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  let q : { x : α // x ∈ S } → ℝ := fun x ↦ p x.1
  have hq : IsProbDist q := by
    rw [isProbDist_iff]
    refine ⟨fun x ↦ hp.nonneg x.1, ?_⟩
    rw [← hp.sum_eq_one]
    have hsub : ∑ x ∈ S, p x = ∑ x : α, p x :=
      Finset.sum_subset (Finset.subset_univ S) (fun x _ hx ↦ hsupp x hx)
    rw [← hsub]
    exact Finset.sum_coe_sort S p
  have hent_eq : patternEntropy p = patternEntropy q := by
    rw [patternEntropy_eq_neg_sum, patternEntropy_eq_neg_sum]
    congr 1
    have hsub :
        ∑ x ∈ S, p x * Real.logb 2 (p x) = ∑ x : α, p x * Real.logb 2 (p x) :=
      Finset.sum_subset (Finset.subset_univ S) (fun x _ hx ↦ by simp [hsupp x hx])
    rw [← hsub]
    exact (Finset.sum_coe_sort S (fun x ↦ p x * Real.logb 2 (p x))).symm
  rw [hent_eq]
  simpa only [Fintype.card_coe] using patternEntropy_le_log2_card hq

/-- Empirical pattern entropy of any single binary sequence `S ∈ {0, 1}^n` (`m ≤ n`) is bounded
by `log₂ (n - m + 1)`, since at most `n - m + 1` distinct windows occur in `S`. -/
theorem empiricalPatternEntropy_le_log2_windows {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) :
    patternEntropy (normalizedPatternFreq hm S) ≤ Real.logb 2 ((n - m + 1 : ℕ) : ℝ) := by
  classical
  let T : Finset (BitSeq m) := Finset.univ.image (substring hm S)
  have hT_nonempty : T.Nonempty := by
    refine ⟨substring hm S ⟨0, Nat.succ_pos _⟩, Finset.mem_image.mpr ?_⟩
    exact ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _, rfl⟩
  have hsupp : ∀ P : BitSeq m, P ∉ T → normalizedPatternFreq hm S P = 0 := by
    intro P hP
    rw [normalizedPatternFreq_eq_div]
    have hzero : patternFreq hm P S = 0 := by
      rw [patternFreq_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      exact hP (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simp [hzero]
  have hcard_le : T.card ≤ n - m + 1 := by
    calc T.card ≤ (Finset.univ : Finset (Fin (n - m + 1))).card := Finset.card_image_le
      _ = n - m + 1 := by simp
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT_nonempty.card_pos
  calc patternEntropy (normalizedPatternFreq hm S)
      ≤ Real.logb 2 (T.card : ℝ) :=
        patternEntropy_le_log2_support_card (isProbDist_normalizedPatternFreq hm S) T
          hT_nonempty hsupp
    _ ≤ Real.logb 2 ((n - m + 1 : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two hT_pos (Nat.cast_le.mpr hcard_le)

/-! ### Sharp finite Pinsker's inequality connecting Equations (7) and (8) -/

private lemma elementary_pinsker_scalar {t : ℝ} (ht : 0 ≤ t) :
    3 * (t - 1) ^ 2 ≤ (2 * t + 4) * (t * Real.log t - t + 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · norm_num
  · let g : ℝ → ℝ := fun x ↦ (2 * x + 4) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2
    let g' : ℝ → ℝ := fun x ↦ (4 * x + 4) * Real.log x - 8 * (x - 1)
    let g'' : ℝ → ℝ := fun x ↦ 4 * (Real.log x + x⁻¹ - 1)
    have hg'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g' (g'' x) x := by
      intro x hx
      have hx_ne : x ≠ 0 := ne_of_gt hx
      have h1 : HasDerivAt (fun y : ℝ ↦ 4 * y + 4) 4 x := by
        simpa using ((hasDerivAt_id x).const_mul 4).add_const 4
      have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_ne
      have h3 : HasDerivAt (fun y : ℝ ↦ (4 * y + 4) * Real.log y)
          (4 * Real.log x + (4 * x + 4) * x⁻¹) x := h1.mul h2
      have h4 : HasDerivAt (fun y : ℝ ↦ 8 * (y - 1)) 8 x := by
        simpa using ((hasDerivAt_id x).sub_const 1).const_mul 8
      have h5 := h3.sub h4
      convert h5 using 1
      dsimp only [g'']
      field_simp [hx_ne]
      ring
    have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x := by
      intro x hx
      have hx_ne : x ≠ 0 := ne_of_gt hx
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y + 4) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).add_const 4
      have h2 : HasDerivAt (fun y : ℝ ↦ y * Real.log y - y + 1) (Real.log x) x := by
        have hm : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
          (hasDerivAt_id x).mul (Real.hasDerivAt_log hx_ne)
        have hs : HasDerivAt (fun y : ℝ ↦ y * Real.log y - y + 1)
            (1 * Real.log x + x * x⁻¹ - 1) x :=
          (hm.sub (hasDerivAt_id x)).add_const 1
        convert hs using 1
        field_simp [hx_ne]
        ring
      have h3 := h1.mul h2
      have h4 : HasDerivAt (fun y : ℝ ↦ 3 * (y - 1) ^ 2) (6 * (x - 1)) x := by
        have hp : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) ((2 : ℕ) * (x - 1) ^ (2 - 1) * 1) x :=
          ((hasDerivAt_id x).sub_const 1).pow 2
        convert hp.const_mul 3 using 1
        norm_num
        ring
      have h5 := h3.sub h4
      convert h5 using 1
      dsimp only [g']
      ring
    have hg''_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g'' x := by
      intro x hx
      dsimp only [g'']
      have hexp := Real.add_one_le_exp (-Real.log x)
      rw [Real.exp_neg, Real.exp_log hx] at hexp
      linarith
    have hg'_mono : MonotoneOn g' (Set.Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
      · exact fun x hx ↦ (hg'_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx ↦ (hg'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hg'_deriv x (interior_subset hx)).deriv]
        exact hg''_nonneg x (interior_subset hx)
    have hg'_one : g' 1 = 0 := by simp [g']
    have hg_one : g 1 = 0 := by simp [g]
    have hg_nonneg : 0 ≤ g t := by
      rcases le_or_gt t 1 with hle | hgt
      · have hanti : AntitoneOn g (Set.Ioc 0 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
          · exact fun x hx ↦ (hg_deriv x hx.1).continuousAt.continuousWithinAt
          · intro x hx
            have hx0 : x ∈ Set.Ioi (0 : ℝ) := (interior_subset hx).1
            exact (hg_deriv x hx0).differentiableAt.differentiableWithinAt
          · intro x hx
            have hxIoc := interior_subset hx
            rw [(hg_deriv x hxIoc.1).deriv, ← hg'_one]
            exact hg'_mono hxIoc.1 zero_lt_one hxIoc.2
        have := hanti ⟨ht_pos, hle⟩ ⟨zero_lt_one, le_rfl⟩ hle
        linarith
      · have hmono : MonotoneOn g (Set.Ici 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
          · intro x hx
            exact (hg_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
          · intro x hx
            have hx0 : x ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one (interior_subset hx)
            exact (hg_deriv x hx0).differentiableAt.differentiableWithinAt
          · intro x hx
            have hxIci := interior_subset hx
            have hx0 : x ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one hxIci
            rw [(hg_deriv x hx0).deriv, ← hg'_one]
            exact hg'_mono zero_lt_one hx0 hxIci
        have := hmono le_rfl (le_of_lt hgt) (le_of_lt hgt)
        linarith
    dsimp only [g] at hg_nonneg
    linarith

private lemma elementary_pinsker_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsupp : b = 0 → a = 0) :
    3 * (a - b) ^ 2 ≤ (2 * a + 4 * b) * (a * Real.log (a / b) - a + b) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [hsupp rfl]
    norm_num
  · have hsc := elementary_pinsker_scalar (div_nonneg ha (le_of_lt hb_pos))
    have hmul := mul_le_mul_of_nonneg_left hsc (sq_nonneg b)
    have hne : b ≠ 0 := ne_of_gt hb_pos
    have hlhs : b ^ 2 * (3 * (a / b - 1) ^ 2) = 3 * (a - b) ^ 2 := by
      field_simp [hne]
    have hrhs : b ^ 2 * ((2 * (a / b) + 4) * (a / b * Real.log (a / b) - a / b + 1)) =
        (2 * a + 4 * b) * (a * Real.log (a / b) - a + b) := by
      field_simp [hne]
    linarith

/-- Sharp finite Pinsker's inequality: for any two probability distributions `p, q` on a finite
alphabet with `q x = 0 → p x = 0`, `D(p, q)² ≤ 2 * D_KL(p ‖ q)`. -/
theorem pinsker_deviation_sq_le_two_mul_klDiv {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ x, q x = 0 → p x = 0) :
    deviationMetric p q ^ 2 ≤ 2 * discreteKLDiv p q := by
  let u : α → ℝ := fun x ↦ Real.sqrt ((2 * p x + 4 * q x) / 3)
  let v : α → ℝ := fun x ↦ Real.sqrt (p x * Real.log (p x / q x) - p x + q x)
  have hu_nn : ∀ x : α, 0 ≤ (2 * p x + 4 * q x) / 3 := fun x ↦ by
    have := hp.nonneg x
    have := hq.nonneg x
    linarith
  have hv_nn : ∀ x : α, 0 ≤ p x * Real.log (p x / q x) - p x + q x := fun x ↦ by
    linarith [sub_le_mul_log_div (hp.nonneg x) (hq.nonneg x) (hsupp x)]
  have hpoint : ∀ x : α, |p x - q x| ≤ u x * v x := by
    intro x
    have huv_nn : 0 ≤ u x * v x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (abs_nonneg (p x - q x)), ← Real.sqrt_mul (hu_nn x)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq_abs]
    have hpair := elementary_pinsker_pair (hp.nonneg x) (hq.nonneg x) (hsupp x)
    linarith
  have hsum_le : deviationMetric p q ≤ ∑ x : α, u x * v x := by
    rw [deviationMetric_eq_sum]
    exact Finset.sum_le_sum fun x _ ↦ hpoint x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) u v
  have hsum_u : ∑ x : α, u x ^ 2 = 2 := by
    have hu2 : ∀ x : α, u x ^ 2 = (2 * p x + 4 * q x) * (3 : ℝ)⁻¹ :=
      fun x ↦ by rw [Real.sq_sqrt (hu_nn x), div_eq_mul_inv]
    simp_rw [hu2]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hp.sum_eq_one, hq.sum_eq_one]
    norm_num
  have hsum_v : ∑ x : α, v x ^ 2 = discreteKLDiv p q := by
    have hv2 : ∀ x : α, v x ^ 2 = p x * Real.log (p x / q x) - p x + q x :=
      fun x ↦ Real.sq_sqrt (hv_nn x)
    simp_rw [hv2]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one,
      ← discreteKLDiv_eq_sum]
    ring
  have hdev_sq : deviationMetric p q ^ 2 ≤ (∑ x : α, u x * v x) ^ 2 :=
    pow_le_pow_left₀ (deviationMetric_nonneg p q) hsum_le 2
  calc deviationMetric p q ^ 2
      ≤ (∑ x : α, u x * v x) ^ 2 := hdev_sq
    _ ≤ (∑ x : α, u x ^ 2) * (∑ x : α, v x ^ 2) := hcs
    _ = 2 * discreteKLDiv p q := by rw [hsum_u, hsum_v]

/-- Quantitative Pinsker bridge between Equation (7) (`D`) and Equation (8) (`H`) on `{0, 1}^m`:
for every probability distribution `p` over length-`m` binary patterns,
`D(p, u_m)² / (2 * ln 2) ≤ m - H(p)`. -/
theorem pinsker_deviation_sq_le_entropy_gap {m : ℕ} {p : BitSeq m → ℝ} (hp : IsProbDist p) :
    deviationMetric p (uniformDist (BitSeq m)) ^ 2 / (2 * Real.log 2) ≤
      (m : ℝ) - patternEntropy p := by
  have hsupp : ∀ P : BitSeq m, uniformDist (BitSeq m) P = 0 → p P = 0 := by
    intro P hP
    exfalso
    have hpos : (0 : ℝ) < uniformDist (BitSeq m) P := by
      rw [uniformDist_bitSeq_apply]
      positivity
    linarith
  have hpin := pinsker_deviation_sq_le_two_mul_klDiv hp (isProbDist_uniformDist (BitSeq m)) hsupp
  rw [discreteKLDiv_uniform_bitSeq_eq hp] at hpin
  have hdenom : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos one_lt_two)
  rw [div_le_iff₀ hdenom]
  linarith

end Papers.arxiv_2604_16669
