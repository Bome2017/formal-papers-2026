module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated Polynomial Analysis for Log-Concave Coefficient Sequences

Formalizes the truncated-polynomial zero-localization machinery from Section 7 (Appendix) of
Durán, Pérez, and Varona (Lemmas 7.1–7.3: `\ref{lemaG}`, `\ref{lemaImn}`, and `\ref{lemaQn>d}`),
covering unimodality and decay of strictly log-concave sequences, ordering of asymptotic
localization intervals, and root isolation with uniform lower bounds for truncated approximants.

## Main declarations

* `Papers.«arxiv-2607.06578».logConcave_unimodal_le`,
  `Papers.«arxiv-2607.06578».logConcave_unimodal_strictMonoOn`,
  `Papers.«arxiv-2607.06578».logConcave_unimodal_strictAntiOn`,
  `Papers.«arxiv-2607.06578».tendsto_logConcave_unimodal_zero`: unimodality and geometric decay
  for strictly log-concave sequences (Lemma 7.1, `\ref{lemaG}`).
* `Papers.«arxiv-2607.06578».asympIntervalI`, `Papers.«arxiv-2607.06578».asympIntervalI'`,
  `Papers.«arxiv-2607.06578».asympIntervalJ`,
  `Papers.«arxiv-2607.06578».asympIntervalI_succ_lt_asympIntervalI'`,
  `Papers.«arxiv-2607.06578».eventually_asympIntervalI'_lt_asympIntervalI`: asymptotic
  localization intervals and their ordering (Lemma 7.2, `\ref{lemaImn}`,
  `\eqref{Imn}`–`\eqref{Jmn}`).
* `Papers.«arxiv-2607.06578».truncAsympPoly`,
  `Papers.«arxiv-2607.06578».exists_truncAsympPoly_allRealSimpleZeros_and_lower_bound`: real
  simplicity, unique root localization, and uniform lower bounds outside `⋃ J_{m,n}` for
  truncated polynomials (Lemma 7.3, `\ref{lemaQn>d}`).

## Source correspondence

* `GKP-pol-para-arxiv.tex`:
  - Section 7 (Appendix), Lemma 7.1 (`\ref{lemaG}`), Lemma 7.2 (`\ref{lemaImn}`, `\eqref{Imn}`,
    `\eqref{Imn'}`, `\eqref{Jmn}`), and Lemma 7.3 (`\ref{lemaQn>d}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter Topology

namespace Papers.arxiv_2607_06578

section LogConcaveUnimodal

/-- For a positive strictly log-concave sequence `G`, the consecutive ratio sequence
`k ↦ G k / G (k + 1)` is strictly increasing. -/
lemma strictMono_div_succ {G : ℕ → ℝ} (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2) :
    StrictMono (fun k : ℕ ↦ G k / G (k + 1)) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hlc := hG_lc (k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hlc
  rw [div_lt_div_iff₀ (hG (k + 1)) (hG (k + 2))]
  nlinarith

/-- For a positive strictly log-concave sequence `G`, the sequence
`j ↦ G j * (G (m - 1) / G m) ^ j` is strictly increasing on `j ≤ m - 1` (Lemma `\ref{lemaG}`). -/
theorem logConcave_unimodal_strictMonoOn {G : ℕ → ℝ} (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun j : ℕ ↦ G j * (G (m - 1) / G m) ^ j) (Set.Iic (m - 1)) := by
  have hsm := strictMono_div_succ hG hG_lc
  have hstep : ∀ j < m - 1,
      G j * (G (m - 1) / G m) ^ j < G (j + 1) * (G (m - 1) / G m) ^ (j + 1) := by
    intro j hj
    have hq : G j / G (j + 1) < G (m - 1) / G m := by
      have h1 := hsm hj; dsimp only at h1; rwa [show m - 1 + 1 = m by omega] at h1
    rw [div_lt_iff₀ (hG (j + 1))] at hq
    calc G j * (G (m - 1) / G m) ^ j
        < (G (m - 1) / G m * G (j + 1)) * (G (m - 1) / G m) ^ j :=
          mul_lt_mul_of_pos_right hq (pow_pos (div_pos (hG (m - 1)) (hG m)) j)
      _ = G (j + 1) * (G (m - 1) / G m) ^ (j + 1) := by rw [pow_succ]; ring
  intro a _ b hb hab; rw [Set.mem_Iic] at hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hstep a (by omega)
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := hstep (a + d + 1) (by omega)
    dsimp only at h1 ⊢; rw [show a + (d + 1) + 1 = a + d + 1 + 1 by omega]; exact lt_trans h1 h2

/-- For a positive strictly log-concave sequence `G`, the sequence
`j ↦ G j * (G (m - 1) / G m) ^ j` is strictly decreasing on `j ≥ m` (Lemma `\ref{lemaG}`). -/
theorem logConcave_unimodal_strictAntiOn {G : ℕ → ℝ} (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (fun j : ℕ ↦ G j * (G (m - 1) / G m) ^ j) (Set.Ici m) := by
  have hsm := strictMono_div_succ hG hG_lc
  have hstep : ∀ j ≥ m,
      G (j + 1) * (G (m - 1) / G m) ^ (j + 1) < G j * (G (m - 1) / G m) ^ j := by
    intro j hj
    have hq : G (m - 1) / G m < G j / G (j + 1) := by
      have h1 := hsm (show m - 1 < j by omega)
      dsimp only at h1; rwa [show m - 1 + 1 = m by omega] at h1
    rw [lt_div_iff₀ (hG (j + 1))] at hq
    calc G (j + 1) * (G (m - 1) / G m) ^ (j + 1)
        = (G (m - 1) / G m * G (j + 1)) * (G (m - 1) / G m) ^ j := by rw [pow_succ]; ring
      _ < G j * (G (m - 1) / G m) ^ j :=
          mul_lt_mul_of_pos_right hq (pow_pos (div_pos (hG (m - 1)) (hG m)) j)
  intro a ha b _ hab; rw [Set.mem_Ici] at ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hstep a ha
  | succ d ih =>
    have h1 := ih (Set.mem_Ici.mpr (by omega)) (by omega)
    have h2 := hstep (a + d + 1) (by omega)
    dsimp only at h1 ⊢; rw [show a + (d + 1) + 1 = a + d + 1 + 1 by omega]; exact lt_trans h2 h1

/-- Peak identities `G (m - 1) * (G (m - 1) / G m) ^ (m - 1) = G (m - 1) ^ m / G m ^ (m - 1)`
and `G m * (G (m - 1) / G m) ^ m = G (m - 1) ^ m / G m ^ (m - 1)` for `m ≥ 1`. -/
theorem logConcave_unimodal_eq_peak {G : ℕ → ℝ} (hG : ∀ j, 0 < G j) {m : ℕ} (hm : 1 ≤ m) :
    G (m - 1) * (G (m - 1) / G m) ^ (m - 1) = G (m - 1) ^ m / G m ^ (m - 1) ∧
      G m * (G (m - 1) / G m) ^ m = G (m - 1) ^ m / G m ^ (m - 1) := by
  have hGm : G m ≠ 0 := (hG m).ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_sub_one]
  exact ⟨by rw [div_pow, ← mul_div_assoc, ← pow_succ'],
    by rw [div_pow, pow_succ (G (k + 1)) k]; field_simp [hGm]⟩

/-- Unimodal upper bound `G j * (G (m - 1) / G m) ^ j ≤ G (m - 1) ^ m / G m ^ (m - 1)`
for every `m ≥ 1` and `j : ℕ` (Lemma `\ref{lemaG}`, part 1). -/
theorem logConcave_unimodal_le {G : ℕ → ℝ} (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    G j * (G (m - 1) / G m) ^ j ≤ G (m - 1) ^ m / G m ^ (m - 1) := by
  obtain ⟨hpeak1, hpeak2⟩ := logConcave_unimodal_eq_peak hG hm
  by_cases hj : j ≤ m - 1
  · rw [← hpeak1]; exact (logConcave_unimodal_strictMonoOn hG hG_lc hm).monotoneOn
      (Set.mem_Iic.mpr hj) (Set.mem_Iic.mpr (le_refl _)) hj
  · rw [← hpeak2]; exact (logConcave_unimodal_strictAntiOn hG hG_lc hm).antitoneOn
      (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr (by omega)) (by omega)

/-- Characterization of equality in `logConcave_unimodal_le`: equality holds iff `j = m - 1` or
`j = m` (Lemma `\ref{lemaG}`, part 1). -/
theorem logConcave_unimodal_eq_iff {G : ℕ → ℝ} (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    G j * (G (m - 1) / G m) ^ j = G (m - 1) ^ m / G m ^ (m - 1) ↔ j = m - 1 ∨ j = m := by
  obtain ⟨hpeak1, hpeak2⟩ := logConcave_unimodal_eq_peak hG hm
  refine ⟨fun heq ↦ ?_, by rintro (rfl | rfl); exacts [hpeak1, hpeak2]⟩
  by_cases hj : j ≤ m - 1
  · rcases eq_or_lt_of_le hj with rfl | hlt
    · exact Or.inl rfl
    · have hlt' := logConcave_unimodal_strictMonoOn hG hG_lc hm
        (Set.mem_Iic.mpr hj) (Set.mem_Iic.mpr (le_refl _)) hlt
      dsimp only at hlt'; linarith
  · rcases eq_or_lt_of_le (show m ≤ j by omega) with rfl | hlt
    · exact Or.inr rfl
    · have hlt' := logConcave_unimodal_strictAntiOn hG hG_lc hm
        (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr (by omega)) hlt
      dsimp only at hlt'; linarith

/-- Strict inequality in `logConcave_unimodal_le` whenever `j ≠ m - 1` and `j ≠ m`
(Lemma `\ref{lemaG}`, part 1). -/
theorem logConcave_unimodal_lt {G : ℕ → ℝ} (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2) {m : ℕ} (hm : 1 ≤ m) {j : ℕ}
    (hj1 : j ≠ m - 1) (hj2 : j ≠ m) :
    G j * (G (m - 1) / G m) ^ j < G (m - 1) ^ m / G m ^ (m - 1) :=
  lt_of_le_of_ne (logConcave_unimodal_le hG hG_lc hm j) fun heq ↦ by
    rw [logConcave_unimodal_eq_iff hG hG_lc hm j] at heq; tauto

/-- Vanishing at infinity `lim_{j → ∞} G j * (G (m - 1) / G m) ^ j = 0` for every `m ≥ 1`
(Lemma `\ref{lemaG}`, part 2). -/
theorem tendsto_logConcave_unimodal_zero {G : ℕ → ℝ} (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun j : ℕ ↦ G j * (G (m - 1) / G m) ^ j) Filter.atTop (nhds 0) := by
  have hsm := strictMono_div_succ hG hG_lc
  set r : ℝ := G (m - 1) / G m; set q : ℝ := (G (m + 1) / G m) * r
  have hr0 : 0 < r := div_pos (hG (m - 1)) (hG m)
  have hq0 : 0 ≤ q := mul_nonneg (div_nonneg (hG (m + 1)).le (hG m).le) hr0.le
  have hq1 : q < 1 := by
    have hlc := hG_lc m hm; have hGm : 0 < G m := hG m
    have hdiv : (G (m + 1) * G (m - 1)) / (G m * G m) < 1 :=
      (div_lt_one (mul_pos hGm hGm)).mpr (by linarith [sq (G m)])
    simpa [q, r, div_mul_div_comm] using hdiv
  have hbound : ∀ k : ℕ, G (m + k) * r ^ (m + k) ≤ (G m * r ^ m) * q ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hratio : G (m + k + 1) / G (m + k) ≤ G (m + 1) / G m := by
        have hle := hsm.monotone (Nat.le_add_right m k)
        rw [div_le_div_iff₀ (hG (m + 1)) (hG (m + k + 1))] at hle
        rw [div_le_div_iff₀ (hG (m + k)) (hG m)]; nlinarith
      have h1 : G (m + k + 1) ≤ (G (m + 1) / G m) * G (m + k) :=
        (div_le_iff₀ (hG (m + k))).mp hratio
      have hstep : G (m + k + 1) * r ^ (m + k + 1) ≤ (G (m + k) * r ^ (m + k)) * q :=
        calc G (m + k + 1) * r ^ (m + k + 1)
            = G (m + k + 1) * (r ^ (m + k) * r) := by rw [pow_succ]
          _ ≤ ((G (m + 1) / G m) * G (m + k)) * (r ^ (m + k) * r) :=
              mul_le_mul_of_nonneg_right h1 (mul_pos (pow_pos hr0 _) hr0).le
          _ = (G (m + k) * r ^ (m + k)) * q := by simp [q]; ring
      calc G (m + (k + 1)) * r ^ (m + (k + 1))
          = G (m + k + 1) * r ^ (m + k + 1) := by ring_nf
        _ ≤ (G (m + k) * r ^ (m + k)) * q := hstep
        _ ≤ ((G m * r ^ m) * q ^ k) * q := mul_le_mul_of_nonneg_right ih hq0
        _ = (G m * r ^ m) * q ^ (k + 1) := by rw [pow_succ]; ring
  have hlim_shift : Filter.Tendsto (fun k : ℕ ↦ G (m + k) * r ^ (m + k))
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun k ↦ mul_nonneg (hG (m + k)).le (pow_nonneg hr0.le _)) hbound
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (G m * r ^ m))
  rw [← tendsto_add_atTop_iff_nat m]; simpa [add_comm] using hlim_shift

end LogConcaveUnimodal

section AsymptoticIntervals

/-- The asymptotic interval `I_{m, n}` (`\eqref{Imn}`):
`{x ∈ ℝ | |x / (-|F(m-1)/F(m)| (G(m-1)/G(m))^{n - K}) - 1| < ε}`. -/
def asympIntervalI (F G : ℕ → ℝ) (K : ℝ) (m n : ℕ) (ε : ℝ) : Set ℝ :=
  {x : ℝ | |x / (-|F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K)) - 1| < ε}

/-- Definitional unfolding of `asympIntervalI`. -/
theorem asympIntervalI_def (F G : ℕ → ℝ) (K : ℝ) (m n : ℕ) (ε : ℝ) :
    asympIntervalI F G K m n ε =
      {x : ℝ | |x / (-|F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K)) - 1| < ε} := rfl

/-- The companion asymptotic interval `I'_{m, n}` (`\eqref{Imn'}`):
`{x ∈ ℝ | |x / (-|F(m)/F(m+1)| (m / (m + 1)) (G(m)/G(m+1))^{n - K}) - 1| < ε}`. -/
def asympIntervalI' (F G : ℕ → ℝ) (K : ℝ) (m n : ℕ) (ε : ℝ) : Set ℝ :=
  {x : ℝ |
    |x / (-|F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
      (G m / G (m + 1)) ^ ((n : ℝ) - K)) - 1| < ε}

/-- Definitional unfolding of `asympIntervalI'`. -/
theorem asympIntervalI'_def (F G : ℕ → ℝ) (K : ℝ) (m n : ℕ) (ε : ℝ) :
    asympIntervalI' F G K m n ε =
      {x : ℝ |
        |x / (-|F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
          (G m / G (m + 1)) ^ ((n : ℝ) - K)) - 1| < ε} := rfl

/-- The signed asymptotic interval `J_{m, n}` (`\eqref{Jmn}`):
`{x ∈ ℝ | |x / (-(F(m-1)/F(m)) (G(m-1)/G(m))^{n - K}) - 1| < ε}`. -/
def asympIntervalJ (F G : ℕ → ℝ) (K : ℝ) (m n : ℕ) (ε : ℝ) : Set ℝ :=
  {x : ℝ | |x / (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)) - 1| < ε}

/-- Definitional unfolding of `asympIntervalJ`. -/
theorem asympIntervalJ_def (F G : ℕ → ℝ) (K : ℝ) (m n : ℕ) (ε : ℝ) :
    asympIntervalJ F G K m n ε =
      {x : ℝ | |x / (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)) - 1| < ε} := rfl

private lemma abs_div_neg_sub_one_lt_iff {c ε x : ℝ} (hc : 0 < c) :
    |x / (-c) - 1| < ε ↔ x ∈ Set.Ioo (-(1 + ε) * c) (-(1 - ε) * c) := by
  have heq : x / (-c) - 1 = -(x + c) / c := by field_simp [hc.ne']; ring
  rw [heq, abs_div, abs_neg, abs_of_pos hc, div_lt_iff₀ hc, abs_lt, Set.mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Explicit open-interval form of `asympIntervalI` (`\eqref{Imn}`). -/
theorem asympIntervalI_eq_Ioo {F G : ℕ → ℝ} {K : ℝ} {m n : ℕ} {ε : ℝ}
    (hFm1 : F (m - 1) ≠ 0) (hFm : F m ≠ 0) (hGm1 : 0 < G (m - 1)) (hGm : 0 < G m) :
    asympIntervalI F G K m n ε =
      Set.Ioo
        (-(1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K))
        (-(1 - ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K)) := by
  ext x; set c : ℝ := |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K)
  have hc : 0 < c :=
    mul_pos (abs_pos.mpr (div_ne_zero hFm1 hFm)) (Real.rpow_pos_of_pos (div_pos hGm1 hGm) _)
  have hmem : x ∈ asympIntervalI F G K m n ε ↔ |x / (-c) - 1| < ε := by
    simp only [asympIntervalI_def, Set.mem_ofPred_eq, c, neg_mul]
  rw [hmem, abs_div_neg_sub_one_lt_iff hc]; simp only [c, mul_assoc]

/-- Explicit open-interval form of `asympIntervalI'` (`\eqref{Imn'}`). -/
theorem asympIntervalI'_eq_Ioo {F G : ℕ → ℝ} {K : ℝ} {m n : ℕ} {ε : ℝ}
    (hm : 1 ≤ m) (hFm : F m ≠ 0) (hFm1 : F (m + 1) ≠ 0)
    (hGm : 0 < G m) (hGm1 : 0 < G (m + 1)) :
    asympIntervalI' F G K m n ε =
      Set.Ioo
        (-(1 + ε) * |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
          (G m / G (m + 1)) ^ ((n : ℝ) - K))
        (-(1 - ε) * |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
          (G m / G (m + 1)) ^ ((n : ℝ) - K)) := by
  ext x; have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  set c : ℝ := |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
    (G m / G (m + 1)) ^ ((n : ℝ) - K)
  have hc : 0 < c :=
    mul_pos (mul_pos (abs_pos.mpr (div_ne_zero hFm hFm1)) (div_pos hm_pos (by linarith)))
      (Real.rpow_pos_of_pos (div_pos hGm hGm1) _)
  have hmem : x ∈ asympIntervalI' F G K m n ε ↔ |x / (-c) - 1| < ε := by
    simp only [asympIntervalI'_def, Set.mem_ofPred_eq, c, neg_mul]
  rw [hmem, abs_div_neg_sub_one_lt_iff hc]; simp only [c, mul_assoc]

/-- Distance characterization of `asympIntervalJ`. -/
theorem mem_asympIntervalJ_iff {F G : ℕ → ℝ} {K : ℝ} {m n : ℕ} {ε x : ℝ}
    (hFm1 : F (m - 1) ≠ 0) (hFm : F m ≠ 0) (hGm1 : 0 < G (m - 1)) (hGm : 0 < G m) :
    x ∈ asympIntervalJ F G K m n ε ↔
      |x - (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K))| <
        ε * (|F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K)) := by
  set z : ℝ := -(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)
  have hGrpow : 0 < (G (m - 1) / G m) ^ ((n : ℝ) - K) :=
    Real.rpow_pos_of_pos (div_pos hGm1 hGm) _
  have hz_abs : |z| = |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) := by
    simp [z, abs_mul, abs_of_pos hGrpow]
  have hz_ne : z ≠ 0 := by
    rw [← abs_pos, hz_abs]; exact mul_pos (abs_pos.mpr (div_ne_zero hFm1 hFm)) hGrpow
  have hmem : x ∈ asympIntervalJ F G K m n ε ↔ |x / z - 1| < ε := by
    simp only [asympIntervalJ_def, Set.mem_ofPred_eq, z]
  have hsub : x / z - 1 = (x - z) / z := by field_simp [hz_ne]
  rw [hmem, hsub, abs_div, div_lt_iff₀ (abs_pos.mpr hz_ne), hz_abs]

/-- `asympIntervalJ` as an open interval between its two endpoints
`-(1 ∓ ε) (F(m-1)/F(m)) (G(m-1)/G(m))^{n - K}`. -/
theorem asympIntervalJ_eq_Ioo_endpoints {F G : ℕ → ℝ} {K : ℝ} {m n : ℕ} {ε : ℝ}
    (hFm1 : F (m - 1) ≠ 0) (hFm : F m ≠ 0) (hGm1 : 0 < G (m - 1)) (hGm : 0 < G m)
    (hε0 : 0 < ε) :
    let e₁ := -(1 - ε) * (F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)
    let e₂ := -(1 + ε) * (F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)
    asympIntervalJ F G K m n ε = Set.Ioo (min e₁ e₂) (max e₁ e₂) := by
  dsimp only; ext x
  rw [mem_asympIntervalJ_iff hFm1 hFm hGm1 hGm, Set.mem_Ioo]
  set q : ℝ := (F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)
  have hGrpow : 0 < (G (m - 1) / G m) ^ ((n : ℝ) - K) :=
    Real.rpow_pos_of_pos (div_pos hGm1 hGm) _
  have hq_abs : |q| = |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) := by
    simp [q, abs_mul, abs_of_pos hGrpow]
  rw [← hq_abs, abs_lt,
    show -(1 - ε) * (F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K) = -q + ε * q by
      simp [q]; ring,
    show -(1 + ε) * (F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K) = -q - ε * q by
      simp [q]; ring]
  rcases le_or_gt 0 q with hq | hq
  · rw [abs_of_nonneg hq, min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · rw [abs_of_neg hq, min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- If `x ∈ J_{m, n}`, then `-|x| ∈ I_{m, n}`. -/
theorem neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ {F G : ℕ → ℝ} {K : ℝ} {m n : ℕ} {ε x : ℝ}
    (hFm1 : F (m - 1) ≠ 0) (hFm : F m ≠ 0) (hGm1 : 0 < G (m - 1)) (hGm : 0 < G m)
    (hx : x ∈ asympIntervalJ F G K m n ε) :
    -|x| ∈ asympIntervalI F G K m n ε := by
  rw [mem_asympIntervalJ_iff hFm1 hFm hGm1 hGm] at hx
  rw [asympIntervalI_eq_Ioo hFm1 hFm hGm1 hGm, Set.mem_Ioo]
  set z : ℝ := -(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)
  have hz_abs : |z| = |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) := by
    simp [z, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (div_pos hGm1 hGm) _)]
  have h1 := abs_sub_abs_le_abs_sub z x; rw [abs_sub_comm] at h1
  have h2 := abs_sub_abs_le_abs_sub x z
  simp only [mul_assoc] at hx ⊢; rw [← hz_abs] at hx ⊢; exact ⟨by linarith, by linarith⟩

/-- When `F(m - 1) / F(m) > 0`, `J_{m, n} = I_{m, n}`. -/
theorem asympIntervalJ_eq_asympIntervalI_of_pos {F G : ℕ → ℝ} {K : ℝ} {m n : ℕ} {ε : ℝ}
    (hpos : 0 < F (m - 1) / F m) :
    asympIntervalJ F G K m n ε = asympIntervalI F G K m n ε := by
  simp [asympIntervalJ, asympIntervalI, abs_of_pos hpos]

/-- Lemma `\ref{lemaImn}`, part 1: for `m ≥ 1`, `0 < ε < 1 / (2 m + 1)`, and every `n : ℕ`,
`I_{m + 1, n} ≺ I'_{m, n}` (`sSup I_{m + 1, n} < sInf I'_{m, n}` and elementwise `x < y`). -/
theorem asympIntervalI_succ_lt_asympIntervalI' {F G : ℕ → ℝ} {K : ℝ} {m n : ℕ} {ε : ℝ}
    (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j) (hm : 1 ≤ m) (hε0 : 0 < ε)
    (hε1 : ε < 1 / (2 * (m : ℝ) + 1)) :
    sSup (asympIntervalI F G K (m + 1) n ε) < sInf (asympIntervalI' F G K m n ε) ∧
      ∀ x ∈ asympIntervalI F G K (m + 1) n ε, ∀ y ∈ asympIntervalI' F G K m n ε, x < y := by
  rw [asympIntervalI_eq_Ioo (by simpa using hF m) (hF (m + 1))
    (by simpa using hG m) (hG (m + 1)),
    asympIntervalI'_eq_Ioo hm (hF m) (hF (m + 1)) (hG m) (hG (m + 1))]
  simp only [Nat.add_sub_cancel]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hε_bound : (1 + ε) * ((m : ℝ) / ((m : ℝ) + 1)) < 1 - ε := by
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (m : ℝ) + 1)] at hε1
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < (m : ℝ) + 1)]; nlinarith
  have hscale : 0 < |F m / F (m + 1)| * (G m / G (m + 1)) ^ ((n : ℝ) - K) :=
    mul_pos (abs_pos.mpr (div_ne_zero (hF m) (hF (m + 1))))
      (Real.rpow_pos_of_pos (div_pos (hG m) (hG (m + 1))) _)
  have hscale' : 0 < |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
      (G m / G (m + 1)) ^ ((n : ℝ) - K) :=
    mul_pos (mul_pos (abs_pos.mpr (div_ne_zero (hF m) (hF (m + 1))))
      (div_pos hm_pos (by linarith)))
      (Real.rpow_pos_of_pos (div_pos (hG m) (hG (m + 1))) _)
  have hlt₁ : -(1 + ε) * |F m / F (m + 1)| * (G m / G (m + 1)) ^ ((n : ℝ) - K) <
      -(1 - ε) * |F m / F (m + 1)| * (G m / G (m + 1)) ^ ((n : ℝ) - K) := by nlinarith
  have hlt₂ : -(1 + ε) * |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
        (G m / G (m + 1)) ^ ((n : ℝ) - K) <
      -(1 - ε) * |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
        (G m / G (m + 1)) ^ ((n : ℝ) - K) := by nlinarith
  have hgap : -(1 - ε) * |F m / F (m + 1)| * (G m / G (m + 1)) ^ ((n : ℝ) - K) <
      -(1 + ε) * |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
        (G m / G (m + 1)) ^ ((n : ℝ) - K) := by
    have hmul := mul_lt_mul_of_pos_right hε_bound hscale
    linarith
  rw [csSup_Ioo hlt₁, csInf_Ioo hlt₂]
  refine ⟨hgap, fun x hx y hy ↦ ?_⟩
  rw [Set.mem_Ioo] at hx hy
  linarith [hx.2, hy.1, hgap]

/-- For `r > 1` and `K : ℝ`, `n ↦ r ^ (n - K)` tends to `+∞` as `n → ∞`. -/
lemma tendsto_rpow_nat_sub_atTop {r : ℝ} (hr : 1 < r) (K : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ r ^ ((n : ℝ) - K)) Filter.atTop Filter.atTop := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have heq : (fun n : ℕ ↦ r ^ ((n : ℝ) - K)) = (fun n : ℕ ↦ r ^ (-K) * r ^ n) := by
    ext n; rw [sub_eq_add_neg, Real.rpow_add hr0, mul_comm, Real.rpow_natCast]
  rw [heq]; exact Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hr0 _)
    (tendsto_pow_atTop_atTop_of_one_lt hr)

/-- Lemma `\ref{lemaImn}`, part 2: for `m ≥ 1` and `0 < ε₀ < 1`, there exists `n₀ : ℕ` such
that for every `n > n₀` and `0 < ε < ε₀`, `I'_{m, n} ≺ I_{m, n}`
(`sSup I'_{m, n} < sInf I_{m, n}` and elementwise `x < y`). -/
theorem eventually_asympIntervalI'_lt_asympIntervalI {F G : ℕ → ℝ} {K : ℝ}
    (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m : ℕ} (hm : 1 ≤ m) {ε₀ : ℝ} (hε₀1 : ε₀ < 1) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ ε, 0 < ε → ε < ε₀ →
      sSup (asympIntervalI' F G K m n ε) < sInf (asympIntervalI F G K m n ε) ∧
        ∀ x ∈ asympIntervalI' F G K m n ε, ∀ y ∈ asympIntervalI F G K m n ε, x < y := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have h1mε₀ : 0 < 1 - ε₀ := by linarith
  have hr : 1 < G m ^ 2 / (G (m - 1) * G (m + 1)) :=
    (one_lt_div (mul_pos (hG (m - 1)) (hG (m + 1)))).mpr (hG_lc m hm)
  set B : ℝ := ((1 + ε₀) / (1 - ε₀)) * |F (m - 1) * F (m + 1) / F m ^ 2| *
    (((m : ℝ) + 1) / (m : ℝ))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_nat_sub_atTop hr K).eventually_gt_atTop B)
  refine ⟨n₀, fun n hn ε hε0 hεε₀ ↦ ?_⟩
  rw [asympIntervalI'_eq_Ioo hm (hF m) (hF (m + 1)) (hG m) (hG (m + 1)),
    asympIntervalI_eq_Ioo (hF (m - 1)) (hF m) (hG (m - 1)) (hG m)]
  have h1mε : 0 < 1 - ε := by linarith
  have hε_mon : (1 + ε) / (1 - ε) < (1 + ε₀) / (1 - ε₀) := by
    rw [div_lt_div_iff₀ h1mε h1mε₀]; nlinarith
  have hF_pos : 0 < |F (m - 1) * F (m + 1) / F m ^ 2| :=
    abs_pos.mpr (div_ne_zero (mul_ne_zero (hF (m - 1)) (hF (m + 1))) (pow_ne_zero 2 (hF m)))
  have hB_lt : ((1 + ε) / (1 - ε)) * |F (m - 1) * F (m + 1) / F m ^ 2| *
      (((m : ℝ) + 1) / (m : ℝ)) < (G m ^ 2 / (G (m - 1) * G (m + 1))) ^ ((n : ℝ) - K) :=
    lt_trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hε_mon hF_pos)
      (div_pos hm1_pos hm_pos)) (hn₀ n (by omega))
  have hG1 : 0 < (G (m - 1) / G m) ^ ((n : ℝ) - K) :=
    Real.rpow_pos_of_pos (div_pos (hG (m - 1)) (hG m)) _
  have hr_split : (G m ^ 2 / (G (m - 1) * G (m + 1))) ^ ((n : ℝ) - K) =
      (G m / G (m + 1)) ^ ((n : ℝ) - K) / (G (m - 1) / G m) ^ ((n : ℝ) - K) := by
    have hbase : G m ^ 2 / (G (m - 1) * G (m + 1)) = (G m / G (m + 1)) / (G (m - 1) / G m) := by
      field_simp [(hG (m - 1)).ne', (hG m).ne', (hG (m + 1)).ne']
    rw [hbase, Real.div_rpow (div_nonneg (hG m).le (hG (m + 1)).le)
      (div_nonneg (hG (m - 1)).le (hG m).le)]
  have hF_split : |F (m - 1) * F (m + 1) / F m ^ 2| = |F (m - 1) / F m| / |F m / F (m + 1)| := by
    rw [← abs_div]; congr 1; field_simp [hF m, hF (m + 1)]
  rw [hr_split, lt_div_iff₀ hG1, hF_split] at hB_lt
  have hB_lt' := mul_lt_mul_of_pos_right hB_lt h1mε
  have hB_eq : (1 + ε) / (1 - ε) * (|F (m - 1) / F m| / |F m / F (m + 1)|) *
      (((m : ℝ) + 1) / (m : ℝ)) * (G (m - 1) / G m) ^ ((n : ℝ) - K) * (1 - ε) =
      (1 + ε) * (|F (m - 1) / F m| / |F m / F (m + 1)|) *
        (((m : ℝ) + 1) / (m : ℝ)) * (G (m - 1) / G m) ^ ((n : ℝ) - K) := by
    field_simp [h1mε.ne']
  rw [hB_eq] at hB_lt'
  have hFm_ratio : 0 < |F m / F (m + 1)| := abs_pos.mpr (div_ne_zero (hF m) (hF (m + 1)))
  have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hB_lt' hFm_ratio) hm_pos
  have heq1 : (1 + ε) * (|F (m - 1) / F m| / |F m / F (m + 1)|) *
      (((m : ℝ) + 1) / (m : ℝ)) * (G (m - 1) / G m) ^ ((n : ℝ) - K) *
      |F m / F (m + 1)| * (m : ℝ) =
      (1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) * ((m : ℝ) + 1) := by
    field_simp [hFm_ratio.ne', hm_pos.ne']
  have heq2 : (G m / G (m + 1)) ^ ((n : ℝ) - K) * (1 - ε) * |F m / F (m + 1)| * (m : ℝ) =
      (1 - ε) * |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
        (G m / G (m + 1)) ^ ((n : ℝ) - K) * ((m : ℝ) + 1) := by field_simp [hm1_pos.ne']
  rw [heq1, heq2] at hmul
  have hgap' : -(1 - ε) * |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
        (G m / G (m + 1)) ^ ((n : ℝ) - K) <
      -(1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) := by
    have hlt := lt_of_mul_lt_mul_right hmul hm1_pos.le
    linarith
  have hscale₁ : 0 < |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
      (G m / G (m + 1)) ^ ((n : ℝ) - K) :=
    mul_pos (mul_pos hFm_ratio (div_pos hm_pos hm1_pos))
      (Real.rpow_pos_of_pos (div_pos (hG m) (hG (m + 1))) _)
  have hscale₂ : 0 < |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) :=
    mul_pos (abs_pos.mpr (div_ne_zero (hF (m - 1)) (hF m))) hG1
  have hlt₁ : -(1 + ε) * |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
        (G m / G (m + 1)) ^ ((n : ℝ) - K) <
      -(1 - ε) * |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) *
        (G m / G (m + 1)) ^ ((n : ℝ) - K) := by nlinarith
  have hlt₂ : -(1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) <
      -(1 - ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) := by nlinarith
  rw [csSup_Ioo hlt₁, csInf_Ioo hlt₂]
  refine ⟨hgap', fun x hx y hy ↦ ?_⟩
  rw [Set.mem_Ioo] at hx hy
  linarith [hx.2, hy.1, hgap']

/-- For any `0 < ε < 1` and `1 ≤ k < m`, eventually `I_{m, n} ≺ I_{k, n}` as `n → ∞`. -/
theorem eventually_asympIntervalI_lt_of_lt {F G : ℕ → ℝ} {K : ℝ}
    (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ x ∈ asympIntervalI F G K m n ε, ∀ y ∈ asympIntervalI F G K k n ε, x < y := by
  have hsm := strictMono_div_succ hG hG_lc
  have hq_lt : G (k - 1) / G k < G (m - 1) / G m := by
    have h1 := hsm (show k - 1 < m - 1 by omega)
    dsimp only at h1; rwa [show k - 1 + 1 = k by omega, show m - 1 + 1 = m by omega] at h1
  have hGk : 0 < G (k - 1) / G k := div_pos (hG (k - 1)) (hG k)
  have hGm : 0 < G (m - 1) / G m := div_pos (hG (m - 1)) (hG m)
  have hr : 1 < (G (m - 1) / G m) / (G (k - 1) / G k) := (one_lt_div hGk).mpr hq_lt
  set B : ℝ := ((1 + ε) / (1 - ε)) * (|F (k - 1) / F k| / |F (m - 1) / F m|)
  refine ((tendsto_rpow_nat_sub_atTop hr K).eventually_gt_atTop B).mono fun n hn x hx y hy ↦ ?_
  rw [asympIntervalI_eq_Ioo (hF (m - 1)) (hF m) (hG (m - 1)) (hG m), Set.mem_Ioo] at hx
  rw [asympIntervalI_eq_Ioo (hF (k - 1)) (hF k) (hG (k - 1)) (hG k), Set.mem_Ioo] at hy
  have h1mε : 0 < 1 - ε := by linarith
  have hFm_pos : 0 < |F (m - 1) / F m| := abs_pos.mpr (div_ne_zero (hF (m - 1)) (hF m))
  have hGk_rpow : 0 < (G (k - 1) / G k) ^ ((n : ℝ) - K) := Real.rpow_pos_of_pos hGk _
  rw [Real.div_rpow hGm.le hGk.le, lt_div_iff₀ hGk_rpow] at hn
  have hn' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hn h1mε) hFm_pos
  have heq : B * (G (k - 1) / G k) ^ ((n : ℝ) - K) * (1 - ε) * |F (m - 1) / F m| =
      (1 + ε) * |F (k - 1) / F k| * (G (k - 1) / G k) ^ ((n : ℝ) - K) := by
    simp only [B]; field_simp [h1mε.ne', hFm_pos.ne']
  rw [heq] at hn'
  have hn'' : (1 + ε) * |F (k - 1) / F k| * (G (k - 1) / G k) ^ ((n : ℝ) - K) <
      (1 - ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) := by linarith
  linarith [hx.2, hy.1, hn'']

/-- For any `0 < ε < 1` and `N ≥ 1`, the intervals `J_{1, n}, ..., J_{N, n}` are eventually
pairwise disjoint as `n → ∞`. -/
theorem eventually_asympIntervalJ_pairwiseDisjoint {F G : ℕ → ℝ} {K : ℝ}
    (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {N : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Finset.Icc 1 N : Set ℕ).PairwiseDisjoint (fun m ↦ asympIntervalJ F G K m n ε) := by
  have hall : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 N, k < m →
        ∀ x ∈ asympIntervalI F G K m n ε, ∀ y ∈ asympIntervalI F G K k n ε, x < y := by
    rw [Finset.eventually_all]; intro k hk; rw [Finset.eventually_all]; intro m _
    by_cases hkm : k < m
    · exact (eventually_asympIntervalI_lt_of_lt hF hG hG_lc (Finset.mem_Icc.mp hk).1 hkm
        hε0 hε1).mono fun n hn _ x hx y hy ↦ hn x hx y hy
    · exact Filter.Eventually.of_forall fun _ hlt ↦ absurd hlt hkm
  refine hall.mono fun n hn k hk m hm hne ↦ Set.disjoint_left.mpr fun x hxk hxm ↦ ?_
  have h1 := neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ (hF (k - 1)) (hF k)
    (hG (k - 1)) (hG k) hxk
  have h2 := neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ (hF (m - 1)) (hF m)
    (hG (m - 1)) (hG m) hxm
  rcases lt_or_gt_of_ne hne with hkm | hmk
  · exact lt_irrefl _ (hn k hk m hm hkm (-|x|) h2 (-|x|) h1)
  · exact lt_irrefl _ (hn m hm k hk hmk (-|x|) h1 (-|x|) h2)

end AsymptoticIntervals

section TruncatedAsymptoticPolys

/-- Truncated asymptotic polynomial `Q_{n, N}(x) = ∑_{j=0}^N F(j) G(j)^{n - K} τ_j(n) x^j`
from Lemma `\ref{lemaQn>d}`. -/
def truncAsympPoly (F G : ℕ → ℝ) (K : ℝ) (τ : ℕ → ℕ → ℝ) (n N : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (N + 1), C (F j * G j ^ ((n : ℝ) - K) * τ j n) * X ^ j

/-- Definitional unfolding of `truncAsympPoly`. -/
theorem truncAsympPoly_def (F G : ℕ → ℝ) (K : ℝ) (τ : ℕ → ℕ → ℝ) (n N : ℕ) :
    truncAsympPoly F G K τ n N =
      ∑ j ∈ Finset.range (N + 1), C (F j * G j ^ ((n : ℝ) - K) * τ j n) * X ^ j := rfl

/-- Coefficients of `truncAsympPoly`. -/
theorem coeff_truncAsympPoly (F G : ℕ → ℝ) (K : ℝ) (τ : ℕ → ℕ → ℝ) (n N j : ℕ) :
    (truncAsympPoly F G K τ n N).coeff j =
      if j ≤ N then F j * G j ^ ((n : ℝ) - K) * τ j n else 0 := by
  rw [truncAsympPoly_def, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), Finset.sum_eq_single j
      (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), Finset.sum_eq_zero fun x hx ↦
      ite_eq_right_iff.mpr fun h ↦ by
        subst h; exact absurd (Nat.le_of_lt_succ (Finset.mem_range.mp hx)) hj]

/-- Evaluation of `truncAsympPoly` at `x : ℝ`. -/
theorem eval_truncAsympPoly (F G : ℕ → ℝ) (K : ℝ) (τ : ℕ → ℕ → ℝ) (n N : ℕ) (x : ℝ) :
    (truncAsympPoly F G K τ n N).eval x =
      ∑ j ∈ Finset.range (N + 1), F j * G j ^ ((n : ℝ) - K) * τ j n * x ^ j := by
  rw [truncAsympPoly_def, ← coe_evalRingHom, map_sum]
  simp [coe_evalRingHom]

/-- Two disjoint nonempty open intervals `(a₁, b₁)` and `(a₂, b₂)` in `ℝ` satisfy `b₁ ≤ a₂` or
`b₂ ≤ a₁`. -/
lemma disjoint_Ioo_le_or_le {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (hdisj : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)) : b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  by_contra hnot; push Not at hnot
  have hmid : max a₁ a₂ < min b₁ b₂ := max_lt (lt_min h1 hnot.2) (lt_min hnot.1 h2)
  set M := max a₁ a₂; set m := min b₁ b₂
  have hmid' : M < m := hmid
  have h1' : M < (M + m) / 2 := by linarith
  have h2' : (M + m) / 2 < m := by linarith
  exact Set.disjoint_left.mp hdisj
    ⟨lt_of_le_of_lt (le_max_left a₁ a₂) h1', lt_of_lt_of_le h2' (min_le_left b₁ b₂)⟩
    ⟨lt_of_le_of_lt (le_max_right a₁ a₂) h1', lt_of_lt_of_le h2' (min_le_right b₁ b₂)⟩

private lemma multiset_prod_le_prod {α : Type*} (s : Multiset α) {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hfx := hf x (Multiset.mem_cons_self x s)
    have hgx := le_trans hfx (hfg x (Multiset.mem_cons_self x s))
    have hfs : 0 ≤ (s.map f).prod := Multiset.prod_nonneg fun y hy ↦ by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy; exact hf r (Multiset.mem_cons_of_mem hr)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (hfg x (Multiset.mem_cons_self x s))
      (ih (fun r hr ↦ hf r (Multiset.mem_cons_of_mem hr))
        (fun r hr ↦ hfg r (Multiset.mem_cons_of_mem hr))) hfs hgx

private lemma multiset_prod_rpow_mul {α : Type*} (s : Multiset α) {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x) (a b : ℝ) :
    (s.map f).prod ^ a * (s.map g).prod ^ b = (s.map fun x ↦ f x ^ a * g x ^ b).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hfx := hf x (Multiset.mem_cons_self x s); have hgx := hg x (Multiset.mem_cons_self x s)
    have hfs : 0 ≤ (s.map f).prod := Multiset.prod_nonneg fun y hy ↦ by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy; exact hf r (Multiset.mem_cons_of_mem hr)
    have hgs : 0 ≤ (s.map g).prod := Multiset.prod_nonneg fun y hy ↦ by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy; exact hg r (Multiset.mem_cons_of_mem hr)
    simp only [Multiset.map_cons, Multiset.prod_cons, Real.mul_rpow hfx hfs, Real.mul_rpow hgx hgs]
    rw [← ih (fun r hr ↦ hf r (Multiset.mem_cons_of_mem hr))
      (fun r hr ↦ hg r (Multiset.mem_cons_of_mem hr))]; ring

private lemma abs_eval_eq_abs_leadingCoeff_mul_prod_roots {p : ℝ[X]} (hsp : p.Splits) (x : ℝ) :
    |p.eval x| = |p.leadingCoeff| * (p.roots.map fun r ↦ |x - r|).prod := by
  conv_lhs => rw [hsp.eq_prod_roots]
  rw [eval_mul, eval_C, abs_mul, eval_multiset_prod, Multiset.map_map]; congr 1
  induction p.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, abs_mul, Function.comp_apply,
      eval_sub, eval_X, eval_C] at ih ⊢
    rw [ih]

private lemma abs_eval_ge_min_endpoints_of_splits {p : ℝ[X]} (hsp : p.Splits) {u v : ℝ}
    (huv : u ≤ v) (hno : ∀ r ∈ p.roots, r ∉ Set.Icc u v) {x : ℝ} (hx : x ∈ Set.Icc u v) :
    min |p.eval u| |p.eval v| ≤ |p.eval x| := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · have : x = u := le_antisymm hx.2 hx.1; subst this; simp
  set t : ℝ := (x - u) / (v - u); have hvu : 0 < v - u := sub_pos.mpr hlt
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hvu.le
  have ht1 : t ≤ 1 := (div_le_one hvu).mpr (sub_le_sub_right hx.2 u)
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hx_comb : x = (1 - t) * u + t * v := by simp only [t]; field_simp [hvu.ne']; ring
  have hprod_le : (p.roots.map fun r ↦ |u - r|).prod ^ (1 - t) *
      (p.roots.map fun r ↦ |v - r|).prod ^ t ≤ (p.roots.map fun r ↦ |x - r|).prod := by
    rw [multiset_prod_rpow_mul _ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)]
    refine multiset_prod_le_prod _ (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) fun r hr ↦ ?_
    have hlin : |x - r| = (1 - t) * |u - r| + t * |v - r| := by
      rcases lt_or_ge r u with hru | hru
      · rw [abs_of_pos (by linarith [hx.1]), abs_of_pos (by linarith),
          abs_of_pos (by linarith [hx.1]), hx_comb]; ring
      · have hvr : v < r := not_le.mp fun hrv ↦ hno r hr ⟨hru, hrv⟩
        rw [abs_sub_comm x r, abs_sub_comm u r, abs_sub_comm v r,
          abs_of_pos (by linarith [hx.2]), abs_of_pos (by linarith),
          abs_of_pos (by linarith [hx.2]), hx_comb]; ring
    rw [hlin]; exact Real.geom_mean_le_arith_mean2_weighted h1t0 ht0 (abs_nonneg _) (abs_nonneg _)
      (sub_add_cancel 1 t)
  have heval_gm : |p.eval u| ^ (1 - t) * |p.eval v| ^ t ≤ |p.eval x| := by
    rw [abs_eval_eq_abs_leadingCoeff_mul_prod_roots hsp u,
      abs_eval_eq_abs_leadingCoeff_mul_prod_roots hsp v,
      abs_eval_eq_abs_leadingCoeff_mul_prod_roots hsp x,
      Real.mul_rpow (abs_nonneg _) (Multiset.prod_nonneg fun y hy ↦ by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy; exact abs_nonneg _),
      Real.mul_rpow (abs_nonneg _) (Multiset.prod_nonneg fun y hy ↦ by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy; exact abs_nonneg _),
      show |p.leadingCoeff| ^ (1 - t) * (p.roots.map fun r ↦ |u - r|).prod ^ (1 - t) *
          (|p.leadingCoeff| ^ t * (p.roots.map fun r ↦ |v - r|).prod ^ t) =
        (|p.leadingCoeff| ^ (1 - t) * |p.leadingCoeff| ^ t) *
          ((p.roots.map fun r ↦ |u - r|).prod ^ (1 - t) *
            (p.roots.map fun r ↦ |v - r|).prod ^ t) by ring,
      ← Real.rpow_add_of_nonneg (abs_nonneg _) h1t0 ht0, sub_add_cancel, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
  set A : ℝ := min |p.eval u| |p.eval v|; have hA0 : 0 ≤ A := le_min (abs_nonneg _) (abs_nonneg _)
  calc A = A ^ (1 - t) * A ^ t := by
        rw [← Real.rpow_add_of_nonneg hA0 h1t0 ht0, sub_add_cancel, Real.rpow_one]
    _ ≤ |p.eval u| ^ (1 - t) * |p.eval v| ^ t :=
        mul_le_mul (Real.rpow_le_rpow hA0 (min_le_left _ _) h1t0)
          (Real.rpow_le_rpow hA0 (min_le_right _ _) ht0)
          (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg (abs_nonneg _) _)
    _ ≤ |p.eval x| := heval_gm

private lemma allRealSimpleZeros_and_roots_in_intervals {p : ℝ[X]} (hp0 : p ≠ 0) {N : ℕ}
    (hdeg : p.natDegree = N) {a b : ℕ → ℝ}
    (hdisj : (Finset.Icc 1 N : Set ℕ).PairwiseDisjoint (fun m ↦ Set.Ioo (a m) (b m)))
    (hroot : ∀ m ∈ Finset.Icc 1 N, ∃ r ∈ Set.Ioo (a m) (b m), p.eval r = 0) :
    AllRealSimpleZeros p ∧
      (∀ m ∈ Finset.Icc 1 N, ∃! r ∈ Set.Ioo (a m) (b m), p.eval r = 0) ∧
      (∀ r ∈ p.roots, ∃ m ∈ Finset.Icc 1 N, r ∈ Set.Ioo (a m) (b m)) := by
  choose z hz_mem hz_eval using fun m (hm : m ∈ Finset.Icc 1 N) ↦ hroot m hm
  set Z : Finset ℝ := (Finset.Icc 1 N).attach.image fun m ↦ z m.1 m.2
  have hZ_sub : Z ⊆ realZeroSet p := fun r hr ↦ by
    obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hr
    exact (mem_realZeroSet_iff hp0).mpr (hz_eval m hm)
  have hZ_card : Z.card = N := by
    rw [Finset.card_image_of_injective]; · simp
    · intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
      by_contra hne
      have hne' : m₁ ≠ m₂ := fun h ↦ hne (Subtype.ext h)
      have hz_eq : z m₁ hm₁ = z m₂ hm₂ := heq
      exact Set.disjoint_left.mp (hdisj hm₁ hm₂ hne') (hz_mem m₁ hm₁) (hz_eq ▸ hz_mem m₂ hm₂)
  have hcard_le : (realZeroSet p).card ≤ N := by
    rw [← hdeg]; exact le_trans (Multiset.toFinset_card_le _) (card_roots' p)
  have hZ_eq : Z = realZeroSet p := Finset.eq_of_subset_of_card_le hZ_sub (by omega)
  refine ⟨allRealSimpleZeros_iff_card_eq_natDegree.mpr ⟨hp0, by rw [← hZ_eq, hZ_card, hdeg]⟩,
    fun m hm ↦ ?_, fun r hr ↦ ?_⟩
  · refine ⟨z m hm, ⟨hz_mem m hm, hz_eval m hm⟩, fun y ⟨hyJ, hy0⟩ ↦ ?_⟩
    have hyZ : y ∈ Z := hZ_eq ▸ (mem_realZeroSet_iff hp0).mpr hy0
    obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hyZ
    by_cases hkm : k = m; · subst hkm; rfl
    · exact absurd hyJ (Set.disjoint_left.mp (hdisj hk hm hkm) (hz_mem k hk))
  · have hrZ : r ∈ Z := hZ_eq ▸ Multiset.mem_toFinset.mpr hr
    obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hrZ
    exact ⟨m, hm, hz_mem m hm⟩

private lemma abs_eval_ge_min_endpoints_outside_intervals {p : ℝ[X]} (hp0 : p ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) (hdeg : p.natDegree = N) {a b : ℕ → ℝ}
    (hdisj : (Finset.Icc 1 N : Set ℕ).PairwiseDisjoint (fun m ↦ Set.Ioo (a m) (b m)))
    (hroot : ∀ m ∈ Finset.Icc 1 N, ∃ r ∈ Set.Ioo (a m) (b m), p.eval r = 0)
    {x : ℝ} (hx : x ∉ ⋃ m ∈ Finset.Icc 1 N, Set.Ioo (a m) (b m)) :
    ∃ m ∈ Finset.Icc 1 N, min |p.eval (a m)| |p.eval (b m)| ≤ |p.eval x| := by
  obtain ⟨⟨_, hsp, _⟩, _, hroots_in⟩ :=
    allRealSimpleZeros_and_roots_in_intervals hp0 hdeg hdisj hroot
  have hx_not_mem : ∀ m ∈ Finset.Icc 1 N, x ≤ a m ∨ b m ≤ x := fun m hm ↦ by
    by_contra hnot; push Not at hnot; exact hx (Set.mem_iUnion₂.mpr ⟨m, hm, hnot⟩)
  have hIcc_ne : (Finset.Icc 1 N).Nonempty := Finset.nonempty_Icc.mpr hN
  by_cases hleft : ∀ m ∈ Finset.Icc 1 N, x ≤ a m
  · set Sa : Finset ℝ := (Finset.Icc 1 N).image a
    have hSa_ne : Sa.Nonempty := hIcc_ne.image a
    obtain ⟨m₀, hm₀, ham₀⟩ := Finset.mem_image.mp (Finset.min'_mem Sa hSa_ne)
    refine ⟨m₀, hm₀, le_trans (min_le_left _ _) ?_⟩
    rw [abs_eval_eq_abs_leadingCoeff_mul_prod_roots hsp (a m₀),
      abs_eval_eq_abs_leadingCoeff_mul_prod_roots hsp x]
    refine mul_le_mul_of_nonneg_left
      (multiset_prod_le_prod _ (fun _ _ ↦ abs_nonneg _) fun r hr ↦ ?_) (abs_nonneg _)
    obtain ⟨m, hm, hrm⟩ := hroots_in r hr
    have ham₀_le : a m₀ ≤ a m :=
      ham₀.trans_le (Finset.min'_le Sa (a m) (Finset.mem_image.mpr ⟨m, hm, rfl⟩))
    have har : a m₀ < r := lt_of_le_of_lt ham₀_le hrm.1
    rw [abs_sub_comm (a m₀) r, abs_sub_comm x r,
      abs_of_pos (by linarith), abs_of_pos (by linarith [hleft m₀ hm₀])]; linarith [hleft m₀ hm₀]
  by_cases hright : ∀ m ∈ Finset.Icc 1 N, b m ≤ x
  · set Sb : Finset ℝ := (Finset.Icc 1 N).image b
    have hSb_ne : Sb.Nonempty := hIcc_ne.image b
    obtain ⟨m₀, hm₀, hbm₀⟩ := Finset.mem_image.mp (Finset.max'_mem Sb hSb_ne)
    refine ⟨m₀, hm₀, le_trans (min_le_right _ _) ?_⟩
    rw [abs_eval_eq_abs_leadingCoeff_mul_prod_roots hsp (b m₀),
      abs_eval_eq_abs_leadingCoeff_mul_prod_roots hsp x]
    refine mul_le_mul_of_nonneg_left
      (multiset_prod_le_prod _ (fun _ _ ↦ abs_nonneg _) fun r hr ↦ ?_) (abs_nonneg _)
    obtain ⟨m, hm, hrm⟩ := hroots_in r hr
    have hbm_le : b m ≤ b m₀ :=
      (Finset.le_max' Sb (b m) (Finset.mem_image.mpr ⟨m, hm, rfl⟩)).trans_eq hbm₀.symm
    have hrb : r < b m₀ := lt_of_lt_of_le hrm.2 hbm_le
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith [hright m₀ hm₀])]
    linarith [hright m₀ hm₀]
  push Not at hleft hright
  obtain ⟨mL, hmL, hxmL⟩ := hleft; obtain ⟨mR, hmR, hxmR⟩ := hright
  set S_left : Finset ℝ := (Finset.Icc 1 N).filter (fun m ↦ b m ≤ x) |>.image b
  set S_right : Finset ℝ := (Finset.Icc 1 N).filter (fun m ↦ x ≤ a m) |>.image a
  have hSL_ne : S_left.Nonempty := ⟨b mL, Finset.mem_image.mpr
    ⟨mL, Finset.mem_filter.mpr ⟨hmL, (hx_not_mem mL hmL).resolve_left (not_le.mpr hxmL)⟩, rfl⟩⟩
  have hSR_ne : S_right.Nonempty := ⟨a mR, Finset.mem_image.mpr
    ⟨mR, Finset.mem_filter.mpr ⟨hmR, (hx_not_mem mR hmR).resolve_right (not_le.mpr hxmR)⟩, rfl⟩⟩
  set u : ℝ := S_left.max' hSL_ne; set v : ℝ := S_right.min' hSR_ne
  obtain ⟨m₁, hm₁_f, hum₁⟩ := Finset.mem_image.mp (Finset.max'_mem S_left hSL_ne)
  obtain ⟨m₂, hm₂_f, hvm₂⟩ := Finset.mem_image.mp (Finset.min'_mem S_right hSR_ne)
  have hux : u ≤ x := by dsimp only [u]; rw [← hum₁]; exact (Finset.mem_filter.mp hm₁_f).2
  have hxv : x ≤ v := by dsimp only [v]; rw [← hvm₂]; exact (Finset.mem_filter.mp hm₂_f).2
  have hno_uv : ∀ r ∈ p.roots, r ∉ Set.Icc u v := fun r hr hruv ↦ by
    obtain ⟨m, hm, hrm⟩ := hroots_in r hr
    rcases hx_not_mem m hm with hxam | hxbm
    · have := Finset.min'_le S_right (a m)
        (Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hxam⟩, rfl⟩); linarith [hrm.1, hruv.2]
    · have := Finset.le_max' S_left (b m)
        (Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hxbm⟩, rfl⟩); linarith [hrm.2, hruv.1]
  have hge := abs_eval_ge_min_endpoints_of_splits hsp (le_trans hux hxv) hno_uv ⟨hux, hxv⟩
  rcases le_total |p.eval u| |p.eval v| with huv_le | hvu_le
  · rw [min_eq_left huv_le] at hge
    exact ⟨m₁, (Finset.mem_filter.mp hm₁_f).1, le_trans (min_le_right _ _) (hum₁ ▸ hge)⟩
  · rw [min_eq_right hvu_le] at hge
    exact ⟨m₂, (Finset.mem_filter.mp hm₂_f).1, le_trans (min_le_left _ _) (hvm₂ ▸ hge)⟩

/-- Intermediate value root existence on `(a, b)` when `p.eval a * p.eval b < 0`. -/
lemma exists_root_Ioo_of_eval_mul_lt_zero (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hsign : p.eval a * p.eval b < 0) : ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  have ha0 : p.eval a ≠ 0 := fun h ↦ by simp [h] at hsign
  have hb0 : p.eval b ≠ 0 := fun h ↦ by simp [h] at hsign
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
  · obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hab.le p.continuous.continuousOn
      ⟨ha_neg.le, by nlinarith⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx_mem.1 fun h ↦ ha0 (h ▸ hx_eq),
      lt_of_le_of_ne hx_mem.2 fun h ↦ hb0 (h ▸ hx_eq)⟩, hx_eq⟩
  · obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hab.le p.continuous.neg.continuousOn
      ⟨neg_nonpos.mpr ha_pos.le, neg_nonneg.mpr (by nlinarith)⟩
    have hx0 : p.eval x = 0 := neg_eq_zero.mp hx_eq
    exact ⟨x, ⟨lt_of_le_of_ne hx_mem.1 fun h ↦ ha0 (h ▸ hx0),
      lt_of_le_of_ne hx_mem.2 fun h ↦ hb0 (h ▸ hx0)⟩, hx0⟩

/-- Lemma `\ref{lemaQn>d}`: for `ε ∈ (0, 1)` and `N ≥ 1`, there exist `n₀ : ℕ` and `δ > 0` such
that for every `n ≥ n₀`:
1. `AllRealSimpleZeros (truncAsympPoly F G K τ n N)` and `truncAsympPoly F G K τ n N` has a
   unique (simple) zero in each `J_{m, n}` (`1 ≤ m ≤ N`);
2. `|(truncAsympPoly F G K τ n N).eval x| ≥ δ * G 0 ^ ((n : ℝ) - K)` for every
   `x ∉ ⋃ m ∈ Finset.Icc 1 N, J_{m, n}`. -/
private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem exists_truncAsympPoly_allRealSimpleZeros_and_lower_bound {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    (hτ : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ n₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n ≥ n₀,
      AllRealSimpleZeros (truncAsympPoly F G K τ n N) ∧
        (∀ m ∈ Finset.Icc 1 N,
          ∃! x ∈ asympIntervalJ F G K m n ε, (truncAsympPoly F G K τ n N).eval x = 0) ∧
        (∀ x ∉ ⋃ m ∈ Finset.Icc 1 N, asympIntervalJ F G K m n ε,
          δ * G 0 ^ ((n : ℝ) - K) ≤ |(truncAsympPoly F G K τ n N).eval x|) := by
  let ep (m n : ℕ) (s : ℝ) : ℝ :=
    -(1 + s * ε) * (F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)
  let M (m : ℕ) : ℝ := G (m - 1) ^ m / G m ^ (m - 1)
  let limVal (m : ℕ) (s : ℝ) : ℝ :=
    (-1 : ℝ) ^ (m - 1) * (1 + s * ε) ^ (m - 1) * (F (m - 1) ^ m / F m ^ (m - 1)) * (-s * ε)
  have hM_pos : ∀ m ≥ 1, 0 < M m := fun m _ ↦
    div_pos (pow_pos (hG (m - 1)) m) (pow_pos (hG m) (m - 1))
  have hlim_ep : ∀ m ∈ Finset.Icc 1 N, ∀ s : ℝ,
      Filter.Tendsto (fun n : ℕ ↦ M m ^ (-((n : ℝ) - K)) *
        (truncAsympPoly F G K τ n N).eval (ep m n s)) Filter.atTop (nhds (limVal m s)) := by
    intro m hm s; have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hFm : F m ≠ 0 := hF m; have hGm : 0 < G m := hG m
    have hGm1 : 0 < G (m - 1) := hG (m - 1); have hM0 : 0 < M m := hM_pos m hm1
    have hterm_eq : ∀ n j : ℕ,
        M m ^ (-((n : ℝ) - K)) * (F j * G j ^ ((n : ℝ) - K) * τ j n * ep m n s ^ j) =
        (-1 : ℝ) ^ j * (1 + s * ε) ^ j * F j * (F (m - 1) / F m) ^ j * τ j n *
          ((G j * (G (m - 1) / G m) ^ j) / M m) ^ ((n : ℝ) - K) := by
      intro n j
      have hep_pow : ep m n s ^ j = (-1 : ℝ) ^ j * (1 + s * ε) ^ j * (F (m - 1) / F m) ^ j *
          ((G (m - 1) / G m) ^ ((n : ℝ) - K)) ^ j := by
        simp only [ep]; rw [show -(1 + s * ε) = (-1 : ℝ) * (1 + s * ε) by ring,
          mul_pow, mul_pow, mul_pow]
      have hG_comb : M m ^ (-((n : ℝ) - K)) *
          (G j ^ ((n : ℝ) - K) * ((G (m - 1) / G m) ^ ((n : ℝ) - K)) ^ j) =
          ((G j * (G (m - 1) / G m) ^ j) / M m) ^ ((n : ℝ) - K) := by
        have h1 : ((G (m - 1) / G m) ^ ((n : ℝ) - K)) ^ j =
            ((G (m - 1) / G m) ^ j) ^ ((n : ℝ) - K) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hGm1.le hGm.le),
            ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hGm1.le hGm.le), mul_comm]
        rw [h1, ← Real.mul_rpow (hG j).le (pow_nonneg (div_nonneg hGm1.le hGm.le) j),
          Real.rpow_neg hM0.le, inv_mul_eq_div,
          Real.div_rpow (mul_nonneg (hG j).le (pow_nonneg (div_nonneg hGm1.le hGm.le) j)) hM0.le]
      rw [hep_pow, ← hG_comb]; ring
    have hsplit_sum : ∀ n : ℕ,
        M m ^ (-((n : ℝ) - K)) * (truncAsympPoly F G K τ n N).eval (ep m n s) =
          (-1 : ℝ) ^ (m - 1) * (1 + s * ε) ^ (m - 1) *
            (F (m - 1) ^ m / F m ^ (m - 1)) * (τ (m - 1) n - (1 + s * ε) * τ m n) +
          ∑ j ∈ (Finset.range (N + 1)).filter (fun j ↦ j ≠ m - 1 ∧ j ≠ m),
            (-1 : ℝ) ^ j * (1 + s * ε) ^ j * F j * (F (m - 1) / F m) ^ j * τ j n *
              ((G j * (G (m - 1) / G m) ^ j) / M m) ^ ((n : ℝ) - K) := by
      intro n; rw [eval_truncAsympPoly, Finset.mul_sum]; simp_rw [hterm_eq]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun j ↦ j = m - 1 ∨ j = m),
        show (Finset.range (N + 1)).filter (fun j ↦ j = m - 1 ∨ j = m) = {m - 1, m} by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]
          have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
          refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
          rcases h with rfl | rfl <;> omega,
        show (Finset.range (N + 1)).filter (fun j ↦ ¬(j = m - 1 ∨ j = m)) =
          (Finset.range (N + 1)).filter (fun j ↦ j ≠ m - 1 ∧ j ≠ m) by
          ext j; simp only [Finset.mem_filter, not_or],
        Finset.sum_pair (by omega : m - 1 ≠ m)]; congr 1
      obtain ⟨hpeak1, hpeak2⟩ := logConcave_unimodal_eq_peak hG hm1
      have hpeak1' : G (m - 1) * (G (m - 1) / G m) ^ (m - 1) = M m := hpeak1
      have hpeak2' : G m * (G (m - 1) / G m) ^ m = M m := hpeak2
      rw [hpeak1', hpeak2', div_self hM0.ne', Real.one_rpow, mul_one, mul_one]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp only [Nat.succ_sub_one, pow_succ, div_pow]; field_simp [hFm]; ring
    simp_rw [hsplit_sum]
    have hmain : Filter.Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ (m - 1) * (1 + s * ε) ^ (m - 1) *
        (F (m - 1) ^ m / F m ^ (m - 1)) * (τ (m - 1) n - (1 + s * ε) * τ m n))
        Filter.atTop (nhds (limVal m s)) := by
      convert ((hτ (m - 1)).sub ((hτ m).const_mul (1 + s * ε))).const_mul
        ((-1 : ℝ) ^ (m - 1) * (1 + s * ε) ^ (m - 1) * (F (m - 1) ^ m / F m ^ (m - 1))) using 2
      simp only [limVal]; ring
    have htail : Filter.Tendsto (fun n : ℕ ↦
        ∑ j ∈ (Finset.range (N + 1)).filter (fun j ↦ j ≠ m - 1 ∧ j ≠ m),
          (-1 : ℝ) ^ j * (1 + s * ε) ^ j * F j * (F (m - 1) / F m) ^ j * τ j n *
            ((G j * (G (m - 1) / G m) ^ j) / M m) ^ ((n : ℝ) - K)) Filter.atTop (nhds 0) := by
      refine tendsto_finset_sum_zero _ fun j hj ↦ ?_
      have hj_ne := (Finset.mem_filter.mp hj).2
      have hpos0 : 0 < (G j * (G (m - 1) / G m) ^ j) / M m :=
        div_pos (mul_pos (hG j) (pow_pos (div_pos hGm1 hGm) j)) hM0
      have hrinv : 1 < (((G j * (G (m - 1) / G m) ^ j) / M m)⁻¹) :=
        (one_lt_inv₀ hpos0).mpr
          ((div_lt_one hM0).mpr (logConcave_unimodal_lt hG hG_lc hm1 hj_ne.1 hj_ne.2))
      have hpow0 : Filter.Tendsto (fun n : ℕ ↦
          ((G j * (G (m - 1) / G m) ^ j) / M m) ^ ((n : ℝ) - K)) Filter.atTop (nhds 0) := by
        rw [show (fun n : ℕ ↦ ((G j * (G (m - 1) / G m) ^ j) / M m) ^ ((n : ℝ) - K)) =
          (fun n : ℕ ↦ ((((G j * (G (m - 1) / G m) ^ j) / M m)⁻¹) ^ ((n : ℝ) - K))⁻¹) by
            ext n; rw [Real.inv_rpow hpos0.le, inv_inv]]
        exact tendsto_inv_atTop_zero.comp (tendsto_rpow_nat_sub_atTop hrinv K)
      simpa [mul_assoc] using ((hτ j).const_mul
        ((-1 : ℝ) ^ j * (1 + s * ε) ^ j * F j * (F (m - 1) / F m) ^ j)).mul hpow0
    simpa using hmain.add htail
  have hlim_abs_pos : ∀ m ∈ Finset.Icc 1 N, ∀ s ∈ ({-1, 1} : Finset ℝ), 0 < |limVal m s| := by
    intro m _ s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rw [abs_pos]
    rcases hs with rfl | rfl <;> · simp only [limVal]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by linarith)))
      (div_ne_zero (pow_ne_zero _ (hF (m - 1))) (pow_ne_zero _ (hF m)))) (by linarith)
  let δ : ℝ := ((Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN) fun m ↦
    (ε / 2) * (1 - ε) ^ (m - 1) * |F (m - 1) ^ m / F m ^ (m - 1)|) / 2
  have hδ_pos : 0 < δ := div_pos ((Finset.lt_inf'_iff _).mpr fun m _ ↦ mul_pos (mul_pos
    (div_pos hε0 two_pos) (pow_pos (by linarith) (m - 1)))
    (abs_pos.mpr (div_ne_zero (pow_ne_zero _ (hF (m - 1))) (pow_ne_zero _ (hF m))))) two_pos
  have hev_deg : ∀ᶠ n : ℕ in Filter.atTop,
      truncAsympPoly F G K τ n N ≠ 0 ∧ (truncAsympPoly F G K τ n N).natDegree = N := by
    refine ((hτ N).eventually (Ioi_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_
    have hcoeff : (truncAsympPoly F G K τ n N).coeff N ≠ 0 := by
      rw [coeff_truncAsympPoly, ite_eq_left_iff.mpr fun h ↦ absurd (le_refl N) h]
      exact mul_ne_zero (mul_ne_zero (hF N) (Real.rpow_pos_of_pos (hG N) _).ne') hn.ne'
    have hle : (truncAsympPoly F G K τ n N).natDegree ≤ N := by
      rw [truncAsympPoly_def]
      exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    exact ⟨fun hz ↦ hcoeff (by simp [hz]), le_antisymm hle (le_natDegree_of_ne_zero hcoeff)⟩
  have hev_sign_and_bound : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m ∈ Finset.Icc 1 N,
        (truncAsympPoly F G K τ n N).eval (ep m n (-1)) *
          (truncAsympPoly F G K τ n N).eval (ep m n 1) < 0 ∧
        ∀ s ∈ ({-1, 1} : Finset ℝ),
          δ * G 0 ^ ((n : ℝ) - K) ≤ |(truncAsympPoly F G K τ n N).eval (ep m n s)| := by
    rw [Finset.eventually_all]; intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1; have hM0 : 0 < M m := hM_pos m hm1
    refine (((hlim_ep m hm (-1)).eventually (Metric.ball_mem_nhds _
        (div_pos (hlim_abs_pos m hm (-1) (by simp)) two_pos))).and
      (((hlim_ep m hm 1).eventually (Metric.ball_mem_nhds _
        (div_pos (hlim_abs_pos m hm 1 (by simp)) two_pos))).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop K))).mono fun n ⟨hn1, hp1, hKn⟩ ↦ ?_
    rw [Real.dist_eq] at hn1 hp1
    have hG0_le_M : G 0 ^ ((n : ℝ) - K) ≤ M m ^ ((n : ℝ) - K) := by
      have h0le := logConcave_unimodal_le hG hG_lc hm1 0; simp only [pow_zero, mul_one] at h0le
      exact Real.rpow_le_rpow (hG 0).le h0le (sub_nonneg.mpr hKn)
    have hMr_pos : 0 < M m ^ ((n : ℝ) - K) := Real.rpow_pos_of_pos hM0 _
    set Q := truncAsympPoly F G K τ n N
    have hsign_prod : Q.eval (ep m n (-1)) * Q.eval (ep m n 1) < 0 := by
      have hL_prod : limVal m (-1) * limVal m 1 < 0 := by
        simp only [limVal]
        have hsq : 0 < ((-1 : ℝ) ^ (m - 1) * (F (m - 1) ^ m / F m ^ (m - 1))) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
            (div_ne_zero (pow_ne_zero _ (hF (m - 1))) (pow_ne_zero _ (hF m))))
        have h12 : 0 < (1 + -1 * ε) ^ (m - 1) * (1 + 1 * ε) ^ (m - 1) :=
          mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
        have heps : -(ε ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos hε0)
        have hprod_eq : ((-1 : ℝ) ^ (m - 1) * (1 + -1 * ε) ^ (m - 1) *
            (F (m - 1) ^ m / F m ^ (m - 1)) * (-(-1) * ε)) *
          ((-1 : ℝ) ^ (m - 1) * (1 + 1 * ε) ^ (m - 1) *
            (F (m - 1) ^ m / F m ^ (m - 1)) * (-1 * ε)) =
          ((-1 : ℝ) ^ (m - 1) * (F (m - 1) ^ m / F m ^ (m - 1))) ^ 2 *
            ((1 + -1 * ε) ^ (m - 1) * (1 + 1 * ε) ^ (m - 1)) * (-(ε ^ 2)) := by ring
        rw [hprod_eq]
        exact mul_neg_of_pos_of_neg (mul_pos hsq h12) heps
      rw [abs_lt] at hn1 hp1
      have h1 : (M m ^ (-((n : ℝ) - K)) * Q.eval (ep m n (-1))) *
          (M m ^ (-((n : ℝ) - K)) * Q.eval (ep m n 1)) < 0 := by
        rcases lt_or_gt_of_ne (abs_pos.mp (hlim_abs_pos m hm (-1) (by simp))) with hL1 | hL1
        · rw [abs_of_neg hL1] at hn1
          rw [abs_of_pos (by nlinarith : 0 < limVal m 1)] at hp1; nlinarith
        · rw [abs_of_pos hL1] at hn1
          rw [abs_of_neg (by nlinarith : limVal m 1 < 0)] at hp1; nlinarith
      have hpos_sq := sq_pos_of_pos (Real.rpow_pos_of_pos hM0 (-((n : ℝ) - K)))
      nlinarith [show (M m ^ (-((n : ℝ) - K)) * Q.eval (ep m n (-1))) *
        (M m ^ (-((n : ℝ) - K)) * Q.eval (ep m n 1)) =
        (M m ^ (-((n : ℝ) - K))) ^ 2 * (Q.eval (ep m n (-1)) * Q.eval (ep m n 1)) by ring]
    refine ⟨hsign_prod, fun s hs ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have hball : |M m ^ (-((n : ℝ) - K)) * Q.eval (ep m n s) - limVal m s| < |limVal m s| / 2 := by
      rcases hs with rfl | rfl <;> assumption
    have hhalf : |limVal m s| / 2 ≤ M m ^ (-((n : ℝ) - K)) * |Q.eval (ep m n s)| := by
      set L := limVal m s
      have h1 := abs_sub_abs_le_abs_sub L (M m ^ (-((n : ℝ) - K)) * Q.eval (ep m n s))
      rw [abs_sub_comm] at h1
      have habs_prod : |M m ^ (-((n : ℝ) - K)) * Q.eval (ep m n s)| =
          M m ^ (-((n : ℝ) - K)) * |Q.eval (ep m n s)| := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hM0 _)]
      linarith
    have hδ_le : δ ≤ |limVal m s| / 2 := by
      have hinf : δ * 2 ≤ (ε / 2) * (1 - ε) ^ (m - 1) * |F (m - 1) ^ m / F m ^ (m - 1)| := by
        have hle := Finset.inf'_le
          (fun k ↦ (ε / 2) * (1 - ε) ^ (k - 1) * |F (k - 1) ^ k / F k ^ (k - 1)|) hm
        dsimp only [δ]; linarith
      rcases hs with rfl | rfl
      · simp only [limVal, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          show 1 + -1 * ε = 1 - ε by ring, abs_of_pos (sub_pos.mpr hε1),
          show -(-1) * ε = ε by ring, abs_of_pos hε0]; linarith
      · have hpow_le :=
          pow_le_pow_left₀ (by linarith : 0 ≤ 1 - ε) (by linarith : 1 - ε ≤ 1 + ε) (m - 1)
        have hFpos : 0 ≤ |F (m - 1) ^ m / F m ^ (m - 1)| := abs_nonneg _
        simp only [limVal, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by linarith : 0 < 1 + ε),
          show -1 * ε = -ε by ring, abs_of_pos hε0]
        have h1 : 0 ≤ (ε / 2) * |F (m - 1) ^ m / F m ^ (m - 1)| :=
          mul_nonneg (div_nonneg hε0.le (by norm_num)) hFpos
        have hrhs_eq : (1 + ε) ^ (m - 1) * |F (m - 1) ^ m / F m ^ (m - 1)| * ε / 2 =
            ((ε / 2) * |F (m - 1) ^ m / F m ^ (m - 1)|) * (1 + ε) ^ (m - 1) := by ring
        rw [hrhs_eq]; nlinarith
    have hstep1 : δ * M m ^ ((n : ℝ) - K) ≤ |Q.eval (ep m n s)| := by
      have h1 := mul_le_mul_of_nonneg_right (le_trans hδ_le hhalf) hMr_pos.le
      rwa [show M m ^ (-((n : ℝ) - K)) * |Q.eval (ep m n s)| * M m ^ ((n : ℝ) - K) =
        |Q.eval (ep m n s)| by rw [mul_comm (M m ^ (-((n : ℝ) - K))), mul_assoc,
          Real.rpow_neg hM0.le, inv_mul_cancel₀ hMr_pos.ne', mul_one]] at h1
    exact le_trans (mul_le_mul_of_nonneg_left hG0_le_M hδ_pos.le) hstep1
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hev_deg.and (hev_sign_and_bound.and
    (eventually_asympIntervalJ_pairwiseDisjoint hF hG hG_lc hε0 hε1)))
  refine ⟨n₀, δ, hδ_pos, fun n hn ↦ ?_⟩
  obtain ⟨⟨hp0, hdeg⟩, hsb, hdisjJ⟩ := hn₀ n hn; set Q := truncAsympPoly F G K τ n N
  let a : ℕ → ℝ := fun m ↦ min (ep m n (-1)) (ep m n 1)
  let b : ℕ → ℝ := fun m ↦ max (ep m n (-1)) (ep m n 1)
  have hJ_eq : ∀ m, asympIntervalJ F G K m n ε = Set.Ioo (a m) (b m) := fun m ↦ by
    have heq := asympIntervalJ_eq_Ioo_endpoints (K := K) (n := n)
      (hF (m - 1)) (hF m) (hG (m - 1)) (hG m) hε0
    dsimp only at heq
    rw [heq, ← show ep m n (-1) = -(1 - ε) * (F (m - 1) / F m) *
        (G (m - 1) / G m) ^ ((n : ℝ) - K) by simp only [ep]; ring,
      ← show ep m n 1 = -(1 + ε) * (F (m - 1) / F m) *
        (G (m - 1) / G m) ^ ((n : ℝ) - K) by simp only [ep]; ring]
  have hroot_ex : ∀ m ∈ Finset.Icc 1 N, ∃ x ∈ Set.Ioo (a m) (b m), Q.eval x = 0 := by
    intro m hm; obtain ⟨hsign, _⟩ := hsb m hm
    rcases le_total (ep m n (-1)) (ep m n 1) with hle | hle
    · rw [show a m = ep m n (-1) from min_eq_left hle, show b m = ep m n 1 from max_eq_right hle]
      exact exists_root_Ioo_of_eval_mul_lt_zero Q
        (lt_of_le_of_ne hle fun h ↦ by
          simp [h] at hsign; nlinarith [sq_nonneg (Q.eval (ep m n 1))]) hsign
    · rw [show a m = ep m n 1 from min_eq_right hle, show b m = ep m n (-1) from max_eq_left hle]
      exact exists_root_Ioo_of_eval_mul_lt_zero Q
        (lt_of_le_of_ne hle fun h ↦ by
          simp [h] at hsign; nlinarith [sq_nonneg (Q.eval (ep m n (-1)))])
        (mul_comm (Q.eval (ep m n (-1))) (Q.eval (ep m n 1)) ▸ hsign)
  have hdisjIoo : (Finset.Icc 1 N : Set ℕ).PairwiseDisjoint (fun m ↦ Set.Ioo (a m) (b m)) :=
    fun k hk m hm hne ↦ by
      dsimp only [Function.onFun]; rw [← hJ_eq k, ← hJ_eq m]; exact hdisjJ hk hm hne
  obtain ⟨hsimple, huniq, _⟩ := allRealSimpleZeros_and_roots_in_intervals hp0 hdeg hdisjIoo hroot_ex
  refine ⟨hsimple, fun m hm ↦ by simpa only [hJ_eq m] using huniq m hm, fun x hx ↦ ?_⟩
  obtain ⟨m, hm, hmin_le⟩ := abs_eval_ge_min_endpoints_outside_intervals hp0 hN hdeg
    hdisjIoo hroot_ex (by simpa only [← hJ_eq] using hx)
  obtain ⟨_, hbd⟩ := hsb m hm; have hbd1 := hbd (-1) (by simp); have hbd2 := hbd 1 (by simp)
  have hend_le : δ * G 0 ^ ((n : ℝ) - K) ≤ min |Q.eval (a m)| |Q.eval (b m)| := by
    simp only [a, b]; rcases le_total (ep m n (-1)) (ep m n 1) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]; exact le_min hbd1 hbd2
    · rw [min_eq_right hle, max_eq_left hle]; exact le_min hbd2 hbd1
  exact le_trans hend_le hmin_le

end TruncatedAsymptoticPolys

end Papers.arxiv_2607_06578
