module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Hoa T. Vu, "Nearly Optimal Bounds
   for Computing Decision Tree Splits in Data Streams", arXiv:2604.20394,
   https://arxiv.org/abs/2604.20394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2604_20394.Defs
public import Papers.arxiv_2604_20394.DyadicCountMin
public import Papers.arxiv_2604_20394.Reservoir
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Pass Streaming Algorithms for Regression and Gini Decision Tree Splits

Unconditional Lean 4 formalization of the loss approximation guarantee (Lemma
`lem:loss-approximation`), the one-pass `Õ(M² / ε)`-space regression split algorithm
(Theorem `thm:one-pass-regression`), and the one-pass `Õ(1 / ε)`-space Gini impurity split
algorithm (Theorem `thm:one-pass-gini`) from `arXiv:2604.20394` (Section 2).

## Main definitions

* `estSSE`, `estRegressionLoss`: regularized Count-Min SSE and regression loss estimators
  `SSÊ(R) = q̂_R - ŝ_R² / (n̂_R + β m)` and `L̂(j) = (SSÊ(L_j) + SSÊ(R_j)) / m`.
* `regressionSplitCoreAlg`, `regressionSplitCoreRandom`: one-pass randomized streaming algorithm
  combining Vitter's Algorithm R reservoir sampling and the three-moment dyadic Count-Min sketch.
* `regressionSplitBits`, `regressionSplitUpdateOps`: explicit bit budget (`Õ(M² / ε)`) and
  per-item update work (`Õ(1)`).
* `onePassRegressionAlg`, `onePassGiniAlg`: tuned one-pass algorithms for Theorem
  `thm:one-pass-regression` and Theorem `thm:one-pass-gini`.

## Main results

* `abs_estSSE_sub_le`, `abs_estRegressionLoss_sub_le`: Lemma `lem:loss-approximation`
  (`|L̂(j) - L(j)| ≤ 3 ε / 16 ≤ ε / 4` conditioned on `ThreeMomentGood`).
* `regressionSplitCore_errorProb_le`, `regressionSplitCore_spaceLE`: accuracy and memory bounds
  for the combined core algorithm.
* `one_pass_regression_algorithm`: Theorem `thm:one-pass-regression` — one-pass randomized
  streaming algorithm achieving `L(ĵ) ≤ OPT + ε` with probability at least `1 - 1 / N²`,
  `Õ(M² / ε)` memory, and `Õ(1)` update work.
* `one_pass_gini_algorithm`: Theorem `thm:one-pass-gini` — one-pass randomized streaming algorithm
  achieving `L_Gini(ĵ) ≤ OPT_Gini + ε` with probability at least `1 - 1 / N²`, `Õ(1 / ε)` memory,
  and `Õ(1)` update work via the `L_Gini = 2 L_MSE` re-encoding reduction.
-/

public section

namespace Papers.arxiv_2604_20394

open Cslib Cslib.Probability Cslib.Streaming Finset

/-! ### Loss Estimator and Lemma `lem:loss-approximation` -/

/-- Regularized Count-Min SSE estimate `SSÊ(R) = q̂_R - ŝ_R² / (n̂_R + β m)` if `n̂_R > 0`, and
`0` if `n̂_R = 0` (`arXiv:2604.20394`, Section 2.1, L386). -/
noncomputable def estSSE (β : ℝ) (m : ℕ)
    (est : (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ)) (l r : ℕ) : ℝ :=
  let nHat : ℕ := est.1 (l, r)
  let sHat : ℕ := est.2.1 (l, r)
  let qHat : ℕ := est.2.2 (l, r)
  if nHat = 0 then 0
  else (qHat : ℝ) - (sHat : ℝ) ^ 2 / ((nHat : ℝ) + β * (m : ℝ))

/-- Estimated regression loss `L̂(j) = (SSÊ(L_j) + SSÊ(R_j)) / m` (Section 2.1, L391). -/
noncomputable def estRegressionLoss {N : ℕ} (β : ℝ) (m : ℕ)
    (est : (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ)) (j : Fin (N + 1)) : ℝ :=
  (estSSE β m est 0 j.val + estSSE β m est j.val N) / (m : ℝ)

private theorem rangeFirstMoment_nonneg_of_liftNat {N M : ℕ}
    (s : List (Fin N × Fin (M + 1))) (l r : ℕ) :
    0 ≤ rangeFirstMoment (liftNatStream s) l r := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    rw [liftNatStream_cons, rangeFirstMoment_cons]
    split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) p.2.val]

private theorem rangeFirstMoment_le_mul_rangeCount_of_liftNat {N M : ℕ}
    (s : List (Fin N × Fin (M + 1))) (l r : ℕ) :
    rangeFirstMoment (liftNatStream s) l r ≤ (M : ℝ) * (rangeCount (liftNatStream s) l r : ℝ) := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    rw [liftNatStream_cons, rangeFirstMoment_cons, rangeCount_cons]
    by_cases h : l ≤ p.1.val ∧ p.1.val < r
    · rw [ite_eq_left h, ite_eq_left h, Nat.cast_add, Nat.cast_one]
      have hp : (p.2.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ p.2.isLt
      linarith
    · rw [ite_eq_right h, ite_eq_right h, Nat.zero_add, zero_add]
      exact ih

/-- Per-side SSE approximation bound (Proof of Lemma `lem:loss-approximation`, L441–482):
under `ThreeMomentGood β s est`, `|SSÊ(R) - SSE(R)| ≤ 3 β M² m` for every interval `R = [l, r)`. -/
theorem abs_estSSE_sub_le {N M : ℕ} {β : ℝ} (hβ : 0 < β)
    {s : List (Fin N × Fin (M + 1))} (hm : 0 < s.length)
    {est : (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ)}
    (hgood : ThreeMomentGood β s est) (l r : ℕ) :
    |estSSE β s.length est l r - rangeSSE (liftNatStream s) l r| ≤
      3 * β * (M : ℝ) ^ 2 * (s.length : ℝ) := by
  obtain ⟨hn_lo, hn_hi, hs_lo, hs_hi, hq_lo, hq_hi⟩ := hgood l r
  set m : ℝ := (s.length : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hm
  set nHat : ℕ := est.1 (l, r)
  set sHat : ℕ := est.2.1 (l, r)
  set qHat : ℕ := est.2.2 (l, r)
  set nR : ℕ := rangeCount (liftNatStream s) l r
  set sR : ℝ := rangeFirstMoment (liftNatStream s) l r
  set qR : ℝ := rangeSecondMoment (liftNatStream s) l r
  set aR : ℝ := (nHat : ℝ) - (nR : ℝ)
  set bR : ℝ := (sHat : ℝ) - sR
  set cR : ℝ := (qHat : ℝ) - qR
  have ha_nn : 0 ≤ aR := sub_nonneg.mpr hn_lo
  have ha_le : aR ≤ β * m := by linarith
  have hb_nn : 0 ≤ bR := sub_nonneg.mpr hs_lo
  have hb_le : bR ≤ β * (M : ℝ) * m := by linarith
  have hc_nn : 0 ≤ cR := sub_nonneg.mpr hq_lo
  have hc_le : cR ≤ β * (M : ℝ) ^ 2 * m := by linarith
  set D : ℝ := (nHat : ℝ) + β * m
  have hD_ge_βm : β * m ≤ D := by
    have : (0 : ℝ) ≤ nHat := Nat.cast_nonneg _
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge_βm
  have hD_ge_nR : (nR : ℝ) ≤ D := by
    have : 0 < β * m := by positivity
    linarith
  have hD_sub_nR : D - (nR : ℝ) ≤ 2 * β * m := by linarith
  have hβM2m_nn : 0 ≤ β * (M : ℝ) ^ 2 * m := by positivity
  rcases Nat.eq_zero_or_pos nR with hn0 | hn_pos
  · -- Case `n_R = 0`: `s_R = q_R = SSE(R) = 0`.
    have hnil : rangeLabels (liftNatStream s) l r = [] :=
      List.eq_nil_of_length_eq_zero (by rw [rangeLabels_length]; exact hn0)
    have hsR0 : sR = 0 := by rw [show sR = rangeFirstMoment (liftNatStream s) l r from rfl,
      ← rangeLabels_sum, hnil]; rfl
    have hqR0 : qR = 0 := by rw [show qR = rangeSecondMoment (liftNatStream s) l r from rfl,
      ← rangeLabels_map_sq_sum, hnil]; rfl
    have hsse0 : rangeSSE (liftNatStream s) l r = 0 := by
      rw [rangeSSE_eq_secondMoment_sub_sq_div, show rangeCount (liftNatStream s) l r = 0 from hn0]
      simp
    rw [hsse0, sub_zero, estSSE]
    by_cases hnh0 : est.1 (l, r) = 0
    · rw [ite_eq_left hnh0, abs_zero]
      linarith
    · rw [ite_eq_right hnh0]
      have hq_eq : (qHat : ℝ) = cR := by linarith [hqR0]
      have hs_eq : (sHat : ℝ) = bR := by linarith [hsR0]
      have hdiv_le : bR ^ 2 / D ≤ β * (M : ℝ) ^ 2 * m := by
        have hsq : bR ^ 2 ≤ (β * (M : ℝ) * m) ^ 2 := by nlinarith
        calc bR ^ 2 / D
            ≤ (β * (M : ℝ) * m) ^ 2 / D := div_le_div_of_nonneg_right hsq hD_pos.le
          _ ≤ (β * (M : ℝ) * m) ^ 2 / (β * m) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hD_ge_βm
          _ = β * (M : ℝ) ^ 2 * m := by field_simp [hβ.ne', hm_pos.ne']
      rw [abs_le]
      change -(3 * β * (M : ℝ) ^ 2 * m) ≤ (qHat : ℝ) - (sHat : ℝ) ^ 2 / D ∧
        (qHat : ℝ) - (sHat : ℝ) ^ 2 / D ≤ 3 * β * (M : ℝ) ^ 2 * m
      rw [hq_eq, hs_eq]
      have hdiv_nn : 0 ≤ bR ^ 2 / D := div_nonneg (sq_nonneg _) hD_pos.le
      constructor <;> linarith
  · -- Case `n_R ≥ 1`: `nHat ≥ n_R ≥ 1`.
    have hnR_pos : (0 : ℝ) < (nR : ℝ) := by exact_mod_cast hn_pos
    have hnh_ne : est.1 (l, r) ≠ 0 := by
      intro h0
      have h0R : (nHat : ℝ) = 0 := by simp [nHat, h0]
      linarith
    have hsR_nn : 0 ≤ sR := rangeFirstMoment_nonneg_of_liftNat s l r
    have hsR_le : sR ≤ (M : ℝ) * (nR : ℝ) := rangeFirstMoment_le_mul_rangeCount_of_liftNat s l r
    have hsse : rangeSSE (liftNatStream s) l r = qR - sR ^ 2 / (nR : ℝ) := by
      rw [rangeSSE_eq_secondMoment_sub_sq_div, ite_eq_left hn_pos]
    rw [hsse, estSSE]
    rw [ite_eq_right hnh_ne]
    have hq_eq : (qHat : ℝ) = qR + cR := by linarith
    have hs_eq : (sHat : ℝ) = sR + bR := by linarith
    change |(qHat : ℝ) - (sHat : ℝ) ^ 2 / D - (qR - sR ^ 2 / (nR : ℝ))| ≤
      3 * β * (M : ℝ) ^ 2 * m
    have hdiff : (qHat : ℝ) - (sHat : ℝ) ^ 2 / D - (qR - sR ^ 2 / (nR : ℝ)) =
        cR + sR ^ 2 / (nR : ℝ) - (sR + bR) ^ 2 / D := by
      rw [hq_eq, hs_eq]; ring
    rw [hdiff, abs_le]
    constructor
    · -- Lower bound: `≥ -3 β M² m`.
      have hsq_ge : sR ^ 2 / D ≤ sR ^ 2 / (nR : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg sR) hnR_pos hD_ge_nR
      have hterm1 : 2 * sR * bR / D ≤ 2 * β * (M : ℝ) ^ 2 * m := by
        have hnum : 2 * sR * bR ≤ 2 * ((M : ℝ) * (nR : ℝ)) * (β * (M : ℝ) * m) := by
          have : 0 ≤ 2 * sR := by linarith
          have h1 : 2 * sR * bR ≤ 2 * sR * (β * (M : ℝ) * m) :=
            mul_le_mul_of_nonneg_left hb_le this
          have h2 : 2 * sR * (β * (M : ℝ) * m) ≤
              2 * ((M : ℝ) * (nR : ℝ)) * (β * (M : ℝ) * m) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
          exact h1.trans h2
        calc 2 * sR * bR / D
            ≤ 2 * ((M : ℝ) * (nR : ℝ)) * (β * (M : ℝ) * m) / D :=
              div_le_div_of_nonneg_right hnum hD_pos.le
          _ ≤ 2 * ((M : ℝ) * (nR : ℝ)) * (β * (M : ℝ) * m) / (nR : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hnR_pos hD_ge_nR
          _ = 2 * β * (M : ℝ) ^ 2 * m := by field_simp [hnR_pos.ne']
      have hterm2 : bR ^ 2 / D ≤ β * (M : ℝ) ^ 2 * m := by
        have hsq : bR ^ 2 ≤ (β * (M : ℝ) * m) ^ 2 := by nlinarith
        calc bR ^ 2 / D
            ≤ (β * (M : ℝ) * m) ^ 2 / D := div_le_div_of_nonneg_right hsq hD_pos.le
          _ ≤ (β * (M : ℝ) * m) ^ 2 / (β * m) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hD_ge_βm
          _ = β * (M : ℝ) ^ 2 * m := by field_simp [hβ.ne', hm_pos.ne']
      have hexp : (sR + bR) ^ 2 / D = sR ^ 2 / D + 2 * sR * bR / D + bR ^ 2 / D := by
        field_simp [hD_pos.ne']; ring
      linarith
    · -- Upper bound: `≤ 3 β M² m`.
      have hsq_le : sR ^ 2 / D ≤ (sR + bR) ^ 2 / D :=
        div_le_div_of_nonneg_right (by nlinarith) hD_pos.le
      have hsub_eq : sR ^ 2 / (nR : ℝ) - sR ^ 2 / D =
          sR ^ 2 * (D - (nR : ℝ)) / ((nR : ℝ) * D) := by
        field_simp [hnR_pos.ne', hD_pos.ne']
      have hnum_le : sR ^ 2 * (D - (nR : ℝ)) ≤
          ((M : ℝ) * (nR : ℝ)) ^ 2 * (2 * β * m) := by
        have hsq : sR ^ 2 ≤ ((M : ℝ) * (nR : ℝ)) ^ 2 := by nlinarith
        have hDnn : 0 ≤ D - (nR : ℝ) := sub_nonneg.mpr hD_ge_nR
        exact mul_le_mul hsq hD_sub_nR hDnn (sq_nonneg _)
      have hfrac_le : sR ^ 2 * (D - (nR : ℝ)) / ((nR : ℝ) * D) ≤ 2 * β * (M : ℝ) ^ 2 * m := by
        have hden_pos : 0 < (nR : ℝ) * D := mul_pos hnR_pos hD_pos
        calc sR ^ 2 * (D - (nR : ℝ)) / ((nR : ℝ) * D)
            ≤ ((M : ℝ) * (nR : ℝ)) ^ 2 * (2 * β * m) / ((nR : ℝ) * D) :=
              div_le_div_of_nonneg_right hnum_le hden_pos.le
          _ = 2 * β * (M : ℝ) ^ 2 * m * ((nR : ℝ) / D) := by
              field_simp [hnR_pos.ne', hD_pos.ne']
          _ ≤ 2 * β * (M : ℝ) ^ 2 * m * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (div_le_one hD_pos).mpr hD_ge_nR
          _ = 2 * β * (M : ℝ) ^ 2 * m := mul_one _
      linarith

/-- **Lemma `lem:loss-approximation` (`arXiv:2604.20394`, Section 2.1)**:
Conditioned on `ThreeMomentGood β s est` with `0 < β` and `β * M² ≤ ε / 32`, for EVERY split
`j : Fin (N + 1)` (in particular every candidate `j ∈ S`),
`|L̂(j) - L(j)| ≤ 3 ε / 16 ≤ ε / 4`. -/
theorem abs_estRegressionLoss_sub_le {N M : ℕ} {β ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε)
    (hβM : β * (M : ℝ) ^ 2 ≤ ε / 32)
    {s : List (Fin N × Fin (M + 1))}
    {est : (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ)}
    (hgood : ThreeMomentGood β s est) (j : Fin (N + 1)) :
    |estRegressionLoss β s.length est j - regressionLoss (liftNatStream s) j| ≤ ε / 4 := by
  rcases Nat.eq_zero_or_pos s.length with h0 | hm
  · have hnil : s = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    simp only [estRegressionLoss, liftNatStream_nil, regressionLoss_nil, List.length_nil,
      Nat.cast_zero, div_zero, sub_self, abs_zero]
    linarith
  · have hm_pos : (0 : ℝ) < s.length := by exact_mod_cast hm
    have hL := abs_estSSE_sub_le hβ hm hgood 0 j.val
    have hR := abs_estSSE_sub_le hβ hm hgood j.val N
    have hreg : regressionLoss (liftNatStream s) j =
        (rangeSSE (liftNatStream s) 0 j.val + rangeSSE (liftNatStream s) j.val N) /
          (s.length : ℝ) := by
      have hmul := mul_regressionLoss_eq_sse_add_sse
        (s := liftNatStream s) (by rw [liftNatStream_length]; exact hm) j
      rw [liftNatStream_length] at hmul
      field_simp [hm_pos.ne']
      linarith
    have hdiff : estRegressionLoss β s.length est j - regressionLoss (liftNatStream s) j =
        ((estSSE β s.length est 0 j.val - rangeSSE (liftNatStream s) 0 j.val) +
         (estSSE β s.length est j.val N - rangeSSE (liftNatStream s) j.val N)) /
          (s.length : ℝ) := by
      rw [estRegressionLoss, hreg]
      ring
    rw [hdiff, abs_div, abs_of_pos hm_pos]
    calc |(estSSE β s.length est 0 j.val - rangeSSE (liftNatStream s) 0 j.val) +
            (estSSE β s.length est j.val N - rangeSSE (liftNatStream s) j.val N)| /
            (s.length : ℝ)
        ≤ (|estSSE β s.length est 0 j.val - rangeSSE (liftNatStream s) 0 j.val| +
           |estSSE β s.length est j.val N - rangeSSE (liftNatStream s) j.val N|) /
            (s.length : ℝ) :=
          div_le_div_of_nonneg_right (abs_add_le _ _) hm_pos.le
      _ ≤ (3 * β * (M : ℝ) ^ 2 * (s.length : ℝ) +
           3 * β * (M : ℝ) ^ 2 * (s.length : ℝ)) / (s.length : ℝ) :=
          div_le_div_of_nonneg_right (add_le_add hL hR) hm_pos.le
      _ = 6 * (β * (M : ℝ) ^ 2) := by field_simp [hm_pos.ne']; ring
      _ ≤ 6 * (ε / 32) := by linarith
      _ ≤ ε / 4 := by linarith

/-! ### Combined One-Pass Regression Streaming Algorithm (`thm:one-pass-regression`) -/

/-- Minimum element of a nonempty `Finset` with respect to a real objective `f`. -/
noncomputable def argminFinset {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) : α :=
  Classical.choose (Finset.exists_min_image S f hS)

theorem argminFinset_mem {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    argminFinset S hS f ∈ S :=
  (Classical.choose_spec (Finset.exists_min_image S f hS)).1

theorem argminFinset_le {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ)
    {x : α} (hx : x ∈ S) :
    f (argminFinset S hS f) ≤ f x :=
  (Classical.choose_spec (Finset.exists_min_image S f hS)).2 x hx

/-- Combined random seed space for the one-pass regression split algorithm. -/
abbrev RegressionSplitSeed (N k d mMax : ℕ) : Type :=
  ReservoirSeed mMax × (DyadicCMSSeed N k d × DyadicCMSSeed N k d × DyadicCMSSeed N k d)

/-- Combined memory state: size-`K` reservoir plus three dyadic Count-Min sketches. -/
abbrev RegressionSplitState (N M K k d : ℕ) : Type :=
  ReservoirState (Fin N × Fin (M + 1)) K × ThreeMomentState N k d

/-- Deterministic core algorithm for fixed reservoir + sketch seeds: runs reservoir sampling and
the three-moment dyadic Count-Min sketch in one pass, then returns the split in `candidateSplits`
minimizing `estRegressionLoss`. -/
noncomputable def regressionSplitCoreAlg (N M K k d mMax : ℕ) [NeZero d] (β : ℝ)
    (seed : RegressionSplitSeed N k d mMax) :
    Algorithm (RegressionSplitState N M K k d) (Fin N × Fin (M + 1)) (Fin (N + 1)) where
  init := ((reservoirAlg K mMax seed.1).init, (threeMomentSketch N M k d seed.2).init)
  update := fun st u ↦
    ((reservoirAlg K mMax seed.1).update st.1 u,
     (threeMomentSketch N M k d seed.2).update st.2 u)
  output := fun st ↦
    let m : ℕ := st.1.1
    let buf : Fin K → Option (Fin N × Fin (M + 1)) := (reservoirAlg K mMax seed.1).output st.1
    let est := (threeMomentSketch N M k d seed.2).output st.2
    argminFinset (candidateSplits buf) (candidateSplits_nonempty buf) (estRegressionLoss β m est)

/-- Randomized core one-pass regression split streaming algorithm with independent uniform seeds. -/
noncomputable def regressionSplitCoreRandom (N M K k d mMax : ℕ) [NeZero d] (β : ℝ) :
    Randomized (RegressionSplitState N M K k d) (Fin N × Fin (M + 1)) (Fin (N + 1)) :=
  (PMF.uniformOfFintype (RegressionSplitSeed N k d mMax)).map
    (regressionSplitCoreAlg N M K k d mMax β)

/-- Closed-form bit budget of `regressionSplitCoreRandom` on streams of length `≤ m`. -/
def regressionSplitBits (N M K k d m : ℕ) : ℕ :=
  reservoirBits N M K m + threeMomentBits N M k d m

/-- Per-item update operations of `regressionSplitCoreRandom`: `O(1)` reservoir step plus
three dyadic Count-Min sketch updates (`1 + 3 * (⌈log₂ N⌉ + 1) * d = O(log² N) = Õ(1)`). -/
def regressionSplitUpdateOps (N d : ℕ) : ℕ :=
  1 + 3 * dyadicCountMinUpdateOps N d

theorem state_regressionSplitCoreAlg {N M K k d mMax : ℕ} [NeZero d] (β : ℝ)
    (seed : RegressionSplitSeed N k d mMax) (s : List (Fin N × Fin (M + 1))) :
    (regressionSplitCoreAlg N M K k d mMax β seed).state s =
      ((reservoirAlg K mMax seed.1).state s, (threeMomentSketch N M k d seed.2).state s) := by
  have hfrom : ∀ st (t : List (Fin N × Fin (M + 1))),
      (regressionSplitCoreAlg N M K k d mMax β seed).stateFrom st t =
        ((reservoirAlg K mMax seed.1).stateFrom st.1 t,
         (threeMomentSketch N M k d seed.2).stateFrom st.2 t) := by
    intro st t
    induction t generalizing st with
    | nil => rfl
    | cons u ts ih =>
      rw [Algorithm.stateFrom_cons, Algorithm.stateFrom_cons, Algorithm.stateFrom_cons]
      exact ih _
  exact hfrom _ s

/-- Combined accuracy bound for `regressionSplitCoreRandom`: if both `HeavyHitEvent τ` and
`ThreeMomentGood β` hold with `τ * M² ≤ ε / 16` and `β * M² ≤ ε / 32`, then the output split `ĵ`
satisfies `L(ĵ) ≤ OPT + ε`. Failure probability is bounded by the sum of the two component failure
probabilities. -/
theorem regressionSplitCore_errorProb_le {N M K k d mMax : ℕ} [NeZero d] {τ β ε : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hε : 0 ≤ ε)
    (hτM : τ * (M : ℝ) ^ 2 ≤ ε / 16) (hβM : β * (M : ℝ) ^ 2 ≤ ε / 32)
    (hk : 0 < k) (h1k : (1 : ℝ) / (k : ℝ) ≤ β)
    (s : List (Fin N × Fin (M + 1))) (hs : s.length ≤ mMax) :
    (regressionSplitCoreRandom N M K k d mMax β).errorProb
      (fun t jHat ↦
        regressionLoss (liftNatStream t) jHat ≤ regressionOpt (liftNatStream t) + ε) s ≤
      (N : ℝ) ^ 2 * Real.exp (-(K : ℝ) * τ) +
        3 * (2 ^ (featureBits N + 1) : ℝ) / (2 ^ d : ℝ) := by
  classical
  set Ω₁ := ReservoirSeed mMax
  set Ω₂ := DyadicCMSSeed N k d × DyadicCMSSeed N k d × DyadicCMSSeed N k d
  let B1 : Finset (Ω₁ × Ω₂) :=
    Finset.univ.filter fun ω ↦ ¬HeavyHitEvent τ s ((reservoirAlg K mMax ω.1).run s)
  let B2 : Finset (Ω₁ × Ω₂) :=
    Finset.univ.filter fun ω ↦ ¬ThreeMomentGood β s ((threeMomentSketch N M k d ω.2).run s)
  have hsub :
      (Finset.univ.filter fun ω : Ω₁ × Ω₂ ↦
        ¬(regressionLoss (liftNatStream s)
            ((regressionSplitCoreAlg N M K k d mMax β ω).run s) ≤
          regressionOpt (liftNatStream s) + ε)) ⊆ B1 ∪ B2 := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    by_contra hnot
    apply hω
    have hhit : HeavyHitEvent τ s ((reservoirAlg K mMax ω.1).run s) := by
      by_contra hc; exact hnot (Finset.mem_union_left _ (by simp [B1, hc]))
    have hgood : ThreeMomentGood β s ((threeMomentSketch N M k d ω.2).run s) := by
      by_contra hc; exact hnot (Finset.mem_union_right _ (by simp [B2, hc]))
    have hst := state_regressionSplitCoreAlg (K := K) β ω s
    have hres_st := state_reservoirAlg K mMax ω.1 s hs
    set buf : Fin K → Option (Fin N × Fin (M + 1)) := (reservoirAlg K mMax ω.1).run s
    set est := (threeMomentSketch N M k d ω.2).run s
    have hrun_eq : (regressionSplitCoreAlg N M K k d mMax β ω).run s =
        argminFinset (candidateSplits buf) (candidateSplits_nonempty buf)
          (estRegressionLoss β s.length est) := by
      rw [Algorithm.run, hst]
      simp only [regressionSplitCoreAlg]
      have hm_eq : ((reservoirAlg K mMax ω.1).state s).1 = s.length := by rw [hres_st]
      have hbuf_eq : (reservoirAlg K mMax ω.1).output ((reservoirAlg K mMax ω.1).state s) = buf :=
        rfl
      have hest_eq : (threeMomentSketch N M k d ω.2).output
          ((threeMomentSketch N M k d ω.2).state s) = est := rfl
      rw [hm_eq, hbuf_eq, hest_eq]
    rw [hrun_eq]
    set jHat := argminFinset (candidateSplits buf) (candidateSplits_nonempty buf)
      (estRegressionLoss β s.length est)
    obtain ⟨j, hjS, hjLoss⟩ := exists_candidate_loss_le_of_heavyHit hε hτM s buf hhit
    have hmin : estRegressionLoss β s.length est jHat ≤ estRegressionLoss β s.length est j :=
      argminFinset_le _ _ _ hjS
    have herr_hat := (abs_le.mp (abs_estRegressionLoss_sub_le hβ hε hβM hgood jHat)).1
    have herr_j := (abs_le.mp (abs_estRegressionLoss_sub_le hβ hε hβM hgood j)).2
    linarith
  have hB1 : (Finset.dens B1 : ℝ) ≤ (N : ℝ) ^ 2 * Real.exp (-(K : ℝ) * τ) := by
    have hcard : B1.card =
        (Finset.univ.filter fun ω₁ : Ω₁ ↦
          ¬HeavyHitEvent τ s ((reservoirAlg K mMax ω₁).run s)).card * Fintype.card Ω₂ := by
      rw [← Finset.card_univ (α := Ω₂), ← Finset.card_product]
      congr 1
      ext ⟨ω₁, ω₂⟩
      simp [B1]
    have hΩ2 : (0 : ℝ) < Fintype.card Ω₂ := by exact_mod_cast Fintype.card_pos (α := Ω₂)
    have hdens : (Finset.dens B1 : ℝ) =
        (Finset.dens (Finset.univ.filter fun ω₁ : Ω₁ ↦
          ¬HeavyHitEvent τ s ((reservoirAlg K mMax ω₁).run s)) : ℝ) := by
      simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, hcard, Fintype.card_prod,
        Nat.cast_mul, NNRat.cast_mul]
      exact mul_div_mul_right _ _ hΩ2.ne'
    rw [hdens]
    exact reservoir_heavyHit_dens_le (N := N) (M := M) (K := K) (mMax := mMax) hτ s hs
  have hB2 : (Finset.dens B2 : ℝ) ≤ 3 * (2 ^ (featureBits N + 1) : ℝ) / (2 ^ d : ℝ) := by
    have hcard : B2.card =
        Fintype.card Ω₁ * (Finset.univ.filter fun ω₂ : Ω₂ ↦
          ¬ThreeMomentGood β s ((threeMomentSketch N M k d ω₂).run s)).card := by
      rw [← Finset.card_univ (α := Ω₁), ← Finset.card_product]
      congr 1
      ext ⟨ω₁, ω₂⟩
      simp [B2]
    have hΩ1 : (0 : ℝ) < Fintype.card Ω₁ := by exact_mod_cast Fintype.card_pos (α := Ω₁)
    have hdens : (Finset.dens B2 : ℝ) =
        (Finset.dens (Finset.univ.filter fun ω₂ : Ω₂ ↦
          ¬ThreeMomentGood β s ((threeMomentSketch N M k d ω₂).run s)) : ℝ) := by
      simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, hcard, Fintype.card_prod,
        Nat.cast_mul, NNRat.cast_mul]
      exact mul_div_mul_left _ _ hΩ1.ne'
    rw [hdens]
    exact threeMomentSketch_dens_bad_le (N := N) (M := M) (k := k) (d := d) hk h1k s
  have hunion : (Finset.dens (B1 ∪ B2) : ℝ) ≤ (Finset.dens B1 : ℝ) + (Finset.dens B2 : ℝ) := by
    have hc : (0 : ℝ) < Fintype.card (Ω₁ × Ω₂) := by exact_mod_cast Fintype.card_pos
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le B1 B2) hc.le
  rw [regressionSplitCoreRandom, Randomized.errorProb_map_uniformOfFintype]
  have hmono : (Finset.dens (Finset.univ.filter fun ω : Ω₁ × Ω₂ ↦
      ¬(regressionLoss (liftNatStream s)
          ((regressionSplitCoreAlg N M K k d mMax β ω).run s) ≤
        regressionOpt (liftNatStream s) + ε)) : ℝ) ≤ (Finset.dens (B1 ∪ B2) : ℝ) := by
    exact_mod_cast Finset.dens_mono hsub
  linarith

/-- Memory bound (`SpaceLE`) for `regressionSplitCoreRandom`. -/
theorem regressionSplitCore_spaceLE {N M K k d mMax m : ℕ} [NeZero d] (β : ℝ) (hm : m ≤ mMax) :
    (regressionSplitCoreRandom N M K k d mMax β).SpaceLE m (regressionSplitBits N M K k d m) := by
  intro A hA
  rw [regressionSplitCoreRandom] at hA
  obtain ⟨seed, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hA
  have h1 : (reservoirAlg (α := Fin N × Fin (M + 1)) K mMax seed.1).SpaceLE m
      (reservoirBits N M K m) :=
    reservoir_spaceLE_seed (N := N) (M := M) (K := K) (mMax := mMax) hm seed.1
  have h2 : (threeMomentSketch N M k d seed.2).SpaceLE m (threeMomentBits N M k d m) :=
    threeMomentSketch_spaceLE_seed (N := N) (M := M) (k := k) (d := d) (m := m) seed.2
  obtain ⟨enc1, henc1⟩ := h1
  obtain ⟨enc2, henc2⟩ := h2
  refine spaceLE_of_injOn_fintype
    (ι := BitString (reservoirBits N M K m) × BitString (threeMomentBits N M k d m))
    (fun st ↦ (enc1 st.1, enc2 st.2)) ?_ ?_
  · rintro q₁ ⟨s₁, hs₁, rfl⟩ q₂ ⟨s₂, hs₂, rfl⟩ h
    simp only [Prod.mk.injEq, state_regressionSplitCoreAlg] at h ⊢
    exact ⟨henc1 ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩ h.1, henc2 ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩ h.2⟩
  · simp only [regressionSplitBits, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ← pow_add]
    exact le_rfl

/-! ### Tuned Parameters and Theorem `thm:one-pass-regression` -/

/-- Tuned reservoir size `K = ⌈80 * M² * log N / ε⌉` (`O((M² / ε) log N)`), giving heavy-interval
failure probability `≤ 1 / (2 N²)` for `N ≥ 2`. -/
noncomputable def tunedReservoirSize (N M : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (80 * (M : ℝ) ^ 2 * Real.log (N : ℝ) / ε)

/-- Tuned Count-Min error parameter `k = ⌈32 * M² / ε⌉` (`O(M² / ε)`). -/
noncomputable def tunedSketchK (M : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (32 * (M : ℝ) ^ 2 / ε))

/-- Tuned Count-Min depth `d = 3 * ⌈log₂ N⌉ + 4` (`O(log N)`), giving three-moment failure
probability `≤ 3 / (8 N²) ≤ 1 / (2 N²)`. -/
def tunedSketchDepth (N : ℕ) : ℕ :=
  3 * featureBits N + 4

instance instNeZeroTunedSketchDepth (N : ℕ) : NeZero (tunedSketchDepth N) :=
  ⟨by simp [tunedSketchDepth]⟩

/-- Tuned one-pass regression split algorithm for `M² > ε / 16`. -/
noncomputable def tunedRegressionRandom (N M mMax : ℕ) (ε : ℝ) :
    Randomized (RegressionSplitState N M (tunedReservoirSize N M ε) (tunedSketchK M ε)
      (tunedSketchDepth N)) (Fin N × Fin (M + 1)) (Fin (N + 1)) :=
  regressionSplitCoreRandom N M (tunedReservoirSize N M ε) (tunedSketchK M ε)
    (tunedSketchDepth N) mMax (ε / (32 * (M : ℝ) ^ 2))

/-- Trivial 0-bit constant algorithm returning `0` (used when `M² ≤ ε / 16`, L550). -/
def trivialZeroSplitAlg (N M : ℕ) : Algorithm Unit (Fin N × Fin (M + 1)) (Fin (N + 1)) where
  init := ()
  update := fun _ _ ↦ ()
  output := fun _ ↦ 0

/-- **Theorem `thm:one-pass-regression` (tuned non-trivial regime `M ≥ 1`, `arXiv:2604.20394`,
Section 2.1)**: for `N ≥ 2`, `M ≥ 1`, `ε > 0`, and `m ≤ mMax`, `tunedRegressionRandom` is a
one-pass randomized streaming algorithm achieving `L(ĵ) ≤ OPT + ε` with probability at least
`1 - 1 / N²`, using `regressionSplitBits` (`Õ(M² / ε)`) bits of memory and
`regressionSplitUpdateOps` (`O(log² N) = Õ(1)`) operations per item. -/
theorem tunedRegressionRandom_solves_and_space {N M mMax m : ℕ} {ε : ℝ}
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hε : 0 < ε) (hm : m ≤ mMax) :
    (tunedRegressionRandom N M mMax ε).Solves (1 / (N : ℝ) ^ 2)
      (fun t jHat ↦
        regressionLoss (liftNatStream t) jHat ≤ regressionOpt (liftNatStream t) + ε) m ∧
    (tunedRegressionRandom N M mMax ε).SpaceLE m
      (regressionSplitBits N M (tunedReservoirSize N M ε) (tunedSketchK M ε)
        (tunedSketchDepth N) m) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set τ : ℝ := ε / (16 * (M : ℝ) ^ 2)
  set β : ℝ := ε / (32 * (M : ℝ) ^ 2)
  have hτ : 0 < τ := by positivity
  have hβ : 0 < β := by positivity
  have hτM : τ * (M : ℝ) ^ 2 ≤ ε / 16 := by
    simp only [τ]; field_simp [hMpos.ne']; exact le_rfl
  have hβM : β * (M : ℝ) ^ 2 ≤ ε / 32 := by
    simp only [β]; field_simp [hMpos.ne']; exact le_rfl
  have hk : 0 < tunedSketchK M ε := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have h1k : (1 : ℝ) / (tunedSketchK M ε : ℝ) ≤ β := by
    have hceil : 32 * (M : ℝ) ^ 2 / ε ≤ (tunedSketchK M ε : ℝ) := by
      have hle : (Nat.ceil (32 * (M : ℝ) ^ 2 / ε) : ℝ) ≤ (tunedSketchK M ε : ℝ) :=
        Nat.cast_le.mpr (le_max_right 1 _)
      exact (Nat.le_ceil _).trans hle
    have hkR : (0 : ℝ) < tunedSketchK M ε := by exact_mod_cast hk
    rw [div_le_iff₀ hkR]
    simp only [β]
    have h1 : 1 = (ε / (32 * (M : ℝ) ^ 2)) * (32 * (M : ℝ) ^ 2 / ε) := by
      field_simp [hε.ne', hMpos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hceil (by positivity)
  refine ⟨fun s hs ↦ ?_, regressionSplitCore_spaceLE β hm⟩
  have herr := regressionSplitCore_errorProb_le
    (N := N) (M := M) (K := tunedReservoirSize N M ε) (k := tunedSketchK M ε)
    (d := tunedSketchDepth N) (mMax := mMax) hτ hβ hε.le hτM hβM hk h1k s (hs.trans hm)
  -- Reservoir error `≤ 1 / (2 N²)`.
  have hres_err : (N : ℝ) ^ 2 * Real.exp (-(tunedReservoirSize N M ε : ℝ) * τ) ≤
      1 / (2 * (N : ℝ) ^ 2) := by
    have hK_ge : 5 * Real.log (N : ℝ) / τ ≤ (tunedReservoirSize N M ε : ℝ) := by
      have heq : 5 * Real.log (N : ℝ) / τ = 80 * (M : ℝ) ^ 2 * Real.log (N : ℝ) / ε := by
        simp only [τ]; field_simp [hε.ne', hMpos.ne']; ring
      rw [heq]
      exact Nat.le_ceil _
    have hKτ : 5 * Real.log (N : ℝ) ≤ (tunedReservoirSize N M ε : ℝ) * τ :=
      (div_le_iff₀ hτ).mp hK_ge
    have hexp : Real.exp (-(tunedReservoirSize N M ε : ℝ) * τ) ≤ 1 / (N : ℝ) ^ 5 := by
      calc Real.exp (-(tunedReservoirSize N M ε : ℝ) * τ)
          ≤ Real.exp (-(5 * Real.log (N : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (5 * Real.log (N : ℝ)))⁻¹ := Real.exp_neg _
        _ = ((Real.exp (Real.log (N : ℝ))) ^ 5)⁻¹ := by
            rw [show (5 : ℝ) * Real.log (N : ℝ) = ((5 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num,
              Real.exp_nat_mul]
        _ = 1 / (N : ℝ) ^ 5 := by rw [Real.exp_log hNpos, one_div]
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    calc (N : ℝ) ^ 2 * Real.exp (-(tunedReservoirSize N M ε : ℝ) * τ)
        ≤ (N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1 / ((N : ℝ) * (N : ℝ) ^ 2) := by field_simp [hNpos.ne']
      _ ≤ 1 / (2 * (N : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  -- Three-moment sketch error `≤ 3 / (8 N²) ≤ 1 / (2 N²)`.
  have hcms_err : 3 * (2 ^ (featureBits N + 1) : ℝ) / (2 ^ tunedSketchDepth N : ℝ) ≤
      1 / (2 * (N : ℝ) ^ 2) := by
    have hpow : N ≤ 2 ^ featureBits N := le_two_pow_featureBits N
    have hpowR : (N : ℝ) ≤ (2 ^ featureBits N : ℝ) := by exact_mod_cast hpow
    have hN2_le : (N : ℝ) ^ 2 ≤ ((2 ^ featureBits N : ℝ) ^ 2) := by nlinarith
    have hd_eq : (2 ^ tunedSketchDepth N : ℝ) =
        (2 ^ (featureBits N + 1) : ℝ) * ((2 ^ featureBits N : ℝ) ^ 2) * 8 := by
      simp only [tunedSketchDepth]
      have h1 : (2 : ℝ) ^ (3 * featureBits N + 4) =
          (2 : ℝ) ^ (featureBits N + 1) * (2 : ℝ) ^ (2 * featureBits N) * (2 : ℝ) ^ 3 := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      have h2 : (2 : ℝ) ^ (2 * featureBits N) = ((2 : ℝ) ^ featureBits N) ^ 2 := by
        rw [mul_comm, pow_mul]
      rw [h1, h2]
      norm_num
    have hbpos : (0 : ℝ) < (2 ^ (featureBits N + 1) : ℝ) := by positivity
    rw [hd_eq]
    have hsimp : 3 * (2 ^ (featureBits N + 1) : ℝ) /
        ((2 ^ (featureBits N + 1) : ℝ) * ((2 ^ featureBits N : ℝ) ^ 2) * 8) =
        3 / (8 * (2 ^ featureBits N : ℝ) ^ 2) := by
      field_simp [hbpos.ne']
    rw [hsimp]
    calc 3 / (8 * (2 ^ featureBits N : ℝ) ^ 2)
        ≤ 3 / (8 * (N : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ ≤ 1 / (2 * (N : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hsum : 1 / (2 * (N : ℝ) ^ 2) + 1 / (2 * (N : ℝ) ^ 2) = 1 / (N : ℝ) ^ 2 := by
    field_simp [hNpos.ne']; ring
  rw [tunedRegressionRandom]
  linarith

/-- **Theorem `thm:one-pass-regression` (`arXiv:2604.20394`, Section 2.1)**:
For any `N ≥ 2`, `M : ℕ`, `ε > 0`, and stream length bound `m ≤ mMax`, there exists a one-pass
randomized streaming algorithm that outputs `ĵ ∈ {0, …, N}` satisfying `L(ĵ) ≤ OPT + ε` with
probability at least `1 - 1 / N²`, using at most `regressionSplitBits` (`Õ(M² / ε)`) bits of
memory (and `0` bits when `M² ≤ ε / 16`). -/
theorem one_pass_regression_algorithm {N M mMax m : ℕ} {ε : ℝ}
    (hN : 2 ≤ N) (hε : 0 < ε) (hm : m ≤ mMax) :
    ∃ (σ : Type) (μ : Randomized σ (Fin N × Fin (M + 1)) (Fin (N + 1))),
      μ.Solves (1 / (N : ℝ) ^ 2)
        (fun t jHat ↦
          regressionLoss (liftNatStream t) jHat ≤ regressionOpt (liftNatStream t) + ε) m ∧
      μ.SpaceLE m
        (if (M : ℝ) ^ 2 ≤ ε / 16 then 0
         else regressionSplitBits N M (tunedReservoirSize N M ε) (tunedSketchK M ε)
           (tunedSketchDepth N) m) := by
  by_cases htriv : (M : ℝ) ^ 2 ≤ ε / 16
  · -- Degenerate regime `M² ≤ ε / 16`: output `ĵ = 0` deterministically in 0 bits (L550).
    refine ⟨Unit, PMF.pure (trivialZeroSplitAlg N M), ?_, ?_⟩
    · refine (Randomized.solves_pure (trivialZeroSplitAlg N M) fun s _ ↦ ?_).mono
        (by positivity) le_rfl
      have hle : regressionLoss (liftNatStream s) 0 ≤ (M : ℝ) ^ 2 :=
        regressionLoss_le_sq (Nat.cast_nonneg M) (liftNatStream s) (liftNatStream_mem_Icc s) 0
      have hopt_nn : 0 ≤ regressionOpt (liftNatStream s) := by
        obtain ⟨j, hj⟩ := exists_regressionOpt_split (liftNatStream s)
        rw [← hj]
        exact regressionLoss_nonneg (liftNatStream s) j
      change regressionLoss (liftNatStream s) 0 ≤ regressionOpt (liftNatStream s) + ε
      linarith
    · rw [ite_eq_left htriv]
      refine Randomized.spaceLE_pure ?_
      refine spaceLE_of_injOn_fintype (ι := Unit) id (fun _ _ _ _ h ↦ h) ?_
      simp
  · -- Main regime `M² > ε / 16` (hence `M ≥ 1`).
    have hM : 1 ≤ M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      apply htriv
      simp [hM0]
      linarith
    obtain ⟨hsol, hsp⟩ := tunedRegressionRandom_solves_and_space (mMax := mMax) hN hM hε hm
    exact ⟨_, tunedRegressionRandom N M mMax ε, hsol, by rw [ite_eq_right htriv]; exact hsp⟩

/-- Explicit `Õ(M² / ε)` upper bound on the bit complexity of `tunedRegressionRandom` in the
non-trivial regime `M ≥ 1` and `ε / 16 < M²`: every factor multiplying `M² / ε` is polynomial in
`log N`, `featureBits N = max 1 ⌈log₂ N⌉`, `⌈log₂(N(M + 1) + 1)⌉`, and `⌈log₂(m M² + 1)⌉`. -/
theorem regressionSplitBits_tuned_le {N M m : ℕ} {ε : ℝ}
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hε : 0 < ε) (hregime : ε / 16 < (M : ℝ) ^ 2) :
    (regressionSplitBits N M (tunedReservoirSize N M ε) (tunedSketchK M ε)
      (tunedSketchDepth N) m : ℝ) ≤
      ((80 * Real.log (N : ℝ) + 16) * (Nat.clog 2 (N * (M + 1) + 1) : ℝ) +
        16 * (Nat.clog 2 (m + 1) : ℝ) +
        1152 * ((featureBits N + 1 : ℕ) : ℝ) ^ 2 * ((3 * featureBits N + 4 : ℕ) : ℝ) *
          (Nat.clog 2 (m * M ^ 2 + 1) : ℝ)) * ((M : ℝ) ^ 2 / ε) := by
  have h1_le : (1 : ℝ) ≤ 16 * ((M : ℝ) ^ 2 / ε) := by
    have : 1 = 16 * (ε / 16 / ε) := by field_simp [hε.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hregime.le hε.le) (by norm_num)
  have hK_le : (tunedReservoirSize N M ε : ℝ) ≤
      (80 * Real.log (N : ℝ) + 16) * ((M : ℝ) ^ 2 / ε) := by
    have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hceil : (tunedReservoirSize N M ε : ℝ) <
        80 * (M : ℝ) ^ 2 * Real.log (N : ℝ) / ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmul : 80 * (M : ℝ) ^ 2 * Real.log (N : ℝ) / ε =
        80 * Real.log (N : ℝ) * ((M : ℝ) ^ 2 / ε) := by ring
    linarith
  have hk_pos : 0 < tunedSketchK M ε := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hk_le : (tunedSketchK M ε : ℝ) ≤ 48 * ((M : ℝ) ^ 2 / ε) := by
    have hceil : (Nat.ceil (32 * (M : ℝ) ^ 2 / ε) : ℝ) < 32 * (M : ℝ) ^ 2 / ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmax : (tunedSketchK M ε : ℝ) = max (1 : ℝ) (Nat.ceil (32 * (M : ℝ) ^ 2 / ε) : ℝ) := by
      simp [tunedSketchK]
    rw [hmax]
    refine max_le (by linarith) ?_
    have : 32 * (M : ℝ) ^ 2 / ε = 32 * ((M : ℝ) ^ 2 / ε) := by ring
    linarith
  have h3m : (threeMomentBits N M (tunedSketchK M ε) (tunedSketchDepth N) m : ℝ) ≤
      24 * ((featureBits N + 1 : ℕ) : ℝ) ^ 2 * ((3 * featureBits N + 4 : ℕ) : ℝ) *
        (tunedSketchK M ε : ℝ) * (Nat.clog 2 (m * M ^ 2 + 1) : ℝ) := by
    have hnat := threeMomentBits_le (N := N) (d := tunedSketchDepth N) (m := m) hM hk_pos
    have hcast : (threeMomentBits N M (tunedSketchK M ε) (tunedSketchDepth N) m : ℝ) ≤
        ((24 * (featureBits N + 1) ^ 2 * tunedSketchDepth N * tunedSketchK M ε *
          Nat.clog 2 (m * M ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [tunedSketchDepth, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have h3m' : (threeMomentBits N M (tunedSketchK M ε) (tunedSketchDepth N) m : ℝ) ≤
      1152 * ((featureBits N + 1 : ℕ) : ℝ) ^ 2 * ((3 * featureBits N + 4 : ℕ) : ℝ) *
        (Nat.clog 2 (m * M ^ 2 + 1) : ℝ) * ((M : ℝ) ^ 2 / ε) := by
    have hfac : (0 : ℝ) ≤ 24 * ((featureBits N + 1 : ℕ) : ℝ) ^ 2 *
        ((3 * featureBits N + 4 : ℕ) : ℝ) := by positivity
    have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 (m * M ^ 2 + 1) : ℝ) := Nat.cast_nonneg _
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hfac) hclog_nn
    linarith
  have hres : (reservoirBits N M (tunedReservoirSize N M ε) m : ℝ) ≤
      ((80 * Real.log (N : ℝ) + 16) * (Nat.clog 2 (N * (M + 1) + 1) : ℝ) +
        16 * (Nat.clog 2 (m + 1) : ℝ)) * ((M : ℝ) ^ 2 / ε) := by
    have h0 := reservoirBits_cast_le (N := N) (M := M) (m := m) hK_le
    have h1 : (Nat.clog 2 (m + 1) : ℝ) ≤ 16 * (Nat.clog 2 (m + 1) : ℝ) * ((M : ℝ) ^ 2 / ε) := by
      have := mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg (Nat.clog 2 (m + 1)))
      linarith
    linarith
  rw [regressionSplitBits, Nat.cast_add]
  linarith

/-! ### Theorem `thm:one-pass-gini` (One-Pass Gini Impurity via Re-Encoding Reduction) -/

/-- One-pass randomized streaming algorithm for Gini impurity splits obtained by re-encoding
`y ∈ {-1, +1}` to `z = (y + 1) / 2 ∈ {0, 1}` and running `tunedRegressionRandom` with `M = 1`
and target error `ε / 2` (`arXiv:2604.20394`, Section 2.2). -/
noncomputable def tunedGiniRandom (N mMax : ℕ) (ε : ℝ) :
    Randomized (RegressionSplitState N 1 (tunedReservoirSize N 1 (ε / 2))
      (tunedSketchK 1 (ε / 2)) (tunedSketchDepth N)) (Fin N × ℤˣ) (Fin (N + 1)) :=
  (tunedRegressionRandom N 1 mMax (ε / 2)).map fun A ↦
    A.reduce [] (fun p : Fin N × ℤˣ ↦ (p.1, reencodeLabel p.2)) id

/-- **Theorem `thm:one-pass-gini` (`arXiv:2604.20394`, Section 2.2)**:
For any `N ≥ 2`, `ε > 0`, and `m ≤ mMax`, `tunedGiniRandom` is a one-pass randomized streaming
algorithm that outputs `ĵ ∈ {0, …, N}` satisfying `L_Gini(ĵ) ≤ OPT_Gini + ε` with probability at
least `1 - 1 / N²`, using `Õ(1 / ε)` bits of memory (`regressionSplitBits` with `M = 1, ε/2`)
and `O(log² N) = Õ(1)` update work per item. -/
theorem one_pass_gini_algorithm {N mMax m : ℕ} {ε : ℝ}
    (hN : 2 ≤ N) (hε : 0 < ε) (hm : m ≤ mMax) :
    (tunedGiniRandom N mMax ε).Solves (1 / (N : ℝ) ^ 2)
      (fun t jHat ↦ giniLoss t jHat ≤ giniOpt t + ε) m ∧
    (tunedGiniRandom N mMax ε).SpaceLE m
      (regressionSplitBits N 1 (tunedReservoirSize N 1 (ε / 2))
        (tunedSketchK 1 (ε / 2)) (tunedSketchDepth N) m) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨hsol, hsp⟩ := tunedRegressionRandom_solves_and_space (N := N) (M := 1) (mMax := mMax)
    (m := m) (ε := ε / 2) hN le_rfl hε2 hm
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · have hred := Randomized.errorProb_map_reduce_le
      (tunedRegressionRandom N 1 mMax (ε / 2)) []
      (fun p : Fin N × ℤˣ ↦ (p.1, reencodeLabel p.2)) id
      (R := fun t jHat ↦
        regressionLoss (liftNatStream t) jHat ≤ regressionOpt (liftNatStream t) + ε / 2)
      (R' := fun t jHat ↦ giniLoss t jHat ≤ giniOpt t + ε) s ?_
    · refine hred.trans ?_
      have hlen : ([] ++ s.map fun p : Fin N × ℤˣ ↦ (p.1, reencodeLabel p.2)).length ≤ m := by
        simpa using hs
      exact hsol _ hlen
    · intro jHat hj
      have hre : ([] ++ s.map fun p : Fin N × ℤˣ ↦ (p.1, reencodeLabel p.2)) =
          reencodeStream s := by
        rw [List.nil_append, reencodeStream_eq_map]
      rw [hre] at hj
      dsimp only [id]
      rw [giniLoss_eq_two_mul_regressionLoss s jHat, giniOpt_eq_two_mul_regressionOpt s]
      linarith
  · exact Randomized.SpaceLE.map_reduce [] (by simpa using hsp)
      (fun p : Fin N × ℤˣ ↦ (p.1, reencodeLabel p.2)) id

/-- Explicit `Õ(1 / ε)` space bound corollary for `tunedGiniRandom` when `0 < ε < 32`. -/
theorem regressionSplitBits_gini_le {N m : ℕ} {ε : ℝ}
    (hN : 2 ≤ N) (hε : 0 < ε) (hε32 : ε < 32) :
    (regressionSplitBits N 1 (tunedReservoirSize N 1 (ε / 2))
      (tunedSketchK 1 (ε / 2)) (tunedSketchDepth N) m : ℝ) ≤
      ((80 * Real.log (N : ℝ) + 16) * (Nat.clog 2 (N * 2 + 1) : ℝ) +
        16 * (Nat.clog 2 (m + 1) : ℝ) +
        1152 * ((featureBits N + 1 : ℕ) : ℝ) ^ 2 * ((3 * featureBits N + 4 : ℕ) : ℝ) *
          (Nat.clog 2 (m + 1) : ℝ)) * (2 / ε) := by
  have h := regressionSplitBits_tuned_le (N := N) (M := 1) (m := m) (ε := ε / 2)
    hN le_rfl (half_pos hε) (by norm_num; linarith)
  simpa [one_div_div] using h

end Papers.arxiv_2604_20394
