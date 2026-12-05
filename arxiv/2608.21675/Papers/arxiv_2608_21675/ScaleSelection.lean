module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "Dense ascending waves: A
   resolution of the Alon-Spencer conjecture", arXiv:2608.21675,
   https://arxiv.org/abs/2608.21675. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21675.LocalEnergy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global Scale Parameters and Multiscale Admissibility

This module formalizes the first half of Section 4 of Yaping Mao's paper
*Dense ascending waves: A resolution of the Alon–Spencer conjecture* (`arXiv:2608.21675`):
global constants (`\eqref{eq:global-constants}`), scale parameters $L, N, D_i, w_i, T_i$,
elementary parameter bounds (Lemma 4.1, ), dyadic gap classes
$\mathcal{G}_k$, large-gap pressure $B_i$, global short-gap square energy $W_i$, and the existence
of a common starting point admissible across at least $N/8 \ge \frac{1}{32}\log n$ scales
(Proposition 4.2, ).

## Main declarations

* `Papers.arxiv_2608_21675.scaleStep`, `Papers.arxiv_2608_21675.scaleRatio`,
  `Papers.arxiv_2608_21675.windowConst`, `Papers.arxiv_2608_21675.logStepConst`: global
  constants $q = 7$, $Q = 128$, $C_{\mathrm{win}} = 200$, and
  $c_* = \varepsilon / (2048 C_{\mathrm{win}})$.
* `Papers.arxiv_2608_21675.global_parameter_bounds`: Lemma 4.1.
* `Papers.arxiv_2608_21675.dyadicGapClass`, `Papers.arxiv_2608_21675.dyadicGapMass`,
  `Papers.arxiv_2608_21675.largeGapPressure`, `Papers.arxiv_2608_21675.globalShortGapEnergy`,
  `Papers.arxiv_2608_21675.IsAdmissibleAtScale`: dyadic gap statistics and admissibility.
* `Papers.arxiv_2608_21675.exists_common_admissible_point`: Proposition 4.2.

## Source correspondence

* Section 4: Lemma 4.1 and Proposition 4.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_21675

/-! ### Global constants and scale parameters (Lemma 4.1) -/

/-- Scale congruence modulus $q = 7$ (`\eqref{eq:global-constants}`). -/
def scaleStep : ℕ := 7

lemma scaleStep_def : scaleStep = 7 := rfl

/-- Geometric scale separation ratio $Q = 2^q = 128$ (`\eqref{eq:global-constants}`). -/
def scaleRatio : ℕ := 128

lemma scaleRatio_def : scaleRatio = 128 := rfl

/-- Main window constant $C_{\mathrm{win}} = 200$ (`\eqref{eq:global-constants}`). -/
def windowConst : ℝ := 200

lemma windowConst_def : windowConst = 200 := rfl

/-- Logarithmic step constant $c_* = \varepsilon / (2048 C_{\mathrm{win}})$
(`\eqref{eq:global-constants}`). -/
noncomputable def logStepConst : ℝ := energyEps / (2048 * windowConst)

lemma logStepConst_pos : 0 < logStepConst := by
  simp only [logStepConst, energyEps_def, windowConst]
  norm_num

/-- Local wave step parameter $L = \lfloor c_* \log n \rfloor$. -/
noncomputable def stepParam (n : ℕ) : ℕ :=
  Nat.floor (logStepConst * Real.log (n : ℝ))

/-- Number of dyadic scales $N = \lfloor \log_2(n / (64 C_{\mathrm{win}} L)) \rfloor$. -/
noncomputable def numScales (n : ℕ) : ℕ :=
  Nat.floor (Real.log ((n : ℝ) / (64 * windowConst * (stepParam n : ℝ))) / Real.log 2)

/-- Working scale $D_i = 2^i$. -/
def workingScale (i : ℕ) : ℝ :=
  (2 : ℝ) ^ i

lemma workingScale_def (i : ℕ) : workingScale i = (2 : ℝ) ^ i := rfl

/-- Main window length $w_i = C_{\mathrm{win}} D_i L$. -/
noncomputable def mainWindowLen (n i : ℕ) : ℝ :=
  windowConst * workingScale i * (stepParam n : ℝ)

lemma mainWindowLen_def (n i : ℕ) :
    mainWindowLen n i = windowConst * workingScale i * (stepParam n : ℝ) :=
  rfl

/-- Buffered window length $T_i = w_i + D_i$. -/
noncomputable def bufferedWindowLen (n i : ℕ) : ℝ :=
  mainWindowLen n i + workingScale i

lemma bufferedWindowLen_def (n i : ℕ) :
    bufferedWindowLen n i = mainWindowLen n i + workingScale i :=
  rfl

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hlog := Real.log_lt_log (by norm_num) hexp
  rwa [Real.log_exp] at hlog

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

/-- **Lemma 4.1**: for all sufficiently large $n$, the parameters
$L, N, w_i, T_i$ satisfy \eqref{eq:constant-estimates} and \eqref{eq:loss-estimates}. -/
theorem global_parameter_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ stepParam n ∧
      (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (numScales n : ℝ) ∧
      ∀ i ∈ Finset.Icc 1 (numScales n),
        mainWindowLen n i ≤ (n : ℝ) / 64 ∧
        bufferedWindowLen n i + 1 ≤ 2 * mainWindowLen n i ∧
        16 * windowConst * ((stepParam n : ℝ) / (numScales n : ℝ)) ≤ 1 / 16 ∧
        (16 * windowConst / energyEps) * ((stepParam n : ℝ) / (numScales n : ℝ)) ≤ 1 / 16 := by
  have hc_pos := logStepConst_pos
  have hw_pos : 0 < windowConst := by simp [windowConst]
  have h_log_tendsto : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_ev1 : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ Real.log (n : ℝ) :=
    h_log_tendsto.eventually (Filter.eventually_ge_atTop 4)
  have h_ev2 : ∀ᶠ n : ℕ in Filter.atTop, 1 / logStepConst ≤ Real.log (n : ℝ) :=
    h_log_tendsto.eventually (Filter.eventually_ge_atTop (1 / logStepConst))
  let C₀ : ℝ := 256 * windowConst * logStepConst
  have hC₀_pos : 0 < C₀ := by positivity
  let N_thresh : ℕ := Nat.ceil (C₀ ^ 4) + 1
  have h_ev3 : ∀ᶠ n : ℕ in Filter.atTop, N_thresh ≤ n := Filter.eventually_ge_atTop N_thresh
  filter_upwards [h_ev1, h_ev2, h_ev3] with n hlog4 hlog_c hn_thresh
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hL_ge1 : 1 ≤ stepParam n := by
    rw [stepParam, Nat.one_le_floor_iff]
    calc
      1 = logStepConst * (1 / logStepConst) := by field_simp
      _ ≤ logStepConst * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlog_c (le_of_lt hc_pos)
  have hL_pos : (0 : ℝ) < (stepParam n : ℝ) := by exact_mod_cast (show 0 < stepParam n by omega)
  have hL_le : (stepParam n : ℝ) ≤ logStepConst * Real.log (n : ℝ) :=
    Nat.floor_le (by positivity)
  have h_denom_pos : 0 < 64 * windowConst * (stepParam n : ℝ) := by positivity
  have h_rpow_q : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    norm_num
  have h_rpow_4 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    norm_num
  have h_C0_le_q : C₀ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hn_ge_C04 : C₀ ^ 4 ≤ (n : ℝ) := by
      have h1 : (N_thresh : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_thresh
      have h2 : C₀ ^ 4 ≤ (Nat.ceil (C₀ ^ 4) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (C₀ ^ 4) : ℝ) ≤ (N_thresh : ℝ) := by
        simp only [N_thresh]; push_cast; linarith
      linarith
    have hq_nonneg : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    by_contra hlt
    push Not at hlt
    have hpow_lt : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < C₀ ^ 4 :=
      pow_lt_pow_left₀ hlt hq_nonneg (by norm_num)
    linarith
  have h_log_bound : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_rpow_div (le_of_lt hn_pos) (show (0 : ℝ) < 1 / 4 by norm_num)
    linarith
  have h_denom_le_sqrt : 64 * windowConst * (stepParam n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hq_nonneg : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    calc
      64 * windowConst * (stepParam n : ℝ) ≤
          64 * windowConst * (logStepConst * Real.log (n : ℝ)) := by gcongr
      _ ≤ 64 * windowConst * (logStepConst * (4 * (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
      _ = C₀ * (n : ℝ) ^ (1 / 4 : ℝ) := by simp only [C₀]; ring
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h_C0_le_q hq_nonneg
      _ = ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := h_rpow_q
  have h_log_denom : Real.log (64 * windowConst * (stepParam n : ℝ)) ≤
      (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    calc
      Real.log (64 * windowConst * (stepParam n : ℝ)) ≤ Real.log ((n : ℝ) ^ (1 / 2 : ℝ)) :=
        Real.log_le_log h_denom_pos h_denom_le_sqrt
      _ = (1 / 2 : ℝ) * Real.log (n : ℝ) := Real.log_rpow hn_pos (1 / 2 : ℝ)
  have h_quot_pos : 0 < (n : ℝ) / (64 * windowConst * (stepParam n : ℝ)) :=
    div_pos hn_pos h_denom_pos
  have h_log2_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
      Real.log ((n : ℝ) / (64 * windowConst * (stepParam n : ℝ))) / Real.log 2 := by
    rw [Real.log_div hn_pos.ne' h_denom_pos.ne']
    have hnum : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
        Real.log (n : ℝ) - Real.log (64 * windowConst * (stepParam n : ℝ)) := by linarith
    have hlt1 := log_two_lt_one
    have hpos2 := log_two_pos
    rw [le_div_iff₀ hpos2]
    nlinarith
  have hN_ge : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (numScales n : ℝ) := by
    have hfloor := Nat.sub_one_lt_floor
      (Real.log ((n : ℝ) / (64 * windowConst * (stepParam n : ℝ))) / Real.log 2)
    have hN_cast : (numScales n : ℝ) =
        (Nat.floor
          (Real.log ((n : ℝ) / (64 * windowConst * (stepParam n : ℝ))) / Real.log 2) : ℝ) :=
      rfl
    linarith
  have hN_pos : (0 : ℝ) < (numScales n : ℝ) := by linarith
  refine ⟨hL_ge1, hN_ge, fun i hi ↦ ?_⟩
  simp only [Finset.mem_Icc] at hi
  have h_pow_le : workingScale i ≤ (n : ℝ) / (64 * windowConst * (stepParam n : ℝ)) := by
    have h2N : (2 : ℝ) ^ (numScales n) ≤ (n : ℝ) / (64 * windowConst * (stepParam n : ℝ)) := by
      have hfl := Nat.floor_le (by linarith : 0 ≤
        Real.log ((n : ℝ) / (64 * windowConst * (stepParam n : ℝ))) / Real.log 2)
      have hlog_pow : Real.log ((2 : ℝ) ^ (numScales n)) ≤
          Real.log ((n : ℝ) / (64 * windowConst * (stepParam n : ℝ))) := by
        rw [Real.log_pow]
        rw [le_div_iff₀ log_two_pos] at hfl
        dsimp only [numScales]
        linarith
      exact (Real.log_le_log_iff (by positivity) h_quot_pos).mp hlog_pow
    calc
      workingScale i = (2 : ℝ) ^ i := rfl
      _ ≤ (2 : ℝ) ^ (numScales n) := pow_le_pow_right₀ (by norm_num) hi.2
      _ ≤ (n : ℝ) / (64 * windowConst * (stepParam n : ℝ)) := h2N
  have hwi_le : mainWindowLen n i ≤ (n : ℝ) / 64 := by
    unfold mainWindowLen
    have h1 : windowConst * workingScale i * (stepParam n : ℝ) ≤
        windowConst * ((n : ℝ) / (64 * windowConst * (stepParam n : ℝ))) * (stepParam n : ℝ) := by
      gcongr
    have h2 : windowConst * ((n : ℝ) / (64 * windowConst * (stepParam n : ℝ))) *
        (stepParam n : ℝ) = (n : ℝ) / 64 := by
      simp only [windowConst] at h_denom_pos ⊢
      field_simp
    linarith
  have hDi_ge2 : 2 ≤ workingScale i := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hi.1
  have hL_ge1_r : (1 : ℝ) ≤ (stepParam n : ℝ) := by exact_mod_cast hL_ge1
  have hTi_le : bufferedWindowLen n i + 1 ≤ 2 * mainWindowLen n i := by
    simp only [bufferedWindowLen, mainWindowLen, windowConst]
    nlinarith
  have hLN_le : (stepParam n : ℝ) / (numScales n : ℝ) ≤ 4 * logStepConst := by
    rw [div_le_iff₀ hN_pos]
    nlinarith
  have hloss1 : 16 * windowConst * ((stepParam n : ℝ) / (numScales n : ℝ)) ≤ 1 / 16 := by
    have h1 : 16 * windowConst * ((stepParam n : ℝ) / (numScales n : ℝ)) ≤
        16 * windowConst * (4 * logStepConst) :=
      mul_le_mul_of_nonneg_left hLN_le (by simp [windowConst])
    have h2 : 16 * windowConst * (4 * logStepConst) ≤ 1 / 16 := by
      simp only [windowConst, logStepConst, energyEps_def]
      norm_num
    linarith
  have hloss2 :
      (16 * windowConst / energyEps) * ((stepParam n : ℝ) / (numScales n : ℝ)) ≤ 1 / 16 := by
    have h1 : (16 * windowConst / energyEps) * ((stepParam n : ℝ) / (numScales n : ℝ)) ≤
        (16 * windowConst / energyEps) * (4 * logStepConst) :=
      mul_le_mul_of_nonneg_left hLN_le (by simp [windowConst, energyEps_def])
    have h2 : (16 * windowConst / energyEps) * (4 * logStepConst) ≤ 1 / 16 := by
      simp only [windowConst, logStepConst, energyEps_def]
      norm_num
    linarith
  exact ⟨hwi_le, hTi_le, hloss1, hloss2⟩

/-! ### Dyadic gap classes, large-gap pressure, and global short-gap energy -/

/-- Dyadic gap class $\mathcal{G}_k = \{G \in \mathcal{G}(A) : 2^k \le |G| < 2^{k+1}\}$. -/
noncomputable def dyadicGapClass (A : Finset ℤ) (k : ℕ) : Finset ℤ :=
  by
    classical
    exact (gapLefts A).filter fun a ↦
      (2 : ℝ) ^ k ≤ gapLengthReal A a ∧ gapLengthReal A a < (2 : ℝ) ^ (k + 1)

/-- Total gap length $u_k = \sum_{G \in \mathcal{G}_k} |G|$ in dyadic class $k$. -/
noncomputable def dyadicGapMass (A : Finset ℤ) (k : ℕ) : ℝ :=
  ∑ a ∈ dyadicGapClass A k, gapLengthReal A a

/-- Large-gap pressure $B_i = \sum_{j=0}^{n-1} 2^{-j} u_{i+j}$ at scale $D_i$. -/
noncomputable def largeGapPressure (A : Finset ℤ) (n i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (2 : ℝ) ^ (-(j : ℤ)) * dyadicGapMass A (i + j)

/-- Global short-gap square energy $W_i = \sum_{|G| < D_i} |G|^2 / D_i$ at scale $D_i$. -/
noncomputable def globalShortGapEnergy (A : Finset ℤ) (i : ℕ) : ℝ :=
  by
    classical
    exact ∑ a ∈ (gapLefts A).filter fun a ↦ gapLengthReal A a < workingScale i,
      (gapLengthReal A a) ^ 2 / workingScale i

/-- A point $x \in A$ is admissible at scale $i$ if $[x, x + T_i] \subseteq (-\infty, \max A]$,
$[x, x + T_i]$ meets no gap of length $\ge D_i$, and $\mathcal{E}_{D_i}^{<}([x, x + T_i]) \le
\varepsilon D_i$. -/
def IsAdmissibleAtScale (A : Finset ℤ) (hA : A.Nonempty) (n i : ℕ) (x : ℤ) : Prop :=
  x ∈ A ∧
  (x : ℝ) + bufferedWindowLen n i ≤ (A.max' hA : ℝ) ∧
  (∀ a ∈ gapLefts A,
    (gapInterval A a ∩ Set.Icc (x : ℝ) ((x : ℝ) + bufferedWindowLen n i)).Nonempty →
    gapLengthReal A a < workingScale i) ∧
  shortGapEnergy A (workingScale i) (Set.Icc (x : ℝ) ((x : ℝ) + bufferedWindowLen n i)) ≤
    energyEps * workingScale i

lemma sum_gapLengthReal_le {n : ℕ} {A : Finset ℤ} (hA : A.Nonempty) (hsub : A ⊆ IccOne n) :
    ∑ a ∈ gapLefts A, gapLengthReal A a ≤ (n : ℝ) := by
  have hsum_int := sum_gapLength_eq hA
  have hmin := mem_iccOne.mp (hsub (Finset.min'_mem A hA))
  have hmax := mem_iccOne.mp (hsub (Finset.max'_mem A hA))
  have hle_int : ∑ a ∈ gapLefts A, gapLength A a ≤ (n : ℤ) := by omega
  have hcast : ∑ a ∈ gapLefts A, gapLengthReal A a =
      ((∑ a ∈ gapLefts A, gapLength A a : ℤ) : ℝ) := by
    simp [gapLengthReal_eq_cast]
  rw [hcast]
  exact_mod_cast hle_int

lemma sum_dyadicGapMass_le {n : ℕ} {A : Finset ℤ} (hA : A.Nonempty) (hsub : A ⊆ IccOne n)
    (M : ℕ) :
    ∑ k ∈ Finset.range M, dyadicGapMass A k ≤ (n : ℝ) := by
  classical
  have h_disj : (Finset.range M : Set ℕ).PairwiseDisjoint (dyadicGapClass A) := by
    intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [dyadicGapClass, Finset.mem_filter] at ha₁ ha₂
    rcases lt_trichotomy k₁ k₂ with h12 | rfl | h21
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [ha₁.2.2, ha₂.2.1]
    · exact hne rfl
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [ha₂.2.2, ha₁.2.1]
  have h_sub_gl : (Finset.range M).biUnion (dyadicGapClass A) ⊆ gapLefts A := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨k, _, hka⟩
    exact (Finset.mem_filter.mp hka).1
  calc
    ∑ k ∈ Finset.range M, dyadicGapMass A k =
        ∑ a ∈ (Finset.range M).biUnion (dyadicGapClass A), gapLengthReal A a :=
      (Finset.sum_biUnion h_disj).symm
    _ ≤ ∑ a ∈ gapLefts A, gapLengthReal A a :=
      Finset.sum_le_sum_of_subset_of_nonneg h_sub_gl fun a ha _ ↦
        le_of_lt (zero_lt_gapLengthReal ha)
    _ ≤ (n : ℝ) := sum_gapLengthReal_le hA hsub

private lemma sum_zpow_two_neg_le_two (m : ℕ) :
    ∑ r ∈ Finset.range m, (2 : ℝ) ^ (-(r : ℤ)) ≤ 2 := by
  have h_step : ∀ k : ℕ, ∑ r ∈ Finset.range k, (2 : ℝ) ^ (-(r : ℤ)) =
      2 - (2 : ℝ) ^ (-((k : ℤ) - 1)) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ihk =>
      rw [Finset.sum_range_succ, ihk]
      have hpow : (2 : ℝ) ^ (-(k : ℤ)) =
          (2 : ℝ) ^ (-((k : ℤ) - 1)) - (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) - 1)) := by
        have hexp : -((k : ℤ) - 1) = -(k : ℤ) + 1 := by omega
        have hexp2 : -(((k + 1 : ℕ) : ℤ) - 1) = -(k : ℤ) := by omega
        rw [hexp, hexp2, zpow_add₀ (by norm_num), zpow_one]
        ring
      linarith
  rw [h_step m]
  have hnonneg : 0 ≤ (2 : ℝ) ^ (-((m : ℤ) - 1)) := by positivity
  linarith

/-- Equation (`\eqref{eq:sum-pressure}`): $\sum_{i=1}^N B_i \le 2 n$. -/
theorem sum_largeGapPressure_le {n : ℕ} {A : Finset ℤ} (hA : A.Nonempty) (hsub : A ⊆ IccOne n)
    (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, largeGapPressure A n i ≤ 2 * (n : ℝ) := by
  classical
  have h_reidx : ∑ i ∈ Finset.Icc 1 N, largeGapPressure A n i ≤
      ∑ k ∈ Finset.range (N + n + 1), 2 * dyadicGapMass A k := by
    unfold largeGapPressure
    have h_split : ∀ i ∈ Finset.Icc 1 N,
        ∑ j ∈ Finset.range n, (2 : ℝ) ^ (-(j : ℤ)) * dyadicGapMass A (i + j) =
          ∑ k ∈ Finset.range (N + n + 1),
            if (i ≤ k ∧ k < i + n) then
              (2 : ℝ) ^ (-((k - i : ℕ) : ℤ)) * dyadicGapMass A k
            else 0 := by
      intro i hi
      have hi_mem := Finset.mem_Icc.mp hi
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ i + j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · intro j₁ _ j₂ _ h
        omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        simp
    rw [Finset.sum_congr rfl h_split, Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc
      ∑ i ∈ Finset.Icc 1 N,
          (if (i ≤ k ∧ k < i + n) then
            (2 : ℝ) ^ (-((k - i : ℕ) : ℤ)) * dyadicGapMass A k
          else 0) ≤
          ∑ i ∈ Finset.Icc 1 N,
            if i ≤ k then (2 : ℝ) ^ (-((k - i : ℕ) : ℤ)) * dyadicGapMass A k else 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases h1 : i ≤ k ∧ k < i + n
        · rw [ite_eq_left h1, ite_eq_left h1.1]
        · rw [ite_eq_right h1]
          split_ifs
          · have hmass_nonneg : 0 ≤ dyadicGapMass A k :=
              Finset.sum_nonneg fun a ha ↦
                le_of_lt (zero_lt_gapLengthReal (Finset.mem_filter.mp ha).1)
            positivity
          · exact le_rfl
      _ = (∑ i ∈ (Finset.Icc 1 N).filter (· ≤ k), (2 : ℝ) ^ (-((k - i : ℕ) : ℤ))) *
            dyadicGapMass A k := by
        rw [← Finset.sum_filter, Finset.sum_mul]
      _ ≤ 2 * dyadicGapMass A k := by
        have hmass_nonneg : 0 ≤ dyadicGapMass A k :=
          Finset.sum_nonneg fun a ha ↦
            le_of_lt (zero_lt_gapLengthReal (Finset.mem_filter.mp ha).1)
        refine mul_le_mul_of_nonneg_right ?_ hmass_nonneg
        let f : ℕ → ℕ := fun i ↦ k - i
        have h_img : ∑ i ∈ (Finset.Icc 1 N).filter (· ≤ k), (2 : ℝ) ^ (-((k - i : ℕ) : ℤ)) =
            ∑ r ∈ ((Finset.Icc 1 N).filter (· ≤ k)).image f, (2 : ℝ) ^ (-(r : ℤ)) := by
          symm
          refine Finset.sum_image fun i₁ hi₁ i₂ hi₂ h ↦ ?_
          have hi₁' := (Finset.mem_filter.mp hi₁).2
          have hi₂' := (Finset.mem_filter.mp hi₂).2
          dsimp only [f] at h
          omega
        have h_inj : ∑ i ∈ (Finset.Icc 1 N).filter (· ≤ k), (2 : ℝ) ^ (-((k - i : ℕ) : ℤ)) ≤
            ∑ r ∈ Finset.range (k + 1), (2 : ℝ) ^ (-(r : ℤ)) := by
          rw [h_img]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ ↦ by positivity
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
          have hi' := Finset.mem_filter.mp hi
          have h1 := (Finset.mem_Icc.mp hi'.1).1
          have h2 := hi'.2
          dsimp only [f]
          exact Finset.mem_range.mpr (by omega)
        exact le_trans h_inj (sum_zpow_two_neg_le_two (k + 1))
  calc
    ∑ i ∈ Finset.Icc 1 N, largeGapPressure A n i ≤
        ∑ k ∈ Finset.range (N + n + 1), 2 * dyadicGapMass A k := h_reidx
    _ = 2 * ∑ k ∈ Finset.range (N + n + 1), dyadicGapMass A k := by rw [← Finset.mul_sum]
    _ ≤ 2 * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_dyadicGapMass_le hA hsub (N + n + 1)) (by norm_num)

/-- Equation (`\eqref{eq:sum-energy}`): $\sum_{i=1}^N W_i \le 2 n$. -/
theorem sum_globalShortGapEnergy_le {n : ℕ} {A : Finset ℤ} (hA : A.Nonempty) (hsub : A ⊆ IccOne n)
    (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, globalShortGapEnergy A i ≤ 2 * (n : ℝ) := by
  classical
  have h_swap : ∑ i ∈ Finset.Icc 1 N, globalShortGapEnergy A i =
      ∑ a ∈ gapLefts A, ∑ i ∈ (Finset.Icc 1 N).filter (fun i ↦ gapLengthReal A a < workingScale i),
        (gapLengthReal A a) ^ 2 / workingScale i := by
    have h_inner : ∀ i ∈ Finset.Icc 1 N,
        globalShortGapEnergy A i =
          ∑ a ∈ gapLefts A,
            if gapLengthReal A a < workingScale i then
              (gapLengthReal A a) ^ 2 / workingScale i
            else 0 := by
      intro i _
      unfold globalShortGapEnergy
      rw [← Finset.sum_filter]
    rw [Finset.sum_congr rfl h_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_filter]
  rw [h_swap]
  have h_each : ∀ a ∈ gapLefts A,
      ∑ i ∈ (Finset.Icc 1 N).filter (fun i ↦ gapLengthReal A a < workingScale i),
        (gapLengthReal A a) ^ 2 / workingScale i ≤ 2 * gapLengthReal A a := by
    intro a ha
    let S := (Finset.Icc 1 N).filter fun i ↦ gapLengthReal A a < workingScale i
    change ∑ i ∈ S, (gapLengthReal A a) ^ 2 / workingScale i ≤ 2 * gapLengthReal A a
    by_cases hS : S.Nonempty
    · set i₀ := S.min' hS
      have hi₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
      have hlen_pos := zero_lt_gapLengthReal ha
      have hwi₀_pos : 0 < workingScale i₀ := by unfold workingScale; positivity
      let g : ℕ → ℕ := fun i ↦ i - i₀
      have h_term_le : ∑ i ∈ S, (gapLengthReal A a) ^ 2 / workingScale i ≤
          ∑ i ∈ S, ((gapLengthReal A a) ^ 2 / workingScale i₀) *
            (2 : ℝ) ^ (-(g i : ℤ)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hle : i₀ ≤ i := Finset.min'_le S i hi
        have hpow_eq : workingScale i = workingScale i₀ * (2 : ℝ) ^ (i - i₀) := by
          unfold workingScale
          rw [← pow_add, Nat.add_sub_of_le hle]
        dsimp only [g]
        rw [hpow_eq, zpow_neg, zpow_natCast]
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (i - i₀) := by positivity
        have heq : (gapLengthReal A a) ^ 2 / (workingScale i₀ * (2 : ℝ) ^ (i - i₀)) =
            ((gapLengthReal A a) ^ 2 / workingScale i₀) * ((2 : ℝ) ^ (i - i₀))⁻¹ := by
          field_simp
        rw [heq]
      have h_img : ∑ i ∈ S, ((gapLengthReal A a) ^ 2 / workingScale i₀) *
            (2 : ℝ) ^ (-(g i : ℤ)) =
          ∑ r ∈ S.image g, ((gapLengthReal A a) ^ 2 / workingScale i₀) *
            (2 : ℝ) ^ (-(r : ℤ)) := by
        symm
        refine Finset.sum_image fun i₁ hi₁ i₂ hi₂ h ↦ ?_
        have h1 : i₀ ≤ i₁ := Finset.min'_le S i₁ hi₁
        have h2 : i₀ ≤ i₂ := Finset.min'_le S i₂ hi₂
        dsimp only [g] at h
        omega
      have h_bound : ∑ i ∈ S, (gapLengthReal A a) ^ 2 / workingScale i ≤
          ((gapLengthReal A a) ^ 2 / workingScale i₀) *
            ∑ r ∈ Finset.range (N + 1), (2 : ℝ) ^ (-(r : ℤ)) := by
        rw [Finset.mul_sum]
        refine le_trans h_term_le ?_
        rw [h_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ ↦ by positivity
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
        have hi' := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
        have hle : i₀ ≤ i := Finset.min'_le S i hi
        dsimp only [g]
        exact Finset.mem_range.mpr (by omega)
      have h_coeff : (gapLengthReal A a) ^ 2 / workingScale i₀ ≤ gapLengthReal A a := by
        rw [div_le_iff₀ hwi₀_pos]
        nlinarith [hi₀_mem.2]
      calc
        ∑ i ∈ S, (gapLengthReal A a) ^ 2 / workingScale i ≤
            ((gapLengthReal A a) ^ 2 / workingScale i₀) *
              ∑ r ∈ Finset.range (N + 1), (2 : ℝ) ^ (-(r : ℤ)) := h_bound
        _ ≤ gapLengthReal A a * 2 := by
          have hsum_le := sum_zpow_two_neg_le_two (N + 1)
          have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range (N + 1), (2 : ℝ) ^ (-(r : ℤ)) :=
            Finset.sum_nonneg fun r _ ↦ by positivity
          nlinarith
        _ = 2 * gapLengthReal A a := by ring
    · have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      rw [hS_empty, Finset.sum_empty]
      have := zero_lt_gapLengthReal ha
      linarith
  calc
    ∑ a ∈ gapLefts A,
        ∑ i ∈ (Finset.Icc 1 N).filter (fun i ↦ gapLengthReal A a < workingScale i),
          (gapLengthReal A a) ^ 2 / workingScale i ≤
        ∑ a ∈ gapLefts A, 2 * gapLengthReal A a := Finset.sum_le_sum h_each
    _ = 2 * ∑ a ∈ gapLefts A, gapLengthReal A a := by rw [← Finset.mul_sum]
    _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left (sum_gapLengthReal_le hA hsub) (by norm_num)

/-! ### Proposition 4.2: Common admissible starting point across many scales -/

/-- **Proposition 4.2**: for all sufficiently large $n$ and every
$A \subseteq [n]$ with $|A| \ge n / 2$, there exist $x^* \in A$ and $I \subseteq [N]$ such that
$x^*$ is admissible at every scale $i \in I$ and $|I| \ge N / 8 \ge \frac{1}{32} \log n$. -/
theorem exists_common_admissible_point :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {A : Finset ℤ} (hA : A.Nonempty), HasHalfDensity n A →
        ∃ xStar ∈ A, ∃ I ⊆ Finset.Icc 1 (numScales n),
          (∀ i ∈ I, IsAdmissibleAtScale A hA n i xStar) ∧
          (numScales n : ℝ) / 8 ≤ (I.card : ℝ) ∧
          (1 / 32 : ℝ) * Real.log (n : ℝ) ≤ (I.card : ℝ) := by
  classical
  filter_upwards [global_parameter_bounds, Filter.eventually_ge_atTop 64] with n hparams hn64
  rcases hparams with ⟨hL_ge1, hN_ge, hscale_bounds⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hN_pos : (0 : ℝ) < (numScales n : ℝ) := by linarith
  have hL_pos : (0 : ℝ) < (stepParam n : ℝ) := by exact_mod_cast (show 0 < stepParam n by omega)
  intro A hA hdense
  set N := numScales n
  let goodScales : Finset ℕ := (Finset.Icc 1 N).filter fun i ↦
    largeGapPressure A n i ≤ 8 * (n : ℝ) / (N : ℝ) ∧
    globalShortGapEnergy A i ≤ 8 * (n : ℝ) / (N : ℝ)
  have h_good_card : (N : ℝ) / 2 ≤ (goodScales.card : ℝ) := by
    let badB := (Finset.Icc 1 N).filter fun i ↦ 8 * (n : ℝ) / (N : ℝ) < largeGapPressure A n i
    let badW := (Finset.Icc 1 N).filter fun i ↦ 8 * (n : ℝ) / (N : ℝ) < globalShortGapEnergy A i
    have hbadB_le : (badB.card : ℝ) ≤ (N : ℝ) / 4 := by
      have hmarkov : (badB.card : ℝ) * (8 * (n : ℝ) / (N : ℝ)) ≤
          ∑ i ∈ Finset.Icc 1 N, largeGapPressure A n i := by
        calc
          (badB.card : ℝ) * (8 * (n : ℝ) / (N : ℝ)) =
              ∑ _i ∈ badB, (8 * (n : ℝ) / (N : ℝ)) := by simp
          _ ≤ ∑ i ∈ badB, largeGapPressure A n i :=
            Finset.sum_le_sum fun i hi ↦ le_of_lt (Finset.mem_filter.mp hi).2
          _ ≤ ∑ i ∈ Finset.Icc 1 N, largeGapPressure A n i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ by
              unfold largeGapPressure
              refine Finset.sum_nonneg fun j _ ↦ ?_
              have hmass : 0 ≤ dyadicGapMass A (i + j) :=
                Finset.sum_nonneg fun a ha ↦
                  le_of_lt (zero_lt_gapLengthReal (Finset.mem_filter.mp ha).1)
              positivity
      have hsumB := sum_largeGapPressure_le hA hdense.1 N
      have h1 : (badB.card : ℝ) * (8 * (n : ℝ) / (N : ℝ)) ≤ 2 * (n : ℝ) := le_trans hmarkov hsumB
      rw [mul_div_assoc', div_le_iff₀ hN_pos] at h1
      nlinarith
    have hbadW_le : (badW.card : ℝ) ≤ (N : ℝ) / 4 := by
      have hmarkov : (badW.card : ℝ) * (8 * (n : ℝ) / (N : ℝ)) ≤
          ∑ i ∈ Finset.Icc 1 N, globalShortGapEnergy A i := by
        calc
          (badW.card : ℝ) * (8 * (n : ℝ) / (N : ℝ)) =
              ∑ _i ∈ badW, (8 * (n : ℝ) / (N : ℝ)) := by simp
          _ ≤ ∑ i ∈ badW, globalShortGapEnergy A i :=
            Finset.sum_le_sum fun i hi ↦ le_of_lt (Finset.mem_filter.mp hi).2
          _ ≤ ∑ i ∈ Finset.Icc 1 N, globalShortGapEnergy A i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ by
              unfold globalShortGapEnergy
              refine Finset.sum_nonneg fun a _ ↦ ?_
              have : 0 < workingScale i := by unfold workingScale; positivity
              positivity
      have hsumW := sum_globalShortGapEnergy_le hA hdense.1 N
      have h1 : (badW.card : ℝ) * (8 * (n : ℝ) / (N : ℝ)) ≤ 2 * (n : ℝ) := le_trans hmarkov hsumW
      rw [mul_div_assoc', div_le_iff₀ hN_pos] at h1
      nlinarith
    have hcover : Finset.Icc 1 N ⊆ goodScales ∪ (badB ∪ badW) := by
      intro i hi
      simp only [goodScales, badB, badW, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : largeGapPressure A n i ≤ 8 * (n : ℝ) / (N : ℝ)
      · by_cases h2 : globalShortGapEnergy A i ≤ 8 * (n : ℝ) / (N : ℝ)
        · exact Or.inl ⟨hi, h1, h2⟩
        · push Not at h2
          exact Or.inr (Or.inr ⟨hi, h2⟩)
      · push Not at h1
        exact Or.inr (Or.inl ⟨hi, h1⟩)
    have hcard_cover : (Finset.Icc 1 N).card ≤ goodScales.card + badB.card + badW.card := by
      calc
        (Finset.Icc 1 N).card ≤ (goodScales ∪ (badB ∪ badW)).card := Finset.card_le_card hcover
        _ ≤ goodScales.card + (badB ∪ badW).card := Finset.card_union_le _ _
        _ ≤ goodScales.card + (badB.card + badW.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = goodScales.card + badB.card + badW.card := by ring
    have hIcc_card : (Finset.Icc 1 N).card = N := by simp
    rw [hIcc_card] at hcard_cover
    have hcard_r : (N : ℝ) ≤ (goodScales.card : ℝ) + (badB.card : ℝ) + (badW.card : ℝ) := by
      exact_mod_cast hcard_cover
    linarith
  have h_adm_at_good : ∀ i ∈ goodScales,
      (n : ℝ) / 4 ≤ ((A.filter fun (x : ℤ) ↦ IsAdmissibleAtScale A hA n i x).card : ℝ) := by
    intro i hi
    have hi_mem := Finset.mem_filter.mp hi
    rcases hscale_bounds i hi_mem.1 with ⟨hwi_le, hTi_le, hloss1, hloss2⟩
    have hDi_pos : 0 < workingScale i := by unfold workingScale; positivity
    have hTi_pos : 0 < bufferedWindowLen n i := by
      unfold bufferedWindowLen mainWindowLen windowConst
      positivity
    let K := Nat.floor (bufferedWindowLen n i)
    have hK_le : (K : ℝ) ≤ bufferedWindowLen n i := Nat.floor_le (le_of_lt hTi_pos)
    have h_int_box_card : ∀ b : ℤ,
        ((A.filter fun (x : ℤ) ↦
          (b : ℝ) - bufferedWindowLen n i < (x : ℝ) ∧ (x : ℝ) ≤ (b : ℝ)).card : ℝ) ≤
          2 * mainWindowLen n i := by
      intro b
      have hsub_icc :
          (A.filter fun (x : ℤ) ↦
            (b : ℝ) - bufferedWindowLen n i < (x : ℝ) ∧ (x : ℝ) ≤ (b : ℝ)) ⊆
          Finset.Icc (b - (K : ℤ)) b := by
        intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_Icc]
        refine ⟨?_, Int.cast_le.mp hx'.2⟩
        have hlt : (b : ℝ) - (K : ℝ) - 1 < (x : ℝ) := by
          have hfl := Nat.sub_one_lt_floor (bufferedWindowLen n i)
          linarith
        have hlt_z : b - (K : ℤ) - 1 < x := by exact_mod_cast hlt
        omega
      have hcard_icc : (Finset.Icc (b - (K : ℤ)) b).card = K + 1 := by
        rw [Int.card_Icc]
        omega
      have hcard_le : ((A.filter fun (x : ℤ) ↦
          (b : ℝ) - bufferedWindowLen n i < (x : ℝ) ∧ (x : ℝ) ≤ (b : ℝ)).card : ℝ) ≤
            (K : ℝ) + 1 := by
        have h1 : (A.filter fun (x : ℤ) ↦
            (b : ℝ) - bufferedWindowLen n i < (x : ℝ) ∧ (x : ℝ) ≤ (b : ℝ)).card ≤
            K + 1 := le_trans (Finset.card_le_card hsub_icc) (le_of_eq hcard_icc)
        exact_mod_cast h1
      linarith
    let touchSet : ℤ → Finset ℤ := fun a ↦
      A.filter fun (x : ℤ) ↦
        (gapInterval A a ∩ Set.Icc (x : ℝ) ((x : ℝ) + bufferedWindowLen n i)).Nonempty
    have h_touch_card : ∀ a ∈ gapLefts A, ((touchSet a).card : ℝ) ≤ 2 * mainWindowLen n i := by
      intro a _
      have hsub : touchSet a ⊆
          A.filter fun (x : ℤ) ↦ (a : ℝ) - bufferedWindowLen n i < (x : ℝ) ∧ (x : ℝ) ≤ (a : ℝ) := by
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        rcases hx'.2 with ⟨z, hz_gap, hz_win⟩
        simp only [gapInterval_def, Set.mem_Ioo] at hz_gap
        simp only [Set.mem_Icc] at hz_win
        refine Finset.mem_filter.mpr ⟨hx'.1, by linarith, ?_⟩
        by_contra hxa
        push Not at hxa
        have hax_z : a < x := Int.cast_lt.mp hxa
        have hgr_le : gapRight A a ≤ x := gapRight_le_of_lt hx'.1 hax_z
        have hgr_le_r : (gapRight A a : ℝ) ≤ (x : ℝ) := Int.cast_le.mpr hgr_le
        linarith
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (h_int_box_card a)
    let bad1 := A.filter fun (x : ℤ) ↦ ¬ ((x : ℝ) + bufferedWindowLen n i ≤ (A.max' hA : ℝ))
    have hbad1_card : (bad1.card : ℝ) ≤ (n : ℝ) / 32 := by
      have hsub : bad1 ⊆ A.filter fun (x : ℤ) ↦
          ((A.max' hA : ℝ) - bufferedWindowLen n i < (x : ℝ) ∧ (x : ℝ) ≤ (A.max' hA : ℝ)) := by
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hx'.1, by linarith [hx'.2], ?_⟩
        exact Int.cast_le.mpr (Finset.le_max' A x hx'.1)
      calc
        (bad1.card : ℝ) ≤ 2 * mainWindowLen n i :=
          le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (h_int_box_card (A.max' hA))
        _ ≤ 2 * ((n : ℝ) / 64) := by linarith
        _ = (n : ℝ) / 32 := by ring
    let bad2 := A.filter fun (x : ℤ) ↦ ¬ (∀ a ∈ gapLefts A,
      (gapInterval A a ∩ Set.Icc (x : ℝ) ((x : ℝ) + bufferedWindowLen n i)).Nonempty →
      gapLengthReal A a < workingScale i)
    have hbad2_card : (bad2.card : ℝ) ≤ (n : ℝ) / 16 := by
      have hsub : bad2 ⊆ (Finset.range n).biUnion fun j ↦
          (dyadicGapClass A (i + j)).biUnion touchSet := by
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        push Not at hx'
        rcases hx'.2 with ⟨a, ha_gl, ha_int, ha_ge⟩
        have hlen_lt_n : gapLength A a < (n : ℤ) := by
          have hsum_all := sum_gapLength_eq hA
          have hsingle : gapLength A a ≤ ∑ b ∈ gapLefts A, gapLength A b :=
            Finset.single_le_sum (fun b hb ↦ by have := one_le_gapLength hb; omega) ha_gl
          have hmin := mem_iccOne.mp (hdense.1 (Finset.min'_mem A hA))
          have hmax := mem_iccOne.mp (hdense.1 (Finset.max'_mem A hA))
          omega
        have hlen_nat : 1 ≤ (gapLength A a).toNat ∧ (gapLength A a).toNat < n := by
          have := one_le_gapLength ha_gl
          omega
        set k := Nat.log 2 (gapLength A a).toNat
        have hk_ge_i : i ≤ k := by
          by_contra hlt
          push Not at hlt
          have hhi : (gapLength A a).toNat < 2 ^ (k + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) _
          have hpow_le : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hlt_r : gapLengthReal A a < workingScale i := by
            rw [gapLengthReal_eq_cast]
            unfold workingScale
            have : ((gapLength A a).toNat : ℝ) < ((2 ^ i : ℕ) : ℝ) :=
              Nat.cast_lt.mpr (lt_of_lt_of_le hhi hpow_le)
            have hcast_eq : ((gapLength A a).toNat : ℝ) = (gapLength A a : ℝ) := by
              have : ((gapLength A a).toNat : ℤ) = gapLength A a :=
                Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            push_cast at this
            linarith
          linarith
        have hk_lt : k < i + n := by
          have hk_le_n : k < n :=
            (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr
              (lt_of_lt_of_le hlen_nat.2 (Nat.le_of_lt (Nat.lt_two_pow_self)))
          omega
        have ha_class : a ∈ dyadicGapClass A (i + (k - i)) := by
          have hk_eq : i + (k - i) = k := by omega
          rw [hk_eq]
          refine Finset.mem_filter.mpr ⟨ha_gl, ?_, ?_⟩
          · rw [gapLengthReal_eq_cast]
            have hlo : 2 ^ k ≤ (gapLength A a).toNat := Nat.pow_log_le_self 2 (by omega)
            have hcast_eq : ((gapLength A a).toNat : ℝ) = (gapLength A a : ℝ) := by
              have : ((gapLength A a).toNat : ℤ) = gapLength A a :=
                Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            have : ((2 ^ k : ℕ) : ℝ) ≤ ((gapLength A a).toNat : ℝ) := Nat.cast_le.mpr hlo
            push_cast at this
            linarith
          · rw [gapLengthReal_eq_cast]
            have hhi : (gapLength A a).toNat < 2 ^ (k + 1) :=
              Nat.lt_pow_succ_log_self (by norm_num) _
            have hcast_eq : ((gapLength A a).toNat : ℝ) = (gapLength A a : ℝ) := by
              have : ((gapLength A a).toNat : ℤ) = gapLength A a :=
                Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            have : ((gapLength A a).toNat : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hhi
            push_cast at this
            linarith
        exact Finset.mem_biUnion.mpr ⟨k - i, Finset.mem_range.mpr (by omega),
          Finset.mem_biUnion.mpr ⟨a, ha_class, Finset.mem_filter.mpr ⟨hx'.1, ha_int⟩⟩⟩
      have hcard_le : (bad2.card : ℝ) ≤
          ∑ j ∈ Finset.range n, ∑ a ∈ dyadicGapClass A (i + j), ((touchSet a).card : ℝ) := by
        have h1 : bad2.card ≤
            ∑ j ∈ Finset.range n, ∑ a ∈ dyadicGapClass A (i + j), (touchSet a).card :=
          le_trans (Finset.card_le_card hsub)
            (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
        exact_mod_cast h1
      have hclass_bound : ∀ j : ℕ,
          ∑ a ∈ dyadicGapClass A (i + j), ((touchSet a).card : ℝ) ≤
            (2 * mainWindowLen n i / workingScale i) *
              ((2 : ℝ) ^ (-(j : ℤ)) * dyadicGapMass A (i + j)) := by
        intro j
        have h_term : ∀ a ∈ dyadicGapClass A (i + j),
            ((touchSet a).card : ℝ) ≤
              (2 * mainWindowLen n i / workingScale i) *
                ((2 : ℝ) ^ (-(j : ℤ)) * gapLengthReal A a) := by
          intro a ha
          have ha' := Finset.mem_filter.mp ha
          have htc := h_touch_card a ha'.1
          have hlen_ge : workingScale i * (2 : ℝ) ^ j ≤ gapLengthReal A a := by
            unfold workingScale
            rw [← pow_add]
            exact ha'.2.1
          have hpowj_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have h_inv : (2 : ℝ) ^ (-(j : ℤ)) * (workingScale i * (2 : ℝ) ^ j) = workingScale i := by
            rw [zpow_neg, zpow_natCast]
            field_simp
          have h_scale : 1 ≤ (2 : ℝ) ^ (-(j : ℤ)) * gapLengthReal A a / workingScale i := by
            rw [one_le_div hDi_pos]
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) by positivity]
          have hnonneg_w : 0 ≤ 2 * mainWindowLen n i := by
            unfold mainWindowLen windowConst; positivity
          calc
            ((touchSet a).card : ℝ) ≤ 2 * mainWindowLen n i := htc
            _ ≤ (2 * mainWindowLen n i) *
                  ((2 : ℝ) ^ (-(j : ℤ)) * gapLengthReal A a / workingScale i) := by
              nlinarith
            _ = (2 * mainWindowLen n i / workingScale i) *
                  ((2 : ℝ) ^ (-(j : ℤ)) * gapLengthReal A a) := by ring
        calc
          ∑ a ∈ dyadicGapClass A (i + j), ((touchSet a).card : ℝ) ≤
              ∑ a ∈ dyadicGapClass A (i + j),
                (2 * mainWindowLen n i / workingScale i) *
                  ((2 : ℝ) ^ (-(j : ℤ)) * gapLengthReal A a) := Finset.sum_le_sum h_term
          _ = (2 * mainWindowLen n i / workingScale i) *
                ((2 : ℝ) ^ (-(j : ℤ)) * dyadicGapMass A (i + j)) := by
            unfold dyadicGapMass
            simp_rw [← mul_assoc]
            rw [← Finset.mul_sum]
      calc
        (bad2.card : ℝ) ≤
            ∑ j ∈ Finset.range n,
              ∑ a ∈ dyadicGapClass A (i + j), ((touchSet a).card : ℝ) := hcard_le
        _ ≤ ∑ j ∈ Finset.range n,
              (2 * mainWindowLen n i / workingScale i) *
                ((2 : ℝ) ^ (-(j : ℤ)) * dyadicGapMass A (i + j)) :=
          Finset.sum_le_sum fun j _ ↦ hclass_bound j
        _ = (2 * mainWindowLen n i / workingScale i) * largeGapPressure A n i := by
          rw [← Finset.mul_sum]; rfl
        _ = 2 * windowConst * (stepParam n : ℝ) * largeGapPressure A n i := by
          unfold mainWindowLen
          field_simp
        _ ≤ 2 * windowConst * (stepParam n : ℝ) * (8 * (n : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hi_mem.2.1 (by unfold windowConst; positivity)
        _ = (16 * windowConst * ((stepParam n : ℝ) / (N : ℝ))) * (n : ℝ) := by ring
        _ ≤ (1 / 16) * (n : ℝ) := by gcongr
        _ = (n : ℝ) / 16 := by ring
    let bad3 := A.filter fun (x : ℤ) ↦ ¬ (shortGapEnergy A (workingScale i)
      (Set.Icc (x : ℝ) ((x : ℝ) + bufferedWindowLen n i)) ≤ energyEps * workingScale i)
    have hbad3_card : (bad3.card : ℝ) ≤ (n : ℝ) / 16 := by
      let shortGaps := (gapLefts A).filter fun a ↦ gapLengthReal A a < workingScale i
      have h_sum_energy_x :
          ∑ x ∈ A, shortGapEnergy A (workingScale i)
            (Set.Icc (x : ℝ) ((x : ℝ) + bufferedWindowLen n i)) ≤
            2 * mainWindowLen n i * globalShortGapEnergy A i := by
        have h_expand : ∀ x ∈ A,
            shortGapEnergy A (workingScale i)
              (Set.Icc (x : ℝ) ((x : ℝ) + bufferedWindowLen n i)) =
              ∑ a ∈ shortGaps,
                if x ∈ touchSet a then (gapLengthReal A a) ^ 2 / workingScale i else 0 := by
          intro x _
          rw [shortGapEnergy_def, ← Finset.sum_filter]
          congr 1
          ext a
          simp only [shortGaps, touchSet, Finset.mem_filter]
          tauto
        rw [Finset.sum_congr rfl h_expand, Finset.sum_comm]
        calc
          ∑ a ∈ shortGaps, ∑ x ∈ A,
              (if x ∈ touchSet a then (gapLengthReal A a) ^ 2 / workingScale i else 0) =
              ∑ a ∈ shortGaps, ((touchSet a).card : ℝ) *
                ((gapLengthReal A a) ^ 2 / workingScale i) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hsub_t : touchSet a ⊆ A := Finset.filter_subset _ _
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hsub_t, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ a ∈ shortGaps, (2 * mainWindowLen n i) *
                ((gapLengthReal A a) ^ 2 / workingScale i) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            exact mul_le_mul_of_nonneg_right (h_touch_card a (Finset.mem_filter.mp ha).1)
              (by positivity)
          _ = 2 * mainWindowLen n i * globalShortGapEnergy A i := by
            rw [← Finset.mul_sum]; rfl
      have h_eps_pos : 0 < energyEps * workingScale i := by
        rw [energyEps_def]; positivity
      have hmarkov : (bad3.card : ℝ) * (energyEps * workingScale i) ≤
          ∑ x ∈ A, shortGapEnergy A (workingScale i)
            (Set.Icc (x : ℝ) ((x : ℝ) + bufferedWindowLen n i)) := by
        calc
          (bad3.card : ℝ) * (energyEps * workingScale i) =
              ∑ _x ∈ bad3, (energyEps * workingScale i) := by simp
          _ ≤ ∑ x ∈ bad3, shortGapEnergy A (workingScale i)
                (Set.Icc (x : ℝ) ((x : ℝ) + bufferedWindowLen n i)) :=
            Finset.sum_le_sum fun x hx ↦ le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2)
          _ ≤ ∑ x ∈ A, shortGapEnergy A (workingScale i)
                (Set.Icc (x : ℝ) ((x : ℝ) + bufferedWindowLen n i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦
              shortGapEnergy_nonneg A (le_of_lt hDi_pos) _
      have h1 : (bad3.card : ℝ) * (energyEps * workingScale i) ≤
          2 * mainWindowLen n i * globalShortGapEnergy A i :=
        le_trans hmarkov h_sum_energy_x
      have h2 : (bad3.card : ℝ) ≤
          (2 * mainWindowLen n i * globalShortGapEnergy A i) / (energyEps * workingScale i) :=
        (le_div_iff₀ h_eps_pos).mpr h1
      calc
        (bad3.card : ℝ) ≤
            (2 * mainWindowLen n i * globalShortGapEnergy A i) / (energyEps * workingScale i) := h2
        _ = (2 * windowConst * (stepParam n : ℝ) / energyEps) * globalShortGapEnergy A i := by
          unfold mainWindowLen
          field_simp
        _ ≤ (2 * windowConst * (stepParam n : ℝ) / energyEps) * (8 * (n : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hi_mem.2.2
            (by unfold windowConst; rw [energyEps_def]; positivity)
        _ = ((16 * windowConst / energyEps) * ((stepParam n : ℝ) / (N : ℝ))) * (n : ℝ) := by ring
        _ ≤ (1 / 16) * (n : ℝ) := by gcongr
        _ = (n : ℝ) / 16 := by ring
    let adm := A.filter fun (x : ℤ) ↦ IsAdmissibleAtScale A hA n i x
    have hcover_A : A ⊆ adm ∪ (bad1 ∪ (bad2 ∪ bad3)) := by
      intro x hxA
      simp only [Finset.mem_union]
      by_cases h1 : (x : ℝ) + bufferedWindowLen n i ≤ (A.max' hA : ℝ)
      · by_cases h2 : ∀ a ∈ gapLefts A,
            (gapInterval A a ∩ Set.Icc (x : ℝ) ((x : ℝ) + bufferedWindowLen n i)).Nonempty →
            gapLengthReal A a < workingScale i
        · by_cases h3 : shortGapEnergy A (workingScale i)
              (Set.Icc (x : ℝ) ((x : ℝ) + bufferedWindowLen n i)) ≤ energyEps * workingScale i
          · exact Or.inl (Finset.mem_filter.mpr ⟨hxA, hxA, h1, h2, h3⟩)
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hxA, h3⟩)))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hxA, h2⟩)))
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hxA, h1⟩))
    have hcard_A : A.card ≤ adm.card + bad1.card + bad2.card + bad3.card := by
      calc
        A.card ≤ (adm ∪ (bad1 ∪ (bad2 ∪ bad3))).card := Finset.card_le_card hcover_A
        _ ≤ adm.card + (bad1 ∪ (bad2 ∪ bad3)).card := Finset.card_union_le _ _
        _ ≤ adm.card + (bad1.card + (bad2 ∪ bad3).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ adm.card + (bad1.card + (bad2.card + bad3.card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
        _ = adm.card + bad1.card + bad2.card + bad3.card := by ring
    have hcard_Ar : (A.card : ℝ) ≤ (adm.card : ℝ) + (bad1.card : ℝ) +
        (bad2.card : ℝ) + (bad3.card : ℝ) := by exact_mod_cast hcard_A
    linarith [hdense.2]
  have hA_card_le : (A.card : ℝ) ≤ (n : ℝ) := by
    have : A.card ≤ (IccOne n).card := Finset.card_le_card hdense.1
    rw [card_iccOne] at this
    exact_mod_cast this
  by_contra hno_star
  push Not at hno_star
  have h_sum_lt :
      ∑ x ∈ A, ((goodScales.filter fun i ↦ IsAdmissibleAtScale A hA n i x).card : ℝ) <
        (n : ℝ) * (N : ℝ) / 8 := by
    have h_each_lt : ∀ x ∈ A,
        ((goodScales.filter fun i ↦ IsAdmissibleAtScale A hA n i x).card : ℝ) < (N : ℝ) / 8 := by
      intro x hxA
      by_contra hge
      push Not at hge
      have hlt_log := hno_star x hxA (goodScales.filter fun i ↦ IsAdmissibleAtScale A hA n i x)
        (fun i hi ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
        (fun i hi ↦ (Finset.mem_filter.mp hi).2) hge
      linarith
    calc
      ∑ x ∈ A, ((goodScales.filter fun i ↦ IsAdmissibleAtScale A hA n i x).card : ℝ) <
          ∑ _x ∈ A, ((N : ℝ) / 8) := Finset.sum_lt_sum_of_nonempty hA h_each_lt
      _ = (A.card : ℝ) * ((N : ℝ) / 8) := by simp
      _ ≤ (n : ℝ) * ((N : ℝ) / 8) := mul_le_mul_of_nonneg_right hA_card_le (by positivity)
      _ = (n : ℝ) * (N : ℝ) / 8 := by ring
  have h_sum_ge :
      (n : ℝ) * (N : ℝ) / 8 ≤
        ∑ x ∈ A, ((goodScales.filter fun i ↦ IsAdmissibleAtScale A hA n i x).card : ℝ) := by
    have h_double :
        ∑ x ∈ A, ((goodScales.filter fun i ↦ IsAdmissibleAtScale A hA n i x).card : ℝ) =
          ∑ i ∈ goodScales, ((A.filter fun (x : ℤ) ↦ IsAdmissibleAtScale A hA n i x).card : ℝ) := by
      have h_lhs : ∀ x ∈ A,
          ((goodScales.filter fun i ↦ IsAdmissibleAtScale A hA n i x).card : ℝ) =
            ∑ i ∈ goodScales, if IsAdmissibleAtScale A hA n i x then (1 : ℝ) else 0 := by
        intro x _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h_rhs : ∀ i ∈ goodScales,
          ((A.filter fun (x : ℤ) ↦ IsAdmissibleAtScale A hA n i x).card : ℝ) =
            ∑ x ∈ A, if IsAdmissibleAtScale A hA n i x then (1 : ℝ) else 0 := by
        intro i _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl h_lhs, Finset.sum_congr rfl h_rhs, Finset.sum_comm]
    rw [h_double]
    calc
      (n : ℝ) * (N : ℝ) / 8 = ((N : ℝ) / 2) * ((n : ℝ) / 4) := by ring
      _ ≤ (goodScales.card : ℝ) * ((n : ℝ) / 4) := by gcongr
      _ = ∑ _i ∈ goodScales, ((n : ℝ) / 4) := by simp
      _ ≤ ∑ i ∈ goodScales, ((A.filter fun (x : ℤ) ↦ IsAdmissibleAtScale A hA n i x).card : ℝ) :=
        Finset.sum_le_sum h_adm_at_good
  linarith

end Papers.arxiv_2608_21675
