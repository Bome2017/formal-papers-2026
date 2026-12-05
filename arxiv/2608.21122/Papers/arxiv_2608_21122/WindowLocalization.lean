module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_21122.Algorithm
public import Papers.arxiv_2608_21122.ContinuumKernel
public import Papers.arxiv_2608_21122.ContinuumPopulation
public import Papers.arxiv_2608_21122.Contrast
public import Papers.arxiv_2608_21122.DiscreteGram
public import Papers.arxiv_2608_21122.DiscreteSignal
public import Papers.arxiv_2608_21122.DiscreteToolkit

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Window Tracking, No-Detection, and Localization for LABS

This module formalizes the sample-window tracking and localization machinery of Supplement
Section S3.3 of Fryzlewicz (2026): window tracking at scale $C_\star \bar r_n$, separation of
interior and exterior kinks on tracking windows, no-detection on windows without visible kinks,
and detection and $\bar r_n$-localization of the empirical contrast maximizer.

## Main declarations

- `rBar`, `triangularKink`, `TracksWindow`, `subsetDiscreteProfile`, `exteriorSignalStrength`:
  rate $\bar r_n = \sqrt{n \log n}$, triangular-array kink locations $\lfloor n q_j \rfloor$,
  tracking windows, subset discrete contrast profiles $D_U(b)$, and exterior signal strength
  $\varrho = \sum_{j \notin U} \ell_j(s, e)$.
- `tracking_separates_kinks`: Lemma S3.3 (`\ref{lem:track}`), separating interior and exterior
  kinks and controlling exterior signal strength on tracking windows.
- `no_detection_of_small_edgeDist`, `no_detection_of_affine`: Lemma S3.4 (`\ref{lem:nodet}`),
  establishing sub-threshold contrasts and empty LABS returns when all kinks lie near the window
  boundary (or for affine signals $N = 0$).
- `locConst`, `detection_and_localization`: Lemma S3.5 (`\ref{lem:loc}`), establishing detection
  and $O(\bar r_n)$ localization on the uniform noise event $E_n$.

## Source correspondence

Formalizes Supplement Section S3.3 (`\ref{sup:track_sec}`, Definition `\ref{def:track}`, and
Lemmas `\ref{lem:track}`, `\ref{lem:nodet}`, and `\ref{lem:loc}`) of Piotr Fryzlewicz,
*"LABS: Extending the scope of binary segmentation via a look-ahead device"*,
`arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_21122

section BasicDefinitions

/-- The localization rate $\bar r_n = \sqrt{n \log n}$. -/
def rBar (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) * Real.log (n : ℝ))

/-- Definitional unfolding lemma for `rBar`. -/
theorem rBar_def (n : ℕ) : rBar n = Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
  rfl

/-- Non-negativity of `rBar n`. -/
theorem rBar_nonneg (n : ℕ) : 0 ≤ rBar n :=
  Real.sqrt_nonneg _

/-- Strict positivity of `rBar n` for $n \ge 2$. -/
theorem rBar_pos {n : ℕ} (hn : 2 ≤ n) : 0 < rBar n := by
  rw [rBar_def]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  exact Real.sqrt_pos.mpr (mul_pos (by linarith) (Real.log_pos hn1))

/-- Comparison $\sqrt{n} \le \bar r_n$ for $n \ge 3$. -/
theorem sqrt_le_rBar {n : ℕ} (hn : 3 ≤ n) : Real.sqrt (n : ℝ) ≤ rBar n := by
  rw [rBar_def]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma two_le_rBar {n : ℕ} (hn : 4 ≤ n) : (2 : ℝ) ≤ rBar n := by
  have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsq : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    exact Real.sqrt_le_sqrt h4
  exact h2.trans (sqrt_le_rBar (by omega))

/-- Triangular-array kink location $\tau_j = \lfloor n q_j \rfloor$. -/
def triangularKink {N : ℕ} (q : Fin N → ℝ) (n : ℕ) (j : Fin N) : ℕ :=
  Nat.floor (q j * (n : ℝ))

/-- Definitional unfolding lemma for `triangularKink`. -/
theorem triangularKink_def {N : ℕ} (q : Fin N → ℝ) (n : ℕ) (j : Fin N) :
    triangularKink q n j = Nat.floor (q j * (n : ℝ)) :=
  rfl

/-- Window tracking predicate (Definition S3.1): $(s, e]$ tracks $(\alpha, \beta)$ at scale
$C_\star$ if $|s - n\alpha| \le C_\star \bar r_n$, $|e - n\beta| \le C_\star \bar r_n$,
and exact boundary matching holds when $\alpha = 0$ or $\beta = 1$. -/
def TracksWindow (n : ℕ) (Cstar α β : ℝ) (s e : ℕ) : Prop :=
  |(s : ℝ) - (n : ℝ) * α| ≤ Cstar * rBar n ∧
    |(e : ℝ) - (n : ℝ) * β| ≤ Cstar * rBar n ∧
    (α = 0 → s = 0) ∧ (β = 1 → e = n)

/-- Definitional unfolding lemma for `TracksWindow`. -/
theorem TracksWindow_def (n : ℕ) (Cstar α β : ℝ) (s e : ℕ) :
    TracksWindow n Cstar α β s e ↔
      |(s : ℝ) - (n : ℝ) * α| ≤ Cstar * rBar n ∧
        |(e : ℝ) - (n : ℝ) * β| ≤ Cstar * rBar n ∧
        (α = 0 → s = 0) ∧ (β = 1 → e = n) :=
  Iff.rfl

/-- Monotonicity of `TracksWindow` in the tracking scale $C_\star$. -/
theorem TracksWindow.mono {n : ℕ} {C₁ C₂ α β : ℝ} {s e : ℕ}
    (h : TracksWindow n C₁ α β s e) (hC : C₁ ≤ C₂) :
    TracksWindow n C₂ α β s e := by
  have hmul : C₁ * rBar n ≤ C₂ * rBar n :=
    mul_le_mul_of_nonneg_right hC (rBar_nonneg n)
  exact ⟨h.1.trans hmul, h.2.1.trans hmul, h.2.2.1, h.2.2.2⟩

/-- The full sample window $(0, n]$ tracks the root population window $(0, 1)$ at scale $0$. -/
theorem TracksWindow_root (n : ℕ) : TracksWindow n 0 0 1 0 n := by
  rw [TracksWindow_def]
  simp

/-- Subset discrete contrast profile
$D_U(b) = \sum_{j \in U} \Delta_j \langle \psi_{\tau_j}, \hat\psi_b \rangle$ on $(s, e]$. -/
def subsetDiscreteProfile {N : ℕ} (τ : Fin N → ℕ) (Δ : Fin N → ℝ)
    (U : Finset (Fin N)) (s e b : ℕ) : ℝ :=
  ∑ j ∈ U, Δ j * (∑ t ∈ windowSet s e, hinge (τ j) t * (-contrastVec s e b t))

/-- Definitional unfolding lemma for `subsetDiscreteProfile`. -/
theorem subsetDiscreteProfile_def {N : ℕ} (τ : Fin N → ℕ) (Δ : Fin N → ℝ)
    (U : Finset (Fin N)) (s e b : ℕ) :
    subsetDiscreteProfile τ Δ U s e b =
      ∑ j ∈ U, Δ j * (∑ t ∈ windowSet s e, hinge (τ j) t * (-contrastVec s e b t)) :=
  rfl

/-- Total signal strength $\varrho = \sum_{j \notin U} \ell_j(s, e)$ of exterior kinks
$j \notin U$ on window $(s, e]$. -/
def exteriorSignalStrength {N : ℕ} (d : Fin N → ℝ) (U : Finset (Fin N))
    (n s e : ℕ) (τ : Fin N → ℕ) : ℝ :=
  ∑ j ∈ Finset.univ \ U, signalStrength (d j) n s e (τ j)

/-- Definitional unfolding lemma for `exteriorSignalStrength`. -/
theorem exteriorSignalStrength_def {N : ℕ} (d : Fin N → ℝ) (U : Finset (Fin N))
    (n s e : ℕ) (τ : Fin N → ℕ) :
    exteriorSignalStrength d U n s e τ =
      ∑ j ∈ Finset.univ \ U, signalStrength (d j) n s e (τ j) :=
  rfl

/-- Non-negativity of `exteriorSignalStrength`. -/
theorem exteriorSignalStrength_nonneg {N : ℕ} (d : Fin N → ℝ) (U : Finset (Fin N))
    (n s e : ℕ) (τ : Fin N → ℕ) :
    0 ≤ exteriorSignalStrength d U n s e τ :=
  Finset.sum_nonneg fun j _ ↦ signalStrength_nonneg (d j) n s e (τ j)

end BasicDefinitions

section AsymptoticHelpers

private lemma rBar_le_two_rpow {n : ℕ} (hn : 1 ≤ n) :
    rBar n ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
  rw [rBar_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
  have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos] at h1
    linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog hn_pos.le
  have h2 : (2 * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  have h3 : (n : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
    have hpow : (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
      calc (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + 1 / 4) := (Real.rpow_add hn_pos 1 (1 / 4)).symm
        _ = (n : ℝ) ^ (5 / 4 : ℝ) := by norm_num
    have hle : (n : ℝ) ^ (5 / 4 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    linarith
  linarith

private lemma exists_nat_rBar_le_mul (A B c : ℝ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 ≤ n ∧ A * rBar n + B ≤ c * (n : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 * max A 0 + max B 0) / c + 1)
  refine ⟨max 4 (M ^ 4), fun n hn ↦ ⟨(le_max_left _ _).trans hn, ?_⟩⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnM : (M : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast (le_max_right 4 (M ^ 4)).trans hn
  have hq : (M : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hn_pos.le]
    norm_num
    exact hnM
  have hc_bound : 2 * max A 0 + max B 0 ≤ c * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (2 * max A 0 + max B 0) / c ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have h2 := (div_le_iff₀ hc).mp h1
    linarith
  have hr := rBar_le_two_rpow (by omega : 1 ≤ n)
  have hA : A * rBar n ≤ max A 0 * (2 * (n : ℝ) ^ (3 / 4 : ℝ)) := by
    calc A * rBar n ≤ max A 0 * rBar n :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (rBar_nonneg n)
      _ ≤ max A 0 * (2 * (n : ℝ) ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hr (le_max_right _ _)
  have hB : B ≤ max B 0 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    calc B ≤ max B 0 := le_max_left _ _
      _ = max B 0 * 1 := (mul_one _).symm
      _ ≤ max B 0 * (n : ℝ) ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  have hmul : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  calc A * rBar n + B
      ≤ (2 * max A 0 + max B 0) * (n : ℝ) ^ (3 / 4 : ℝ) := by linarith
    _ ≤ (c * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hc_bound (by positivity)
    _ = c * (n : ℝ) := by rw [mul_assoc, hmul]

private lemma exists_nat_small_regime_lt (C ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      C * (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) < ε := by
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ C * (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ))
      Filter.atTop (nhds 0) := by
    have hbase := tendsto_signalStrength_small_regime_bound 1 1
    have hconst : signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by
      rw [Real.one_rpow, mul_one, mul_one]
      exact signalStrengthUpperConst_pos.ne'
    have hscaled := hbase.const_mul (C / (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ)))
    rw [mul_zero] at hscaled
    refine hscaled.congr fun n ↦ ?_
    have hmul :
        (C / (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ))) *
          (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ) *
            (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) =
        ((C / (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ))) *
          (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ))) *
          (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) := by ring
    rw [hmul, div_mul_cancel₀ _ hconst]
  have hev := htend.eventually (gt_mem_nhds hε)
  exact Filter.eventually_atTop.mp hev

private lemma exists_nat_log_div_sqrt_lt (C ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C * Real.sqrt (Real.log (n : ℝ)) < ε * Real.sqrt (n : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_rBar_le_mul (max C 0) 0 (ε / 2) (by positivity)
  refine ⟨max n₀ 4, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hbound := (hn₀ n ((le_max_left _ _).trans hn)).2
  rw [add_zero, rBar_def, Real.sqrt_mul hn_pos.le] at hbound
  have hC : C * Real.sqrt (Real.log (n : ℝ)) ≤ max C 0 * Real.sqrt (Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hmul : max C 0 * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (n : ℝ) ≤
      (ε / 2) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [Real.mul_self_sqrt hn_pos.le]
    linarith
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlt : max C 0 * Real.sqrt (Real.log (n : ℝ)) ≤ (ε / 2) * Real.sqrt (n : ℝ) := by
    nlinarith
  linarith [mul_pos (half_pos hε) hsn]

end AsymptoticHelpers

section TrackingSeparation

/-- Lemma S3.3 (`lem:track`): On a window $(s, e]$ tracking $(\alpha, \beta)$ at scale
$C_\star \bar r_n$, every interior kink $j \in V(\alpha, \beta)$ lies strictly in $B_{s,e}$
at edge distance at least $\frac{1}{2}\kappa n$ with signal strength at least
$c_\ell \underline d (\kappa/2)^{3/2} n^{1/2}$, every exterior kink $j \notin V(\alpha, \beta)$
has edge distance at most $C_\star \bar r_n + 2$, and the total exterior signal strength satisfies
$\varrho \le N C_\ell \bar d (C_\star + 1)^{3/2} n^{-1/4} (\log n)^{3/4}$. -/
theorem tracking_separates_kinks {N : ℕ} (q d : Fin N → ℝ)
    {α β κ dUnder dBar Cstar : ℝ} (hαβ : α < β) (hκ : 0 < κ)
    (hdU : ∀ j, dUnder ≤ |d j|) (hdB : ∀ j, |d j| ≤ dBar)
    (hC : 0 ≤ Cstar) (hα0 : 0 ≤ α) (_hβ1 : β ≤ 1)
    (hInt : ∀ j ∈ popLiveKinks q α β, α + κ ≤ q j ∧ q j ≤ β - κ)
    (hExt : ∀ j ∉ popLiveKinks q α β,
      q j = α ∨ q j = β ∨ q j + κ ≤ α ∨ β + κ ≤ q j) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s e : ℕ, TracksWindow n Cstar α β s e →
      s < e ∧ 4 ≤ e - s ∧
      (∀ j ∈ popLiveKinks q α β,
        triangularKink q n j ∈ plCandidateSet s e ∧
        (1 / 2) * κ * (n : ℝ) ≤ (edgeDist s e (triangularKink q n j) : ℝ) ∧
        signalStrengthLowerConst * dUnder * (κ / 2) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤
          signalStrength (d j) n s e (triangularKink q n j)) ∧
      (∀ j ∉ popLiveKinks q α β,
        (edgeDist s e (triangularKink q n j) : ℝ) ≤ Cstar * rBar n + 2) ∧
      exteriorSignalStrength d (popLiveKinks q α β) n s e (triangularKink q n) ≤
        (N : ℝ) * signalStrengthUpperConst * dBar * (Cstar + 1) ^ (3 / 2 : ℝ) *
          (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) := by
  have hgap : 0 < min (κ / 2) ((β - α) / 2) := lt_min (by positivity) (by linarith)
  obtain ⟨n₀, hn₀⟩ := exists_nat_rBar_le_mul (2 * Cstar) 4 (min (κ / 2) ((β - α) / 2)) hgap
  refine ⟨max n₀ 4, fun n hn s e htr ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hstep := (hn₀ n ((le_max_left _ _).trans hn)).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrBar_nn : 0 ≤ rBar n := rBar_nonneg n
  have hrBar_ge2 : (2 : ℝ) ≤ rBar n := two_le_rBar hn4
  have hκ_step : 2 * Cstar * rBar n + 4 ≤ (κ / 2) * (n : ℝ) :=
    hstep.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le)
  have hαβ_step : 2 * Cstar * rBar n + 4 ≤ ((β - α) / 2) * (n : ℝ) :=
    hstep.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le)
  have hs_abs := abs_le.mp htr.1
  have he_abs := abs_le.mp htr.2.1
  have h4_le : 4 ≤ e - s := by
    have hdiff : (4 : ℝ) ≤ (e : ℝ) - (s : ℝ) := by nlinarith
    have hse_le : s ≤ e := by exact_mod_cast (by linarith : (s : ℝ) ≤ (e : ℝ))
    have hcast : ((e - s : ℕ) : ℝ) = (e : ℝ) - (s : ℝ) := Nat.cast_sub hse_le
    exact_mod_cast (by linarith : (4 : ℝ) ≤ ((e - s : ℕ) : ℝ))
  have hse : s < e := by omega
  have hInt_out : ∀ j ∈ popLiveKinks q α β,
      triangularKink q n j ∈ plCandidateSet s e ∧
      (1 / 2) * κ * (n : ℝ) ≤ (edgeDist s e (triangularKink q n j) : ℝ) ∧
      signalStrengthLowerConst * dUnder * (κ / 2) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤
        signalStrength (d j) n s e (triangularKink q n j) := by
    intro j hj
    obtain ⟨hj_lo, hj_hi⟩ := hInt j hj
    have hqj_nn : 0 ≤ q j * (n : ℝ) := mul_nonneg (by linarith) hn_pos.le
    set τ : ℕ := triangularKink q n j
    have hτ_le : (τ : ℝ) ≤ q j * (n : ℝ) := Nat.floor_le hqj_nn
    have hτ_gt : q j * (n : ℝ) - 1 < (τ : ℝ) := Nat.sub_one_lt_floor (q j * (n : ℝ))
    have hleft_real : (1 / 2) * κ * (n : ℝ) ≤ (τ : ℝ) - (s : ℝ) := by nlinarith
    have hright_real : (1 / 2) * κ * (n : ℝ) ≤ (e : ℝ) - (τ : ℝ) := by nlinarith
    have hκn_ge4 : (4 : ℝ) ≤ (1 / 2) * κ * (n : ℝ) := by nlinarith [mul_nonneg hC hrBar_nn]
    have hs2 : s + 2 ≤ τ := by
      have hcast : ((s + 2 : ℕ) : ℝ) ≤ (τ : ℝ) := by push_cast; linarith
      exact_mod_cast hcast
    have hτ1 : τ + 1 ≤ e := by
      have hcast : ((τ + 1 : ℕ) : ℝ) ≤ (e : ℝ) := by push_cast; linarith
      exact_mod_cast hcast
    have hmem : τ ∈ plCandidateSet s e := mem_plCandidateSet.mpr ⟨hs2, hτ1⟩
    have hedge : (1 / 2) * κ * (n : ℝ) ≤ (edgeDist s e τ : ℝ) := by
      rw [edgeDist_of_mem hmem, Nat.cast_min]
      refine le_min ?_ ?_
      · rw [Nat.cast_sub (by omega)]; exact hleft_real
      · rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hsig :
        signalStrengthLowerConst * dUnder * (κ / 2) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤
          signalStrength (d j) n s e τ :=
      signalStrength_large_regime (hdU j) (by positivity) (by omega) (by linarith)
    exact ⟨hmem, hedge, hsig⟩
  have hExt_out : ∀ j ∉ popLiveKinks q α β,
      (edgeDist s e (triangularKink q n j) : ℝ) ≤ Cstar * rBar n + 2 := by
    intro j hj
    set τ : ℕ := triangularKink q n j
    by_cases hmem : τ ∈ plCandidateSet s e
    · have hmem' := mem_plCandidateSet.mp hmem
      have hτ_pos : 0 < τ := by omega
      have hqj_nn : 0 ≤ q j * (n : ℝ) := by
        by_contra hneg
        push Not at hneg
        have hfl : Nat.floor (q j * (n : ℝ)) = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have : τ = 0 := hfl
        omega
      have hτ_le : (τ : ℝ) ≤ q j * (n : ℝ) := Nat.floor_le hqj_nn
      have hτ_gt : q j * (n : ℝ) - 1 < (τ : ℝ) := Nat.sub_one_lt_floor (q j * (n : ℝ))
      rw [edgeDist_of_mem hmem, Nat.cast_min]
      rcases hExt j hj with hqα | hqβ | hq_lo | hq_hi
      · refine (min_le_left _ _).trans ?_
        rw [Nat.cast_sub (by omega)]
        rw [hqα] at hτ_le
        nlinarith
      · refine (min_le_right _ _).trans ?_
        rw [Nat.cast_sub (by omega)]
        push_cast
        rw [hqβ] at hτ_gt
        nlinarith
      · exfalso
        have hts : (τ : ℝ) < (s : ℝ) := by nlinarith
        have hst : (s : ℝ) < (τ : ℝ) := by exact_mod_cast (by omega : s < τ)
        linarith
      · exfalso
        have het : (e : ℝ) < (τ : ℝ) := by nlinarith
        have hte : (τ : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : τ < e)
        linarith
    · rw [edgeDist_eq_zero_of_notMem hmem, Nat.cast_zero]
      nlinarith [mul_nonneg hC hrBar_nn]
  have hext_sig :
      exteriorSignalStrength d (popLiveKinks q α β) n s e (triangularKink q n) ≤
        (N : ℝ) * signalStrengthUpperConst * dBar * (Cstar + 1) ^ (3 / 2 : ℝ) *
          (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) := by
    rw [exteriorSignalStrength_def]
    set B : ℝ := signalStrengthUpperConst * dBar * (Cstar + 1) ^ (3 / 2 : ℝ) *
      (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)
    by_cases hN0 : N = 0
    · subst hN0
      simp
    · have hposN : 0 < N := Nat.pos_of_ne_zero hN0
      have hdBar_nn : 0 ≤ dBar := (abs_nonneg _).trans (hdB ⟨0, hposN⟩)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hB_nn : 0 ≤ B := by
        dsimp [B]
        have hC1 : 0 ≤ Cstar + 1 := by linarith
        have h1 : 0 ≤ signalStrengthUpperConst := signalStrengthUpperConst_pos.le
        have h2 : 0 ≤ (Cstar + 1) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hC1 _
        have h3 : 0 ≤ (n : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hn_pos.le _
        have h4 : 0 ≤ (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hlog_nn _
        positivity
      have hterm : ∀ j ∈ Finset.univ \ popLiveKinks q α β,
          signalStrength (d j) n s e (triangularKink q n j) ≤ B := by
        intro j hj
        have hj_not : j ∉ popLiveKinks q α β := (Finset.mem_sdiff.mp hj).2
        have hx : (edgeDist s e (triangularKink q n j) : ℝ) ≤ (Cstar + 1) * rBar n := by
          linarith [hExt_out j hj_not]
        rw [rBar_def] at hx
        exact signalStrength_small_regime (hdB j) (by linarith) (by omega) hx
      have hcard : ((Finset.univ \ popLiveKinks q α β).card : ℝ) ≤ (N : ℝ) := by
        have hsub :
            (Finset.univ \ popLiveKinks q α β).card ≤ (Finset.univ : Finset (Fin N)).card :=
          Finset.card_le_card Finset.sdiff_subset
        simpa using (Nat.cast_le (α := ℝ)).mpr hsub
      calc ∑ j ∈ Finset.univ \ popLiveKinks q α β,
            signalStrength (d j) n s e (triangularKink q n j)
          ≤ ∑ _j ∈ Finset.univ \ popLiveKinks q α β, B := Finset.sum_le_sum hterm
        _ = ((Finset.univ \ popLiveKinks q α β).card : ℝ) * B := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * B := mul_le_mul_of_nonneg_right hcard hB_nn
        _ = (N : ℝ) * signalStrengthUpperConst * dBar * (Cstar + 1) ^ (3 / 2 : ℝ) *
              (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) := by dsimp [B]; ring
  exact ⟨hse, h4_le, hInt_out, hExt_out, hext_sig⟩

end TrackingSeparation

section NoDetection

private lemma noiseGoodEvent_single {Ω : Type*} {n s e b : ℕ} {σ : NNReal} {ε : ℕ → Ω → ℝ}
    {ω : Ω} (hω : ω ∈ noiseGoodEvent n σ ε) (he : e ≤ n) (hb : b ∈ plCandidateSet s e) :
    |∑ t ∈ windowSet s e, contrastVec s e b t * ε t ω| ≤
      (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) := by
  have hb' := mem_plCandidateSet.mp hb
  rw [noiseGoodEvent_def] at hω
  have h1 := hω.1
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h1
  exact h1 s (Finset.mem_range.mpr (by omega)) e (Finset.mem_Icc.mpr ⟨by omega, he⟩) b hb

private lemma noiseGoodEvent_diff {Ω : Type*} {n s e b b' : ℕ} {σ : NNReal} {ε : ℕ → Ω → ℝ}
    {ω : Ω} (hω : ω ∈ noiseGoodEvent n σ ε) (he : e ≤ n)
    (hb : b ∈ plCandidateSet s e) (hb' : b' ∈ plCandidateSet s e) (hne : b' ≠ b) :
    |∑ t ∈ windowSet s e, (contrastVec s e b t - contrastVec s e b' t) * ε t ω| ≤
      (σ : ℝ) * Real.sqrt (10 * Real.log (n : ℝ)) *
        Real.sqrt (∑ t ∈ windowSet s e, (contrastVec s e b t - contrastVec s e b' t) ^ 2) := by
  have hbm := mem_plCandidateSet.mp hb
  rw [noiseGoodEvent_def] at hω
  have h2 := hω.2
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h2
  have hdiv := h2 s (Finset.mem_range.mpr (by omega)) e (Finset.mem_Icc.mpr ⟨by omega, he⟩) b hb
    b' (Finset.mem_erase.mpr ⟨hne, hb'⟩)
  set D : ℝ := Real.sqrt (∑ t ∈ windowSet s e, (contrastVec s e b t - contrastVec s e b' t) ^ 2)
  have hD_pos : 0 < D := by
    apply Real.sqrt_pos.mpr
    have h1 := sum_sq_contrastVec_eq_one hb
    have h2' := sum_sq_contrastVec_eq_one hb'
    have hsep := (discrete_two_sided_separation hb hb').1
    set x : ℕ := edgeDist s e b
    set ρ : ℝ := ∑ t ∈ windowSet s e, contrastVec s e b t * contrastVec s e b' t
    have hx2 : 2 ≤ x := two_le_edgeDist_of_mem hb
    have hdiff_pos : 0 < ((b' : ℝ) - (b : ℝ)) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne))
    have hmin_pos : 0 < min (((b' : ℝ) - (b : ℝ)) ^ 2 / (x : ℝ) ^ 2) 1 :=
      lt_min (div_pos hdiff_pos (sq_pos_of_pos (by exact_mod_cast (by omega : 0 < x)))) zero_lt_one
    have hρ_lt : ρ < 1 := by linarith [mul_pos sepLowerConst_pos hmin_pos]
    have hexpand :
        (∑ t ∈ windowSet s e, (contrastVec s e b t - contrastVec s e b' t) ^ 2) =
          2 - 2 * ρ := by
      have hterm : ∀ t ∈ windowSet s e,
          (contrastVec s e b t - contrastVec s e b' t) ^ 2 =
            contrastVec s e b t ^ 2 + contrastVec s e b' t ^ 2 -
              2 * (contrastVec s e b t * contrastVec s e b' t) := fun t _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, h1, h2']
      ring
    linarith
  exact (div_le_iff₀ hD_pos).mp hdiv

private lemma linContrast_add_le (f g : ℕ → ℝ) (s e b : ℕ) :
    linContrast (fun t ↦ f t + g t) s e b ≤ linContrast f s e b + linContrast g s e b := by
  rw [linContrast_def, linContrast_def, linContrast_def]
  have hsum :
      (∑ t ∈ windowSet s e, (f t + g t) * contrastVec s e b t) =
        (∑ t ∈ windowSet s e, f t * contrastVec s e b t) +
          (∑ t ∈ windowSet s e, g t * contrastVec s e b t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsum]
  exact abs_add_le _ _

/-- Lemma S3.4 (`lem:nodet`): On the uniform noise event $E_n$, if every kink lies within edge
distance $C_\star \bar r_n + 2$ of the boundary of $(s, e]$ and
$\lambda \ge (1 + \eta)\sigma\sqrt{8 \log n}$, then every candidate contrast on $(s, e]$ is
strictly below $\lambda$ and `labs` returns $\emptyset$. -/
theorem no_detection_of_small_edgeDist {N : ℕ} (d : Fin N → ℝ)
    {dBar Cstar η : ℝ} {σ : NNReal}
    (hdB : ∀ j, |d j| ≤ dBar) (hC : 0 ≤ Cstar) (hη : 0 < η) (hσ : 0 < (σ : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
      {τ : Fin N → ℕ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
      ω ∈ noiseGoodEvent n σ ε →
      IsContinuousPiecewiseLinear f n N τ θ₁ θ₂ →
      (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
      ∀ s e : ℕ, e ≤ n →
      (∀ j, (edgeDist s e (τ j) : ℝ) ≤ Cstar * rBar n + 2) →
      ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
      (∀ b ∈ plCandidateSet s e, linContrast (fun t ↦ f t + ε t ω) s e b < lam) ∧
        labs plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) s e lam = ∅ := by
  set K : ℝ := (N : ℝ) * signalStrengthUpperConst * max dBar 0 * (Cstar + 1) ^ (3 / 2 : ℝ)
  have hmargin_pos : 0 < η * (σ : ℝ) * Real.sqrt 8 := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_small_regime_lt K (η * (σ : ℝ) * Real.sqrt 8) hmargin_pos
  refine ⟨max n₀ 4, fun n hn Ω ε ω f τ θ₁ θ₂ hω hf hd s e he hEdge lam hlam ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hsmall := hn₀ n ((le_max_left _ _).trans hn)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hsqrt8 : Real.sqrt 8 ≤ Real.sqrt (8 * Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hlt_all : ∀ b ∈ plCandidateSet s e, linContrast (fun t ↦ f t + ε t ω) s e b < lam := by
    intro b hb
    have htri := linContrast_add_le f (fun t ↦ ε t ω) s e b
    have hsig : linContrast f s e b ≤
        K * (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) := by
      have h1 := linContrast_le_sum_signalStrength_of_div (s := s) hf hd he b
      have hterm : ∀ j : Fin N,
          signalStrength (d j) n s e (τ j) ≤
            signalStrengthUpperConst * max dBar 0 * (Cstar + 1) ^ (3 / 2 : ℝ) *
              (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) := by
        intro j
        have hx : (edgeDist s e (τ j) : ℝ) ≤ (Cstar + 1) * rBar n := by
          linarith [hEdge j, two_le_rBar hn4]
        rw [rBar_def] at hx
        exact signalStrength_small_regime ((hdB j).trans (le_max_left _ _)) (by linarith)
          (by omega) hx
      calc linContrast f s e b
          ≤ ∑ j : Fin N, signalStrength (d j) n s e (τ j) := h1
        _ ≤ ∑ _j : Fin N, signalStrengthUpperConst * max dBar 0 * (Cstar + 1) ^ (3 / 2 : ℝ) *
              (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = K * (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [K]
            ring
    have hnoise : linContrast (fun t ↦ ε t ω) s e b ≤
        (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) := by
      rw [linContrast_def]
      have hcomm :
          (∑ t ∈ windowSet s e, ε t ω * contrastVec s e b t) =
            ∑ t ∈ windowSet s e, contrastVec s e b t * ε t ω :=
        Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
      rw [hcomm]
      exact noiseGoodEvent_single hω he hb
    have hη_bound : η * (σ : ℝ) * Real.sqrt 8 ≤
        η * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt8 (by positivity)
    linarith
  refine ⟨hlt_all, ?_⟩
  by_cases hne : (plCandidateSet s e).Nonempty
  · refine labs_le_max_contrast_le plCandidateSet _ ?_ s e lam hne ?_
    · intro u v b hb
      exact Finset.mem_Ioo.mp (plCandidateSet_subset_Ioo u v hb)
    · exact (hlt_all _ (leftmostArgmax_mem _ hne _)).le
  · exact labs_of_not_nonempty plCandidateSet _ s e lam hne

/-- Affine ($N = 0$) specialization of Lemma S3.4 (`lem:nodet`): for any affine signal
$f(t) = a_0 + a_1 t$, on the uniform noise event $E_n$ with
$\lambda \ge (1 + \eta)\sigma\sqrt{8\log n}$, every candidate contrast on $(s, e]$ is strictly
below $\lambda$ and `labs` returns $\emptyset$. -/
theorem no_detection_of_affine {η : ℝ} {σ : NNReal} (hη : 0 < η) (hσ : 0 < (σ : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
      {θ₁ θ₂ : Fin 1 → ℝ},
      ω ∈ noiseGoodEvent n σ ε →
      IsContinuousPiecewiseLinear f n 0 Fin.elim0 θ₁ θ₂ →
      ∀ s e : ℕ, e ≤ n →
      ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
      (∀ b ∈ plCandidateSet s e, linContrast (fun t ↦ f t + ε t ω) s e b < lam) ∧
        labs plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) s e lam = ∅ := by
  obtain ⟨n₀, hn₀⟩ := no_detection_of_small_edgeDist (N := 0) Fin.elim0
    (dBar := 0) (Cstar := 0) (σ := σ) (fun j ↦ Fin.elim0 j) le_rfl hη hσ
  refine ⟨n₀, fun n hn Ω ε ω f θ₁ θ₂ hω hf s e he lam hlam ↦ ?_⟩
  exact hn₀ n hn hω hf (fun j ↦ Fin.elim0 j) s e he (fun j ↦ Fin.elim0 j) lam hlam

end NoDetection

section DetectionLocalization

/-- Explicit localization constant $C_1 = \max\{C_r, 5(2 C_0)^{1/2}\sigma / (\varrho_1 \varkappa'
a_0)\}$ from Lemma S3.5 (`lem:loc`). -/
def locConst (C_r σ ϱ₁ ϰ' a₀ : ℝ) : ℝ :=
  max C_r (5 * Real.sqrt (2 * sepUpperConst) * σ / (ϱ₁ * ϰ' * a₀))

/-- Definitional unfolding lemma for `locConst`. -/
theorem locConst_def (C_r σ ϱ₁ ϰ' a₀ : ℝ) :
    locConst C_r σ ϱ₁ ϰ' a₀ =
      max C_r (5 * Real.sqrt (2 * sepUpperConst) * σ / (ϱ₁ * ϰ' * a₀)) :=
  rfl

/-- Lower bound `C_r ≤ locConst C_r σ ϱ₁ ϰ' a₀`. -/
theorem le_locConst_left (C_r σ ϱ₁ ϰ' a₀ : ℝ) :
    C_r ≤ locConst C_r σ ϱ₁ ϰ' a₀ :=
  le_max_left _ _

private lemma sum_hinge_mul_orth_eq_zero_of_notMem {s e τ : ℕ} {w : ℕ → ℝ}
    (hw0 : ∑ t ∈ windowSet s e, w t = 0)
    (hw1 : ∑ t ∈ windowSet s e, (t : ℝ) * w t = 0)
    (hτ : τ ∉ plCandidateSet s e) :
    ∑ t ∈ windowSet s e, hinge τ t * w t = 0 := by
  rw [mem_plCandidateSet] at hτ
  rcases le_or_gt τ (s + 1) with hle | hgt
  · have hterm : ∀ t ∈ windowSet s e, hinge τ t * w t = (t : ℝ) * w t - (τ : ℝ) * w t :=
      fun t ht ↦ by rw [mem_windowSet] at ht; rw [hinge_of_le (by omega)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hw0]
    ring
  · exact Finset.sum_eq_zero fun t ht ↦ by
      rw [mem_windowSet] at ht; rw [hinge_eq_zero_of_le (by omega), zero_mul]

private lemma abs_sum_hinge_mul_orth_le {N : ℕ} (d : Fin N → ℝ) (τ : Fin N → ℕ)
    (S : Finset (Fin N)) {n s e : ℕ} {w : ℕ → ℝ}
    (hw0 : ∑ t ∈ windowSet s e, w t = 0)
    (hw1 : ∑ t ∈ windowSet s e, (t : ℝ) * w t = 0) :
    |∑ j ∈ S, (d j / (n : ℝ)) * (∑ t ∈ windowSet s e, hinge (τ j) t * w t)| ≤
      (∑ j ∈ S, signalStrength (d j) n s e (τ j)) *
        Real.sqrt (∑ t ∈ windowSet s e, w t ^ 2) := by
  set v : EuclideanSpace ℝ (Fin (e - s)) := WithLp.toLp 2 (fun i : Fin (e - s) ↦ w (s + i.1 + 1))
  have hv_norm : ‖v‖ = Real.sqrt (∑ t ∈ windowSet s e, w t ^ 2) := by
    rw [EuclideanSpace.norm_eq, sum_windowSet_eq_sum_fin]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [v, Real.norm_eq_abs, sq_abs]
  have hv_orth : v ∈ (windowAffineSubspace (e - s))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    rw [windowAffineSubspace_def, Submodule.mem_span_pair] at hy
    rcases hy with ⟨a, c, rfl⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hconst : inner ℝ v (windowConstVec (e - s)) = 0 := by
      have hrew : inner ℝ v (windowConstVec (e - s)) = ∑ t ∈ windowSet s e, w t := by
        rw [sum_windowSet_eq_sum_fin]; simp [PiLp.inner_apply, v]
      rw [hrew, hw0]
    have hlin : inner ℝ v (windowLinVec (e - s)) = 0 := by
      have hrew : inner ℝ v (windowLinVec (e - s)) =
          (∑ t ∈ windowSet s e, (t : ℝ) * w t) - (s : ℝ) * (∑ t ∈ windowSet s e, w t) := by
        rw [sum_windowSet_eq_sum_fin, sum_windowSet_eq_sum_fin, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        simp only [PiLp.inner_apply, windowLinVec_apply, v, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
      rw [hrew, hw1, hw0]; ring
    rw [hconst, hlin]; ring
  have hterm : ∀ j : Fin N,
      |(d j / (n : ℝ)) * (∑ t ∈ windowSet s e, hinge (τ j) t * w t)| ≤
        signalStrength (d j) n s e (τ j) * ‖v‖ := by
    intro j
    rw [abs_mul]
    by_cases hτ : τ j ∈ plCandidateSet s e
    · have hτ' := mem_plCandidateSet.mp hτ
      rw [signalStrength_of_mem (d j) n hτ]
      have hinner_eq :
          (∑ t ∈ windowSet s e, hinge (τ j) t * w t) =
            inner ℝ (projHingeVec (e - s) (τ j - s)) v := by
        rw [sum_windowSet_eq_sum_fin, ← inner_localHingeVec_eq_projHingeVec hv_orth]
        simp only [PiLp.inner_apply, localHingeVec_apply, hinge_def, v, RCLike.inner_apply,
          conj_trivial]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcast : ((s + i.1 + 1 : ℕ) : ℝ) - (τ j : ℝ) =
            ((i.1 + 1 : ℕ) : ℝ) - ((τ j - s : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast, mul_comm]
      rw [hinner_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    · rw [signalStrength_eq_zero_of_notMem (d j) n hτ,
        sum_hinge_mul_orth_eq_zero_of_notMem hw0 hw1 hτ, abs_zero, mul_zero, zero_mul]
  calc |∑ j ∈ S, (d j / (n : ℝ)) * (∑ t ∈ windowSet s e, hinge (τ j) t * w t)|
      ≤ ∑ j ∈ S, |(d j / (n : ℝ)) * (∑ t ∈ windowSet s e, hinge (τ j) t * w t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, signalStrength (d j) n s e (τ j) * ‖v‖ := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j ∈ S, signalStrength (d j) n s e (τ j)) *
          Real.sqrt (∑ t ∈ windowSet s e, w t ^ 2) := by rw [← Finset.sum_mul, hv_norm]

private lemma inner_signal_orth_eq_sum {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} {d : Fin N → ℝ}
    (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (hd : ∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ))
    {s e : ℕ} (he : e ≤ n) {w : ℕ → ℝ}
    (hw0 : ∑ t ∈ windowSet s e, w t = 0)
    (hw1 : ∑ t ∈ windowSet s e, (t : ℝ) * w t = 0) :
    ∑ t ∈ windowSet s e, f t * w t =
      ∑ j : Fin N, (d j / (n : ℝ)) * (∑ t ∈ windowSet s e, hinge (τ j) t * w t) := by
  obtain ⟨a, c, hrep⟩ := signal_window_rep (s := s) hf he
  have hlive :
      ∑ t ∈ windowSet s e, f t * w t =
        ∑ j ∈ liveKinks τ s e, (d j / (n : ℝ)) * (∑ t ∈ windowSet s e, hinge (τ j) t * w t) := by
    calc ∑ t ∈ windowSet s e, f t * w t
        = ∑ t ∈ windowSet s e,
            (a * w t + c * ((t : ℝ) * w t) +
              ∑ j ∈ liveKinks τ s e, (d j / (n : ℝ)) * (hinge (τ j) t * w t)) := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            rw [hrep t ht, add_mul, add_mul, Finset.sum_mul]
            congr 1; · ring
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hd j]; ring
      _ = a * (∑ t ∈ windowSet s e, w t) + c * (∑ t ∈ windowSet s e, (t : ℝ) * w t) +
            ∑ j ∈ liveKinks τ s e, (d j / (n : ℝ)) *
              (∑ t ∈ windowSet s e, hinge (τ j) t * w t) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [Finset.sum_comm]; congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
      _ = ∑ j ∈ liveKinks τ s e, (d j / (n : ℝ)) *
            (∑ t ∈ windowSet s e, hinge (τ j) t * w t) := by rw [hw0, hw1]; ring
  rw [hlive, ← Finset.sum_sdiff (Finset.subset_univ (liveKinks τ s e))]
  have hzero :
      ∑ j ∈ Finset.univ \ liveKinks τ s e,
          (d j / (n : ℝ)) * (∑ t ∈ windowSet s e, hinge (τ j) t * w t) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot : τ j ∉ plCandidateSet s e := by
      have h1 := (Finset.mem_sdiff.mp hj).2; rwa [mem_liveKinks] at h1
    rw [sum_hinge_mul_orth_eq_zero_of_notMem hw0 hw1 hnot, mul_zero]
  rw [hzero, zero_add]

private lemma sum_signalStrength_le_sqrt {N : ℕ} (d : Fin N → ℝ) (τ : Fin N → ℕ)
    {dBar : ℝ} (hdB : ∀ j, |d j| ≤ dBar) {n s e : ℕ} (hn : 1 ≤ n) (he : e ≤ n) :
    ∑ j : Fin N, signalStrength (d j) n s e (τ j) ≤
      (N : ℝ) * signalStrengthUpperConst * max dBar 0 * Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv : (n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
  have hterm : ∀ j : Fin N,
      signalStrength (d j) n s e (τ j) ≤
        signalStrengthUpperConst * max dBar 0 * Real.sqrt (n : ℝ) := by
    intro j
    have hedge : (edgeDist s e (τ j) : ℝ) ≤ (n : ℝ) := by
      by_cases hmem : τ j ∈ plCandidateSet s e
      · have hmem' := mem_plCandidateSet.mp hmem
        rw [edgeDist_of_mem hmem]
        exact_mod_cast (min_le_left (τ j - s) (e + 1 - τ j)).trans (by omega : τ j - s ≤ n)
      · rw [edgeDist_eq_zero_of_notMem hmem, Nat.cast_zero]; exact hn_pos.le
    calc signalStrength (d j) n s e (τ j)
        ≤ signalStrengthUpperConst * |d j| * (edgeDist s e (τ j) : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) :=
          (signalStrength_two_sided (d j) n s e (τ j)).2
      _ ≤ signalStrengthUpperConst * max dBar 0 * (n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) := by
          have hd' : |d j| ≤ max dBar 0 := (hdB j).trans (le_max_left _ _)
          have hC : 0 ≤ signalStrengthUpperConst := signalStrengthUpperConst_pos.le
          have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hedge (by norm_num : (0 : ℝ) ≤ 3 / 2)
          gcongr
      _ = signalStrengthUpperConst * max dBar 0 * Real.sqrt (n : ℝ) := by rw [mul_div_assoc, hdiv]
  calc ∑ j : Fin N, signalStrength (d j) n s e (τ j)
      ≤ ∑ _j : Fin N, signalStrengthUpperConst * max dBar 0 * Real.sqrt (n : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (N : ℝ) * signalStrengthUpperConst * max dBar 0 * Real.sqrt (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma lin_comb_orth {s e b₁ b₂ : ℕ} (c₁ c₂ : ℝ) :
    (∑ t ∈ windowSet s e, (c₁ * (-contrastVec s e b₁ t) + c₂ * (-contrastVec s e b₂ t)) = 0) ∧
      (∑ t ∈ windowSet s e,
        (t : ℝ) * (c₁ * (-contrastVec s e b₁ t) + c₂ * (-contrastVec s e b₂ t)) = 0) := by
  constructor
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib,
      sum_contrastVec_eq_zero]; ring
  · have hterm : ∀ t ∈ windowSet s e,
        (t : ℝ) * (c₁ * (-contrastVec s e b₁ t) + c₂ * (-contrastVec s e b₂ t)) =
          (-c₁) * ((t : ℝ) * contrastVec s e b₁ t) + (-c₂) * ((t : ℝ) * contrastVec s e b₂ t) :=
      fun t _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_mul_contrastVec_eq_zero, sum_mul_contrastVec_eq_zero]; ring

private lemma step3_cancel_rBar {a₀ ϰ' ϱ₁ σ d_abs A : ℝ} {n : ℕ}
    (ha₀ : 0 < a₀) (hϰ' : 0 < ϰ') (hϱ₁ : 0 < ϱ₁) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hd_pos : 0 < d_abs) (hA_lb : a₀ * Real.sqrt (n : ℝ) ≤ A)
    (hquad : ϰ' * A * (d_abs / (n : ℝ)) ^ 2 ≤
      5 * σ * Real.sqrt (Real.log (n : ℝ)) *
        (Real.sqrt (2 * sepUpperConst) / ϱ₁ * (d_abs / (n : ℝ)))) :
    d_abs ≤ (5 * Real.sqrt (2 * sepUpperConst) * σ / (ϱ₁ * ϰ' * a₀)) * rBar n := by
  have hdn_pos : 0 < d_abs / (n : ℝ) := div_pos hd_pos hn_pos
  have hlin : ϰ' * A * (d_abs / (n : ℝ)) ≤
      5 * σ * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (2 * sepUpperConst) / ϱ₁) := by
    have h1 : (ϰ' * A * (d_abs / (n : ℝ))) * (d_abs / (n : ℝ)) ≤
        (5 * σ * Real.sqrt (Real.log (n : ℝ)) *
          (Real.sqrt (2 * sepUpperConst) / ϱ₁)) * (d_abs / (n : ℝ)) := by
      linarith only [hquad,
        show ϰ' * A * (d_abs / (n : ℝ)) ^ 2 =
          (ϰ' * A * (d_abs / (n : ℝ))) * (d_abs / (n : ℝ)) by ring,
        show 5 * σ * Real.sqrt (Real.log (n : ℝ)) *
            (Real.sqrt (2 * sepUpperConst) / ϱ₁ * (d_abs / (n : ℝ))) =
          (5 * σ * Real.sqrt (Real.log (n : ℝ)) *
            (Real.sqrt (2 * sepUpperConst) / ϱ₁)) * (d_abs / (n : ℝ)) by ring]
    exact le_of_mul_le_mul_right h1 hdn_pos
  have hA_mul : ϰ' * (a₀ * Real.sqrt (n : ℝ)) * (d_abs / (n : ℝ)) ≤
      5 * σ * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (2 * sepUpperConst) / ϱ₁) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_lb hϰ'.le) hdn_pos.le).trans hlin
  rw [rBar_def, Real.sqrt_mul hn_pos.le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hmul_sn : d_abs * (ϱ₁ * ϰ' * a₀) =
      (ϰ' * (a₀ * Real.sqrt (n : ℝ)) * (d_abs / (n : ℝ))) * (ϱ₁ * Real.sqrt (n : ℝ)) := by
    calc d_abs * (ϱ₁ * ϰ' * a₀)
        = d_abs * (ϱ₁ * ϰ' * a₀) * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ)) := by
          rw [hsq, div_self hn_pos.ne', mul_one]
      _ = _ := by ring
  rw [hmul_sn]
  calc (ϰ' * (a₀ * Real.sqrt (n : ℝ)) * (d_abs / (n : ℝ))) * (ϱ₁ * Real.sqrt (n : ℝ))
      ≤ (5 * σ * Real.sqrt (Real.log (n : ℝ)) *
          (Real.sqrt (2 * sepUpperConst) / ϱ₁)) * (ϱ₁ * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hA_mul (by positivity)
    _ = 5 * Real.sqrt (2 * sepUpperConst) * σ *
          (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
        have hϱ₁_ne := hϱ₁.ne'; field_simp

/-- Lemma S3.5 (`lem:loc`): Detection and $O(\bar r_n)$ localization on the uniform noise event
$E_n$. Given an interior reference point $b^* \in B_{s,e}$ with subset contrast $A = |D_U(b^*)|
\ge a_0 n^{1/2}$, quadratic profile deficit outside radius $C_r n^{1/2}$, and exterior signal
strength $\varrho \le \sigma \sqrt{\log n}$, any empirical maximizer $\hat b \in B_{s,e}$
satisfies $\mathcal{C}_{s,e}(\hat b) \ge \frac{1}{2} A$ and
$|\hat b - b^*| \le C_1 \bar r_n$ with $C_1 = \mathrm{locConst}(C_r, \sigma, \varrho_1,
\varkappa', a_0)$. -/
theorem detection_and_localization {N : ℕ} (d : Fin N → ℝ)
    {dBar a₀ ϰ' ϱ₁ C_r : ℝ} {σ : NNReal}
    (hdB : ∀ j, |d j| ≤ dBar) (ha₀ : 0 < a₀) (hϰ' : 0 < ϰ')
    (hϱ₁ : 0 < ϱ₁) (hCr : 0 ≤ C_r) (hσ : 0 < (σ : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
      {τ : Fin N → ℕ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
      ω ∈ noiseGoodEvent n σ ε →
      IsContinuousPiecewiseLinear f n N τ θ₁ θ₂ →
      (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
      ∀ (s e : ℕ), e ≤ n →
      ∀ (U : Finset (Fin N)) (bStar : ℕ), bStar ∈ plCandidateSet s e →
      ϱ₁ * (n : ℝ) ≤ ((min (bStar - s) (e - bStar) : ℕ) : ℝ) →
      a₀ * Real.sqrt (n : ℝ) ≤
        |subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) U s e bStar| →
      (∀ b ∈ plCandidateSet s e, C_r * Real.sqrt (n : ℝ) ≤ |(b : ℝ) - (bStar : ℝ)| →
        ϰ' * |subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) U s e bStar| *
            (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 ≤
          |subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) U s e bStar| -
            |subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) U s e b|) →
      exteriorSignalStrength d U n s e τ ≤ (σ : ℝ) * Real.sqrt (Real.log (n : ℝ)) →
      ∀ (bHat : ℕ), bHat ∈ plCandidateSet s e →
      (∀ b ∈ plCandidateSet s e,
        linContrast (fun t ↦ f t + ε t ω) s e b ≤
          linContrast (fun t ↦ f t + ε t ω) s e bHat) →
      (1 / 2) * |subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) U s e bStar| ≤
          linContrast (fun t ↦ f t + ε t ω) s e bHat ∧
        |(bHat : ℝ) - (bStar : ℝ)| ≤ locConst C_r (σ : ℝ) ϱ₁ ϰ' a₀ * rBar n := by
  set M_f : ℝ := (N : ℝ) * signalStrengthUpperConst * max dBar 0
  set K_step2 : ℝ := M_f ^ 2 * (16 * sepUpperConst * (σ : ℝ) / (ϱ₁ ^ 2 * ϰ' * a₀))
  obtain ⟨n₁, hn₁⟩ := exists_nat_log_div_sqrt_lt (4 * (σ : ℝ)) (a₀ / 4) (by positivity)
  obtain ⟨n₂, hn₂⟩ := exists_nat_log_div_sqrt_lt K_step2 (a₀ ^ 2) (by positivity)
  refine ⟨max 4 (max n₁ n₂), fun n hn Ω ε ω f τ θ₁ θ₂ hω hf hd s e he U bStar hbStar
    hmargin hA_lb hquad hϱ bHat hbHat hbHat_max ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1 := hn₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have h2 := hn₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  set Δ : Fin N → ℝ := fun j ↦ d j / (n : ℝ)
  set Dstar : ℝ := subsetDiscreteProfile τ Δ U s e bStar
  set Dhat : ℝ := subsetDiscreteProfile τ Δ U s e bHat
  set A : ℝ := |Dstar|
  set ϱ : ℝ := exteriorSignalStrength d U n s e τ
  set Z : ℝ := (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ))
  have hA_pos : 0 < A := lt_of_lt_of_le (mul_pos ha₀ hsn_pos) hA_lb
  have hZ_le : Z ≤ 3 * (σ : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
    dsimp [Z]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have h8 : Real.sqrt 8 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg (Real.log (n : ℝ)))) hσ.le
    linarith only [hm]
  have hϱZ_quarter : ϱ + Z < (1 / 4) * A := by linarith only [hϱ, hZ_le, h1, hA_lb]
  have hϱ_nn : 0 ≤ ϱ := exteriorSignalStrength_nonneg d U n s e τ
  have hZ_nn : 0 ≤ Z := by dsimp [Z]; positivity
  set ςStar : ℝ := if 0 ≤ Dstar then 1 else -1
  have hςStar_sq : ςStar ^ 2 = 1 := by dsimp [ςStar]; split_ifs <;> norm_num
  have hςStar_abs : |ςStar| = 1 := by dsimp [ςStar]; split_ifs <;> norm_num
  have hςStar_D : ςStar * Dstar = A := by
    dsimp [ςStar, A]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  set innerX_hat : ℝ := ∑ t ∈ windowSet s e, (f t + ε t ω) * (-contrastVec s e bHat t)
  set ς : ℝ := if 0 ≤ innerX_hat then 1 else -1
  have hς_sq : ς ^ 2 = 1 := by dsimp [ς]; split_ifs <;> norm_num
  have hς_abs : |ς| = 1 := by dsimp [ς]; split_ifs <;> norm_num
  let uStar : ℕ → ℝ := fun t ↦ ςStar * (-contrastVec s e bStar t)
  let u : ℕ → ℝ := fun t ↦ ς * (-contrastVec s e bHat t)
  have huStar_orth : (∑ t ∈ windowSet s e, uStar t = 0) ∧
      (∑ t ∈ windowSet s e, (t : ℝ) * uStar t = 0) := by
    simpa [uStar] using lin_comb_orth (s := s) (e := e) (b₁ := bStar) (b₂ := bStar) ςStar 0
  have huStar_sq : ∑ t ∈ windowSet s e, uStar t ^ 2 = 1 := by
    have ht : ∀ t ∈ windowSet s e, uStar t ^ 2 = ςStar ^ 2 * contrastVec s e bStar t ^ 2 :=
      fun t _ ↦ by dsimp [uStar]; ring
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, sum_sq_contrastVec_eq_one hbStar, hςStar_sq,
      mul_one]
  have hu_sq : ∑ t ∈ windowSet s e, u t ^ 2 = 1 := by
    have ht : ∀ t ∈ windowSet s e, u t ^ 2 = ς ^ 2 * contrastVec s e bHat t ^ 2 :=
      fun t _ ↦ by dsimp [u]; ring
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, sum_sq_contrastVec_eq_one hbHat, hς_sq, mul_one]
  have hf_decomp : ∀ (c : ℝ) (b : ℕ),
      (∑ t ∈ windowSet s e, f t * (c * (-contrastVec s e b t))) =
        c * subsetDiscreteProfile τ Δ U s e b +
          ∑ j ∈ Finset.univ \ U, Δ j *
            (∑ t ∈ windowSet s e, hinge (τ j) t * (c * (-contrastVec s e b t))) := by
    intro c b
    have horth := lin_comb_orth (s := s) (e := e) (b₁ := b) (b₂ := b) c 0
    simp only [zero_mul, add_zero] at horth
    rw [inner_signal_orth_eq_sum hf hd he horth.1 horth.2,
      ← Finset.sum_sdiff (Finset.subset_univ U), add_comm]
    congr 1; rw [subsetDiscreteProfile_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (∑ t ∈ windowSet s e, hinge (τ j) t * (c * (-contrastVec s e b t))) =
        c * ∑ t ∈ windowSet s e, hinge (τ j) t * (-contrastVec s e b t) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hmul]; ring
  have hf_uStar : A - ϱ ≤ ∑ t ∈ windowSet s e, f t * uStar t := by
    have hR := abs_sum_hinge_mul_orth_le d τ (Finset.univ \ U) (n := n)
      huStar_orth.1 huStar_orth.2
    rw [huStar_sq, Real.sqrt_one, mul_one, ← exteriorSignalStrength_def] at hR
    have hlo := (abs_le.mp hR).1
    have hdec := hf_decomp ςStar bStar
    change A - ϱ ≤ ∑ t ∈ windowSet s e, f t * (ςStar * (-contrastVec s e bStar t))
    rw [hdec, hςStar_D]
    linarith only [hlo]
  have hnoise_uStar : |∑ t ∈ windowSet s e, ε t ω * uStar t| ≤ Z := by
    have hrew : (∑ t ∈ windowSet s e, ε t ω * uStar t) =
        (-ςStar) * ∑ t ∈ windowSet s e, contrastVec s e bStar t * ε t ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by dsimp [uStar]; ring
    rw [hrew, abs_mul, abs_neg, hςStar_abs, one_mul]; exact noiseGoodEvent_single hω he hbStar
  have hnoise_u : |∑ t ∈ windowSet s e, ε t ω * u t| ≤ Z := by
    have hrew : (∑ t ∈ windowSet s e, ε t ω * u t) =
        (-ς) * ∑ t ∈ windowSet s e, contrastVec s e bHat t * ε t ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by dsimp [u]; ring
    rw [hrew, abs_mul, abs_neg, hς_abs, one_mul]; exact noiseGoodEvent_single hω he hbHat
  have hXu_eq : ∑ t ∈ windowSet s e, (f t + ε t ω) * u t =
      linContrast (fun t ↦ f t + ε t ω) s e bHat := by
    have hrew : ∑ t ∈ windowSet s e, (f t + ε t ω) * u t = ς * innerX_hat := by
      dsimp [u, innerX_hat]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    have habs : ς * innerX_hat = |innerX_hat| := by
      dsimp [ς]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hneg : innerX_hat = -(∑ t ∈ windowSet s e, (f t + ε t ω) * contrastVec s e bHat t) := by
      dsimp [innerX_hat]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hrew, habs, hneg, abs_neg, linContrast_def]
  have hXuStar_le : ∑ t ∈ windowSet s e, (f t + ε t ω) * uStar t ≤
      linContrast (fun t ↦ f t + ε t ω) s e bStar := by
    have hrew : ∑ t ∈ windowSet s e, (f t + ε t ω) * uStar t =
        (-ςStar) * ∑ t ∈ windowSet s e, (f t + ε t ω) * contrastVec s e bStar t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by dsimp [uStar]; ring
    rw [hrew, linContrast_def]
    calc (-ςStar) * ∑ t ∈ windowSet s e, (f t + ε t ω) * contrastVec s e bStar t
        ≤ |(-ςStar) * ∑ t ∈ windowSet s e, (f t + ε t ω) * contrastVec s e bStar t| :=
          le_abs_self _
      _ = |∑ t ∈ windowSet s e, (f t + ε t ω) * contrastVec s e bStar t| := by
          rw [abs_mul, abs_neg, hςStar_abs, one_mul]
  have hXuStar_split : ∑ t ∈ windowSet s e, (f t + ε t ω) * uStar t =
      (∑ t ∈ windowSet s e, f t * uStar t) + ∑ t ∈ windowSet s e, ε t ω * uStar t := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hXu_split : ∑ t ∈ windowSet s e, (f t + ε t ω) * u t =
      (∑ t ∈ windowSet s e, f t * u t) + ∑ t ∈ windowSet s e, ε t ω * u t := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hChat_lb : (3 / 4) * A ≤ linContrast (fun t ↦ f t + ε t ω) s e bHat := by
    have hCstar : (3 / 4) * A ≤ linContrast (fun t ↦ f t + ε t ω) s e bStar := by
      linarith only [hf_uStar, (abs_le.mp hnoise_uStar).1, hXuStar_split, hXuStar_le,
        hϱZ_quarter]
    exact hCstar.trans (hbHat_max bStar hbStar)
  refine ⟨by linarith only [hChat_lb, hA_pos], ?_⟩
  by_cases hclose : |(bHat : ℝ) - (bStar : ℝ)| < C_r * Real.sqrt (n : ℝ)
  · have h1' : C_r * Real.sqrt (n : ℝ) ≤ C_r * rBar n :=
      mul_le_mul_of_nonneg_left (sqrt_le_rBar (by omega)) hCr
    have h2' : C_r * rBar n ≤ locConst C_r (σ : ℝ) ϱ₁ ϰ' a₀ * rBar n :=
      mul_le_mul_of_nonneg_right (le_locConst_left _ _ _ _ _) (rBar_nonneg n)
    linarith only [hclose, h1', h2']
  · push Not at hclose
    have hbasic :
        (∑ t ∈ windowSet s e, f t * uStar t) - (∑ t ∈ windowSet s e, f t * u t) ≤
          ∑ t ∈ windowSet s e, ε t ω * (u t - uStar t) := by
      have hXu_ge : ∑ t ∈ windowSet s e, (f t + ε t ω) * uStar t ≤
          ∑ t ∈ windowSet s e, (f t + ε t ω) * u t := by
        rw [hXu_eq]; exact hXuStar_le.trans (hbHat_max bStar hbStar)
      have hdiff : (∑ t ∈ windowSet s e, ε t ω * (u t - uStar t)) =
          (∑ t ∈ windowSet s e, ε t ω * u t) - (∑ t ∈ windowSet s e, ε t ω * uStar t) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      linarith only [hXu_ge, hXuStar_split, hXu_split, hdiff]
    set normDiff : ℝ := Real.sqrt (∑ t ∈ windowSet s e, (u t - uStar t) ^ 2)
    have hdiff_orth : (∑ t ∈ windowSet s e, (u t - uStar t) = 0) ∧
        (∑ t ∈ windowSet s e, (t : ℝ) * (u t - uStar t) = 0) := by
      simpa [u, uStar, sub_eq_add_neg, neg_mul] using
        lin_comb_orth (s := s) (e := e) (b₁ := bHat) (b₂ := bStar) ς (-ςStar)
    have hRdiff :
        |(∑ j ∈ Finset.univ \ U, Δ j * (∑ t ∈ windowSet s e, hinge (τ j) t * uStar t)) -
          (∑ j ∈ Finset.univ \ U, Δ j * (∑ t ∈ windowSet s e, hinge (τ j) t * u t))| ≤
          ϱ * normDiff := by
      have heq :
          (∑ j ∈ Finset.univ \ U, Δ j * (∑ t ∈ windowSet s e, hinge (τ j) t * uStar t)) -
            (∑ j ∈ Finset.univ \ U, Δ j * (∑ t ∈ windowSet s e, hinge (τ j) t * u t)) =
            -(∑ j ∈ Finset.univ \ U,
              Δ j * (∑ t ∈ windowSet s e, hinge (τ j) t * (u t - uStar t))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hs : (∑ t ∈ windowSet s e, hinge (τ j) t * (u t - uStar t)) =
            (∑ t ∈ windowSet s e, hinge (τ j) t * u t) -
              (∑ t ∈ windowSet s e, hinge (τ j) t * uStar t) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
        rw [hs]; ring
      rw [heq, abs_neg]
      exact abs_sum_hinge_mul_orth_le d τ (Finset.univ \ U) (n := n) hdiff_orth.1 hdiff_orth.2
    have hgap :
        ϰ' * A * (((bHat : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 ≤
          ϱ * normDiff + ∑ t ∈ windowSet s e, ε t ω * (u t - uStar t) := by
      have hquad_hat := hquad bHat hbHat hclose
      have hςD_le : ς * Dhat ≤ |Dhat| :=
        (le_abs_self _).trans_eq (by rw [abs_mul, hς_abs, one_mul])
      have hdiff_f :
          (∑ t ∈ windowSet s e, f t * uStar t) - (∑ t ∈ windowSet s e, f t * u t) =
            (A - ς * Dhat) +
              ((∑ j ∈ Finset.univ \ U, Δ j * (∑ t ∈ windowSet s e, hinge (τ j) t * uStar t)) -
                (∑ j ∈ Finset.univ \ U, Δ j * (∑ t ∈ windowSet s e, hinge (τ j) t * u t))) := by
        change (∑ t ∈ windowSet s e, f t * (ςStar * (-contrastVec s e bStar t))) -
            (∑ t ∈ windowSet s e, f t * (ς * (-contrastVec s e bHat t))) = _
        rw [hf_decomp ςStar bStar, hf_decomp ς bHat, hςStar_D]; ring
      linarith only [hquad_hat, hςD_le, hdiff_f, (abs_le.mp hRdiff).1, hbasic]
    have hnormDiff_le2 : normDiff ≤ 2 := by
      dsimp [normDiff]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hterm : ∀ t ∈ windowSet s e, (u t - uStar t) ^ 2 ≤ 2 * (u t ^ 2 + uStar t ^ 2) :=
        fun t _ ↦ by
          have hid : (u t - uStar t) ^ 2 + (u t + uStar t) ^ 2 = 2 * (u t ^ 2 + uStar t ^ 2) := by
            ring
          linarith only [hid, sq_nonneg (u t + uStar t)]
      calc ∑ t ∈ windowSet s e, (u t - uStar t) ^ 2
          ≤ ∑ t ∈ windowSet s e, 2 * (u t ^ 2 + uStar t ^ 2) := Finset.sum_le_sum hterm
        _ = 2 * ((∑ t ∈ windowSet s e, u t ^ 2) + ∑ t ∈ windowSet s e, uStar t ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 2 ^ 2 := by rw [hu_sq, huStar_sq]; norm_num
    have hstep1 :
        ϰ' * A * (((bHat : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 ≤
          8 * (σ : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
      have hnoise_pw : ∑ t ∈ windowSet s e, ε t ω * (u t - uStar t) ≤ 2 * Z := by
        have hdiff : (∑ t ∈ windowSet s e, ε t ω * (u t - uStar t)) =
            (∑ t ∈ windowSet s e, ε t ω * u t) - (∑ t ∈ windowSet s e, ε t ω * uStar t) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
        linarith only [hdiff, (abs_le.mp hnoise_u).2, (abs_le.mp hnoise_uStar).1]
      have h1' : ϱ * normDiff ≤ 2 * ϱ :=
        (mul_le_mul_of_nonneg_left hnormDiff_le2 hϱ_nn).trans_eq (mul_comm _ _)
      linarith only [hgap, h1', hnoise_pw, hϱ, hZ_le]
    set ρ : ℝ := ∑ t ∈ windowSet s e, contrastVec s e bStar t * contrastVec s e bHat t
    have hsep_up :
        1 - ρ ≤ sepUpperConst * (((bHat : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 / ϱ₁ ^ 2 := by
      have hedge_ge : ϱ₁ * (n : ℝ) ≤ (edgeDist s e bStar : ℝ) := by
        rw [edgeDist_of_mem hbStar]
        have hmin_le : min (bStar - s) (e - bStar) ≤ min (bStar - s) (e + 1 - bStar) :=
          min_le_min le_rfl (by omega)
        exact hmargin.trans (by exact_mod_cast hmin_le)
      have hsep := (discrete_two_sided_separation hbStar hbHat).2
      have hϱn_pos : 0 < ϱ₁ * (n : ℝ) := mul_pos hϱ₁ hn_pos
      have hdiv : ((bHat : ℝ) - (bStar : ℝ)) ^ 2 / (edgeDist s e bStar : ℝ) ^ 2 ≤
          ((bHat : ℝ) - (bStar : ℝ)) ^ 2 / (ϱ₁ * (n : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hϱn_pos 2)
          (pow_le_pow_left₀ hϱn_pos.le hedge_ge 2)
      calc 1 - ρ
          ≤ sepUpperConst * (((bHat : ℝ) - (bStar : ℝ)) ^ 2 / (edgeDist s e bStar : ℝ) ^ 2) := by
            linarith only [hsep, show sepUpperConst * ((bHat : ℝ) - (bStar : ℝ)) ^ 2 /
              (edgeDist s e bStar : ℝ) ^ 2 = sepUpperConst * (((bHat : ℝ) - (bStar : ℝ)) ^ 2 /
                (edgeDist s e bStar : ℝ) ^ 2) by ring]
        _ ≤ sepUpperConst * (((bHat : ℝ) - (bStar : ℝ)) ^ 2 / (ϱ₁ * (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv sepUpperConst_pos.le
        _ = sepUpperConst * (((bHat : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 / ϱ₁ ^ 2 := by
            have hn_ne := hn_pos.ne'; have hϱ₁_ne := hϱ₁.ne'; field_simp
    -- Step 2: prove ς = ςStar by contradiction
    have hsigns : ς = ςStar := by
      by_contra hne_sign
      have hprod_neg : ς * ςStar = -1 := by
        by_cases h1 : 0 ≤ innerX_hat <;> by_cases h2 : 0 ≤ Dstar <;>
          simp [ς, ςStar, h1, h2] at hne_sign ⊢
      have hsum_sq : ∑ t ∈ windowSet s e, (u t + uStar t) ^ 2 = 2 - 2 * ρ := by
        have ht : ∀ t ∈ windowSet s e, (u t + uStar t) ^ 2 =
            u t ^ 2 + uStar t ^ 2 +
              2 * (ς * ςStar) * (contrastVec s e bStar t * contrastVec s e bHat t) :=
          fun t _ ↦ by dsimp [u, uStar]; ring
        rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, hu_sq, huStar_sq, hprod_neg]; dsimp [ρ]; ring
      have hplus_orth := lin_comb_orth (s := s) (e := e) (b₁ := bHat) (b₂ := bStar) ς ςStar
      have hf_plus_abs : |∑ t ∈ windowSet s e, f t * (u t + uStar t)| ≤
          M_f * Real.sqrt (n : ℝ) * Real.sqrt (2 - 2 * ρ) := by
        rw [inner_signal_orth_eq_sum hf hd he hplus_orth.1 hplus_orth.2]
        have hcs := abs_sum_hinge_mul_orth_le d τ Finset.univ (n := n) hplus_orth.1 hplus_orth.2
        rw [hsum_sq] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_right
          (sum_signalStrength_le_sqrt d τ hdB (by omega) he) (Real.sqrt_nonneg _))
      have h1mρ_le : 2 - 2 * ρ ≤ (16 * sepUpperConst * (σ : ℝ) / (ϱ₁ ^ 2 * ϰ' * a₀)) *
          (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
        have hΔsq : (((bHat : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 ≤
            8 * (σ : ℝ) * Real.sqrt (Real.log (n : ℝ)) / (ϰ' * (a₀ * Real.sqrt (n : ℝ))) := by
          rw [le_div_iff₀ (by positivity)]
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_lb hϰ'.le)
            (sq_nonneg (((bHat : ℝ) - (bStar : ℝ)) / (n : ℝ)))
          linarith only [hm, hstep1]
        have hcoeff_nn : 0 ≤ 2 * sepUpperConst / ϱ₁ ^ 2 := by have := sepUpperConst_pos; positivity
        have hm := mul_le_mul_of_nonneg_left hΔsq hcoeff_nn
        have hrew : 2 * sepUpperConst / ϱ₁ ^ 2 *
            (8 * (σ : ℝ) * Real.sqrt (Real.log (n : ℝ)) / (ϰ' * (a₀ * Real.sqrt (n : ℝ)))) =
            (16 * sepUpperConst * (σ : ℝ) / (ϱ₁ ^ 2 * ϰ' * a₀)) *
              (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
          have h1' := hϱ₁.ne'; have h2' := hϰ'.ne'; have h3' := ha₀.ne'; have h4' := hsn_pos.ne'
          field_simp; ring
        have hsep2 : 2 - 2 * ρ ≤
            2 * sepUpperConst / ϱ₁ ^ 2 * (((bHat : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 := by
          linarith only [hsep_up,
            show 2 * (sepUpperConst * (((bHat : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 / ϱ₁ ^ 2) =
              2 * sepUpperConst / ϱ₁ ^ 2 * (((bHat : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 by ring]
        linarith only [hsep2, hm, hrew]
      have hMf_lt : M_f * Real.sqrt (2 - 2 * ρ) < a₀ := by
        have hMf_nn : 0 ≤ M_f := by dsimp [M_f]; have := signalStrengthUpperConst_pos.le; positivity
        have h2m2ρ_nn : 0 ≤ 2 - 2 * ρ := by
          rw [← hsum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hsq_lt : (M_f * Real.sqrt (2 - 2 * ρ)) ^ 2 < a₀ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h2m2ρ_nn]
          have hm1 : M_f ^ 2 * (2 - 2 * ρ) ≤
              K_step2 * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
            calc M_f ^ 2 * (2 - 2 * ρ)
                ≤ M_f ^ 2 * ((16 * sepUpperConst * (σ : ℝ) / (ϱ₁ ^ 2 * ϰ' * a₀)) *
                    (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left h1mρ_le (sq_nonneg _)
              _ = K_step2 * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
                  dsimp [K_step2]; ring
          have hdiv_lt : K_step2 * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) < a₀ ^ 2 := by
            rw [← mul_div_assoc, div_lt_iff₀ hsn_pos]; exact h2
          linarith only [hm1, hdiv_lt]
        have hprod_nn : 0 ≤ M_f * Real.sqrt (2 - 2 * ρ) := mul_nonneg hMf_nn (Real.sqrt_nonneg _)
        nlinarith only [hsq_lt, hprod_nn, ha₀]
      have hf_plus_lb : a₀ * Real.sqrt (n : ℝ) ≤ ∑ t ∈ windowSet s e, f t * (u t + uStar t) := by
        have hsplit : ∑ t ∈ windowSet s e, f t * (u t + uStar t) =
            (∑ t ∈ windowSet s e, f t * u t) + (∑ t ∈ windowSet s e, f t * uStar t) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
        linarith only [hsplit, hChat_lb, hXu_eq, hXu_split, (abs_le.mp hnoise_u).2, hf_uStar,
          hϱZ_quarter, hϱ_nn, hZ_nn, hA_lb]
      have hcontra : M_f * Real.sqrt (n : ℝ) * Real.sqrt (2 - 2 * ρ) < a₀ * Real.sqrt (n : ℝ) := by
        calc M_f * Real.sqrt (n : ℝ) * Real.sqrt (2 - 2 * ρ)
            = (M_f * Real.sqrt (2 - 2 * ρ)) * Real.sqrt (n : ℝ) := by ring
          _ < a₀ * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_right hMf_lt hsn_pos
      linarith only [hf_plus_lb, hf_plus_abs, hcontra,
        le_abs_self (∑ t ∈ windowSet s e, f t * (u t + uStar t))]
    -- Step 3: signs agree (ς = ςStar)
    by_cases hzero_diff : bHat = bStar
    · subst hzero_diff; simp only [sub_self, abs_zero]
      exact mul_nonneg (hCr.trans (le_locConst_left _ _ _ _ _)) (rBar_nonneg n)
    · have hdiff_sq_eq : ∑ t ∈ windowSet s e, (u t - uStar t) ^ 2 =
          ∑ t ∈ windowSet s e, (contrastVec s e bHat t - contrastVec s e bStar t) ^ 2 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp [u, uStar]; rw [hsigns]
        rw [show (ςStar * -contrastVec s e bHat t - ςStar * -contrastVec s e bStar t) ^ 2 =
            ςStar ^ 2 * (contrastVec s e bHat t - contrastVec s e bStar t) ^ 2 by ring,
          hςStar_sq, one_mul]
      have hdiff_sq_val : ∑ t ∈ windowSet s e, (u t - uStar t) ^ 2 = 2 - 2 * ρ := by
        rw [hdiff_sq_eq]
        have ht : ∀ t ∈ windowSet s e, (contrastVec s e bHat t - contrastVec s e bStar t) ^ 2 =
            contrastVec s e bHat t ^ 2 + contrastVec s e bStar t ^ 2 -
              2 * (contrastVec s e bStar t * contrastVec s e bHat t) := fun t _ ↦ by ring
        rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, sum_sq_contrastVec_eq_one hbHat, sum_sq_contrastVec_eq_one hbStar]
        dsimp [ρ]; ring
      have hnormDiff_up : normDiff ≤
          Real.sqrt (2 * sepUpperConst) / ϱ₁ * (|(bHat : ℝ) - (bStar : ℝ)| / (n : ℝ)) := by
        dsimp [normDiff]; rw [hdiff_sq_val]
        have hC0 := sepUpperConst_pos
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), div_pow, sq_abs]
        linarith only [hsep_up,
          show 2 * (sepUpperConst * (((bHat : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 / ϱ₁ ^ 2) =
            2 * sepUpperConst / ϱ₁ ^ 2 * (((bHat : ℝ) - (bStar : ℝ)) ^ 2 / (n : ℝ) ^ 2) by ring]
      have hnoise_inc : ∑ t ∈ windowSet s e, ε t ω * (u t - uStar t) ≤
          (σ : ℝ) * Real.sqrt (10 * Real.log (n : ℝ)) * normDiff := by
        have hrew : ∑ t ∈ windowSet s e, ε t ω * (u t - uStar t) = (-ςStar) * ∑ t ∈ windowSet s e,
            (contrastVec s e bHat t - contrastVec s e bStar t) * ε t ω := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by dsimp [u, uStar]; rw [hsigns]; ring
        calc ∑ t ∈ windowSet s e, ε t ω * (u t - uStar t)
            ≤ |∑ t ∈ windowSet s e, ε t ω * (u t - uStar t)| := le_abs_self _
          _ = |∑ t ∈ windowSet s e,
                (contrastVec s e bHat t - contrastVec s e bStar t) * ε t ω| := by
              rw [hrew, abs_mul, abs_neg, hςStar_abs, one_mul]
          _ ≤ (σ : ℝ) * Real.sqrt (10 * Real.log (n : ℝ)) * normDiff := by
              dsimp [normDiff]; rw [hdiff_sq_eq]
              exact noiseGoodEvent_diff hω he hbHat hbStar (Ne.symm hzero_diff)
      have hcoeff_5 : ϱ + (σ : ℝ) * Real.sqrt (10 * Real.log (n : ℝ)) ≤
          5 * (σ : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10)]
        have h10 : Real.sqrt 10 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h10 (Real.sqrt_nonneg (Real.log (n : ℝ)))) hσ.le
        linarith only [hϱ, hm]
      have hd_pos : 0 < |(bHat : ℝ) - (bStar : ℝ)| :=
        abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hzero_diff))
      have hquad_cancel : ϰ' * A * (|(bHat : ℝ) - (bStar : ℝ)| / (n : ℝ)) ^ 2 ≤
          5 * (σ : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            (Real.sqrt (2 * sepUpperConst) / ϱ₁ * (|(bHat : ℝ) - (bStar : ℝ)| / (n : ℝ))) := by
        have hsq : (((bHat : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 =
            (|(bHat : ℝ) - (bStar : ℝ)| / (n : ℝ)) ^ 2 := by rw [div_pow, div_pow, sq_abs]
        have h1' : ϰ' * A * (|(bHat : ℝ) - (bStar : ℝ)| / (n : ℝ)) ^ 2 ≤
            (ϱ + (σ : ℝ) * Real.sqrt (10 * Real.log (n : ℝ))) * normDiff := by
          rw [← hsq]; linarith only [hgap, hnoise_inc]
        exact h1'.trans (mul_le_mul hcoeff_5 hnormDiff_up (Real.sqrt_nonneg _) (by positivity))
      exact (step3_cancel_rBar ha₀ hϰ' hϱ₁ hn_pos hd_pos hA_lb hquad_cancel).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (rBar_nonneg n))

end DetectionLocalization

end Papers.arxiv_2608_21122

end

end
