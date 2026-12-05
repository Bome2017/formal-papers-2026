module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunxiao Zhao, Changxiao Cai, "Adaptation to
   Intrinsic Dependence in Diffusion Language Models", arXiv:2602.20126 (v1),
   https://arxiv.org/abs/2602.20126v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Papers.arxiv_2602_20126.Schedule

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# DTC-Adaptive Recursive Unmasking Schedule and Coefficient Bounds

This module formalizes the dual-total-correlation (DTC) instantiation $\pi_{\mathrm{dtc}}$ of the
recursive randomized unmasking procedure from Section 3.1 of Zhao and Cai (`arXiv:2602.20126v1`),
including the batch-size weights $w_\ell^{\mathrm{dtc}}(K, L')$, normalizing constants
$\Psi_{\mathrm{dtc}}(K, L')$, leading error coefficients $f_{\mathrm{dtc}}(K, L')$, exact
telescoping identities for subset-entropy sums, and harmonic-number and logarithmic upper bounds.

## Main declarations

- `aDTC`, `bDTC`, `fDTC`, `wDTC`, `psiDTC`, `dtcSchedule`, `dtcSchedule_def`.
- `fDTC_nonneg`, `fDTC_diag`, `wDTC_nonneg`, `one_le_psiDTC`, `psiDTC_pos`,
  `one_add_mul_fDTC_pos`, `psiDTC_le_one_add_mul_fDTC`.
- `wDTC_telescope_step`, `sum_wDTC_mul_fDTC`, `sum_wDTC_mul_fDTC_Icc_top`,
  `sum_wDTC_mul_div_sub_zeta`, `psiDTC_recurrence`.
- `fDTC_le_harmonic_bound`, `fDTC_top_le_harmonic_bound`, `harmonic_pred_le_log_add_one`.

## Source correspondence

In `arXiv:2602.20126`:
- `results.tex`: `fDTC`,
  `wDTC`, `psiDTC`, `dtcSchedule`.
- `analysis.tex`,
  `proof-DTC.tex`, and `proof-DTC-g.tex`:
  `wDTC_telescope_step`, `sum_wDTC_mul_fDTC`, `sum_wDTC_mul_div_sub_zeta`, `psiDTC_recurrence`,
  `fDTC_le_harmonic_bound`, `fDTC_top_le_harmonic_bound`, `harmonic_pred_le_log_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset

namespace Papers.arxiv_2602_20126

/-! ### DTC-Adaptive Coefficients, Weights & Schedule -/

section DTCScheme

/-- Affine numerator factor `(L - L' + i)` for DTC weights. -/
def aDTC (L L' i : ℕ) : ℝ := (L : ℝ) - L' + i

/-- Affine denominator factor `(L - L' + i + 2)` for DTC weights. -/
def bDTC (L L' i : ℕ) : ℝ := (L : ℝ) - L' + i + 2

/-- Leading error coefficient `f_dtc(K, L')` for the DTC-adaptive schedule. -/
def fDTC (L : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, L' => ((L' : ℝ) - 1) / ((L : ℝ) - L' + 1)
  | K + 2, L' =>
    -1 + (1 + ((L : ℝ) - L' + 2) * fDTC L (K + 1) (L' - 1)) /
      psiGen (aDTC L) (bDTC L) (fDTC L (K + 1)) (K + 2) L'

/-- Batch-size weight `w_ℓ^dtc(K, L')` for the DTC-adaptive schedule. -/
def wDTC (L K L' ℓ : ℕ) : ℝ := wGen (aDTC L) (bDTC L) (fDTC L (K - 1)) L' ℓ

/-- Normalizing constant `Ψ_dtc(K, L')` for the DTC-adaptive schedule. -/
def psiDTC (L K L' : ℕ) : ℝ := psiGen (aDTC L) (bDTC L) (fDTC L (K - 1)) K L'
lemma fDTC_zero (L L' : ℕ) : fDTC L 0 L' = 0 := rfl
lemma fDTC_one (L L' : ℕ) : fDTC L 1 L' = ((L' : ℝ) - 1) / ((L : ℝ) - L' + 1) := rfl
lemma fDTC_one_one (L : ℕ) : fDTC L 1 1 = 0 := by simp [fDTC_one]
lemma fDTC_succ_succ (L K L' : ℕ) :
    fDTC L (K + 2) L' =
      -1 + (1 + ((L : ℝ) - L' + 2) * fDTC L (K + 1) (L' - 1)) / psiDTC L (K + 2) L' := rfl
lemma wDTC_def (L K L' ℓ : ℕ) :
    wDTC L K L' ℓ = ∏ i ∈ Finset.Icc 1 (ℓ - 1),
      (((L : ℝ) - L' + i) * fDTC L (K - 1) (L' - i)) /
        (1 + ((L : ℝ) - L' + i + 2) * fDTC L (K - 1) (L' - i - 1)) := rfl
lemma psiDTC_def (L K L' : ℕ) :
    psiDTC L K L' = ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ := rfl
@[simp] lemma wDTC_one (L K L' : ℕ) : wDTC L K L' 1 = 1 := wGen_one _ _ _ _
@[simp] lemma psiDTC_diag (L K : ℕ) : psiDTC L K K = 1 := psiGen_diag _ _ _ _
lemma wDTC_succ_index (L K L' ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    wDTC L K L' (ℓ + 1) = wDTC L K L' ℓ *
      ((((L : ℝ) - L' + ℓ) * fDTC L (K - 1) (L' - ℓ)) /
        (1 + ((L : ℝ) - L' + ℓ + 2) * fDTC L (K - 1) (L' - ℓ - 1))) := wGen_succ_index _ _ _ _ _ hℓ
private lemma denom_dtc_pos {L K L' i : ℕ} (hKL : K ≤ L') (hLL : L' ≤ L) (hi2 : i ≤ L' - K)
    (hf : ∀ L'', K - 1 ≤ L'' → L'' ≤ L → 0 ≤ fDTC L (K - 1) L'') :
    0 < 1 + ((L : ℝ) - L' + i + 2) * fDTC L (K - 1) (L' - i - 1) := by
  have : (L' : ℝ) ≤ L := by exact_mod_cast hLL
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; nlinarith [hf (L' - i - 1) (by omega) (by omega)]
private lemma wDTC_nonneg_of {L K L' ℓ : ℕ} (hKL : K ≤ L') (hLL : L' ≤ L) (hℓ2 : ℓ ≤ L' - K + 1)
    (hf : ∀ L'', K - 1 ≤ L'' → L'' ≤ L → 0 ≤ fDTC L (K - 1) L'') : 0 ≤ wDTC L K L' ℓ :=
  wGen_nonneg hℓ2 (fun i _ _ ↦ by
    have : (L' : ℝ) ≤ L := by exact_mod_cast hLL
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; dsimp [aDTC]; linarith)
    (fun i _ hi ↦ hf _ (by omega) (by omega)) (fun i _ hi ↦ denom_dtc_pos hKL hLL hi hf)
private lemma psiDTC_pos_of {L K L' : ℕ} (hKL : K ≤ L') (hLL : L' ≤ L)
    (hf : ∀ L'', K - 1 ≤ L'' → L'' ≤ L → 0 ≤ fDTC L (K - 1) L'') : 0 < psiDTC L K L' :=
  lt_of_lt_of_le zero_lt_one (one_le_psiGen fun _ hℓ ↦
    wDTC_nonneg_of hKL hLL (Finset.mem_Icc.1 hℓ).2 hf)
private lemma sum_wDTC_mul_fDTC_Icc_top_of {L K L' : ℕ} (hKL : K ≤ L') (hLL : L' ≤ L)
    (hf_nn : ∀ L'', K - 1 ≤ L'' → L'' ≤ L → 0 ≤ fDTC L (K - 1) L'')
    (hf_diag : fDTC L (K - 1) (K - 1) = 0) :
    ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ * fDTC L (K - 1) (L' - ℓ) =
      -psiDTC L K L' + 1 + ((L : ℝ) - L' + 2) * fDTC L (K - 1) (L' - 1) := by
  have h := sum_wGen_mul_g_Icc_top (a := aDTC L) (b := bDTC L) (g := fDTC L (K - 1)) hKL
    (fun x ↦ (L : ℝ) - L' + x + 1) (-1) (fun ℓ _ ↦ by dsimp [bDTC]; push_cast; ring)
    (fun ℓ _ ↦ by dsimp [aDTC]; ring)
    (fun ℓ hℓ ↦ (denom_dtc_pos hKL hLL (Finset.mem_Icc.1 hℓ).2 hf_nn).ne') hf_diag
  change (-1 : ℝ) * ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ * fDTC L (K - 1) (L' - ℓ) =
    psiDTC L K L' - 1 - ((L : ℝ) - L' + (1 : ℕ) + 1) * fDTC L (K - 1) (L' - 1) at h
  rw [Nat.cast_one] at h; linarith
private lemma fDTC_props (L : ℕ) :
    ∀ K, 1 ≤ K → (∀ L', K ≤ L' → L' ≤ L → 0 ≤ fDTC L K L') ∧ (K ≤ L → fDTC L K K = 0)
  | 0, hK => False.elim (by omega)
  | 1, _ => ⟨fun L' h1 h2 ↦ by
      rw [fDTC_one]
      have : (1 : ℝ) ≤ L' := by exact_mod_cast h1
      have : (L' : ℝ) ≤ L := by exact_mod_cast h2
      exact div_nonneg (by linarith) (by linarith),
      fun _ ↦ fDTC_one_one L⟩
  | K' + 2, _ => by
    obtain ⟨ih_nn, ih_diag⟩ := fDTC_props L (K' + 1) (by omega)
    have ih' : ∀ L'', (K' + 2) - 1 ≤ L'' → L'' ≤ L → 0 ≤ fDTC L ((K' + 2) - 1) L'' := by
      simpa using ih_nn
    refine ⟨fun L' hKL hLL ↦ ?_, fun hKL ↦ ?_⟩
    · have htele := sum_wDTC_mul_fDTC_Icc_top_of hKL hLL ih' (by simpa using ih_diag (by omega))
      have hpos : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 (L' - (K' + 2) + 1),
          wDTC L (K' + 2) L' ℓ * fDTC L ((K' + 2) - 1) (L' - ℓ) := Finset.sum_nonneg fun ℓ hℓ ↦ by
        have hℓ2 := (Finset.mem_Icc.1 hℓ).2
        exact mul_nonneg (wDTC_nonneg_of hKL hLL hℓ2 ih') (ih' _ (by omega) (by omega))
      rw [show (K' + 2) - 1 = K' + 1 by omega] at htele hpos
      have hle : psiDTC L (K' + 2) L' ≤ 1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1) := by
        linarith
      rw [fDTC_succ_succ]; linarith [(one_le_div (psiDTC_pos_of hKL hLL ih')).2 hle]
    · rw [fDTC_succ_succ, psiDTC_diag, show (K' + 2) - 1 = K' + 1 by omega, ih_diag (by omega)]
      norm_num
lemma fDTC_nonneg {L K L' : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L') (hLL : L' ≤ L) :
    0 ≤ fDTC L K L' := (fDTC_props L K hK).1 L' hKL hLL
lemma fDTC_diag {L K : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L) :
    fDTC L K K = 0 := (fDTC_props L K hK).2 hKL
lemma wDTC_nonneg {L K L' ℓ : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hLL : L' ≤ L)
    (hℓ2 : ℓ ≤ L' - K + 1) : 0 ≤ wDTC L K L' ℓ :=
  wDTC_nonneg_of hKL hLL hℓ2 (fun _ h1 h2 ↦ fDTC_nonneg (by omega) h1 h2)
lemma one_le_psiDTC {L K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hLL : L' ≤ L) :
    1 ≤ psiDTC L K L' :=
  one_le_psiGen fun _ hℓ ↦ wDTC_nonneg hK hKL hLL (Finset.mem_Icc.1 hℓ).2
lemma psiDTC_pos {L K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hLL : L' ≤ L) :
    0 < psiDTC L K L' := psiDTC_pos_of hKL hLL (fun _ h1 h2 ↦ fDTC_nonneg (by omega) h1 h2)
lemma one_add_mul_fDTC_pos {L K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hLL : L' ≤ L) :
    0 < 1 + ((L : ℝ) - L' + 2) * fDTC L (K - 1) (L' - 1) := by
  have hcast : (L' : ℝ) ≤ L := by exact_mod_cast hLL
  nlinarith [fDTC_nonneg (L := L) (by omega : 1 ≤ K - 1) (by omega : K - 1 ≤ L' - 1) (by omega)]

/-- Telescoping step identity for DTC weights and binomial coefficients. -/
theorem wDTC_telescope_step {L K L' ℓ : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hLL : L' ≤ L)
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ L' - K) :
    wDTC L K L' ℓ * ((((L : ℝ) - L' + ℓ) * fDTC L (K - 1) (L' - ℓ)) / (Nat.choose L' (ℓ + 1) : ℝ)) =
      wDTC L K L' (ℓ + 1) *
        ((1 + ((L : ℝ) - L' + (ℓ + 1) + 1) * fDTC L (K - 1) (L' - (ℓ + 1))) /
          (Nat.choose L' (ℓ + 1) : ℝ)) := by
  have hden := (denom_dtc_pos hKL hLL hℓ2 (fun L'' h1 h2 ↦ fDTC_nonneg (by omega) h1 h2)).ne'
  have hc : (Nat.choose L' (ℓ + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  rw [wDTC_succ_index L K L' ℓ hℓ1, show L' - (ℓ + 1) = L' - ℓ - 1 by omega,
    show (L : ℝ) - L' + (ℓ + 1) + 1 = (L : ℝ) - L' + ℓ + 2 by ring]; field_simp [hden, hc]

/-- Telescoping evaluation of `∑ ℓ, w_ℓ^dtc(K, L') f_dtc(K - 1, L' - ℓ)`. -/
theorem sum_wDTC_mul_fDTC {L K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hLL : L' ≤ L) :
    ∑ ℓ ∈ Finset.Icc 1 (L' - K), wDTC L K L' ℓ * fDTC L (K - 1) (L' - ℓ) =
      -psiDTC L K L' + 1 + ((L : ℝ) - L' + 2) * fDTC L (K - 1) (L' - 1) := by
  have h := sum_wDTC_mul_fDTC_Icc_top_of hKL hLL (fun _ h1 h2 ↦ fDTC_nonneg (by omega) h1 h2)
    (fDTC_diag (by omega) (by omega))
  have hsplit : Finset.Icc 1 (L' - K + 1) = insert (L' - K + 1) (Finset.Icc 1 (L' - K)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), show L' - (L' - K + 1) = K - 1 by omega,
    fDTC_diag (by omega) (by omega), mul_zero, zero_add] at h; exact h
lemma sum_wDTC_mul_fDTC_Icc_top {L K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hLL : L' ≤ L) :
    ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ * fDTC L (K - 1) (L' - ℓ) =
      -psiDTC L K L' + 1 + ((L : ℝ) - L' + 2) * fDTC L (K - 1) (L' - 1) :=
  sum_wDTC_mul_fDTC_Icc_top_of hKL hLL (fun _ h1 h2 ↦ fDTC_nonneg (by omega) h1 h2)
    (fDTC_diag (by omega) (by omega))
lemma psiDTC_le_one_add_mul_fDTC {L K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hLL : L' ≤ L) :
    psiDTC L K L' ≤ 1 + ((L : ℝ) - L' + 2) * fDTC L (K - 1) (L' - 1) := by
  have htele := sum_wDTC_mul_fDTC hK hKL hLL
  have hnn : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 (L' - K), wDTC L K L' ℓ * fDTC L (K - 1) (L' - ℓ) :=
    Finset.sum_nonneg fun ℓ hℓ ↦
      mul_nonneg (wDTC_nonneg hK hKL hLL (by have := (Finset.mem_Icc.1 hℓ).2; omega))
        (fDTC_nonneg (by omega) (by have := (Finset.mem_Icc.1 hℓ).2; omega) (by omega))
  linarith

/-- Telescoping evaluation of the single-variable entropy coefficient for DTC. -/
theorem sum_wDTC_mul_div_sub_zeta {L K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hLL : L' ≤ L) :
    (1 / (L' : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ * ℓ -
        (1 + ((L : ℝ) - L' + 2) * fDTC L (K - 1) (L' - 1)) / L' =
      (((L : ℝ) - L') / L') *
        (-psiDTC L K L' + 1 + ((L : ℝ) - L' + 2) * fDTC L (K - 1) (L' - 1)) := by
  have hL'_ne : (L' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsum := sum_wGen_mul_a (a := aDTC L) (b := bDTC L) (g := fDTC L (K - 1)) hKL
    (fun x ↦ (L : ℝ) - L' + x + 1) (fun ℓ _ ↦ by dsimp [bDTC]; push_cast; ring)
    (fun ℓ _ ↦ by dsimp [aDTC]; push_cast; ring)
    (fun ℓ hℓ ↦ (denom_dtc_pos hKL hLL (Finset.mem_Icc.1 hℓ).2
      (fun L'' h1 h2 ↦ fDTC_nonneg (by omega) h1 h2)).ne') (fDTC_diag (by omega) (by omega))
  change ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ * aDTC L L' ℓ =
    ((L : ℝ) - L' + (1 : ℕ)) * (1 + ((L : ℝ) - L' + (1 : ℕ) + 1) * fDTC L (K - 1) (L' - 1)) at hsum
  rw [Nat.cast_one] at hsum
  rw [show (1 / (L' : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ * (ℓ : ℝ) =
    -(((L : ℝ) - L') / L') * psiDTC L K L' +
      (1 / (L' : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ * aDTC L L' ℓ by
    rw [psiDTC_def, Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; dsimp [aDTC]; field_simp [hL'_ne]; ring, hsum]
  field_simp [hL'_ne]; ring

/-- Recurrence relating `Ψ_dtc(K, L')` to `Ψ_dtc(K, L' - 1)`. -/
theorem psiDTC_recurrence {L K L' : ℕ} (hK : 3 ≤ K) (hKL : K < L') :
    psiDTC L K L' - 1 =
      (((L : ℝ) - L' + 1) * fDTC L (K - 1) (L' - 1)) /
        (1 + ((L : ℝ) - L' + 3) * fDTC L (K - 1) (L' - 2)) * psiDTC L K (L' - 1) := by
  have h := psiGen_recurrence (a := aDTC L) (b := bDTC L) (g := fDTC L (K - 1)) hK hKL
    (fun j ↦ by dsimp [aDTC]; rw [Nat.cast_sub (by omega)]; push_cast; ring)
    (fun j ↦ by dsimp [bDTC]; rw [Nat.cast_sub (by omega)]; push_cast; ring)
  change psiDTC L K L' - 1 = (((L : ℝ) - L' + (1 : ℕ)) * fDTC L (K - 1) (L' - 1)) /
    (1 + ((L : ℝ) - L' + (1 : ℕ) + 2) * fDTC L (K - 1) (L' - 2)) * psiDTC L K (L' - 1) at h
  rw [Nat.cast_one] at h; convert h using 4; ring

/-- DTC-adaptive randomized unmasking schedule `π_dtc(K, I)`. -/
def dtcSchedule (L K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    PMF (List (Finset (Fin L))) :=
  recursiveSchedule L (wDTC L)
    (fun _ _ _ hK' hKL' hLL' _ hℓ2 ↦ wDTC_nonneg hK' hKL' hLL' hℓ2)
    (fun _ _ hK' hKL' hLL' ↦ psiDTC_pos hK' hKL' hLL') K I hK hKI
lemma dtcSchedule_def (L K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    dtcSchedule L K I hK hKI =
      recursiveSchedule L (wDTC L)
        (fun _ _ _ hK' hKL' hLL' _ hℓ2 ↦ wDTC_nonneg hK' hKL' hLL' hℓ2)
        (fun _ _ hK' hKL' hLL' ↦ psiDTC_pos hK' hKL' hLL') K I hK hKI := rfl
private lemma harmonic_mono {m n : ℕ} (hmn : m ≤ n) : (harmonic m : ℝ) ≤ (harmonic n : ℝ) := by
  exact_mod_cast (by
    induction n with
    | zero => rw [show m = 0 by omega]
    | succ p ih =>
      by_cases hmp : m ≤ p
      · rw [harmonic_succ]; linarith [ih hmp, (by positivity : (0 : ℚ) ≤ (↑(p + 1))⁻¹)]
      · rw [show m = p + 1 by omega] : harmonic m ≤ harmonic n)
private lemma harmonic_diff_eq_sum_Icc {L L' : ℕ} (hKL : 1 ≤ L') (hLL : L' ≤ L) :
    (harmonic (L - 1) : ℝ) - (harmonic (L - L') : ℝ) =
      ∑ ℓ ∈ Finset.Icc 1 (L' - 1), ((L : ℝ) - L' + ℓ)⁻¹ := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  rw [← Finset.sum_sdiff (fun x hx ↦ Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hx).1,
    by have := (Finset.mem_Icc.1 hx).2; omega⟩ : Finset.Icc 1 (L - L') ⊆ Finset.Icc 1 (L - 1)),
    add_sub_cancel_right]; symm
  refine Finset.sum_bij (fun ℓ _ ↦ L - L' + ℓ)
    (fun ℓ hℓ ↦ by rw [Finset.mem_Icc] at hℓ
                   exact Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ by rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
                   exact ⟨j - (L - L'), Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩)
    (fun ℓ _ ↦ by rw [Nat.cast_add, Nat.cast_sub hLL])
private lemma sum_Icc_arith (c : ℝ) (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 n, (c + (ℓ : ℝ)) = (n : ℝ) * (2 * c + n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) (fun ℓ ↦ c + (ℓ : ℝ)), ih]
    push_cast; ring
private lemma cauchy_schwarz_sum_inv {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) : (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, (a i)⁻¹) * (∑ j ∈ s, a j) := by
  have hsq : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 / (a i * a j) :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      div_nonneg (sq_nonneg _) (mul_nonneg (ha i hi).le (ha j hj).le)
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
    show (a i - a j) ^ 2 / (a i * a j) = a i * (a j)⁻¹ + (a i)⁻¹ * a j - 2 by
      field_simp [(ha i hi).ne', (ha j hj).ne']; ring] at hsq
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hsq; linarith
private def pDTC (L K L' : ℕ) : ℝ :=
  min ((L' : ℝ) - K) ((L : ℝ) / K * ((harmonic (L - 1) : ℝ) - (harmonic (L - L') : ℝ)))
private lemma pDTC_nonneg {L K L' : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L') :
    0 ≤ pDTC L K L' :=
  le_min (by
    have : (K : ℝ) ≤ L' := by exact_mod_cast hKL
    linarith)
    (mul_nonneg (by positivity) (sub_nonneg.2 (harmonic_mono (by omega))))
private lemma pDTC_lt_L {L K L' : ℕ} (hK : 1 ≤ K) (hLL : L' ≤ L) :
    pDTC L K L' < L :=
  lt_of_le_of_lt (min_le_left _ _) (by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have : (L' : ℝ) ≤ L := by exact_mod_cast hLL
    linarith)
private lemma dtc_two_alg {L L' ΔH : ℝ} (h2 : 2 ≤ L') (hLL' : L' ≤ L) (hL_pos : 0 < L)
    (hcs : 2 * (L' - 1) / (2 * L - L') ≤ ΔH) :
    1 - min (L' - 2) (L / 2 * ΔH) / L ≤ (L - L' + 1) * ΔH / (L' - 1) := by
  have hL1_pos : 0 < L' - 1 := (by linarith); have h2L_pos : 0 < 2 * L - L' := by linarith
  rcases min_cases (L' - 2) (L / 2 * ΔH) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]; have hstep1 := mul_le_mul_of_nonneg_left hcs
      (div_nonneg (by linarith : 0 ≤ L - L' + 1) hL1_pos.le)
    rw [show (L - L' + 1) / (L' - 1) * (2 * (L' - 1) / (2 * L - L')) =
        1 - (L' - 2) / (2 * L - L') by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hL1_pos.ne' h2L_pos.ne'), sub_mul, one_mul,
        div_mul_eq_mul_div, mul_div_assoc (L' - 2),
        mul_div_cancel_right₀ (L' - 1) h2L_pos.ne']; ring] at hstep1
    have hstep3 := div_le_div_of_nonneg_left (by linarith : 0 ≤ L' - 2) hL_pos
      (by linarith : L ≤ 2 * L - L')
    rw [← div_mul_eq_mul_div]; linarith
  · rw [hmin]
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (L - L' + 1) / (L' - 1) + 1 / 2)
    rw [show ((L - L' + 1) / (L' - 1) + 1 / 2) * (2 * (L' - 1) / (2 * L - L')) =
        1 + 1 / (2 * L - L') by
      rw [show (L - L' + 1) / (L' - 1) + 1 / 2 = (2 * (L - L' + 1) + (L' - 1)) / (2 * (L' - 1))
        by rw [div_add_div _ _ hL1_pos.ne' two_ne_zero]; ring, div_mul_div_comm,
        div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hL1_pos.ne') h2L_pos.ne'),
        add_mul (1 : ℝ), one_mul, one_div_mul_eq_div, mul_div_cancel_right₀ _ h2L_pos.ne']; ring]
      at hmul
    have hid : (L - L' + 1) * ΔH / (L' - 1) =
        (1 - (L / 2 * ΔH) / L) + ((L - L' + 1) / (L' - 1) + 1 / 2) * ΔH - 1 := by
      have hterm : ((L - L' + 1) / (L' - 1) + 1 / 2) * ΔH * (L' - 1) =
          (L - L' + 1) * ΔH + 1 / 2 * ΔH * (L' - 1) := by
        rw [add_mul, add_mul, mul_right_comm ((L - L' + 1) / (L' - 1)) ΔH (L' - 1),
          div_mul_cancel₀ _ hL1_pos.ne']
      rw [show L / 2 * ΔH / L = ΔH / 2 by rw [div_eq_iff hL_pos.ne']; ring,
        div_eq_iff hL1_pos.ne', sub_mul ((1 - ΔH / 2) + _) 1 (L' - 1),
        add_mul (1 - ΔH / 2), hterm]; simp only [div_eq_mul_inv]; ring
    linarith [show (0 : ℝ) ≤ 1 / (2 * L - L') by positivity]
private lemma psiDTC_ratio_ge_bound_two {L L' : ℕ} (hKL : 2 ≤ L') (hLL : L' ≤ L) :
    1 - pDTC L 2 L' / L ≤ psiDTC L 2 L' / (1 + ((L : ℝ) - L' + 2) * fDTC L (2 - 1) (L' - 1)) := by
  have hLL' : (L' : ℝ) ≤ L := by exact_mod_cast hLL
  have hw2 : ∀ ℓ ∈ Finset.Icc 1 (L' - 1),
      wDTC L 2 L' ℓ = ((L : ℝ) - L' + 1) / ((L : ℝ) - L' + ℓ) := fun ℓ hℓ ↦ by
    have hℓ_le := (Finset.mem_Icc.1 hℓ).2
    simpa [wDTC, aDTC] using wGen_eq_ratio_of_step (a := aDTC L) (b := bDTC L) (g := fDTC L 1)
      (L' := L') (Finset.mem_Icc.1 hℓ).1
      (fun m hm1 _ ↦ by
        dsimp [aDTC]; have : (1 : ℝ) ≤ m := (by exact_mod_cast hm1)
        exact (by linarith : (0 : ℝ) < (L : ℝ) - L' + m).ne')
      (fun m hm1 hm2 ↦ by
        dsimp [aDTC, bDTC]; simp only [fDTC_one]
        rw [Nat.cast_sub (by omega : m ≤ L'), Nat.cast_sub (by omega : 1 ≤ L' - m),
          Nat.cast_sub (by omega : m ≤ L'), Nat.cast_one]
        have : (1 : ℝ) ≤ m := (by exact_mod_cast hm1)
        have hm2' : ((m + 2 : ℕ) : ℝ) ≤ L' := (by exact_mod_cast (show m + 2 ≤ L' by omega))
        push_cast at hm2'; have hd1 : (L : ℝ) - ((L' : ℝ) - m - 1) + 1 ≠ 0 := by linarith
        rw [show 1 + ((L : ℝ) - L' + m + 2) * (((L' : ℝ) - m - 1 - 1) /
            ((L : ℝ) - ((L' : ℝ) - m - 1) + 1)) = (L' : ℝ) - m - 1 by
          rw [show (L : ℝ) - L' + m + 2 = (L : ℝ) - ((L' : ℝ) - m - 1) + 1 by ring,
            mul_div_cancel₀ _ hd1]; ring, ← mul_div_assoc, div_div,
          mul_comm ((L : ℝ) - ((L' : ℝ) - m) + 1), ← div_div,
          mul_div_cancel_right₀ _ (by linarith), Nat.cast_add, Nat.cast_one]; congr 1; ring)
  set ΔH := (harmonic (L - 1) : ℝ) - (harmonic (L - L') : ℝ)
  have hcs : 2 * ((L' : ℝ) - 1) / (2 * (L : ℝ) - L') ≤ ΔH := by
    dsimp only [ΔH]; rw [harmonic_diff_eq_sum_Icc (by omega) hLL]
    have hcs_raw := cauchy_schwarz_sum_inv (Finset.Icc 1 (L' - 1)) (fun ℓ ↦ (L : ℝ) - L' + ℓ)
      fun ℓ hℓ ↦ by
        have : (1 : ℝ) ≤ ℓ := (by exact_mod_cast (show 1 ≤ ℓ by exact (Finset.mem_Icc.1 hℓ).1))
        linarith
    have harith := sum_Icc_arith ((L : ℝ) - L') (L' - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ L'), Nat.cast_one] at harith
    rw [show ((Finset.Icc 1 (L' - 1)).card : ℝ) = (L' : ℝ) - 1 by
      rw [Nat.card_Icc, add_tsub_cancel_right, Nat.cast_sub (by omega : 1 ≤ L'), Nat.cast_one],
      harith] at hcs_raw
    have h2 : (2 : ℝ) ≤ L' := by exact_mod_cast hKL
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (L : ℝ) - L')]; by_contra hlt; push Not at hlt
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < (L' : ℝ) - 1)]
  rw [show psiDTC L 2 L' = ((L : ℝ) - L' + 1) * ΔH by
    rw [psiDTC_def, show L' - 2 + 1 = L' - 1 by omega, Finset.sum_congr rfl hw2]
    simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum]; dsimp only [ΔH]
    rw [harmonic_diff_eq_sum_Icc (by omega) hLL],
    show 1 + ((L : ℝ) - L' + 2) * fDTC L (2 - 1) (L' - 1) = (L' : ℝ) - 1 by
      simp only [Nat.reduceSubDiff, fDTC_one]; rw [Nat.cast_sub (by omega : 1 ≤ L'), Nat.cast_one]
      field_simp [show (L : ℝ) - ((L' : ℝ) - 1) + 1 ≠ 0 by linarith]; ring]
  unfold pDTC; push_cast
  exact dtc_two_alg (by exact_mod_cast hKL) hLL' (by exact_mod_cast (by omega : 0 < L)) hcs
private lemma mul_div_sub_le_of_min {L K L' ΔH₀ ΔH₁ : ℝ}
    (hK : 1 < K) (hL : 0 < L) (hΔH : ΔH₀ ≤ ΔH₁)
    (hK1_sub : 0 < K - 1 - ΔH₁) (hp_lt : min (L' - K) (L / (K - 1) * ΔH₀) < L) :
    L / K * (K - 1 - ΔH₁) *
      (min (L' - K) (L / (K - 1) * ΔH₀) / (L - min (L' - K) (L / (K - 1) * ΔH₀))) ≤
    L / K * ΔH₁ := by
  have hK1_pos : 0 < K - 1 := (by linarith)
  have hdiv_eq : L / (K - 1) * ΔH₀ = (L * ΔH₀) / (K - 1) := by ring
  rcases le_total (L' - K) (L / (K - 1) * ΔH₀) with h2b | h2a
  · rw [min_eq_left h2b] at hp_lt ⊢
    have h2b' : (K - 1) * (L' - K) ≤ L * ΔH₁ := by
      have := (le_div_iff₀ hK1_pos).1 (hdiv_eq ▸ h2b)
      have := mul_le_mul_of_nonneg_left hΔH hL.le; linarith
    have hfrac_le : (L' - K) / (L - (L' - K)) ≤ ΔH₁ / (K - 1 - ΔH₁) := by
      rw [div_le_div_iff₀ (by linarith) hK1_sub]; nlinarith only [h2b']
    have hmul := mul_le_mul_of_nonneg_left hfrac_le
      (mul_nonneg (div_nonneg hL.le (by linarith : 0 ≤ K)) hK1_sub.le)
    refine hmul.trans_eq ?_
    rw [mul_assoc, mul_div_cancel₀ _ hK1_sub.ne']
  · rw [min_eq_right h2a] at hp_lt ⊢
    have hΔH₀_lt : ΔH₀ < K - 1 :=
      lt_of_mul_lt_mul_left ((div_lt_iff₀ hK1_pos).1 (hdiv_eq ▸ hp_lt)) hL.le
    rw [show (L / (K - 1) * ΔH₀) / (L - L / (K - 1) * ΔH₀) = ΔH₀ / (K - 1 - ΔH₀) by
      rw [div_eq_div_iff (by linarith) (by linarith)]
      linear_combination ΔH₀ * div_mul_cancel₀ L hK1_pos.ne']
    have hinner : (K - 1 - ΔH₁) * (ΔH₀ / (K - 1 - ΔH₀)) ≤ ΔH₁ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith only [hΔH, hK1_pos]
    have := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ L / K)
    linarith [show L / K * (K - 1 - ΔH₁) * (ΔH₀ / (K - 1 - ΔH₀)) =
      L / K * ((K - 1 - ΔH₁) * (ΔH₀ / (K - 1 - ΔH₀))) by ring]
private lemma dtc_case1_alg {L K L' p_prev B : ℝ} (hK : 3 ≤ K) (hLL' : L' ≤ L)
    (hLK : 0 < L' - K) (hp_nn : 0 ≤ p_prev) (hp_le : p_prev ≤ L' - K) (hB_le : B ≤ K - 1) :
    B * (p_prev / (L - p_prev)) ≤ L' - K := by
  have hfrac_nn : 0 ≤ p_prev / (L - p_prev) := div_nonneg hp_nn (by linarith)
  have hfrac_le : p_prev / (L - p_prev) ≤ (L' - K) / (L - L' + K) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hp_le, hp_nn, hLL', hK]
  have hquad : (K - 1) * ((L' - K) / (L - L' + K)) ≤ L' - K := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith only [hLK, hLL', hK]
  have := mul_le_mul_of_nonneg_right hB_le hfrac_nn
  have := mul_le_mul_of_nonneg_left hfrac_le (by linarith : 0 ≤ K - 1); linarith
private lemma fDTC_B_le_pDTC {L K L' : ℕ} {f : ℝ} (hK3 : 3 ≤ K) (hKL : K < L') (hLL : L' ≤ L)
    (hf_nn : 0 ≤ f)
    (hf_le : f ≤ pDTC L (K - 1) (L' - 1) / ((L : ℝ) - pDTC L (K - 1) (L' - 1))) :
    f * ((L : ℝ) - ((L : ℝ) - L' + 2) * pDTC L K L' +
      ((L : ℝ) - L' + 1) * pDTC L K (L' - 1)) ≤ pDTC L K L' := by
  set B := (L : ℝ) - ((L : ℝ) - L' + 2) * pDTC L K L' + ((L : ℝ) - L' + 1) * pDTC L K (L' - 1)
  by_cases hB : B ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hf_nn hB).trans (pDTC_nonneg (by omega) hKL.le)
  · push Not at hB
    suffices hkey : B * (pDTC L (K - 1) (L' - 1) /
      ((L : ℝ) - pDTC L (K - 1) (L' - 1))) ≤ pDTC L K L' by
      rw [mul_comm] at hkey; exact (mul_le_mul_of_nonneg_right hf_le hB.le).trans hkey
    have hLL' : (L' : ℝ) ≤ L := by exact_mod_cast hLL
    have hK_ge3 : (3 : ℝ) ≤ K := by exact_mod_cast hK3
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hLK_pos : (0 : ℝ) < (L' : ℝ) - K := by
      have hlt : (K : ℝ) < L' := (by exact_mod_cast hKL); linarith
    have hp_lt := pDTC_lt_L (L := L) (K := K - 1) (L' := L' - 1) (by omega) (by omega)
    have hp_prev_nn :=
      pDTC_nonneg (L := L) (K := K - 1) (L' := L' - 1) (by omega) (by omega)
    rcases le_total ((L' : ℝ) - K)
      ((L : ℝ) / K * ((harmonic (L - 1) : ℝ) - (harmonic (L - L') : ℝ))) with hcase1 | hcase2
    · have hp_cur : pDTC L K L' = (L' : ℝ) - K := min_eq_left hcase1
      have hp_prevK : pDTC L K (L' - 1) ≤ (L' : ℝ) - 1 - K := by
        have h : pDTC L K (L' - 1) ≤ ((L' - 1 : ℕ) : ℝ) - K := min_le_left _ _
        rw [Nat.cast_sub (by omega : 1 ≤ L'), Nat.cast_one] at h; exact h
      have hp_prevKm1 : pDTC L (K - 1) (L' - 1) ≤ (L' : ℝ) - K := by
        have h : pDTC L (K - 1) (L' - 1) ≤ ((L' - 1 : ℕ) : ℝ) - ((K - 1 : ℕ) : ℝ) := min_le_left _ _
        rw [Nat.cast_sub (by omega : 1 ≤ L'), Nat.cast_sub (by omega : 1 ≤ K)] at h; linarith
      have hB_le : B ≤ (K : ℝ) - 1 := by
        have := mul_le_mul_of_nonneg_left hp_prevK (by linarith : (0 : ℝ) ≤ (L : ℝ) - L' + 1)
        dsimp only [B]; rw [hp_cur]; linarith
      rw [hp_cur]; exact dtc_case1_alg hK_ge3 hLL' hLK_pos hp_prev_nn hp_prevKm1 hB_le
    · set ΔH₁ := (harmonic (L - 1) : ℝ) - (harmonic (L - L') : ℝ)
      set ΔH₀ := (harmonic (L - 1) : ℝ) - (harmonic (L - L' + 1) : ℝ)
      have hp_cur : pDTC L K L' = (L : ℝ) / K * ΔH₁ := min_eq_right hcase2
      have hp_prevK : pDTC L K (L' - 1) ≤ (L : ℝ) / K * ΔH₀ := by
        have h : pDTC L K (L' - 1) ≤
            (L : ℝ) / K * ((harmonic (L - 1) : ℝ) - (harmonic (L - (L' - 1)) : ℝ)) :=
          min_le_right _ _
        rwa [show L - (L' - 1) = L - L' + 1 by omega] at h
      have hharm : ΔH₀ = ΔH₁ - ((L : ℝ) - L' + 1)⁻¹ := by
        dsimp only [ΔH₀, ΔH₁]
        rw [show L - L' + 1 = (L - L') + 1 by omega, harmonic_succ, Rat.cast_add, Rat.cast_inv,
          Rat.cast_natCast, Nat.cast_add, Nat.cast_sub hLL, Nat.cast_one]; ring
      have hB_le : B ≤ (L : ℝ) / K * ((K : ℝ) - 1 - ΔH₁) := by
        have := mul_le_mul_of_nonneg_left hp_prevK (by linarith : (0 : ℝ) ≤ (L : ℝ) - L' + 1)
        have hid : (L : ℝ) - ((L : ℝ) - L' + 2) * ((L : ℝ) / K * ΔH₁) +
            ((L : ℝ) - L' + 1) * ((L : ℝ) / K * ΔH₀) = (L : ℝ) / K * ((K : ℝ) - 1 - ΔH₁) := by
          rw [hharm]; field_simp [show (K : ℝ) ≠ 0 by linarith, show (L : ℝ) - L' + 1 ≠ 0
            by linarith]; ring
        dsimp only [B] at *; rw [hp_cur] at *; linarith
      have hK1_sub_pos : 0 < (K : ℝ) - 1 - ΔH₁ := by
        by_contra hle; push Not at hle
        linarith [hB_le.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)]
      have hp_prev_eq : pDTC L (K - 1) (L' - 1) = min ((L' : ℝ) - K)
        ((L : ℝ) / ((K : ℝ) - 1) * ΔH₀) := by
        unfold pDTC
        rw [Nat.cast_sub (by omega : 1 ≤ L'), Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one,
          show L - (L' - 1) = L - L' + 1 by omega]; congr 1; ring
      have hden_nn : 0 ≤ (L : ℝ) - pDTC L (K - 1) (L' - 1) := by linarith [hp_lt]
      rw [hp_prev_eq] at hp_lt
      have hmul := (mul_le_mul_of_nonneg_right hB_le
        (div_nonneg hp_prev_nn hden_nn)).trans_eq (by rw [hp_prev_eq])
      rw [hp_cur]; exact hmul.trans (mul_div_sub_le_of_min (by linarith) hL_pos
        (by linarith [(by positivity : (0 : ℝ) ≤ ((L : ℝ) - L' + 1)⁻¹)]) hK1_sub_pos hp_lt)
private lemma psiDTC_ratio_ge_bound_step {L K L' : ℕ} (hK3 : 3 ≤ K) (hKL : K < L') (hLL : L' ≤ L)
    (ih1 : 1 - pDTC L K (L' - 1) / L ≤ psiDTC L K (L' - 1) /
      (1 + ((L : ℝ) - ((L' - 1 : ℕ) : ℝ) + 2) * fDTC L (K - 1) ((L' - 1) - 1)))
    (ih2 : 1 - pDTC L (K - 1) (L' - 1) / L ≤ psiDTC L (K - 1) (L' - 1) /
      (1 + ((L : ℝ) - ((L' - 1 : ℕ) : ℝ) + 2) * fDTC L ((K - 1) - 1) ((L' - 1) - 1))) :
    1 - pDTC L K L' / L ≤ psiDTC L K L' / (1 + ((L : ℝ) - L' + 2) * fDTC L (K - 1) (L' - 1)) := by
  have hK : 2 ≤ K := (by omega); have hLL' : (L' : ℝ) ≤ L := by exact_mod_cast hLL
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hden_eq : 1 + ((L : ℝ) - ((L' - 1 : ℕ) : ℝ) + 2) * fDTC L (K - 1) ((L' - 1) - 1) =
      1 + ((L : ℝ) - L' + 3) * fDTC L (K - 1) (L' - 2) := by
    rw [Nat.cast_sub (by omega : 1 ≤ L'), Nat.cast_one, show (L' - 1) - 1 = L' - 2 by omega]; ring
  have hden_prev : 0 < 1 + ((L : ℝ) - L' + 3) * fDTC L (K - 1) (L' - 2) :=
    hden_eq ▸ one_add_mul_fDTC_pos (L := L) hK (by omega : K ≤ L' - 1) (by omega)
  have hpsi_prev_ge : (1 + ((L : ℝ) - L' + 3) * fDTC L (K - 1) (L' - 2)) *
      (1 - pDTC L K (L' - 1) / L) ≤ psiDTC L K (L' - 1) := by
    rw [hden_eq] at ih1; rw [mul_comm]; exact (le_div_iff₀ hden_prev).1 ih1
  have hrec := psiDTC_recurrence (L := L) hK3 hKL
  have hpsi_ge : 1 + ((L : ℝ) - L' + 1) * fDTC L (K - 1) (L' - 1) *
      (1 - pDTC L K (L' - 1) / L) ≤ psiDTC L K L' := by
    have hmul := mul_le_mul_of_nonneg_left hpsi_prev_ge (div_nonneg (mul_nonneg
      (by linarith : (0 : ℝ) ≤ (L : ℝ) - L' + 1)
      (fDTC_nonneg (L := L) (K := K - 1) (L' := L' - 1) (by omega) (by omega) (by omega)))
      hden_prev.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hden_prev.ne'] at hmul; linarith
  have hf_prev_le : fDTC L (K - 1) (L' - 1) ≤
      pDTC L (K - 1) (L' - 1) / ((L : ℝ) - pDTC L (K - 1) (L' - 1)) := by
    rw [show fDTC L (K - 1) (L' - 1) =
        -1 + (1 + ((L : ℝ) - ((L' - 1 : ℕ) : ℝ) + 2) * fDTC L ((K - 1) - 1) ((L' - 1) - 1)) /
          psiDTC L (K - 1) (L' - 1) by
      conv_lhs => rw [show K - 1 = (K - 3) + 2 by omega, fDTC_succ_succ]
      simp only [show (K - 3) + 1 = (K - 1) - 1 by omega, show (K - 3) + 2 = K - 1 by omega]]
    exact neg_one_add_div_le_of_ge_div hL_pos
      (pDTC_lt_L (L := L) (K := K - 1) (L' := L' - 1) (by omega) (by omega)) ih2
  refine (le_div_iff₀ (one_add_mul_fDTC_pos hK hKL.le hLL)).2 ?_
  have hfB_le := fDTC_B_le_pDTC hK3 hKL hLL
    (fDTC_nonneg (L := L) (K := K - 1) (L' := L' - 1) (by omega) (by omega) (by omega)) hf_prev_le
  have hdiff_nn : 0 ≤ (pDTC L K L' - fDTC L (K - 1) (L' - 1) * ((L : ℝ) -
    ((L : ℝ) - L' + 2) * pDTC L K L' +
      ((L : ℝ) - L' + 1) * pDTC L K (L' - 1))) / L := div_nonneg (by linarith) hL_pos.le
  linarith [show (1 + ((L : ℝ) - L' + 1) * fDTC L (K - 1) (L' - 1) * (1 - pDTC L K (L' - 1) / L)) -
      (1 - pDTC L K L' / L) * (1 + ((L : ℝ) - L' + 2) * fDTC L (K - 1) (L' - 1)) =
    (pDTC L K L' - fDTC L (K - 1) (L' - 1) * ((L : ℝ) - ((L : ℝ) - L' + 2) * pDTC L K L' +
      ((L : ℝ) - L' + 1) * pDTC L K (L' - 1))) / L by field_simp [hL_pos.ne']; ring]
private lemma psiDTC_ratio_ge_bound :
    ∀ N L K L', K + L' = N → 2 ≤ K → K ≤ L' → L' ≤ L →
      1 - pDTC L K L' / L ≤ psiDTC L K L' / (1 + ((L : ℝ) - L' + 2) * fDTC L (K - 1) (L' - 1)) := by
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
    intro L K L' hN hK hKL hLL; by_cases hK2 : K = 2
    · subst hK2; exact psiDTC_ratio_ge_bound_two hKL hLL
    · by_cases hKL_eq : K = L'
      · subst hKL_eq; rw [psiDTC_diag, fDTC_diag (by omega : 1 ≤ K - 1) (by omega : K - 1 ≤ L),
          mul_zero, add_zero, div_one]; unfold pDTC; rw [sub_self, min_eq_left
          (mul_nonneg (by positivity) (sub_nonneg.2 (harmonic_mono (by omega))))]; simp
      · exact psiDTC_ratio_ge_bound_step (by omega) (by omega) hLL
          (ih (K + (L' - 1)) (by omega) L K (L' - 1) (by omega) hK (by omega) (by omega))
          (ih ((K - 1) + (L' - 1)) (by omega) L (K - 1) (L' - 1) (by omega) (by omega) (by omega)
            (by omega))

/-- Harmonic-number upper bound on `f_dtc(K, L')`. -/
theorem fDTC_le_harmonic_bound {L K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hLL : L' ≤ L) :
    let p := min ((L' : ℝ) - K) ((L : ℝ) / K * ((harmonic (L - 1) : ℝ) - (harmonic (L - L') : ℝ)))
    fDTC L K L' ≤ p / ((L : ℝ) - p) := by
  intro p; change fDTC L K L' ≤ pDTC L K L' / ((L : ℝ) - pDTC L K L'); have hf_eq :
      fDTC L K L' = -1 + (1 + ((L : ℝ) - L' + 2) * fDTC L (K - 1) (L' - 1)) / psiDTC L K L' := by
    conv_lhs => rw [show K = (K - 2) + 2 by omega, fDTC_succ_succ]
    simp only [show (K - 2) + 1 = K - 1 by omega, show (K - 2) + 2 = K by omega]
  rw [hf_eq]; exact neg_one_add_div_le_of_ge_div
    (by exact_mod_cast (by omega : 0 < L)) (pDTC_lt_L (by omega) hLL)
    (psiDTC_ratio_ge_bound (K + L') L K L' rfl hK hKL hLL)

/-- Top-level (`L' = L`) harmonic-number bound on `f_dtc(K, L)` for `H_{L-1} < K ≤ L`. -/
theorem fDTC_top_le_harmonic_bound {L K : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L)
    (hHK : (harmonic (L - 1) : ℝ) < K) :
    fDTC L K L ≤ (harmonic (L - 1) : ℝ) / ((K : ℝ) - (harmonic (L - 1) : ℝ)) := by
  by_cases hK1 : K = 1
  · subst hK1; by_cases hL1 : L = 1
    · subst hL1; simp [fDTC_one_one]
    · have := one_le_harmonic_of_pos (n := L - 1) (by omega); norm_num at hHK; linarith
  · have hbase := fDTC_le_harmonic_bound (L := L) (by omega : 2 ≤ K) hKL le_rfl
    dsimp only at hbase; rw [Nat.sub_self, harmonic_zero, Rat.cast_zero, sub_zero] at hbase
    set p := min ((L : ℝ) - K) ((L : ℝ) / K * (harmonic (L - 1) : ℝ))
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hKL' : (K : ℝ) ≤ L := by exact_mod_cast hKL
    have hH_nn : 0 ≤ (harmonic (L - 1) : ℝ) := by rw [harmonic_eq_sum_Icc, Rat.cast_sum]; positivity
    have hp_nn : 0 ≤ p := le_min (by linarith) (by positivity)
    have hp_le : p ≤ (L : ℝ) / K * (harmonic (L - 1) : ℝ) := min_le_right _ _
    have hy_lt : (L : ℝ) / K * (harmonic (L - 1) : ℝ) < L := by
      have hmul := mul_lt_mul_of_pos_left hHK (by positivity : (0 : ℝ) < (L : ℝ) / K)
      rwa [div_mul_cancel₀ _ hK_pos.ne'] at hmul
    refine hbase.trans (le_trans (b := ((L : ℝ) / K * (harmonic (L - 1) : ℝ)) /
        ((L : ℝ) - (L : ℝ) / K * (harmonic (L - 1) : ℝ)))
      (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith) ?_)
    field_simp [hK_pos.ne', show (K : ℝ) - (harmonic (L - 1) : ℝ) ≠ 0 by linarith]; exact le_rfl

/-- Logarithmic upper bound `H_{L-1} ≤ log(L - 1) + 1` for `2 ≤ L`. -/
theorem harmonic_pred_le_log_add_one {L : ℕ} (hL : 2 ≤ L) :
    (harmonic (L - 1) : ℝ) ≤ Real.log ((L : ℝ) - 1) + 1 := by
  have h := harmonic_le_one_add_log (L - 1)
  rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at h; linarith

end DTCScheme

end Papers.arxiv_2602_20126
