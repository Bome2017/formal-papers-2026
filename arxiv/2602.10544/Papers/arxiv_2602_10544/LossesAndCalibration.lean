module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuyang Zhang, Zhen Luo, Chuqiao Gu,
   Jianming Ma, Yebo Cao, Wangming Yuan, Yinzhi Jin, "Bridging the Compression-Precision
   Paradox: A Hybrid Architecture for Clinical EEG Report Generation with Guaranteed Measurement
   Accuracy", arXiv:2602.10544 (v1), https://arxiv.org/abs/2602.10544v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.ConformalPrediction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pinball Loss, 1D Earth Mover's Distance, Conformal Calibration, and Welch PSD

Mathematical formalization of Section 4.6 (`eq:pinball`, `eq:emd`, `eq:conformal`, and
`eq:welch`) of *Bridging the Compression-Precision Paradox: A Hybrid Architecture for Clinical EEG
Report Generation with Guaranteed Measurement Accuracy* (`arXiv:2602.10544v1`):

- Pinball quantile loss: nonnegativity, strict zero characterization,
  reflection symmetry, and median-quantile $L^1$ identity.
- 1D Earth Mover's Distance (Wasserstein-1) loss: exact equivalence between
  cumulative-distribution $L^1$ discrepancy and expected absolute bin distance
  $\sum_{i} |i - j| p_i$, plus unique minimum at the ground-truth bin.
- Conformalized quantile calibration: finite-sample $1 - \alpha$
  marginal coverage guarantee derived via `Statistics.weighted_conformal_coverage_real_ge`.
- Welch power spectral density: nonnegativity, quadratic amplitude scaling,
  and discrete Parseval energy conservation.

## Main declarations (`Papers.arxiv_2602_10544.*`)

- `pinballTerm`, `pinballLoss`, `pinballTerm_nonneg`, `pinballTerm_eq_zero_iff`,
  `pinballTerm_symm`, `pinballTerm_half`: pinball loss definitions and properties.
- `cdfPrefix`, `oneHotCdf`, `emdLoss`, `emdLoss_nonneg`, `emdLoss_eq_expected_abs_diff`,
  `emdLoss_eq_zero_iff`: 1D cumulative EMD loss and Wasserstein-1 identity.
- `conformalizedQuantile`, `conformalized_quantile_coverage_ge`: conformalized quantile
  adjustment and finite-sample coverage guarantee.
- `dftCoeff`, `welchPSD`, `welchPSD_nonneg`, `welchPSD_smul`, `sum_welchPSD_eq_parseval`:
  Welch PSD estimator and discrete Parseval identity.

## Source correspondence

- `\label{eq:pinball}` (`sections/4_6_Formalization.tex:20-22`): `pinballTerm`, `pinballLoss`,
  `pinballTerm_nonneg`, `pinballTerm_eq_zero_iff`, `pinballTerm_symm`, `pinballTerm_half`.
- `\label{eq:emd}` (`sections/4_6_Formalization.tex:25-27`): `cdfPrefix`, `oneHotCdf`, `emdLoss`,
  `emdLoss_nonneg`, `emdLoss_eq_expected_abs_diff`, `emdLoss_eq_zero_iff`.
- `\label{eq:conformal}` (`sections/4_6_Formalization.tex:32-34`): `conformalizedQuantile`,
  `conformalized_quantile_coverage_ge`.
- `\label{eq:welch}` (`sections/4_6_Formalization.tex:37-39`): `dftCoeff`, `welchPSD`,
  `welchPSD_nonneg`, `welchPSD_smul`, `sum_welchPSD_eq_parseval`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Statistics

namespace Papers.arxiv_2602_10544

/-! ### Section 4.6 Eq. (4): Quantile Pinball Loss -/

/-- Scalar quantile pinball loss $\rho_\alpha(u) = u(\alpha - \mathbb{I}[u < 0])$. -/
noncomputable def pinballTerm (α u : ℝ) : ℝ :=
  u * (α - if u < 0 then 1 else 0)

lemma pinballTerm_def (α u : ℝ) :
    pinballTerm α u = u * (α - if u < 0 then 1 else 0) := rfl

/-- Multi-horizon, multi-quantile pinball loss
$\mathcal{L}_{\mathrm{pinball}} = \sum_{h=1}^H \sum_{k=1}^K \rho_{\alpha_k}(y_{h,k} - q_{h,k})$. -/
noncomputable def pinballLoss {H K : ℕ} (y q : Matrix (Fin H) (Fin K) ℝ) (α : Fin K → ℝ) : ℝ :=
  ∑ h : Fin H, ∑ k : Fin K, pinballTerm (α k) (y h k - q h k)

/-- For $\alpha \in [0, 1]$, the pinball loss $\rho_\alpha(u)$ is nonnegative for every $u$. -/
theorem pinballTerm_nonneg {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (u : ℝ) :
    0 ≤ pinballTerm α u := by
  rw [pinballTerm_def]
  split_ifs with hu
  · exact mul_nonneg_of_nonpos_of_nonpos hu.le (by linarith)
  · push Not at hu
    rw [sub_zero]
    exact mul_nonneg hu hα₀

/-- For $\alpha \in (0, 1)$, $\rho_\alpha(u) = 0$ if and only if $u = 0$. -/
theorem pinballTerm_eq_zero_iff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (u : ℝ) :
    pinballTerm α u = 0 ↔ u = 0 := by
  rw [pinballTerm_def]
  split_ifs with hu
  · simp [hu.ne, sub_eq_zero, hα₁.ne]
  · push Not at hu
    simp [hα₀.ne']

/-- Reflection symmetry $\rho_{1 - \alpha}(-u) = \rho_\alpha(u)$ for all $\alpha, u \in
\mathbb{R}$. -/
theorem pinballTerm_symm (α u : ℝ) :
    pinballTerm (1 - α) (-u) = pinballTerm α u := by
  rw [pinballTerm_def, pinballTerm_def]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hpos : ¬ (-u < 0) := by linarith
    simp [hu, hpos]
    ring
  · simp
  · have hneg : -u < 0 := by linarith
    have hnpos : ¬ (u < 0) := by linarith
    simp [hneg, hnpos]

/-- At the median quantile $\alpha = 1/2$, $\rho_{1/2}(u) = |u| / 2$. -/
theorem pinballTerm_half (u : ℝ) :
    pinballTerm (1 / 2) u = |u| / 2 := by
  rw [pinballTerm_def]
  split_ifs with hu
  · rw [abs_of_neg hu]
    ring
  · push Not at hu
    rw [abs_of_nonneg hu]
    ring

/-! ### Section 4.6 Eq. (5): 1D Earth Mover's Distance Loss -/

/-- Discrete cumulative distribution function $F_{\mathbf{p}}(b) = \sum_{i \le b} p_i$. -/
def cdfPrefix {B : ℕ} (p : Fin B → ℝ) (b : Fin B) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ b), p i

/-- Target cumulative distribution $F_{\mathbf{y}}(b) = \mathbb{I}[b \ge j]$ for ground-truth
bin $j \in \mathrm{Fin}\,B$. -/
def oneHotCdf {B : ℕ} (j b : Fin B) : ℝ :=
  if j ≤ b then 1 else 0

/-- 1D Earth Mover's Distance loss
$\mathcal{L}_{\mathrm{EMD}}(\mathbf{p}, j) = \sum_{b=1}^B |F_{\mathbf{p}}(b) -
F_{\mathbf{y}}(b)|$. -/
noncomputable def emdLoss {B : ℕ} (p : Fin B → ℝ) (j : Fin B) : ℝ :=
  ∑ b : Fin B, |cdfPrefix p b - oneHotCdf j b|

/-- Nonnegativity of `emdLoss`. -/
theorem emdLoss_nonneg {B : ℕ} (p : Fin B → ℝ) (j : Fin B) :
    0 ≤ emdLoss p j :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma card_interval_between {B : ℕ} (i j : Fin B) :
    ((Finset.univ.filter fun b : Fin B ↦ (i ≤ b ∧ b < j) ∨ (j ≤ b ∧ b < i)).card : ℝ) =
      |(i.1 : ℝ) - (j.1 : ℝ)| := by
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · have hset : (Finset.univ.filter fun b : Fin B ↦ (i ≤ b ∧ b < j) ∨ (j ≤ b ∧ b < i)) =
        Finset.Ico i j := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico, Fin.le_def,
        Fin.lt_def]
      omega
    have hijR : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    rw [hset, Fin.card_Ico, Nat.cast_sub hij.le, abs_of_neg (sub_neg.mpr hijR), neg_sub]
  · have hset : (Finset.univ.filter fun b : Fin B ↦ (i ≤ b ∧ b < j) ∨ (j ≤ b ∧ b < i)) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Fin.le_def, Fin.lt_def]
      omega
    rw [hset, Finset.card_empty, Nat.cast_zero, hij, sub_self, abs_zero]
  · have hset : (Finset.univ.filter fun b : Fin B ↦ (i ≤ b ∧ b < j) ∨ (j ≤ b ∧ b < i)) =
        Finset.Ico j i := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico, Fin.le_def,
        Fin.lt_def]
      omega
    have hjiR : (j.1 : ℝ) < (i.1 : ℝ) := Nat.cast_lt.mpr hji
    rw [hset, Fin.card_Ico, Nat.cast_sub hji.le, abs_of_pos (sub_pos.mpr hjiR)]

/-- **1D Wasserstein-1 identity**: for any discrete probability distribution $\mathbf{p}$ on
$\{0, \dots, B-1\}$ ($p_i \ge 0$, $\sum_i p_i = 1$), the cumulative $L^1$ EMD loss equals the
expected absolute bin distance $\sum_{i=0}^{B-1} |i - j|\, p_i$. -/
theorem emdLoss_eq_expected_abs_diff {B : ℕ} {p : Fin B → ℝ}
    (hp₀ : ∀ i : Fin B, 0 ≤ p i) (hp₁ : ∑ i : Fin B, p i = 1) (j : Fin B) :
    emdLoss p j = ∑ i : Fin B, |(i.1 : ℝ) - (j.1 : ℝ)| * p i := by
  rw [emdLoss]
  have hterm : ∀ b : Fin B,
      |cdfPrefix p b - oneHotCdf j b| =
        ∑ i : Fin B, (if (i ≤ b ∧ b < j) ∨ (j ≤ b ∧ b < i) then 1 else 0) * p i := by
    intro b
    by_cases hjb : j ≤ b
    · have hone : oneHotCdf j b = 1 := by
        dsimp [oneHotCdf]
        split_ifs
        rfl
      have hle1 : cdfPrefix p b ≤ 1 := by
        rw [← hp₁, cdfPrefix]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ hp₀ i
      rw [hone, abs_of_nonpos (by linarith), neg_sub, ← hp₁, cdfPrefix]
      have hsplit : ∑ i : Fin B, p i =
          (∑ i ∈ Finset.univ.filter (· ≤ b), p i) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin B ↦ ¬ i ≤ b), p i :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ b) p).symm
      rw [hsplit, add_sub_cancel_left, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcond : ¬ i ≤ b ↔ (i ≤ b ∧ b < j) ∨ (j ≤ b ∧ b < i) := by
        simp only [Fin.le_def, Fin.lt_def] at hjb ⊢
        omega
      split_ifs with h1 h2 h3
      · exact absurd h1 (hcond.mpr h2)
      · exact (zero_mul (p i)).symm
      · rw [← Finset.sum_filter, ← hsplit, hp₁, one_mul]
      · exact absurd (hcond.mp h1) h3
    · have hzero : oneHotCdf j b = 0 := by
        dsimp [oneHotCdf]
        split_ifs
        rfl
      have hge0 : 0 ≤ cdfPrefix p b := Finset.sum_nonneg fun i _ ↦ hp₀ i
      rw [hzero, sub_zero, abs_of_nonneg hge0, cdfPrefix, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcond : i ≤ b ↔ (i ≤ b ∧ b < j) ∨ (j ≤ b ∧ b < i) := by
        simp only [Fin.le_def, Fin.lt_def] at hjb ⊢
        omega
      split_ifs with h1 h2 h3
      · exact (one_mul _).symm
      · exact absurd (hcond.mp h1) h2
      · exact absurd (hcond.mpr h3) h1
      · exact (zero_mul _).symm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_interval_between]

/-- For a probability distribution $\mathbf{p}$ on $\{0, \dots, B-1\}$, $\mathcal{L}_{\mathrm{EMD}}
(\mathbf{p}, j) = 0$ if and only if $\mathbf{p}$ places all mass at bin $j$. -/
theorem emdLoss_eq_zero_iff {B : ℕ} {p : Fin B → ℝ}
    (hp₀ : ∀ i : Fin B, 0 ≤ p i) (hp₁ : ∑ i : Fin B, p i = 1) (j : Fin B) :
    emdLoss p j = 0 ↔ ∀ i : Fin B, p i = if i = j then 1 else 0 := by
  rw [emdLoss_eq_expected_abs_diff hp₀ hp₁ j]
  constructor
  · intro h0
    have hall : ∀ i ∈ Finset.univ, |(i.1 : ℝ) - (j.1 : ℝ)| * p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hp₀ i)).mp h0
    have hother : ∀ i : Fin B, i ≠ j → p i = 0 := by
      intro i hij
      have hi := hall i (Finset.mem_univ i)
      have habs_ne : |(i.1 : ℝ) - (j.1 : ℝ)| ≠ 0 :=
        abs_ne_zero.mpr (sub_ne_zero.mpr ((Nat.cast_injective (R := ℝ)).ne (Fin.val_ne_of_ne hij)))
      exact (mul_eq_zero.mp hi).resolve_left habs_ne
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsum := hp₁
      rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)] at hsum
      have herase : ∑ x ∈ Finset.univ.erase i, p x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ hother x (Finset.ne_of_mem_erase hx)
      linarith
    · simp [hij, hother i hij]
  · intro hp
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hp i]
    split_ifs with hij
    · subst hij; simp
    · simp

/-! ### Section 4.6 Eq. (6): Conformalized Quantile Calibration -/

/-- Conformalized quantile forecast
$\tilde{q}_\alpha(\mathbf{x}) = \hat{q}_\alpha(\mathbf{x}) +
\mathrm{Quantile}_{1-\alpha}(\{r_i(\alpha)\}_{i=1}^n)$
using the finite-sample split-conformal empirical quantile from
`PaperLib.Statistics.Nonparametric.ConformalPrediction`. -/
noncomputable def conformalizedQuantile {n : ℕ} (qHat : ℝ) (r : Fin n → ℝ) (α : ℝ) : ℝ :=
  qHat + Statistics.weightedConformalQuantileReal
    (Statistics.conformalNormWeight fun _ : Fin n ↦ 1)
    (Statistics.conformalTestWeight fun _ : Fin n ↦ 1) r (1 - α)

/-- **Split-conformal quantile coverage guarantee**: for exchangeable calibration and test pairs
$(X_0, Y_0), \dots, (X_n, Y_n)$ with conformity residuals $S_j(\omega) = Y_j(\omega) -
\hat{q}_\alpha(X_j(\omega))$ and $(n + 1)(1 - \alpha) \le n$, the conformalized upper quantile
$\tilde{q}_\alpha(X_n)$ covers $Y_n$ with probability at least $1 - \alpha$. -/
theorem conformalized_quantile_coverage_ge {n : ℕ} {Ω X : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (qHat : X → ℝ)
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hcalib : 1 - α ≤ (n : ℝ) / ((n : ℝ) + 1))
    (hS : ∀ j : Fin (n + 1), Measurable fun ω ↦ YObs j ω - qHat (XObs j ω))
    (hexch : ∀ i : Fin n,
      Statistics.swappedJointScoreLaw P (fun j ω ↦ YObs j ω - qHat (XObs j ω)) i =
        Statistics.jointScoreLaw P (fun j ω ↦ YObs j ω - qHat (XObs j ω))) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ≤
      conformalizedQuantile (qHat (XObs (Fin.last n) ω))
        (fun i : Fin n ↦ YObs i.castSucc ω - qHat (XObs i.castSucc ω)) α} := by
  let S : Fin (n + 1) → Ω → ℝ := fun j ω ↦ YObs j ω - qHat (XObs j ω)
  have hw0 : ∀ _ : Fin n, 0 ≤ (1 : ℝ) := fun _ ↦ zero_le_one
  have hsumCalib : ∑ i : Fin n, Statistics.conformalNormWeight (fun _ : Fin n ↦ (1 : ℝ)) i =
      (n : ℝ) / ((n : ℝ) + 1) := by
    simp [Statistics.conformalNormWeight_const_one, div_eq_mul_inv]
  have hcov := Statistics.weighted_conformal_coverage_real_ge P hα
    (Statistics.conformalNormWeight_nonneg hw0)
    (Statistics.conformalNormWeight_le_conformalTestWeight hw0 fun _ ↦ le_rfl)
    (Statistics.sum_conformalNormWeight_add_test_eq_one hw0)
    (hcalib.trans_eq hsumCalib.symm) hS
  have hzero : ∑ i : Fin n, Statistics.conformalNormWeight (fun _ : Fin n ↦ (1 : ℝ)) i *
      ProbabilityTheory.probTvDist (Statistics.swappedJointScoreLaw P S i)
        (Statistics.jointScoreLaw P S) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [hexch i, ProbabilityTheory.probTvDist_self, mul_zero]
  rw [hzero, sub_zero] at hcov
  have hev : {ω | S (Fin.last n) ω ≤ Statistics.weightedConformalQuantileReal
        (Statistics.conformalNormWeight fun _ : Fin n ↦ 1)
        (Statistics.conformalTestWeight fun _ : Fin n ↦ 1)
        (fun i : Fin n ↦ S i.castSucc ω) (1 - α)} =
      {ω | YObs (Fin.last n) ω ≤ conformalizedQuantile (qHat (XObs (Fin.last n) ω))
        (fun i : Fin n ↦ YObs i.castSucc ω - qHat (XObs i.castSucc ω)) α} := by
    ext ω
    simp only [Set.mem_ofPred_eq, S, conformalizedQuantile]
    exact sub_le_iff_le_add'
  rwa [hev] at hcov

/-! ### Section 4.6 Eq. (7): Welch Power Spectral Density -/

/-- $N$-point Discrete Fourier Transform coefficient
$\mathrm{DFT}\{x\}(k) = \sum_{n=0}^{N-1} x_n \exp(-2\pi i n k / N)$. -/
noncomputable def dftCoeff {N : ℕ} (x : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ n : Fin N, x n * Complex.exp (-2 * Real.pi * Complex.I * ((n.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ))

/-- Welch power spectral density estimate
$\hat{S}_{xx}(k) = \frac{1}{U} \sum_{u=0}^{U-1} |\mathrm{DFT}\{w \cdot x_u\}(k)|^2$. -/
noncomputable def welchPSD {U N : ℕ} (segments : Fin U → Fin N → ℝ)
    (window : Fin N → ℝ) (k : Fin N) : ℝ :=
  ((U : ℝ))⁻¹ * ∑ u : Fin U,
    Complex.normSq (dftCoeff (fun n ↦ ((window n * segments u n : ℝ) : ℂ)) k)

/-- Welch power spectral density is nonnegative at every frequency bin $k$. -/
theorem welchPSD_nonneg {U N : ℕ} (segments : Fin U → Fin N → ℝ)
    (window : Fin N → ℝ) (k : Fin N) :
    0 ≤ welchPSD segments window k :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg U))
    (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

/-- Scaling the input segments by $c \in \mathbb{R}$ scales the Welch PSD by $c^2$. -/
theorem welchPSD_smul {U N : ℕ} (c : ℝ) (segments : Fin U → Fin N → ℝ)
    (window : Fin N → ℝ) (k : Fin N) :
    welchPSD (fun u n ↦ c * segments u n) window k = c ^ 2 * welchPSD segments window k := by
  simp only [welchPSD, dftCoeff]
  have hdft : ∀ u : Fin U,
      (∑ n : Fin N, ((window n * (c * segments u n) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ))) =
      (c : ℂ) * ∑ n : Fin N, ((window n * segments u n : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) := by
    intro u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast
    ring
  simp_rw [hdft, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
  ring

private lemma sum_dft_root_unity {N : ℕ} (hN : 0 < N) (m n : Fin N) :
    (∑ k : Fin N,
      Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) *
        starRingEnd ℂ
          (Complex.exp (-2 * Real.pi * Complex.I * ((n.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)))) =
      if m = n then (N : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n.1 : ℂ) - (m.1 : ℂ)) / (N : ℂ))
  have hterm : ∀ k : Fin N,
      Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) *
        starRingEnd ℂ
          (Complex.exp (-2 * Real.pi * Complex.I * ((n.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ))) =
      ω ^ k.1 := by
    intro k
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  by_cases hmn : m = n
  · subst hmn
    have hω1 : ω = 1 := by simp [ω]
    simp [hω1]
  · rw [ite_eq_right fun h ↦ absurd h hmn]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨z, hz⟩ := h1
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hmul := congr_arg (· * (N : ℂ)) hz
      rw [div_mul_cancel₀ _ hNne] at hmul
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiff : ((n.1 : ℂ) - (m.1 : ℂ)) = (z : ℂ) * (N : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * Real.pi * Complex.I : ℂ) * ((n.1 : ℂ) - (m.1 : ℂ))
            = 2 * Real.pi * Complex.I * ((n.1 : ℂ) - (m.1 : ℂ)) := by ring
          _ = (z : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := hmul
          _ = (2 * Real.pi * Complex.I : ℂ) * ((z : ℂ) * (N : ℂ)) := by ring
      have hint : ((n.1 : ℤ) - (m.1 : ℤ)) = z * (N : ℤ) := by exact_mod_cast hdiff
      have hlt1 : (n.1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr n.2
      have hlt2 : (m.1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr m.2
      have h0 : (n.1 : ℤ) ≥ 0 := Int.natCast_nonneg n.1
      have h0' : (m.1 : ℤ) ≥ 0 := Int.natCast_nonneg m.1
      have hz0 : z = 0 := by nlinarith
      rw [hz0, zero_mul, sub_eq_zero] at hint
      exact hmn (Fin.ext (Int.ofNat.inj hint.symm))
    have hωN : ω ^ N = 1 := by
      change (Complex.exp (2 * Real.pi * Complex.I * ((n.1 : ℂ) - (m.1 : ℂ)) / (N : ℂ))) ^ N = 1
      rw [← Complex.exp_nat_mul]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * ((n.1 : ℂ) - (m.1 : ℂ)) / (N : ℂ)) =
          ((n.1 : ℤ) - (m.1 : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        field_simp [hNne]
        push_cast
        ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hω_ne)
    rw [mul_zero, Finset.mul_sum]
    have htele : ∀ k ∈ Finset.range N, (ω - 1) * ω ^ k = ω ^ (k + 1) - ω ^ k := fun k _ ↦ by
      rw [pow_succ']
      ring
    rw [Finset.sum_congr rfl htele, Finset.sum_range_sub (fun k ↦ ω ^ k) N, pow_zero, hωN,
      sub_self]

private lemma sum_dftCoeff_normSq {N : ℕ} (hN : 0 < N) (x : Fin N → ℂ) :
    ∑ k : Fin N, Complex.normSq (dftCoeff x k) = (N : ℝ) * ∑ n : Fin N, Complex.normSq (x n) := by
  have hcomplex : ((∑ k : Fin N, Complex.normSq (dftCoeff x k) : ℝ) : ℂ) =
      (((N : ℝ) * ∑ n : Fin N, Complex.normSq (x n) : ℝ) : ℂ) := by
    push_cast
    simp_rw [Complex.normSq_eq_conj_mul_self, dftCoeff, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∑ n : Fin N, ∑ k : Fin N,
        starRingEnd ℂ (x m) *
          starRingEnd ℂ
            (Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ))) *
          (x n * Complex.exp (-2 * Real.pi * Complex.I * ((n.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ))) =
        (N : ℂ) * (starRingEnd ℂ (x m) * x m) := by
      have hrearr : ∀ n : Fin N,
          (∑ k : Fin N,
            starRingEnd ℂ (x m) *
              starRingEnd ℂ
                (Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ))) *
              (x n * Complex.exp (-2 * Real.pi * Complex.I * ((n.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)))) =
          starRingEnd ℂ (x m) * x n *
            ∑ k : Fin N,
              Complex.exp (-2 * Real.pi * Complex.I * ((n.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) *
                starRingEnd ℂ
                  (Complex.exp
                    (-2 * Real.pi * Complex.I * ((m.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ))) := by
        intro n
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      simp_rw [hrearr, sum_dft_root_unity hN]
      simp [mul_comm (N : ℂ)]
    exact hinner
  exact Complex.ofReal_injective hcomplex

/-- **Discrete Parseval energy identity for Welch PSD**: for $N > 0$, summing the Welch PSD across
all $N$ DFT frequency bins equals $N / U$ times the total windowed segment energy. -/
theorem sum_welchPSD_eq_parseval {U N : ℕ} (hN : 0 < N)
    (segments : Fin U → Fin N → ℝ) (window : Fin N → ℝ) :
    ∑ k : Fin N, welchPSD segments window k =
      ((N : ℝ) / (U : ℝ)) * ∑ u : Fin U, ∑ n : Fin N, (window n * segments u n) ^ 2 := by
  simp only [welchPSD, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_dftCoeff_normSq hN, Complex.normSq_ofReal, ← sq, ← Finset.mul_sum]
  ring

end Papers.arxiv_2602_10544
