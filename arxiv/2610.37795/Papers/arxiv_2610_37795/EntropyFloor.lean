module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manan Mittal, Kanad Sarkar, Ryan M. Corey,
   John R. Buck, Andrew C. Singer, "Universal Short-Time Fourier Transform: Data-Adaptive
   Window-Length Selection for Time-Frequency Analysis", arXiv:2610.37795 (v1),
   https://arxiv.org/abs/2610.37795v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37795.RenyiEntropy
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Positive Discrete STFT Entropy Floor and Global Spectrogram Entropy

This module formalizes the composite analysis operator, discrete STFT uncertainty positivity, unit-
sphere compactness and continuity arguments yielding the Positive Discrete STFT Entropy Floor
theorems, across-candidate standardized resolution loss, and two-dimensional global spectrogram
Rényi entropy for the Universal Short-Time Fourier Transform (U-STFT), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_37795.analysisOp`, `Papers.arxiv_2610_37795.RetainsUniqueRealBins`,
  `Papers.arxiv_2610_37795.standardRealUniqueBins`: composite analysis operator and unique-bin
  conjugate-symmetry condition for real DFT frames.
* `Papers.arxiv_2610_37795.normalizedResolutionLoss_rightPadComplex_pos`,
  `Papers.arxiv_2610_37795.complexUnitSphere`, `Papers.arxiv_2610_37795.realUnitSphere`:
  discrete STFT uncertainty positivity and compact unit spheres.
* `Papers.arxiv_2610_37795.exists_pos_entropy_floor_single_complex`,
  `Papers.arxiv_2610_37795.exists_pos_entropy_floor_single_real`,
  `Papers.arxiv_2610_37795.exists_pos_entropy_floor_complex`,
  `Papers.arxiv_2610_37795.exists_pos_entropy_floor_real`,
  `Papers.arxiv_2610_37795.exists_pos_entropy_floor_windowedFrame`: Positive Discrete STFT
  Entropy Floor theorems and uniform windowed-frame bound.
* `Papers.arxiv_2610_37795.candidateMean`, `Papers.arxiv_2610_37795.candidateStd`,
  `Papers.arxiv_2610_37795.standardizedLoss`, `Papers.arxiv_2610_37795.globalSpectrogramPMF`,
  `Papers.arxiv_2610_37795.globalSpectrogramRenyi3`: standardized across-candidate resolution
  loss and two-dimensional spectrogram Rényi entropy.
* `Papers.arxiv_2610_37795.entropyFloor_nonvacuous`: concrete non-vacuity witness for the
  windowed-frame entropy floor hypotheses.

## Source correspondence

* `paper.tex`, Section III, Section VI, and Appendix A:
  - Theorem 1 (`paper.tex:185-194`, Eq. (15)) and Appendix A (`paper.tex:676-740`, Eqs. (61)–(62)):
    `analysisOp`, `RetainsUniqueRealBins`, `standardRealUniqueBins`,
    `analysisOp_ne_zero_of_univ`, `analysisOp_realToComplexFrame_ne_zero_of_retainsUniqueRealBins`,
    `spectralEnergyPMF_single_of_norm_eq_one`, `normalizedResolutionLoss_rightPadComplex_pos`,
    `isCompact_complexUnitSphere`, `isCompact_realUnitSphere`,
    `exists_pos_entropy_floor_single_complex`, `exists_pos_entropy_floor_single_real`,
    `exists_pos_entropy_floor_complex`, `exists_pos_entropy_floor_real`,
    `exists_pos_entropy_floor_windowedFrame`.
  - Eq. (16) (`paper.tex:197-206`): `candidateMean`, `candidateStd`, `standardizedLoss`,
    `standardizedLoss_nonneg`, `standardizedLoss_eq_zero_of_isMinOn`.
  - Eq. (55) (`paper.tex:602-609`): `globalSpectrogramPMF`, `globalSpectrogramRenyi3`,
    `isFinPMF_globalSpectrogramPMF`, `globalSpectrogramRenyi3_nonneg`.

## Formalization notes
None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_37795

/-! ### Composite Analysis Operator and Positive Discrete STFT Entropy Floor -/

/-- Composite analysis operator $\mathcal{A}_L = \mathcal{P}_{\mathcal{K}} \mathcal{F}_N \iota_L
\colon \mathbb{C}^L \to \mathbb{C}^{\mathcal{K}}$ mapping a length-$L$ vector $z$ to its
right-padded $N$-point unitary DFT restricted to the retained frequency bins $\mathcal{K}$. -/
noncomputable def analysisOp {N L : ℕ} (K : Finset (Fin N)) (z : Fin L → ℂ) (k : K) : ℂ :=
  unitaryDFT (rightPadComplex (N := N) z) k.1

/-- Function-level definitional formula for `analysisOp`. -/
theorem analysisOp_def {N L : ℕ} (K : Finset (Fin N)) (z : Fin L → ℂ) :
    analysisOp K z = fun k : K ↦ unitaryDFT (rightPadComplex (N := N) z) k.1 := by rfl

/-- Pointwise evaluation formula for `analysisOp`. -/
@[simp, grind =]
theorem analysisOp_apply {N L : ℕ} (K : Finset (Fin N)) (z : Fin L → ℂ) (k : K) :
    analysisOp K z k = unitaryDFT (rightPadComplex (N := N) z) k.1 := by rfl

/-- Injectivity of the composite analysis operator in the full $N$-bin complex DFT regime
($\mathcal{K} = \mathrm{Finset.univ}$): for every non-zero $z \in \mathbb{C}^L$,
$\mathcal{A}_L z \ne 0$. -/
theorem analysisOp_ne_zero_of_univ {N L : ℕ} (hN : 0 < N) (hLN : L ≤ N) {z : Fin L → ℂ}
    (hz : z ≠ 0) : analysisOp (Finset.univ : Finset (Fin N)) z ≠ 0 := by
  intro h
  have hDFT : unitaryDFT (rightPadComplex (N := N) z) = 0 := by
    ext k; exact congr_fun h ⟨k, Finset.mem_univ k⟩
  have hpad : rightPadComplex (N := N) z = 0 := (unitaryDFT_eq_zero_iff hN _).mp hDFT
  exact hz ((rightPadComplex_eq_zero_iff hLN z).mp hpad)

/-- In the full $N$-bin complex DFT regime, every non-zero $z \in \mathbb{C}^L$ has at least one
frequency bin $k \in \mathrm{Finset.univ}$ with non-zero DFT coefficient. -/
theorem exists_mem_univ_unitaryDFT_rightPadComplex_ne_zero {N L : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    {z : Fin L → ℂ} (hz : z ≠ 0) :
    ∃ k ∈ (Finset.univ : Finset (Fin N)), unitaryDFT (rightPadComplex (N := N) z) k ≠ 0 := by
  by_contra h; push Not at h
  apply analysisOp_ne_zero_of_univ hN hLN hz; ext k; exact h k.1 k.2

/-- Condition that a retained frequency bin set $\mathcal{K} \subseteq \mathrm{Fin}\,N$ contains at
least one member of every conjugate-symmetric frequency bin pair $\{k, (N - k) \bmod N\}$, so that
retaining $\mathcal{K}$ preserves all non-redundant DFT bins of any real-valued signal. -/
def RetainsUniqueRealBins {N : ℕ} (K : Finset (Fin N)) : Prop :=
  ∀ k : Fin N, k ∈ K ∨ conjFreqBin k ∈ K

/-- Function-level definitional formula for `RetainsUniqueRealBins`. -/
theorem retainsUniqueRealBins_def {N : ℕ} :
    RetainsUniqueRealBins (N := N) = fun K ↦ ∀ k : Fin N, k ∈ K ∨ conjFreqBin k ∈ K := by rfl

/-- Pointwise characterization of `RetainsUniqueRealBins`. -/
@[simp, grind =]
theorem retainsUniqueRealBins_iff {N : ℕ} (K : Finset (Fin N)) :
    RetainsUniqueRealBins K ↔ ∀ k : Fin N, k ∈ K ∨ conjFreqBin k ∈ K := Iff.rfl

/-- Standard non-redundant real-DFT frequency bin set $\{k \in \mathrm{Fin}\,N \mid 2 k \le N\}$
retaining all frequency bins from DC up to Nyquist $\lfloor N / 2 \rfloor$. -/
def standardRealUniqueBins (N : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun k : Fin N ↦ 2 * k.1 ≤ N)

/-- Function-level definitional formula for `standardRealUniqueBins`. -/
theorem standardRealUniqueBins_def (N : ℕ) :
    standardRealUniqueBins N = Finset.univ.filter (fun k : Fin N ↦ 2 * k.1 ≤ N) := by rfl

/-- Membership characterization for `standardRealUniqueBins N`. -/
@[simp, grind =]
theorem mem_standardRealUniqueBins {N : ℕ} (k : Fin N) :
    k ∈ standardRealUniqueBins N ↔ 2 * k.1 ≤ N := by simp [standardRealUniqueBins]

/-- The standard non-redundant real-DFT bin set $\{k \in \mathrm{Fin}\,N \mid 2 k \le N\}$ satisfies
`RetainsUniqueRealBins`. -/
theorem retainsUniqueRealBins_standardRealUniqueBins (N : ℕ) :
    RetainsUniqueRealBins (standardRealUniqueBins N) := by
  intro k
  by_cases hk : 2 * k.1 ≤ N
  · exact Or.inl ((mem_standardRealUniqueBins k).mpr hk)
  · right
    rw [mem_standardRealUniqueBins, conjFreqBin_val, Nat.mod_eq_of_lt (by omega : N - k.1 < N)]
    omega

/-- Injectivity of the composite analysis operator in the unique-bin real DFT regime: whenever
`RetainsUniqueRealBins K` holds and $z \in \mathbb{R}^L$ is non-zero,
$\mathcal{A}_L(\mathrm{realToComplexFrame}\,z) \ne 0$. -/
theorem analysisOp_realToComplexFrame_ne_zero_of_retainsUniqueRealBins {N L : ℕ} (hN : 0 < N)
    (hLN : L ≤ N) {K : Finset (Fin N)} (hK : RetainsUniqueRealBins K) {z : Fin L → ℝ}
    (hz : z ≠ 0) : analysisOp K (realToComplexFrame z) ≠ 0 := by
  intro h
  have hDFT : unitaryDFT (rightPadComplex (N := N) (realToComplexFrame z)) = 0 := by
    rw [rightPadComplex_realToComplexFrame]; ext k
    rcases hK k with hk | hck
    · have hk0 := congr_fun h ⟨k, hk⟩
      simpa [analysisOp_apply, rightPadComplex_realToComplexFrame] using hk0
    · have hck0 := congr_fun h ⟨conjFreqBin k, hck⟩
      simp only [analysisOp_apply, rightPadComplex_realToComplexFrame, Pi.zero_apply] at hck0
      have hnorm : ‖unitaryDFT (realToComplexFrame (rightPadReal (N := N) z)) k‖ = 0 := by
        rw [← norm_unitaryDFT_realToComplexFrame_conjFreqBin, hck0, norm_zero]
      exact norm_eq_zero.mp hnorm
  have hpad : rightPadComplex (N := N) (realToComplexFrame z) = 0 :=
    (unitaryDFT_eq_zero_iff hN _).mp hDFT
  have hrc : realToComplexFrame z = 0 := (rightPadComplex_eq_zero_iff hLN _).mp hpad
  exact hz ((realToComplexFrame_eq_zero_iff z).mp hrc)

/-- Whenever `RetainsUniqueRealBins K` holds, every non-zero real vector $z \in \mathbb{R}^L$ has
at least one retained bin $k \in \mathcal{K}$ with non-zero DFT coefficient. -/
theorem exists_mem_unitaryDFT_rightPadComplex_realToComplexFrame_ne_zero {N L : ℕ} (hN : 0 < N)
    (hLN : L ≤ N) {K : Finset (Fin N)} (hK : RetainsUniqueRealBins K) {z : Fin L → ℝ}
    (hz : z ≠ 0) :
    ∃ k ∈ K, unitaryDFT (rightPadComplex (N := N) (realToComplexFrame z)) k ≠ 0 := by
  by_contra h; push Not at h
  apply analysisOp_realToComplexFrame_ne_zero_of_retainsUniqueRealBins hN hLN hK hz
  ext k; exact h k.1 k.2

/-- Flat spectral magnitude of a unit-norm impulse under the composite analysis operator: for any
sample index $j \in \mathrm{Fin}\,L$ and phase $c \in \mathbb{C}$ with $|c| = 1$,
$|[\mathcal{A}_L (c \mathbf{e}_j)][k]|^2 = 1 / N$ for all $k \in \mathcal{K}$. -/
theorem norm_analysisOp_single_sq_of_norm_eq_one {N L : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (K : Finset (Fin N)) (j : Fin L) {c : ℂ} (hc : ‖c‖ = 1) (k : K) :
    ‖analysisOp K (Pi.single j c) k‖ ^ 2 = 1 / (N : ℝ) := by
  rw [analysisOp_apply, rightPadComplex_single hLN j c,
    norm_unitaryDFT_single_sq_of_norm_eq_one hN _ k.1 hc]

/-- Weighted spectral energy of a right-padded unit-norm impulse $c \mathbf{e}_j$ ($|c| = 1$)
equals $(\sum_{u \in \mathcal{K}} \alpha_u) / N$. -/
theorem weightedSpectralEnergy_single_of_norm_eq_one {N L : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (K : Finset (Fin N)) (α : Fin N → ℝ) (j : Fin L) {c : ℂ} (hc : ‖c‖ = 1) :
    weightedSpectralEnergy K α (unitaryDFT (rightPadComplex (N := N) (Pi.single j c))) =
      (∑ u ∈ K, α u) / (N : ℝ) := by
  rw [weightedSpectralEnergy_apply, rightPadComplex_single hLN j c]
  have h1 : ∀ u ∈ K,
      α u * ‖unitaryDFT (Pi.single (⟨N - L + j.1, by omega⟩ : Fin N) c) u‖ ^ 2 =
        α u / (N : ℝ) := by
    intro u _; rw [norm_unitaryDFT_single_sq_of_norm_eq_one hN _ u hc, mul_one_div]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div]

/-- Closed-form spectral energy PMF of a right-padded unit-norm impulse $c \mathbf{e}_j$
($|c| = 1$): $q_k(c \mathbf{e}_j) = \alpha_k / \sum_{u \in \mathcal{K}} \alpha_u$. -/
theorem spectralEnergyPMF_single_of_norm_eq_one {N L : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (K : Finset (Fin N)) (α : Fin N → ℝ) (j : Fin L) {c : ℂ} (hc : ‖c‖ = 1) (k : K) :
    spectralEnergyPMF K α (unitaryDFT (rightPadComplex (N := N) (Pi.single j c))) k =
      α k.1 / ∑ u ∈ K, α u := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [spectralEnergyPMF_apply, weightedSpectralEnergy_single_of_norm_eq_one hN hLN K α j hc,
    rightPadComplex_single hLN j c, norm_unitaryDFT_single_sq_of_norm_eq_one hN _ k.1 hc,
    mul_one_div, div_div_div_cancel_right₀ hN0]

/-- For positive quadrature weights $\alpha_k > 0$ on $\mathcal{K}$, the spectral energy PMF of a
unit-norm impulse $c \mathbf{e}_j$ is strictly positive at every retained bin
$k \in \mathcal{K}$. -/
theorem spectralEnergyPMF_single_pos_of_norm_eq_one {N L : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    {K : Finset (Fin N)} {α : Fin N → ℝ} (hα : ∀ k ∈ K, 0 < α k) (j : Fin L) {c : ℂ}
    (hc : ‖c‖ = 1) (k : K) :
    0 < spectralEnergyPMF K α (unitaryDFT (rightPadComplex (N := N) (Pi.single j c))) k := by
  rw [spectralEnergyPMF_single_of_norm_eq_one hN hLN K α j hc k]
  exact div_pos (hα k.1 k.2) (Finset.sum_pos (fun u hu ↦ hα u hu) ⟨k.1, k.2⟩)

/-- When $F = |\mathcal{K}| \ge 2$ and $\alpha_k > 0$ on $\mathcal{K}$, the spectral energy PMF of a
unit-norm impulse $c \mathbf{e}_j$ has at least two strictly positive coordinates and therefore is
not a point mass. -/
theorem not_isPointMass_spectralEnergyPMF_single_of_norm_eq_one {N L : ℕ} (hN : 0 < N)
    (hLN : L ≤ N) {K : Finset (Fin N)} (hK : 2 ≤ K.card) {α : Fin N → ℝ}
    (hα : ∀ k ∈ K, 0 < α k) (j : Fin L) {c : ℂ} (hc : ‖c‖ = 1) :
    ¬ IsPointMass (spectralEnergyPMF K α
        (unitaryDFT (rightPadComplex (N := N) (Pi.single j c)))) := by
  have hcard : 2 ≤ (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, Fintype.card_coe]; exact hK
  exact not_isPointMass_of_card_ge_two_pos hcard fun k _ ↦
    spectralEnergyPMF_single_pos_of_norm_eq_one hN hLN hα j hc k

/-- If the temporal energy PMF of a non-zero right-padded vector $\iota_L u$ is a point mass, then
$u$ is a positive scalar multiple of a unit-norm coordinate impulse $c \mathbf{e}_j$ ($|c| = 1$). -/
theorem eq_smul_single_of_isPointMass_temporalEnergyPMF {N L : ℕ} (hLN : L ≤ N)
    {u : Fin L → ℂ} (hu : u ≠ 0)
    (hp : IsPointMass (temporalEnergyPMF hLN (rightPadComplex (N := N) u))) :
    ∃ (j : Fin L) (r : ℝ) (c : ℂ), r ≠ 0 ∧ ‖c‖ = 1 ∧ u = (r : ℂ) • Pi.single j c := by
  obtain ⟨j, _, hj_zero⟩ := (isPointMass_iff _).mp hp
  have hE : 0 < frameEnergy u := (frameEnergy_pos_iff u).mpr hu
  have hzero : ∀ ℓ : Fin L, ℓ ≠ j → u ℓ = 0 := by
    intro ℓ hℓ
    have h0 := hj_zero ℓ hℓ
    rw [temporalEnergyPMF_rightPadComplex hLN u ℓ, div_eq_zero_iff] at h0
    rcases h0 with hsq | hE0
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · linarith
  have huj : u j ≠ 0 := by
    intro h0; apply hu; ext ℓ
    by_cases hℓ : ℓ = j
    · rw [hℓ, h0]; rfl
    · exact hzero ℓ hℓ
  let r : ℝ := ‖u j‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr huj
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  let c : ℂ := u j / (r : ℂ)
  have hc : ‖c‖ = 1 := by
    dsimp [c, r]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hr]
  refine ⟨j, r, c, hr, hc, ?_⟩
  ext ℓ
  by_cases hℓ : ℓ = j
  · subst hℓ; simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    exact (mul_div_cancel₀ (u ℓ) hrC).symm
  · simp [Pi.single_eq_of_ne hℓ, hzero ℓ hℓ]

/-- Discrete STFT uncertainty positivity: for any non-zero vector $u \in \mathbb{C}^L$ (with
$2 \le L \le N$) whose DFT does not vanish identically on $\mathcal{K}$ (with $|\mathcal{K}| \ge 2$
and $\alpha_k > 0$), the normalized joint resolution loss of $\iota_L u$ is strictly positive. -/
theorem normalizedResolutionLoss_rightPadComplex_pos {N L : ℕ} (hL : 2 ≤ L) (hLN : L ≤ N)
    {K : Finset (Fin N)} (hK : 2 ≤ K.card) {α : Fin N → ℝ} (hα : ∀ k ∈ K, 0 < α k)
    {u : Fin L → ℂ} (hu : u ≠ 0)
    (hX : ∃ k ∈ K, unitaryDFT (rightPadComplex (N := N) u) k ≠ 0) :
    0 < normalizedResolutionLoss hLN K α (rightPadComplex (N := N) u) := by
  have hN : 0 < N := by omega
  have hp_pmf : IsFinPMF (temporalEnergyPMF hLN (rightPadComplex (N := N) u)) :=
    isFinPMF_temporalEnergyPMF_rightPadComplex hLN hu
  have hq_pmf : IsFinPMF
      (spectralEnergyPMF K α (unitaryDFT (rightPadComplex (N := N) u))) :=
    isFinPMF_spectralEnergyPMF K hα hX
  have hlogL : 0 < Real.logb 2 (L : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < L))
  have hlogK : 0 < Real.logb 2 (K.card : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < K.card))
  have ht_nonneg :
      0 ≤ renyiEntropy3 (temporalEnergyPMF hLN (rightPadComplex (N := N) u)) /
        Real.logb 2 (L : ℝ) :=
    div_nonneg (renyiEntropy3_nonneg hp_pmf) (le_of_lt hlogL)
  have hs_nonneg :
      0 ≤ renyiEntropy3 (spectralEnergyPMF K α (unitaryDFT (rightPadComplex (N := N) u))) /
        Real.logb 2 (K.card : ℝ) :=
    div_nonneg (renyiEntropy3_nonneg hq_pmf) (le_of_lt hlogK)
  by_contra hnot; push Not at hnot
  rw [normalizedResolutionLoss_apply] at hnot
  have ht_zero : renyiEntropy3 (temporalEnergyPMF hLN (rightPadComplex (N := N) u)) = 0 := by
    have hdiv0 :
        renyiEntropy3 (temporalEnergyPMF hLN (rightPadComplex (N := N) u)) /
          Real.logb 2 (L : ℝ) = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hlogL.ne'
  have hs_zero :
      renyiEntropy3 (spectralEnergyPMF K α (unitaryDFT (rightPadComplex (N := N) u))) = 0 := by
    have hdiv0 :
        renyiEntropy3 (spectralEnergyPMF K α (unitaryDFT (rightPadComplex (N := N) u))) /
          Real.logb 2 (K.card : ℝ) = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hlogK.ne'
  have hp_pt : IsPointMass (temporalEnergyPMF hLN (rightPadComplex (N := N) u)) :=
    (renyiEntropy3_eq_zero_iff_isPointMass hp_pmf).mp ht_zero
  have hq_pt : IsPointMass (spectralEnergyPMF K α (unitaryDFT (rightPadComplex (N := N) u))) :=
    (renyiEntropy3_eq_zero_iff_isPointMass hq_pmf).mp hs_zero
  obtain ⟨j, r, c, hr, hc, hu_eq⟩ :=
    eq_smul_single_of_isPointMass_temporalEnergyPMF hLN hu hp_pt
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [hu_eq, rightPadComplex_smul, unitaryDFT_smul, spectralEnergyPMF_smul K α hrC] at hq_pt
  exact not_isPointMass_spectralEnergyPMF_single_of_norm_eq_one hN hLN hK hα j hc hq_pt

/-! #### Compactness and Continuity on the Complex and Real Unit Spheres -/

private theorem continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a : α ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_rightPadComplex {N L : ℕ} :
    Continuous (rightPadComplex (N := N) (L := L)) := by
  refine continuous_pi fun ν ↦ ?_
  simp only [rightPadComplex_apply]; split_ifs
  · exact continuous_apply _
  · exact continuous_const

private theorem continuous_unitaryDFT {N : ℕ} : Continuous (unitaryDFT (N := N)) := by
  refine continuous_pi fun k ↦ ?_
  simp only [unitaryDFT_apply]
  exact continuous_const.mul
    (continuous_finset_sum' _ fun ν _ ↦ (continuous_apply ν).mul continuous_const)

private theorem continuous_frameEnergy {N : ℕ} : Continuous (frameEnergy (N := N)) := by
  rw [frameEnergy_def]
  exact continuous_finset_sum' _ fun ν _ ↦ ((continuous_apply ν).norm).pow 2

private theorem continuous_realFrameEnergy {N : ℕ} : Continuous (realFrameEnergy (N := N)) := by
  rw [realFrameEnergy_def]
  exact continuous_finset_sum' _ fun ν _ ↦ (continuous_apply ν).pow 2

private theorem continuous_realToComplexFrame {N : ℕ} :
    Continuous (realToComplexFrame (N := N)) := by
  refine continuous_pi fun ν ↦ ?_
  simp only [realToComplexFrame_apply]
  exact Complex.continuous_ofReal.comp (continuous_apply ν)

private theorem continuous_weightedSpectralEnergy {N : ℕ} (K : Finset (Fin N)) (α : Fin N → ℝ) :
    Continuous (weightedSpectralEnergy K α) := by
  rw [weightedSpectralEnergy_def]
  exact continuous_finset_sum' _ fun j _ ↦
    continuous_const.mul (((continuous_apply j).norm).pow 2)

private theorem continuousAt_renyiEntropy3 {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv_nonneg : ∀ i, 0 ≤ v i) (hv : ∑ i : ι, (v i) ^ 3 ≠ 0) :
    ContinuousAt renyiEntropy3 v := by
  have hrpow : ∑ i : ι, v i ^ (3 : ℝ) ≠ 0 := by
    convert hv using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast (v i) 3]; norm_num
  exact InformationTheory.continuousAt_discreteRenyiEntropyBits (by norm_num) (by norm_num)
    hv_nonneg hrpow

private theorem continuousAt_temporalEnergyPMF {N L : ℕ} (hLN : L ≤ N) {z : Fin N → ℂ}
    (hz : frameEnergy z ≠ 0) : ContinuousAt (temporalEnergyPMF hLN) z := by
  rw [continuousAt_pi]; intro ℓ
  simp_rw [temporalEnergyPMF_apply]
  have hnum : Continuous fun w : Fin N → ℂ ↦ ‖w ⟨N - L + ℓ.1, by omega⟩‖ ^ 2 :=
    ((continuous_apply _).norm).pow 2
  exact hnum.continuousAt.div continuous_frameEnergy.continuousAt hz

private theorem continuousAt_spectralEnergyPMF {N : ℕ} (K : Finset (Fin N)) (α : Fin N → ℝ)
    {X : Fin N → ℂ} (hX : weightedSpectralEnergy K α X ≠ 0) :
    ContinuousAt (spectralEnergyPMF K α) X := by
  rw [continuousAt_pi]; intro k
  simp_rw [spectralEnergyPMF_apply]
  have hnum : Continuous fun Y : Fin N → ℂ ↦ α k.1 * ‖Y k.1‖ ^ 2 :=
    continuous_const.mul (((continuous_apply k.1).norm).pow 2)
  exact hnum.continuousAt.div (continuous_weightedSpectralEnergy K α).continuousAt hX

private theorem continuousAt_normalizedResolutionLoss {N L : ℕ} (hLN : L ≤ N)
    {K : Finset (Fin N)} {α : Fin N → ℝ} (hα : ∀ k ∈ K, 0 < α k) {z : Fin N → ℂ} (hz : z ≠ 0)
    (hz_supp : ∀ ν : Fin N, ν.1 < N - L → z ν = 0) (hX : ∃ k ∈ K, unitaryDFT z k ≠ 0) :
    ContinuousAt (normalizedResolutionLoss hLN K α) z := by
  have hE_ne : frameEnergy z ≠ 0 := ((frameEnergy_pos_iff z).mpr hz).ne'
  have hW_ne : weightedSpectralEnergy K α (unitaryDFT z) ≠ 0 :=
    (weightedSpectralEnergy_pos K hα hX).ne'
  have hp_pmf : IsFinPMF (temporalEnergyPMF hLN z) := isFinPMF_temporalEnergyPMF hLN hz hz_supp
  have hq_pmf : IsFinPMF (spectralEnergyPMF K α (unitaryDFT z)) :=
    isFinPMF_spectralEnergyPMF K hα hX
  have hterm1 : ContinuousAt
      (fun w : Fin N → ℂ ↦ renyiEntropy3 (temporalEnergyPMF hLN w) / Real.logb 2 (L : ℝ)) z :=
    ((continuousAt_renyiEntropy3 hp_pmf.nonneg hp_pmf.sum_cube_pos.ne').comp
      (continuousAt_temporalEnergyPMF hLN hE_ne)).div_const _
  have hcont_q : ContinuousAt (fun w : Fin N → ℂ ↦ spectralEnergyPMF K α (unitaryDFT w)) z :=
    (continuousAt_spectralEnergyPMF K α hW_ne).comp continuous_unitaryDFT.continuousAt
  have hterm2 : ContinuousAt
      (fun w : Fin N → ℂ ↦
        renyiEntropy3 (spectralEnergyPMF K α (unitaryDFT w)) / Real.logb 2 (K.card : ℝ)) z :=
    (ContinuousAt.comp (g := renyiEntropy3)
      (f := fun w : Fin N → ℂ ↦ spectralEnergyPMF K α (unitaryDFT w))
      (continuousAt_renyiEntropy3 hq_pmf.nonneg hq_pmf.sum_cube_pos.ne') hcont_q).div_const _
  rw [normalizedResolutionLoss_def]; exact hterm1.add hterm2

/-- Complex unit sphere $\mathbb{S}_L(\mathbb{C}) = \{u \in \mathbb{C}^L \mid \|u\|_2^2 = 1\}$. -/
def complexUnitSphere (L : ℕ) : Set (Fin L → ℂ) := {u : Fin L → ℂ | frameEnergy u = 1}

/-- Real unit sphere $\mathbb{S}_L(\mathbb{R}) = \{u \in \mathbb{R}^L \mid \|u\|_2^2 = 1\}$. -/
def realUnitSphere (L : ℕ) : Set (Fin L → ℝ) := {u : Fin L → ℝ | realFrameEnergy u = 1}

/-- The complex unit sphere $\mathbb{S}_L(\mathbb{C})$ is compact. -/
theorem isCompact_complexUnitSphere (L : ℕ) : IsCompact (complexUnitSphere L) := by
  have hclosed : IsClosed (complexUnitSphere L) :=
    isClosed_singleton.preimage continuous_frameEnergy
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin L → ℂ) 1) hclosed ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro ℓ
  have hle : ‖u ℓ‖ ^ 2 ≤ 1 := by
    rw [← hu, frameEnergy_apply]
    exact Finset.single_le_sum (fun μ _ ↦ sq_nonneg ‖u μ‖) (Finset.mem_univ ℓ)
  nlinarith [norm_nonneg (u ℓ)]

/-- The real unit sphere $\mathbb{S}_L(\mathbb{R})$ is compact. -/
theorem isCompact_realUnitSphere (L : ℕ) : IsCompact (realUnitSphere L) := by
  have hclosed : IsClosed (realUnitSphere L) :=
    isClosed_singleton.preimage continuous_realFrameEnergy
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin L → ℝ) 1) hclosed ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro ℓ
  have hle : (u ℓ) ^ 2 ≤ 1 := by
    rw [← hu, realFrameEnergy_apply]
    exact Finset.single_le_sum (fun μ _ ↦ sq_nonneg (u μ)) (Finset.mem_univ ℓ)
  have habs : |u ℓ| ≤ 1 := by nlinarith [abs_nonneg (u ℓ), sq_abs (u ℓ)]
  rwa [Real.norm_eq_abs]

/-- When $L > 0$, the complex unit sphere $\mathbb{S}_L(\mathbb{C})$ is nonempty. -/
theorem nonempty_complexUnitSphere {L : ℕ} (hL : 0 < L) : (complexUnitSphere L).Nonempty := by
  refine ⟨Pi.single ⟨0, hL⟩ 1, ?_⟩
  rw [complexUnitSphere, Set.mem_ofPred_eq, frameEnergy_apply,
    Finset.sum_eq_single (⟨0, hL⟩ : Fin L)]
  · simp
  · intro ν _ hν; simp [Pi.single_eq_of_ne hν]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- When $L > 0$, the real unit sphere $\mathbb{S}_L(\mathbb{R})$ is nonempty. -/
theorem nonempty_realUnitSphere {L : ℕ} (hL : 0 < L) : (realUnitSphere L).Nonempty := by
  refine ⟨Pi.single ⟨0, hL⟩ 1, ?_⟩
  rw [realUnitSphere, Set.mem_ofPred_eq, realFrameEnergy_apply,
    Finset.sum_eq_single (⟨0, hL⟩ : Fin L)]
  · simp
  · intro ν _ hν; simp [Pi.single_eq_of_ne hν]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Single-support positive entropy floor in the full $N$-bin complex DFT regime: for fixed
$2 \le L \le N$ and positive weights $\alpha_k > 0$, there exists $c_L > 0$ such that every
non-zero frame $z \in \mathbb{C}^N$ supported on the rightmost $L$ coordinates satisfies
`c_L ≤ normalizedResolutionLoss hLN Finset.univ α z`. -/
theorem exists_pos_entropy_floor_single_complex {N L : ℕ} (hL : 2 ≤ L) (hLN : L ≤ N)
    {α : Fin N → ℝ} (hα : ∀ k : Fin N, 0 < α k) :
    ∃ c > 0, ∀ z : Fin N → ℂ, z ≠ 0 → (∀ ν : Fin N, ν.1 < N - L → z ν = 0) →
      c ≤ normalizedResolutionLoss hLN Finset.univ α z := by
  have hN : 0 < N := by omega
  have hKcard : 2 ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hα' : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 < α k := fun k _ ↦ hα k
  let Φ : (Fin L → ℂ) → ℝ :=
    fun u ↦ normalizedResolutionLoss hLN Finset.univ α (rightPadComplex (N := N) u)
  have hcont : ContinuousOn Φ (complexUnitSphere L) := by
    intro u hu
    have hu_ne : u ≠ 0 := (frameEnergy_pos_iff u).mp (by rw [hu]; exact one_pos)
    have hpad_ne : rightPadComplex (N := N) u ≠ 0 :=
      (rightPadComplex_eq_zero_iff hLN u).not.mpr hu_ne
    have hAt : ContinuousAt (normalizedResolutionLoss hLN Finset.univ α)
        (rightPadComplex (N := N) u) :=
      continuousAt_normalizedResolutionLoss hLN hα' hpad_ne (rightPadComplex_eq_zero_of_lt u)
        (exists_mem_univ_unitaryDFT_rightPadComplex_ne_zero hN hLN hu_ne)
    exact (hAt.comp continuous_rightPadComplex.continuousAt).continuousWithinAt
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_complexUnitSphere L).exists_isMinOn
      (nonempty_complexUnitSphere (by omega)) hcont
  have hu₀_ne : u₀ ≠ 0 := (frameEnergy_pos_iff u₀).mp (by rw [hu₀_mem]; exact one_pos)
  have hc_pos : 0 < Φ u₀ :=
    normalizedResolutionLoss_rightPadComplex_pos hL hLN hKcard hα' hu₀_ne
      (exists_mem_univ_unitaryDFT_rightPadComplex_ne_zero hN hLN hu₀_ne)
  refine ⟨Φ u₀, hc_pos, fun z hz_ne hz_supp ↦ ?_⟩
  let u : Fin L → ℂ := activeSliceComplex hLN z
  have hpad_u : rightPadComplex (N := N) u = z := rightPadComplex_activeSliceComplex hLN hz_supp
  have hu_ne : u ≠ 0 := by
    intro h0; apply hz_ne; rw [← hpad_u, h0, rightPadComplex_zero]
  have hEu_pos : 0 < frameEnergy u := (frameEnergy_pos_iff u).mpr hu_ne
  let s : ℝ := (Real.sqrt (frameEnergy u))⁻¹
  have hs_ne : (s : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hEu_pos).ne')
  have hnorm_mem : (s : ℂ) • u ∈ complexUnitSphere L := by
    change frameEnergy ((s : ℂ) • u) = 1
    rw [frameEnergy_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp [s]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hEu_pos), inv_mul_cancel₀ hEu_pos.ne']
  have hle : Φ u₀ ≤ Φ ((s : ℂ) • u) := isMinOn_iff.mp hu₀_min ((s : ℂ) • u) hnorm_mem
  have hΦ : Φ ((s : ℂ) • u) = normalizedResolutionLoss hLN Finset.univ α z := by
    change normalizedResolutionLoss hLN Finset.univ α (rightPadComplex (N := N) ((s : ℂ) • u)) =
      normalizedResolutionLoss hLN Finset.univ α z
    rw [rightPadComplex_smul (N := N) (s : ℂ) u,
      normalizedResolutionLoss_smul hLN Finset.univ α hs_ne, hpad_u]
  exact hΦ ▸ hle

/-- Single-support positive entropy floor in the unique-bin real DFT regime: for fixed
$2 \le L \le N$, any retained bin set $\mathcal{K}$ with $|\mathcal{K}| \ge 2$ and
`RetainsUniqueRealBins K`, and positive weights $\alpha_k > 0$ on $\mathcal{K}$, there exists
$c_L > 0$ such that every non-zero real frame $z \in \mathbb{R}^N$ supported on the rightmost $L$
coordinates satisfies `c_L ≤ normalizedResolutionLoss hLN K α (realToComplexFrame z)`. -/
theorem exists_pos_entropy_floor_single_real {N L : ℕ} (hL : 2 ≤ L) (hLN : L ≤ N)
    {K : Finset (Fin N)} (hKcard : 2 ≤ K.card) (hK : RetainsUniqueRealBins K)
    {α : Fin N → ℝ} (hα : ∀ k ∈ K, 0 < α k) :
    ∃ c > 0, ∀ z : Fin N → ℝ, z ≠ 0 → (∀ ν : Fin N, ν.1 < N - L → z ν = 0) →
      c ≤ normalizedResolutionLoss hLN K α (realToComplexFrame z) := by
  have hN : 0 < N := by omega
  let Φ : (Fin L → ℝ) → ℝ := fun u ↦
    normalizedResolutionLoss hLN K α (rightPadComplex (N := N) (realToComplexFrame u))
  have hcont : ContinuousOn Φ (realUnitSphere L) := by
    intro u hu
    have hu_ne : u ≠ 0 := (realFrameEnergy_pos_iff u).mp (by rw [hu]; exact one_pos)
    have hrc_ne : realToComplexFrame u ≠ 0 := (realToComplexFrame_eq_zero_iff u).not.mpr hu_ne
    have hpad_ne : rightPadComplex (N := N) (realToComplexFrame u) ≠ 0 :=
      (rightPadComplex_eq_zero_iff hLN _).not.mpr hrc_ne
    have hAt : ContinuousAt (normalizedResolutionLoss hLN K α)
        (rightPadComplex (N := N) (realToComplexFrame u)) :=
      continuousAt_normalizedResolutionLoss hLN hα hpad_ne
        (rightPadComplex_eq_zero_of_lt (realToComplexFrame u))
        (exists_mem_unitaryDFT_rightPadComplex_realToComplexFrame_ne_zero hN hLN hK hu_ne)
    have hcomp : ContinuousAt
        (fun w : Fin L → ℝ ↦ rightPadComplex (N := N) (realToComplexFrame w)) u :=
      (continuous_rightPadComplex.comp continuous_realToComplexFrame).continuousAt
    exact (ContinuousAt.comp (g := normalizedResolutionLoss hLN K α)
      (f := fun w : Fin L → ℝ ↦ rightPadComplex (N := N) (realToComplexFrame w))
      hAt hcomp).continuousWithinAt
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_realUnitSphere L).exists_isMinOn
      (nonempty_realUnitSphere (by omega)) hcont
  have hu₀_ne : u₀ ≠ 0 := (realFrameEnergy_pos_iff u₀).mp (by rw [hu₀_mem]; exact one_pos)
  have hrc₀_ne : realToComplexFrame u₀ ≠ 0 := (realToComplexFrame_eq_zero_iff u₀).not.mpr hu₀_ne
  have hc_pos : 0 < Φ u₀ :=
    normalizedResolutionLoss_rightPadComplex_pos hL hLN hKcard hα hrc₀_ne
      (exists_mem_unitaryDFT_rightPadComplex_realToComplexFrame_ne_zero hN hLN hK hu₀_ne)
  refine ⟨Φ u₀, hc_pos, fun z hz_ne hz_supp ↦ ?_⟩
  let u : Fin L → ℝ := activeSliceReal hLN z
  have hpad_u : rightPadReal (N := N) u = z := rightPadReal_activeSliceReal hLN hz_supp
  have hu_ne : u ≠ 0 := by
    intro h0; apply hz_ne; rw [← hpad_u, h0]; ext ν; rw [rightPadReal_apply]; split_ifs <;> rfl
  have hEu_pos : 0 < realFrameEnergy u := (realFrameEnergy_pos_iff u).mpr hu_ne
  let s : ℝ := (Real.sqrt (realFrameEnergy u))⁻¹
  have hs_ne : (s : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hEu_pos).ne')
  have hnorm_mem : s • u ∈ realUnitSphere L := by
    change realFrameEnergy (s • u) = 1
    rw [realFrameEnergy_smul]
    dsimp [s]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hEu_pos), inv_mul_cancel₀ hEu_pos.ne']
  have hle : Φ u₀ ≤ Φ (s • u) := isMinOn_iff.mp hu₀_min (s • u) hnorm_mem
  have hΦ : Φ (s • u) = normalizedResolutionLoss hLN K α (realToComplexFrame z) := by
    change normalizedResolutionLoss hLN K α
        (rightPadComplex (N := N) (realToComplexFrame (s • u))) =
      normalizedResolutionLoss hLN K α (realToComplexFrame z)
    rw [realToComplexFrame_smul, rightPadComplex_smul (N := N) (s : ℂ) (realToComplexFrame u),
      normalizedResolutionLoss_smul hLN K α hs_ne, rightPadComplex_realToComplexFrame, hpad_u]
  exact hΦ ▸ hle

private theorem exists_pos_forall_mem_of_forall_exists_pos {ι : Type*} {S : Finset ι}
    (hS : S.Nonempty) {P : ι → ℝ → Prop}
    (hmono : ∀ s ∈ S, ∀ {c₁ c₂ : ℝ}, c₁ ≤ c₂ → P s c₂ → P s c₁)
    (hex : ∀ s ∈ S, ∃ c : ℝ, 0 < c ∧ P s c) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ S, P s c := by
  classical
  choose f hf_pos hfP using fun (s : S) ↦ hex s.1 s.2
  have hS_att : S.attach.Nonempty := Finset.attach_nonempty_iff.mpr hS
  let c : ℝ := (S.attach.image f).min' (hS_att.image f)
  have hc_mem : c ∈ S.attach.image f := Finset.min'_mem (S.attach.image f) (hS_att.image f)
  obtain ⟨s₀, _, hs₀_eq⟩ := Finset.mem_image.mp hc_mem
  refine ⟨c, hs₀_eq ▸ hf_pos s₀, fun s hs ↦ ?_⟩
  have hle : c ≤ f ⟨s, hs⟩ :=
    Finset.min'_le (S.attach.image f) (f ⟨s, hs⟩)
      (Finset.mem_image_of_mem f (Finset.mem_attach S ⟨s, hs⟩))
  exact hmono s hs hle (hfP ⟨s, hs⟩)

/-- **Positive Discrete STFT Entropy Floor (Full $N$-Bin Complex DFT Regime)**:
For any finite nonempty candidate support bank $\mathcal{S}$ with window lengths
$L \colon \mathcal{S} \to \mathbb{N}$ satisfying $2 \le L(s) \le N$ and positive quadrature weights
$\alpha_k > 0$, there exists a uniform constant $c > 0$ such that every candidate
$s \in \mathcal{S}$ and every non-zero complex frame $z \in \mathbb{C}^N$ supported on the
rightmost $L(s)$ coordinates satisfies
`c ≤ normalizedResolutionLoss (hLN s hs) Finset.univ α z`. -/
theorem exists_pos_entropy_floor_complex {ι : Type*} {N : ℕ} {S : Finset ι} (hS : S.Nonempty)
    {L : ι → ℕ} (hL : ∀ s ∈ S, 2 ≤ L s) (hLN : ∀ s ∈ S, L s ≤ N)
    {α : Fin N → ℝ} (hα : ∀ k : Fin N, 0 < α k) :
    ∃ c > 0, ∀ (s : ι) (hs : s ∈ S) (z : Fin N → ℂ), z ≠ 0 →
      (∀ ν : Fin N, ν.1 < N - L s → z ν = 0) →
        c ≤ normalizedResolutionLoss (hLN s hs) Finset.univ α z := by
  let P : ι → ℝ → Prop := fun s c ↦
    ∀ (hs : s ∈ S) (z : Fin N → ℂ), z ≠ 0 → (∀ ν : Fin N, ν.1 < N - L s → z ν = 0) →
      c ≤ normalizedResolutionLoss (hLN s hs) Finset.univ α z
  obtain ⟨c, hc_pos, hcP⟩ :=
    exists_pos_forall_mem_of_forall_exists_pos (P := P) hS
      (fun s _ _ _ hle hP hs z hz hsupp ↦ le_trans hle (hP hs z hz hsupp))
      (fun s hs ↦ by
        obtain ⟨cs, hcs_pos, hcs⟩ :=
          exists_pos_entropy_floor_single_complex (hL s hs) (hLN s hs) hα
        exact ⟨cs, hcs_pos, fun _ z hz hsupp ↦ hcs z hz hsupp⟩)
  exact ⟨c, hc_pos, fun s hs z hz hsupp ↦ hcP s hs hs z hz hsupp⟩

/-- **Positive Discrete STFT Entropy Floor (Unique-Bin Real DFT Regime)**:
For any finite nonempty candidate support bank $\mathcal{S}$ with window lengths
$L \colon \mathcal{S} \to \mathbb{N}$ satisfying $2 \le L(s) \le N$, any retained frequency bin set
$\mathcal{K}$ with $|\mathcal{K}| \ge 2$ and `RetainsUniqueRealBins K`, and positive quadrature
weights $\alpha_k > 0$ on $\mathcal{K}$, there exists a uniform constant $c > 0$ such that every
candidate $s \in \mathcal{S}$ and every non-zero real frame $z \in \mathbb{R}^N$ supported on the
rightmost $L(s)$ coordinates satisfies
`c ≤ normalizedResolutionLoss (hLN s hs) K α (realToComplexFrame z)`. -/
theorem exists_pos_entropy_floor_real {ι : Type*} {N : ℕ} {S : Finset ι} (hS : S.Nonempty)
    {L : ι → ℕ} (hL : ∀ s ∈ S, 2 ≤ L s) (hLN : ∀ s ∈ S, L s ≤ N)
    {K : Finset (Fin N)} (hKcard : 2 ≤ K.card) (hK : RetainsUniqueRealBins K)
    {α : Fin N → ℝ} (hα : ∀ k ∈ K, 0 < α k) :
    ∃ c > 0, ∀ (s : ι) (hs : s ∈ S) (z : Fin N → ℝ), z ≠ 0 →
      (∀ ν : Fin N, ν.1 < N - L s → z ν = 0) →
        c ≤ normalizedResolutionLoss (hLN s hs) K α (realToComplexFrame z) := by
  let P : ι → ℝ → Prop := fun s c ↦
    ∀ (hs : s ∈ S) (z : Fin N → ℝ), z ≠ 0 → (∀ ν : Fin N, ν.1 < N - L s → z ν = 0) →
      c ≤ normalizedResolutionLoss (hLN s hs) K α (realToComplexFrame z)
  obtain ⟨c, hc_pos, hcP⟩ :=
    exists_pos_forall_mem_of_forall_exists_pos (P := P) hS
      (fun s _ _ _ hle hP hs z hz hsupp ↦ le_trans hle (hP hs z hz hsupp))
      (fun s hs ↦ by
        obtain ⟨cs, hcs_pos, hcs⟩ :=
          exists_pos_entropy_floor_single_real (hL s hs) (hLN s hs) hKcard hK hα
        exact ⟨cs, hcs_pos, fun _ z hz hsupp ↦ hcs z hz hsupp⟩)
  exact ⟨c, hc_pos, fun s hs z hz hsupp ↦ hcP s hs hs z hz hsupp⟩

/-- **Positive Discrete STFT Entropy Floor for Candidate Windowed Frames**:
For any finite nonempty candidate support bank $\mathcal{S}$ with window lengths
$L \colon \mathcal{S} \to \mathbb{N}$ satisfying $2 \le L(s) \le N$, any retained frequency bin set
$\mathcal{K}$ with $|\mathcal{K}| \ge 2$ and `RetainsUniqueRealBins K`, and positive quadrature
weights $\alpha_k > 0$ on $\mathcal{K}$, there exists a uniform constant $c > 0$ such that for every
$s \in \mathcal{S}$, every candidate taper $w_s$ satisfying `IsCandidateTaper N (L s) w_s`, and
every observation buffer $x \in \mathbb{R}^N$ with non-zero windowed frame
$\mathbf{z}_{m,s} = \mathbf{w}_{L_s} \odot \mathbf{x}_m \ne 0$,
`c ≤ normalizedResolutionLoss (hLN s hs) K α (realToComplexFrame (windowedFrame w_s x))`. -/
theorem exists_pos_entropy_floor_windowedFrame {ι : Type*} {N : ℕ} {S : Finset ι}
    (hS : S.Nonempty) {L : ι → ℕ} (hL : ∀ s ∈ S, 2 ≤ L s) (hLN : ∀ s ∈ S, L s ≤ N)
    {K : Finset (Fin N)} (hKcard : 2 ≤ K.card) (hK : RetainsUniqueRealBins K)
    {α : Fin N → ℝ} (hα : ∀ k ∈ K, 0 < α k) :
    ∃ c > 0, ∀ (s : ι) (hs : s ∈ S) (w : Fin N → ℝ), IsCandidateTaper N (L s) w →
      ∀ x : Fin N → ℝ, windowedFrame w x ≠ 0 →
        c ≤ normalizedResolutionLoss (hLN s hs) K α (realToComplexFrame (windowedFrame w x)) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_entropy_floor_real hS hL hLN hKcard hK hα
  refine ⟨c, hc_pos, fun s hs w hw x hwx ↦ ?_⟩
  exact hc s hs (windowedFrame w x) hwx (windowedFrame_eq_zero_of_lt hw x)

/-! ### Standardized Resolution Loss and Global 2-D Spectrogram Rényi Entropy -/

/-- Across-candidate empirical mean $\bar{\ell}_m = \frac{1}{|\mathcal{S}_m|} \sum_{j \in
\mathcal{S}_m} \ell_{m,j}$ of resolution scores across the active candidate set $\mathcal{S}_m$. -/
noncomputable def candidateMean {ι : Type*} (Sm : Finset ι) (ℓ : ι → ℝ) : ℝ :=
  (∑ j ∈ Sm, ℓ j) / (Sm.card : ℝ)

/-- Function-level definitional formula for `candidateMean`. -/
theorem candidateMean_def {ι : Type*} (Sm : Finset ι) :
    candidateMean Sm = fun ℓ : ι → ℝ ↦ (∑ j ∈ Sm, ℓ j) / (Sm.card : ℝ) := by rfl

/-- Pointwise evaluation formula for `candidateMean`. -/
@[simp, grind =]
theorem candidateMean_apply {ι : Type*} (Sm : Finset ι) (ℓ : ι → ℝ) :
    candidateMean Sm ℓ = (∑ j ∈ Sm, ℓ j) / (Sm.card : ℝ) := by rfl

/-- Across-candidate empirical standard deviation
$\sigma_m = \mathrm{std}_{j \in \mathcal{S}_m}(\ell_{m,j}) =
\sqrt{\frac{1}{|\mathcal{S}_m|} \sum_{j \in \mathcal{S}_m} (\ell_{m,j} - \bar{\ell}_m)^2}$. -/
noncomputable def candidateStd {ι : Type*} (Sm : Finset ι) (ℓ : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ j ∈ Sm, (ℓ j - candidateMean Sm ℓ) ^ 2) / (Sm.card : ℝ))

/-- Function-level definitional formula for `candidateStd`. -/
theorem candidateStd_def {ι : Type*} (Sm : Finset ι) :
    candidateStd Sm = fun ℓ : ι → ℝ ↦
      Real.sqrt ((∑ j ∈ Sm, (ℓ j - candidateMean Sm ℓ) ^ 2) / (Sm.card : ℝ)) := by rfl

/-- Pointwise evaluation formula for `candidateStd`. -/
@[simp, grind =]
theorem candidateStd_apply {ι : Type*} (Sm : Finset ι) (ℓ : ι → ℝ) :
    candidateStd Sm ℓ =
      Real.sqrt ((∑ j ∈ Sm, (ℓ j - candidateMean Sm ℓ) ^ 2) / (Sm.card : ℝ)) := by rfl

/-- The across-candidate standard deviation $\sigma_m$ is always nonnegative. -/
theorem candidateStd_nonneg {ι : Type*} (Sm : Finset ι) (ℓ : ι → ℝ) :
    0 ≤ candidateStd Sm ℓ := Real.sqrt_nonneg _

/-- Standardized resolution loss
$d_{m,s} = (\ell_{m,s} - \min_{j \in \mathcal{S}_m} \ell_{m,j}) / (\sigma_m + \epsilon)$ at frame
$m$ with stabilization parameter $\epsilon > 0$. -/
noncomputable def standardizedLoss {ι : Type*} (Sm : Finset ι) (hSm : Sm.Nonempty) (ε : ℝ)
    (ℓ : ι → ℝ) (s : ι) : ℝ :=
  (ℓ s - (Sm.image ℓ).min' (hSm.image ℓ)) / (candidateStd Sm ℓ + ε)

/-- Function-level definitional formula for `standardizedLoss`. -/
theorem standardizedLoss_def {ι : Type*} (Sm : Finset ι) (hSm : Sm.Nonempty) (ε : ℝ)
    (ℓ : ι → ℝ) :
    standardizedLoss Sm hSm ε ℓ = fun s : ι ↦
      (ℓ s - (Sm.image ℓ).min' (hSm.image ℓ)) / (candidateStd Sm ℓ + ε) := by rfl

/-- Pointwise evaluation formula for `standardizedLoss`. -/
@[simp, grind =]
theorem standardizedLoss_apply {ι : Type*} (Sm : Finset ι) (hSm : Sm.Nonempty) (ε : ℝ)
    (ℓ : ι → ℝ) (s : ι) :
    standardizedLoss Sm hSm ε ℓ s =
      (ℓ s - (Sm.image ℓ).min' (hSm.image ℓ)) / (candidateStd Sm ℓ + ε) := by rfl

/-- For every active candidate $s \in \mathcal{S}_m$ and stabilization parameter $\epsilon > 0$,
the standardized resolution loss is nonnegative: $d_{m,s} \ge 0$. -/
theorem standardizedLoss_nonneg {ι : Type*} (Sm : Finset ι) (hSm : Sm.Nonempty) {ε : ℝ}
    (hε : 0 < ε) (ℓ : ι → ℝ) {s : ι} (hs : s ∈ Sm) :
    0 ≤ standardizedLoss Sm hSm ε ℓ s := by
  classical
  rw [standardizedLoss_apply]
  have hmin : (Sm.image ℓ).min' (hSm.image ℓ) ≤ ℓ s :=
    Finset.min'_le (Sm.image ℓ) (ℓ s) (Finset.mem_image_of_mem ℓ hs)
  exact div_nonneg (sub_nonneg.mpr hmin)
    (le_of_lt (add_pos_of_nonneg_of_pos (candidateStd_nonneg Sm ℓ) hε))

/-- Any candidate $s \in \mathcal{S}_m$ minimizing the raw resolution loss $\ell_{m,j}$ across
$\mathcal{S}_m$ receives standardized resolution loss $d_{m,s} = 0$. -/
theorem standardizedLoss_eq_zero_of_isMinOn {ι : Type*} (Sm : Finset ι) (hSm : Sm.Nonempty)
    (ε : ℝ) (ℓ : ι → ℝ) {s : ι} (hs : s ∈ Sm) (hmin : ∀ j ∈ Sm, ℓ s ≤ ℓ j) :
    standardizedLoss Sm hSm ε ℓ s = 0 := by
  classical
  rw [standardizedLoss_apply]
  have hle1 : (Sm.image ℓ).min' (hSm.image ℓ) ≤ ℓ s :=
    Finset.min'_le (Sm.image ℓ) (ℓ s) (Finset.mem_image_of_mem ℓ hs)
  have hle2 : ℓ s ≤ (Sm.image ℓ).min' (hSm.image ℓ) := by
    refine Finset.le_min' (Sm.image ℓ) (hSm.image ℓ) (ℓ s) fun y hy ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hmin j hj
  rw [le_antisymm hle2 hle1, sub_self, zero_div]

/-- Normalized two-dimensional spectrogram energy probability mass function
$P_S[m, k] = |S[m, k]|^2 / \sum_{m', j} |S[m', j]|^2$ over the time-frequency grid
$\mathrm{Fin}\,M \times \mathrm{Fin}\,N$. -/
noncomputable def globalSpectrogramPMF {M N : ℕ} (S : Fin M → Fin N → ℂ)
    (p : Fin M × Fin N) : ℝ :=
  ‖S p.1 p.2‖ ^ 2 / ∑ q : Fin M × Fin N, ‖S q.1 q.2‖ ^ 2

/-- Function-level definitional formula for `globalSpectrogramPMF`. -/
theorem globalSpectrogramPMF_def {M N : ℕ} (S : Fin M → Fin N → ℂ) :
    globalSpectrogramPMF S = fun p : Fin M × Fin N ↦
      ‖S p.1 p.2‖ ^ 2 / ∑ q : Fin M × Fin N, ‖S q.1 q.2‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `globalSpectrogramPMF`. -/
@[simp, grind =]
theorem globalSpectrogramPMF_apply {M N : ℕ} (S : Fin M → Fin N → ℂ) (p : Fin M × Fin N) :
    globalSpectrogramPMF S p =
      ‖S p.1 p.2‖ ^ 2 / ∑ q : Fin M × Fin N, ‖S q.1 q.2‖ ^ 2 := by rfl

/-- For any spectrogram $S$ with at least one non-zero time-frequency coefficient $S[m, k] \ne 0$,
`globalSpectrogramPMF S` is a valid probability mass function on $\mathrm{Fin}\,M \times
\mathrm{Fin}\,N$. -/
theorem isFinPMF_globalSpectrogramPMF {M N : ℕ} {S : Fin M → Fin N → ℂ}
    (hS : ∃ (m : Fin M) (k : Fin N), S m k ≠ 0) :
    IsFinPMF (globalSpectrogramPMF S) :=
  ⟨fun _ ↦ div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), by
    obtain ⟨m₀, k₀, hmk⟩ := hS
    simp only [globalSpectrogramPMF_apply, ← Finset.sum_div]
    have hpos : 0 < ∑ q : Fin M × Fin N, ‖S q.1 q.2‖ ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨(m₀, k₀), Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hmk)⟩
    exact div_self hpos.ne'⟩

/-- Global two-dimensional spectrogram order-three Rényi entropy
$\mathcal{H}_3^{\mathrm{TF}}(S) = -\frac{1}{2} \log_2 \sum_{m, k}
\left(|S[m, k]|^2 / \sum_{m', j} |S[m', j]|^2\right)^3$. -/
noncomputable def globalSpectrogramRenyi3 {M N : ℕ} (S : Fin M → Fin N → ℂ) : ℝ :=
  renyiEntropy3 (globalSpectrogramPMF S)

/-- Function-level definitional formula for `globalSpectrogramRenyi3`. -/
theorem globalSpectrogramRenyi3_def {M N : ℕ} (S : Fin M → Fin N → ℂ) :
    globalSpectrogramRenyi3 S = renyiEntropy3 (globalSpectrogramPMF S) := by rfl

/-- Pointwise evaluation formula for `globalSpectrogramRenyi3`. -/
@[simp, grind =]
theorem globalSpectrogramRenyi3_apply {M N : ℕ} (S : Fin M → Fin N → ℂ) :
    globalSpectrogramRenyi3 S =
      -(1 / 2 : ℝ) * Real.logb 2 (∑ p : Fin M × Fin N, (globalSpectrogramPMF S p) ^ 3) :=
  renyiEntropy3_apply (globalSpectrogramPMF S)

/-- The two-dimensional spectrogram order-three Rényi entropy $\mathcal{H}_3^{\mathrm{TF}}(S)$ is
nonnegative for every non-zero spectrogram $S$. -/
theorem globalSpectrogramRenyi3_nonneg {M N : ℕ} {S : Fin M → Fin N → ℂ}
    (hS : ∃ (m : Fin M) (k : Fin N), S m k ≠ 0) :
    0 ≤ globalSpectrogramRenyi3 S :=
  renyiEntropy3_nonneg (isFinPMF_globalSpectrogramPMF hS)

/-! ### Non-Vacuity Witness -/

/-- Joint non-vacuity witness for the Positive Discrete STFT Entropy Floor hypotheses: with
$N = 4$, $\mathcal{S} = \{0, 1\}$, $L(s) = (s + 1) \cdot 2$, $\mathcal{K} =
\mathrm{standardRealUniqueBins}\,4$, unit weights $\alpha \equiv 1$, uniform taper
$w = \mathrm{uniformTaper}\,4\,(L\,0)$, and impulse signal $x = \mathbf{e}_3$, all conditions hold
jointly and yield a strictly positive entropy floor. -/
theorem entropyFloor_nonvacuous :
    let S : Finset ℕ := {0, 1}
    let L : ℕ → ℕ := fun s ↦ (s + 1) * 2
    let K := standardRealUniqueBins 4
    let α : Fin 4 → ℝ := fun _ ↦ 1
    let w := uniformTaper 4 (L 0)
    let x : Fin 4 → ℝ := Pi.single 3 1
    2 ≤ K.card ∧ RetainsUniqueRealBins K ∧ IsCandidateTaper 4 (L 0) w ∧
      windowedFrame w x ≠ 0 ∧
      ∃ c > 0, ∀ s ∈ S, ∀ (hLs : L s ≤ 4) (w' : Fin 4 → ℝ),
        IsCandidateTaper 4 (L s) w' → ∀ y : Fin 4 → ℝ, windowedFrame w' y ≠ 0 →
          c ≤ normalizedResolutionLoss hLs K α (realToComplexFrame (windowedFrame w' y)) := by
  intro S L K α w x
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  have hL : ∀ s ∈ S, 2 ≤ L s := by
    intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> decide
  have hLN : ∀ s ∈ S, L s ≤ 4 := by
    intro s hs; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> decide
  have hKcard : 2 ≤ K.card := by decide
  have hK : RetainsUniqueRealBins K := retainsUniqueRealBins_standardRealUniqueBins 4
  have hα : ∀ k ∈ K, 0 < α k := fun _ _ ↦ zero_lt_one
  have hw : IsCandidateTaper 4 (L 0) w :=
    isCandidateTaper_uniformTaper (by decide : 0 < L 0) (by decide : L 0 ≤ 4)
  have hwx : windowedFrame w x ≠ 0 := by
    intro h0
    have h3 := congr_fun h0 3
    simp [w, x, L, windowedFrame_apply, uniformTaper_apply] at h3
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_entropy_floor_windowedFrame hS hL hLN hKcard hK hα
  exact ⟨hKcard, hK, hw, hwx, c, hc_pos, fun s hs hLs w' hw' y hwy ↦ hc s hs w' hw' y hwy⟩

attribute [nolint defsWithUnderscore]
  analysisOp RetainsUniqueRealBins standardRealUniqueBins complexUnitSphere realUnitSphere
  candidateMean candidateStd standardizedLoss globalSpectrogramPMF globalSpectrogramRenyi3

end Papers.arxiv_2610_37795
