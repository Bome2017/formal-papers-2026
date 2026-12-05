module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis N. Páez-Chala, Alfred Peris,
   "Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime
   Transitions", arXiv:2610.29485, https://arxiv.org/abs/2610.29485. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WaveletMRA.DiscreteHaar.ATrous
public import PaperLib.Statistics.Dependence.SampleSpearman

/-!
# Scale-Wise Band-Energy Spearman Correlation (Section 4.4 and Section 7.4)

Formalization under standard Lean axioms of the scale-wise band-energy Spearman rank correlation
and undecomposed benchmark correlation from Section 4.4 and Section 7.4 of Dennis N. Páez-Chala
and Alfred Peris, *"Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of
Regime Transitions"* (`arXiv:2610.29485`):

1. **Causal Band-Energy Spearman Correlation (Section 4.4)**: rolling outer window
   `bandEnergySample` of length `W` collecting causal Haar *à trous* band energies `E_B^x(s)` over
   `I_t = {t - W + 1, ..., t}`, and `bandEnergyCorr` ($\rho_B(t)$), together with symmetry
   (`bandEnergyCorr_comm`), `[-1, 1]` bounds (`abs_bandEnergyCorr_le_one`,
   `bandEnergyCorr_mem_Icc`), invariance under strictly increasing marginal transformations
   (`bandEnergyCorr_comp_strictMono`), vanishing on constant band-energy windows
   (`bandEnergyCorr_const_left`, `bandEnergyCorr_const_right`), and strict causal receptive-field
   invariance (`bandEnergyCorr_causal`).
2. **Undecomposed Benchmark Correlation (Section 7.4, Table 3)**: rolling causal window
   `undecomposedWindowSample` and rank correlation `undecomposedCorr` evaluated on undecomposed
   series for direct comparison against band-specific correlations, with symmetry, `[-1, 1]`
   bounds, strictly increasing marginal invariance, and causal support invariance.

## Main declarations

- `Papers.arxiv_2610_29485.bandEnergySample`, `Papers.arxiv_2610_29485.bandEnergyCorr`,
  `Papers.arxiv_2610_29485.bandEnergyCorr_comm`,
  `Papers.arxiv_2610_29485.abs_bandEnergyCorr_le_one`,
  `Papers.arxiv_2610_29485.bandEnergyCorr_mem_Icc`,
  `Papers.arxiv_2610_29485.bandEnergyCorr_comp_strictMono`,
  `Papers.arxiv_2610_29485.bandEnergyCorr_const_left`,
  `Papers.arxiv_2610_29485.bandEnergyCorr_const_right`,
  `Papers.arxiv_2610_29485.bandEnergyCorr_causal`.
- `Papers.arxiv_2610_29485.undecomposedWindowSample`,
  `Papers.arxiv_2610_29485.undecomposedCorr`,
  `Papers.arxiv_2610_29485.undecomposedCorr_comm`,
  `Papers.arxiv_2610_29485.undecomposedCorr_mem_Icc`,
  `Papers.arxiv_2610_29485.undecomposedCorr_comp_strictMono`,
  `Papers.arxiv_2610_29485.undecomposedCorr_causal`.

## Source correspondence

From `AMM_MRA.tex`:
- Section 4.4: `bandEnergySample`, `bandEnergyCorr`,
  and properties.
- Section 7.4: `undecomposedWindowSample`, `undecomposedCorr`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29485

open PaperLib

section BandEnergyCorrelation

/-- Causal outer sample window of length `W` ending at time `t` collecting local Haar *à trous*
band energies `Analysis.atrousBandEnergy x B w (t + 1 - W + s)` over
`I_t = {t - W + 1, ..., t}`. -/
noncomputable def bandEnergySample (x : ℕ → ℝ) (B : Finset ℕ) (w W t : ℕ) : Fin W → ℝ :=
  fun s ↦ Analysis.atrousBandEnergy x B w (t + 1 - W + s)

/-- Definitional unfolding of `bandEnergySample`. -/
theorem bandEnergySample_def (x : ℕ → ℝ) (B : Finset ℕ) (w W t : ℕ) :
    bandEnergySample x B w W t =
      fun s : Fin W ↦ Analysis.atrousBandEnergy x B w (t + 1 - W + (s : ℕ)) := by rfl

/-- Coordinate evaluation of `bandEnergySample` at index `s : Fin W`. -/
@[simp]
theorem bandEnergySample_apply (x : ℕ → ℝ) (B : Finset ℕ) (w W t : ℕ) (s : Fin W) :
    bandEnergySample x B w W t s = Analysis.atrousBandEnergy x B w (t + 1 - W + (s : ℕ)) := by rfl

/-- On any constant signal `fun _ ↦ c`, every entry of `bandEnergySample` vanishes. -/
@[simp]
theorem bandEnergySample_const (c : ℝ) (B : Finset ℕ) (w W t : ℕ) :
    bandEnergySample (fun _ ↦ c) B w W t = fun _ ↦ 0 := by
  ext s
  simp

/-- Scale-wise band-energy Spearman rank correlation `ρ_B(t)` between two time series `x` and
`y` across scale band `B`, inner energy window `w`, and outer correlation window `W` at time `t`.
-/
noncomputable def bandEnergyCorr (x y : ℕ → ℝ) (B : Finset ℕ) (w W t : ℕ) : ℝ :=
  ProbabilityTheory.sampleSpearmanCorr
    (bandEnergySample x B w W t) (bandEnergySample y B w W t)

/-- Definitional unfolding of `bandEnergyCorr`. -/
theorem bandEnergyCorr_def (x y : ℕ → ℝ) (B : Finset ℕ) (w W t : ℕ) :
    bandEnergyCorr x y B w W t =
      ProbabilityTheory.sampleSpearmanCorr
        (bandEnergySample x B w W t) (bandEnergySample y B w W t) := by rfl

/-- Over an empty outer correlation window (`W = 0`), `bandEnergyCorr` vanishes. -/
@[simp]
theorem bandEnergyCorr_zero_outer (x y : ℕ → ℝ) (B : Finset ℕ) (w t : ℕ) :
    bandEnergyCorr x y B w 0 t = 0 := by
  rw [bandEnergyCorr_def]
  exact ProbabilityTheory.sampleSpearmanCorr_zero _ _

/-- Over an empty scale band `∅`, `bandEnergyCorr` vanishes. -/
@[simp]
theorem bandEnergyCorr_empty (x y : ℕ → ℝ) (w W t : ℕ) :
    bandEnergyCorr x y ∅ w W t = 0 := by
  have h0 : bandEnergySample x ∅ w W t = fun _ ↦ 0 := by
    ext s
    simp
  rw [bandEnergyCorr_def, h0]
  exact ProbabilityTheory.sampleSpearmanCorr_const_left 0 _

/-- Over an empty inner energy window (`w = 0`), `bandEnergyCorr` vanishes. -/
@[simp]
theorem bandEnergyCorr_zero_inner (x y : ℕ → ℝ) (B : Finset ℕ) (W t : ℕ) :
    bandEnergyCorr x y B 0 W t = 0 := by
  have h0 : bandEnergySample x B 0 W t = fun _ ↦ 0 := by
    ext s
    simp
  rw [bandEnergyCorr_def, h0]
  exact ProbabilityTheory.sampleSpearmanCorr_const_left 0 _

/-- Symmetry of scale-wise band-energy Spearman correlation in the two series `x` and `y`. -/
theorem bandEnergyCorr_comm (x y : ℕ → ℝ) (B : Finset ℕ) (w W t : ℕ) :
    bandEnergyCorr x y B w W t = bandEnergyCorr y x B w W t := by
  rw [bandEnergyCorr_def, bandEnergyCorr_def]
  exact ProbabilityTheory.sampleSpearmanCorr_comm _ _

/-- Absolute value bound `|bandEnergyCorr x y B w W t| ≤ 1`. -/
theorem abs_bandEnergyCorr_le_one (x y : ℕ → ℝ) (B : Finset ℕ) (w W t : ℕ) :
    |bandEnergyCorr x y B w W t| ≤ 1 := by
  rw [bandEnergyCorr_def]
  exact ProbabilityTheory.abs_sampleSpearmanCorr_le_one _ _

/-- Range bound `bandEnergyCorr x y B w W t ∈ Set.Icc (-1) 1`. -/
theorem bandEnergyCorr_mem_Icc (x y : ℕ → ℝ) (B : Finset ℕ) (w W t : ℕ) :
    bandEnergyCorr x y B w W t ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [bandEnergyCorr_def]
  exact ProbabilityTheory.sampleSpearmanCorr_mem_Icc _ _

/-- Invariance of `bandEnergyCorr` under strictly increasing transformations `φ, ψ : ℝ → ℝ`
applied to the two band-energy sequences over `I_t`. -/
theorem bandEnergyCorr_comp_strictMono {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (x y : ℕ → ℝ) (B : Finset ℕ) (w W t : ℕ) :
    ProbabilityTheory.sampleSpearmanCorr (φ ∘ bandEnergySample x B w W t)
      (ψ ∘ bandEnergySample y B w W t) = bandEnergyCorr x y B w W t := by
  rw [bandEnergyCorr_def]
  exact ProbabilityTheory.sampleSpearmanCorr_comp_strictMono hφ hψ _ _

/-- Vanishing of `bandEnergyCorr` when the first series' band-energy sequence is constant over
`I_t`. -/
theorem bandEnergyCorr_const_left {x y : ℕ → ℝ} {B : Finset ℕ} {w W t : ℕ}
    (hx : ∃ c : ℝ, ∀ s : Fin W, bandEnergySample x B w W t s = c) :
    bandEnergyCorr x y B w W t = 0 := by
  obtain ⟨c, hc⟩ := hx
  have hfun : bandEnergySample x B w W t = fun _ ↦ c := funext hc
  rw [bandEnergyCorr_def, hfun]
  exact ProbabilityTheory.sampleSpearmanCorr_const_left c _

/-- Vanishing of `bandEnergyCorr` when the second series' band-energy sequence is constant over
`I_t`. -/
theorem bandEnergyCorr_const_right {x y : ℕ → ℝ} {B : Finset ℕ} {w W t : ℕ}
    (hy : ∃ c : ℝ, ∀ s : Fin W, bandEnergySample y B w W t s = c) :
    bandEnergyCorr x y B w W t = 0 := by
  rw [bandEnergyCorr_comm]
  exact bandEnergyCorr_const_left hy

/-- Constant-signal vanishing on the left for `bandEnergyCorr`. -/
@[simp]
theorem bandEnergyCorr_const_signal_left (c : ℝ) (y : ℕ → ℝ) (B : Finset ℕ) (w W t : ℕ) :
    bandEnergyCorr (fun _ ↦ c) y B w W t = 0 :=
  bandEnergyCorr_const_left ⟨0, fun s ↦ by simp⟩

/-- Constant-signal vanishing on the right for `bandEnergyCorr`. -/
@[simp]
theorem bandEnergyCorr_const_signal_right (x : ℕ → ℝ) (c : ℝ) (B : Finset ℕ) (w W t : ℕ) :
    bandEnergyCorr x (fun _ ↦ c) B w W t = 0 :=
  bandEnergyCorr_const_right ⟨0, fun s ↦ by simp⟩

private lemma bandEnergySample_congr_window {x x' : ℕ → ℝ} {B : Finset ℕ} (hB : B.Nonempty)
    {w W t : ℕ} (hw : 1 ≤ w) (hW : 1 ≤ W) (ht : 2 ^ B.max' hB + w + W ≤ t + 2)
    (hx : ∀ s ∈ Finset.Icc (t + 2 - w - W - 2 ^ B.max' hB) t, x s = x' s) :
    bandEnergySample x B w W t = bandEnergySample x' B w W t := by
  ext s
  rw [bandEnergySample_apply, bandEnergySample_apply]
  refine Analysis.atrousBandEnergy_congr_window (J := B.max' hB)
    (fun j hj ↦ Finset.le_max' B j hj) fun u hu ↦ ?_
  rw [Finset.mem_Icc] at hu
  have hs : (s : ℕ) ≤ W - 1 := Nat.le_pred_of_lt s.isLt
  have hW1 : W - 1 + 1 = W := Nat.sub_add_cancel hW
  have hpow : 1 ≤ 2 ^ B.max' hB := Nat.one_le_two_pow
  refine hx u (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
  · omega
  · calc
      u ≤ t + 1 - W + (s : ℕ) := hu.2
      _ ≤ t + 1 - W + (W - 1) := Nat.add_le_add_left hs _
      _ = t := by omega

/-- Strict causality of `bandEnergyCorr`: for a nonempty scale band `B`, `1 ≤ w`, `1 ≤ W`, and
`2 ^ B.max' hB + w + W ≤ t + 2`, `bandEnergyCorr x y B w W t` depends only on the historical values
of `x` and `y` in `Finset.Icc (t + 2 - w - W - 2 ^ B.max' hB) t`. -/
theorem bandEnergyCorr_causal {x x' y y' : ℕ → ℝ} {B : Finset ℕ} (hB : B.Nonempty)
    {w W t : ℕ} (hw : 1 ≤ w) (hW : 1 ≤ W) (ht : 2 ^ B.max' hB + w + W ≤ t + 2)
    (hx : ∀ s ∈ Finset.Icc (t + 2 - w - W - 2 ^ B.max' hB) t, x s = x' s)
    (hy : ∀ s ∈ Finset.Icc (t + 2 - w - W - 2 ^ B.max' hB) t, y s = y' s) :
    bandEnergyCorr x y B w W t = bandEnergyCorr x' y' B w W t := by
  rw [bandEnergyCorr_def, bandEnergyCorr_def,
    bandEnergySample_congr_window hB hw hW ht hx,
    bandEnergySample_congr_window hB hw hW ht hy]

/-- Rolling causal sample window `fun s : Fin W ↦ x (t + 1 - W + s)` for the undecomposed
comparison series in Section 7.4. -/
def undecomposedWindowSample (x : ℕ → ℝ) (W t : ℕ) : Fin W → ℝ :=
  fun s ↦ x (t + 1 - W + s)

/-- Definitional unfolding of `undecomposedWindowSample`. -/
theorem undecomposedWindowSample_def (x : ℕ → ℝ) (W t : ℕ) :
    undecomposedWindowSample x W t = fun s : Fin W ↦ x (t + 1 - W + (s : ℕ)) := by rfl

/-- Coordinate evaluation of `undecomposedWindowSample`. -/
@[simp]
theorem undecomposedWindowSample_apply (x : ℕ → ℝ) (W t : ℕ) (s : Fin W) :
    undecomposedWindowSample x W t s = x (t + 1 - W + (s : ℕ)) := by rfl

/-- Spearman rank correlation between two undecomposed time series `x` and `y` over the causal
rolling window `I_t = {t - W + 1, ..., t}` (Section 7.4, Table 3). -/
noncomputable def undecomposedCorr (x y : ℕ → ℝ) (W t : ℕ) : ℝ :=
  ProbabilityTheory.sampleSpearmanCorr
    (undecomposedWindowSample x W t) (undecomposedWindowSample y W t)

/-- Definitional unfolding of `undecomposedCorr`. -/
theorem undecomposedCorr_def (x y : ℕ → ℝ) (W t : ℕ) :
    undecomposedCorr x y W t =
      ProbabilityTheory.sampleSpearmanCorr
        (undecomposedWindowSample x W t) (undecomposedWindowSample y W t) := by rfl

/-- Over an empty window (`W = 0`), `undecomposedCorr` vanishes. -/
@[simp]
theorem undecomposedCorr_zero (x y : ℕ → ℝ) (t : ℕ) :
    undecomposedCorr x y 0 t = 0 := by
  rw [undecomposedCorr_def]
  exact ProbabilityTheory.sampleSpearmanCorr_zero _ _

/-- Symmetry of `undecomposedCorr`. -/
theorem undecomposedCorr_comm (x y : ℕ → ℝ) (W t : ℕ) :
    undecomposedCorr x y W t = undecomposedCorr y x W t := by
  rw [undecomposedCorr_def, undecomposedCorr_def]
  exact ProbabilityTheory.sampleSpearmanCorr_comm _ _

/-- Range bound `undecomposedCorr x y W t ∈ Set.Icc (-1) 1`. -/
theorem undecomposedCorr_mem_Icc (x y : ℕ → ℝ) (W t : ℕ) :
    undecomposedCorr x y W t ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [undecomposedCorr_def]
  exact ProbabilityTheory.sampleSpearmanCorr_mem_Icc _ _

/-- Invariance of `undecomposedCorr` under strictly increasing marginal transformations. -/
theorem undecomposedCorr_comp_strictMono {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (x y : ℕ → ℝ) (W t : ℕ) :
    ProbabilityTheory.sampleSpearmanCorr (φ ∘ undecomposedWindowSample x W t)
      (ψ ∘ undecomposedWindowSample y W t) = undecomposedCorr x y W t := by
  rw [undecomposedCorr_def]
  exact ProbabilityTheory.sampleSpearmanCorr_comp_strictMono hφ hψ _ _

/-- Strict causality of `undecomposedCorr`: for `W ≤ t + 1`, `undecomposedCorr x y W t`
depends only on observations in `Finset.Icc (t + 1 - W) t`. -/
theorem undecomposedCorr_causal {x x' y y' : ℕ → ℝ} {W t : ℕ} (ht : W ≤ t + 1)
    (hx : ∀ s ∈ Finset.Icc (t + 1 - W) t, x s = x' s)
    (hy : ∀ s ∈ Finset.Icc (t + 1 - W) t, y s = y' s) :
    undecomposedCorr x y W t = undecomposedCorr x' y' W t := by
  have hxw : undecomposedWindowSample x W t = undecomposedWindowSample x' W t := by
    ext s
    rw [undecomposedWindowSample_apply, undecomposedWindowSample_apply]
    refine hx _ (Finset.mem_Icc.mpr ?_)
    have hs : (s : ℕ) ≤ W - 1 := Nat.le_pred_of_lt s.isLt
    omega
  have hyw : undecomposedWindowSample y W t = undecomposedWindowSample y' W t := by
    ext s
    rw [undecomposedWindowSample_apply, undecomposedWindowSample_apply]
    refine hy _ (Finset.mem_Icc.mpr ?_)
    have hs : (s : ℕ) ≤ W - 1 := Nat.le_pred_of_lt s.isLt
    omega
  rw [undecomposedCorr_def, undecomposedCorr_def, hxw, hyw]

end BandEnergyCorrelation

end Papers.arxiv_2610_29485
