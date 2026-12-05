module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Xu, Chun Li, Siyuan Qiu, Zeyan Li,
   Jianfeng Xu, "SemRD-V2X: Closure-Guided Communication with Bounded Inference for Cooperative
   Perception", arXiv:2609.34353 (v1), https://arxiv.org/abs/2609.34353. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2609_34353.SupportSelection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Training Objectives, Analytical Frame Payload, and Communication Break-Even

This module formalizes the training objectives, analytical inference payload, and link-rate
crossover equations of SemRD-V2X:

1. **Score-concentration entropy regularizer (`scoreSoftmaxWeight`, `scoreSoftmaxPMF`,
   `rateRegLoss`)**: maps spatial scores $\alpha_i$ to Boltzmann weights
   $\mathbf{q}_i = \mathrm{softmax}(\alpha_i / \tau)$ and defines
   $$\mathcal{L}_{\mathrm{rate}} = \frac{\rho}{N_r} \sum_{i \in \mathcal{A}_r}
   \frac{H(\mathbf{q}_i)}{\log(H W)},$$
   proving $0 \le \mathcal{L}_{\mathrm{rate}} \le \rho$ (for $1 < H W$, $0 < N_r$, $0 \le \rho$)
   with equality $\mathcal{L}_{\mathrm{rate}} = \rho$ on spatially uniform scores.
2. **Omitted-region Smooth-$L_1$ reconstruction loss (`smoothL1`, `recDenominator`, `recLoss`,
   `totalLoss`)**: defines elementwise Smooth-$L_1$, the guarded denominator
   $Z_{\mathrm{rec}} = \max\{C \sum_{i,h,w} \mathbf{W}_i(h, w), 1\} \ge 1$, the weighted
   omitted-region loss $\mathcal{L}_{\mathrm{rec}}$, and the combined objective
   $\mathcal{L} = \mathcal{L}_{\mathrm{det}} + \lambda_{\mathrm{rate}} \mathcal{L}_{\mathrm{rate}}
   + \lambda_{\mathrm{rec}} \mathcal{L}_{\mathrm{rec}}$.
3. **Analytical transmitted frame payload (`analyticalFrameBytes`)**: formalizes
   $$B_{\mathrm{frame}} = \sum_{i \in \mathcal{A}_r} \left(|\widehat{A}_i| \frac{C_z b}{8} +
   \mathbb{I}[\rho < 1] \frac{H W b_{\mathrm{mask}}}{8}\right)$$
   (with $b_{\mathrm{mask}} = 1$), proving nonnegativity, monotonicity on $[0, 1)$, and strict
   compression relative to full-support transmission ($\rho = 1$).
4. **Analytical communication-computation crossover (`commTimeSec`, `breakEvenGoodput`,
   `comm_saving_gt_comp_iff`)**: proves that sequential serialization savings exceed compute
   overhead $\Delta T_{\mathrm{comp}}$ if and only if link goodput lies below the break-even
   threshold $R_{\mathrm{BE}} = 8 (B_0 - B_1) / \Delta T_{\mathrm{comp}}$.

## Main declarations

- `Papers.«arxiv-2609.34353».scoreSoftmaxWeight`, `Papers.«arxiv-2609.34353».scoreSoftmaxPMF`,
  `Papers.«arxiv-2609.34353».rateRegLoss`, `Papers.«arxiv-2609.34353».rateRegLoss_nonneg`,
  `Papers.«arxiv-2609.34353».rateRegLoss_le_rho`,
  `Papers.«arxiv-2609.34353».rateRegLoss_eq_rho_of_const`
- `Papers.«arxiv-2609.34353».smoothL1`, `Papers.«arxiv-2609.34353».smoothL1_nonneg`,
  `Papers.«arxiv-2609.34353».smoothL1_eq_zero_iff`, `Papers.«arxiv-2609.34353».smoothL1_le_abs`
- `Papers.«arxiv-2609.34353».recDenominator`, `Papers.«arxiv-2609.34353».one_le_recDenominator`,
  `Papers.«arxiv-2609.34353».recLoss`, `Papers.«arxiv-2609.34353».recLoss_nonneg`,
  `Papers.«arxiv-2609.34353».recLoss_le_bound`, `Papers.«arxiv-2609.34353».totalLoss`
- `Papers.«arxiv-2609.34353».analyticalFrameBytes`,
  `Papers.«arxiv-2609.34353».analyticalFrameBytes_nonneg`,
  `Papers.«arxiv-2609.34353».analyticalFrameBytes_mono_of_lt_one`,
  `Papers.«arxiv-2609.34353».analyticalFrameBytes_at_one`,
  `Papers.«arxiv-2609.34353».analyticalFrameBytes_lt_full`
- `Papers.«arxiv-2609.34353».commTimeSec`, `Papers.«arxiv-2609.34353».breakEvenGoodput`,
  `Papers.«arxiv-2609.34353».comm_saving_gt_comp_iff`,
  `Papers.«arxiv-2609.34353».example_payload_compression`

## Source correspondence

In `paper.tex` (`arXiv:2609.34353v1`, Sections 3.5 and 4.2):
- `\label{eq:method_loss}`: `totalLoss`.
- `\label{eq:method_rate}`: `scoreSoftmaxWeight`, `scoreSoftmaxPMF`, `rateRegLoss`,
  `rateRegLoss_nonneg`, `rateRegLoss_le_rho`, `rateRegLoss_eq_rho_of_const`.
- `\label{eq:method_rec}`: `smoothL1`, `recDenominator`, `one_le_recDenominator`, `recLoss`,
  `recLoss_nonneg`, `recLoss_le_bound`.
- `\label{eq:method_payload}`: `analyticalFrameBytes`, `analyticalFrameBytes_nonneg`,
  `analyticalFrameBytes_mono_of_lt_one`, `analyticalFrameBytes_at_one`,
  `analyticalFrameBytes_lt_full`.
- Matched payload and latency crossover (Section 4.2, `\label{sec:exp-latency}`): `commTimeSec`,
  `breakEvenGoodput`, `comm_saving_gt_comp_iff`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory

namespace Papers.arxiv_2609_34353

section ScoreConcentrationLoss

/-- Temperature-scaled spatial softmax weights
$\mathbf{q}_i = \mathrm{softmax}(\alpha_i / \tau)$ on `Fin H × Fin W`. -/
def scoreSoftmaxWeight {H W : ℕ} (α : SpatialMask H W) (τ : ℝ) : SpatialMask H W :=
  fun h w ↦ Finset.univ.softmax (fun p : Fin H × Fin W ↦ α p.1 p.2 / τ) (h, w)

/-- Definitional unfolding of `scoreSoftmaxWeight`. -/
lemma scoreSoftmaxWeight_def {H W : ℕ} (α : SpatialMask H W) (τ : ℝ) (h : Fin H) (w : Fin W) :
    scoreSoftmaxWeight α τ h w =
      Finset.univ.softmax (fun p : Fin H × Fin W ↦ α p.1 p.2 / τ) (h, w) := rfl

lemma scoreSoftmaxWeight_nonneg {H W : ℕ} (α : SpatialMask H W) (τ : ℝ) (h : Fin H) (w : Fin W) :
    0 ≤ scoreSoftmaxWeight α τ h w :=
  Finset.softmax_nonneg _ _ (h, w)

/-- Spatial softmax probability mass function $\mathbf{q}_i \in \mathrm{PMF}(\mathrm{Fin}\,H \times
\mathrm{Fin}\,W)$ when `0 < H` and `0 < W`. -/
def scoreSoftmaxPMF {H W : ℕ} (hH : 0 < H) (hW : 0 < W) (α : SpatialMask H W) (τ : ℝ) :
    PMF (Fin H × Fin W) :=
  PMF.ofFintype (fun p : Fin H × Fin W ↦ ENNReal.ofReal (scoreSoftmaxWeight α τ p.1 p.2))
    (by
      have hne : (Finset.univ : Finset (Fin H × Fin W)).Nonempty :=
        ⟨(⟨0, hH⟩, ⟨0, hW⟩), Finset.mem_univ _⟩
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ scoreSoftmaxWeight_nonneg α τ p.1 p.2)]
      have hsum : (∑ p : Fin H × Fin W, scoreSoftmaxWeight α τ p.1 p.2) = 1 :=
        Finset.sum_softmax hne (fun p : Fin H × Fin W ↦ α p.1 p.2 / τ)
      rw [hsum, ENNReal.ofReal_one])

@[simp, grind =]
lemma toReal_scoreSoftmaxPMF_apply {H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (α : SpatialMask H W) (τ : ℝ) (p : Fin H × Fin W) :
    (scoreSoftmaxPMF hH hW α τ p).toReal = scoreSoftmaxWeight α τ p.1 p.2 := by
  rw [scoreSoftmaxPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (scoreSoftmaxWeight_nonneg α τ p.1 p.2)]

/-- Score-concentration entropy regularizer
$\mathcal{L}_{\mathrm{rate}} = \frac{\rho}{N_r} \sum_{i \in \mathcal{A}_r}
\frac{H(\mathbf{q}_i)}{\log(H W)}$. -/
def rateRegLoss {Nr H W : ℕ} (hH : 0 < H) (hW : 0 < W) (ρ τ : ℝ)
    (scores : Fin Nr → SpatialMask H W) : ℝ :=
  (ρ / (Nr : ℝ)) *
    ∑ i : Fin Nr,
      pmfShannonEntropyReal (scoreSoftmaxPMF hH hW (scores i) τ) / Real.log ((H * W : ℕ) : ℝ)

/-- Definitional unfolding of `rateRegLoss`. -/
lemma rateRegLoss_def {Nr H W : ℕ} (hH : 0 < H) (hW : 0 < W) (ρ τ : ℝ)
    (scores : Fin Nr → SpatialMask H W) :
    rateRegLoss hH hW ρ τ scores =
      (ρ / (Nr : ℝ)) *
        ∑ i : Fin Nr,
          pmfShannonEntropyReal (scoreSoftmaxPMF hH hW (scores i) τ) /
            Real.log ((H * W : ℕ) : ℝ) := rfl

/-- For `0 ≤ ρ`, `0 < H`, and `0 < W`, `rateRegLoss` is nonnegative. -/
theorem rateRegLoss_nonneg {Nr H W : ℕ} (hH : 0 < H) (hW : 0 < W) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (τ : ℝ) (scores : Fin Nr → SpatialMask H W) :
    0 ≤ rateRegLoss hH hW ρ τ scores := by
  rw [rateRegLoss_def]
  have hHW1 : (1 : ℝ) ≤ ((H * W : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hH hW
  have hlog_nn : 0 ≤ Real.log ((H * W : ℕ) : ℝ) := Real.log_nonneg hHW1
  refine mul_nonneg (div_nonneg hρ (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun i _ ↦
    div_nonneg (pmfShannonEntropyReal_nonneg _) hlog_nn

/-- For `0 ≤ ρ`, `0 < Nr`, and `1 < H * W`, `rateRegLoss` never exceeds `ρ`. -/
theorem rateRegLoss_le_rho {Nr H W : ℕ} (hH : 0 < H) (hW : 0 < W) (hNr : 0 < Nr)
    (hHW : 1 < H * W) {ρ : ℝ} (hρ : 0 ≤ ρ) (τ : ℝ)
    (scores : Fin Nr → SpatialMask H W) :
    rateRegLoss hH hW ρ τ scores ≤ ρ := by
  rw [rateRegLoss_def]
  have hHW_gt1 : (1 : ℝ) < ((H * W : ℕ) : ℝ) := by exact_mod_cast hHW
  have hlog_pos : 0 < Real.log ((H * W : ℕ) : ℝ) := Real.log_pos hHW_gt1
  have hNr_pos : (0 : ℝ) < (Nr : ℝ) := Nat.cast_pos.2 hNr
  have hterm_le : ∀ i : Fin Nr,
      pmfShannonEntropyReal (scoreSoftmaxPMF hH hW (scores i) τ) /
        Real.log ((H * W : ℕ) : ℝ) ≤ 1 := fun i ↦ by
    rw [div_le_one hlog_pos]
    have hcard := pmfShannonEntropyReal_le_log_card (scoreSoftmaxPMF hH hW (scores i) τ)
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  have hsum_le : (∑ i : Fin Nr,
      pmfShannonEntropyReal (scoreSoftmaxPMF hH hW (scores i) τ) /
        Real.log ((H * W : ℕ) : ℝ)) ≤ (Nr : ℝ) := by
    calc (∑ i : Fin Nr,
          pmfShannonEntropyReal (scoreSoftmaxPMF hH hW (scores i) τ) /
            Real.log ((H * W : ℕ) : ℝ))
        ≤ ∑ _ : Fin Nr, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (Nr : ℝ) := by simp
  calc (ρ / (Nr : ℝ)) *
        ∑ i : Fin Nr,
          pmfShannonEntropyReal (scoreSoftmaxPMF hH hW (scores i) τ) /
            Real.log ((H * W : ℕ) : ℝ)
      ≤ (ρ / (Nr : ℝ)) * (Nr : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg hρ hNr_pos.le)
    _ = ρ := div_mul_cancel₀ ρ hNr_pos.ne'

/-- When all spatial scores are constant across `(h, w)`, `rateRegLoss` attains its maximum
value `ρ`. -/
theorem rateRegLoss_eq_rho_of_const {Nr H W : ℕ} (hH : 0 < H) (hW : 0 < W) (hNr : 0 < Nr)
    (hHW : 1 < H * W) (ρ τ c : ℝ) (scores : Fin Nr → SpatialMask H W)
    (hconst : ∀ i h w, scores i h w = c) :
    rateRegLoss hH hW ρ τ scores = ρ := by
  rw [rateRegLoss_def]
  have hHW_gt1 : (1 : ℝ) < ((H * W : ℕ) : ℝ) := by exact_mod_cast hHW
  have hlog_pos : 0 < Real.log ((H * W : ℕ) : ℝ) := Real.log_pos hHW_gt1
  have hNr_pos : (0 : ℝ) < (Nr : ℝ) := Nat.cast_pos.2 hNr
  have hne : (Finset.univ : Finset (Fin H × Fin W)).Nonempty :=
    ⟨(⟨0, hH⟩, ⟨0, hW⟩), Finset.mem_univ _⟩
  have hne_type : Nonempty (Fin H × Fin W) := ⟨(⟨0, hH⟩, ⟨0, hW⟩)⟩
  have hterm_eq : ∀ i : Fin Nr,
      pmfShannonEntropyReal (scoreSoftmaxPMF hH hW (scores i) τ) /
        Real.log ((H * W : ℕ) : ℝ) = 1 := fun i ↦ by
    have hunif : scoreSoftmaxPMF hH hW (scores i) τ = PMF.uniformFintype (Fin H × Fin W) := by
      ext p
      rw [← ENNReal.toReal_eq_toReal_iff'
        ((scoreSoftmaxPMF hH hW (scores i) τ).apply_ne_top p)
        ((PMF.uniformFintype (Fin H × Fin W)).apply_ne_top p),
        toReal_scoreSoftmaxPMF_apply, scoreSoftmaxWeight_def]
      have hfn : (fun q : Fin H × Fin W ↦ scores i q.1 q.2 / τ) = fun _ ↦ c / τ := by
        funext q
        rw [hconst i q.1 q.2]
      rw [hfn, Finset.softmax_const hne (c / τ) p, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, PMF.uniformFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hunif, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, div_self hlog_pos.ne']
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_mul_cancel₀ ρ hNr_pos.ne'

end ScoreConcentrationLoss

section ReconstructionAndTotalLoss

/-- Elementwise Smooth-$L_1$ loss $\ell_{\mathrm{SL1}}(x, y)$ with transition scale $\beta > 0$. -/
def smoothL1 (β : ℝ) (x y : ℝ) : ℝ :=
  if |x - y| < β then (x - y) ^ 2 / (2 * β) else |x - y| - β / 2

/-- Definitional unfolding of `smoothL1`. -/
lemma smoothL1_def (β : ℝ) (x y : ℝ) :
    smoothL1 β x y = if |x - y| < β then (x - y) ^ 2 / (2 * β) else |x - y| - β / 2 := rfl

/-- Smooth-$L_1$ loss is nonnegative whenever `0 < β`. -/
theorem smoothL1_nonneg {β : ℝ} (hβ : 0 < β) (x y : ℝ) :
    0 ≤ smoothL1 β x y := by
  rw [smoothL1_def]
  split_ifs with hlt
  · positivity
  · push Not at hlt
    linarith

/-- Smooth-$L_1$ loss vanishes if and only if `x = y` (when `0 < β`). -/
theorem smoothL1_eq_zero_iff {β : ℝ} (hβ : 0 < β) (x y : ℝ) :
    smoothL1 β x y = 0 ↔ x = y := by
  rw [smoothL1_def]
  split_ifs with hlt
  · rw [div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h ↦ h.resolve_right (by linarith), fun h ↦ Or.inl h⟩
  · push Not at hlt
    constructor
    · intro h0
      exfalso
      linarith
    · intro hxy
      subst hxy
      simp at hlt
      linarith

/-- Smooth-$L_1$ loss is bounded above by the absolute difference `|x - y|`. -/
theorem smoothL1_le_abs {β : ℝ} (hβ : 0 < β) (x y : ℝ) :
    smoothL1 β x y ≤ |x - y| := by
  rw [smoothL1_def]
  split_ifs with hlt
  · rw [div_le_iff₀ (by linarith)]
    have hsq : (x - y) ^ 2 = |x - y| * |x - y| := by rw [← sq_abs, sq]
    rw [hsq]
    nlinarith [abs_nonneg (x - y)]
  · linarith

/-- Guarded denominator $Z_{\mathrm{rec}} = \max\{C \sum_{i \in \mathcal{A}_r} \sum_{h, w}
(1 - \mathbf{S}_i(h, w)), 1\}$. -/
def recDenominator (C : ℕ) {Nr H W : ℕ} (S : Fin Nr → SpatialMask H W) : ℝ :=
  max ((C : ℝ) * ∑ i : Fin Nr, ∑ h : Fin H, ∑ w : Fin W, (1 - S i h w)) 1

/-- Definitional unfolding of `recDenominator`. -/
lemma recDenominator_def (C : ℕ) {Nr H W : ℕ} (S : Fin Nr → SpatialMask H W) :
    recDenominator C S =
      max ((C : ℝ) * ∑ i : Fin Nr, ∑ h : Fin H, ∑ w : Fin W, (1 - S i h w)) 1 := rfl

/-- The reconstruction denominator `recDenominator` is always at least `1`. -/
theorem one_le_recDenominator (C : ℕ) {Nr H W : ℕ} (S : Fin Nr → SpatialMask H W) :
    1 ≤ recDenominator C S :=
  le_max_right _ 1

theorem recDenominator_pos (C : ℕ) {Nr H W : ℕ} (S : Fin Nr → SpatialMask H W) :
    0 < recDenominator C S :=
  zero_lt_one.trans_le (one_le_recDenominator C S)

/-- Omitted-region reconstruction supervision loss $\mathcal{L}_{\mathrm{rec}}$ weighted by
$\mathbf{W}_i = 1 - \mathbf{S}_i$. -/
def recLoss (β : ℝ) {C Nr H W : ℕ} (S : Fin Nr → SpatialMask H W)
    (X_rec F : Fin Nr → BEVFeature C H W) : ℝ :=
  (∑ i : Fin Nr, ∑ c : Fin C, ∑ h : Fin H, ∑ w : Fin W,
    (1 - S i h w) * smoothL1 β (X_rec i c h w) (F i c h w)) / recDenominator C S

/-- Definitional unfolding of `recLoss`. -/
lemma recLoss_def (β : ℝ) {C Nr H W : ℕ} (S : Fin Nr → SpatialMask H W)
    (X_rec F : Fin Nr → BEVFeature C H W) :
    recLoss β S X_rec F =
      (∑ i : Fin Nr, ∑ c : Fin C, ∑ h : Fin H, ∑ w : Fin W,
        (1 - S i h w) * smoothL1 β (X_rec i c h w) (F i c h w)) / recDenominator C S := rfl

/-- When `S i h w ≤ 1` everywhere and `0 < β`, `recLoss` is nonnegative. -/
theorem recLoss_nonneg {β : ℝ} (hβ : 0 < β) {C Nr H W : ℕ} {S : Fin Nr → SpatialMask H W}
    (hS : ∀ i h w, S i h w ≤ 1) (X_rec F : Fin Nr → BEVFeature C H W) :
    0 ≤ recLoss β S X_rec F := by
  rw [recLoss_def]
  refine div_nonneg ?_ (recDenominator_pos C S).le
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun w _ ↦
      mul_nonneg (sub_nonneg.2 (hS i h w)) (smoothL1_nonneg hβ _ _)

/-- If `|X_rec i c h w - F i c h w| ≤ M` everywhere (with `0 ≤ M`), `S i h w ≤ 1`, and `0 < β`,
then `recLoss β S X_rec F ≤ M`. -/
theorem recLoss_le_bound {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) {C Nr H W : ℕ}
    {S : Fin Nr → SpatialMask H W} (hS : ∀ i h w, S i h w ≤ 1)
    {X_rec F : Fin Nr → BEVFeature C H W}
    (herr : ∀ i c h w, |X_rec i c h w - F i c h w| ≤ M) :
    recLoss β S X_rec F ≤ M := by
  rw [recLoss_def, div_le_iff₀ (recDenominator_pos C S)]
  have hsum_le :
      (∑ i : Fin Nr, ∑ c : Fin C, ∑ h : Fin H, ∑ w : Fin W,
        (1 - S i h w) * smoothL1 β (X_rec i c h w) (F i c h w)) ≤
        ((C : ℝ) * ∑ i : Fin Nr, ∑ h : Fin H, ∑ w : Fin W, (1 - S i h w)) * M := by
    have hinner : ∀ i : Fin Nr,
        (∑ c : Fin C, ∑ h : Fin H, ∑ w : Fin W,
          (1 - S i h w) * smoothL1 β (X_rec i c h w) (F i c h w)) ≤
          (C : ℝ) * (∑ h : Fin H, ∑ w : Fin W, (1 - S i h w)) * M := fun i ↦ by
      have hc_le : ∀ c : Fin C,
          (∑ h : Fin H, ∑ w : Fin W, (1 - S i h w) * smoothL1 β (X_rec i c h w) (F i c h w)) ≤
            (∑ h : Fin H, ∑ w : Fin W, (1 - S i h w)) * M := fun c ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun h _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          ((smoothL1_le_abs hβ _ _).trans (herr i c h w)) (sub_nonneg.2 (hS i h w))
      calc (∑ c : Fin C, ∑ h : Fin H, ∑ w : Fin W,
            (1 - S i h w) * smoothL1 β (X_rec i c h w) (F i c h w))
          ≤ ∑ _ : Fin C, ((∑ h : Fin H, ∑ w : Fin W, (1 - S i h w)) * M) :=
            Finset.sum_le_sum fun c _ ↦ hc_le c
        _ = (C : ℝ) * (∑ h : Fin H, ∑ w : Fin W, (1 - S i h w)) * M := by
            simp [mul_assoc]
    calc (∑ i : Fin Nr, ∑ c : Fin C, ∑ h : Fin H, ∑ w : Fin W,
          (1 - S i h w) * smoothL1 β (X_rec i c h w) (F i c h w))
        ≤ ∑ i : Fin Nr, ((C : ℝ) * (∑ h : Fin H, ∑ w : Fin W, (1 - S i h w)) * M) :=
          Finset.sum_le_sum fun i _ ↦ hinner i
      _ = ((C : ℝ) * ∑ i : Fin Nr, ∑ h : Fin H, ∑ w : Fin W, (1 - S i h w)) * M := by
          rw [← Finset.sum_mul, Finset.mul_sum]
  rw [recDenominator_def, mul_comm M]
  exact hsum_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ 1) hM)

/-- Combined multi-task training objective
$\mathcal{L} = \mathcal{L}_{\mathrm{det}} + \lambda_{\mathrm{rate}} \mathcal{L}_{\mathrm{rate}}
+ \lambda_{\mathrm{rec}} \mathcal{L}_{\mathrm{rec}}$. -/
def totalLoss (lossDet lamRate lamRec lossRate lossRec : ℝ) : ℝ :=
  lossDet + lamRate * lossRate + lamRec * lossRec

/-- Definitional unfolding of `totalLoss`. -/
lemma totalLoss_def (lossDet lamRate lamRec lossRate lossRec : ℝ) :
    totalLoss lossDet lamRate lamRec lossRate lossRec =
      lossDet + lamRate * lossRate + lamRec * lossRec := rfl

end ReconstructionAndTotalLoss

section PayloadAndCrossover

/-- Analytical transmitted frame payload in bytes (Eq. `\label{eq:method_payload}`):
$B_{\mathrm{frame}} = \sum_{i \in \mathcal{A}_r} \left(k \frac{C_z b}{8} +
\mathbb{I}[\rho < 1] \frac{H W}{8}\right)$ with $b_{\mathrm{mask}} = 1$. -/
def analyticalFrameBytes (Nr H W Cz b : ℕ) (ρ : ℝ) : ℝ :=
  (Nr : ℝ) *
    (((spatialBudget ρ H W * Cz * b : ℕ) : ℝ) / 8 +
      if ρ < 1 then ((H * W : ℕ) : ℝ) / 8 else 0)

/-- Definitional unfolding of `analyticalFrameBytes`. -/
lemma analyticalFrameBytes_def (Nr H W Cz b : ℕ) (ρ : ℝ) :
    analyticalFrameBytes Nr H W Cz b ρ =
      (Nr : ℝ) *
        (((spatialBudget ρ H W * Cz * b : ℕ) : ℝ) / 8 +
          if ρ < 1 then ((H * W : ℕ) : ℝ) / 8 else 0) := rfl

/-- Analytical frame payload is always nonnegative. -/
theorem analyticalFrameBytes_nonneg (Nr H W Cz b : ℕ) (ρ : ℝ) :
    0 ≤ analyticalFrameBytes Nr H W Cz b ρ := by
  rw [analyticalFrameBytes_def]
  refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) ?_)
  split_ifs <;> positivity

/-- Analytical frame payload is non-decreasing in the spatial budget fraction `ρ` on `[0, 1)`. -/
theorem analyticalFrameBytes_mono_of_lt_one (Nr H W Cz b : ℕ) {ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    analyticalFrameBytes Nr H W Cz b ρ₁ ≤ analyticalFrameBytes Nr H W Cz b ρ₂ := by
  have hρ₁ : ρ₁ < 1 := lt_of_le_of_lt hρ hρ₂
  rw [analyticalFrameBytes_def, analyticalFrameBytes_def, ite_eq_left hρ₁, ite_eq_left hρ₂]
  have hdiv : ((spatialBudget ρ₁ H W * Cz * b : ℕ) : ℝ) / 8 ≤
      ((spatialBudget ρ₂ H W * Cz * b : ℕ) : ℝ) / 8 := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have hbud : spatialBudget ρ₁ H W ≤ spatialBudget ρ₂ H W := by
      rw [spatialBudget_def, spatialBudget_def]
      exact max_le_max_left 1 (Nat.floor_mono
        (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)))
    exact_mod_cast Nat.mul_le_mul_right b (Nat.mul_le_mul_right Cz hbud)
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-- At full spatial transmission `ρ = 1` (with `1 ≤ H * W`), the spatial bitmap indicator vanishes
and `analyticalFrameBytes` equals `Nr * (H * W * Cz * b) / 8`. -/
theorem analyticalFrameBytes_at_one (Nr H W Cz b : ℕ) (hHW : 1 ≤ H * W) :
    analyticalFrameBytes Nr H W Cz b 1 =
      (Nr : ℝ) * (((H * W * Cz * b : ℕ) : ℝ) / 8) := by
  rw [analyticalFrameBytes_def, ite_eq_right (lt_irrefl (1 : ℝ)), add_zero]
  have hbud : spatialBudget 1 H W = H * W := by
    rw [spatialBudget_def, one_mul, Nat.floor_natCast, max_eq_right hHW]
  rw [hbud]

/-- Whenever `0 < Nr`, `1 ≤ ρ * (H * W)`, `0 < Cz * b`, and `ρ < 1 - 1 / (Cz * b)`,
budgeted transmission strictly reduces analytical frame payload relative to `ρ = 1`. -/
theorem analyticalFrameBytes_lt_full {Nr H W Cz b : ℕ} (hNr : 0 < Nr) (hHW : 0 < H * W)
    (hCzb : 0 < Cz * b) {ρ : ℝ} (hρ_lo : 1 ≤ ρ * ((H * W : ℕ) : ℝ))
    (hρ_hi : ρ < 1 - 1 / ((Cz * b : ℕ) : ℝ)) :
    analyticalFrameBytes Nr H W Cz b ρ < analyticalFrameBytes Nr H W Cz b 1 := by
  have hCzb_pos : (0 : ℝ) < ((Cz * b : ℕ) : ℝ) := Nat.cast_pos.2 hCzb
  have hρ_lt1 : ρ < 1 := by
    have hinv_pos : (0 : ℝ) < 1 / ((Cz * b : ℕ) : ℝ) := one_div_pos.2 hCzb_pos
    linarith
  rw [analyticalFrameBytes_def, ite_eq_left hρ_lt1, analyticalFrameBytes_at_one Nr H W Cz b hHW]
  refine mul_lt_mul_of_pos_left ?_ (Nat.cast_pos.2 hNr)
  rw [← add_div, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 8)]
  have hbud_le : (spatialBudget ρ H W : ℝ) ≤ ρ * ((H * W : ℕ) : ℝ) := by
    rw [spatialBudget_def]
    have hfl : (⌊ρ * ((H * W : ℕ) : ℝ)⌋₊ : ℝ) ≤ ρ * ((H * W : ℕ) : ℝ) :=
      Nat.floor_le (zero_le_one.trans hρ_lo)
    have hmax : ((max 1 ⌊ρ * ((H * W : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) =
        max (1 : ℝ) (⌊ρ * ((H * W : ℕ) : ℝ)⌋₊ : ℝ) := by
      push_cast
      rfl
    rw [hmax]
    exact max_le hρ_lo hfl
  have hHW_pos : (0 : ℝ) < ((H * W : ℕ) : ℝ) := Nat.cast_pos.2 hHW
  have hstrict : ρ * ((Cz * b : ℕ) : ℝ) + 1 < ((Cz * b : ℕ) : ℝ) := by
    have h1 : ρ + 1 / ((Cz * b : ℕ) : ℝ) < 1 := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 hCzb_pos
    rw [add_mul, one_div_mul_cancel hCzb_pos.ne', one_mul] at h2
    exact h2
  have hcast1 : ((spatialBudget ρ H W * Cz * b : ℕ) : ℝ) =
      (spatialBudget ρ H W : ℝ) * ((Cz * b : ℕ) : ℝ) := by
    push_cast
    ring
  have hcast2 : ((H * W * Cz * b : ℕ) : ℝ) =
      ((H * W : ℕ) : ℝ) * ((Cz * b : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast1, hcast2]
  nlinarith

/-- Analytical serialization time in seconds for `bytes` over a link of goodput
`linkBitsPerSec` (bits/s). -/
def commTimeSec (bytes linkBitsPerSec : ℝ) : ℝ :=
  (8 * bytes) / linkBitsPerSec

/-- Definitional unfolding of `commTimeSec`. -/
lemma commTimeSec_def (bytes linkBitsPerSec : ℝ) :
    commTimeSec bytes linkBitsPerSec = (8 * bytes) / linkBitsPerSec := rfl

/-- Break-even link goodput $R_{\mathrm{BE}} = 8 (B_0 - B_1) / \Delta T_{\mathrm{comp}}$
(in bits/s) at which analytical serialization savings equal compute overhead. -/
def breakEvenGoodput (bytesFull bytesSparse deltaCompSec : ℝ) : ℝ :=
  (8 * (bytesFull - bytesSparse)) / deltaCompSec

/-- Definitional unfolding of `breakEvenGoodput`. -/
lemma breakEvenGoodput_def (bytesFull bytesSparse deltaCompSec : ℝ) :
    breakEvenGoodput bytesFull bytesSparse deltaCompSec =
      (8 * (bytesFull - bytesSparse)) / deltaCompSec := rfl

/-- **Break-even crossover theorem**: for positive link goodput `linkBitsPerSec > 0` and positive
compute overhead `deltaCompSec > 0`, serialization latency savings exceed compute overhead if and
only if link goodput is strictly below `breakEvenGoodput`. -/
theorem comm_saving_gt_comp_iff {bytesFull bytesSparse deltaCompSec linkBitsPerSec : ℝ}
    (hlink : 0 < linkBitsPerSec) (hcomp : 0 < deltaCompSec) :
    deltaCompSec < commTimeSec bytesFull linkBitsPerSec - commTimeSec bytesSparse linkBitsPerSec ↔
      linkBitsPerSec < breakEvenGoodput bytesFull bytesSparse deltaCompSec := by
  rw [commTimeSec_def, commTimeSec_def, breakEvenGoodput_def, ← sub_div, ← mul_sub,
    lt_div_iff₀ hlink, lt_div_iff₀ hcomp, mul_comm deltaCompSec linkBitsPerSec]

/-- Concrete payload compression check at the paper's 64-channel FP16 bottleneck (`Cz = 64, b = 16`,
`ρ = 3 / 10`) on a `10 × 10` BEV lattice: budgeted transmission reduces analytical payload from
`12,800` bytes (`ρ = 1`) to `3,852.5` bytes. -/
theorem example_payload_compression :
    analyticalFrameBytes 1 10 10 64 16 ((3 : ℝ) / 10) = (7705 : ℝ) / 2 ∧
      analyticalFrameBytes 1 10 10 64 16 1 = 12800 ∧
      analyticalFrameBytes 1 10 10 64 16 ((3 : ℝ) / 10) <
        analyticalFrameBytes 1 10 10 64 16 1 := by
  have hbud : spatialBudget ((3 : ℝ) / 10) 10 10 = 30 := by
    rw [spatialBudget_def]
    have hmul : (3 : ℝ) / 10 * ((10 * 10 : ℕ) : ℝ) = 30 := by norm_num
    rw [hmul, Nat.floor_ofNat]
    rfl
  have h1 : analyticalFrameBytes 1 10 10 64 16 ((3 : ℝ) / 10) = (7705 : ℝ) / 2 := by
    rw [analyticalFrameBytes_def, ite_eq_left (by norm_num : (3 : ℝ) / 10 < 1), hbud]
    norm_num
  have h2 : analyticalFrameBytes 1 10 10 64 16 1 = 12800 := by
    rw [analyticalFrameBytes_at_one 1 10 10 64 16 (by norm_num)]
    norm_num
  refine ⟨h1, h2, ?_⟩
  linarith

end PayloadAndCrossover

end Papers.arxiv_2609_34353

end
