module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.TruncationAndStochConv
public import Papers.arxiv_2610_29935.ComplexIto
public import PaperLib.Probability.VariationalSPDE.CylindricalIto

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Stochastic Convolution, Finite-$p$ BDG Inequality (Lemma 2.1), and Truncation Convergence

This module establishes:
1. **Lemma 5.3 (`LEM:trun1`, `lemma_trun1`)**: pathwise uniform bound and global Lipschitz estimate
   for the smooth cutoff operator $\Theta_R$ on $C([0, T]; L^2_0(\mathbb{T}))$.
2. **General finite-$p$ maximal Burkholder–Davis–Gundy inequality
   (`integral_sSup_norm_rpow_le_of_hs_bound`)** for any $H$-valued cylindrical Hilbert–Schmidt
   Wiener integral with deterministically bounded Hilbert–Schmidt integrand, proved under standard
   Lean axioms via stopped Hilbert-space Itô formula (`ito_norm_sq_hilbert`), inductive scalar Itô
   product (`real_ito_product_of_bounded`), elementary $p = 1$ BDG (`integral_sSup_norm_le_bdg`),
   and Fatou's lemma.
3. **Existence, path continuity, Lemma 2.1 (`LEM:BDG`), and truncation convergence (eq. (5.28))**
   for the periodic Airy stochastic convolution $\Psi(t) = \int_0^t S(t - t') \Phi \, dW(t')$ in
   both `RealHSpace s` and `RealHSpaceZero s`.

## Main declarations

* `Papers.arxiv_2610_29935.lemma_trun1` (Lemma 5.3).
* `Papers.arxiv_2610_29935.integral_sSup_norm_rpow_le_of_hs_bound`.
* `Papers.arxiv_2610_29935.exists_isStochConvInter`,
  `Papers.arxiv_2610_29935.exists_isStochConvInterZero`.
* `Papers.arxiv_2610_29935.lemma_BDG_stochConv`,
  `Papers.arxiv_2610_29935.lemma_BDG_stochConvZero` (Lemma 2.1).
* `Papers.arxiv_2610_29935.tendsto_stochConvZero_hsTrunc` (eq. (5.28)).

## Source correspondence

* Section 2.2, Section 5.2 (`\label{LEM:trun1}`, `\label{R1b}` / eq. (5.28)) of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Headline Truncation Lemma (Lemma 5.3) -/

/-- **Lemma 5.3 (`LEM:trun1`)**: For any $R > 0$, $T \ge 0$, and continuous paths
$u, u_1, u_2 \in C([0, T]; L^2_0(\mathbb{T}))$, the smooth cutoff operator $\Theta_R$ satisfies
$\|\Theta_R(u)\|_{C([0, T]; L^2_x)} \le 2 R$ and
$\|\Theta_R(u_1) - \Theta_R(u_2)\|_{C([0, T]; L^2_x)} \le C \|u_1 - u_2\|_{C([0, T]; L^2_x)}$
with a universal constant $C > 0$ independent of $T$ and $R$. -/
theorem lemma_trun1 :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ} (_ : 0 < R) (T : ℝ≥0)
      {u u₁ u₂ : ℝ≥0 → RealHSpaceZero 0}
      (_ : ContinuousOn u (Iic T))
      (_ : ContinuousOn u₁ (Iic T)) (_ : ContinuousOn u₂ (Iic T)),
      runningSupNorm (truncOp R u) T ≤ 2 * R ∧
      runningSupNorm (truncOp R u₁ - truncOp R u₂) T ≤ C * runningSupNorm (u₁ - u₂) T := by
  refine ⟨truncOpLipConst, truncOpLipConst_pos, fun {R} hR T {u u₁ u₂} hu hu₁ hu₂ ↦ ⟨?_, ?_⟩⟩
  · exact (runningSupNorm_truncOp_le hR hu).trans
      (mul_le_mul_of_nonneg_left (min_le_left R _) (by norm_num))
  · exact runningSupNorm_truncOp_sub_le hR hu₁ hu₂

/-! ### Section 2: Finite-$p$ Maximal BDG Inequality Under Deterministic HS Bounds -/

section FiniteMomentBDG

/-- Recursive drift growth constant in the inductive higher-moment BDG proof. -/
@[expose] def bdgDriftConst : ℕ → ℝ
  | 0 => 1
  | j + 1 => 1 + bdgDriftConst j + 4 * (j + 1 : ℝ)

private lemma bdgDriftConst_ge_one (j : ℕ) : 1 ≤ bdgDriftConst j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
      unfold bdgDriftConst
      have hj : (0 : ℝ) ≤ 4 * (j + 1 : ℝ) := by positivity
      linarith

/-- Truncation threshold in the inductive higher-moment BDG proof. -/
@[expose] def bdgThresh (j : ℕ) : ℝ :=
  max (4 * bdgDriftConst j) (72 * (j + 1 : ℝ)) + 1

private lemma bdgThresh_pos (j : ℕ) : 0 < bdgThresh j := by
  have h1 := bdgDriftConst_ge_one j
  unfold bdgThresh
  have h4 : 4 ≤ max (4 * bdgDriftConst j) (72 * (j + 1 : ℝ)) :=
    (show (4 : ℝ) ≤ 4 * bdgDriftConst j by linarith).trans (le_max_left _ _)
  linarith

/-- Universal constant for even maximal moments $p = 2(j + 1)$ of cylindrical Wiener integrals. -/
@[expose] def bdgEvenConst (j : ℕ) : ℝ :=
  2 * (bdgDriftConst j * bdgThresh j ^ (2 * j) +
    18 * (j + 1 : ℝ) * bdgThresh j ^ (2 * j + 1)) + 1

theorem bdgEvenConst_pos (j : ℕ) : 0 < bdgEvenConst j := by
  have hB : 0 < bdgThresh j := bdgThresh_pos j
  have hA : 0 ≤ bdgDriftConst j := le_trans zero_le_one (bdgDriftConst_ge_one j)
  have hp1 : 0 ≤ bdgThresh j ^ (2 * j) := pow_nonneg hB.le _
  have hp2 : 0 ≤ bdgThresh j ^ (2 * j + 1) := pow_nonneg hB.le _
  have hm1 : 0 ≤ bdgDriftConst j * bdgThresh j ^ (2 * j) := mul_nonneg hA hp1
  have hm2 : 0 ≤ 18 * (j + 1 : ℝ) * bdgThresh j ^ (2 * j + 1) :=
    mul_nonneg (by positivity) hp2
  unfold bdgEvenConst
  linarith

private lemma bdg_absorb_even (j : ℕ) {x Λ : ℝ} (hx : 0 ≤ x) (hΛ : 0 ≤ Λ) :
    bdgDriftConst j * Λ ^ 2 * x ^ (2 * j) +
      18 * (j + 1 : ℝ) * Λ * x ^ (2 * j + 1) ≤
      (1 / 2 : ℝ) * x ^ (2 * (j + 1)) +
        (bdgDriftConst j * bdgThresh j ^ (2 * j) +
          18 * (j + 1 : ℝ) * bdgThresh j ^ (2 * j + 1)) * Λ ^ (2 * (j + 1)) := by
  set A := bdgDriftConst j
  set B := bdgThresh j
  have hA1 : 1 ≤ A := bdgDriftConst_ge_one j
  have hBpos : 0 < B := bdgThresh_pos j
  have h4A : 4 * A ≤ B := (le_max_left _ _).trans (by dsimp only [B, bdgThresh]; linarith)
  have h72 : 72 * (j + 1 : ℝ) ≤ B :=
    (le_max_right _ _).trans (by dsimp only [B, bdgThresh]; linarith)
  by_cases hle : x ≤ B * Λ
  · have h1 : x ^ (2 * j) ≤ (B * Λ) ^ (2 * j) := pow_le_pow_left₀ hx hle _
    have h2 : x ^ (2 * j + 1) ≤ (B * Λ) ^ (2 * j + 1) := pow_le_pow_left₀ hx hle _
    have ht1 : A * Λ ^ 2 * x ^ (2 * j) ≤ A * B ^ (2 * j) * Λ ^ (2 * (j + 1)) := by
      calc A * Λ ^ 2 * x ^ (2 * j)
          ≤ A * Λ ^ 2 * (B * Λ) ^ (2 * j) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = A * B ^ (2 * j) * Λ ^ (2 * (j + 1)) := by
            rw [mul_pow, show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; ring
    have ht2 : 18 * (j + 1 : ℝ) * Λ * x ^ (2 * j + 1) ≤
        18 * (j + 1 : ℝ) * B ^ (2 * j + 1) * Λ ^ (2 * (j + 1)) := by
      calc 18 * (j + 1 : ℝ) * Λ * x ^ (2 * j + 1)
          ≤ 18 * (j + 1 : ℝ) * Λ * (B * Λ) ^ (2 * j + 1) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 18 * (j + 1 : ℝ) * B ^ (2 * j + 1) * Λ ^ (2 * (j + 1)) := by
            rw [mul_pow, show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ]; ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * x ^ (2 * (j + 1)) := by positivity
    linarith
  · push Not at hle
    have hB1 : 1 ≤ B := by linarith
    have h4AB2 : 4 * A ≤ B ^ 2 := by nlinarith
    have hΛB : B * Λ ≤ x := hle.le
    have hΛ2 : B ^ 2 * Λ ^ 2 ≤ x ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hΛB 2
      simpa only [mul_pow] using this
    have ht1 : A * Λ ^ 2 * x ^ (2 * j) ≤ (1 / 4 : ℝ) * x ^ (2 * (j + 1)) := by
      have hstep : 4 * (A * Λ ^ 2) ≤ x ^ 2 := by
        calc 4 * (A * Λ ^ 2) = (4 * A) * Λ ^ 2 := by ring
          _ ≤ B ^ 2 * Λ ^ 2 := mul_le_mul_of_nonneg_right h4AB2 (sq_nonneg Λ)
          _ ≤ x ^ 2 := hΛ2
      have hm := mul_le_mul_of_nonneg_right hstep (pow_nonneg hx (2 * j))
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
      linarith
    have ht2 : 18 * (j + 1 : ℝ) * Λ * x ^ (2 * j + 1) ≤ (1 / 4 : ℝ) * x ^ (2 * (j + 1)) := by
      have hstep : 4 * (18 * (j + 1 : ℝ) * Λ) ≤ x := by
        calc 4 * (18 * (j + 1 : ℝ) * Λ) = (72 * (j + 1 : ℝ)) * Λ := by ring
          _ ≤ B * Λ := mul_le_mul_of_nonneg_right h72 hΛ
          _ ≤ x := hΛB
      have hm := mul_le_mul_of_nonneg_right hstep (pow_nonneg hx (2 * j + 1))
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ x (2 * j + 1),
        mul_comm (x ^ (2 * j + 1)) x]
      linarith
    have hnn : 0 ≤ (A * B ^ (2 * j) + 18 * (j + 1 : ℝ) * B ^ (2 * j + 1)) *
        Λ ^ (2 * (j + 1)) := by positivity
    linarith

private lemma aestronglyMeasurable_slice_Icc_local {Ω E : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressiveOn ℱ T f) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  have hmap : Measurable (fun s : ℝ ↦ (s, ω)) := measurable_id.prodMk measurable_const
  refine ((hf.stronglyMeasurable_indicator_Icc.comp_measurable
    hmap).aestronglyMeasurable.restrict).congr
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
  change (Icc (0 : ℝ) T).indicator (fun r ↦ f r.toNNReal ω) s = f s.toNNReal ω
  exact Set.indicator_of_mem hs _

private lemma hasContinuousSupMoment_of_bounded_local {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] {T : ℝ≥0} {Z : ℝ≥0 → Ω → E}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (Z t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ Z t ω) (Iic T))
    (R : ℝ) (hR : ∀ t ≤ T, ∀ ω, ‖Z t ω‖ ≤ R) :
    HasContinuousSupMoment ℱ P T 2 Z := by
  refine ⟨hadapt, hcont, ?_⟩
  have hmeas := measurable_sSup_norm_image_Iic (T := T)
    (fun t ht ↦ (hadapt t ht).mono (ℱ.le t)) hcont
  refine MemLp.of_bound hmeas.aestronglyMeasurable (max R 0) (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖Z t ω‖) '' Iic T) :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (hR t ht ω).trans (le_max_left R 0)

private lemma integrableOn_mul_of_bounded_local {T : ℝ≥0} {x b : ℝ≥0 → ℝ}
    (hx_cont : ContinuousOn x (Iic T)) (R : ℝ) (hR : ∀ t ≤ T, |x t| ≤ R)
    (hb : IntegrableOn (fun s : ℝ ↦ b s.toNNReal) (Icc (0 : ℝ) T)) :
    IntegrableOn (fun s : ℝ ↦ x s.toNNReal * b s.toNNReal) (Icc (0 : ℝ) T) := by
  have hx_sm :
      AEStronglyMeasurable (fun s : ℝ ↦ x s.toNNReal) (volume.restrict (Icc (0 : ℝ) T)) :=
    (ContinuousOn.comp hx_cont (continuous_real_toNNReal.continuousOn (s := Icc (0 : ℝ) T))
      fun _ hs ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).aestronglyMeasurable measurableSet_Icc
  refine (hb.norm.const_mul (max R 0)).mono' (hx_sm.mul hb.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    ((hR s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans (le_max_left R 0))
    (abs_nonneg _)

/-- Even-power maximal moment bound $\mathbb{E}[\sup_{t \le T} \|\Psi_t\|^{2(j+1)}] \le C_j T^{j+1}
q^{2(j+1)}$ for any cylindrical Hilbert–Schmidt Wiener integral with deterministic HS bound
`≤ q`. -/
theorem integral_sSup_norm_even_pow_le_of_hs_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {G : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] H)} {Ψ : ℝ≥0 → Ω → H}
    (hΨ : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T G Ψ)
    {q : ℝ} (hq : 0 ≤ q) (hq_le : ∀ t ≤ T, ∀ ω, (G t ω).hilbertSchmidtNorm ≤ q) (j : ℕ) :
    Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖Ψ t ω‖) '' Iic T)) ^ (2 * (j + 1))) P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Ψ t ω‖) '' Iic T)) ^ (2 * (j + 1)) ∂P ≤
        bdgEvenConst j * (T : ℝ) ^ (j + 1) * q ^ (2 * (j + 1)) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let S_full : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Ψ t ω‖) '' Iic T)
  have hS_full_nn : ∀ ω, 0 ≤ S_full ω :=
    fun ω ↦ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hS_full_meas : Measurable S_full := measurable_sSup_norm_image_Iic (T := T)
    (fun t ht ↦ (hΨ.hasContinuousSupMoment.stronglyAdapted ht).mono (ℱ.le t))
    hΨ.hasContinuousSupMoment.continuousOn_path
  let SY_seq : ℕ → Ω → ℝ := fun R_idx ω ↦
    sSup ((fun t : ℝ≥0 ↦
      ‖Ψ (min t (firstHitTime T ((R_idx + 1 : ℕ) : ℝ) Ψ ω)) ω‖) '' Iic T)
  have hstopped : ∀ R_idx : ℕ,
      (∀ ω, 0 ≤ SY_seq R_idx ω) ∧
      Integrable (fun ω ↦ SY_seq R_idx ω ^ (2 * (j + 1))) P ∧
      ∫ ω, SY_seq R_idx ω ^ (2 * (j + 1)) ∂P ≤
        bdgEvenConst j * (T : ℝ) ^ (j + 1) * q ^ (2 * (j + 1)) := by
    intro R_idx
    set R_nat : ℕ := R_idx + 1
    set R : ℝ := (R_nat : ℝ)
    have hRpos : 0 < R := by dsimp only [R, R_nat]; exact_mod_cast Nat.succ_pos R_idx
    let τ : Ω → ℝ≥0 := firstHitTime T R Ψ
    have hτ_le : ∀ ω, τ ω ≤ T := firstHitTime_le T R Ψ
    have hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t} :=
      fun t ht ↦ measurableSet_firstHitTime_le ht R
        (fun s hs ↦ hΨ.hasContinuousSupMoment.stronglyAdapted hs)
        hΨ.hasContinuousSupMoment.continuousOn_path
    let GR : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] H) := fun s ω ↦ if s ≤ τ ω then G s ω else 0
    let Y : ℝ≥0 → Ω → H := fun t ω ↦ Ψ (min t (τ ω)) ω
    have hY : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T GR Y :=
      hΨ.stopped hβ hτ_le hτ_stop
    have hY_bd : ∀ t ≤ T, ∀ ω, ‖Y t ω‖ ≤ R := by
      intro t _ ω
      rcases eq_zero_or_pos (τ ω) with h0 | hpos
      · have hm0 : min t (τ ω) = 0 := le_zero_iff.1 ((min_le_right t (τ ω)).trans_eq h0)
        simp [Y, hm0, hΨ.eval_zero ω, hRpos.le]
      · exact norm_le_of_le_firstHitTime_of_pos (hΨ.hasContinuousSupMoment.continuousOn_path ω)
          hpos (min_le_right t (τ ω))
    have hGR_bd : ∀ s ≤ T, ∀ ω, (GR s ω).hilbertSchmidtNorm ≤ q := by
      intro s hs ω
      by_cases h : s ≤ τ ω
      · simp only [GR, h, ↓reduceIte]; exact hq_le s hs ω
      · simp only [GR, h, ↓reduceIte, ContinuousLinearMap.hilbertSchmidtNorm_zero]; exact hq
    obtain ⟨Min, hMin⟩ := hβ.exists_isCylindricalInnerIntegral realFourierBasis T
      hY.hasContinuousSupMoment hY.isStronglyProgressiveOn
      (fun _ ht ↦ hY.isHilbertSchmidt ht)
      hY.ae_integrableOn_hilbertSchmidtNorm_sq hY.integrable_integral_hilbertSchmidtNorm_sq
    obtain ⟨Mn, hMn, hMn_lim⟩ := hMin.2.2.2.2.2.2.2.2
    let ψ₀ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℝ) :=
      fun s ω ↦ (2 : ℝ) • ((innerSL ℝ (Y s ω)).comp (GR s ω))
    let I₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ 2 * Mn R_nat t ω
    have hMR : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun s ω ↦ (innerSL ℝ (Y s ω)).comp (GR s ω)) (Mn R_nat) := by
      refine (hMn R_nat).congr_integrand fun s hs ω ↦ ?_
      have hcb : clampBall R (Y s ω) = Y s ω := by
        rw [clampBall_def]; split_ifs with h
        · rfl
        · exfalso; exact h (hY_bd s hs ω)
      rw [hcb]
    have hI₀ : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T ψ₀ I₀ :=
      hMR.wSmul hβ 2
    have hMin_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, Min t ω = Mn R_nat t ω := by
      have hm_eq : ∀ m ≥ R_nat, ∀ᵐ ω ∂P, ∀ t ≤ T, Mn m t ω = Mn R_nat t ω := by
        intro m hm
        have hm_w : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
            (fun s ω ↦ (innerSL ℝ (Y s ω)).comp (GR s ω)) (Mn m) := by
          refine (hMn m).congr_integrand fun s hs ω ↦ ?_
          have hcb : clampBall (m : ℝ) (Y s ω) = Y s ω := by
            rw [clampBall_def]; split_ifs with h
            · rfl
            · exfalso; exact h ((hY_bd s hs ω).trans (by dsimp only [R]; exact_mod_cast hm))
          rw [hcb]
        exact hm_w.ae_forall_eq_of_ae_eq hβ hMR
          (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      let D : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Min t ω - Mn R_nat t ω|) '' Iic T)
      have hD_nn : ∀ ω, 0 ≤ D ω := fun ω ↦ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
      have hD_meas := measurable_sSup_norm_image_Iic (T := T)
        (X := fun t ω ↦ Min t ω - Mn R_nat t ω)
        (fun t ht ↦ ((hMin.2.2.2.2.2.1.stronglyAdapted ht).sub
          ((hMR.hasContinuousSupMoment.stronglyAdapted ht))).mono (ℱ.le t))
        (fun ω ↦ (hMin.2.2.2.2.2.1.continuousOn_path ω).sub
          (hMR.hasContinuousSupMoment.continuousOn_path ω))
      have hD_eq_norm : D = fun ω ↦
          sSup ((fun t : ℝ≥0 ↦ ‖Min t ω - Mn R_nat t ω‖) '' Iic T) := by
        funext ω; simp [D, Real.norm_eq_abs]
      have hD_int : Integrable D P := by
        have hi1 := hMin.2.2.2.2.2.1.memLp_sSup_norm.integrable le_rfl
        have hi2 := (hMR.hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
          one_le_two).integrable le_rfl
        rw [hD_eq_norm]
        refine (hi1.add hi2).mono' hD_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖Min t ω - Mn R_nat t ω‖) '' Iic T) :=
          Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
        rw [Real.norm_of_nonneg hnn]
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have h1 := norm_le_sSup_image_Iic ht (hMin.2.2.2.2.2.1.continuousOn_path ω)
        have h2 := norm_le_sSup_image_Iic ht (hMR.hasContinuousSupMoment.continuousOn_path ω)
        have htri : ‖Min t ω - Mn R_nat t ω‖ ≤ ‖Min t ω‖ + ‖Mn R_nat t ω‖ := norm_sub_le _ _
        dsimp only [Pi.add_apply]; linarith
      have hD_le : ∀ m ≥ R_nat,
          ∫ ω, D ω ∂P ≤ ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn m t ω - Min t ω|) '' Iic T) ∂P := by
        intro m hm
        have hDm_meas := measurable_sSup_norm_image_Iic (T := T)
          (X := fun t ω ↦ Mn m t ω - Min t ω)
          (fun t ht ↦ (((hMn m).hasContinuousSupMoment.stronglyAdapted ht).sub
            (hMin.2.2.2.2.2.1.stronglyAdapted ht)).mono (ℱ.le t))
          (fun ω ↦ ((hMn m).hasContinuousSupMoment.continuousOn_path ω).sub
            (hMin.2.2.2.2.2.1.continuousOn_path ω))
        have hDm_int : Integrable
            (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn m t ω - Min t ω|) '' Iic T)) P := by
          have hi1 := ((hMn m).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
            one_le_two).integrable le_rfl
          have hi2 := hMin.2.2.2.2.2.1.memLp_sSup_norm.integrable le_rfl
          have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn m t ω - Min t ω|) '' Iic T)) =
              fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Mn m t ω - Min t ω‖) '' Iic T) := by
            funext ω; simp [Real.norm_eq_abs]
          rw [heq]
          refine (hi1.add hi2).mono' hDm_meas.aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ ?_)
          have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖Mn m t ω - Min t ω‖) '' Iic T) :=
            Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
          rw [Real.norm_of_nonneg hnn]
          refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
          rintro _ ⟨t, ht, rfl⟩
          have h1 := norm_le_sSup_image_Iic ht ((hMn m).hasContinuousSupMoment.continuousOn_path ω)
          have h2 := norm_le_sSup_image_Iic ht (hMin.2.2.2.2.2.1.continuousOn_path ω)
          have htri : ‖Mn m t ω - Min t ω‖ ≤ ‖Mn m t ω‖ + ‖Min t ω‖ := norm_sub_le _ _
          dsimp only [Pi.add_apply]; linarith
        refine integral_mono_ae hD_int hDm_int ((hm_eq m hm).mono fun ω hω ↦ ?_)
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        dsimp only
        rw [← hω t ht, abs_sub_comm]
        have hle := norm_le_sSup_image_Iic ht
          (((hMn m).hasContinuousSupMoment.continuousOn_path ω).sub
            (hMin.2.2.2.2.2.1.continuousOn_path ω))
        simpa [Real.norm_eq_abs] using hle
      have hD_zero : ∫ ω, D ω ∂P = 0 :=
        le_antisymm (ge_of_tendsto hMn_lim (eventually_atTop.2 ⟨R_nat, hD_le⟩))
          (integral_nonneg hD_nn)
      filter_upwards [(integral_eq_zero_iff_of_nonneg hD_nn hD_int).1 hD_zero] with ω hω t ht
      have hle0 : |Min t ω - Mn R_nat t ω| ≤ 0 := by
        have hω0 : D ω = 0 := hω
        have h1 := norm_le_sSup_image_Iic ht
          ((hMin.2.2.2.2.2.1.continuousOn_path ω).sub
            (hMR.hasContinuousSupMoment.continuousOn_path ω))
        have h2 : sSup ((fun s : ℝ≥0 ↦ ‖Min s ω - Mn R_nat s ω‖) '' Iic T) = D ω := by
          simp [D, Real.norm_eq_abs]
        dsimp only [Pi.sub_apply] at h1
        rw [Real.norm_eq_abs] at h1
        linarith
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hle0 (abs_nonneg _)))
    have hY_rep : ∀ᵐ ω ∂P, ∀ r ≤ T,
        Y r ω = Y 0 ω + (∫ s in Icc (0 : ℝ) r, (0 : H)) + Y r ω := by
      refine Eventually.of_forall fun ω r _ ↦ ?_
      simp [hY.eval_zero ω]
    have hito0 := ito_norm_sq_hilbert hβ hY.hasContinuousSupMoment
      (b := fun _ _ ↦ (0 : H))
      (Eventually.of_forall fun _ ↦ integrableOn_const isCompact_Icc.measure_lt_top.ne)
      hY hMin hY_rep
    let b₀ : ℝ≥0 → Ω → ℝ := fun s ω ↦ (GR s ω).hilbertSchmidtNorm ^ 2
    have hrep0 : ∀ᵐ ω ∂P, ∀ r ≤ T,
        ‖Y r ω‖ ^ 2 = 0 + (∫ s in Icc (0 : ℝ) r, b₀ s.toNNReal ω) + I₀ r ω := by
      filter_upwards [hito0, hMin_eq] with ω h1 h2 r hr
      have h0 : ‖Y 0 ω‖ ^ 2 = 0 := by simp [hY.eval_zero ω]
      have h1r := h1 r hr
      rw [h0, h2 r hr] at h1r
      simp only [inner_zero_left, integral_zero, mul_zero, add_zero] at h1r
      dsimp only [b₀, I₀]
      linarith
    have hψ₀_bd : ∀ s ≤ T, ∀ ω,
        (ψ₀ s ω).hilbertSchmidtNorm ≤ 2 * ((0 : ℕ) + 1 : ℝ) * ‖Y s ω‖ ^ (2 * 0 + 1) * q := by
      intro s hs ω
      rw [hilbertSchmidtNorm_toReal]
      dsimp only [ψ₀]
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      have h1 : ‖(innerSL ℝ (Y s ω)).comp (GR s ω)‖ ≤ ‖innerSL ℝ (Y s ω)‖ * ‖GR s ω‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have h2 : ‖innerSL ℝ (Y s ω)‖ = ‖Y s ω‖ :=
        (InnerProductSpace.toDual ℝ H).norm_map (Y s ω)
      have h3 : ‖GR s ω‖ ≤ (GR s ω).hilbertSchmidtNorm :=
        (GR s ω).norm_le_hilbertSchmidtNorm realFourierBasis
          ((isHilbertSchmidt_iff_energy_realFourierBasis _).1 (hY.isHilbertSchmidt hs ω))
      have h4 := hGR_bd s hs ω
      rw [h2] at h1
      have h5 : ‖innerSL ℝ (Y s ω) ∘L GR s ω‖ ≤ ‖Y s ω‖ * q :=
        h1.trans (mul_le_mul_of_nonneg_left (h3.trans h4) (norm_nonneg _))
      simp only [Nat.cast_zero, zero_add, mul_zero, pow_one, mul_one]
      linarith
    have hind : ∀ m : ℕ, ∃ (bm : ℝ≥0 → Ω → ℝ) (ψm : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℝ))
        (Im : ℝ≥0 → Ω → ℝ),
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ bm s.toNNReal ω) (Icc (0 : ℝ) T)) ∧
        (∀ s ≤ T, ∀ ω, |bm s ω| ≤ bdgDriftConst m * ‖Y s ω‖ ^ (2 * m) * q ^ 2) ∧
        IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T ψm Im ∧
        (∀ s ≤ T, ∀ ω,
          (ψm s ω).hilbertSchmidtNorm ≤ 2 * (m + 1 : ℝ) * ‖Y s ω‖ ^ (2 * m + 1) * q) ∧
        (∀ᵐ ω ∂P, ∀ r ≤ T,
          ‖Y r ω‖ ^ (2 * (m + 1)) = 0 + (∫ s in Icc (0 : ℝ) r, bm s.toNNReal ω) + Im r ω) := by
      intro m
      induction m with
      | zero =>
          refine ⟨b₀, ψ₀, I₀, hY.ae_integrableOn_hilbertSchmidtNorm_sq, ?_, hI₀, hψ₀_bd, ?_⟩
          · intro s hs ω
            dsimp only [b₀, bdgDriftConst]
            rw [abs_of_nonneg (sq_nonneg _), mul_zero, pow_zero, one_mul, one_mul]
            exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
              (hGR_bd s hs ω) 2
          · simpa using hrep0
      | succ m ih =>
          rcases ih with ⟨bm, ψm, Im, hbm_ae, hbm_bd, hIm, hψm_bd, hrepm⟩
          let Wm : ℝ≥0 → Ω → ℝ := fun t ω ↦ ‖Y t ω‖ ^ (2 * (m + 1))
          let W0 : ℝ≥0 → Ω → ℝ := fun t ω ↦ ‖Y t ω‖ ^ 2
          have hWm_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (Wm t) :=
            fun t ht ↦ ((hY.hasContinuousSupMoment.stronglyAdapted ht).norm).pow _
          have hW0_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (W0 t) :=
            fun t ht ↦ ((hY.hasContinuousSupMoment.stronglyAdapted ht).norm).pow 2
          have hWm_cont : ∀ ω, ContinuousOn (fun t ↦ Wm t ω) (Iic T) :=
            fun ω ↦ ((hY.hasContinuousSupMoment.continuousOn_path ω).norm).pow _
          have hW0_cont : ∀ ω, ContinuousOn (fun t ↦ W0 t ω) (Iic T) :=
            fun ω ↦ ((hY.hasContinuousSupMoment.continuousOn_path ω).norm).pow 2
          have hWm_bd : ∀ t ≤ T, ∀ ω, |Wm t ω| ≤ R ^ (2 * (m + 1)) := fun t ht ω ↦ by
            dsimp only [Wm]; rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hY_bd t ht ω) _
          have hW0_bd : ∀ t ≤ T, ∀ ω, |W0 t ω| ≤ R ^ 2 := fun t ht ω ↦ by
            dsimp only [W0]; rw [abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hY_bd t ht ω) 2
          have hWm_sup := hasContinuousSupMoment_of_bounded_local (P := P) hWm_adapt hWm_cont
            (R ^ (2 * (m + 1))) (fun t ht ω ↦ by rw [Real.norm_eq_abs]; exact hWm_bd t ht ω)
          have hW0_sup := hasContinuousSupMoment_of_bounded_local (P := P) hW0_adapt hW0_cont
            (R ^ 2) (fun t ht ω ↦ by rw [Real.norm_eq_abs]; exact hW0_bd t ht ω)
          let ψnext : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℝ) :=
            fun s ω ↦ Wm s ω • ψ₀ s ω + W0 s ω • ψm s ω
          have hψnext_prog : IsStronglyProgressiveOn ℱ T ψnext :=
            (hWm_sup.isStronglyProgressiveOn.smul hI₀.isStronglyProgressiveOn).add
              (hW0_sup.isStronglyProgressiveOn.smul hIm.isStronglyProgressiveOn)
          have hψnext_bd : ∀ s ≤ T, ∀ ω,
              (ψnext s ω).hilbertSchmidtNorm ≤
                2 * (m + 1 + 1 : ℝ) * ‖Y s ω‖ ^ (2 * (m + 1) + 1) * q := by
            intro s hs ω
            rw [hilbertSchmidtNorm_toReal]
            dsimp only [ψnext, Wm, W0]
            have hn1 := hψ₀_bd s hs ω
            have hn2 := hψm_bd s hs ω
            rw [hilbertSchmidtNorm_toReal] at hn1 hn2
            simp only [Nat.cast_zero, zero_add, mul_zero, pow_one, mul_one] at hn1
            calc ‖‖Y s ω‖ ^ (2 * (m + 1)) • ψ₀ s ω + ‖Y s ω‖ ^ 2 • ψm s ω‖
                ≤ ‖‖Y s ω‖ ^ (2 * (m + 1)) • ψ₀ s ω‖ + ‖‖Y s ω‖ ^ 2 • ψm s ω‖ :=
                  norm_add_le _ _
              _ = ‖Y s ω‖ ^ (2 * (m + 1)) * ‖ψ₀ s ω‖ + ‖Y s ω‖ ^ 2 * ‖ψm s ω‖ := by
                  rw [norm_smul (‖Y s ω‖ ^ (2 * (m + 1))) (ψ₀ s ω),
                    norm_smul (‖Y s ω‖ ^ 2) (ψm s ω),
                    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
                    Real.norm_of_nonneg (sq_nonneg _)]
              _ ≤ ‖Y s ω‖ ^ (2 * (m + 1)) * (2 * ‖Y s ω‖ * q) +
                    ‖Y s ω‖ ^ 2 * (2 * (m + 1 : ℝ) * ‖Y s ω‖ ^ (2 * m + 1) * q) :=
                  add_le_add
                    (mul_le_mul_of_nonneg_left hn1 (pow_nonneg (norm_nonneg _) _))
                    (mul_le_mul_of_nonneg_left hn2 (sq_nonneg _))
              _ = 2 * (m + 1 + 1 : ℝ) * ‖Y s ω‖ ^ (2 * (m + 1) + 1) * q := by
                  have hp1 : ‖Y s ω‖ ^ (2 * (m + 1)) * ‖Y s ω‖ =
                      ‖Y s ω‖ ^ (2 * (m + 1) + 1) := (pow_succ _ _).symm
                  have hp2 : ‖Y s ω‖ ^ 2 * ‖Y s ω‖ ^ (2 * m + 1) =
                      ‖Y s ω‖ ^ (2 * (m + 1) + 1) := by
                    rw [← pow_add]; congr 1; omega
                  calc ‖Y s ω‖ ^ (2 * (m + 1)) * (2 * ‖Y s ω‖ * q) +
                        ‖Y s ω‖ ^ 2 * (2 * (m + 1 : ℝ) * ‖Y s ω‖ ^ (2 * m + 1) * q)
                      = 2 * q * (‖Y s ω‖ ^ (2 * (m + 1)) * ‖Y s ω‖) +
                          2 * (m + 1 : ℝ) * q * (‖Y s ω‖ ^ 2 * ‖Y s ω‖ ^ (2 * m + 1)) := by ring
                    _ = 2 * q * ‖Y s ω‖ ^ (2 * (m + 1) + 1) +
                          2 * (m + 1 : ℝ) * q * ‖Y s ω‖ ^ (2 * (m + 1) + 1) := by rw [hp1, hp2]
                    _ = 2 * (m + 1 + 1 : ℝ) * ‖Y s ω‖ ^ (2 * (m + 1) + 1) * q := by ring
          set Cψ : ℝ := 2 * (m + 1 + 1 : ℝ) * R ^ (2 * (m + 1) + 1) * q
          have hψnext_const : ∀ s ≤ T, ∀ ω, (ψnext s ω).hilbertSchmidtNorm ^ 2 ≤ Cψ ^ 2 := by
            intro s hs ω
            refine pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) ?_ 2
            exact (hψnext_bd s hs ω).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hY_bd s hs ω) _) (by positivity)) hq)
          have hψnext_sq_prog :
              IsStronglyProgressiveOn ℱ T (fun s ω ↦ (ψnext s ω).hilbertSchmidtNorm ^ 2) :=
            isStronglyProgressiveOn_hilbertSchmidtNorm_sq realFourierBasis hψnext_prog
              (fun _ _ _ ↦ isHilbertSchmidt_toReal _)
          have hψnext_ae : ∀ᵐ ω ∂P,
              IntegrableOn (fun s : ℝ ↦ (ψnext s.toNNReal ω).hilbertSchmidtNorm ^ 2)
                (Icc (0 : ℝ) T) := by
            refine Eventually.of_forall fun ω ↦ ?_
            refine (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := Cψ ^ 2)).mono'
              (aestronglyMeasurable_slice_Icc_local hψnext_sq_prog ω) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact hψnext_const s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) ω
          have hψnext_int : Integrable (fun ω ↦
              ∫ s in Icc (0 : ℝ) T, (ψnext s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
            have hsm := (hψnext_sq_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
            refine (integrable_const ((T : ℝ) * Cψ ^ 2)).mono' hsm.aestronglyMeasurable ?_
            filter_upwards [hψnext_ae] with ω hω
            rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
            calc ∫ s in Icc (0 : ℝ) T, (ψnext s.toNNReal ω).hilbertSchmidtNorm ^ 2
                ≤ ∫ _ in Icc (0 : ℝ) T, Cψ ^ 2 :=
                  setIntegral_mono_on hω (integrableOn_const isCompact_Icc.measure_lt_top.ne)
                    measurableSet_Icc fun s hs ↦
                      hψnext_const s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) ω
              _ = (T : ℝ) * Cψ ^ 2 := by simp
          obtain ⟨Inext, hInext, _, _, _⟩ := hβ.exists_isCylindricalHSWienerIntegral
            realFourierBasis T hψnext_prog (fun _ _ _ ↦ isHilbertSchmidt_toReal _)
            hψnext_ae hψnext_int
          let bnext : ℝ≥0 → Ω → ℝ := fun s ω ↦
            Wm s ω * b₀ s ω + W0 s ω * bm s ω + hsCovarReal (ψm s ω) (ψ₀ s ω)
          have hcov_prog : IsStronglyProgressiveOn ℱ T
              (fun s ω ↦ hsCovarReal (ψm s ω) (ψ₀ s ω)) :=
            fun t ht ↦ continuous_hsCovarReal.comp_stronglyMeasurable
              ((hIm.isStronglyProgressiveOn t ht).prodMk (hI₀.isStronglyProgressiveOn t ht))
          have hcov_bd : ∀ s ≤ T, ∀ ω,
              |hsCovarReal (ψm s ω) (ψ₀ s ω)| ≤
                4 * (m + 1 : ℝ) * ‖Y s ω‖ ^ (2 * (m + 1)) * q ^ 2 := by
            intro s hs ω
            have hc := abs_hsCovarReal_le (ψm s ω) (ψ₀ s ω)
            have hm1 := hψm_bd s hs ω
            have hm0 := hψ₀_bd s hs ω
            rw [hilbertSchmidtNorm_toReal] at hm1 hm0
            simp only [Nat.cast_zero, zero_add, mul_zero, pow_one, mul_one] at hm0
            have hmul := mul_le_mul hm1 hm0 (norm_nonneg _) (by positivity)
            have hexp : ‖Y s ω‖ ^ (2 * m + 1) * ‖Y s ω‖ = ‖Y s ω‖ ^ (2 * (m + 1)) := by
              rw [← pow_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
            calc |hsCovarReal (ψm s ω) (ψ₀ s ω)|
                ≤ ‖ψm s ω‖ * ‖ψ₀ s ω‖ := hc
              _ ≤ (2 * (m + 1 : ℝ) * ‖Y s ω‖ ^ (2 * m + 1) * q) * (2 * ‖Y s ω‖ * q) := hmul
              _ = 4 * (m + 1 : ℝ) * (‖Y s ω‖ ^ (2 * m + 1) * ‖Y s ω‖) * q ^ 2 := by ring
              _ = 4 * (m + 1 : ℝ) * ‖Y s ω‖ ^ (2 * (m + 1)) * q ^ 2 := by rw [hexp]
          have hcov_ae : ∀ᵐ ω ∂P,
              IntegrableOn (fun s : ℝ ↦ hsCovarReal (ψm s.toNNReal ω) (ψ₀ s.toNNReal ω))
                (Icc (0 : ℝ) T) := by
            set Ccov : ℝ := 4 * (m + 1 : ℝ) * R ^ (2 * (m + 1)) * q ^ 2
            refine Eventually.of_forall fun ω ↦ ?_
            refine (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := Ccov)).mono'
              (aestronglyMeasurable_slice_Icc_local hcov_prog ω) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [Real.norm_eq_abs]
            have hst : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
            exact (hcov_bd s.toNNReal hst ω).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hY_bd s.toNNReal hst ω) _) (by positivity))
              (sq_nonneg q))
          have hbnext_ae : ∀ᵐ ω ∂P,
              IntegrableOn (fun s : ℝ ↦ bnext s.toNNReal ω) (Icc (0 : ℝ) T) := by
            filter_upwards [hY.ae_integrableOn_hilbertSchmidtNorm_sq, hbm_ae, hcov_ae] with
              ω hb0ω hbmω hcovω
            exact ((integrableOn_mul_of_bounded_local (b := fun s ↦ b₀ s ω)
              (hWm_cont ω) (R ^ (2 * (m + 1))) (fun t ht ↦ hWm_bd t ht ω) hb0ω).fun_add
              (integrableOn_mul_of_bounded_local (b := fun s ↦ bm s ω)
                (hW0_cont ω) (R ^ 2) (fun t ht ↦ hW0_bd t ht ω) hbmω)).fun_add hcovω
          have hbnext_bd : ∀ s ≤ T, ∀ ω,
              |bnext s ω| ≤ bdgDriftConst (m + 1) * ‖Y s ω‖ ^ (2 * (m + 1)) * q ^ 2 := by
            intro s hs ω
            dsimp only [bnext, Wm, W0, bdgDriftConst]
            have ht1 : |‖Y s ω‖ ^ (2 * (m + 1)) * b₀ s ω| ≤
                ‖Y s ω‖ ^ (2 * (m + 1)) * q ^ 2 := by
              rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
              dsimp only [b₀]; rw [abs_of_nonneg (sq_nonneg _)]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
                  (hGR_bd s hs ω) 2)
                (pow_nonneg (norm_nonneg _) _)
            have ht2 : |‖Y s ω‖ ^ 2 * bm s ω| ≤
                bdgDriftConst m * ‖Y s ω‖ ^ (2 * (m + 1)) * q ^ 2 := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
              have hm := mul_le_mul_of_nonneg_left (hbm_bd s hs ω) (sq_nonneg ‖Y s ω‖)
              have hexp : ‖Y s ω‖ ^ 2 * ‖Y s ω‖ ^ (2 * m) = ‖Y s ω‖ ^ (2 * (m + 1)) := by
                rw [← pow_add]; congr 1; omega
              calc ‖Y s ω‖ ^ 2 * |bm s ω|
                  ≤ ‖Y s ω‖ ^ 2 * (bdgDriftConst m * ‖Y s ω‖ ^ (2 * m) * q ^ 2) := hm
                _ = bdgDriftConst m * (‖Y s ω‖ ^ 2 * ‖Y s ω‖ ^ (2 * m)) * q ^ 2 := by ring
                _ = bdgDriftConst m * ‖Y s ω‖ ^ (2 * (m + 1)) * q ^ 2 := by rw [hexp]
            have ht3 := hcov_bd s hs ω
            have htri1 := abs_add_le
              (‖Y s ω‖ ^ (2 * (m + 1)) * b₀ s ω + ‖Y s ω‖ ^ 2 * bm s ω)
              (hsCovarReal (ψm s ω) (ψ₀ s ω))
            have htri2 := abs_add_le
              (‖Y s ω‖ ^ (2 * (m + 1)) * b₀ s ω) (‖Y s ω‖ ^ 2 * bm s ω)
            linarith
          have hprod := real_ito_product_of_bounded hβ hWm_sup hW0_sup
            ⟨R ^ (2 * (m + 1)), hWm_bd⟩ ⟨R ^ 2, hW0_bd⟩
            hbm_ae hY.ae_integrableOn_hilbertSchmidtNorm_sq hIm hI₀
            (by filter_upwards [hrepm] with ω hω r hr
                have h0 : Wm 0 ω = 0 := by
                  dsimp only [Wm]; rw [hY.eval_zero ω, norm_zero, zero_pow (by omega)]
                rw [h0]; exact hω r hr)
            (by filter_upwards [hrep0] with ω hω r hr
                have h0 : W0 0 ω = 0 := by dsimp only [W0]; simp [hY.eval_zero ω]
                rw [h0]; exact hω r hr)
            hInext
          refine ⟨bnext, ψnext, Inext, hbnext_ae, hbnext_bd, hInext, ?_, ?_⟩
          · intro s hs ω
            simpa only [Nat.cast_add, Nat.cast_one] using hψnext_bd s hs ω
          · filter_upwards [hprod, hY.ae_integrableOn_hilbertSchmidtNorm_sq, hbm_ae, hcov_ae] with
              ω hp hb0ω hbmω hcovω r hr
            have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) T :=
              Icc_subset_Icc_right (by exact_mod_cast hr)
            have hi12 : IntegrableOn
                (fun s : ℝ ↦ Wm s.toNNReal ω * b₀ s.toNNReal ω +
                  W0 s.toNNReal ω * bm s.toNNReal ω) (Icc (0 : ℝ) r) :=
              IntegrableOn.mono_set
                ((integrableOn_mul_of_bounded_local (b := fun s ↦ b₀ s ω)
                  (hWm_cont ω) (R ^ (2 * (m + 1))) (fun t ht ↦ hWm_bd t ht ω) hb0ω).fun_add
                  (integrableOn_mul_of_bounded_local (b := fun s ↦ bm s ω)
                    (hW0_cont ω) (R ^ 2) (fun t ht ↦ hW0_bd t ht ω) hbmω))
                hsub
            have hi3 : IntegrableOn
                (fun s : ℝ ↦ hsCovarReal (ψm s.toNNReal ω) (ψ₀ s.toNNReal ω))
                (Icc (0 : ℝ) r) := hcovω.mono_set hsub
            have hpr := hp r hr
            have hW00 : Wm 0 ω * W0 0 ω = 0 := by dsimp only [W0]; simp [hY.eval_zero ω]
            have hWmul : Wm r ω * W0 r ω = ‖Y r ω‖ ^ (2 * (m + 2)) := by
              dsimp only [Wm, W0]
              rw [← pow_add, show 2 * (m + 1) + 2 = 2 * (m + 2) by omega]
            rw [hWmul, hW00] at hpr
            have hint_add : (∫ s in Icc (0 : ℝ) r, bnext s.toNNReal ω) =
                (∫ s in Icc (0 : ℝ) r, (Wm s.toNNReal ω * b₀ s.toNNReal ω +
                  W0 s.toNNReal ω * bm s.toNNReal ω)) +
                ∫ s in Icc (0 : ℝ) r, hsCovarReal (ψm s.toNNReal ω) (ψ₀ s.toNNReal ω) :=
              integral_add hi12 hi3
            linarith
    -- Step 1c: Extract moment bound at level j
    obtain ⟨bj, ψj, Ij, hbj_ae, hbj_bd, hIj, hψj_bd, hrepj⟩ := hind j
    have hSY_nn : ∀ ω, 0 ≤ SY_seq R_idx ω :=
      fun ω ↦ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
    have hSY_le_R : ∀ ω, SY_seq R_idx ω ≤ R := fun ω ↦ by
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hY_bd t ht ω
    have hSY_meas : Measurable (SY_seq R_idx) := measurable_sSup_norm_image_Iic (T := T)
      (fun t ht ↦ (hY.hasContinuousSupMoment.stronglyAdapted ht).mono (ℱ.le t))
      hY.hasContinuousSupMoment.continuousOn_path
    have hSY_pow_int : ∀ d : ℕ, Integrable (fun ω ↦ SY_seq R_idx ω ^ d) P := fun d ↦ by
      refine (integrable_const (R ^ d)).mono' (hSY_meas.pow_const d).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (hSY_nn ω) d)]
      exact pow_le_pow_left₀ (hSY_nn ω) (hSY_le_R ω) d
    let SIj : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Ij t ω‖) '' Iic T)
    have hSIj_int : Integrable SIj P :=
      (hIj.hasContinuousSupMoment.memLp_sSup_norm.mono_exponent one_le_two).integrable le_rfl
    have hpt_sup : ∀ᵐ ω ∂P,
        SY_seq R_idx ω ^ (2 * (j + 1)) ≤
          bdgDriftConst j * ((T : ℝ) * q ^ 2) * SY_seq R_idx ω ^ (2 * j) + SIj ω := by
      filter_upwards [hrepj, hbj_ae] with ω hrepω hbjω
      have hcomp : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
      obtain ⟨t₀, ht₀, hmax⟩ := hcomp.exists_isMaxOn (nonempty_Iic (a := T))
        (hY.hasContinuousSupMoment.continuousOn_path ω).norm
      have hSY_eq : SY_seq R_idx ω = ‖Y t₀ ω‖ := by
        refine le_antisymm ?_ (norm_le_sSup_image_Iic ht₀
          (hY.hasContinuousSupMoment.continuousOn_path ω))
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        exact hmax ht
      rw [hSY_eq, hrepω t₀ ht₀, zero_add]
      have hI_le : Ij t₀ ω ≤ SIj ω :=
        (le_abs_self _).trans (by
          have h := norm_le_sSup_image_Iic ht₀ (hIj.hasContinuousSupMoment.continuousOn_path ω)
          dsimp only [SIj]
          simpa only [Real.norm_eq_abs] using h)
      have hb_int_le : ∫ s in Icc (0 : ℝ) t₀, bj s.toNNReal ω ≤
          bdgDriftConst j * ((T : ℝ) * q ^ 2) * SY_seq R_idx ω ^ (2 * j) := by
        have hsub : Icc (0 : ℝ) t₀ ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (by exact_mod_cast ht₀)
        have hbj_abs : IntegrableOn (fun s : ℝ ↦ |bj s.toNNReal ω|) (Icc (0 : ℝ) T) := hbjω.abs
        calc ∫ s in Icc (0 : ℝ) t₀, bj s.toNNReal ω
            ≤ ∫ s in Icc (0 : ℝ) t₀, |bj s.toNNReal ω| :=
              setIntegral_mono_on (hbjω.mono_set hsub) (hbj_abs.mono_set hsub) measurableSet_Icc
                fun _ _ ↦ le_abs_self _
          _ ≤ ∫ s in Icc (0 : ℝ) T, |bj s.toNNReal ω| :=
              setIntegral_mono_set hbj_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (Eventually.of_forall hsub)
          _ ≤ ∫ _ in Icc (0 : ℝ) T,
                bdgDriftConst j * SY_seq R_idx ω ^ (2 * j) * q ^ 2 := by
              refine setIntegral_mono_on hbj_abs
                (integrableOn_const isCompact_Icc.measure_lt_top.ne)
                measurableSet_Icc fun s hs ↦ ?_
              have hst : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
              have hY_le : ‖Y s.toNNReal ω‖ ≤ SY_seq R_idx ω :=
                norm_le_sSup_image_Iic hst (hY.hasContinuousSupMoment.continuousOn_path ω)
              exact (hbj_bd s.toNNReal hst ω).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hY_le _)
                  (le_trans zero_le_one (bdgDriftConst_ge_one j))) (sq_nonneg q))
          _ = bdgDriftConst j * ((T : ℝ) * q ^ 2) * SY_seq R_idx ω ^ (2 * j) := by
              simp; ring
      rw [← hSY_eq]
      linarith
    have hbdg_Ij : ∫ ω, SIj ω ∂P ≤
        18 * (j + 1 : ℝ) * (Real.sqrt (T : ℝ) * q) *
          ∫ ω, SY_seq R_idx ω ^ (2 * j + 1) ∂P := by
      have h1 := hIj.integral_sSup_norm_le_bdg hβ
      have hsqrt_int : Integrable (fun ω ↦
          Real.sqrt (∫ s in Icc (0 : ℝ) T, (ψj s.toNNReal ω).hilbertSchmidtNorm ^ 2)) P := by
        have hA := hIj.integrable_integral_hilbertSchmidtNorm_sq
        refine (hA.add (integrable_const 1)).mono'
          (Real.continuous_sqrt.comp_aestronglyMeasurable hA.aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ ?_)
        have hnn : 0 ≤ ∫ s in Icc (0 : ℝ) T, (ψj s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
          setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        dsimp only [Pi.add_apply]
        have hsq := Real.sq_sqrt hnn
        nlinarith [sq_nonneg (Real.sqrt
          (∫ s in Icc (0 : ℝ) T, (ψj s.toNNReal ω).hilbertSchmidtNorm ^ 2) - 1)]
      have hsqrt_le : ∀ᵐ ω ∂P,
          Real.sqrt (∫ s in Icc (0 : ℝ) T, (ψj s.toNNReal ω).hilbertSchmidtNorm ^ 2) ≤
            2 * (j + 1 : ℝ) * (Real.sqrt (T : ℝ) * q) * SY_seq R_idx ω ^ (2 * j + 1) := by
        filter_upwards [hIj.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
        have hint_le : ∫ s in Icc (0 : ℝ) T, (ψj s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
            (2 * (j + 1 : ℝ) * (Real.sqrt (T : ℝ) * q) * SY_seq R_idx ω ^ (2 * j + 1)) ^ 2 := by
          calc ∫ s in Icc (0 : ℝ) T, (ψj s.toNNReal ω).hilbertSchmidtNorm ^ 2
              ≤ ∫ _ in Icc (0 : ℝ) T,
                  (2 * (j + 1 : ℝ) * SY_seq R_idx ω ^ (2 * j + 1) * q) ^ 2 := by
                refine setIntegral_mono_on hω (integrableOn_const isCompact_Icc.measure_lt_top.ne)
                  measurableSet_Icc fun s hs ↦ ?_
                have hst : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
                have hY_le : ‖Y s.toNNReal ω‖ ≤ SY_seq R_idx ω :=
                  norm_le_sSup_image_Iic hst (hY.hasContinuousSupMoment.continuousOn_path ω)
                refine pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) ?_ 2
                exact (hψj_bd s.toNNReal hst ω).trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hY_le _)
                    (by positivity)) hq)
            _ = (T : ℝ) * (2 * (j + 1 : ℝ) * SY_seq R_idx ω ^ (2 * j + 1) * q) ^ 2 := by
                simp
            _ = (2 * (j + 1 : ℝ) * (Real.sqrt (T : ℝ) * q) *
                  SY_seq R_idx ω ^ (2 * j + 1)) ^ 2 := by
                have hTsq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg T)
                calc (T : ℝ) * (2 * (j + 1 : ℝ) * SY_seq R_idx ω ^ (2 * j + 1) * q) ^ 2
                    = Real.sqrt (T : ℝ) ^ 2 *
                        (2 * (j + 1 : ℝ) * SY_seq R_idx ω ^ (2 * j + 1) * q) ^ 2 := by rw [hTsq]
                  _ = _ := by ring
        have hrhs_nn : 0 ≤ 2 * (j + 1 : ℝ) * (Real.sqrt (T : ℝ) * q) *
            SY_seq R_idx ω ^ (2 * j + 1) := by
          have := hSY_nn ω; positivity
        exact (Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq hrhs_nn)
      have h2 := integral_mono_ae hsqrt_int
        ((hSY_pow_int (2 * j + 1)).const_mul (2 * (j + 1 : ℝ) * (Real.sqrt (T : ℝ) * q))) hsqrt_le
      rw [integral_const_mul] at h2
      linarith
    set Λ : ℝ := Real.sqrt (T : ℝ) * q
    have hΛ : 0 ≤ Λ := by positivity
    have hΛ_sq : Λ ^ 2 = (T : ℝ) * q ^ 2 := by
      dsimp only [Λ]; rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg T)]
    have hΛ_pow : Λ ^ (2 * (j + 1)) = (T : ℝ) ^ (j + 1) * q ^ (2 * (j + 1)) := by
      rw [pow_mul, hΛ_sq, mul_pow, ← pow_mul]
    have hint_step1 : ∫ ω, SY_seq R_idx ω ^ (2 * (j + 1)) ∂P ≤
        bdgDriftConst j * Λ ^ 2 * (∫ ω, SY_seq R_idx ω ^ (2 * j) ∂P) +
          18 * (j + 1 : ℝ) * Λ * (∫ ω, SY_seq R_idx ω ^ (2 * j + 1) ∂P) := by
      have hi_rhs := ((hSY_pow_int (2 * j)).const_mul
        (bdgDriftConst j * ((T : ℝ) * q ^ 2))).fun_add hSIj_int
      have hm := integral_mono_ae (hSY_pow_int (2 * (j + 1))) hi_rhs hpt_sup
      rw [integral_add ((hSY_pow_int (2 * j)).const_mul _) hSIj_int, integral_const_mul,
        ← hΛ_sq] at hm
      linarith
    set C_mid : ℝ := bdgDriftConst j * bdgThresh j ^ (2 * j) +
      18 * (j + 1 : ℝ) * bdgThresh j ^ (2 * j + 1)
    have habsorb_int :
        bdgDriftConst j * Λ ^ 2 * (∫ ω, SY_seq R_idx ω ^ (2 * j) ∂P) +
          18 * (j + 1 : ℝ) * Λ * (∫ ω, SY_seq R_idx ω ^ (2 * j + 1) ∂P) ≤
        (1 / 2 : ℝ) * (∫ ω, SY_seq R_idx ω ^ (2 * (j + 1)) ∂P) +
          C_mid * Λ ^ (2 * (j + 1)) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hSY_pow_int (2 * j)).const_mul _)
          ((hSY_pow_int (2 * j + 1)).const_mul _)]
      have hrhs_eq : (1 / 2 : ℝ) * (∫ ω, SY_seq R_idx ω ^ (2 * (j + 1)) ∂P) +
          C_mid * Λ ^ (2 * (j + 1)) =
          ∫ ω, ((1 / 2 : ℝ) * SY_seq R_idx ω ^ (2 * (j + 1)) +
            C_mid * Λ ^ (2 * (j + 1))) ∂P := by
        rw [integral_add ((hSY_pow_int (2 * (j + 1))).const_mul _) (integrable_const _),
          integral_const_mul, integral_const]; simp
      rw [hrhs_eq]
      refine integral_mono
        (((hSY_pow_int (2 * j)).const_mul _).fun_add ((hSY_pow_int (2 * j + 1)).const_mul _))
        (((hSY_pow_int (2 * (j + 1))).const_mul _).fun_add (integrable_const _))
        fun ω ↦ bdg_absorb_even j (hSY_nn ω) hΛ
    have hfinal : ∫ ω, SY_seq R_idx ω ^ (2 * (j + 1)) ∂P ≤
        bdgEvenConst j * (T : ℝ) ^ (j + 1) * q ^ (2 * (j + 1)) := by
      have h2C : ∫ ω, SY_seq R_idx ω ^ (2 * (j + 1)) ∂P ≤ 2 * C_mid * Λ ^ (2 * (j + 1)) := by
        linarith
      rw [hΛ_pow, ← mul_assoc] at h2C
      have hle_const : 2 * C_mid ≤ bdgEvenConst j := by unfold bdgEvenConst; dsimp [C_mid]; linarith
      exact h2C.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle_const (pow_nonneg (NNReal.coe_nonneg T) _))
        (pow_nonneg hq _))
    exact ⟨hSY_nn, hSY_pow_int (2 * (j + 1)), hfinal⟩
  -- Step 2: Fatou's lemma as R_idx → ∞
  have hpt_lim : ∀ ω, Tendsto (fun R_idx ↦ SY_seq R_idx ω ^ (2 * (j + 1)))
      atTop (𝓝 (S_full ω ^ (2 * (j + 1)))) := by
    intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.floor (S_full ω))] with R_idx hR_gt
    have hlt : S_full ω < ((R_idx + 1 : ℕ) : ℝ) := by
      have h1 : S_full ω < (Nat.floor (S_full ω) : ℝ) + 1 := Nat.lt_floor_add_one (S_full ω)
      have h2 : (Nat.floor (S_full ω) : ℝ) + 1 ≤ ((R_idx + 1 : ℕ) : ℝ) := by
        have hle_nat : Nat.floor (S_full ω) + 1 ≤ R_idx + 1 := by omega
        exact_mod_cast hle_nat
      exact h1.trans_le h2
    have hhit : firstHitTime T ((R_idx + 1 : ℕ) : ℝ) Ψ ω = T :=
      firstHitTime_eq_of_sSup_lt (hΨ.hasContinuousSupMoment.continuousOn_path ω) hlt
    dsimp only [SY_seq, S_full]
    rw [hhit]
    congr 2; ext x; simp only [mem_image, mem_Iic]
    exact ⟨fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, by rw [min_eq_left ht]; exact hx⟩,
      fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, by rwa [min_eq_left ht] at hx⟩⟩
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (S_full ω ^ (2 * (j + 1))) ∂P ≤
      ENNReal.ofReal (bdgEvenConst j * (T : ℝ) ^ (j + 1) * q ^ (2 * (j + 1))) := by
    have hliminf : ∀ ω, ENNReal.ofReal (S_full ω ^ (2 * (j + 1))) =
        liminf (fun R_idx ↦ ENNReal.ofReal (SY_seq R_idx ω ^ (2 * (j + 1)))) atTop :=
      fun ω ↦ (((ENNReal.continuous_ofReal.tendsto _).comp (hpt_lim ω)).liminf_eq).symm
    simp_rw [hliminf]
    have hm_seq : ∀ R_idx,
        AEMeasurable (fun ω ↦ ENNReal.ofReal (SY_seq R_idx ω ^ (2 * (j + 1)))) P :=
      fun R_idx ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        (hstopped R_idx).2.1.aestronglyMeasurable.aemeasurable
    refine (lintegral_liminf_le' hm_seq).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun R_idx ↦ ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (hstopped R_idx).2.1
      (Eventually.of_forall fun ω ↦ pow_nonneg ((hstopped R_idx).1 ω) _)]
    exact ENNReal.ofReal_le_ofReal (hstopped R_idx).2.2
  have hS_int : Integrable (fun ω ↦ S_full ω ^ (2 * (j + 1))) P := by
    refine ⟨(hS_full_meas.pow_const _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun ω ↦ ‖S_full ω ^ (2 * (j + 1))‖ₑ) =
        fun ω ↦ ENNReal.ofReal (S_full ω ^ (2 * (j + 1))) := by
      funext ω; rw [← ofReal_norm, Real.norm_of_nonneg (pow_nonneg (hS_full_nn ω) _)]
    rw [heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hS_int, ?_⟩
  have hofReal := (ofReal_integral_eq_lintegral_ofReal hS_int
    (Eventually.of_forall fun ω ↦ pow_nonneg (hS_full_nn ω) _)).trans_le hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (bdgEvenConst_pos j).le (pow_nonneg T.2 _)) (pow_nonneg hq _))).1
    hofReal

/-- **General finite-$p$ maximal Burkholder–Davis–Gundy inequality** ($1 \le p < \infty$) for any
cylindrical Hilbert–Schmidt Wiener integral whose integrand has deterministic HS bound `≤ q`. -/
theorem integral_sSup_norm_rpow_le_of_hs_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {p : ℝ} (hp : 1 ≤ p) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ {T : ℝ≥0} {G : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] H)}
      {Ψ : ℝ≥0 → Ω → H} (_ : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T G Ψ)
      {q : ℝ} (_ : 0 ≤ q) (_ : ∀ t ≤ T, ∀ ω, (G t ω).hilbertSchmidtNorm ≤ q),
      Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖Ψ t ω‖) '' Iic T)) ^ p) P ∧
        ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Ψ t ω‖) '' Iic T)) ^ p ∂P ≤
          Cp * (T : ℝ) ^ (p / 2) * q ^ p := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let j : ℕ := Nat.ceil (p / 2)
  refine ⟨1 + bdgEvenConst j, by linarith [bdgEvenConst_pos j],
    fun {T G Ψ} hΨ {q} hq hq_le ↦ ?_⟩
  obtain ⟨heven_int, heven_le⟩ := integral_sSup_norm_even_pow_le_of_hs_bound hβ hΨ hq hq_le j
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Ψ t ω‖) '' Iic T)
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hS_meas : Measurable S := measurable_sSup_norm_image_Iic (T := T)
    (fun t ht ↦ (hΨ.hasContinuousSupMoment.stronglyAdapted ht).mono (ℱ.le t))
    hΨ.hasContinuousSupMoment.continuousOn_path
  have hp_le : p ≤ (2 * (j + 1) : ℕ) := by
    have h1 : p / 2 ≤ (j : ℝ) := Nat.le_ceil (p / 2)
    push_cast; linarith
  have hpt_one : ∀ y : ℝ, 0 ≤ y → y ^ p ≤ 1 + y ^ (2 * (j + 1)) := fun y hy ↦ by
    rcases le_or_gt y 1 with hy1 | hy1
    · have hle1 : y ^ p ≤ 1 := Real.rpow_le_one hy hy1 (by linarith)
      have hnn : 0 ≤ y ^ (2 * (j + 1)) := pow_nonneg hy _
      linarith
    · rw [← Real.rpow_natCast]
      have hle2 : y ^ p ≤ y ^ ((2 * (j + 1) : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hy1.le hp_le
      linarith
  have hS_rpow_int : Integrable (fun ω ↦ S ω ^ p) P := by
    refine ((integrable_const 1).add heven_int).mono'
      (hS_meas.pow_const p).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hS_nn ω) p)]
    exact hpt_one (S ω) (hS_nn ω)
  refine ⟨hS_rpow_int, ?_⟩
  set Λ : ℝ := Real.sqrt (T : ℝ) * q
  have hΛ_nn : 0 ≤ Λ := by positivity
  have hΛ_rpow : Λ ^ p = (T : ℝ) ^ (p / 2) * q ^ p := by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hq, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (NNReal.coe_nonneg T)]
    congr 2; ring
  rcases eq_or_lt_of_le hΛ_nn with hΛ0 | hΛpos
  · have hrhs0 : bdgEvenConst j * (T : ℝ) ^ (j + 1) * q ^ (2 * (j + 1)) = 0 := by
      have hsq : Λ ^ 2 = (T : ℝ) * q ^ 2 := by
        dsimp only [Λ]; rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg T)]
      have hpow : Λ ^ (2 * (j + 1)) = (T : ℝ) ^ (j + 1) * q ^ (2 * (j + 1)) := by
        rw [pow_mul, hsq, mul_pow, ← pow_mul]
      have h0 : Λ ^ (2 * (j + 1)) = 0 := by rw [← hΛ0, zero_pow (by omega)]
      rw [mul_assoc, ← hpow, h0, mul_zero]
    rw [hrhs0] at heven_le
    have hS_ae0 : ∀ᵐ ω ∂P, S ω ^ (2 * (j + 1)) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ pow_nonneg (hS_nn ω) _) heven_int).1
        (le_antisymm heven_le (integral_nonneg fun ω ↦ pow_nonneg (hS_nn ω) _))
    have hSp_ae0 : (fun ω ↦ S ω ^ p) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hS_ae0] with ω hω
      have hs0 : S ω = 0 := (pow_eq_zero_iff (by omega)).1 hω
      simp [hs0, Real.zero_rpow (by linarith : p ≠ 0)]
    rw [integral_congr_ae hSp_ae0, integral_zero, mul_assoc, ← hΛ_rpow, ← hΛ0,
      Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
  · have hpt_Λ : ∀ ω, S ω ^ p ≤ Λ ^ p + Λ ^ (p - (2 * (j + 1) : ℕ)) * S ω ^ (2 * (j + 1)) := by
      intro ω
      have hscale : S ω = Λ * (S ω / Λ) := (mul_div_cancel₀ _ hΛpos.ne').symm
      calc S ω ^ p = (Λ * (S ω / Λ)) ^ p := by rw [← hscale]
        _ = Λ ^ p * (S ω / Λ) ^ p := Real.mul_rpow hΛpos.le (div_nonneg (hS_nn ω) hΛpos.le)
        _ ≤ Λ ^ p * (1 + (S ω / Λ) ^ (2 * (j + 1))) :=
            mul_le_mul_of_nonneg_left (hpt_one _ (div_nonneg (hS_nn ω) hΛpos.le))
              (Real.rpow_nonneg hΛpos.le _)
        _ = Λ ^ p + (Λ ^ p * (Λ ^ (2 * (j + 1)))⁻¹) * S ω ^ (2 * (j + 1)) := by
            rw [div_pow, div_eq_mul_inv]; ring
        _ = Λ ^ p + Λ ^ (p - (2 * (j + 1) : ℕ)) * S ω ^ (2 * (j + 1)) := by
            rw [← Real.rpow_natCast Λ, ← Real.rpow_neg hΛpos.le,
              ← Real.rpow_add hΛpos, sub_eq_add_neg]
    have hint_le := integral_mono hS_rpow_int
      ((integrable_const (Λ ^ p)).fun_add (heven_int.const_mul _)) hpt_Λ
    rw [integral_add (integrable_const _) (heven_int.const_mul _), integral_const,
      integral_const_mul] at hint_le
    simp only [probReal_univ, one_smul] at hint_le
    have hΛ_even : (T : ℝ) ^ (j + 1) * q ^ (2 * (j + 1)) = Λ ^ (2 * (j + 1)) := by
      have hsq : Λ ^ 2 = (T : ℝ) * q ^ 2 := by
        dsimp only [Λ]; rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg T)]
      rw [pow_mul Λ 2 (j + 1), hsq, mul_pow, ← pow_mul]
    rw [mul_assoc, hΛ_even] at heven_le
    have hmul_even := mul_le_mul_of_nonneg_left heven_le
      (Real.rpow_nonneg hΛpos.le (p - (2 * (j + 1) : ℕ)))
    have hprod_Λ : Λ ^ (p - (2 * (j + 1) : ℕ)) * (bdgEvenConst j * Λ ^ (2 * (j + 1))) =
        bdgEvenConst j * Λ ^ p := by
      rw [← mul_left_comm, ← Real.rpow_natCast Λ, ← Real.rpow_add hΛpos]
      congr 2; ring
    rw [hprod_Λ] at hmul_even
    rw [mul_assoc, ← hΛ_rpow]
    linarith

end FiniteMomentBDG

/-! ### Section 3: Periodic Airy Stochastic Convolution, Lemma 2.1 (`LEM:BDG`), and Convergence -/

section StochConv

theorem isHilbertSchmidt_airyGroupReal_comp {s : ℝ} (t : ℝ)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    ((airyGroupReal s t).comp Φ).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff_summable_realFourierBasis] at hΦ ⊢
  exact hΦ.congr fun k ↦ by simp [norm_airyGroupReal]

theorem hilbertSchmidtNorm_airyGroupReal_comp (s t : ℝ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    ((airyGroupReal s t).comp Φ).hilbertSchmidtNorm = Φ.hilbertSchmidtNorm :=
  ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp (airyGroupReal s t)
    (norm_airyGroupReal s t) Φ

theorem isHilbertSchmidt_airyGroupRealZero_comp {s : ℝ} (t : ℝ)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s} (hΦ : Φ.IsHilbertSchmidt) :
    ((airyGroupRealZero s t).comp Φ).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff_summable_realFourierBasis] at hΦ ⊢
  exact hΦ.congr fun k ↦ by
    dsimp only [ContinuousLinearMap.comp_apply]
    rw [norm_airyGroupRealZero]

theorem hilbertSchmidtNorm_airyGroupRealZero_comp (s t : ℝ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) :
    ((airyGroupRealZero s t).comp Φ).hilbertSchmidtNorm = Φ.hilbertSchmidtNorm :=
  ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp (airyGroupRealZero s t)
    (norm_airyGroupRealZero s t) Φ

/-- Operator-norm continuity of $t \mapsto S(t) \circ \Phi$ for Hilbert–Schmidt $\Phi$. -/
theorem continuous_airyGroupReal_comp_of_isHilbertSchmidt {s : ℝ}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    Continuous (fun t : ℝ ↦ (airyGroupReal s t).comp Φ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff']
  have hdom : Summable (fun k : ℤ ↦ 4 * ‖Φ (realFourierBasis k)‖ ^ 2) :=
    ((isHilbertSchmidt_iff_summable_realFourierBasis Φ).1 hΦ).mul_left 4
  have htsum : Tendsto (fun t : ℝ ↦ ∑' k : ℤ,
      ‖airyGroupReal s t (Φ (realFourierBasis k)) -
        airyGroupReal s t₀ (Φ (realFourierBasis k))‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    have h0 := tendsto_tsum_of_dominated_convergence hdom
      (f := fun t k ↦ ‖airyGroupReal s t (Φ (realFourierBasis k)) -
        airyGroupReal s t₀ (Φ (realFourierBasis k))‖ ^ 2)
      (g := fun _ ↦ 0)
      (fun k ↦ by
        have hc : Continuous (fun t : ℝ ↦
            ‖airyGroupReal s t (Φ (realFourierBasis k)) -
              airyGroupReal s t₀ (Φ (realFourierBasis k))‖ ^ 2) :=
          ((continuous_airyGroupReal_apply s (Φ (realFourierBasis k))).sub
            (continuous_const (y := airyGroupReal s t₀ (Φ (realFourierBasis k))))).norm.pow 2
        simpa using (hc.tendsto t₀))
      (Eventually.of_forall fun t k ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖airyGroupReal s t (Φ (realFourierBasis k)) -
            airyGroupReal s t₀ (Φ (realFourierBasis k))‖ ≤ 2 * ‖Φ (realFourierBasis k)‖ := by
          calc ‖airyGroupReal s t (Φ (realFourierBasis k)) -
                airyGroupReal s t₀ (Φ (realFourierBasis k))‖
              ≤ ‖airyGroupReal s t (Φ (realFourierBasis k))‖ +
                  ‖airyGroupReal s t₀ (Φ (realFourierBasis k))‖ := norm_sub_le _ _
            _ = 2 * ‖Φ (realFourierBasis k)‖ := by
                rw [norm_airyGroupReal, norm_airyGroupReal]; ring
        calc _ ≤ (2 * ‖Φ (realFourierBasis k)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = 4 * ‖Φ (realFourierBasis k)‖ ^ 2 := by ring)
    simpa using h0
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (∑' k : ℤ,
      ‖airyGroupReal s t (Φ (realFourierBasis k)) -
        airyGroupReal s t₀ (Φ (realFourierBasis k))‖ ^ 2)) (𝓝 t₀) (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp htsum
    rwa [Real.sqrt_zero] at hcomp
  have hnorm_tendsto : Tendsto
      (fun t : ℝ ↦ ‖(airyGroupReal s t).comp Φ - (airyGroupReal s t₀).comp Φ‖)
      (𝓝 t₀) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsqrt
    let Δ := (airyGroupReal s t).comp Φ - (airyGroupReal s t₀).comp Φ
    have hΔ_hs : Δ.IsHilbertSchmidt :=
      (isHilbertSchmidt_airyGroupReal_comp t hΦ).sub
        (isHilbertSchmidt_airyGroupReal_comp t₀ hΦ)
    have hle1 : ‖Δ‖ ≤ Δ.hilbertSchmidtNorm :=
      Δ.norm_le_hilbertSchmidtNorm realFourierBasis
        ((isHilbertSchmidt_iff_energy_realFourierBasis Δ).1 hΔ_hs)
    have hsq_eq : Δ.hilbertSchmidtNorm ^ 2 = ∑' k : ℤ,
        ‖airyGroupReal s t (Φ (realFourierBasis k)) -
          airyGroupReal s t₀ (Φ (realFourierBasis k))‖ ^ 2 := by
      rw [ContinuousLinearMap.sq_hilbertSchmidtNorm Δ realFourierBasis]
      have he : Δ.hilbertSchmidtEnergy realFourierBasis =
          ∑' k : ℤ, ENNReal.ofReal (‖Δ (realFourierBasis k)‖ ^ 2) := by
        simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
        exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [he, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
      exact tsum_congr fun k ↦ by
        rw [ENNReal.toReal_ofReal (sq_nonneg _)]; rfl
    rw [← hsq_eq, Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Δ)]
    exact hle1
  intro ε hε
  filter_upwards [hnorm_tendsto (Iio_mem_nhds hε)] with t ht
  rwa [dist_eq_norm]

/-- Mean-zero operator-norm continuity of $t \mapsto S(t) \circ \Phi$ for Hilbert–Schmidt $\Phi$. -/
theorem continuous_airyGroupRealZero_comp_of_isHilbertSchmidt {s : ℝ}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s} (hΦ : Φ.IsHilbertSchmidt) :
    Continuous (fun t : ℝ ↦ (airyGroupRealZero s t).comp Φ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff']
  have hdom : Summable (fun k : ℤ ↦ 4 * ‖Φ (realFourierBasis k)‖ ^ 2) :=
    ((isHilbertSchmidt_iff_summable_realFourierBasis Φ).1 hΦ).mul_left 4
  have htsum : Tendsto (fun t : ℝ ↦ ∑' k : ℤ,
      ‖airyGroupRealZero s t (Φ (realFourierBasis k)) -
        airyGroupRealZero s t₀ (Φ (realFourierBasis k))‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    have h0 := tendsto_tsum_of_dominated_convergence hdom
      (f := fun t k ↦ ‖airyGroupRealZero s t (Φ (realFourierBasis k)) -
        airyGroupRealZero s t₀ (Φ (realFourierBasis k))‖ ^ 2)
      (g := fun _ ↦ 0)
      (fun k ↦ by
        have hc : Continuous (fun t : ℝ ↦
            ‖airyGroupRealZero s t (Φ (realFourierBasis k)) -
              airyGroupRealZero s t₀ (Φ (realFourierBasis k))‖ ^ 2) :=
          ((continuous_airyGroupRealZero_apply s (Φ (realFourierBasis k))).sub
            (continuous_const (y := airyGroupRealZero s t₀ (Φ (realFourierBasis k))))).norm.pow 2
        simpa using (hc.tendsto t₀))
      (Eventually.of_forall fun t k ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖airyGroupRealZero s t (Φ (realFourierBasis k)) -
            airyGroupRealZero s t₀ (Φ (realFourierBasis k))‖ ≤ 2 * ‖Φ (realFourierBasis k)‖ := by
          calc ‖airyGroupRealZero s t (Φ (realFourierBasis k)) -
                airyGroupRealZero s t₀ (Φ (realFourierBasis k))‖
              ≤ ‖airyGroupRealZero s t (Φ (realFourierBasis k))‖ +
                  ‖airyGroupRealZero s t₀ (Φ (realFourierBasis k))‖ := norm_sub_le _ _
            _ = 2 * ‖Φ (realFourierBasis k)‖ := by
                rw [norm_airyGroupRealZero, norm_airyGroupRealZero]; ring
        calc _ ≤ (2 * ‖Φ (realFourierBasis k)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = 4 * ‖Φ (realFourierBasis k)‖ ^ 2 := by ring)
    simpa using h0
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (∑' k : ℤ,
      ‖airyGroupRealZero s t (Φ (realFourierBasis k)) -
        airyGroupRealZero s t₀ (Φ (realFourierBasis k))‖ ^ 2)) (𝓝 t₀) (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp htsum
    rwa [Real.sqrt_zero] at hcomp
  have hnorm_tendsto : Tendsto
      (fun t : ℝ ↦ ‖(airyGroupRealZero s t).comp Φ - (airyGroupRealZero s t₀).comp Φ‖)
      (𝓝 t₀) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsqrt
    let Δ := (airyGroupRealZero s t).comp Φ - (airyGroupRealZero s t₀).comp Φ
    have hΔ_hs : Δ.IsHilbertSchmidt :=
      (isHilbertSchmidt_airyGroupRealZero_comp t hΦ).sub
        (isHilbertSchmidt_airyGroupRealZero_comp t₀ hΦ)
    have hle1 : ‖Δ‖ ≤ Δ.hilbertSchmidtNorm :=
      Δ.norm_le_hilbertSchmidtNorm realFourierBasis
        ((isHilbertSchmidt_iff_energy_realFourierBasis Δ).1 hΔ_hs)
    have hsq_eq : Δ.hilbertSchmidtNorm ^ 2 = ∑' k : ℤ,
        ‖airyGroupRealZero s t (Φ (realFourierBasis k)) -
          airyGroupRealZero s t₀ (Φ (realFourierBasis k))‖ ^ 2 := by
      rw [ContinuousLinearMap.sq_hilbertSchmidtNorm Δ realFourierBasis]
      have he : Δ.hilbertSchmidtEnergy realFourierBasis =
          ∑' k : ℤ, ENNReal.ofReal (‖Δ (realFourierBasis k)‖ ^ 2) := by
        simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
        exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [he, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
      exact tsum_congr fun k ↦ by
        rw [ENNReal.toReal_ofReal (sq_nonneg _)]; rfl
    rw [← hsq_eq, Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Δ)]
    exact hle1
  intro ε hε
  filter_upwards [hnorm_tendsto (Iio_mem_nhds hε)] with t ht
  rwa [dist_eq_norm]

private lemma airyNoiseIntegrand_eq {Ω : Type*} (s : ℝ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (r : ℝ≥0) (ω : Ω) :
    airyNoiseIntegrand s Φ r ω = (airyGroupReal s (-(r : ℝ))).comp Φ :=
  ContinuousLinearMap.ext fun f ↦ airyNoiseIntegrand_apply s Φ r ω f

private lemma airyNoiseIntegrandZero_eq {Ω : Type*} (s : ℝ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) (r : ℝ≥0) (ω : Ω) :
    airyNoiseIntegrandZero s Φ r ω = (airyGroupRealZero s (-(r : ℝ))).comp Φ :=
  ContinuousLinearMap.ext fun f ↦ airyNoiseIntegrandZero_apply s Φ r ω f

theorem isStronglyProgressiveOn_airyNoiseIntegrand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) {s : ℝ}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    IsStronglyProgressiveOn ℱ T (airyNoiseIntegrand s Φ) := by
  intro t _
  let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hm_fst : @Measurable (Iic t × Ω) (Iic t) mP Subtype.instMeasurableSpace Prod.fst :=
    @measurable_fst _ _ Subtype.instMeasurableSpace (ℱ t)
  have hc : Continuous (fun q : Iic t ↦ (airyGroupReal s (-(q.1 : ℝ))).comp Φ) :=
    (continuous_airyGroupReal_comp_of_isHilbertSchmidt hΦ).comp
      (NNReal.continuous_coe.comp continuous_subtype_val).neg
  have heq : (fun p : Iic t × Ω ↦ airyNoiseIntegrand s Φ p.1 p.2) =
      (fun q : Iic t ↦ (airyGroupReal s (-(q.1 : ℝ))).comp Φ) ∘ Prod.fst := by
    funext p; exact airyNoiseIntegrand_eq s Φ p.1 p.2
  rw [heq]
  exact hc.stronglyMeasurable.comp_measurable hm_fst

theorem isStronglyProgressiveOn_airyNoiseIntegrandZero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) {s : ℝ}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s} (hΦ : Φ.IsHilbertSchmidt) :
    IsStronglyProgressiveOn ℱ T (airyNoiseIntegrandZero s Φ) := by
  intro t _
  let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hm_fst : @Measurable (Iic t × Ω) (Iic t) mP Subtype.instMeasurableSpace Prod.fst :=
    @measurable_fst _ _ Subtype.instMeasurableSpace (ℱ t)
  have hc : Continuous (fun q : Iic t ↦ (airyGroupRealZero s (-(q.1 : ℝ))).comp Φ) :=
    (continuous_airyGroupRealZero_comp_of_isHilbertSchmidt hΦ).comp
      (NNReal.continuous_coe.comp continuous_subtype_val).neg
  have heq : (fun p : Iic t × Ω ↦ airyNoiseIntegrandZero s Φ p.1 p.2) =
      (fun q : Iic t ↦ (airyGroupRealZero s (-(q.1 : ℝ))).comp Φ) ∘ Prod.fst := by
    funext p; exact airyNoiseIntegrandZero_eq s Φ p.1 p.2
  rw [heq]
  exact hc.stronglyMeasurable.comp_measurable hm_fst

/-- Existence of the interaction-picture stochastic convolution $\bm{\Psi}(t) = \int_0^t S(-t')\Phi
\, dW(t')$ on $[0, T]$ in `RealHSpace s` for any Hilbert–Schmidt $\Phi$. -/
theorem exists_isStochConvInter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (s : ℝ)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) (T : ℝ≥0) :
    ∃ Ψinter : ℝ≥0 → Ω → RealHSpace s, IsStochConvInter ℱ P β s Φ T Ψinter := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨Ψinter, hΨ, _, _, _⟩ := hβ.exists_isCylindricalHSWienerIntegral realFourierBasis T
    (isStronglyProgressiveOn_airyNoiseIntegrand ℱ T hΦ)
    (fun r _ ω ↦ by
      rw [airyNoiseIntegrand_eq]
      exact isHilbertSchmidt_airyGroupReal_comp (-(r : ℝ)) hΦ)
    (Eventually.of_forall fun _ ↦ by
      simp_rw [airyNoiseIntegrand_eq, hilbertSchmidtNorm_airyGroupReal_comp]
      exact integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (by
      simp_rw [airyNoiseIntegrand_eq, hilbertSchmidtNorm_airyGroupReal_comp]
      exact integrable_const _)
  exact ⟨Ψinter, isStochConvInter_iff.2 hΨ⟩

/-- Existence of the mean-zero interaction-picture stochastic convolution $\bm{\Psi}(t) = \int_0^t
S(-t')\Phi \, dW(t')$ on $[0, T]$ in `RealHSpaceZero s` for any Hilbert–Schmidt $\Phi$. -/
theorem exists_isStochConvInterZero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (s : ℝ)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s} (hΦ : Φ.IsHilbertSchmidt) (T : ℝ≥0) :
    ∃ Ψinter : ℝ≥0 → Ω → RealHSpaceZero s, IsStochConvInterZero ℱ P β s Φ T Ψinter := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨Ψinter, hΨ, _, _, _⟩ := hβ.exists_isCylindricalHSWienerIntegral realFourierBasis T
    (isStronglyProgressiveOn_airyNoiseIntegrandZero ℱ T hΦ)
    (fun r _ ω ↦ by
      rw [airyNoiseIntegrandZero_eq]
      exact isHilbertSchmidt_airyGroupRealZero_comp (-(r : ℝ)) hΦ)
    (Eventually.of_forall fun _ ↦ by
      simp_rw [airyNoiseIntegrandZero_eq, hilbertSchmidtNorm_airyGroupRealZero_comp]
      exact integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (by
      simp_rw [airyNoiseIntegrandZero_eq, hilbertSchmidtNorm_airyGroupRealZero_comp]
      exact integrable_const _)
  exact ⟨Ψinter, isStochConvInterZero_iff.2 hΨ⟩

theorem continuousOn_stochConvOfInter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    {s : ℝ} {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} {T : ℝ≥0}
    {Ψinter : ℝ≥0 → Ω → RealHSpace s} (hΨ : IsStochConvInter ℱ P β s Φ T Ψinter) (ω : Ω) :
    ContinuousOn (fun t : ℝ≥0 ↦ stochConvOfInter s Ψinter t ω) (Iic T) := by
  rw [isStochConvInter_iff] at hΨ
  refine ((continuous_airyGroupReal_uncurry s).comp_continuousOn
    (NNReal.continuous_coe.continuousOn.prodMk
      (hΨ.hasContinuousSupMoment.continuousOn_path ω))).congr fun t _ ↦ ?_
  exact stochConvOfInter_apply s Ψinter t ω

theorem continuousOn_stochConvZeroOfInter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    {s : ℝ} {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s} {T : ℝ≥0}
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero s}
    (hΨ : IsStochConvInterZero ℱ P β s Φ T Ψinter) (ω : Ω) :
    ContinuousOn (fun t : ℝ≥0 ↦ stochConvZeroOfInter s Ψinter t ω) (Iic T) := by
  rw [isStochConvInterZero_iff] at hΨ
  refine ((continuous_airyGroupRealZero_uncurry s).comp_continuousOn
    (NNReal.continuous_coe.continuousOn.prodMk
      (hΨ.hasContinuousSupMoment.continuousOn_path ω))).congr fun t _ ↦ ?_
  exact stochConvZeroOfInter_apply s Ψinter t ω

theorem stronglyMeasurable_stochConvOfInter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    {s : ℝ} {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} {T t : ℝ≥0} (ht : t ≤ T)
    {Ψinter : ℝ≥0 → Ω → RealHSpace s} (hΨ : IsStochConvInter ℱ P β s Φ T Ψinter) :
    StronglyMeasurable[ℱ t] (stochConvOfInter s Ψinter t) := by
  rw [isStochConvInter_iff] at hΨ
  have heq : stochConvOfInter s Ψinter t = fun ω ↦ airyGroupReal s (t : ℝ) (Ψinter t ω) :=
    funext fun ω ↦ stochConvOfInter_apply s Ψinter t ω
  rw [heq]
  exact (airyGroupReal s (t : ℝ)).continuous.comp_stronglyMeasurable
    (hΨ.hasContinuousSupMoment.stronglyAdapted ht)

theorem stronglyMeasurable_stochConvZeroOfInter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    {s : ℝ} {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s} {T t : ℝ≥0} (ht : t ≤ T)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero s} (hΨ : IsStochConvInterZero ℱ P β s Φ T Ψinter) :
    StronglyMeasurable[ℱ t] (stochConvZeroOfInter s Ψinter t) := by
  rw [isStochConvInterZero_iff] at hΨ
  have heq : stochConvZeroOfInter s Ψinter t = fun ω ↦ airyGroupRealZero s (t : ℝ) (Ψinter t ω) :=
    funext fun ω ↦ stochConvZeroOfInter_apply s Ψinter t ω
  rw [heq]
  exact (airyGroupRealZero s (t : ℝ)).continuous.comp_stronglyMeasurable
    (hΨ.hasContinuousSupMoment.stronglyAdapted ht)

theorem hasContinuousSupMoment_stochConvZeroOfInter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    {s : ℝ} {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s} {T : ℝ≥0}
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero s} (hΨ : IsStochConvInterZero ℱ P β s Φ T Ψinter) :
    HasContinuousSupMoment ℱ P T 2 (stochConvZeroOfInter s Ψinter) := by
  refine ⟨fun _ ht ↦ stronglyMeasurable_stochConvZeroOfInter ht hΨ,
    continuousOn_stochConvZeroOfInter hΨ, ?_⟩
  rw [isStochConvInterZero_iff] at hΨ
  have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖stochConvZeroOfInter s Ψinter t ω‖) '' Iic T)) =
      fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Ψinter t ω‖) '' Iic T) := by
    funext ω; congr 1; ext x; simp only [mem_image, mem_Iic]
    refine ⟨fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, ?_⟩⟩
    · rwa [stochConvZeroOfInter_apply, norm_airyGroupRealZero] at hx
    · rw [stochConvZeroOfInter_apply, norm_airyGroupRealZero]; exact hx
  rw [heq]
  exact hΨ.hasContinuousSupMoment.memLp_sSup_norm

/-- **Lemma 2.1 (`LEM:BDG`) in `RealHSpace s`**: For any $s \in \mathbb{R}$, $\Phi \in
\mathrm{HS}(L^2; H^s)$, $T \ge 0$, and $1 \le p < \infty$, the stochastic convolution $\Psi(t) =
\int_0^t S(t - t')\Phi \, dW(t')$ has continuous trajectories in $H^s(\mathbb{T})$ and satisfies
$\mathbb{E}[\sup_{t \in [0, T]} \|\Psi(t)\|_{H^s}^p] \le C_p T^{p/2}
\|\Phi\|_{\mathrm{HS}(L^2; H^s)}^p$. -/
theorem lemma_BDG_stochConv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (s : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (T : ℝ≥0) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s}
      (_ : Φ.IsHilbertSchmidt) {Ψinter : ℝ≥0 → Ω → RealHSpace s}
      (_ : IsStochConvInter ℱ P β s Φ T Ψinter),
      (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ stochConvOfInter s Ψinter t ω) (Iic T)) ∧
      Integrable
        (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖stochConvOfInter s Ψinter t ω‖) '' Iic T)) ^ p) P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖stochConvOfInter s Ψinter t ω‖) '' Iic T)) ^ p ∂P ≤
        Cp * (T : ℝ) ^ (p / 2) * Φ.hilbertSchmidtNorm ^ p := by
  obtain ⟨Cp, hCp, hbdg⟩ :=
    integral_sSup_norm_rpow_le_of_hs_bound (H := RealHSpace s) hβ hp
  refine ⟨Cp, hCp, fun T {Φ} _ {Ψinter} hΨ ↦ ?_⟩
  have hc := continuousOn_stochConvOfInter hΨ
  rw [isStochConvInter_iff] at hΨ
  have hnorm_eq : ∀ ω, sSup ((fun t : ℝ≥0 ↦ ‖stochConvOfInter s Ψinter t ω‖) '' Iic T) =
      sSup ((fun t : ℝ≥0 ↦ ‖Ψinter t ω‖) '' Iic T) := fun ω ↦ by
    congr 1; ext x; simp only [mem_image, mem_Iic]
    exact ⟨fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, by rwa [stochConvOfInter_apply, norm_airyGroupReal] at hx⟩,
      fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, by rw [stochConvOfInter_apply, norm_airyGroupReal]; exact hx⟩⟩
  obtain ⟨hint, hle⟩ := hbdg hΨ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ) fun t _ ω ↦ by
    rw [airyNoiseIntegrand_eq, hilbertSchmidtNorm_airyGroupReal_comp]
  simp_rw [hnorm_eq]
  exact ⟨hc, hint, hle⟩

/-- **Lemma 2.1 (`LEM:BDG`) in `RealHSpaceZero s`**: Mean-zero version of Lemma 2.1 on
$H^s_0(\mathbb{T})$. -/
theorem lemma_BDG_stochConvZero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (s : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (T : ℝ≥0) {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s}
      (_ : Φ.IsHilbertSchmidt) {Ψinter : ℝ≥0 → Ω → RealHSpaceZero s}
      (_ : IsStochConvInterZero ℱ P β s Φ T Ψinter),
      (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ stochConvZeroOfInter s Ψinter t ω) (Iic T)) ∧
      Integrable
        (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖stochConvZeroOfInter s Ψinter t ω‖) '' Iic T)) ^ p) P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖stochConvZeroOfInter s Ψinter t ω‖) '' Iic T)) ^ p ∂P ≤
        Cp * (T : ℝ) ^ (p / 2) * Φ.hilbertSchmidtNorm ^ p := by
  obtain ⟨Cp, hCp, hbdg⟩ :=
    integral_sSup_norm_rpow_le_of_hs_bound (H := RealHSpaceZero s) hβ hp
  refine ⟨Cp, hCp, fun T {Φ} _ {Ψinter} hΨ ↦ ?_⟩
  have hc := continuousOn_stochConvZeroOfInter hΨ
  rw [isStochConvInterZero_iff] at hΨ
  have hnorm_eq : ∀ ω, sSup ((fun t : ℝ≥0 ↦ ‖stochConvZeroOfInter s Ψinter t ω‖) '' Iic T) =
      sSup ((fun t : ℝ≥0 ↦ ‖Ψinter t ω‖) '' Iic T) := fun ω ↦ by
    congr 1; ext x; simp only [mem_image, mem_Iic]
    refine ⟨fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, ?_⟩⟩
    · rwa [stochConvZeroOfInter_apply, norm_airyGroupRealZero] at hx
    · rw [stochConvZeroOfInter_apply, norm_airyGroupRealZero]; exact hx
  obtain ⟨hint, hle⟩ := hbdg hΨ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ) fun t _ ω ↦ by
    rw [airyNoiseIntegrandZero_eq, hilbertSchmidtNorm_airyGroupRealZero_comp]
  simp_rw [hnorm_eq]
  exact ⟨hc, hint, hle⟩

/-- **Mean-square maximal convergence $\Psi^N \to \Psi$ (eq. (5.28))**: for any $\Phi \in
\mathrm{HS}(L^2; H^s_0(\mathbb{T}))$, the double-truncated stochastic convolutions $\Psi^N$
converge to $\Psi$ in $L^2(\Omega; C([0, T]; H^s_0(\mathbb{T})))$ as $N \to \infty$. -/
theorem tendsto_stochConvZero_hsTrunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {s : ℝ} (T : ℝ≥0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero s} (hΨ : IsStochConvInterZero ℱ P β s Φ T Ψinter)
    {ΨinterN : ℕ → ℝ≥0 → Ω → RealHSpaceZero s}
    (hΨN : ∀ N : ℕ, IsStochConvInterZero ℱ P β s (hsTruncZero s N Φ) T (ΨinterN N)) :
    Tendsto (fun N : ℕ ↦ ∫ ω,
        (sSup ((fun t : ℝ≥0 ↦ ‖stochConvZeroOfInter s (ΨinterN N) t ω -
          stochConvZeroOfInter s Ψinter t ω‖) '' Iic T)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hlim_hs := tendsto_hilbertSchmidtNorm_sub_hsTruncZero Φ hΦ
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      bdgEvenConst 0 * (T : ℝ) ^ 1 * (Φ - hsTruncZero s N Φ).hilbertSchmidtNorm ^ 2)
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun N : ℕ ↦ (Φ - hsTruncZero s N Φ).hilbertSchmidtNorm ^ 2)
        atTop (𝓝 0) := by simpa using hlim_hs.pow 2
    simpa only [mul_zero] using hsq.const_mul (bdgEvenConst 0 * (T : ℝ) ^ 1)
  refine squeeze_zero (fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hlim_rhs
  have hΨ_w : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (airyNoiseIntegrandZero s Φ) Ψinter := isStochConvInterZero_iff.1 hΨ
  have hΨN_w : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (airyNoiseIntegrandZero s (hsTruncZero s N Φ)) (ΨinterN N) :=
    isStochConvInterZero_iff.1 (hΨN N)
  have hdiff : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (airyNoiseIntegrandZero s (Φ - hsTruncZero s N Φ))
      (fun t ω ↦ Ψinter t ω - ΨinterN N t ω) := by
    refine (hΨ_w.wSub hβ hΨN_w).congr_integrand fun r _ ω ↦ ?_
    ext f; simp [airyNoiseIntegrandZero_apply]
  have hbdg := (integral_sSup_norm_even_pow_le_of_hs_bound hβ hdiff
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (fun r _ ω ↦ by rw [airyNoiseIntegrandZero_eq, hilbertSchmidtNorm_airyGroupRealZero_comp]) 0).2
  have heq : (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖stochConvZeroOfInter s (ΨinterN N) t ω -
        stochConvZeroOfInter s Ψinter t ω‖) '' Iic T)) ^ 2) =
      fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖Ψinter t ω - ΨinterN N t ω‖) '' Iic T)) ^ 2 := by
    funext ω; congr 2; ext x; simp only [mem_image, mem_Iic]
    refine ⟨fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, ?_⟩⟩
    · rw [← hx, stochConvZeroOfInter_apply, stochConvZeroOfInter_apply, ← map_sub,
        norm_airyGroupRealZero, norm_sub_rev]
    · rw [← hx, stochConvZeroOfInter_apply, stochConvZeroOfInter_apply, ← map_sub,
        norm_airyGroupRealZero, norm_sub_rev]
  simpa only [heq] using hbdg

end StochConv

end Papers.arxiv_2610_29935
