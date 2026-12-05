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

public import Papers.arxiv_2610_29935.TruncatedNormalFormStability

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Section 5.2 Data Continuity (`R1a`), Lemma 5.4 (`LEM:main`), and Galerkin Limit

This module applies `truncNF_stability_bound` to establish:
1. **Data-to-solution continuity eq. (5.19) (`\label{R1a}`, `truncNF_tendsto_data`)** and the
   combined **Lemma 5.4 (`\label{LEM:main}`, `lemma_main_truncNF`)** statement; and
2. **Galerkin convergence (`truncNF_tendsto_galerkin`)**: at fixed truncated noise
   $\Phi^N = \mathrm{hsTruncZero}\ 0\ N\ \Phi$, the Galerkin solutions (`M = some M_g`) converge
   in $L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$ to the unprojected solution (`M = none`) as
   $M_g \to \infty$.

## Main declarations

* `Papers.arxiv_2610_29935.truncNF_tendsto_data`: eq. (5.19).
* `Papers.arxiv_2610_29935.lemma_main_truncNF`: **Lemma 5.4**.
* `Papers.arxiv_2610_29935.truncNF_tendsto_galerkin`: Galerkin convergence $M_g \to \infty$.

## Source correspondence

* Section 5.2, Lemma 5.4 and eq. (5.19) of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2610_29935

/-! ### Section 4: Data Continuity eq. (5.19) and Lemma 5.4 -/

section DataContinuityAndLemma54

/-- **Data-to-solution continuity eq. (5.19) (`\label{R1a}`, `truncNF_tendsto_data`)**:
At fixed `M : Option ℕ`, $R > 0$, and $K \ge K_*(R)$, if $\|u_{0, k} - u_0\|_{L^2} \to 0$ and
$\|\Phi_k - \Phi\|_{\mathrm{HS}(L^2; L^2_0)} \to 0$, then the solutions $\bm{u}_k$ of
`IsTruncStochNFSolOn` converge to $\bm{u}$ in $L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$. -/
theorem truncNF_tendsto_data {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K : ℝ} {R : ℝ} (hR : 0 < R) (hK : truncNFModThreshold R ≤ K) (M : Option ℕ)
    (T : ℝ≥0) {u₀_seq : ℕ → RealHSpaceZero 0} {u₀ : RealHSpaceZero 0}
    (hu₀_lim : Tendsto (fun k : ℕ ↦ ‖u₀_seq k - u₀‖) atTop (𝓝 0))
    {Φ_seq : ℕ → RealHSpace 0 →L[ℝ] RealHSpaceZero 0}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0}
    (hΦ_seq : ∀ k, (Φ_seq k).IsHilbertSchmidt) (hΦ : Φ.IsHilbertSchmidt)
    (hΦ_lim : Tendsto (fun k : ℕ ↦ (Φ_seq k - Φ).hilbertSchmidtNorm) atTop (𝓝 0))
    {Ψ_seq : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0}
    {Ψ : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ_seq : ∀ k, IsStochConvInterZero ℱ P β 0 (Φ_seq k) T (Ψ_seq k))
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψ)
    {u_seq : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0}
    {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu_seq : ∀ k, HasContinuousSupMoment ℱ P T 2 (u_seq k))
    (hu : HasContinuousSupMoment ℱ P T 2 u)
    (hsol_seq : ∀ k, IsTruncStochNFSolOn ℱ P β K M R T (u₀_seq k) (Φ_seq k) (Ψ_seq k) (u_seq k))
    (hsol : IsTruncStochNFSolOn ℱ P β K M R T u₀ Φ Ψ u) :
    Tendsto (fun k : ℕ ↦
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_seq k t ω - u t ω‖) '' Iic T) ^ 2 ∂P) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hK0 : 0 ≤ K := (zero_le_one.trans (one_le_truncNFModThreshold R)).trans hK
  let B_Φ : ℝ := Φ.hilbertSchmidtNorm + 1
  have hB_Φ : 0 ≤ B_Φ := by
    dsimp [B_Φ]; linarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ]
  obtain ⟨C_stab, hCstab_pos, hstab⟩ := truncNF_stability_bound hβ hR hK T hB_Φ
  -- Eventually `(Φ_seq k - Φ).hilbertSchmidtNorm ≤ 1`, hence `(Φ_seq k).hilbertSchmidtNorm ≤ B_Φ`
  obtain ⟨N₀, hN₀⟩ := (hΦ_lim.eventually (Iio_mem_nhds one_pos)).exists_forall_of_atTop
  have hΦk_bd {k : ℕ} (hk : N₀ ≤ k) : (Φ_seq k).hilbertSchmidtNorm ≤ B_Φ := by
    have htri : (Φ_seq k).hilbertSchmidtNorm ≤
        Φ.hilbertSchmidtNorm + (Φ_seq k - Φ).hilbertSchmidtNorm := by
      simpa [add_sub_cancel] using hilbertSchmidtNorm_add_le realFourierBasis hΦ
        ((hΦ_seq k).sub hΦ)
    dsimp only [B_Φ]; linarith [hN₀ k hk]
  -- Interaction stochastic convolution difference `E[sup_{t ≤ T} ‖Ψ_seq k t - Ψ t‖^2] → 0`
  have hΨ_lim : Tendsto (fun k : ℕ ↦
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Ψ_seq k t ω - Ψ t ω‖) '' Iic T) ^ 2 ∂P) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun k : ℕ ↦
        bdgEvenConst 0 * (T : ℝ) ^ 1 * (Φ_seq k - Φ).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero] using (by simpa using hΦ_lim.pow 2 :
        Tendsto (fun k : ℕ ↦ (Φ_seq k - Φ).hilbertSchmidtNorm ^ 2) atTop (𝓝 0)).const_mul
          (bdgEvenConst 0 * (T : ℝ) ^ 1)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hrhs
    have hdiff : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (airyNoiseIntegrandZero 0 (Φ_seq k - Φ))
        (fun t ω ↦ Ψ_seq k t ω - Ψ t ω) := by
      refine ((isStochConvInterZero_iff.1 (hΨ_seq k)).wSub hβ
        (isStochConvInterZero_iff.1 hΨ)).congr_integrand fun r _ _ ↦ ?_
      ext f; simp [airyNoiseIntegrandZero_apply]
    exact (integral_sSup_norm_even_pow_le_of_hs_bound hβ hdiff
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (fun r _ ω ↦ by
        have heq : airyNoiseIntegrandZero 0 (Φ_seq k - Φ) r ω =
            (airyGroupRealZero 0 (-(r : ℝ))).comp (Φ_seq k - Φ) :=
          ContinuousLinearMap.ext fun f ↦ airyNoiseIntegrandZero_apply 0 (Φ_seq k - Φ) r ω f
        rw [heq, hilbertSchmidtNorm_airyGroupRealZero_comp])
      0).2
  -- Deterministic operator defect constant `C_op`
  let d1 : ℝ := (constQ2 + (constQ31 + constQ32) * (2 * R)) * (2 * B_Φ)
  let d2 : ℝ := constGamma2 * (2 * R)
  let d3 : ℝ := constGamma31 * (2 * R) ^ 2
  let d4 : ℝ := constGamma32 * (2 * R) ^ 2
  let C_op : ℝ := d1 + d2 + d3 + d4
  have hd1_nn : 0 ≤ d1 := by
    dsimp only [d1]; positivity [constQ2_pos, constQ31_pos, constQ32_pos, hB_Φ]
  have hd2_nn : 0 ≤ d2 := by dsimp only [d2]; positivity [constGamma2_pos]
  have hd3_nn : 0 ≤ d3 := by dsimp only [d3]; positivity [constGamma31_pos]
  have hd4_nn : 0 ≤ d4 := by dsimp only [d4]; positivity [constGamma32_pos]
  have hCop_nn : 0 ≤ C_op := by dsimp only [C_op]; linarith
  have hd1_le : d1 ≤ C_op := by dsimp only [C_op]; linarith
  have hd2_le : d2 ≤ C_op := by dsimp only [C_op]; linarith
  have hd3_le : d3 ≤ C_op := by dsimp only [C_op]; linarith
  have hd4_le : d4 ≤ C_op := by dsimp only [C_op]; linarith
  have hbound_ev : ∀ k ≥ N₀,
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_seq k t ω - u t ω‖) '' Iic T) ^ 2 ∂P ≤
        C_stab * (‖u₀_seq k - u₀‖ ^ 2 +
          (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Ψ_seq k t ω - Ψ t ω‖) '' Iic T) ^ 2 ∂P) +
          (C_op * (Φ_seq k - Φ).hilbertSchmidtNorm) ^ 2) := by
    intro k hk
    let b_k : ℝ := C_op * (Φ_seq k - Φ).hilbertSchmidtNorm
    have hbk_nn : 0 ≤ b_k := mul_nonneg hCop_nn (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    let Φ0_k := (zeroMeanInclusion 0).comp (Φ_seq k)
    let Φ0 := (zeroMeanInclusion 0).comp Φ
    have hΦ0_k : Φ0_k.IsHilbertSchmidt :=
      (isHilbertSchmidt_zeroMeanInclusion_comp_iff (Φ_seq k)).2 (hΦ_seq k)
    have hΦ0 : Φ0.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ).2 hΦ
    have hhs_sub : (Φ0_k - Φ0).hilbertSchmidtNorm = (Φ_seq k - Φ).hilbertSchmidtNorm := by
      have heq : Φ0_k - Φ0 = (zeroMeanInclusion 0).comp (Φ_seq k - Φ) :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      rw [heq, hilbertSchmidtNorm_zeroMeanInclusion_comp]
    have h1 := hstab M M (u₀_seq k) u₀ (hΦ_seq k) hΦ (hΦk_bd hk) (hΨ_seq k) hΨ
      (hu_seq k) hu (hsol_seq k) hsol (B_def := fun _ ↦ b_k)
      (fun _ ↦ hbk_nn) measurable_const (integrable_const (b_k ^ 2))
      (fun _ _ _ ↦ by rw [sub_self, norm_zero]; exact hbk_nn)
      (fun ω r hr ↦ by
        have hd := norm_nfDrift_sub_phi_le le_rfl hK0 M (r : ℝ) hΦ0_k hΦ0 (truncProc R u r ω)
        have hw := norm_truncProc_le hR hu.continuousOn_path hr ω
        have hsum_hs : Φ0_k.hilbertSchmidtNorm + Φ0.hilbertSchmidtNorm ≤ 2 * B_Φ := by
          rw [hilbertSchmidtNorm_zeroMeanInclusion_comp, hilbertSchmidtNorm_zeroMeanInclusion_comp]
          dsimp only [B_Φ]; linarith [hΦk_bd hk]
        have hc1 : constQ2 + (constQ31 + constQ32) * ‖truncProc R u r ω‖ ≤
            constQ2 + (constQ31 + constQ32) * (2 * R) := by
          nlinarith [constQ31_pos, constQ32_pos]
        have hm := mul_le_mul hc1 hsum_hs
          (add_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
            (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
          (by positivity [constQ2_pos, constQ31_pos, constQ32_pos])
        rw [hhs_sub] at hd
        refine (hd.trans (mul_le_mul_of_nonneg_right hm
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))).trans ?_
        exact mul_le_mul_of_nonneg_right hd1_le
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg (Φ_seq k - Φ)))
      (fun ω r hr ↦ by
        have hg := hilbertSchmidtNorm_opGamma2_sub_phi_le K M (r : ℝ) (truncProc R u r ω) hΦ0_k hΦ0
        have hw := norm_truncProc_le hR hu.continuousOn_path hr ω
        rw [hhs_sub] at hg
        have hg' : constGamma2 * (Φ_seq k - Φ).hilbertSchmidtNorm * (2 * R) =
            d2 * (Φ_seq k - Φ).hilbertSchmidtNorm := by dsimp only [d2]; ring
        refine ((hg.trans (mul_le_mul_of_nonneg_left hw
          (mul_nonneg constGamma2_pos.le
            (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)))).trans_eq hg').trans ?_
        exact mul_le_mul_of_nonneg_right hd2_le
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg (Φ_seq k - Φ)))
      (fun ω r hr ↦ by
        have hg := hilbertSchmidtNorm_opGamma31_sub_phi_le K M (r : ℝ)
          (truncProc R u r ω) (truncProc R u r ω) hΦ0_k hΦ0
        have hw := norm_truncProc_le hR hu.continuousOn_path hr ω
        have hw2 : ‖truncProc R u r ω‖ * ‖truncProc R u r ω‖ ≤ (2 * R) ^ 2 := by
          simpa [sq] using mul_le_mul hw hw (norm_nonneg _) (by positivity)
        rw [hhs_sub] at hg
        have hg' : constGamma31 * (Φ_seq k - Φ).hilbertSchmidtNorm *
            ‖truncProc R u r ω‖ * ‖truncProc R u r ω‖ ≤
            d3 * (Φ_seq k - Φ).hilbertSchmidtNorm := by
          calc constGamma31 * (Φ_seq k - Φ).hilbertSchmidtNorm *
                ‖truncProc R u r ω‖ * ‖truncProc R u r ω‖
              = (constGamma31 * (Φ_seq k - Φ).hilbertSchmidtNorm) *
                  (‖truncProc R u r ω‖ * ‖truncProc R u r ω‖) := by ring
            _ ≤ (constGamma31 * (Φ_seq k - Φ).hilbertSchmidtNorm) * (2 * R) ^ 2 :=
                mul_le_mul_of_nonneg_left hw2
                  (mul_nonneg constGamma31_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
            _ = d3 * (Φ_seq k - Φ).hilbertSchmidtNorm := by dsimp only [d3]; ring
        refine (hg.trans hg').trans ?_
        exact mul_le_mul_of_nonneg_right hd3_le
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg (Φ_seq k - Φ)))
      (fun ω r hr ↦ by
        have hg := hilbertSchmidtNorm_opGamma32_sub_phi_le K M (r : ℝ)
          (truncProc R u r ω) (truncProc R u r ω) hΦ0_k hΦ0
        have hw := norm_truncProc_le hR hu.continuousOn_path hr ω
        have hw2 : ‖truncProc R u r ω‖ * ‖truncProc R u r ω‖ ≤ (2 * R) ^ 2 := by
          simpa [sq] using mul_le_mul hw hw (norm_nonneg _) (by positivity)
        rw [hhs_sub] at hg
        have hg' : constGamma32 * (Φ_seq k - Φ).hilbertSchmidtNorm *
            ‖truncProc R u r ω‖ * ‖truncProc R u r ω‖ ≤
            d4 * (Φ_seq k - Φ).hilbertSchmidtNorm := by
          calc constGamma32 * (Φ_seq k - Φ).hilbertSchmidtNorm *
                ‖truncProc R u r ω‖ * ‖truncProc R u r ω‖
              = (constGamma32 * (Φ_seq k - Φ).hilbertSchmidtNorm) *
                  (‖truncProc R u r ω‖ * ‖truncProc R u r ω‖) := by ring
            _ ≤ (constGamma32 * (Φ_seq k - Φ).hilbertSchmidtNorm) * (2 * R) ^ 2 :=
                mul_le_mul_of_nonneg_left hw2
                  (mul_nonneg constGamma32_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
            _ = d4 * (Φ_seq k - Φ).hilbertSchmidtNorm := by dsimp only [d4]; ring
        refine (hg.trans hg').trans ?_
        exact mul_le_mul_of_nonneg_right hd4_le
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg (Φ_seq k - Φ)))
    simpa [integral_const, probReal_univ, one_smul] using h1
  have hrhs_zero : Tendsto (fun k : ℕ ↦ C_stab * (‖u₀_seq k - u₀‖ ^ 2 +
      (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Ψ_seq k t ω - Ψ t ω‖) '' Iic T) ^ 2 ∂P) +
      (C_op * (Φ_seq k - Φ).hilbertSchmidtNorm) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ‖u₀_seq k - u₀‖ ^ 2) atTop (𝓝 0) := by
      simpa using hu₀_lim.pow 2
    have h3 : Tendsto (fun k : ℕ ↦ (C_op * (Φ_seq k - Φ).hilbertSchmidtNorm) ^ 2)
        atTop (𝓝 0) := by
      simpa using (hΦ_lim.const_mul C_op).pow 2
    simpa using ((h1.add hΨ_lim).add h3).const_mul C_stab
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (eventually_atTop.2 ⟨N₀, hbound_ev⟩) hrhs_zero

/-- **Lemma 5.4 (`LEM:main`, `lemma_main_truncNF`)**:
Given $R > 0$, there exists an explicit $(M, T, \Phi)$-independent modulation threshold
$K_*(R) \ge 1$ (`truncNFModThreshold R`) such that for every $K \ge K_*(R)$, every cutoff
`M : Option ℕ`, every $T \ge 0$, every $u_0 \in L^2_0(\mathbb{T})$, and every Hilbert–Schmidt
$\Phi \in \mathrm{HS}(L^2(\mathbb{T}); L^2_0(\mathbb{T}))$:
1. (**Existence**) there exists an adapted continuous solution
   $\bm{u} \in L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$
   to the truncated stochastic normal-form equation eq. (5.17) (`IsTruncStochNFSolOn`);
2. (**Uniqueness**) $\bm{u}$ is pathwise unique up to any stopping time $\tau \le T$; and
3. (**Data continuity**, eq. (5.19) `\label{R1a}`) the data-to-solution map
   $(u_0, \Phi) \mapsto \bm{u}$
   is sequentially continuous from $L^2_0(\mathbb{T}) \times \mathrm{HS}(L^2; L^2_0)$ into
   $L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$. -/
theorem lemma_main_truncNF {R : ℝ} (hR : 0 < R) :
    ∃ K_star : ℝ, 1 ≤ K_star ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
        (_hβ : IsNormalCylindricalBrownian ℱ β P) {K : ℝ} (_hK : K_star ≤ K)
        (M : Option ℕ) (T : ℝ≥0) (u₀ : RealHSpaceZero 0)
        {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (_hΦ : Φ.IsHilbertSchmidt)
        {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
        (_hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter),
        (∃ bm_u : ℝ≥0 → Ω → RealHSpaceZero 0,
          HasContinuousSupMoment ℱ P T 2 bm_u ∧
          IsTruncStochNFSolOn ℱ P β K M R T u₀ Φ Ψinter bm_u) ∧
        (∀ {bm_u₁ bm_u₂ : ℝ≥0 → Ω → RealHSpaceZero 0},
          (∀ t ≤ T, StronglyMeasurable[ℱ t] (bm_u₁ t)) →
          (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ bm_u₁ t ω) (Iic T)) →
          (∀ t ≤ T, StronglyMeasurable[ℱ t] (bm_u₂ t)) →
          (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ bm_u₂ t ω) (Iic T)) →
          IsTruncStochNFSolOn ℱ P β K M R T u₀ Φ Ψinter bm_u₁ →
          IsTruncStochNFSolOn ℱ P β K M R T u₀ Φ Ψinter bm_u₂ →
          ∀ᵐ ω ∂P, ∀ t ≤ T, bm_u₁ t ω = bm_u₂ t ω) := by
  refine ⟨truncNFModThreshold R, one_le_truncNFModThreshold R, ?_⟩
  intro Ω mΩ ℱ P β hβ K hK M T u₀ Φ hΦ Ψinter hΨ
  exact ⟨exists_truncNF_sol hβ hR hK M T u₀ hΦ hΨ,
    fun ha₁ hc₁ ha₂ hc₂ hs₁ hs₂ ↦
      truncNF_unique_on_interval hβ hR hK M u₀ hΦ _ ha₁ hc₁ ha₂ hc₂ hs₁ hs₂⟩

end DataContinuityAndLemma54

/-! ### Section 5: Galerkin Convergence $M_g \to \infty$ at Fixed Truncated Noise $\Phi^N$ -/

section GalerkinConvergence

/-- Iterated `hsTrunc` at `N ≤ L` leaves `hsTrunc s N Φ` unchanged. -/
theorem hsTrunc_hsTrunc_of_le {s : ℝ} {N L : ℕ} (hNL : N ≤ L)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    hsTrunc s L (hsTrunc s N Φ) = hsTrunc s N Φ := by
  refine clm_ext_realFourierBasis fun k ↦ ?_
  rw [hsTrunc_realFourierBasis, hsTrunc_realFourierBasis]
  by_cases hkN : |k| ≤ (N : ℤ)
  · have hkL : |k| ≤ (L : ℤ) := hkN.trans (Int.ofNat_le.2 hNL)
    simp only [hkN, hkL, ↓reduceIte]
    refine RealHSpace.ext (TauCeti.CircleSobolev.ext (funext fun n ↦ ?_))
    change (dirichletProjReal s L (dirichletProjReal s N (Φ (realFourierBasis k)))).coeff n =
      (dirichletProjReal s N (Φ (realFourierBasis k))).coeff n
    rw [coeff_dirichletProjReal, coeff_dirichletProjReal]
    by_cases hnN : |n| ≤ (N : ℤ)
    · simp [hnN, hnN.trans (Int.ofNat_le.2 hNL)]
    · simp [hnN]
  · simp [hkN]

/-- Uniform convergence $\sup_{r \in [0, T]} \|\gamma(r) - \mathbf{P}_L \gamma(r)\|_{L^2} \to 0$
along any continuous curve $\gamma : [0, T] \to L^2_0(\mathbb{T})$, proved via compactness of
$\gamma([0, T])$ and equicontinuity (`‖(I - P_L) x - (I - P_L) y‖ ≤ 2 ‖x - y‖`). -/
theorem tendsto_sSup_norm_sub_dirichletProjRealZero_of_continuousOn {T : ℝ≥0}
    {γ : ℝ≥0 → RealHSpaceZero 0} (hγ : ContinuousOn γ (Iic T)) :
    Tendsto (fun L : ℕ ↦
      sSup ((fun r : ℝ≥0 ↦ ‖γ r - dirichletProjRealZero 0 L (γ r)‖) '' Iic T)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcomp : IsCompact (γ '' Iic T) := by
    have hcIic : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
    exact hcIic.image_of_continuousOn hγ
  obtain ⟨S, hS_fin, hcover⟩ :=
    Metric.totallyBounded_iff.1 hcomp.totallyBounded (ε / 4) (by positivity)
  have hpt : ∀ x : RealHSpaceZero 0,
      ∃ N_x : ℕ, ∀ L ≥ N_x, ‖x - dirichletProjRealZero 0 L x‖ < ε / 4 := by
    intro x
    have hlim : Tendsto (fun L : ℕ ↦ ‖x - dirichletProjRealZero 0 L x‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := x)).sub (tendsto_dirichletProjRealZero x)).norm
    exact (hlim.eventually (Iio_mem_nhds (by positivity))).exists_forall_of_atTop
  choose N_fn hN_fn using hpt
  classical
  let F : Finset (RealHSpaceZero 0) := hS_fin.toFinset
  let N_max : ℕ := F.sup N_fn
  refine ⟨N_max, fun L hL ↦ ?_⟩
  have hnn : 0 ≤ sSup ((fun r : ℝ≥0 ↦ ‖γ r - dirichletProjRealZero 0 L (γ r)‖) '' Iic T) :=
    Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hle : sSup ((fun r : ℝ≥0 ↦ ‖γ r - dirichletProjRealZero 0 L (γ r)‖) '' Iic T) ≤
      3 * (ε / 4) := by
    refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    obtain ⟨x, hxS, hdist⟩ := Set.mem_iUnion₂.1 (hcover ⟨r, hr, rfl⟩)
    have hxF : x ∈ F := hS_fin.mem_toFinset.2 hxS
    have hNL : N_fn x ≤ L := (Finset.le_sup hxF).trans hL
    have hx_lt : ‖x - dirichletProjRealZero 0 L x‖ < ε / 4 := hN_fn x L hNL
    have hyx : ‖γ r - x‖ < ε / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hdist
    have hproj_le : ‖dirichletProjRealZero 0 L (γ r - x)‖ ≤ ‖γ r - x‖ :=
      norm_dirichletProjRealZero_le L (γ r - x)
    have hsplit : γ r - dirichletProjRealZero 0 L (γ r) =
        (γ r - x) - dirichletProjRealZero 0 L (γ r - x) +
          (x - dirichletProjRealZero 0 L x) := by
      rw [map_sub]; abel
    rw [hsplit]
    have ht1 := norm_add_le ((γ r - x) - dirichletProjRealZero 0 L (γ r - x))
      (x - dirichletProjRealZero 0 L x)
    have ht2 := norm_sub_le (γ r - x) (dirichletProjRealZero 0 L (γ r - x))
    linarith
  linarith

/-- **Galerkin convergence (`truncNF_tendsto_galerkin`)**:
For any fixed frequency cutoff $N \in \mathbb{N}$ with $\Phi^N = \mathrm{hsTruncZero}\ 0\ N\ \Phi$,
$R > 0$, and $K \ge K_*(R)$, the Galerkin-projected truncated normal-form solutions $\bm{v}_M$
(`M = some M_g`) converge in $L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$ to the unprojected
solution $\bm{v}$ (`M = none`) as $M_g \to \infty$. -/
theorem truncNF_tendsto_galerkin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K : ℝ} {R : ℝ} (hR : 0 < R) (hK : truncNFModThreshold R ≤ K)
    (N : ℕ) (T : ℝ≥0) (u₀ : RealHSpaceZero 0)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0)
    {ΨN : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨN : IsStochConvInterZero ℱ P β 0 (hsTruncZero 0 N Φ) T ΨN)
    {v_gal : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0}
    {v_inf : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hv_gal : ∀ M_g : ℕ, HasContinuousSupMoment ℱ P T 2 (v_gal M_g))
    (hv_inf : HasContinuousSupMoment ℱ P T 2 v_inf)
    (hsol_gal : ∀ M_g : ℕ,
      IsTruncStochNFSolOn ℱ P β K (some M_g) R T u₀ (hsTruncZero 0 N Φ) ΨN (v_gal M_g))
    (hsol_inf : IsTruncStochNFSolOn ℱ P β K none R T u₀ (hsTruncZero 0 N Φ) ΨN v_inf) :
    Tendsto (fun M_g : ℕ ↦
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖v_gal M_g t ω - v_inf t ω‖) '' Iic T) ^ 2 ∂P) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hK1 : 1 ≤ K := (one_le_truncNFModThreshold R).trans hK
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  let ΦN := hsTruncZero 0 N Φ
  have hΦN : ΦN.IsHilbertSchmidt := hsTruncZero_isHilbertSchmidt 0 N Φ
  let Φ0N := (zeroMeanInclusion 0).comp ΦN
  have hΦ0N : Φ0N.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff ΦN).2 hΦN
  obtain ⟨C_stab, hCstab_pos, hstab⟩ :=
    truncNF_stability_bound hβ hR hK T (ContinuousLinearMap.hilbertSchmidtNorm_nonneg ΦN)
  let w := truncProc R v_inf
  have hw_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (w t) :=
    fun t ht ↦ truncProc_stronglyAdapted R (fun s hs ↦ hv_inf.stronglyAdapted hs)
      hv_inf.continuousOn_path ht
  have hw_c : ∀ ω, ContinuousOn (fun t ↦ w t ω) (Iic T) :=
    truncProc_continuousOn (R := R) hv_inf.continuousOn_path
  -- Combined Lipschitz constant for comparing `w` with `P_L w` across `some M_g` and `none`
  let c1 : ℝ := 2 * ((2 * constB2 * (2 * R) + 3 * constB3 * (2 * R) ^ 2) *
      K ^ (-(1 / 8 : ℝ)))
  let c2 : ℝ := 2 * (K * (2 * constN11 * (2 * R) + 3 * constN21 * (2 * R) ^ 2) +
      4 * (constN31 + constN32) * (2 * R) ^ 3 +
      (constQ31 + constQ32) * Φ0N.hilbertSchmidtNorm ^ 2)
  let c3 : ℝ := 2 * (constGamma2 * Φ0N.hilbertSchmidtNorm)
  let c4 : ℝ := 2 * (constGamma31 * Φ0N.hilbertSchmidtNorm * (4 * R))
  let c5 : ℝ := 2 * (constGamma32 * Φ0N.hilbertSchmidtNorm * (4 * R))
  let C_gal : ℝ := c1 + c2 + c3 + c4 + c5
  have hΦ0N_nn := ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ0N
  have hc1_nn : 0 ≤ c1 := by
    dsimp only [c1]; positivity [constB2_pos, constB3_pos, Real.rpow_nonneg hK0 (-(1 / 8 : ℝ))]
  have hc2_nn : 0 ≤ c2 := by
    dsimp only [c2]
    positivity [constN11_pos, constN21_pos, constN31_pos, constN32_pos, constQ31_pos, constQ32_pos]
  have hc3_nn : 0 ≤ c3 := by dsimp only [c3]; positivity [constGamma2_pos, hΦ0N_nn]
  have hc4_nn : 0 ≤ c4 := by dsimp only [c4]; positivity [constGamma31_pos, hΦ0N_nn]
  have hc5_nn : 0 ≤ c5 := by dsimp only [c5]; positivity [constGamma32_pos, hΦ0N_nn]
  have hCgal_nn : 0 ≤ C_gal := by dsimp only [C_gal]; linarith
  have hc1_le : c1 ≤ C_gal := by dsimp only [C_gal]; linarith
  have hc2_le : c2 ≤ C_gal := by dsimp only [C_gal]; linarith
  have hc3_le : c3 ≤ C_gal := by dsimp only [C_gal]; linarith
  have hc4_le : c4 ≤ C_gal := by dsimp only [C_gal]; linarith
  have hc5_le : c5 ≤ C_gal := by dsimp only [C_gal]; linarith
  let tailSup : ℕ → Ω → ℝ := fun L ω ↦
    sSup ((fun r : ℝ≥0 ↦ ‖w r ω - dirichletProjRealZero 0 L (w r ω)‖) '' Iic T)
  have htail_meas (L : ℕ) : Measurable (tailSup L) := by
    let diffL : ℝ≥0 → Ω → RealHSpaceZero 0 := fun r ω ↦ w r ω - dirichletProjRealZero 0 L (w r ω)
    have ha : ∀ r ≤ T, StronglyMeasurable[ℱ r] (diffL r) := fun r hr ↦
      (hw_a r hr).sub ((dirichletProjRealZero 0 L).continuous.comp_stronglyMeasurable (hw_a r hr))
    have hc : ∀ ω, ContinuousOn (fun r ↦ diffL r ω) (Iic T) := fun ω ↦
      (hw_c ω).sub ((dirichletProjRealZero 0 L).continuous.comp_continuousOn (hw_c ω))
    exact measurable_sSup_norm_image_Iic (fun r hr ↦ (ha r hr).mono (ℱ.le r)) hc
  have htail_le (L : ℕ) (ω : Ω) : tailSup L ω ≤ 4 * R := by
    dsimp only [tailSup]
    refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    have hw1 : ‖w r ω‖ ≤ 2 * R := norm_truncProc_le hR hv_inf.continuousOn_path hr ω
    have hw2 : ‖dirichletProjRealZero 0 L (w r ω)‖ ≤ 2 * R :=
      (norm_dirichletProjRealZero_le L (w r ω)).trans hw1
    exact (norm_sub_le _ _).trans (by linarith)
  have htail_int (L : ℕ) : Integrable (fun ω ↦ (C_gal * tailSup L ω) ^ 2) P := by
    refine (integrable_const ((C_gal * (4 * R)) ^ 2)).mono'
      (((htail_meas L).const_mul C_gal).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnn : 0 ≤ C_gal * tailSup L ω := mul_nonneg hCgal_nn
      (Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _)
    exact pow_le_pow_left₀ hnn (mul_le_mul_of_nonneg_left (htail_le L ω) hCgal_nn) 2
  -- For `M_g ≥ 4 * N`, set `L = M_g / 4` (`N ≤ L` and `4 * L ≤ M_g`)
  have hbound_ev : ∀ M_g ≥ 4 * N,
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖v_gal M_g t ω - v_inf t ω‖) '' Iic T) ^ 2 ∂P ≤
        C_stab * ∫ ω, (C_gal * tailSup (M_g / 4) ω) ^ 2 ∂P := by
    intro M_g hMg
    set L : ℕ := M_g / 4
    have hNL : N ≤ L := by omega
    have h4L : 4 * L ≤ M_g := Nat.mul_div_le M_g 4
    have hΦ0N_tr : Φ0N = hsTrunc 0 L Φ0N := by
      dsimp only [Φ0N, ΦN]
      rw [zeroMeanInclusion_comp_hsTruncZero, hsTrunc_hsTrunc_of_le hNL]
    have h1 := hstab (some M_g) none u₀ u₀ hΦN hΦN le_rfl hΨN hΨN
      (hv_gal M_g) hv_inf (hsol_gal M_g) hsol_inf
      (B_def := fun ω ↦ C_gal * tailSup L ω)
      (fun ω ↦ mul_nonneg hCgal_nn (Real.sSup_nonneg fun _ hy ↦ by
        rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _))
      ((htail_meas L).const_mul C_gal) (htail_int L)
      (fun ω r hr ↦ by
        let wL := dirichletProjRealZero 0 L (w r ω)
        have hw_bd : ‖w r ω‖ ≤ 2 * R := norm_truncProc_le hR hv_inf.continuousOn_path hr ω
        have hwL_bd : ‖wL‖ ≤ 2 * R := (norm_dirichletProjRealZero_le L (w r ω)).trans hw_bd
        have hwL_supp : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → wL.coeff k = 0 := fun k hk ↦ by
          simp [wL, coeff_dirichletProjRealZero, hk]
        have heq_supp := nfBoundary_some_eq_none_of_supp le_rfl hK0 h4L (r : ℝ) hwL_supp
        have hsplit : nfBoundary K (some M_g) (r : ℝ) (w r ω) -
            nfBoundary K none (r : ℝ) (w r ω) =
            (nfBoundary K (some M_g) (r : ℝ) (w r ω) - nfBoundary K (some M_g) (r : ℝ) wL) -
              (nfBoundary K none (r : ℝ) (w r ω) - nfBoundary K none (r : ℝ) wL) := by
          rw [heq_supp]; abel
        rw [hsplit]
        have hd1 := norm_nfBoundary_sub_le_of_ball le_rfl hK1 (by positivity : 0 ≤ 2 * R)
          (some M_g) (r : ℝ) hw_bd hwL_bd
        have hd2 := norm_nfBoundary_sub_le_of_ball le_rfl hK1 (by positivity : 0 ≤ 2 * R)
          none (r : ℝ) hw_bd hwL_bd
        have hle_sup : ‖w r ω - wL‖ ≤ tailSup L ω :=
          norm_le_sSup_image_Iic hr ((hw_c ω).sub
            ((dirichletProjRealZero 0 L).continuous.comp_continuousOn (hw_c ω)))
        have htri : ‖nfBoundary K (some M_g) (r : ℝ) (w r ω) - nfBoundary K (some M_g) (r : ℝ) wL -
            (nfBoundary K none (r : ℝ) (w r ω) - nfBoundary K none (r : ℝ) wL)‖ ≤
            c1 * ‖w r ω - wL‖ :=
          ((norm_sub_le _ _).trans (add_le_add hd1 hd2)).trans_eq (by dsimp only [c1]; ring)
        exact (htri.trans (mul_le_mul_of_nonneg_left hle_sup hc1_nn)).trans
          (mul_le_mul_of_nonneg_right hc1_le ((norm_nonneg _).trans hle_sup)))
      (fun ω r hr ↦ by
        let wL := dirichletProjRealZero 0 L (w r ω)
        have hw_bd : ‖w r ω‖ ≤ 2 * R := norm_truncProc_le hR hv_inf.continuousOn_path hr ω
        have hwL_bd : ‖wL‖ ≤ 2 * R := (norm_dirichletProjRealZero_le L (w r ω)).trans hw_bd
        have hwL_supp : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → wL.coeff k = 0 := fun k hk ↦ by
          simp [wL, coeff_dirichletProjRealZero, hk]
        have heq_supp : nfDrift K (some M_g) (r : ℝ) Φ0N wL = nfDrift K none (r : ℝ) Φ0N wL := by
          rw [hΦ0N_tr]; exact nfDrift_some_eq_none_of_supp le_rfl hK1 h4L (r : ℝ) Φ0N hwL_supp
        have hsplit : nfDrift K (some M_g) (r : ℝ) Φ0N (w r ω) -
            nfDrift K none (r : ℝ) Φ0N (w r ω) =
            (nfDrift K (some M_g) (r : ℝ) Φ0N (w r ω) - nfDrift K (some M_g) (r : ℝ) Φ0N wL) -
              (nfDrift K none (r : ℝ) Φ0N (w r ω) - nfDrift K none (r : ℝ) Φ0N wL) := by
          rw [heq_supp]; abel
        change ‖nfDrift K (some M_g) (r : ℝ) Φ0N (w r ω) -
          nfDrift K none (r : ℝ) Φ0N (w r ω)‖ ≤ _
        rw [hsplit]
        have hd1 := norm_nfDrift_sub_le_of_ball le_rfl hK1 (by positivity : 0 ≤ 2 * R)
          (some M_g) (r : ℝ) hΦ0N hw_bd hwL_bd
        have hd2 := norm_nfDrift_sub_le_of_ball le_rfl hK1 (by positivity : 0 ≤ 2 * R)
          none (r : ℝ) hΦ0N hw_bd hwL_bd
        have hle_sup : ‖w r ω - wL‖ ≤ tailSup L ω :=
          norm_le_sSup_image_Iic hr ((hw_c ω).sub
            ((dirichletProjRealZero 0 L).continuous.comp_continuousOn (hw_c ω)))
        have htri : ‖nfDrift K (some M_g) (r : ℝ) Φ0N (w r ω) -
            nfDrift K (some M_g) (r : ℝ) Φ0N wL -
            (nfDrift K none (r : ℝ) Φ0N (w r ω) - nfDrift K none (r : ℝ) Φ0N wL)‖ ≤
            c2 * ‖w r ω - wL‖ :=
          ((norm_sub_le _ _).trans (add_le_add hd1 hd2)).trans_eq (by dsimp only [c2]; ring)
        exact (htri.trans (mul_le_mul_of_nonneg_left hle_sup hc2_nn)).trans
          (mul_le_mul_of_nonneg_right hc2_le ((norm_nonneg _).trans hle_sup)))
      (fun ω r hr ↦ by
        let wL := dirichletProjRealZero 0 L (w r ω)
        have hwL_supp : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → wL.coeff k = 0 := fun k hk ↦ by
          simp [wL, coeff_dirichletProjRealZero, hk]
        have heq_supp : opGamma2 K (some M_g) (r : ℝ) wL Φ0N =
            opGamma2 K none (r : ℝ) wL Φ0N := by
          rw [hΦ0N_tr]; exact opGamma2_some_eq_none_of_supp le_rfl hK0 h4L (r : ℝ) Φ0N hwL_supp
        have hsplit : opGamma2 K (some M_g) (r : ℝ) (w r ω) Φ0N -
            opGamma2 K none (r : ℝ) (w r ω) Φ0N =
            (opGamma2 K (some M_g) (r : ℝ) (w r ω) Φ0N - opGamma2 K (some M_g) (r : ℝ) wL Φ0N) +
              -(opGamma2 K none (r : ℝ) (w r ω) Φ0N - opGamma2 K none (r : ℝ) wL Φ0N) := by
          rw [heq_supp]; abel
        change (opGamma2 K (some M_g) (r : ℝ) (w r ω) Φ0N -
          opGamma2 K none (r : ℝ) (w r ω) Φ0N).hilbertSchmidtNorm ≤ _
        rw [hsplit]
        have hhs1 := (isHilbertSchmidt_opGamma2 K (some M_g) (r : ℝ) (w r ω) hΦ0N).sub
          (isHilbertSchmidt_opGamma2 K (some M_g) (r : ℝ) wL hΦ0N)
        have hhs2 := (isHilbertSchmidt_opGamma2 K none (r : ℝ) (w r ω) hΦ0N).sub
          (isHilbertSchmidt_opGamma2 K none (r : ℝ) wL hΦ0N)
        have htri := hilbertSchmidtNorm_add_le realFourierBasis hhs1 hhs2.neg
        have hneg : (-(opGamma2 K none (r : ℝ) (w r ω) Φ0N -
            opGamma2 K none (r : ℝ) wL Φ0N)).hilbertSchmidtNorm =
            (opGamma2 K none (r : ℝ) (w r ω) Φ0N -
              opGamma2 K none (r : ℝ) wL Φ0N).hilbertSchmidtNorm := by
          rw [← neg_one_smul ℝ (opGamma2 K none (r : ℝ) (w r ω) Φ0N - _),
            ContinuousLinearMap.hilbertSchmidtNorm_smul]; simp
        rw [hneg] at htri
        have hg1 := hilbertSchmidtNorm_opGamma2_sub_u_le K (some M_g) (r : ℝ) (w r ω) wL hΦ0N
        have hg2 := hilbertSchmidtNorm_opGamma2_sub_u_le K none (r : ℝ) (w r ω) wL hΦ0N
        have hle_sup : ‖w r ω - wL‖ ≤ tailSup L ω :=
          norm_le_sSup_image_Iic hr ((hw_c ω).sub
            ((dirichletProjRealZero 0 L).continuous.comp_continuousOn (hw_c ω)))
        have hbd : (opGamma2 K (some M_g) (r : ℝ) (w r ω) Φ0N -
              opGamma2 K (some M_g) (r : ℝ) wL Φ0N +
            -(opGamma2 K none (r : ℝ) (w r ω) Φ0N -
              opGamma2 K none (r : ℝ) wL Φ0N)).hilbertSchmidtNorm ≤ c3 * ‖w r ω - wL‖ :=
          (htri.trans (add_le_add hg1 hg2)).trans_eq (by dsimp only [c3]; ring)
        exact (hbd.trans (mul_le_mul_of_nonneg_left hle_sup hc3_nn)).trans
          (mul_le_mul_of_nonneg_right hc3_le ((norm_nonneg _).trans hle_sup)))
      (fun ω r hr ↦ by
        let wL := dirichletProjRealZero 0 L (w r ω)
        have hw_bd : ‖w r ω‖ ≤ 2 * R := norm_truncProc_le hR hv_inf.continuousOn_path hr ω
        have hwL_bd : ‖wL‖ ≤ 2 * R := (norm_dirichletProjRealZero_le L (w r ω)).trans hw_bd
        have hwL_supp : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → wL.coeff k = 0 := fun k hk ↦ by
          simp [wL, coeff_dirichletProjRealZero, hk]
        have heq_supp : opGamma31 K (some M_g) (r : ℝ) wL wL Φ0N =
            opGamma31 K none (r : ℝ) wL wL Φ0N := by
          rw [hΦ0N_tr]
          exact opGamma31_some_eq_none_of_supp le_rfl hK0 h4L (r : ℝ) Φ0N hwL_supp hwL_supp
        have hsplit : opGamma31 K (some M_g) (r : ℝ) (w r ω) (w r ω) Φ0N -
            opGamma31 K none (r : ℝ) (w r ω) (w r ω) Φ0N =
            (opGamma31 K (some M_g) (r : ℝ) (w r ω) (w r ω) Φ0N -
                opGamma31 K (some M_g) (r : ℝ) wL wL Φ0N) +
              -(opGamma31 K none (r : ℝ) (w r ω) (w r ω) Φ0N -
                opGamma31 K none (r : ℝ) wL wL Φ0N) := by
          rw [heq_supp]; abel
        change (opGamma31 K (some M_g) (r : ℝ) (w r ω) (w r ω) Φ0N -
          opGamma31 K none (r : ℝ) (w r ω) (w r ω) Φ0N).hilbertSchmidtNorm ≤ _
        rw [hsplit]
        have hhs1 := (isHilbertSchmidt_opGamma31 K (some M_g) (r : ℝ) (w r ω) (w r ω) hΦ0N).sub
          (isHilbertSchmidt_opGamma31 K (some M_g) (r : ℝ) wL wL hΦ0N)
        have hhs2 := (isHilbertSchmidt_opGamma31 K none (r : ℝ) (w r ω) (w r ω) hΦ0N).sub
          (isHilbertSchmidt_opGamma31 K none (r : ℝ) wL wL hΦ0N)
        have htri := hilbertSchmidtNorm_add_le realFourierBasis hhs1 hhs2.neg
        have hneg : (-(opGamma31 K none (r : ℝ) (w r ω) (w r ω) Φ0N -
            opGamma31 K none (r : ℝ) wL wL Φ0N)).hilbertSchmidtNorm =
            (opGamma31 K none (r : ℝ) (w r ω) (w r ω) Φ0N -
              opGamma31 K none (r : ℝ) wL wL Φ0N).hilbertSchmidtNorm := by
          rw [← neg_one_smul ℝ (opGamma31 K none (r : ℝ) (w r ω) (w r ω) Φ0N - _),
            ContinuousLinearMap.hilbertSchmidtNorm_smul]; simp
        rw [hneg] at htri
        have hsum_w : ‖w r ω‖ + ‖wL‖ ≤ 4 * R := by linarith
        have hg1 := (hilbertSchmidtNorm_opGamma31_diag_sub_le K (some M_g) (r : ℝ)
          (w r ω) wL hΦ0N).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_w
              (mul_nonneg constGamma31_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)))
            (norm_nonneg _))
        have hg2 := (hilbertSchmidtNorm_opGamma31_diag_sub_le K none (r : ℝ)
          (w r ω) wL hΦ0N).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_w
              (mul_nonneg constGamma31_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)))
            (norm_nonneg _))
        have hle_sup : ‖w r ω - wL‖ ≤ tailSup L ω :=
          norm_le_sSup_image_Iic hr ((hw_c ω).sub
            ((dirichletProjRealZero 0 L).continuous.comp_continuousOn (hw_c ω)))
        have hbd : (opGamma31 K (some M_g) (r : ℝ) (w r ω) (w r ω) Φ0N -
              opGamma31 K (some M_g) (r : ℝ) wL wL Φ0N +
            -(opGamma31 K none (r : ℝ) (w r ω) (w r ω) Φ0N -
              opGamma31 K none (r : ℝ) wL wL Φ0N)).hilbertSchmidtNorm ≤ c4 * ‖w r ω - wL‖ :=
          (htri.trans (add_le_add hg1 hg2)).trans_eq (by dsimp only [c4]; ring)
        exact (hbd.trans (mul_le_mul_of_nonneg_left hle_sup hc4_nn)).trans
          (mul_le_mul_of_nonneg_right hc4_le ((norm_nonneg _).trans hle_sup)))
      (fun ω r hr ↦ by
        let wL := dirichletProjRealZero 0 L (w r ω)
        have hw_bd : ‖w r ω‖ ≤ 2 * R := norm_truncProc_le hR hv_inf.continuousOn_path hr ω
        have hwL_bd : ‖wL‖ ≤ 2 * R := (norm_dirichletProjRealZero_le L (w r ω)).trans hw_bd
        have hwL_supp : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → wL.coeff k = 0 := fun k hk ↦ by
          simp [wL, coeff_dirichletProjRealZero, hk]
        have heq_supp : opGamma32 K (some M_g) (r : ℝ) wL wL Φ0N =
            opGamma32 K none (r : ℝ) wL wL Φ0N := by
          rw [hΦ0N_tr]
          exact opGamma32_some_eq_none_of_supp le_rfl hK0 h4L (r : ℝ) Φ0N hwL_supp hwL_supp
        have hsplit : opGamma32 K (some M_g) (r : ℝ) (w r ω) (w r ω) Φ0N -
            opGamma32 K none (r : ℝ) (w r ω) (w r ω) Φ0N =
            (opGamma32 K (some M_g) (r : ℝ) (w r ω) (w r ω) Φ0N -
                opGamma32 K (some M_g) (r : ℝ) wL wL Φ0N) +
              -(opGamma32 K none (r : ℝ) (w r ω) (w r ω) Φ0N -
                opGamma32 K none (r : ℝ) wL wL Φ0N) := by
          rw [heq_supp]; abel
        change (opGamma32 K (some M_g) (r : ℝ) (w r ω) (w r ω) Φ0N -
          opGamma32 K none (r : ℝ) (w r ω) (w r ω) Φ0N).hilbertSchmidtNorm ≤ _
        rw [hsplit]
        have hhs1 := (isHilbertSchmidt_opGamma32 K (some M_g) (r : ℝ) (w r ω) (w r ω) hΦ0N).sub
          (isHilbertSchmidt_opGamma32 K (some M_g) (r : ℝ) wL wL hΦ0N)
        have hhs2 := (isHilbertSchmidt_opGamma32 K none (r : ℝ) (w r ω) (w r ω) hΦ0N).sub
          (isHilbertSchmidt_opGamma32 K none (r : ℝ) wL wL hΦ0N)
        have htri := hilbertSchmidtNorm_add_le realFourierBasis hhs1 hhs2.neg
        have hneg : (-(opGamma32 K none (r : ℝ) (w r ω) (w r ω) Φ0N -
            opGamma32 K none (r : ℝ) wL wL Φ0N)).hilbertSchmidtNorm =
            (opGamma32 K none (r : ℝ) (w r ω) (w r ω) Φ0N -
              opGamma32 K none (r : ℝ) wL wL Φ0N).hilbertSchmidtNorm := by
          rw [← neg_one_smul ℝ (opGamma32 K none (r : ℝ) (w r ω) (w r ω) Φ0N - _),
            ContinuousLinearMap.hilbertSchmidtNorm_smul]; simp
        rw [hneg] at htri
        have hsum_w : ‖w r ω‖ + ‖wL‖ ≤ 4 * R := by linarith
        have hg1 := (hilbertSchmidtNorm_opGamma32_diag_sub_le K (some M_g) (r : ℝ)
          (w r ω) wL hΦ0N).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_w
              (mul_nonneg constGamma32_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)))
            (norm_nonneg _))
        have hg2 := (hilbertSchmidtNorm_opGamma32_diag_sub_le K none (r : ℝ)
          (w r ω) wL hΦ0N).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_w
              (mul_nonneg constGamma32_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)))
            (norm_nonneg _))
        have hle_sup : ‖w r ω - wL‖ ≤ tailSup L ω :=
          norm_le_sSup_image_Iic hr ((hw_c ω).sub
            ((dirichletProjRealZero 0 L).continuous.comp_continuousOn (hw_c ω)))
        have hbd : (opGamma32 K (some M_g) (r : ℝ) (w r ω) (w r ω) Φ0N -
              opGamma32 K (some M_g) (r : ℝ) wL wL Φ0N +
            -(opGamma32 K none (r : ℝ) (w r ω) (w r ω) Φ0N -
              opGamma32 K none (r : ℝ) wL wL Φ0N)).hilbertSchmidtNorm ≤ c5 * ‖w r ω - wL‖ :=
          (htri.trans (add_le_add hg1 hg2)).trans_eq (by dsimp only [c5]; ring)
        exact (hbd.trans (mul_le_mul_of_nonneg_left hle_sup hc5_nn)).trans
          (mul_le_mul_of_nonneg_right hc5_le ((norm_nonneg _).trans hle_sup)))
    have hψ_zero : (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖ΨN t ω - ΨN t ω‖) '' Iic T) ^ 2 ∂P) = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
      change sSup ((fun t : ℝ≥0 ↦ ‖ΨN t ω - ΨN t ω‖) '' Iic T) ^ 2 = 0
      simp only [sub_self, norm_zero, (nonempty_Iic (a := T)).image_const, csSup_singleton,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    simpa [sub_self, norm_zero, hψ_zero] using h1
  -- DCT on `L → ∫ ω, (C_gal * tailSup L ω) ^ 2 ∂P`, composed with `M_g ↦ M_g / 4 → ∞`
  have hL_lim : Tendsto (fun L : ℕ ↦ ∫ ω, (C_gal * tailSup L ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence
      (bound := fun _ ↦ (C_gal * (4 * R)) ^ 2)
      (fun L ↦ (((htail_meas L).const_mul C_gal).pow_const 2).aestronglyMeasurable)
      (integrable_const ((C_gal * (4 * R)) ^ 2) : Integrable _ P)
      (fun L ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hnn : 0 ≤ C_gal * tailSup L ω := mul_nonneg hCgal_nn
          (Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _)
        exact pow_le_pow_left₀ hnn (mul_le_mul_of_nonneg_left (htail_le L ω) hCgal_nn) 2)
      (Eventually.of_forall fun ω ↦ by
        dsimp only [tailSup]
        have ht := tendsto_sSup_norm_sub_dirichletProjRealZero_of_continuousOn (hw_c ω)
        simpa using ((ht.const_mul C_gal).pow 2))
    simpa using h0
  have hdiv_atTop : Tendsto (fun M_g : ℕ ↦ M_g / 4) atTop atTop :=
    tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨4 * b, fun M_g hM ↦ by omega⟩
  have hrhs_lim : Tendsto (fun M_g : ℕ ↦ C_stab * ∫ ω, (C_gal * tailSup (M_g / 4) ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
    simpa using (hL_lim.comp hdiv_atTop).const_mul C_stab
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (eventually_atTop.2 ⟨4 * N, hbound_ev⟩) hrhs_lim

end GalerkinConvergence

end Papers.arxiv_2610_29935
