module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.ConeChart

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Non-Stationary Cone Estimates on $\mathcal{C}_0$ and the Smooth Cone Locus

This module formalizes Lemmas 5 and 6 (`\label{lemma-cover2}` and `\label{lemma-cover3}`) of
`arXiv:2605.05839`, establishing rapid $2^{-N j - |j|} \tau^{-N - |\beta|}$ decay for the
localized dyadic cone oscillatory integrals $I^\beta_{\varkappa, j}(\tau)$ supported near points
of $\mathcal{C}_0$ and $\mathcal{C} \setminus (\mathcal{C}_0 \cup \mathcal{C}_1 \cup
\mathcal{C}_{\mathrm{st}})$.

## Main declarations

- `Papers.arxiv_2605_05839.lemma5_coneC0_nonstationary_cover`: Lemma 5
  covering neighborhoods of $\mathcal{C}_0$ via tangential vector-field IBP and DCT.
- `Papers.arxiv_2605_05839.lemma6_coneSmooth_nonstationary_cover`: Lemma 6 covering neighborhoods of
  $\mathcal{C} \setminus (\mathcal{C}_0 \cup \mathcal{C}_1 \cup \mathcal{C}_{\mathrm{st}})$.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Section 6, Lemma 5 `\label{lemma-cover2}` (lines 846–945):
    `lemma5_coneC0_nonstationary_cover`.
  - Section 6, Lemma 6 `\label{lemma-cover3}` (lines 947–970):
    `lemma6_coneSmooth_nonstationary_cover`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Tangential Cutoff IBP and Dominated Convergence for $\mathcal{C}_0$ -/

private lemma norm_oscillatory_orthogonal_cutoff_le {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q]
    {Ω K : Set Q} (hΩ : IsOpen Ω) (hK : IsCompact K) (hK_meas : MeasurableSet K) (hKΩ : K ⊆ Ω)
    {X : Q → Q} {φ H : Q → ℝ} {g : Q → ℂ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) (hφX : ∀ q ∈ Ω, fderiv ℝ φ q (X q) = 1)
    (hH : ContDiffOn ℝ ∞ H Ω) (hHX : ∀ q ∈ Ω, fderiv ℝ H q (X q) = 0)
    (hg_cont : Continuous g) (hg_tsupp : tsupport g ⊆ K)
    (hg_zero : ∀ q ∈ Ω, H q = 0 → g q = 0) (hg_smooth : ContDiffOn ℝ ∞ g {q ∈ Ω | H q ≠ 0})
    (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hBk : ∀ q ∈ K, H q ≠ 0 → ‖(Microlocal.transposeVecFieldOp X)^[k] g q‖ ≤ B)
    {freq : ℝ} (hfreq : freq ≠ 0) :
    ‖∫ q, Complex.exp (Complex.I * ((freq * φ q : ℝ) : ℂ)) * g q‖ ≤
      2 * |freq|⁻¹ ^ k * (volume.real K * B) := by
  let cutFun : ℝ → ℝ → Q → ℝ := fun sgn ε q ↦ Real.smoothTransition (sgn * H q / ε - 1)
  have hcut_est : ∀ sgn ε : ℝ, 0 < ε →
      ‖∫ q, Complex.exp (Complex.I * ((freq * φ q : ℝ) : ℂ)) * ((cutFun sgn ε q : ℂ) * g q)‖ ≤
        |freq|⁻¹ ^ k * (volume.real K * B) := by
    intro sgn ε hε
    let ρ := cutFun sgn ε; let u : Q → ℂ := fun q ↦ (ρ q : ℂ) * g q
    let S : Set Q := {q ∈ Ω | 0 < sgn * H q}
    have hS_open : IsOpen S :=
      (continuousOn_const.mul hH.continuousOn).isOpen_inter_preimage hΩ isOpen_Ioi
    have hS_sub_ne : S ⊆ {q ∈ Ω | H q ≠ 0} :=
      fun q ⟨hqΩ, hp⟩ ↦ ⟨hqΩ, fun h0 ↦ by simp [h0] at hp⟩
    have hρ_smooth : ContDiffOn ℝ ∞ ρ Ω :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)) :
        ContDiff ℝ ∞ Real.smoothTransition).comp_contDiffOn
          (((contDiffOn_const.mul hH).div_const ε).sub contDiffOn_const)
    have hρX : ∀ q ∈ Ω, fderiv ℝ ρ q (X q) = 0 := fun q hq ↦ by
      have hHq := (hH.differentiableOn (by simp) q hq).differentiableAt (hΩ.mem_nhds hq)
      have h1 : (fun y ↦ sgn * H y / ε - 1) = fun y ↦ sgn * H y * ε⁻¹ - 1 := by
        ext y; simp [div_eq_mul_inv]
      have harg : HasFDerivAt (fun y ↦ sgn * H y / ε - 1) ((sgn / ε) • fderiv ℝ H q) q := by
        rw [h1]
        refine (((hHq.hasFDerivAt.const_mul sgn).mul_const ε⁻¹).sub_const 1).congr_fderiv ?_
        ext v; simp [div_eq_mul_inv]; ring
      simpa only [smul_apply, smul_eq_mul, hHX q hq, mul_zero] using
        congrArg (fun L : Q →L[ℝ] ℝ ↦ L (X q)) harg.smoothTransition.fderiv
    have hU_zero_compl_S : ∀ q ∉ S, q ∉ tsupport u := by
      intro q hq
      by_cases hqK : q ∈ K
      · have hle : sgn * H q ≤ 0 := by by_contra! hgt; exact hq ⟨hKΩ hqK, hgt⟩
        let W₁ : Set Q := {y ∈ Ω | sgn * H y < ε / 2}
        have hW₁_open : IsOpen W₁ :=
          (continuousOn_const.mul hH.continuousOn).isOpen_inter_preimage hΩ isOpen_Iio
        have hdisj : Disjoint W₁ (Function.support u) := Set.disjoint_left.mpr fun y hy hy_s ↦ by
          have hle_y : sgn * H y / ε - 1 ≤ 0 :=
            sub_nonpos.mpr ((div_le_one hε).mpr (by linarith [hy.2]))
          exact hy_s (by simp [u, ρ, cutFun, Real.smoothTransition.zero_of_nonpos hle_y])
        exact (hdisj.closure_right hW₁_open).notMem_of_mem_left ⟨hKΩ hqK, by linarith⟩
      · exact fun hmem ↦ hqK (hg_tsupp ((closure_mono fun y hy ↦ right_ne_zero_of_mul hy) hmem))
    have hu_supp_KS : tsupport u ⊆ K ∩ S := fun q hq ↦
      ⟨hg_tsupp ((closure_mono fun y hy ↦ right_ne_zero_of_mul hy) hq),
        by_contra fun hn ↦ hU_zero_compl_S q hn hq⟩
    have hu_supp_Ω : tsupport u ⊆ Ω :=
      hu_supp_KS.trans (inter_subset_right.trans (sep_subset _ _))
    have hu_cpt : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport u).trans (hu_supp_KS.trans inter_subset_left))
    have hu_smooth := contDiff_of_tsupport_subset hS_open
      (((Complex.ofRealCLM.contDiff.comp_contDiffOn hρ_smooth).mono (sep_subset _ _)).mul
        (hg_smooth.mono hS_sub_ne)) (hu_supp_KS.trans inter_subset_right)
    have hibp := norm_oscillatory_le_integral_transposeVecFieldOp hΩ hX hφ hφX hu_smooth hu_cpt
      hu_supp_Ω hfreq k
    have hind : ∀ j : ℕ, ContDiffOn ℝ ∞ ((Microlocal.transposeVecFieldOp X)^[j] g) S ∧
        EqOn ((Microlocal.transposeVecFieldOp X)^[j] u)
          (fun q ↦ (ρ q : ℂ) * ((Microlocal.transposeVecFieldOp X)^[j] g q)) S := by
      intro j; induction j with
      | zero => exact ⟨hg_smooth.mono hS_sub_ne, fun _ _ ↦ rfl⟩
      | succ j ih =>
        have htr_S : ContDiffOn ℝ ∞
            (fun y ↦ -((LinearMap.trace ℝ Q (fderiv ℝ X y : Q →ₗ[ℝ] Q) : ℝ) : ℂ)) S := by
          have hreal : ContDiffOn ℝ ∞
              (fun y ↦ LinearMap.trace ℝ Q (fderiv ℝ X y : Q →ₗ[ℝ] Q)) S := by
            simpa only [Function.comp_def, TauCeti.traceCLM_apply] using
              (TauCeti.traceCLM ℝ Q).contDiff.comp_contDiffOn
                ((hX.fderiv_of_isOpen hΩ (m := ∞) (by simp)).mono (sep_subset _ _))
          simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
            (Complex.ofRealCLM.contDiff.comp_contDiffOn hreal).neg
        have happ_S := ((ContinuousLinearMap.apply ℝ ℂ).contDiff.comp_contDiffOn
          (hX.mono (sep_subset _ _))).clm_apply (ih.1.fderiv_of_isOpen hS_open (m := ∞) (by simp))
        have heq_fn : Microlocal.transposeVecFieldOp X
              ((Microlocal.transposeVecFieldOp X)^[j] g) = fun y ↦
            -((LinearMap.trace ℝ Q (fderiv ℝ X y : Q →ₗ[ℝ] Q) : ℝ) : ℂ) *
              ((Microlocal.transposeVecFieldOp X)^[j] g y) -
              fderiv ℝ ((Microlocal.transposeVecFieldOp X)^[j] g) y (X y) := by
          ext y; simp [Microlocal.transposeVecFieldOp_apply, Complex.real_smul]
        refine ⟨?_, fun q hqS ↦ ?_⟩
        · rw [Function.iterate_succ_apply', heq_fn]; exact (htr_S.mul ih.1).sub happ_S
        · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; dsimp only
          have hev_eq : (Microlocal.transposeVecFieldOp X)^[j] u =ᶠ[𝓝 q]
              fun y ↦ (ρ y : ℂ) * ((Microlocal.transposeVecFieldOp X)^[j] g y) :=
            Eventually.mono (hS_open.mem_nhds hqS) ih.2
          have hρq : DifferentiableAt ℝ ρ q :=
            ((hρ_smooth q hqS.1).contDiffAt (hΩ.mem_nhds hqS.1)).differentiableAt (by simp)
          have hgj_q : DifferentiableAt ℝ ((Microlocal.transposeVecFieldOp X)^[j] g) q :=
            ((ih.1 q hqS).contDiffAt (hS_open.mem_nhds hqS)).differentiableAt (by simp)
          have hprod : HasFDerivAt
              (fun y ↦ (ρ y : ℂ) * (Microlocal.transposeVecFieldOp X)^[j] g y)
              ((ρ q : ℂ) • fderiv ℝ ((Microlocal.transposeVecFieldOp X)^[j] g) q +
                ((Microlocal.transposeVecFieldOp X)^[j] g q) •
                  (Complex.ofRealCLM.comp (fderiv ℝ ρ q))) q :=
            ((Complex.ofRealCLM.hasFDerivAt.comp q hρq.hasFDerivAt).mul
              hgj_q.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
                simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
                  Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul])
          have happ_p := congrArg (fun L : Q →L[ℝ] ℂ ↦ L (X q)) hprod.fderiv
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            Complex.ofRealCLM_apply, hρX q hqS.1, Complex.ofReal_zero, smul_eq_mul, mul_zero,
            add_zero] at happ_p
          rw [Microlocal.transposeVecFieldOp_apply, Microlocal.transposeVecFieldOp_apply,
            ih.2 hqS, hev_eq.fderiv_eq, happ_p]
          simp only [Complex.real_smul]; ring
    have huk_le : ∀ q,
        ‖(Microlocal.transposeVecFieldOp X)^[k] u q‖ ≤ K.indicator (fun _ ↦ B) q := by
      intro q; by_cases hq : q ∈ K ∩ S
      · rw [Set.indicator_of_mem hq.1, (hind k).2 hq.2, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_mul (Real.smoothTransition.le_one _)
          (hBk q hq.1 (hS_sub_ne hq.2).2) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
      · rw [image_eq_zero_of_notMem_tsupport fun hm ↦
          hq (hu_supp_KS (tsupport_iterate_transposeVecFieldOp_subset X u k hm)), norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ hB) q
    have huk_cpt : HasCompactSupport ((Microlocal.transposeVecFieldOp X)^[k] u) :=
      hu_cpt.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_iterate_transposeVecFieldOp_subset X u k)
    have hint_le : ∫ q, ‖(Microlocal.transposeVecFieldOp X)^[k] u q‖ ≤ volume.real K * B := by
      have hint_uk := (contDiff_iterate_transposeVecFieldOp
        hΩ hX hu_smooth hu_supp_Ω k).continuous.norm.integrable_of_hasCompactSupport
        (μ := volume) huk_cpt.norm
      calc ∫ q, ‖(Microlocal.transposeVecFieldOp X)^[k] u q‖
          ≤ ∫ q, K.indicator (fun _ ↦ B) q := integral_mono hint_uk
            ((integrable_indicator_iff hK_meas).mpr
              (integrableOn_const (hs := hK.measure_lt_top.ne) (hC := by simp))) huk_le
        _ = volume.real K * B := by rw [integral_indicator_const B hK_meas, smul_eq_mul]
    exact hibp.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by positivity
  let piece : ℝ → ℕ → Q → ℂ := fun sgn m q ↦
    Complex.exp (Complex.I * ((freq * φ q : ℝ) : ℂ)) * ((cutFun sgn (ε m) q : ℂ) * g q)
  let Fm : ℕ → Q → ℂ := fun m q ↦ piece 1 m q + piece (-1) m q
  let F : Q → ℂ := fun q ↦ Complex.exp (Complex.I * ((freq * φ q : ℝ) : ℂ)) * g q
  have hg_cpt : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport g).trans hg_tsupp)
  have hpiece_cont : ∀ sgn m, Continuous (piece sgn m) := fun sgn m ↦ by
    have hexp_on : ContinuousOn (fun q ↦ Complex.exp (Complex.I * ((freq * φ q : ℝ) : ℂ))) Ω :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hφ.continuousOn)))
    have hcut_on : ContinuousOn (fun q ↦ (cutFun sgn (ε m) q : ℂ)) Ω :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.smoothTransition.continuous.comp_continuousOn
          (((continuousOn_const.mul hH.continuousOn).div_const (ε m)).sub continuousOn_const))
    have hc : Continuous (fun q ↦
        (Complex.exp (Complex.I * ((freq * φ q : ℝ) : ℂ)) * (cutFun sgn (ε m) q : ℂ)) * g q) :=
      ((hexp_on.mul hcut_on).mul hg_cont.continuousOn).continuous_of_tsupport_subset hΩ
        (tsupport_mul_subset_right.trans (hg_tsupp.trans hKΩ))
    simpa only [piece, mul_assoc] using hc
  have hpiece_int : ∀ sgn m, Integrable (piece sgn m) := fun sgn m ↦
    (hpiece_cont sgn m).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun q hq ↦
        hg_tsupp (subset_tsupport g fun h0 ↦ hq (by simp [piece, h0])))
  have hcut_zero : ∀ sgn m q, sgn * H q ≤ 0 → cutFun sgn (ε m) q = 0 := fun sgn m q hle ↦
    Real.smoothTransition.zero_of_nonpos
      (by linarith [div_nonpos_of_nonpos_of_nonneg hle (hε_pos m).le])
  have hcut_tend : ∀ sgn q, 0 < sgn * H q →
      Tendsto (fun m ↦ cutFun sgn (ε m) q) atTop (𝓝 1) := fun sgn q hpos ↦ by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / (sgn * H q))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with m hm
    have hm' : 2 / (sgn * H q) < (m : ℝ) + 1 :=
      hM.trans_le (by exact_mod_cast hm.trans (Nat.le_succ m))
    have h2 : 2 < ((m : ℝ) + 1) * (sgn * H q) := (div_lt_iff₀ hpos).mp hm'
    symm; exact Real.smoothTransition.one_of_one_le <| by
      dsimp [ε]; rw [div_inv_eq_mul]; linarith
  have hbound : ∀ m : ℕ, ∀ᵐ q ∂volume, ‖Fm m q‖ ≤ ‖g q‖ := fun m ↦ ae_of_all _ fun q ↦ by
    have hsum_nn := add_nonneg (Real.smoothTransition.nonneg (1 * H q / ε m - 1))
      (Real.smoothTransition.nonneg ((-1) * H q / ε m - 1))
    have hsum_le : cutFun 1 (ε m) q + cutFun (-1) (ε m) q ≤ 1 := by
      rcases le_or_gt (H q) 0 with hH0 | hH0
      · rw [hcut_zero 1 m q (by linarith), zero_add]; exact Real.smoothTransition.le_one _
      · rw [hcut_zero (-1) m q (by linarith), add_zero]; exact Real.smoothTransition.le_one _
    have hFm_eq : Fm m q = Complex.exp (Complex.I * ((freq * φ q : ℝ) : ℂ)) *
        ((cutFun 1 (ε m) q + cutFun (-1) (ε m) q : ℝ) : ℂ) * g q := by
      dsimp [Fm, piece]; push_cast; ring
    rw [hFm_eq, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum_nn]
    exact mul_le_of_le_one_left (norm_nonneg _) hsum_le
  have hlim : ∀ᵐ q ∂volume, Tendsto (fun m ↦ Fm m q) atTop (𝓝 (F q)) := ae_of_all _ fun q ↦ by
    by_cases hq : q ∈ Ω
    · have hof : ∀ {sgn : ℝ}, Tendsto (fun m ↦ cutFun sgn (ε m) q) atTop (𝓝 1) →
          Tendsto (fun m ↦ (cutFun sgn (ε m) q : ℂ)) atTop (𝓝 1) := fun ht ↦ by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp ht
      have hFm_eq : ∀ m, Fm m q = Complex.exp (Complex.I * ((freq * φ q : ℝ) : ℂ)) *
          ((cutFun 1 (ε m) q + cutFun (-1) (ε m) q : ℝ) : ℂ) * g q := fun m ↦ by
        dsimp [Fm, piece]; push_cast; ring
      simp_rw [hFm_eq]
      rcases lt_trichotomy (H q) 0 with hH_neg | hH_zero | hH_pos
      · have ht : Tendsto (fun m ↦
            ((cutFun 1 (ε m) q + cutFun (-1) (ε m) q : ℝ) : ℂ)) atTop (𝓝 1) := by
          have h0 : ∀ m, cutFun 1 (ε m) q = 0 := fun m ↦ hcut_zero 1 m q (by linarith)
          simpa only [h0, zero_add] using hof (hcut_tend (-1) q (by linarith))
        simpa [F] using (tendsto_const_nhds.mul ht).mul tendsto_const_nhds
      · simp [F, hg_zero q hq hH_zero]
      · have ht : Tendsto (fun m ↦
            ((cutFun 1 (ε m) q + cutFun (-1) (ε m) q : ℝ) : ℂ)) atTop (𝓝 1) := by
          have h0 : ∀ m, cutFun (-1) (ε m) q = 0 := fun m ↦ hcut_zero (-1) m q (by linarith)
          simpa only [h0, add_zero] using hof (hcut_tend 1 q (by linarith))
        simpa [F] using (tendsto_const_nhds.mul ht).mul tendsto_const_nhds
    · have hqK : q ∉ K := fun hmem ↦ hq (hKΩ hmem)
      simp [Fm, piece, F, image_eq_zero_of_notMem_tsupport fun hmem ↦ hqK (hg_tsupp hmem)]
  have htend : Tendsto (fun m : ℕ ↦ ∫ q, Fm m q) atTop (𝓝 (∫ q, F q)) :=
    tendsto_integral_of_dominated_convergence (fun q ↦ ‖g q‖)
      (fun m ↦ ((hpiece_cont 1 m).add (hpiece_cont (-1) m)).aestronglyMeasurable)
      (hg_cont.norm.integrable_of_hasCompactSupport hg_cpt.norm) hbound hlim
  refine le_of_tendsto htend.norm (Eventually.of_forall fun m ↦ ?_)
  rw [integral_add (hpiece_int 1 m) (hpiece_int (-1) m)]
  refine (norm_add_le _ _).trans ?_
  linarith [hcut_est 1 (ε m) (hε_pos m), hcut_est (-1) (ε m) (hε_pos m)]

/-! ### 2. Separation from $\mathcal{C}_{\mathrm{st}}$ and Main Cover Lemmas (Lemmas 5 & 6) -/

private lemma stationaryRays_subset_span {d n : ℕ} (θ : SphereX d) (om : SphereY n) :
    stationaryRays θ om ⊆ (ℝ ∙ mkXY (θ : SpaceX d) (om : SpaceY n) : Set (Spacetime d n)) := by
  intro z hz
  rcases mem_stationaryRays_iff.mp hz with ⟨r, _, rfl | rfl⟩ <;>
    [rw [mkXY_smul]; rw [mkXY_smul]] <;>
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private lemma notMem_span_of_mem_coneC_diff_stationaryRays {d n : ℕ}
    {θ : SphereX d} {om : SphereY n} {z : Spacetime d n}
    (hz : z ∈ coneC d n \ stationaryRays θ om) :
    z ∉ (ℝ ∙ mkXY (θ : SpaceX d) (om : SpaceY n) : Set (Spacetime d n)) := by
  rintro hmem; rcases Submodule.mem_span_singleton.mp hmem with ⟨s, rfl⟩
  have hs0 : s ≠ 0 := fun h0 ↦ (mem_coneC_iff.mp hz.1).1 (by simp [h0])
  apply hz.2; rw [mem_stationaryRays_iff]
  rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
  · exact ⟨-s, neg_pos.mpr hs_neg, Or.inr (by rw [neg_neg, mkXY_smul])⟩
  · exact ⟨s, hs_pos, Or.inl (by rw [mkXY_smul])⟩

private lemma exists_ball_disjoint_stationaryRays_and_coneC1 {d n : ℕ}
    (θ : SphereX d) (om : SphereY n) {zStar : Spacetime d n}
    (hzC : zStar ∈ coneC d n) (hz1 : zStar ∉ coneC1 d n) (hzst : zStar ∉ stationaryRays θ om) :
    ∃ ρ₀ > 0, Disjoint (coneC d n ∩ ball zStar ρ₀) (stationaryRays θ om) ∧
      ∀ z ∈ ball zStar ρ₀,
        |upsilon0 z| + ‖tailCoords (fstX z)‖ + ‖tailCoords (sndY z)‖ ≠ 0 := by
  let L : Submodule ℝ (Spacetime d n) := ℝ ∙ mkXY (θ : SpaceX d) (om : SpaceY n)
  have hL_closed : IsClosed (L : Set (Spacetime d n)) := L.isClosed_of_finiteDimensional
  let φ_sep : Spacetime d n → ℝ := fun z ↦
    |upsilon0 z| + ‖(tailCoordsCLM d).comp (fstXCLM d n) z‖ +
      ‖(tailCoordsCLM n).comp (sndYCLM d n) z‖
  have hφ_cont : Continuous φ_sep :=
    (contDiff_upsilon0.continuous.abs.add
      ((tailCoordsCLM d).comp (fstXCLM d n)).continuous.norm).add
      ((tailCoordsCLM n).comp (sndYCLM d n)).continuous.norm
  have hz_S1 : zStar ∈ {z : Spacetime d n | φ_sep z ≠ 0} := by
    simpa [φ_sep] using mt (mem_coneC1_iff_coneC_and_sum_zero hzC).mpr hz1
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp
    (hL_closed.isOpen_compl.inter (isOpen_ne.preimage hφ_cont)) zStar
    ⟨notMem_span_of_mem_coneC_diff_stationaryRays ⟨hzC, hzst⟩, hz_S1⟩
  refine ⟨ρ₀, hρ₀_pos, Set.disjoint_left.mpr fun z ⟨_, hz_ball⟩ hz_st ↦
    (hρ₀_sub hz_ball).1 (stationaryRays_subset_span θ om hz_st),
    fun z hz ↦ by simpa [φ_sep] using (hρ₀_sub hz).2⟩

private lemma shiftedDyadicAmp_eq_zero_of_upsilon0_eq_zero {d n : ℕ}
    (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ) (β : MultiIndex ((d + 1) + (n + 1)))
    (X : SpaceX d) (Y : SpaceY n) (j : ℤ) {z : Spacetime d n} (h0 : upsilon0 z = 0) :
    shiftedDyadicAmp v₀ χTil β X Y j z = 0 := by
  have h0s : upsilon0 (((2 : ℝ) ^ j) • z) = 0 := by
    rw [upsilon0_def, fstX_smul, sndY_smul, headCoord_smul, headCoord_smul, ← mul_add,
      ← upsilon0_def, h0, mul_zero]
  simp [shiftedDyadicAmp_def, dyadicAmp_def, coneAmpDeriv_def, coneAmp_def, h0s]

private lemma fderiv_comp_coneChart {d n : ℕ}
    {Ψ : ParamQ d n → Spacetime d n} {q₀ : ParamQ d n} {zStar : Spacetime d n}
    (hΨ_diff : DifferentiableAt ℝ Ψ q₀) (hΨ_q₀ : Ψ q₀ = zStar)
    {f : Spacetime d n → ℝ} (hf : DifferentiableAt ℝ f zStar) (wQ : ParamQ d n) :
    fderiv ℝ (fun z ↦ f (Ψ z)) q₀ wQ = fderiv ℝ f zStar (fderiv ℝ Ψ q₀ wQ) := by
  have hf' : HasFDerivAt f (fderiv ℝ f zStar) (Ψ q₀) := by rw [hΨ_q₀]; exact hf.hasFDerivAt
  have hfd : HasFDerivAt (f ∘ Ψ) ((fderiv ℝ f zStar).comp (fderiv ℝ Ψ q₀)) q₀ :=
    hf'.comp q₀ hΨ_diff.hasFDerivAt
  change fderiv ℝ (f ∘ Ψ) q₀ wQ = _; rw [hfd.fderiv, ContinuousLinearMap.comp_apply]

private lemma zpow_inv_pow_mul_zpow_two (deg m : ℕ) (j : ℤ) :
    ((2 : ℝ) ^ j)⁻¹ ^ m * (2 : ℝ) ^ (((1 + deg : ℕ) : ℤ) * j) =
      (2 : ℝ) ^ (((1 + deg : ℕ) : ℤ) * j - (m : ℤ) * j) := by
  rw [inv_pow, ← zpow_natCast ((2 : ℝ) ^ j), ← zpow_neg, ← zpow_mul, ← zpow_add₀ two_ne_zero]
  congr 1; ring

private lemma dyadic_zpow_tau_bound (d n deg : ℕ) {τ₀ τ val : ℝ} (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ)
    (j : ℤ) {B₁ B₂ : ℝ} (_hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hle_nonneg : 0 ≤ j →
      val ≤ B₂ * |τ * (2 : ℝ) ^ j|⁻¹ ^ (d + n + deg + 2) *
        (2 : ℝ) ^ (((1 + deg : ℕ) : ℤ) * j))
    (hle_neg : j < 0 →
      val ≤ B₁ * |τ * (2 : ℝ) ^ j|⁻¹ ^ (d + n + deg) * (2 : ℝ) ^ (((1 + deg : ℕ) : ℤ) * j)) :
    val ≤ max (B₂ / τ₀ ^ 2) B₁ /
      ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) * τ ^ (d + n + deg)) := by
  have hτ_pos : 0 < τ := hτ₀.trans_le hτ
  have habs : |τ * (2 : ℝ) ^ j| = τ * (2 : ℝ) ^ j := abs_of_pos (mul_pos hτ_pos (by positivity))
  rcases le_or_gt 0 j with hj | hj
  · have hstep := hle_nonneg hj; rw [habs, mul_inv, mul_pow] at hstep
    have hpow_tau : (τ⁻¹) ^ (d + n + deg + 2) ≤ (τ₀ ^ 2)⁻¹ * (τ ^ (d + n + deg))⁻¹ := by
      rw [pow_add, mul_comm ((τ⁻¹) ^ (d + n + deg)), inv_pow, inv_pow]
      exact mul_le_mul ((inv_le_inv₀ (pow_pos hτ_pos 2) (pow_pos hτ₀ 2)).mpr
        (pow_le_pow_left₀ hτ₀.le hτ 2)) le_rfl (by positivity) (by positivity)
    have hpow_2 : ((2 : ℝ) ^ j)⁻¹ ^ (d + n + deg + 2) * (2 : ℝ) ^ (((1 + deg : ℕ) : ℤ) * j) =
        ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|))⁻¹ := by
      rw [zpow_inv_pow_mul_zpow_two, ← zpow_neg]; congr 1; rw [abs_of_nonneg hj]; push_cast; ring
    calc val
        ≤ B₂ * (τ⁻¹ ^ (d + n + deg + 2) * (((2 : ℝ) ^ j)⁻¹ ^ (d + n + deg + 2) *
            (2 : ℝ) ^ (((1 + deg : ℕ) : ℤ) * j))) := hstep.trans_eq (by ring)
      _ ≤ B₂ * (((τ ^ (d + n + deg))⁻¹ * (τ₀ ^ 2)⁻¹) *
            ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|))⁻¹) := by
          rw [hpow_2]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (hpow_tau.trans_eq (mul_comm _ _)) (by positivity)) hB₂
      _ = (B₂ / τ₀ ^ 2) / ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) * τ ^ (d + n + deg)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hstep := hle_neg hj; rw [habs, mul_inv, mul_pow] at hstep
    have hpow_2 : ((2 : ℝ) ^ j)⁻¹ ^ (d + n + deg) * (2 : ℝ) ^ (((1 + deg : ℕ) : ℤ) * j) =
        ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|))⁻¹ := by
      rw [zpow_inv_pow_mul_zpow_two, ← zpow_neg]; congr 1; rw [abs_of_neg hj]; push_cast; ring
    calc val
        ≤ B₁ * (τ⁻¹ ^ (d + n + deg) * (((2 : ℝ) ^ j)⁻¹ ^ (d + n + deg) *
            (2 : ℝ) ^ (((1 + deg : ℕ) : ℤ) * j))) := hstep.trans_eq (by ring)
      _ = B₁ / ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) * τ ^ (d + n + deg)) := by
          rw [hpow_2, inv_pow, div_eq_mul_inv, mul_inv]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

private def coneHeadFun {d n : ℕ} (ζStar : SphereX d) (σStar : SphereY n)
    (Um : BarX d →ₗᵢ[ℝ] SpaceX d) (Up : BarY n →ₗᵢ[ℝ] SpaceY n) (u : ParamU d n) : ℝ :=
  headCoord (Microlocal.lambertSphereCap ζStar Um (uXCLM d n u)) +
    headCoord (Microlocal.lambertSphereCap σStar Up (uYCLM d n u))

private lemma contDiffOn_coneHeadFun {d n : ℕ} (ζStar : SphereX d) (σStar : SphereY n)
    (Um : BarX d →ₗᵢ[ℝ] SpaceX d) (Up : BarY n →ₗᵢ[ℝ] SpaceY n) :
    ContDiffOn ℝ ∞ (coneHeadFun ζStar σStar Um Up) (ball (0 : ParamU d n) (1 / 2)) := by
  have heq : coneHeadFun ζStar σStar Um Up = fun u ↦
      headCoordCLM d (Microlocal.lambertSphereCap ζStar Um (uXCLM d n u)) +
      headCoordCLM n (Microlocal.lambertSphereCap σStar Up (uYCLM d n u)) := by
    ext u; simp [coneHeadFun]
  rw [heq]; intro u hu
  have hu1 : ‖uXCLM d n u‖ < 1 := by
    rw [uXCLM_apply]
    exact (norm_fst_le u).trans_lt ((mem_ball_zero_iff.mp hu).trans (by norm_num))
  have hu2 : ‖uYCLM d n u‖ < 1 := by
    rw [uYCLM_apply]
    exact (norm_snd_le u).trans_lt ((mem_ball_zero_iff.mp hu).trans (by norm_num))
  have h1 := (headCoordCLM d).contDiff.contDiffAt.comp u
    (((contDiffOn_lambertSphereCap_ball ζStar Um _ (mem_ball_zero_iff.mpr hu1)).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu1))).comp u
        (uXCLM d n).contDiff.contDiffAt)
  have h2 := (headCoordCLM n).contDiff.contDiffAt.comp u
    (((contDiffOn_lambertSphereCap_ball σStar Up _ (mem_ball_zero_iff.mpr hu2)).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu2))).comp u
        (uYCLM d n).contDiff.contDiffAt)
  exact (h1.add h2).contDiffWithinAt

private lemma upsilon0_coneChart_eq {d n : ℕ}
    {rStar : ℝ} {ζStar : SphereX d} {σStar : SphereY n}
    {Um : BarX d →ₗᵢ[ℝ] SpaceX d} {Up : BarY n →ₗᵢ[ℝ] SpaceY n}
    (hUm : ∀ u, ⟪(ζStar : SpaceX d), Um u⟫_ℝ = 0)
    (hUp : ∀ v, ⟪(σStar : SpaceY n), Up v⟫_ℝ = 0)
    {δ : ℝ} (hδ1 : δ ≤ rStar / 2) (hδ2 : δ ≤ 1 / 2) :
    ∀ q ∈ ball (WithLp.toLp 2 (rStar, (0 : ParamU d n))) δ,
      upsilon0 (coneChart hUm hUp q) = q.fst * coneHeadFun ζStar σStar Um Up q.snd :=
  fun q hq ↦ by
    rw [(coneChart_eq_coneChartSmooth_of_ball hUm hUp hδ1 hδ2 q hq).2.2.2.2,
      coneChartSmooth_apply]
    simp only [upsilon0_mkXY, headCoord_smul, coneHeadFun, uXCLM_apply, uYCLM_apply, ← mul_add]

private lemma fderiv_upsilon0_coneChart_eq {d n : ℕ}
    {rStar : ℝ} (hrStar : 0 < rStar) {ζStar : SphereX d} {σStar : SphereY n}
    {Um : BarX d →ₗᵢ[ℝ] SpaceX d} {Up : BarY n →ₗᵢ[ℝ] SpaceY n}
    (hUm : ∀ u, ⟪(ζStar : SpaceX d), Um u⟫_ℝ = 0)
    (hUp : ∀ v, ⟪(σStar : SpaceY n), Up v⟫_ℝ = 0)
    (hh0 : coneHeadFun ζStar σStar Um Up 0 = 0) :
    let q₀ : ParamQ d n := WithLp.toLp 2 (rStar, (0 : ParamU d n))
    ∀ vQ : ParamQ d n,
      fderiv ℝ (fun z ↦ upsilon0 (coneChart hUm hUp z)) q₀ vQ =
        rStar * fderiv ℝ (coneHeadFun ζStar σStar Um Up) 0 vQ.snd := by
  intro q₀ vQ; let h := coneHeadFun ζStar σStar Um Up
  have hδ₀_pos : 0 < min (rStar / 2) (1 / 2) := lt_min (half_pos hrStar) (by norm_num)
  have h0_diff : DifferentiableAt ℝ h 0 :=
    (((contDiffOn_coneHeadFun ζStar σStar Um Up 0 (mem_ball_self (by norm_num))).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num))))).differentiableAt (by simp)
  have hev : (fun z ↦ upsilon0 (coneChart hUm hUp z)) =ᶠ[𝓝 q₀]
      fun z ↦ qRCLM d n z * h (qUCLM d n z) :=
    Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos)) fun z hz ↦ by
      dsimp only
      rw [upsilon0_coneChart_eq hUm hUp (min_le_left _ _) (min_le_right _ _) z hz,
        qRCLM_apply, qUCLM_apply]
  have h0_at : HasFDerivAt h (fderiv ℝ h 0) (qUCLM d n q₀) := by
    simpa [q₀] using h0_diff.hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ h (qUCLM d n z)) ((fderiv ℝ h 0).comp (qUCLM d n)) q₀ :=
    h0_at.comp q₀ (qUCLM d n).hasFDerivAt
  have h0q : h (qUCLM d n q₀) = 0 := by simpa [q₀] using hh0
  have hmul : HasFDerivAt (fun z : ParamQ d n ↦ qRCLM d n z * h (qUCLM d n z))
      (rStar • ((fderiv ℝ h 0).comp (qUCLM d n))) q₀ := by
    refine ((qRCLM d n).hasFDerivAt.mul hcomp).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, qRCLM_apply, smul_eq_mul,
      h0q, zero_mul, add_zero, q₀, WithLp.toLp_fst]
  rw [hev.fderiv_eq, hmul.fderiv]; simp [h]

private lemma coneChart_base_smooth {d n : ℕ} {zStar : Spacetime d n} {rStar : ℝ}
    (hrStar : 0 < rStar) {ζStar : SphereX d} {σStar : SphereY n}
    {Um : BarX d →ₗᵢ[ℝ] SpaceX d} {Up : BarY n →ₗᵢ[ℝ] SpaceY n}
    (hUm : ∀ u, ⟪(ζStar : SpaceX d), Um u⟫_ℝ = 0)
    (hUp : ∀ v, ⟪(σStar : SpaceY n), Up v⟫_ℝ = 0)
    (hz_eq : coneParam ζStar σStar rStar = zStar) :
    0 < min (rStar / 2) (1 / 2) ∧
      ContDiffOn ℝ ∞ (coneChart hUm hUp)
        (ball (WithLp.toLp 2 (rStar, (0 : ParamU d n))) (min (rStar / 2) (1 / 2))) ∧
      coneChart hUm hUp (WithLp.toLp 2 (rStar, (0 : ParamU d n))) = zStar ∧
      DifferentiableAt ℝ (coneChart hUm hUp) (WithLp.toLp 2 (rStar, (0 : ParamU d n))) := by
  have hδ₀_pos : 0 < min (rStar / 2) (1 / 2) := lt_min (half_pos hrStar) (by norm_num)
  have hΨ_smooth₀ : ContDiffOn ℝ ∞ (coneChart hUm hUp)
      (ball (WithLp.toLp 2 (rStar, (0 : ParamU d n))) (min (rStar / 2) (1 / 2))) :=
    contDiffOn_coneChart hUm hUp (min_le_left _ _) (min_le_right _ _)
  refine ⟨hδ₀_pos, hΨ_smooth₀, by simpa using hz_eq, ?_⟩
  exact ((hΨ_smooth₀ _ (mem_ball_self hδ₀_pos)).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos))).differentiableAt (by simp)

private lemma exists_cover_of_paramQ_field {d n : ℕ}
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) (θ : SphereX d) (om : SphereY n)
    {R : ℝ} (hR : 0 ≤ R) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {zStar : Spacetime d n} (hzC : zStar ∈ coneC d n) (hz1 : zStar ∉ coneC1 d n)
    (hzst : zStar ∉ stationaryRays θ om)
    {rStar : ℝ} (hrStar : 0 < rStar) {ζStar : SphereX d} {σStar : SphereY n}
    {Um : BarX d →ₗᵢ[ℝ] SpaceX d} {Up : BarY n →ₗᵢ[ℝ] SpaceY n}
    (hUm : ∀ u, ⟪(ζStar : SpaceX d), Um u⟫_ℝ = 0)
    (hUp : ∀ v, ⟪(σStar : SpaceY n), Up v⟫_ℝ = 0)
    (hz_eq : coneParam ζStar σStar rStar = zStar)
    {δ₃ : ℝ} (hδ₃_pos : 0 < δ₃) (hδ₃_le : δ₃ ≤ min (rStar / 2) (1 / 2))
    {Z : ParamQ d n → ParamQ d n}
    (hZ_smooth : ContDiffOn ℝ ∞ Z (ball (WithLp.toLp 2 (rStar, (0 : ParamU d n))) δ₃))
    (hDφ_Zq₀ : fderiv ℝ (fun y ↦ phasePhi θ om (coneChart hUm hUp y))
      (WithLp.toLp 2 (rStar, (0 : ParamU d n)))
      (Z (WithLp.toLp 2 (rStar, (0 : ParamU d n)))) ≠ 0)
    (c_fac : ℝ) (_hc_nn : 0 ≤ c_fac)
    (hibp : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₃ →
      let q₀ : ParamQ d n := WithLp.toLp 2 (rStar, (0 : ParamU d n))
      let Ω := ball q₀ δ
      let K := closedBall q₀ (3 * δ / 4)
      let Ψ := coneChart hUm hUp
      let φ_phase : ParamQ d n → ℝ := fun q ↦ phasePhi θ om (Ψ q)
      let X_field : ParamQ d n → ParamQ d n := fun q ↦ (fderiv ℝ φ_phase q (Z q))⁻¹ • Z q
      ContDiffOn ℝ ∞ X_field Ω → ContDiffOn ℝ ∞ φ_phase Ω →
      (∀ q ∈ Ω, fderiv ℝ φ_phase q (X_field q) = 1) →
      ∀ (κQ : ParamQ d n → ℂ), ContDiff ℝ ∞ κQ → tsupport κQ ⊆ K →
      ∀ (X₀ : SpaceX d) (Y₀ : SpaceY n) (j : ℤ) (τ : ℝ) (k : ℕ) (B : ℝ),
        τ₀ ≤ τ → 0 ≤ B →
        let g : ParamQ d n → ℂ := fun q ↦ κQ q * shiftedDyadicAmp v₀ χTil β X₀ Y₀ j (Ψ q)
        tsupport g ⊆ K → Continuous g →
        (∀ q ∈ K, upsilon0 (Ψ q) ≠ 0 → ‖(Microlocal.transposeVecFieldOp X_field)^[k] g q‖ ≤ B) →
        ‖∫ q : ParamQ d n,
          Complex.exp (Complex.I * (((τ * (2 : ℝ) ^ j) * φ_phase q : ℝ) : ℂ)) * g q‖ ≤
          c_fac * |τ * (2 : ℝ) ^ j|⁻¹ ^ k * (volume.real K * B)) :
    ∃ U : Set (Spacetime d n), IsOpen U ∧ zStar ∈ U ∧ IsCompact (closure U) ∧
      Disjoint (coneC d n ∩ U) (stationaryRays θ om) ∧
      ∀ ⦃κ : Spacetime d n → ℂ⦄, IsSmoothConeCutoff (coneC d n ∩ U) κ →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ (X : SpaceX d) (Y : SpaceY n), ‖X‖ + ‖Y‖ ≤ R →
            ∀ τ : ℝ, τ₀ ≤ τ → ∀ j : ℤ,
              ‖cutoffRayIntegral v₀ χTil β X Y θ om κ j τ‖ ≤
                C / ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) * τ ^ (d + n + β.degree)) := by
  let q₀ : ParamQ d n := WithLp.toLp 2 (rStar, (0 : ParamU d n))
  let Ψ := coneChart hUm hUp; let δ₀ : ℝ := min (rStar / 2) (1 / 2)
  obtain ⟨hδ₀_pos, hΨ_smooth₀, hΨ_q₀, _⟩ :=
    coneChart_base_smooth hrStar hUm hUp hz_eq
  let φ_phase : ParamQ d n → ℝ := fun q ↦ phasePhi θ om (Ψ q)
  have hφ_smooth₀ : ContDiffOn ℝ ∞ φ_phase (ball q₀ δ₀) :=
    (contDiff_phasePhi θ om).comp_contDiffOn hΨ_smooth₀
  have hDφZ_open : IsOpen {q ∈ ball q₀ δ₃ | fderiv ℝ φ_phase q (Z q) ≠ 0} :=
    (((hφ_smooth₀.mono (ball_subset_ball hδ₃_le)).fderiv_of_isOpen isOpen_ball (m := ∞)
      (by simp)).continuousOn.clm_apply hZ_smooth.continuousOn).isOpen_inter_preimage
      isOpen_ball isOpen_ne
  obtain ⟨δ₄', hδ₄'_pos, hδ₄'_sub⟩ := Metric.isOpen_iff.mp hDφZ_open q₀
    ⟨mem_ball_self hδ₃_pos, hDφ_Zq₀⟩
  let δ₄ : ℝ := min δ₃ δ₄'; have hδ₄_pos : 0 < δ₄ := lt_min hδ₃_pos hδ₄'_pos
  have hδ₄_le_δ₀ : δ₄ ≤ δ₀ := (min_le_left _ _).trans hδ₃_le
  let X_field : ParamQ d n → ParamQ d n := fun q ↦ (fderiv ℝ φ_phase q (Z q))⁻¹ • Z q
  have hX_smooth₄ : ContDiffOn ℝ ∞ X_field (ball q₀ δ₄) :=
    ((((hφ_smooth₀.mono (ball_subset_ball hδ₄_le_δ₀)).fderiv_of_isOpen isOpen_ball (m := ∞)
      (by simp)).clm_apply (hZ_smooth.mono (ball_subset_ball (min_le_left _ _)))).inv
      fun q hq ↦ (hδ₄'_sub (ball_subset_ball (min_le_right _ _) hq)).2).smul
      (hZ_smooth.mono (ball_subset_ball (min_le_left _ _)))
  obtain ⟨ρ₀, hρ₀_pos, hdisj_st₀, hsep_ρ₀⟩ :=
    exists_ball_disjoint_stationaryRays_and_coneC1 θ om hzC hz1 hzst
  obtain ⟨δ₅, hδ₅_pos, hδ₅_ball⟩ := Metric.tendsto_nhds_nhds.mp
    (((hΨ_smooth₀ q₀ (mem_ball_self hδ₀_pos)).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos))).continuousAt.tendsto) ρ₀ hρ₀_pos
  let δ : ℝ := min δ₄ δ₅; have hδ_pos : 0 < δ := lt_min hδ₄_pos hδ₅_pos
  have hδ_le_δ₄ : δ ≤ δ₄ := min_le_left _ _
  have hδ_le_δ₃ : δ ≤ δ₃ := hδ_le_δ₄.trans (min_le_left _ _)
  have hδ_le_δ₀ : δ ≤ δ₀ := hδ_le_δ₃.trans hδ₃_le
  let ρ : ℝ := min ρ₀ (min (rStar / 4) (min (δ / 4) (rStar * δ / 8)))
  have hρ_pos : 0 < ρ :=
    lt_min hρ₀_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨ball zStar ρ, isOpen_ball, mem_ball_self hρ_pos,
    (isCompact_closedBall zStar ρ).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall,
    hdisj_st₀.mono_left (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))),
    fun κ hκ ↦ ?_⟩
  obtain ⟨κQ, hκQ_smooth, hκQ_tsupp, hcut_eq⟩ :=
    cutoffRayIntegral_eq_integral_paramQ v₀ hχ β θ om hrStar hUm hUp hz_eq hδ_pos
      (hδ_le_δ₀.trans (min_le_left _ _)) (hδ_le_δ₀.trans (min_le_right _ _))
      isOpen_ball (ball_subset_ball (min_le_right _ _)) hκ
  let Ω : Set (ParamQ d n) := ball q₀ δ; let K : Set (ParamQ d n) := closedBall q₀ (3 * δ / 4)
  have hKΩ : K ⊆ Ω := closedBall_subset_ball (by linarith)
  have hX_smooth : ContDiffOn ℝ ∞ X_field Ω := hX_smooth₄.mono (ball_subset_ball hδ_le_δ₄)
  have hφ_smooth : ContDiffOn ℝ ∞ φ_phase Ω := hφ_smooth₀.mono (ball_subset_ball hδ_le_δ₀)
  have hφX : ∀ q ∈ Ω, fderiv ℝ φ_phase q (X_field q) = 1 := fun q hq ↦ by
    dsimp [X_field]; rw [ContinuousLinearMap.map_smul, smul_eq_mul,
      inv_mul_cancel₀ (hδ₄'_sub (ball_subset_ball (hδ_le_δ₄.trans (min_le_right _ _)) hq)).2]
  have hsep_K : ∀ z ∈ Ψ '' K,
      |upsilon0 z| + ‖tailCoords (fstX z)‖ + ‖tailCoords (sndY z)‖ ≠ 0 := by
    rintro _ ⟨q, hqK, rfl⟩; refine hsep_ρ₀ (Ψ q) ?_; rw [← hΨ_q₀, mem_ball]
    exact hδ₅_ball (mem_ball.mp (ball_subset_ball (min_le_right _ _) (hKΩ hqK)))
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_norm_transposeVecFieldOp_iterate_mul_comp_le v₀ hχ β hR
    isOpen_ball (isCompact_closedBall q₀ (3 * δ / 4)) hKΩ hX_smooth
    (hΨ_smooth₀.mono (ball_subset_ball hδ_le_δ₀)) hsep_K hκQ_smooth (d + n + β.degree)
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_norm_transposeVecFieldOp_iterate_mul_comp_le v₀ hχ β hR
    isOpen_ball (isCompact_closedBall q₀ (3 * δ / 4)) hKΩ hX_smooth
    (hΨ_smooth₀.mono (ball_subset_ball hδ_le_δ₀)) hsep_K hκQ_smooth (d + n + β.degree + 2)
  let B₁ : ℝ := c_fac * volume.real K * C₁; let B₂ : ℝ := c_fac * volume.real K * C₂
  refine ⟨max (B₂ / τ₀ ^ 2) B₁, by positivity, fun X₀ Y₀ hXY τ hτ j ↦ ?_⟩
  rw [hcut_eq X₀ Y₀ j τ]
  let g : ParamQ d n → ℂ := fun q ↦ κQ q * shiftedDyadicAmp v₀ χTil β X₀ Y₀ j (Ψ q)
  have hg_tsupp : tsupport g ⊆ K := tsupport_mul_subset_left.trans hκQ_tsupp
  have hg_cont : Continuous g :=
    (hκQ_smooth.continuous.continuousOn.mul
      ((continuous_shiftedDyadicAmp v₀ hχ β X₀ Y₀ j).comp_continuousOn
        (hΨ_smooth₀.mono (ball_subset_ball hδ_le_δ₀)).continuousOn)).continuous_of_tsupport_subset
      isOpen_ball (hg_tsupp.trans hKΩ)
  refine dyadic_zpow_tau_bound d n β.degree hτ₀ hτ j (by positivity) (by positivity)
    (fun _ ↦ (hibp hδ_pos hδ_le_δ₃ hX_smooth hφ_smooth hφX κQ hκQ_smooth hκQ_tsupp X₀ Y₀ j τ
      (d + n + β.degree + 2) (C₂ * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j)) hτ (by positivity)
      hg_tsupp hg_cont (fun q hq hups ↦ hC₂ X₀ Y₀ hXY j q hq hups)).trans_eq
      (by dsimp [B₂]; ring))
    (fun _ ↦ (hibp hδ_pos hδ_le_δ₃ hX_smooth hφ_smooth hφX κQ hκQ_smooth hκQ_tsupp X₀ Y₀ j τ
      (d + n + β.degree) (C₁ * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j)) hτ (by positivity)
      hg_tsupp hg_cont (fun q hq hups ↦ hC₁ X₀ Y₀ hXY j q hq hups)).trans_eq
      (by dsimp [B₁]; ring))

/-- **Lemma 5**: every point $z^* \in \mathcal{C}_0$ has an open
neighborhood $U \subset \mathbb{R}^{N+2}$ separated from $\mathcal{C}_{\mathrm{st}}$ with
compact closure such that for any smooth cone cutoff
$\varkappa \in C_0^\infty(\mathcal{C} \cap U)$, the localized dyadic oscillatory integral
satisfies the uniform bound
$|I^\beta_{\varkappa, j}(\tau)| \le C 2^{-N j - |j|} \tau^{-N - |\beta|}$ for all
$\|X\| + \|Y\| \le R$, $\tau \ge \tau_0$, and $j \in \mathbb{Z}$. -/
theorem lemma5_coneC0_nonstationary_cover {d n : ℕ} (_hd : 1 ≤ d) (_hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {R : ℝ} (hR : 0 ≤ R) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {zStar : Spacetime d n} (hzStar : zStar ∈ coneC0 d n) :
    ∃ U : Set (Spacetime d n), IsOpen U ∧ zStar ∈ U ∧ IsCompact (closure U) ∧
      Disjoint (coneC d n ∩ U) (stationaryRays θ om) ∧
      ∀ ⦃κ : Spacetime d n → ℂ⦄, IsSmoothConeCutoff (coneC d n ∩ U) κ →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ (X : SpaceX d) (Y : SpaceY n), ‖X‖ + ‖Y‖ ≤ R →
            ∀ τ : ℝ, τ₀ ≤ τ → ∀ j : ℤ,
              ‖cutoffRayIntegral v₀ χTil β X Y θ om κ j τ‖ ≤
                C / ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) * τ ^ (d + n + β.degree)) := by
  have hzC : zStar ∈ coneC d n := coneC0_subset_coneC hzStar
  have hz1 : zStar ∉ coneC1 d n := fun h1 ↦ disjoint_coneC0_coneC1.le_bot ⟨hzStar, h1⟩
  have hzst : zStar ∉ stationaryRays θ om := fun hst ↦
    (stationaryRays_subset_coneC_diff hnt hst).2 (Or.inl hzStar)
  obtain ⟨rStar, ζStar, σStar, Um, Up, hrStar, hUm, hUp, hz_eq⟩ := exists_coneParam_polar hzC
  let q₀ : ParamQ d n := WithLp.toLp 2 (rStar, (0 : ParamU d n))
  let Ψ := coneChart hUm hUp; let δ₀ : ℝ := min (rStar / 2) (1 / 2)
  obtain ⟨hδ₀_pos, hΨ_smooth₀, hΨ_q₀, hΨ_q₀_diff⟩ :=
    coneChart_base_smooth hrStar hUm hUp hz_eq
  let h := coneHeadFun ζStar σStar Um Up
  have hh_smooth₀ := contDiffOn_coneHeadFun ζStar σStar Um Up
  have hh_q := upsilon0_coneChart_eq hUm hUp (min_le_left (rStar / 2) (1 / 2)) (min_le_right _ _)
  have hh_zero : h 0 = 0 := by
    have h0 : upsilon0 (Ψ q₀) = 0 := by
      dsimp only [Ψ, q₀]; rw [hΨ_q₀]; exact (mem_coneC0_iff.mp hzStar).2.2.1
    rw [hh_q q₀ (mem_ball_self hδ₀_pos)] at h0; exact (mul_eq_zero.mp h0).resolve_left hrStar.ne'
  have h0_diff := ((hh_smooth₀ 0 (mem_ball_self (by norm_num))).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).differentiableAt (by simp)
  have hh_fderiv_rel := fderiv_upsilon0_coneChart_eq hrStar hUm hUp hh_zero
  have hgrad_h0_ne : ∇ h 0 ≠ 0 := by
    intro hgrad0
    obtain ⟨w, hw_ups, hw_ups0⟩ := exists_tangent_coneC_upsilon0_ne_zero hzStar
    obtain ⟨wQ, hwQ⟩ := exists_fderiv_coneChart_eq hrStar hUm hUp hz_eq hw_ups
    have hcomp := fderiv_comp_coneChart hΨ_q₀_diff hΨ_q₀
      (hasFDerivAt_upsilon0 zStar).differentiableAt wQ
    rw [hwQ, hh_fderiv_rel wQ, h0_diff.hasGradientAt.fderiv_apply, hgrad0, inner_zero_left,
      mul_zero] at hcomp
    exact hw_ups0 hcomp.symm
  obtain ⟨v, hv_ups, hv_ups0, hv_phi⟩ := lemma1_dPhi_on_coneC0_ne_zero hnt hzStar
  obtain ⟨vQ, hvQ⟩ := exists_fderiv_coneChart_eq hrStar hUm hUp hz_eq hv_ups
  let vr : ℝ := vQ.fst; let vu : ParamU d n := vQ.snd
  have hvu_orth : ⟪∇ h 0, vu⟫_ℝ = 0 := by
    have hcomp := fderiv_comp_coneChart hΨ_q₀_diff hΨ_q₀
      (hasFDerivAt_upsilon0 zStar).differentiableAt vQ
    rw [hvQ, hv_ups0, hh_fderiv_rel vQ, h0_diff.hasGradientAt.fderiv_apply] at hcomp
    exact (mul_eq_zero.mp (by simpa [h, vu] using hcomp.symm)).resolve_left hrStar.ne'
  have hgrad_h_smooth : ContDiffOn ℝ ∞ (∇ h) (ball (0 : ParamU d n) (1 / 2)) := fun u hu ↦
    (((hh_smooth₀ u hu).contDiffAt
      (isOpen_ball.mem_nhds hu)).gradient_right (by simp)).contDiffWithinAt
  have hgrad_cont : ContinuousAt (∇ h) 0 :=
    ((hgrad_h_smooth 0 (mem_ball_self (by norm_num))).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp isOpen_ne (∇ h 0) hgrad_h0_ne
  obtain ⟨δ₂, hδ₂_pos, hδ₂_ball⟩ := Metric.tendsto_nhds_nhds.mp hgrad_cont.tendsto δ₁ hδ₁_pos
  let δ₃ : ℝ := min δ₀ δ₂; have hδ₃_pos : 0 < δ₃ := lt_min hδ₀_pos hδ₂_pos
  have hq_snd : ∀ {r : ℝ} {q : ParamQ d n}, q ∈ ball q₀ r → q.snd ∈ ball (0 : ParamU d n) r :=
    fun {r q} hq ↦ mem_ball_zero_iff.mpr ((by simpa [q₀] using norm_snd_le (q - q₀) :
      ‖q.snd‖ ≤ ‖q - q₀‖).trans_lt (by simpa [dist_eq_norm] using mem_ball.mp hq))
  have hgrad_ne_ball : ∀ u ∈ ball (0 : ParamU d n) δ₃, ∇ h u ≠ 0 := fun u hu ↦
    hδ₁_sub (hδ₂_ball (lt_of_lt_of_le (mem_ball.mp hu) (min_le_right _ _)))
  let Z : ParamQ d n → ParamQ d n := fun q ↦
    let u := qUCLM d n q; WithLp.toLp 2 (vr, vu - (⟪∇ h u, vu⟫_ℝ / ‖∇ h u‖ ^ 2) • ∇ h u)
  have hZ_smooth₃ : ContDiffOn ℝ ∞ Z (ball q₀ δ₃) := by
    intro q hq
    have hu_mem : qUCLM d n q ∈ ball (0 : ParamU d n) δ₃ := by simpa using hq_snd hq
    have hu_half := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu_mem
    have hgrad_q := ((hgrad_h_smooth _ hu_half).contDiffAt
      (isOpen_ball.mem_nhds hu_half)).comp q (qUCLM d n).contDiff.contDiffAt
    have hden_ne := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hgrad_ne_ball _ hu_mem))
    exact (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (ParamU d n)).symm.contDiff.contDiffAt).comp q
      (contDiffAt_const.prodMk (contDiffAt_const.sub (((hgrad_q.inner ℝ contDiffAt_const).div
        (hgrad_q.norm_sq ℝ) hden_ne).smul hgrad_q)))).contDiffWithinAt
  have hZq₀ : Z q₀ = vQ := by
    have horth : ⟪∇ h (qUCLM d n q₀), vu⟫_ℝ = 0 := by simpa [q₀] using hvu_orth
    change WithLp.toLp 2 (vr, vu - (⟪∇ h (qUCLM d n q₀), vu⟫_ℝ /
      ‖∇ h (qUCLM d n q₀)‖ ^ 2) • ∇ h (qUCLM d n q₀)) = vQ
    rw [horth, zero_div, zero_smul, sub_zero]; rfl
  have hDφ_Zq₀ : fderiv ℝ (fun y ↦ phasePhi θ om (Ψ y)) q₀ (Z q₀) ≠ 0 := by
    rw [hZq₀, fderiv_comp_coneChart hΨ_q₀_diff hΨ_q₀
      (hasFDerivAt_phasePhi θ om zStar).differentiableAt vQ, hvQ]
    exact hv_phi
  refine exists_cover_of_paramQ_field v₀ hχ β θ om hR hτ₀ hzC hz1 hzst hrStar hUm hUp hz_eq
    hδ₃_pos (min_le_left _ _) hZ_smooth₃ hDφ_Zq₀ 2 (by norm_num) ?_
  intro δ _ hδ_le q₀' Ω K Ψ' φ_phase X_field hX_smooth hφ_smooth hφX κQ hκQ_smooth _
    X₀ Y₀ j τ k B hτ hB g hg_tsupp hg_cont hBk
  have hKΩ : K ⊆ Ω := closedBall_subset_ball (by linarith)
  have hΩ_sub3 : Ω ⊆ ball q₀ δ₃ := ball_subset_ball hδ_le
  have hΩ_sub0 : Ω ⊆ ball q₀ δ₀ := hΩ_sub3.trans (ball_subset_ball (min_le_left _ _))
  let HQ : ParamQ d n → ℝ := fun q ↦ h (qUCLM d n q)
  have hHQ_smooth : ContDiffOn ℝ ∞ HQ Ω := fun q hq ↦ by
    have hu_half : qUCLM d n q ∈ ball (0 : ParamU d n) (1 / 2) := by
      simpa using ball_subset_ball (min_le_right _ _) (hq_snd (hΩ_sub0 hq))
    exact (((hh_smooth₀ _ hu_half).contDiffAt (isOpen_ball.mem_nhds hu_half)).comp q
      (qUCLM d n).contDiff.contDiffAt).contDiffWithinAt
  have hHQ_X : ∀ q ∈ Ω, fderiv ℝ HQ q (X_field q) = 0 := fun q hq ↦ by
    have hu_mem3 : qUCLM d n q ∈ ball (0 : ParamU d n) δ₃ := by
      simpa using hq_snd (hΩ_sub3 hq)
    have hu_half := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu_mem3
    have hhu_diff : DifferentiableAt ℝ h (qUCLM d n q) :=
      ((hh_smooth₀ _ hu_half).contDiffAt (isOpen_ball.mem_nhds hu_half)).differentiableAt
        (by simp)
    have hZ_orth : ⟪∇ h (qUCLM d n q), qUCLM d n (Z q)⟫_ℝ = 0 := by
      have hne : ‖∇ h (qUCLM d n q)‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (hgrad_ne_ball _ hu_mem3))
      have hZq : qUCLM d n (Z q) = vu -
          (⟪∇ h (qUCLM d n q), vu⟫_ℝ / ‖∇ h (qUCLM d n q)‖ ^ 2) • ∇ h (qUCLM d n q) := by
        simp [Z]
      rw [hZq, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hne, sub_self]
    change fderiv ℝ (h ∘ qUCLM d n) q (X_field q) = 0
    rw [(hhu_diff.hasFDerivAt.comp q (qUCLM d n).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hhu_diff.hasGradientAt.fderiv_apply]
    change ⟪∇ h (qUCLM d n q), qUCLM d n ((fderiv ℝ φ_phase q (Z q))⁻¹ • Z q)⟫_ℝ = 0
    rw [map_smul, inner_smul_right, hZ_orth, mul_zero]
  have hq_fst_pos : ∀ q ∈ Ω, 0 < q.fst := fun q hq ↦ by
    linarith [(coneChart_eq_coneChartSmooth_of_ball hUm hUp (min_le_left _ _)
      (min_le_right _ _) q (hΩ_sub0 hq)).1]
  have hg_zero : ∀ q ∈ Ω, HQ q = 0 → g q = 0 := fun q hq hH0 ↦ by
    have hH0' : coneHeadFun ζStar σStar Um Up q.snd = 0 := by simpa [HQ, h] using hH0
    have hups0 : upsilon0 (Ψ' q) = 0 := by
      rw [hh_q q (hΩ_sub0 hq), hH0', mul_zero]
    simp [g, shiftedDyadicAmp_eq_zero_of_upsilon0_eq_zero v₀ χTil β X₀ Y₀ j hups0]
  have hg_smooth : ContDiffOn ℝ ∞ g {q ∈ Ω | HQ q ≠ 0} :=
    hκQ_smooth.contDiffOn.mul ((contDiffOn_shiftedDyadicAmp v₀ hχ β X₀ Y₀ j).comp
      ((hΨ_smooth₀.mono hΩ_sub0).mono (sep_subset _ _)) fun q ⟨hq, hHne⟩ ↦ by
        have hHne' : coneHeadFun ζStar σStar Um Up q.snd ≠ 0 := by simpa [HQ, h] using hHne
        change upsilon0 (Ψ' q) ≠ 0; rw [hh_q q (hΩ_sub0 hq)]
        exact mul_ne_zero (hq_fst_pos q hq).ne' hHne')
  have hBk' : ∀ q ∈ K, HQ q ≠ 0 → ‖(Microlocal.transposeVecFieldOp X_field)^[k] g q‖ ≤ B :=
    fun q hq hHne ↦ hBk q hq <| by
      have hHne' : coneHeadFun ζStar σStar Um Up q.snd ≠ 0 := by simpa [HQ, h] using hHne
      rw [hh_q q (hΩ_sub0 (hKΩ hq))]; exact mul_ne_zero (hq_fst_pos q (hKΩ hq)).ne' hHne'
  exact norm_oscillatory_orthogonal_cutoff_le isOpen_ball (isCompact_closedBall q₀' (3 * δ / 4))
    measurableSet_closedBall hKΩ hX_smooth hφ_smooth hφX hHQ_smooth hHQ_X hg_cont hg_tsupp
    hg_zero hg_smooth k hB hBk' (mul_ne_zero (hτ₀.trans_le hτ).ne' (by positivity))

/-- **Lemma 6**: every point
$z^* \in \mathcal{C} \setminus (\mathcal{C}_0 \cup \mathcal{C}_1 \cup
\mathcal{C}_{\mathrm{st}})$ has an open neighborhood $U \subset \mathbb{R}^{N+2}$ separated from
$\mathcal{C}_{\mathrm{st}}$ with compact closure such that for any smooth cone cutoff
$\varkappa \in C_0^\infty(\mathcal{C} \cap U)$, the localized dyadic oscillatory integral
satisfies $|I^\beta_{\varkappa, j}(\tau)| \le C 2^{-N j - |j|} \tau^{-N - |\beta|}$ for all
$\|X\| + \|Y\| \le R$, $\tau \ge \tau_0$, and $j \in \mathbb{Z}$. -/
theorem lemma6_coneSmooth_nonstationary_cover {d n : ℕ} (_hd : 1 ≤ d) (_hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {θ : SphereX d} {om : SphereY n}
    (_hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {R : ℝ} (hR : 0 ≤ R) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {zStar : Spacetime d n}
    (hzStar : zStar ∈ coneC d n \ (coneC0 d n ∪ coneC1 d n ∪ stationaryRays θ om)) :
    ∃ U : Set (Spacetime d n), IsOpen U ∧ zStar ∈ U ∧ IsCompact (closure U) ∧
      Disjoint (coneC d n ∩ U) (stationaryRays θ om) ∧
      ∀ ⦃κ : Spacetime d n → ℂ⦄, IsSmoothConeCutoff (coneC d n ∩ U) κ →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ (X : SpaceX d) (Y : SpaceY n), ‖X‖ + ‖Y‖ ≤ R →
            ∀ τ : ℝ, τ₀ ≤ τ → ∀ j : ℤ,
              ‖cutoffRayIntegral v₀ χTil β X Y θ om κ j τ‖ ≤
                C / ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) * τ ^ (d + n + β.degree)) := by
  have hzC : zStar ∈ coneC d n := hzStar.1
  have hz0 : zStar ∉ coneC0 d n := fun h ↦ hzStar.2 (Or.inl (Or.inl h))
  have hz1 : zStar ∉ coneC1 d n := fun h ↦ hzStar.2 (Or.inl (Or.inr h))
  have hzst : zStar ∉ stationaryRays θ om := fun h ↦ hzStar.2 (Or.inr h)
  have hups0_ne : upsilon0 zStar ≠ 0 := fun h0 ↦
    hz0 (by rw [coneC0_eq_sep_coneC_diff_coneC1]; exact ⟨⟨hzC, hz1⟩, h0⟩)
  obtain ⟨rStar, ζStar, σStar, Um, Up, hrStar, hUm, hUp, hz_eq⟩ := exists_coneParam_polar hzC
  let q₀ : ParamQ d n := WithLp.toLp 2 (rStar, (0 : ParamU d n))
  let Ψ := coneChart hUm hUp; let δ₀ : ℝ := min (rStar / 2) (1 / 2)
  obtain ⟨hδ₀_pos, hΨ_smooth₀, hΨ_q₀, hΨ_q₀_diff⟩ :=
    coneChart_base_smooth hrStar hUm hUp hz_eq
  obtain ⟨v, hv_ups, hv_phi⟩ := lemma1_dPhi_on_coneC_ne_zero ⟨hzC, hzst⟩
  obtain ⟨vQ, hvQ⟩ := exists_fderiv_coneChart_eq hrStar hUm hUp hz_eq hv_ups
  have hne_open : IsOpen {q ∈ ball q₀ δ₀ | upsilon0 (Ψ q) ≠ 0} :=
    (contDiff_upsilon0.continuous.comp_continuousOn hΨ_smooth₀.continuousOn).isOpen_inter_preimage
      isOpen_ball isOpen_ne
  obtain ⟨δ₃, hδ₃_pos, hδ₃_sub⟩ := Metric.isOpen_iff.mp hne_open q₀
    ⟨mem_ball_self hδ₀_pos, by dsimp only [Ψ, q₀]; rw [hΨ_q₀]; exact hups0_ne⟩
  let δ₃' : ℝ := min δ₀ δ₃
  have hδ₃'_pos : 0 < δ₃' := lt_min hδ₀_pos hδ₃_pos
  have hDφ_Zq₀ : fderiv ℝ (fun y ↦ phasePhi θ om (Ψ y)) q₀ vQ ≠ 0 := by
    rw [fderiv_comp_coneChart hΨ_q₀_diff hΨ_q₀
      (hasFDerivAt_phasePhi θ om zStar).differentiableAt vQ, hvQ]
    exact hv_phi
  refine exists_cover_of_paramQ_field v₀ hχ β θ om hR hτ₀ hzC hz1 hzst hrStar hUm hUp hz_eq
    hδ₃'_pos (min_le_left _ _) contDiffOn_const hDφ_Zq₀ 1 zero_le_one ?_
  intro δ _ hδ_le q₀' Ω K Ψ' φ_phase X_field hX_smooth hφ_smooth hφX κQ hκQ_smooth _
    X₀ Y₀ j τ k B hτ hB g hg_tsupp _ hBk
  have hKΩ : K ⊆ Ω := closedBall_subset_ball (by linarith)
  have hΩ_sub0 : Ω ⊆ ball q₀ δ₀ := ball_subset_ball (hδ_le.trans (min_le_left _ _))
  have hΩ_sub3 : Ω ⊆ ball q₀ δ₃ := ball_subset_ball (hδ_le.trans (min_le_right _ _))
  have hg_smooth : ContDiff ℝ ∞ g := contDiff_of_tsupport_subset isOpen_ball
    (hκQ_smooth.contDiffOn.mul ((contDiffOn_shiftedDyadicAmp v₀ hχ β X₀ Y₀ j).comp
      (hΨ_smooth₀.mono hΩ_sub0) fun q hq ↦ (hδ₃_sub (hΩ_sub3 hq)).2))
    (hg_tsupp.trans hKΩ)
  have hg_cpt : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q₀' (3 * δ / 4))
      ((subset_tsupport g).trans hg_tsupp)
  have hibp := norm_oscillatory_le_integral_transposeVecFieldOp isOpen_ball hX_smooth hφ_smooth
    hφX hg_smooth hg_cpt (hg_tsupp.trans hKΩ) (freq := τ * (2 : ℝ) ^ j)
    (mul_ne_zero (hτ₀.trans_le hτ).ne' (by positivity)) k
  have huk_cpt : HasCompactSupport ((Microlocal.transposeVecFieldOp X_field)^[k] g) :=
    hg_cpt.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_iterate_transposeVecFieldOp_subset X_field g k)
  have huk_int := (contDiff_iterate_transposeVecFieldOp isOpen_ball hX_smooth hg_smooth
    (hg_tsupp.trans hKΩ) k).continuous.norm.integrable_of_hasCompactSupport (μ := volume)
    huk_cpt.norm
  have hK_int : Integrable (K.indicator fun _ ↦ B) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := (isCompact_closedBall q₀' (3 * δ / 4)).measure_lt_top.ne)
        (hC := by simp))
  have hint_le : ∫ q, ‖(Microlocal.transposeVecFieldOp X_field)^[k] g q‖ ≤ volume.real K * B := by
    calc ∫ q, ‖(Microlocal.transposeVecFieldOp X_field)^[k] g q‖
        ≤ ∫ q, K.indicator (fun _ ↦ B) q := integral_mono huk_int hK_int fun q ↦ by
            by_cases hq : q ∈ K
            · rw [Set.indicator_of_mem hq]; exact hBk q hq (hδ₃_sub (hΩ_sub3 (hKΩ hq))).2
            · rw [image_eq_zero_of_notMem_tsupport fun hm ↦
                hq (hg_tsupp (tsupport_iterate_transposeVecFieldOp_subset X_field g k hm)),
                norm_zero]
              exact Set.indicator_nonneg (fun _ _ ↦ hB) q
      _ = volume.real K * B := by
          rw [integral_indicator_const B measurableSet_closedBall, smul_eq_mul]
  rw [one_mul]; exact hibp.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))

end Papers.arxiv_2605_05839

end
