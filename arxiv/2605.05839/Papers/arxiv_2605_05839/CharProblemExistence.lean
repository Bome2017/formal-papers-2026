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

public import Papers.arxiv_2605_05839.CharProblemPairing

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Existence of Solutions to the Characteristic Ultrahyperbolic Problem

This module proves that the Fourier-multiplier trajectory `charProblemSol v₀` satisfies the
distributional characteristic ultrahyperbolic PDE and initial condition (1.1)–(1.2) of
`arXiv:2605.05839` for any $v_0 \in L^2(\mathbb{R}^{N+1})$.

## Main declarations

- `Papers.arxiv_2605_05839.isCharProblemSolution_charProblemSol`: `charProblemSol v₀` is a
  solution of the distributional characteristic problem (1.1)–(1.2).

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Characteristic problem `\label{eqn-psi}`, and well-posedness
    (lines 63–94).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

/-! ### Slice continuity, compact support, and Fubini pairing -/

private theorem sliceCharCLM_fourierInv_continuous_and_compact_support {d n : ℕ}
    (ψ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) :
    Continuous
        (fun p : ℝ × InitSpace d n ↦ 𝓕⁻ (sliceCharCLM d n p.1 (toSchwartzComplexCLM ψ)) p.2) ∧
      ∃ R : ℝ, 0 ≤ R ∧ (∀ t : ℝ, R < |t| → sliceCharCLM d n t (toSchwartzComplexCLM ψ) = 0) ∧
        (∀ t : ℝ, R < |t| → ∀ w : InitSpace d n,
          𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w = 0) ∧
        ∀ w : InitSpace d n,
          Continuous (fun t : ℝ ↦ 𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w) := by
  let Ψ : 𝓢(CharSpacetime d n, ℂ) := toSchwartzComplexCLM ψ
  change Continuous (fun p : ℝ × InitSpace d n ↦ 𝓕⁻ (sliceCharCLM d n p.1 Ψ) p.2) ∧
    ∃ R : ℝ, 0 ≤ R ∧ (∀ t : ℝ, R < |t| → sliceCharCLM d n t Ψ = 0) ∧
      (∀ t : ℝ, R < |t| → ∀ w : InitSpace d n, 𝓕⁻ (sliceCharCLM d n t Ψ) w = 0) ∧
      ∀ w : InitSpace d n, Continuous (fun t : ℝ ↦ 𝓕⁻ (sliceCharCLM d n t Ψ) w)
  have hΨ_cs : HasCompactSupport (Ψ : CharSpacetime d n → ℂ) := by
    have hcomp_eq : (Ψ : CharSpacetime d n → ℂ) = Complex.ofReal ∘ ψ :=
      funext (toSchwartzComplexCLM_apply ψ)
    rw [hcomp_eq]
    exact ψ.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨R, hR⟩ := hΨ_cs.isCompact.isBounded.subset_closedBall (0 : CharSpacetime d n)
  let R' : ℝ := max 0 R
  have hR' : 0 ≤ R' := le_max_left _ _
  have hzero_t : ∀ t : ℝ, R' < |t| → sliceCharCLM d n t Ψ = 0 := by
    intro t ht
    ext w
    have hnotin : mkChar t w ∉ tsupport (Ψ : CharSpacetime d n → ℂ) := by
      intro hmem
      have hnorm : ‖mkChar t w‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
      have htnorm : |t| ≤ ‖mkChar t w‖ := by
        rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), norm_sq_charSpacetime_eq,
          charT_mkChar, sq_abs]
        linarith [sq_nonneg ‖charSlice (mkChar t w)‖]
      linarith [le_max_right (0 : ℝ) R]
    rw [zero_apply, sliceCharCLM_apply]
    exact image_eq_zero_of_notMem_tsupport hnotin
  have hcont_t : Continuous (fun t : ℝ ↦ sliceCharCLM d n t Ψ) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, (schwartz_withSeminorms ℂ (InitSpace d n) ℂ).tendsto_nhds]
    intro ⟨k, m⟩ ε hε
    let L := mkCharRightCLM d n
    have haff (t : ℝ) : (fun u : InitSpace d n ↦ Ψ (mkChar t u)) =
        (fun q ↦ (Ψ : CharSpacetime d n → ℂ) (mkChar t 0 + q)) ∘ L := by
      ext u; simp only [Function.comp_apply, L, mkCharRightCLM_apply]
      rw [← mkChar_add, add_zero, zero_add]
    have hiter (t : ℝ) (w : InitSpace d n) :
        iteratedFDeriv ℝ m (sliceCharCLM d n t Ψ) w =
          (iteratedFDeriv ℝ m Ψ (mkChar t w)).compContinuousLinearMap fun _ ↦ L := by
      have hs' : ContDiff ℝ m (fun q ↦ (Ψ : CharSpacetime d n → ℂ) (mkChar t 0 + q)) :=
        (Ψ.smooth'.comp (contDiff_const.add contDiff_id)).of_le (by simp)
      rw [show (⇑(sliceCharCLM d n t Ψ)) = fun u ↦ Ψ (mkChar t u) from
        funext (sliceCharCLM_apply t Ψ)]
      rw [haff t, L.iteratedFDeriv_comp_right hs' w le_rfl,
        iteratedFDeriv_comp_add_left (n := m) (f := (Ψ : CharSpacetime d n → ℂ))]
      have hq : mkChar t 0 + L w = mkChar t w := by
        simp only [L, mkCharRightCLM_apply]
        rw [← mkChar_add, add_zero, zero_add]
      rw [hq]
    have hdΨ_cont :
        Continuous (fun q ↦ iteratedFDeriv ℝ (m + 1) (Ψ : CharSpacetime d n → ℂ) q) :=
      (Ψ.smooth ((m + 1 : ℕ) : ℕ∞)).continuous_iteratedFDeriv le_rfl
    have hdΨ_cs :
        HasCompactSupport (iteratedFDeriv ℝ (m + 1) (Ψ : CharSpacetime d n → ℂ)) :=
      hΨ_cs.iteratedFDeriv (m + 1)
    obtain ⟨B, hB⟩ := hdΨ_cont.bounded_above_of_compact_support hdΨ_cs
    let M : ℝ := R' + 1
    let C : ℝ := M ^ k * ‖L‖ ^ m * max 0 B
    have hδ : 0 < ε / (C + 1) := by positivity
    filter_upwards [ball_mem_nhds t₀ hδ] with t ht
    have ht_abs : |t - t₀| < ε / (C + 1) := by simpa [Real.dist_eq] using ht
    have ht_eps : |t - t₀| * C < ε := by
      have hC1 : 0 < C + 1 := by positivity
      calc |t - t₀| * C ≤ (ε / (C + 1)) * C :=
            mul_le_mul_of_nonneg_right ht_abs.le (by positivity)
        _ < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hC1]
            nlinarith [hε]
    refine (SchwartzMap.seminorm_le_bound ℂ k m (sliceCharCLM d n t Ψ - sliceCharCLM d n t₀ Ψ)
      (by positivity) fun w ↦ ?_).trans_lt ht_eps
    have hiter_sub : iteratedFDeriv ℝ m (sliceCharCLM d n t Ψ - sliceCharCLM d n t₀ Ψ) w =
        (iteratedFDeriv ℝ m Ψ (mkChar t w) -
          iteratedFDeriv ℝ m Ψ (mkChar t₀ w)).compContinuousLinearMap fun _ ↦ L := by
      have hsub_coe : (⇑(sliceCharCLM d n t Ψ - sliceCharCLM d n t₀ Ψ)) =
          ⇑(sliceCharCLM d n t Ψ) - ⇑(sliceCharCLM d n t₀ Ψ) := funext fun _ ↦ rfl
      rw [hsub_coe,
        iteratedFDeriv_sub_apply
          ((sliceCharCLM d n t Ψ).smooth m).contDiffAt
          ((sliceCharCLM d n t₀ Ψ).smooth m).contDiffAt,
        hiter t w, hiter t₀ w]
      ext v; simp
    by_cases hwM : M ≤ ‖w‖
    · have hw_out (s : ℝ) : R < ‖mkChar s w‖ := by
        have hw1 : M ≤ ‖mkChar s w‖ := by
          rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), norm_sq_charSpacetime_eq,
            charSlice_mkChar]
          nlinarith [sq_nonneg (charT (mkChar s w))]
        linarith [le_max_right (0 : ℝ) R]
      have hzero (s : ℝ) : iteratedFDeriv ℝ m Ψ (mkChar s w) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ by
          have hnorm := mem_closedBall_zero_iff.mp
            (hR (tsupport_iteratedFDeriv_subset m hmem))
          linarith [hw_out s]
      rw [hiter_sub, hzero t, hzero t₀, sub_self]
      have hcomp0 : (0 : CharSpacetime d n [×m]→L[ℝ] ℂ).compContinuousLinearMap
          (fun _ : Fin m ↦ L) = 0 := by ext v; simp
      rw [hcomp0, norm_zero, mul_zero]
      exact mul_nonneg (abs_nonneg _) (by positivity)
    · push Not at hwM
      have hmv : ‖iteratedFDeriv ℝ m Ψ (mkChar t w) - iteratedFDeriv ℝ m Ψ (mkChar t₀ w)‖ ≤
          max 0 B * |t - t₀| := by
        let g : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ CharSpacetime d n) ℂ :=
          fun s ↦ iteratedFDeriv ℝ m (Ψ : CharSpacetime d n → ℂ) (mkChar s w)
        have hmk_aff : (fun s : ℝ ↦ mkChar s w) = fun s ↦ mkChar 0 w + s • basisCharT d n :=
          funext fun s ↦ mkChar_aff_basisCharT s w
        have hg_diff : Differentiable ℝ g := by
          have hΨm : Differentiable ℝ (iteratedFDeriv ℝ m (Ψ : CharSpacetime d n → ℂ)) :=
            (Ψ.smooth ((m + 1 : ℕ) : ℕ∞)).differentiable_iteratedFDeriv
              (mod_cast Nat.lt_succ_self m)
          have hmk : Differentiable ℝ (fun s : ℝ ↦ mkChar s w) := by
            rw [hmk_aff]
            exact (differentiable_const _).add (differentiable_id.smul_const _)
          exact hΨm.comp hmk
        have hg_deriv : ∀ s : ℝ, ‖deriv g s‖ ≤ max 0 B := by
          intro s
          have hmk_s : HasFDerivAt (fun r : ℝ ↦ mkChar r w)
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCharT d n)) s := by
            rw [hmk_aff]
            have h0 := (hasFDerivAt_const (𝕜 := ℝ) (mkChar 0 w) s).add
              ((hasFDerivAt_id (𝕜 := ℝ) s).smul_const (basisCharT d n))
            refine h0.congr_fderiv ?_
            ext a; simp
          have hΨ_at : HasFDerivAt (iteratedFDeriv ℝ m (Ψ : CharSpacetime d n → ℂ))
              (fderiv ℝ (iteratedFDeriv ℝ m (Ψ : CharSpacetime d n → ℂ)) (mkChar s w))
              (mkChar s w) :=
            ((Ψ.smooth ((m + 1 : ℕ) : ℕ∞)).differentiable_iteratedFDeriv
              (mod_cast Nat.lt_succ_self m) _).hasFDerivAt
          have hd : deriv g s =
              fderiv ℝ (iteratedFDeriv ℝ m (Ψ : CharSpacetime d n → ℂ)) (mkChar s w)
                (basisCharT d n) := by
            change deriv (iteratedFDeriv ℝ m (Ψ : CharSpacetime d n → ℂ) ∘ fun r ↦ mkChar r w) s =
              _
            rw [HasDerivAt.deriv ((hΨ_at.comp s hmk_s).hasDerivAt)]
            simp
          rw [hd]
          have hnb : ‖basisCharT d n‖ ≤ 1 := by
            have hb_norm : ‖basisCharT d n‖ = 1 := by
              rw [basisCharT_def, PiLp.norm_single, norm_one]
            exact hb_norm.le
          have hnorm_fd :
              ‖fderiv ℝ (iteratedFDeriv ℝ m (Ψ : CharSpacetime d n → ℂ)) (mkChar s w)‖ =
              ‖iteratedFDeriv ℝ (m + 1) (Ψ : CharSpacetime d n → ℂ) (mkChar s w)‖ := by
            rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
              LinearIsometryEquiv.norm_map]
          have hf_nonneg : 0 ≤
              ‖fderiv ℝ (iteratedFDeriv ℝ m (Ψ : CharSpacetime d n → ℂ)) (mkChar s w)‖ :=
            norm_nonneg _
          calc ‖fderiv ℝ (iteratedFDeriv ℝ m (Ψ : CharSpacetime d n → ℂ)) (mkChar s w)
                  (basisCharT d n)‖
              ≤ ‖fderiv ℝ (iteratedFDeriv ℝ m (Ψ : CharSpacetime d n → ℂ)) (mkChar s w)‖ *
                  ‖basisCharT d n‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖fderiv ℝ (iteratedFDeriv ℝ m (Ψ : CharSpacetime d n → ℂ)) (mkChar s w)‖ * 1 :=
                mul_le_mul_of_nonneg_left hnb hf_nonneg
            _ = ‖iteratedFDeriv ℝ (m + 1) (Ψ : CharSpacetime d n → ℂ) (mkChar s w)‖ := by
                rw [mul_one, hnorm_fd]
            _ ≤ B := hB (mkChar s w)
            _ ≤ max 0 B := le_max_right _ _
        have hmv_real := Convex.norm_image_sub_le_of_norm_deriv_le
          (f := g) (fun s _ ↦ hg_diff.differentiableAt) (fun s _ ↦ hg_deriv s)
          convex_univ (mem_univ t₀) (mem_univ t)
        simpa only [g, Real.norm_eq_abs, mul_comm (max 0 B)] using hmv_real
      have hcomp_le := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ m Ψ (mkChar t w) - iteratedFDeriv ℝ m Ψ (mkChar t₀ w))
        (fun _ : Fin m ↦ L)
      simp only [Finset.prod_const, Finset.card_fin] at hcomp_le
      calc ‖w‖ ^ k * ‖iteratedFDeriv ℝ m (sliceCharCLM d n t Ψ - sliceCharCLM d n t₀ Ψ) w‖
          ≤ M ^ k * (‖iteratedFDeriv ℝ m Ψ (mkChar t w) -
              iteratedFDeriv ℝ m Ψ (mkChar t₀ w)‖ * ‖L‖ ^ m) := by
            rw [hiter_sub]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwM.le k) hcomp_le
              (norm_nonneg _) (by positivity)
        _ ≤ M ^ k * (max 0 B * |t - t₀| * ‖L‖ ^ m) := by gcongr
        _ = |t - t₀| * C := by dsimp [C]; ring
  have hcont_F : Continuous (fun t : ℝ ↦ 𝓕⁻ (sliceCharCLM d n t Ψ)) :=
    (FourierTransform.continuous_fourierInv (E := 𝓢(InitSpace d n, ℂ))).comp hcont_t
  have heval : Continuous (fun p : 𝓢(InitSpace d n, ℂ) × InitSpace d n ↦ p.1 p.2) := by
    let toBCF := SchwartzMap.toBoundedContinuousFunctionCLM ℂ (InitSpace d n) ℂ
    have heq : (fun p : 𝓢(InitSpace d n, ℂ) × InitSpace d n ↦ p.1 p.2) =
        fun p ↦ (toBCF p.1) p.2 := rfl
    rw [heq]
    exact Continuous.eval (toBCF.continuous.comp continuous_fst) continuous_snd
  refine ⟨?_, R', hR', hzero_t, (fun t ht w ↦ ?_), fun w ↦ ?_⟩
  · have hpair : Continuous (fun p : ℝ × InitSpace d n ↦
        (𝓕⁻ (sliceCharCLM d n p.1 Ψ), p.2)) :=
      (hcont_F.comp continuous_fst).prodMk continuous_snd
    exact heval.comp hpair
  · rw [hzero_t t ht, FourierTransform.fourierInv_zero, zero_apply]
  · exact heval.comp (hcont_F.prodMk continuous_const)

private theorem continuous_t_fourierInv_sliceCharCLM {d n : ℕ}
    (ψ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) (w : InitSpace d n) :
    Continuous (fun t : ℝ ↦ 𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w) :=
  (sliceCharCLM_fourierInv_continuous_and_compact_support ψ).2.choose_spec.2.2.2 w

private theorem sliceCharCLM_toLp_integrable_norm {d n : ℕ}
    (Ψ : 𝓢(CharSpacetime d n, ℂ)) {R : ℝ} (_hR : 0 ≤ R)
    (hsupp : ∀ t : ℝ, R < |t| → sliceCharCLM d n t Ψ = 0) :
    Integrable (fun t : ℝ ↦ ‖(sliceCharCLM d n t Ψ).toLp 2‖) := by
  have hcont : Continuous (fun t : ℝ ↦ ‖(sliceCharCLM d n t Ψ).toLp 2‖) :=
    continuous_norm.comp (continuous_sliceCharCLM_toLp Ψ)
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 R) fun t ht ↦ ?_)
  rw [mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at ht
  rw [hsupp t ht, ← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_zero, norm_zero]

private theorem norm_fourierInv_slice_toLp {d n : ℕ}
    (Ψ : 𝓢(CharSpacetime d n, ℂ)) (t : ℝ) :
    ‖((𝓕⁻ (sliceCharCLM d n t Ψ)).memLp 2 volume).norm.toLp _‖ =
      ‖(sliceCharCLM d n t Ψ).toLp 2‖ := by
  rw [← SchwartzMap.norm_fourierInv_toL2_eq (sliceCharCLM d n t Ψ),
    Lp.norm_toLp _ ((𝓕⁻ (sliceCharCLM d n t Ψ)).memLp 2 volume).norm,
    eLpNorm_norm _ ((𝓕⁻ (sliceCharCLM d n t Ψ)).continuous.aestronglyMeasurable),
    Lp.norm_def]
  congr 1
  exact (eLpNorm_congr_ae (SchwartzMap.coeFn_toLp (𝓕⁻ (sliceCharCLM d n t Ψ)) 2)).symm

private theorem norm_fourier_Lp_norm_toLp {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) :
    ‖((Lp.memLp (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))).norm).toLp _‖ = ‖v₀‖ := by
  rw [← MeasureTheory.Lp.norm_fourier_eq v₀,
    Lp.norm_toLp _ (Lp.memLp (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))).norm,
    eLpNorm_norm _
      (Lp.aestronglyMeasurable (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))),
    ← Lp.norm_def]

private theorem charProblemSol_pairing_fubini {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))
    (ψ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) :
    (∫ t : ℝ, ∫ w : InitSpace d n, (ψ (mkChar t w) : ℂ) * charProblemSol v₀ t w) =
      ∫ w : InitSpace d n, (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
        ∫ t : ℝ, charMultiplier t w *
          𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w := by
  have hslice (t : ℝ) :
      (∫ w : InitSpace d n, (ψ (mkChar t w) : ℂ) * charProblemSol v₀ t w) =
        ∫ w : InitSpace d n, charMultiplier t w *
          𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w *
            (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w := by
    rw [← integral_schwartz_mul_charProblemSol]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp [sliceCharCLM_apply, toSchwartzComplexCLM_apply]
  simp_rw [hslice]
  let Ψ : 𝓢(CharSpacetime d n, ℂ) := toSchwartzComplexCLM ψ
  obtain ⟨hcont_F, R, hR0, hsupp_slice, _⟩ :=
    sliceCharCLM_fourierInv_continuous_and_compact_support ψ
  have hmeas_char : AEStronglyMeasurable (fun p : ℝ × InitSpace d n ↦ charMultiplier p.1 p.2)
      (volume.prod volume) := by
    rw [show (fun p : ℝ × InitSpace d n ↦ charMultiplier p.1 p.2) = fun p ↦
        if initS p.2 = 0 then 1 else Complex.exp (Complex.I *
          ((2 * Real.pi * p.1 * (‖initBarY p.2‖ ^ 2 - ‖initBarX p.2‖ ^ 2) / initS p.2 : ℝ) : ℂ))
      from funext fun p ↦ charMultiplier_def p.1 p.2]
    have hm1 : Measurable (fun p : ℝ × InitSpace d n ↦ initS p.2) :=
      continuous_initS.measurable.comp measurable_snd
    have hm2 : Measurable (fun p : ℝ × InitSpace d n ↦
        2 * Real.pi * p.1 * (‖initBarY p.2‖ ^ 2 - ‖initBarX p.2‖ ^ 2)) := by
      refine (measurable_const.mul measurable_fst).mul ?_
      exact ((continuous_initBarY.norm.pow 2).sub
        (continuous_initBarX.norm.pow 2)).measurable.comp measurable_snd
    refine (Measurable.ite ((measurableSet_singleton 0).preimage hm1)
      measurable_const ?_).aestronglyMeasurable
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hm2.div hm1)))
  have hmeas_all : AEStronglyMeasurable
      (Function.uncurry fun t : ℝ ↦ fun w : InitSpace d n ↦
        charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t Ψ) w *
          (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w) (volume.prod volume) := by
    refine (hmeas_char.mul hcont_F.aestronglyMeasurable).mul ?_
    exact (Lp.aestronglyMeasurable (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))).comp_snd
  have hnorm_bound : Integrable (fun p : ℝ × InitSpace d n ↦
      ‖𝓕⁻ (sliceCharCLM d n p.1 Ψ) p.2‖ *
        ‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) p.2‖) (volume.prod volume) := by
    have hpos_int : ∀ t : ℝ, Integrable (fun w : InitSpace d n ↦
        ‖𝓕⁻ (sliceCharCLM d n t Ψ) w‖ *
          ‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w‖) := fun t ↦
      ((𝓕⁻ (sliceCharCLM d n t Ψ)).memLp 2 volume).norm.integrable_mul (Lp.memLp (𝓕 v₀)).norm
    have houter : Integrable (fun t : ℝ ↦ ∫ w : InitSpace d n,
        ‖𝓕⁻ (sliceCharCLM d n t Ψ) w‖ *
          ‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w‖) := by
      have hdom_le (t : ℝ) : ∫ w : InitSpace d n,
          ‖𝓕⁻ (sliceCharCLM d n t Ψ) w‖ *
            ‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w‖ ≤
          ‖(sliceCharCLM d n t Ψ).toLp 2‖ * ‖v₀‖ := by
        let f₁ : Lp ℝ 2 (volume : Measure (InitSpace d n)) :=
          ((𝓕⁻ (sliceCharCLM d n t Ψ)).memLp 2 volume).norm.toLp _
        let f₂ : Lp ℝ 2 (volume : Measure (InitSpace d n)) :=
          ((Lp.memLp (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))).norm).toLp _
        have h1 : ∫ w : InitSpace d n, ‖𝓕⁻ (sliceCharCLM d n t Ψ) w‖ *
            ‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w‖ = ⟪f₁, f₂⟫_ℝ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards
            [((𝓕⁻ (sliceCharCLM d n t Ψ)).memLp 2 volume).norm.coeFn_toLp,
            ((Lp.memLp (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))).norm).coeFn_toLp]
            with w hw1 hw2
          rw [hw1, hw2, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [h1]
        have hcs : ⟪f₁, f₂⟫_ℝ ≤ ‖f₁‖ * ‖f₂‖ := real_inner_le_norm f₁ f₂
        dsimp only [f₁, f₂] at hcs
        rw [norm_fourierInv_slice_toLp Ψ t, norm_fourier_Lp_norm_toLp v₀] at hcs
        exact hcs
      refine (sliceCharCLM_toLp_integrable_norm Ψ hR0 hsupp_slice).mul_const ‖v₀‖ |>.mono' ?_ ?_
      · exact (StronglyMeasurable.integral_prod_right'
          ((hcont_F.norm.stronglyMeasurable).mul
            ((Lp.stronglyMeasurable
              (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))).norm.comp_snd))
          ).aestronglyMeasurable
      · exact Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun w ↦ by positivity)]
          exact hdom_le t
    refine (integrable_prod_iff ?_).mpr ⟨Eventually.of_forall hpos_int, ?_⟩
    · exact (hcont_F.norm.aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable
          (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))).norm.comp_snd)
    · refine houter.congr (Eventually.of_forall fun t ↦ ?_)
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg (by positivity)]
  have hFub : Integrable (Function.uncurry fun t : ℝ ↦ fun w : InitSpace d n ↦
      charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t Ψ) w *
        (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w) (volume.prod volume) := by
    refine hnorm_bound.mono' hmeas_all (Eventually.of_forall fun ⟨t, w⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair, norm_mul, norm_charMultiplier, one_mul, le_rfl]
  rw [integral_integral_swap hFub]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  symm; dsimp only [Ψ]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  ring

private theorem integrable_fourier_mul_integral_char {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))
    (ψ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) :
    Integrable (fun w : InitSpace d n ↦
      (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
        ∫ t : ℝ, charMultiplier t w *
          𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w) := by
  let Ψ := toSchwartzComplexCLM ψ
  obtain ⟨hcont_F, R', hR'0, hsupp_sl, hsupp_F, _⟩ :=
    sliceCharCLM_fourierInv_continuous_and_compact_support ψ
  have h_ae : AEStronglyMeasurable (fun w : InitSpace d n ↦
      (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
        ∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t Ψ) w) volume := by
    refine (Lp.aestronglyMeasurable (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))).mul ?_
    refine (StronglyMeasurable.integral_prod_left'
      (f := fun p : ℝ × InitSpace d n ↦
        charMultiplier p.1 p.2 * 𝓕⁻ (sliceCharCLM d n p.1 Ψ) p.2) ?_).aestronglyMeasurable
    have hm1 : Measurable (fun p : ℝ × InitSpace d n ↦ initS p.2) :=
      continuous_initS.measurable.comp measurable_snd
    have hm2 : Measurable (fun p : ℝ × InitSpace d n ↦
        2 * Real.pi * p.1 * (‖initBarY p.2‖ ^ 2 - ‖initBarX p.2‖ ^ 2)) := by
      refine (measurable_const.mul measurable_fst).mul ?_
      exact ((continuous_initBarY.norm.pow 2).sub
        (continuous_initBarX.norm.pow 2)).measurable.comp measurable_snd
    have hchar : StronglyMeasurable (fun p : ℝ × InitSpace d n ↦ charMultiplier p.1 p.2) := by
      rw [show (fun p : ℝ × InitSpace d n ↦ charMultiplier p.1 p.2) = fun p ↦
          if initS p.2 = 0 then 1 else Complex.exp (Complex.I *
            ((2 * Real.pi * p.1 * (‖initBarY p.2‖ ^ 2 - ‖initBarX p.2‖ ^ 2) / initS p.2 : ℝ) :
              ℂ)) from funext fun p ↦ charMultiplier_def p.1 p.2]
      exact (Measurable.ite ((measurableSet_singleton 0).preimage hm1) measurable_const
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (hm2.div hm1))))).stronglyMeasurable
    exact hchar.mul hcont_F.stronglyMeasurable
  have hdom : Integrable (fun w : InitSpace d n ↦
      ‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w‖ *
        ∫ t in Icc (-R') R', ‖𝓕⁻ (sliceCharCLM d n t Ψ) w‖) := by
    have h_int_w : Integrable (fun w : InitSpace d n ↦
        ∫ t in Icc (-R') R',
          ‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w‖ *
            ‖𝓕⁻ (sliceCharCLM d n t Ψ) w‖) := by
      have hpos_int : ∀ t : ℝ, Integrable (fun w : InitSpace d n ↦
          ‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w‖ *
            ‖𝓕⁻ (sliceCharCLM d n t Ψ) w‖) := fun t ↦
        (Lp.memLp (𝓕 v₀)).norm.integrable_mul ((𝓕⁻ (sliceCharCLM d n t Ψ)).memLp 2 volume).norm
      have houter : Integrable (fun t : ℝ ↦ ∫ w : InitSpace d n,
          ‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w‖ *
            ‖𝓕⁻ (sliceCharCLM d n t Ψ) w‖) (volume.restrict (Icc (-R') R')) := by
        have hdom_le (t : ℝ) : ∫ w : InitSpace d n,
            ‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w‖ *
              ‖𝓕⁻ (sliceCharCLM d n t Ψ) w‖ ≤
            ‖v₀‖ * ‖(sliceCharCLM d n t Ψ).toLp 2‖ := by
          let f₁ : Lp ℝ 2 (volume : Measure (InitSpace d n)) :=
            ((Lp.memLp (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))).norm).toLp _
          let f₂ : Lp ℝ 2 (volume : Measure (InitSpace d n)) :=
            ((𝓕⁻ (sliceCharCLM d n t Ψ)).memLp 2 volume).norm.toLp _
          have h1 : ∫ w : InitSpace d n,
              ‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w‖ *
                ‖𝓕⁻ (sliceCharCLM d n t Ψ) w‖ = ⟪f₁, f₂⟫_ℝ := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards
              [((Lp.memLp (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))).norm).coeFn_toLp,
              ((𝓕⁻ (sliceCharCLM d n t Ψ)).memLp 2 volume).norm.coeFn_toLp] with w hw1 hw2
            rw [hw1, hw2, RCLike.inner_apply, conj_trivial, mul_comm]
          rw [h1]
          have hcs : ⟪f₁, f₂⟫_ℝ ≤ ‖f₁‖ * ‖f₂‖ := real_inner_le_norm f₁ f₂
          dsimp only [f₁, f₂] at hcs
          rw [norm_fourier_Lp_norm_toLp v₀, norm_fourierInv_slice_toLp Ψ t] at hcs
          exact hcs
        refine ((sliceCharCLM_toLp_integrable_norm Ψ hR'0 hsupp_sl).const_mul ‖v₀‖).restrict.mono'
          ?_ ?_
        · exact (StronglyMeasurable.integral_prod_right'
            (((Lp.stronglyMeasurable
              (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))).norm.comp_snd).mul
              (hcont_F.norm.stronglyMeasurable))).aestronglyMeasurable
        · exact Eventually.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun w ↦ by positivity)]
            exact hdom_le t
      have hprod : Integrable (Function.uncurry fun t : ℝ ↦ fun w : InitSpace d n ↦
          ‖(𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w‖ *
            ‖𝓕⁻ (sliceCharCLM d n t Ψ) w‖)
          ((volume.restrict (Icc (-R') R')).prod volume) := by
        refine (integrable_prod_iff ?_).mpr ⟨Eventually.of_forall hpos_int, ?_⟩
        · exact ((Lp.aestronglyMeasurable
            (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))).norm.comp_snd).mul
            (hcont_F.norm.aestronglyMeasurable)
        · refine houter.congr (Eventually.of_forall fun t ↦ ?_)
          refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg (by positivity)]
      exact hprod.integral_prod_right
    refine h_int_w.congr (Eventually.of_forall fun w ↦ ?_)
    simp_rw [integral_const_mul]
  refine hdom.mono' h_ae (Eventually.of_forall fun w ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-R') R') fun t ht ↦ by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    have habs : R' < |t| := by
      rcases ht with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact hgt
    rw [hsupp_F t habs w, mul_zero]]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ by positivity) ?_ (Eventually.of_forall fun t ↦ ?_))
  · have htw : Continuous (fun t : ℝ ↦ (t, w)) := continuous_id.prodMk continuous_const
    dsimp only [Ψ]
    exact (hcont_F.norm.comp htw).continuousOn.integrableOn_Icc
  · dsimp only [Ψ]; rw [norm_mul, norm_charMultiplier, one_mul]

private theorem integrable_t_charMultiplier_mul_fourierInv_slice {d n : ℕ}
    (ψ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) (w : InitSpace d n) :
    Integrable (fun t : ℝ ↦ charMultiplier t w *
      𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w) := by
  obtain ⟨_, R', _, _, hsupp_F, hcont_t⟩ :=
    sliceCharCLM_fourierInv_continuous_and_compact_support ψ
  have hcont_g : Continuous (fun t : ℝ ↦
      𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w) := hcont_t w
  have hcont : Continuous (fun t : ℝ ↦ charMultiplier t w *
      𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w) := by
    by_cases hw : initS w = 0
    · rw [show (fun t : ℝ ↦ charMultiplier t w *
          𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w) =
          fun t ↦ 𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w from
        funext fun t ↦ by simp [charMultiplier_def, hw]]
      exact hcont_g
    · have hcc : Continuous (fun t : ℝ ↦ charMultiplier t w) := by
        have heq : (fun t : ℝ ↦ charMultiplier t w) =
            fun t ↦ Complex.exp (Complex.I *
              ((2 * Real.pi * t * (‖initBarY w‖ ^ 2 - ‖initBarX w‖ ^ 2) / initS w : ℝ) : ℂ)) :=
          by ext t; simp [charMultiplier_def, hw]
        have hlin : Continuous (fun t : ℝ ↦
            2 * Real.pi * t * (‖initBarY w‖ ^ 2 - ‖initBarX w‖ ^ 2) / initS w) := by fun_prop
        rw [heq]
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp hlin))
      exact hcc.mul hcont_g
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 R') fun t ht ↦ ?_)
  rw [mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at ht
  rw [hsupp_F t ht w, mul_zero]

private theorem hasDerivAt_fourierInv_sliceCharCLM {d n : ℕ}
    (φ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) (t : ℝ) (w : InitSpace d n) :
    HasDerivAt (fun r : ℝ ↦ 𝓕⁻ (sliceCharCLM d n r (toSchwartzComplexCLM φ)) w)
      (𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} (toSchwartzComplexCLM φ))) w) t := by
  let Φ : 𝓢(CharSpacetime d n, ℂ) := toSchwartzComplexCLM φ
  have hΨ_cs : HasCompactSupport (Φ : CharSpacetime d n → ℂ) := by
    have hcomp_eq : (Φ : CharSpacetime d n → ℂ) = Complex.ofReal ∘ φ :=
      funext (toSchwartzComplexCLM_apply φ)
    rw [hcomp_eq]
    exact φ.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨R₀, hR₀⟩ := hΨ_cs.isCompact.isBounded.subset_closedBall (0 : CharSpacetime d n)
  let R : ℝ := max 1 R₀
  have hK_init : IsCompact (closedBall (0 : InitSpace d n) R) := isCompact_closedBall 0 R
  let s : Set (InitSpace d n) := closedBall 0 R
  let F : ℝ → InitSpace d n → ℂ := fun r x ↦ (𝐞 (⟪x, w⟫_ℝ) : ℂ) * Φ (mkChar r x)
  let F' : ℝ → InitSpace d n → ℝ →L[ℝ] ℂ := fun r x ↦
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      ((𝐞 (⟪x, w⟫_ℝ) : ℂ) * (∂_{basisCharT d n} Φ) (mkChar r x))
  have hmk_cd : ContDiff ℝ ∞ (fun p : ℝ × InitSpace d n ↦ mkChar p.1 p.2) := by
    have hlin : (fun p : ℝ × InitSpace d n ↦ mkChar p.1 p.2) =
        fun p ↦ (mkCharLIE d n) (WithLp.toLp 2 p) := funext fun p ↦ by simp
    rw [hlin]
    exact ((mkCharLIE d n).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (InitSpace d n)).symm.toContinuousLinearMap).contDiff
  have hF_cd : ContDiffOn ℝ 1 F.uncurry (univ ×ˢ closedBall (0 : InitSpace d n) R) := by
    have hun : F.uncurry = fun p : ℝ × InitSpace d n ↦
        (𝐞 (⟪p.2, w⟫_ℝ) : ℂ) * Φ (mkChar p.1 p.2) := rfl
    rw [hun]
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × InitSpace d n ↦ (𝐞 (⟪p.2, w⟫_ℝ) : ℂ)) := by
      have heq : (fun p : ℝ × InitSpace d n ↦ (𝐞 (⟪p.2, w⟫_ℝ) : ℂ)) =
          fun p ↦ Complex.exp ((2 * Real.pi * Complex.I) * ((⟪p.2, w⟫_ℝ : ℝ) : ℂ)) := by
        ext p
        rw [Real.fourierChar_apply]
        push_cast; ring_nf
      rw [heq]
      have hinL : ContDiff ℝ ∞ (fun p : ℝ × InitSpace d n ↦ ⟪p.2, w⟫_ℝ) := by
        rw [show (fun p : ℝ × InitSpace d n ↦ ⟪p.2, w⟫_ℝ) =
            ((innerSL ℝ w).comp (ContinuousLinearMap.snd ℝ ℝ (InitSpace d n))) from
          funext fun p ↦ real_inner_comm _ _]
        exact ContinuousLinearMap.contDiff _
      exact Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hinL))
    exact ((h1.mul (Φ.smooth'.comp hmk_cd)).of_le (by simp)).contDiffOn
  have hderiv_F : ∀ r ∈ (univ : Set ℝ), ∀ x ∈ closedBall (0 : InitSpace d n) R,
      HasFDerivAt (fun r' ↦ F r' x) (F' r x) r := by
    intro r _ x _
    have hmk_aff : (fun r' : ℝ ↦ mkChar r' x) = fun r' ↦ mkChar 0 x + r' • basisCharT d n :=
      funext fun r' ↦ mkChar_aff_basisCharT r' x
    have hmk_r : HasFDerivAt (fun r' : ℝ ↦ mkChar r' x)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCharT d n)) r := by
      rw [hmk_aff]
      have h0 := (hasFDerivAt_const (𝕜 := ℝ) (mkChar 0 x) r).add
        ((hasFDerivAt_id (𝕜 := ℝ) r).smul_const (basisCharT d n))
      refine h0.congr_fderiv ?_
      ext a; simp
    have hΦ_at : HasFDerivAt (Φ : CharSpacetime d n → ℂ)
        (fderiv ℝ (Φ : CharSpacetime d n → ℂ) (mkChar r x)) (mkChar r x) :=
      (Φ.differentiableAt).hasFDerivAt
    have hcomp := (hΦ_at.comp r hmk_r).const_mul (𝐞 (⟪x, w⟫_ℝ) : ℂ)
    refine hcomp.congr_fderiv ?_
    ext1
    change (𝐞 (⟪x, w⟫_ℝ) : ℂ) *
        (fderiv ℝ (Φ : CharSpacetime d n → ℂ) (mkChar r x)) ((1 : ℝ) • basisCharT d n) =
      (1 : ℝ) • ((𝐞 (⟪x, w⟫_ℝ) : ℂ) * (∂_{basisCharT d n} Φ) (mkChar r x))
    rw [one_smul, one_smul, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hmain : HasFDerivAt (fun r ↦ ∫ x in s, F r x)
      (∫ x in s, fderiv ℝ (fun r ↦ F r x) t) t :=
    hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := t) univ_mem
      hK_init (isCompact_closedBall (0 : InitSpace d n) R).measure_ne_top Subset.rfl hF_cd
  have heq_int : (fun r : ℝ ↦ ∫ x in s, F r x) = fun r ↦ 𝓕⁻ (sliceCharCLM d n r Φ) w := by
    ext r
    change ∫ x in closedBall 0 R, (𝐞 (⟪x, w⟫_ℝ) : ℂ) * Φ (mkChar r x) =
      𝓕⁻ (sliceCharCLM d n r Φ) w
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : InitSpace d n) R)]
    · refine setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ ?_
      simp [Circle.smul_def, sliceCharCLM_apply]
    · intro x hx
      have hxR : R < ‖x‖ := by simpa [mem_closedBall_zero_iff, not_le] using hx
      have hnotin : mkChar r x ∉ tsupport (Φ : CharSpacetime d n → ℂ) := by
        intro hmem
        have hnorm : ‖mkChar r x‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hmem)
        have hxnorm : ‖x‖ ≤ ‖mkChar r x‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_charSpacetime_eq,
            charSlice_mkChar]
          linarith [sq_nonneg (charT (mkChar r x))]
        linarith [le_max_right (1 : ℝ) R₀]
      have h0 : Φ (mkChar r x) = 0 := image_eq_zero_of_notMem_tsupport hnotin
      simp [sliceCharCLM_apply, h0]
  have heq_val : (∫ x in s, fderiv ℝ (fun r ↦ F r x) t) 1 =
      𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w := by
    have hint_s : IntegrableOn (fun x ↦ fderiv ℝ (fun r ↦ F r x) t) s volume := by
      have hF'_cont : Continuous (fun x : InitSpace d n ↦ F' t x) := by
        have h1 : Continuous (fun x : InitSpace d n ↦ (𝐞 (⟪x, w⟫_ℝ) : ℂ)) := by
          have heq : (fun x : InitSpace d n ↦ (𝐞 (⟪x, w⟫_ℝ) : ℂ)) =
              fun x ↦ Complex.exp ((2 * Real.pi * Complex.I) * ((⟪x, w⟫_ℝ : ℝ) : ℂ)) := by
            ext x; rw [Real.fourierChar_apply]; push_cast; ring_nf
          rw [heq]; fun_prop
        have h2 : Continuous (fun x : InitSpace d n ↦ (∂_{basisCharT d n} Φ) (mkChar t x)) :=
          (∂_{basisCharT d n} Φ).continuous.comp
            (hmk_cd.continuous.comp (continuous_const.prodMk continuous_id))
        have hF'_eq : (fun x : InitSpace d n ↦ F' t x) =
            fun x ↦ ((𝐞 (⟪x, w⟫_ℝ) : ℂ) * (∂_{basisCharT d n} Φ) (mkChar t x)) •
              (1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℂ) := by
          refine funext fun x ↦ ContinuousLinearMap.ext fun r ↦ ?_
          simp [F', Complex.real_smul, mul_comm]
        rw [hF'_eq]
        exact (h1.mul h2).smul continuous_const
      refine (hF'_cont.continuousOn.congr fun x hx ↦ ?_).integrableOn_compact hK_init
      exact (hderiv_F t (mem_univ t) x hx).fderiv
    rw [ContinuousLinearMap.integral_apply hint_s 1]
    have hfd_eq : ∀ x ∈ closedBall (0 : InitSpace d n) R,
        fderiv ℝ (fun r ↦ F r x) t 1 = F' t x 1 := fun x hx ↦
      congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) (hderiv_F t (mem_univ t) x hx).fderiv
    rw [setIntegral_congr_fun measurableSet_closedBall hfd_eq,
      SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : InitSpace d n) R)]
    · refine setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ ?_
      simp [F', Circle.smul_def, sliceCharCLM_apply]
    · intro x hx
      have hxR : R < ‖x‖ := by simpa [mem_closedBall_zero_iff, not_le] using hx
      have hnotin :
          mkChar t x ∉ tsupport ⇑(∂_{basisCharT d n} Φ : 𝓢(CharSpacetime d n, ℂ)) := by
        intro hmem
        have hmem' := SchwartzMap.tsupport_lineDerivOp_subset (basisCharT d n) Φ hmem
        have hnorm : ‖mkChar t x‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hmem')
        have hxnorm : ‖x‖ ≤ ‖mkChar t x‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_charSpacetime_eq,
            charSlice_mkChar]
          linarith [sq_nonneg (charT (mkChar t x))]
        linarith [le_max_right (1 : ℝ) R₀]
      have h0 : (∂_{basisCharT d n} Φ) (mkChar t x) = 0 :=
        image_eq_zero_of_notMem_tsupport hnotin
      simp [sliceCharCLM_apply, h0]
  have hd := hmain.hasDerivAt
  rw [heq_int, heq_val] at hd
  exact hd

/-! ### Distributional ultrahyperbolic equation verification -/

private theorem integral_charMultiplier_op_eq_zero {d n : ℕ}
    (φ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) {w : InitSpace d n} (hw : initS w ≠ 0) :
    ∫ t : ℝ, charMultiplier t w *
      (𝓕⁻ (sliceCharCLM d n t
          (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w +
        (∑ i : Fin d, 𝓕⁻ (sliceCharCLM d n t
          (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w) -
        (∑ j : Fin n, 𝓕⁻ (sliceCharCLM d n t
          (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w)) = 0 := by
  let Φ : 𝓢(CharSpacetime d n, ℂ) := toSchwartzComplexCLM φ
  let g : ℝ → ℂ := fun t ↦ 𝓕⁻ (sliceCharCLM d n t Φ) w
  have hS_eq (ψ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) (t : ℝ) :
      𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM (∂_{basisCharS d n} ψ))) w =
        -(2 * Real.pi * Complex.I * (initS w : ℂ)) *
          𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w := by
    have htg : (fun x : InitSpace d n ↦ ⟪x, mkInit 1 (0 : BarX d) (0 : BarY n)⟫_ℝ)
        |>.HasTemperateGrowth := by fun_prop
    rw [← toSchwartzComplexCLM_lineDerivOp, basisCharS_eq_mkChar, ← lineDerivOp_sliceCharCLM,
      SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htg]
    have hin : ⟪w, mkInit 1 (0 : BarX d) (0 : BarY n)⟫_ℝ = initS w := by
      rw [inner_initSpace_eq]; simp
    rw [Complex.real_smul, hin]
    ring
  have hX_eq (i : Fin d) (ψ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) (t : ℝ) :
      𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM (∂_{basisCharBarX n i} ψ))) w =
        -(2 * Real.pi * Complex.I * (initBarX w i : ℂ)) *
          𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w := by
    have htg : (fun x : InitSpace d n ↦ ⟪x, mkInit 0 (EuclideanSpace.single i 1) (0 : BarY n)⟫_ℝ)
        |>.HasTemperateGrowth := by fun_prop
    rw [← toSchwartzComplexCLM_lineDerivOp, basisCharBarX_eq_mkChar i, ← lineDerivOp_sliceCharCLM,
      SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htg]
    have hin : ⟪w, mkInit 0 (EuclideanSpace.single i 1) (0 : BarY n)⟫_ℝ = initBarX w i := by
      rw [inner_initSpace_eq]; simp [EuclideanSpace.inner_single_right]
    rw [Complex.real_smul, hin]
    ring
  have hY_eq (j : Fin n) (ψ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) (t : ℝ) :
      𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM (∂_{basisCharBarY d j} ψ))) w =
        -(2 * Real.pi * Complex.I * (initBarY w j : ℂ)) *
          𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM ψ)) w := by
    have htg : (fun x : InitSpace d n ↦ ⟪x, mkInit 0 (0 : BarX d) (EuclideanSpace.single j 1)⟫_ℝ)
        |>.HasTemperateGrowth := by fun_prop
    rw [← toSchwartzComplexCLM_lineDerivOp, basisCharBarY_eq_mkChar j, ← lineDerivOp_sliceCharCLM,
      SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htg]
    have hin : ⟪w, mkInit 0 (0 : BarX d) (EuclideanSpace.single j 1)⟫_ℝ = initBarY w j := by
      rw [inner_initSpace_eq]; simp [EuclideanSpace.inner_single_right]
    rw [Complex.real_smul, hin]
    ring
  have hX2_eq (i : Fin d) (t : ℝ) :
      𝓕⁻ (sliceCharCLM d n t
        (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w =
        -((2 * Real.pi * (initBarX w i : ℝ)) ^ 2 : ℝ) * g t := by
    rw [hX_eq i _ t, hX_eq i _ t]
    dsimp only [g, Φ]
    push_cast
    calc -(2 * (Real.pi : ℂ) * Complex.I * (initBarX w i : ℂ)) *
            (-(2 * (Real.pi : ℂ) * Complex.I * (initBarX w i : ℂ)) *
              𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM φ)) w)
        = (2 * (Real.pi : ℂ) * (initBarX w i : ℂ)) ^ 2 * Complex.I ^ 2 *
            𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM φ)) w := by ring
      _ = -((2 * (Real.pi : ℂ) * (initBarX w i : ℂ)) ^ 2) *
            𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM φ)) w := by
            rw [Complex.I_sq]; ring
  have hY2_eq (j : Fin n) (t : ℝ) :
      𝓕⁻ (sliceCharCLM d n t
        (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w =
        -((2 * Real.pi * (initBarY w j : ℝ)) ^ 2 : ℝ) * g t := by
    rw [hY_eq j _ t, hY_eq j _ t]
    dsimp only [g, Φ]
    push_cast
    calc -(2 * (Real.pi : ℂ) * Complex.I * (initBarY w j : ℂ)) *
            (-(2 * (Real.pi : ℂ) * Complex.I * (initBarY w j : ℂ)) *
              𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM φ)) w)
        = (2 * (Real.pi : ℂ) * (initBarY w j : ℂ)) ^ 2 * Complex.I ^ 2 *
            𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM φ)) w := by ring
      _ = -((2 * (Real.pi : ℂ) * (initBarY w j : ℂ)) ^ 2) *
            𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM φ)) w := by
            rw [Complex.I_sq]; ring
  have hST_eq (t : ℝ) :
      𝓕⁻ (sliceCharCLM d n t
        (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w =
        -(2 * Real.pi * Complex.I * (initS w : ℂ)) *
          𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w := by
    rw [hS_eq, toSchwartzComplexCLM_lineDerivOp]
  let α : ℝ := 2 * Real.pi * (‖initBarY w‖ ^ 2 - ‖initBarX w‖ ^ 2) / initS w
  have hchar_eq : (fun r : ℝ ↦ charMultiplier r w) =
      fun r : ℝ ↦ Complex.exp (Complex.I * ((α : ℂ) * (r : ℂ))) := by
    ext r
    simp only [charMultiplier_def, hw, ↓reduceIte]
    congr 1; dsimp [α]; push_cast; ring
  have hchar_deriv (t : ℝ) :
      HasDerivAt (fun r : ℝ ↦ charMultiplier r w)
        ((Complex.I * (α : ℂ)) * charMultiplier t w) t := by
    rw [hchar_eq]
    have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * ((α : ℂ) * (r : ℂ)))
        (Complex.I * (α : ℂ)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (α : ℂ)).const_mul Complex.I
    refine hlin.cexp.congr_deriv ?_
    rw [congrFun hchar_eq t]; ring
  have h_alg :
      (∑ i : Fin d, -(((2 * Real.pi * initBarX w i) ^ 2 : ℝ) : ℂ)) -
        (∑ j : Fin n, -(((2 * Real.pi * initBarY w j) ^ 2 : ℝ) : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (initS w : ℂ)) * (Complex.I * (α : ℂ)) := by
    have hnormX : ∑ i : Fin d, (initBarX w i) ^ 2 = ‖initBarX w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hnormY : ∑ j : Fin n, (initBarY w j) ^ 2 = ‖initBarY w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hs : (initS w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    have hsumX : (∑ i : Fin d, -(((2 * Real.pi * initBarX w i) ^ 2 : ℝ) : ℂ)) =
        -(4 * (Real.pi : ℂ) ^ 2 * (‖initBarX w‖ ^ 2 : ℂ)) := by
      have h1 : ∀ i : Fin d, -(((2 * Real.pi * initBarX w i) ^ 2 : ℝ) : ℂ) =
          -(4 * (Real.pi : ℂ) ^ 2) * ((initBarX w i : ℂ) ^ 2) := fun i ↦ by push_cast; ring
      simp_rw [h1, ← Finset.mul_sum]
      have hnormX_c : (∑ i : Fin d, (initBarX w i : ℂ) ^ 2) = (‖initBarX w‖ ^ 2 : ℂ) := by
        exact_mod_cast hnormX
      rw [hnormX_c]; ring
    have hsumY : (∑ j : Fin n, -(((2 * Real.pi * initBarY w j) ^ 2 : ℝ) : ℂ)) =
        -(4 * (Real.pi : ℂ) ^ 2 * (‖initBarY w‖ ^ 2 : ℂ)) := by
      have h1 : ∀ j : Fin n, -(((2 * Real.pi * initBarY w j) ^ 2 : ℝ) : ℂ) =
          -(4 * (Real.pi : ℂ) ^ 2) * ((initBarY w j : ℂ) ^ 2) := fun j ↦ by push_cast; ring
      simp_rw [h1, ← Finset.mul_sum]
      have hnormY_c : (∑ j : Fin n, (initBarY w j : ℂ) ^ 2) = (‖initBarY w‖ ^ 2 : ℂ) := by
        exact_mod_cast hnormY
      rw [hnormY_c]; ring
    rw [hsumX, hsumY]
    dsimp [α]
    push_cast
    field_simp [hs]
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
    ring
  have hintegrand_eq (t : ℝ) :
      charMultiplier t w *
        (𝓕⁻ (sliceCharCLM d n t
          (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w +
          (∑ i : Fin d, 𝓕⁻ (sliceCharCLM d n t
            (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w) -
          (∑ j : Fin n, 𝓕⁻ (sliceCharCLM d n t
            (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w)) =
      -(2 * Real.pi * Complex.I * (initS w : ℂ)) *
        (charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w +
          ((Complex.I * (α : ℂ)) * charMultiplier t w) * g t) := by
    simp_rw [hST_eq, hX2_eq, hY2_eq, ← Finset.sum_mul]
    calc charMultiplier t w *
            (-(2 * (Real.pi : ℂ) * Complex.I * (initS w : ℂ)) *
                𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w +
              (∑ i : Fin d, -(((2 * Real.pi * initBarX w i) ^ 2 : ℝ) : ℂ)) * g t -
              (∑ j : Fin n, -(((2 * Real.pi * initBarY w j) ^ 2 : ℝ) : ℂ)) * g t)
        = charMultiplier t w *
            (-(2 * (Real.pi : ℂ) * Complex.I * (initS w : ℂ)) *
                𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w +
              ((∑ i : Fin d, -(((2 * Real.pi * initBarX w i) ^ 2 : ℝ) : ℂ)) -
                (∑ j : Fin n, -(((2 * Real.pi * initBarY w j) ^ 2 : ℝ) : ℂ))) * g t) := by
            ring
      _ = charMultiplier t w *
            (-(2 * (Real.pi : ℂ) * Complex.I * (initS w : ℂ)) *
                𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w +
              (-(2 * (Real.pi : ℂ) * Complex.I * (initS w : ℂ)) *
                (Complex.I * (α : ℂ))) * g t) := by
            rw [h_alg]
      _ = _ := by ring
  simp_rw [hintegrand_eq, integral_const_mul]
  have hprod_deriv : ∀ t : ℝ,
      HasDerivAt (fun r : ℝ ↦ charMultiplier r w * g r)
        ((Complex.I * (α : ℂ)) * charMultiplier t w * g t +
          charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w) t :=
    fun t ↦ (hchar_deriv t).mul (hasDerivAt_fourierInv_sliceCharCLM φ t w)
  obtain ⟨_, R₁, _, _, hsupp_F, _⟩ :=
    sliceCharCLM_fourierInv_continuous_and_compact_support φ
  obtain ⟨_, R₂, _, _, hsupp_Ft, _⟩ :=
    sliceCharCLM_fourierInv_continuous_and_compact_support (∂_{basisCharT d n} φ)
  let M : ℝ := max R₁ R₂ + 1
  have hM_nonneg : 0 ≤ M := by positivity
  have hvanish : ∀ t : ℝ, M ≤ |t| → charMultiplier t w * g t = 0 := fun t ht ↦ by
    have hgt1 : R₁ < |t| := by linarith [le_max_left R₁ R₂]
    rw [show g t = 0 from hsupp_F t hgt1 w, mul_zero]
  have hint_der : IntervalIntegrable
      (fun t : ℝ ↦ (Complex.I * (α : ℂ)) * charMultiplier t w * g t +
        charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w)
      volume (-M) M := by
    refine Continuous.intervalIntegrable ?_ (-M) M
    have hcg : Continuous g := continuous_t_fourierInv_sliceCharCLM φ w
    have hcgt : Continuous (fun t : ℝ ↦ 𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w) := by
      have heq : (fun t : ℝ ↦ 𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w) =
          fun t ↦ 𝓕⁻ (sliceCharCLM d n t (toSchwartzComplexCLM (∂_{basisCharT d n} φ))) w := by
        ext t; rw [toSchwartzComplexCLM_lineDerivOp]
      rw [heq]
      exact continuous_t_fourierInv_sliceCharCLM (∂_{basisCharT d n} φ) w
    have hcc : Continuous (fun t : ℝ ↦ charMultiplier t w) := by
      rw [hchar_eq]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
    exact ((continuous_const.mul hcc).mul hcg).add (hcc.mul hcgt)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprod_deriv t) hint_der
  have hvalM : charMultiplier M w * g M = 0 := hvanish M (by rw [abs_of_nonneg hM_nonneg])
  have hvalNegM : charMultiplier (-M) w * g (-M) = 0 :=
    hvanish (-M) (by rw [abs_neg, abs_of_nonneg hM_nonneg])
  have hIcc_zero : ∫ t in -M..M,
      (charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w +
        ((Complex.I * (α : ℂ)) * charMultiplier t w) * g t) = 0 := by
    have heq_fn : (fun t : ℝ ↦ charMultiplier t w *
          𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w +
          ((Complex.I * (α : ℂ)) * charMultiplier t w) * g t) =
        fun t ↦ (Complex.I * (α : ℂ)) * charMultiplier t w * g t +
          charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w := by
      ext t; ring
    rw [heq_fn, hftc, hvalM, hvalNegM, sub_zero]
  have hcompl_zero : ∀ t : ℝ, t ∉ Ioc (-M) M →
      charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w +
        ((Complex.I * (α : ℂ)) * charMultiplier t w) * g t = 0 := by
    intro t ht
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
    have habs : max R₁ R₂ < |t| := by
      rcases ht with hle | hlt
      · rw [abs_of_nonpos (by linarith [le_max_left R₁ R₂])]; linarith
      · rw [abs_of_pos (by linarith [le_max_left R₁ R₂])]; linarith
    have hg0 : g t = 0 := hsupp_F t ((le_max_left R₁ R₂).trans_lt habs) w
    have hgt0 : 𝓕⁻ (sliceCharCLM d n t (∂_{basisCharT d n} Φ)) w = 0 := by
      rw [toSchwartzComplexCLM_lineDerivOp]
      exact hsupp_Ft t ((le_max_right R₁ R₂).trans_lt habs) w
    rw [hg0, hgt0, mul_zero, mul_zero, add_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero,
    ← intervalIntegral.integral_of_le (by linarith : -M ≤ M), hIcc_zero, mul_zero]

private theorem ultrahyperbolicCharOp_curveCharDist_charProblemSol_eq_zero {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) :
    ultrahyperbolicCharOp
      (curveCharDist (charProblemSol v₀) (continuous_charProblemSol v₀)) = 0 := by
  ext φ
  rw [ultrahyperbolicCharOp_def, zero_apply]
  change (∂_{basisCharT d n} (∂_{basisCharS d n}
      (curveCharDist (charProblemSol v₀) (continuous_charProblemSol v₀))) +
    ∑ i : Fin d, ∂_{basisCharBarX n i} (∂_{basisCharBarX n i}
      (curveCharDist (charProblemSol v₀) (continuous_charProblemSol v₀))) -
    ∑ j : Fin n, ∂_{basisCharBarY d j} (∂_{basisCharBarY d j}
      (curveCharDist (charProblemSol v₀) (continuous_charProblemSol v₀)))) φ = 0
  simp only [sub_apply, add_apply, sum_apply, Distribution.lineDerivOp_apply_apply,
    map_neg, neg_neg, curveCharDist_apply, curveCharPairing_def]
  rw [charProblemSol_pairing_fubini]
  simp_rw [charProblemSol_pairing_fubini]
  have hint_fn (ψ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) :=
    integrable_fourier_mul_integral_char v₀ ψ
  have hint_t_prod (ψ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) (w : InitSpace d n) :=
    integrable_t_charMultiplier_mul_fourierInv_slice ψ w
  have hsum_eq :
      (∫ w : InitSpace d n, (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
          ∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
            (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w) +
        (∑ i : Fin d, ∫ w : InitSpace d n, (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
          ∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
            (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w) -
        (∑ j : Fin n, ∫ w : InitSpace d n, (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
          ∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
            (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w) =
      ∫ w : InitSpace d n, (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
        ∫ t : ℝ, charMultiplier t w *
          (𝓕⁻ (sliceCharCLM d n t
            (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w +
            (∑ i : Fin d, 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w) -
            (∑ j : Fin n, 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w)) := by
    have hin_t (w : InitSpace d n) :
        ∫ t : ℝ, charMultiplier t w *
          (𝓕⁻ (sliceCharCLM d n t
            (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w +
            (∑ i : Fin d, 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w) -
            (∑ j : Fin n, 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w)) =
        (∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
            (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w) +
          (∑ i : Fin d, ∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
            (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w) -
          (∑ j : Fin n, ∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
            (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w) := by
      have hintX : Integrable (fun t : ℝ ↦ ∑ i : Fin d, charMultiplier t w *
            𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w)
          volume :=
        integrable_finsetSum _ fun i _ ↦ hint_t_prod _ w
      have hintY : Integrable (fun t : ℝ ↦ ∑ j : Fin n, charMultiplier t w *
            𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w)
          volume :=
        integrable_finsetSum _ fun j _ ↦ hint_t_prod _ w
      have hintSX : Integrable (fun t : ℝ ↦ (charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w) +
            ∑ i : Fin d, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w)
          volume :=
        (hint_t_prod _ w).add hintX
      have heq : (fun t : ℝ ↦ charMultiplier t w *
            (𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w +
              (∑ i : Fin d, 𝓕⁻ (sliceCharCLM d n t
                (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w) -
              (∑ j : Fin n, 𝓕⁻ (sliceCharCLM d n t
                (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w))) =
          fun t ↦ (charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w +
            ∑ i : Fin d, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w) -
            ∑ j : Fin n, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w := by
        ext t; simp only [mul_sub, mul_add, Finset.mul_sum]
      rw [heq, integral_sub hintSX hintY, integral_add (hint_t_prod _ w) hintX,
        integral_finsetSum _ fun i _ ↦ hint_t_prod _ w,
        integral_finsetSum _ fun j _ ↦ hint_t_prod _ w]
    have hintX_w : Integrable (fun w : InitSpace d n ↦ ∑ i : Fin d,
          (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
            ∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w)
        volume :=
      integrable_finsetSum _ fun i _ ↦ hint_fn _
    have hintY_w : Integrable (fun w : InitSpace d n ↦ ∑ j : Fin n,
          (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
            ∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w)
        volume :=
      integrable_finsetSum _ fun j _ ↦ hint_fn _
    have hintSX_w : Integrable (fun w : InitSpace d n ↦
          ((𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
            ∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w) +
          ∑ i : Fin d, (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
            ∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w)
        volume :=
      (hint_fn _).add hintX_w
    symm
    have heq_w : (fun w : InitSpace d n ↦ (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
          ∫ t : ℝ, charMultiplier t w *
            (𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w +
              (∑ i : Fin d, 𝓕⁻ (sliceCharCLM d n t
                (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w) -
              (∑ j : Fin n, 𝓕⁻ (sliceCharCLM d n t
                (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w))) =
        fun w ↦ ((𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
            (∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharS d n} (∂_{basisCharT d n} φ)))) w)) +
          (∑ i : Fin d, (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
            (∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarX n i} (∂_{basisCharBarX n i} φ)))) w)) -
          (∑ j : Fin n, (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w *
            (∫ t : ℝ, charMultiplier t w * 𝓕⁻ (sliceCharCLM d n t
              (toSchwartzComplexCLM (∂_{basisCharBarY d j} (∂_{basisCharBarY d j} φ)))) w)) := by
      ext w; rw [hin_t w]; simp only [mul_sub, mul_add, Finset.mul_sum]
    rw [heq_w, integral_sub hintSX_w hintY_w, integral_add (hint_fn _) hintX_w,
      integral_finsetSum _ fun i _ ↦ hint_fn _,
      integral_finsetSum _ fun j _ ↦ hint_fn _]
  rw [hsum_eq]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_initS_ne_zero d n] with w hw
  rw [integral_charMultiplier_op_eq_zero φ hw, mul_zero, Pi.zero_apply]

/-- `charProblemSol v₀` solves the distributional characteristic problem (1.1)–(1.2) for any
$v_0 \in L^2(\mathbb{R}^{N+1})$. -/
theorem isCharProblemSolution_charProblemSol {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) :
    IsCharProblemSolution v₀ (charProblemSol v₀) where
  continuous_sol := continuous_charProblemSol v₀
  init_eq := charProblemSol_zero v₀
  exists_dist_pde :=
    ⟨curveCharDist (charProblemSol v₀) (continuous_charProblemSol v₀),
      fun _ ↦ curveCharDist_apply _ _ _,
      ultrahyperbolicCharOp_curveCharDist_charProblemSol_eq_zero v₀⟩

end Papers.arxiv_2605_05839

end
