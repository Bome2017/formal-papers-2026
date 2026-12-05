module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "Quantum vortex in a fluid
   flow: negative effective mass and a novel mechanism for turbulence formation",
   arXiv:2606.15803 (v1), https://arxiv.org/abs/2606.15803. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15803.Defs
public import Papers.arxiv_2606_15803.Quantization
public import Papers.arxiv_2606_15803.StationaryPoints
public import PaperLib.Analysis.InnerProductSpace.PiTensorProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Vortex Pair Effective Mass Limit, Quantum Reynolds Criterion, and Fock Space

Formalization of Sections 4 and 5 (`Talalov_14_June_26.tex`, lines 571–730) of
`arXiv:2606.15803v1`: Taylor pair effective-mass limits (`\label{est_1}`), Schwartz Heisenberg
uncertainty and momentum bounds (`\label{ps_est}`, `\label{v_est}`), corrected quantum Reynolds
criterion and Erratum 3 disproof (`\label{criterion}`), and multi-vortex tensor/Fock space
(`\label{Fock_sp}`), mass tensor, and critical Reynolds infimum.
-/

public section
noncomputable section
namespace Papers.arxiv_2606_15803

open Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped Asymptotics InnerProductSpace PiTensorProduct SchwartzMap TensorProduct

/-! ### 1. Fourth-Order Taylor Expansion and Pair Effective Mass Limit -/

section PairEffectiveMass

/-- Fourth-order Taylor expansion at a stationary inflection point `κ_c`
(`f'(κ_c) = f''(κ_c) = 0`, `Talalov_14_June_26.tex`, lines 579–581). -/
theorem taylor_fourthOrder_at_stationary_inflection {f : ℝ → ℝ} {κ_c : ℝ}
    (hf : ContDiff ℝ 4 f) (h1 : deriv f κ_c = 0) (h2 : iteratedDeriv 2 f κ_c = 0) :
    (fun κ ↦ f κ - (f κ_c + (1 / 6 : ℝ) * iteratedDeriv 3 f κ_c * (κ - κ_c) ^ 3 +
      (1 / 24 : ℝ) * iteratedDeriv 4 f κ_c * (κ - κ_c) ^ 4)) =o[𝓝 κ_c]
      fun κ ↦ (κ - κ_c) ^ 4 := by
  have hpol (κ : ℝ) : taylorWithinEval f 4 univ κ_c κ = f κ_c + (1 / 6 : ℝ) *
      iteratedDeriv 3 f κ_c * (κ - κ_c) ^ 3 +
      (1 / 24 : ℝ) * iteratedDeriv 4 f κ_c * (κ - κ_c) ^ 4 := by
    rw [taylor_within_apply]; simp only [Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, h1, h2, smul_eq_mul]
    norm_num [Nat.factorial]; ring
  simpa only [hpol] using taylor_isLittleO_univ (x₀ := κ_c) (n := 4) hf

/-- Symmetric pair inverse second-derivative limit around an inflection point `κ_c`
(`f''(κ_c) = 0`, `f'''(κ_c) ≠ 0`, `\label{est_1}`, lines 585–592). -/
theorem tendsto_inv_secondDeriv_pair_sum {f : ℝ → ℝ} {κ_c : ℝ}
    (hf : ContDiff ℝ 4 f) (h2 : iteratedDeriv 2 f κ_c = 0) (h3 : iteratedDeriv 3 f κ_c ≠ 0) :
    Tendsto (fun ε ↦ (iteratedDeriv 2 f (κ_c - ε))⁻¹ + (iteratedDeriv 2 f (κ_c + ε))⁻¹)
      (𝓝[≠] 0) (𝓝 (-(iteratedDeriv 4 f κ_c) / iteratedDeriv 3 f κ_c ^ 2)) := by
  set g := iteratedDeriv 2 f; set c₃ := iteratedDeriv 3 f κ_c; set c₄ := iteratedDeriv 4 f κ_c
  have hg_eq : g = deriv (deriv f) :=
    funext fun _ ↦ by dsimp only [g]; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hg_cd : ContDiff ℝ 2 g := hg_eq ▸ hf.deriv'.deriv'
  have hg' : deriv g κ_c = c₃ := by change _ = iteratedDeriv 3 f κ_c; rw [iteratedDeriv_succ]
  have hg'' : deriv (deriv g) κ_c = c₄ := by
    change _ = iteratedDeriv 4 f κ_c; rw [iteratedDeriv_succ, iteratedDeriv_succ]
  have hd_g : HasDerivAt g c₃ κ_c := hg' ▸ (hg_cd.differentiable (by norm_num) κ_c).hasDerivAt
  have h_pos : Tendsto (fun ε : ℝ ↦ g (κ_c + ε) / ε) (𝓝[≠] 0) (𝓝 c₃) := by
    simpa [g, h2, smul_eq_mul, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd_g
  have h_neg : Tendsto (fun ε : ℝ ↦ g (κ_c - ε) / (-ε)) (𝓝[≠] 0) (𝓝 c₃) := by
    simpa only [Function.comp_def, sub_eq_add_neg] using h_pos.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_neg (G := ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ (hε : _ ≠ 0) ↦ neg_ne_zero.mpr hε⟩)
  have h_num : Tendsto (fun ε : ℝ ↦ (g (κ_c + ε) + g (κ_c - ε)) / ε ^ 2) (𝓝[≠] 0) (𝓝 c₄) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
    obtain ⟨δ, hδ, hrem⟩ := TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le (f := g)
      (a := κ_c - 1) (b := κ_c + 1) (fun z _ ↦ hg_cd.contDiffAt) (by linarith : 0 < η / 4)
    refine ⟨min δ 1, lt_min hδ one_pos, fun {ε} (hε : ε ≠ 0) hdist ↦ ?_⟩
    simp only [Real.dist_eq, sub_zero] at hdist ⊢
    have hT (s : ℝ) (hs : |s| < min δ 1) :
        |g (κ_c + s) - (c₃ * s + 1 / 2 * c₄ * s ^ 2)| ≤ η / 4 * s ^ 2 := by
      have hbd := abs_lt.mp (hs.trans_le (min_le_right _ _))
      have hr := hrem κ_c ⟨by linarith, by linarith⟩ (κ_c + s) ⟨by linarith, by linarith⟩
        (by simpa using hs.trans_le (min_le_left _ _))
      rw [TauCeti.taylorWithinEval_univ_two, show g κ_c = 0 from h2, hg', hg''] at hr
      convert hr using 3 <;> ring
    have h1 : |g (κ_c + ε) - (c₃ * ε + 1 / 2 * c₄ * ε ^ 2) +
        (g (κ_c - ε) - (c₃ * (-ε) + 1 / 2 * c₄ * (-ε) ^ 2))| ≤ η / 2 * ε ^ 2 := by
      have hm := hT (-ε) (by simpa using hdist); rw [← sub_eq_add_neg, neg_sq] at hm; rw [neg_sq]
      linarith [(abs_add_le _ _).trans (add_le_add (hT ε hdist) hm)]
    have hεsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
    have hdiv : (g (κ_c + ε) + g (κ_c - ε)) / ε ^ 2 - c₄ =
        ((g (κ_c + ε) - (c₃ * ε + 1 / 2 * c₄ * ε ^ 2)) +
          (g (κ_c - ε) - (c₃ * (-ε) + 1 / 2 * c₄ * (-ε) ^ 2))) / ε ^ 2 := by field_simp; ring
    rw [hdiv, abs_div, abs_of_pos hεsq, div_lt_iff₀ hεsq]; exact lt_of_le_of_lt h1 (by nlinarith)
  have hcongr : (fun ε : ℝ ↦ ((g (κ_c + ε) + g (κ_c - ε)) / ε ^ 2) /
      (-(g (κ_c - ε) / (-ε) * (g (κ_c + ε) / ε)))) =ᶠ[𝓝[≠] 0]
      fun ε ↦ (g (κ_c - ε))⁻¹ + (g (κ_c + ε))⁻¹ := by
    filter_upwards [h_pos.eventually_ne h3, h_neg.eventually_ne h3, self_mem_nhdsWithin] with
      ε hp hn (hε : ε ≠ 0)
    field_simp [show g (κ_c + ε) ≠ 0 from fun hz ↦ hp (by rw [hz, zero_div]),
      show g (κ_c - ε) ≠ 0 from fun hz ↦ hn (by rw [hz, zero_div]), hε]
  simpa [show c₄ / -(c₃ * c₃) = -c₄ / c₃ ^ 2 by ring] using
    (h_num.div (h_neg.mul h_pos).neg (neg_ne_zero.mpr (mul_self_ne_zero.mpr h3))).congr' hcongr

private lemma pair_effectiveMassInv_limit_of_scale (P : PipeMedium) (g : ℝ → ℝ)
    (hg : ContDiff ℝ 4 g) {κ_c : ℝ} (h2 : iteratedDeriv 2 g κ_c = 0)
    (h3 : iteratedDeriv 3 g κ_c ≠ 0) :
    let E := fun p ↦ P.quantumEnergyScale * g (P.dimlessMomentum p)
    let p_c := P.momentumScale * κ_c
    Tendsto (fun εp ↦ (effectiveMassInv E (p_c - εp))⁻¹ + (effectiveMassInv E (p_c + εp))⁻¹)
      (𝓝[≠] 0) (𝓝 (-(P.momentumScale ^ 2 / P.quantumEnergyScale) *
        (iteratedDeriv 4 g κ_c / iteratedDeriv 3 g κ_c ^ 2))) := by
  intro E p_c
  have hscale : Tendsto (fun εp : ℝ ↦ εp / P.momentumScale) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (((continuous_id (X := ℝ)).div_const
      P.momentumScale).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (h : _ ≠ 0) ↦ div_ne_zero h P.momentumScale_pos.ne'⟩
  have hbase := ((tendsto_inv_secondDeriv_pair_sum hg h2 h3).comp hscale).const_mul
    (P.momentumScale ^ 2 / P.quantumEnergyScale)
  have hE (q : ℝ) : effectiveMassInv E q = (P.quantumEnergyScale / P.momentumScale ^ 2) *
      iteratedDeriv 2 g (P.dimlessMomentum q) := by
    rw [effectiveMassInv_def, show E = fun x ↦ P.quantumEnergyScale * g (P.momentumScale⁻¹ * x)
      from funext fun x ↦ by dsimp only [E]; rw [PipeMedium.dimlessMomentum_def, div_eq_inv_mul],
      iteratedDeriv_const_mul_field, congr_fun (TauCeti.iteratedDeriv_comp_mul_left 2
        P.momentumScale⁻¹ g) q, smul_eq_mul, PipeMedium.dimlessMomentum_def]
    field_simp [P.momentumScale_pos.ne']
  have hcongr : (fun εp : ℝ ↦ P.momentumScale ^ 2 / P.quantumEnergyScale *
      ((iteratedDeriv 2 g (κ_c - εp / P.momentumScale))⁻¹ +
        (iteratedDeriv 2 g (κ_c + εp / P.momentumScale))⁻¹)) =
      fun εp ↦ (effectiveMassInv E (p_c - εp))⁻¹ + (effectiveMassInv E (p_c + εp))⁻¹ := by
    funext εp
    have hpm (s : ℝ) : P.dimlessMomentum (p_c + s) = κ_c + s / P.momentumScale := by
      rw [PipeMedium.dimlessMomentum_def]; dsimp only [p_c]; field_simp [P.momentumScale_pos.ne']
    rw [hE, hE, sub_eq_add_neg p_c, hpm (-εp), neg_div, ← sub_eq_add_neg, hpm εp, mul_inv,
      mul_inv, inv_div]; ring
  dsimp only [Function.comp_def] at hbase; rw [hcongr] at hbase
  simpa only [show P.momentumScale ^ 2 / P.quantumEnergyScale * (-iteratedDeriv 4 g κ_c /
    iteratedDeriv 3 g κ_c ^ 2) = -(P.momentumScale ^ 2 / P.quantumEnergyScale) *
    (iteratedDeriv 4 g κ_c / iteratedDeriv 3 g κ_c ^ 2) by ring] using hbase

/-- Physical pair effective-mass limit for `trueEnergy` (`\label{est_1}`). -/
theorem pair_effectiveMassInv_limit_trueEnergy (P : PipeMedium) {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    {p₀ κ_c : ℝ} (h2 : iteratedDeriv 2 (fun κ ↦ dimensionlessEnergy P.ω
      P.oscillatorCouplingSq m n κ (P.dimlessMomentum p₀)) κ_c = 0)
    (h3 : iteratedDeriv 3 (fun κ ↦ dimensionlessEnergy P.ω
      P.oscillatorCouplingSq m n κ (P.dimlessMomentum p₀)) κ_c ≠ 0) :
    let g := fun κ ↦ dimensionlessEnergy P.ω P.oscillatorCouplingSq m n κ (P.dimlessMomentum p₀)
    let E := fun p ↦ trueEnergy P m n p p₀; let p_c := P.momentumScale * κ_c
    Tendsto (fun εp ↦ (effectiveMassInv E (p_c - εp))⁻¹ + (effectiveMassInv E (p_c + εp))⁻¹)
      (𝓝[≠] 0) (𝓝 (-(P.momentumScale ^ 2 / P.quantumEnergyScale) *
        (iteratedDeriv 4 g κ_c / iteratedDeriv 3 g κ_c ^ 2))) := by
  simpa only [trueEnergy_def] using pair_effectiveMassInv_limit_of_scale P _
    ((dimensionlessEnergy_contDiff P.ω P.oscillatorCouplingSq hm n _).of_le (by norm_num)) h2 h3

/-- Physical pair effective-mass limit for `repairedTrueEnergy`. -/
theorem pair_effectiveMassInv_limit_repairedTrueEnergy (P : PipeMedium) {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) {p₀ κ_c : ℝ} (h2 : iteratedDeriv 2 (fun κ ↦ repairedDimensionlessEnergy P.ω
      P.oscillatorCouplingSq m n κ (P.dimlessMomentum p₀)) κ_c = 0)
    (h3 : iteratedDeriv 3 (fun κ ↦ repairedDimensionlessEnergy P.ω
      P.oscillatorCouplingSq m n κ (P.dimlessMomentum p₀)) κ_c ≠ 0) :
    let g := fun κ ↦
      repairedDimensionlessEnergy P.ω P.oscillatorCouplingSq m n κ (P.dimlessMomentum p₀)
    let E := fun p ↦ repairedTrueEnergy P m n p p₀; let p_c := P.momentumScale * κ_c
    Tendsto (fun εp ↦ (effectiveMassInv E (p_c - εp))⁻¹ + (effectiveMassInv E (p_c + εp))⁻¹)
      (𝓝[≠] 0) (𝓝 (-(P.momentumScale ^ 2 / P.quantumEnergyScale) *
        (iteratedDeriv 4 g κ_c / iteratedDeriv 3 g κ_c ^ 2))) := by
  simpa only [repairedTrueEnergy_def] using pair_effectiveMassInv_limit_of_scale P _
    ((repairedDimensionlessEnergy_contDiff P.ω P.oscillatorCouplingSq hm n _).of_le
      (by norm_num)) h2 h3

/-- Local opposite-sign effective mass around an upper inflection point (`0 < f'''(κ_c)`). -/
theorem exists_opposite_sign_secondDeriv_of_thirdDeriv_pos {f : ℝ → ℝ} {κ_c : ℝ}
    (hf : ContDiff ℝ 3 f) (h2 : iteratedDeriv 2 f κ_c = 0) (h3 : 0 < iteratedDeriv 3 f κ_c) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      iteratedDeriv 2 f (κ_c - ε) < 0 ∧ 0 < iteratedDeriv 2 f (κ_c + ε) := by
  set g := iteratedDeriv 2 f
  have hd2 : HasDerivAt g (iteratedDeriv 3 f κ_c) κ_c := by
    have hd := ((hf.deriv' (n := 2)).deriv' (n := 1) |>.differentiable one_ne_zero κ_c).hasDerivAt
    rwa [show deriv (deriv f) = g from funext fun _ ↦ by
      dsimp only [g]; rw [iteratedDeriv_succ, iteratedDeriv_one], ← iteratedDeriv_succ (n := 2)]
      at hd
  have h_pos : Tendsto (fun ε : ℝ ↦ g (κ_c + ε) / ε) (𝓝[≠] 0) (𝓝 (iteratedDeriv 3 f κ_c)) := by
    simpa [g, h2, smul_eq_mul, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd2
  obtain ⟨δ, hδ, hmem⟩ := Metric.mem_nhdsWithin_iff.mp (h_pos.eventually (Ioi_mem_nhds h3))
  refine ⟨δ, hδ, fun ε ⟨hε0, hεδ⟩ ↦ ?_⟩
  have hball (s : ℝ) (hs : |s| < δ) (hne : s ≠ 0) : 0 < g (κ_c + s) / s :=
    hmem ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hs, hne⟩
  have hm := mul_neg_of_pos_of_neg (hball (-ε) (by simpa [abs_neg, abs_of_pos hε0] using hεδ)
    (neg_ne_zero.mpr hε0.ne')) (neg_neg_of_pos hε0)
  have hp := mul_pos (hball ε (by simpa [abs_of_pos hε0] using hεδ) hε0.ne') hε0
  rw [div_mul_cancel₀ _ (neg_ne_zero.mpr hε0.ne'), ← sub_eq_add_neg] at hm
  rw [div_mul_cancel₀ _ hε0.ne'] at hp; exact ⟨hm, hp⟩

/-- Local opposite-sign effective mass around a lower inflection point (`f'''(κ_c) < 0`). -/
theorem exists_opposite_sign_secondDeriv_of_thirdDeriv_neg {f : ℝ → ℝ} {κ_c : ℝ}
    (hf : ContDiff ℝ 3 f) (h2 : iteratedDeriv 2 f κ_c = 0) (h3 : iteratedDeriv 3 f κ_c < 0) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      0 < iteratedDeriv 2 f (κ_c - ε) ∧ iteratedDeriv 2 f (κ_c + ε) < 0 := by
  obtain ⟨δ, hδ, hmem⟩ := exists_opposite_sign_secondDeriv_of_thirdDeriv_pos hf.neg
    (by rw [iteratedDeriv_fun_neg, h2, neg_zero]) (by rw [iteratedDeriv_fun_neg]; linarith)
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩; obtain ⟨h1, h2'⟩ := hmem ε hε
  rw [iteratedDeriv_fun_neg, neg_lt_zero] at h1; rw [iteratedDeriv_fun_neg, neg_pos] at h2'
  exact ⟨h1, h2'⟩

private lemma trueEnergy_rescale_pair (P : PipeMedium) {A D z κ₀ κ_c δ : ℝ} (hδ : 0 < δ)
    (hE : ∀ x, dimensionlessEnergy P.ω P.oscillatorCouplingSq 1 1 x κ₀ =
      energyModel A P.oscillatorCouplingSq D z κ₀ x) (lSign rSign : ℝ → Prop)
    (hpair : ∀ ε ∈ Ioo 0 δ,
      lSign (iteratedDeriv 2 (energyModel A P.oscillatorCouplingSq D z κ₀) (κ_c - ε)) ∧
      rSign (iteratedDeriv 2 (energyModel A P.oscillatorCouplingSq D z κ₀) (κ_c + ε)))
    (hl : ∀ {c x : ℝ}, 0 < c → lSign x → lSign (c * x))
    (hr : ∀ {c x : ℝ}, 0 < c → rSign x → rSign (c * x)) :
    ∃ δp > 0, ∀ εp ∈ Ioo 0 δp,
      lSign (effectiveMassInv (fun p ↦ trueEnergy P 1 1 p (P.momentumScale * κ₀))
        (P.momentumScale * κ_c - εp)) ∧
      rSign (effectiveMassInv (fun p ↦ trueEnergy P 1 1 p (P.momentumScale * κ₀))
        (P.momentumScale * κ_c + εp)) := by
  refine ⟨P.momentumScale * δ, mul_pos P.momentumScale_pos hδ, fun εp hεp ↦ ?_⟩
  have hsh (s : ℝ) : effectiveMassInv (fun p ↦ trueEnergy P 1 1 p (P.momentumScale * κ₀))
      (P.momentumScale * κ_c + s) = (P.quantumEnergyScale / P.momentumScale ^ 2) *
      iteratedDeriv 2 (energyModel A P.oscillatorCouplingSq D z κ₀)
        (κ_c + s / P.momentumScale) := by
    rw [effectiveMassInv_trueEnergy, PipeMedium.dimlessMomentum_def,
      PipeMedium.dimlessMomentum_def, mul_div_cancel_left₀ _ P.momentumScale_pos.ne', add_div,
      mul_div_cancel_left₀ _ P.momentumScale_pos.ne',
      show (fun x ↦ dimensionlessEnergy P.ω P.oscillatorCouplingSq 1 1 x κ₀) = _ from funext hE]
  obtain ⟨hL, hR⟩ := hpair (εp / P.momentumScale) ⟨div_pos hεp.1 P.momentumScale_pos,
    (div_lt_iff₀ P.momentumScale_pos).mpr (by simpa [mul_comm] using hεp.2)⟩
  have hc : 0 < P.quantumEnergyScale / P.momentumScale ^ 2 :=
    div_pos P.quantumEnergyScale_pos (sq_pos_of_pos P.momentumScale_pos)
  rw [sub_eq_add_neg, hsh (-εp), neg_div, ← sub_eq_add_neg, hsh εp]; exact ⟨hl hc hL, hr hc hR⟩

/-- Physical opposite-sign effective mass around the critical upper inflection point of
`sampleMedium` (`F_2` with `M_eff⁻¹ < 0` below `p_c` and `F_1` with `M_eff⁻¹ > 0` above `p_c`). -/
theorem sampleMedium_exists_opposite_sign_effectiveMassInv :
    ∃ κ₀_c ∈ Set.Ioo (3 : ℝ) 12,
      let p₀_c := sampleMedium.momentumScale * κ₀_c
      let κ_c := (paperStationaryCubic sampleMedium.ω
        sampleMedium.oscillatorCouplingSq 1 1 κ₀_c).realRoot2
      let p_c := sampleMedium.momentumScale * κ_c
      ∃ δ > 0, ∀ εp ∈ Ioo 0 δ,
        effectiveMassInv (fun p ↦ trueEnergy sampleMedium 1 1 p p₀_c) (p_c - εp) < 0 ∧
        0 < effectiveMassInv (fun p ↦ trueEnergy sampleMedium 1 1 p p₀_c) (p_c + εp) := by
  obtain ⟨κ₀_c, hκ₀, hdisc, hΔ₁⟩ := sampleMedium_exists_critical_kappa0.1
  have hB := sampleMedium.oscillatorCouplingSq_pos; rw [paperStationaryCubic_def] at hdisc hΔ₁
  have hz : 0 < besselZero 1 ^ 2 := sq_pos_of_pos (besselZero_pos le_rfl)
  obtain ⟨_, _, _, h2, h3⟩ := inflection_upper_of_discr_eq_zero_of_deltaOne_pos
    (D := (1 + sampleMedium.oscillatorCouplingSq * ((1 : ℕ) + 1 / 2 : ℝ)) ^ 2)
    hB (by positivity) hz hdisc hΔ₁
  obtain ⟨δ, hδ, hpair⟩ := exists_opposite_sign_secondDeriv_of_thirdDeriv_pos
    ((energyModel_contDiff _ _ _ _ κ₀_c hz).of_le (by norm_num)) h2 h3
  refine ⟨κ₀_c, hκ₀, ?_⟩; simpa only [paperStationaryCubic_def] using trueEnergy_rescale_pair
    sampleMedium hδ (fun x ↦ dimensionlessEnergy_eq_energyModel _ _ 1 1 x κ₀_c) (· < 0) (0 < ·)
    hpair (fun hc h ↦ mul_neg_of_pos_of_neg hc h) (fun hc h ↦ mul_pos hc h)

/-- Physical opposite-sign effective mass around the critical lower inflection point of
`highCoreFlowMedium` (`M_eff⁻¹ > 0` below `p_c` and `M_eff⁻¹ < 0` above `p_c`). -/
theorem highCoreFlowMedium_exists_opposite_sign_effectiveMassInv :
    ∃ κ₀_c ∈ Set.Ioo (5 : ℝ) 75,
      let p₀_c := highCoreFlowMedium.momentumScale * κ₀_c
      let κ_c := (paperStationaryCubic highCoreFlowMedium.ω
        highCoreFlowMedium.oscillatorCouplingSq 1 1 κ₀_c).realRoot2
      let p_c := highCoreFlowMedium.momentumScale * κ_c
      ∃ δ > 0, ∀ εp ∈ Ioo 0 δ,
        0 < effectiveMassInv (fun p ↦ trueEnergy highCoreFlowMedium 1 1 p p₀_c) (p_c - εp) ∧
        effectiveMassInv (fun p ↦ trueEnergy highCoreFlowMedium 1 1 p p₀_c) (p_c + εp) < 0 := by
  obtain ⟨κ₀_c, hκ₀, hdisc, hΔ₁⟩ := highCoreFlowMedium_exists_critical_kappa0
  have hB := highCoreFlowMedium.oscillatorCouplingSq_pos; rw [paperStationaryCubic_def] at hdisc hΔ₁
  have hz : 0 < besselZero 1 ^ 2 := sq_pos_of_pos (besselZero_pos le_rfl)
  obtain ⟨_, _, h2, h3, _⟩ := inflection_lower_of_discr_eq_zero_of_deltaOne_neg
    (D := (1 + highCoreFlowMedium.oscillatorCouplingSq * ((1 : ℕ) + 1 / 2 : ℝ)) ^ 2)
    hB (by positivity) hz hdisc hΔ₁
  obtain ⟨δ, hδ, hpair⟩ := exists_opposite_sign_secondDeriv_of_thirdDeriv_neg
    ((energyModel_contDiff _ _ _ _ κ₀_c hz).of_le (by norm_num)) h2 h3
  refine ⟨κ₀_c, hκ₀, ?_⟩; simpa only [paperStationaryCubic_def] using trueEnergy_rescale_pair
    highCoreFlowMedium hδ (fun x ↦ dimensionlessEnergy_eq_energyModel _ _ 1 1 x κ₀_c)
    (0 < ·) (· < 0) hpair (fun hc h ↦ mul_pos hc h) (fun hc h ↦ mul_neg_of_pos_of_neg hc h)

/-- Exact closed-form fourth derivative `∂⁴(energyModel)/∂κ⁴` at any inflection point `κ`. -/
theorem fourthDeriv_energyModel_at_inflection {A B D z κ₀ κ : ℝ} (hz : 0 < z)
    (hκ : (stationaryCubic A B z κ₀).toPoly.eval κ = 0)
    (hκ' : stationaryCubicDeriv A B z κ₀ κ = 0) :
    iteratedDeriv 4 (energyModel A B D z κ₀) κ =
      6 * B * (3 * z - 2 * (3 * κ - κ₀) * (κ - κ₀)) /
        (D * ((κ - κ₀) ^ 2 + z) * Real.sqrt ((κ - κ₀) ^ 2 + z)) := by
  rcases eq_or_ne D 0 with rfl | hD
  · rw [show energyModel A B 0 z κ₀ = 0 from funext fun _ ↦ by simp [energyModel_def]]; simp
  set f := energyModel A B D z κ₀; set g := iteratedDeriv 2 f
  let rad (x : ℝ) := (x - κ₀) ^ 2 + z; let N'' (x : ℝ) := 18 * B * x - 10 * B * κ₀
  let u (x : ℝ) := stationaryCubicDeriv A B z κ₀ x * rad x -
    (stationaryCubic A B z κ₀).toPoly.eval x * (x - κ₀)
  let u' (x : ℝ) := N'' x * rad x + stationaryCubicDeriv A B z κ₀ x * (x - κ₀) -
    (stationaryCubic A B z κ₀).toPoly.eval x
  let v (x : ℝ) := D * rad x * Real.sqrt (rad x)
  let v' (x : ℝ) := 3 * D * (x - κ₀) * Real.sqrt (rad x)
  have hrad (x : ℝ) : 0 < rad x := by dsimp [rad]; positivity
  have hsr (x : ℝ) : 0 < Real.sqrt (rad x) := Real.sqrt_pos.mpr (hrad x)
  have hv_ne (x : ℝ) : v x ≠ 0 := mul_ne_zero (mul_ne_zero hD (hrad x).ne') (hsr x).ne'
  have hd_rad (x : ℝ) : HasDerivAt rad (2 * (x - κ₀)) x := by
    simpa [rad] using (((hasDerivAt_id' x).sub_const κ₀).pow 2).add_const z
  have hd_v (x : ℝ) : HasDerivAt v (v' x) x := by
    refine (((hd_rad x).const_mul D).mul
      ((Real.hasDerivAt_sqrt (hrad x).ne').comp x (hd_rad x))).congr_deriv ?_
    dsimp only [v', Function.comp_apply]; field_simp [(hsr x).ne']
    rw [Real.sq_sqrt (hrad x).le]; ring
  have hd_u (x : ℝ) : HasDerivAt u (u' x) x :=
    (((hasDerivAt_stationaryCubicDeriv A B z κ₀ x).mul (hd_rad x)).sub
      ((hasDerivAt_eval_stationaryCubic A B z κ₀ x).mul
        ((hasDerivAt_id' x).sub_const κ₀))).congr_deriv (by dsimp only [u', N'']; ring)
  have hd_u' : HasDerivAt u' (18 * B * rad κ + 3 * N'' κ * (κ - κ₀)) κ := by
    have hN'' : HasDerivAt N'' (18 * B) κ := by
      simpa only [mul_one] using ((hasDerivAt_id' κ).const_mul (18 * B)).sub_const (10 * B * κ₀)
    exact ((hN''.mul (hd_rad κ)).add ((hasDerivAt_stationaryCubicDeriv A B z κ₀ κ).mul
      ((hasDerivAt_id' κ).sub_const κ₀))).sub (hasDerivAt_eval_stationaryCubic A B z κ₀ κ)
      |>.congr_deriv (by dsimp only [N'']; ring)
  have hf4 : ContDiff ℝ 4 f := (energyModel_contDiff A B D z κ₀ hz).of_le (by norm_num)
  have hg_eq : iteratedDeriv 2 f = deriv (deriv f) :=
    funext fun _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd_g (x : ℝ) : HasDerivAt g (iteratedDeriv 3 f x) x := by
    rw [iteratedDeriv_succ]; dsimp only [g]; rw [hg_eq]
    exact (((hf4.deriv' (n := 3)).deriv' (n := 2)).differentiable (by norm_num) x).hasDerivAt
  have hd_g' : HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f κ) κ := by
    rw [iteratedDeriv_succ (n := 3), show iteratedDeriv 3 f = deriv (deriv (deriv f)) from
      funext fun _ ↦ by rw [iteratedDeriv_succ, hg_eq]]
    exact ((((hf4.deriv' (n := 3)).deriv' (n := 2)).deriv' (n := 1)).differentiable
      one_ne_zero κ).hasDerivAt
  have hu'_eq : v' * g + v * iteratedDeriv 3 f = u' := funext fun x ↦ by
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply]; have h1 := ((hd_v x).mul (hd_g x)).deriv
    rw [show v * g = u from funext fun y ↦ by
      rw [Pi.mul_apply]; dsimp only [g, f, v, u, rad]; rw [secondDeriv_energyModel_eq hz y]
      exact mul_div_cancel₀ _ (hv_ne y)] at h1; exact h1.symm.trans (hd_u x).deriv
  have hv'_diff : DifferentiableAt ℝ v' κ := ((contDiff_const.mul
    (contDiff_id.sub contDiff_const)).mul ((((contDiff_id.sub contDiff_const).pow 2).add
      contDiff_const).sqrt fun x ↦ (hrad x).ne')).differentiable one_ne_zero κ
  have hderiv_eq := ((hv'_diff.hasDerivAt.mul (hd_g κ)).add ((hd_v κ).mul hd_g')).deriv
  rw [hu'_eq, hd_u'.deriv, show g κ = 0 from by
    dsimp only [g, f]; rw [secondDeriv_energyModel_at_stationary hz hκ, hκ', zero_div],
    mul_zero, zero_add, show iteratedDeriv 3 f κ = N'' κ / (D * Real.sqrt (rad κ)) from by
      dsimp only [f, N'', rad]; exact thirdDeriv_energyModel_at_inflection hz hκ hκ'] at hderiv_eq
  have h2prod : 2 * v' κ * (N'' κ / (D * Real.sqrt (rad κ))) = 6 * N'' κ * (κ - κ₀) := by
    dsimp only [v']; field_simp [hD, (hsr κ).ne']; ring
  rw [eq_div_iff (hv_ne κ), mul_comm]; dsimp only [N'', rad] at hderiv_eq h2prod ⊢; linarith

/-- Strict positivity of `∂⁴(energyModel)/∂κ⁴` at the upper inflection point
(`P.discr = 0`, `0 < P.deltaOne`), establishing positivity of `pairMassLimit` in that regime. -/
theorem fourthDeriv_energyModel_pos_of_upper_inflection {A B D z κ₀ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hz : 0 < z) (hκ₀ : 0 < κ₀)
    (hdisc : (stationaryCubic A B z κ₀).discr = 0)
    (hΔ₁ : 0 < (stationaryCubic A B z κ₀).deltaOne) :
    0 < iteratedDeriv 4 (energyModel A B D z κ₀) (stationaryCubic A B z κ₀).realRoot2 := by
  set P := stationaryCubic A B z κ₀; have ha : 0 < P.a := by simp [P]; linarith
  have hΔ₀ := Cubic.deltaZero_pos_of_discr_eq_zero_of_deltaOne_ne_zero hdisc hΔ₁.ne'
  obtain ⟨h12, h23, _, h2, _⟩ :=
    inflection_upper_of_discr_eq_zero_of_deltaOne_pos hB hD hz hdisc hΔ₁
  have hr1_pos := stationaryCubic_realRoot1_pos hA hB hz.le hκ₀ hdisc.ge hΔ₀
  have hr2 := Cubic.eval_toPoly_realRoot2 ha hdisc.ge hΔ₀
  have hsum : P.realRoot1 + P.realRoot2 + P.realRoot3 = 5 / 3 * κ₀ := by
    have hs := Cubic.sum_realRoots ha; dsimp only [P] at hs ⊢
    rw [stationaryCubic_a, stationaryCubic_b] at hs; rw [hs]; field_simp [hB.ne']
  have hhd2 : stationaryCubicDeriv A B z κ₀ P.realRoot2 = 0 := by
    have hstat := secondDeriv_energyModel_at_stationary (D := D) hz hr2; rw [h2] at hstat
    exact (div_eq_zero_iff.mp hstat.symm).resolve_right
      (mul_pos hD (Real.sqrt_pos.mpr (by positivity))).ne'
  have hfac_neg : (3 * P.realRoot2 - κ₀) * (P.realRoot2 - κ₀) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rw [fourthDeriv_energyModel_at_inflection hz hr2 hhd2]
  exact div_pos (mul_pos (by positivity) (by linarith))
    (mul_pos (mul_pos hD (by positivity)) (Real.sqrt_pos.mpr (by positivity)))

/-- Strict positivity of `∂⁴(energyModel)/∂κ⁴` at the lower inflection point
(`P.discr = 0`, `P.deltaOne < 0`), establishing positivity of `pairMassLimit` in that regime. -/
theorem fourthDeriv_energyModel_pos_of_lower_inflection {A B D z κ₀ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hz : 0 < z) (hκ₀ : 0 < κ₀)
    (hdisc : (stationaryCubic A B z κ₀).discr = 0)
    (hΔ₁ : (stationaryCubic A B z κ₀).deltaOne < 0) :
    0 < iteratedDeriv 4 (energyModel A B D z κ₀) (stationaryCubic A B z κ₀).realRoot2 := by
  set P := stationaryCubic A B z κ₀; have ha : 0 < P.a := by simp [P]; linarith
  have hΔ₀ := Cubic.deltaZero_pos_of_discr_eq_zero_of_deltaOne_ne_zero hdisc hΔ₁.ne
  obtain ⟨h12, h23, h2, _, _⟩ :=
    inflection_lower_of_discr_eq_zero_of_deltaOne_neg hB hD hz hdisc hΔ₁
  have hr1_pos := stationaryCubic_realRoot1_pos hA hB hz.le hκ₀ hdisc.ge hΔ₀
  have hr2 := Cubic.eval_toPoly_realRoot2 ha hdisc.ge hΔ₀
  have hsum : P.realRoot1 + P.realRoot2 + P.realRoot3 = 5 / 3 * κ₀ := by
    have hs := Cubic.sum_realRoots ha; dsimp only [P] at hs ⊢
    rw [stationaryCubic_a, stationaryCubic_b] at hs; rw [hs]; field_simp [hB.ne']
  have hhd2 : stationaryCubicDeriv A B z κ₀ P.realRoot2 = 0 := by
    have hstat := secondDeriv_energyModel_at_stationary (D := D) hz hr2; rw [h2] at hstat
    exact (div_eq_zero_iff.mp hstat.symm).resolve_right
      (mul_pos hD (Real.sqrt_pos.mpr (by positivity))).ne'
  have hzk : B * (z * κ₀ - (P.realRoot2 - κ₀) ^ 2 * (3 * P.realRoot2 - κ₀)) = 0 := by
    have hr2_ev := hr2; rw [stationaryCubic_eval] at hr2_ev
    have hhd2_ev := hhd2; rw [stationaryCubicDeriv_def] at hhd2_ev
    linear_combination (1 / 2 : ℝ) * hr2_ev - ((P.realRoot2 - κ₀) / 2) * hhd2_ev
  have hzk_eq : z * κ₀ = (P.realRoot2 - κ₀) ^ 2 * (3 * P.realRoot2 - κ₀) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hzk).resolve_left hB.ne')
  have h3r2 : 0 < 3 * P.realRoot2 - κ₀ := by
    nlinarith [mul_pos hz hκ₀, sq_nonneg (P.realRoot2 - κ₀)]
  have hfac_neg : (3 * P.realRoot2 - κ₀) * (P.realRoot2 - κ₀) < 0 :=
    mul_neg_of_pos_of_neg h3r2 (by linarith)
  rw [fourthDeriv_energyModel_at_inflection hz hr2 hhd2]
  exact div_pos (mul_pos (by positivity) (by linarith))
    (mul_pos (mul_pos hD (by positivity)) (Real.sqrt_pos.mpr (by positivity)))

end PairEffectiveMass

/-! ### 2. Heisenberg Uncertainty and Pair Momentum / Velocity Estimates -/

section UncertaintyAndVelocity

private noncomputable def shiftSchwartz (z₀ : ℝ) (f : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x) f - z₀ • f

private lemma shiftSchwartz_apply (z₀ : ℝ) (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    shiftSchwartz z₀ f x = (x - z₀) * f x := by
  simp only [shiftSchwartz, sub_apply, SchwartzMap.smulLeftCLM_apply_apply
    Function.HasTemperateGrowth.id', smul_apply, smul_eq_mul]; ring

/-- Integration by parts on `𝓢(ℝ, ℝ)`: `∫ (x - z₀) f(x) f'(x) dx = -(1/2) ∫ f(x)² dx`. -/
theorem integral_sub_mul_self_mul_deriv (f : 𝓢(ℝ, ℝ)) (z₀ : ℝ) :
    ∫ x : ℝ, (x - z₀) * f x * deriv f x = -(1 / 2 : ℝ) * ∫ x : ℝ, f x ^ 2 := by
  let xf := shiftSchwartz z₀ f
  have h1 : ∫ x : ℝ, xf x * deriv f x = ∫ x : ℝ, (x - z₀) * f x * deriv f x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp; rw [shiftSchwartz_apply])
  have h2 : ∫ x : ℝ, deriv xf x * f x =
      (∫ x : ℝ, f x ^ 2) + ∫ x : ℝ, (x - z₀) * f x * deriv f x := by
    rw [← integral_add ((SchwartzMap.integrable_inner f f).congr (Eventually.of_forall fun x ↦ by
        simp [sq])) ((SchwartzMap.integrable_inner xf (SchwartzMap.derivCLM ℝ ℝ f)).congr
      (Eventually.of_forall fun x ↦ by
        simp [xf, shiftSchwartz_apply, SchwartzMap.derivCLM_apply, mul_comm]))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hd : deriv xf x = f x + (x - z₀) * deriv f x := by
      rw [show ⇑xf = fun t : ℝ ↦ (t - z₀) * f t from funext (shiftSchwartz_apply z₀ f),
        (((hasDerivAt_id' x).sub_const z₀).fun_mul (f.hasDerivAt x)).deriv, one_mul]
    dsimp; rw [hd]; ring
  linarith [SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul xf f, h1, h2]

/-- Heisenberg uncertainty inequality on real-valued Schwartz space `𝓢(ℝ, ℝ)` (`\label{ps_est}`):
for real-valued `f`, the mean momentum `∫ f(x) (-i ℏ f'(x)) dx` vanishes, so the momentum
variance simplifies to `∫ (ℏ f'(x))² dx`. -/
theorem schwartz_heisenberg_uncertainty (f : 𝓢(ℝ, ℝ)) (z₀ ℏ : ℝ) :
    (ℏ / 2) ^ 2 * (∫ x : ℝ, f x ^ 2) ^ 2 ≤
      (∫ x : ℝ, (x - z₀) ^ 2 * f x ^ 2) * (∫ x : ℝ, (ℏ * deriv f x) ^ 2) := by
  let xf := shiftSchwartz z₀ f; let df := SchwartzMap.derivCLM ℝ ℝ f
  let μ : Measure ℝ := volume; let lx := xf.toLp 2 μ; let ld := df.toLp 2 μ
  have hinner (u v : 𝓢(ℝ, ℝ)) : ⟪u.toLp 2 μ, v.toLp 2 μ⟫_ℝ = ∫ x : ℝ, u x * v x := by
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [u.coeFn_toLp 2 μ, v.coeFn_toLp 2 μ] with x hu hv; rw [hu, hv]; simp [mul_comm]
  have hcs : ⟪lx, ld⟫_ℝ ^ 2 ≤ ‖lx‖ ^ 2 * ‖ld‖ ^ 2 := by
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm lx ld) 2
  have hleft : ⟪lx, ld⟫_ℝ = -(1 / 2 : ℝ) * ∫ x : ℝ, f x ^ 2 := by
    rw [hinner]; simpa only [df, xf, shiftSchwartz_apply, SchwartzMap.derivCLM_apply] using
      integral_sub_mul_self_mul_deriv f z₀
  have hxnorm : ‖lx‖ ^ 2 = ∫ x : ℝ, (x - z₀) ^ 2 * f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hinner]; exact integral_congr_ae (Eventually.of_forall
      fun x ↦ by dsimp; rw [shiftSchwartz_apply]; ring)
  have hdnorm : ‖ld‖ ^ 2 = ∫ x : ℝ, deriv f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hinner]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [df]; ring)
  rw [hleft, hxnorm, hdnorm] at hcs
  have hmul := mul_le_mul_of_nonneg_left (by nlinarith [hcs] : (1 / 4 : ℝ) * (∫ x : ℝ, f x ^ 2) ^ 2
    ≤ (∫ x : ℝ, (x - z₀) ^ 2 * f x ^ 2) * ∫ x : ℝ, deriv f x ^ 2) (sq_nonneg ℏ)
  have hint : ℏ ^ 2 * ∫ x : ℝ, deriv f x ^ 2 = ∫ x : ℝ, (ℏ * deriv f x) ^ 2 := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  nlinarith [hmul, hint]

/-- Non-vanishing momentum fluctuation `0 < ∫ (ℏ f'(x))² dx` for `f ≠ 0`, `0 < ℏ` (line 574). -/
theorem momentumFluctuation_pos_of_ne_zero {f : 𝓢(ℝ, ℝ)} (hf : f ≠ 0) {ℏ : ℝ} (hℏ : 0 < ℏ) :
    0 < ∫ x : ℝ, (ℏ * deriv f x) ^ 2 := by
  have hnorm_pos : 0 < ∫ x : ℝ, f x ^ 2 := lt_of_le_of_ne
    (integral_nonneg fun x ↦ sq_nonneg (f x)) (Ne.symm fun hz ↦ hf <| by
      rw [← SchwartzMap.integral_norm_sq_eq_zero_iff (μ := volume)]
      simpa [Real.norm_eq_abs, sq_abs] using hz)
  have hunc := lt_of_lt_of_le (by positivity : 0 < (ℏ / 2) ^ 2 * (∫ x : ℝ, f x ^ 2) ^ 2)
    (schwartz_heisenberg_uncertainty f 0 ℏ)
  by_contra hle; linarith [mul_nonpos_of_nonneg_of_nonpos
    (integral_nonneg fun _ ↦ by positivity : 0 ≤ ∫ x : ℝ, (x - 0) ^ 2 * f x ^ 2) (not_lt.mp hle)]

/-- Ground-state Hermite saturation of Heisenberg's inequality at `TauCeti.hermiteFunction 0`. -/
theorem hermiteZero_heisenberg_eq (ℏ : ℝ) :
    (ℏ / 2) ^ 2 * (∫ x : ℝ, TauCeti.hermiteFunction 0 x ^ 2) ^ 2 =
      (∫ x : ℝ, (x - 0) ^ 2 * TauCeti.hermiteFunction 0 x ^ 2) *
        (∫ x : ℝ, (ℏ * deriv (TauCeti.hermiteFunction 0) x) ^ 2) := by
  have hint (k : ℕ) : ∫ x : ℝ, TauCeti.hermiteFunction k x ^ 2 = 1 := by
    simpa [sq] using TauCeti.integral_hermiteFunction_mul_hermiteFunction k k
  have hx_int : ∫ x : ℝ, (x - 0) ^ 2 * TauCeti.hermiteFunction 0 x ^ 2 = 1 / 2 := by
    rw [show (fun x : ℝ ↦ (x - 0) ^ 2 * TauCeti.hermiteFunction 0 x ^ 2) = fun x ↦ (1 / 2 : ℝ) *
        TauCeti.hermiteFunction 1 x ^ 2 from funext fun x ↦ by
      have hx := TauCeti.mul_hermiteFunction 0 x
      simp only [Nat.cast_zero, zero_add, zero_div, Real.sqrt_zero, zero_mul, add_zero] at hx
      rw [sub_zero, ← mul_pow, hx, mul_pow, Real.sq_sqrt (by norm_num)],
      integral_const_mul, hint 1, mul_one]
  have hp_int : ∫ x : ℝ, (ℏ * deriv (TauCeti.hermiteFunction 0) x) ^ 2 = ℏ ^ 2 / 2 := by
    rw [show (fun x : ℝ ↦ (ℏ * deriv (TauCeti.hermiteFunction 0) x) ^ 2) = fun x ↦
        (ℏ ^ 2 / 2 : ℝ) * TauCeti.hermiteFunction 1 x ^ 2 from funext fun x ↦ by
      have hd := TauCeti.deriv_hermiteFunction 0 x
      simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul, zero_add, zero_sub] at hd
      rw [hd, mul_neg, neg_sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring,
      integral_const_mul, hint 1, mul_one]
  rw [hint 0, hx_int, hp_int]; ring

/-- Total pair axial momentum `(p_Γ^(+) + M_eff^(+) v) + (p_Γ^(-) + M_eff^(-) v)`
(`\label{ps_est}`, `\label{v_est0}`). -/
def pairTotalMomentum (pGammaPlus pGammaMinus mPlus mMinus v : ℝ) : ℝ :=
  (pGammaPlus + mPlus * v) + (pGammaMinus + mMinus * v)

theorem pairTotalMomentum_def (pGammaPlus pGammaMinus mPlus mMinus v : ℝ) :
    pairTotalMomentum pGammaPlus pGammaMinus mPlus mMinus v =
      (pGammaPlus + mPlus * v) + (pGammaMinus + mMinus * v) := by rfl

@[simp] theorem pairTotalMomentum_apply (pGammaPlus pGammaMinus mPlus mMinus v : ℝ) :
    pairTotalMomentum pGammaPlus pGammaMinus mPlus mMinus v =
      (pGammaPlus + mPlus * v) + (pGammaMinus + mMinus * v) := by rfl

/-- Triangle-inequality lower bound `\label{v_est0}` (line 641). -/
theorem pair_momentum_lower_bound (pGammaPlus pGammaMinus mPlus mMinus v δp : ℝ)
    (hv : 0 ≤ v) (hps : δp ≤ |pairTotalMomentum pGammaPlus pGammaMinus mPlus mMinus v|) :
    δp - |pGammaPlus + pGammaMinus| ≤ |mPlus + mMinus| * v := by
  rw [pairTotalMomentum_apply] at hps
  have htri : |pGammaPlus + mPlus * v + (pGammaMinus + mMinus * v)| ≤
      |pGammaPlus + pGammaMinus| + |mPlus + mMinus| * v := by
    rw [show pGammaPlus + mPlus * v + (pGammaMinus + mMinus * v) =
      (pGammaPlus + pGammaMinus) + (mPlus + mMinus) * v by ring]
    simpa [abs_mul, abs_of_nonneg hv] using
      abs_add_le (pGammaPlus + pGammaMinus) ((mPlus + mMinus) * v)
  linarith

/-- Universal quantification over circulation shifts `p_Γ^(±)` collapses to
`δp ≤ |M_eff^(+) + M_eff^(-)| v` (`Talalov_14_June_26.tex`, line 644). -/
theorem forall_circulationShifts_pair_bound_iff (mPlus mMinus v δp : ℝ) :
    (∀ pGammaPlus pGammaMinus : ℝ, δp - |pGammaPlus + pGammaMinus| ≤ |mPlus + mMinus| * v) ↔
      δp ≤ |mPlus + mMinus| * v :=
  ⟨fun h ↦ by simpa using h 0 0, fun h _ _ ↦ (sub_le_self δp (abs_nonneg _)).trans h⟩

/-- Limiting pair effective mass magnitude `(p_ℏ² / E_ℏ) (|c₄| / c₃²)` at `κ_c`
(`\label{est_1}`, `\label{v_est}`). -/
def pairMassLimit (P : PipeMedium) (c₃ c₄ : ℝ) : ℝ :=
  (P.momentumScale ^ 2 / P.quantumEnergyScale) * (|c₄| / c₃ ^ 2)

theorem pairMassLimit_def (P : PipeMedium) (c₃ c₄ : ℝ) : pairMassLimit P c₃ c₄ =
    (P.momentumScale ^ 2 / P.quantumEnergyScale) * (|c₄| / c₃ ^ 2) := by rfl

@[simp] theorem pairMassLimit_apply (P : PipeMedium) (c₃ c₄ : ℝ) : pairMassLimit P c₃ c₄ =
    (P.momentumScale ^ 2 / P.quantumEnergyScale) * (|c₄| / c₃ ^ 2) := by rfl

end UncertaintyAndVelocity

/-! ### 3. Quantum Reynolds Criterion and Erratum 3 -/

section QuantumReynoldsCriterion

/-- Exact dimensional ratio `p_ℏ² / E_ℏ = 4 π² ϱ₀ Rf⁴ / R₀`. -/
theorem momentumScale_sq_div_quantumEnergyScale (P : PipeMedium) :
    P.momentumScale ^ 2 / P.quantumEnergyScale = 4 * Real.pi ^ 2 * P.ϱ₀ * P.Rf ^ 4 / P.R₀ := by
  rw [PipeMedium.momentumScale_def, PipeMedium.quantumEnergyScale_def, PipeMedium.massConst_def]
  have := P.hR₀.ne'; have := P.hRf.ne'; have := P.hϱ₀.ne'; have := P.hℏ.ne'
  have := Real.pi_pos.ne'; field_simp

private lemma pairMassLimit_sub_scale_eq (P : PipeMedium) {c₃ c₄ : ℝ}
    (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0) (v : ℝ) :
    v * pairMassLimit P c₃ c₄ - P.ℏ / P.R₀ = (4 * Real.pi ^ 2 * |c₄| * P.ℏ / (P.R₀ * c₃ ^ 2)) *
      (P.quantumReynolds v - correctedCriticalReynoldsRatio c₃ c₄) := by
  rw [pairMassLimit_apply, momentumScale_sq_div_quantumEnergyScale,
    PipeMedium.quantumReynolds_def, correctedCriticalReynoldsRatio_def]
  have := P.hR₀.ne'; have := P.hℏ.ne'; have := Real.pi_pos.ne'; have := abs_ne_zero.mpr hc₄
  field_simp

/-- Equivalence between `ℏ / R₀ ≤ v * pairMassLimit P c₃ c₄` and
`correctedCriticalReynoldsRatio c₃ c₄ ≤ P.quantumReynolds v`. -/
theorem quantumReynolds_ge_corrected_iff (P : PipeMedium) {c₃ c₄ : ℝ}
    (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0) (v : ℝ) :
    P.ℏ / P.R₀ ≤ v * pairMassLimit P c₃ c₄ ↔
      correctedCriticalReynoldsRatio c₃ c₄ ≤ P.quantumReynolds v := by
  have hk : 0 < 4 * Real.pi ^ 2 * |c₄| * P.ℏ / (P.R₀ * c₃ ^ 2) := by
    have := Real.pi_pos; have := P.hℏ; have := P.hR₀; have := abs_pos.mpr hc₄
    have := sq_pos_of_ne_zero hc₃; positivity
  rw [← sub_nonneg, pairMassLimit_sub_scale_eq P hc₃ hc₄ v, mul_nonneg_iff_of_pos_left hk,
    sub_nonneg]

/-- **Erratum 3 (universal disproof at `\label{criterion}`, line 658)**: substituting
`v_min * pairMassLimit P c₃ c₄ = ℏ / R₀` yields `P.quantumReynolds v_min = c₃² / (4 π² |c₄|)`,
differing from printed `criticalReynoldsRatio c₃ c₄ = c₃² / (4 π c₄)`. When `0 < c₄`, any
`v ∈ (v_min, π v_min)` obeys the derived threshold yet violates `\label{criterion}`. -/
theorem erratum_criterion_pi_and_abs_discrepancy (P : PipeMedium) {c₃ c₄ v_min : ℝ}
    (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0) (hv_min : v_min * pairMassLimit P c₃ c₄ = P.ℏ / P.R₀) :
    (P.quantumReynolds v_min = correctedCriticalReynoldsRatio c₃ c₄ ∧
      correctedCriticalReynoldsRatio c₃ c₄ ≠ criticalReynoldsRatio c₃ c₄) ∧
    (0 < c₄ → ∀ v : ℝ, v_min < v → v < Real.pi * v_min →
      P.ℏ / P.R₀ < v * pairMassLimit P c₃ c₄ ∧
        correctedCriticalReynoldsRatio c₃ c₄ < P.quantumReynolds v ∧
        ¬ (criticalReynoldsRatio c₃ c₄ ≤ P.quantumReynolds v)) := by
  have hre : P.quantumReynolds v_min = correctedCriticalReynoldsRatio c₃ c₄ := by
    have hsub := pairMassLimit_sub_scale_eq P hc₃ hc₄ v_min
    rw [hv_min, sub_self, eq_comm, mul_eq_zero] at hsub
    exact sub_eq_zero.mp (hsub.resolve_left
      (by have := Real.pi_pos; have := P.hℏ; have := P.hR₀; positivity))
  have hne : correctedCriticalReynoldsRatio c₃ c₄ ≠ criticalReynoldsRatio c₃ c₄ := by
    rw [correctedCriticalReynoldsRatio_def, criticalReynoldsRatio_def]
    rcases hc₄.lt_or_gt with hc4_neg | hc4_pos
    · have := Real.pi_pos; have : 0 < c₃ ^ 2 / (4 * Real.pi ^ 2 * |c₄|) := by positivity
      have : c₃ ^ 2 / (4 * Real.pi * c₄) < 0 := div_neg_of_pos_of_neg (sq_pos_of_ne_zero hc₃)
        (mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos) hc4_neg); linarith
    · rw [abs_of_pos hc4_pos]; exact (div_lt_div_of_pos_left (sq_pos_of_ne_zero hc₃)
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) hc4_pos)
        (by nlinarith [Real.pi_gt_three, mul_pos Real.pi_pos hc4_pos])).ne
  refine ⟨⟨hre, hne⟩, fun hc4_pos v hlo hhi ↦ ?_⟩
  have hpml : 0 < pairMassLimit P c₃ c₄ := by
    rw [pairMassLimit_apply]; have := P.momentumScale_pos; have := P.quantumEnergyScale_pos
    positivity
  have hre_mono {v₁ v₂ : ℝ} (hv : v₁ < v₂) : P.quantumReynolds v₁ < P.quantumReynolds v₂ := by
    rw [PipeMedium.quantumReynolds_def, PipeMedium.quantumReynolds_def]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hv P.hϱ₀)
      (pow_pos P.hRf 4)) P.hℏ
  have hpi_re : P.quantumReynolds (Real.pi * v_min) = criticalReynoldsRatio c₃ c₄ := by
    rw [show P.quantumReynolds (Real.pi * v_min) = Real.pi * P.quantumReynolds v_min from by
      rw [PipeMedium.quantumReynolds_def, PipeMedium.quantumReynolds_def]; ring,
      hre, correctedCriticalReynoldsRatio_def, criticalReynoldsRatio_def, abs_of_pos hc4_pos]
    have := Real.pi_pos.ne'; have := hc4_pos.ne'; field_simp
  exact ⟨by nlinarith [hv_min, hpml], by linarith [hre, hre_mono hlo],
    not_le_of_gt (by linarith [hpi_re, hre_mono hhi])⟩

/-- **Concrete `sampleMedium` counterexample to Erratum 3**: at the critical inflection point
`(κ₀_c, κ_c)` of `sampleMedium`, `0 < c₃`, `0 < c₄`, and `v := 2 v_min` satisfies the derived
pair threshold and corrected criterion while violating `\label{criterion}`. -/
theorem erratum_criterion_counterexample_on_sampleMedium :
    ∃ κ₀_c ∈ Set.Ioo (3 : ℝ) 12,
      let g := fun κ ↦
        dimensionlessEnergy sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 κ κ₀_c
      let κ_c := (paperStationaryCubic sampleMedium.ω
        sampleMedium.oscillatorCouplingSq 1 1 κ₀_c).realRoot2
      let c₃ := iteratedDeriv 3 g κ_c; let c₄ := iteratedDeriv 4 g κ_c
      iteratedDeriv 2 g κ_c = 0 ∧ 0 < c₃ ∧ 0 < c₄ ∧ ∃ v : ℝ, 0 < v ∧
        sampleMedium.ℏ / sampleMedium.R₀ < v * pairMassLimit sampleMedium c₃ c₄ ∧
        correctedCriticalReynoldsRatio c₃ c₄ < sampleMedium.quantumReynolds v ∧
        ¬ (criticalReynoldsRatio c₃ c₄ ≤ sampleMedium.quantumReynolds v) := by
  obtain ⟨κ₀_c, hκ₀, hdisc, hΔ₁⟩ := sampleMedium_exists_critical_kappa0.1
  set B := sampleMedium.oscillatorCouplingSq; set z := besselZero 1 ^ 2
  set D := (1 + B * ((1 : ℕ) + 1 / 2 : ℝ)) ^ 2
  have hω := sampleMedium.hω; have hB := sampleMedium.oscillatorCouplingSq_pos
  have hz : 0 < z := sq_pos_of_pos (besselZero_pos le_rfl)
  have hA : 0 < sampleMedium.ω * ((1 : ℕ) + 1 / 2 : ℝ) + B * z := by positivity
  have hD : 0 < D := by dsimp [D]; positivity
  rw [paperStationaryCubic_def] at hdisc hΔ₁
  obtain ⟨_, _, _, h2, h3⟩ :=
    inflection_upper_of_discr_eq_zero_of_deltaOne_pos (D := D) hB hD hz hdisc hΔ₁
  have h4 := fourthDeriv_energyModel_pos_of_upper_inflection hA hB hD hz (by linarith [hκ₀.1])
    hdisc hΔ₁
  set κ_c := (stationaryCubic _ B z κ₀_c).realRoot2
  set c₃ := iteratedDeriv 3 (energyModel _ B D z κ₀_c) κ_c
  set c₄ := iteratedDeriv 4 (energyModel _ B D z κ₀_c) κ_c
  have hpml_pos : 0 < pairMassLimit sampleMedium c₃ c₄ := by
    rw [pairMassLimit_apply]; have := sampleMedium.momentumScale_pos
    have := sampleMedium.quantumEnergyScale_pos; positivity
  set v_min := (sampleMedium.ℏ / sampleMedium.R₀) / pairMassLimit sampleMedium c₃ c₄
  have hvmin_pos : 0 < v_min := div_pos (div_pos sampleMedium.hℏ sampleMedium.hR₀) hpml_pos
  obtain ⟨_, hgap⟩ := erratum_criterion_pi_and_abs_discrepancy sampleMedium h3.ne' h4.ne'
    (div_mul_cancel₀ _ hpml_pos.ne')
  obtain ⟨hv1, hv2, hv3⟩ := hgap h4 (2 * v_min) (by linarith)
    (mul_lt_mul_of_pos_right (by linarith [Real.pi_gt_three]) hvmin_pos)
  refine ⟨κ₀_c, hκ₀, ?_⟩; dsimp only
  rw [paperStationaryCubic_def, show (fun κ ↦ dimensionlessEnergy sampleMedium.ω
    sampleMedium.oscillatorCouplingSq 1 1 κ κ₀_c) = energyModel _ B D z κ₀_c from
    funext fun κ ↦ dimensionlessEnergy_eq_energyModel _ _ 1 1 κ κ₀_c]
  exact ⟨h2, h3, h4, 2 * v_min, by positivity, hv1, hv2, hv3⟩

end QuantumReynoldsCriterion

/-! ### 4. Section 5: Multi-Vortex Space, Fock Space, Mass Tensor, Critical Reynolds Infimum -/

section ManyVortexSection

/-- `K`-vortex tensor-product Hilbert space `H_K = ⨂_{i < K} H₁` (line 704). -/
abbrev MultiVortexSpace (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (K : ℕ) : Type _ := ⨂[ℂ] _ : Fin K, H₁

/-- Linear isometric identification `H_2 ≃ₗᵢ[ℂ] H₁ ⊗[ℂ] H₁` for a vortex pair (line 574). -/
def multiVortexSpaceTwoIso (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] :
    MultiVortexSpace H₁ 2 ≃ₗᵢ[ℂ] (H₁ ⊗[ℂ] H₁) :=
  PiTensorProduct.finTwoIsometry ℂ (fun _ : Fin 2 ↦ H₁)

theorem multiVortexSpaceTwoIso_def (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] :
    multiVortexSpaceTwoIso H₁ = PiTensorProduct.finTwoIsometry ℂ (fun _ : Fin 2 ↦ H₁) := by rfl

@[simp] theorem multiVortexSpaceTwoIso_tprod (H₁ : Type*) [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] (ψ : Fin 2 → H₁) :
    multiVortexSpaceTwoIso H₁ (⨂ₜ[ℂ] i, ψ i) = ψ 0 ⊗ₜ[ℂ] ψ 1 := by
  rw [multiVortexSpaceTwoIso_def, PiTensorProduct.finTwoIsometry_tprod]

@[simp] theorem multiVortexSpaceTwoIso_symm_tmul (H₁ : Type*) [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] (ψ₀ ψ₁ : H₁) : (multiVortexSpaceTwoIso H₁).symm (ψ₀ ⊗ₜ[ℂ] ψ₁) =
      ⨂ₜ[ℂ] i, Fin.cases ψ₀ (Fin.cases ψ₁ finZeroElim) i := by
  rw [multiVortexSpaceTwoIso_def, PiTensorProduct.finTwoIsometry_symm_tmul]

/-- Non-interacting `K`-vortex Hamiltonian `H_v = ∑_k I ⊗ … ⊗ H(ω_k) ⊗ … ⊗ I` (line 707). -/
def multiVortexHamiltonian {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (K : ℕ) (H : Fin K → (H₁ →ₗ[ℂ] H₁)) : MultiVortexSpace H₁ K →ₗ[ℂ] MultiVortexSpace H₁ K :=
  ∑ k : Fin K, PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) k (H k))

theorem multiVortexHamiltonian_def {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (K : ℕ) (H : Fin K → (H₁ →ₗ[ℂ] H₁)) : multiVortexHamiltonian K H =
      ∑ k : Fin K, PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) k (H k)) := by
  rfl

@[simp] theorem multiVortexHamiltonian_tprod {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] (K : ℕ) (H : Fin K → (H₁ →ₗ[ℂ] H₁)) (ψ : Fin K → H₁) :
    multiVortexHamiltonian K H (⨂ₜ[ℂ] i, ψ i) =
      ∑ k : Fin K, ⨂ₜ[ℂ] i, if i = k then H k (ψ k) else ψ i := by
  rw [multiVortexHamiltonian_def, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiTensorProduct.map_tprod]; congr 1; funext i; by_cases hik : i = k <;> simp [hik]

/-- Additive total energy eigenvalue `∑ k, E k` on single-vortex eigenstates (lines 707–709). -/
theorem multiVortexHamiltonian_eigenvalue {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] (K : ℕ) (H : Fin K → (H₁ →ₗ[ℂ] H₁)) (ψ : Fin K → H₁)
    (E : Fin K → ℝ) (hH : ∀ k : Fin K, H k (ψ k) = (E k : ℂ) • ψ k) :
    multiVortexHamiltonian K H (⨂ₜ[ℂ] i, ψ i) =
      ((∑ k : Fin K, E k : ℝ) : ℂ) • ⨂ₜ[ℂ] i, ψ i := by
  rw [multiVortexHamiltonian_tprod]
  have hterm (k : Fin K) :
      (⨂ₜ[ℂ] i, if i = k then H k (ψ k) else ψ i) = (E k : ℂ) • ⨂ₜ[ℂ] i, ψ i := by
    rw [show (fun i : Fin K ↦ if i = k then H k (ψ k) else ψ i) =
      Function.update ψ k ((E k : ℂ) • ψ k) from funext fun i ↦ by
        by_cases hik : i = k <;> simp [hik, hH],
      (PiTensorProduct.tprod ℂ).map_update_smul ψ k (E k : ℂ) (ψ k), Function.update_eq_self,
      RingHom.id_apply]
  simp_rw [hterm, ← Finset.sum_smul, Complex.ofReal_sum]

/-- Symmetric Fock Hilbert space `ℌ = ⊕_{M=0}^∞ H_M` (`\label{Fock_sp}`, line 713). -/
abbrev MultiVortexFockSpace (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] :
    Type _ := lp (fun M : ℕ ↦ MultiVortexSpace H₁ M) 2

/-- Isometric embedding `MultiVortexSpace H₁ M →ₗᵢ[ℂ] MultiVortexFockSpace H₁`. -/
def fockSectorEmbed (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (M : ℕ) :
    MultiVortexSpace H₁ M →ₗᵢ[ℂ] MultiVortexFockSpace H₁ where
  toLinearMap := lp.lsingle 2 M; norm_map' ψ := lp.norm_single (by norm_num) M ψ

theorem fockSectorEmbed_def (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (M : ℕ) : (fockSectorEmbed H₁ M : MultiVortexSpace H₁ M → MultiVortexFockSpace H₁) =
      lp.single 2 M := by rfl

@[simp] theorem fockSectorEmbed_apply (H₁ : Type*) [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] (M : ℕ) (ψ : MultiVortexSpace H₁ M) :
    fockSectorEmbed H₁ M ψ = lp.single 2 M ψ := by rfl

/-- Mutual orthogonality of distinct `M`-vortex sectors in `MultiVortexFockSpace H₁`. -/
theorem inner_fockSectorEmbed_ne (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    {M₁ M₂ : ℕ} (hne : M₁ ≠ M₂) (ψ₁ : MultiVortexSpace H₁ M₁) (ψ₂ : MultiVortexSpace H₁ M₂) :
    ⟪fockSectorEmbed H₁ M₁ ψ₁, fockSectorEmbed H₁ M₂ ψ₂⟫_ℂ = 0 := by
  rw [fockSectorEmbed_apply, fockSectorEmbed_apply, lp.inner_single_left,
    lp.single_apply_ne 2 M₂ ψ₂ hne, inner_zero_right]

/-- Isometry on inner products within a fixed `M`-vortex sector of `MultiVortexFockSpace H₁`. -/
theorem inner_fockSectorEmbed_same (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (M : ℕ) (ψ₁ ψ₂ : MultiVortexSpace H₁ M) :
    ⟪fockSectorEmbed H₁ M ψ₁, fockSectorEmbed H₁ M ψ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ := by
  rw [fockSectorEmbed_apply, fockSectorEmbed_apply, lp.inner_single_left, lp.single_apply_self]

/-- Inverse effective mass tensor `M_eff⁻¹ = D²E(p)` (`Talalov_14_June_26.tex`, line 726). -/
def effectiveMassInvTensor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : F → ℝ) (p : F) : F →L[ℝ] F →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ E) p

theorem effectiveMassInvTensor_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : F → ℝ) (p : F) : effectiveMassInvTensor E p = fderiv ℝ (fderiv ℝ E) p := by rfl

@[simp] theorem effectiveMassInvTensor_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : F → ℝ) (p v w : F) :
    effectiveMassInvTensor E p v w = fderiv ℝ (fderiv ℝ E) p v w := by rfl

/-- Symmetry of `effectiveMassInvTensor` for any `C²` energy function `E`. -/
theorem effectiveMassInvTensor_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : F → ℝ} {p : F} (hE : ContDiffAt ℝ 2 E p) (v w : F) :
    effectiveMassInvTensor E p v w = effectiveMassInvTensor E p w v :=
  (hE.isSymmSndFDerivAt (by simp)).eq v w

/-- Directional reduction of `effectiveMassInvTensor` along a ray `t ↦ p + (t - t₀) • v`. -/
theorem effectiveMassInvTensor_line_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : F → ℝ} {p v : F} (hE : ContDiffAt ℝ 2 E p) (t₀ : ℝ) :
    effectiveMassInvTensor E p v v = effectiveMassInv (fun t : ℝ ↦ E (p + (t - t₀) • v)) t₀ := by
  let γ : ℝ → F := fun t ↦ (p - t₀ • v) + t • v
  have hγ (t : ℝ) : γ t = p + (t - t₀) • v := by dsimp only [γ]; rw [sub_smul]; abel
  have hγ0 : γ t₀ = p := by rw [hγ t₀, sub_self, zero_smul, add_zero]
  have hcomp := TauCeti.iteratedDeriv_two_comp (f := E) (γ := γ) (t := t₀)
    (by simpa only [hγ0] using hE)
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  rw [TauCeti.deriv_const_add_smul, TauCeti.iteratedDeriv_two_const_add_smul, Pi.zero_apply,
    map_zero, add_zero, hγ0, ← effectiveMassInvTensor_apply (v := v) (w := v),
    ← effectiveMassInv_def] at hcomp
  simpa only [Function.comp_def, hγ] using hcomp.symm

/-- Axial reduction of `effectiveMassInvTensor` along `e₂ = EuclideanSpace.single 2 1`
to `effectiveMassInv` of `p_z ↦ E(p_x, p_y, p_z)` (`Talalov_14_June_26.tex`, line 726). -/
theorem effectiveMassInvTensor_axial_eq {E : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hE : ContDiffAt ℝ 2 E p) :
    effectiveMassInvTensor E p (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) =
      effectiveMassInv (fun pz : ℝ ↦ E (WithLp.toLp 2 ![p 0, p 1, pz])) (p 2) := by
  rw [show (fun pz : ℝ ↦ E (WithLp.toLp 2 ![p 0, p 1, pz])) = fun pz : ℝ ↦
    E (p + (pz - p 2) • EuclideanSpace.single 2 (1 : ℝ)) from funext fun pz ↦ by
      congr 1; ext i; fin_cases i <;> simp [EuclideanSpace.single]]
  exact effectiveMassInvTensor_line_eq hE (p 2)

/-- Critical quantum Reynolds infimum `Re_q^c = inf_{ω; m ≥ 1, n} ℛ_q^c(ω; m, n)` (line 728),
defined abstractly as `sInf` over an arbitrary critical-Reynolds family `crit` and parameter domain
`Ω`. -/
def criticalReynoldsInf (crit : ℝ → ℕ → ℕ → ℝ) (Ω : Set ℝ) : ℝ :=
  sInf {r : ℝ | ∃ ω ∈ Ω, ∃ m n : ℕ, 1 ≤ m ∧ r = crit ω m n}

theorem criticalReynoldsInf_def (crit : ℝ → ℕ → ℕ → ℝ) (Ω : Set ℝ) : criticalReynoldsInf crit Ω =
    sInf {r : ℝ | ∃ ω ∈ Ω, ∃ m n : ℕ, 1 ≤ m ∧ r = crit ω m n} := by rfl

/-- Nonnegativity of `criticalReynoldsInf` for any nonnegative critical-Reynolds family. -/
theorem criticalReynoldsInf_nonneg (crit : ℝ → ℕ → ℕ → ℝ) (Ω : Set ℝ)
    (hcrit : ∀ ω ∈ Ω, ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, 0 ≤ crit ω m n) :
    0 ≤ criticalReynoldsInf crit Ω :=
  Real.sInf_nonneg fun _ ⟨ω, hω, m, n, hm, hr⟩ ↦ hr ▸ hcrit ω hω m hm n

/-- Upper bound `criticalReynoldsInf crit Ω ≤ crit ω m n` for a nonnegative family. -/
theorem criticalReynoldsInf_le (crit : ℝ → ℕ → ℕ → ℝ) {Ω : Set ℝ}
    (hcrit : ∀ ω ∈ Ω, ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, 0 ≤ crit ω m n)
    {ω : ℝ} (hω : ω ∈ Ω) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    criticalReynoldsInf crit Ω ≤ crit ω m n :=
  csInf_le ⟨0, fun _ ⟨ω', hω', m', n', hm', hr⟩ ↦ hr ▸ hcrit ω' hω' m' hm' n'⟩
    ⟨ω, hω, m, n, hm, rfl⟩

/-- Universal lower bound `b ≤ criticalReynoldsInf crit Ω` for a nonempty domain `Ω`. -/
theorem le_criticalReynoldsInf {crit : ℝ → ℕ → ℕ → ℝ} {Ω : Set ℝ} (hΩ : Ω.Nonempty)
    {b : ℝ} (hb : ∀ ω ∈ Ω, ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, b ≤ crit ω m n) :
    b ≤ criticalReynoldsInf crit Ω := by
  obtain ⟨ω₀, hω₀⟩ := hΩ
  exact le_csInf ⟨crit ω₀ 1 0, ω₀, hω₀, 1, 0, le_rfl, rfl⟩
    fun _ ⟨ω, hω, m, n, hm, hr⟩ ↦ hr ▸ hb ω hω m hm n

/-- Nonnegativity of `criticalReynoldsInf` instantiated with `correctedCriticalReynoldsRatio`
for any family of third/fourth derivatives `(c₃, c₄)` at critical points. -/
theorem criticalReynoldsInf_corrected_nonneg (c₃ c₄ : ℝ → ℕ → ℕ → ℝ) (Ω : Set ℝ) :
    0 ≤ criticalReynoldsInf (fun ω m n ↦ correctedCriticalReynoldsRatio (c₃ ω m n) (c₄ ω m n))
      Ω :=
  criticalReynoldsInf_nonneg _ Ω fun ω _ m _ n ↦ by
    rw [correctedCriticalReynoldsRatio_def]
    positivity

end ManyVortexSection

end Papers.arxiv_2606_15803
