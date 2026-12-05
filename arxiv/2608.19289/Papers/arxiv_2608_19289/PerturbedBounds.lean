module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania M. Demaria, Fernando D. Mazzone,
   "Existence of periodic solutions for Hamiltonian inclusion systems using Clarke duality",
   arXiv:2608.19289, https://arxiv.org/abs/2608.19289. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19289.AuxLemmas
public import Papers.arxiv_2608_19289.ClarkeDuality

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Perturbed Hamiltonian Growth Bounds and Action Coercivity (`arXiv:2608.19289`)

Step 1 of Theorem `teominimoacciondual` in Section 4 of `arXiv:2608.19289`, together with
reusable integrability, conjugate, periodic antiderivative, and Orlicz norm helpers shared across
the perturbed minimization and limit steps.

## Main declarations

* `Papers.arxiv_2608_19289.integrableOn_smul_of_delta2`
* `Papers.arxiv_2608_19289.integrableOn_hamiltonian_comp_of_bdd`
* `Papers.arxiv_2608_19289.perturbation_step1_bounds`

## Source correspondence

Corresponds to `SistHamiltoniano.tex` (`arXiv:2608.19289`),
Section 4 (, Theorem , Step 1, L512–560), proved under
standard Lean axioms.

## Formalization Notes

None.
-/

open Bornology Filter MeasureTheory Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2608_19289

public section

section IntegrabilityAndBoundsHelpers

/-- Under the anisotropic $\Delta_2$-condition on `φ`, `t ↦ φ (c • u t)` is `IntegrableOn`
`(0, T)` for any `u ∈ L^φ((0, T))` and any scalar `c : ℝ`. -/
theorem integrableOn_smul_of_delta2 {n : ℕ} {φ : PhaseSpace n → ℝ}
    [hφ : Fact (MeasureTheory.IsRealGFunction φ)]
    (hd2 : MeasureTheory.SatisfiesRealAnisoDelta2 φ) {T : ℝ}
    (u : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) φ
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))) (c : ℝ) :
    MeasureTheory.IntegrableOn (fun t ↦ φ (c • u t)) (Set.Ioo 0 T) := by
  obtain ⟨hu_meas, r, hr_pos, hmod⟩ :=
    (memAnisoOrlicz_iff_exists_anisoModular_lt_top hφ.out).1 (AnisoOrliczSpace.memAnisoOrlicz u)
  rw [anisoModular_apply] at hmod
  have hint_r : IntegrableOn (fun t ↦ φ (r⁻¹ • u t)) (Ioo 0 T) :=
    ⟨hφ.out.continuous.comp_aestronglyMeasurable (hu_meas.const_smul r⁻¹), by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (hφ.out.nonneg _)] using hmod⟩
  obtain ⟨K, _, M, _, hsmul⟩ := hd2.smul_le hφ.out (c * r)
  refine ((hint_r.const_mul K).add (integrableOn_const (C := M) (hs := by simp))).mono'
    (hφ.out.continuous.comp_aestronglyMeasurable (hu_meas.const_smul c))
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hφ.out.nonneg _),
    show c • u t = (c * r) • (r⁻¹ • u t) by rw [smul_smul]; congr 1; field_simp [hr_pos.ne']]
  exact hsmul (r⁻¹ • u t)

/-- Biconjugation for finite-valued $G$-functions `G` whose real conjugate `realGConj G` is also
a finite-valued $G$-function. -/
theorem realGConj_realGConj_eq {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG : IsRealGFunction G) (hG_conj : IsRealGFunction (realGConj G)) :
    realGConj (realGConj G) = G :=
  hG.realGConj_realGConj_of_superlinear
    (hG.gConj_ne_top_iff_superlinear.1 (gConj_ne_top_of_isRealGFunction_realGConj hG hG_conj))

/-- Measurability of `t ↦ H t (u t)` on `(0, T)` for a Carathéodory convex Hamiltonian `H` and
an `AEStronglyMeasurable` path `u`. -/
theorem aestronglyMeasurable_caratheodory_comp {T : ℝ} {n : ℕ}
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {u : ℝ → PhaseSpace n} (hu_meas : AEStronglyMeasurable u (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (fun t ↦ H t (u t)) (volume.restrict (Ioo 0 T)) := by
  let _ : MeasurableSpace (PhaseSpace n) := borel (PhaseSpace n)
  have _ : BorelSpace (PhaseSpace n) := ⟨rfl⟩
  rw [caratheodoryConvexHamiltonian_iff] at hH
  let u_m := hu_meas.mk u; have hu_sm := hu_meas.stronglyMeasurable_mk
  let sn := SimpleFunc.approxOn u_m hu_sm.measurable univ 0 (mem_univ 0)
  have hsn_meas : ∀ k : ℕ,
      AEStronglyMeasurable (fun t ↦ H t (sn k t)) (volume.restrict (Ioo 0 T)) := fun k ↦ by
    rw [show (fun t ↦ H t (sn k t)) =
        fun t ↦ ∑ y ∈ (sn k).range, (sn k ⁻¹' {y}).indicator (fun s ↦ H s y) t from by
      ext t; rw [Finset.sum_eq_single (sn k t)]
      · simp
      · intro y _ hy; simp [indicator_of_notMem, mem_preimage, mem_singleton_iff, Ne.symm hy]
      · exact fun hnot ↦ False.elim (hnot (SimpleFunc.mem_range_self (sn k) t))]
    exact (Finset.measurable_sum _ fun y _ ↦ (hH.1 y).indicator
      ((measurableSet_singleton y).preimage (sn k).measurable)).aestronglyMeasurable
  exact (aestronglyMeasurable_of_tendsto_ae atTop hsn_meas (hH.2.mono fun _ ht ↦
    ht.locallyLipschitz.continuous.continuousAt.tendsto.comp
      (SimpleFunc.tendsto_approxOn hu_sm.measurable (mem_univ 0) (by simp)))).congr
    (hu_meas.ae_eq_mk.mono fun _ ht ↦ by dsimp only; rw [ht])

/-- Simultaneous a.e. two-sided Hamiltonian bounds for all `y : PhaseSpace n`. -/
theorem ae_forall_hamiltonian_bounds {n : ℕ} {G : PhaseSpace n → ℝ}
    {T Lam : ℝ} {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    [hG : Fact (IsRealGFunction G)] [Fact (IsRealGFunction (realGConj G))]
    {ξ : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))}
    (hξ : HamiltonianLowerBound G T H ξ) {α : ℝ → ℝ} (hα : HamiltonianUpperBound G T H Lam α) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ y : PhaseSpace n, ⟪ξ t, y⟫_ℝ ≤ H t y ∧ H t y ≤ G (Lam • y) + α t := by
  let q := TopologicalSpace.denseSeq (PhaseSpace n)
  rw [caratheodoryConvexHamiltonian_iff] at hH
  rw [hamiltonianLowerBound_iff] at hξ; rw [hamiltonianUpperBound_iff] at hα
  filter_upwards [ae_all_iff.2 fun m ↦ (hξ (q m)).and (hα.2 (q m)), hH.2] with t ht_q ht_conv y
  obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.1
    ((TopologicalSpace.denseRange_denseSeq (PhaseSpace n)).closure_range ▸ mem_univ y)
  have hH_t := ht_conv.locallyLipschitz.continuous.continuousAt.tendsto.comp hs_lim
  refine ⟨le_of_tendsto_of_tendsto
      ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hs_lim) hH_t ?_,
    le_of_tendsto_of_tendsto hH_t (((hG.out.continuous.comp
      (continuous_const_smul Lam)).continuousAt.tendsto.comp hs_lim).add tendsto_const_nhds) ?_⟩
  · exact Eventually.of_forall fun k ↦ by
      obtain ⟨m, hm⟩ := hs_mem k
      simpa only [Function.comp_apply, id_eq, ← hm] using (ht_q m).1
  · exact Eventually.of_forall fun k ↦ by
      obtain ⟨m, hm⟩ := hs_mem k
      simpa only [Function.comp_apply, id_eq, ← hm] using (ht_q m).2

/-- If `H` is a Carathéodory convex Hamiltonian satisfying the lower and upper growth bounds and
`u : ℝ → PhaseSpace n` is measurable and a.e. bounded on `(0, T)`, then `t ↦ H t (u t)` is
`IntegrableOn` `(0, T)`. -/
theorem integrableOn_hamiltonian_comp_of_bdd {n : ℕ} {G : PhaseSpace n → ℝ}
    {T Lam : ℝ} {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    [hG : Fact (MeasureTheory.IsRealGFunction G)]
    [hG_conj : Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))]
    {ξ : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) (MeasureTheory.realGConj G)
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))}
    (hξ : HamiltonianLowerBound G T H ξ) {α : ℝ → ℝ} (hα : HamiltonianUpperBound G T H Lam α)
    {u : ℝ → PhaseSpace n}
    (hu_meas : MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    {R : ℝ} (hu_bdd : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)), ‖u t‖ ≤ R) :
    MeasureTheory.IntegrableOn (fun t ↦ H t (u t)) (Set.Ioo 0 T) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T); have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨B₀, hB₀⟩ := hG.out.bddAbove_closedBall (0 : PhaseSpace n) (|Lam| * max R 0)
  set B : ℝ := max B₀ 0
  refine (((integrable_const B).add (hamiltonianUpperBound_iff.1 hα).1.abs).add
      ((aniso_integrable ξ).norm.const_mul (max R 0))).mono'
    (aestronglyMeasurable_caratheodory_comp hH hu_meas) ?_
  filter_upwards [ae_forall_hamiltonian_bounds hH hξ hα, hu_bdd] with t ht_bd ht_u
  obtain ⟨hlow, hup⟩ := ht_bd (u t); have hu_le : ‖u t‖ ≤ max R 0 := ht_u.trans (le_max_left R 0)
  have hG_le : G (Lam • u t) ≤ B := (hB₀ ⟨Lam • u t, by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu_le (abs_nonneg Lam), rfl⟩).trans (le_max_left B₀ 0)
  have _ := hG.out.nonneg (Lam • u t)
  have hxi_le : -(max R 0 * ‖ξ t‖) ≤ ⟪ξ t, u t⟫_ℝ := by
    have := mul_le_mul_of_nonneg_left hu_le (norm_nonneg (ξ t))
    linarith [(abs_le.1 (abs_real_inner_le_norm (ξ t) (u t))).1, mul_comm (max R 0) ‖ξ t‖]
  simp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [abs_nonneg (α t), le_max_right B₀ 0],
    by linarith [le_abs_self (α t), mul_nonneg (le_max_right R 0) (norm_nonneg (ξ t))]⟩

private lemma intervalIntegral_eq_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (f : ℝ → E) : ∫ t in (0 : ℝ)..T, f t = ∫ t in Ioo 0 T, f t := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]

/-- Every element of `AnisoOrliczSpace` on `(0, T)` is `IntervalIntegrable` on `0..T`. -/
theorem intervalIntegrable_anisoOrlicz' {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 ≤ T)
    (g : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T))) :
    IntervalIntegrable (fun s ↦ g s) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 (aniso_integrable g)

/-- Integrability of `t ↦ ⟪g t, c⟫_ℝ` on `(0, T)` for `g ∈ L^φ((0, T))` and constant `c`. -/
theorem inner_const_integrable {n : ℕ} {φ : PhaseSpace n → ℝ} [Fact (IsRealGFunction φ)]
    {T : ℝ} (g : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T)))
    (c : PhaseSpace n) : Integrable (fun t ↦ ⟪g t, c⟫_ℝ) (volume.restrict (Ioo 0 T)) :=
  ((innerSL ℝ c).integrable_comp (aniso_integrable g)).congr
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [innerSL_apply_apply, real_inner_comm])

/-- Commutativity of Bochner integral on `(0, T)` with inner product against a constant vector. -/
theorem integral_inner_const {n : ℕ} {φ : PhaseSpace n → ℝ} [Fact (IsRealGFunction φ)]
    {T : ℝ} (g : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T)))
    (c : PhaseSpace n) : ∫ t in Ioo 0 T, ⟪g t, c⟫_ℝ = ⟪∫ t in Ioo 0 T, g t, c⟫_ℝ := by
  rw [show (fun t ↦ ⟪g t, c⟫_ℝ) = fun t ↦ (innerSL ℝ c) (g t) from
      funext fun _ ↦ real_inner_comm _ _,
    (innerSL ℝ c).integral_comp_comm (aniso_integrable g), innerSL_apply_apply, real_inner_comm]

/-- Fenchel–Young inequality `⟪x, y⟫ - H t x ≤ hamiltonianConj H t y` when `H⋆(t, y) ≠ ⊤`. -/
theorem inner_sub_le_hamiltonianConj {n : ℕ} {H : ℝ → PhaseSpace n → ℝ} {t : ℝ}
    {x y : PhaseSpace n} (hne : hamiltonianConjEReal H t y ≠ ⊤) :
    ⟪x, y⟫_ℝ - H t x ≤ hamiltonianConj H t y := by
  have h := TauCeti.sub_le_fenchelConjugate (innerₗ (PhaseSpace n)) (fun z ↦ (H t z : EReal)) x y
  rwa [innerₗ_apply_apply, ← gConj_apply, ← hamiltonianConjEReal_apply,
    ← coe_hamiltonianConj_of_ne_top hne, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h

/-- Constant function `c` bundled as an element of `AnisoOrliczSobolevPeriodic`. -/
noncomputable def constPeriodic' {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T) (c : PhaseSpace n) :
    AnisoOrliczSobolevPeriodic (PhaseSpace n) φ T :=
  ⟨{ toCont := ContinuousMap.const _ c, derivOrlicz := 0
     ftc := fun t ↦ by
       change c = c + ∫ s in (0 : ℝ)..(t : ℝ),
         (0 : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T))) s
       rw [intervalIntegral_eq_Ioo t.2.1,
         integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset
           (Ioo_subset_Ioo_right t.2.2) AnisoOrliczSpace.coeFn_zero), add_zero] },
    mem_anisoOrliczSobolevPeriodic_iff.2 (by
      rw [AnisoOrliczSobolev.apply_eq_toCont _ (left_mem_Icc.2 hT.le),
        AnisoOrliczSobolev.apply_eq_toCont _ (right_mem_Icc.2 hT.le)]; rfl)⟩

/-- Value of `constPeriodic'` on `[0, T]`. -/
theorem constPeriodic'_apply {n : ℕ} (φ : PhaseSpace n → ℝ) [Fact (IsRealGFunction φ)]
    {T : ℝ} (hT : 0 < T) (c : PhaseSpace n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (constPeriodic' φ hT c).1 t = c := by
  rw [AnisoOrliczSobolev.apply_eq_toCont _ ht]; rfl

/-- Weak Orlicz derivative of `constPeriodic'`. -/
@[simp] theorem constPeriodic'_derivOrlicz {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T) (c : PhaseSpace n) :
    (constPeriodic' φ hT c).1.derivOrlicz = 0 := by
  rfl

/-- Periodic antiderivative of a zero-mean function `g ∈ L^φ((0, T))` in `W^{1,φ}_T`. -/
noncomputable def antiderivPeriodic {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T)
    (g : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T)))
    (hg : ∫ t in Ioo 0 T, g t = 0) : AnisoOrliczSobolevPeriodic (PhaseSpace n) φ T :=
  ⟨{ toCont := ⟨fun t : Icc 0 T ↦ ∫ s in (0 : ℝ)..(t : ℝ), g s,
       (uIcc_of_le hT.le ▸ intervalIntegral.continuousOn_primitive_interval'
         (intervalIntegrable_anisoOrlicz' hT.le g) left_mem_uIcc).comp_continuous
         continuous_subtype_val fun t ↦ t.2⟩
     derivOrlicz := g
     ftc := fun t ↦ by
       change ∫ s in (0 : ℝ)..(t : ℝ), g s =
         (∫ s in (0 : ℝ)..(0 : ℝ), g s) + ∫ s in (0 : ℝ)..(t : ℝ), g s
       rw [intervalIntegral.integral_same, zero_add] },
    mem_anisoOrliczSobolevPeriodic_iff.2 (by
      rw [AnisoOrliczSobolev.apply_eq_toCont _ (left_mem_Icc.2 hT.le),
        AnisoOrliczSobolev.apply_eq_toCont _ (right_mem_Icc.2 hT.le)]
      change ∫ s in (0 : ℝ)..(0 : ℝ), g s = ∫ s in (0 : ℝ)..T, g s
      rw [intervalIntegral.integral_same, intervalIntegral_eq_Ioo hT.le, hg])⟩

/-- Value of `antiderivPeriodic` on `[0, T]`. -/
theorem antiderivPeriodic_apply {n : ℕ} (φ : PhaseSpace n → ℝ) [Fact (IsRealGFunction φ)]
    {T : ℝ} (hT : 0 < T) (g : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T)))
    (hg : ∫ t in Ioo 0 T, g t = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (antiderivPeriodic φ hT g hg).1 t = ∫ s in (0 : ℝ)..t, g s := by
  rw [AnisoOrliczSobolev.apply_eq_toCont _ ht]; rfl

/-- Weak Orlicz derivative of `antiderivPeriodic`. -/
@[simp] theorem antiderivPeriodic_derivOrlicz {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T)
    (g : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T)))
    (hg : ∫ t in Ioo 0 T, g t = 0) :
    (antiderivPeriodic φ hT g hg).1.derivOrlicz = g := by
  rfl

/-- Integral of `⟪v.derivOrlicz t, c⟫_ℝ` over `0..T` vanishes for periodic `v` and constant `c`. -/
theorem integral_inner_const_eq_zero {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T)
    (v : AnisoOrliczSobolevPeriodic (PhaseSpace n) φ T) (c : PhaseSpace n) :
    ∫ t in (0 : ℝ)..T, ⟪v.1.derivOrlicz t, c⟫_ℝ = 0 := by
  have hftc := v.1.ftc_apply (right_mem_Icc.2 hT.le)
  rw [mem_anisoOrliczSobolevPeriodic_iff.1 v.2] at hftc
  have h0 : ∫ t in Ioo 0 T, v.1.derivOrlicz t = 0 := by
    rw [← intervalIntegral_eq_Ioo hT.le]
    have hsub := congrArg (· - v.1 T) hftc
    rw [sub_self, add_sub_cancel_left] at hsub; exact hsub.symm
  rw [intervalIntegral_eq_Ioo hT.le, integral_inner_const, h0, inner_zero_left]

private lemma mul_intervalIntegral_sub_const {C T B : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) :
    C * ∫ t in (0 : ℝ)..T, f t - B = C * (∫ t in (0 : ℝ)..T, f t) - C * T * B := by
  rw [intervalIntegral.integral_sub hf intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Luxemburg norm bound on `v.derivOrlicz` from a modular integral bound on `φ (T • v')`. -/
theorem norm_deriv_le_of_integral_le {n : ℕ} {φ : PhaseSpace n → ℝ}
    [hφ : Fact (IsRealGFunction φ)] (hd2 : SatisfiesRealAnisoDelta2 φ) {T M : ℝ} (hT : 0 < T)
    (v : AnisoOrliczSobolevPeriodic (PhaseSpace n) φ T)
    (hv : ∫ t in (0 : ℝ)..T, φ (T • v.1.derivOrlicz t) ≤ M) :
    ‖v.1.derivOrlicz‖ ≤ T⁻¹ * (M + 1) := by
  have hnorm_T := (anisoLuxemburgNorm_le_integral_add_one hφ.out
    ((AnisoOrliczSpace.aestronglyMeasurable v.1.derivOrlicz).const_smul T)
    (integrableOn_smul_of_delta2 hd2 v.1.derivOrlicz T)).2
  rw [anisoLuxemburgNorm_smul hφ.out, abs_of_pos hT, ← AnisoOrliczSpace.norm_def] at hnorm_T
  simp only [Pi.smul_apply] at hnorm_T; rw [intervalIntegral_eq_Ioo hT.le] at hv
  rw [← div_eq_inv_mul, le_div_iff₀ hT, mul_comm]; exact hnorm_T.trans (by linarith)

/-- $L^1((0, T))$ norm bound on `d ∈ L^φ((0, T))` from a linear growth bound `c₅ * ‖x‖ ≤ φ x + 1`
and an Orlicz norm bound `‖d‖ ≤ M`. -/
theorem integral_norm_le_of_c_norm_le {n : ℕ} {φ : PhaseSpace n → ℝ}
    [hφ : Fact (IsRealGFunction φ)] {T c₅ M : ℝ} (hT : 0 < T) (hc₅ : 0 < c₅)
    (hP5 : ∀ x : PhaseSpace n, c₅ * ‖x‖ ≤ φ x + 1)
    (d : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T))) (hd : ‖d‖ ≤ M) :
    ∫ t in Ioo 0 T, ‖d t‖ ≤ c₅⁻¹ * (1 + T) * M := by
  let μ := volume.restrict (Ioo 0 T)
  rcases eq_or_ne ‖d‖ 0 with h0 | hne
  · rw [integral_eq_zero_of_ae ((AnisoOrliczSpace.eq_zero_iff_ae_eq_zero.1
      (norm_eq_zero.1 h0)).mono fun _ ht ↦ by simp [ht])]
    have hM_nn : 0 ≤ M := (norm_nonneg d).trans hd; positivity
  · have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
    have hpt : ∀ t : ℝ, ‖d t‖ ≤ (‖d‖ / c₅) * (φ (‖d‖⁻¹ • d t) + 1) := fun t ↦ by
      have h5 := mul_le_mul_of_nonneg_left (hP5 (‖d‖⁻¹ • d t)) hpos.le
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)] at h5
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₅]
      linarith [show ‖d‖ * (c₅ * (‖d‖⁻¹ * ‖d t‖)) = c₅ * ‖d t‖ by field_simp [hpos.ne']]
    have hmod :=
      anisoModular_div_anisoLuxemburgNorm_le_one hφ.out (AnisoOrliczSpace.memAnisoOrlicz d) hne
    have hint_φ : Integrable (fun t ↦ φ (‖d‖⁻¹ • d t)) μ :=
      ⟨hφ.out.continuous.comp_aestronglyMeasurable
        ((AnisoOrliczSpace.aestronglyMeasurable d).const_smul ‖d‖⁻¹), by
        rw [HasFiniteIntegral, show (∫⁻ t, ‖φ (‖d‖⁻¹ • d t)‖ₑ ∂μ) =
            anisoModular φ (fun t ↦ ‖d‖⁻¹ • d t) μ from by
          rw [anisoModular_apply]
          exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (hφ.out.nonneg _)]
        exact hmod.trans_lt ENNReal.one_lt_top⟩
    have hφ_le : ∫ t, φ (‖d‖⁻¹ • d t) ∂μ ≤ 1 := by
      rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ofReal_integral_eq_lintegral_ofReal hint_φ
        (Eventually.of_forall fun _ ↦ hφ.out.nonneg _), ENNReal.ofReal_one, ← anisoModular_apply]
      exact hmod
    have hm := integral_mono (aniso_integrable d).norm
      ((hint_φ.add (integrable_const (1 : ℝ))).const_mul _) hpt
    have hadd := integral_add hint_φ (integrable_const (1 : ℝ))
    rw [integral_const_mul] at hm; simp only [Pi.add_apply] at hm hadd
    rw [integral_const, smul_eq_mul, mul_one,
      show μ.real univ = T by simp [μ, Measure.real, hT.le]] at hadd
    dsimp only [μ] at hadd hφ_le; rw [hadd] at hm
    have hle : (∫ t in Ioo 0 T, φ (‖d‖⁻¹ • d t)) + T ≤ 1 + T := by linarith
    exact (hm.trans (mul_le_mul_of_nonneg_left hle (by positivity))).trans
      (by rw [show (‖d‖ / c₅) * (1 + T) = c₅⁻¹ * (1 + T) * ‖d‖ by ring]; gcongr)

/-- Embeds an `L^∞((0, T))` function into the Orlicz finite submodule `E^φ`. -/
theorem exists_finiteSubmodule_of_memLp_top {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (IsRealGFunction φ)] {T : ℝ} {f : ℝ → PhaseSpace n}
    (hf : MemLp f ∞ (volume.restrict (Ioo 0 T))) :
    ∃ g ∈ anisoOrliczFiniteSubmodule (PhaseSpace n) φ (volume.restrict (Ioo 0 T)),
      (g : ℝ → PhaseSpace n) =ᵐ[volume.restrict (Ioo 0 T)] f := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have hm := memAnisoOrlicz_of_memLp_top (φ := φ) hf
  exact ⟨hm.toAnisoOrliczSpace f, mem_anisoOrliczFiniteSubmodule_of_memLp_top
    (hf.ae_eq (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace hm).symm),
    AnisoOrliczSpace.coeFn_toAnisoOrliczSpace hm⟩

/-- Realizes a measurable set indicator `s.indicator (fun _ ↦ y)` in the finite submodule `E^G`. -/
theorem indicatorConst_mem_E {n : ℕ} (G : PhaseSpace n → ℝ) [Fact (IsRealGFunction G)]
    {T : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (y : PhaseSpace n) :
    ∃ g ∈ anisoOrliczFiniteSubmodule (PhaseSpace n) G (volume.restrict (Ioo 0 T)),
      (g : ℝ → PhaseSpace n) =ᵐ[volume.restrict (Ioo 0 T)] s.indicator fun _ ↦ y :=
  exists_finiteSubmodule_of_memLp_top G ((memLp_top_const y).indicator hs.nullMeasurableSet)

/-- Two-sided growth bounds for the perturbed Hamiltonian $\mathcal{H}_\epsilon$ and its conjugate
$\mathcal{H}_\epsilon^\star$ for `eps ∈ Ioo 0 (r * Lam)`. -/
theorem perturbed_bounds_of_eps {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG_conj_delta2 : SatisfiesRealAnisoDelta2 (realGConj G))
    [hG : Fact (IsRealGFunction G)] [hG_conj : Fact (IsRealGFunction (realGConj G))]
    {T Lam r eps : ℝ} (hLam_pos : 0 < Lam)
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {ξ : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))}
    (hξ : HamiltonianLowerBound G T H ξ) {α : ℝ → ℝ} (hα : HamiltonianUpperBound G T H Lam α)
    (hr : r ∈ Ioo 0 1) (heps : eps ∈ Ioo 0 (r * Lam)) :
    0 < (1 - r) * eps ∧ (1 - r) * eps < (1 + r) * Lam ∧
      CaratheodoryConvexHamiltonian T n (perturbedHamiltonian G eps H) ∧
      IntegrableOn (fun t ↦ realGConj G ((r * eps)⁻¹ • ξ t)) (Ioo 0 T) ∧
      (∀ y : PhaseSpace n, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        G (((1 - r) * eps) • y) - realGConj G ((r * eps)⁻¹ • ξ t) ≤
          perturbedHamiltonian G eps H t y ∧
        perturbedHamiltonian G eps H t y ≤ G (((1 + r) * Lam) • y) + α t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        (∀ y : PhaseSpace n,
          hamiltonianConjEReal (perturbedHamiltonian G eps H) t y ≠ ⊤ ∧
          realGConj G (((1 + r) * Lam)⁻¹ • y) - α t ≤
            hamiltonianConj (perturbedHamiltonian G eps H) t y ∧
          hamiltonianConj (perturbedHamiltonian G eps H) t y ≤
            realGConj G (((1 - r) * eps)⁻¹ • y) + realGConj G ((r * eps)⁻¹ • ξ t)) ∧
        ConvexOn ℝ univ (hamiltonianConj (perturbedHamiltonian G eps H) t)) := by
  have hlam'_pos : 0 < (1 - r) * eps := mul_pos (sub_pos.2 hr.2) heps.1
  have hLam'_pos : 0 < (1 + r) * Lam := mul_pos (by linarith [hr.1]) hLam_pos
  have hlam'_lt : (1 - r) * eps < (1 + r) * Lam := mul_lt_mul (by linarith [hr.1])
    (heps.2.trans (mul_lt_of_lt_one_left hLam_pos hr.2)).le heps.1 (by linarith [hr.1])
  have hH_eps : CaratheodoryConvexHamiltonian T n (perturbedHamiltonian G eps H) := by
    rw [caratheodoryConvexHamiltonian_iff] at hH ⊢
    have heq : ∀ t, perturbedHamiltonian G eps H t = fun y ↦ H t y + G (eps • y) :=
      fun t ↦ funext (perturbedHamiltonian_apply G eps H t)
    exact ⟨fun y ↦ (by simp_rw [heq]; exact (hH.1 y).add measurable_const), hH.2.mono fun t ht ↦
      heq t ▸ ht.add (hG.out.convexOn.comp_linearMap (LinearMap.lsmul ℝ (PhaseSpace n) eps))⟩
  have hG_fin := gConj_ne_top_of_isRealGFunction_realGConj hG.out hG_conj.out
  have hreps_pos : 0 < r * eps := mul_pos hr.1 heps.1
  rw [hamiltonianLowerBound_iff] at hξ; rw [hamiltonianUpperBound_iff] at hα
  have hpt_bd : ∀ y : PhaseSpace n, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      G (((1 - r) * eps) • y) - realGConj G ((r * eps)⁻¹ • ξ t) ≤
        perturbedHamiltonian G eps H t y ∧
      perturbedHamiltonian G eps H t y ≤ G (((1 + r) * Lam) • y) + α t := fun y ↦ by
    filter_upwards [hξ y, hα.2 y] with t hlow hup
    refine ⟨?_, ?_⟩
    · have hfy := hG.out.inner_le_add_gConj ((-(r * eps)) • y) (hG_fin ((r * eps)⁻¹ • ξ t))
      rw [real_inner_smul_left, real_inner_smul_right, neg_mul, ← mul_assoc,
        mul_inv_cancel₀ hreps_pos.ne', one_mul, real_inner_comm, neg_smul, hG.out.map_neg] at hfy
      have hP1 := hG.out.smul_add_smul_le hlam'_pos.le hreps_pos.le y
      rw [show (1 - r) * eps + r * eps = eps by ring] at hP1
      rw [perturbedHamiltonian_apply]; linarith
    · have hrL_pos : 0 < r * Lam := mul_pos hr.1 hLam_pos
      have heps_le : eps / (r * Lam) ≤ 1 := (div_le_one hrL_pos).2 heps.2.le
      have hsmul1 : G (eps • y) ≤ G ((r * Lam) • y) := by
        rw [show eps • y = (eps / (r * Lam)) • ((r * Lam) • y) by
          rw [smul_smul, div_mul_cancel₀ _ hrL_pos.ne']]
        exact (hG.out.smul_le_of_le_one (div_nonneg heps.1.le hrL_pos.le) heps_le _).trans
          (mul_le_of_le_one_left (hG.out.nonneg _) heps_le)
      have hP1 := hG.out.smul_add_smul_le hLam_pos.le hrL_pos.le y
      rw [show Lam + r * Lam = (1 + r) * Lam by ring] at hP1
      rw [perturbedHamiltonian_apply]; linarith
  refine ⟨hlam'_pos, hlam'_lt, hH_eps, integrableOn_smul_of_delta2 hG_conj_delta2 ξ (r * eps)⁻¹,
    hpt_bd, (caratheodory_ae_forall_bound_of_forall_ae hH_eps
      (hG.out.continuous.comp (continuous_const_smul ((1 - r) * eps)))
      (hG.out.continuous.comp (continuous_const_smul ((1 + r) * Lam))) hpt_bd).mono fun t ht ↦ by
      obtain ⟨hb, hcvx⟩ := hamiltonianConj_two_sided_bound hG.out hG_conj.out hlam'_pos hLam'_pos
        (beta := fun s ↦ realGConj G ((r * eps)⁻¹ • ξ s)) (gamma := α)
        (fun x ↦ (ht x).1) (fun x ↦ (ht x).2)
      exact ⟨fun y ↦ ⟨hamiltonianConjEReal_ne_top_of_lower_bound hG.out hG_conj.out hlam'_pos
        (beta := fun s ↦ realGConj G ((r * eps)⁻¹ • ξ s)) (fun x ↦ (ht x).1) y,
        (hb y).1, (hb y).2⟩, hcvx⟩⟩

/-- Integrability of `t ↦ hamiltonianConj H_eps t (v' t)` on `(0, T)` from two-sided bounds on
`hamiltonianConj H_eps` and the $\Delta_2$-condition on `realGConj G`. -/
theorem integrableOn_perturbedConj_deriv {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG_conj_delta2 : SatisfiesRealAnisoDelta2 (realGConj G))
    [hG_conj : Fact (IsRealGFunction (realGConj G))]
    {T lam' Lam' : ℝ} {H_eps : ℝ → PhaseSpace n → ℝ}
    (hH_eps : CaratheodoryConvexHamiltonian T n H_eps)
    {beta α : ℝ → ℝ} (hbeta : IntegrableOn beta (Ioo 0 T)) (halpha : IntegrableOn α (Ioo 0 T))
    (hconj_bd : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ y : PhaseSpace n,
      realGConj G (Lam'⁻¹ • y) - α t ≤ hamiltonianConj H_eps t y ∧
      hamiltonianConj H_eps t y ≤ realGConj G (lam'⁻¹ • y) + beta t)
    (v' : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t ↦ hamiltonianConj H_eps t (v' t)) (Ioo 0 T) := by
  refine (((integrableOn_smul_of_delta2 hG_conj_delta2 v' lam'⁻¹).add hbeta.abs).add
      halpha.abs).mono' (hamiltonianConj_aestronglyMeasurable_comp hH_eps
      (AnisoOrliczSpace.aestronglyMeasurable v')) (hconj_bd.mono fun t ht ↦ ?_)
  obtain ⟨h1, h2⟩ := ht (v' t)
  have _ := hG_conj.out.nonneg (Lam'⁻¹ • v' t); have _ := hG_conj.out.nonneg (lam'⁻¹ • v' t)
  simp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [le_abs_self (α t), abs_nonneg (beta t)],
    by linarith [le_abs_self (beta t), abs_nonneg (α t)]⟩

/-- Splitting of `perturbedDualAction G T H eps v` into quadratic plus conjugate integral. -/
theorem perturbedDualAction_eq {n : ℕ} {G : PhaseSpace n → ℝ}
    {T : ℝ} (hT : 0 < T) [Fact (IsRealGFunction (realGConj G))]
    (H : ℝ → PhaseSpace n → ℝ) (eps : ℝ)
    (v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T)
    (hc : IntegrableOn
      (fun t ↦ hamiltonianConj (perturbedHamiltonian G eps H) t (v.1.derivOrlicz t)) (Ioo 0 T)) :
    perturbedDualAction G T H eps v =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ) +
        ∫ t in (0 : ℝ)..T,
          hamiltonianConj (perturbedHamiltonian G eps H) t (v.1.derivOrlicz t) := by
  rw [perturbedDualAction_apply, dualAction_apply, intervalIntegral.integral_add
      ((intervalIntegrable_inner_symplecticJ hT.le v.1.derivOrlicz v.1.continuous).const_mul _)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hc),
    intervalIntegral.integral_const_mul]

end IntegrabilityAndBoundsHelpers

section Step1Bounds

/-- **Step 1 of `teominimoacciondual`**: uniform-in-$\epsilon$ growth bounds on
$\mathcal{H}_\epsilon$, its conjugate $\mathcal{H}_\epsilon^\star$, and uniform coercivity of the
perturbed dual action $\chi_\epsilon$ for $\epsilon \in (0, r\Lambda)$. -/
theorem perturbation_step1_bounds {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG_conj_delta2 : MeasureTheory.SatisfiesRealAnisoDelta2 (MeasureTheory.realGConj G))
    [hG : Fact (MeasureTheory.IsRealGFunction G)]
    [hG_conj : Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))]
    {T Lam C₁ C₂ : ℝ} (hT : 0 < T)
    (hinec16 : ∀ v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
        (MeasureTheory.realGConj G) T,
      -(C₁ * ∫ t in (0 : ℝ)..T, MeasureTheory.realGConj G (T • v.1.derivOrlicz t)) - C₂ ≤
        ∫ t in (0 : ℝ)..T, ⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ)
    (hLam : T * max 1 (C₁ / 2) < Lam⁻¹)
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {ξ : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) (MeasureTheory.realGConj G)
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))}
    (hξ : HamiltonianLowerBound G T H ξ) {α : ℝ → ℝ} (hα : HamiltonianUpperBound G T H Lam α) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C_chi > (0 : ℝ), ∃ B_chi : ℝ,
      0 < Lam ∧ (1 + r) * T * max 1 (C₁ / 2) < Lam⁻¹ ∧ T * (1 + r) * Lam < 1 ∧
      ∀ eps ∈ Set.Ioo (0 : ℝ) (r * Lam),
        0 < (1 - r) * eps ∧ (1 - r) * eps < (1 + r) * Lam ∧
        CaratheodoryConvexHamiltonian T n (perturbedHamiltonian G eps H) ∧
        MeasureTheory.IntegrableOn
          (fun t ↦ MeasureTheory.realGConj G ((r * eps)⁻¹ • ξ t)) (Set.Ioo 0 T) ∧
        (∀ y : PhaseSpace n, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
          G (((1 - r) * eps) • y) - MeasureTheory.realGConj G ((r * eps)⁻¹ • ξ t) ≤
            perturbedHamiltonian G eps H t y ∧
          perturbedHamiltonian G eps H t y ≤ G (((1 + r) * Lam) • y) + α t) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
          (∀ y : PhaseSpace n,
            hamiltonianConjEReal (perturbedHamiltonian G eps H) t y ≠ ⊤ ∧
            MeasureTheory.realGConj G (((1 + r) * Lam)⁻¹ • y) - α t ≤
              hamiltonianConj (perturbedHamiltonian G eps H) t y ∧
            hamiltonianConj (perturbedHamiltonian G eps H) t y ≤
              MeasureTheory.realGConj G (((1 - r) * eps)⁻¹ • y) +
                MeasureTheory.realGConj G ((r * eps)⁻¹ • ξ t)) ∧
          ConvexOn ℝ Set.univ (hamiltonianConj (perturbedHamiltonian G eps H) t)) ∧
        ∀ v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
            (MeasureTheory.realGConj G) T,
          C_chi * ∫ t in (0 : ℝ)..T, MeasureTheory.realGConj G (T • v.1.derivOrlicz t) -
              B_chi ≤
            perturbedDualAction G T H eps v := by
  set a : ℝ := T * max 1 (C₁ / 2)
  have ha_pos : 0 < a := mul_pos hT (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  have hLam_pos : 0 < Lam := inv_pos.1 (ha_pos.trans hLam)
  set r : ℝ := min (1 / 2 : ℝ) ((Lam⁻¹ / a - 1) / 2)
  have hratio : 1 < Lam⁻¹ / a := (one_lt_div ha_pos).2 hLam
  have hr_mem : r ∈ Ioo 0 1 :=
    ⟨lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num)⟩
  have h1r_a_lt : (1 + r) * T * max 1 (C₁ / 2) < Lam⁻¹ := by
    have hr_le : r ≤ (Lam⁻¹ / a - 1) / 2 := min_le_right _ _
    simpa [a, mul_assoc] using (lt_div_iff₀ ha_pos).1 (by linarith : 1 + r < Lam⁻¹ / a)
  have hTLam_lt : T * (1 + r) * Lam < 1 := by
    have h1 : T * (1 + r) ≤ (1 + r) * T * max 1 (C₁ / 2) :=
      (mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) (C₁ / 2))
        (by have := hr_mem.1; positivity)).trans_eq' (by ring)
    exact (mul_lt_mul_of_pos_right (h1.trans_lt h1r_a_lt) hLam_pos).trans_eq
      (inv_mul_cancel₀ hLam_pos.ne')
  have hTLam_pos : 0 < T * (1 + r) * Lam := by have := hr_mem.1; positivity
  set C_chi : ℝ := (T * (1 + r) * Lam)⁻¹ - C₁ / 2
  have hC_chi_pos : 0 < C_chi := by
    have hC1_le : (1 + r) * T * (C₁ / 2) ≤ (1 + r) * T * max 1 (C₁ / 2) :=
      mul_le_mul_of_nonneg_left (le_max_right 1 _) (by have := hr_mem.1; positivity)
    have hmul : (C₁ / 2) * (T * (1 + r) * Lam) < 1 := by
      rw [show (C₁ / 2) * (T * (1 + r) * Lam) = ((1 + r) * T * (C₁ / 2)) * Lam by ring]
      exact (mul_lt_mul_of_pos_right (hC1_le.trans_lt h1r_a_lt) hLam_pos).trans_eq
        (inv_mul_cancel₀ hLam_pos.ne')
    dsimp only [C_chi]; rw [← one_div, sub_pos, lt_div_iff₀ hTLam_pos]; exact hmul
  set B_chi : ℝ := (C₂ / 2 + ∫ t in (0 : ℝ)..T, α t) / (C_chi * T)
  have hα_int : IntegrableOn α (Ioo 0 T) := (hamiltonianUpperBound_iff.1 hα).1
  refine ⟨r, hr_mem, C_chi, hC_chi_pos, B_chi, hLam_pos, h1r_a_lt, hTLam_lt, fun eps heps ↦ ?_⟩
  obtain ⟨hlam'_pos, hlam'_lt, hH_eps, hint_xi, hpt_bd, hae_conj⟩ :=
    perturbed_bounds_of_eps hG_conj_delta2 hLam_pos hH hξ hα hr_mem heps
  refine ⟨hlam'_pos, hlam'_lt, hH_eps, hint_xi, hpt_bd, hae_conj, fun v ↦ ?_⟩
  have hint_conj := integrableOn_perturbedConj_deriv hG_conj_delta2 hH_eps hint_xi hα_int
    (hae_conj.mono fun t ht y ↦ ⟨(ht.1 y).2.1, (ht.1 y).2.2⟩) v.1.derivOrlicz
  have hint_T := integrableOn_smul_of_delta2 hG_conj_delta2 v.1.derivOrlicz T
  have hint_Lam' := integrableOn_smul_of_delta2 hG_conj_delta2 v.1.derivOrlicz ((1 + r) * Lam)⁻¹
  have hscale : (T * (1 + r) * Lam)⁻¹ * ∫ t in Ioo 0 T, realGConj G (T • v.1.derivOrlicz t) ≤
      ∫ t in Ioo 0 T, realGConj G (((1 + r) * Lam)⁻¹ • v.1.derivOrlicz t) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hint_T.const_mul _) hint_Lam' (Eventually.of_forall fun t ↦ ?_)
    have hpos : 0 < (1 + r) * Lam := by have := hr_mem.1; positivity
    have hle := hG_conj.out.smul_le_of_le_one hTLam_pos.le hTLam_lt.le
      (((1 + r) * Lam)⁻¹ • v.1.derivOrlicz t)
    rw [show (T * (1 + r) * Lam) • (((1 + r) * Lam)⁻¹ • v.1.derivOrlicz t) =
        T • v.1.derivOrlicz t by
      rw [smul_smul, mul_assoc T (1 + r) Lam, mul_assoc T, mul_inv_cancel₀ hpos.ne', mul_one]]
      at hle
    exact (inv_mul_le_iff₀ hTLam_pos).2 (by simpa [mul_comm] using hle)
  have hconj_lb : (∫ t in Ioo 0 T, realGConj G (((1 + r) * Lam)⁻¹ • v.1.derivOrlicz t)) -
        ∫ t in Ioo 0 T, α t ≤
      ∫ t in Ioo 0 T, hamiltonianConj (perturbedHamiltonian G eps H) t (v.1.derivOrlicz t) := by
    rw [← integral_sub hint_Lam' hα_int]
    exact integral_mono_ae (hint_Lam'.sub hα_int) hint_conj
      (hae_conj.mono fun t ht ↦ (ht.1 (v.1.derivOrlicz t)).2.1)
  have hq_lb := mul_le_mul_of_nonneg_left (hinec16 v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hB_eq : C_chi * T * B_chi = C₂ / 2 + ∫ t in (0 : ℝ)..T, α t := by
    dsimp only [B_chi]; field_simp [hC_chi_pos.ne', hT.ne']
  rw [mul_intervalIntegral_sub_const ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
    hint_T), hB_eq, perturbedDualAction_eq hT H eps v hint_conj]
  simp_rw [intervalIntegral_eq_Ioo hT.le] at hq_lb ⊢
  dsimp only [C_chi]; rw [sub_mul]; linarith

end Step1Bounds

end

end Papers.arxiv_2608_19289
