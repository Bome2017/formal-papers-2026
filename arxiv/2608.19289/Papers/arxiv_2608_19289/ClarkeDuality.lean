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

public import Papers.arxiv_2608_19289.DualActionSplit

import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Analysis.AnisotropicOrlicz.SymplecticSobolev
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Clarke Duality and Differentiability of the Dual Action (`arXiv:2608.19289`)

Differentiability (local Lipschitz continuity and Clarke subdifferential representation) of the
anisotropic Clarke dual action functional $\chi$ on the open $\lambda$-hull
$W^{1, G^\star}_T([0, T], \mathbb{R}^{2n}) \cap \{v : v' \in \Pi(E^{G^\star}, \lambda)\}$, and
existence of periodic Hamiltonian inclusion solutions $u \in W^{1, G}_T$ from critical points of
$\chi$ without assuming $G^\star \in \Delta_2$.

## Main declarations

* `Papers.arxiv_2608_19289.dualAction_locallyLipschitz_and_clarkeSubdiff_subset`
* `Papers.arxiv_2608_19289.clarke_duality_critical_point`
* `Papers.arxiv_2608_19289.teodifacciondual`

## Source correspondence

Corresponds to `SistHamiltoniano.tex` (`arXiv:2608.19289`),
Section 3 (, Theorem , L407–504), proved under standard
Lean axioms.

## Formalization Notes

None.
-/

open Bornology Filter MeasureTheory Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2608_19289

public section

section SubdifferentialIntegralRepresentation

private lemma realGConj_realGConj_eq {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG : IsRealGFunction G) (hG_conj : IsRealGFunction (realGConj G)) :
    realGConj (realGConj G) = G :=
  hG.realGConj_realGConj_of_superlinear
    (hG.gConj_ne_top_iff_superlinear.1 (gConj_ne_top_of_isRealGFunction_realGConj hG hG_conj))

private lemma intervalIntegrable_anisoOrlicz {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 ≤ T)
    (g : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T))) :
    IntervalIntegrable (fun s ↦ g s) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
  exact aniso_integrable g

private noncomputable def meanLM {n : ℕ} (φ : PhaseSpace n → ℝ) [Fact (IsRealGFunction φ)]
    (T : ℝ) :
    AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T)) →ₗ[ℝ] PhaseSpace n where
  toFun g := ∫ t in Ioo 0 T, g t
  map_add' g₁ g₂ := by
    rw [← integral_add (aniso_integrable g₁) (aniso_integrable g₂)]
    exact integral_congr_ae ((AnisoOrliczSpace.coeFn_add g₁ g₂).mono fun _ ht ↦ ht)
  map_smul' c g := by
    rw [RingHom.id_apply, ← integral_smul]
    exact integral_congr_ae ((AnisoOrliczSpace.coeFn_smul c g).mono fun _ ht ↦ ht)

private noncomputable def constPeriodic {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T) (c : PhaseSpace n) :
    AnisoOrliczSobolevPeriodic (PhaseSpace n) φ T :=
  ⟨{ toCont := ContinuousMap.const _ c
     derivOrlicz := 0
     ftc := fun t ↦ by
       have hint0 : ∫ s in (0 : ℝ)..(t : ℝ),
           (0 : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T))) s = 0 := by
         rw [intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]
         exact integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset
           (Ioo_subset_Ioo_right t.2.2) AnisoOrliczSpace.coeFn_zero)
       change c = c + _; rw [hint0, add_zero] },
    mem_anisoOrliczSobolevPeriodic_iff.2 (by
      rw [AnisoOrliczSobolev.apply_eq_toCont _ (left_mem_Icc.2 hT.le),
        AnisoOrliczSobolev.apply_eq_toCont _ (right_mem_Icc.2 hT.le)]; rfl)⟩

private noncomputable def antiderivElem {n : ℕ} {φ : PhaseSpace n → ℝ} [Fact (IsRealGFunction φ)]
    {T : ℝ} (hT : 0 < T) (g : LinearMap.ker (meanLM (n := n) φ T)) :
    AnisoOrliczSobolevPeriodic (PhaseSpace n) φ T :=
  have hcont : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g.1 s) (Icc 0 T) :=
    uIcc_of_le hT.le ▸ intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_anisoOrlicz hT.le g.1) left_mem_uIcc
  ⟨{ toCont := ⟨fun t : Icc 0 T ↦ ∫ s in (0 : ℝ)..(t : ℝ), g.1 s,
       hcont.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
     derivOrlicz := g.1
     ftc := fun t ↦ by
       change ∫ s in (0 : ℝ)..(t : ℝ), g.1 s =
         (∫ s in (0 : ℝ)..(0 : ℝ), g.1 s) + ∫ s in (0 : ℝ)..(t : ℝ), g.1 s
       rw [intervalIntegral.integral_same, zero_add] },
    mem_anisoOrliczSobolevPeriodic_iff.2 (by
      rw [AnisoOrliczSobolev.apply_eq_toCont _ (left_mem_Icc.2 hT.le),
        AnisoOrliczSobolev.apply_eq_toCont _ (right_mem_Icc.2 hT.le)]
      change ∫ s in (0 : ℝ)..(0 : ℝ), g.1 s = ∫ s in (0 : ℝ)..T, g.1 s
      rw [intervalIntegral.integral_same, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo]
      exact (show meanLM φ T g.1 = 0 from g.2).symm)⟩

private lemma antiderivElem_apply {n : ℕ} {φ : PhaseSpace n → ℝ} [Fact (IsRealGFunction φ)]
    {T : ℝ} (hT : 0 < T) (g : LinearMap.ker (meanLM (n := n) φ T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (antiderivElem hT g).1 t = ∫ s in (0 : ℝ)..t, g.1 s :=
  AnisoOrliczSobolev.apply_eq_toCont _ ht

private noncomputable def antiderivLM {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T) :
    LinearMap.ker (meanLM (n := n) φ T) →ₗ[ℝ] AnisoOrliczSobolevPeriodic (PhaseSpace n) φ T where
  toFun := antiderivElem hT
  map_add' g₁ g₂ := by
    refine Subtype.ext (AnisoOrliczSobolev.ext (fun t ht ↦ ?_) ?_)
    · rw [Submodule.coe_add, AnisoOrliczSobolev.coeFn_add, Pi.add_apply,
        antiderivElem_apply hT _ ht, antiderivElem_apply hT _ ht, antiderivElem_apply hT _ ht]
      have hsub := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ ht)
      rw [← intervalIntegral.integral_add
        ((intervalIntegrable_anisoOrlicz hT.le g₁.1).mono_set hsub)
        ((intervalIntegrable_anisoOrlicz hT.le g₂.1).mono_set hsub)]
      exact intervalIntegral_congr_ae_Ioo ht.1
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
          (AnisoOrliczSpace.coeFn_add g₁.1 g₂.1))
    · rw [Submodule.coe_add, AnisoOrliczSobolev.derivOrlicz_add]; rfl
  map_smul' c g := by
    refine Subtype.ext (AnisoOrliczSobolev.ext (fun t ht ↦ ?_) ?_)
    · rw [Submodule.coe_smul, AnisoOrliczSobolev.coeFn_smul, Pi.smul_apply, RingHom.id_apply,
        antiderivElem_apply hT _ ht, antiderivElem_apply hT _ ht, ← intervalIntegral.integral_smul]
      exact intervalIntegral_congr_ae_Ioo ht.1
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
          (AnisoOrliczSpace.coeFn_smul c g.1))
    · rw [Submodule.coe_smul, AnisoOrliczSobolev.derivOrlicz_smul, RingHom.id_apply]; rfl

private lemma antiderivLM_apply {n : ℕ} {φ : PhaseSpace n → ℝ} [Fact (IsRealGFunction φ)]
    {T : ℝ} (hT : 0 < T) (g : LinearMap.ker (meanLM (n := n) φ T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (antiderivLM φ hT g).1 t = ∫ s in (0 : ℝ)..t, g.1 s :=
  antiderivElem_apply hT g ht

private lemma antiderivLM_deriv {n : ℕ} {φ : PhaseSpace n → ℝ} [Fact (IsRealGFunction φ)]
    {T : ℝ} (hT : 0 < T) (g : LinearMap.ker (meanLM (n := n) φ T)) :
    (antiderivLM φ hT g).1.derivOrlicz = g.1 := rfl

private lemma derivOrlicz_mem_ker_meanLM {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T)
    (h : AnisoOrliczSobolevPeriodic (PhaseSpace n) φ T) :
    h.1.derivOrlicz ∈ LinearMap.ker (meanLM (n := n) φ T) := by
  change ∫ t in Ioo 0 T, h.1.derivOrlicz t = 0
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
  have hftc := h.1.ftc_apply (right_mem_Icc.2 hT.le)
  rw [mem_anisoOrliczSobolevPeriodic_iff.1 h.2] at hftc
  have hsub := congrArg (· - h.1 T) hftc
  rw [sub_self, add_sub_cancel_left] at hsub
  exact hsub.symm

private lemma sub_constPeriodic_eq_antiderivLM {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T)
    (h : AnisoOrliczSobolevPeriodic (PhaseSpace n) φ T) :
    h - constPeriodic φ hT (h.1 0) =
      antiderivLM φ hT ⟨h.1.derivOrlicz, derivOrlicz_mem_ker_meanLM hT h⟩ := by
  refine Subtype.ext (AnisoOrliczSobolev.ext (fun t ht ↦ ?_) ?_)
  · rw [Submodule.coe_sub, AnisoOrliczSobolev.coeFn_sub, Pi.sub_apply, h.1.ftc_apply ht,
      AnisoOrliczSobolev.apply_eq_toCont (constPeriodic φ hT (h.1 0)).1 ht,
      antiderivLM_apply hT _ ht]
    change (h.1 0 + ∫ s in (0 : ℝ)..t, h.1.derivOrlicz s) - h.1 0 = _; abel
  · rw [Submodule.coe_sub, AnisoOrliczSobolev.derivOrlicz_sub, antiderivLM_deriv]
    dsimp [constPeriodic]; rw [sub_zero]

private lemma norm_indicatorConst_univ_le {n : ℕ} {φ : PhaseSpace n → ℝ}
    [hφ : Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T) :
    ∃ K > (0 : ℝ), ∀ c : PhaseSpace n,
      ‖AnisoOrliczSpace.indicatorConst (φ := φ) (μ := volume.restrict (Ioo 0 T))
        MeasurableSet.univ (by simp) c‖ ≤ K * ‖c‖ := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨B₀, hB₀⟩ := hφ.out.bddAbove_closedBall (0 : PhaseSpace n) 1
  set K : ℝ := T * max B₀ 0 + 1
  refine ⟨K, by positivity, fun c ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : AnisoOrliczSpace.indicatorConst (φ := φ) (μ := μ) MeasurableSet.univ
        (by simp) (0 : PhaseSpace n) = 0 := AnisoOrliczSpace.ext <| by
      filter_upwards [coeFn_indicatorConst_univ (φ := φ) (T := T) 0,
        AnisoOrliczSpace.coeFn_zero (φ := φ) (μ := μ)] with t h1 h2; rw [h1, h2]; rfl
    simp [h0]
  · have hcn_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
    set c₀ : PhaseSpace n := ‖c‖⁻¹ • c
    have hc₀_norm : ‖c₀‖ = 1 := by
      dsimp [c₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hcn_pos.le),
        inv_mul_cancel₀ hcn_pos.ne']
    let u₀ : AnisoOrliczSpace (PhaseSpace n) φ μ :=
      AnisoOrliczSpace.indicatorConst (φ := φ) (μ := μ) MeasurableSet.univ (by simp) c₀
    have hu₀_ae : (u₀ : ℝ → PhaseSpace n) =ᵐ[μ] fun _ ↦ c₀ :=
      coeFn_indicatorConst_univ (φ := φ) (T := T) c₀
    have hint_φ : Integrable (fun t ↦ φ (u₀ t)) μ :=
      (integrable_const (φ c₀)).congr (hu₀_ae.mono fun t ht ↦ by simp [ht])
    have hu₀_bd : ‖u₀‖ ≤ K := by
      rw [AnisoOrliczSpace.norm_def]
      refine (anisoLuxemburgNorm_le_integral_add_one hφ.out
        (AnisoOrliczSpace.aestronglyMeasurable u₀) hint_φ).2.trans ?_
      rw [integral_congr_ae (hu₀_ae.mono fun t (ht : (u₀ : ℝ → PhaseSpace n) t = c₀) ↦
          congrArg φ ht), integral_const, smul_eq_mul,
        show μ.real univ = T by simp [μ, Measure.real, hT.le]]
      have hφc₀ : φ c₀ ≤ max B₀ 0 :=
        (hB₀ ⟨c₀, by simpa [dist_zero_right] using hc₀_norm.le, rfl⟩).trans (le_max_left _ _)
      dsimp [K]; nlinarith
    have heq_sm : AnisoOrliczSpace.indicatorConst (φ := φ) (μ := μ) MeasurableSet.univ
        (by simp) c = ‖c‖ • u₀ := AnisoOrliczSpace.ext <| by
      filter_upwards [coeFn_indicatorConst_univ (φ := φ) (T := T) c,
        AnisoOrliczSpace.coeFn_smul ‖c‖ u₀, hu₀_ae] with t h1 h2 h3
      simp only [Pi.smul_apply] at h2
      rw [h1, h2, h3, show ‖c‖ • c₀ = c by
        dsimp [c₀]; rw [smul_smul, mul_inv_cancel₀ hcn_pos.ne', one_smul]]
    rw [heq_sm, norm_smul, Real.norm_of_nonneg hcn_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hu₀_bd hcn_pos.le

private lemma tendsto_integral_indicator_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {f : ℝ → E} (hf : Integrable f μ)
    {g : ℝ → ℝ} (hg : Measurable g) :
    Tendsto (fun k : ℕ ↦ ∫ t, {t | g t ≤ (k : ℝ)}.indicator f t ∂μ) atTop (𝓝 (∫ t, f t ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
    (fun k ↦ hf.aestronglyMeasurable.indicator (measurableSet_le hg measurable_const))
    hf.norm (fun k ↦ Eventually.of_forall fun t ↦ by by_cases ht : g t ≤ (k : ℝ) <;> simp [ht])
    (Eventually.of_forall fun t ↦ ?_)
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (g t)
  exact tendsto_atTop_of_eventually_const fun k hk ↦
    indicator_of_mem (hK₀.trans (Nat.cast_le.2 hk)) _

private lemma subdifferential_integral_rep_of_clarkeSubdiff {n : ℕ} {G : PhaseSpace n → ℝ}
    [hG : Fact (IsRealGFunction G)] [hG_conj : Fact (IsRealGFunction (realGConj G))]
    {T : ℝ} (hT : 0 < T) {H : ℝ → PhaseSpace n → ℝ}
    {v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T} {δ M_J : ℝ}
    (hδ : 0 < δ) (hM_J : 0 ≤ M_J)
    (hae_conv : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ConvexOn ℝ univ (hamiltonianConj H t))
    (hball : ∀ z ∈ ball v.1.derivOrlicz δ,
      IntegrableOn (fun t ↦ hamiltonianConj H t (z t)) (Ioo 0 T) ∧
      |∫ t in Ioo 0 T, hamiltonianConj H t (z t)| ≤ M_J)
    {η : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T →L[ℝ] ℝ}
    (hη : η ∈ clarkeSubdiff (dualAction G T H) v) :
    ∃ u : AnisoOrliczSpace (PhaseSpace n) G (volume.restrict (Ioo 0 T)),
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        u t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
          (fun y ↦ (hamiltonianConj H t y : EReal)) (v.1.derivOrlicz t)) ∧
      ∀ h : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
        η h = ∫ t in (0 : ℝ)..T,
          (⟪(1 / 2 : ℝ) • symplecticJ n (v.1.derivOrlicz t), h.1 t⟫_ℝ +
            ⟪-((1 / 2 : ℝ) • symplecticJ n (v.1 t)) + u t, h.1.derivOrlicz t⟫_ℝ) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let _ : MeasurableSpace (PhaseSpace n) := borel (PhaseSpace n)
  have _ : BorelSpace (PhaseSpace n) := ⟨rfl⟩
  let ζ : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T →L[ℝ] ℝ :=
    η - quadActionDeriv hT v
  have hζ_sub : ζ ∈ clarkeSubdiff (convAction G T H) v := by
    rw [← clarkeSubdiff_add_eq_of_hasStrictFDerivAt (hasStrictFDerivAt_quadAction hT v)]
    rwa [← clarkeSubdiff_congr_nhds (dualAction_eventuallyEq_quadAction_add_convAction hT hδ
      fun z hz ↦ (hball z hz).1)]
  obtain ⟨hJ_lip, _, hdir_le⟩ :=
    convAction_locallyLipschitz_and_clarkeDirDeriv_le hT v hδ hM_J hae_conv hball
  have hζ_le : ∀ h : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
      ζ h ≤ ∫ t in Ioo 0 T,
        TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t) (h.1.derivOrlicz t) :=
    fun h ↦ (EReal.coe_le_coe_iff.1 ((hζ_sub h).trans_eq
      (hJ_lip.coe_toReal_clarkeDirDeriv h).symm)).trans (hdir_le h)
  have hζ_const : ∀ c : PhaseSpace n, ζ (constPeriodic (realGConj G) hT c) = 0 := fun c ↦ by
    have hnonpos : ∀ c' : PhaseSpace n, ζ (constPeriodic (realGConj G) hT c') ≤ 0 := fun c' ↦ by
      have hae0 : (fun t ↦ TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t)
          ((constPeriodic (realGConj G) hT c').1.derivOrlicz t)) =ᵐ[μ] 0 :=
        AnisoOrliczSpace.coeFn_zero.mono fun t ht ↦ by
          change TauCeti.rightDirDeriv _ _ ((0 : AnisoOrliczSpace _ _ _) t) = 0
          rw [ht, Pi.zero_apply, TauCeti.rightDirDeriv_zero_right]
      exact (hζ_le _).trans_eq (integral_eq_zero_of_ae hae0)
    have hneg : constPeriodic (realGConj G) hT (-c) = -constPeriodic (realGConj G) hT c :=
      Subtype.ext (AnisoOrliczSobolev.ext (fun t ht ↦ by
        rw [Submodule.coe_neg, AnisoOrliczSobolev.coeFn_neg, Pi.neg_apply,
          AnisoOrliczSobolev.apply_eq_toCont _ ht, AnisoOrliczSobolev.apply_eq_toCont _ ht]; rfl)
        (by rw [Submodule.coe_neg, AnisoOrliczSobolev.derivOrlicz_neg]
            dsimp [constPeriodic]; rw [neg_zero]))
    have h1 := hnonpos c; have h2 := hnonpos (-c); rw [hneg, map_neg] at h2; linarith
  let E_fin := anisoOrliczFiniteSubmodule (PhaseSpace n) (realGConj G) μ
  let D_lin : Submodule ℝ E_fin :=
    LinearMap.ker ((meanLM (n := n) (realGConj G) T).comp E_fin.subtype)
  let f₀ : E_fin →ₗ.[ℝ] ℝ :=
    { domain := D_lin
      toFun :=
        { toFun := fun g ↦ ζ (antiderivLM (realGConj G) hT ⟨g.1.1, g.2⟩)
          map_add' := fun g₁ g₂ ↦ by
            rw [show (⟨(g₁ + g₂).1.1, (g₁ + g₂).2⟩ : LinearMap.ker (meanLM (realGConj G) T)) =
              ⟨g₁.1.1, g₁.2⟩ + ⟨g₂.1.1, g₂.2⟩ from rfl, map_add, map_add]
          map_smul' := fun c g ↦ by
            rw [show (⟨(c • g).1.1, (c • g).2⟩ : LinearMap.ker (meanLM (realGConj G) T)) =
              c • ⟨g.1.1, g.2⟩ from rfl, map_smul, map_smul, RingHom.id_apply] } }
  let p : E_fin → ℝ := fun g ↦
    ∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t) (g.1 t)
  have hp_hom : ∀ c : ℝ, 0 < c → ∀ g : E_fin, p (c • g) = c * p g := fun c hc g ↦ by
    change ∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t)
        ((c • g.1) t) = _
    rw [integral_congr_ae (rightDirDeriv_conj_smul_ae H v.1.derivOrlicz g.1 hc.le),
      integral_const_mul]
  have hp_add : ∀ g₁ g₂ : E_fin, p (g₁ + g₂) ≤ p g₁ + p g₂ := fun g₁ g₂ ↦
    integral_rightDirDeriv_conj_add_le hδ hae_conv hball g₁.1 g₂.1
  have hf₀_le : ∀ g : f₀.domain, f₀ g ≤ p g := fun g ↦
    (hζ_le (antiderivLM (realGConj G) hT ⟨g.1.1, g.2⟩)).trans_eq
      (by simp only [antiderivLM_deriv]; rfl)
  obtain ⟨Λ_lin, hΛ_ext, hΛ_le⟩ := exists_extension_of_le_sublinear f₀ p hp_hom hp_add hf₀_le
  have hΛ_bd : ∀ g : E_fin, ‖Λ_lin g‖ ≤ (4 * M_J / δ) * ‖g‖ := fun g ↦ by
    have hbd : ∀ g' : E_fin, Λ_lin g' ≤ (4 * M_J / δ) * ‖g'‖ := fun g' ↦
      (hΛ_le g').trans ((le_abs_self _).trans
        (rightDirDeriv_conjIntegral_bound hδ hae_conv hball g'.1).2)
    have hneg := hbd (-g); rw [map_neg, norm_neg] at hneg
    rw [Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith, hbd g⟩
  let Λ : StrongDual ℝ E_fin := Λ_lin.mkContinuous (4 * M_J / δ) hΛ_bd
  have hrr : realGConj (realGConj G) = G := realGConj_realGConj_eq hG.out hG_conj.out
  have _ : Fact (IsRealGFunction (realGConj (realGConj G))) := ⟨by rw [hrr]; exact hG.out⟩
  obtain ⟨u₀, _, hu₀_rep⟩ := exists_anisoOrlicz_realGConj_rep_strongDual_Ioo
    (φ := realGConj G) hG_conj.out Fact.out Λ
  have hu_mem : MemAnisoOrlicz G (u₀ : ℝ → PhaseSpace n) μ := by
    let fu₀ : ℝ → PhaseSpace n := u₀
    have h0 : MemAnisoOrlicz (realGConj (realGConj G)) fu₀ μ := AnisoOrliczSpace.memAnisoOrlicz u₀
    rwa [hrr] at h0
  let u : AnisoOrliczSpace (PhaseSpace n) G μ := hu_mem.toAnisoOrliczSpace u₀
  have hu_ae : (u : ℝ → PhaseSpace n) =ᵐ[μ] u₀ := AnisoOrliczSpace.coeFn_toAnisoOrliczSpace hu_mem
  have hu_rep : ∀ (g : AnisoOrliczSpace (PhaseSpace n) (realGConj G) μ) (hg : g ∈ E_fin),
      Λ ⟨g, hg⟩ = ∫ t in Ioo 0 T, ⟪u t, g t⟫_ℝ := fun g hg ↦ by
    rw [hu₀_rep g hg]
    exact integral_congr_ae (hu_ae.mono fun t (ht : (u : ℝ → PhaseSpace n) t = u₀ t) ↦
      by dsimp only; rw [ht])
  have hfin_G : ∀ y : PhaseSpace n, gConj (fun z ↦ (G z : EReal)) y ≠ ⊤ :=
    gConj_ne_top_of_isRealGFunction_realGConj hG.out hG_conj.out
  have hu_sub_y : ∀ y : PhaseSpace n, ∀ᵐ t ∂μ,
      ⟪u t, y⟫_ℝ ≤ TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t) y := fun y ↦ by
    let g_univ := AnisoOrliczSpace.indicatorConst (φ := realGConj G) (μ := μ)
      MeasurableSet.univ (by simp) y
    have hgu_ae := coeFn_indicatorConst_univ (φ := realGConj G) (T := T) y
    have hint_dir : Integrable (fun t ↦ TauCeti.rightDirDeriv (hamiltonianConj H t)
        (v.1.derivOrlicz t) y) μ :=
      (rightDirDeriv_conjIntegral_bound hδ hae_conv hball g_univ).1.congr
        (hgu_ae.mono fun t (ht : (g_univ : ℝ → PhaseSpace n) t = y) ↦ by dsimp only; rw [ht])
    have hint_u : Integrable (fun t ↦ ⟪u t, y⟫_ℝ) μ :=
      (AnisoOrliczSpace.integrable_inner hfin_G u g_univ).congr
        (hgu_ae.mono fun t (ht : (g_univ : ℝ → PhaseSpace n) t = y) ↦ by dsimp only; rw [ht])
    refine (ae_nonneg_of_forall_setIntegral_nonneg (hint_dir.sub hint_u) fun s hs _ ↦ ?_).mono
      fun t ht ↦ sub_nonneg.1 ht
    let g_s := AnisoOrliczSpace.indicatorConst (φ := realGConj G) (μ := μ) hs (by simp) y
    have hgs_ae : (g_s : ℝ → PhaseSpace n) =ᵐ[μ] s.indicator fun _ ↦ y :=
      AnisoOrliczSpace.coeFn_indicatorConst hs (by simp) y
    have hgs_E : g_s ∈ E_fin := mem_anisoOrliczFiniteSubmodule_of_memLp_top
      (((memLp_top_const y).indicator hs.nullMeasurableSet).ae_eq hgs_ae.symm)
    have hΛ_ineq := hΛ_le ⟨g_s, hgs_E⟩
    change Λ ⟨g_s, hgs_E⟩ ≤ ∫ t in Ioo 0 T,
      TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t) (g_s t) at hΛ_ineq
    rw [hu_rep g_s hgs_E] at hΛ_ineq
    have h1 : ∫ t in Ioo 0 T, ⟪u t, g_s t⟫_ℝ = ∫ t in s, ⟪u t, y⟫_ℝ ∂μ := by
      rw [← integral_indicator hs]
      exact integral_congr_ae (hgs_ae.mono fun t (ht : (g_s : ℝ → PhaseSpace n) t =
        s.indicator (fun _ ↦ y) t) ↦ by dsimp only; rw [ht]; by_cases hts : t ∈ s <;> simp [hts])
    have h2 : ∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t)
          (v.1.derivOrlicz t) (g_s t) =
        ∫ t in s, TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t) y ∂μ := by
      rw [← integral_indicator hs]
      exact integral_congr_ae (hgs_ae.mono fun t (ht : (g_s : ℝ → PhaseSpace n) t =
        s.indicator (fun _ ↦ y) t) ↦ by
          dsimp only; rw [ht]
          by_cases hts : t ∈ s <;> simp [hts, TauCeti.rightDirDeriv_zero_right])
    rw [h1, h2] at hΛ_ineq
    change 0 ≤ ∫ t in s, (TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t) y -
      ⟪u t, y⟫_ℝ) ∂μ
    rw [integral_sub hint_dir.integrableOn hint_u.integrableOn]; linarith
  have hu_sub : ∀ᵐ t ∂μ, u t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
      (fun y ↦ (hamiltonianConj H t y : EReal)) (v.1.derivOrlicz t) := by
    let q : ℕ → PhaseSpace n := TopologicalSpace.denseSeq (PhaseSpace n)
    have hq_dense : DenseRange q := TopologicalSpace.denseRange_denseSeq (PhaseSpace n)
    filter_upwards [hae_conv, ae_all_iff.2 fun m ↦ hu_sub_y (q m)] with t ht_conv ht_q
    rw [mem_subdifferential_iff_forall_le_rightDirDeriv ht_conv]
    have hcont_dir :
        Continuous (TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t)) := by
      rw [show TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t) =
          TauCeti.rightDirDerivOn (hamiltonianConj H t) univ (v.1.derivOrlicz t) from
        funext fun w ↦ (TauCeti.rightDirDerivOn_univ _ _ _).symm]
      exact TauCeti.continuous_rightDirDerivOn ht_conv (by simp)
        ht_conv.locallyLipschitz.continuous.continuousAt
    intro y
    obtain ⟨s, hs_mem, hs_lim⟩ :=
      mem_closure_iff_seq_limit.1 (hq_dense.closure_range ▸ mem_univ y)
    exact le_of_tendsto_of_tendsto ((continuous_const.inner continuous_id).continuousAt.tendsto.comp
      hs_lim) (hcont_dir.continuousAt.tendsto.comp hs_lim) (Eventually.of_forall fun k ↦
        let ⟨m, hm⟩ := hs_mem k; by simpa only [Function.comp_apply, id_eq, ← hm] using ht_q m)
  obtain ⟨K_ind, _, hK_ind⟩ := norm_indicatorConst_univ_le (φ := realGConj G) hT
  have hζ_le_ker : ∀ g : LinearMap.ker (meanLM (realGConj G) T),
      ζ (antiderivLM (realGConj G) hT g) ≤ ∫ t in Ioo 0 T, ⟪u t, g.1 t⟫_ℝ := fun g ↦ by
    let g_fun : ℝ → PhaseSpace n := (AnisoOrliczSpace.aestronglyMeasurable g.1).mk g.1
    have hg_meas : StronglyMeasurable g_fun :=
      (AnisoOrliczSpace.aestronglyMeasurable g.1).stronglyMeasurable_mk
    have hg_ae : (g.1 : ℝ → PhaseSpace n) =ᵐ[μ] g_fun :=
      (AnisoOrliczSpace.aestronglyMeasurable g.1).ae_eq_mk
    let S : ℕ → Set ℝ := fun k ↦ {t : ℝ | ‖g_fun t‖ ≤ (k : ℝ)}
    have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
      measurableSet_le hg_meas.measurable.norm measurable_const
    let g_k_fun : ℕ → ℝ → PhaseSpace n := fun k ↦ (S k).indicator g_fun
    have hgk_meas : ∀ k, StronglyMeasurable (g_k_fun k) := fun k ↦ hg_meas.indicator (hS_meas k)
    have hgk_bdd : ∀ k t, ‖g_k_fun k t‖ ≤ (k : ℝ) := fun k t ↦ by
      by_cases ht : t ∈ S k
      · simp only [g_k_fun, indicator_of_mem ht]; exact ht
      · simp [g_k_fun, ht]
    have hgk_mem : ∀ k, MemAnisoOrlicz (realGConj G) (g_k_fun k) μ := fun k ↦
      memAnisoOrlicz_of_bdd_support (hgk_meas k).aestronglyMeasurable MeasurableSet.univ
        (by simp [μ]) (hgk_bdd k) (fun _ hx ↦ absurd (mem_univ _) hx)
    let gk : ℕ → AnisoOrliczSpace (PhaseSpace n) (realGConj G) μ := fun k ↦
      (hgk_mem k).toAnisoOrliczSpace (g_k_fun k)
    have hgk_ae : ∀ k, ((gk k : _) : ℝ → PhaseSpace n) =ᵐ[μ] g_k_fun k := fun k ↦
      AnisoOrliczSpace.coeFn_toAnisoOrliczSpace (hgk_mem k)
    have hgk_E : ∀ k, gk k ∈ E_fin := fun k ↦ mem_anisoOrliczFiniteSubmodule_of_memLp_top
      ((MemLp.of_bound (hgk_meas k).aestronglyMeasurable (k : ℝ)
        (Eventually.of_forall (hgk_bdd k))).ae_eq (hgk_ae k).symm)
    let c : ℕ → PhaseSpace n := fun k ↦ T⁻¹ • ∫ t in Ioo 0 T, (gk k) t
    let ck_const : ℕ → AnisoOrliczSpace (PhaseSpace n) (realGConj G) μ := fun k ↦
      AnisoOrliczSpace.indicatorConst MeasurableSet.univ (by simp) (c k)
    have hck_ae : ∀ k, ((ck_const k : _) : ℝ → PhaseSpace n) =ᵐ[μ] fun _ ↦ c k := fun k ↦
      coeFn_indicatorConst_univ (φ := realGConj G) (T := T) (c k)
    have hck_E : ∀ k, ck_const k ∈ E_fin := fun k ↦ mem_anisoOrliczFiniteSubmodule_of_memLp_top
      ((memLp_top_const (c k)).ae_eq (hck_ae k).symm)
    let f_k : ℕ → AnisoOrliczSpace (PhaseSpace n) (realGConj G) μ := fun k ↦ gk k - ck_const k
    have hfk_E : ∀ k, f_k k ∈ E_fin := fun k ↦ E_fin.sub_mem (hgk_E k) (hck_E k)
    have hfk_ker : ∀ k, f_k k ∈ LinearMap.ker (meanLM (n := n) (realGConj G) T) := fun k ↦ by
      change ∫ t in Ioo 0 T, (gk k - ck_const k) t = 0
      rw [integral_congr_ae ((AnisoOrliczSpace.coeFn_sub (gk k) (ck_const k)).mono fun t
            (ht : ((gk k - ck_const k : _) : ℝ → PhaseSpace n) t = _) ↦
          ht.trans (Pi.sub_apply _ _ _)),
        integral_sub (aniso_integrable (gk k)) (aniso_integrable (ck_const k)),
        integral_congr_ae (hck_ae k), integral_const,
        show μ.real univ = T by simp [μ, Measure.real, hT.le]]
      dsimp only [c]; rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul, sub_self]
    have hg_fun_int : Integrable g_fun μ := (aniso_integrable g.1).congr hg_ae
    have hc_tend : Tendsto c atTop (𝓝 0) := by
      have htend := tendsto_integral_indicator_of_norm_le hg_fun_int hg_meas.measurable.norm
      rw [show ∫ t in Ioo 0 T, g_fun t = 0 by rw [← integral_congr_ae hg_ae]; exact g.2] at htend
      have hint_gk := htend.congr fun k ↦ (integral_congr_ae (hgk_ae k)).symm
      simpa [c] using (tendsto_const_nhds (x := T⁻¹)).smul hint_gk
    have hck_norm_tend : Tendsto (fun k ↦ ‖ck_const k‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hK_ind (c k))
        (by simpa using tendsto_const_nhds.mul hc_tend.norm)
    have hu_gfun_int : Integrable (fun t ↦ ⟪u t, g_fun t⟫_ℝ) μ :=
      (AnisoOrliczSpace.integrable_inner hfin_G u g.1).congr
        (hg_ae.mono fun t (ht : (g.1 : ℝ → PhaseSpace n) t = g_fun t) ↦ by dsimp only; rw [ht])
    have hRHS_tend : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪u t, (f_k k) t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪u t, g.1 t⟫_ℝ)) := by
      have h_eq : ∀ k, ∫ t in Ioo 0 T, ⟪u t, (f_k k) t⟫_ℝ =
          (∫ t in Ioo 0 T, ⟪u t, (gk k) t⟫_ℝ) -
            ∫ t in Ioo 0 T, ⟪u t, (ck_const k) t⟫_ℝ := fun k ↦ by
        rw [← integral_sub (AnisoOrliczSpace.integrable_inner hfin_G u (gk k))
          (AnisoOrliczSpace.integrable_inner hfin_G u (ck_const k))]
        exact integral_congr_ae ((AnisoOrliczSpace.coeFn_sub (gk k) (ck_const k)).mono fun t ht ↦ by
          dsimp only; rw [ht, Pi.sub_apply, inner_sub_right])
      simp_rw [h_eq]
      have hgk_inner_tend : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪u t, (gk k) t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo 0 T, ⟪u t, g.1 t⟫_ℝ)) := by
        have hlim := tendsto_integral_indicator_of_norm_le hu_gfun_int hg_meas.measurable.norm
        rw [integral_congr_ae (hg_ae.mono fun t ht ↦ congrArg (⟪u t, ·⟫_ℝ) ht)]
        refine hlim.congr fun k ↦ (integral_congr_ae ((hgk_ae k).mono fun t ht ↦ ?_)).symm
        rw [ht]; by_cases hts : t ∈ S k <;> simp [S, g_k_fun, hts]
      have hck_inner_tend : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪u t, (ck_const k) t⟫_ℝ) atTop
          (𝓝 0) :=
        squeeze_zero_norm (fun k ↦ AnisoOrliczSpace.abs_integral_inner_le hfin_G u (ck_const k))
          (by simpa [mul_assoc] using hck_norm_tend.const_mul (2 * ‖u‖))
      simpa using hgk_inner_tend.sub hck_inner_tend
    let D : ℝ → ℝ := fun t ↦
      TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t) (g.1 t)
    have hD_int : Integrable D μ := (rightDirDeriv_conjIntegral_bound hδ hae_conv hball g.1).1
    have hD_tail_tend : Tendsto (fun k ↦ ∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t)
        (v.1.derivOrlicz t) ((g.1 - gk k) t)) atTop (𝓝 0) := by
      have hae_ind : ∀ k, (fun t ↦ TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t)
          ((g.1 - gk k) t)) =ᵐ[μ] (S k)ᶜ.indicator D := fun k ↦ by
        filter_upwards [AnisoOrliczSpace.coeFn_sub g.1 (gk k), hg_ae, hgk_ae k]
          with t hsub hgt hgkt
        rw [hsub, Pi.sub_apply, hgkt]
        by_cases ht : t ∈ S k
        · simp [g_k_fun, ht, hgt, sub_self, TauCeti.rightDirDeriv_zero_right]
        · simp [g_k_fun, ht, D]
      have hcompl : Tendsto (fun k ↦ ∫ t in Ioo 0 T, (S k)ᶜ.indicator D t) atTop (𝓝 0) := by
        simp_rw [Set.indicator_compl, Pi.sub_apply]
        have hsub := fun k ↦ integral_sub hD_int (hD_int.indicator (hS_meas k))
        simpa [sub_self] using (tendsto_const_nhds.sub
          (tendsto_integral_indicator_of_norm_le hD_int hg_meas.measurable.norm)).congr fun k ↦
            (hsub k).symm
      exact hcompl.congr fun k ↦ (integral_congr_ae (hae_ind k)).symm
    have hck_dir_tend : Tendsto (fun k ↦ ∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t)
        (v.1.derivOrlicz t) ((ck_const k) t)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ (rightDirDeriv_conjIntegral_bound hδ hae_conv hball
        (ck_const k)).2) (by simpa using hck_norm_tend.const_mul (4 * M_J / δ))
    have hLHS_bd : ∀ k, ζ (antiderivLM (realGConj G) hT g) -
          ∫ t in Ioo 0 T, ⟪u t, (f_k k) t⟫_ℝ ≤
        (∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t)
          ((g.1 - gk k) t)) +
        (∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t)
          ((ck_const k) t)) := fun k ↦ by
      have h_fk_rep : ζ (antiderivLM (realGConj G) hT ⟨f_k k, hfk_ker k⟩) =
          ∫ t in Ioo 0 T, ⟪u t, (f_k k) t⟫_ℝ := by
        let x : f₀.domain := ⟨⟨f_k k, hfk_E k⟩, hfk_ker k⟩
        change f₀ x = _; rw [← hΛ_ext x]; exact hu_rep (f_k k) (hfk_E k)
      rw [← h_fk_rep, ← map_sub, ← map_sub]
      refine (hζ_le _).trans ?_
      rw [antiderivLM_deriv, show (g - ⟨f_k k, hfk_ker k⟩).1 = (g.1 - gk k) + ck_const k by
        change g.1 - (gk k - ck_const k) = _; abel]
      exact integral_rightDirDeriv_conj_add_le hδ hae_conv hball _ _
    have hlim_le := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hRHS_tend)
      (by simpa using hD_tail_tend.add hck_dir_tend) (Eventually.of_forall hLHS_bd)
    linarith
  have hζ_eq_ker : ∀ g : LinearMap.ker (meanLM (n := n) (realGConj G) T),
      ζ (antiderivLM (realGConj G) hT g) = ∫ t in Ioo 0 T, ⟪u t, g.1 t⟫_ℝ := fun g ↦ by
    have hpos := hζ_le_ker g; have hneg := hζ_le_ker (-g)
    have hae_neg : (fun t ↦ ⟪u t, (-g).1 t⟫_ℝ) =ᵐ[μ] fun t ↦ -⟪u t, g.1 t⟫_ℝ :=
      (AnisoOrliczSpace.coeFn_neg g.1).mono fun t ht ↦ by
        change ⟪u t, (-g.1) t⟫_ℝ = _; rw [ht, Pi.neg_apply, inner_neg_right]
    rw [map_neg, map_neg, integral_congr_ae hae_neg, integral_neg] at hneg; linarith
  refine ⟨u, hu_sub, fun h ↦ ?_⟩
  have hh_decomp : h = constPeriodic (realGConj G) hT (h.1 0) +
      antiderivLM (realGConj G) hT ⟨h.1.derivOrlicz, derivOrlicz_mem_ker_meanLM hT h⟩ := by
    rw [← sub_constPeriodic_eq_antiderivLM hT h]; abel
  have hζ_h : ζ h = ∫ t in (0 : ℝ)..T, ⟪u t, h.1.derivOrlicz t⟫_ℝ := by
    conv_lhs => rw [hh_decomp]
    rw [map_add, hζ_const, zero_add, hζ_eq_ker, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo]
  rw [show η h = quadActionDeriv hT v h + ζ h by dsimp [ζ]; rw [sub_apply]; ring,
    quadActionDeriv_apply, hζ_h]
  have hi_q1 := (intervalIntegrable_inner_symplecticJ hT.le v.1.derivOrlicz
    h.1.continuous).const_mul (1 / 2 : ℝ)
  have hi_q2 := (intervalIntegrable_inner_symplecticJ_left hT.le v.1.continuous
    h.1.derivOrlicz).const_mul (1 / 2 : ℝ)
  have hi_u : IntervalIntegrable (fun t ↦ ⟪u t, h.1.derivOrlicz t⟫_ℝ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
      (AnisoOrliczSpace.integrable_inner hfin_G u h.1.derivOrlicz)
  rw [← intervalIntegral.integral_add (hi_q1.sub hi_q2) hi_u]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
  rw [real_inner_smul_left, inner_add_left, inner_neg_left, real_inner_smul_left]; ring

end SubdifferentialIntegralRepresentation

section MainClarkeDualityTheorems

private lemma clarkeSubdiff_symplectic_add_conj_mem {n : ℕ} {f : PhaseSpace n → ℝ}
    (hf : ConvexOn ℝ univ f) {x y u : PhaseSpace n}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun z ↦ (f z : EReal)) y) :
    ContinuousLinearMap.coprod (innerSL ℝ ((1 / 2 : ℝ) • symplecticJ n y))
        (innerSL ℝ (-((1 / 2 : ℝ) • symplecticJ n x) + u)) ∈
      clarkeSubdiff (fun p : PhaseSpace n × PhaseSpace n ↦
        (1 / 2 : ℝ) * ⟪symplecticJ n p.2, p.1⟫_ℝ + f p.2) (x, y) := by
  let B : (PhaseSpace n × PhaseSpace n) →L[ℝ] (PhaseSpace n × PhaseSpace n) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.precompR (PhaseSpace n × PhaseSpace n)
      ((1 / 2 : ℝ) • symplecticBil n)).flip
      (ContinuousLinearMap.fst ℝ (PhaseSpace n) (PhaseSpace n))).comp
      (ContinuousLinearMap.snd ℝ (PhaseSpace n) (PhaseSpace n))
  let qL : PhaseSpace n × PhaseSpace n → ℝ := fun p ↦ B p p
  let qL' : PhaseSpace n × PhaseSpace n →L[ℝ] ℝ :=
    ContinuousLinearMap.coprod (innerSL ℝ ((1 / 2 : ℝ) • symplecticJ n y))
      (innerSL ℝ (-((1 / 2 : ℝ) • symplecticJ n x)))
  have hqL : HasStrictFDerivAt qL qL' (x, y) := by
    refine (B.hasStrictFDerivAt.clm_apply (hasStrictFDerivAt_id (𝕜 := ℝ) (x, y))).congr_fderiv ?_
    refine DFunLike.ext _ _ fun dp ↦ ?_
    change B (x, y) dp + B dp (x, y) = qL' dp
    have hB1 : B (x, y) dp = (1 / 2 : ℝ) * ⟪symplecticJ n y, dp.1⟫_ℝ := by simp [B]
    have hB2 : B dp (x, y) = (1 / 2 : ℝ) * ⟪symplecticJ n dp.2, x⟫_ℝ := by simp [B]
    rw [hB1, hB2, inner_symplecticJ_comm_neg n dp.2 x]
    simp only [qL', ContinuousLinearMap.coprod_apply, innerSL_apply_apply, real_inner_smul_left,
      inner_neg_left]; ring
  let hL : PhaseSpace n × PhaseSpace n → ℝ := f ∘ LinearMap.snd ℝ (PhaseSpace n) (PhaseSpace n)
  have hdiff : ContinuousLinearMap.coprod (innerSL ℝ ((1 / 2 : ℝ) • symplecticJ n y))
        (innerSL ℝ (-((1 / 2 : ℝ) • symplecticJ n x) + u)) - qL' =
      ContinuousLinearMap.coprod (0 : PhaseSpace n →L[ℝ] ℝ) (innerSL ℝ u) := by
    refine DFunLike.ext _ _ fun dp ↦ ?_
    simp only [sub_apply, qL', ContinuousLinearMap.coprod_apply, innerSL_apply_apply, zero_apply,
      zero_add, inner_add_left]; ring
  have hqL_eq : (fun p : PhaseSpace n × PhaseSpace n ↦
      (1 / 2 : ℝ) * ⟪symplecticJ n p.2, p.1⟫_ℝ + f p.2) = qL + hL := by
    ext p; simp [qL, B, hL]
  rw [hqL_eq, clarkeSubdiff_add_eq_of_hasStrictFDerivAt hqL, hdiff,
    clarkeSubdiff_eq_subdifferential_of_convexOn
      (hf.comp_linearMap (LinearMap.snd ℝ (PhaseSpace n) (PhaseSpace n)))
      (hf.locallyLipschitz.continuous.comp continuous_snd).continuousAt,
    TauCeti.mem_subdifferential_coe_iff]
  intro p'
  simp only [evalPairing_apply, ContinuousLinearMap.coprod_apply, zero_apply, zero_add,
    innerSL_apply_apply, Prod.snd_sub, Function.comp_apply, LinearMap.snd_apply]
  simpa only [innerₗ_apply_apply, real_inner_comm] using
    (TauCeti.mem_subdifferential_coe_iff (innerₗ (PhaseSpace n)) f).1 hu p'.2

/-- **Differentiability and subdifferential inclusion for the Clarke dual action**
(`arXiv:2608.19289`, Theorem `teodifacciondual`, part 1): if `H` is a Carathéodory convex
Hamiltonian satisfying the two-sided `G`-growth bounds and
`v.1.derivOrlicz ∈ orliczOpenHull (realGConj G) T lam`, then `dualAction G T H` is locally
Lipschitz at `v`, and every `η ∈ clarkeSubdiff (dualAction G T H) v` admits a measurable
representative `u ∈ L^G((0, T))` with `u t ∈ ∂H⋆(t, v'(t))` a.e.,
`(1/2 J v'(t), -1/2 J v(t) + u(t)) ∈ ∂L(t, v(t), v'(t))` a.e., and the integral representation
for `η`. -/
theorem dualAction_locallyLipschitz_and_clarkeSubdiff_subset {n : ℕ} {G : PhaseSpace n → ℝ}
    {T lam Lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) (hLam : 0 < Lam)
    [hG : Fact (IsRealGFunction G)] [hG_conj : Fact (IsRealGFunction (realGConj G))]
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {beta gamma : ℝ → ℝ} (hbeta : IntegrableOn beta (Ioo 0 T))
    (hgamma : IntegrableOn gamma (Ioo 0 T))
    (hbound : ∀ y : PhaseSpace n, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      G (lam • y) - beta t ≤ H t y ∧ H t y ≤ G (Lam • y) + gamma t)
    {v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T}
    (hv : v.1.derivOrlicz ∈ orliczOpenHull (realGConj G) T lam) :
    IsLocallyLipschitzAt (dualAction G T H) v ∧
      ∀ {η : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T →L[ℝ] ℝ},
        η ∈ clarkeSubdiff (dualAction G T H) v →
        ∃ u : AnisoOrliczSpace (PhaseSpace n) G (volume.restrict (Ioo 0 T)),
          (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
            u t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
              (fun y ↦ (hamiltonianConj H t y : EReal)) (v.1.derivOrlicz t)) ∧
          (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
            ContinuousLinearMap.coprod
              (innerSL ℝ ((1 / 2 : ℝ) • symplecticJ n (v.1.derivOrlicz t)))
              (innerSL ℝ (-((1 / 2 : ℝ) • symplecticJ n (v.1 t)) + u t)) ∈
              clarkeSubdiff (fun p : PhaseSpace n × PhaseSpace n ↦
                (1 / 2 : ℝ) * ⟪symplecticJ n p.2, p.1⟫_ℝ + hamiltonianConj H t p.2)
                (v.1 t, v.1.derivOrlicz t)) ∧
          ∀ h : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
            η h = ∫ t in (0 : ℝ)..T,
              (⟪(1 / 2 : ℝ) • symplecticJ n (v.1.derivOrlicz t), h.1 t⟫_ℝ +
                ⟪-((1 / 2 : ℝ) • symplecticJ n (v.1 t)) + u t, h.1.derivOrlicz t⟫_ℝ) := by
  obtain ⟨δ, hδ, M_J, hM_J, hae_conj, hball⟩ :=
    integrableOn_realGConj_of_mem_orliczOpenHull hT hlam hLam hH hbeta hgamma hbound hv
  have hae_conv : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ConvexOn ℝ univ (hamiltonianConj H t) :=
    hae_conj.mono fun t ht ↦ (ht 0).2.2.2
  have hball' : ∀ z ∈ ball v.1.derivOrlicz δ,
      IntegrableOn (fun t ↦ hamiltonianConj H t (z t)) (Ioo 0 T) ∧
        |∫ t in Ioo 0 T, hamiltonianConj H t (z t)| ≤ M_J :=
    fun z hz ↦ ⟨(hball z hz).1, (hball z hz).2.2⟩
  refine ⟨(convAction_locallyLipschitz_and_clarkeDirDeriv_le hT v hδ hM_J hae_conv hball').2.1,
    fun {η} hη ↦ ?_⟩
  obtain ⟨u, hu_sub, hη_rep⟩ :=
    subdifferential_integral_rep_of_clarkeSubdiff hT hδ hM_J hae_conv hball' hη
  refine ⟨u, hu_sub, ?_, hη_rep⟩
  filter_upwards [hae_conv, hu_sub] with t ht_conv ht_sub
  exact clarkeSubdiff_symplectic_add_conj_mem ht_conv ht_sub

/-- **Critical points of the Clarke dual action solve the periodic Hamiltonian inclusion**
(`arXiv:2608.19289`, Theorem `teodifacciondual`, part 2): if `realGConj G` is semi-symplectic and
`v` is a critical point of `dualAction G T H` (`0 ∈ clarkeSubdiff (dualAction G T H) v`) with
`v.1.derivOrlicz ∈ orliczOpenHull (realGConj G) T lam`, then there exists a periodic path
`u : AnisoOrliczSobolevPeriodic (PhaseSpace n) G T` satisfying `u(t) ∈ ∂H⋆(t, v'(t))` a.e.,
`IsPeriodicHamiltonianSolution G T H u` (`u'(t) ∈ J ∂H(t, u(t))` a.e.), and `u'(t) = J v'(t)`
a.e. on `(0, T)`. -/
theorem clarke_duality_critical_point {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG_conj_semi : IsSemiSymplecticGFunction (realGConj G))
    [hG : Fact (IsRealGFunction G)] [hG_conj : Fact (IsRealGFunction (realGConj G))]
    {T lam Lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) (hLam : 0 < Lam)
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {beta gamma : ℝ → ℝ} (hbeta : IntegrableOn beta (Ioo 0 T))
    (hgamma : IntegrableOn gamma (Ioo 0 T))
    (hbound : ∀ y : PhaseSpace n, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      G (lam • y) - beta t ≤ H t y ∧ H t y ≤ G (Lam • y) + gamma t)
    {v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T}
    (hv : v.1.derivOrlicz ∈ orliczOpenHull (realGConj G) T lam)
    (hv_crit : (0 : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T →L[ℝ] ℝ) ∈
      clarkeSubdiff (dualAction G T H) v) :
    ∃ u : AnisoOrliczSobolevPeriodic (PhaseSpace n) G T,
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        u.1 t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
          (fun y ↦ (hamiltonianConj H t y : EReal)) (v.1.derivOrlicz t)) ∧
      IsPeriodicHamiltonianSolution G T H u ∧
      (fun t ↦ u.1.derivOrlicz t) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ symplecticJ n (v.1.derivOrlicz t) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let _ : MeasurableSpace (PhaseSpace n) := borel (PhaseSpace n)
  have _ : BorelSpace (PhaseSpace n) := ⟨rfl⟩
  obtain ⟨u₀, hu₀_sub, _, hu₀_rep⟩ :=
    (dualAction_locallyLipschitz_and_clarkeSubdiff_subset hT hlam hLam hH hbeta hgamma hbound
      hv).2 hv_crit
  have hfin_G : ∀ y : PhaseSpace n, gConj (fun z ↦ (G z : EReal)) y ≠ ⊤ :=
    gConj_ne_top_of_isRealGFunction_realGConj hG.out hG_conj.out
  have hint_orth : ∀ h : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
      ∫ t in Ioo 0 T, ⟪u₀ t - symplecticJ n (v.1 t), h.1.derivOrlicz t⟫_ℝ = 0 := fun h ↦ by
    have hi1 := intervalIntegrable_inner_symplecticJ hT.le v.1.derivOrlicz h.1.continuous
    have hi2 := intervalIntegrable_inner_symplecticJ_left hT.le v.1.continuous h.1.derivOrlicz
    have hi3 : IntervalIntegrable (fun t ↦ ⟪u₀ t, h.1.derivOrlicz t⟫_ℝ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
        (AnisoOrliczSpace.integrable_inner hfin_G u₀ h.1.derivOrlicz)
    have h0 := hu₀_rep h; simp only [zero_apply] at h0
    have h0' : (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ⟪symplecticJ n (v.1.derivOrlicz t), h.1 t⟫_ℝ) -
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ⟪symplecticJ n (v.1 t), h.1.derivOrlicz t⟫_ℝ) +
        (∫ t in (0 : ℝ)..T, ⟪u₀ t, h.1.derivOrlicz t⟫_ℝ) = 0 := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
        ← intervalIntegral.integral_add ((hi1.const_mul _).sub (hi2.const_mul _)) hi3]
      refine Eq.trans (intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_))
        h0.symm
      rw [real_inner_smul_left, inner_add_left, inner_neg_left, real_inner_smul_left]; ring
    have hibp := integral_inner_symplecticJ_deriv_add_eq_zero hT v h
    rw [intervalIntegral.integral_add hi1 hi2] at hibp
    have heq0 : (∫ t in (0 : ℝ)..T, ⟪u₀ t, h.1.derivOrlicz t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, ⟪symplecticJ n (v.1 t), h.1.derivOrlicz t⟫_ℝ) = 0 := by linarith
    rw [← intervalIntegral.integral_sub hi3 hi2, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo] at heq0
    simpa only [inner_sub_left] using heq0
  let w : ℝ → PhaseSpace n := fun t ↦ u₀ t - symplecticJ n (v.1 t)
  have hw_int : Integrable w μ := (aniso_integrable u₀).sub
    (((symplecticJ n).continuous.comp v.1.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  let c_F : PhaseSpace n := T⁻¹ • ∫ t in Ioo 0 T, w t
  let d : ℝ → PhaseSpace n := fun t ↦ w t - c_F
  have hd_int : Integrable d μ := hw_int.sub (integrable_const c_F)
  have hd_mean : ∫ t in Ioo 0 T, d t = 0 := by
    rw [integral_sub hw_int (integrable_const c_F), integral_const,
      show μ.real univ = T by simp [μ, Measure.real, hT.le]]
    dsimp [c_F]; rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul, sub_self]
  have hd_ae_zero : d =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_inner (𝕜 := ℝ) fun y ↦ ?_
    have hyd_int : Integrable (fun t ↦ ⟪y, d t⟫_ℝ) μ := (innerSL ℝ y).integrable_comp hd_int
    rw [← Measure.restrict_univ (μ := μ)]
    refine ae_eq_zero_restrict_of_forall_setIntegral_eq_zero_real (μ := μ)
      (fun s _ _ ↦ hyd_int.integrableOn) (fun A hA _ ↦ ?_) MeasurableSet.univ
      (measure_ne_top μ univ)
    · let g_A := AnisoOrliczSpace.indicatorConst (φ := realGConj G) (μ := μ) hA
        (measure_ne_top μ A) y
      let g_U := AnisoOrliczSpace.indicatorConst (φ := realGConj G) (μ := μ) MeasurableSet.univ
        (measure_ne_top μ univ) y
      let g : AnisoOrliczSpace (PhaseSpace n) (realGConj G) μ := g_A - (T⁻¹ * μ.real A) • g_U
      have hg_ae : (g : ℝ → PhaseSpace n) =ᵐ[μ]
          fun t ↦ A.indicator (fun _ ↦ y) t - (T⁻¹ * μ.real A) • y := by
        filter_upwards [AnisoOrliczSpace.coeFn_sub g_A ((T⁻¹ * μ.real A) • g_U),
          AnisoOrliczSpace.coeFn_smul (T⁻¹ * μ.real A) g_U,
          AnisoOrliczSpace.coeFn_indicatorConst (φ := realGConj G) hA (measure_ne_top μ A) y,
          coeFn_indicatorConst_univ (φ := realGConj G) (T := T) y]
          with t hsub hsmul hA_t hU_t
        simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsmul
        rw [hsub, hsmul, hA_t, hU_t]
      have hg_ker : g ∈ LinearMap.ker (meanLM (n := n) (realGConj G) T) := by
        change ∫ t in Ioo 0 T, g t = 0
        rw [integral_congr_ae hg_ae, integral_sub
          ((integrable_const y).indicator hA) (integrable_const _), integral_indicator hA,
          setIntegral_const, integral_const,
          show μ.real univ = T by simp [μ, Measure.real, hT.le], smul_smul,
          show T * (T⁻¹ * μ.real A) = μ.real A by field_simp [hT.ne'], sub_self]
      have hwg_zero : ∫ t in Ioo 0 T, ⟪w t, g t⟫_ℝ = 0 :=
        hint_orth (antiderivLM (realGConj G) hT ⟨g, hg_ker⟩)
      have hcg_zero : ∫ t in Ioo 0 T, ⟪c_F, g t⟫_ℝ = 0 := by
        change ∫ t, (innerSL ℝ c_F) (g t) ∂μ = 0
        rw [(innerSL ℝ c_F).integral_comp_comm (aniso_integrable g),
          show ∫ t, g t ∂μ = 0 from hg_ker, map_zero]
      have hdy_zero : ∫ t in Ioo 0 T, ⟪d t, y⟫_ℝ = 0 := by
        change ∫ t, ⟪d t, y⟫_ℝ ∂μ = 0
        rw [show (fun t ↦ ⟪d t, y⟫_ℝ) = fun t ↦ (innerSL ℝ y) (d t) from
            funext fun _ ↦ real_inner_comm _ _,
          (innerSL ℝ y).integral_comp_comm hd_int, show ∫ t, d t ∂μ = 0 from hd_mean, map_zero]
      have hdg_ae : (fun t ↦ ⟪d t, g t⟫_ℝ) =ᵐ[μ]
          fun t ↦ A.indicator (fun t ↦ ⟪y, d t⟫_ℝ) t - (T⁻¹ * μ.real A) * ⟪d t, y⟫_ℝ := by
        filter_upwards [hg_ae] with t ht
        rw [ht, inner_sub_right, real_inner_smul_right]
        by_cases hts : t ∈ A <;> simp [hts, real_inner_comm]
      have hwg_int : Integrable (fun t ↦ ⟪w t, g t⟫_ℝ) μ := by
        have hi_u0 := AnisoOrliczSpace.integrable_inner hfin_G u₀ g
        have hi_Jv : Integrable (fun t ↦ ⟪symplecticJ n (v.1 t), g t⟫_ℝ) μ :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1
            (intervalIntegrable_inner_symplecticJ_left hT.le v.1.continuous g)
        exact (hi_u0.sub hi_Jv).congr (Eventually.of_forall fun t ↦
          (inner_sub_left (u₀ t) (symplecticJ n (v.1 t)) (g t)).symm)
      have hcg_int : Integrable (fun t ↦ ⟪c_F, g t⟫_ℝ) μ :=
        (innerSL ℝ c_F).integrable_comp (aniso_integrable g)
      have hdg_int : ∫ t in Ioo 0 T, ⟪d t, g t⟫_ℝ = 0 := by
        rw [show (fun t ↦ ⟪d t, g t⟫_ℝ) = fun t ↦ ⟪w t, g t⟫_ℝ - ⟪c_F, g t⟫_ℝ from
          funext fun t ↦ inner_sub_left _ _ _, integral_sub hwg_int hcg_int,
          hwg_zero, hcg_zero, sub_zero]
      rw [integral_congr_ae hdg_ae, integral_sub ((hyd_int.indicator hA).congr (by rfl))
        (hyd_int.const_mul _ |>.congr (Eventually.of_forall fun t ↦ by
          dsimp only; rw [real_inner_comm])),
        integral_indicator hA, integral_const_mul,
        show ∫ t in Ioo 0 T, ⟪d t, y⟫_ℝ = 0 from hdy_zero, mul_zero, sub_zero] at hdg_int
      exact hdg_int
  have hu₀_eq : (u₀ : ℝ → PhaseSpace n) =ᵐ[μ] fun t ↦ symplecticJ n (v.1 t) + c_F :=
    hd_ae_zero.mono fun t (ht : w t - c_F = 0) ↦ by
      dsimp only [w] at ht; rw [← sub_eq_zero]; simpa [sub_sub] using ht
  have hrr : realGConj (realGConj G) = G := realGConj_realGConj_eq hG.out hG_conj.out
  have _ : Fact (IsRealGFunction (realGConj (realGConj G))) := ⟨by rw [hrr]; exact hG.out⟩
  have hG_semi' : MeasureTheory.IsSemiSymplecticGFunction (realGConj G) :=
    isSemiSymplecticGFunction_iff.1 hG_conj_semi
  let Jv'_raw := symplecticEmbedding hG_semi' hT v.1.derivOrlicz
  have hJv'_mem : MemAnisoOrlicz G (Jv'_raw : ℝ → PhaseSpace n) μ := by
    let fJ : ℝ → PhaseSpace n := Jv'_raw
    have h0 : MemAnisoOrlicz (realGConj (realGConj G)) fJ μ :=
      AnisoOrliczSpace.memAnisoOrlicz Jv'_raw
    rwa [hrr] at h0
  let u_der : AnisoOrliczSpace (PhaseSpace n) G μ := hJv'_mem.toAnisoOrliczSpace Jv'_raw
  have hu_der_ae : (u_der : ℝ → PhaseSpace n) =ᵐ[μ] fun t ↦ symplecticJ n (v.1.derivOrlicz t) :=
    (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace hJv'_mem).trans
      ((symplecticEmbedding_apply hG_semi' hT v.1.derivOrlicz).mono fun t ht ↦
        ht.trans (symplecticJ_apply n _).symm)
  have hu_der_ker : u_der ∈ LinearMap.ker (meanLM (n := n) G T) := by
    change ∫ t in Ioo 0 T, u_der t = 0
    have hcomp := (symplecticJ n).toContinuousLinearMap.integral_comp_comm
      (aniso_integrable v.1.derivOrlicz)
    rw [integral_congr_ae hu_der_ae]
    change ∫ t in Ioo 0 T, (symplecticJ n).toContinuousLinearMap (v.1.derivOrlicz t) = 0
    rw [hcomp, show ∫ t in Ioo 0 T, v.1.derivOrlicz t = 0 from derivOrlicz_mem_ker_meanLM hT v,
      map_zero]
  let u : AnisoOrliczSobolevPeriodic (PhaseSpace n) G T :=
    constPeriodic G hT (symplecticJ n (v.1 0) + c_F) + antiderivLM G hT ⟨u_der, hu_der_ker⟩
  have hu_eq : ∀ t ∈ Icc 0 T, u.1 t = symplecticJ n (v.1 t) + c_F := fun t ht ↦ by
    rw [Submodule.coe_add, AnisoOrliczSobolev.coeFn_add, Pi.add_apply,
      AnisoOrliczSobolev.apply_eq_toCont (constPeriodic G hT (symplecticJ n (v.1 0) + c_F)).1 ht,
      antiderivLM_apply hT _ ht]
    have hsub := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ ht)
    have hcomp := (symplecticJ n).toContinuousLinearMap.intervalIntegral_comp_comm
      ((intervalIntegrable_anisoOrlicz hT.le v.1.derivOrlicz).mono_set hsub)
    change (symplecticJ n (v.1 0) + c_F) + ∫ s in (0 : ℝ)..t, u_der s = _
    rw [intervalIntegral_congr_ae_Ioo ht.1
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hu_der_ae)]
    change (symplecticJ n (v.1 0) + c_F) +
      ∫ s in (0 : ℝ)..t, (symplecticJ n).toContinuousLinearMap (v.1.derivOrlicz s) = _
    rw [hcomp]
    change (symplecticJ n (v.1 0) + c_F) + symplecticJ n (∫ s in (0 : ℝ)..t, v.1.derivOrlicz s) = _
    rw [add_right_comm, ← map_add, ← v.1.ftc_apply ht]
  have hu_conj_sub : ∀ᵐ t ∂μ, u.1 t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
      (fun y ↦ (hamiltonianConj H t y : EReal)) (v.1.derivOrlicz t) := by
    filter_upwards [hu₀_sub, ae_restrict_mem measurableSet_Ioo, hu₀_eq] with t ht_sub ht htu₀
    rwa [hu_eq t (Ioo_subset_Icc_self ht), ← htu₀]
  have hu_der_eq : (fun t ↦ u.1.derivOrlicz t) =ᵐ[μ]
      fun t ↦ symplecticJ n (v.1.derivOrlicz t) := by
    have hdu : u.1.derivOrlicz = u_der := by
      rw [Submodule.coe_add, AnisoOrliczSobolev.derivOrlicz_add, antiderivLM_deriv]
      dsimp [constPeriodic]; rw [zero_add]
    rw [hdu]; exact hu_der_ae
  obtain ⟨_, _, _, _, hae_conj, _⟩ :=
    integrableOn_realGConj_of_mem_orliczOpenHull hT hlam hLam hH hbeta hgamma hbound hv
  have hu_sol : IsPeriodicHamiltonianSolution G T H u := by
    rw [isPeriodicHamiltonianSolution_iff]; rw [caratheodoryConvexHamiltonian_iff] at hH
    filter_upwards [hH.2, hae_conj, hu_conj_sub, hu_der_eq]
      with t ht_conv ht_conj ht_sub ht_der
    have hcoe_fn : (fun y ↦ (hamiltonianConj H t y : EReal)) =
        TauCeti.fenchelConjugate (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal)) := by
      ext y
      rw [coe_hamiltonianConj_of_ne_top (ht_conj y).1, hamiltonianConjEReal_apply, gConj_apply]
    rw [hcoe_fn] at ht_sub
    have hepi : Convex ℝ {p : PhaseSpace n × ℝ | ((H t p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
      simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using ht_conv.convex_epigraph
    have hbiconj : TauCeti.fenchelConjugate (innerₗ (PhaseSpace n)).flip
        (TauCeti.fenchelConjugate (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal))) (u.1 t) =
        (H t (u.1 t) : EReal) := by
      rw [flip_innerₗ]
      exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hepi
        (continuous_coe_real_ereal.comp ht_conv.locallyLipschitz.continuous).lowerSemicontinuous
        fun _ ↦ EReal.coe_ne_bot _) (u.1 t)
    have hv'_sub : v.1.derivOrlicz t ∈
        TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal)) (u.1 t) := by
      rw [← TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ (PhaseSpace n)) hbiconj,
        flip_innerₗ]
      exact ht_sub
    rw [ht_der]; exact ⟨v.1.derivOrlicz t, hv'_sub, rfl⟩
  exact ⟨u, hu_conj_sub, hu_sol, hu_der_eq⟩

/-- **Clarke duality theorem for periodic Hamiltonian inclusions** (`arXiv:2608.19289`,
Theorem `teodifacciondual`): for a finite-valued $G$-function `G` with semi-symplectic conjugate
`realGConj G` and a Carathéodory convex Hamiltonian `H` satisfying the two-sided `G`-growth bounds
with `0 < lam < Lam` and `beta, gamma ∈ L¹((0, T))`:
1. At every `v` with `v' ∈ orliczOpenHull (realGConj G) T lam`, `dualAction G T H` is locally
   Lipschitz and its Clarke subdifferential satisfies the integral subdifferential inclusion;
2. Every critical point `v` of `dualAction G T H` with `v' ∈ orliczOpenHull (realGConj G) T lam`
   yields a periodic Hamiltonian inclusion solution `u ∈ W^{1,G}_T` with `u(t) ∈ ∂H⋆(t, v'(t))`
   a.e. and `u' = J v'` a.e. on `(0, T)`. -/
theorem teodifacciondual {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG_conj_semi : IsSemiSymplecticGFunction (realGConj G))
    [hG : Fact (IsRealGFunction G)] [hG_conj : Fact (IsRealGFunction (realGConj G))]
    {T lam Lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) (hlam_lt : lam < Lam)
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {beta gamma : ℝ → ℝ} (hbeta : IntegrableOn beta (Ioo 0 T))
    (hgamma : IntegrableOn gamma (Ioo 0 T))
    (hbound : ∀ y : PhaseSpace n, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      G (lam • y) - beta t ≤ H t y ∧ H t y ≤ G (Lam • y) + gamma t) :
    (∀ v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
      v.1.derivOrlicz ∈ orliczOpenHull (realGConj G) T lam →
      IsLocallyLipschitzAt (dualAction G T H) v ∧
        ∀ {η : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T →L[ℝ] ℝ},
          η ∈ clarkeSubdiff (dualAction G T H) v →
          ∃ u : AnisoOrliczSpace (PhaseSpace n) G (volume.restrict (Ioo 0 T)),
            (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
              u t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
                (fun y ↦ (hamiltonianConj H t y : EReal)) (v.1.derivOrlicz t)) ∧
            (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
              ContinuousLinearMap.coprod
                (innerSL ℝ ((1 / 2 : ℝ) • symplecticJ n (v.1.derivOrlicz t)))
                (innerSL ℝ (-((1 / 2 : ℝ) • symplecticJ n (v.1 t)) + u t)) ∈
                clarkeSubdiff (fun p : PhaseSpace n × PhaseSpace n ↦
                  (1 / 2 : ℝ) * ⟪symplecticJ n p.2, p.1⟫_ℝ + hamiltonianConj H t p.2)
                  (v.1 t, v.1.derivOrlicz t)) ∧
            ∀ h : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
              η h = ∫ t in (0 : ℝ)..T,
                (⟪(1 / 2 : ℝ) • symplecticJ n (v.1.derivOrlicz t), h.1 t⟫_ℝ +
                  ⟪-((1 / 2 : ℝ) • symplecticJ n (v.1 t)) + u t, h.1.derivOrlicz t⟫_ℝ)) ∧
    (∀ v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
      v.1.derivOrlicz ∈ orliczOpenHull (realGConj G) T lam →
      (0 : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T →L[ℝ] ℝ) ∈
        clarkeSubdiff (dualAction G T H) v →
      ∃ u : AnisoOrliczSobolevPeriodic (PhaseSpace n) G T,
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          u.1 t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
            (fun y ↦ (hamiltonianConj H t y : EReal)) (v.1.derivOrlicz t)) ∧
        IsPeriodicHamiltonianSolution G T H u ∧
        (fun t ↦ u.1.derivOrlicz t) =ᵐ[volume.restrict (Ioo 0 T)]
          fun t ↦ symplecticJ n (v.1.derivOrlicz t)) := by
  have hLam : 0 < Lam := hlam.trans hlam_lt
  exact ⟨fun v hv ↦ dualAction_locallyLipschitz_and_clarkeSubdiff_subset hT hlam hLam hH hbeta
      hgamma hbound hv,
    fun v hv hv_crit ↦ clarke_duality_critical_point hG_conj_semi hT hlam hLam hH hbeta hgamma
      hbound hv hv_crit⟩

end MainClarkeDualityTheorems

end

end Papers.arxiv_2608_19289
