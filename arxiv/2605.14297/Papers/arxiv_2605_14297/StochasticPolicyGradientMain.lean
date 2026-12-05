module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14297.StochasticPolicyGradientStage

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Calculus.Gradient

/-!
# Score-Function Policy Gradient Theorem and Joint Witness (Appendix B.4)

Proves the infinite-horizon joint and componentwise score-function policy gradient theorems
(`hasFDerivAt_sfObjectiveJ`, `hasGradientAt_sfObjectiveJ`, `hasGradientAt_sfObjectiveJ_phi`,
`hasGradientAt_sfObjectiveJ_kappa`) for fully stochastic hybrid policies (`\label{eq:sf-gradient}`)
from Appendix B.4 (`\label{appendix:sf-estimator}`, lines 1424--1456) of Alvo, Russo, and Kanoria
(`arXiv:2605.14297v1`), together with the joint non-vacuity witness using logistic softmax and
state-dependent Cauchy continuous densities.

## Main declarations

- `Papers.«arxiv-2605.14297».hasFDerivAt_sfObjectiveJ`,
  `Papers.«arxiv-2605.14297».hasGradientAt_sfObjectiveJ`,
  `Papers.«arxiv-2605.14297».hasGradientAt_sfObjectiveJ_phi`,
  `Papers.«arxiv-2605.14297».hasGradientAt_sfObjectiveJ_kappa`: score-function policy gradient
  identities (`\label{eq:sf-gradient}`).
- `Papers.«arxiv-2605.14297».sfWitnessMDP`, `Papers.«arxiv-2605.14297».sfWitnessPolicy`,
  `Papers.«arxiv-2605.14297».hasStochasticSFRegularity_sfWitness`,
  `Papers.«arxiv-2605.14297».hasGradientAt_sfObjectiveJ_sfWitness`: non-vacuity witness.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
Appendix B.4 (`\label{appendix:sf-estimator}`, `\label{eq:sf-gradient}`, lines 1424--1456).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

private abbrev SpgSt (dS : ℕ) := EuclideanSpace ℝ (Fin dS)
private abbrev SpgZ (p : ℕ) (X Ξ : Type*) := (X × EuclideanSpace ℝ (Fin p)) × Ξ

/-! ### 1. Prefix-Transfer and Infinite-Horizon Score-Function Gradient Theorems -/

section SFTheorems
variable {Φ K : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  [SeparableSpace Φ] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [SeparableSpace K] {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
  {M : HybridMDP dS p X Ξ} {P : ParamStochasticHybridPolicy Φ K dS p X} {γ : ℝ}
  {s₀ : EuclideanSpace ℝ (Fin dS)} {U_Φ : Set Φ} {U_K : Set K} {φ₀ : Φ} {κ₀ : K}
  {B_c B_phi B_kappa : ℝ}

omit [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ] [SeparableSpace Φ]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] [SeparableSpace K] [Fintype X]
  [MeasurableSpace X] [DiscreteMeasurableSpace X] in
private lemma sfPrefixState_congr_spg {s₁ s₂ : SpgSt dS} (hs : s₁ = s₂) {t₁ t₂ : ℕ}
    {q₁ : Fin t₁ → SpgZ p X Ξ} {q₂ : Fin t₂ → SpgZ p X Ξ} : ∀ (u : ℕ) (h₁ : u ≤ t₁) (h₂ : u ≤ t₂),
    (∀ (k : ℕ) (hk₁ : k < t₁) (hk₂ : k < t₂), k < u → q₁ ⟨k, hk₁⟩ = q₂ ⟨k, hk₂⟩) →
    sfPrefixState M s₁ q₁ u h₁ = sfPrefixState M s₂ q₂ u h₂
  | 0, _, _, _ => by rw [sfPrefixState_zero, sfPrefixState_zero, hs]
  | u + 1, h₁, h₂, hq => by
    rw [sfPrefixState_succ, sfPrefixState_succ,
      sfPrefixState_congr_spg hs u _ _ (fun k hk₁ hk₂ hk ↦ hq k hk₁ hk₂ (Nat.lt_succ_of_lt hk)),
      hq u h₁ h₂ (Nat.lt_succ_self u)]

omit [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ] [SeparableSpace Φ]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] [SeparableSpace K] [Fintype X]
  [MeasurableSpace X] [DiscreteMeasurableSpace X] in
private lemma sfPrefixState_snoc_le_spg (s₁ : SpgSt dS) {m : ℕ} (q₀ : Fin m → SpgZ p X Ξ)
    (qLast : SpgZ p X Ξ) (u : ℕ) (hu : u ≤ m) :
    sfPrefixState M s₁ (Fin.snoc (α := fun _ ↦ SpgZ p X Ξ) q₀ qLast) u (hu.trans (Nat.le_succ m)) =
      sfPrefixState M s₁ q₀ u hu :=
  sfPrefixState_congr_spg rfl u _ _ fun k _ hk₂ _ ↦
    @Fin.snoc_castSucc m (fun _ ↦ SpgZ p X Ξ) qLast q₀ ⟨k, hk₂⟩

omit [SeparableSpace Φ] [SeparableSpace K] in
private lemma sfTraj_ae_regular_cont
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa) :
    ∀ᵐ ω ∂(sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀), ∀ v : ℕ, ∀ κ ∈ U_K,
      0 < (P.cont κ).density (sfTrajState M s₀ ω v) (ω v).1.1 (ω v).1.2 ∧
      DifferentiableAt ℝ (fun κ' ↦ (P.cont κ').density
        (sfTrajState M s₀ ω v) (ω v).1.1 (ω v).1.2) κ ∧
      ‖fderiv ℝ (fun κ' ↦ Real.log ((P.cont κ').density
        (sfTrajState M s₀ ω v) (ω v).1.1 (ω v).1.2)) κ‖ ≤ B_kappa := by
  let μ := sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  rw [ae_all_iff]; intro v
  let ν := Measure.pi (fun _ : Fin (v + 1) ↦ sfBaseStep p M)
  have hproj : Measurable (fun ω : ℕ → SpgZ p X Ξ ↦ fun k : Fin (v + 1) ↦ ω k.1) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.1
  have hpush : μ.map (fun ω (k : Fin (v + 1)) ↦ ω k.1) =
      ν.withDensity (fun q ↦ ENNReal.ofReal (sfPrefixDensity M (P.disc φ₀) (P.cont κ₀) s₀ q)) :=
    sfTrajMeasure_map_prefix M (P.disc φ₀) (P.cont κ₀) s₀ (v + 1)
  have hae_q : ∀ᵐ q ∂ν, ∀ κ ∈ U_K,
      0 < (P.cont κ).density (sfPrefixState M s₀ q v (Nat.le_succ v))
        (q (Fin.last v)).1.1 (q (Fin.last v)).1.2 ∧
      DifferentiableAt ℝ (fun κ' ↦ (P.cont κ').density
        (sfPrefixState M s₀ q v (Nat.le_succ v)) (q (Fin.last v)).1.1 (q (Fin.last v)).1.2) κ ∧
      ‖fderiv ℝ (fun κ' ↦ Real.log ((P.cont κ').density
        (sfPrefixState M s₀ q v (Nat.le_succ v)) (q (Fin.last v)).1.1
        (q (Fin.last v)).1.2)) κ‖ ≤ B_kappa :=
    (hReg.ae_regular_cont v).mono fun q hq ↦ hq (Fin.last v)
  have hae_wd := (MeasureTheory.withDensity_absolutelyContinuous ν (fun q ↦
    ENNReal.ofReal (sfPrefixDensity M (P.disc φ₀) (P.cont κ₀) s₀ q))).ae_le hae_q
  rw [← hpush] at hae_wd
  refine (ae_of_ae_map hproj.aemeasurable hae_wd).mono fun ω hω ↦ ?_
  simpa only [Fin.val_last, sfPrefixState_eq_sfTrajState M s₀ ω v (Nat.le_succ v)] using hω

omit [SeparableSpace Φ] [SeparableSpace K] in
private lemma sfPrefix_ae_of_base_ae
    (_hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa)
    (v : ℕ) {R : (Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p)) → Prop}
    (hR : ∀ᵐ pr₁ ∂((Measure.pi fun _ : Fin v ↦ sfBaseStep p M).prod
      ((Measure.count : Measure X).prod volume)), R pr₁) :
    ∀ᵐ ω ∂(sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀),
      R (fun i : Fin v ↦ ω i.1, (ω v).1) := by
  let μ := sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let ν₀ : Measure (Fin v → SpgZ p X Ξ) := Measure.pi (fun _ : Fin v ↦ sfBaseStep p M)
  let μA : Measure (X × EuclideanSpace ℝ (Fin p)) := (Measure.count : Measure X).prod volume
  let ν₁ : Measure (Fin (v + 1) → SpgZ p X Ξ) := Measure.pi (fun _ : Fin (v + 1) ↦ sfBaseStep p M)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (v + 1) ↦ SpgZ p X Ξ) (Fin.last v)).symm
  let proj : (Fin (v + 1) → SpgZ p X Ξ) →
      (Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p)) :=
    fun q ↦ (Fin.init q, (q (Fin.last v)).1)
  let emb : ((Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p))) × Ξ →
      Fin (v + 1) → SpgZ p X Ξ :=
    fun pr ↦ e ((pr.1.2, pr.2), pr.1.1)
  have hproj_m : Measurable proj :=
    (Measurable.of_eval fun i : Fin v ↦ measurable_pi_apply i.castSucc).prodMk
      (measurable_fst.comp (measurable_pi_apply (Fin.last v)))
  have hemb_mp : MeasurePreserving emb ((ν₀.prod μA).prod M.noiseLaw) ν₁ := by
    have hp1 : MeasurePreserving (MeasurableEquiv.prodAssoc :
        ((Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p))) × Ξ ≃ᵐ
          (Fin v → SpgZ p X Ξ) × SpgZ p X Ξ)
        ((ν₀.prod μA).prod M.noiseLaw) (ν₀.prod (sfBaseStep p M)) := by
      rw [sfBaseStep_def]
      exact MeasureTheory.measurePreserving_prodAssoc ν₀ μA M.noiseLaw
    have hp2 : MeasurePreserving Prod.swap (ν₀.prod (sfBaseStep p M))
        ((sfBaseStep p M).prod ν₀) := Measure.measurePreserving_swap
    have hp3 : MeasurePreserving e ((sfBaseStep p M).prod ν₀) ν₁ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (v + 1) ↦ sfBaseStep p M)
        (Fin.last v)).symm
    exact hp3.comp (hp2.comp hp1)
  have he_eq : ∀ q₀ a ξ, e ((a, ξ), q₀) = Fin.snoc q₀ (a, ξ) := fun q₀ a ξ ↦ by
    funext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [e, MeasurableEquiv.piFinSuccAbove]
  have hemb_proj : ∀ pr : ((Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p))) × Ξ,
      proj (emb pr) = pr.1 := fun ⟨⟨q₀, a⟩, ξ⟩ ↦ by
    simp [proj, emb, he_eq, Fin.init_snoc, Fin.snoc_last]
  have hmap_proj : ν₁.map proj = ν₀.prod μA := by
    rw [← hemb_mp.map_eq, Measure.map_map hproj_m hemb_mp.measurable,
      show proj ∘ emb = Prod.fst from funext hemb_proj,
      (MeasureTheory.measurePreserving_fst (μ := ν₀.prod μA) (ν := M.noiseLaw)).map_eq]
  have hae_ν₁ : ∀ᵐ q ∂ν₁, R (proj q) := by
    refine ae_of_ae_map hproj_m.aemeasurable ?_
    rwa [hmap_proj]
  have hω_proj : Measurable (fun ω : ℕ → SpgZ p X Ξ ↦ fun k : Fin (v + 1) ↦ ω k.1) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.1
  have hpush : μ.map (fun ω (k : Fin (v + 1)) ↦ ω k.1) =
      ν₁.withDensity (fun q ↦ ENNReal.ofReal
        (sfPrefixDensity M (P.disc φ₀) (P.cont κ₀) s₀ q)) :=
    sfTrajMeasure_map_prefix M (P.disc φ₀) (P.cont κ₀) s₀ (v + 1)
  have hae_wd := (MeasureTheory.withDensity_absolutelyContinuous ν₁ (fun q ↦
    ENNReal.ofReal (sfPrefixDensity M (P.disc φ₀) (P.cont κ₀) s₀ q))).ae_le hae_ν₁
  rw [← hpush] at hae_wd
  refine (ae_of_ae_map hω_proj.aemeasurable hae_wd).mono fun ω hω ↦ ?_
  have hinit : Fin.init (fun k : Fin (v + 1) ↦ ω k.1) = fun i : Fin v ↦ ω i.1 := rfl
  simpa only [proj, hinit, Fin.val_last] using hω

private lemma joint_tsum_sf_fderiv
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa) :
    HasFDerivAt (fun z : WithLp 2 (Φ × K) ↦ sfObjectiveJ P M γ s₀ (WithLp.ofLp z))
      (toDual ℝ (WithLp 2 (Φ × K)) (WithLp.toLp 2
        (∑' t : ℕ, γ ^ t • sfStageGradPhi M P s₀ t φ₀ κ₀,
         ∑' t : ℕ, γ ^ t • sfStageGradKappa M P s₀ t φ₀ κ₀)))
      (WithLp.toLp 2 (φ₀, κ₀)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  let D : WithLp 2 (Φ × K) →L[ℝ] StrongDual ℝ (WithLp 2 (Φ × K)) :=
    (toDual ℝ (WithLp 2 (Φ × K))).toContinuousLinearEquiv.toContinuousLinearMap
  let S := e ⁻¹' (U_Φ ×ˢ U_K)
  let z₀ := WithLp.toLp 2 (φ₀, κ₀)
  let A : ℝ := B_c * (B_phi + B_kappa)
  let u : ℕ → ℝ := fun t ↦ γ ^ t * (((t : ℝ) + 1) * A + 0)
  have hu : Summable u := summable_geom_mul_linear hReg.gamma_nonneg hReg.gamma_lt_one A 0
  have hS_open : IsOpen S := (hReg.isOpen_U_phi.prod hReg.isOpen_U_kappa).preimage e.continuous
  have hS_conn : IsPreconnected S := by
    have hprod : IsPreconnected (U_Φ ×ˢ U_K) :=
      hReg.isPreconnected_U_phi.prod hReg.isPreconnected_U_kappa
    have him : e.symm '' (U_Φ ×ˢ U_K) = S := by
      ext z; simp only [S, e, Set.mem_image, Set.mem_preimage, Set.mem_prod,
        WithLp.prodContinuousLinearEquiv_apply, Prod.exists]
      exact ⟨fun ⟨a, b, hab, hz⟩ ↦ by subst hz; simpa using hab,
        fun h ↦ ⟨(WithLp.ofLp z).1, (WithLp.ofLp z).2, h,
          WithLp.ofLp_injective (p := 2) rfl⟩⟩
    rw [← him]
    exact hprod.image e.symm e.symm.continuous.continuousOn
  let f : ℕ → WithLp 2 (Φ × K) → ℝ := fun t z ↦
    γ ^ t * ∫ ω, sfStepCost M s₀ ω t ∂(sfTrajMeasure M (P.disc (WithLp.ofLp z).1)
      (P.cont (WithLp.ofLp z).2) s₀)
  let gvec : ℕ → WithLp 2 (Φ × K) → WithLp 2 (Φ × K) := fun t z ↦
    WithLp.toLp 2 (γ ^ t • sfStageGradPhi M P s₀ t (WithLp.ofLp z).1 (WithLp.ofLp z).2,
      γ ^ t • sfStageGradKappa M P s₀ t (WithLp.ofLp z).1 (WithLp.ofLp z).2)
  let f' : ℕ → WithLp 2 (Φ × K) → StrongDual ℝ (WithLp 2 (Φ × K)) := fun t z ↦
    toDual ℝ (WithLp 2 (Φ × K)) (gvec t z)
  have hf_diff : ∀ t z, z ∈ S → HasFDerivAt (f t) (f' t z) z := fun t z hz ↦ by
    have hz' : (WithLp.ofLp z).1 ∈ U_Φ ∧ (WithLp.ofLp z).2 ∈ U_K := by simpa [S, e] using hz
    have hst := (hasFDerivAt_sfStageExpectedCost hReg t hz'.1 hz'.2).const_mul (γ ^ t)
    refine hst.congr_fderiv ?_
    ext1 w
    simp only [f', gvec, smul_apply, toDual_apply_apply, WithLp.prod_inner_apply,
      inner_smul_left, smul_eq_mul, starRingEnd_apply, star_trivial]
    ring
  have hf_bd : ∀ t z, z ∈ S → ‖f' t z‖ ≤ u t := fun t z hz ↦ by
    have hz' : (WithLp.ofLp z).1 ∈ U_Φ ∧ (WithLp.ofLp z).2 ∈ U_K := by simpa [S, e] using hz
    obtain ⟨hb1, hb2⟩ := sfStageGrad_bounds hReg hz'.1 hz'.2 t
    rw [show f' t z = toDual ℝ (WithLp 2 (Φ × K)) (gvec t z) from rfl,
      (toDual ℝ (WithLp 2 (Φ × K))).norm_map]
    have hlp : ∀ (a : Φ) (b : K), ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b ↦ by
      rw [← Real.sqrt_sq (add_nonneg (norm_nonneg a) (norm_nonneg b)),
        ← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_; rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2; nlinarith [norm_nonneg a, norm_nonneg b]
    have hn1 : ‖γ ^ t • sfStageGradPhi M P s₀ t (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ≤
        γ ^ t * (((t : ℝ) + 1) * B_c * B_phi) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      exact mul_le_mul_of_nonneg_left hb1 (pow_nonneg hReg.gamma_nonneg t)
    have hn2 : ‖γ ^ t • sfStageGradKappa M P s₀ t (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ≤
        γ ^ t * (((t : ℝ) + 1) * B_c * B_kappa) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      exact mul_le_mul_of_nonneg_left hb2 (pow_nonneg hReg.gamma_nonneg t)
    refine (hlp _ _).trans ((add_le_add hn1 hn2).trans_eq ?_)
    dsimp only [u, A]; ring
  have hz₀_mem : z₀ ∈ S := by simp [S, e, z₀, hReg.mem_U_phi, hReg.mem_U_kappa]
  have hf0_sum : Summable (fun t ↦ f t z₀) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hReg.gamma_nonneg
      hReg.gamma_lt_one).mul_right B_c) fun t ↦ by
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hReg.gamma_nonneg t)
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := B_c) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, sfStepCost_apply]; exact hReg.hasBoundedCost.abs_cost_le _ _ _)).trans
        (by simp)
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu hS_open hS_conn hf_diff hf_bd hz₀_mem
    hf0_sum hz₀_mem
  have hobj : (fun z : WithLp 2 (Φ × K) ↦ sfObjectiveJ P M γ s₀ (WithLp.ofLp z)) =
      fun z ↦ ∑' t, f t z := funext fun z ↦ by
    rw [sfObjectiveJ_apply]
    exact sfValueFn_eq_tsum M hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one _ _ s₀
  rw [hobj]
  refine htsum.congr_fderiv ?_
  have hs_phi : Summable (fun t : ℕ ↦ γ ^ t • sfStageGradPhi M P s₀ t φ₀ κ₀) :=
    Summable.of_norm_bounded
      (summable_geom_mul_linear hReg.gamma_nonneg hReg.gamma_lt_one (B_c * B_phi) 0) fun t ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
        exact (mul_le_mul_of_nonneg_left
          (sfStageGrad_bounds hReg hReg.mem_U_phi hReg.mem_U_kappa t).1
          (pow_nonneg hReg.gamma_nonneg t)).trans_eq (by ring)
  have hs_kap : Summable (fun t : ℕ ↦ γ ^ t • sfStageGradKappa M P s₀ t φ₀ κ₀) :=
    Summable.of_norm_bounded
      (summable_geom_mul_linear hReg.gamma_nonneg hReg.gamma_lt_one (B_c * B_kappa) 0) fun t ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
        exact (mul_le_mul_of_nonneg_left
          (sfStageGrad_bounds hReg hReg.mem_U_phi hReg.mem_U_kappa t).2
          (pow_nonneg hReg.gamma_nonneg t)).trans_eq (by ring)
  let inlL : Φ →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inl ℝ Φ K)
  let inrL : K →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inr ℝ Φ K)
  have hdec : (fun t : ℕ ↦ gvec t z₀) = fun t ↦
      inlL (γ ^ t • sfStageGradPhi M P s₀ t φ₀ κ₀) +
      inrL (γ ^ t • sfStageGradKappa M P s₀ t φ₀ κ₀) :=
    funext fun t ↦ WithLp.ofLp_injective (p := 2) (by ext <;> simp [gvec, z₀, inlL, inrL, e])
  have hsum_g : (∑' t : ℕ, gvec t z₀) = WithLp.toLp 2
      (∑' t : ℕ, γ ^ t • sfStageGradPhi M P s₀ t φ₀ κ₀,
       ∑' t : ℕ, γ ^ t • sfStageGradKappa M P s₀ t φ₀ κ₀) := by
    rw [hdec, (inlL.hasSum hs_phi.hasSum).summable.tsum_add (inrL.hasSum hs_kap.hasSum).summable,
      ← inlL.map_tsum hs_phi, ← inrL.map_tsum hs_kap]
    exact WithLp.ofLp_injective (p := 2) (by ext <;> simp [inlL, inrL, e])
  have hsum_gvec : Summable (fun t : ℕ ↦ gvec t z₀) := by
    rw [hdec]
    exact (inlL.hasSum hs_phi.hasSum).summable.add (inrL.hasSum hs_kap.hasSum).summable
  change ∑' t : ℕ, D (gvec t z₀) = D _
  rw [← D.map_tsum hsum_gvec, hsum_g]

omit [SeparableSpace K] in
private lemma tsum_sfStageGradPhi_eq
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa) :
    (∑' t : ℕ, γ ^ t • sfStageGradPhi M P s₀ t φ₀ κ₀) =
      sfPolicyGradPhi M P γ s₀ (φ₀, κ₀) := by
  let μ := sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let scPhi (ω : ℕ → SpgZ p X Ξ) (v : ℕ) : Φ :=
    sfLogScorePhi P φ₀ (sfTrajState M s₀ ω v) (ω v).1
  have hsc_sm : ∀ v : ℕ, AEStronglyMeasurable (fun ω ↦ scPhi ω v) μ := fun v ↦ by
    have hae := aestronglyMeasurable_gradient_of_ae_diff (μ := μ) (fun φ' ↦ by
        have hxt : Measurable (fun ω : ℕ → SpgZ p X Ξ ↦ (ω v).1.1) :=
          measurable_fst.comp (measurable_fst.comp (measurable_pi_apply v))
        have hst : Measurable (fun ω : ℕ → SpgZ p X Ξ ↦ sfTrajState M s₀ ω v) :=
          (measurable_sfTrajState M v).comp ((measurable_const (a := s₀)).prodMk measurable_id)
        exact (measurable_sfCase hxt fun x ↦ (P.disc φ').measurable_prob x |>.comp hst).log)
      (Eventually.of_forall fun _ ↦ (hReg.differentiableAt_prob_phi φ₀ hReg.mem_U_phi _ _).log
        (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne')
    simpa only [scPhi, sfLogScorePhi_apply] using hae
  have hsc_bd : ∀ᵐ ω ∂μ, ∀ v : ℕ, ‖scPhi ω v‖ ≤ B_phi := Eventually.of_forall fun ω v ↦ by
    dsimp only [scPhi]; rw [sfLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
    exact hReg.norm_fderiv_log_prob_phi_le φ₀ hReg.mem_U_phi _ _
  have hsc_psi : ∀ v : ℕ, ∃ (ψ : (Fin v → SpgZ p X Ξ) → (X × EuclideanSpace ℝ (Fin p)) → Φ),
      StronglyMeasurable (fun pr : (Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p)) ↦
        ψ pr.1 pr.2) ∧
      (∀ q a, ‖ψ q a‖ ≤ B_phi) ∧
      (∀ᵐ ω ∂μ, scPhi ω v = ψ (fun i : Fin v ↦ ω i.1) (ω v).1) := fun v ↦ by
    let ν₀ : Measure (Fin v → SpgZ p X Ξ) := Measure.pi (fun _ : Fin v ↦ sfBaseStep p M)
    let μA : Measure (X × EuclideanSpace ℝ (Fin p)) := (Measure.count : Measure X).prod volume
    let raw : (Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p)) → Φ := fun pr₁ ↦
      sfLogScorePhi P φ₀ (sfPrefixState M s₀ pr₁.1 v le_rfl) pr₁.2
    have hraw_sm : AEStronglyMeasurable raw (ν₀.prod μA) := by
      have hst : Measurable (fun pr₁ : (Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p)) ↦
          sfPrefixState M s₀ pr₁.1 v le_rfl) :=
        (measurable_sfPrefixState M v le_rfl).comp
          ((measurable_const (a := s₀)).prodMk measurable_fst)
      have hm_log : ∀ φ', Measurable (fun pr₁ :
          (Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p)) ↦
          Real.log ((P.disc φ').prob (sfPrefixState M s₀ pr₁.1 v le_rfl) pr₁.2.1)) := fun φ' ↦
        (measurable_sfCase (measurable_fst.comp measurable_snd) fun x ↦
          ((P.disc φ').measurable_prob x).comp hst).log
      have hae := aestronglyMeasurable_gradient_of_ae_diff (μ := ν₀.prod μA) hm_log
        (Eventually.of_forall fun _ ↦ (hReg.differentiableAt_prob_phi φ₀ hReg.mem_U_phi _ _).log
          (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne')
      simpa only [raw, sfLogScorePhi_apply] using hae
    let ψ : (Fin v → SpgZ p X Ξ) → (X × EuclideanSpace ℝ (Fin p)) → Φ := fun q₀ a ↦
      let g := hraw_sm.mk raw (q₀, a)
      if ‖g‖ ≤ B_phi then g else 0
    refine ⟨ψ, ?_, ?_, ?_⟩
    · have hsm := hraw_sm.stronglyMeasurable_mk
      have hm_set : MeasurableSet
          {pr : (Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p)) |
            ‖hraw_sm.mk raw pr‖ ≤ B_phi} := hsm.norm.measurable measurableSet_Iic
      exact hsm.ite hm_set stronglyMeasurable_const
    · intro q₀ a; dsimp only [ψ]; split_ifs with h
      · exact h
      · simpa using hReg.score_phi_nonneg
    · have hae_eq_base : ∀ᵐ pr₁ ∂(ν₀.prod μA), raw pr₁ = ψ pr₁.1 pr₁.2 := by
        filter_upwards [hraw_sm.ae_eq_mk] with pr₁ hmk
        have hbd : ‖hraw_sm.mk raw pr₁‖ ≤ B_phi := by
          rw [← hmk]; dsimp only [raw]
          rw [sfLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
          exact hReg.norm_fderiv_log_prob_phi_le φ₀ hReg.mem_U_phi _ _
        simp [ψ, hbd, hmk]
      refine (sfPrefix_ae_of_base_ae hReg v hae_eq_base).mono fun ω hω ↦ ?_
      simpa only [scPhi, raw, sfPrefixState_eq_sfTrajState M s₀ ω v le_rfl] using hω
  simpa only [sfStageGradPhi_def, sfPolicyGradPhi_def] using
    integral_tsum_tower_sf_eq hReg hReg.score_phi_nonneg hsc_sm hsc_bd hsc_psi

omit [SeparableSpace Φ] in
private lemma tsum_sfStageGradKappa_eq
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa) :
    (∑' t : ℕ, γ ^ t • sfStageGradKappa M P s₀ t φ₀ κ₀) =
      sfPolicyGradKappa M P γ s₀ (φ₀, κ₀) := by
  let μ := sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let scK (ω : ℕ → SpgZ p X Ξ) (v : ℕ) : K :=
    sfLogScoreKappa P κ₀ (sfTrajState M s₀ ω v) (ω v).1
  have hae_ω := sfTraj_ae_regular_cont hReg
  have hsc_sm : ∀ v : ℕ, AEStronglyMeasurable (fun ω ↦ scK ω v) μ := fun v ↦ by
    have ha := measurable_fst.comp (measurable_pi_apply (X := fun _ : ℕ ↦ SpgZ p X Ξ) v)
    have hst : Measurable (fun ω : ℕ → SpgZ p X Ξ ↦ sfTrajState M s₀ ω v) :=
      (measurable_sfTrajState M v).comp ((measurable_const (a := s₀)).prodMk measurable_id)
    have hm_log : ∀ κ', Measurable (fun ω : ℕ → SpgZ p X Ξ ↦
        Real.log ((P.cont κ').density (sfTrajState M s₀ ω v) (ω v).1.1 (ω v).1.2)) := fun κ' ↦
      (measurable_sfCase (measurable_fst.comp ha) fun x ↦
        ((P.cont κ').measurable_density x).comp (hst.prodMk (measurable_snd.comp ha))).log
    have hae := aestronglyMeasurable_gradient_of_ae_diff (μ := μ) hm_log
      (hae_ω.mono fun ω hω ↦ (hω v κ₀ hReg.mem_U_kappa).2.1.log
        (hω v κ₀ hReg.mem_U_kappa).1.ne')
    simpa only [scK, sfLogScoreKappa_apply] using hae
  have hsc_bd : ∀ᵐ ω ∂μ, ∀ v : ℕ, ‖scK ω v‖ ≤ B_kappa :=
    hae_ω.mono fun ω hω v ↦ by
      dsimp only [scK]
      rw [sfLogScoreKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv]
      exact (hω v κ₀ hReg.mem_U_kappa).2.2
  have hsc_psi : ∀ v : ℕ, ∃ (ψ : (Fin v → SpgZ p X Ξ) → (X × EuclideanSpace ℝ (Fin p)) → K),
      StronglyMeasurable (fun pr : (Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p)) ↦
        ψ pr.1 pr.2) ∧
      (∀ q a, ‖ψ q a‖ ≤ B_kappa) ∧
      (∀ᵐ ω ∂μ, scK ω v = ψ (fun i : Fin v ↦ ω i.1) (ω v).1) := fun v ↦ by
    let ν₀ : Measure (Fin v → SpgZ p X Ξ) := Measure.pi (fun _ : Fin v ↦ sfBaseStep p M)
    let μA : Measure (X × EuclideanSpace ℝ (Fin p)) := (Measure.count : Measure X).prod volume
    let ν₁ : Measure (Fin (v + 1) → SpgZ p X Ξ) :=
      Measure.pi (fun _ : Fin (v + 1) ↦ sfBaseStep p M)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (v + 1) ↦ SpgZ p X Ξ) (Fin.last v)).symm
    let emb : ((Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p))) × Ξ →
        Fin (v + 1) → SpgZ p X Ξ :=
      fun pr ↦ e ((pr.1.2, pr.2), pr.1.1)
    have hemb_mp : MeasurePreserving emb ((ν₀.prod μA).prod M.noiseLaw) ν₁ := by
      have hp1 : MeasurePreserving (MeasurableEquiv.prodAssoc :
          ((Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p))) × Ξ ≃ᵐ
            (Fin v → SpgZ p X Ξ) × SpgZ p X Ξ)
          ((ν₀.prod μA).prod M.noiseLaw) (ν₀.prod (sfBaseStep p M)) := by
        rw [sfBaseStep_def]
        exact MeasureTheory.measurePreserving_prodAssoc ν₀ μA M.noiseLaw
      have hp2 : MeasurePreserving Prod.swap (ν₀.prod (sfBaseStep p M))
          ((sfBaseStep p M).prod ν₀) := Measure.measurePreserving_swap
      have hp3 : MeasurePreserving e ((sfBaseStep p M).prod ν₀) ν₁ :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (v + 1) ↦ sfBaseStep p M)
          (Fin.last v)).symm
      exact hp3.comp (hp2.comp hp1)
    have he_eq : ∀ q₀ a ξ, e ((a, ξ), q₀) = Fin.snoc q₀ (a, ξ) := fun q₀ a ξ ↦ by
      funext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [e, MeasurableEquiv.piFinSuccAbove]
    have hae_base : ∀ᵐ pr₁ ∂(ν₀.prod μA),
        0 < (P.cont κ₀).density (sfPrefixState M s₀ pr₁.1 v le_rfl) pr₁.2.1 pr₁.2.2 ∧
        DifferentiableAt ℝ (fun κ' ↦ (P.cont κ').density
          (sfPrefixState M s₀ pr₁.1 v le_rfl) pr₁.2.1 pr₁.2.2) κ₀ ∧
        ‖fderiv ℝ (fun κ' ↦ Real.log ((P.cont κ').density
          (sfPrefixState M s₀ pr₁.1 v le_rfl) pr₁.2.1 pr₁.2.2)) κ₀‖ ≤ B_kappa := by
      have h1 := hemb_mp.quasiMeasurePreserving.ae ((hReg.ae_regular_cont v).mono fun q hq ↦
        hq (Fin.last v) κ₀ hReg.mem_U_kappa)
      have h2 := Measure.ae_ae_of_ae_prod h1
      refine h2.mono fun pr₁ hpr₁ ↦ ?_
      obtain ⟨ξ, hξ⟩ := hpr₁.exists
      have hst_eq : sfPrefixState M s₀ (emb (pr₁, ξ)) v (Nat.le_succ v) =
          sfPrefixState M s₀ pr₁.1 v le_rfl := by
        rw [show emb (pr₁, ξ) = Fin.snoc pr₁.1 (pr₁.2, ξ) from he_eq pr₁.1 pr₁.2 ξ]
        exact sfPrefixState_snoc_le_spg s₀ pr₁.1 (pr₁.2, ξ) v le_rfl
      have hl_eq : emb (pr₁, ξ) (Fin.last v) = (pr₁.2, ξ) := by
        simp [emb, he_eq]
      simp only [Fin.val_last] at hξ
      rw [hst_eq, hl_eq] at hξ
      exact hξ
    let raw : (Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p)) → K := fun pr₁ ↦
      sfLogScoreKappa P κ₀ (sfPrefixState M s₀ pr₁.1 v le_rfl) pr₁.2
    have hraw_sm : AEStronglyMeasurable raw (ν₀.prod μA) := by
      have hst : Measurable (fun pr₁ : (Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p)) ↦
          sfPrefixState M s₀ pr₁.1 v le_rfl) :=
        (measurable_sfPrefixState M v le_rfl).comp
          ((measurable_const (a := s₀)).prodMk measurable_fst)
      have hm_log : ∀ κ', Measurable (fun pr₁ :
          (Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p)) ↦
          Real.log ((P.cont κ').density (sfPrefixState M s₀ pr₁.1 v le_rfl) pr₁.2.1 pr₁.2.2)) :=
        fun κ' ↦ (measurable_sfCase (measurable_fst.comp measurable_snd) fun x ↦
          ((P.cont κ').measurable_density x).comp
            (hst.prodMk (measurable_snd.comp measurable_snd))).log
      have hae := aestronglyMeasurable_gradient_of_ae_diff (μ := ν₀.prod μA) hm_log
        (hae_base.mono fun _ h ↦ h.2.1.log h.1.ne')
      simpa only [raw, sfLogScoreKappa_apply] using hae
    let ψ : (Fin v → SpgZ p X Ξ) → (X × EuclideanSpace ℝ (Fin p)) → K := fun q₀ a ↦
      let g := hraw_sm.mk raw (q₀, a)
      if ‖g‖ ≤ B_kappa then g else 0
    refine ⟨ψ, ?_, ?_, ?_⟩
    · have hsm := hraw_sm.stronglyMeasurable_mk
      have hm_set : MeasurableSet
          {pr : (Fin v → SpgZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p)) |
            ‖hraw_sm.mk raw pr‖ ≤ B_kappa} := hsm.norm.measurable measurableSet_Iic
      exact hsm.ite hm_set stronglyMeasurable_const
    · intro q₀ a; dsimp only [ψ]; split_ifs with h
      · exact h
      · simpa using hReg.score_kappa_nonneg
    · have hae_eq_base : ∀ᵐ pr₁ ∂(ν₀.prod μA), raw pr₁ = ψ pr₁.1 pr₁.2 := by
        filter_upwards [hraw_sm.ae_eq_mk, hae_base] with pr₁ hmk hok
        have hbd : ‖hraw_sm.mk raw pr₁‖ ≤ B_kappa := by
          rw [← hmk]; dsimp only [raw]
          rw [sfLogScoreKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv]
          exact hok.2.2
        simp [ψ, hbd, hmk]
      refine (sfPrefix_ae_of_base_ae hReg v hae_eq_base).mono fun ω hω ↦ ?_
      simpa only [scK, raw, sfPrefixState_eq_sfTrajState M s₀ ω v le_rfl] using hω
  simpa only [sfStageGradKappa_def, sfPolicyGradKappa_def] using
    integral_tsum_tower_sf_eq hReg hReg.score_kappa_nonneg hsc_sm hsc_bd hsc_psi

/-- Vector decomposition `sfPolicyGrad = WithLp.toLp 2 (sfPolicyGradPhi, sfPolicyGradKappa)`
under `HasStochasticSFRegularity`. -/
theorem sfPolicyGrad_eq
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa) :
    sfPolicyGrad M P γ s₀ (WithLp.toLp 2 (φ₀, κ₀)) =
      WithLp.toLp 2 (sfPolicyGradPhi M P γ s₀ (φ₀, κ₀), sfPolicyGradKappa M P γ s₀ (φ₀, κ₀)) := by
  let μ := sfTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  let inlLp : Φ →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inl ℝ Φ K)
  let inrLp : K →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inr ℝ Φ K)
  have hsum_pair : ∀ (u : Φ) (v : K), inlLp u + inrLp v = WithLp.toLp 2 (u, v) := fun u v ↦
    WithLp.ofLp_injective (p := 2) (by ext <;> simp [inlLp, inrLp, e])
  let termPhi (t : ℕ) (ω : ℕ → SpgZ p X Ξ) : Φ :=
    (γ ^ t * sfActionValueFn M γ (P.disc φ₀) (P.cont κ₀) (sfTrajState M s₀ ω t) (ω t).1) •
      sfLogScorePhi P φ₀ (sfTrajState M s₀ ω t) (ω t).1
  let termKap (t : ℕ) (ω : ℕ → SpgZ p X Ξ) : K :=
    (γ ^ t * sfActionValueFn M γ (P.disc φ₀) (P.cont κ₀) (sfTrajState M s₀ ω t) (ω t).1) •
      sfLogScoreKappa P κ₀ (sfTrajState M s₀ ω t) (ω t).1
  have hae_ω := sfTraj_ae_regular_cont hReg
  have hPhi_sm : ∀ t : ℕ, AEStronglyMeasurable (termPhi t) μ := fun t ↦ by
    have hae := aestronglyMeasurable_gradient_of_ae_diff (μ := μ) (fun φ' ↦ by
        have hxt : Measurable (fun ω : ℕ → SpgZ p X Ξ ↦ (ω t).1.1) :=
          measurable_fst.comp (measurable_fst.comp (measurable_pi_apply t))
        have hst : Measurable (fun ω : ℕ → SpgZ p X Ξ ↦ sfTrajState M s₀ ω t) :=
          (measurable_sfTrajState M t).comp ((measurable_const (a := s₀)).prodMk measurable_id)
        exact (measurable_sfCase hxt fun x ↦ (P.disc φ').measurable_prob x |>.comp hst).log)
      (Eventually.of_forall fun _ ↦ (hReg.differentiableAt_prob_phi φ₀ hReg.mem_U_phi _ _).log
        (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne')
    exact ((measurable_const.mul
      (measurable_sfTraj_actionValueFn hReg t)).aestronglyMeasurable).smul
      (by simpa only [sfLogScorePhi_apply] using hae)
  have hKap_sm : ∀ t : ℕ, AEStronglyMeasurable (termKap t) μ := fun t ↦ by
    have ha := measurable_fst.comp (measurable_pi_apply (X := fun _ : ℕ ↦ SpgZ p X Ξ) t)
    have hst : Measurable (fun ω : ℕ → SpgZ p X Ξ ↦ sfTrajState M s₀ ω t) :=
      (measurable_sfTrajState M t).comp ((measurable_const (a := s₀)).prodMk measurable_id)
    have hm_log : ∀ κ', Measurable (fun ω : ℕ → SpgZ p X Ξ ↦
        Real.log ((P.cont κ').density (sfTrajState M s₀ ω t) (ω t).1.1 (ω t).1.2)) := fun κ' ↦
      (measurable_sfCase (measurable_fst.comp ha) fun x ↦
        ((P.cont κ').measurable_density x).comp (hst.prodMk (measurable_snd.comp ha))).log
    have hae := aestronglyMeasurable_gradient_of_ae_diff (μ := μ) hm_log
      (hae_ω.mono fun ω hω ↦ (hω t κ₀ hReg.mem_U_kappa).2.1.log
        (hω t κ₀ hReg.mem_U_kappa).1.ne')
    exact ((measurable_const.mul
      (measurable_sfTraj_actionValueFn hReg t)).aestronglyMeasurable).smul
      (by simpa only [sfLogScoreKappa_apply] using hae)
  have hPhi_bd : ∀ t : ℕ, ∀ᵐ ω ∂μ, ‖termPhi t ω‖ ≤ γ ^ t * (B_c / (1 - γ) * B_phi) :=
    fun t ↦ Eventually.of_forall fun ω ↦ by
      dsimp only [termPhi]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
        sfLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_sfActionValueFn_le_spg hReg _ _)
          (pow_nonneg hReg.gamma_nonneg t)) (hReg.norm_fderiv_log_prob_phi_le φ₀ hReg.mem_U_phi _ _)
        (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
          (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
        (by ring)
  have hKap_bd : ∀ t : ℕ, ∀ᵐ ω ∂μ, ‖termKap t ω‖ ≤ γ ^ t * (B_c / (1 - γ) * B_kappa) :=
    fun t ↦ hae_ω.mono fun ω hω ↦ by
      dsimp only [termKap]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
        sfLogScoreKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_sfActionValueFn_le_spg hReg _ _)
          (pow_nonneg hReg.gamma_nonneg t)) (hω t κ₀ hReg.mem_U_kappa).2.2
        (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
          (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
        (by ring)
  have hPhi_int : Integrable (fun ω ↦ ∑' t : ℕ, termPhi t ω) μ :=
    integrable_tsum_geom_bound_spg hReg.gamma_nonneg hReg.gamma_lt_one (B_c / (1 - γ) * B_phi)
      hPhi_sm hPhi_bd
  have hKap_int : Integrable (fun ω ↦ ∑' t : ℕ, termKap t ω) μ :=
    integrable_tsum_geom_bound_spg hReg.gamma_nonneg hReg.gamma_lt_one (B_c / (1 - γ) * B_kappa)
      hKap_sm hKap_bd
  have hae_split : ∀ᵐ ω ∂μ, (∑' t : ℕ, (γ ^ t * sfActionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (sfTrajState M s₀ ω t) (ω t).1) •
        sfJointLogScore P (WithLp.toLp 2 (φ₀, κ₀)) (sfTrajState M s₀ ω t) (ω t).1) =
      inlLp (∑' t : ℕ, termPhi t ω) + inrLp (∑' t : ℕ, termKap t ω) := by
    have h1 := ae_all_iff.2 hPhi_bd
    have h2 := ae_all_iff.2 hKap_bd
    filter_upwards [hae_ω, h1, h2] with ω hω hb1 hb2
    have hs1 : Summable (fun t : ℕ ↦ termPhi t ω) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hReg.gamma_nonneg
        hReg.gamma_lt_one).mul_right (B_c / (1 - γ) * B_phi)) hb1
    have hs2 : Summable (fun t : ℕ ↦ termKap t ω) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hReg.gamma_nonneg
        hReg.gamma_lt_one).mul_right (B_c / (1 - γ) * B_kappa)) hb2
    have hterm : (fun t : ℕ ↦ (γ ^ t * sfActionValueFn M γ (P.disc φ₀) (P.cont κ₀)
          (sfTrajState M s₀ ω t) (ω t).1) •
          sfJointLogScore P (WithLp.toLp 2 (φ₀, κ₀)) (sfTrajState M s₀ ω t) (ω t).1) =
        fun t ↦ inlLp (termPhi t ω) + inrLp (termKap t ω) := funext fun t ↦ by
      rw [sfJointLogScore_eq P _ _ (hReg.prob_pos φ₀ hReg.mem_U_phi _ _)
        (hReg.differentiableAt_prob_phi φ₀ hReg.mem_U_phi _ _) (hω t κ₀ hReg.mem_U_kappa).1
        (hω t κ₀ hReg.mem_U_kappa).2.1, hsum_pair]
      exact WithLp.ofLp_injective (p := 2) (by ext <;> simp [termPhi, termKap])
    rw [hterm, (inlLp.hasSum hs1.hasSum).summable.tsum_add (inrLp.hasSum hs2.hasSum).summable,
      inlLp.map_tsum hs1, inrLp.map_tsum hs2]
  rw [sfPolicyGrad_def, integral_congr_ae hae_split,
    integral_add (inlLp.integrable_comp hPhi_int) (inrLp.integrable_comp hKap_int),
    inlLp.integral_comp_comm hPhi_int, inrLp.integral_comp_comm hKap_int, hsum_pair,
    sfPolicyGradPhi_def, sfPolicyGradKappa_def]

/-- Joint Fréchet differentiability of $J_{\mathrm{SF}}(\theta)$ under `HasStochasticSFRegularity`
(`\label{eq:sf-gradient}`). -/
theorem hasFDerivAt_sfObjectiveJ
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa) :
    HasFDerivAt (fun z : WithLp 2 (Φ × K) ↦ sfObjectiveJ P M γ s₀ (WithLp.ofLp z))
      (toDual ℝ (WithLp 2 (Φ × K)) (sfPolicyGrad M P γ s₀ (WithLp.toLp 2 (φ₀, κ₀))))
      (WithLp.toLp 2 (φ₀, κ₀)) := by
  have h := joint_tsum_sf_fderiv hReg
  rwa [tsum_sfStageGradPhi_eq hReg, tsum_sfStageGradKappa_eq hReg, ← sfPolicyGrad_eq hReg] at h

/-- Joint score-function policy gradient theorem (`\label{eq:sf-gradient}`, lines 1445--1455):
$\nabla_\theta J_{\mathrm{SF}}(\theta_0) = \mathbb{E}_{\theta_0}\left[\sum_{t=0}^\infty \gamma^t
\nabla_\theta \log \pi_{\theta_0}(a_t \mid s_t)\, Q_{\pi_{\theta_0}}(s_t, a_t)\right]$. -/
theorem hasGradientAt_sfObjectiveJ
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa) :
    HasGradientAt (fun z : WithLp 2 (Φ × K) ↦ sfObjectiveJ P M γ s₀ (WithLp.ofLp z))
      (sfPolicyGrad M P γ s₀ (WithLp.toLp 2 (φ₀, κ₀))) (WithLp.toLp 2 (φ₀, κ₀)) :=
  hasFDerivAt_sfObjectiveJ hReg

/-- Discrete score-function policy gradient component wrt $\phi$ (`\label{eq:sf-gradient}`). -/
theorem hasGradientAt_sfObjectiveJ_phi
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa) :
    HasGradientAt (fun φ' ↦ sfObjectiveJ P M γ s₀ (φ', κ₀))
      (sfPolicyGradPhi M P γ s₀ (φ₀, κ₀)) φ₀ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  let inlL : Φ →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inl ℝ Φ K)
  have hφ : HasFDerivAt (fun φ' ↦ WithLp.toLp 2 (φ', κ₀)) inlL φ₀ := by
    rw [show (fun φ' ↦ WithLp.toLp 2 (φ', κ₀)) = fun φ' ↦ WithLp.toLp 2 (0, κ₀) + inlL φ' from
      funext fun _ ↦ WithLp.ofLp_injective (p := 2) (by ext <;> simp [inlL, e])]
    exact inlL.hasFDerivAt.const_add _
  have hcomp := (hasFDerivAt_sfObjectiveJ hReg).comp φ₀ hφ
  rw [sfPolicyGrad_eq hReg] at hcomp
  refine hcomp.congr_fderiv ?_
  ext1 w
  simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
  have hw : inlL w = WithLp.toLp 2 (w, (0 : K)) :=
    WithLp.ofLp_injective (p := 2) (by ext <;> simp [inlL, e])
  rw [hw, WithLp.prod_inner_apply]
  exact (congrArg (⟪sfPolicyGradPhi M P γ s₀ (φ₀, κ₀), w⟫_ℝ + ·)
    (inner_zero_right _)).trans (add_zero _)

/-- Continuous score-function policy gradient component wrt $\kappa$ (`\label{eq:sf-gradient}`). -/
theorem hasGradientAt_sfObjectiveJ_kappa
    (hReg : HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa) :
    HasGradientAt (fun κ' ↦ sfObjectiveJ P M γ s₀ (φ₀, κ'))
      (sfPolicyGradKappa M P γ s₀ (φ₀, κ₀)) κ₀ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  let inrL : K →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inr ℝ Φ K)
  have hκ : HasFDerivAt (fun κ' ↦ WithLp.toLp 2 (φ₀, κ')) inrL κ₀ := by
    rw [show (fun κ' ↦ WithLp.toLp 2 (φ₀, κ')) = fun κ' ↦ WithLp.toLp 2 (φ₀, 0) + inrL κ' from
      funext fun _ ↦ WithLp.ofLp_injective (p := 2) (by ext <;> simp [inrL, e])]
    exact inrL.hasFDerivAt.const_add _
  have hcomp := (hasFDerivAt_sfObjectiveJ hReg).comp κ₀ hκ
  rw [sfPolicyGrad_eq hReg] at hcomp
  refine hcomp.congr_fderiv ?_
  ext1 w
  simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
  have hw : inrL w = WithLp.toLp 2 ((0 : Φ), w) :=
    WithLp.ofLp_injective (p := 2) (by ext <;> simp [inrL, e])
  rw [hw, WithLp.prod_inner_apply]
  exact (congrArg (· + ⟪sfPolicyGradKappa M P γ s₀ (φ₀, κ₀), w⟫_ℝ)
    (inner_zero_right _)).trans (zero_add _)

end SFTheorems

/-! ### 2. Joint Non-Vacuity Witness (Logistic Softmax + Cauchy Continuous Policy) -/

section NonVacuityWitness

/-- Bounded-cost hybrid MDP witness (`dS = 1, p = 1, X = Fin 2, Ξ = Unit`) with trigonometric
cost and state-dependent affine-trigonometric transition. -/
def sfWitnessMDP : HybridMDP 1 1 (Fin 2) Unit where
  stateSet := Set.univ
  contActionSet _ := Set.univ
  cost s xb _ := (1 / 2 : ℝ) * Real.sin (s 0) +
    (1 / 2 : ℝ) * (if xb.1 = 1 then Real.cos (xb.2 0) else 0)
  step s xb _ := WithLp.toLp 2 fun _ ↦ Real.sin (s 0) + xb.2 0
  noiseLaw := Measure.dirac ()
  isProb_noiseLaw := inferInstance
  measurable_cost x := by
    have hs : Measurable (fun y : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Unit ↦
        Real.sin (y.1.1 0)) :=
      (Real.continuous_sin.comp ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_fst.comp continuous_fst))).measurable
    have hb : Measurable (fun y : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Unit ↦
        Real.cos (y.1.2 0)) :=
      (Real.continuous_cos.comp ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_snd.comp continuous_fst))).measurable
    by_cases hx : x = 1
    · simp only [hx, ↓reduceIte]
      exact (measurable_const.mul hs).add (measurable_const.mul hb)
    · simp only [hx, ↓reduceIte, mul_zero]
      exact (measurable_const.mul hs).add measurable_const
  measurable_step _ :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦
      (Real.continuous_sin.comp ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_fst.comp continuous_fst))).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_snd.comp continuous_fst)))).measurable
  step_mem_stateSet _ _ _ _ _ _ := Set.mem_univ _

private lemma lintegral_cauchy_shift_eq_one (c : ℝ) :
    ∫⁻ b : EuclideanSpace ℝ (Fin 1),
      ENNReal.ofReal (Real.pi⁻¹ * (1 + (b 0 - c) ^ 2)⁻¹) ∂volume = 1 := by
  have heq : (fun b : EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (Real.pi⁻¹ * (1 + (b 0 - c) ^ 2)⁻¹)) =
      (fun t : ℝ ↦ ENNReal.ofReal (Real.pi⁻¹ * (1 + (t - c) ^ 2)⁻¹)) ∘
        ((MeasurableEquiv.funUnique (Fin 1) ℝ) ∘ WithLp.ofLp) := rfl
  have hmp₁ : MeasurePreserving (@WithLp.ofLp 2 (Fin 1 → ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (volume : Measure (Fin 1 → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 1)
  have hmp₂ : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hmp := hmp₂.comp hmp₁
  have hm_f : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.pi⁻¹ * (1 + (t - c) ^ 2)⁻¹)) :=
    (measurable_const.mul (measurable_const.add ((measurable_id.sub measurable_const).pow_const
      2)).inv).ennreal_ofReal
  have hl_eq : ∫⁻ b : EuclideanSpace ℝ (Fin 1),
      ENNReal.ofReal (Real.pi⁻¹ * (1 + (b 0 - c) ^ 2)⁻¹) ∂volume =
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.pi⁻¹ * (1 + (t - c) ^ 2)⁻¹) ∂volume := by
    change ∫⁻ b : EuclideanSpace ℝ (Fin 1), (fun t : ℝ ↦
      ENNReal.ofReal (Real.pi⁻¹ * (1 + (t - c) ^ 2)⁻¹))
      ((MeasurableEquiv.funUnique (Fin 1) ℝ ∘ WithLp.ofLp) b) ∂volume = _
    exact hmp.lintegral_comp hm_f
  rw [hl_eq]
  have hint_shift : Integrable (fun t : ℝ ↦ Real.pi⁻¹ * (1 + (t - c) ^ 2)⁻¹) volume :=
    (integrable_inv_one_add_sq.comp_sub_right c).const_mul Real.pi⁻¹
  have hmp_c : MeasurePreserving (MeasurableEquiv.addRight (-c)) (volume : Measure ℝ) volume :=
    measurePreserving_add_right volume (-c)
  have hint_eq : ∫ x : ℝ, Real.pi⁻¹ * (1 + (x - c) ^ 2)⁻¹ ∂volume =
      ∫ y : ℝ, Real.pi⁻¹ * (1 + y ^ 2)⁻¹ ∂volume := by
    rw [show (fun x : ℝ ↦ Real.pi⁻¹ * (1 + (x - c) ^ 2)⁻¹) =
        fun x ↦ (fun y : ℝ ↦ Real.pi⁻¹ * (1 + y ^ 2)⁻¹) (MeasurableEquiv.addRight (-c) x) from
      funext fun x ↦ by simp [sub_eq_add_neg]]
    exact hmp_c.integral_comp' (fun y : ℝ ↦ Real.pi⁻¹ * (1 + y ^ 2)⁻¹)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_shift
    (Eventually.of_forall fun t ↦ mul_nonneg (inv_nonneg.2 Real.pi_pos.le)
      (inv_nonneg.2 (by positivity))),
    hint_eq, integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_pos.ne',
    ENNReal.ofReal_one]

/-- Parameterized logistic-softmax discrete + Cauchy continuous stochastic hybrid policy witness. -/
def sfWitnessPolicy : ParamStochasticHybridPolicy ℝ ℝ 1 1 (Fin 2) where
  disc φ :=
    { prob := fun s x ↦ if x = 0 then (1 + Real.exp (-(φ * Real.sin (s 0))))⁻¹ else
        (1 + Real.exp (φ * Real.sin (s 0)))⁻¹
      prob_nonneg := fun _ x ↦ by split_ifs <;> positivity
      prob_sum_one := fun s ↦ by
        rw [Fin.sum_univ_two]
        simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Real.exp_neg]
        have he : 0 < Real.exp (φ * Real.sin (s 0)) := Real.exp_pos _
        field_simp [he.ne']
        ring
      measurable_prob := fun x ↦ by
        have hs : Continuous (fun s : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (s 0)) :=
          Real.continuous_sin.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
        by_cases hx : x = 0
        · simp only [hx, ↓reduceIte]
          exact ((continuous_const.add
            (Real.continuous_exp.comp (continuous_const.mul hs).neg)).inv₀
            fun s ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne').measurable
        · simp only [hx, ↓reduceIte]
          exact ((continuous_const.add
            (Real.continuous_exp.comp (continuous_const.mul hs))).inv₀
            fun s ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne').measurable }
  cont κ :=
    { density := fun s x b ↦ Real.pi⁻¹ *
        (1 + (b 0 - (κ * Real.sin (s 0) + if x = 1 then 1 else 0)) ^ 2)⁻¹
      density_nonneg := fun _ _ _ ↦ mul_nonneg (inv_nonneg.2 Real.pi_pos.le)
        (inv_nonneg.2 (by positivity))
      lintegral_density_eq_one := fun s x ↦
        lintegral_cauchy_shift_eq_one (κ * Real.sin (s 0) + if x = 1 then 1 else 0)
      measurable_density := fun x ↦ by
        have hs : Continuous (fun sb : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            Real.sin (sb.1 0)) :=
          Real.continuous_sin.comp
            ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst)
        have hb : Continuous (fun sb : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            sb.2 0) := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
        exact (continuous_const.mul ((continuous_const.add
          ((hb.sub ((continuous_const.mul hs).add continuous_const)).pow 2)).inv₀
          fun _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')).measurable }

/-- Joint non-vacuity of `HasStochasticSFRegularity` for `sfWitnessMDP` and `sfWitnessPolicy` at
any $(\phi_0, \kappa_0) \in \mathbb{R} \times \mathbb{R}$ with $U_\Phi = U_K = \mathrm{univ}$ and
$\gamma = 1/2$. -/
theorem hasStochasticSFRegularity_sfWitness (s₀ : EuclideanSpace ℝ (Fin 1)) (φ₀ κ₀ : ℝ) :
    HasStochasticSFRegularity sfWitnessMDP sfWitnessPolicy (1 / 2) s₀ Set.univ Set.univ φ₀ κ₀
      1 1 1 := by
  refine HasStochasticSFRegularity.of_differentiable
    (HybridMDP.hasBoundedCost_iff.2 ⟨zero_le_one, fun s xb _ ↦ ?_⟩)
    (by norm_num) (by norm_num) isOpen_univ isPreconnected_univ (Set.mem_univ _)
    isOpen_univ isPreconnected_univ (Set.mem_univ _) zero_le_one zero_le_one
    (fun φ _ s x ↦ by dsimp [sfWitnessPolicy]; split_ifs <;> positivity)
    (fun φ _ s x ↦ ?_) (fun φ _ s x ↦ ?_)
    (fun κ _ s x b ↦ mul_pos (inv_pos.2 Real.pi_pos) (inv_pos.2 (by positivity)))
    (fun κ _ s x b ↦ ?_) (fun κ _ s x b ↦ ?_)
  · dsimp only [sfWitnessMDP]
    have h1 := Real.abs_sin_le_one (s 0)
    have h2 : |if xb.1 = 1 then Real.cos (xb.2 0) else 0| ≤ 1 := by
      split_ifs
      · exact Real.abs_cos_le_one _
      · norm_num
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      linarith)
  · dsimp only [sfWitnessPolicy]
    by_cases hx : x = 0
    · simp only [hx, ↓reduceIte]
      have hd : HasDerivAt (fun φ' : ℝ ↦ (1 + Real.exp (-(φ' * Real.sin (s 0))))⁻¹) _ φ :=
        (((((hasDerivAt_id φ).mul_const (Real.sin (s 0))).neg.exp).const_add 1).inv
          (by positivity))
      exact hd.differentiableAt
    · simp only [hx, ↓reduceIte]
      have hd : HasDerivAt (fun φ' : ℝ ↦ (1 + Real.exp (φ' * Real.sin (s 0)))⁻¹) _ φ :=
        (((((hasDerivAt_id φ).mul_const (Real.sin (s 0))).exp).const_add 1).inv (by positivity))
      exact hd.differentiableAt
  · rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
    by_cases hx : x = 0
    · have hlog : (fun φ' : ℝ ↦ Real.log ((sfWitnessPolicy.disc φ').prob s x)) =
          fun φ' ↦ (-1 : ℝ) * Real.log (1 + Real.exp ((-Real.sin (s 0)) * φ')) :=
        funext fun φ' ↦ by
          simp only [sfWitnessPolicy, hx, ↓reduceIte, Real.log_inv]
          ring_nf
      let u := (-Real.sin (s 0)) * φ
      have hd : HasDerivAt
          (fun φ' : ℝ ↦ (-1 : ℝ) * Real.log (1 + Real.exp ((-Real.sin (s 0)) * φ')))
          ((-1 : ℝ) * ((-Real.sin (s 0) * Real.exp u) / (1 + Real.exp u))) φ := by
        have hlin : HasDerivAt (fun φ' : ℝ ↦ (-Real.sin (s 0)) * φ') (-Real.sin (s 0)) φ := by
          have h := (hasDerivAt_id φ).const_mul (-Real.sin (s 0))
          rwa [mul_one] at h
        have h1 : HasDerivAt (fun φ' : ℝ ↦ 1 + Real.exp ((-Real.sin (s 0)) * φ'))
            (-Real.sin (s 0) * Real.exp u) φ :=
          ((hlin.exp).const_add 1).congr_deriv (by dsimp only [u]; ring)
        exact (h1.log (add_pos zero_lt_one (Real.exp_pos u)).ne').const_mul (-1 : ℝ)
      rw [hlog, hd.deriv]
      have he : 0 < Real.exp u := Real.exp_pos u
      have hfrac : |Real.exp u / (1 + Real.exp u)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg he.le (add_pos zero_lt_one he).le)]
        exact div_le_one_of_le₀ (by linarith) (add_pos zero_lt_one he).le
      have hsin := Real.abs_sin_le_one (s 0)
      calc
        |(-1 : ℝ) * (-Real.sin (s 0) * Real.exp u / (1 + Real.exp u))|
          = |Real.sin (s 0)| * |Real.exp u / (1 + Real.exp u)| := by
              rw [abs_mul, show |(-1 : ℝ)| = 1 by norm_num, one_mul, neg_mul, neg_div, abs_neg,
                mul_div_assoc, abs_mul]
        _ ≤ 1 * 1 := mul_le_mul hsin hfrac (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · have hlog : (fun φ' : ℝ ↦ Real.log ((sfWitnessPolicy.disc φ').prob s x)) =
          fun φ' ↦ (-1 : ℝ) * Real.log (1 + Real.exp (Real.sin (s 0) * φ')) :=
        funext fun φ' ↦ by
          simp only [sfWitnessPolicy, hx, ↓reduceIte, Real.log_inv]
          ring_nf
      let u := Real.sin (s 0) * φ
      have hd : HasDerivAt
          (fun φ' : ℝ ↦ (-1 : ℝ) * Real.log (1 + Real.exp (Real.sin (s 0) * φ')))
          ((-1 : ℝ) * ((Real.sin (s 0) * Real.exp u) / (1 + Real.exp u))) φ := by
        have hlin : HasDerivAt (fun φ' : ℝ ↦ Real.sin (s 0) * φ') (Real.sin (s 0)) φ := by
          have h := (hasDerivAt_id φ).const_mul (Real.sin (s 0))
          rwa [mul_one] at h
        have h1 : HasDerivAt (fun φ' : ℝ ↦ 1 + Real.exp (Real.sin (s 0) * φ'))
            (Real.sin (s 0) * Real.exp u) φ :=
          ((hlin.exp).const_add 1).congr_deriv (by dsimp only [u]; ring)
        exact (h1.log (add_pos zero_lt_one (Real.exp_pos u)).ne').const_mul (-1 : ℝ)
      rw [hlog, hd.deriv]
      have he : 0 < Real.exp u := Real.exp_pos u
      have hfrac : |Real.exp u / (1 + Real.exp u)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg he.le (add_pos zero_lt_one he).le)]
        exact div_le_one_of_le₀ (by linarith) (add_pos zero_lt_one he).le
      have hsin := Real.abs_sin_le_one (s 0)
      calc
        |(-1 : ℝ) * (Real.sin (s 0) * Real.exp u / (1 + Real.exp u))|
          = |Real.sin (s 0)| * |Real.exp u / (1 + Real.exp u)| := by
              rw [abs_mul, show |(-1 : ℝ)| = 1 by norm_num, one_mul, mul_div_assoc, abs_mul]
        _ ≤ 1 * 1 := mul_le_mul hsin hfrac (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  · let c_lin : ℝ := b 0 - if x = 1 then 1 else 0
    have heq_f : (fun κ' : ℝ ↦ (sfWitnessPolicy.cont κ').density s x b) =
        fun κ' ↦ Real.pi⁻¹ * (1 + ((-Real.sin (s 0)) * κ' + c_lin) ^ 2)⁻¹ :=
      funext fun κ' ↦ by dsimp only [sfWitnessPolicy, c_lin]; ring_nf
    have hu : HasDerivAt (fun κ' : ℝ ↦ (-Real.sin (s 0)) * κ' + c_lin) (-Real.sin (s 0)) κ := by
      have h := ((hasDerivAt_id κ).const_mul (-Real.sin (s 0))).add_const c_lin
      rwa [mul_one] at h
    have hd := ((((hu.pow 2).const_add 1).inv
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne').const_mul Real.pi⁻¹)
    rw [heq_f]
    exact hd.differentiableAt
  · rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
    let c_lin : ℝ := b 0 - if x = 1 then 1 else 0
    let w : ℝ := (-Real.sin (s 0)) * κ + c_lin
    have hlog : (fun κ' : ℝ ↦ Real.log ((sfWitnessPolicy.cont κ').density s x b)) =
        fun κ' ↦ Real.log Real.pi⁻¹ +
          (-1 : ℝ) * Real.log (1 + ((-Real.sin (s 0)) * κ' + c_lin) ^ 2) :=
      funext fun κ' ↦ by
        have hd_pos : 0 < 1 + ((-Real.sin (s 0)) * κ' + c_lin) ^ 2 :=
          add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
        rw [show (sfWitnessPolicy.cont κ').density s x b =
            Real.pi⁻¹ * (1 + ((-Real.sin (s 0)) * κ' + c_lin) ^ 2)⁻¹ from by
          dsimp only [sfWitnessPolicy, c_lin]; ring_nf,
          Real.log_mul (inv_pos.2 Real.pi_pos).ne' (inv_ne_zero hd_pos.ne'), Real.log_inv,
          Real.log_inv]
        ring
    have hu : HasDerivAt (fun κ' : ℝ ↦ (-Real.sin (s 0)) * κ' + c_lin) (-Real.sin (s 0)) κ := by
      have h := ((hasDerivAt_id κ).const_mul (-Real.sin (s 0))).add_const c_lin
      rwa [mul_one] at h
    have hsq : HasDerivAt (fun κ' : ℝ ↦ 1 + ((-Real.sin (s 0)) * κ' + c_lin) ^ 2)
        (2 * w * (-Real.sin (s 0))) κ :=
      ((hu.pow 2).const_add 1).congr_deriv (by dsimp only [w]; ring)
    have hd : HasDerivAt (fun κ' ↦ Real.log Real.pi⁻¹ +
          (-1 : ℝ) * Real.log (1 + ((-Real.sin (s 0)) * κ' + c_lin) ^ 2))
        ((-1 : ℝ) * ((2 * w * (-Real.sin (s 0))) / (1 + w ^ 2))) κ :=
      ((hsq.log (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne').const_mul
        (-1 : ℝ)).const_add (Real.log Real.pi⁻¹)
    rw [hlog, hd.deriv]
    have hpos_w : 0 < 1 + w ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg w)
    have h2w : |2 * w / (1 + w ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos_w, div_le_one hpos_w, abs_mul,
        show |(2 : ℝ)| = 2 by norm_num]
      nlinarith [sq_abs w, sq_nonneg (|w| - 1)]
    calc
      |(-1 : ℝ) * (2 * w * -Real.sin (s 0) / (1 + w ^ 2))|
        = |Real.sin (s 0)| * |2 * w / (1 + w ^ 2)| := by
            rw [abs_mul, show |(-1 : ℝ)| = 1 by norm_num, one_mul,
              show 2 * w * -Real.sin (s 0) / (1 + w ^ 2) =
                -(Real.sin (s 0) * (2 * w / (1 + w ^ 2))) by ring, abs_neg, abs_mul]
      _ ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one (s 0)) h2w (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Joint non-vacuity instantiation of `hasGradientAt_sfObjectiveJ` (`\label{eq:sf-gradient}`) on
`sfWitnessMDP` and `sfWitnessPolicy`. -/
theorem hasGradientAt_sfObjectiveJ_sfWitness (s₀ : EuclideanSpace ℝ (Fin 1)) (φ₀ κ₀ : ℝ) :
    HasGradientAt (fun z : WithLp 2 (ℝ × ℝ) ↦
        sfObjectiveJ sfWitnessPolicy sfWitnessMDP (1 / 2) s₀ (WithLp.ofLp z))
      (sfPolicyGrad sfWitnessMDP sfWitnessPolicy (1 / 2) s₀ (WithLp.toLp 2 (φ₀, κ₀)))
      (WithLp.toLp 2 (φ₀, κ₀)) :=
  hasGradientAt_sfObjectiveJ (hasStochasticSFRegularity_sfWitness s₀ φ₀ κ₀)

end NonVacuityWitness

end Papers.arxiv_2605_14297
