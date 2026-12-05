module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. F. P. ten Eikelder, A. Brunk, "Symmetric
   structure-preserving discretization of N-phase incompressible fluid mixtures with arbitrary
   density ratios", arXiv:2606.12256, https://arxiv.org/abs/2606.12256. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2606_12256.AlgebraicStructure
public import Papers.arxiv_2606_12256.VariationalForm
public import Papers.arxiv_2606_12256.VariationalProperties

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixture-Aware Variational Hierarchy Reductions

Mixture-aware phase merging, Gibbs-simplex face restriction, and absence invariance for smooth
solutions of the variational NSCH formulation (`lem:mixture_aware_variational`, Lemma 3.4 of
`arXiv:2606.12256`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2606_12256

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)

section VariationalHierHelpers
variable {d N : ℕ}

private theorem int_bdd {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω) {f : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω :=
  (hf.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

private theorem int_add {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω) {f g : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω)) :
    (∫ x in Ω, f x + g x) = (∫ x in Ω, f x) + ∫ x in Ω, g x :=
  integral_add (int_bdd hbdd hf) (int_bdd hbdd hg)

private theorem int_sum {ι : Type*} (s : Finset ι) {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) {f : ι → Euc d → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (closure Ω)) :
    (∫ x in Ω, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in Ω, f i x :=
  integral_finsetSum s fun i hi ↦ int_bdd hbdd (hf i hi)

private theorem cont_mobilityMatrix (m : Fin N → Fin N → ℝ) {φ : Fin N → Euc d → ℝ}
    (hφ : ∀ α, Continuous (φ α)) (α β : Fin N) :
    Continuous (fun x ↦ mobilityMatrix m (fun γ ↦ φ γ x) α β) := by
  simp only [mobilityMatrix_apply]
  by_cases hαβ : α = β <;> simp only [hαβ, ↓reduceIte] <;> fun_prop

private theorem grad_linear_comb {c : ℝ} {f g : Euc d → ℝ} {x : Euc d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ c * f y - g y) x = c • gradient f x - gradient g x := by
  have h1 : (fun y ↦ c * f y) = c • f := rfl
  rw [show (fun y ↦ c * f y - g y) = (fun y ↦ c * f y) - g from rfl,
    TauCeti.gradient_sub (hf.const_mul c) hg, h1, TauCeti.gradient_const_smul, starRingEnd_apply,
    star_trivial]

private theorem inner_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (u : E) :
    ⟪gradient f x, u⟫_ℝ = fderiv ℝ f x u := by
  rw [← InnerProductSpace.toDual_apply_apply,
    ← (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv]

private theorem hasDerivAt_time_c1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (s : ℝ) (x : E) :
    HasDerivAt (fun r ↦ f r x) (fderiv ℝ (Function.uncurry f) (s, x) (1, 0)) s := by
  change HasDerivAt (Function.uncurry f ∘ fun r ↦ (r, x)) _ s
  exact ((hf.differentiable (by simp) (s, x)).hasFDerivAt.comp s
    ((hasFDerivAt_id s).prodMk (hasFDerivAt_const x s))).hasDerivAt

private theorem hasDerivAt_int_bdd {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (t : ℝ) {F F' : ℝ → Euc d → ℝ}
    (hF_cont : Continuous (Function.uncurry F)) (hF'_cont : Continuous (Function.uncurry F'))
    (hderiv : ∀ s x, HasDerivAt (fun r ↦ F r x) (F' s x) s) :
    HasDerivAt (fun s ↦ ∫ x in Ω, F s x) (∫ x in Ω, F' t x) t := by
  rcases ((isCompact_closedBall t 1).prod hbdd.isCompact_closure).exists_bound_of_continuousOn
      hF'_cont.continuousOn with ⟨C, hC⟩
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hbdd.measure_lt_top⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (int_bdd hbdd (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hΩ_meas] with x hx s hs
        exact hC (s, x) ⟨Metric.ball_subset_closedBall hs, subset_closure hx⟩)
    (integrable_const C)
    (by filter_upwards [ae_restrict_mem hΩ_meas] with x _ s _ using hderiv s x)).2

private theorem cd_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {f : ℝ → Euc d → F} (hf : ContDiff ℝ n (Function.uncurry f)) (s : ℝ) :
    ContDiff ℝ n (f s) :=
  hf.comp ((contDiff_const (c := s)).prodMk contDiff_id)

end VariationalHierHelpers

/-! ### 4. Mixture-aware variational hierarchy reductions -/

section HierarchyReductions
variable {d n N : ℕ}

/-- Merged `(n + 1)`-phase volume fractions obtained by combining identical phases `0` and
`Fin.last (n + 1)` of an `(n + 2)`-phase mixture. -/
def varMergedPhase (φ : Fin (n + 2) → ℝ → Euc d → ℝ) (a : Fin (n + 1)) (s : ℝ)
    (x : Euc d) : ℝ :=
  if a = 0 then φ 0 s x + φ (Fin.last (n + 1)) s x else φ a.castSucc s x
theorem varMergedPhase_def (φ : Fin (n + 2) → ℝ → Euc d → ℝ) : varMergedPhase φ = fun a s x ↦
    if a = 0 then φ 0 s x + φ (Fin.last (n + 1)) s x else φ a.castSucc s x := by rfl
@[simp] theorem varMergedPhase_apply (φ : Fin (n + 2) → ℝ → Euc d → ℝ) (a : Fin (n + 1))
    (s : ℝ) (x : Euc d) : varMergedPhase φ a s x =
    if a = 0 then φ 0 s x + φ (Fin.last (n + 1)) s x else φ a.castSucc s x := by rfl

/-- Merged `(n + 1)`-phase modified chemical potentials associated with `varMergedPhase`. -/
def varMergedChemPot (ρ : Fin (n + 2) → ℝ) (W ε₀ : ℝ) (φ gPot : Fin (n + 2) → ℝ → Euc d → ℝ)
    (a : Fin (n + 1)) (s : ℝ) (x : Euc d) : ℝ :=
  if a = 0 then gPot 0 s x + (ρ 0)⁻¹ * (W / ε₀) *
    (Real.log (φ 0 s x + φ (Fin.last (n + 1)) s x) - Real.log (φ 0 s x)) else gPot a.castSucc s x
theorem varMergedChemPot_def (ρ : Fin (n + 2) → ℝ) (W ε₀ : ℝ)
    (φ gPot : Fin (n + 2) → ℝ → Euc d → ℝ) : varMergedChemPot ρ W ε₀ φ gPot = fun a s x ↦
    if a = 0 then gPot 0 s x + (ρ 0)⁻¹ * (W / ε₀) *
      (Real.log (φ 0 s x + φ (Fin.last (n + 1)) s x) - Real.log (φ 0 s x))
    else gPot a.castSucc s x := by rfl
@[simp] theorem varMergedChemPot_apply (ρ : Fin (n + 2) → ℝ) (W ε₀ : ℝ)
    (φ gPot : Fin (n + 2) → ℝ → Euc d → ℝ) (a : Fin (n + 1)) (s : ℝ) (x : Euc d) :
    varMergedChemPot ρ W ε₀ φ gPot a s x =
      if a = 0 then gPot 0 s x + (ρ 0)⁻¹ * (W / ε₀) *
        (Real.log (φ 0 s x + φ (Fin.last (n + 1)) s x) - Real.log (φ 0 s x))
      else gPot a.castSucc s x := by rfl

private theorem sum_fin_succ_succ {M : Type*} [AddCommMonoid M] (f : Fin (n + 2) → M) :
    ∑ γ : Fin (n + 2), f γ = f 0 + (∑ k : Fin n, f k.succ.castSucc) + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero, add_assoc]

private theorem sum_setInt_congr {Ω : Set (Euc d)} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {ι₁ ι₂ : Type} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    {f : ι₁ → Euc d → ℝ} {g : ι₂ → Euc d → ℝ}
    (hf : ∀ i ∈ s₁, ContinuousOn (f i) (closure Ω))
    (hg : ∀ j ∈ s₂, ContinuousOn (g j) (closure Ω))
    (h : ∀ x ∈ Ω, (∑ i ∈ s₁, f i x) = ∑ j ∈ s₂, g j x) :
    (∑ i ∈ s₁, ∫ x in Ω, f i x) = ∑ j ∈ s₂, ∫ x in Ω, g j x := by
  rw [← int_sum s₁ hbdd hf, ← int_sum s₂ hbdd hg]; exact setIntegral_congr_fun hΩ h

private theorem dsum_inv_setInt_congr {Ω : Set (Euc d)} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {ι₁ ι₂ : Type} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (c₁ : ι₁ → ℝ) (c₂ : ι₂ → ℝ) {f : ι₁ → ι₁ → Euc d → ℝ} {g : ι₂ → ι₂ → Euc d → ℝ}
    (hf : ∀ i ∈ s₁, ∀ k ∈ s₁, ContinuousOn (f i k) (closure Ω))
    (hg : ∀ j ∈ s₂, ∀ l ∈ s₂, ContinuousOn (g j l) (closure Ω))
    (h : ∀ x ∈ Ω, (∑ i ∈ s₁, ∑ k ∈ s₁, c₁ i * f i k x) =
      ∑ j ∈ s₂, ∑ l ∈ s₂, c₂ j * g j l x) :
    (∑ i ∈ s₁, ∑ k ∈ s₁, c₁ i * ∫ x in Ω, f i k x) =
      ∑ j ∈ s₂, ∑ l ∈ s₂, c₂ j * ∫ x in Ω, g j l x := by
  have hi : ∀ {κ : Type} (t : Finset κ) (c : κ → ℝ) (u : κ → κ → Euc d → ℝ),
      (∀ i ∈ t, ∀ k ∈ t, ContinuousOn (u i k) (closure Ω)) →
      (∑ i ∈ t, ∑ k ∈ t, c i * ∫ x in Ω, u i k x) =
        ∫ x in Ω, ∑ i ∈ t, ∑ k ∈ t, c i * u i k x := fun t c u hu ↦ by
    have h1 : ∀ i ∈ t, (∑ k ∈ t, c i * ∫ x in Ω, u i k x) =
        ∫ x in Ω, ∑ k ∈ t, c i * u i k x := fun i hi ↦ by
      simp_rw [← integral_const_mul]
      exact (int_sum t hbdd fun k hk ↦ continuousOn_const.mul (hu i hi k hk)).symm
    rw [Finset.sum_congr rfl h1]
    exact (int_sum t hbdd fun i hi ↦
      continuousOn_finsetSum t fun k hk ↦ continuousOn_const.mul (hu i hi k hk)).symm
  rw [hi s₁ c₁ f hf, hi s₂ c₂ g hg]; exact setIntegral_congr_fun hΩ h

private theorem eqOn_zero_of_bump {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {f : Euc d → ℝ}
    (hf : ContinuousOn f Ω) (hint : ∀ ξ : Euc d → ℝ, ContDiff ℝ 1 ξ → (∫ x in Ω, f x * ξ x) = 0) :
    ∀ x ∈ Ω, f x = 0 := by
  have hle : ∀ g : Euc d → ℝ, ContinuousOn g Ω →
      (∀ ξ : Euc d → ℝ, ContDiff ℝ 1 ξ → (∫ y in Ω, g y * ξ y) = 0) → ∀ x ∈ Ω, g x ≤ 0 := by
    intro g hg hgi x hx; by_contra! hp
    have hgt : ∀ᶠ y in 𝓝 x, 0 < g y :=
      (Metric.tendsto_nhds.mp (hg.continuousAt (hΩ.mem_nhds hx)).tendsto (g x) hp).mono
        fun y hy ↦ by rw [Real.dist_eq] at hy; linarith [abs_lt.mp hy]
    obtain ⟨r₁, hr₁, hs⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩ.mem_nhds hx) hgt)
    let χ : ContDiffBump x := ⟨r₁ / 4, r₁ / 2, by positivity, by linarith⟩
    have hB : Metric.ball x (r₁ / 2) ⊆ Metric.closedBall x (3 * r₁ / 4) :=
      fun y hy ↦ le_trans (Metric.mem_ball.mp hy).le (by linarith)
    have hcB : Metric.closedBall x (3 * r₁ / 4) ⊆ Ω :=
      (Metric.closedBall_subset_ball (by linarith)).trans fun y hy ↦ (hs hy).1
    have hI : IntegrableOn (fun y ↦ g y * χ y) (Metric.ball x (r₁ / 2)) :=
      (((hg.mono hcB).mul χ.continuous.continuousOn).integrableOn_compact
        (isCompact_closedBall x (3 * r₁ / 4))).mono_set hB
    have hE : (∫ y in Ω, g y * χ y) = ∫ y in Metric.ball x (r₁ / 2), g y * χ y :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet
        (hB.trans hcB) (Eventually.of_forall fun y hy ↦ by
          rw [χ.zero_of_le_dist (not_lt.mp fun hlt ↦ hy.2 (Metric.mem_ball.mpr hlt)), mul_zero])
    have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball x (r₁ / 2))] fun y ↦ g y * χ y := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      exact mul_nonneg (hs (Metric.ball_subset_ball (by linarith) hy)).2.le χ.nonneg
    have hsp : Function.support (fun y ↦ g y * χ y) ∩ Metric.ball x (r₁ / 2) =
        Metric.ball x (r₁ / 2) := by
      ext y; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
      exact fun hy ↦ mul_ne_zero (hs (Metric.ball_subset_ball (by linarith) hy)).2.ne'
        (χ.pos_of_mem_ball hy).ne'
    have hpos := (setIntegral_pos_iff_support_of_nonneg_ae hnn hI).mpr (by
      rw [hsp]
      exact Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self (by positivity)⟩)
    linarith [hgi χ χ.contDiff, hE]
  intro x hx; have h1 := hle f hf hint x hx
  have h2 := hle (-f) hf.neg (fun ξ hξ ↦ by simp [neg_mul, integral_neg, hint ξ hξ]) x hx
  change -f x ≤ 0 at h2; linarith

private theorem eqOn_zero_of_bump_periodic {L : ℝ} (hL : 0 < L) {f : Euc d → ℝ}
    (hf : ContinuousOn f (periodicBox d L))
    (hint : ∀ ξ : Euc d → ℝ, ContDiff ℝ 1 ξ → BoxPeriodic L ξ →
      (∫ x in periodicBox d L, f x * ξ x) = 0) :
    ∀ x ∈ periodicBox d L, f x = 0 := by
  let Ω := periodicBox d L
  have hΩ : IsOpen Ω := isOpen_periodicBox d L
  have hle : ∀ g : Euc d → ℝ, ContinuousOn g Ω →
      (∀ ξ : Euc d → ℝ, ContDiff ℝ 1 ξ → BoxPeriodic L ξ → (∫ y in Ω, g y * ξ y) = 0) →
      ∀ x ∈ Ω, g x ≤ 0 := by
    intro g hg hgi x hx; by_contra! hp
    have hgt : ∀ᶠ y in 𝓝 x, 0 < g y :=
      (Metric.tendsto_nhds.mp (hg.continuousAt (hΩ.mem_nhds hx)).tendsto (g x) hp).mono
        fun y hy ↦ by rw [Real.dist_eq] at hy; linarith [abs_lt.mp hy]
    obtain ⟨r₁, hr₁, hs⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩ.mem_nhds hx) hgt)
    let χ : ContDiffBump x := ⟨r₁ / 4, r₁ / 2, by positivity, by linarith⟩
    have hB : Metric.ball x (r₁ / 2) ⊆ Metric.closedBall x (3 * r₁ / 4) :=
      fun y hy ↦ le_trans (Metric.mem_ball.mp hy).le (by linarith)
    have hcB : Metric.closedBall x (3 * r₁ / 4) ⊆ Ω :=
      (Metric.closedBall_subset_ball (by linarith)).trans fun y hy ↦ (hs hy).1
    have hr_bound : ∀ i : Fin d, 3 * r₁ / 4 < x i ∧ x i + 3 * r₁ / 4 < L := fun i ↦ by
      have hnorm : ‖(3 * r₁ / 4 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ = 3 * r₁ / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        simp
      have hm : x - (3 * r₁ / 4 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ Ω :=
        hcB (by rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm])
      have hp' : x + (3 * r₁ / 4 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ Ω :=
        hcB (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hnorm])
      have hse : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp
      have hm_i : 0 < x i - 3 * r₁ / 4 := by
        simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hse] using
          (mem_periodicBox_iff.mp hm i).1
      have hp_i : x i + 3 * r₁ / 4 < L := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hse] using
          (mem_periodicBox_iff.mp hp' i).2
      exact ⟨by linarith, hp_i⟩
    let wrap : Euc d → Euc d := fun y ↦ WithLp.toLp 2 fun i ↦ y i - (⌊y i / L⌋ : ℝ) * L
    let χPer : Euc d → ℝ := fun y ↦ χ (wrap y)
    have hwrap_box : ∀ y ∈ Ω, wrap y = y := fun y hy ↦ by
      ext i
      have hyi := mem_periodicBox_iff.mp hy i
      have hfl : ⌊y i / L⌋ = 0 := Int.floor_eq_zero_iff.mpr
        ⟨div_nonneg hyi.1.le hL.le, (div_lt_one hL).mpr hyi.2⟩
      simp [wrap, hfl]
    have hχPer_per : BoxPeriodic L χPer := boxPeriodic_iff.mpr fun k y ↦ by
      have hwk : wrap (y + EuclideanSpace.single k L) = wrap y := by
        ext i; by_cases hik : i = k
        · subst hik
          have hse : (EuclideanSpace.single i L) i = L := by simp
          have hadd : (y + EuclideanSpace.single i L) i = y i + L := by
            rw [PiLp.add_apply, hse]
          have hd : (y i + L) / L = y i / L + 1 := by field_simp [hL.ne']
          change (y + EuclideanSpace.single i L) i -
              (⌊(y + EuclideanSpace.single i L) i / L⌋ : ℝ) * L =
            y i - (⌊y i / L⌋ : ℝ) * L
          rw [hadd, hd, Int.floor_add_one]
          push_cast; ring
        · have hse : (EuclideanSpace.single k L) i = 0 := by simp [hik]
          have hadd : (y + EuclideanSpace.single k L) i = y i := by
            rw [PiLp.add_apply, hse, add_zero]
          change (y + EuclideanSpace.single k L) i -
              (⌊(y + EuclideanSpace.single k L) i / L⌋ : ℝ) * L =
            y i - (⌊y i / L⌋ : ℝ) * L
          rw [hadd]
      simp [χPer, hwk]
    have hχPer_cd : ContDiff ℝ 1 χPer := contDiff_iff_contDiffAt.mpr fun y₀ ↦ by
      have hwrap_bounds : ∀ z : Euc d, ∀ j : Fin d, 0 ≤ wrap z j ∧ wrap z j < L := fun z j ↦ by
        have h1' : (⌊z j / L⌋ : ℝ) * L ≤ z j := (le_div_iff₀ hL).mp (Int.floor_le (z j / L))
        have h2' : z j < ((⌊z j / L⌋ : ℝ) + 1) * L :=
          (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (z j / L))
        simp only [wrap]
        exact ⟨by linarith, by linarith⟩
      by_cases hpos : ∀ j : Fin d, 0 < wrap y₀ j
      · let k : Fin d → ℤ := fun j ↦ ⌊y₀ j / L⌋
        let cShift : Euc d := WithLp.toLp 2 fun j ↦ (k j : ℝ) * L
        let U : Set (Euc d) :=
          ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹' Set.Ioo ((k j : ℝ) * L) (((k j : ℝ) + 1) * L)
        have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦
          isOpen_Ioo.preimage (EuclideanSpace.proj j).continuous
        have hy₀U : y₀ ∈ U := Set.mem_iInter.mpr fun j ↦ by
          have hwb := hwrap_bounds y₀ j
          have hpj := hpos j
          simp only [wrap] at hpj hwb
          change (k j : ℝ) * L < y₀ j ∧ y₀ j < ((k j : ℝ) + 1) * L
          exact ⟨by linarith, by linarith⟩
        have hev : χPer =ᶠ[𝓝 y₀] fun y ↦ χ (y - cShift) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hy₀U, fun y hy ↦ by
            have hwy : wrap y = y - cShift := by
              ext j
              have hj := Set.mem_iInter.mp hy j
              change (k j : ℝ) * L < y j ∧ y j < ((k j : ℝ) + 1) * L at hj
              have hfl : ⌊y j / L⌋ = k j := Int.floor_eq_iff.mpr
                ⟨(le_div_iff₀ hL).mpr hj.1.le, (div_lt_iff₀ hL).mpr hj.2⟩
              simp [wrap, cShift, hfl]
            simp [χPer, hwy]⟩
        exact (χ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
          hev
      · push Not at hpos
        obtain ⟨i, hi⟩ := hpos
        have hi0 : wrap y₀ i = 0 := le_antisymm hi (hwrap_bounds y₀ i).1
        let k : ℤ := ⌊y₀ i / L⌋
        have hy₀_eq : y₀ i = (k : ℝ) * L := by simp only [wrap] at hi0; linarith
        have ⟨hxb1, hxb2⟩ := hr_bound i
        have hrL : r₁ / 4 < L := by linarith
        have hev : χPer =ᶠ[𝓝 y₀] 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Metric.ball y₀ (r₁ / 4), Metric.ball_mem_nhds y₀ (by positivity), fun y hy ↦ by
              have hdist_i : |y i - (k : ℝ) * L| < r₁ / 4 := by
                rw [← hy₀_eq]
                have hle : |y i - y₀ i| ≤ dist y y₀ := by
                  simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (y - y₀) i
                exact lt_of_le_of_lt hle (Metric.mem_ball.mp hy)
              have houter : r₁ / 2 < |wrap y i - x i| := by
                by_cases hge : (k : ℝ) * L ≤ y i
                · have hfl : ⌊y i / L⌋ = k := Int.floor_eq_iff.mpr
                    ⟨(le_div_iff₀ hL).mpr hge,
                      (div_lt_iff₀ hL).mpr (by linarith [(abs_lt.mp hdist_i).2])⟩
                  have hwy : wrap y i = y i - (k : ℝ) * L := by simp [wrap, hfl]
                  have h1 : wrap y i < r₁ / 4 := by linarith [(abs_lt.mp hdist_i).2]
                  rw [hwy]; exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
                · push Not at hge
                  have hfl : ⌊y i / L⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨by
                      rw [Int.cast_sub, Int.cast_one]
                      exact (le_div_iff₀ hL).mpr (by linarith [(abs_lt.mp hdist_i).1]),
                    by rw [Int.cast_sub, Int.cast_one]
                       exact (div_lt_iff₀ hL).mpr (by linarith)⟩
                  have hwy : wrap y i = L + (y i - (k : ℝ) * L) := by
                    simp only [wrap, hfl, Int.cast_sub, Int.cast_one]; ring
                  have h1 : L - r₁ / 4 < wrap y i := by linarith [(abs_lt.mp hdist_i).1]
                  rw [hwy]; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
              have hnd : r₁ / 2 ≤ dist (wrap y) x := by
                have hle : |wrap y i - x i| ≤ dist (wrap y) x := by
                  simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (wrap y - x) i
                linarith
              exact χ.zero_of_le_dist hnd⟩
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    have hI : IntegrableOn (fun y ↦ g y * χ y) (Metric.ball x (r₁ / 2)) :=
      (((hg.mono hcB).mul χ.continuous.continuousOn).integrableOn_compact
        (isCompact_closedBall x (3 * r₁ / 4))).mono_set hB
    have hE : (∫ y in Ω, g y * χPer y) = ∫ y in Metric.ball x (r₁ / 2), g y * χ y := by
      have hcongr : (∫ y in Ω, g y * χPer y) = ∫ y in Ω, g y * χ y :=
        setIntegral_congr_fun hΩ.measurableSet fun y hy ↦ by simp [χPer, hwrap_box y hy]
      rw [hcongr]
      exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet
        (hB.trans hcB) (Eventually.of_forall fun y hy ↦ by
          rw [χ.zero_of_le_dist (not_lt.mp fun hlt ↦ hy.2 (Metric.mem_ball.mpr hlt)), mul_zero])
    have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball x (r₁ / 2))] fun y ↦ g y * χ y := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      exact mul_nonneg (hs (Metric.ball_subset_ball (by linarith) hy)).2.le χ.nonneg
    have hsp : Function.support (fun y ↦ g y * χ y) ∩ Metric.ball x (r₁ / 2) =
        Metric.ball x (r₁ / 2) := by
      ext y; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
      exact fun hy ↦ mul_ne_zero (hs (Metric.ball_subset_ball (by linarith) hy)).2.ne'
        (χ.pos_of_mem_ball hy).ne'
    have hpos := (setIntegral_pos_iff_support_of_nonneg_ae hnn hI).mpr (by
      rw [hsp]
      exact Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self (by positivity)⟩)
    linarith [hgi χPer hχPer_cd hχPer_per, hE]
  intro x hx; have h1 := hle f hf hint x hx
  have h2 := hle (-f) hf.neg
    (fun ξ hξ hp ↦ by simp [Ω, neg_mul, integral_neg, hint ξ hξ hp]) x hx
  change -f x ≤ 0 at h2; linarith

private theorem hasFDerivAt_floryHugginsBar (W : ℝ) {χ : Fin N → Fin N → ℝ}
    (hχ : ∀ α γ, χ α γ = χ γ α) {p : Fin N → ℝ} (hp : ∀ α, 0 < p α) :
    HasFDerivAt (floryHugginsBar W χ)
      (W • ∑ α : Fin N, (Real.log (p α) + 1 - 2 * ∑ γ : Fin N, χ α γ * p γ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α) p := by
  let π := fun α : Fin N ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α
  have hlog : HasFDerivAt (fun q : Fin N → ℝ ↦ ∑ α : Fin N, q α * Real.log (q α))
      (∑ α : Fin N, (Real.log (p α) + 1) • π α) p :=
    (HasFDerivAt.fun_sum fun α _ ↦
      (π α).hasFDerivAt.mul ((π α).hasFDerivAt.log (hp α).ne')).congr_fderiv
      (by ext u; simp only [sum_apply, add_apply, smul_apply, π, ContinuousLinearMap.proj_apply,
            smul_eq_mul]
          exact Finset.sum_congr rfl fun α _ ↦ by field_simp [(hp α).ne']; ring)
  have hquad : HasFDerivAt (fun q : Fin N → ℝ ↦ ∑ α : Fin N, ∑ γ : Fin N, χ α γ * q α * q γ)
      (∑ α : Fin N, (2 * ∑ γ : Fin N, χ α γ * p γ) • π α) p :=
    (HasFDerivAt.fun_sum fun α _ ↦ HasFDerivAt.fun_sum fun γ _ ↦
      (((π α).hasFDerivAt.const_mul (χ α γ)).mul (π γ).hasFDerivAt)).congr_fderiv (by
      ext u; simp only [sum_apply, add_apply, smul_apply, π, ContinuousLinearMap.proj_apply,
        smul_eq_mul]; simp_rw [Finset.sum_add_distrib]
      have hs1 : (∑ x, ∑ y, p y * (χ x y * u x)) = ∑ α, (∑ γ, χ α γ * p γ) * u α :=
        Finset.sum_congr rfl fun α _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ ↦ by ring
      have hs2 : (∑ x, ∑ y, χ x y * p x * u y) = ∑ α, (∑ γ, χ α γ * p γ) * u α := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ ↦ by rw [hχ γ α]
      rw [hs1, hs2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun α _ ↦ by ring)
  rw [floryHugginsBar_def]; refine ((hlog.sub hquad).const_mul W).congr_fderiv ?_; ext u
  simp only [smul_apply, sub_apply, sum_apply, π, ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 1; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun α _ ↦ by ring

private theorem partialPhiPsi_fh_ch (W ε₀ : ℝ) {χ : Fin N → Fin N → ℝ}
    (hχ : ∀ α γ, χ α γ = χ γ α) (κ : Fin N → Fin N → ℝ) {φ : Fin N → ℝ} (hφ : ∀ α, 0 < φ α)
    (gφ : Fin N → Euc d) (α : Fin N) :
    partialPhiPsi (cahnHilliardHelmholtz (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ) φ gφ α =
      (W / ε₀) * (Real.log (φ α) + 1 - 2 * ∑ γ : Fin N, χ α γ * φ γ) := by
  have hfh := (hasFDerivAt_floryHugginsBar W hχ hφ).mul_const ε₀⁻¹
  rw [show (fun p ↦ floryHugginsBar W χ p / ε₀) = fun p ↦ floryHugginsBar W χ p * ε₀⁻¹ from
      funext fun p ↦ div_eq_mul_inv _ _,
    partialPhiPsi_cahnHilliardHelmholtz _ ε₀ κ hfh.differentiableAt, hfh.fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private theorem int_fh_mul_ξ {Ω : Set (Euc d)} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (W ε₀ : ℝ) {χ κ : Fin N → Fin N → ℝ} (hχ : ∀ α γ, χ α γ = χ γ α)
    {φ : Fin N → Euc d → ℝ} {gφ : Euc d → Fin N → Euc d} (hφ : ∀ α, ContDiff ℝ 1 (φ α))
    (hφ_pos : ∀ α, ∀ x ∈ closure Ω, 0 < φ α x) {ξ : Euc d → ℝ} (hξ : ContDiff ℝ 1 ξ) (k : Fin N) :
    IntegrableOn (fun y ↦ partialPhiPsi
      (cahnHilliardHelmholtz (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ)
      (fun β ↦ φ β y) (gφ y) k * ξ y) Ω := by
  have hsum : Continuous (fun x ↦ ∑ γ : Fin N, χ k γ * φ γ x) := by
    have _ : ∀ γ, Continuous (φ γ) := fun γ ↦ (hφ γ).continuous; fun_prop
  have hlog := (hφ k).continuous.continuousOn.log fun x hx ↦ (hφ_pos k x hx).ne'
  refine (int_bdd hbdd (((continuousOn_const (c := W / ε₀)).mul ((hlog.add (continuousOn_const
    (c := (1 : ℝ)))).sub ((continuousOn_const (c := (2 : ℝ))).mul hsum.continuousOn))).mul
    hξ.continuous.continuousOn)).congr_fun (fun y hy ↦ (congr_arg (· * ξ y)
      (partialPhiPsi_fh_ch W ε₀ hχ κ (fun α ↦ hφ_pos α y (subset_closure hy)) _ k)).symm) hΩ

private theorem cd_varMergedPhase {φ : Fin (n + 2) → ℝ → Euc d → ℝ} {t : ℝ}
    (hφ : ∀ α : Fin (n + 2), ContDiff ℝ 1 (φ α t)) (a : Fin (n + 1)) :
    ContDiff ℝ 1 (varMergedPhase φ a t) := by
  rw [show varMergedPhase φ a t = if a = 0 then fun x ↦ φ 0 t x + φ (Fin.last (n + 1)) t x
      else φ a.castSucc t by ext x; split_ifs with ha <;> simp [varMergedPhase_apply, ha]]
  split_ifs
  · exact (hφ 0).add (hφ (Fin.last (n + 1)))
  · exact hφ a.castSucc

private theorem grad_varMergedPhase {φ : Fin (n + 2) → ℝ → Euc d → ℝ} {t : ℝ}
    (hφ : ∀ α : Fin (n + 2), ContDiff ℝ 1 (φ α t)) (a : Fin (n + 1)) (x : Euc d) :
    gradient (varMergedPhase φ a t) x = if a = 0 then
        gradient (φ 0 t) x + gradient (φ (Fin.last (n + 1)) t) x
      else gradient (φ a.castSucc t) x := by
  by_cases ha : a = 0
  · subst ha; rw [show varMergedPhase φ 0 t = φ 0 t + φ (Fin.last (n + 1)) t from rfl]
    simp only [↓reduceIte]
    exact TauCeti.gradient_add ((hφ 0).differentiable (by simp) x)
      ((hφ (Fin.last (n + 1))).differentiable (by simp) x)
  · rw [show varMergedPhase φ a t = φ a.castSucc t from funext fun y ↦ by simp [ha]]
    simp only [ha, ↓reduceIte]

private theorem grad_log_eq {f : Euc d → ℝ} {x : Euc d} (hf : DifferentiableAt ℝ f x)
    (hf0 : f x ≠ 0) : gradient (fun y ↦ Real.log (f y)) x = (f x)⁻¹ • gradient f x :=
  (hasGradientAt_iff_hasFDerivAt.mpr ((hf.hasFDerivAt.log hf0).congr_fderiv (by
    ext w; rw [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, inner_grad hf]))).gradient

private theorem merge_chem_diff_int_zero {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ : Fin (n + 2) → ℝ} (hρ_eq : ρ 0 = ρ (Fin.last (n + 1)))
    {W ε₀ : ℝ} {χ κ : Fin (n + 2) → Fin (n + 2) → ℝ} (hχ_symm : ∀ α β, χ α β = χ β α)
    (hκ_symm : ∀ α β, κ α β = κ β α) (hχ_eq : ∀ β, χ 0 β = χ (Fin.last (n + 1)) β)
    (hκ_eq : ∀ β, κ 0 β = κ (Fin.last (n + 1)) β) {φ gPot : Fin (n + 2) → ℝ → Euc d → ℝ}
    {lam : ℝ → Euc d → ℝ} {t : ℝ} (hφ_c1 : ∀ α, ContDiff ℝ 1 (φ α t))
    (hφ_pos : ∀ α, ∀ x ∈ closure Ω, 0 < φ α t x) (hg_c1 : ∀ α, ContDiff ℝ 1 (gPot α t))
    {ξ : Euc d → ℝ} (hξ : ContDiff ℝ 1 ξ)
    (hc0 : VarChemEq Ω ρ (cahnHilliardHelmholtz (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ)
      φ lam gPot t 0 ξ)
    (hcL : VarChemEq Ω ρ (cahnHilliardHelmholtz (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ)
      φ lam gPot t (Fin.last (n + 1)) ξ) :
    (∫ y in Ω, ((ρ 0 * gPot 0 t y - (W / ε₀) * Real.log (φ 0 t y)) -
      (ρ 0 * gPot (Fin.last (n + 1)) t y -
        (W / ε₀) * Real.log (φ (Fin.last (n + 1)) t y))) * ξ y) = 0 := by
  let L := Fin.last (n + 1)
  let Ψ := cahnHilliardHelmholtz (d := d) (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ
  have hc0' := varChemEq_iff.mp hc0; have hcL' := varChemEq_iff.mp hcL
  have hgrad_int_eq : (∫ x in Ω, ⟪partialGradPsi Ψ (fun β ↦ φ β t x)
        (fun β ↦ gradient (φ β t) x) 0, gradient ξ x⟫_ℝ) =
      ∫ x in Ω, ⟪partialGradPsi Ψ (fun β ↦ φ β t x)
        (fun β ↦ gradient (φ β t) x) L, gradient ξ x⟫_ℝ :=
    setIntegral_congr_fun hΩ.measurableSet fun y _ ↦ by
      rw [partialGradPsi_cahnHilliardHelmholtz _ ε₀ hκ_symm,
        partialGradPsi_cahnHilliardHelmholtz _ ε₀ hκ_symm]
      congr 2; exact Finset.sum_congr rfl fun β _ ↦ by rw [hκ_eq β]
  have hp_int := fun k ↦ int_fh_mul_ξ hΩ.measurableSet hbdd W ε₀ hχ_symm (fun α ↦ hφ_c1 α)
    hφ_pos hξ k (gφ := fun y β ↦ gradient (φ β t) y) (κ := κ)
  have hg_int : ∀ k, IntegrableOn (fun y ↦ ρ k * gPot k t y * ξ y) Ω := fun k ↦
    int_bdd hbdd ((continuousOn_const.mul (hg_c1 k).continuous.continuousOn).mul
      hξ.continuous.continuousOn)
  have h0_i : IntegrableOn (fun y ↦ ρ 0 * gPot 0 t y * ξ y - partialPhiPsi Ψ
      (fun β ↦ φ β t y) (fun β ↦ gradient (φ β t) y) 0 * ξ y) Ω := (hg_int 0).sub (hp_int 0)
  have hL_i : IntegrableOn (fun y ↦ ρ L * gPot L t y * ξ y - partialPhiPsi Ψ
      (fun β ↦ φ β t y) (fun β ↦ gradient (φ β t) y) L * ξ y) Ω := (hg_int L).sub (hp_int L)
  have hdiff : (∫ y in Ω, (ρ 0 * gPot 0 t y * ξ y - partialPhiPsi Ψ (fun β ↦ φ β t y)
        (fun β ↦ gradient (φ β t) y) 0 * ξ y) - (ρ L * gPot L t y * ξ y -
      partialPhiPsi Ψ (fun β ↦ φ β t y) (fun β ↦ gradient (φ β t) y) L * ξ y)) = 0 := by
    rw [integral_sub h0_i hL_i, integral_sub (hg_int 0) (hp_int 0),
      integral_sub (hg_int L) (hp_int L)]
    change _ = _ at hgrad_int_eq; linarith [hc0', hcL', hgrad_int_eq]
  rw [← hdiff]; refine setIntegral_congr_fun hΩ.measurableSet fun y hy ↦ ?_
  rw [partialPhiPsi_fh_ch W ε₀ hχ_symm κ (fun α ↦ hφ_pos α y (subset_closure hy)) _ 0,
    partialPhiPsi_fh_ch W ε₀ hχ_symm κ (fun α ↦ hφ_pos α y (subset_closure hy)) _ L]
  have hsum_χ : ∑ γ : Fin (n + 2), χ L γ * φ γ t y = ∑ γ : Fin (n + 2), χ 0 γ * φ γ t y :=
    Finset.sum_congr rfl fun γ _ ↦ by rw [hχ_eq γ]
  rw [hsum_χ, ← hρ_eq]; ring

private theorem merge_chem_diff_eq {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {ρ : Fin (n + 2) → ℝ} (hρ_eq : ρ 0 = ρ (Fin.last (n + 1))) {W ε₀ : ℝ}
    {χ κ : Fin (n + 2) → Fin (n + 2) → ℝ} (hχ_symm : ∀ α β, χ α β = χ β α)
    (hκ_symm : ∀ α β, κ α β = κ β α) (hχ_eq : ∀ β, χ 0 β = χ (Fin.last (n + 1)) β)
    (hκ_eq : ∀ β, κ 0 β = κ (Fin.last (n + 1)) β) {φ gPot : Fin (n + 2) → ℝ → Euc d → ℝ}
    {lam : ℝ → Euc d → ℝ} {t : ℝ} (hφ_c1 : ∀ α, ContDiff ℝ 1 (φ α t))
    (hφ_pos : ∀ α, ∀ x ∈ closure Ω, 0 < φ α t x) (hg_c1 : ∀ α, ContDiff ℝ 1 (gPot α t))
    (hchem : ∀ α ξ, ContDiff ℝ 1 ξ → VarChemEq Ω ρ
      (cahnHilliardHelmholtz (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ) φ lam gPot t α ξ) :
    ∀ x ∈ Ω, ρ 0 * gPot 0 t x - (W / ε₀) * Real.log (φ 0 t x) =
      ρ 0 * gPot (Fin.last (n + 1)) t x - (W / ε₀) * Real.log (φ (Fin.last (n + 1)) t x) := by
  let L := Fin.last (n + 1)
  let F : Euc d → ℝ := fun x ↦ (ρ 0 * gPot 0 t x - (W / ε₀) * Real.log (φ 0 t x)) -
    (ρ 0 * gPot L t x - (W / ε₀) * Real.log (φ L t x))
  have hlog : ∀ α, ContinuousOn (fun x ↦ Real.log (φ α t x)) (closure Ω) := fun α ↦
    (hφ_c1 α).continuous.continuousOn.log fun x hx ↦ (hφ_pos α x hx).ne'
  have hF_c : ContinuousOn F (closure Ω) :=
    ((continuousOn_const.mul (hg_c1 0).continuous.continuousOn).sub
      (continuousOn_const.mul (hlog 0))).sub ((continuousOn_const.mul
        (hg_c1 L).continuous.continuousOn).sub (continuousOn_const.mul (hlog L)))
  have hF0 := eqOn_zero_of_bump hΩ (hF_c.mono subset_closure) fun ξ hξ ↦
    merge_chem_diff_int_zero hΩ hbdd hρ_eq hχ_symm hκ_symm hχ_eq hκ_eq hφ_c1 hφ_pos hg_c1 hξ
      (hchem 0 ξ hξ) (hchem L ξ hξ)
  exact fun x hx ↦ by have h := hF0 x hx; dsimp only [F] at h; linarith

private theorem merge_chem_diff_eq_periodic {L : ℝ} (hL : 0 < L) {ρ : Fin (n + 2) → ℝ}
    (hρ_eq : ρ 0 = ρ (Fin.last (n + 1))) {W ε₀ : ℝ}
    {χ κ : Fin (n + 2) → Fin (n + 2) → ℝ} (hχ_symm : ∀ α β, χ α β = χ β α)
    (hκ_symm : ∀ α β, κ α β = κ β α) (hχ_eq : ∀ β, χ 0 β = χ (Fin.last (n + 1)) β)
    (hκ_eq : ∀ β, κ 0 β = κ (Fin.last (n + 1)) β) {φ gPot : Fin (n + 2) → ℝ → Euc d → ℝ}
    {lam : ℝ → Euc d → ℝ} {t : ℝ} (hφ_c1 : ∀ α, ContDiff ℝ 1 (φ α t))
    (hφ_pos : ∀ α, ∀ x ∈ closure (periodicBox d L), 0 < φ α t x)
    (hg_c1 : ∀ α, ContDiff ℝ 1 (gPot α t))
    (hchem : ∀ α ξ, ContDiff ℝ 1 ξ → BoxPeriodic L ξ → VarChemEq (periodicBox d L) ρ
      (cahnHilliardHelmholtz (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ) φ lam gPot t α ξ) :
    ∀ x ∈ periodicBox d L, ρ 0 * gPot 0 t x - (W / ε₀) * Real.log (φ 0 t x) =
      ρ 0 * gPot (Fin.last (n + 1)) t x - (W / ε₀) * Real.log (φ (Fin.last (n + 1)) t x) := by
  let Lidx := Fin.last (n + 1)
  let F : Euc d → ℝ := fun x ↦ (ρ 0 * gPot 0 t x - (W / ε₀) * Real.log (φ 0 t x)) -
    (ρ 0 * gPot Lidx t x - (W / ε₀) * Real.log (φ Lidx t x))
  have hlog : ∀ α, ContinuousOn (fun x ↦ Real.log (φ α t x)) (closure (periodicBox d L)) :=
    fun α ↦ (hφ_c1 α).continuous.continuousOn.log fun x hx ↦ (hφ_pos α x hx).ne'
  have hF_c : ContinuousOn F (closure (periodicBox d L)) :=
    ((continuousOn_const.mul (hg_c1 0).continuous.continuousOn).sub
      (continuousOn_const.mul (hlog 0))).sub ((continuousOn_const.mul
        (hg_c1 Lidx).continuous.continuousOn).sub (continuousOn_const.mul (hlog Lidx)))
  have hF0 := eqOn_zero_of_bump_periodic hL (hF_c.mono subset_closure) fun ξ hξ hξ_per ↦
    merge_chem_diff_int_zero (isOpen_periodicBox d L) (isBounded_periodicBox d L) hρ_eq hχ_symm
      hκ_symm hχ_eq hκ_eq hφ_c1 hφ_pos hg_c1 hξ (hchem 0 ξ hξ hξ_per) (hchem Lidx ξ hξ hξ_per)
  exact fun x hx ↦ by have h := hF0 x hx; dsimp only [F] at h; linarith

private theorem lem_variational_hier_merge_core {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ : Fin (n + 2) → ℝ} (hρ0 : ρ 0 ≠ 0)
    (hρ_eq : ρ 0 = ρ (Fin.last (n + 1))) {ν barLam gGrav W ε₀ : ℝ} {jVec : Euc d}
    {m χ κ : Fin (n + 2) → Fin (n + 2) → ℝ} (hm_symm : ∀ α β, m α β = m β α)
    (hχ_symm : ∀ α β, χ α β = χ β α) (hκ_symm : ∀ α β, κ α β = κ β α)
    (hχ_eq : ∀ β : Fin (n + 2), χ 0 β = χ (Fin.last (n + 1)) β)
    (hκ_eq : ∀ β : Fin (n + 2), κ 0 β = κ (Fin.last (n + 1)) β)
    (hm_eq : ∀ a : Fin (n + 1), a ≠ 0 → m 0 a.castSucc = m (Fin.last (n + 1)) a.castSucc)
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin (n + 2) → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ}
    {t : ℝ} (hφ_d_pt : ∀ α : Fin (n + 2), ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ φ α s x) t)
    (hdtφ_cont : ∀ α : Fin (n + 2), ContinuousOn (fun x ↦ deriv (fun s ↦ φ α s x) t) (closure Ω))
    (hφ_c1 : ∀ α : Fin (n + 2), ContDiff ℝ 1 (φ α t))
    (hφ_pos : ∀ α : Fin (n + 2), ∀ x ∈ closure Ω, 0 < φ α t x)
    (hlam_c1 : ContDiff ℝ 1 (lam t)) (hg_c1 : ∀ α : Fin (n + 2), ContDiff ℝ 1 (gPot α t))
    (hv_cont : ContinuousOn (v t) (closure Ω))
    (hchem_diff_pt : ∀ x ∈ Ω, ρ 0 * gPot 0 t x - (W / ε₀) * Real.log (φ 0 t x) =
      ρ 0 * gPot (Fin.last (n + 1)) t x - (W / ε₀) * Real.log (φ (Fin.last (n + 1)) t x))
    {P_w : (Euc d → Euc d) → Prop} {P_ψ P_q P_ξ : (Euc d → ℝ) → Prop}
    (hmom : ∀ w, ContDiff ℝ 1 w → P_w w →
      VarMomentumEq Ω ρ ν barLam gGrav jVec v φ lam gPot t w)
    (hphase : ∀ α ψ, ContDiff ℝ 1 ψ → P_ψ ψ → VarPhaseEq Ω ρ m v φ gPot t α ψ)
    (hdiv : ∀ q, ContDiff ℝ 1 q → P_q q → VarDivEq Ω ρ m v φ gPot t q)
    (hchem : ∀ α ξ, ContDiff ℝ 1 ξ → P_ξ ξ → VarChemEq Ω ρ
      (cahnHilliardHelmholtz (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ) φ lam gPot t α ξ) :
    (∀ w, ContDiff ℝ 1 w → P_w w → VarMomentumEq Ω (fun a : Fin (n + 1) ↦ ρ a.castSucc)
        ν barLam gGrav jVec v (varMergedPhase φ) lam (varMergedChemPot ρ W ε₀ φ gPot) t w) ∧
      (∀ a ψ, ContDiff ℝ 1 ψ → P_ψ ψ → VarPhaseEq Ω (fun a : Fin (n + 1) ↦ ρ a.castSucc)
        (fun a b : Fin (n + 1) ↦ m a.castSucc b.castSucc) v (varMergedPhase φ)
        (varMergedChemPot ρ W ε₀ φ gPot) t a ψ) ∧
      (∀ q, ContDiff ℝ 1 q → P_q q → VarDivEq Ω (fun a : Fin (n + 1) ↦ ρ a.castSucc)
        (fun a b : Fin (n + 1) ↦ m a.castSucc b.castSucc) v (varMergedPhase φ)
        (varMergedChemPot ρ W ε₀ φ gPot) t q) ∧
      (∀ a ξ, ContDiff ℝ 1 ξ → P_ξ ξ → VarChemEq Ω (fun a : Fin (n + 1) ↦ ρ a.castSucc)
        (cahnHilliardHelmholtz
          (fun p ↦ floryHugginsBar W (fun a b ↦ χ a.castSucc b.castSucc) p / ε₀) ε₀
          (fun a b ↦ κ a.castSucc b.castSucc))
        (varMergedPhase φ) lam (varMergedChemPot ρ W ε₀ φ gPot) t a ξ) := by
  let L := Fin.last (n + 1); let ρHat : Fin (n + 1) → ℝ := fun a ↦ ρ a.castSucc
  let mHat : Fin (n + 1) → Fin (n + 1) → ℝ := fun a b ↦ m a.castSucc b.castSucc
  let χHat : Fin (n + 1) → Fin (n + 1) → ℝ := fun a b ↦ χ a.castSucc b.castSucc
  let κHat : Fin (n + 1) → Fin (n + 1) → ℝ := fun a b ↦ κ a.castSucc b.castSucc
  let φHat := varMergedPhase φ; let gHat := varMergedChemPot ρ W ε₀ φ gPot
  let Ψ := cahnHilliardHelmholtz (d := d) (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ
  let ΨHat := cahnHilliardHelmholtz (d := d) (fun p ↦ floryHugginsBar W χHat p / ε₀) ε₀ κHat
  have hΩ_meas := hΩ.measurableSet
  have hφ_pos_Ω : ∀ α x, x ∈ Ω → 0 < φ α t x := fun α x hx ↦ hφ_pos α x (subset_closure hx)
  have hhm_col : ∀ a : Fin (n + 1), a ≠ 0 → m a.castSucc 0 = m a.castSucc L := fun a ha ↦ by
    rw [hm_symm a.castSucc 0, hm_symm a.castSucc L, hm_eq a ha]
  have hφ_gc : ∀ α, Continuous (gradient (φ α t)) :=
    fun α ↦ (hφ_c1 α).continuous_gradient (by simp)
  have hg_gc : ∀ α, Continuous (gradient (gPot α t)) :=
    fun α ↦ (hg_c1 α).continuous_gradient (by simp)
  have hlam_gc := hlam_c1.continuous_gradient (by simp)
  have hM_c : ∀ α β, ContinuousOn (fun x ↦ mobilityMatrix m (fun γ ↦ φ γ t x) α β) (closure Ω) :=
    fun α β ↦ (cont_mobilityMatrix m (fun γ ↦ (hφ_c1 γ).continuous) α β).continuousOn
  have hφHat_c1 : ∀ a, ContDiff ℝ 1 (φHat a t) := cd_varMergedPhase hφ_c1
  have hMHat_c : ∀ a b,
      ContinuousOn (fun x ↦ mobilityMatrix mHat (fun c ↦ φHat c t x) a b) (closure Ω) :=
    fun a b ↦ (cont_mobilityMatrix mHat (fun c ↦ (hφHat_c1 c).continuous) a b).continuousOn
  have hgHat0_eq : gHat 0 t = fun y ↦ gPot 0 t y + ((ρ 0)⁻¹ * (W / ε₀)) *
      (Real.log (φ 0 t y + φ L t y) - Real.log (φ 0 t y)) := by
    ext y; simp [gHat, varMergedChemPot_apply, L, mul_assoc]
  have hgrad_gHat0 : ∀ x ∈ closure Ω, gradient (gHat 0 t) x = gradient (gPot 0 t) x +
      ((ρ 0)⁻¹ * (W / ε₀)) • ((φ 0 t x + φ L t x)⁻¹ • (gradient (φ 0 t) x + gradient (φ L t) x) -
        (φ 0 t x)⁻¹ • gradient (φ 0 t) x) := fun x hx ↦ by
    have hd0 := (hφ_c1 0).differentiable (by simp) x
    have hdL := (hφ_c1 L).differentiable (by simp) x
    have h0ne := (hφ_pos 0 x hx).ne'
    have hsne := (add_pos (hφ_pos 0 x hx) (hφ_pos L x hx)).ne'
    rw [hgHat0_eq, show (fun y ↦ gPot 0 t y + ((ρ 0)⁻¹ * (W / ε₀)) *
          (Real.log (φ 0 t y + φ L t y) - Real.log (φ 0 t y))) = (gPot 0 t) +
        ((ρ 0)⁻¹ * (W / ε₀)) • (fun y ↦ Real.log (φ 0 t y + φ L t y) - Real.log (φ 0 t y)) from rfl,
      TauCeti.gradient_add ((hg_c1 0).differentiable (by simp) x)
        ((((hd0.fun_add hdL).log hsne).fun_sub (hd0.log h0ne)).const_smul _),
      TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
      show (fun y ↦ Real.log (φ 0 t y + φ L t y) - Real.log (φ 0 t y)) =
        (fun y ↦ Real.log (φ 0 t y + φ L t y)) - fun y ↦ Real.log (φ 0 t y) from rfl,
      TauCeti.gradient_sub ((hd0.fun_add hdL).log hsne) (hd0.log h0ne),
      grad_log_eq (hd0.fun_add hdL) hsne, grad_log_eq hd0 h0ne,
      show (fun y ↦ φ 0 t y + φ L t y) = φ 0 t + φ L t from rfl, TauCeti.gradient_add hd0 hdL]
  have hgrad_merge_0 : ∀ x ∈ Ω, φ 0 t x • gradient (gPot 0 t) x +
      φ L t x • gradient (gPot L t) x = (φ 0 t x + φ L t x) • gradient (gHat 0 t) x :=
    fun x hx ↦ by
      have hL_ev : (fun y ↦ ρ 0 * gPot L t y - (W / ε₀) * Real.log (φ L t y)) =ᶠ[𝓝 x]
          fun y ↦ ρ 0 * gPot 0 t y - (W / ε₀) * Real.log (φ 0 t y) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦ (hchem_diff_pt y hy).symm⟩
      have hgrad_eq := hL_ev.gradient.eq_of_nhds
      have hgw : ∀ f : Euc d → ℝ, DifferentiableAt ℝ f x →
          gradient (fun y ↦ (W / ε₀) * f y) x = (W / ε₀) • gradient f x := fun f _ ↦ by
        change gradient ((W / ε₀) • f) x = _
        rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
      have hd_log : ∀ α, DifferentiableAt ℝ (fun y ↦ Real.log (φ α t y)) x :=
        fun α ↦ ((hφ_c1 α).differentiable (by simp) x).log (hφ_pos_Ω α x hx).ne'
      rw [grad_linear_comb ((hg_c1 L).differentiable (by simp) x) ((hd_log L).const_mul _),
        grad_linear_comb ((hg_c1 0).differentiable (by simp) x) ((hd_log 0).const_mul _),
        hgw _ (hd_log L), hgw _ (hd_log 0),
        grad_log_eq ((hφ_c1 L).differentiable (by simp) x) (hφ_pos_Ω L x hx).ne',
        grad_log_eq ((hφ_c1 0).differentiable (by simp) x) (hφ_pos_Ω 0 x hx).ne'] at hgrad_eq
      have hsmul_gL : ρ 0 • gradient (gPot L t) x = ρ 0 • gradient (gPot 0 t) x +
          (W / ε₀) • ((φ L t x)⁻¹ • gradient (φ L t) x - (φ 0 t x)⁻¹ • gradient (φ 0 t) x) := by
        rw [smul_sub, sub_eq_iff_eq_add.mp hgrad_eq]; abel
      have hsmul_gHat0 : ρ 0 • gradient (gHat 0 t) x = ρ 0 • gradient (gPot 0 t) x +
          (W / ε₀) • ((φ 0 t x + φ L t x)⁻¹ • (gradient (φ 0 t) x + gradient (φ L t) x) -
            (φ 0 t x)⁻¹ • gradient (φ 0 t) x) := by
        rw [hgrad_gHat0 x (subset_closure hx), smul_add, smul_smul, ← mul_assoc,
          mul_inv_cancel₀ hρ0, one_mul]
      refine smul_right_injective (Euc d) hρ0 ?_
      change ρ 0 • (φ 0 t x • gradient (gPot 0 t) x + φ L t x • gradient (gPot L t) x) =
        ρ 0 • ((φ 0 t x + φ L t x) • gradient (gHat 0 t) x)
      rw [smul_add, smul_comm (ρ 0) (φ 0 t x), smul_comm (ρ 0) (φ L t x),
        smul_comm (ρ 0) (φ 0 t x + φ L t x), hsmul_gL, hsmul_gHat0]
      ext i; simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [(hφ_pos_Ω 0 x hx).ne', (hφ_pos_Ω L x hx).ne',
        (add_pos (hφ_pos_Ω 0 x hx) (hφ_pos_Ω L x hx)).ne']; ring
  have hgHat_c1 : ∀ a, ∀ x ∈ Ω, DifferentiableAt ℝ (gHat a t) x := fun a x hx ↦ by
    by_cases ha : a = 0
    · subst ha; rw [hgHat0_eq]
      exact ((hg_c1 0).differentiable (by simp) x).add
        ((((((hφ_c1 0).differentiable (by simp) x).add
          ((hφ_c1 L).differentiable (by simp) x)).log (add_pos (hφ_pos_Ω 0 x hx)
          (hφ_pos_Ω L x hx)).ne').sub (((hφ_c1 0).differentiable (by simp) x).log
          (hφ_pos_Ω 0 x hx).ne')).const_mul _)
    · rw [show gHat a t = gPot a.castSucc t from funext fun y ↦ by simp [gHat, ha]]
      exact (hg_c1 a.castSucc).differentiable (by simp) x
  have hgHat_cont : ∀ a, ContinuousOn (gHat a t) (closure Ω) := fun a ↦ by
    by_cases ha : a = 0
    · subst ha; rw [hgHat0_eq]
      exact (hg_c1 0).continuous.continuousOn.add (continuousOn_const.mul
        (((((hφ_c1 0).continuous.continuousOn.add (hφ_c1 L).continuous.continuousOn).log
          fun y hy ↦ (add_pos (hφ_pos 0 y hy) (hφ_pos L y hy)).ne')).sub
          ((hφ_c1 0).continuous.continuousOn.log fun y hy ↦ (hφ_pos 0 y hy).ne')))
    · rw [show gHat a t = gPot a.castSucc t from funext fun y ↦ by simp [gHat, ha]]
      exact (hg_c1 a.castSucc).continuous.continuousOn
  have hgHat_gc : ∀ a, ContinuousOn (gradient (gHat a t)) (closure Ω) := fun a ↦ by
    by_cases ha : a = 0
    · subst ha; refine ContinuousOn.congr ?_ (fun x hx ↦ hgrad_gHat0 x hx)
      have hinvS := ((hφ_c1 0).continuous.continuousOn.add (hφ_c1 L).continuous.continuousOn).inv₀
        fun x hx ↦ (add_pos (hφ_pos 0 x hx) (hφ_pos L x hx)).ne'
      have hinv0 := (hφ_c1 0).continuous.continuousOn.inv₀ fun x hx ↦ (hφ_pos 0 x hx).ne'
      exact (hg_gc 0).continuousOn.add ((continuousOn_const (c := (ρ 0)⁻¹ * (W / ε₀))).smul
        ((hinvS.smul ((hφ_gc 0).continuousOn.add (hφ_gc L).continuousOn)).sub
          (hinv0.smul (hφ_gc 0).continuousOn)))
    · rw [show gradient (gHat a t) = gradient (gPot a.castSucc t) by
        rw [show gHat a t = gPot a.castSucc t from funext fun y ↦ by simp [gHat, ha]]]
      exact (hg_gc a.castSucc).continuousOn
  have hρ_sum_eq : ∀ x, totalDensity ρHat (fun a ↦ φHat a t x) =
      totalDensity ρ (fun α ↦ φ α t x) := fun x ↦ by
    simp only [totalDensity_apply, sum_fin_succ_succ, Fin.sum_univ_succ, ρHat, φHat,
      varMergedPhase_apply, Fin.castSucc_zero, Fin.succ_ne_zero, ↓reduceIte, Fin.castSucc_succ,
      ← hρ_eq]; ring
  have hdtρ_eq : ∀ x ∈ Ω, deriv (fun s ↦ totalDensity ρHat (fun a ↦ φHat a s x)) t =
      deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t := fun x hx ↦ by
    have hdHat : HasDerivAt (fun s ↦ totalDensity ρHat (fun a ↦ φHat a s x))
        (∑ a : Fin (n + 1), ρHat a * deriv (fun s ↦ φHat a s x) t) t := by
      rw [show (fun s ↦ totalDensity ρHat (fun a ↦ φHat a s x)) = fun s ↦ ∑ a, ρHat a * φHat a s x
        from funext fun s ↦ totalDensity_apply _ _]
      refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.const_mul (ρHat a) ?_
      by_cases ha : a = 0
      · subst ha; exact ((hφ_d_pt 0 x hx).hasDerivAt.add (hφ_d_pt L x hx).hasDerivAt).congr_deriv
          (deriv_fun_add (hφ_d_pt 0 x hx) (hφ_d_pt L x hx)).symm
      · rw [show (fun s ↦ φHat a s x) = fun s ↦ φ a.castSucc s x from
            funext fun s ↦ by simp [φHat, ha]]
        exact (hφ_d_pt a.castSucc x hx).hasDerivAt
    have hdOrig : HasDerivAt (fun s ↦ totalDensity ρ (fun α ↦ φ α s x))
        (∑ α : Fin (n + 2), ρ α * deriv (fun s ↦ φ α s x) t) t := by
      rw [show (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) = fun s ↦ ∑ α, ρ α * φ α s x
        from funext fun s ↦ totalDensity_apply _ _]
      exact HasDerivAt.fun_sum fun α _ ↦ (hφ_d_pt α x hx).hasDerivAt.const_mul (ρ α)
    rw [hdHat.deriv, hdOrig.deriv, Fin.sum_univ_succ, sum_fin_succ_succ]
    simp only [ρHat, φHat, Fin.castSucc_zero, varMergedPhase_apply, ↓reduceIte,
      Fin.succ_ne_zero, Fin.castSucc_succ]
    rw [show deriv (fun s ↦ φ 0 s x + φ L s x) t =
      deriv (fun s ↦ φ 0 s x) t + deriv (fun s ↦ φ L s x) t from
      deriv_fun_add (hφ_d_pt 0 x hx) (hφ_d_pt L x hx), ← hρ_eq]; ring
  have hflux_row_eq : ∀ x ∈ Ω, ∀ (u : Euc d) (a : Fin (n + 1)),
      (if a = 0 then ∑ β : Fin (n + 2), (mobilityMatrix m (fun γ ↦ φ γ t x) 0 β +
          mobilityMatrix m (fun γ ↦ φ γ t x) L β) * ⟪gradient (gPot β t) x, u⟫_ℝ
        else ∑ β : Fin (n + 2), mobilityMatrix m (fun γ ↦ φ γ t x) a.castSucc β *
          ⟪gradient (gPot β t) x, u⟫_ℝ) =
      ∑ b : Fin (n + 1),
        mobilityMatrix mHat (fun c ↦ φHat c t x) a b * ⟪gradient (gHat b t) x, u⟫_ℝ := by
    intro x hx u a
    have hin : φ 0 t x * ⟪gradient (gPot 0 t) x, u⟫_ℝ + φ L t x * ⟪gradient (gPot L t) x, u⟫_ℝ =
        (φ 0 t x + φ L t x) * ⟪gradient (gHat 0 t) x, u⟫_ℝ := by
      have hc := congr_arg (fun w ↦ ⟪w, u⟫_ℝ) (hgrad_merge_0 x hx)
      simp only [inner_add_left, real_inner_smul_left] at hc; exact hc
    by_cases ha : a = 0
    · subst ha; have h0L_ne : (0 : Fin (n + 2)) ≠ L := Fin.ne_of_lt (Fin.last_pos (n := n))
      have h00_L0 : mobilityMatrix m (fun γ ↦ φ γ t x) 0 0 +
          mobilityMatrix m (fun γ ↦ φ γ t x) L 0 =
          φ 0 t x * ∑ k : Fin n, m 0 k.succ.castSucc * φ k.succ.castSucc t x := by
        rw [mobilityMatrix_self, mobilityMatrix_ne _ _ h0L_ne.symm,
          Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (n + 2))), sum_fin_succ_succ,
          hm_symm L 0]; dsimp only [L]; ring
      have h0L_LL : mobilityMatrix m (fun γ ↦ φ γ t x) 0 L +
          mobilityMatrix m (fun γ ↦ φ γ t x) L L =
          φ L t x * ∑ k : Fin n, m 0 k.succ.castSucc * φ k.succ.castSucc t x := by
        rw [mobilityMatrix_ne _ _ h0L_ne, mobilityMatrix_self,
          Finset.sum_erase_eq_sub (Finset.mem_univ L), sum_fin_succ_succ,
          hm_symm (Fin.last (n + 1)) 0,
          Finset.sum_congr rfl fun k _ ↦ by rw [← hm_eq k.succ (Fin.succ_ne_zero k)]]
        dsimp only [L]; ring
      have hhat00 : mobilityMatrix mHat (fun c ↦ φHat c t x) 0 0 =
          (φ 0 t x + φ L t x) * ∑ k : Fin n, m 0 k.succ.castSucc * φ k.succ.castSucc t x := by
        rw [mobilityMatrix_self, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (n + 1))),
          Fin.sum_univ_succ]
        simp only [φHat, varMergedPhase_apply, mHat, Fin.castSucc_zero, Fin.succ_ne_zero,
          ↓reduceIte]
        dsimp only [L]; ring
      have hm_c : (mobilityMatrix m (fun γ ↦ φ γ t x) 0 0 +
            mobilityMatrix m (fun γ ↦ φ γ t x) L 0) * ⟪gradient (gPot 0 t) x, u⟫_ℝ +
          (mobilityMatrix m (fun γ ↦ φ γ t x) 0 L + mobilityMatrix m (fun γ ↦ φ γ t x) L L) *
            ⟪gradient (gPot L t) x, u⟫_ℝ =
          mobilityMatrix mHat (fun c ↦ φHat c t x) 0 0 * ⟪gradient (gHat 0 t) x, u⟫_ℝ := by
        rw [h00_L0, h0L_LL, hhat00]
        linear_combination (∑ k : Fin n, m 0 k.succ.castSucc * φ k.succ.castSucc t x) * hin
      have hmid : (∑ k : Fin n, (mobilityMatrix m (fun γ ↦ φ γ t x) 0 k.succ.castSucc +
            mobilityMatrix m (fun γ ↦ φ γ t x) L k.succ.castSucc) *
              ⟪gradient (gPot k.succ.castSucc t) x, u⟫_ℝ) =
          ∑ k : Fin n, mobilityMatrix mHat (fun c ↦ φHat c t x) 0 k.succ *
            ⟪gradient (gHat k.succ t) x, u⟫_ℝ := Finset.sum_congr rfl fun k _ ↦ by
        have hk := Fin.succ_ne_zero k
        rw [mobilityMatrix_merge_sum_endpoints m (fun γ ↦ φ γ t x) hm_eq hk,
          show gHat k.succ t = gPot k.succ.castSucc t from funext fun y ↦ by simp [gHat, hk]]; rfl
      simp only [↓reduceIte, sum_fin_succ_succ, Fin.sum_univ_succ]; linarith [hm_c, hmid]
    · simp only [ha, ↓reduceIte, sum_fin_succ_succ, Fin.sum_univ_succ]
      have h0L : mobilityMatrix m (fun γ ↦ φ γ t x) a.castSucc 0 * ⟪gradient (gPot 0 t) x, u⟫_ℝ +
          mobilityMatrix m (fun γ ↦ φ γ t x) a.castSucc L * ⟪gradient (gPot L t) x, u⟫_ℝ =
          mobilityMatrix mHat (fun c ↦ φHat c t x) a 0 * ⟪gradient (gHat 0 t) x, u⟫_ℝ := by
        rw [mobilityMatrix_ne _ _ (show a.castSucc ≠ 0 by simp [Fin.ext_iff, ha]),
          mobilityMatrix_ne _ _ (Fin.ne_of_lt (Fin.castSucc_lt_last a)), mobilityMatrix_ne _ _ ha]
        simp only [mHat, φHat, varMergedPhase_apply, ha, ↓reduceIte, Fin.castSucc_zero]
        rw [← hhm_col a ha]; linear_combination (-m a.castSucc 0 * φ a.castSucc t x) * hin
      have hmid : (∑ k : Fin n, mobilityMatrix m (fun γ ↦ φ γ t x) a.castSucc k.succ.castSucc *
            ⟪gradient (gPot k.succ.castSucc t) x, u⟫_ℝ) =
          ∑ k : Fin n, mobilityMatrix mHat (fun c ↦ φHat c t x) a k.succ *
            ⟪gradient (gHat k.succ t) x, u⟫_ℝ := Finset.sum_congr rfl fun k _ ↦ by
        have hk := Fin.succ_ne_zero k
        rw [mobilityMatrix_merge_other m (fun γ ↦ φ γ t x) hhm_col ha hk,
          show gHat k.succ t = gPot k.succ.castSucc t from funext fun y ↦ by simp [gHat, hk]]; rfl
      linarith [h0L, hmid]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw hw_p; rw [varMomentumEq_iff]
    have hm1 : (∫ x in Ω, ⟪(1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρHat (fun a ↦ φHat a s x)) t •
          v t x + totalDensity ρHat (fun a ↦ φHat a t x) • deriv (fun s ↦ v s x) t, w x⟫_ℝ) =
        ∫ x in Ω, ⟪(1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x +
          totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t, w x⟫_ℝ :=
      setIntegral_congr_fun hΩ_meas fun x hx ↦ by rw [hdtρ_eq x hx, hρ_sum_eq x]
    have hmc : cSkw volume Ω (fun x ↦ totalDensity ρHat (fun a ↦ φHat a t x) • v t x) (v t) w =
        cSkw volume Ω (fun x ↦ totalDensity ρ (fun α ↦ φ α t x) • v t x) (v t) w := by
      simp_rw [hρ_sum_eq]
    have hmg : (∫ x in Ω, totalDensity ρHat (fun a ↦ φHat a t x) * gGrav * ⟪jVec, w x⟫_ℝ) =
        ∫ x in Ω, totalDensity ρ (fun α ↦ φ α t x) * gGrav * ⟪jVec, w x⟫_ℝ :=
      setIntegral_congr_fun hΩ_meas fun x _ ↦ by rw [hρ_sum_eq x]
    have hmchem : (∑ a : Fin (n + 1), ∫ x in Ω,
          φHat a t x * ⟪gradient (fun y ↦ ρHat a * gHat a t y - lam t y) x, w x⟫_ℝ) =
        ∑ α : Fin (n + 2), ∫ x in Ω,
          φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, w x⟫_ℝ := by
      have hIH : ∀ a, IntegrableOn (fun x ↦
          φHat a t x * ⟪gradient (fun y ↦ ρHat a * gHat a t y - lam t y) x, w x⟫_ℝ) Ω := fun a ↦
        (int_bdd hbdd ((hφHat_c1 a).continuous.continuousOn.mul
          (((continuousOn_const (c := ρHat a)).mul
            ((hgHat_gc a).inner hw.continuous.continuousOn)).sub
            (hlam_gc.continuousOn.inner hw.continuous.continuousOn)))).congr_fun (fun x hx ↦ by
              rw [grad_linear_comb (c := ρHat a) (hgHat_c1 a x hx)
                  (hlam_c1.differentiable (by simp) x),
                inner_sub_left, real_inner_smul_left]; rfl) hΩ_meas
      have hIO : ∀ α, IntegrableOn (fun x ↦
          φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, w x⟫_ℝ) Ω := fun α ↦
        (int_bdd hbdd ((hφ_c1 α).continuous.continuousOn.mul
          (((continuousOn_const (c := ρ α)).mul
            ((hg_gc α).continuousOn.inner hw.continuous.continuousOn)).sub
            (hlam_gc.continuousOn.inner hw.continuous.continuousOn)))).congr_fun (fun x _ ↦ by
              rw [grad_linear_comb (c := ρ α) ((hg_c1 α).differentiable (by simp) x)
                (hlam_c1.differentiable (by simp) x),
                inner_sub_left, real_inner_smul_left]; rfl) hΩ_meas
      rw [← integral_finsetSum Finset.univ (fun a _ ↦ hIH a),
        ← integral_finsetSum Finset.univ (fun α _ ↦ hIO α)]
      refine setIntegral_congr_fun hΩ_meas fun x hx ↦ ?_
      have hL_s : (∑ a : Fin (n + 1), φHat a t x *
            ⟪gradient (fun y ↦ ρHat a * gHat a t y - lam t y) x, w x⟫_ℝ) =
          ∑ a : Fin (n + 1), φHat a t x *
            (ρHat a * ⟪gradient (gHat a t) x, w x⟫_ℝ - ⟪gradient (lam t) x, w x⟫_ℝ) :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [grad_linear_comb (hgHat_c1 a x hx) (hlam_c1.differentiable (by simp) x),
            inner_sub_left, real_inner_smul_left]
      have hR_s : (∑ α : Fin (n + 2), φ α t x *
            ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, w x⟫_ℝ) =
          ∑ α : Fin (n + 2), φ α t x *
            (ρ α * ⟪gradient (gPot α t) x, w x⟫_ℝ - ⟪gradient (lam t) x, w x⟫_ℝ) :=
        Finset.sum_congr rfl fun α _ ↦ by
          rw [grad_linear_comb ((hg_c1 α).differentiable (by simp) x)
              (hlam_c1.differentiable (by simp) x), inner_sub_left, real_inner_smul_left]
      rw [hL_s, hR_s, Fin.sum_univ_succ, sum_fin_succ_succ]
      simp only [ρHat, φHat, varMergedPhase_apply, Fin.castSucc_zero, Fin.succ_ne_zero, ↓reduceIte]
      have hin0 := congr_arg (fun z ↦ ⟪z, w x⟫_ℝ) (hgrad_merge_0 x hx)
      simp only [inner_add_left, real_inner_smul_left] at hin0
      have hmid : (∑ k : Fin n, φ k.succ.castSucc t x * (ρ k.succ.castSucc *
            ⟪gradient (gHat k.succ t) x, w x⟫_ℝ - ⟪gradient (lam t) x, w x⟫_ℝ)) =
          ∑ k : Fin n, φ k.succ.castSucc t x * (ρ k.succ.castSucc *
            ⟪gradient (gPot k.succ.castSucc t) x, w x⟫_ℝ - ⟪gradient (lam t) x, w x⟫_ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show gHat k.succ t = gPot k.succ.castSucc t from
            funext fun y ↦ by simp [gHat, Fin.succ_ne_zero k]]
      rw [hmid, ← hρ_eq]; linear_combination -ρ 0 * hin0
    rw [hm1, hmc, hmg, hmchem]; exact varMomentumEq_iff.mp (hmom w hw hw_p)
  · intro a ψ hψ hψ_p; rw [varPhaseEq_iff]
    have hψ_g := hψ.continuous_gradient (by simp)
    by_cases ha : a = 0
    · subst ha; have hp0 := varPhaseEq_iff.mp (hphase 0 ψ hψ hψ_p)
      have hpL := varPhaseEq_iff.mp (hphase L ψ hψ hψ_p)
      have hdt : (∫ x in Ω, deriv (fun s ↦ φHat 0 s x) t * ψ x) =
          (∫ x in Ω, deriv (fun s ↦ φ 0 s x) t * ψ x) +
            ∫ x in Ω, deriv (fun s ↦ φ L s x) t * ψ x := by
        rw [setIntegral_congr_fun hΩ_meas (fun x hx ↦ by
            change deriv (fun s ↦ φ 0 s x + φ L s x) t * ψ x = _
            rw [deriv_fun_add (hφ_d_pt 0 x hx) (hφ_d_pt L x hx), add_mul]),
          int_add hbdd (f := fun x ↦ deriv (fun s ↦ φ 0 s x) t * ψ x)
            (g := fun x ↦ deriv (fun s ↦ φ L s x) t * ψ x)
            ((hdtφ_cont 0).mul hψ.continuous.continuousOn)
            ((hdtφ_cont L).mul hψ.continuous.continuousOn)]
      have hadv : (∫ x in Ω, φHat 0 t x * ⟪v t x, gradient ψ x⟫_ℝ) =
          (∫ x in Ω, φ 0 t x * ⟪v t x, gradient ψ x⟫_ℝ) +
            ∫ x in Ω, φ L t x * ⟪v t x, gradient ψ x⟫_ℝ := by
        simp_rw [show ∀ x, φHat 0 t x * ⟪v t x, gradient ψ x⟫_ℝ =
          φ 0 t x * ⟪v t x, gradient ψ x⟫_ℝ + φ L t x * ⟪v t x, gradient ψ x⟫_ℝ from
          fun x ↦ by simp [φHat, varMergedPhase_apply]; ring]
        exact int_add hbdd ((hφ_c1 0).continuous.continuousOn.mul (hv_cont.inner hψ_g.continuousOn))
          ((hφ_c1 L).continuous.continuousOn.mul (hv_cont.inner hψ_g.continuousOn))
      have hflux : ∑ b, ∫ x in Ω, mobilityMatrix mHat (fun c ↦ φHat c t x) 0 b *
            ⟪gradient (gHat b t) x, gradient ψ x⟫_ℝ =
          (∑ β, ∫ x in Ω, mobilityMatrix m (fun γ ↦ φ γ t x) 0 β *
            ⟪gradient (gPot β t) x, gradient ψ x⟫_ℝ) +
          (∑ β, ∫ x in Ω, mobilityMatrix m (fun γ ↦ φ γ t x) L β *
            ⟪gradient (gPot β t) x, gradient ψ x⟫_ℝ) := by
        rw [← int_sum Finset.univ hbdd (f := fun b x ↦
              mobilityMatrix mHat (fun c ↦ φHat c t x) 0 b *
                ⟪gradient (gHat b t) x, gradient ψ x⟫_ℝ)
              (fun b _ ↦ (hMHat_c 0 b).mul ((hgHat_gc b).inner hψ_g.continuousOn)),
          ← int_sum Finset.univ hbdd (f := fun β x ↦
              mobilityMatrix m (fun γ ↦ φ γ t x) 0 β *
                ⟪gradient (gPot β t) x, gradient ψ x⟫_ℝ)
              (fun β _ ↦ (hM_c 0 β).mul ((hg_gc β).continuousOn.inner hψ_g.continuousOn)),
          ← int_sum Finset.univ hbdd (f := fun β x ↦
              mobilityMatrix m (fun γ ↦ φ γ t x) L β *
                ⟪gradient (gPot β t) x, gradient ψ x⟫_ℝ)
              (fun β _ ↦ (hM_c L β).mul ((hg_gc β).continuousOn.inner hψ_g.continuousOn)),
          ← int_add hbdd
            (f := fun x ↦ ∑ β, mobilityMatrix m (fun γ ↦ φ γ t x) 0 β *
              ⟪gradient (gPot β t) x, gradient ψ x⟫_ℝ)
            (g := fun x ↦ ∑ β, mobilityMatrix m (fun γ ↦ φ γ t x) L β *
              ⟪gradient (gPot β t) x, gradient ψ x⟫_ℝ)
            (continuousOn_finsetSum Finset.univ fun β _ ↦ (hM_c 0 β).mul
              ((hg_gc β).continuousOn.inner hψ_g.continuousOn))
            (continuousOn_finsetSum Finset.univ fun β _ ↦ (hM_c L β).mul
              ((hg_gc β).continuousOn.inner hψ_g.continuousOn))]
        refine setIntegral_congr_fun hΩ_meas fun x hx ↦ ?_
        have hrow := (hflux_row_eq x hx (gradient ψ x) 0).symm
        simp only [↓reduceIte] at hrow; rw [hrow]; simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hdt, hadv, hflux]; change _ + (ρ 0)⁻¹ * _ = 0
      dsimp only [L] at hpL; rw [← hρ_eq] at hpL; linarith [hp0, hpL]
    · have hdt : (∫ x in Ω, deriv (fun s ↦ φHat a s x) t * ψ x) =
          ∫ x in Ω, deriv (fun s ↦ φ a.castSucc s x) t * ψ x :=
        setIntegral_congr_fun hΩ_meas fun x _ ↦ by
          rw [show (fun s ↦ φHat a s x) = fun s ↦ φ a.castSucc s x from
            funext fun s ↦ by simp [φHat, ha]]
      have hadv : (∫ x in Ω, φHat a t x * ⟪v t x, gradient ψ x⟫_ℝ) =
          ∫ x in Ω, φ a.castSucc t x * ⟪v t x, gradient ψ x⟫_ℝ :=
        setIntegral_congr_fun hΩ_meas fun x _ ↦ by simp [φHat, ha]
      have hflux := sum_setInt_congr hΩ_meas hbdd Finset.univ Finset.univ
        (f := fun b x ↦ mobilityMatrix mHat (fun c ↦ φHat c t x) a b *
          ⟪gradient (gHat b t) x, gradient ψ x⟫_ℝ)
        (g := fun β x ↦ mobilityMatrix m (fun γ ↦ φ γ t x) a.castSucc β *
          ⟪gradient (gPot β t) x, gradient ψ x⟫_ℝ)
        (fun b _ ↦ (hMHat_c a b).mul ((hgHat_gc b).inner hψ_g.continuousOn))
        (fun β _ ↦ (hM_c a.castSucc β).mul ((hg_gc β).continuousOn.inner hψ_g.continuousOn))
        fun x hx ↦ by
          have hrow := (hflux_row_eq x hx (gradient ψ x) a).symm
          simp only [ha, ↓reduceIte] at hrow; exact hrow
      rw [hdt, hadv, hflux]; exact varPhaseEq_iff.mp (hphase a.castSucc ψ hψ hψ_p)
  · intro q hq hq_p; rw [varDivEq_iff]
    have hq_g := hq.continuous_gradient (by simp)
    have hflux := dsum_inv_setInt_congr hΩ_meas hbdd Finset.univ Finset.univ
      (fun a ↦ (ρHat a)⁻¹) (fun α ↦ (ρ α)⁻¹)
      (f := fun a b x ↦ mobilityMatrix mHat (fun c ↦ φHat c t x) a b *
        ⟪gradient (gHat b t) x, gradient q x⟫_ℝ)
      (g := fun α β x ↦ mobilityMatrix m (fun γ ↦ φ γ t x) α β *
        ⟪gradient (gPot β t) x, gradient q x⟫_ℝ)
      (fun a _ b _ ↦ (hMHat_c a b).mul ((hgHat_gc b).inner hq_g.continuousOn))
      (fun α _ β _ ↦ (hM_c α β).mul ((hg_gc β).continuousOn.inner hq_g.continuousOn))
      fun x hx ↦ by
        conv_lhs => rw [Fin.sum_univ_succ]
        conv_rhs => rw [sum_fin_succ_succ]
        simp only [ρHat, ← hρ_eq]
        have h0 := hflux_row_eq x hx (gradient q x) 0
        simp only [↓reduceIte] at h0; simp_rw [add_mul, Finset.sum_add_distrib] at h0
        have h0' : (ρ 0)⁻¹ * ∑ β, mobilityMatrix m (fun γ ↦ φ γ t x) 0 β *
              ⟪gradient (gPot β t) x, gradient q x⟫_ℝ +
            (ρ 0)⁻¹ * ∑ β, mobilityMatrix m (fun γ ↦ φ γ t x) L β *
              ⟪gradient (gPot β t) x, gradient q x⟫_ℝ =
            (ρ 0)⁻¹ * ∑ b, mobilityMatrix mHat (fun c ↦ φHat c t x) 0 b *
              ⟪gradient (gHat b t) x, gradient q x⟫_ℝ := by
          rw [← mul_add]; exact congrArg ((ρ 0)⁻¹ * ·) h0
        have hmid : (∑ k : Fin n, (ρ k.succ.castSucc)⁻¹ * ∑ β,
              mobilityMatrix m (fun γ ↦ φ γ t x) k.succ.castSucc β *
                ⟪gradient (gPot β t) x, gradient q x⟫_ℝ) =
            ∑ k : Fin n, (ρ k.succ.castSucc)⁻¹ * ∑ b,
              mobilityMatrix mHat (fun c ↦ φHat c t x) k.succ b *
                ⟪gradient (gHat b t) x, gradient q x⟫_ℝ :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hk := hflux_row_eq x hx (gradient q x) k.succ
            simp only [Fin.succ_ne_zero k, ↓reduceIte] at hk; rw [hk]
        simp_rw [← Finset.mul_sum]; simp only [Fin.castSucc_zero]; dsimp only [L] at h0' ⊢
        linarith [h0', hmid]
    rw [hflux]; exact varDivEq_iff.mp (hdiv q hq hq_p)
  · intro a ξ hξ hξ_p; rw [varChemEq_iff]
    have hc_a := varChemEq_iff.mp (hchem a.castSucc ξ hξ hξ_p)
    have hgrad_psi_eq : ∀ x,
        partialGradPsi ΨHat (fun b ↦ φHat b t x) (fun b ↦ gradient (φHat b t) x) a =
          partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) a.castSucc := fun x ↦ by
      rw [partialGradPsi_cahnHilliardHelmholtz _ ε₀ (fun a b ↦ hκ_symm _ _),
        partialGradPsi_cahnHilliardHelmholtz _ ε₀ hκ_symm]
      congr 1; rw [Fin.sum_univ_succ, sum_fin_succ_succ]
      simp only [φHat, Fin.castSucc_zero, Fin.succ_ne_zero, ↓reduceIte, grad_varMergedPhase hφ_c1]
      rw [show κ a.castSucc L = κ a.castSucc 0 by
        rw [hκ_symm a.castSucc L, ← hκ_eq a.castSucc, hκ_symm 0 a.castSucc], smul_add]; abel
    have hphi_psi_eq : ∀ x ∈ Ω, ρHat a * gHat a t x -
          partialPhiPsi ΨHat (fun b ↦ φHat b t x) (fun b ↦ gradient (φHat b t) x) a =
        ρ a.castSucc * gPot a.castSucc t x -
          partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) a.castSucc :=
      fun x hx ↦ by
        have hpos_hat : ∀ b, 0 < φHat b t x := fun b ↦ by
          by_cases hb : b = 0
          · subst hb; exact add_pos (hφ_pos_Ω 0 x hx) (hφ_pos_Ω L x hx)
          · simp [φHat, varMergedPhase_apply, hb, hφ_pos_Ω b.castSucc x hx]
        rw [partialPhiPsi_fh_ch W ε₀ (fun a b ↦ hχ_symm _ _) κHat hpos_hat _ a,
          partialPhiPsi_fh_ch W ε₀ hχ_symm κ (fun α ↦ hφ_pos_Ω α x hx) _ a.castSucc]
        have hsum_χ : ∑ c : Fin (n + 1), χHat a c * φHat c t x =
            ∑ γ : Fin (n + 2), χ a.castSucc γ * φ γ t x := by
          rw [Fin.sum_univ_succ, sum_fin_succ_succ]
          simp only [χHat, φHat, varMergedPhase_apply, Fin.castSucc_zero, Fin.succ_ne_zero,
            ↓reduceIte]
          rw [show χ a.castSucc L = χ a.castSucc 0 by
            rw [hχ_symm a.castSucc L, ← hχ_eq a.castSucc, hχ_symm 0 a.castSucc]]; ring
        by_cases ha : a = 0
        · subst ha
          simp only [ρHat, gHat, varMergedChemPot_apply, φHat, varMergedPhase_apply, ↓reduceIte,
            Fin.castSucc_zero]
          change _ - (W / ε₀) * (Real.log (φ 0 t x + φ L t x) + 1 -
            2 * ∑ c : Fin (n + 1), χHat 0 c * φHat c t x) = _
          rw [hsum_χ, Fin.castSucc_zero]; dsimp only [L]; field_simp [hρ0]; ring
        · simp only [ρHat, gHat, varMergedChemPot_apply, φHat, varMergedPhase_apply, ha, ↓reduceIte]
          change ρ a.castSucc * gPot a.castSucc t x - (W / ε₀) *
            (Real.log (φ a.castSucc t x) + 1 - 2 * ∑ c : Fin (n + 1), χHat a c * φHat c t x) = _
          rw [hsum_χ]
    have hc_g : (∫ x in Ω, ⟪partialGradPsi ΨHat (fun b ↦ φHat b t x)
          (fun b ↦ gradient (φHat b t) x) a, gradient ξ x⟫_ℝ) =
        ∫ x in Ω, ⟪partialGradPsi Ψ (fun β ↦ φ β t x)
          (fun β ↦ gradient (φ β t) x) a.castSucc, gradient ξ x⟫_ℝ :=
      setIntegral_congr_fun hΩ_meas fun x _ ↦ by rw [hgrad_psi_eq x]
    have hφHat_pos : ∀ b, ∀ x ∈ closure Ω, 0 < φHat b t x := fun b x hx ↦ by
      by_cases hb : b = 0
      · subst hb; exact add_pos (hφ_pos 0 x hx) (hφ_pos L x hx)
      · simp [φHat, varMergedPhase_apply, hb, hφ_pos b.castSucc x hx]
    have hc1 := int_bdd hbdd (((continuousOn_const (c := ρHat a)).mul (hgHat_cont a)).mul
      hξ.continuous.continuousOn)
    have hc1' : IntegrableOn (fun x ↦ ρHat a * gHat a t x * ξ x) Ω := hc1
    have hc2 := int_fh_mul_ξ hΩ_meas hbdd W ε₀ (χ := χHat)
      (fun a b ↦ hχ_symm a.castSucc b.castSucc) (fun b ↦ hφHat_c1 b)
      hφHat_pos hξ a (gφ := fun x b ↦ gradient (φHat b t) x) (κ := κHat)
    have hc3 := int_bdd hbdd (((continuousOn_const (c := ρ a.castSucc)).mul
      (hg_c1 a.castSucc).continuous.continuousOn).mul hξ.continuous.continuousOn)
    have hc3' : IntegrableOn (fun x ↦ ρ a.castSucc * gPot a.castSucc t x * ξ x) Ω := hc3
    have hc4 := int_fh_mul_ξ hΩ_meas hbdd W ε₀ hχ_symm (fun α ↦ hφ_c1 α)
      hφ_pos hξ a.castSucc (gφ := fun x β ↦ gradient (φ β t) x) (κ := κ)
    have hdiff_hat : (∫ x in Ω, ρHat a * gHat a t x * ξ x) -
          (∫ x in Ω, partialPhiPsi ΨHat (fun b ↦ φHat b t x)
            (fun b ↦ gradient (φHat b t) x) a * ξ x) =
        (∫ x in Ω, ρ a.castSucc * gPot a.castSucc t x * ξ x) -
          (∫ x in Ω, partialPhiPsi Ψ (fun β ↦ φ β t x)
            (fun β ↦ gradient (φ β t) x) a.castSucc * ξ x) := by
      rw [← integral_sub hc1' hc2, ← integral_sub hc3' hc4]
      exact setIntegral_congr_fun hΩ_meas fun x hx ↦ by
        have h := congr_arg (· * ξ x) (hphi_psi_eq x hx); linarith
    linarith [hc_a, hc_g, hdiff_hat]

/-- **Mixture-Aware Variational Merging Reduction** (BCs (B)--(D)): every smooth strictly positive
solution of the `(n + 2)`-phase `SolvesVariationalNSCH` system with Cahn--Hilliard--Flory--Huggins
free energy and identical constitutive parameters for phases `0` and `Fin.last (n + 1)` satisfies
the reduced `(n + 1)`-phase `SolvesVariationalNSCH` system for
`(varMergedPhase φ, varMergedChemPot ...)`. -/
theorem lem_variational_hier_merge {Ω Γ₁ Γ₂ : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {nVec : Euc d → Euc d} {ρ : Fin (n + 2) → ℝ} (hρ0 : ρ 0 ≠ 0)
    (hρ_eq : ρ 0 = ρ (Fin.last (n + 1))) {ν barLam gGrav W ε₀ : ℝ} {jVec : Euc d}
    {m χ κ : Fin (n + 2) → Fin (n + 2) → ℝ} (hm_symm : ∀ α β, m α β = m β α)
    (hχ_symm : ∀ α β, χ α β = χ β α) (hκ_symm : ∀ α β, κ α β = κ β α)
    (hχ_eq : ∀ β : Fin (n + 2), χ 0 β = χ (Fin.last (n + 1)) β)
    (hκ_eq : ∀ β : Fin (n + 2), κ 0 β = κ (Fin.last (n + 1)) β)
    (hm_eq : ∀ a : Fin (n + 1), a ≠ 0 → m 0 a.castSucc = m (Fin.last (n + 1)) a.castSucc)
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin (n + 2) → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ}
    {t : ℝ} (hφ_d_pt : ∀ α : Fin (n + 2), ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ φ α s x) t)
    (hdtφ_cont : ∀ α : Fin (n + 2), ContinuousOn (fun x ↦ deriv (fun s ↦ φ α s x) t) (closure Ω))
    (hφ_c1 : ∀ α : Fin (n + 2), ContDiff ℝ 1 (φ α t))
    (hφ_pos : ∀ α : Fin (n + 2), ∀ x ∈ closure Ω, 0 < φ α t x)
    (hlam_c1 : ContDiff ℝ 1 (lam t)) (hg_c1 : ∀ α : Fin (n + 2), ContDiff ℝ 1 (gPot α t))
    (hv_cont : ContinuousOn (v t) (closure Ω))
    (hsol : SolvesVariationalNSCH Ω Γ₁ Γ₂ nVec ρ ν barLam gGrav jVec m
      (cahnHilliardHelmholtz (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ) v φ lam gPot t) :
    SolvesVariationalNSCH Ω Γ₁ Γ₂ nVec (fun a : Fin (n + 1) ↦ ρ a.castSucc) ν barLam gGrav jVec
      (fun a b : Fin (n + 1) ↦ m a.castSucc b.castSucc)
      (cahnHilliardHelmholtz
        (fun p ↦ floryHugginsBar W (fun a b ↦ χ a.castSucc b.castSucc) p / ε₀) ε₀
        (fun a b ↦ κ a.castSucc b.castSucc))
      v (varMergedPhase φ) lam (varMergedChemPot ρ W ε₀ φ gPot) t := by
  obtain ⟨hmom, hphase, hdiv, hchem⟩ := solvesVariationalNSCH_iff.mp hsol
  have hchem_diff_pt := merge_chem_diff_eq hΩ hbdd hρ_eq hχ_symm hκ_symm hχ_eq hκ_eq hφ_c1
    hφ_pos hg_c1 hchem
  obtain ⟨h1, h2, h3, h4⟩ := lem_variational_hier_merge_core hΩ hbdd hρ0 hρ_eq hm_symm hχ_symm
    hκ_symm hχ_eq hκ_eq hm_eq hφ_d_pt hdtφ_cont hφ_c1 hφ_pos hlam_c1 hg_c1 hv_cont hchem_diff_pt
    (P_w := MixedVelocityBC Ω Γ₁ Γ₂ nVec) (P_ψ := fun _ ↦ True)
    (P_q := fun q ↦ (∫ x in Ω, q x) = 0) (P_ξ := fun _ ↦ True)
    hmom (fun α ψ hψ _ ↦ hphase α ψ hψ) hdiv (fun α ξ hξ _ ↦ hchem α ξ hξ)
  exact solvesVariationalNSCH_iff.mpr
    ⟨h1, fun a ψ hψ ↦ h2 a ψ hψ trivial, h3, fun a ξ hξ ↦ h4 a ξ hξ trivial⟩

/-- **Periodic Mixture-Aware Variational Merging Reduction** (BC (A) on `(0, L)^d`, `0 < L`):
every smooth strictly positive periodic solution of the `(n + 2)`-phase
`SolvesPeriodicVariationalNSCH` system with Cahn--Hilliard--Flory--Huggins free energy and
identical constitutive parameters for phases `0` and `Fin.last (n + 1)` satisfies the reduced
`(n + 1)`-phase `SolvesPeriodicVariationalNSCH` system for
`(varMergedPhase φ, varMergedChemPot ...)`. -/
theorem lem_periodic_variational_hier_merge {L : ℝ} (hL : 0 < L) {ρ : Fin (n + 2) → ℝ}
    (hρ0 : ρ 0 ≠ 0) (hρ_eq : ρ 0 = ρ (Fin.last (n + 1))) {ν barLam gGrav W ε₀ : ℝ} {jVec : Euc d}
    {m χ κ : Fin (n + 2) → Fin (n + 2) → ℝ} (hm_symm : ∀ α β, m α β = m β α)
    (hχ_symm : ∀ α β, χ α β = χ β α) (hκ_symm : ∀ α β, κ α β = κ β α)
    (hχ_eq : ∀ β : Fin (n + 2), χ 0 β = χ (Fin.last (n + 1)) β)
    (hκ_eq : ∀ β : Fin (n + 2), κ 0 β = κ (Fin.last (n + 1)) β)
    (hm_eq : ∀ a : Fin (n + 1), a ≠ 0 → m 0 a.castSucc = m (Fin.last (n + 1)) a.castSucc)
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin (n + 2) → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ}
    {t : ℝ}
    (hφ_d_pt : ∀ α : Fin (n + 2), ∀ x ∈ periodicBox d L, DifferentiableAt ℝ (fun s ↦ φ α s x) t)
    (hdtφ_cont : ∀ α : Fin (n + 2),
      ContinuousOn (fun x ↦ deriv (fun s ↦ φ α s x) t) (closure (periodicBox d L)))
    (hφ_c1 : ∀ α : Fin (n + 2), ContDiff ℝ 1 (φ α t))
    (hφ_pos : ∀ α : Fin (n + 2), ∀ x ∈ closure (periodicBox d L), 0 < φ α t x)
    (hlam_c1 : ContDiff ℝ 1 (lam t)) (hg_c1 : ∀ α : Fin (n + 2), ContDiff ℝ 1 (gPot α t))
    (hv_cont : ContinuousOn (v t) (closure (periodicBox d L)))
    (hsol : SolvesPeriodicVariationalNSCH d L ρ ν barLam gGrav jVec m
      (cahnHilliardHelmholtz (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ) v φ lam gPot t) :
    SolvesPeriodicVariationalNSCH d L (fun a : Fin (n + 1) ↦ ρ a.castSucc) ν barLam gGrav jVec
      (fun a b : Fin (n + 1) ↦ m a.castSucc b.castSucc)
      (cahnHilliardHelmholtz
        (fun p ↦ floryHugginsBar W (fun a b ↦ χ a.castSucc b.castSucc) p / ε₀) ε₀
        (fun a b ↦ κ a.castSucc b.castSucc))
      v (varMergedPhase φ) lam (varMergedChemPot ρ W ε₀ φ gPot) t := by
  obtain ⟨hmom, hphase, hdiv, hchem⟩ := solvesPeriodicVariationalNSCH_iff.mp hsol
  have hchem_diff_pt := merge_chem_diff_eq_periodic hL hρ_eq hχ_symm hκ_symm hχ_eq hκ_eq hφ_c1
    hφ_pos hg_c1 hchem
  obtain ⟨h1, h2, h3, h4⟩ := lem_variational_hier_merge_core (isOpen_periodicBox d L)
    (isBounded_periodicBox d L) hρ0 hρ_eq hm_symm hχ_symm hκ_symm hχ_eq hκ_eq hm_eq hφ_d_pt
    hdtφ_cont hφ_c1 hφ_pos hlam_c1 hg_c1 hv_cont hchem_diff_pt
    (P_w := BoxPeriodic L) (P_ψ := BoxPeriodic L)
    (P_q := fun q ↦ BoxPeriodic L q ∧ (∫ x in periodicBox d L, q x) = 0)
    (P_ξ := BoxPeriodic L)
    hmom hphase (fun q hq hc ↦ hdiv q hq hc.1 hc.2) hchem
  exact solvesPeriodicVariationalNSCH_iff.mpr
    ⟨h1, h2, fun q hq hp hm ↦ h3 q hq ⟨hp, hm⟩, h4⟩

private theorem lem_variational_hier_face_core {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ : Fin (n + 1) → ℝ} {ν barLam gGrav : ℝ} {jVec : Euc d}
    {m : Fin (n + 1) → Fin (n + 1) → ℝ} {Ψ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → Euc d) → ℝ}
    (hΨ_c1 : ContDiff ℝ 1 (Function.uncurry Ψ)) {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin (n + 1) → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ} (p : Fin (n + 1))
    {I : Set ℝ} (htI : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hp_zero : ∀ s ∈ I, ∀ x ∈ Ω, φ p s x = 0)
    (hφ_d_pt : ∀ α : Fin (n + 1), ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ φ α s x) t)
    (hφ_c1 : ∀ α : Fin (n + 1), ContDiff ℝ 1 (φ α t))
    (hg_c1 : ∀ α : Fin (n + 1), ContDiff ℝ 1 (gPot α t))
    {P_w : (Euc d → Euc d) → Prop} {P_ψ P_q P_ξ : (Euc d → ℝ) → Prop}
    (hmom : ∀ w, ContDiff ℝ 1 w → P_w w →
      VarMomentumEq Ω ρ ν barLam gGrav jVec v φ lam gPot t w)
    (hphase : ∀ α ψ, ContDiff ℝ 1 ψ → P_ψ ψ → VarPhaseEq Ω ρ m v φ gPot t α ψ)
    (hdiv : ∀ q, ContDiff ℝ 1 q → P_q q → VarDivEq Ω ρ m v φ gPot t q)
    (hchem : ∀ α ξ, ContDiff ℝ 1 ξ → P_ξ ξ → VarChemEq Ω ρ Ψ φ lam gPot t α ξ) :
    (∀ w, ContDiff ℝ 1 w → P_w w → VarMomentumEq Ω (fun i : Fin n ↦ ρ (p.succAbove i))
        ν barLam gGrav jVec v (fun i ↦ φ (p.succAbove i)) lam
        (fun i ↦ gPot (p.succAbove i)) t w) ∧
      (∀ i ψ, ContDiff ℝ 1 ψ → P_ψ ψ → VarPhaseEq Ω (fun i : Fin n ↦ ρ (p.succAbove i))
        (fun i j : Fin n ↦ m (p.succAbove i) (p.succAbove j)) v
        (fun i ↦ φ (p.succAbove i)) (fun i ↦ gPot (p.succAbove i)) t i ψ) ∧
      (∀ q, ContDiff ℝ 1 q → P_q q → VarDivEq Ω (fun i : Fin n ↦ ρ (p.succAbove i))
        (fun i j : Fin n ↦ m (p.succAbove i) (p.succAbove j)) v
        (fun i ↦ φ (p.succAbove i)) (fun i ↦ gPot (p.succAbove i)) t q) ∧
      (∀ i ξ, ContDiff ℝ 1 ξ → P_ξ ξ → VarChemEq Ω (fun i : Fin n ↦ ρ (p.succAbove i))
        (fun φ' gφ' ↦ Ψ (p.insertNth 0 φ') (p.insertNth 0 gφ'))
        (fun i ↦ φ (p.succAbove i)) lam (fun i ↦ gPot (p.succAbove i)) t i ξ) := by
  let ρFace : Fin n → ℝ := fun i ↦ ρ (p.succAbove i)
  let mFace : Fin n → Fin n → ℝ := fun i j ↦ m (p.succAbove i) (p.succAbove j)
  let φFace : Fin n → ℝ → Euc d → ℝ := fun i ↦ φ (p.succAbove i)
  let gFace : Fin n → ℝ → Euc d → ℝ := fun i ↦ gPot (p.succAbove i)
  let ΨFace : (Fin n → ℝ) → (Fin n → Euc d) → ℝ :=
    fun φ' gφ' ↦ Ψ (p.insertNth 0 φ') (p.insertNth 0 gφ')
  have hΩ_meas := hΩ.measurableSet
  have hg_gc : ∀ α, Continuous (gradient (gPot α t)) :=
    fun α ↦ (hg_c1 α).continuous_gradient (by simp)
  have hgrad_p : ∀ x ∈ Ω, gradient (φ p t) x = 0 := fun x hx ↦ by
    have hev : φ p t =ᶠ[𝓝 x] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦ hp_zero t htI y hy⟩
    rw [hev.gradient.eq_of_nhds]; simp
  have hφ_ins : ∀ x ∈ Ω, p.insertNth (0 : ℝ) (fun i ↦ φFace i t x) = fun α ↦ φ α t x :=
    fun x hx ↦ by
      ext α; by_cases hα : α = p
      · subst hα; rw [Fin.insertNth_apply_same, hp_zero t htI x hx]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hα; exact Fin.insertNth_apply_succAbove ..
  have hgφ_ins : ∀ x ∈ Ω,
      p.insertNth (0 : Euc d) (fun i ↦ gradient (φFace i t) x) = fun α ↦ gradient (φ α t) x :=
    fun x hx ↦ by
      ext α k; by_cases hα : α = p
      · subst hα; rw [Fin.insertNth_apply_same, hgrad_p x hx]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hα
        exact congr_arg (fun w : Euc d ↦ w k) (Fin.insertNth_apply_succAbove (α := fun _ ↦ Euc d)
          p 0 (fun j ↦ gradient (φ (p.succAbove j) t) x) i)
  have hρ_sum_eq : ∀ x ∈ Ω, totalDensity ρFace (fun i ↦ φFace i t x) =
      totalDensity ρ (fun α ↦ φ α t x) := fun x hx ↦ by
    simp only [totalDensity_apply, Fin.sum_univ_succAbove _ p, hp_zero t htI x hx, mul_zero,
      zero_add]
    rfl
  have hdt_p : ∀ x ∈ Ω, deriv (fun s ↦ φ p s x) t = 0 := fun x hx ↦ by
    have hf0 : HasFDerivWithinAt (fun s ↦ φ p s x) (0 : ℝ →L[ℝ] ℝ) I t :=
      (hasFDerivWithinAt_const (0 : ℝ) t I).congr (fun s hs ↦ hp_zero s hs x hx)
        (hp_zero t htI x hx)
    have hfd : HasFDerivWithinAt (fun s ↦ φ p s x) (fderiv ℝ (fun s ↦ φ p s x) t) I t :=
      (hφ_d_pt p x hx).hasFDerivAt.hasFDerivWithinAt
    simpa [fderiv_eq_smul_deriv] using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hI.eq hfd hf0)
  have hdtρ_eq : ∀ x ∈ Ω, deriv (fun s ↦ totalDensity ρFace (fun i ↦ φFace i s x)) t =
      deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t := fun x hx ↦ by
    have hdF : HasDerivAt (fun s ↦ totalDensity ρFace (fun i ↦ φFace i s x))
        (∑ i : Fin n, ρFace i * deriv (fun s ↦ φFace i s x) t) t := by
      rw [funext fun s ↦ totalDensity_apply ρFace (fun i ↦ φFace i s x)]
      exact HasDerivAt.fun_sum fun i _ ↦ (hφ_d_pt (p.succAbove i) x hx).hasDerivAt.const_mul _
    have hdO : HasDerivAt (fun s ↦ totalDensity ρ (fun α ↦ φ α s x))
        (∑ α : Fin (n + 1), ρ α * deriv (fun s ↦ φ α s x) t) t := by
      rw [funext fun s ↦ totalDensity_apply ρ (fun α ↦ φ α s x)]
      exact HasDerivAt.fun_sum fun α _ ↦ (hφ_d_pt α x hx).hasDerivAt.const_mul _
    rw [hdF.deriv, hdO.deriv, Fin.sum_univ_succAbove _ p, hdt_p x hx, mul_zero, zero_add]
  have hM_face_sum : ∀ x ∈ Ω, ∀ (u : Euc d) (i : Fin n),
      (∑ j : Fin n, mobilityMatrix mFace (fun k ↦ φFace k t x) i j *
          ⟪gradient (gFace j t) x, u⟫_ℝ) =
        ∑ β : Fin (n + 1), mobilityMatrix m (fun γ ↦ φ γ t x) (p.succAbove i) β *
          ⟪gradient (gPot β t) x, u⟫_ℝ := fun x hx u i ↦ by
    rw [Fin.sum_univ_succAbove _ p, mobilityMatrix_face_zero m _ (hp_zero t htI x hx) (Or.inr rfl),
      zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mobilityMatrix_face_succAbove m _ (hp_zero t htI x hx) i j]
  have hM_c : ∀ α β, ContinuousOn (fun x ↦ mobilityMatrix m (fun γ ↦ φ γ t x) α β) (closure Ω) :=
    fun α β ↦ (cont_mobilityMatrix m (fun γ ↦ (hφ_c1 γ).continuous) α β).continuousOn
  have hMF_c : ∀ i j, ContinuousOn
      (fun x ↦ mobilityMatrix mFace (fun k ↦ φFace k t x) i j) (closure Ω) := fun i j ↦
    (cont_mobilityMatrix mFace (fun k ↦ (hφ_c1 (p.succAbove k)).continuous) i j).continuousOn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw hw_p; rw [varMomentumEq_iff]
    have h1 : (∫ x in Ω, ⟪(1 / 2 : ℝ) •
          deriv (fun s ↦ totalDensity ρFace (fun i ↦ φFace i s x)) t • v t x +
          totalDensity ρFace (fun i ↦ φFace i t x) • deriv (fun s ↦ v s x) t, w x⟫_ℝ) =
        ∫ x in Ω, ⟪(1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x +
          totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t, w x⟫_ℝ :=
      setIntegral_congr_fun hΩ_meas fun x hx ↦ by rw [hdtρ_eq x hx, hρ_sum_eq x hx]
    have hc : cSkw volume Ω (fun x ↦ totalDensity ρFace (fun i ↦ φFace i t x) • v t x) (v t) w =
        cSkw volume Ω (fun x ↦ totalDensity ρ (fun α ↦ φ α t x) • v t x) (v t) w := by
      simp only [cSkw_apply, TauCeti.PDE.convectiveTrilinear_apply]
      congr 2 <;> refine setIntegral_congr_fun hΩ_meas fun x hx ↦ by
        simp only [TauCeti.PDE.directionalConvection_apply, hρ_sum_eq x hx]
    have hg : (∫ x in Ω, totalDensity ρFace (fun i ↦ φFace i t x) * gGrav * ⟪jVec, w x⟫_ℝ) =
        ∫ x in Ω, totalDensity ρ (fun α ↦ φ α t x) * gGrav * ⟪jVec, w x⟫_ℝ :=
      setIntegral_congr_fun hΩ_meas fun x hx ↦ by rw [hρ_sum_eq x hx]
    have hcs : (∑ i : Fin n, ∫ x in Ω,
          φFace i t x * ⟪gradient (fun y ↦ ρFace i * gFace i t y - lam t y) x, w x⟫_ℝ) =
        ∑ α : Fin (n + 1), ∫ x in Ω,
          φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, w x⟫_ℝ := by
      rw [Fin.sum_univ_succAbove _ p, show (∫ x in Ω, φ p t x *
        ⟪gradient (fun y ↦ ρ p * gPot p t y - lam t y) x, w x⟫_ℝ) = 0 from
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hp_zero t htI x hx, zero_mul],
        zero_add]
    rw [h1, hc, hg, hcs]; exact varMomentumEq_iff.mp (hmom w hw hw_p)
  · intro i ψ hψ hψ_p; rw [varPhaseEq_iff]
    have hψ_g := hψ.continuous_gradient (by simp)
    rw [sum_setInt_congr hΩ_meas hbdd Finset.univ Finset.univ
      (f := fun j x ↦ mobilityMatrix mFace (fun k ↦ φFace k t x) i j *
        ⟪gradient (gFace j t) x, gradient ψ x⟫_ℝ)
      (g := fun β x ↦ mobilityMatrix m (fun γ ↦ φ γ t x) (p.succAbove i) β *
        ⟪gradient (gPot β t) x, gradient ψ x⟫_ℝ)
      (fun j _ ↦ (hMF_c i j).mul ((hg_gc (p.succAbove j)).continuousOn.inner hψ_g.continuousOn))
      (fun β _ ↦ (hM_c (p.succAbove i) β).mul ((hg_gc β).continuousOn.inner hψ_g.continuousOn))
      fun x hx ↦ hM_face_sum x hx (gradient ψ x) i]
    exact varPhaseEq_iff.mp (hphase (p.succAbove i) ψ hψ hψ_p)
  · intro q hq hq_p; rw [varDivEq_iff]
    have hq_g := hq.continuous_gradient (by simp)
    have hflux_eq : (∑ i : Fin n, ∑ j : Fin n, (ρFace i)⁻¹ * ∫ x in Ω,
          mobilityMatrix mFace (fun k ↦ φFace k t x) i j *
            ⟪gradient (gFace j t) x, gradient q x⟫_ℝ) =
        ∑ α : Fin (n + 1), ∑ β : Fin (n + 1), (ρ α)⁻¹ * ∫ x in Ω,
          mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, gradient q x⟫_ℝ := by
      rw [Fin.sum_univ_succAbove _ p]
      have hp0 : (∑ β : Fin (n + 1), (ρ p)⁻¹ * ∫ x in Ω,
            mobilityMatrix m (fun γ ↦ φ γ t x) p β * ⟪gradient (gPot β t) x, gradient q x⟫_ℝ) = 0 :=
        Finset.sum_eq_zero fun β _ ↦ by
          rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
            rw [mobilityMatrix_face_zero m _ (hp_zero t htI x hx) (Or.inl rfl), zero_mul],
            mul_zero]
      rw [hp0, zero_add]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 1
      exact sum_setInt_congr hΩ_meas hbdd Finset.univ Finset.univ
        (f := fun j x ↦ mobilityMatrix mFace (fun k ↦ φFace k t x) i j *
          ⟪gradient (gFace j t) x, gradient q x⟫_ℝ)
        (g := fun β x ↦ mobilityMatrix m (fun γ ↦ φ γ t x) (p.succAbove i) β *
          ⟪gradient (gPot β t) x, gradient q x⟫_ℝ)
        (fun j _ ↦ (hMF_c i j).mul ((hg_gc (p.succAbove j)).continuousOn.inner hq_g.continuousOn))
        (fun β _ ↦ (hM_c (p.succAbove i) β).mul ((hg_gc β).continuousOn.inner hq_g.continuousOn))
        fun x hx ↦ hM_face_sum x hx (gradient q x) i
    rw [hflux_eq]; exact varDivEq_iff.mp (hdiv q hq hq_p)
  · intro i ξ hξ hξ_p; rw [varChemEq_iff]
    have hphi_eq : ∀ x ∈ Ω,
        partialPhiPsi ΨFace (fun j ↦ φFace j t x) (fun j ↦ gradient (φFace j t) x) i =
          partialPhiPsi Ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x) (p.succAbove i) := by
      intro x hx; rw [partialPhiPsi_apply, partialPhiPsi_apply]
      let insL : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := ContinuousLinearMap.pi fun α ↦
        if h : ∃ j : Fin n, p.succAbove j = α then
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) h.choose else 0
      have hinsL_eq : ∀ q' : Fin n → ℝ, insL q' = p.insertNth (α := fun _ ↦ ℝ) 0 q' := fun q' ↦ by
        ext α; dsimp only [insL]; simp only [ContinuousLinearMap.pi_apply]; split_ifs with h
        · obtain ⟨j, hj⟩ := h
          have hc : (⟨j, hj⟩ : ∃ j : Fin n, p.succAbove j = α).choose = j :=
            Fin.succAbove_right_injective
              ((⟨j, hj⟩ : ∃ j : Fin n, p.succAbove j = α).choose_spec.trans hj.symm)
          rw [ContinuousLinearMap.proj_apply, hc, ← hj, Fin.insertNth_apply_succAbove]
        · have hαp : α = p := by
            by_contra hne; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; exact h ⟨j, rfl⟩
          rw [hαp, Fin.insertNth_apply_same]; rfl
      have hins_fd : HasFDerivAt (fun q' : Fin n → ℝ ↦ (p.insertNth (α := fun _ ↦ ℝ) 0 q',
            p.insertNth (α := fun _ ↦ Euc d) 0 (fun j ↦ gradient (φFace j t) x)))
          (insL.prod (0 : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → Euc d))) (fun j ↦ φFace j t x) := by
        rw [show (fun q' : Fin n → ℝ ↦ (p.insertNth (α := fun _ ↦ ℝ) 0 q',
            p.insertNth (α := fun _ ↦ Euc d) 0 (fun j ↦ gradient (φFace j t) x))) =
            fun q' ↦ (insL q', p.insertNth (α := fun _ ↦ Euc d) 0 (fun j ↦ gradient (φFace j t) x))
            from funext fun q' ↦ by rw [hinsL_eq q']]
        exact insL.hasFDerivAt.prodMk (hasFDerivAt_const _ _)
      have hΨ_d := hΨ_c1.differentiable (by simp) (fun α ↦ φ α t x, fun α ↦ gradient (φ α t) x)
      have hΨ_at : HasFDerivAt (Function.uncurry Ψ) (fderiv ℝ (Function.uncurry Ψ)
          (fun α ↦ φ α t x, fun α ↦ gradient (φ α t) x))
          (p.insertNth (α := fun _ ↦ ℝ) 0 (fun j ↦ φFace j t x),
            p.insertNth (α := fun _ ↦ Euc d) 0 (fun j ↦ gradient (φFace j t) x)) := by
        rw [hφ_ins x hx, hgφ_ins x hx]; exact hΨ_d.hasFDerivAt
      have h0 := DFunLike.congr_fun
        (hΨ_at.comp (fun j ↦ φFace j t x) hins_fd).fderiv (Pi.single i 1)
      have h1 := DFunLike.congr_fun (hΨ_d.hasFDerivAt.comp (fun α ↦ φ α t x)
        ((ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).hasFDerivAt.prodMk
          (hasFDerivAt_const (fun α ↦ gradient (φ α t) x) _))).fderiv
        (p.insertNth (α := fun _ ↦ ℝ) 0 (Pi.single i 1))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply, Function.comp_def, Function.uncurry] at h0 h1
      dsimp only [ΨFace]; rw [h0, hinsL_eq, ← h1]
      congr 1; ext α; by_cases hα : α = p
      · rw [hα, Fin.insertNth_apply_same, Pi.single_eq_of_ne (Fin.succAbove_ne p i).symm]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hα
        simp [Fin.insertNth_apply_succAbove, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
    have hgrad_eq : ∀ x ∈ Ω,
        partialGradPsi ΨFace (fun j ↦ φFace j t x) (fun j ↦ gradient (φFace j t) x) i =
          partialGradPsi Ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x) (p.succAbove i) :=
      fun x hx ↦ by
        rw [partialGradPsi_apply, partialGradPsi_apply]; congr 1; ext w
        change Ψ (p.insertNth 0 (fun j ↦ φFace j t x))
            (p.insertNth (0 : Euc d) (Function.update (fun j ↦ gradient (φFace j t) x) i w)) =
          Ψ (fun α ↦ φ α t x) (Function.update (fun α ↦ gradient (φ α t) x) (p.succAbove i) w)
        rw [hφ_ins x hx, Fin.insertNth_update, hgφ_ins x hx]
    have hg_int : (∫ x in Ω, ⟪partialGradPsi ΨFace (fun j ↦ φFace j t x)
          (fun j ↦ gradient (φFace j t) x) i, gradient ξ x⟫_ℝ) =
        ∫ x in Ω, ⟪partialGradPsi Ψ (fun α ↦ φ α t x)
          (fun α ↦ gradient (φ α t) x) (p.succAbove i), gradient ξ x⟫_ℝ :=
      setIntegral_congr_fun hΩ_meas fun x hx ↦ by rw [hgrad_eq x hx]
    have hp_int : (∫ x in Ω, partialPhiPsi ΨFace (fun j ↦ φFace j t x)
          (fun j ↦ gradient (φFace j t) x) i * ξ x) =
        ∫ x in Ω, partialPhiPsi Ψ (fun α ↦ φ α t x)
          (fun α ↦ gradient (φ α t) x) (p.succAbove i) * ξ x :=
      setIntegral_congr_fun hΩ_meas fun x hx ↦ by rw [hphi_eq x hx]
    rw [hg_int, hp_int]; exact varChemEq_iff.mp (hchem (p.succAbove i) ξ hξ hξ_p)

/-- **Mixture-Aware Simplex-Face Reduction** (BCs (B)--(D)): when phase `p` vanishes identically
on `I × Ω` with `t ∈ I` and `UniqueDiffWithinAt ℝ I t` (for instance `I = Icc 0 T` with `0 < T`,
or `I` open), deleting phase `p` yields a valid `n`-phase `SolvesVariationalNSCH` solution on the
Gibbs-simplex face `φ_p = 0`. -/
theorem lem_variational_hier_face {Ω Γ₁ Γ₂ : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {nVec : Euc d → Euc d} {ρ : Fin (n + 1) → ℝ}
    {ν barLam gGrav : ℝ} {jVec : Euc d} {m : Fin (n + 1) → Fin (n + 1) → ℝ}
    {Ψ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → Euc d) → ℝ}
    (hΨ_c1 : ContDiff ℝ 1 (Function.uncurry Ψ)) {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin (n + 1) → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ} (p : Fin (n + 1))
    {I : Set ℝ} (htI : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hp_zero : ∀ s ∈ I, ∀ x ∈ Ω, φ p s x = 0)
    (hφ_d_pt : ∀ α : Fin (n + 1), ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ φ α s x) t)
    (hφ_c1 : ∀ α : Fin (n + 1), ContDiff ℝ 1 (φ α t))
    (hg_c1 : ∀ α : Fin (n + 1), ContDiff ℝ 1 (gPot α t))
    (hsol : SolvesVariationalNSCH Ω Γ₁ Γ₂ nVec ρ ν barLam gGrav jVec m Ψ v φ lam gPot t) :
    SolvesVariationalNSCH Ω Γ₁ Γ₂ nVec (fun i : Fin n ↦ ρ (p.succAbove i)) ν barLam gGrav jVec
      (fun i j : Fin n ↦ m (p.succAbove i) (p.succAbove j))
      (fun φ' gφ' ↦ Ψ (p.insertNth 0 φ') (p.insertNth 0 gφ'))
      v (fun i ↦ φ (p.succAbove i)) lam (fun i ↦ gPot (p.succAbove i)) t := by
  obtain ⟨hmom, hphase, hdiv, hchem⟩ := solvesVariationalNSCH_iff.mp hsol
  obtain ⟨h1, h2, h3, h4⟩ := lem_variational_hier_face_core hΩ hbdd hΨ_c1 p htI hI hp_zero hφ_d_pt
    hφ_c1 hg_c1 (P_w := MixedVelocityBC Ω Γ₁ Γ₂ nVec) (P_ψ := fun _ ↦ True)
    (P_q := fun q ↦ (∫ x in Ω, q x) = 0) (P_ξ := fun _ ↦ True)
    hmom (fun α ψ hψ _ ↦ hphase α ψ hψ) hdiv (fun α ξ hξ _ ↦ hchem α ξ hξ)
  exact solvesVariationalNSCH_iff.mpr
    ⟨h1, fun i ψ hψ ↦ h2 i ψ hψ trivial, h3, fun i ξ hξ ↦ h4 i ξ hξ trivial⟩

/-- **Periodic Mixture-Aware Simplex-Face Reduction** (BC (A) on `(0, L)^d`): when phase `p`
vanishes identically on `I × (0, L)^d` with `t ∈ I` and `UniqueDiffWithinAt ℝ I t`, deleting phase
`p` yields a valid `n`-phase `SolvesPeriodicVariationalNSCH` solution on the Gibbs-simplex face
`φ_p = 0`. -/
theorem lem_periodic_variational_hier_face {L : ℝ} {ρ : Fin (n + 1) → ℝ}
    {ν barLam gGrav : ℝ} {jVec : Euc d} {m : Fin (n + 1) → Fin (n + 1) → ℝ}
    {Ψ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → Euc d) → ℝ}
    (hΨ_c1 : ContDiff ℝ 1 (Function.uncurry Ψ)) {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin (n + 1) → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ} (p : Fin (n + 1))
    {I : Set ℝ} (htI : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hp_zero : ∀ s ∈ I, ∀ x ∈ periodicBox d L, φ p s x = 0)
    (hφ_d_pt : ∀ α : Fin (n + 1), ∀ x ∈ periodicBox d L, DifferentiableAt ℝ (fun s ↦ φ α s x) t)
    (hφ_c1 : ∀ α : Fin (n + 1), ContDiff ℝ 1 (φ α t))
    (hg_c1 : ∀ α : Fin (n + 1), ContDiff ℝ 1 (gPot α t))
    (hsol : SolvesPeriodicVariationalNSCH d L ρ ν barLam gGrav jVec m Ψ v φ lam gPot t) :
    SolvesPeriodicVariationalNSCH d L (fun i : Fin n ↦ ρ (p.succAbove i)) ν barLam gGrav jVec
      (fun i j : Fin n ↦ m (p.succAbove i) (p.succAbove j))
      (fun φ' gφ' ↦ Ψ (p.insertNth 0 φ') (p.insertNth 0 gφ'))
      v (fun i ↦ φ (p.succAbove i)) lam (fun i ↦ gPot (p.succAbove i)) t := by
  obtain ⟨hmom, hphase, hdiv, hchem⟩ := solvesPeriodicVariationalNSCH_iff.mp hsol
  obtain ⟨h1, h2, h3, h4⟩ := lem_variational_hier_face_core (isOpen_periodicBox d L)
    (isBounded_periodicBox d L) hΨ_c1 p htI hI hp_zero hφ_d_pt hφ_c1 hg_c1
    (P_w := BoxPeriodic L) (P_ψ := BoxPeriodic L)
    (P_q := fun q ↦ BoxPeriodic L q ∧ (∫ x in periodicBox d L, q x) = 0)
    (P_ξ := BoxPeriodic L)
    hmom hphase (fun q hq hc ↦ hdiv q hq hc.1 hc.2) hchem
  exact solvesPeriodicVariationalNSCH_iff.mpr
    ⟨h1, h2, fun q hq hp hm ↦ h3 q hq ⟨hp, hm⟩, h4⟩

private theorem hier_absence_core {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {φ : ℝ → Euc d → ℝ} {T : ℝ} (hT : 0 ≤ T) (hφ_t : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_nonneg : ∀ s ∈ Icc 0 T, ∀ x ∈ Ω, 0 ≤ φ s x)
    (hcons : ∀ s ∈ Icc 0 T, deriv (fun r ↦ ∫ x in Ω, φ r x) s = 0)
    (hinit : ∀ x ∈ Ω, φ 0 x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, φ t x = 0 := by
  let Vol : ℝ → ℝ := fun s ↦ ∫ x in Ω, φ s x
  have hVol_diff : ∀ s, DifferentiableAt ℝ Vol s := fun s ↦ (hasDerivAt_int_bdd hΩ.measurableSet
    hbdd s hφ_t.continuous (show Continuous (Function.uncurry fun s x ↦
      fderiv ℝ (Function.uncurry φ) (s, x) (1, 0)) by
      rw [show (Function.uncurry fun s x ↦ fderiv ℝ (Function.uncurry φ) (s, x) (1, 0)) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) from rfl]
      exact (hφ_t.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := ((1 : ℝ), (0 : Euc d)))))
    (fun r x ↦ hasDerivAt_time_c1 hφ_t r x)).differentiableAt
  intro t ht; by_cases h0T : 0 = T
  · have ht0 : t = 0 := le_antisymm (by linarith [ht.2]) ht.1; subst ht0; exact hinit
  · have hVol_w : ∀ s ∈ Icc 0 T, fderivWithin ℝ Vol (Icc 0 T) s = 0 := fun s hs ↦ by
      rw [fderivWithin_eq_fderiv (uniqueDiffWithinAt_convex (convex_Icc 0 T)
        (by rw [interior_Icc]
            exact ⟨T / 2, by constructor <;> linarith [lt_of_le_of_ne hT h0T]⟩)
        (subset_closure hs)) (hVol_diff s)]
      ext1; rw [fderiv_eq_smul_deriv, hcons s hs, smul_zero]; rfl
    have hVt0 : (∫ x in Ω, φ t x) = 0 := (Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 T)
      (fun s _ ↦ (hVol_diff s).differentiableWithinAt) hVol_w ht ⟨le_rfl, hT⟩).trans
      (setIntegral_eq_zero_of_forall_eq_zero hinit)
    have hnn : 0 ≤ᵐ[volume.restrict Ω] φ t := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx; exact hφ_nonneg t ht x hx
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq ((MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      hnn (int_bdd hbdd (cd_slice hφ_t t).continuous.continuousOn)).mp hVt0) hΩ
      (cd_slice hφ_t t).continuous.continuousOn continuousOn_const

/-- **Mixture-Aware Absence Invariance** (BCs (B)--(D)): for any smooth solution of `VarPhaseEq` on
an open bounded set `Ω` over `[0, T]` (`0 ≤ T`) with nonnegative volume fractions `φ_α(s, x) ≥ 0`,
if phase `α` vanishes identically on `Ω` at `t = 0`, then `φ_α(t, x) = 0` for all `t ∈ [0, T]` and
`x ∈ Ω`. -/
theorem lem_variational_hier_absence {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ : Fin N → ℝ} {m : Fin N → Fin N → ℝ}
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} (α : Fin N) {T : ℝ} (hT : 0 ≤ T)
    (hφ_t : ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hφ_nonneg : ∀ s ∈ Icc 0 T, ∀ x ∈ Ω, 0 ≤ φ α s x)
    (hphase : ∀ s ∈ Icc 0 T, ∀ ψ, ContDiff ℝ 1 ψ → VarPhaseEq Ω ρ m v φ gPot s α ψ)
    (hinit : ∀ x ∈ Ω, φ α 0 x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, φ α t x = 0 :=
  hier_absence_core hΩ hbdd hT hφ_t hφ_nonneg
    (fun s hs ↦ lem_variational_phase_volume_conservation hΩ.measurableSet hbdd α hφ_t
      (hphase s hs))
    hinit

/-- **Periodic Mixture-Aware Absence Invariance** (BC (A) on `(0, L)^d`): for any smooth solution
of periodic `VarPhaseEq` on `(0, L)^d` over `[0, T]` (`0 ≤ T`) with nonnegative volume fractions
`φ_α(s, x) ≥ 0`, if `φ_α(0, ·) = 0` on `(0, L)^d`, then `φ_α(t, x) = 0` for all `t ∈ [0, T]` and
`x ∈ (0, L)^d`. -/
theorem lem_periodic_variational_hier_absence {L : ℝ} {ρ : Fin N → ℝ} {m : Fin N → Fin N → ℝ}
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} (α : Fin N) {T : ℝ} (hT : 0 ≤ T)
    (hφ_t : ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hφ_nonneg : ∀ s ∈ Icc 0 T, ∀ x ∈ periodicBox d L, 0 ≤ φ α s x)
    (hphase : ∀ s ∈ Icc 0 T, ∀ ψ, ContDiff ℝ 1 ψ → BoxPeriodic L ψ →
      VarPhaseEq (periodicBox d L) ρ m v φ gPot s α ψ)
    (hinit : ∀ x ∈ periodicBox d L, φ α 0 x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ periodicBox d L, φ α t x = 0 :=
  hier_absence_core (isOpen_periodicBox d L) (isBounded_periodicBox d L) hT hφ_t hφ_nonneg
    (fun s hs ↦ lem_periodic_variational_phase_volume_conservation α hφ_t (hphase s hs))
    hinit

end HierarchyReductions

end Papers.arxiv_2606_12256
