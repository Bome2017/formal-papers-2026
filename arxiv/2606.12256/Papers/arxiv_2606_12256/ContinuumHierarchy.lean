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
public import Papers.arxiv_2606_12256.ContinuumModel
public import Papers.arxiv_2606_12256.ContinuumEnergy
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.PDE.IncompressibleFluid

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Continuum Mixture-Aware Hierarchy Reductions

Mixture-aware phase merging (`thm:hier_merge`), Gibbs-simplex face restriction (`thm:hier_face`),
and absence invariance (`cor:hier_absence`) for strong solutions of the N-phase NSCH system
(Section 2.6 of `arXiv:2606.12256`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_2606_12256

open TauCeti.PDE (directionalConvection divVec)

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)

section ContinuumHierHelpers
variable {N d : ℕ}

private theorem cd_space {u : ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) : ContDiffAt ℝ 2 (u t) x :=
  hu.comp x (contDiffAt_const.prodMk contDiffAt_id)

private theorem diff_time {u : ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) : DifferentiableAt ℝ (fun s ↦ u s x) t :=
  (TauCeti.hasDerivAt_parameterCurve_uncurry (hu.differentiableAt (by simp))).differentiableAt

private theorem diff_totalDensity (ρ : Fin N → ℝ) {φ : Fin N → Euc d → ℝ} {x : Euc d}
    (hφ : ∀ α, DifferentiableAt ℝ (φ α) x) :
    DifferentiableAt ℝ (fun y ↦ totalDensity ρ (fun α ↦ φ α y)) x := by
  simp_rw [totalDensity_apply]; exact DifferentiableAt.fun_sum fun α _ ↦ (hφ α).const_mul (ρ α)

private theorem diff_grad {u : Euc d → ℝ} {x : Euc d} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (gradient u) x :=
  (hu.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private theorem diff_phaseDiffusiveFlux (m : Fin N → Fin N → ℝ) {φ g : Fin N → Euc d → ℝ}
    {x : Euc d} (hφ : ∀ γ, DifferentiableAt ℝ (φ γ) x) (hg : ∀ β, ContDiffAt ℝ 2 (g β) x)
    (α : Fin N) : DifferentiableAt ℝ (phaseDiffusiveFlux m φ g α) x := by
  have hmob : ∀ β, DifferentiableAt ℝ (fun y ↦ mobilityMatrix m (fun γ ↦ φ γ y) α β) x :=
    fun β ↦ by
      by_cases hαβ : α = β
      · subst hαβ; simp_rw [mobilityMatrix_self]
        exact (hφ α).mul (DifferentiableAt.fun_sum (u := Finset.univ.erase α)
          fun γ _ ↦ (hφ γ).const_mul (m α γ))
      · simp_rw [mobilityMatrix_ne m _ hαβ]; exact ((hφ α).const_mul (-m α β)).mul (hφ β)
  rw [funext (phaseDiffusiveFlux_apply m φ g α)]
  exact (DifferentiableAt.fun_sum (u := Finset.univ) fun β _ ↦ (hmob β).smul (diff_grad (hg β))).neg

private theorem inner_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (u : E) :
    ⟪gradient f x, u⟫_ℝ = fderiv ℝ f x u := by
  rw [← InnerProductSpace.toDual_apply_apply,
    ← (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv]

private theorem grad_linear_comb {c : ℝ} {f g : Euc d → ℝ} {x : Euc d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ c * f y - g y) x = c • gradient f x - gradient g x := by
  have h1 : (fun y ↦ c * f y) = c • f := rfl
  rw [show (fun y ↦ c * f y - g y) = (fun y ↦ c * f y) - g from rfl,
    TauCeti.gradient_sub (hf.const_mul c) hg, h1, TauCeti.gradient_const_smul, starRingEnd_apply,
    star_trivial]

private theorem grad_log_eq {f : Euc d → ℝ} {x : Euc d} (hf : DifferentiableAt ℝ f x)
    (hf0 : f x ≠ 0) : gradient (fun y ↦ Real.log (f y)) x = (f x)⁻¹ • gradient f x :=
  (hasGradientAt_iff_hasFDerivAt.mpr ((hf.hasFDerivAt.log hf0).congr_fderiv (by
    ext w; rw [smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, inner_grad hf]))).gradient

private theorem contDiffAt_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω} {ι : Type*} (s : Finset ι) {x : E}
    {f : ι → E → F} (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) x) :
    ContDiffAt ℝ n (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const (c := (0 : F))
  | insert a s ha ih =>
    have heq : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem sum_fin_succ_succ {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (n + 2) → M) :
    ∑ γ : Fin (n + 2), f γ = f 0 + (∑ k : Fin n, f k.succ.castSucc) + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero, add_assoc]

private theorem hd_setIntegral_of_cd {Ω : Set (Euc d)} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {F : ℝ → Euc d → ℝ} {t : ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F)) :
    HasDerivAt (fun s ↦ ∫ x in Ω, F s x) (∫ x in Ω, deriv (fun s ↦ F s x) t) t := by
  have hvol_lt : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
  let F' : ℝ → Euc d → ℝ := fun s x ↦ fderiv ℝ (Function.uncurry F) (s, x) (1, 0)
  have hF'_c : Continuous (Function.uncurry F') :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Euc d))).continuous).comp
      (hF.continuous_fderiv (by simp))
  have hF_d : ∀ s x, HasDerivAt (fun r ↦ F r x) (F' s x) s := fun s x ↦
    TauCeti.hasDerivAt_parameterCurve_uncurry (hF.differentiable (by simp) (s, x))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hΩ.isCompact_closure : IsCompact
    (Icc (t - 1) (t + 1) ×ˢ closure Ω)).exists_bound_of_continuousOn hF'_c.continuousOn
  have hInt : IntegrableOn (F t) Ω volume :=
    (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      |>.integrableOn_of_subset_isCompact hΩ.isCompact_closure hΩ.isOpen.measurableSet
      subset_closure hvol_lt.ne
  have h_bd : ∀ᵐ x ∂(volume.restrict Ω), ∀ s ∈ Ioo (t - 1) (t + 1), ‖F' s x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx s hs
    exact hC (s, x) ⟨Ioo_subset_Icc_self hs, subset_closure hx⟩
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol_lt]⟩
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := t)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s ↦
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) hInt
    (hF'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    h_bd (integrable_const C) (Eventually.of_forall fun x s _ ↦ hF_d s x)).2
  convert hres using 1
  exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ (hF_d t x).deriv

private theorem cd_slice_cont {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Euc d → F} (hf : ContDiff ℝ 1 (Function.uncurry f)) (s : ℝ) : Continuous (f s) :=
  (hf.comp ((contDiff_const (c := s)).prodMk contDiff_id)).continuous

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
        smul_eq_mul]
      simp_rw [Finset.sum_add_distrib]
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

private theorem partialPsiPhi_fh_ch (W ε₀ : ℝ) {χ : Fin N → Fin N → ℝ}
    (hχ : ∀ α γ, χ α γ = χ γ α) (κ : Fin N → Fin N → ℝ) {φ : Fin N → ℝ} (hφ : ∀ α, 0 < φ α)
    (gφ : Fin N → Euc d) (α : Fin N) :
    partialPsiPhi (cahnHilliardFreeEnergy (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ) φ gφ α =
      (W / ε₀) * (Real.log (φ α) + 1 - 2 * ∑ γ : Fin N, χ α γ * φ γ) := by
  have hfh := (hasFDerivAt_floryHugginsBar W hχ hφ).mul_const ε₀⁻¹
  rw [partialPsiPhi_cahnHilliardFreeEnergy,
    show (fun p ↦ floryHugginsBar W χ p / ε₀) = fun p ↦ floryHugginsBar W χ p * ε₀⁻¹ from
      funext fun p ↦ div_eq_mul_inv _ _, hfh.fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private theorem contDiffAt_uncurry_fh_ch (W ε₀ : ℝ) (χ κ : Fin N → Fin N → ℝ)
    {p₀ : Fin N → ℝ} (hp₀ : ∀ α, 0 < p₀ α) (q₀ : Fin N → Euc d) :
    ContDiffAt ℝ 2
      (Function.uncurry (cahnHilliardFreeEnergy (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ))
      (p₀, q₀) := by
  have hp_cd : ContDiffAt ℝ 2 (fun p : Fin N → ℝ ↦ floryHugginsBar W χ p / ε₀) p₀ := by
    rw [show (fun p : Fin N → ℝ ↦ floryHugginsBar W χ p / ε₀) = fun p ↦
        (W * ((∑ α : Fin N, p α * Real.log (p α)) -
          ∑ α : Fin N, ∑ γ : Fin N, χ α γ * p α * p γ)) / ε₀ from funext fun p ↦ by
        simp [floryHugginsBar_apply]]
    have hπ : ∀ α, ContDiffAt ℝ 2 (fun p : Fin N → ℝ ↦ p α) p₀ := fun α ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α).contDiff.contDiffAt
    refine ((contDiffAt_const.mul ((contDiffAt_sum Finset.univ fun α _ ↦
      (hπ α).mul ((hπ α).log (hp₀ α).ne')).sub (contDiffAt_sum Finset.univ fun α _ ↦
        contDiffAt_sum Finset.univ fun γ _ ↦
          ((contDiffAt_const.mul (hπ α)).mul (hπ γ)))))).div_const ε₀
  have hq_cd : ContDiff ℝ 2 (gradientEnergy (E := Euc d) ε₀ κ) := by
    rw [show gradientEnergy (E := Euc d) ε₀ κ = fun q ↦
        (ε₀ / 2) * ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪q α, q β⟫_ℝ from
      funext (gradientEnergy_def (E := Euc d) ε₀ κ)]
    refine contDiff_const.mul (ContDiff.sum fun α _ ↦ ContDiff.sum fun β _ ↦
      contDiff_const.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Euc d) α).contDiff.inner
        ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Euc d) β).contDiff))
  have heq : Function.uncurry
      (cahnHilliardFreeEnergy (d := d) (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ) =
      fun x ↦ (floryHugginsBar W χ x.1 / ε₀) + gradientEnergy ε₀ κ x.2 :=
    funext fun ⟨p, q⟩ ↦ cahnHilliardFreeEnergy_apply ..
  rw [heq]
  exact (hp_cd.comp (p₀, q₀) contDiffAt_fst).add (hq_cd.contDiffAt.comp (p₀, q₀) contDiffAt_snd)

end ContinuumHierHelpers

/-! ### 5. Continuum mixture-aware hierarchy reductions (Section 2.6) -/

section ContinuumHierarchy
variable {N d n : ℕ}

/-- Merged `(n + 1)`-phase volume fractions obtained by combining identical phases `0` and
`Fin.last (n + 1)` of an `(n + 2)`-phase mixture. -/
def mergedPhase (φ : Fin (n + 2) → ℝ → Euc d → ℝ) (a : Fin (n + 1)) (s : ℝ) (x : Euc d) : ℝ :=
  if a = 0 then φ 0 s x + φ (Fin.last (n + 1)) s x else φ a.castSucc s x
theorem mergedPhase_def (φ : Fin (n + 2) → ℝ → Euc d → ℝ) :
    mergedPhase φ = fun a s x ↦
      if a = 0 then φ 0 s x + φ (Fin.last (n + 1)) s x else φ a.castSucc s x := by rfl
@[simp] theorem mergedPhase_apply (φ : Fin (n + 2) → ℝ → Euc d → ℝ) (a : Fin (n + 1)) (s : ℝ)
    (x : Euc d) : mergedPhase φ a s x =
      if a = 0 then φ 0 s x + φ (Fin.last (n + 1)) s x else φ a.castSucc s x := by rfl

/-- Merged `(n + 1)`-phase modified chemical potentials associated with `mergedPhase`. -/
def mergedChemPotG (ρ : Fin (n + 2) → ℝ) (W ε₀ : ℝ) (φ g : Fin (n + 2) → ℝ → Euc d → ℝ)
    (a : Fin (n + 1)) (s : ℝ) (x : Euc d) : ℝ :=
  if a = 0 then g 0 s x + (ρ 0)⁻¹ * (W / ε₀) *
    (Real.log (φ 0 s x + φ (Fin.last (n + 1)) s x) - Real.log (φ 0 s x)) else g a.castSucc s x
theorem mergedChemPotG_def (ρ : Fin (n + 2) → ℝ) (W ε₀ : ℝ) (φ g : Fin (n + 2) → ℝ → Euc d → ℝ) :
    mergedChemPotG ρ W ε₀ φ g = fun a s x ↦ if a = 0 then g 0 s x + (ρ 0)⁻¹ * (W / ε₀) *
      (Real.log (φ 0 s x + φ (Fin.last (n + 1)) s x) - Real.log (φ 0 s x))
    else g a.castSucc s x := by rfl
@[simp] theorem mergedChemPotG_apply (ρ : Fin (n + 2) → ℝ) (W ε₀ : ℝ)
    (φ g : Fin (n + 2) → ℝ → Euc d → ℝ) (a : Fin (n + 1)) (s : ℝ) (x : Euc d) :
    mergedChemPotG ρ W ε₀ φ g a s x = if a = 0 then g 0 s x + (ρ 0)⁻¹ * (W / ε₀) *
      (Real.log (φ 0 s x + φ (Fin.last (n + 1)) s x) - Real.log (φ 0 s x))
    else g a.castSucc s x := by rfl

/-- **Continuum Mixture-Aware Merging Reduction** (`thm:hier_merge`): every strictly positive
strong solution of the `(n + 2)`-phase `SolvesStrongSys3` system with Cahn--Hilliard--Flory--Huggins
free energy and identical constitutive parameters for phases `0` and `Fin.last (n + 1)` reduces to
a strong solution of the `(n + 1)`-phase system for `(mergedPhase φ, mergedChemPotG ρ W ε₀ φ g)`. -/
theorem thm_hier_merge {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {ρ : Fin (n + 2) → ℝ} (hρ0 : ρ 0 ≠ 0)
    (hρ_eq : ρ 0 = ρ (Fin.last (n + 1))) {ν barLam gGrav W ε₀ : ℝ} {jVec : Euc d}
    {m χ κ : Fin (n + 2) → Fin (n + 2) → ℝ} (hm_symm : ∀ α β, m α β = m β α)
    (hχ_symm : ∀ α β, χ α β = χ β α) (hκ_symm : ∀ α β, κ α β = κ β α)
    (hχ_eq : ∀ β : Fin (n + 2), χ 0 β = χ (Fin.last (n + 1)) β)
    (hκ_eq : ∀ β : Fin (n + 2), κ 0 β = κ (Fin.last (n + 1)) β)
    (hm_eq : ∀ a : Fin (n + 1), a ≠ 0 → m 0 a.castSucc = m (Fin.last (n + 1)) a.castSucc)
    {I : Set ℝ} {v : ℝ → Euc d → Euc d} {φ g : Fin (n + 2) → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ}
    (hφ_pos : ∀ α : Fin (n + 2), ∀ t ∈ I, ∀ x ∈ Ω, 0 < φ α t x)
    (hsol : SolvesStrongSys3 ρ ν barLam m gGrav jVec
      (cahnHilliardFreeEnergy (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ) I Ω v φ lam g) :
    SolvesStrongSys3 (fun a : Fin (n + 1) ↦ ρ a.castSucc) ν barLam
      (fun a b : Fin (n + 1) ↦ m a.castSucc b.castSucc) gGrav jVec
      (cahnHilliardFreeEnergy
        (fun p ↦ floryHugginsBar W (fun a b ↦ χ a.castSucc b.castSucc) p / ε₀) ε₀
        (fun a b ↦ κ a.castSucc b.castSucc))
      I Ω v (mergedPhase φ) lam (mergedChemPotG ρ W ε₀ φ g) := by
  let L := Fin.last (n + 1); let ρHat : Fin (n + 1) → ℝ := fun a ↦ ρ a.castSucc
  let mHat : Fin (n + 1) → Fin (n + 1) → ℝ := fun a b ↦ m a.castSucc b.castSucc
  let χHat : Fin (n + 1) → Fin (n + 1) → ℝ := fun a b ↦ χ a.castSucc b.castSucc
  let κHat : Fin (n + 1) → Fin (n + 1) → ℝ := fun a b ↦ κ a.castSucc b.castSucc
  let φHat := mergedPhase φ; let gHat := mergedChemPotG ρ W ε₀ φ g
  let Ψ := cahnHilliardFreeEnergy (d := d) (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ
  let ΨHat := cahnHilliardFreeEnergy (d := d) (fun p ↦ floryHugginsBar W χHat p / ε₀) ε₀ κHat
  rcases (solvesStrongSys3_iff ..).mp hsol with
    ⟨hv_t, hv_x, hφ_tx, hlam_x, hg_x, _, hmom, hmass, hdiv, hchem⟩
  have hhm_col : ∀ a : Fin (n + 1), a ≠ 0 → m a.castSucc 0 = m a.castSucc L := fun a ha ↦ by
    rw [hm_symm a.castSucc 0, hm_symm a.castSucc L, hm_eq a ha]
  have hφHat_tx : ∀ a, ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry (φHat a)) (t, x) :=
    fun a t ht x hx ↦ by
      by_cases ha : a = 0
      · subst ha
        rw [show Function.uncurry (φHat 0) = Function.uncurry (φ 0) + Function.uncurry (φ L) from
          funext fun ⟨s, y⟩ ↦ by simp [φHat, mergedPhase_apply, L]]
        exact (hφ_tx 0 t ht x hx).add (hφ_tx L t ht x hx)
      · rw [show Function.uncurry (φHat a) = Function.uncurry (φ a.castSucc) from
          funext fun ⟨s, y⟩ ↦ by simp [φHat, mergedPhase_apply, ha]]
        exact hφ_tx a.castSucc t ht x hx
  have hgHat_x : ∀ a, ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (gHat a t) x := fun a t ht x hx ↦ by
    by_cases ha : a = 0
    · subst ha
      rw [show gHat 0 t = fun y ↦ g 0 t y + (ρ 0)⁻¹ * (W / ε₀) *
          (Real.log (φ 0 t y + φ L t y) - Real.log (φ 0 t y)) from
        funext fun y ↦ by simp [gHat, mergedChemPotG_apply, L]]
      have hd0 := cd_space (hφ_tx 0 t ht x hx)
      have hdL := cd_space (hφ_tx L t ht x hx)
      have hp0 := hφ_pos 0 t ht x hx; have hpL := hφ_pos L t ht x hx
      exact (hg_x 0 t ht x hx).add (contDiffAt_const.mul
        (((hd0.add hdL).log (add_pos hp0 hpL).ne').sub (hd0.log hp0.ne')))
    · rw [show gHat a t = g a.castSucc t from funext fun y ↦ by simp [gHat, ha]]
      exact hg_x a.castSucc t ht x hx
  have hΨHat_cd : ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry ΨHat)
      (fun b ↦ φHat b t x, fun b ↦ gradient (φHat b t) x) := fun t ht x hx ↦
    contDiffAt_uncurry_fh_ch W ε₀ χHat κHat (fun b ↦ by
      by_cases hb : b = 0
      · subst hb; exact add_pos (hφ_pos 0 t ht x hx) (hφ_pos L t ht x hx)
      · simp [φHat, hb, hφ_pos b.castSucc t ht x hx]) _
  have hchem_pt : ∀ t ∈ I, ∀ y ∈ Ω, ρ 0 * g 0 t y - (W / ε₀) * Real.log (φ 0 t y) =
      ρ 0 * g L t y - (W / ε₀) * Real.log (φ L t y) := fun t ht y hy ↦ by
    have hc0 := hchem 0 t ht y hy; have hcL := hchem L t ht y hy
    rw [sys3ChemResidual_apply] at hc0 hcL
    have hgrad_eq : (fun z ↦ partialPsiGrad Ψ (fun γ ↦ φ γ t z) (fun γ ↦ gradient (φ γ t) z) 0) =
        fun z ↦ partialPsiGrad Ψ (fun γ ↦ φ γ t z) (fun γ ↦ gradient (φ γ t) z) L := funext fun z ↦
      by
        rw [partialPsiGrad_cahnHilliardFreeEnergy _ ε₀ hκ_symm,
          partialPsiGrad_cahnHilliardFreeEnergy _ ε₀ hκ_symm]
        congr 1; exact Finset.sum_congr rfl fun β _ ↦ by rw [hκ_eq β]
    rw [hgrad_eq] at hc0
    rw [partialPsiPhi_fh_ch W ε₀ hχ_symm κ (fun α ↦ hφ_pos α t ht y hy) _ 0] at hc0
    rw [partialPsiPhi_fh_ch W ε₀ hχ_symm κ (fun α ↦ hφ_pos α t ht y hy) _ L] at hcL
    have hsum_χ : ∑ γ : Fin (n + 2), χ L γ * φ γ t y = ∑ γ : Fin (n + 2), χ 0 γ * φ γ t y :=
      Finset.sum_congr rfl fun γ _ ↦ by rw [hχ_eq γ]
    rw [hsum_χ, ← hρ_eq] at hcL; linarith
  have hgrad_merge_0 : ∀ t ∈ I, ∀ y ∈ Ω, φ 0 t y • gradient (g 0 t) y +
      φ L t y • gradient (g L t) y = (φ 0 t y + φ L t y) • gradient (gHat 0 t) y :=
    fun t ht y hy ↦ by
      have hL_ev : (fun z ↦ ρ 0 * g L t z - (W / ε₀) * Real.log (φ L t z)) =ᶠ[𝓝 y]
          fun z ↦ ρ 0 * g 0 t z - (W / ε₀) * Real.log (φ 0 t z) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ω, hΩ.mem_nhds hy, fun z hz ↦ (hchem_pt t ht z hz).symm⟩
      have hgrad_eq := hL_ev.gradient.eq_of_nhds
      have hd0 := (cd_space (hφ_tx 0 t ht y hy)).differentiableAt (by simp)
      have hdL := (cd_space (hφ_tx L t ht y hy)).differentiableAt (by simp)
      have hdg0 := (hg_x 0 t ht y hy).differentiableAt (by simp)
      have hdgL := (hg_x L t ht y hy).differentiableAt (by simp)
      have hp0 := hφ_pos 0 t ht y hy; have hpL := hφ_pos L t ht y hy
      have hd_log : ∀ α, (φ α t y ≠ 0) → DifferentiableAt ℝ (φ α t) y →
          DifferentiableAt ℝ (fun z ↦ Real.log (φ α t z)) y := fun α hne hda ↦ hda.log hne
      have hgw : ∀ f : Euc d → ℝ, gradient (fun z ↦ (W / ε₀) * f z) y = (W / ε₀) • gradient f y :=
        fun f ↦ by
          change gradient ((W / ε₀) • f) y = _
          rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
      rw [grad_linear_comb hdgL ((hd_log L hpL.ne' hdL).const_mul _),
        grad_linear_comb hdg0 ((hd_log 0 hp0.ne' hd0).const_mul _), hgw _, hgw _,
        grad_log_eq hdL hpL.ne', grad_log_eq hd0 hp0.ne'] at hgrad_eq
      have hsmul_gL : ρ 0 • gradient (g L t) y = ρ 0 • gradient (g 0 t) y +
          (W / ε₀) • ((φ L t y)⁻¹ • gradient (φ L t) y - (φ 0 t y)⁻¹ • gradient (φ 0 t) y) := by
        rw [smul_sub, sub_eq_iff_eq_add.mp hgrad_eq]; abel
      have hgrad_gHat0 : gradient (gHat 0 t) y = gradient (g 0 t) y +
          ((ρ 0)⁻¹ * (W / ε₀)) •
            ((φ 0 t y + φ L t y)⁻¹ • (gradient (φ 0 t) y + gradient (φ L t) y) -
              (φ 0 t y)⁻¹ • gradient (φ 0 t) y) := by
        rw [show gHat 0 t = (g 0 t) + ((ρ 0)⁻¹ * (W / ε₀)) •
            ((fun z ↦ Real.log ((φ 0 t + φ L t) z)) - fun z ↦ Real.log (φ 0 t z)) from
          funext fun z ↦ by simp [gHat, mergedChemPotG_apply, L, mul_assoc],
          TauCeti.gradient_add hdg0
            ((((hd0.add hdL).log (add_pos hp0 hpL).ne').sub (hd0.log hp0.ne')).const_smul _),
          TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
          TauCeti.gradient_sub ((hd0.add hdL).log (add_pos hp0 hpL).ne') (hd0.log hp0.ne'),
          grad_log_eq (hd0.add hdL) (add_pos hp0 hpL).ne', grad_log_eq hd0 hp0.ne',
          TauCeti.gradient_add hd0 hdL]; rfl
      have hsmul_gHat0 : ρ 0 • gradient (gHat 0 t) y = ρ 0 • gradient (g 0 t) y +
          (W / ε₀) • ((φ 0 t y + φ L t y)⁻¹ • (gradient (φ 0 t) y + gradient (φ L t) y) -
            (φ 0 t y)⁻¹ • gradient (φ 0 t) y) := by
        rw [hgrad_gHat0, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hρ0, one_mul]
      refine smul_right_injective (Euc d) hρ0 ?_
      change ρ 0 • (φ 0 t y • gradient (g 0 t) y + φ L t y • gradient (g L t) y) =
        ρ 0 • ((φ 0 t y + φ L t y) • gradient (gHat 0 t) y)
      rw [smul_add, smul_comm (ρ 0) (φ 0 t y), smul_comm (ρ 0) (φ L t y),
        smul_comm (ρ 0) (φ 0 t y + φ L t y), hsmul_gL, hsmul_gHat0]
      ext i; simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hp0.ne', hpL.ne', (add_pos hp0 hpL).ne']; ring
  have hρ_sum_eq : ∀ s y, totalDensity ρHat (fun b ↦ φHat b s y) =
      totalDensity ρ (fun α ↦ φ α s y) := fun s y ↦ by
    simp only [totalDensity_apply, sum_fin_succ_succ, Fin.sum_univ_succ, ρHat, φHat,
      mergedPhase_apply, Fin.castSucc_zero, Fin.succ_ne_zero, ↓reduceIte, Fin.castSucc_succ,
      ← hρ_eq]; ring
  have hflux_pt : ∀ t ∈ I, ∀ y ∈ Ω, ∀ a : Fin (n + 1),
      phaseDiffusiveFlux mHat (fun c ↦ φHat c t) (fun b ↦ gHat b t) a y =
        if a = 0 then phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) 0 y +
            phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) L y
          else phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) a.castSucc y := by
    intro t ht y hy a; apply ext_inner_right ℝ; intro u
    have hin : φ 0 t y * ⟪gradient (g 0 t) y, u⟫_ℝ + φ L t y * ⟪gradient (g L t) y, u⟫_ℝ =
        (φ 0 t y + φ L t y) * ⟪gradient (gHat 0 t) y, u⟫_ℝ := by
      have hc := congr_arg (fun w ↦ ⟪w, u⟫_ℝ) (hgrad_merge_0 t ht y hy)
      simp only [inner_add_left, real_inner_smul_left] at hc; exact hc
    by_cases ha : a = 0
    · subst ha; have h0L_ne : (0 : Fin (n + 2)) ≠ L := Fin.ne_of_lt (Fin.last_pos (n := n))
      have h00_L0 : mobilityMatrix m (fun γ ↦ φ γ t y) 0 0 +
          mobilityMatrix m (fun γ ↦ φ γ t y) L 0 =
          φ 0 t y * ∑ k : Fin n, m 0 k.succ.castSucc * φ k.succ.castSucc t y := by
        rw [mobilityMatrix_self, mobilityMatrix_ne _ _ h0L_ne.symm,
          Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (n + 2))), sum_fin_succ_succ,
          hm_symm L 0]; dsimp only [L]; ring
      have h0L_LL : mobilityMatrix m (fun γ ↦ φ γ t y) 0 L +
          mobilityMatrix m (fun γ ↦ φ γ t y) L L =
          φ L t y * ∑ k : Fin n, m 0 k.succ.castSucc * φ k.succ.castSucc t y := by
        rw [mobilityMatrix_ne _ _ h0L_ne, mobilityMatrix_self,
          Finset.sum_erase_eq_sub (Finset.mem_univ L), sum_fin_succ_succ,
          hm_symm (Fin.last (n + 1)) 0,
          Finset.sum_congr rfl fun k _ ↦ by rw [← hm_eq k.succ (Fin.succ_ne_zero k)]]
        dsimp only [L]; ring
      have hhat00 : mobilityMatrix mHat (fun c ↦ φHat c t y) 0 0 =
          (φ 0 t y + φ L t y) * ∑ k : Fin n, m 0 k.succ.castSucc * φ k.succ.castSucc t y := by
        rw [mobilityMatrix_self, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (n + 1))),
          Fin.sum_univ_succ]
        simp only [φHat, mergedPhase_apply, mHat, Fin.castSucc_zero, Fin.succ_ne_zero, ↓reduceIte]
        dsimp only [L]; ring
      have hm_c : (mobilityMatrix m (fun γ ↦ φ γ t y) 0 0 +
            mobilityMatrix m (fun γ ↦ φ γ t y) L 0) * ⟪gradient (g 0 t) y, u⟫_ℝ +
          (mobilityMatrix m (fun γ ↦ φ γ t y) 0 L + mobilityMatrix m (fun γ ↦ φ γ t y) L L) *
            ⟪gradient (g L t) y, u⟫_ℝ =
          mobilityMatrix mHat (fun c ↦ φHat c t y) 0 0 * ⟪gradient (gHat 0 t) y, u⟫_ℝ := by
        rw [h00_L0, h0L_LL, hhat00]
        linear_combination (∑ k : Fin n, m 0 k.succ.castSucc * φ k.succ.castSucc t y) * hin
      have hmid : (∑ k : Fin n, (mobilityMatrix m (fun γ ↦ φ γ t y) 0 k.succ.castSucc +
            mobilityMatrix m (fun γ ↦ φ γ t y) L k.succ.castSucc) *
              ⟪gradient (g k.succ.castSucc t) y, u⟫_ℝ) =
          ∑ k : Fin n, mobilityMatrix mHat (fun c ↦ φHat c t y) 0 k.succ *
            ⟪gradient (gHat k.succ t) y, u⟫_ℝ := Finset.sum_congr rfl fun k _ ↦ by
        have hk := Fin.succ_ne_zero k
        rw [mobilityMatrix_merge_sum_endpoints m (fun γ ↦ φ γ t y) hm_eq hk,
          show gHat k.succ t = g k.succ.castSucc t from funext fun z ↦ by simp [gHat, hk]]; rfl
      simp only [↓reduceIte, phaseDiffusiveFlux_apply, inner_neg_left, inner_add_left, sum_inner,
        real_inner_smul_left]
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [sum_fin_succ_succ, sum_fin_succ_succ]
      dsimp only [L] at hm_c hmid ⊢
      simp only [add_mul, Finset.sum_add_distrib] at hmid
      linarith [hm_c, hmid]
    · simp only [ha, ↓reduceIte, phaseDiffusiveFlux_apply, inner_neg_left]
      have h0L : mobilityMatrix m (fun γ ↦ φ γ t y) a.castSucc 0 * ⟪gradient (g 0 t) y, u⟫_ℝ +
          mobilityMatrix m (fun γ ↦ φ γ t y) a.castSucc L * ⟪gradient (g L t) y, u⟫_ℝ =
          mobilityMatrix mHat (fun c ↦ φHat c t y) a 0 * ⟪gradient (gHat 0 t) y, u⟫_ℝ := by
        rw [mobilityMatrix_ne _ _ (show a.castSucc ≠ 0 by simp [Fin.ext_iff, ha]),
          mobilityMatrix_ne _ _ (Fin.ne_of_lt (Fin.castSucc_lt_last a)), mobilityMatrix_ne _ _ ha]
        simp only [mHat, φHat, mergedPhase_apply, ha, ↓reduceIte, Fin.castSucc_zero]
        rw [← hhm_col a ha]; linear_combination (-m a.castSucc 0 * φ a.castSucc t y) * hin
      have hmid : (∑ k : Fin n, mobilityMatrix m (fun γ ↦ φ γ t y) a.castSucc k.succ.castSucc *
            ⟪gradient (g k.succ.castSucc t) y, u⟫_ℝ) =
          ∑ k : Fin n, mobilityMatrix mHat (fun c ↦ φHat c t y) a k.succ *
            ⟪gradient (gHat k.succ t) y, u⟫_ℝ := Finset.sum_congr rfl fun k _ ↦ by
        have hk := Fin.succ_ne_zero k
        rw [mobilityMatrix_merge_other m (fun γ ↦ φ γ t y) hhm_col ha hk,
          show gHat k.succ t = g k.succ.castSucc t from funext fun z ↦ by simp [gHat, hk]]; rfl
      simp only [sum_inner, real_inner_smul_left]
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [sum_fin_succ_succ]
      dsimp only [L] at h0L ⊢
      linarith [h0L, hmid]
  have hdiv_J : ∀ t ∈ I, ∀ x ∈ Ω, ∀ a : Fin (n + 1),
      divVec (phaseDiffusiveFlux mHat (fun c ↦ φHat c t) (fun b ↦ gHat b t) a) x =
        if a = 0 then divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) 0) x +
            divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) L) x
          else divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) a.castSucc) x := by
    intro t ht x hx a
    have hφ_d := fun γ ↦ (cd_space (hφ_tx γ t ht x hx)).differentiableAt (by simp)
    have hJ_d := fun α ↦ diff_phaseDiffusiveFlux m hφ_d (fun β ↦ hg_x β t ht x hx) α
    by_cases ha : a = 0
    · subst ha
      have hev : phaseDiffusiveFlux mHat (fun c ↦ φHat c t) (fun b ↦ gHat b t) 0 =ᶠ[𝓝 x]
          fun y ↦ phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) 0 y +
            phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) L y :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦ by
          simpa using hflux_pt t ht y hy 0⟩
      rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ),
        hev.fderiv_eq,
        ← TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ),
        TauCeti.PDE.divVec_add (hJ_d 0) (hJ_d L)]; simp
    · have hev : phaseDiffusiveFlux mHat (fun c ↦ φHat c t) (fun b ↦ gHat b t) a =ᶠ[𝓝 x]
          phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) a.castSucc :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦ by
          simpa [ha] using hflux_pt t ht y hy a⟩
      rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ),
        hev.fderiv_eq,
        ← TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]; simp [ha]
  rw [solvesStrongSys3_iff]
  refine ⟨hv_t, hv_x, hφHat_tx, hlam_x, hgHat_x, hΨHat_cd, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx; have hm0 := hmom t ht x hx
    simp only [sys3MomResidual_apply] at hm0 ⊢
    rw [show (fun s ↦ totalDensity ρHat (fun b ↦ φHat b s x)) =
        fun s ↦ totalDensity ρ (fun α ↦ φ α s x) from funext fun s ↦ hρ_sum_eq s x,
      show (fun y ↦ totalDensity ρHat (fun b ↦ φHat b t y) • v t y) =
        fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y from funext fun y ↦ by rw [hρ_sum_eq t y],
      hρ_sum_eq t x]
    have hsum_φ : ∑ b : Fin (n + 1), φHat b t x = ∑ α : Fin (n + 2), φ α t x := by
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [sum_fin_succ_succ]
      simp only [φHat, mergedPhase_apply, ↓reduceIte, Fin.succ_ne_zero]
      ring
    have hsum_pg : ∑ b : Fin (n + 1), partialDensity ρHat (fun c ↦ φHat c t x) b •
          gradient (gHat b t) x =
        ∑ α : Fin (n + 2), partialDensity ρ (fun γ ↦ φ γ t x) α • gradient (g α t) x := by
      simp only [partialDensity_apply]
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [sum_fin_succ_succ]
      simp only [ρHat, φHat, mergedPhase_apply, Fin.castSucc_zero, Fin.succ_ne_zero, ↓reduceIte]
      have hmid : (∑ k : Fin n, (ρ k.succ.castSucc * φ k.succ.castSucc t x) •
            gradient (gHat k.succ t) x) =
          ∑ k : Fin n, (ρ k.succ.castSucc * φ k.succ.castSucc t x) •
            gradient (g k.succ.castSucc t) x := Finset.sum_congr rfl fun k _ ↦ by
        rw [show gHat k.succ t = g k.succ.castSucc t from
          funext fun y ↦ by simp [gHat, Fin.succ_ne_zero k]]
      dsimp only [L] at hgrad_merge_0 ⊢
      rw [hmid, ← hρ_eq, mul_smul, ← hgrad_merge_0 t ht x hx, smul_add, mul_smul, mul_smul]; abel
    rw [hsum_φ, hsum_pg]; exact hm0
  · intro a t ht x hx
    have hφ_d := fun γ ↦ (cd_space (hφ_tx γ t ht x hx)).differentiableAt (by simp)
    have hv_d := (hv_x t ht x hx).differentiableAt (by simp)
    by_cases ha : a = 0
    · subst ha; have hm0 := hmass 0 t ht x hx; have hmL := hmass L t ht x hx
      have hdiv0 := hdiv_J t ht x hx 0; simp only [↓reduceIte] at hdiv0
      simp only [sys3MassResidual_apply, mergedPhase_apply, ↓reduceIte,
        Fin.castSucc_zero] at hm0 hmL ⊢
      have hd_add : divVec (fun y ↦ φ 0 t y • v t y + φ L t y • v t y) x =
          divVec (fun y ↦ φ 0 t y • v t y) x + divVec (fun y ↦ φ L t y • v t y) x :=
        TauCeti.PDE.divVec_add (F := fun y ↦ φ 0 t y • v t y) (G := fun y ↦ φ L t y • v t y)
          ((hφ_d 0).smul hv_d) ((hφ_d L).smul hv_d)
      rw [show (fun s ↦ φ 0 s x + φ L s x) = (fun s ↦ φ 0 s x) + fun s ↦ φ L s x from rfl,
        deriv_add (diff_time (hφ_tx 0 t ht x hx)) (diff_time (hφ_tx L t ht x hx)),
        show (fun y ↦ (φ 0 t y + φ L t y) • v t y) =
          fun y ↦ φ 0 t y • v t y + φ L t y • v t y from funext fun y ↦ add_smul ..,
        hd_add, hdiv0]
      dsimp only [L] at hmL; rw [← hρ_eq] at hmL; linarith [hm0, hmL]
    · have hma := hmass a.castSucc t ht x hx
      have hdiva := hdiv_J t ht x hx a; simp only [ha, ↓reduceIte] at hdiva
      simp only [sys3MassResidual_apply, mergedPhase_apply, ha, ↓reduceIte] at hma ⊢
      rw [hdiva]; exact hma
  · intro t ht x hx; have hd0 := hdiv t ht x hx
    simp only [sys3DivResidual_apply] at hd0 ⊢
    rw [Fin.sum_univ_succ]
    rw [sum_fin_succ_succ] at hd0
    have h0 := hdiv_J t ht x hx 0; simp only [↓reduceIte] at h0
    have hmid : (∑ k : Fin n, (ρHat k.succ)⁻¹ *
          divVec (phaseDiffusiveFlux mHat (fun c ↦ φHat c t) (fun b ↦ gHat b t) k.succ) x) =
        ∑ k : Fin n, (ρ k.succ.castSucc)⁻¹ *
          divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) k.succ.castSucc) x :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hk := hdiv_J t ht x hx k.succ
        simp only [Fin.succ_ne_zero k, ↓reduceIte] at hk; rw [hk]
    have hgoal : divVec (v t) x + ((ρHat 0)⁻¹ *
          divVec (phaseDiffusiveFlux mHat (fun c ↦ φHat c t) (fun b ↦ gHat b t) 0) x +
          ∑ k : Fin n, (ρHat k.succ)⁻¹ *
            divVec (phaseDiffusiveFlux mHat (fun c ↦ φHat c t) (fun b ↦ gHat b t) k.succ) x) =
        0 := by
      rw [h0, hmid]
      simp only [ρHat, Fin.castSucc_zero]
      rw [← hρ_eq] at hd0; linarith
    exact hgoal
  · intro a t ht x hx; have hc := hchem a.castSucc t ht x hx
    simp only [sys3ChemResidual_apply] at hc ⊢
    have hgrad_psi_ev : (fun y ↦ partialPsiGrad ΨHat (fun b ↦ φHat b t y)
          (fun b ↦ gradient (φHat b t) y) a) =ᶠ[𝓝 x]
        fun y ↦ partialPsiGrad Ψ (fun γ ↦ φ γ t y) (fun γ ↦ gradient (φ γ t) y) a.castSucc :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦ by
        have hφ_dy := fun γ ↦ (cd_space (hφ_tx γ t ht y hy)).differentiableAt (by simp)
        have hgr : ∀ b : Fin (n + 1), gradient (φHat b t) y = if b = 0 then
            gradient (φ 0 t) y + gradient (φ L t) y else gradient (φ b.castSucc t) y := fun b ↦ by
          by_cases hb : b = 0
          · subst hb
            rw [show φHat 0 t = φ 0 t + φ L t from funext fun z ↦ by simp [φHat, L],
              TauCeti.gradient_add (hφ_dy 0) (hφ_dy L)]; simp
          · rw [show φHat b t = φ b.castSucc t from funext fun z ↦ by simp [φHat, hb]]
            simp [hb]
        change partialPsiGrad (cahnHilliardFreeEnergy (d := d)
              (fun p ↦ floryHugginsBar W χHat p / ε₀) ε₀ κHat)
            (fun b ↦ φHat b t y) (fun b ↦ gradient (φHat b t) y) a =
          partialPsiGrad (cahnHilliardFreeEnergy (d := d)
              (fun p ↦ floryHugginsBar W χ p / ε₀) ε₀ κ)
            (fun γ ↦ φ γ t y) (fun γ ↦ gradient (φ γ t) y) a.castSucc
        rw [partialPsiGrad_cahnHilliardFreeEnergy _ ε₀ (fun b c ↦ hκ_symm _ _),
          partialPsiGrad_cahnHilliardFreeEnergy _ ε₀ hκ_symm]
        congr 1
        conv_lhs => rw [Fin.sum_univ_succ]
        conv_rhs => rw [sum_fin_succ_succ]
        simp only [Fin.castSucc_zero, Fin.succ_ne_zero, ↓reduceIte, hgr]
        dsimp only [L]
        rw [show κ a.castSucc (Fin.last (n + 1)) = κ a.castSucc 0 by
          rw [hκ_symm a.castSucc (Fin.last (n + 1)), ← hκ_eq a.castSucc,
            hκ_symm 0 a.castSucc], smul_add]
        abel⟩
    have hdiv_psi : divVec (fun y ↦ partialPsiGrad ΨHat (fun b ↦ φHat b t y)
          (fun b ↦ gradient (φHat b t) y) a) x =
        divVec (fun y ↦ partialPsiGrad Ψ (fun γ ↦ φ γ t y)
          (fun γ ↦ gradient (φ γ t) y) a.castSucc) x := by
      rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ),
        hgrad_psi_ev.fderiv_eq,
        ← TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]
    have hpos_hat : ∀ b, 0 < φHat b t x := fun b ↦ by
      by_cases hb : b = 0
      · subst hb; exact add_pos (hφ_pos 0 t ht x hx) (hφ_pos L t ht x hx)
      · simp [φHat, hb, hφ_pos b.castSucc t ht x hx]
    have hphi_psi : ρHat a * gHat a t x - partialPsiPhi ΨHat (fun b ↦ φHat b t x)
          (fun b ↦ gradient (φHat b t) x) a =
        ρ a.castSucc * g a.castSucc t x - partialPsiPhi Ψ (fun γ ↦ φ γ t x)
          (fun γ ↦ gradient (φ γ t) x) a.castSucc := by
      rw [partialPsiPhi_fh_ch W ε₀ (fun c d ↦ hχ_symm _ _) κHat hpos_hat _ a,
        partialPsiPhi_fh_ch W ε₀ hχ_symm κ (fun α ↦ hφ_pos α t ht x hx) _ a.castSucc]
      have hsum_χ : ∑ c : Fin (n + 1), χHat a c * φHat c t x =
          ∑ γ : Fin (n + 2), χ a.castSucc γ * φ γ t x := by
        conv_lhs => rw [Fin.sum_univ_succ]
        conv_rhs => rw [sum_fin_succ_succ]
        simp only [χHat, φHat, mergedPhase_apply, Fin.castSucc_zero, Fin.succ_ne_zero, ↓reduceIte]
        rw [show χ a.castSucc (Fin.last (n + 1)) = χ a.castSucc 0 by
          rw [hχ_symm a.castSucc (Fin.last (n + 1)), ← hχ_eq a.castSucc,
            hχ_symm 0 a.castSucc]]; ring
      by_cases ha : a = 0
      · subst ha; rw [hsum_χ]
        simp only [ρHat, gHat, mergedChemPotG_apply, φHat, mergedPhase_apply, ↓reduceIte,
          Fin.castSucc_zero]
        field_simp [hρ0]; ring
      · rw [hsum_χ]
        simp only [ρHat, gHat, mergedChemPotG_apply, φHat, mergedPhase_apply, ha, ↓reduceIte]
    linarith [hc, hdiv_psi, hphi_psi]

/-- **Continuum Simplex-Face Reduction** (`thm:hier_face`): when phase `p` vanishes identically on
`I × Ω` (with `I` satisfying `UniqueDiffOn`, e.g. an open interval, `Icc 0 T` for `0 < T`, `Ici 0`,
or `univ`, and `Ω` open), deleting phase `p` yields a valid `n`-phase strong solution on the
Gibbs-simplex face `φ_p = 0`. -/
theorem thm_hier_face {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {ρ : Fin (n + 1) → ℝ} {ν barLam gGrav : ℝ} {jVec : Euc d} {m : Fin (n + 1) → Fin (n + 1) → ℝ}
    {Ψ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → Euc d) → ℝ} {v : ℝ → Euc d → Euc d}
    {φ g : Fin (n + 1) → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} (p : Fin (n + 1))
    (hp_zero : ∀ s ∈ I, ∀ x ∈ Ω, φ p s x = 0)
    (hsol : SolvesStrongSys3 ρ ν barLam m gGrav jVec Ψ I Ω v φ lam g) :
    SolvesStrongSys3 (fun i : Fin n ↦ ρ (p.succAbove i)) ν barLam
      (fun i j : Fin n ↦ m (p.succAbove i) (p.succAbove j)) gGrav jVec
      (fun φ' gφ' ↦ Ψ (p.insertNth 0 φ') (p.insertNth 0 gφ')) I Ω v
      (fun i ↦ φ (p.succAbove i)) lam (fun i ↦ g (p.succAbove i)) := by
  let ρFace : Fin n → ℝ := fun i ↦ ρ (p.succAbove i)
  let mFace : Fin n → Fin n → ℝ := fun i j ↦ m (p.succAbove i) (p.succAbove j)
  let φFace : Fin n → ℝ → Euc d → ℝ := fun i ↦ φ (p.succAbove i)
  let gFace : Fin n → ℝ → Euc d → ℝ := fun i ↦ g (p.succAbove i)
  let ΨFace : (Fin n → ℝ) → (Fin n → Euc d) → ℝ :=
    fun φ' gφ' ↦ Ψ (p.insertNth 0 φ') (p.insertNth 0 gφ')
  rcases (solvesStrongSys3_iff ..).mp hsol with
    ⟨hv_t, hv_x, hφ_tx, hlam_x, hg_x, hΨ_cd, hmom, hmass, hdiv, hchem⟩
  let insR : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := ContinuousLinearMap.pi fun α ↦
    if h : ∃ j : Fin n, p.succAbove j = α then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) h.choose else 0
  have hinsR_eq : ∀ q' : Fin n → ℝ, insR q' = p.insertNth (α := fun _ ↦ ℝ) 0 q' := fun q' ↦ by
    ext α; dsimp only [insR]; simp only [ContinuousLinearMap.pi_apply]; split_ifs with h
    · obtain ⟨j, hj⟩ := h
      have hc : (⟨j, hj⟩ : ∃ j : Fin n, p.succAbove j = α).choose = j :=
        Fin.succAbove_right_injective
          ((⟨j, hj⟩ : ∃ j : Fin n, p.succAbove j = α).choose_spec.trans hj.symm)
      rw [ContinuousLinearMap.proj_apply, hc, ← hj, Fin.insertNth_apply_succAbove]
    · have hαp : α = p := by
        by_contra hne; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; exact h ⟨j, rfl⟩
      rw [hαp, Fin.insertNth_apply_same]; rfl
  let insE : (Fin n → Euc d) →L[ℝ] (Fin (n + 1) → Euc d) := ContinuousLinearMap.pi fun α ↦
    if h : ∃ j : Fin n, p.succAbove j = α then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Euc d) h.choose else 0
  have hinsE_eq : ∀ q' : Fin n → Euc d, insE q' = p.insertNth (α := fun _ ↦ Euc d) 0 q' :=
    fun q' ↦ by
      ext α k; dsimp only [insE]; simp only [ContinuousLinearMap.pi_apply]; split_ifs with h
      · obtain ⟨j, hj⟩ := h
        have hc : (⟨j, hj⟩ : ∃ j : Fin n, p.succAbove j = α).choose = j :=
          Fin.succAbove_right_injective
            ((⟨j, hj⟩ : ∃ j : Fin n, p.succAbove j = α).choose_spec.trans hj.symm)
        rw [ContinuousLinearMap.proj_apply, hc, ← hj, Fin.insertNth_apply_succAbove]
      · have hαp : α = p := by
          by_contra hne; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; exact h ⟨j, rfl⟩
        rw [hαp, Fin.insertNth_apply_same]; rfl
  have hgrad_p : ∀ s ∈ I, ∀ x ∈ Ω, gradient (φ p s) x = 0 := fun s hs x hx ↦ by
    have hev : φ p s =ᶠ[𝓝 x] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, hp_zero s hs⟩
    rw [hev.gradient.eq_of_nhds]; simp
  have hφ_ins : ∀ s ∈ I, ∀ x ∈ Ω,
      p.insertNth (0 : ℝ) (fun i ↦ φFace i s x) = fun α ↦ φ α s x := fun s hs x hx ↦ by
    ext α; by_cases hα : α = p
    · subst hα; rw [Fin.insertNth_apply_same, hp_zero s hs x hx]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hα; exact Fin.insertNth_apply_succAbove ..
  have hgφ_ins : ∀ s ∈ I, ∀ x ∈ Ω,
      p.insertNth (0 : Euc d) (fun i ↦ gradient (φFace i s) x) = fun α ↦ gradient (φ α s) x :=
    fun s hs x hx ↦ by
      ext α k; by_cases hα : α = p
      · subst hα; rw [Fin.insertNth_apply_same, hgrad_p s hs x hx]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hα
        exact congr_arg (fun w : Euc d ↦ w k) (Fin.insertNth_apply_succAbove (α := fun _ ↦ Euc d)
          p 0 (fun j ↦ gradient (φ (p.succAbove j) s) x) i)
  have hρ_sum_eq : ∀ s ∈ I, ∀ x ∈ Ω, totalDensity ρFace (fun i ↦ φFace i s x) =
      totalDensity ρ (fun α ↦ φ α s x) := fun s hs x hx ↦ by
    simp only [totalDensity_apply, Fin.sum_univ_succAbove _ p, hp_zero s hs x hx, mul_zero,
      zero_add]; rfl
  have hdt_p : ∀ t ∈ I, ∀ x ∈ Ω, deriv (fun s ↦ φ p s x) t = 0 := fun t ht x hx ↦ by
    have hf0 : HasFDerivWithinAt (fun s ↦ φ p s x) (0 : ℝ →L[ℝ] ℝ) I t :=
      (hasFDerivWithinAt_const (0 : ℝ) t I).congr (fun s hs ↦ hp_zero s hs x hx)
        (hp_zero t ht x hx)
    have hfd : HasFDerivWithinAt (fun s ↦ φ p s x) (fderiv ℝ (fun s ↦ φ p s x) t) I t :=
      (diff_time (hφ_tx p t ht x hx)).hasFDerivAt.hasFDerivWithinAt
    have h0 := (hI t ht).eq hfd hf0
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h0
    simpa [fderiv_eq_smul_deriv] using h1
  have hdt_ρ : ∀ t ∈ I, ∀ x ∈ Ω, deriv (fun s ↦ totalDensity ρFace (fun i ↦ φFace i s x)) t =
      deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t := fun t ht x hx ↦ by
    have hdF : HasDerivAt (fun s ↦ totalDensity ρFace (fun i ↦ φFace i s x))
        (∑ i : Fin n, ρFace i * deriv (fun s ↦ φFace i s x) t) t := by
      rw [funext fun s ↦ totalDensity_apply ρFace (fun i ↦ φFace i s x)]
      exact HasDerivAt.fun_sum fun i _ ↦
        ((diff_time (hφ_tx (p.succAbove i) t ht x hx)).hasDerivAt).const_mul _
    have hdO : HasDerivAt (fun s ↦ totalDensity ρ (fun α ↦ φ α s x))
        (∑ α : Fin (n + 1), ρ α * deriv (fun s ↦ φ α s x) t) t := by
      rw [funext fun s ↦ totalDensity_apply ρ (fun α ↦ φ α s x)]
      exact HasDerivAt.fun_sum fun α _ ↦ ((diff_time (hφ_tx α t ht x hx)).hasDerivAt).const_mul _
    rw [hdF.deriv, hdO.deriv, Fin.sum_univ_succAbove _ p, hdt_p t ht x hx, mul_zero, zero_add]
  have hJ_pt : ∀ t ∈ I, ∀ y ∈ Ω, ∀ i : Fin n,
      phaseDiffusiveFlux mFace (fun k ↦ φFace k t) (fun j ↦ gFace j t) i y =
        phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) (p.succAbove i) y :=
    fun t ht y hy i ↦ by
      simp only [phaseDiffusiveFlux_apply]; congr 1
      rw [Fin.sum_univ_succAbove _ p, mobilityMatrix_face_zero m _ (hp_zero t ht y hy) (Or.inr rfl),
        zero_smul, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [mobilityMatrix_face_succAbove m _ (hp_zero t ht y hy) i j]
  have hJ_p_pt : ∀ t ∈ I, ∀ y ∈ Ω,
      phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) p y = 0 := fun t ht y hy ↦ by
    rw [phaseDiffusiveFlux_apply, neg_eq_zero]
    exact Finset.sum_eq_zero fun β _ ↦ by
      rw [mobilityMatrix_face_zero m (fun γ ↦ φ γ t y) (hp_zero t ht y hy) (Or.inl rfl),
        zero_smul]
  have hdiv_J : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i : Fin n,
      divVec (phaseDiffusiveFlux mFace (fun k ↦ φFace k t) (fun j ↦ gFace j t) i) x =
        divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) (p.succAbove i)) x :=
    fun t ht x hx i ↦ by
      have hev : phaseDiffusiveFlux mFace (fun k ↦ φFace k t) (fun j ↦ gFace j t) i =ᶠ[𝓝 x]
          phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) (p.succAbove i) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦ hJ_pt t ht y hy i⟩
      rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ),
        hev.fderiv_eq,
        ← TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]
  have hdiv_Jp : ∀ t ∈ I, ∀ x ∈ Ω,
      divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) p) x = 0 := fun t ht x hx ↦ by
    have hev : phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) p =ᶠ[𝓝 x] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦ hJ_p_pt t ht y hy⟩
    rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ),
      hev.fderiv_eq]; simp
  rw [solvesStrongSys3_iff]
  refine ⟨hv_t, hv_x, fun i ↦ hφ_tx (p.succAbove i), hlam_x, fun i ↦ hg_x (p.succAbove i),
    fun t ht x hx ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hcomp : Function.uncurry ΨFace = (Function.uncurry Ψ) ∘ insR.prodMap insE := by
      ext ⟨p', q'⟩; simp [ΨFace, hinsR_eq, hinsE_eq]
    rw [hcomp]
    have hcd0 : ContDiffAt ℝ 2 (Function.uncurry Ψ)
        (insR.prodMap insE (fun j ↦ φFace j t x, fun j ↦ gradient (φFace j t) x)) := by
      simpa [hinsR_eq, hinsE_eq, hφ_ins t ht x hx, hgφ_ins t ht x hx] using hΨ_cd t ht x hx
    exact hcd0.comp _ (insR.prodMap insE).contDiff.contDiffAt
  · intro t ht x hx; have hm0 := hmom t ht x hx
    simp only [sys3MomResidual_apply] at hm0 ⊢
    have hev_rv : (fun y ↦ totalDensity ρFace (fun i ↦ φFace i t y) • v t y) =ᶠ[𝓝 x]
        fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦ by
        dsimp only; rw [hρ_sum_eq t ht y hy]⟩
    have hdiv_rv : divVec (fun y ↦ totalDensity ρFace (fun i ↦ φFace i t y) • v t y) x =
        divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x := by
      rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ),
        hev_rv.fderiv_eq,
        ← TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]
    have hsum_φ : ∑ i : Fin n, φFace i t x = ∑ α : Fin (n + 1), φ α t x := by
      rw [Fin.sum_univ_succAbove _ p, hp_zero t ht x hx, zero_add]
    have hsum_pg : (∑ i : Fin n, partialDensity ρFace (fun j ↦ φFace j t x) i •
          gradient (gFace i t) x) =
        ∑ α : Fin (n + 1), partialDensity ρ (fun γ ↦ φ γ t x) α • gradient (g α t) x := by
      rw [Fin.sum_univ_succAbove _ p, partialDensity_apply, hp_zero t ht x hx, mul_zero, zero_smul,
        zero_add]; simp only [partialDensity_apply]; rfl
    rw [hdt_ρ t ht x hx, hρ_sum_eq t ht x hx, hdiv_rv, hsum_φ, hsum_pg]; exact hm0
  · intro i t ht x hx; have hma := hmass (p.succAbove i) t ht x hx
    simp only [sys3MassResidual_apply] at hma ⊢
    rw [hdiv_J t ht x hx i]; exact hma
  · intro t ht x hx; have hd0 := hdiv t ht x hx
    simp only [sys3DivResidual_apply] at hd0 ⊢
    rw [Fin.sum_univ_succAbove _ p, hdiv_Jp t ht x hx, mul_zero, zero_add] at hd0
    have hsum_J : (∑ i : Fin n, (ρFace i)⁻¹ *
          divVec (phaseDiffusiveFlux mFace (fun k ↦ φFace k t) (fun j ↦ gFace j t) i) x) =
        ∑ i : Fin n, (ρ (p.succAbove i))⁻¹ *
          divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) (p.succAbove i)) x :=
      Finset.sum_congr rfl fun i _ ↦ congr_arg ((ρ (p.succAbove i))⁻¹ * ·) (hdiv_J t ht x hx i)
    calc divVec (v t) x + ∑ i : Fin n, (ρFace i)⁻¹ *
          divVec (phaseDiffusiveFlux mFace (fun k ↦ φFace k t) (fun j ↦ gFace j t) i) x
        = divVec (v t) x + ∑ i : Fin n, (ρ (p.succAbove i))⁻¹ *
            divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) (p.succAbove i)) x :=
          congr_arg (divVec (v t) x + ·) hsum_J
      _ = 0 := hd0
  · intro i t ht x hx; have hc := hchem (p.succAbove i) t ht x hx
    simp only [sys3ChemResidual_apply] at hc ⊢
    have hphi_eq : partialPsiPhi ΨFace (fun j ↦ φFace j t x) (fun j ↦ gradient (φFace j t) x) i =
        partialPsiPhi Ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x) (p.succAbove i) := by
      rw [partialPsiPhi_apply, partialPsiPhi_apply]
      have hΨ_d := (hΨ_cd t ht x hx).differentiableAt (by simp)
      have hΨ_at : HasFDerivAt (Function.uncurry Ψ) (fderiv ℝ (Function.uncurry Ψ)
          (fun α ↦ φ α t x, fun α ↦ gradient (φ α t) x))
          (p.insertNth (α := fun _ ↦ ℝ) 0 (fun j ↦ φFace j t x),
            p.insertNth (α := fun _ ↦ Euc d) 0 (fun j ↦ gradient (φFace j t) x)) := by
        rw [hφ_ins t ht x hx, hgφ_ins t ht x hx]; exact hΨ_d.hasFDerivAt
      have hins_fd : HasFDerivAt (fun q' : Fin n → ℝ ↦ (p.insertNth (α := fun _ ↦ ℝ) 0 q',
            p.insertNth (α := fun _ ↦ Euc d) 0 (fun j ↦ gradient (φFace j t) x)))
          (insR.prod (0 : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → Euc d))) (fun j ↦ φFace j t x) := by
        rw [show (fun q' : Fin n → ℝ ↦ (p.insertNth (α := fun _ ↦ ℝ) 0 q',
            p.insertNth (α := fun _ ↦ Euc d) 0 (fun j ↦ gradient (φFace j t) x))) =
            fun q' ↦ (insR q', p.insertNth (α := fun _ ↦ Euc d) 0 (fun j ↦ gradient (φFace j t) x))
            from funext fun q' ↦ by rw [hinsR_eq q']]
        exact insR.hasFDerivAt.prodMk (hasFDerivAt_const _ _)
      have h0 := DFunLike.congr_fun (hΨ_at.comp (fun j ↦ φFace j t x) hins_fd).fderiv
        (Pi.single i 1)
      have h1 := DFunLike.congr_fun (hΨ_d.hasFDerivAt.comp (fun α ↦ φ α t x)
        ((ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).hasFDerivAt.prodMk
          (hasFDerivAt_const (fun α ↦ gradient (φ α t) x) _))).fderiv
        (p.insertNth (α := fun _ ↦ ℝ) 0 (Pi.single i 1))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply, Function.comp_def,
        Function.uncurry] at h0 h1
      dsimp only [ΨFace]; rw [h0, hinsR_eq, ← h1]
      congr 1; ext α; by_cases hα : α = p
      · rw [hα, Fin.insertNth_apply_same, Pi.single_eq_of_ne (Fin.succAbove_ne p i).symm]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hα
        simp [Fin.insertNth_apply_succAbove, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
    have hgrad_ev : (fun y ↦ partialPsiGrad ΨFace (fun j ↦ φFace j t y)
          (fun j ↦ gradient (φFace j t) y) i) =ᶠ[𝓝 x]
        fun y ↦ partialPsiGrad Ψ (fun α ↦ φ α t y) (fun α ↦ gradient (φ α t) y)
          (p.succAbove i) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦ by
        apply ext_inner_right ℝ; intro w; rw [inner_partialPsiGrad_left, inner_partialPsiGrad_left]
        have hΨ_dy := (hΨ_cd t ht y hy).differentiableAt (by simp)
        let qF := fun j ↦ gradient (φFace j t) y
        have hΨ_at : HasFDerivAt (Function.uncurry Ψ) (fderiv ℝ (Function.uncurry Ψ)
            (fun α ↦ φ α t y, fun α ↦ gradient (φ α t) y))
            (p.insertNth (α := fun _ ↦ ℝ) 0 (fun j ↦ φFace j t y),
              p.insertNth (α := fun _ ↦ Euc d) 0 qF) := by
          rw [hφ_ins t ht y hy, hgφ_ins t ht y hy]; exact hΨ_dy.hasFDerivAt
        have hins_fd : HasFDerivAt (fun q' : Fin n → Euc d ↦
              (p.insertNth (α := fun _ ↦ ℝ) 0 (fun j ↦ φFace j t y),
                p.insertNth (α := fun _ ↦ Euc d) 0 q'))
            ((0 : (Fin n → Euc d) →L[ℝ] (Fin (n + 1) → ℝ)).prod insE) qF := by
          rw [show (fun q' : Fin n → Euc d ↦
              (p.insertNth (α := fun _ ↦ ℝ) 0 (fun j ↦ φFace j t y),
                p.insertNth (α := fun _ ↦ Euc d) 0 q')) =
              fun q' ↦ (p.insertNth (α := fun _ ↦ ℝ) 0 (fun j ↦ φFace j t y), insE q')
              from funext fun q' ↦ by rw [hinsE_eq q']]
          exact (hasFDerivAt_const _ _).prodMk insE.hasFDerivAt
        have h0 := DFunLike.congr_fun (hΨ_at.comp qF hins_fd).fderiv
          (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ Euc d) i w)
        have h1 := DFunLike.congr_fun (hΨ_dy.hasFDerivAt.comp (fun α ↦ gradient (φ α t) y)
          ((hasFDerivAt_const (fun α ↦ φ α t y) _).prodMk
            (ContinuousLinearMap.id ℝ _).hasFDerivAt)).fderiv
          (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ Euc d) (p.succAbove i) w)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, zero_apply, Function.comp_def,
          Function.uncurry] at h0 h1
        have hins_single :
            insE (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ Euc d) i w) =
              ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ Euc d) (p.succAbove i) w := by
          rw [hinsE_eq]; ext α k; by_cases hα : α = p
          · rw [hα, Fin.insertNth_apply_same, ContinuousLinearMap.single_apply,
              Pi.single_eq_of_ne (Fin.succAbove_ne p i).symm]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hα
            simp [Fin.insertNth_apply_succAbove, ContinuousLinearMap.single_apply, Pi.single_apply,
              Fin.succAbove_right_injective.eq_iff]
        dsimp only [ΨFace]; rw [h0, hins_single, ← h1]⟩
    have hdiv_psi : divVec (fun y ↦ partialPsiGrad ΨFace (fun j ↦ φFace j t y)
          (fun j ↦ gradient (φFace j t) y) i) x =
        divVec (fun y ↦ partialPsiGrad Ψ (fun α ↦ φ α t y)
          (fun α ↦ gradient (φ α t) y) (p.succAbove i)) x := by
      rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ),
        hgrad_ev.fderiv_eq,
        ← TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]
    rw [hphi_eq, hdiv_psi]; exact hc

/-- **Continuum Absence Invariance** (`cor:hier_absence`): for a smooth nonnegative strong
solution of `SolvesStrongSys3` on `[0, T] × Ω` (`T ≥ 0`) with vanishing normal boundary fluxes on
`∂Ω`, if phase `α` is absent initially (`φ_α(0, ·) = 0` on `Ω`), then `φ_α(t, ·) = 0` on `Ω` for
all `t ∈ [0, T]`. -/
theorem cor_hier_absence (hd : 2 ≤ d) {Ω : Set (Euc d)} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρDom : Euc d → ℝ} (hρDom_cd : ContDiff ℝ ∞ ρDom) (hρDom_pos : ∀ x ∈ Ω, 0 < ρDom x)
    (hρDom_zero : ∀ x ∈ frontier Ω, ρDom x = 0)
    (hρDom_norm : ∀ x ∈ frontier Ω, ‖gradient ρDom x‖ = 1)
    {ρ : Fin N → ℝ} {ν barLam : ℝ} {m : Fin N → Fin N → ℝ} {gGrav : ℝ} {jVec : Euc d}
    {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {T : ℝ} (hT : 0 ≤ T) (α : Fin N)
    {v : ℝ → Euc d → Euc d} {φ : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ}
    {g : Fin N → ℝ → Euc d → ℝ}
    (hsol : SolvesStrongSys3 ρ ν barLam m gGrav jVec ψ (Icc 0 T) Ω v φ lam g)
    (hv_reg : ∀ s ∈ Icc 0 T, ContDiff ℝ 1 (v s)) (hφ_tx : ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hφ_reg : ∀ s ∈ Icc 0 T, ∀ γ, ContDiff ℝ 1 (φ γ s))
    (hg_reg : ∀ s ∈ Icc 0 T, ∀ β, ContDiff ℝ 2 (g β s))
    (hbc_v : ∀ s ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪v s x, gradient ρDom x⟫_ℝ = 0)
    (hbc_chem : ∀ s ∈ Icc 0 T, ∀ x ∈ frontier Ω,
      ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ s x) α β *
        ⟪gradient (g β s) x, gradient ρDom x⟫_ℝ = 0)
    (hφ_nonneg : ∀ s ∈ Icc 0 T, ∀ x ∈ Ω, 0 ≤ φ α s x) (hinit : ∀ x ∈ Ω, φ α 0 x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, φ α t x = 0 := by
  let Vol : ℝ → ℝ := fun s ↦ ∫ x in Ω, φ α s x
  have hVol_diff : ∀ s, DifferentiableAt ℝ Vol s :=
    fun s ↦ (hd_setIntegral_of_cd hΩ hφ_tx (t := s)).differentiableAt
  intro t ht; by_cases h0T : 0 = T
  · have ht0 : t = 0 := le_antisymm (by linarith [ht.2]) ht.1; subst ht0; exact hinit
  · have hVol_w : ∀ s ∈ Icc 0 T, fderivWithin ℝ Vol (Icc 0 T) s = 0 := fun s hs ↦ by
      rw [fderivWithin_eq_fderiv (uniqueDiffWithinAt_convex (convex_Icc 0 T)
        (by rw [interior_Icc]
            exact ⟨T / 2, by constructor <;> linarith [lt_of_le_of_ne hT h0T]⟩)
        (subset_closure hs)) (hVol_diff s)]
      ext1; rw [fderiv_eq_smul_deriv, lem_sys3_phase_volume_conservation hd hΩ hρDom_cd hρDom_pos
        hρDom_zero hρDom_norm ρ ν barLam m gGrav jVec ψ hs α hsol (hv_reg s hs) hφ_tx
        (hφ_reg s hs) (hg_reg s hs) (hbc_v s hs) (hbc_chem s hs), smul_zero]; rfl
    have hVt0 : (∫ x in Ω, φ α t x) = 0 := (Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 T)
      (fun s _ ↦ (hVol_diff s).differentiableWithinAt) hVol_w ht ⟨le_rfl, hT⟩).trans
      (setIntegral_eq_zero_of_forall_eq_zero hinit)
    have hnn : 0 ≤ᵐ[volume.restrict Ω] φ α t := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx; exact hφ_nonneg t ht x hx
    have hInt : IntegrableOn (φ α t) Ω :=
      (cd_slice_cont hφ_tx t).continuousOn.integrableOn_compact hΩ.isCompact_closure
        |>.mono_set subset_closure
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq ((MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      hnn hInt).mp hVt0) hΩ.isOpen (cd_slice_cont hφ_tx t).continuousOn continuousOn_const

end ContinuumHierarchy

end Papers.arxiv_2606_12256

