module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19595.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Distributional Regularity and Rankine–Hugoniot Conditions

Distributional integral representation, regularity of $P \circ \varphi$ and
$P(\varphi)' + c\varphi$, positive-diffusivity shock exclusion, and Rankine–Hugoniot jump
conditions for traveling-wave solutions of $u_t = P(u)_{xx} + g(u)$ in Lean with standard axioms.

## Main declarations

- `IsTravelingWave.absolutelyContinuousOnInterval_potential_comp`,
  `IsTravelingWave.continuousOn_potential_comp`,
  `IsTravelingWave.contDiffOn_potential_comp_contLocus`,
  `IsTravelingWave.exists_continuousOn_flux_add_convection`: absolute continuity of
  $P \circ \varphi$, $C^1$ regularity on $I_*$, and continuous extension of $P(\varphi)' + c\varphi$
  across jumps.
- `strictMonoOn_potential_of_ae_diffusivity_pos`,
  `not_isShockTravelingWave_of_ae_diffusivity_pos`: positive (possibly degenerate) diffusivity
  forces strict monotonicity of $P$ and rules out shock traveling waves.
- `IsTravelingWave.potential_rightLim_eq_leftLim`,
  `IsTravelingWave.jumpBracket_potential_comp_eq_zero`,
  `IsTravelingWave.integral_diffusivity_jump_eq_zero`,
  `IsTravelingWave.tendsto_deriv_potential_comp_nhdsLT`,
  `IsTravelingWave.tendsto_deriv_potential_comp_nhdsGT`,
  `IsTravelingWave.leftLim_flux_add_convection_eq_rightLim`,
  `IsTravelingWave.speed_eq_at_jumpPoint`,
  `IsTravelingWave.exists_continuousOn_deriv_potential_comp_of_speed_eq_zero`: Rankine–Hugoniot
  jump conditions at every shock point $\xi_s \in I_s$ and continuous derivative when $c = 0$.

## Source correspondence

- `\label{p:Pconditions}` (parts (i), (ii), (iv)),
  `\label{e:hypo}`: potential and flux regularity, positive-diffusivity shock exclusion, and
  Rankine–Hugoniot conditions.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Interval Pointwise Topology

namespace Papers.arxiv_2604_19595

noncomputable section

/-! ### 1. Distributional Integral Representation and Basic Potential Regularity -/

private lemma integral_deriv_eq_zero_of_tsupport_subset_Ioo {a b : ℝ} {F : ℝ → ℝ}
    (hab : a < b) (hFd : ContDiff ℝ 1 F) (hFs : tsupport F ⊆ Ioo a b) :
    ∫ x : ℝ, deriv F x = 0 := by
  have heq : ∫ x : ℝ, deriv F x = ∫ x in Ioc a b, deriv F x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) fun x hx ↦
      deriv_of_notMem_tsupport fun hmem ↦ hx ⟨(hFs hmem).1, (hFs hmem).2.le⟩).symm
  rw [heq, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (hFd.differentiable one_ne_zero).differentiableAt)
      ((hFd.continuous_deriv le_rfl).intervalIntegrable a b),
    image_eq_zero_of_notMem_tsupport (fun h ↦ (hFs h).2.ne rfl),
    image_eq_zero_of_notMem_tsupport (fun h ↦ (hFs h).1.ne rfl), sub_self]

private lemma integral_mul_deriv_eq_neg_integral_of_tsupport_subset_Ioo {a b : ℝ} {η : ℝ → ℝ}
    (hab : a < b) (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ Ioo a b) :
    ∫ x : ℝ, x * deriv η x = -∫ x : ℝ, η x := by
  have hcpt : HasCompactSupport η :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) (hηs.trans Ioo_subset_Icc_self)
  have hη_int : Integrable η := hη.continuous.integrable_of_hasCompactSupport hcpt
  have hmul_int : Integrable (fun x : ℝ ↦ x * deriv η x) :=
    (continuous_id.mul (hη.continuous_deriv (by simp))).integrable_of_hasCompactSupport
      hcpt.deriv.mul_left
  have hF : ContDiff ℝ 1 (fun x : ℝ ↦ x * η x) :=
    contDiff_id.mul (hη.of_le (by simp))
  have hFs : tsupport (fun x : ℝ ↦ x * η x) ⊆ Ioo a b :=
    tsupport_mul_subset_right.trans hηs
  have hderiv : ∀ x : ℝ, deriv (fun t : ℝ ↦ t * η t) x = η x + x * deriv η x := fun x ↦ by
    simpa [one_mul] using ((hasDerivAt_id x).fun_mul
      ((hη.differentiable (by simp)) x).hasDerivAt).deriv
  have hzero := integral_deriv_eq_zero_of_tsupport_subset_Ioo hab hF hFs
  simp_rw [hderiv] at hzero
  rw [integral_add hη_int hmul_int] at hzero
  linarith

/-- Second-order du Bois-Reymond lemma on $(a, b)$: if $\int f \psi'' = 0$ for all smooth $\psi$
compactly supported in $(a, b)$, then $f$ agrees a.e. on $(a, b)$ with an affine function. -/
private lemma exists_ae_eq_affine_Ioo_of_integral_iteratedDeriv_two_mul_eq_zero {a b : ℝ}
    {f : ℝ → ℝ} (hab : a < b) (hf : LocallyIntegrableOn f (Ioo a b) volume)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ ξ, f ξ * iteratedDeriv 2 ψ ξ = 0) :
    ∃ k₀ k₁ : ℝ, f =ᵐ[volume.restrict (Ioo a b)] fun ξ ↦ k₀ + k₁ * ξ := by
  have hint_pair : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
      Integrable (fun x ↦ f x * g x) := fun g hg hgc hgs ↦ by
    simpa [mul_comm] using
      (TestFunction.integrable_smul (Ω := ⟨Ioo a b, isOpen_Ioo⟩) ⟨g, hg, hgc, hgs⟩ hf)
  let β : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have hrOut : β.rOut = (b - a) / 4 := rfl
  set ρ : ℝ → ℝ := β.normed volume with hρ_def
  have hρ : ContDiff ℝ ∞ ρ := β.contDiff_normed
  have hρc : HasCompactSupport ρ := β.hasCompactSupport_normed
  have hρs : tsupport ρ ⊆ Ioo a b := by
    rw [hρ_def, β.tsupport_normed_eq, hrOut, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by linarith) (by linarith)
  have hρint : ∫ x, ρ x = 1 := β.integral_normed
  set k₁ : ℝ := -∫ x, f x * deriv ρ x
  have hf₁_loc : LocallyIntegrableOn (fun ξ ↦ f ξ - k₁ * ξ) (Ioo a b) volume :=
    hf.sub ((continuousOn_const.mul continuousOn_id).locallyIntegrableOn measurableSet_Ioo)
  have hkey : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo a b →
      ∫ ξ, deriv η ξ • (f ξ - k₁ * ξ) = 0 := by
    intro η hη hηs
    have hηc : HasCompactSupport η :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) (hηs.trans Ioo_subset_Icc_self)
    have hηi : Integrable η := hη.continuous.integrable_of_hasCompactSupport hηc
    have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
    set χ : ℝ → ℝ := fun x ↦ η x - (∫ t, η t) * ρ x with hχ_def
    have hχ : ContDiff ℝ ∞ χ := hη.sub (contDiff_const.mul hρ)
    have hχs : tsupport χ ⊆ Ioo a b :=
      (tsupport_sub _ _).trans (union_subset hηs (tsupport_mul_subset_right.trans hρs))
    have hχint : ∫ x, χ x = 0 := by
      simp only [hχ_def]
      rw [integral_sub hηi (hρi.const_mul _), integral_const_mul, hρint, mul_one, sub_self]
    obtain ⟨ψ, hψ, hψs, hψd⟩ := hχ.exists_contDiff_deriv_eq_of_integral_eq_zero hχs hχint
    have hψ2 : ∀ ξ, iteratedDeriv 2 ψ ξ = deriv η ξ - (∫ t, η t) * deriv ρ ξ := fun ξ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hψd]
      exact (((hη.differentiable (by simp)) ξ).hasDerivAt.sub
        (((hρ.differentiable (by simp)) ξ).hasDerivAt.const_mul (∫ t, η t))).deriv
    have h0 := h ψ hψ hψs
    simp_rw [hψ2, mul_sub, ← mul_assoc, mul_comm (f _) (∫ t, η t), mul_assoc] at h0
    have hint1 : Integrable (fun ξ ↦ f ξ * deriv η ξ) :=
      hint_pair (deriv η) ((contDiff_infty_iff_deriv.mp hη).2) hηc.deriv
        (tsupport_deriv_subset.trans hηs)
    have hint2 : Integrable (fun ξ ↦ f ξ * deriv ρ ξ) :=
      hint_pair (deriv ρ) ((contDiff_infty_iff_deriv.mp hρ).2) hρc.deriv
        (tsupport_deriv_subset.trans hρs)
    rw [integral_sub hint1 (hint2.const_mul _), integral_const_mul] at h0
    have hmul_int : Integrable (fun ξ ↦ k₁ * (ξ * deriv η ξ)) :=
      ((continuous_id.mul (hη.continuous_deriv (by simp))).integrable_of_hasCompactSupport
        hηc.deriv.mul_left).const_mul k₁
    have hrew : (fun ξ ↦ deriv η ξ • (f ξ - k₁ * ξ)) =
        fun ξ ↦ f ξ * deriv η ξ - k₁ * (ξ * deriv η ξ) := by ext ξ; simp [smul_eq_mul]; ring
    rw [hrew, integral_sub hint1 hmul_int, integral_const_mul,
      integral_mul_deriv_eq_neg_integral_of_tsupport_subset_Ioo hab hη hηs]
    dsimp only [k₁]
    linarith
  obtain ⟨k₀, hk₀⟩ := hf₁_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hkey
  refine ⟨k₀, k₁, ?_⟩
  filter_upwards [hk₀] with ξ hξ
  linarith

private lemma eqOn_of_ae_eq_of_tendsto_nhdsLT {U : Set ℝ} {f₁ f₂ : ℝ → ℝ} (hU : IsOpen U)
    (h₁ : ∀ ξ ∈ U, Tendsto f₁ (𝓝[<] ξ) (𝓝 (f₁ ξ)))
    (h₂ : ∀ ξ ∈ U, Tendsto f₂ (𝓝[<] ξ) (𝓝 (f₂ ξ)))
    (hae : f₁ =ᵐ[volume.restrict U] f₂) : EqOn f₁ f₂ U := by
  intro ξ hξ
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU ξ hξ
  have hfreq : ∃ᶠ x in 𝓝[<] ξ, f₁ x = f₂ x := by
    rw [frequently_iff]; intro V hV
    obtain ⟨a, ha, haV⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hV
    set b := max a (ξ - δ)
    have hbξ : b < ξ := max_lt ha (sub_lt_self ξ hδ)
    have hsub_U : Ioo b ξ ⊆ U := fun x hx ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hx.2], by linarith [le_max_right a (ξ - δ), hx.1]⟩
    have hnull : volume {x | ¬(x ∈ U → f₁ x = f₂ x)} = 0 :=
      ae_iff.mp ((ae_restrict_iff' hU.measurableSet).mp hae)
    by_contra hnone; push Not at hnone
    have hle : volume (Ioo b ξ) ≤ volume {x | ¬(x ∈ U → f₁ x = f₂ x)} :=
      measure_mono fun x hx h ↦
        hnone x (haV ⟨(le_max_left a (ξ - δ)).trans_lt hx.1, hx.2⟩) (h (hsub_U hx))
    rw [hnull] at hle
    exact (by simp [Real.volume_Ioo, hbξ] : (0 : ENNReal) < volume (Ioo b ξ)).not_ge hle
  by_contra hne
  obtain ⟨V₁, V₂, hV₁o, hV₂o, h1V₁, h2V₂, hdisj⟩ := t2_separation hne
  exact hfreq (by
    filter_upwards [(h₁ ξ hξ) (hV₁o.mem_nhds h1V₁), (h₂ ξ hξ) (hV₂o.mem_nhds h2V₂)]
      with x hx₁ hx₂ heq using hdisj.le_bot ⟨hx₁, heq ▸ hx₂⟩)

private lemma locallyIntegrableOn_const_mul {I : Set ℝ} {f : ℝ → ℝ} (hI : IsOpen I)
    (hf : LocallyIntegrableOn f I volume) (c : ℝ) :
    LocallyIntegrableOn (fun x ↦ c * f x) I volume := by
  rw [locallyIntegrableOn_iff hI.isLocallyClosed] at hf ⊢
  exact fun k hk hkc ↦ (hf k hk hkc).const_mul c

private lemma intervalIntegrable_of_locallyIntegrableOn {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpenInterval I) (hf : LocallyIntegrableOn f I volume) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) : IntervalIntegrable f volume a b := by
  have hi := (hf.mono_set (hI.ordConnected.uIcc_subset ha hb)).integrableOn_isCompact isCompact_uIcc
  rcases le_total a b with hle | hle
  · rw [uIcc_of_le hle] at hi
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle eNorm_ne_top).mpr hi
  · rw [uIcc_of_ge hle] at hi
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hle eNorm_ne_top).mpr hi).symm

private lemma absolutelyContinuousOnInterval_primitive_of_locallyIntegrableOn {I : Set ℝ}
    {f : ℝ → ℝ} (hI : IsOpenInterval I) (hf : LocallyIntegrableOn f I volume) {ξ₀ : ℝ}
    (hξ₀ : ξ₀ ∈ I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    AbsolutelyContinuousOnInterval (fun ξ ↦ ∫ s in ξ₀..ξ, f s) a b := by
  set α := min (min a b) ξ₀ with hα_def
  set β := max (max a b) ξ₀ with hβ_def
  have hα : α ∈ I := by
    rcases min_choice (min a b) ξ₀ with h1 | h1
    · rcases min_choice a b with h2 | h2
      · rw [hα_def, h1, h2]; exact ha
      · rw [hα_def, h1, h2]; exact hb
    · rw [hα_def, h1]; exact hξ₀
  have hβ : β ∈ I := by
    rcases max_choice (max a b) ξ₀ with h1 | h1
    · rcases max_choice a b with h2 | h2
      · rw [hβ_def, h1, h2]; exact ha
      · rw [hβ_def, h1, h2]; exact hb
    · rw [hβ_def, h1]; exact hξ₀
  have hint := intervalIntegrable_of_locallyIntegrableOn hI hf hα hβ
  have hαβ : α ≤ β := (min_le_right (min a b) ξ₀).trans (le_max_right (max a b) ξ₀)
  have hξ₀_mem : ξ₀ ∈ uIcc α β := by
    rw [uIcc_of_le hαβ]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hab_sub : uIcc a b ⊆ uIcc α β := by
    rw [uIcc_of_le hαβ]
    refine uIcc_subset_Icc
      ⟨(min_le_left (min a b) ξ₀).trans (min_le_left a b),
        (le_max_left a b).trans (le_max_left (max a b) ξ₀)⟩
      ⟨(min_le_left (min a b) ξ₀).trans (min_le_right a b),
        (le_max_right a b).trans (le_max_left (max a b) ξ₀)⟩
  exact (hint.absolutelyContinuousOnInterval_intervalIntegral hξ₀_mem).mono hab_sub

lemma exists_Icc_subset_of_isOpen {I : Set ℝ} (hI : IsOpen I) {ξ : ℝ} (hξ : ξ ∈ I) :
    ∃ r > 0, Icc (ξ - r) (ξ + r) ⊆ I := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI ξ hξ
  refine ⟨δ / 2, half_pos hδ, fun x hx ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩

private lemma continuousOn_of_forall_absolutelyContinuousOnInterval {I : Set ℝ} {F : ℝ → ℝ}
    (hI : IsOpen I) (hac : ∀ a ∈ I, ∀ b ∈ I, AbsolutelyContinuousOnInterval F a b) :
    ContinuousOn F I := by
  intro ξ hξ
  obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen hI hξ
  have hcont := (hac (ξ - r) (hsub ⟨le_rfl, by linarith⟩) (ξ + r)
    (hsub ⟨by linarith, le_rfl⟩)).continuousOn
  rw [uIcc_of_le (by linarith)] at hcont
  exact (hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

private lemma hasDerivAt_primitive_of_continuousAt {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpenInterval I) (hf : LocallyIntegrableOn f I volume) {ξ₀ ξ : ℝ}
    (hξ₀ : ξ₀ ∈ I) (hξ : ξ ∈ I) (hc : ContinuousAt f ξ) :
    HasDerivAt (fun x ↦ ∫ s in ξ₀..x, f s) (f ξ) ξ := by
  obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen hI.isOpen hξ
  have hmeas : StronglyMeasurableAtFilter f (𝓝 ξ) volume :=
    ⟨Icc (ξ - r) (ξ + r), Icc_mem_nhds (by linarith) (by linarith),
      ((hf.mono_set hsub).integrableOn_isCompact isCompact_Icc).aestronglyMeasurable⟩
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_locallyIntegrableOn hI hf hξ₀ hξ) hmeas hc

private lemma ae_mem_contLocus_of_isWaveProfile {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hφ : IsWaveProfile I φ) :
    ∀ᵐ ξ ∂volume.restrict I, ξ ∈ contLocus I φ := by
  rw [ae_restrict_iff' hI.measurableSet]
  filter_upwards [compl_mem_ae_iff.mpr (hφ.2.1.countable.measure_zero volume)] with ξ hξn hξI
  exact mem_contLocus_iff.mpr ⟨hξI, fun hj ↦ hξn (mem_jumpPoints_iff.mpr ⟨hξI, hj⟩)⟩

/-- Core global integral representation of a traveling-wave profile under $P \in C^0([0, 1])$ and
$g \in C^0([0, 1])$: there exist $\xi_0 \in I$ and $H : \mathbb{R} \to \mathbb{R}$ absolutely
continuous on compact subintervals of $I$ with $H' = -g(\varphi)$ on $I_*$ and
$P(\varphi(\xi)) = P(\varphi(\xi_0)) + \int_{\xi_0}^\xi (H(s) - c\varphi(s))\,ds$ for all
$\xi \in I$. -/
private theorem exists_global_flux_primitive_of_continuousOn {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContinuousOn P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) :
    ∃ ξ₀ ∈ I, ∃ H : ℝ → ℝ,
      (∀ a ∈ I, ∀ b ∈ I, AbsolutelyContinuousOnInterval H a b) ∧
      ContinuousOn H I ∧
      (∀ ξ ∈ contLocus I φ, HasDerivAt H (-g (φ ξ)) ξ) ∧
      (∀ ξ ∈ I, P (φ ξ) = P (φ ξ₀) + ∫ s in ξ₀..ξ, (H s - c * φ s)) := by
  have hI : IsOpenInterval I := htw.1
  have hφ : IsWaveProfile I φ := htw.2.1
  obtain ⟨ξ₀, hξ₀⟩ := hI.nonempty
  have hφ_loc : LocallyIntegrableOn φ I volume := hφ.locallyIntegrableOn hI.isOpen
  have hgφ_loc : LocallyIntegrableOn (g ∘ φ) I volume := hφ.locallyIntegrableOn_comp hI.isOpen hg
  have hPφ_loc : LocallyIntegrableOn (P ∘ φ) I volume := hφ.locallyIntegrableOn_comp hI.isOpen hP
  set G : ℝ → ℝ := fun ξ ↦ -∫ s in ξ₀..ξ, g (φ s) with hG_def
  have hG_ac : ∀ a ∈ I, ∀ b ∈ I, AbsolutelyContinuousOnInterval G a b := fun a ha b hb ↦
    (absolutelyContinuousOnInterval_primitive_of_locallyIntegrableOn hI hgφ_loc hξ₀ ha hb).neg
  have hG_cont : ContinuousOn G I :=
    continuousOn_of_forall_absolutelyContinuousOnInterval hI.isOpen hG_ac
  have hG_deriv : ∀ ξ ∈ contLocus I φ, HasDerivAt G (-g (φ ξ)) ξ := by
    intro ξ hξ
    have hξI := (mem_contLocus_iff.mp hξ).1
    have hcont_gφ : ContinuousAt (g ∘ φ) ξ :=
      (hg _ (hφ.1 ξ hξI)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
        ⟨(hφ.2.2.1 ξ hξ).tendsto,
          by filter_upwards [hI.isOpen.mem_nhds hξI] with x hx using hφ.1 x hx⟩
    exact (hasDerivAt_primitive_of_continuousAt hI hgφ_loc hξ₀ hξI hcont_gφ).neg
  have hGcφ_loc : LocallyIntegrableOn (fun s ↦ G s - c * φ s) I volume :=
    (hG_cont.locallyIntegrableOn hI.measurableSet).sub
      (locallyIntegrableOn_const_mul hI.isOpen hφ_loc c)
  set W : ℝ → ℝ := fun ξ ↦ ∫ s in ξ₀..ξ, (G s - c * φ s) with hW_def
  have hW_ac : ∀ a ∈ I, ∀ b ∈ I, AbsolutelyContinuousOnInterval W a b := fun a ha b hb ↦
    absolutelyContinuousOnInterval_primitive_of_locallyIntegrableOn hI hGcφ_loc hξ₀ ha hb
  have hW_cont : ContinuousOn W I :=
    continuousOn_of_forall_absolutelyContinuousOnInterval hI.isOpen hW_ac
  have hW_deriv : ∀ ξ ∈ contLocus I φ, HasDerivAt W (G ξ - c * φ ξ) ξ := by
    intro ξ hξ
    have hξI := (mem_contLocus_iff.mp hξ).1
    have hcW : ContinuousAt (fun s ↦ G s - c * φ s) ξ :=
      (hG_cont.continuousAt (hI.isOpen.mem_nhds hξI)).sub
        (continuousAt_const.mul (hφ.2.2.1 ξ hξ))
    exact hasDerivAt_primitive_of_continuousAt hI hGcφ_loc hξ₀ hξI hcW
  -- Local affine agreement on every nondegenerate open subinterval `(a, b) ⊆ I`
  have hlocal : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a < b →
      ∃ k₀ k₁ : ℝ, ∀ ξ ∈ Ioo a b, P (φ ξ) = W ξ + k₀ + k₁ * ξ := by
    intro a b ha hb hab
    have hsubIcc : Icc a b ⊆ I :=
      (uIcc_of_le hab.le) ▸ hI.ordConnected.uIcc_subset ha hb
    have hsubI : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans hsubIcc
    have hae_cont : ∀ᵐ ξ ∂volume, ξ ∈ uIoc a b → ξ ∈ contLocus I φ := by
      have hm := ae_mem_contLocus_of_isWaveProfile hI.isOpen hφ
      rw [ae_restrict_iff' hI.measurableSet] at hm
      filter_upwards [hm] with ξ hξ hmem
      have huIcc : ξ ∈ uIcc a b := uIoc_subset_uIcc hmem
      rw [uIcc_of_le hab.le] at huIcc
      exact hξ (hsubIcc huIcc)
    have hibp : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
        ∫ ξ, (P (φ ξ) - W ξ) * iteratedDeriv 2 ψ ξ = 0 := by
      intro ψ hψ hψs
      have hψc : HasCompactSupport ψ :=
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
      have hψI : tsupport ψ ⊆ I := hψs.trans hsubI
      have hψa : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).1.ne rfl
      have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).2.ne rfl
      have hdψa : deriv ψ a = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ (hψs (tsupport_deriv_subset h)).1.ne rfl
      have hdψb : deriv ψ b = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ (hψs (tsupport_deriv_subset h)).2.ne rfl
      have hdψ_ac : AbsolutelyContinuousOnInterval (deriv ψ) a b :=
        (((contDiff_infty_iff_deriv.mp hψ).2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn
          ).absolutelyContinuousOnInterval
      have hψ_ac : AbsolutelyContinuousOnInterval ψ a b :=
        ((hψ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn).absolutelyContinuousOnInterval
      have hW_int : ∫ ξ, W ξ * iteratedDeriv 2 ψ ξ =
          c * (∫ ξ, φ ξ * deriv ψ ξ) - ∫ ξ, g (φ ξ) * ψ ξ := by
        have h1 : ∫ ξ, W ξ * iteratedDeriv 2 ψ ξ = ∫ ξ in a..b, W ξ * deriv (deriv ψ) ξ := by
          have heq_fn : (fun ξ ↦ W ξ * iteratedDeriv 2 ψ ξ) =
              fun ξ ↦ W ξ * deriv (deriv ψ) ξ := by
            ext ξ; rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [heq_fn, intervalIntegral.integral_of_le hab.le]
          exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
            have hnot : ξ ∉ tsupport ψ := fun hm ↦ hξ ⟨(hψs hm).1, (hψs hm).2.le⟩
            rw [deriv_of_notMem_tsupport (fun h ↦ hnot (tsupport_deriv_subset h)), mul_zero]).symm
        rw [h1, (hW_ac a ha b hb).integral_mul_deriv_eq_deriv_mul hdψ_ac, hdψb, hdψa,
          mul_zero, mul_zero, sub_self, zero_sub]
        have hW_congr : ∫ ξ in a..b, deriv W ξ * deriv ψ ξ =
            ∫ ξ in a..b, (G ξ - c * φ ξ) * deriv ψ ξ :=
          intervalIntegral.integral_congr_ae <| by
            filter_upwards [hae_cont] with ξ hξ hm
            rw [(hW_deriv ξ (hξ hm)).deriv]
        have hint_Gdψ : IntervalIntegrable (fun ξ ↦ G ξ * deriv ψ ξ) volume a b :=
          ((hG_cont.mono (hI.ordConnected.uIcc_subset ha hb)).mul
            (hψ.continuous_deriv (by simp)).continuousOn).intervalIntegrable
        have hint_φdψ : IntervalIntegrable (fun ξ ↦ c * (φ ξ * deriv ψ ξ)) volume a b :=
          ((intervalIntegrable_of_locallyIntegrableOn hI hφ_loc ha hb).mul_continuousOn
            (hψ.continuous_deriv (by simp)).continuousOn).const_mul c
        have hsplit : (fun ξ ↦ (G ξ - c * φ ξ) * deriv ψ ξ) =
            fun ξ ↦ G ξ * deriv ψ ξ - c * (φ ξ * deriv ψ ξ) := by ext ξ; ring
        rw [hW_congr, hsplit, intervalIntegral.integral_sub hint_Gdψ hint_φdψ,
          intervalIntegral.integral_const_mul,
          (hG_ac a ha b hb).integral_mul_deriv_eq_deriv_mul hψ_ac, hψb, hψa,
          mul_zero, mul_zero, sub_self, zero_sub]
        have hG_congr : ∫ ξ in a..b, deriv G ξ * ψ ξ = ∫ ξ in a..b, (-g (φ ξ)) * ψ ξ :=
          intervalIntegral.integral_congr_ae <| by
            filter_upwards [hae_cont] with ξ hξ hm
            rw [(hG_deriv ξ (hξ hm)).deriv]
        rw [hG_congr]
        have hneg_g : (fun ξ ↦ -g (φ ξ) * ψ ξ) = fun ξ ↦ -(g (φ ξ) * ψ ξ) := by ext ξ; ring
        rw [hneg_g, intervalIntegral.integral_neg, neg_neg]
        have hφ_eq : ∫ ξ in a..b, φ ξ * deriv ψ ξ = ∫ ξ, φ ξ * deriv ψ ξ := by
          rw [intervalIntegral.integral_of_le hab.le]
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
            have hn : ξ ∉ tsupport (deriv ψ) := fun hm ↦
              hξ ⟨(hψs (tsupport_deriv_subset hm)).1, (hψs (tsupport_deriv_subset hm)).2.le⟩
            rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
        have hg_eq : ∫ ξ in a..b, g (φ ξ) * ψ ξ = ∫ ξ, g (φ ξ) * ψ ξ := by
          rw [intervalIntegral.integral_of_le hab.le]
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
            rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hξ ⟨(hψs hm).1, (hψs hm).2.le⟩, mul_zero]
        rw [hφ_eq, hg_eq]; ring
      let Tψ : 𝓓(⟨I, hI.isOpen⟩, ℝ) := ⟨iteratedDeriv 2 ψ,
        by
          have heq : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
            ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [heq]; exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hψ).2).2,
        by
          have heq : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
            ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [heq]; exact hψc.deriv.deriv,
        by
          have heq : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
            ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [heq]; exact tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hψI)⟩
      have hiP : Integrable (fun ξ ↦ P (φ ξ) * iteratedDeriv 2 ψ ξ) := by
        simpa [Tψ, mul_comm] using Tψ.integrable_smul hPφ_loc
      have hiW : Integrable (fun ξ ↦ W ξ * iteratedDeriv 2 ψ ξ) := by
        simpa [Tψ, mul_comm] using
          Tψ.integrable_smul (hW_cont.locallyIntegrableOn hI.measurableSet)
      have hsub_fn : (fun ξ ↦ (P (φ ξ) - W ξ) * iteratedDeriv 2 ψ ξ) =
          fun ξ ↦ P (φ ξ) * iteratedDeriv 2 ψ ξ - W ξ * iteratedDeriv 2 ψ ξ := by
        ext ξ; ring
      rw [hsub_fn, integral_sub hiP hiW, htw.2.2 ψ hψ hψc hψI, hW_int, sub_self]
    have hdiff_loc : LocallyIntegrableOn (fun ξ ↦ P (φ ξ) - W ξ) (Ioo a b) volume :=
      (hPφ_loc.mono_set hsubI).sub ((hW_cont.mono hsubI).locallyIntegrableOn measurableSet_Ioo)
    obtain ⟨k₀, k₁, hae_aff⟩ :=
      exists_ae_eq_affine_Ioo_of_integral_iteratedDeriv_two_mul_eq_zero hab hdiff_loc hibp
    have hae_eq : (P ∘ φ) =ᵐ[volume.restrict (Ioo a b)] fun ξ ↦ W ξ + k₀ + k₁ * ξ := by
      filter_upwards [hae_aff] with ξ hξ
      change P (φ ξ) = W ξ + k₀ + k₁ * ξ
      linarith
    have hleft_Pφ : ∀ ξ ∈ Ioo a b, Tendsto (P ∘ φ) (𝓝[<] ξ) (𝓝 (P (φ ξ))) := by
      intro ξ hξ
      have hξI := hsubI hξ
      exact (hP _ (hφ.1 ξ hξI)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
        ⟨hφ.2.2.2 ξ hξI, by
          filter_upwards [nhdsWithin_le_nhds (hI.isOpen.mem_nhds hξI)] with x hx using hφ.1 x hx⟩
    have hleft_rhs : ∀ ξ ∈ Ioo a b,
        Tendsto (fun x ↦ W x + k₀ + k₁ * x) (𝓝[<] ξ) (𝓝 (W ξ + k₀ + k₁ * ξ)) := by
      intro ξ hξ
      exact (((hW_cont.continuousAt (hI.isOpen.mem_nhds (hsubI hξ))).add continuousAt_const).add
        (continuousAt_const.mul continuousAt_id)).tendsto.mono_left nhdsWithin_le_nhds
    have heqOn := eqOn_of_ae_eq_of_tendsto_nhdsLT isOpen_Ioo hleft_Pφ hleft_rhs hae_eq
    exact ⟨k₀, k₁, fun ξ hξ ↦ heqOn hξ⟩
  -- Patch local affine constants globally across `I` via a neighborhood of `ξ₀`
  obtain ⟨r₀, hr₀, hsub₀⟩ := exists_Icc_subset_of_isOpen hI.isOpen hξ₀
  obtain ⟨k₀, k₁, hk₀⟩ := hlocal (hsub₀ ⟨le_rfl, by linarith⟩) (hsub₀ ⟨by linarith, le_rfl⟩)
    (by linarith)
  have hglobal : ∀ ξ ∈ I, P (φ ξ) = W ξ + k₀ + k₁ * ξ := by
    intro ξ hξ
    have hminI : min ξ₀ ξ ∈ I := by
      rcases min_choice ξ₀ ξ with h | h
      · rw [h]; exact hξ₀
      · rw [h]; exact hξ
    have hmaxI : max ξ₀ ξ ∈ I := by
      rcases max_choice ξ₀ ξ with h | h
      · rw [h]; exact hξ₀
      · rw [h]; exact hξ
    obtain ⟨r₁, hr₁, hsub₁⟩ := exists_Icc_subset_of_isOpen hI.isOpen hminI
    obtain ⟨r₂, hr₂, hsub₂⟩ := exists_Icc_subset_of_isOpen hI.isOpen hmaxI
    have ha : min ξ₀ ξ - r₁ ∈ I := hsub₁ ⟨le_rfl, by linarith⟩
    have hb : max ξ₀ ξ + r₂ ∈ I := hsub₂ ⟨by linarith, le_rfl⟩
    have hab : min ξ₀ ξ - r₁ < max ξ₀ ξ + r₂ := by linarith [min_le_max (a := ξ₀) (b := ξ)]
    obtain ⟨k₀', k₁', hk'⟩ := hlocal ha hb hab
    let ε := min (r₀ / 2) (r₂ / 2)
    have hε : 0 < ε := lt_min (half_pos hr₀) (half_pos hr₂)
    have hε₀ : ε ≤ r₀ / 2 := min_le_left _ _
    have hε₂ : ε ≤ r₂ / 2 := min_le_right _ _
    have hmin_le₀ : min ξ₀ ξ ≤ ξ₀ := min_le_left ξ₀ ξ
    have hmax_ge₀ : ξ₀ ≤ max ξ₀ ξ := le_max_left ξ₀ ξ
    have hmin_le : min ξ₀ ξ ≤ ξ := min_le_right ξ₀ ξ
    have hmax_ge : ξ ≤ max ξ₀ ξ := le_max_right ξ₀ ξ
    have heq0 := (hk₀ ξ₀ ⟨by linarith, by linarith⟩).symm.trans (hk' ξ₀ ⟨by linarith, by linarith⟩)
    have heq1 := (hk₀ (ξ₀ + ε) ⟨by linarith, by linarith⟩).symm.trans
      (hk' (ξ₀ + ε) ⟨by linarith, by linarith⟩)
    have hk₁_eq : k₁' = k₁ := by
      have hdiff : (k₁' - k₁) * ε = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hε.ne')
    rw [hk₁_eq] at heq0 hk'
    have hk₀_eq : k₀' = k₀ := by linarith
    rw [hk₀_eq] at hk'
    exact hk' ξ ⟨by linarith, by linarith⟩
  have hW₀ : W ξ₀ = 0 := by simp [hW_def]
  have hk₀_val : k₀ = P (φ ξ₀) - k₁ * ξ₀ := by
    have h := hglobal ξ₀ hξ₀
    rw [hW₀] at h
    linarith
  set H : ℝ → ℝ := fun ξ ↦ G ξ + k₁ with hH_def
  have hH_ac : ∀ a ∈ I, ∀ b ∈ I, AbsolutelyContinuousOnInterval H a b := fun a ha b hb ↦
    (hG_ac a ha b hb).add (contDiffOn_const (c := k₁)).absolutelyContinuousOnInterval
  have hH_cont : ContinuousOn H I := hG_cont.add continuousOn_const
  have hH_deriv : ∀ ξ ∈ contLocus I φ, HasDerivAt H (-g (φ ξ)) ξ := fun ξ hξ ↦
    (hG_deriv ξ hξ).add_const k₁
  refine ⟨ξ₀, hξ₀, H, hH_ac, hH_cont, hH_deriv, fun ξ hξ ↦ ?_⟩
  have hrew : (fun s ↦ H s - c * φ s) = fun s ↦ (G s - c * φ s) + k₁ := by
    ext s; simp [hH_def]; ring
  rw [hrew, intervalIntegral.integral_add
    (intervalIntegrable_of_locallyIntegrableOn hI hGcφ_loc hξ₀ hξ)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
    hglobal ξ hξ, hk₀_val]
  simp only [hW_def]
  ring

/-- Under $P \in C^2([0, 1])$ and $g \in C^0([0, 1])$, $P \circ \varphi$ is absolutely continuous
on every compact subinterval $[a, b] \subseteq I$. -/
theorem IsTravelingWave.absolutelyContinuousOnInterval_potential_comp {P g : ℝ → ℝ} {I : Set ℝ}
    {c : ℝ} {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    AbsolutelyContinuousOnInterval (P ∘ φ) a b := by
  obtain ⟨ξ₀, hξ₀, H, _, hH_cont, _, hrep⟩ :=
    exists_global_flux_primitive_of_continuousOn hP.continuousOn hg htw
  have hloc : LocallyIntegrableOn (fun s ↦ H s - c * φ s) I volume :=
    (hH_cont.locallyIntegrableOn htw.1.measurableSet).sub
      (locallyIntegrableOn_const_mul htw.1.isOpen (htw.2.1.locallyIntegrableOn htw.1.isOpen) c)
  have hac := ((contDiffOn_const (c := P (φ ξ₀))).absolutelyContinuousOnInterval (a := a)
    (b := b)).add
    (absolutelyContinuousOnInterval_primitive_of_locallyIntegrableOn htw.1 hloc hξ₀ ha hb)
  exact hac.congr fun ξ hξ ↦ (hrep ξ (htw.1.ordConnected.uIcc_subset ha hb hξ)).symm

/-- Convenience wrapper under `IsConditionR P g`: $P \circ \varphi$ is absolutely continuous on
compact subintervals of $I$. -/
theorem IsTravelingWave.absolutelyContinuousOnInterval_potential_comp_of_isConditionR
    {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ} (hR : IsConditionR P g)
    (htw : IsTravelingWave P g I c φ) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    AbsolutelyContinuousOnInterval (P ∘ φ) a b :=
  htw.absolutelyContinuousOnInterval_potential_comp hR.1 hR.2.1 ha hb

/-- Under $P \in C^2([0, 1])$ and $g \in C^0([0, 1])$, $P \circ \varphi$ is continuous on $I$. -/
theorem IsTravelingWave.continuousOn_potential_comp {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) :
    ContinuousOn (P ∘ φ) I :=
  continuousOn_of_forall_absolutelyContinuousOnInterval htw.1.isOpen fun _ ha _ hb ↦
    htw.absolutelyContinuousOnInterval_potential_comp hP hg ha hb

/-- Convenience wrapper under `IsConditionR P g`: $P \circ \varphi$ is continuous on $I$. -/
theorem IsTravelingWave.continuousOn_potential_comp_of_isConditionR {P g : ℝ → ℝ} {I : Set ℝ}
    {c : ℝ} {φ : ℝ → ℝ} (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ) :
    ContinuousOn (P ∘ φ) I :=
  htw.continuousOn_potential_comp hR.1 hR.2.1

/-- Under $P \in C^2([0, 1])$ and $g \in C^0([0, 1])$, $P \circ \varphi$ is $C^1$ on the
continuity locus $I_*$. -/
theorem IsTravelingWave.contDiffOn_potential_comp_contLocus {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) :
    ContDiffOn ℝ 1 (P ∘ φ) (contLocus I φ) := by
  obtain ⟨ξ₀, hξ₀, H, _, hH_cont, _, hrep⟩ :=
    exists_global_flux_primitive_of_continuousOn hP.continuousOn hg htw
  have hloc : LocallyIntegrableOn (fun s ↦ H s - c * φ s) I volume :=
    (hH_cont.locallyIntegrableOn htw.1.measurableSet).sub
      (locallyIntegrableOn_const_mul htw.1.isOpen (htw.2.1.locallyIntegrableOn htw.1.isOpen) c)
  have hopen := htw.2.1.isOpen_contLocus htw.1.isOpen
  have hhd : ∀ ξ ∈ contLocus I φ, HasDerivAt (P ∘ φ) (H ξ - c * φ ξ) ξ := by
    intro ξ hξ
    have hξI := (mem_contLocus_iff.mp hξ).1
    have hc_int : ContinuousAt (fun s ↦ H s - c * φ s) ξ :=
      (hH_cont.continuousAt (htw.1.isOpen.mem_nhds hξI)).sub
        (continuousAt_const.mul (htw.2.1.2.2.1 ξ hξ))
    have hprim := (hasDerivAt_primitive_of_continuousAt htw.1 hloc hξ₀ hξI hc_int).const_add
      (P (φ ξ₀))
    exact hprim.congr_of_eventuallyEq <| by
      filter_upwards [htw.1.isOpen.mem_nhds hξI] with x hx using hrep x hx
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
  refine ⟨fun ξ hξ ↦ (hhd ξ hξ).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  have hcont_rhs : ContinuousOn (fun ξ ↦ H ξ - c * φ ξ) (contLocus I φ) :=
    (hH_cont.mono fun _ h ↦ (mem_contLocus_iff.mp h).1).sub
      (continuousOn_const.mul htw.2.1.continuousOn_contLocus)
  exact hcont_rhs.congr fun ξ hξ ↦ (hhd ξ hξ).deriv

/-- Convenience wrapper under `IsConditionR P g`: $P \circ \varphi \in C^1(I_*)$. -/
theorem IsTravelingWave.contDiffOn_potential_comp_contLocus_of_isConditionR {P g : ℝ → ℝ}
    {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ} (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ) :
    ContDiffOn ℝ 1 (P ∘ φ) (contLocus I φ) :=
  htw.contDiffOn_potential_comp_contLocus hR.1 hR.2.1

/-- Under $P \in C^2([0, 1])$ and $g \in C^0([0, 1])$, $P(\varphi)' + c\varphi$ extends across
$I_s$ to a function $H$ on $I$ that is continuous on $I$, absolutely continuous on compact
subintervals of $I$, and satisfies $H'(\xi) = -g(\varphi(\xi))$ at every $\xi \in I_*$. -/
theorem IsTravelingWave.exists_continuousOn_flux_add_convection {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) :
    ∃ H : ℝ → ℝ, ContinuousOn H I ∧
      (∀ a ∈ I, ∀ b ∈ I, AbsolutelyContinuousOnInterval H a b) ∧
      EqOn H (fun ξ ↦ deriv (P ∘ φ) ξ + c * φ ξ) (contLocus I φ) ∧
      (∀ ξ ∈ contLocus I φ, HasDerivAt H (-g (φ ξ)) ξ) := by
  obtain ⟨ξ₀, hξ₀, H, hH_ac, hH_cont, hH_deriv, hrep⟩ :=
    exists_global_flux_primitive_of_continuousOn hP.continuousOn hg htw
  have hloc : LocallyIntegrableOn (fun s ↦ H s - c * φ s) I volume :=
    (hH_cont.locallyIntegrableOn htw.1.measurableSet).sub
      (locallyIntegrableOn_const_mul htw.1.isOpen (htw.2.1.locallyIntegrableOn htw.1.isOpen) c)
  refine ⟨H, hH_cont, hH_ac, fun ξ hξ ↦ ?_, hH_deriv⟩
  have hξI := (mem_contLocus_iff.mp hξ).1
  have hc_int : ContinuousAt (fun s ↦ H s - c * φ s) ξ :=
    (hH_cont.continuousAt (htw.1.isOpen.mem_nhds hξI)).sub
      (continuousAt_const.mul (htw.2.1.2.2.1 ξ hξ))
  have hprim : HasDerivAt (P ∘ φ) (H ξ - c * φ ξ) ξ :=
    ((hasDerivAt_primitive_of_continuousAt htw.1 hloc hξ₀ hξI hc_int).const_add
      (P (φ ξ₀))).congr_of_eventuallyEq <| by
      filter_upwards [htw.1.isOpen.mem_nhds hξI] with x hx using hrep x hx
  dsimp only
  rw [hprim.deriv]
  ring

/-- Convenience wrapper under `IsConditionR P g` for the continuous extension of
$P(\varphi)' + c\varphi$ across $I_s$. -/
theorem IsTravelingWave.exists_continuousOn_flux_add_convection_of_isConditionR {P g : ℝ → ℝ}
    {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ} (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ) :
    ∃ H : ℝ → ℝ, ContinuousOn H I ∧
      (∀ a ∈ I, ∀ b ∈ I, AbsolutelyContinuousOnInterval H a b) ∧
      EqOn H (fun ξ ↦ deriv (P ∘ φ) ξ + c * φ ξ) (contLocus I φ) ∧
      (∀ ξ ∈ contLocus I φ, HasDerivAt H (-g (φ ξ)) ξ) :=
  htw.exists_continuousOn_flux_add_convection hR.1 hR.2.1

/-! ### 2. Positive Possibly-Degenerate Diffusivity and Rankine–Hugoniot Jump Conditions -/

private lemma leftLim_mem_Icc_of_isTravelingWave {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (htw : IsTravelingWave P g I c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints I φ) :
    leftLim φ ξ_s ∈ Icc 0 1 := by
  have hξI := (mem_jumpPoints_iff.mp hξ_s).1
  rw [htw.2.1.leftLim_eq_self hξI]
  exact htw.2.1.1 ξ_s hξI

private lemma rightLim_mem_Icc_of_isTravelingWave {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (htw : IsTravelingWave P g I c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints I φ) :
    rightLim φ ξ_s ∈ Icc 0 1 := by
  obtain ⟨hξI, hjp⟩ := mem_jumpPoints_iff.mp hξ_s
  refine isClosed_Icc.mem_of_tendsto (tendsto_rightLim_of_isJumpPoint hjp) ?_
  filter_upwards [nhdsWithin_le_nhds (htw.1.isOpen.mem_nhds hξI)] with x hx using htw.2.1.1 x hx

/-- At every jump point $\xi_s \in I_s$, the potential is continuous across the jump:
$P(\varphi(\xi_s^+)) = P(\varphi(\xi_s^-))$. -/
theorem IsTravelingWave.potential_rightLim_eq_leftLim {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints I φ) :
    P (rightLim φ ξ_s) = P (leftLim φ ξ_s) := by
  obtain ⟨hξI, hjp⟩ := mem_jumpPoints_iff.mp hξ_s
  have hcPφ : ContinuousAt (P ∘ φ) ξ_s :=
    (htw.continuousOn_potential_comp hP hg).continuousAt (htw.1.isOpen.mem_nhds hξI)
  have hl_Icc := leftLim_mem_Icc_of_isTravelingWave htw hξ_s
  have hr_Icc := rightLim_mem_Icc_of_isTravelingWave htw hξ_s
  have htL : Tendsto (P ∘ φ) (𝓝[<] ξ_s) (𝓝 (P (leftLim φ ξ_s))) :=
    (hP.continuousOn _ hl_Icc).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_leftLim_of_isJumpPoint hjp, by
        filter_upwards [nhdsWithin_le_nhds (htw.1.isOpen.mem_nhds hξI)] with x hx
        exact htw.2.1.1 x hx⟩
  have htR : Tendsto (P ∘ φ) (𝓝[>] ξ_s) (𝓝 (P (rightLim φ ξ_s))) :=
    (hP.continuousOn _ hr_Icc).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_rightLim_of_isJumpPoint hjp, by
        filter_upwards [nhdsWithin_le_nhds (htw.1.isOpen.mem_nhds hξI)] with x hx
        exact htw.2.1.1 x hx⟩
  have h1 : P (leftLim φ ξ_s) = P (φ ξ_s) :=
    tendsto_nhds_unique htL (hcPφ.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : P (rightLim φ ξ_s) = P (φ ξ_s) :=
    tendsto_nhds_unique htR (hcPφ.tendsto.mono_left nhdsWithin_le_nhds)
  exact h2.trans h1.symm

/-- At every jump point $\xi_s \in I_s$, the jump bracket $[P(\varphi)(\xi_s)]$ vanishes. -/
theorem IsTravelingWave.jumpBracket_potential_comp_eq_zero {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints I φ) :
    jumpBracket (P ∘ φ) ξ_s = 0 := by
  have hξI := (mem_jumpPoints_iff.mp hξ_s).1
  have hcPφ : ContinuousAt (P ∘ φ) ξ_s :=
    (htw.continuousOn_potential_comp hP hg).continuousAt (htw.1.isOpen.mem_nhds hξI)
  rw [jumpBracket_apply,
    rightLim_eq_of_tendsto (hcPφ.tendsto.mono_left nhdsWithin_le_nhds),
    leftLim_eq_of_tendsto (hcPφ.tendsto.mono_left nhdsWithin_le_nhds), sub_self]

/-- Equal-area diffusivity integral across any jump point $\xi_s \in I_s$:
$\int_{\varphi(\xi_s^-)}^{\varphi(\xi_s^+)} D(s)\,ds = 0$. -/
theorem IsTravelingWave.integral_diffusivity_jump_eq_zero {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints I φ) :
    ∫ s in leftLim φ ξ_s..rightLim φ ξ_s, diffusivity P s = 0 := by
  rw [integral_diffusivity_eq_sub hP
    (leftLim_mem_Icc_of_isTravelingWave htw hξ_s)
    (rightLim_mem_Icc_of_isTravelingWave htw hξ_s),
    htw.potential_rightLim_eq_leftLim hP hg hξ_s, sub_self]

/-- If $P \in C^2([0, 1])$ and $D > 0$ almost everywhere on $(0, 1)$, then $P$ is strictly
increasing on $[0, 1]$. -/
theorem strictMonoOn_potential_of_ae_diffusivity_pos {P : ℝ → ℝ}
    (hP : ContDiffOn ℝ 2 P (Icc 0 1))
    (hpos : ∀ᵐ u ∂volume.restrict (Ioo 0 1), 0 < diffusivity P u) :
    StrictMonoOn P (Icc 0 1) := by
  intro u hu v hv huv
  have hsub_eq := integral_diffusivity_eq_sub hP hu hv
  have hIoo_sub : Ioo u v ⊆ Ioo 0 1 := fun s hs ↦ ⟨hu.1.trans_lt hs.1, hs.2.trans_le hv.2⟩
  have hpos_uv : ∀ᵐ s ∂volume.restrict (Ioo u v), 0 < diffusivity P s :=
    ae_restrict_of_ae_restrict_of_subset hIoo_sub hpos
  have hint : IntegrableOn (diffusivity P) (Ioo u v) volume :=
    ((continuousOn_diffusivity hP).integrableOn_Icc).mono_set
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc hu.1 hv.2))
  have hsupp_pos : 0 < volume (Function.support (diffusivity P) ∩ Ioo u v) := by
    have hvol_pos : (0 : ENNReal) < volume (Ioo u v) := by simp [Real.volume_Ioo, huv]
    have hnull : volume (Ioo u v \ Function.support (diffusivity P)) = 0 := by
      have hp' := (ae_restrict_iff' measurableSet_Ioo).mp hpos_uv
      have hsub_null : Ioo u v \ Function.support (diffusivity P) ⊆
          {s | ¬(s ∈ Ioo u v → 0 < diffusivity P s)} := by
        intro s hs himp
        rw [Set.mem_sdiff, Function.mem_support, not_not] at hs
        exact (himp hs.1).ne' hs.2
      exact measure_mono_null hsub_null (ae_iff.mp hp')
    have hcov : Ioo u v ⊆ (Function.support (diffusivity P) ∩ Ioo u v) ∪
        (Ioo u v \ Function.support (diffusivity P)) := fun s hs ↦ by
      by_cases h0 : diffusivity P s = 0
      · exact Or.inr ⟨hs, fun hmem ↦ hmem h0⟩
      · exact Or.inl ⟨h0, hs⟩
    have hle : volume (Ioo u v) ≤ volume (Function.support (diffusivity P) ∩ Ioo u v) +
        volume (Ioo u v \ Function.support (diffusivity P)) :=
      (measure_mono hcov).trans (measure_union_le _ _)
    rw [hnull, add_zero] at hle
    exact hvol_pos.trans_le hle
  have hint_pos : 0 < ∫ s in Ioo u v, diffusivity P s :=
    (setIntegral_pos_iff_support_of_nonneg_ae (hpos_uv.mono fun _ h ↦ h.le) hint).mpr hsupp_pos
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv.le,
    hsub_eq] at hint_pos
  linarith

/-- If $P \in C^2([0, 1])$, $g \in C^0([0, 1])$, and $D > 0$ almost everywhere on $(0, 1)$, then
no shock traveling-wave solution exists on $I$. -/
theorem not_isShockTravelingWave_of_ae_diffusivity_pos {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hpos : ∀ᵐ u ∂volume.restrict (Ioo 0 1), 0 < diffusivity P u) :
    ¬ IsShockTravelingWave P g I c φ := by
  intro hshock
  obtain ⟨htw, ξ_s, hξ_s⟩ := isShockTravelingWave_iff_nonempty_jumpPoints.mp hshock
  have hsm := strictMonoOn_potential_of_ae_diffusivity_pos hP hpos
  have heq := hsm.injOn (rightLim_mem_Icc_of_isTravelingWave htw hξ_s)
    (leftLim_mem_Icc_of_isTravelingWave htw hξ_s)
    (htw.potential_rightLim_eq_leftLim hP hg hξ_s)
  exact leftLim_ne_rightLim_of_isJumpPoint (mem_jumpPoints_iff.mp hξ_s).2 heq.symm

private lemma eventually_mem_contLocus_nhdsNE {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I)
    (hφ : IsWaveProfile I φ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ I) :
    ∀ᶠ x in 𝓝[≠] ξ₀, x ∈ contLocus I φ := by
  have hclosed : IsClosed (jumpPoints I φ \ {ξ₀}) := (hφ.2.1.sdiff).isClosed
  have hcompl : (jumpPoints I φ \ {ξ₀})ᶜ ∈ 𝓝 ξ₀ :=
    hclosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  filter_upwards [nhdsWithin_le_nhds (hI.mem_nhds hξ₀), nhdsWithin_le_nhds hcompl,
    self_mem_nhdsWithin] with x hxI hxnot hne
  refine mem_contLocus_iff.mpr ⟨hxI, fun hj ↦ hxnot ⟨mem_jumpPoints_iff.mpr ⟨hxI, hj⟩, hne⟩⟩

/-- At every jump point $\xi_s \in I_s$, the left-hand limit of $(P \circ \varphi)'$ exists and is
finite. -/
theorem IsTravelingWave.tendsto_deriv_potential_comp_nhdsLT {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints I φ) :
    Tendsto (deriv (P ∘ φ)) (𝓝[<] ξ_s) (𝓝 (leftLim (deriv (P ∘ φ)) ξ_s)) := by
  obtain ⟨hξI, hjp⟩ := mem_jumpPoints_iff.mp hξ_s
  obtain ⟨H, hH_cont, _, hH_eq, _⟩ := htw.exists_continuousOn_flux_add_convection hP hg
  have hev : deriv (P ∘ φ) =ᶠ[𝓝[<] ξ_s] fun x ↦ H x - c * φ x := by
    filter_upwards [(eventually_mem_contLocus_nhdsNE htw.1.isOpen htw.2.1 hξI).filter_mono
      (nhdsWithin_mono ξ_s fun _ hx ↦ ne_of_lt hx)] with x hx
    have h := hH_eq hx
    dsimp only at h ⊢
    linarith
  have ht : Tendsto (deriv (P ∘ φ)) (𝓝[<] ξ_s) (𝓝 (H ξ_s - c * leftLim φ ξ_s)) :=
    (((hH_cont.continuousAt (htw.1.isOpen.mem_nhds hξI)).tendsto.mono_left nhdsWithin_le_nhds).sub
      ((tendsto_const_nhds (x := c)).mul (tendsto_leftLim_of_isJumpPoint hjp))).congr' hev.symm
  rwa [leftLim_eq_of_tendsto ht]

/-- At every jump point $\xi_s \in I_s$, the right-hand limit of $(P \circ \varphi)'$ exists and is
finite. -/
theorem IsTravelingWave.tendsto_deriv_potential_comp_nhdsGT {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints I φ) :
    Tendsto (deriv (P ∘ φ)) (𝓝[>] ξ_s) (𝓝 (rightLim (deriv (P ∘ φ)) ξ_s)) := by
  obtain ⟨hξI, hjp⟩ := mem_jumpPoints_iff.mp hξ_s
  obtain ⟨H, hH_cont, _, hH_eq, _⟩ := htw.exists_continuousOn_flux_add_convection hP hg
  have hev : deriv (P ∘ φ) =ᶠ[𝓝[>] ξ_s] fun x ↦ H x - c * φ x := by
    filter_upwards [(eventually_mem_contLocus_nhdsNE htw.1.isOpen htw.2.1 hξI).filter_mono
      (nhdsWithin_mono ξ_s fun _ hx ↦ ne_of_gt hx)] with x hx
    have h := hH_eq hx
    dsimp only at h ⊢
    linarith
  have ht : Tendsto (deriv (P ∘ φ)) (𝓝[>] ξ_s) (𝓝 (H ξ_s - c * rightLim φ ξ_s)) :=
    (((hH_cont.continuousAt (htw.1.isOpen.mem_nhds hξI)).tendsto.mono_left nhdsWithin_le_nhds).sub
      ((tendsto_const_nhds (x := c)).mul (tendsto_rightLim_of_isJumpPoint hjp))).congr' hev.symm
  rwa [rightLim_eq_of_tendsto ht]

/-- Flux–convection Rankine–Hugoniot balance at any jump point $\xi_s \in I_s$:
$(P \circ \varphi)'(\xi_s^-) + c\,\varphi(\xi_s^-) =
(P \circ \varphi)'(\xi_s^+) + c\,\varphi(\xi_s^+)$. -/
theorem IsTravelingWave.leftLim_flux_add_convection_eq_rightLim {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints I φ) :
    leftLim (deriv (P ∘ φ)) ξ_s + c * leftLim φ ξ_s =
      rightLim (deriv (P ∘ φ)) ξ_s + c * rightLim φ ξ_s := by
  obtain ⟨hξI, hjp⟩ := mem_jumpPoints_iff.mp hξ_s
  obtain ⟨H, hH_cont, _, hH_eq, _⟩ := htw.exists_continuousOn_flux_add_convection hP hg
  have hevL : (fun x ↦ deriv (P ∘ φ) x + c * φ x) =ᶠ[𝓝[<] ξ_s] H := by
    filter_upwards [(eventually_mem_contLocus_nhdsNE htw.1.isOpen htw.2.1 hξI).filter_mono
      (nhdsWithin_mono ξ_s fun _ hx ↦ ne_of_lt hx)] with x hx using (hH_eq hx).symm
  have hevR : (fun x ↦ deriv (P ∘ φ) x + c * φ x) =ᶠ[𝓝[>] ξ_s] H := by
    filter_upwards [(eventually_mem_contLocus_nhdsNE htw.1.isOpen htw.2.1 hξI).filter_mono
      (nhdsWithin_mono ξ_s fun _ hx ↦ ne_of_gt hx)] with x hx using (hH_eq hx).symm
  have htL : Tendsto (fun x ↦ deriv (P ∘ φ) x + c * φ x) (𝓝[<] ξ_s)
      (𝓝 (leftLim (deriv (P ∘ φ)) ξ_s + c * leftLim φ ξ_s)) :=
    (htw.tendsto_deriv_potential_comp_nhdsLT hP hg hξ_s).add
      ((tendsto_const_nhds (x := c)).mul (tendsto_leftLim_of_isJumpPoint hjp))
  have htR : Tendsto (fun x ↦ deriv (P ∘ φ) x + c * φ x) (𝓝[>] ξ_s)
      (𝓝 (rightLim (deriv (P ∘ φ)) ξ_s + c * rightLim φ ξ_s)) :=
    (htw.tendsto_deriv_potential_comp_nhdsGT hP hg hξ_s).add
      ((tendsto_const_nhds (x := c)).mul (tendsto_rightLim_of_isJumpPoint hjp))
  have hHL : leftLim (deriv (P ∘ φ)) ξ_s + c * leftLim φ ξ_s = H ξ_s :=
    tendsto_nhds_unique htL (((hH_cont.continuousAt
      (htw.1.isOpen.mem_nhds hξI)).tendsto.mono_left nhdsWithin_le_nhds).congr' hevL.symm)
  have hHR : rightLim (deriv (P ∘ φ)) ξ_s + c * rightLim φ ξ_s = H ξ_s :=
    tendsto_nhds_unique htR (((hH_cont.continuousAt
      (htw.1.isOpen.mem_nhds hξI)).tendsto.mono_left nhdsWithin_le_nhds).congr' hevR.symm)
  exact hHL.trans hHR.symm

/-- Jump-bracket form of the flux–convection Rankine–Hugoniot condition at $\xi_s \in I_s$:
$[(P \circ \varphi)' + c\varphi](\xi_s) = 0$. -/
theorem IsTravelingWave.jumpBracket_flux_add_convection_eq_zero {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints I φ) :
    jumpBracket (fun ξ ↦ deriv (P ∘ φ) ξ + c * φ ξ) ξ_s = 0 := by
  have hjp := (mem_jumpPoints_iff.mp hξ_s).2
  have htL : Tendsto (fun x ↦ deriv (P ∘ φ) x + c * φ x) (𝓝[<] ξ_s)
      (𝓝 (leftLim (deriv (P ∘ φ)) ξ_s + c * leftLim φ ξ_s)) :=
    (htw.tendsto_deriv_potential_comp_nhdsLT hP hg hξ_s).add
      ((tendsto_const_nhds (x := c)).mul (tendsto_leftLim_of_isJumpPoint hjp))
  have htR : Tendsto (fun x ↦ deriv (P ∘ φ) x + c * φ x) (𝓝[>] ξ_s)
      (𝓝 (rightLim (deriv (P ∘ φ)) ξ_s + c * rightLim φ ξ_s)) :=
    (htw.tendsto_deriv_potential_comp_nhdsGT hP hg hξ_s).add
      ((tendsto_const_nhds (x := c)).mul (tendsto_rightLim_of_isJumpPoint hjp))
  rw [jumpBracket_apply, rightLim_eq_of_tendsto htR, leftLim_eq_of_tendsto htL,
    htw.leftLim_flux_add_convection_eq_rightLim hP hg hξ_s, sub_self]

/-- Rankine–Hugoniot wave-speed formula at any jump point $\xi_s \in I_s$:
$c = -[(P \circ \varphi)'(\xi_s)] / [\varphi(\xi_s)] =
((P \circ \varphi)'(\xi_s^-) - (P \circ \varphi)'(\xi_s^+)) /
(\varphi(\xi_s^+) - \varphi(\xi_s^-))$. -/
theorem IsTravelingWave.speed_eq_at_jumpPoint {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints I φ) :
    c = -(rightLim (deriv (P ∘ φ)) ξ_s - leftLim (deriv (P ∘ φ)) ξ_s) /
      (rightLim φ ξ_s - leftLim φ ξ_s) := by
  have hbal := htw.leftLim_flux_add_convection_eq_rightLim hP hg hξ_s
  have hne : rightLim φ ξ_s - leftLim φ ξ_s ≠ 0 :=
    sub_ne_zero.mpr (leftLim_ne_rightLim_of_isJumpPoint (mem_jumpPoints_iff.mp hξ_s).2).symm
  have hmul : c * (rightLim φ ξ_s - leftLim φ ξ_s) =
      -(rightLim (deriv (P ∘ φ)) ξ_s - leftLim (deriv (P ∘ φ)) ξ_s) := by linarith
  exact (eq_div_iff hne).mpr hmul

/-- Equivalent descending-jump orientation of the Rankine–Hugoniot speed formula at
$\xi_s \in I_s$ (where $\varphi_r = \varphi(\xi_s^-)$ and $\varphi_\ell = \varphi(\xi_s^+)$):
$c = -((P \circ \varphi)'(\xi_s^-) - (P \circ \varphi)'(\xi_s^+)) /
(\varphi(\xi_s^-) - \varphi(\xi_s^+))$. -/
theorem IsTravelingWave.speed_eq_neg_sub_div_leftLim_sub_rightLim {P g : ℝ → ℝ} {I : Set ℝ}
    {c : ℝ} {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints I φ) :
    c = -(leftLim (deriv (P ∘ φ)) ξ_s - rightLim (deriv (P ∘ φ)) ξ_s) /
      (leftLim φ ξ_s - rightLim φ ξ_s) := by
  have hbal := htw.leftLim_flux_add_convection_eq_rightLim hP hg hξ_s
  have hne : leftLim φ ξ_s - rightLim φ ξ_s ≠ 0 :=
    sub_ne_zero.mpr (leftLim_ne_rightLim_of_isJumpPoint (mem_jumpPoints_iff.mp hξ_s).2)
  have hmul : c * (leftLim φ ξ_s - rightLim φ ξ_s) =
      -(leftLim (deriv (P ∘ φ)) ξ_s - rightLim (deriv (P ∘ φ)) ξ_s) := by linarith
  exact (eq_div_iff hne).mpr hmul

/-- When $c = 0$, $P \circ \varphi$ is $C^1$ on all of $I$ (even across jump points of
$\varphi$). -/
theorem IsTravelingWave.contDiffOn_potential_comp_of_speed_eq_zero {P g : ℝ → ℝ} {I : Set ℝ}
    {c : ℝ} {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) (hc : c = 0) :
    ContDiffOn ℝ 1 (P ∘ φ) I := by
  subst hc
  obtain ⟨ξ₀, hξ₀, H, _, hH_cont, _, hrep⟩ :=
    exists_global_flux_primitive_of_continuousOn hP.continuousOn hg htw
  have hH_loc : LocallyIntegrableOn H I volume := hH_cont.locallyIntegrableOn htw.1.measurableSet
  have hhd : ∀ ξ ∈ I, HasDerivAt (P ∘ φ) (H ξ) ξ := by
    intro ξ hξ
    have hprim := (hasDerivAt_primitive_of_continuousAt htw.1 hH_loc hξ₀ hξ
      (hH_cont.continuousAt (htw.1.isOpen.mem_nhds hξ))).const_add (P (φ ξ₀))
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [htw.1.isOpen.mem_nhds hξ] with x hx
    simpa using hrep x hx
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen htw.1.isOpen]
  refine ⟨fun ξ hξ ↦ (hhd ξ hξ).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact hH_cont.congr fun ξ hξ ↦ (hhd ξ hξ).deriv

/-- When $c = 0$, $(P \circ \varphi)'$ extends continuously across $I_s$ to all of $I$. -/
theorem IsTravelingWave.exists_continuousOn_deriv_potential_comp_of_speed_eq_zero {P g : ℝ → ℝ}
    {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (htw : IsTravelingWave P g I c φ) (hc : c = 0) :
    ∃ H : ℝ → ℝ, ContinuousOn H I ∧ EqOn H (deriv (P ∘ φ)) (contLocus I φ) := by
  obtain ⟨H, hH_cont, _, hH_eq, _⟩ := htw.exists_continuousOn_flux_add_convection hP hg
  refine ⟨H, hH_cont, fun ξ hξ ↦ ?_⟩
  have h := hH_eq hξ
  simpa [hc] using h


end

end Papers.arxiv_2604_19595
