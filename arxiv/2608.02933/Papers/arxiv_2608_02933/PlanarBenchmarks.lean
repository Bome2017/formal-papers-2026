module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, "From Flows to
   Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape", arXiv:2608.02933,
   https://arxiv.org/abs/2608.02933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2608_02933.Defs
public import Papers.arxiv_2608_02933.PontryaginBoundary

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2608_02933.Reachability
import Papers.arxiv_2608_02933.ScalarOneSided

/-!
# Planar Radial Family Benchmark

Planar radial benchmark system for `arXiv:2608.02933` (*From Flows to Maps: Sampling Laws for
Attractor Intensity and Bounded-Noise Escape*, Section 6.3), formalized under standard Lean axioms
on the Euclidean plane `EuclideanSpace ℝ (Fin 2)`:

* **Planar radial family**: radial vector field $f_a(z) = a^{-2} (\|z\|^2 - a^2)(1 - \|z\|^2) z$
  with scalar radial drift $g_a(\rho)$ and restoring speed $q_a(\rho) = -g_a(\rho)$, smoothness,
  forward completeness, exact radial flow intertwining, identical linearization $Df_a(0) = -I$,
  basin $\mathcal{D}(\{0\}) = B_a(0)$, bottleneck maximizer $\rho_\ast$, exact continuous and
  sampled intensities, strict monotonicity of $\mu_a(\{0\})$ in $a \in (0, 1)$, subcritical
  reachable disk $\overline{\mathcal{P}_r(\{0\})} = \overline{B_{\rho_-(r)}(0)}$, and exact
  radial reduction $\dot n = 0$ of the continuous boundary ODE.

## Main declarations

* `Papers.«arxiv-2608.02933».planarRadialDrift`,
  `Papers.«arxiv-2608.02933».planarRestoringSpeed`,
  `Papers.«arxiv-2608.02933».planarRadialField`,
  `Papers.«arxiv-2608.02933».planarBottleneckRadius`
* `Papers.«arxiv-2608.02933».forwardFlow_planarRadialField_eq_smul`,
  `Papers.«arxiv-2608.02933».norm_forwardFlow_planarRadialField`,
  `Papers.«arxiv-2608.02933».fderiv_planarRadialField_zero`,
  `Papers.«arxiv-2608.02933».basin_planarRadialField`,
  `Papers.«arxiv-2608.02933».continuousIntensity_planarRadialField`,
  `Papers.«arxiv-2608.02933».strictMonoOn_continuousIntensity_planarRadialField`,
  `Papers.«arxiv-2608.02933».closure_reachableSet_planarRadialField`,
  `Papers.«arxiv-2608.02933».continuousBoundaryField_planarRadial_snd_eq_zero`,
  `Papers.«arxiv-2608.02933».sampledIntensity_planarRadialField`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933`):
  `\label{subsec:planar-radial-example}`, `\label{eq:radial-scalar-equation}`,
  `\label{eq:radial-restoring-speed}`, `\label{eq:radial-boundary-system}`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Planar Radial Family: Definitions, Regularity, and Forward Completeness -/

section PlanarRadialDefs

/-- Scalar radial ODE drift $g_a(\rho) := \frac{1}{a^2} \rho (\rho^2 - a^2)(1 - \rho^2)$. -/
def planarRadialDrift (a ρ : ℝ) : ℝ := ρ * (ρ ^ 2 - a ^ 2) * (1 - ρ ^ 2) / a ^ 2

/-- Defining equality for `planarRadialDrift`. -/
theorem planarRadialDrift_def (a ρ : ℝ) :
    planarRadialDrift a ρ = ρ * (ρ ^ 2 - a ^ 2) * (1 - ρ ^ 2) / a ^ 2 := by rfl

/-- Evaluation rule for `planarRadialDrift`. -/
@[simp, grind =] theorem planarRadialDrift_apply (a ρ : ℝ) :
    planarRadialDrift a ρ = ρ * (ρ ^ 2 - a ^ 2) * (1 - ρ ^ 2) / a ^ 2 := by rfl

/-- Inward radial restoring speed $q_a(\rho) := -g_a(\rho) =
\frac{1}{a^2} \rho (a^2 - \rho^2)(1 - \rho^2)$. -/
def planarRestoringSpeed (a ρ : ℝ) : ℝ := ρ * (a ^ 2 - ρ ^ 2) * (1 - ρ ^ 2) / a ^ 2

/-- Defining equality for `planarRestoringSpeed`. -/
theorem planarRestoringSpeed_def (a ρ : ℝ) :
    planarRestoringSpeed a ρ = ρ * (a ^ 2 - ρ ^ 2) * (1 - ρ ^ 2) / a ^ 2 := by rfl

/-- Evaluation rule for `planarRestoringSpeed`. -/
@[simp, grind =] theorem planarRestoringSpeed_apply (a ρ : ℝ) :
    planarRestoringSpeed a ρ = ρ * (a ^ 2 - ρ ^ 2) * (1 - ρ ^ 2) / a ^ 2 := by rfl

theorem planarRestoringSpeed_eq_neg_drift (a ρ : ℝ) :
    planarRestoringSpeed a ρ = -planarRadialDrift a ρ := by
  simp only [planarRestoringSpeed_apply, planarRadialDrift_apply]; ring

/-- Planar radial vector field $f_a(z) = \frac{1}{a^2}(\|z\|^2 - a^2)(1 - \|z\|^2) z$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarRadialField (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((‖z‖ ^ 2 - a ^ 2) * (1 - ‖z‖ ^ 2) / a ^ 2) • z

/-- Defining equality for `planarRadialField`. -/
theorem planarRadialField_def (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    planarRadialField a z = ((‖z‖ ^ 2 - a ^ 2) * (1 - ‖z‖ ^ 2) / a ^ 2) • z := by rfl

/-- Evaluation rule for `planarRadialField`. -/
@[simp, grind =] theorem planarRadialField_apply (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    planarRadialField a z = ((‖z‖ ^ 2 - a ^ 2) * (1 - ‖z‖ ^ 2) / a ^ 2) • z := by rfl

/-- Bottleneck radius $\rho_\ast(a) = \sqrt{(3(a^2 + 1) - \sqrt{9(a^2 + 1)^2 - 20 a^2}) / 10}$
maximizing the restoring speed $q_a$ on $[0, a]$. -/
def planarBottleneckRadius (a : ℝ) : ℝ :=
  Real.sqrt ((3 * (a ^ 2 + 1) - Real.sqrt (9 * (a ^ 2 + 1) ^ 2 - 20 * a ^ 2)) / 10)

/-- Defining equality for `planarBottleneckRadius`. -/
theorem planarBottleneckRadius_def (a : ℝ) :
    planarBottleneckRadius a =
      Real.sqrt ((3 * (a ^ 2 + 1) - Real.sqrt (9 * (a ^ 2 + 1) ^ 2 - 20 * a ^ 2)) / 10) := by
  rfl

/-- Evaluation rule for `planarBottleneckRadius`. -/
@[simp, grind =] theorem planarBottleneckRadius_apply (a : ℝ) :
    planarBottleneckRadius a =
      Real.sqrt ((3 * (a ^ 2 + 1) - Real.sqrt (9 * (a ^ 2 + 1) ^ 2 - 20 * a ^ 2)) / 10) := by
  rfl

theorem planarRadialDrift_zero (a : ℝ) : planarRadialDrift a 0 = 0 := by simp
theorem planarRadialDrift_eq_zero_of_eq (a : ℝ) : planarRadialDrift a a = 0 := by simp
theorem planarRadialDrift_one (a : ℝ) : planarRadialDrift a 1 = 0 := by simp
theorem planarRadialField_zero (a : ℝ) : planarRadialField a 0 = 0 := by simp

theorem planarRadialField_eq_zero_of_norm_eq_one (a : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ‖z‖ = 1) : planarRadialField a z = 0 := by
  simp [planarRadialField_apply, hz]

theorem contDiff_planarRadialDrift (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (planarRadialDrift a) := by
  have h : planarRadialDrift a = fun ρ ↦ ρ * (ρ ^ 2 - a ^ 2) * (1 - ρ ^ 2) / a ^ 2 := by
    ext ρ; rfl
  rw [h]
  exact ((contDiff_id.mul ((contDiff_id.pow 2).sub contDiff_const)).mul
    (contDiff_const.sub (contDiff_id.pow 2))).div_const _

theorem contDiff_planarRadialField (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (planarRadialField a) := by
  have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) :=
    contDiff_id.norm_sq ℝ
  have hcoef : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ ^ 2 - a ^ 2) * (1 - ‖z‖ ^ 2) / a ^ 2) :=
    ((hnorm.sub contDiff_const).mul (contDiff_const.sub hnorm)).div_const _
  exact hcoef.smul contDiff_id

theorem locallyLipschitz_planarRadialDrift (a : ℝ) : LocallyLipschitz (planarRadialDrift a) :=
  ((contDiff_planarRadialDrift a).of_le (by norm_num)).locallyLipschitz

theorem locallyLipschitz_planarRadialField (a : ℝ) : LocallyLipschitz (planarRadialField a) :=
  ((contDiff_planarRadialField a).of_le (by norm_num)).locallyLipschitz

private lemma isForwardComplete_of_inner_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E] {f : E → E}
    (hlip : LocallyLipschitz f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hdiss : ∀ z : E, R₀ ≤ ‖z‖ → ⟪z, f z⟫_ℝ ≤ 0) : IsForwardComplete f := by
  intro x₀
  let R : ℝ := max ‖x₀‖ R₀
  have hR_ge : R₀ ≤ R := le_max_right _ _
  have hR_pos : 0 < R := hR₀.trans_le hR_ge
  have htrap : ∀ T ≥ 0, ∀ γ : ℝ → E, ODE.IsLocalForwardODESol f univ x₀ T γ →
      ∀ t ∈ Icc 0 T, γ t ∈ closedBall (0 : E) R := by
    intro T hT γ hγ t₁ ht₁
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    let S : Set ℝ := Icc 0 t₁ ∩ (fun s ↦ ‖γ s‖) ⁻¹' Iic R
    have hS_cl : IsClosed S :=
      ((hγ.continuousOn.mono (Icc_subset_Icc_right ht₁.2)).norm).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hS_bdd : BddAbove S := bddAbove_Icc.mono inter_subset_left
    have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₁.1⟩, by simp [hγ.apply_zero, R]⟩
    let τ : ℝ := sSup S
    have hτ_mem : τ ∈ S := hS_cl.csSup_mem ⟨0, h0_mem⟩ hS_bdd
    have hτ_lt : τ < t₁ := hτ_mem.1.2.lt_of_ne fun heq ↦ by
      have := hτ_mem.2; rw [heq] at this; exact hnot.not_ge this
    have hge_R : ∀ s ∈ Ioc τ t₁, R < ‖γ s‖ := fun s hs ↦ by
      by_contra! hle
      exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨hτ_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩)
    have hγτ_eq : ‖γ τ‖ = R := by
      refine le_antisymm hτ_mem.2 ?_
      by_contra! hlt
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc (a := τ) (b := t₁) hτ_lt.le
        ((hγ.continuousOn.mono (Icc_subset_Icc hτ_mem.1.1 ht₁.2)).norm)
        ⟨hlt.le, hnot.le⟩
      have hs_gt : τ < s := hs.1.lt_of_ne fun heq ↦ by rw [← heq] at hseq; linarith
      exact (hge_R s ⟨hs_gt, hs.2⟩).ne hseq.symm
    let φ : ℝ → ℝ := fun s ↦ ‖γ s‖ ^ 2
    have hφ_cont : ContinuousOn φ (Icc τ t₁) :=
      ((hγ.continuousOn.mono (Icc_subset_Icc hτ_mem.1.1 ht₁.2)).norm).pow 2
    have hφ_anti : AntitoneOn φ (Icc τ t₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc τ t₁) hφ_cont ?_ ?_
      · rw [interior_Icc]
        intro s hs
        have hsd := hγ.hasDerivAt ⟨hτ_mem.1.1.trans_lt hs.1, hs.2.trans_le ht₁.2⟩
        have hd_φ : HasDerivAt φ (2 * ⟪γ s, f (γ s)⟫_ℝ) s := by
          have : φ = fun r ↦ ⟪γ r, γ r⟫_ℝ := funext fun r ↦ (real_inner_self_eq_norm_sq _).symm
          rw [this]
          exact (HasDerivAt.inner ℝ hsd hsd).congr_deriv (by rw [real_inner_comm (f (γ s))]; ring)
        exact hd_φ.differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        have hsd := hγ.hasDerivAt ⟨hτ_mem.1.1.trans_lt hs.1, hs.2.trans_le ht₁.2⟩
        have hd_φ : HasDerivAt φ (2 * ⟪γ s, f (γ s)⟫_ℝ) s := by
          have : φ = fun r ↦ ⟪γ r, γ r⟫_ℝ := funext fun r ↦ (real_inner_self_eq_norm_sq _).symm
          rw [this]
          exact (HasDerivAt.inner ℝ hsd hsd).congr_deriv (by rw [real_inner_comm (f (γ s))]; ring)
        rw [hd_φ.deriv]
        have hs_R₀ : R₀ ≤ ‖γ s‖ := hR_ge.trans (hge_R s ⟨hs.1, hs.2.le⟩).le
        exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (hdiss (γ s) hs_R₀)
    have hφ_le := hφ_anti ⟨le_rfl, hτ_lt.le⟩ ⟨hτ_lt.le, le_rfl⟩ hτ_lt.le
    dsimp only [φ] at hφ_le
    rw [hγτ_eq] at hφ_le
    nlinarith [norm_nonneg (γ t₁), hnot]
  obtain ⟨γ, hγ, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ
    hlip.locallyLipschitzOn (isCompact_closedBall (0 : E) R) (subset_univ _)
    (mem_closedBall_zero_iff.mpr (le_max_left _ _)) htrap
  exact ⟨γ, hγ⟩

theorem isForwardComplete_planarRadialDrift {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsForwardComplete (planarRadialDrift a) := by
  refine isForwardComplete_of_inner_nonpos (locallyLipschitz_planarRadialDrift a) zero_lt_one ?_
  intro ρ hρ
  rw [Real.norm_eq_abs] at hρ
  have hρ_sq : 1 ≤ ρ ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hρ 2
  have ha_sq : a ^ 2 < 1 := by nlinarith
  have heq : ⟪ρ, planarRadialDrift a ρ⟫_ℝ = ρ ^ 2 * (ρ ^ 2 - a ^ 2) * (1 - ρ ^ 2) / a ^ 2 := by
    rw [planarRadialDrift_apply, RCLike.inner_apply, conj_trivial]; ring
  rw [heq]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg ρ) (by linarith)) (by linarith))
    (sq_nonneg a)

theorem isForwardComplete_planarRadialField {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsForwardComplete (planarRadialField a) := by
  refine isForwardComplete_of_inner_nonpos (locallyLipschitz_planarRadialField a) zero_lt_one ?_
  intro z hz
  have hz_sq : 1 ≤ ‖z‖ ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hz 2
  have ha_sq : a ^ 2 < 1 := by nlinarith
  rw [planarRadialField_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (sq_nonneg a))
    (sq_nonneg _)

end PlanarRadialDefs

section PlanarRadialFlowAndBasin

/-- Strict positivity of `forwardFlow (planarRadialDrift a) t ρ` for `ρ > 0` and `t ≥ 0`. -/
private lemma forwardFlow_planarRadialDrift_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {t ρ : ℝ}
    (ht : 0 ≤ t) (hρ : 0 < ρ) : 0 < forwardFlow (planarRadialDrift a) t ρ := by
  have hlip := locallyLipschitz_planarRadialDrift a
  have hfc := isForwardComplete_planarRadialDrift ha0 ha1
  have h0 : forwardFlow (planarRadialDrift a) t 0 = 0 :=
    forwardFlow_eq_self_of_apply_eq_zero hlip (planarRadialDrift_zero a) t
  have hle : 0 ≤ forwardFlow (planarRadialDrift a) t ρ :=
    h0 ▸ monotone_forwardFlow hlip hfc ht hρ.le
  refine hle.lt_of_ne' fun heq ↦ ?_
  let η : ℝ → ℝ := fun s ↦ forwardFlow (planarRadialDrift a) (t - s) ρ
  have hsol : ODE.IsLocalForwardODESol (fun y ↦ -planarRadialDrift a y) univ 0 t η := by
    refine ⟨ht, by simp [η, heq], fun _ _ ↦ trivial, fun s hs ↦ ?_⟩
    have hds := hasDerivWithinAt_forwardFlow hfc ρ (sub_nonneg.mpr hs.2)
    have hmaps : MapsTo (fun τ ↦ t - τ) (Icc 0 t) (Ici 0) := fun _ hτ ↦ sub_nonneg.mpr hτ.2
    have hcomp := (hds.scomp s ((hasDerivAt_id s).const_sub t).hasDerivWithinAt hmaps).congr_deriv
      (neg_one_mul _)
    exact hcomp
  have h0sol : ODE.IsLocalForwardODESol (fun y ↦ -planarRadialDrift a y) univ 0 t (fun _ ↦ 0) :=
    ⟨ht, rfl, fun _ _ ↦ trivial, fun s _ ↦ by
      simpa [planarRadialDrift_zero] using (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt⟩
  have hneg_lip : LocallyLipschitzOn univ (fun y ↦ -planarRadialDrift a y) :=
    (hlip.neg).locallyLipschitzOn
  have heq0 := ODE.eqOn_Icc_of_locallyLipschitzOn hneg_lip hsol h0sol ⟨ht, le_rfl⟩
  simp [η] at heq0; linarith

/-- Exact radial flow intertwining: along the ray generated by `z ≠ 0`,
`forwardFlow (planarRadialField a) t z = (forwardFlow (planarRadialDrift a) t ‖z‖ / ‖z‖) • z`
for all `t ≥ 0`. -/
theorem forwardFlow_planarRadialField_eq_smul {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {t : ℝ}
    (ht : 0 ≤ t) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    forwardFlow (planarRadialField a) t z =
      (forwardFlow (planarRadialDrift a) t ‖z‖ / ‖z‖) • z := by
  have hfc_g := isForwardComplete_planarRadialDrift ha0 ha1
  have hlip_f := locallyLipschitz_planarRadialField a
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let η : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ (forwardFlow (planarRadialDrift a) s ‖z‖ / ‖z‖) • z
  have hsol : ODE.IsGlobalForwardODESol (planarRadialField a) univ z η := by
    refine ⟨by simp [η, div_self hz_pos.ne'], fun _ _ ↦ trivial, fun s hs ↦ ?_⟩
    have hds := hasDerivWithinAt_forwardFlow hfc_g ‖z‖ hs
    have hd_coef : HasDerivWithinAt
        (fun τ ↦ forwardFlow (planarRadialDrift a) τ ‖z‖ / ‖z‖)
        (planarRadialDrift a (forwardFlow (planarRadialDrift a) s ‖z‖) / ‖z‖) (Ici 0) s :=
      hds.div_const ‖z‖
    have hnorm_η : ‖η s‖ = forwardFlow (planarRadialDrift a) s ‖z‖ := by
      dsimp only [η]
      rw [norm_smul, Real.norm_of_nonneg
        (div_nonneg (forwardFlow_planarRadialDrift_pos ha0 ha1 hs hz_pos).le hz_pos.le),
        div_mul_cancel₀ _ hz_pos.ne']
    have hfield : planarRadialField a (η s) =
        (planarRadialDrift a (forwardFlow (planarRadialDrift a) s ‖z‖) / ‖z‖) • z := by
      dsimp only [η]
      rw [planarRadialField_apply, hnorm_η, planarRadialDrift_apply, smul_smul]
      congr 1; field_simp [hz_pos.ne']
    rw [hfield]
    exact hd_coef.smul_const z
  exact (eq_forwardFlow_of_isGlobalForwardODESol hlip_f hsol ht).symm

/-- Radial norm intertwining: for every `a ∈ (0, 1)`, `t ≥ 0`, and `z`,
`‖forwardFlow (planarRadialField a) t z‖ = forwardFlow (planarRadialDrift a) t ‖z‖`. -/
theorem norm_forwardFlow_planarRadialField {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {t : ℝ}
    (ht : 0 ≤ t) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖forwardFlow (planarRadialField a) t z‖ = forwardFlow (planarRadialDrift a) t ‖z‖ := by
  have hlip_g := locallyLipschitz_planarRadialDrift a
  have hlip_f := locallyLipschitz_planarRadialField a
  rcases eq_or_ne z 0 with rfl | hz
  · have hsol0 : ODE.IsGlobalForwardODESol (planarRadialField a) univ 0
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) :=
      ⟨rfl, fun _ _ ↦ trivial, fun s _ ↦ by
        simpa [planarRadialField_zero] using
          (hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt⟩
    have hf0 : forwardFlow (planarRadialField a) t 0 = 0 :=
      (eq_forwardFlow_of_isGlobalForwardODESol hlip_f hsol0 ht).symm
    rw [hf0, norm_zero,
      forwardFlow_eq_self_of_apply_eq_zero hlip_g (planarRadialDrift_zero a) t]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpos := forwardFlow_planarRadialDrift_pos ha0 ha1 ht hz_pos
    rw [forwardFlow_planarRadialField_eq_smul ha0 ha1 ht hz, norm_smul,
      Real.norm_of_nonneg (div_nonneg hpos.le hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']

/-- Identical linearization at the origin: $D f_a(0) = -I$ for every $a \ne 0$. -/
theorem fderiv_planarRadialField_zero {a : ℝ} (ha : a ≠ 0) :
    fderiv ℝ (planarRadialField a) 0 = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (‖z‖ ^ 2 - a ^ 2) * (1 - ‖z‖ ^ 2) / a ^ 2
  have hc_cd : ContDiff ℝ 1 c := by
    have hn : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
    exact ((hn.sub contDiff_const).mul (contDiff_const.sub hn)).div_const _
  have hc_diff : DifferentiableAt ℝ c 0 := hc_cd.differentiable one_ne_zero 0
  have hhd := (hc_diff.hasFDerivAt).smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2)))
  have hval : c 0 = -1 := by dsimp [c]; simp; field_simp [ha]
  have hlin : c 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (fderiv ℝ c 0).smulRight (0 : EuclideanSpace ℝ (Fin 2)) =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext v; simp [hval]
  exact (hhd.congr_fderiv hlin).fderiv

/-- On `[0, a]`, `forwardFlow (planarRadialDrift a) t ρ` converges to `0` as `t → ∞` for `ρ < a`,
and stays `≥ a` for `ρ ≥ a`. -/
private lemma tendsto_forwardFlow_planarRadialDrift_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρa : ρ < a) :
    Tendsto (fun t ↦ forwardFlow (planarRadialDrift a) t ρ) atTop (𝓝 0) := by
  have hlip := locallyLipschitz_planarRadialDrift a
  have hfc := isForwardComplete_planarRadialDrift ha0 ha1
  let φ : ℝ → ℝ := fun t ↦ forwardFlow (planarRadialDrift a) t ρ
  have hnonneg : ∀ t ≥ 0, 0 ≤ φ t := fun t ht ↦ by
    have h0 := forwardFlow_eq_self_of_apply_eq_zero hlip (planarRadialDrift_zero a) t
    exact h0 ▸ monotone_forwardFlow hlip hfc ht hρ0
  have hle_a : ∀ t ≥ 0, φ t ≤ ρ := fun t ht ↦ by
    have hcont : ContinuousOn (fun s ↦ planarRadialDrift a (φ s)) (Icc 0 t) :=
      hlip.continuous.comp_continuousOn
        ((continuousOn_forwardFlow_time hfc ρ).mono Icc_subset_Ici_self)
    have hint : ∫ s in 0..t, planarRadialDrift a (φ s) ≤ ∫ _ in 0..t, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable_of_Icc ht)
        intervalIntegrable_const fun s hs ↦ ?_
      have hmem : φ s ∈ Icc 0 a := ⟨hnonneg s hs.1, by
        have h_eq := forwardFlow_eq_self_of_apply_eq_zero hlip (planarRadialDrift_eq_zero_of_eq a) s
        exact h_eq ▸ monotone_forwardFlow hlip hfc hs.1 hρa.le⟩
      rw [planarRadialDrift_apply]
      have hs1 : φ s ^ 2 - a ^ 2 ≤ 0 := by nlinarith [hmem.1, hmem.2]
      have hs2 : 0 ≤ 1 - φ s ^ 2 := by nlinarith [hmem.1, hmem.2]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hmem.1 hs1) hs2)
        (sq_nonneg a)
    rw [intervalIntegral.integral_zero] at hint
    linarith [forwardFlow_eq_add_intervalIntegral hlip hfc ht ρ]
  let c : ℝ := (a ^ 2 - ρ ^ 2) * (1 - ρ ^ 2) / a ^ 2
  have hc_pos : 0 < c := div_pos (mul_pos (by nlinarith) (by nlinarith)) (sq_pos_of_pos ha0)
  let ψ : ℝ → ℝ := fun t ↦ φ t * Real.exp (c * t)
  have hanti : AntitoneOn ψ (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      ((continuousOn_forwardFlow_time hfc ρ).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
    · rw [interior_Ici]
      intro t ht
      exact ((hasDerivAt_forwardFlow hfc ρ ht).mul
        (((hasDerivAt_id t).const_mul c).exp)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have hd : HasDerivAt ψ (planarRadialDrift a (φ t) * Real.exp (c * t) +
          φ t * (Real.exp (c * t) * c)) t :=
        ((hasDerivAt_forwardFlow hfc ρ ht).mul
          ((((hasDerivAt_id' t).const_mul c).exp).congr_deriv (by ring)))
      rw [hd.deriv]
      have h0 : 0 ≤ φ t := hnonneg t ht.le
      have hle : φ t ≤ ρ := hle_a t ht.le
      have hdrift : planarRadialDrift a (φ t) ≤ -c * φ t := by
        rw [planarRadialDrift_apply]
        have hsq_le : φ t ^ 2 ≤ ρ ^ 2 := by nlinarith
        have hfac : (φ t ^ 2 - a ^ 2) * (1 - φ t ^ 2) / a ^ 2 ≤ -c := by
          dsimp only [c]
          have h1 : a ^ 2 - ρ ^ 2 ≤ a ^ 2 - φ t ^ 2 := by linarith
          have h2 : 1 - ρ ^ 2 ≤ 1 - φ t ^ 2 := by linarith
          have hmul : (a ^ 2 - ρ ^ 2) * (1 - ρ ^ 2) ≤ (a ^ 2 - φ t ^ 2) * (1 - φ t ^ 2) :=
            mul_le_mul h1 h2 (by nlinarith) (by nlinarith)
          rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg a)
        calc φ t * (φ t ^ 2 - a ^ 2) * (1 - φ t ^ 2) / a ^ 2
            = φ t * ((φ t ^ 2 - a ^ 2) * (1 - φ t ^ 2) / a ^ 2) := by ring
          _ ≤ φ t * (-c) := mul_le_mul_of_nonneg_left hfac h0
          _ = -c * φ t := by ring
      have heq : (planarRadialDrift a (φ t) * Real.exp (c * t) +
          φ t * (Real.exp (c * t) * c)) =
          (planarRadialDrift a (φ t) + c * φ t) * Real.exp (c * t) := by ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
  have hbound : ∀ t ≥ 0, ‖φ t‖ ≤ ρ * Real.exp (-c * t) := fun t ht ↦ by
    have hle := hanti self_mem_Ici ht ht
    dsimp only [ψ] at hle
    simp only [φ, forwardFlow_zero, mul_zero, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-c * t))
    rw [mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, mul_one] at hmul
    rw [Real.norm_of_nonneg (hnonneg t ht)]
    exact hmul
  have hlim : Tendsto (fun t ↦ ρ * Real.exp (-c * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos))).const_mul ρ
  refine squeeze_zero'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hnonneg t ht)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simpa [Real.norm_of_nonneg (hnonneg t ht)] using hbound t ht)
    hlim

/-- `{0}` is a continuous-time attractor of `planarRadialField a` for `0 < a < 1`, with basin
`Metric.ball 0 a`. -/
theorem isAttractor_planarRadialField {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsAttractor (planarRadialField a) ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨singleton_nonempty 0, isCompact_singleton, fun t ht ↦ ?_,
    ball 0 a, isOpen_ball, singleton_subset_iff.mpr (mem_ball_self ha0), fun z hz ↦ ?_⟩
  · rcases le_or_gt t 0 with ht0 | ht_pos
    · have : t = 0 := le_antisymm ht0 ht
      subst this; simp
    · have hsol : ODE.IsGlobalForwardODESol (planarRadialField a) univ 0
          (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) :=
        ⟨rfl, fun _ _ ↦ trivial, fun s _ ↦ by
          simpa [planarRadialField_zero] using
            (hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt⟩
      simp [(eq_forwardFlow_of_isGlobalForwardODESol (locallyLipschitz_planarRadialField a)
        hsol ht).symm]
  · rw [mem_ball_zero_iff] at hz
    have heq : (fun t ↦ infDist (forwardFlow (planarRadialField a) t z) {0}) =ᶠ[atTop]
        fun t ↦ forwardFlow (planarRadialDrift a) t ‖z‖ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [infDist_singleton, dist_zero_right, norm_forwardFlow_planarRadialField ha0 ha1 ht z]
    exact (tendsto_forwardFlow_planarRadialDrift_zero ha0 ha1 (norm_nonneg z) hz).congr'
      heq.symm

/-- Exact basin of attraction of `{0}` under `planarRadialField a`:
`basin (planarRadialField a) {0} = Metric.ball 0 a`. -/
theorem basin_planarRadialField {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    basin (planarRadialField a) ({0} : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 a := by
  have hlip := locallyLipschitz_planarRadialDrift a
  have hfc := isForwardComplete_planarRadialDrift ha0 ha1
  ext z; rw [mem_basin_iff, mem_ball_zero_iff]
  refine ⟨fun htend ↦ ?_, fun hz ↦ ?_⟩
  · by_contra! hge
    have ha_ge : ∀ t ≥ 0, a ≤ infDist (forwardFlow (planarRadialField a) t z) {0} := fun t ht ↦ by
      rw [infDist_singleton, dist_zero_right, norm_forwardFlow_planarRadialField ha0 ha1 ht z]
      have ha_eq := forwardFlow_eq_self_of_apply_eq_zero hlip (planarRadialDrift_eq_zero_of_eq a) t
      have hmono := monotone_forwardFlow hlip hfc ht hge
      rw [ha_eq] at hmono; exact hmono
    obtain ⟨T, hT⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds ha0))
    linarith [ha_ge (max T 0) (le_max_right _ _), hT (max T 0) (le_max_left _ _)]
  · have heq : (fun t ↦ infDist (forwardFlow (planarRadialField a) t z) {0}) =ᶠ[atTop]
        fun t ↦ forwardFlow (planarRadialDrift a) t ‖z‖ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [infDist_singleton, dist_zero_right, norm_forwardFlow_planarRadialField ha0 ha1 ht z]
    exact (tendsto_forwardFlow_planarRadialDrift_zero ha0 ha1 (norm_nonneg z) hz).congr'
      heq.symm

end PlanarRadialFlowAndBasin

/-! ## 2. Planar Radial Bottleneck, Exact Intensities, Reachable Disk, and Boundary ODE -/

section PlanarRadialIntensity

/-- Quartic optimality condition for `ρ_* = planarBottleneckRadius a`. -/
theorem planarBottleneckRadius_quartic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    5 * (planarBottleneckRadius a) ^ 4 - 3 * (a ^ 2 + 1) * (planarBottleneckRadius a) ^ 2 +
      a ^ 2 = 0 := by
  let S : ℝ := 3 * (a ^ 2 + 1)
  let D : ℝ := 9 * (a ^ 2 + 1) ^ 2 - 20 * a ^ 2
  have ha2 : a ^ 2 < 1 := by nlinarith
  have hD_pos : 0 < D := by
    dsimp only [D]
    have : 9 * (a ^ 2 - 1) ^ 2 + 16 * a ^ 2 = 9 * (a ^ 2 + 1) ^ 2 - 20 * a ^ 2 := by ring
    nlinarith [sq_nonneg (a ^ 2 - 1), sq_pos_of_pos ha0]
  have hD_lt : D < S ^ 2 := by dsimp only [D, S]; nlinarith [sq_pos_of_pos ha0]
  have hsqrt_lt : Real.sqrt D < S := Real.sqrt_lt' (by dsimp [S]; nlinarith) |>.mpr hD_lt
  have hnum_nonneg : 0 ≤ (S - Real.sqrt D) / 10 :=
    div_nonneg (sub_nonneg.mpr hsqrt_lt.le) (by norm_num)
  have hr2 : (planarBottleneckRadius a) ^ 2 = (S - Real.sqrt D) / 10 := by
    rw [planarBottleneckRadius_apply]; exact Real.sq_sqrt hnum_nonneg
  have hD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  rw [show (planarBottleneckRadius a) ^ 4 = ((planarBottleneckRadius a) ^ 2) ^ 2 by ring, hr2]
  dsimp only [S, D] at hD_sq ⊢
  calc 5 * ((3 * (a ^ 2 + 1) - Real.sqrt (9 * (a ^ 2 + 1) ^ 2 - 20 * a ^ 2)) / 10) ^ 2 -
        3 * (a ^ 2 + 1) *
          ((3 * (a ^ 2 + 1) - Real.sqrt (9 * (a ^ 2 + 1) ^ 2 - 20 * a ^ 2)) / 10) + a ^ 2
      = (Real.sqrt (9 * (a ^ 2 + 1) ^ 2 - 20 * a ^ 2) ^ 2 -
          (9 * (a ^ 2 + 1) ^ 2 - 20 * a ^ 2)) / 20 := by ring
    _ = 0 := by rw [hD_sq, sub_self, zero_div]

/-- `planarBottleneckRadius a ∈ (0, a)` for `0 < a < 1`. -/
theorem planarBottleneckRadius_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    planarBottleneckRadius a ∈ Ioo 0 a := by
  let S : ℝ := 3 * (a ^ 2 + 1)
  let D : ℝ := 9 * (a ^ 2 + 1) ^ 2 - 20 * a ^ 2
  have ha2 : a ^ 2 < 1 := by nlinarith
  have hD_pos : 0 < D := by
    dsimp only [D]
    have : 9 * (a ^ 2 - 1) ^ 2 + 16 * a ^ 2 = 9 * (a ^ 2 + 1) ^ 2 - 20 * a ^ 2 := by ring
    nlinarith [sq_nonneg (a ^ 2 - 1), sq_pos_of_pos ha0]
  have hD_lt : D < S ^ 2 := by dsimp only [D, S]; nlinarith [sq_pos_of_pos ha0]
  have hsqrt_lt : Real.sqrt D < S := Real.sqrt_lt' (by dsimp [S]; nlinarith) |>.mpr hD_lt
  have hgt_a : (3 - 7 * a ^ 2) ^ 2 < D := by
    dsimp only [D]; nlinarith [sq_pos_of_pos ha0, ha2]
  have hsqrt_gt : 3 - 7 * a ^ 2 < Real.sqrt D := by
    rcases le_or_gt (3 - 7 * a ^ 2) 0 with hle | hpos
    · exact hle.trans_lt (Real.sqrt_pos.mpr hD_pos)
    · rw [← Real.sqrt_sq hpos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt_a
  have hsq_pos : 0 < (S - Real.sqrt D) / 10 := div_pos (sub_pos.mpr hsqrt_lt) (by norm_num)
  have hsq_lt : (S - Real.sqrt D) / 10 < a ^ 2 := by dsimp only [S] at *; linarith
  refine ⟨by rw [planarBottleneckRadius_apply]; exact Real.sqrt_pos.mpr hsq_pos, ?_⟩
  rw [planarBottleneckRadius_apply]
  exact Real.sqrt_lt' ha0 |>.mpr hsq_lt

private lemma hasDerivAt_planarRestoringSpeed (a ρ : ℝ) :
    HasDerivAt (planarRestoringSpeed a)
      ((5 * ρ ^ 4 - 3 * (a ^ 2 + 1) * ρ ^ 2 + a ^ 2) / a ^ 2) ρ := by
  have heq : planarRestoringSpeed a =
      fun r ↦ (a ^ 2 * r - (a ^ 2 + 1) * r ^ 3 + r ^ 5) / a ^ 2 := by
    ext r; rw [planarRestoringSpeed_apply]; ring
  rw [heq]
  have hd : HasDerivAt (fun r : ℝ ↦ a ^ 2 * r - (a ^ 2 + 1) * r ^ 3 + r ^ 5)
      (a ^ 2 * 1 - (a ^ 2 + 1) * (3 * ρ ^ 2) + 5 * ρ ^ 4) ρ :=
    (((hasDerivAt_id' ρ).const_mul (a ^ 2)).sub
      ((hasDerivAt_pow 3 ρ).const_mul (a ^ 2 + 1))).add (hasDerivAt_pow 5 ρ)
  exact (hd.div_const (a ^ 2)).congr_deriv (by ring)

private lemma quartic_sign_of_planarBottleneck {a ρ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hρ0 : 0 ≤ ρ) (hρa : ρ ≤ a) :
    (ρ < planarBottleneckRadius a → 0 < 5 * ρ ^ 4 - 3 * (a ^ 2 + 1) * ρ ^ 2 + a ^ 2) ∧
      (planarBottleneckRadius a < ρ → 5 * ρ ^ 4 - 3 * (a ^ 2 + 1) * ρ ^ 2 + a ^ 2 < 0) := by
  let rStar := planarBottleneckRadius a
  have hr_mem := planarBottleneckRadius_mem_Ioo ha0 ha1
  have hr_q := planarBottleneckRadius_quartic ha0 ha1
  have hfac : ∀ r, 5 * r ^ 4 - 3 * (a ^ 2 + 1) * r ^ 2 + a ^ 2 =
      5 * (r ^ 2 - rStar ^ 2) * (r ^ 2 - (3 * (a ^ 2 + 1) / 5 - rStar ^ 2)) :=
    fun r ↦ by linear_combination hr_q
  have hother : ∀ r, 0 ≤ r → r ≤ a → r ^ 2 < 3 * (a ^ 2 + 1) / 5 - rStar ^ 2 := fun r hr0 hra ↦ by
    have hr2 : r ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hr0 hra 2
    have hrs2 : rStar ^ 2 < a ^ 2 := pow_lt_pow_left₀ hr_mem.2 hr_mem.1.le two_ne_zero
    have ha2 : a ^ 2 < 1 := by nlinarith
    nlinarith
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · rw [hfac ρ]
    have h1 : ρ ^ 2 - rStar ^ 2 < 0 := sub_neg.mpr (pow_lt_pow_left₀ hlt hρ0 two_ne_zero)
    have h2 : ρ ^ 2 - (3 * (a ^ 2 + 1) / 5 - rStar ^ 2) < 0 := sub_neg.mpr (hother ρ hρ0 hρa)
    nlinarith
  · rw [hfac ρ]
    have h1 : 0 < ρ ^ 2 - rStar ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hgt hr_mem.1.le two_ne_zero)
    have h2 : ρ ^ 2 - (3 * (a ^ 2 + 1) / 5 - rStar ^ 2) < 0 := sub_neg.mpr (hother ρ hρ0 hρa)
    nlinarith

/-- Monotonicity and unique interior global maximizer of `planarRestoringSpeed a` on `[0, a]`. -/
theorem strictMonoOn_planarRestoringSpeed {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    StrictMonoOn (planarRestoringSpeed a) (Icc 0 (planarBottleneckRadius a)) := by
  have hr_mem := planarBottleneckRadius_mem_Ioo ha0 ha1
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((contDiff_planarRadialDrift a).continuous.neg.continuousOn.congr fun x _ ↦
      planarRestoringSpeed_eq_neg_drift a x) ?_
  rw [interior_Icc]
  intro ρ hρ
  rw [(hasDerivAt_planarRestoringSpeed a ρ).deriv]
  exact div_pos ((quartic_sign_of_planarBottleneck ha0 ha1 hρ.1.le (hρ.2.le.trans hr_mem.2.le)).1
    hρ.2) (sq_pos_of_pos ha0)

theorem strictAntiOn_planarRestoringSpeed {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    StrictAntiOn (planarRestoringSpeed a) (Icc (planarBottleneckRadius a) a) := by
  have hr_mem := planarBottleneckRadius_mem_Ioo ha0 ha1
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((contDiff_planarRadialDrift a).continuous.neg.continuousOn.congr fun x _ ↦
      planarRestoringSpeed_eq_neg_drift a x) ?_
  rw [interior_Icc]
  intro ρ hρ
  rw [(hasDerivAt_planarRestoringSpeed a ρ).deriv]
  exact div_neg_of_neg_of_pos
    ((quartic_sign_of_planarBottleneck ha0 ha1 (hr_mem.1.le.trans hρ.1.le) hρ.2.le).2 hρ.1)
    (sq_pos_of_pos ha0)

theorem isGreatest_planarRestoringSpeed {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsGreatest (planarRestoringSpeed a '' Icc 0 a)
      (planarRestoringSpeed a (planarBottleneckRadius a)) := by
  have hr_mem := planarBottleneckRadius_mem_Ioo ha0 ha1
  refine ⟨⟨planarBottleneckRadius a, ⟨hr_mem.1.le, hr_mem.2.le⟩, rfl⟩, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  rcases le_or_gt ρ (planarBottleneckRadius a) with hle | hgt
  · exact (strictMonoOn_planarRestoringSpeed ha0 ha1).monotoneOn
      ⟨hρ.1, hle⟩ ⟨hr_mem.1.le, le_rfl⟩ hle
  · exact (strictAntiOn_planarRestoringSpeed ha0 ha1).antitoneOn
      ⟨le_rfl, hr_mem.2.le⟩ ⟨hgt.le, hρ.2⟩ hgt.le

private lemma planarRestoringSpeed_pos {a ρ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hρ : ρ ∈ Ioo 0 a) :
    0 < planarRestoringSpeed a ρ := by
  rw [planarRestoringSpeed_apply]
  have h1 : 0 < a ^ 2 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have h2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  exact div_pos (mul_pos (mul_pos hρ.1 h1) h2) (sq_pos_of_pos ha0)

private lemma planarRestoringSpeed_Ioo_sSup {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    sSup (planarRestoringSpeed a '' Ioo 0 a) =
      planarRestoringSpeed a (planarBottleneckRadius a) := by
  have hgreat := isGreatest_planarRestoringSpeed ha0 ha1
  have hr_mem := planarBottleneckRadius_mem_Ioo ha0 ha1
  refine le_antisymm (csSup_le ((nonempty_Ioo.mpr ha0).image _) ?_) ?_
  · rintro y ⟨ρ, hρ, rfl⟩; exact hgreat.2 ⟨ρ, Ioo_subset_Icc_self hρ, rfl⟩
  · exact le_csSup (hgreat.bddAbove.mono (image_mono Ioo_subset_Icc_self))
      ⟨planarBottleneckRadius a, hr_mem, rfl⟩

/-- Every `r`-admissible controlled trajectory from `closedBall 0 ρ` (`0 < ρ < a`,
`r < q_a(ρ)`) remains inside `closedBall 0 ρ` (via `inward_trapping`). -/
private lemma closedBall_trapping_of_lt_restoring {a ρ r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hρ0 : 0 < ρ) (hρa : ρ < a) (hr0 : 0 < r) (hqr : r < planarRestoringSpeed a ρ) :
    IsRobustTrappingRegion (planarRadialField a) ({0} : Set (EuclideanSpace ℝ (Fin 2))) r
        (closedBall 0 ρ) ∧
      closure (reachableSet (planarRadialField a) r {0}) ⊆ closedBall 0 ρ ∧
      ENNReal.ofReal r ≤ continuousIntensityENNReal (planarRadialField a) {0} := by
  have hlip := locallyLipschitz_planarRadialField a
  have hfc := isForwardComplete_planarRadialField ha0 ha1
  have hA := isAttractor_planarRadialField ha0 ha1
  have hbas : closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ ⊆
      basin (planarRadialField a) {0} := by
    rw [basin_planarRadialField ha0 ha1]; exact closedBall_subset_ball hρa
  have hinw : ∀ x ∈ frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ),
      ⟪outwardUnitNormal (closedBall 0 ρ) x, planarRadialField a x⟫_ℝ + r ≤
        -(planarRestoringSpeed a ρ - r) := fun x hx ↦ by
    rw [frontier_closedBall 0 hρ0.ne'] at hx
    have hnorm : ‖x‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hx
    rw [outwardUnitNormal_closedBall 0 hρ0 hx, sub_zero, planarRadialField_apply,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
    have hcalc : ρ⁻¹ * (((ρ ^ 2 - a ^ 2) * (1 - ρ ^ 2) / a ^ 2) * ρ ^ 2) =
        -planarRestoringSpeed a ρ := by
      rw [planarRestoringSpeed_apply]; field_simp [hρ0.ne', ha0.ne']; ring
    linarith
  have hres := inward_trapping hlip hfc hA (isCompact_closedBall 0 ρ)
    (hasC1Boundary_closedBall 0 hρ0)
    (singleton_subset_iff.mpr (by rw [interior_closedBall 0 hρ0.ne']; exact mem_ball_self hρ0))
    hbas hr0 (sub_pos.mpr hqr) hinw
  exact ⟨hres.1, hres.2.1, hres.2.2.2⟩

/-- Radial escape along unit direction `e`: for `u(t) = r' • e` (`‖e‖ = 1`) and `r' > 0`,
`x(t) • e` reaches `R ∈ [0, a]` when `r' > q_a(ρ)` on `[0, R]`. -/
private lemma mem_reachableSet_of_ray {a : ℝ} (_ha0 : 0 < a)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) {r' r : ℝ} (hr'0 : 0 < r') (hr'r : r' < r)
    {R : ℝ} (hR0 : 0 ≤ R) (hdom : ∀ ρ ∈ Icc 0 R, planarRestoringSpeed a ρ < r') :
    R • e ∈ reachableSet (planarRadialField a) r ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let S : Set ℝ := (fun ρ ↦ r' - planarRestoringSpeed a ρ) '' Icc 0 R
  have hS_cont : ContinuousOn (fun ρ ↦ r' - planarRestoringSpeed a ρ) (Icc 0 R) :=
    continuousOn_const.sub ((contDiff_planarRadialDrift a).continuous.neg.continuousOn.congr
      fun x _ ↦ planarRestoringSpeed_eq_neg_drift a x)
  have hS_comp : IsCompact S := isCompact_Icc.image_of_continuousOn hS_cont
  let δ : ℝ := sInf S
  obtain ⟨ρ₀, hρ₀, hρ₀_eq⟩ := hS_comp.sInf_mem ((nonempty_Icc.mpr hR0).image _)
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [← hρ₀_eq]; exact sub_pos.mpr (hdom ρ₀ hρ₀)
  let proj : ℝ → ℝ := fun x ↦ max 0 (min R x)
  have hproj_mem : ∀ x, proj x ∈ Icc 0 R := fun x ↦ ⟨le_max_left _ _, max_le hR0 (min_le_left _ _)⟩
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, proj, max_def, min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  obtain ⟨L₀, hL₀⟩ := ((locallyLipschitzOn_univ.mpr (locallyLipschitz_planarRadialDrift a)).mono
    (subset_univ (Icc 0 R))).exists_lipschitzOnWith_of_compact isCompact_Icc
  let gc : ℝ → ℝ := fun x ↦ planarRadialDrift a (proj x) + r'
  have hgc_lip : LipschitzWith L₀ gc := LipschitzWith.of_dist_le_mul fun x y ↦ by
    dsimp only [gc]; rw [dist_add_right]
    exact (hL₀.dist_le_mul _ (hproj_mem x) _ (hproj_mem y)).trans <| by
      simpa using mul_le_mul_of_nonneg_left (hproj_lip.dist_le_mul x y) L₀.coe_nonneg
  let T : ℝ := R / δ + 1
  have hT_pos : 0 < T := add_pos_of_nonneg_of_pos (div_nonneg hR0 hδ_pos.le) zero_lt_one
  let x : ℝ → ℝ := fun s ↦ forwardFlow gc s 0
  have hfc_gc := isForwardComplete_of_lipschitzWith hgc_lip
  have hx0 : x 0 = 0 := forwardFlow_zero gc 0
  have hx_nonneg : ∀ s ≥ 0, 0 ≤ x s := fun s hs ↦ by
    by_contra! hlt
    let B : Set ℝ := Icc 0 s ∩ x ⁻¹' Ici 0
    have hB_cl : IsClosed B :=
      ((continuousOn_forwardFlow_time hfc_gc 0).mono
        Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hB_bdd : BddAbove B := bddAbove_Icc.mono inter_subset_left
    let τ : ℝ := sSup B
    have hτ_mem : τ ∈ B := hB_cl.csSup_mem ⟨0, ⟨le_rfl, hs⟩, by simp [hx0]⟩ hB_bdd
    have hτ_lt : τ < s := hτ_mem.1.2.lt_of_ne fun heq ↦ by
      have hm := hτ_mem.2; rw [heq] at hm; exact absurd hm (not_le.mpr hlt)
    have hx_neg : ∀ θ ∈ Ioc τ s, x θ < 0 := fun θ hθ ↦ by
      by_contra! hge
      exact hθ.1.not_ge (le_csSup hB_bdd ⟨⟨hτ_mem.1.1.trans hθ.1.le, hθ.2⟩, hge⟩)
    have hx_pos_deriv : ∀ θ ∈ Ioo τ s, 0 < deriv x θ := fun θ hθ ↦ by
      have hd := hasDerivAt_forwardFlow hfc_gc 0 (hτ_mem.1.1.trans_lt hθ.1)
      rw [hd.deriv]; dsimp only [gc]
      have hproj0 : proj (x θ) = 0 := by
        dsimp [proj]; rw [min_eq_right ((hx_neg θ ⟨hθ.1, hθ.2.le⟩).le.trans hR0),
          max_eq_left (hx_neg θ ⟨hθ.1, hθ.2.le⟩).le]
      rw [hproj0, planarRadialDrift_zero, zero_add]; exact hr'0
    have hmono : StrictMonoOn x (Icc τ s) := strictMonoOn_of_deriv_pos (convex_Icc τ s)
      ((continuousOn_forwardFlow_time hfc_gc 0).mono fun θ hθ ↦ hτ_mem.1.1.trans hθ.1)
      (by rw [interior_Icc]; exact hx_pos_deriv)
    have hx_inc := hmono ⟨le_rfl, hτ_lt.le⟩ ⟨hτ_lt.le, le_rfl⟩ hτ_lt
    have hxτ_nn : 0 ≤ x τ := hτ_mem.2
    linarith
  have hx_ge : ∀ s ≥ 0, δ * s ≤ x s := fun s hs ↦ by
    have hcont : ContinuousOn (fun τ ↦ gc (x τ)) (Icc 0 s) := hgc_lip.continuous.comp_continuousOn
      ((continuousOn_forwardFlow_time hfc_gc 0).mono Icc_subset_Ici_self)
    have hint : δ * s ≤ ∫ τ in 0..s, gc (x τ) := by
      calc δ * s = ∫ _ in 0..s, δ := by simp [smul_eq_mul]; ring
        _ ≤ ∫ τ in 0..s, gc (x τ) := intervalIntegral.integral_mono_on hs intervalIntegrable_const
            (hcont.intervalIntegrable_of_Icc hs) fun τ _ ↦ by
              dsimp only [gc]
              have hle := csInf_le hS_comp.bddBelow ⟨proj (x τ), hproj_mem (x τ), rfl⟩
              dsimp only at hle
              rw [planarRestoringSpeed_eq_neg_drift] at hle; linarith
    have heq := forwardFlow_eq_add_intervalIntegral hgc_lip.locallyLipschitz hfc_gc hs 0
    dsimp [x]; linarith
  have hxT : R ≤ x T := by
    have : δ * T = R + δ := by dsimp [T]; field_simp [hδ_pos.ne']
    linarith [hx_ge T hT_pos.le]
  let B : Set ℝ := Icc 0 T ∩ x ⁻¹' Ici R
  have hB_cl : IsClosed B :=
    ((continuousOn_forwardFlow_time hfc_gc 0).mono
      Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let τ : ℝ := sInf B
  have hτ_mem : τ ∈ B := hB_cl.csInf_mem ⟨T, ⟨hT_pos.le, le_rfl⟩, hxT⟩
    (bddBelow_Icc.mono inter_subset_left)
  have hx_lt_R : ∀ s ∈ Ico 0 τ, x s < R := fun s hs ↦ by
    by_contra! hge
    exact hs.2.not_ge (csInf_le (bddBelow_Icc.mono inter_subset_left)
      ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, hge⟩)
  have hxτ : x τ = R := by
    refine le_antisymm ?_ hτ_mem.2
    rcases hτ_mem.1.1.eq_or_lt with h0 | hτ_pos
    · rw [← h0, hx0]; exact hR0
    · have hcl : τ ∈ closure (Ico 0 τ) := by
        rw [closure_Ico hτ_pos.ne]; exact ⟨hτ_mem.1.1, le_rfl⟩
      have : x τ ∈ closure (Iic R) :=
        ((continuousOn_forwardFlow_time hfc_gc 0 τ hτ_mem.1.1).mono
          Ico_subset_Ici_self).mem_closure hcl fun s hs ↦ (hx_lt_R s hs).le
      rwa [isClosed_Iic.closure_eq] at this
  have hstay : ∀ s ∈ Icc 0 τ, x s ∈ Icc 0 R := fun s hs ↦
    ⟨hx_nonneg s hs.1, hs.2.eq_or_lt.elim (fun h ↦ h ▸ hxτ.le) fun hlt ↦ (hx_lt_R s ⟨hs.1, hlt⟩).le⟩
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ r' • e
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x s • e
  have hu_adm : u ∈ admissibleControls r τ := by
    rw [mem_admissibleControls_of_pos (hr'0.trans hr'r)]
    have hnorm_u : ‖r' • e‖ = r' := by
      rw [norm_smul, Real.norm_of_nonneg hr'0.le, he, mul_one]
    have hle : eLpNorm u ⊤ (volume.restrict (Icc 0 τ)) ≤ ENNReal.ofReal r' := by
      simpa using eLpNorm_le_of_ae_bound (p := ⊤) (μ := volume.restrict (Icc 0 τ))
        aestronglyMeasurable_const (C := r') (Eventually.of_forall fun _ ↦ hnorm_u.le)
    exact ⟨aestronglyMeasurable_const, hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (hr'0.trans hr'r)).mpr hr'r)⟩
  have hγ_ctrl : IsControlledTrajectoryOn (planarRadialField a) u 0 τ γ := by
    refine ⟨hτ_mem.1.1, ((continuousOn_forwardFlow_time hfc_gc 0).mono
      Icc_subset_Ici_self).smul continuousOn_const, fun s hs ↦ ?_⟩
    have hx_int := forwardFlow_eq_add_intervalIntegral hgc_lip.locallyLipschitz hfc_gc hs.1 0
    have hsm : γ s = (0 + ∫ θ in 0..s, gc (x θ)) • e := by dsimp only [γ, x]; congr 1
    have hint_eq : ∫ θ in 0..s, (planarRadialField a (γ θ) + u θ) =
        (∫ θ in 0..s, gc (x θ)) • e := by
      have hcongr : ∫ θ in 0..s, (planarRadialField a (γ θ) + u θ) =
          ∫ θ in 0..s, gc (x θ) • e := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le hs.1] at hθ
        have hmem := hstay θ ⟨hθ.1, hθ.2.trans hs.2⟩
        have hnorm : ‖γ θ‖ = x θ := by
          dsimp only [γ]; rw [norm_smul, Real.norm_of_nonneg hmem.1, he, mul_one]
        have hproj : proj (x θ) = x θ := by
          dsimp [proj]; rw [min_eq_right hmem.2, max_eq_right hmem.1]
        dsimp only [γ, u, gc]
        rw [planarRadialField_apply, hnorm, smul_smul, ← add_smul]
        congr 1; rw [planarRadialDrift_apply, hproj]; ring
      rw [hcongr, intervalIntegral.integral_smul_const]
    rw [hint_eq]; simpa [zero_add] using hsm
  exact mem_reachableSet_iff.mpr ⟨τ, hτ_mem.1.1, 0, rfl, u, hu_adm, γ, hγ_ctrl,
    by dsimp [γ]; rw [hxτ]⟩

/-- **Exact continuous intensity** of the planar radial family:
`continuousIntensity (planarRadialField a) {0} = sSup (planarRestoringSpeed a '' Ioo 0 a)`
and equals `planarRestoringSpeed a (planarBottleneckRadius a)`. -/
theorem continuousIntensity_planarRadialField {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    continuousIntensity (planarRadialField a) ({0} : Set (EuclideanSpace ℝ (Fin 2))) =
        sSup (planarRestoringSpeed a '' Ioo 0 a) ∧
      continuousIntensity (planarRadialField a) ({0} : Set (EuclideanSpace ℝ (Fin 2))) =
        planarRestoringSpeed a (planarBottleneckRadius a) := by
  let f := planarRadialField a
  let μ := planarRestoringSpeed a (planarBottleneckRadius a)
  have hr_mem := planarBottleneckRadius_mem_Ioo ha0 ha1
  have hμ_pos : 0 < μ := planarRestoringSpeed_pos ha0 ha1 hr_mem
  have hgreat := isGreatest_planarRestoringSpeed ha0 ha1
  have hupp : ∀ r : ℝ, 0 ≤ r → (∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      CompactlyContained K (basin f {0}) ∧ closure (reachableSet f r {0}) ⊆ K) → r ≤ μ := by
    intro r _ ⟨K, hK, hsub⟩
    by_contra! hgt
    let r' : ℝ := (μ + r) / 2
    have hr'_μ : μ < r' := by dsimp [r']; linarith
    have hr'_pos : 0 < r' := hμ_pos.trans hr'_μ
    have hr'_r : r' < r := by dsimp [r']; linarith
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have ha_mem := mem_reachableSet_of_ray ha0 he hr'_pos hr'_r ha0.le
      fun ρ hρ ↦ (hgreat.2 ⟨ρ, hρ, rfl⟩).trans_lt hr'_μ
    have ha_bas : a • e ∈ basin f {0} := hK.subset (hsub (subset_closure ha_mem))
    rw [basin_planarRadialField ha0 ha1, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ha0.le,
      he, mul_one] at ha_bas
    exact lt_irrefl a ha_bas
  have hne : continuousIntensityENNReal f {0} ≠ ⊤ := by
    intro htop
    obtain ⟨K, hK, hsub⟩ := admissible_of_lt_continuousIntensityENNReal (f := f) (A := {0})
      (r := μ + 1) (by linarith) (htop ▸ ENNReal.ofReal_lt_top)
    exact absurd (hupp (μ + 1) (by linarith) ⟨K, hK, hsub⟩) (not_le_of_gt (lt_add_one μ))
  have hlow : μ ≤ continuousIntensity f {0} := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    rcases le_or_gt r 0 with hr0 | hr_pos
    · exact hr0.trans (continuousIntensity_nonneg f {0})
    · have htrap := closedBall_trapping_of_lt_restoring ha0 ha1 hr_mem.1 hr_mem.2 hr_pos hr
      exact (ENNReal.ofReal_le_iff_le_toReal hne).mp htrap.2.2
  have hle : continuousIntensity f {0} ≤ μ := continuousIntensity_le_of_forall hμ_pos.le hupp
  have h_eq : continuousIntensity f {0} = μ := le_antisymm hle hlow
  exact ⟨h_eq.trans (planarRestoringSpeed_Ioo_sSup ha0 ha1).symm, h_eq⟩

/-- **Strict monotonicity in `a`** of `continuousIntensity (planarRadialField a) {0}` on `(0, 1)`,
demonstrating that identical linearizations $Df_a(0) = -I$ yield strictly distinct intensities. -/
theorem strictMonoOn_continuousIntensity_planarRadialField :
    StrictMonoOn (fun a ↦ continuousIntensity (planarRadialField a)
      ({0} : Set (EuclideanSpace ℝ (Fin 2)))) (Ioo 0 1) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  dsimp only
  rw [(continuousIntensity_planarRadialField ha₁.1 ha₁.2).2,
    (continuousIntensity_planarRadialField ha₂.1 ha₂.2).2]
  let ρ₁ := planarBottleneckRadius a₁
  have hρ₁_mem := planarBottleneckRadius_mem_Ioo ha₁.1 ha₁.2
  have hρ₁_mem₂ : ρ₁ ∈ Icc 0 a₂ := ⟨hρ₁_mem.1.le, hρ₁_mem.2.le.trans hlt.le⟩
  have h_lt_speed : planarRestoringSpeed a₁ ρ₁ < planarRestoringSpeed a₂ ρ₁ := by
    rw [planarRestoringSpeed_apply, planarRestoringSpeed_apply]
    have ha₁_sq : a₁ ^ 2 < a₂ ^ 2 := pow_lt_pow_left₀ hlt ha₁.1.le two_ne_zero
    have hfac1 : (a₁ ^ 2 - ρ₁ ^ 2) / a₁ ^ 2 < (a₂ ^ 2 - ρ₁ ^ 2) / a₂ ^ 2 := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos ha₁.1) (sq_pos_of_pos ha₂.1)]
      have hρ₁_sq : 0 < ρ₁ ^ 2 := sq_pos_of_pos hρ₁_mem.1
      nlinarith
    have hρ₁_lt1 : ρ₁ < 1 := hρ₁_mem.2.trans ha₁.2
    have h1_pos : 0 < 1 - ρ₁ ^ 2 := by nlinarith [hρ₁_mem.1]
    calc ρ₁ * (a₁ ^ 2 - ρ₁ ^ 2) * (1 - ρ₁ ^ 2) / a₁ ^ 2
        = ρ₁ * (1 - ρ₁ ^ 2) * ((a₁ ^ 2 - ρ₁ ^ 2) / a₁ ^ 2) := by ring
      _ < ρ₁ * (1 - ρ₁ ^ 2) * ((a₂ ^ 2 - ρ₁ ^ 2) / a₂ ^ 2) :=
          mul_lt_mul_of_pos_left hfac1 (mul_pos hρ₁_mem.1 h1_pos)
      _ = ρ₁ * (a₂ ^ 2 - ρ₁ ^ 2) * (1 - ρ₁ ^ 2) / a₂ ^ 2 := by ring
  exact h_lt_speed.trans_le ((isGreatest_planarRestoringSpeed ha₂.1 ha₂.2).2 ⟨ρ₁, hρ₁_mem₂, rfl⟩)

/-- **Subcritical reachable disk identity**: for `0 < a < 1` and `0 < r < μ(a)`, if
`ρ_minus ∈ (0, ρ_*)` is the smaller root of `q_a(ρ) = r`, then
`closure (reachableSet (planarRadialField a) r {0}) = closedBall 0 ρ_minus`. -/
theorem closure_reachableSet_planarRadialField {a r ρ_minus : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 < r) (_hrm : r < planarRestoringSpeed a (planarBottleneckRadius a))
    (hρm_mem : ρ_minus ∈ Ioo 0 (planarBottleneckRadius a))
    (hρm_eq : planarRestoringSpeed a ρ_minus = r) :
    closure (reachableSet (planarRadialField a) r ({0} : Set (EuclideanSpace ℝ (Fin 2)))) =
      closedBall 0 ρ_minus := by
  have hrStar := planarBottleneckRadius_mem_Ioo ha0 ha1
  have hsub : closure (reachableSet (planarRadialField a) r {0}) ⊆ closedBall 0 ρ_minus := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    refine le_of_forall_gt_imp_ge_of_dense fun ρ hρ ↦ ?_
    let ρ₁ : ℝ := min ρ ((ρ_minus + planarBottleneckRadius a) / 2)
    have hρ₁_gt : ρ_minus < ρ₁ := lt_min hρ (by linarith [hρm_mem.2])
    have hρ₁_lt : ρ₁ < a := (min_le_right _ _).trans_lt (by linarith [hρm_mem.2, hrStar.2])
    have hq_gt : r < planarRestoringSpeed a ρ₁ := hρm_eq ▸
      strictMonoOn_planarRestoringSpeed ha0 ha1 ⟨hρm_mem.1.le, hρm_mem.2.le⟩
        ⟨(hρm_mem.1.trans hρ₁_gt).le, min_le_right _ _ |>.trans (by linarith [hρm_mem.2])⟩ hρ₁_gt
    have htrap := closedBall_trapping_of_lt_restoring ha0 ha1 (hρm_mem.1.trans hρ₁_gt) hρ₁_lt
      hr0 hq_gt
    exact (mem_closedBall_zero_iff.mp (htrap.2.1 hz)).trans (min_le_left _ _)
  have hsup : closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ_minus ⊆
      closure (reachableSet (planarRadialField a) r {0}) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact subset_closure (subset_reachableSet _ hr0.le _ rfl)
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let e : EuclideanSpace ℝ (Fin 2) := ‖z‖⁻¹ • z
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
      rw [Metric.mem_closure_iff]
      intro ε hε
      let R : ℝ := max 0 (‖z‖ - ε / 2)
      have hR_lt_z : R < ‖z‖ := max_lt hz_pos (by linarith)
      have hR_lt_m : R < ρ_minus := hR_lt_z.trans_le hz
      let qMax : ℝ := sSup (planarRestoringSpeed a '' Icc 0 R)
      have hqMax_mem : qMax ∈ planarRestoringSpeed a '' Icc 0 R :=
        (isCompact_Icc.image_of_continuousOn ((contDiff_planarRadialDrift a).continuous.neg
          |>.continuousOn.congr fun x _ ↦ planarRestoringSpeed_eq_neg_drift a x)).sSup_mem
          ((nonempty_Icc.mpr (le_max_left _ _)).image _)
      have hqMax_lt : qMax < r := by
        obtain ⟨ρ₁, hρ₁, hρ₁_eq⟩ := hqMax_mem
        rw [← hρ₁_eq]
        exact hρm_eq ▸ strictMonoOn_planarRestoringSpeed ha0 ha1
          ⟨hρ₁.1, (hρ₁.2.trans hR_lt_m.le).trans hρm_mem.2.le⟩
          ⟨hρm_mem.1.le, hρm_mem.2.le⟩ (hρ₁.2.trans_lt hR_lt_m)
      let r' : ℝ := (max 0 qMax + r) / 2
      have hr'0 : 0 < r' := by have : 0 ≤ max 0 qMax := le_max_left _ _; dsimp [r']; linarith
      have hr'r : r' < r := by have : max 0 qMax < r := max_lt hr0 hqMax_lt; dsimp [r']; linarith
      have hmem := mem_reachableSet_of_ray ha0 he hr'0 hr'r (le_max_left _ _) fun ρ hρ ↦ by
        have hle := le_csSup (isCompact_Icc.image_of_continuousOn
          ((contDiff_planarRadialDrift a).continuous.neg.continuousOn.congr fun x _ ↦
            planarRestoringSpeed_eq_neg_drift a x)).bddAbove ⟨ρ, hρ, rfl⟩
        have : max 0 qMax < r := max_lt hr0 hqMax_lt
        dsimp [r']; linarith [(le_max_right 0 qMax).trans' hle]
      refine ⟨R • e, hmem, ?_⟩
      have hz_eq : z = ‖z‖ • e := by dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
      rw [hz_eq, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hR_lt_z.le)]
      have : ‖z‖ - ε / 2 ≤ R := le_max_right _ _
      linarith
  exact Subset.antisymm hsub hsup

/-- **Radial boundary ODE reduction** (`\label{eq:radial-boundary-system}`): for any `z ≠ 0`,
along `n = ‖z‖⁻¹ • z`, `(continuousBoundaryField (planarRadialField a) r (z, n)).2 = 0`. -/
theorem continuousBoundaryField_planarRadial_snd_eq_zero (a r : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    (continuousBoundaryField (planarRadialField a) r (z, ‖z‖⁻¹ • z)).2 = 0 := by
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (‖y‖ ^ 2 - a ^ 2) * (1 - ‖y‖ ^ 2) / a ^ 2
  have hn_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) := contDiff_id.norm_sq ℝ
  have hc_cd : ContDiff ℝ 1 c :=
    ((hn_cd.sub contDiff_const).mul (contDiff_const.sub hn_cd)).div_const _
  have hhd := ((hc_cd.differentiable one_ne_zero z).hasFDerivAt).smul (hasFDerivAt_id z)
  have hf_eq : fderiv ℝ (planarRadialField a) z =
      c z • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (fderiv ℝ c z).smulRight z := hhd.fderiv
  have hc_grad : ∃ α : ℝ, fderiv ℝ c z = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (α • z) := by
    let p : ℝ → ℝ := fun s ↦ (s - a ^ 2) * (1 - s) / a ^ 2
    have hp : HasDerivAt p ((1 + a ^ 2 - 2 * ‖z‖ ^ 2) / a ^ 2) (‖z‖ ^ 2) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - a ^ 2) * (1 - s))
          (1 * (1 - ‖z‖ ^ 2) + (‖z‖ ^ 2 - a ^ 2) * (-1)) (‖z‖ ^ 2) :=
        ((hasDerivAt_id' (‖z‖ ^ 2)).sub_const (a ^ 2)).mul
          ((hasDerivAt_id' (‖z‖ ^ 2)).const_sub (1 : ℝ) |>.congr_deriv (by ring))
      exact (h1.div_const (a ^ 2)).congr_deriv (by ring)
    have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) z) z := by
      refine (hasStrictFDerivAt_norm_sq z).hasFDerivAt.congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    have hcomp := hp.comp_hasFDerivAt z hnorm
    refine ⟨((1 + a ^ 2 - 2 * ‖z‖ ^ 2) / a ^ 2) * 2, ?_⟩
    rw [show c = p ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 by rfl, hcomp.fderiv]
    ext v; simp; ring
  obtain ⟨α, hα⟩ := hc_grad
  let n : EuclideanSpace ℝ (Fin 2) := ‖z‖⁻¹ • z
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ hnz]
  have hn_sq : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn_norm, one_pow]
  have hadj_n : ContinuousLinearMap.adjoint (fderiv ℝ (planarRadialField a) z) n =
      (c z + α * ‖z‖ ^ 2) • n := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hnz_inner : ⟪n, z⟫_ℝ = ‖z‖ := by
      dsimp [n]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hnz, one_mul]
    have hzv : ⟪z, v⟫_ℝ = ‖z‖ * ⟪n, v⟫_ℝ := by
      have hnz_eq : z = ‖z‖ • n := by dsimp [n]; rw [smul_smul, mul_inv_cancel₀ hnz, one_smul]
      conv_lhs => rw [hnz_eq]
      rw [real_inner_smul_left n v ‖z‖]
    calc ⟪ContinuousLinearMap.adjoint (fderiv ℝ (planarRadialField a) z) n, v⟫_ℝ
        = ⟪n, fderiv ℝ (planarRadialField a) z v⟫_ℝ := ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪n, c z • v + (α * ⟪z, v⟫_ℝ) • z⟫_ℝ := by
          rw [hf_eq, add_apply, smul_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, hα, InnerProductSpace.toDual_apply_apply,
            real_inner_smul_left z v α]
      _ = c z * ⟪n, v⟫_ℝ + α * ⟪z, v⟫_ℝ * ⟪n, z⟫_ℝ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, mul_assoc]
      _ = (c z + α * ‖z‖ ^ 2) * ⟪n, v⟫_ℝ := by rw [hzv, hnz_inner]; ring
      _ = ⟪(c z + α * ‖z‖ ^ 2) • n, v⟫_ℝ := (real_inner_smul_left n v (c z + α * ‖z‖ ^ 2)).symm
  rw [continuousBoundaryField_snd, hadj_n, real_inner_smul_right n n (c z + α * ‖z‖ ^ 2),
    hn_sq, mul_one, sub_self, neg_zero]

/-- **Exact sampled intensity** of the planar radial family for `0 < a < 1` and `h > 0`. -/
theorem sampledIntensity_planarRadialField {a h : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hh : 0 < h) :
    sampledIntensity (planarRadialField a) h ({0} : Set (EuclideanSpace ℝ (Fin 2))) =
        sSup ((fun ρ ↦ ρ - forwardFlow (planarRadialDrift a) h ρ) '' Icc 0 a) ∧
      sampledIntensity (planarRadialField a) h ({0} : Set (EuclideanSpace ℝ (Fin 2))) =
        sSup ((fun ρ ↦ ρ - forwardFlow (planarRadialDrift a) h ρ) '' Ioo 0 a) := by
  let f := planarRadialField a
  let g := planarRadialDrift a
  let F := forwardFlow f h
  let Φ := forwardFlow g h
  let φ : ℝ → ℝ := fun ρ ↦ ρ - Φ ρ
  have hlip_f := locallyLipschitz_planarRadialField a
  have hfc_f := isForwardComplete_planarRadialField ha0 ha1
  have hlip_g := locallyLipschitz_planarRadialDrift a
  have hfc_g := isForwardComplete_planarRadialDrift ha0 ha1
  have hA := isAttractor_planarRadialField ha0 ha1
  have hAd := isDiscreteAttractor_forwardFlow hlip_f hfc_f hA hh
  have hF_cont : Continuous F := continuous_forwardFlow_apply hlip_f hfc_f hh.le
  have hΦ_cont : Continuous Φ := continuous_forwardFlow_apply hlip_g hfc_g hh.le
  have hdbas : discreteBasin F {0} = ball 0 a :=
    (discreteBasin_forwardFlow_eq_basin hlip_f hfc_f hA hh).trans (basin_planarRadialField ha0 ha1)
  have hφ_comp : IsCompact (φ '' Icc 0 a) :=
    isCompact_Icc.image_of_continuousOn (continuous_id.sub hΦ_cont).continuousOn
  let ε_star : ℝ := sSup (φ '' Icc 0 a)
  have hε_great : IsGreatest (φ '' Icc 0 a) ε_star :=
    ⟨hφ_comp.sSup_mem ((nonempty_Icc.mpr ha0.le).image _), fun _ hy ↦ le_csSup hφ_comp.bddAbove hy⟩
  have hφ_pos : ∀ ρ ∈ Ioo 0 a, 0 < φ ρ := fun ρ hρ ↦ by
    have hg_neg : ∀ y : ℝ, g (-y) = -g y := fun y ↦ by
      dsimp only [g]; rw [planarRadialDrift_apply, planarRadialDrift_apply]; ring
    have h_eq : ∀ t ≥ 0, ∀ x, forwardFlow g t x = -forwardFlow g t (-x) := fun t ht x ↦ by
      have hsol : ODE.IsGlobalForwardODESol g univ (-x) (fun s ↦ -forwardFlow g s x) :=
        ⟨by simp, fun _ _ ↦ trivial, fun s hs ↦ by
          have hd := (hasDerivWithinAt_forwardFlow hfc_g x hs).neg
          have hfn : (-fun s ↦ forwardFlow g s x) = (fun s ↦ -forwardFlow g s x) := rfl
          rw [hfn, ← hg_neg] at hd
          exact hd⟩
      linarith [eq_forwardFlow_of_isGlobalForwardODESol hlip_g hsol ht]
    have hlt_neg : -ρ < forwardFlow g h (-ρ) :=
      lt_forwardFlow_of_mem_Ioo hlip_g hfc_g (b := -a) (a := 0)
        (by rw [planarRadialDrift_apply]; ring) (planarRadialDrift_zero a)
        (fun y hy ↦ by
          have hp := planarRestoringSpeed_pos (ρ := -y) ha0 ha1
            ⟨by linarith [hy.2], by linarith [hy.1]⟩
          rw [planarRestoringSpeed_eq_neg_drift, show planarRadialDrift a (-y) = g (-y) from rfl,
            hg_neg, neg_neg] at hp
          exact hp)
        hh ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
    have heq := h_eq h hh.le ρ
    dsimp only [φ, Φ]; linarith
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ, Φ]; rw [forwardFlow_eq_self_of_apply_eq_zero hlip_g (planarRadialDrift_zero a),
      sub_self]
  have hφa : φ a = 0 := by
    dsimp only [φ, Φ]; rw [forwardFlow_eq_self_of_apply_eq_zero hlip_g
      (planarRadialDrift_eq_zero_of_eq a), sub_self]
  have hε_pos : 0 < ε_star := by
    have hmid : a / 2 ∈ Ioo 0 a := ⟨by linarith, by linarith⟩
    exact (hφ_pos _ hmid).trans_le (hε_great.2 ⟨a / 2, Ioo_subset_Icc_self hmid, rfl⟩)
  obtain ⟨ρ_star, hρ_star_mem, hρ_star_eq⟩ := hε_great.1
  have hρ_star_Ioo : ρ_star ∈ Ioo 0 a :=
    ⟨hρ_star_mem.1.lt_of_ne fun h0 ↦ by rw [← h0, hφ0] at hρ_star_eq; linarith,
     hρ_star_mem.2.lt_of_ne fun ha_eq ↦ by rw [ha_eq, hφa] at hρ_star_eq; linarith⟩
  have h_Ioo_eq : sSup (φ '' Ioo 0 a) = ε_star :=
    le_antisymm (csSup_le ((nonempty_Ioo.mpr ha0).image _) fun _ ⟨ρ, hρ, hy⟩ ↦
      hy ▸ hε_great.2 ⟨ρ, Ioo_subset_Icc_self hρ, rfl⟩)
      (le_csSup (hε_great.bddAbove.mono (image_mono Ioo_subset_Icc_self))
        ⟨ρ_star, hρ_star_Ioo, hρ_star_eq⟩)
  have hupp : ∀ ε : ℝ, 0 ≤ ε → (∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      CompactlyContained K (discreteBasin F {0}) ∧
      closure (discreteReachableSet F ε {0}) ⊆ K) → ε ≤ ε_star := by
    intro ε _ ⟨K, hK, hsub⟩
    by_contra! hgt
    let ε' : ℝ := (ε_star + ε) / 2
    have hε'_gt : ε_star < ε' := by dsimp [ε']; linarith
    have hε'_lt : ε' < ε := by dsimp [ε']; linarith
    have hε'_pos : 0 < ε' := hε_pos.trans hε'_gt
    let δ : ℝ := ε' - ε_star
    have hδ_pos : 0 < δ := sub_pos.mpr hε'_gt
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    let ρseq : ℕ → ℝ := Nat.rec 0 fun _ r ↦ Φ r + ε'
    let xseq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ρseq k • e
    have hρ_nonneg : ∀ k : ℕ, 0 ≤ ρseq k := fun k ↦ by
      induction k with
      | zero => simp [ρseq]
      | succ k ih =>
        have hΦ_nn : 0 ≤ Φ (ρseq k) :=
          (forwardFlow_eq_self_of_apply_eq_zero hlip_g (planarRadialDrift_zero a) h) ▸
            monotone_forwardFlow hlip_g hfc_g hh.le ih
        dsimp [ρseq]; linarith
    have hx_lt_a : ∀ k : ℕ, ρseq k < a := fun k ↦ by
      have horb : xseq k ∈ discreteExactReachable F ε {0} k := by
        rw [mem_discreteExactReachable_iff_orbit (hε'_pos.trans hε'_lt)]
        refine ⟨xseq, by simp [xseq, ρseq], rfl, fun j _ ↦ ?_⟩
        have hFj : F (xseq j) = Φ (ρseq j) • e := by
          rcases (hρ_nonneg j).eq_or_lt with hj0 | hj_pos
          · dsimp only [xseq]; rw [← hj0, zero_smul]
            have hf0 : F 0 = 0 := by
              have hsol : ODE.IsGlobalForwardODESol f univ 0
                  (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) :=
                ⟨rfl, fun _ _ ↦ trivial, fun s _ ↦ by
                  simpa [f, planarRadialField_zero] using
                    (hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt⟩
              exact (eq_forwardFlow_of_isGlobalForwardODESol hlip_f hsol hh.le).symm
            have hΦ0 : Φ 0 = 0 :=
              forwardFlow_eq_self_of_apply_eq_zero hlip_g (planarRadialDrift_zero a) h
            rw [hf0, hΦ0, zero_smul]
          · dsimp only [xseq, F]
            have hne : ρseq j • e ≠ 0 := smul_ne_zero hj_pos.ne'
              (by intro h0; rw [h0, norm_zero] at he; linarith)
            rw [forwardFlow_planarRadialField_eq_smul ha0 ha1 hh.le hne, norm_smul,
              Real.norm_of_nonneg hj_pos.le, he, mul_one, smul_smul,
              div_mul_cancel₀ _ hj_pos.ne']
        change ‖(Φ (ρseq j) + ε') • e - F (xseq j)‖ < ε
        rw [hFj, ← sub_smul, norm_smul, he, mul_one, add_sub_cancel_left,
          Real.norm_of_nonneg hε'_pos.le]
        exact hε'_lt
      have hmem := hK.subset (hsub (subset_closure (mem_discreteReachableSet_iff.mpr ⟨k, horb⟩)))
      rwa [hdbas, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hρ_nonneg k), he, mul_one]
        at hmem
    have hρ_inc : ∀ k : ℕ, k * δ ≤ ρseq k := fun k ↦ by
      induction k with
      | zero => simp [ρseq]
      | succ k ih =>
        dsimp [ρseq]
        have hle : ρseq k - Φ (ρseq k) ≤ ε_star :=
          hε_great.2 ⟨ρseq k, ⟨hρ_nonneg k, (hx_lt_a k).le⟩, rfl⟩
        push_cast; dsimp [δ]; linarith
    let N : ℕ := ⌊a / δ⌋₊ + 1
    have hN : a < (N : ℝ) * δ := by
      have := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (a / δ))
      dsimp [N]; push_cast; linarith
    linarith [hρ_inc N, hx_lt_a N]
  have hlow : ∀ ε ∈ Ioo 0 ε_star, ENNReal.ofReal ε ≤ discreteIntensityENNReal F {0} := by
    intro ε hε
    have htrap : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ_star,
        closedBall (F x) ε ⊆ interior (closedBall 0 ρ_star) := by
      intro x hx y hy
      rw [interior_closedBall 0 hρ_star_Ioo.1.ne', mem_ball_zero_iff]
      rw [mem_closedBall_zero_iff] at hx
      rw [mem_closedBall, dist_eq_norm] at hy
      have hFx : ‖F x‖ = Φ ‖x‖ := norm_forwardFlow_planarRadialField ha0 ha1 hh.le x
      have hΦ_le : Φ ‖x‖ ≤ Φ ρ_star := monotone_forwardFlow hlip_g hfc_g hh.le hx
      have hy_le : ‖y‖ ≤ ‖F x‖ + ε := by
        have htri := norm_add_le (y - F x) (F x)
        rw [sub_add_cancel] at htri
        linarith
      dsimp only [φ] at hρ_star_eq
      linarith [hρ_star_eq, hε.2]
    have hbas : closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ_star ⊆ discreteBasin F {0} := by
      rw [hdbas]; exact closedBall_subset_ball hρ_star_Ioo.2
    exact (ofReal_le_discreteIntensityENNReal_of_trapping hF_cont hAd
      (isCompact_closedBall 0 ρ_star) (singleton_subset_iff.mpr (by
        rw [interior_closedBall 0 hρ_star_Ioo.1.ne']; exact mem_ball_self hρ_star_Ioo.1))
      hbas hε.1.le htrap).2
  have hne : discreteIntensityENNReal F {0} ≠ ⊤ := by
    intro htop
    obtain ⟨K, hK, hsub⟩ := admissible_of_lt_discreteIntensityENNReal (F := F) (A := {0})
      (ε := ε_star + 1) (by linarith [hε_pos]) (htop ▸ ENNReal.ofReal_lt_top)
    exact absurd (hupp (ε_star + 1) (by linarith) ⟨K, hK, hsub⟩) (not_le_of_gt (lt_add_one ε_star))
  have hlow_real : ε_star ≤ discreteIntensity F {0} :=
    le_of_forall_lt_imp_le_of_dense fun ε hε ↦ by
      rcases le_or_gt ε 0 with hle0 | hpos
      · exact le_trans hle0 (discreteIntensity_nonneg F {0})
      · exact (ENNReal.ofReal_le_iff_le_toReal hne).mp (hlow ε ⟨hpos, hε⟩)
  have hupp_real : discreteIntensity F {0} ≤ ε_star :=
    discreteIntensity_le_of_forall hε_pos.le hupp
  have h_eq : sampledIntensity f h {0} = ε_star := le_antisymm hupp_real hlow_real
  exact ⟨h_eq, h_eq.trans h_Ioo_eq.symm⟩

end PlanarRadialIntensity

end Papers.arxiv_2608_02933
