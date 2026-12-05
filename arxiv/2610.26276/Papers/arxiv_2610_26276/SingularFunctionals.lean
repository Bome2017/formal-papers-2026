module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, Tapio Helin, Sean Holman,
   Shubham R. Jathar, Jesse Railo, "Singular Stability Estimates for Passive Gamma Emission
   Tomography of Spent Nuclear Fuel", arXiv:2610.26276, https://arxiv.org/abs/2610.26276.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_2610_26276.Tangency

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Singular Functionals, Seminorm Space, and Square-Root Asymptotics

Formalizes the singular space $\mathcal{V}_\tau$, the one-sided limit functionals $\Phi_D$ and
$\Phi_N$ (`def:functionals`), their linearity and seminorm properties (`rm:seminorm`), the Section 5
square-root coordinate identities $\varphi_+(\gamma) = H(\omega_0 + \epsilon_\tau \gamma^2)$ and
$\varphi_-(\gamma) = H(\omega_0 - \epsilon_\tau \gamma^2)$, and a general square-root singular limit
criterion `hasSingularLimits_of_sqrt_decomp` from `arXiv:2610.26276` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26276.RodGeometry.InSingularSpace`
- `Papers.arxiv_2610_26276.RodGeometry.phiD`, `Papers.arxiv_2610_26276.RodGeometry.phiN`
- `Papers.arxiv_2610_26276.RodGeometry.localSeminorm`
- `Papers.arxiv_2610_26276.RodGeometry.hasSingularLimits_of_sqrt_decomp`

## Source correspondence

- `Article.tex:1076-1129` (`\label{def:functionals}`, `\eqref{eq:PhiD-def}`,
  `\eqref{eq:PhiN-def}`): `InSingularSpace`, `phiD`, `phiN`, `singularSubspace`,
  `localSeminorm`.
- `Article.tex:1753-1772` (`\eqref{eq:num_lim_PhiD}`, `\eqref{eq:num_lim_PhiN}`): `varphiPlus`,
  `varphiMinus`, `tendsto_half_deriv_varphiPlus`,
  `tendsto_quarter_second_deriv_varphiPlus_add_varphiMinus`.

## Formalization Notes

- `Article.tex:1767` (`\eqref{eq:num_lim_PhiN}`): In `\eqref{eq:PhiN-def}` (`Article.tex:1103`),
  $\Phi_N[H]$ carries an outer minus sign, whereas the Section 5 display equates
  $\lim_{\gamma \to 0^+}\bigl(\frac{1}{4}\varphi_+''(\gamma) +
  \frac{1}{4\gamma}\varphi_-'(\gamma)\bigr)$ to $+\Phi_N[H]$ instead of $-\Phi_N[H]$. Under
  `\eqref{eq:PhiN-def}`, this limit equals $-\Phi_N[H]$
  (`tendsto_quarter_second_deriv_varphiPlus_add_varphiMinus`); see `SingularAsymptotics.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_26276

open Filter Real Set Topology

section SingularSideFilters

namespace RodGeometry
variable (G : RodGeometry)

/-- Singular (intersecting) angular side $\{\omega \in \mathbb{R} :
\epsilon_\tau(\omega - \omega_0) > 0\}$. -/
noncomputable def singSideSet (m : Fin G.K) (ψ ω₀ : ℝ) : Set ℝ :=
  {ω : ℝ | 0 < G.singSide m ψ ω₀ * (ω - ω₀)}

/-- Non-intersecting angular side $\{\omega \in \mathbb{R} :
\epsilon_\tau(\omega - \omega_0) < 0\}$. -/
noncomputable def nonSingSideSet (m : Fin G.K) (ψ ω₀ : ℝ) : Set ℝ :=
  {ω : ℝ | G.singSide m ψ ω₀ * (ω - ω₀) < 0}

/-- Definitional unfolding of `RodGeometry.singSideSet`. -/
theorem singSideSet_def (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.singSideSet m ψ ω₀ = {ω : ℝ | 0 < G.singSide m ψ ω₀ * (ω - ω₀)} := by rfl

/-- Membership characterization for `RodGeometry.singSideSet`. -/
@[simp, grind =]
theorem mem_singSideSet_iff (m : Fin G.K) (ψ ω₀ ω : ℝ) :
    ω ∈ G.singSideSet m ψ ω₀ ↔ 0 < G.singSide m ψ ω₀ * (ω - ω₀) := by
  rw [singSideSet_def, Set.mem_ofPred_eq]

/-- Definitional unfolding of `RodGeometry.nonSingSideSet`. -/
theorem nonSingSideSet_def (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.nonSingSideSet m ψ ω₀ = {ω : ℝ | G.singSide m ψ ω₀ * (ω - ω₀) < 0} := by rfl

/-- Membership characterization for `RodGeometry.nonSingSideSet`. -/
@[simp, grind =]
theorem mem_nonSingSideSet_iff (m : Fin G.K) (ψ ω₀ ω : ℝ) :
    ω ∈ G.nonSingSideSet m ψ ω₀ ↔ G.singSide m ψ ω₀ * (ω - ω₀) < 0 := by
  rw [nonSingSideSet_def, Set.mem_ofPred_eq]

/-- When $\epsilon_\tau = 1$, `singSideSet` is $(\omega_0, \infty)$. -/
theorem singSideSet_eq_Ioi (m : Fin G.K) {ψ ω₀ : ℝ} (h : G.singSide m ψ ω₀ = 1) :
    G.singSideSet m ψ ω₀ = Set.Ioi ω₀ := by
  ext ω; simp [h, sub_pos]

/-- When $\epsilon_\tau = -1$, `singSideSet` is $(-\infty, \omega_0)$. -/
theorem singSideSet_eq_Iio (m : Fin G.K) {ψ ω₀ : ℝ} (h : G.singSide m ψ ω₀ = -1) :
    G.singSideSet m ψ ω₀ = Set.Iio ω₀ := by
  ext ω; simp [h]

/-- When $\epsilon_\tau = 1$, `nonSingSideSet` is $(-\infty, \omega_0)$. -/
theorem nonSingSideSet_eq_Iio (m : Fin G.K) {ψ ω₀ : ℝ} (h : G.singSide m ψ ω₀ = 1) :
    G.nonSingSideSet m ψ ω₀ = Set.Iio ω₀ := by
  ext ω; simp [h]

/-- When $\epsilon_\tau = -1$, `nonSingSideSet` is $(\omega_0, \infty)$. -/
theorem nonSingSideSet_eq_Ioi (m : Fin G.K) {ψ ω₀ : ℝ} (h : G.singSide m ψ ω₀ = -1) :
    G.nonSingSideSet m ψ ω₀ = Set.Ioi ω₀ := by
  ext ω; simp [h]

/-- One-sided approach filter $\omega \to \omega_0^{\epsilon_\tau}$ from the intersecting side. -/
noncomputable def singSideFilter (m : Fin G.K) (ψ ω₀ : ℝ) : Filter ℝ :=
  𝓝[G.singSideSet m ψ ω₀] ω₀

/-- One-sided approach filter $\omega \to \omega_0^{-\epsilon_\tau}$ from the
non-intersecting side. -/
noncomputable def nonSingSideFilter (m : Fin G.K) (ψ ω₀ : ℝ) : Filter ℝ :=
  𝓝[G.nonSingSideSet m ψ ω₀] ω₀

/-- Definitional unfolding of `RodGeometry.singSideFilter`. -/
theorem singSideFilter_def (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.singSideFilter m ψ ω₀ = 𝓝[G.singSideSet m ψ ω₀] ω₀ := by rfl

/-- Definitional unfolding of `RodGeometry.nonSingSideFilter`. -/
theorem nonSingSideFilter_def (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.nonSingSideFilter m ψ ω₀ = 𝓝[G.nonSingSideSet m ψ ω₀] ω₀ := by rfl

/-- When $\epsilon_\tau = 1$, `singSideFilter` is `𝓝[>] ω₀`. -/
theorem singSideFilter_eq_nhdsGT (m : Fin G.K) {ψ ω₀ : ℝ} (h : G.singSide m ψ ω₀ = 1) :
    G.singSideFilter m ψ ω₀ = 𝓝[>] ω₀ := by
  rw [singSideFilter_def, G.singSideSet_eq_Ioi m h]

/-- When $\epsilon_\tau = -1$, `singSideFilter` is `𝓝[<] ω₀`. -/
theorem singSideFilter_eq_nhdsLT (m : Fin G.K) {ψ ω₀ : ℝ} (h : G.singSide m ψ ω₀ = -1) :
    G.singSideFilter m ψ ω₀ = 𝓝[<] ω₀ := by
  rw [singSideFilter_def, G.singSideSet_eq_Iio m h]

/-- `RodGeometry.singSideFilter` is nontrivial (`NeBot`). -/
theorem neBot_singSideFilter (m : Fin G.K) (ψ ω₀ : ℝ) :
    (G.singSideFilter m ψ ω₀).NeBot := by
  rcases G.singSide_mem_pair m ψ ω₀ with h | h
  · rw [G.singSideFilter_eq_nhdsGT m h]; infer_instance
  · rw [G.singSideFilter_eq_nhdsLT m (by simpa using h)]; infer_instance

/-- `RodGeometry.nonSingSideFilter` is nontrivial (`NeBot`). -/
theorem neBot_nonSingSideFilter (m : Fin G.K) (ψ ω₀ : ℝ) :
    (G.nonSingSideFilter m ψ ω₀).NeBot := by
  rcases G.singSide_mem_pair m ψ ω₀ with h | h
  · rw [nonSingSideFilter_def, G.nonSingSideSet_eq_Iio m h]; infer_instance
  · rw [nonSingSideFilter_def, G.nonSingSideSet_eq_Ioi m (by simpa using h)]; infer_instance

/-- `RodGeometry.singSideFilter` is stronger than `𝓝 ω₀`. -/
theorem singSideFilter_le_nhds (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.singSideFilter m ψ ω₀ ≤ 𝓝 ω₀ :=
  nhdsWithin_le_nhds

/-- `RodGeometry.nonSingSideFilter` is stronger than `𝓝 ω₀`. -/
theorem nonSingSideFilter_le_nhds (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.nonSingSideFilter m ψ ω₀ ≤ 𝓝 ω₀ :=
  nhdsWithin_le_nhds

/-- Eventually along `singSideFilter`, $\omega \in I_\tau^\circ$ and
$0 < \epsilon_\tau(\omega - \omega_0)$. -/
theorem eventually_mem_puncturedWindow_singSideFilter (m : Fin G.K) (ψ ω₀ : ℝ) :
    ∀ᶠ ω in G.singSideFilter m ψ ω₀,
      ω ∈ G.puncturedWindow m ψ ω₀ ∧ ω ∈ G.singSideSet m ψ ω₀ := by
  rw [singSideFilter_def]
  have hball : Metric.ball ω₀ (G.angularWindow m ψ ω₀) ∈ 𝓝 ω₀ :=
    Metric.ball_mem_nhds ω₀ (G.angularWindow_pos m ψ ω₀)
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with ω hω_ball hω_side
  rw [Metric.mem_ball, Real.dist_eq] at hω_ball
  rw [G.mem_singSideSet_iff] at hω_side
  have hne : ω - ω₀ ≠ 0 := fun h ↦ by simp [h] at hω_side
  exact ⟨(G.mem_puncturedWindow_iff m ψ ω₀ ω).mpr ⟨abs_pos.mpr hne, hω_ball⟩, hω_side⟩

/-- Eventually along `singSideFilter`, the reflected angle $2\omega_0 - \omega$ lies in
$I_\tau^\circ$ and on the non-intersecting side. -/
theorem eventually_reflect_mem_puncturedWindow_singSideFilter (m : Fin G.K) (ψ ω₀ : ℝ) :
    ∀ᶠ ω in G.singSideFilter m ψ ω₀,
      2 * ω₀ - ω ∈ G.puncturedWindow m ψ ω₀ ∧ 2 * ω₀ - ω ∈ G.nonSingSideSet m ψ ω₀ := by
  filter_upwards [G.eventually_mem_puncturedWindow_singSideFilter m ψ ω₀] with ω hω
  rw [G.mem_puncturedWindow_iff] at hω ⊢
  rw [G.mem_singSideSet_iff] at hω
  rw [G.mem_nonSingSideSet_iff]
  have heq : 2 * ω₀ - ω - ω₀ = -(ω - ω₀) := by ring
  rw [heq, abs_neg, mul_neg, neg_lt_zero]
  exact ⟨hω.1, hω.2⟩

/-- Eventually along `nonSingSideFilter`, $\omega \in I_\tau^\circ$ and
$\epsilon_\tau(\omega - \omega_0) < 0$. -/
theorem eventually_mem_puncturedWindow_nonSingSideFilter (m : Fin G.K) (ψ ω₀ : ℝ) :
    ∀ᶠ ω in G.nonSingSideFilter m ψ ω₀,
      ω ∈ G.puncturedWindow m ψ ω₀ ∧ ω ∈ G.nonSingSideSet m ψ ω₀ := by
  rw [nonSingSideFilter_def]
  have hball : Metric.ball ω₀ (G.angularWindow m ψ ω₀) ∈ 𝓝 ω₀ :=
    Metric.ball_mem_nhds ω₀ (G.angularWindow_pos m ψ ω₀)
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with ω hω_ball hω_side
  rw [Metric.mem_ball, Real.dist_eq] at hω_ball
  rw [G.mem_nonSingSideSet_iff] at hω_side
  have hne : ω - ω₀ ≠ 0 := fun h ↦ by simp [h] at hω_side
  exact ⟨(G.mem_puncturedWindow_iff m ψ ω₀ ω).mpr ⟨abs_pos.mpr hne, hω_ball⟩, hω_side⟩

end RodGeometry
end SingularSideFilters

section FunctionalsAndSeminorm

namespace RodGeometry
variable (G : RodGeometry)

/-- Pre-limit integrand $\epsilon_\tau |\omega - \omega_0|^{1/2} H'(\omega)$ defining $\Phi_D[H]$
(`eq:PhiD-def`). -/
noncomputable def phiDIntegrand (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) (ω : ℝ) : ℝ :=
  G.singSide m ψ ω₀ * Real.sqrt |ω - ω₀| * deriv H ω

/-- Pre-limit integrand $-\bigl(|\omega - \omega_0| H''(\omega) + \frac{\epsilon_\tau}{2}
(H'(\omega) - H'(2\omega_0 - \omega))\bigr)$ defining $\Phi_N[H]$ (`eq:PhiN-def`). -/
noncomputable def phiNIntegrand (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) (ω : ℝ) : ℝ :=
  -(|ω - ω₀| * deriv (deriv H) ω +
    (G.singSide m ψ ω₀ / 2) * (deriv H ω - deriv H (2 * ω₀ - ω)))

/-- Pointwise evaluation of `RodGeometry.phiDIntegrand`. -/
@[simp, grind =]
theorem phiDIntegrand_apply (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) (ω : ℝ) :
    G.phiDIntegrand m ψ ω₀ H ω = G.singSide m ψ ω₀ * Real.sqrt |ω - ω₀| * deriv H ω := by rfl

/-- Pointwise evaluation of `RodGeometry.phiNIntegrand`. -/
@[simp, grind =]
theorem phiNIntegrand_apply (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) (ω : ℝ) :
    G.phiNIntegrand m ψ ω₀ H ω =
      -(|ω - ω₀| * deriv (deriv H) ω +
        (G.singSide m ψ ω₀ / 2) * (deriv H ω - deriv H (2 * ω₀ - ω))) := by rfl

/-- Membership in the singular space $\mathcal{V}_\tau$ (`def:functionals`):
$H \in C^2(I_\tau^\circ)$ and the one-sided limits defining $\Phi_D[H]$ and $\Phi_N[H]$
exist in $\mathbb{R}$. -/
def InSingularSpace (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 H (G.puncturedWindow m ψ ω₀) ∧
    (∃ lD : ℝ, Tendsto (G.phiDIntegrand m ψ ω₀ H) (G.singSideFilter m ψ ω₀) (𝓝 lD)) ∧
    (∃ lN : ℝ, Tendsto (G.phiNIntegrand m ψ ω₀ H) (G.singSideFilter m ψ ω₀) (𝓝 lN))

/-- Definitional unfolding of `RodGeometry.InSingularSpace`. -/
theorem inSingularSpace_iff (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) :
    G.InSingularSpace m ψ ω₀ H ↔
      ContDiffOn ℝ 2 H (G.puncturedWindow m ψ ω₀) ∧
        (∃ lD : ℝ, Tendsto (G.phiDIntegrand m ψ ω₀ H) (G.singSideFilter m ψ ω₀) (𝓝 lD)) ∧
        (∃ lN : ℝ, Tendsto (G.phiNIntegrand m ψ ω₀ H) (G.singSideFilter m ψ ω₀) (𝓝 lN)) := by
  rfl

/-- Singular Dirichlet functional $\Phi_D[H]$ (`eq:PhiD-def`). -/
noncomputable def phiD (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) : ℝ :=
  Filter.limUnder (G.singSideFilter m ψ ω₀) (G.phiDIntegrand m ψ ω₀ H)

/-- Singular Neumann functional $\Phi_N[H]$ (`eq:PhiN-def`). -/
noncomputable def phiN (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) : ℝ :=
  Filter.limUnder (G.singSideFilter m ψ ω₀) (G.phiNIntegrand m ψ ω₀ H)

/-- Local singular seminorm $\|H\|_\tau := |\Phi_D[H]| + |\Phi_N[H]|$ (`eq:seminorm`). -/
noncomputable def localSeminorm (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) : ℝ :=
  |G.phiD m ψ ω₀ H| + |G.phiN m ψ ω₀ H|

/-- Evaluation of `RodGeometry.localSeminorm`. -/
@[simp, grind =]
theorem localSeminorm_apply (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) :
    G.localSeminorm m ψ ω₀ H = |G.phiD m ψ ω₀ H| + |G.phiN m ψ ω₀ H| := by rfl

/-- Evaluating `phiD` from any finite one-sided limit of `phiDIntegrand`. -/
theorem phiD_eq_of_tendsto {m : Fin G.K} {ψ ω₀ : ℝ} {H : ℝ → ℝ} {lD : ℝ}
    (h : Tendsto (G.phiDIntegrand m ψ ω₀ H) (G.singSideFilter m ψ ω₀) (𝓝 lD)) :
    G.phiD m ψ ω₀ H = lD := by
  have := G.neBot_singSideFilter m ψ ω₀
  exact h.limUnder_eq

/-- Evaluating `phiN` from any finite one-sided limit of `phiNIntegrand`. -/
theorem phiN_eq_of_tendsto {m : Fin G.K} {ψ ω₀ : ℝ} {H : ℝ → ℝ} {lN : ℝ}
    (h : Tendsto (G.phiNIntegrand m ψ ω₀ H) (G.singSideFilter m ψ ω₀) (𝓝 lN)) :
    G.phiN m ψ ω₀ H = lN := by
  have := G.neBot_singSideFilter m ψ ω₀
  exact h.limUnder_eq

/-- Characterization `Tendsto (phiDIntegrand ... H) ... (𝓝 (phiD ... H))` when
$H \in \mathcal{V}_\tau$. -/
theorem tendsto_phiD {m : Fin G.K} {ψ ω₀ : ℝ} {H : ℝ → ℝ} (hH : G.InSingularSpace m ψ ω₀ H) :
    Tendsto (G.phiDIntegrand m ψ ω₀ H) (G.singSideFilter m ψ ω₀) (𝓝 (G.phiD m ψ ω₀ H)) := by
  obtain ⟨lD, hlD⟩ := ((G.inSingularSpace_iff m ψ ω₀ H).mp hH).2.1
  rwa [G.phiD_eq_of_tendsto hlD]

/-- Characterization `Tendsto (phiNIntegrand ... H) ... (𝓝 (phiN ... H))` when
$H \in \mathcal{V}_\tau$. -/
theorem tendsto_phiN {m : Fin G.K} {ψ ω₀ : ℝ} {H : ℝ → ℝ} (hH : G.InSingularSpace m ψ ω₀ H) :
    Tendsto (G.phiNIntegrand m ψ ω₀ H) (G.singSideFilter m ψ ω₀) (𝓝 (G.phiN m ψ ω₀ H)) := by
  obtain ⟨lN, hlN⟩ := ((G.inSingularSpace_iff m ψ ω₀ H).mp hH).2.2
  rwa [G.phiN_eq_of_tendsto hlN]

private lemma differentiableAt_of_contDiffOn_open {s : Set ℝ} (hs : IsOpen s) {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H s) {ω : ℝ} (hω : ω ∈ s) :
    DifferentiableAt ℝ H ω ∧ DifferentiableAt ℝ (deriv H) ω := by
  have h1 : DifferentiableOn ℝ H s := hH.differentiableOn (by decide)
  have hd : ContDiffOn ℝ 1 (deriv H) s :=
    hH.deriv_of_isOpen hs one_add_one_eq_two.le
  have h2 : DifferentiableOn ℝ (deriv H) s := hd.differentiableOn one_ne_zero
  exact ⟨h1.differentiableAt (hs.mem_nhds hω), h2.differentiableAt (hs.mem_nhds hω)⟩

private lemma deriv_add_eq_of_contDiffOn_open {s : Set ℝ} (hs : IsOpen s) {H₁ H₂ : ℝ → ℝ}
    (h₁ : ContDiffOn ℝ 2 H₁ s) (h₂ : ContDiffOn ℝ 2 H₂ s) {ω : ℝ} (hω : ω ∈ s) :
    deriv (H₁ + H₂) ω = deriv H₁ ω + deriv H₂ ω ∧
      deriv (deriv (H₁ + H₂)) ω = deriv (deriv H₁) ω + deriv (deriv H₂) ω := by
  have hd1 (y : ℝ) (hy : y ∈ s) := differentiableAt_of_contDiffOn_open hs h₁ hy
  have hd2 (y : ℝ) (hy : y ∈ s) := differentiableAt_of_contDiffOn_open hs h₂ hy
  refine ⟨deriv_add (hd1 ω hω).1 (hd2 ω hω).1, ?_⟩
  have hev : (fun y ↦ deriv (H₁ + H₂) y) =ᶠ[𝓝 ω] fun y ↦ deriv H₁ y + deriv H₂ y := by
    filter_upwards [hs.mem_nhds hω] with y hy
    exact deriv_add (hd1 y hy).1 (hd2 y hy).1
  rw [hev.deriv_eq, show (fun y ↦ deriv H₁ y + deriv H₂ y) = deriv H₁ + deriv H₂ from rfl,
    deriv_add (hd1 ω hω).2 (hd2 ω hω).2]

private lemma deriv_smul_eq_of_contDiffOn_open {s : Set ℝ} (hs : IsOpen s) (c : ℝ) {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H s) {ω : ℝ} (hω : ω ∈ s) :
    deriv (c • H) ω = c * deriv H ω ∧
      deriv (deriv (c • H)) ω = c * deriv (deriv H) ω := by
  have hd (y : ℝ) (hy : y ∈ s) := differentiableAt_of_contDiffOn_open hs hH hy
  have hsmul1 : ∀ y ∈ s, deriv (c • H) y = c * deriv H y := fun y hy ↦ by
    change deriv (fun z ↦ c * H z) y = c * deriv H y
    exact deriv_const_mul c (hd y hy).1
  refine ⟨hsmul1 ω hω, ?_⟩
  have hev : (fun y ↦ deriv (c • H) y) =ᶠ[𝓝 ω] fun y ↦ c * deriv H y := by
    filter_upwards [hs.mem_nhds hω] with y hy
    exact hsmul1 y hy
  rw [hev.deriv_eq, deriv_const_mul c (hd ω hω).2]

private lemma deriv_congr_of_isOpen {s : Set ℝ} (hs : IsOpen s) {H₁ H₂ : ℝ → ℝ}
    (heq : Set.EqOn H₁ H₂ s) {ω : ℝ} (hω : ω ∈ s) :
    deriv H₁ ω = deriv H₂ ω ∧ deriv (deriv H₁) ω = deriv (deriv H₂) ω := by
  have hev : H₁ =ᶠ[𝓝 ω] H₂ := by
    filter_upwards [hs.mem_nhds hω] with y hy; exact heq hy
  have hev' : deriv H₁ =ᶠ[𝓝 ω] deriv H₂ := by
    filter_upwards [hs.mem_nhds hω] with y hy
    have hy' : H₁ =ᶠ[𝓝 y] H₂ := by filter_upwards [hs.mem_nhds hy] with z hz; exact heq hz
    exact hy'.deriv_eq
  exact ⟨hev.deriv_eq, hev'.deriv_eq⟩

/-- Congruence of `InSingularSpace`, `phiD`, and `phiN` under equality on $I_\tau^\circ$
(and even on any smaller open punctured window $(\omega_0 - \delta', \omega_0 + \delta') \setminus
\{\omega_0\}$ once $H_1, H_2 \in C^2(I_\tau^\circ)$). -/
theorem phiD_congr_window {m : Fin G.K} {ψ ω₀ δ' : ℝ} (hδ' : 0 < δ') {H₁ H₂ : ℝ → ℝ}
    (heq : Set.EqOn H₁ H₂ (Set.Ioo (ω₀ - δ') (ω₀ + δ') \ {ω₀})) :
    G.phiD m ψ ω₀ H₁ = G.phiD m ψ ω₀ H₂ := by
  let V := Set.Ioo (ω₀ - δ') (ω₀ + δ') \ {ω₀}
  have hV_open : IsOpen V := isOpen_Ioo.sdiff isClosed_singleton
  have hev_V : ∀ᶠ ω in G.singSideFilter m ψ ω₀, ω ∈ V ∧ 2 * ω₀ - ω ∈ V := by
    rw [singSideFilter_def]
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds ω₀ hδ'),
      G.eventually_mem_puncturedWindow_singSideFilter m ψ ω₀] with ω hball hmem
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
    have hne : ω ≠ ω₀ := fun h ↦ by
      have := (G.mem_puncturedWindow_iff m ψ ω₀ ω).mp hmem.1 |>.1
      simp [h] at this
    refine ⟨⟨⟨by linarith [hball.1], by linarith [hball.2]⟩, hne⟩,
      ⟨⟨by linarith [hball.2], by linarith [hball.1]⟩,
        fun h ↦ hne (by rw [Set.mem_singleton_iff] at h; linarith)⟩⟩
  have hev_D : G.phiDIntegrand m ψ ω₀ H₁ =ᶠ[G.singSideFilter m ψ ω₀]
      G.phiDIntegrand m ψ ω₀ H₂ := by
    filter_upwards [hev_V] with ω hω
    simp only [phiDIntegrand_apply, (deriv_congr_of_isOpen hV_open heq hω.1).1]
  exact congrArg Filter.lim (Filter.map_congr hev_D)

/-- Restriction invariance of `phiN` on any smaller open punctured neighborhood of $\omega_0$. -/
theorem phiN_congr_window {m : Fin G.K} {ψ ω₀ δ' : ℝ} (hδ' : 0 < δ') {H₁ H₂ : ℝ → ℝ}
    (heq : Set.EqOn H₁ H₂ (Set.Ioo (ω₀ - δ') (ω₀ + δ') \ {ω₀})) :
    G.phiN m ψ ω₀ H₁ = G.phiN m ψ ω₀ H₂ := by
  let V := Set.Ioo (ω₀ - δ') (ω₀ + δ') \ {ω₀}
  have hV_open : IsOpen V := isOpen_Ioo.sdiff isClosed_singleton
  have hev_V : ∀ᶠ ω in G.singSideFilter m ψ ω₀, ω ∈ V ∧ 2 * ω₀ - ω ∈ V := by
    rw [singSideFilter_def]
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds ω₀ hδ'),
      G.eventually_mem_puncturedWindow_singSideFilter m ψ ω₀] with ω hball hmem
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
    have hne : ω ≠ ω₀ := fun h ↦ by
      have := (G.mem_puncturedWindow_iff m ψ ω₀ ω).mp hmem.1 |>.1
      simp [h] at this
    refine ⟨⟨⟨by linarith [hball.1], by linarith [hball.2]⟩, hne⟩,
      ⟨⟨by linarith [hball.2], by linarith [hball.1]⟩,
        fun h ↦ hne (by rw [Set.mem_singleton_iff] at h; linarith)⟩⟩
  have hev_N : G.phiNIntegrand m ψ ω₀ H₁ =ᶠ[G.singSideFilter m ψ ω₀]
      G.phiNIntegrand m ψ ω₀ H₂ := by
    filter_upwards [hev_V] with ω hω
    have hc1 := deriv_congr_of_isOpen hV_open heq hω.1
    have hc2 := deriv_congr_of_isOpen hV_open heq hω.2
    simp only [phiNIntegrand_apply, hc1.1, hc1.2, hc2.1]
  exact congrArg Filter.lim (Filter.map_congr hev_N)

/-- Equivalence of `InSingularSpace` under agreement on $I_\tau^\circ$. -/
theorem inSingularSpace_congr {m : Fin G.K} {ψ ω₀ : ℝ} {H₁ H₂ : ℝ → ℝ}
    (heq : Set.EqOn H₁ H₂ (G.puncturedWindow m ψ ω₀)) :
    G.InSingularSpace m ψ ω₀ H₁ ↔ G.InSingularSpace m ψ ω₀ H₂ := by
  let U := G.puncturedWindow m ψ ω₀
  have hU_open : IsOpen U := G.isOpen_puncturedWindow m ψ ω₀
  have hcongr_D : G.phiDIntegrand m ψ ω₀ H₁ =ᶠ[G.singSideFilter m ψ ω₀]
      G.phiDIntegrand m ψ ω₀ H₂ := by
    filter_upwards [G.eventually_mem_puncturedWindow_singSideFilter m ψ ω₀] with ω hω
    simp only [phiDIntegrand_apply, (deriv_congr_of_isOpen hU_open heq hω.1).1]
  have hcongr_N : G.phiNIntegrand m ψ ω₀ H₁ =ᶠ[G.singSideFilter m ψ ω₀]
      G.phiNIntegrand m ψ ω₀ H₂ := by
    filter_upwards [G.eventually_mem_puncturedWindow_singSideFilter m ψ ω₀,
      G.eventually_reflect_mem_puncturedWindow_singSideFilter m ψ ω₀] with ω hω hωr
    have hc1 := deriv_congr_of_isOpen hU_open heq hω.1
    have hc2 := deriv_congr_of_isOpen hU_open heq hωr.1
    simp only [phiNIntegrand_apply, hc1.1, hc1.2, hc2.1]
  simp only [inSingularSpace_iff]
  refine and_congr (contDiffOn_congr fun ω hω ↦ heq hω) (and_congr ?_ ?_)
  · exact exists_congr fun _ ↦ Filter.tendsto_congr' hcongr_D
  · exact exists_congr fun _ ↦ Filter.tendsto_congr' hcongr_N

/-- The zero function belongs to $\mathcal{V}_\tau$. -/
theorem inSingularSpace_zero (m : Fin G.K) (ψ ω₀ : ℝ) : G.InSingularSpace m ψ ω₀ 0 := by
  refine ⟨contDiffOn_const, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · rw [show G.phiDIntegrand m ψ ω₀ 0 = fun _ ↦ 0 from funext fun ω ↦ by simp [phiDIntegrand_apply]]
    exact tendsto_const_nhds
  · rw [show G.phiNIntegrand m ψ ω₀ 0 = fun _ ↦ 0 from funext fun ω ↦ by simp [phiNIntegrand_apply]]
    exact tendsto_const_nhds

/-- Vanishing $\Phi_D[0] = 0$. -/
@[simp]
theorem phiD_zero (m : Fin G.K) (ψ ω₀ : ℝ) : G.phiD m ψ ω₀ 0 = 0 :=
  G.phiD_eq_of_tendsto (by
    rw [show G.phiDIntegrand m ψ ω₀ 0 = fun _ ↦ 0 from
      funext fun ω ↦ by simp [phiDIntegrand_apply]]
    exact tendsto_const_nhds)

/-- Vanishing $\Phi_N[0] = 0$. -/
@[simp]
theorem phiN_zero (m : Fin G.K) (ψ ω₀ : ℝ) : G.phiN m ψ ω₀ 0 = 0 :=
  G.phiN_eq_of_tendsto (by
    rw [show G.phiNIntegrand m ψ ω₀ 0 = fun _ ↦ 0 from
      funext fun ω ↦ by simp [phiNIntegrand_apply]]
    exact tendsto_const_nhds)

/-- Closure of $\mathcal{V}_\tau$ under addition, with $\Phi_D[H_1 + H_2] = \Phi_D[H_1] +
\Phi_D[H_2]$ and $\Phi_N[H_1 + H_2] = \Phi_N[H_1] + \Phi_N[H_2]$ (`rm:seminorm`). -/
theorem inSingularSpace_add {m : Fin G.K} {ψ ω₀ : ℝ} {H₁ H₂ : ℝ → ℝ}
    (h₁ : G.InSingularSpace m ψ ω₀ H₁) (h₂ : G.InSingularSpace m ψ ω₀ H₂) :
    G.InSingularSpace m ψ ω₀ (H₁ + H₂) ∧
      G.phiD m ψ ω₀ (H₁ + H₂) = G.phiD m ψ ω₀ H₁ + G.phiD m ψ ω₀ H₂ ∧
      G.phiN m ψ ω₀ (H₁ + H₂) = G.phiN m ψ ω₀ H₁ + G.phiN m ψ ω₀ H₂ := by
  let U := G.puncturedWindow m ψ ω₀
  have hU_open : IsOpen U := G.isOpen_puncturedWindow m ψ ω₀
  have hcd : ContDiffOn ℝ 2 (H₁ + H₂) U := h₁.1.add h₂.1
  have hevD : (fun ω ↦ G.phiDIntegrand m ψ ω₀ (H₁ + H₂) ω) =ᶠ[G.singSideFilter m ψ ω₀]
      fun ω ↦ G.phiDIntegrand m ψ ω₀ H₁ ω + G.phiDIntegrand m ψ ω₀ H₂ ω := by
    filter_upwards [G.eventually_mem_puncturedWindow_singSideFilter m ψ ω₀] with ω hω
    have hd := (deriv_add_eq_of_contDiffOn_open hU_open h₁.1 h₂.1 hω.1).1
    simp only [phiDIntegrand_apply, hd]; ring
  have hevN : (fun ω ↦ G.phiNIntegrand m ψ ω₀ (H₁ + H₂) ω) =ᶠ[G.singSideFilter m ψ ω₀]
      fun ω ↦ G.phiNIntegrand m ψ ω₀ H₁ ω + G.phiNIntegrand m ψ ω₀ H₂ ω := by
    filter_upwards [G.eventually_mem_puncturedWindow_singSideFilter m ψ ω₀,
      G.eventually_reflect_mem_puncturedWindow_singSideFilter m ψ ω₀] with ω hω hωr
    have hd1 := deriv_add_eq_of_contDiffOn_open hU_open h₁.1 h₂.1 hω.1
    have hd2 := (deriv_add_eq_of_contDiffOn_open hU_open h₁.1 h₂.1 hωr.1).1
    simp only [phiNIntegrand_apply, hd1.1, hd1.2, hd2]; ring
  have htD : Tendsto (G.phiDIntegrand m ψ ω₀ (H₁ + H₂)) (G.singSideFilter m ψ ω₀)
      (𝓝 (G.phiD m ψ ω₀ H₁ + G.phiD m ψ ω₀ H₂)) :=
    ((G.tendsto_phiD h₁).add (G.tendsto_phiD h₂)).congr' hevD.symm
  have htN : Tendsto (G.phiNIntegrand m ψ ω₀ (H₁ + H₂)) (G.singSideFilter m ψ ω₀)
      (𝓝 (G.phiN m ψ ω₀ H₁ + G.phiN m ψ ω₀ H₂)) :=
    ((G.tendsto_phiN h₁).add (G.tendsto_phiN h₂)).congr' hevN.symm
  exact ⟨⟨hcd, ⟨_, htD⟩, ⟨_, htN⟩⟩, G.phiD_eq_of_tendsto htD, G.phiN_eq_of_tendsto htN⟩

/-- Closure of $\mathcal{V}_\tau$ under scalar multiplication, with
$\Phi_D[c H] = c\,\Phi_D[H]$ and $\Phi_N[c H] = c\,\Phi_N[H]$ (`rm:seminorm`). -/
theorem inSingularSpace_smul {m : Fin G.K} {ψ ω₀ : ℝ} (c : ℝ) {H : ℝ → ℝ}
    (hH : G.InSingularSpace m ψ ω₀ H) :
    G.InSingularSpace m ψ ω₀ (c • H) ∧
      G.phiD m ψ ω₀ (c • H) = c * G.phiD m ψ ω₀ H ∧
      G.phiN m ψ ω₀ (c • H) = c * G.phiN m ψ ω₀ H := by
  let U := G.puncturedWindow m ψ ω₀
  have hU_open : IsOpen U := G.isOpen_puncturedWindow m ψ ω₀
  have hcd : ContDiffOn ℝ 2 (c • H) U := contDiffOn_const.smul hH.1
  have hevD : (fun ω ↦ G.phiDIntegrand m ψ ω₀ (c • H) ω) =ᶠ[G.singSideFilter m ψ ω₀]
      fun ω ↦ c * G.phiDIntegrand m ψ ω₀ H ω := by
    filter_upwards [G.eventually_mem_puncturedWindow_singSideFilter m ψ ω₀] with ω hω
    have hd := (deriv_smul_eq_of_contDiffOn_open hU_open c hH.1 hω.1).1
    simp only [phiDIntegrand_apply, hd]; ring
  have hevN : (fun ω ↦ G.phiNIntegrand m ψ ω₀ (c • H) ω) =ᶠ[G.singSideFilter m ψ ω₀]
      fun ω ↦ c * G.phiNIntegrand m ψ ω₀ H ω := by
    filter_upwards [G.eventually_mem_puncturedWindow_singSideFilter m ψ ω₀,
      G.eventually_reflect_mem_puncturedWindow_singSideFilter m ψ ω₀] with ω hω hωr
    have hd1 := deriv_smul_eq_of_contDiffOn_open hU_open c hH.1 hω.1
    have hd2 := (deriv_smul_eq_of_contDiffOn_open hU_open c hH.1 hωr.1).1
    simp only [phiNIntegrand_apply, hd1.1, hd1.2, hd2]; ring
  have htD : Tendsto (G.phiDIntegrand m ψ ω₀ (c • H)) (G.singSideFilter m ψ ω₀)
      (𝓝 (c * G.phiD m ψ ω₀ H)) :=
    ((G.tendsto_phiD hH).const_mul c).congr' hevD.symm
  have htN : Tendsto (G.phiNIntegrand m ψ ω₀ (c • H)) (G.singSideFilter m ψ ω₀)
      (𝓝 (c * G.phiN m ψ ω₀ H)) :=
    ((G.tendsto_phiN hH).const_mul c).congr' hevN.symm
  exact ⟨⟨hcd, ⟨_, htD⟩, ⟨_, htN⟩⟩, G.phiD_eq_of_tendsto htD, G.phiN_eq_of_tendsto htN⟩

/-- Negation stability of $\mathcal{V}_\tau$. -/
theorem inSingularSpace_neg {m : Fin G.K} {ψ ω₀ : ℝ} {H : ℝ → ℝ}
    (hH : G.InSingularSpace m ψ ω₀ H) : G.InSingularSpace m ψ ω₀ (-H) := by
  have heq : (-1 : ℝ) • H = -H := by ext x; simp
  rw [← heq]; exact (G.inSingularSpace_smul (-1) hH).1

/-- Subtraction stability of $\mathcal{V}_\tau$. -/
theorem inSingularSpace_sub {m : Fin G.K} {ψ ω₀ : ℝ} {H₁ H₂ : ℝ → ℝ}
    (h₁ : G.InSingularSpace m ψ ω₀ H₁) (h₂ : G.InSingularSpace m ψ ω₀ H₂) :
    G.InSingularSpace m ψ ω₀ (H₁ - H₂) := by
  rw [sub_eq_add_neg]; exact (G.inSingularSpace_add h₁ (G.inSingularSpace_neg h₂)).1

/-- Additivity of `phiD` on $\mathcal{V}_\tau$. -/
theorem phiD_add {m : Fin G.K} {ψ ω₀ : ℝ} {H₁ H₂ : ℝ → ℝ}
    (h₁ : G.InSingularSpace m ψ ω₀ H₁) (h₂ : G.InSingularSpace m ψ ω₀ H₂) :
    G.phiD m ψ ω₀ (H₁ + H₂) = G.phiD m ψ ω₀ H₁ + G.phiD m ψ ω₀ H₂ :=
  (G.inSingularSpace_add h₁ h₂).2.1

/-- Additivity of `phiN` on $\mathcal{V}_\tau$. -/
theorem phiN_add {m : Fin G.K} {ψ ω₀ : ℝ} {H₁ H₂ : ℝ → ℝ}
    (h₁ : G.InSingularSpace m ψ ω₀ H₁) (h₂ : G.InSingularSpace m ψ ω₀ H₂) :
    G.phiN m ψ ω₀ (H₁ + H₂) = G.phiN m ψ ω₀ H₁ + G.phiN m ψ ω₀ H₂ :=
  (G.inSingularSpace_add h₁ h₂).2.2

/-- Homogeneity of `phiD` on $\mathcal{V}_\tau$. -/
theorem phiD_smul {m : Fin G.K} {ψ ω₀ : ℝ} (c : ℝ) {H : ℝ → ℝ}
    (hH : G.InSingularSpace m ψ ω₀ H) : G.phiD m ψ ω₀ (c • H) = c * G.phiD m ψ ω₀ H :=
  (G.inSingularSpace_smul c hH).2.1

/-- Homogeneity of `phiN` on $\mathcal{V}_\tau$. -/
theorem phiN_smul {m : Fin G.K} {ψ ω₀ : ℝ} (c : ℝ) {H : ℝ → ℝ}
    (hH : G.InSingularSpace m ψ ω₀ H) : G.phiN m ψ ω₀ (c • H) = c * G.phiN m ψ ω₀ H :=
  (G.inSingularSpace_smul c hH).2.2

/-- Negation of `phiD` on $\mathcal{V}_\tau$. -/
theorem phiD_neg {m : Fin G.K} {ψ ω₀ : ℝ} {H : ℝ → ℝ} (hH : G.InSingularSpace m ψ ω₀ H) :
    G.phiD m ψ ω₀ (-H) = -G.phiD m ψ ω₀ H := by
  have heq : (-1 : ℝ) • H = -H := by ext x; simp
  rw [← heq, G.phiD_smul (-1) hH]; ring

/-- Negation of `phiN` on $\mathcal{V}_\tau$. -/
theorem phiN_neg {m : Fin G.K} {ψ ω₀ : ℝ} {H : ℝ → ℝ} (hH : G.InSingularSpace m ψ ω₀ H) :
    G.phiN m ψ ω₀ (-H) = -G.phiN m ψ ω₀ H := by
  have heq : (-1 : ℝ) • H = -H := by ext x; simp
  rw [← heq, G.phiN_smul (-1) hH]; ring

/-- Subtractivity of `phiD` on $\mathcal{V}_\tau$. -/
theorem phiD_sub {m : Fin G.K} {ψ ω₀ : ℝ} {H₁ H₂ : ℝ → ℝ}
    (h₁ : G.InSingularSpace m ψ ω₀ H₁) (h₂ : G.InSingularSpace m ψ ω₀ H₂) :
    G.phiD m ψ ω₀ (H₁ - H₂) = G.phiD m ψ ω₀ H₁ - G.phiD m ψ ω₀ H₂ := by
  rw [sub_eq_add_neg, G.phiD_add h₁ (G.inSingularSpace_neg h₂), G.phiD_neg h₂, sub_eq_add_neg]

/-- Subtractivity of `phiN` on $\mathcal{V}_\tau$. -/
theorem phiN_sub {m : Fin G.K} {ψ ω₀ : ℝ} {H₁ H₂ : ℝ → ℝ}
    (h₁ : G.InSingularSpace m ψ ω₀ H₁) (h₂ : G.InSingularSpace m ψ ω₀ H₂) :
    G.phiN m ψ ω₀ (H₁ - H₂) = G.phiN m ψ ω₀ H₁ - G.phiN m ψ ω₀ H₂ := by
  rw [sub_eq_add_neg, G.phiN_add h₁ (G.inSingularSpace_neg h₂), G.phiN_neg h₂, sub_eq_add_neg]

/-- Nonnegativity of `localSeminorm`. -/
theorem localSeminorm_nonneg (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) :
    0 ≤ G.localSeminorm m ψ ω₀ H := by
  rw [localSeminorm_apply]; positivity

/-- Bound $|\Phi_D[H]| \le \|H\|_\tau$ (`rm:seminorm`). -/
theorem abs_phiD_le_localSeminorm (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) :
    |G.phiD m ψ ω₀ H| ≤ G.localSeminorm m ψ ω₀ H := by
  rw [localSeminorm_apply]; exact le_add_of_nonneg_right (abs_nonneg _)

/-- Bound $|\Phi_N[H]| \le \|H\|_\tau$ (`rm:seminorm`). -/
theorem abs_phiN_le_localSeminorm (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) :
    |G.phiN m ψ ω₀ H| ≤ G.localSeminorm m ψ ω₀ H := by
  rw [localSeminorm_apply]; exact le_add_of_nonneg_left (abs_nonneg _)

/-- Triangle inequality $\|H_1 + H_2\|_\tau \le \|H_1\|_\tau + \|H_2\|_\tau$ on
$\mathcal{V}_\tau$. -/
theorem localSeminorm_add_le {m : Fin G.K} {ψ ω₀ : ℝ} {H₁ H₂ : ℝ → ℝ}
    (h₁ : G.InSingularSpace m ψ ω₀ H₁) (h₂ : G.InSingularSpace m ψ ω₀ H₂) :
    G.localSeminorm m ψ ω₀ (H₁ + H₂) ≤
      G.localSeminorm m ψ ω₀ H₁ + G.localSeminorm m ψ ω₀ H₂ := by
  simp only [localSeminorm_apply, G.phiD_add h₁ h₂, G.phiN_add h₁ h₂]
  linarith [abs_add_le (G.phiD m ψ ω₀ H₁) (G.phiD m ψ ω₀ H₂),
    abs_add_le (G.phiN m ψ ω₀ H₁) (G.phiN m ψ ω₀ H₂)]

/-- Absolute homogeneity $\|c H\|_\tau = |c|\,\|H\|_\tau$ on $\mathcal{V}_\tau$. -/
theorem localSeminorm_smul {m : Fin G.K} {ψ ω₀ : ℝ} (c : ℝ) {H : ℝ → ℝ}
    (hH : G.InSingularSpace m ψ ω₀ H) :
    G.localSeminorm m ψ ω₀ (c • H) = |c| * G.localSeminorm m ψ ω₀ H := by
  simp only [localSeminorm_apply, G.phiD_smul c hH, G.phiN_smul c hH, abs_mul]; ring

/-- Vector subspace $\mathcal{V}_\tau \le (\mathbb{R} \to \mathbb{R})$ (`rm:seminorm`). -/
noncomputable def singularSubmodule (m : Fin G.K) (ψ ω₀ : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {H | G.InSingularSpace m ψ ω₀ H}
  add_mem' h₁ h₂ := (G.inSingularSpace_add h₁ h₂).1
  zero_mem' := G.inSingularSpace_zero m ψ ω₀
  smul_mem' c _ hH := (G.inSingularSpace_smul c hH).1

/-- Membership characterization for `RodGeometry.singularSubmodule`. -/
@[simp, grind =]
theorem mem_singularSubmodule_iff (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) :
    H ∈ G.singularSubmodule m ψ ω₀ ↔ G.InSingularSpace m ψ ω₀ H := by rfl

/-- $\Phi_D$ as a linear functional on `singularSubmodule` (`rm:seminorm`). -/
noncomputable def phiDLinear (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.singularSubmodule m ψ ω₀ →ₗ[ℝ] ℝ where
  toFun H := G.phiD m ψ ω₀ H.1
  map_add' H₁ H₂ := G.phiD_add H₁.2 H₂.2
  map_smul' c H := by simpa using G.phiD_smul c H.2

/-- $\Phi_N$ as a linear functional on `singularSubmodule` (`rm:seminorm`). -/
noncomputable def phiNLinear (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.singularSubmodule m ψ ω₀ →ₗ[ℝ] ℝ where
  toFun H := G.phiN m ψ ω₀ H.1
  map_add' H₁ H₂ := G.phiN_add H₁.2 H₂.2
  map_smul' c H := by simpa using G.phiN_smul c H.2

/-- Pointwise evaluation of `RodGeometry.phiDLinear`. -/
@[simp, grind =]
theorem phiDLinear_apply (m : Fin G.K) (ψ ω₀ : ℝ) (H : G.singularSubmodule m ψ ω₀) :
    G.phiDLinear m ψ ω₀ H = G.phiD m ψ ω₀ H.1 := by rfl

/-- Pointwise evaluation of `RodGeometry.phiNLinear`. -/
@[simp, grind =]
theorem phiNLinear_apply (m : Fin G.K) (ψ ω₀ : ℝ) (H : G.singularSubmodule m ψ ω₀) :
    G.phiNLinear m ψ ω₀ H = G.phiN m ψ ω₀ H.1 := by rfl

/-- Bundled `Seminorm ℝ (G.singularSubmodule m ψ ω₀)` realizing $\|\cdot\|_\tau$
(`rm:seminorm`). -/
noncomputable def localSeminormVal (m : Fin G.K) (ψ ω₀ : ℝ) :
    Seminorm ℝ (G.singularSubmodule m ψ ω₀) :=
  Seminorm.of (fun H ↦ G.localSeminorm m ψ ω₀ H.1)
    (fun H₁ H₂ ↦ G.localSeminorm_add_le H₁.2 H₂.2)
    (fun c H ↦ by
      rw [Real.norm_eq_abs]
      exact G.localSeminorm_smul c H.2)

/-- Evaluation of `RodGeometry.localSeminormVal`. -/
@[simp, grind =]
theorem localSeminormVal_apply (m : Fin G.K) (ψ ω₀ : ℝ)
    (H : G.singularSubmodule m ψ ω₀) :
    G.localSeminormVal m ψ ω₀ H = G.localSeminorm m ψ ω₀ H.1 := by rfl

/-- If $H$ is $C^2$ at $\omega_0$ and on $I_\tau^\circ$, then $H \in \mathcal{V}_\tau$ and
$\Phi_D[H] = \Phi_N[H] = \|H\|_\tau = 0$ (`rm:seminorm`). -/
theorem inSingularSpace_and_eq_zero_of_contDiffAt {m : Fin G.K} {ψ ω₀ : ℝ} {H : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 H (G.puncturedWindow m ψ ω₀)) (h0 : ContDiffAt ℝ 2 H ω₀) :
    G.InSingularSpace m ψ ω₀ H ∧
      G.phiD m ψ ω₀ H = 0 ∧
      G.phiN m ψ ω₀ H = 0 ∧
      G.localSeminorm m ψ ω₀ H = 0 := by
  obtain ⟨u', hu'_nhds, hH_u'⟩ := h0.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hu'_nhds
  let u := Metric.ball ω₀ r
  have hu_open : IsOpen u := Metric.isOpen_ball
  have hω₀_u : ω₀ ∈ u := Metric.mem_ball_self hr_pos
  have hH_u : ContDiffOn ℝ 2 H u := hH_u'.mono hr_ball
  have h1 : ContDiffOn ℝ 1 (deriv H) u := hH_u.deriv_of_isOpen hu_open one_add_one_eq_two.le
  have hc1 : ContinuousAt (deriv H) ω₀ := h1.continuousOn.continuousAt (hu_open.mem_nhds hω₀_u)
  have hc2 : ContinuousAt (deriv (deriv H)) ω₀ :=
    (h1.continuousOn_deriv_of_isOpen hu_open le_rfl).continuousAt (hu_open.mem_nhds hω₀_u)
  have hle := G.singSideFilter_le_nhds m ψ ω₀
  have hsub : Tendsto (fun ω : ℝ ↦ ω - ω₀) (G.singSideFilter m ψ ω₀) (𝓝 0) := by
    have hc : Continuous (fun ω : ℝ ↦ ω - ω₀) := continuous_id.sub continuous_const
    simpa [sub_self] using hc.continuousAt.tendsto.mono_left hle
  have hsqrt : Tendsto (fun ω : ℝ ↦ Real.sqrt |ω - ω₀|) (G.singSideFilter m ψ ω₀) (𝓝 0) := by
    simpa using hsub.abs.sqrt
  have habs : Tendsto (fun ω : ℝ ↦ |ω - ω₀|) (G.singSideFilter m ψ ω₀) (𝓝 0) := by
    simpa using hsub.abs
  have hd_tend : Tendsto (deriv H) (G.singSideFilter m ψ ω₀) (𝓝 (deriv H ω₀)) :=
    hc1.tendsto.mono_left hle
  have hdr_tend : Tendsto (fun ω : ℝ ↦ deriv H (2 * ω₀ - ω))
      (G.singSideFilter m ψ ω₀) (𝓝 (deriv H ω₀)) := by
    have href : Tendsto (fun ω : ℝ ↦ 2 * ω₀ - ω) (G.singSideFilter m ψ ω₀) (𝓝 ω₀) := by
      have hc : Continuous (fun ω : ℝ ↦ 2 * ω₀ - ω) := continuous_const.sub continuous_id
      simpa [show 2 * ω₀ - ω₀ = ω₀ by ring] using hc.continuousAt.tendsto.mono_left hle
    exact hc1.tendsto.comp href
  have hdd_tend : Tendsto (deriv (deriv H)) (G.singSideFilter m ψ ω₀)
      (𝓝 (deriv (deriv H) ω₀)) := hc2.tendsto.mono_left hle
  have htD : Tendsto (G.phiDIntegrand m ψ ω₀ H) (G.singSideFilter m ψ ω₀) (𝓝 0) := by
    rw [show G.phiDIntegrand m ψ ω₀ H = fun ω ↦
      G.singSide m ψ ω₀ * Real.sqrt |ω - ω₀| * deriv H ω from rfl]
    simpa using ((tendsto_const_nhds (x := G.singSide m ψ ω₀)).mul hsqrt).mul hd_tend
  have htN : Tendsto (G.phiNIntegrand m ψ ω₀ H) (G.singSideFilter m ψ ω₀) (𝓝 0) := by
    rw [show G.phiNIntegrand m ψ ω₀ H = fun ω ↦
      -(|ω - ω₀| * deriv (deriv H) ω +
        (G.singSide m ψ ω₀ / 2) * (deriv H ω - deriv H (2 * ω₀ - ω))) from rfl]
    simpa using
      ((habs.mul hdd_tend).add
        ((tendsto_const_nhds (x := G.singSide m ψ ω₀ / 2)).mul (hd_tend.sub hdr_tend))).neg
  have hD0 : G.phiD m ψ ω₀ H = 0 := G.phiD_eq_of_tendsto htD
  have hN0 : G.phiN m ψ ω₀ H = 0 := G.phiN_eq_of_tendsto htN
  exact ⟨⟨hU, ⟨0, htD⟩, ⟨0, htN⟩⟩, hD0, hN0, by simp [localSeminorm_apply, hD0, hN0]⟩

/-- Any function $H \in C^2(I_\tau)$ belongs to $\mathcal{V}_\tau$ with $\|H\|_\tau = 0$
(`rm:seminorm`). -/
theorem inSingularSpace_and_eq_zero_of_contDiffOn_angularInterval {m : Fin G.K} {ψ ω₀ : ℝ}
    {H : ℝ → ℝ} (hH : ContDiffOn ℝ 2 H (G.angularInterval m ψ ω₀)) :
    G.InSingularSpace m ψ ω₀ H ∧
      G.phiD m ψ ω₀ H = 0 ∧
      G.phiN m ψ ω₀ H = 0 ∧
      G.localSeminorm m ψ ω₀ H = 0 := by
  have hU : ContDiffOn ℝ 2 H (G.puncturedWindow m ψ ω₀) :=
    hH.mono (by rw [puncturedWindow_def]; exact Set.sdiff_subset)
  have h0 : ContDiffAt ℝ 2 H ω₀ := hH.contDiffAt
    ((G.isOpen_angularInterval m ψ ω₀).mem_nhds
      ((G.mem_angularInterval_iff m ψ ω₀ ω₀).mpr (by simpa using G.angularWindow_pos m ψ ω₀)))
  exact G.inSingularSpace_and_eq_zero_of_contDiffAt hU h0

/-- Concrete non-zero element of the kernel of $\|\cdot\|_\tau$ (`H = id`, `rm:seminorm`). -/
theorem id_mem_singularSubmodule_and_localSeminorm_eq_zero (m : Fin G.K) (ψ ω₀ : ℝ) :
    (id : ℝ → ℝ) ∈ G.singularSubmodule m ψ ω₀ ∧
      G.localSeminorm m ψ ω₀ id = 0 := by
  have h := G.inSingularSpace_and_eq_zero_of_contDiffOn_angularInterval
    (m := m) (ψ := ψ) (ω₀ := ω₀) (contDiff_id.contDiffOn)
  exact ⟨h.1, h.2.2.2⟩

end RodGeometry
end FunctionalsAndSeminorm

section SquareRootCoordinatesAndReduction

namespace RodGeometry
variable (G : RodGeometry)

/-- Forward square-root coordinate function $\varphi_+(\gamma) := H(\omega_0 +
\epsilon_\tau \gamma^2)$ from Section 5 of the paper. -/
noncomputable def varphiPlus (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) (γ : ℝ) : ℝ :=
  H (ω₀ + G.singSide m ψ ω₀ * γ ^ 2)

/-- Reflected square-root coordinate function $\varphi_-(\gamma) := H(\omega_0 -
\epsilon_\tau \gamma^2)$ from Section 5 of the paper. -/
noncomputable def varphiMinus (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) (γ : ℝ) : ℝ :=
  H (ω₀ - G.singSide m ψ ω₀ * γ ^ 2)

/-- Unfolding of `RodGeometry.varphiPlus`. -/
@[simp, grind =]
theorem varphiPlus_apply (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) (γ : ℝ) :
    G.varphiPlus m ψ ω₀ H γ = H (ω₀ + G.singSide m ψ ω₀ * γ ^ 2) := by rfl

/-- Unfolding of `RodGeometry.varphiMinus`. -/
@[simp, grind =]
theorem varphiMinus_apply (m : Fin G.K) (ψ ω₀ : ℝ) (H : ℝ → ℝ) (γ : ℝ) :
    G.varphiMinus m ψ ω₀ H γ = H (ω₀ - G.singSide m ψ ω₀ * γ ^ 2) := by rfl

private lemma abs_singSide_eq_one (m : Fin G.K) (ψ ω₀ : ℝ) :
    |G.singSide m ψ ω₀| = 1 := by
  rcases G.singSide_mem_pair m ψ ω₀ with h | h
  · simp [h]
  · simp only [Set.mem_singleton_iff] at h; simp [h]

private lemma add_singSide_sq_mem_puncturedWindow {m : Fin G.K} {ψ ω₀ γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_sq : γ ^ 2 < G.angularWindow m ψ ω₀) :
    ω₀ + G.singSide m ψ ω₀ * γ ^ 2 ∈ G.puncturedWindow m ψ ω₀ ∧
      ω₀ + G.singSide m ψ ω₀ * γ ^ 2 ∈ G.singSideSet m ψ ω₀ := by
  have he2 : G.singSide m ψ ω₀ ^ 2 = 1 := G.singSide_sq m ψ ω₀
  have habs_e : |G.singSide m ψ ω₀| = 1 := G.abs_singSide_eq_one m ψ ω₀
  rw [G.mem_puncturedWindow_iff, G.mem_singSideSet_iff, add_sub_cancel_left,
    abs_mul, habs_e, one_mul, abs_of_pos (sq_pos_of_pos hγ_pos), ← mul_assoc, ← sq, he2,
    one_mul]
  exact ⟨⟨sq_pos_of_pos hγ_pos, hγ_sq⟩, sq_pos_of_pos hγ_pos⟩

private lemma sub_singSide_sq_mem_puncturedWindow {m : Fin G.K} {ψ ω₀ γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_sq : γ ^ 2 < G.angularWindow m ψ ω₀) :
    ω₀ - G.singSide m ψ ω₀ * γ ^ 2 ∈ G.puncturedWindow m ψ ω₀ := by
  have habs_e : |G.singSide m ψ ω₀| = 1 := G.abs_singSide_eq_one m ψ ω₀
  rw [G.mem_puncturedWindow_iff, sub_sub_cancel_left, abs_neg, abs_mul, habs_e, one_mul,
    abs_of_pos (sq_pos_of_pos hγ_pos)]
  exact ⟨sq_pos_of_pos hγ_pos, hγ_sq⟩

private lemma hasDerivAt_add_singSide_sq (m : Fin G.K) (ψ ω₀ γ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ω₀ + G.singSide m ψ ω₀ * t ^ 2)
      (2 * G.singSide m ψ ω₀ * γ) γ := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * γ) γ := by
    simpa using (hasDerivAt_pow 2 γ)
  exact ((hasDerivAt_const γ ω₀).fun_add (hp.const_mul (G.singSide m ψ ω₀))).congr_deriv
    (by ring)

private lemma hasDerivAt_sub_singSide_sq (m : Fin G.K) (ψ ω₀ γ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ω₀ - G.singSide m ψ ω₀ * t ^ 2)
      (-2 * G.singSide m ψ ω₀ * γ) γ := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * γ) γ := by
    simpa using (hasDerivAt_pow 2 γ)
  exact ((hasDerivAt_const γ ω₀).fun_sub (hp.const_mul (G.singSide m ψ ω₀))).congr_deriv
    (by ring)

/-- Exact first derivative $\varphi_+'(\gamma) = 2\epsilon_\tau \gamma
H'(\omega_0 + \epsilon_\tau \gamma^2)$ for $0 < \gamma < \sqrt{\delta_\tau}$. -/
theorem hasDerivAt_varphiPlus {m : Fin G.K} {ψ ω₀ : ℝ} {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H (G.puncturedWindow m ψ ω₀)) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_sq : γ ^ 2 < G.angularWindow m ψ ω₀) :
    HasDerivAt (G.varphiPlus m ψ ω₀ H)
      (2 * G.singSide m ψ ω₀ * γ * deriv H (ω₀ + G.singSide m ψ ω₀ * γ ^ 2)) γ := by
  have hmem := (G.add_singSide_sq_mem_puncturedWindow hγ_pos hγ_sq).1
  have hd := (differentiableAt_of_contDiffOn_open (G.isOpen_puncturedWindow m ψ ω₀) hH hmem).1
  exact (hd.hasDerivAt.comp γ (G.hasDerivAt_add_singSide_sq m ψ ω₀ γ)).congr_deriv (by ring)

/-- Exact first derivative $\varphi_-'(\gamma) = -2\epsilon_\tau \gamma
H'(\omega_0 - \epsilon_\tau \gamma^2)$ for $0 < \gamma < \sqrt{\delta_\tau}$. -/
theorem hasDerivAt_varphiMinus {m : Fin G.K} {ψ ω₀ : ℝ} {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H (G.puncturedWindow m ψ ω₀)) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_sq : γ ^ 2 < G.angularWindow m ψ ω₀) :
    HasDerivAt (G.varphiMinus m ψ ω₀ H)
      (-2 * G.singSide m ψ ω₀ * γ * deriv H (ω₀ - G.singSide m ψ ω₀ * γ ^ 2)) γ := by
  have hmem := G.sub_singSide_sq_mem_puncturedWindow hγ_pos hγ_sq
  have hd := (differentiableAt_of_contDiffOn_open (G.isOpen_puncturedWindow m ψ ω₀) hH hmem).1
  exact (hd.hasDerivAt.comp γ (G.hasDerivAt_sub_singSide_sq m ψ ω₀ γ)).congr_deriv (by ring)

/-- Exact second derivative $\varphi_+''(\gamma) = 4\gamma^2 H''(\omega_0 + \epsilon_\tau \gamma^2)
+ 2\epsilon_\tau H'(\omega_0 + \epsilon_\tau \gamma^2)$ for $0 < \gamma < \sqrt{\delta_\tau}$. -/
theorem hasDerivAt_deriv_varphiPlus {m : Fin G.K} {ψ ω₀ : ℝ} {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H (G.puncturedWindow m ψ ω₀)) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_sq : γ ^ 2 < G.angularWindow m ψ ω₀) :
    HasDerivAt (deriv (G.varphiPlus m ψ ω₀ H))
      (4 * γ ^ 2 * deriv (deriv H) (ω₀ + G.singSide m ψ ω₀ * γ ^ 2) +
        2 * G.singSide m ψ ω₀ * deriv H (ω₀ + G.singSide m ψ ω₀ * γ ^ 2)) γ := by
  let S := {t : ℝ | 0 < t ∧ t ^ 2 < G.angularWindow m ψ ω₀}
  have hS_open : IsOpen S :=
    (isOpen_Ioi).inter (isOpen_lt (continuous_pow 2) continuous_const)
  have hγ_S : γ ∈ S := ⟨hγ_pos, hγ_sq⟩
  have hev : deriv (G.varphiPlus m ψ ω₀ H) =ᶠ[𝓝 γ]
      fun t : ℝ ↦ 2 * G.singSide m ψ ω₀ * t * deriv H (ω₀ + G.singSide m ψ ω₀ * t ^ 2) := by
    filter_upwards [hS_open.mem_nhds hγ_S] with t ht
    exact (G.hasDerivAt_varphiPlus hH ht.1 ht.2).deriv
  have hmem := (G.add_singSide_sq_mem_puncturedWindow hγ_pos hγ_sq).1
  have hd2 := (differentiableAt_of_contDiffOn_open (G.isOpen_puncturedWindow m ψ ω₀) hH hmem).2
  have hcomp : HasDerivAt (fun t : ℝ ↦ deriv H (ω₀ + G.singSide m ψ ω₀ * t ^ 2))
      (deriv (deriv H) (ω₀ + G.singSide m ψ ω₀ * γ ^ 2) * (2 * G.singSide m ψ ω₀ * γ)) γ := by
    exact hd2.hasDerivAt.comp γ (G.hasDerivAt_add_singSide_sq m ψ ω₀ γ)
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * G.singSide m ψ ω₀ * t)
      (2 * G.singSide m ψ ω₀) γ := by
    simpa using (hasDerivAt_id γ).const_mul (2 * G.singSide m ψ ω₀)
  have hprod := hlin.fun_mul hcomp
  have heq : 2 * G.singSide m ψ ω₀ *
      deriv H (ω₀ + G.singSide m ψ ω₀ * γ ^ 2) +
      2 * G.singSide m ψ ω₀ * γ *
        (deriv (deriv H) (ω₀ + G.singSide m ψ ω₀ * γ ^ 2) *
          (2 * G.singSide m ψ ω₀ * γ)) =
      4 * γ ^ 2 * deriv (deriv H) (ω₀ + G.singSide m ψ ω₀ * γ ^ 2) +
        2 * G.singSide m ψ ω₀ * deriv H (ω₀ + G.singSide m ψ ω₀ * γ ^ 2) := by
    have he2 := G.singSide_sq m ψ ω₀
    linear_combination (4 * γ ^ 2 * deriv (deriv H) (ω₀ + G.singSide m ψ ω₀ * γ ^ 2)) * he2
  exact (hprod.congr_deriv heq).congr_of_eventuallyEq hev

private lemma tendsto_add_singSide_sq (m : Fin G.K) (ψ ω₀ : ℝ) :
    Tendsto (fun γ : ℝ ↦ ω₀ + G.singSide m ψ ω₀ * γ ^ 2)
      (𝓝[>] (0 : ℝ)) (G.singSideFilter m ψ ω₀) := by
  rw [singSideFilter_def, tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun γ : ℝ ↦ ω₀ + G.singSide m ψ ω₀ * γ ^ 2) :=
      continuous_const.add (continuous_const.mul (continuous_pow 2))
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    rw [G.mem_singSideSet_iff, add_sub_cancel_left, ← mul_assoc, ← sq, G.singSide_sq, one_mul]
    exact sq_pos_of_pos hγ

/-- Exact Section 5 limit (`eq:stablePhiD`, with $\epsilon_\tau$ preserved):
$\lim_{\gamma \to 0^+} \frac{1}{2}\varphi_+'(\gamma) = \Phi_D[H]$. -/
theorem tendsto_half_deriv_varphiPlus {m : Fin G.K} {ψ ω₀ : ℝ} {H : ℝ → ℝ}
    (hH : G.InSingularSpace m ψ ω₀ H) :
    Tendsto (fun γ : ℝ ↦ (1 / 2 : ℝ) * deriv (G.varphiPlus m ψ ω₀ H) γ)
      (𝓝[>] (0 : ℝ)) (𝓝 (G.phiD m ψ ω₀ H)) := by
  have hev : (fun γ : ℝ ↦ (1 / 2 : ℝ) * deriv (G.varphiPlus m ψ ω₀ H) γ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun γ ↦ G.phiDIntegrand m ψ ω₀ H (ω₀ + G.singSide m ψ ω₀ * γ ^ 2) := by
    let S := Metric.ball (0 : ℝ) (Real.sqrt (G.angularWindow m ψ ω₀))
    have hS : S ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (Real.sqrt_pos.mpr (G.angularWindow_pos m ψ ω₀))
    filter_upwards [nhdsWithin_le_nhds hS, self_mem_nhdsWithin] with γ hball hγ_pos
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ_pos] at hball
    have hγ_sq : γ ^ 2 < G.angularWindow m ψ ω₀ := by
      have hsq := pow_lt_pow_left₀ hball hγ_pos.le two_ne_zero
      rwa [Real.sq_sqrt (G.angularWindow_pos m ψ ω₀).le] at hsq
    rw [(G.hasDerivAt_varphiPlus hH.1 hγ_pos hγ_sq).deriv, phiDIntegrand_apply]
    have habs : |ω₀ + G.singSide m ψ ω₀ * γ ^ 2 - ω₀| = γ ^ 2 := by
      rw [add_sub_cancel_left, abs_mul, G.abs_singSide_eq_one, one_mul,
        abs_of_pos (sq_pos_of_pos hγ_pos)]
    rw [habs, Real.sqrt_sq hγ_pos.le]
    ring
  exact ((G.tendsto_phiD hH).comp (G.tendsto_add_singSide_sq m ψ ω₀)).congr' hev.symm

/-- Corrected Section 5 limit identity (`eq:num_lim_PhiN` with the overall minus sign from
`eq:PhiN-def`): $\lim_{\gamma \to 0^+} \bigl(\frac{1}{4}\varphi_+''(\gamma) +
\frac{1}{4\gamma}\varphi_-'(\gamma)\bigr) = -\Phi_N[H]$. -/
theorem tendsto_quarter_second_deriv_varphiPlus_add_varphiMinus {m : Fin G.K} {ψ ω₀ : ℝ}
    {H : ℝ → ℝ} (hH : G.InSingularSpace m ψ ω₀ H) :
    Tendsto (fun γ : ℝ ↦ (1 / 4 : ℝ) * deriv (deriv (G.varphiPlus m ψ ω₀ H)) γ +
        (1 / (4 * γ)) * deriv (G.varphiMinus m ψ ω₀ H) γ)
      (𝓝[>] (0 : ℝ)) (𝓝 (-G.phiN m ψ ω₀ H)) := by
  have hev : (fun γ : ℝ ↦ (1 / 4 : ℝ) * deriv (deriv (G.varphiPlus m ψ ω₀ H)) γ +
        (1 / (4 * γ)) * deriv (G.varphiMinus m ψ ω₀ H) γ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun γ ↦ -G.phiNIntegrand m ψ ω₀ H (ω₀ + G.singSide m ψ ω₀ * γ ^ 2) := by
    let S := Metric.ball (0 : ℝ) (Real.sqrt (G.angularWindow m ψ ω₀))
    have hS : S ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (Real.sqrt_pos.mpr (G.angularWindow_pos m ψ ω₀))
    filter_upwards [nhdsWithin_le_nhds hS, self_mem_nhdsWithin] with γ hball hγ_pos
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ_pos] at hball
    have hγ_sq : γ ^ 2 < G.angularWindow m ψ ω₀ := by
      have hsq := pow_lt_pow_left₀ hball hγ_pos.le two_ne_zero
      rwa [Real.sq_sqrt (G.angularWindow_pos m ψ ω₀).le] at hsq
    rw [(G.hasDerivAt_deriv_varphiPlus hH.1 hγ_pos hγ_sq).deriv,
      (G.hasDerivAt_varphiMinus hH.1 hγ_pos hγ_sq).deriv, phiNIntegrand_apply]
    have habs : |ω₀ + G.singSide m ψ ω₀ * γ ^ 2 - ω₀| = γ ^ 2 := by
      rw [add_sub_cancel_left, abs_mul, G.abs_singSide_eq_one, one_mul,
        abs_of_pos (sq_pos_of_pos hγ_pos)]
    have href : 2 * ω₀ - (ω₀ + G.singSide m ψ ω₀ * γ ^ 2) =
        ω₀ - G.singSide m ψ ω₀ * γ ^ 2 := by ring
    rw [habs, href, neg_neg]
    field_simp [hγ_pos.ne']; ring
  exact ((G.tendsto_phiN hH).neg.comp (G.tendsto_add_singSide_sq m ψ ω₀)).congr' hev.symm

/-- General singular-limit reduction criterion: if $H \in C^2(I_\tau^\circ)$ decomposes near
$\omega_0$ as $H(\omega) = G_0(\omega) + F(\sqrt{\epsilon_\tau(\omega - \omega_0)})$ on the
singular side and $H(\omega) = G_0(\omega)$ on the non-intersecting side, with $G_0 \in C^2$ near
$\omega_0$ and $F \in C^2$ near $0$, then $H \in \mathcal{V}_\tau$, $\Phi_D[H] = \frac{1}{2} F'(0)$,
$\Phi_N[H] = -\frac{1}{4} F''(0)$, and the non-intersecting limit vanishes. -/
theorem hasSingularLimits_of_sqrt_decomp {m : Fin G.K} {ψ ω₀ : ℝ} {H G₀ F : ℝ → ℝ}
    (hH_cd : ContDiffOn ℝ 2 H (G.puncturedWindow m ψ ω₀))
    (hG₀ : ContDiffAt ℝ 2 G₀ ω₀) (hF : ContDiffAt ℝ 2 F 0)
    (hdecomp : ∃ δ₀ > 0,
      (∀ ω : ℝ, |ω - ω₀| < δ₀ → 0 < G.singSide m ψ ω₀ * (ω - ω₀) →
        H ω = G₀ ω + F (Real.sqrt (G.singSide m ψ ω₀ * (ω - ω₀)))) ∧
      (∀ ω : ℝ, |ω - ω₀| < δ₀ → G.singSide m ψ ω₀ * (ω - ω₀) < 0 →
        H ω = G₀ ω)) :
    G.InSingularSpace m ψ ω₀ H ∧
      G.phiD m ψ ω₀ H = (1 / 2 : ℝ) * deriv F 0 ∧
      G.phiN m ψ ω₀ H = -(1 / 4 : ℝ) * deriv (deriv F) 0 ∧
      Tendsto (fun ω : ℝ ↦ Real.sqrt |ω - ω₀| * deriv H ω)
        (G.nonSingSideFilter m ψ ω₀) (𝓝 0) := by
  obtain ⟨δ₀, hδ₀_pos, hpos_eq, hneg_eq⟩ := hdecomp
  obtain ⟨uG', huG'_nhds, hG₀_uG'⟩ := hG₀.contDiffOn le_rfl (by simp)
  obtain ⟨uF', huF'_nhds, hF_uF'⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨rG, hrG_pos, hrG_ball⟩ := Metric.mem_nhds_iff.mp huG'_nhds
  obtain ⟨rF, hrF_pos, hrF_ball⟩ := Metric.mem_nhds_iff.mp huF'_nhds
  let uG := Metric.ball ω₀ rG
  let uF := Metric.ball (0 : ℝ) rF
  have huG_open : IsOpen uG := Metric.isOpen_ball
  have huF_open : IsOpen uF := Metric.isOpen_ball
  have hω₀_uG : ω₀ ∈ uG := Metric.mem_ball_self hrG_pos
  have h0_uF : (0 : ℝ) ∈ uF := Metric.mem_ball_self hrF_pos
  have hG₀_uG : ContDiffOn ℝ 2 G₀ uG := hG₀_uG'.mono hrG_ball
  have hF_uF : ContDiffOn ℝ 2 F uF := hF_uF'.mono hrF_ball
  let δ := min δ₀ (min rG (rF ^ 2))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min hrG_pos (sq_pos_of_pos hrF_pos))
  let ε := G.singSide m ψ ω₀
  have hε2 : ε ^ 2 = 1 := G.singSide_sq m ψ ω₀
  have habs_ε : |ε| = 1 := G.abs_singSide_eq_one m ψ ω₀
  let s : ℝ → ℝ := fun ω ↦ Real.sqrt (ε * (ω - ω₀))
  let Uplus : Set ℝ := {ω : ℝ | |ω - ω₀| < δ ∧ 0 < ε * (ω - ω₀)}
  let Uminus : Set ℝ := {ω : ℝ | |ω - ω₀| < δ ∧ ε * (ω - ω₀) < 0}
  have hUplus_open : IsOpen Uplus :=
    (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const)))
  have hUminus_open : IsOpen Uminus :=
    (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const)) continuous_const)
  have hs_mem_uF : ∀ ω ∈ Uplus, s ω ∈ uF := fun ω hω ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hlt_δ : ε * (ω - ω₀) < δ := by
      have h1 : ε * (ω - ω₀) ≤ |ε * (ω - ω₀)| := le_abs_self _
      rw [abs_mul, habs_ε, one_mul] at h1; exact lt_of_le_of_lt h1 hω.1
    have hlt_rF : ε * (ω - ω₀) < rF ^ 2 :=
      hlt_δ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc s ω = Real.sqrt (ε * (ω - ω₀)) := rfl
      _ < Real.sqrt (rF ^ 2) := Real.sqrt_lt_sqrt hω.2.le hlt_rF
      _ = rF := Real.sqrt_sq hrF_pos.le
  have hω_mem_uG : ∀ ω, |ω - ω₀| < δ → ω ∈ uG := fun ω hω ↦ by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hω.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs_deriv : ∀ ω ∈ Uplus, HasDerivAt s (ε / (2 * s ω)) ω := fun ω hω ↦ by
    have hlin : HasDerivAt (fun ω' : ℝ ↦ ε * (ω' - ω₀)) ε ω :=
      (((hasDerivAt_id ω).sub_const ω₀).const_mul ε).congr_deriv (by ring)
    exact ((Real.hasDerivAt_sqrt hω.2.ne').comp ω hlin).congr_deriv (by dsimp [s]; ring)
  have hH_deriv_Uplus : ∀ ω ∈ Uplus,
      deriv H ω = deriv G₀ ω + deriv F (s ω) * (ε / (2 * s ω)) := fun ω hω ↦ by
    have hev : H =ᶠ[𝓝 ω] fun ω' ↦ G₀ ω' + F (s ω') := by
      filter_upwards [hUplus_open.mem_nhds hω] with ω' hω'
      exact hpos_eq ω' (hω'.1.trans_le (min_le_left _ _)) hω'.2
    have hdG := (differentiableAt_of_contDiffOn_open huG_open hG₀_uG (hω_mem_uG ω hω.1)).1
    have hdF := (differentiableAt_of_contDiffOn_open huF_open hF_uF (hs_mem_uF ω hω)).1
    have hsum : HasDerivAt (fun ω' ↦ G₀ ω' + F (s ω'))
        (deriv G₀ ω + deriv F (s ω) * (ε / (2 * s ω))) ω :=
      hdG.hasDerivAt.fun_add (hdF.hasDerivAt.comp ω (hs_deriv ω hω))
    exact (hsum.congr_of_eventuallyEq hev).deriv
  have hH_deriv_Uminus : ∀ ω ∈ Uminus, deriv H ω = deriv G₀ ω := fun ω hω ↦ by
    have hev : H =ᶠ[𝓝 ω] G₀ := by
      filter_upwards [hUminus_open.mem_nhds hω] with ω' hω'
      exact hneg_eq ω' (hω'.1.trans_le (min_le_left _ _)) hω'.2
    exact hev.deriv_eq
  have hH_deriv2_Uplus : ∀ ω ∈ Uplus,
      deriv (deriv H) ω = deriv (deriv G₀) ω +
        (deriv (deriv F) (s ω) / (4 * s ω ^ 2) - deriv F (s ω) / (4 * s ω ^ 3)) := fun ω hω ↦ by
    have hev : deriv H =ᶠ[𝓝 ω] fun ω' ↦ deriv G₀ ω' + deriv F (s ω') * (ε / (2 * s ω')) := by
      filter_upwards [hUplus_open.mem_nhds hω] with ω' hω'
      exact hH_deriv_Uplus ω' hω'
    have hs_pos : 0 < s ω := Real.sqrt_pos.mpr hω.2
    have hdG2 := (differentiableAt_of_contDiffOn_open huG_open hG₀_uG (hω_mem_uG ω hω.1)).2
    have hdF2 := (differentiableAt_of_contDiffOn_open huF_open hF_uF (hs_mem_uF ω hω)).2
    have hF' : HasDerivAt (fun ω' ↦ deriv F (s ω'))
        (deriv (deriv F) (s ω) * (ε / (2 * s ω))) ω :=
      hdF2.hasDerivAt.comp ω (hs_deriv ω hω)
    have hinv_s : HasDerivAt (fun ω' ↦ ε / (2 * s ω'))
        (-(ε * (2 * (ε / (2 * s ω)))) / (2 * s ω) ^ 2) ω := by
      have hden : HasDerivAt (fun ω' ↦ 2 * s ω') (2 * (ε / (2 * s ω))) ω :=
        (hs_deriv ω hω).const_mul 2
      exact ((hasDerivAt_const ω ε).fun_div hden (mul_pos two_pos hs_pos).ne').congr_deriv
        (by ring)
    have hprod := hF'.fun_mul hinv_s
    have hprod_eq : deriv (deriv F) (s ω) * (ε / (2 * s ω)) * (ε / (2 * s ω)) +
        deriv F (s ω) * (-(ε * (2 * (ε / (2 * s ω)))) / (2 * s ω) ^ 2) =
        deriv (deriv F) (s ω) / (4 * s ω ^ 2) - deriv F (s ω) / (4 * s ω ^ 3) := by
      have h1 : deriv (deriv F) (s ω) * (ε / (2 * s ω)) * (ε / (2 * s ω)) =
          ε ^ 2 * (deriv (deriv F) (s ω) / (4 * s ω ^ 2)) := by
        field_simp [hs_pos.ne']; ring
      have h2 : deriv F (s ω) * (-(ε * (2 * (ε / (2 * s ω)))) / (2 * s ω) ^ 2) =
          -(ε ^ 2 * (deriv F (s ω) / (4 * s ω ^ 3))) := by
        field_simp [hs_pos.ne']; ring
      rw [h1, h2, hε2, one_mul, one_mul, sub_eq_add_neg]
    exact ((hdG2.hasDerivAt.fun_add (hprod.congr_deriv hprod_eq)).congr_of_eventuallyEq hev).deriv
  have h1G₀ : ContDiffOn ℝ 1 (deriv G₀) uG :=
    hG₀_uG.deriv_of_isOpen huG_open one_add_one_eq_two.le
  have hcG₀1 : ContinuousAt (deriv G₀) ω₀ :=
    h1G₀.continuousOn.continuousAt (huG_open.mem_nhds hω₀_uG)
  have hcG₀2 : ContinuousAt (deriv (deriv G₀)) ω₀ :=
    (h1G₀.continuousOn_deriv_of_isOpen huG_open le_rfl).continuousAt (huG_open.mem_nhds hω₀_uG)
  have h1F : ContDiffOn ℝ 1 (deriv F) uF :=
    hF_uF.deriv_of_isOpen huF_open one_add_one_eq_two.le
  have hcF1 : ContinuousAt (deriv F) 0 :=
    h1F.continuousOn.continuousAt (huF_open.mem_nhds h0_uF)
  have hcF2 : ContinuousAt (deriv (deriv F)) 0 :=
    (h1F.continuousOn_deriv_of_isOpen huF_open le_rfl).continuousAt (huF_open.mem_nhds h0_uF)
  have hle_sing := G.singSideFilter_le_nhds m ψ ω₀
  have hs_tend : Tendsto s (G.singSideFilter m ψ ω₀) (𝓝 0) := by
    have hsub : Tendsto (fun ω : ℝ ↦ ε * (ω - ω₀)) (G.singSideFilter m ψ ω₀) (𝓝 0) := by
      have hc : Continuous (fun ω : ℝ ↦ ε * (ω - ω₀)) :=
        continuous_const.mul (continuous_id.sub continuous_const)
      simpa [sub_self] using hc.continuousAt.tendsto.mono_left hle_sing
    simpa [s] using hsub.sqrt
  have hev_Uplus : ∀ᶠ ω in G.singSideFilter m ψ ω₀, ω ∈ Uplus := by
    rw [singSideFilter_def]
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds ω₀ hδ_pos),
      self_mem_nhdsWithin] with ω hball hside
    rw [Metric.mem_ball, Real.dist_eq] at hball
    rw [G.mem_singSideSet_iff] at hside
    exact ⟨hball, hside⟩
  have hev_D : (fun ω ↦ G.phiDIntegrand m ψ ω₀ H ω) =ᶠ[G.singSideFilter m ψ ω₀]
      fun ω ↦ ε * s ω * deriv G₀ ω + (1 / 2 : ℝ) * deriv F (s ω) := by
    filter_upwards [hev_Uplus] with ω hω
    have hs_pos : 0 < s ω := Real.sqrt_pos.mpr hω.2
    have habs : |ω - ω₀| = ε * (ω - ω₀) := by
      rw [← one_mul |ω - ω₀|, ← habs_ε, ← abs_mul, abs_of_pos hω.2]
    simp only [phiDIntegrand_apply, hH_deriv_Uplus ω hω]
    change ε * Real.sqrt |ω - ω₀| * (deriv G₀ ω + deriv F (s ω) * (ε / (2 * s ω))) = _
    rw [habs]
    change ε * s ω * (deriv G₀ ω + deriv F (s ω) * (ε / (2 * s ω))) = _
    have hfrac : ε * s ω * (deriv F (s ω) * (ε / (2 * s ω))) =
        ε ^ 2 * ((1 / 2 : ℝ) * deriv F (s ω)) := by
      field_simp [hs_pos.ne']
    rw [mul_add, hfrac, hε2, one_mul]
  have hev_N : (fun ω ↦ G.phiNIntegrand m ψ ω₀ H ω) =ᶠ[G.singSideFilter m ψ ω₀]
      fun ω ↦ -(s ω ^ 2 * deriv (deriv G₀) ω +
        (ε / 2) * (deriv G₀ ω - deriv G₀ (2 * ω₀ - ω)) +
        (1 / 4 : ℝ) * deriv (deriv F) (s ω)) := by
    filter_upwards [hev_Uplus] with ω hω
    have hs_pos : 0 < s ω := Real.sqrt_pos.mpr hω.2
    have href : 2 * ω₀ - ω ∈ Uminus := by
      refine ⟨?_, ?_⟩
      · rw [show 2 * ω₀ - ω - ω₀ = -(ω - ω₀) by ring, abs_neg]; exact hω.1
      · rw [show 2 * ω₀ - ω - ω₀ = -(ω - ω₀) by ring, mul_neg, neg_lt_zero]; exact hω.2
    have habs : |ω - ω₀| = s ω ^ 2 := by
      have h1 : |ω - ω₀| = ε * (ω - ω₀) := by
        rw [← one_mul |ω - ω₀|, ← habs_ε, ← abs_mul, abs_of_pos hω.2]
      rw [h1, Real.sq_sqrt hω.2.le]
    simp only [phiNIntegrand_apply, hH_deriv_Uplus ω hω, hH_deriv2_Uplus ω hω,
      hH_deriv_Uminus (2 * ω₀ - ω) href]
    rw [habs]
    change -(s ω ^ 2 * (deriv (deriv G₀) ω +
      (deriv (deriv F) (s ω) / (4 * s ω ^ 2) - deriv F (s ω) / (4 * s ω ^ 3))) +
      ε / 2 * (deriv G₀ ω + deriv F (s ω) * (ε / (2 * s ω)) - deriv G₀ (2 * ω₀ - ω))) = _
    congr 1
    have hc : s ω ^ 2 * (deriv (deriv F) (s ω) / (4 * s ω ^ 2) - deriv F (s ω) / (4 * s ω ^ 3)) +
        ε / 2 * (deriv F (s ω) * (ε / (2 * s ω))) =
        (1 / 4 : ℝ) * deriv (deriv F) (s ω) := by
      have h1 : ε / 2 * (deriv F (s ω) * (ε / (2 * s ω))) =
          ε ^ 2 * (deriv F (s ω) / (4 * s ω)) := by
        field_simp [hs_pos.ne']; ring
      rw [h1, hε2, one_mul]
      field_simp [hs_pos.ne']; ring
    linear_combination hc
  have hG01_tend : Tendsto (deriv G₀) (G.singSideFilter m ψ ω₀) (𝓝 (deriv G₀ ω₀)) :=
    hcG₀1.tendsto.mono_left hle_sing
  have hG01r_tend : Tendsto (fun ω ↦ deriv G₀ (2 * ω₀ - ω))
      (G.singSideFilter m ψ ω₀) (𝓝 (deriv G₀ ω₀)) := by
    have href : Tendsto (fun ω : ℝ ↦ 2 * ω₀ - ω) (G.singSideFilter m ψ ω₀) (𝓝 ω₀) := by
      have hc : Continuous (fun ω : ℝ ↦ 2 * ω₀ - ω) := continuous_const.sub continuous_id
      simpa [show 2 * ω₀ - ω₀ = ω₀ by ring] using hc.continuousAt.tendsto.mono_left hle_sing
    exact hcG₀1.tendsto.comp href
  have hG02_tend : Tendsto (deriv (deriv G₀)) (G.singSideFilter m ψ ω₀)
      (𝓝 (deriv (deriv G₀) ω₀)) := hcG₀2.tendsto.mono_left hle_sing
  have hF1_tend : Tendsto (fun ω ↦ deriv F (s ω)) (G.singSideFilter m ψ ω₀) (𝓝 (deriv F 0)) :=
    hcF1.tendsto.comp hs_tend
  have hF2_tend : Tendsto (fun ω ↦ deriv (deriv F) (s ω))
      (G.singSideFilter m ψ ω₀) (𝓝 (deriv (deriv F) 0)) :=
    hcF2.tendsto.comp hs_tend
  have htD : Tendsto (G.phiDIntegrand m ψ ω₀ H) (G.singSideFilter m ψ ω₀)
      (𝓝 ((1 / 2 : ℝ) * deriv F 0)) := by
    have ht' : Tendsto (fun ω ↦ ε * s ω * deriv G₀ ω + (1 / 2 : ℝ) * deriv F (s ω))
        (G.singSideFilter m ψ ω₀) (𝓝 ((1 / 2 : ℝ) * deriv F 0)) := by
      simpa using (((tendsto_const_nhds (x := ε)).mul hs_tend).mul hG01_tend).add
        ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hF1_tend)
    exact ht'.congr' hev_D.symm
  have htN : Tendsto (G.phiNIntegrand m ψ ω₀ H) (G.singSideFilter m ψ ω₀)
      (𝓝 (-(1 / 4 : ℝ) * deriv (deriv F) 0)) := by
    have ht' : Tendsto (fun ω ↦ -(s ω ^ 2 * deriv (deriv G₀) ω +
        (ε / 2) * (deriv G₀ ω - deriv G₀ (2 * ω₀ - ω)) +
        (1 / 4 : ℝ) * deriv (deriv F) (s ω)))
        (G.singSideFilter m ψ ω₀) (𝓝 (-(1 / 4 : ℝ) * deriv (deriv F) 0)) := by
      simpa using (((hs_tend.pow 2).mul hG02_tend).add
        ((tendsto_const_nhds (x := ε / 2)).mul (hG01_tend.sub hG01r_tend))).add
          ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hF2_tend) |>.neg
    exact ht'.congr' hev_N.symm
  have hns_tend : Tendsto (fun ω : ℝ ↦ Real.sqrt |ω - ω₀| * deriv H ω)
      (G.nonSingSideFilter m ψ ω₀) (𝓝 0) := by
    have hev_ns : (fun ω : ℝ ↦ Real.sqrt |ω - ω₀| * deriv H ω) =ᶠ[G.nonSingSideFilter m ψ ω₀]
        fun ω ↦ Real.sqrt |ω - ω₀| * deriv G₀ ω := by
      rw [nonSingSideFilter_def]
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds ω₀ hδ_pos),
        self_mem_nhdsWithin] with ω hball hns
      rw [Metric.mem_ball, Real.dist_eq] at hball
      rw [G.mem_nonSingSideSet_iff] at hns
      rw [hH_deriv_Uminus ω ⟨hball, hns⟩]
    have hle_ns := G.nonSingSideFilter_le_nhds m ψ ω₀
    have hsub_ns : Tendsto (fun ω : ℝ ↦ ω - ω₀) (G.nonSingSideFilter m ψ ω₀) (𝓝 0) := by
      have hc : Continuous (fun ω : ℝ ↦ ω - ω₀) := continuous_id.sub continuous_const
      simpa [sub_self] using hc.continuousAt.tendsto.mono_left hle_ns
    have hsqrt_ns : Tendsto (fun ω : ℝ ↦ Real.sqrt |ω - ω₀|)
        (G.nonSingSideFilter m ψ ω₀) (𝓝 0) := by
      simpa using hsub_ns.abs.sqrt
    have ht_ns : Tendsto (fun ω : ℝ ↦ Real.sqrt |ω - ω₀| * deriv G₀ ω)
        (G.nonSingSideFilter m ψ ω₀) (𝓝 0) := by
      simpa using hsqrt_ns.mul (hcG₀1.tendsto.mono_left hle_ns)
    exact ht_ns.congr' hev_ns.symm
  exact ⟨⟨hH_cd, ⟨_, htD⟩, ⟨_, htN⟩⟩, G.phiD_eq_of_tendsto htD, G.phiN_eq_of_tendsto htN, hns_tend⟩

end RodGeometry
end SquareRootCoordinatesAndReduction

end Papers.arxiv_2610_26276
