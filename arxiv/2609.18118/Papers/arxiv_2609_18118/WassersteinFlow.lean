module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Romana Crucinio, Sahani
   Pathiraja, "Preservation of Log-Concavity and Convergence of Wasserstein-Fisher-Rao Gradient
   Flows", arXiv:2609.18118 (v1), https://arxiv.org/abs/2609.18118v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18118.WassersteinFeynmanKac
public import Papers.arxiv_2609_18118.LogConcaveDivergences
public import PaperLib.Analysis.ODE.RiccatiSplitting

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2609_18118.ParabolicConvexity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Preservation of Log-Concavity under Wasserstein Gradient Flows

This module formalizes Lemma 1, Appendix A.1,
and Remark 1 of `arXiv:2609.18118v1`:

1. **Lemma 1 and Appendix A.1**: proves
   initial $(\frac{\alpha_\pi}{2} + c_0)$-strong convexity at $t = 0$
   (`initialPotential_strongConvexOn`), finite-horizon strong log-concavity preservation on
   $(0, t^*)$ when $\alpha_h - L_\pi < 0$ (`wassersteinFlow_preserves_logConcave_horizon`),
   uniform-in-time strong log-concavity preservation on $(0, \infty)$ when $\alpha_h - L_\pi > 0$
   (`wassersteinFlow_preserves_logConcave_uniform`), and global rational preservation when
   $\alpha_h - L_\pi = 0$ (`wassersteinFlow_preserves_logConcave_balanced`) directly for classical
   solutions of `SolvesWassersteinPDE` via Korevaar's two-point parabolic maximum principle
   (`ParabolicConvexity`: `wassersteinPDE_strongConvexOn_of_riccati`), alongside the Appendix A.1
   discrete Feynman--Kac--Girsanov residual curvature propagation
   (`wassersteinFlow_G_strongConvexOn_of_reentry*`) and the stationary Wasserstein PDE link
   (`solvesWassersteinPDE_stationary_logConcaveDensity`).
2. **Remark 1 (Gaussian distributions)**: proves
   $R(x) = -\frac{1}{2}\mathrm{Tr}(A) + \frac{1}{4}\|A(x - m_\pi)\|^2$ is globally convex with
   $\nabla^2 R(x)[v, v] = \frac{1}{2}\|A v\|^2 \ge 0$ unconditionally
   (`convexOn_schrodingerKinetic_gaussianPotential`, `hessian_schrodingerKinetic_gaussianPotential`)
   and proves global-in-time $(\frac{\alpha_\pi}{2} + \frac{c_0}{1 + 2 c_0 t})$-strong
   log-concavity preservation without horizon restriction directly for classical solutions of
   `SolvesWassersteinPDE` (`wassersteinFlow_preserves_logConcave_gaussian`) via
   `korevaar_parabolic_strongConvexOn` and `neg_wassersteinFlowOp_div_eq`.

## Main declarations

- `Papers.arxiv_2609_18118.tendsto_strongConvexOn_of_pointwise`
- `Papers.arxiv_2609_18118.initialPotential_strongConvexOn`
- `Papers.arxiv_2609_18118.wassersteinFlow_G_strongConvexOn_of_reentry_horizon`,
  `Papers.arxiv_2609_18118.wassersteinFlow_G_strongConvexOn_of_reentry_uniform`,
  `Papers.arxiv_2609_18118.wassersteinFlow_G_strongConvexOn_of_reentry_balanced`,
  `Papers.arxiv_2609_18118.wassersteinFlow_G_strongConvexOn_of_reentry`
- `Papers.arxiv_2609_18118.wassersteinFlow_preserves_logConcave_horizon`,
  `Papers.arxiv_2609_18118.wassersteinFlow_preserves_logConcave_uniform`,
  `Papers.arxiv_2609_18118.wassersteinFlow_preserves_logConcave_balanced`,
  `Papers.arxiv_2609_18118.solvesWassersteinPDE_stationary_logConcaveDensity`
- `Papers.arxiv_2609_18118.gaussianPotential`,
  `Papers.arxiv_2609_18118.contDiff_gaussianPotential`,
  `Papers.arxiv_2609_18118.gradient_gaussianPotential`,
  `Papers.arxiv_2609_18118.schrodingerKinetic_gaussianPotential`,
  `Papers.arxiv_2609_18118.convexOn_schrodingerKinetic_gaussianPotential`,
  `Papers.arxiv_2609_18118.hessian_schrodingerKinetic_gaussianPotential`,
  `Papers.arxiv_2609_18118.wassersteinFlow_preserves_logConcave_gaussian`

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Section 3 (`\label{lem:Wlogconc}`, lines 265–284; Remark 1, lines 288–291).
  - Appendix A.1 (`\label{sec:proofWlogconc}`, lines 771–820).
-/

public section

noncomputable section

open Filter MeasureTheory ODE Set Topology
open scoped Gradient InnerProductSpace Laplacian

namespace Papers.arxiv_2609_18118

private lemma residual_strongConvexOn_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V_π V_0 : E → ℝ} {V : ℝ → E → ℝ} {α_π δ α_d : ℝ}
    (hδ0 : 0 < δ) (hV_π : StrongConvexOn Set.univ α_π V_π)
    (hsc_diff : StrongConvexOn Set.univ α_d (fun x ↦ V_0 x - ((1 + δ) / 2) * V_π x))
    (hV₀ : V 0 = V_0) :
    StrongConvexOn Set.univ (wfrCZero α_d δ α_π) (fun x : E ↦ V 0 x - (1 / 2 : ℝ) * V_π x) := by
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq] at hV_π hsc_diff ⊢
  have hsum := hsc_diff.add (hV_π.smul (by positivity : 0 ≤ δ / 2))
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h2 := hsum.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [Pi.add_apply, smul_eq_mul] at h2
  have hid (w : E) : V 0 w - (1 / 2 : ℝ) * V_π w - (wfrCZero α_d δ α_π / 2) * ‖w‖ ^ 2 =
      (V_0 w - ((1 + δ) / 2) * V_π w - (α_d / 2) * ‖w‖ ^ 2) +
        (δ / 2) * (V_π w - (α_π / 2) * ‖w‖ ^ 2) := by
    rw [hV₀, wfrCZero_def]; ring
  dsimp only
  rw [hid x, hid y, hid (a • x + b • y)]
  simpa only [smul_eq_mul] using h2

section LemmaOneWassersteinFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise convergence preserves strong convexity along a sequence of potentials. -/
theorem tendsto_strongConvexOn_of_pointwise {κ : ℕ → ℝ} {κ_lim : ℝ}
    {F : ℕ → E → ℝ} {F_lim : E → ℝ}
    (hsc : ∀ᶠ N : ℕ in atTop, StrongConvexOn Set.univ (κ N) (F N))
    (hκ : Tendsto κ atTop (𝓝 κ_lim))
    (hF : ∀ x : E, Tendsto (fun N : ℕ ↦ F N x) atTop (𝓝 (F_lim x))) :
    StrongConvexOn Set.univ κ_lim F_lim := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h_ev : ∀ᶠ N : ℕ in atTop,
      F N (a • x + b • y) ≤ a * F N x + b * F N y - κ N / 2 * a * b * ‖x - y‖ ^ 2 := by
    refine hsc.mono fun N hN ↦ ?_
    have hN2 := hN.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hN2
    linarith
  have h_lim_rhs : Tendsto
      (fun N : ℕ ↦ a * F N x + b * F N y - κ N / 2 * a * b * ‖x - y‖ ^ 2)
      atTop (𝓝 (a * F_lim x + b * F_lim y - κ_lim / 2 * a * b * ‖x - y‖ ^ 2)) :=
    (((hF x).const_mul a).add ((hF y).const_mul b)).sub
      ((((hκ.div_const 2).mul_const a).mul_const b).mul_const (‖x - y‖ ^ 2))
  have hlim := le_of_tendsto_of_tendsto (hF (a • x + b • y)) h_lim_rhs h_ev
  simp only [smul_eq_mul]
  linarith

/-- Initial strong convexity at $t = 0$: under Assumptions 1 and 2, $V_0$ is
$(\frac{\alpha_\pi}{2} + c_0)$-strongly convex on $E$, where
$c_0 = \alpha_d + \frac{\delta}{2}\alpha_\pi$. -/
theorem initialPotential_strongConvexOn [FiniteDimensional ℝ E] {V_π V_0 : E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h : ℝ}
    (hass : WassersteinLogConcaveAssumptions V_π V_0 α_π L_π α_0 L_0 δ α_d α_h) :
    StrongConvexOn Set.univ (α_π / 2 + wfrCZero α_d δ α_π) V_0 := by
  obtain ⟨⟨_, _, _, hsc_π, _⟩, _, hδ0, _, _, hsc_diff, _, _, _⟩ := hass
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq] at hsc_π hsc_diff ⊢
  have h1 := hsc_π.smul (by linarith : 0 ≤ (1 + δ) / 2)
  have hsum := hsc_diff.add h1
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h2 := hsum.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [Pi.add_apply, smul_eq_mul] at h2 ⊢
  rw [wfrCZero_def]
  ring_nf at h2 ⊢
  linarith

private lemma wfrCZero_pos {α_d δ α_π : ℝ} (hα_d : 0 < α_d) (hδ0 : 0 < δ) (hα_π : 0 < α_π) :
    0 < wfrCZero α_d δ α_π := by
  rw [wfrCZero_def]
  positivity

private lemma stepSize_lt_delta {t δ : ℝ} {N : ℕ} (ht0 : 0 < t) (hδ0 : 0 < δ)
    (hN_ge1 : 1 ≤ N) (hN_gt : 2 * t / δ < (N : ℝ)) :
    0 < 2 * t / (N : ℝ) ∧ 2 * t / (N : ℝ) < δ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨div_pos (by positivity) hN_pos, ?_⟩
  rw [div_lt_iff₀ hN_pos]
  have hmul := (div_lt_iff₀ hδ0).mp hN_gt
  linarith

private lemma riccatiWIter_antitone_of_nonpos {τ μ c₀ : ℝ} (hτ : 0 ≤ τ) (hμ : μ ≤ 0) {N : ℕ}
    (hden_pos : ∀ m < N, 0 < 1 + τ * (riccatiWIter τ μ c₀ m + (τ / 2) * μ))
    (hpos : ∀ k ≤ N, 0 < riccatiWIter τ μ c₀ k) :
    ∀ {k : ℕ}, k ≤ N → riccatiWIter τ μ c₀ N ≤ riccatiWIter τ μ c₀ k := by
  intro k hk
  induction hk with
  | refl => exact le_rfl
  | @step m hm ih =>
    have ih' := ih (fun j hj ↦ hden_pos j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hpos j (Nat.le_succ_of_le hj))
    have hm1_pos : 0 < riccatiWIter τ μ c₀ (m + 1) := hpos (m + 1) le_rfl
    rw [riccatiWIter_succ, riccatiWStep_def] at hm1_pos ⊢
    have hden := hden_pos m (Nat.lt_succ_self m)
    have hnum_pos : 0 < riccatiWIter τ μ c₀ m + (τ / 2) * μ :=
      (div_pos_iff_of_pos_right hden).mp hm1_pos
    have hden_ge : 1 ≤ 1 + τ * (riccatiWIter τ μ c₀ m + (τ / 2) * μ) := by nlinarith
    have ha_le : riccatiWIter τ μ c₀ m + (τ / 2) * μ ≤ riccatiWIter τ μ c₀ m := by nlinarith
    exact ((div_le_self hnum_pos.le hden_ge).trans ha_le).trans ih'

section FiniteDimLemmaOne

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma tendsto_fkWPotentialIter_of_terminal {V_π V_0 ℰ_t : E → ℝ} {t : ℝ}
    (hlim : ∀ x : E,
      Tendsto (fun N : ℕ ↦ fkWTerminalPotential V_π V_0 (2 * t / (N : ℝ)) N x)
        atTop (𝓝 (ℰ_t x))) (x : E) :
    Tendsto (fun N : ℕ ↦ fkWPotentialIter V_π V_0 (2 * t / (N : ℝ)) N x)
      atTop (𝓝 (ℰ_t x - (1 / 2 : ℝ) * V_π x)) := by
  have hsub := (hlim x).sub (tendsto_const_nhds (x := (1 / 2 : ℝ) * V_π x))
  refine hsub.congr fun N ↦ ?_
  rw [fkWTerminalPotential_def]
  ring

/-- Appendix A.1 discrete Feynman--Kac residual strong convexity: $\mathcal{G}_t = \mathcal{E}_t -
\frac{1}{2} V_\pi$ is strongly convex on $(0, t^*)$ when $\alpha_h - L_\pi < 0$ under
Assumption 2(a) re-entry hypotheses. -/
theorem wassersteinFlow_G_strongConvexOn_of_reentry_horizon {V_π V_0 : E → ℝ}
    {α_π L_π δ α_d α_h : ℝ}
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (hδ0 : 0 < δ)
    (hα_d : 0 < α_d)
    (hsc_diff : StrongConvexOn Set.univ α_d (fun x ↦ V_0 x - ((1 + δ) / 2) * V_π x))
    (hα_h : 0 < α_h) (hH_cont : ContDiff ℝ 2 (schrodingerPotential V_π))
    (hsc_H : StrongConvexOn Set.univ α_h (schrodingerPotential V_π))
    (hneg : α_h - L_π < 0) {t : ℝ} (ht0 : 0 < t)
    (ht : t < riccatiWTanHorizon (Real.sqrt ((L_π - α_h) / 2)) (wfrCZero α_d δ α_π))
    {ℰ_t : E → ℝ}
    (hlim : ∀ x : E,
      Tendsto (fun N : ℕ ↦ fkWTerminalPotential V_π V_0 (2 * t / (N : ℝ)) N x)
        atTop (𝓝 (ℰ_t x))) :
    StrongConvexOn Set.univ
      (riccatiWTanSol (Real.sqrt ((L_π - α_h) / 2)) (wfrCZero α_d δ α_π) t)
      (fun x : E ↦ ℰ_t x - (1 / 2 : ℝ) * V_π x) := by
  have hα_π : 0 < α_π := hV_π.1
  set b := Real.sqrt ((L_π - α_h) / 2)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_sq : -2 * b ^ 2 = α_h - L_π := by
    dsimp [b]; rw [Real.sq_sqrt (by linarith)]; ring
  set c₀ := wfrCZero α_d δ α_π
  have hc₀ : 0 < c₀ := wfrCZero_pos hα_d hδ0 hα_π
  have hcsol_pos : 0 < riccatiWTanSol b c₀ t :=
    riccatiWTanSol_pos hb hc₀ ht0.le ht
  have hev_pos : ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      0 < riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ k := by
    simpa [hb_sq] using eventually_riccatiWIter_tan_pos hb hc₀ ht0.le ht
  have htend_c : Tendsto
      (fun N : ℕ ↦ riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ N)
      atTop (𝓝 (riccatiWTanSol b c₀ t)) := by
    simpa [hb_sq] using tendsto_riccatiWIter_tan hb hc₀ ht0.le ht
  have hev_half : ∀ᶠ N : ℕ in atTop,
      riccatiWTanSol b c₀ t / 2 < riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ N :=
    htend_c.eventually (Ioi_mem_nhds (half_lt_self hcsol_pos))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * t / δ)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev_pos
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hev_half
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt (2 * t * (L_π - α_h) / riccatiWTanSol b c₀ t)
  obtain ⟨N₅, hN₅⟩ := exists_nat_gt (max (2 * t) (2 * t * (L_π - α_h)))
  obtain ⟨N₆, hN₆⟩ := exists_nat_gt (t * (L_π - α_h) / c₀)
  have hsc_ev : ∀ᶠ N : ℕ in atTop,
      StrongConvexOn Set.univ
        (riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ N)
        (fkWPotentialIter V_π V_0 (2 * t / (N : ℝ)) N) := by
    refine eventually_atTop.mpr
      ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆) + 1, fun N hN ↦ ?_⟩
    have hN1 : N₁ ≤ N := by omega
    have hN2 : N₂ ≤ N := by omega
    have hN3 : N₃ ≤ N := by omega
    have hN4 : N₄ ≤ N := by omega
    have hN5 : N₅ ≤ N := by omega
    have hN6 : N₆ ≤ N := by omega
    have hN_ge1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hτ0, hτδ⟩ := stepSize_lt_delta ht0 hδ0 hN_ge1
      (lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN1))
    have ha_nn : 0 ≤ c₀ + (2 * t / (N : ℝ) / 2) * (α_h - L_π) := by
      have hlt6 : t * (L_π - α_h) / c₀ < (N : ℝ) := lt_of_lt_of_le hN₆ (Nat.cast_le.mpr hN6)
      have hmul6 : t * (L_π - α_h) < (N : ℝ) * c₀ := (div_lt_iff₀ hc₀).mp hlt6
      have hdiv6 : t * (L_π - α_h) / (N : ℝ) < c₀ := (div_lt_iff₀ hN_pos).mpr (by linarith)
      have heq :
          (2 * t / (N : ℝ) / 2) * (α_h - L_π) = -(t * (L_π - α_h) / (N : ℝ)) := by ring
      linarith
    refine fkWPotentialIter_strongConvexOn_of_reentry hV_π hδ0 hτ0 hτδ hα_d hsc_diff
      hα_h hH_cont hsc_H ha_nn hN_ge1 fun j _ hjN ↦ ?_
    have hden_pos : ∀ m < N, 0 < 1 + (2 * t / (N : ℝ)) *
        (riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ m +
          (2 * t / (N : ℝ) / 2) * (α_h - L_π)) := by
      intro m hm
      have hm_pos := hN₂ N hN2 m hm.le
      have hlt5_max : max (2 * t) (2 * t * (L_π - α_h)) < (N : ℝ) :=
        lt_of_lt_of_le hN₅ (Nat.cast_le.mpr hN5)
      have hlt5 : 2 * t * (L_π - α_h) < (N : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hlt5_max
      have hsq : (2 * t / (N : ℝ)) * ((2 * t / (N : ℝ) / 2) * (L_π - α_h)) < 1 := by
        have h1 : (2 * t / (N : ℝ)) * ((2 * t / (N : ℝ) / 2) * (L_π - α_h)) =
            (t / (N : ℝ)) * (2 * t * (L_π - α_h) / (N : ℝ)) := by ring
        rw [h1]
        have ha : t / (N : ℝ) < 1 := by
          rw [div_lt_one hN_pos]
          have h2t : 2 * t < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlt5_max
          linarith
        have hb' : 2 * t * (L_π - α_h) / (N : ℝ) < 1 := by
          rw [div_lt_one hN_pos]; exact hlt5
        nlinarith [div_nonneg ht0.le hN_pos.le]
      have hid : 1 + (2 * t / (N : ℝ)) *
          (riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ m +
            (2 * t / (N : ℝ) / 2) * (α_h - L_π)) =
          (1 - (2 * t / (N : ℝ)) * ((2 * t / (N : ℝ) / 2) * (L_π - α_h))) +
            (2 * t / (N : ℝ)) * riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ m := by ring
      rw [hid]
      nlinarith
    have hj_ge_N : riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ N ≤
        riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ j :=
      riccatiWIter_antitone_of_nonpos hτ0.le (by linarith) hden_pos (hN₂ N hN2) hjN.le
    have hN_half := hN₃ N hN3
    have hlt4 : 2 * t * (L_π - α_h) / riccatiWTanSol b c₀ t < (N : ℝ) :=
      lt_of_lt_of_le hN₄ (Nat.cast_le.mpr hN4)
    have hmul4 : 2 * t * (L_π - α_h) < (N : ℝ) * riccatiWTanSol b c₀ t :=
      (div_lt_iff₀ hcsol_pos).mp hlt4
    have hstep_small :
        (2 * t / (N : ℝ) / 2) * (L_π - α_h) < riccatiWTanSol b c₀ t / 2 := by
      have heq : 2 * t / (N : ℝ) / 2 = t / (N : ℝ) := by ring
      rw [heq, div_mul_eq_mul_div, div_lt_div_iff₀ hN_pos zero_lt_two]
      linarith
    have hshift : (2 * t / (N : ℝ) / 2) * (α_h - L_π) =
        -((2 * t / (N : ℝ) / 2) * (L_π - α_h)) := by ring
    linarith
  exact tendsto_strongConvexOn_of_pointwise hsc_ev htend_c
    (tendsto_fkWPotentialIter_of_terminal hlim)

/-- **Lemma 1(i) (`\label{lem:Wlogconc}`, fixed time horizon)**: when $\alpha_h - L_\pi < 0$,
let $b := \sqrt{(L_\pi - \alpha_h) / 2}$, $c_0 := \alpha_d + \frac{\delta}{2}\alpha_\pi$, and
$t^* := \frac{1}{2b}\arctan(c_0 / b) > 0$. For every $0 < t < t^*$ and every classical solution
$\rho_s = \mathrm{logConcaveDensity}(V_s)$ of `SolvesWassersteinPDE V_π` on $[0, t]$ with
$V_0$ at $s = 0$, $V_t$ is $(\frac{\alpha_\pi}{2} + c_t^{\mathrm{W,tan}})$-strongly convex on $E$
with $c_t^{\mathrm{W,tan}} = b \tan(\arctan(c_0 / b) - 2bt) > 0$. -/
theorem wassersteinFlow_preserves_logConcave_horizon {V_π V_0 : E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h : ℝ}
    (hass : WassersteinLogConcaveAssumptions V_π V_0 α_π L_π α_0 L_0 δ α_d α_h)
    (hneg : α_h - L_π < 0) {t : ℝ} (ht0 : 0 < t)
    (ht : t < riccatiWTanHorizon (Real.sqrt ((L_π - α_h) / 2)) (wfrCZero α_d δ α_π))
    {V : ℝ → E → ℝ} (hV₀ : V 0 = V_0)
    (h_c2 : ∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (V s))
    (h_int : ∀ s ∈ Set.Icc 0 t, Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_pde : SolvesWassersteinPDE V_π (fun s ↦ logConcaveDensity (V s))) :
    StrongConvexOn Set.univ
      (α_π / 2 + riccatiWTanSol (Real.sqrt ((L_π - α_h) / 2)) (wfrCZero α_d δ α_π) t) (V t) := by
  obtain ⟨hV_π, _, hδ0, _, hα_d, hsc_diff, _, _, hsc_H⟩ := hass
  have hα_π : 0 < α_π := hV_π.1
  set b := Real.sqrt ((L_π - α_h) / 2)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_sq : -2 * b ^ 2 = α_h - L_π := by
    dsimp [b]; rw [Real.sq_sqrt (by linarith)]; ring
  set c₀ := wfrCZero α_d δ α_π
  have hc₀ : 0 < c₀ := wfrCZero_pos hα_d hδ0 hα_π
  have h0_G : StrongConvexOn Set.univ (riccatiWTanSol b c₀ 0)
      (fun x : E ↦ V 0 x - (1 / 2 : ℝ) * V_π x) := by
    rw [riccatiWTanSol_zero hb.ne' c₀]
    exact residual_strongConvexOn_zero hδ0 hV_π.2.2.2.1 hsc_diff hV₀
  exact wassersteinPDE_strongConvexOn_of_riccati ht0 hV_π hsc_H
    (fun s hs ↦ riccatiWTanSol_pos hb hc₀ hs.1 (hs.2.trans_lt ht))
    (fun s hs ↦ (hasDerivAt_riccatiWTanSol hb hc₀ hs.1 (hs.2.trans_lt ht)).congr_deriv
      (by linarith [hb_sq]))
    h0_G h_c2 h_int h_grad h_pde

/-- Appendix A.1 discrete Feynman--Kac residual strong convexity: $\mathcal{G}_t = \mathcal{E}_t -
\frac{1}{2} V_\pi$ is strongly convex for all $t > 0$ when $\alpha_h - L_\pi > 0$ under
Assumption 2(a) re-entry hypotheses. -/
theorem wassersteinFlow_G_strongConvexOn_of_reentry_uniform {V_π V_0 : E → ℝ}
    {α_π L_π δ α_d α_h : ℝ}
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (hδ0 : 0 < δ)
    (hα_d : 0 < α_d)
    (hsc_diff : StrongConvexOn Set.univ α_d (fun x ↦ V_0 x - ((1 + δ) / 2) * V_π x))
    (hα_h : 0 < α_h) (hH_cont : ContDiff ℝ 2 (schrodingerPotential V_π))
    (hsc_H : StrongConvexOn Set.univ α_h (schrodingerPotential V_π))
    (hpos : 0 < α_h - L_π) {t : ℝ} (ht0 : 0 < t) {ℰ_t : E → ℝ}
    (hlim : ∀ x : E,
      Tendsto (fun N : ℕ ↦ fkWTerminalPotential V_π V_0 (2 * t / (N : ℝ)) N x)
        atTop (𝓝 (ℰ_t x))) :
    StrongConvexOn Set.univ
      (riccatiWHypSol (Real.sqrt ((α_h - L_π) / 2)) (wfrCZero α_d δ α_π) t)
      (fun x : E ↦ ℰ_t x - (1 / 2 : ℝ) * V_π x) := by
  have hα_π : 0 < α_π := hV_π.1
  set b := Real.sqrt ((α_h - L_π) / 2)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_sq : 2 * b ^ 2 = α_h - L_π := by
    dsimp [b]; rw [Real.sq_sqrt (by linarith)]; ring
  set c₀ := wfrCZero α_d δ α_π
  have hc₀ : 0 < c₀ := wfrCZero_pos hα_d hδ0 hα_π
  have hev_pos : ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      0 < riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ k := by
    simpa [hb_sq] using eventually_riccatiWIter_hyp_pos hb hc₀ ht0.le
  have htend_c : Tendsto
      (fun N : ℕ ↦ riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ N)
      atTop (𝓝 (riccatiWHypSol b c₀ t)) := by
    simpa [hb_sq] using tendsto_riccatiWIter_hyp hb hc₀ ht0.le
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * t / δ)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev_pos
  have hsc_ev : ∀ᶠ N : ℕ in atTop,
      StrongConvexOn Set.univ
        (riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ N)
        (fkWPotentialIter V_π V_0 (2 * t / (N : ℝ)) N) := by
    refine eventually_atTop.mpr ⟨max N₁ N₂ + 1, fun N hN ↦ ?_⟩
    have hN1 : N₁ ≤ N := by omega
    have hN2 : N₂ ≤ N := by omega
    have hN_ge1 : 1 ≤ N := by omega
    obtain ⟨hτ0, hτδ⟩ := stepSize_lt_delta ht0 hδ0 hN_ge1
      (lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN1))
    have ha_nn : 0 ≤ c₀ + (2 * t / (N : ℝ) / 2) * (α_h - L_π) := by positivity
    refine fkWPotentialIter_strongConvexOn_of_reentry hV_π hδ0 hτ0 hτδ hα_d hsc_diff
      hα_h hH_cont hsc_H ha_nn hN_ge1 fun j _ hjN ↦ ?_
    have hj_pos := hN₂ N hN2 j hjN.le
    have hterm_pos : 0 < (2 * t / (N : ℝ) / 2) * (α_h - L_π) := by positivity
    linarith
  exact tendsto_strongConvexOn_of_pointwise hsc_ev htend_c
    (tendsto_fkWPotentialIter_of_terminal hlim)

/-- **Lemma 1(ii) (`\label{lem:Wlogconc}`, uniform in time)**: when $\alpha_h - L_\pi > 0$,
let $b := \sqrt{(\alpha_h - L_\pi) / 2}$ and $c_0 := \alpha_d + \frac{\delta}{2}\alpha_\pi$. For
every $t > 0$ and every classical solution $\rho_s = \mathrm{logConcaveDensity}(V_s)$ of
`SolvesWassersteinPDE V_π` on $[0, t]$ with $V_0$ at $s = 0$, $V_t$ is
$(\frac{\alpha_\pi}{2} + c_t^{\mathrm{W,hyp}})$-strongly convex on $E$ with
$c_t^{\mathrm{W,hyp}} = b \frac{(b + c_0) - e^{-4bt}(b - c_0)}{(b + c_0) + e^{-4bt}(b - c_0)}
> 0$. -/
theorem wassersteinFlow_preserves_logConcave_uniform {V_π V_0 : E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h : ℝ}
    (hass : WassersteinLogConcaveAssumptions V_π V_0 α_π L_π α_0 L_0 δ α_d α_h)
    (hpos : 0 < α_h - L_π) {t : ℝ} (ht0 : 0 < t)
    {V : ℝ → E → ℝ} (hV₀ : V 0 = V_0)
    (h_c2 : ∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (V s))
    (h_int : ∀ s ∈ Set.Icc 0 t, Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_pde : SolvesWassersteinPDE V_π (fun s ↦ logConcaveDensity (V s))) :
    StrongConvexOn Set.univ
      (α_π / 2 + riccatiWHypSol (Real.sqrt ((α_h - L_π) / 2)) (wfrCZero α_d δ α_π) t) (V t) := by
  obtain ⟨hV_π, _, hδ0, _, hα_d, hsc_diff, _, _, hsc_H⟩ := hass
  have hα_π : 0 < α_π := hV_π.1
  set b := Real.sqrt ((α_h - L_π) / 2)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_sq : 2 * b ^ 2 = α_h - L_π := by
    dsimp [b]; rw [Real.sq_sqrt (by linarith)]; ring
  set c₀ := wfrCZero α_d δ α_π
  have hc₀ : 0 < c₀ := wfrCZero_pos hα_d hδ0 hα_π
  have h0_G : StrongConvexOn Set.univ (riccatiWHypSol b c₀ 0)
      (fun x : E ↦ V 0 x - (1 / 2 : ℝ) * V_π x) := by
    rw [riccatiWHypSol_zero hb.ne' c₀]
    exact residual_strongConvexOn_zero hδ0 hV_π.2.2.2.1 hsc_diff hV₀
  exact wassersteinPDE_strongConvexOn_of_riccati ht0 hV_π hsc_H
    (fun s hs ↦ riccatiWHypSol_pos hb hc₀ hs.1)
    (fun s hs ↦ (hasDerivAt_riccatiWHypSol hb hc₀ hs.1).congr_deriv (by rw [hb_sq]))
    h0_G h_c2 h_int h_grad h_pde

/-- Appendix A.1 discrete Feynman--Kac residual strong convexity: $\mathcal{G}_t = \mathcal{E}_t -
\frac{1}{2} V_\pi$ is strongly convex in the critical balanced regime $\alpha_h - L_\pi = 0$ under
Assumption 2(a) re-entry hypotheses. -/
theorem wassersteinFlow_G_strongConvexOn_of_reentry_balanced {V_π V_0 : E → ℝ}
    {α_π L_π δ α_d α_h : ℝ}
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (hδ0 : 0 < δ)
    (hα_d : 0 < α_d)
    (hsc_diff : StrongConvexOn Set.univ α_d (fun x ↦ V_0 x - ((1 + δ) / 2) * V_π x))
    (hα_h : 0 < α_h) (hH_cont : ContDiff ℝ 2 (schrodingerPotential V_π))
    (hsc_H : StrongConvexOn Set.univ α_h (schrodingerPotential V_π))
    (hbal : α_h - L_π = 0) {t : ℝ} (ht0 : 0 < t) {ℰ_t : E → ℝ}
    (hlim : ∀ x : E,
      Tendsto (fun N : ℕ ↦ fkWTerminalPotential V_π V_0 (2 * t / (N : ℝ)) N x)
        atTop (𝓝 (ℰ_t x))) :
    StrongConvexOn Set.univ
      (riccatiWZeroSol (wfrCZero α_d δ α_π) t)
      (fun x : E ↦ ℰ_t x - (1 / 2 : ℝ) * V_π x) := by
  have hα_π : 0 < α_π := hV_π.1
  set c₀ := wfrCZero α_d δ α_π
  have hc₀ : 0 < c₀ := wfrCZero_pos hα_d hδ0 hα_π
  have hev_pos : ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      0 < riccatiWIter (2 * t / (N : ℝ)) 0 c₀ k :=
    eventually_riccatiWIter_zero_pos hc₀ ht0.le
  have htend_c : Tendsto
      (fun N : ℕ ↦ riccatiWIter (2 * t / (N : ℝ)) 0 c₀ N)
      atTop (𝓝 (riccatiWZeroSol c₀ t)) :=
    tendsto_riccatiWIter_zero hc₀ ht0.le
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * t / δ)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev_pos
  have hsc_ev : ∀ᶠ N : ℕ in atTop,
      StrongConvexOn Set.univ
        (riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ N)
        (fkWPotentialIter V_π V_0 (2 * t / (N : ℝ)) N) := by
    refine eventually_atTop.mpr ⟨max N₁ N₂ + 1, fun N hN ↦ ?_⟩
    have hN1 : N₁ ≤ N := by omega
    have hN2 : N₂ ≤ N := by omega
    have hN_ge1 : 1 ≤ N := by omega
    obtain ⟨hτ0, hτδ⟩ := stepSize_lt_delta ht0 hδ0 hN_ge1
      (lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN1))
    have ha_nn : 0 ≤ c₀ + (2 * t / (N : ℝ) / 2) * (α_h - L_π) := by
      rw [hbal]; linarith
    refine fkWPotentialIter_strongConvexOn_of_reentry hV_π hδ0 hτ0 hτδ hα_d hsc_diff
      hα_h hH_cont hsc_H ha_nn hN_ge1 fun j _ hjN ↦ ?_
    have hj_pos := hN₂ N hN2 j hjN.le
    rw [hbal, mul_zero, add_zero]
    exact hj_pos
  have htend_c' : Tendsto
      (fun N : ℕ ↦ riccatiWIter (2 * t / (N : ℝ)) (α_h - L_π) c₀ N)
      atTop (𝓝 (riccatiWZeroSol c₀ t)) := by
    simpa [hbal] using htend_c
  exact tendsto_strongConvexOn_of_pointwise hsc_ev htend_c'
    (tendsto_fkWPotentialIter_of_terminal hlim)

/-- **Critical balanced regime ($\alpha_h - L_\pi = 0$) of Lemma 1**: for every $t > 0$ and every
classical solution $\rho_s = \mathrm{logConcaveDensity}(V_s)$ of `SolvesWassersteinPDE V_π` on
$[0, t]$ with $V_0$ at $s = 0$, $V_t$ is
$(\frac{\alpha_\pi}{2} + \frac{c_0}{1 + 2c_0 t})$-strongly convex on $E$. -/
theorem wassersteinFlow_preserves_logConcave_balanced {V_π V_0 : E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h : ℝ}
    (hass : WassersteinLogConcaveAssumptions V_π V_0 α_π L_π α_0 L_0 δ α_d α_h)
    (hbal : α_h - L_π = 0) {t : ℝ} (ht0 : 0 < t)
    {V : ℝ → E → ℝ} (hV₀ : V 0 = V_0)
    (h_c2 : ∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (V s))
    (h_int : ∀ s ∈ Set.Icc 0 t, Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_pde : SolvesWassersteinPDE V_π (fun s ↦ logConcaveDensity (V s))) :
    StrongConvexOn Set.univ
      (α_π / 2 + riccatiWZeroSol (wfrCZero α_d δ α_π) t) (V t) := by
  obtain ⟨hV_π, _, hδ0, _, hα_d, hsc_diff, _, _, hsc_H⟩ := hass
  have hα_π : 0 < α_π := hV_π.1
  set c₀ := wfrCZero α_d δ α_π
  have hc₀ : 0 < c₀ := wfrCZero_pos hα_d hδ0 hα_π
  have h0_G : StrongConvexOn Set.univ (riccatiWZeroSol c₀ 0)
      (fun x : E ↦ V 0 x - (1 / 2 : ℝ) * V_π x) := by
    rw [riccatiWZeroSol_zero c₀]
    exact residual_strongConvexOn_zero hδ0 hV_π.2.2.2.1 hsc_diff hV₀
  exact wassersteinPDE_strongConvexOn_of_riccati ht0 hV_π hsc_H
    (fun s hs ↦ riccatiWZeroSol_pos hc₀ hs.1)
    (fun s hs ↦ (hasDerivAt_riccatiWZeroSol hc₀ hs.1).congr_deriv (by rw [hbal]))
    h0_G h_c2 h_int h_grad h_pde

/-- Unified Appendix A.1 discrete Feynman--Kac residual strong convexity under Assumption 2(a)
re-entry: for any $\alpha_h - L_\pi \in \mathbb{R}$, $\mathcal{E}_t - \frac{1}{2} V_\pi$ is
`riccatiSplitWSubstep t (α_h - L_π) (wfrCZero α_d δ α_π)`-strongly convex whenever $t > 0$
stays below the finite-horizon blowup time if $\alpha_h - L_\pi < 0$. -/
theorem wassersteinFlow_G_strongConvexOn_of_reentry {V_π V_0 : E → ℝ}
    {α_π L_π δ α_d α_h t : ℝ}
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (hδ0 : 0 < δ) (ht0 : 0 < t)
    (hα_d : 0 < α_d)
    (hsc_diff : StrongConvexOn Set.univ α_d (fun x ↦ V_0 x - ((1 + δ) / 2) * V_π x))
    (hα_h : 0 < α_h) (hH_cont : ContDiff ℝ 2 (schrodingerPotential V_π))
    (hsc_H : StrongConvexOn Set.univ α_h (schrodingerPotential V_π))
    (hhor : α_h - L_π < 0 →
      t < riccatiWTanHorizon (Real.sqrt ((L_π - α_h) / 2)) (wfrCZero α_d δ α_π))
    {ℰ_t : E → ℝ}
    (hlim : ∀ x : E,
      Tendsto (fun N : ℕ ↦ fkWTerminalPotential V_π V_0 (2 * t / (N : ℝ)) N x)
        atTop (𝓝 (ℰ_t x))) :
    StrongConvexOn Set.univ
      (riccatiSplitWSubstep t (α_h - L_π) (wfrCZero α_d δ α_π))
      (fun x : E ↦ ℰ_t x - (1 / 2 : ℝ) * V_π x) := by
  rw [riccatiSplitWSubstep_def]
  rcases lt_trichotomy (α_h - L_π) 0 with hlt | heq | hgt
  · rw [ite_eq_left hlt]
    have hsqrt : Real.sqrt (-(α_h - L_π) / 2) = Real.sqrt ((L_π - α_h) / 2) := by ring_nf
    rw [hsqrt]
    exact wassersteinFlow_G_strongConvexOn_of_reentry_horizon hV_π hδ0 hα_d hsc_diff
      hα_h hH_cont hsc_H hlt ht0 (hhor hlt) hlim
  · rw [ite_eq_right (not_lt.mpr heq.ge), ite_eq_right (not_lt.mpr heq.le)]
    exact wassersteinFlow_G_strongConvexOn_of_reentry_balanced hV_π hδ0 hα_d hsc_diff
      hα_h hH_cont hsc_H heq ht0 hlim
  · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt]
    exact wassersteinFlow_G_strongConvexOn_of_reentry_uniform hV_π hδ0 hα_d hsc_diff
      hα_h hH_cont hsc_H hgt ht0 hlim

/-- Stationary equilibrium link for the Wasserstein gradient-flow PDE: for any $C^2$
$\alpha_\pi$-strongly convex potential $V_\pi$, the target density
$\pi = \mathrm{logConcaveDensity}(V_\pi)$ is a stationary solution of `SolvesWassersteinPDE V_π`.
-/
theorem solvesWassersteinPDE_stationary_logConcaveDensity {V_π : E → ℝ} {α_π : ℝ}
    (hα_π : 0 < α_π) (hV_π_c2 : ContDiff ℝ 2 V_π) (hV_π : StrongConvexOn Set.univ α_π V_π) :
    SolvesWassersteinPDE V_π (fun _ ↦ logConcaveDensity V_π) := by
  intro t _ x
  have hzero : wassersteinFlowOp V_π (logConcaveDensity V_π) x = 0 := by
    rw [wassersteinFlowOp_logConcaveDensity hα_π hV_π hV_π_c2 hα_π hV_π hV_π_c2 x]
    simp
  rw [hzero]
  exact hasDerivAt_const t (logConcaveDensity V_π x)

end FiniteDimLemmaOne

end LemmaOneWassersteinFlow

section RemarkOneGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gaussian quadratic potential $V_\pi(x) = \frac{1}{2}\langle x - m_\pi, A(x - m_\pi)\rangle$
with precision operator $A = C_\pi^{-1} : E \to_L[ℝ] E$. -/
@[expose] def gaussianPotential (A : E →L[ℝ] E) (m_π x : E) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (x - m_π) (A (x - m_π))

/-- Definitional unfolding lemma for `gaussianPotential`. -/
theorem gaussianPotential_def (A : E →L[ℝ] E) (m_π x : E) :
    gaussianPotential A m_π x = (1 / 2 : ℝ) * inner ℝ (x - m_π) (A (x - m_π)) :=
  rfl

section CompleteGaussian

variable [CompleteSpace E]

/-- Gradient of a Gaussian potential with symmetric precision $A$:
$\nabla V_\pi(x) = A(x - m_\pi)$. -/
theorem gradient_gaussianPotential {A : E →L[ℝ] E}
    (hA : ∀ u v : E, inner ℝ (A u) v = inner ℝ u (A v)) (m_π x : E) :
    ∇ (gaussianPotential A m_π) x = A (x - m_π) := by
  have hd : HasFDerivAt (gaussianPotential A m_π)
      ((InnerProductSpace.toDual ℝ E) (A (x - m_π))) x := by
    rw [hasFDerivAt_iff_tendsto]
    have h_id : ∀ y : E,
        gaussianPotential A m_π y - gaussianPotential A m_π x -
          ((InnerProductSpace.toDual ℝ E) (A (x - m_π))) (y - x) =
        (1 / 2 : ℝ) * inner ℝ (y - x) (A (y - x)) := by
      intro y
      simp only [gaussianPotential_def, InnerProductSpace.toDual_apply_apply]
      have hdecomp : y - m_π = (x - m_π) + (y - x) := by abel
      have hsymm : inner ℝ (y - x) (A (x - m_π)) = inner ℝ (x - m_π) (A (y - x)) := by
        rw [real_inner_comm, hA]
      rw [hdecomp, map_add, inner_add_left, inner_add_right, inner_add_right, hsymm,
        hA (x - m_π) (y - x)]
      ring
    simp_rw [h_id]
    have h_o : (fun y : E ↦ (1 / 2 : ℝ) * inner ℝ (y - x) (A (y - x))) =o[𝓝 x]
        fun y : E ↦ y - x := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      set M := (1 / 2 : ℝ) * ‖A‖ + 1
      have hM : 0 < M := by positivity
      refine Metric.eventually_nhds_iff.mpr ⟨c / M, div_pos hc hM, fun y hy ↦ ?_⟩
      rw [dist_eq_norm] at hy
      have hM_le : (1 / 2 : ℝ) * ‖A‖ ≤ M := by dsimp [M]; linarith
      calc
        ‖(1 / 2 : ℝ) * inner ℝ (y - x) (A (y - x))‖
            = (1 / 2 : ℝ) * |inner ℝ (y - x) (A (y - x))| := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ (1 / 2 : ℝ) * (‖y - x‖ * ‖A (y - x)‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ (1 / 2 : ℝ) * (‖y - x‖ * (‖A‖ * ‖y - x‖)) := by
              gcongr; exact A.le_opNorm _
        _ = ((1 / 2 : ℝ) * ‖A‖ * ‖y - x‖) * ‖y - x‖ := by ring
        _ ≤ (M * (c / M)) * ‖y - x‖ := by gcongr
        _ = c * ‖y - x‖ := by
              have hM_ne : M ≠ 0 := hM.ne'
              field_simp
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h_o.def (half_pos hε)] with y hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hyx : ‖y - x‖ = 0
    · simp [hyx, hε]
    · have hnorm_pos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hyx)
      calc
        ‖y - x‖⁻¹ * ‖(1 / 2 : ℝ) * inner ℝ (y - x) (A (y - x))‖
            ≤ ‖y - x‖⁻¹ * ((ε / 2) * ‖y - x‖) := by gcongr
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (gaussianPotential A m_π) x) = A (x - m_π)
  rw [hd.fderiv, LinearIsometryEquiv.symm_apply_apply]

end CompleteGaussian

section FiniteDimGaussian

variable [FiniteDimensional ℝ E]

private lemma hessianPotential_gaussianPotential {A : E →L[ℝ] E}
    (hA : ∀ u v : E, inner ℝ (A u) v = inner ℝ u (A v)) (m_π y : E) :
    hessianPotential (gaussianPotential A m_π) y = (innerSL ℝ).comp A := by
  have hfd_V : fderiv ℝ (gaussianPotential A m_π) =
      fun z : E ↦ innerSL ℝ (A (z - m_π)) := by
    funext z
    ext w
    have hinner : fderiv ℝ (gaussianPotential A m_π) z w =
        inner ℝ (∇ (gaussianPotential A m_π) z) w :=
      InnerProductSpace.toDual_symm_apply.symm
    rw [hinner, gradient_gaussianPotential hA m_π z, innerSL_apply_apply]
  rw [hessianPotential_def, hfd_V]
  have hd1 : HasFDerivAt (fun z : E ↦ z - m_π) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const m_π
  have hd2 : HasFDerivAt (fun z : E ↦ innerSL ℝ (A (z - m_π))) ((innerSL ℝ).comp A) y := by
    simpa [Function.comp_def] using ((innerSL ℝ).comp A).hasFDerivAt.comp y hd1
  rw [hd2.fderiv]

omit [FiniteDimensional ℝ E] in
/-- Twice continuous differentiability of `gaussianPotential A m_π`. -/
theorem contDiff_gaussianPotential (A : E →L[ℝ] E) (m_π : E) :
    ContDiff ℝ 2 (gaussianPotential A m_π) := by
  have heq : gaussianPotential A m_π =
      fun x : E ↦ (1 / 2 : ℝ) * inner ℝ (x - m_π) (A (x - m_π)) := rfl
  rw [heq]
  have hlin : ContDiff ℝ 2 (fun x : E ↦ x - m_π) := contDiff_id.sub contDiff_const
  exact contDiff_const.mul (hlin.inner ℝ (A.contDiff.comp hlin))

/-- Exact quadratic formula for the Schrödinger kinetic potential of a Gaussian target:
$R(x) = -\frac{1}{2}\mathrm{Tr}(A) + \frac{1}{4}\|A(x - m_\pi)\|^2$ (Remark 1, lines 288–291). -/
theorem schrodingerKinetic_gaussianPotential {A : E →L[ℝ] E}
    (hA : ∀ u v : E, inner ℝ (A u) v = inner ℝ u (A v)) (m_π x : E) :
    schrodingerKinetic (gaussianPotential A m_π) x =
      -(1 / 2 : ℝ) * LinearMap.trace ℝ E A.toLinearMap +
        (1 / 4 : ℝ) * ‖A (x - m_π)‖ ^ 2 := by
  have hlap_const :
      Δ (gaussianPotential A m_π) x = LinearMap.trace ℝ E A.toLinearMap := by
    let hb := stdOrthonormalBasis ℝ E
    rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply,
      LinearMap.trace_eq_matrix_trace ℝ hb.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change hessianPotential (gaussianPotential A m_π) x (hb i) (hb i) = _
    rw [hessianPotential_gaussianPotential hA m_π x, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, hb.repr_apply_apply, real_inner_comm]
  rw [schrodingerKinetic_apply, hlap_const, gradient_gaussianPotential hA m_π x]

/-- Global convexity of the Schrödinger kinetic potential $R$ for any Gaussian target potential
(Remark 1, lines 288–291). -/
theorem convexOn_schrodingerKinetic_gaussianPotential {A : E →L[ℝ] E}
    (hA : ∀ u v : E, inner ℝ (A u) v = inner ℝ u (A v)) (m_π : E) :
    ConvexOn ℝ Set.univ (schrodingerKinetic (gaussianPotential A m_π)) := by
  have hR_eq : schrodingerKinetic (gaussianPotential A m_π) =
      fun x : E ↦ -(1 / 2 : ℝ) * LinearMap.trace ℝ E A.toLinearMap +
        (1 / 4 : ℝ) * ‖A (x - m_π)‖ ^ 2 :=
    funext (schrodingerKinetic_gaussianPotential hA m_π)
  rw [hR_eq]
  have hnorm2 : ConvexOn ℝ Set.univ (fun w : E ↦ ‖w‖ ^ 2) :=
    (convexOn_univ_norm).pow (fun w _ ↦ norm_nonneg w) 2
  have hquad : ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 4 : ℝ) * ‖A (x - m_π)‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have haff : A ((a • x + b • y) - m_π) = a • A (x - m_π) + b • A (y - m_π) := by
      have hcomb : (a • x + b • y) - m_π = a • (x - m_π) + b • (y - m_π) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      rw [hcomb, map_add, map_smul, map_smul]
    have hcv := hnorm2.2 (mem_univ (A (x - m_π))) (mem_univ (A (y - m_π))) ha hb hab
    simp only [smul_eq_mul] at hcv ⊢
    rw [haff]
    nlinarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hquad.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have hc : a * (-(1 / 2 : ℝ) * LinearMap.trace ℝ E A.toLinearMap) +
      b * (-(1 / 2 : ℝ) * LinearMap.trace ℝ E A.toLinearMap) =
      -(1 / 2 : ℝ) * LinearMap.trace ℝ E A.toLinearMap := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- **Remark 1 (Gaussian distributions, lines 288–291)**: for a Gaussian potential
$V_\pi(x) = \frac{1}{2}\langle x - m_\pi, A(x - m_\pi)\rangle$ with symmetric precision
$A = C_\pi^{-1}$, the Schrödinger kinetic potential $R$ satisfies
$\nabla^2 R(x)[v, v] = \frac{1}{2}\|A v\|^2 \ge 0$ unconditionally. -/
theorem hessian_schrodingerKinetic_gaussianPotential {A : E →L[ℝ] E}
    (hA : ∀ u v : E, inner ℝ (A u) v = inner ℝ u (A v)) (m_π x v : E) :
    hessianPotential (schrodingerKinetic (gaussianPotential A m_π)) x v v =
      (1 / 2 : ℝ) * ‖A v‖ ^ 2 ∧
      0 ≤ hessianPotential (schrodingerKinetic (gaussianPotential A m_π)) x v v := by
  have hR_eq : schrodingerKinetic (gaussianPotential A m_π) =
      fun y : E ↦ -(1 / 2 : ℝ) * LinearMap.trace ℝ E A.toLinearMap +
        (1 / 4 : ℝ) * ‖A (y - m_π)‖ ^ 2 :=
    funext (schrodingerKinetic_gaussianPotential hA m_π)
  have hdR1 : ∀ y : E,
      HasFDerivAt (schrodingerKinetic (gaussianPotential A m_π))
        ((1 / 2 : ℝ) • innerSL ℝ (A (A (y - m_π)))) y := by
    intro y
    rw [hR_eq]
    have h1 : HasFDerivAt (fun z : E ↦ A (z - m_π)) A y := by
      simpa [Function.comp_def] using A.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const m_π)
    have hderiv_eq : (1 / 4 : ℝ) • (2 • (innerSL ℝ (A (y - m_π))).comp A) =
        (1 / 2 : ℝ) • innerSL ℝ (A (A (y - m_π))) := by
      ext w
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, smul_eq_mul, hA (A (y - m_π)) w]
      ring
    rw [← hderiv_eq]
    exact (h1.norm_sq.const_mul (1 / 4 : ℝ)).const_add
      (-(1 / 2 : ℝ) * LinearMap.trace ℝ E A.toLinearMap)
  have hfdR : fderiv ℝ (schrodingerKinetic (gaussianPotential A m_π)) =
      fun y : E ↦ (1 / 2 : ℝ) • innerSL ℝ (A (A (y - m_π))) := by
    funext y; exact (hdR1 y).fderiv
  have hdR2 : HasFDerivAt (fderiv ℝ (schrodingerKinetic (gaussianPotential A m_π)))
      ((1 / 2 : ℝ) • ((innerSL ℝ).comp (A.comp A))) x := by
    rw [hfdR]
    have h1 : HasFDerivAt (fun z : E ↦ A (A (z - m_π))) (A.comp A) x := by
      simpa [Function.comp_def] using
        (A.comp A).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const m_π)
    exact ((innerSL ℝ).hasFDerivAt.comp x h1).const_smul (1 / 2 : ℝ)
  have hquad : hessianPotential (schrodingerKinetic (gaussianPotential A m_π)) x v v =
      (1 / 2 : ℝ) * ‖A v‖ ^ 2 := by
    rw [hessianPotential_def, hdR2.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, hA (A v) v, real_inner_self_eq_norm_sq]
  exact ⟨hquad, hquad ▸ by positivity⟩

section GaussianLogConcavePreservation

variable [MeasurableSpace E] [BorelSpace E]

/-- **Remark 1 global Wasserstein log-concavity preservation for Gaussian targets**: when
$V_\pi(x) = \frac{1}{2}\langle x - m_\pi, A(x - m_\pi)\rangle$ is $\alpha_\pi$-strongly convex
with symmetric precision $A$, then $\nabla^2 R \succeq 0$ everywhere (`R` is globally convex),
so any classical solution $\rho_s = \mathrm{logConcaveDensity}(V_s)$ of
`SolvesWassersteinPDE V_π` on $[0, t]$ with $V_0$ at $s = 0$ preserves
$(\frac{\alpha_\pi}{2} + \frac{c_0}{1 + 2 c_0 t})$-strong log-concavity for **all** $t > 0$
unconditionally, without any finite-horizon restriction or $L_\pi$-smoothness threshold. -/
theorem wassersteinFlow_preserves_logConcave_gaussian {A : E →L[ℝ] E}
    (hA : ∀ u v : E, inner ℝ (A u) v = inner ℝ u (A v)) (m_π : E)
    {V_0 : E → ℝ} {α_π δ α_d : ℝ}
    (hα_π : 0 < α_π) (hV_π : StrongConvexOn Set.univ α_π (gaussianPotential A m_π))
    (hδ0 : 0 < δ) (hα_d : 0 < α_d)
    (hsc_diff : StrongConvexOn Set.univ α_d
      (fun x ↦ V_0 x - ((1 + δ) / 2) * gaussianPotential A m_π x))
    {t : ℝ} (ht0 : 0 < t)
    {V : ℝ → E → ℝ} (hV₀ : V 0 = V_0)
    (h_c2 : ∀ s ∈ Set.Icc 0 t, ContDiff ℝ 2 (V s))
    (h_int : ∀ s ∈ Set.Icc 0 t, Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_pde : SolvesWassersteinPDE (gaussianPotential A m_π) (fun s ↦ logConcaveDensity (V s))) :
    StrongConvexOn Set.univ
      (α_π / 2 + riccatiWZeroSol (wfrCZero α_d δ α_π) t) (V t) := by
  set V_π := gaussianPotential A m_π
  set c₀ := wfrCZero α_d δ α_π
  have hc₀ : 0 < c₀ := wfrCZero_pos hα_d hδ0 hα_π
  have hV_π_grad : ∃ K_π : ℝ, ∀ x : E, ‖∇ V_π x‖ ≤ K_π * (1 + ‖x‖) := by
    refine ⟨‖A‖ * (1 + ‖m_π‖), fun x ↦ ?_⟩
    rw [gradient_gaussianPotential hA m_π x]
    have h1 : ‖A (x - m_π)‖ ≤ ‖A‖ * ‖x - m_π‖ := A.le_opNorm _
    have h2 : ‖x - m_π‖ ≤ ‖x‖ + ‖m_π‖ := norm_sub_le x m_π
    have h3 : ‖x‖ + ‖m_π‖ ≤ (1 + ‖m_π‖) * (1 + ‖x‖) := by
      nlinarith [norm_nonneg x, norm_nonneg m_π]
    calc ‖A (x - m_π)‖ ≤ ‖A‖ * ‖x - m_π‖ := h1
      _ ≤ ‖A‖ * ((1 + ‖m_π‖) * (1 + ‖x‖)) := by gcongr; linarith
      _ = ‖A‖ * (1 + ‖m_π‖) * (1 + ‖x‖) := by ring
  have hQ_mid : ∀ x y : E, (0 / 8 : ℝ) * ‖x - y‖ ^ 2 ≤
      (1 / 2 : ℝ) * schrodingerKinetic V_π x + (1 / 2 : ℝ) * schrodingerKinetic V_π y -
        schrodingerKinetic V_π ((1 / 2 : ℝ) • (x + y)) := fun x y ↦ by
    have hmid :=
      (strongConvexOn_zero.mpr (convexOn_schrodingerKinetic_gaussianPotential hA m_π)).midpoint_le
        x y
    rw [← one_div] at hmid
    linarith
  have h0_G : StrongConvexOn Set.univ (riccatiWZeroSol c₀ 0)
      (fun x : E ↦ V 0 x - (1 / 2 : ℝ) * V_π x) := by
    rw [riccatiWZeroSol_zero c₀]
    exact residual_strongConvexOn_zero hδ0 hV_π hsc_diff hV₀
  have h_evol : ∀ s ∈ Set.Icc 0 t, ∀ x : E,
      let G : ℝ → E → ℝ := fun u y ↦
        -Real.log (logConcaveDensity (V u) y) - (1 / 2 : ℝ) * V_π y
      HasDerivAt (fun u : ℝ ↦ G u x)
        (Δ (G s) x - ‖∇ (G s) x‖ ^ 2 - 0 * G s x + schrodingerKinetic V_π x + (0 : ℝ)) s := by
    intro s hs x
    dsimp only
    have hZ := logConcavePartition_pos_of_contDiff_integrable (h_c2 s hs) (h_int s hs)
    have hG_d := ((h_pde s hs.1 x).log (logConcaveDensity_pos_of_pos_partition hZ x).1.ne').neg
      |>.sub_const ((1 / 2 : ℝ) * V_π x)
    refine hG_d.congr_deriv ?_
    have hexp := neg_wassersteinFlowOp_div_eq (contDiff_gaussianPotential A m_π)
      (h_c2 s hs) hZ x
    dsimp only at hexp
    linarith
  exact korevaar_parabolic_strongConvexOn (C_t := fun _ ↦ (0 : ℝ)) ht0 le_rfl
    (contDiff_gaussianPotential A m_π) hV_π_grad hV_π hQ_mid
    (fun s hs ↦ riccatiWZeroSol_pos hc₀ hs.1)
    (fun s hs ↦ (hasDerivAt_riccatiWZeroSol hc₀ hs.1).congr_deriv (by ring))
    h0_G h_c2 h_int h_grad h_evol

/-- Joint PDE non-vacuity benchmark on the 1D stationary quadratic potential
$V_\pi(x) = V_0(x) = \frac{1}{4} x^2$ at $t = 1$, simultaneously instantiating
`wassersteinFlow_preserves_logConcave_uniform` and
`wassersteinFlow_preserves_logConcave_gaussian`. -/
example :
    StrongConvexOn Set.univ
      ((1 / 2 : ℝ) / 2 + riccatiWHypSol (Real.sqrt ((5 / 8 - 1 / 2) / 2))
        (wfrCZero (1 / 8) (1 / 2) (1 / 2)) 1)
      (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2) ∧
    StrongConvexOn Set.univ
      ((1 / 2 : ℝ) / 2 + riccatiWZeroSol (wfrCZero (1 / 8) (1 / 2) (1 / 2)) 1)
      (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2) := by
  let A : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let V_π : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x ^ 2
  have hA : ∀ u v : ℝ, inner ℝ (A u) v = inner ℝ u (A v) := fun u v ↦ by
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul]
    ring
  have h_eq : gaussianPotential A 0 = V_π := by
    ext x
    simp only [V_π, gaussianPotential_def, A, smul_apply, ContinuousLinearMap.id_apply, sub_zero,
      RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  have hV_π_c2 : ContDiff ℝ 2 V_π := contDiff_const.mul (contDiff_id.pow 2)
  have hV_π_sc : StrongConvexOn Set.univ (1 / 2 : ℝ) V_π := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have hzero : (fun x : ℝ ↦ V_π x - (1 / 2 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; dsimp only [V_π]; rw [Real.norm_eq_abs, sq_abs]; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  have hV_π_upper : ∀ x v : ℝ, hessianPotential V_π x v v ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    intro x v
    rw [← h_eq, hessianPotential_gaussianPotential hA 0 x, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    linarith [mul_self_nonneg v]
  have hV_π_smooth : StrongLogConcaveSmoothPotential V_π (1 / 2) (1 / 2) :=
    ⟨by norm_num, le_rfl, hV_π_c2, hV_π_sc, hV_π_upper⟩
  have hsc_diff : StrongConvexOn Set.univ (1 / 8 : ℝ)
      (fun x : ℝ ↦ V_π x - ((1 + (1 / 2 : ℝ)) / 2) * V_π x) := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have hzero : (fun x : ℝ ↦ V_π x - ((1 + (1 / 2 : ℝ)) / 2) * V_π x -
        (1 / 8 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; dsimp only [V_π]; rw [Real.norm_eq_abs, sq_abs]; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  have hschrod_eq :
      schrodingerPotential V_π = fun x : ℝ ↦ -(1 / 4 : ℝ) + (5 / 16 : ℝ) * x ^ 2 := by
    ext x
    have hR := schrodingerKinetic_gaussianPotential hA 0 x
    rw [h_eq] at hR
    rw [schrodingerPotential_apply, hR]
    have htr : LinearMap.trace ℝ ℝ A.toLinearMap = 1 / 2 := by
      have hA_lm : A.toLinearMap = (1 / 2 : ℝ) • LinearMap.id := rfl
      rw [hA_lm, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul,
        mul_one]
    rw [htr]
    simp only [V_π, A, smul_apply, ContinuousLinearMap.id_apply, sub_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hass : WassersteinLogConcaveAssumptions V_π V_π (1 / 2) (1 / 2) (1 / 2) (1 / 2)
      (1 / 2) (1 / 8) (5 / 8) := by
    refine ⟨hV_π_smooth, hV_π_smooth, by norm_num, by norm_num, by norm_num, hsc_diff,
      by norm_num, ?_, ?_⟩
    · rw [hschrod_eq]; exact contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
    · rw [hschrod_eq, strongConvexOn_univ_iff_convexOn_sub_norm_sq]
      have hconst : (fun x : ℝ ↦ -(1 / 4 : ℝ) + (5 / 16 : ℝ) * x ^ 2 -
          (5 / 8 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ -(1 / 4 : ℝ) := by
        ext x; rw [Real.norm_eq_abs, sq_abs]; ring
      rw [hconst]
      exact convexOn_const _ convex_univ
  have h_int : ∀ s ∈ Set.Icc 0 (1 : ℝ), Integrable (fun x : ℝ ↦ Real.exp (-V_π x)) volume :=
    fun _ _ ↦ hV_π_sc.integrable_exp_neg (by norm_num)
  have h_grad : ∃ K : ℝ, ∀ s ∈ Set.Icc 0 (1 : ℝ), ∀ x : ℝ,
      ‖∇ V_π x‖ ≤ K * (1 + ‖x‖) := by
    refine ⟨1 / 2, fun _ _ x ↦ ?_⟩
    rw [← h_eq, gradient_gaussianPotential hA 0 x]
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, sub_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_nonneg x]
  have h_pde : SolvesWassersteinPDE V_π (fun _ ↦ logConcaveDensity V_π) :=
    solvesWassersteinPDE_stationary_logConcaveDensity (by norm_num : (0 : ℝ) < 1 / 2)
      hV_π_c2 hV_π_sc
  have hV_π_gauss : StrongConvexOn Set.univ (1 / 2 : ℝ) (gaussianPotential A 0) := by
    simpa only [h_eq] using hV_π_sc
  have hsc_diff_gauss : StrongConvexOn Set.univ (1 / 8 : ℝ)
      (fun x : ℝ ↦ V_π x - ((1 + (1 / 2 : ℝ)) / 2) * gaussianPotential A 0 x) := by
    simpa only [h_eq] using hsc_diff
  have h_pde_gauss :
      SolvesWassersteinPDE (gaussianPotential A 0) (fun _ ↦ logConcaveDensity V_π) := by
    simpa only [h_eq] using h_pde
  refine ⟨?_, ?_⟩
  · exact wassersteinFlow_preserves_logConcave_uniform hass (by norm_num)
      (by norm_num : (0 : ℝ) < 1) (V := fun _ ↦ V_π) rfl (fun _ _ ↦ hV_π_c2) h_int h_grad h_pde
  · exact wassersteinFlow_preserves_logConcave_gaussian hA 0 (by norm_num) hV_π_gauss
      (by norm_num) (by norm_num) hsc_diff_gauss (by norm_num : (0 : ℝ) < 1) (V := fun _ ↦ V_π)
      rfl (fun _ _ ↦ hV_π_c2) h_int h_grad h_pde_gauss

end GaussianLogConcavePreservation

end FiniteDimGaussian

end RemarkOneGaussian

end Papers.arxiv_2609_18118

end

end
