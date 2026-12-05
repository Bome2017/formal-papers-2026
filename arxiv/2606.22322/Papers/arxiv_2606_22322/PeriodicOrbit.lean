/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian M. Escobar Ruiz, Miguel E. Gómez
   Quintanar, Lidia Jiménez-Lara, Jaume Llibre, "Singular barriers and quartic integrability
   breaking in the TTW system", arXiv:2606.22322 (v2), https://arxiv.org/abs/2606.22322v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Papers.arxiv_2606_22322.ReducedPoincare
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polar Return Chart, Single-Return Flow, and Diagonal Turning Cubic

This module provides the reduced polar energy-surface chart, inverse time-angle return
trajectories, and the diagonal turning-point cubic analysis of Escobar Ruiz, Gómez Quintanar,
Jiménez-Lara, and Llibre (`arXiv:2606.22322v2`):

1. **Inverse derivative and polar chart regularity**:
   `hasDerivAt_strictMono_inv`, `contDiffOn_polarCoord_prod`, and the exact energy-conservation
   identity `polarHamiltonian_grad_dot_polarRhs`.
2. **Diagonal turning-point cubic and benchmark**:
   On the invariant diagonal branch $X = Y, P_X = P_Y$ at a turning point $P_X = P_Y = 0$,
   $X^2 = Y^2 = z > 0$, the exact energy constraint $\mathcal{H} = h$ reduces to
   $\kappa z^3 + 2 z^2 - h z + 2\gamma = 0$. For $h > 4\sqrt{\gamma}$ and sufficiently small
   $\kappa \ge 0$, this cubic admits two positive turning roots in $(0, h/4)$ and $(h/4, h/2)$,
   instantiated at the benchmark $(\gamma, \kappa, h) = (1, 0.05, 6)$ with
   $z_0 \in (2.4413, 2.4414)$.
3. **Reduced polar return chart and single-return Hamiltonian trajectory**:
   `exists_polar_return_chart` packages the local energy-surface parameterization
   $\psi_\varepsilon(\theta, r, \alpha)$, the return time $\tau_\varepsilon(r, \alpha)$, the
   inverse time-angle map $\theta_{\varepsilon, r, \alpha}(t)$, and the genuine Hamiltonian
   trajectory connecting $\psi_\varepsilon(0, r, \alpha)$ to
   $\psi_\varepsilon(0, P_\varepsilon(r, \alpha))$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22322.hasDerivAt_strictMono_inv`: derivative of the local inverse of a
  strictly increasing differentiable function on an open interval.
* `Papers.arxiv_2606_22322.contDiffOn_polarCoord_prod`: $C^\infty$ smoothness of `polarCoord`
  as a function on $\mathbb{R}^4$ above the barrier threshold.
* `Papers.arxiv_2606_22322.polarHamiltonian_grad_dot_polarRhs`: algebraic orthogonality between
  the polar Hamiltonian gradient and `polarRhs`.
* `Papers.arxiv_2606_22322.diagTurningCubic`: cubic polynomial
  $\kappa z^3 + 2 z^2 - h z + 2\gamma$ governing symmetric turning points.
* `Papers.arxiv_2606_22322.ttwHamiltonian_diagTurningPoint_eq_iff`: equivalence between
  $\mathcal{H}_{\gamma, \kappa} = h$ at $(\sigma\sqrt{z}, \sigma\sqrt{z}, 0, 0)$ and
  `diagTurningCubic γ κ h z = 0`.
* `Papers.arxiv_2606_22322.diagTurningCubic_exists_pos_roots`: existence of inner and outer
  positive turning roots in $(0, h/4)$ and $(h/4, h/2)$ above the threshold $h > 4\sqrt{\gamma}$.
* `Papers.arxiv_2606_22322.diagTurningCubic_appendixB_benchmark`: enclosure
  $z_0 \in (2.4413, 2.4414)$ for the outer turning point at $(\gamma, \kappa, h) = (1, 1/20, 6)$.
* `Papers.arxiv_2606_22322.exchangeXY_eq_self_iff`: characterization of the exchange-symmetric
  diagonal subspace $X = Y, P_X = P_Y$.
* `Papers.arxiv_2606_22322.exists_polar_return_chart`: reduced polar section chart and
  single-return Hamiltonian flow package for the Poincaré return map $P_\varepsilon$.

## Source correspondence

* Polar chart, time-angle inversion, and Poincaré return map:
  `main_JBC_.tex`, Section 4 (lines 516–930).
* Diagonal turning-point cubic and benchmark $(\gamma, \kappa, h) = (1, 0.05, 6)$:
  `main_JBC_.tex`, Appendix B (`\label{app:phase-locked-check}`, lines 1591–1705).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_22322

open TauCeti ContinuousLinearMap Filter Topology MeasureTheory intervalIntegral
open scoped InnerProductSpace ContDiff NNReal

/-! ### 1. Polar chart regularity and inverse derivative helpers -/

/-- Inverse derivative for a strictly increasing differentiable function on `Set.Ioo a b`. -/
lemma hasDerivAt_strictMono_inv {g g' g_inv : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x)
    (hg'_pos : ∀ x ∈ Set.Ioo a b, 0 < g' x)
    (hinv_mem : ∀ y ∈ Set.Ioo (g a) (g b), g_inv y ∈ Set.Ioo a b)
    (hinv_eq : ∀ y ∈ Set.Ioo (g a) (g b), g (g_inv y) = y) :
    ∀ y ∈ Set.Ioo (g a) (g b), HasDerivAt g_inv (g' (g_inv y))⁻¹ y := by
  have hg_mono : StrictMonoOn g (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hg_cont fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(hg_deriv x hx).deriv]
      exact hg'_pos x hx
  intro y hy
  set x := g_inv y
  have hx : x ∈ Set.Ioo a b := hinv_mem y hy
  have hgx : g x = y := hinv_eq y hy
  have hcont : ContinuousAt g_inv y := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    set δ := min (min (ε / 2) ((x - a) / 2)) ((b - x) / 2)
    have hδ : 0 < δ := lt_min (lt_min (half_pos hε) (half_pos (sub_pos.mpr hx.1)))
      (half_pos (sub_pos.mpr hx.2))
    have hlo_mem : x - δ ∈ Set.Icc a b :=
      ⟨by linarith [min_le_left (ε / 2) ((x - a) / 2), min_le_right (ε / 2) ((x - a) / 2),
          min_le_left (min (ε / 2) ((x - a) / 2)) ((b - x) / 2)],
        by linarith [hx.2]⟩
    have hhi_mem : x + δ ∈ Set.Icc a b :=
      ⟨by linarith [hx.1],
        by linarith [min_le_right (min (ε / 2) ((x - a) / 2)) ((b - x) / 2)]⟩
    have hx_mem : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx
    have hlt_lo : g (x - δ) < y := hgx ▸ hg_mono hlo_mem hx_mem (by linarith)
    have hlt_hi : y < g (x + δ) := hgx ▸ hg_mono hx_mem hhi_mem (by linarith)
    set η := min (y - g (x - δ)) (g (x + δ) - y)
    have hη : 0 < η := lt_min (sub_pos.mpr hlt_lo) (sub_pos.mpr hlt_hi)
    refine ⟨η, hη, fun {y'} hy' ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hy'
    have hy'_lo : g (x - δ) < y' := by
      linarith [hy'.1, min_le_left (y - g (x - δ)) (g (x + δ) - y)]
    have hy'_hi : y' < g (x + δ) := by
      linarith [hy'.2, min_le_right (y - g (x - δ)) (g (x + δ) - y)]
    have hy'_mem : y' ∈ Set.Ioo (g a) (g b) := by
      refine ⟨lt_of_le_of_lt ?_ hy'_lo, lt_of_lt_of_le hy'_hi ?_⟩
      · by_cases hax : a = x - δ
        · rw [hax]
        · exact (hg_mono (Set.left_mem_Icc.mpr hab.le) hlo_mem
            (lt_of_le_of_ne hlo_mem.1 hax)).le
      · by_cases hxb : x + δ = b
        · rw [hxb]
        · exact (hg_mono hhi_mem (Set.right_mem_Icc.mpr hab.le)
            (lt_of_le_of_ne hhi_mem.2 hxb)).le
    have hx'_mem : g_inv y' ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (hinv_mem y' hy'_mem)
    have hg_lo' : g (x - δ) < g (g_inv y') := by rwa [hinv_eq y' hy'_mem]
    have hg_hi' : g (g_inv y') < g (x + δ) := by rwa [hinv_eq y' hy'_mem]
    have hx'_gt : x - δ < g_inv y' := (hg_mono.lt_iff_lt hlo_mem hx'_mem).mp hg_lo'
    have hx'_lt : g_inv y' < x + δ := (hg_mono.lt_iff_lt hx'_mem hhi_mem).mp hg_hi'
    rw [Real.dist_eq, abs_lt]
    have hδ_le : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by linarith, by linarith⟩
  exact (hg_deriv x hx).of_local_left_inverse hcont (hg'_pos x hx).ne'
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) hinv_eq)

/-- Smoothness of `polarCoord γ σ₁ σ₂` on
`{q | barrierScale γ < q.1 ∧ barrierScale γ < q.2.2.1}`. -/
lemma contDiffOn_polarCoord_prod {γ σ₁ σ₂ : ℝ} (hγ : 0 < γ)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ polarCoord γ σ₁ σ₂ q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q : ℝ × ℝ × ℝ × ℝ | barrierScale γ < q.1 ∧ barrierScale γ < q.2.2.1} := by
  let p234 := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)
  let p34 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp p234
  let L : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ),
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp p234,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp p34,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p34]
  have hpc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Fin 4 → ℝ ↦ polarCoord γ σ₁ σ₂ (w 0) (w 1) (w 2) (w 3))
      {w : Fin 4 → ℝ | barrierScale γ < w 0 ∧ barrierScale γ < w 2} :=
    (contDiffOn_polarCoord hγ hσ₁ hσ₂).of_le le_top
  have hmaps : Set.MapsTo L
      {q : ℝ × ℝ × ℝ × ℝ | barrierScale γ < q.1 ∧ barrierScale γ < q.2.2.1}
      {w : Fin 4 → ℝ | barrierScale γ < w 0 ∧ barrierScale γ < w 2} := by
    rintro q ⟨hq1, hq2⟩
    exact ⟨hq1, hq2⟩
  refine (hpc.comp L.contDiff.contDiffOn hmaps).congr fun q _ ↦ ?_
  simp [L, p234, p34, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Exact energy-conservation identity for the polar vector field `polarRhs`:
`∂H/∂r * rDot + ∂H/∂θ * θDot + ∂H/∂s * sDot + ∂H/∂α * αDot = 0`. -/
lemma polarHamiltonian_grad_dot_polarRhs (γ ε a r θ s α : ℝ) :
    (1 + ε * a * (1 / 2 + r / (4 * polarRadius γ r) * Real.cos θ) *
        (s / 2 + polarRadius γ s * Real.cos (θ + α))) *
      (polarRhs γ ε a r θ s α).1 +
    (ε * a * (-polarRadius γ r * Real.sin θ * (s / 2 + polarRadius γ s * Real.cos (θ + α)) +
        (r / 2 + polarRadius γ r * Real.cos θ) *
          (-polarRadius γ s * Real.sin (θ + α)))) *
      (polarRhs γ ε a r θ s α).2.1 +
    (1 + ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
        (1 / 2 + s / (4 * polarRadius γ s) * Real.cos (θ + α))) *
      (polarRhs γ ε a r θ s α).2.2.1 +
    (ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
        (-polarRadius γ s * Real.sin (θ + α))) *
      (polarRhs γ ε a r θ s α).2.2.2 = 0 := by
  simp only [polarRhs_def]
  ring

/-! ### 2. Diagonal turning-point cubic and benchmark -/

/-- Diagonal turning-point cubic polynomial
$P_{\mathrm{turn}}(z) = \kappa z^3 + 2 z^2 - h z + 2\gamma$
governing initial conditions $X(0)^2 = Y(0)^2 = z$, $P_X(0) = P_Y(0) = 0$ on the energy
surface $\mathcal{H}_{\gamma, \kappa} = h$. -/
def diagTurningCubic (γ κ h z : ℝ) : ℝ :=
  κ * z ^ 3 + 2 * z ^ 2 - h * z + 2 * γ

@[simp]
lemma diagTurningCubic_apply (γ κ h z : ℝ) :
    diagTurningCubic γ κ h z = κ * z ^ 3 + 2 * z ^ 2 - h * z + 2 * γ := rfl

/-- For $z > 0$, a diagonal turning point $(\sigma\sqrt{z}, \sigma\sqrt{z}, 0, 0)$ lies on the
energy surface $\mathcal{H}_{\gamma, \kappa} = h$ if and only if
$\kappa z^3 + 2 z^2 - h z + 2\gamma = 0$. -/
theorem ttwHamiltonian_diagTurningPoint_eq_iff {γ κ h σ z : ℝ}
    (hσ : σ ^ 2 = 1) (hz : 0 < z) :
    ttwHamiltonian γ κ (mkPhase (σ * Real.sqrt z) (σ * Real.sqrt z) 0 0) = h ↔
      diagTurningCubic γ κ h z = 0 := by
  have hsq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
  have hz_ne : z ≠ 0 := hz.ne'
  simp only [ttwHamiltonian_def, diagTurningCubic, posX_mkPhase, posY_mkPhase,
    momX_mkPhase, momY_mkPhase, mul_pow, hσ, one_mul, hsq]
  constructor
  · intro hH
    field_simp [hz_ne] at hH
    linarith
  · intro hc
    field_simp [hz_ne]
    linarith

/-- For $\gamma > 0$, $h > 4\sqrt{\gamma}$, $\kappa \ge 0$, and
$\kappa (h / 4)^3 < (h^2 - 16\gamma) / 8$, the diagonal turning-point cubic admits an inner
positive root $z_{\mathrm{in}} \in (0, h/4)$ and an outer positive root
$z_{\mathrm{out}} \in (h/4, h/2)$. -/
theorem diagTurningCubic_exists_pos_roots {γ κ h : ℝ} (hγ : 0 < γ)
    (hh : 4 * Real.sqrt γ < h) (hκ : 0 ≤ κ)
    (hκ_bound : κ * (h / 4) ^ 3 < (h ^ 2 - 16 * γ) / 8) :
    ∃ z_in ∈ Set.Ioo (0 : ℝ) (h / 4),
      ∃ z_out ∈ Set.Ioo (h / 4) (h / 2),
        diagTurningCubic γ κ h z_in = 0 ∧ diagTurningCubic γ κ h z_out = 0 := by
  have hh_pos : 0 < h := by linarith [Real.sqrt_pos.mpr hγ]
  have hcont : Continuous (diagTurningCubic γ κ h) := by
    unfold diagTurningCubic
    fun_prop
  have h0 : 0 < diagTurningCubic γ κ h 0 := by
    simp only [diagTurningCubic_apply]; linarith
  have hq : diagTurningCubic γ κ h (h / 4) < 0 := by
    simp only [diagTurningCubic_apply]; linarith
  have hhalf : 0 < diagTurningCubic γ κ h (h / 2) := by
    have hcube : 0 ≤ κ * (h / 2) ^ 3 := by positivity
    simp only [diagTurningCubic_apply]; linarith
  obtain ⟨z_in, hz_in_mem, hz_in_eq⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ h / 4)
    hcont.continuousOn ⟨hq.le, h0.le⟩
  obtain ⟨z_out, hz_out_mem, hz_out_eq⟩ := intermediate_value_Icc
    (by linarith : h / 4 ≤ h / 2) hcont.continuousOn ⟨hq.le, hhalf.le⟩
  refine ⟨z_in, ⟨lt_of_le_of_ne hz_in_mem.1 ?_, lt_of_le_of_ne hz_in_mem.2 ?_⟩,
    z_out, ⟨lt_of_le_of_ne hz_out_mem.1 ?_, lt_of_le_of_ne hz_out_mem.2 ?_⟩,
    hz_in_eq, hz_out_eq⟩
  · rintro rfl; linarith
  · rintro rfl; linarith
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- At the benchmark parameters $(\gamma, \kappa, h) = (1, 1/20, 6)$, the threshold condition
$4\sqrt{1} < 6$ holds and the diagonal turning-point cubic admits an outer turning root
$z_0 \in (2.4413, 2.4414)$ placing $(\sqrt{z_0}, \sqrt{z_0}, 0, 0)$ on the exact energy surface
$\mathcal{H}_{1, 1/20} = 6$. -/
theorem diagTurningCubic_appendixB_benchmark :
    4 * Real.sqrt 1 < (6 : ℝ) ∧
      ∃ z₀ ∈ Set.Ioo (24413 / 10000 : ℝ) (24414 / 10000 : ℝ),
        diagTurningCubic 1 (1 / 20) 6 z₀ = 0 ∧
          ttwHamiltonian 1 (1 / 20) (mkPhase (Real.sqrt z₀) (Real.sqrt z₀) 0 0) = 6 := by
  refine ⟨by norm_num, ?_⟩
  have hcont : Continuous (diagTurningCubic 1 (1 / 20) 6) := by
    unfold diagTurningCubic
    fun_prop
  have hlo : diagTurningCubic 1 (1 / 20) 6 (24413 / 10000) < 0 := by
    norm_num [diagTurningCubic]
  have hhi : 0 < diagTurningCubic 1 (1 / 20) 6 (24414 / 10000) := by
    norm_num [diagTurningCubic]
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := intermediate_value_Icc (by norm_num)
    hcont.continuousOn ⟨hlo.le, hhi.le⟩
  have hz₀_ioo : z₀ ∈ Set.Ioo (24413 / 10000 : ℝ) (24414 / 10000 : ℝ) :=
    ⟨lt_of_le_of_ne hz₀_mem.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hz₀_mem.2 (by rintro rfl; linarith)⟩
  have hz₀_pos : 0 < z₀ := by linarith [hz₀_ioo.1]
  have hH := (ttwHamiltonian_diagTurningPoint_eq_iff (σ := 1) (by norm_num) hz₀_pos).mpr hz₀_eq
  rw [one_mul] at hH
  exact ⟨z₀, hz₀_ioo, hz₀_eq, hH⟩

/-- Characterization of fixed points of the coordinate-exchange involution `exchangeXY` as the
symmetric diagonal subspace $X = Y, P_X = P_Y$. -/
theorem exchangeXY_eq_self_iff (z : PhaseSpace) :
    exchangeXY z = z ↔ posX z = posY z ∧ momX z = momY z := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg posX h; rwa [posX_exchangeXY, eq_comm] at this
    · have := congrArg momX h; rwa [momX_exchangeXY, eq_comm] at this
  · rintro ⟨hpos, hmom⟩
    apply phaseSpace_ext
    · rw [posX_exchangeXY, hpos]
    · rw [posY_exchangeXY, hpos]
    · rw [momX_exchangeXY, hmom]
    · rw [momY_exchangeXY, hmom]

/-! ### 3. Reduced polar return chart and single-return trajectory -/

private def polarParamBox (ε₀ δ₀ h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {ε | |ε| < ε₀} ×ˢ ({r | |r - h / 2| < δ₀} ×ˢ {α | |α| < δ₀})

private lemma isOpen_polarParamBox (ε₀ δ₀ h : ℝ) : IsOpen (polarParamBox ε₀ δ₀ h) :=
  (isOpen_lt continuous_abs continuous_const).prod
    (((isOpen_lt continuous_abs continuous_const).preimage
      (continuous_id.sub continuous_const)).prod (isOpen_lt continuous_abs continuous_const))

private lemma zero_mem_polarParamBox {ε₀ δ₀ : ℝ} (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀) (h : ℝ) :
    ((0 : ℝ), h / 2, (0 : ℝ)) ∈ polarParamBox ε₀ δ₀ h := by
  simp [polarParamBox, hε₀, hδ₀]

private lemma polarParamBox_mono {ε₁ δ₁ ε₂ δ₂ h : ℝ} (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    polarParamBox ε₁ δ₁ h ⊆ polarParamBox ε₂ δ₂ h := by
  rintro ⟨ε, r, α⟩ ⟨h1, h2, h3⟩
  exact ⟨lt_of_lt_of_le h1 hε, lt_of_lt_of_le h2 hδ, lt_of_lt_of_le h3 hδ⟩

private def polarSectionChart (γ σ₁ σ₂ : ℝ) (S rSol αSol : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ε θ r α : ℝ) : PhaseSpace :=
  polarCoord γ σ₁ σ₂ (rSol ε r α (θ / (2 * Real.pi))) θ
    (S ε θ (rSol ε r α (θ / (2 * Real.pi))) (αSol ε r α (θ / (2 * Real.pi))))
    (αSol ε r α (θ / (2 * Real.pi)))

private def polarThetaDot (γ a : ℝ) (S rSol αSol : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ε r α ϑ : ℝ) : ℝ :=
  (polarRhs γ ε a (rSol ε r α (ϑ / (2 * Real.pi))) ϑ
    (S ε ϑ (rSol ε r α (ϑ / (2 * Real.pi))) (αSol ε r α (ϑ / (2 * Real.pi))))
    (αSol ε r α (ϑ / (2 * Real.pi)))).2.1

private def polarTimeOfAngle (θDot : ℝ → ℝ → ℝ → ℝ → ℝ) (ε r α θ : ℝ) : ℝ :=
  ∫ ϑ in (0 : ℝ)..θ, (θDot ε r α ϑ)⁻¹

private def polarReturnTime (θDot : ℝ → ℝ → ℝ → ℝ → ℝ) (ε r α : ℝ) : ℝ :=
  polarTimeOfAngle θDot ε r α (2 * Real.pi)

private def phaseToFin4 : PhaseSpace →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi
    ![(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fst ℝ _ _),
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fst ℝ _ _),
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (snd ℝ _ _),
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (snd ℝ _ _)]

private lemma phaseToFin4_injective : Function.Injective phaseToFin4 := by
  intro z₁ z₂ h
  apply phaseSpace_ext
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

private lemma phaseToFin4_polarCoord (γ σ₁ σ₂ : ℝ) (u : Fin 4 → ℝ) :
    phaseToFin4 (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3)) = polarCoordVec γ σ₁ σ₂ u := by
  ext i
  fin_cases i <;> rfl

/-- Shrink the reduced flow domain via the generalized tube lemma so that for
`θ ∈ (-π, 3π)`, the reduced trajectory stays in the `δ₂` box and `∂H/∂s ≠ 0` on
`[-π/2, 5π/2]`. -/
private lemma exists_shrunk_polar_box {γ a h ε₂ δ₂ : ℝ} (hγ : 0 < γ)
    (hε₂ : 0 < ε₂) (hδ₂ : 0 < δ₂)
    {S rSol αSol : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hS_props : ∀ ε θ r α, |ε| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
      S ε (θ + 2 * Real.pi) r α = S ε θ r α ∧
        barrierScale γ < r ∧ barrierScale γ < S ε θ r α ∧
        polarHamiltonian γ ε a r θ (S ε θ r α) α = h ∧
        0 < (polarRhs γ ε a r θ (S ε θ r α) α).2.1)
    (hS_smooth : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2)
      ({ε | |ε| < ε₂} ×ˢ (Set.univ ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ {α | |α| < δ₂}))))
    (hSol_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ (rSol q.1 q.2.1 q.2.2.1 q.2.2.2,
        αSol q.1 q.2.1 q.2.2.1 q.2.2.2))
      ({ε | |ε| < ε₂} ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ ({α | |α| < δ₂} ×ˢ Set.univ))))
    (hSol_zero_all : ∀ u : ℝ, rSol 0 (h / 2) 0 u = h / 2 ∧ αSol 0 (h / 2) 0 u = 0) :
    ∃ ε₄ δ₄ : ℝ, 0 < ε₄ ∧ 0 < δ₄ ∧ ε₄ ≤ ε₂ ∧ δ₄ ≤ δ₂ ∧
      (∀ q ∈ polarParamBox ε₄ δ₄ h, ∀ θ ∈ Set.Ioo (-Real.pi) (3 * Real.pi),
        |rSol q.1 q.2.1 q.2.2 (θ / (2 * Real.pi)) - h / 2| < δ₂ ∧
          |αSol q.1 q.2.1 q.2.2 (θ / (2 * Real.pi))| < δ₂) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
          (rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi)),
            αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))))
        (polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
          S p.1.1 p.2 (rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi)))
            (αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))))
        (polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)) ∧
      (∀ q ∈ polarParamBox ε₄ δ₄ h, ∀ ϑ ∈ Set.Icc (-Real.pi / 2) (5 * Real.pi / 2),
        let ru := rSol q.1 q.2.1 q.2.2 (ϑ / (2 * Real.pi))
        let αu := αSol q.1 q.2.1 q.2.2 (ϑ / (2 * Real.pi))
        let su := S q.1 ϑ ru αu
        1 + q.1 * a * (ru / 2 + polarRadius γ ru * Real.cos ϑ) *
          (1 / 2 + su / (4 * polarRadius γ su) * Real.cos (ϑ + αu)) ≠ 0) := by
  have hSol_cont3 : ContinuousOn
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ (rSol p.1.1 p.1.2.1 p.1.2.2 p.2, αSol p.1.1 p.1.2.1 p.1.2.2 p.2))
      (polarParamBox ε₂ δ₂ h ×ˢ Set.univ) := by
    refine hSol_smooth.continuousOn.comp
      (continuousOn_fst.fst.prodMk (continuousOn_fst.snd.fst.prodMk
        (continuousOn_fst.snd.snd.prodMk continuousOn_snd))) ?_
    rintro ⟨⟨ε, r, α⟩, _⟩ ⟨⟨hε, hr, hα⟩, _⟩
    exact ⟨hε, hr, hα, trivial⟩
  have hboxW_open : IsOpen {p : ℝ × ℝ | |p.1 - h / 2| < δ₂ ∧ |p.2| < δ₂} :=
    ((isOpen_lt continuous_abs continuous_const).preimage
      (continuous_fst.sub continuous_const)).inter
      ((isOpen_lt continuous_abs continuous_const).preimage continuous_snd)
  obtain ⟨U_par, V_u, hU_par, _, h0_par, hIcc_u, hmaps_u⟩ :=
    generalized_tube_lemma
      (s := ({((0 : ℝ), h / 2, (0 : ℝ))} : Set (ℝ × ℝ × ℝ)))
      (t := Set.Icc (-1 : ℝ) 2)
      isCompact_singleton isCompact_Icc
      (hSol_cont3.isOpen_inter_preimage ((isOpen_polarParamBox ε₂ δ₂ h).prod isOpen_univ)
        hboxW_open)
      (by
        rintro ⟨q, u⟩ ⟨hq, _⟩
        rw [Set.mem_singleton_iff] at hq
        subst hq
        refine ⟨⟨zero_mem_polarParamBox hε₂ hδ₂ h, trivial⟩, ?_⟩
        change |rSol 0 (h / 2) 0 u - h / 2| < δ₂ ∧ |αSol 0 (h / 2) 0 u| < δ₂
        rw [(hSol_zero_all u).1, (hSol_zero_all u).2, sub_self, abs_zero]
        exact ⟨hδ₂, hδ₂⟩)
  obtain ⟨ρ_u, hρ_u, hball_u⟩ :=
    Metric.isOpen_iff.mp hU_par ((0 : ℝ), h / 2, (0 : ℝ)) (h0_par rfl)
  set ε₃ := min ε₂ (ρ_u / 2)
  set δ₃ := min δ₂ (ρ_u / 2)
  have hε₃ : 0 < ε₃ := by positivity
  have hδ₃ : 0 < δ₃ := by positivity
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hSol_in_box3 : ∀ q ∈ polarParamBox ε₃ δ₃ h, ∀ θ ∈ Set.Ioo (-Real.pi) (3 * Real.pi),
      |rSol q.1 q.2.1 q.2.2 (θ / (2 * Real.pi)) - h / 2| < δ₂ ∧
        |αSol q.1 q.2.1 q.2.2 (θ / (2 * Real.pi))| < δ₂ := by
    rintro ⟨ε, r, α⟩ ⟨hε, hr, hα⟩ θ hθ
    have hmem_par : (ε, r, α) ∈ U_par := by
      apply hball_u
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        sub_zero, sub_zero]
      exact max_lt ((hε.trans_le (min_le_right _ _)).trans_le (by linarith))
        (max_lt ((hr.trans_le (min_le_right _ _)).trans_le (by linarith))
          ((hα.trans_le (min_le_right _ _)).trans_le (by linarith)))
    have hu : θ / (2 * Real.pi) ∈ Set.Icc (-1 : ℝ) 2 :=
      ⟨by rw [le_div_iff₀ hpi_pos]; linarith [hθ.1, Real.pi_pos],
        by rw [div_le_iff₀ hpi_pos]; linarith [hθ.2, Real.pi_pos]⟩
    have hpair : ((ε, r, α), θ / (2 * Real.pi)) ∈ U_par ×ˢ V_u := ⟨hmem_par, hIcc_u hu⟩
    exact (hmaps_u hpair).2
  have hSol_sm3 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
        (rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi)),
          αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))))
      (polarParamBox ε₃ δ₃ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2 / (2 * Real.pi))) :=
      contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk
        (contDiff_fst.snd.snd.prodMk (contDiff_snd.div_const _)))
    refine hSol_smooth.comp hmap.contDiffOn ?_
    rintro ⟨⟨ε, r, α⟩, θ⟩ ⟨⟨hε, hr, hα⟩, _⟩
    exact ⟨show |ε| < ε₂ from lt_of_lt_of_le hε (min_le_left _ _),
      show |r - h / 2| < δ₂ from lt_of_lt_of_le hr (min_le_left _ _),
      show |α| < δ₂ from lt_of_lt_of_le hα (min_le_left _ _), trivial⟩
  have hS_sm3 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
        S p.1.1 p.2 (rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi)))
          (αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))))
      (polarParamBox ε₃ δ₃ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)) := by
    have hS_top : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2)
        ({ε | |ε| < ε₂} ×ˢ (Set.univ ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ {α | |α| < δ₂}))) :=
      hS_smooth.of_le le_top
    refine hS_top.comp (contDiffOn_fst.fst.prodMk (contDiffOn_snd.prodMk hSol_sm3)) ?_
    rintro ⟨q, θ⟩ ⟨hq, hθ⟩
    obtain ⟨hb1, hb2⟩ := hSol_in_box3 q hq θ hθ
    exact ⟨show |q.1| < ε₂ from lt_of_lt_of_le hq.1 (min_le_left _ _), trivial, hb1, hb2⟩
  let dHsPert : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun p ↦
    let ru := rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))
    let αu := αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))
    let su := S p.1.1 p.2 ru αu
    p.1.1 * a * (ru / 2 + polarRadius γ ru * Real.cos p.2) *
      (1 / 2 + su / (4 * polarRadius γ su) * Real.cos (p.2 + αu))
  have hdom3_open : IsOpen (polarParamBox ε₃ δ₃ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)) :=
    (isOpen_polarParamBox ε₃ δ₃ h).prod isOpen_Ioo
  have hdHs_cont : ContinuousOn dHsPert
      (polarParamBox ε₃ δ₃ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)) := by
    rw [hdom3_open.continuousOn_iff]
    rintro p₀ ⟨hq₀, hθ₀⟩
    have hb := hSol_in_box3 p₀.1 hq₀ p₀.2 hθ₀
    have hSp := hS_props p₀.1.1 p₀.2 _ _ (hq₀.1.trans_le (min_le_left _ _)) hb.1 hb.2
    have hSol_at := hSol_sm3.continuousOn.continuousAt (hdom3_open.mem_nhds ⟨hq₀, hθ₀⟩)
    have hS_at := hS_sm3.continuousOn.continuousAt (hdom3_open.mem_nhds ⟨hq₀, hθ₀⟩)
    have hru_at : ContinuousAt
        (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))) p₀ :=
      continuous_fst.continuousAt.comp hSol_at
    have hαu_at : ContinuousAt
        (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))) p₀ :=
      continuous_snd.continuousAt.comp hSol_at
    have hRr_at : ContinuousAt
        (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
          polarRadius γ (rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi)))) p₀ :=
      ContinuousAt.comp (g := polarRadius γ) (contDiffAt_polarRadius hγ hSp.2.1).continuousAt
        hru_at
    have hRs_at : ContinuousAt
        (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ polarRadius γ
          (S p.1.1 p.2 (rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi)))
            (αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))))) p₀ :=
      ContinuousAt.comp (g := polarRadius γ) (contDiffAt_polarRadius hγ hSp.2.2.1).continuousAt
        hS_at
    have hRs_ne : 4 * polarRadius γ
        (S p₀.1.1 p₀.2 (rSol p₀.1.1 p₀.1.2.1 p₀.1.2.2 (p₀.2 / (2 * Real.pi)))
          (αSol p₀.1.1 p₀.1.2.1 p₀.1.2.2 (p₀.2 / (2 * Real.pi)))) ≠ 0 :=
      mul_ne_zero (by norm_num) (polarRadius_pos hγ hSp.2.2.1).ne'
    dsimp only [dHsPert]
    exact ((continuousAt_fst.fst.mul continuousAt_const).mul
      ((hru_at.div_const 2).add
        (hRr_at.mul (Real.continuous_cos.continuousAt.comp continuousAt_snd)))).mul
      (continuousAt_const.add
        ((hS_at.div (continuousAt_const.mul hRs_at) hRs_ne).mul
          (Real.continuous_cos.continuousAt.comp (continuousAt_snd.add hαu_at))))
  obtain ⟨U_dHs, V_ϑ, hU_dHs, _, h0_dHs, hIcc_ϑ, hmaps_dHs⟩ :=
    generalized_tube_lemma
      (s := ({((0 : ℝ), h / 2, (0 : ℝ))} : Set (ℝ × ℝ × ℝ)))
      (t := Set.Icc (-Real.pi / 2) (5 * Real.pi / 2))
      isCompact_singleton isCompact_Icc
      (hdHs_cont.isOpen_inter_preimage hdom3_open
        (isOpen_lt continuous_abs (continuous_const (y := (1 / 2 : ℝ)))))
      (by
        rintro ⟨q, ϑ⟩ ⟨hq, hϑ⟩
        rw [Set.mem_singleton_iff] at hq
        subst hq
        refine ⟨⟨zero_mem_polarParamBox hε₃ hδ₃ h,
          by linarith [hϑ.1, Real.pi_pos], by linarith [hϑ.2, Real.pi_pos]⟩, ?_⟩
        change |dHsPert ((0, h / 2, 0), ϑ)| < 1 / 2
        simp [dHsPert])
  obtain ⟨ρ_dHs, hρ_dHs, hball_dHs⟩ :=
    Metric.isOpen_iff.mp hU_dHs ((0 : ℝ), h / 2, (0 : ℝ)) (h0_dHs rfl)
  set ε₄ := min ε₃ (ρ_dHs / 2)
  set δ₄ := min δ₃ (ρ_dHs / 2)
  have hε₄ : 0 < ε₄ := by positivity
  have hδ₄ : 0 < δ₄ := by positivity
  have hsub43 : polarParamBox ε₄ δ₄ h ⊆ polarParamBox ε₃ δ₃ h :=
    polarParamBox_mono (min_le_left _ _) (min_le_left _ _)
  refine ⟨ε₄, δ₄, hε₄, hδ₄,
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_left _ _),
    fun q hq θ hθ ↦ hSol_in_box3 q (hsub43 hq) θ hθ,
    hSol_sm3.mono (Set.prod_mono hsub43 Set.Subset.rfl),
    hS_sm3.mono (Set.prod_mono hsub43 Set.Subset.rfl), ?_⟩
  rintro ⟨ε, r, α⟩ hq ϑ hϑ
  have hmem_dHs : (ε, r, α) ∈ U_dHs := by
    apply hball_dHs
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      sub_zero, sub_zero]
    exact max_lt ((hq.1.trans_le (min_le_right _ _)).trans_le (by linarith))
      (max_lt ((hq.2.1.trans_le (min_le_right _ _)).trans_le (by linarith))
        ((hq.2.2.trans_le (min_le_right _ _)).trans_le (by linarith)))
  have hpair : ((ε, r, α), ϑ) ∈ U_dHs ×ˢ V_ϑ := ⟨hmem_dHs, hIcc_ϑ hϑ⟩
  have hlt : |dHsPert ((ε, r, α), ϑ)| < 1 / 2 := (hmaps_dHs hpair).2
  dsimp only [dHsPert] at hlt
  linarith [(abs_lt.mp hlt).1]

/-- Joint continuity and positivity of `polarThetaDot` on
`polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)`. -/
private lemma continuousOn_polarThetaDot {γ a h ε₂ δ₂ ε₄ δ₄ : ℝ} (hγ : 0 < γ)
    (hε₄_le : ε₄ ≤ ε₂)
    {S rSol αSol : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hS_props : ∀ ε θ r α, |ε| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
      S ε (θ + 2 * Real.pi) r α = S ε θ r α ∧
        barrierScale γ < r ∧ barrierScale γ < S ε θ r α ∧
        polarHamiltonian γ ε a r θ (S ε θ r α) α = h ∧
        0 < (polarRhs γ ε a r θ (S ε θ r α) α).2.1)
    (hSol_in_box : ∀ q ∈ polarParamBox ε₄ δ₄ h, ∀ θ ∈ Set.Ioo (-Real.pi) (3 * Real.pi),
      |rSol q.1 q.2.1 q.2.2 (θ / (2 * Real.pi)) - h / 2| < δ₂ ∧
        |αSol q.1 q.2.1 q.2.2 (θ / (2 * Real.pi))| < δ₂)
    (hSol_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
        (rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi)),
          αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))))
      (polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)))
    (hS_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
        S p.1.1 p.2 (rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi)))
          (αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))))
      (polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi))) :
    ContinuousOn
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ polarThetaDot γ a S rSol αSol p.1.1 p.1.2.1 p.1.2.2 p.2)
      (polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)) ∧
    ∀ q ∈ polarParamBox ε₄ δ₄ h, ∀ ϑ ∈ Set.Ioo (-Real.pi) (3 * Real.pi),
      0 < polarThetaDot γ a S rSol αSol q.1 q.2.1 q.2.2 ϑ := by
  have hdom_open : IsOpen (polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)) :=
    (isOpen_polarParamBox ε₄ δ₄ h).prod isOpen_Ioo
  refine ⟨hdom_open.continuousOn_iff.mpr fun p₀ ⟨hq₀, hθ₀⟩ ↦ ?_,
    fun q hq ϑ hϑ ↦ (hS_props q.1 ϑ _ _ (hq.1.trans_le hε₄_le)
      (hSol_in_box q hq ϑ hϑ).1 (hSol_in_box q hq ϑ hϑ).2).2.2.2.2⟩
  have hb := hSol_in_box p₀.1 hq₀ p₀.2 hθ₀
  have hSp := hS_props p₀.1.1 p₀.2 _ _ (hq₀.1.trans_le hε₄_le) hb.1 hb.2
  have hSol_at := hSol_sm.continuousOn.continuousAt (hdom_open.mem_nhds ⟨hq₀, hθ₀⟩)
  have hS_at := hS_sm.continuousOn.continuousAt (hdom_open.mem_nhds ⟨hq₀, hθ₀⟩)
  have hru_at : ContinuousAt
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))) p₀ :=
    continuous_fst.continuousAt.comp hSol_at
  have hαu_at : ContinuousAt
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))) p₀ :=
    continuous_snd.continuousAt.comp hSol_at
  have hRr_at : ContinuousAt
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
        polarRadius γ (rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi)))) p₀ :=
    ContinuousAt.comp (g := polarRadius γ) (contDiffAt_polarRadius hγ hSp.2.1).continuousAt
      hru_at
  have hRs_at : ContinuousAt
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ polarRadius γ
        (S p.1.1 p.2 (rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi)))
          (αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))))) p₀ :=
    ContinuousAt.comp (g := polarRadius γ) (contDiffAt_polarRadius hγ hSp.2.2.1).continuousAt
      hS_at
  have hRr_ne : 2 * polarRadius γ
      (rSol p₀.1.1 p₀.1.2.1 p₀.1.2.2 (p₀.2 / (2 * Real.pi))) ≠ 0 :=
    mul_ne_zero (by norm_num) (polarRadius_pos hγ hSp.2.1).ne'
  dsimp only [polarThetaDot, polarRhs_def]
  exact continuousAt_const.add
    ((((continuousAt_const.mul continuousAt_fst.fst).mul continuousAt_const).mul
      ((hS_at.div_const 2).add
        (hRs_at.mul (Real.continuous_cos.continuousAt.comp (continuousAt_snd.add hαu_at))))).mul
      (continuousAt_const.add
        ((hru_at.div (continuousAt_const.mul hRr_at) hRr_ne).mul
          (Real.continuous_cos.continuousAt.comp continuousAt_snd))))

/-- Derivative, continuity, and strict monotonicity of `polarTimeOfAngle` for any positive
continuous angular velocity `θDot`. -/
private lemma polarTimeOfAngle_deriv_and_mono {ε₄ δ₄ h : ℝ} {θDot : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hθDot_cont : ContinuousOn
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ θDot p.1.1 p.1.2.1 p.1.2.2 p.2)
      (polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)))
    (hθDot_pos : ∀ q ∈ polarParamBox ε₄ δ₄ h, ∀ ϑ ∈ Set.Ioo (-Real.pi) (3 * Real.pi),
      0 < θDot q.1 q.2.1 q.2.2 ϑ)
    {ε r α : ℝ} (hq : (ε, r, α) ∈ polarParamBox ε₄ δ₄ h) :
    (∀ θ ∈ Set.Ioo (-Real.pi) (3 * Real.pi),
      HasDerivAt (polarTimeOfAngle θDot ε r α) (θDot ε r α θ)⁻¹ θ) ∧
    ContinuousOn (polarTimeOfAngle θDot ε r α) (Set.Icc (-Real.pi / 2) (5 * Real.pi / 2)) ∧
    StrictMonoOn (polarTimeOfAngle θDot ε r α) (Set.Icc (-Real.pi / 2) (5 * Real.pi / 2)) := by
  have hslice_cont : ContinuousOn (fun ϑ ↦ (θDot ε r α ϑ)⁻¹)
      (Set.Ioo (-Real.pi) (3 * Real.pi)) := by
    have hc : ContinuousOn (θDot ε r α) (Set.Ioo (-Real.pi) (3 * Real.pi)) :=
      hθDot_cont.comp (continuousOn_const.prodMk continuousOn_id) fun ϑ hϑ ↦ ⟨hq, hϑ⟩
    exact hc.inv₀ fun ϑ hϑ ↦ (hθDot_pos (ε, r, α) hq ϑ hϑ).ne'
  have hderiv : ∀ θ ∈ Set.Ioo (-Real.pi) (3 * Real.pi),
      HasDerivAt (polarTimeOfAngle θDot ε r α) (θDot ε r α θ)⁻¹ θ := by
    intro θ hθ
    have h0_ioo : (0 : ℝ) ∈ Set.Ioo (-Real.pi) (3 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have huIcc : Set.uIcc (0 : ℝ) θ ⊆ Set.Ioo (-Real.pi) (3 * Real.pi) := by
      intro x hx
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · exact ⟨lt_of_lt_of_le h0_ioo.1 hx1, lt_of_le_of_lt hx2 hθ.2⟩
      · exact ⟨lt_of_lt_of_le hθ.1 hx1, lt_of_le_of_lt hx2 h0_ioo.2⟩
    have hint : IntervalIntegrable (fun ϑ ↦ (θDot ε r α ϑ)⁻¹) volume 0 θ :=
      (hslice_cont.mono huIcc).intervalIntegrable
    have hnhds : Set.Ioo (-Real.pi) (3 * Real.pi) ∈ nhds θ := isOpen_Ioo.mem_nhds hθ
    have hcont_at : ContinuousAt (fun ϑ ↦ (θDot ε r α ϑ)⁻¹) θ :=
      hslice_cont.continuousAt hnhds
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hslice_cont.stronglyMeasurableAtFilter isOpen_Ioo θ hθ) hcont_at
  have hsub : Set.Icc (-Real.pi / 2) (5 * Real.pi / 2) ⊆ Set.Ioo (-Real.pi) (3 * Real.pi) :=
    fun ϑ hϑ ↦ ⟨by linarith [hϑ.1, Real.pi_pos], by linarith [hϑ.2, Real.pi_pos]⟩
  have hcont : ContinuousOn (polarTimeOfAngle θDot ε r α)
      (Set.Icc (-Real.pi / 2) (5 * Real.pi / 2)) :=
    fun θ hθ ↦ (hderiv θ (hsub hθ)).continuousAt.continuousWithinAt
  refine ⟨hderiv, hcont, strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun θ hθ ↦ ?_⟩
  rw [interior_Icc] at hθ
  have hθ_ioo : θ ∈ Set.Ioo (-Real.pi) (3 * Real.pi) := hsub (Set.Ioo_subset_Icc_self hθ)
  rw [(hderiv θ hθ_ioo).deriv]
  exact inv_pos.mpr (hθDot_pos (ε, r, α) hq θ hθ_ioo)

/-- Joint continuity of the return-time integral `polarReturnTime` on `polarParamBox ε₄ δ₄ h`. -/
private lemma continuousAt_polarReturnTime {ε₄ δ₄ h : ℝ} {θDot : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hθDot_cont : ContinuousOn
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ θDot p.1.1 p.1.2.1 p.1.2.2 p.2)
      (polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)))
    (hθDot_pos : ∀ q ∈ polarParamBox ε₄ δ₄ h, ∀ ϑ ∈ Set.Ioo (-Real.pi) (3 * Real.pi),
      0 < θDot q.1 q.2.1 q.2.2 ϑ)
    {q₀ : ℝ × ℝ × ℝ} (hq₀ : q₀ ∈ polarParamBox ε₄ δ₄ h) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ polarReturnTime θDot q.1 q.2.1 q.2.2) q₀ := by
  obtain ⟨R, hR, hcb_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_polarParamBox ε₄ δ₄ h).mem_nhds hq₀)
  let invF : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun p ↦ (θDot p.1.1 p.1.2.1 p.1.2.2 p.2)⁻¹
  have hsub_dom : Metric.closedBall q₀ R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) ⊆
      polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi) := by
    rintro ⟨q, ϑ⟩ ⟨hq, hϑ⟩
    exact ⟨hcb_sub hq, by linarith [hϑ.1, Real.pi_pos], by linarith [hϑ.2, Real.pi_pos]⟩
  have hinv_cont : ContinuousOn invF
      (Metric.closedBall q₀ R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (hθDot_cont.mono hsub_dom).inv₀ fun p hp ↦
      (hθDot_pos p.1 (hsub_dom hp).1 p.2 (hsub_dom hp).2).ne'
  have hucont :=
    ((isCompact_closedBall q₀ R).prod isCompact_Icc).uniformContinuousOn_of_continuous hinv_cont
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  rw [Metric.continuousAt_iff]
  intro η hη
  obtain ⟨δu, hδu, hdist_u⟩ := Metric.uniformContinuousOn_iff.mp hucont
    (η / (2 * Real.pi + 1)) (div_pos hη (by positivity))
  refine ⟨min R δu, lt_min hR hδu, fun {q} hq_dist ↦ ?_⟩
  have hq_cb : q ∈ Metric.closedBall q₀ R :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hq_dist)
  have hq0_cb : q₀ ∈ Metric.closedBall q₀ R := Metric.mem_closedBall_self hR.le
  have hint_q : IntervalIntegrable (fun ϑ ↦ invF (q, ϑ)) volume 0 (2 * Real.pi) := by
    have hc : ContinuousOn (fun ϑ ↦ invF (q, ϑ)) (Set.uIcc 0 (2 * Real.pi)) := by
      rw [Set.uIcc_of_le hpi_pos.le]
      exact hinv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun ϑ hϑ ↦ ⟨hq_cb, hϑ⟩
    exact hc.intervalIntegrable
  have hint_0 : IntervalIntegrable (fun ϑ ↦ invF (q₀, ϑ)) volume 0 (2 * Real.pi) := by
    have hc : ContinuousOn (fun ϑ ↦ invF (q₀, ϑ)) (Set.uIcc 0 (2 * Real.pi)) := by
      rw [Set.uIcc_of_le hpi_pos.le]
      exact hinv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun ϑ hϑ ↦ ⟨hq0_cb, hϑ⟩
    exact hc.intervalIntegrable
  rw [Real.dist_eq]
  dsimp only [polarReturnTime, polarTimeOfAngle]
  rw [← intervalIntegral.integral_sub hint_q hint_0]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun ϑ ↦ invF (q, ϑ) - invF (q₀, ϑ)) (C := η / (2 * Real.pi + 1))
    fun ϑ hϑ ↦ by
      rw [Set.uIoc_of_le hpi_pos.le] at hϑ
      have hϑ' : ϑ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := Set.Ioc_subset_Icc_self hϑ
      have hd_pair : dist (q, ϑ) (q₀, ϑ) < δu := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hq_dist.trans_le (min_le_right _ _)
      simpa [Real.dist_eq, Real.norm_eq_abs] using
        (hdist_u (q, ϑ) ⟨hq_cb, hϑ'⟩ (q₀, ϑ) ⟨hq0_cb, hϑ'⟩ hd_pair).le
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hpi_pos] at hle
  have hlt_mul : (η / (2 * Real.pi + 1)) * (2 * Real.pi) < η := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Inverse angle-of-time function $\theta_{\varepsilon, r, \alpha}(t)$ and its monotonicity and
differentiation properties on `[0, polarReturnTime θDot ε r α]`. -/
private lemma exists_polarAngleOfTime {ε₄ δ₄ h : ℝ} {θDot : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hθDot_cont : ContinuousOn
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ θDot p.1.1 p.1.2.1 p.1.2.2 p.2)
      (polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)))
    (hθDot_pos : ∀ q ∈ polarParamBox ε₄ δ₄ h, ∀ ϑ ∈ Set.Ioo (-Real.pi) (3 * Real.pi),
      0 < θDot q.1 q.2.1 q.2.2 ϑ) :
    ∃ θOfTime : ℝ → ℝ → ℝ → ℝ → ℝ,
      ∀ {ε r α : ℝ}, (ε, r, α) ∈ polarParamBox ε₄ δ₄ h →
        0 < polarReturnTime θDot ε r α ∧
        θOfTime ε r α 0 = 0 ∧
        θOfTime ε r α (polarReturnTime θDot ε r α) = 2 * Real.pi ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) (polarReturnTime θDot ε r α),
          θOfTime ε r α t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (polarReturnTime θDot ε r α),
          θOfTime ε r α t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
          HasDerivAt (θOfTime ε r α) (θDot ε r α (θOfTime ε r α t)) t) := by
  classical
  have hex : ∀ {ε r α t : ℝ}, (ε, r, α) ∈ polarParamBox ε₄ δ₄ h →
      t ∈ Set.Ioo (polarTimeOfAngle θDot ε r α (-Real.pi / 2))
        (polarTimeOfAngle θDot ε r α (5 * Real.pi / 2)) →
      ∃ θ ∈ Set.Ioo (-Real.pi / 2) (5 * Real.pi / 2),
        polarTimeOfAngle θDot ε r α θ = t := by
    intro ε r α t hq ht
    obtain ⟨_, hcont, _⟩ := polarTimeOfAngle_deriv_and_mono hθDot_cont hθDot_pos hq
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc (by linarith [Real.pi_pos])
      hcont ⟨ht.1.le, ht.2.le⟩
    refine ⟨θ, ⟨lt_of_le_of_ne hθ_mem.1 ?_, lt_of_le_of_ne hθ_mem.2 ?_⟩, hθ_eq⟩
    · rintro rfl; exact ht.1.ne hθ_eq
    · rintro rfl; exact ht.2.ne hθ_eq.symm
  let θOfTime : ℝ → ℝ → ℝ → ℝ → ℝ := fun ε r α t ↦
    if hP : (ε, r, α) ∈ polarParamBox ε₄ δ₄ h ∧
        t ∈ Set.Ioo (polarTimeOfAngle θDot ε r α (-Real.pi / 2))
          (polarTimeOfAngle θDot ε r α (5 * Real.pi / 2)) then
      Classical.choose (hex hP.1 hP.2)
    else 0
  refine ⟨θOfTime, fun {ε r α} hq ↦ ?_⟩
  obtain ⟨hderiv, hcont, hmono⟩ := polarTimeOfAngle_deriv_and_mono hθDot_cont hθDot_pos hq
  have hspec : ∀ {t : ℝ},
      t ∈ Set.Ioo (polarTimeOfAngle θDot ε r α (-Real.pi / 2))
        (polarTimeOfAngle θDot ε r α (5 * Real.pi / 2)) →
      θOfTime ε r α t ∈ Set.Ioo (-Real.pi / 2) (5 * Real.pi / 2) ∧
        polarTimeOfAngle θDot ε r α (θOfTime ε r α t) = t := by
    intro t ht
    dsimp only [θOfTime]
    split_ifs with hP
    · exact Classical.choose_spec (hex hq ht)
    · exact False.elim (hP ⟨hq, ht⟩)
  have ht0 : polarTimeOfAngle θDot ε r α 0 = 0 := intervalIntegral.integral_same
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-Real.pi / 2) (5 * Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2pi_mem : 2 * Real.pi ∈ Set.Icc (-Real.pi / 2) (5 * Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hτ_pos : 0 < polarReturnTime θDot ε r α := by
    dsimp only [polarReturnTime]
    rw [← ht0]
    exact hmono h0_mem h2pi_mem (by positivity)
  have hIcc_sub : Set.Icc (0 : ℝ) (polarReturnTime θDot ε r α) ⊆
      Set.Ioo (polarTimeOfAngle θDot ε r α (-Real.pi / 2))
        (polarTimeOfAngle θDot ε r α (5 * Real.pi / 2)) := by
    intro t ht
    refine ⟨lt_of_lt_of_le ?_ ht.1, lt_of_le_of_lt ht.2 ?_⟩
    · rw [← ht0]
      exact hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ h0_mem (by linarith [Real.pi_pos])
    · exact hmono h2pi_mem ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])
  have hθ0 : θOfTime ε r α 0 = 0 := by
    obtain ⟨hθ_ioo, hθ_eq⟩ := hspec (hIcc_sub ⟨le_rfl, hτ_pos.le⟩)
    exact hmono.injOn (Set.Ioo_subset_Icc_self hθ_ioo) h0_mem (hθ_eq.trans ht0.symm)
  have hθτ : θOfTime ε r α (polarReturnTime θDot ε r α) = 2 * Real.pi := by
    obtain ⟨hθ_ioo, hθ_eq⟩ := hspec (hIcc_sub ⟨hτ_pos.le, le_rfl⟩)
    exact hmono.injOn (Set.Ioo_subset_Icc_self hθ_ioo) h2pi_mem hθ_eq
  refine ⟨hτ_pos, hθ0, hθτ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hθ_ioo, hθ_eq⟩ := hspec (hIcc_sub (Set.Ioo_subset_Icc_self ht))
    have hθ_icc := Set.Ioo_subset_Icc_self hθ_ioo
    refine ⟨?_, ?_⟩
    · rw [← hmono.lt_iff_lt h0_mem hθ_icc, ht0, hθ_eq]
      exact ht.1
    · rw [← hmono.lt_iff_lt hθ_icc h2pi_mem, hθ_eq]
      exact ht.2
  · have ht_ioo := hIcc_sub ht
    obtain ⟨hθ_ioo, hθ_eq⟩ := hspec ht_ioo
    have hθ_icc := Set.Ioo_subset_Icc_self hθ_ioo
    have hrange : θOfTime ε r α t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨(hmono.le_iff_le h0_mem hθ_icc).mp (by rw [ht0, hθ_eq]; exact ht.1),
        (hmono.le_iff_le hθ_icc h2pi_mem).mp (by rw [hθ_eq]; exact ht.2)⟩
    have hsub_ioo : Set.Ioo (-Real.pi / 2) (5 * Real.pi / 2) ⊆
        Set.Ioo (-Real.pi) (3 * Real.pi) :=
      fun ϑ hϑ ↦ ⟨by linarith [hϑ.1, Real.pi_pos], by linarith [hϑ.2, Real.pi_pos]⟩
    have hd_inv := hasDerivAt_strictMono_inv (by linarith [Real.pi_pos]) hcont
      (fun x hx ↦ hderiv x (hsub_ioo hx))
      (fun x hx ↦ inv_pos.mpr (hθDot_pos (ε, r, α) hq x (hsub_ioo hx)))
      (fun _ hy ↦ (hspec hy).1) (fun _ hy ↦ (hspec hy).2) t ht_ioo
    exact ⟨hrange, by simpa [inv_inv] using hd_inv⟩

/-- Smoothness, section formula, and linear independence of `(∂_θ ψε, ∂_r ψε, ∂_α ψε)` for
`polarSectionChart`. -/
private lemma polarSectionChart_smooth_and_indep {γ σ₁ σ₂ a h ε₂ δ₂ ε₄ δ₄ : ℝ}
    (hγ : 0 < γ) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (hε₄_le : ε₄ ≤ ε₂) (hδ₄_le : δ₄ ≤ δ₂)
    {S rSol αSol : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hS_props : ∀ ε θ r α, |ε| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
      S ε (θ + 2 * Real.pi) r α = S ε θ r α ∧
        barrierScale γ < r ∧ barrierScale γ < S ε θ r α ∧
        polarHamiltonian γ ε a r θ (S ε θ r α) α = h ∧
        0 < (polarRhs γ ε a r θ (S ε θ r α) α).2.1)
    (hS_smooth : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2)
      ({ε | |ε| < ε₂} ×ˢ (Set.univ ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ {α | |α| < δ₂}))))
    (hSol_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ (rSol q.1 q.2.1 q.2.2.1 q.2.2.2,
        αSol q.1 q.2.1 q.2.2.1 q.2.2.2))
      ({ε | |ε| < ε₂} ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ ({α | |α| < δ₂} ×ˢ Set.univ))))
    (hInit0 : ∀ ε r α, |ε| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
      rSol ε r α 0 = r ∧ αSol ε r α 0 = α)
    (hSol_in_box : ∀ q ∈ polarParamBox ε₄ δ₄ h, ∀ θ ∈ Set.Ioo (-Real.pi) (3 * Real.pi),
      |rSol q.1 q.2.1 q.2.2 (θ / (2 * Real.pi)) - h / 2| < δ₂ ∧
        |αSol q.1 q.2.1 q.2.2 (θ / (2 * Real.pi))| < δ₂)
    (hSol_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
        (rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi)),
          αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))))
      (polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)))
    (hS_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
        S p.1.1 p.2 (rSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi)))
          (αSol p.1.1 p.1.2.1 p.1.2.2 (p.2 / (2 * Real.pi))))
      (polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)))
    {ε : ℝ} (hε : |ε| < ε₄) :
    let ψε := polarSectionChart γ σ₁ σ₂ S rSol αSol
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ ψε ε q.1 q.2.1 q.2.2)
      (Set.Ioo (-Real.pi) (3 * Real.pi) ×ˢ ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄})) ∧
    (∀ θ ∈ Set.Ioo (-Real.pi) (3 * Real.pi), ∀ r α, |r - h / 2| < δ₄ → |α| < δ₄ →
      ψε ε θ r α ∈ quadrant σ₁ σ₂ ∧ ttwHamiltonian γ (ε * a) (ψε ε θ r α) = h) ∧
    (∀ r α, |r - h / 2| < δ₄ → |α| < δ₄ →
      barrierScale γ < r ∧ barrierScale γ < S ε 0 r α ∧
        ψε ε 0 r α = polarCoord γ σ₁ σ₂ r 0 (S ε 0 r α) α) ∧
    (∀ r₀ α₀, |r₀ - h / 2| < δ₄ → |α₀| < δ₄ →
      LinearIndependent ℝ
        ![fderiv ℝ (fun θ ↦ ψε ε θ r₀ α₀) 0 (1 : ℝ),
          fderiv ℝ (fun r ↦ ψε ε 0 r α₀) r₀ (1 : ℝ),
          fderiv ℝ (fun α ↦ ψε ε 0 r₀ α) α₀ (1 : ℝ)]) := by
  intro ψε
  let dom3 : Set (ℝ × ℝ × ℝ) :=
    Set.Ioo (-Real.pi) (3 * Real.pi) ×ˢ ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄})
  have hswap : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ × ℝ ↦ ((ε, q.2.1, q.2.2), q.1)) dom3 :=
    (contDiffOn_const.prodMk (contDiffOn_snd.fst.prodMk contDiffOn_snd.snd)).prodMk contDiffOn_fst
  have hmaps_swap : Set.MapsTo (fun q : ℝ × ℝ × ℝ ↦ ((ε, q.2.1, q.2.2), q.1)) dom3
      (polarParamBox ε₄ δ₄ h ×ˢ Set.Ioo (-Real.pi) (3 * Real.pi)) := by
    rintro ⟨θ, r, α⟩ ⟨hθ, hr, hα⟩
    exact ⟨⟨hε, hr, hα⟩, hθ⟩
  have hcoord4 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ × ℝ ↦
        (rSol ε q.2.1 q.2.2 (q.1 / (2 * Real.pi)), q.1,
          S ε q.1 (rSol ε q.2.1 q.2.2 (q.1 / (2 * Real.pi)))
            (αSol ε q.2.1 q.2.2 (q.1 / (2 * Real.pi))),
          αSol ε q.2.1 q.2.2 (q.1 / (2 * Real.pi)))) dom3 :=
    (hSol_sm.comp hswap hmaps_swap).fst.prodMk
      (contDiffOn_fst.prodMk
        ((hS_sm.comp hswap hmaps_swap).prodMk (hSol_sm.comp hswap hmaps_swap).snd))
  have hψ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ ψε ε q.1 q.2.1 q.2.2) dom3 := by
    refine (contDiffOn_polarCoord_prod hγ hσ₁ hσ₂).comp hcoord4 ?_
    rintro ⟨θ, r, α⟩ ⟨hθ, hr, hα⟩
    have hb := hSol_in_box (ε, r, α) ⟨hε, hr, hα⟩ θ hθ
    have hSp := hS_props ε θ _ _ (hε.trans_le hε₄_le) hb.1 hb.2
    exact ⟨hSp.2.1, hSp.2.2.1⟩
  have hψ_quad_H : ∀ θ ∈ Set.Ioo (-Real.pi) (3 * Real.pi), ∀ r α, |r - h / 2| < δ₄ → |α| < δ₄ →
      ψε ε θ r α ∈ quadrant σ₁ σ₂ ∧ ttwHamiltonian γ (ε * a) (ψε ε θ r α) = h := by
    intro θ hθ r α hr hα
    have hb := hSol_in_box (ε, r, α) ⟨hε, hr, hα⟩ θ hθ
    have hSp := hS_props ε θ _ _ (hε.trans_le hε₄_le) hb.1 hb.2
    refine ⟨polarCoord_mem_quadrant hγ hσ₁ hσ₂ hSp.2.1 hSp.2.2.1, ?_⟩
    dsimp only [ψε, polarSectionChart]
    rw [ttwHamiltonian_polarCoord hγ hσ₁ hσ₂ hSp.2.1 hSp.2.2.1]
    exact hSp.2.2.2.1
  have hψ_zero : ∀ r α, |r - h / 2| < δ₄ → |α| < δ₄ →
      barrierScale γ < r ∧ barrierScale γ < S ε 0 r α ∧
        ψε ε 0 r α = polarCoord γ σ₁ σ₂ r 0 (S ε 0 r α) α := by
    intro r α hr hα
    have hε2 := hε.trans_le hε₄_le
    have hr2 := hr.trans_le hδ₄_le
    have hα2 := hα.trans_le hδ₄_le
    have hSp := hS_props ε 0 r α hε2 hr2 hα2
    obtain ⟨hr0, hα0⟩ := hInit0 ε r α hε2 hr2 hα2
    refine ⟨hSp.2.1, hSp.2.2.1, ?_⟩
    dsimp only [ψε, polarSectionChart]
    rw [zero_div, hr0, hα0]
  refine ⟨hψ_smooth, hψ_quad_H, hψ_zero, fun r₀ α₀ hr₀ hα₀ ↦ ?_⟩
  have hε2 := hε.trans_le hε₄_le
  have hr2 := hr₀.trans_le hδ₄_le
  have hα2 := hα₀.trans_le hδ₄_le
  let w₀ : Fin 4 → ℝ := ![r₀, 0, S ε 0 r₀ α₀, α₀]
  have hw₀ : barrierScale γ < w₀ 0 ∧ barrierScale γ < w₀ 2 := by
    have hSp := hS_props ε 0 r₀ α₀ hε2 hr2 hα2
    exact ⟨hSp.2.1, hSp.2.2.1⟩
  let L4 := fderiv ℝ (polarCoordVec γ σ₁ σ₂) w₀
  have hL4_ker : LinearMap.ker (L4 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr
      (L4.toLinearMap.equivOfDetNeZero
        (by rw [← ContinuousLinearMap.det, fderiv_polarCoordVec_det hγ hσ₁ hσ₂ hw₀];
            norm_num)).injective
  let gθ : ℝ → Fin 4 → ℝ := fun θ ↦
    ![rSol ε r₀ α₀ (θ / (2 * Real.pi)), θ,
      S ε θ (rSol ε r₀ α₀ (θ / (2 * Real.pi))) (αSol ε r₀ α₀ (θ / (2 * Real.pi))),
      αSol ε r₀ α₀ (θ / (2 * Real.pi))]
  let gr : ℝ → Fin 4 → ℝ := fun r ↦ ![r, 0, S ε 0 r α₀, α₀]
  let gα : ℝ → Fin 4 → ℝ := fun α ↦ ![r₀, 0, S ε 0 r₀ α, α]
  have hgθ0 : gθ 0 = w₀ := by
    obtain ⟨hr_init, hα_init⟩ := hInit0 ε r₀ α₀ hε2 hr2 hα2
    ext i; fin_cases i <;> simp [gθ, w₀, hr_init, hα_init]
  have hgr0 : gr r₀ = w₀ := by ext i; fin_cases i <;> simp [gr, w₀]
  have hgα0 : gα α₀ = w₀ := by ext i; fin_cases i <;> simp [gα, w₀]
  have hpc_diff : DifferentiableAt ℝ (polarCoordVec γ σ₁ σ₂) w₀ := by
    have hpc_open : IsOpen {w : Fin 4 → ℝ | barrierScale γ < w 0 ∧ barrierScale γ < w 2} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt continuous_const (continuous_apply 2))
    have h1 := ((contDiffOn_polarCoord hγ hσ₁ hσ₂).differentiableOn (by simp) w₀ hw₀)
      |>.differentiableAt (hpc_open.mem_nhds hw₀)
    have heq : polarCoordVec γ σ₁ σ₂ =
        phaseToFin4 ∘ fun w : Fin 4 → ℝ ↦ polarCoord γ σ₁ σ₂ (w 0) (w 1) (w 2) (w 3) :=
      funext fun u ↦ (phaseToFin4_polarCoord γ σ₁ σ₂ u).symm
    rw [heq]
    exact phaseToFin4.differentiableAt.comp w₀ h1
  have hS_dom_open : IsOpen ({e : ℝ | |e| < ε₂} ×ˢ ((Set.univ : Set ℝ) ×ˢ
      ({q : ℝ | |q - h / 2| < δ₂} ×ˢ {b : ℝ | |b| < δ₂}))) :=
    (isOpen_lt continuous_abs continuous_const).prod
      (isOpen_univ.prod (((isOpen_lt continuous_abs continuous_const).preimage
        (continuous_id.sub continuous_const)).prod (isOpen_lt continuous_abs continuous_const)))
  have hS_diff_at : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2) (ε, 0, r₀, α₀) :=
    (hS_smooth.differentiableOn (by simp) _ ⟨hε2, trivial, hr2, hα2⟩)
      |>.differentiableAt (hS_dom_open.mem_nhds ⟨hε2, trivial, hr2, hα2⟩)
  have hgθ_diff : DifferentiableAt ℝ gθ 0 := by
    rw [differentiableAt_pi]
    intro i
    have hdom_open : IsOpen ({e : ℝ | |e| < ε₂} ×ˢ ({r : ℝ | |r - h / 2| < δ₂} ×ˢ
        ({α : ℝ | |α| < δ₂} ×ˢ (Set.univ : Set ℝ)))) :=
      (isOpen_lt continuous_abs continuous_const).prod
        (((isOpen_lt continuous_abs continuous_const).preimage
          (continuous_id.sub continuous_const)).prod
          ((isOpen_lt continuous_abs continuous_const).prod isOpen_univ))
    have hSol_at : DifferentiableAt ℝ
        (fun q : ℝ × ℝ × ℝ × ℝ ↦ (rSol q.1 q.2.1 q.2.2.1 q.2.2.2,
          αSol q.1 q.2.1 q.2.2.1 q.2.2.2)) (ε, r₀, α₀, 0 / (2 * Real.pi)) := by
      rw [zero_div]
      exact (hSol_smooth.differentiableOn (by simp) _ ⟨hε2, hr2, hα2, trivial⟩)
        |>.differentiableAt (hdom_open.mem_nhds ⟨hε2, hr2, hα2, trivial⟩)
    have hmap_θ : DifferentiableAt ℝ (fun θ : ℝ ↦ (ε, r₀, α₀, θ / (2 * Real.pi))) 0 :=
      (differentiableAt_const ε).prodMk ((differentiableAt_const r₀).prodMk
        ((differentiableAt_const α₀).prodMk (differentiableAt_id.div_const _)))
    have hSol0 : DifferentiableAt ℝ
        (fun θ ↦ (rSol ε r₀ α₀ (θ / (2 * Real.pi)), αSol ε r₀ α₀ (θ / (2 * Real.pi)))) 0 :=
      DifferentiableAt.comp (f := fun θ : ℝ ↦ (ε, r₀, α₀, θ / (2 * Real.pi))) (0 : ℝ)
        hSol_at hmap_θ
    fin_cases i <;> dsimp [gθ]
    · exact hSol0.fst
    · exact differentiableAt_id
    · obtain ⟨hr_init, hα_init⟩ := hInit0 ε r₀ α₀ hε2 hr2 hα2
      have hS_at' : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2)
          (ε, 0, rSol ε r₀ α₀ (0 / (2 * Real.pi)), αSol ε r₀ α₀ (0 / (2 * Real.pi))) := by
        rwa [zero_div, hr_init, hα_init]
      have hmap_S : DifferentiableAt ℝ
          (fun θ : ℝ ↦ (ε, θ, rSol ε r₀ α₀ (θ / (2 * Real.pi)),
            αSol ε r₀ α₀ (θ / (2 * Real.pi)))) 0 :=
        (differentiableAt_const ε).prodMk (differentiableAt_id.prodMk hSol0)
      exact DifferentiableAt.comp
        (f := fun θ : ℝ ↦ (ε, θ, rSol ε r₀ α₀ (θ / (2 * Real.pi)),
          αSol ε r₀ α₀ (θ / (2 * Real.pi)))) (0 : ℝ) hS_at' hmap_S
    · exact hSol0.snd
  have hgr_diff : DifferentiableAt ℝ gr r₀ := by
    rw [differentiableAt_pi]; intro i
    fin_cases i <;> dsimp [gr]
    · exact differentiableAt_id
    · exact differentiableAt_const 0
    · have hmap : DifferentiableAt ℝ (fun r : ℝ ↦ (ε, (0 : ℝ), r, α₀)) r₀ :=
        (differentiableAt_const ε).prodMk ((differentiableAt_const (0 : ℝ)).prodMk
          (differentiableAt_id.prodMk (differentiableAt_const α₀)))
      exact DifferentiableAt.comp (f := fun r : ℝ ↦ (ε, (0 : ℝ), r, α₀)) r₀ hS_diff_at hmap
    · exact differentiableAt_const α₀
  have hgα_diff : DifferentiableAt ℝ gα α₀ := by
    rw [differentiableAt_pi]; intro i
    fin_cases i <;> dsimp [gα]
    · exact differentiableAt_const r₀
    · exact differentiableAt_const 0
    · have hmap : DifferentiableAt ℝ (fun α : ℝ ↦ (ε, (0 : ℝ), r₀, α)) α₀ :=
        (differentiableAt_const ε).prodMk ((differentiableAt_const (0 : ℝ)).prodMk
          ((differentiableAt_const r₀).prodMk differentiableAt_id))
      exact DifferentiableAt.comp (f := fun α : ℝ ↦ (ε, (0 : ℝ), r₀, α)) α₀ hS_diff_at hmap
    · exact differentiableAt_id
  have hdom3_open : IsOpen dom3 :=
    isOpen_Ioo.prod (((isOpen_lt continuous_abs continuous_const).preimage
      (continuous_id.sub continuous_const)).prod (isOpen_lt continuous_abs continuous_const))
  have h0_dom3 : ((0 : ℝ), r₀, α₀) ∈ dom3 :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hr₀, hα₀⟩
  have hψ_at0 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ ψε ε q.1 q.2.1 q.2.2) (0, r₀, α₀) :=
    (hψ_smooth.differentiableOn (by simp) _ h0_dom3).differentiableAt (hdom3_open.mem_nhds h0_dom3)
  have hfin4_chain : ∀ {f : ℝ → PhaseSpace} {g : ℝ → Fin 4 → ℝ} {x₀ : ℝ},
      DifferentiableAt ℝ f x₀ → DifferentiableAt ℝ g x₀ → g x₀ = w₀ →
      (phaseToFin4 ∘ f =ᶠ[nhds x₀] polarCoordVec γ σ₁ σ₂ ∘ g) →
      phaseToFin4 (fderiv ℝ f x₀ (1 : ℝ)) = L4 (fderiv ℝ g x₀ (1 : ℝ)) := by
    intro f g x₀ hf hg hg0 hev
    have h1 : HasDerivAt (phaseToFin4 ∘ f) (phaseToFin4 (fderiv ℝ f x₀ (1 : ℝ))) x₀ :=
      phaseToFin4.hasFDerivAt.comp_hasDerivAt x₀ hf.hasFDerivAt.hasDerivAt
    have hpc_gx : HasFDerivAt (polarCoordVec γ σ₁ σ₂) L4 (g x₀) := by
      rw [hg0]; exact hpc_diff.hasFDerivAt
    have h2 : HasDerivAt (polarCoordVec γ σ₁ σ₂ ∘ g) (L4 (fderiv ℝ g x₀ (1 : ℝ))) x₀ :=
      hpc_gx.comp_hasDerivAt x₀ hg.hasFDerivAt.hasDerivAt
    exact (h2.congr_of_eventuallyEq hev).unique h1 |>.symm
  have hvθ_eq : phaseToFin4 (fderiv ℝ (fun θ ↦ ψε ε θ r₀ α₀) 0 (1 : ℝ)) =
      L4 (fderiv ℝ gθ 0 (1 : ℝ)) := by
    have hmap : DifferentiableAt ℝ (fun θ : ℝ ↦ (θ, r₀, α₀)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const (r₀, α₀))
    exact hfin4_chain
      (DifferentiableAt.comp (f := fun θ : ℝ ↦ (θ, r₀, α₀)) (0 : ℝ) hψ_at0 hmap) hgθ_diff hgθ0
      (Filter.Eventually.of_forall fun θ ↦ phaseToFin4_polarCoord γ σ₁ σ₂ (gθ θ))
  have hvr_eq : phaseToFin4 (fderiv ℝ (fun r ↦ ψε ε 0 r α₀) r₀ (1 : ℝ)) =
      L4 (fderiv ℝ gr r₀ (1 : ℝ)) := by
    have hmap : DifferentiableAt ℝ (fun r : ℝ ↦ ((0 : ℝ), r, α₀)) r₀ :=
      (differentiableAt_const (0 : ℝ)).prodMk
        (differentiableAt_id.prodMk (differentiableAt_const α₀))
    refine hfin4_chain
      (DifferentiableAt.comp (f := fun r : ℝ ↦ ((0 : ℝ), r, α₀)) r₀ hψ_at0 hmap) hgr_diff hgr0 ?_
    have hUr : IsOpen {r | |r - h / 2| < δ₄} :=
      (isOpen_lt continuous_abs continuous_const).preimage (continuous_id.sub continuous_const)
    filter_upwards [hUr.mem_nhds hr₀] with r hr
    dsimp only [Function.comp_apply]
    rw [(hψ_zero r α₀ hr hα₀).2.2]
    exact phaseToFin4_polarCoord γ σ₁ σ₂ (gr r)
  have hvα_eq : phaseToFin4 (fderiv ℝ (fun α ↦ ψε ε 0 r₀ α) α₀ (1 : ℝ)) =
      L4 (fderiv ℝ gα α₀ (1 : ℝ)) := by
    have hmap : DifferentiableAt ℝ (fun α : ℝ ↦ ((0 : ℝ), r₀, α)) α₀ :=
      (differentiableAt_const (0 : ℝ)).prodMk
        ((differentiableAt_const r₀).prodMk differentiableAt_id)
    refine hfin4_chain
      (DifferentiableAt.comp (f := fun α : ℝ ↦ ((0 : ℝ), r₀, α)) α₀ hψ_at0 hmap) hgα_diff hgα0 ?_
    have hUα : IsOpen {α | |α| < δ₄} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hUα.mem_nhds hα₀] with α hα
    dsimp only [Function.comp_apply]
    rw [(hψ_zero r₀ α hr₀ hα).2.2]
    exact phaseToFin4_polarCoord γ σ₁ σ₂ (gα α)
  have hcoord : ∀ {g : ℝ → Fin 4 → ℝ} {x₀ c : ℝ}, DifferentiableAt ℝ g x₀ → ∀ i : Fin 4,
      HasDerivAt (fun x ↦ g x i) c x₀ → fderiv ℝ g x₀ (1 : ℝ) i = c := by
    intro g x₀ c hg i hi
    let proj_i : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4)
      (φ := fun _ ↦ ℝ) i
    have h1 : HasDerivAt (proj_i ∘ g) (proj_i (fderiv ℝ g x₀ (1 : ℝ))) x₀ :=
      proj_i.hasFDerivAt.comp_hasDerivAt x₀ hg.hasFDerivAt.hasDerivAt
    exact h1.unique hi
  have hc_gθ1 : fderiv ℝ gθ 0 (1 : ℝ) 1 = 1 :=
    hcoord hgθ_diff 1 (by dsimp [gθ]; exact hasDerivAt_id' (0 : ℝ))
  have hc_gr0 : fderiv ℝ gr r₀ (1 : ℝ) 0 = 1 :=
    hcoord hgr_diff 0 (by dsimp [gr]; exact hasDerivAt_id' r₀)
  have hc_gr1 : fderiv ℝ gr r₀ (1 : ℝ) 1 = 0 :=
    hcoord hgr_diff 1 (by dsimp [gr]; exact hasDerivAt_const r₀ (0 : ℝ))
  have hc_gα0 : fderiv ℝ gα α₀ (1 : ℝ) 0 = 0 :=
    hcoord hgα_diff 0 (by dsimp [gα]; exact hasDerivAt_const α₀ r₀)
  have hc_gα1 : fderiv ℝ gα α₀ (1 : ℝ) 1 = 0 :=
    hcoord hgα_diff 1 (by dsimp [gα]; exact hasDerivAt_const α₀ (0 : ℝ))
  have hc_gα3 : fderiv ℝ gα α₀ (1 : ℝ) 3 = 1 :=
    hcoord hgα_diff 3 (by dsimp [gα]; exact hasDerivAt_id' α₀)
  have hindep4 : LinearIndependent ℝ
      ![fderiv ℝ gθ 0 (1 : ℝ), fderiv ℝ gr r₀ (1 : ℝ), fderiv ℝ gα α₀ (1 : ℝ)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_eval : ∀ j : Fin 4,
        c 0 * fderiv ℝ gθ 0 (1 : ℝ) j + c 1 * fderiv ℝ gr r₀ (1 : ℝ) j +
          c 2 * fderiv ℝ gα α₀ (1 : ℝ) j = 0 := by
      intro j
      have hj := congrFun hc j
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hj
      dsimp at hj
      linarith
    have h0 : c 0 = 0 := by have h := hc_eval 1; rw [hc_gθ1, hc_gr1, hc_gα1] at h; linarith
    have h1 : c 1 = 0 := by have h := hc_eval 0; rw [h0, hc_gr0, hc_gα0] at h; linarith
    have h2 : c 2 = 0 := by have h := hc_eval 3; rw [h0, h1, hc_gα3] at h; linarith
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hindep_L4 := hindep4.map' (L4 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) hL4_ker
  have hcomp_eq : (phaseToFin4.toLinearMap ∘
      ![fderiv ℝ (fun θ ↦ ψε ε θ r₀ α₀) 0 (1 : ℝ),
        fderiv ℝ (fun r ↦ ψε ε 0 r α₀) r₀ (1 : ℝ),
        fderiv ℝ (fun α ↦ ψε ε 0 r₀ α) α₀ (1 : ℝ)]) =
      ((L4 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) ∘
        ![fderiv ℝ gθ 0 (1 : ℝ), fderiv ℝ gr r₀ (1 : ℝ), fderiv ℝ gα α₀ (1 : ℝ)]) := by
    funext i; fin_cases i
    · exact hvθ_eq
    · exact hvr_eq
    · exact hvα_eq
  rw [← hcomp_eq] at hindep_L4
  exact LinearIndependent.of_comp phaseToFin4.toLinearMap hindep_L4

private lemma polarCoord_two_pi (γ σ₁ σ₂ r s α : ℝ) :
    polarCoord γ σ₁ σ₂ r (2 * Real.pi) s α = polarCoord γ σ₁ σ₂ r 0 s α := by
  have hc1 : Real.cos (2 * Real.pi) = Real.cos 0 := by simp
  have hs1 : Real.sin (2 * Real.pi) = Real.sin 0 := by simp
  have hc2 : Real.cos (2 * Real.pi + α) = Real.cos (0 + α) := by simp [add_comm]
  have hs2 : Real.sin (2 * Real.pi + α) = Real.sin (0 + α) := by simp [add_comm]
  apply phaseSpace_ext <;>
    simp [posX_polarCoord, posY_polarCoord, momX_polarCoord, momY_polarCoord, hc1, hs1, hc2, hs2]

/-- Single-return Hamiltonian trajectory and initial tangent alignment for `polarSectionChart`. -/
private lemma single_return_trajectory_props {γ a h σ₁ σ₂ ε₂ δ₂ ε₄ δ₄ : ℝ}
    (hγ : 0 < γ) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (hε₄_le : ε₄ ≤ ε₂) (hδ₄_le : δ₄ ≤ δ₂)
    {S rSol αSol θOfTime : ℝ → ℝ → ℝ → ℝ → ℝ} {P Δ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hS_props : ∀ ε θ r α, |ε| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
      S ε (θ + 2 * Real.pi) r α = S ε θ r α ∧
        barrierScale γ < r ∧ barrierScale γ < S ε θ r α ∧
        polarHamiltonian γ ε a r θ (S ε θ r α) α = h ∧
        0 < (polarRhs γ ε a r θ (S ε θ r α) α).2.1)
    (hS_smooth : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2)
      ({ε | |ε| < ε₂} ×ˢ (Set.univ ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ {α | |α| < δ₂}))))
    (hflow : ∀ ε r α, |ε| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
      rSol ε r α 0 = r ∧ αSol ε r α 0 = α ∧
        P ε (r, α) = (rSol ε r α 1, αSol ε r α 1) ∧
        P ε (r, α) = (r, α) + ε • Δ ε (r, α) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (rSol ε r α)
            (2 * Real.pi *
              (polarRhs γ ε a (rSol ε r α u) (2 * Real.pi * u)
                (S ε (2 * Real.pi * u) (rSol ε r α u) (αSol ε r α u))
                (αSol ε r α u)).1 /
              (polarRhs γ ε a (rSol ε r α u) (2 * Real.pi * u)
                (S ε (2 * Real.pi * u) (rSol ε r α u) (αSol ε r α u))
                (αSol ε r α u)).2.1) u ∧
          HasDerivAt (αSol ε r α)
            (2 * Real.pi *
              (polarRhs γ ε a (rSol ε r α u) (2 * Real.pi * u)
                (S ε (2 * Real.pi * u) (rSol ε r α u) (αSol ε r α u))
                (αSol ε r α u)).2.2.2 /
              (polarRhs γ ε a (rSol ε r α u) (2 * Real.pi * u)
                (S ε (2 * Real.pi * u) (rSol ε r α u) (αSol ε r α u))
                (αSol ε r α u)).2.1) u)
    (hSol_in_box : ∀ q ∈ polarParamBox ε₄ δ₄ h, ∀ θ ∈ Set.Ioo (-Real.pi) (3 * Real.pi),
      |rSol q.1 q.2.1 q.2.2 (θ / (2 * Real.pi)) - h / 2| < δ₂ ∧
        |αSol q.1 q.2.1 q.2.2 (θ / (2 * Real.pi))| < δ₂)
    (hdHs_ne : ∀ q ∈ polarParamBox ε₄ δ₄ h, ∀ ϑ ∈ Set.Icc (-Real.pi / 2) (5 * Real.pi / 2),
      let ru := rSol q.1 q.2.1 q.2.2 (ϑ / (2 * Real.pi))
      let αu := αSol q.1 q.2.1 q.2.2 (ϑ / (2 * Real.pi))
      let su := S q.1 ϑ ru αu
      1 + q.1 * a * (ru / 2 + polarRadius γ ru * Real.cos ϑ) *
        (1 / 2 + su / (4 * polarRadius γ su) * Real.cos (ϑ + αu)) ≠ 0)
    {ε r₀ α₀ : ℝ} (hε : |ε| < ε₄) (hr₀ : |r₀ - h / 2| < δ₄) (hα₀ : |α₀| < δ₄)
    (hψ_diff : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ × ℝ ↦ polarSectionChart γ σ₁ σ₂ S rSol αSol ε q.1 q.2.1 q.2.2)
      (Set.Ioo (-Real.pi) (3 * Real.pi) ×ˢ ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄})))
    (hτ_pos : 0 < polarReturnTime (polarThetaDot γ a S rSol αSol) ε r₀ α₀)
    (hθ0 : θOfTime ε r₀ α₀ 0 = 0)
    (hθτ : θOfTime ε r₀ α₀ (polarReturnTime (polarThetaDot γ a S rSol αSol) ε r₀ α₀) =
      2 * Real.pi)
    (hθ_cc : ∀ t ∈ Set.Icc (0 : ℝ) (polarReturnTime (polarThetaDot γ a S rSol αSol) ε r₀ α₀),
      θOfTime ε r₀ α₀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      HasDerivAt (θOfTime ε r₀ α₀)
        (polarThetaDot γ a S rSol αSol ε r₀ α₀ (θOfTime ε r₀ α₀ t)) t) :
    let ψε := polarSectionChart γ σ₁ σ₂ S rSol αSol
    let τ := polarReturnTime (polarThetaDot γ a S rSol αSol) ε r₀ α₀
    let η : ℝ → PhaseSpace := fun t ↦ ψε ε (θOfTime ε r₀ α₀ t) r₀ α₀
    (∃ cθ : ℝ, 0 < cθ ∧ fderiv ℝ (fun θ ↦ ψε ε θ r₀ α₀) 0 (1 : ℝ) =
      cθ • symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a)) (ψε ε 0 r₀ α₀)) ∧
    η 0 = ψε ε 0 r₀ α₀ ∧
    η τ = ψε ε 0 (P ε (r₀, α₀)).1 (P ε (r₀, α₀)).2 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) τ,
      HasDerivAt η
        (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a)) (η t)) t) := by
  intro ψε τ η
  have hq : (ε, r₀, α₀) ∈ polarParamBox ε₄ δ₄ h := ⟨hε, hr₀, hα₀⟩
  have hε2 := hε.trans_le hε₄_le
  have hr2 := hr₀.trans_le hδ₄_le
  have hα2 := hα₀.trans_le hδ₄_le
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hη0 : η 0 = ψε ε 0 r₀ α₀ := by dsimp only [η]; rw [hθ0]
  have hητ : η τ = ψε ε 0 (P ε (r₀, α₀)).1 (P ε (r₀, α₀)).2 := by
    obtain ⟨_, _, hP1, _, _⟩ := hflow ε r₀ α₀ hε2 hr2 hα2
    have hb1 := hSol_in_box (ε, r₀, α₀) hq (2 * Real.pi)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [div_self hpi_pos.ne'] at hb1
    have hS_per := (hS_props ε 0 (rSol ε r₀ α₀ 1) (αSol ε r₀ α₀ 1) hε2 hb1.1 hb1.2).1
    rw [zero_add] at hS_per
    dsimp only [η, ψε, polarSectionChart]
    rw [hθτ, div_self hpi_pos.ne', hP1, zero_div]
    obtain ⟨hrP, hαP, _, _, _⟩ := hflow ε (rSol ε r₀ α₀ 1) (αSol ε r₀ α₀ 1) hε2 hb1.1 hb1.2
    rw [hrP, hαP, hS_per, polarCoord_two_pi]
  have hη_deriv : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      HasDerivAt η
        (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a)) (η t)) t := by
    intro t ht
    obtain ⟨hθ_icc, hdθ⟩ := hθ_cc t ht
    have hθ_ioo : θOfTime ε r₀ α₀ t ∈ Set.Ioo (-Real.pi) (3 * Real.pi) :=
      ⟨by linarith [hθ_icc.1, Real.pi_pos], by linarith [hθ_icc.2, Real.pi_pos]⟩
    have hu : θOfTime ε r₀ α₀ t / (2 * Real.pi) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hθ_icc.1 hpi_pos.le, (div_le_one hpi_pos).mpr hθ_icc.2⟩
    have hb := hSol_in_box (ε, r₀, α₀) hq (θOfTime ε r₀ α₀ t) hθ_ioo
    have hSp := hS_props ε (θOfTime ε r₀ α₀ t) _ _ hε2 hb.1 hb.2
    obtain ⟨hdr_u, hdα_u⟩ := (hflow ε r₀ α₀ hε2 hr2 hα2).2.2.2.2 _ hu
    have hdu : HasDerivAt (fun τ' ↦ θOfTime ε r₀ α₀ τ' / (2 * Real.pi))
        (polarThetaDot γ a S rSol αSol ε r₀ α₀ (θOfTime ε r₀ α₀ t) / (2 * Real.pi)) t :=
      hdθ.div_const _
    let R_fn : ℝ → ℝ := fun τ' ↦ rSol ε r₀ α₀ (θOfTime ε r₀ α₀ τ' / (2 * Real.pi))
    let A_fn : ℝ → ℝ := fun τ' ↦ αSol ε r₀ α₀ (θOfTime ε r₀ α₀ τ' / (2 * Real.pi))
    let S_fn : ℝ → ℝ := fun τ' ↦ S ε (θOfTime ε r₀ α₀ τ') (R_fn τ') (A_fn τ')
    have hmul_div : 2 * Real.pi * (θOfTime ε r₀ α₀ t / (2 * Real.pi)) = θOfTime ε r₀ α₀ t :=
      mul_div_cancel₀ _ hpi_pos.ne'
    have hcancel : ∀ x c : ℝ, c ≠ 0 →
        2 * Real.pi * x / c * (c / (2 * Real.pi)) = x := fun x c hc ↦ by
      rw [div_mul_div_comm, show 2 * Real.pi * x * c = x * (c * (2 * Real.pi)) by ring,
        mul_div_cancel_right₀ _ (mul_ne_zero hc hpi_pos.ne')]
    have hdr_t : HasDerivAt R_fn
        (polarRhs γ ε a (R_fn t) (θOfTime ε r₀ α₀ t) (S_fn t) (A_fn t)).1 t := by
      refine (hdr_u.comp t hdu).congr_deriv ?_
      dsimp only [polarThetaDot, R_fn, A_fn, S_fn]
      rw [hmul_div]
      exact hcancel _ _ hSp.2.2.2.2.ne'
    have hdα_t : HasDerivAt A_fn
        (polarRhs γ ε a (R_fn t) (θOfTime ε r₀ α₀ t) (S_fn t) (A_fn t)).2.2.2 t := by
      refine (hdα_u.comp t hdu).congr_deriv ?_
      dsimp only [polarThetaDot, R_fn, A_fn, S_fn]
      rw [hmul_div]
      exact hcancel _ _ hSp.2.2.2.2.ne'
    have hS_at_t : DifferentiableAt ℝ S_fn t := by
      have hS_dom : IsOpen ({e : ℝ | |e| < ε₂} ×ˢ ((Set.univ : Set ℝ) ×ˢ
          ({q : ℝ | |q - h / 2| < δ₂} ×ˢ {b : ℝ | |b| < δ₂}))) :=
        (isOpen_lt continuous_abs continuous_const).prod
          (isOpen_univ.prod (((isOpen_lt continuous_abs continuous_const).preimage
            (continuous_id.sub continuous_const)).prod (isOpen_lt continuous_abs continuous_const)))
      have hS_diff : DifferentiableAt ℝ
          (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2)
          (ε, θOfTime ε r₀ α₀ t, R_fn t, A_fn t) :=
        (hS_smooth.differentiableOn (by simp) _ ⟨hε2, trivial, hb.1, hb.2⟩)
          |>.differentiableAt (hS_dom.mem_nhds ⟨hε2, trivial, hb.1, hb.2⟩)
      have hcurve : DifferentiableAt ℝ
          (fun τ' : ℝ ↦ (ε, θOfTime ε r₀ α₀ τ', R_fn τ', A_fn τ')) t :=
        (differentiableAt_const ε).prodMk
          (hdθ.differentiableAt.prodMk (hdr_t.differentiableAt.prodMk hdα_t.differentiableAt))
      exact DifferentiableAt.comp
        (f := fun τ' : ℝ ↦ (ε, θOfTime ε r₀ α₀ τ', R_fn τ', A_fn τ')) t hS_diff hcurve
    have hH_const :
        (fun τ' ↦ polarHamiltonian γ ε a (R_fn τ') (θOfTime ε r₀ α₀ τ') (S_fn τ') (A_fn τ')) =ᶠ[
        nhds t] fun _ ↦ h := by
      filter_upwards [hdθ.continuousAt.eventually (isOpen_Ioo.mem_nhds hθ_ioo)] with τ' hτ_ioo
      have hbτ := hSol_in_box (ε, r₀, α₀) hq (θOfTime ε r₀ α₀ τ') hτ_ioo
      exact (hS_props ε (θOfTime ε r₀ α₀ τ') _ _ hε2 hbτ.1 hbτ.2).2.2.2.1
    have hH_deriv0 : HasDerivAt
        (fun τ' ↦ polarHamiltonian γ ε a (R_fn τ') (θOfTime ε r₀ α₀ τ') (S_fn τ') (A_fn τ')) 0 t :=
      (hasDerivAt_const t h).congr_of_eventuallyEq hH_const
    set rt := R_fn t; set θt := θOfTime ε r₀ α₀ t; set st := S_fn t; set αt := A_fn t
    have hdRr := (hasDerivAt_polarRadius hγ hSp.2.1).comp t hdr_t
    have hdRs := (hasDerivAt_polarRadius hγ hSp.2.2.1).comp t hS_at_t.hasDerivAt
    have hdAr := (hdr_t.div_const 2).add (hdRr.mul ((Real.hasDerivAt_cos θt).comp t hdθ))
    have hdAs := (hS_at_t.hasDerivAt.div_const 2).add
      (hdRs.mul ((Real.hasDerivAt_cos (θt + αt)).comp t (hdθ.add hdα_t)))
    have hH_chain := (hdr_t.add hS_at_t.hasDerivAt).add ((hdAr.const_mul (ε * a)).mul hdAs)
    have hchain_eq := hH_chain.unique hH_deriv0
    have hgrad_id := polarHamiltonian_grad_dot_polarRhs γ ε a rt θt st αt
    have hdHs_t : 1 + ε * a * (rt / 2 + polarRadius γ rt * Real.cos θt) *
        (1 / 2 + st / (4 * polarRadius γ st) * Real.cos (θt + αt)) ≠ 0 :=
      hdHs_ne (ε, r₀, α₀) hq θt
        ⟨by linarith [hθ_icc.1, Real.pi_pos], by linarith [hθ_icc.2, Real.pi_pos]⟩
    have hds_eq : deriv S_fn t = (polarRhs γ ε a rt θt st αt).2.2.1 := by
      have hsub : (1 + ε * a * (rt / 2 + polarRadius γ rt * Real.cos θt) *
          (1 / 2 + st / (4 * polarRadius γ st) * Real.cos (θt + αt))) *
          (deriv S_fn t - (polarRhs γ ε a rt θt st αt).2.2.1) = 0 := by
        dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, polarThetaDot,
          rt, θt, st, αt, R_fn, A_fn, S_fn] at hchain_eq hgrad_id ⊢
        linear_combination hchain_eq - hgrad_id
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hdHs_t)
    exact hasDerivAt_polarCoord_of_polarRhs hγ hσ₁ hσ₂ hSp.2.1 hSp.2.2.1
      hdr_t hdθ (hds_eq ▸ hS_at_t.hasDerivAt) hdα_t
  have hθ_tan : ∃ cθ : ℝ, 0 < cθ ∧
      fderiv ℝ (fun θ ↦ ψε ε θ r₀ α₀) 0 (1 : ℝ) =
        cθ • symplecticForm.hamiltonianVectorField
          (ttwHamiltonian γ (ε * a)) (ψε ε 0 r₀ α₀) := by
    obtain ⟨_, hdθ0⟩ := hθ_cc 0 ⟨le_rfl, hτ_pos.le⟩
    rw [hθ0] at hdθ0
    have hdom3_open : IsOpen
        (Set.Ioo (-Real.pi) (3 * Real.pi) ×ˢ
          ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄})) :=
      isOpen_Ioo.prod
        (((isOpen_lt continuous_abs continuous_const).preimage
          (continuous_id.sub continuous_const)).prod (isOpen_lt continuous_abs continuous_const))
    have h0_mem : ((0 : ℝ), r₀, α₀) ∈
        Set.Ioo (-Real.pi) (3 * Real.pi) ×ˢ
          ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄}) :=
      ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hr₀, hα₀⟩
    have hψ_at0 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ ψε ε q.1 q.2.1 q.2.2) (0, r₀, α₀) :=
      (hψ_diff.differentiableOn (by simp) _ h0_mem).differentiableAt (hdom3_open.mem_nhds h0_mem)
    have hmap0 : DifferentiableAt ℝ (fun θ : ℝ ↦ (θ, r₀, α₀)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const (r₀, α₀))
    have hψ_diff0 : DifferentiableAt ℝ (fun θ ↦ ψε ε θ r₀ α₀) 0 :=
      DifferentiableAt.comp (f := fun θ : ℝ ↦ (θ, r₀, α₀)) (0 : ℝ) hψ_at0 hmap0
    have hψ_fd : HasFDerivAt (fun θ ↦ ψε ε θ r₀ α₀)
        (fderiv ℝ (fun θ ↦ ψε ε θ r₀ α₀) 0) (θOfTime ε r₀ α₀ 0) := by
      rw [hθ0]
      exact hψ_diff0.hasFDerivAt
    have hchain : HasDerivAt η
        (polarThetaDot γ a S rSol αSol ε r₀ α₀ 0 •
          fderiv ℝ (fun θ ↦ ψε ε θ r₀ α₀) 0 (1 : ℝ)) 0 :=
      (hψ_fd.comp_hasDerivAt 0 hdθ0).congr_deriv (by simp)
    have hX_eq := hchain.unique (hη_deriv 0 ⟨le_rfl, hτ_pos.le⟩)
    have h0_ioo : (0 : ℝ) ∈ Set.Ioo (-Real.pi) (3 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hb0 := hSol_in_box (ε, r₀, α₀) hq 0 h0_ioo
    have hθDot0_pos : 0 < polarThetaDot γ a S rSol αSol ε r₀ α₀ 0 :=
      (hS_props ε 0 _ _ hε2 hb0.1 hb0.2).2.2.2.2
    refine ⟨(polarThetaDot γ a S rSol αSol ε r₀ α₀ 0)⁻¹, inv_pos.mpr hθDot0_pos, ?_⟩
    rw [← hη0, ← hX_eq, inv_smul_smul₀ hθDot0_pos.ne']
  exact ⟨hθ_tan, hη0, hητ, hη_deriv⟩

/-- **Reduced polar return chart and single-return Hamiltonian trajectory**:
for $\gamma > 0$, $h > 4\sqrt{\gamma}$, and $\sigma_1^2 = \sigma_2^2 = 1$, there exist
$\varepsilon_4 > 0$, $\delta_4 > 0$, the energy-surface map $S$, the reduced Poincaré map $P$
and displacement $\Delta$, the polar section chart $\psi_\varepsilon$, the first-return time
$\tau_{\mathrm{map}}$, the inverse angle-of-time $\theta_{\mathrm{time}}$, and the single-return
trajectory $\eta_{\mathrm{map}}$ connecting $\psi_\varepsilon(0, r_0, \alpha_0)$ to
$\psi_\varepsilon(0, P_\varepsilon(r_0, \alpha_0))$ along a genuine trajectory of
`ttwHamiltonian γ (ε * a)`. -/
theorem exists_polar_return_chart {γ a h σ₁ σ₂ : ℝ} (hγ : 0 < γ)
    (hh : 4 * Real.sqrt γ < h) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) :
    ∃ (ε₄ δ₄ : ℝ) (S : ℝ → ℝ → ℝ → ℝ → ℝ) (P Δ : ℝ → ℝ × ℝ → ℝ × ℝ)
      (ψε : ℝ → ℝ → ℝ → ℝ → PhaseSpace) (τMap : ℝ → ℝ → ℝ → ℝ)
      (θOfTime : ℝ → ℝ → ℝ → ℝ → ℝ) (ηMap : ℝ → ℝ → ℝ → ℝ → PhaseSpace),
      0 < ε₄ ∧ 0 < δ₄ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2)
        ({ε | |ε| < ε₄} ×ˢ (Set.univ ×ˢ ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄}))) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (ℝ × ℝ) ↦ P q.1 q.2)
        ({ε | |ε| < ε₄} ×ˢ ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄})) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (ℝ × ℝ) ↦ Δ q.1 q.2)
        ({ε | |ε| < ε₄} ×ˢ ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄})) ∧
      (∀ ε r α, |ε| < ε₄ → |r - h / 2| < δ₄ → |α| < δ₄ →
        P ε (r, α) = (r, α) + ε • Δ ε (r, α)) ∧
      (∀ r α, |r - h / 2| < δ₄ → |α| < δ₄ →
        Δ 0 (r, α) = (avgF11 γ a h r α, avgF12 γ a h r α)) ∧
      (∀ θ r α, |r - h / 2| < δ₄ → |α| < δ₄ → S 0 θ r α = h - r) ∧
      (∀ ε r₀ α₀, |ε| < ε₄ → |r₀ - h / 2| < δ₄ → |α₀| < δ₄ →
        ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ τMap q.1 q.2.1 q.2.2) (ε, r₀, α₀)) ∧
      τMap 0 (h / 2) 0 = Real.pi / Real.sqrt 2 ∧
      (∀ ε, |ε| < ε₄ →
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ ψε ε q.1 q.2.1 q.2.2)
          (Set.Ioo (-Real.pi) (3 * Real.pi) ×ˢ
            ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄})) ∧
        (∀ θ ∈ Set.Ioo (-Real.pi) (3 * Real.pi), ∀ r α, |r - h / 2| < δ₄ → |α| < δ₄ →
          ψε ε θ r α ∈ quadrant σ₁ σ₂ ∧ ttwHamiltonian γ (ε * a) (ψε ε θ r α) = h) ∧
        (∀ r α, |r - h / 2| < δ₄ → |α| < δ₄ →
          barrierScale γ < r ∧ barrierScale γ < S ε 0 r α ∧
            ψε ε 0 r α = polarCoord γ σ₁ σ₂ r 0 (S ε 0 r α) α) ∧
        (∀ r₀ α₀, |r₀ - h / 2| < δ₄ → |α₀| < δ₄ →
          (∃ cθ : ℝ, 0 < cθ ∧ fderiv ℝ (fun θ ↦ ψε ε θ r₀ α₀) 0 (1 : ℝ) =
            cθ • symplecticForm.hamiltonianVectorField
              (ttwHamiltonian γ (ε * a)) (ψε ε 0 r₀ α₀)) ∧
          LinearIndependent ℝ
            ![fderiv ℝ (fun θ ↦ ψε ε θ r₀ α₀) 0 (1 : ℝ),
              fderiv ℝ (fun r ↦ ψε ε 0 r α₀) r₀ (1 : ℝ),
              fderiv ℝ (fun α ↦ ψε ε 0 r₀ α) α₀ (1 : ℝ)] ∧
          0 < τMap ε r₀ α₀ ∧
          θOfTime ε r₀ α₀ 0 = 0 ∧
          θOfTime ε r₀ α₀ (τMap ε r₀ α₀) = 2 * Real.pi ∧
          (∀ t ∈ Set.Ioo (0 : ℝ) (τMap ε r₀ α₀),
            θOfTime ε r₀ α₀ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) ∧
          ηMap ε r₀ α₀ 0 = ψε ε 0 r₀ α₀ ∧
          ηMap ε r₀ α₀ (τMap ε r₀ α₀) = ψε ε 0 (P ε (r₀, α₀)).1 (P ε (r₀, α₀)).2 ∧
          (∀ t ∈ Set.Icc (0 : ℝ) (τMap ε r₀ α₀),
            ηMap ε r₀ α₀ t = ψε ε (θOfTime ε r₀ α₀ t) r₀ α₀ ∧
            ηMap ε r₀ α₀ t ∈ quadrant σ₁ σ₂ ∧
            ttwHamiltonian γ (ε * a) (ηMap ε r₀ α₀ t) = h ∧
            HasDerivAt (ηMap ε r₀ α₀)
              (symplecticForm.hamiltonianVectorField
                (ttwHamiltonian γ (ε * a)) (ηMap ε r₀ α₀ t)) t))) := by
  obtain ⟨ε₂, δ₂, S, P, Δ, rSol, αSol, hε₂, hδ₂, hS_props, hS_zero,
    hS_smooth, hP_smooth, hΔ_smooth, hSol_smooth, hSol_zero_all, hflow, hΔ0⟩ :=
    exists_reduced_poincareMap_data (a := a) hγ hh
  obtain ⟨ε₄, δ₄, hε₄, hδ₄, hε₄_le, hδ₄_le, hSol_in_box, hSol_sm, hS_sm, hdHs_ne⟩ :=
    exists_shrunk_polar_box hγ hε₂ hδ₂ hS_props hS_smooth hSol_smooth hSol_zero_all
  obtain ⟨hθDot_cont, hθDot_pos⟩ :=
    continuousOn_polarThetaDot hγ hε₄_le hS_props hSol_in_box hSol_sm hS_sm
  obtain ⟨θOfTime, hθOfTime⟩ := exists_polarAngleOfTime hθDot_cont hθDot_pos
  have hbox_sub : polarParamBox ε₄ δ₄ h ⊆ polarParamBox ε₂ δ₂ h :=
    polarParamBox_mono hε₄_le hδ₄_le
  have hS_sm4 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2)
      ({ε | |ε| < ε₄} ×ˢ (Set.univ ×ˢ ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄}))) :=
    (hS_smooth.of_le le_top).mono (Set.prod_mono (fun _ h1 ↦ lt_of_lt_of_le h1 hε₄_le)
      (Set.prod_mono Set.Subset.rfl (Set.prod_mono
        (fun _ h2 ↦ lt_of_lt_of_le h2 hδ₄_le) (fun _ h3 ↦ lt_of_lt_of_le h3 hδ₄_le))))
  have hτ0 : polarReturnTime (polarThetaDot γ a S rSol αSol) 0 (h / 2) 0 =
      Real.pi / Real.sqrt 2 := by
    have hconst : ∀ ϑ : ℝ,
        (polarThetaDot γ a S rSol αSol 0 (h / 2) 0 ϑ)⁻¹ = (2 * Real.sqrt 2)⁻¹ := by
      intro ϑ
      have hS0 : S 0 ϑ (h / 2) 0 = h - h / 2 :=
        hS_zero ϑ (h / 2) 0 (by simpa using hδ₂) (by simpa using hδ₂)
      dsimp only [polarThetaDot]
      rw [(hSol_zero_all _).1, (hSol_zero_all _).2, hS0]
      simp [polarRhs_def]
    dsimp only [polarReturnTime, polarTimeOfAngle]
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  refine ⟨ε₄, δ₄, S, P, Δ,
    polarSectionChart γ σ₁ σ₂ S rSol αSol,
    polarReturnTime (polarThetaDot γ a S rSol αSol),
    θOfTime,
    fun ε r α t ↦ polarSectionChart γ σ₁ σ₂ S rSol αSol ε (θOfTime ε r α t) r α,
    hε₄, hδ₄, hS_sm4, hP_smooth.mono hbox_sub, hΔ_smooth.mono hbox_sub,
    fun ε r α hε hr hα ↦
      (hflow ε r α (hε.trans_le hε₄_le) (hr.trans_le hδ₄_le) (hα.trans_le hδ₄_le)).2.2.2.1,
    fun r α hr hα ↦ hΔ0 r α (hr.trans_le hδ₄_le) (hα.trans_le hδ₄_le),
    fun θ r α hr hα ↦ hS_zero θ r α (hr.trans_le hδ₄_le) (hα.trans_le hδ₄_le),
    fun ε r₀ α₀ hε hr₀ hα₀ ↦
      continuousAt_polarReturnTime hθDot_cont hθDot_pos ⟨hε, hr₀, hα₀⟩,
    hτ0, fun ε hε ↦ ?_⟩
  have hInit0 : ∀ e r α, |e| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
      rSol e r α 0 = r ∧ αSol e r α 0 = α :=
    fun e r α he hr hα ↦ ⟨(hflow e r α he hr hα).1, (hflow e r α he hr hα).2.1⟩
  obtain ⟨hψ_diff, hψ_quad_H, hψ_zero, hψ_indep⟩ :=
    polarSectionChart_smooth_and_indep hγ hσ₁ hσ₂ hε₄_le hδ₄_le hS_props hS_smooth hSol_smooth
      hInit0 hSol_in_box hSol_sm hS_sm hε
  refine ⟨hψ_diff, hψ_quad_H, hψ_zero, fun r₀ α₀ hr₀ hα₀ ↦ ?_⟩
  obtain ⟨hτ_pos, hθ0, hθτ, hθ_oo, hθ_cc⟩ := hθOfTime ⟨hε, hr₀, hα₀⟩
  obtain ⟨hθ_tan, hη0, hητ, hη_deriv⟩ :=
    single_return_trajectory_props hγ hσ₁ hσ₂ hε₄_le hδ₄_le hS_props hS_smooth hflow
      hSol_in_box hdHs_ne hε hr₀ hα₀ hψ_diff hτ_pos hθ0 hθτ hθ_cc
  refine ⟨hθ_tan, hψ_indep r₀ α₀ hr₀ hα₀, hτ_pos, hθ0, hθτ, hθ_oo, hη0, hητ, fun t ht ↦ ?_⟩
  obtain ⟨hθ_icc, _⟩ := hθ_cc t ht
  have hθ_ioo : θOfTime ε r₀ α₀ t ∈ Set.Ioo (-Real.pi) (3 * Real.pi) :=
    ⟨by linarith [hθ_icc.1, Real.pi_pos], by linarith [hθ_icc.2, Real.pi_pos]⟩
  obtain ⟨hq_mem, hH_mem⟩ := hψ_quad_H (θOfTime ε r₀ α₀ t) hθ_ioo r₀ α₀ hr₀ hα₀
  exact ⟨rfl, hq_mem, hH_mem, hη_deriv t ht⟩

end Papers.arxiv_2606_22322
