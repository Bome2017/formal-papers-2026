module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rezounenko, "On the
   non-uniqueness of continuous solutions to differential equations with a discrete
   state-dependent delay", arXiv:2604.10265, https://arxiv.org/abs/2604.10265. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2604_10265.Defs
public import Papers.arxiv_2604_10265.LocalExistence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Strictly Monotone Delay Arguments and the Inverse-Delay ODE

Formalization of Equation (17) and the inverse-delay ODE reduction in
Section 3 (`Strictly monotone delay arguments`, lines 744–859) of Rezounenko (`arXiv:2604.10265v1`):

* Differential equation $\dot{s}(t) = 1 - \langle g'(x(t)), F(x(t), x(t - g(x(t)))) \rangle$ and
  strict monotonicity of $s(t)$ from nonvanishing $\dot{s}(t)$;
* Barrier lemmas preventing $s(t)$ from crossing $0$ against the sign of $\dot{s}_+(t)$;
* Existence, Lipschitz continuity, and one-sided differentiability of the inverse time map
  $u \mapsto t(u)$ (`exists_rightInverse_of_deriv_ge`), and reduction of the SDD Cauchy problem
  to the nonautonomous ODE $\frac{dw}{ds}(s) = F(w, \varphi(s)) [1 - \langle g'(w), F(w, \varphi(s))
  \rangle]^{-1}$ in both directions ($\dot{s} > 0$ and $\dot{s} < 0$).

## Main declarations

All declarations reside in `Papers.arxiv_2604_10265`:

* `IsSDDSolOn.hasDerivWithinAt_delayedArg_Ici`,
  `IsSDDSolOn.hasDerivWithinAt_delayedArg_Ici_of_nonpos`
* `strictMonoOn_delayedArg_of_deriv_ge`, `strictAntiOn_delayedArg_of_deriv_le`
* `nonpos_of_deriv_right_neg_when_nonpos`, `nonneg_of_deriv_right_pos_when_nonneg`
* `local_uniqueness_via_inverse_delay`

## Source correspondence

- Source preprint: `20260330_Rezounenko_SDD-nonuniq_5-preprint.tex`
  (`arXiv:2604.10265v1`).
- Section 3 (`\label{sdd-dot-s}`, lines 821–829): `IsSDDSolOn.hasDerivWithinAt_delayedArg_Ici`,
  `IsSDDSolOn.hasDerivWithinAt_delayedArg_Ici_of_nonpos`, `strictMonoOn_delayedArg_of_deriv_ge`,
  `strictAntiOn_delayedArg_of_deriv_le`.
- Section 3 (Proof of Proposition 2, lines 808–858): `local_uniqueness_via_inverse_delay`.

## Formalization Notes

None in this module; see `Papers.arxiv_2604_10265.BallUniqueness` and
`Papers.arxiv_2604_10265.MonotoneDelayCounterexample` for the local-horizon clarification on
Proposition 2.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace NNReal Topology

namespace Papers.arxiv_2604_10265

section DelayedArgDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Equation (17)**: Along any SDD solution $x$ on $[-h, T]$ ($h \ge 0$),
at every $t \in [0, T)$ where $g$ has gradient $g'(x(t))$, the delayed argument
$s(t) = t - g(x(t))$ has right-hand derivative
$\dot{s}_+(t) = 1 - \langle g'(x(t)), F(x(t), x(s(t))) \rangle$. -/
theorem IsSDDSolOn.hasDerivWithinAt_delayedArg_Ici
    {D : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h : ℝ} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x)
    (hg_grad : ∀ z ∈ D, HasGradientAt g (g' z) z)
    {t : ℝ} (ht : t ∈ Ico 0 T) (hh : 0 ≤ h) :
    HasDerivWithinAt (sddDelayedArg g x)
      (1 - ⟪g' (x t), F (x t) (x (sddDelayedArg g x t))⟫) (Ici t) t := by
  have hxt_D : x t ∈ D := hx.mapsTo_domain ⟨(neg_nonpos.mpr hh).trans ht.1, ht.2.le⟩
  have hg_fderiv : HasFDerivAt g (innerSL ℝ (g' (x t))) (x t) := (hg_grad (x t) hxt_D).hasFDerivAt
  have hcomp : HasDerivWithinAt (g ∘ x) ⟪g' (x t), F (x t) (x (sddDelayedArg g x t))⟫
      (Ici t) t := by
    simpa using hg_fderiv.comp_hasDerivWithinAt t (hx.hasDerivWithinAt_Ici t ht)
  exact (hasDerivWithinAt_id t (Ici t)).sub hcomp

/-- When $s(t) \le 0$ at $t \in [0, T)$ and $h \ge 0$, $x(s(t)) = \varphi(s(t))$ so Equation (17)
becomes $\dot{s}_+(t) = 1 - \langle g'(x(t)), F(x(t), \varphi(s(t))) \rangle$. -/
theorem IsSDDSolOn.hasDerivWithinAt_delayedArg_Ici_of_nonpos
    {D : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h : ℝ} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsSDDSolOn D F g h φ T x)
    (hg_grad : ∀ z ∈ D, HasGradientAt g (g' z) z)
    {t : ℝ} (ht : t ∈ Ico 0 T) (hh : 0 ≤ h) (hs_nonpos : sddDelayedArg g x t ≤ 0) :
    HasDerivWithinAt (sddDelayedArg g x)
      (1 - ⟪g' (x t), F (x t) (φ (sddDelayedArg g x t))⟫) (Ici t) t := by
  have hs_mem : sddDelayedArg g x t ∈ Icc (-h) 0 :=
    ⟨(hx.mapsTo_delayedArg ⟨ht.1, ht.2.le⟩).1, hs_nonpos⟩
  have hxs : x (sddDelayedArg g x t) = φ (sddDelayedArg g x t) := hx.eqOn_history hs_mem
  simpa only [hxs] using hx.hasDerivWithinAt_delayedArg_Ici hg_grad ht hh

end DelayedArgDerivative

section MonotoneDelayedArg

/-- If $s \colon \mathbb{R} \to \mathbb{R}$ is continuous on $[a, b]$ and has right-hand derivative
$\Phi(t) \ge \gamma > 0$ on $[a, b)$, then $s(t_2) - s(t_1) \ge \gamma(t_2 - t_1)$ for all
$a \le t_1 \le t_2 \le b$, so $s$ is strictly increasing on $[a, b]$. -/
theorem strictMonoOn_delayedArg_of_deriv_ge {s Φ : ℝ → ℝ} {a b γ : ℝ}
    (hs_cont : ContinuousOn s (Icc a b))
    (hs_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt s (Φ t) (Ici t) t)
    (hγ_pos : 0 < γ) (hΦ_ge : ∀ t ∈ Ico a b, γ ≤ Φ t) :
    (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ ≤ t₂ → γ * (t₂ - t₁) ≤ s t₂ - s t₁) ∧
      StrictMonoOn s (Icc a b) := by
  have hgrowth : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ ≤ t₂ → γ * (t₂ - t₁) ≤ s t₂ - s t₁ := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hsub : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc ht₁.1 ht₂.2
    have hL_cont : ContinuousOn (fun t ↦ s t₁ + γ * (t - t₁)) (Icc t₁ t₂) :=
      continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hL_deriv : ∀ t ∈ Ico t₁ t₂,
        HasDerivWithinAt (fun u ↦ s t₁ + γ * (u - t₁)) γ (Ici t) t := by
      intro t _
      have hd : HasDerivAt (fun u : ℝ ↦ s t₁ + γ * (u - t₁)) γ t := by
        simpa using (((hasDerivAt_id' t).sub_const t₁).const_mul γ).const_add (s t₁)
      exact hd.hasDerivWithinAt
    have hR_deriv : ∀ t ∈ Ico t₁ t₂, HasDerivWithinAt s (Φ t) (Ici t) t := fun t ht ↦
      hs_deriv t ⟨ht₁.1.trans ht.1, ht.2.trans_le ht₂.2⟩
    have hle := image_le_of_deriv_right_le_deriv_boundary hL_cont hL_deriv
      (by simp) (hs_cont.mono hsub) hR_deriv
      (fun t ht ↦ hΦ_ge t ⟨ht₁.1.trans ht.1, ht.2.trans_le ht₂.2⟩)
      ⟨h12, le_rfl⟩
    linarith
  refine ⟨hgrowth, fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_⟩
  have h1 := hgrowth t₁ ht₁ t₂ ht₂ hlt.le
  have hpos : 0 < γ * (t₂ - t₁) := mul_pos hγ_pos (sub_pos.mpr hlt)
  linarith

/-- If $s \colon \mathbb{R} \to \mathbb{R}$ is continuous on $[a, b]$ and has right-hand derivative
$\Phi(t) \le -\gamma < 0$ on $[a, b)$, then $s(t_1) - s(t_2) \ge \gamma(t_2 - t_1)$ for all
$a \le t_1 \le t_2 \le b$, so $s$ is strictly decreasing on $[a, b]$. -/
theorem strictAntiOn_delayedArg_of_deriv_le {s Φ : ℝ → ℝ} {a b γ : ℝ}
    (hs_cont : ContinuousOn s (Icc a b))
    (hs_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt s (Φ t) (Ici t) t)
    (hγ_pos : 0 < γ) (hΦ_le : ∀ t ∈ Ico a b, Φ t ≤ -γ) :
    (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ ≤ t₂ → γ * (t₂ - t₁) ≤ s t₁ - s t₂) ∧
      StrictAntiOn s (Icc a b) := by
  have hneg := strictMonoOn_delayedArg_of_deriv_ge (s := fun t ↦ -s t) (Φ := fun t ↦ -Φ t)
    hs_cont.neg (fun t ht ↦ (hs_deriv t ht).neg) hγ_pos (fun t ht ↦ by linarith [hΦ_le t ht])
  refine ⟨fun t₁ ht₁ t₂ ht₂ h12 ↦ ?_, fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_⟩
  · have h1 := hneg.1 t₁ ht₁ t₂ ht₂ h12
    linarith
  · have h1 := hneg.2 ht₁ ht₂ hlt
    linarith

/-- Barrier lemma: if $s$ is continuous on $[0, b]$, $s(0) \le 0$, and
$\dot{s}_+(t) \le -\gamma < 0$ whenever $t \in [0, b)$ and $s(t) \le 0$, then $s(t) \le 0$ for
all $t \in [0, b]$. -/
theorem nonpos_of_deriv_right_neg_when_nonpos {s Φ : ℝ → ℝ} {b γ : ℝ}
    (hs_cont : ContinuousOn s (Icc 0 b)) (hs0 : s 0 ≤ 0) (hγ : 0 < γ)
    (hs_deriv : ∀ t ∈ Ico 0 b, s t ≤ 0 → HasDerivWithinAt s (Φ t) (Ici t) t ∧ Φ t ≤ -γ) :
    ∀ t ∈ Icc 0 b, s t ≤ 0 := by
  intro t ht
  by_contra hgt
  push Not at hgt
  let Z : Set ℝ := {τ ∈ Icc 0 t | s τ ≤ 0}
  have hZ_closed : IsClosed Z :=
    (hs_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hZ_ne : Z.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, hs0⟩
  have hZ_bdd : BddAbove Z := ⟨t, fun _ hτ ↦ hτ.1.2⟩
  let tstar : ℝ := sSup Z
  have htstar_mem : tstar ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
  have htstar_lt : tstar < t := lt_of_le_of_ne htstar_mem.1.2 fun hEq ↦
    not_lt_of_ge htstar_mem.2 (hEq ▸ hgt)
  obtain ⟨hd, hΦ⟩ := hs_deriv tstar ⟨htstar_mem.1.1, htstar_lt.trans_le ht.2⟩ htstar_mem.2
  have hdiff_ioi : Ici tstar \ {tstar} = Ioi tstar := by
    ext x; simp [lt_iff_le_and_ne]
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_ioi] at hd
  have hev : ∀ᶠ τ in 𝓝[Ioi tstar] tstar, slope s tstar τ < 0 :=
    hd.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨τ, hslope_neg, hτ_ioo⟩ := (hev.and (Ioo_mem_nhdsGT htstar_lt)).exists
  have hτ_sub_pos : 0 < τ - tstar := sub_pos.mpr hτ_ioo.1
  rw [slope_def_field, div_lt_iff₀ hτ_sub_pos, zero_mul] at hslope_neg
  have hsτ_lt : s τ < s tstar := sub_neg.mp hslope_neg
  have hτZ : τ ∈ Z := ⟨⟨htstar_mem.1.1.trans hτ_ioo.1.le, hτ_ioo.2.le⟩,
    hsτ_lt.le.trans htstar_mem.2⟩
  exact not_lt_of_ge (le_csSup hZ_bdd hτZ) hτ_ioo.1

/-- Dual barrier lemma: if $s$ is continuous on $[0, b]$, $0 \le s(0)$, and
$\dot{s}_+(t) \ge \gamma > 0$ whenever $t \in [0, b)$ and $0 \le s(t)$, then $0 \le s(t)$ for
all $t \in [0, b]$. -/
theorem nonneg_of_deriv_right_pos_when_nonneg {s Φ : ℝ → ℝ} {b γ : ℝ}
    (hs_cont : ContinuousOn s (Icc 0 b)) (hs0 : 0 ≤ s 0) (hγ : 0 < γ)
    (hs_deriv : ∀ t ∈ Ico 0 b, 0 ≤ s t → HasDerivWithinAt s (Φ t) (Ici t) t ∧ γ ≤ Φ t) :
    ∀ t ∈ Icc 0 b, 0 ≤ s t := by
  have h := nonpos_of_deriv_right_neg_when_nonpos (s := fun t ↦ -s t) (Φ := fun t ↦ -Φ t)
    hs_cont.neg (neg_nonpos.mpr hs0) hγ fun t ht hle ↦ by
      obtain ⟨hd, hΦ⟩ := hs_deriv t ht (neg_nonpos.mp hle)
      exact ⟨hd.neg, by linarith⟩
  exact fun t ht ↦ neg_nonpos.mp (h t ht)

end MonotoneDelayedArg

section InverseDelayODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [ProperSpace E]

/-- Existence, Lipschitz continuity, monotonicity, and right-hand differentiability of the
inverse time map $u \mapsto t(u)$ on $[s(0), u_1]$ for a continuous trajectory $s$ on $[0, T_x]$
with $\dot{s}_+(t) = \Phi(t) \ge \gamma > 0$. -/
private lemma exists_rightInverse_of_deriv_ge {s Φ : ℝ → ℝ} {Tx u₁ γ : ℝ}
    (hTx : 0 < Tx) (hs_cont : ContinuousOn s (Icc 0 Tx))
    (hs_deriv : ∀ t ∈ Ico 0 Tx, HasDerivWithinAt s (Φ t) (Ici t) t)
    (hγ : 0 < γ) (hΦ_ge : ∀ t ∈ Ico 0 Tx, γ ≤ Φ t)
    (hu₁ : u₁ ∈ Ioc (s 0) (s Tx)) :
    ∃ tinv : ℝ → ℝ,
      MapsTo tinv (Icc (s 0) u₁) (Icc 0 Tx) ∧
      tinv (s 0) = 0 ∧
      (∀ u ∈ Icc (s 0) u₁, s (tinv u) = u) ∧
      ContinuousOn tinv (Icc (s 0) u₁) ∧
      MonotoneOn tinv (Icc (s 0) u₁) ∧
      ∀ u ∈ Ico (s 0) u₁,
        HasDerivWithinAt tinv (Φ (tinv u))⁻¹ (Ici u) u ∧
        tinv u ∈ Ico 0 Tx := by
  obtain ⟨hgrowth, hs_mono⟩ := strictMonoOn_delayedArg_of_deriv_ge hs_cont hs_deriv hγ hΦ_ge
  have hex : ∀ u ∈ Icc (s 0) u₁, ∃ t ∈ Icc 0 Tx, s t = u := fun u hu ↦
    intermediate_value_Icc hTx.le hs_cont ⟨hu.1, hu.2.trans hu₁.2⟩
  classical
  let tinv : ℝ → ℝ := fun u ↦ if hu : u ∈ Icc (s 0) u₁ then Classical.choose (hex u hu) else 0
  have htinv_mem : MapsTo tinv (Icc (s 0) u₁) (Icc 0 Tx) := fun u hu ↦ by
    simp only [tinv, dite_eq_left hu]
    exact (Classical.choose_spec (hex u hu)).1
  have htinv_eq : ∀ u ∈ Icc (s 0) u₁, s (tinv u) = u := fun u hu ↦ by
    simp only [tinv, dite_eq_left hu]
    exact (Classical.choose_spec (hex u hu)).2
  have htinv_zero : tinv (s 0) = 0 := by
    have h0_mem : s 0 ∈ Icc (s 0) u₁ := ⟨le_rfl, hu₁.1.le⟩
    exact hs_mono.injOn (htinv_mem h0_mem) ⟨le_rfl, hTx.le⟩ (htinv_eq (s 0) h0_mem)
  have htinv_mono : MonotoneOn tinv (Icc (s 0) u₁) := by
    intro v₁ hv₁ v₂ hv₂ hv12
    by_contra hlt
    push Not at hlt
    have hs_lt := hs_mono (htinv_mem hv₂) (htinv_mem hv₁) hlt
    rw [htinv_eq v₂ hv₂, htinv_eq v₁ hv₁] at hs_lt
    linarith
  have htinv_lip : LipschitzOnWith (Real.toNNReal γ⁻¹) tinv (Icc (s 0) u₁) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro v₁ hv₁ v₂ hv₂
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hγ.le), Real.dist_eq, Real.dist_eq]
    rcases le_total v₁ v₂ with hv12 | hv21
    · have ht12 := htinv_mono hv₁ hv₂ hv12
      have hg := hgrowth (tinv v₁) (htinv_mem hv₁) (tinv v₂) (htinv_mem hv₂) ht12
      rw [htinv_eq v₁ hv₁, htinv_eq v₂ hv₂] at hg
      rw [abs_of_nonpos (sub_nonpos.mpr ht12), abs_of_nonpos (sub_nonpos.mpr hv12),
        neg_sub, neg_sub, inv_mul_eq_div, le_div_iff₀' hγ]
      exact hg
    · have ht21 := htinv_mono hv₂ hv₁ hv21
      have hg := hgrowth (tinv v₂) (htinv_mem hv₂) (tinv v₁) (htinv_mem hv₁) ht21
      rw [htinv_eq v₁ hv₁, htinv_eq v₂ hv₂] at hg
      rw [abs_of_nonneg (sub_nonneg.mpr ht21), abs_of_nonneg (sub_nonneg.mpr hv21),
        inv_mul_eq_div, le_div_iff₀' hγ]
      exact hg
  refine ⟨tinv, htinv_mem, htinv_zero, htinv_eq, htinv_lip.continuousOn, htinv_mono,
    fun u hu ↦ ?_⟩
  have hu_icc : u ∈ Icc (s 0) u₁ := Ico_subset_Icc_self hu
  have ht_icc : tinv u ∈ Icc 0 Tx := htinv_mem hu_icc
  have ht_lt : tinv u < Tx := by
    refine lt_of_le_of_ne ht_icc.2 fun hEq ↦ ?_
    have h1 := htinv_eq u hu_icc
    rw [hEq] at h1
    linarith [hu.2, hu₁.2]
  have ht_ico : tinv u ∈ Ico 0 Tx := ⟨ht_icc.1, ht_lt⟩
  have hΦ_pos : 0 < Φ (tinv u) := lt_of_lt_of_le hγ (hΦ_ge (tinv u) ht_ico)
  have hderiv_u : HasDerivWithinAt tinv (Φ (tinv u))⁻¹ (Ici u) u := by
    have hdiff_u : Ici u \ {u} = Ioi u := by ext x; simp [lt_iff_le_and_ne]
    rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_u]
    have hmem : Ioo u u₁ ∈ 𝓝[Ioi u] u := Ioo_mem_nhdsGT hu.2
    have ht_gt : ∀ v ∈ Ioo u u₁, tinv u < tinv v := fun v hv ↦ by
      by_contra hle
      push Not at hle
      have hv_icc : v ∈ Icc (s 0) u₁ := ⟨hu.1.trans hv.1.le, hv.2.le⟩
      have hsl := hs_mono.monotoneOn (htinv_mem hv_icc) ht_icc hle
      rw [htinv_eq v hv_icc, htinv_eq u hu_icc] at hsl
      linarith [hv.1]
    have ht_tendsto : Tendsto tinv (𝓝[Ioi u] u) (𝓝[Ioi (tinv u)] (tinv u)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨((htinv_lip.continuousOn.continuousWithinAt hu_icc).mono
        (fun v (hv : v ∈ Ioo u u₁) ↦ ⟨hu.1.trans hv.1.le, hv.2.le⟩)).mono_of_mem_nhdsWithin hmem,
        ?_⟩
      filter_upwards [hmem] with v hv
      exact ht_gt v hv
    have hs_slope : Tendsto (slope s (tinv u)) (𝓝[Ioi (tinv u)] (tinv u)) (𝓝 (Φ (tinv u))) := by
      have hd := hs_deriv (tinv u) ht_ico
      have hdiff_t : Ici (tinv u) \ {tinv u} = Ioi (tinv u) := by
        ext x; simp [lt_iff_le_and_ne]
      rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_t] at hd
      exact hd
    have hinv_tendsto : Tendsto (fun v ↦ (slope s (tinv u) (tinv v))⁻¹)
        (𝓝[Ioi u] u) (𝓝 (Φ (tinv u))⁻¹) :=
      (hs_slope.comp ht_tendsto).inv₀ hΦ_pos.ne'
    refine hinv_tendsto.congr' ?_
    filter_upwards [hmem] with v hv
    have hv_icc : v ∈ Icc (s 0) u₁ := ⟨hu.1.trans hv.1.le, hv.2.le⟩
    have hne_v : v - u ≠ 0 := sub_ne_zero.mpr hv.1.ne'
    have hne_t : tinv v - tinv u ≠ 0 := sub_ne_zero.mpr (ht_gt v hv).ne'
    simp only [slope_def_field, htinv_eq v hv_icc, htinv_eq u hu_icc]
    field_simp [hne_v, hne_t]
  exact ⟨hderiv_u, ht_ico⟩

/-- Clamped delayed-argument expression
$1 - \langle g'(w), F(w, \varphi(\mathrm{proj}_{[-h, 0]}(u))) \rangle$ on $\mathbb{R} \times E$,
agreeing with $1 - \langle g'(w), F(w, \varphi(u)) \rangle$ whenever $u \in [-h, 0]$. -/
private noncomputable def clampedDelayFactor
    (F : E → E → E) (g' : E → E) (h : ℝ) (φ : ℝ → E)
    (u : ℝ) (w : E) : ℝ :=
  1 - ⟪g' w, F w (φ (max (-h) (min 0 u)))⟫

omit [CompleteSpace E] [ProperSpace E] in
private lemma clampedDelayFactor_of_mem
    (F : E → E → E) (g' : E → E) {h : ℝ} (φ : ℝ → E)
    {u : ℝ} (hu : u ∈ Icc (-h) 0) (w : E) :
    clampedDelayFactor F g' h φ u w = 1 - ⟪g' w, F w (φ u)⟫ := by
  simp [clampedDelayFactor, min_eq_right hu.2, max_eq_right hu.1]

/-- Local trajectory and inverse-ODE regularity envelope around $(\varphi(0), s_0)$. -/
private structure InverseDelayEnv
    (D : Set E) (F : E → E → E) (g : E → ℝ) (g' : E → E) (h : ℝ) (φ : ℝ → E) where
  αHat : ℝ
  βTilde : ℝ
  γ : ℝ
  KG : ℝ≥0
  hαHat_pos : 0 < αHat
  hγ_pos : 0 < γ
  hG_lip : ∀ u ∈ Icc (-h) 0,
    LipschitzOnWith KG (fun w ↦ (1 - ⟪g' w, F w (φ u)⟫)⁻¹ • F w (φ u))
      {w ∈ closedBall (φ 0) βTilde | γ ≤ (|1 - ⟪g' w, F w (φ u)⟫|)}
  hsol : ∀ {T : ℝ} {x : ℝ → E}, 0 ≤ T → IsSDDSolOn D F g h φ T x →
    let b := min αHat T
    (∀ t ∈ Icc 0 b, x t ∈ closedBall (φ 0) βTilde) ∧
    (∀ t ∈ Icc 0 b, sddDelayedArg g x t ∈ Icc (-h) 0) ∧
    (∀ t ∈ Icc 0 b, γ ≤ |1 - ⟪g' (x t), F (x t) (φ (sddDelayedArg g x t))⟫|) ∧
    (∀ t ∈ Ico 0 b, HasDerivWithinAt (sddDelayedArg g x)
      (1 - ⟪g' (x t), F (x t) (φ (sddDelayedArg g x t))⟫) (Ici t) t) ∧
    (∀ t ∈ Ico 0 b,
      (0 < 1 - ⟪g' (φ 0), F (φ 0) (φ (-g (φ 0)))⟫ →
        γ ≤ 1 - ⟪g' (x t), F (x t) (φ (sddDelayedArg g x t))⟫) ∧
      (1 - ⟪g' (φ 0), F (φ 0) (φ (-g (φ 0)))⟫ < 0 →
        1 - ⟪g' (x t), F (x t) (φ (sddDelayedArg g x t))⟫ ≤ -γ))

/-- Construct the uniform `InverseDelayEnv` whenever $g(\varphi(0)) > 0$ or
$1 - \langle g'(\varphi(0)), F(\varphi(0), \varphi(-g(\varphi(0)))) \rangle < 0$. -/
private lemma exists_inverseDelayEnv
    {D : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : IsOpen D)
    (hφ_cont : ContinuousOn φ (Icc (-h) 0)) (hφ_maps : MapsTo φ (Icc (-h) 0) D)
    (hg_maps : MapsTo g D (Icc 0 h))
    (hg_grad : ∀ z ∈ D, HasGradientAt g (g' z) z)
    (hg'_lip : LocallyLipschitzOn D g')
    (hF_lip : LocallyLipschitzOn (D ×ˢ D) (Function.uncurry F))
    (hcond : ⟪g' (φ 0), F (φ 0) (φ (-g (φ 0)))⟫ ≠ 1)
    (hcase : 0 < g (φ 0) ∨ 1 - ⟪g' (φ 0), F (φ 0) (φ (-g (φ 0)))⟫ < 0) :
    Nonempty (InverseDelayEnv D F g g' h φ) := by
  have hh0 : -h ≤ 0 := neg_nonpos.mpr hh
  have hφ0_D : φ 0 ∈ D := hφ_maps ⟨hh0, le_rfl⟩
  have hD_nhds : D ∈ 𝓝 (φ 0) := hD.mem_nhds hφ0_D
  have hg_cont : ContinuousOn g D := fun z hz ↦
    (hg_grad z hz).hasFDerivAt.continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn (Function.uncurry F) (D ×ˢ D) := hF_lip.continuousOn
  have hg'_cont : ContinuousOn g' D := hg'_lip.continuousOn
  let s₀ : ℝ := -g (φ 0)
  have hg0_mem : g (φ 0) ∈ Icc 0 h := hg_maps hφ0_D
  have hs₀_mem : s₀ ∈ Icc (-h) 0 := ⟨neg_le_neg hg0_mem.2, neg_nonpos.mpr hg0_mem.1⟩
  let c₀ : ℝ := 1 - ⟪g' (φ 0), F (φ 0) (φ s₀)⟫
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp only [c₀, s₀]
    exact sub_ne_zero.mpr (Ne.symm hcond)
  let γ : ℝ := |c₀| / 2
  have hγ_pos : 0 < γ := half_pos (abs_pos.mpr hc₀_ne)
  obtain ⟨αTilde, hαT_pos, βTilde, hβT_pos, MF, hMF_pos, hB_sub, hF_bound, h_ball_lip⟩ :=
    exists_uniform_horizon_of_continuousOn hh hD_nhds hφ_cont hφ_maps hg_cont hg_maps hF_cont
  let B : Set E := closedBall (φ 0) βTilde
  let K : Set E := B ∪ φ '' Icc (-h) 0
  have hB_comp : IsCompact B := isCompact_closedBall (φ 0) βTilde
  have hK_comp : IsCompact K := hB_comp.union (isCompact_Icc.image_of_continuousOn hφ_cont)
  have hK_sub : K ⊆ D := union_subset hB_sub (image_subset_iff.mpr hφ_maps)
  have hφ0_B : φ 0 ∈ B := mem_closedBall_self hβT_pos.le
  obtain ⟨LF, hLF_lip⟩ := (hF_lip.mono (prod_mono hK_sub hK_sub)).exists_lipschitzOnWith_of_compact
    (hK_comp.prod hK_comp)
  obtain ⟨Lg', hLg'_lip⟩ := (hg'_lip.mono hB_sub).exists_lipschitzOnWith_of_compact hB_comp
  obtain ⟨pg, _, hpg⟩ := hB_comp.exists_isMaxOn ⟨φ 0, hφ0_B⟩ (hg'_cont.norm.mono hB_sub)
  let Mg' : ℝ := max ‖g' pg‖ 1
  have hMg'_pos : 0 < Mg' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg'_bound : ∀ z ∈ B, ‖g' z‖ ≤ Mg' := fun z hz ↦ le_trans (hpg hz) (le_max_left _ _)
  have hclamp_maps : ∀ u : ℝ, max (-h) (min 0 u) ∈ Icc (-h) 0 := fun u ↦
    ⟨le_max_left _ _, max_le hh0 (min_le_left _ _)⟩
  have hclamp_cont : Continuous (fun u : ℝ ↦ max (-h) (min 0 u)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hΨ_cont : ContinuousOn (fun p : ℝ × E ↦ clampedDelayFactor F g' h φ p.1 p.2)
      (univ ×ˢ B) := by
    have h1 : ContinuousOn (fun p : ℝ × E ↦ g' p.2) (univ ×ˢ B) :=
      (hg'_cont.mono hB_sub).comp continuousOn_snd (fun _ hp ↦ hp.2)
    have h2 : ContinuousOn (fun p : ℝ × E ↦ φ (max (-h) (min 0 p.1))) (univ ×ˢ B) :=
      hφ_cont.comp (hclamp_cont.comp continuous_fst).continuousOn (fun p _ ↦ hclamp_maps p.1)
    have h3 : ContinuousOn (fun p : ℝ × E ↦ F p.2 (φ (max (-h) (min 0 p.1)))) (univ ×ˢ B) :=
      (hF_cont.mono (prod_mono hK_sub hK_sub)).comp (continuousOn_snd.prodMk h2)
        (fun p hp ↦ ⟨Or.inl hp.2, Or.inr ⟨_, hclamp_maps p.1, rfl⟩⟩)
    exact continuousOn_const.sub (h1.inner h3)
  have hΨ_at : clampedDelayFactor F g' h φ s₀ (φ 0) = c₀ :=
    clampedDelayFactor_of_mem F g' φ hs₀_mem (φ 0)
  have hcwa : ContinuousWithinAt (fun p : ℝ × E ↦ |clampedDelayFactor F g' h φ p.1 p.2|)
      (univ ×ˢ B) (s₀, φ 0) := (hΨ_cont (s₀, φ 0) ⟨trivial, hφ0_B⟩).norm
  have hev : ∀ᶠ p in 𝓝[univ ×ˢ B] (s₀, φ 0),
      γ < |clampedDelayFactor F g' h φ p.1 p.2| :=
    hcwa.eventually (Ioi_mem_nhds (by
      dsimp only; rw [hΨ_at]; dsimp only [γ]; linarith [abs_pos.mpr hc₀_ne]))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let Ls : ℝ := 1 + Mg' * MF
  have hLs_pos : 0 < Ls := by positivity
  let α_pos_guard : ℝ := if 0 < g (φ 0) then g (φ 0) / (2 * Ls) else 1
  have hα_guard_pos : 0 < α_pos_guard := by
    dsimp only [α_pos_guard]
    split_ifs with hg0
    · positivity
    · exact zero_lt_one
  let αHat : ℝ := min αTilde (min (δ / (2 * MF)) (min (δ / (2 * Ls)) α_pos_guard))
  have hαHat_pos : 0 < αHat :=
    lt_min hαT_pos (lt_min (by positivity) (lt_min (by positivity) hα_guard_pos))
  let denom : ℝ → E → ℝ := fun u w ↦ 1 - ⟪g' w, F w (φ u)⟫
  let G : ℝ → E → E := fun u w ↦ (denom u w)⁻¹ • F w (φ u)
  let S : ℝ → Set E := fun u ↦ {w ∈ B | γ ≤ (|denom u w|)}
  let KG : ℝ≥0 := Real.toNNReal (γ⁻¹ * LF + (Lg' * MF + Mg' * LF) * MF / γ ^ 2)
  have hG_lip : ∀ u ∈ Icc (-h) 0, LipschitzOnWith KG (G u) (S u) := by
    intro u hu
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro w₁ hw₁ w₂ hw₂
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    have hφu_K : φ u ∈ K := Or.inr ⟨u, hu, rfl⟩
    have hw₁_K : w₁ ∈ K := Or.inl hw₁.1
    have hw₂_K : w₂ ∈ K := Or.inl hw₂.1
    have hF₁_bound : ‖F w₁ (φ u)‖ ≤ MF := hF_bound w₁ hw₁_K (φ u) hφu_K
    have hF₂_bound : ‖F w₂ (φ u)‖ ≤ MF := hF_bound w₂ hw₂_K (φ u) hφu_K
    have hF_diff : ‖F w₁ (φ u) - F w₂ (φ u)‖ ≤ LF * ‖w₁ - w₂‖ := by
      have hd := hLF_lip.dist_le_mul (w₁, φ u) ⟨hw₁_K, hφu_K⟩ (w₂, φ u) ⟨hw₂_K, hφu_K⟩
      simpa [Prod.dist_eq, dist_eq_norm] using hd
    have hg'_diff : ‖g' w₂ - g' w₁‖ ≤ Lg' * ‖w₁ - w₂‖ := by
      have hd := hLg'_lip.dist_le_mul w₂ hw₂.1 w₁ hw₁.1
      simpa [dist_eq_norm, norm_sub_rev] using hd
    have hdenom_diff : |denom u w₂ - denom u w₁| ≤ (Lg' * MF + Mg' * LF) * ‖w₁ - w₂‖ := by
      have heq : denom u w₂ - denom u w₁ =
          ⟪g' w₁ - g' w₂, F w₁ (φ u)⟫ + ⟪g' w₂, F w₁ (φ u) - F w₂ (φ u)⟫ := by
        simp only [denom, inner_sub_left, inner_sub_right]
        ring
      rw [heq]
      calc
        |⟪g' w₁ - g' w₂, F w₁ (φ u)⟫ + ⟪g' w₂, F w₁ (φ u) - F w₂ (φ u)⟫|
          ≤ |⟪g' w₁ - g' w₂, F w₁ (φ u)⟫| + |⟪g' w₂, F w₁ (φ u) - F w₂ (φ u)⟫| := abs_add_le _ _
        _ ≤ ‖g' w₁ - g' w₂‖ * ‖F w₁ (φ u)‖ + ‖g' w₂‖ * ‖F w₁ (φ u) - F w₂ (φ u)‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ (Lg' * ‖w₁ - w₂‖) * MF + Mg' * (LF * ‖w₁ - w₂‖) := by
            rw [norm_sub_rev]
            exact add_le_add (mul_le_mul hg'_diff hF₁_bound (norm_nonneg _) (by positivity))
              (mul_le_mul (hg'_bound w₂ hw₂.1) hF_diff (norm_nonneg _) hMg'_pos.le)
        _ = (Lg' * MF + Mg' * LF) * ‖w₁ - w₂‖ := by ring
    have hd₁_pos : 0 < |denom u w₁| := lt_of_lt_of_le hγ_pos hw₁.2
    have hd₂_pos : 0 < |denom u w₂| := lt_of_lt_of_le hγ_pos hw₂.2
    have hd₁_ne : denom u w₁ ≠ 0 := abs_pos.mp hd₁_pos
    have hd₂_ne : denom u w₂ ≠ 0 := abs_pos.mp hd₂_pos
    have hinv₁_le : |(denom u w₁)⁻¹| ≤ γ⁻¹ := by
      rw [abs_inv]
      exact inv_anti₀ hγ_pos hw₁.2
    have hinv_diff : |(denom u w₁)⁻¹ - (denom u w₂)⁻¹| ≤
        (Lg' * MF + Mg' * LF) / γ ^ 2 * ‖w₁ - w₂‖ := by
      have hsub : (denom u w₁)⁻¹ - (denom u w₂)⁻¹ =
          (denom u w₂ - denom u w₁) / (denom u w₁ * denom u w₂) := by
        field_simp [hd₁_ne, hd₂_ne]
      rw [hsub, abs_div, abs_mul]
      have hprod_ge : γ ^ 2 ≤ |denom u w₁| * |denom u w₂| := by
        rw [sq]
        exact mul_le_mul hw₁.2 hw₂.2 hγ_pos.le (le_trans hγ_pos.le hw₁.2)
      calc
        |denom u w₂ - denom u w₁| / (|denom u w₁| * |denom u w₂|)
          ≤ ((Lg' * MF + Mg' * LF) * ‖w₁ - w₂‖) / γ ^ 2 :=
            div_le_div₀ (by positivity) hdenom_diff (sq_pos_of_pos hγ_pos) hprod_ge
        _ = (Lg' * MF + Mg' * LF) / γ ^ 2 * ‖w₁ - w₂‖ := by ring
    have hG_split : G u w₁ - G u w₂ =
        (denom u w₁)⁻¹ • (F w₁ (φ u) - F w₂ (φ u)) +
          ((denom u w₁)⁻¹ - (denom u w₂)⁻¹) • F w₂ (φ u) := by
      simp only [G, smul_sub, sub_smul]
      abel
    rw [hG_split]
    calc
      ‖(denom u w₁)⁻¹ • (F w₁ (φ u) - F w₂ (φ u)) +
          ((denom u w₁)⁻¹ - (denom u w₂)⁻¹) • F w₂ (φ u)‖
        ≤ ‖(denom u w₁)⁻¹ • (F w₁ (φ u) - F w₂ (φ u))‖ +
            ‖((denom u w₁)⁻¹ - (denom u w₂)⁻¹) • F w₂ (φ u)‖ := norm_add_le _ _
      _ = |(denom u w₁)⁻¹| * ‖F w₁ (φ u) - F w₂ (φ u)‖ +
            |(denom u w₁)⁻¹ - (denom u w₂)⁻¹| * ‖F w₂ (φ u)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ γ⁻¹ * (LF * ‖w₁ - w₂‖) +
            ((Lg' * MF + Mg' * LF) / γ ^ 2 * ‖w₁ - w₂‖) * MF :=
            add_le_add (mul_le_mul hinv₁_le hF_diff (norm_nonneg _) (inv_nonneg.mpr hγ_pos.le))
              (mul_le_mul hinv_diff hF₂_bound (norm_nonneg _) (by positivity))
      _ = (γ⁻¹ * LF + (Lg' * MF + Mg' * LF) * MF / γ ^ 2) * ‖w₁ - w₂‖ := by ring
  refine ⟨⟨αHat, βTilde, γ, KG, hαHat_pos, hγ_pos, hG_lip, ?_⟩⟩
  intro T x hT hx b
  have hb_le_αT : b ≤ αTilde := (min_le_left αHat T).trans (min_le_left _ _)
  have hb_le_T : b ≤ T := min_le_right αHat T
  obtain ⟨hball_all, hlip_all⟩ := h_ball_lip hT hx
  have hball_b : ∀ t ∈ Icc 0 b, x t ∈ B := fun t ht ↦
    hball_all t ⟨ht.1, le_min (ht.2.trans hb_le_T) (ht.2.trans hb_le_αT)⟩
  have hlip_b : ∀ t ∈ Icc 0 b, ‖x t - φ 0‖ ≤ MF * t := fun t ht ↦ by
    have h1 := hlip_all t ⟨ht.1, le_min (ht.2.trans hb_le_T) (ht.2.trans hb_le_αT)⟩
      0 ⟨le_rfl, le_min hT hαT_pos.le⟩
    rw [hx.apply_zero hh, sub_zero, abs_of_nonneg ht.1] at h1
    exact h1
  have hs_dist : ∀ t ∈ Icc 0 b, |sddDelayedArg g x t - s₀| ≤ Ls * t := by
    have hg_lip_B : LipschitzOnWith (Real.toNNReal Mg') g B :=
      (convex_closedBall (φ 0) βTilde).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun z hz ↦ (hg_grad z (hB_sub hz)).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz ↦ NNReal.le_toNNReal_of_coe_le (by
          rw [coe_nnNorm, LinearIsometryEquiv.norm_map]; exact hg'_bound z hz))
    intro t ht
    have hg_lip_seg : |g (x t) - g (φ 0)| ≤ Mg' * ‖x t - φ 0‖ := by
      have hd := hg_lip_B.dist_le_mul (x t) (hball_b t ht) (φ 0) hφ0_B
      rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal Mg' hMg'_pos.le] at hd
    have heq : sddDelayedArg g x t - s₀ = t - (g (x t) - g (φ 0)) := by
      simp only [sddDelayedArg_apply, s₀]; ring
    rw [heq]
    calc
      |t - (g (x t) - g (φ 0))| ≤ |t| + |g (x t) - g (φ 0)| := abs_sub _ _
      _ ≤ t + Mg' * (MF * t) := by
          rw [abs_of_nonneg ht.1]
          exact add_le_add le_rfl (hg_lip_seg.trans (mul_le_mul_of_nonneg_left (hlip_b t ht)
            hMg'_pos.le))
      _ = Ls * t := by simp only [Ls]; ring
  have hγ_clamp : ∀ t ∈ Icc 0 b,
      γ ≤ |clampedDelayFactor F g' h φ (sddDelayedArg g x t) (x t)| := by
    intro t ht
    have h1 : ‖x t - φ 0‖ < δ := by
      have ht_le : t ≤ δ / (2 * MF) :=
        ht.2.trans ((min_le_left αHat T).trans ((min_le_right _ _).trans (min_le_left _ _)))
      calc
        ‖x t - φ 0‖ ≤ MF * t := hlip_b t ht
        _ ≤ MF * (δ / (2 * MF)) := mul_le_mul_of_nonneg_left ht_le hMF_pos.le
        _ = δ / 2 := by field_simp [hMF_pos.ne']
        _ < δ := half_lt_self hδ_pos
    have h2 : dist (sddDelayedArg g x t) s₀ < δ := by
      rw [Real.dist_eq]
      have ht_le : t ≤ δ / (2 * Ls) :=
        ht.2.trans ((min_le_left αHat T).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      calc
        |sddDelayedArg g x t - s₀| ≤ Ls * t := hs_dist t ht
        _ ≤ Ls * (δ / (2 * Ls)) := mul_le_mul_of_nonneg_left ht_le hLs_pos.le
        _ = δ / 2 := by field_simp [hLs_pos.ne']
        _ < δ := half_lt_self hδ_pos
    have hmem_ball : (sddDelayedArg g x t, x t) ∈ ball (s₀, φ 0) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨h2, by rwa [dist_eq_norm]⟩
    exact (hδ_sub ⟨hmem_ball, ⟨trivial, hball_b t ht⟩⟩).le
  have hs_cont_b : ContinuousOn (sddDelayedArg g x) (Icc 0 b) :=
    continuousOn_sddDelayedArg (hx.continuousOn.mono (Icc_subset_Icc hh0 hb_le_T)) hg_cont
      (hx.mapsTo_domain.mono (Icc_subset_Icc hh0 hb_le_T) Subset.rfl)
  have hΨ_cont_t : ContinuousOn
      (fun t ↦ clampedDelayFactor F g' h φ (sddDelayedArg g x t) (x t)) (Icc 0 b) :=
    hΨ_cont.comp (hs_cont_b.prodMk (hx.continuousOn.mono (Icc_subset_Icc hh0 hb_le_T)))
      (fun t ht ↦ ⟨trivial, hball_b t ht⟩)
  have hΨ_sign : ∀ t ∈ Icc 0 b,
      (0 < c₀ → γ ≤ clampedDelayFactor F g' h φ (sddDelayedArg g x t) (x t)) ∧
      (c₀ < 0 → clampedDelayFactor F g' h φ (sddDelayedArg g x t) (x t) ≤ -γ) := by
    intro t ht
    have habs := hγ_clamp t ht
    have h0 : clampedDelayFactor F g' h φ (sddDelayedArg g x 0) (x 0) = c₀ := by
      rw [hx.apply_zero hh, hx.delayedArg_zero hh]
      exact clampedDelayFactor_of_mem F g' φ hs₀_mem (φ 0)
    refine ⟨fun hc0 ↦ ?_, fun hc0 ↦ ?_⟩
    · by_contra hlt
      push Not at hlt
      have hle : clampedDelayFactor F g' h φ (sddDelayedArg g x t) (x t) ≤ -γ := by
        rcases le_or_gt 0 (clampedDelayFactor F g' h φ (sddDelayedArg g x t) (x t)) with hnn | hng
        · rw [abs_of_nonneg hnn] at habs; linarith
        · rw [abs_of_neg hng] at habs; linarith
      have hmem0 : (0 : ℝ) ∈ Icc (clampedDelayFactor F g' h φ (sddDelayedArg g x t) (x t))
          (clampedDelayFactor F g' h φ (sddDelayedArg g x 0) (x 0)) :=
        ⟨by linarith, by rw [h0]; linarith⟩
      obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc' ht.1
        (hΨ_cont_t.mono (Icc_subset_Icc_right ht.2)) hmem0
      dsimp only at hτ0
      have habsτ := hγ_clamp τ ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [hτ0, abs_zero] at habsτ
      linarith
    · by_contra hgt
      push Not at hgt
      have hge : γ ≤ clampedDelayFactor F g' h φ (sddDelayedArg g x t) (x t) := by
        rcases le_or_gt 0 (clampedDelayFactor F g' h φ (sddDelayedArg g x t) (x t)) with hnn | hng
        · rw [abs_of_nonneg hnn] at habs; linarith
        · rw [abs_of_neg hng] at habs; linarith
      have hmem0 : (0 : ℝ) ∈ Icc (clampedDelayFactor F g' h φ (sddDelayedArg g x 0) (x 0))
          (clampedDelayFactor F g' h φ (sddDelayedArg g x t) (x t)) :=
        ⟨by rw [h0]; linarith, by linarith⟩
      obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc ht.1
        (hΨ_cont_t.mono (Icc_subset_Icc_right ht.2)) hmem0
      dsimp only at hτ0
      have habsτ := hγ_clamp τ ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [hτ0, abs_zero] at habsτ
      linarith
  have hs_nonpos : ∀ t ∈ Icc 0 b, sddDelayedArg g x t ≤ 0 := by
    rcases lt_trichotomy c₀ 0 with hc0_neg | hc0_zero | hc0_pos
    · refine nonpos_of_deriv_right_neg_when_nonpos
        (Φ := fun t ↦ denom (sddDelayedArg g x t) (x t)) hs_cont_b
        (by rw [hx.delayedArg_zero hh]; exact hs₀_mem.2) hγ_pos fun t ht hle ↦ ?_
      have hs_mem : sddDelayedArg g x t ∈ Icc (-h) 0 :=
        ⟨(hx.mapsTo_delayedArg ⟨ht.1, ht.2.le.trans hb_le_T⟩).1, hle⟩
      have hclamp_eq : clampedDelayFactor F g' h φ (sddDelayedArg g x t) (x t) =
          denom (sddDelayedArg g x t) (x t) :=
        clampedDelayFactor_of_mem F g' φ hs_mem (x t)
      exact ⟨hx.hasDerivWithinAt_delayedArg_Ici_of_nonpos hg_grad
        ⟨ht.1, ht.2.trans_le hb_le_T⟩ hh hle,
        by rw [← hclamp_eq]; exact (hΨ_sign t (Ico_subset_Icc_self ht)).2 hc0_neg⟩
    · exact absurd hc0_zero hc₀_ne
    · have hg0_pos : 0 < g (φ 0) := hcase.resolve_right (not_lt.mpr hc0_pos.le)
      intro t ht
      have ht_le : t ≤ g (φ 0) / (2 * Ls) := by
        have h1 : b ≤ α_pos_guard :=
          (min_le_left αHat T).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _)))
        have h2 : α_pos_guard = g (φ 0) / (2 * Ls) := by simp [α_pos_guard, hg0_pos]
        linarith [ht.2]
      have hsd := hs_dist t ht
      rw [abs_le] at hsd
      have hmul : Ls * t ≤ g (φ 0) / 2 := by
        calc
          Ls * t ≤ Ls * (g (φ 0) / (2 * Ls)) := mul_le_mul_of_nonneg_left ht_le hLs_pos.le
          _ = g (φ 0) / 2 := by field_simp [hLs_pos.ne']
      simp only [s₀] at hsd
      linarith [hsd.2]
  have hs_mem_b : ∀ t ∈ Icc 0 b, sddDelayedArg g x t ∈ Icc (-h) 0 := fun t ht ↦
    ⟨(hx.mapsTo_delayedArg ⟨ht.1, ht.2.trans hb_le_T⟩).1, hs_nonpos t ht⟩
  refine ⟨hball_b, hs_mem_b, fun t ht ↦ ?_, fun t ht ↦
    hx.hasDerivWithinAt_delayedArg_Ici_of_nonpos hg_grad
      ⟨ht.1, ht.2.trans_le hb_le_T⟩ hh (hs_nonpos t (Ico_subset_Icc_self ht)),
    fun t ht ↦ ?_⟩
  · have hclamp_eq := clampedDelayFactor_of_mem F g' φ (hs_mem_b t ht) (x t)
    rw [← hclamp_eq]
    exact hγ_clamp t ht
  · have hclamp_eq := clampedDelayFactor_of_mem F g' φ (hs_mem_b t (Ico_subset_Icc_self ht)) (x t)
    rw [← hclamp_eq]
    exact hΨ_sign t (Ico_subset_Icc_self ht)

omit [CompleteSpace E] [ProperSpace E] in
/-- Positive-horizon agreement via the inverse-delay ODE $dw/ds = F(w, \varphi(s)) [1 - \langle
g'(w), F(w, \varphi(s)) \rangle]^{-1}$ given an `InverseDelayEnv`. -/
private lemma exists_pos_agree_of_env
    {D : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hg_cont : ContinuousOn g D)
    (hcond : ⟪g' (φ 0), F (φ 0) (φ (-g (φ 0)))⟫ ≠ 1)
    (env : InverseDelayEnv D F g g' h φ)
    {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hx₁ : IsSDDSolOn D F g h φ T₁ x₁) (hx₂ : IsSDDSolOn D F g h φ T₂ x₂) :
    ∃ b' > 0, b' ≤ min T₁ T₂ ∧ EqOn x₁ x₂ (Icc 0 b') := by
  have hh0 : -h ≤ 0 := neg_nonpos.mpr hh
  let s₀ : ℝ := -g (φ 0)
  let c₀ : ℝ := 1 - ⟪g' (φ 0), F (φ 0) (φ s₀)⟫
  have hc₀_ne : c₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hcond)
  let denom : ℝ → E → ℝ := fun u w ↦ 1 - ⟪g' w, F w (φ u)⟫
  let G : ℝ → E → E := fun u w ↦ (denom u w)⁻¹ • F w (φ u)
  let b : ℝ := min env.αHat (min T₁ T₂)
  have hb_pos : 0 < b := lt_min env.hαHat_pos (lt_min hT₁ hT₂)
  have hb_le_T₁ : b ≤ T₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hb_le_T₂ : b ≤ T₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hb_le_b₁ : b ≤ min env.αHat T₁ := le_min (min_le_left _ _) hb_le_T₁
  have hb_le_b₂ : b ≤ min env.αHat T₂ := le_min (min_le_left _ _) hb_le_T₂
  obtain ⟨hB₁, hs₁_mem, _, hs₁_deriv, hs₁_sign⟩ := env.hsol hT₁.le hx₁
  obtain ⟨hB₂, hs₂_mem, _, hs₂_deriv, hs₂_sign⟩ := env.hsol hT₂.le hx₂
  let s₁ : ℝ → ℝ := sddDelayedArg g x₁
  let s₂ : ℝ → ℝ := sddDelayedArg g x₂
  have hs₁_cont : ContinuousOn s₁ (Icc 0 b) :=
    continuousOn_sddDelayedArg (hx₁.continuousOn.mono (Icc_subset_Icc hh0 hb_le_T₁)) hg_cont
      (hx₁.mapsTo_domain.mono (Icc_subset_Icc hh0 hb_le_T₁) Subset.rfl)
  have hs₂_cont : ContinuousOn s₂ (Icc 0 b) :=
    continuousOn_sddDelayedArg (hx₂.continuousOn.mono (Icc_subset_Icc hh0 hb_le_T₂)) hg_cont
      (hx₂.mapsTo_domain.mono (Icc_subset_Icc hh0 hb_le_T₂) Subset.rfl)
  have hs₁_zero : s₁ 0 = s₀ := hx₁.delayedArg_zero hh
  have hs₂_zero : s₂ 0 = s₀ := hx₂.delayedArg_zero hh
  have hs₀_mem : s₀ ∈ Icc (-h) 0 := by
    rw [← hs₁_zero]
    exact hs₁_mem 0 ⟨le_rfl, hb_pos.le.trans hb_le_b₁⟩
  rcases lt_trichotomy c₀ 0 with hc0_neg | hc0_zero | hc0_pos
  · have hΦ₁_le : ∀ t ∈ Ico 0 b, denom (s₁ t) (x₁ t) ≤ -env.γ := fun t ht ↦
      (hs₁_sign t ⟨ht.1, ht.2.trans_le hb_le_b₁⟩).2 hc0_neg
    have hΦ₂_le : ∀ t ∈ Ico 0 b, denom (s₂ t) (x₂ t) ≤ -env.γ := fun t ht ↦
      (hs₂_sign t ⟨ht.1, ht.2.trans_le hb_le_b₂⟩).2 hc0_neg
    have hanti₁ := (strictAntiOn_delayedArg_of_deriv_le hs₁_cont
      (fun t ht ↦ hs₁_deriv t ⟨ht.1, ht.2.trans_le hb_le_b₁⟩) env.hγ_pos hΦ₁_le).2
    have hanti₂ := (strictAntiOn_delayedArg_of_deriv_le hs₂_cont
      (fun t ht ↦ hs₂_deriv t ⟨ht.1, ht.2.trans_le hb_le_b₂⟩) env.hγ_pos hΦ₂_le).2
    have hs₁_lt_s₀ : s₁ b < s₀ := by
      rw [← hs₁_zero]; exact hanti₁ ⟨le_rfl, hb_pos.le⟩ ⟨hb_pos.le, le_rfl⟩ hb_pos
    have hs₂_lt_s₀ : s₂ b < s₀ := by
      rw [← hs₂_zero]; exact hanti₂ ⟨le_rfl, hb_pos.le⟩ ⟨hb_pos.le, le_rfl⟩ hb_pos
    let u₁ : ℝ := max (s₁ b) (s₂ b)
    have hu₁_lt : u₁ < s₀ := max_lt hs₁_lt_s₀ hs₂_lt_s₀
    have hu₁_icc : Icc u₁ s₀ ⊆ Icc (-h) 0 :=
      Icc_subset_Icc ((hs₁_mem b ⟨hb_pos.le, hb_le_b₁⟩).1.trans (le_max_left _ _)) hs₀_mem.2
    obtain ⟨t₁_pos, ht₁p_mem, ht₁p_zero, ht₁p_eq, ht₁p_cont, ht₁p_mono, ht₁p_deriv⟩ :=
      exists_rightInverse_of_deriv_ge (s := fun t ↦ -s₁ t) (Φ := fun t ↦ -denom (s₁ t) (x₁ t))
        hb_pos hs₁_cont.neg (fun t ht ↦ (hs₁_deriv t ⟨ht.1, ht.2.trans_le hb_le_b₁⟩).neg)
        env.hγ_pos (fun t ht ↦ by linarith [hΦ₁_le t ht])
        (u₁ := -u₁) ⟨by simp only [hs₁_zero]; linarith, neg_le_neg (le_max_left _ _)⟩
    obtain ⟨t₂_pos, ht₂p_mem, ht₂p_zero, ht₂p_eq, ht₂p_cont, ht₂p_mono, ht₂p_deriv⟩ :=
      exists_rightInverse_of_deriv_ge (s := fun t ↦ -s₂ t) (Φ := fun t ↦ -denom (s₂ t) (x₂ t))
        hb_pos hs₂_cont.neg (fun t ht ↦ (hs₂_deriv t ⟨ht.1, ht.2.trans_le hb_le_b₂⟩).neg)
        env.hγ_pos (fun t ht ↦ by linarith [hΦ₂_le t ht])
        (u₁ := -u₁) ⟨by simp only [hs₂_zero]; linarith, neg_le_neg (le_max_right _ _)⟩
    let t₁ : ℝ → ℝ := fun u ↦ t₁_pos (-u)
    let t₂ : ℝ → ℝ := fun u ↦ t₂_pos (-u)
    let w₁ : ℝ → E := fun u ↦ x₁ (t₁ u)
    let w₂ : ℝ → E := fun u ↦ x₂ (t₂ u)
    have hneg_maps : MapsTo (fun u : ℝ ↦ -u) (Icc u₁ s₀) (Icc (-s₁ 0) (-u₁)) := fun u hu ↦ by
      rw [hs₁_zero]; exact ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩
    have hneg_maps₂ : MapsTo (fun u : ℝ ↦ -u) (Icc u₁ s₀) (Icc (-s₂ 0) (-u₁)) := fun u hu ↦ by
      rw [hs₂_zero]; exact ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩
    have ht₁_mem : MapsTo t₁ (Icc u₁ s₀) (Icc 0 b) := fun u hu ↦ ht₁p_mem (hneg_maps hu)
    have ht₂_mem : MapsTo t₂ (Icc u₁ s₀) (Icc 0 b) := fun u hu ↦ ht₂p_mem (hneg_maps₂ hu)
    have ht₁_eq : ∀ u ∈ Icc u₁ s₀, s₁ (t₁ u) = u := fun u hu ↦ by
      have h1 := ht₁p_eq (-u) (hneg_maps hu); simp only [t₁]; linarith
    have ht₂_eq : ∀ u ∈ Icc u₁ s₀, s₂ (t₂ u) = u := fun u hu ↦ by
      have h1 := ht₂p_eq (-u) (hneg_maps₂ hu); simp only [t₂]; linarith
    have hw₁_cont : ContinuousOn w₁ (Icc u₁ s₀) :=
      (hx₁.continuousOn.mono (Icc_subset_Icc hh0 hb_le_T₁)).comp
        (ht₁p_cont.comp continuousOn_neg hneg_maps) ht₁_mem
    have hw₂_cont : ContinuousOn w₂ (Icc u₁ s₀) :=
      (hx₂.continuousOn.mono (Icc_subset_Icc hh0 hb_le_T₂)).comp
        (ht₂p_cont.comp continuousOn_neg hneg_maps₂) ht₂_mem
    have hw₁_deriv : ∀ u ∈ Ioc u₁ s₀, HasDerivWithinAt w₁ (G u (w₁ u)) (Iic u) u := by
      intro u hu
      have hnu : -u ∈ Ico (-s₁ 0) (-u₁) := by
        rw [hs₁_zero]; exact ⟨neg_le_neg hu.2, neg_lt_neg hu.1⟩
      obtain ⟨hdtp, ht_ico⟩ := ht₁p_deriv (-u) hnu
      have hdt_left : HasDerivWithinAt t₁ (denom u (w₁ u))⁻¹ (Iic u) u := by
        have hcomp := hdtp.comp u (hasDerivAt_neg u).hasDerivWithinAt
          (fun (v : ℝ) (hv : v ∈ Iic u) ↦ mem_Ici.mpr (neg_le_neg hv))
        have hden_eq : denom (s₁ (t₁ u)) (x₁ (t₁ u)) = denom u (w₁ u) := by
          rw [ht₁_eq u (Ioc_subset_Icc_self hu)]
        have hval : (-denom (s₁ (t₁ u)) (x₁ (t₁ u)))⁻¹ * (-1) = (denom u (w₁ u))⁻¹ := by
          simp [hden_eq]
        rwa [hval] at hcomp
      have hdx : HasDerivWithinAt x₁ (F (w₁ u) (φ u)) (Ici (t₁ u)) (t₁ u) := by
        have hd0 := hx₁.hasDerivWithinAt_Ici (t₁ u) ⟨ht_ico.1, ht_ico.2.trans_le hb_le_T₁⟩
        have hdel : sddDelayedArg g x₁ (t₁ u) = u := ht₁_eq u (Ioc_subset_Icc_self hu)
        rw [hdel, hx₁.eqOn_history (hu₁_icc (Ioc_subset_Icc_self hu))] at hd0
        exact hd0
      have hmaps_ioc : MapsTo t₁ (Ioc u₁ u) (Ici (t₁ u)) := fun v hv ↦
        ht₁p_mono (hneg_maps (Ioc_subset_Icc_self hu))
          (hneg_maps ⟨hv.1.le, hv.2.trans hu.2⟩) (neg_le_neg hv.2)
      exact (hdx.scomp u (hdt_left.mono Ioc_subset_Iic_self) hmaps_ioc).mono_of_mem_nhdsWithin
        (Ioc_mem_nhdsLE hu.1)
    have hw₂_deriv : ∀ u ∈ Ioc u₁ s₀, HasDerivWithinAt w₂ (G u (w₂ u)) (Iic u) u := by
      intro u hu
      have hnu : -u ∈ Ico (-s₂ 0) (-u₁) := by
        rw [hs₂_zero]; exact ⟨neg_le_neg hu.2, neg_lt_neg hu.1⟩
      obtain ⟨hdtp, ht_ico⟩ := ht₂p_deriv (-u) hnu
      have hdt_left : HasDerivWithinAt t₂ (denom u (w₂ u))⁻¹ (Iic u) u := by
        have hcomp := hdtp.comp u (hasDerivAt_neg u).hasDerivWithinAt
          (fun (v : ℝ) (hv : v ∈ Iic u) ↦ mem_Ici.mpr (neg_le_neg hv))
        have hden_eq : denom (s₂ (t₂ u)) (x₂ (t₂ u)) = denom u (w₂ u) := by
          rw [ht₂_eq u (Ioc_subset_Icc_self hu)]
        have hval : (-denom (s₂ (t₂ u)) (x₂ (t₂ u)))⁻¹ * (-1) = (denom u (w₂ u))⁻¹ := by
          simp [hden_eq]
        rwa [hval] at hcomp
      have hdx : HasDerivWithinAt x₂ (F (w₂ u) (φ u)) (Ici (t₂ u)) (t₂ u) := by
        have hd0 := hx₂.hasDerivWithinAt_Ici (t₂ u) ⟨ht_ico.1, ht_ico.2.trans_le hb_le_T₂⟩
        have hdel : sddDelayedArg g x₂ (t₂ u) = u := ht₂_eq u (Ioc_subset_Icc_self hu)
        rw [hdel, hx₂.eqOn_history (hu₁_icc (Ioc_subset_Icc_self hu))] at hd0
        exact hd0
      have hmaps_ioc : MapsTo t₂ (Ioc u₁ u) (Ici (t₂ u)) := fun v hv ↦
        ht₂p_mono (hneg_maps₂ (Ioc_subset_Icc_self hu))
          (hneg_maps₂ ⟨hv.1.le, hv.2.trans hu.2⟩) (neg_le_neg hv.2)
      exact (hdx.scomp u (hdt_left.mono Ioc_subset_Iic_self) hmaps_ioc).mono_of_mem_nhdsWithin
        (Ioc_mem_nhdsLE hu.1)
    have hw₁_S : ∀ u ∈ Ioc u₁ s₀,
        w₁ u ∈ {w ∈ closedBall (φ 0) env.βTilde | env.γ ≤ (|denom u w|)} := by
      intro u hu
      have hnu : -u ∈ Ico (-s₁ 0) (-u₁) := by
        rw [hs₁_zero]; exact ⟨neg_le_neg hu.2, neg_lt_neg hu.1⟩
      have ht_ico := (ht₁p_deriv (-u) hnu).2
      refine ⟨hB₁ (t₁ u) ⟨ht_ico.1, ht_ico.2.le.trans hb_le_b₁⟩, ?_⟩
      have hle := hΦ₁_le (t₁ u) ht_ico
      rw [ht₁_eq u (Ioc_subset_Icc_self hu)] at hle
      rw [abs_of_neg (by linarith [env.hγ_pos])]; linarith
    have hw₂_S : ∀ u ∈ Ioc u₁ s₀,
        w₂ u ∈ {w ∈ closedBall (φ 0) env.βTilde | env.γ ≤ (|denom u w|)} := by
      intro u hu
      have hnu : -u ∈ Ico (-s₂ 0) (-u₁) := by
        rw [hs₂_zero]; exact ⟨neg_le_neg hu.2, neg_lt_neg hu.1⟩
      have ht_ico := (ht₂p_deriv (-u) hnu).2
      refine ⟨hB₂ (t₂ u) ⟨ht_ico.1, ht_ico.2.le.trans hb_le_b₂⟩, ?_⟩
      have hle := hΦ₂_le (t₂ u) ht_ico
      rw [ht₂_eq u (Ioc_subset_Icc_self hu)] at hle
      rw [abs_of_neg (by linarith [env.hγ_pos])]; linarith
    have hw_at_s₀ : w₁ s₀ = w₂ s₀ := by
      have ht₁0 : t₁ s₀ = 0 := by dsimp [t₁]; rw [← hs₁_zero]; exact ht₁p_zero
      have ht₂0 : t₂ s₀ = 0 := by dsimp [t₂]; rw [← hs₂_zero]; exact ht₂p_zero
      simp only [w₁, w₂, ht₁0, ht₂0, hx₁.apply_zero hh, hx₂.apply_zero hh]
    have hw_eq : EqOn w₁ w₂ (Icc u₁ s₀) := ODE_solution_unique_of_mem_Icc_left
      (fun u hu ↦ env.hG_lip u (hu₁_icc (Ioc_subset_Icc_self hu)))
      hw₁_cont hw₁_deriv hw₁_S hw₂_cont hw₂_deriv hw₂_S hw_at_s₀
    have ht_eq : EqOn t₁ t₂ (Icc u₁ s₀) := by
      intro u hu
      have h1 : t₁ u = s₁ (t₁ u) + g (w₁ u) := by simp [s₁, w₁, sddDelayedArg_apply]
      have h2 : t₂ u = s₂ (t₂ u) + g (w₂ u) := by simp [s₂, w₂, sddDelayedArg_apply]
      rw [h1, h2, ht₁_eq u hu, ht₂_eq u hu, hw_eq hu]
    let b' : ℝ := t₁ u₁
    have hb'_mem : b' ∈ Icc 0 b := ht₁_mem ⟨le_rfl, hu₁_lt.le⟩
    have hb'_pos : 0 < b' := by
      refine lt_of_le_of_ne hb'_mem.1 fun h0 ↦ ?_
      have h1 := ht₁_eq u₁ ⟨le_rfl, hu₁_lt.le⟩
      have htu : t₁ u₁ = 0 := h0.symm
      rw [htu, hs₁_zero] at h1; linarith
    refine ⟨b', hb'_pos, hb'_mem.2.trans (min_le_right _ _), fun t ht ↦ ?_⟩
    have ht₁_s₀ : t₁ s₀ = 0 := by dsimp [t₁]; rw [← hs₁_zero]; exact ht₁p_zero
    have ht₁_cont : ContinuousOn t₁ (Icc u₁ s₀) := ht₁p_cont.comp continuousOn_neg hneg_maps
    have ht_le_t₁u₁ : t ≤ t₁ u₁ := ht.2
    obtain ⟨u, hu, hut⟩ := intermediate_value_Icc' hu₁_lt.le
      ht₁_cont ⟨by rw [ht₁_s₀]; exact ht.1, ht_le_t₁u₁⟩
    calc
      x₁ t = w₁ u := by simp only [w₁, hut]
      _ = w₂ u := hw_eq hu
      _ = x₂ t := by simp only [w₂, ← ht_eq hu, hut]
  · exact absurd hc0_zero hc₀_ne
  · have hΦ₁_ge : ∀ t ∈ Ico 0 b, env.γ ≤ denom (s₁ t) (x₁ t) := fun t ht ↦
      (hs₁_sign t ⟨ht.1, ht.2.trans_le hb_le_b₁⟩).1 hc0_pos
    have hΦ₂_ge : ∀ t ∈ Ico 0 b, env.γ ≤ denom (s₂ t) (x₂ t) := fun t ht ↦
      (hs₂_sign t ⟨ht.1, ht.2.trans_le hb_le_b₂⟩).1 hc0_pos
    have hmono₁ := (strictMonoOn_delayedArg_of_deriv_ge hs₁_cont
      (fun t ht ↦ hs₁_deriv t ⟨ht.1, ht.2.trans_le hb_le_b₁⟩) env.hγ_pos hΦ₁_ge).2
    have hmono₂ := (strictMonoOn_delayedArg_of_deriv_ge hs₂_cont
      (fun t ht ↦ hs₂_deriv t ⟨ht.1, ht.2.trans_le hb_le_b₂⟩) env.hγ_pos hΦ₂_ge).2
    have hs₀_lt_s₁ : s₀ < s₁ b := by
      rw [← hs₁_zero]; exact hmono₁ ⟨le_rfl, hb_pos.le⟩ ⟨hb_pos.le, le_rfl⟩ hb_pos
    have hs₀_lt_s₂ : s₀ < s₂ b := by
      rw [← hs₂_zero]; exact hmono₂ ⟨le_rfl, hb_pos.le⟩ ⟨hb_pos.le, le_rfl⟩ hb_pos
    let u₁ : ℝ := min (s₁ b) (s₂ b)
    have hs₀_lt_u₁ : s₀ < u₁ := lt_min hs₀_lt_s₁ hs₀_lt_s₂
    have hu₁_icc : Icc s₀ u₁ ⊆ Icc (-h) 0 :=
      Icc_subset_Icc hs₀_mem.1 ((min_le_left _ _).trans (hs₁_mem b ⟨hb_pos.le, hb_le_b₁⟩).2)
    obtain ⟨t₁, ht₁_mem, ht₁_zero, ht₁_eq, ht₁_cont, ht₁_mono, ht₁_deriv⟩ :=
      exists_rightInverse_of_deriv_ge (s := s₁) (Φ := fun t ↦ denom (s₁ t) (x₁ t))
        hb_pos hs₁_cont (fun t ht ↦ hs₁_deriv t ⟨ht.1, ht.2.trans_le hb_le_b₁⟩)
        env.hγ_pos hΦ₁_ge (u₁ := u₁) ⟨by rw [hs₁_zero]; exact hs₀_lt_u₁, min_le_left _ _⟩
    obtain ⟨t₂, ht₂_mem, ht₂_zero, ht₂_eq, ht₂_cont, ht₂_mono, ht₂_deriv⟩ :=
      exists_rightInverse_of_deriv_ge (s := s₂) (Φ := fun t ↦ denom (s₂ t) (x₂ t))
        hb_pos hs₂_cont (fun t ht ↦ hs₂_deriv t ⟨ht.1, ht.2.trans_le hb_le_b₂⟩)
        env.hγ_pos hΦ₂_ge (u₁ := u₁) ⟨by rw [hs₂_zero]; exact hs₀_lt_u₁, min_le_right _ _⟩
    rw [hs₁_zero] at ht₁_mem ht₁_zero ht₁_eq ht₁_cont ht₁_mono ht₁_deriv
    rw [hs₂_zero] at ht₂_mem ht₂_zero ht₂_eq ht₂_cont ht₂_mono ht₂_deriv
    let w₁ : ℝ → E := fun u ↦ x₁ (t₁ u)
    let w₂ : ℝ → E := fun u ↦ x₂ (t₂ u)
    have hw₁_cont : ContinuousOn w₁ (Icc s₀ u₁) :=
      (hx₁.continuousOn.mono (Icc_subset_Icc hh0 hb_le_T₁)).comp ht₁_cont ht₁_mem
    have hw₂_cont : ContinuousOn w₂ (Icc s₀ u₁) :=
      (hx₂.continuousOn.mono (Icc_subset_Icc hh0 hb_le_T₂)).comp ht₂_cont ht₂_mem
    have hw₁_deriv : ∀ u ∈ Ico s₀ u₁, HasDerivWithinAt w₁ (G u (w₁ u)) (Ici u) u := by
      intro u hu
      obtain ⟨hdt, ht_ico⟩ := ht₁_deriv u hu
      have hden_eq : denom (s₁ (t₁ u)) (x₁ (t₁ u)) = denom u (w₁ u) := by
        rw [ht₁_eq u (Ico_subset_Icc_self hu)]
      rw [hden_eq] at hdt
      have hdx : HasDerivWithinAt x₁ (F (w₁ u) (φ u)) (Ici (t₁ u)) (t₁ u) := by
        have hd0 := hx₁.hasDerivWithinAt_Ici (t₁ u) ⟨ht_ico.1, ht_ico.2.trans_le hb_le_T₁⟩
        have hdel : sddDelayedArg g x₁ (t₁ u) = u := ht₁_eq u (Ico_subset_Icc_self hu)
        rw [hdel, hx₁.eqOn_history (hu₁_icc (Ico_subset_Icc_self hu))] at hd0
        exact hd0
      have hmaps_ico : MapsTo t₁ (Ico u u₁) (Ici (t₁ u)) := fun v hv ↦
        ht₁_mono (Ico_subset_Icc_self hu) ⟨hu.1.trans hv.1, hv.2.le⟩ hv.1
      exact (hdx.scomp u (hdt.mono Ico_subset_Ici_self) hmaps_ico).mono_of_mem_nhdsWithin
        (Ico_mem_nhdsGE hu.2)
    have hw₂_deriv : ∀ u ∈ Ico s₀ u₁, HasDerivWithinAt w₂ (G u (w₂ u)) (Ici u) u := by
      intro u hu
      obtain ⟨hdt, ht_ico⟩ := ht₂_deriv u hu
      have hden_eq : denom (s₂ (t₂ u)) (x₂ (t₂ u)) = denom u (w₂ u) := by
        rw [ht₂_eq u (Ico_subset_Icc_self hu)]
      rw [hden_eq] at hdt
      have hdx : HasDerivWithinAt x₂ (F (w₂ u) (φ u)) (Ici (t₂ u)) (t₂ u) := by
        have hd0 := hx₂.hasDerivWithinAt_Ici (t₂ u) ⟨ht_ico.1, ht_ico.2.trans_le hb_le_T₂⟩
        have hdel : sddDelayedArg g x₂ (t₂ u) = u := ht₂_eq u (Ico_subset_Icc_self hu)
        rw [hdel, hx₂.eqOn_history (hu₁_icc (Ico_subset_Icc_self hu))] at hd0
        exact hd0
      have hmaps_ico : MapsTo t₂ (Ico u u₁) (Ici (t₂ u)) := fun v hv ↦
        ht₂_mono (Ico_subset_Icc_self hu) ⟨hu.1.trans hv.1, hv.2.le⟩ hv.1
      exact (hdx.scomp u (hdt.mono Ico_subset_Ici_self) hmaps_ico).mono_of_mem_nhdsWithin
        (Ico_mem_nhdsGE hu.2)
    have hw₁_S : ∀ u ∈ Ico s₀ u₁,
        w₁ u ∈ {w ∈ closedBall (φ 0) env.βTilde | env.γ ≤ |denom u w|} := by
      intro u hu
      have ht_ico := (ht₁_deriv u hu).2
      refine ⟨hB₁ (t₁ u) ⟨ht_ico.1, ht_ico.2.le.trans hb_le_b₁⟩, ?_⟩
      have hge := hΦ₁_ge (t₁ u) ht_ico
      rw [ht₁_eq u (Ico_subset_Icc_self hu)] at hge
      rw [abs_of_pos (lt_of_lt_of_le env.hγ_pos hge)]; exact hge
    have hw₂_S : ∀ u ∈ Ico s₀ u₁,
        w₂ u ∈ {w ∈ closedBall (φ 0) env.βTilde | env.γ ≤ |denom u w|} := by
      intro u hu
      have ht_ico := (ht₂_deriv u hu).2
      refine ⟨hB₂ (t₂ u) ⟨ht_ico.1, ht_ico.2.le.trans hb_le_b₂⟩, ?_⟩
      have hge := hΦ₂_ge (t₂ u) ht_ico
      rw [ht₂_eq u (Ico_subset_Icc_self hu)] at hge
      rw [abs_of_pos (lt_of_lt_of_le env.hγ_pos hge)]; exact hge
    have hw_at_s₀ : w₁ s₀ = w₂ s₀ := by
      simp only [w₁, w₂, ht₁_zero, ht₂_zero, hx₁.apply_zero hh, hx₂.apply_zero hh]
    have hw_eq : EqOn w₁ w₂ (Icc s₀ u₁) := ODE_solution_unique_of_mem_Icc_right
      (fun u hu ↦ env.hG_lip u (hu₁_icc (Ico_subset_Icc_self hu)))
      hw₁_cont hw₁_deriv hw₁_S hw₂_cont hw₂_deriv hw₂_S hw_at_s₀
    have ht_eq : EqOn t₁ t₂ (Icc s₀ u₁) := by
      intro u hu
      have h1 : t₁ u = s₁ (t₁ u) + g (w₁ u) := by simp [s₁, w₁, sddDelayedArg_apply]
      have h2 : t₂ u = s₂ (t₂ u) + g (w₂ u) := by simp [s₂, w₂, sddDelayedArg_apply]
      rw [h1, h2, ht₁_eq u hu, ht₂_eq u hu, hw_eq hu]
    let b' : ℝ := t₁ u₁
    have hb'_mem : b' ∈ Icc 0 b := ht₁_mem ⟨hs₀_lt_u₁.le, le_rfl⟩
    have hb'_pos : 0 < b' := by
      refine lt_of_le_of_ne hb'_mem.1 fun h0 ↦ ?_
      have h1 := ht₁_eq u₁ ⟨hs₀_lt_u₁.le, le_rfl⟩
      have htu : t₁ u₁ = 0 := h0.symm
      rw [htu, hs₁_zero] at h1; linarith
    refine ⟨b', hb'_pos, hb'_mem.2.trans (min_le_right _ _), fun t ht ↦ ?_⟩
    obtain ⟨u, hu, hut⟩ := intermediate_value_Icc hs₀_lt_u₁.le ht₁_cont
      ⟨by rw [ht₁_zero]; exact ht.1, ht.2⟩
    calc
      x₁ t = w₁ u := by simp only [w₁, hut]
      _ = w₂ u := hw_eq hu
      _ = x₂ t := by simp only [w₂, ← ht_eq hu, hut]

/-- Local uniqueness in the strictly monotone nonpositive-delay regime ($s(t) \in [-h, 0]$ on
$[0, \widehat{\alpha}]$ with $|\dot{s}_+(t)| \ge \gamma > 0$): covers both $g(\varphi(0)) > 0$
(either sign of $1 - \langle g', F \rangle$) and $g(\varphi(0)) = 0$ with
$1 - \langle g'(\varphi(0)), F(\varphi(0), \varphi(0)) \rangle < 0$. -/
theorem local_uniqueness_via_inverse_delay
    {D : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : IsOpen D)
    (hφ_cont : ContinuousOn φ (Icc (-h) 0)) (hφ_maps : MapsTo φ (Icc (-h) 0) D)
    (hg_maps : MapsTo g D (Icc 0 h))
    (hg_grad : ∀ z ∈ D, HasGradientAt g (g' z) z)
    (hg'_lip : LocallyLipschitzOn D g')
    (hF_lip : LocallyLipschitzOn (D ×ˢ D) (Function.uncurry F))
    (hcond : ⟪g' (φ 0), F (φ 0) (φ (-g (φ 0)))⟫ ≠ 1)
    (hcase : 0 < g (φ 0) ∨ 1 - ⟪g' (φ 0), F (φ 0) (φ (-g (φ 0)))⟫ < 0) :
    ∃ αHat > 0, ∀ {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E},
      0 ≤ T₁ → 0 ≤ T₂ →
      IsSDDSolOn D F g h φ T₁ x₁ → IsSDDSolOn D F g h φ T₂ x₂ →
      EqOn x₁ x₂ (Icc (-h) (min αHat (min T₁ T₂))) := by
  obtain ⟨env⟩ := exists_inverseDelayEnv hh hD hφ_cont hφ_maps hg_maps hg_grad hg'_lip hF_lip
    hcond hcase
  have hh0 : -h ≤ 0 := neg_nonpos.mpr hh
  have hg_cont : ContinuousOn g D := fun z hz ↦
    (hg_grad z hz).hasFDerivAt.continuousAt.continuousWithinAt
  let s₀ : ℝ := -g (φ 0)
  let c₀ : ℝ := 1 - ⟪g' (φ 0), F (φ 0) (φ s₀)⟫
  refine ⟨env.αHat, env.hαHat_pos, fun {T₁ T₂ x₁ x₂} hT₁ hT₂ hx₁ hx₂ ↦ ?_⟩
  let b : ℝ := min env.αHat (min T₁ T₂)
  have hb_nonneg : 0 ≤ b := le_min env.hαHat_pos.le (le_min hT₁ hT₂)
  have hb_le_T₁ : b ≤ T₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hb_le_T₂ : b ≤ T₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hb_le_b₁ : b ≤ min env.αHat T₁ := le_min (min_le_left _ _) hb_le_T₁
  rcases eq_or_lt_of_le hb_nonneg with hb0 | hb_pos
  · intro t ht
    change t ∈ Icc (-h) b at ht
    rw [← hb0] at ht
    exact (hx₁.eqOn_history ht).trans (hx₂.eqOn_history ht).symm
  obtain ⟨_, hs₁_mem, hs₁_abs, _, hs₁_sign⟩ := env.hsol hT₁ hx₁
  let E_eq : Set ℝ := {τ ∈ Icc 0 b | EqOn x₁ x₂ (Icc 0 τ)}
  have hE_closed : IsClosed E_eq := by
    rw [isClosed_iff_clusterPt]
    intro τ hτ
    have hτ_cl : τ ∈ closure E_eq := mem_closure_iff_clusterPt.mpr hτ
    have hτ_icc : τ ∈ Icc 0 b :=
      (isClosed_Icc (a := (0 : ℝ)) (b := b)).closure_eq ▸
        closure_mono (fun (_ : ℝ) (hy : _ ∈ E_eq) ↦ hy.1) hτ_cl
    have hlt_agree : ∀ s ∈ Ico 0 τ, x₁ s = x₂ s := by
      intro s hs
      obtain ⟨y, hy_mem, hyE⟩ := mem_closure_iff_nhds.mp hτ_cl (Ioi s) (Ioi_mem_nhds hs.2)
      exact hyE.2 ⟨hs.1, le_of_lt hy_mem⟩
    refine ⟨hτ_icc, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rcases eq_or_lt_of_le ht.1 with h0 | hpos
      · rw [← h0, hx₁.apply_zero hh, hx₂.apply_zero hh]
      · have hdiff_cont : ContinuousOn (fun s ↦ x₁ s - x₂ s) (Icc 0 t) :=
          (hx₁.continuousOn.mono (Icc_subset_Icc hh0 (ht.2.trans (hτ_icc.2.trans hb_le_T₁)))).sub
            (hx₂.continuousOn.mono (Icc_subset_Icc hh0 (ht.2.trans (hτ_icc.2.trans hb_le_T₂))))
        have hcl : t ∈ closure (Ico 0 t) := by
          rw [closure_Ico hpos.ne]; exact ⟨hpos.le, le_rfl⟩
        have hne_nhds : (𝓝[Ico 0 t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
        have hcwa : ContinuousWithinAt (fun s ↦ x₁ s - x₂ s) (Ico 0 t) t :=
          (hdiff_cont t ⟨ht.1, le_rfl⟩).mono Ico_subset_Icc_self
        have heq0 : x₁ t - x₂ t = 0 :=
          tendsto_nhds_unique hcwa.tendsto (tendsto_const_nhds.congr'
            (eventually_mem_nhdsWithin.mono fun s hs ↦ (sub_eq_zero.mpr (hlt_agree s hs)).symm))
        exact sub_eq_zero.mp heq0
    · exact hlt_agree t ⟨ht.1, hlt⟩
  have hE_ne : E_eq.Nonempty := ⟨0, ⟨le_rfl, hb_pos.le⟩, fun t ht ↦ by
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, hx₁.apply_zero hh, hx₂.apply_zero hh]⟩
  have hE_bdd : BddAbove E_eq := ⟨b, fun _ hτ ↦ hτ.1.2⟩
  let τstar : ℝ := sSup E_eq
  have hτstar_mem : τstar ∈ E_eq := hE_closed.csSup_mem hE_ne hE_bdd
  have hτstar_eq_b : τstar = b := by
    by_contra hne
    have hτstar_lt : τstar < b := lt_of_le_of_ne hτstar_mem.1.2 hne
    let ψ : ℝ → E := fun θ ↦ x₁ (τstar + θ)
    let y₁ : ℝ → E := fun t ↦ x₁ (τstar + t)
    let y₂ : ℝ → E := fun t ↦ x₂ (τstar + t)
    have hshift_mem₁ : ∀ t ∈ Icc (-h) (b - τstar), τstar + t ∈ Icc (-h) T₁ := fun t ht ↦
      ⟨by linarith [hτstar_mem.1.1, ht.1], by linarith [ht.2, hb_le_T₁]⟩
    have hshift_mem₂ : ∀ t ∈ Icc (-h) (b - τstar), τstar + t ∈ Icc (-h) T₂ := fun t ht ↦
      ⟨by linarith [hτstar_mem.1.1, ht.1], by linarith [ht.2, hb_le_T₂]⟩
    have hy_hist : EqOn y₁ y₂ (Icc (-h) 0) := fun θ hθ ↦ by
      rcases le_or_gt (τstar + θ) 0 with hle0 | hgt0
      · exact (hx₁.eqOn_history ⟨by linarith [hτstar_mem.1.1, hθ.1], hle0⟩).trans
          (hx₂.eqOn_history ⟨by linarith [hτstar_mem.1.1, hθ.1], hle0⟩).symm
      · exact hτstar_mem.2 ⟨hgt0.le, by linarith [hθ.2]⟩
    have hy₁_sol : IsSDDSolOn D F g h ψ (b - τstar) y₁ := by
      refine IsSDDSolOn.of_mapsTo_Icc hh hg_maps (fun _ _ ↦ rfl)
        (hx₁.continuousOn.comp (continuousOn_const.add continuousOn_id) hshift_mem₁)
        (fun t ht ↦ hx₁.mapsTo_domain (hshift_mem₁ t ht)) fun t ht ↦ ?_
      have hd := hx₁.hasDerivWithinAt_Ici (τstar + t)
        ⟨by linarith [hτstar_mem.1.1, ht.1], by linarith [ht.2, hb_le_T₁]⟩
      have hcomp := hd.scomp t
        ((hasDerivAt_id t).const_add τstar).hasDerivWithinAt
        (fun (u : ℝ) (hu : u ∈ Ici t) ↦ mem_Ici.mpr (by linarith [show t ≤ u from hu]))
      simpa only [Function.comp_def, one_smul, y₁, sddDelayedArg_apply, add_sub_assoc] using hcomp
    have hy₂_sol : IsSDDSolOn D F g h ψ (b - τstar) y₂ := by
      refine IsSDDSolOn.of_mapsTo_Icc hh hg_maps hy_hist.symm
        (hx₂.continuousOn.comp (continuousOn_const.add continuousOn_id) hshift_mem₂)
        (fun t ht ↦ hx₂.mapsTo_domain (hshift_mem₂ t ht)) fun t ht ↦ ?_
      have hd := hx₂.hasDerivWithinAt_Ici (τstar + t)
        ⟨by linarith [hτstar_mem.1.1, ht.1], by linarith [ht.2, hb_le_T₂]⟩
      have hcomp := hd.scomp t
        ((hasDerivAt_id t).const_add τstar).hasDerivWithinAt
        (fun (u : ℝ) (hu : u ∈ Ici t) ↦ mem_Ici.mpr (by linarith [show t ≤ u from hu]))
      simpa only [Function.comp_def, one_smul, y₂, sddDelayedArg_apply, add_sub_assoc] using hcomp
    have hψ_cont : ContinuousOn ψ (Icc (-h) 0) :=
      hx₁.continuousOn.comp (continuousOn_const.add continuousOn_id)
        (fun θ hθ ↦ hshift_mem₁ θ ⟨hθ.1, hθ.2.trans (sub_nonneg.mpr hτstar_lt.le)⟩)
    have hψ_maps : MapsTo ψ (Icc (-h) 0) D := fun θ hθ ↦
      hx₁.mapsTo_domain (hshift_mem₁ θ ⟨hθ.1, hθ.2.trans (sub_nonneg.mpr hτstar_lt.le)⟩)
    have hs₁_τ := hs₁_mem τstar ⟨hτstar_mem.1.1, hτstar_lt.le.trans hb_le_b₁⟩
    have hψ_at_g : ψ (-g (ψ 0)) = x₁ (sddDelayedArg g x₁ τstar) := by
      simp [ψ, sddDelayedArg_apply, sub_eq_add_neg]
    have hden_τ : 1 - ⟪g' (ψ 0), F (ψ 0) (ψ (-g (ψ 0)))⟫ =
        1 - ⟪g' (x₁ τstar), F (x₁ τstar) (φ (sddDelayedArg g x₁ τstar))⟫ := by
      rw [hψ_at_g, hx₁.eqOn_history hs₁_τ]; simp [ψ]
    have hden_τ_abs : env.γ ≤ |1 - ⟪g' (ψ 0), F (ψ 0) (ψ (-g (ψ 0)))⟫| := by
      rw [hden_τ]; exact hs₁_abs τstar ⟨hτstar_mem.1.1, hτstar_lt.le.trans hb_le_b₁⟩
    have hcond_ψ : ⟪g' (ψ 0), F (ψ 0) (ψ (-g (ψ 0)))⟫ ≠ 1 := by
      intro heq1
      have : 1 - ⟪g' (ψ 0), F (ψ 0) (ψ (-g (ψ 0)))⟫ = 0 := sub_eq_zero.mpr heq1.symm
      rw [this, abs_zero] at hden_τ_abs; linarith [env.hγ_pos]
    have hcase_ψ : 0 < g (ψ 0) ∨ 1 - ⟪g' (ψ 0), F (ψ 0) (ψ (-g (ψ 0)))⟫ < 0 := by
      have hgψ0_nn : 0 ≤ g (ψ 0) := (hg_maps (hψ_maps ⟨hh0, le_rfl⟩)).1
      rcases eq_or_lt_of_le hgψ0_nn with hg0_eq | hg0_pos
      · right
        by_contra hge0; push Not at hge0
        have hpos : env.γ ≤ 1 - ⟪g' (ψ 0), F (ψ 0) (ψ (-g (ψ 0)))⟫ := by
          rw [abs_of_nonneg hge0] at hden_τ_abs; exact hden_τ_abs
        have hsτ_eq : sddDelayedArg g x₁ τstar = τstar := by
          have hg_x : g (x₁ τstar) = 0 := by simpa [ψ] using hg0_eq.symm
          simp [sddDelayedArg_apply, hg_x]
        have hτ0 : τstar = 0 := le_antisymm (hsτ_eq ▸ hs₁_τ.2) hτstar_mem.1.1
        have hc0_pos : 0 < c₀ := by
          have : 1 - ⟪g' (ψ 0), F (ψ 0) (ψ (-g (ψ 0)))⟫ = c₀ := by
            rw [hden_τ, hτ0, hx₁.apply_zero hh, hx₁.delayedArg_zero hh]
          linarith [env.hγ_pos]
        have hgφ0_pos : 0 < g (φ 0) := hcase.resolve_right (not_lt.mpr hc0_pos.le)
        have hg_x0 : g (x₁ 0) = 0 := by
          have : g (ψ 0) = 0 := hg0_eq.symm
          simpa [ψ, hτ0] using this
        rw [hx₁.apply_zero hh] at hg_x0
        linarith
      · exact Or.inl hg0_pos
    obtain ⟨env_ψ⟩ := exists_inverseDelayEnv hh hD hψ_cont hψ_maps hg_maps hg_grad hg'_lip hF_lip
      hcond_ψ hcase_ψ
    obtain ⟨b', hb'_pos, hb'_le, hb'_agree⟩ := exists_pos_agree_of_env hh hg_cont hcond_ψ env_ψ
      (sub_pos.mpr hτstar_lt) (sub_pos.mpr hτstar_lt) hy₁_sol hy₂_sol
    have hb'_le_rem : b' ≤ b - τstar := hb'_le.trans (min_le_left _ _)
    have hτstar_add_mem : τstar + b' ∈ E_eq := by
      refine ⟨⟨by linarith [hτstar_mem.1.1], by linarith⟩, fun t ht ↦ ?_⟩
      rcases le_or_gt t τstar with hle | hgt
      · exact hτstar_mem.2 ⟨ht.1, hle⟩
      · have h1 := hb'_agree ⟨sub_nonneg.mpr hgt.le, by linarith [ht.2]⟩
        simpa [y₁, y₂, add_sub_cancel] using h1
    linarith [le_csSup hE_bdd hτstar_add_mem]
  intro t ht
  rcases le_total t 0 with ht0 | ht0
  · exact (hx₁.eqOn_history ⟨ht.1, ht0⟩).trans (hx₂.eqOn_history ⟨ht.1, ht0⟩).symm
  · have hmem : t ∈ Icc 0 τstar := by rw [hτstar_eq_b]; exact ⟨ht0, ht.2⟩
    exact hτstar_mem.2 hmem

end InverseDelayODE

end Papers.arxiv_2604_10265
