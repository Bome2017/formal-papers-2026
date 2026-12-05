module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abreu, Geng Chen, Faris El-Katri,
   Erivaldo Lima, "Complex Dynamics of Wave-Character Transitions in Radially Symmetric
   Isentropic Euler Flows: Theory and Numerics", arXiv:2603.09929 (v1),
   https://arxiv.org/abs/2603.09929. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09929.SupersonicOutward

import PaperLib.Analysis.ODE.RiccatiBlowUp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Finite-Time Singularity Formation under Strong Compression (Section 3.1, Theorem 3.4)

Formalizes Theorem 3.4 (lines 492–529) of Abreu, Chen, El-Katri, and Lima (`arXiv:2603.09929v1`)
for outward supersonic radially symmetric $\gamma = 3$ Euler flows on $\Omega = [a, \infty)$:

- Under uniform outward supersonic initial bounds $0 < S_1 \le c_1(r, 0)$ and
  $c_2(r, 0) \le S_2 < \infty$, compressive initial gradients $\alpha(r, 0) < 0$ and
  $\beta(r, 0) < 0$ on $[a, \infty)$, and strong compression at some $r^* \in [a, \infty)$:
  $$\alpha(r^*, 0) < -\frac{m S_2^2}{2 r^* S_1} =: -M,$$
  the classical lifespan $T$ obeys the explicit Riccati blow-up bound
  $T \le -1 / (\varepsilon \alpha(r^*, 0))$ for every $0 < \varepsilon \le 1 + M / \alpha(r^*, 0)$,
  and in particular $T \le -1 / (\alpha(r^*, 0) + M)$, proved via
  `ODE.pure_riccati_subsolution_lifespan_le`.
- Corollary: no global smooth (`C²`) solution with characteristic flows on `[a, ∞) × [0, T]` can
  exist for all `T > 0`.

## Main declarations

* `outward_supersonic_finite_time_singularity_lifespan`: quantitative Theorem 3.4 lifespan bound.
* `outward_supersonic_finite_time_singularity_eLpNorm`: Theorem 3.4 stated directly with `sInf`
  and `MeasureTheory.eLpNorm` on `[a, ∞)`.
* `outward_supersonic_no_global_smooth_solution`: impossibility of global classical solutions.

## Source correspondence

Source: `msVersion02Mar26.tex` (`arXiv:2603.09929v1`).
- Theorem 3.4 (lines 492–529): `outward_supersonic_finite_time_singularity_lifespan`,
  `outward_supersonic_finite_time_singularity_eLpNorm`,
  `outward_supersonic_no_global_smooth_solution`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_09929

open Set Filter Topology Metric MeasureTheory

/-- For a continuous function `f` on `[a, ∞)` with finite `L^∞` seminorm, every pointwise value
satisfies `f r ≤ (eLpNorm f ⊤ (volume.restrict (Ici a))).toReal`. -/
private lemma le_eLpNorm_top_toReal_of_continuousOn_Ici {a : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici a))
    (hf_fin : eLpNorm f ⊤ (volume.restrict (Ici a)) ≠ ⊤) {r : ℝ} (hr : r ∈ Ici a) :
    f r ≤ (eLpNorm f ⊤ (volume.restrict (Ici a))).toReal := by
  set S : ℝ := (eLpNorm f ⊤ (volume.restrict (Ici a))).toReal
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ici a)) :=
    hf_cont.aestronglyMeasurable measurableSet_Ici
  have hS_eq : eLpNorm f ⊤ (volume.restrict (Ici a)) = ENNReal.ofReal S :=
    (ENNReal.ofReal_toReal hf_fin).symm
  by_contra hgt
  push Not at hgt
  have hS_nn : 0 ≤ S := ENNReal.toReal_nonneg
  have hev : ∀ᶠ x in 𝓝[Ici a] r, S < f x :=
    (hf_cont r hr).tendsto.eventually (Ioi_mem_nhds hgt)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  have hsub_Ici : Ioo r (r + δ) ⊆ Ici a := fun x hx ↦ hr.trans hx.1.le
  have hsub_gt : Ioo r (r + δ) ⊆ {x | ENNReal.ofReal S < ‖f x‖ₑ} := by
    intro x hx
    change ENNReal.ofReal S < ‖f x‖ₑ
    have hdist : dist x r < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2]
    have hfx : S < f x := hδ_prop hdist (hsub_Ici hx)
    rw [Real.eNorm_eq_ofReal (hS_nn.trans hfx.le)]
    exact (ENNReal.ofReal_lt_ofReal_iff (hS_nn.trans_lt hfx)).mpr hfx
  have hpos : 0 < volume.restrict (Ici a) {x | ENNReal.ofReal S < ‖f x‖ₑ} := by
    calc (0 : ENNReal) < volume (Ioo r (r + δ)) := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      _ = volume.restrict (Ici a) (Ioo r (r + δ)) := by
          rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_Ici]
      _ ≤ volume.restrict (Ici a) {x | ENNReal.ofReal S < ‖f x‖ₑ} := measure_mono hsub_gt
  have hae : ∀ᵐ x ∂volume.restrict (Ici a), ‖f x‖ₑ ≤ ENNReal.ofReal S := by
    have h := ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Ici a))
    rwa [← eLpNorm_exponent_top hf_meas, hS_eq] at h
  have hzero : volume.restrict (Ici a) {x | ENNReal.ofReal S < ‖f x‖ₑ} = 0 := by
    rw [ae_iff] at hae
    convert hae using 2
    ext x; simp only [not_le]
  exact hpos.ne' hzero

/-- Quantitative finite-time singularity lifespan bound for strongly compressive outward
supersonic flows: given a `C²` radially symmetric `γ = 3` Euler solution on open `U` with
characteristic flows `ξ, ψ` on `[a, ∞) × [0, T]` (`0 ≤ T`, `0 ≤ m`, `0 < K`), uniform bounds
`0 < S₁ ≤ c₁(r, 0)` and `c₂(r, 0) ≤ S₂` on `[a, ∞)`, compressive data `α(r, 0) < 0` and
`β(r, 0) < 0` on `[a, ∞)`, and strong compression at `r* ∈ [a, ∞)`:
$$\alpha(r^*, 0) < -\frac{m S_2^2}{2 r^* S_1} =: -M,$$
the classical lifespan `T` satisfies both the sharp bound
$$T \le -\frac{1}{\alpha(r^*, 0) + M}$$
and the `ε`-family bound `T ≤ -1 / (ε * α(r*, 0))` for every `0 < ε ≤ 1 + M / α(r*, 0)`. -/
theorem outward_supersonic_finite_time_singularity_lifespan {m K a T S₁ S₂ rStar : ℝ}
    {U : Set (ℝ × ℝ)} {ρ u ξ ψ : ℝ × ℝ → ℝ}
    (hT : 0 ≤ T) (hU : IsOpen U) (hm : 0 ≤ m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hξ : IsCharFlow (charSpeed1 K 3 ρ u) (Ici a) T U ξ)
    (hψ : IsCharFlow (charSpeed2 K 3 ρ u) (Ici a) T U ψ)
    (hS₁_pos : 0 < S₁)
    (hc₁_ge : ∀ r ∈ Ici a, S₁ ≤ charSpeed1 K 3 ρ u (r, 0))
    (hc₂_le : ∀ r ∈ Ici a, charSpeed2 K 3 ρ u (r, 0) ≤ S₂)
    (hα_init : ∀ r ∈ Ici a, gradAlpha m K 3 ρ u (r, 0) < 0)
    (hβ_init : ∀ r ∈ Ici a, gradBeta m K 3 ρ u (r, 0) < 0)
    (hrStar : rStar ∈ Ici a)
    (hstrong : gradAlpha m K 3 ρ u (rStar, 0) < -(m * S₂ ^ 2 / (2 * rStar * S₁))) :
    T ≤ -1 / (gradAlpha m K 3 ρ u (rStar, 0) + m * S₂ ^ 2 / (2 * rStar * S₁)) ∧
    ∀ ε : ℝ, 0 < ε →
      ε ≤ 1 + (m * S₂ ^ 2 / (2 * rStar * S₁)) / gradAlpha m K 3 ρ u (rStar, 0) →
      T ≤ -1 / (ε * gradAlpha m K 3 ρ u (rStar, 0)) := by
  set c₁ := charSpeed1 K 3 ρ u
  set c₂ := charSpeed2 K 3 ρ u
  set α := gradAlpha m K 3 ρ u
  set β := gradBeta m K 3 ρ u
  set M : ℝ := m * S₂ ^ 2 / (2 * rStar * S₁)
  have hrStar_U : (rStar, 0) ∈ U := by
    have h0 := ((hψ.2 rStar hrStar).2 0 (left_mem_Icc.mpr hT)).1
    rwa [(hψ.2 rStar hrStar).1] at h0
  have hrStar_pos : 0 < rStar := (hsol _ hrStar_U).1
  have hM_nn : 0 ≤ M := div_nonneg (mul_nonneg hm (sq_nonneg S₂)) (by positivity)
  have hα0_neg : α (rStar, 0) < 0 := hα_init rStar hrStar
  have hα0_plus_M_neg : α (rStar, 0) + M < 0 := by linarith [hstrong]
  -- Step 1: Choose B ≥ r* dominating ψ(r*, ·) on [0, T] so (ψ(r*, t), t) ∈ D([a, B], T).
  have hψStar_cont : ContinuousOn (fun t ↦ ψ (rStar, t)) (Icc 0 T) :=
    hψ.1.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ ⟨hrStar, ht⟩)
  obtain ⟨tMax, htMax, htMax_ge⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩
    hψStar_cont
  set B : ℝ := max rStar (ψ (rStar, tMax))
  have haB : a ≤ B := hrStar.trans (le_max_left _ _)
  have hB_Ici : B ∈ Ici a := haB
  have hIcc_sub : Icc a B ⊆ Ici a := fun _ hr ↦ hr.1
  have hξB : IsCharFlow c₁ (Icc a B) T U ξ := hξ.mono hIcc_sub le_rfl Subset.rfl
  have hψB : IsCharFlow c₂ (Icc a B) T U ψ := hψ.mono hIcc_sub le_rfl Subset.rfl
  -- Every 1-characteristic from B moves rightward: ξ(B, t) ≥ B.
  have hξB_ge : ∀ t ∈ Icc 0 T, B ≤ ξ (B, t) := by
    have hmono_c1 := (charSpeed1_ge_init_along_flow hT hU hm hK hsol
      (hρ.of_le (by norm_num)) (hu.of_le (by norm_num)) (hξ.2 B hB_Ici).2
      (by rw [(hξ.2 B hB_Ici).1]; exact hS₁_pos.trans_le (hc₁_ge B hB_Ici))).2
    have hmono_ξ : MonotoneOn (fun s ↦ ξ (B, s)) (Icc 0 T) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        (hξ.1.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨hB_Ici, hs⟩))
        (fun s hs ↦ ((hξ.2 B hB_Ici).2 s (interior_subset hs)).2.hasDerivWithinAt)
        (fun s hs ↦ by
          have hs_Icc := interior_subset hs
          have hge := hmono_c1 s hs_Icc
          rw [(hξ.2 B hB_Ici).1] at hge
          exact (hS₁_pos.trans_le ((hc₁_ge B hB_Ici).trans hge)).le)
    intro t ht
    have h := hmono_ξ (left_mem_Icc.mpr hT) ht ht.1
    dsimp only at h
    rwa [(hξ.2 B hB_Ici).1] at h
  have hc₁_c1 : ContDiffOn ℝ 1 c₁ U := (contDiffOn_charSpeed1_gamma_three hρ hu).of_le (by norm_num)
  have hc₂_c1 : ContDiffOn ℝ 1 c₂ U := (contDiffOn_charSpeed2_gamma_three hρ hu).of_le (by norm_num)
  have hspeed : ∀ p ∈ U, c₁ p < c₂ p := fun p hp ↦
    charSpeed1_lt_charSpeed2 hK (by norm_num : (0 : ℝ) < 3) (hsol p hp).2.1
  have hψStar_mem_D : ∀ t ∈ Icc 0 T, (ψ (rStar, t), t) ∈ domainOfInfluence ξ ψ (Icc a B) T := by
    intro t ht
    rw [domainOfInfluence_Icc_eq haB hU hc₁_c1 hc₂_c1 hspeed hξB hψB]
    refine ⟨ht, monotoneOn_charFlow hU hc₂_c1 hψB ht (left_mem_Icc.mpr haB)
      ⟨hrStar, le_max_left _ _⟩ hrStar, ?_⟩
    exact ((htMax_ge ht).trans (le_max_right _ _)).trans (hξB_ge t ht)
  -- Step 2: Apply Theorems 3.1 and 3.3 (Case 2) on [a, B].
  have hvel := outward_supersonic_velocity_invariant_domain haB hT hU hm hK hsol
    (hρ.of_le (by norm_num)) (hu.of_le (by norm_num)) hξB hψB
    (fun r hr ↦ hS₁_pos.trans_le (hc₁_ge r (hIcc_sub hr)))
  have hcomp := outward_supersonic_invariant_compression haB hT hU hm hK hsol hρ hu hξB hψB
    (fun r hr ↦ hS₁_pos.trans_le (hc₁_ge r (hIcc_sub hr)))
    (fun r hr ↦ hα_init r (hIcc_sub hr)) (fun r hr ↦ hβ_init r (hIcc_sub hr))
  have hsInf_ge : S₁ ≤ sInf ((fun r ↦ c₁ (r, 0)) '' Icc a B) :=
    le_csInf ⟨c₁ (a, 0), a, left_mem_Icc.mpr haB, rfl⟩
      (fun _ ⟨r, hr, hry⟩ ↦ hry ▸ hc₁_ge r (hIcc_sub hr))
  have hsSup_le : sSup ((fun r ↦ c₂ (r, 0)) '' Icc a B) ≤ S₂ :=
    csSup_le ⟨c₂ (a, 0), a, left_mem_Icc.mpr haB, rfl⟩
      (fun _ ⟨r, hr, hry⟩ ↦ hry ▸ hc₂_le r (hIcc_sub hr))
  have hbounds : ∀ t ∈ Icc 0 T,
      S₁ ≤ c₁ (ψ (rStar, t), t) ∧ c₁ (ψ (rStar, t), t) < c₂ (ψ (rStar, t), t) ∧
      c₂ (ψ (rStar, t), t) ≤ S₂ ∧ α (ψ (rStar, t), t) < 0 ∧ β (ψ (rStar, t), t) < 0 := by
    intro t ht
    have hpD := hψStar_mem_D t ht
    have hv := hvel.2 _ hpD
    have hc := hcomp _ hpD
    exact ⟨hsInf_ge.trans hv.1, hv.2.1, hv.2.2.trans hsSup_le, hc.1, hc.2⟩
  -- Along ψ(r*, ·), ψ(r*, t) ≥ r* since c₂ > c₁ ≥ S₁ > 0.
  have hψStar_ge : ∀ t ∈ Icc 0 T, rStar ≤ ψ (rStar, t) := by
    have hmono_ψ : MonotoneOn (fun s ↦ ψ (rStar, s)) (Icc 0 T) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hψStar_cont
        (fun s hs ↦ ((hψ.2 rStar hrStar).2 s (interior_subset hs)).2.hasDerivWithinAt)
        (fun s hs ↦ by
          have hb := hbounds s (interior_subset hs)
          linarith)
    intro t ht
    have h := hmono_ψ (left_mem_Icc.mpr hT) ht ht.1
    dsimp only at h
    rwa [(hψ.2 rStar hrStar).1] at h
  -- Step 3: Differential inequality y'(t) ≤ -y(t) * (y(t) + M) for y(t) = α(ψ(r*, t), t).
  let y : ℝ → ℝ := fun t ↦ α (ψ (rStar, t), t)
  let y' : ℝ → ℝ := fun t ↦
    -(α (ψ (rStar, t), t)) ^ 2 +
      (m * (c₁ (ψ (rStar, t), t)) ^ 2 / (2 * ψ (rStar, t) * c₂ (ψ (rStar, t), t))) *
        (β (ψ (rStar, t), t) - α (ψ (rStar, t), t))
  have hy_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y (y' t) t := fun t ht ↦ by
    have hb := hbounds t ht
    have hfl := (hψ.2 rStar hrStar).2 t ht
    exact hasDerivAt_gradAlpha_along_flow hU hK hsol hρ hu hfl.1
      (hS₁_pos.trans_le hb.1).ne' (hS₁_pos.trans_le hb.1 |>.trans hb.2.1).ne' hfl.2
  have hy_cont : ContinuousOn y (Icc 0 T) := fun t ht ↦
    (hy_deriv t ht).continuousAt.continuousWithinAt
  have hy0 : y 0 = α (rStar, 0) := by dsimp only [y]; rw [(hψ.2 rStar hrStar).1]
  have hy_riccati : ∀ t ∈ Icc 0 T, y' t ≤ -(y t) * (y t + M) := by
    intro t ht
    have hb := hbounds t ht
    have hc1_pos : 0 < c₁ (ψ (rStar, t), t) := hS₁_pos.trans_le hb.1
    have hc2_pos : 0 < c₂ (ψ (rStar, t), t) := hc1_pos.trans hb.2.1
    have hr_ge : rStar ≤ ψ (rStar, t) := hψStar_ge t ht
    have hr_pos : 0 < ψ (rStar, t) := hrStar_pos.trans_le hr_ge
    have hcoeff_nn : 0 ≤ m * (c₁ (ψ (rStar, t), t)) ^ 2 /
        (2 * ψ (rStar, t) * c₂ (ψ (rStar, t), t)) :=
      div_nonneg (mul_nonneg hm (sq_nonneg _)) (by positivity)
    have hcoeff_le : m * (c₁ (ψ (rStar, t), t)) ^ 2 /
        (2 * ψ (rStar, t) * c₂ (ψ (rStar, t), t)) ≤ M := by
      dsimp only [M]
      have hnum : m * (c₁ (ψ (rStar, t), t)) ^ 2 ≤ m * S₂ ^ 2 := by
        have hc1_le_S2 : c₁ (ψ (rStar, t), t) ≤ S₂ := hb.2.1.le.trans hb.2.2.1
        exact mul_le_mul_of_nonneg_left (by nlinarith) hm
      have hden : 2 * rStar * S₁ ≤ 2 * ψ (rStar, t) * c₂ (ψ (rStar, t), t) := by
        have hS1_le_c2 : S₁ ≤ c₂ (ψ (rStar, t), t) := hb.1.trans hb.2.1.le
        nlinarith
      exact div_le_div₀ (mul_nonneg hm (sq_nonneg S₂)) hnum (by positivity) hden
    have hβ_term : (m * (c₁ (ψ (rStar, t), t)) ^ 2 /
        (2 * ψ (rStar, t) * c₂ (ψ (rStar, t), t))) * β (ψ (rStar, t), t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hb.2.2.2.2.le
    have hα_term : -(m * (c₁ (ψ (rStar, t), t)) ^ 2 /
        (2 * ψ (rStar, t) * c₂ (ψ (rStar, t), t))) * α (ψ (rStar, t), t) ≤ -M * y t := by
      have hneg : 0 ≤ -y t := by linarith [hb.2.2.2.1]
      have hmul := mul_le_mul_of_nonneg_right hcoeff_le hneg
      dsimp only [y] at hmul ⊢
      linarith
    dsimp only [y', y]
    nlinarith
  -- Step 4: Bootstrap y(t) ≤ y(0) on [0, T] via barrier on g(t) := y(0) - y(t).
  have hy_le_init : ∀ t ∈ Icc 0 T, y t ≤ y 0 := by
    have hpos_Ioc := pos_on_Ioc_of_start_nonneg_of_pos_at_zero hT
      (g := fun t ↦ y 0 - y t) (g' := fun t ↦ -y' t)
      (continuousOn_const.sub hy_cont)
      (fun t ht ↦ (hy_deriv t ht).const_sub (y 0))
      (fun t ht hzero ↦ by
        have hyt : y t = y 0 := by linarith
        have hric := hy_riccati t ht
        rw [hyt, hy0] at hric
        have hneg : -(α (rStar, 0)) * (α (rStar, 0) + M) < 0 := by nlinarith
        linarith)
      (by simp)
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact le_rfl
    · linarith [hpos_Ioc t ⟨hpos, ht.2⟩]
  -- Step 5: Pure Riccati blow-up bound for every admissible ε > 0.
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 + M / α (rStar, 0) →
      T ≤ -1 / (ε * α (rStar, 0)) := by
    intro ε hε hε_le
    have h1ε_le : (1 - ε) * α (rStar, 0) ≤ -M := by
      have hmul := mul_le_mul_of_nonpos_right hε_le hα0_neg.le
      have hsimp : (1 + M / α (rStar, 0)) * α (rStar, 0) = α (rStar, 0) + M := by
        field_simp [hα0_neg.ne]
      linarith
    have h1ε_nn : 0 ≤ 1 - ε := by
      have hM_div : M / α (rStar, 0) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hM_nn hα0_neg.le
      linarith
    have hpure : ∀ t ∈ Ioo 0 T, y' t ≤ -ε * (y t) ^ 2 := by
      intro t ht
      have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hyle : y t ≤ α (rStar, 0) := by rw [← hy0]; exact hy_le_init t ht_Icc
      have hyt_neg : y t < 0 := hyle.trans_lt hα0_neg
      have hric := hy_riccati t ht_Icc
      have hlin : (1 - ε) * y t + M ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hyle h1ε_nn
        linarith
      nlinarith
    have hlife := ODE.pure_riccati_subsolution_lifespan_le hε
      (hy_cont.mono Ico_subset_Icc_self)
      (fun t ht ↦ hy_deriv t (Ioo_subset_Icc_self ht))
      hpure (by rw [hy0]; exact hα0_neg)
    rwa [hy0] at hlife
  -- Sharp value ε* = 1 + M / α(r*, 0) gives T ≤ -1 / (α(r*, 0) + M).
  refine ⟨?_, hε_bound⟩
  set εStar : ℝ := 1 + M / α (rStar, 0)
  have hεStar_pos : 0 < εStar := by
    have hEq : εStar = (α (rStar, 0) + M) / α (rStar, 0) := by
      dsimp only [εStar]; field_simp [hα0_neg.ne]
    rw [hEq]
    exact div_pos_of_neg_of_neg hα0_plus_M_neg hα0_neg
  have hsharp := hε_bound εStar hεStar_pos le_rfl
  have hprod : εStar * α (rStar, 0) = α (rStar, 0) + M := by
    dsimp only [εStar]; field_simp [hα0_neg.ne]
  rwa [hprod] at hsharp

/-- Finite-time singularity lifespan bound for strongly compressive outward supersonic flows,
expressed directly in terms of `S₁ = sInf (c₁(·, 0) '' [a, ∞))` and
`S₂ = ‖c₂(·, 0)‖_{L^∞([a, ∞))}`. -/
theorem outward_supersonic_finite_time_singularity_eLpNorm {m K a T rStar : ℝ}
    {U : Set (ℝ × ℝ)} {ρ u ξ ψ : ℝ × ℝ → ℝ}
    (hT : 0 ≤ T) (hU : IsOpen U) (hm : 0 ≤ m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hξ : IsCharFlow (charSpeed1 K 3 ρ u) (Ici a) T U ξ)
    (hψ : IsCharFlow (charSpeed2 K 3 ρ u) (Ici a) T U ψ)
    (hS₁_pos : 0 < sInf ((fun r ↦ charSpeed1 K 3 ρ u (r, 0)) '' Ici a))
    (hc₁_bdd : BddBelow ((fun r ↦ charSpeed1 K 3 ρ u (r, 0)) '' Ici a))
    (hc₂_fin : eLpNorm (fun r ↦ charSpeed2 K 3 ρ u (r, 0)) ⊤ (volume.restrict (Ici a)) ≠ ⊤)
    (hα_init : ∀ r ∈ Ici a, gradAlpha m K 3 ρ u (r, 0) < 0)
    (hβ_init : ∀ r ∈ Ici a, gradBeta m K 3 ρ u (r, 0) < 0)
    (hrStar : rStar ∈ Ici a)
    (hstrong : gradAlpha m K 3 ρ u (rStar, 0) <
      -(m * ((eLpNorm (fun r ↦ charSpeed2 K 3 ρ u (r, 0)) ⊤
          (volume.restrict (Ici a))).toReal) ^ 2 /
        (2 * rStar * sInf ((fun r ↦ charSpeed1 K 3 ρ u (r, 0)) '' Ici a)))) :
    T ≤ -1 / (gradAlpha m K 3 ρ u (rStar, 0) +
      m * ((eLpNorm (fun r ↦ charSpeed2 K 3 ρ u (r, 0)) ⊤
          (volume.restrict (Ici a))).toReal) ^ 2 /
        (2 * rStar * sInf ((fun r ↦ charSpeed1 K 3 ρ u (r, 0)) '' Ici a))) := by
  have hinit_sub : ∀ r ∈ Ici a, (r, 0) ∈ U := fun r hr ↦ by
    have h0 := ((hξ.2 r hr).2 0 (left_mem_Icc.mpr hT)).1
    rwa [(hξ.2 r hr).1] at h0
  have hc2_cont : ContinuousOn (fun r ↦ charSpeed2 K 3 ρ u (r, 0)) (Ici a) :=
    (contDiffOn_charSpeed2_gamma_three hρ hu).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) hinit_sub
  exact (outward_supersonic_finite_time_singularity_lifespan hT hU hm hK hsol hρ hu hξ hψ
    hS₁_pos
    (fun r hr ↦ csInf_le hc₁_bdd ⟨r, hr, rfl⟩)
    (fun r hr ↦ le_eLpNorm_top_toReal_of_continuousOn_Ici hc2_cont hc₂_fin hr)
    hα_init hβ_init hrStar hstrong).1

/-- Impossibility of global smooth solutions under strong outward supersonic compression:
for fixed initial profiles `(ρ₀, u₀)` satisfying the strong-compression hypotheses on `[a, ∞)`,
no `C²` radially symmetric `γ = 3` Euler solution with characteristic flows on `[a, ∞) × [0, T]`
can exist for all `T > 0`. -/
theorem outward_supersonic_no_global_smooth_solution {m K a S₁ S₂ rStar : ℝ}
    {U : Set (ℝ × ℝ)} {ρ u : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hm : 0 ≤ m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hS₁_pos : 0 < S₁)
    (hc₁_ge : ∀ r ∈ Ici a, S₁ ≤ charSpeed1 K 3 ρ u (r, 0))
    (hc₂_le : ∀ r ∈ Ici a, charSpeed2 K 3 ρ u (r, 0) ≤ S₂)
    (hα_init : ∀ r ∈ Ici a, gradAlpha m K 3 ρ u (r, 0) < 0)
    (hβ_init : ∀ r ∈ Ici a, gradBeta m K 3 ρ u (r, 0) < 0)
    (hrStar : rStar ∈ Ici a)
    (hstrong : gradAlpha m K 3 ρ u (rStar, 0) < -(m * S₂ ^ 2 / (2 * rStar * S₁))) :
    ¬ (∀ T : ℝ, 0 < T → ∃ ξ ψ : ℝ × ℝ → ℝ,
      IsCharFlow (charSpeed1 K 3 ρ u) (Ici a) T U ξ ∧
      IsCharFlow (charSpeed2 K 3 ρ u) (Ici a) T U ψ) := by
  intro hglob
  set TStar : ℝ := -1 / (gradAlpha m K 3 ρ u (rStar, 0) + m * S₂ ^ 2 / (2 * rStar * S₁))
  have hTStar_pos : 0 < TStar := by
    dsimp only [TStar]
    exact div_pos_of_neg_of_neg (by norm_num) (by linarith [hstrong])
  obtain ⟨ξ, ψ, hξ, hψ⟩ := hglob (TStar + 1) (by linarith)
  have hle := (outward_supersonic_finite_time_singularity_lifespan (by linarith) hU hm hK hsol
    hρ hu hξ hψ hS₁_pos hc₁_ge hc₂_le hα_init hβ_init hrStar hstrong).1
  linarith

end Papers.arxiv_2603_09929
