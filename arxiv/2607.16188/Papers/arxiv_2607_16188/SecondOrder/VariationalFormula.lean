module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16188.Formulation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.ODE.Gronwall

/-!
# Second Variation of the Bolza Objective

Formalization of Appendix A, Section 1 (`\label{sec:appendix_second_order}`, lines 7–29) of
Pearson W. Miller, *"Optimal control of symmetry-breaking dynamics near criticality"*
(`arXiv:2607.16188`), under standard Lean axioms:

- Second variation quadratic form `secondVariation` along an extremal
  `(c_star_traj, p_star, u_star)`.
- First-order linearized trajectory equation `firstVariation_solves_linearizedODE` for smooth
  one-parameter trajectory variations.
- Exact second-order variational identity `secondDeriv_bolzaObjective_eq_secondVariation` (and its
  linearized-ODE corollary `secondDeriv_bolzaObjective_eq_secondVariation_of_linearizedODE`) via
  parametric differentiation under the interval integral and costate integration by parts.

## Main declarations

- `secondVariation`, `secondVariation_def`, `secondVariation_apply`
- `secondVariation_eq_total_sndFDeriv`
- `firstVariation_solves_linearizedODE`
- `secondDeriv_bolzaObjective_eq_secondVariation`
- `secondDeriv_bolzaObjective_eq_secondVariation_of_linearizedODE`

## Source correspondence

- `appendix.tex` (`\label{sec:appendix_second_order}`, lines 7–29): `secondVariation`,
  `firstVariation_solves_linearizedODE`, `secondDeriv_bolzaObjective_eq_secondVariation`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Matrix RealInnerProductSpace

namespace Papers.arxiv_2607_16188

/-! ### Section 1: Second Variation of the Bolza Objective -/

section SecondVariation

variable {n m : ℕ}

/-- Second variation quadratic form of the Bolza objective along `(c_star_traj, p_star, u_star)`
evaluated on state-control perturbations `(c_tilde, u_tilde)`. -/
noncomputable def secondVariation
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (p_star : ℝ → EuclideanSpace ℝ (Fin n)) (chi zeta eps T : ℝ)
    (c_star_traj : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (c_tilde : ℝ → EuclideanSpace ℝ (Fin n)) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ r z.1 z.2 eps
  chi * ‖c_tilde T‖ ^ 2 +
    ∫ t in (0 : ℝ)..T,
      (zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2 +
        inner ℝ (p_star t)
          (fderiv ℝ (fderiv ℝ F) (c_star_traj t, u_star t) (c_tilde t, 0) (c_tilde t, 0) +
            (2 : ℝ) •
              fderiv ℝ (fderiv ℝ F) (c_star_traj t, u_star t) (c_tilde t, 0) (0, u_tilde t) +
            fderiv ℝ (fderiv ℝ F) (c_star_traj t, u_star t) (0, u_tilde t) (0, u_tilde t)))

lemma secondVariation_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (p_star : ℝ → EuclideanSpace ℝ (Fin n)) (chi zeta eps T : ℝ)
    (c_star_traj : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (c_tilde : ℝ → EuclideanSpace ℝ (Fin n)) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) :
    secondVariation r p_star chi zeta eps T c_star_traj u_star c_tilde u_tilde =
      chi * ‖c_tilde T‖ ^ 2 +
        ∫ t in (0 : ℝ)..T,
          (zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2 +
            inner ℝ (p_star t)
              (fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ×
                  EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps))
                (c_star_traj t, u_star t) (c_tilde t, 0) (c_tilde t, 0) +
                (2 : ℝ) •
                  fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ×
                      EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps))
                    (c_star_traj t, u_star t) (c_tilde t, 0) (0, u_tilde t) +
                fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ×
                    EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps))
                  (c_star_traj t, u_star t) (0, u_tilde t) (0, u_tilde t))) := by rfl

@[simp, grind =]
lemma secondVariation_apply
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (p_star : ℝ → EuclideanSpace ℝ (Fin n)) (chi zeta eps T : ℝ)
    (c_star_traj : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (c_tilde : ℝ → EuclideanSpace ℝ (Fin n)) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) :
    secondVariation r p_star chi zeta eps T c_star_traj u_star c_tilde u_tilde =
      chi * ‖c_tilde T‖ ^ 2 +
        ∫ t in (0 : ℝ)..T,
          (zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2 +
            inner ℝ (p_star t)
              (fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ×
                  EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps))
                (c_star_traj t, u_star t) (c_tilde t, 0) (c_tilde t, 0) +
                (2 : ℝ) •
                  fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ×
                      EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps))
                    (c_star_traj t, u_star t) (c_tilde t, 0) (0, u_tilde t) +
                fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ×
                    EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps))
                  (c_star_traj t, u_star t) (0, u_tilde t) (0, u_tilde t))) := by rfl

private lemma sndFDeriv_prod_split {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E₁ × E₂ → F} {z : E₁ × E₂} (hg : ContDiffAt ℝ 2 g z) (v₁ : E₁) (v₂ : E₂) :
    fderiv ℝ (fderiv ℝ g) z (v₁, v₂) (v₁, v₂) =
      fderiv ℝ (fderiv ℝ g) z (v₁, 0) (v₁, 0) +
        (2 : ℝ) • fderiv ℝ (fderiv ℝ g) z (v₁, 0) (0, v₂) +
        fderiv ℝ (fderiv ℝ g) z (0, v₂) (0, v₂) := by
  let D := fderiv ℝ (fderiv ℝ g) z
  have hsplit : (v₁, v₂) = ((v₁, (0 : E₂)) + ((0 : E₁), v₂)) := by ext <;> simp
  have hsymm : D (0, v₂) (v₁, 0) = D (v₁, 0) (0, v₂) :=
    (hg.isSymmSndFDerivAt (by norm_num)).eq (0, v₂) (v₁, 0)
  calc D (v₁, v₂) (v₁, v₂)
      = D ((v₁, 0) + (0, v₂)) ((v₁, 0) + (0, v₂)) := by rw [hsplit]
    _ = D (v₁, 0) ((v₁, 0) + (0, v₂)) + D (0, v₂) ((v₁, 0) + (0, v₂)) := by
        rw [D.map_add, add_apply]
    _ = (D (v₁, 0) (v₁, 0) + D (v₁, 0) (0, v₂)) +
          (D (0, v₂) (v₁, 0) + D (0, v₂) (0, v₂)) := by rw [map_add, map_add]
    _ = D (v₁, 0) (v₁, 0) + (2 : ℝ) • D (v₁, 0) (0, v₂) + D (0, v₂) (0, v₂) := by
        rw [hsymm, two_smul]; abel

/-- For `C²` dynamics `r(·, ·, ε)` along `(c_star_traj, u_star)`, `secondVariation` agrees with
the joint second Fréchet derivative evaluated on `(c_tilde t, u_tilde t)`. -/
theorem secondVariation_eq_total_sndFDeriv
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {p_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta eps T : ℝ} (hT : 0 ≤ T)
    {c_star_traj : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {c_tilde : ℝ → EuclideanSpace ℝ (Fin n)} {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (hr_C2 : ∀ t ∈ Icc 0 T,
      ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        r z.1 z.2 eps) (c_star_traj t, u_star t)) :
    secondVariation r p_star chi zeta eps T c_star_traj u_star c_tilde u_tilde =
      chi * ‖c_tilde T‖ ^ 2 +
        ∫ t in (0 : ℝ)..T,
          (zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2 +
            inner ℝ (p_star t)
              (fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ×
                  EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps))
                (c_star_traj t, u_star t) (c_tilde t, u_tilde t) (c_tilde t, u_tilde t))) := by
  rw [secondVariation_apply]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  rw [sndFDeriv_prod_split (hr_C2 t ht) (c_tilde t) (u_tilde t)]

private lemma tube_ball_of_open_Icc {U_st : Set (ℝ × ℝ)} (hU : IsOpen U_st) {T : ℝ}
    (hT : 0 ≤ T) (hmem : ∀ t ∈ Icc 0 T, (0, t) ∈ U_st) :
    ∃ δ > 0, Metric.ball (0 : ℝ) δ ×ˢ Ioo (-δ) (T + δ) ⊆ U_st := by
  have hcomp : IsCompact (({(0 : ℝ)} : Set ℝ) ×ˢ Icc (0 : ℝ) T) :=
    isCompact_singleton.prod isCompact_Icc
  have hsub : ({(0 : ℝ)} : Set ℝ) ×ˢ Icc (0 : ℝ) T ⊆ U_st := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    simp only [mem_singleton_iff] at hs
    subst hs
    exact hmem t ht
  obtain ⟨δ, hδ_pos, hthick⟩ := hcomp.exists_thickening_subset_open hU hsub
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  refine hthick (Metric.mem_thickening_iff.mpr ?_)
  have hs_dist : dist s 0 < δ := by
    rw [Metric.mem_ball] at hs
    linarith
  rcases le_total t 0 with ht0 | ht0
  · refine ⟨(0, 0), ⟨rfl, left_mem_Icc.mpr hT⟩, ?_⟩
    change max (dist s 0) (dist t 0) < δ
    refine max_lt hs_dist ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonpos ht0]
    linarith [ht.1]
  · rcases le_total t T with htT | htT
    · refine ⟨(0, t), ⟨rfl, ⟨ht0, htT⟩⟩, ?_⟩
      change max (dist s 0) (dist t t) < δ
      rw [dist_self]
      exact max_lt hs_dist hδ_pos
    · refine ⟨(0, T), ⟨rfl, right_mem_Icc.mpr hT⟩, ?_⟩
      change max (dist s 0) (dist t T) < δ
      refine max_lt hs_dist ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htT)]
      linarith [ht.2]

private lemma tube_pair_mem_open {n m : ℕ} {U_r : Set (EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m))} (hU_r : IsOpen U_r)
    {c_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {u_star u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    {T δ₁ : ℝ} (hT : 0 ≤ T) (hδ₁ : 0 < δ₁)
    (hc_cont : ContinuousOn (fun q : ℝ × ℝ ↦ c_fam q.1 q.2)
      (Metric.ball (0 : ℝ) δ₁ ×ˢ Icc (0 : ℝ) T))
    (hu_star : ContinuousOn u_star (Icc 0 T)) (hu_tilde : ContinuousOn u_tilde (Icc 0 T))
    (hmem_r : ∀ t ∈ Icc 0 T, (c_fam 0 t, u_star t) ∈ U_r) :
    ∃ δ > 0, δ ≤ δ₁ ∧ ∀ s ∈ Metric.ball (0 : ℝ) δ, ∀ t ∈ Icc 0 T,
      (c_fam s t, u_star t + s • u_tilde t) ∈ U_r := by
  let S := Metric.ball (0 : ℝ) δ₁ ×ˢ Icc (0 : ℝ) T
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    fun q ↦ (c_fam q.1 q.2, u_star q.2 + q.1 • u_tilde q.2)
  have hΦ_cont : ContinuousOn Φ S := by
    refine hc_cont.prodMk ?_
    exact (hu_star.comp continuousOn_snd fun q (hq : q ∈ S) ↦ hq.2).add
      (continuousOn_fst.smul (hu_tilde.comp continuousOn_snd fun q (hq : q ∈ S) ↦ hq.2))
  have hpre : ∀ t : Icc (0 : ℝ) T, ∃ ρ > 0,
      Metric.ball ((0 : ℝ), t.1) ρ ∩ S ⊆ Φ ⁻¹' U_r := fun t ↦ by
    have h0t : (0, t.1) ∈ S := ⟨Metric.mem_ball_self hδ₁, t.2⟩
    have hmem_U : Φ (0, t.1) ∈ U_r := by simpa [Φ] using hmem_r t.1 t.2
    have hnhds : Φ ⁻¹' U_r ∈ 𝓝[S] (0, t.1) :=
      (hΦ_cont (0, t.1) h0t).preimage_mem_nhdsWithin (hU_r.mem_nhds hmem_U)
    exact Metric.mem_nhdsWithin_iff.mp hnhds
  choose ρ hρ_pos hρ_sub using hpre
  obtain ⟨t_fin, hcover⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc (0 : ℝ) T ↦ Metric.ball t.1 (ρ t)) (fun _ ↦ Metric.isOpen_ball)
    fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hρ_pos ⟨t, ht⟩)⟩
  have ht_ne : t_fin.Nonempty := by
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT
    have h0_cov := hcover h0_mem
    simp only [mem_iUnion, exists_prop] at h0_cov
    rcases h0_cov with ⟨t₀, ht₀, _⟩
    exact ⟨t₀, ht₀⟩
  let δ := min δ₁ (t_fin.inf' ht_ne ρ)
  have hδ_pos : 0 < δ := lt_min hδ₁ ((Finset.lt_inf'_iff ht_ne).mpr fun t _ ↦ hρ_pos t)
  refine ⟨δ, hδ_pos, min_le_left _ _, fun s hs t ht ↦ ?_⟩
  have ht_cov := hcover ht
  simp only [mem_iUnion, exists_prop] at ht_cov
  rcases ht_cov with ⟨t₀, ht₀_mem, ht_ball⟩
  have hδ_le_ρ : δ ≤ ρ t₀ := (min_le_right _ _).trans (Finset.inf'_le ρ ht₀_mem)
  have hs_ball : s ∈ Metric.ball (0 : ℝ) (ρ t₀) :=
    lt_of_lt_of_le (Metric.mem_ball.mp hs) hδ_le_ρ
  have hs_δ₁ : s ∈ Metric.ball (0 : ℝ) δ₁ :=
    lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _)
  have hq_mem : (s, t) ∈ Metric.ball ((0 : ℝ), t₀.1) (ρ t₀) ∩ S :=
    ⟨by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hs_ball ht_ball, hs_δ₁, ht⟩
  exact hρ_sub t₀ hq_mem

private lemma hasDerivAt_intervalIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G G' : ℝ → ℝ → E} {s₀ T δ : ℝ} (hT : 0 ≤ T)
    (hs₀ : s₀ ∈ Metric.ball (0 : ℝ) δ)
    (hG_cont : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 q.2) (Metric.closedBall (0 : ℝ) δ ×ˢ Icc 0 T))
    (hG'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ G' q.1 q.2) (Metric.closedBall (0 : ℝ) δ ×ˢ Icc 0 T))
    (hG_deriv : ∀ s ∈ Metric.closedBall (0 : ℝ) δ, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s' ↦ G s' t) (G' s t) s) :
    HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..T, G s t) (∫ t in (0 : ℝ)..T, G' s₀ t) s₀ := by
  have hK_comp : IsCompact (Metric.closedBall (0 : ℝ) δ ×ˢ Icc (0 : ℝ) T) :=
    (isCompact_closedBall (0 : ℝ) δ).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hG'_cont
  have hball_nhds : Metric.ball (0 : ℝ) δ ∈ 𝓝 s₀ := Metric.isOpen_ball.mem_nhds hs₀
  have hmeas_G : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (G s) (volume.restrict (Ι 0 T)) := by
    filter_upwards [hball_nhds] with s hs
    have hs_mem : s ∈ Metric.closedBall (0 : ℝ) δ := Metric.ball_subset_closedBall hs
    have hcont_s : ContinuousOn (G s) (Icc 0 T) :=
      hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hs_mem, ht⟩
    exact (hcont_s.mono (uIoc_of_le hT ▸ Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hs₀_mem : s₀ ∈ Metric.closedBall (0 : ℝ) δ := Metric.ball_subset_closedBall hs₀
  have hG_int : IntervalIntegrable (G s₀) volume 0 T :=
    (hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨hs₀_mem, ht⟩).intervalIntegrable_of_Icc hT
  have hG'_meas : AEStronglyMeasurable (G' s₀) (volume.restrict (Ι 0 T)) :=
    ((hG'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨hs₀_mem, ht⟩).mono (uIoc_of_le hT ▸ Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hbound : ∀ᵐ t ∂volume, t ∈ Ι 0 T → ∀ s ∈ Metric.ball (0 : ℝ) δ, ‖G' s t‖ ≤ C := by
    refine Eventually.of_forall fun t ht s hs ↦ ?_
    rw [uIoc_of_le hT] at ht
    exact hC (s, t) ⟨Metric.ball_subset_closedBall hs, Ioc_subset_Icc_self ht⟩
  have hdiff : ∀ᵐ t ∂volume, t ∈ Ι 0 T →
      ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun x ↦ G x t) (G' s t) s := by
    refine Eventually.of_forall fun t ht s hs ↦ ?_
    rw [uIoc_of_le hT] at ht
    exact hG_deriv s (Metric.ball_subset_closedBall hs) t (Ioc_subset_Icc_self ht)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hball_nhds hmeas_G hG_int hG'_meas hbound intervalIntegrable_const hdiff).2

private lemma c_fam_first_second_derivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c_fam : ℝ → ℝ → E} {U_st : Set (ℝ × ℝ)} (hU_st : IsOpen U_st)
    (hc_C2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ c_fam q.1 q.2) U_st) :
    let c₁ : ℝ → ℝ → E := fun s t ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ c_fam q.1 q.2) (s, t) (1, 0)
    let c₂ : ℝ → ℝ → E := fun s t ↦
      fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ c_fam q.1 q.2)) (s, t) (1, 0) (1, 0)
    (∀ q ∈ U_st, HasDerivAt (fun s' ↦ c_fam s' q.2) (c₁ q.1 q.2) q.1) ∧
    (∀ q ∈ U_st, c₁ q.1 q.2 = deriv (fun s' ↦ c_fam s' q.2) q.1) ∧
    (∀ q ∈ U_st, HasDerivAt (fun s' ↦ c₁ s' q.2) (c₂ q.1 q.2) q.1) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ c₁ q.1 q.2) U_st ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ c₂ q.1 q.2) U_st := by
  let Φ : ℝ × ℝ → E := fun q ↦ c_fam q.1 q.2
  let c₁ : ℝ → ℝ → E := fun s t ↦ fderiv ℝ Φ (s, t) (1, 0)
  let c₂ : ℝ → ℝ → E := fun s t ↦ fderiv ℝ (fderiv ℝ Φ) (s, t) (1, 0) (1, 0)
  have hc₁_deriv : ∀ q ∈ U_st, HasDerivAt (fun s' ↦ c_fam s' q.2) (c₁ q.1 q.2) q.1 := by
    intro q hq
    have hΦ_at : ContDiffAt ℝ 2 Φ q := hc_C2.contDiffAt (hU_st.mem_nhds hq)
    have hdiff : HasFDerivAt Φ (fderiv ℝ Φ q) q :=
      (hΦ_at.differentiableAt (by norm_num)).hasFDerivAt
    have hinl : HasDerivAt (fun s' : ℝ ↦ (s', q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hcomp := hdiff.comp_hasDerivAt q.1 hinl
    exact hcomp.congr_deriv rfl
  have hc₁_eq : ∀ q ∈ U_st, c₁ q.1 q.2 = deriv (fun s' ↦ c_fam s' q.2) q.1 :=
    fun q hq ↦ (hc₁_deriv q hq).deriv.symm
  have hc₂_deriv : ∀ q ∈ U_st, HasDerivAt (fun s' ↦ c₁ s' q.2) (c₂ q.1 q.2) q.1 := by
    intro q hq
    have hΦ_at : ContDiffAt ℝ 2 Φ q := hc_C2.contDiffAt (hU_st.mem_nhds hq)
    have hDf_at : DifferentiableAt ℝ (fderiv ℝ Φ) q :=
      (hΦ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hinl : HasDerivAt (fun s' : ℝ ↦ (s', q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hcomp := hDf_at.hasFDerivAt.comp_hasDerivAt q.1 hinl
    refine (hcomp.clm_apply (hasDerivAt_const q.1 ((1 : ℝ), (0 : ℝ)))).congr_deriv ?_
    change fderiv ℝ (fderiv ℝ Φ) q (1, 0) (1, 0) + fderiv ℝ Φ q 0 = c₂ q.1 q.2
    rw [map_zero, add_zero]
  have hDf_cont : ContinuousOn (fderiv ℝ Φ) U_st :=
    (hc_C2.fderiv_of_isOpen hU_st (m := 1) (by norm_num)).continuousOn
  have hD2f_cont : ContinuousOn (fderiv ℝ (fderiv ℝ Φ)) U_st := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ Φ) U_st :=
      hc_C2.fderiv_of_isOpen hU_st (m := 1) (by norm_num)
    exact (h1.fderiv_of_isOpen hU_st (m := 0) (by norm_num)).continuousOn
  have hc₁_cont : ContinuousOn (fun q : ℝ × ℝ ↦ c₁ q.1 q.2) U_st :=
    hDf_cont.clm_apply continuousOn_const
  have hc₂_cont : ContinuousOn (fun q : ℝ × ℝ ↦ c₂ q.1 q.2) U_st :=
    (hD2f_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  exact ⟨hc₁_deriv, hc₁_eq, hc₂_deriv, hc₁_cont, hc₂_cont⟩

/-- The `s = 0` state variation `t ↦ deriv (fun s ↦ c_fam s t) 0` of a `C²` state-control family
solving `∂_t c_fam(s, t) = r(c_fam(s, t), u_star t + s • u_tilde t, ε)` with `c_fam s 0 = c₀`
solves the linearized state ODE with zero initial condition. -/
theorem firstVariation_solves_linearizedODE
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {eps T : ℝ} {c₀ : EuclideanSpace ℝ (Fin n)}
    {c_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {u_star u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    {U_r : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hU_r : IsOpen U_r)
    (hr_C1 : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      r z.1 z.2 eps) U_r)
    {U_st : Set (ℝ × ℝ)} (hU_st : IsOpen U_st) (hmem_st : ∀ t ∈ Icc 0 T, (0, t) ∈ U_st)
    (hc_fam_C2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ c_fam q.1 q.2) U_st)
    (hmem_r : ∀ t ∈ Icc 0 T, (c_fam 0 t, u_star t) ∈ U_r)
    (hc_fam_traj : ∀ᶠ s in 𝓝 (0 : ℝ),
      IsStateTrajectory r eps T c₀ (c_fam s) (fun t ↦ u_star t + s • u_tilde t)) :
    let c_tilde : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ deriv (fun s ↦ c_fam s t) 0
    c_tilde 0 = 0 ∧ ContinuousOn c_tilde (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt c_tilde
        (fderiv ℝ (fun x ↦ r x (u_star t) eps) (c_fam 0 t) (c_tilde t) +
          fderiv ℝ (fun v ↦ r (c_fam 0 t) v eps) (u_star t) (u_tilde t)) t := by
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := fun q ↦ c_fam q.1 q.2
  let c_tilde : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ deriv (fun s ↦ c_fam s t) 0
  obtain ⟨hc₁_deriv, hc₁_eq, _, hc₁_cont, _⟩ := c_fam_first_second_derivs hU_st hc_fam_C2
  have h0_const : (fun s ↦ c_fam s 0) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ c₀ :=
    hc_fam_traj.mono fun s hs ↦ (isStateTrajectory_iff.mp hs).1
  have hc_tilde_0 : c_tilde 0 = 0 := by
    dsimp only [c_tilde]
    rw [h0_const.deriv_eq, deriv_const]
  have hc_tilde_cont : ContinuousOn c_tilde (Icc 0 T) := by
    refine (hc₁_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ hmem_st t ht).congr ?_
    intro t ht
    exact (hc₁_eq (0, t) (hmem_st t ht)).symm
  refine ⟨hc_tilde_0, hc_tilde_cont, fun t ht ↦ ?_⟩
  have h0t_mem : (0, t) ∈ U_st := hmem_st t (Ioo_subset_Icc_self ht)
  have hΦ_at : ContDiffAt ℝ 2 Φ (0, t) := hc_fam_C2.contDiffAt (hU_st.mem_nhds h0t_mem)
  have hDf_at : DifferentiableAt ℝ (fderiv ℝ Φ) (0, t) :=
    (hΦ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdt_c1 : HasDerivAt c_tilde (fderiv ℝ (fderiv ℝ Φ) (0, t) (0, 1) (1, 0)) t := by
    have hev_eq : (fun τ ↦ c_tilde τ) =ᶠ[𝓝 t]
        (fun τ ↦ fderiv ℝ Φ (0, τ) (1, 0)) := by
      have hnhds : (fun τ : ℝ ↦ (0, τ)) ⁻¹' U_st ∈ 𝓝 t :=
        (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
          (hU_st.mem_nhds h0t_mem)
      filter_upwards [hnhds] with τ hτ
      exact (hc₁_eq (0, τ) hτ).symm
    have hcomp := hDf_at.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
    refine ((hcomp.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))).congr_deriv
      ?_).congr_of_eventuallyEq hev_eq
    change fderiv ℝ (fderiv ℝ Φ) (0, t) (0, 1) (1, 0) + fderiv ℝ Φ (0, t) 0 =
      fderiv ℝ (fderiv ℝ Φ) (0, t) (0, 1) (1, 0)
    rw [map_zero, add_zero]
  have hsymm : fderiv ℝ (fderiv ℝ Φ) (0, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ Φ) (0, t) (1, 0) (0, 1) :=
    (hΦ_at.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)
  have hds_dt : HasDerivAt (fun s ↦ fderiv ℝ Φ (s, t) (0, 1))
      (fderiv ℝ (fderiv ℝ Φ) (0, t) (1, 0) (0, 1)) 0 := by
    have hcomp := hDf_at.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
    refine (hcomp.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (1 : ℝ)))).congr_deriv ?_
    change fderiv ℝ (fderiv ℝ Φ) (0, t) (1, 0) (0, 1) + fderiv ℝ Φ (0, t) 0 =
      fderiv ℝ (fderiv ℝ Φ) (0, t) (1, 0) (0, 1)
    rw [map_zero, add_zero]
  have hev_ode : (fun s ↦ fderiv ℝ Φ (s, t) (0, 1)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s ↦ r (c_fam s t) (u_star t + s • u_tilde t) eps) := by
    have hnhds : (fun s : ℝ ↦ (s, t)) ⁻¹' U_st ∈ 𝓝 (0 : ℝ) :=
      (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
        (hU_st.mem_nhds h0t_mem)
    filter_upwards [hc_fam_traj, hnhds] with s hs_traj hs_U
    have hΦ_s : ContDiffAt ℝ 2 Φ (s, t) := hc_fam_C2.contDiffAt (hU_st.mem_nhds hs_U)
    have h1 : HasDerivAt (fun τ ↦ c_fam s τ) (fderiv ℝ Φ (s, t) (0, 1)) t := by
      have hdiff := (hΦ_s.differentiableAt (by norm_num)).hasFDerivAt
      exact (hdiff.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).congr_deriv
        rfl
    have h2 : HasDerivAt (fun τ ↦ c_fam s τ)
        (r (c_fam s t) (u_star t + s • u_tilde t) eps) t :=
      ((isStateTrajectory_iff.mp hs_traj).2.2 t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    exact h1.unique h2
  have hr_at : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps)
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps)
        (c_fam 0 t, u_star t)) (c_fam 0 t, u_star t) :=
    ((hr_C1.contDiffAt (hU_r.mem_nhds (hmem_r t (Ioo_subset_Icc_self ht)))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hc_s : HasDerivAt (fun s ↦ c_fam s t) (c_tilde t) 0 := by
    have h := hc₁_deriv (0, t) h0t_mem
    rwa [hc₁_eq (0, t) h0t_mem] at h
  have hu_s : HasDerivAt (fun s : ℝ ↦ u_star t + s • u_tilde t) (u_tilde t) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u_tilde t)).const_add (u_star t)
  have hds_rhs : HasDerivAt (fun s ↦ r (c_fam s t) (u_star t + s • u_tilde t) eps)
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps)
        (c_fam 0 t, u_star t) (c_tilde t, u_tilde t)) 0 := by
    have hr_at' : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps)
        (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps)
          (c_fam 0 t, u_star t)) (c_fam 0 t, u_star t + (0 : ℝ) • u_tilde t) := by
      simpa only [zero_smul, add_zero] using hr_at
    exact hr_at'.comp_hasDerivAt (0 : ℝ) (hc_s.prodMk hu_s)
  have hderiv_eq : fderiv ℝ (fderiv ℝ Φ) (0, t) (0, 1) (1, 0) =
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps)
        (c_fam 0 t, u_star t) (c_tilde t, u_tilde t) := by
    rw [hsymm]
    exact (hds_dt.congr_of_eventuallyEq hev_ode.symm).unique hds_rhs
  have hsplit : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      r z.1 z.2 eps) (c_fam 0 t, u_star t) (c_tilde t, u_tilde t) =
      fderiv ℝ (fun x ↦ r x (u_star t) eps) (c_fam 0 t) (c_tilde t) +
        fderiv ℝ (fun v ↦ r (c_fam 0 t) v eps) (u_star t) (u_tilde t) := by
    have hx_fd : fderiv ℝ (fun x ↦ r x (u_star t) eps) (c_fam 0 t) =
        (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps)
          (c_fam 0 t, u_star t)).comp (.inl ℝ _ _) := by
      change fderiv ℝ ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          r z.1 z.2 eps) ∘ fun x ↦ (x, u_star t)) (c_fam 0 t) = _
      exact (hr_at.comp (c_fam 0 t) (hasFDerivAt_prodMk_left (c_fam 0 t) (u_star t))).fderiv
    have hv_fd : fderiv ℝ (fun v ↦ r (c_fam 0 t) v eps) (u_star t) =
        (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ r z.1 z.2 eps)
          (c_fam 0 t, u_star t)).comp (.inr ℝ _ _) := by
      change fderiv ℝ ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          r z.1 z.2 eps) ∘ fun v ↦ (c_fam 0 t, v)) (u_star t) = _
      exact (hr_at.comp (u_star t) (hasFDerivAt_prodMk_right (c_fam 0 t) (u_star t))).fderiv
    rw [hx_fd, hv_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← map_add]
    congr 1; ext <;> simp
  rw [hderiv_eq, hsplit] at hdt_c1
  exact hdt_c1

/-- **Second variation formula for the Bolza objective**: for any `C²` state family `c_fam`
solving `∂_t c_fam(s, t) = r(c_fam(s, t), u_star t + s • u_tilde t, ε)` with `c_fam s 0 = c₀`,
if `(c_star_traj := c_fam 0, p_star, u_star)` satisfies the Pontryagin adjoint ODE and terminal
transversality `p_star T = χ • (c_star_traj T - c_target T)`, then the second `s`-derivative
of `bolzaObjective` at `s = 0` equals `secondVariation` identically (the `∂_s² c_fam` terms
cancel after adding the costate-ODE pairing and integrating by parts). -/
theorem secondDeriv_bolzaObjective_eq_secondVariation
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_target : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta eps T : ℝ} (hT : 0 ≤ T)
    {c₀ : EuclideanSpace ℝ (Fin n)}
    {c_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {p_star : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_star u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    {c_tilde : ℝ → EuclideanSpace ℝ (Fin n)}
    {U_r : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hU_r : IsOpen U_r)
    (hr_C2 : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      r z.1 z.2 eps) U_r)
    {U_st : Set (ℝ × ℝ)} (hU_st : IsOpen U_st) (hmem_st : ∀ t ∈ Icc 0 T, (0, t) ∈ U_st)
    (hc_fam_C2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ c_fam q.1 q.2) U_st)
    (hc_target : ContinuousOn c_target (Icc 0 T))
    (hu_star : ContinuousOn u_star (Icc 0 T)) (hu_tilde : ContinuousOn u_tilde (Icc 0 T))
    (hmem_r : ∀ t ∈ Icc 0 T, (c_fam 0 t, u_star t) ∈ U_r)
    (hc_fam_traj : ∀ᶠ s in 𝓝 (0 : ℝ),
      IsStateTrajectory r eps T c₀ (c_fam s) (fun t ↦ u_star t + s • u_tilde t))
    (hp_cont : ContinuousOn p_star (Icc 0 T))
    (hp_ode : ∀ t ∈ Ioo 0 T, HasDerivAt p_star
      (-((fderiv ℝ (fun x ↦ r x (u_star t) eps) (c_fam 0 t)).adjoint (p_star t)) -
        zeta • (c_fam 0 t - c_target t)) t)
    (hp_term : p_star T = chi • (c_fam 0 T - c_target T))
    (hc_tilde : ∀ t ∈ Icc 0 T, c_tilde t = deriv (fun s ↦ c_fam s t) 0) :
    deriv (fun s ↦ deriv (fun s' ↦
        bolzaObjective c_target chi zeta T (c_fam s') (fun t ↦ u_star t + s' • u_tilde t)) s) 0 =
      secondVariation r p_star chi zeta eps T (c_fam 0) u_star c_tilde u_tilde := by
  let En := EuclideanSpace ℝ (Fin n)
  let Em := EuclideanSpace ℝ (Fin m)
  let F : En × Em → En := fun z ↦ r z.1 z.2 eps
  let Φ : ℝ × ℝ → En := fun q ↦ c_fam q.1 q.2
  obtain ⟨δ₁, hδ₁_pos, htube₁⟩ := tube_ball_of_open_Icc hU_st hT hmem_st
  have hc_cont_tube : ContinuousOn Φ (Metric.ball 0 δ₁ ×ˢ Icc 0 T) :=
    hc_fam_C2.continuousOn.mono fun q hq ↦ htube₁ ⟨hq.1,
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr hδ₁_pos) hq.2.1,
        lt_of_le_of_lt hq.2.2 (lt_add_of_pos_right T hδ₁_pos)⟩⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hmem_tube⟩ :=
    tube_pair_mem_open hU_r hT hδ₁_pos hc_cont_tube hu_star hu_tilde hmem_r
  rw [Metric.eventually_nhds_iff] at hc_fam_traj
  obtain ⟨δ₃, hδ₃_pos, htraj_ball⟩ := hc_fam_traj
  let δ := min (δ₂ / 2) (δ₃ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₂_pos) (half_pos hδ₃_pos)
  have hcb_sub_ball2 : Metric.closedBall (0 : ℝ) δ ⊆ Metric.ball (0 : ℝ) δ₂ := fun s hs ↦
    lt_of_le_of_lt (Metric.mem_closedBall.mp hs)
      ((min_le_left _ _).trans_lt (half_lt_self hδ₂_pos))
  have hcb_sub_ball3 : Metric.closedBall (0 : ℝ) δ ⊆ Metric.ball (0 : ℝ) δ₃ := fun s hs ↦
    lt_of_le_of_lt (Metric.mem_closedBall.mp hs)
      ((min_le_right _ _).trans_lt (half_lt_self hδ₃_pos))
  have hcb_sub_Ust : Metric.closedBall (0 : ℝ) δ ×ˢ Icc (0 : ℝ) T ⊆ U_st := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hs1 : s ∈ Metric.ball (0 : ℝ) δ₁ :=
      lt_of_lt_of_le (Metric.mem_ball.mp (hcb_sub_ball2 hs)) hδ₂_le
    exact htube₁ ⟨hs1, ⟨lt_of_lt_of_le (neg_lt_zero.mpr hδ₁_pos) ht.1,
      lt_of_le_of_lt ht.2 (lt_add_of_pos_right T hδ₁_pos)⟩⟩
  obtain ⟨hc₁_deriv, hc₁_eq, hc₂_deriv, hc₁_cont, hc₂_cont⟩ :=
    c_fam_first_second_derivs hU_st hc_fam_C2
  let c₁ : ℝ → ℝ → En := fun s t ↦ fderiv ℝ Φ (s, t) (1, 0)
  let c₂ : ℝ → ℝ → En := fun s t ↦ fderiv ℝ (fderiv ℝ Φ) (s, t) (1, 0) (1, 0)
  let p_dot : ℝ → En := fun t ↦
    -((fderiv ℝ (fun x ↦ r x (u_star t) eps) (c_fam 0 t)).adjoint (p_star t)) -
      zeta • (c_fam 0 t - c_target t)
  have hDf_cont : ContinuousOn (fderiv ℝ F) U_r :=
    (hr_C2.fderiv_of_isOpen hU_r (m := 1) (by norm_num)).continuousOn
  have hD2f_cont : ContinuousOn (fderiv ℝ (fderiv ℝ F)) U_r :=
    ((hr_C2.fderiv_of_isOpen hU_r (m := 1) (by norm_num)).fderiv_of_isOpen hU_r (m := 0)
      (by norm_num)).continuousOn
  have hp_dot_cont : ContinuousOn p_dot (Icc 0 T) := by
    have h_inl : ContinuousOn
        (fun t ↦ ((fderiv ℝ F (c_fam 0 t, u_star t)).comp (.inl ℝ En Em)).adjoint (p_star t))
        (Icc 0 T) := by
      have hcomp_fderiv : ContinuousOn (fun t ↦ fderiv ℝ F (c_fam 0 t, u_star t)) (Icc 0 T) :=
        hDf_cont.comp ((hc_cont_tube.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨Metric.mem_ball_self hδ₁_pos, ht⟩).prodMk hu_star)
          fun t ht ↦ hmem_r t ht
      have hL : ContinuousOn (fun t ↦ (fderiv ℝ F (c_fam 0 t, u_star t)).comp (.inl ℝ En Em))
          (Icc 0 T) :=
        ((ContinuousLinearMap.compL ℝ En (En × Em) En).flip (.inl ℝ En Em)).continuous
          |>.comp_continuousOn hcomp_fderiv
      exact (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hL).clm_apply hp_cont
    have hc0_cont : ContinuousOn (c_fam 0) (Icc 0 T) :=
      hc_cont_tube.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨Metric.mem_ball_self hδ₁_pos, ht⟩
    refine ((h_inl.neg).sub ((continuousOn_const (c := zeta)).smul
      (hc0_cont.sub hc_target))).congr ?_
    intro t ht
    dsimp only [p_dot]
    have hr_at := ((hr_C2.contDiffAt (hU_r.mem_nhds (hmem_r t ht))).differentiableAt
      (by norm_num)).hasFDerivAt
    have hdx : fderiv ℝ (fun x ↦ r x (u_star t) eps) (c_fam 0 t) =
        (fderiv ℝ F (c_fam 0 t, u_star t)).comp (.inl ℝ En Em) := by
      change fderiv ℝ (F ∘ fun x ↦ (x, u_star t)) (c_fam 0 t) = _
      exact (hr_at.comp (c_fam 0 t) (hasFDerivAt_prodMk_left (c_fam 0 t) (u_star t))).fderiv
    rw [hdx]; rfl
  let G : ℝ → ℝ → ℝ := fun s t ↦
    (1 / 2 : ℝ) * (zeta * ‖c_fam s t - c_target t‖ ^ 2 + ‖u_star t + s • u_tilde t‖ ^ 2) +
      inner ℝ (p_star t) (r (c_fam s t) (u_star t + s • u_tilde t) eps) +
      inner ℝ (p_dot t) (c_fam s t)
  let G₁ : ℝ → ℝ → ℝ := fun s t ↦
    zeta * inner ℝ (c_fam s t - c_target t) (c₁ s t) +
      inner ℝ (u_star t + s • u_tilde t) (u_tilde t) +
      inner ℝ (p_star t) (fderiv ℝ F (c_fam s t, u_star t + s • u_tilde t) (c₁ s t, u_tilde t)) +
      inner ℝ (p_dot t) (c₁ s t)
  let G₂ : ℝ → ℝ → ℝ := fun s t ↦
    zeta * (‖c₁ s t‖ ^ 2 + inner ℝ (c_fam s t - c_target t) (c₂ s t)) + ‖u_tilde t‖ ^ 2 +
      inner ℝ (p_star t)
        (fderiv ℝ (fderiv ℝ F) (c_fam s t, u_star t + s • u_tilde t)
            (c₁ s t, u_tilde t) (c₁ s t, u_tilde t) +
          fderiv ℝ F (c_fam s t, u_star t + s • u_tilde t) (c₂ s t, 0)) +
      inner ℝ (p_dot t) (c₂ s t)
  let B : ℝ → ℝ := fun s ↦
    (chi / 2 : ℝ) * ‖c_fam s T - c_target T‖ ^ 2 - inner ℝ (p_star T) (c_fam s T) +
      inner ℝ (p_star 0) c₀
  let L_aug : ℝ → ℝ := fun s ↦ B s + ∫ t in (0 : ℝ)..T, G s t
  have hJ_eq_aug : ∀ s ∈ Metric.ball (0 : ℝ) δ,
      bolzaObjective c_target chi zeta T (c_fam s) (fun t ↦ u_star t + s • u_tilde t) =
        L_aug s := by
    intro s hs
    have hs_cb : s ∈ Metric.closedBall (0 : ℝ) δ := Metric.ball_subset_closedBall hs
    have hs_traj := htraj_ball (hcb_sub_ball3 hs_cb)
    obtain ⟨hs_init, hs_c_cont, hs_ode⟩ := isStateTrajectory_iff.mp hs_traj
    have hu_s_cont : ContinuousOn (fun t ↦ u_star t + s • u_tilde t) (Icc 0 T) :=
      hu_star.add ((continuousOn_const (c := s)).smul hu_tilde)
    have hr_s_cont : ContinuousOn (fun t ↦ r (c_fam s t) (u_star t + s • u_tilde t) eps)
        (Icc 0 T) :=
      hr_C2.continuousOn.comp (hs_c_cont.prodMk hu_s_cont)
        fun t ht ↦ hmem_tube s (hcb_sub_ball2 hs_cb) t ht
    have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset (F := ∅) hT
      hs_c_cont hp_cont (hr_s_cont.intervalIntegrable_of_Icc hT)
      (hp_dot_cont.intervalIntegrable_of_Icc hT)
      (fun t ht ↦ (hs_ode t (Ioo_subset_Icc_self ht.1)).hasDerivAt (Icc_mem_nhds ht.1.1 ht.1.2))
      (fun t ht ↦ hp_ode t ht.1)
    rw [hs_init] at hibp
    have h_int1 : IntervalIntegrable
        (fun t ↦ (1 / 2 : ℝ) * (zeta * ‖c_fam s t - c_target t‖ ^ 2 +
          ‖u_star t + s • u_tilde t‖ ^ 2)) volume 0 T :=
      ((continuousOn_const (c := (1 / 2 : ℝ))).mul (((continuousOn_const (c := zeta)).mul
        ((hs_c_cont.sub hc_target).norm.pow 2)).add
        (hu_s_cont.norm.pow 2))).intervalIntegrable_of_Icc hT
    have h_int2 : IntervalIntegrable
        (fun t ↦ inner ℝ (p_star t) (r (c_fam s t) (u_star t + s • u_tilde t) eps) +
          inner ℝ (p_dot t) (c_fam s t)) volume 0 T :=
      intervalIntegral.intervalIntegrable_inner_add_of_continuousOn hT hs_c_cont hp_cont
        (hr_s_cont.intervalIntegrable_of_Icc hT) (hp_dot_cont.intervalIntegrable_of_Icc hT)
    rw [bolzaObjective_apply]
    dsimp only [L_aug, B, G]
    have hsum : (∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * (zeta * ‖c_fam s t - c_target t‖ ^ 2 +
          ‖u_star t + s • u_tilde t‖ ^ 2) +
          inner ℝ (p_star t) (r (c_fam s t) (u_star t + s • u_tilde t) eps) +
          inner ℝ (p_dot t) (c_fam s t))) =
        (∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * (zeta * ‖c_fam s t - c_target t‖ ^ 2 +
          ‖u_star t + s • u_tilde t‖ ^ 2)) +
          (inner ℝ (p_star T) (c_fam s T) - inner ℝ (p_star 0) c₀) := by
      have heq_f : (fun t ↦ (1 / 2 : ℝ) * (zeta * ‖c_fam s t - c_target t‖ ^ 2 +
            ‖u_star t + s • u_tilde t‖ ^ 2) +
            inner ℝ (p_star t) (r (c_fam s t) (u_star t + s • u_tilde t) eps) +
            inner ℝ (p_dot t) (c_fam s t)) =
          fun t ↦ (1 / 2 : ℝ) * (zeta * ‖c_fam s t - c_target t‖ ^ 2 +
            ‖u_star t + s • u_tilde t‖ ^ 2) +
            (inner ℝ (p_star t) (r (c_fam s t) (u_star t + s • u_tilde t) eps) +
              inner ℝ (p_dot t) (c_fam s t)) := funext fun _ ↦ add_assoc _ _ _
      rw [heq_f, intervalIntegral.integral_add h_int1 h_int2, hibp]
    rw [hsum]
    ring
  let K_prod := Metric.closedBall (0 : ℝ) δ ×ˢ Icc (0 : ℝ) T
  have hc_cont_K : ContinuousOn (fun q : ℝ × ℝ ↦ c_fam q.1 q.2) K_prod :=
    hc_fam_C2.continuousOn.mono hcb_sub_Ust
  have hc₁_cont_K : ContinuousOn (fun q : ℝ × ℝ ↦ c₁ q.1 q.2) K_prod :=
    hc₁_cont.mono hcb_sub_Ust
  have hc₂_cont_K : ContinuousOn (fun q : ℝ × ℝ ↦ c₂ q.1 q.2) K_prod :=
    hc₂_cont.mono hcb_sub_Ust
  have hu_pair_cont_K : ContinuousOn (fun q : ℝ × ℝ ↦ u_star q.2 + q.1 • u_tilde q.2) K_prod :=
    (hu_star.comp continuousOn_snd fun _ (hq : _ ∈ K_prod) ↦ hq.2).add
      (continuousOn_fst.smul (hu_tilde.comp continuousOn_snd fun _ (hq : _ ∈ K_prod) ↦ hq.2))
  have hpair_mem_U : ∀ q ∈ K_prod, (c_fam q.1 q.2, u_star q.2 + q.1 • u_tilde q.2) ∈ U_r :=
    fun q hq ↦ hmem_tube q.1 (hcb_sub_ball2 hq.1) q.2 hq.2
  have hDf_K : ContinuousOn
      (fun q : ℝ × ℝ ↦ fderiv ℝ F (c_fam q.1 q.2, u_star q.2 + q.1 • u_tilde q.2)) K_prod :=
    hDf_cont.comp (hc_cont_K.prodMk hu_pair_cont_K) hpair_mem_U
  have hD2f_K : ContinuousOn
      (fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ F) (c_fam q.1 q.2, u_star q.2 + q.1 • u_tilde q.2))
      K_prod :=
    hD2f_cont.comp (hc_cont_K.prodMk hu_pair_cont_K) hpair_mem_U
  have hct_K : ContinuousOn (fun q : ℝ × ℝ ↦ c_target q.2) K_prod :=
    hc_target.comp continuousOn_snd fun _ (hq : _ ∈ K_prod) ↦ hq.2
  have hut_K : ContinuousOn (fun q : ℝ × ℝ ↦ u_tilde q.2) K_prod :=
    hu_tilde.comp continuousOn_snd fun _ (hq : _ ∈ K_prod) ↦ hq.2
  have hp_K : ContinuousOn (fun q : ℝ × ℝ ↦ p_star q.2) K_prod :=
    hp_cont.comp continuousOn_snd fun _ (hq : _ ∈ K_prod) ↦ hq.2
  have hpdot_K : ContinuousOn (fun q : ℝ × ℝ ↦ p_dot q.2) K_prod :=
    hp_dot_cont.comp continuousOn_snd fun _ (hq : _ ∈ K_prod) ↦ hq.2
  have hG_cont : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 q.2) K_prod := by
    have hr_K : ContinuousOn
        (fun q : ℝ × ℝ ↦ r (c_fam q.1 q.2) (u_star q.2 + q.1 • u_tilde q.2) eps) K_prod :=
      hr_C2.continuousOn.comp (hc_cont_K.prodMk hu_pair_cont_K) hpair_mem_U
    exact ((continuousOn_const (c := (1 / 2 : ℝ))).mul (((continuousOn_const (c := zeta)).mul
      ((hc_cont_K.sub hct_K).norm.pow 2)).add (hu_pair_cont_K.norm.pow 2))).add
      (hp_K.inner hr_K) |>.add (hpdot_K.inner hc_cont_K)
  have hG₁_cont : ContinuousOn (fun q : ℝ × ℝ ↦ G₁ q.1 q.2) K_prod := by
    have hcu_K : ContinuousOn (fun q : ℝ × ℝ ↦ (c₁ q.1 q.2, u_tilde q.2)) K_prod :=
      hc₁_cont_K.prodMk hut_K
    exact ((continuousOn_const (c := zeta)).mul ((hc_cont_K.sub hct_K).inner hc₁_cont_K)).add
      (hu_pair_cont_K.inner hut_K) |>.add
      (hp_K.inner (hDf_K.clm_apply hcu_K)) |>.add (hpdot_K.inner hc₁_cont_K)
  have hG₂_cont : ContinuousOn (fun q : ℝ × ℝ ↦ G₂ q.1 q.2) K_prod := by
    have hcu_K : ContinuousOn (fun q : ℝ × ℝ ↦ (c₁ q.1 q.2, u_tilde q.2)) K_prod :=
      hc₁_cont_K.prodMk hut_K
    have hc20_K : ContinuousOn (fun q : ℝ × ℝ ↦ (c₂ q.1 q.2, (0 : Em))) K_prod :=
      hc₂_cont_K.prodMk continuousOn_const
    exact ((continuousOn_const (c := zeta)).mul ((hc₁_cont_K.norm.pow 2).add
      ((hc_cont_K.sub hct_K).inner hc₂_cont_K))).add (hut_K.norm.pow 2) |>.add
      (hp_K.inner (((hD2f_K.clm_apply hcu_K).clm_apply hcu_K).add (hDf_K.clm_apply hc20_K))) |>.add
      (hpdot_K.inner hc₂_cont_K)
  have hG_deriv : ∀ s ∈ Metric.closedBall (0 : ℝ) δ, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s' ↦ G s' t) (G₁ s t) s := by
    intro s hs t ht
    have hst_U : (s, t) ∈ U_st := hcb_sub_Ust ⟨hs, ht⟩
    have hc_d : HasDerivAt (fun s' ↦ c_fam s' t) (c₁ s t) s := hc₁_deriv (s, t) hst_U
    have hu_d : HasDerivAt (fun s' ↦ u_star t + s' • u_tilde t) (u_tilde t) s := by
      simpa using ((hasDerivAt_id s).smul_const (u_tilde t)).const_add (u_star t)
    have hnorm_c : HasDerivAt (fun s' ↦ ‖c_fam s' t - c_target t‖ ^ 2)
        (2 * inner ℝ (c_fam s t - c_target t) (c₁ s t)) s := by
      have hd := (hc_d.sub_const (c_target t)).inner ℝ (hc_d.sub_const (c_target t))
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s' ↦
        (real_inner_self_eq_norm_sq _).symm)).congr_deriv ?_
      rw [real_inner_comm (c₁ s t), two_mul]
    have hnorm_u : HasDerivAt (fun s' ↦ ‖u_star t + s' • u_tilde t‖ ^ 2)
        (2 * inner ℝ (u_star t + s • u_tilde t) (u_tilde t)) s := by
      have hd := hu_d.inner ℝ hu_d
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s' ↦
        (real_inner_self_eq_norm_sq _).symm)).congr_deriv ?_
      rw [real_inner_comm (u_tilde t), two_mul]
    have hF_at : HasFDerivAt F (fderiv ℝ F (c_fam s t, u_star t + s • u_tilde t))
        (c_fam s t, u_star t + s • u_tilde t) :=
      ((hr_C2.contDiffAt (hU_r.mem_nhds (hpair_mem_U (s, t) ⟨hs, ht⟩))).differentiableAt
        (by norm_num)).hasFDerivAt
    have hr_d := hF_at.comp_hasDerivAt s (hc_d.prodMk hu_d)
    have h_in_r : HasDerivAt (fun s' ↦ inner ℝ (p_star t) (r (c_fam s' t)
        (u_star t + s' • u_tilde t) eps))
        (inner ℝ (p_star t) (fderiv ℝ F (c_fam s t, u_star t + s • u_tilde t)
          (c₁ s t, u_tilde t))) s := by
      refine ((hasDerivAt_const s (p_star t)).inner ℝ hr_d).congr_deriv ?_
      simp only [inner_zero_left, add_zero]
    have h1 := (((hnorm_c.const_mul zeta).add hnorm_u).const_mul (1 / 2 : ℝ)).add h_in_r |>.add
      ((hasDerivAt_const s (p_dot t)).inner ℝ hc_d)
    refine h1.congr_deriv ?_
    dsimp only [G₁]
    simp only [inner_zero_left, add_zero]
    ring
  have hG₁_deriv : ∀ s ∈ Metric.closedBall (0 : ℝ) δ, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s' ↦ G₁ s' t) (G₂ s t) s := by
    intro s hs t ht
    have hst_U : (s, t) ∈ U_st := hcb_sub_Ust ⟨hs, ht⟩
    have hc_d : HasDerivAt (fun s' ↦ c_fam s' t) (c₁ s t) s := hc₁_deriv (s, t) hst_U
    have hc₁_d : HasDerivAt (fun s' ↦ c₁ s' t) (c₂ s t) s := hc₂_deriv (s, t) hst_U
    have hu_d : HasDerivAt (fun s' ↦ u_star t + s' • u_tilde t) (u_tilde t) s := by
      simpa using ((hasDerivAt_id s).smul_const (u_tilde t)).const_add (u_star t)
    have h_inner_c : HasDerivAt (fun s' ↦ inner ℝ (c_fam s' t - c_target t) (c₁ s' t))
        (‖c₁ s t‖ ^ 2 + inner ℝ (c_fam s t - c_target t) (c₂ s t)) s := by
      have hd := (hc_d.sub_const (c_target t)).inner ℝ hc₁_d
      refine hd.congr_deriv ?_
      rw [real_inner_self_eq_norm_sq, add_comm]
    have h_inner_u : HasDerivAt (fun s' ↦ inner ℝ (u_star t + s' • u_tilde t) (u_tilde t))
        (‖u_tilde t‖ ^ 2) s := by
      have hd := hu_d.inner ℝ (hasDerivAt_const s (u_tilde t))
      refine hd.congr_deriv ?_
      simp
    have hF_C2 : ContDiffAt ℝ 2 F (c_fam s t, u_star t + s • u_tilde t) :=
      hr_C2.contDiffAt (hU_r.mem_nhds (hpair_mem_U (s, t) ⟨hs, ht⟩))
    have hDf_at : DifferentiableAt ℝ (fderiv ℝ F) (c_fam s t, u_star t + s • u_tilde t) :=
      (hF_C2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hDf_raw := (hDf_at.hasFDerivAt.comp s (hc_d.hasFDerivAt.prodMk hu_d.hasFDerivAt)).clm_apply
      (hc₁_d.hasFDerivAt.prodMk (hasFDerivAt_const (u_tilde t) s))
    have hDf_d : HasDerivAt
        (fun s' ↦ fderiv ℝ F (c_fam s' t, u_star t + s' • u_tilde t) (c₁ s' t, u_tilde t))
        (fderiv ℝ (fderiv ℝ F) (c_fam s t, u_star t + s • u_tilde t)
            (c₁ s t, u_tilde t) (c₁ s t, u_tilde t) +
          fderiv ℝ F (c_fam s t, u_star t + s • u_tilde t) (c₂ s t, 0)) s := by
      refine hDf_raw.hasDerivAt.congr_deriv ?_
      simp only [Function.comp_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, zero_apply]
      rw [add_comm]
    have h_in_Df : HasDerivAt
        (fun s' ↦ inner ℝ (p_star t)
          (fderiv ℝ F (c_fam s' t, u_star t + s' • u_tilde t) (c₁ s' t, u_tilde t)))
        (inner ℝ (p_star t)
          (fderiv ℝ (fderiv ℝ F) (c_fam s t, u_star t + s • u_tilde t)
              (c₁ s t, u_tilde t) (c₁ s t, u_tilde t) +
            fderiv ℝ F (c_fam s t, u_star t + s • u_tilde t) (c₂ s t, 0))) s := by
      refine ((hasDerivAt_const s (p_star t)).inner ℝ hDf_d).congr_deriv ?_
      simp only [inner_zero_left, add_zero]
    have h_res := ((h_inner_c.const_mul zeta).add h_inner_u).add h_in_Df |>.add
      ((hasDerivAt_const s (p_dot t)).inner ℝ hc₁_d)
    refine h_res.congr_deriv ?_
    dsimp only [G₂]
    simp only [inner_zero_left, add_zero]
  have hT_mem : T ∈ Icc (0 : ℝ) T := right_mem_Icc.mpr hT
  have hB_deriv : ∀ s ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt B (chi * inner ℝ (c_fam s T - c_target T) (c₁ s T) -
        inner ℝ (p_star T) (c₁ s T)) s := by
    intro s hs
    have hT_U : (s, T) ∈ U_st := hcb_sub_Ust ⟨Metric.ball_subset_closedBall hs, hT_mem⟩
    have hcT_d : HasDerivAt (fun s' ↦ c_fam s' T) (c₁ s T) s := hc₁_deriv (s, T) hT_U
    have hnorm_T : HasDerivAt (fun s' ↦ ‖c_fam s' T - c_target T‖ ^ 2)
        (2 * inner ℝ (c_fam s T - c_target T) (c₁ s T)) s := by
      have hd := (hcT_d.sub_const (c_target T)).inner ℝ (hcT_d.sub_const (c_target T))
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s' ↦
        (real_inner_self_eq_norm_sq _).symm)).congr_deriv ?_
      rw [real_inner_comm (c₁ s T), two_mul]
    have h_res := ((hnorm_T.const_mul (chi / 2)).sub
      ((hasDerivAt_const s (p_star T)).inner ℝ hcT_d)).add_const (inner ℝ (p_star 0) c₀)
    refine h_res.congr_deriv ?_
    simp only [inner_zero_left]
    ring
  let B₁ : ℝ → ℝ := fun s ↦
    chi * inner ℝ (c_fam s T - c_target T) (c₁ s T) - inner ℝ (p_star T) (c₁ s T)
  have hB₁_deriv : HasDerivAt B₁
      (chi * (‖c₁ 0 T‖ ^ 2 + inner ℝ (c_fam 0 T - c_target T) (c₂ 0 T)) -
        inner ℝ (p_star T) (c₂ 0 T)) 0 := by
    have h0T_U : (0, T) ∈ U_st := hmem_st T hT_mem
    have hcT_d : HasDerivAt (fun s' ↦ c_fam s' T) (c₁ 0 T) 0 := hc₁_deriv (0, T) h0T_U
    have hc₁T_d : HasDerivAt (fun s' ↦ c₁ s' T) (c₂ 0 T) 0 := hc₂_deriv (0, T) h0T_U
    have hd_in : HasDerivAt (fun s' ↦ inner ℝ (c_fam s' T - c_target T) (c₁ s' T))
        (‖c₁ 0 T‖ ^ 2 + inner ℝ (c_fam 0 T - c_target T) (c₂ 0 T)) 0 := by
      refine ((hcT_d.sub_const (c_target T)).inner ℝ hc₁T_d).congr_deriv ?_
      rw [real_inner_self_eq_norm_sq, add_comm]
    refine ((hd_in.const_mul chi).sub
      ((hasDerivAt_const 0 (p_star T)).inner ℝ hc₁T_d)).congr_deriv ?_
    simp only [inner_zero_left, add_zero]
  have hL_deriv1 : ∀ s ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt L_aug (B₁ s + ∫ t in (0 : ℝ)..T, G₁ s t) s := fun s hs ↦
    (hB_deriv s hs).add (hasDerivAt_intervalIntegral_of_continuousOn hT hs
      hG_cont hG₁_cont hG_deriv)
  have hL_deriv2 : HasDerivAt (fun s ↦ B₁ s + ∫ t in (0 : ℝ)..T, G₁ s t)
      (chi * (‖c₁ 0 T‖ ^ 2 + inner ℝ (c_fam 0 T - c_target T) (c₂ 0 T)) -
        inner ℝ (p_star T) (c₂ 0 T) + ∫ t in (0 : ℝ)..T, G₂ 0 t) 0 :=
    hB₁_deriv.add (hasDerivAt_intervalIntegral_of_continuousOn hT (Metric.mem_ball_self hδ_pos)
      hG₁_cont hG₂_cont hG₁_deriv)
  have hderiv1_ev : (fun s ↦ deriv (fun s' ↦
        bolzaObjective c_target chi zeta T (c_fam s')
          (fun t ↦ u_star t + s' • u_tilde t)) s) =ᶠ[𝓝 0]
      (fun s ↦ B₁ s + ∫ t in (0 : ℝ)..T, G₁ s t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with s hs
    have hev_s : (fun s' ↦ bolzaObjective c_target chi zeta T (c_fam s')
        (fun t ↦ u_star t + s' • u_tilde t)) =ᶠ[𝓝 s] L_aug := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hs] with s' hs'
      exact hJ_eq_aug s' hs'
    rw [hev_s.deriv_eq, (hL_deriv1 s hs).deriv]
  rw [hderiv1_ev.deriv_eq, hL_deriv2.deriv]
  have hB_cancel : chi * (‖c₁ 0 T‖ ^ 2 + inner ℝ (c_fam 0 T - c_target T) (c₂ 0 T)) -
      inner ℝ (p_star T) (c₂ 0 T) = chi * ‖c_tilde T‖ ^ 2 := by
    rw [hp_term, inner_smul_left, RCLike.conj_to_real, hc_tilde T hT_mem,
      ← hc₁_eq (0, T) (hmem_st T hT_mem)]
    ring
  rw [hB_cancel, secondVariation_eq_total_sndFDeriv hT (fun t ht ↦
    hr_C2.contDiffAt (hU_r.mem_nhds (hmem_r t ht)))]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  have hc₁_eq_t : c₁ 0 t = c_tilde t := by
    rw [hc_tilde t ht]
    exact hc₁_eq (0, t) (hmem_st t ht)
  have h_cancel_t : zeta * inner ℝ (c_fam 0 t - c_target t) (c₂ 0 t) +
      inner ℝ (p_star t) (fderiv ℝ F (c_fam 0 t, u_star t) (c₂ 0 t, 0)) +
      inner ℝ (p_dot t) (c₂ 0 t) = 0 := by
    have hr_at := ((hr_C2.contDiffAt (hU_r.mem_nhds (hmem_r t ht))).differentiableAt
      (by norm_num)).hasFDerivAt
    have hdx : fderiv ℝ (fun x ↦ r x (u_star t) eps) (c_fam 0 t) =
        (fderiv ℝ F (c_fam 0 t, u_star t)).comp (.inl ℝ En Em) := by
      change fderiv ℝ (F ∘ fun x ↦ (x, u_star t)) (c_fam 0 t) = _
      exact (hr_at.comp (c_fam 0 t) (hasFDerivAt_prodMk_left (c_fam 0 t) (u_star t))).fderiv
    have hF_eq : fderiv ℝ F (c_fam 0 t, u_star t) (c₂ 0 t, 0) =
        fderiv ℝ (fun x ↦ r x (u_star t) eps) (c_fam 0 t) (c₂ 0 t) := by
      rw [hdx]; rfl
    rw [hF_eq, ← ContinuousLinearMap.adjoint_inner_left]
    dsimp only [p_dot]
    simp only [inner_sub_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
    ring
  dsimp only [G₂, F]
  rw [zero_smul, add_zero, hc₁_eq_t, inner_add_right]
  linear_combination h_cancel_t

/-- Corollary of `secondDeriv_bolzaObjective_eq_secondVariation` stated for any state variation
`c_tilde` solving the linearized ODE `c̃' = D_c r c̃ + D_u r ũ` with `c̃(0) = 0`. -/
theorem secondDeriv_bolzaObjective_eq_secondVariation_of_linearizedODE
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_target : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta eps T : ℝ} (hT : 0 ≤ T)
    {c₀ : EuclideanSpace ℝ (Fin n)}
    {c_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {p_star : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_star u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    {c_tilde : ℝ → EuclideanSpace ℝ (Fin n)}
    {U_r : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hU_r : IsOpen U_r)
    (hr_C2 : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      r z.1 z.2 eps) U_r)
    {U_st : Set (ℝ × ℝ)} (hU_st : IsOpen U_st) (hmem_st : ∀ t ∈ Icc 0 T, (0, t) ∈ U_st)
    (hc_fam_C2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ c_fam q.1 q.2) U_st)
    (hc_target : ContinuousOn c_target (Icc 0 T))
    (hu_star : ContinuousOn u_star (Icc 0 T)) (hu_tilde : ContinuousOn u_tilde (Icc 0 T))
    (hmem_r : ∀ t ∈ Icc 0 T, (c_fam 0 t, u_star t) ∈ U_r)
    (hc_fam_traj : ∀ᶠ s in 𝓝 (0 : ℝ),
      IsStateTrajectory r eps T c₀ (c_fam s) (fun t ↦ u_star t + s • u_tilde t))
    (hp_cont : ContinuousOn p_star (Icc 0 T))
    (hp_ode : ∀ t ∈ Ioo 0 T, HasDerivAt p_star
      (-((fderiv ℝ (fun x ↦ r x (u_star t) eps) (c_fam 0 t)).adjoint (p_star t)) -
        zeta • (c_fam 0 t - c_target t)) t)
    (hp_term : p_star T = chi • (c_fam 0 T - c_target T))
    (hc_tilde_0 : c_tilde 0 = 0) (hc_tilde_cont : ContinuousOn c_tilde (Icc 0 T))
    (hc_tilde_ode : ∀ t ∈ Ioo 0 T, HasDerivAt c_tilde
      (fderiv ℝ (fun x ↦ r x (u_star t) eps) (c_fam 0 t) (c_tilde t) +
        fderiv ℝ (fun v ↦ r (c_fam 0 t) v eps) (u_star t) (u_tilde t)) t) :
    deriv (fun s ↦ deriv (fun s' ↦
        bolzaObjective c_target chi zeta T (c_fam s') (fun t ↦ u_star t + s' • u_tilde t)) s) 0 =
      secondVariation r p_star chi zeta eps T (c_fam 0) u_star c_tilde u_tilde := by
  let En := EuclideanSpace ℝ (Fin n)
  let Em := EuclideanSpace ℝ (Fin m)
  let F : En × Em → En := fun z ↦ r z.1 z.2 eps
  let y : ℝ → En := fun t ↦ deriv (fun s ↦ c_fam s t) 0
  have hlin := firstVariation_solves_linearizedODE hU_r
    (hr_C2.of_le (by norm_num)) hU_st hmem_st hc_fam_C2 hmem_r hc_fam_traj
  rcases hlin with ⟨hy0, hy_cont, hy_ode⟩
  have huniq : ∀ t ∈ Icc 0 T, c_tilde t = y t := by
    let z : ℝ → En := fun t ↦ c_tilde t - y t
    have hy0' : y 0 = 0 := hy0
    have hz0 : z 0 = 0 := by simp [z, hc_tilde_0, hy0']
    have hz_cont : ContinuousOn z (Icc 0 T) := hc_tilde_cont.sub hy_cont
    let A : ℝ → (En →L[ℝ] En) := fun t ↦ fderiv ℝ (fun x ↦ r x (u_star t) eps) (c_fam 0 t)
    have hA_cont : ContinuousOn A (Icc 0 T) := by
      have hDf_cont : ContinuousOn (fderiv ℝ F) U_r :=
        (hr_C2.fderiv_of_isOpen hU_r (m := 1) (by norm_num)).continuousOn
      have hΦ_at : ContinuousOn (fun t ↦ c_fam 0 t) (Icc 0 T) :=
        hc_fam_C2.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ hmem_st t ht
      have hcomp_fderiv : ContinuousOn (fun t ↦ fderiv ℝ F (c_fam 0 t, u_star t)) (Icc 0 T) :=
        hDf_cont.comp (hΦ_at.prodMk hu_star) fun t ht ↦ hmem_r t ht
      let compInl : (En × Em →L[ℝ] En) →L[ℝ] (En →L[ℝ] En) :=
        (ContinuousLinearMap.compL ℝ En (En × Em) En).flip (.inl ℝ En Em)
      refine (compInl.continuous.comp_continuousOn hcomp_fderiv).congr ?_
      intro t ht
      have hr_at := ((hr_C2.contDiffAt (hU_r.mem_nhds (hmem_r t ht))).differentiableAt
        (by norm_num)).hasFDerivAt
      dsimp only [Function.comp_apply, compInl, A, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply]
      change fderiv ℝ (F ∘ fun x ↦ (x, u_star t)) (c_fam 0 t) =
        (fderiv ℝ F (c_fam 0 t, u_star t)).comp (.inl ℝ En Em)
      exact (hr_at.comp (c_fam 0 t) (hasFDerivAt_prodMk_left (c_fam 0 t) (u_star t))).fderiv
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
    have hK_nn : 0 ≤ max K 0 := le_max_right K 0
    have hz_gron : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ 0 + max K 0 * ∫ s in (0 : ℝ)..t, ‖z s‖ := by
      intro t ht
      have hz_ode_t : ∀ s ∈ Ioo 0 t, HasDerivAt z (A s (z s)) s := fun s hs ↦ by
        have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
        have h1 := (hc_tilde_ode s hs').sub (hy_ode s hs')
        refine h1.congr_deriv ?_
        dsimp only [z, y, A]
        rw [add_sub_add_right_eq_sub, ← map_sub]
      have hint : IntervalIntegrable (fun s ↦ A s (z s)) volume 0 t := by
        have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
        exact ((hA_cont.mono hsub).clm_apply (hz_cont.mono hsub)).intervalIntegrable_of_Icc ht.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hz_cont.mono (Icc_subset_Icc_right ht.2)) hz_ode_t hint
      rw [hz0, sub_zero] at hftc
      calc ‖z t‖ = ‖∫ s in (0 : ℝ)..t, A s (z s)‖ := by rw [← hftc]
        _ ≤ ∫ s in (0 : ℝ)..t, ‖A s (z s)‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, max K 0 * ‖z s‖ := by
            have hi1 : IntervalIntegrable (fun s ↦ ‖A s (z s)‖) volume 0 t :=
              (((hA_cont.mono (Icc_subset_Icc_right ht.2)).clm_apply
                (hz_cont.mono (Icc_subset_Icc_right ht.2))).norm).intervalIntegrable_of_Icc ht.1
            have hi2 : IntervalIntegrable (fun s ↦ max K 0 * ‖z s‖) volume 0 t :=
              ((continuousOn_const (c := max K 0)).mul
                (hz_cont.mono (Icc_subset_Icc_right ht.2)).norm).intervalIntegrable_of_Icc ht.1
            refine intervalIntegral.integral_mono_on ht.1 hi1 hi2 fun s hs ↦ ?_
            have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right ((hK s hsT).trans (le_max_left K 0)) (norm_nonneg _))
        _ = 0 + max K 0 * ∫ s in (0 : ℝ)..t, ‖z s‖ := by
            rw [zero_add, intervalIntegral.integral_const_mul]
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hz_cont.norm hK_nn hz_gron
    intro t ht
    have hzt0 := hgr t ht
    rw [zero_mul] at hzt0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hzt0)
  exact secondDeriv_bolzaObjective_eq_secondVariation hT hU_r hr_C2 hU_st hmem_st hc_fam_C2
    hc_target hu_star hu_tilde hmem_r hc_fam_traj hp_cont hp_ode hp_term huniq

end SecondVariation

end Papers.arxiv_2607_16188
