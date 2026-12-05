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

public import Papers.arxiv_2610_26276.NonCancellation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Unique Joint Recovery of Piecewise Constant Attenuation and Source

Formalizes the uniqueness and reconstruction results from Section 3 of
`arXiv:2610.26276` under standard Lean axioms:
- Periodicity reduction of boundary ray measurements from $[0, 2\pi)^2$ to $\mathbb{R}^2$
  (`RodGeometry.rayTransform_eq_of_eq_on_Ico`).
- Extreme-rod peeling injectivity for piecewise constant rod sources at fixed attenuation
  (`RodGeometry.source_unique_of_rayTransform_eq`).
- Theorem `\label{tm:recovery}` (`RodGeometry.unique_recovery`, `RodGeometry.unique_recovery_Ico`,
  `RodGeometry.unique_recovery_funSet`) and left-inverse reconstruction operator
  (`RodGeometry.reconstructFromData_rayTransform`).
- Joint non-vacuity witnesses (`sample_all_rods_essentialNonCancel` and non-emitting target rod
  witness `sample_nonEmitting_rod_essentialNonCancel` for Remark `\label{rm:noncancel_sufficient}`).

## Main declarations

- `Papers.arxiv_2610_26276.RodGeometry.source_unique_of_rayTransform_eq`
- `Papers.arxiv_2610_26276.RodGeometry.unique_recovery`
- `Papers.arxiv_2610_26276.RodGeometry.unique_recovery_Ico`
- `Papers.arxiv_2610_26276.RodGeometry.unique_recovery_funSet`
- `Papers.arxiv_2610_26276.RodGeometry.reconstructFromData`
- `Papers.arxiv_2610_26276.RodGeometry.reconstructFromData_rayTransform`
- `Papers.arxiv_2610_26276.sample_all_rods_essentialNonCancel`
- `Papers.arxiv_2610_26276.sample_nonEmitting_rod_essentialNonCancel`

## Source correspondence

- `Article.tex:1392` (`\label{rm:noncancel_sufficient}`(b)):
  `sample_nonEmitting_rod_essentialNonCancel`.
- `Article.tex:1399-1426`: `source_unique_of_rayTransform_eq`,
  `unique_recovery`, `unique_recovery_Ico`, `unique_recovery_funSet`, `reconstructFromData`,
  `reconstructFromData_rayTransform`, `sample_all_rods_essentialNonCancel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26276

open Filter InnerProductSpace MeasureTheory Real Set Topology

section UniqueJointRecovery

namespace RodGeometry
variable (G : RodGeometry)

/-- Periodicity reduction: equality of `rayTransform` on $[0, 2\pi)^2$ implies equality on all of
$\mathbb{R}^2$. -/
theorem rayTransform_eq_of_eq_on_Ico {a₀₁ a₀₂ : ℝ} {a₁ f₁ a₂ f₂ : Fin G.K → ℝ}
    (hIco : ∀ ψ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ ω ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      G.rayTransform a₀₁ a₁ f₁ ψ ω = G.rayTransform a₀₂ a₂ f₂ ψ ω) (ψ ω : ℝ) :
    G.rayTransform a₀₁ a₁ f₁ ψ ω = G.rayTransform a₀₂ a₂ f₂ ψ ω := by
  let p := 2 * Real.pi
  have hp : 0 < p := Real.two_pi_pos
  let kψ : ℤ := ⌊ψ / p⌋
  let kω : ℤ := ⌊ω / p⌋
  let ψ₀ : ℝ := ψ - kψ * p
  let ω₀ : ℝ := ω - kω * p
  have hψ₀ : ψ₀ ∈ Set.Ico 0 p :=
    ⟨sub_nonneg.mpr ((le_div_iff₀ hp).mp (Int.floor_le _)),
      sub_lt_iff_lt_add'.mpr (by
        have h := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (ψ / p))
        linarith)⟩
  have hω₀ : ω₀ ∈ Set.Ico 0 p :=
    ⟨sub_nonneg.mpr ((le_div_iff₀ hp).mp (Int.floor_le _)),
      sub_lt_iff_lt_add'.mpr (by
        have h := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (ω / p))
        linarith)⟩
  have hper1 (a₀ : ℝ) (a f : Fin G.K → ℝ) :
      G.rayTransform a₀ a f ψ ω = G.rayTransform a₀ a f ψ₀ ω₀ := by
    have hp_l : Function.Periodic (fun u ↦ G.rayTransform a₀ a f u ω) p :=
      fun u ↦ G.rayTransform_add_two_pi_left a₀ a f u ω
    have hp_r : Function.Periodic (fun v ↦ G.rayTransform a₀ a f ψ₀ v) p :=
      fun v ↦ G.rayTransform_add_two_pi_right a₀ a f ψ₀ v
    have h1 : G.rayTransform a₀ a f ψ ω = G.rayTransform a₀ a f ψ₀ ω := by
      have heq : ψ = ψ₀ + kψ • p := by dsimp [ψ₀]; rw [zsmul_eq_mul]; ring
      conv_lhs => rw [heq]
      exact hp_l.zsmul kψ ψ₀
    have h2 : G.rayTransform a₀ a f ψ₀ ω = G.rayTransform a₀ a f ψ₀ ω₀ := by
      have heq : ω = ω₀ + kω • p := by dsimp [ω₀]; rw [zsmul_eq_mul]; ring
      conv_lhs => rw [heq]
      exact hp_r.zsmul kω ω₀
    exact h1.trans h2
  rw [hper1 a₀₁ a₁ f₁, hper1 a₀₂ a₂ f₂]
  exact hIco ψ₀ hψ₀ ω₀ hω₀

/-- Extreme-rod peeling injectivity of `sourceFn` under the attenuated X-ray transform at any fixed
moderator and rod attenuation $(a_0, a_{\mathrm{vec}})$: if $R_a f^{(1)}(\psi, \omega) =
R_a f^{(2)}(\psi, \omega)$ for all $(\psi, \omega) \in \mathbb{R}^2$, then $f^{(1)} = f^{(2)}$. -/
theorem source_unique_of_rayTransform_eq (a₀ : ℝ) (aVec : Fin G.K → ℝ)
    {f₁ f₂ : Fin G.K → ℝ}
    (hdata : ∀ ψ ω : ℝ, G.rayTransform a₀ aVec f₁ ψ ω = G.rayTransform a₀ aVec f₂ ψ ω) :
    f₁ = f₂ := by
  classical
  by_contra hne
  let S : Finset (Fin G.K) := Finset.univ.filter fun q ↦ f₁ q ≠ f₂ q
  have hS_ne : S.Nonempty := by
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hne
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
  obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image S (fun q ↦ ‖G.centers q‖) hS_ne
  have hfm_ne : f₁ m - f₂ m ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hmS).2
  let n : EuclideanSpace ℝ (Fin 2) :=
    if G.centers m = 0 then dirVec 0 else ‖G.centers m‖⁻¹ • G.centers m
  have hn_norm : ‖n‖ = 1 := by
    dsimp [n]; split_ifs with hcm
    · exact norm_dirVec 0
    · have hp : 0 < ‖G.centers m‖ := norm_pos_iff.mpr hcm
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  obtain ⟨α, hα⟩ := exists_dirVec_eq_of_norm_eq_one hn_norm
  let ω := α - Real.pi / 2
  have hperp_ω : perpVec ω = n := by
    have h1 := dirVec_add_pi_div_two ω
    dsimp [ω] at h1
    rw [sub_add_cancel] at h1
    exact h1.symm.trans hα
  let θ := dirVec ω
  have hθ_norm : ‖θ‖ = 1 := norm_dirVec ω
  have hθ_orth : ⟪θ, n⟫_ℝ = 0 := by rw [← hperp_ω]; exact inner_dirVec_perpVec ω
  have hstrict_max : ∀ q ∈ S, q ≠ m → ⟪G.centers q, n⟫_ℝ < ⟪G.centers m, n⟫_ℝ := by
    intro q hqS hqm
    have hq_le : ‖G.centers q‖ ≤ ‖G.centers m‖ := hm_max q hqS
    have hdisj : 2 * G.r < ‖G.centers m - G.centers q‖ :=
      G.centers_pairwise_disjoint m q hqm.symm
    by_cases hcm : G.centers m = 0
    · rw [hcm, norm_zero] at hq_le
      have hcq : G.centers q = 0 := norm_le_zero_iff.mp hq_le
      rw [hcm, hcq, sub_self, norm_zero] at hdisj
      linarith [G.r_pos]
    · have hM_pos : 0 < ‖G.centers m‖ := norm_pos_iff.mpr hcm
      have hn_def : n = ‖G.centers m‖⁻¹ • G.centers m :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hcm
      have hcm_eq : G.centers m = ‖G.centers m‖ • n := by
        rw [hn_def, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
      have hinner_m : ⟪G.centers m, n⟫_ℝ = ‖G.centers m‖ := by
        conv_lhs => rw [hcm_eq]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          hn_norm, one_pow, mul_one]
      have hinner_q : ⟪G.centers m, G.centers q⟫_ℝ = ‖G.centers m‖ * ⟪G.centers q, n⟫_ℝ := by
        conv_lhs => rw [hcm_eq]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      have hsq_pos : 0 < ‖G.centers m - G.centers q‖ ^ 2 :=
        sq_pos_of_pos (lt_trans (mul_pos two_pos G.r_pos) hdisj)
      rw [norm_sub_sq_real, hinner_q] at hsq_pos
      have hq_sq : ‖G.centers q‖ ^ 2 ≤ ‖G.centers m‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hq_le 2
      rw [hinner_m]
      nlinarith
  let S' := S.erase m
  let gap : ℝ := if h : S'.Nonempty then
      min G.r (⟪G.centers m, n⟫_ℝ - S'.sup' h (fun q ↦ ⟪G.centers q, n⟫_ℝ))
    else G.r
  have hgap_pos : 0 < gap := by
    dsimp [gap]; split_ifs with h
    · refine lt_min G.r_pos (sub_pos.mpr ?_)
      rw [Finset.sup'_lt_iff]
      intro q hq
      exact hstrict_max q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    · exact G.r_pos
  have hgap_le_r : gap ≤ G.r := by
    dsimp [gap]; split_ifs with h
    · exact min_le_left _ _
    · exact le_rfl
  let δ := gap / 2
  have hδ_pos : 0 < δ := half_pos hgap_pos
  have hδ_lt_r : δ < G.r := by dsimp [δ]; linarith
  let y₀ := G.centers m + (G.r - δ) • n
  have hy₀_in_m : y₀ ∈ G.rodBall m := by
    rw [G.mem_rodBall_iff]
    dsimp [y₀]
    rw [add_sub_cancel_left, norm_smul, hn_norm, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hy₀_norm : ‖y₀‖ < G.rOut :=
    (G.mem_omegaBall_iff y₀).mp (G.rodBall_subset_omegaBall m hy₀_in_m)
  let a_proj := ⟪y₀, θ⟫_ℝ
  let disc := a_proj ^ 2 + G.rOut ^ 2 - ‖y₀‖ ^ 2
  have hdisc_pos : 0 < disc := by
    have hlt := (sq_lt_sq₀ (norm_nonneg _) G.rOut_pos.le).mpr hy₀_norm
    dsimp [disc]; nlinarith [sq_nonneg a_proj]
  let s₀ := a_proj + Real.sqrt disc
  let x₀ := y₀ - s₀ • θ
  have hx₀_norm : ‖x₀‖ = G.rOut := by
    refine (sq_eq_sq₀ (norm_nonneg _) G.rOut_pos.le).mp ?_
    dsimp [x₀]
    rw [norm_sub_sq_real, norm_smul, hθ_norm, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right]
    have hsq := Real.sq_sqrt hdisc_pos.le
    dsimp [s₀, a_proj, disc] at hsq ⊢
    linear_combination hsq
  obtain ⟨ψ, hψ⟩ := exists_dirVec_eq_of_norm_eq_one (u := G.rOut⁻¹ • x₀) (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr G.rOut_pos.le), hx₀_norm,
      inv_mul_cancel₀ G.rOut_pos.ne'])
  have hx₀_eq : G.outerPt ψ = x₀ := by
    rw [G.outerPt_apply, hψ, smul_smul, mul_inv_cancel₀ G.rOut_pos.ne', one_smul]
  have hy₀_shift : y₀ = G.outerPt ψ + s₀ • dirVec ω := by
    rw [hx₀_eq]; dsimp [x₀, θ]; abel
  let aFn := G.attenuationFn a₀ aVec
  have hdiff_zero : attenuatedXRayTransform aFn (G.sourceFn (f₁ - f₂)) y₀ θ = 0 := by
    rw [hy₀_shift, attenuatedXRayTransform_add_smul, ← G.sourceFn_sub_eq,
      attenuatedXRayTransform_sub
        (G.integrable_attenuated_sourceFn_line a₀ aVec f₁ (G.outerPt ψ) hθ_norm)
        (G.integrable_attenuated_sourceFn_line a₀ aVec f₂ (G.outerPt ψ) hθ_norm),
      ← G.rayTransform_apply, ← G.rayTransform_apply, hdata ψ ω, sub_self]
  let Lh := Real.sqrt (G.r ^ 2 - (G.r - δ) ^ 2)
  have hLh_pos : 0 < Lh := by
    refine Real.sqrt_pos.mpr (sub_pos.mpr ?_)
    exact (sq_lt_sq₀ (by linarith) G.r_pos.le).mpr (by linarith)
  have hline_m : ∀ t : ℝ, y₀ + t • θ ∈ G.rodBall m ↔ t ∈ Set.Ioo (-Lh) Lh := by
    intro t
    rw [G.mem_rodBall_iff, Set.mem_Ioo, ← abs_lt,
      ← sq_lt_sq₀ (norm_nonneg _) G.r_pos.le, ← sq_lt_sq₀ (abs_nonneg _) hLh_pos.le, sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ (by linarith) G.r_pos.le).mpr (by linarith)))]
    have hv : y₀ + t • θ - G.centers m = (G.r - δ) • n + t • θ := by dsimp [y₀]; abel
    have hnorm_sq : ‖(G.r - δ) • n + t • θ‖ ^ 2 = (G.r - δ) ^ 2 + t ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hn_norm, hθ_norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        real_inner_comm θ n, hθ_orth, mul_zero, mul_zero]; ring
    rw [hv, hnorm_sq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hline_not_q : ∀ q ∈ S', ∀ t : ℝ, y₀ + t • θ ∉ G.rodBall q := by
    intro q hqS' t hmem
    have hne_S' : S'.Nonempty := ⟨q, hqS'⟩
    have hgap_q : gap ≤ ⟪G.centers m, n⟫_ℝ - ⟪G.centers q, n⟫_ℝ := by
      have hsup : ⟪G.centers q, n⟫_ℝ ≤ S'.sup' hne_S' (fun j ↦ ⟪G.centers j, n⟫_ℝ) :=
        Finset.le_sup' (fun j ↦ ⟪G.centers j, n⟫_ℝ) hqS'
      have hm : gap ≤ ⟪G.centers m, n⟫_ℝ - S'.sup' hne_S' (fun j ↦ ⟪G.centers j, n⟫_ℝ) := by
        dsimp [gap]
        split_ifs
        exact min_le_right _ _
      linarith
    have hproj : G.r + δ ≤ ⟪y₀ + t • θ - G.centers q, n⟫_ℝ := by
      have hv : y₀ + t • θ - G.centers q =
          (G.centers m - G.centers q) + (G.r - δ) • n + t • θ := by dsimp [y₀]; abel
      rw [hv, inner_add_left, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hn_norm, one_pow,
        mul_one, hθ_orth, mul_zero, add_zero]
      dsimp [δ] at hgap_q ⊢
      linarith
    have hcs : ⟪y₀ + t • θ - G.centers q, n⟫_ℝ ≤ ‖y₀ + t • θ - G.centers q‖ := by
      simpa [hn_norm] using real_inner_le_norm (y₀ + t • θ - G.centers q) n
    rw [G.mem_rodBall_iff] at hmem
    linarith
  have hsrc_line : ∀ t : ℝ, G.sourceFn (f₁ - f₂) (y₀ + t • θ) =
      (Set.Ioo (-Lh) Lh).indicator (fun _ ↦ f₁ m - f₂ m) t := by
    intro t
    by_cases htm : t ∈ Set.Ioo (-Lh) Lh
    · rw [G.sourceFn_of_mem_rodBall (f₁ - f₂) ((hline_m t).mpr htm),
        Set.indicator_of_mem htm, Pi.sub_apply]
    · rw [Set.indicator_of_notMem htm, G.sourceFn_apply]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hqm : q = m
      · subst hqm; exact Set.indicator_of_notMem ((hline_m t).not.mpr htm) _
      · by_cases hqS : q ∈ S
        · exact Set.indicator_of_notMem (hline_not_q q (Finset.mem_erase.mpr ⟨hqm, hqS⟩) t) _
        · have heq_q : f₁ q = f₂ q := by
            by_contra hneq
            exact hqS (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hneq⟩)
          simp [heq_q]
  let w : ℝ → ℝ := fun t ↦ Real.exp (-beamTransform aFn (y₀ + t • θ) θ)
  have hw_cont : Continuous w := by
    have ha_line := G.integrable_attenuationFn_line a₀ aVec y₀ hθ_norm
    have heq : w = fun t ↦ Real.exp (-(beamTransform aFn y₀ θ -
        ∫ u in (0 : ℝ)..t, aFn (y₀ + u • θ))) := by
      ext t; dsimp [w]; rw [beamTransform_add_smul aFn y₀ θ t ha_line.integrableOn]
    rw [heq]
    exact Real.continuous_exp.comp
      (continuous_const.sub (intervalIntegral.continuous_primitive
        (fun _ _ ↦ ha_line.intervalIntegrable) 0)).neg
  have hint_eq : attenuatedXRayTransform aFn (G.sourceFn (f₁ - f₂)) y₀ θ =
      (f₁ m - f₂ m) * ∫ t in Set.Ioo (-Lh) Lh, w t := by
    rw [attenuatedXRayTransform_apply]
    have hfun : (fun t : ℝ ↦ G.sourceFn (f₁ - f₂) (y₀ + t • θ) * w t) =
        (Set.Ioo (-Lh) Lh).indicator (fun t ↦ (f₁ m - f₂ m) * w t) := by
      ext t; rw [hsrc_line t]
      by_cases ht : t ∈ Set.Ioo (-Lh) Lh <;> simp [ht]
    rw [hfun, integral_indicator measurableSet_Ioo, integral_const_mul]
  obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : -Lh ≤ Lh)) hw_cont.continuousOn
  have hc_pos : 0 < w t_min := Real.exp_pos _
  have hint_pos : 0 < ∫ t in Set.Ioo (-Lh) Lh, w t := by
    have hmono : (∫ _ in Set.Ioo (-Lh) Lh, w t_min) ≤ ∫ t in Set.Ioo (-Lh) Lh, w t :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        measurableSet_Ioo fun t ht ↦ ht_min (Set.Ioo_subset_Icc_self ht)
    have hconst : (∫ _ in Set.Ioo (-Lh) Lh, w t_min) = (2 * Lh) * w t_min := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        show Lh - -Lh = 2 * Lh by ring, ENNReal.toReal_ofReal (by positivity)]
    linarith [mul_pos (mul_pos two_pos hLh_pos) hc_pos]
  rw [hint_eq] at hdiff_zero
  exact hfm_ne ((mul_eq_zero.mp hdiff_zero).resolve_right hint_pos.ne')

/-- Theorem `\label{tm:recovery}` (`Article.tex:1399-1426`): if $(a^{(1)}, f^{(1)}) \in X$ satisfies
Assumption `\ref{ass:essential_noncancel}` for every rod $p \in \{1, \dots, K\}$, then for any
$(a^{(2)}, f^{(2)}) \in X$ producing identical boundary ray data on $\mathbb{R}^2$, one has
$(a^{(1)}, f^{(1)}) = (a^{(2)}, f^{(2)})$. -/
theorem unique_recovery (X : ParameterBox G) {a₁ f₁ a₂ f₂ : Fin G.K → ℝ}
    (hp₁ : (a₁, f₁) ∈ X.coeffSet) (hp₂ : (a₂, f₂) ∈ X.coeffSet)
    (hass : ∀ p : Fin G.K, G.EssentialNonCancel X.a₀ a₁ f₁ p)
    (hdata : ∀ ψ ω : ℝ, G.rayTransform X.a₀ a₁ f₁ ψ ω = G.rayTransform X.a₀ a₂ f₂ ψ ω) :
    (a₁, f₁) = (a₂, f₂) := by
  have ha_eq : a₁ = a₂ := by
    ext p
    obtain ⟨W, _, ⟨⟨ψc, ωc⟩, hτW⟩, hsub_S, hnonc⟩ :=
      G.exists_relOpen_nonCancelling X hp₁ (hass p)
    obtain ⟨ψ, rfl⟩ := Quotient.exists_rep ψc
    obtain ⟨ω₀, rfl⟩ := Quotient.exists_rep ωc
    have hτ_S : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
        G.simpleTangencySet p := hsub_S hτW
    have hF₁_ne : G.nonCancelCoeff X.a₀ a₁ f₁ p ψ ω₀ ≠ 0 :=
      ((G.isNonCancelling_iff X.a₀ a₁ f₁ p ψ ω₀).mp
        ((G.isCircleNonCancelling_coe X.a₀ a₁ f₁ p ψ ω₀).mp (hnonc _ hτW))).2
    have ht_pos : 0 < G.tProjReal p ψ ω₀ :=
      ((G.coe_mem_tangencySet_iff p ψ ω₀).mp
        (G.simpleTangencySet_subset_tangencySet p hτ_S)).2
    have hD₁_eq := (G.prop_HR X hp₁ hτ_S).2.1
    have hD₁_ne : G.phiD p ψ ω₀ (G.rayTransform X.a₀ a₁ f₁ ψ) ≠ 0 := by
      rw [hD₁_eq]
      exact mul_ne_zero (mul_ne_zero
        (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos G.r_pos) ht_pos)).ne' hF₁_ne)
        (Real.exp_pos _).ne'
    have hH_eq : G.rayTransform X.a₀ a₁ f₁ ψ = G.rayTransform X.a₀ a₂ f₂ ψ :=
      funext fun ω ↦ hdata ψ ω
    have hD₂_ne : G.phiD p ψ ω₀ (G.rayTransform X.a₀ a₂ f₂ ψ) ≠ 0 := hH_eq ▸ hD₁_ne
    have ha₁_rec := (G.eq_a₀_add_phiN_div_of_phiD_ne_zero X hp₁ hτ_S hD₁_ne).2
    have ha₂_rec := (G.eq_a₀_add_phiN_div_of_phiD_ne_zero X hp₂ hτ_S hD₂_ne).2
    rw [ha₁_rec, ha₂_rec, hH_eq]
  subst ha_eq
  exact Prod.ext rfl (G.source_unique_of_rayTransform_eq X.a₀ a₁ hdata)

/-- Theorem `\label{tm:recovery}` formulated on $[0, 2\pi)^2$ (`Article.tex:1403-1407`): full
boundary data $\{R_a f(\psi, \omega) : (\psi, \omega) \in [0, 2\pi)^2\}$ uniquely determine
$(a, f) \in X$ whenever Assumption `\ref{ass:essential_noncancel}` holds for every rod. -/
theorem unique_recovery_Ico (X : ParameterBox G) {a₁ f₁ a₂ f₂ : Fin G.K → ℝ}
    (hp₁ : (a₁, f₁) ∈ X.coeffSet) (hp₂ : (a₂, f₂) ∈ X.coeffSet)
    (hass : ∀ p : Fin G.K, G.EssentialNonCancel X.a₀ a₁ f₁ p)
    (hdata : ∀ ψ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ ω ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      G.rayTransform X.a₀ a₁ f₁ ψ ω = G.rayTransform X.a₀ a₂ f₂ ψ ω) :
    (a₁, f₁) = (a₂, f₂) :=
  G.unique_recovery X hp₁ hp₂ hass (G.rayTransform_eq_of_eq_on_Ico hdata)

/-- Function-space corollary of Theorem `\label{tm:recovery}` on `ParameterBox.funSet`. -/
theorem unique_recovery_funSet (X : ParameterBox G) {a₁ f₁ a₂ f₂ : Fin G.K → ℝ}
    (hp₁ : (a₁, f₁) ∈ X.coeffSet) (hp₂ : (a₂, f₂) ∈ X.coeffSet)
    (hass : ∀ p : Fin G.K, G.EssentialNonCancel X.a₀ a₁ f₁ p)
    (hdata : ∀ ψ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ ω ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      G.rayTransform X.a₀ a₁ f₁ ψ ω = G.rayTransform X.a₀ a₂ f₂ ψ ω) :
    (G.attenuationFn X.a₀ a₁, G.sourceFn f₁) = (G.attenuationFn X.a₀ a₂, G.sourceFn f₂) := by
  have heq := G.unique_recovery_Ico X hp₁ hp₂ hass hdata
  rw [Prod.mk.injEq] at heq
  rw [heq.1, heq.2]

/-- Left-inverse reconstruction operator on $[0, 2\pi)^2$ boundary data functions. -/
noncomputable def reconstructFromData (X : ParameterBox G)
    (D : Set.Ico (0 : ℝ) (2 * Real.pi) → Set.Ico (0 : ℝ) (2 * Real.pi) → ℝ) :
    (Fin G.K → ℝ) × (Fin G.K → ℝ) := by
  classical
  exact if h : ∃ af ∈ X.coeffSet,
      (∀ p : Fin G.K, G.EssentialNonCancel X.a₀ af.1 af.2 p) ∧
      ∀ (ψ ω : Set.Ico (0 : ℝ) (2 * Real.pi)),
        G.rayTransform X.a₀ af.1 af.2 ψ.1 ω.1 = D ψ ω
    then Classical.choose h
    else (fun _ ↦ X.aMin, fun _ ↦ X.fMin)

/-- Exact reconstruction theorem: `reconstructFromData` recovers $(a, f)$
uniquely from its $[0, 2\pi)^2$ boundary measurements whenever Assumption
`\ref{ass:essential_noncancel}` holds for every rod. -/
theorem reconstructFromData_rayTransform (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet)
    (hass : ∀ p : Fin G.K, G.EssentialNonCancel X.a₀ aVec fVec p) :
    G.reconstructFromData X
      (fun (ψ ω : Set.Ico (0 : ℝ) (2 * Real.pi)) ↦
        G.rayTransform X.a₀ aVec fVec ψ.1 ω.1) = (aVec, fVec) := by
  classical
  let D : Set.Ico (0 : ℝ) (2 * Real.pi) → Set.Ico (0 : ℝ) (2 * Real.pi) → ℝ :=
    fun ψ ω ↦ G.rayTransform X.a₀ aVec fVec ψ.1 ω.1
  have hex : ∃ af ∈ X.coeffSet,
      (∀ p : Fin G.K, G.EssentialNonCancel X.a₀ af.1 af.2 p) ∧
      ∀ (ψ ω : Set.Ico (0 : ℝ) (2 * Real.pi)),
        G.rayTransform X.a₀ af.1 af.2 ψ.1 ω.1 = D ψ ω :=
    ⟨(aVec, fVec), hp, hass, fun _ _ ↦ rfl⟩
  have hrec : G.reconstructFromData X D = Classical.choose hex := by
    dsimp [reconstructFromData]
    split_ifs with h
    · rfl
    · exact (h hex).elim
  obtain ⟨hmem_c, _, hdata_c⟩ := Classical.choose_spec hex
  rw [hrec]
  exact G.unique_recovery_Ico X hmem_c hp (Classical.choose_spec hex).2.1
    fun ψ hψ ω hω ↦ hdata_c ⟨ψ, hψ⟩ ⟨ω, hω⟩

end RodGeometry
end UniqueJointRecovery

section NonVacuityWitnesses

private lemma sampleRod_eq_or_eq (q : Fin sampleRodGeometry.K) :
    q = sampleRod₀ ∨ q = sampleRod₁ :=
  sampleRod_cases (P := fun q ↦ q = sampleRod₀ ∨ q = sampleRod₁) (Or.inl rfl) (Or.inr rfl) q

/-- Joint non-vacuity witness for Theorem `\label{tm:recovery}`: on `sampleRodGeometry` and
`sampleParameterBox`, `sampleCoeffs ∈ sampleParameterBox.coeffSet` satisfies
`EssentialNonCancel` simultaneously for every rod $p \in \{1, \dots, K\}$. -/
theorem sample_all_rods_essentialNonCancel :
    sampleCoeffs ∈ sampleParameterBox.coeffSet ∧
      ∀ p : Fin sampleRodGeometry.K,
        sampleRodGeometry.EssentialNonCancel sampleParameterBox.a₀
          sampleCoeffs.1 sampleCoeffs.2 p := by
  refine ⟨sampleCoeffs_mem_coeffSet, fun p ↦ ?_⟩
  rcases sampleRod_eq_or_eq p with rfl | rfl
  · rw [sampleRodGeometry.essentialNonCancel_iff]
    refine ⟨by rw [sampleCoeffs_fst_zero, sampleParameterBox_a₀]; norm_num,
      sampleRod₁, fun h ↦ by have hv := congrArg Fin.val h; simp at hv, Real.pi / 2, ?_⟩
    have hcdiff : sampleRodGeometry.centers sampleRod₁ -
        sampleRodGeometry.centers sampleRod₀ = (4 : ℝ) • dirVec 0 := by
      rw [sampleRodGeometry_centers_one, sampleRodGeometry_centers_zero, ← sub_smul]; norm_num
    have hρ : sampleRodGeometry.rhoProj sampleRod₁
        (sampleRodGeometry.tangentPt sampleRod₀ (Real.pi / 2))
        (Real.pi / 2 + Real.pi / 2) = 1 := by
      rw [(sampleRodGeometry.rhoProj_and_sigmaProj_tangentPt sampleRod₀ sampleRod₁
        (Real.pi / 2)).1, hcdiff, inner_smul_right,
        show dirVec (Real.pi / 2) = perpVec 0 from by
          simpa using dirVec_add_pi_div_two 0, inner_perpVec_dirVec, mul_zero, sub_zero,
        sampleRodGeometry_r]
    have hσ : sampleRodGeometry.sigmaProj sampleRod₁
        (sampleRodGeometry.tangentPt sampleRod₀ (Real.pi / 2))
        (Real.pi / 2 + Real.pi / 2) = 4 := by
      rw [(sampleRodGeometry.rhoProj_and_sigmaProj_tangentPt sampleRod₀ sampleRod₁
        (Real.pi / 2)).2, hcdiff, inner_smul_right,
        show perpVec (Real.pi / 2) = -dirVec 0 from by
          simpa using perpVec_add_pi_div_two 0, inner_neg_left, real_inner_self_eq_norm_sq,
        norm_dirVec, one_pow]
      ring
    refine ⟨by rw [hρ, abs_one, sampleRodGeometry_r], by rw [hσ]; norm_num,
      by rw [sampleCoeffs_snd_one]; norm_num, fun q hq0 hq1 ↦ ?_, fun q hqC ↦ ?_⟩
    · rcases sampleRod_eq_or_eq q with rfl | rfl
      · exact absurd rfl hq0
      · exact absurd rfl hq1
    · rw [sampleRodGeometry.mem_crossedRods_iff] at hqC
      rcases sampleRod_eq_or_eq q with rfl | rfl
      · have hn : ‖sampleRodGeometry.centers sampleRod₀ -
            sampleRodGeometry.tangentPt sampleRod₀ (Real.pi / 2)‖ = sampleRodGeometry.r := by
          rw [sampleRodGeometry.tangentPt_apply,
            show sampleRodGeometry.centers sampleRod₀ -
              (sampleRodGeometry.centers sampleRod₀ +
                sampleRodGeometry.r • dirVec (Real.pi / 2)) =
              -(sampleRodGeometry.r • dirVec (Real.pi / 2)) by abel,
            norm_neg, norm_smul, norm_dirVec, mul_one,
            Real.norm_of_nonneg sampleRodGeometry.r_pos.le]
        exact absurd hn hqC.1.ne'
      · have hlt := hqC.2.1
        rw [hρ, abs_one, sampleRodGeometry_r] at hlt
        exact ((lt_irrefl (1 : ℝ)) hlt).elim
  · rw [sampleRodGeometry.essentialNonCancel_iff]
    refine ⟨by rw [sampleCoeffs_fst_one, sampleParameterBox_a₀]; norm_num,
      sampleRod₀, fun h ↦ by have hv := congrArg Fin.val h; simp at hv, -(Real.pi / 2), ?_⟩
    have hcdiff : sampleRodGeometry.centers sampleRod₀ -
        sampleRodGeometry.centers sampleRod₁ = (-4 : ℝ) • dirVec 0 := by
      rw [sampleRodGeometry_centers_zero, sampleRodGeometry_centers_one, ← sub_smul]; norm_num
    have hdir : dirVec (-(Real.pi / 2)) = -perpVec 0 := by
      ext i; fin_cases i <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hperp : perpVec (-(Real.pi / 2)) = dirVec 0 := by
      ext i; fin_cases i <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hρ : sampleRodGeometry.rhoProj sampleRod₀
        (sampleRodGeometry.tangentPt sampleRod₁ (-(Real.pi / 2)))
        (-(Real.pi / 2) + Real.pi / 2) = 1 := by
      rw [(sampleRodGeometry.rhoProj_and_sigmaProj_tangentPt sampleRod₁ sampleRod₀
        (-(Real.pi / 2))).1, hcdiff, hdir, inner_neg_left, inner_smul_right, inner_perpVec_dirVec,
        mul_zero, neg_zero, sub_zero, sampleRodGeometry_r]
    have hσ : sampleRodGeometry.sigmaProj sampleRod₀
        (sampleRodGeometry.tangentPt sampleRod₁ (-(Real.pi / 2)))
        (-(Real.pi / 2) + Real.pi / 2) = 4 := by
      rw [(sampleRodGeometry.rhoProj_and_sigmaProj_tangentPt sampleRod₁ sampleRod₀
        (-(Real.pi / 2))).2, hcdiff, hperp, inner_smul_right, real_inner_self_eq_norm_sq,
        norm_dirVec, one_pow]
      ring
    refine ⟨by rw [hρ, abs_one, sampleRodGeometry_r], by rw [hσ]; norm_num,
      by rw [sampleCoeffs_snd_zero]; norm_num, fun q hq1 hq0 ↦ ?_, fun q hqC ↦ ?_⟩
    · rcases sampleRod_eq_or_eq q with rfl | rfl
      · exact absurd rfl hq0
      · exact absurd rfl hq1
    · rw [sampleRodGeometry.mem_crossedRods_iff] at hqC
      rcases sampleRod_eq_or_eq q with rfl | rfl
      · have hlt := hqC.2.1
        rw [hρ, abs_one, sampleRodGeometry_r] at hlt
        exact ((lt_irrefl (1 : ℝ)) hlt).elim
      · have hn : ‖sampleRodGeometry.centers sampleRod₁ -
            sampleRodGeometry.tangentPt sampleRod₁ (-(Real.pi / 2))‖ = sampleRodGeometry.r := by
          rw [sampleRodGeometry.tangentPt_apply,
            show sampleRodGeometry.centers sampleRod₁ -
              (sampleRodGeometry.centers sampleRod₁ +
                sampleRodGeometry.r • dirVec (-(Real.pi / 2))) =
              -(sampleRodGeometry.r • dirVec (-(Real.pi / 2))) by abel,
            norm_neg, norm_smul, norm_dirVec, mul_one,
            Real.norm_of_nonneg sampleRodGeometry.r_pos.le]
        exact absurd hn hqC.1.ne'

/-- Remark `\label{rm:noncancel_sufficient}`(b) witness (`Article.tex:1392`): a non-emitting target
rod ($f_0 = 0$, $a_0^{\mathrm{rod}} = 2 \ne a_0$) in `sampleParameterBox.coeffSet` satisfying
`EssentialNonCancel` via the emitting rod $B_1$ ($f_1 = 2 > 0$). -/
theorem sample_nonEmitting_rod_essentialNonCancel :
    let fNonEmit : Fin sampleRodGeometry.K → ℝ := fun j ↦ if j.val = 0 then 0 else 2
    (sampleCoeffs.1, fNonEmit) ∈ sampleParameterBox.coeffSet ∧
      fNonEmit sampleRod₀ = 0 ∧
      sampleRodGeometry.EssentialNonCancel sampleParameterBox.a₀
        sampleCoeffs.1 fNonEmit sampleRod₀ := by
  let fNonEmit : Fin sampleRodGeometry.K → ℝ := fun j ↦ if j.val = 0 then 0 else 2
  have hmem : (sampleCoeffs.1, fNonEmit) ∈ sampleParameterBox.coeffSet := by
    rw [ParameterBox.mem_coeffSet_iff]
    intro j
    rcases sampleRod_eq_or_eq j with rfl | rfl
    · rw [sampleCoeffs_fst_zero, sampleParameterBox_aMin, sampleParameterBox_aMax,
        sampleParameterBox_fMin, sampleParameterBox_fMax]
      simp [fNonEmit]; norm_num
    · rw [sampleCoeffs_fst_one, sampleParameterBox_aMin, sampleParameterBox_aMax,
        sampleParameterBox_fMin, sampleParameterBox_fMax]
      simp [fNonEmit]
  have hf0 : fNonEmit sampleRod₀ = 0 := by simp [fNonEmit]
  refine ⟨hmem, hf0, ?_⟩
  rw [sampleRodGeometry.essentialNonCancel_iff]
  obtain ⟨ha0, m, hm, ϕStar, hρ, hσ, _, hnot, hlast⟩ :=
    (sampleRodGeometry.essentialNonCancel_iff _ _ _ _).mp
      (sample_all_rods_essentialNonCancel.2 sampleRod₀)
  have hfm : fNonEmit m ≠ 0 := by
    rcases sampleRod_eq_or_eq m with rfl | rfl
    · exact absurd rfl hm
    · simp [fNonEmit]
  exact ⟨ha0, m, hm, ϕStar, hρ, hσ, hfm, hnot, hlast⟩

end NonVacuityWitnesses

end Papers.arxiv_2610_26276
