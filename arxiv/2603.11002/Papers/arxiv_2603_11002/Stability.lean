module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tahani Mtar and Radhouane Fekih-Salem, "Global dynamics and bifurcation analysis of a chemostat
model with obligate mutualism and mortality", arXiv:2603.11002 (v1),
https://arxiv.org/abs/2603.11002. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2603.11002/README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2603_11002.Isoclines
public import Papers.arxiv_2603_11002.WellPosedness

import Mathlib.Analysis.ODE.Gronwall

/-!
# Local Exponential Stability, Routh–Hurwitz Criteria, and Hopf Spectrum

Local stability analysis of the equilibria of the three-dimensional mutualistic chemostat model,
explicit Routh–Hurwitz factorization and slope-product characterization for coexistence equilibria,
converse linearization instability via Grönwall approximation, Hopf purely imaginary spectrum on
`c₄ = 0`, and simplified stability criteria in the mortality-free regime `D₁ = D₂ = D`.

## Main declarations

- **Linearization stability & converse**: `isHurwitzStable_of_isExpStableOn_of_hasFDerivAt`.
- **Washout stability**: `chemostatJacobian_washoutEquilibrium`,
  `isHurwitzStable_chemostatJacobian_washoutEquilibrium`, `isExpStableOn_washoutEquilibrium`,
  `isExpStableOn_univ_washoutEquilibrium`, `isAsympStableOn_washoutEquilibrium`,
  `isLocallyAsymptoticallyStable_washoutEquilibrium`.
- **Positive equilibrium Jacobian & `c₃`**: `chemostatJacobian_of_isPositiveEquilibrium`,
  `det_chemostatJacobian_eq_neg_routhCoeffThree`,
  `charpoly_chemostatJacobian_of_isPositiveEquilibrium`,
  `deriv_isocline_mul_sub_one_eq_of_isPositiveEquilibrium`,
  `routhCoeffThree_eq_of_isPositiveEquilibrium`, `routhCoeffThree_pos_iff_deriv_mul_lt_one`.
- **Positive equilibrium stability**: `routhCoeffOne_pos_of_isPositiveEquilibrium`,
  `isHurwitzStable_chemostatJacobian_iff`,
  `isExpStableOn_of_deriv_mul_lt_one_and_routhCoeffFour_pos`,
  `isExpStableOn_univ_of_deriv_mul_lt_one_and_routhCoeffFour_pos`,
  `isExpStableOn_iff_deriv_mul_lt_one_and_routhCoeffFour_pos`.
- **Hopf spectrum & mortality-free regime**: `hopf_spectrum_of_routhCoeffFour_eq_zero`,
  `hopf_spectrum_of_routhCoeffThree_pos_of_routhCoeffFour_eq_zero`,
  `growth_det_identity_of_noMortality`,
  `routhCoeffFour_pos_of_noMortality_of_routhCoeffThree_pos`,
  `isHurwitzStable_chemostatJacobian_noMortality_iff`, `isExpStableOn_noMortality_iff`.

## Source correspondence

- Source preprint: `arXiv:2603.11002v1` (`MFS-HAL-ArXiv-2026-03-11.tex`, lines 415–698).
- `\label{PropStabE0}`: `chemostatJacobian_washoutEquilibrium`,
  `isHurwitzStable_chemostatJacobian_washoutEquilibrium`, `isExpStableOn_washoutEquilibrium`,
  `isExpStableOn_univ_washoutEquilibrium`, `isAsympStableOn_washoutEquilibrium`,
  `isLocallyAsymptoticallyStable_washoutEquilibrium`.
- `\label{Expr-CRH}`, `\label{Expc3}`, `\label{RelF12prim}`:
  `chemostatJacobian_of_isPositiveEquilibrium`, `det_chemostatJacobian_eq_neg_routhCoeffThree`,
  `charpoly_chemostatJacobian_of_isPositiveEquilibrium`,
  `deriv_isocline_mul_sub_one_eq_of_isPositiveEquilibrium`,
  `routhCoeffThree_eq_of_isPositiveEquilibrium`, `routhCoeffThree_pos_iff_deriv_mul_lt_one`.
- `\label{PropStabEe}`, `\label{Expc4}`: `routhCoeffOne_pos_of_isPositiveEquilibrium`,
  `isHurwitzStable_chemostatJacobian_iff`,
  `isExpStableOn_of_deriv_mul_lt_one_and_routhCoeffFour_pos`,
  `isExpStableOn_univ_of_deriv_mul_lt_one_and_routhCoeffFour_pos`,
  `isExpStableOn_iff_deriv_mul_lt_one_and_routhCoeffFour_pos`.
- `\label{SectionHopfBif}`: `hopf_spectrum_of_routhCoeffFour_eq_zero`,
  `hopf_spectrum_of_routhCoeffThree_pos_of_routhCoeffFour_eq_zero`.
- `\label{PropExisStab}`, `\label{Tab-ExiStabDegaux}`:
  `growth_det_identity_of_noMortality`,
  `routhCoeffFour_pos_of_noMortality_of_routhCoeffThree_pos`,
  `isHurwitzStable_chemostatJacobian_noMortality_iff`, `isExpStableOn_noMortality_iff`.
  Local stability of `washoutEquilibrium` and of a given `IsPositiveEquilibrium` holds without
  assuming `HasAtMostTwoBoundaryRoots` or `HasBoundaryGrowthThreshold` (the strict threshold for
  a positive equilibrium follows automatically from
  `hasStrictBoundaryGrowthThreshold_of_isPositiveEquilibrium`); when `D₁ = D₂ = D`, the two
  mortality cross-terms `(D - D₁) F G` and `(D - D₂) E H` in `c₄` vanish identically while all
  remaining summands are strictly positive under `c₃ > 0`.
-/

public section

namespace Papers.arxiv_2603_11002

open Filter Function Matrix Metric ODE Polynomial Real Set Topology

/-! ### 1. Local Exponential Stability, Lyapunov Stability, and Linearization Converse -/

private theorem isExpStableOn_of_hasFDerivAt_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {X : Set E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    IsExpStableOn f X x₀ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    exists_localExpDecay_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hA
  refine ⟨δ, hδ, K, by linarith, α, hα, fun y₀ _ hy₀ y hy t ht ↦ ?_⟩
  have hy0' : ‖y 0 - x₀‖ < δ := by simpa only [hy.apply_zero, dist_eq_norm] using hy₀
  have hbound := hdec y hy.continuousOn (fun s hs ↦ hy.hasDerivWithinAt hs) hy0' t ht
  simpa only [hy.apply_zero, dist_eq_norm, mul_right_comm] using hbound

private theorem isLyapunovStable_of_hasFDerivAt_isHurwitzStable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {x₀ : H} {B : H →L[ℝ] H}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f B x₀) (hB : B.IsHurwitzStable) :
    IsLyapunovStable f x₀ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  refine ⟨hf0, fun ε hε ↦ ?_⟩
  let r : ℝ := min ε ρ₁
  have hr : 0 < r := lt_min hε hρ₁
  let Bbar : ℝ := c₁ * (r / 2) ^ 2
  have hBbar : 0 < Bbar := by positivity
  refine ⟨Real.sqrt (Bbar / (2 * c₂)), Real.sqrt_pos.mpr (by positivity),
    fun T _ x hx hx0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (x s - x₀) (f (x s))
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn (hx.continuousOn.sub continuousOn_const)
  have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hx.hasDerivWithinAt_Ici hs).sub_const x₀)
  have hV0_lt : V 0 < Bbar := by
    have hsq : ‖x 0 - x₀‖ ^ 2 < Bbar / (2 * c₂) := by
      have hlt := pow_lt_pow_left₀ hx0 (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hlt
    calc V 0 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := hup _
      _ ≤ c₂ * (Bbar / (2 * c₂)) := mul_le_mul_of_nonneg_left hsq.le hc₂.le
      _ = Bbar / 2 := by field_simp [hc₂.ne']
      _ < Bbar := half_lt_self hBbar
  have hbelow : ∀ u : H, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ r / 2 := fun u hu ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
  have hV_dec : ∀ s ∈ Ico 0 T, V s ≤ Bbar → V' s ≤ 0 := fun s _ hVs ↦ by
    set u : H := x s - x₀
    have hu_lt : dist (x s) x₀ < ρ₁ := by
      rw [dist_eq_norm]
      exact (hbelow u hVs).trans_lt ((half_lt_self hr).trans_le (min_le_right ε ρ₁))
    have hrem_s : ‖f (x s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hf0, sub_zero, u] using hrem hu_lt
    set w : H := f (x s) - B u
    have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
      dsimp only [V']
      rw [show f (x s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
        hB.two_mul_lyapunovBilinForm_apply]
    have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hrem_s (by positivity)
      have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith
    linarith [sq_nonneg ‖u‖]
  have hVt_lt : V t < Bbar := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {s ∈ Icc 0 t | Bbar ≤ V s}
    have hV_sub : ContinuousOn V (Icc 0 t) := hV_cont.mono (Icc_subset_Icc_right ht.2)
    have hmem : sInf S ∈ S :=
      (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
        ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
      (fun s hs ↦ hV_deriv s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
      (fun s hs ↦ by
        have hlt : V s < Bbar := by
          by_contra hge; push Not at hge
          exact not_le_of_gt hs.2
            (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
        simpa using hV_dec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le)
      ⟨hmem.1.1, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]
  have hnorm_lt : ‖x t - x₀‖ < r / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (half_pos hr).le
      (lt_of_mul_lt_mul_left ((hlow _).trans_lt hVt_lt) hc₁.le)
  exact hnorm_lt.trans_le ((half_lt_self hr).le.trans (min_le_left ε ρ₁))

private theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {x₀ : H} {B : H →L[ℝ] H}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f B x₀) (hB : B.IsHurwitzStable) :
    IsLocallyAsymptoticallyStable f x₀ := by
  have hexp : IsExpStableOn f univ x₀ :=
    isExpStableOn_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hB
  obtain ⟨_, δ, hδ, hattr⟩ := hexp.isAsympStableOn
  refine ⟨isLyapunovStable_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hB, δ, hδ,
    fun x hx hx0 ↦ hattr (x 0) (mem_univ _) (by simpa only [dist_eq_norm] using hx0) x hx⟩

private lemma linear_exp_decay_of_isExpStableOn {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hu_int : u ∈ interior X) (hv0 : v u = 0) (hv_deriv : HasFDerivAt v A u)
    (hex_sol : ∃ r > 0, ∀ x₀ ∈ ball u r, ∃ x, IsGlobalForwardODESol v X x₀ x)
    {δ₀ C c : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 < C) (hc : 0 < c)
    (hexp : ∀ x₀ ∈ X, dist x₀ u < δ₀ → ∀ x : ℝ → EuclideanSpace ℝ (Fin d),
      IsGlobalForwardODESol v X x₀ x → ∀ t, 0 ≤ t →
        dist (x t) u ≤ C * dist x₀ u * Real.exp (-c * t))
    {h : ℝ → EuclideanSpace ℝ (Fin d)} (hh : IsLinearSol A 0 h) {t : ℝ} (ht : 0 ≤ t) :
    ‖h t‖ ≤ C * Real.exp (-c * t) * ‖h 0‖ := by
  by_cases hh0 : h 0 = 0
  · rw [eq_exp_smul_of_isLinearSol_zero hh t 0, hh0, map_zero, norm_zero, mul_zero]
  · have hh0_pos : 0 < ‖h 0‖ := norm_pos_iff.mpr hh0
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu_int)
    obtain ⟨r₁, hr₁, hsol⟩ := hex_sol
    refine le_of_forall_pos_le_add fun err herr ↦ ?_
    let G : ℝ := gronwallBound 0 (‖A‖ : ℝ) 1 t
    have hG_nonneg : 0 ≤ G := by
      dsimp only [G]
      by_cases hK : ‖A‖ = 0
      · rw [hK, gronwallBound_K0]; positivity
      · rw [gronwallBound_of_K_ne_0 hK]
        have hK_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hK)
        have hexp_ge : 1 ≤ Real.exp (‖A‖ * t) := Real.one_le_exp (mul_nonneg hK_pos.le ht)
        positivity
    let η : ℝ := err / (C * ‖h 0‖ * (G + 1))
    have hη : 0 < η := by positivity
    obtain ⟨ρ, hρ, hrem⟩ :=
      Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp hv_deriv.isLittleO hη)
    let R : ℝ := min (min r₀ r₁) (min δ₀ (ρ / C))
    have hR : 0 < R := lt_min (lt_min hr₀ hr₁) (lt_min hδ₀ (div_pos hρ hC))
    let ε : ℝ := R / (2 * ‖h 0‖)
    have hε : 0 < ε := by positivity
    let x₀ : EuclideanSpace ℝ (Fin d) := u + ε • h 0
    have hx₀_dist : dist x₀ u = ε * ‖h 0‖ := by
      simp only [x₀, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    have hx₀_lt_R : dist x₀ u < R := by
      rw [hx₀_dist, show R / (2 * ‖h 0‖) * ‖h 0‖ = R / 2 by field_simp [hh0_pos.ne']]
      exact half_lt_self hR
    have hx₀_X : x₀ ∈ X := hr₀_sub (hx₀_lt_R.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hx₀_r₁ : x₀ ∈ ball u r₁ :=
      hx₀_lt_R.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hx₀_δ₀ : dist x₀ u < δ₀ :=
      hx₀_lt_R.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hx₀_ρ : C * dist x₀ u < ρ :=
      (lt_div_iff₀' hC).mp (hx₀_lt_R.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨y, hy⟩ := hsol x₀ hx₀_r₁
    let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ u + ε • h s
    let vLin : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ w ↦ A (w - u)
    have hvLin_lip : ∀ s : ℝ, LipschitzWith ‖A‖₊ (vLin s) := fun _ ↦
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, show vLin 0 w₁ - vLin 0 w₂ = A (w₁ - w₂) by
          dsimp [vLin]; rw [← map_sub]; congr 1; abel]
        exact A.le_opNorm _
    have hy_approx : ∀ s ∈ Ico 0 t, dist (v (y s)) (vLin s (y s)) ≤ η * (C * dist x₀ u) :=
      fun s hs ↦ by
        have hexp_le : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        have hys_dist : dist (y s) u ≤ C * dist x₀ u := by
          calc dist (y s) u ≤ C * dist x₀ u * Real.exp (-c * s) :=
                hexp x₀ hx₀_X hx₀_δ₀ y hy s hs.1
            _ ≤ C * dist x₀ u * 1 :=
                mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC.le dist_nonneg)
            _ = C * dist x₀ u := mul_one _
        have hrem_s : ‖v (y s) - A (y s - u)‖ ≤ η * ‖y s - u‖ := by
          simpa only [hv0, sub_zero] using hrem (hys_dist.trans_lt hx₀_ρ)
        rw [dist_eq_norm]
        exact hrem_s.trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hη.le)
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      continuousOn_const.add (hh.continuous.continuousOn.const_smul ε)
    have hg_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt g (vLin s (g s)) (Ici s) s := fun s _ ↦ by
      have hd : HasDerivAt g (ε • A (h s)) s :=
        ((((isLinearSol_iff.mp hh s).const_smul ε).const_add u).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by ext i; rfl)).congr_deriv (by simp)
      refine hd.hasDerivWithinAt.congr_deriv ?_
      simp [vLin, g, map_smul]
    have hgron := dist_le_of_approx_trajectories_ODE (δ := 0) (εg := 0) hvLin_lip
      (hy.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs ↦ hy.hasDerivWithinAt_Ici hs.1) hy_approx
      hg_cont hg_deriv (fun s _ ↦ (dist_self _).le)
      (by simp [g, hy.apply_zero, x₀]) t ⟨ht, le_rfl⟩
    rw [sub_zero, add_zero] at hgron
    have hgron_eq : gronwallBound 0 (‖A‖ : ℝ) (η * (C * dist x₀ u)) t =
        η * (C * (ε * ‖h 0‖)) * G := by
      rw [hx₀_dist]; dsimp only [G]
      by_cases hK : ‖A‖ = 0
      · simp only [hK, gronwallBound_K0]; ring
      · simp only [gronwallBound_of_K_ne_0 hK]; ring
    rw [coe_nnNorm, hgron_eq] at hgron
    have hgt_dist : dist (g t) u = ε * ‖h t‖ := by
      simp only [g, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    have hyt_dist : dist (y t) u ≤ C * (ε * ‖h 0‖) * Real.exp (-c * t) := by
      rw [← hx₀_dist]; exact hexp x₀ hx₀_X hx₀_δ₀ y hy t ht
    have htri : ε * ‖h t‖ ≤ ε * (η * C * ‖h 0‖ * G + C * Real.exp (-c * t) * ‖h 0‖) := by
      calc ε * ‖h t‖ = dist (g t) u := hgt_dist.symm
        _ ≤ dist (g t) (y t) + dist (y t) u := dist_triangle _ _ _
        _ = dist (y t) (g t) + dist (y t) u := by rw [dist_comm (g t) (y t)]
        _ ≤ η * (C * (ε * ‖h 0‖)) * G + C * (ε * ‖h 0‖) * Real.exp (-c * t) :=
            add_le_add hgron hyt_dist
        _ = ε * (η * C * ‖h 0‖ * G + C * Real.exp (-c * t) * ‖h 0‖) := by ring
    have hdiv : ‖h t‖ ≤ η * C * ‖h 0‖ * G + C * Real.exp (-c * t) * ‖h 0‖ :=
      le_of_mul_le_mul_left htri hε
    have herr_bd : η * C * ‖h 0‖ * G ≤ err := by
      dsimp only [η]
      rw [show err / (C * ‖h 0‖ * (G + 1)) * C * ‖h 0‖ * G =
        err * (G / (G + 1)) by field_simp [hC.ne', hh0_pos.ne', (by positivity : 0 < G + 1)]]
      exact mul_le_of_le_one_right herr.le ((div_le_one (by positivity)).mpr (by linarith))
    linarith

/-- **Linearization instability converse (`EuclideanSpace ℝ (Fin d)`)**: if `v` vanishes at an
interior point `u ∈ interior X`, has Fréchet derivative `Matrix.toEuclideanCLM J` at `u`, admits
global forward solutions in `X` for initial points near `u`, and `u` is exponentially stable on `X`,
then `J` is Hurwitz stable. -/
theorem isHurwitzStable_of_isExpStableOn_of_hasFDerivAt {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {X : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} {J : Matrix (Fin d) (Fin d) ℝ}
    (hu_int : u ∈ interior X) (hv0 : v u = 0)
    (hv_deriv : HasFDerivAt v (Matrix.toEuclideanCLM (𝕜 := ℝ) J) u)
    (hex_sol : ∃ r > 0, ∀ x₀ ∈ ball u r, ∃ x, IsGlobalForwardODESol v X x₀ x)
    (hexp : IsExpStableOn v X u) : J.IsHurwitzStable := by
  obtain ⟨δ₀, hδ₀, C, hC, c, hc, hexp_bd⟩ := hexp
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) J
  have hdecay : ∀ (h : ℝ → EuclideanSpace ℝ (Fin d)), IsLinearSol A 0 h →
      ∀ t ≥ 0, ‖h t‖ ≤ C * Real.exp (-c * t) * ‖h 0‖ := fun h hh t ht ↦
    linear_exp_decay_of_isExpStableOn hu_int hv0 hv_deriv hex_sol hδ₀ hC hc hexp_bd hh ht
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z evec hevec hmv
  let u₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (evec i).re
  let u₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (evec i).im
  have hAu₁ : A u₁ = z.re • u₁ - z.im • u₂ := by
    ext i
    have hre := congrArg Complex.re (congrFun hmv i)
    simp only [A, Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, PiLp.sub_apply,
      PiLp.smul_apply] at hre ⊢
    exact hre
  have hAu₂ : A u₂ = z.im • u₁ + z.re • u₂ := by
    ext i
    have him := congrArg Complex.im (congrFun hmv i)
    simp only [A, Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, PiLp.add_apply,
      PiLp.smul_apply] at him ⊢
    linarith
  let sol (a b : EuclideanSpace ℝ (Fin d)) : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    Real.exp (z.re * t) • (Real.cos (z.im * t) • a - Real.sin (z.im * t) • b)
  have hsol (a b : EuclideanSpace ℝ (Fin d)) (ha : A a = z.re • a - z.im • b)
      (hb : A b = z.im • a + z.re • b) : IsLinearSol A 0 (sol a b) := by
    rw [isLinearSol_iff]; intro s
    have de : HasDerivAt (fun t ↦ Real.exp (z.re * t)) (Real.exp (z.re * s) * (z.re * 1)) s :=
      (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul z.re)
    have dc : HasDerivAt (fun t ↦ Real.cos (z.im * t)) (-Real.sin (z.im * s) * (z.im * 1)) s :=
      (Real.hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul z.im)
    have ds : HasDerivAt (fun t ↦ Real.sin (z.im * t)) (Real.cos (z.im * s) * (z.im * 1)) s :=
      (Real.hasDerivAt_sin _).comp s ((hasDerivAt_id s).const_mul z.im)
    refine (de.smul ((dc.smul_const a).sub (ds.smul_const b))).congr_deriv ?_
    dsimp only [sol]; rw [Pi.zero_apply, add_zero, map_smul, map_sub, map_smul, map_smul, ha, hb]
    ext i; simp only [Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  have hu₁₂_pos : 0 < ‖u₁‖ + ‖u₂‖ := by
    by_contra hle; push Not at hle
    have h1 : u₁ = 0 := norm_eq_zero.1 (le_antisymm (by linarith [norm_nonneg u₂]) (norm_nonneg u₁))
    have h2 : u₂ = 0 := norm_eq_zero.1 (le_antisymm (by linarith [norm_nonneg u₁]) (norm_nonneg u₂))
    exact hevec (funext fun i ↦ Complex.ext
      (by simpa [u₁] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h1)
      (by simpa [u₂] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h2))
  by_contra hge; push Not at hge
  have hpos : 0 < z.re + c := by linarith
  let t : ℝ := (2 * C) / (z.re + c)
  have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
  have h1 : ‖sol u₁ u₂ t‖ ≤ C * Real.exp (-c * t) * ‖u₁‖ := by
    simpa [sol] using hdecay (sol u₁ u₂) (hsol u₁ u₂ hAu₁ hAu₂) t ht
  have h2 : ‖sol u₂ (-u₁) t‖ ≤ C * Real.exp (-c * t) * ‖u₂‖ := by
    simpa [sol] using hdecay (sol u₂ (-u₁))
      (hsol u₂ (-u₁) (by simp [hAu₂, sub_neg_eq_add, add_comm])
        (by rw [map_neg, hAu₁, smul_neg]; abel)) t ht
  have hcomb (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x : EuclideanSpace ℝ (Fin d))
      (hx : a • sol u₁ u₂ t + b • sol u₂ (-u₁) t = Real.exp (z.re * t) • x) :
      Real.exp (z.re * t) * ‖x‖ ≤ C * Real.exp (-c * t) * (‖u₁‖ + ‖u₂‖) := by
    calc Real.exp (z.re * t) * ‖x‖ = ‖a • sol u₁ u₂ t + b • sol u₂ (-u₁) t‖ := by
          rw [hx, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ |a| * ‖sol u₁ u₂ t‖ + |b| * ‖sol u₂ (-u₁) t‖ := by
          simpa only [norm_smul, Real.norm_eq_abs] using
            norm_add_le (a • sol u₁ u₂ t) (b • sol u₂ (-u₁) t)
      _ ≤ 1 * ‖sol u₁ u₂ t‖ + 1 * ‖sol u₂ (-u₁) t‖ := by gcongr
      _ ≤ C * Real.exp (-c * t) * (‖u₁‖ + ‖u₂‖) := by linarith
  have hnu := hcomb (Real.cos (z.im * t)) (Real.sin (z.im * t))
    (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) u₁ (by
      ext i
      simp only [sol, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination Real.exp (z.re * t) * u₁ i * Real.cos_sq_add_sin_sq (z.im * t))
  have hnw := hcomb (-Real.sin (z.im * t)) (Real.cos (z.im * t))
    (by simpa using Real.abs_sin_le_one _) (Real.abs_cos_le_one _) u₂ (by
      ext i
      simp only [sol, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination Real.exp (z.re * t) * u₂ i * Real.cos_sq_add_sin_sq (z.im * t))
  have hdiv : Real.exp (z.re * t) ≤ 2 * C * Real.exp (-c * t) :=
    le_of_mul_le_mul_right (by linarith) hu₁₂_pos
  have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (c * t)).le
  rw [← Real.exp_add, show z.re * t + c * t = (z.re + c) * t by ring, mul_div_cancel₀ _ hpos.ne',
    mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  linarith [Real.add_one_le_exp (2 * C)]

/-! ### 2. Local Exponential Stability of the Washout Equilibrium (`\label{PropStabE0}`) -/

/-- At the washout equilibrium `washoutEquilibrium P = (S_in, 0, 0)`, `chemostatJacobian` is
diagonal with entries `-D, -D₁, -D₂`. -/
theorem chemostatJacobian_washoutEquilibrium {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂) :
    chemostatJacobian P f₁ f₂ (washoutEquilibrium P) =
      Matrix.diagonal ![-P.dilutionRate, -P.removalRateOne, -P.removalRateTwo] := by
  have hf1 : f₁ (P.feedConc, 0) = 0 := hf₁.zero_right hP.feedConc_pos.le
  have hf2 : f₂ (P.feedConc, 0) = 0 := hf₂.zero_right hP.feedConc_pos.le
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hf1, hf2]

/-- Under `P.HasPosRates` and `IsObligateMutualismGrowth`, the Jacobian at `washoutEquilibrium P`
is Hurwitz stable. -/
theorem isHurwitzStable_chemostatJacobian_washoutEquilibrium {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂) :
    (chemostatJacobian P f₁ f₂ (washoutEquilibrium P)).IsHurwitzStable := by
  rw [chemostatJacobian_washoutEquilibrium hP hf₁ hf₂, Matrix.isHurwitzStable_diagonal_iff]
  intro i; fin_cases i <;> simp [hP.dilutionRate_pos, hP.removalRateOne_pos, hP.removalRateTwo_pos]

/-- **Washout local exponential stability on `nonnegOrthant (Fin 3)`**: under `P.HasPosRates` and
`IsObligateMutualismGrowth`, `washoutEquilibrium P` is locally exponentially stable on
`ODE.nonnegOrthant (Fin 3)`. -/
theorem isExpStableOn_washoutEquilibrium {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂) :
    IsExpStableOn (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) (washoutEquilibrium P) :=
  isExpStableOn_of_hasFDerivAt_isHurwitzStable (chemostatField_washoutEquilibrium P f₁ f₂)
    (hasFDerivAt_chemostatField P hf₁ hf₂
      (mem_chemostatAttractorSet_iff.mp (washoutEquilibrium_mem_chemostatAttractorSet hP)).1)
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
      (isHurwitzStable_chemostatJacobian_washoutEquilibrium hP hf₁ hf₂))

/-- **Washout local exponential stability on `Set.univ`**: under `P.HasPosRates` and
`IsObligateMutualismGrowth`, `washoutEquilibrium P` is locally exponentially stable on `univ`. -/
theorem isExpStableOn_univ_washoutEquilibrium {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂) :
    IsExpStableOn (chemostatField P f₁ f₂) univ (washoutEquilibrium P) :=
  isExpStableOn_of_hasFDerivAt_isHurwitzStable (chemostatField_washoutEquilibrium P f₁ f₂)
    (hasFDerivAt_chemostatField P hf₁ hf₂
      (mem_chemostatAttractorSet_iff.mp (washoutEquilibrium_mem_chemostatAttractorSet hP)).1)
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
      (isHurwitzStable_chemostatJacobian_washoutEquilibrium hP hf₁ hf₂))

/-- **Washout local asymptotic stability on `nonnegOrthant (Fin 3)`**: under `P.HasPosRates` and
`IsObligateMutualismGrowth`, `washoutEquilibrium P` is asymptotically stable on
`ODE.nonnegOrthant (Fin 3)`. -/
theorem isAsympStableOn_washoutEquilibrium {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂) :
    IsAsympStableOn (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) (washoutEquilibrium P) :=
  (isExpStableOn_washoutEquilibrium hP hf₁ hf₂).isAsympStableOn

/-- **Washout local asymptotic stability (`IsLocallyAsymptoticallyStable`)**: under `P.HasPosRates`
and `IsObligateMutualismGrowth`, `washoutEquilibrium P` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_washoutEquilibrium {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂) :
    IsLocallyAsymptoticallyStable (chemostatField P f₁ f₂) (washoutEquilibrium P) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable
    (chemostatField_washoutEquilibrium P f₁ f₂)
    (hasFDerivAt_chemostatField P hf₁ hf₂
      (mem_chemostatAttractorSet_iff.mp (washoutEquilibrium_mem_chemostatAttractorSet hP)).1)
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
      (isHurwitzStable_chemostatJacobian_washoutEquilibrium hP hf₁ hf₂))

/-! ### 3. Positive Equilibrium Jacobian, Characteristic Polynomial, and `c₃` -/

private lemma growth_eq_removal_of_isPositiveEquilibrium {P : ChemostatParams}
    {f₁ f₂ : ℝ × ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    f₁ (u 0, u 2) = P.removalRateOne ∧ f₂ (u 0, u 1) = P.removalRateTwo := by
  obtain ⟨_, hu1, hu2, hfield⟩ := isPositiveEquilibrium_iff.mp hu
  obtain ⟨_, hc1, hc2⟩ := chemostatField_eq_zero_iff.mp hfield
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right hu1.ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_right hu2.ne')⟩

/-- Simplified `3 × 3` Jacobian matrix `J*` at a positive coexistence equilibrium
`u = (S*, x₁*, x₂*)`, where `f₁(S*, x₂*) = D₁` and `f₂(S*, x₁*) = D₂`. -/
theorem chemostatJacobian_of_isPositiveEquilibrium {P : ChemostatParams} {f₁ f₂ : ℝ × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    chemostatJacobian P f₁ f₂ u =
      let E := growthPartialS f₁ (u 0) (u 2)
      let F := growthPartialS f₂ (u 0) (u 1)
      let G := growthPartialPartner f₁ (u 0) (u 2)
      let H := growthPartialPartner f₂ (u 0) (u 1)
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => -P.dilutionRate - E * u 1 - F * u 2
        | 0, 1 => -P.removalRateOne - H * u 2
        | 0, 2 => -P.removalRateTwo - G * u 1
        | 1, 0 => E * u 1 | 1, 1 => 0 | 1, 2 => G * u 1
        | 2, 0 => F * u 2 | 2, 1 => H * u 2 | 2, 2 => 0 := by
  obtain ⟨hf1, hf2⟩ := growth_eq_removal_of_isPositiveEquilibrium hu
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hf1, hf2]

/-- Determinant identity `det(J*) = -c₃` at any positive equilibrium `u`. -/
theorem det_chemostatJacobian_eq_neg_routhCoeffThree {P : ChemostatParams} {f₁ f₂ : ℝ × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    (chemostatJacobian P f₁ f₂ u).det = -routhCoeffThree P f₁ f₂ u := by
  rw [chemostatJacobian_of_isPositiveEquilibrium hu, Matrix.det_fin_three, routhCoeffThree_def]
  simp only [Matrix.of_apply, Fin.isValue]
  ring

/-- **Characteristic polynomial at a positive equilibrium**:
`J*.charpoly = X ^ 3 + C c₁ * X ^ 2 + C c₂ * X + C c₃`. -/
theorem charpoly_chemostatJacobian_of_isPositiveEquilibrium {P : ChemostatParams}
    {f₁ f₂ : ℝ × ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    (chemostatJacobian P f₁ f₂ u).charpoly =
      X ^ 3 + C (routhCoeffOne P f₁ f₂ u) * X ^ 2 + C (routhCoeffTwo P f₁ f₂ u) * X +
        C (routhCoeffThree P f₁ f₂ u) := by
  have hJ := chemostatJacobian_of_isPositiveEquilibrium hu
  have htr : -(chemostatJacobian P f₁ f₂ u).trace = routhCoeffOne P f₁ f₂ u := by
    rw [hJ, Matrix.trace_fin_three, routhCoeffOne_def]
    simp only [Matrix.of_apply, Fin.isValue]
    ring
  have hm2 : (chemostatJacobian P f₁ f₂ u).principalMinorSum 2 = routhCoeffTwo P f₁ f₂ u := by
    rw [hJ, Matrix.principalMinorSum_two_fin_three, routhCoeffTwo_def]
    simp only [Matrix.of_apply, Fin.isValue]
    ring
  have hdet : -(chemostatJacobian P f₁ f₂ u).det = routhCoeffThree P f₁ f₂ u := by
    rw [det_chemostatJacobian_eq_neg_routhCoeffThree hu, neg_neg]
  rw [Matrix.charpoly_fin_three, ← htr, hm2, ← hdet, map_neg, map_neg]
  ring

/-- **Slope-product identity**: at any positive equilibrium `u`,
`F₁'(x₂*) * F₂'(x₁*) - 1 = -D * (D₁ F G + D₂ E H - D G H) / (D₁ D₂ E F)`. -/
theorem deriv_isocline_mul_sub_one_eq_of_isPositiveEquilibrium {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1) - 1 =
      let E := growthPartialS f₁ (u 0) (u 2)
      let F := growthPartialS f₂ (u 0) (u 1)
      let G := growthPartialPartner f₁ (u 0) (u 2)
      let H := growthPartialPartner f₂ (u 0) (u 1)
      (-P.dilutionRate *
          (P.removalRateOne * F * G + P.removalRateTwo * E * H - P.dilutionRate * G * H)) /
        (P.removalRateOne * P.removalRateTwo * E * F) := by
  obtain ⟨hu2_Ioo, hlt1, _, hu1_Ioo, hlt2, _⟩ :=
    hasStrictBoundaryGrowthThreshold_of_isPositiveEquilibrium hP hf₁ hf₂ hu
  obtain ⟨_, _, hx1, hx2, hs⟩ := (isPositiveEquilibrium_iff_isocline_eq hP hf₁ hf₂ u).mp hu
  have hd1 := deriv_isoclineFnOne hP hf₁ hu2_Ioo hlt1
  have hd2 := deriv_isoclineFnTwo hP hf₂ hu1_Ioo hlt2
  rw [← hx1, ← hs] at hd1
  rw [← hx2, ← hs] at hd2
  have hE : growthPartialS f₁ (u 0) (u 2) ≠ 0 :=
    (hf₁.growthPartialS_pos hu.apply_zero_pos.le (isPositiveEquilibrium_iff.mp hu).2.2.1).ne'
  have hF : growthPartialS f₂ (u 0) (u 1) ≠ 0 :=
    (hf₂.growthPartialS_pos hu.apply_zero_pos.le (isPositiveEquilibrium_iff.mp hu).2.1).ne'
  have hr1 : P.removalRateOne ≠ 0 := hP.removalRateOne_pos.ne'
  have hr2 : P.removalRateTwo ≠ 0 := hP.removalRateTwo_pos.ne'
  rw [hd1, hd2]
  field_simp
  ring

/-- **Third Routh–Hurwitz coefficient formula**: at any positive equilibrium `u`,
`c₃ = -(D₁ * D₂ * E * F / D) * (F₁'(x₂*) * F₂'(x₁*) - 1) * x₁* * x₂*`. -/
theorem routhCoeffThree_eq_of_isPositiveEquilibrium {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    routhCoeffThree P f₁ f₂ u =
      let E := growthPartialS f₁ (u 0) (u 2);
      let F := growthPartialS f₂ (u 0) (u 1);
      -(P.removalRateOne * P.removalRateTwo * E * F / P.dilutionRate) *
        (deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1) - 1) * u 1 * u 2 := by
  rw [deriv_isocline_mul_sub_one_eq_of_isPositiveEquilibrium hP hf₁ hf₂ hu, routhCoeffThree_def]
  have hd : P.dilutionRate ≠ 0 := hP.dilutionRate_pos.ne'
  have hr1 : P.removalRateOne ≠ 0 := hP.removalRateOne_pos.ne'
  have hr2 : P.removalRateTwo ≠ 0 := hP.removalRateTwo_pos.ne'
  have hE : growthPartialS f₁ (u 0) (u 2) ≠ 0 :=
    (hf₁.growthPartialS_pos hu.apply_zero_pos.le (isPositiveEquilibrium_iff.mp hu).2.2.1).ne'
  have hF : growthPartialS f₂ (u 0) (u 1) ≠ 0 :=
    (hf₂.growthPartialS_pos hu.apply_zero_pos.le (isPositiveEquilibrium_iff.mp hu).2.1).ne'
  field_simp

/-- Sign equivalence for `c₃`: `0 < c₃ ↔ F₁'(x₂*) * F₂'(x₁*) < 1`. -/
theorem routhCoeffThree_pos_iff_deriv_mul_lt_one {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    0 < routhCoeffThree P f₁ f₂ u ↔
      deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1) < 1 := by
  rw [routhCoeffThree_eq_of_isPositiveEquilibrium hP hf₁ hf₂ hu]
  obtain ⟨hu0, hu1, hu2, _⟩ := isPositiveEquilibrium_iff.mp hu
  have hE := hf₁.growthPartialS_pos hu0.le hu2
  have hF := hf₂.growthPartialS_pos hu0.le hu1
  let K : ℝ := (P.removalRateOne * P.removalRateTwo *
    growthPartialS f₁ (u 0) (u 2) * growthPartialS f₂ (u 0) (u 1) / P.dilutionRate) * u 1 * u 2
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos (mul_pos (div_pos (mul_pos (mul_pos (mul_pos hP.removalRateOne_pos
      hP.removalRateTwo_pos) hE) hF) hP.dilutionRate_pos) hu1) hu2
  have heq : -(P.removalRateOne * P.removalRateTwo * growthPartialS f₁ (u 0) (u 2) *
      growthPartialS f₂ (u 0) (u 1) / P.dilutionRate) *
      (deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1) - 1) * u 1 * u 2 =
      K * (1 - deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1)) := by
    dsimp [K]; ring
  rw [heq, mul_pos_iff_of_pos_left hK, sub_pos]

/-! ### 4. Routh–Hurwitz and Dynamical LES Equivalence (`\label{PropStabEe}`) -/

/-- At any positive equilibrium `u`, the first Routh–Hurwitz coefficient `c₁ = D + E x₁* + F x₂*`
is strictly positive. -/
theorem routhCoeffOne_pos_of_isPositiveEquilibrium {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    0 < routhCoeffOne P f₁ f₂ u := by
  obtain ⟨hu0, hu1, hu2, _⟩ := isPositiveEquilibrium_iff.mp hu
  have hE := hf₁.growthPartialS_pos hu0.le hu2
  have hF := hf₂.growthPartialS_pos hu0.le hu1
  rw [routhCoeffOne_def]
  linarith [hP.dilutionRate_pos, mul_pos hE hu1, mul_pos hF hu2]

/-- **Spectral Routh–Hurwitz criterion**: at a positive coexistence equilibrium `u`,
`chemostatJacobian P f₁ f₂ u` is Hurwitz stable if and only if
`F₁'(x₂*) * F₂'(x₁*) < 1` and `0 < routhCoeffFour P f₁ f₂ u`. -/
theorem isHurwitzStable_chemostatJacobian_iff {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    (chemostatJacobian P f₁ f₂ u).IsHurwitzStable ↔
      deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1) < 1 ∧
        0 < routhCoeffFour P f₁ f₂ u := by
  rw [Matrix.isHurwitzStable_iff, charpoly_chemostatJacobian_of_isPositiveEquilibrium hu,
    Polynomial.forall_re_neg_of_aeval_cubic_iff,
    ← routhCoeffThree_pos_iff_deriv_mul_lt_one hP hf₁ hf₂ hu, routhCoeffFour_def]
  have hc₁ := routhCoeffOne_pos_of_isPositiveEquilibrium hP hf₁ hf₂ hu
  refine ⟨fun ⟨_, _, hc₃, hprod⟩ ↦ ⟨hc₃, sub_pos.mpr hprod⟩, fun ⟨hc₃, hc₄⟩ ↦ ⟨hc₁, ?_, hc₃, ?_⟩⟩
  · nlinarith
  · linarith

/-- **Sufficient condition for local exponential stability on `nonnegOrthant (Fin 3)`**:
`F₁'(x₂*) * F₂'(x₁*) < 1` and `0 < c₄` imply `IsExpStableOn` on `ODE.nonnegOrthant (Fin 3)`. -/
theorem isExpStableOn_of_deriv_mul_lt_one_and_routhCoeffFour_pos {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u)
    (hslope : deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1) < 1)
    (hc₄ : 0 < routhCoeffFour P f₁ f₂ u) :
    IsExpStableOn (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u :=
  isExpStableOn_of_hasFDerivAt_isHurwitzStable (isPositiveEquilibrium_iff.mp hu).2.2.2
    (hasFDerivAt_chemostatField P hf₁ hf₂ hu.isChemostatEquilibrium.1)
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
      ((isHurwitzStable_chemostatJacobian_iff hP hf₁ hf₂ hu).mpr ⟨hslope, hc₄⟩))

/-- **Sufficient condition for local exponential stability on `Set.univ`**:
`F₁'(x₂*) * F₂'(x₁*) < 1` and `0 < c₄` imply `IsExpStableOn` on `univ`. -/
theorem isExpStableOn_univ_of_deriv_mul_lt_one_and_routhCoeffFour_pos {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u)
    (hslope : deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1) < 1)
    (hc₄ : 0 < routhCoeffFour P f₁ f₂ u) :
    IsExpStableOn (chemostatField P f₁ f₂) univ u :=
  isExpStableOn_of_hasFDerivAt_isHurwitzStable (isPositiveEquilibrium_iff.mp hu).2.2.2
    (hasFDerivAt_chemostatField P hf₁ hf₂ hu.isChemostatEquilibrium.1)
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
      ((isHurwitzStable_chemostatJacobian_iff hP hf₁ hf₂ hu).mpr ⟨hslope, hc₄⟩))

private lemma isPositiveEquilibrium_mem_interior_nonnegOrthant {P : ChemostatParams}
    {f₁ f₂ : ℝ × ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    u ∈ interior (nonnegOrthant (Fin 3)) := by
  obtain ⟨hu0, hu1, hu2, _⟩ := isPositiveEquilibrium_iff.mp hu
  let r : ℝ := min (u 0) (min (u 1) (u 2))
  have hr : 0 < r := lt_min hu0 (lt_min hu1 hu2)
  refine mem_interior.mpr ⟨ball u r, fun v hv i ↦ ?_, isOpen_ball, mem_ball_self hr⟩
  have hle : |v i - u i| ≤ dist v u := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using PiLp.norm_apply_le (v - u) i
  have hlt : |v i - u i| < r := hle.trans_lt (mem_ball.mp hv)
  have hui : r ≤ u i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  linarith [(abs_lt.mp hlt).1]

/-- **Full dynamical local exponential stability equivalence**: a positive coexistence equilibrium
`u` is locally exponentially stable on `ODE.nonnegOrthant (Fin 3)` if and only if
`F₁'(x₂*) * F₂'(x₁*) < 1` and `0 < routhCoeffFour P f₁ f₂ u`. -/
theorem isExpStableOn_iff_deriv_mul_lt_one_and_routhCoeffFour_pos {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    IsExpStableOn (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u ↔
      deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1) < 1 ∧
        0 < routhCoeffFour P f₁ f₂ u := by
  refine ⟨fun hexp ↦ (isHurwitzStable_chemostatJacobian_iff hP hf₁ hf₂ hu).mp ?_,
    fun ⟨hslope, hc₄⟩ ↦
      isExpStableOn_of_deriv_mul_lt_one_and_routhCoeffFour_pos hP hf₁ hf₂ hu hslope hc₄⟩
  have hu_int := isPositiveEquilibrium_mem_interior_nonnegOrthant hu
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu_int)
  exact isHurwitzStable_of_isExpStableOn_of_hasFDerivAt hu_int
    (isPositiveEquilibrium_iff.mp hu).2.2.2
    (hasFDerivAt_chemostatField P hf₁ hf₂ hu.isChemostatEquilibrium.1)
    ⟨r, hr, fun x₀ hx₀ ↦ exists_isGlobalForwardODESol_chemostatField hP hf₁ hf₂ (hr_sub hx₀)⟩
    hexp

/-! ### 5. Hopf Spectral Criterion (`\label{SectionHopfBif}`) -/

/-- **Hopf spectral criterion**: at a positive coexistence equilibrium `u` with
`0 < routhCoeffTwo P f₁ f₂ u` and `routhCoeffFour P f₁ f₂ u = 0`, the characteristic polynomial of
`J*` factors as `(X + C c₁) * (X ^ 2 + C c₂)`, with negative real eigenvalue `-c₁` and purely
imaginary pair `±i √c₂` (`√c₂ > 0`), so `J*` is not Hurwitz stable and `u` is not locally
exponentially stable on `ODE.nonnegOrthant (Fin 3)`. -/
theorem hopf_spectrum_of_routhCoeffFour_eq_zero {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u)
    (hc₂ : 0 < routhCoeffTwo P f₁ f₂ u) (hc₄ : routhCoeffFour P f₁ f₂ u = 0) :
    (chemostatJacobian P f₁ f₂ u).charpoly =
        (X + C (routhCoeffOne P f₁ f₂ u)) * (X ^ 2 + C (routhCoeffTwo P f₁ f₂ u)) ∧
      ((chemostatJacobian P f₁ f₂ u).charpoly.IsRoot (-routhCoeffOne P f₁ f₂ u) ∧
        -routhCoeffOne P f₁ f₂ u < 0) ∧
      (0 < Real.sqrt (routhCoeffTwo P f₁ f₂ u) ∧
        aeval (⟨0, Real.sqrt (routhCoeffTwo P f₁ f₂ u)⟩ : ℂ)
          (chemostatJacobian P f₁ f₂ u).charpoly = 0 ∧
        aeval (⟨0, -Real.sqrt (routhCoeffTwo P f₁ f₂ u)⟩ : ℂ)
          (chemostatJacobian P f₁ f₂ u).charpoly = 0) ∧
      ¬ (chemostatJacobian P f₁ f₂ u).IsHurwitzStable ∧
      ¬ IsExpStableOn (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u := by
  set c₁ := routhCoeffOne P f₁ f₂ u
  set c₂ := routhCoeffTwo P f₁ f₂ u
  set c₃ := routhCoeffThree P f₁ f₂ u
  have hc₃_eq : c₃ = c₁ * c₂ := by
    have hdef := routhCoeffFour_def P f₁ f₂ u
    change routhCoeffFour P f₁ f₂ u = c₁ * c₂ - c₃ at hdef
    linarith
  have hfac : (chemostatJacobian P f₁ f₂ u).charpoly = (X + C c₁) * (X ^ 2 + C c₂) := by
    rw [charpoly_chemostatJacobian_of_isPositiveEquilibrium hu]
    change X ^ 3 + C c₁ * X ^ 2 + C c₂ * X + C c₃ = _
    rw [hc₃_eq, map_mul]
    ring
  have hc₁_pos : 0 < c₁ := routhCoeffOne_pos_of_isPositiveEquilibrium hP hf₁ hf₂ hu
  have hroot_real : (chemostatJacobian P f₁ f₂ u).charpoly.IsRoot (-c₁) := by
    rw [IsRoot, hfac, eval_mul, eval_add, eval_X, eval_C, neg_add_cancel, zero_mul]
  have hsq (w : ℝ) (hw : w ^ 2 = c₂) : (⟨0, w⟩ : ℂ) ^ 2 + (c₂ : ℂ) = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.zero_re, mul_zero,
        zero_sub]
      linarith
    · simp [sq]
  have haeval (w : ℝ) (hw : w ^ 2 = c₂) :
      aeval (⟨0, w⟩ : ℂ) (chemostatJacobian P f₁ f₂ u).charpoly = 0 := by
    rw [hfac]
    simp only [map_mul, map_add, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
    rw [hsq w hw, mul_zero]
  have haeval_plus := haeval (Real.sqrt c₂) (Real.sq_sqrt hc₂.le)
  have haeval_minus := haeval (-Real.sqrt c₂) (by rw [neg_sq, Real.sq_sqrt hc₂.le])
  have hnot_hurwitz : ¬ (chemostatJacobian P f₁ f₂ u).IsHurwitzStable := fun h ↦ by
    linarith [((isHurwitzStable_chemostatJacobian_iff hP hf₁ hf₂ hu).mp h).2]
  have hnot_exp : ¬ IsExpStableOn (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u := fun h ↦ by
    linarith [((isExpStableOn_iff_deriv_mul_lt_one_and_routhCoeffFour_pos hP hf₁ hf₂ hu).mp h).2]
  exact ⟨hfac, ⟨hroot_real, neg_lt_zero.mpr hc₁_pos⟩,
    ⟨Real.sqrt_pos.mpr hc₂, haeval_plus, haeval_minus⟩, hnot_hurwitz, hnot_exp⟩

/-- **Hopf spectral criterion under `c₃ > 0`**: at a positive coexistence equilibrium `u`,
`0 < routhCoeffThree P f₁ f₂ u` and `routhCoeffFour P f₁ f₂ u = 0` automatically imply
`0 < routhCoeffTwo P f₁ f₂ u`, yielding the full Hopf spectral breakdown. -/
theorem hopf_spectrum_of_routhCoeffThree_pos_of_routhCoeffFour_eq_zero {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u)
    (hc₃ : 0 < routhCoeffThree P f₁ f₂ u) (hc₄ : routhCoeffFour P f₁ f₂ u = 0) :
    0 < routhCoeffTwo P f₁ f₂ u ∧
      (chemostatJacobian P f₁ f₂ u).charpoly =
        (X + C (routhCoeffOne P f₁ f₂ u)) * (X ^ 2 + C (routhCoeffTwo P f₁ f₂ u)) ∧
      ((chemostatJacobian P f₁ f₂ u).charpoly.IsRoot (-routhCoeffOne P f₁ f₂ u) ∧
        -routhCoeffOne P f₁ f₂ u < 0) ∧
      (0 < Real.sqrt (routhCoeffTwo P f₁ f₂ u) ∧
        aeval (⟨0, Real.sqrt (routhCoeffTwo P f₁ f₂ u)⟩ : ℂ)
          (chemostatJacobian P f₁ f₂ u).charpoly = 0 ∧
        aeval (⟨0, -Real.sqrt (routhCoeffTwo P f₁ f₂ u)⟩ : ℂ)
          (chemostatJacobian P f₁ f₂ u).charpoly = 0) ∧
      ¬ (chemostatJacobian P f₁ f₂ u).IsHurwitzStable ∧
      ¬ IsExpStableOn (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u := by
  have hc₁ : 0 < routhCoeffOne P f₁ f₂ u :=
    routhCoeffOne_pos_of_isPositiveEquilibrium hP hf₁ hf₂ hu
  have hc₂ : 0 < routhCoeffTwo P f₁ f₂ u := by
    rw [routhCoeffFour_def] at hc₄
    nlinarith
  exact ⟨hc₂, hopf_spectrum_of_routhCoeffFour_eq_zero hP hf₁ hf₂ hu hc₂ hc₄⟩

/-! ### 6. Mortality-Free (`D₁ = D₂ = D`) Stability Equivalence (`\label{PropExisStab}`) -/

private lemma noMortality_hasPosRates {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    (ChemostatParams.noMortality s d).HasPosRates := by
  simp only [ChemostatParams.hasPosRates_iff, ChemostatParams.noMortality_feedConc,
    ChemostatParams.noMortality_dilutionRate, ChemostatParams.noMortality_removalRateOne,
    ChemostatParams.noMortality_removalRateTwo]
  exact ⟨hs, hd, hd, hd⟩

/-- **Slope-product determinant identity without mortality**: when `D₁ = D₂ = D`,
`F * G + E * H - G * H = (1 - F₁'(x₂*) * F₂'(x₁*)) * E * F`. -/
theorem growth_det_identity_of_noMortality {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)}
    (hu : IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u) :
    let P := ChemostatParams.noMortality s d
    let E := growthPartialS f₁ (u 0) (u 2)
    let F := growthPartialS f₂ (u 0) (u 1)
    let G := growthPartialPartner f₁ (u 0) (u 2)
    let H := growthPartialPartner f₂ (u 0) (u 1)
    F * G + E * H - G * H =
      (1 - deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1)) * E * F := by
  dsimp only
  have hP := noMortality_hasPosRates hs hd
  have hrel := deriv_isocline_mul_sub_one_eq_of_isPositiveEquilibrium hP hf₁ hf₂ hu
  dsimp only at hrel
  simp only [ChemostatParams.noMortality_dilutionRate, ChemostatParams.noMortality_removalRateOne,
    ChemostatParams.noMortality_removalRateTwo] at hrel
  obtain ⟨hu0, hu1, hu2, _⟩ := isPositiveEquilibrium_iff.mp hu
  have hE : growthPartialS f₁ (u 0) (u 2) ≠ 0 := (hf₁.growthPartialS_pos hu0.le hu2).ne'
  have hF : growthPartialS f₂ (u 0) (u 1) ≠ 0 := (hf₂.growthPartialS_pos hu0.le hu1).ne'
  have hden : d * d * growthPartialS f₁ (u 0) (u 2) * growthPartialS f₂ (u 0) (u 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hd.ne' hd.ne') hE) hF
  have hmul :
      (deriv (isoclineFnOne (ChemostatParams.noMortality s d) f₁) (u 2) *
        deriv (isoclineFnTwo (ChemostatParams.noMortality s d) f₂) (u 1) - 1) *
        (d * d * growthPartialS f₁ (u 0) (u 2) * growthPartialS f₂ (u 0) (u 1)) =
      -d * (d * growthPartialS f₂ (u 0) (u 1) * growthPartialPartner f₁ (u 0) (u 2) +
        d * growthPartialS f₁ (u 0) (u 2) * growthPartialPartner f₂ (u 0) (u 1) -
        d * growthPartialPartner f₁ (u 0) (u 2) * growthPartialPartner f₂ (u 0) (u 1)) := by
    rw [hrel, div_mul_cancel₀ _ hden]
  apply mul_left_cancel₀ (mul_ne_zero hd.ne' hd.ne')
  linear_combination hmul

/-- **Positivity of `c₄` in the mortality-free regime**: when `D₁ = D₂ = D`,
`0 < routhCoeffThree` automatically implies `0 < routhCoeffFour`. -/
theorem routhCoeffFour_pos_of_noMortality_of_routhCoeffThree_pos {s d : ℝ}
    (hs : 0 < s) (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)}
    (hu : IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u)
    (hc₃ : 0 < routhCoeffThree (ChemostatParams.noMortality s d) f₁ f₂ u) :
    0 < routhCoeffFour (ChemostatParams.noMortality s d) f₁ f₂ u := by
  have hP := noMortality_hasPosRates hs hd
  have hslope := (routhCoeffThree_pos_iff_deriv_mul_lt_one hP hf₁ hf₂ hu).mp hc₃
  obtain ⟨hu0, hu1, hu2, _⟩ := isPositiveEquilibrium_iff.mp hu
  set E := growthPartialS f₁ (u 0) (u 2)
  set F := growthPartialS f₂ (u 0) (u 1)
  set G := growthPartialPartner f₁ (u 0) (u 2)
  set H := growthPartialPartner f₂ (u 0) (u 1)
  have hE : 0 < E := hf₁.growthPartialS_pos hu0.le hu2
  have hF : 0 < F := hf₂.growthPartialS_pos hu0.le hu1
  have hdet := growth_det_identity_of_noMortality hs hd hf₁ hf₂ hu
  dsimp only at hdet
  have hdet_pos : 0 < F * G + E * H - G * H :=
    hdet.symm ▸ mul_pos (mul_pos (sub_pos.mpr hslope) hE) hF
  rw [routhCoeffFour_expanded_eq]
  dsimp only
  simp only [ChemostatParams.noMortality_dilutionRate, ChemostatParams.noMortality_removalRateOne,
    ChemostatParams.noMortality_removalRateTwo, sub_self, zero_mul, add_zero]
  change 0 < d * E ^ 2 * u 1 ^ 2 + d * F ^ 2 * u 2 ^ 2 + d * d * E * u 1 + d * d * F * u 2 +
    (d + d) * E * F * u 1 * u 2 + (F * G + E * H - G * H) *
      (E * u 1 ^ 2 * u 2 + F * u 1 * u 2 ^ 2)
  have h1 : 0 < d * E ^ 2 * u 1 ^ 2 := by positivity
  have hrest : 0 ≤ d * F ^ 2 * u 2 ^ 2 + d * d * E * u 1 + d * d * F * u 2 +
      (d + d) * E * F * u 1 * u 2 + (F * G + E * H - G * H) *
        (E * u 1 ^ 2 * u 2 + F * u 1 * u 2 ^ 2) := by positivity
  linarith

/-- **Mortality-free Hurwitz stability criterion**: when `D₁ = D₂ = D`, the Jacobian at a positive
equilibrium `u` is Hurwitz stable iff `F₁'(x₂*) * F₂'(x₁*) < 1`. -/
theorem isHurwitzStable_chemostatJacobian_noMortality_iff {s d : ℝ}
    (hs : 0 < s) (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)}
    (hu : IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u) :
    (chemostatJacobian (ChemostatParams.noMortality s d) f₁ f₂ u).IsHurwitzStable ↔
      deriv (isoclineFnOne (ChemostatParams.noMortality s d) f₁) (u 2) *
        deriv (isoclineFnTwo (ChemostatParams.noMortality s d) f₂) (u 1) < 1 := by
  have hP := noMortality_hasPosRates hs hd
  rw [isHurwitzStable_chemostatJacobian_iff hP hf₁ hf₂ hu]
  refine ⟨fun h ↦ h.1, fun hslope ↦ ⟨hslope, ?_⟩⟩
  exact routhCoeffFour_pos_of_noMortality_of_routhCoeffThree_pos hs hd hf₁ hf₂ hu
    ((routhCoeffThree_pos_iff_deriv_mul_lt_one hP hf₁ hf₂ hu).mpr hslope)

/-- **Mortality-free local exponential stability equivalence**: when `D₁ = D₂ = D`, a positive
coexistence equilibrium `u` is locally exponentially stable on `ODE.nonnegOrthant (Fin 3)` if and
only if `F₁'(x₂*) * F₂'(x₁*) < 1`. -/
theorem isExpStableOn_noMortality_iff {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)}
    (hu : IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u) :
    IsExpStableOn (chemostatField (ChemostatParams.noMortality s d) f₁ f₂)
        (nonnegOrthant (Fin 3)) u ↔
      deriv (isoclineFnOne (ChemostatParams.noMortality s d) f₁) (u 2) *
        deriv (isoclineFnTwo (ChemostatParams.noMortality s d) f₂) (u 1) < 1 := by
  have hP := noMortality_hasPosRates hs hd
  rw [isExpStableOn_iff_deriv_mul_lt_one_and_routhCoeffFour_pos hP hf₁ hf₂ hu]
  refine ⟨fun h ↦ h.1, fun hslope ↦ ⟨hslope, ?_⟩⟩
  exact routhCoeffFour_pos_of_noMortality_of_routhCoeffThree_pos hs hd hf₁ hf₂ hu
    ((routhCoeffThree_pos_iff_deriv_mul_lt_one hP hf₁ hf₂ hu).mpr hslope)

end Papers.arxiv_2603_11002
