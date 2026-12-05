module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Laura Zinnel,
   "A Primal-Dual Level Set Method for Computing Geodesic Distances",
   arXiv:2601.23244 (v1), https://arxiv.org/abs/2601.23244.
   Original paper copyright (c) 2026 Hailiang Liu, Laura Zinnel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2601_23244.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Variational Geodesic Equivalence and Saddle-Point Optimality Conditions

Formalization of Sections 2.1 and 2.2 of Liu and Zinnel (`arXiv:2601.23244v1`): chord-length-energy
inequalities, regularized arc-length reparametrization, equality $L(p, q) = d(p, q)$, constant-speed
and $m$-power velocity minimization equivalences, unit-sphere great-circle witnesses and
counterexample, first variation of $\mathcal{L}[\gamma, \lambda]$, and equivalence between
first-order optimality pairs and level-set geodesics.

## Main declarations

- `Papers.arxiv_2601_23244.integral_curveVel_eq_sub`,
`Papers.arxiv_2601_23244.norm_sub_le_curveLength`,
  `Papers.arxiv_2601_23244.rpow_curveLength_le_curvePEnergy`,
  `Papers.arxiv_2601_23244.rpow_curveLength_eq_curvePEnergy_iff`,
  `Papers.arxiv_2601_23244.curveLength_le_sqrt_curvePEnergy_two`: Fundamental Theorem of Calculus
  for
  `curveVel`, chord-length lower bound, strict-convexity Hölder/Jensen inequality and equality
  characterization ($m > 1$), and Cauchy-Schwarz bound.
- `Papers.arxiv_2601_23244.norm_sub_le_geodesicLength`,
  `Papers.arxiv_2601_23244.geodesicLength_le_geodesicEnergyDist`,
  `Papers.arxiv_2601_23244.exists_admissible_reparam_norm_curveVel_le`,
  `Papers.arxiv_2601_23244.geodesicLength_eq_geodesicEnergyDist`,
  `Papers.arxiv_2601_23244.geodesicLength_eq_geodesicEnergyDist_of_isLevelSetGeodesic`,
  `Papers.arxiv_2601_23244.csInf_curvePEnergy_eq_rpow_geodesicEnergyDist`,
  `Papers.arxiv_2601_23244.curveLength_eq_geodesicLength_of_isMinimalGeodesic`,
  `Papers.arxiv_2601_23244.curveLength_eq_geodesicEnergyDist_of_isMinimalGeodesic`: infimal
  distance
  bounds, regularized arc-length reparametrization, and unconditional $L(p, q) = d(p, q)$.
- `Papers.arxiv_2601_23244.isConstantSpeedCurve_of_isLevelSetGeodesic`,
  `Papers.arxiv_2601_23244.lemma1_c1_equiv`,
  `Papers.arxiv_2601_23244.lemma1_equiv_of_isLevelSetGeodesic`,
  `Papers.arxiv_2601_23244.planarGreatCircle`,
  `Papers.arxiv_2601_23244.isMinimalGeodesic_planarGreatCircle_pi_div_two`,
  `Papers.arxiv_2601_23244.geodesicLength_sphereSignedDist_stdBasisVec`,
  `Papers.arxiv_2601_23244.geodesicEnergyDist_sphereSignedDist_stdBasisVec`,
  `Papers.arxiv_2601_23244.lemma1_nonminimal_counterexample`: constant speed of geodesics,
  repaired
  variational equivalences for $m > 1$, minimal quarter great-circle geodesic on $S^2$, and
  three-quarter great-circle counterexample to unmodified `(i) ⇒ (ii)`/`(iii)`.
- `Papers.arxiv_2601_23244.integral_inner_curveVel_eq_sub`,
  `Papers.arxiv_2601_23244.first_variation_geodesicLagrangian_with_boundary`,
  `Papers.arxiv_2601_23244.first_variation_geodesicLagrangian`,
  `Papers.arxiv_2601_23244.isOptimalityPair_iff_first_variation_zero`,
  `Papers.arxiv_2601_23244.isOptimalityPair_imp_isLevelSetGeodesic`,
  `Papers.arxiv_2601_23244.exists_isOptimalityPair_iff_isLevelSetGeodesic`,
  `Papers.arxiv_2601_23244.isOptimalityPair_multiplier_eq`,
  `Papers.arxiv_2601_23244.exists_continuousOn_isOptimalityPair_of_isLevelSetGeodesic`:
  integration by
  parts, first variation of $\mathcal{L}$, stationarity characterization of `IsOptimalityPair`, and
  equivalence between optimality pairs and level-set geodesics.

## Source correspondence

- Section 2.1 (`ll. 228–244`): `Papers.arxiv_2601_23244.integral_curveVel_eq_sub`,
  `Papers.arxiv_2601_23244.norm_sub_le_curveLength`,
  `Papers.arxiv_2601_23244.curveLength_le_sqrt_curvePEnergy_two`,
  `Papers.arxiv_2601_23244.norm_sub_le_geodesicLength`,
  `Papers.arxiv_2601_23244.geodesicLength_le_geodesicEnergyDist`,
  `Papers.arxiv_2601_23244.exists_admissible_reparam_norm_curveVel_le`,
  `Papers.arxiv_2601_23244.geodesicLength_eq_geodesicEnergyDist`,
  `Papers.arxiv_2601_23244.curveLength_eq_geodesicLength_of_isMinimalGeodesic`,
  `Papers.arxiv_2601_23244.curveLength_eq_geodesicEnergyDist_of_isMinimalGeodesic`.
- Section 2.1, Lemma 1 (`ll. 245–287`):
  `Papers.arxiv_2601_23244.geodesicLength_eq_geodesicEnergyDist_of_isLevelSetGeodesic`,
  `Papers.arxiv_2601_23244.rpow_curveLength_le_curvePEnergy`,
  `Papers.arxiv_2601_23244.rpow_curveLength_eq_curvePEnergy_iff`,
  `Papers.arxiv_2601_23244.csInf_curvePEnergy_eq_rpow_geodesicEnergyDist`,
  `Papers.arxiv_2601_23244.isConstantSpeedCurve_of_isLevelSetGeodesic`,
  `Papers.arxiv_2601_23244.lemma1_c1_equiv`,
  `Papers.arxiv_2601_23244.lemma1_equiv_of_isLevelSetGeodesic`,
  `Papers.arxiv_2601_23244.planarGreatCircle`,
  `Papers.arxiv_2601_23244.isMinimalGeodesic_planarGreatCircle_pi_div_two`,
  `Papers.arxiv_2601_23244.geodesicLength_sphereSignedDist_stdBasisVec`,
  `Papers.arxiv_2601_23244.geodesicEnergyDist_sphereSignedDist_stdBasisVec`,
  `Papers.arxiv_2601_23244.lemma1_nonminimal_counterexample`.
- Section 2.2 and Lemma 2 (`ll. 300–326`):
  `Papers.arxiv_2601_23244.integral_inner_curveVel_eq_sub`,
  `Papers.arxiv_2601_23244.first_variation_geodesicLagrangian_with_boundary`,
  `Papers.arxiv_2601_23244.first_variation_geodesicLagrangian`,
  `Papers.arxiv_2601_23244.isOptimalityPair_iff_first_variation_zero`,
  `Papers.arxiv_2601_23244.isOptimalityPair_imp_isLevelSetGeodesic`,
  `Papers.arxiv_2601_23244.exists_isOptimalityPair_iff_isLevelSetGeodesic`,
  `Papers.arxiv_2601_23244.isOptimalityPair_multiplier_eq`,
  `Papers.arxiv_2601_23244.exists_continuousOn_isOptimalityPair_of_isLevelSetGeodesic`.

## Formalization Notes

- Section 2.1, Lemma 1 (`ll. 247–255`, `arXiv:2601.23244v1`): in the equivalence between `(i)` a
  constant-speed geodesic, `(ii)` $\|\dot{\gamma}(t)\| = d(\gamma(0), \gamma(1))$ on $[0, 1]$, and
  `(iii)` minimizing $\int_0^1 \|\dot{\gamma}(t)\|^m\,dt$ ($m > 1$), the proof (`ll. 257`) treats
  "geodesic" as an arc-length minimizer (`ll. 232`) rather than a curve with normal acceleration as
  defined in Sections 1.1 (`ll. 127–131`) and 2.2 (`ll. 315`). Under
  `Papers.arxiv_2601_23244.IsLevelSetGeodesic`, `(i)` does not imply `(ii)` or `(iii)`, as shown
  on the
  unit sphere $\{\|x\| - 1 = 0\}$ by the $3\pi/2$ great-circle arc
  (`Papers.arxiv_2601_23244.lemma1_nonminimal_counterexample`). Including length minimality
  restores the
  three-way equivalence (`Papers.arxiv_2601_23244.lemma1_c1_equiv`,
  `Papers.arxiv_2601_23244.lemma1_equiv_of_isLevelSetGeodesic`).
-/

@[expose] public section

namespace Papers.arxiv_2601_23244

open EuclideanGeometry Filter MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private analytic helpers -/

private def unitClamp (t : ℝ) : ℝ := max 0 (min 1 t)
private lemma continuous_unitClamp : Continuous unitClamp :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma unitClamp_mem_Icc (t : ℝ) : unitClamp t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private lemma unitClamp_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : unitClamp t = t := by
  dsimp only [unitClamp]; rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma eq_zero_of_continuousOn_Icc_of_eq_zero_on_Ioo {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1)) (h0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := fun t ht ↦ by
  have hcl : t ∈ closure (Set.Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  exact tendsto_nhds_unique' (mem_closure_iff_nhdsWithin_neBot.mp hcl)
    ((hf t ht).tendsto.mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with s hs using (h0 s hs).symm))

/-- If a continuous nonnegative function on $[0, 1]$ has zero interval integral on $[0, 1]$, then it
vanishes identically on $[0, 1]$. -/
theorem eq_zero_of_continuousOn_nonneg_integral_eq_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 1)) (hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t)
    (hint : ∫ t in (0 : ℝ)..1, f t = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
  let g : ℝ → ℝ := fun t ↦ f (unitClamp t)
  have hg_cont : Continuous g := hf_cont.comp_continuous continuous_unitClamp unitClamp_mem_Icc
  let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, g u
  have hd : ∀ t : ℝ, HasDerivAt G (g t) t := fun t ↦
    (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hmono : Monotone G := monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) fun t ↦ by
    rw [(hd t).deriv]; exact hf_nn (unitClamp t) (unitClamp_mem_Icc t)
  have hG1 : G 1 = 0 := (intervalIntegral.integral_congr
    (by rw [uIcc_of_le zero_le_one]; exact fun t ht ↦ congrArg f (unitClamp_eq_of_mem_Icc ht)))
    |>.trans hint
  have hG0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, G t = 0 := fun t ht ↦
    le_antisymm (hG1 ▸ hmono ht.2) ((intervalIntegral.integral_same : G 0 = 0) ▸ hmono ht.1)
  intro t ht
  have hud := uniqueDiffOn_Icc zero_lt_one t ht
  rw [← unitClamp_eq_of_mem_Icc ht]
  exact ((hd t).hasDerivWithinAt.derivWithin hud).symm.trans
    (((hasDerivWithinAt_const t (Set.Icc 0 1) (0 : ℝ)).congr hG0 (hG0 t ht)).derivWithin hud)

private lemma rpow_subgradient_nonneg_and_eq_zero_iff {m c x : ℝ}
    (hm : 1 < m) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ x ^ m - c ^ m - m * c ^ (m - 1) * (x - c) ∧
      (x ^ m - c ^ m - m * c ^ (m - 1) * (x - c) = 0 ↔ x = c) := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [Real.zero_rpow hm0.ne', Real.zero_rpow hm1.ne']; simp only [mul_zero, zero_mul, sub_zero]
    refine ⟨Real.rpow_nonneg hx m, ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.zero_rpow hm0.ne']⟩⟩
    by_contra hne; exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hx (Ne.symm hne)) m).ne' h
  · let ψ : ℝ → ℝ := fun u ↦ u ^ m - c ^ m - m * c ^ (m - 1) * (u - c)
    have hψ_d : ∀ u : ℝ, HasDerivAt ψ (m * u ^ (m - 1) - m * c ^ (m - 1)) u := fun u ↦
      ((Real.hasDerivAt_rpow_const (Or.inr hm.le)).sub_const (c ^ m)).sub
        (by simpa using ((hasDerivAt_id' u).sub_const c).const_mul (m * c ^ (m - 1)))
    have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun u ↦ (hψ_d u).continuousAt
    have hψc : ψ c = 0 := by simp [ψ]
    have hlt : x < c → 0 < ψ x := fun hxc ↦ hψc ▸
      strictAntiOn_of_deriv_neg (convex_Icc x c) hψ_cont.continuousOn (fun u hu ↦ by
        rw [interior_Icc] at hu; rw [(hψ_d u).deriv]
        have hp := Real.strictMonoOn_rpow_Ici_of_exponent_pos hm1 (hx.trans hu.1.le) hc_pos.le hu.2
        nlinarith) ⟨le_rfl, hxc.le⟩ ⟨hxc.le, le_rfl⟩ hxc
    have hgt : c < x → 0 < ψ x := fun hcx ↦ hψc ▸
      strictMonoOn_of_deriv_pos (convex_Icc c x) hψ_cont.continuousOn (fun u hu ↦ by
        rw [interior_Icc] at hu; rw [(hψ_d u).deriv]
        have hp := Real.strictMonoOn_rpow_Ici_of_exponent_pos hm1 hc_pos.le
          (hc_pos.trans hu.1).le hu.1
        nlinarith) ⟨le_rfl, hcx.le⟩ ⟨hcx.le, le_rfl⟩ hcx
    refine ⟨?_, ⟨fun h0 ↦ ?_, by rintro rfl; exact hψc⟩⟩
    · rcases lt_trichotomy x c with h | rfl | h
      · exact (hlt h).le
      · exact hψc.ge
      · exact (hgt h).le
    · rcases lt_trichotomy x c with h | rfl | h
      · linarith [hlt h]
      · rfl
      · linarith [hgt h]

private lemma integral_curveVel_rpow_subgradient {γ : ℝ → ℝ³} (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    {m : ℝ} (hm : 1 < m) :
    ∫ t in (0 : ℝ)..1, (‖curveVel γ t‖ ^ m - curveLength γ ^ m -
      m * curveLength γ ^ (m - 1) * (‖curveVel γ t‖ - curveLength γ)) =
      curvePEnergy m γ - curveLength γ ^ m := by
  set c := curveLength γ
  have hf_cont : ContinuousOn (fun t ↦ ‖curveVel γ t‖) (Set.Icc 0 1) :=
    (continuousOn_curveVel hγ).norm
  have hint_f := hf_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hint_fm := (hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  rw [intervalIntegral.integral_sub (hint_fm.sub (intervalIntegrable_const (c := c ^ m)))
      ((hint_f.sub (intervalIntegrable_const (c := c))).const_mul (m * c ^ (m - 1))),
    intervalIntegral.integral_sub hint_fm intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint_f intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    ← curvePEnergy_def, ← curveLength_def]
  simp only [sub_zero, one_smul]
  change curvePEnergy m γ - c ^ m - m * c ^ (m - 1) * (c - c) = curvePEnergy m γ - c ^ m; ring

/-! ### Section 2.1: Chord-length-energy inequalities and arc-length reparametrization -/

/-- Fundamental Theorem of Calculus on $[0, 1]$ for `curveVel`: for any $C^1$ curve
$\gamma \colon \mathbb{R} \to \mathbb{R}^3$ on $[0, 1]$,
$\int_0^1 \dot{\gamma}(t)\,dt = \gamma(1) - \gamma(0)$. -/
theorem integral_curveVel_eq_sub {γ : ℝ → ℝ³} (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, curveVel γ t = γ 1 - γ 0 := by
  simp_rw [curveVel_def]
  exact intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hγ zero_le_one

/-- Euclidean chord lower bound $\|p - q\| \le \int_0^1 \|\dot{\gamma}(t)\|\,dt$ for every
admissible path $\gamma \in \Gamma(p, q, \{\varphi = 0\})$. -/
theorem norm_sub_le_curveLength {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³}
    (hadm : γ ∈ admissiblePaths φ p q) : ‖p - q‖ ≤ curveLength γ := by
  obtain ⟨hC1, hp, hq, _⟩ := mem_admissiblePaths_iff.mp hadm
  rw [norm_sub_rev, ← hp, ← hq, ← integral_curveVel_eq_sub hC1, curveLength_def]
  exact intervalIntegral.norm_integral_le_integral_norm zero_le_one

/-- For any $C^1$ curve $\gamma$ on $[0, 1]$ and $m > 1$, Hölder/Jensen convexity gives
$(\int_0^1 \|\dot{\gamma}(t)\|\,dt)^m \le \int_0^1 \|\dot{\gamma}(t)\|^m\,dt$. -/
theorem rpow_curveLength_le_curvePEnergy {γ : ℝ → ℝ³} (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    {m : ℝ} (hm : 1 < m) : curveLength γ ^ m ≤ curvePEnergy m γ := by
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (‖curveVel γ t‖ ^ m - curveLength γ ^ m -
      m * curveLength γ ^ (m - 1) * (‖curveVel γ t‖ - curveLength γ)) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      (rpow_subgradient_nonneg_and_eq_zero_iff hm (curveLength_nonneg γ) (norm_nonneg _)).1
  linarith [integral_curveVel_rpow_subgradient hγ hm]

/-- For a $C^1$ curve $\gamma$ on $[0, 1]$ and $m > 1$, equality
$(\int_0^1 \|\dot{\gamma}(t)\|\,dt)^m = \int_0^1 \|\dot{\gamma}(t)\|^m\,dt$ holds if and only if
$\|\dot{\gamma}(t)\| = \mathrm{curveLength}\,\gamma$ for every $t \in [0, 1]$. -/
theorem rpow_curveLength_eq_curvePEnergy_iff {γ : ℝ → ℝ³} (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    {m : ℝ} (hm : 1 < m) :
    curveLength γ ^ m = curvePEnergy m γ ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖curveVel γ t‖ = curveLength γ := by
  set c := curveLength γ
  have hc : 0 ≤ c := curveLength_nonneg γ
  refine ⟨fun heq t ht ↦ ?_, fun hconst ↦ ?_⟩
  · have hf_cont : ContinuousOn (fun s ↦ ‖curveVel γ s‖) (Set.Icc 0 1) :=
      (continuousOn_curveVel hγ).norm
    let ψ : ℝ → ℝ := fun s ↦ ‖curveVel γ s‖ ^ m - c ^ m - m * c ^ (m - 1) * (‖curveVel γ s‖ - c)
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
      ((hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).sub continuousOn_const).sub
        (continuousOn_const.mul (hf_cont.sub continuousOn_const))
    have hint_ψ : ∫ s in (0 : ℝ)..1, ψ s = 0 := by
      have h := integral_curveVel_rpow_subgradient hγ hm; dsimp only [ψ]; linarith
    exact (rpow_subgradient_nonneg_and_eq_zero_iff hm hc (norm_nonneg _)).2.mp
      (eq_zero_of_continuousOn_nonneg_integral_eq_zero hψ_cont
        (fun _ _ ↦ (rpow_subgradient_nonneg_and_eq_zero_iff hm hc (norm_nonneg _)).1) hint_ψ t ht)
  · rw [curvePEnergy_def]
    have hcongr : ∫ t in (0 : ℝ)..1, ‖curveVel γ t‖ ^ m = ∫ _ in (0 : ℝ)..1, c ^ m := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le zero_le_one]; intro t ht; dsimp only; rw [hconst t ht]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Cauchy-Schwarz inequality $\int_0^1 \|\dot{\gamma}(t)\|\,dt \le
(\int_0^1 \|\dot{\gamma}(t)\|^2\,dt)^{1/2}$ for every admissible path
$\gamma \in \Gamma(p, q, \{\varphi = 0\})$. -/
theorem curveLength_le_sqrt_curvePEnergy_two {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³}
    (hadm : γ ∈ admissiblePaths φ p q) : curveLength γ ≤ Real.sqrt (curvePEnergy 2 γ) := by
  have hle := rpow_curveLength_le_curvePEnergy (mem_admissiblePaths_iff.mp hadm).1 one_lt_two
  rw [Real.rpow_two] at hle; exact Real.le_sqrt_of_sq_le hle

/-- If $\Gamma(p, q, \{\varphi = 0\})$ is nonempty, the Euclidean chord distance $\|p - q\|$ is a
lower bound for the infimal geodesic arc length `geodesicLength φ p q`. -/
theorem norm_sub_le_geodesicLength {φ : ℝ³ → ℝ} {p q : ℝ³}
    (hne : (admissiblePaths φ p q).Nonempty) : ‖p - q‖ ≤ geodesicLength φ p q := by
  rw [geodesicLength_def]
  exact le_csInf (hne.image _) fun _ ⟨γ, hγ, hγ_eq⟩ ↦ hγ_eq ▸ norm_sub_le_curveLength hγ

/-- If $\Gamma(p, q, \{\varphi = 0\})$ is nonempty, `geodesicLength φ p q` is bounded above by the
energy geodesic distance `geodesicEnergyDist φ p q`. -/
theorem geodesicLength_le_geodesicEnergyDist {φ : ℝ³ → ℝ} {p q : ℝ³}
    (hne : (admissiblePaths φ p q).Nonempty) :
    geodesicLength φ p q ≤ geodesicEnergyDist φ p q := by
  rw [geodesicEnergyDist_def, geodesicEnergyDistSq_def]
  refine Real.le_sqrt_of_sq_le (le_csInf (hne.image _) fun _ ⟨γ, hγ, hγ_eq⟩ ↦ ?_)
  rw [← hγ_eq]
  have hnn : 0 ≤ geodesicLength φ p q :=
    (norm_nonneg (p - q)).trans (norm_sub_le_geodesicLength hne)
  have h1 : geodesicLength φ p q ≤ curveLength γ := by
    rw [geodesicLength_def]; exact csInf_le (bddBelow_image_curveLength φ p q) ⟨γ, hγ, rfl⟩
  have h2 : curveLength γ ^ 2 ≤ curvePEnergy 2 γ := by
    simpa [Real.rpow_two] using
      rpow_curveLength_le_curvePEnergy (mem_admissiblePaths_iff.mp hγ).1 one_lt_two
  nlinarith

/-- Regularized arc-length reparametrization: for any admissible path
$\gamma \in \Gamma(p, q, \{\varphi = 0\})$ and any $\delta > 0$, there exists an admissible
reparametrization $\xi \in \Gamma(p, q, \{\varphi = 0\})$ satisfying
$\|\dot{\xi}(t)\| \le \mathrm{curveLength}\,\gamma + \delta$ for all $t \in [0, 1]$. -/
theorem exists_admissible_reparam_norm_curveVel_le {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³}
    (hadm : γ ∈ admissiblePaths φ p q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ξ ∈ admissiblePaths φ p q,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖curveVel ξ t‖ ≤ curveLength γ + δ := by
  obtain ⟨hC1, hp, hq, h0⟩ := mem_admissiblePaths_iff.mp hadm
  have hv_cont : Continuous (fun t ↦ ‖curveVel γ (unitClamp t)‖) :=
    continuous_norm.comp ((continuousOn_curveVel hC1).comp_continuous
      continuous_unitClamp unitClamp_mem_Icc)
  let w : ℝ → ℝ := fun t ↦ Real.sqrt (‖curveVel γ (unitClamp t)‖ ^ 2 + δ ^ 2)
  have hw_cont : Continuous w := (hv_cont.pow 2 |>.add continuous_const).sqrt
  have hw_ge : ∀ t : ℝ, δ ≤ w t := fun t ↦ by
    rw [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖curveVel γ (unitClamp t)‖])
  have hw_pos : ∀ t : ℝ, 0 < w t := fun t ↦ hδ.trans_le (hw_ge t)
  have hw_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ≤ ‖curveVel γ t‖ + δ := fun t ht ↦ by
    rw [← Real.sqrt_sq (add_nonneg (norm_nonneg _) hδ.le)]
    exact Real.sqrt_le_sqrt
      (by rw [unitClamp_eq_of_mem_Icc ht]; nlinarith [norm_nonneg (curveVel γ t), hδ.le])
  let s : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, w u
  have hs_deriv : ∀ t : ℝ, HasStrictDerivAt s (w t) t := hw_cont.integral_hasStrictDerivAt 0
  have hs_mono : StrictMono s := strictMono_of_deriv_pos fun t ↦ by
    rw [(hs_deriv t).hasDerivAt.deriv]; exact hw_pos t
  have hs_cont : Continuous s :=
    continuous_iff_continuousAt.mpr fun t ↦ (hs_deriv t).hasDerivAt.continuousAt
  have hs0 : s 0 = 0 := intervalIntegral.integral_same
  have hs_surj : Function.Surjective s := fun y ↦ by
    rcases le_or_gt 0 y with hy | hy
    · have hT : 0 ≤ y / δ := div_nonneg hy hδ.le
      have hc := intervalIntegral.integral_mono_on hT intervalIntegrable_const
        (hw_cont.intervalIntegrable (μ := volume) _ _) fun u _ ↦ hw_ge u
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_mul_cancel₀ y hδ.ne'] at hc
      obtain ⟨x, _, hxy⟩ := intermediate_value_Icc hT hs_cont.continuousOn ⟨hs0.le.trans hy, hc⟩
      exact ⟨x, hxy⟩
    · have hT : y / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy.le hδ.le
      have hc := intervalIntegral.integral_mono_on hT intervalIntegrable_const
        (hw_cont.intervalIntegrable (μ := volume) _ _) fun u _ ↦ hw_ge u
      rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul] at hc
      have hsymm : s (y / δ) = -∫ u in (y / δ)..(0 : ℝ), w u := intervalIntegral.integral_symm _ 0
      have hmul : -(y / δ) * δ = -y := by rw [neg_mul, div_mul_cancel₀ y hδ.ne']
      obtain ⟨x, _, hxy⟩ := intermediate_value_Icc hT hs_cont.continuousOn
        ⟨by linarith, hy.le.trans hs0.ge⟩
      exact ⟨x, hxy⟩
  let e : ℝ ≃o ℝ := hs_mono.orderIsoOfSurjective s hs_surj
  let τ : ℝ → ℝ := e.symm
  have hτ_cont : Continuous τ := e.toHomeomorph.symm.continuous
  have hτ_deriv : ∀ y : ℝ, HasDerivAt τ ((w (τ y))⁻¹) y := fun y ↦
    HasDerivAt.of_local_left_inverse hτ_cont.continuousAt (hs_deriv (τ y)).hasDerivAt
      (hw_pos (τ y)).ne' (Eventually.of_forall e.apply_symm_apply)
  have hτ_C1 : ContDiff ℝ 1 τ := contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hτ_deriv y).differentiableAt,
    by rw [show deriv τ = fun y ↦ (w (τ y))⁻¹ from funext fun y ↦ (hτ_deriv y).deriv]
       exact (hw_cont.comp hτ_cont).inv₀ fun y ↦ (hw_pos (τ y)).ne'⟩
  let L : ℝ := s 1
  have hL_pos : 0 < L := hs0 ▸ hs_mono zero_lt_one
  have hL_le : L ≤ curveLength γ + δ := by
    have hv_int := ((continuousOn_curveVel hC1).norm).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    have h1 := intervalIntegral.integral_mono_on zero_le_one (hw_cont.intervalIntegrable _ _)
      (hv_int.add intervalIntegrable_const) hw_le
    rwa [intervalIntegral.integral_add hv_int intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul, ← curveLength_def] at h1
  let ρ : ℝ → ℝ := fun u ↦ τ (u * L)
  have hρ_C1 : ContDiff ℝ 1 ρ := hτ_C1.comp (contDiff_id.mul contDiff_const)
  have hρ0 : ρ 0 = 0 := (by simp [ρ, hs0] : ρ 0 = τ (s 0)).trans (e.symm_apply_apply 0)
  have hρ1 : ρ 1 = 1 := (by simp [ρ, L] : ρ 1 = τ (s 1)).trans (e.symm_apply_apply 1)
  have hρ_maps : MapsTo ρ (Set.Icc 0 1) (Set.Icc 0 1) := fun u hu ↦
    ⟨hρ0 ▸ e.symm.monotone (by nlinarith [hu.1]), hρ1 ▸ e.symm.monotone (by nlinarith [hu.2])⟩
  refine ⟨γ ∘ ρ, mem_admissiblePaths_iff.mpr ⟨hC1.comp hρ_C1.contDiffOn hρ_maps,
    by simp [Function.comp, hρ0, hp], by simp [Function.comp, hρ1, hq],
    fun u hu ↦ h0 (ρ u) (hρ_maps hu)⟩, fun u hu ↦ ?_⟩
  have hρ_deriv : HasDerivWithinAt ρ (L * (w (ρ u))⁻¹) (Set.Icc 0 1) u := by
    have hmul : HasDerivAt (fun x : ℝ ↦ x * L) L u := by simpa using (hasDerivAt_id' u).mul_const L
    exact (((hτ_deriv (u * L)).comp u hmul).congr_deriv (mul_comm _ _)).hasDerivWithinAt
  have hγ_deriv : HasDerivWithinAt γ (curveVel γ (ρ u)) (Set.Icc 0 1) (ρ u) := by
    rw [curveVel_def]
    exact ((hC1 (ρ u) (hρ_maps hu)).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  have hvel_eq : curveVel (γ ∘ ρ) u = (L * (w (ρ u))⁻¹) • curveVel γ (ρ u) := by
    rw [curveVel_def]
    exact (hγ_deriv.scomp u hρ_deriv hρ_maps).derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
  rw [hvel_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg hL_pos.le (inv_nonneg.mpr
    (hw_pos (ρ u)).le))]
  have hv_le_w : ‖curveVel γ (ρ u)‖ ≤ w (ρ u) := by
    rw [← Real.sqrt_sq (norm_nonneg (curveVel γ (ρ u)))]
    exact Real.sqrt_le_sqrt
      (by rw [unitClamp_eq_of_mem_Icc (hρ_maps hu)]; linarith [sq_nonneg δ])
  have hprod_le : (w (ρ u))⁻¹ * ‖curveVel γ (ρ u)‖ ≤ 1 :=
    (inv_mul_le_iff₀ (hw_pos (ρ u))).mpr (by linarith)
  calc L * (w (ρ u))⁻¹ * ‖curveVel γ (ρ u)‖
      = L * ((w (ρ u))⁻¹ * ‖curveVel γ (ρ u)‖) := mul_assoc _ _ _
    _ ≤ L * 1 := mul_le_mul_of_nonneg_left hprod_le hL_pos.le
    _ ≤ curveLength γ + δ := by linarith

private lemma csInf_curvePEnergy_eq_rpow_geodesicLength {φ : ℝ³ → ℝ} {p q : ℝ³}
    (hne : (admissiblePaths φ p q).Nonempty) {m : ℝ} (hm : 1 < m) :
    sInf (curvePEnergy m '' admissiblePaths φ p q) = geodesicLength φ p q ^ m := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hlen_nn : 0 ≤ geodesicLength φ p q :=
    (norm_nonneg (p - q)).trans (norm_sub_le_geodesicLength hne)
  have hinf_nn : 0 ≤ sInf (curvePEnergy m '' admissiblePaths φ p q) :=
    le_csInf (hne.image _) fun _ ⟨η, _, hη⟩ ↦ hη ▸ curvePEnergy_nonneg m η
  refine le_antisymm ?_ ?_
  · have h_rpow_le : sInf (curvePEnergy m '' admissiblePaths φ p q) ^ (1 / m) ≤
        geodesicLength φ p q := by
      rw [geodesicLength_def]
      refine le_csInf (hne.image _) fun _ ⟨γ, hγ, hγ_eq⟩ ↦
        hγ_eq ▸ le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨ξ, hξ_adm, hξ_vel⟩ := exists_admissible_reparam_norm_curveVel_le hγ hδ
      have hcont : ContinuousOn (fun t ↦ ‖curveVel ξ t‖ ^ m) (Set.Icc 0 1) :=
        ((continuousOn_curveVel (mem_admissiblePaths_iff.mp hξ_adm).1).norm).rpow_const
          fun _ _ ↦ Or.inr hm0.le
      have hE_le : curvePEnergy m ξ ≤ (curveLength γ + δ) ^ m := by
        rw [curvePEnergy_def]
        simpa using intervalIntegral.integral_mono_on zero_le_one
          (hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
          (intervalIntegrable_const (c := (curveLength γ + δ) ^ m)) fun t ht ↦
            Real.rpow_le_rpow (norm_nonneg _) (hξ_vel t ht) hm0.le
      have hinf_le := (csInf_le (bddBelow_image_curvePEnergy m φ p q) ⟨ξ, hξ_adm, rfl⟩).trans hE_le
      exact (Real.rpow_le_rpow hinf_nn hinf_le (by positivity)).trans_eq <| by
        rw [← Real.rpow_mul (add_nonneg (curveLength_nonneg γ) hδ.le),
          mul_one_div_cancel hm0.ne', Real.rpow_one]
    exact (by rw [← Real.rpow_mul hinf_nn, one_div_mul_cancel hm0.ne', Real.rpow_one] :
      sInf (curvePEnergy m '' admissiblePaths φ p q) =
        (sInf (curvePEnergy m '' admissiblePaths φ p q) ^ (1 / m)) ^ m).trans_le
      (Real.rpow_le_rpow (Real.rpow_nonneg hinf_nn _) h_rpow_le hm0.le)
  · refine le_csInf (hne.image _) fun _ ⟨γ, hγ, hγ_eq⟩ ↦ hγ_eq ▸ ?_
    have h1 : geodesicLength φ p q ≤ curveLength γ := by
      rw [geodesicLength_def]; exact csInf_le (bddBelow_image_curveLength φ p q) ⟨γ, hγ, rfl⟩
    exact (Real.rpow_le_rpow hlen_nn h1 hm0.le).trans
      (rpow_curveLength_le_curvePEnergy (mem_admissiblePaths_iff.mp hγ).1 hm)

/-- Whenever $\Gamma(p, q, \{\varphi = 0\})$ is nonempty, the infimal geodesic arc length
`geodesicLength φ p q` equals the energy geodesic distance `geodesicEnergyDist φ p q`. -/
theorem geodesicLength_eq_geodesicEnergyDist {φ : ℝ³ → ℝ} {p q : ℝ³}
    (hne : (admissiblePaths φ p q).Nonempty) :
    geodesicLength φ p q = geodesicEnergyDist φ p q := by
  have hsq := csInf_curvePEnergy_eq_rpow_geodesicLength hne one_lt_two
  rw [Real.rpow_two, ← geodesicEnergyDistSq_def] at hsq
  rw [geodesicEnergyDist_def, hsq,
    Real.sqrt_sq ((norm_nonneg (p - q)).trans (norm_sub_le_geodesicLength hne))]

/-- If $\gamma$ is a level-set geodesic on $\{\varphi = 0\}$ from $p$ to $q$, then
`geodesicLength φ p q = geodesicEnergyDist φ p q`. -/
theorem geodesicLength_eq_geodesicEnergyDist_of_isLevelSetGeodesic {φ : ℝ³ → ℝ} {p q : ℝ³}
    {γ : ℝ → ℝ³} (hgeo : IsLevelSetGeodesic φ p q γ) :
    geodesicLength φ p q = geodesicEnergyDist φ p q :=
  geodesicLength_eq_geodesicEnergyDist ⟨γ, (isLevelSetGeodesic_iff.mp hgeo).1⟩

/-- For any $m > 1$ and nonempty $\Gamma(p, q, \{\varphi = 0\})$, the infimum of `curvePEnergy m`
over admissible paths equals `geodesicEnergyDist φ p q ^ m`. -/
theorem csInf_curvePEnergy_eq_rpow_geodesicEnergyDist {φ : ℝ³ → ℝ} {p q : ℝ³}
    (hne : (admissiblePaths φ p q).Nonempty) {m : ℝ} (hm : 1 < m) :
    sInf (curvePEnergy m '' admissiblePaths φ p q) = geodesicEnergyDist φ p q ^ m := by
  rw [← geodesicLength_eq_geodesicEnergyDist hne, csInf_curvePEnergy_eq_rpow_geodesicLength hne hm]

/-- Any minimal geodesic $\gamma$ from $p$ to $q$ on $\{\varphi = 0\}$ achieves
`curveLength γ = geodesicLength φ p q`. -/
theorem curveLength_eq_geodesicLength_of_isMinimalGeodesic {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³}
    (hmin : IsMinimalGeodesic φ p q γ) : curveLength γ = geodesicLength φ p q := by
  obtain ⟨hgeo, hle⟩ := isMinimalGeodesic_iff.mp hmin
  have hadm := (isLevelSetGeodesic_iff.mp hgeo).1
  rw [geodesicLength_def]
  exact le_antisymm
    (le_csInf (Set.Nonempty.image _ ⟨γ, hadm⟩) fun _ ⟨ξ, hξ, hξ_eq⟩ ↦ hξ_eq ▸ hle ξ hξ)
    (csInf_le (bddBelow_image_curveLength φ p q) ⟨γ, hadm, rfl⟩)

/-- Any minimal geodesic $\gamma$ from $p$ to $q$ on $\{\varphi = 0\}$ achieves
`curveLength γ = geodesicEnergyDist φ p q`. -/
theorem curveLength_eq_geodesicEnergyDist_of_isMinimalGeodesic {φ : ℝ³ → ℝ} {p q : ℝ³}
    {γ : ℝ → ℝ³} (hmin : IsMinimalGeodesic φ p q γ) : curveLength γ = geodesicEnergyDist φ p q :=
  (curveLength_eq_geodesicLength_of_isMinimalGeodesic hmin).trans
    (geodesicLength_eq_geodesicEnergyDist_of_isLevelSetGeodesic (isMinimalGeodesic_iff.mp hmin).1)

/-! ### Section 2.1, Lemma 1: Constant-speed geodesics, variational equivalence, and $S^2$ model -/

/-- Every level-set geodesic $\gamma$ along which $\varphi$ is differentiable has constant speed on
$[0, 1]$. -/
theorem isConstantSpeedCurve_of_isLevelSetGeodesic {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³}
    (hgeo : IsLevelSetGeodesic φ p q γ)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ (γ t)) : IsConstantSpeedCurve γ := by
  have hvel_C1 : ContDiffOn ℝ 1 (curveVel γ) (Set.Icc 0 1) :=
    contDiffOn_curveVel (isLevelSetGeodesic_iff.mp hgeo).2.1
  have horth := inner_curveAccel_curveVel_eq_zero_of_isLevelSetGeodesic hgeo hφ
  let f : ℝ → ℝ := fun t ↦ ‖curveVel γ t‖ ^ 2
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := hvel_C1.continuousOn.norm.pow 2
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f 0 t := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hd : HasDerivAt (curveVel γ) (curveAccel γ t) t := by
      rw [curveAccel_def]
      exact (((hvel_C1 t ht_Icc).differentiableWithinAt one_ne_zero).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have hinner := hd.inner ℝ hd
    have h0' : ⟪curveVel γ t, curveAccel γ t⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact horth t ht_Icc
    rw [horth t ht_Icc, h0', add_zero] at hinner
    simpa only [f, real_inner_self_eq_norm_sq] using hinner
  have hf_int_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 1)) := fun t ht ↦
    (hf_deriv t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt
  have hf_mono : MonotoneOn f (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_cont hf_int_diff fun t ht ↦ by
      rw [(hf_deriv t (by rwa [interior_Icc] at ht)).deriv]
  have hf_anti : AntitoneOn f (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hf_cont hf_int_diff fun t ht ↦ by
      rw [(hf_deriv t (by rwa [interior_Icc] at ht)).deriv]
  refine isConstantSpeedCurve_iff.mpr ⟨‖curveVel γ 0‖, fun t ht ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have heq_sq : f t = f 0 := le_antisymm (hf_anti h0_mem ht ht.1) (hf_mono h0_mem ht ht.1)
  simpa only [f, Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt heq_sq

/-- Repaired three-way $C^1$ variational equivalence for an admissible path
$\gamma \in \Gamma(p, q, \{\varphi = 0\})$ and exponent $m > 1$:
`(i')` $\gamma$ has constant speed and minimizes `curveLength` over `admissiblePaths φ p q`;
`(ii)` $\|\dot{\gamma}(t)\| = \mathrm{geodesicEnergyDist}\,\varphi\,p\,q$ for all $t \in [0, 1]$;
`(iii)` $\gamma$ minimizes `curvePEnergy m` over `admissiblePaths φ p q`. -/
theorem lemma1_c1_equiv {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³}
    (hadm : γ ∈ admissiblePaths φ p q) {m : ℝ} (hm : 1 < m) :
    ((IsConstantSpeedCurve γ ∧ ∀ ξ ∈ admissiblePaths φ p q, curveLength γ ≤ curveLength ξ) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖curveVel γ t‖ = geodesicEnergyDist φ p q) ∧
    ((∀ t ∈ Set.Icc (0 : ℝ) 1, ‖curveVel γ t‖ = geodesicEnergyDist φ p q) ↔
      ∀ ξ ∈ admissiblePaths φ p q, curvePEnergy m γ ≤ curvePEnergy m ξ) := by
  have hne : (admissiblePaths φ p q).Nonempty := ⟨γ, hadm⟩
  have hC1 : ContDiffOn ℝ 1 γ (Set.Icc 0 1) := (mem_admissiblePaths_iff.mp hadm).1
  have hm0 : (0 : ℝ) < m := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨hconst, hmin⟩
    obtain ⟨c, hc⟩ := isConstantSpeedCurve_iff.mp hconst
    have hlen_c : curveLength γ = c := by
      rw [curveLength_def, intervalIntegral.integral_congr
        (by rw [uIcc_of_le zero_le_one]; exact fun t ht ↦ hc t ht),
        intervalIntegral.integral_const, sub_zero, one_smul]
    have hlen_eq : curveLength γ = geodesicLength φ p q := by
      rw [geodesicLength_def]
      exact le_antisymm (le_csInf (hne.image _) fun _ ⟨ξ, hξ, hξ_eq⟩ ↦ hξ_eq ▸ hmin ξ hξ)
        (csInf_le (bddBelow_image_curveLength φ p q) ⟨γ, hadm, rfl⟩)
    exact fun t ht ↦ by rw [hc t ht, ← hlen_c, hlen_eq, geodesicLength_eq_geodesicEnergyDist hne]
  · intro hd
    have hlen_d : curveLength γ = geodesicEnergyDist φ p q := by
      rw [curveLength_def, intervalIntegral.integral_congr
        (by rw [uIcc_of_le zero_le_one]; exact fun t ht ↦ hd t ht),
        intervalIntegral.integral_const, sub_zero, one_smul]
    refine ⟨isConstantSpeedCurve_iff.mpr ⟨geodesicEnergyDist φ p q, hd⟩, fun ξ hξ ↦ ?_⟩
    rw [hlen_d, ← geodesicLength_eq_geodesicEnergyDist hne, geodesicLength_def]
    exact csInf_le (bddBelow_image_curveLength φ p q) ⟨ξ, hξ, rfl⟩
  · intro hd ξ hξ
    have hE_eq : curvePEnergy m γ = geodesicEnergyDist φ p q ^ m := by
      rw [curvePEnergy_def]
      have hcongr : ∫ t in (0 : ℝ)..1, ‖curveVel γ t‖ ^ m =
          ∫ _ in (0 : ℝ)..1, geodesicEnergyDist φ p q ^ m := by
        refine intervalIntegral.integral_congr ?_
        rw [uIcc_of_le zero_le_one]; intro t ht; dsimp only; rw [hd t ht]
      rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hE_eq, ← csInf_curvePEnergy_eq_rpow_geodesicEnergyDist hne hm]
    exact csInf_le (bddBelow_image_curvePEnergy m φ p q) ⟨ξ, hξ, rfl⟩
  · intro hmin
    have hE_eq : curvePEnergy m γ = geodesicEnergyDist φ p q ^ m := by
      rw [← csInf_curvePEnergy_eq_rpow_geodesicEnergyDist hne hm]
      exact le_antisymm (le_csInf (hne.image _) fun _ ⟨ξ, hξ, hξ_eq⟩ ↦ hξ_eq ▸ hmin ξ hξ)
        (csInf_le (bddBelow_image_curvePEnergy m φ p q) ⟨γ, hadm, rfl⟩)
    have hlen_ge : geodesicEnergyDist φ p q ≤ curveLength γ := by
      rw [← geodesicLength_eq_geodesicEnergyDist hne, geodesicLength_def]
      exact csInf_le (bddBelow_image_curveLength φ p q) ⟨γ, hadm, rfl⟩
    have hpow_ge := Real.rpow_le_rpow (geodesicEnergyDist_nonneg φ p q) hlen_ge hm0.le
    have hpow_le := rpow_curveLength_le_curvePEnergy hC1 hm
    have hpow_eq : curveLength γ ^ m = curvePEnergy m γ := by linarith
    have hr : curveLength γ ^ m = geodesicEnergyDist φ p q ^ m := hpow_eq.trans hE_eq
    have hlen_eq : curveLength γ = geodesicEnergyDist φ p q := le_antisymm
      ((Real.rpow_le_rpow_iff (curveLength_nonneg γ) (geodesicEnergyDist_nonneg φ p q) hm0).mp
        hr.le) hlen_ge
    exact fun t ht ↦ hlen_eq ▸ (rpow_curveLength_eq_curvePEnergy_iff hC1 hm).mp hpow_eq t ht

/-- Along any level-set geodesic $\gamma$ where $\varphi$ is differentiable and for any $m > 1$,
`IsMinimalGeodesic φ p q γ` is equivalent both to
$\|\dot{\gamma}(t)\| = \mathrm{geodesicEnergyDist}\,\varphi\,p\,q$ on $[0, 1]$ and to minimizing
`curvePEnergy m` over `admissiblePaths φ p q`. -/
theorem lemma1_equiv_of_isLevelSetGeodesic {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³}
    (hgeo : IsLevelSetGeodesic φ p q γ)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ (γ t)) {m : ℝ} (hm : 1 < m) :
    (IsMinimalGeodesic φ p q γ ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖curveVel γ t‖ = geodesicEnergyDist φ p q) ∧
    ((∀ t ∈ Set.Icc (0 : ℝ) 1, ‖curveVel γ t‖ = geodesicEnergyDist φ p q) ↔
      ∀ ξ ∈ admissiblePaths φ p q, curvePEnergy m γ ≤ curvePEnergy m ξ) := by
  have heq := lemma1_c1_equiv (isLevelSetGeodesic_iff.mp hgeo).1 hm
  have hconst := isConstantSpeedCurve_of_isLevelSetGeodesic hgeo hφ
  refine ⟨?_, heq.2⟩
  rw [isMinimalGeodesic_iff, ← heq.1]
  exact ⟨fun ⟨_, hmin⟩ ↦ ⟨hconst, hmin⟩, fun ⟨_, hmin⟩ ↦ ⟨hgeo, hmin⟩⟩

/-- Constant-speed equatorial great-circle parameterization
$\gamma_\theta(t) = \cos(\theta t) e_0 + \sin(\theta t) e_1$ in $\mathbb{R}^3$. -/
noncomputable def planarGreatCircle (θ : ℝ) (t : ℝ) : ℝ³ :=
  Real.cos (θ * t) • stdBasisVec 0 + Real.sin (θ * t) • stdBasisVec 1
lemma planarGreatCircle_def (θ : ℝ) :
    planarGreatCircle θ =
      fun t ↦ Real.cos (θ * t) • stdBasisVec 0 + Real.sin (θ * t) • stdBasisVec 1 := rfl
@[simp, grind =]
lemma planarGreatCircle_apply (θ t : ℝ) :
    planarGreatCircle θ t =
      Real.cos (θ * t) • stdBasisVec 0 + Real.sin (θ * t) • stdBasisVec 1 := rfl

private lemma norm_sq_smul_e0_add_smul_e1 (a b : ℝ) :
    ‖a • (stdBasisVec 0 : ℝ³) + b • stdBasisVec 1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_stdBasisVec, norm_stdBasisVec,
    real_inner_smul_left, real_inner_smul_right, inner_stdBasisVec]; norm_num

private lemma norm_planarGreatCircle (θ t : ℝ) : ‖planarGreatCircle θ t‖ = 1 := by
  have hsq : ‖planarGreatCircle θ t‖ ^ 2 = 1 := by
    rw [planarGreatCircle_apply, norm_sq_smul_e0_add_smul_e1, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (planarGreatCircle θ t)]

private lemma contDiff_planarGreatCircle (θ : ℝ) : ContDiff ℝ ⊤ (planarGreatCircle θ) := by
  rw [planarGreatCircle_def]
  exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)

private lemma hasDerivAt_planarGreatCircle (θ t : ℝ) :
    HasDerivAt (planarGreatCircle θ)
      ((-θ * Real.sin (θ * t)) • stdBasisVec 0 + (θ * Real.cos (θ * t)) • stdBasisVec 1) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ θ * s) θ t := by simpa using (hasDerivAt_id' t).const_mul θ
  have hcos := ((Real.hasDerivAt_cos (θ * t)).comp t hmul).congr_deriv
    (show -Real.sin (θ * t) * θ = -θ * Real.sin (θ * t) by ring)
  have hsin := ((Real.hasDerivAt_sin (θ * t)).comp t hmul).congr_deriv
    (show Real.cos (θ * t) * θ = θ * Real.cos (θ * t) by ring)
  exact (hcos.smul_const (stdBasisVec 0)).add (hsin.smul_const (stdBasisVec 1))

private lemma norm_curveVel_planarGreatCircle {θ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖curveVel (planarGreatCircle θ) t‖ = |θ| := by
  have hvel : curveVel (planarGreatCircle θ) t =
      (-θ * Real.sin (θ * t)) • stdBasisVec 0 + (θ * Real.cos (θ * t)) • stdBasisVec 1 := by
    rw [curveVel_eq_deriv_of_differentiableAt ht
      (hasDerivAt_planarGreatCircle θ t).differentiableAt, (hasDerivAt_planarGreatCircle θ t).deriv]
  have hsq : ‖curveVel (planarGreatCircle θ) t‖ ^ 2 = θ ^ 2 := by
    rw [hvel, norm_sq_smul_e0_add_smul_e1]
    linear_combination θ ^ 2 * Real.sin_sq_add_cos_sq (θ * t)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hsq

private lemma curveAccel_planarGreatCircle {θ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveAccel (planarGreatCircle θ) t = -(θ ^ 2) • planarGreatCircle θ t := by
  rw [curveAccel_eq_deriv_deriv_of_contDiff ht ((contDiff_planarGreatCircle θ).of_le le_top),
    show deriv (planarGreatCircle θ) = fun s ↦
      (-θ * Real.sin (θ * s)) • (stdBasisVec 0 : ℝ³) +
        (θ * Real.cos (θ * s)) • stdBasisVec 1 from
      funext fun s ↦ (hasDerivAt_planarGreatCircle θ s).deriv]
  have hmul : HasDerivAt (fun s : ℝ ↦ θ * s) θ t := by simpa using (hasDerivAt_id' t).const_mul θ
  have h1 := (((Real.hasDerivAt_sin (θ * t)).comp t hmul).const_mul (-θ)).congr_deriv
    (show -θ * (Real.cos (θ * t) * θ) = -(θ ^ 2) * Real.cos (θ * t) by ring)
  have h2 := (((Real.hasDerivAt_cos (θ * t)).comp t hmul).const_mul θ).congr_deriv
    (show θ * (-Real.sin (θ * t) * θ) = -(θ ^ 2) * Real.sin (θ * t) by ring)
  have hd : HasDerivAt (fun s ↦ (-θ * Real.sin (θ * s)) • (stdBasisVec 0 : ℝ³) +
      (θ * Real.cos (θ * s)) • stdBasisVec 1)
      ((-(θ ^ 2) * Real.cos (θ * t)) • stdBasisVec 0 +
        (-(θ ^ 2) * Real.sin (θ * t)) • stdBasisVec 1) t :=
    (h1.smul_const (stdBasisVec 0)).add (h2.smul_const (stdBasisVec 1))
  rw [hd.deriv, planarGreatCircle_apply, smul_add, smul_smul, smul_smul]

private lemma isLevelSetGeodesic_planarGreatCircle {θ : ℝ}
    (h1 : planarGreatCircle θ 1 = stdBasisVec 1) :
    IsLevelSetGeodesic (sphereSignedDist 1) (stdBasisVec 0) (stdBasisVec 1)
      (planarGreatCircle θ) := by
  have hadm : planarGreatCircle θ ∈
      admissiblePaths (sphereSignedDist 1) (stdBasisVec 0) (stdBasisVec 1) :=
    mem_admissiblePaths_iff.mpr ⟨((contDiff_planarGreatCircle θ).of_le le_top).contDiffOn,
      by simp [planarGreatCircle_apply], h1,
      fun t _ ↦ by rw [sphereSignedDist_apply, norm_planarGreatCircle, sub_self]⟩
  refine isLevelSetGeodesic_iff.mpr
    ⟨hadm, ((contDiff_planarGreatCircle θ).of_le le_top).contDiffOn, fun t ht v hv ↦ ?_⟩
  have hne : planarGreatCircle θ t ≠ 0 := fun h0 ↦ by
    have hn := norm_planarGreatCircle θ t; rw [h0, norm_zero] at hn; norm_num at hn
  rw [gradient_sphereSignedDist 1 hne, norm_planarGreatCircle, inv_one, one_smul] at hv
  rw [curveAccel_planarGreatCircle ht, real_inner_smul_left, hv, mul_zero]

private lemma pi_div_two_le_curveLength_sphereSignedDist {η : ℝ → ℝ³}
    (hadm : η ∈ admissiblePaths (sphereSignedDist 1) (stdBasisVec 0) (stdBasisVec 1)) :
    Real.pi / 2 ≤ curveLength η := by
  obtain ⟨hC1, hη0, hη1, h0⟩ := mem_admissiblePaths_iff.mp hadm
  have hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖η t‖ = 1 := fun t ht ↦
    sub_eq_zero.mp (by simpa [sphereSignedDist_apply] using h0 t ht)
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t ≠ 0 := fun t ht hzero ↦ by
    have hn := hnorm t ht; rw [hzero, norm_zero] at hn; norm_num at hn
  have horth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪η t, curveVel η t⟫_ℝ = 0 := fun t ht ↦ by
    have hg := inner_gradient_deriv_eq_zero_of_mapsTo_levelSet ht
      (hasGradientAt_sphereSignedDist 1 (hne t ht)).differentiableAt
      ((hC1 t ht).differentiableWithinAt one_ne_zero) h0
    rwa [gradient_sphereSignedDist 1 (hne t ht), hnorm t ht, inv_one, one_smul, ← curveVel_def]
      at hg
  have hdelta_le : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      Real.pi / 2 - Real.arccos (1 - δ) ≤ curveLength η := fun δ hδ ↦ by
    let u : ℝ → ℝ := fun t ↦ (1 - δ) * ⟪η t, stdBasisVec 0⟫_ℝ
    have hu_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, |u t| < 1 := fun t ht ↦ by
      have hcs : |⟪η t, (stdBasisVec 0 : ℝ³)⟫_ℝ| ≤ 1 :=
        (abs_real_inner_le_norm _ _).trans_eq (by rw [hnorm t ht, norm_stdBasisVec, mul_one])
      dsimp only [u]; rw [abs_mul, abs_of_pos (by linarith [hδ.2])]; nlinarith [hδ.1, hδ.2]
    have h1_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - u t ^ 2 := fun t ht ↦ by
      have hsq : u t ^ 2 < 1 := by rw [← sq_abs]; nlinarith [hu_lt t ht, abs_nonneg (u t)]
      linarith
    let g : ℝ → ℝ := fun t ↦ Real.arccos (u t)
    let g' : ℝ → ℝ := fun t ↦
      -(1 / Real.sqrt (1 - u t ^ 2)) * ((1 - δ) * ⟪curveVel η t, stdBasisVec 0⟫_ℝ)
    have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
      continuousOn_const.mul (hC1.continuousOn.inner (𝕜 := ℝ) continuousOn_const)
    have hg'_cont : ContinuousOn g' (Set.Icc 0 1) :=
      ((continuousOn_const.div ((continuousOn_const.sub (hu_cont.pow 2)).sqrt) fun t ht ↦
        (Real.sqrt_pos.mpr (h1_pos t ht)).ne').neg).mul
        (continuousOn_const.mul ((continuousOn_curveVel hC1).inner (𝕜 := ℝ) continuousOn_const))
    have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hη_d : HasDerivAt η (curveVel η t) t := by
        rw [curveVel_def]
        exact (((hC1 t ht_Icc).differentiableWithinAt one_ne_zero).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)
      have h_in : HasDerivAt (fun s ↦ ⟪η s, stdBasisVec 0⟫_ℝ)
          ⟪curveVel η t, stdBasisVec 0⟫_ℝ t := by
        simpa only [inner_zero_right, zero_add] using
          hη_d.inner ℝ (hasDerivAt_const t (stdBasisVec 0 : ℝ³))
      have hne1 : u t ≠ -1 := fun h ↦ by have := hu_lt t ht_Icc; rw [h] at this; norm_num at this
      have hne2 : u t ≠ 1 := fun h ↦ by have := hu_lt t ht_Icc; rw [h] at this; norm_num at this
      exact (Real.hasDerivAt_arccos hne1 hne2).comp t (h_in.const_mul (1 - δ))
    have hg'_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, g' t ≤ ‖curveVel η t‖ := fun t ht ↦ by
      set c : ℝ := ⟪η t, stdBasisVec 0⟫_ℝ
      let w : ℝ³ := stdBasisVec 0 - c • η t
      have hc_comm : ⟪stdBasisVec 0, η t⟫_ℝ = c := real_inner_comm _ _
      have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
        rw [norm_sub_sq_real, norm_stdBasisVec, norm_smul, Real.norm_eq_abs, hnorm t ht, mul_one,
          sq_abs, real_inner_smul_right, hc_comm]; ring
      have hvw : ⟪curveVel η t, w⟫_ℝ = ⟪curveVel η t, stdBasisVec 0⟫_ℝ := by
        have h0' : ⟪curveVel η t, η t⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth t ht
        rw [inner_sub_right, real_inner_smul_right, h0', mul_zero, sub_zero]
      have hcs : |⟪curveVel η t, stdBasisVec 0⟫_ℝ| ≤ ‖curveVel η t‖ * Real.sqrt (1 - c ^ 2) :=
        hvw ▸ (abs_real_inner_le_norm _ _).trans_eq (by rw [← Real.sqrt_sq (norm_nonneg w), hw_sq])
      have hsqrt_le : Real.sqrt (1 - c ^ 2) ≤ Real.sqrt (1 - u t ^ 2) := Real.sqrt_le_sqrt <| by
        have h1d : (1 - δ) ^ 2 ≤ 1 := by nlinarith [hδ.1, hδ.2]
        have hu_sq : u t ^ 2 = (1 - δ) ^ 2 * c ^ 2 := by dsimp only [u]; ring
        nlinarith [sq_nonneg c]
      have hden_pos : 0 < Real.sqrt (1 - u t ^ 2) := Real.sqrt_pos.mpr (h1_pos t ht)
      refine (le_abs_self _).trans ?_
      simp only [g', abs_mul, abs_neg, abs_one_div, abs_of_pos hden_pos, one_div_mul_eq_div]
      refine (div_le_iff₀ hden_pos).mpr ?_
      rw [abs_of_pos (by linarith [hδ.2])]
      exact (mul_le_mul (by linarith [hδ.1]) hcs (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_left hsqrt_le (norm_nonneg _))
    have hftc : ∫ y in (0 : ℝ)..1, g' y = g 1 - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (Real.continuous_arccos.comp_continuousOn hu_cont) hg_deriv
        (hg'_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    have hg1 : g 1 = Real.pi / 2 := by simp [g, u, hη1, Real.arccos_zero]
    have hg0 : g 0 = Real.arccos (1 - δ) := by simp [g, u, hη0]
    have hint_le : ∫ t in (0 : ℝ)..1, g' t ≤ curveLength η := by
      rw [curveLength_def]
      exact intervalIntegral.integral_mono_on zero_le_one
        (hg'_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (((continuousOn_curveVel hC1).norm).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        hg'_le
    linarith
  have hc : Continuous (fun δ : ℝ ↦ Real.pi / 2 - Real.arccos (1 - δ)) :=
    continuous_const.sub (Real.continuous_arccos.comp (continuous_const.sub continuous_id))
  have hlim := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [sub_zero, Real.arccos_one, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ using hdelta_le δ hδ)

/-- On the unit sphere $\{\|x\| - 1 = 0\} \subseteq \mathbb{R}^3$, the quarter great-circle arc
`planarGreatCircle (Real.pi / 2)` is a minimal geodesic from $e_0$ to $e_1$. -/
theorem isMinimalGeodesic_planarGreatCircle_pi_div_two :
    IsMinimalGeodesic (sphereSignedDist 1) (stdBasisVec 0) (stdBasisVec 1)
      (planarGreatCircle (Real.pi / 2)) := by
  refine isMinimalGeodesic_iff.mpr
    ⟨isLevelSetGeodesic_planarGreatCircle (by simp [planarGreatCircle_apply]), fun ξ hξ ↦ ?_⟩
  rw [curveLength_def, intervalIntegral.integral_congr
    (by rw [uIcc_of_le zero_le_one]; exact fun t ht ↦ norm_curveVel_planarGreatCircle ht),
    intervalIntegral.integral_const, sub_zero, one_smul,
    abs_of_pos (div_pos Real.pi_pos zero_lt_two)]
  exact pi_div_two_le_curveLength_sphereSignedDist hξ

/-- The exact geodesic arc length between $e_0$ and $e_1$ on the unit sphere
$\{\|x\| - 1 = 0\} \subseteq \mathbb{R}^3$ is $\pi / 2$. -/
theorem geodesicLength_sphereSignedDist_stdBasisVec :
    geodesicLength (sphereSignedDist 1) (stdBasisVec 0) (stdBasisVec 1) = Real.pi / 2 := by
  rw [← curveLength_eq_geodesicLength_of_isMinimalGeodesic
    isMinimalGeodesic_planarGreatCircle_pi_div_two, curveLength_def,
    intervalIntegral.integral_congr
      (by rw [uIcc_of_le zero_le_one]; exact fun t ht ↦ norm_curveVel_planarGreatCircle ht),
    intervalIntegral.integral_const, sub_zero, one_smul,
    abs_of_pos (div_pos Real.pi_pos zero_lt_two)]

/-- The exact energy geodesic distance between $e_0$ and $e_1$ on the unit sphere
$\{\|x\| - 1 = 0\} \subseteq \mathbb{R}^3$ is $\pi / 2$. -/
theorem geodesicEnergyDist_sphereSignedDist_stdBasisVec :
    geodesicEnergyDist (sphereSignedDist 1) (stdBasisVec 0) (stdBasisVec 1) = Real.pi / 2 := by
  rw [← geodesicLength_eq_geodesicEnergyDist_of_isLevelSetGeodesic
    (isMinimalGeodesic_iff.mp isMinimalGeodesic_planarGreatCircle_pi_div_two).1,
    geodesicLength_sphereSignedDist_stdBasisVec]

/-- Counterexample on the unit sphere $\{\|x\| - 1 = 0\} \subseteq \mathbb{R}^3$: the long
three-quarter great-circle arc $\gamma = \mathrm{planarGreatCircle}\,(-3\pi / 2)$ from $e_0$ to
$e_1$ is a constant-speed level-set geodesic (`IsLevelSetGeodesic` and `IsConstantSpeedCurve`), yet
its speed $3\pi / 2$ strictly exceeds `geodesicEnergyDist (sphereSignedDist 1) e₀ e₁ = π / 2` and
it fails to minimize `curvePEnergy m` over admissible paths for every $m > 1$. -/
theorem lemma1_nonminimal_counterexample :
    let γ := planarGreatCircle (-(3 * Real.pi / 2))
    IsLevelSetGeodesic (sphereSignedDist 1) (stdBasisVec 0) (stdBasisVec 1) γ ∧
      IsConstantSpeedCurve γ ∧
      ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖curveVel γ t‖ =
          geodesicEnergyDist (sphereSignedDist 1) (stdBasisVec 0) (stdBasisVec 1)) ∧
      ∀ m : ℝ, 1 < m →
        ¬ (∀ ξ ∈ admissiblePaths (sphereSignedDist 1) (stdBasisVec 0) (stdBasisVec 1),
          curvePEnergy m γ ≤ curvePEnergy m ξ) := by
  intro γ
  have h1 : γ 1 = stdBasisVec 1 := by
    dsimp only [γ]
    rw [planarGreatCircle_apply, show -(3 * Real.pi / 2) * 1 = Real.pi / 2 - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_smul, one_smul, zero_add]
  have hgeo := isLevelSetGeodesic_planarGreatCircle h1
  have hconst : IsConstantSpeedCurve γ := isConstantSpeedCurve_iff.mpr
    ⟨|-(3 * Real.pi / 2)|, fun _ ht ↦ norm_curveVel_planarGreatCircle ht⟩
  have hnot_ii : ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖curveVel γ t‖ =
        geodesicEnergyDist (sphereSignedDist 1) (stdBasisVec 0) (stdBasisVec 1)) := fun hii ↦ by
    have h0 := hii 0 ⟨le_rfl, zero_le_one⟩
    dsimp only [γ] at h0
    rw [norm_curveVel_planarGreatCircle ⟨le_rfl, zero_le_one⟩, abs_neg,
      abs_of_pos (by positivity : 0 < 3 * Real.pi / 2),
      geodesicEnergyDist_sphereSignedDist_stdBasisVec] at h0
    linarith [Real.pi_pos]
  exact ⟨hgeo, hconst, hnot_ii, fun m hm hiii ↦
    hnot_ii ((lemma1_c1_equiv (isLevelSetGeodesic_iff.mp hgeo).1 hm).2.mpr hiii)⟩

/-! ### Section 2.2: Integration by parts, first variation of $\mathcal{L}$, and Lemma 2 -/

/-- Integration by parts on $[0, 1]$ for curves in $\mathbb{R}^3$: if $\gamma$ is $C^2$ and
$\delta\gamma$ is $C^1$ on $[0, 1]$, then
$\int_0^1 \langle \dot{\gamma}(t), \delta\dot{\gamma}(t)\rangle\,dt
= \langle \dot{\gamma}(1), \delta\gamma(1)\rangle - \langle \dot{\gamma}(0), \delta\gamma(0)\rangle
- \int_0^1 \langle \ddot{\gamma}(t), \delta\gamma(t)\rangle\,dt$. -/
theorem integral_inner_curveVel_eq_sub {γ δγ : ℝ → ℝ³}
    (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 1)) (hδγ : ContDiffOn ℝ 1 δγ (Set.Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, ⟪curveVel γ t, curveVel δγ t⟫_ℝ =
      ⟪curveVel γ 1, δγ 1⟫_ℝ - ⟪curveVel γ 0, δγ 0⟫_ℝ -
        ∫ t in (0 : ℝ)..1, ⟪curveAccel γ t, δγ t⟫_ℝ := by
  have hvel_C1 : ContDiffOn ℝ 1 (curveVel γ) (Set.Icc 0 1) := contDiffOn_curveVel hγ
  let u : ℝ → ℝ := fun t ↦ ⟪curveVel γ t, δγ t⟫_ℝ
  have h1_int : IntervalIntegrable (fun t ↦ ⟪curveAccel γ t, δγ t⟫_ℝ) volume 0 1 :=
    ((continuousOn_curveAccel hγ).inner (𝕜 := ℝ) hδγ.continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  have h2_int : IntervalIntegrable (fun t ↦ ⟪curveVel γ t, curveVel δγ t⟫_ℝ) volume 0 1 :=
    (hvel_C1.continuousOn.inner (𝕜 := ℝ) (continuousOn_curveVel hδγ)).intervalIntegrable_of_Icc
      zero_le_one
  have hu_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt u (⟪curveVel γ t, curveVel δγ t⟫_ℝ + ⟪curveAccel γ t, δγ t⟫_ℝ) t := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hd1 : HasDerivAt (curveVel γ) (curveAccel γ t) t := by
      rw [curveAccel_def]
      exact (((hvel_C1 t ht_Icc).differentiableWithinAt one_ne_zero).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have hd2 : HasDerivAt δγ (curveVel δγ t) t := by
      rw [curveVel_def]
      exact (((hδγ t ht_Icc).differentiableWithinAt one_ne_zero).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    exact hd1.inner ℝ hd2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hvel_C1.continuousOn.inner (𝕜 := ℝ) hδγ.continuousOn) hu_deriv (h2_int.add h1_int)
  rw [intervalIntegral.integral_add h2_int h1_int] at hftc; linarith

/-- First variation of `geodesicLagrangian` including boundary terms: for $\gamma \in C^2([0, 1])$,
$\lambda \in C^0([0, 1])$, $\delta\gamma \in C^1([0, 1])$, $\delta\lambda \in C^0([0, 1])$, and
$\varphi \in C^1(\mathbb{R}^3)$, the directional derivative of
$\varepsilon \mapsto \mathcal{L}[\gamma + \varepsilon\delta\gamma,
\lambda + \varepsilon\delta\lambda]$ at $\varepsilon = 0$ equals
$(\langle \dot{\gamma}(1), \delta\gamma(1)\rangle - \langle \dot{\gamma}(0), \delta\gamma(0)\rangle)
+ \int_0^1 \langle -\ddot{\gamma}(t) + \lambda(t)\nabla\varphi(\gamma(t)),
\delta\gamma(t)\rangle\,dt + \int_0^1 \varphi(\gamma(t))\delta\lambda(t)\,dt$. -/
theorem first_variation_geodesicLagrangian_with_boundary {φ : ℝ³ → ℝ} {γ δγ : ℝ → ℝ³}
    {lam δlam : ℝ → ℝ} (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 1))
    (hlam : ContinuousOn lam (Set.Icc 0 1)) (hδγ : ContDiffOn ℝ 1 δγ (Set.Icc 0 1))
    (hδlam : ContinuousOn δlam (Set.Icc 0 1)) (hφ : ContDiff ℝ 1 φ) :
    HasDerivAt
      (fun ε : ℝ ↦ geodesicLagrangian φ (fun t ↦ γ t + ε • δγ t) (fun t ↦ lam t + ε • δlam t))
      ((⟪curveVel γ 1, δγ 1⟫_ℝ - ⟪curveVel γ 0, δγ 0⟫_ℝ) +
        (∫ t in (0 : ℝ)..1, ⟪-curveAccel γ t + lam t • gradient φ (γ t), δγ t⟫_ℝ) +
        ∫ t in (0 : ℝ)..1, φ (γ t) * δlam t) 0 := by
  have hγ_C1 : ContDiffOn ℝ 1 γ (Set.Icc 0 1) := hγ.of_le one_le_two
  have hkin_poly : ∀ ε : ℝ, curveKineticEnergy (fun t ↦ γ t + ε • δγ t) =
      curveKineticEnergy γ + ε * (∫ t in (0 : ℝ)..1, ⟪curveVel γ t, curveVel δγ t⟫_ℝ) +
        (ε * ε) * curveKineticEnergy δγ := fun ε ↦ by
    have hv_int : IntervalIntegrable (fun t ↦ ‖curveVel γ t‖ ^ 2) volume 0 1 :=
      (((continuousOn_curveVel hγ_C1).norm).pow 2).intervalIntegrable_of_Icc zero_le_one
    have hvw_int : IntervalIntegrable (fun t ↦ ⟪curveVel γ t, curveVel δγ t⟫_ℝ) volume 0 1 :=
      ((continuousOn_curveVel hγ_C1).inner (𝕜 := ℝ)
        (continuousOn_curveVel hδγ)).intervalIntegrable_of_Icc zero_le_one
    have hw_int : IntervalIntegrable (fun t ↦ ‖curveVel δγ t‖ ^ 2) volume 0 1 :=
      (((continuousOn_curveVel hδγ).norm).pow 2).intervalIntegrable_of_Icc zero_le_one
    have hcongr : ∫ t in (0 : ℝ)..1, ‖curveVel (fun s ↦ γ s + ε • δγ s) t‖ ^ 2 =
        ∫ t in (0 : ℝ)..1, ((‖curveVel γ t‖ ^ 2 + (2 * ε) * ⟪curveVel γ t, curveVel δγ t⟫_ℝ) +
          (ε * ε) * ‖curveVel δγ t‖ ^ 2) := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le zero_le_one]; intro t ht
      have hvel : curveVel (fun s ↦ γ s + ε • δγ s) t = curveVel γ t + ε • curveVel δγ t := by
        rw [curveVel_add ((hγ_C1 t ht).differentiableWithinAt one_ne_zero)
          (((hδγ.const_smul ε) t ht).differentiableWithinAt one_ne_zero),
          curveVel_smul ε ((hδγ t ht).differentiableWithinAt one_ne_zero)]
      dsimp only
      rw [hvel, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]; ring
    rw [curveKineticEnergy_def, hcongr,
      intervalIntegral.integral_add (hv_int.add (hvw_int.const_mul _)) (hw_int.const_mul _),
      intervalIntegral.integral_add hv_int (hvw_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      curveKineticEnergy_def, curveKineticEnergy_def]; ring
  have hkin_deriv : HasDerivAt (fun ε : ℝ ↦ curveKineticEnergy (fun t ↦ γ t + ε • δγ t))
      (∫ t in (0 : ℝ)..1, ⟪curveVel γ t, curveVel δγ t⟫_ℝ) 0 := by
    simp_rw [hkin_poly]
    exact ((((hasDerivAt_id' (0 : ℝ)).mul_const
      (∫ t in (0 : ℝ)..1, ⟪curveVel γ t, curveVel δγ t⟫_ℝ)).const_add (curveKineticEnergy γ)).add
      (((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))).mul_const
        (curveKineticEnergy δγ))).congr_deriv (by ring)
  let F : ℝ → ℝ → ℝ := fun ε t ↦ (lam t + ε * δlam t) * φ (γ t + ε • δγ t)
  let F' : ℝ → ℝ → ℝ := fun ε t ↦
    δlam t * φ (γ t + ε • δγ t) + (lam t + ε * δlam t) * ⟪gradient φ (γ t + ε • δγ t), δγ t⟫_ℝ
  have hgrad_cont : Continuous (gradient φ) :=
    ((InnerProductSpace.toDual ℝ ℝ³).symm.toLinearIsometry.toContinuousLinearMap).continuous.comp
      (contDiff_one_iff_fderiv.mp hφ).2
  have hφ_diff : Differentiable ℝ φ := (contDiff_one_iff_fderiv.mp hφ).1
  have hF_cont_t : ∀ ε : ℝ, ContinuousOn (F ε) (Set.Icc 0 1) := fun ε ↦
    (hlam.add (continuousOn_const.mul hδlam)).mul
      (hφ.continuous.comp_continuousOn (hγ_C1.continuousOn.add (hδγ.continuousOn.const_smul ε)))
  let P : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 1
  have hms : MapsTo Prod.snd P (Set.Icc 0 1) := fun _ hp ↦ hp.2
  have hF'_cont_prod : ContinuousOn F'.uncurry P := by
    have hpt : ContinuousOn (fun p : ℝ × ℝ ↦ γ p.2 + p.1 • δγ p.2) P :=
      (hγ_C1.continuousOn.comp continuousOn_snd hms).add
        (continuousOn_fst.smul (hδγ.continuousOn.comp continuousOn_snd hms))
    have hdl : ContinuousOn (fun p : ℝ × ℝ ↦ δlam p.2) P := hδlam.comp continuousOn_snd hms
    exact (hdl.mul (hφ.continuous.comp_continuousOn hpt)).add
      (((hlam.comp continuousOn_snd hms).add (continuousOn_fst.mul hdl)).mul
        ((hgrad_cont.comp_continuousOn hpt).inner (𝕜 := ℝ)
          (hδγ.continuousOn.comp continuousOn_snd hms)))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont_prod
  have hF'_0_cont : ContinuousOn (F' 0) (Set.Icc 0 1) :=
    hF'_cont_prod.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ ht ↦ ⟨⟨by norm_num, by norm_num⟩, ht⟩
  have h_loc_diff : ∀ ε t : ℝ, HasDerivAt (fun x ↦ F x t) (F' ε t) ε := fun ε t ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ lam t + x * δlam t) (δlam t) ε := by
      simpa using ((hasDerivAt_id' ε).mul_const (δlam t)).const_add (lam t)
    have hd_pt : HasDerivAt (fun x : ℝ ↦ γ t + x • δγ t) (δγ t) ε := by
      simpa using ((hasDerivAt_id' ε).smul_const (δγ t)).const_add (γ t)
    have hd2 : HasDerivAt (fun x : ℝ ↦ φ (γ t + x • δγ t))
        ⟪gradient φ (γ t + ε • δγ t), δγ t⟫_ℝ ε := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hφ_diff (γ t + ε • δγ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt ε hd_pt
    exact hd1.mul hd2
  have hcon_deriv : HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..1, F ε t)
      (∫ t in (0 : ℝ)..1, F' 0 t) 0 :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.Icc (-1 : ℝ) 1) (bound := fun _ ↦ M)
      (Icc_mem_nhds (by norm_num) (by norm_num))
      (Eventually.of_forall fun ε ↦
        ((hF_cont_t ε).mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self))
          |>.aestronglyMeasurable measurableSet_uIoc)
      ((hF_cont_t 0).intervalIntegrable_of_Icc zero_le_one)
      ((hF'_0_cont.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self))
        |>.aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun t ht ε hε ↦ by
        rw [uIoc_of_le zero_le_one] at ht; exact hM (ε, t) ⟨hε, Ioc_subset_Icc_self ht⟩)
      intervalIntegrable_const (Eventually.of_forall fun t _ ε _ ↦ h_loc_diff ε t)).2
  have hcomb : HasDerivAt
      (fun ε : ℝ ↦ geodesicLagrangian φ (fun t ↦ γ t + ε • δγ t) (fun t ↦ lam t + ε • δlam t))
      ((∫ t in (0 : ℝ)..1, ⟪curveVel γ t, curveVel δγ t⟫_ℝ) + ∫ t in (0 : ℝ)..1, F' 0 t) 0 := by
    simp_rw [geodesicLagrangian_def, smul_eq_mul]; exact hkin_deriv.add hcon_deriv
  refine hcomb.congr_deriv ?_
  have hi1 : IntervalIntegrable (fun t ↦ φ (γ t) * δlam t) volume 0 1 :=
    ((hφ.continuous.comp_continuousOn hγ_C1.continuousOn).mul hδlam).intervalIntegrable_of_Icc
      zero_le_one
  have hg_int : IntervalIntegrable (fun t ↦ ⟪lam t • gradient φ (γ t), δγ t⟫_ℝ) volume 0 1 :=
    ((hlam.smul (hgrad_cont.comp_continuousOn hγ_C1.continuousOn)).inner (𝕜 := ℝ)
      hδγ.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have ha_int : IntervalIntegrable (fun t ↦ ⟪-curveAccel γ t, δγ t⟫_ℝ) volume 0 1 :=
    (((continuousOn_curveAccel hγ).neg).inner (𝕜 := ℝ)
      hδγ.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hF'0_eq : ∫ t in (0 : ℝ)..1, F' 0 t =
      (∫ t in (0 : ℝ)..1, ⟪lam t • gradient φ (γ t), δγ t⟫_ℝ) +
        ∫ t in (0 : ℝ)..1, φ (γ t) * δlam t := by
    have hcongr : ∫ t in (0 : ℝ)..1, F' 0 t =
        ∫ t in (0 : ℝ)..1, (φ (γ t) * δlam t + ⟪lam t • gradient φ (γ t), δγ t⟫_ℝ) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        simp only [F', zero_mul, add_zero, zero_smul, real_inner_smul_left]; ring
    rw [hcongr, intervalIntegral.integral_add hi1 hg_int, add_comm]
  have hprimal_split : ∫ t in (0 : ℝ)..1, ⟪-curveAccel γ t + lam t • gradient φ (γ t), δγ t⟫_ℝ =
      -(∫ t in (0 : ℝ)..1, ⟪curveAccel γ t, δγ t⟫_ℝ) +
        ∫ t in (0 : ℝ)..1, ⟪lam t • gradient φ (γ t), δγ t⟫_ℝ := by
    simp_rw [inner_add_left]; rw [intervalIntegral.integral_add ha_int hg_int]
    simp_rw [inner_neg_left, intervalIntegral.integral_neg]
  rw [integral_inner_curveVel_eq_sub hγ hδγ, hF'0_eq, hprimal_split]; ring

/-- First variation of `geodesicLagrangian` under fixed-endpoint variations ($\delta\gamma(0) = 0$,
$\delta\gamma(1) = 0$):
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
\mathcal{L}[\gamma + \varepsilon\delta\gamma, \lambda + \varepsilon\delta\lambda]
= \int_0^1 \langle -\ddot{\gamma}(t) + \lambda(t)\nabla\varphi(\gamma(t)),
\delta\gamma(t)\rangle\,dt + \int_0^1 \varphi(\gamma(t))\delta\lambda(t)\,dt$. -/
theorem first_variation_geodesicLagrangian {φ : ℝ³ → ℝ} {γ δγ : ℝ → ℝ³} {lam δlam : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 1)) (hlam : ContinuousOn lam (Set.Icc 0 1))
    (hδγ : ContDiffOn ℝ 1 δγ (Set.Icc 0 1)) (hδγ0 : δγ 0 = 0) (hδγ1 : δγ 1 = 0)
    (hδlam : ContinuousOn δlam (Set.Icc 0 1)) (hφ : ContDiff ℝ 1 φ) :
    HasDerivAt
      (fun ε : ℝ ↦ geodesicLagrangian φ (fun t ↦ γ t + ε • δγ t) (fun t ↦ lam t + ε • δlam t))
      ((∫ t in (0 : ℝ)..1, ⟪-curveAccel γ t + lam t • gradient φ (γ t), δγ t⟫_ℝ) +
        ∫ t in (0 : ℝ)..1, φ (γ t) * δlam t) 0 := by
  simpa [hδγ0, hδγ1] using first_variation_geodesicLagrangian_with_boundary hγ hlam hδγ hδlam hφ

private lemma contDiff_sq_max_zero : ContDiff ℝ 1 (fun u : ℝ ↦ max 0 u ^ 2) := by
  have hsq : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := fun x ↦
    (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
  have hderiv : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ max 0 y ^ 2) (2 * max 0 u) u := fun u ↦ by
    rcases lt_trichotomy 0 u with hu | rfl | hu
    · rw [max_eq_right hu.le]
      exact (hsq u).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hu] with y hy using by rw [max_eq_right hy.le])
    · rw [max_self, mul_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      exact HasDerivWithinAt.union
        ((hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr
          (fun y hy ↦ by rw [max_eq_left hy, sq, zero_mul]) (by simp))
        (((hsq 0).congr_deriv (mul_zero 2)).hasDerivWithinAt.congr
          (fun y hy ↦ by rw [max_eq_right hy]) (by simp))
    · rw [max_eq_left hu.le, mul_zero]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hu] with y hy using by rw [max_eq_left hy.le, sq, zero_mul])
  refine contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hderiv u).differentiableAt, ?_⟩
  rw [show deriv (fun y : ℝ ↦ max 0 y ^ 2) = fun u ↦ 2 * max 0 u from
    funext fun u ↦ (hderiv u).deriv]
  exact continuous_const.mul (continuous_const.max continuous_id)

/-- Variational stationarity characterization of `IsOptimalityPair`: for $\gamma \in C^2([0, 1])$
with $\gamma(0) = p$ and $\gamma(1) = q$, $\lambda \in C^0([0, 1])$, and
$\varphi \in C^1(\mathbb{R}^3)$, the pair $(\lambda, \gamma)$ satisfies
`IsOptimalityPair φ p q lam γ` if and only if the first variation of `geodesicLagrangian` vanishes
for all fixed-endpoint perturbations $\delta\gamma \in C^1([0, 1])$
($\delta\gamma(0) = \delta\gamma(1) = 0$) and all $\delta\lambda \in C^0([0, 1])$. -/
theorem isOptimalityPair_iff_first_variation_zero {φ : ℝ³ → ℝ} {p q : ℝ³} {lam : ℝ → ℝ}
    {γ : ℝ → ℝ³} (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 1)) (hp : γ 0 = p) (hq : γ 1 = q)
    (hlam : ContinuousOn lam (Set.Icc 0 1)) (hφ : ContDiff ℝ 1 φ) :
    IsOptimalityPair φ p q lam γ ↔
      ∀ (δγ : ℝ → ℝ³) (δlam : ℝ → ℝ),
        ContDiffOn ℝ 1 δγ (Set.Icc 0 1) → δγ 0 = 0 → δγ 1 = 0 →
        ContinuousOn δlam (Set.Icc 0 1) →
        HasDerivAt
          (fun ε : ℝ ↦ geodesicLagrangian φ (fun t ↦ γ t + ε • δγ t) (fun t ↦ lam t + ε • δlam t))
          0 0 := by
  have hγ_C1 : ContDiffOn ℝ 1 γ (Set.Icc 0 1) := hγ.of_le one_le_two
  constructor
  · intro hopt δγ δlam hδγ hδγ0 hδγ1 hδlam
    obtain ⟨hadm, _, heq⟩ := isOptimalityPair_iff.mp hopt
    have h0 := (mem_admissiblePaths_iff.mp hadm).2.2.2
    have hfv := first_variation_geodesicLagrangian hγ hlam hδγ hδγ0 hδγ1 hδlam hφ
    have hi1 : ∫ t in (0 : ℝ)..1, ⟪-curveAccel γ t + lam t • gradient φ (γ t), δγ t⟫_ℝ = 0 := by
      simpa using (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
        (by rw [uIcc_of_le zero_le_one]; intro t ht; dsimp only; rw [heq t ht, inner_zero_left]))
    have hi2 : ∫ t in (0 : ℝ)..1, φ (γ t) * δlam t = 0 := by
      simpa using (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
        (by rw [uIcc_of_le zero_le_one]; intro t ht; dsimp only; rw [h0 t ht, zero_mul]))
    rwa [hi1, hi2, add_zero] at hfv
  · intro hstat
    have hphi_cont : ContinuousOn (fun t ↦ φ (γ t)) (Set.Icc 0 1) :=
      hφ.continuous.comp_continuousOn hγ_C1.continuousOn
    have h0_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (γ t) = 0 := by
      have heq0 := (first_variation_geodesicLagrangian hγ hlam contDiffOn_const rfl rfl
        hphi_cont hφ).unique
        (hstat (fun _ ↦ 0) (fun t ↦ φ (γ t)) contDiffOn_const rfl rfl hphi_cont)
      simp only [inner_zero_right, intervalIntegral.integral_zero, zero_add] at heq0
      exact fun t ht ↦ mul_self_eq_zero.mp
        (eq_zero_of_continuousOn_nonneg_integral_eq_zero (hphi_cont.mul hphi_cont)
          (fun s _ ↦ mul_self_nonneg (φ (γ s))) heq0 t ht)
    have hgrad_cont : Continuous (gradient φ) :=
      ((InnerProductSpace.toDual ℝ ℝ³).symm.toLinearIsometry.toContinuousLinearMap).continuous.comp
        (contDiff_one_iff_fderiv.mp hφ).2
    let R : ℝ → ℝ³ := fun t ↦ -curveAccel γ t + lam t • gradient φ (γ t)
    have hR_cont : ContinuousOn R (Set.Icc 0 1) :=
      (continuousOn_curveAccel hγ).neg.add
        (hlam.smul (hgrad_cont.comp_continuousOn hγ_C1.continuousOn))
    have hR_Ioo : ∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, R t₁ = 0 := fun t₁ ht₁ ↦ by
      by_contra hne
      let v : ℝ³ := R t₁
      have hRv_cont : ContinuousAt (fun t ↦ ⟪R t, v⟫_ℝ) t₁ :=
        ((hR_cont.inner (𝕜 := ℝ) continuousOn_const) t₁ (Ioo_subset_Icc_self ht₁)).continuousAt
          (Icc_mem_nhds ht₁.1 ht₁.2)
      have hRv_at : 0 < ⟪R t₁, v⟫_ℝ := by
        simpa only [v, real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr hne)
      obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (Ioo_mem_nhds ht₁.1 ht₁.2) (hRv_cont.eventually (lt_mem_nhds hRv_at)))
      let χ : ℝ → ℝ := fun t ↦ max 0 (r ^ 2 - (t - t₁) ^ 2) ^ 2
      have hχ_C1 : ContDiff ℝ 1 χ :=
        contDiff_sq_max_zero.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2))
      have hχ_out : ∀ t : ℝ, r ≤ |t - t₁| → χ t = 0 := fun t ht ↦ by
        dsimp only [χ]
        rw [max_eq_left (by rw [← sq_abs (t - t₁)]; nlinarith [hr_pos]), sq, mul_zero]
      have hχ0 : χ 0 = 0 := hχ_out 0 (by
        by_contra hlt; push Not at hlt
        exact (lt_irrefl (0 : ℝ)) (hball (by rwa [Metric.mem_ball, Real.dist_eq])).1.1)
      have hχ1 : χ 1 = 0 := hχ_out 1 (by
        by_contra hlt; push Not at hlt
        exact (lt_irrefl (1 : ℝ)) (hball (by rwa [Metric.mem_ball, Real.dist_eq])).1.2)
      let δγ : ℝ → ℝ³ := fun t ↦ χ t • v
      have hδγ_C1 : ContDiffOn ℝ 1 δγ (Set.Icc 0 1) := (hχ_C1.smul contDiff_const).contDiffOn
      have hδγ0 : δγ 0 = 0 := by simp [δγ, hχ0]
      have hδγ1 : δγ 1 = 0 := by simp [δγ, hχ1]
      have hint0 := (first_variation_geodesicLagrangian hγ hlam hδγ_C1 hδγ0 hδγ1
        continuousOn_const hφ).unique (hstat δγ (fun _ ↦ 0) hδγ_C1 hδγ0 hδγ1 continuousOn_const)
      simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hint0
      have hint_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ⟪R t, δγ t⟫_ℝ := fun t _ ↦ by
        simp only [δγ, real_inner_smul_right]
        by_cases hsupp : |t - t₁| < r
        · exact mul_nonneg (sq_nonneg _) (hball (by rwa [Metric.mem_ball, Real.dist_eq])).2.le
        · push Not at hsupp; rw [hχ_out t hsupp, zero_mul]
      have hzero_t₁ := eq_zero_of_continuousOn_nonneg_integral_eq_zero
        (hR_cont.inner (𝕜 := ℝ) hδγ_C1.continuousOn) hint_nn hint0 t₁ (Ioo_subset_Icc_self ht₁)
      have hχ_t₁ : 0 < χ t₁ := by simp [χ, max_eq_right (sq_nonneg r), pow_pos hr_pos]
      simp only [δγ, real_inner_smul_right] at hzero_t₁; nlinarith
    exact isOptimalityPair_iff.mpr ⟨mem_admissiblePaths_iff.mpr ⟨hγ_C1, hp, hq, h0_all⟩, hγ,
      eq_zero_of_continuousOn_Icc_of_eq_zero_on_Ioo hR_cont hR_Ioo⟩

private lemma neg_add_smul_eq_zero_of_orthog {a g : ℝ³}
    (horth : ∀ v : ℝ³, ⟪g, v⟫_ℝ = 0 → ⟪a, v⟫_ℝ = 0) :
    -a + (⟪a, g⟫_ℝ / ‖g‖ ^ 2) • g = 0 := by
  by_cases hg : g = 0
  · have ha0 : a = 0 := inner_self_eq_zero.mp (horth a (by rw [hg, inner_zero_left]))
    rw [ha0, hg, neg_zero, smul_zero, add_zero]
  · have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
    set c : ℝ := ⟪a, g⟫_ℝ / ‖g‖ ^ 2
    have hgv : ⟪g, a - c • g⟫_ℝ = 0 := by
      have hcomm : ⟪g, a⟫_ℝ = ⟪a, g⟫_ℝ := real_inner_comm _ _
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hcomm,
        div_mul_cancel₀ _ hgn, sub_self]
    have hav : ⟪a, a - c • g⟫_ℝ = 0 := horth (a - c • g) hgv
    have hvv : ⟪a - c • g, a - c • g⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, hav, hgv, mul_zero, sub_zero]
    rw [sub_eq_zero.mp (inner_self_eq_zero.mp hvv), neg_add_cancel]

/-- Forward implication of Lemma 2: if $(\lambda, \gamma)$ satisfies the first-order optimality
conditions `IsOptimalityPair φ p q lam γ`, then $\gamma$ is a level-set geodesic
`IsLevelSetGeodesic φ p q γ`. -/
theorem isOptimalityPair_imp_isLevelSetGeodesic {φ : ℝ³ → ℝ} {p q : ℝ³} {lam : ℝ → ℝ}
    {γ : ℝ → ℝ³} (hopt : IsOptimalityPair φ p q lam γ) : IsLevelSetGeodesic φ p q γ := by
  obtain ⟨hadm, hC2, heq⟩ := isOptimalityPair_iff.mp hopt
  refine isLevelSetGeodesic_iff.mpr ⟨hadm, hC2, fun t ht v hv ↦ ?_⟩
  rw [neg_add_eq_zero.mp (heq t ht), real_inner_smul_left, hv, mul_zero]

/-- Lemma 2: a curve $\gamma$ on $\{\varphi = 0\}$ from $p$ to $q$ is a level-set geodesic if and
only if there exists a scalar multiplier $\lambda \colon \mathbb{R} \to \mathbb{R}$ such that
$(\lambda, \gamma)$ satisfies `IsOptimalityPair φ p q lam γ`. -/
theorem exists_isOptimalityPair_iff_isLevelSetGeodesic {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³} :
    (∃ lam : ℝ → ℝ, IsOptimalityPair φ p q lam γ) ↔ IsLevelSetGeodesic φ p q γ := by
  refine ⟨fun ⟨_, hopt⟩ ↦ isOptimalityPair_imp_isLevelSetGeodesic hopt, fun hgeo ↦ ?_⟩
  obtain ⟨hadm, hC2, horth⟩ := isLevelSetGeodesic_iff.mp hgeo
  exact ⟨fun t ↦ ⟪curveAccel γ t, gradient φ (γ t)⟫_ℝ / ‖gradient φ (γ t)‖ ^ 2,
    isOptimalityPair_iff.mpr ⟨hadm, hC2, fun t ht ↦ neg_add_smul_eq_zero_of_orthog (horth t ht)⟩⟩

/-- Along an optimality pair $(\lambda, \gamma)$, at every $t \in [0, 1]$ with
$\nabla\varphi(\gamma(t)) \ne 0$, the multiplier is uniquely given by
$\lambda(t) = \langle \ddot{\gamma}(t), \nabla\varphi(\gamma(t))\rangle /
\|\nabla\varphi(\gamma(t))\|^2$. -/
theorem isOptimalityPair_multiplier_eq {φ : ℝ³ → ℝ} {p q : ℝ³} {lam : ℝ → ℝ} {γ : ℝ → ℝ³}
    (hopt : IsOptimalityPair φ p q lam γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hg : gradient φ (γ t) ≠ 0) :
    lam t = ⟪curveAccel γ t, gradient φ (γ t)⟫_ℝ / ‖gradient φ (γ t)‖ ^ 2 := by
  have hacc : curveAccel γ t = lam t • gradient φ (γ t) :=
    neg_add_eq_zero.mp ((isOptimalityPair_iff.mp hopt).2.2 t ht)
  have hgn : ‖gradient φ (γ t)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  rw [hacc, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hgn]

/-- Regularity refinement of Lemma 2: if $\gamma$ is a level-set geodesic, $t \mapsto
\nabla\varphi(\gamma(t))$ is continuous on $[0, 1]$, and $\nabla\varphi(\gamma(t)) \ne 0$ on
$[0, 1]$, then there exists a continuous multiplier $\lambda \in C^0([0, 1])$ satisfying
`IsOptimalityPair φ p q lam γ`. -/
theorem exists_continuousOn_isOptimalityPair_of_isLevelSetGeodesic {φ : ℝ³ → ℝ} {p q : ℝ³}
    {γ : ℝ → ℝ³} (hgeo : IsLevelSetGeodesic φ p q γ)
    (hgrad : ContinuousOn (fun t ↦ gradient φ (γ t)) (Set.Icc 0 1))
    (hreg : ∀ t ∈ Set.Icc (0 : ℝ) 1, gradient φ (γ t) ≠ 0) :
    ∃ lam : ℝ → ℝ, ContinuousOn lam (Set.Icc 0 1) ∧ IsOptimalityPair φ p q lam γ := by
  obtain ⟨hadm, hC2, horth⟩ := isLevelSetGeodesic_iff.mp hgeo
  refine ⟨fun t ↦ ⟪curveAccel γ t, gradient φ (γ t)⟫_ℝ / ‖gradient φ (γ t)‖ ^ 2,
    ((continuousOn_curveAccel hC2).inner (𝕜 := ℝ) hgrad).div (hgrad.norm.pow 2)
      (fun t ht ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg t ht))),
    isOptimalityPair_iff.mpr ⟨hadm, hC2, fun t ht ↦ neg_add_smul_eq_zero_of_orthog (horth t ht)⟩⟩

end Papers.arxiv_2601_23244
