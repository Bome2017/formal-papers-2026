module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, Thi Kim Quy Ngo, Benjamin
   Wacker, "On a Generalized Compartment Model for Ethanol Metabolism in the Human Body",
   arXiv:2606.30439, https://arxiv.org/abs/2606.30439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2606_30439.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Continuous-Time Invariance, Well-Posedness, and Global Asymptotic Stability

Formalization of positive invariance, monotonicity, global well-posedness, reduced-subsystem
Lyapunov analysis, and global asymptotic stability for the continuous-time generalized ethanol
metabolism model of Manh Tuan Hoang, Thi Kim Quy Ngo, and Benjamin Wacker (`arXiv:2606.30439`).

## Main declarations

- `ethanol_first_coord_eq_mul_exp_local`, `ethanol_first_coord_eq_mul_exp`,
  `ethanolField_inward`: closed-form gastrointestinal decay and boundary inwardness.
- `ethanolField_mem_nonnegOrthant_local_of_local_left_linear_bound`,
  `isPositivelyInvariant_ethanolField_of_local_left_linear_bound`,
  `isForwardInvariant_ethanolField_of_local_left_linear_bound`,
  `isPositivelyInvariant_ethanolField_of_hasDerivWithinAt_zero`,
  `isPositivelyInvariant_ethanolField_of_hasDerivAt_zero`,
  `isPositivelyInvariant_ethanolField_of_locallyLipschitzOn_nhds`,
  `isPositivelyInvariant_ethanolField_of_nonpos_neg`,
  `isPositivelyInvariant_ethanolField_zeroExtRate`,
  `isPositivelyInvariant_wackerEthanolField`: sharp local orthant positive and forward invariance
  covering differentiable, locally Lipschitz (on a neighborhood of `0`), zero-extended, and
  Michaelis–Menten rates.
- `antitoneOn_first_coord_ethanolSol`, `antitoneOn_totalEthanol_ethanolSol`,
  `ethanolSol_mem_ethanolSublevel`, `ethanolSol_norm_le_totalEthanol_zero`,
  `existsUnique_globalForwardODESol_ethanolField`: monotonicity, sublevel trapping, and global
  well-posedness.
- `bloodLiverLyapunov`, `bloodLiverDissipation`, `bloodLiverField_isLyapunovStableOn`,
  `bloodLiverField_tendsto_zero`, `bloodLiverField_isAsympStableOn`,
  `ethanolField_isLyapunovStableOn`, `ethanolField_tendsto_zero`,
  `ethanolField_isAsympStableOn`, `ethanolField_globallyAsymptoticallyStable`:
  quadratic Lyapunov analysis of the blood-liver subsystem and 3D global asymptotic stability.

## Source correspondence

- Source file: `HoangMT_July2026_Updated.tex` (`arXiv:2606.30439`).
- Section 2:
  - Global well-posedness (line 304): `existsUnique_globalForwardODESol_ethanolField`.
  - Lemma 2.1 (`\label{Lemma1}`, lines 306–340): `ethanolField_inward`,
    `isPositivelyInvariant_ethanolField_of_local_left_linear_bound`,
    `isPositivelyInvariant_ethanolField_of_hasDerivAt_zero`,
    `isPositivelyInvariant_ethanolField_of_locallyLipschitzOn_nhds`,
    `isPositivelyInvariant_wackerEthanolField`, `antitoneOn_first_coord_ethanolSol`,
    `antitoneOn_totalEthanol_ethanolSol`, `ethanolSol_mem_ethanolSublevel`,
    `ethanolSol_norm_le_totalEthanol_zero`.
  - Theorem 2.2 (`\label{Theorem1}`, lines 359–396, `\eqref{eq:6}`): `bloodLiverLyapunov`,
    `bloodLiverDissipation`, `bloodLiverField_tendsto_zero`,
    `ethanolField_globallyAsymptoticallyStable`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2606_30439

/-! ## Private Calculus and Lipschitz Helpers -/

section Helpers

private lemma hasDerivWithinAt_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x d s t) (i : Fin n) :
    HasDerivWithinAt (fun u ↦ x u i) (d i) s t := by
  change HasDerivWithinAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i d) s t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t hx

private lemma hasDerivWithinAt_totalEthanol_of_field {a b : ℝ} {f : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (ethanolField a b f (x t)) s t) :
    HasDerivWithinAt (totalEthanol ∘ x) (-f (x t 2)) s t := by
  rw [show (totalEthanol ∘ x) = fun u ↦ x u 0 + x u 1 + x u 2 from
    funext fun u ↦ totalEthanol_def (x u)]
  exact (((hasDerivWithinAt_coord hx 0).add (hasDerivWithinAt_coord hx 1)).add
    (hasDerivWithinAt_coord hx 2)).congr_deriv (by
      rw [← totalEthanol_def, totalEthanol_ethanolField])

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq (by filter_upwards [Iio_mem_nhds hr] with s hs; simp [hs.le])
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin : |min h 0| ≤ |h| := (le_total h 0).elim (fun h0 ↦ by rw [min_eq_left h0])
      (fun h0 ↦ by rw [min_eq_right h0, abs_zero]; exact abs_nonneg h)
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin hmin (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [hs.le])

private lemma norm_ethanolField_sub_le {a b K : ℝ} {g : ℝ → ℝ} (hK : 0 ≤ K)
    {y z : EuclideanSpace ℝ (Fin 3)} (hg : |g (y 2) - g (z 2)| ≤ K * |y 2 - z 2|) :
    ‖ethanolField a b g y - ethanolField a b g z‖ ≤ (2 * (|a| + 2 * |b| + K)) * ‖y - z‖ := by
  let w := ethanolField a b g y - ethanolField a b g z; let C : ℝ := |a| + 2 * |b| + K
  have hC : 0 ≤ C := by positivity
  have hc : ∀ i : Fin 3, |y i - z i| ≤ ‖y - z‖ := fun i ↦ by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - z) i
  have hw0 : |w 0| ≤ C * ‖y - z‖ := by
    rw [show w 0 = -a * (y 0 - z 0) by
      change ethanolField a b g y 0 - ethanolField a b g z 0 = _; simp; ring, abs_mul, abs_neg]
    nlinarith [hc 0, abs_nonneg a, abs_nonneg b, norm_nonneg (y - z)]
  have hw1 : |w 1| ≤ C * ‖y - z‖ := by
    rw [show w 1 = b * (y 2 - z 2) - b * (y 1 - z 1) + a * (y 0 - z 0) by
      change ethanolField a b g y 1 - ethanolField a b g z 1 = _; simp; ring]
    have ha1 := abs_add_le (b * (y 2 - z 2) - b * (y 1 - z 1)) (a * (y 0 - z 0))
    have ha2 := abs_sub (b * (y 2 - z 2)) (b * (y 1 - z 1))
    rw [abs_mul] at ha1; rw [abs_mul, abs_mul] at ha2
    nlinarith [hc 0, hc 1, hc 2, abs_nonneg a, abs_nonneg b, norm_nonneg (y - z)]
  have hw2 : |w 2| ≤ C * ‖y - z‖ := by
    rw [show w 2 = b * (y 1 - z 1) - b * (y 2 - z 2) - (g (y 2) - g (z 2)) by
      change ethanolField a b g y 2 - ethanolField a b g z 2 = _; simp; ring]
    have ha1 := abs_sub (b * (y 1 - z 1) - b * (y 2 - z 2)) (g (y 2) - g (z 2))
    have ha2 := abs_sub (b * (y 1 - z 1)) (b * (y 2 - z 2)); rw [abs_mul, abs_mul] at ha2
    nlinarith [hc 1, hc 2, abs_nonneg a, abs_nonneg b, norm_nonneg (y - z), hg]
  refine (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← sq_abs (w 0), ← sq_abs (w 1),
    ← sq_abs (w 2)]
  nlinarith [(sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hw0,
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hw1,
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hw2, sq_nonneg (C * ‖y - z‖)]

private lemma tendsto_zero_of_compact_lyapunov {E : Type*}
    [NormedAddCommGroup E] {K : Set E} {V D : E → ℝ} {x : ℝ → E} {V' : ℝ → ℝ}
    (hK : IsCompact K) (hV_cont : ContinuousOn V K) (hV_zero : V 0 = 0)
    (hV_quad : ∀ z ∈ K, (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ V z)
    (hD_cont : ContinuousOn D K) (hD_nn : ∀ z ∈ K, 0 ≤ D z)
    (hD_pos : ∀ z ∈ K, z ≠ 0 → 0 < D z) (hx0K : x 0 ∈ K) (hxK_pos : ∀ t > 0, x t ∈ K)
    (hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (V' t) (Set.Ici 0) t)
    (hV'_le : ∀ t ≥ 0, V' t ≤ -D (x t)) : Tendsto x atTop (𝓝 0) := by
  have hxK : ∀ t ≥ 0, x t ∈ K := fun t ht ↦ ht.eq_or_lt.elim (fun h ↦ h ▸ hx0K) (hxK_pos t)
  have hVx_cont : ContinuousOn (V ∘ x) (Set.Ici 0) := fun _ ht ↦ (hVd _ ht).continuousWithinAt
  have hVx_nn : ∀ t ≥ 0, 0 ≤ V (x t) := fun t ht ↦ le_trans (by positivity) (hV_quad _ (hxK t ht))
  have hVx_anti : AntitoneOn (V ∘ x) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hVx_cont
      (fun _ ht ↦ (hVd _ (interior_subset ht)).mono interior_subset)
      (fun _ ht ↦ (hV'_le _ (interior_subset ht)).trans
        (neg_nonpos.mpr (hD_nn _ (hxK _ (interior_subset ht)))))
  have hV_small : ∀ ε > 0, ∃ T ≥ (0 : ℝ), V (x T) < ε := fun ε hε ↦ by
    by_contra hnot; push Not at hnot
    have hKε : IsCompact (K ∩ V ⁻¹' Set.Ici ε) := hK.of_isClosed_subset
      (hV_cont.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici) inter_subset_left
    obtain ⟨zstar, hzstar, hzmin⟩ :=
      hKε.exists_isMinOn ⟨x 0, hx0K, hnot 0 le_rfl⟩ (hD_cont.mono inter_subset_left)
    have hη_pos : 0 < D zstar := hD_pos zstar hzstar.1 fun h0 ↦ by
      linarith [show ε ≤ V zstar from hzstar.2, h0 ▸ hV_zero]
    have hshift : AntitoneOn (fun t ↦ V (x t) + D zstar * t) (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (hVx_cont.add (continuousOn_const.mul continuousOn_id))
        (fun t ht ↦ ((hVd t (interior_subset ht)).add (by
          simpa only [mul_one] using
            ((hasDerivAt_id' t).const_mul (D zstar)).hasDerivWithinAt)).mono interior_subset)
        (fun t ht ↦ by
          have hmin : D zstar ≤ D (x t) := hzmin ⟨hxK t (interior_subset ht),
            hnot t (interior_subset ht)⟩
          linarith [hV'_le t (interior_subset ht)])
    let T : ℝ := (V (x 0) + 1) / D zstar
    have hT0 : 0 ≤ T := div_nonneg (by linarith [hVx_nn 0 le_rfl]) hη_pos.le
    have hle := hshift le_rfl hT0 hT0
    have hηT : D zstar * T = V (x 0) + 1 := mul_div_cancel₀ _ hη_pos.ne'
    linarith [hVx_nn T hT0]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨T, hT0, hVT⟩ := hV_small ((1 / 2) * ε ^ 2) (by positivity)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hVt : (1 / 2 : ℝ) * ‖x t‖ ^ 2 < (1 / 2) * ε ^ 2 :=
    (hV_quad (x t) (hxK t (hT0.trans ht))).trans_lt ((hVx_anti hT0 (hT0.trans ht) ht).trans_lt hVT)
  simpa only [dist_zero_right] using (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by linarith)

end Helpers

/-! ## First-Equation Closed Form and Boundary Inwardness -/

section FirstCoordAndInwardness

variable {a b T : ℝ} {f : ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
  {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Closed-form exponential decay `x t 0 = x₀ 0 * exp (-a * t)` along a local forward solution. -/
theorem ethanol_first_coord_eq_mul_exp_local
    (hx : ODE.IsLocalForwardODESol (ethanolField a b f) Ω x₀ T x) :
    ∀ t ∈ Set.Icc 0 T, x t 0 = x₀ 0 * Real.exp (-a * t) := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (a * s) * x s 0
  have hφd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt φ 0 (Set.Icc 0 T) t := fun t ht ↦ by
    have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (a * s)) (Real.exp (a * t) * a)
        (Set.Icc 0 T) t := (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul a :
        HasDerivAt (fun s : ℝ ↦ a * s) a t).exp.hasDerivWithinAt
    have hx0 : HasDerivWithinAt (fun s ↦ x s 0) (-a * x t 0) (Set.Icc 0 T) t := by
      simpa only [ethanolField_apply_zero] using hasDerivWithinAt_coord (hx.hasDerivWithinAt ht) 0
    exact (hexp.mul hx0).congr_deriv (by ring)
  have hφ_i := fun t (ht : t ∈ interior (Set.Icc 0 T)) ↦ (hφd t (interior_subset ht)).mono
    interior_subset
  have hmo := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun _ ht ↦ (hφd _ ht).continuousWithinAt) hφ_i (fun _ _ ↦ le_rfl)
  have han := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun _ ht ↦ (hφd _ ht).continuousWithinAt) hφ_i (fun _ _ ↦ le_rfl)
  intro t ht
  have hmul : Real.exp (a * t) * x t 0 = x₀ 0 :=
    (le_antisymm (han ⟨le_rfl, hx.nonneg⟩ ht ht.1) (hmo ⟨le_rfl, hx.nonneg⟩ ht ht.1)).trans
      (by simp [φ, hx.apply_zero])
  calc x t 0 = Real.exp (-a * t) * (Real.exp (a * t) * x t 0) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ = x₀ 0 * Real.exp (-a * t) := by rw [hmul, mul_comm]

/-- Closed-form exponential decay `x t 0 = x₀ 0 * exp (-a * t)` along a global forward solution. -/
theorem ethanol_first_coord_eq_mul_exp
    (hx : ODE.IsGlobalForwardODESol (ethanolField a b f) Ω x₀ x) :
    ∀ t ≥ 0, x t 0 = x₀ 0 * Real.exp (-a * t) := fun t ht ↦
  ethanol_first_coord_eq_mul_exp_local (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Boundary inwardness of `ethanolField a b f` on `ODE.nonnegOrthant (Fin 3)` for `0 ≤ a`,
`0 ≤ b`, and `f 0 = 0`. -/
theorem ethanolField_inward (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : f 0 = 0)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ODE.nonnegOrthant (Fin 3)) (i : Fin 3)
    (hyi : y i = 0) : 0 ≤ ethanolField a b f y i := by
  rw [ODE.mem_nonnegOrthant_iff] at hy
  fin_cases i
  · change y 0 = 0 at hyi; change 0 ≤ ethanolField a b f y 0
    rw [ethanolField_apply_zero, hyi, mul_zero]
  · change y 1 = 0 at hyi; change 0 ≤ ethanolField a b f y 1
    rw [ethanolField_apply_one, hyi, mul_zero, sub_zero]
    exact add_nonneg (mul_nonneg hb (hy 2)) (mul_nonneg ha (hy 0))
  · change y 2 = 0 at hyi; change 0 ≤ ethanolField a b f y 2
    rw [ethanolField_apply_two, hyi, mul_zero, sub_zero, hf0, sub_zero]
    exact mul_nonneg hb (hy 1)

end FirstCoordAndInwardness

/-! ## Positive Invariance, Monotonicity, Boundedness, and Global Well-Posedness -/

section Lemma1AndWellPosedness

variable {a b T : ℝ} {f : ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
  {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Local left-linear-bound positive invariance (local form)**: for `0 ≤ a`, `0 ≤ b`, and any
rate `f : ℝ → ℝ` admitting a local one-sided linear bound `f c ≤ K * (-c)` on some left
neighborhood `(-δ, 0)` of `0` (`δ > 0`), every local forward solution of `ethanolField a b f`
starting in `ODE.nonnegOrthant (Fin 3)` remains in `ODE.nonnegOrthant (Fin 3)` on `[0, T]`. -/
theorem ethanolField_mem_nonnegOrthant_local_of_local_left_linear_bound
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf_bd : ∃ δ > 0, ∃ K : ℝ, ∀ c ∈ Set.Ioo (-δ) 0, f c ≤ K * (-c))
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hx : ODE.IsLocalForwardODESol (ethanolField a b f) Ω x₀ T x) :
    ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 3) := by
  obtain ⟨δ, hδ_pos, K, hK⟩ := hf_bd
  set M : ℝ := max K 0
  have hM_nn : 0 ≤ M := le_max_right K 0
  have hA_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ x t 0 := fun t ht ↦ by
    rw [ethanol_first_coord_eq_mul_exp_local hx t ht]
    exact mul_nonneg (ODE.mem_nonnegOrthant_iff.mp hx₀ 0) (Real.exp_pos _).le
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t ∈ Set.Icc 0 T | x t ∉ ODE.nonnegOrthant (Fin 3)}
  have hS_ne : S.Nonempty := hnot
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  set t₀ : ℝ := sInf S
  have ht₀_ge : 0 ≤ t₀ := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have ht₀_le : t₀ ≤ T := by
    obtain ⟨t₁, ht₁⟩ := hS_ne
    exact (csInf_le hS_bdd ht₁).trans ht₁.1.2
  have ht₀_mem : t₀ ∈ Set.Icc 0 T := ⟨ht₀_ge, ht₀_le⟩
  have hxt₀ : x t₀ ∈ ODE.nonnegOrthant (Fin 3) := by
    rcases eq_or_lt_of_le ht₀_ge with ht₀_zero | ht₀_pos
    · rw [← ht₀_zero, hx.apply_zero]; exact hx₀
    · rw [ODE.mem_nonnegOrthant_iff]; intro i
      by_contra hneg; push Not at hneg
      have hcont := ((EuclideanSpace.proj i).continuous.comp_continuousOn hx.continuousOn)
        t₀ ht₀_mem
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp hcont (-x t₀ i) (by linarith)
      let t₁ : ℝ := max 0 (t₀ - r / 2)
      have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
      have ht₁_mem : t₁ ∈ Set.Icc 0 T := ⟨le_max_left _ _, ht₁_lt.le.trans ht₀_le⟩
      have ht₁_nn : 0 ≤ x t₁ i := by
        have ht₁_not : t₁ ∉ S := fun hs ↦ not_le_of_gt ht₁_lt (csInf_le hS_bdd hs)
        have ht₁_orth : x t₁ ∈ ODE.nonnegOrthant (Fin 3) := by
          by_contra h; exact ht₁_not ⟨ht₁_mem, h⟩
        exact ODE.mem_nonnegOrthant_iff.mp ht₁_orth i
      have hdist : dist t₁ t₀ < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
        linarith [le_max_right (0 : ℝ) (t₀ - r / 2)]
      have hclose := hr ht₁_mem hdist
      rw [Real.dist_eq] at hclose
      change |x t₁ i - x t₀ i| < -(x t₀ i) at hclose
      linarith [(abs_lt.mp hclose).2]
  have ht₀_lt : t₀ < T := by
    refine lt_of_le_of_ne ht₀_le fun heq ↦ ?_
    obtain ⟨t₁, ht₁⟩ := hS_ne
    have ht₁_eq : t₁ = t₀ := le_antisymm (heq ▸ ht₁.1.2) (csInf_le hS_bdd ht₁)
    exact ht₁.2 (ht₁_eq ▸ hxt₀)
  have hcont2 := ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn)
    t₀ ht₀_mem
  have hxt₀2_pos : 0 < x t₀ 2 + δ := by
    linarith [ODE.mem_nonnegOrthant_iff.mp hxt₀ 2, hδ_pos]
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp hcont2 (x t₀ 2 + δ) hxt₀2_pos
  let η : ℝ := min (r / 2) (T - t₀)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_le : t₀ + η ≤ T := by linarith [min_le_right (r / 2) (T - t₀)]
  have hsub : Set.Icc t₀ (t₀ + η) ⊆ Set.Icc 0 T := fun _ ht ↦ ⟨ht₀_ge.trans ht.1, ht.2.trans hη_le⟩
  have hC_gt : ∀ t ∈ Set.Icc t₀ (t₀ + η), -δ < x t 2 := fun t ht ↦ by
    have hdist : dist t t₀ < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_left (r / 2) (T - t₀)]
    have hclose := hr (hsub ht) hdist
    rw [Real.dist_eq] at hclose
    change |x t 2 - x t₀ 2| < x t₀ 2 + δ at hclose
    linarith [(abs_lt.mp hclose).1]
  let E : ℝ → ℝ := fun t ↦ (min (x t 1) 0) ^ 2 + (min (x t 2) 0) ^ 2
  let E' : ℝ → ℝ := fun t ↦
    2 * min (x t 1) 0 * (b * x t 2 - b * x t 1 + a * x t 0) +
      2 * min (x t 2) 0 * (b * x t 1 - b * x t 2 - f (x t 2))
  have hEd : ∀ t ∈ Set.Icc t₀ (t₀ + η), HasDerivWithinAt E (E' t) (Set.Icc t₀ (t₀ + η)) t :=
    fun t ht ↦ by
      have hd := (hx.hasDerivWithinAt (hsub ht)).mono hsub
      have h1 : HasDerivWithinAt (fun s ↦ x s 1) (b * x t 2 - b * x t 1 + a * x t 0)
          (Set.Icc t₀ (t₀ + η)) t := by
        simpa only [ethanolField_apply_one] using hasDerivWithinAt_coord hd 1
      have h2 : HasDerivWithinAt (fun s ↦ x s 2) (b * x t 1 - b * x t 2 - f (x t 2))
          (Set.Icc t₀ (t₀ + η)) t := by
        simpa only [ethanolField_apply_two] using hasDerivWithinAt_coord hd 2
      exact ((hasDerivAt_sq_min_zero (x t 1)).comp_hasDerivWithinAt t h1).add
        ((hasDerivAt_sq_min_zero (x t 2)).comp_hasDerivWithinAt t h2)
  have hmin_o : ∀ u : ℝ, min u 0 * (u - min u 0) = 0 := fun u ↦
    (le_total u 0).elim (fun h ↦ by rw [min_eq_left h, sub_self, mul_zero])
      (fun h ↦ by rw [min_eq_right h, zero_mul])
  have hEd_le : ∀ t ∈ Set.Icc t₀ (t₀ + η), E' t ≤ 2 * M * E t := fun t ht ↦ by
    set B := x t 1; set C := x t 2; set Bm := min B 0; set Cm := min C 0
    have hmix_le : Bm * (C - B) + Cm * (B - C) ≤ -(Bm - Cm) ^ 2 := by
      have hid : Bm * (C - B) + Cm * (B - C) = -(Bm - Cm) ^ 2 + Bm * (C - Cm) + Cm * (B - Bm) -
          Bm * (B - Bm) - Cm * (C - Cm) := by ring
      nlinarith [hmin_o B, hmin_o C,
        mul_nonpos_of_nonpos_of_nonneg (min_le_right B 0) (sub_nonneg.mpr (min_le_left C 0)),
        mul_nonpos_of_nonpos_of_nonneg (min_le_right C 0) (sub_nonneg.mpr (min_le_left B 0))]
    have hCf : -Cm * f C ≤ M * Cm ^ 2 := by
      rcases lt_or_ge C 0 with hlt | hge
      · have hfc : f C ≤ M * (-C) := (hK C ⟨hC_gt t ht, hlt⟩).trans
          (mul_le_mul_of_nonneg_right (le_max_left K 0) (by linarith))
        have hCm : Cm = C := min_eq_left hlt.le
        rw [hCm]
        nlinarith
      · have hCm : Cm = 0 := min_eq_right hge
        simp [hCm]
    have hAterm :=
      mul_nonpos_of_nonpos_of_nonneg (min_le_right B 0) (mul_nonneg ha (hA_nn t (hsub ht)))
    have hsplit : E' t =
        2 * b * (Bm * (C - B) + Cm * (B - C)) + 2 * (Bm * (a * x t 0)) + 2 * (-Cm * f C) := by
      dsimp only [E']; ring
    dsimp only [E]
    nlinarith [sq_nonneg (Bm - Cm), sq_nonneg Bm, mul_le_mul_of_nonneg_left hmix_le hb]
  let Ψ : ℝ → ℝ := fun t ↦ Real.exp (-2 * M * t) * E t
  have hΨd : ∀ t ∈ Set.Icc t₀ (t₀ + η),
      HasDerivWithinAt Ψ (Real.exp (-2 * M * t) * (E' t - 2 * M * E t))
        (Set.Icc t₀ (t₀ + η)) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * M * s))
        (Real.exp (-2 * M * t) * (-2 * M)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-2 * M)).exp
    exact (hexp.hasDerivWithinAt.mul (hEd t ht)).congr_deriv (by ring)
  have hΨ_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ (t₀ + η))
    (fun _ ht ↦ (hΨd _ ht).continuousWithinAt)
    (fun _ ht ↦ (hΨd _ (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hEd_le t (interior_subset ht))))
  have hE0 : E t₀ = 0 := by
    dsimp only [E]
    rw [min_eq_right (ODE.mem_nonnegOrthant_iff.mp hxt₀ 1),
      min_eq_right (ODE.mem_nonnegOrthant_iff.mp hxt₀ 2)]; norm_num
  have hmem_win : ∀ t ∈ Set.Icc t₀ (t₀ + η), x t ∈ ODE.nonnegOrthant (Fin 3) := fun t ht ↦ by
    have hΨt : Ψ t ≤ 0 := by
      have hle := hΨ_anti ⟨le_rfl, by linarith⟩ ht ht.1
      simpa only [Ψ, hE0, mul_zero] using hle
    have hEt_le : E t ≤ 0 := nonpos_of_mul_nonpos_right hΨt (Real.exp_pos _)
    have h1sq : (min (x t 1) 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (min (x t 1) 0), sq_nonneg (min (x t 2) 0)]
    have h2sq : (min (x t 2) 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (min (x t 1) 0), sq_nonneg (min (x t 2) 0)]
    intro i; fin_cases i
    · exact hA_nn t (hsub ht)
    · exact min_eq_right_iff.mp (sq_eq_zero_iff.mp h1sq)
    · exact min_eq_right_iff.mp (sq_eq_zero_iff.mp h2sq)
  have hlb : t₀ + η ≤ t₀ := le_csInf hS_ne fun s hs ↦ by
    by_contra hlt; push Not at hlt
    exact hs.2 (hmem_win s ⟨csInf_le hS_bdd hs, hlt.le⟩)
  linarith

/-- Positive invariance of `ODE.nonnegOrthant (Fin 3)` for `ethanolField a b f` when `0 ≤ a`,
`0 ≤ b`, and `f` satisfies a local left-linear upper bound `f c ≤ K * (-c)` on `(-δ, 0)`. -/
theorem isPositivelyInvariant_ethanolField_of_local_left_linear_bound
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf_bd : ∃ δ > 0, ∃ K : ℝ, ∀ c ∈ Set.Ioo (-δ) 0, f c ≤ K * (-c)) :
    ODE.IsPositivelyInvariant (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) :=
  fun _ hx hx0 t ht ↦ ethanolField_mem_nonnegOrthant_local_of_local_left_linear_bound ha hb hf_bd
    hx0 (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Forward invariance of `ODE.nonnegOrthant (Fin 3)` for `ethanolField a b f` when `0 ≤ a`,
`0 ≤ b`, and `f` satisfies a local left-linear upper bound `f c ≤ K * (-c)` on `(-δ, 0)`. -/
theorem isForwardInvariant_ethanolField_of_local_left_linear_bound
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf_bd : ∃ δ > 0, ∃ K : ℝ, ∀ c ∈ Set.Ioo (-δ) 0, f c ≤ K * (-c)) :
    ODE.IsForwardInvariant (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) :=
  fun _ hx₀ _ hx t ht ↦ ethanolField_mem_nonnegOrthant_local_of_local_left_linear_bound ha hb hf_bd
    hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Any function with `f 0 = 0` and a left derivative `f'` at `0` satisfies a local left-linear
upper bound `f c ≤ (1 - f') * (-c)` on some `(-δ, 0)`. -/
private lemma exists_local_left_linear_bound_of_hasDerivWithinAt_zero {f' : ℝ}
    (hf0 : f 0 = 0) (hdf : HasDerivWithinAt f f' (Set.Iic 0) 0) :
    ∃ δ > 0, ∃ K : ℝ, ∀ c ∈ Set.Ioo (-δ) 0, f c ≤ K * (-c) := by
  have htend := hasDerivWithinAt_iff_tendsto.mp hdf
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend 1 zero_lt_one
  refine ⟨δ, hδ_pos, 1 - f', fun c hc ↦ ?_⟩
  have hdist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hc.2]; linarith [hc.1]
  have hbound := hδ hc.2.le hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), sub_zero, hf0, sub_zero,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hc.2, smul_eq_mul] at hbound
  have hneg : 0 < -c := neg_pos.mpr hc.2
  have habs : |f c - c * f'| < -c := by
    have hmul := mul_lt_mul_of_pos_left hbound hneg
    rwa [← mul_assoc, mul_inv_cancel₀ hneg.ne', one_mul, mul_one] at hmul
  linarith [(abs_lt.mp habs).2]

/-- Positive invariance of `ODE.nonnegOrthant (Fin 3)` for `ethanolField a b f` when `0 ≤ a`,
`0 ≤ b`, `f 0 = 0`, and `f` has a left derivative at `0`. -/
theorem isPositivelyInvariant_ethanolField_of_hasDerivWithinAt_zero {f' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : f 0 = 0) (hdf : HasDerivWithinAt f f' (Set.Iic 0) 0) :
    ODE.IsPositivelyInvariant (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) :=
  isPositivelyInvariant_ethanolField_of_local_left_linear_bound ha hb
    (exists_local_left_linear_bound_of_hasDerivWithinAt_zero hf0 hdf)

/-- Forward invariance of `ODE.nonnegOrthant (Fin 3)` for `ethanolField a b f` when `0 ≤ a`,
`0 ≤ b`, `f 0 = 0`, and `f` has a left derivative at `0`. -/
theorem isForwardInvariant_ethanolField_of_hasDerivWithinAt_zero {f' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : f 0 = 0) (hdf : HasDerivWithinAt f f' (Set.Iic 0) 0) :
    ODE.IsForwardInvariant (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) :=
  isForwardInvariant_ethanolField_of_local_left_linear_bound ha hb
    (exists_local_left_linear_bound_of_hasDerivWithinAt_zero hf0 hdf)

/-- Positive invariance of `ODE.nonnegOrthant (Fin 3)` for `ethanolField a b f` when `0 ≤ a`,
`0 ≤ b`, `f 0 = 0`, and `HasDerivAt f f' 0`. -/
theorem isPositivelyInvariant_ethanolField_of_hasDerivAt_zero {f' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : f 0 = 0) (hdf : HasDerivAt f f' 0) :
    ODE.IsPositivelyInvariant (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) :=
  isPositivelyInvariant_ethanolField_of_hasDerivWithinAt_zero ha hb hf0 hdf.hasDerivWithinAt

/-- Forward invariance of `ODE.nonnegOrthant (Fin 3)` for `ethanolField a b f` when `0 ≤ a`,
`0 ≤ b`, `f 0 = 0`, and `HasDerivAt f f' 0`. -/
theorem isForwardInvariant_ethanolField_of_hasDerivAt_zero {f' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : f 0 = 0) (hdf : HasDerivAt f f' 0) :
    ODE.IsForwardInvariant (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) :=
  isForwardInvariant_ethanolField_of_hasDerivWithinAt_zero ha hb hf0 hdf.hasDerivWithinAt

/-- Any function vanishing at `0` that is locally Lipschitz on a neighborhood `s ∈ 𝓝 0` satisfies a
local left-linear upper bound near `0`. -/
private lemma exists_local_left_linear_bound_of_locallyLipschitzOn_nhds {s : Set ℝ}
    (hf0 : f 0 = 0) (hs : s ∈ 𝓝 (0 : ℝ)) (hf_lip : LocallyLipschitzOn s f) :
    ∃ δ > 0, ∃ K : ℝ, ∀ c ∈ Set.Ioo (-δ) 0, f c ≤ K * (-c) := by
  obtain ⟨K, u, hu, hK⟩ := hf_lip (mem_of_mem_nhds hs)
  rw [nhdsWithin_eq_nhds.mpr hs] at hu
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨δ, hδ_pos, (K : ℝ), fun c hc ↦ ?_⟩
  have hc_ball : c ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hc.2]; linarith [hc.1]
  have hle := hK.dist_le_mul c (hball hc_ball) 0 (hball (Metric.mem_ball_self hδ_pos))
  rw [hf0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_neg hc.2] at hle
  exact (le_abs_self (f c)).trans hle

/-- Local invariance of `ODE.nonnegOrthant (Fin 3)` for `ethanolField a b f` when `0 ≤ a`, `0 ≤ b`,
`f 0 = 0`, and `f` is locally Lipschitz on a neighborhood `s ∈ 𝓝 (0 : ℝ)`. -/
theorem ethanolField_mem_nonnegOrthant_local_of_locallyLipschitzOn_nhds {s : Set ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : f 0 = 0) (hs : s ∈ 𝓝 (0 : ℝ))
    (hf_lip : LocallyLipschitzOn s f) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hx : ODE.IsLocalForwardODESol (ethanolField a b f) Ω x₀ T x) :
    ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 3) :=
  ethanolField_mem_nonnegOrthant_local_of_local_left_linear_bound ha hb
    (exists_local_left_linear_bound_of_locallyLipschitzOn_nhds hf0 hs hf_lip) hx₀ hx

/-- Positive invariance of `ODE.nonnegOrthant (Fin 3)` for `ethanolField a b f` when `0 ≤ a`,
`0 ≤ b`, `f 0 = 0`, and `f` is locally Lipschitz on a neighborhood `s ∈ 𝓝 (0 : ℝ)`. -/
theorem isPositivelyInvariant_ethanolField_of_locallyLipschitzOn_nhds {s : Set ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : f 0 = 0) (hs : s ∈ 𝓝 (0 : ℝ))
    (hf_lip : LocallyLipschitzOn s f) :
    ODE.IsPositivelyInvariant (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) :=
  isPositivelyInvariant_ethanolField_of_local_left_linear_bound ha hb
    (exists_local_left_linear_bound_of_locallyLipschitzOn_nhds hf0 hs hf_lip)

/-- Forward invariance of `ODE.nonnegOrthant (Fin 3)` for `ethanolField a b f` when `0 ≤ a`,
`0 ≤ b`, `f 0 = 0`, and `f` is locally Lipschitz on a neighborhood `s ∈ 𝓝 (0 : ℝ)`. -/
theorem isForwardInvariant_ethanolField_of_locallyLipschitzOn_nhds {s : Set ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : f 0 = 0) (hs : s ∈ 𝓝 (0 : ℝ))
    (hf_lip : LocallyLipschitzOn s f) :
    ODE.IsForwardInvariant (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) :=
  isForwardInvariant_ethanolField_of_local_left_linear_bound ha hb
    (exists_local_left_linear_bound_of_locallyLipschitzOn_nhds hf0 hs hf_lip)

/-- **Negative-part energy invariance (local form)**: for `0 ≤ a`, `0 ≤ b`, and `∀ c < 0, f c ≤ 0`,
any local forward solution starting in `ODE.nonnegOrthant (Fin 3)` remains there. -/
theorem ethanolField_mem_nonnegOrthant_local_of_nonpos_neg
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hfneg : ∀ c < 0, f c ≤ 0)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hx : ODE.IsLocalForwardODESol (ethanolField a b f) Ω x₀ T x) :
    ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 3) :=
  ethanolField_mem_nonnegOrthant_local_of_local_left_linear_bound ha hb
    ⟨1, zero_lt_one, 0, fun c hc ↦ by simpa only [zero_mul] using hfneg c hc.2⟩ hx₀ hx

/-- Positive invariance of `ODE.nonnegOrthant (Fin 3)` when `0 ≤ a`, `0 ≤ b`, and
`∀ c < 0, f c ≤ 0`. -/
theorem isPositivelyInvariant_ethanolField_of_nonpos_neg
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hfneg : ∀ c < 0, f c ≤ 0) :
    ODE.IsPositivelyInvariant (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) :=
  isPositivelyInvariant_ethanolField_of_local_left_linear_bound ha hb
    ⟨1, zero_lt_one, 0, fun c hc ↦ by simpa only [zero_mul] using hfneg c hc.2⟩

/-- Forward invariance of `ODE.nonnegOrthant (Fin 3)` when `0 ≤ a`, `0 ≤ b`, and
`∀ c < 0, f c ≤ 0`. -/
theorem isForwardInvariant_ethanolField_of_nonpos_neg
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hfneg : ∀ c < 0, f c ≤ 0) :
    ODE.IsForwardInvariant (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) :=
  isForwardInvariant_ethanolField_of_local_left_linear_bound ha hb
    ⟨1, zero_lt_one, 0, fun c hc ↦ by simpa only [zero_mul] using hfneg c hc.2⟩

/-- Positive invariance of `ODE.nonnegOrthant (Fin 3)` for the zero-extended vector field
`ethanolField a b (zeroExtRate f)` whenever `0 ≤ a`, `0 ≤ b`, and `f 0 = 0` (without any
Lipschitz or differentiability hypothesis). -/
theorem isPositivelyInvariant_ethanolField_zeroExtRate
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : f 0 = 0) :
    ODE.IsPositivelyInvariant (ethanolField a b (zeroExtRate f)) (ODE.nonnegOrthant (Fin 3)) :=
  isPositivelyInvariant_ethanolField_of_nonpos_neg ha hb fun _ hc ↦
    (zeroExtRate_of_nonpos hf0 hc.le).le

/-- Forward invariance of `ODE.nonnegOrthant (Fin 3)` for the zero-extended vector field
`ethanolField a b (zeroExtRate f)` whenever `0 ≤ a`, `0 ≤ b`, and `f 0 = 0` (without any
Lipschitz or differentiability hypothesis). -/
theorem isForwardInvariant_ethanolField_zeroExtRate
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : f 0 = 0) :
    ODE.IsForwardInvariant (ethanolField a b (zeroExtRate f)) (ODE.nonnegOrthant (Fin 3)) :=
  isForwardInvariant_ethanolField_of_nonpos_neg ha hb fun _ hc ↦
    (zeroExtRate_of_nonpos hf0 hc.le).le

/-- Positive invariance of `ODE.nonnegOrthant (Fin 3)` for the Michaelis–Menten ethanol vector
field `wackerEthanolField a b c d` whenever `0 ≤ a`, `0 ≤ b`, and `d ≠ 0`. -/
theorem isPositivelyInvariant_wackerEthanolField {c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : d ≠ 0) :
    ODE.IsPositivelyInvariant (wackerEthanolField a b c d) (ODE.nonnegOrthant (Fin 3)) :=
  isPositivelyInvariant_ethanolField_of_hasDerivAt_zero ha hb (michaelisMentenRate_zero c d)
    (hasDerivAt_michaelisMentenRate_zero hd)

/-- Forward invariance of `ODE.nonnegOrthant (Fin 3)` for the Michaelis–Menten ethanol vector
field `wackerEthanolField a b c d` whenever `0 ≤ a`, `0 ≤ b`, and `d ≠ 0`. -/
theorem isForwardInvariant_wackerEthanolField {c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : d ≠ 0) :
    ODE.IsForwardInvariant (wackerEthanolField a b c d) (ODE.nonnegOrthant (Fin 3)) :=
  isForwardInvariant_ethanolField_of_hasDerivAt_zero ha hb (michaelisMentenRate_zero c d)
    (hasDerivAt_michaelisMentenRate_zero hd)

/-- Total-ethanol derivative `(d/dt)(A + B + C) = -f(C)` along a global forward solution. -/
theorem hasDerivWithinAt_totalEthanol_ethanolSol
    (hx : ODE.IsGlobalForwardODESol (ethanolField a b f) Ω x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (totalEthanol ∘ x) (-f (x t 2)) (Set.Ici 0) t :=
  hasDerivWithinAt_totalEthanol_of_field (hx.hasDerivWithinAt ht)

/-- Monotonicity of gastrointestinal ethanol: `t ↦ x t 0` is nonincreasing on `[0, ∞)` along any
global forward solution in `ODE.nonnegOrthant (Fin 3)` when `0 ≤ a`. -/
theorem antitoneOn_first_coord_ethanolSol (ha : 0 ≤ a)
    (hx : ODE.IsGlobalForwardODESol (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) x₀ x) :
    AntitoneOn (fun t ↦ x t 0) (Set.Ici 0) := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ x s 0) (-a * x t 0) (Set.Ici 0) t :=
    fun _ ht ↦ by
      simpa only [ethanolField_apply_zero] using hasDerivWithinAt_coord (hx.hasDerivWithinAt ht) 0
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun _ ht ↦ (hd _ ht).continuousWithinAt)
    (fun _ ht ↦ (hd _ (interior_subset ht)).mono interior_subset)
    (fun _ ht ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (ODE.mem_nonnegOrthant_iff.mp (hx.mem_domain (interior_subset ht)) 0))

/-- Monotonicity of total ethanol: `t ↦ totalEthanol (x t)` is nonincreasing on `[0, ∞)` along any
global forward solution in `ODE.nonnegOrthant (Fin 3)` when `IsMetabolismRate f`. -/
theorem antitoneOn_totalEthanol_ethanolSol (hf : IsMetabolismRate f)
    (hx : ODE.IsGlobalForwardODESol (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) x₀ x) :
    AntitoneOn (fun t ↦ totalEthanol (x t)) (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun _ ht ↦ (hasDerivWithinAt_totalEthanol_ethanolSol hx ht).continuousWithinAt)
    (fun _ ht ↦ (hasDerivWithinAt_totalEthanol_ethanolSol hx (interior_subset ht)).mono
      interior_subset)
    (fun _ ht ↦ neg_nonpos.mpr
      (hf.nonneg (ODE.mem_nonnegOrthant_iff.mp (hx.mem_domain (interior_subset ht)) 2)))

/-- Sublevel trapping: global forward solutions in `ODE.nonnegOrthant (Fin 3)` stay in
`ethanolSublevel (totalEthanol x₀)` when `IsMetabolismRate f`. -/
theorem ethanolSol_mem_ethanolSublevel (hf : IsMetabolismRate f)
    (hx : ODE.IsGlobalForwardODESol (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) x₀ x) :
    ∀ t ≥ 0, x t ∈ ethanolSublevel (totalEthanol x₀) := fun t ht ↦
  ⟨hx.mem_domain ht, by
    simpa only [hx.apply_zero] using antitoneOn_totalEthanol_ethanolSol hf hx le_rfl ht ht⟩

/-- Uniform norm bound: `‖x t‖ ≤ totalEthanol x₀` for all `t ≥ 0` along any global forward
solution in `ODE.nonnegOrthant (Fin 3)` when `IsMetabolismRate f`. -/
theorem ethanolSol_norm_le_totalEthanol_zero (hf : IsMetabolismRate f)
    (hx : ODE.IsGlobalForwardODESol (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) x₀ x) :
    ∀ t ≥ 0, ‖x t‖ ≤ totalEthanol x₀ := fun t ht ↦
  (norm_le_totalEthanol (hx.mem_domain ht)).trans (ethanolSol_mem_ethanolSublevel hf hx t ht).2

/-- If `f` is locally Lipschitz on `[0, ∞)`, then `zeroExtRate f` is locally Lipschitz on `ℝ`. -/
theorem locallyLipschitzOn_zeroExtRate (hf : LocallyLipschitzOn (Set.Ici 0) f) :
    LocallyLipschitzOn Set.univ (zeroExtRate f) := by
  intro c _
  let g : ℝ → ℝ := fun u ↦ max u 0
  have hle : ∀ u v : ℝ, max u 0 - max v 0 ≤ |u - v| := fun u v ↦ sub_le_iff_le_add.mpr <|
    max_le (by linarith [le_max_left v 0, le_abs_self (u - v)])
      (by linarith [le_max_right v 0, abs_nonneg (u - v)])
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, g] using
      abs_sub_le_iff.mpr ⟨hle u v, by rw [abs_sub_comm]; exact hle v u⟩
  obtain ⟨K, u, hu, hK⟩ := hf (le_max_right c 0)
  obtain ⟨v, hv_open, hv_mem, hv_sub⟩ := mem_nhdsWithin.mp hu
  refine ⟨K, g ⁻¹' v, nhdsWithin_le_nhds ((hv_open.preimage hg_lip.continuous).mem_nhds hv_mem),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have h2 : dist (g x) (g y) ≤ dist x y := by
    simpa only [NNReal.coe_one, one_mul] using hg_lip.dist_le_mul x y
  exact (hK.dist_le_mul (g x) (hv_sub ⟨hx, le_max_right x 0⟩) (g y)
    (hv_sub ⟨hy, le_max_right y 0⟩)).trans (mul_le_mul_of_nonneg_left h2 K.2)

/-- If `g : ℝ → ℝ` is locally Lipschitz on `Set.univ`, so is `ethanolField a b g`. -/
theorem locallyLipschitzOn_ethanolField (a b : ℝ) {g : ℝ → ℝ}
    (hg : LocallyLipschitzOn Set.univ g) :
    LocallyLipschitzOn Set.univ (ethanolField a b g) := by
  intro x₀ _
  obtain ⟨K, u, hu, hK⟩ := hg (mem_univ (x₀ 2)); rw [nhdsWithin_univ] at hu
  refine ⟨⟨2 * (|a| + 2 * |b| + (K : ℝ)), by positivity⟩,
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) ⁻¹' u,
    nhdsWithin_le_nhds ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt.preimage_mem_nhds
      hu), LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hgy : |g (y 2) - g (z 2)| ≤ (K : ℝ) * |y 2 - z 2| := by
    simpa only [Real.dist_eq] using hK.dist_le_mul (y 2) hy (z 2) hz
  exact norm_ethanolField_sub_le K.2 hgy

/-- If `f` is locally Lipschitz on `[0, ∞)`, then `ethanolField a b (zeroExtRate f)` is locally
Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_ethanolField_zeroExtRate (a b : ℝ)
    (hf : LocallyLipschitzOn (Set.Ici 0) f) :
    LocallyLipschitzOn Set.univ (ethanolField a b (zeroExtRate f)) :=
  locallyLipschitzOn_ethanolField a b (locallyLipschitzOn_zeroExtRate hf)

/-- **Global existence and uniqueness**: for `0 < a`, `0 < b`, an admissible rate `f`
(`IsMetabolismRate f`) locally Lipschitz on `[0, ∞)`, and `x₀ ∈ ODE.nonnegOrthant (Fin 3)`, there
exists a unique (on `[0, ∞)`) global forward solution in `ODE.nonnegOrthant (Fin 3)`. -/
theorem existsUnique_globalForwardODESol_ethanolField (ha : 0 < a) (hb : 0 < b)
    (hf : IsMetabolismRate f) (hf_lip : LocallyLipschitzOn (Set.Ici 0) f)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) x₀ x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsGlobalForwardODESol (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) x₀ y →
        EqOn y x (Set.Ici 0) := by
  let vExt := ethanolField a b (zeroExtRate f)
  have hvExt_eq : ∀ z ∈ ODE.nonnegOrthant (Fin 3), vExt z = ethanolField a b f z := fun z hz ↦ by
    ext i; fin_cases i <;> simp [vExt, zeroExtRate_of_nonneg f (ODE.mem_nonnegOrthant_iff.mp hz 2)]
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsLocalForwardODESol vExt Set.univ x₀ T x →
      ∀ t ∈ Set.Icc 0 T, x t ∈ ethanolSublevel (totalEthanol x₀) := by
    intro T _ x hx t ht
    have hx_orth := ethanolField_mem_nonnegOrthant_local_of_nonpos_neg ha.le hb.le
      (fun _ hc ↦ (zeroExtRate_of_nonpos hf.map_zero hc.le).le) hx₀ hx
    have hSd : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt (totalEthanol ∘ x) (-zeroExtRate f (x s 2)) (Set.Icc 0 T) s :=
      fun _ hs ↦ hasDerivWithinAt_totalEthanol_of_field (hx.hasDerivWithinAt hs)
    have hS_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun _ hs ↦ (hSd _ hs).continuousWithinAt)
      (fun _ hs ↦ (hSd _ (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ by
        have hs' : 0 ≤ x s 2 := ODE.mem_nonnegOrthant_iff.mp (hx_orth s (interior_subset hs)) 2
        rw [zeroExtRate_of_nonneg f hs']; exact neg_nonpos.mpr (hf.nonneg hs'))
    refine ⟨hx_orth t ht, ?_⟩
    simpa only [Function.comp_def, hx.apply_zero] using hS_anti ⟨le_rfl, hx.nonneg⟩ ht ht.1
  obtain ⟨x, hx_ext, hxK, huniq_ext⟩ :=
    ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
      (locallyLipschitzOn_ethanolField_zeroExtRate a b hf_lip)
      (isCompact_ethanolSublevel (totalEthanol x₀)) (subset_univ _) ⟨hx₀, le_rfl⟩ htrap
  refine ⟨x, ⟨hx_ext.apply_zero, fun t ht ↦ (hxK t ht).1,
    fun t ht ↦ hvExt_eq (x t) (hxK t ht).1 ▸ hx_ext.hasDerivWithinAt ht⟩,
    fun y hy ↦ huniq_ext y ⟨hy.apply_zero, fun _ _ ↦ mem_univ _, fun t ht ↦ by
      change HasDerivWithinAt y (vExt (y t)) (Set.Ici 0) t
      rw [hvExt_eq (y t) (hy.mem_domain ht)]; exact hy.hasDerivWithinAt ht⟩⟩

end Lemma1AndWellPosedness

/-! ## Reduced Blood-Liver Subsystem and Full 3D Global Asymptotic Stability -/

section Theorem1GAS

/-- Quadratic Lyapunov function `V(B, C) = (1 / 2) * B ^ 2 + (1 / 2) * C ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def bloodLiverLyapunov (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * (y 0) ^ 2 + (1 / 2) * (y 1) ^ 2

/-- Defining equality for `bloodLiverLyapunov`. -/
theorem bloodLiverLyapunov_def (y : EuclideanSpace ℝ (Fin 2)) :
    bloodLiverLyapunov y = (1 / 2) * (y 0) ^ 2 + (1 / 2) * (y 1) ^ 2 := rfl

@[simp, grind =]
theorem bloodLiverLyapunov_zero : bloodLiverLyapunov 0 = 0 := by simp [bloodLiverLyapunov]

/-- `bloodLiverLyapunov` is everywhere nonnegative. -/
theorem bloodLiverLyapunov_nonneg (y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ bloodLiverLyapunov y := by
  rw [bloodLiverLyapunov_def]; positivity

/-- Norm identity `bloodLiverLyapunov y = (1 / 2) * ‖y‖ ^ 2`. -/
theorem bloodLiverLyapunov_eq_half_norm_sq (y : EuclideanSpace ℝ (Fin 2)) :
    bloodLiverLyapunov y = (1 / 2) * ‖y‖ ^ 2 := by
  rw [bloodLiverLyapunov_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring

/-- Dissipation rate `b * (B - C) ^ 2 + C * f(C)` along `bloodLiverField b f`. -/
noncomputable def bloodLiverDissipation (b : ℝ) (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  b * (y 0 - y 1) ^ 2 + y 1 * f (y 1)

/-- Defining equality for `bloodLiverDissipation`. -/
theorem bloodLiverDissipation_def (b : ℝ) (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    bloodLiverDissipation b f y = b * (y 0 - y 1) ^ 2 + y 1 * f (y 1) := rfl

variable {a b : ℝ} {f : ℝ → ℝ}

/-- Nonnegativity of `bloodLiverDissipation b f` on `ODE.nonnegOrthant (Fin 2)` when `0 ≤ b` and
`IsMetabolismRate f`. -/
theorem bloodLiverDissipation_nonneg {y : EuclideanSpace ℝ (Fin 2)}
    (hb : 0 ≤ b) (hf : IsMetabolismRate f) (hy : y ∈ ODE.nonnegOrthant (Fin 2)) :
    0 ≤ bloodLiverDissipation b f y :=
  add_nonneg (mul_nonneg hb (sq_nonneg _))
    (mul_nonneg (ODE.mem_nonnegOrthant_iff.mp hy 1) (hf.nonneg (ODE.mem_nonnegOrthant_iff.mp hy 1)))

/-- Strict vanishing on `ODE.nonnegOrthant (Fin 2)`: for `0 < b` and `IsMetabolismRate f`,
`bloodLiverDissipation b f y = 0 ↔ y = 0`. -/
theorem bloodLiverDissipation_eq_zero_iff {y : EuclideanSpace ℝ (Fin 2)}
    (hb : 0 < b) (hf : IsMetabolismRate f) (hy : y ∈ ODE.nonnegOrthant (Fin 2)) :
    bloodLiverDissipation b f y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, bloodLiverDissipation_def, hf.map_zero]⟩
  have hy1 : 0 ≤ y 1 := ODE.mem_nonnegOrthant_iff.mp hy 1
  rw [bloodLiverDissipation_def, add_eq_zero_iff_of_nonneg (mul_nonneg hb.le (sq_nonneg _))
    (mul_nonneg hy1 (hf.nonneg hy1))] at h
  have hdiff : y 0 - y 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h.1).resolve_left hb.ne')
  have hy1_z : y 1 = 0 := (mul_eq_zero.mp h.2).elim id (hf.eq_zero_iff hy1).mp
  have hy0_z : y 0 = 0 := by linarith
  ext i; fin_cases i <;> simp [hy0_z, hy1_z]

/-- Exact Lyapunov derivative `(d/dt)(bloodLiverLyapunov ∘ y)(t) = -bloodLiverDissipation b f (y t)`
along any global forward solution of `bloodLiverField b f`. -/
theorem hasDerivWithinAt_bloodLiverLyapunov {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {y₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : ODE.IsGlobalForwardODESol (bloodLiverField b f) Ω y₀ y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (bloodLiverLyapunov ∘ y) (-bloodLiverDissipation b f (y t))
      (Set.Ici 0) t := by
  have h0 : HasDerivWithinAt (fun s ↦ y s 0) (b * y t 1 - b * y t 0) (Set.Ici 0) t := by
    simpa only [bloodLiverField_apply_zero] using hasDerivWithinAt_coord (hy.hasDerivWithinAt ht) 0
  have h1 : HasDerivWithinAt (fun s ↦ y s 1) (b * y t 0 - b * y t 1 - f (y t 1))
      (Set.Ici 0) t := by
    simpa only [bloodLiverField_apply_one] using hasDerivWithinAt_coord (hy.hasDerivWithinAt ht) 1
  rw [show (bloodLiverLyapunov ∘ y) = fun s ↦ (1 / 2) * (y s 0) ^ 2 + (1 / 2) * (y s 1) ^ 2 from
    funext fun s ↦ bloodLiverLyapunov_def (y s)]
  refine (((h0.pow 2).const_mul (1 / 2)).add ((h1.pow 2).const_mul (1 / 2))).congr_deriv ?_
  rw [bloodLiverDissipation_def]; ring

private lemma continuousOn_bloodLiverDissipation (b : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (bloodLiverDissipation b f) (ODE.nonnegOrthant (Fin 2)) := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  exact (continuousOn_const.mul ((h0.continuousOn.sub h1.continuousOn).pow 2)).add
    (h1.continuousOn.mul (hf.comp h1.continuousOn fun _ hy ↦ ODE.mem_nonnegOrthant_iff.mp hy 1))

private lemma antitoneOn_bloodLiverLyapunov {y₀ : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hb : 0 ≤ b) (hf : IsMetabolismRate f)
    (hy : ODE.IsGlobalForwardODESol (bloodLiverField b f) (ODE.nonnegOrthant (Fin 2)) y₀ y) :
    AntitoneOn (bloodLiverLyapunov ∘ y) (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun _ ht ↦ (hasDerivWithinAt_bloodLiverLyapunov hy ht).continuousWithinAt)
    (fun _ ht ↦ (hasDerivWithinAt_bloodLiverLyapunov hy (interior_subset ht)).mono interior_subset)
    (fun _ ht ↦ neg_nonpos.mpr
      (bloodLiverDissipation_nonneg hb hf (hy.mem_domain (interior_subset ht))))

/-- Lyapunov stability of `(0, 0)` on `ODE.nonnegOrthant (Fin 2)` for `bloodLiverField b f`. -/
theorem bloodLiverField_isLyapunovStableOn (hb : 0 ≤ b) (hf : IsMetabolismRate f) :
    ODE.IsLyapunovStableOn (bloodLiverField b f) (ODE.nonnegOrthant (Fin 2)) 0 := by
  intro ε hε
  refine ⟨ε, hε, fun y₀ _ hy₀_dist y hy t ht ↦ ?_⟩
  have hle : bloodLiverLyapunov (y t) ≤ bloodLiverLyapunov y₀ := by
    simpa only [Function.comp_def, hy.apply_zero] using
      antitoneOn_bloodLiverLyapunov hb hf hy le_rfl ht ht
  rw [bloodLiverLyapunov_eq_half_norm_sq, bloodLiverLyapunov_eq_half_norm_sq] at hle
  have hnorm_le : ‖y t‖ ≤ ‖y₀‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  simpa only [dist_zero_right] using
    hnorm_le.trans_lt (by simpa only [dist_zero_right] using hy₀_dist)

/-- Global convergence `y t → 0` for `bloodLiverField b f` in `ODE.nonnegOrthant (Fin 2)`. -/
theorem bloodLiverField_tendsto_zero (hb : 0 < b) (hf : IsMetabolismRate f)
    {y₀ : EuclideanSpace ℝ (Fin 2)} (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin 2))
    {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : ODE.IsGlobalForwardODESol (bloodLiverField b f) (ODE.nonnegOrthant (Fin 2)) y₀ y) :
    Tendsto y atTop (𝓝 0) := by
  have hV_cont : Continuous bloodLiverLyapunov := by
    rw [show bloodLiverLyapunov = fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 from
      funext bloodLiverLyapunov_eq_half_norm_sq]
    exact continuous_const.mul (continuous_norm.pow 2)
  let K := {z : EuclideanSpace ℝ (Fin 2) |
    z ∈ ODE.nonnegOrthant (Fin 2) ∧ bloodLiverLyapunov z ≤ bloodLiverLyapunov y₀}
  have hK_comp : IsCompact K := isCompact_of_isClosed_isBounded
    ((ODE.isClosed_nonnegOrthant (Fin 2)).inter (isClosed_le hV_cont continuous_const))
    (isBounded_iff_forall_norm_le.mpr ⟨‖y₀‖, fun z hz ↦ by
      have hle := hz.2
      rw [bloodLiverLyapunov_eq_half_norm_sq, bloodLiverLyapunov_eq_half_norm_sq] at hle
      exact (sq_le_sq₀ (norm_nonneg z) (norm_nonneg y₀)).mp (by linarith)⟩)
  exact tendsto_zero_of_compact_lyapunov (K := K) (V := bloodLiverLyapunov)
    (D := bloodLiverDissipation b f) (V' := fun t ↦ -bloodLiverDissipation b f (y t))
    hK_comp hV_cont.continuousOn bloodLiverLyapunov_zero
    (fun z _ ↦ (bloodLiverLyapunov_eq_half_norm_sq z).ge)
    ((continuousOn_bloodLiverDissipation b hf.continuousOn).mono fun _ hz ↦ hz.1)
    (fun _ hz ↦ bloodLiverDissipation_nonneg hb.le hf hz.1)
    (fun z hz hz0 ↦ (bloodLiverDissipation_nonneg hb.le hf hz.1).lt_of_ne' fun h0 ↦
      hz0 ((bloodLiverDissipation_eq_zero_iff hb hf hz.1).mp h0))
    (hy.apply_zero.symm ▸ ⟨hy₀, le_rfl⟩)
    (fun _ ht ↦ ⟨hy.mem_domain ht.le, by
      simpa only [Function.comp_def, hy.apply_zero] using
        antitoneOn_bloodLiverLyapunov hb.le hf hy le_rfl ht.le ht.le⟩)
    (fun _ ht ↦ hasDerivWithinAt_bloodLiverLyapunov hy ht) (fun _ _ ↦ le_rfl)

/-- Asymptotic stability of `(0, 0)` on `ODE.nonnegOrthant (Fin 2)` for `bloodLiverField b f`. -/
theorem bloodLiverField_isAsympStableOn (hb : 0 < b) (hf : IsMetabolismRate f) :
    ODE.IsAsympStableOn (bloodLiverField b f) (ODE.nonnegOrthant (Fin 2)) 0 :=
  ⟨bloodLiverField_isLyapunovStableOn hb.le hf, 1, zero_lt_one,
    fun _ hy₀ _ _ hy ↦ bloodLiverField_tendsto_zero hb hf hy₀ hy⟩

/-- Lyapunov stability of `(0, 0, 0)` on `ODE.nonnegOrthant (Fin 3)` for `ethanolField a b f`. -/
theorem ethanolField_isLyapunovStableOn (hf : IsMetabolismRate f) :
    ODE.IsLyapunovStableOn (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) 0 := by
  intro ε hε
  refine ⟨ε / 3, by positivity, fun x₀ hx₀ hx₀_dist x hx t ht ↦ ?_⟩
  have h1 := ethanolSol_norm_le_totalEthanol_zero hf hx t ht
  have h2 := abs_totalEthanol_le_three_mul_norm x₀
  rw [abs_of_nonneg (totalEthanol_nonneg hx₀)] at h2
  have h3 : ‖x₀‖ < ε / 3 := by simpa only [dist_zero_right] using hx₀_dist
  rw [dist_zero_right]; linarith

/-- Global convergence `x t → 0` for `ethanolField a b f` in `ODE.nonnegOrthant (Fin 3)`. -/
theorem ethanolField_tendsto_zero (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) x₀ x) :
    Tendsto x atTop (𝓝 0) := by
  let S₀ : ℝ := totalEthanol x₀
  let proj2 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun z ↦ state2 (z 1) (z 2)
  have hproj : ∀ i : Fin 3, Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  have hproj2_mem : ∀ z ∈ ethanolSublevel S₀, proj2 z ∈ ODE.nonnegOrthant (Fin 2) := fun _ hz ↦
    mem_nonnegOrthant_state2_iff.mpr
      ⟨ODE.mem_nonnegOrthant_iff.mp hz.1 1, ODE.mem_nonnegOrthant_iff.mp hz.1 2⟩
  let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ bloodLiverLyapunov (proj2 z) + (S₀ + 1) * z 0
  let D : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ bloodLiverDissipation b f (proj2 z) + a * z 0
  let V' : ℝ → ℝ := fun t ↦
    -bloodLiverDissipation b f (proj2 (x t)) - a * x t 0 * (S₀ + 1 - x t 1)
  have hV_cont : Continuous V :=
    ((continuous_const.mul ((hproj 1).pow 2)).add (continuous_const.mul ((hproj 2).pow 2))).add
      (continuous_const.mul (hproj 0))
  have hD_cont : ContinuousOn D (ethanolSublevel S₀) :=
    ((continuousOn_bloodLiverDissipation b hf.continuousOn).comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp <|
        continuous_pi fun i ↦ by fin_cases i <;> [exact hproj 1; exact hproj 2]).continuousOn
      hproj2_mem).add (continuousOn_const.mul (hproj 0).continuousOn)
  have hV_quad : ∀ z ∈ ethanolSublevel S₀, (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ V z := fun z hz ↦ by
    have hz0 : 0 ≤ z 0 := ODE.mem_nonnegOrthant_iff.mp hz.1 0
    have hz0_le : z 0 ≤ S₀ := (coord_le_totalEthanol hz.1 0).trans hz.2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    dsimp only [V, proj2]; rw [bloodLiverLyapunov_def, state2_zero_idx, state2_one_idx]; nlinarith
  have hD_nn : ∀ z ∈ ethanolSublevel S₀, 0 ≤ D z := fun z hz ↦
    add_nonneg (bloodLiverDissipation_nonneg hb.le hf (hproj2_mem z hz))
      (mul_nonneg ha.le (ODE.mem_nonnegOrthant_iff.mp hz.1 0))
  have hD_pos : ∀ z ∈ ethanolSublevel S₀, z ≠ 0 → 0 < D z := fun z hz hz0 ↦ by
    refine (hD_nn z hz).lt_of_ne' fun h0 ↦ hz0 ?_
    have hpair := (add_eq_zero_iff_of_nonneg (bloodLiverDissipation_nonneg hb.le hf
      (hproj2_mem z hz)) (mul_nonneg ha.le (ODE.mem_nonnegOrthant_iff.mp hz.1 0))).mp h0
    have hproj0 := (bloodLiverDissipation_eq_zero_iff hb hf (hproj2_mem z hz)).mp hpair.1
    have h0z : z 0 = 0 := (mul_eq_zero.mp hpair.2).resolve_left ha.ne'
    have h1z : z 1 = 0 := by
      simpa [proj2] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hproj0
    have h2z : z 2 = 0 := by
      simpa [proj2] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hproj0
    ext i; fin_cases i <;> simp [h0z, h1z, h2z]
  refine tendsto_zero_of_compact_lyapunov (V' := V') (isCompact_ethanolSublevel S₀)
    hV_cont.continuousOn (by simp [V, proj2]) hV_quad hD_cont hD_nn hD_pos
    (hx.apply_zero.symm ▸ ⟨hx₀, le_rfl⟩)
    (fun t ht ↦ ethanolSol_mem_ethanolSublevel hf hx t ht.le) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have hd0 : HasDerivWithinAt (fun s ↦ x s 0) (-a * x t 0) (Set.Ici 0) t := by
      simpa only [ethanolField_apply_zero] using hasDerivWithinAt_coord (hx.hasDerivWithinAt ht) 0
    have hd1 : HasDerivWithinAt (fun s ↦ x s 1) (b * x t 2 - b * x t 1 + a * x t 0)
        (Set.Ici 0) t := by
      simpa only [ethanolField_apply_one] using hasDerivWithinAt_coord (hx.hasDerivWithinAt ht) 1
    have hd2 : HasDerivWithinAt (fun s ↦ x s 2) (b * x t 1 - b * x t 2 - f (x t 2))
        (Set.Ici 0) t := by
      simpa only [ethanolField_apply_two] using hasDerivWithinAt_coord (hx.hasDerivWithinAt ht) 2
    rw [show (V ∘ x) = fun s ↦ (1 / 2) * (x s 1) ^ 2 + (1 / 2) * (x s 2) ^ 2 + (S₀ + 1) * x s 0
      from funext fun s ↦ by
        simp only [Function.comp_def, V, proj2, bloodLiverLyapunov_def, state2_zero_idx,
          state2_one_idx]]
    refine ((((hd1.pow 2).const_mul (1 / 2)).add ((hd2.pow 2).const_mul (1 / 2))).add
      (hd0.const_mul (S₀ + 1))).congr_deriv ?_
    simp only [V', proj2, bloodLiverDissipation_def, state2_zero_idx, state2_one_idx]; ring
  · have hsub := ethanolSol_mem_ethanolSublevel hf hx t ht
    have hx1_le : x t 1 ≤ S₀ := (coord_le_totalEthanol hsub.1 1).trans hsub.2
    have hx0_nn : 0 ≤ x t 0 := ODE.mem_nonnegOrthant_iff.mp hsub.1 0
    dsimp only [V', D]; nlinarith [mul_nonneg ha.le hx0_nn]

/-- Asymptotic stability of `(0, 0, 0)` on `ODE.nonnegOrthant (Fin 3)` for `ethanolField a b f`. -/
theorem ethanolField_isAsympStableOn (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f) :
    ODE.IsAsympStableOn (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) 0 :=
  ⟨ethanolField_isLyapunovStableOn hf, 1, zero_lt_one,
    fun _ hx₀ _ _ hx ↦ ethanolField_tendsto_zero ha hb hf hx₀ hx⟩

/-- **Global asymptotic stability of the three-compartment ethanol ODE**: for `0 < a`, `0 < b`, and
`IsMetabolismRate f`, `0` is the unique equilibrium of `ethanolField a b f` in
`ODE.nonnegOrthant (Fin 3)`, is Lyapunov stable on `ODE.nonnegOrthant (Fin 3)`, and attracts every
global forward solution starting in `ODE.nonnegOrthant (Fin 3)`. -/
theorem ethanolField_globallyAsymptoticallyStable (ha : 0 < a) (hb : 0 < b)
    (hf : IsMetabolismRate f) :
    (∀ x ∈ ODE.nonnegOrthant (Fin 3), ethanolField a b f x = 0 ↔ x = 0) ∧
    ODE.IsLyapunovStableOn (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) 0 ∧
    ∀ x₀ ∈ ODE.nonnegOrthant (Fin 3), ∀ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) x₀ x →
      Tendsto x atTop (𝓝 0) :=
  ⟨fun _ hx ↦ ethanolField_eq_zero_iff ha.ne' hb.ne' hf hx,
    ethanolField_isLyapunovStableOn hf,
    fun _ hx₀ _ hx ↦ ethanolField_tendsto_zero ha hb hf hx₀ hx⟩

end Theorem1GAS

end Papers.arxiv_2606_30439
