module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Russell Luke, Titus Pinta, Qinyu Yan,
   "First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional
   Subderivatives and Basic Descent", arXiv:2607.20677 (v1), https://arxiv.org/abs/2607.20677.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20677.AlmostSteepestDescent
public import Papers.arxiv_2607_20677.AbsoluteSteepestDescent

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 4 Counterexample and Joint Satisfiability Witness

Counterexample illustrating Proposition 4.4's uniform-radius requirement
(`prop44_variable_rho_counterexample`), together with an explicit non-degenerate Euclidean
joint-satisfiability witness (`steepestDescent_joint_satisfiability_witness`) for Proposition 4.4,
Theorem 1.3, Lemma 4.5, Theorem 4.6, Theorem 4.7, and Remark 4.8 of `arXiv:2607.20677v1`
(*First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional
Subderivatives and Basic Descent* by D. Russell Luke, Titus Pinta, and Qinyu Yan), formalized under
standard Lean axioms inside `namespace Papers.arxiv_2607_20677`.

## Main declarations

- `Papers.arxiv_2607_20677.prop44_variable_rho_counterexample`: shrinking radii `ρ_k` fail a
  uniform `δ_ > 0` for Proposition 4.4 even when `lowerLevelSet (ofRealFn f) (f x0) ⊆
  geodesicInterior U`.
- `Papers.arxiv_2607_20677.steepestDescent_joint_satisfiability_witness`: joint witness on
  `EuclideanSpace ℝ (Fin 2)` with `f v = ‖v‖ ^ 2`, `U = ball 0 2`, `ρ = 1 / 2`, `δ = 8`.
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

section Helpers

private lemma Ioo02_convex : IsGeodesicallyConvex (Ioo (0 : ℝ) 2) := by
  rw [isGeodesicallyConvex_iff_uniqueGeodesic]
  intro u hu v hv t ht
  rw [uniqueGeodesic_eq_lineMap u v ht, smul_eq_mul, smul_eq_mul]
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using hu
  · refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg h1t hu.1.le) (mul_pos ht0 hv.1), ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hu.2.le h1t, mul_lt_mul_of_pos_left hv.2 ht0]

private lemma Ioo02_gi : geodesicInterior (Ioo (0 : ℝ) 2) = Ioo (0 : ℝ) 2 :=
  isOpen_subset_geodesicInterior_innerProductSpace isOpen_Ioo

private lemma real_quad_dirDeriv (a b c₀ u v : ℝ) :
    dirDeriv (ofRealFn (fun z : ℝ ↦ a * z ^ 2 + b * z + c₀)) u (CenteredGeodesic.ofEndpoint u v) =
      (2 * a * u + b) * (v - u) := by
  have hl : HasDerivAt (fun s : ℝ ↦ (1 - s) * u + s * v) (v - u) 0 :=
    ((((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0)).mul_const u).fun_add
      ((hasDerivAt_id' 0).mul_const v)).congr_deriv (by ring)
  have hq : HasDerivAt (fun s : ℝ ↦ a * ((1 - s) * u + s * v) ^ 2 +
      b * ((1 - s) * u + s * v) + c₀) ((2 * a * u + b) * (v - u)) 0 := by
    have h1 := ((hl.fun_pow 2).const_mul a).fun_add (hl.const_mul b) |>.fun_add
      (hasDerivAt_const 0 c₀)
    exact h1.congr_deriv (by simp; ring)
  refine (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi (hq.hasDerivWithinAt.congr_of_eventuallyEq
    ?_ ?_)).2
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap u v ⟨hs.1.le, hs.2.le⟩,
      smul_eq_mul, smul_eq_mul]
  · rw [(CenteredGeodesic.ofEndpoint u v).apply_zero]; simp

private lemma real_var_rho_dirDeriv {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 2) (hv : v ∈ Ioo (0 : ℝ) 2) :
    dirDeriv (ofRealFn (fun z : ℝ ↦ if z ∈ Ioo (0 : ℝ) 2 then z ^ 2 + z else z ^ 2 + 10)) u
      (CenteredGeodesic.ofEndpoint u v) = (2 * u + 1) * (v - u) := by
  let f : ℝ → ℝ := fun z ↦ if z ∈ Ioo (0 : ℝ) 2 then z ^ 2 + z else z ^ 2 + 10
  let g : ℝ → ℝ := fun z ↦ z ^ 2 + z
  have hg : dirDeriv (ofRealFn g) u (CenteredGeodesic.ofEndpoint u v) = (2 * u + 1) * (v - u) := by
    simpa [g] using real_quad_dirDeriv 1 1 0 u v
  have htend : Tendsto (fun t : ℝ ↦ (f (CenteredGeodesic.ofEndpoint u v t) - f u) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (dirDeriv (ofRealFn g) u (CenteredGeodesic.ofEndpoint u v))) := by
    have hg_rad : HasRadialDirDerivAt (ofRealFn g) u (CenteredGeodesic.ofEndpoint u v) := by
      have hl : HasDerivAt (fun s : ℝ ↦ (1 - s) * u + s * v) (v - u) 0 :=
        ((((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0)).mul_const u).fun_add
          ((hasDerivAt_id' 0).mul_const v)).congr_deriv (by ring)
      have hq : HasDerivAt (fun s : ℝ ↦ ((1 - s) * u + s * v) ^ 2 + ((1 - s) * u + s * v))
          ((2 * u + 1) * (v - u)) 0 :=
        ((hl.fun_pow 2).fun_add hl).congr_deriv (by simp; ring)
      exact (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi
        (hq.hasDerivWithinAt.congr_of_eventuallyEq
          (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
              rw [CenteredGeodesic.ofEndpoint_apply,
                uniqueGeodesic_eq_lineMap u v ⟨hs.1.le, hs.2.le⟩, smul_eq_mul, smul_eq_mul])
          (by rw [(CenteredGeodesic.ofEndpoint u v).apply_zero]; simp [g]))).1
    have hinf := hg_rad.geodesicSubslope_eq
    have hsup := hg_rad.geodesicSuperslope_eq
    rw [geodesicSubslope_def] at hinf
    rw [geodesicSuperslope_def] at hsup
    have hg_tend := EReal.tendsto_coe.1 ((tendsto_of_liminf_eq_limsup hinf hsup).congr
      (diffQuotient_ofRealFn g u _))
    refine hg_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : CenteredGeodesic.ofEndpoint u v t ∈ Ioo (0 : ℝ) 2 := by
      rw [CenteredGeodesic.ofEndpoint_apply]
      exact (isGeodesicallyConvex_iff_uniqueGeodesic.1 Ioo02_convex) u hu v hv t ⟨ht.1.le, ht.2.le⟩
    dsimp only [f, g]
    rw [ite_eq_left_iff.2 (fun h ↦ absurd hu h), ite_eq_left_iff.2 (fun h ↦ absurd hmem h)]
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hcoe : Tendsto (diffQuotient (ofRealFn f) u (CenteredGeodesic.ofEndpoint u v))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((dirDeriv (ofRealFn g) u (CenteredGeodesic.ofEndpoint u v) : ℝ) : EReal)) := by
    rw [funext (diffQuotient_ofRealFn f u _)]
    exact EReal.tendsto_coe.2 htend
  have hsub :=
    geodesicSubslope_def (ofRealFn f) u (CenteredGeodesic.ofEndpoint u v) ▸ hcoe.liminf_eq
  rw [dirDeriv_def, hsub, EReal.toReal_coe]
  exact hg

private lemma euc2_ball_convex : IsGeodesicallyConvex (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
  rw [isGeodesicallyConvex_iff_uniqueGeodesic]
  intro u hu v hv t ht
  rw [mem_ball, dist_zero_right] at hu hv ⊢
  rw [uniqueGeodesic_eq_lineMap u v ht]
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  calc ‖(1 - t) • u + t • v‖
      ≤ ‖(1 - t) • u‖ + ‖t • v‖ := norm_add_le _ _
    _ = (1 - t) * ‖u‖ + t * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht.1]
    _ < (1 - t) * 2 + t * 2 := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simpa using hu
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le h1t)
            (mul_lt_mul_of_pos_left hv ht0)
    _ = 2 := by ring

end Helpers

/-! ### 1. Proposition 4.4 Variable-`ρ` Counterexample -/

section Prop44Counterexample

/-- **Proposition 4.4 Variable-`ρ` Counterexample**: on `G = ℝ` (`ProperSpace ℝ`, `p = c = 2`),
`U = Ioo 0 2`, `x0 = 1`, and `f z = if z ∈ U then z ^ 2 + z else z ^ 2 + 10`, every hypothesis of
Proposition 4.4 holds including `lowerLevelSet (ofRealFn f) (f x0) ⊆ geodesicInterior U`, yet
choosing shrinking radii `ρ k = 1 / (2 * (k + 2))` makes
`admissibleStepInterval 2 2 δ f (x k) (y k)` empty for every `δ > 0`. -/
theorem prop44_variable_rho_counterexample :
    let U : Set ℝ := Ioo 0 2
    let x0 : ℝ := 1
    let f : ℝ → ℝ := fun z ↦ if z ∈ U then z ^ 2 + z else z ^ 2 + 10
    let x : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let ρ : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 2))
    let y : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 2))
    ProperSpace ℝ ∧
      IsPUniformlyConvexMetricSpace ℝ 2 2 ∧
      IsGeodesicallyConvex U ∧
      IsLevelBounded (ofRealFn f) ∧
      HasLocalUniformLipschitzGradOn U 2 f ∧
      lowerLevelSet (ofRealFn f) (f x0) ⊆ geodesicInterior U ∧
      (∀ k : ℕ, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
        0 < ρ k ∧
        closedBall (x k) (ρ k) ⊆ geodesicInterior U ∧
        y k ∈ smoothDescentSetOn U f (x k) ∧
        IsSteepestDescentStep f (x k) (y k) (ρ k)) ∧
      ∀ δ > (0 : ℝ), ∃ k : ℕ, admissibleStepInterval 2 2 δ f (x k) (y k) = ∅ := by
  intro U x0 f x ρ y
  have hfx0 : f x0 = 2 := by
    have hx0U : x0 ∈ U := ⟨by norm_num, by norm_num⟩
    simp [f, x0, hx0U]; norm_num
  have hlev_sub : lowerLevelSet (ofRealFn f) (f x0) ⊆ geodesicInterior U := by
    intro z hz
    rw [lowerLevelSet_ofRealFn, mem_ofPred_eq, hfx0] at hz
    by_cases hzU : z ∈ U
    · exact Ioo02_gi ▸ hzU
    · have : z ^ 2 + 10 ≤ 2 := by simpa [f, hzU] using hz
      nlinarith [sq_nonneg z]
  have hle : IsLevelBounded (ofRealFn f) := by
    rw [isLevelBounded_iff]
    intro α
    refine (isBounded_iff_subset_closedBall 0).2 ⟨max 2 (Real.sqrt (max α 0)), fun z hz ↦ ?_⟩
    rw [mem_lowerLevelSet_iff, ofRealFn_apply, WithTop.coe_le_coe] at hz
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_cases hzU : z ∈ U
    · exact (abs_le.2 ⟨by linarith [hzU.1], by linarith [hzU.2]⟩).trans (le_max_left _ _)
    · have hsq : z ^ 2 ≤ max α 0 := by
        have h1 : z ^ 2 + 10 ≤ α := by simpa [f, hzU] using hz
        linarith [le_max_left α 0]
      exact (Real.abs_le_sqrt hsq).trans (le_max_right _ _)
  have hlip : HasLocalUniformLipschitzGradOn U 2 f := by
    rw [hasLocalUniformLipschitzGradOn_iff]
    have hf_cont : ContinuousOn f U := by
      refine ((continuous_pow 2).add continuous_id).continuousOn.congr fun z hz ↦ ?_
      simp [f, hz]
    refine ⟨two_pos, isGeodesicallyC1On_iff.2 ⟨hf_cont, fun u hu v hv _ ↦ ?_⟩,
      fun u hu v hv t ht s hs ↦ ?_⟩
    · rw [isGeodesicallyC1Along_iff]
      have hlin : ContDiff ℝ 1 (fun τ : ℝ ↦ (1 - τ) * u + τ * v) :=
        (((contDiff_const (c := (1 : ℝ))).sub contDiff_id).mul (contDiff_const (c := u))).add
          (contDiff_id.mul (contDiff_const (c := v)))
      refine ((hlin.pow 2).add hlin).contDiffOn.congr fun τ hτ ↦ ?_
      have hmem : uniqueGeodesic u v τ ∈ U :=
        (isGeodesicallyConvex_iff_uniqueGeodesic.1 Ioo02_convex) u hu v hv τ hτ
      rw [CenteredGeodesic.ofEndpoint_apply]
      dsimp only [f]
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hmem h), uniqueGeodesic_eq_lineMap u v hτ,
        smul_eq_mul, smul_eq_mul]
    · rcases eq_or_ne u v with rfl | huv
      · rw [uniqueGeodesic_self u ⟨ht.1, ht.2.le⟩, uniqueGeodesic_self u ⟨hs.1, hs.2.le⟩,
          normDirDeriv_ofEndpoint_self, sub_self, abs_zero, dist_self, mul_zero]
      · have hnorm_at (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
            normDirDeriv (ofRealFn f) (uniqueGeodesic u v r)
              (CenteredGeodesic.ofEndpoint (uniqueGeodesic u v r) v) =
              (2 * uniqueGeodesic u v r + 1) * ((v - u) / |v - u|) := by
          have hzr : uniqueGeodesic u v r ∈ U :=
            (isGeodesicallyConvex_iff_uniqueGeodesic.1 Ioo02_convex) u hu v hv r ⟨hr.1, hr.2.le⟩
          rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
            CenteredGeodesic.endpoint_ofEndpoint, real_var_rho_dirDeriv hzr hv,
            dist_uniqueGeodesic_right u v ⟨hr.1, hr.2.le⟩, Real.dist_eq,
            uniqueGeodesic_eq_lineMap u v ⟨hr.1, hr.2.le⟩, smul_eq_mul, smul_eq_mul,
            show v - ((1 - r) * u + r * v) = (1 - r) * (v - u) by ring, abs_sub_comm u v]
          have h1r : 0 < 1 - r := sub_pos.2 hr.2
          have hvu : v - u ≠ 0 := sub_ne_zero.2 huv.symm
          field_simp [h1r.ne', abs_ne_zero.2 hvu]
        have hunit : abs ((v - u) / |v - u|) = 1 := by
          rw [abs_div, abs_abs, div_self (abs_ne_zero.2 (sub_ne_zero.2 huv.symm))]
        rw [hnorm_at t ht, hnorm_at s hs, ← sub_mul, abs_mul, hunit, mul_one,
          show 2 * uniqueGeodesic u v t + 1 - (2 * uniqueGeodesic u v s + 1) =
            2 * (uniqueGeodesic u v t - uniqueGeodesic u v s) by ring, abs_mul, Nat.abs_ofNat,
          Real.dist_eq]
  have hsteep_val (z : ℝ) (hz : z ∈ U) :
      steepness f z = ENNReal.ofReal |2 * z + 1| ∧ steepnessReal f z = |2 * z + 1| := by
    have hz_nhds : U ∈ 𝓝 z := isOpen_Ioo.mem_nhds hz
    have hdiff_all (γ : CenteredGeodesic ℝ z) : IsDirDiffAt (ofRealFn f) z γ :=
      hlip.isDirDiffAt_of_mem_nhds (p := 2) (c := 2) hz_nhds γ
    have hdir_all (w : ℝ) (hw : w ≠ z) :
        normDirDeriv (ofRealFn f) z (CenteredGeodesic.ofEndpoint z w) =
          (2 * z + 1) * ((w - z) / |z - w|) := by
      obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.1 isOpen_Ioo z hz
      set t := min 1 (r / (2 * |w - z|))
      have ht : t ∈ Ioc (0 : ℝ) 1 :=
        ⟨lt_min zero_lt_one (div_pos hr (by positivity)), min_le_left _ _⟩
      set w' := uniqueGeodesic z w t
      have hw'_mem : w' ∈ U := hball_r <| by
        rw [mem_ball, dist_comm, dist_left_uniqueGeodesic z w ⟨ht.1.le, ht.2⟩, Real.dist_eq]
        have hlt : t * |z - w| ≤ r / 2 := by
          calc t * |z - w| ≤ (r / (2 * |w - z|)) * |z - w| :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
            _ = r / 2 := by
                rw [abs_sub_comm z w]; field_simp [abs_ne_zero.2 (sub_ne_zero.2 hw)]
        linarith [half_lt_self hr]
      have hdir_w' := real_var_rho_dirDeriv hz hw'_mem
      have hnorm_w' : normDirDeriv (ofRealFn f) z (CenteredGeodesic.ofEndpoint z w') =
          (2 * z + 1) * ((w - z) / |z - w|) := by
        rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
          CenteredGeodesic.endpoint_ofEndpoint, hdir_w',
          dist_left_uniqueGeodesic z w ⟨ht.1.le, ht.2⟩, Real.dist_eq]
        dsimp only [w']
        rw [uniqueGeodesic_eq_lineMap z w ⟨ht.1.le, ht.2⟩, smul_eq_mul, smul_eq_mul,
          show (1 - t) * z + t * w - z = t * (w - z) by ring]
        field_simp [ht.1.ne', abs_ne_zero.2 (sub_ne_zero.2 hw.symm)]
      have htrunc := normDirDeriv_ofEndpoint_trunc (ofRealFn f) z w ht
      exact htrunc.symm.trans hnorm_w'
    have hsteep_eq : steepness f z = ENNReal.ofReal |2 * z + 1| := by
      apply le_antisymm
      · rw [steepness_def]
        refine iSup₂_le fun γ hγ ↦ ?_
        rw [(hdiff_all γ).normDirSuperderiv_eq, EReal.abs_def]
        have hne : γ.endpoint ≠ z := fun heq ↦ (CenteredGeodesic.mem_nontrivialSet_iff.1 hγ)
          (CenteredGeodesic.ext (heq.trans (CenteredGeodesic.endpoint_trivial z).symm))
        have hof : CenteredGeodesic.ofEndpoint z γ.endpoint = γ :=
          CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint z γ.endpoint)
        have hunit : abs ((γ.endpoint - z) / |z - γ.endpoint|) = 1 := by
          rw [abs_div, abs_abs, abs_sub_comm z γ.endpoint,
            div_self (abs_ne_zero.2 (sub_ne_zero.2 hne))]
        rw [← hof, hdir_all γ.endpoint hne, abs_mul, hunit, mul_one]
      · set γ := CenteredGeodesic.ofEndpoint z (z + 1)
        have hnt : γ ∈ CenteredGeodesic.nontrivialSet z := by
          rw [CenteredGeodesic.mem_nontrivialSet_iff]
          intro h
          have h1 := congrArg CenteredGeodesic.endpoint h
          simp [γ] at h1
        have hval : (normDirSuperderiv (ofRealFn f) z γ).abs = ENNReal.ofReal |2 * z + 1| := by
          rw [(hdiff_all γ).normDirSuperderiv_eq, EReal.abs_def, hdir_all (z + 1) (by linarith)]
          norm_num
        rw [← hval, steepness_def]
        exact le_biSup (fun η ↦ (normDirSuperderiv (ofRealFn f) z η).abs) hnt
    exact ⟨hsteep_eq, by rw [steepnessReal_def, hsteep_eq, ENNReal.toReal_ofReal (abs_nonneg _)]⟩
  have hsteps : ∀ k : ℕ, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
      0 < ρ k ∧ closedBall (x k) (ρ k) ⊆ geodesicInterior U ∧
      y k ∈ smoothDescentSetOn U f (x k) ∧ IsSteepestDescentStep f (x k) (y k) (ρ k) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hxU : x k ∈ U := ⟨by dsimp [x]; positivity, by
      dsimp [x]; rw [div_lt_iff₀ hk_pos]; linarith⟩
    have hyU : y k ∈ U := ⟨by dsimp [y]; positivity, by
      dsimp [y]; rw [div_lt_iff₀ (by positivity)]; linarith⟩
    have hxV : x k ∈ lowerLevelSet (ofRealFn f) (f x0) := by
      rw [lowerLevelSet_ofRealFn, mem_ofPred_eq, hfx0]
      simp only [f, hxU, ↓reduceIte]
      have hx1 : x k ≤ 1 := by dsimp [x]; rw [div_le_one hk_pos]; linarith
      nlinarith [hxU.1]
    have hρ_pos : 0 < ρ k := by dsimp [ρ]; positivity
    have hball_k : closedBall (x k) (ρ k) ⊆ geodesicInterior U := by
      intro z hz
      rw [Ioo02_gi]
      rw [mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hz
      have h2x : x k = 2 * ρ k := by dsimp [x, ρ]; field_simp [hk_pos.ne']
      refine ⟨by linarith [hρ_pos, hz.2], ?_⟩
      have h3 : x k + ρ k ≤ 3 / 4 := by
        dsimp [x, ρ]
        have hsum : 1 / ((k : ℝ) + 2) + 1 / (2 * ((k : ℝ) + 2)) = 3 / (2 * ((k : ℝ) + 2)) := by
          field_simp; ring
        rw [hsum, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith [hz.1]
    have hxy_sub : x k - y k = ρ k := by dsimp [x, y, ρ]; field_simp; ring
    have hyx_sub : y k - x k = -ρ k := by linarith
    have hdist_xy : dist (x k) (y k) = ρ k := by
      rw [Real.dist_eq, hxy_sub, abs_of_pos hρ_pos]
    have hyx : y k ≠ x k := fun h ↦ by rw [h, dist_self] at hdist_xy; linarith
    have hdir : dirDeriv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) =
        -(2 * x k + 1) * ρ k := by
      rw [real_var_rho_dirDeriv hxU hyU, hyx_sub]; ring
    have hnorm : normDirDeriv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) =
        -(2 * x k + 1) := by
      rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint, hdir, hdist_xy]
      field_simp [hρ_pos.ne']
    obtain ⟨hfin, hsr⟩ := hsteep_val (x k) hxU
    have hsr_eq : steepnessReal f (x k) = 2 * x k + 1 := by
      rw [hsr, abs_of_pos (by linarith [hxU.1])]
    refine ⟨hxV, hρ_pos, hball_k, mem_smoothDescentSetOn_iff.2 ⟨hyU, hyx, ?_⟩, ?_⟩
    · rw [hnorm]; linarith [hxU.1]
    · rw [isSteepestDescentStep_iff, hdist_xy, hsr_eq]
      exact ⟨rfl, by rw [hfin]; exact ENNReal.ofReal_ne_top, hnorm⟩
  refine ⟨inferInstance, inferInstance, Ioo02_convex, hle, hlip, hlev_sub, hsteps, fun δ hδ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (δ / 4)
  refine ⟨k, eq_empty_iff_forall_notMem.2 fun lam hlam ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hxU : x k ∈ U := ⟨by dsimp [x]; positivity, by dsimp [x]; rw [div_lt_iff₀ hk_pos]; linarith⟩
  have hyU : y k ∈ U := ⟨by dsimp [y]; positivity, by
    dsimp [y]; rw [div_lt_iff₀ (by positivity)]; linarith⟩
  have hρ_pos : 0 < ρ k := by dsimp [ρ]; positivity
  have hyx_sub : y k - x k = -ρ k := by dsimp [x, y, ρ]; field_simp; ring
  have hdir : dirDeriv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) =
      -(2 * x k + 1) * ρ k := by
    rw [real_var_rho_dirDeriv hxU hyU, hyx_sub]; ring
  have hsr_eq : steepnessReal f (x k) = 2 * x k + 1 := by
    rw [(hsteep_val (x k) hxU).2, abs_of_pos (by linarith [hxU.1])]
  have halpha_gt : 1 < stepAlpha 2 2 δ f (x k) (y k) := by
    rw [stepAlpha_def, hdir, hsr_eq, show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two]
    have h2x1 : 0 < 2 * x k + 1 := by linarith [hxU.1]
    have hEq : -((2 + 2) / (2 * δ)) * ((2 * x k + 1) ^ 2 / (-(2 * x k + 1) * ρ k)) =
        2 * (2 * x k + 1) / (δ * ρ k) := by
      field_simp [hδ.ne', h2x1.ne', hρ_pos.ne']; ring
    rw [hEq]
    have hk_gt : δ < 4 * ((k : ℝ) + 2) := by linarith
    have hnum_gt : δ * ρ k < 2 * (2 * x k + 1) := by
      have h1 : δ * ρ k = δ / (2 * ((k : ℝ) + 2)) := by dsimp [ρ]; ring
      have h2 : 2 < 2 * (2 * x k + 1) := by linarith [hxU.1]
      have h3 : δ / (2 * ((k : ℝ) + 2)) < 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    exact (one_lt_div (mul_pos hδ hρ_pos)).2 hnum_gt
  obtain ⟨⟨_, hlam1⟩, halpha_le, _⟩ := mem_admissibleStepInterval_iff.1 hlam
  linarith

end Prop44Counterexample

/-! ### 2. Joint Satisfiability Witness for Section 4 -/

section JointWitness

/-- Joint satisfiability witness for **Proposition 4.4, Theorem 1.3, Lemma 4.5, Theorem 4.6,
Theorem 4.7, and Remark 4.8** on `G = EuclideanSpace ℝ (Fin 2)` with `U = ball 0 2`,
`f v = ‖v‖ ^ 2`, `x0 = ![1, 0]`, `L = 2`, `μ = 2`, `ρ = 1 / 2`, `δ = 8`, `x k = (1 / 2) ^ k • x0`,
`y k = ((1 / 2) ^ k - 1 / 2) • x0`, and `lam k = (1 / 2) ^ k`. -/
theorem steepestDescent_joint_satisfiability_witness :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ ‖v‖ ^ 2
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (1 / 2 : ℝ) ^ k • x0
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((1 / 2 : ℝ) ^ k - 1 / 2) • x0
    let lam : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    ProperSpace (EuclideanSpace ℝ (Fin 2)) ∧
      IsPUniformlyConvexMetricSpace (EuclideanSpace ℝ (Fin 2)) 2 2 ∧
      IsGeodesicallyConvex U ∧
      HasLocalUniformLipschitzGradOn U 2 f ∧
      IsLevelBounded (ofRealFn f) ∧
      (∀ z ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall z (1 / 2) ⊆ geodesicInterior U) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ argminOn U (ofRealFn f) ∧
      IsStronglyGeodesicallyConvexOn U 2 2 (ofRealFn f) ∧
      IsPolyakLojasiewiczOn U 2 1 f 0 ∧
      (∀ k : ℕ,
        y k ∈ descentSetOn U (ofRealFn f) (x k) ∧
        IsSteepestDescentStep f (x k) (y k) (1 / 2) ∧
        IsRelApproxSteepestStep f (x k) (y k) 1 (1 / 2) ∧
        steepestAbsError f (x k) (y k) = 0 ∧
        lam k ∈ admissibleStepInterval 2 2 8 f (x k) (y k) ∧
        x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) ∧
      IsBDSequenceOn U (ofRealFn f) x y lam ∧
      IsSufficientDecreaseSeq 2 8 f x ∧
      IsStableBDSeq 2 8 f x ∧
      (∀ k < 2, (1 : ℝ) ≤ steepnessReal f (x k)) := by
  intro U f x0 x y lam
  have heuc_norm (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have heuc_dist (u v : EuclideanSpace ℝ (Fin 2)) :
      dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have hf_dir (u v : EuclideanSpace ℝ (Fin 2)) :
      dirDeriv (ofRealFn f) u (CenteredGeodesic.ofEndpoint u v) =
        2 * (u 0 * (v 0 - u 0) + u 1 * (v 1 - u 1)) := by
    have hl0 : HasDerivAt (fun s : ℝ ↦ (1 - s) * u 0 + s * v 0) (v 0 - u 0) 0 :=
      ((((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0)).mul_const (u 0)).fun_add
        ((hasDerivAt_id' 0).mul_const (v 0))).congr_deriv (by ring)
    have hl1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * u 1 + s * v 1) (v 1 - u 1) 0 :=
      ((((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0)).mul_const (u 1)).fun_add
        ((hasDerivAt_id' 0).mul_const (v 1))).congr_deriv (by ring)
    have hsum : HasDerivAt
        (fun s : ℝ ↦ ((1 - s) * u 0 + s * v 0) ^ 2 + ((1 - s) * u 1 + s * v 1) ^ 2)
        (2 * (u 0 * (v 0 - u 0) + u 1 * (v 1 - u 1))) 0 :=
      (((hl0.fun_pow 2).fun_add (hl1.fun_pow 2))).congr_deriv (by simp; ring)
    refine (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi (hsum.hasDerivWithinAt.congr_of_eventuallyEq
      ?_ ?_)).2
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap u v ⟨hs.1.le, hs.2.le⟩]
      simp [f, heuc_norm]
    · rw [(CenteredGeodesic.ofEndpoint u v).apply_zero]; simp [f, heuc_norm]
  have hf_lip_on (S : Set (EuclideanSpace ℝ (Fin 2))) : HasLocalUniformLipschitzGradOn S 2 f := by
    rw [hasLocalUniformLipschitzGradOn_iff]
    have hf_cont : Continuous f :=
      (continuous_congr fun v ↦ heuc_norm v).2 <|
        ((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)
    refine ⟨two_pos, isGeodesicallyC1On_iff.2 ⟨hf_cont.continuousOn, fun u _ v _ _ ↦ ?_⟩,
      fun u _ v _ t ht s hs ↦ ?_⟩
    · rw [isGeodesicallyC1Along_iff]
      have hl0 : ContDiff ℝ 1 (fun r : ℝ ↦ (1 - r) * u 0 + r * v 0) :=
        (((contDiff_const (c := (1 : ℝ))).sub contDiff_id).mul (contDiff_const (c := u 0))).add
          (contDiff_id.mul (contDiff_const (c := v 0)))
      have hl1 : ContDiff ℝ 1 (fun r : ℝ ↦ (1 - r) * u 1 + r * v 1) :=
        (((contDiff_const (c := (1 : ℝ))).sub contDiff_id).mul (contDiff_const (c := u 1))).add
          (contDiff_id.mul (contDiff_const (c := v 1)))
      exact ((hl0.pow 2).add (hl1.pow 2)).contDiffOn.congr fun r hr ↦ by
        rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap u v hr]
        simp [f, heuc_norm]
    · rcases eq_or_ne u v with rfl | huv
      · rw [uniqueGeodesic_self u ⟨ht.1, ht.2.le⟩, uniqueGeodesic_self u ⟨hs.1, hs.2.le⟩,
          normDirDeriv_ofEndpoint_self, sub_self, abs_zero, dist_self, mul_zero]
      · have hd_pos : 0 < dist u v := dist_pos.2 huv
        have hnorm_at (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
            normDirDeriv (ofRealFn f) (uniqueGeodesic u v r)
              (CenteredGeodesic.ofEndpoint (uniqueGeodesic u v r) v) =
              2 * ((uniqueGeodesic u v r) 0 * (v 0 - u 0) +
                (uniqueGeodesic u v r) 1 * (v 1 - u 1)) / dist u v := by
          rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
            CenteredGeodesic.endpoint_ofEndpoint, hf_dir,
            dist_uniqueGeodesic_right u v ⟨hr.1, hr.2.le⟩,
            uniqueGeodesic_eq_lineMap u v ⟨hr.1, hr.2.le⟩]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [show v 0 - ((1 - r) * u 0 + r * v 0) = (1 - r) * (v 0 - u 0) by ring,
            show v 1 - ((1 - r) * u 1 + r * v 1) = (1 - r) * (v 1 - u 1) by ring]
          field_simp [(sub_pos.2 hr.2).ne', hd_pos.ne']
        set zt := uniqueGeodesic u v t; set zs := uniqueGeodesic u v s
        rw [hnorm_at t ht, hnorm_at s hs, ← sub_div, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
        have hcs : ((zt 0 - zs 0) * (v 0 - u 0) + (zt 1 - zs 1) * (v 1 - u 1)) ^ 2 ≤
            (dist zt zs * dist u v) ^ 2 := by
          rw [mul_pow, heuc_dist zt zs, heuc_dist u v, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg ((zt 0 - zs 0) * (v 1 - u 1) - (zt 1 - zs 1) * (v 0 - u 0)),
            show ((zt 0 - zs 0) ^ 2 + (zt 1 - zs 1) ^ 2) * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) =
              ((zt 0 - zs 0) * (v 0 - u 0) + (zt 1 - zs 1) * (v 1 - u 1)) ^ 2 +
              ((zt 0 - zs 0) * (v 1 - u 1) - (zt 1 - zs 1) * (v 0 - u 0)) ^ 2 by ring]
        have habs := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg dist_nonneg dist_nonneg)] at habs
        rw [show 2 * (zt 0 * (v 0 - u 0) + zt 1 * (v 1 - u 1)) -
            2 * (zs 0 * (v 0 - u 0) + zs 1 * (v 1 - u 1)) =
            2 * ((zt 0 - zs 0) * (v 0 - u 0) + (zt 1 - zs 1) * (v 1 - u 1)) by ring,
          abs_mul, Nat.abs_ofNat]
        linarith
  have hlip := hf_lip_on U
  have hlip_univ := hf_lip_on univ
  have hdiff_all (v : EuclideanSpace ℝ (Fin 2))
      (γ : CenteredGeodesic (EuclideanSpace ℝ (Fin 2)) v) : IsDirDiffAt (ofRealFn f) v γ :=
    hlip_univ.isDirDiffAt_of_mem_nhds (p := 2) (c := 2) Filter.univ_mem γ
  have hsteep (v : EuclideanSpace ℝ (Fin 2)) : steepness f v = ENNReal.ofReal (2 * ‖v‖) := by
    apply le_antisymm
    · rw [steepness_def]
      refine iSup₂_le fun γ hγ ↦ ?_
      rw [(hdiff_all v γ).normDirSuperderiv_eq, EReal.abs_def]
      have hne : γ.endpoint ≠ v := fun heq ↦ (CenteredGeodesic.mem_nontrivialSet_iff.1 hγ)
        (CenteredGeodesic.ext (heq.trans (CenteredGeodesic.endpoint_trivial v).symm))
      have hof : CenteredGeodesic.ofEndpoint v γ.endpoint = γ :=
        CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint v γ.endpoint)
      have hd_pos : 0 < dist v γ.endpoint := dist_pos.2 hne.symm
      rw [← hof, normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint, hf_dir, abs_div, abs_of_pos hd_pos]
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hd_pos).2 ?_)
      have hcs : (2 * (v 0 * (γ.endpoint 0 - v 0) + v 1 * (γ.endpoint 1 - v 1))) ^ 2 ≤
          (2 * ‖v‖ * dist v γ.endpoint) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, heuc_norm, heuc_dist v γ.endpoint,
          Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (v 0 * (γ.endpoint 1 - v 1) - v 1 * (γ.endpoint 0 - v 0)),
          show 2 ^ 2 * (v 0 ^ 2 + v 1 ^ 2) *
              ((v 0 - γ.endpoint 0) ^ 2 + (v 1 - γ.endpoint 1) ^ 2) =
            2 ^ 2 * (v 0 * (γ.endpoint 0 - v 0) + v 1 * (γ.endpoint 1 - v 1)) ^ 2 +
            2 ^ 2 * (v 0 * (γ.endpoint 1 - v 1) - v 1 * (γ.endpoint 0 - v 0)) ^ 2 by ring]
      have habs := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (by positivity) dist_nonneg)] at habs
    · rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · let w : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • v
        have hw_ne : w ≠ v := fun h ↦ hv0 (by simpa [w, two_smul] using congrArg (· - v) h)
        have hw_nt : CenteredGeodesic.ofEndpoint v w ∈ CenteredGeodesic.nontrivialSet v := by
          rw [CenteredGeodesic.mem_nontrivialSet_iff]
          exact fun heq ↦ hw_ne (by simpa using congrArg CenteredGeodesic.endpoint heq)
        have hdist_vw : dist v w = ‖v‖ := by
          rw [dist_eq_norm, show v - w = -v by dsimp [w]; module, norm_neg]
        have hval : (normDirSuperderiv (ofRealFn f) v (CenteredGeodesic.ofEndpoint v w)).abs =
            ENNReal.ofReal (2 * ‖v‖) := by
          rw [(hdiff_all v (CenteredGeodesic.ofEndpoint v w)).normDirSuperderiv_eq, EReal.abs_def,
            normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
            CenteredGeodesic.endpoint_ofEndpoint, hf_dir, hdist_vw]
          have hnum : 2 * (v 0 * (w 0 - v 0) + v 1 * (w 1 - v 1)) = 2 * ‖v‖ ^ 2 := by
            simp only [w, PiLp.smul_apply, smul_eq_mul, heuc_norm]; ring
          rw [hnum, show 2 * ‖v‖ ^ 2 / ‖v‖ = 2 * ‖v‖ by
            field_simp [(norm_pos_iff.2 hv0).ne'], abs_of_nonneg (by positivity)]
        rw [← hval, steepness_def]
        exact le_biSup (fun γ ↦ (normDirSuperderiv (ofRealFn f) v γ).abs) hw_nt
  have hsteep_ne_top (v : EuclideanSpace ℝ (Fin 2)) : steepness f v ≠ ⊤ := by
    rw [hsteep v]; exact ENNReal.ofReal_ne_top
  have hsteepReal (v : EuclideanSpace ℝ (Fin 2)) : steepnessReal f v = 2 * ‖v‖ := by
    rw [steepnessReal_def, hsteep v, ENNReal.toReal_ofReal (by positivity)]
  have hx0_norm : ‖x0‖ = 1 := by
    have hsq : ‖x0‖ ^ 2 = 1 := by rw [heuc_norm]; simp [x0]
    nlinarith [norm_nonneg x0]
  have hx_norm (k : ℕ) : ‖x k‖ = (1 / 2 : ℝ) ^ k := by
    dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hx0_norm, mul_one]
  have hfx0 : f x0 = 1 := by dsimp only [f]; rw [hx0_norm]; norm_num
  have hle : IsLevelBounded (ofRealFn f) := by
    rw [isLevelBounded_iff]
    intro α
    refine (isBounded_iff_subset_closedBall 0).2 ⟨Real.sqrt (max α 0), fun v hv ↦ ?_⟩
    rw [mem_lowerLevelSet_iff, ofRealFn_apply, WithTop.coe_le_coe] at hv
    rw [mem_closedBall, dist_zero_right]
    have hsq : ‖v‖ ^ 2 ≤ max α 0 := by simpa [f] using hv.trans (le_max_left α 0)
    have hle_abs := Real.abs_le_sqrt hsq
    rwa [abs_of_nonneg (norm_nonneg v)] at hle_abs
  have hball : ∀ z ∈ lowerLevelSet (ofRealFn f) (f x0),
      closedBall z (1 / 2) ⊆ geodesicInterior U := by
    intro z hz w hw
    rw [isOpen_subset_geodesicInterior_innerProductSpace (U := U) isOpen_ball]
    rw [lowerLevelSet_ofRealFn, mem_ofPred_eq, hfx0] at hz
    have hz_norm : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z, show ‖z‖ ^ 2 ≤ 1 from hz]
    rw [mem_closedBall] at hw
    rw [mem_ball, dist_zero_right]
    have htri := dist_triangle w z 0
    rw [dist_zero_right, dist_zero_right] at htri
    linarith
  have hscvx : IsStronglyGeodesicallyConvexOn U 2 2 (ofRealFn f) := by
    have hsc := IsPUniformlyConvexMetricSpace.isStronglyGeodesicallyConvexOn_dist_rpow
      (p := 2) (c := 2) (0 : EuclideanSpace ℝ (Fin 2))
    rw [ofRealFn_def, isStronglyGeodesicallyConvexOn_ofReal_iff]
    intro u _ v _ t ht
    have h := (isStronglyGeodesicallyConvexOn_ofReal_iff.1 hsc) u (mem_univ _) v (mem_univ _) t ht
    simpa [f, dist_zero_right] using h
  have hmin : (0 : EuclideanSpace ℝ (Fin 2)) ∈ argminOn U (ofRealFn f) :=
    mem_argminOn_ofRealFn_iff.2 ⟨mem_ball_self two_pos, fun v _ ↦ by simp [f]⟩
  have hPL : IsPolyakLojasiewiczOn U 2 1 f 0 := by
    rw [isPolyakLojasiewiczOn_iff]
    refine ⟨one_pos, fun v _ ↦ ?_⟩
    rw [hsteep v, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [f]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, one_mul, mul_pow]
    nlinarith [sq_nonneg ‖v‖]
  have hsteps (k : ℕ) :
      y k ∈ descentSetOn U (ofRealFn f) (x k) ∧
      IsSteepestDescentStep f (x k) (y k) (1 / 2) ∧
      IsRelApproxSteepestStep f (x k) (y k) 1 (1 / 2) ∧
      steepestAbsError f (x k) (y k) = 0 ∧
      lam k ∈ admissibleStepInterval 2 2 8 f (x k) (y k) ∧
      x (k + 1) = uniqueGeodesic (x k) (y k) (lam k) := by
    have hdist_xy : dist (x k) (y k) = 1 / 2 := by
      rw [dist_eq_norm, show x k - y k = (1 / 2 : ℝ) • x0 by dsimp [x, y]; module, norm_smul,
        Real.norm_of_nonneg (by norm_num), hx0_norm, mul_one]
    have hyU : y k ∈ U := by
      rw [mem_ball, dist_zero_right]
      dsimp only [y]
      rw [norm_smul, hx0_norm, mul_one]
      have hpow0 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      have hpow1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hyx : y k ≠ x k := fun h ↦ by rw [h, dist_self] at hdist_xy; norm_num at hdist_xy
    have hxV : x k ∈ lowerLevelSet (ofRealFn f) (f x0) := by
      rw [lowerLevelSet_ofRealFn, mem_ofPred_eq, hfx0]
      dsimp only [f]
      rw [hx_norm k]
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
    have hx_nhds : U ∈ 𝓝 (x k) :=
      nhds_mem_of_closedBall_subset_gi (by norm_num) (hball (x k) hxV)
    have hdir : dirDeriv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) =
        -((1 / 2 : ℝ) ^ k) := by
      rw [hf_dir]
      simp only [x, y, PiLp.smul_apply, smul_eq_mul,
        show ((1 / 2 : ℝ) ^ k - 1 / 2) * x0 0 - (1 / 2 : ℝ) ^ k * x0 0 =
          -(1 / 2) * x0 0 by ring,
        show ((1 / 2 : ℝ) ^ k - 1 / 2) * x0 1 - (1 / 2 : ℝ) ^ k * x0 1 =
          -(1 / 2) * x0 1 by ring]
      have hx0_sq : x0 0 * x0 0 + x0 1 * x0 1 = 1 := by simp [x0]
      rw [show 2 * ((1 / 2 : ℝ) ^ k * x0 0 * (-(1 / 2) * x0 0) +
        (1 / 2 : ℝ) ^ k * x0 1 * (-(1 / 2) * x0 1)) =
        -((1 / 2 : ℝ) ^ k) * (x0 0 * x0 0 + x0 1 * x0 1) by ring, hx0_sq, mul_one]
    have hnorm : normDirDeriv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) =
        -steepnessReal f (x k) := by
      rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint, hdir, hdist_xy, hsteepReal, hx_norm k]
      ring
    have hSD : IsSteepestDescentStep f (x k) (y k) (1 / 2) :=
      isSteepestDescentStep_iff.2 ⟨hdist_xy, hsteep_ne_top _, hnorm⟩
    have hrel : IsRelApproxSteepestStep f (x k) (y k) 1 (1 / 2) :=
      isRelApproxSteepestStep_iff.2 ⟨hdist_xy, hsteep_ne_top _, by rw [hnorm, neg_one_mul]⟩
    have habs : steepestAbsError f (x k) (y k) = 0 := by
      rw [steepestAbsError_def, hnorm, neg_add_cancel]
    have hdesc : y k ∈ descentSetOn U (ofRealFn f) (x k) := by
      rw [hlip.descentSetOn_eq_smoothDescentSetOn (p := 2) (c := 2) hx_nhds]
      refine mem_smoothDescentSetOn_iff.2 ⟨hyU, hyx, ?_⟩
      rw [hnorm, hsteepReal, hx_norm k]
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      linarith
    have hlam_mem : lam k ∈ admissibleStepInterval 2 2 8 f (x k) (y k) := by
      rw [mem_admissibleStepInterval_iff]
      have hlam_pos : 0 < lam k := by dsimp [lam]; positivity
      have hlam_le1 : lam k ≤ 1 := by dsimp [lam]; exact pow_le_one₀ (by norm_num) (by norm_num)
      have halpha : stepAlpha 2 2 8 f (x k) (y k) = lam k := by
        rw [stepAlpha_def, hsteepReal, hx_norm k, hdir,
          show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two]
        dsimp only [lam]
        have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
        field_simp [hp.ne']; ring
      have hbeta : lam k ≤ stepBeta 2 8 f (x k) (y k) := by
        rw [stepBeta_def, hsteepReal, hx_norm k, hdist_xy,
          show (1 : ℝ) / (2 - 1) = 1 by norm_num, Real.rpow_one]
        dsimp only [lam]
        have hsqrt8 : Real.sqrt 8 ≤ 4 := by
          have h16 : Real.sqrt 16 = 4 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          exact (Real.sqrt_le_sqrt (by norm_num : (8 : ℝ) ≤ 16)).trans_eq h16
        have h_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
        have h_le : (1 : ℝ) ≤ 4 / Real.sqrt 8 := (one_le_div h_pos).2 hsqrt8
        have hEq : 2 * (1 / 2 : ℝ) ^ k / (Real.sqrt 8 * (1 / 2)) =
            (4 / Real.sqrt 8) * (1 / 2 : ℝ) ^ k := by
          field_simp [h_pos.ne']; ring
        rw [hEq]
        exact le_mul_of_one_le_left (by positivity) h_le
      exact ⟨⟨hlam_pos, hlam_le1⟩, halpha.le, hbeta⟩
    have hx_next : x (k + 1) = uniqueGeodesic (x k) (y k) (lam k) := by
      rw [uniqueGeodesic_eq_lineMap (x k) (y k) ⟨by dsimp [lam]; positivity,
        by dsimp [lam]; exact pow_le_one₀ (by norm_num) (by norm_num)⟩]
      dsimp only [x, y, lam]
      rw [pow_succ (1 / 2 : ℝ) k]
      module
    exact ⟨hdesc, hSD, hrel, habs, hlam_mem, hx_next⟩
  have hbd : IsBDSequenceOn U (ofRealFn f) x y lam := isBDSequenceOn_iff.2 fun k ↦ by
    exact Or.inl ⟨(hsteps k).1, (mem_admissibleStepInterval_iff.1 (hsteps k).2.2.2.2.1).1,
      (hsteps k).2.2.2.2.2⟩
  have hsuff : IsSufficientDecreaseSeq 2 8 f x := by
    rw [isSufficientDecreaseSeq_iff]
    refine ⟨by norm_num, fun k ↦ ⟨hsteep_ne_top (x k), ?_⟩⟩
    rw [hsteepReal, hx_norm k, show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two]
    dsimp only [f]
    rw [hx_norm (k + 1), hx_norm k, pow_succ (1 / 2 : ℝ) k]
    have hpow_sq : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := sq_nonneg _
    nlinarith [show ((1 / 2 : ℝ) ^ k * (1 / 2)) ^ 2 - ((1 / 2 : ℝ) ^ k) ^ 2 =
      -(3 / 4) * ((1 / 2 : ℝ) ^ k) ^ 2 by ring,
      show -(1 / (8 : ℝ)) * (2 * (1 / 2 : ℝ) ^ k) ^ 2 = -(1 / 2) * ((1 / 2 : ℝ) ^ k) ^ 2 by ring]
  have hstab : IsStableBDSeq 2 8 f x := by
    rw [isStableBDSeq_iff]
    refine ⟨by norm_num, fun k ↦ ?_⟩
    rw [hsteep (x k), hx_norm k, show (1 : ℝ) / (2 - 1) = 1 by norm_num, ENNReal.rpow_one,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 8)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdist_sq : dist (x (k + 1)) (x k) = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [dist_eq_norm, show x (k + 1) - x k = (-((1 / 2 : ℝ) ^ (k + 1))) • x0 by
        dsimp only [x]; rw [pow_succ (1 / 2 : ℝ) k]; module, norm_smul, norm_neg,
        Real.norm_of_nonneg (by positivity), hx0_norm, mul_one]
    rw [hdist_sq, pow_succ (1 / 2 : ℝ) k]
    have hsqrt8 : Real.sqrt 8 ≤ 4 := by
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact (Real.sqrt_le_sqrt (by norm_num : (8 : ℝ) ≤ 16)).trans_eq h16
    have h_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
    have hcoeff : 1 / 2 ≤ 1 / Real.sqrt 8 * 2 := by
      rw [show (1 / Real.sqrt 8 * 2 : ℝ) = 2 / Real.sqrt 8 by ring, div_le_div_iff₀ two_pos h_pos]
      linarith
    calc (1 / 2 : ℝ) ^ k * (1 / 2)
        ≤ (1 / 2 : ℝ) ^ k * (1 / Real.sqrt 8 * 2) :=
          mul_le_mul_of_nonneg_left hcoeff (by positivity)
      _ = 1 / Real.sqrt 8 * (2 * (1 / 2 : ℝ) ^ k) := by ring
  refine ⟨inferInstance, inferInstance, euc2_ball_convex, hlip, hle, hball, hmin, hscvx, hPL,
    hsteps, hbd, hsuff, hstab, fun k hk ↦ ?_⟩
  rw [hsteepReal, hx_norm k]
  have hk1 : k ≤ 1 := Nat.lt_succ_iff.1 hk
  have hpow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
    interval_cases k <;> norm_num
  linarith

end JointWitness

end Papers.arxiv_2607_20677
