module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2603_11092.NegativeRefraction.Benchmarks
public import Papers.arxiv_2603_11092.NegativeRefraction.MongeAmpereWeak

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Section 5 Monge–Ampère Spherical-Cap Benchmarks on `S² = UnitSphere 3`

Verifies joint satisfiability of all hypotheses of the Section 5 Monge–Ampère weak-solution
theorems on non-degenerate spherical caps on `S² = UnitSphere 3`:

* `benchmark_mongeAmpere_hyperboloid_s2`: joint satisfiability and Monge–Ampère bound for
  `mongeAmpere_of_isHyperboloidWeakSolution` on a smooth hyperplane refractor on `S²`.
* `benchmark_mongeAmpere_ellipsoid_s2`: joint satisfiability and sharp Monge–Ampère equality for
  `mongeAmpere_of_isEllipsoidWeakSolution` on `S²` (`4 / 27 = 4 / 27`).

## Source correspondence

Supports Section 5 of `manuscript.tex`
(`arXiv:2603.11092v1`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Pointwise Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-- Intended-domain benchmark on `S² = UnitSphere 3` (`κ = -4 / 3`, hyperplane refractor
`ρ(x) = 1 / ⟪x, e₀⟫_ℝ`) verifying every hypothesis of `mongeAmpere_of_isHyperboloidWeakSolution`
at the off-pole point `x₀ = (1 / 2, 0)` and deducing the repaired Monge–Ampère inequality. -/
theorem benchmark_mongeAmpere_hyperboloid_s2 :
    let κ : ℝ := -4 / 3; let σ : ℝ := 1; let ε : ℝ := 3 / 4
    let α : ℝ := 1 / 2; let β : ℝ := 1 / 2
    let e₀ : UnitSphere 3 := upperSphereUnit (0 : Fin 2 → ℝ)
    let S : Set (UnitSphere 3) := {u | 3 / 5 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
      (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
    let Sstar : Set (UnitSphere 3) := {u | 4 / 5 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
      (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
    let U₀ : Set (Fin 2 → ℝ) := {x | x ⬝ᵥ x < 16 / 25}
    let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    let f : UnitSphere 3 → ℝ := fun _ ↦ 1; let g : UnitSphere 3 → ℝ := fun _ ↦ 1
    let ρ : UnitSphere 3 → ℝ :=
      fun u ↦ 1 / ⟪(u : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ
    let μ := ((sphereMeasure 3).restrict Sstar).withDensity (fun u ↦ ENNReal.ofReal (g u))
    let ρChart : (Fin 2 → ℝ) → ℝ := fun x ↦ ρ (upperSphereUnit x)
    let p := coordGrad ρChart x₀; let h := refractorAuxH κ x₀ (ρChart x₀) p
    let ω := refractorAuxOmega κ x₀ (ρChart x₀) p; let dph := refractorGradPH κ x₀ (ρChart x₀) p
    let B := refractorMatB x₀ p (refractorGradXH κ x₀ (ρChart x₀) p) (ρChart x₀) h
      (refractorDerivZH κ x₀ (ρChart x₀) p)
    let CInv := refractorMatCInv x₀ p dph (ρChart x₀) h
    let X₀ := upperSphereUnit x₀; let T₀ := hyperboloidDirAt κ S Sstar ρ X₀
    IsCompact S ∧ IsClosed Sstar ∧ sphereMeasure 3 (Sstar \ interior Sstar) = 0 ∧
      (∀ x ∈ S, ∀ m' ∈ Sstar, 1 / κ + ε ≤
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (m' : EuclideanSpace ℝ (Fin 3))⟫_ℝ) ∧
      x₀ ∈ U₀ ∧ U₀ ⊆ unitBall 2 ∧ upperSphereUnit '' U₀ ⊆ S ∧
      IsHyperboloidWeakSolution κ σ α β S Sstar f μ ρ ∧
      ContDiffAt ℝ 2 ρChart x₀ ∧ ω ≠ 0 ∧
      1 - h⁻¹ * ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph ≠ 0 ∧
      |(coordHessian ρChart x₀ + CInv * B).det| ≤
        f X₀ * hyperboloidFresnelTransmit κ σ α β S Sstar ρ X₀ * |κ| ^ (2 - 1) * |ω| /
          (g T₀ * (1 - x₀ ⬝ᵥ x₀) * h ^ 2 *
            |1 - h⁻¹ * ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph|) := by
  intro κ σ ε α β e₀ S Sstar U₀ x₀ f g ρ μ ρChart p h ω dph B CInv X₀ T₀
  let E := EuclideanSpace ℝ (Fin 3)
  have hS_closed : IsClosed S :=
    isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)
  have hS_comp : IsCompact S := hS_closed.isCompact
  have hSstar_closed : IsClosed Sstar :=
    isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)
  have hSstar_null : sphereMeasure 3 (Sstar \ interior Sstar) = 0 :=
    sphereMeasure_cap_diff_interior (by norm_num) e₀ (4 / 5)
  have hsep : ∀ x ∈ S, ∀ m' ∈ Sstar, 1 / κ + ε ≤ ⟪(x : E), (m' : E)⟫_ℝ := by
    intro x hx m' hm'
    have h0 : 1 / κ + ε = 0 := by norm_num [κ, ε]
    linarith [inner_ge_of_cap_3_5_4_5 hx hm']
  have hdot_cont : Continuous (fun x : Fin 2 → ℝ ↦ x ⬝ᵥ x) :=
    continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_dotProduct continuousAt_id continuousAt_id
  have hU₀_open : IsOpen U₀ := isOpen_lt hdot_cont continuous_const
  have hU₀_sub : U₀ ⊆ unitBall 2 := fun _ hx ↦ by
    rw [mem_unitBall_iff]; exact lt_trans hx (by norm_num)
  have hx₀_dot : x₀ ⬝ᵥ x₀ = 1 / 4 := by norm_num [x₀, dotProduct, Fin.sum_univ_two]
  have hx₀_mem : x₀ ∈ U₀ := by rw [Set.mem_ofPred_eq, hx₀_dot]; norm_num
  have hUS : upperSphereUnit '' U₀ ⊆ S := by
    rintro _ ⟨x, hxU, rfl⟩
    rw [Set.mem_ofPred_eq, inner_northPole_eq,
      upperSphereUnit_coe_of_le (mem_unitBall_iff.mp (hU₀_sub hxU)).le]
    change 3 / 5 ≤ (upperSphereLift x) (Fin.last 2)
    rw [upperSphereLift_last]
    have hx_lt : x ⬝ᵥ x < 16 / 25 := hxU
    exact Real.le_sqrt_of_sq_le (by linarith : (3 / 5 : ℝ) ^ 2 ≤ 1 - x ⬝ᵥ x)
  have hsupp_of : ∀ x ∈ S, ∃ m' ∈ Sstar, ∃ b > 0, IsSupportingHyperboloid κ S ρ x m' b ∧
      ∀ x' : Fin 2 → ℝ, x' ⬝ᵥ x' ≤ 16 / 25 → (x : E) = upperSphereLift x' →
        (m' : E) = upperSphereLift ((-3 / 4 : ℝ) • x') := by
    intro x hx
    set t : ℝ := ⟪(x : E), (e₀ : E)⟫_ℝ
    have ht_lo : 3 / 5 ≤ t := hx
    have hrad_pos : 0 < t ^ 2 + κ ^ 2 - 1 := by
      have : (3 / 5 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
      norm_num [κ]; linarith
    let b : ℝ := t + Real.sqrt (t ^ 2 + κ ^ 2 - 1)
    have hb_pos : 0 < b := add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    let mVec : E := κ⁻¹ • ((x : E) - b • (e₀ : E))
    have hm_norm : ‖mVec‖ = 1 := by
      have hsq : ‖mVec‖ ^ 2 = 1 := by
        have hb_eq : (b - t) ^ 2 = t ^ 2 + κ ^ 2 - 1 := by
          dsimp [b]; rw [add_sub_cancel_left]; exact Real.sq_sqrt hrad_pos.le
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real,
          norm_eq_of_mem_sphere x, one_pow, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere e₀,
          mul_one, sq_abs, inner_smul_right]
        have hcalc : κ⁻¹ ^ 2 * (1 - 2 * (b * t) + b ^ 2) = 1 := by
          have : 1 - 2 * (b * t) + b ^ 2 = (b - t) ^ 2 + (1 - t ^ 2) := by ring
          rw [this, hb_eq]; norm_num [κ]
        exact hcalc
      nlinarith [norm_nonneg mVec]
    let m' : UnitSphere 3 := ⟨mVec, mem_sphere_zero_iff_norm.mpr hm_norm⟩
    have hm'_dot : ⟪(m' : E), (e₀ : E)⟫_ℝ = (3 / 4 : ℝ) * Real.sqrt (t ^ 2 + κ ^ 2 - 1) := by
      change ⟪mVec, (e₀ : E)⟫_ℝ = _
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere e₀, one_pow, mul_one]
      change κ⁻¹ * (t - b) = _
      have : t - b = -Real.sqrt (t ^ 2 + κ ^ 2 - 1) := by dsimp [b]; ring
      rw [this]; norm_num [κ]
    have hm'_Sstar : m' ∈ Sstar := by
      rw [Set.mem_ofPred_eq, hm'_dot]
      have hsq : (16 / 15 : ℝ) ^ 2 ≤ t ^ 2 + κ ^ 2 - 1 := by
        have : (3 / 5 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
        norm_num [κ]; linarith
      linarith [Real.le_sqrt_of_sq_le hsq]
    have hsupp : IsSupportingHyperboloid κ S ρ x m' b := by
      refine ⟨hb_pos, ?_, fun y hy ↦ ?_⟩
      · have hden : 1 - κ * ⟪(m' : E), (x : E)⟫_ℝ = b * t := by
          change 1 - κ * ⟪κ⁻¹ • ((x : E) - b • (e₀ : E)), (x : E)⟫_ℝ = b * t
          rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (by norm_num [κ]), one_mul,
            inner_sub_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
            real_inner_smul_left]
          dsimp [t]; rw [real_inner_comm]; ring
        rw [hyperboloidRadius_def, hden, div_mul_eq_div_div, div_self hb_pos.ne']
      · have hty : 0 < ⟪(y : E), (e₀ : E)⟫_ℝ := lt_of_lt_of_le (by norm_num) hy
        have hden_pos : 0 < 1 - κ * ⟪(m' : E), (y : E)⟫_ℝ :=
          one_sub_mul_inner_pos_of_inv_add_le (ε := ε) (by norm_num [κ]) (by norm_num [ε])
            (by rw [real_inner_comm]; exact hsep y hy m' hm'_Sstar)
        have hxy : ⟪(x : E), (y : E)⟫_ℝ ≤ 1 :=
          real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)
        have hden_ge : b * ⟪(y : E), (e₀ : E)⟫_ℝ ≤ 1 - κ * ⟪(m' : E), (y : E)⟫_ℝ := by
          change b * ⟪(y : E), (e₀ : E)⟫_ℝ ≤
            1 - κ * ⟪κ⁻¹ • ((x : E) - b • (e₀ : E)), (y : E)⟫_ℝ
          rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (by norm_num [κ]), one_mul,
            inner_sub_left, real_inner_smul_left, real_inner_comm (e₀ : E) (y : E)]
          linarith
        rw [hyperboloidRadius_def, div_le_div_iff₀ hden_pos hty]; nlinarith [hb_pos]
    refine ⟨m', hm'_Sstar, b, hb_pos, hsupp, fun x' hx' hxu ↦ ?_⟩
    have ht_eq : t = Real.sqrt (1 - x' ⬝ᵥ x') := by
      dsimp [t]; rw [inner_northPole_eq, hxu]
      change (upperSphereLift x') (Fin.last 2) = _
      rw [upperSphereLift_last]
    have hdot_smul : ((-3 / 4 : ℝ) • x') ⬝ᵥ ((-3 / 4 : ℝ) • x') = 9 / 16 * (x' ⬝ᵥ x') := by
      simp [dotProduct, Fin.sum_univ_two]; ring
    have hsq_eq : t ^ 2 + κ ^ 2 - 1 = (16 / 9 : ℝ) * (1 - ((-3 / 4 : ℝ) • x') ⬝ᵥ
        ((-3 / 4 : ℝ) • x')) := by
      rw [ht_eq, Real.sq_sqrt (by linarith), hdot_smul]; norm_num [κ]; ring
    have hsqrt_eq : Real.sqrt (t ^ 2 + κ ^ 2 - 1) =
        (4 / 3 : ℝ) * Real.sqrt (1 - ((-3 / 4 : ℝ) • x') ⬝ᵥ ((-3 / 4 : ℝ) • x')) := by
      rw [hsq_eq, Real.sqrt_mul (by norm_num),
        show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    change mVec = _
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change κ⁻¹ * ((x : E) (Fin.last 2) - b * (e₀ : E) (Fin.last 2)) = _
      rw [hxu, upperSphereLift_last, northPole_coe, liftVec_last, mul_one, upperSphereLift_last]
      have htb : Real.sqrt (1 - x' ⬝ᵥ x') - b = -Real.sqrt (t ^ 2 + κ ^ 2 - 1) := by
        dsimp [b]; rw [ht_eq]; ring
      rw [htb, hsqrt_eq]; norm_num [κ]; ring
    · change κ⁻¹ * ((x : E) (Fin.castSucc j) - b * (e₀ : E) (Fin.castSucc j)) = _
      rw [hxu, upperSphereLift_castSucc, northPole_coe, liftVec_castSucc, Pi.zero_apply,
        mul_zero, sub_zero, upperSphereLift_castSucc, Pi.smul_apply, smul_eq_mul]
      norm_num [κ]
  have hrefr : IsHyperboloidRefractor κ S Sstar ρ := by
    refine ⟨ContinuousOn.div continuousOn_const
        ((continuous_subtype_val.inner continuous_const).continuousOn) fun x hx ↦ ?_,
      fun x hx ↦ ?_⟩
    · have hx' : (3 / 5 : ℝ) ≤ ⟪(x : E), (e₀ : E)⟫_ℝ := hx; linarith
    · obtain ⟨m', hm', b, _, hsupp, _⟩ := hsupp_of x hx; exact ⟨m', hm', b, hsupp⟩
  have hsol : IsHyperboloidWeakSolution κ σ α β S Sstar f μ ρ := by
    refine ⟨hrefr, fun ω' hω'_meas hω'_sub ↦ ?_⟩
    let A : Set (Fin 2 → ℝ) := {y | y ⬝ᵥ y ≤ 9 / 25} ∩ (upperSphereUnit ⁻¹' ω')
    let B : Set (Fin 2 → ℝ) := (fun y : Fin 2 → ℝ ↦ (-4 / 3 : ℝ) • y) '' A
    have hA_meas : MeasurableSet A :=
      (isClosed_le hdot_cont continuous_const).measurableSet.inter
        (hω'_meas.preimage (continuous_hemisphereUnit 1 (by norm_num)).measurable)
    have hA_sub : A ⊆ unitBall 2 := fun _ hy ↦ by
      rw [mem_unitBall_iff]; exact lt_of_le_of_lt hy.1 (by norm_num)
    have hB_sub : B ⊆ unitBall 2 := by
      rintro _ ⟨y, hy, rfl⟩
      have hdot : ((-4 / 3 : ℝ) • y) ⬝ᵥ ((-4 / 3 : ℝ) • y) = 16 / 9 * (y ⬝ᵥ y) := by
        simp [dotProduct, Fin.sum_univ_two]; ring
      have hy_le : y ⬝ᵥ y ≤ 9 / 25 := hy.1
      rw [mem_unitBall_iff, hdot]; linarith
    have hL_deriv : ∀ y : Fin 2 → ℝ, HasFDerivAt (fun v : Fin 2 → ℝ ↦ (-4 / 3 : ℝ) • v)
        ((-4 / 3 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) y := fun y ↦
      (hasFDerivAt_id y).const_smul (-4 / 3 : ℝ)
    have hL_inj : Function.Injective (fun v : Fin 2 → ℝ ↦ (-4 / 3 : ℝ) • v) :=
      smul_right_injective (Fin 2 → ℝ) (by norm_num)
    have hB_meas : MeasurableSet B :=
      measurable_image_of_fderivWithin hA_meas (fun y _ ↦ (hL_deriv y).hasFDerivWithinAt)
        hL_inj.injOn
    have hLiftA_eq : hemisphereLiftSet 1 A = ω' := by
      ext u; constructor
      · rintro ⟨huH, hyA⟩
        rw [← (eq_hemisphereUnit_sphereProj (by norm_num) huH).2.2]; exact hyA.2
      · intro huω
        have huSstar := hω'_sub huω
        have hu_last : 4 / 5 ≤ (u : E) (Fin.last 2) := by
          change 4 / 5 ≤ (u : E) 2; rw [← inner_northPole_eq]; exact huSstar
        have huH : u ∈ hemisphereSet 2 1 := by rw [mem_hemisphereSet_iff, one_mul]; linarith
        refine ⟨huH, ?_, ?_⟩
        · change sphereProj u ⬝ᵥ sphereProj u ≤ 9 / 25
          have hsq := sphereProj_sq_add_last_sq u
          have : (4 / 5 : ℝ) ^ 2 ≤ ((u : E) (Fin.last 2)) ^ 2 := by nlinarith
          linarith
        · rw [Set.mem_preimage, upperSphereUnit_eq,
            (eq_hemisphereUnit_sphereProj (sgn := 1) (by norm_num) huH).2.2]
          exact huω
    have hLiftB_sub : hemisphereLiftSet 1 B ⊆ hyperboloidTraceMap κ S Sstar ρ ω' := by
      rintro u ⟨huH, y, hyA, hxy⟩
      have hsp := eq_hemisphereUnit_sphereProj (by norm_num) huH
      have hu_eq : u = upperSphereUnit (sphereProj u) := hsp.2.2.symm
      have hx_le : sphereProj u ⬝ᵥ sphereProj u ≤ 16 / 25 := by
        rw [← hxy]
        have hdot : ((-4 / 3 : ℝ) • y) ⬝ᵥ ((-4 / 3 : ℝ) • y) = 16 / 9 * (y ⬝ᵥ y) := by
          simp [dotProduct, Fin.sum_univ_two]; ring
        have hy_le : y ⬝ᵥ y ≤ 9 / 25 := hyA.1
        rw [hdot]; linarith
      have huS : u ∈ S := by
        rw [Set.mem_ofPred_eq, inner_northPole_eq, hu_eq, upperSphereUnit_coe_of_le (hsp.1).le]
        change 3 / 5 ≤ (upperSphereLift (sphereProj u)) (Fin.last 2)
        rw [upperSphereLift_last]
        exact Real.le_sqrt_of_sq_le (by linarith)
      obtain ⟨m', hm', b, _, hsupp, hm_eq⟩ := hsupp_of u huS
      refine ⟨huS, m', ?_, hm', b, hsupp⟩
      have hm'_lift := hm_eq (sphereProj u) hx_le ((hsp.2.1).trans (hemisphereLift_one _))
      have hy_smul : (-3 / 4 : ℝ) • sphereProj u = y := by rw [← hxy, smul_smul]; norm_num
      have hm'_eq : m' = upperSphereUnit y := Subtype.ext (by
        rw [hm'_lift, hy_smul, upperSphereUnit_coe_of_le (mem_unitBall_iff.mp (hA_sub hyA)).le])
      exact hm'_eq ▸ hyA.2
    have hC_val : fresnelBoundLtNegOne κ σ ε = 1 / 49 := by
      rw [fresnelBoundLtNegOne_def, fresnelP_def, fresnelQ_def]; norm_num [κ, σ, ε]
    have hμ_eq : μ ω' = ENNReal.ofReal ((sphereMeasure 3).real ω') := by
      rw [withDensity_apply _ hω'_meas, Measure.restrict_restrict_of_subset hω'_sub]
      simp [g, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hG_ge : (sphereMeasure 3).real ω' ≤
        hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f ω' := by
      have h1_int : IntegrableOn (fun _ : UnitSphere 3 ↦ (1 : ℝ)) ω' (sphereMeasure 3) :=
        integrableOn_const (measure_ne_top _ _)
      have hω_real : (sphereMeasure 3).real ω' = ∫ y in A, 1 / Real.sqrt (1 - y ⬝ᵥ y) := by
        rw [← mul_one ((sphereMeasure 3).real ω'), ← smul_eq_mul,
          ← setIntegral_const (μ := sphereMeasure 3) (s := ω') (c := (1 : ℝ)), ← hLiftA_eq,
          setIntegral_hemisphereLiftSet (by norm_num) hA_sub hA_meas
            (hLiftA_eq.symm ▸ h1_int.aestronglyMeasurable)]
        exact setIntegral_congr_fun hA_meas fun _ _ ↦ by rw [mul_one]
      have ht_ge : ∀ x ∈ S, 48 / 49 ≤ hyperboloidFresnelTransmit κ σ α β S Sstar ρ x := by
        intro x hx
        have hb := (hyperboloidFresnel_bounds (κ := κ) (σ := σ) (ε := ε) (α := α) (β := β)
          (by norm_num [κ]) (by norm_num [σ]) (by norm_num [ε]) (by norm_num [α]) (by norm_num [β])
          (by norm_num [α, β]) ⟨x, hx⟩ hsep hrefr).2.2 x hx
        have h1C : 1 - fresnelBoundLtNegOne κ σ ε ≤
            hyperboloidFresnelTransmit κ σ α β S Sstar ρ x := hb.2.1
        rw [hC_val] at h1C; linarith
      have hft_int : IntegrableOn (fun x ↦ f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ x)
          (hyperboloidTraceMap κ S Sstar ρ ω') (sphereMeasure 3) :=
        (integrableOn_mul_hyperboloidFresnelTransmit (by norm_num [κ]) (by norm_num [σ])
          (by norm_num [ε]) (by norm_num [α]) (by norm_num [β]) (by norm_num [α, β]) hS_comp
          hSstar_closed (sphereMeasure_cap_diff_interior (by norm_num) e₀ (3 / 5)) hsep
          hrefr (integrableOn_const (measure_ne_top _ _))).mono_set
          (hyperboloidTraceMap_subset κ S Sstar ρ ω')
      have hft_nn : 0 ≤ᵐ[(sphereMeasure 3).restrict (hyperboloidTraceMap κ S Sstar ρ ω')]
          fun x ↦ f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ x :=
        ae_nonneg_mul_hyperboloidFresnelTransmit (by norm_num [κ]) (by norm_num [σ])
          (by norm_num [ε]) (by norm_num [α]) (by norm_num [β]) (by norm_num [α, β]) hS_comp
          hsep hrefr (fun _ _ ↦ by norm_num [f]) ω'
      have hB_int : IntegrableOn (fun _ : UnitSphere 3 ↦ (48 / 49 : ℝ))
          (hemisphereLiftSet 1 B) (sphereMeasure 3) := integrableOn_const (measure_ne_top _ _)
      have hG_lb : ∫ u in hemisphereLiftSet 1 B, (48 / 49 : ℝ) ∂(sphereMeasure 3) ≤
          hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f ω' := by
        rw [hyperboloidRefractorMeasureVal_def]
        refine (setIntegral_mono_on hB_int (hft_int.mono_set hLiftB_sub)
          (measurableSet_hemisphereLiftSet 1 hB_meas) fun x hx ↦ ?_).trans
          (setIntegral_mono_set hft_int hft_nn (Eventually.of_forall hLiftB_sub))
        have hxT := hLiftB_sub hx; dsimp [f]; rw [one_mul]; exact ht_ge x hxT.1
      have hB_cov : ∫ u in hemisphereLiftSet 1 B, (48 / 49 : ℝ) ∂(sphereMeasure 3) =
          ∫ y in A, (16 / 9 : ℝ) * ((1 / Real.sqrt (1 - ((-4 / 3 : ℝ) • y) ⬝ᵥ
            ((-4 / 3 : ℝ) • y))) * (48 / 49)) := by
        rw [setIntegral_hemisphereLiftSet (by norm_num) hB_sub hB_meas hB_int.aestronglyMeasurable]
        rw [show B = (fun y : Fin 2 → ℝ ↦ (-4 / 3 : ℝ) • y) '' A from rfl,
          integral_image_eq_integral_abs_det_fderiv_smul volume hA_meas
            (fun y _ ↦ (hL_deriv y).hasFDerivWithinAt) hL_inj.injOn]
        refine setIntegral_congr_fun hA_meas fun y _ ↦ ?_
        have hdet : |((-4 / 3 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).det| = 16 / 9 := by
          rw [ContinuousLinearMap.det]
          change |LinearMap.det ((-4 / 3 : ℝ) • LinearMap.id)| = 16 / 9
          rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]; norm_num
        rw [hdet, smul_eq_mul]
      have hA_fin : volume A ≠ ⊤ := by
        have hsub : A ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 1 := fun y hy ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          intro i; rw [Real.norm_eq_abs, abs_le]
          have hle : y ⬝ᵥ y ≤ 9 / 25 := hy.1
          rw [dotProduct, Fin.sum_univ_two] at hle
          fin_cases i <;> dsimp <;> constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        exact (measure_mono hsub).trans_lt measure_closedBall_lt_top |>.ne
      have hIntA : IntegrableOn (fun y : Fin 2 → ℝ ↦ 1 / Real.sqrt (1 - y ⬝ᵥ y)) A volume := by
        refine Integrable.mono' (integrableOn_const hA_fin :
            IntegrableOn (fun _ : Fin 2 → ℝ ↦ (5 / 4 : ℝ)) A volume)
          (measurable_const.div (continuous_const.sub hdot_cont).sqrt.measurable
            ).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hA_meas] with y hy
        have hy_le : y ⬝ᵥ y ≤ 9 / 25 := hy.1
        have h1y : (4 / 5 : ℝ) ≤ Real.sqrt (1 - y ⬝ᵥ y) :=
          Real.le_sqrt_of_sq_le (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
        linarith
      have hIntA2 : IntegrableOn (fun y : Fin 2 → ℝ ↦ (16 / 9 : ℝ) *
          ((1 / Real.sqrt (1 - ((-4 / 3 : ℝ) • y) ⬝ᵥ ((-4 / 3 : ℝ) • y))) * (48 / 49))) A
          volume := by
        refine Integrable.mono' (integrableOn_const hA_fin :
            IntegrableOn (fun _ : Fin 2 → ℝ ↦ (16 / 9 : ℝ) * ((5 / 3) * (48 / 49))) A volume)
          ((measurable_const.mul ((measurable_const.div (continuous_const.sub
            (hdot_cont.comp (continuous_const_smul (-4 / 3 : ℝ)))).sqrt.measurable).mul
            measurable_const))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hA_meas] with y hy
        have hy_le : y ⬝ᵥ y ≤ 9 / 25 := hy.1
        have hdot : ((-4 / 3 : ℝ) • y) ⬝ᵥ ((-4 / 3 : ℝ) • y) = 16 / 9 * (y ⬝ᵥ y) := by
          simp [dotProduct, Fin.sum_univ_two]; ring
        have hsq : (3 / 5 : ℝ) ≤ Real.sqrt (1 - ((-4 / 3 : ℝ) • y) ⬝ᵥ ((-4 / 3 : ℝ) • y)) := by
          rw [hdot]; exact Real.le_sqrt_of_sq_le (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by norm_num)) (by norm_num)
        rw [div_le_iff₀ (by linarith)]; linarith
      have hpt_le : ∀ y ∈ A, 1 / Real.sqrt (1 - y ⬝ᵥ y) ≤ (16 / 9 : ℝ) *
          ((1 / Real.sqrt (1 - ((-4 / 3 : ℝ) • y) ⬝ᵥ ((-4 / 3 : ℝ) • y))) * (48 / 49)) := by
        intro y hy
        have hy_le : y ⬝ᵥ y ≤ 9 / 25 := hy.1
        have hdot : ((-4 / 3 : ℝ) • y) ⬝ᵥ ((-4 / 3 : ℝ) • y) = 16 / 9 * (y ⬝ᵥ y) := by
          simp [dotProduct, Fin.sum_univ_two]; ring
        have hy_nn : 0 ≤ y ⬝ᵥ y := by
          rw [dotProduct, Fin.sum_univ_two]
          exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
        have h1_pos : 0 < Real.sqrt (1 - ((-4 / 3 : ℝ) • y) ⬝ᵥ ((-4 / 3 : ℝ) • y)) := by
          rw [hdot]; exact Real.sqrt_pos.mpr (by linarith)
        have h2_le : Real.sqrt (1 - ((-4 / 3 : ℝ) • y) ⬝ᵥ ((-4 / 3 : ℝ) • y)) ≤
            Real.sqrt (1 - y ⬝ᵥ y) := by
          rw [hdot]; exact Real.sqrt_le_sqrt (by linarith)
        have hinv : 1 / Real.sqrt (1 - y ⬝ᵥ y) ≤
            1 / Real.sqrt (1 - ((-4 / 3 : ℝ) • y) ⬝ᵥ ((-4 / 3 : ℝ) • y)) :=
          one_div_le_one_div_of_le h1_pos h2_le
        have h1_nn : 0 ≤ 1 / Real.sqrt (1 - ((-4 / 3 : ℝ) • y) ⬝ᵥ ((-4 / 3 : ℝ) • y)) := by
          positivity
        linarith
      calc (sphereMeasure 3).real ω'
          = ∫ y in A, 1 / Real.sqrt (1 - y ⬝ᵥ y) := hω_real
        _ ≤ ∫ y in A, (16 / 9 : ℝ) * ((1 / Real.sqrt (1 - ((-4 / 3 : ℝ) • y) ⬝ᵥ
              ((-4 / 3 : ℝ) • y))) * (48 / 49)) := setIntegral_mono_on hIntA hIntA2 hA_meas hpt_le
        _ = ∫ u in hemisphereLiftSet 1 B, (48 / 49 : ℝ) ∂(sphereMeasure 3) := hB_cov.symm
        _ ≤ hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f ω' := hG_lb
    rw [hμ_eq]; exact ENNReal.ofReal_le_ofReal hG_ge
  have hρ_ev : ρChart =ᶠ[𝓝 x₀] fun x : Fin 2 → ℝ ↦ (Real.sqrt (1 - x ⬝ᵥ x))⁻¹ := by
    filter_upwards [hU₀_open.mem_nhds hx₀_mem] with x hxU
    dsimp [ρChart, ρ]
    rw [inner_northPole_eq, upperSphereUnit_coe_of_le (mem_unitBall_iff.mp (hU₀_sub hxU)).le]
    change 1 / (upperSphereLift x) (Fin.last 2) = (Real.sqrt (1 - x ⬝ᵥ x))⁻¹
    rw [upperSphereLift_last, one_div]
  have h1x_c : ContDiffAt ℝ 2 (fun x : Fin 2 → ℝ ↦ 1 - x ⬝ᵥ x) x₀ := by
    have h0 : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ 1 - (x 0 ^ 2 + x 1 ^ 2)) :=
      (contDiff_const (c := (1 : ℝ))).sub
        (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).pow 2).add
          ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).pow 2))
    exact h0.contDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp [dotProduct, Fin.sum_univ_two, sq])
  have hsqrt_c : ContDiffAt ℝ 2 (fun x : Fin 2 → ℝ ↦ Real.sqrt (1 - x ⬝ᵥ x)) x₀ :=
    h1x_c.sqrt (by rw [hx₀_dot]; norm_num)
  have hρ_c2 : ContDiffAt ℝ 2 ρChart x₀ :=
    (hsqrt_c.inv (Real.sqrt_pos.mpr (by rw [hx₀_dot]; norm_num)).ne').congr_of_eventuallyEq hρ_ev
  have hp_eq : p = ((3 / 4 : ℝ) * Real.sqrt (3 / 4))⁻¹ • x₀ := by
    have h1x_d : HasFDerivAt (fun x : Fin 2 → ℝ ↦ 1 - x ⬝ᵥ x) ((-2 : ℝ) • dotProductCLM x₀) x₀ := by
      have h1 := (hasFDerivAt_dotProduct_self x₀).const_sub 1
      convert h1 using 1; ext v; simp
    have hsqrt_d : HasFDerivAt (fun x : Fin 2 → ℝ ↦ Real.sqrt (1 - x ⬝ᵥ x))
        (-(Real.sqrt (3 / 4))⁻¹ • dotProductCLM x₀) x₀ := by
      have hs := (Real.hasDerivAt_sqrt (by rw [hx₀_dot]; norm_num)).hasFDerivAt.comp x₀ h1x_d
      convert hs using 1
      · rfl
      · ext v
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, dotProductCLM_apply, smul_eq_mul, hx₀_dot]
        rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
        have hs0 : Real.sqrt (3 / 4) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs0]
    have hinv_d : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (Real.sqrt (1 - x ⬝ᵥ x))⁻¹)
        (((3 / 4 : ℝ) * Real.sqrt (3 / 4))⁻¹ • dotProductCLM x₀) x₀ := by
      have hi := (hasDerivAt_inv
        (Real.sqrt_pos.mpr (by rw [hx₀_dot]; norm_num)).ne').hasFDerivAt.comp x₀ hsqrt_d
      convert hi using 1
      · rfl
      · ext v
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, dotProductCLM_apply, smul_eq_mul, hx₀_dot]
        have hsq : Real.sqrt (3 / 4) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
        have hs0 : Real.sqrt (3 / 4) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
        field_simp [hs0]; rw [hsq]; ring
    ext i
    rw [show p = coordGrad ρChart x₀ from rfl, coordGrad_apply, hρ_ev.fderiv_eq, hinv_d.fderiv]
    simp [dotProductCLM_apply, dotProduct_single]
  have hzero_vec : (ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p = 0 := by
    have hval : ρChart x₀ = (Real.sqrt (3 / 4))⁻¹ := by
      rw [hρ_ev.eq_of_nhds, hx₀_dot]; norm_num
    rw [hp_eq, hval, hx₀_dot, ← sub_smul]
    have hcoef : (Real.sqrt (3 / 4))⁻¹ / (1 - 1 / 4) - (3 / 4 * Real.sqrt (3 / 4))⁻¹ = 0 := by
      have : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
      rw [this, div_eq_mul_inv, mul_inv, mul_comm]; ring
    rw [hcoef, zero_smul]
  have hden : 1 - h⁻¹ * ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph ≠ 0 := by
    rw [hzero_vec, zero_dotProduct, mul_zero, sub_zero]; norm_num
  have hT₀_mem := hyperboloidDirAt_mem hrefr (hUS ⟨x₀, hx₀_mem, rfl⟩)
  have hT₀_last_pos : 0 < (T₀ : E) (Fin.last 2) := by
    have h45 : 4 / 5 ≤ (T₀ : E) 2 := by rw [← inner_northPole_eq]; exact hT₀_mem.1
    change 0 < (T₀ : E) 2; linarith
  have hT₀_eq : (T₀ : E) = refractorMap κ ρChart x₀ :=
    (isHyperboloidRefractor_eq_refractorMap (by norm_num [κ]) (by norm_num [ε]) hU₀_open hU₀_sub
      hx₀_mem hUS (hρ_c2.differentiableAt (by norm_num))
      (hrefr.pos (by norm_num [κ]) (by norm_num [ε]) hsep (hUS ⟨x₀, hx₀_mem, rfl⟩))
      (hsep _ (hUS ⟨x₀, hx₀_mem, rfl⟩) _ hT₀_mem.1) hT₀_mem.2.choose_spec).1
  have hω_ne : ω ≠ 0 := by
    intro hω0
    have hlast := congrArg (fun v : E ↦ v (Fin.last 2)) hT₀_eq
    rw [refractorMap_def,
      refractDir_upperSphere_last κ _ (mem_unitBall_iff.mp (hU₀_sub hx₀_mem)).le] at hlast
    change (T₀ : E) (Fin.last 2) = κ⁻¹ * ω * Real.sqrt (1 - x₀ ⬝ᵥ x₀) at hlast
    rw [hω0, mul_zero, zero_mul] at hlast
    linarith [hT₀_last_pos]
  have hf_int : IntegrableOn f S (sphereMeasure 3) := integrableOn_const (measure_ne_top _ _)
  have hg_int : IntegrableOn g Sstar (sphereMeasure 3) := integrableOn_const (measure_ne_top _ _)
  refine ⟨hS_comp, hSstar_closed, hSstar_null, hsep, hx₀_mem, hU₀_sub, hUS, hsol, hρ_c2, hω_ne,
    hden, mongeAmpere_of_isHyperboloidWeakSolution (by norm_num) (by norm_num [κ]) (by norm_num [σ])
      (by norm_num [ε]) (by norm_num [α]) (by norm_num [β]) (by norm_num [α, β]) hS_comp
      hSstar_closed hSstar_null hsep hU₀_open hU₀_sub hx₀_mem hUS hρ_c2 hden
      (fun _ _ ↦ by norm_num [f]) continuousAt_const hf_int (fun _ _ ↦ by norm_num [g]) hg_int
      (fun _ _ ↦ ⟨by norm_num [g], continuousAt_const⟩) hsol⟩

/-- Intended-domain benchmark on `S² = UnitSphere 3` (`κ = -1 / 2`, `ρ ≡ 1`, `x₀ = (1 / 2, 0)`)
verifying every hypothesis of `mongeAmpere_of_isEllipsoidWeakSolution` and exact equality
`|det(D²ρ + C⁻¹ B)| = 4 / 27` matching the repaired Monge–Ampère bound. -/
theorem benchmark_mongeAmpere_ellipsoid_s2 :
    let e₀ : UnitSphere 3 := upperSphereUnit (0 : Fin 2 → ℝ)
    let S : Set (UnitSphere 3) := {u | 4 / 5 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
      (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
    let Sstar : Set (UnitSphere 3) := S
    let κ : ℝ := -1 / 2; let σ : ℝ := 1; let ε : ℝ := 1 / 2
    let α : ℝ := 1 / 2; let β : ℝ := 1 / 2
    let U₀ : Set (Fin 2 → ℝ) := {x | x ⬝ᵥ x < 9 / 25}
    let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    let f : UnitSphere 3 → ℝ := fun _ ↦ 1; let g : UnitSphere 3 → ℝ := fun _ ↦ 1
    let ρ : UnitSphere 3 → ℝ := fun _ ↦ 1
    let μ := ((sphereMeasure 3).restrict Sstar).withDensity (fun u ↦ ENNReal.ofReal (g u))
    let ρChart : (Fin 2 → ℝ) → ℝ := fun x ↦ ρ (upperSphereUnit x)
    let p := coordGrad ρChart x₀; let h := refractorAuxH κ x₀ (ρChart x₀) p
    let ω := refractorAuxOmega κ x₀ (ρChart x₀) p; let dph := refractorGradPH κ x₀ (ρChart x₀) p
    let B := refractorMatB x₀ p (refractorGradXH κ x₀ (ρChart x₀) p) (ρChart x₀) h
      (refractorDerivZH κ x₀ (ρChart x₀) p)
    let CInv := refractorMatCInv x₀ p dph (ρChart x₀) h
    let X₀ := upperSphereUnit x₀; let T₀ := ellipsoidDirAt κ S Sstar ρ X₀
    IsCompact S ∧ IsClosed Sstar ∧ sphereMeasure 3 (Sstar \ interior Sstar) = 0 ∧
      (∀ x ∈ S, ∀ m' ∈ Sstar, κ + ε ≤
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (m' : EuclideanSpace ℝ (Fin 3))⟫_ℝ) ∧
      x₀ ∈ U₀ ∧ U₀ ⊆ unitBall 2 ∧ upperSphereUnit '' U₀ ⊆ S ∧
      IsEllipsoidWeakSolution κ σ α β S Sstar f μ ρ ∧
      ContDiffAt ℝ 2 ρChart x₀ ∧ ω ≠ 0 ∧
      1 - h⁻¹ * ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph ≠ 0 ∧
      |(coordHessian ρChart x₀ + CInv * B).det| = 4 / 27 ∧
      f X₀ * ellipsoidFresnelTransmit κ σ α β S Sstar ρ X₀ * |κ| ^ (2 - 1) * |ω| /
        (g T₀ * (1 - x₀ ⬝ᵥ x₀) * h ^ 2 *
          |1 - h⁻¹ * ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph|) = 4 / 27 := by
  intro e₀ S Sstar κ σ ε α β U₀ x₀ f g ρ μ ρChart p h ω dph B CInv X₀ T₀
  let E := EuclideanSpace ℝ (Fin 3)
  have hS_closed : IsClosed S :=
    isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)
  have hS_comp : IsCompact S := hS_closed.isCompact
  have hSstar_null : sphereMeasure 3 (Sstar \ interior Sstar) = 0 :=
    sphereMeasure_cap_diff_interior (by norm_num) e₀ (4 / 5)
  have hsep : ∀ x ∈ S, ∀ m' ∈ Sstar, κ + ε ≤ ⟪(x : E), (m' : E)⟫_ℝ := by
    intro x hx m' hm'
    have h0 : κ + ε = 0 := by norm_num [κ, ε]
    linarith [inner_ge_of_cap_4_5 hx hm']
  have hdot_cont : Continuous (fun x : Fin 2 → ℝ ↦ x ⬝ᵥ x) :=
    continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_dotProduct continuousAt_id continuousAt_id
  have hU₀_open : IsOpen U₀ := isOpen_lt hdot_cont continuous_const
  have hU₀_sub : U₀ ⊆ unitBall 2 := fun _ hx ↦ by
    rw [mem_unitBall_iff]; exact lt_trans hx (by norm_num)
  have hx₀_dot : x₀ ⬝ᵥ x₀ = 1 / 4 := by norm_num [x₀, dotProduct, Fin.sum_univ_two]
  have hx₀_mem : x₀ ∈ U₀ := by rw [Set.mem_ofPred_eq, hx₀_dot]; norm_num
  have hUS : upperSphereUnit '' U₀ ⊆ S := by
    rintro _ ⟨x, hxU, rfl⟩
    rw [Set.mem_ofPred_eq, inner_northPole_eq,
      upperSphereUnit_coe_of_le (mem_unitBall_iff.mp (hU₀_sub hxU)).le]
    change 4 / 5 ≤ (upperSphereLift x) (Fin.last 2)
    rw [upperSphereLift_last]
    have hx_lt : x ⬝ᵥ x < 9 / 25 := hxU
    exact Real.le_sqrt_of_sq_le (by linarith : (4 / 5 : ℝ) ^ 2 ≤ 1 - x ⬝ᵥ x)
  have hsupp_self : ∀ z ∈ S, IsSupportingEllipsoid κ S ρ z z (3 / 2) := fun z _ ↦
    ⟨by norm_num, by rw [ellipsoidRadius_def, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere, one_pow]; norm_num [κ, ρ], fun y _ ↦ by
      have hden_pos := one_sub_mul_inner_pos_of_neg_one_lt_unit
        (by norm_num [κ] : -1 < κ) (by norm_num [κ] : κ < 0) z y
      dsimp only [ρ]; rw [ellipsoidRadius_def]
      exact (one_le_div hden_pos).mpr
        ((one_sub_mul_inner_le (by norm_num [κ] : κ < 0) z y).trans_eq (by norm_num [κ]))⟩
  have hrefr : IsEllipsoidRefractor κ S Sstar ρ :=
    ⟨continuousOn_const, fun z hz ↦ ⟨z, hz, 3 / 2, hsupp_self z hz⟩⟩
  have hrefMap_eq : ∀ y ∈ S, ∀ m' ∈ ellipsoidRefractorMap κ S Sstar ρ y, m' = y := by
    intro y _ m' ⟨hm'S, b', hb'⟩
    have hb'_eq := supporting_ellipsoid_b_eq (by norm_num [κ]) (by norm_num [κ]) hb'
    have hm'_le := hb'.2.2 m' hm'S
    rw [ellipsoidRadius_def, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere m', one_pow,
      le_div_iff₀ (by norm_num [κ] : (0 : ℝ) < 1 - κ * 1)] at hm'_le
    have hinner_ge : 1 ≤ ⟪(m' : E), (y : E)⟫_ℝ := by simp only [ρ, κ] at hb'_eq hm'_le; linarith
    have hsq : ‖(m' : E) - (y : E)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere m', norm_eq_of_mem_sphere y, one_pow]; linarith
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by nlinarith [norm_nonneg ((m' : E) - (y : E))]) (norm_nonneg _))))
  have hDir_eq : ∀ y ∈ S, ellipsoidDirAt κ S Sstar ρ y = y := fun y hy ↦
    hrefMap_eq y hy _ (ellipsoidDirAt_mem_of_isEllipsoidRefractor hrefr hy)
  have htrans_eq : ∀ y ∈ S, ellipsoidFresnelTransmit κ σ α β S Sstar ρ y = 1 := fun y hy ↦ by
    rw [ellipsoidFresnelTransmit_def, hDir_eq y hy, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere y, one_pow, fresnelTransmit_def, fresnelReflect_def,
      fresnelP_one (by norm_num [κ]), fresnelQ_one (by norm_num [κ])]
    norm_num [σ]
  have hsol : IsEllipsoidWeakSolution κ σ α β S Sstar f μ ρ := by
    refine ⟨hrefr, fun ω' hω'_meas hω'_sub ↦ ?_⟩
    have htr_eq : ellipsoidTraceMap κ S Sstar ρ ω' = ω' := by
      ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨hzS, m', hm'ω', hm'ref⟩ := (mem_ellipsoidTraceMap_iff ..).mp hz
        rwa [← hrefMap_eq z hzS m' hm'ref]
      · exact (mem_ellipsoidTraceMap_iff ..).mpr
          ⟨hω'_sub hz, z, hz, hω'_sub hz, 3 / 2, hsupp_self z (hω'_sub hz)⟩
    have hμ_eq : μ ω' = sphereMeasure 3 ω' := by
      simp only [μ]; rw [withDensity_apply _ hω'_meas, Measure.restrict_restrict_of_subset hω'_sub]
      simp [g]
    have hval_eq : ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f ω' =
        (sphereMeasure 3).real ω' := by
      rw [ellipsoidRefractorMeasureVal_def, htr_eq, setIntegral_congr_fun hω'_meas fun z hz ↦ by
        rw [htrans_eq z (hω'_sub hz), one_mul]]
      simp [Measure.real_def]
    rw [hμ_eq, hval_eq, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hp_all : ∀ x : Fin 2 → ℝ, coordGrad ρChart x = 0 := fun x ↦ funext fun i ↦ by
    rw [coordGrad_apply]; simp [ρChart, ρ]
  have hp0 : p = 0 := hp_all x₀
  have hhess0 : coordHessian ρChart x₀ = 0 := by ext i j; rw [coordHessian_apply]; simp [hp_all]
  have hQ0 : normalRadicand x₀ (ρChart x₀) p = 1 := by
    rw [normalRadicand_def, hp0]; simp [ρChart, ρ]
  have ht0 : 0 < (ρChart x₀ / Real.sqrt (normalRadicand x₀ (ρChart x₀) p)) ^ 2 - (1 - κ ^ 2) := by
    rw [hQ0]; norm_num [ρChart, ρ, κ]
  have hh_val : h = 3 / 2 := by
    change refractorAuxH κ x₀ (ρChart x₀) p = 3 / 2
    rw [refractorAuxH_def, hQ0]; norm_num [ρChart, ρ, κ, refractionPhi_one]
  have hω_val : ω = -1 / 2 := by
    change refractorAuxOmega κ x₀ (ρChart x₀) p = -1 / 2
    rw [refractorAuxOmega_def, show refractorAuxH κ x₀ (ρChart x₀) p = 3 / 2 from hh_val, hp0]
    simp [ρChart, ρ]; norm_num
  obtain ⟨hdxh_eq, -, hdph_eq⟩ :=
    refractorAuxH_partials_eq (by norm_num [κ]) (by linarith [hQ0]) ht0
  have hdph0 : dph = 0 := by change refractorGradPH κ x₀ (ρChart x₀) p = 0; rw [hdph_eq, hp0]; simp
  have hdxh0 : refractorGradXH κ x₀ (ρChart x₀) p = 0 := by rw [hdxh_eq, hp0]; simp
  have ht_X₀ : ellipsoidFresnelTransmit κ σ α β S Sstar ρ X₀ = 1 :=
    htrans_eq X₀ (hUS ⟨x₀, hx₀_mem, rfl⟩)
  have hdet_eq : |(coordHessian ρChart x₀ + CInv * B).det| = 4 / 27 := by
    have hM_entry : ∀ i j : Fin 2, (coordHessian ρChart x₀ + CInv * B) i j =
        (if i = j then if i = 0 then (-4 / 9 : ℝ) else -1 / 3 else 0) := fun i j ↦ by
      rw [Matrix.add_apply, hhess0, Matrix.zero_apply, zero_add, Matrix.mul_apply, Fin.sum_univ_two]
      dsimp only [B, CInv]; rw [hdxh0, hp0, hdph0, hh_val]
      fin_cases i <;> fin_cases j <;>
        simp [refractorMatB_def, refractorMatCInv_def, refractorMatN_def,
          Matrix.smul_apply, Matrix.vecMulVec_apply, x₀, ρChart, ρ] <;> norm_num
    rw [Matrix.det_fin_two, hM_entry 0 0, hM_entry 0 1, hM_entry 1 0, hM_entry 1 1]
    norm_num
  refine ⟨hS_comp, hS_comp.isClosed, hSstar_null, hsep, hx₀_mem, hU₀_sub, hUS, hsol,
    contDiffAt_const, by rw [hω_val]; norm_num, by rw [hh_val, hp0, hdph0]; norm_num, hdet_eq, ?_⟩
  rw [hh_val, hω_val, hp0, hdph0, ht_X₀, hx₀_dot]; simp [κ, f, g, ρChart, ρ]; norm_num

end Papers.arxiv_2603_11092

end
