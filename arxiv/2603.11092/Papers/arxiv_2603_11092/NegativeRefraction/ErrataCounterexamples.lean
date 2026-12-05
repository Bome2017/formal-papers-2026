module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2603_11092.NegativeRefraction.EllipsoidExistence
public import Papers.arxiv_2603_11092.NegativeRefraction.HemisphereChart
public import Papers.arxiv_2603_11092.NegativeRefraction.HyperboloidExistence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Papers.arxiv_2603_11092.NegativeRefraction.Benchmarks

/-!
# Refractor-Level Counterexamples for Source Discrepancies (Section 2.1 and Propositions 3.1, 4.1)

Constructs explicit unit-sphere and spherical-cap refractor counterexamples documenting the
minor statement discrepancies in Section 2.1 and Propositions 3.1 and 4.1 of Haokun Sui and
Feida Jiang, *Far field refraction
problem with loss of energy in negative refractive index material* (`arXiv:2603.11092v1`):

* `counterexample_eq2_1_unsigned_sign`: non-normal Snell law triple on `UnitSphere 2` showing
  `n₁ * sin θ₁ ≠ n₂ * sin θ₂` while `n₁ * sin θ₁ = (-n₂) * sin θ₂`.
* `counterexample_prop3_1_hyperboloidRefractor`: genuine compact spherical-cap hyperboloid
  refractors on `UnitSphere 3` violating both `t_Γ(x) < 1` and `C_ε < t_Γ(x)`.
* `counterexample_prop4_1_ellipsoidRefractor`: genuine compact spherical-cap ellipsoid
  refractors on `UnitSphere 3` violating both `t_Γ(x) < 1` and `C_ε < t_Γ(x)`.

## Source correspondence

Documents formalization counterexamples for `manuscript.tex`
(`arXiv:2603.11092v1`, lines 138–141, 584–587, and 1048–1051).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Pointwise Topology

noncomputable section

namespace Papers.arxiv_2603_11092

private lemma radialHomog_inv_radius_diff {m₀ : UnitSphere 3} {κ : ℝ} {U : Set (UnitSphere 3)}
    {ρ : UnitSphere 3 → ℝ} (hρ_eq : ∀ x ∈ U, ρ x = 1 / (1 - κ * ⟪(m₀ : EuclideanSpace ℝ (Fin 3)),
      (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ)) {x₀ : UnitSphere 3} (hx₀ : x₀ ∈ U) (hU : IsOpen U) :
    DifferentiableAt ℝ (radialHomog (fun x ↦ (ρ x)⁻¹)) (x₀ : EuclideanSpace ℝ (Fin 3)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let V : Set E := Set.Ioi (0 : ℝ) • (Subtype.val '' U)
  have hV_open : IsOpen V := isOpen_Ioi.smul_sphere one_ne_zero (by simp) hU
  have hx₀V : (x₀ : E) ∈ V := ⟨1, Set.mem_Ioi.mpr one_pos, (x₀ : E), ⟨x₀, hx₀, rfl⟩, one_smul _ _⟩
  have hev : radialHomog (fun x ↦ (ρ x)⁻¹) =ᶠ[𝓝 (x₀ : E)]
      fun z : E ↦ (‖z‖ - κ * ⟪(m₀ : E), z⟫_ℝ) / 1 := by
    filter_upwards [hV_open.mem_nhds hx₀V] with z hz
    obtain ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩ := hz
    rw [radialHomog_smul_sphere _ hr y, hρ_eq y hy, one_div, inv_inv, div_one, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere y, mul_one, inner_smul_right]; ring
  exact (hasFDerivAt_norm_sub_inner (m₀ : E) κ 1
    (ne_zero_of_mem_unit_sphere x₀)).differentiableAt.congr_of_eventuallyEq hev

private lemma cap_4_5_interior_setup :
    let e₀ : UnitSphere 3 := upperSphereUnit (0 : Fin 2 → ℝ)
    let S : Set (UnitSphere 3) := {u | 4 / 5 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
      (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
    IsCompact S ∧ sphereMeasure 3 (S \ interior S) = 0 ∧ 0 < sphereMeasure 3 (interior S) ∧
      e₀ ∈ interior S ∧
      (∀ x ∈ S, ∀ m ∈ S, (0 : ℝ) ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)),
        (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ) := by
  intro e₀ S
  have hS_closed : IsClosed S :=
    isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)
  have he₀_int : e₀ ∈ interior S := interior_cap_mem_of_lt (by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀, one_pow]; norm_num)
  exact ⟨hS_closed.isCompact, sphereMeasure_cap_diff_interior (by norm_num) e₀ (4 / 5),
    isOpen_interior.measure_pos (sphereMeasure 3) ⟨e₀, he₀_int⟩, he₀_int,
    fun x hx m hm ↦ by linarith [inner_ge_of_cap_4_5 hx hm]⟩

private lemma disjoint_caps_setup (uS uStar : UnitSphere 3)
    (huS : (uS : EuclideanSpace ℝ (Fin 3)) = liftVec ![45 / 53, 0] (28 / 53))
    (huStar : (uStar : EuclideanSpace ℝ (Fin 3)) = liftVec ![-45 / 53, 0] (28 / 53)) :
    let S : Set (UnitSphere 3) := {u | 1 - 1 / 5000 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
      (uS : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
    let Sstar : Set (UnitSphere 3) := {m | 1 - 1 / 5000 ≤ ⟪(m : EuclideanSpace ℝ (Fin 3)),
      (uStar : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
    IsCompact S ∧ IsCompact Sstar ∧
      sphereMeasure 3 (S \ interior S) = 0 ∧ sphereMeasure 3 (Sstar \ interior Sstar) = 0 ∧
      0 < sphereMeasure 3 (interior S) ∧ 0 < sphereMeasure 3 (interior Sstar) ∧
      uS ∈ interior S ∧ uStar ∈ interior Sstar ∧
      ⟪(uS : EuclideanSpace ℝ (Fin 3)), (uStar : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -1241 / 2809 ∧
      (∀ x ∈ S, ∀ m ∈ Sstar, (-49 / 100 : ℝ) ≤
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ) := by
  intro S Sstar
  have hS_closed : IsClosed S :=
    isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)
  have hSstar_closed : IsClosed Sstar :=
    isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)
  have huS_int : uS ∈ interior S := interior_cap_mem_of_lt (by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere uS, one_pow]; norm_num)
  have huStar_int : uStar ∈ interior Sstar := interior_cap_mem_of_lt (by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere uStar, one_pow]; norm_num)
  have hinner_uu : ⟪(uS : EuclideanSpace ℝ (Fin 3)),
      (uStar : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -1241 / 2809 := by
    rw [huS, huStar, liftVec_inner]; norm_num [dotProduct]
  have hsep : ∀ x ∈ S, ∀ m ∈ Sstar, (-49 / 100 : ℝ) ≤
      ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ := fun x hx m hm ↦ by
    linarith [inner_ge_of_cap_symm hx hm, hinner_uu]
  exact ⟨hS_closed.isCompact, hSstar_closed.isCompact,
    sphereMeasure_cap_diff_interior (by norm_num) uS _,
    sphereMeasure_cap_diff_interior (by norm_num) uStar _,
    isOpen_interior.measure_pos (sphereMeasure 3) ⟨uS, huS_int⟩,
    isOpen_interior.measure_pos (sphereMeasure 3) ⟨uStar, huStar_int⟩,
    huS_int, huStar_int, hinner_uu, hsep⟩

/-- Counterexample on `UnitSphere 2` (`n₁ = 1 > 0`, `n₂ = -2 < 0`, `κ = -2`) to the literal
unsigned-angle equality `(2.1)` (`n₁ sin θ₁ = n₂ sin θ₂`): `SnellRefracts (-2) x m ν` holds
with `0 < sin θ₁` and `0 < sin θ₂`, so `n₁ sin θ₁ ≠ n₂ sin θ₂` while `n₁ sin θ₁ = (-n₂) sin θ₂`.
-/
theorem counterexample_eq2_1_unsigned_sign :
    ∃ (n₁ n₂ : ℝ) (x m ν : UnitSphere 2),
      0 < n₁ ∧ n₂ < 0 ∧ SnellRefracts (n₂ / n₁) x m ν ∧
      0 < Real.sin (Real.arccos ⟪(x : EuclideanSpace ℝ (Fin 2)),
        (ν : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ∧
      0 < Real.sin (Real.arccos ⟪(m : EuclideanSpace ℝ (Fin 2)),
        (ν : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ∧
      n₁ * Real.sin (Real.arccos ⟪(x : EuclideanSpace ℝ (Fin 2)),
        (ν : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ≠
        n₂ * Real.sin (Real.arccos ⟪(m : EuclideanSpace ℝ (Fin 2)),
          (ν : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ∧
      n₁ * Real.sin (Real.arccos ⟪(x : EuclideanSpace ℝ (Fin 2)),
        (ν : EuclideanSpace ℝ (Fin 2))⟫_ℝ) =
        (-n₂) * Real.sin (Real.arccos ⟪(m : EuclideanSpace ℝ (Fin 2)),
          (ν : EuclideanSpace ℝ (Fin 2))⟫_ℝ) := by
  let x : UnitSphere 2 := ⟨liftVec ![4 / 5] (3 / 5), mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖liftVec ![4 / 5] (3 / 5)‖ ^ 2 = 1 := by
      rw [liftVec_norm_sq]; norm_num [dotProduct]
    nlinarith [norm_nonneg (liftVec ![4 / 5] (3 / 5))])⟩
  let m : UnitSphere 2 := ⟨liftVec ![-2 / 5] (Real.sqrt 21 / 5), mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖liftVec ![-2 / 5] (Real.sqrt 21 / 5)‖ ^ 2 = 1 := by
      rw [liftVec_norm_sq, dotProduct, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [norm_nonneg (liftVec ![-2 / 5] (Real.sqrt 21 / 5))])⟩
  let ν : UnitSphere 2 := ⟨liftVec ![0] 1, mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖liftVec ![0] (1 : ℝ)‖ ^ 2 = 1 := by rw [liftVec_norm_sq]; norm_num [dotProduct]
    nlinarith [norm_nonneg (liftVec ![0] (1 : ℝ))])⟩
  have hsnell : SnellRefracts ((-2 : ℝ) / 1) x m ν := by
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ ⟪liftVec ![4 / 5] (3 / 5), liftVec ![0] 1⟫_ℝ
      rw [liftVec_inner]; norm_num [dotProduct]
    · change 0 ≤ ⟪liftVec ![-2 / 5] (Real.sqrt 21 / 5), liftVec ![0] 1⟫_ℝ
      rw [liftVec_inner]; simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, mul_zero,
        zero_add, mul_one]; positivity
    · have hxv : ⟪(x : EuclideanSpace ℝ (Fin 2)), (ν : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 3 / 5 := by
        change ⟪liftVec ![4 / 5] (3 / 5), liftVec ![0] 1⟫_ℝ = 3 / 5
        rw [liftVec_inner]; norm_num [dotProduct]
      have hphi : refractionPhi (-2 / 1) (3 / 5) = (3 + 2 * Real.sqrt 21) / 5 := by
        rw [refractionPhi_eq_sqrt (by norm_num)]
        have hsqrt : Real.sqrt ((3 / 5 : ℝ) ^ 2 - (1 - (-2 / 1 : ℝ) ^ 2)) =
            2 * Real.sqrt 21 / 5 := by
          rw [show (3 / 5 : ℝ) ^ 2 - (1 - (-2 / 1 : ℝ) ^ 2) = (2 / 5 : ℝ) ^ 2 * 21 by norm_num,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
        rw [hsqrt]; ring
      rw [hxv, hphi]
      ext i; fin_cases i
      · change (liftVec ![4 / 5] (3 / 5)) (Fin.castSucc 0) - (-2 : ℝ) / 1 *
            (liftVec ![-2 / 5] (Real.sqrt 21 / 5)) (Fin.castSucc 0) =
          (3 + 2 * Real.sqrt 21) / 5 * (liftVec ![0] 1) (Fin.castSucc 0)
        rw [liftVec_castSucc, liftVec_castSucc, liftVec_castSucc]; norm_num
      · change (liftVec ![4 / 5] (3 / 5)) (Fin.last 1) - (-2 : ℝ) / 1 *
            (liftVec ![-2 / 5] (Real.sqrt 21 / 5)) (Fin.last 1) =
          (3 + 2 * Real.sqrt 21) / 5 * (liftVec ![0] 1) (Fin.last 1)
        rw [liftVec_last, liftVec_last, liftVec_last]; ring
  have hsx : Real.sin (Real.arccos ⟪(x : EuclideanSpace ℝ (Fin 2)),
      (ν : EuclideanSpace ℝ (Fin 2))⟫_ℝ) = 4 / 5 := by
    rw [Real.sin_arccos]
    change Real.sqrt (1 - ⟪liftVec ![4 / 5] (3 / 5), liftVec ![0] 1⟫_ℝ ^ 2) = 4 / 5
    rw [liftVec_inner]
    simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, mul_zero, zero_add, mul_one]
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsm : Real.sin (Real.arccos ⟪(m : EuclideanSpace ℝ (Fin 2)),
      (ν : EuclideanSpace ℝ (Fin 2))⟫_ℝ) = 2 / 5 := by
    rw [Real.sin_arccos]
    change Real.sqrt (1 - ⟪liftVec ![-2 / 5] (Real.sqrt 21 / 5), liftVec ![0] 1⟫_ℝ ^ 2) = 2 / 5
    rw [liftVec_inner]
    simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, mul_zero, zero_add, mul_one]
    rw [show (1 - (Real.sqrt 21 / 5 : ℝ) ^ 2) = (2 / 5) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨1, -2, x, m, ν, zero_lt_one, by norm_num, hsnell, ?_, ?_, ?_, ?_⟩ <;>
    simp [hsx, hsm] <;> norm_num

/-- Genuine refractor-level counterexamples on `S² = UnitSphere 3` to the literal strict
inequalities `C_ε < t_Γ(x) < 1` in Proposition 3.1 (`\label{prop3.1}`, `κ < -1`):
(1) at `σ = 1` with `e₀ ∈ interior S ∩ Sstar`, `t_Γ(e₀) = 1`; and
(2) for disjoint compact caps with nonempty interiors, null boundaries, and strict `(1 / κ + ε)`
separation (`ε = 1 / 100`), a supporting single-hyperboloid refractor attains `r_Γ > 1 / 2 > t_Γ`,
making `r_Γ ≤ C < t_Γ` impossible. -/
theorem counterexample_prop3_1_hyperboloidRefractor :
    (let κ : ℝ := -2; let σ : ℝ := 1; let ε : ℝ := 1 / 2; let α : ℝ := 1; let β : ℝ := 0
     let e₀ : UnitSphere 3 := upperSphereUnit (0 : Fin 2 → ℝ)
     let S : Set (UnitSphere 3) := {u | 4 / 5 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
       (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
     let ρ : UnitSphere 3 → ℝ := hyperboloidRadius κ e₀ 1
     IsCompact S ∧ sphereMeasure 3 (S \ interior S) = 0 ∧ 0 < sphereMeasure 3 (interior S) ∧
       (∀ x ∈ S, ∀ m ∈ S, 1 / κ + ε ≤
         ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ) ∧
       IsHyperboloidRefractor κ S S ρ ∧
       hyperboloidFresnelTransmit κ σ α β S S ρ e₀ = 1) ∧
    (let κ : ℝ := -2; let σ : ℝ := 1; let ε : ℝ := 1 / 100; let α : ℝ := 1; let β : ℝ := 0
     let uS : UnitSphere 3 := ⟨liftVec ![45 / 53, 0] (28 / 53), mem_sphere_zero_iff_norm.mpr (by
       have hsq : ‖liftVec ![45 / 53, 0] (28 / 53)‖ ^ 2 = 1 := by
         rw [liftVec_norm_sq]; norm_num [dotProduct]
       nlinarith [norm_nonneg (liftVec ![45 / 53, 0] (28 / 53))])⟩
     let uStar : UnitSphere 3 := ⟨liftVec ![-45 / 53, 0] (28 / 53), mem_sphere_zero_iff_norm.mpr (by
       have hsq : ‖liftVec ![-45 / 53, 0] (28 / 53)‖ ^ 2 = 1 := by
         rw [liftVec_norm_sq]; norm_num [dotProduct]
       nlinarith [norm_nonneg (liftVec ![-45 / 53, 0] (28 / 53))])⟩
     let S : Set (UnitSphere 3) := {u | 1 - 1 / 5000 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
       (uS : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
     let Sstar : Set (UnitSphere 3) := {m | 1 - 1 / 5000 ≤ ⟪(m : EuclideanSpace ℝ (Fin 3)),
       (uStar : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
     let ρ : UnitSphere 3 → ℝ := hyperboloidRadius κ uStar 1
     IsCompact S ∧ IsCompact Sstar ∧
       sphereMeasure 3 (S \ interior S) = 0 ∧ sphereMeasure 3 (Sstar \ interior Sstar) = 0 ∧
       0 < sphereMeasure 3 (interior S) ∧ 0 < sphereMeasure 3 (interior Sstar) ∧
       (∀ x ∈ S, ∀ m ∈ Sstar, 1 / κ + ε ≤
         ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ) ∧
       IsHyperboloidRefractor κ S Sstar ρ ∧
       ¬ ∃ C : ℝ, (∀ x ∈ S, hyperboloidFresnelReflect κ σ α β S Sstar ρ x ≤ C) ∧
         (∀ x ∈ S, C < hyperboloidFresnelTransmit κ σ α β S Sstar ρ x)) := by
  refine ⟨?_, ?_⟩
  · intro κ σ ε α β e₀ S ρ
    obtain ⟨hS_comp, hS_null, hint_pos, he₀_int, hge0⟩ := cap_4_5_interior_setup
    have hsep : ∀ x ∈ S, ∀ m ∈ S, 1 / κ + ε ≤
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ := fun x hx m hm ↦ by
      have h0 : 1 / κ + ε = 0 := by norm_num [κ, ε]
      rw [h0]; exact hge0 x hx m hm
    have hrefr : IsHyperboloidRefractor κ S S ρ :=
      ⟨continuousOn_hyperboloidRadius (by norm_num [κ]) (by norm_num [ε]) hsep
          (interior_subset he₀_int) 1,
        fun _ _ ↦ ⟨e₀, interior_subset he₀_int, 1, zero_lt_one, rfl, fun _ _ ↦ le_rfl⟩⟩
    have hdiff := radialHomog_inv_radius_diff (m₀ := e₀) (κ := κ) (ρ := ρ)
      (fun _ _ ↦ by dsimp only [ρ]; rw [hyperboloidRadius_def]) he₀_int isOpen_interior
    have he₀_nsing : e₀ ∈ S \ hyperboloidSingularSet κ S S ρ := by
      refine ⟨interior_subset he₀_int, fun hsing ↦ ?_⟩
      obtain ⟨_, m₁, hm₁, m₂, hm₂, hne⟩ := hsing
      obtain ⟨b₁, hb₁, h₁eq, h₁le⟩ := hm₁.2; obtain ⟨b₂, hb₂, h₂eq, h₂le⟩ := hm₂.2
      exact hne (unique_supporting_hyperboloid_of_differentiableAt (x₀ := e₀)
        (m₁ := m₁) (m₂ := m₂) (b₁ := b₁) (b₂ := b₂) (by norm_num [κ]) isOpen_interior
        he₀_int hdiff hb₁ hb₂
        (fun y hy ↦ by
          rw [real_inner_comm]
          exact one_sub_mul_inner_pos_of_inv_add_le (by norm_num [κ]) (by norm_num [ε])
            (hsep y (interior_subset hy) m₁ hm₁.1))
        (fun y hy ↦ by
          rw [real_inner_comm]
          exact one_sub_mul_inner_pos_of_inv_add_le (by norm_num [κ]) (by norm_num [ε])
            (hsep y (interior_subset hy) m₂ hm₂.1))
        h₁eq h₂eq (fun y hy ↦ h₁le y (interior_subset hy))
        (fun y hy ↦ h₂le y (interior_subset hy))).1
    have hdir : hyperboloidDirAt κ S S ρ e₀ = e₀ := hyperboloidDirAt_eq_of_mem he₀_nsing
      ⟨interior_subset he₀_int, 1, zero_lt_one, rfl, fun _ _ ↦ le_rfl⟩
    refine ⟨hS_comp, hS_null, hint_pos, hsep, hrefr, ?_⟩
    rw [hyperboloidFresnelTransmit_def, hdir, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere e₀, one_pow, fresnelTransmit_def, fresnelReflect_def,
      fresnelP_one (by norm_num [κ]), fresnelQ_one (by norm_num [κ])]
    norm_num [σ]
  · intro κ σ ε α β uS uStar S Sstar ρ
    obtain ⟨hS_comp, hSstar_comp, hS_null, hSstar_null, hS_int, hSstar_int, huS_int, huStar_int,
        hinner_uu, hge49⟩ := disjoint_caps_setup uS uStar rfl rfl
    have hsep : ∀ x ∈ S, ∀ m ∈ Sstar, 1 / κ + ε ≤
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ := fun x hx m hm ↦ by
      have h0 : 1 / κ + ε = -49 / 100 := by norm_num [κ, ε]
      rw [h0]; exact hge49 x hx m hm
    have hrefr : IsHyperboloidRefractor κ S Sstar ρ :=
      ⟨continuousOn_hyperboloidRadius (by norm_num [κ]) (by norm_num [ε]) hsep
          (interior_subset huStar_int) 1,
        fun _ _ ↦ ⟨uStar, interior_subset huStar_int, 1, zero_lt_one, rfl, fun _ _ ↦ le_rfl⟩⟩
    have hdiff := radialHomog_inv_radius_diff (m₀ := uStar) (κ := κ) (ρ := ρ)
      (fun _ _ ↦ by dsimp only [ρ]; rw [hyperboloidRadius_def]) huS_int isOpen_interior
    have huS_nsing : uS ∈ S \ hyperboloidSingularSet κ S Sstar ρ := by
      refine ⟨interior_subset huS_int, fun hsing ↦ ?_⟩
      obtain ⟨_, m₁, hm₁, m₂, hm₂, hne⟩ := hsing
      obtain ⟨b₁, hb₁, h₁eq, h₁le⟩ := hm₁.2; obtain ⟨b₂, hb₂, h₂eq, h₂le⟩ := hm₂.2
      exact hne (unique_supporting_hyperboloid_of_differentiableAt (x₀ := uS)
        (m₁ := m₁) (m₂ := m₂) (b₁ := b₁) (b₂ := b₂) (by norm_num [κ]) isOpen_interior
        huS_int hdiff hb₁ hb₂
        (fun y hy ↦ by
          rw [real_inner_comm]
          exact one_sub_mul_inner_pos_of_inv_add_le (by norm_num [κ]) (by norm_num [ε])
            (hsep y (interior_subset hy) m₁ hm₁.1))
        (fun y hy ↦ by
          rw [real_inner_comm]
          exact one_sub_mul_inner_pos_of_inv_add_le (by norm_num [κ]) (by norm_num [ε])
            (hsep y (interior_subset hy) m₂ hm₂.1))
        h₁eq h₂eq (fun y hy ↦ h₁le y (interior_subset hy))
        (fun y hy ↦ h₂le y (interior_subset hy))).1
    have hdir : hyperboloidDirAt κ S Sstar ρ uS = uStar := hyperboloidDirAt_eq_of_mem huS_nsing
      ⟨interior_subset huStar_int, 1, zero_lt_one, rfl, fun _ _ ↦ le_rfl⟩
    refine ⟨hS_comp, hSstar_comp, hS_null, hSstar_null, hS_int, hSstar_int, hsep, hrefr, ?_⟩
    rintro ⟨C, hle, hlt⟩
    have h1 := hle uS (interior_subset huS_int); have h2 := hlt uS (interior_subset huS_int)
    rw [hyperboloidFresnelReflect_def, hdir, hinner_uu, fresnelReflect_def, fresnelP_def,
      fresnelQ_def] at h1
    rw [hyperboloidFresnelTransmit_def, hdir, hinner_uu,
      fresnelTransmit_def, fresnelReflect_def, fresnelP_def, fresnelQ_def] at h2
    norm_num [κ, σ, α, β] at h1 h2; linarith

/-- Genuine refractor-level counterexamples on `S² = UnitSphere 3` to the literal strict
inequalities `C_ε < t_Γ(x) < 1` in Proposition 4.1 (`\label{prop4.1}`, `-1 < κ < 0`):
(1) at `σ = 1` with `e₀ ∈ interior S ∩ Sstar`, `t_Γ(e₀) = 1`; and
(2) for disjoint compact caps with nonempty interiors, null boundaries, and strict `(κ + ε)`
separation (`ε = 1 / 100`), a supporting single-ellipsoid refractor attains `r_Γ > 1 / 2 > t_Γ`,
making `r_Γ ≤ C < t_Γ` impossible. -/
theorem counterexample_prop4_1_ellipsoidRefractor :
    (let κ : ℝ := -1 / 2; let σ : ℝ := 1; let ε : ℝ := 1 / 2; let α : ℝ := 1; let β : ℝ := 0
     let e₀ : UnitSphere 3 := upperSphereUnit (0 : Fin 2 → ℝ)
     let S : Set (UnitSphere 3) := {u | 4 / 5 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
       (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
     let ρ : UnitSphere 3 → ℝ := ellipsoidRadius κ e₀ 1
     IsCompact S ∧ sphereMeasure 3 (S \ interior S) = 0 ∧ 0 < sphereMeasure 3 (interior S) ∧
       (∀ x ∈ S, ∀ m ∈ S, κ + ε ≤
         ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ) ∧
       IsEllipsoidRefractor κ S S ρ ∧
       ellipsoidFresnelTransmit κ σ α β S S ρ e₀ = 1) ∧
    (let κ : ℝ := -1 / 2; let σ : ℝ := 1; let ε : ℝ := 1 / 100; let α : ℝ := 1; let β : ℝ := 0
     let uS : UnitSphere 3 := ⟨liftVec ![45 / 53, 0] (28 / 53), mem_sphere_zero_iff_norm.mpr (by
       have hsq : ‖liftVec ![45 / 53, 0] (28 / 53)‖ ^ 2 = 1 := by
         rw [liftVec_norm_sq]; norm_num [dotProduct]
       nlinarith [norm_nonneg (liftVec ![45 / 53, 0] (28 / 53))])⟩
     let uStar : UnitSphere 3 := ⟨liftVec ![-45 / 53, 0] (28 / 53), mem_sphere_zero_iff_norm.mpr (by
       have hsq : ‖liftVec ![-45 / 53, 0] (28 / 53)‖ ^ 2 = 1 := by
         rw [liftVec_norm_sq]; norm_num [dotProduct]
       nlinarith [norm_nonneg (liftVec ![-45 / 53, 0] (28 / 53))])⟩
     let S : Set (UnitSphere 3) := {u | 1 - 1 / 5000 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
       (uS : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
     let Sstar : Set (UnitSphere 3) := {m | 1 - 1 / 5000 ≤ ⟪(m : EuclideanSpace ℝ (Fin 3)),
       (uStar : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
     let ρ : UnitSphere 3 → ℝ := ellipsoidRadius κ uStar 1
     IsCompact S ∧ IsCompact Sstar ∧
       sphereMeasure 3 (S \ interior S) = 0 ∧ sphereMeasure 3 (Sstar \ interior Sstar) = 0 ∧
       0 < sphereMeasure 3 (interior S) ∧ 0 < sphereMeasure 3 (interior Sstar) ∧
       (∀ x ∈ S, ∀ m ∈ Sstar, κ + ε ≤
         ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ) ∧
       IsEllipsoidRefractor κ S Sstar ρ ∧
       ¬ ∃ C : ℝ, (∀ x ∈ S, ellipsoidFresnelReflect κ σ α β S Sstar ρ x ≤ C) ∧
         (∀ x ∈ S, C < ellipsoidFresnelTransmit κ σ α β S Sstar ρ x)) := by
  refine ⟨?_, ?_⟩
  · intro κ σ ε α β e₀ S ρ
    obtain ⟨hS_comp, hS_null, hint_pos, he₀_int, hge0⟩ := cap_4_5_interior_setup
    have hsep : ∀ x ∈ S, ∀ m ∈ S, κ + ε ≤
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ := fun x hx m hm ↦ by
      have h0 : κ + ε = 0 := by norm_num [κ, ε]
      rw [h0]; exact hge0 x hx m hm
    have hrefr : IsEllipsoidRefractor κ S S ρ :=
      ⟨(continuous_ellipsoidRadius (by norm_num [κ]) (by norm_num [κ]) e₀ 1).continuousOn,
        fun _ _ ↦ ⟨e₀, interior_subset he₀_int, 1, zero_lt_one, rfl, fun _ _ ↦ le_rfl⟩⟩
    have hdiff := radialHomog_inv_radius_diff (m₀ := e₀) (κ := κ) (ρ := ρ)
      (fun _ _ ↦ by dsimp only [ρ]; rw [ellipsoidRadius_def]) he₀_int isOpen_interior
    have he₀_nsing : e₀ ∈ S \ ellipsoidSingularSet κ S S ρ := by
      refine ⟨interior_subset he₀_int, fun hsing ↦ ?_⟩
      obtain ⟨_, m₁, hm₁, m₂, hm₂, hne⟩ := hsing
      obtain ⟨b₁, hb₁, h₁eq, h₁le⟩ := hm₁.2; obtain ⟨b₂, hb₂, h₂eq, h₂le⟩ := hm₂.2
      exact hne (unique_supporting_ellipsoid_of_differentiableAt (x₀ := e₀)
        (m₁ := m₁) (m₂ := m₂) (b₁ := b₁) (b₂ := b₂) (by norm_num [κ])
        (by norm_num [κ]) isOpen_interior he₀_int
        (fun y _ ↦ ellipsoidRadius_pos (by norm_num [κ]) (by norm_num [κ]) e₀ zero_lt_one y)
        hdiff hb₁ hb₂
        (by have h := hsep e₀ (interior_subset he₀_int) m₁ hm₁.1
            dsimp only [κ, ε] at h ⊢; linarith)
        (by have h := hsep e₀ (interior_subset he₀_int) m₂ hm₂.1
            dsimp only [κ, ε] at h ⊢; linarith)
        h₁eq h₂eq
        (fun y hy ↦ h₁le y (interior_subset hy)) (fun y hy ↦ h₂le y (interior_subset hy))).1
    have hdir : ellipsoidDirAt κ S S ρ e₀ = e₀ := ellipsoidDirAt_eq_of_mem he₀_nsing
      ⟨interior_subset he₀_int, 1, zero_lt_one, rfl, fun _ _ ↦ le_rfl⟩
    refine ⟨hS_comp, hS_null, hint_pos, hsep, hrefr, ?_⟩
    rw [ellipsoidFresnelTransmit_def, hdir, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere e₀, one_pow, fresnelTransmit_def, fresnelReflect_def,
      fresnelP_one (by norm_num [κ]), fresnelQ_one (by norm_num [κ])]
    norm_num [σ]
  · intro κ σ ε α β uS uStar S Sstar ρ
    obtain ⟨hS_comp, hSstar_comp, hS_null, hSstar_null, hS_int, hSstar_int, huS_int, huStar_int,
        hinner_uu, hge49⟩ := disjoint_caps_setup uS uStar rfl rfl
    have hsep : ∀ x ∈ S, ∀ m ∈ Sstar, κ + ε ≤
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ := fun x hx m hm ↦ by
      have h0 : κ + ε = -49 / 100 := by norm_num [κ, ε]
      rw [h0]; exact hge49 x hx m hm
    have hrefr : IsEllipsoidRefractor κ S Sstar ρ :=
      ⟨(continuous_ellipsoidRadius (by norm_num [κ]) (by norm_num [κ]) uStar 1).continuousOn,
        fun _ _ ↦ ⟨uStar, interior_subset huStar_int, 1, zero_lt_one, rfl, fun _ _ ↦ le_rfl⟩⟩
    have hdiff := radialHomog_inv_radius_diff (m₀ := uStar) (κ := κ) (ρ := ρ)
      (fun _ _ ↦ by dsimp only [ρ]; rw [ellipsoidRadius_def]) huS_int isOpen_interior
    have huS_nsing : uS ∈ S \ ellipsoidSingularSet κ S Sstar ρ := by
      refine ⟨interior_subset huS_int, fun hsing ↦ ?_⟩
      obtain ⟨_, m₁, hm₁, m₂, hm₂, hne⟩ := hsing
      obtain ⟨b₁, hb₁, h₁eq, h₁le⟩ := hm₁.2; obtain ⟨b₂, hb₂, h₂eq, h₂le⟩ := hm₂.2
      exact hne (unique_supporting_ellipsoid_of_differentiableAt (x₀ := uS)
        (m₁ := m₁) (m₂ := m₂) (b₁ := b₁) (b₂ := b₂) (by norm_num [κ])
        (by norm_num [κ]) isOpen_interior huS_int
        (fun y _ ↦ ellipsoidRadius_pos (by norm_num [κ]) (by norm_num [κ]) uStar zero_lt_one y)
        hdiff hb₁ hb₂
        (by have h := hsep uS (interior_subset huS_int) m₁ hm₁.1
            dsimp only [κ, ε] at h ⊢; linarith)
        (by have h := hsep uS (interior_subset huS_int) m₂ hm₂.1
            dsimp only [κ, ε] at h ⊢; linarith)
        h₁eq h₂eq
        (fun y hy ↦ h₁le y (interior_subset hy)) (fun y hy ↦ h₂le y (interior_subset hy))).1
    have hdir : ellipsoidDirAt κ S Sstar ρ uS = uStar := ellipsoidDirAt_eq_of_mem huS_nsing
      ⟨interior_subset huStar_int, 1, zero_lt_one, rfl, fun _ _ ↦ le_rfl⟩
    refine ⟨hS_comp, hSstar_comp, hS_null, hSstar_null, hS_int, hSstar_int, hsep, hrefr, ?_⟩
    rintro ⟨C, hle, hlt⟩
    have h1 := hle uS (interior_subset huS_int); have h2 := hlt uS (interior_subset huS_int)
    rw [ellipsoidFresnelReflect_def, hdir, hinner_uu, fresnelReflect_def, fresnelP_def,
      fresnelQ_def] at h1
    rw [ellipsoidFresnelTransmit_def, hdir, hinner_uu,
      fresnelTransmit_def, fresnelReflect_def, fresnelP_def, fresnelQ_def] at h2
    norm_num [κ, σ, α, β] at h1 h2; linarith

end Papers.arxiv_2603_11092

end
