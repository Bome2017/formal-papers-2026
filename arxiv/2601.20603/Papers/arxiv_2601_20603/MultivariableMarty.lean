module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter V Dovbush, Steven G Krantz, "A
   Canonical Characterization of Normal Functions", arXiv:2601.20603,
   https://arxiv.org/abs/2601.20603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.BergmanGeometry
public import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative
public import Papers.arxiv_2601_20603.SphericalMetric

import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure
import PaperLib.Analysis.SeveralComplexVariables.Zalcman
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Multivariable Marty Criterion and Normal Families on the Complex Unit Ball

This module formalizes multivariable Marty normality, unit-ball normal holomorphic functions,
automorphism-invariant families, and Bergman-metric Levi-form characterizations from Peter V.
Dovbush and Steven G. Krantz, *A Canonical Characterization of Normal Functions*
(`arXiv:2601.20603`, `separate-normality.tex`):

1. **Biholomorphic invariance of the logarithmic Levi form**
   (`leviForm_log_one_add_norm_sq_comp`,
   `leviForm_log_one_add_norm_sq_comp_of_differentiableOn`): pulling back
   `Real.log (1 + ‖f ·‖ ^ 2)` by a holomorphic map `ψ` conjugates `TauCeti.leviForm` by
   `fderiv ℂ ψ z`.
2. **Multivariable Marty theorem** (`isMontelNormalOn_iff_forall_compact_bound_sphericalDeriv`):
   on a connected open subset `Ω` of a finite-dimensional complex normed space, a holomorphic
   family `ℱ` is Montel normal on `Ω` if and only if `Complex.sphericalDeriv f` is uniformly
   bounded across `ℱ` on every compact `K ⊆ Ω` (bridging `IsMontelNormalOn` to
   `Complex.isNormalFamilyOn_iff_bounded_sphericalDeriv`).
3. **Normal functions and `Aut(𝔹)`-invariant families on the Euclidean unit ball**
   (`IsNormalOnUnitBall`, `IsAutInvariantUnitBallFamily`,
   `bergmanInner_comp_isBiholomorphicOn`): definitions of normality for holomorphic
   functions on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` and automorphism-invariant
   families, together with full `Aut(𝔹)` invariance of `Complex.bergmanInner`.
4. **Bergman–Levi characterization of normal functions and invariant families**
   (`isNormalOnUnitBall_of_leviForm_le_mul_bergmanInner`,
   `exists_leviForm_le_mul_bergmanInner_of_isMontelNormalOn`,
   `isNormalOnUnitBall_iff_exists_leviForm_le_mul_bergmanInner`): a holomorphic function or
   automorphism-invariant holomorphic family on the unit ball of `EuclideanSpace ℂ (Fin n)` is
   normal if and only if the Levi diagonal of `Real.log (1 + ‖f ·‖ ^ 2)` is uniformly bounded by
   a constant multiple of `Complex.bergmanInner`.
5. **Two-dimensional concrete witnesses** (`isNormalOnUnitBall_proj_zero_fin_two`,
   `not_isNormalOnUnitBall_exp_inv_fin_two`): explicit normal and non-normal holomorphic
   functions on `Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1`.

## Main declarations

* `leviForm_log_one_add_norm_sq_comp`,
  `leviForm_log_one_add_norm_sq_comp_of_differentiableOn`
* `isMontelNormalOn_iff_forall_compact_bound_sphericalDeriv`
* `IsNormalOnUnitBall`, `isNormalOnUnitBall_def`,
  `isNormalOnUnitBall_iff`
* `IsAutInvariantUnitBallFamily`, `isAutInvariantUnitBallFamily_def`,
  `isAutInvariantUnitBallFamily_iff`, `isAutInvariantUnitBallFamily_translates`
* `bergmanInner_comp_isBiholomorphicOn`
* `isNormalOnUnitBall_of_leviForm_le_mul_bergmanInner`,
  `exists_leviForm_le_mul_bergmanInner_of_isMontelNormalOn`,
  `isNormalOnUnitBall_iff_exists_leviForm_le_mul_bergmanInner`
* `isNormalOnUnitBall_proj_zero_fin_two`, `not_isNormalOnUnitBall_exp_inv_fin_two`

## Source correspondence

Corresponds to Section 2 (`lines 165–341`) of
`separate-normality.tex` (`arXiv:2601.20603v2`):

* `lines 177–190` (biholomorphic invariance of the Levi form):
  `leviForm_log_one_add_norm_sq_comp`,
  `leviForm_log_one_add_norm_sq_comp_of_differentiableOn`.
* Theorem 2.1 (, `lines 211–219`):
  `isMontelNormalOn_iff_forall_compact_bound_sphericalDeriv`.
* Definition 2.2 (, `lines 221–228`): `IsNormalOnUnitBall`,
  `isNormalOnUnitBall_def`, `isNormalOnUnitBall_iff`.
* Proposition 2.3 (, `lines 232–261`):
  `bergmanInner_comp_isBiholomorphicOn`,
  `isNormalOnUnitBall_of_leviForm_le_mul_bergmanInner`.
* Definition 2.4 (, `lines 263–266`): `IsAutInvariantUnitBallFamily`,
  `isAutInvariantUnitBallFamily_def`, `isAutInvariantUnitBallFamily_iff`,
  `isAutInvariantUnitBallFamily_translates`.
* Theorem 2.5 (, `lines 268–341`):
  `exists_leviForm_le_mul_bergmanInner_of_isMontelNormalOn`,
  `isNormalOnUnitBall_iff_exists_leviForm_le_mul_bergmanInner`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20603

open Complex Filter Function Metric OnePoint Set
open PaperLib.Complex
open scoped Topology

section LeviInvariance

/-- Biholomorphic/holomorphic pullback invariance of `TauCeti.leviForm` for the logarithmic weight
`w ↦ Real.log (1 + ‖f w‖ ^ 2)`. -/
theorem leviForm_log_one_add_norm_sq_comp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {f : E₂ → ℂ} {ψ : E₁ → E₂} {z : E₁}
    (hf : AnalyticAt ℂ f (ψ z)) (hψ : ContDiffAt ℂ 2 ψ z) (u v : E₁) :
    TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f (ψ w)‖ ^ 2)) z u v =
      TauCeti.leviForm (fun y ↦ Real.log (1 + ‖f y‖ ^ 2)) (ψ z)
        (fderiv ℂ ψ z u) (fderiv ℂ ψ z v) := by
  have hq : ContDiffAt ℝ 2 (fun y ↦ ‖f y‖ ^ 2) (ψ z) :=
    (hf.contDiffAt.restrict_scalars ℝ).norm_sq ℂ
  have hpos : 0 < 1 + ‖f (ψ z)‖ ^ 2 := by positivity
  have hφ : ContDiffAt ℝ 2 (fun y ↦ Real.log (1 + ‖f y‖ ^ 2)) (ψ z) :=
    (contDiffAt_const.add hq).log hpos.ne'
  exact TauCeti.leviForm_comp_apply hφ hψ u v

/-- Finite-dimensional `DifferentiableOn` version of `leviForm_log_one_add_norm_sq_comp`. -/
theorem leviForm_log_one_add_norm_sq_comp_of_differentiableOn {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    {U : Set E₁} {V : Set E₂} {f : E₂ → ℂ} {ψ : E₁ → E₂} {z : E₁}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo ψ U V)
    (hf : DifferentiableOn ℂ f V) (hψ : DifferentiableOn ℂ ψ U)
    (hz : z ∈ U) (u v : E₁) :
    TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f (ψ w)‖ ^ 2)) z u v =
      TauCeti.leviForm (fun y ↦ Real.log (1 + ‖f y‖ ^ 2)) (ψ z)
        (fderiv ℂ ψ z u) (fderiv ℂ ψ z v) :=
  leviForm_log_one_add_norm_sq_comp
    (hf.analyticAt_of_finiteDimensional (hV.mem_nhds (hmaps hz)))
    ((hψ.analyticAt_of_finiteDimensional (hU.mem_nhds hz)).contDiffAt) u v

end LeviInvariance

section MultivariableMarty

private lemma isMontelNormalOn_iff_forall_isNormalFamilyOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {ℱ : Set (E → ℂ)} {Ω : Set E} :
    IsMontelNormalOn ℱ Ω ↔
      ∀ f : ℕ → E → ℂ, (∀ n, f n ∈ ℱ) → Complex.IsNormalFamilyOn f Ω := by
  constructor
  · intro hnorm f hf ψ hψ
    obtain ⟨φ, hφ, ⟨g, hg_diff, hconv⟩ | hinf⟩ := hnorm (fun k ↦ f (ψ k)) fun k ↦ hf (ψ k)
    · exact ⟨φ, hφ, Or.inl ⟨g, hg_diff, hconv⟩⟩
    · refine ⟨φ, hφ, Or.inr fun M K hKΩ hK ↦ ?_⟩
      exact (tendstoLocallyUniformlyToInftyOn_iff.mp hinf) K hKΩ hK M
  · intro hnorm f hf
    obtain ⟨φ, hφ, ⟨g, hg_diff, hconv⟩ | hinf⟩ := hnorm f hf id strictMono_id
    · exact ⟨φ, hφ, Or.inl ⟨g, hg_diff, hconv⟩⟩
    · refine ⟨φ, hφ, Or.inr ?_⟩
      rw [tendstoLocallyUniformlyToInftyOn_iff]
      intro K hKΩ hK M
      exact hinf M K hKΩ hK

/-- **Multivariable Marty Theorem**: on a connected open subset `Ω` of a finite-dimensional complex
normed space, a family `ℱ` of holomorphic functions is Montel normal on `Ω` if and only if
`Complex.sphericalDeriv f` is uniformly bounded across `ℱ` on every compact subset `K ⊆ Ω`. -/
theorem isMontelNormalOn_iff_forall_compact_bound_sphericalDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {ℱ : Set (E → ℂ)} {Ω : Set E} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f Ω) :
    IsMontelNormalOn ℱ Ω ↔
      ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ f ∈ ℱ, ∀ z ∈ K, Complex.sphericalDeriv f z ≤ M := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  rw [isMontelNormalOn_iff_forall_isNormalFamilyOn]
  constructor
  · intro hnorm K hKΩ hK
    by_contra hnot
    push Not at hnot
    choose f hf z hz hgt using fun k : ℕ ↦ hnot (k : ℝ)
    obtain ⟨M, hM⟩ :=
      (Complex.isNormalFamilyOn_iff_bounded_sphericalDeriv hΩ hconn fun k ↦ hℱ _ (hf k)).mp
        (hnorm f hf) K hKΩ hK
    obtain ⟨k, hk⟩ := exists_nat_gt M
    exact hk.not_ge ((hgt k).le.trans (hM k (z k) (hz k)))
  · intro hbd f hf
    refine (Complex.isNormalFamilyOn_iff_bounded_sphericalDeriv hΩ hconn
      fun k ↦ hℱ _ (hf k)).mpr fun K hKΩ hK ↦ ?_
    obtain ⟨M, hM⟩ := hbd K hKΩ hK
    exact ⟨M, fun k z hz ↦ hM (f k) (hf k) z hz⟩

end MultivariableMarty

section UnitBallNormality

/-- A function `f : EuclideanSpace ℂ (Fin n) → ℂ` is normal on the open unit ball if its family of
translates `{ f ∘ γ | IsBiholomorphicOn γ (ball 0 1) (ball 0 1) }` is Montel normal on
`Metric.ball 0 1`. -/
def IsNormalOnUnitBall {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  IsMontelNormalOn { g : EuclideanSpace ℂ (Fin n) → ℂ |
    ∃ γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
      IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ∧ g = f ∘ γ }
    (Metric.ball 0 1)

/-- Definitional unfolding of `IsNormalOnUnitBall`. -/
theorem isNormalOnUnitBall_def {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsNormalOnUnitBall f =
      IsMontelNormalOn { g : EuclideanSpace ℂ (Fin n) → ℂ |
        ∃ γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
          IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ∧ g = f ∘ γ }
        (Metric.ball 0 1) := rfl

/-- Characterization of `IsNormalOnUnitBall`. -/
@[simp, grind =]
theorem isNormalOnUnitBall_iff {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ} :
    IsNormalOnUnitBall f ↔
      IsMontelNormalOn { g : EuclideanSpace ℂ (Fin n) → ℂ |
        ∃ γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
          IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ∧ g = f ∘ γ }
        (Metric.ball 0 1) := Iff.rfl

/-- A family `ℱ` of functions on `EuclideanSpace ℂ (Fin n)` is `Aut(𝔹)`-invariant if `f ∘ γ ∈ ℱ`
for every `f ∈ ℱ` and every biholomorphic automorphism `γ` of `Metric.ball 0 1`. -/
def IsAutInvariantUnitBallFamily {n : ℕ} (ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ)) : Prop :=
  ∀ f ∈ ℱ, ∀ γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
    IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) → f ∘ γ ∈ ℱ

/-- Definitional unfolding of `IsAutInvariantUnitBallFamily`. -/
theorem isAutInvariantUnitBallFamily_def {n : ℕ} (ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ)) :
    IsAutInvariantUnitBallFamily ℱ =
      ∀ f ∈ ℱ, ∀ γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
        IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) → f ∘ γ ∈ ℱ := rfl

/-- Characterization of `IsAutInvariantUnitBallFamily`. -/
@[simp, grind =]
theorem isAutInvariantUnitBallFamily_iff {n : ℕ} {ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ)} :
    IsAutInvariantUnitBallFamily ℱ ↔
      ∀ f ∈ ℱ, ∀ γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
        IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) → f ∘ γ ∈ ℱ := Iff.rfl

/-- The family of `Aut(𝔹)`-translates `{ f ∘ γ | γ ∈ Aut(𝔹) }` is `Aut(𝔹)`-invariant. -/
theorem isAutInvariantUnitBallFamily_translates {n : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsAutInvariantUnitBallFamily { g : EuclideanSpace ℂ (Fin n) → ℂ |
      ∃ γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
        IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ∧ g = f ∘ γ } := by
  rintro _ ⟨γ₁, hγ₁, rfl⟩ γ₂ hγ₂
  exact ⟨γ₁ ∘ γ₂, hγ₁.comp hγ₂, rfl⟩

/-- Full automorphism invariance of `Complex.bergmanInner` under biholomorphic self-maps of
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
theorem bergmanInner_comp_isBiholomorphicOn {n : ℕ}
    {γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hγ : IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1)
    (u v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner (γ z) (fderiv ℂ γ z u) (fderiv ℂ γ z v) = bergmanInner z u v := by
  obtain ⟨a, ha, U, _, hγ_eq⟩ := PaperLib.Complex.unitBallAut_factorization hγ
  have hev : γ =ᶠ[𝓝 z] fun w ↦ U (unitBallMobius a w) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) hγ_eq
  have hd_mob : DifferentiableAt ℂ (unitBallMobius a) z :=
    (contDiffAt_unitBallMobius ha hz (n := 1)).differentiableAt one_ne_zero
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    U.toLinearIsometry.toContinuousLinearMap
  have hcomp_fd : HasFDerivAt (fun w ↦ U (unitBallMobius a w))
      (L.comp (fderiv ℂ (unitBallMobius a) z)) z :=
    L.hasFDerivAt.comp z hd_mob.hasFDerivAt
  have hfd_γ : fderiv ℂ γ z = L.comp (fderiv ℂ (unitBallMobius a) z) := by
    rw [hev.fderiv_eq, hcomp_fd.fderiv]
  have hfd_R_eq : ∀ w, fderiv ℝ (unitBallMobius a) z w = fderiv ℂ (unitBallMobius a) z w :=
    fun w ↦ DFunLike.congr_fun (hd_mob.hasFDerivAt.restrictScalars ℝ).fderiv w
  rw [hγ_eq z hz, hfd_γ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change bergmanInner (U (unitBallMobius a z)) (U (fderiv ℂ (unitBallMobius a) z u))
    (U (fderiv ℂ (unitBallMobius a) z v)) = bergmanInner z u v
  rw [PaperLib.Complex.bergmanInner_linearIsometryEquiv U, ← hfd_R_eq u, ← hfd_R_eq v]
  exact PaperLib.Complex.bergmanInner_unitBallMobius ha hz u v

/-- **Sufficiency of the Bergman–Levi bound for unit-ball normality**: if a holomorphic function `f`
on `Metric.ball 0 1` satisfies `Re (leviForm (log (1 + ‖f‖²)) z v v) ≤ C * bergmanInner z v v` on
`Metric.ball 0 1`, then `f` is normal on the unit ball. -/
theorem isNormalOnUnitBall_of_leviForm_le_mul_bergmanInner {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {C : ℝ} (hC : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ v,
      (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
        C * bergmanInner z v v) :
    IsNormalOnUnitBall f := by
  let ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ) := { g |
    ∃ γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
      IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ∧ g = f ∘ γ }
  have hℱ : ∀ g ∈ ℱ, DifferentiableOn ℂ g (Metric.ball 0 1) := by
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨hγ_diff, hγ_bij, -⟩ := isBiholomorphicOn_iff.mp hγ
    exact hf.comp hγ_diff hγ_bij.mapsTo
  rw [isNormalOnUnitBall_iff]
  refine (isMontelNormalOn_iff_forall_compact_bound_sphericalDeriv
    isOpen_ball (convex_ball 0 1).isPreconnected hℱ).mpr ?_
  intro K hK_ball hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ _ hz ↦ False.elim hz⟩
  obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  let r : ℝ := ‖z₀‖
  have hr_lt : r < 1 := mem_ball_zero_iff.mp (hK_ball hz₀K)
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg z₀]
  let B : ℝ := ((n : ℝ) + 1) * ((1 - r ^ 2)⁻¹ + ((1 - r ^ 2) ^ 2)⁻¹)
  refine ⟨Real.sqrt (max C 0 * B), ?_⟩
  rintro g ⟨γ, hγ, rfl⟩ z hzK
  have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := hK_ball hzK
  have hberg_le : ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ ≤ 1 → bergmanInner z v v ≤ B := by
    intro v hv
    rw [bergmanInner_self_eq]
    have hz_norm : ‖z‖ ≤ r := hz₀_max hzK
    have h1z_ge : 1 - r ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hinv1 : (1 - ‖z‖ ^ 2)⁻¹ ≤ (1 - r ^ 2)⁻¹ :=
      inv_anti₀ h1r_pos h1z_ge
    have hinv2 : ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ ≤ ((1 - r ^ 2) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos h1r_pos) (pow_le_pow_left₀ h1r_pos.le h1z_ge 2)
    have hinner_le : ‖inner ℂ z v‖ ^ 2 ≤ 1 := by
      have hcs :=
        (norm_inner_le_norm (𝕜 := ℂ) z v).trans (mul_le_of_le_one_right (norm_nonneg z) hv)
      have hlt : ‖inner ℂ z v‖ ≤ 1 := hcs.trans (mem_ball_zero_iff.mp hz_ball).le
      nlinarith [norm_nonneg (inner ℂ z v)]
    have hv_sq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have hsum_le :
        (1 - ‖z‖ ^ 2)⁻¹ * ‖v‖ ^ 2 + ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ * ‖inner ℂ z v‖ ^ 2 ≤
          (1 - r ^ 2)⁻¹ + ((1 - r ^ 2) ^ 2)⁻¹ := by
      have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by
        rw [mem_ball_zero_iff] at hz_ball
        nlinarith [norm_nonneg z]
      exact add_le_add ((mul_le_of_le_one_right (inv_nonneg.mpr h1z_pos.le) hv_sq).trans hinv1)
        ((mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg _)) hinner_le).trans hinv2)
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hcomp_an : AnalyticAt ℂ (f ∘ γ) z :=
    (hℱ _ ⟨γ, hγ, rfl⟩).analyticAt_of_finiteDimensional (isOpen_ball.mem_nhds hz_ball)
  have hcomp_cd : ContDiffAt ℂ 2 (f ∘ γ) z := hcomp_an.contDiffAt
  have hden_pos : 0 < 1 + ‖(f ∘ γ) z‖ ^ 2 := by positivity
  have hM_nn : 0 ≤ Real.sqrt (max C 0 * B) := Real.sqrt_nonneg _
  rw [Complex.sphericalDeriv_def, div_le_iff₀ hden_pos]
  refine (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_nn hden_pos.le) fun v ↦ ?_).trans_eq
    (by ring)
  by_cases hv : v = 0
  · subst hv
    simp only [map_zero, norm_zero]
    positivity
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℂ (Fin n) := ((‖v‖ : ℝ) : ℂ)⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
        inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • u := by simp [u, smul_smul, hv_pos.ne']
    obtain ⟨hγ_diff, hγ_bij, -⟩ := isBiholomorphicOn_iff.mp hγ
    have hcomp_lf := congrArg Complex.re
      (leviForm_log_one_add_norm_sq_comp_of_differentiableOn
        isOpen_ball isOpen_ball hγ_bij.mapsTo hf hγ_diff hz_ball u u)
    have hle_C := hC (γ z) (hγ_bij.mapsTo hz_ball) (fderiv ℂ γ z u)
    rw [bergmanInner_comp_isBiholomorphicOn hγ hz_ball u u] at hle_C
    have hC_le : C * bergmanInner z u u ≤ max C 0 * bergmanInner z u u :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (bergmanInner_self_nonneg hz_ball u)
    have hmax_le : max C 0 * bergmanInner z u u ≤ max C 0 * B :=
      mul_le_mul_of_nonneg_left (hberg_le u hu_norm.le) (le_max_right C 0)
    have hsqrt_le :
        ‖fderiv ℂ (f ∘ γ) z u‖ / (1 + ‖(f ∘ γ) z‖ ^ 2) ≤ Real.sqrt (max C 0 * B) := by
      rw [← Complex.sqrt_re_leviForm_log_one_add_norm_sq hcomp_cd u]
      exact Real.sqrt_le_sqrt (hcomp_lf ▸ hle_C.trans (hC_le.trans hmax_le))
    have hfu : ‖fderiv ℂ (f ∘ γ) z u‖ ≤ Real.sqrt (max C 0 * B) * (1 + ‖(f ∘ γ) z‖ ^ 2) :=
      (div_le_iff₀ hden_pos).mp hsqrt_le
    calc
      ‖fderiv ℂ (f ∘ γ) z v‖
        = ‖v‖ * ‖fderiv ℂ (f ∘ γ) z u‖ := by
          conv_lhs => rw [hv_eq]
          rw [(fderiv ℂ (f ∘ γ) z).map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hv_pos.le]
      _ ≤ ‖v‖ * (Real.sqrt (max C 0 * B) * (1 + ‖(f ∘ γ) z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hfu hv_pos.le
      _ = Real.sqrt (max C 0 * B) * (1 + ‖(f ∘ γ) z‖ ^ 2) * ‖v‖ := by ring

/-- **Bergman–Levi bound for `Aut(𝔹)`-invariant normal families**: every `Aut(𝔹)`-invariant
Montel normal family `ℱ` of holomorphic functions on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`
satisfies a uniform Levi-form bound against `Complex.bergmanInner`. -/
theorem exists_leviForm_le_mul_bergmanInner_of_isMontelNormalOn {n : ℕ}
    {ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ)}
    (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinv : IsAutInvariantUnitBallFamily ℱ)
    (hnorm : IsMontelNormalOn ℱ (Metric.ball 0 1)) :
    ∃ C : ℝ, ∀ f ∈ ℱ, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ v,
      (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
        C * bergmanInner z v v := by
  have hsub0 : ({0} : Set (EuclideanSpace ℂ (Fin n))) ⊆ Metric.ball 0 1 :=
    singleton_subset_iff.mpr (mem_ball_self zero_lt_one)
  obtain ⟨M₀, hM₀⟩ :=
    (isMontelNormalOn_iff_forall_compact_bound_sphericalDeriv
      isOpen_ball (convex_ball 0 1).isPreconnected hℱ).mp hnorm
      {0} hsub0 isCompact_singleton
  let M : ℝ := max M₀ 0
  let C : ℝ := M ^ 2 / ((n : ℝ) + 1)
  refine ⟨C, fun f hf z hz v ↦ ?_⟩
  let φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := unitBallMobius z
  have hφ_bih : IsBiholomorphicOn φ (Metric.ball 0 1) (Metric.ball 0 1) :=
    isBiholomorphicOn_unitBallMobius hz
  have hfφ_mem : f ∘ φ ∈ ℱ := hinv f hf φ hφ_bih
  have h0_ball : (0 : EuclideanSpace ℂ (Fin n)) ∈ Metric.ball 0 1 := mem_ball_self zero_lt_one
  have hfφ_sph : Complex.sphericalDeriv (f ∘ φ) 0 ≤ M :=
    (hM₀ (f ∘ φ) hfφ_mem 0 (mem_singleton 0)).trans (le_max_left _ _)
  have hφ0 : φ 0 = z := unitBallMobius_zero_right z
  have hφz : φ z = 0 := unitBallMobius_self z
  let u : EuclideanSpace ℂ (Fin n) := fderiv ℂ φ z v
  have hderiv_comp : fderiv ℂ φ 0 u = v := by
    have hev : φ ∘ φ =ᶠ[𝓝 z] id :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ unitBallMobius_unitBallMobius hz hw
    have hd1 : DifferentiableAt ℂ φ z :=
      (contDiffAt_unitBallMobius hz hz (n := 1)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℂ φ (φ z) :=
      (contDiffAt_unitBallMobius hz (hφz ▸ h0_ball) (n := 1)).differentiableAt one_ne_zero
    have hcomp := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).congr_of_eventuallyEq hev.symm
    have hid : (fderiv ℂ φ (φ z)).comp (fderiv ℂ φ z) = ContinuousLinearMap.id ℂ _ :=
      hcomp.unique (hasFDerivAt_id z)
    simpa [u, hφz] using DFunLike.congr_fun hid v
  obtain ⟨hφ_diff, hφ_bij, -⟩ := isBiholomorphicOn_iff.mp hφ_bih
  have hcomp_lf := congrArg Complex.re
    (leviForm_log_one_add_norm_sq_comp_of_differentiableOn
      isOpen_ball isOpen_ball hφ_bij.mapsTo (hℱ f hf) hφ_diff h0_ball u u)
  rw [hφ0, hderiv_comp] at hcomp_lf
  have hfφ_at0 : AnalyticAt ℂ (f ∘ φ) 0 :=
    (hℱ _ hfφ_mem).analyticAt_of_finiteDimensional (isOpen_ball.mem_nhds h0_ball)
  have hlf0_eq :
      (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖(f ∘ φ) w‖ ^ 2)) 0 u u).re =
        ‖fderiv ℂ (f ∘ φ) 0 u‖ ^ 2 / (1 + ‖(f ∘ φ) 0‖ ^ 2) ^ 2 :=
    Complex.re_leviForm_log_one_add_norm_sq_self hfφ_at0.contDiffAt u
  have hs_eq : Complex.sphericalDeriv (f ∘ φ) 0 =
      ‖fderiv ℂ (f ∘ φ) 0‖ / (1 + ‖(f ∘ φ) 0‖ ^ 2) :=
    Complex.sphericalDeriv_def (f ∘ φ) 0
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle_0 : (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖(f ∘ φ) w‖ ^ 2)) 0 u u).re ≤
      C * bergmanInner 0 u u := by
    rw [hlf0_eq, bergmanInner_zero, show (inner ℂ u u).re = ‖u‖ ^ 2 by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow, ofReal_re]]
    have hdiv_le : ‖fderiv ℂ (f ∘ φ) 0 u‖ ^ 2 / (1 + ‖(f ∘ φ) 0‖ ^ 2) ^ 2 ≤
        (Complex.sphericalDeriv (f ∘ φ) 0) ^ 2 * ‖u‖ ^ 2 := by
      rw [hs_eq]
      have hop : ‖fderiv ℂ (f ∘ φ) 0 u‖ ≤ ‖fderiv ℂ (f ∘ φ) 0‖ * ‖u‖ :=
        ContinuousLinearMap.le_opNorm _ _
      calc
        ‖fderiv ℂ (f ∘ φ) 0 u‖ ^ 2 / (1 + ‖(f ∘ φ) 0‖ ^ 2) ^ 2
          ≤ (‖fderiv ℂ (f ∘ φ) 0‖ * ‖u‖) ^ 2 / (1 + ‖(f ∘ φ) 0‖ ^ 2) ^ 2 := by
            gcongr
        _ = (‖fderiv ℂ (f ∘ φ) 0‖ / (1 + ‖(f ∘ φ) 0‖ ^ 2)) ^ 2 * ‖u‖ ^ 2 := by
            rw [mul_pow, div_pow]
            ring
    have hM_sq : (Complex.sphericalDeriv (f ∘ φ) 0) ^ 2 * ‖u‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Complex.sphericalDeriv_nonneg _ _) hfφ_sph 2) (sq_nonneg _)
    have hC_eq : C * (((n : ℝ) + 1) * ‖u‖ ^ 2) = M ^ 2 * ‖u‖ ^ 2 := by
      dsimp only [C]
      field_simp [hn_pos.ne']
    exact (hdiv_le.trans hM_sq).trans_eq hC_eq.symm
  have hberg_eq : bergmanInner 0 u u = bergmanInner z v v := by
    have hbi := bergmanInner_comp_isBiholomorphicOn hφ_bih hz v v
    simpa [φ, hφz, u] using hbi
  rw [← hcomp_lf]
  exact hle_0.trans_eq (by rw [hberg_eq])

/-- **Characterization of normal holomorphic functions on the Euclidean unit ball**: a holomorphic
function `f` on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` is normal if and only if there
exists a constant `C : ℝ` such that `Re (leviForm (log (1 + ‖f‖²)) z v v) ≤ C * bergmanInner z v v`
for all `z ∈ Metric.ball 0 1` and `v`. -/
theorem isNormalOnUnitBall_iff_exists_leviForm_le_mul_bergmanInner {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    IsNormalOnUnitBall f ↔
      ∃ C : ℝ, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ v,
        (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
          C * bergmanInner z v v := by
  constructor
  · intro hnorm
    let ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ) := { g |
      ∃ γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
        IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ∧ g = f ∘ γ }
    have hℱ : ∀ g ∈ ℱ, DifferentiableOn ℂ g (Metric.ball 0 1) := by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨hγ_diff, hγ_bij, -⟩ := isBiholomorphicOn_iff.mp hγ
      exact hf.comp hγ_diff hγ_bij.mapsTo
    obtain ⟨C, hC⟩ := exists_leviForm_le_mul_bergmanInner_of_isMontelNormalOn hℱ
      (isAutInvariantUnitBallFamily_translates f) ((isNormalOnUnitBall_iff).mp hnorm)
    refine ⟨C, fun z hz v ↦ hC f ⟨id, isBiholomorphicOn_id _, rfl⟩ z hz v⟩
  · rintro ⟨C, hC⟩
    exact isNormalOnUnitBall_of_leviForm_le_mul_bergmanInner hf hC

end UnitBallNormality

section Witnesses

/-- Positive `n = 2` non-vacuity witness: the coordinate projection `z ↦ z 0` on
`EuclideanSpace ℂ (Fin 2)` satisfies `Re (leviForm (log (1 + ‖z 0‖²)) z v v) ≤ bergmanInner z v v`
and is normal on the open unit ball. -/
theorem isNormalOnUnitBall_proj_zero_fin_two :
    (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, ∀ v,
      (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖w 0‖ ^ 2)) z v v).re ≤
        bergmanInner z v v) ∧
    IsNormalOnUnitBall (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) := by
  let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj 0
  have hL_diff : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) := L.differentiable
  have hL_bound : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, ∀ v,
      (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖w 0‖ ^ 2)) z v v).re ≤
        bergmanInner z v v := by
    intro z hz v
    change (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖L w‖ ^ 2)) z v v).re ≤ bergmanInner z v v
    rw [Complex.re_leviForm_log_one_add_norm_sq_self (L.analyticAt z).contDiffAt v, L.fderiv]
    have hv0 : ‖L v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v 0) 2
    have hden : (1 : ℝ) ≤ (1 + ‖z 0‖ ^ 2) ^ 2 := by
      have h1 : 1 ≤ 1 + ‖z 0‖ ^ 2 := by linarith [sq_nonneg ‖z 0‖]
      nlinarith
    have hle_v : ‖L v‖ ^ 2 / (1 + ‖z 0‖ ^ 2) ^ 2 ≤ ‖v‖ ^ 2 :=
      (div_le_self (sq_nonneg _) hden).trans hv0
    have hz1 : 0 < 1 - ‖z‖ ^ 2 := by
      rw [mem_ball_zero_iff] at hz
      nlinarith [norm_nonneg z]
    have hz1_le : 1 - ‖z‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖z‖]
    have hinv_ge : 1 ≤ (1 - ‖z‖ ^ 2)⁻¹ := (one_le_inv₀ hz1).mpr hz1_le
    have hberg_ge : ‖v‖ ^ 2 ≤ bergmanInner z v v := by
      rw [bergmanInner_self_eq]
      have h1 : ‖v‖ ^ 2 ≤ (1 - ‖z‖ ^ 2)⁻¹ * ‖v‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hinv_ge
      have h2 : (1 - ‖z‖ ^ 2)⁻¹ * ‖v‖ ^ 2 ≤
          (1 - ‖z‖ ^ 2)⁻¹ * ‖v‖ ^ 2 + ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ * ‖inner ℂ z v‖ ^ 2 :=
        le_add_of_nonneg_right (by positivity)
      nlinarith [h1.trans h2]
    exact hle_v.trans hberg_ge
  refine ⟨hL_bound, isNormalOnUnitBall_of_leviForm_le_mul_bergmanInner hL_diff.differentiableOn
    fun z hz v ↦ (hL_bound z hz v).trans_eq (one_mul _).symm⟩

/-- Negative `n = 2` witness: the pullback `z ↦ Complex.exp (Complex.I / (1 - z 0))` is
holomorphic on the open unit ball of `EuclideanSpace ℂ (Fin 2)` yet violates every Bergman–Levi
bound and fails `IsNormalOnUnitBall`. -/
theorem not_isNormalOnUnitBall_exp_inv_fin_two :
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ Complex.exp (Complex.I / (1 - z 0))
    DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ¬ IsNormalOnUnitBall f ∧
      ∀ C : ℝ, ∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
        ∃ v : EuclideanSpace ℂ (Fin 2),
          C * bergmanInner z v v <
            (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re := by
  let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj 0
  let g : ℂ → ℂ := fun ζ ↦ Complex.exp (Complex.I / (1 - ζ))
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ g (L z)
  have hne_one : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, 1 - L z ≠ 0 := by
    intro z hz h0
    have hLz : ‖L z‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt (mem_ball_zero_iff.mp hz)
    have h1 : L z = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hLz
    exact lt_irrefl 1 hLz
  have hg_deriv : ∀ ζ : ℂ, 1 - ζ ≠ 0 →
      HasDerivAt g (Complex.exp (Complex.I / (1 - ζ)) * (Complex.I / (1 - ζ) ^ 2)) ζ := by
    intro ζ hζ
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1 : ℂ) ζ := by
      simpa using (hasDerivAt_id ζ).const_sub (1 : ℂ)
    have hdiv : HasDerivAt (fun w : ℂ ↦ Complex.I / (1 - w))
        (Complex.I / (1 - ζ) ^ 2) ζ := by
      simpa using (hasDerivAt_const ζ Complex.I).fun_div hsub hζ
    exact (Complex.hasDerivAt_exp (Complex.I / (1 - ζ))).comp ζ hdiv
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := fun z hz ↦
    ((hg_deriv (L z) (hne_one z hz)).differentiableAt.comp z
      L.differentiableAt).differentiableWithinAt
  have hviol : ∀ C : ℝ, ∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ∃ v : EuclideanSpace ℂ (Fin 2),
        C * bergmanInner z v v <
          (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re := by
    intro C
    obtain ⟨k, hk⟩ := exists_nat_gt (12 * max C 0)
    let t : ℝ := 1 - 1 / ((k : ℝ) + 2)
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1mt : 1 - t = 1 / ((k : ℝ) + 2) := by dsimp only [t]; ring
    have ht_pos : 0 < t := by
      dsimp only [t]
      have : 1 / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one hk2_pos]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    have ht_lt : t < 1 := by
      dsimp only [t]
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    let z : EuclideanSpace ℂ (Fin 2) := t • e₀
    have hz_norm : ‖z‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm, mul_one]
    have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff, hz_norm]
      exact ht_lt
    have hLe₀_eq : L e₀ = 1 := by
      change e₀ 0 = 1
      dsimp only [e₀]
      rw [PiLp.single_apply]
      simp
    have hLz_eq : L z = (t : ℂ) := by
      rw [show z = t • e₀ from rfl, L.map_smul_of_tower, hLe₀_eq, Complex.real_smul, mul_one]
    have hf_at : AnalyticAt ℂ f z :=
      hf_diff.analyticAt_of_finiteDimensional (isOpen_ball.mem_nhds hz_ball)
    have hexp1 : ‖Complex.exp (Complex.I / (1 - (t : ℂ)))‖ = 1 := by
      have harg : Complex.I / (1 - (t : ℂ)) = Complex.I * (((1 - t)⁻¹ : ℝ) : ℂ) := by
        push_cast; rw [div_eq_mul_inv]
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    have hfz_norm : ‖f z‖ = 1 := by
      change ‖Complex.exp (Complex.I / (1 - L z))‖ = 1
      rw [hLz_eq]; exact hexp1
    have hfd_val : fderiv ℂ f z e₀ =
        Complex.exp (Complex.I / (1 - (t : ℂ))) * (Complex.I / (1 - (t : ℂ)) ^ 2) := by
      have hfd : HasFDerivAt f
          ((ContinuousLinearMap.toSpanSingleton ℂ
            (Complex.exp (Complex.I / (1 - L z)) * (Complex.I / (1 - L z) ^ 2))).comp L) z :=
        (hg_deriv (L z) (hne_one z hz_ball)).hasFDerivAt.comp z L.hasFDerivAt
      rw [hfd.fderiv]; simp [ContinuousLinearMap.toSpanSingleton_apply, hLz_eq, hLe₀_eq]
    have hfd_norm : ‖fderiv ℂ f z e₀‖ = ((k : ℝ) + 2) ^ 2 := by
      rw [hfd_val, norm_mul, norm_div, norm_I, norm_pow]
      have h1mt_norm : ‖1 - (t : ℂ)‖ = 1 / ((k : ℝ) + 2) := by
        rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), h1mt]
      rw [hexp1, h1mt_norm, one_mul, one_div, div_pow, one_pow, one_div, inv_inv]
    have hlf_val :
        (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z e₀ e₀).re =
          ((k : ℝ) + 2) ^ 4 / 4 := by
      rw [Complex.re_leviForm_log_one_add_norm_sq_self hf_at.contDiffAt e₀,
        hfd_norm, hfz_norm]
      ring
    have hberg_le : bergmanInner z e₀ e₀ ≤ 3 * ((k : ℝ) + 2) ^ 2 := by
      rw [bergmanInner_self_eq, hz_norm, he₀_norm, one_pow, mul_one]
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
      have hinner_le : ‖inner ℂ z e₀‖ ^ 2 ≤ t ^ 2 := by
        have hcs := norm_inner_le_norm (𝕜 := ℂ) z e₀
        rw [hz_norm, he₀_norm, mul_one] at hcs
        nlinarith [norm_nonneg (inner ℂ z e₀)]
      have hinner_term : (1 - t ^ 2)⁻¹ + ((1 - t ^ 2) ^ 2)⁻¹ * ‖inner ℂ z e₀‖ ^ 2 ≤
          ((1 - t ^ 2) ^ 2)⁻¹ := by
        calc
          (1 - t ^ 2)⁻¹ + ((1 - t ^ 2) ^ 2)⁻¹ * ‖inner ℂ z e₀‖ ^ 2
            ≤ (1 - t ^ 2)⁻¹ + ((1 - t ^ 2) ^ 2)⁻¹ * t ^ 2 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hinner_le (inv_nonneg.mpr (sq_nonneg _)))
          _ = ((1 - t ^ 2) ^ 2)⁻¹ := by field_simp [h1mt2.ne']; ring
      have h1mt2_ge : (1 - t) ^ 2 ≤ (1 - t ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by nlinarith : 1 - t ≤ 1 - t ^ 2) 2
      have hinv_le : ((1 - t ^ 2) ^ 2)⁻¹ ≤ ((k : ℝ) + 2) ^ 2 := by
        have hinv1 := inv_anti₀ (pow_pos (by linarith) 2 : 0 < (1 - t) ^ 2) h1mt2_ge
        rwa [h1mt, one_div, inv_pow, inv_inv] at hinv1
      rw [show (((2 : ℕ) : ℝ) + 1) = 3 by norm_num]
      exact mul_le_mul_of_nonneg_left (hinner_term.trans hinv_le) (by norm_num)
    refine ⟨z, hz_ball, e₀, ?_⟩
    rw [hlf_val]
    have hC_le : C * bergmanInner z e₀ e₀ ≤ max C 0 * (3 * ((k : ℝ) + 2) ^ 2) :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (bergmanInner_self_nonneg hz_ball e₀)).trans
        (mul_le_mul_of_nonneg_left hberg_le (le_max_right C 0))
    have hlt_main : max C 0 * (3 * ((k : ℝ) + 2) ^ 2) < ((k : ℝ) + 2) ^ 4 / 4 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk_lt : (k : ℝ) < ((k : ℝ) + 2) ^ 2 := by nlinarith
      have h12 : 12 * max C 0 < ((k : ℝ) + 2) ^ 2 := by linarith
      have hk2_sq : 0 < ((k : ℝ) + 2) ^ 2 := sq_pos_of_pos hk2_pos
      nlinarith
    exact hC_le.trans_lt hlt_main
  refine ⟨hf_diff, fun hnorm ↦ ?_, hviol⟩
  obtain ⟨C, hC⟩ := (isNormalOnUnitBall_iff_exists_leviForm_le_mul_bergmanInner hf_diff).mp hnorm
  obtain ⟨z, hz, v, hlt⟩ := hviol C
  exact hlt.not_ge (hC z hz v)

end Witnesses

end Papers.arxiv_2601_20603
