module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Blois, Ben-Hur Eidt, Paulo Lupatini,
   Osmar R. Severiano, "Shadowing phenomenon for composition operators on the Hardy space
   $H^2(\mathbb{D})$", arXiv:2603.10575, https://arxiv.org/abs/2603.10575v2, DOI:
   https://doi.org/10.4153/s000843952610280x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10575.LinearFractionalForms

import Mathlib.Analysis.Complex.Basic
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.FixedPoint

/-!
# Classification of Linear Fractional Self-Maps and Canonical Reductions

This module formalizes the fixed-point classification of linear fractional self-maps of the open
unit disk (`Metric.ball (0 : ℂ) 1`) into identity, elliptic automorphism (`IsEA`), loxodromic
(`IsLOX`), parabolic automorphism (`IsPA`), parabolic non-automorphism (`IsPNA`), hyperbolic
automorphism (`IsHA`), hyperbolic non-automorphism of type I (`IsHNAI`), and hyperbolic
non-automorphism of type II (`IsHNAII`), together with the canonical conjugacy reductions to
`parabolicForm`, `hyperbolicTypeIForm`, and `hyperbolicAutForm`, proved under standard Lean axioms.

## Main declarations

- `LinearFractionalSelfMap.norm_c_lt_norm_d`, `LinearFractionalSelfMap.mapsTo_closedBall`,
  `LinearFractionalSelfMap.exists_fixedPt_closedBall`: pole exclusion on the closed unit disk and
  existence of a fixed point in `Metric.closedBall (0 : ℂ) 1` via Brouwer's fixed-point theorem.
- `LinearFractionalSelfMap.IsParabolic`, `IsPA`, `IsPNA`, `IsHyperbolic`, `IsHA`, `IsHNAI`,
  `IsHNAII`, `IsEA`, `IsLOX`: fixed-point and automorphism classification predicates.
- `LinearFractionalSelfMap.classification_exhaustive`: every `LinearFractionalSelfMap` falls into
  one of the eight mutually exclusive classes.
- `LinearFractionalSelfMap.IsHA.isDiskAutomorphism`,
  `LinearFractionalSelfMap.IsHNAI.not_isDiskAutomorphism`,
  `LinearFractionalSelfMap.IsHNAII.not_isDiskAutomorphism`: automorphism characterizations of
  hyperbolic classes.
- `LinearFractionalSelfMap.exists_conj_parabolicForm`,
  `LinearFractionalSelfMap.exists_conj_hyperbolicTypeIForm`,
  `LinearFractionalSelfMap.exists_conj_hyperbolicAutForm`: canonical conjugacy reductions.
- `LinearFractionalSelfMap.IsHA.exists_unique_attracting_fixedPt`: unique attracting boundary
  fixed point of a hyperbolic disk automorphism with derivative in `(0, 1)`.

## Source correspondence

In `arXiv:2603.10575v2` (`Arquivo_corrigido.tex`):
- Subsection 2.2 (`Arquivo_corrigido.tex:196-214`): fixed-point classification of `LFT(𝔻)` and
  canonical conjugacy reductions for parabolic and hyperbolic type I self-maps.
- Subsection 3.3 (`Arquivo_corrigido.tex:523`): unique attracting fixed point `α ∈ 𝕋` with
  `0 < φ'(α) < 1` for hyperbolic disk automorphisms.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10575

open Complex Metric Set
open scoped ComplexConjugate OnePoint

/-! ### Classification predicates -/

/-- A non-identity linear fractional self-map is *parabolic* if it has a single fixed point on the
Riemann sphere `OnePoint ℂ`, lying on the unit circle `‖α‖ = 1`. -/
def LinearFractionalSelfMap.IsParabolic (φ : LinearFractionalSelfMap) : Prop :=
  ¬ φ.IsIdentityOnDisk ∧ ∃ α : ℂ, ‖α‖ = 1 ∧ φ.fixedPoints = {(α : OnePoint ℂ)}

theorem LinearFractionalSelfMap.isParabolic_iff (φ : LinearFractionalSelfMap) :
    φ.IsParabolic ↔ ¬ φ.IsIdentityOnDisk ∧
      ∃ α : ℂ, ‖α‖ = 1 ∧ φ.fixedPoints = {(α : OnePoint ℂ)} := Iff.rfl

/-- A linear fractional self-map is a *parabolic automorphism* (`PA`) if it is parabolic and a
disk automorphism. -/
def LinearFractionalSelfMap.IsPA (φ : LinearFractionalSelfMap) : Prop :=
  φ.IsParabolic ∧ φ.IsDiskAutomorphism

theorem LinearFractionalSelfMap.isPA_iff (φ : LinearFractionalSelfMap) :
    φ.IsPA ↔ φ.IsParabolic ∧ φ.IsDiskAutomorphism := Iff.rfl

/-- A linear fractional self-map is a *parabolic non-automorphism* (`PNA`) if it is parabolic and
not a disk automorphism. -/
def LinearFractionalSelfMap.IsPNA (φ : LinearFractionalSelfMap) : Prop :=
  φ.IsParabolic ∧ ¬ φ.IsDiskAutomorphism

theorem LinearFractionalSelfMap.isPNA_iff (φ : LinearFractionalSelfMap) :
    φ.IsPNA ↔ φ.IsParabolic ∧ ¬ φ.IsDiskAutomorphism := Iff.rfl

/-- A non-identity linear fractional self-map is *hyperbolic* if it has two distinct fixed points
on `OnePoint ℂ`, at least one of which lies on the unit circle `‖α‖ = 1`. -/
def LinearFractionalSelfMap.IsHyperbolic (φ : LinearFractionalSelfMap) : Prop :=
  ¬ φ.IsIdentityOnDisk ∧
    (∃ p₁ p₂ : OnePoint ℂ, p₁ ≠ p₂ ∧ φ.fixedPoints = {p₁, p₂}) ∧
    (∃ α : ℂ, ‖α‖ = 1 ∧ (α : OnePoint ℂ) ∈ φ.fixedPoints)

theorem LinearFractionalSelfMap.isHyperbolic_iff (φ : LinearFractionalSelfMap) :
    φ.IsHyperbolic ↔ ¬ φ.IsIdentityOnDisk ∧
      (∃ p₁ p₂ : OnePoint ℂ, p₁ ≠ p₂ ∧ φ.fixedPoints = {p₁, p₂}) ∧
      (∃ α : ℂ, ‖α‖ = 1 ∧ (α : OnePoint ℂ) ∈ φ.fixedPoints) := Iff.rfl

/-- A linear fractional self-map is a *hyperbolic automorphism* (`HA`) if it has two distinct
fixed points, both on the unit circle. -/
def LinearFractionalSelfMap.IsHA (φ : LinearFractionalSelfMap) : Prop :=
  ¬ φ.IsIdentityOnDisk ∧
    ∃ α β : ℂ, α ≠ β ∧ ‖α‖ = 1 ∧ ‖β‖ = 1 ∧
      φ.fixedPoints = {(α : OnePoint ℂ), (β : OnePoint ℂ)}

theorem LinearFractionalSelfMap.isHA_iff (φ : LinearFractionalSelfMap) :
    φ.IsHA ↔ ¬ φ.IsIdentityOnDisk ∧ ∃ α β : ℂ,
      α ≠ β ∧ ‖α‖ = 1 ∧ ‖β‖ = 1 ∧
      φ.fixedPoints = {(α : OnePoint ℂ), (β : OnePoint ℂ)} := Iff.rfl

/-- A linear fractional self-map is a *hyperbolic non-automorphism of type I* (`HNA I`) if it has
one fixed point on the unit circle and the other outside the closed unit disk (possibly `∞`). -/
def LinearFractionalSelfMap.IsHNAI (φ : LinearFractionalSelfMap) : Prop :=
  ¬ φ.IsIdentityOnDisk ∧
    ∃ (α : ℂ) (q : OnePoint ℂ),
      ‖α‖ = 1 ∧ (q = ∞ ∨ ∃ β : ℂ, q = (β : OnePoint ℂ) ∧ 1 < ‖β‖) ∧
        φ.fixedPoints = {(α : OnePoint ℂ), q}

theorem LinearFractionalSelfMap.isHNAI_iff (φ : LinearFractionalSelfMap) :
    φ.IsHNAI ↔ ¬ φ.IsIdentityOnDisk ∧ ∃ (α : ℂ) (q : OnePoint ℂ),
      ‖α‖ = 1 ∧ (q = ∞ ∨ ∃ β : ℂ, q = (β : OnePoint ℂ) ∧ 1 < ‖β‖) ∧
      φ.fixedPoints = {(α : OnePoint ℂ), q} := Iff.rfl

/-- A linear fractional self-map is a *hyperbolic non-automorphism of type II* (`HNA II`) if it
has one fixed point on the unit circle and the other inside the open unit disk. -/
def LinearFractionalSelfMap.IsHNAII (φ : LinearFractionalSelfMap) : Prop :=
  ¬ φ.IsIdentityOnDisk ∧
    ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ < 1 ∧ φ.fixedPoints = {(α : OnePoint ℂ), (β : OnePoint ℂ)}

theorem LinearFractionalSelfMap.isHNAII_iff (φ : LinearFractionalSelfMap) :
    φ.IsHNAII ↔ ¬ φ.IsIdentityOnDisk ∧ ∃ α β : ℂ,
      ‖α‖ = 1 ∧ ‖β‖ < 1 ∧ φ.fixedPoints = {(α : OnePoint ℂ), (β : OnePoint ℂ)} := Iff.rfl

/-- A linear fractional self-map is an *elliptic automorphism* (`EA`) if it is a disk
automorphism with one fixed point in the open unit disk and one outside the closed unit disk. -/
def LinearFractionalSelfMap.IsEA (φ : LinearFractionalSelfMap) : Prop :=
  ¬ φ.IsIdentityOnDisk ∧ φ.IsDiskAutomorphism ∧
    ∃ (α : ℂ) (q : OnePoint ℂ),
      ‖α‖ < 1 ∧ (q = ∞ ∨ ∃ β : ℂ, q = (β : OnePoint ℂ) ∧ 1 < ‖β‖) ∧
        φ.fixedPoints = {(α : OnePoint ℂ), q}

theorem LinearFractionalSelfMap.isEA_iff (φ : LinearFractionalSelfMap) :
    φ.IsEA ↔ ¬ φ.IsIdentityOnDisk ∧ φ.IsDiskAutomorphism ∧
      ∃ (α : ℂ) (q : OnePoint ℂ), ‖α‖ < 1 ∧
        (q = ∞ ∨ ∃ β : ℂ, q = (β : OnePoint ℂ) ∧ 1 < ‖β‖) ∧
        φ.fixedPoints = {(α : OnePoint ℂ), q} := Iff.rfl

/-- A linear fractional self-map is *loxodromic* (`LOX`) if it is not a disk automorphism and
has one fixed point in the open unit disk and one outside the closed unit disk. -/
def LinearFractionalSelfMap.IsLOX (φ : LinearFractionalSelfMap) : Prop :=
  ¬ φ.IsIdentityOnDisk ∧ ¬ φ.IsDiskAutomorphism ∧
    ∃ (α : ℂ) (q : OnePoint ℂ),
      ‖α‖ < 1 ∧ (q = ∞ ∨ ∃ β : ℂ, q = (β : OnePoint ℂ) ∧ 1 < ‖β‖) ∧
        φ.fixedPoints = {(α : OnePoint ℂ), q}

theorem LinearFractionalSelfMap.isLOX_iff (φ : LinearFractionalSelfMap) :
    φ.IsLOX ↔ ¬ φ.IsIdentityOnDisk ∧ ¬ φ.IsDiskAutomorphism ∧
      ∃ (α : ℂ) (q : OnePoint ℂ), ‖α‖ < 1 ∧
        (q = ∞ ∨ ∃ β : ℂ, q = (β : OnePoint ℂ) ∧ 1 < ‖β‖) ∧
        φ.fixedPoints = {(α : OnePoint ℂ), q} := Iff.rfl

/-! ### Pole exclusion and Brouwer fixed point on the closed unit disk -/

/-- Every linear fractional self-map of `Metric.ball (0 : ℂ) 1` satisfies `‖φ.c‖ < ‖φ.d‖`, so
it has no poles on the closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem LinearFractionalSelfMap.norm_c_lt_norm_d (φ : LinearFractionalSelfMap) :
    ‖φ.c‖ < ‖φ.d‖ := by
  refine lt_of_le_of_ne φ.norm_c_le_norm_d fun heq ↦ ?_
  have hd : φ.d ≠ 0 := φ.d_ne_zero
  have hcnorm : 0 < ‖φ.c‖ := heq.symm ▸ norm_pos_iff.mpr hd
  have hc : φ.c ≠ 0 := norm_pos_iff.mp hcnorm
  set num0 : ℂ := φ.b * φ.c - φ.a * φ.d
  have hnum0 : num0 ≠ 0 := fun h0 ↦ φ.det_ne_zero (by linear_combination -h0)
  have hnum0_pos : 0 < ‖num0‖ := norm_pos_iff.mpr hnum0
  set K : ℝ := ‖φ.a * φ.d‖ + ‖φ.c‖ ^ 2
  have hK : 0 < K := add_pos_of_nonneg_of_pos (norm_nonneg _) (sq_pos_of_pos hcnorm)
  set δ : ℝ := min (1 / 2) (‖num0‖ / (2 * K))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hnum0_pos (mul_pos two_pos hK))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_est : δ ≤ ‖num0‖ / (2 * K) := min_le_right _ _
  set t : ℝ := 1 - δ
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  let z : ℂ := -((t : ℂ) * φ.d / φ.c)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    change ‖-((t : ℂ) * φ.d / φ.c)‖ < 1
    rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, heq,
      mul_div_cancel_right₀ _ (norm_pos_iff.mpr hd).ne']
    exact ht1
  have hφz : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (φ.apply_mem_disk hz)
  have hden_ne : φ.c * z + φ.d ≠ 0 := φ.denom_ne_zero z hz
  have hden_eq : φ.c * z + φ.d = ((δ : ℂ) * φ.d) := by
    dsimp only [z, t]; push_cast; field_simp [hc]; ring
  have hnum_eq : (φ.a * z + φ.b) * φ.c = num0 + (δ : ℂ) * (φ.a * φ.d) := by
    dsimp only [z, t, num0]; push_cast; field_simp [hc]; ring
  have hlt_mul : ‖φ.a * z + φ.b‖ < ‖φ.c * z + φ.d‖ := by
    rwa [φ.apply_eq, norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)] at hφz
  have hden_norm : ‖φ.c * z + φ.d‖ = δ * ‖φ.c‖ := by
    rw [hden_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, heq]
  have hnum_low : ‖num0‖ - δ * ‖φ.a * φ.d‖ ≤ ‖φ.a * z + φ.b‖ * ‖φ.c‖ := by
    rw [← norm_mul, hnum_eq]
    have h1 := norm_add_le (num0 + (δ : ℂ) * (φ.a * φ.d)) (-((δ : ℂ) * (φ.a * φ.d)))
    rw [add_neg_cancel_right, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ_pos.le] at h1
    linarith
  have hlt_c : ‖φ.a * z + φ.b‖ * ‖φ.c‖ < δ * ‖φ.c‖ ^ 2 := by
    have := mul_lt_mul_of_pos_right hlt_mul hcnorm
    rw [hden_norm] at this
    nlinarith
  have hlt_K : ‖num0‖ < δ * K := by dsimp only [K]; nlinarith
  have hle_K : δ * K ≤ ‖num0‖ / 2 := (mul_le_mul_of_nonneg_right hδ_le_est hK.le).trans_eq (by
    field_simp [hK.ne'])
  linarith

theorem LinearFractionalSelfMap.denom_ne_zero_closedBall (φ : LinearFractionalSelfMap)
    (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : φ.c * z + φ.d ≠ 0 := by
  intro h0
  have hcz : φ.c * z = -φ.d := eq_neg_of_add_eq_zero_left h0
  have hnorm : ‖φ.c‖ * ‖z‖ = ‖φ.d‖ := by rw [← norm_mul, hcz, norm_neg]
  have hle : ‖φ.c‖ * ‖z‖ ≤ ‖φ.c‖ :=
    mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)
  linarith [φ.norm_c_lt_norm_d]

theorem LinearFractionalSelfMap.continuousOn_closedBall (φ : LinearFractionalSelfMap) :
    ContinuousOn φ (Metric.closedBall (0 : ℂ) 1) := by
  rw [φ.coe_def]
  exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn.div
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    φ.denom_ne_zero_closedBall

theorem LinearFractionalSelfMap.mapsTo_closedBall (φ : LinearFractionalSelfMap) :
    Set.MapsTo φ (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
  have hclo : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
    closure_ball (0 : ℂ) one_ne_zero
  intro z hz
  exact (hclo ▸ closure_mono φ.mapsTo_disk.image_subset)
    ((hclo ▸ (hclo ▸ φ.continuousOn_closedBall).image_closure) ⟨z, hz, rfl⟩)

@[simp] theorem LinearFractionalSelfMap.toRiemannSphere_coe_closedBall
    (φ : LinearFractionalSelfMap) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    φ.toRiemannSphere (z : OnePoint ℂ) = ((φ z : ℂ) : OnePoint ℂ) :=
  φ.toRiemannSphere_coe_of_ne_zero (φ.denom_ne_zero_closedBall z hz)

theorem LinearFractionalSelfMap.coe_mem_fixedPoints_closedBall_iff
    (φ : LinearFractionalSelfMap) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (z : OnePoint ℂ) ∈ φ.fixedPoints ↔ φ z = z := by
  rw [LinearFractionalSelfMap.mem_fixedPoints_iff, φ.toRiemannSphere_coe_closedBall hz,
    OnePoint.coe_eq_coe]

/-- By Brouwer's fixed-point theorem on `Metric.closedBall (0 : ℂ) 1`, every linear fractional
self-map of the open unit disk has at least one fixed point in the closed unit disk. -/
theorem LinearFractionalSelfMap.exists_fixedPt_closedBall (φ : LinearFractionalSelfMap) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) 1, φ z = z := by
  let f : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1) :=
    ⟨φ.mapsTo_closedBall.restrict φ _ _,
      φ.continuousOn_closedBall.mapsToRestrict φ.mapsTo_closedBall⟩
  obtain ⟨z, hz⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : ℂ) zero_le_one f
  exact ⟨z.1, z.2, congrArg Subtype.val hz⟩

theorem LinearFractionalSelfMap.fixedPoints_nonempty (φ : LinearFractionalSelfMap) :
    φ.fixedPoints.Nonempty := by
  obtain ⟨z, hz, hfix⟩ := φ.exists_fixedPt_closedBall
  exact ⟨(z : OnePoint ℂ), (φ.coe_mem_fixedPoints_closedBall_iff hz).mpr hfix⟩

/-! ### Conjugacy invariance and disk automorphism preservation of regions -/

@[simp] theorem LinearFractionalSelfMap.toRiemannSphere_conj
    (φ σ : LinearFractionalSelfMap) (hσ : σ.IsDiskAutomorphism) (p : OnePoint ℂ) :
    ((σ.invOfAut hσ).comp (φ.comp σ)).toRiemannSphere p =
      σ.toRiemannSphere.symm (φ.toRiemannSphere (σ.toRiemannSphere p)) := by
  simp [LinearFractionalSelfMap.toRiemannSphere_comp]

theorem LinearFractionalSelfMap.mem_fixedPoints_conj_iff
    (φ σ : LinearFractionalSelfMap) (hσ : σ.IsDiskAutomorphism) (p : OnePoint ℂ) :
    p ∈ ((σ.invOfAut hσ).comp (φ.comp σ)).fixedPoints ↔
      σ.toRiemannSphere p ∈ φ.fixedPoints := by
  rw [LinearFractionalSelfMap.mem_fixedPoints_iff, LinearFractionalSelfMap.toRiemannSphere_conj,
    Equiv.symm_apply_eq, LinearFractionalSelfMap.mem_fixedPoints_iff]

theorem LinearFractionalSelfMap.fixedPoints_conj
    (φ σ : LinearFractionalSelfMap) (hσ : σ.IsDiskAutomorphism) :
    ((σ.invOfAut hσ).comp (φ.comp σ)).fixedPoints =
      σ.toRiemannSphere.symm '' φ.fixedPoints := by
  ext p
  rw [LinearFractionalSelfMap.mem_fixedPoints_conj_iff]
  exact ⟨fun hp ↦ ⟨_, hp, σ.toRiemannSphere.symm_apply_apply p⟩,
    fun ⟨q, hq, hp⟩ ↦ by simpa [← hp] using hq⟩

theorem LinearFractionalSelfMap.isDiskAutomorphism_congr {φ ψ : LinearFractionalSelfMap}
    (h : Set.EqOn φ ψ (Metric.ball (0 : ℂ) 1)) :
    φ.IsDiskAutomorphism ↔ ψ.IsDiskAutomorphism := by
  rw [φ.isDiskAutomorphism_iff_surjOn, ψ.isDiskAutomorphism_iff_surjOn]
  exact ⟨fun hs w hw ↦ let ⟨z, hz, hzw⟩ := hs hw; ⟨z, hz, (h hz).symm.trans hzw⟩,
    fun hs w hw ↦ let ⟨z, hz, hzw⟩ := hs hw; ⟨z, hz, (h hz).trans hzw⟩⟩

theorem LinearFractionalSelfMap.isDiskAutomorphism_conj_iff
    (φ σ : LinearFractionalSelfMap) (hσ : σ.IsDiskAutomorphism) :
    ((σ.invOfAut hσ).comp (φ.comp σ)).IsDiskAutomorphism ↔ φ.IsDiskAutomorphism := by
  constructor
  · intro hψ
    have hcomp :
        (σ.comp (((σ.invOfAut hσ).comp (φ.comp σ)).comp (σ.invOfAut hσ))).IsDiskAutomorphism :=
      LinearFractionalSelfMap.isDiskAutomorphism_comp hσ
        (LinearFractionalSelfMap.isDiskAutomorphism_comp hψ (σ.isDiskAutomorphism_invOfAut hσ))
    refine (LinearFractionalSelfMap.isDiskAutomorphism_congr fun z hz ↦ ?_).mp hcomp
    have hinv_z : σ.invOfAut hσ z ∈ Metric.ball (0 : ℂ) 1 := (σ.invOfAut hσ).apply_mem_disk hz
    rw [LinearFractionalSelfMap.comp_apply_of_mem _ _ hz,
      LinearFractionalSelfMap.comp_apply_of_mem _ _ hz,
      LinearFractionalSelfMap.comp_apply_of_mem _ _ hinv_z,
      LinearFractionalSelfMap.comp_apply_of_mem _ _ hinv_z]
    have hσ_z : (σ ∘ σ.invOfAut hσ) z = z := σ.comp_invOfAut_apply hσ hz
    have hσ_φ : (σ ∘ σ.invOfAut hσ) (φ z) = φ z := σ.comp_invOfAut_apply hσ (φ.apply_mem_disk hz)
    dsimp only [Function.comp_apply] at hσ_z hσ_φ
    rw [hσ_z, hσ_φ]
  · intro hφ
    exact LinearFractionalSelfMap.isDiskAutomorphism_comp (σ.isDiskAutomorphism_invOfAut hσ)
      (LinearFractionalSelfMap.isDiskAutomorphism_comp hφ hσ)

theorem LinearFractionalSelfMap.isIdentityOnDisk_conj_iff
    (φ σ : LinearFractionalSelfMap) (hσ : σ.IsDiskAutomorphism) :
    ((σ.invOfAut hσ).comp (φ.comp σ)).IsIdentityOnDisk ↔ φ.IsIdentityOnDisk := by
  rw [LinearFractionalSelfMap.isIdentityOnDisk_iff, LinearFractionalSelfMap.isIdentityOnDisk_iff]
  constructor
  · intro hid z hz
    have hinv_z : σ.invOfAut hσ z ∈ Metric.ball (0 : ℂ) 1 := (σ.invOfAut hσ).apply_mem_disk hz
    have hψ := hid hinv_z
    rw [LinearFractionalSelfMap.comp_apply_of_mem _ _ hinv_z,
      LinearFractionalSelfMap.comp_apply_of_mem _ _ hinv_z] at hψ
    have hσ_z : (σ ∘ σ.invOfAut hσ) z = z := σ.comp_invOfAut_apply hσ hz
    have hσ_φ : (σ ∘ σ.invOfAut hσ) (φ z) = φ z := σ.comp_invOfAut_apply hσ (φ.apply_mem_disk hz)
    dsimp only [Function.comp_apply] at hσ_z hσ_φ
    rw [hσ_z] at hψ
    have h2 := congrArg σ hψ
    dsimp only [id_eq] at h2
    rwa [hσ_φ, hσ_z] at h2
  · intro hid z hz
    rw [LinearFractionalSelfMap.comp_apply_of_mem _ _ hz,
      LinearFractionalSelfMap.comp_apply_of_mem _ _ hz, hid (σ.apply_mem_disk hz)]
    exact σ.invOfAut_comp_apply hσ hz

private lemma isDiskAutomorphism_norm_lt_iff {σ : LinearFractionalSelfMap}
    (hσ : σ.IsDiskAutomorphism) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖σ z‖ < 1 ↔ ‖z‖ < 1 := by
  constructor
  · intro hsz
    have hsz_ball : σ z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hsz
    have hinv : ((σ.invOfAut hσ) (σ z) : OnePoint ℂ) = (z : OnePoint ℂ) := by
      rw [← (σ.invOfAut hσ).toRiemannSphere_coe_disk hsz_ball,
        LinearFractionalSelfMap.toRiemannSphere_invOfAut, ← σ.toRiemannSphere_coe_closedBall hz,
        σ.toRiemannSphere.symm_apply_apply]
    rw [OnePoint.coe_eq_coe] at hinv
    exact mem_ball_zero_iff.mp (hinv ▸ (σ.invOfAut hσ).apply_mem_disk hsz_ball)
  · intro hz1
    exact mem_ball_zero_iff.mp (σ.apply_mem_disk (mem_ball_zero_iff.mpr hz1))

private lemma isDiskAutomorphism_norm_eq_one_iff {σ : LinearFractionalSelfMap}
    (hσ : σ.IsDiskAutomorphism) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖σ z‖ = 1 ↔ ‖z‖ = 1 := by
  have h1 : ‖σ z‖ ≤ 1 := mem_closedBall_zero_iff.mp (σ.mapsTo_closedBall hz)
  have h2 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hlt := isDiskAutomorphism_norm_lt_iff hσ hz
  constructor <;> intro heq
  · exact le_antisymm h2 (not_lt.mp (fun h ↦ (heq ▸ hlt.mpr h).false))
  · exact le_antisymm h1 (not_lt.mp (fun h ↦ (heq ▸ hlt.mp h).false))

private lemma onePoint_trichotomy (p : OnePoint ℂ) :
    (∃ α : ℂ, ‖α‖ < 1 ∧ p = (α : OnePoint ℂ)) ∨
      (∃ α : ℂ, ‖α‖ = 1 ∧ p = (α : OnePoint ℂ)) ∨
      (p = ∞ ∨ ∃ β : ℂ, p = (β : OnePoint ℂ) ∧ 1 < ‖β‖) := by
  refine OnePoint.rec (Or.inr (Or.inr (Or.inl rfl))) (fun z ↦ ?_) p
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · exact Or.inl ⟨z, hlt, rfl⟩
  · exact Or.inr (Or.inl ⟨z, heq, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨z, rfl, hgt⟩))

private lemma toRiemannSphere_outside_closedBall_iff {σ : LinearFractionalSelfMap}
    (hσ : σ.IsDiskAutomorphism) (p : OnePoint ℂ) :
    (σ.toRiemannSphere p = ∞ ∨ ∃ β : ℂ, σ.toRiemannSphere p = (β : OnePoint ℂ) ∧ 1 < ‖β‖) ↔
      (p = ∞ ∨ ∃ β : ℂ, p = (β : OnePoint ℂ) ∧ 1 < ‖β‖) := by
  have mem_ball_iff : ∀ q : OnePoint ℂ,
      (∃ α : ℂ, ‖α‖ < 1 ∧ σ.toRiemannSphere q = (α : OnePoint ℂ)) ↔
        ∃ β : ℂ, ‖β‖ < 1 ∧ q = (β : OnePoint ℂ) := fun q ↦ by
    constructor
    · rintro ⟨α, hα, hp⟩
      have hα_ball : α ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hα
      refine ⟨σ.invOfAut hσ α, mem_ball_zero_iff.mp ((σ.invOfAut hσ).apply_mem_disk hα_ball), ?_⟩
      rw [← (σ.invOfAut hσ).toRiemannSphere_coe_disk hα_ball,
        LinearFractionalSelfMap.toRiemannSphere_invOfAut, ← hp, σ.toRiemannSphere.symm_apply_apply]
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨σ β, mem_ball_zero_iff.mp (σ.apply_mem_disk (mem_ball_zero_iff.mpr hβ)),
        σ.toRiemannSphere_coe_disk (mem_ball_zero_iff.mpr hβ)⟩
  have mem_sphere_iff : ∀ q : OnePoint ℂ,
      (∃ α : ℂ, ‖α‖ = 1 ∧ σ.toRiemannSphere q = (α : OnePoint ℂ)) ↔
        ∃ β : ℂ, ‖β‖ = 1 ∧ q = (β : OnePoint ℂ) := fun q ↦ by
    constructor
    · rintro ⟨α, hα, hp⟩
      have hα_clo : α ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hα.le
      refine ⟨σ.invOfAut hσ α,
        (isDiskAutomorphism_norm_eq_one_iff (σ.isDiskAutomorphism_invOfAut hσ) hα_clo).mpr hα, ?_⟩
      rw [← (σ.invOfAut hσ).toRiemannSphere_coe_closedBall hα_clo,
        LinearFractionalSelfMap.toRiemannSphere_invOfAut, ← hp, σ.toRiemannSphere.symm_apply_apply]
    · rintro ⟨β, hβ, rfl⟩
      have hβ_clo : β ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hβ.le
      exact ⟨σ β, (isDiskAutomorphism_norm_eq_one_iff hσ hβ_clo).mpr hβ,
        σ.toRiemannSphere_coe_closedBall hβ_clo⟩
  have not_in_iff : ∀ q : OnePoint ℂ,
      (q = ∞ ∨ ∃ β : ℂ, q = (β : OnePoint ℂ) ∧ 1 < ‖β‖) ↔
        ¬ (∃ α : ℂ, ‖α‖ < 1 ∧ q = (α : OnePoint ℂ)) ∧
          ¬ (∃ α : ℂ, ‖α‖ = 1 ∧ q = (α : OnePoint ℂ)) := fun q ↦ by
    constructor
    · rintro (rfl | ⟨β, rfl, hβ⟩)
      · exact ⟨fun ⟨α, _, h⟩ ↦ OnePoint.coe_ne_infty α h.symm,
          fun ⟨α, _, h⟩ ↦ OnePoint.coe_ne_infty α h.symm⟩
      · constructor <;> rintro ⟨α, hα, h⟩ <;> rw [OnePoint.coe_eq_coe] at h <;> linarith [h ▸ hα]
    · rintro ⟨h1, h2⟩
      rcases onePoint_trichotomy q with ha | hb | hc
      · exact (h1 ha).elim
      · exact (h2 hb).elim
      · exact hc
  rw [not_in_iff, not_in_iff, mem_ball_iff, mem_sphere_iff]

/-! ### Fixed-point cardinality and exhaustion -/

/-- Every non-identity linear fractional self-map has either one or two fixed points on
`OnePoint ℂ`. -/
theorem LinearFractionalSelfMap.exists_singleton_or_pair_fixedPoints
    (φ : LinearFractionalSelfMap) (hnot : ¬ φ.IsIdentityOnDisk) :
    (∃ p : OnePoint ℂ, φ.fixedPoints = {p}) ∨
      ∃ p₁ p₂ : OnePoint ℂ, p₁ ≠ p₂ ∧ φ.fixedPoints = {p₁, p₂} := by
  by_cases hc : φ.c = 0
  · have hinf : ∞ ∈ φ.fixedPoints := φ.infty_mem_fixedPoints_iff.mpr hc
    by_cases hda : φ.d - φ.a = 0
    · have had : φ.a = φ.d := (sub_eq_zero.mp hda).symm
      have hb : φ.b ≠ 0 := fun h0 ↦
        hnot (φ.isIdentityOnDisk_iff_coeffs.mpr ⟨h0, hc, had⟩)
      refine Or.inl ⟨∞, ?_⟩
      ext p; refine OnePoint.rec (by simp [hinf]) (fun z ↦ ?_) p
      simp [φ.coe_mem_fixedPoints_iff, hc, hda, hb]
    · refine Or.inr ⟨∞, ((φ.b / (φ.d - φ.a) : ℂ) : OnePoint ℂ),
        (OnePoint.coe_ne_infty _).symm, ?_⟩
      ext p; refine OnePoint.rec (by simp [hinf]) (fun z ↦ ?_) p
      rw [φ.coe_mem_fixedPoints_iff, hc, zero_mul, zero_add, sub_eq_zero]
      simp only [mem_insert_iff, mem_singleton_iff, OnePoint.coe_ne_infty, false_or,
        OnePoint.coe_eq_coe]
      rw [mul_comm (φ.d - φ.a) z]
      exact (eq_div_iff_mul_eq hda).symm
  · have hinf : ∞ ∉ φ.fixedPoints := fun h ↦ hc (φ.infty_mem_fixedPoints_iff.mp h)
    obtain ⟨s, hs⟩ := IsAlgClosed.isSquare ((φ.d - φ.a) ^ 2 + 4 * φ.b * φ.c)
    have hs2 : s ^ 2 = (φ.d - φ.a) ^ 2 + 4 * φ.b * φ.c := by rw [sq, ← hs]
    let z₁ : ℂ := (s - (φ.d - φ.a)) / (2 * φ.c)
    let z₂ : ℂ := (-s - (φ.d - φ.a)) / (2 * φ.c)
    have h2c : 2 * φ.c ≠ 0 := mul_ne_zero (by norm_num) hc
    have h4c : 4 * φ.c ≠ 0 := mul_ne_zero (by norm_num) hc
    have hquad : ∀ z : ℂ, (z : OnePoint ℂ) ∈ φ.fixedPoints ↔ z = z₁ ∨ z = z₂ := fun z ↦ by
      rw [φ.coe_mem_fixedPoints_iff]
      have hid : 4 * φ.c * (φ.c * z ^ 2 + (φ.d - φ.a) * z - φ.b) =
          (2 * φ.c * z + (φ.d - φ.a) - s) * (2 * φ.c * z + (φ.d - φ.a) + s) := by
        linear_combination hs2
      rw [← mul_eq_zero_iff_left h4c, hid, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
      constructor
      · rintro (h | h)
        · left; dsimp only [z₁]; exact eq_div_of_mul_eq h2c (by linear_combination h)
        · right; dsimp only [z₂]; exact eq_div_of_mul_eq h2c (by linear_combination h)
      · rintro (rfl | rfl)
        · left; dsimp only [z₁]; field_simp [h2c]; ring
        · right; dsimp only [z₂]; field_simp [h2c]; ring
    by_cases hs0 : s = 0
    · refine Or.inl ⟨(z₁ : OnePoint ℂ), ?_⟩
      ext p; refine OnePoint.rec (by simp [hinf]) (fun z ↦ ?_) p
      have hz12 : z₂ = z₁ := by dsimp only [z₁, z₂]; simp [hs0]
      simp [hquad, hz12]
    · have hz12 : z₁ ≠ z₂ := fun h ↦ by
        have hdiff := congrArg (fun w ↦ (2 * φ.c) * w) h
        dsimp only [z₁, z₂] at hdiff
        rw [mul_div_cancel₀ _ h2c, mul_div_cancel₀ _ h2c] at hdiff
        have hs' : 2 * s = 0 := by linear_combination hdiff
        exact hs0 ((mul_eq_zero.mp hs').resolve_left (by norm_num))
      refine Or.inr ⟨(z₁ : OnePoint ℂ), (z₂ : OnePoint ℂ),
        fun h ↦ hz12 (OnePoint.coe_eq_coe.mp h), ?_⟩
      ext p; refine OnePoint.rec (by simp [hinf]) (fun z ↦ ?_) p
      simp [hquad]

/-- A non-identity linear fractional self-map cannot fix two distinct points inside `ball 0 1`. -/
theorem LinearFractionalSelfMap.eq_of_mem_ball_of_mem_fixedPoints
    (φ : LinearFractionalSelfMap) (hnot : ¬ φ.IsIdentityOnDisk)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1)
    (hf₁ : (z₁ : OnePoint ℂ) ∈ φ.fixedPoints) (hf₂ : (z₂ : OnePoint ℂ) ∈ φ.fixedPoints) :
    z₁ = z₂ := by
  by_contra hne
  exact hnot (φ.isIdentityOnDisk_iff.mpr
    (TauCeti.eqOn_id_of_isFixedPt_of_isFixedPt φ.differentiableOn_disk φ.mapsTo_disk
      hz₁ hz₂ hne ((φ.coe_mem_fixedPoints_disk_iff hz₁).mp hf₁)
      ((φ.coe_mem_fixedPoints_disk_iff hz₂).mp hf₂)))

/-- A non-identity linear fractional self-map cannot have a unique fixed point lying inside
`Metric.ball (0 : ℂ) 1`. -/
theorem LinearFractionalSelfMap.fixedPoints_ne_singleton_ball
    (φ : LinearFractionalSelfMap) (_hnot : ¬ φ.IsIdentityOnDisk)
    {α : ℂ} (hα : ‖α‖ < 1) :
    φ.fixedPoints ≠ {(α : OnePoint ℂ)} := by
  intro hfix
  let a : Complex.UnitDisc := Complex.UnitDisc.mk (-α) (by simpa using hα)
  let σ := diskAutLFT 1 a
  have hσ : σ.IsDiskAutomorphism := diskAutLFT_isDiskAutomorphism 1 a
  have hσ0 : σ.toRiemannSphere ((0 : ℂ) : OnePoint ℂ) = (α : OnePoint ℂ) := by
    rw [σ.toRiemannSphere_coe_disk (mem_ball_self zero_lt_one)]; simp [σ, a]
  let ψ := (σ.invOfAut hσ).comp (φ.comp σ)
  have hψ_fix : ψ.fixedPoints = {((0 : ℂ) : OnePoint ℂ)} := by
    rw [φ.fixedPoints_conj σ hσ, hfix, image_singleton, ← hσ0, σ.toRiemannSphere.symm_apply_apply]
  have h0_mem : ((0 : ℂ) : OnePoint ℂ) ∈ ψ.fixedPoints := by simp [hψ_fix]
  have hinf_not : ∞ ∉ ψ.fixedPoints := by simp [hψ_fix]
  have hb0 : ψ.b = 0 := by simpa using (ψ.coe_mem_fixedPoints_iff 0).mp h0_mem
  have hc0 : ψ.c ≠ 0 := fun h ↦ hinf_not (ψ.infty_mem_fixedPoints_iff.mpr h)
  have had : ψ.a = ψ.d := by
    let z0 : ℂ := (ψ.a - ψ.d) / ψ.c
    have hz0 : (z0 : OnePoint ℂ) ∈ ψ.fixedPoints := by
      rw [ψ.coe_mem_fixedPoints_iff, hb0, sub_zero]
      dsimp only [z0]; field_simp [hc0]; ring
    rw [hψ_fix, mem_singleton_iff, OnePoint.coe_eq_coe] at hz0
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz0).resolve_right hc0)
  have hd0 : ψ.d ≠ 0 := ψ.d_ne_zero
  set k : ℂ := ψ.c / ψ.d
  have hk0 : 0 < ‖k‖ := norm_pos_iff.mpr (div_ne_zero hc0 hd0)
  have hk1 : ‖k‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hd0)]; exact ψ.norm_c_lt_norm_d
  set r : ℝ := (1 / (1 + ‖k‖) + 1) / 2
  have hinv_lt : 1 / (1 + ‖k‖) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr_gt : 1 / (1 + ‖k‖) < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_trans (div_pos one_pos (by linarith)) hr_gt
  let z : ℂ := -((r / ‖k‖ : ℝ) : ℂ) * star k
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; dsimp only [z]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (div_pos hr_pos hk0).le,
      norm_star, div_mul_cancel₀ _ hk0.ne']
    exact hr_lt
  have hkz : k * z = -((r * ‖k‖ : ℝ) : ℂ) := by
    have hmul : k * star k = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.sq_norm]; exact Complex.mul_conj k
    calc k * z = -((r / ‖k‖ : ℝ) : ℂ) * (k * star k) := by dsimp only [z]; ring
      _ = -((r / ‖k‖ : ℝ) : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
      _ = -((r * ‖k‖ : ℝ) : ℂ) := by push_cast; field_simp [hk0.ne']
  have hden_eq : ψ.c * z + ψ.d = ψ.d * ((1 - r * ‖k‖ : ℝ) : ℂ) := by
    have hc_eq : ψ.c = ψ.d * k := by dsimp only [k]; field_simp [hd0]
    rw [hc_eq, mul_assoc, hkz]; push_cast; ring
  have hden_pos : 0 < 1 - r * ‖k‖ := by nlinarith
  have hnorm_ψz : ‖ψ z‖ = r / (1 - r * ‖k‖) := by
    rw [ψ.apply_eq, had, hb0, add_zero, hden_eq, mul_div_mul_left _ _ hd0, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    dsimp only [z]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (div_pos hr_pos hk0).le,
      norm_star, div_mul_cancel₀ _ hk0.ne']
  have hlt1 : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (ψ.apply_mem_disk hz_ball)
  rw [hnorm_ψz, div_lt_one hden_pos] at hlt1
  have h1lt : 1 < r * (1 + ‖k‖) := by
    calc 1 = (1 / (1 + ‖k‖)) * (1 + ‖k‖) := by field_simp [(by linarith : 1 + ‖k‖ ≠ 0)]
      _ < r * (1 + ‖k‖) := mul_lt_mul_of_pos_right hr_gt (by linarith)
  linarith

theorem LinearFractionalSelfMap.isHyperbolic_iff_isHA_or_isHNAI_or_isHNAII
    (φ : LinearFractionalSelfMap) :
    φ.IsHyperbolic ↔ φ.IsHA ∨ φ.IsHNAI ∨ φ.IsHNAII := by
  constructor
  · rintro ⟨hnot, ⟨p₁, p₂, hp12, hfix⟩, ⟨α, hα, hmem⟩⟩
    have hpair :
        ∃ q : OnePoint ℂ, (α : OnePoint ℂ) ≠ q ∧ φ.fixedPoints = {(α : OnePoint ℂ), q} := by
      rw [hfix] at hmem
      rcases mem_insert_iff.mp hmem with h1 | h2
      · exact ⟨p₂, h1.symm ▸ hp12, h1.symm ▸ hfix⟩
      · rw [mem_singleton_iff] at h2
        exact ⟨p₁, (h2.symm ▸ hp12).symm, h2.symm ▸ (hfix.trans (Set.pair_comm p₁ p₂))⟩
    rcases hpair with ⟨q, hne, hfix'⟩
    rcases onePoint_trichotomy q with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩ | hq
    · exact Or.inr (Or.inr ⟨hnot, α, β, hα, hβ, hfix'⟩)
    · exact Or.inl ⟨hnot, α, β, fun h ↦ hne (congrArg OnePoint.some h), hα, hβ, hfix'⟩
    · exact Or.inr (Or.inl ⟨hnot, α, q, hα, hq, hfix'⟩)
  · rintro (⟨hnot, α, β, hab, _, _, hfix⟩ | ⟨hnot, α, q, hα, hq, hfix⟩ |
        ⟨hnot, α, β, hα, hβ, hfix⟩)
    · exact ⟨hnot, ⟨(α : OnePoint ℂ), (β : OnePoint ℂ),
        fun h ↦ hab (OnePoint.coe_eq_coe.mp h), hfix⟩, ⟨α, ‹‖α‖ = 1›, by simp [hfix]⟩⟩
    · refine ⟨hnot, ⟨(α : OnePoint ℂ), q, fun h ↦ ?_, hfix⟩, ⟨α, hα, by simp [hfix]⟩⟩
      rcases hq with rfl | ⟨β, rfl, hβ⟩
      · exact OnePoint.coe_ne_infty α h
      · rw [OnePoint.coe_eq_coe] at h; linarith [h ▸ hα]
    · exact ⟨hnot, ⟨(α : OnePoint ℂ), (β : OnePoint ℂ),
        fun h ↦ by rw [OnePoint.coe_eq_coe] at h; linarith [h ▸ hα], hfix⟩,
        ⟨α, hα, by simp [hfix]⟩⟩

theorem LinearFractionalSelfMap.isParabolic_iff_isPA_or_isPNA
    (φ : LinearFractionalSelfMap) :
    φ.IsParabolic ↔ φ.IsPA ∨ φ.IsPNA := by
  rw [LinearFractionalSelfMap.isPA_iff, LinearFractionalSelfMap.isPNA_iff]
  tauto

/-- Every linear fractional self-map of `Metric.ball (0 : ℂ) 1` belongs to one of the eight
classes: identity, `EA`, `LOX`, `PA`, `PNA`, `HA`, `HNA I`, or `HNA II`. -/
theorem LinearFractionalSelfMap.classification_exhaustive (φ : LinearFractionalSelfMap) :
    φ.IsIdentityOnDisk ∨ φ.IsEA ∨ φ.IsLOX ∨ φ.IsPA ∨ φ.IsPNA ∨ φ.IsHA ∨ φ.IsHNAI ∨ φ.IsHNAII := by
  by_cases hid : φ.IsIdentityOnDisk
  · exact Or.inl hid
  right
  rcases φ.exists_singleton_or_pair_fixedPoints hid with ⟨p, hp⟩ | ⟨p₁, p₂, hp12, hp⟩
  · obtain ⟨z, hz_clo, hfz⟩ := φ.exists_fixedPt_closedBall
    have hz_mem : (z : OnePoint ℂ) ∈ φ.fixedPoints :=
      (φ.coe_mem_fixedPoints_closedBall_iff hz_clo).mpr hfz
    rw [hp, mem_singleton_iff] at hz_mem
    have hpz : p = (z : OnePoint ℂ) := hz_mem.symm
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz_clo) with hlt | heq
    · exact (φ.fixedPoints_ne_singleton_ball hid hlt (hp.trans (congrArg singleton hpz))).elim
    · have hpara : φ.IsParabolic := ⟨hid, z, heq, hp.trans (congrArg singleton hpz)⟩
      by_cases haut : φ.IsDiskAutomorphism
      · exact Or.inr (Or.inr (Or.inl ⟨hpara, haut⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpara, haut⟩)))
  · obtain ⟨z, hz_clo, hfz⟩ := φ.exists_fixedPt_closedBall
    have hz_mem : (z : OnePoint ℂ) ∈ φ.fixedPoints :=
      (φ.coe_mem_fixedPoints_closedBall_iff hz_clo).mpr hfz
    rw [hp, mem_insert_iff, mem_singleton_iff] at hz_mem
    have hpair :
        ∃ q : OnePoint ℂ, (z : OnePoint ℂ) ≠ q ∧ φ.fixedPoints = {(z : OnePoint ℂ), q} := by
      rcases hz_mem with h1 | h2
      · exact ⟨p₂, h1.symm ▸ hp12, h1.symm ▸ hp⟩
      · exact ⟨p₁, (h2.symm ▸ hp12).symm, h2.symm ▸ (hp.trans (Set.pair_comm p₁ p₂))⟩
    rcases hpair with ⟨q, hzq, hfix⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz_clo) with hlt | heq
    · rcases onePoint_trichotomy q with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩ | hq
      · have heq_zβ := φ.eq_of_mem_ball_of_mem_fixedPoints hid
          (mem_ball_zero_iff.mpr hlt) (mem_ball_zero_iff.mpr hβ)
          (by simp [hfix]) (by simp [hfix])
        exact (hzq (congrArg OnePoint.some heq_zβ)).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hid, β, z, hβ, hlt, hfix.trans (Set.pair_comm _ _)⟩)))))
      · by_cases haut : φ.IsDiskAutomorphism
        · exact Or.inl ⟨hid, haut, z, q, hlt, hq, hfix⟩
        · exact Or.inr (Or.inl ⟨hid, haut, z, q, hlt, hq, hfix⟩)
    · have hhyp : φ.IsHyperbolic :=
        ⟨hid, ⟨(z : OnePoint ℂ), q, hzq, hfix⟩, ⟨z, heq, by simp [hfix]⟩⟩
      rcases φ.isHyperbolic_iff_isHA_or_isHNAI_or_isHNAII.mp hhyp with hha | hhnai | hhnaii
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hha))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hhnai)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hhnaii)))))

theorem LinearFractionalSelfMap.hasFixedPtInDisk_of_isEA_or_isHNAII_or_isLOX
    (φ : LinearFractionalSelfMap) (h : φ.IsEA ∨ φ.IsHNAII ∨ φ.IsLOX) :
    ∃ α ∈ Metric.ball (0 : ℂ) 1, φ α = α := by
  rcases h with ⟨_, _, α, _, hα, _, hfix⟩ | ⟨_, _, β, _, hβ, hfix⟩ | ⟨_, _, α, _, hα, _, hfix⟩
  · exact ⟨α, mem_ball_zero_iff.mpr hα,
      (φ.coe_mem_fixedPoints_disk_iff (mem_ball_zero_iff.mpr hα)).mp (by simp [hfix])⟩
  · exact ⟨β, mem_ball_zero_iff.mpr hβ,
      (φ.coe_mem_fixedPoints_disk_iff (mem_ball_zero_iff.mpr hβ)).mp (by simp [hfix])⟩
  · exact ⟨α, mem_ball_zero_iff.mpr hα,
      (φ.coe_mem_fixedPoints_disk_iff (mem_ball_zero_iff.mpr hα)).mp (by simp [hfix])⟩

/-! ### Mutual exclusion across the classification -/

private lemma singleton_ne_pair {α : Type*} (x p₁ p₂ : α) (hne : p₁ ≠ p₂) :
    ({x} : Set α) ≠ {p₁, p₂} := fun h ↦ by
  have hp1 : p₁ ∈ ({x} : Set α) := h ▸ mem_insert p₁ {p₂}
  have hp2 : p₂ ∈ ({x} : Set α) := h ▸ mem_insert_of_mem p₁ (mem_singleton p₂)
  rw [mem_singleton_iff] at hp1 hp2
  exact hne (hp1.trans hp2.symm)

theorem LinearFractionalSelfMap.IsIdentityOnDisk.not_isHA_and_not_isHNAI
    {φ : LinearFractionalSelfMap} (hid : φ.IsIdentityOnDisk) :
    ¬ φ.IsHA ∧ ¬ φ.IsHNAI :=
  ⟨fun h ↦ h.1 hid, fun h ↦ h.1 hid⟩

theorem LinearFractionalSelfMap.IsHA.not_isHNAI {φ : LinearFractionalSelfMap} (hha : φ.IsHA) :
    ¬ φ.IsHNAI := by
  rintro ⟨_, γ, q, _, hq, hfix2⟩
  rcases hha with ⟨_, α, β, _, hα, hβ, hfix1⟩
  have hmem : q ∈ ({(α : OnePoint ℂ), (β : OnePoint ℂ)} : Set (OnePoint ℂ)) := by
    rw [← hfix1, hfix2]; exact mem_insert_of_mem _ (mem_singleton q)
  rcases hq with rfl | ⟨δ, rfl, hδ⟩
  · simp at hmem
  · simp only [mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe] at hmem
    rcases hmem with rfl | rfl <;> linarith

theorem LinearFractionalSelfMap.not_isHA_and_not_isHNAI_of_other
    {φ : LinearFractionalSelfMap}
    (h : φ.IsEA ∨ φ.IsLOX ∨ φ.IsPA ∨ φ.IsPNA ∨ φ.IsHNAII) :
    ¬ φ.IsHA ∧ ¬ φ.IsHNAI := by
  have no_ha_hnai : ∀ γ : ℂ, ‖γ‖ < 1 → (γ : OnePoint ℂ) ∈ φ.fixedPoints →
      ¬ (φ.IsHA ∨ φ.IsHNAI) := by
    rintro γ hγ hmem (⟨_, α, β, _, hα, hβ, hfix⟩ | ⟨_, α, q, hα, hq, hfix⟩)
    · rw [hfix] at hmem
      simp only [mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe] at hmem
      rcases hmem with rfl | rfl <;> linarith
    · rw [hfix] at hmem
      rcases mem_insert_iff.mp hmem with h1 | h2
      · rw [OnePoint.coe_eq_coe] at h1; linarith [h1 ▸ hα]
      · rw [mem_singleton_iff] at h2
        rcases hq with rfl | ⟨β, rfl, hβ⟩
        · exact OnePoint.coe_ne_infty γ h2
        · rw [OnePoint.coe_eq_coe] at h2; linarith [h2 ▸ hβ]
  have no_sing : ∀ x : OnePoint ℂ, φ.fixedPoints = {x} → ¬ (φ.IsHA ∨ φ.IsHNAI) := by
    rintro x hx (⟨_, α, β, hab, _, _, hfix⟩ | ⟨_, α, q, hα, hq, hfix⟩)
    · exact singleton_ne_pair x _ _ (fun h ↦ hab (OnePoint.coe_eq_coe.mp h)) (hx.symm.trans hfix)
    · have hne : (α : OnePoint ℂ) ≠ q := fun h ↦ by
        rcases hq with rfl | ⟨β, rfl, hβ⟩
        · exact OnePoint.coe_ne_infty α h
        · rw [OnePoint.coe_eq_coe] at h; linarith [h ▸ hα]
      exact singleton_ne_pair x _ _ hne (hx.symm.trans hfix)
  have hnot : ¬ (φ.IsHA ∨ φ.IsHNAI) := by
    rcases h with ⟨_, _, α, _, hα, _, hfix⟩ | ⟨_, _, α, _, hα, _, hfix⟩ |
        ⟨⟨_, α, _, hfix⟩, _⟩ | ⟨⟨_, α, _, hfix⟩, _⟩ | ⟨_, _, β, _, hβ, hfix⟩
    · exact no_ha_hnai α hα (by simp [hfix])
    · exact no_ha_hnai α hα (by simp [hfix])
    · exact no_sing (α : OnePoint ℂ) hfix
    · exact no_sing (α : OnePoint ℂ) hfix
    · exact no_ha_hnai β hβ (by simp [hfix])
  exact ⟨fun h1 ↦ hnot (Or.inl h1), fun h2 ↦ hnot (Or.inr h2)⟩

/-! ### Canonical conjugacy reductions and automorphism characterizations -/

private lemma conj_comp_toRiemannSphere (φ σ₁ σ₂ : LinearFractionalSelfMap)
    (hσ₁ : σ₁.IsDiskAutomorphism) (hσ₂ : σ₂.IsDiskAutomorphism) :
    (((σ₁.comp σ₂).invOfAut (LinearFractionalSelfMap.isDiskAutomorphism_comp hσ₁ hσ₂)).comp
      (φ.comp (σ₁.comp σ₂))).toRiemannSphere =
      ((σ₂.invOfAut hσ₂).comp
        (((σ₁.invOfAut hσ₁).comp (φ.comp σ₁)).comp σ₂)).toRiemannSphere := by
  ext p
  simp only [LinearFractionalSelfMap.toRiemannSphere_def,
    LinearFractionalSelfMap.mobiusMatrix_comp, LinearFractionalSelfMap.invOfAut_mobiusMatrix,
    mul_inv_rev, mul_smul]

private lemma conj_comp_eqOn (φ σ₁ σ₂ : LinearFractionalSelfMap)
    (hσ₁ : σ₁.IsDiskAutomorphism) (hσ₂ : σ₂.IsDiskAutomorphism) :
    Set.EqOn
      (((σ₁.comp σ₂).invOfAut (LinearFractionalSelfMap.isDiskAutomorphism_comp hσ₁ hσ₂)).comp
        (φ.comp (σ₁.comp σ₂)))
      ((σ₂.invOfAut hσ₂).comp (((σ₁.invOfAut hσ₁).comp (φ.comp σ₁)).comp σ₂))
      (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
  have h := congrArg (fun e : OnePoint ℂ ≃ OnePoint ℂ ↦ e (z : OnePoint ℂ))
    (conj_comp_toRiemannSphere φ σ₁ σ₂ hσ₁ hσ₂)
  rw [LinearFractionalSelfMap.toRiemannSphere_coe_disk _ hz,
    LinearFractionalSelfMap.toRiemannSphere_coe_disk _ hz, OnePoint.coe_eq_coe] at h
  exact h

private def boundaryFixP (c₀ y₀ : ℝ) : ℂ := ((c₀ + 1 : ℝ) : ℂ) + Complex.I * (y₀ : ℂ)

private def boundaryFixQ (c₀ y₀ : ℝ) : ℂ := ((c₀ - 1 : ℝ) : ℂ) + Complex.I * (y₀ : ℂ)

private lemma boundaryFixPQ_normSq_lt {c₀ : ℝ} (hc₀ : 0 < c₀) (y₀ : ℝ) :
    Complex.normSq (boundaryFixQ c₀ y₀) < Complex.normSq (boundaryFixP c₀ y₀) := by
  have hp : Complex.normSq (boundaryFixP c₀ y₀) = (c₀ + 1) ^ 2 + y₀ ^ 2 := by
    simp [boundaryFixP, Complex.normSq_apply]; ring
  have hq : Complex.normSq (boundaryFixQ c₀ y₀) = (c₀ - 1) ^ 2 + y₀ ^ 2 := by
    simp [boundaryFixQ, Complex.normSq_apply]; ring
  linarith

private lemma boundaryFixP_ne_zero {c₀ : ℝ} (hc₀ : 0 < c₀) (y₀ : ℝ) :
    boundaryFixP c₀ y₀ ≠ 0 :=
  Complex.normSq_pos.mp
    ((Complex.normSq_nonneg (boundaryFixQ c₀ y₀)).trans_lt (boundaryFixPQ_normSq_lt hc₀ y₀))

private def boundaryFixU (c₀ y₀ : ℝ) (hc₀ : 0 < c₀) : Circle :=
  let p := boundaryFixP c₀ y₀
  have hp0 : p ≠ 0 := boundaryFixP_ne_zero hc₀ y₀
  ⟨star p / p, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, norm_star, div_self (norm_pos_iff.mpr hp0).ne'])⟩

private def boundaryFixA (c₀ y₀ : ℝ) (hc₀ : 0 < c₀) : Complex.UnitDisc :=
  let p := boundaryFixP c₀ y₀
  let q := boundaryFixQ c₀ y₀
  have hp0 : p ≠ 0 := boundaryFixP_ne_zero hc₀ y₀
  Complex.UnitDisc.mk (-q / star p) (by
    rw [norm_div, norm_neg, norm_star, div_lt_one (norm_pos_iff.mpr hp0),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    exact boundaryFixPQ_normSq_lt hc₀ y₀)

private lemma boundaryFix_eq_diskAutLFT (c₀ y₀ : ℝ) (hc₀ : 0 < c₀) (z : ℂ) :
    ((star (boundaryFixP c₀ y₀) / boundaryFixP c₀ y₀) * z +
        boundaryFixQ c₀ y₀ / boundaryFixP c₀ y₀) /
      ((star (boundaryFixQ c₀ y₀) / boundaryFixP c₀ y₀) * z + 1) =
      diskAutLFT (boundaryFixU c₀ y₀ hc₀) (boundaryFixA c₀ y₀ hc₀) z := by
  have hp0 : boundaryFixP c₀ y₀ ≠ 0 := boundaryFixP_ne_zero hc₀ y₀
  have hsp : star (boundaryFixP c₀ y₀) ≠ 0 := star_ne_zero.mpr hp0
  rw [diskAutLFT_apply]
  change ((star (boundaryFixP c₀ y₀) / boundaryFixP c₀ y₀) * z +
      boundaryFixQ c₀ y₀ / boundaryFixP c₀ y₀) /
      ((star (boundaryFixQ c₀ y₀) / boundaryFixP c₀ y₀) * z + 1) =
    (star (boundaryFixP c₀ y₀) / boundaryFixP c₀ y₀) *
      (z - -boundaryFixQ c₀ y₀ / star (boundaryFixP c₀ y₀)) /
      (1 - star (-boundaryFixQ c₀ y₀ / star (boundaryFixP c₀ y₀)) * z)
  congr 1
  · field_simp [hp0, hsp]; ring
  · rw [star_div₀, star_neg, star_star]; ring

private def boundaryFixAut (c₀ y₀ : ℝ) (hc₀ : 0 < c₀) : LinearFractionalSelfMap :=
  let p := boundaryFixP c₀ y₀
  let q := boundaryFixQ c₀ y₀
  have hp0 : p ≠ 0 := boundaryFixP_ne_zero hc₀ y₀
  have hlt : ‖q‖ < ‖p‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    exact boundaryFixPQ_normSq_lt hc₀ y₀
  { a := star p / p
    b := q / p
    c := star q / p
    d := 1
    det_ne_zero := by
      have hdiff : Complex.normSq p - Complex.normSq q ≠ 0 :=
        (sub_pos.mpr (boundaryFixPQ_normSq_lt hc₀ y₀)).ne'
      have hpp : p * star p = ((Complex.normSq p : ℝ) : ℂ) := Complex.mul_conj p
      have hqq : q * star q = ((Complex.normSq q : ℝ) : ℂ) := Complex.mul_conj q
      have hmul : (star p / p) * 1 - (q / p) * (star q / p) =
          (((Complex.normSq p - Complex.normSq q : ℝ) : ℂ)) / p ^ 2 := by
        push_cast; rw [← hpp, ← hqq]; field_simp [hp0]
      rw [hmul]
      exact div_ne_zero (by exact_mod_cast hdiff) (pow_ne_zero 2 hp0)
    denom_ne_zero z hz := by
      intro h0
      have hnorm : ‖(star q / p) * z‖ = 1 := by
        rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one]
      have hmem : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hc : ‖star q / p‖ < 1 := by
        rw [norm_div, norm_star, div_lt_one (norm_pos_iff.mpr hp0)]; exact hlt
      have hmul : ‖(star q / p) * z‖ < 1 := by
        rw [norm_mul]; nlinarith [norm_nonneg (star q / p), norm_nonneg z]
      exact hmul.ne hnorm
    mapsTo_disk z hz := by
      dsimp only
      rw [boundaryFix_eq_diskAutLFT c₀ y₀ hc₀ z]
      exact (diskAutLFT (boundaryFixU c₀ y₀ hc₀) (boundaryFixA c₀ y₀ hc₀)).apply_mem_disk hz }

private lemma boundaryFixAut_isDiskAutomorphism (c₀ y₀ : ℝ) (hc₀ : 0 < c₀) :
    (boundaryFixAut c₀ y₀ hc₀).IsDiskAutomorphism :=
  (LinearFractionalSelfMap.isDiskAutomorphism_congr
    (ψ := diskAutLFT (boundaryFixU c₀ y₀ hc₀) (boundaryFixA c₀ y₀ hc₀))
    fun z _ ↦ ((boundaryFixAut c₀ y₀ hc₀).apply_eq z).trans
      (boundaryFix_eq_diskAutLFT c₀ y₀ hc₀ z)).mpr (diskAutLFT_isDiskAutomorphism _ _)

private lemma boundaryFixAut_one (c₀ y₀ : ℝ) (hc₀ : 0 < c₀) :
    (boundaryFixAut c₀ y₀ hc₀).toRiemannSphere ((1 : ℂ) : OnePoint ℂ) =
      ((1 : ℂ) : OnePoint ℂ) := by
  have hp0 : boundaryFixP c₀ y₀ ≠ 0 := boundaryFixP_ne_zero hc₀ y₀
  have h1c : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  rw [(boundaryFixAut c₀ y₀ hc₀).toRiemannSphere_coe_closedBall h1c, OnePoint.coe_eq_coe,
    (boundaryFixAut c₀ y₀ hc₀).apply_eq]
  dsimp only [boundaryFixAut]
  have hsum1 : star (boundaryFixP c₀ y₀) + boundaryFixQ c₀ y₀ = ((2 * c₀ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [boundaryFixP, boundaryFixQ]; ring
    · simp [boundaryFixP, boundaryFixQ]
  have hsum2 : star (boundaryFixQ c₀ y₀) + boundaryFixP c₀ y₀ = ((2 * c₀ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [boundaryFixP, boundaryFixQ]; ring
    · simp [boundaryFixP, boundaryFixQ]
  have hnum : star (boundaryFixP c₀ y₀) / boundaryFixP c₀ y₀ * 1 +
      boundaryFixQ c₀ y₀ / boundaryFixP c₀ y₀ = ((2 * c₀ : ℝ) : ℂ) / boundaryFixP c₀ y₀ := by
    rw [mul_one, ← add_div, hsum1]
  have hden : star (boundaryFixQ c₀ y₀) / boundaryFixP c₀ y₀ * 1 + 1 =
      ((2 * c₀ : ℝ) : ℂ) / boundaryFixP c₀ y₀ := by
    rw [mul_one, div_add_one hp0, hsum2]
  have h2c : ((2 * c₀ : ℝ) : ℂ) / boundaryFixP c₀ y₀ ≠ 0 :=
    div_ne_zero (by exact_mod_cast (by linarith : 2 * c₀ ≠ 0)) hp0
  rw [hnum, hden, div_self h2c]

private lemma boundaryFixAut_infty_of_gt_one {β : ℂ} (hβ : 1 < ‖β‖) :
    ∃ (c₀ y₀ : ℝ) (hc₀ : 0 < c₀),
      (boundaryFixAut c₀ y₀ hc₀).toRiemannSphere ((1 : ℂ) : OnePoint ℂ) =
        ((1 : ℂ) : OnePoint ℂ) ∧
      (boundaryFixAut c₀ y₀ hc₀).toRiemannSphere ∞ = (β : OnePoint ℂ) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hβ; exact lt_irrefl (1 : ℝ) hβ
  set w : ℂ := (1 + β) / (1 - β)
  have hw_re : w.re < 0 := by
    have hnormSq : 1 < Complex.normSq β := by
      rw [← Complex.sq_norm]; nlinarith [norm_nonneg β]
    have hnum_re : ((1 + β) * (starRingEnd ℂ) (1 - β)).re = 1 - Complex.normSq β := by
      simp [Complex.normSq_apply]; ring
    rw [show w = (1 + β) / (1 - β) from rfl, div_eq_mul_inv, Complex.inv_def, ← mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hnum_re]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hnormSq) (inv_pos.mpr (Complex.normSq_pos.mpr h1β))
  refine ⟨-w.re, w.im, neg_pos.mpr hw_re, boundaryFixAut_one (-w.re) w.im (neg_pos.mpr hw_re), ?_⟩
  set c₀ : ℝ := -w.re
  set y₀ : ℝ := w.im
  have hc₀ : 0 < c₀ := neg_pos.mpr hw_re
  have hw_eq : w = ((-c₀ : ℝ) : ℂ) + Complex.I * (y₀ : ℂ) := by
    apply Complex.ext <;> simp [c₀, y₀]
  have hw1 : w + 1 ≠ 0 := by
    have h : w + 1 = 2 / (1 - β) := by dsimp only [w]; field_simp [h1β]; ring
    rw [h]; exact div_ne_zero (by norm_num) h1β
  have hsq : star (boundaryFixQ c₀ y₀) = -(w + 1) := by
    rw [hw_eq]; apply Complex.ext
    · simp [boundaryFixQ]; ring
    · simp [boundaryFixQ]
  have hsp : star (boundaryFixP c₀ y₀) = -(w - 1) := by
    rw [hw_eq]; apply Complex.ext
    · simp [boundaryFixP]; ring
    · simp [boundaryFixP]
  have hp0 : boundaryFixP c₀ y₀ ≠ 0 := boundaryFixP_ne_zero hc₀ y₀
  have hstar_q : star (boundaryFixQ c₀ y₀) ≠ 0 := by rw [hsq]; exact neg_ne_zero.mpr hw1
  have hc_ne : (boundaryFixAut c₀ y₀ hc₀).c ≠ 0 := by
    dsimp only [boundaryFixAut]; exact div_ne_zero hstar_q hp0
  rw [(boundaryFixAut c₀ y₀ hc₀).toRiemannSphere_infty, ite_eq_right_iff.mpr fun h ↦
    (hc_ne h).elim, OnePoint.coe_eq_coe]
  dsimp only [boundaryFixAut]
  rw [div_div_div_cancel_right₀ hp0, hsp, hsq, neg_div_neg_eq]
  dsimp only [w]; field_simp [h1β]; ring

private lemma boundaryFixAut_neg_one_of_norm_eq_one {β : ℂ} (hβ : ‖β‖ = 1) (hβ1 : β ≠ 1) :
    ∃ y₀ : ℝ,
      (boundaryFixAut 1 y₀ zero_lt_one).toRiemannSphere ((1 : ℂ) : OnePoint ℂ) =
        ((1 : ℂ) : OnePoint ℂ) ∧
      (boundaryFixAut 1 y₀ zero_lt_one).toRiemannSphere ((-1 : ℂ) : OnePoint ℂ) =
        (β : OnePoint ℂ) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  set w : ℂ := (1 + β) / (1 - β)
  have hw_re : w.re = 0 := by
    have hnormSq : Complex.normSq β = 1 := by rw [← Complex.sq_norm, hβ, one_pow]
    have hnum_re : ((1 + β) * (starRingEnd ℂ) (1 - β)).re = 1 - Complex.normSq β := by
      simp [Complex.normSq_apply]; ring
    rw [show w = (1 + β) / (1 - β) from rfl, div_eq_mul_inv, Complex.inv_def, ← mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hnum_re,
      hnormSq, sub_self, zero_mul]
  refine ⟨w.im, boundaryFixAut_one 1 w.im zero_lt_one, ?_⟩
  set y₀ : ℝ := w.im
  have hw_eq : w = Complex.I * (y₀ : ℂ) := by apply Complex.ext <;> simp [y₀, hw_re]
  have hp_eq : boundaryFixP 1 y₀ = 2 + w := by
    dsimp only [boundaryFixP]; rw [hw_eq]; push_cast; ring
  have hq_eq : boundaryFixQ 1 y₀ = w := by
    dsimp only [boundaryFixQ]; rw [hw_eq]; push_cast; ring
  have hstar_w : star w = -w := by rw [hw_eq]; apply Complex.ext <;> simp
  have hp0 : boundaryFixP 1 y₀ ≠ 0 := boundaryFixP_ne_zero zero_lt_one y₀
  have hm1 : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  rw [(boundaryFixAut 1 y₀ zero_lt_one).toRiemannSphere_coe_closedBall hm1, OnePoint.coe_eq_coe,
    (boundaryFixAut 1 y₀ zero_lt_one).apply_eq]
  dsimp only [boundaryFixAut]
  have hnum : star (boundaryFixP 1 y₀) / boundaryFixP 1 y₀ * (-1) +
      boundaryFixQ 1 y₀ / boundaryFixP 1 y₀ = 2 * (w - 1) / boundaryFixP 1 y₀ := by
    rw [mul_neg_one, ← neg_div, ← add_div, hp_eq, hq_eq, star_add, hstar_w]
    simp; ring_nf
  have hden : star (boundaryFixQ 1 y₀) / boundaryFixP 1 y₀ * (-1) + 1 =
      2 * (w + 1) / boundaryFixP 1 y₀ := by
    rw [mul_neg_one, ← neg_div, div_add_one hp0, hp_eq, hq_eq, hstar_w]; ring_nf
  rw [hnum, hden, div_div_div_cancel_right₀ hp0, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)]
  dsimp only [w]; field_simp [h1β]; ring

/-- Every parabolic linear fractional self-map is conjugate via a disk automorphism to a
`parabolicForm`. -/
theorem LinearFractionalSelfMap.exists_conj_parabolicForm {φ : LinearFractionalSelfMap}
    (hφ : φ.IsParabolic) :
    ∃ (σ : LinearFractionalSelfMap) (hσ : σ.IsDiskAutomorphism)
      (a : ℂ) (ha_re : 0 ≤ a.re) (ha_ne : a ≠ 0),
      Set.EqOn ((σ.invOfAut hσ).comp (φ.comp σ)) (parabolicForm a ha_re ha_ne)
        (Metric.ball (0 : ℂ) 1) := by
  rcases hφ with ⟨_, α, hα, hfix⟩
  let σ : LinearFractionalSelfMap := rotLFT α hα
  have hσ : σ.IsDiskAutomorphism := rotLFT_isDiskAutomorphism α hα
  let ψ := (σ.invOfAut hσ).comp (φ.comp σ)
  have hσ1 : σ.toRiemannSphere ((1 : ℂ) : OnePoint ℂ) = (α : OnePoint ℂ) := by simp [σ]
  have hψ_fix : ψ.fixedPoints = {((1 : ℂ) : OnePoint ℂ)} := by
    rw [φ.fixedPoints_conj σ hσ, hfix, image_singleton, ← hσ1, σ.toRiemannSphere.symm_apply_apply]
  have h1_mem : ((1 : ℂ) : OnePoint ℂ) ∈ ψ.fixedPoints := by simp [hψ_fix]
  have hinf_not : ∞ ∉ ψ.fixedPoints := by simp [hψ_fix]
  have hc0 : ψ.c ≠ 0 := fun h ↦ hinf_not (ψ.infty_mem_fixedPoints_iff.mpr h)
  have h1_eq : ψ.c + (ψ.d - ψ.a) - ψ.b = 0 := by simpa using (ψ.coe_mem_fixedPoints_iff 1).mp h1_mem
  let z₂ : ℂ := -ψ.b / ψ.c
  have hz2_mem : (z₂ : OnePoint ℂ) ∈ ψ.fixedPoints := by
    rw [ψ.coe_mem_fixedPoints_iff]
    have hsum : ψ.b = ψ.c + ψ.d - ψ.a := by linear_combination -h1_eq
    have heq : ψ.c * z₂ ^ 2 + (ψ.d - ψ.a) * z₂ - ψ.b = (z₂ - 1) * (ψ.c * z₂ + ψ.b) := by
      linear_combination -z₂ * hsum
    have hmul : ψ.c * z₂ + ψ.b = 0 := by dsimp only [z₂]; field_simp [hc0]; ring
    rw [heq, hmul, mul_zero]
  rw [hψ_fix, mem_singleton_iff, OnePoint.coe_eq_coe] at hz2_mem
  have hb_eq : ψ.b = -ψ.c := by
    have hz : -ψ.b = ψ.c := (div_eq_one_iff_eq hc0).mp hz2_mem
    linear_combination -hz
  have hda_eq : ψ.d - ψ.a = -2 * ψ.c := by linear_combination h1_eq + hb_eq
  have had_ne : ψ.a + ψ.d ≠ 0 := fun h0 ↦ by
    have hd_neg : ψ.d = -ψ.a := eq_neg_of_add_eq_zero_right h0
    have hca : ψ.c = ψ.a := by linear_combination (hda_eq - hd_neg) / 2
    exact ψ.norm_c_lt_norm_d.ne (by rw [hca, hd_neg, norm_neg])
  set p : ℂ := -4 * ψ.c / (ψ.a + ψ.d)
  have hp_ne : p ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc0) had_ne
  set μ : ℂ := (ψ.a + ψ.d) / 4
  have hμ_ne : μ ≠ 0 := div_ne_zero had_ne (by norm_num)
  have hμa : ψ.a = μ * (2 - p) := by
    dsimp only [μ, p]; field_simp [had_ne]; linear_combination -2 * hda_eq
  have hμb : ψ.b = μ * p := by
    dsimp only [μ, p]; field_simp [had_ne]; linear_combination hb_eq
  have hμc : ψ.c = μ * (-p) := by dsimp only [μ, p]; field_simp [had_ne]
  have hμd : ψ.d = μ * (2 + p) := by
    dsimp only [μ, p]; field_simp [had_ne]; linear_combination 2 * hda_eq
  have hm1_clo : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have h2p2 : 2 * p + 2 ≠ 0 := fun h0 ↦ ψ.denom_ne_zero_closedBall (-1) hm1_clo (by
    rw [hμc, hμd]; linear_combination μ * h0)
  have hψm1_eq : ψ (-1) = (2 * p - 2) / (2 * p + 2) := by
    rw [ψ.apply_eq, hμa, hμb, hμc, hμd,
      show μ * (2 - p) * (-1) + μ * p = μ * (2 * p - 2) by ring,
      show μ * (-p) * (-1) + μ * (2 + p) = μ * (2 * p + 2) by ring, mul_div_mul_left _ _ hμ_ne]
  have hnorm_m1 : ‖ψ (-1)‖ ≤ 1 := mem_closedBall_zero_iff.mp (ψ.mapsTo_closedBall hm1_clo)
  have hns_le : Complex.normSq (2 * p - 2) ≤ Complex.normSq (2 * p + 2) := by
    rw [hψm1_eq, norm_div, div_le_one (norm_pos_iff.mpr h2p2)] at hnorm_m1
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    exact sq_le_sq' (by linarith [norm_nonneg (2 * p - 2), norm_nonneg (2 * p + 2)]) hnorm_m1
  have hp_re : 0 ≤ p.re := by
    have hdiff : Complex.normSq (2 * p + 2) - Complex.normSq (2 * p - 2) = 16 * p.re := by
      simp [Complex.normSq_apply]; ring
    linarith
  refine ⟨σ, hσ, p, hp_re, hp_ne, fun z _ ↦ ?_⟩
  rw [ψ.apply_eq, parabolicForm_apply, hμa, hμb, hμc, hμd,
    show μ * (2 - p) * z + μ * p = μ * ((2 - p) * z + p) by ring,
    show μ * (-p) * z + μ * (2 + p) = μ * (-p * z + (2 + p)) by ring, mul_div_mul_left _ _ hμ_ne]

/-- Every hyperbolic non-automorphism of type I is conjugate via a disk automorphism to a
`hyperbolicTypeIForm`. -/
theorem LinearFractionalSelfMap.exists_conj_hyperbolicTypeIForm
    {φ : LinearFractionalSelfMap} (hφ : φ.IsHNAI) :
    ∃ (σ : LinearFractionalSelfMap) (hσ : σ.IsDiskAutomorphism)
      (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1),
      Set.EqOn ((σ.invOfAut hσ).comp (φ.comp σ)) (hyperbolicTypeIForm r hr0 hr1)
        (Metric.ball (0 : ℂ) 1) := by
  rcases hφ with ⟨hnot, α, q, hα, hq, hfix⟩
  let σ₁ : LinearFractionalSelfMap := rotLFT α hα
  have hσ₁ : σ₁.IsDiskAutomorphism := rotLFT_isDiskAutomorphism α hα
  let φ₁ := (σ₁.invOfAut hσ₁).comp (φ.comp σ₁)
  have hσ1_one : σ₁.toRiemannSphere ((1 : ℂ) : OnePoint ℂ) = (α : OnePoint ℂ) := by simp [σ₁]
  let q₁ : OnePoint ℂ := σ₁.toRiemannSphere.symm q
  have hq₁_out : q₁ = ∞ ∨ ∃ β₁ : ℂ, q₁ = (β₁ : OnePoint ℂ) ∧ 1 < ‖β₁‖ :=
    (toRiemannSphere_outside_closedBall_iff hσ₁ q₁).mp (by simpa [q₁] using hq)
  have hφ₁_fix : φ₁.fixedPoints = {((1 : ℂ) : OnePoint ℂ), q₁} := by
    rw [φ.fixedPoints_conj σ₁ hσ₁, hfix, image_pair, ← hσ1_one,
      σ₁.toRiemannSphere.symm_apply_apply]
  have hσ2 : ∃ (σ₂ : LinearFractionalSelfMap) (hσ₂ : σ₂.IsDiskAutomorphism),
      σ₂.toRiemannSphere ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∧
        σ₂.toRiemannSphere ∞ = q₁ := by
    rcases hq₁_out with hq_inf | ⟨β₁, hq_eq, hβ₁⟩
    · exact ⟨idLFT, LinearFractionalSelfMap.isDiskAutomorphism_idLFT, by simp, by simp [hq_inf]⟩
    · obtain ⟨c₀, y₀, hc₀, h1, hinf⟩ := boundaryFixAut_infty_of_gt_one hβ₁
      exact ⟨boundaryFixAut c₀ y₀ hc₀, boundaryFixAut_isDiskAutomorphism c₀ y₀ hc₀, h1,
        hq_eq ▸ hinf⟩
  rcases hσ2 with ⟨σ₂, hσ₂, hσ2_1, hσ2_inf⟩
  let σ := σ₁.comp σ₂
  have hσ : σ.IsDiskAutomorphism := LinearFractionalSelfMap.isDiskAutomorphism_comp hσ₁ hσ₂
  let φ₂ := (σ₂.invOfAut hσ₂).comp (φ₁.comp σ₂)
  have hφ₂_not : ¬ φ₂.IsIdentityOnDisk :=
    (φ₁.isIdentityOnDisk_conj_iff σ₂ hσ₂).not.mpr
      ((φ.isIdentityOnDisk_conj_iff σ₁ hσ₁).not.mpr hnot)
  have hφ₂_fix : φ₂.fixedPoints = {((1 : ℂ) : OnePoint ℂ), ∞} := by
    rw [φ₁.fixedPoints_conj σ₂ hσ₂, hφ₁_fix, image_pair,
      show σ₂.toRiemannSphere.symm ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) from
        (Equiv.symm_apply_eq _).mpr hσ2_1.symm,
      show σ₂.toRiemannSphere.symm q₁ = ∞ from (Equiv.symm_apply_eq _).mpr hσ2_inf.symm]
  have hc0 : φ₂.c = 0 := φ₂.infty_mem_fixedPoints_iff.mp (by simp [hφ₂_fix])
  have hb_eq : φ₂.b = φ₂.d - φ₂.a := by
    have h := (φ₂.coe_mem_fixedPoints_iff 1).mp (by simp [hφ₂_fix])
    rw [hc0, zero_mul, zero_add] at h
    linear_combination -h
  have hd0 : φ₂.d ≠ 0 := φ₂.d_ne_zero
  set lam : ℂ := φ₂.a / φ₂.d
  have hlam0 : lam ≠ 0 := div_ne_zero (fun ha0 ↦ φ₂.det_ne_zero (by
    rw [ha0, hc0, zero_mul, mul_zero, sub_zero])) hd0
  have hlam1 : 1 - lam ≠ 0 := fun h0 ↦ hφ₂_not (φ₂.isIdentityOnDisk_iff_coeffs.mpr (by
    have had : φ₂.a = φ₂.d := (div_eq_one_iff_eq hd0).mp (sub_eq_zero.mp h0).symm
    exact ⟨by rw [hb_eq, had, sub_self], hc0, had⟩))
  have hφ₂_eval : ∀ z : ℂ, φ₂ z = lam * z + (1 - lam) := fun z ↦ by
    rw [φ₂.apply_eq, hc0, zero_mul, zero_add, hb_eq]
    dsimp only [lam]; field_simp [hd0]
  let z₀ : ℂ := (star lam / ((‖lam‖ : ℝ) : ℂ)) * ((1 - lam) / ((‖1 - lam‖ : ℝ) : ℂ))
  have hlam_norm : ‖lam‖ ≠ 0 := (norm_pos_iff.mpr hlam0).ne'
  have h1lam_norm : ‖1 - lam‖ ≠ 0 := (norm_pos_iff.mpr hlam1).ne'
  have hz₀_clo : z₀ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    dsimp only [z₀]
    rw [norm_mul, norm_div (star lam), norm_div (1 - lam), norm_star, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
      div_self hlam_norm, div_self h1lam_norm, mul_one]
  have hsum_norm : ‖lam‖ + ‖1 - lam‖ ≤ 1 := by
    have hle : ‖φ₂ z₀‖ ≤ 1 := mem_closedBall_zero_iff.mp (φ₂.mapsTo_closedBall hz₀_clo)
    have hmul_conj : lam * (star lam / ((‖lam‖ : ℝ) : ℂ)) = ((‖lam‖ : ℝ) : ℂ) := by
      have h1 : lam * star lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.sq_norm]; exact Complex.mul_conj lam
      rw [mul_div_assoc', h1]; push_cast; field_simp [hlam_norm]
    have hval : φ₂ z₀ = (((‖lam‖ + ‖1 - lam‖) / ‖1 - lam‖ : ℝ) : ℂ) * (1 - lam) := by
      rw [hφ₂_eval]; dsimp only [z₀]; rw [← mul_assoc, hmul_conj]; push_cast
      field_simp [h1lam_norm]
    rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)),
      div_mul_cancel₀ _ h1lam_norm] at hle
    exact hle
  have hre_lam : lam.re = ‖lam‖ := by
    have h1 : lam.re ≤ ‖lam‖ := (le_abs_self lam.re).trans (Complex.abs_re_le_norm lam)
    have h2 : (1 - lam).re ≤ ‖1 - lam‖ :=
      (le_abs_self (1 - lam).re).trans (Complex.abs_re_le_norm (1 - lam))
    have h12 : lam.re + (1 - lam).re = 1 := by simp
    linarith
  have him_lam : lam.im = 0 := by
    have hsq : lam.re ^ 2 + lam.im ^ 2 = lam.re ^ 2 := by
      calc lam.re ^ 2 + lam.im ^ 2 = Complex.normSq lam := by simp [Complex.normSq_apply]; ring
        _ = ‖lam‖ ^ 2 := (Complex.sq_norm lam).symm
        _ = lam.re ^ 2 := by rw [hre_lam]
    exact sq_eq_zero_iff.mp (by linarith)
  have hr0 : 0 < lam.re := lt_of_le_of_ne (hre_lam ▸ norm_nonneg lam) fun h0 ↦
    hlam0 (Complex.ext h0.symm him_lam)
  have hr1 : lam.re < 1 := by linarith [norm_pos_iff.mpr hlam1]
  have hlam_real : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him_lam])
  refine ⟨σ, hσ, lam.re, hr0, hr1, fun z hz ↦ ?_⟩
  rw [conj_comp_eqOn φ σ₁ σ₂ hσ₁ hσ₂ hz]
  change φ₂ z = hyperbolicTypeIForm lam.re hr0 hr1 z
  rw [hφ₂_eval, hyperbolicTypeIForm_apply, ← hlam_real]

/-- Every hyperbolic automorphism is conjugate via a disk automorphism to a
`hyperbolicAutForm`. -/
theorem LinearFractionalSelfMap.exists_conj_hyperbolicAutForm
    {φ : LinearFractionalSelfMap} (hφ : φ.IsHA) :
    ∃ (σ : LinearFractionalSelfMap) (hσ : σ.IsDiskAutomorphism)
      (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1),
      Set.EqOn ((σ.invOfAut hσ).comp (φ.comp σ)) (hyperbolicAutForm r hr0 hr1)
        (Metric.ball (0 : ℂ) 1) := by
  rcases hφ with ⟨hnot, α, β, hab, hα, hβ, hfix⟩
  let σ₁ : LinearFractionalSelfMap := rotLFT α hα
  have hσ₁ : σ₁.IsDiskAutomorphism := rotLFT_isDiskAutomorphism α hα
  let φ₁ := (σ₁.invOfAut hσ₁).comp (φ.comp σ₁)
  have hσ1_one : σ₁.toRiemannSphere ((1 : ℂ) : OnePoint ℂ) = (α : OnePoint ℂ) := by simp [σ₁]
  have hβ_clo : β ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hβ.le
  let β₁ : ℂ := σ₁.invOfAut hσ₁ β
  have hβ₁_norm : ‖β₁‖ = 1 :=
    (isDiskAutomorphism_norm_eq_one_iff (σ₁.isDiskAutomorphism_invOfAut hσ₁) hβ_clo).mpr hβ
  have hβ₁_coe : σ₁.toRiemannSphere.symm (β : OnePoint ℂ) = (β₁ : OnePoint ℂ) := by
    rw [← σ₁.toRiemannSphere_invOfAut hσ₁, (σ₁.invOfAut hσ₁).toRiemannSphere_coe_closedBall hβ_clo]
  have hβ₁_ne : β₁ ≠ 1 := fun h ↦ hab (by
    have h' : (β : OnePoint ℂ) = (α : OnePoint ℂ) := by
      rw [← hσ1_one, ← σ₁.toRiemannSphere.apply_symm_apply (β : OnePoint ℂ), hβ₁_coe, h]
    exact (OnePoint.coe_eq_coe.mp h').symm)
  have hφ₁_fix : φ₁.fixedPoints = {((1 : ℂ) : OnePoint ℂ), (β₁ : OnePoint ℂ)} := by
    rw [φ.fixedPoints_conj σ₁ hσ₁, hfix, image_pair, ← hσ1_one,
      σ₁.toRiemannSphere.symm_apply_apply, hβ₁_coe]
  obtain ⟨y₀, hσ2_1, hσ2_m1⟩ := boundaryFixAut_neg_one_of_norm_eq_one hβ₁_norm hβ₁_ne
  let σ₂ := boundaryFixAut 1 y₀ zero_lt_one
  have hσ₂ : σ₂.IsDiskAutomorphism := boundaryFixAut_isDiskAutomorphism 1 y₀ zero_lt_one
  let σ₁₂ := σ₁.comp σ₂
  have hσ₁₂ : σ₁₂.IsDiskAutomorphism := LinearFractionalSelfMap.isDiskAutomorphism_comp hσ₁ hσ₂
  let φ₂ := (σ₂.invOfAut hσ₂).comp (φ₁.comp σ₂)
  have hφ₂_not : ¬ φ₂.IsIdentityOnDisk :=
    (φ₁.isIdentityOnDisk_conj_iff σ₂ hσ₂).not.mpr
      ((φ.isIdentityOnDisk_conj_iff σ₁ hσ₁).not.mpr hnot)
  have hφ₂_fix : φ₂.fixedPoints = {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ)} := by
    rw [φ₁.fixedPoints_conj σ₂ hσ₂, hφ₁_fix, image_pair,
      show σ₂.toRiemannSphere.symm ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) from
        (Equiv.symm_apply_eq _).mpr hσ2_1.symm,
      show σ₂.toRiemannSphere.symm (β₁ : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) from
        (Equiv.symm_apply_eq _).mpr hσ2_m1.symm]
  have h1_eq : φ₂.c + (φ₂.d - φ₂.a) - φ₂.b = 0 := by
    simpa using (φ₂.coe_mem_fixedPoints_iff 1).mp (by simp [hφ₂_fix])
  have hm1_eq : φ₂.c + (φ₂.a - φ₂.d) - φ₂.b = 0 := by
    simpa using (φ₂.coe_mem_fixedPoints_iff (-1)).mp (by simp [hφ₂_fix])
  have hda : φ₂.a = φ₂.d := by linear_combination -(h1_eq - hm1_eq) / 2
  have hbc : φ₂.b = φ₂.c := by linear_combination -(h1_eq + hm1_eq) / 2
  have hd0 : φ₂.d ≠ 0 := φ₂.d_ne_zero
  set k : ℂ := φ₂.c / φ₂.d
  have hk_ne : k ≠ 0 := div_ne_zero (fun hc0 ↦ hφ₂_not (φ₂.isIdentityOnDisk_iff_coeffs.mpr
    ⟨by rw [hbc, hc0], hc0, hda⟩)) hd0
  have hk_lt : ‖k‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hd0)]; exact φ₂.norm_c_lt_norm_d
  have hφ₂_eval : ∀ z : ℂ, φ₂ z = (z + k) / (k * z + 1) := fun z ↦ by
    rw [φ₂.apply_eq, hda, hbc,
      show φ₂.d * z + φ₂.c = φ₂.d * (z + k) by dsimp only [k]; field_simp [hd0],
      show φ₂.c * z + φ₂.d = φ₂.d * (k * z + 1) by dsimp only [k]; field_simp [hd0],
      mul_div_mul_left _ _ hd0]
  have hI_clo : Complex.I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hmI_clo : -Complex.I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hden_I : k * Complex.I + 1 ≠ 0 := fun h0 ↦ φ₂.denom_ne_zero_closedBall Complex.I hI_clo (by
    rw [show φ₂.c * Complex.I + φ₂.d = φ₂.d * (k * Complex.I + 1) by
      dsimp only [k]; field_simp [hd0], h0, mul_zero])
  have hden_mI : k * (-Complex.I) + 1 ≠ 0 := fun h0 ↦
    φ₂.denom_ne_zero_closedBall (-Complex.I) hmI_clo (by
      rw [show φ₂.c * (-Complex.I) + φ₂.d = φ₂.d * (k * (-Complex.I) + 1) by
        dsimp only [k]; field_simp [hd0], h0, mul_zero])
  have hI_le : Complex.normSq (Complex.I + k) ≤ Complex.normSq (k * Complex.I + 1) := by
    have h := mem_closedBall_zero_iff.mp (φ₂.mapsTo_closedBall hI_clo)
    rw [hφ₂_eval, norm_div, div_le_one (norm_pos_iff.mpr hden_I),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm] at h
    exact h
  have hmI_le : Complex.normSq (-Complex.I + k) ≤ Complex.normSq (k * (-Complex.I) + 1) := by
    have h := mem_closedBall_zero_iff.mp (φ₂.mapsTo_closedBall hmI_clo)
    rw [hφ₂_eval, norm_div, div_le_one (norm_pos_iff.mpr hden_mI),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm] at h
    exact h
  have hk_im : k.im = 0 := by
    have hdiff_I : Complex.normSq (k * Complex.I + 1) - Complex.normSq (Complex.I + k) =
        -4 * k.im := by simp [Complex.normSq_apply]; ring
    have hdiff_mI : Complex.normSq (k * (-Complex.I) + 1) - Complex.normSq (-Complex.I + k) =
        4 * k.im := by simp [Complex.normSq_apply]; ring
    linarith
  have hk_real : k = (k.re : ℂ) := Complex.ext rfl (by simp [hk_im])
  have hkre_ne : k.re ≠ 0 := fun h0 ↦ hk_ne (by rw [hk_real, h0]; simp)
  have hkre_abs : |k.re| < 1 := by rwa [hk_real, Complex.norm_real, Real.norm_eq_abs] at hk_lt
  rcases lt_or_gt_of_ne hkre_ne with hneg | hpos
  · have hr0 : 0 < -k.re := neg_pos.mpr hneg
    have hr1 : -k.re < 1 := by linarith [abs_lt.mp hkre_abs]
    let ρ := rotLFT (-1 : ℂ) (by simp)
    have hρ : ρ.IsDiskAutomorphism := rotLFT_isDiskAutomorphism (-1 : ℂ) (by simp)
    refine ⟨σ₁₂.comp ρ, LinearFractionalSelfMap.isDiskAutomorphism_comp hσ₁₂ hρ, -k.re, hr0, hr1,
      fun z hz ↦ ?_⟩
    rw [conj_comp_eqOn φ σ₁₂ ρ hσ₁₂ hρ hz, LinearFractionalSelfMap.comp_apply_of_mem _ _ hz,
      LinearFractionalSelfMap.comp_apply_of_mem _ _ hz, hyperbolicAutForm_apply]
    have hρz : ρ z = -z := by simp [ρ]
    have hρ_inv : ∀ w ∈ Metric.ball (0 : ℂ) 1, (ρ.invOfAut hρ) w = -w := fun w hw ↦ by
      have h1 : (ρ.invOfAut hρ) (ρ (-w)) = -w :=
        ρ.invOfAut_comp_apply hρ (by simpa [mem_ball_zero_iff] using hw)
      simpa [ρ] using h1
    have hmz : ρ z ∈ Metric.ball (0 : ℂ) 1 := ρ.apply_mem_disk hz
    have hφ12 : Set.EqOn ((σ₁₂.invOfAut hσ₁₂).comp (φ.comp σ₁₂)) φ₂ (Metric.ball (0 : ℂ) 1) :=
      fun w hw ↦ conj_comp_eqOn φ σ₁ σ₂ hσ₁ hσ₂ hw
    rw [hρ_inv _ (((σ₁₂.invOfAut hσ₁₂).comp (φ.comp σ₁₂)).apply_mem_disk hmz),
      hφ12 hmz, hφ₂_eval, hρz, hk_real]
    have hden_ne : -(k.re : ℂ) * z + 1 ≠ 0 := by
      intro h0
      have hnorm : ‖-(k.re : ℂ) * z‖ = 1 := by
        rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one]
      have hk_lt1 : ‖k.re‖ < 1 := by simpa [Real.norm_eq_abs] using hkre_abs
      have hlt : ‖-(k.re : ℂ) * z‖ < 1 := by
        rw [norm_mul, norm_neg, Complex.norm_real]
        nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
      exact hlt.ne hnorm
    push_cast
    simp only [Complex.ofReal_re]
    field_simp [hden_ne]
    ring
  · have hr1 : k.re < 1 := (abs_lt.mp hkre_abs).2
    refine ⟨σ₁₂, hσ₁₂, k.re, hpos, hr1, fun z hz ↦ ?_⟩
    rw [conj_comp_eqOn φ σ₁ σ₂ hσ₁ hσ₂ hz]
    change φ₂ z = hyperbolicAutForm k.re hpos hr1 z
    rw [hφ₂_eval, hyperbolicAutForm_apply, ← hk_real]

theorem LinearFractionalSelfMap.IsHA.isDiskAutomorphism {φ : LinearFractionalSelfMap}
    (hφ : φ.IsHA) : φ.IsDiskAutomorphism := by
  obtain ⟨σ, hσ, r, hr0, hr1, hconj⟩ :=
    LinearFractionalSelfMap.exists_conj_hyperbolicAutForm hφ
  rw [← φ.isDiskAutomorphism_conj_iff σ hσ, LinearFractionalSelfMap.isDiskAutomorphism_congr hconj]
  exact hyperbolicAutForm_isDiskAutomorphism r hr0 hr1

theorem LinearFractionalSelfMap.IsHNAI.not_isDiskAutomorphism {φ : LinearFractionalSelfMap}
    (hφ : φ.IsHNAI) : ¬ φ.IsDiskAutomorphism := by
  obtain ⟨σ, hσ, r, hr0, hr1, hconj⟩ :=
    LinearFractionalSelfMap.exists_conj_hyperbolicTypeIForm hφ
  rw [← φ.isDiskAutomorphism_conj_iff σ hσ, LinearFractionalSelfMap.isDiskAutomorphism_congr hconj]
  exact hyperbolicTypeIForm_not_isDiskAutomorphism r hr0 hr1

theorem LinearFractionalSelfMap.IsHNAII.not_isDiskAutomorphism {φ : LinearFractionalSelfMap}
    (hφ : φ.IsHNAII) : ¬ φ.IsDiskAutomorphism := by
  intro haut
  rcases hφ with ⟨hnot, α, β, hα, hβ, hfix⟩
  let a : Complex.UnitDisc := Complex.UnitDisc.mk (-β) (by simpa using hβ)
  let σ := diskAutLFT 1 a
  have hσ : σ.IsDiskAutomorphism := diskAutLFT_isDiskAutomorphism 1 a
  let ψ := (σ.invOfAut hσ).comp (φ.comp σ)
  have hψ_aut : ψ.IsDiskAutomorphism := (φ.isDiskAutomorphism_conj_iff σ hσ).mpr haut
  have hψ_not : ¬ ψ.IsIdentityOnDisk := (φ.isIdentityOnDisk_conj_iff σ hσ).not.mpr hnot
  have hσ0 : σ.toRiemannSphere ((0 : ℂ) : OnePoint ℂ) = (β : OnePoint ℂ) := by
    rw [σ.toRiemannSphere_coe_disk (mem_ball_self zero_lt_one)]; simp [σ, a]
  have hα_clo : α ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hα.le
  let γ : ℂ := σ.invOfAut hσ α
  have hγ_norm : ‖γ‖ = 1 :=
    (isDiskAutomorphism_norm_eq_one_iff (σ.isDiskAutomorphism_invOfAut hσ) hα_clo).mpr hα
  have hγ_coe : σ.toRiemannSphere.symm (α : OnePoint ℂ) = (γ : OnePoint ℂ) := by
    rw [← σ.toRiemannSphere_invOfAut hσ, (σ.invOfAut hσ).toRiemannSphere_coe_closedBall hα_clo]
  have hγ_mem : (γ : OnePoint ℂ) ∈ ψ.fixedPoints := by
    rw [← hγ_coe, φ.mem_fixedPoints_conj_iff, σ.toRiemannSphere.apply_symm_apply]; simp [hfix]
  have h0_mem : ((0 : ℂ) : OnePoint ℂ) ∈ ψ.fixedPoints := by
    rw [φ.mem_fixedPoints_conj_iff, hσ0]; simp [hfix]
  obtain ⟨u, b, hstd⟩ := ψ.isDiskAutomorphism_iff_standard.mp hψ_aut
  have hb0 : (b : ℂ) = 0 := by
    have h0 := (ψ.coe_mem_fixedPoints_disk_iff (mem_ball_self zero_lt_one)).mp h0_mem
    have h0' := hstd (mem_ball_self zero_lt_one)
    rw [h0] at h0'
    simp only [sub_zero, zero_sub, mul_zero, div_one, mul_neg] at h0'
    have h0'' : (u : ℂ) * (b : ℂ) = 0 := by linear_combination h0'
    exact (mul_eq_zero.mp h0'').resolve_left u.coe_ne_zero
  have hrot : Set.EqOn ψ (rotLFT (u : ℂ) (Circle.norm_coe u)) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ by
      have hz' := hstd hz
      simp only [hb0, star_zero, zero_mul, sub_zero, div_one] at hz'
      rw [hz', rotLFT_apply]
  have hu1 : (u : ℂ) ≠ 1 := fun h ↦ hψ_not (ψ.isIdentityOnDisk_iff.mpr fun z hz ↦ by
    rw [hrot hz, rotLFT_apply, h, one_mul, id_eq])
  have hψ_fix : ψ.fixedPoints = {((0 : ℂ) : OnePoint ℂ), ∞} := by
    have h1 : ψ.toRiemannSphere = (rotLFT (u : ℂ) (Circle.norm_coe u)).toRiemannSphere :=
      LinearFractionalSelfMap.toRiemannSphere_congr hrot
    have h2 : ψ.fixedPoints = (rotLFT (u : ℂ) (Circle.norm_coe u)).fixedPoints := by
      ext p; simp [LinearFractionalSelfMap.mem_fixedPoints_iff, h1]
    rw [h2, rotLFT_fixedPoints _ (Circle.norm_coe u) hu1]
  rw [hψ_fix, mem_insert_iff, mem_singleton_iff] at hγ_mem
  rcases hγ_mem with h1 | h2
  · rw [OnePoint.coe_eq_coe] at h1; rw [h1, norm_zero] at hγ_norm; exact zero_ne_one hγ_norm
  · exact OnePoint.coe_ne_infty γ h2

/-! ### Derivatives and unique attracting fixed point of a hyperbolic automorphism -/

private lemma eval_eq_of_eqOn {φ ψ : LinearFractionalSelfMap}
    (h : Set.EqOn φ ψ (Metric.ball (0 : ℂ) 1)) : (φ : ℂ → ℂ) = ψ := by
  obtain ⟨μ, hμ, ha, hb, hc, hd⟩ := LinearFractionalSelfMap.exists_proportional_of_eqOn h
  ext z
  rw [ψ.apply_eq, φ.apply_eq, ha, hb, hc, hd,
    show μ * φ.a * z + μ * φ.b = μ * (φ.a * z + φ.b) by ring,
    show μ * φ.c * z + μ * φ.d = μ * (φ.c * z + φ.d) by ring, mul_div_mul_left _ _ hμ]

private lemma comp_coeffs (φ ψ : LinearFractionalSelfMap) :
    (φ.comp ψ).a = φ.a * ψ.a + φ.b * ψ.c ∧ (φ.comp ψ).b = φ.a * ψ.b + φ.b * ψ.d ∧
      (φ.comp ψ).c = φ.c * ψ.a + φ.d * ψ.c ∧ (φ.comp ψ).d = φ.c * ψ.b + φ.d * ψ.d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← (φ.comp ψ).mobiusMatrix_00, φ.mobiusMatrix_comp ψ]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← (φ.comp ψ).mobiusMatrix_01, φ.mobiusMatrix_comp ψ]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← (φ.comp ψ).mobiusMatrix_10, φ.mobiusMatrix_comp ψ]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← (φ.comp ψ).mobiusMatrix_11, φ.mobiusMatrix_comp ψ]
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma comp_apply_of_denom_ne_zero (φ ψ : LinearFractionalSelfMap) {z : ℂ}
    (hψ : ψ.c * z + ψ.d ≠ 0) : (φ.comp ψ) z = φ (ψ z) := by
  rcases comp_coeffs φ ψ with ⟨ha, hb, hc, hd⟩
  simp only [LinearFractionalSelfMap.apply_eq]
  rw [ha, hb, hc, hd]
  field_simp [hψ]
  congr 1 <;> ring

private lemma differentiableAt_of_denom_ne_zero (φ : LinearFractionalSelfMap) {z : ℂ}
    (hz : φ.c * z + φ.d ≠ 0) : DifferentiableAt ℂ φ z := by
  rw [φ.coe_def]
  exact (((hasDerivAt_id z).const_mul φ.a).add_const φ.b).div
    (((hasDerivAt_id z).const_mul φ.c).add_const φ.d) hz |>.differentiableAt

private lemma deriv_conj_of_mem_closedBall (φ σ : LinearFractionalSelfMap)
    (hσ : σ.IsDiskAutomorphism) {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1)
    (hφ_fix : φ (σ w) = σ w) :
    deriv φ (σ w) = deriv ((σ.invOfAut hσ).comp (φ.comp σ)) w := by
  let τ := σ.invOfAut hσ
  let ψ := τ.comp (φ.comp σ)
  have hσw_clo : σ w ∈ Metric.closedBall (0 : ℂ) 1 := σ.mapsTo_closedBall hw
  have hτ_eq : τ (σ w) = w := OnePoint.coe_eq_coe.mp (by
    rw [← τ.toRiemannSphere_coe_closedBall hσw_clo,
      LinearFractionalSelfMap.toRiemannSphere_invOfAut,
      ← σ.toRiemannSphere_coe_closedBall hw, σ.toRiemannSphere.symm_apply_apply])
  have hψ_eq : ψ w = w := OnePoint.coe_eq_coe.mp (by
    rw [← ψ.toRiemannSphere_coe_closedBall hw, LinearFractionalSelfMap.toRiemannSphere_conj,
      σ.toRiemannSphere_coe_closedBall hw, φ.toRiemannSphere_coe_closedBall hσw_clo, hφ_fix,
      ← σ.toRiemannSphere_coe_closedBall hw, σ.toRiemannSphere.symm_apply_apply])
  have hφ_eq_comp : (φ : ℂ → ℂ) = σ.comp (ψ.comp τ) := by
    refine eval_eq_of_eqOn fun z hz ↦ ?_
    have hτz : τ z ∈ Metric.ball (0 : ℂ) 1 := τ.apply_mem_disk hz
    dsimp only [ψ]
    rw [LinearFractionalSelfMap.comp_apply_of_mem _ _ hz,
      LinearFractionalSelfMap.comp_apply_of_mem _ _ hz,
      LinearFractionalSelfMap.comp_apply_of_mem _ _ hτz,
      LinearFractionalSelfMap.comp_apply_of_mem _ _ hτz]
    have h1 : (σ ∘ τ) z = z := σ.comp_invOfAut_apply hσ hz
    have h2 : (σ ∘ τ) (φ z) = φ z := σ.comp_invOfAut_apply hσ (φ.apply_mem_disk hz)
    dsimp only [Function.comp_apply] at h1 h2
    rw [h1, h2]
  have hστ_eq_id : ((σ.comp τ : LinearFractionalSelfMap) : ℂ → ℂ) = id := by
    have h : ((σ.comp τ : LinearFractionalSelfMap) : ℂ → ℂ) = idLFT := by
      refine eval_eq_of_eqOn fun z hz ↦ ?_
      rw [LinearFractionalSelfMap.comp_apply_of_mem _ _ hz, idLFT_apply]
      exact σ.comp_invOfAut_apply hσ hz
    ext z
    rw [h, idLFT_apply, id_eq]
  have hτ_den0 : τ.c * σ w + τ.d ≠ 0 := τ.denom_ne_zero_closedBall (σ w) hσw_clo
  have hψ_den0 : ψ.c * w + ψ.d ≠ 0 := ψ.denom_ne_zero_closedBall w hw
  have hσ_den0 : σ.c * w + σ.d ≠ 0 := σ.denom_ne_zero_closedBall w hw
  have hτ_diff : DifferentiableAt ℂ τ (σ w) := differentiableAt_of_denom_ne_zero τ hτ_den0
  have hψ_diff : DifferentiableAt ℂ ψ w := differentiableAt_of_denom_ne_zero ψ hψ_den0
  have hσ_diff : DifferentiableAt ℂ σ w := differentiableAt_of_denom_ne_zero σ hσ_den0
  have hψτ_den0 : (ψ.comp τ).c * σ w + (ψ.comp τ).d ≠ 0 := by
    rcases comp_coeffs ψ τ with ⟨_, _, hc, hd⟩
    have hfac : (ψ.c * τ.a + ψ.d * τ.c) * σ w + (ψ.c * τ.b + ψ.d * τ.d) =
        (ψ.c * τ (σ w) + ψ.d) * (τ.c * σ w + τ.d) := by
      rw [τ.apply_eq]; field_simp [hτ_den0]; ring
    rw [hc, hd, hfac, hτ_eq]
    exact mul_ne_zero hψ_den0 hτ_den0
  have hev_τ : ∀ᶠ z in nhds (σ w), τ.c * z + τ.d ≠ 0 :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually_ne hτ_den0
  have hev_ψτ : ∀ᶠ z in nhds (σ w), (ψ.comp τ).c * z + (ψ.comp τ).d ≠ 0 :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually_ne
      hψτ_den0
  have hev_eq : (φ : ℂ → ℂ) =ᶠ[nhds (σ w)] (σ ∘ (ψ ∘ τ)) := by
    filter_upwards [hev_τ, hev_ψτ] with z hzτ hzψτ
    have h1 := congrFun hφ_eq_comp z
    rw [comp_apply_of_denom_ne_zero σ (ψ.comp τ) hzψτ,
      comp_apply_of_denom_ne_zero ψ τ hzτ] at h1
    exact h1
  have hev_id : (σ ∘ τ) =ᶠ[nhds (σ w)] id := by
    filter_upwards [hev_τ] with z hzτ
    have h1 := congrFun hστ_eq_id z
    rw [comp_apply_of_denom_ne_zero σ τ hzτ] at h1
    exact h1
  have hτ_has : HasDerivAt τ (deriv τ (σ w)) (σ w) := hτ_diff.hasDerivAt
  have hψ_has : HasDerivAt ψ (deriv ψ w) (τ (σ w)) := by rw [hτ_eq]; exact hψ_diff.hasDerivAt
  have hσ_has : HasDerivAt σ (deriv σ w) (ψ (τ (σ w))) := by
    rw [hτ_eq, hψ_eq]; exact hσ_diff.hasDerivAt
  have hσ_has' : HasDerivAt σ (deriv σ w) (τ (σ w)) := by rw [hτ_eq]; exact hσ_diff.hasDerivAt
  have hderiv_id : deriv σ w * deriv τ (σ w) = 1 := by
    have h1 := (hσ_has'.comp (σ w) hτ_has).deriv
    have h2 := hev_id.deriv_eq
    rw [h1, (hasDerivAt_id (σ w)).deriv] at h2
    exact h2
  have hcomp := (hσ_has.comp (σ w) (hψ_has.comp (σ w) hτ_has)).deriv
  rw [hev_eq.deriv_eq, hcomp,
    show deriv σ w * (deriv ψ w * deriv τ (σ w)) =
      (deriv σ w * deriv τ (σ w)) * deriv ψ w by ring,
    hderiv_id, one_mul]

private lemma deriv_hyperbolicAutForm_neg_one (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    deriv (hyperbolicAutForm r hr0 hr1) (-1) = (((1 + r) / (1 - r) : ℝ) : ℂ) := by
  have hden0 : (r : ℂ) * (-1) + 1 ≠ 0 := by exact_mod_cast (by linarith : r * (-1) + 1 ≠ 0)
  have hdiv : HasDerivAt (fun z : ℂ ↦ (z + (r : ℂ)) / ((r : ℂ) * z + 1))
      ((1 * ((r : ℂ) * (-1) + 1) - (-1 + (r : ℂ)) * (r : ℂ)) / ((r : ℂ) * (-1) + 1) ^ 2)
      (-1) :=
    ((hasDerivAt_id (-1 : ℂ)).add_const (r : ℂ)).div
      (by simpa using ((hasDerivAt_id (-1 : ℂ)).const_mul (r : ℂ)).add_const (1 : ℂ)) hden0
  have heq : (hyperbolicAutForm r hr0 hr1 : ℂ → ℂ) =
      fun z : ℂ ↦ (z + (r : ℂ)) / ((r : ℂ) * z + 1) :=
    funext (hyperbolicAutForm_apply r hr0 hr1)
  rw [heq, hdiv.deriv, show (r : ℂ) * (-1) + 1 = 1 - (r : ℂ) by ring]
  have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 - r ≠ 0)
  push_cast; field_simp [h1r]; ring

/-- Every hyperbolic disk automorphism has a unique fixed point `α ∈ Metric.sphere (0 : ℂ) 1`
such that `0 < φ'(α) < 1`. -/
theorem LinearFractionalSelfMap.IsHA.exists_unique_attracting_fixedPt
    {φ : LinearFractionalSelfMap} (hφ : φ.IsHA) :
    ∃! α : ℂ, α ∈ Metric.sphere (0 : ℂ) 1 ∧ φ α = α ∧
      ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ deriv φ α = (κ : ℂ) := by
  obtain ⟨σ, hσ, r, hr0, hr1, hconj⟩ :=
    LinearFractionalSelfMap.exists_conj_hyperbolicAutForm hφ
  let ψ := (σ.invOfAut hσ).comp (φ.comp σ)
  have hψ_eq : (ψ : ℂ → ℂ) = hyperbolicAutForm r hr0 hr1 := eval_eq_of_eqOn hconj
  have hψ_sphere : ψ.toRiemannSphere = (hyperbolicAutForm r hr0 hr1).toRiemannSphere :=
    LinearFractionalSelfMap.toRiemannSphere_congr hconj
  have hψ_fix : ψ.fixedPoints = {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ)} := by
    have h : ψ.fixedPoints = (hyperbolicAutForm r hr0 hr1).fixedPoints := by
      ext p; simp [LinearFractionalSelfMap.mem_fixedPoints_iff, hψ_sphere]
    rwa [hyperbolicAutForm_fixedPoints r hr0 hr1] at h
  have h1_clo : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hm1_clo : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hfix_pt (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1)
      (hm : (w : OnePoint ℂ) ∈ ψ.fixedPoints) : φ (σ w) = σ w := by
    rw [φ.mem_fixedPoints_conj_iff σ hσ, σ.toRiemannSphere_coe_closedBall hw,
      φ.coe_mem_fixedPoints_closedBall_iff (σ.mapsTo_closedBall hw)] at hm
    exact hm
  have hφ_1 : φ (σ 1) = σ 1 := hfix_pt 1 h1_clo (by simp [hψ_fix])
  have hφ_m1 : φ (σ (-1)) = σ (-1) := hfix_pt (-1) hm1_clo (by simp [hψ_fix])
  refine ⟨σ 1, ⟨?_, hφ_1, (1 - r) / (1 + r), div_pos (by linarith) (by linarith),
    (div_lt_one (by linarith)).mpr (by linarith), ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    exact (isDiskAutomorphism_norm_eq_one_iff hσ h1_clo).mpr (by simp)
  · rw [deriv_conj_of_mem_closedBall φ σ hσ h1_clo hφ_1]
    change deriv ψ 1 = (((1 - r) / (1 + r) : ℝ) : ℂ)
    rw [hψ_eq, deriv_hyperbolicAutForm_one r hr0 hr1]; push_cast; rfl
  · rintro α' ⟨hα'_sph, hα'_fix, κ', hκ'0, hκ'1, hderiv'⟩
    have hα'_clo : α' ∈ Metric.closedBall (0 : ℂ) 1 := sphere_subset_closedBall hα'_sph
    have hmem' : (α' : OnePoint ℂ) ∈ φ.fixedPoints :=
      (φ.coe_mem_fixedPoints_closedBall_iff hα'_clo).mpr hα'_fix
    have hsymm : σ.toRiemannSphere.symm (α' : OnePoint ℂ) ∈ ψ.fixedPoints := by
      rwa [φ.mem_fixedPoints_conj_iff σ hσ, σ.toRiemannSphere.apply_symm_apply]
    have hcoe_eq {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1)
        (h : σ.toRiemannSphere.symm (α' : OnePoint ℂ) = (w : OnePoint ℂ)) : α' = σ w := by
      have := congrArg σ.toRiemannSphere h
      rwa [σ.toRiemannSphere.apply_symm_apply, σ.toRiemannSphere_coe_closedBall hw,
        OnePoint.coe_eq_coe] at this
    rw [hψ_fix, mem_insert_iff, mem_singleton_iff] at hsymm
    rcases hsymm with h1 | hm1
    · exact hcoe_eq h1_clo h1
    · rw [hcoe_eq hm1_clo hm1, deriv_conj_of_mem_closedBall φ σ hσ hm1_clo hφ_m1] at hderiv'
      change deriv ψ (-1) = (κ' : ℂ) at hderiv'
      rw [hψ_eq, deriv_hyperbolicAutForm_neg_one r hr0 hr1] at hderiv'
      have hκ'_eq : (1 + r) / (1 - r) = κ' := Complex.ofReal_injective hderiv'
      have hgt1 : 1 < (1 + r) / (1 - r) := (one_lt_div (by linarith)).mpr (by linarith)
      linarith

end Papers.arxiv_2603_10575
