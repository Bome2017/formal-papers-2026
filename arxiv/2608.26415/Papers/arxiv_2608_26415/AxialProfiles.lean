module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau, Hansol Park, "Stability
   of equilibria of an aggregation-diffusion energy on sphere", arXiv:2608.26415v1,
   https://arxiv.org/abs/2608.26415v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26415.Defs

/-!
# Axial Equilibrium Profiles on the Unit Sphere (`S^d`)

Positive-part characterization of canonical Euler–Lagrange equilibria and explicit axially
symmetric full-support and strictly cap-supported equilibrium profiles on the `d`-dimensional
round unit sphere `S^d ⊆ ℝ^(d + 1)`, formalized in Lean under standard Lean axioms.

## Main declarations

* **Positive-part Euler–Lagrange characterization**:
  `isCanonicalEquilibrium_iff_eq_profile`.
* **Full-support axial equilibrium profiles**:
  `fullSupportProfile`, `fullSupportProfile_def`, `fullSupportProfile_eq_inner`,
  `continuous_fullSupportProfile`, `fullSupportProfile_nonneg`, `tsupport_fullSupportProfile`,
  `centerOfMass_fullSupportProfile`, `isCanonicalEquilibrium_fullSupportProfile`.
* **Strictly cap-supported axial equilibrium profiles**:
  `strictSupportProfile`, `strictSupportProfile_def`, `strictSupportProfile_eq_max`,
  `continuous_strictSupportProfile`, `strictSupportProfile_nonneg`,
  `tsupport_strictSupportProfile`, `centerOfMass_strictSupportProfile`,
  `isCanonicalEquilibrium_strictSupportProfile`.

## Source correspondence

* `main.tex`, Section 2:
  - Connected-support Euler–Lagrange profile equivalence: `isCanonicalEquilibrium_iff_eq_profile`.
  - Full-support axial profile and integral consistency system:
    `fullSupportProfile`, `tsupport_fullSupportProfile`, `centerOfMass_fullSupportProfile`,
    `isCanonicalEquilibrium_fullSupportProfile`.
  - Strictly supported axial profile and cap integral consistency system:
    `strictSupportProfile`, `tsupport_strictSupportProfile`,
    `centerOfMass_strictSupportProfile`, `isCanonicalEquilibrium_strictSupportProfile`.

## Formalization Notes

None in the profile characterizations and integral bridge theorems formalized in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Positive-Part Profile Characterization of Canonical Equilibria -/

/-- Equivalence between `IsCanonicalEquilibrium` and the explicit positive-part profile formula on
`UnitSphere d` (`d ≥ 1`, `1 < m`). -/
theorem isCanonicalEquilibrium_iff_eq_profile {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) (κ : ℝ)
    {ρ : UnitSphere d → ℝ} {lam : ℝ} :
    IsCanonicalEquilibrium d m κ ρ lam ↔
      IsProbDensity d ρ ∧ ∀ x : UnitSphere d,
        ρ x = (((m - 1) / m) *
          max 0 (lam + κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫)) ^ (1 / (m - 1)) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hinv_pos : 0 < 1 / (m - 1) := one_div_pos.mpr hm1
  refine ⟨fun h ↦ ⟨h.isProbDensity, fun x ↦ ?_⟩, fun ⟨hprob, hprof⟩ ↦ ?_⟩
  · by_cases hx : x ∈ tsupport ρ
    · have hge : 0 ≤ lam + κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ := by
        have hx' := h.tsupport_eq ▸ hx; simp only [Set.mem_ofPred_eq] at hx'; linarith
      have hfv := h.firstVarExpr_eq hx
      rw [firstVarExpr_def] at hfv
      have hrpow : ρ x ^ (m - 1) =
          ((m - 1) / m) * (lam + κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) := by
        have h1 : (m / (m - 1)) * ρ x ^ (m - 1) =
            lam + κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ := by linarith
        calc ρ x ^ (m - 1) = ((m - 1) / m) * ((m / (m - 1)) * ρ x ^ (m - 1)) := by
              field_simp [hm0.ne', hm1.ne']
          _ = ((m - 1) / m) * (lam + κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) := by rw [h1]
      rw [max_eq_right hge, ← hrpow, ← Real.rpow_mul (h.isProbDensity.nonneg x),
        mul_one_div_cancel hm1.ne', Real.rpow_one]
    · have hx0 : ρ x = 0 := Function.notMem_support.mp fun hs ↦ hx (subset_tsupport ρ hs)
      have hlt : lam + κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ < 0 := by
        have hx' : x ∉ {y : UnitSphere d |
            0 ≤ κ * ⟪centerOfMass d ρ, (y : AmbientSpace d)⟫ + lam} := h.tsupport_eq ▸ hx
        simp only [Set.mem_ofPred_eq, not_le] at hx'; linarith
      rw [hx0, max_eq_left hlt.le, mul_zero, Real.zero_rpow hinv_pos.ne']
  · have hcont : Continuous ρ := by
      rw [funext hprof]
      exact ((continuous_const.mul (continuous_const.max
        (continuous_const.add (continuous_const.mul
          (continuous_const.inner continuous_subtype_val))))).rpow_const fun _ ↦ Or.inr hinv_pos.le)
    have hsupp : Function.support ρ =
        {x : UnitSphere d | 0 < κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ + lam} := by
      ext x
      rw [Function.mem_support, hprof x, Set.mem_ofPred_eq]
      refine ⟨fun hne ↦ ?_, fun hpos ↦ (Real.rpow_pos_of_pos (mul_pos (div_pos hm1 hm0)
        (lt_max_of_lt_right (by linarith))) _).ne'⟩
      by_contra hle; push Not at hle
      rw [max_eq_left (by linarith), mul_zero, Real.zero_rpow hinv_pos.ne'] at hne
      exact hne rfl
    have hne_supp : (Function.support ρ).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at hemp
      have h0 : ∫ x, ρ x ∂sphereMeasure d = 0 := by simp [hemp]
      linarith [hprob.integral_eq_one]
    have htsupp : tsupport ρ =
        {x : UnitSphere d | 0 ≤ κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ + lam} := by
      rw [tsupport, hsupp]
      set v : AmbientSpace d := κ • centerOfMass d ρ
      have hv_eq : ∀ x : UnitSphere d,
          κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ = ⟪v, (x : AmbientSpace d)⟫ :=
        fun x ↦ (real_inner_smul_left _ _ _).symm
      simp_rw [hv_eq]
      obtain ⟨x₁, hx₁⟩ := hne_supp
      rw [hsupp] at hx₁; simp only [Set.mem_ofPred_eq, hv_eq] at hx₁
      rcases eq_or_ne v 0 with hv0 | hv0
      · simp only [hv0, inner_zero_left, zero_add] at hx₁ ⊢
        have hu1 : {x : UnitSphere d | 0 < lam} = univ := eq_univ_of_forall fun _ ↦ hx₁
        have hu2 : {x : UnitSphere d | 0 ≤ lam} = univ := eq_univ_of_forall fun _ ↦ hx₁.le
        rw [hu1, hu2, closure_univ]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let u : UnitSphere d := ⟨‖v‖⁻¹ • v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hnv.le,
            inv_mul_cancel₀ hnv.ne']⟩
        have hu_inner : ∀ x : UnitSphere d,
            ⟪v, (x : AmbientSpace d)⟫ = ‖v‖ * ⟪(u : AmbientSpace d), (x : AmbientSpace d)⟫ := by
          intro x
          have hv' : v = ‖v‖ • (u : AmbientSpace d) := by simp [u, smul_inv_smul₀ hnv.ne']
          conv_lhs => rw [hv']
          exact real_inner_smul_left _ _ _
        have ht_lt : -lam / ‖v‖ < 1 := by
          rw [div_lt_one hnv]
          have hle : ⟪(u : AmbientSpace d), (x₁ : AmbientSpace d)⟫ ≤ 1 :=
            (inner_unitSphere_mem_Icc u x₁).2
          rw [hu_inner] at hx₁; nlinarith
        have hset1 : {x : UnitSphere d | 0 < ⟪v, (x : AmbientSpace d)⟫ + lam} =
            {x : UnitSphere d | -lam / ‖v‖ < ⟪(u : AmbientSpace d), (x : AmbientSpace d)⟫} := by
          ext x; simp only [Set.mem_ofPred_eq, hu_inner, div_lt_iff₀ hnv]
          constructor <;> intro h <;> linarith
        have hset2 : {x : UnitSphere d | 0 ≤ ⟪v, (x : AmbientSpace d)⟫ + lam} =
            {x : UnitSphere d | -lam / ‖v‖ ≤ ⟪(u : AmbientSpace d), (x : AmbientSpace d)⟫} := by
          ext x; simp only [Set.mem_ofPred_eq, hu_inner, div_le_iff₀ hnv]
          constructor <;> intro h <;> linarith
        rw [hset1, hset2]; exact closure_lt_inner_eq_le_inner hd u ht_lt
    refine ⟨hcont, hprob, htsupp, fun x hx ↦ ?_⟩
    rw [htsupp, Set.mem_ofPred_eq] at hx
    have hge : 0 ≤ lam + κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ := by linarith
    rw [firstVarExpr_def, hprof x, max_eq_right hge,
      ← Real.rpow_mul (mul_nonneg (div_pos hm1 hm0).le hge), one_div_mul_cancel hm1.ne',
      Real.rpow_one]
    field_simp [hm0.ne', hm1.ne']; ring

/-! ### 2. Full-Support and Strictly Cap-Supported Axial Profiles -/

/-- Explicit axially symmetric full-support profile
`(((m - 1) κ s / m) * (cos(colatitude x₀ x) - η)) ^ (1 / (m - 1))`. -/
def fullSupportProfile (d : ℕ) (m κ s η : ℝ) (x₀ x : UnitSphere d) : ℝ :=
  (((m - 1) * κ * s / m) * (Real.cos (colatitude x₀ x) - η)) ^ (1 / (m - 1))

/-- Definitional unfolding of `fullSupportProfile`. -/
theorem fullSupportProfile_def (d : ℕ) (m κ s η : ℝ) (x₀ x : UnitSphere d) :
    fullSupportProfile d m κ s η x₀ x =
      (((m - 1) * κ * s / m) * (Real.cos (colatitude x₀ x) - η)) ^ (1 / (m - 1)) := (rfl)

/-- Inner-product form of `fullSupportProfile`. -/
theorem fullSupportProfile_eq_inner (d : ℕ) (m κ s η : ℝ) (x₀ x : UnitSphere d) :
    fullSupportProfile d m κ s η x₀ x =
      (((m - 1) * κ * s / m) *
        (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η)) ^ (1 / (m - 1)) := by
  rw [fullSupportProfile_def, cos_colatitude]

/-- Continuity of `fullSupportProfile` for `1 < m`. -/
theorem continuous_fullSupportProfile {d : ℕ} {m : ℝ} (hm : 1 < m) (κ s η : ℝ)
    (x₀ : UnitSphere d) : Continuous (fullSupportProfile d m κ s η x₀) := by
  have hm1 : 0 ≤ 1 / (m - 1) := one_div_nonneg.mpr (sub_pos.mpr hm).le
  exact ((continuous_const.mul ((Real.continuous_cos.comp (continuous_colatitude x₀)).sub
    continuous_const)).rpow_const fun _ ↦ Or.inr hm1)

/-- Nonnegativity of `fullSupportProfile` for `1 < m`, `0 ≤ κ`, `0 ≤ s`, `η ≤ -1`. -/
theorem fullSupportProfile_nonneg {d : ℕ} {m κ s η : ℝ} (hm : 1 < m) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hη : η ≤ -1) (x₀ x : UnitSphere d) :
    0 ≤ fullSupportProfile d m κ s η x₀ x := by
  rw [fullSupportProfile_eq_inner]
  have hc : -1 ≤ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ :=
    (inner_unitSphere_mem_Icc x₀ x).1
  have hm1 : 0 ≤ (m - 1) * κ * s / m :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) hκ) hs) (by linarith)
  exact Real.rpow_nonneg (mul_nonneg hm1 (by linarith)) _

/-- Topological support of `fullSupportProfile` is `Set.univ` for `d ≥ 1`, `1 < m`, `0 < κ`,
`0 < s`, and `η ≤ -1`. -/
theorem tsupport_fullSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s η : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hs : 0 < s) (hη : η ≤ -1) (x₀ : UnitSphere d) :
    tsupport (fullSupportProfile d m κ s η x₀) = univ := by
  have hfac : 0 < (m - 1) * κ * s / m :=
    div_pos (mul_pos (mul_pos (by linarith) hκ) hs) (by linarith)
  have hsupp : {x : UnitSphere d | η < ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫} ⊆
      Function.support (fullSupportProfile d m κ s η x₀) := by
    intro x (hx : η < _)
    rw [Function.mem_support, fullSupportProfile_eq_inner]
    exact (Real.rpow_pos_of_pos (mul_pos hfac (sub_pos.mpr hx)) _).ne'
  refine Subset.antisymm (subset_univ _) ?_
  have huniv : ({x : UnitSphere d | η ≤ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫}) = univ :=
    eq_univ_of_forall fun x ↦ hη.trans (inner_unitSphere_mem_Icc x₀ x).1
  calc univ
      = {x : UnitSphere d | η ≤ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫} := huniv.symm
    _ = closure {x : UnitSphere d | η < ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫} :=
        (closure_lt_inner_eq_le_inner hd x₀ (by linarith)).symm
    _ ⊆ tsupport (fullSupportProfile d m κ s η x₀) := closure_mono hsupp

/-- Explicit axially symmetric cap-supported profile
`if colatitude x₀ x ≤ φ then (((m - 1) κ s / m) * (cos(colatitude x₀ x) - cos φ))^(1 / (m - 1))`
`else 0`. -/
def strictSupportProfile (d : ℕ) (m κ s φ : ℝ) (x₀ x : UnitSphere d) : ℝ :=
  if colatitude x₀ x ≤ φ then
    (((m - 1) * κ * s / m) * (Real.cos (colatitude x₀ x) - Real.cos φ)) ^ (1 / (m - 1))
  else 0

/-- Definitional unfolding of `strictSupportProfile`. -/
theorem strictSupportProfile_def (d : ℕ) (m κ s φ : ℝ) (x₀ x : UnitSphere d) :
    strictSupportProfile d m κ s φ x₀ x =
      if colatitude x₀ x ≤ φ then
        (((m - 1) * κ * s / m) * (Real.cos (colatitude x₀ x) - Real.cos φ)) ^ (1 / (m - 1))
      else 0 := (rfl)

/-- Positive-part rewrite of `strictSupportProfile` for `1 < m` and `φ ∈ [0, π]`. -/
theorem strictSupportProfile_eq_max {d : ℕ} {m : ℝ} (hm : 1 < m) (κ s : ℝ) {φ : ℝ}
    (hφ : φ ∈ Icc 0 Real.pi) (x₀ x : UnitSphere d) :
    strictSupportProfile d m κ s φ x₀ x =
      (((m - 1) * κ * s / m) *
        max 0 (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - Real.cos φ)) ^ (1 / (m - 1)) := by
  have hm1 : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
  rw [strictSupportProfile_def, cos_colatitude]
  split_ifs with hx
  · rw [max_eq_right (sub_nonneg.mpr ((mem_closedCap_iff_cos_le hφ).mp hx))]
  · have hlt : ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ < Real.cos φ :=
      not_le.mp (mt (mem_closedCap_iff_cos_le hφ).mpr hx)
    rw [max_eq_left (sub_nonpos.mpr hlt.le), mul_zero, Real.zero_rpow hm1.ne']

/-- Continuity of `strictSupportProfile` on `UnitSphere d` for `1 < m` and `φ ∈ [0, π]`. -/
theorem continuous_strictSupportProfile {d : ℕ} {m : ℝ} (hm : 1 < m) (κ s : ℝ) {φ : ℝ}
    (hφ : φ ∈ Icc 0 Real.pi) (x₀ : UnitSphere d) :
    Continuous (strictSupportProfile d m κ s φ x₀) := by
  have hm1 : 0 ≤ 1 / (m - 1) := one_div_nonneg.mpr (sub_pos.mpr hm).le
  rw [funext (strictSupportProfile_eq_max hm κ s hφ x₀)]
  exact ((continuous_const.mul (continuous_const.max
    ((continuous_const.inner continuous_subtype_val).sub continuous_const))).rpow_const
    fun _ ↦ Or.inr hm1)

/-- Nonnegativity of `strictSupportProfile` for `1 < m`, `0 ≤ κ`, `0 ≤ s`, `φ ∈ [0, π]`. -/
theorem strictSupportProfile_nonneg {d : ℕ} {m κ s φ : ℝ} (hm : 1 < m) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hφ : φ ∈ Icc 0 Real.pi) (x₀ x : UnitSphere d) :
    0 ≤ strictSupportProfile d m κ s φ x₀ x := by
  rw [strictSupportProfile_eq_max hm κ s hφ]
  have hfac : 0 ≤ (m - 1) * κ * s / m :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) hκ) hs) (by linarith)
  exact Real.rpow_nonneg (mul_nonneg hfac (le_max_left _ _)) _

/-- Topological support of `strictSupportProfile` equals `closedCap x₀ φ` for `d ≥ 1`, `1 < m`,
`0 < κ`, `0 < s`, and `φ ∈ (0, π]`. -/
theorem tsupport_strictSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioc 0 Real.pi) (x₀ : UnitSphere d) :
    tsupport (strictSupportProfile d m κ s φ x₀) = closedCap x₀ φ := by
  have hφ_Icc : φ ∈ Icc 0 Real.pi := ⟨hφ.1.le, hφ.2⟩
  have hm1 : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
  have hfac : 0 < (m - 1) * κ * s / m :=
    div_pos (mul_pos (mul_pos (by linarith) hκ) hs) (by linarith)
  have hcos_lt : Real.cos φ < 1 :=
    Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hφ_Icc hφ.1
  have hsupp : Function.support (strictSupportProfile d m κ s φ x₀) =
      {x : UnitSphere d | Real.cos φ < ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫} := by
    ext x
    rw [Function.mem_support, strictSupportProfile_eq_max hm κ s hφ_Icc, Set.mem_ofPred_eq]
    refine ⟨fun hne ↦ ?_, fun hlt ↦
      (Real.rpow_pos_of_pos (mul_pos hfac (lt_max_of_lt_right (sub_pos.mpr hlt))) _).ne'⟩
    by_contra hle; push Not at hle
    rw [max_eq_left (sub_nonpos.mpr hle), mul_zero, Real.zero_rpow hm1.ne'] at hne
    exact hne rfl
  rw [tsupport, hsupp, closure_lt_inner_eq_le_inner hd x₀ hcos_lt]
  ext x; exact (mem_closedCap_iff_cos_le hφ_Icc).symm

/-! ### 3. Integral Consistency Systems and Canonical Equilibrium Bridge Theorems -/

/-- Centre of mass of `fullSupportProfile` when `s` solves the axial first-moment consistency
equation (`d ≥ 1`, `1 < m`, `0 ≤ κ`, `0 ≤ s`, `η ≤ -1`). -/
theorem centerOfMass_fullSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s η : ℝ} (hm : 1 < m)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hη : η ≤ -1) (x₀ : UnitSphere d)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      (∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) = s) :
    centerOfMass d (fullSupportProfile d m κ s η x₀) = s • (x₀ : AmbientSpace d) := by
  have hfac : 0 ≤ (m - 1) * κ * s / m :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) hκ) hs) (by linarith)
  have hfun : fullSupportProfile d m κ s η x₀ = fun x : UnitSphere d ↦
      (((m - 1) * κ * s / m) * (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η)) ^
        (1 / (m - 1)) := funext (fullSupportProfile_eq_inner d m κ s η x₀)
  have hint : Integrable (fullSupportProfile d m κ s η x₀) (sphereMeasure d) :=
    (continuous_fullSupportProfile hm κ s η x₀).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [centerOfMass_def, hfun, firstMoment_zonal x₀
    (g := fun z ↦ (((m - 1) * κ * s / m) * (z - η)) ^ (1 / (m - 1))) (hfun ▸ hint)]
  congr 1
  have hmeas : Measurable (fun z : ℝ ↦ (((m - 1) * κ * s / m) * (z - η)) ^ (1 / (m - 1)) * z) :=
    ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const _).mul measurable_id
  rw [integral_sphereMeasure_zonal hd x₀ hmeas.aestronglyMeasurable]
  refine Eq.trans ?_ hs_eq
  rw [mul_assoc (Metric.unitSphereArea d)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.mul_rpow hfac (by linarith [Real.neg_one_le_cos θ])]; ring

/-- Bridge theorem for full-support axial equilibria: if `(s, η)` (`0 < s`, `η ≤ -1`) solves the
unit-mass and centre-of-mass integral system, then `fullSupportProfile d m κ s η x₀` is a canonical
equilibrium with Lagrange constant `-κ s η` and centre of mass `s • x₀`. -/
theorem isCanonicalEquilibrium_fullSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hη : η ≤ -1) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) = 1)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      (∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) = s) :
    IsCanonicalEquilibrium d m κ (fullSupportProfile d m κ s η x₀) (-κ * s * η) := by
  have hfac : 0 ≤ (m - 1) * κ * s / m :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) hκ.le) hs.le) (by linarith)
  have hmeas : Measurable (fun z : ℝ ↦ (((m - 1) * κ * s / m) * (z - η)) ^ (1 / (m - 1))) :=
    (measurable_const.mul (measurable_id.sub measurable_const)).pow_const _
  have hint_eq : ∫ x, fullSupportProfile d m κ s η x₀ x ∂sphereMeasure d = 1 := by
    simp_rw [fullSupportProfile_eq_inner]
    rw [integral_sphereMeasure_zonal hd x₀ hmeas.aestronglyMeasurable]
    refine Eq.trans ?_ h1
    rw [mul_assoc (Metric.unitSphereArea d)]
    congr 1; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.mul_rpow hfac (by linarith [Real.neg_one_le_cos θ])]; ring
  have hprob := isProbDensity_of_continuous (continuous_fullSupportProfile hm κ s η x₀)
    (fullSupportProfile_nonneg hm hκ.le hs.le hη x₀) hint_eq
  have hcm := centerOfMass_fullSupportProfile hd hm hκ.le hs.le hη x₀ hs_eq
  refine (isCanonicalEquilibrium_iff_eq_profile hd hm κ).mpr ⟨hprob, fun x ↦ ?_⟩
  rw [hcm, fullSupportProfile_eq_inner, real_inner_smul_left]
  have hge : 0 ≤ -κ * s * η + κ * (s * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) := by
    have hc : -1 ≤ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ :=
      (inner_unitSphere_mem_Icc x₀ x).1
    nlinarith [mul_pos hκ hs]
  rw [max_eq_right hge]; congr 1; ring

/-- Centre of mass of `strictSupportProfile` when `s` solves the cap-restricted axial first-moment
consistency equation (`d ≥ 1`, `1 < m`, `0 ≤ κ`, `0 ≤ s`, `φ ∈ [0, π]`). -/
theorem centerOfMass_strictSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hφ : φ ∈ Icc 0 Real.pi) (x₀ : UnitSphere d)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      (∫ θ in (0 : ℝ)..φ,
        (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) = s) :
    centerOfMass d (strictSupportProfile d m κ s φ x₀) = s • (x₀ : AmbientSpace d) := by
  have hfac : 0 ≤ (m - 1) * κ * s / m :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) hκ) hs) (by linarith)
  have hfun : strictSupportProfile d m κ s φ x₀ = fun x : UnitSphere d ↦
      (((m - 1) * κ * s / m) *
        max 0 (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - Real.cos φ)) ^ (1 / (m - 1)) :=
    funext (strictSupportProfile_eq_max hm κ s hφ x₀)
  have hint : Integrable (strictSupportProfile d m κ s φ x₀) (sphereMeasure d) :=
    (continuous_strictSupportProfile hm κ s hφ x₀).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [centerOfMass_def, hfun, firstMoment_zonal x₀
    (g := fun z ↦ (((m - 1) * κ * s / m) * max 0 (z - Real.cos φ)) ^ (1 / (m - 1))) (hfun ▸ hint)]
  congr 1
  have hcompl : ∀ x ∉ closedCap x₀ φ,
      (((m - 1) * κ * s / m) *
        max 0 (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - Real.cos φ)) ^ (1 / (m - 1)) *
        ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ = 0 := by
    intro x hx
    rw [← strictSupportProfile_eq_max hm κ s hφ x₀ x, strictSupportProfile_def]
    rw [mem_closedCap] at hx
    rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, zero_mul]
  have hmeas : Measurable (fun z : ℝ ↦
      (((m - 1) * κ * s / m) * max 0 (z - Real.cos φ)) ^ (1 / (m - 1)) * z) :=
    ((measurable_const.mul (measurable_const.max
      (measurable_id.sub measurable_const))).pow_const _).mul measurable_id
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    setIntegral_closedCap_zonal hd x₀ hφ hmeas.aestronglyMeasurable]
  refine Eq.trans ?_ hs_eq
  rw [mul_assoc (Metric.unitSphereArea d)]
  congr 1
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hφ.1,
    intervalIntegral.integral_of_le hφ.1]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
  have hc : 0 ≤ Real.cos θ - Real.cos φ :=
    sub_nonneg.mpr (Real.strictAntiOn_cos.antitoneOn ⟨hθ.1.le, hθ.2.trans hφ.2⟩ hφ hθ.2)
  rw [max_eq_right hc, Real.mul_rpow hfac hc]; ring

/-- Bridge theorem for strictly supported axial equilibria: if `(s, φ)` (`0 < s`, `φ ∈ [0, π]`)
solves the cap-restricted unit-mass and centre-of-mass integral system, then
`strictSupportProfile d m κ s φ x₀` is a canonical equilibrium with Lagrange constant
`-κ s cos φ` and centre of mass `s • x₀`. -/
theorem isCanonicalEquilibrium_strictSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Icc 0 Real.pi) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      (∫ θ in (0 : ℝ)..φ,
        (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) = 1)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      (∫ θ in (0 : ℝ)..φ,
        (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) = s) :
    IsCanonicalEquilibrium d m κ (strictSupportProfile d m κ s φ x₀) (-κ * s * Real.cos φ) := by
  have hfac : 0 ≤ (m - 1) * κ * s / m :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) hκ.le) hs.le) (by linarith)
  have hmeas : Measurable (fun z : ℝ ↦
      (((m - 1) * κ * s / m) * max 0 (z - Real.cos φ)) ^ (1 / (m - 1))) :=
    (measurable_const.mul (measurable_const.max (measurable_id.sub measurable_const))).pow_const _
  have hint_eq : ∫ x, strictSupportProfile d m κ s φ x₀ x ∂sphereMeasure d = 1 := by
    have hcompl : ∀ x ∉ closedCap x₀ φ, strictSupportProfile d m κ s φ x₀ x = 0 := by
      intro x hx; rw [strictSupportProfile_def]; rw [mem_closedCap] at hx
      exact ite_eq_right_iff.mpr fun h ↦ (hx h).elim
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    simp_rw [strictSupportProfile_eq_max hm κ s hφ x₀]
    rw [setIntegral_closedCap_zonal hd x₀ hφ hmeas.aestronglyMeasurable]
    refine Eq.trans ?_ h1
    rw [mul_assoc (Metric.unitSphereArea d)]
    congr 1
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hφ.1,
      intervalIntegral.integral_of_le hφ.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    have hc : 0 ≤ Real.cos θ - Real.cos φ :=
      sub_nonneg.mpr (Real.strictAntiOn_cos.antitoneOn ⟨hθ.1.le, hθ.2.trans hφ.2⟩ hφ hθ.2)
    rw [max_eq_right hc, Real.mul_rpow hfac hc]; ring
  have hprob := isProbDensity_of_continuous (continuous_strictSupportProfile hm κ s hφ x₀)
    (strictSupportProfile_nonneg hm hκ.le hs.le hφ x₀) hint_eq
  have hcm := centerOfMass_strictSupportProfile hd hm hκ.le hs.le hφ x₀ hs_eq
  refine (isCanonicalEquilibrium_iff_eq_profile hd hm κ).mpr ⟨hprob, fun x ↦ ?_⟩
  rw [hcm, strictSupportProfile_eq_max hm κ s hφ x₀ x, real_inner_smul_left]
  congr 1
  have hks : 0 ≤ κ * s := mul_nonneg hκ.le hs.le
  have hmax : max 0 (-κ * s * Real.cos φ +
        κ * (s * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)) =
      (κ * s) * max 0 (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - Real.cos φ) := by
    rw [show -κ * s * Real.cos φ + κ * (s * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
        (κ * s) * (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - Real.cos φ) by ring,
      mul_max_of_nonneg 0 _ hks, mul_zero]
  rw [hmax]; ring

end Papers.arxiv_2608_26415
