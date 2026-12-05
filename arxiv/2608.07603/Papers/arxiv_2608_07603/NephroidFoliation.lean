module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Papers.arxiv_2608_07603.NephroidString

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Global Tangent-Intersection Bijection on the Upper Exterior of the Nephroid

Formalizes the open upper exterior region and the global tangent-intersection bijection for the
convexified upper-half nephroid in Grigoriy Yakovlev, *"Mathematical Billiards"*
(`arXiv:2608.07603`, lines 126–177 and 212–255):

- Defines `nephroidExteriorUpper`, proves openness `isOpen_nephroidExteriorUpper`, and establishes
  openness `isOpen_nephroidUpperDomain` and convexity `convex_nephroidUpperDomain` of the
  parameter domain `nephroidUpperDomain`.
- Defines the unit tangent vector `nephroidUnitTangent` and establishes its norm and determinant
  identities.
- Proves injectivity `nephroidTangentPoint_injOn`, surjectivity `nephroidTangentPoint_surjOn`, and
  the global bijection `nephroidTangentPoint_bijOn` onto `nephroidExteriorUpper`, together with the
  inverse `nephroidUpperInv` and parameter uniqueness `nephroidUpperDomain_tangent_roots_unique`.

## Main declarations

- `Papers.arxiv_2608_07603.nephroidExteriorUpper`,
  `Papers.arxiv_2608_07603.isOpen_nephroidExteriorUpper`,
  `Papers.arxiv_2608_07603.isOpen_nephroidUpperDomain`,
  `Papers.arxiv_2608_07603.convex_nephroidUpperDomain`.
- `Papers.arxiv_2608_07603.nephroidUnitTangent`,
  `Papers.arxiv_2608_07603.nephroidTangentPoint_injOn`,
  `Papers.arxiv_2608_07603.nephroidTangentPoint_surjOn`,
  `Papers.arxiv_2608_07603.nephroidTangentPoint_bijOn`,
  `Papers.arxiv_2608_07603.nephroidUpperInv`,
  `Papers.arxiv_2608_07603.nephroidUpperDomain_tangent_roots_unique`.

## Source correspondence

Formalizes `main.tex`, lines 126–177 and 212–255.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07603

open Filter Set Topology

/-! ### 1. Open upper exterior region and global bijection -/

section GlobalBijection

/-- Open upper exterior region `{P | P ∉ nephroidHalfRegion ∧ 0 < P.2}` above the $x$-axis. -/
@[expose] def nephroidExteriorUpper : Set (ℝ × ℝ) :=
  {P | P ∉ nephroidHalfRegion ∧ 0 < P.2}

/-- Definitional formula for `nephroidExteriorUpper`. -/
lemma nephroidExteriorUpper_def :
    nephroidExteriorUpper = {P : ℝ × ℝ | P ∉ nephroidHalfRegion ∧ 0 < P.2} := rfl

/-- Membership characterization for `nephroidExteriorUpper`. -/
@[simp, grind =] lemma mem_nephroidExteriorUpper_iff {P : ℝ × ℝ} :
    P ∈ nephroidExteriorUpper ↔ P ∉ nephroidHalfRegion ∧ 0 < P.2 := Iff.rfl

/-- `nephroidExteriorUpper` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_nephroidExteriorUpper : IsOpen nephroidExteriorUpper :=
  isClosed_nephroidHalfRegion.isOpen_compl.inter (isOpen_lt continuous_const continuous_snd)

/-- `nephroidUpperDomain` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_nephroidUpperDomain : IsOpen nephroidUpperDomain := by
  have heq : nephroidUpperDomain =
      {q : ℝ × ℝ | -Real.pi / 2 < q.1} ∩ {q : ℝ × ℝ | q.1 < q.2} ∩
        {q : ℝ × ℝ | q.2 < Real.pi / 2} ∩ {q : ℝ × ℝ | q.2 - q.1 < Real.pi / 2} := by
    ext q; simp [mem_nephroidUpperDomain_iff, and_assoc]
  rw [heq]
  exact (((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_snd)).inter
    (isOpen_lt continuous_snd continuous_const)).inter
    (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)

/-- `nephroidUpperDomain` is convex (hence preconnected). -/
theorem convex_nephroidUpperDomain : Convex ℝ nephroidUpperDomain := by
  have heq : nephroidUpperDomain =
      {q : ℝ × ℝ | -Real.pi / 2 < q.1} ∩ {q : ℝ × ℝ | 0 < q.2 - q.1} ∩
        {q : ℝ × ℝ | q.2 < Real.pi / 2} ∩ {q : ℝ × ℝ | q.2 - q.1 < Real.pi / 2} := by
    ext q; simp [mem_nephroidUpperDomain_iff, sub_pos, and_assoc]
  rw [heq]
  exact (((convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear (-Real.pi / 2)).inter
    (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ).isLinear 0)).inter
    (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear (Real.pi / 2))).inter
    (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ).isLinear (Real.pi / 2))

/-- Unit tangent vector `(cos (2 * t), -sin (2 * t))` along `nephroidParam` on `(-π/2, π/2)`. -/
def nephroidUnitTangent (t : ℝ) : ℝ × ℝ :=
  (Real.cos (2 * t), -Real.sin (2 * t))

/-- Definitional formula for `nephroidUnitTangent`. -/
lemma nephroidUnitTangent_def (t : ℝ) :
    nephroidUnitTangent t = (Real.cos (2 * t), -Real.sin (2 * t)) := by rfl

/-- First coordinate of `nephroidUnitTangent`. -/
@[simp, grind =] lemma nephroidUnitTangent_fst (t : ℝ) :
    (nephroidUnitTangent t).1 = Real.cos (2 * t) := by rfl

/-- Second coordinate of `nephroidUnitTangent`. -/
@[simp, grind =] lemma nephroidUnitTangent_snd (t : ℝ) :
    (nephroidUnitTangent t).2 = -Real.sin (2 * t) := by rfl

/-- Squared Euclidean norm of `nephroidUnitTangent t` equals `1`. -/
lemma planarNormSq_nephroidUnitTangent (t : ℝ) :
    Dynamics.planarNormSq (nephroidUnitTangent t) = 1 := by
  simp only [Dynamics.planarNormSq_apply, nephroidUnitTangent_fst, nephroidUnitTangent_snd, neg_sq]
  exact Real.cos_sq_add_sin_sq (2 * t)

/-- Euclidean norm of `nephroidUnitTangent t` equals `1`. -/
lemma planarNorm_nephroidUnitTangent (t : ℝ) :
    Dynamics.planarNorm (nephroidUnitTangent t) = 1 := by
  rw [Dynamics.planarNorm_apply, ← Dynamics.planarNormSq_apply, planarNormSq_nephroidUnitTangent,
    Real.sqrt_one]

/-- `nephroidUnitTangent t` is nonzero for every `t : ℝ`. -/
lemma nephroidUnitTangent_ne_zero (t : ℝ) : nephroidUnitTangent t ≠ 0 := fun h0 ↦ by
  have h1 := planarNormSq_nephroidUnitTangent t
  rw [h0, Dynamics.planarNormSq_zero] at h1
  norm_num at h1

/-- Derivative of `nephroidParam` expressed via `nephroidUnitTangent`. -/
lemma deriv_nephroidParam_eq_smul (t : ℝ) :
    deriv nephroidParam t = (2 * Real.cos t) • nephroidUnitTangent t := by
  rw [deriv_nephroidParam]
  ext <;> simp [nephroidUnitTangent_fst, nephroidUnitTangent_snd, mul_assoc]

/-- Determinant between two unit tangents `nephroidUnitTangent t` and `nephroidUnitTangent s`. -/
lemma planarDet_nephroidUnitTangent (t s : ℝ) :
    Dynamics.planarDet (nephroidUnitTangent t) (nephroidUnitTangent s) =
      Real.sin (2 * (t - s)) := by
  simp only [Dynamics.planarDet_apply, nephroidUnitTangent_fst, nephroidUnitTangent_snd]
  rw [show 2 * (t - s) = 2 * t - 2 * s by ring, Real.sin_sub]; ring

/-- Every point `nephroidTangentPoint t₁ t₂` on `nephroidUpperDomain` lies in
`nephroidExteriorUpper`. -/
theorem nephroidTangentPoint_mem_nephroidExteriorUpper {t₁ t₂ : ℝ}
    (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    nephroidTangentPoint t₁ t₂ ∈ nephroidExteriorUpper :=
  ⟨nephroidTangentPoint_notMem_halfRegion hq, nephroidTangentY_pos hq⟩

/-- Tangent line equation evaluated at `nephroidParam t`. -/
lemma nephroidParam_tangent_eval (t : ℝ) :
    (nephroidParam t).1 * Real.sin (2 * t) +
      (nephroidParam t).2 * Real.cos (2 * t) = (4 / 3) * Real.cos t := by
  have h := nephroid_tangent_residual_identity t t
  simp only [sub_self, Real.cos_zero, mul_zero, Real.sin_zero, zero_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true] at h
  linarith

/-- Vector decomposition of `nephroidTangentPoint t₁ t₂` along `nephroidUnitTangent`. -/
lemma nephroidTangentPoint_eq_add_unitTangent' {t₁ t₂ : ℝ}
    (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    nephroidTangentPoint t₁ t₂ =
        nephroidParam t₁ + nephroidSignedSeg₁ t₁ t₂ • nephroidUnitTangent t₁ ∧
      nephroidTangentPoint t₁ t₂ =
        nephroidParam t₂ - nephroidSignedSeg₂ t₁ t₂ • nephroidUnitTangent t₂ := by
  obtain ⟨h1, h2⟩ := nephroidTangentPoint_eq_add_unitTangent hsin
  refine ⟨?_, ?_⟩
  · simpa only [nephroidUnitTangent_def] using h1
  · simpa only [nephroidUnitTangent_def] using h2

/-- Every point `nephroidParam t` for `t ∈ [-π/2, π/2]` belongs to `nephroidHalfRegion`. -/
lemma nephroidParam_mem_halfRegion {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    nephroidParam t ∈ nephroidHalfRegion := by
  rw [mem_nephroidHalfRegion_iff]
  refine ⟨?_, (nephroidParam_satisfies_eq t).le⟩
  rw [nephroidParam_snd_eq_cos_poly]
  have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩
  positivity

private lemma nephroid_tangent_pair_opposite_signs {P : ℝ × ℝ} {t s c_t c_s : ℝ}
    (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hs : s ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hts : t < s)
    (hPt : P = nephroidParam t + c_t • nephroidUnitTangent t)
    (hPs : P = nephroidParam s + c_s • nephroidUnitTangent s) :
    0 < c_t * Real.sin (2 * (s - t)) ∧ 0 < -c_s * Real.sin (2 * (s - t)) ∧ c_t * c_s < 0 := by
  have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
  have hcos_s : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
  have h_st_pos : 0 < s - t := sub_pos.mpr hts
  have h_st_lt : s - t < Real.pi := by linarith [ht.1, hs.2]
  have hcos_st_lt : Real.cos (s - t) < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h_st_pos.le, h_st_lt.le⟩ h_st_pos
  have hsin_st_pos : 0 < Real.sin (s - t) ^ 2 :=
    sq_pos_of_ne_zero (Real.sin_pos_of_pos_of_lt_pi h_st_pos h_st_lt).ne'
  have hres_s : 0 < (4 / 3) * Real.cos s -
      ((nephroidParam t).1 * Real.sin (2 * s) + (nephroidParam t).2 * Real.cos (2 * s)) := by
    rw [nephroid_tangent_residual_identity s t,
      show t - s = -(s - t) by ring, Real.cos_neg, Real.sin_neg, neg_sq]
    nlinarith [mul_pos hcos_s (sub_pos.mpr hcos_st_lt), mul_pos hsin_st_pos hcos_t]
  have hres_t : 0 < (4 / 3) * Real.cos t -
      ((nephroidParam s).1 * Real.sin (2 * t) + (nephroidParam s).2 * Real.cos (2 * t)) := by
    rw [nephroid_tangent_residual_identity t s]
    nlinarith [mul_pos hcos_t (sub_pos.mpr hcos_st_lt), mul_pos hsin_st_pos hcos_s]
  have hline : ∀ a ca : ℝ, P = nephroidParam a + ca • nephroidUnitTangent a →
      P.1 * Real.sin (2 * a) + P.2 * Real.cos (2 * a) = (4 / 3) * Real.cos a := by
    intro a ca hPa
    rw [hPa]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      nephroidUnitTangent_fst, nephroidUnitTangent_snd]
    linarith [nephroidParam_tangent_eval a]
  have hP_s := hline s c_s hPs
  have hP_t := hline t c_t hPt
  have hsin_diff : Real.sin (2 * (s - t)) =
      Real.sin (2 * s) * Real.cos (2 * t) - Real.cos (2 * s) * Real.sin (2 * t) := by
    rw [show 2 * (s - t) = 2 * s - 2 * t by ring, Real.sin_sub]
  have h1_eq : c_t * Real.sin (2 * (s - t)) = (4 / 3) * Real.cos s -
      ((nephroidParam t).1 * Real.sin (2 * s) + (nephroidParam t).2 * Real.cos (2 * s)) := by
    rw [hPt] at hP_s
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      nephroidUnitTangent_fst, nephroidUnitTangent_snd] at hP_s
    rw [hsin_diff]; linarith [hP_s]
  have h2_eq : -c_s * Real.sin (2 * (s - t)) = (4 / 3) * Real.cos t -
      ((nephroidParam s).1 * Real.sin (2 * t) + (nephroidParam s).2 * Real.cos (2 * t)) := by
    rw [hPs] at hP_t
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      nephroidUnitTangent_fst, nephroidUnitTangent_snd] at hP_t
    rw [hsin_diff]; linarith [hP_t]
  have h1 : 0 < c_t * Real.sin (2 * (s - t)) := h1_eq ▸ hres_s
  have h2 : 0 < -c_s * Real.sin (2 * (s - t)) := h2_eq ▸ hres_t
  have hprod : 0 < -(c_t * c_s) * Real.sin (2 * (s - t)) ^ 2 := by
    have h := mul_pos h1 h2; linarith
  have hcs : c_t * c_s < 0 := by
    by_contra hge; push Not at hge
    have hle : -(c_t * c_s) * Real.sin (2 * (s - t)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hge) (sq_nonneg _)
    linarith
  exact ⟨h1, h2, hcs⟩

/-- Injectivity of `nephroidTangentPoint` on `nephroidUpperDomain`. -/
theorem nephroidTangentPoint_injOn :
    Set.InjOn (fun q : ℝ × ℝ ↦ nephroidTangentPoint q.1 q.2) nephroidUpperDomain := by
  rintro ⟨t₁, t₂⟩ ht ⟨s₁, s₂⟩ hs heq
  change nephroidTangentPoint t₁ t₂ = nephroidTangentPoint s₁ s₂ at heq
  obtain ⟨ht_u1, ht_u2⟩ :=
    nephroidTangentPoint_eq_add_unitTangent' (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain ht)
  obtain ⟨hs_u1, hs_u2⟩ :=
    nephroidTangentPoint_eq_add_unitTangent' (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hs)
  have ht1_Ioo : t₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨ht.1, lt_trans ht.2.1 ht.2.2.1⟩
  have ht2_Ioo : t₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨lt_trans ht.1 ht.2.1, ht.2.2.1⟩
  have hs1_Ioo : s₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨hs.1, lt_trans hs.2.1 hs.2.2.1⟩
  have hs2_Ioo : s₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨lt_trans hs.1 hs.2.1, hs.2.2.1⟩
  have hr1_t := nephroidSignedSeg₁_pos ht
  have hr2_t := nephroidSignedSeg₂_pos ht
  have hr1_s := nephroidSignedSeg₁_pos hs
  have hr2_s := nephroidSignedSeg₂_pos hs
  have h1_eq : t₁ = s₁ := by
    rcases lt_trichotomy t₁ s₁ with hlt | he | hgt
    · have ⟨_, _, hcs⟩ := nephroid_tangent_pair_opposite_signs ht1_Ioo hs1_Ioo hlt ht_u1
        (heq.trans hs_u1)
      nlinarith [mul_pos hr1_t hr1_s]
    · exact he
    · have ⟨_, _, hcs⟩ := nephroid_tangent_pair_opposite_signs hs1_Ioo ht1_Ioo hgt hs_u1
        (heq.symm.trans ht_u1)
      nlinarith [mul_pos hr1_s hr1_t]
  have h2_eq : t₂ = s₂ := by
    have ht_u2' : nephroidTangentPoint t₁ t₂ =
        nephroidParam t₂ + (-nephroidSignedSeg₂ t₁ t₂) • nephroidUnitTangent t₂ := by
      rw [ht_u2, sub_eq_add_neg, neg_smul]
    have hs_u2' : nephroidTangentPoint s₁ s₂ =
        nephroidParam s₂ + (-nephroidSignedSeg₂ s₁ s₂) • nephroidUnitTangent s₂ := by
      rw [hs_u2, sub_eq_add_neg, neg_smul]
    rcases lt_trichotomy t₂ s₂ with hlt | he | hgt
    · have ⟨_, _, hcs⟩ := nephroid_tangent_pair_opposite_signs ht2_Ioo hs2_Ioo hlt ht_u2'
        (heq.trans hs_u2')
      nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr2_t) (neg_lt_zero.mpr hr2_s)]
    · exact he
    · have ⟨_, _, hcs⟩ := nephroid_tangent_pair_opposite_signs hs2_Ioo ht2_Ioo hgt hs_u2'
        (heq.symm.trans ht_u2')
      nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr2_s) (neg_lt_zero.mpr hr2_t)]
  exact Prod.ext h1_eq h2_eq

/-- Surjectivity of `nephroidTangentPoint` from `nephroidUpperDomain` onto
`nephroidExteriorUpper`. -/
theorem nephroidTangentPoint_surjOn :
    Set.SurjOn (fun q : ℝ × ℝ ↦ nephroidTangentPoint q.1 q.2)
      nephroidUpperDomain nephroidExteriorUpper := by
  intro P hP
  rcases hP with ⟨hP_not, hPy⟩
  let φ : ℝ → ℝ := fun t ↦ P.1 * Real.sin (2 * t) + P.2 * Real.cos (2 * t) - (4 / 3) * Real.cos t
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_neg_left : φ (-Real.pi / 2) = -P.2 := by
    dsimp only [φ]
    rw [show 2 * (-Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, Real.cos_neg,
      Real.cos_pi, show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg,
      Real.cos_pi_div_two]
    ring
  have hφ_neg_right : φ (Real.pi / 2) = -P.2 := by
    dsimp only [φ]
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi,
      Real.cos_pi_div_two]
    ring
  have hex_pos : ∃ t₀ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), 0 < φ t₀ := by
    by_contra hle; push Not at hle
    exact hP_not ((mem_nephroidHalfRegion_iff_halfspaces P).mpr fun t ht ↦ by
      have h := hle t ht; dsimp only [φ] at h; linarith)
  obtain ⟨t₀, ht₀_Icc, ht₀_pos⟩ := hex_pos
  have ht₀_gt : -Real.pi / 2 < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h ↦ by
    rw [← h, hφ_neg_left] at ht₀_pos; linarith
  have ht₀_lt : t₀ < Real.pi / 2 := lt_of_le_of_ne ht₀_Icc.2 fun h ↦ by
    rw [h, hφ_neg_right] at ht₀_pos; linarith
  let S₁ : Set ℝ := {t ∈ Set.Icc (-Real.pi / 2) t₀ | φ t ≤ 0}
  have hS₁_ne : S₁.Nonempty := ⟨-Real.pi / 2, ⟨le_rfl, ht₀_gt.le⟩, by linarith [hφ_neg_left]⟩
  have hS₁_closed : IsClosed S₁ := isClosed_Icc.inter (isClosed_le hφ_cont continuous_const)
  let t₁ : ℝ := sSup S₁
  have ht₁_mem : t₁ ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne ⟨t₀, fun _ h ↦ h.1.2⟩
  have ht₁_lt : t₁ < t₀ := lt_of_le_of_ne ht₁_mem.1.2 fun h ↦ by
    have hle := ht₁_mem.2; rw [h] at hle; linarith
  have ht₁_gt : -Real.pi / 2 < t₁ := by
    have hφ0 : φ (-Real.pi / 2) < 0 := by rw [hφ_neg_left]; exact neg_lt_zero.mpr hPy
    have hlt : ∀ᶠ t in 𝓝[>] (-Real.pi / 2), φ t < 0 :=
      (hφ_cont.continuousAt.eventually (gt_mem_nhds hφ0)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht_lt, ht_Ioo⟩ := (hlt.and (Ioo_mem_nhdsGT ht₀_gt)).exists
    exact lt_of_lt_of_le ht_Ioo.1
      (le_csSup (s := S₁) ⟨t₀, fun _ h ↦ h.1.2⟩ ⟨⟨ht_Ioo.1.le, ht_Ioo.2.le⟩, ht_lt.le⟩)
  have ht₁_zero : φ t₁ = 0 := by
    refine le_antisymm ht₁_mem.2 ?_
    by_contra hneg; push Not at hneg
    have hlt : ∀ᶠ t in 𝓝[>] t₁, φ t < 0 :=
      (hφ_cont.continuousAt.eventually (gt_mem_nhds hneg)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht_lt, ht_Ioo⟩ := (hlt.and (Ioo_mem_nhdsGT ht₁_lt)).exists
    exact absurd (le_csSup (s := S₁) ⟨t₀, fun _ h ↦ h.1.2⟩
      ⟨⟨le_trans ht₁_mem.1.1 ht_Ioo.1.le, ht_Ioo.2.le⟩, ht_lt.le⟩) (not_le_of_gt ht_Ioo.1)
  let S₂ : Set ℝ := {t ∈ Set.Icc t₀ (Real.pi / 2) | φ t ≤ 0}
  have hS₂_ne : S₂.Nonempty := ⟨Real.pi / 2, ⟨ht₀_lt.le, le_rfl⟩, by linarith [hφ_neg_right]⟩
  have hS₂_closed : IsClosed S₂ := isClosed_Icc.inter (isClosed_le hφ_cont continuous_const)
  let t₂ : ℝ := sInf S₂
  have ht₂_mem : t₂ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne ⟨t₀, fun _ h ↦ h.1.1⟩
  have ht₂_gt : t₀ < t₂ := lt_of_le_of_ne ht₂_mem.1.1 fun h ↦ by
    have hle := ht₂_mem.2; rw [← h] at hle; linarith
  have ht₂_lt : t₂ < Real.pi / 2 := by
    have hφ0 : φ (Real.pi / 2) < 0 := by rw [hφ_neg_right]; exact neg_lt_zero.mpr hPy
    have hlt : ∀ᶠ t in 𝓝[<] (Real.pi / 2), φ t < 0 :=
      (hφ_cont.continuousAt.eventually (gt_mem_nhds hφ0)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht_lt, ht_Ioo⟩ := (hlt.and (Ioo_mem_nhdsLT ht₀_lt)).exists
    exact lt_of_le_of_lt
      (csInf_le (s := S₂) ⟨t₀, fun _ h ↦ h.1.1⟩ ⟨⟨ht_Ioo.1.le, ht_Ioo.2.le⟩, ht_lt.le⟩) ht_Ioo.2
  have ht₂_zero : φ t₂ = 0 := by
    refine le_antisymm ht₂_mem.2 ?_
    by_contra hneg; push Not at hneg
    have hlt : ∀ᶠ t in 𝓝[<] t₂, φ t < 0 :=
      (hφ_cont.continuousAt.eventually (gt_mem_nhds hneg)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht_lt, ht_Ioo⟩ := (hlt.and (Ioo_mem_nhdsLT ht₂_gt)).exists
    exact absurd (csInf_le (s := S₂) ⟨t₀, fun _ h ↦ h.1.1⟩
      ⟨⟨ht_Ioo.1.le, le_trans ht_Ioo.2.le ht₂_mem.1.2⟩, ht_lt.le⟩) (not_le_of_gt ht_Ioo.2)
  have ht₁_Ioo : t₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨ht₁_gt, lt_trans ht₁_lt ht₀_lt⟩
  have ht₂_Ioo : t₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨lt_trans ht₀_gt ht₂_gt, ht₂_lt⟩
  have h₁₂ : t₁ < t₂ := lt_trans ht₁_lt ht₂_gt
  have hsin_ne : Real.sin (2 * (t₁ - t₂)) ≠ 0 := by
    intro h0
    have h2pi : Real.sin (2 * (t₂ - t₁)) = 0 := by
      rw [show 2 * (t₂ - t₁) = -(2 * (t₁ - t₂)) by ring, Real.sin_neg, h0, neg_zero]
    have hpos : 0 < 2 * (t₂ - t₁) := by linarith
    have hlt : 2 * (t₂ - t₁) < 2 * Real.pi := by linarith [ht₁_gt, ht₂_lt]
    have hpi : 2 * (t₂ - t₁) = Real.pi := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt_pi | hgt_pi
      · exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne' h2pi
      · have hsneg : Real.sin (2 * (t₂ - t₁)) < 0 := by
          rw [show 2 * (t₂ - t₁) = (2 * (t₂ - t₁) - Real.pi) + Real.pi by ring, Real.sin_add_pi]
          exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
        exact hsneg.ne h2pi
    have hcos1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₁_Ioo.1], ht₁_Ioo.2⟩
    have hcos2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₂_Ioo.1], ht₂_Ioo.2⟩
    have hs2 : Real.sin (2 * t₂) = -Real.sin (2 * t₁) := by
      rw [show 2 * t₂ = 2 * t₁ + Real.pi by linarith, Real.sin_add_pi]
    have hc2 : Real.cos (2 * t₂) = -Real.cos (2 * t₁) := by
      rw [show 2 * t₂ = 2 * t₁ + Real.pi by linarith, Real.cos_add_pi]
    have he1 : P.1 * Real.sin (2 * t₁) + P.2 * Real.cos (2 * t₁) = (4 / 3) * Real.cos t₁ := by
      dsimp only [φ] at ht₁_zero; linarith
    have he2 : P.1 * Real.sin (2 * t₂) + P.2 * Real.cos (2 * t₂) = (4 / 3) * Real.cos t₂ := by
      dsimp only [φ] at ht₂_zero; linarith
    rw [hs2, hc2] at he2; linarith
  have hP_eq : P = nephroidTangentPoint t₁ t₂ :=
    (nephroidTangentPoint_is_unique_intersection ht₁_Ioo ht₂_Ioo hsin_ne P).mp
      ⟨(nephroid_tangent_iff ht₁_Ioo P).mpr (by dsimp only [φ] at ht₁_zero; linarith),
        (nephroid_tangent_iff ht₂_Ioo P).mpr (by dsimp only [φ] at ht₂_zero; linarith)⟩
  have hsin_pos : 0 < Real.sin (2 * (t₂ - t₁)) := by
    have hcos1 : 0 < Real.cos t₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₁_Ioo.1], ht₁_Ioo.2⟩
    have hcos2 : 0 < Real.cos t₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₂_Ioo.1], ht₂_Ioo.2⟩
    have hsin_lt : Real.sin t₁ < Real.sin t₂ :=
      Real.strictMonoOn_sin ⟨by linarith [ht₁_Ioo.1], ht₁_Ioo.2.le⟩
        ⟨by linarith [ht₂_Ioo.1], ht₂_Ioo.2.le⟩ h₁₂
    have hnum_neg : (8 / 3) * (Real.sin t₁ - Real.sin t₂) * Real.cos t₁ * Real.cos t₂ < 0 := by
      nlinarith [mul_pos hcos1 hcos2]
    have hdiv : 0 < ((8 / 3) * (Real.sin t₁ - Real.sin t₂) * Real.cos t₁ * Real.cos t₂) *
        (Real.sin (2 * (t₁ - t₂)))⁻¹ := by
      have hy := congrArg Prod.snd hP_eq
      rw [nephroidTangentPoint_snd, nephroidTangentY_def] at hy
      linarith [hPy]
    have hinv_neg : (Real.sin (2 * (t₁ - t₂)))⁻¹ < 0 :=
      neg_of_mul_pos_right hdiv hnum_neg.le
    have hneg : Real.sin (2 * (t₁ - t₂)) < 0 := inv_lt_zero.mp hinv_neg
    rwa [show 2 * (t₁ - t₂) = -(2 * (t₂ - t₁)) by ring, Real.sin_neg, neg_lt_zero] at hneg
  have hdiff_lt : t₂ - t₁ < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hnonpos : Real.sin (2 * (t₂ - t₁)) ≤ 0 := by
      rw [show 2 * (t₂ - t₁) = (2 * (t₂ - t₁) - Real.pi) + Real.pi by ring, Real.sin_add_pi,
        neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht₁_gt, ht₂_lt])
    linarith
  exact ⟨(t₁, t₂), ⟨ht₁_gt, h₁₂, ht₂_lt, hdiff_lt⟩, hP_eq.symm⟩

/-- Global bijection of `nephroidTangentPoint` from `nephroidUpperDomain` onto
`nephroidExteriorUpper`. -/
theorem nephroidTangentPoint_bijOn :
    Set.BijOn (fun q : ℝ × ℝ ↦ nephroidTangentPoint q.1 q.2)
      nephroidUpperDomain nephroidExteriorUpper :=
  ⟨fun _ hq ↦ nephroidTangentPoint_mem_nephroidExteriorUpper hq,
    nephroidTangentPoint_injOn, nephroidTangentPoint_surjOn⟩

/-- Global inverse of `nephroidTangentPoint` on `nephroidExteriorUpper` (returning `(0, 0)` outside
`nephroidExteriorUpper`). -/
def nephroidUpperInv (P : ℝ × ℝ) : ℝ × ℝ :=
  @dite (ℝ × ℝ) (P ∈ nephroidExteriorUpper) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (nephroidTangentPoint_surjOn h)) (fun _ ↦ (0, 0))

/-- Definitional formula for `nephroidUpperInv`. -/
lemma nephroidUpperInv_def (P : ℝ × ℝ) :
    nephroidUpperInv P =
      @dite (ℝ × ℝ) (P ∈ nephroidExteriorUpper) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (nephroidTangentPoint_surjOn h)) (fun _ ↦ (0, 0)) := by rfl

/-- Every point `P ∈ nephroidExteriorUpper` maps into `nephroidUpperDomain` under
`nephroidUpperInv`. -/
theorem nephroidUpperInv_mem {P : ℝ × ℝ} (hP : P ∈ nephroidExteriorUpper) :
    nephroidUpperInv P ∈ nephroidUpperDomain := by
  classical
  rw [nephroidUpperInv_def]
  split_ifs
  exact (Classical.choose_spec (nephroidTangentPoint_surjOn hP)).1

/-- Right-inverse identity for `nephroidUpperInv` on `nephroidExteriorUpper`. -/
@[simp] theorem nephroidTangentPoint_nephroidUpperInv {P : ℝ × ℝ}
    (hP : P ∈ nephroidExteriorUpper) :
    nephroidTangentPoint (nephroidUpperInv P).1 (nephroidUpperInv P).2 = P := by
  classical
  rw [nephroidUpperInv_def]
  split_ifs
  exact (Classical.choose_spec (nephroidTangentPoint_surjOn hP)).2

/-- Left-inverse identity for `nephroidUpperInv` on `nephroidUpperDomain`. -/
@[simp] theorem nephroidUpperInv_nephroidTangentPoint {t₁ t₂ : ℝ}
    (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    nephroidUpperInv (nephroidTangentPoint t₁ t₂) = (t₁, t₂) := by
  have hP := nephroidTangentPoint_mem_nephroidExteriorUpper hq
  exact nephroidTangentPoint_injOn (nephroidUpperInv_mem hP) hq
    (nephroidTangentPoint_nephroidUpperInv hP)

/-- On `nephroidExteriorUpper`, the only parameters `t ∈ (-π/2, π/2)` whose tangent line passes
through `P` are the two coordinates of `nephroidUpperInv P`. -/
theorem nephroidUpperDomain_tangent_roots_unique {P : ℝ × ℝ}
    (hP : P ∈ nephroidExteriorUpper) {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (htan : P.1 * Real.sin (2 * t) + P.2 * Real.cos (2 * t) = (4 / 3) * Real.cos t) :
    t = (nephroidUpperInv P).1 ∨ t = (nephroidUpperInv P).2 := by
  set t₁ := (nephroidUpperInv P).1
  set t₂ := (nephroidUpperInv P).2
  have hq : (t₁, t₂) ∈ nephroidUpperDomain := nephroidUpperInv_mem hP
  have hP_eq : nephroidTangentPoint t₁ t₂ = P := nephroidTangentPoint_nephroidUpperInv hP
  obtain ⟨hu1, hu2⟩ :=
    nephroidTangentPoint_eq_add_unitTangent' (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)
  rw [hP_eq] at hu1 hu2
  have ht₁_Ioo : t₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨hq.1, lt_trans hq.2.1 hq.2.2.1⟩
  have ht₂_Ioo : t₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨lt_trans hq.1 hq.2.1, hq.2.2.1⟩
  let c := Dynamics.planarDot (nephroidUnitTangent t) (P - nephroidParam t)
  have hPt : P = nephroidParam t + c • nephroidUnitTangent t := by
    have hnorm : (P.1 - (nephroidParam t).1) * Real.sin (2 * t) +
        (P.2 - (nephroidParam t).2) * Real.cos (2 * t) = 0 := by
      linarith [htan, nephroidParam_tangent_eval t]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, nephroidUnitTangent_fst,
        Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub, nephroidUnitTangent_snd, c]
      linear_combination Real.sin (2 * t) * hnorm -
        (P.1 - (nephroidParam t).1) * Real.cos_sq_add_sin_sq (2 * t)
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, nephroidUnitTangent_snd,
        Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub, nephroidUnitTangent_fst, c]
      linear_combination Real.cos (2 * t) * hnorm -
        (P.2 - (nephroidParam t).2) * Real.cos_sq_add_sin_sq (2 * t)
  rcases lt_trichotomy c 0 with hc_neg | hc0 | hc_pos
  · right
    have hu2' : P = nephroidParam t₂ + (-nephroidSignedSeg₂ t₁ t₂) • nephroidUnitTangent t₂ := by
      rw [hu2, sub_eq_add_neg, neg_smul]
    have hr2 := nephroidSignedSeg₂_pos hq
    rcases lt_trichotomy t t₂ with hlt | he | hgt
    · have ⟨_, _, hcs⟩ := nephroid_tangent_pair_opposite_signs ht ht₂_Ioo hlt hPt hu2'
      nlinarith [mul_pos_of_neg_of_neg hc_neg (neg_lt_zero.mpr hr2)]
    · exact he
    · have ⟨_, _, hcs⟩ := nephroid_tangent_pair_opposite_signs ht₂_Ioo ht hgt hu2' hPt
      nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr2) hc_neg]
  · exfalso
    rw [hc0, zero_smul, add_zero] at hPt
    exact hP.1 (hPt ▸ nephroidParam_mem_halfRegion ⟨ht.1.le, ht.2.le⟩)
  · left
    have hr1 := nephroidSignedSeg₁_pos hq
    rcases lt_trichotomy t t₁ with hlt | he | hgt
    · have ⟨_, _, hcs⟩ := nephroid_tangent_pair_opposite_signs ht ht₁_Ioo hlt hPt hu1
      nlinarith [mul_pos hc_pos hr1]
    · exact he
    · have ⟨_, _, hcs⟩ := nephroid_tangent_pair_opposite_signs ht₁_Ioo ht hgt hu1 hPt
      nlinarith [mul_pos hr1 hc_pos]

end GlobalBijection

end Papers.arxiv_2608_07603

end
