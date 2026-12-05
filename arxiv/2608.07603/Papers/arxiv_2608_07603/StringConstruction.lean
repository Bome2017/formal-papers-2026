module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Papers.arxiv_2608_07603.StringLength

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Regularity

/-!
# String Construction Uniqueness (Lemma 2 and Corollary 1)

Formalizes the gradient-orthogonality characterization of enclosing billiard tables, smoothness
and local/global uniqueness (Lemma 2), and completeness of the string construction (Corollary 1)
from Grigoriy Yakovlev, *"Mathematical Billiards"* (`arXiv:2608.07603`, Section 2, lines 212–257).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07603

open Filter MeasureTheory Metric Set Topology
open Dynamics (planarDot planarDet planarNorm planarNormSq planarNormRefl planarDot_apply
  planarDet_apply planarNorm_apply planarNormSq_apply sq_planarNorm planarNorm_planarNormRefl
  planarNormRefl_planarNormRefl planarNormRefl_neg planarNormRefl_smul planarNorm_zero
  planarNorm_pos_of_ne_zero planarNorm_smul planarNormSq_eq_zero_iff planarDot_comm
  planarDet_self planarDet_swap planarDet_zero_right)
open scoped ContDiff

/-! ### Enclosing Caustic Characterization and Gradient Orthogonality -/

namespace ClosedConvexSmoothCurve

/-- Smooth normal vector field `P ↦ ∇(γ.stringLengthAt)(P)` on `(γ.region)ᶜ`. -/
def billiardNormalField (γ : ClosedConvexSmoothCurve) (P : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ γ.stringLengthAt P (1, 0), fderiv ℝ γ.stringLengthAt P (0, 1))

/-- Definitional formula for `billiardNormalField`. -/
lemma billiardNormalField_def (γ : ClosedConvexSmoothCurve) (P : ℝ × ℝ) :
    γ.billiardNormalField P =
      (fderiv ℝ γ.stringLengthAt P (1, 0), fderiv ℝ γ.stringLengthAt P (0, 1)) := by
  rw [billiardNormalField]

lemma billiardNormalField_tangentIntersect (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    γ.billiardNormalField (γ.tangentIntersect t₁ t₂) = γ.unitTangent t₁ - γ.unitTangent t₂ := by
  rw [billiardNormalField_def, (γ.hasFDerivAt_stringLengthAt hpos h).fderiv]
  ext <;> simp [planarDotCLM_apply, planarDot_apply]

lemma billiardNormalField_ne_zero (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {P : ℝ × ℝ} (hP : P ∉ γ.region) :
    γ.billiardNormalField P ≠ 0 := by
  obtain ⟨⟨t₁, t₂⟩, hdom, rfl⟩ := γ.surjOn_tangentIntersect hpos hP
  rw [γ.billiardNormalField_tangentIntersect hpos hdom]; exact γ.unitTangent_sub_ne_zero hdom

theorem contDiffOn_billiardNormalField (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) : ContDiffOn ℝ ∞ γ.billiardNormalField (γ.region)ᶜ :=
  have hfd := (γ.contDiffOn_stringLengthAt hpos).fderiv_of_isOpen
    γ.isCompact_region.isClosed.isOpen_compl (by simp)
  have hev (v : ℝ × ℝ) := (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hfd
  ((hev (1, 0)).prodMk (hev (0, 1))).congr fun _ _ ↦ (γ.billiardNormalField_def _).symm

end ClosedConvexSmoothCurve

lemma notMem_region_of_forall_planarDet_ne_zero {γ : ClosedConvexSmoothCurve}
    {P τ : ℝ × ℝ} (h : ∀ q ∈ γ.region, planarDet τ (q - P) ≠ 0) : P ∉ γ.region :=
  fun hP ↦ h P hP (by rw [sub_self, planarDet_zero_right])

private lemma unitTangent_sq_sum (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    (γ.unitTangent t).1 ^ 2 + (γ.unitTangent t).2 ^ 2 = 1 :=
  (sq_planarNorm _).symm.trans (by rw [γ.planarNorm_unitTangent t, one_pow])

private lemma planarDet_eq_zero_of_planarDot_eq_zero {a x b : ℝ × ℝ} (ha : a ≠ 0)
    (hx : planarDot a x = 0) (hb : planarDot a b = 0) : planarDet x b = 0 := by
  simp only [planarDot_apply, planarDet_apply] at hx hb ⊢
  exact (mul_eq_zero.mp (show (a.1 ^ 2 + a.2 ^ 2) * (x.1 * b.2 - x.2 * b.1) = 0 by
    linear_combination (a.1 * b.2 - a.2 * b.1) * hx + (a.2 * x.1 - a.1 * x.2) * hb)).resolve_left
    (by simpa [planarNormSq_apply] using planarNormSq_eq_zero_iff.not.mpr ha)

private lemma eq_smul_of_planarDet_zero {s v : ℝ × ℝ} (hs : s ≠ 0)
    (hdet : planarDet s v = 0) : v = (planarDot s v / planarNormSq s) • s := by
  have hns := planarNormSq_eq_zero_iff.not.mpr hs
  simp only [planarNormSq_apply, planarDet_apply] at hns hdet
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, planarNormSq_apply,
    planarDot_apply] <;> field_simp [hns] <;> [linear_combination -s.2 * hdet;
    linear_combination s.1 * hdet]

private lemma unitTangent_decomp_of_det (γ : ClosedConvexSmoothCurve) {t : ℝ} {v : ℝ × ℝ}
    (hdet : planarDet (γ.unitTangent t) v = 0) :
    v = planarDot (γ.unitTangent t) v • γ.unitTangent t := by
  have heq := eq_smul_of_planarDet_zero (γ.unitTangent_ne_zero t) hdet
  rwa [planarNormSq_apply, unitTangent_sq_sum, div_one] at heq

private lemma unitTangent_eq_or_neg_of_det_zero (γ : ClosedConvexSmoothCurve) {t : ℝ} {v : ℝ × ℝ}
    (hv : planarNorm v = 1) (hdet : planarDet (γ.unitTangent t) v = 0) :
    v = γ.unitTangent t ∨ v = -γ.unitTangent t := by
  let u := γ.unitTangent t; have h1 := unitTangent_sq_sum γ t
  have h2 := (sq_planarNorm v).symm.trans (by rw [hv, one_pow])
  simp only [planarDet_apply] at hdet
  have hsq : planarDot u v ^ 2 = 1 := by simp only [planarDot_apply]; nlinarith [show
    (u.1 * v.1 + u.2 * v.2) ^ 2 + (u.1 * v.2 - u.2 * v.1) ^ 2 =
      (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) by ring]
  exact (sq_eq_one_iff.mp hsq).elim (fun hd ↦ Or.inl (by rw [unitTangent_decomp_of_det γ hdet, hd,
    one_smul])) fun hd ↦ Or.inr (by rw [unitTangent_decomp_of_det γ hdet, hd, neg_one_smul])

private lemma planarDot_unitTangent_add_sub (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    planarDot (γ.unitTangent t₁ + γ.unitTangent t₂)
      (γ.unitTangent t₁ - γ.unitTangent t₂) = 0 := by
  simp only [planarDot_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  linear_combination unitTangent_sq_sum γ t₁ - unitTangent_sq_sum γ t₂

private lemma exists_smul_add_of_planarDot_sub_zero (γ : ClosedConvexSmoothCurve) {t₁ t₂ : ℝ}
    (h : (t₁, t₂) ∈ γ.tangentDomain) {τ : ℝ × ℝ} (hτ : τ ≠ 0)
    (hdot : planarDot τ (γ.unitTangent t₁ - γ.unitTangent t₂) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ τ = c • (γ.unitTangent t₁ + γ.unitTangent t₂) := by
  have hdet := planarDet_eq_zero_of_planarDot_eq_zero (γ.unitTangent_sub_ne_zero h)
    (planarDot_comm _ _ ▸ planarDot_unitTangent_add_sub γ t₁ t₂) (planarDot_comm _ _ ▸ hdot)
  have hτ_eq := eq_smul_of_planarDet_zero (γ.unitTangent_add_ne_zero h) hdet
  exact ⟨_, fun hc0 ↦ hτ (by rw [hτ_eq, hc0, zero_smul]), hτ_eq⟩

/-- **Enclosing caustic characterization**: at `P = γ.tangentIntersect t₁ t₂`, a nonzero direction
`τ` makes `γ` a billiard caustic while avoiding `γ.region` iff `τ ⊥ γ.unitTangent t₁ - t₂`. -/
theorem isBilliardCausticAt_and_disjoint_iff_planarDot_unitTangent_sub_eq_zero
    (γ : ClosedConvexSmoothCurve) (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ}
    (h : (t₁, t₂) ∈ γ.tangentDomain) {τ : ℝ × ℝ} (hτ : τ ≠ 0) :
    let P := γ.tangentIntersect t₁ t₂
    (IsBilliardCausticAt γ.curve Set.univ P τ ∧
        ∀ q ∈ γ.region, planarDet τ (q - P) ≠ 0) ↔
      planarDot τ (γ.unitTangent t₁ - γ.unitTangent t₂) = 0 := by
  intro P; let u₁ := γ.unitTangent t₁; let u₂ := γ.unitTangent t₂
  have hsin := (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne'
  have hdet12 : planarDet u₁ u₂ ≠ 0 := (γ.planarDet_unitTangent t₁ t₂).symm ▸ hsin
  constructor
  · rintro ⟨hcaus, hdisj⟩
    have hr u (hu : IsTangentToCurve γ.curve univ P u) :=
      ((γ.isTangentToCurve_exterior_iff hpos h _).mp (hcaus.2 u hu)).2
    have hn (t : ℝ) := (planarNorm_planarNormRefl hτ (γ.unitTangent t)).trans
      (γ.planarNorm_unitTangent t)
    have h1 : γ.curve t₁ - P = -γ.tangentRadius₁ t₁ t₂ • u₁ := by
      simp [P, γ.tangentIntersect_def, u₁]
    have h2 : γ.curve t₂ - P = γ.tangentRadius₂ t₁ t₂ • u₂ := by
      dsimp only [P, u₂]; rw [γ.tangentIntersect_eq_sub hsin]; ext <;> simp
    have hq1 : planarDet τ u₁ ≠ 0 :=
      fun h0 ↦ hdisj _ (γ.mem_region t₁) (by rw [h1, planarDet_smul_right, h0, mul_zero])
    have hq2 : planarDet τ u₂ ≠ 0 :=
      fun h0 ↦ hdisj _ (γ.mem_region t₂) (by rw [h2, planarDet_smul_right, h0, mul_zero])
    have hfix {u} (h0 : planarDet τ u ≠ 0) : planarNormRefl τ u ≠ u := fun heq ↦ h0 (by
      have hd := planarDet_planarNormRefl_self (v₁ := u) hτ
      rw [heq, planarDet_swap] at hd; linarith)
    have hnd {u} (heq : planarNormRefl τ u = -u) : planarDot τ u = 0 := by
      have hd := planarDot_planarNormRefl_self (v₁ := u) hτ; rw [heq] at hd; rw [planarDot_comm]
      simp only [planarDot_apply, Prod.fst_neg, Prod.snd_neg] at hd ⊢; linarith
    rcases hr u₁ (γ.tangentIntersect_tangent_eqs h).2.2.1 with h11 | h12
    · rcases unitTangent_eq_or_neg_of_det_zero γ (hn t₁) h11 with heq | hneg
      · exact absurd heq (hfix hq1)
      · refine absurd (planarDet_eq_zero_of_planarDot_eq_zero hτ (hnd hneg) ?_) hdet12
        rcases hr u₂ (γ.tangentIntersect_tangent_eqs h).2.2.2 with h21 | h22
        · rcases unitTangent_eq_or_neg_of_det_zero γ (hn t₂) h21 with heq2 | heq2 <;>
            have hi := congrArg (planarNormRefl τ) heq2
          · rw [planarNormRefl_planarNormRefl hτ, hneg] at hi
            exact absurd (by dsimp only [u₁, u₂]; rw [hi]; simp [planarDet_apply]; ring) hdet12
          · rw [planarNormRefl_planarNormRefl hτ, planarNormRefl_neg, hneg, neg_neg] at hi
            exact absurd (by dsimp only [u₁, u₂]; rw [hi, planarDet_self]) hdet12
        · exact (unitTangent_eq_or_neg_of_det_zero γ (hn t₂) h22).elim (absurd · (hfix hq2)) hnd
    · rcases unitTangent_eq_or_neg_of_det_zero γ (hn t₁) h12 with heq | hneg
      · have hd := planarDot_planarNormRefl_self (v₁ := u₁) hτ; rw [heq, planarDot_comm] at hd
        rw [planarDot_sub_right, planarDot_comm τ u₁, hd, sub_self]
      · have hd_add : planarDot (u₁ + u₂) τ = 0 := by
          have hd := planarDot_planarNormRefl_self (v₁ := u₁) hτ; rw [hneg] at hd
          simp only [planarDot_apply, Prod.fst_neg, Prod.snd_neg, Prod.fst_add,
            Prod.snd_add] at hd ⊢; linarith
        have hdet_eq : planarDet τ u₁ = planarDet τ u₂ := sub_eq_zero.mp (by
          rw [← planarDet_sub_right]; exact planarDet_eq_zero_of_planarDot_eq_zero
            (γ.unitTangent_add_ne_zero h) hd_add (planarDot_unitTangent_add_sub γ t₁ t₂))
        let r₁ := γ.tangentRadius₁ t₁ t₂; let r₂ := γ.tangentRadius₂ t₁ t₂
        have hr1p := γ.tangentRadius₁_pos hpos h; have hr2p := γ.tangentRadius₂_pos hpos h
        have hsump := add_pos hr1p hr2p; let a := r₂ / (r₁ + r₂); let b := r₁ / (r₁ + r₂)
        have hab1 : a + b = 1 :=
          (add_div r₂ r₁ (r₁ + r₂)).symm.trans (by rw [add_comm r₂ r₁, div_self hsump.ne'])
        refine absurd ?_ (hdisj _ (γ.convex_region (γ.mem_region t₁) (γ.mem_region t₂)
          (div_nonneg hr2p.le hsump.le) (div_nonneg hr1p.le hsump.le) hab1))
        rw [show a • γ.curve t₁ + b • γ.curve t₂ - P = a • (γ.curve t₁ - P) + b • (γ.curve t₂ - P)
          by (conv_lhs => rw [← one_smul ℝ P, ← hab1, add_smul]); rw [smul_sub, smul_sub]; abel,
          h1, h2, planarDet_add_right]
        simp only [planarDet_smul_right, hdet_eq]; dsimp [a, b]; ring
  · intro hdot; obtain ⟨c, hc_ne, hτ_eq⟩ := exists_smul_add_of_planarDot_sub_zero γ h hτ hdot
    refine ⟨⟨hτ, fun v₁ hv₁ ↦ ?_⟩, fun q hq ↦ ?_⟩
    · have hstep {t : ℝ} {b : ℝ × ℝ} (hrb : planarNormRefl (u₁ + u₂) (γ.unitTangent t) = b)
          (hd : planarDet (γ.unitTangent t) v₁ = 0) :
          planarNormRefl τ v₁ = planarDot (γ.unitTangent t) v₁ • b := by
        rw [hτ_eq, planarNormRefl_smul_left hc_ne]
        conv_lhs => rw [unitTangent_decomp_of_det γ hd, planarNormRefl_smul, hrb]
      rcases (γ.isTangentToCurve_exterior_iff hpos h v₁).mp hv₁ with ⟨hv1_ne, h1 | h2⟩
      · have hr := hstep (γ.planarNormRefl_unitTangent_add h).1 h1
        exact (γ.isTangentToCurve_exterior_iff hpos h _).mpr
          ⟨hr ▸ planarNormRefl_ne_zero hτ hv1_ne,
            Or.inr (by rw [hr, planarDet_smul_right, planarDet_self, mul_zero])⟩
      · have hr := hstep (γ.planarNormRefl_unitTangent_add h).2 h2
        exact (γ.isTangentToCurve_exterior_iff hpos h _).mpr
          ⟨hr ▸ planarNormRefl_ne_zero hτ hv1_ne,
            Or.inl (by rw [hr, planarDet_smul_right, planarDet_self, mul_zero])⟩
    · rw [hτ_eq, planarDet_smul_left]
      exact mul_ne_zero hc_ne (γ.planarDet_unitTangent_add_sub_pos hpos h hq).ne'

/-- Equivalent characterization: `τ` is a nonzero multiple of `γ.unitTangent t₁ + t₂`. -/
theorem isBilliardCausticAt_and_disjoint_iff_exists_smul_add
    (γ : ClosedConvexSmoothCurve) (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ}
    (h : (t₁, t₂) ∈ γ.tangentDomain) {τ : ℝ × ℝ} :
    let P := γ.tangentIntersect t₁ t₂
    (IsBilliardCausticAt γ.curve Set.univ P τ ∧
        ∀ q ∈ γ.region, planarDet τ (q - P) ≠ 0) ↔
      ∃ c : ℝ, c ≠ 0 ∧ τ = c • (γ.unitTangent t₁ + γ.unitTangent t₂) :=
  ⟨fun hca ↦ exists_smul_add_of_planarDot_sub_zero γ h hca.1.1
    ((isBilliardCausticAt_and_disjoint_iff_planarDot_unitTangent_sub_eq_zero
      γ hpos h hca.1.1).mp hca), fun ⟨c, hc, hτ⟩ ↦ hτ ▸
    (isBilliardCausticAt_and_disjoint_iff_planarDot_unitTangent_sub_eq_zero
      γ hpos h (smul_ne_zero hc (γ.unitTangent_add_ne_zero h))).mpr
      (by rw [planarDot_smul_left, planarDot_unitTangent_add_sub, mul_zero])⟩

/-- Characterization at any exterior point `P ∉ γ.region` via `γ.billiardNormalField P`. -/
theorem isBilliardCausticAt_and_disjoint_iff_planarDot_billiardNormalField
    (γ : ClosedConvexSmoothCurve) (hpos : γ.IsPositivelyOriented) {P : ℝ × ℝ}
    (hP : P ∉ γ.region) {τ : ℝ × ℝ} (hτ : τ ≠ 0) :
    (IsBilliardCausticAt γ.curve Set.univ P τ ∧
        ∀ q ∈ γ.region, planarDet τ (q - P) ≠ 0) ↔
      planarDot τ (γ.billiardNormalField P) = 0 := by
  obtain ⟨⟨t₁, t₂⟩, hdom, rfl⟩ := γ.surjOn_tangentIntersect hpos hP
  rw [γ.billiardNormalField_tangentIntersect hpos hdom]
  exact isBilliardCausticAt_and_disjoint_iff_planarDot_unitTangent_sub_eq_zero γ hpos hdom hτ

/-! ### Constancy of String Length and Characterization of `Set.range stringBilliardTable` -/

theorem stringLengthAt_eq_of_isCausticForCurve_Ioo
    (γ : ClosedConvexSmoothCurve) (hpos : γ.IsPositivelyOriented)
    {Γ : ℝ → ℝ × ℝ} {a b u₀ u : ℝ} (hu₀ : u₀ ∈ Set.Ioo a b) (hu : u ∈ Set.Ioo a b)
    (hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ Γ x)
    (hreg : ∀ x ∈ Set.Ioo a b, deriv Γ x ≠ 0)
    (hcaus : IsCausticForCurve Γ γ.curve (Set.Ioo a b) Set.univ)
    (hdisj : ∀ x ∈ Set.Ioo a b, ∀ q ∈ γ.region, planarDet (deriv Γ x) (q - Γ x) ≠ 0) :
    γ.stringLengthAt (Γ u) = γ.stringLengthAt (Γ u₀) := by
  have hg x (hx : x ∈ Ioo a b) : HasDerivAt (fun t ↦ γ.stringLengthAt (Γ t)) 0 x := by
    have hPx := notMem_region_of_forall_planarDet_ne_zero (hdisj x hx)
    have hdot := (isBilliardCausticAt_and_disjoint_iff_planarDot_billiardNormalField
      γ hpos hPx (hreg x hx)).mp ⟨hcaus x hx (hdiff x hx) (hreg x hx), hdisj x hx⟩
    obtain ⟨⟨t₁, t₂⟩, hdom, hP⟩ := γ.surjOn_tangentIntersect hpos hPx; dsimp only at hP
    have hfd := γ.hasFDerivAt_stringLengthAt hpos hdom
    rw [hP, ← γ.billiardNormalField_tangentIntersect hpos hdom, hP] at hfd
    exact (hfd.comp_hasDerivAt x (hdiff x hx).hasDerivAt).congr_deriv
      (by rw [planarDotCLM_apply, planarDot_comm]; exact hdot)
  have hc x y (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (h : x < y) :
      γ.stringLengthAt (Γ y) = γ.stringLengthAt (Γ x) :=
    let ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope _ (fun _ ↦ 0) h
      (fun z hz ↦ (hg z (Icc_subset_Ioo hx.1 hy.2 hz)).continuousAt.continuousWithinAt)
      fun z hz ↦ hg z (Icc_subset_Ioo hx.1 hy.2 (Ioo_subset_Icc_self hz))
    sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right (sub_ne_zero.mpr h.ne'))
  exact (lt_trichotomy u u₀).elim (fun h ↦ (hc u u₀ hu hu₀ h).symm)
    fun h ↦ h.elim (· ▸ rfl) fun h ↦ hc u₀ u hu₀ hu h

theorem stringLengthAt_const_of_isCausticForCurve_Ioo
    (γ : ClosedConvexSmoothCurve) (hpos : γ.IsPositivelyOriented)
    {Γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ Γ x)
    (hreg : ∀ x ∈ Set.Ioo a b, deriv Γ x ≠ 0)
    (hcaus : IsCausticForCurve Γ γ.curve (Set.Ioo a b) Set.univ)
    (hdisj : ∀ x ∈ Set.Ioo a b, ∀ q ∈ γ.region, planarDet (deriv Γ x) (q - Γ x) ≠ 0) :
    ∃ L : ℝ, γ.perimeter < L ∧ ∀ u ∈ Set.Ioo a b, γ.stringLengthAt (Γ u) = L :=
  let u₀ := (a + b) / 2
  have hu₀ : u₀ ∈ Ioo a b := ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith⟩
  ⟨γ.stringLengthAt (Γ u₀),
    γ.perimeter_lt_stringLengthAt hpos (notMem_region_of_forall_planarDet_ne_zero (hdisj u₀ hu₀)),
    fun u hu ↦ stringLengthAt_eq_of_isCausticForCurve_Ioo γ hpos hu₀ hu hdiff hreg hcaus hdisj⟩

theorem stringLengthAt_const_of_isCausticForCurve
    (γ : ClosedConvexSmoothCurve) (hpos : γ.IsPositivelyOriented)
    {Γ : ℝ → ℝ × ℝ} (hdiff : ∀ u : ℝ, DifferentiableAt ℝ Γ u)
    (hreg : ∀ u : ℝ, deriv Γ u ≠ 0)
    (hcaus : IsCausticForCurve Γ γ.curve Set.univ Set.univ)
    (hdisj : ∀ u : ℝ, ∀ q ∈ γ.region, planarDet (deriv Γ u) (q - Γ u) ≠ 0) :
    ∃ L : ℝ, γ.perimeter < L ∧ ∀ u : ℝ, γ.stringLengthAt (Γ u) = L :=
  ⟨γ.stringLengthAt (Γ 0),
    γ.perimeter_lt_stringLengthAt hpos (notMem_region_of_forall_planarDet_ne_zero (hdisj 0)),
    fun u ↦ stringLengthAt_eq_of_isCausticForCurve_Ioo γ hpos (a := -(|u| + 1)) (b := |u| + 1)
      ⟨by linarith [abs_nonneg u], by linarith [abs_nonneg u]⟩
      ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩ (fun x _ ↦ hdiff x)
      (fun x _ ↦ hreg x) (fun x _ hd hr ↦ hcaus x (mem_univ x) hd hr) (fun x _ ↦ hdisj x)⟩

theorem mem_range_stringBilliardTable_iff (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) {P : ℝ × ℝ} :
    P ∈ Set.range (γ.stringBilliardTable L) ↔ P ∉ γ.region ∧ γ.stringLengthAt P = L := by
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ ⟨γ.stringBilliardTable_notMem_region hpos hL t,
      γ.stringLengthAt_stringBilliardTable hpos hL t⟩, fun ⟨hP, hlen⟩ ↦ ?_⟩
  obtain ⟨⟨t₁, t₂⟩, hdom, hP_eq⟩ := γ.surjOn_tangentIntersect hpos hP; dsimp only at hP_eq
  exact ⟨t₁, by rw [γ.stringBilliardTable_def, γ.stringConjugate_eq_of_eq hpos hL hdom
    (by rw [← γ.stringLengthAt_tangentIntersect hpos hdom, hP_eq, hlen]), hP_eq]⟩

/-! ### Lemma 2: Smoothness, Local Graph ODE Uniqueness, and Global Uniqueness -/

private structure CoordFrame where
  π₁ : (ℝ × ℝ) →L[ℝ] ℝ
  π₂ : (ℝ × ℝ) →L[ℝ] ℝ
  pt : ℝ → ℝ → ℝ × ℝ
  cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ pt p.1 p.2)
  self : ∀ p, pt (π₁ p) (π₂ p) = p
  pt1 : ∀ x y, π₁ (pt x y) = x
  pt2 : ∀ x y, π₂ (pt x y) = y
  hasDeriv : ∀ x {f : ℝ → ℝ} {df : ℝ}, HasDerivAt f df x →
    HasDerivAt (fun t ↦ pt t (f t)) (pt 1 df) x
  dot : ∀ a b w, planarDot (pt a b) w = a * π₁ w + b * π₂ w
  ne1 : ∀ df, pt 1 df ≠ 0
  inj : ∀ w, π₁ w = 0 → π₂ w = 0 → w = 0
  normSq : ∀ a b, planarNormSq (pt a b) = a ^ 2 + b ^ 2

private def horizFrame : CoordFrame :=
  { π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ, π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ, pt := Prod.mk,
    cd := contDiff_fst.prodMk contDiff_snd, self := fun _ ↦ rfl, pt1 := fun _ _ ↦ rfl,
    pt2 := fun _ _ ↦ rfl, hasDeriv := fun t _ _ h ↦ hasDerivAt_prodMk (hasDerivAt_id' t) h,
    dot := fun _ _ _ ↦ by simp [planarDot_apply], ne1 := fun _ ↦ by simp,
    inj := fun _ h1 h2 ↦ Prod.ext h1 h2, normSq := fun _ _ ↦ by simp [planarNormSq_apply] }

private def vertFrame : CoordFrame :=
  { π₁ := ContinuousLinearMap.snd ℝ ℝ ℝ, π₂ := ContinuousLinearMap.fst ℝ ℝ ℝ,
    pt := fun a b ↦ (b, a), cd := contDiff_snd.prodMk contDiff_fst, self := fun _ ↦ rfl,
    pt1 := fun _ _ ↦ rfl, pt2 := fun _ _ ↦ rfl,
    hasDeriv := fun t _ _ h ↦ hasDerivAt_prodMk h (hasDerivAt_id' t),
    dot := fun _ _ _ ↦ by simp [planarDot_apply]; ring, ne1 := fun _ ↦ by simp,
    inj := fun _ h1 h2 ↦ Prod.ext h2 h1, normSq := fun _ _ ↦ by simp [planarNormSq_apply]; ring }

private lemma diffAt_of_cd1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E}
    {a b u : ℝ} (h : ContDiffOn ℝ 1 φ (Ioo a b)) (hu : u ∈ Ioo a b) : DifferentiableAt ℝ φ u :=
  (h.contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt one_ne_zero

private lemma deriv_cont_of_cd1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {a b : ℝ} (h : ContDiffOn ℝ 1 φ (Ioo a b)) : ContinuousOn (deriv φ) (Ioo a b) :=
  (h.continuousOn_derivWithin (uniqueDiffOn_Ioo a b) le_rfl).congr
    fun _ hx ↦ (derivWithin_of_isOpen isOpen_Ioo hx).symm

private lemma billiardNormalField_dot_eq_zero (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {Γ : ℝ → ℝ × ℝ} {s : Set ℝ} {u : ℝ} (hu : u ∈ s)
    (hd : DifferentiableAt ℝ Γ u) (hr : deriv Γ u ≠ 0) (hc : IsCausticForCurve Γ γ.curve s univ)
    (hj : ∀ q ∈ γ.region, planarDet (deriv Γ u) (q - Γ u) ≠ 0) :
    Γ u ∉ γ.region ∧ planarDot (deriv Γ u) (γ.billiardNormalField (Γ u)) = 0 :=
  ⟨notMem_region_of_forall_planarDet_ne_zero hj,
    (isBilliardCausticAt_and_disjoint_iff_planarDot_billiardNormalField γ hpos
      (notMem_region_of_forall_planarDet_ne_zero hj) hr).mp ⟨hc u hu hd hr, hj⟩⟩

private lemma billiard_coord_graph_smooth_and_unique (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) (F : CoordFrame) {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁_d : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f₁ x)
    (hf₁_c : IsCausticForCurve (fun t ↦ F.pt t (f₁ t)) γ.curve (Ioo a b) univ)
    (hf₁_j : ∀ x ∈ Ioo a b, ∀ q ∈ γ.region,
      planarDet (deriv (fun t ↦ F.pt t (f₁ t)) x) (q - F.pt x (f₁ x)) ≠ 0)
    (hf₂_d : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f₂ x)
    (hf₂_c : IsCausticForCurve (fun t ↦ F.pt t (f₂ t)) γ.curve (Ioo a b) univ)
    (hf₂_j : ∀ x ∈ Ioo a b, ∀ q ∈ γ.region,
      planarDet (deriv (fun t ↦ F.pt t (f₂ t)) x) (q - F.pt x (f₂ x)) ≠ 0) :
    ContDiffOn ℝ ∞ f₁ (Ioo a b) ∧ ContDiffOn ℝ ∞ f₂ (Ioo a b) ∧
      (∀ x ∈ Ioo a b, F.π₂ (γ.billiardNormalField (F.pt x (f₁ x))) ≠ 0 ∧
        HasDerivAt f₁ (-F.π₁ (γ.billiardNormalField (F.pt x (f₁ x))) /
          F.π₂ (γ.billiardNormalField (F.pt x (f₁ x)))) x) ∧
      (∀ x₀ ∈ Ioo a b, f₁ x₀ = f₂ x₀ → EqOn f₁ f₂ (Ioo a b)) := by
  let M : ℝ × ℝ → ℝ × ℝ := fun p ↦ F.pt p.1 p.2
  let W : Set (ℝ × ℝ) := {p | M p ∈ (γ.region)ᶜ ∧ F.π₂ (γ.billiardNormalField (M p)) ≠ 0}
  have hcd := γ.contDiffOn_billiardNormalField hpos
  have hW : IsOpen W := (F.π₂.continuous.comp_continuousOn
    (hcd.continuousOn.comp F.cd.continuous.continuousOn fun _ hp ↦ hp)).isOpen_inter_preimage
    (γ.isCompact_region.isClosed.isOpen_compl.preimage F.cd.continuous) isOpen_ne
  have hc := hcd.comp F.cd.contDiffOn (fun (p : ℝ × ℝ) (hp : p ∈ W) ↦ hp.1)
  have hcond (f : ℝ → ℝ) (hfd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
      (hfc : IsCausticForCurve (fun t ↦ F.pt t (f t)) γ.curve (Ioo a b) univ)
      (hfj : ∀ x ∈ Ioo a b, ∀ q ∈ γ.region,
        planarDet (deriv (fun t ↦ F.pt t (f t)) x) (q - F.pt x (f x)) ≠ 0)
      (x : ℝ) (hx : x ∈ Ioo a b) : F.pt x (f x) ∉ γ.region ∧
        F.π₂ (γ.billiardNormalField (F.pt x (f x))) ≠ 0 ∧
        HasDerivAt f (-F.π₁ (γ.billiardNormalField (F.pt x (f x))) /
          F.π₂ (γ.billiardNormalField (F.pt x (f x)))) x := by
    have hΓ := F.hasDeriv x (hfd x hx).hasDerivAt
    obtain ⟨hPx, hdot⟩ := billiardNormalField_dot_eq_zero γ hpos hx hΓ.differentiableAt
      (by rw [hΓ.deriv]; exact F.ne1 _) hfc (hfj x hx)
    rw [hΓ.deriv, F.dot, one_mul] at hdot
    have hh2 : F.π₂ (γ.billiardNormalField (F.pt x (f x))) ≠ 0 := fun h2 ↦
      γ.billiardNormalField_ne_zero hpos hPx
        (F.inj _ (by rwa [h2, mul_zero, add_zero] at hdot) h2)
    exact ⟨hPx, hh2, (hfd x hx).hasDerivAt.congr_deriv (eq_div_of_mul_eq hh2 (by linarith))⟩
  have hc₁ := hcond f₁ hf₁_d hf₁_c hf₁_j; have hc₂ := hcond f₂ hf₂_d hf₂_c hf₂_j
  obtain ⟨hsm₁, hsm₂, huniq⟩ := local_billiard_ode_smooth_and_unique hW
    ((F.π₁.contDiff.comp_contDiffOn hc).prodMk (F.π₂.contDiff.comp_contDiffOn hc))
    (fun _ hp ↦ hp.2) (fun x hx ↦ ⟨⟨(hc₁ x hx).1, (hc₁ x hx).2.1⟩, (hc₁ x hx).2.2⟩)
    (fun x hx ↦ ⟨⟨(hc₂ x hx).1, (hc₂ x hx).2.1⟩, (hc₂ x hx).2.2⟩)
  exact ⟨hsm₁, hsm₂, fun x hx ↦ (hc₁ x hx).2, huniq⟩

/-- **Lemma 2 (horizontal graph form)**: any `C¹` graph `y = f(x)` avoiding `γ.region` with `γ`
as a caustic is `C^∞` smooth and uniquely determined by its value at one point `x₀ ∈ (a, b)`. -/
theorem lemma2_billiard_graph_smooth_and_unique
    (γ : ClosedConvexSmoothCurve) (hpos : γ.IsPositivelyOriented) {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f₁ x)
    (hf₁_caus : IsCausticForCurve (fun t ↦ (t, f₁ t)) γ.curve (Set.Ioo a b) Set.univ)
    (hf₁_disj : ∀ x ∈ Set.Ioo a b, ∀ q ∈ γ.region,
      planarDet (deriv (fun t ↦ (t, f₁ t)) x) (q - (x, f₁ x)) ≠ 0)
    (hf₂_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f₂ x)
    (hf₂_caus : IsCausticForCurve (fun t ↦ (t, f₂ t)) γ.curve (Set.Ioo a b) Set.univ)
    (hf₂_disj : ∀ x ∈ Set.Ioo a b, ∀ q ∈ γ.region,
      planarDet (deriv (fun t ↦ (t, f₂ t)) x) (q - (x, f₂ x)) ≠ 0) :
    ContDiffOn ℝ ∞ f₁ (Set.Ioo a b) ∧ ContDiffOn ℝ ∞ f₂ (Set.Ioo a b) ∧
      (∀ x ∈ Set.Ioo a b, (γ.billiardNormalField (x, f₁ x)).2 ≠ 0 ∧
        HasDerivAt f₁ (-(γ.billiardNormalField (x, f₁ x)).1 /
          (γ.billiardNormalField (x, f₁ x)).2) x) ∧
      (∀ x₀ ∈ Set.Ioo a b, f₁ x₀ = f₂ x₀ → Set.EqOn f₁ f₂ (Set.Ioo a b)) :=
  billiard_coord_graph_smooth_and_unique γ hpos horizFrame hf₁_diff hf₁_caus hf₁_disj
    hf₂_diff hf₂_caus hf₂_disj

/-- **Lemma 2 (vertical graph form)**: any `C¹` graph `x = g(y)` avoiding `γ.region` with `γ` as
a caustic is `C^∞` smooth and uniquely determined by its value at one point `y₀ ∈ (c, d)`. -/
theorem lemma2_billiard_vertical_graph_smooth_and_unique
    (γ : ClosedConvexSmoothCurve) (hpos : γ.IsPositivelyOriented) {c d : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁_diff : ∀ y ∈ Set.Ioo c d, DifferentiableAt ℝ g₁ y)
    (hg₁_caus : IsCausticForCurve (fun t ↦ (g₁ t, t)) γ.curve (Set.Ioo c d) Set.univ)
    (hg₁_disj : ∀ y ∈ Set.Ioo c d, ∀ q ∈ γ.region,
      planarDet (deriv (fun t ↦ (g₁ t, t)) y) (q - (g₁ y, y)) ≠ 0)
    (hg₂_diff : ∀ y ∈ Set.Ioo c d, DifferentiableAt ℝ g₂ y)
    (hg₂_caus : IsCausticForCurve (fun t ↦ (g₂ t, t)) γ.curve (Set.Ioo c d) Set.univ)
    (hg₂_disj : ∀ y ∈ Set.Ioo c d, ∀ q ∈ γ.region,
      planarDet (deriv (fun t ↦ (g₂ t, t)) y) (q - (g₂ y, y)) ≠ 0) :
    ContDiffOn ℝ ∞ g₁ (Set.Ioo c d) ∧ ContDiffOn ℝ ∞ g₂ (Set.Ioo c d) ∧
      (∀ y ∈ Set.Ioo c d, (γ.billiardNormalField (g₁ y, y)).1 ≠ 0 ∧
        HasDerivAt g₁ (-(γ.billiardNormalField (g₁ y, y)).2 /
          (γ.billiardNormalField (g₁ y, y)).1) y) ∧
      (∀ y₀ ∈ Set.Ioo c d, g₁ y₀ = g₂ y₀ → Set.EqOn g₁ g₂ (Set.Ioo c d)) :=
  billiard_coord_graph_smooth_and_unique γ hpos vertFrame hg₁_diff hg₁_caus hg₁_disj
    hg₂_diff hg₂_caus hg₂_disj

private lemma isBilliardCausticAt_smul {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {P τ : ℝ × ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : IsBilliardCausticAt γ s P τ) : IsBilliardCausticAt γ s P (c • τ) :=
  ⟨smul_ne_zero hc h.1, fun v₁ hv₁ ↦ by rw [planarNormRefl_smul_left hc]; exact h.2 v₁ hv₁⟩

private lemma local_inverse_Ioo_of_contDiffOn {φ : ℝ → ℝ} {a b u₀ : ℝ} (hu₀ : u₀ ∈ Ioo a b)
    (hφ : ContDiffOn ℝ 1 φ (Ioo a b)) (hder₀ : deriv φ u₀ ≠ 0) :
    ∃ (δ : ℝ) (U : Set ℝ) (ψ : ℝ → ℝ),
      0 < δ ∧ IsOpen U ∧ u₀ ∈ U ∧ U ⊆ Ioo a b ∧ ψ (φ u₀) = u₀ ∧
      (∀ u ∈ U, φ u ∈ Ioo (φ u₀ - δ) (φ u₀ + δ) ∧ ψ (φ u) = u) ∧
      (∀ x ∈ Ioo (φ u₀ - δ) (φ u₀ + δ),
        ψ x ∈ U ∧ φ (ψ x) = x ∧ deriv φ (ψ x) ≠ 0 ∧ HasDerivAt ψ (deriv φ (ψ x))⁻¹ x) := by
  have hs u (hu : u ∈ Ioo a b) : HasStrictDerivAt φ (deriv φ u) u := by simpa using
    ((hφ.contDiffAt (isOpen_Ioo.mem_nhds hu)).hasStrictFDerivAt
      (diffAt_of_cd1 hφ hu).hasDerivAt.hasFDerivAt one_ne_zero).hasStrictDerivAt
  let heq := (hs u₀ hu₀).hasStrictFDerivAt_equiv hder₀
  let Φ := heq.toOpenPartialHomeomorph φ
  have hself : Φ.symm (φ u₀) = u₀ := by
    simpa [Φ] using Φ.left_inv heq.mem_toOpenPartialHomeomorph_source
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp (Φ.continuousOn_symm.isOpen_inter_preimage
    Φ.open_target ((deriv_cont_of_cd1 hφ).isOpen_inter_preimage isOpen_Ioo isOpen_ne)) (φ u₀)
    ⟨by simpa [Φ] using heq.image_mem_toOpenPartialHomeomorph_target, by
      rw [mem_preimage, hself]; exact ⟨hu₀, hder₀⟩⟩
  rw [Real.ball_eq_Ioo] at hδ_ball
  refine ⟨δ, Φ.source ∩ Ioo a b ∩ φ ⁻¹' Ioo (φ u₀ - δ) (φ u₀ + δ), Φ.symm, hδ,
    (hφ.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (Φ.open_source.inter isOpen_Ioo) isOpen_Ioo,
    ⟨⟨heq.mem_toOpenPartialHomeomorph_source, hu₀⟩, by linarith, by linarith⟩,
    fun _ hu ↦ hu.1.2, hself, fun u hu ↦ ⟨hu.2, by simpa [Φ] using Φ.left_inv hu.1.1⟩,
    fun x hx ↦ ?_⟩
  have hxV := hδ_ball hx; have hright : φ (Φ.symm x) = x := by simpa [Φ] using Φ.right_inv hxV.1
  have hinv := ((hs (Φ.symm x) hxV.2.1).to_local_left_inverse hxV.2.2 (eventually_of_mem
    (Φ.open_source.mem_nhds (Φ.map_target hxV.1)) fun z hz ↦ by
      simpa [Φ] using Φ.left_inv hz)).hasDerivAt
  rw [hright] at hinv
  exact ⟨⟨⟨Φ.map_target hxV.1, hxV.2.1⟩, by simpa [hright] using hx⟩, hright, hxV.2.2, hinv⟩

private lemma local_coord_graph_of_table (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) (F : CoordFrame) {Γ : ℝ → ℝ × ℝ} {a b u₀ : ℝ}
    (hu₀ : u₀ ∈ Ioo a b) (hΓ_cd : ContDiffOn ℝ 1 Γ (Ioo a b))
    (hΓ_caus : IsCausticForCurve Γ γ.curve (Ioo a b) univ)
    (hΓ_disj : ∀ u ∈ Ioo a b, ∀ q ∈ γ.region, planarDet (deriv Γ u) (q - Γ u) ≠ 0)
    (hπ₀ : F.π₁ (deriv Γ u₀) ≠ 0) : ∃ (δ : ℝ) (U : Set ℝ) (f : ℝ → ℝ),
      let I := Ioo (F.π₁ (Γ u₀) - δ) (F.π₁ (Γ u₀) + δ)
      0 < δ ∧ IsOpen U ∧ u₀ ∈ U ∧ U ⊆ Ioo a b ∧ ContDiffOn ℝ ∞ f I ∧
      (∀ u ∈ U, F.π₁ (Γ u) ∈ I ∧ F.π₂ (Γ u) = f (F.π₁ (Γ u))) ∧
      (∀ x ∈ I, ∃ u ∈ U, Γ u = F.pt x (f x)) ∧ (∀ x ∈ I, DifferentiableAt ℝ f x) ∧
      IsCausticForCurve (fun t ↦ F.pt t (f t)) γ.curve I univ ∧ (∀ x ∈ I, ∀ q ∈ γ.region,
        planarDet (deriv (fun t ↦ F.pt t (f t)) x) (q - F.pt x (f x)) ≠ 0) := by
  have hπ1_d u (hu : u ∈ Ioo a b) : deriv (fun s ↦ F.π₁ (Γ s)) u = F.π₁ (deriv Γ u) :=
    (F.π₁.hasFDerivAt.comp_hasDerivAt u (diffAt_of_cd1 hΓ_cd hu).hasDerivAt).deriv
  obtain ⟨δ, U, ψ, hδ, hU, hu₀U, hU_sub, _, hU_map, hψ⟩ := local_inverse_Ioo_of_contDiffOn
    (φ := fun s ↦ F.π₁ (Γ s)) hu₀ (F.π₁.contDiff.comp_contDiffOn hΓ_cd) (by rwa [hπ1_d u₀ hu₀])
  let I := Ioo (F.π₁ (Γ u₀) - δ) (F.π₁ (Γ u₀) + δ); let f : ℝ → ℝ := fun x ↦ F.π₂ (Γ (ψ x))
  have hf_der x (hx : x ∈ I) : HasDerivAt (fun t ↦ F.pt t (f t))
      ((F.π₁ (deriv Γ (ψ x)))⁻¹ • deriv Γ (ψ x)) x := by
    obtain ⟨hψU, _, hne, hd⟩ := hψ x hx; have hin := hU_sub hψU; rw [hπ1_d (ψ x) hin] at hne hd
    refine (F.hasDeriv x ((F.π₂.hasFDerivAt.comp_hasDerivAt (ψ x)
      (diffAt_of_cd1 hΓ_cd hin).hasDerivAt).comp x hd)).congr_deriv
      ((F.self _).symm.trans (Eq.trans (congrArg₂ F.pt ?_ ?_) (F.self _)))
    · rw [F.pt1, map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
    · rw [F.pt2, map_smul, smul_eq_mul, mul_comm]
  have hf_diff x (hx : x ∈ I) : DifferentiableAt ℝ f x := ((F.π₂.hasFDerivAt.comp_hasDerivAt x
    (hf_der x hx)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (F.pt2 t (f t)).symm)).differentiableAt
  have heq x (hx : x ∈ I) : F.pt x (f x) = Γ (ψ x) := by
    dsimp [f]; nth_rw 1 [← (hψ x hx).2.1]; exact F.self _
  have hf_caus : IsCausticForCurve (fun t ↦ F.pt t (f t)) γ.curve I univ := fun x hx _ _ ↦ by
    obtain ⟨hψU, _, hne, _⟩ := hψ x hx; have hin := hU_sub hψU; rw [hπ1_d (ψ x) hin] at hne
    change IsBilliardCausticAt γ.curve univ (F.pt x (f x)) (deriv (fun t ↦ F.pt t (f t)) x)
    rw [(hf_der x hx).deriv, heq x hx]; exact isBilliardCausticAt_smul (inv_ne_zero hne)
      (hΓ_caus (ψ x) hin (diffAt_of_cd1 hΓ_cd hin) fun h0 ↦ hne (by simp [h0]))
  have hf_disj x (hx : x ∈ I) q (hq : q ∈ γ.region) :
      planarDet (deriv (fun t ↦ F.pt t (f t)) x) (q - F.pt x (f x)) ≠ 0 := by
    obtain ⟨hψU, _, hne, _⟩ := hψ x hx; have hin := hU_sub hψU; rw [hπ1_d (ψ x) hin] at hne
    rw [(hf_der x hx).deriv, planarDet_smul_left, heq x hx]
    exact mul_ne_zero (inv_ne_zero hne) (hΓ_disj (ψ x) hin q hq)
  exact ⟨δ, U, f, hδ, hU, hu₀U, hU_sub, (billiard_coord_graph_smooth_and_unique γ hpos F
    hf_diff hf_caus hf_disj hf_diff hf_caus hf_disj).1,
    fun u hu ↦ ⟨(hU_map u hu).1, by dsimp [f]; rw [(hU_map u hu).2]⟩,
    fun x hx ↦ ⟨ψ x, (hψ x hx).1, (heq x hx).symm⟩, hf_diff, hf_caus, hf_disj⟩

private lemma unitSpeed_coord_contDiffAt (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) (F : CoordFrame) {η : ℝ → ℝ × ℝ} {a b u₀ : ℝ}
    (hu₀ : u₀ ∈ Ioo a b) (hη_cd : ContDiffOn ℝ 1 η (Ioo a b))
    (hη_speed : ∀ u ∈ Ioo a b, planarNorm (deriv η u) = 1)
    (hη_caus : IsCausticForCurve η γ.curve (Ioo a b) univ)
    (hη_disj : ∀ u ∈ Ioo a b, ∀ q ∈ γ.region, planarDet (deriv η u) (q - η u) ≠ 0)
    (hπ₀ : F.π₁ (deriv η u₀) ≠ 0) : ContDiffAt ℝ ∞ η u₀ := by
  obtain ⟨_, U, f, _, hU, hu₀U, hU_sub, hf_cd, hgr, _⟩ :=
    local_coord_graph_of_table γ hpos F hu₀ hη_cd hη_caus hη_disj hπ₀
  let x : ℝ → ℝ := fun t ↦ F.π₁ (η t); let y : ℝ → ℝ := fun t ↦ F.π₂ (η t)
  have hx_eq u (hu : u ∈ Ioo a b) : deriv x u = F.π₁ (deriv η u) :=
    (F.π₁.hasFDerivAt.comp_hasDerivAt u (diffAt_of_cd1 hη_cd hu).hasDerivAt).deriv
  have hy_eq u (hu : u ∈ Ioo a b) : deriv y u = F.π₂ (deriv η u) :=
    (F.π₂.hasFDerivAt.comp_hasDerivAt u (diffAt_of_cd1 hη_cd hu).hasDerivAt).deriv
  let sgn : ℝ := if 0 < deriv x u₀ then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_p : 0 < sgn * deriv x u₀ := by
    dsimp [sgn]; split_ifs with h
    · simpa using h
    · exact mul_pos_of_neg_of_neg (by norm_num)
        (lt_of_le_of_ne (not_lt.mp h) (by rwa [hx_eq u₀ hu₀]))
  obtain ⟨ε, _, hε⟩ := Metric.isOpen_iff.mp ((continuousOn_const.mul
    ((F.π₁.continuous.comp_continuousOn (deriv_cont_of_cd1 hη_cd)).congr hx_eq |>.mono
      hU_sub)).isOpen_inter_preimage hU isOpen_Ioi) u₀ ⟨hu₀U, hsgn_p⟩
  rw [Real.ball_eq_Ioo] at hε
  have hx_der u (hu : u ∈ Ioo (u₀ - ε) (u₀ + ε)) :
      HasDerivAt x (sgn / Real.sqrt (1 + deriv f (x u) ^ 2)) u := by
    have huU := (hε hu).1; have hu_ab := hU_sub huU
    have hx_d := F.π₁.hasFDerivAt.comp_hasDerivAt u (diffAt_of_cd1 hη_cd hu_ab).hasDerivAt
    have hy_d := F.π₂.hasFDerivAt.comp_hasDerivAt u (diffAt_of_cd1 hη_cd hu_ab).hasDerivAt
    have hy_ch : deriv y u = deriv f (x u) * deriv x u := by
      have hf_d := ((hf_cd.contDiffAt (isOpen_Ioo.mem_nhds (hgr u huU).1)).differentiableAt
        (by simp)).hasDerivAt
      rw [hy_eq u hu_ab, hx_eq u hu_ab]; exact hy_d.unique ((hf_d.comp u
        hx_d).congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds huU) fun t ht ↦ (hgr t ht).2))
    have hunit : deriv x u ^ 2 + deriv y u ^ 2 = 1 := by
      have hid := congrArg planarNormSq (F.self (deriv η u))
      rw [F.normSq, ← hx_eq u hu_ab, ← hy_eq u hu_ab, planarNormSq_apply, ← sq_planarNorm,
        hη_speed u hu_ab, one_pow] at hid
      exact hid
    let D := Real.sqrt (1 + deriv f (x u) ^ 2)
    have hD_p : 0 < D := Real.sqrt_pos.mpr (by positivity)
    have hsq1 : (sgn * deriv x u * D) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, hsgn_sq, one_mul, Real.sq_sqrt (by positivity), mul_add, mul_one,
        show deriv x u ^ 2 * deriv f (x u) ^ 2 = (deriv f (x u) * deriv x u) ^ 2 by ring, ← hy_ch]
      exact hunit
    have hmul : 0 < sgn * deriv x u := (hε hu).2
    have hmul1 := (sq_eq_one_iff.mp hsq1).resolve_right (by linarith [mul_pos hmul hD_p])
    exact hx_d.congr_deriv (by
      rw [← hx_eq u hu_ab]
      exact eq_div_of_mul_eq hD_p.ne' (by linear_combination sgn * hmul1 - deriv x u * D * hsgn_sq))
  have hx_cd : ContDiffOn ℝ ∞ x (Ioo (u₀ - ε) (u₀ + ε)) := by
    have hdf : ContDiffOn ℝ ∞ (deriv f) _ := (hf_cd.derivWithin (uniqueDiffOn_Ioo _ _)
      (by simp)).congr fun _ hz ↦ (derivWithin_of_isOpen isOpen_Ioo hz).symm
    have hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ sgn / Real.sqrt (1 + deriv f t ^ 2)) _ :=
      (contDiffOn_const (c := sgn)).div (fun t ht ↦ ((Real.contDiffAt_sqrt
        (by positivity : 1 + deriv f t ^ 2 ≠ 0)).comp t ((contDiffOn_const.add
          (hdf.pow 2)).contDiffAt (isOpen_Ioo.mem_nhds ht))).contDiffWithinAt)
        fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    simpa using TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (n := (⊤ : ℕ∞))
      (uniqueDiffOn_Ioo _ _) hv (fun u hu ↦ (hgr u (hε hu).1).1) fun u hu ↦
      (hx_der u hu).hasDerivWithinAt
  have hmem : Ioo (u₀ - ε) (u₀ + ε) ∈ 𝓝 u₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  exact ((F.cd.comp_contDiffOn (hx_cd.prodMk (hf_cd.comp hx_cd fun u hu ↦
    (hgr u (hε hu).1).1))).contDiffAt hmem).congr_of_eventuallyEq (eventually_of_mem hmem
    fun u hu ↦ by dsimp only [Function.comp_def]; rw [← (hgr u (hε hu).1).2, F.self])

/-- Every `C¹` unit-speed curve avoiding `γ.region` and having `γ` as a caustic is `C^∞`. -/
theorem contDiffOn_unitSpeed_billiard_table (γ : ClosedConvexSmoothCurve)
    {η : ℝ → ℝ × ℝ} {a b : ℝ} (hη_cd : ContDiffOn ℝ 1 η (Set.Ioo a b))
    (hη_speed : ∀ u ∈ Set.Ioo a b, planarNorm (deriv η u) = 1)
    (hη_caus : IsCausticForCurve η γ.curve (Set.Ioo a b) Set.univ)
    (hη_disj : ∀ u ∈ Set.Ioo a b, ∀ q ∈ γ.region, planarDet (deriv η u) (q - η u) ≠ 0) :
    ContDiffOn ℝ ∞ η (Set.Ioo a b) := by
  rw [(isOpen_Ioo (a := a) (b := b)).contDiffOn_iff]; intro u₀ hu₀
  have hη_disj' : ∀ u ∈ Ioo a b, ∀ q ∈ γ.orient.region, planarDet (deriv η u) (q - η u) ≠ 0 :=
    by rw [γ.orient_region]; exact hη_disj
  have hne : deriv η u₀ ≠ 0 := fun h0 ↦ by
    have h1 := hη_speed u₀ hu₀; rw [h0, planarNorm_zero] at h1; norm_num at h1
  exact by_cases (fun hx : (deriv η u₀).1 ≠ 0 ↦ unitSpeed_coord_contDiffAt γ.orient
    γ.orient_isPositivelyOriented horizFrame hu₀ hη_cd hη_speed
    (γ.isCausticForCurve_orient_iff.mpr hη_caus) hη_disj' hx) fun hx ↦
    unitSpeed_coord_contDiffAt γ.orient γ.orient_isPositivelyOriented vertFrame hu₀ hη_cd
      hη_speed (γ.isCausticForCurve_orient_iff.mpr hη_caus) hη_disj'
      fun hy ↦ hne (Prod.ext (not_not.mp hx) hy)

private lemma contDiffOn_one_of_hasDerivAt {f df : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn df (Ioo a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (df x) x) :
    ContDiffOn ℝ 1 f (Ioo a b) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioo a b)]
  exact ⟨fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr (hfc.congr fun x hx ↦ (derivWithin_of_isOpen isOpen_Ioo hx).trans
      (hd x hx).deriv)⟩

/-- **Lemma 2 (smoothness and local structure on an open interval)**: any `C¹` regular curve `Γ`
on `(a, b)` having `γ` as an enclosed caustic has constant string length `L > γ.orient.perimeter`,
lies in `Set.range (γ.orient.stringBilliardTable L)`, is locally a `C^∞` horizontal or vertical
graph, and locally admits a `C^∞` unit-speed arc-length reparametrization `Γ ∘ ψ`. -/
theorem lemma2_billiard_table_smooth_and_unique (γ : ClosedConvexSmoothCurve)
    {Γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b) (hΓ_cd : ContDiffOn ℝ 1 Γ (Set.Ioo a b))
    (hΓ_reg : ∀ u ∈ Set.Ioo a b, deriv Γ u ≠ 0)
    (hΓ_caus : IsCausticForCurve Γ γ.curve (Set.Ioo a b) Set.univ)
    (hΓ_disj : ∀ u ∈ Set.Ioo a b, ∀ q ∈ γ.region, planarDet (deriv Γ u) (q - Γ u) ≠ 0) :
    (∃ L : ℝ, γ.orient.perimeter < L ∧ ∀ u ∈ Set.Ioo a b,
      γ.orient.stringLengthAt (Γ u) = L ∧ Γ u ∈ Set.range (γ.orient.stringBilliardTable L)) ∧
    (∀ u₀ ∈ Set.Ioo a b,
      (∃ (δ : ℝ) (U : Set ℝ) (f : ℝ → ℝ),
        0 < δ ∧ IsOpen U ∧ u₀ ∈ U ∧ U ⊆ Set.Ioo a b ∧
        ContDiffOn ℝ ∞ f (Set.Ioo ((Γ u₀).1 - δ) ((Γ u₀).1 + δ)) ∧
        (∀ u ∈ U, (Γ u).1 ∈ Set.Ioo ((Γ u₀).1 - δ) ((Γ u₀).1 + δ) ∧ Γ u = ((Γ u).1, f (Γ u).1)) ∧
        (∀ x ∈ Set.Ioo ((Γ u₀).1 - δ) ((Γ u₀).1 + δ), ∃ u ∈ U, Γ u = (x, f x))) ∨
      (∃ (δ : ℝ) (U : Set ℝ) (g : ℝ → ℝ),
        0 < δ ∧ IsOpen U ∧ u₀ ∈ U ∧ U ⊆ Set.Ioo a b ∧
        ContDiffOn ℝ ∞ g (Set.Ioo ((Γ u₀).2 - δ) ((Γ u₀).2 + δ)) ∧
        (∀ u ∈ U, (Γ u).2 ∈ Set.Ioo ((Γ u₀).2 - δ) ((Γ u₀).2 + δ) ∧ Γ u = (g (Γ u).2, (Γ u).2)) ∧
        (∀ y ∈ Set.Ioo ((Γ u₀).2 - δ) ((Γ u₀).2 + δ), ∃ u ∈ U, Γ u = (g y, y)))) ∧
    (∀ u₀ ∈ Set.Ioo a b,
      ∃ (ε : ℝ) (U : Set ℝ) (ψ : ℝ → ℝ),
        0 < ε ∧ IsOpen U ∧ u₀ ∈ U ∧ U ⊆ Set.Ioo a b ∧ ψ 0 = u₀ ∧
        ContDiffOn ℝ 1 ψ (Set.Ioo (-ε) ε) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, ψ t ∈ U ∧ planarNorm (deriv (Γ ∘ ψ) t) = 1) ∧
        ContDiffOn ℝ ∞ (Γ ∘ ψ) (Set.Ioo (-ε) ε)) := by
  have hpos := γ.orient_isPositivelyOriented
  have hΓ_c' := γ.isCausticForCurve_orient_iff.mpr hΓ_caus
  have hΓ_d' : ∀ u ∈ Ioo a b, ∀ q ∈ γ.orient.region, planarDet (deriv Γ u) (q - Γ u) ≠ 0 := by
    rw [γ.orient_region]; exact hΓ_disj
  refine ⟨?_, fun u₀ hu₀ ↦ ?_, fun u₀ hu₀ ↦ ?_⟩
  · obtain ⟨L, hL, hlen⟩ := stringLengthAt_const_of_isCausticForCurve_Ioo γ.orient hpos hab
      (fun u hu ↦ diffAt_of_cd1 hΓ_cd hu) hΓ_reg hΓ_c' hΓ_d'
    exact ⟨L, hL, fun u hu ↦ ⟨hlen u hu, (mem_range_stringBilliardTable_iff γ.orient hpos hL).mpr
      ⟨notMem_region_of_forall_planarDet_ne_zero (hΓ_d' u hu), hlen u hu⟩⟩⟩
  · by_cases hx₀ : (deriv Γ u₀).1 ≠ 0
    · obtain ⟨δ, U, f, hδ, hU, hu₀U, hUs, hfc, hUg, hsq, _⟩ :=
        local_coord_graph_of_table γ.orient hpos horizFrame hu₀ hΓ_cd hΓ_c' hΓ_d' hx₀
      exact Or.inl ⟨δ, U, f, hδ, hU, hu₀U, hUs, hfc,
        fun u hu ↦ ⟨(hUg u hu).1, Prod.ext rfl (hUg u hu).2⟩, hsq⟩
    · have hy₀ : (deriv Γ u₀).2 ≠ 0 := fun hy ↦ hΓ_reg u₀ hu₀ (Prod.ext (not_not.mp hx₀) hy)
      obtain ⟨δ, U, g, hδ, hU, hu₀U, hUs, hgc, hUg, hsq, _⟩ :=
        local_coord_graph_of_table γ.orient hpos vertFrame hu₀ hΓ_cd hΓ_c' hΓ_d' hy₀
      exact Or.inr ⟨δ, U, g, hδ, hU, hu₀U, hUs, hgc,
        fun u hu ↦ ⟨(hUg u hu).1, Prod.ext (hUg u hu).2 rfl⟩, hsq⟩
  · let spd : ℝ → ℝ := fun t ↦ planarNorm (deriv Γ t); have hdc := deriv_cont_of_cd1 hΓ_cd
    have hspd_c : ContinuousOn spd (Ioo a b) := (((continuous_fst.comp_continuousOn hdc).pow 2).add
      ((continuous_snd.comp_continuousOn hdc).pow 2)).sqrt.congr fun _ _ ↦ (planarNorm_apply _).symm
    let s : ℝ → ℝ := fun u ↦ ∫ t in u₀..u, spd t
    have hs_d u (hu : u ∈ Ioo a b) : HasDerivAt s (spd u) u :=
      intervalIntegral.integral_hasDerivAt_right
        (hspd_c.mono ((convex_Ioo a b).ordConnected.uIcc_subset hu₀ hu)).intervalIntegrable
        (hspd_c.stronglyMeasurableAtFilter isOpen_Ioo u hu)
        ((hspd_c u hu).continuousAt (isOpen_Ioo.mem_nhds hu))
    obtain ⟨ε, U, ψ, hε, hU, hu₀U, hUs, hψ0, _, hψ⟩ := local_inverse_Ioo_of_contDiffOn hu₀
      (contDiffOn_one_of_hasDerivAt hspd_c hs_d)
      (by rw [(hs_d u₀ hu₀).deriv]; exact (planarNorm_pos_of_ne_zero (hΓ_reg u₀ hu₀)).ne')
    simp only [show s u₀ = 0 from intervalIntegral.integral_same, zero_sub, zero_add] at hψ hψ0
    have hin t (ht : t ∈ Ioo (-ε) ε) := hUs (hψ t ht).1
    have hps t (ht : t ∈ Ioo (-ε) ε) := planarNorm_pos_of_ne_zero (hΓ_reg _ (hin t ht))
    have hψd t (ht : t ∈ Ioo (-ε) ε) : HasDerivAt ψ (spd (ψ t))⁻¹ t := by
      have h := hψ t ht; rw [(hs_d _ (hin t ht)).deriv] at h; exact h.2.2.2
    have hψc := contDiffOn_one_of_hasDerivAt ((hspd_c.comp (fun t ht ↦
      (hψd t ht).continuousAt.continuousWithinAt) hin).inv₀ fun t ht ↦ (hps t ht).ne') hψd
    have hηd t (ht : t ∈ Ioo (-ε) ε) : deriv (Γ ∘ ψ) t = (spd (ψ t))⁻¹ • deriv Γ (ψ t) :=
      ((diffAt_of_cd1 hΓ_cd (hin t ht)).hasDerivAt.scomp t (hψd t ht)).deriv
    have hηs t (ht : t ∈ Ioo (-ε) ε) : planarNorm (deriv (Γ ∘ ψ) t) = 1 := by
      have hp := hps t ht; rw [hηd t ht, planarNorm_smul, abs_of_pos (inv_pos.mpr hp),
        inv_mul_cancel₀ hp.ne']
    exact ⟨ε, U, ψ, hε, hU, hu₀U, hUs, hψ0, hψc, fun t ht ↦ ⟨(hψ t ht).1, hηs t ht⟩,
      contDiffOn_unitSpeed_billiard_table γ (hΓ_cd.comp hψc hin) hηs
        (fun t ht _ _ ↦ by
          rw [hηd t ht]
          exact isBilliardCausticAt_smul (inv_ne_zero (hps t ht).ne')
            (hΓ_caus _ (hin t ht) (diffAt_of_cd1 hΓ_cd (hin t ht)) (hΓ_reg _ (hin t ht))))
        (fun t ht q hq ↦ by
          rw [hηd t ht, planarDet_smul_left]
          exact mul_ne_zero (inv_ne_zero (hps t ht).ne') (hΓ_disj _ (hin t ht) q hq))⟩

private lemma local_table_coincidence_coord (γ' : ClosedConvexSmoothCurve)
    (hpos : γ'.IsPositivelyOriented) (F : CoordFrame) {Γ B : ℝ → ℝ × ℝ} {a b u₀ t₀ : ℝ}
    (hu₀ : u₀ ∈ Ioo a b) (hΓ_cd : ContDiffOn ℝ 1 Γ (Ioo a b))
    (hΓ_c : IsCausticForCurve Γ γ'.curve (Ioo a b) univ)
    (hΓ_j : ∀ u ∈ Ioo a b, ∀ q ∈ γ'.region, planarDet (deriv Γ u) (q - Γ u) ≠ 0)
    (hB_ct : Continuous B) (hB_cd : ContDiffOn ℝ 1 B (Ioo (t₀ - 1) (t₀ + 1)))
    (hB_c : IsCausticForCurve B γ'.curve (Ioo (t₀ - 1) (t₀ + 1)) univ)
    (hB_j : ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), ∀ q ∈ γ'.region, planarDet (deriv B t) (q - B t) ≠ 0)
    (ht₀ : B t₀ = Γ u₀) (hπΓ : F.π₁ (deriv Γ u₀) ≠ 0) (hπB : F.π₁ (deriv B t₀) ≠ 0) :
    ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ u₀ ∈ U ∧ U ⊆ Ioo a b ∧ t₀ ∈ V ∧ Γ '' U = B '' V := by
  obtain ⟨δ₁, U₁, f₁, hδ₁, hU₁, hu₀U₁, hU₁s, _, hU₁g, hU₁q, hfd₁, hfc₁, hfj₁⟩ :=
    local_coord_graph_of_table γ' hpos F hu₀ hΓ_cd hΓ_c hΓ_j hπΓ
  obtain ⟨δ₂, V₂, f₂, hδ₂, hV₂, ht₀V₂, _, _, hV₂g, hV₂q, hfd₂, hfc₂, hfj₂⟩ :=
    local_coord_graph_of_table γ' hpos F (a := t₀ - 1) (b := t₀ + 1)
      ⟨by linarith, by linarith⟩ hB_cd hB_c hB_j hπB
  let δ := min δ₁ δ₂; let I := Ioo (F.π₁ (Γ u₀) - δ) (F.π₁ (Γ u₀) + δ)
  have hI₁ : I ⊆ Ioo (F.π₁ (Γ u₀) - δ₁) (F.π₁ (Γ u₀) + δ₁) := fun _ hx ↦
    ⟨by linarith [hx.1, min_le_left δ₁ δ₂], by linarith [hx.2, min_le_left δ₁ δ₂]⟩
  have hI₂ : I ⊆ Ioo (F.π₁ (B t₀) - δ₂) (F.π₁ (B t₀) + δ₂) := fun _ hx ↦ by
    rw [ht₀]; exact ⟨by linarith [hx.1, min_le_right δ₁ δ₂], by linarith [hx.2, min_le_right δ₁ δ₂]⟩
  have hI₀ : F.π₁ (Γ u₀) ∈ I := ⟨by linarith [lt_min hδ₁ hδ₂], by linarith [lt_min hδ₁ hδ₂]⟩
  have hfe : EqOn f₁ f₂ I := (billiard_coord_graph_smooth_and_unique γ' hpos F (fun x hx ↦ hfd₁ x
    (hI₁ hx)) (fun x hx ↦ hfc₁ x (hI₁ hx)) (fun x hx ↦ hfj₁ x (hI₁ hx)) (fun x hx ↦ hfd₂ x
    (hI₂ hx)) (fun x hx ↦ hfc₂ x (hI₂ hx)) (fun x hx ↦ hfj₂ x (hI₂ hx))).2.2.2 (F.π₁ (Γ u₀)) hI₀
    (by rw [← (hU₁g u₀ hu₀U₁).2, ← ht₀, (hV₂g t₀ ht₀V₂).2, ht₀])
  refine ⟨U₁ ∩ (fun u ↦ F.π₁ (Γ u)) ⁻¹' I, V₂ ∩ (fun t ↦ F.π₁ (B t)) ⁻¹' I,
    (F.π₁.continuous.comp_continuousOn (hΓ_cd.continuousOn.mono hU₁s)).isOpen_inter_preimage
      hU₁ isOpen_Ioo,
    hV₂.inter ((F.π₁.continuous.comp hB_ct).isOpen_preimage I isOpen_Ioo), ⟨hu₀U₁, hI₀⟩,
    fun _ hu ↦ hU₁s hu.1, ⟨ht₀V₂, by change F.π₁ (B t₀) ∈ I; rwa [ht₀]⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; obtain ⟨t, htV₂, ht⟩ := hV₂q (F.π₁ (Γ u)) (hI₂ hu.2)
    exact ⟨t, ⟨htV₂, by change F.π₁ (B t) ∈ I; rw [ht, F.pt1]; exact hu.2⟩,
      by rw [ht, ← hfe hu.2, ← (hU₁g u hu.1).2]; exact F.self _⟩
  · rintro _ ⟨t, ht, rfl⟩; obtain ⟨u, huU₁, hu⟩ := hU₁q (F.π₁ (B t)) (hI₁ ht.2)
    exact ⟨u, ⟨huU₁, by change F.π₁ (Γ u) ∈ I; rw [hu, F.pt1]; exact ht.2⟩,
      by rw [hu, hfe ht.2, ← (hV₂g t ht.1).2]; exact F.self _⟩

/-- **Lemma 2 (interval uniqueness and local coincidence)**: on `(a, b)`, a `C¹` regular
enclosing billiard curve `Γ` lies on `Set.range (γ.orient.stringBilliardTable L)` and locally
coincides as a set with `γ.orient.stringBilliardTable L` near any matching parameter `t₀`. -/
theorem lemma2_interval_uniqueness (γ : ClosedConvexSmoothCurve)
    {Γ : ℝ → ℝ × ℝ} {a b u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo a b)
    (hΓ_cd : ContDiffOn ℝ 1 Γ (Set.Ioo a b)) (hΓ_reg : ∀ u ∈ Set.Ioo a b, deriv Γ u ≠ 0)
    (hΓ_caus : IsCausticForCurve Γ γ.curve (Set.Ioo a b) Set.univ)
    (hΓ_disj : ∀ u ∈ Set.Ioo a b, ∀ q ∈ γ.region, planarDet (deriv Γ u) (q - Γ u) ≠ 0) :
    let γ' := γ.orient; let L := γ'.stringLengthAt (Γ u₀); let B := γ'.stringBilliardTable L
    γ'.perimeter < L ∧ (∀ u ∈ Set.Ioo a b, γ'.stringLengthAt (Γ u) = L ∧ Γ u ∈ Set.range B) ∧
      ∀ t₀ : ℝ, B t₀ = Γ u₀ → ∃ U V : Set ℝ,
        IsOpen U ∧ IsOpen V ∧ u₀ ∈ U ∧ U ⊆ Set.Ioo a b ∧ t₀ ∈ V ∧ Γ '' U = B '' V := by
  intro γ' L B; have hpos := γ.orient_isPositivelyOriented
  have hΓ_c' := γ.isCausticForCurve_orient_iff.mpr hΓ_caus
  have hΓ_d' : ∀ u ∈ Ioo a b, ∀ q ∈ γ'.region, planarDet (deriv Γ u) (q - Γ u) ≠ 0 := by
    rw [γ.orient_region]; exact hΓ_disj
  have hPu₀ := notMem_region_of_forall_planarDet_ne_zero (hΓ_d' u₀ hu₀)
  have hL := γ'.perimeter_lt_stringLengthAt hpos hPu₀
  have hlen u (hu : u ∈ Ioo a b) := stringLengthAt_eq_of_isCausticForCurve_Ioo γ' hpos hu₀ hu
    (fun x hx ↦ diffAt_of_cd1 hΓ_cd hx) hΓ_reg hΓ_c' hΓ_d'
  refine ⟨hL, fun u hu ↦ ⟨hlen u hu, (mem_range_stringBilliardTable_iff γ' hpos hL).mpr
    ⟨notMem_region_of_forall_planarDet_ne_zero (hΓ_d' u hu), hlen u hu⟩⟩, fun t₀ ht₀ ↦ ?_⟩
  have hB_c : IsCausticForCurve B γ'.curve (Ioo (t₀ - 1) (t₀ + 1)) univ :=
    fun t _ ↦ γ'.isCausticForCurve_stringBilliardTable hpos hL t (mem_univ t)
  have hB_j t (_ : t ∈ Ioo (t₀ - 1) (t₀ + 1)) q (hq : q ∈ γ'.region) :=
    (γ'.planarDet_deriv_stringBilliardTable_sub_pos hpos hL t hq).ne'
  have hB_r := γ'.regular_stringBilliardTable hpos hL t₀
  have hdotΓ := (billiardNormalField_dot_eq_zero γ' hpos hu₀ (diffAt_of_cd1 hΓ_cd hu₀)
    (hΓ_reg u₀ hu₀) hΓ_c' (hΓ_d' u₀ hu₀)).2
  have hdotB : planarDot (deriv B t₀) (γ'.billiardNormalField (B t₀)) = 0 :=
    (billiardNormalField_dot_eq_zero γ' hpos (⟨by linarith, by linarith⟩ :
      t₀ ∈ Ioo (t₀ - 1) (t₀ + 1)) ((γ'.contDiff_stringBilliardTable hpos hL).differentiable
      (by simp) t₀) hB_r hB_c (hB_j t₀ ⟨by linarith, by linarith⟩)).2
  rw [ht₀] at hdotB; have hnf_ne := γ'.billiardNormalField_ne_zero hpos hPu₀
  have hgo (F : CoordFrame) (hF : F.π₁ (deriv Γ u₀) ≠ 0) : ∃ U V : Set ℝ,
      IsOpen U ∧ IsOpen V ∧ u₀ ∈ U ∧ U ⊆ Ioo a b ∧ t₀ ∈ V ∧ Γ '' U = B '' V := by
    have hnf2 : F.π₂ (γ'.billiardNormalField (Γ u₀)) ≠ 0 := fun h2 ↦ by
      rw [← F.self (deriv Γ u₀), F.dot, h2, mul_zero, add_zero] at hdotΓ
      exact hnf_ne (F.inj _ ((mul_eq_zero.mp hdotΓ).resolve_left hF) h2)
    have hB1 : F.π₁ (deriv B t₀) ≠ 0 := fun h1 ↦ by
      rw [← F.self (deriv B t₀), F.dot, h1, zero_mul, zero_add] at hdotB
      exact hB_r (F.inj _ h1 ((mul_eq_zero.mp hdotB).resolve_right hnf2))
    exact local_table_coincidence_coord γ' hpos F hu₀ hΓ_cd hΓ_c' hΓ_d'
      (γ'.contDiff_stringBilliardTable hpos hL).continuous ((γ'.contDiff_stringBilliardTable
      hpos hL).of_le (by simp)).contDiffOn hB_c hB_j ht₀ hF hB1
  exact by_cases (fun hx : horizFrame.π₁ (deriv Γ u₀) ≠ 0 ↦ hgo horizFrame hx) fun hx ↦
    hgo vertFrame fun hy ↦ hΓ_reg u₀ hu₀ (horizFrame.inj _ (not_not.mp hx) hy)

/-- **Lemma 2 (global existence and uniqueness)**: through `P₀ ∉ γ.region` passes a `C^∞` regular
simple closed billiard table `γ.orient.stringBilliardTable L`, and every periodic `C¹` regular
enclosing billiard curve `Γ` passing through `P₀` has the exact same trace `Set.range Γ`. -/
theorem lemma2_global_uniqueness (γ : ClosedConvexSmoothCurve) {P₀ : ℝ × ℝ}
    (hP₀ : P₀ ∉ γ.region) :
    let γ' := γ.orient; let L := γ'.stringLengthAt P₀; let B := γ'.stringBilliardTable L
    (γ'.perimeter < L ∧ ContDiff ℝ ∞ B ∧ Function.Periodic B γ'.period ∧
      (∀ t : ℝ, deriv B t ≠ 0) ∧ Set.InjOn B (Set.Ico 0 γ'.period) ∧
      IsCausticForCurve B γ.curve Set.univ Set.univ ∧
      (∀ t : ℝ, ∀ q ∈ γ.region, planarDet (deriv B t) (q - B t) ≠ 0) ∧
      P₀ ∈ Set.range B ∧ ∀ t : ℝ, γ'.stringLengthAt (B t) = L) ∧
    ∀ {Γ : ℝ → ℝ × ℝ} {T : ℝ}, 0 < T → Function.Periodic Γ T → ContDiff ℝ 1 Γ →
      (∀ u : ℝ, deriv Γ u ≠ 0) → IsCausticForCurve Γ γ.curve Set.univ Set.univ →
      (∀ u : ℝ, ∀ q ∈ γ.region, planarDet (deriv Γ u) (q - Γ u) ≠ 0) →
      P₀ ∈ Set.range Γ → Set.range Γ = Set.range B := by
  intro γ' L B; have hpos := γ.orient_isPositivelyOriented
  have hP₀' : P₀ ∉ γ'.region := by rw [γ.orient_region]; exact hP₀
  have hL := γ'.perimeter_lt_stringLengthAt hpos hP₀'
  have hB_mem : P₀ ∈ range B := (mem_range_stringBilliardTable_iff γ' hpos hL).mpr ⟨hP₀', rfl⟩
  refine ⟨⟨hL, γ'.contDiff_stringBilliardTable hpos hL, γ'.periodic_stringBilliardTable hpos hL,
    γ'.regular_stringBilliardTable hpos hL, γ'.injOn_stringBilliardTable hpos hL,
    γ.isCausticForCurve_orient_iff.mp (γ'.isCausticForCurve_stringBilliardTable hpos hL),
    fun t q hq ↦ (γ'.planarDet_deriv_stringBilliardTable_sub_pos hpos hL t
      (by rw [γ.orient_region]; exact hq)).ne',
    hB_mem, γ'.stringLengthAt_stringBilliardTable hpos hL⟩, ?_⟩
  intro Γ T hT hΓ_per hΓ_cd hΓ_reg hΓ_c hΓ_j ⟨u₀, hu₀⟩
  have hΓ_c' := γ.isCausticForCurve_orient_iff.mpr hΓ_c
  have hΓ_j' : ∀ u, ∀ q ∈ γ'.region, planarDet (deriv Γ u) (q - Γ u) ≠ 0 := by
    rw [γ.orient_region]; exact hΓ_j
  obtain ⟨_, -, hlen'⟩ := stringLengthAt_const_of_isCausticForCurve γ' hpos
    (fun u ↦ hΓ_cd.differentiable one_ne_zero u) hΓ_reg hΓ_c' hΓ_j'
  have hsub : range Γ ⊆ range B := fun _ ⟨u, hu⟩ ↦ hu ▸ (mem_range_stringBilliardTable_iff γ' hpos
    hL).mpr ⟨notMem_region_of_forall_planarDet_ne_zero (hΓ_j' u), (hlen' u).trans
      (by rw [← hlen' u₀, hu₀])⟩
  have hreq : range Γ = Γ '' Icc 0 T := Subset.antisymm (fun _ ⟨u, hu⟩ ↦ by
    let k : ℤ := ⌊u / T⌋; let r := u - (k : ℝ) * T
    refine ⟨r, ⟨by dsimp [r]; linarith [(le_div_iff₀ hT).mp (Int.floor_le (u / T))],
      by dsimp [r]; linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (u / T))]⟩, ?_⟩
    rw [← hu, show u = r + (k : ℝ) * T by dsimp [r]; ring]; exact (hΓ_per.int_mul k r).symm)
    (image_subset_range _ _)
  let S : Set ℝ := {t : ℝ | B t ∈ range Γ}
  have hS_closed : IsClosed S := by
    rw [show S = B ⁻¹' (Γ '' Icc 0 T) by ext t; simp [S, hreq]]
    exact (isCompact_Icc.image_of_continuousOn hΓ_cd.continuous.continuousOn).isClosed.preimage
      (γ'.contDiff_stringBilliardTable hpos hL).continuous
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun t₀ ⟨u₁, hu₁⟩ ↦ by
    have hL₁ : γ'.stringLengthAt (Γ u₁) = L := by
      rw [hu₁]; exact γ'.stringLengthAt_stringBilliardTable hpos hL t₀
    obtain ⟨_, V, _, hVo, _, _, ht₀V, hUV⟩ := (lemma2_interval_uniqueness γ (a := u₁ - 1)
      (b := u₁ + 1) (u₀ := u₁) ⟨by linarith, by linarith⟩ hΓ_cd.contDiffOn (fun u _ ↦ hΓ_reg u)
      (fun u _ ↦ hΓ_c u (mem_univ u)) (fun u _ ↦ hΓ_j u)).2.2 t₀ (by rw [hL₁]; exact hu₁.symm)
    rw [hL₁] at hUV; exact mem_of_superset (hVo.mem_nhds ht₀V) fun t ht ↦
      let ⟨u, _, hu⟩ := hUV ▸ mem_image_of_mem B ht; ⟨u, hu⟩
  have hS_univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩
    (by obtain ⟨t₀, ht₀⟩ := hB_mem; exact ⟨t₀, ⟨u₀, hu₀.trans ht₀.symm⟩⟩)
  exact Subset.antisymm hsub (by rintro _ ⟨t, rfl⟩; change t ∈ S; rw [hS_univ]; trivial)

/-! ### Corollary 1: Completeness of the String Construction -/

/-- **Corollary 1 (positively oriented form)**: every `L > γ.perimeter` produces a `C^∞` regular
simple closed billiard table having `γ` as an enclosing caustic, and every `C¹` regular periodic
enclosing billiard table for `γ` is the trace of `γ.stringBilliardTable L` for a unique
`L > γ.perimeter`. -/
theorem corollary1_string_construction_pos (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) :
    (∀ {L : ℝ}, γ.perimeter < L →
      ContDiff ℝ ∞ (γ.stringBilliardTable L) ∧
      Function.Periodic (γ.stringBilliardTable L) γ.period ∧
      (∀ t : ℝ, deriv (γ.stringBilliardTable L) t ≠ 0) ∧
      Set.InjOn (γ.stringBilliardTable L) (Set.Ico 0 γ.period) ∧
      IsCausticForCurve (γ.stringBilliardTable L) γ.curve Set.univ Set.univ ∧
      (∀ t : ℝ, ∀ q ∈ γ.region,
        planarDet (deriv (γ.stringBilliardTable L) t)
          (q - γ.stringBilliardTable L t) ≠ 0)) ∧
    (∀ {Γ : ℝ → ℝ × ℝ} {T : ℝ}, 0 < T → Function.Periodic Γ T → ContDiff ℝ 1 Γ →
      (∀ u : ℝ, deriv Γ u ≠ 0) → IsCausticForCurve Γ γ.curve Set.univ Set.univ →
      (∀ u : ℝ, ∀ q ∈ γ.region, planarDet (deriv Γ u) (q - Γ u) ≠ 0) →
      ∃! L : ℝ, γ.perimeter < L ∧ Set.range Γ = Set.range (γ.stringBilliardTable L)) := by
  refine ⟨fun hL ↦ ⟨γ.contDiff_stringBilliardTable hpos hL,
    γ.periodic_stringBilliardTable hpos hL, γ.regular_stringBilliardTable hpos hL,
    γ.injOn_stringBilliardTable hpos hL, γ.isCausticForCurve_stringBilliardTable hpos hL,
    fun t q hq ↦ (γ.planarDet_deriv_stringBilliardTable_sub_pos hpos hL t hq).ne'⟩,
    fun {Γ} {T} hT hper hcd hreg hcaus hdisj ↦ ?_⟩
  obtain ⟨hprops, huniq⟩ := lemma2_global_uniqueness γ
    (notMem_region_of_forall_planarDet_ne_zero (hdisj 0))
  rw [γ.orient_eq_self hpos] at hprops huniq
  exact ⟨γ.stringLengthAt (Γ 0), ⟨hprops.1, huniq hT hper hcd hreg hcaus hdisj ⟨0, rfl⟩⟩,
    fun L' ⟨hL', hr⟩ ↦ by obtain ⟨t, ht⟩ := hr ▸ mem_range_self 0
                          rw [← ht, γ.stringLengthAt_stringBilliardTable hpos hL' t]⟩

/-- **Corollary 1**: every `L > γ.orient.perimeter` yields a `C^∞` regular simple closed billiard
table `γ.orient.stringBilliardTable L` with `γ` as an enclosing caustic, and every `C¹` regular
periodic enclosing billiard table for `γ` equals `Set.range (γ.orient.stringBilliardTable L)` for
a unique `L > γ.orient.perimeter`. -/
theorem corollary1_string_construction (γ : ClosedConvexSmoothCurve) :
    (∀ {L : ℝ}, γ.orient.perimeter < L →
      ContDiff ℝ ∞ (γ.orient.stringBilliardTable L) ∧
      Function.Periodic (γ.orient.stringBilliardTable L) γ.orient.period ∧
      (∀ t : ℝ, deriv (γ.orient.stringBilliardTable L) t ≠ 0) ∧
      Set.InjOn (γ.orient.stringBilliardTable L) (Set.Ico 0 γ.orient.period) ∧
      IsCausticForCurve (γ.orient.stringBilliardTable L) γ.curve Set.univ Set.univ ∧
      (∀ t : ℝ, ∀ q ∈ γ.region,
        planarDet (deriv (γ.orient.stringBilliardTable L) t)
          (q - γ.orient.stringBilliardTable L t) ≠ 0)) ∧
    (∀ {Γ : ℝ → ℝ × ℝ} {T : ℝ}, 0 < T → Function.Periodic Γ T → ContDiff ℝ 1 Γ →
      (∀ u : ℝ, deriv Γ u ≠ 0) → IsCausticForCurve Γ γ.curve Set.univ Set.univ →
      (∀ u : ℝ, ∀ q ∈ γ.region, planarDet (deriv Γ u) (q - Γ u) ≠ 0) →
      ∃! L : ℝ, γ.orient.perimeter < L ∧
        Set.range Γ = Set.range (γ.orient.stringBilliardTable L)) := by
  obtain ⟨hfwd, hbwd⟩ := corollary1_string_construction_pos γ.orient γ.orient_isPositivelyOriented
  refine ⟨fun hL ↦ ?_, fun hT hper hcd hreg hc hd ↦ hbwd hT hper hcd hreg
    (γ.isCausticForCurve_orient_iff.mpr hc) fun u q hq ↦ hd u q (by rwa [← γ.orient_region])⟩
  obtain ⟨a, b, c, d, e, f⟩ := hfwd hL
  exact ⟨a, b, c, d, γ.isCausticForCurve_orient_iff.mp e,
    fun t q hq ↦ f t q (by rw [γ.orient_region]; exact hq)⟩

end Papers.arxiv_2608_07603
