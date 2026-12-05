module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Papers.arxiv_2606_02299.CircleProblem
public import Papers.arxiv_2606_02299.OPRLRecurrence

/-!
# Polynomial Sign Uncertainty Reductions on `[0, 1]`

Formalizes setup `(P3)` on `[0, 1]`, equivalence with `(P1)` via Chebyshev polynomials
(Proposition `prop:equivalence-with-polynomial-problem`), Lemma `lem:polynomial-reduction`,
and Propositions `prop:reduction-to-single-sign-change` and
`prop:reduction-to-multiplication-problem` from Sections 1.5, 4.1, and 5.1 of Tolibjon Ismoilov,
*Sharp sign uncertainty for trigonometric polynomials* (`arXiv:2606.02299v1`).

## Source correspondence

* Section 1.5.1 (lines 373–391 of `arXiv:2606.02299v1`): `unitIntervalRadius`,
  `polySignUncertaintyClass`, `polyBestSignRadius`.
* Proposition `prop:equivalence-with-polynomial-problem` (Section 4.1, lines 1024–1053):
  `polyBestSignRadius_eq_halfArcToUnitInterval_circleBestSignRadius`.
* Lemma `lem:polynomial-reduction` (Section 5.1, lines 1141–1168):
  `exists_nonneg_div_X_sub_C_of_prod_X_sub_C`.
* Propositions `prop:reduction-to-single-sign-change` and
  `prop:reduction-to-multiplication-problem` (Section 5.1, lines 1170–1239):
  `exists_single_sign_change_of_mem_polySignUncertaintyClass`, `polyBestSignRadius_eq_sInf_mul_div`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_02299

open Set Finset MeasureTheory Polynomial
open scoped ENNReal

/-! ### Setup `(P3)`: radius of last sign change on `[0, 1]` -/

/-- Radius of last sign change `r(p)` of a real polynomial `p` on `[0, 1]` around `0`. -/
def unitIntervalRadius (p : ℝ[X]) : ℝ :=
  lastSignChangeRadiusWith (fun x y : Set.Icc (0 : ℝ) 1 ↦ |(x : ℝ) - (y : ℝ)|)
    ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ))

theorem unitIntervalRadius_def (p : ℝ[X]) :
    unitIntervalRadius p =
      lastSignChangeRadiusWith (fun x y : Set.Icc (0 : ℝ) 1 ↦ |(x : ℝ) - (y : ℝ)|)
        ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ)) := by
  unfold unitIntervalRadius; rfl

theorem unitIntervalRadius_eq_sInf (p : ℝ[X]) :
    unitIntervalRadius p = sInf {r : ℝ | 0 < r ∧ ∀ x ∈ Set.Icc r 1, 0 ≤ p.eval x} := by
  rw [unitIntervalRadius_def, lastSignChangeRadiusWith_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hr
  refine ⟨fun h x hx ↦ h ⟨x, ⟨by linarith [hx.1], hx.2⟩⟩
    (by simpa [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x)] using hx.1),
    fun h x hx ↦ h x.1 ⟨?_, x.2.2⟩⟩
  have hdist : |(0 : ℝ) - (x : ℝ)| = (x : ℝ) := by rw [zero_sub, abs_neg, abs_of_nonneg x.2.1]
  rwa [hdist] at hx

private lemma isEventuallyNonnegWith_unitInterval (p : ℝ[X]) :
    IsEventuallyNonnegWith (fun x y : Set.Icc (0 : ℝ) 1 ↦ |(x : ℝ) - (y : ℝ)|)
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ)) :=
  isEventuallyNonnegWith_of_bounded zero_le_one
    (fun x ↦ by simpa [abs_of_nonneg x.2.1] using x.2.2) _

theorem unitIntervalRadius_nonneg (p : ℝ[X]) : 0 ≤ unitIntervalRadius p := by
  rw [unitIntervalRadius_def]; exact lastSignChangeRadiusWith_nonneg _ _ _

theorem unitIntervalRadius_le_one (p : ℝ[X]) : unitIntervalRadius p ≤ 1 := by
  rw [unitIntervalRadius_def]
  exact lastSignChangeRadiusWith_le_of_bounded zero_le_one
    (fun x ↦ by simpa [abs_of_nonneg x.2.1] using x.2.2) _

theorem unitIntervalRadius_le_of_pos {p : ℝ[X]} {r : ℝ} (hr : 0 < r)
    (hp : ∀ x ∈ Set.Icc r 1, 0 ≤ p.eval x) : unitIntervalRadius p ≤ r := by
  rw [unitIntervalRadius_eq_sInf]; exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr, hp⟩

theorem unitIntervalRadius_le_of_lt {p : ℝ[X]} {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ x ∈ Set.Ioc r 1, 0 ≤ p.eval x) : unitIntervalRadius p ≤ r :=
  le_of_forall_pos_lt_add fun ε hε ↦ by
    have := unitIntervalRadius_le_of_pos (r := r + ε / 2) (by linarith)
      fun x hx ↦ hp x ⟨by linarith [hx.1], hx.2⟩
    linarith

theorem nonneg_of_unitIntervalRadius_lt {p : ℝ[X]} {x : ℝ} (hx1 : x ≤ 1)
    (hr : unitIntervalRadius p < x) : 0 ≤ p.eval x := by
  have hx0 : 0 ≤ x := (unitIntervalRadius_nonneg p).trans hr.le
  rw [unitIntervalRadius_def] at hr
  exact nonneg_of_lastSignChangeRadiusWith_lt (isEventuallyNonnegWith_unitInterval p)
    (x := ⟨x, hx0, hx1⟩) (by simpa [abs_of_nonneg hx0] using hr)

theorem le_unitIntervalRadius_of_neg {p : ℝ[X]} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hpx : p.eval x < 0) : x ≤ unitIntervalRadius p := by
  by_contra hlt; exact (not_le.mpr hpx) (nonneg_of_unitIntervalRadius_lt hx.2 (not_le.mp hlt))

theorem unitIntervalRadius_anti {p q : ℝ[X]} (hpq : ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x ≤ q.eval x) :
    unitIntervalRadius q ≤ unitIntervalRadius p := by
  rw [unitIntervalRadius_def, unitIntervalRadius_def]
  exact lastSignChangeRadiusWith_anti (isEventuallyNonnegWith_unitInterval p) fun x ↦ hpq x.1 x.2

theorem unitIntervalRadius_X_sub_C_mul_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {s : ℝ[X]}
    (hs_ne : s ≠ 0) (hs_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s.eval x) :
    unitIntervalRadius ((X - C r) * s) = r := by
  classical
  refine le_antisymm
    (unitIntervalRadius_le_of_lt hr.1 fun x hx ↦ by
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      exact mul_nonneg (sub_nonneg.mpr hx.1.le) (hs_nn x ⟨hr.1.trans hx.1.le, hx.2⟩)) ?_
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · exact unitIntervalRadius_nonneg _
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨x, hx_Ioo, hx_not⟩ :=
      ((Set.Ioo_infinite (max_lt hr_pos (by linarith : r - ε / 2 < r))).sdiff
        s.roots.toFinset.finite_toSet).nonempty
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_max_left 0 _).trans hx_Ioo.1.le, hx_Ioo.2.le.trans hr.2⟩
    have hs_pos : 0 < s.eval x := lt_of_le_of_ne (hs_nn x hx_Icc) fun h0 ↦
      hx_not (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hs_ne).mpr h0.symm)))
    have hp_neg : ((X - C r) * s).eval x < 0 := by
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hx_Ioo.2) hs_pos
    have hx_le := le_unitIntervalRadius_of_neg hx_Icc hp_neg
    have ha_le : r - ε / 2 ≤ x := (le_max_right 0 _).trans hx_Ioo.1.le
    linarith

/-- The extremal polynomial class `𝒫(μ, N)`. -/
def polySignUncertaintyClass (μ : Measure ℝ) (N : ℕ) : Set ℝ[X] :=
  {p : ℝ[X] | p.natDegree ≤ N ∧
    IsEventuallyNonnegWith (fun x y : Set.Icc (0 : ℝ) 1 ↦ |(x : ℝ) - (y : ℝ)|)
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ)) ∧
    ∫ x, p.eval x ∂μ ≤ 0}

theorem polySignUncertaintyClass_def (μ : Measure ℝ) (N : ℕ) :
    polySignUncertaintyClass μ N =
      {p : ℝ[X] | p.natDegree ≤ N ∧
        IsEventuallyNonnegWith (fun x y : Set.Icc (0 : ℝ) 1 ↦ |(x : ℝ) - (y : ℝ)|)
          ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ)) ∧
        ∫ x, p.eval x ∂μ ≤ 0} := by
  unfold polySignUncertaintyClass; rfl

@[simp, grind =]
theorem mem_polySignUncertaintyClass_iff {μ : Measure ℝ} {N : ℕ} {p : ℝ[X]} :
    p ∈ polySignUncertaintyClass μ N ↔
      p.natDegree ≤ N ∧
        IsEventuallyNonnegWith (fun x y : Set.Icc (0 : ℝ) 1 ↦ |(x : ℝ) - (y : ℝ)|)
          ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ)) ∧
        ∫ x, p.eval x ∂μ ≤ 0 := by
  unfold polySignUncertaintyClass; rfl

theorem mem_polySignUncertaintyClass_iff_of_unitInterval {μ : Measure ℝ} {N : ℕ} {p : ℝ[X]} :
    p ∈ polySignUncertaintyClass μ N ↔ p.natDegree ≤ N ∧ ∫ x, p.eval x ∂μ ≤ 0 := by
  rw [mem_polySignUncertaintyClass_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, isEventuallyNonnegWith_unitInterval p, h.2⟩⟩

/-- The smallest radius of last sign change `Ω(μ, N)` among nonzero elements of `𝒫(μ, N)`. -/
def polyBestSignRadius (μ : Measure ℝ) (N : ℕ) : ℝ :=
  sInf (unitIntervalRadius '' {p ∈ polySignUncertaintyClass μ N | p ≠ 0})

theorem polyBestSignRadius_def (μ : Measure ℝ) (N : ℕ) :
    polyBestSignRadius μ N =
      sInf (unitIntervalRadius '' {p ∈ polySignUncertaintyClass μ N | p ≠ 0}) := by
  unfold polyBestSignRadius; rfl

theorem neg_one_mem_polySignUncertaintyClass (μ : Measure ℝ) (N : ℕ) :
    (-1 : ℝ[X]) ∈ polySignUncertaintyClass μ N := by
  rw [mem_polySignUncertaintyClass_iff_of_unitInterval]
  refine ⟨by simp, ?_⟩
  simp only [eval_neg, eval_one, integral_const, smul_eq_mul, mul_neg, mul_one]
  exact neg_nonpos.mpr ENNReal.toReal_nonneg

theorem nonempty_polySignUncertaintyClass_ne_zero (μ : Measure ℝ) (N : ℕ) :
    {p ∈ polySignUncertaintyClass μ N | p ≠ 0}.Nonempty :=
  ⟨-1, neg_one_mem_polySignUncertaintyClass μ N, neg_ne_zero.mpr one_ne_zero⟩

theorem bddBelow_image_polySignUncertaintyClass (μ : Measure ℝ) (N : ℕ) :
    BddBelow (unitIntervalRadius '' {p ∈ polySignUncertaintyClass μ N | p ≠ 0}) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact unitIntervalRadius_nonneg p⟩

theorem polyBestSignRadius_nonneg (μ : Measure ℝ) (N : ℕ) : 0 ≤ polyBestSignRadius μ N :=
  Real.sInf_nonneg (by rintro _ ⟨p, _, rfl⟩; exact unitIntervalRadius_nonneg p)

theorem polyBestSignRadius_le {μ : Measure ℝ} {N : ℕ} {p : ℝ[X]}
    (hp : p ∈ polySignUncertaintyClass μ N) (hne : p ≠ 0) :
    polyBestSignRadius μ N ≤ unitIntervalRadius p :=
  csInf_le (bddBelow_image_polySignUncertaintyClass μ N) ⟨p, ⟨hp, hne⟩, rfl⟩

theorem polyBestSignRadius_le_one (μ : Measure ℝ) (N : ℕ) : polyBestSignRadius μ N ≤ 1 := by
  obtain ⟨p, ⟨hp, hne⟩⟩ := nonempty_polySignUncertaintyClass_ne_zero μ N
  exact (polyBestSignRadius_le hp hne).trans (unitIntervalRadius_le_one p)

theorem le_polyBestSignRadius_iff {μ : Measure ℝ} {N : ℕ} {r : ℝ} :
    r ≤ polyBestSignRadius μ N ↔
      ∀ p ∈ polySignUncertaintyClass μ N, p ≠ 0 → r ≤ unitIntervalRadius p := by
  rw [polyBestSignRadius_def, le_csInf_iff (bddBelow_image_polySignUncertaintyClass μ N)
    ((nonempty_polySignUncertaintyClass_ne_zero μ N).image _)]
  exact ⟨fun h p hp hne ↦ h _ ⟨p, ⟨hp, hne⟩, rfl⟩, fun h _ ⟨p, ⟨hp, hne⟩, hpx⟩ ↦ hpx ▸ h p hp hne⟩

/-! ### Equivalence between `(P1)` and `(P3)` (`prop:equivalence-with-polynomial-problem`) -/

/-- Diffeomorphic coordinate map `(1 / 2π) arccos (1 - 2x)` sending `[0, 1]` to `[0, 1 / 2]`. -/
def unitIntervalToHalfArc (x : ℝ) : ℝ := (1 / (2 * Real.pi)) * Real.arccos (1 - 2 * x)

/-- Inverse coordinate map `(1 - cos (2π t)) / 2` sending `[0, 1 / 2]` to `[0, 1]`. -/
def halfArcToUnitInterval (t : ℝ) : ℝ := (1 - Real.cos (2 * Real.pi * t)) / 2

theorem unitIntervalToHalfArc_def (x : ℝ) :
    unitIntervalToHalfArc x = (1 / (2 * Real.pi)) * Real.arccos (1 - 2 * x) := by
  unfold unitIntervalToHalfArc; rfl

theorem halfArcToUnitInterval_def (t : ℝ) :
    halfArcToUnitInterval t = (1 - Real.cos (2 * Real.pi * t)) / 2 := by
  unfold halfArcToUnitInterval; rfl

theorem unitIntervalToHalfArc_mem_Icc {x : ℝ} (_hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalToHalfArc x ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  refine ⟨mul_nonneg (by positivity) (Real.arccos_nonneg _), ?_⟩
  rw [unitIntervalToHalfArc_def, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith [Real.arccos_le_pi (1 - 2 * x)]

theorem halfArcToUnitInterval_mem_Icc (t : ℝ) :
    halfArcToUnitInterval t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rw [halfArcToUnitInterval_def]; linarith [Real.cos_le_one (2 * Real.pi * t)],
    by rw [halfArcToUnitInterval_def]; linarith [Real.neg_one_le_cos (2 * Real.pi * t)]⟩

theorem halfArcToUnitInterval_unitIntervalToHalfArc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    halfArcToUnitInterval (unitIntervalToHalfArc x) = x := by
  have harg : 2 * Real.pi * unitIntervalToHalfArc x = Real.arccos (1 - 2 * x) := by
    rw [unitIntervalToHalfArc_def]; field_simp [Real.pi_ne_zero]
  rw [halfArcToUnitInterval_def, harg, Real.cos_arccos (by linarith [hx.2]) (by linarith [hx.1])]
  ring

theorem unitIntervalToHalfArc_halfArcToUnitInterval {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    unitIntervalToHalfArc (halfArcToUnitInterval t) = t := by
  have harg : 1 - 2 * halfArcToUnitInterval t = Real.cos (2 * Real.pi * t) := by
    rw [halfArcToUnitInterval_def]; ring
  rw [unitIntervalToHalfArc_def, harg, Real.arccos_cos (mul_nonneg (by positivity) ht.1)
    (by nlinarith [ht.2, Real.pi_pos])]
  field_simp [Real.pi_ne_zero]

theorem halfArcToUnitInterval_le_iff {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    r ≤ halfArcToUnitInterval t ↔ unitIntervalToHalfArc r ≤ t := by
  constructor
  · intro h
    have hle : Real.cos (2 * Real.pi * t) ≤ 1 - 2 * r := by
      rw [halfArcToUnitInterval_def] at h; linarith
    have harc := Real.arccos_le_arccos hle
    rw [Real.arccos_cos (mul_nonneg (by positivity) ht.1)
      (by nlinarith [ht.2, Real.pi_pos])] at harc
    rw [unitIntervalToHalfArc_def, one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  · intro h
    have harc : Real.arccos (1 - 2 * r) ≤ 2 * Real.pi * t := by
      rw [unitIntervalToHalfArc_def, one_div, inv_mul_le_iff₀ (by positivity)] at h; linarith
    have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
      (by nlinarith [ht.2, Real.pi_pos]) harc
    rw [Real.cos_arccos (by linarith [hr.2]) (by linarith [hr.1])] at hcos_le
    rw [halfArcToUnitInterval_def]; linarith

theorem halfArcToUnitInterval_norm_eq (t : ℝ) :
    halfArcToUnitInterval ‖(t : AddCircle (1 : ℝ))‖ = halfArcToUnitInterval t := by
  rw [halfArcToUnitInterval_def, halfArcToUnitInterval_def]
  have hcos : Real.cos (2 * Real.pi * ‖(t : AddCircle (1 : ℝ))‖) =
      Real.cos (2 * Real.pi * t) := by
    have h1 := re_fourier_coe_one (1 : ℤ) ‖(t : AddCircle (1 : ℝ))‖
    simp only [Int.cast_one, mul_one] at h1
    rw [← h1]
    rcases coe_norm_eq_or_eq_neg (t : AddCircle (1 : ℝ)) with h | h
    · have h2 := re_fourier_coe_one (1 : ℤ) t
      simp only [Int.cast_one, mul_one] at h2
      rw [h, h2]
    · have h2 := re_fourier_coe_one (1 : ℤ) (-t)
      simp only [Int.cast_one, mul_one, mul_neg, Real.cos_neg] at h2
      rw [h, ← AddCircle.coe_neg, h2]
  rw [hcos]

private lemma isRealTrigPoly_halfArcToUnitInterval_pow (k : ℕ) :
    IsRealTrigPoly k (fun x : AddCircle (1 : ℝ) ↦ (halfArcToUnitInterval ‖x‖) ^ k) := by
  have h1 : IsRealTrigPoly 1 (fun x : AddCircle (1 : ℝ) ↦ halfArcToUnitInterval ‖x‖) := by
    have hrew : (fun x : AddCircle (1 : ℝ) ↦ halfArcToUnitInterval ‖x‖) =
        fun x ↦ (1 / 2 : ℝ) * (1 - (fourier (1 : ℤ) x).re) := by
      ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      have hre := re_fourier_coe_one (1 : ℤ) t
      simp only [Int.cast_one, mul_one] at hre
      rw [halfArcToUnitInterval_norm_eq, hre, halfArcToUnitInterval_def]; ring
    rw [hrew]
    exact ((IsRealTrigPoly.const 1 1).sub (isRealTrigPoly_re_fourier le_rfl)).const_mul (1 / 2)
  induction k with
  | zero => simpa using IsRealTrigPoly.const 0 1
  | succ m ih =>
    rcases ih with ⟨cf, hcf⟩; rcases h1 with ⟨cg, hcg⟩
    refine ⟨fun n ↦ ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        cf k * (if n - k ∈ Finset.Icc (-(1 : ℤ)) (1 : ℤ) then cg (n - k) else 0), fun x ↦ ?_⟩
    have hpow : (halfArcToUnitInterval ‖x‖) ^ (m + 1) =
        (halfArcToUnitInterval ‖x‖) ^ m * halfArcToUnitInterval ‖x‖ := by ring
    dsimp only at hcf hcg ⊢
    rw [hpow, Complex.ofReal_mul, hcf x, hcg x, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsub : (Finset.Icc (-(1 : ℤ)) (1 : ℤ)).image (fun j : ℤ ↦ k + j) ⊆
        Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) :=
      Finset.image_subset_iff.mpr fun j hj ↦ by
        rw [Finset.mem_Icc] at hk hj ⊢; push_cast; omega
    rw [← Finset.sum_subset hsub (fun n _ hnot ↦ by
        have hnot' : n - k ∉ Finset.Icc (-(1 : ℤ)) (1 : ℤ) := fun hmem ↦
          hnot (Finset.mem_image.mpr ⟨n - k, hmem, by omega⟩)
        simp only [hnot', ↓reduceIte, mul_zero, zero_mul])]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [add_sub_cancel_left, hj, ↓reduceIte, fourier_add]; ring

theorem isRealTrigPoly_comp_halfArcToUnitInterval (p : ℝ[X]) :
    IsRealTrigPoly p.natDegree
      (fun x : AddCircle (1 : ℝ) ↦ p.eval (halfArcToUnitInterval ‖x‖)) := by
  suffices ∀ K ≤ p.natDegree + 1, IsRealTrigPoly p.natDegree
      (fun x : AddCircle (1 : ℝ) ↦
        ∑ i ∈ Finset.range K, p.coeff i * (halfArcToUnitInterval ‖x‖) ^ i) by
    convert this (p.natDegree + 1) le_rfl using 1; ext x; simp [eval_eq_sum_range]
  intro K hK; induction K with
  | zero => simpa using IsRealTrigPoly.zero p.natDegree
  | succ m ih =>
    have hrew : (fun x : AddCircle (1 : ℝ) ↦
        ∑ i ∈ Finset.range (m + 1), p.coeff i * (halfArcToUnitInterval ‖x‖) ^ i) =
        fun x ↦ (∑ i ∈ Finset.range m, p.coeff i * (halfArcToUnitInterval ‖x‖) ^ i) +
          p.coeff m * (halfArcToUnitInterval ‖x‖) ^ m := by ext x; rw [Finset.sum_range_succ]
    rw [hrew]; have ihm := ih (Nat.le_of_succ_le hK)
    by_cases hm : p.coeff m = 0
    · simpa [hm] using ihm
    · exact ihm.add (((isRealTrigPoly_halfArcToUnitInterval_pow m).mono
        (le_natDegree_of_ne_zero hm)).const_mul (p.coeff m))

theorem even_real_trigPoly_eq_chebyshev_sum {N : ℕ} {g : AddCircle (1 : ℝ) → ℝ}
    (hg : IsRealTrigPoly N g) (hg_even : ∀ x : AddCircle (1 : ℝ), g (-x) = g x) :
    ∃ q : ℝ[X], q.natDegree ≤ N ∧
      ∀ t : ℝ, q.eval (halfArcToUnitInterval t) = g (t : AddCircle (1 : ℝ)) := by
  let c : ℤ → ℂ := fun n ↦ fourierCoeff (fun y : AddCircle (1 : ℝ) ↦ (g y : ℂ)) n
  have hc_neg : ∀ n : ℤ, c (-n) = c n := fun n ↦ by
    dsimp [c]; rw [fourierCoeff, fourierCoeff, ← volume_eq_haarAddCircle_one,
      ← isSymmetricCircleMeasure_volume.integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [hg_even y])
  have hc_real : ∀ n : ℤ, ((c n).re : ℂ) = c n := fun n ↦ by
    have hconj : starRingEnd ℂ (c (-n)) = c n := by
      dsimp [c]; rw [fourierCoeff, fourierCoeff, ← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp)
    rw [hc_neg] at hconj; have him := congrArg Complex.im hconj; simp only [Complex.conj_im] at him
    exact Complex.ext rfl (by simp; linarith)
  let a : ℕ → ℝ := fun k ↦ (if k = 0 then (1 : ℝ) else 2) * (c k).re
  let q : ℝ[X] := ∑ k ∈ Finset.range (N + 1),
    C (a k) * (Polynomial.Chebyshev.T ℝ k).comp (1 - 2 * X)
  refine ⟨q, Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_, fun t ↦ ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_comp, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have h12 : (1 - 2 * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    have hkm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Nat.mul_le_mul_left k h12).trans (by rw [mul_one]; exact hkm)
  · have harg : (1 - 2 * X : ℝ[X]).eval (halfArcToUnitInterval t) =
        Real.cos (2 * Real.pi * t) := by
      simp only [eval_sub, eval_one, eval_mul, eval_ofNat, eval_X, halfArcToUnitInterval_def]; ring
    have hq_ev : q.eval (halfArcToUnitInterval t) =
        ∑ k ∈ Finset.range (N + 1), a k * Real.cos (2 * Real.pi * k * t) := by
      simp only [q, eval_finsetSum, eval_mul, eval_C, eval_comp, harg,
        Polynomial.Chebyshev.T_real_cos]
      exact Finset.sum_congr rfl fun k _ ↦ by congr 2; push_cast; ring
    have hg_sum := congrArg Complex.re (hg.eq_sum_fourierCoeff (t : AddCircle (1 : ℝ)))
    simp only [Complex.ofReal_re, Complex.re_sum] at hg_sum
    have hterm : ∀ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (fourierCoeff (fun y : AddCircle (1 : ℝ) ↦ (g y : ℂ)) m *
          fourier m (t : AddCircle (1 : ℝ))).re = (c m).re * Real.cos (2 * Real.pi * m * t) :=
      fun m _ ↦ by
        change (c m * fourier m (t : AddCircle (1 : ℝ))).re =
          (c m).re * Real.cos (2 * Real.pi * m * t)
        rw [← hc_real m, Complex.re_ofReal_mul, Complex.ofReal_re, re_fourier_coe_one]
    rw [Finset.sum_congr rfl hterm] at hg_sum
    have hsum_eq : ∀ M : ℕ, ∑ k ∈ Finset.range (M + 1), a k * Real.cos (2 * Real.pi * k * t) =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c m).re * Real.cos (2 * Real.pi * m * t) := by
      intro M; induction M with
      | zero => simp [a, Finset.Icc_self]
      | succ M ih =>
        have hsplit : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
            insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ)
              (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Finset.sum_range_succ, ih, hsplit, Finset.sum_insert, Finset.sum_insert]
        · have hcre : (c (-((M + 1 : ℕ) : ℤ))).re = (c ((M + 1 : ℕ) : ℤ)).re :=
            congrArg Complex.re (hc_neg _)
          have hcos : Real.cos (2 * Real.pi * ((-((M + 1 : ℕ) : ℤ) : ℤ) : ℝ) * t) =
              Real.cos (2 * Real.pi * (((M + 1 : ℕ) : ℤ) : ℝ) * t) := by
            rw [← Real.cos_neg]; congr 1; push_cast; ring
          have haM : a (M + 1) = 2 * (c ((M + 1 : ℕ) : ℤ)).re := by simp [a]
          have hcos' : Real.cos (2 * Real.pi * ((M + 1 : ℕ) : ℝ) * t) =
              Real.cos (2 * Real.pi * (((M + 1 : ℕ) : ℤ) : ℝ) * t) := by push_cast; rfl
          rw [haM, hcre, hcos, hcos']; ring
        · simp only [Finset.mem_Icc]; omega
        · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hq_ev, hg_sum, hsum_eq N]

/-- **Equivalence with the polynomial problem** (`prop:equivalence-with-polynomial-problem`). -/
theorem polyBestSignRadius_eq_halfArcToUnitInterval_circleBestSignRadius
    {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    {ν : Measure (AddCircle (1 : ℝ))} (hν_symm : IsSymmetricCircleMeasure ν)
    (hν_arc : circleUpperHalfMeasure ν = μ.map unitIntervalToHalfArc) (N : ℕ) :
    polyBestSignRadius μ N =
      (1 - Real.cos (2 * Real.pi * circleBestSignRadius ν N)) / 2 := by
  rw [← halfArcToUnitInterval_def]
  have hT_meas : Measurable unitIntervalToHalfArc := by
    unfold unitIntervalToHalfArc; fun_prop
  have hν_fin : IsFiniteMeasure ν := by
    have h1 : circleUpperHalfMeasure ν univ = (1 / 2 : ℝ≥0∞) * ν univ := by
      rw [hν_symm.circleUpperHalfMeasure_eq, smul_apply, smul_eq_mul,
        Measure.map_apply continuous_norm.measurable MeasurableSet.univ]; simp
    rw [hν_arc, Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ] at h1
    have hmul_lt : (1 / 2 : ℝ≥0∞) * ν univ < ⊤ := h1 ▸ hμ.isFiniteMeasure.measure_univ_lt_top
    refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
    rw [htop, ENNReal.mul_top (by norm_num)] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  have hint_bridge : ∀ h : ℝ → ℝ, Continuous h →
      ∫ x, h (halfArcToUnitInterval ‖x‖) ∂ν = 2 * ∫ x, h x ∂μ := by
    intro h hh
    let g : AddCircle (1 : ℝ) → ℝ := fun x ↦ h (halfArcToUnitInterval ‖x‖)
    have hcont_h : Continuous halfArcToUnitInterval := by
      unfold halfArcToUnitInterval; fun_prop
    have hg_cont : Continuous g := hh.comp (hcont_h.comp continuous_norm)
    have hcomp_eq : (fun t : ℝ ↦ g (t : AddCircle (1 : ℝ))) =
        g ∘ (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) := rfl
    rw [hν_symm.integral_eq_two_mul_integral_circleUpperHalfMeasure_of_continuous
      (fun x ↦ by simp [g]) hg_cont, hν_arc, hcomp_eq,
      integral_map hT_meas.aemeasurable
        (hg_cont.comp (AddCircle.continuous_mk' 1)).aestronglyMeasurable]
    congr 1; refine integral_congr_ae ?_; filter_upwards [hμ.ae_mem_Icc] with x hx
    simp only [Function.comp_apply, QuotientAddGroup.mk'_apply, g, halfArcToUnitInterval_norm_eq,
      halfArcToUnitInterval_unitIntervalToHalfArc hx]
  have hr_mem : circleBestSignRadius ν N ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨circleBestSignRadius_nonneg ν N, circleBestSignRadius_le_half ν N⟩
  have hΩ_mem : polyBestSignRadius μ N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨polyBestSignRadius_nonneg μ N, polyBestSignRadius_le_one μ N⟩
  refine le_antisymm ?_ ?_
  · rw [halfArcToUnitInterval_le_iff hΩ_mem hr_mem, le_circleBestSignRadius_iff]
    intro g hg hne
    rw [← halfArcToUnitInterval_le_iff hΩ_mem
      ⟨lastSignChangeRadius_nonneg 0 g, lastSignChangeRadius_addCircle_le_half g⟩]
    rcases eq_or_lt_of_le (lastSignChangeRadius_addCircle_le_half g) with hr_half | hr_lt
    · rw [hr_half]
      have hval : halfArcToUnitInterval (1 / 2) = 1 := by
        rw [halfArcToUnitInterval_def]
        have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
        rw [this, Real.cos_pi]; ring
      rw [hval]; exact polyBestSignRadius_le_one μ N
    · let gEven : AddCircle (1 : ℝ) → ℝ := fun x ↦ (g x + g (-x)) / 2
      have hge_mem := evenPart_mem_circleSignUncertaintyClass hν_symm hg
      have hge_ne := evenPart_ne_zero_of_lastSignChangeRadius_lt_half hg.1 hne hr_lt
      obtain ⟨q, hq_deg, hq_eq⟩ := even_real_trigPoly_eq_chebyshev_sum hge_mem.1
        (fun x ↦ by rw [neg_neg, add_comm])
      have hge_comp : ∀ x : AddCircle (1 : ℝ), gEven x = q.eval (halfArcToUnitInterval ‖x‖) :=
        fun x ↦ by
          obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
          rw [halfArcToUnitInterval_norm_eq, hq_eq]
      have hq_ne : q ≠ 0 :=
        fun hq0 ↦ hge_ne (funext fun x ↦ by
          change gEven x = 0; rw [hge_comp x, hq0, eval_zero])
      have hq_int : ∫ x, q.eval x ∂μ ≤ 0 := by
        have hb := hint_bridge (fun x ↦ q.eval x) q.continuous
        have hfun : (fun x : AddCircle (1 : ℝ) ↦ q.eval (halfArcToUnitInterval ‖x‖)) = gEven :=
          funext fun x ↦ (hge_comp x).symm
        rw [hfun] at hb; linarith [hge_mem.2.2]
      have hrad_q : unitIntervalRadius q ≤ halfArcToUnitInterval (lastSignChangeRadius 0 g) := by
        have hge_r_mem : lastSignChangeRadius 0 gEven ∈ Set.Icc (0 : ℝ) (1 / 2) :=
          ⟨lastSignChangeRadius_nonneg 0 gEven, lastSignChangeRadius_addCircle_le_half gEven⟩
        have hrad_ge_le :
            unitIntervalRadius q ≤ halfArcToUnitInterval (lastSignChangeRadius 0 gEven) := by
          refine unitIntervalRadius_le_of_lt (halfArcToUnitInterval_mem_Icc _).1 fun x hx ↦ ?_
          have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(halfArcToUnitInterval_mem_Icc _).1.trans hx.1.le, hx.2⟩
          have hT_gt : lastSignChangeRadius 0 gEven < unitIntervalToHalfArc x := by
            by_contra hle; push Not at hle
            linarith [(halfArcToUnitInterval_le_iff hx_Icc hge_r_mem).mpr hle, hx.1]
          have hnorm_T :
              ‖(unitIntervalToHalfArc x : AddCircle (1 : ℝ))‖ = unitIntervalToHalfArc x := by
            have hTm := unitIntervalToHalfArc_mem_Icc hx_Icc
            rw [norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith [hTm.1], hTm.2⟩),
              abs_of_nonneg hTm.1]
          have hpos := nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle gEven)
            (x := (unitIntervalToHalfArc x : AddCircle (1 : ℝ)))
            (by simpa [dist_zero_left, hnorm_T] using hT_gt)
          have hqx : q.eval x = gEven (unitIntervalToHalfArc x : AddCircle (1 : ℝ)) := by
            simpa [halfArcToUnitInterval_unitIntervalToHalfArc hx_Icc] using
              hq_eq (unitIntervalToHalfArc x)
          rwa [hqx]
        have hcos_mono : halfArcToUnitInterval (lastSignChangeRadius 0 gEven) ≤
            halfArcToUnitInterval (lastSignChangeRadius 0 g) := by
          rw [halfArcToUnitInterval_def, halfArcToUnitInterval_def]
          have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi
            (mul_nonneg (by positivity) (lastSignChangeRadius_nonneg 0 gEven))
            (by nlinarith [lastSignChangeRadius_addCircle_le_half g, Real.pi_pos])
            (mul_le_mul_of_nonneg_left (lastSignChangeRadius_evenPart_le g)
              (by positivity : 0 ≤ 2 * Real.pi))
          linarith
        exact hrad_ge_le.trans hcos_mono
      exact (polyBestSignRadius_le
        (mem_polySignUncertaintyClass_iff_of_unitInterval.mpr ⟨hq_deg, hq_int⟩) hq_ne).trans hrad_q
  · rw [le_polyBestSignRadius_iff]
    intro p hp hp_ne
    let f : AddCircle (1 : ℝ) → ℝ := fun x ↦ p.eval (halfArcToUnitInterval ‖x‖)
    have hf_trig : IsRealTrigPoly N f := (isRealTrigPoly_comp_halfArcToUnitInterval p).mono hp.1
    have hf_int : ∫ x, f x ∂ν ≤ 0 := by
      rw [hint_bridge (fun x ↦ p.eval x) p.continuous]; linarith [hp.2.2]
    have hf_ne : f ≠ 0 := fun hf0 ↦ hp_ne (Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.Ioo_infinite zero_lt_one).mono fun x hx ↦ by
        have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
        have h0 := congrFun hf0 (unitIntervalToHalfArc x : AddCircle (1 : ℝ))
        dsimp [f] at h0
        rwa [halfArcToUnitInterval_norm_eq,
          halfArcToUnitInterval_unitIntervalToHalfArc hx_Icc] at h0))
    have hrp_mem : unitIntervalRadius p ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨unitIntervalRadius_nonneg p, unitIntervalRadius_le_one p⟩
    have hf_rad : lastSignChangeRadius 0 f ≤ unitIntervalToHalfArc (unitIntervalRadius p) := by
      refine lastSignChangeRadius_le_of_lt (unitIntervalToHalfArc_mem_Icc hrp_mem).1 fun x hx ↦ ?_
      rw [dist_zero_left] at hx
      have hnorm_mem : ‖x‖ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨norm_nonneg x, norm_le_half x⟩
      have hle_p : unitIntervalRadius p ≤ halfArcToUnitInterval ‖x‖ :=
        (halfArcToUnitInterval_le_iff hrp_mem hnorm_mem).mpr hx.le
      have hx_gt : unitIntervalRadius p < halfArcToUnitInterval ‖x‖ :=
        lt_of_le_of_ne hle_p fun heq ↦ by
          have hT := congrArg unitIntervalToHalfArc heq
          rw [unitIntervalToHalfArc_halfArcToUnitInterval hnorm_mem] at hT; linarith
      exact nonneg_of_unitIntervalRadius_lt (halfArcToUnitInterval_mem_Icc ‖x‖).2 hx_gt
    have hc_le := (circleBestSignRadius_le
      (mem_circleSignUncertaintyClass_iff_of_addCircle.mpr ⟨hf_trig, hf_int⟩) hf_ne).trans hf_rad
    have hTm := unitIntervalToHalfArc_mem_Icc hrp_mem
    have hcos_le : Real.cos (2 * Real.pi * unitIntervalToHalfArc (unitIntervalRadius p)) ≤
        Real.cos (2 * Real.pi * circleBestSignRadius ν N) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) hr_mem.1)
        (by nlinarith [hTm.2, Real.pi_pos]) (mul_le_mul_of_nonneg_left hc_le (by positivity))
    have hmono_half : halfArcToUnitInterval (circleBestSignRadius ν N) ≤
        halfArcToUnitInterval (unitIntervalToHalfArc (unitIntervalRadius p)) := by
      rw [halfArcToUnitInterval_def, halfArcToUnitInterval_def]; linarith
    rwa [halfArcToUnitInterval_unitIntervalToHalfArc hrp_mem] at hmono_half

/-! ### Polynomial reduction lemma (`lem:polynomial-reduction`) -/

private lemma natDegree_add_eq_of_pos_leadingCoeff {p q : ℝ[X]}
    (hp_lc : 0 < p.leadingCoeff) (hq_lc : 0 < q.leadingCoeff) :
    (p + q).natDegree = max p.natDegree q.natDegree ∧ 0 < (p + q).leadingCoeff := by
  rcases Nat.lt_trichotomy p.natDegree q.natDegree with hlt | heq | hgt
  · have hdeg := natDegree_add_eq_right_of_natDegree_lt hlt
    rw [hdeg, max_eq_right hlt.le]; refine ⟨rfl, ?_⟩
    rw [leadingCoeff, hdeg, coeff_add, coeff_eq_zero_of_natDegree_lt hlt, zero_add]; exact hq_lc
  · have hsum_coeff : p.coeff (max p.natDegree q.natDegree) +
        q.coeff (max p.natDegree q.natDegree) ≠ 0 := by
      rw [max_eq_left heq.ge, heq]; rw [leadingCoeff] at hp_lc hq_lc
      have : 0 < p.coeff q.natDegree := heq ▸ hp_lc
      linarith
    have hdeg : (p + q).natDegree = max p.natDegree q.natDegree :=
      le_antisymm (natDegree_add_le p q)
        (le_natDegree_of_ne_zero (by rw [coeff_add]; exact hsum_coeff))
    refine ⟨hdeg, ?_⟩
    rw [leadingCoeff, hdeg, coeff_add, max_eq_left heq.ge, heq]; rw [leadingCoeff] at hp_lc hq_lc
    have : 0 < p.coeff q.natDegree := heq ▸ hp_lc
    linarith
  · have hdeg := natDegree_add_eq_left_of_natDegree_lt hgt
    rw [hdeg, max_eq_left hgt.le]; refine ⟨rfl, ?_⟩
    rw [leadingCoeff, hdeg, coeff_add, coeff_eq_zero_of_natDegree_lt hgt, add_zero]; exact hp_lc

private lemma exists_nonneg_div_X_sub_C_aux (r : ℝ) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (t : Fin n → ℝ), StrictMono t → (∀ k : Fin n, t k < r) →
      ∃ Q R : ℝ[X], 0 < Q.leadingCoeff ∧ 0 < R.leadingCoeff ∧
        (∀ x : ℝ, 0 ≤ Q.eval x) ∧ (∀ x : ℝ, 0 ≤ R.eval x) ∧
        ∏ k : Fin n, (X - C (t k)) = (X - C r) * Q + R ∧
        Q.natDegree = (if Odd n then n - 1 else n - 2) ∧
        R.natDegree = (if Odd n then n - 1 else n)
  | 0, hn, _, _, _ => absurd hn (by omega)
  | 1, _, t, _, htr =>
    ⟨1, C (r - t 0), by simp, by rw [leadingCoeff_C]; exact sub_pos.mpr (htr 0),
      fun _ ↦ by simp, fun _ ↦ by simp [sub_nonneg.mpr (htr 0).le], by simp, by simp, by simp⟩
  | 2, _, t, _, htr => by
    let c : ℝ := 2 * r - t 0 - t 1
    let d : ℝ := (r - t 0) * (r - t 1)
    have hc : 0 < c := by dsimp [c]; linarith [htr 0, htr 1]
    have hd : 0 < d := mul_pos (sub_pos.mpr (htr 0)) (sub_pos.mpr (htr 1))
    let R : ℝ[X] := (X - C r) ^ 2 + C d
    have hR_mon : R.Monic := ((monic_X_sub_C r).pow 2).add_of_left
      (by rw [degree_pow, degree_X_sub_C]; exact degree_C_le.trans_lt (by decide))
    refine ⟨C c, R, by rw [leadingCoeff_C]; exact hc,
      by rw [hR_mon.leadingCoeff]; exact zero_lt_one,
      fun _ ↦ by simp [hc.le],
      fun x ↦ by simp only [R, eval_add, eval_pow, eval_sub, eval_X, eval_C]; positivity,
      by simp only [Fin.prod_univ_two, R, c, d, map_sub, map_mul, map_ofNat]; ring, by simp, ?_⟩
    have h1 : ((X - C r) ^ 2 : ℝ[X]).natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h1, natDegree_C]; decide), h1]; simp
  | m + 3, _, t, hmono, htr => by
    let n : ℕ := m + 1
    obtain ⟨Q₀, R₀, hQ₀_lc, hR₀_lc, hQ₀_nn, hR₀_nn, hP₀, hQ₀_deg, hR₀_deg⟩ :=
      exists_nonneg_div_X_sub_C_aux r n (by omega) (fun k ↦ t ⟨k.1, by omega⟩)
        (fun i j hij ↦ hmono hij) (fun k ↦ htr _)
    have hQ₀_ne : Q₀ ≠ 0 := fun h ↦ by simp [h] at hQ₀_lc
    have hR₀_ne : R₀ ≠ 0 := fun h ↦ by simp [h] at hR₀_lc
    let a : ℝ := t ⟨m + 1, by omega⟩
    let b : ℝ := t ⟨m + 2, by omega⟩
    have ha : a < r := htr _
    have hb : b < r := htr _
    let c : ℝ := 2 * r - a - b
    let d : ℝ := (r - a) * (r - b)
    have hc : 0 < c := by dsimp [c]; linarith
    have hd : 0 < d := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
    let sqR : ℝ[X] := (X - C r) ^ 2
    have hsq_mon : sqR.Monic := (monic_X_sub_C r).pow 2
    have hsq_deg : sqR.natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C]
    let Q : ℝ[X] := sqR * Q₀ + (C d * Q₀ + C c * R₀)
    let R : ℝ[X] := C c * (sqR * Q₀) + (sqR + C d) * R₀
    have hsqQ_lc : 0 < (sqR * Q₀).leadingCoeff := by
      rw [leadingCoeff_mul, hsq_mon.leadingCoeff, one_mul]; exact hQ₀_lc
    have hsqQ_deg : (sqR * Q₀).natDegree = Q₀.natDegree + 2 := by
      rw [natDegree_mul hsq_mon.ne_zero hQ₀_ne, hsq_deg, add_comm]
    have hdQ_lc : 0 < (C d * Q₀).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C]; exact mul_pos hd hQ₀_lc
    have hcR_lc : 0 < (C c * R₀).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C]; exact mul_pos hc hR₀_lc
    have hsum1 := natDegree_add_eq_of_pos_leadingCoeff hdQ_lc hcR_lc
    have hsumQ := natDegree_add_eq_of_pos_leadingCoeff hsqQ_lc hsum1.2
    have hcsqQ_lc : 0 < (C c * (sqR * Q₀)).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C]; exact mul_pos hc hsqQ_lc
    have hsqd_mon : (sqR + C d).Monic := hsq_mon.add_of_left
      (by rw [degree_eq_natDegree hsq_mon.ne_zero, hsq_deg]; exact degree_C_le.trans_lt (by decide))
    have hsqd_deg : (sqR + C d).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hsq_deg, natDegree_C]; decide), hsq_deg]
    have hsqdR_lc : 0 < ((sqR + C d) * R₀).leadingCoeff := by
      rw [leadingCoeff_mul, hsqd_mon.leadingCoeff, one_mul]; exact hR₀_lc
    have hsumR := natDegree_add_eq_of_pos_leadingCoeff hcsqQ_lc hsqdR_lc
    have hprod_split : ∏ k : Fin (m + 3), (X - C (t k)) =
        (∏ k : Fin n, (X - C (t ⟨k.1, by omega⟩))) * ((X - C a) * (X - C b)) := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]; rfl
    have hquad : (X - C a) * (X - C b) = sqR + C c * (X - C r) + C d := by
      simp only [sqR, c, d, map_sub, map_mul, map_ofNat]; ring
    refine ⟨Q, R, hsumQ.2, hsumR.2, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_, ?_⟩
    · simp only [Q, sqR, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      have h1 := mul_nonneg (sq_nonneg (x - r)) (hQ₀_nn x)
      have h2 := mul_nonneg hd.le (hQ₀_nn x)
      have h3 := mul_nonneg hc.le (hR₀_nn x)
      linarith
    · simp only [R, sqR, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      have h1 := mul_nonneg hc.le (mul_nonneg (sq_nonneg (x - r)) (hQ₀_nn x))
      have h2 := mul_nonneg (add_nonneg (sq_nonneg (x - r)) hd.le) (hR₀_nn x)
      linarith
    · rw [hprod_split, hP₀, hquad]; dsimp [Q, R]; ring
    · have hQ_eq : Q.natDegree = max (Q₀.natDegree + 2) (max Q₀.natDegree R₀.natDegree) := by
        dsimp only [Q]
        rw [hsumQ.1, hsqQ_deg, hsum1.1, natDegree_C_mul hd.ne', natDegree_C_mul hc.ne']
      rw [hQ_eq, hQ₀_deg, hR₀_deg]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have ho1 : Odd (k + k + 3) := ⟨k + 1, by omega⟩
        have ho2 : Odd n := ⟨k, by dsimp [n]; omega⟩
        split_ifs
        dsimp [n]; omega
      · have hno1 : ¬Odd (2 * k + 1 + 3) :=
          Nat.not_odd_iff_even.mpr ⟨k + 2, by omega⟩
        have hno2 : ¬Odd n := Nat.not_odd_iff_even.mpr ⟨k + 1, by dsimp [n]; omega⟩
        split_ifs
        dsimp [n]; omega
    · have hR_eq : R.natDegree = max (Q₀.natDegree + 2) (R₀.natDegree + 2) := by
        dsimp only [R]
        rw [hsumR.1, natDegree_C_mul hc.ne', hsqQ_deg,
          natDegree_mul hsqd_mon.ne_zero hR₀_ne, hsqd_deg, add_comm 2 R₀.natDegree]
      rw [hR_eq, hQ₀_deg, hR₀_deg]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have ho1 : Odd (k + k + 3) := ⟨k + 1, by omega⟩
        have ho2 : Odd n := ⟨k, by dsimp [n]; omega⟩
        split_ifs
        dsimp [n]; omega
      · have hno1 : ¬Odd (2 * k + 1 + 3) :=
          Nat.not_odd_iff_even.mpr ⟨k + 2, by omega⟩
        have hno2 : ¬Odd n := Nat.not_odd_iff_even.mpr ⟨k + 1, by dsimp [n]; omega⟩
        split_ifs
        dsimp [n]; omega

/-- **Polynomial reduction lemma** (`lem:polynomial-reduction`). -/
theorem exists_nonneg_div_X_sub_C_of_prod_X_sub_C {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℝ)
    (ht_mono : StrictMono t) (_ht_nonneg : ∀ k : Fin n, 0 ≤ t k)
    (_ht_lt_one : ∀ k : Fin n, t k < 1) {r : ℝ} (hr : t ⟨n - 1, by omega⟩ < r) :
    ∃ Q R : ℝ[X], Q ≠ 0 ∧ R ≠ 0 ∧
      (∀ x : ℝ, 0 ≤ Q.eval x) ∧ (∀ x : ℝ, 0 ≤ R.eval x) ∧
      ∏ k : Fin n, (X - C (t k)) = (X - C r) * Q + R ∧
      Q.natDegree = (if Odd n then n - 1 else n - 2) ∧
      R.natDegree = (if Odd n then n - 1 else n) := by
  obtain ⟨Q, R, hQ_lc, hR_lc, hQ_nn, hR_nn, heq, hQ_deg, hR_deg⟩ :=
    exists_nonneg_div_X_sub_C_aux r n hn t ht_mono fun k ↦
      (ht_mono.monotone (by change k.1 ≤ n - 1; omega)).trans_lt hr
  exact ⟨Q, R, fun h ↦ by simp [h] at hQ_lc, fun h ↦ by simp [h] at hR_lc,
    hQ_nn, hR_nn, heq, hQ_deg, hR_deg⟩

/-! ### Reduction to single sign change and integral ratios -/

/-- Any nonzero polynomial nonnegative on `(a, b)` has even root multiplicity at every interior
point `y ∈ (a, b)`. -/
theorem even_rootMultiplicity_of_nonneg_on_Ioo {p : ℝ[X]} (hp_ne : p ≠ 0) {a b : ℝ}
    (hp_nn : ∀ x ∈ Set.Ioo a b, 0 ≤ p.eval x) {y : ℝ} (hy : y ∈ Set.Ioo a b) :
    Even (p.rootMultiplicity y) := by
  by_contra hnot
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnot
  obtain ⟨w, hpw, hwdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp_ne y
  have hw_ne : w.eval y ≠ 0 := fun h0 ↦ hwdvd (dvd_iff_isRoot.mpr h0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (w.continuous.continuousAt (x := y))
    (|w.eval y| / 2) (half_pos (abs_pos.mpr hw_ne))
  rcases lt_or_gt_of_ne hw_ne with hw_neg | hw_pos
  · let x : ℝ := min ((y + b) / 2) (y + δ / 2)
    have hx_gt : y < x := lt_min (by linarith [hy.2]) (by linarith)
    have hval := hδ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx_gt)]
      have : x ≤ y + δ / 2 := min_le_right _ _; linarith)
    rw [Real.dist_eq, abs_of_neg hw_neg] at hval
    have hwy : w.eval x < 0 := by linarith [le_abs_self (w.eval x - w.eval y)]
    have hpx : p.eval x < 0 := by
      rw [hpw, hk, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      have hpow : (x - y) ^ (2 * k + 1) = ((x - y) ^ 2) ^ k * (x - y) := by
        rw [pow_succ, ← pow_mul, mul_comm 2 k, pow_mul]
      rw [hpow]; exact mul_neg_of_pos_of_neg
        (mul_pos (pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_gt.ne')) k)
          (sub_pos.mpr hx_gt)) hwy
    linarith [hp_nn x ⟨hy.1.trans hx_gt, (min_le_left _ _).trans_lt (by linarith [hy.2])⟩]
  · let x : ℝ := max ((a + y) / 2) (y - δ / 2)
    have hx_lt : x < y := max_lt (by linarith [hy.1]) (by linarith)
    have hval := hδ (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
      have : y - δ / 2 ≤ x := le_max_right _ _; linarith)
    rw [Real.dist_eq, abs_of_pos hw_pos] at hval
    have hwy : 0 < w.eval x := by linarith [neg_le_abs (w.eval x - w.eval y)]
    have hpx : p.eval x < 0 := by
      rw [hpw, hk, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      have hpow : (x - y) ^ (2 * k + 1) = ((x - y) ^ 2) ^ k * (x - y) := by
        rw [pow_succ, ← pow_mul, mul_comm 2 k, pow_mul]
      rw [hpow]; exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_lt.ne)) k)
          (sub_neg.mpr hx_lt)) hwy
    linarith [hp_nn x ⟨(le_max_left _ _).trans_lt' (by linarith [hy.1]), hx_lt.trans hy.2⟩]

private lemma nonneg_on_Icc_of_Ioo {g : ℝ[X]} (hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g.eval x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g.eval x := by
  have hcl : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]
  exact fun x hx ↦ (isClosed_Ici.preimage g.continuous).closure_subset_iff.mpr hIoo (hcl hx)

private lemma pos_on_Ioo_of_ne_zero {R : ℝ[X]} (hR_no : ∀ x ∈ Set.Ioo (0 : ℝ) 1, R.eval x ≠ 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hx₀_pos : 0 < R.eval x₀) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < R.eval x := by
  intro x hx; by_contra hle; push Not at hle
  have hlt : R.eval x < 0 := lt_of_le_of_ne hle (hR_no x hx)
  rcases le_total x x₀ with hxx₀ | hx₀x
  · obtain ⟨c, hc, hce⟩ :=
      intermediate_value_Icc hxx₀ R.continuous.continuousOn ⟨hlt.le, hx₀_pos.le⟩
    exact hR_no c ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hx₀.2⟩ hce
  · obtain ⟨c, hc, hce⟩ :=
      intermediate_value_Icc' hx₀x R.continuous.continuousOn ⟨hlt.le, hx₀_pos.le⟩
    exact hR_no c ⟨lt_of_lt_of_le hx₀.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩ hce

private lemma nonneg_on_Icc_of_even_rootMultiplicity_Ioo {g : ℝ[X]} (hg_ne : g ≠ 0)
    (heven : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Even (g.rootMultiplicity t))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hx₀_pos : 0 < g.eval x₀) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g.eval x := by
  classical
  obtain ⟨u, hgu, _, huroots⟩ := g.exists_prod_multiset_X_sub_C_mul
  have hgfac : g = (∏ t ∈ g.roots.toFinset, (X - C t) ^ g.rootMultiplicity t) * u := by
    rw [← prod_multiset_root_eq_finset_root, hgu]
  have hu_ne : u ≠ 0 := fun hu0 ↦ hg_ne (by rw [hgfac, hu0, mul_zero])
  let A : Finset ℝ := g.roots.toFinset.filter (fun t ↦ t ∈ Set.Ioo (0 : ℝ) 1)
  let B : Finset ℝ := g.roots.toFinset.filter (fun t ↦ t ∉ Set.Ioo (0 : ℝ) 1)
  let P_A : ℝ[X] := ∏ t ∈ A, (X - C t) ^ g.rootMultiplicity t
  let R : ℝ[X] := (∏ t ∈ B, (X - C t) ^ g.rootMultiplicity t) * u
  have hg_AR : g = P_A * R := by
    rw [hgfac, ← Finset.filter_union_filter_not_eq (fun t ↦ t ∈ Set.Ioo (0 : ℝ) 1) g.roots.toFinset,
      Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _), mul_assoc]
  have hPA_nn : ∀ x : ℝ, 0 ≤ P_A.eval x := fun x ↦ by
    simp only [P_A, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_nonneg fun t ht ↦ (heven t (Finset.mem_filter.mp ht).2).pow_nonneg (x - t)
  have hR_no : ∀ x ∈ Set.Ioo (0 : ℝ) 1, R.eval x ≠ 0 := by
    intro x hx hRx
    simp only [R, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C] at hRx
    rcases mul_eq_zero.mp hRx with hB0 | hu0
    · obtain ⟨t, htB, ht0⟩ := Finset.prod_eq_zero_iff.mp hB0
      have hxt : x = t := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ht0)
      subst hxt; exact (Finset.mem_filter.mp htB).2 hx
    · have hmem : x ∈ u.roots := (mem_roots hu_ne).mpr hu0
      rw [huroots] at hmem; exact Multiset.notMem_zero x hmem
  have hR_x₀_pos : 0 < R.eval x₀ := by
    rw [hg_AR, eval_mul] at hx₀_pos
    exact ((mul_pos_iff.mp hx₀_pos).resolve_right
      (fun h ↦ absurd (hPA_nn x₀) (not_le.mpr h.1))).2
  exact nonneg_on_Icc_of_Ioo fun x hx ↦ by
    rw [hg_AR, eval_mul]
    exact mul_nonneg (hPA_nn x) (pos_on_Ioo_of_ne_zero hR_no hx₀ hR_x₀_pos x hx).le

private lemma rootMultiplicity_prod_X_sub_C_finset (S : Finset ℝ) (t : ℝ) :
    (∏ a ∈ S, (X - C a)).rootMultiplicity t = if t ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hne : (X - C a) * ∏ b ∈ S, (X - C b) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero a) (monic_prod_X_sub_C id S).ne_zero
    rw [Finset.prod_insert ha, rootMultiplicity_mul hne, rootMultiplicity_X_sub_C, ih]
    by_cases hta : t = a
    · subst hta; simp [ha]
    · simp [hta]

/-- Factor any nonzero polynomial `p` with `0 < unitIntervalRadius p < 1` above `(X - C r) * s`
on `[0, 1]` where `s ≥ 0` on `[0, 1]` and `deg((X - C r) * s) ≤ deg(p)`. -/
theorem factor_single_sign_change_of_unitIntervalRadius_lt_one {p : ℝ[X]} (hp_ne : p ≠ 0)
    (hr_pos : 0 < unitIntervalRadius p) (hr_lt : unitIntervalRadius p < 1) :
    ∃ s : ℝ[X], s ≠ 0 ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s.eval x) ∧
      ((X - C (unitIntervalRadius p)) * s).natDegree ≤ p.natDegree ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ((X - C (unitIntervalRadius p)) * s).eval x ≤ p.eval x := by
  classical
  let r : ℝ := unitIntervalRadius p
  have hr_nonneg : 0 ≤ r := unitIntervalRadius_nonneg p
  let S : Finset ℝ :=
    p.roots.toFinset.filter (fun t ↦ t ∈ Set.Ico (0 : ℝ) r ∧ Odd (p.rootMultiplicity t))
  let F_S : ℝ[X] := ∏ t ∈ S, (X - C t)
  have hFS_mon : F_S.Monic := monic_prod_X_sub_C id S
  have hFS_dvd : F_S ∣ p := Finset.prod_dvd_of_coprime
    (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit)
    (fun t ht ↦ dvd_iff_isRoot.mpr ((mem_roots hp_ne).mp
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp ht).1)))
  have hFS_mult : ∀ t : ℝ, F_S.rootMultiplicity t = if t ∈ S then 1 else 0 :=
    rootMultiplicity_prod_X_sub_C_finset S
  obtain ⟨x₀, hx₀_Ioo, hx₀_not⟩ :=
    ((Set.Ioo_infinite hr_lt).sdiff p.roots.toFinset.finite_toSet).nonempty
  have hx₀_p_pos : 0 < p.eval x₀ := lt_of_le_of_ne
    (nonneg_of_unitIntervalRadius_lt hx₀_Ioo.2.le hx₀_Ioo.1) fun h0 ↦
      hx₀_not (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hp_ne).mpr h0.symm)))
  have hx₀_FS_pos : 0 < F_S.eval x₀ := by
    simp only [F_S, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_pos fun t ht ↦ by linarith [(Finset.mem_filter.mp ht).2.1.2, hx₀_Ioo.1]
  let k : ℕ := if Odd (p.rootMultiplicity r) then 1 else 0
  have hk_dvd : (X - C r) ^ k * F_S ∣ p := by
    by_cases hr_odd : Odd (p.rootMultiplicity r)
    · simp only [k, hr_odd, ↓reduceIte, pow_one]
      have hr_dvd : X - C r ∣ p := dvd_iff_isRoot.mpr ((rootMultiplicity_pos hp_ne).mp
        (by obtain ⟨m, hm⟩ := hr_odd; omega))
      refine (IsCoprime.prod_right fun t ht ↦ isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr (Finset.mem_filter.mp ht).2.1.2.ne').isUnit).mul_dvd hr_dvd hFS_dvd
    · simp only [k, hr_odd, ↓reduceIte, pow_zero, one_mul]; exact hFS_dvd
  obtain ⟨p₀, hp₀⟩ := hk_dvd
  have hfac_ne : ((X - C r) ^ k * F_S) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (X_sub_C_ne_zero r)) hFS_mon.ne_zero
  have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ hp_ne (by rw [hp₀, h0, mul_zero])
  have hp₀_even : ∀ y ∈ Set.Ioo (0 : ℝ) 1, Even (p₀.rootMultiplicity y) := by
    intro y hy
    have hpow_mult : ((X - C r) ^ k).rootMultiplicity y = k * (X - C r).rootMultiplicity y := by
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m (X_sub_C_ne_zero r))
          (X_sub_C_ne_zero r)), ihm, add_mul, one_mul]
    have hm_eq := congrArg (fun q : ℝ[X] ↦ q.rootMultiplicity y) hp₀
    rw [rootMultiplicity_mul (hp₀ ▸ hp_ne), rootMultiplicity_mul hfac_ne,
      hpow_mult, rootMultiplicity_X_sub_C, hFS_mult] at hm_eq
    rcases lt_trichotomy y r with hyr | rfl | hyr
    · have hyS : y ∈ S ↔ Odd (p.rootMultiplicity y) := by
        simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp_ne,
          ← rootMultiplicity_pos hp_ne]
        exact ⟨fun h ↦ h.2.2, fun ho ↦ ⟨by obtain ⟨m, hm⟩ := ho; omega, ⟨hy.1.le, hyr⟩, ho⟩⟩
      by_cases ho : Odd (p.rootMultiplicity y)
      · have hyS' := hyS.mpr ho; simp only [hyr.ne, ↓reduceIte, hyS', mul_zero, zero_add] at hm_eq
        obtain ⟨m, hm⟩ := ho; exact ⟨m, by omega⟩
      · have hyS' : y ∉ S := fun h ↦ ho (hyS.mp h)
        simp only [hyr.ne, ↓reduceIte, hyS', mul_zero, add_zero] at hm_eq
        obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho; exact ⟨m, by omega⟩
    · have hyS' : r ∉ S := fun h ↦ lt_irrefl r (Finset.mem_filter.mp h).2.1.2
      simp only [↓reduceIte, hyS', mul_one, add_zero] at hm_eq
      by_cases hr_odd : Odd (p.rootMultiplicity r)
      · simp only [k, hr_odd, ↓reduceIte] at hm_eq; obtain ⟨m, hm⟩ := hr_odd; exact ⟨m, by omega⟩
      · simp only [k, hr_odd, ↓reduceIte] at hm_eq
        obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hr_odd; exact ⟨m, by omega⟩
    · have hyS' : y ∉ S := fun h ↦ by linarith [(Finset.mem_filter.mp h).2.1.2]
      have ho := even_rootMultiplicity_of_nonneg_on_Ioo hp_ne
        (fun z hz ↦ nonneg_of_unitIntervalRadius_lt hz.2.le hz.1) ⟨hyr, hy.2⟩
      simp only [hyr.ne', ↓reduceIte, hyS', mul_zero, add_zero] at hm_eq
      obtain ⟨m, hm⟩ := ho; exact ⟨m, by omega⟩
  have hp₀_x₀_pos : 0 < p₀.eval x₀ := by
    have hev := congrArg (eval x₀) hp₀
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hev
    rw [hev] at hx₀_p_pos
    exact ((mul_pos_iff.mp hx₀_p_pos).resolve_right
      (fun h ↦ absurd (mul_pos (pow_pos (sub_pos.mpr hx₀_Ioo.1) k) hx₀_FS_pos)
        (not_lt.mpr h.1.le))).2
  have hp₀_nn := nonneg_on_Icc_of_even_rootMultiplicity_Ioo hp₀_ne hp₀_even
    ⟨hr_nonneg.trans_lt hx₀_Ioo.1, hx₀_Ioo.2⟩ hp₀_x₀_pos
  have hFS_deg : F_S.natDegree = S.card := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · by_cases hr_odd : Odd (p.rootMultiplicity r)
    · have hp_eq : p = (X - C r) * p₀ := by simpa [k, hr_odd, F_S, hS_empty] using hp₀
      exact ⟨p₀, hp₀_ne, hp₀_nn, by rw [← hp_eq], fun x _ ↦ by rw [← hp_eq]⟩
    · have hp_eq : p = p₀ := by simpa [k, hr_odd, F_S, hS_empty] using hp₀
      have hr0 : r = 0 := le_antisymm (unitIntervalRadius_le_of_lt le_rfl fun x hx ↦
        hp_eq ▸ hp₀_nn x ⟨hx.1.le, hx.2⟩) hr_nonneg
      exact absurd hr0 hr_pos.ne'
  · let t : Fin S.card → ℝ := S.orderEmbOfFin rfl
    have ht_mono : StrictMono t := (S.orderEmbOfFin rfl).strictMono
    have ht_mem : ∀ i : Fin S.card, t i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S rfl i
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    have himg : Finset.univ.image t = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ ↦ ht_mem i)
        (by rw [Finset.card_image_of_injective _ ht_mono.injective, Finset.card_univ,
          Fintype.card_fin])
    have hprod_t : ∏ i : Fin S.card, (X - C (t i)) = F_S := by
      rw [← Finset.prod_image (s := Finset.univ) (f := fun a ↦ X - C a) (g := t)
        (fun _ _ _ _ hij ↦ ht_mono.injective hij), himg]
    obtain ⟨Q, R, hQ_ne, hR_ne, hQ_nn, hR_nn, hdiv, hQ_deg, hR_deg⟩ :=
      exists_nonneg_div_X_sub_C_of_prod_X_sub_C hS_pos t ht_mono
        (fun i ↦ (Finset.mem_filter.mp (ht_mem i)).2.1.1)
        (fun i ↦ ((Finset.mem_filter.mp (ht_mem i)).2.1.2).trans hr_lt)
        ((Finset.mem_filter.mp (ht_mem _)).2.1.2)
    rw [hprod_t] at hdiv
    by_cases hr_odd : Odd (p.rootMultiplicity r)
    · have hp_eq : p = (X - C r) * F_S * p₀ := by simpa [k, hr_odd] using hp₀
      refine ⟨R * p₀, mul_ne_zero hR_ne hp₀_ne,
        fun x hx ↦ by rw [eval_mul]; exact mul_nonneg (hR_nn x) (hp₀_nn x hx), ?_, fun x hx ↦ ?_⟩
      · have hp_deg : p.natDegree = 1 + S.card + p₀.natDegree := by
          rw [hp_eq, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero r) hFS_mon.ne_zero) hp₀_ne,
            natDegree_mul (X_sub_C_ne_zero r) hFS_mon.ne_zero, natDegree_X_sub_C, hFS_deg]
        rw [natDegree_mul (X_sub_C_ne_zero r) (mul_ne_zero hR_ne hp₀_ne),
          natDegree_mul hR_ne hp₀_ne, natDegree_X_sub_C]
        have hR_le : R.natDegree ≤ S.card := by rw [hR_deg]; split_ifs <;> omega
        omega
      · have hp_decomp : p = (X - C r) ^ 2 * Q * p₀ + (X - C r) * (R * p₀) := by
          rw [hp_eq, hdiv]; ring
        have hnn : 0 ≤ ((X - C r) ^ 2 * Q * p₀).eval x := by
          simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (hQ_nn x)) (hp₀_nn x hx)
        have hsum : p.eval x = ((X - C r) ^ 2 * Q * p₀).eval x + ((X - C r) * (R * p₀)).eval x :=
          by rw [← eval_add, ← hp_decomp]
        linarith
    · have hp_eq : p = F_S * p₀ := by simpa [k, hr_odd] using hp₀
      refine ⟨Q * p₀, mul_ne_zero hQ_ne hp₀_ne,
        fun x hx ↦ by rw [eval_mul]; exact mul_nonneg (hQ_nn x) (hp₀_nn x hx), ?_, fun x hx ↦ ?_⟩
      · have hp_deg : p.natDegree = S.card + p₀.natDegree := by
          rw [hp_eq, natDegree_mul hFS_mon.ne_zero hp₀_ne, hFS_deg]
        rw [natDegree_mul (X_sub_C_ne_zero r) (mul_ne_zero hQ_ne hp₀_ne),
          natDegree_mul hQ_ne hp₀_ne, natDegree_X_sub_C]
        have hQ_le : Q.natDegree ≤ S.card - 1 := by rw [hQ_deg]; split_ifs <;> omega
        omega
      · have hp_decomp : p = (X - C r) * (Q * p₀) + R * p₀ := by rw [hp_eq, hdiv]; ring
        have hnn : 0 ≤ (R * p₀).eval x := by rw [eval_mul]; exact mul_nonneg (hR_nn x) (hp₀_nn x hx)
        have hsum : p.eval x = ((X - C r) * (Q * p₀)).eval x + (R * p₀).eval x := by
          rw [← eval_add, ← hp_decomp]
        linarith

/-- **Reduction to single sign change** (`prop:reduction-to-single-sign-change`, interior
factorization form for `0 < unitIntervalRadius p < 1`). -/
theorem exists_single_sign_change_of_mem_polySignUncertaintyClass {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) {N : ℕ} {p : ℝ[X]}
    (hp : p ∈ polySignUncertaintyClass μ N) (hp_ne : p ≠ 0)
    (hr_pos : 0 < unitIntervalRadius p) (hr_lt : unitIntervalRadius p < 1) :
    ∃ q s : ℝ[X], q ∈ polySignUncertaintyClass μ N ∧ q ≠ 0 ∧
      unitIntervalRadius q = unitIntervalRadius p ∧ q.natDegree = N ∧
      q = (X - C (unitIntervalRadius p)) * s ∧ s ≠ 0 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s.eval x := by
  let r : ℝ := unitIntervalRadius p
  obtain ⟨s₀, hs₀_ne, hs₀_nn, hdeg_le, hpt_le⟩ :=
    factor_single_sign_change_of_unitIntervalRadius_lt_one hp_ne hr_pos hr_lt
  let q₀ : ℝ[X] := (X - C r) * s₀
  have hq₀_ne : q₀ ≠ 0 := mul_ne_zero (X_sub_C_ne_zero r) hs₀_ne
  let m : ℕ := N - q₀.natDegree
  let w : ℝ[X] := (C ((1 - r)⁻¹) * (1 - X)) ^ m
  have h1X_ne : (1 - X : ℝ[X]) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by have := congrArg (eval 0) h; simp at this
  have hw_ne : w ≠ 0 :=
    pow_ne_zero m (mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (by linarith))) h1X_ne)
  have hw_deg : w.natDegree = m := by
    dsimp [w]; rw [natDegree_pow, natDegree_C_mul (inv_ne_zero (by linarith))]
    have h1X : (1 - X : ℝ[X]).natDegree = 1 := by compute_degree!
    rw [h1X, mul_one]
  let s : ℝ[X] := w * s₀
  let q : ℝ[X] := (X - C r) * s
  have hs_ne : s ≠ 0 := mul_ne_zero hw_ne hs₀_ne
  have hq_ne : q ≠ 0 := mul_ne_zero (X_sub_C_ne_zero r) hs_ne
  have hq_deg : q.natDegree = N := by
    have hq_eq : q = w * q₀ := by dsimp [q, s, q₀]; ring
    rw [hq_eq, natDegree_mul hw_ne hq₀_ne, hw_deg]
    have : q₀.natDegree ≤ N := hdeg_le.trans hp.1; omega
  have hs_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s.eval x := fun x hx ↦ by
    simp only [s, w, eval_mul, eval_pow, eval_C, eval_sub, eval_one, eval_X]
    exact mul_nonneg
      (pow_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (by linarith [hx.2])) m)
      (hs₀_nn x hx)
  have hr_lt' : r < 1 := hr_lt
  have hq_le_q₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, q.eval x ≤ q₀.eval x := fun x hx ↦ by
    have hq_ev : q.eval x = ((1 - x) / (1 - r)) ^ m * q₀.eval x := by
      simp only [q, s, w, q₀, eval_mul, eval_pow, eval_C, eval_sub, eval_one, eval_X,
        div_eq_inv_mul]; ring
    rw [hq_ev]
    rcases le_total x r with hxr | hrx
    · have hpow : 1 ≤ ((1 - x) / (1 - r)) ^ m :=
        one_le_pow₀ ((one_le_div (by linarith)).mpr (by linarith))
      have hq₀_np : q₀.eval x ≤ 0 := by
        simp only [q₀, eval_mul, eval_sub, eval_X, eval_C]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hs₀_nn x hx)
      calc ((1 - x) / (1 - r)) ^ m * q₀.eval x ≤ 1 * q₀.eval x :=
            mul_le_mul_of_nonpos_right hpow hq₀_np
        _ = q₀.eval x := one_mul _
    · have hpow : ((1 - x) / (1 - r)) ^ m ≤ 1 :=
        pow_le_one₀ (div_nonneg (by linarith [hx.2]) (by linarith))
          ((div_le_one (by linarith)).mpr (by linarith))
      have hq₀_nn : 0 ≤ q₀.eval x := by
        simp only [q₀, eval_mul, eval_sub, eval_X, eval_C]
        exact mul_nonneg (by linarith) (hs₀_nn x hx)
      calc ((1 - x) / (1 - r)) ^ m * q₀.eval x ≤ 1 * q₀.eval x :=
            mul_le_mul_of_nonneg_right hpow hq₀_nn
        _ = q₀.eval x := one_mul _
  have hq_int : ∫ x, q.eval x ∂μ ≤ 0 := by
    have hint_le : ∫ x, q.eval x ∂μ ≤ ∫ x, p.eval x ∂μ := by
      refine integral_mono_ae (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments q)
        (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments p) ?_
      filter_upwards [hμ.ae_mem_Icc] with x hx; exact (hq_le_q₀ x hx).trans (hpt_le x hx)
    exact hint_le.trans hp.2.2
  refine ⟨q, s, mem_polySignUncertaintyClass_iff_of_unitInterval.mpr ⟨hq_deg.le, hq_int⟩,
    hq_ne, unitIntervalRadius_X_sub_C_mul_nonneg ⟨hr_pos.le, hr_lt.le⟩ hs_ne hs_nn,
    hq_deg, rfl, hs_ne, hs_nn⟩

/-- **Reduction to single sign change** (`prop:reduction-to-single-sign-change`, full statement
for any nonzero `p ∈ polySignUncertaintyClass μ N`). -/
theorem exists_single_sign_change_of_mem_polySignUncertaintyClass_all {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) {N : ℕ} {p : ℝ[X]}
    (hp : p ∈ polySignUncertaintyClass μ N) (hp_ne : p ≠ 0) :
    ∃ q : ℝ[X], q ∈ polySignUncertaintyClass μ N ∧ q ≠ 0 ∧
      unitIntervalRadius q = unitIntervalRadius p ∧ q.natDegree = N ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (x < unitIntervalRadius q → q.eval x ≤ 0) ∧
        (unitIntervalRadius q < x → 0 ≤ q.eval x) := by
  rcases eq_or_lt_of_le (unitIntervalRadius_nonneg p) with hr0 | hr_pos
  · let m : ℕ := N - p.natDegree
    let q : ℝ[X] := (1 - X) ^ m * p
    have h1X_ne : (1 - X : ℝ[X]) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ by have := congrArg (eval 0) h; simp at this
    have h1X_deg : (1 - X : ℝ[X]).natDegree = 1 := by compute_degree!
    have hm_ne : (1 - X : ℝ[X]) ^ m ≠ 0 := pow_ne_zero m h1X_ne
    have hq_ne : q ≠ 0 := mul_ne_zero hm_ne hp_ne
    have hq_deg : q.natDegree = N := by
      dsimp only [q]; rw [natDegree_mul hm_ne hp_ne, natDegree_pow, h1X_deg, mul_one]
      have := hp.1; omega
    have hp_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · have hcl : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
          rw [closure_Ioo zero_ne_one]; exact Set.left_mem_Icc.mpr zero_le_one
        exact (isClosed_Ici.preimage p.continuous).closure_subset_iff.mpr
          (fun y (hy : y ∈ Set.Ioo (0 : ℝ) 1) ↦
            nonneg_of_unitIntervalRadius_lt hy.2.le (by linarith [hy.1])) hcl
      · exact nonneg_of_unitIntervalRadius_lt hx.2 (by linarith)
    have hq_le_p : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x ∧ q.eval x ≤ p.eval x := fun x hx ↦ by
      have hpow0 : 0 ≤ (1 - x) ^ m := pow_nonneg (by linarith [hx.2]) m
      have hpow1 : (1 - x) ^ m ≤ 1 := pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])
      simp only [q, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
      refine ⟨mul_nonneg hpow0 (hp_nn x hx), ?_⟩
      calc (1 - x) ^ m * p.eval x ≤ 1 * p.eval x := mul_le_mul_of_nonneg_right hpow1 (hp_nn x hx)
        _ = p.eval x := one_mul _
    have hq_rad : unitIntervalRadius q = 0 :=
      le_antisymm (unitIntervalRadius_le_of_lt le_rfl fun x hx ↦
        (hq_le_p x ⟨hx.1.le, hx.2⟩).1) (unitIntervalRadius_nonneg q)
    have hq_int : ∫ x, q.eval x ∂μ ≤ 0 := by
      have hint_le : ∫ x, q.eval x ∂μ ≤ ∫ x, p.eval x ∂μ := by
        refine integral_mono_ae (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments q)
          (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments p) ?_
        filter_upwards [hμ.ae_mem_Icc] with x hx; exact (hq_le_p x hx).2
      exact hint_le.trans hp.2.2
    refine ⟨q, mem_polySignUncertaintyClass_iff_of_unitInterval.mpr ⟨hq_deg.le, hq_int⟩, hq_ne,
      hq_rad.trans hr0, hq_deg, fun x hx ↦ ?_⟩
    rw [hq_rad]
    exact ⟨fun hx0 ↦ absurd hx.1 (not_le.mpr hx0), fun _ ↦ (hq_le_p x hx).1⟩
  · rcases eq_or_lt_of_le (unitIntervalRadius_le_one p) with hr1 | hr_lt
    · let q : ℝ[X] := -X ^ N
      have hq_ne : q ≠ 0 := neg_ne_zero.mpr (pow_ne_zero N X_ne_zero)
      have hq_deg : q.natDegree = N := by dsimp only [q]; rw [natDegree_neg, natDegree_X_pow]
      have hq_np : ∀ x ∈ Set.Icc (0 : ℝ) 1, q.eval x ≤ 0 := fun x hx ↦ by
        simp only [q, eval_neg, eval_pow, eval_X]; exact neg_nonpos.mpr (pow_nonneg hx.1 N)
      have hq_int : ∫ x, q.eval x ∂μ ≤ 0 := by
        refine integral_nonpos_of_ae ?_
        filter_upwards [hμ.ae_mem_Icc] with x hx; exact hq_np x hx
      have hq_rad : unitIntervalRadius q = 1 := by
        refine le_antisymm (unitIntervalRadius_le_one q)
          (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
        let x : ℝ := max (1 / 2) (1 - ε / 2)
        have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_max_of_le_left (by norm_num), max_le (by norm_num) (by linarith)⟩
        have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have hqx : q.eval x < 0 := by
          simp only [q, eval_neg, eval_pow, eval_X, neg_lt_zero]; exact pow_pos hx_pos N
        linarith [le_unitIntervalRadius_of_neg hx_mem hqx, le_max_right (1 / 2 : ℝ) (1 - ε / 2)]
      refine ⟨q, mem_polySignUncertaintyClass_iff_of_unitInterval.mpr ⟨hq_deg.le, hq_int⟩, hq_ne,
        hq_rad.trans hr1.symm, hq_deg, fun x hx ↦ ?_⟩
      rw [hq_rad]
      exact ⟨fun _ ↦ hq_np x hx, fun h1 ↦ absurd hx.2 (not_le.mpr h1)⟩
    · obtain ⟨q, s, hq_mem, hq_ne, hq_rad, hq_deg, hq_eq, _, hs_nn⟩ :=
        exists_single_sign_change_of_mem_polySignUncertaintyClass hμ hp hp_ne hr_pos hr_lt
      refine ⟨q, hq_mem, hq_ne, hq_rad, hq_deg, fun x hx ↦ ?_⟩
      rw [hq_rad, hq_eq]
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      exact ⟨fun h ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (hs_nn x hx),
        fun h ↦ mul_nonneg (sub_nonneg.mpr h.le) (hs_nn x hx)⟩

/-- **Reduction to multiplication problem** (`prop:reduction-to-multiplication-problem`). -/
theorem polyBestSignRadius_eq_sInf_mul_div {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {N : ℕ} (hN : 1 ≤ N) :
    polyBestSignRadius μ N =
      sInf {(∫ x, x * q.eval x ∂μ) / (∫ x, q.eval x ∂μ) |
        (q : ℝ[X]) (_ : q.degree = ((N - 1 : ℕ) : WithBot ℕ) ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x)} := by
  let S : Set ℝ := {(∫ x, x * q.eval x ∂μ) / (∫ x, q.eval x ∂μ) |
    (q : ℝ[X]) (_ : q.degree = ((N - 1 : ℕ) : WithBot ℕ) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x)}
  have hnum_nn : ∀ q : ℝ[X], (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x) →
      0 ≤ ∫ x, x * q.eval x ∂μ := fun q hq_nn ↦ by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hμ.ae_mem_Icc] with x hx; exact mul_nonneg hx.1 (hq_nn x hx)
  have hS_ne : S.Nonempty := ⟨_, ⟨X ^ (N - 1), ⟨by rw [degree_X_pow],
    fun x hx ↦ by simp only [eval_pow, eval_X]; exact pow_nonneg hx.1 _⟩, rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro _ ⟨q, ⟨hq_deg, hq_nn⟩, rfl⟩
    exact div_nonneg (hnum_nn q hq_nn)
      (hμ.integral_eval_pos_of_nonneg hsupp (fun h0 ↦ by simp [h0] at hq_deg) hq_nn).le⟩
  have hS_le_one : sInf S ≤ 1 := by
    obtain ⟨_, ⟨q, ⟨hq_deg, hq_nn⟩, rfl⟩⟩ := hS_ne
    have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_deg
    have hden := hμ.integral_eval_pos_of_nonneg hsupp hq_ne hq_nn
    have hnum_le : ∫ x, x * q.eval x ∂μ ≤ ∫ x, q.eval x ∂μ := by
      have hXq : (fun x ↦ x * q.eval x) = fun x ↦ (X * q).eval x := by ext x; simp
      rw [hXq]
      refine integral_mono_ae (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments (X * q))
        (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments q) ?_
      filter_upwards [hμ.ae_mem_Icc] with x hx
      simp only [eval_mul, eval_X]; nlinarith [hx.2, hq_nn x hx]
    exact (csInf_le hS_bdd ⟨q, ⟨hq_deg, hq_nn⟩, rfl⟩).trans ((div_le_one hden).mpr hnum_le)
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨q, ⟨hq_deg, hq_nn⟩, rfl⟩
    have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_deg
    have hq_ndeg : q.natDegree = N - 1 := by
      rw [degree_eq_natDegree hq_ne] at hq_deg; exact WithBot.coe_inj.mp hq_deg
    have hden := hμ.integral_eval_pos_of_nonneg hsupp hq_ne hq_nn
    let κ : ℝ := (∫ x, x * q.eval x ∂μ) / (∫ x, q.eval x ∂μ)
    have hκ_nn : 0 ≤ κ := div_nonneg (hnum_nn q hq_nn) hden.le
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let p : ℝ[X] := (X - C (κ + ε / 2)) * q
    have hp_deg : p.natDegree ≤ N := by
      rw [natDegree_mul (X_sub_C_ne_zero _) hq_ne, natDegree_X_sub_C, hq_ndeg]; omega
    have hp_int : ∫ x, p.eval x ∂μ ≤ 0 := by
      have hXq : (fun x ↦ x * q.eval x) = fun x ↦ (X * q).eval x := by ext x; simp
      have hp_eq : (fun x ↦ p.eval x) = fun x ↦ (X * q).eval x - (κ + ε / 2) * q.eval x := by
        ext x; simp only [p, eval_mul, eval_sub, eval_X, eval_C]; ring
      rw [hp_eq, integral_sub (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments (X * q))
        ((integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments q).const_mul _),
        integral_const_mul, ← hXq]
      have hκ : κ * ∫ x, q.eval x ∂μ = ∫ x, x * q.eval x ∂μ := div_mul_cancel₀ _ hden.ne'
      nlinarith
    have hrad_p : unitIntervalRadius p ≤ κ + ε / 2 := by
      refine unitIntervalRadius_le_of_pos (by linarith) fun x hx ↦ ?_
      simp only [p, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_nonneg (sub_nonneg.mpr hx.1) (hq_nn x ⟨hκ_nn.trans (by linarith [hx.1]), hx.2⟩)
    have hbest := (polyBestSignRadius_le
      (mem_polySignUncertaintyClass_iff_of_unitInterval.mpr ⟨hp_deg, hp_int⟩)
      (mul_ne_zero (X_sub_C_ne_zero _) hq_ne)).trans hrad_p
    linarith
  · rw [le_polyBestSignRadius_iff]
    intro p hp hp_ne
    rcases eq_or_lt_of_le (unitIntervalRadius_le_one p) with hr1 | hr_lt
    · rw [hr1]; exact hS_le_one
    · have hr_pos : 0 < unitIntervalRadius p := by
        refine lt_of_le_of_ne (unitIntervalRadius_nonneg p) fun hr0 ↦ ?_
        have hp_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x :=
          nonneg_on_Icc_of_Ioo fun x hx ↦ nonneg_of_unitIntervalRadius_lt hx.2.le
            (by linarith [hx.1, hr0])
        linarith [hμ.integral_eval_pos_of_nonneg hsupp hp_ne hp_nn, hp.2.2]
      obtain ⟨q, s, hq_mem, _, _, hq_deg, hq_eq, hs_ne, hs_nn⟩ :=
        exists_single_sign_change_of_mem_polySignUncertaintyClass hμ hp hp_ne hr_pos hr_lt
      have hs_deg : s.degree = ((N - 1 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hs_ne]
        have : q.natDegree = 1 + s.natDegree := by
          rw [hq_eq, natDegree_mul (X_sub_C_ne_zero _) hs_ne, natDegree_X_sub_C]
        congr 1; omega
      have hq_int : ∫ x, x * s.eval x ∂μ ≤ unitIntervalRadius p * ∫ x, s.eval x ∂μ := by
        have hXs : (fun x ↦ x * s.eval x) = fun x ↦ (X * s).eval x := by ext x; simp
        have hq_ev : (fun x ↦ q.eval x) =
            fun x ↦ (X * s).eval x - unitIntervalRadius p * s.eval x := by
          ext x; rw [hq_eq]; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring
        have hle0 := hq_mem.2.2
        rw [hq_ev, integral_sub (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments (X * s))
          ((integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments s).const_mul _),
          integral_const_mul, ← hXs] at hle0
        linarith
      exact (csInf_le hS_bdd ⟨s, ⟨hs_deg, hs_nn⟩, rfl⟩).trans
        ((div_le_iff₀ (hμ.integral_eval_pos_of_nonneg hsupp hs_ne hs_nn)).mpr hq_int)

end Papers.arxiv_2606_02299
