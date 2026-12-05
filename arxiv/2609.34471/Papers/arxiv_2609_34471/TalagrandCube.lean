module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Reis, Zhao Song, "Three Standard
   Deviations Suffice While One Does Not", arXiv:2609.34471 (v1),
   https://arxiv.org/abs/2609.34471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34471.Defs
public import Papers.arxiv_2609_34471.BinomialTails
public import PaperLib.Probability.Concentration.TalagrandDistance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Talagrand's Hypercube Concentration Inequality (Lemma 2.1)

Formalizes Talagrand's Euclidean distance concentration inequality on the Boolean and sign
hypercubes `{-1, 1}^d` from Section 2.1 of Victor Reis and Zhao Song, *Three Standard Deviations
Suffice While One Does Not* (`arXiv:2609.34471v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_34471.talagrand_exp_moment_bool`: finite hypercube exponential moment
  bound $\mathbb{P}[B] \cdot \mathbb{E}[\exp(d_T(x, B)^2 / 4)] \le 1$ on `Fin d → Bool`.
- `Papers.arxiv_2609_34471.talagrandConvexDist_signVecOfBool_image`: invariance of
  `ProbabilityTheory.talagrandConvexDist` under the canonical Boolean-to-sign bijection
  `Discrepancy.signVecOfBool`.
- `Papers.arxiv_2609_34471.euclidDistSet_sq_le_four_mul_talagrandConvexDist_sq`: geometric
  domination $\mathrm{dist}(x, K)^2 \le 4\, d_T(x, K \cap \{-1, 1\}^d)^2$ for convex $K$
  and sign vectors $x \in \{-1, 1\}^d$.
- `Papers.arxiv_2609_34471.talagrand_euclidDistSet_exp_le`: Talagrand's concentration
  inequality $\mathbb{E}[\exp(\mathrm{dist}(\varepsilon, K)^2 / 16)] \le
  1 / \mathbb{P}[\varepsilon \in K]$ for `Discrepancy.rademacherPiFin d` and any convex set
  `K` with positive Rademacher measure (strictly generalizing Lemma 2.1 by omitting the unused
  `IsClosed K` hypothesis).

## Source correspondence

Section 2.1, Lemma 2.1 (`\label{lem:talagrand}`, lines 171–177) of
`zhao_victor_spencer_single.tex` (`arXiv:2609.34471v1`).
`talagrand_euclidDistSet_exp_le` drops the redundant `IsClosed K` assumption from the source
statement since only `K ∩ {-1, 1}^d` enters the Rademacher probability and convex distance.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2609_34471

/-! ### 1. Calculus, Weighted AM–GM, and Coordinate-Induction Helpers -/

private lemma exp_sub_sq_add_exp_neg_le_two {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Real.exp (s - s ^ 2) + Real.exp (-s) ≤ 2 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (u - u ^ 2) + Real.exp (-u)
  have hderiv : ∀ u : ℝ,
      HasDerivAt g ((1 - 2 * u) * Real.exp (u - u ^ 2) - Real.exp (-u)) u := fun u ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
      have hmul := (hasDerivAt_id u).mul (hasDerivAt_id u)
      have hfun : (id * id : ℝ → ℝ) = fun x : ℝ ↦ x ^ 2 := funext fun x ↦ by simp [sq]
      have hval : (1 : ℝ) * id u + id u * 1 = 2 * u := by simp [two_mul]
      rwa [hfun, hval] at hmul
    have h1 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * u) u := (hasDerivAt_id u).sub hsq
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (x - x ^ 2))
        (Real.exp (u - u ^ 2) * (1 - 2 * u)) u := (Real.hasDerivAt_exp _).comp u h1
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
      (Real.hasDerivAt_exp _).comp u (hasDerivAt_neg u)
    convert h2.add h3 using 1; ring
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u _ ↦ ?_
    rw [(hderiv u).deriv]
    have hle1 : 1 - 2 * u ≤ Real.exp (-2 * u) := by linarith [Real.add_one_le_exp (-2 * u)]
    have hmul : (1 - 2 * u) * Real.exp (u - u ^ 2) ≤
        Real.exp (-2 * u) * Real.exp (u - u ^ 2) :=
      mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
    have hexp : Real.exp (-2 * u) * Real.exp (u - u ^ 2) ≤ Real.exp (-u) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
    linarith
  have hle : g s ≤ g 0 := hanti (Set.left_mem_Icc.mpr (by norm_num)) ⟨hs0, hs1⟩ hs0
  dsimp only [g] at hle
  norm_num at hle
  exact hle

private lemma exists_mem_Icc_exp_mul_rpow_le_two_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, Real.exp ((1 - θ) ^ 2 / 4) * r ^ (-θ) ≤ 2 - r := by
  set s : ℝ := -Real.log r
  have hs0 : 0 ≤ s := neg_nonneg.mpr (Real.log_nonpos hr0.le hr1)
  have hexp_neg_s : Real.exp (-s) = r := by simp [s, Real.exp_log hr0]
  by_cases hs : s ≤ 1 / 2
  · refine ⟨1 - 2 * s, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Real.rpow_def_of_pos hr0, ← Real.exp_add]
    have harg : (1 - (1 - 2 * s)) ^ 2 / 4 + Real.log r * -(1 - 2 * s) = s - s ^ 2 := by
      have : Real.log r = -s := by simp [s]
      rw [this]; ring
    rw [harg]
    linarith [exp_sub_sq_add_exp_neg_le_two hs0 hs]
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hhalf := exp_sub_sq_add_exp_neg_le_two (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
    have hmono : Real.exp (-s) ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    simp only [sub_zero, one_pow, neg_zero, Real.rpow_zero, mul_one]
    have hquarter : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [hquarter] at hhalf
    linarith

private lemma sum_rpow_mul_rpow_le {α : Type*} [Fintype α] {f g : α → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hA_pos : 0 < ∑ x, f x) (hB_pos : 0 < ∑ x, g x) :
    ∑ x, f x ^ θ * g x ^ (1 - θ) ≤ (∑ x, f x) ^ θ * (∑ x, g x) ^ (1 - θ) := by
  set A : ℝ := ∑ x, f x
  set B : ℝ := ∑ x, g x
  have hAB_pos : 0 < A ^ θ * B ^ (1 - θ) :=
    mul_pos (Real.rpow_pos_of_pos hA_pos θ) (Real.rpow_pos_of_pos hB_pos (1 - θ))
  have hpt : ∀ x, f x ^ θ * g x ^ (1 - θ) ≤
      A ^ θ * B ^ (1 - θ) * (θ * (f x / A) + (1 - θ) * (g x / B)) := fun x ↦ by
    have hyoung := Real.geom_mean_le_arith_mean2_weighted hθ0 (sub_nonneg.mpr hθ1)
      (div_nonneg (hf_nn x) hA_pos.le) (div_nonneg (hg_nn x) hB_pos.le) (by ring)
    rw [Real.div_rpow (hf_nn x) hA_pos.le, Real.div_rpow (hg_nn x) hB_pos.le] at hyoung
    have hmul := mul_le_mul_of_nonneg_left hyoung hAB_pos.le
    refine le_trans (le_of_eq ?_) hmul
    field_simp [(Real.rpow_pos_of_pos hA_pos θ).ne', (Real.rpow_pos_of_pos hB_pos (1 - θ)).ne']
  calc ∑ x, f x ^ θ * g x ^ (1 - θ)
    _ ≤ ∑ x, A ^ θ * B ^ (1 - θ) * (θ * (f x / A) + (1 - θ) * (g x / B)) :=
        Finset.sum_le_sum fun x _ ↦ hpt x
    _ = A ^ θ * B ^ (1 - θ) * (θ * ((∑ x, f x) / A) + (1 - θ) * ((∑ x, g x) / B)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_div, ← Finset.sum_div]
    _ = A ^ θ * B ^ (1 - θ) := by
        rw [div_self hA_pos.ne', div_self hB_pos.ne']; ring

private def boolCons {d : ℕ} (y : Bool) (z' : Fin d → Bool) : Fin (d + 1) → Bool :=
  Fin.cons y z'

@[simp] private lemma boolCons_zero {d : ℕ} (y : Bool) (z' : Fin d → Bool) :
    boolCons y z' 0 = y := rfl

@[simp] private lemma boolCons_succ {d : ℕ} (y : Bool) (z' : Fin d → Bool) (j : Fin d) :
    boolCons y z' j.succ = z' j := rfl

private lemma boolCons_self_tail {d : ℕ} (x : Fin (d + 1) → Bool) :
    boolCons (x 0) (Fin.tail x) = x :=
  Fin.cons_self_tail x

private def realCons {d : ℕ} (c : ℝ) (u : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons c u

@[simp] private lemma realCons_zero {d : ℕ} (c : ℝ) (u : Fin d → ℝ) :
    realCons c u 0 = c := rfl

@[simp] private lemma realCons_succ {d : ℕ} (c : ℝ) (u : Fin d → ℝ) (j : Fin d) :
    realCons c u j.succ = u j := rfl

private def boolConsEquiv (d : ℕ) : Bool × (Fin d → Bool) ≃ (Fin (d + 1) → Bool) where
  toFun p := boolCons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv x := boolCons_self_tail x

private def boolSlice {d : ℕ} (B : Set (Fin (d + 1) → Bool)) (y : Bool) : Set (Fin d → Bool) :=
  {z' | boolCons y z' ∈ B}

@[simp] private lemma mem_boolSlice_iff {d : ℕ} {B : Set (Fin (d + 1) → Bool)} {y : Bool}
    {z' : Fin d → Bool} : z' ∈ boolSlice B y ↔ boolCons y z' ∈ B := Iff.rfl

private def boolProj {d : ℕ} (B : Set (Fin (d + 1) → Bool)) : Set (Fin d → Bool) :=
  {z' | ∃ z₀ : Bool, boolCons z₀ z' ∈ B}

@[simp] private lemma mem_boolProj_iff {d : ℕ} {B : Set (Fin (d + 1) → Bool)}
    {z' : Fin d → Bool} : z' ∈ boolProj B ↔ ∃ z₀ : Bool, boolCons z₀ z' ∈ B := Iff.rfl

private lemma cons_mem_convexHull_proj {d : ℕ} {B : Set (Fin (d + 1) → Bool)} (y : Bool)
    (x' : Fin d → Bool) {w : Fin d → ℝ}
    (hw : w ∈ convexHull ℝ (ProbabilityTheory.talagrandDisagreementVec x' '' boolProj B)) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1,
      realCons c w ∈
        convexHull ℝ (ProbabilityTheory.talagrandDisagreementVec (boolCons y x') '' B) := by
  let S : Set (Fin d → ℝ) := {u | ∃ c ∈ Set.Icc (0 : ℝ) 1,
    realCons c u ∈ convexHull ℝ
      (ProbabilityTheory.talagrandDisagreementVec (boolCons y x') '' B)}
  have hsub : ProbabilityTheory.talagrandDisagreementVec x' '' boolProj B ⊆ S := by
    rintro _ ⟨z', ⟨z₀, hzB⟩, rfl⟩
    refine ⟨ProbabilityTheory.talagrandDisagreementVec (boolCons y x') (boolCons z₀ z') 0,
      ⟨ProbabilityTheory.talagrandDisagreementVec_nonneg _ _ 0,
        ProbabilityTheory.talagrandDisagreementVec_le_one _ _ 0⟩, ?_⟩
    refine subset_convexHull ℝ _ ⟨boolCons z₀ z', hzB, ?_⟩
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp only [realCons_succ]
      by_cases h : x' j = z' j
      · rw [ProbabilityTheory.talagrandDisagreementVec_apply_of_eq (by simpa using h),
          ProbabilityTheory.talagrandDisagreementVec_apply_of_eq h]
      · rw [ProbabilityTheory.talagrandDisagreementVec_apply_of_ne (by simpa using h),
          ProbabilityTheory.talagrandDisagreementVec_apply_of_ne h]
  have hconv : Convex ℝ S := by
    rintro u₁ ⟨c₁, hc₁, hu₁⟩ u₂ ⟨c₂, hc₂, hu₂⟩ a b ha hb hab
    refine ⟨a * c₁ + b * c₂,
      ⟨add_nonneg (mul_nonneg ha hc₁.1) (mul_nonneg hb hc₂.1), by nlinarith [hc₁.2, hc₂.2]⟩, ?_⟩
    have hEq : realCons (a * c₁ + b * c₂) (a • u₁ + b • u₂) =
        a • realCons c₁ u₁ + b • realCons c₂ u₂ := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [hEq]
    exact convex_convexHull ℝ _ hu₁ hu₂ ha hb hab
  exact convexHull_min hsub hconv hw

private lemma cons_zero_mem_convexHull_slice {d : ℕ} {B : Set (Fin (d + 1) → Bool)} (y : Bool)
    (x' : Fin d → Bool) {v : Fin d → ℝ}
    (hv : v ∈ convexHull ℝ
      (ProbabilityTheory.talagrandDisagreementVec x' '' boolSlice B y)) :
    realCons 0 v ∈
      convexHull ℝ (ProbabilityTheory.talagrandDisagreementVec (boolCons y x') '' B) := by
  let S : Set (Fin d → ℝ) := {u |
    realCons 0 u ∈ convexHull ℝ
      (ProbabilityTheory.talagrandDisagreementVec (boolCons y x') '' B)}
  have hsub : ProbabilityTheory.talagrandDisagreementVec x' '' boolSlice B y ⊆ S := by
    rintro _ ⟨z', hzB, rfl⟩
    refine subset_convexHull ℝ _ ⟨boolCons y z', hzB, ?_⟩
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [realCons_zero]
      exact ProbabilityTheory.talagrandDisagreementVec_apply_of_eq
        (show boolCons y x' 0 = boolCons y z' 0 from rfl)
    · intro j
      simp only [realCons_succ]
      by_cases h : x' j = z' j
      · rw [ProbabilityTheory.talagrandDisagreementVec_apply_of_eq (by simpa using h),
          ProbabilityTheory.talagrandDisagreementVec_apply_of_eq h]
      · rw [ProbabilityTheory.talagrandDisagreementVec_apply_of_ne (by simpa using h),
          ProbabilityTheory.talagrandDisagreementVec_apply_of_ne h]
  have hconv : Convex ℝ S := by
    rintro u₁ hu₁ u₂ hu₂ a b ha hb hab
    have hEq : realCons 0 (a • u₁ + b • u₂) =
        a • realCons 0 u₁ + b • realCons 0 u₂ := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    simp only [S, Set.mem_ofPred_eq]
    rw [hEq]
    exact convex_convexHull ℝ _ hu₁ hu₂ ha hb hab
  exact convexHull_min hsub hconv hv

private lemma talagrandConvexDist_sq_le_one_add_proj_bool {d : ℕ}
    {B : Set (Fin (d + 1) → Bool)} (y : Bool) (x' : Fin d → Bool)
    (hproj_ne : (boolProj B).Nonempty) :
    (ProbabilityTheory.talagrandConvexDist (boolCons y x') B).toReal ^ 2 ≤
      1 + (ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 := by
  obtain ⟨w, ⟨hwB, hw_eq⟩, _⟩ :=
    ProbabilityTheory.exists_mem_convexHull_disagreementVec_norm_eq x' hproj_ne
  obtain ⟨c, hc, hcons⟩ := cons_mem_convexHull_proj y x' hwB
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ProbabilityTheory.talagrandConvexDist_le_of_mem_convexHull hcons)
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hle
  have hsq : (ProbabilityTheory.talagrandConvexDist (boolCons y x') B).toReal ^ 2 ≤
      ∑ i, realCons c w i ^ 2 := by
    have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
  have hw_sq : ∑ j, w j ^ 2 =
      (ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 := by
    have := congrArg ENNReal.toReal hw_eq
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
    rw [← this, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [Fin.sum_univ_succ] at hsq
  simp only [realCons_zero, realCons_succ] at hsq
  nlinarith [hc.1, hc.2]

private lemma talagrandConvexDist_sq_le_convex_comb_bool {d : ℕ}
    {B : Set (Fin (d + 1) → Bool)} (y : Bool) (x' : Fin d → Bool)
    (hslice_ne : (boolSlice B y).Nonempty) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (ProbabilityTheory.talagrandConvexDist (boolCons y x') B).toReal ^ 2 ≤
      (1 - θ) ^ 2 +
        θ * (ProbabilityTheory.talagrandConvexDist x' (boolSlice B y)).toReal ^ 2 +
        (1 - θ) * (ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 := by
  have hproj_ne : (boolProj B).Nonempty := hslice_ne.imp fun _ hz' ↦ ⟨y, hz'⟩
  obtain ⟨v, ⟨hvB, hv_eq⟩, _⟩ :=
    ProbabilityTheory.exists_mem_convexHull_disagreementVec_norm_eq x' hslice_ne
  obtain ⟨w, ⟨hwB, hw_eq⟩, _⟩ :=
    ProbabilityTheory.exists_mem_convexHull_disagreementVec_norm_eq x' hproj_ne
  have hv_cons := cons_zero_mem_convexHull_slice y x' hvB
  obtain ⟨c, hc, hw_cons⟩ := cons_mem_convexHull_proj y x' hwB
  let z : Fin (d + 1) → ℝ := θ • realCons 0 v + (1 - θ) • realCons c w
  have hz_mem : z ∈ convexHull ℝ
      (ProbabilityTheory.talagrandDisagreementVec (boolCons y x') '' B) :=
    convex_convexHull ℝ _ hv_cons hw_cons hθ0 (sub_nonneg.mpr hθ1) (by ring)
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ProbabilityTheory.talagrandConvexDist_le_of_mem_convexHull hz_mem)
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hle
  have hsq : (ProbabilityTheory.talagrandConvexDist (boolCons y x') B).toReal ^ 2 ≤
      ∑ i, z i ^ 2 := by
    have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
  have hv_sq : ∑ j, v j ^ 2 =
      (ProbabilityTheory.talagrandConvexDist x' (boolSlice B y)).toReal ^ 2 := by
    have := congrArg ENNReal.toReal hv_eq
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
    rw [← this, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hw_sq : ∑ j, w j ^ 2 =
      (ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 := by
    have := congrArg ENNReal.toReal hw_eq
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
    rw [← this, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsum_le : ∑ i, z i ^ 2 ≤ (1 - θ) ^ 2 + θ * (∑ j, v j ^ 2) + (1 - θ) * (∑ j, w j ^ 2) := by
    rw [Fin.sum_univ_succ]
    have h0 : z 0 ^ 2 ≤ (1 - θ) ^ 2 := by
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, realCons_zero, mul_zero, zero_add]
      have hc_sq : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
      rw [mul_pow]
      nlinarith [sq_nonneg (1 - θ), hc_sq]
    have hrest : ∑ j : Fin d, z j.succ ^ 2 ≤ θ * (∑ j, v j ^ 2) + (1 - θ) * (∑ j, w j ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, realCons_succ]
      nlinarith [sq_nonneg (v j - w j), mul_nonneg hθ0 (sub_nonneg.mpr hθ1)]
    linarith
  rw [hv_sq, hw_sq] at hsum_le
  exact hsq.trans hsum_le

/-! ### 2. Boolean Hypercube Talagrand Exponential Moment -/

private noncomputable def boolCubeProb {d : ℕ} (B : Set (Fin d → Bool))
    [DecidablePred (· ∈ B)] : ℝ :=
  ((Finset.univ.filter (· ∈ B)).card : ℝ) / (2 : ℝ) ^ d

private noncomputable def talagrandBoolExpAvg {d : ℕ} (B : Set (Fin d → Bool)) : ℝ :=
  ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool,
    Real.exp ((ProbabilityTheory.talagrandConvexDist x B).toReal ^ 2 / 4)

private noncomputable def talagrandBoolFiberAvg {d : ℕ} (B : Set (Fin (d + 1) → Bool))
    (y : Bool) : ℝ :=
  ((2 : ℝ) ^ d)⁻¹ * ∑ x' : Fin d → Bool,
    Real.exp ((ProbabilityTheory.talagrandConvexDist (boolCons y x') B).toReal ^ 2 / 4)

private lemma boolCubeProb_nonneg {d : ℕ} (C : Set (Fin d → Bool)) [DecidablePred (· ∈ C)] :
    0 ≤ boolCubeProb C := by
  rw [boolCubeProb]; positivity

private lemma boolCubeProb_pos {d : ℕ} {C : Set (Fin d → Bool)} [DecidablePred (· ∈ C)]
    (hC : C.Nonempty) : 0 < boolCubeProb C := by
  obtain ⟨w, hw⟩ := hC
  rw [boolCubeProb]
  exact div_pos (Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩)) (by positivity)

private lemma boolCubeProb_mono {d : ℕ} {C D : Set (Fin d → Bool)}
    [DecidablePred (· ∈ C)] [DecidablePred (· ∈ D)] (hCD : C ⊆ D) :
    boolCubeProb C ≤ boolCubeProb D := by
  rw [boolCubeProb, boolCubeProb]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun z hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, hCD (Finset.mem_filter.mp hz).2⟩

private lemma boolCubeProb_eq_zero_of_not_nonempty {d : ℕ} {C : Set (Fin d → Bool)}
    [DecidablePred (· ∈ C)] (hC : ¬ C.Nonempty) : boolCubeProb C = 0 := by
  have hempty : Finset.univ.filter (· ∈ C) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun x _ hx ↦ hC ⟨x, hx⟩
  simp [boolCubeProb, hempty]

private lemma boolCubeProb_succ {d : ℕ} (B : Set (Fin (d + 1) → Bool))
    [DecidablePred (· ∈ B)] [DecidablePred (· ∈ boolSlice B false)]
    [DecidablePred (· ∈ boolSlice B true)] :
    boolCubeProb B =
      (boolCubeProb (boolSlice B false) + boolCubeProb (boolSlice B true)) / 2 := by
  simp only [boolCubeProb, Finset.card_filter]
  have hcard : (∑ x : Fin (d + 1) → Bool, if x ∈ B then 1 else 0) =
      (∑ z' : Fin d → Bool, if z' ∈ boolSlice B false then 1 else 0) +
        (∑ z' : Fin d → Bool, if z' ∈ boolSlice B true then 1 else 0) := by
    rw [← (boolConsEquiv d).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun z' _ ↦ ?_ <;>
      (simp only [boolConsEquiv, Equiv.coe_fn_mk]; split_ifs <;> simp_all [mem_boolSlice_iff])
  rw [hcard, Nat.cast_add, pow_succ]
  ring

private lemma talagrandBoolExpAvg_succ {d : ℕ} (B : Set (Fin (d + 1) → Bool)) :
    talagrandBoolExpAvg B =
      (talagrandBoolFiberAvg B false + talagrandBoolFiberAvg B true) / 2 := by
  simp only [talagrandBoolExpAvg, talagrandBoolFiberAvg]
  rw [← (boolConsEquiv d).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  simp only [boolConsEquiv, Equiv.coe_fn_mk]
  ring

private lemma holder_scale_bound {c S F G py q θ : ℝ}
    (hc_pos : 0 < c) (hF_pos : 0 < F) (hG_pos : 0 < G)
    (hpy_pos : 0 < py) (hq_pos : 0 < q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hS : S ≤ Real.exp ((1 - θ) ^ 2 / 4) * (F ^ θ * G ^ (1 - θ)))
    (hF_le : c * F ≤ 1 / py) (hG_le : c * G ≤ 1 / q)
    (hθ_bound : Real.exp ((1 - θ) ^ 2 / 4) * (py / q) ^ (-θ) ≤ 2 - py / q) :
    c * S ≤ (1 / q) * (2 - py / q) := by
  have hscale : c * (F ^ θ * G ^ (1 - θ)) = (c * F) ^ θ * (c * G) ^ (1 - θ) := by
    rw [Real.mul_rpow hc_pos.le hF_pos.le, Real.mul_rpow hc_pos.le hG_pos.le]
    have hc_pow : c ^ θ * c ^ (1 - θ) = c := by
      rw [← Real.rpow_add hc_pos, add_sub_cancel, Real.rpow_one]
    calc c * (F ^ θ * G ^ (1 - θ))
      _ = (c ^ θ * c ^ (1 - θ)) * (F ^ θ * G ^ (1 - θ)) := by rw [hc_pow]
      _ = (c ^ θ * F ^ θ) * (c ^ (1 - θ) * G ^ (1 - θ)) := by ring
  have hrpow_prod : (1 / py) ^ θ * (1 / q) ^ (1 - θ) = (1 / q) * (py / q) ^ (-θ) := by
    have hr0 : 0 < py / q := div_pos hpy_pos hq_pos
    rw [Real.rpow_def_of_pos (div_pos zero_lt_one hpy_pos),
      Real.rpow_def_of_pos (div_pos zero_lt_one hq_pos),
      Real.rpow_def_of_pos hr0, ← Real.exp_add,
      one_div, Real.log_inv, one_div, Real.log_inv]
    have hq_exp : q⁻¹ = Real.exp (-Real.log q) := by
      rw [Real.exp_neg, Real.exp_log hq_pos]
    rw [hq_exp, ← Real.exp_add]
    congr 1
    rw [Real.log_div hpy_pos.ne' hq_pos.ne']
    ring
  calc c * S
    _ ≤ c * (Real.exp ((1 - θ) ^ 2 / 4) * (F ^ θ * G ^ (1 - θ))) :=
        mul_le_mul_of_nonneg_left hS hc_pos.le
    _ = Real.exp ((1 - θ) ^ 2 / 4) * (c * (F ^ θ * G ^ (1 - θ))) := by ring
    _ = Real.exp ((1 - θ) ^ 2 / 4) * ((c * F) ^ θ * (c * G) ^ (1 - θ)) := by rw [hscale]
    _ ≤ Real.exp ((1 - θ) ^ 2 / 4) * ((1 / py) ^ θ * (1 / q) ^ (1 - θ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact mul_le_mul
          (Real.rpow_le_rpow (mul_nonneg hc_pos.le hF_pos.le) hF_le hθ0)
          (Real.rpow_le_rpow (mul_nonneg hc_pos.le hG_pos.le) hG_le (sub_nonneg.mpr hθ1))
          (Real.rpow_nonneg (mul_nonneg hc_pos.le hG_pos.le) _)
          (Real.rpow_nonneg (div_pos zero_lt_one hpy_pos).le _)
    _ = (1 / q) * (Real.exp ((1 - θ) ^ 2 / 4) * (py / q) ^ (-θ)) := by rw [hrpow_prod]; ring
    _ ≤ (1 / q) * (2 - py / q) :=
        mul_le_mul_of_nonneg_left hθ_bound (div_pos zero_lt_one hq_pos).le

private lemma exp_talagrandConvexDist_cons_le {d : ℕ} {B : Set (Fin (d + 1) → Bool)}
    (y : Bool) (x' : Fin d → Bool) (hne : (boolSlice B y).Nonempty)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.exp ((ProbabilityTheory.talagrandConvexDist (boolCons y x') B).toReal ^ 2 / 4) ≤
      Real.exp ((1 - θ) ^ 2 / 4) *
        (Real.exp
            ((ProbabilityTheory.talagrandConvexDist x' (boolSlice B y)).toReal ^ 2 / 4) ^ θ *
          Real.exp ((ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 / 4) ^
            (1 - θ)) := by
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq := talagrandConvexDist_sq_le_convex_comb_bool y x' hne hθ0 hθ1
  calc (ProbabilityTheory.talagrandConvexDist (boolCons y x') B).toReal ^ 2 / 4
    _ ≤ ((1 - θ) ^ 2 +
          θ * (ProbabilityTheory.talagrandConvexDist x' (boolSlice B y)).toReal ^ 2 +
          (1 - θ) * (ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2) / 4 :=
        div_le_div_of_nonneg_right hsq (by norm_num)
    _ = (1 - θ) ^ 2 / 4 +
          ((ProbabilityTheory.talagrandConvexDist x' (boolSlice B y)).toReal ^ 2 / 4 * θ +
            (ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 / 4 * (1 - θ)) := by
        ring

private lemma talagrandBoolFiberAvg_le_of_nonempty {d : ℕ} {B : Set (Fin (d + 1) → Bool)}
    (y : Bool) [DecidablePred (· ∈ boolSlice B y)] [DecidablePred (· ∈ boolProj B)]
    (hne : (boolSlice B y).Nonempty)
    (ih_slice : boolCubeProb (boolSlice B y) * talagrandBoolExpAvg (boolSlice B y) ≤ 1)
    (ih_proj : boolCubeProb (boolProj B) * talagrandBoolExpAvg (boolProj B) ≤ 1) :
    talagrandBoolFiberAvg B y ≤
      (1 / boolCubeProb (boolProj B)) *
        (2 - boolCubeProb (boolSlice B y) / boolCubeProb (boolProj B)) := by
  have hproj_ne : (boolProj B).Nonempty := hne.imp fun _ hz' ↦ ⟨y, hz'⟩
  have hpy_pos : 0 < boolCubeProb (boolSlice B y) := boolCubeProb_pos hne
  have hq_pos : 0 < boolCubeProb (boolProj B) := boolCubeProb_pos hproj_ne
  have hpy_le_q : boolCubeProb (boolSlice B y) ≤ boolCubeProb (boolProj B) :=
    boolCubeProb_mono fun _ hz ↦ ⟨y, hz⟩
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ_bound⟩ := exists_mem_Icc_exp_mul_rpow_le_two_sub
    (div_pos hpy_pos hq_pos) ((div_le_one hq_pos).mpr hpy_le_q)
  have hf_pos : 0 < ∑ x' : Fin d → Bool,
      Real.exp ((ProbabilityTheory.talagrandConvexDist x' (boolSlice B y)).toReal ^ 2 / 4) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hg_pos : 0 < ∑ x' : Fin d → Bool,
      Real.exp ((ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 / 4) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsum_le : ∑ x' : Fin d → Bool,
      Real.exp ((ProbabilityTheory.talagrandConvexDist (boolCons y x') B).toReal ^ 2 / 4) ≤
        Real.exp ((1 - θ) ^ 2 / 4) *
          ((∑ x' : Fin d → Bool,
              Real.exp ((ProbabilityTheory.talagrandConvexDist x' (boolSlice B y)).toReal ^ 2 / 4))
                ^ θ *
            (∑ x' : Fin d → Bool,
              Real.exp ((ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 / 4))
                ^ (1 - θ)) := by
    calc ∑ x' : Fin d → Bool,
          Real.exp ((ProbabilityTheory.talagrandConvexDist (boolCons y x') B).toReal ^ 2 / 4)
      _ ≤ ∑ x' : Fin d → Bool, Real.exp ((1 - θ) ^ 2 / 4) *
            (Real.exp
                ((ProbabilityTheory.talagrandConvexDist x' (boolSlice B y)).toReal ^ 2 / 4) ^ θ *
              Real.exp ((ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 / 4) ^
                (1 - θ)) :=
          Finset.sum_le_sum fun x' _ ↦ exp_talagrandConvexDist_cons_le y x' hne hθ0 hθ1
      _ = Real.exp ((1 - θ) ^ 2 / 4) * ∑ x' : Fin d → Bool,
            Real.exp
              ((ProbabilityTheory.talagrandConvexDist x' (boolSlice B y)).toReal ^ 2 / 4) ^ θ *
            Real.exp ((ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 / 4) ^
              (1 - θ) := by
          rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_rpow_mul_rpow_le hθ0 hθ1
          (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le) hf_pos hg_pos)
          (Real.exp_pos _).le
  exact holder_scale_bound (by positivity : (0 : ℝ) < ((2 : ℝ) ^ d)⁻¹) hf_pos hg_pos
    hpy_pos hq_pos hθ0 hθ1 hsum_le
    ((le_div_iff₀' hpy_pos).mpr ih_slice) ((le_div_iff₀' hq_pos).mpr ih_proj) hθ_bound

private lemma exp_one_fourth_le_two : Real.exp (1 / 4) ≤ 2 := by
  have hhalf := exp_sub_sq_add_exp_neg_le_two (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
  have hquarter : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  rw [hquarter] at hhalf
  linarith [Real.exp_pos (-(1 / 2 : ℝ))]

private lemma talagrandBoolFiberAvg_le_of_not_nonempty {d : ℕ} {B : Set (Fin (d + 1) → Bool)}
    (y : Bool) [DecidablePred (· ∈ boolSlice B y)] [DecidablePred (· ∈ boolProj B)]
    (hproj_ne : (boolProj B).Nonempty) (hne : ¬ (boolSlice B y).Nonempty)
    (ih_proj : boolCubeProb (boolProj B) * talagrandBoolExpAvg (boolProj B) ≤ 1) :
    talagrandBoolFiberAvg B y ≤
      (1 / boolCubeProb (boolProj B)) *
        (2 - boolCubeProb (boolSlice B y) / boolCubeProb (boolProj B)) := by
  rw [boolCubeProb_eq_zero_of_not_nonempty hne, zero_div, sub_zero]
  have hq_pos : 0 < boolCubeProb (boolProj B) := boolCubeProb_pos hproj_ne
  have hproj_le : talagrandBoolExpAvg (boolProj B) ≤ 1 / boolCubeProb (boolProj B) :=
    (le_div_iff₀' hq_pos).mpr ih_proj
  have hpt : ∀ x' : Fin d → Bool,
      Real.exp ((ProbabilityTheory.talagrandConvexDist (boolCons y x') B).toReal ^ 2 / 4) ≤
        Real.exp (1 / 4) *
          Real.exp ((ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 / 4) :=
    fun x' ↦ by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq := talagrandConvexDist_sq_le_one_add_proj_bool y x' hproj_ne
      calc (ProbabilityTheory.talagrandConvexDist (boolCons y x') B).toReal ^ 2 / 4
        _ ≤ (1 + (ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2) / 4 :=
            div_le_div_of_nonneg_right hsq (by norm_num)
        _ = 1 / 4 + (ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 / 4 :=
            add_div _ _ _
  have hsum_le : talagrandBoolFiberAvg B y ≤
      Real.exp (1 / 4) * talagrandBoolExpAvg (boolProj B) := by
    simp only [talagrandBoolFiberAvg, talagrandBoolExpAvg]
    calc ((2 : ℝ) ^ d)⁻¹ * ∑ x' : Fin d → Bool,
          Real.exp ((ProbabilityTheory.talagrandConvexDist (boolCons y x') B).toReal ^ 2 / 4)
      _ ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ x' : Fin d → Bool, Real.exp (1 / 4) *
            Real.exp ((ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ ↦ hpt x') (by positivity)
      _ = Real.exp (1 / 4) * (((2 : ℝ) ^ d)⁻¹ * ∑ x' : Fin d → Bool,
            Real.exp ((ProbabilityTheory.talagrandConvexDist x' (boolProj B)).toReal ^ 2 / 4)) := by
          rw [← Finset.mul_sum]; ring
  calc talagrandBoolFiberAvg B y
    _ ≤ Real.exp (1 / 4) * (1 / boolCubeProb (boolProj B)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hproj_le (Real.exp_pos _).le)
    _ = (1 / boolCubeProb (boolProj B)) * Real.exp (1 / 4) := mul_comm _ _
    _ ≤ (1 / boolCubeProb (boolProj B)) * 2 :=
        mul_le_mul_of_nonneg_left exp_one_fourth_le_two (div_pos zero_lt_one hq_pos).le

private lemma prod_avg_fiber_le_one {q p₀ p₁ F₀ F₁ : ℝ}
    (hq : 0 < q) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (h₀ : F₀ ≤ (1 / q) * (2 - p₀ / q)) (h₁ : F₁ ≤ (1 / q) * (2 - p₁ / q)) :
    ((p₀ + p₁) / 2) * ((F₀ + F₁) / 2) ≤ 1 := by
  set p : ℝ := (p₀ + p₁) / 2
  have hp : 0 ≤ p := div_nonneg (add_nonneg hp₀ hp₁) (by norm_num)
  have hF : (F₀ + F₁) / 2 ≤ (1 / q) * (2 - p / q) := by
    calc (F₀ + F₁) / 2
      _ ≤ ((1 / q) * (2 - p₀ / q) + (1 / q) * (2 - p₁ / q)) / 2 := by linarith
      _ = (1 / q) * (2 - p / q) := by simp only [p]; ring
  have hmul : p * ((F₀ + F₁) / 2) ≤ p * ((1 / q) * (2 - p / q)) :=
    mul_le_mul_of_nonneg_left hF hp
  have halg : p * ((1 / q) * (2 - p / q)) = 1 - (1 - p / q) ^ 2 := by
    field_simp [hq.ne']; ring
  nlinarith [sq_nonneg (1 - p / q)]

private lemma talagrand_exp_moment_bool_succ (d : ℕ)
    (ih : ∀ (C : Set (Fin d → Bool)) [DecidablePred (· ∈ C)],
      C.Nonempty → boolCubeProb C * talagrandBoolExpAvg C ≤ 1)
    {B : Set (Fin (d + 1) → Bool)} [DecidablePred (· ∈ B)] (hB : B.Nonempty) :
    boolCubeProb B * talagrandBoolExpAvg B ≤ 1 := by
  classical
  have hproj_ne : (boolProj B).Nonempty := by
    obtain ⟨z, hz⟩ := hB
    exact ⟨Fin.tail z, z 0, by rwa [boolCons_self_tail z]⟩
  have hfiber : ∀ y : Bool, talagrandBoolFiberAvg B y ≤
      (1 / boolCubeProb (boolProj B)) *
        (2 - boolCubeProb (boolSlice B y) / boolCubeProb (boolProj B)) := fun y ↦ by
    by_cases hne : (boolSlice B y).Nonempty
    · exact talagrandBoolFiberAvg_le_of_nonempty y hne (ih _ hne) (ih _ hproj_ne)
    · exact talagrandBoolFiberAvg_le_of_not_nonempty y hproj_ne hne (ih _ hproj_ne)
  rw [boolCubeProb_succ B, talagrandBoolExpAvg_succ B]
  exact prod_avg_fiber_le_one (boolCubeProb_pos hproj_ne)
    (boolCubeProb_nonneg (boolSlice B false)) (boolCubeProb_nonneg (boolSlice B true))
    (hfiber false) (hfiber true)

/-- Talagrand's exponential-moment inequality on the finite Boolean hypercube `Fin d → Bool`:
for any nonempty `B ⊆ Fin d → Bool`,
`(|B| / 2^d) * (2^(-d) * ∑ x, exp (talagrandConvexDist x B ^ 2 / 4)) ≤ 1`. -/
theorem talagrand_exp_moment_bool (d : ℕ) {B : Set (Fin d → Bool)} [DecidablePred (· ∈ B)]
    (hB : B.Nonempty) :
    (((Finset.univ.filter (· ∈ B)).card : ℝ) / (2 : ℝ) ^ d) *
      (((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool,
        Real.exp ((ProbabilityTheory.talagrandConvexDist x B).toReal ^ 2 / 4)) ≤ 1 := by
  change boolCubeProb B * talagrandBoolExpAvg B ≤ 1
  induction d with
  | zero =>
    obtain ⟨y₀, hy₀⟩ := hB
    have hsum : ∑ x : Fin 0 → Bool,
        Real.exp ((ProbabilityTheory.talagrandConvexDist x B).toReal ^ 2 / 4) = 1 := by
      have hterm : ∀ x : Fin 0 → Bool,
          Real.exp ((ProbabilityTheory.talagrandConvexDist x B).toReal ^ 2 / 4) = 1 := fun x ↦ by
        have hxB : x ∈ B := by rwa [show x = y₀ from funext fun i ↦ i.elim0]
        simp [hxB]
      simp [hterm]
    have hcard : (Finset.univ.filter (· ∈ B)).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    simp only [boolCubeProb, talagrandBoolExpAvg, hsum, pow_zero, div_one, inv_one, mul_one]
    exact_mod_cast hcard
  | succ d ih =>
    exact talagrand_exp_moment_bool_succ d (fun C _ hC ↦ ih hC) hB

/-! ### 3. Sign-Vector Transport and Euclidean Distance Domination -/

private lemma signVecOfBool_apply_eq_iff {d : ℕ} (b b' : Fin d → Bool) (j : Fin d) :
    Discrepancy.signVecOfBool b j = Discrepancy.signVecOfBool b' j ↔ b j = b' j := by
  cases hb : b j <;> cases hb' : b' j <;>
    simp only [Discrepancy.signVecOfBool_apply, hb, hb'] <;> norm_num

/-- Talagrand's convex distance is preserved under the canonical map
`Discrepancy.signVecOfBool : (Fin d → Bool) → (Fin d → ℝ)`. -/
theorem talagrandConvexDist_signVecOfBool_image {d : ℕ} (b : Fin d → Bool)
    (B : Set (Fin d → Bool)) :
    ProbabilityTheory.talagrandConvexDist (Discrepancy.signVecOfBool b)
        (Discrepancy.signVecOfBool '' B) =
      ProbabilityTheory.talagrandConvexDist b B := by
  rw [ProbabilityTheory.talagrandConvexDist_def, ProbabilityTheory.talagrandConvexDist_def]
  refine iSup_congr fun w ↦ congrArg sInf ?_
  rw [Set.image_image]
  refine congrArg (· '' B) (funext fun b' ↦ ?_)
  have hset : {j | Discrepancy.signVecOfBool b j ≠ Discrepancy.signVecOfBool b' j} =
      {j | b j ≠ b' j} := by
    ext j
    simp only [Set.mem_ofPred_eq, ne_eq, signVecOfBool_apply_eq_iff]
  rw [hset]

/-- For a convex set `K ⊆ Fin d → ℝ` whose intersection `A = K ∩ {-1, 1}^d` is nonempty, every
sign vector `x ∈ {-1, 1}^d` satisfies `euclidDistSet x K ^ 2 ≤ 4 * (talagrandConvexDist x A)^2`.
-/
theorem euclidDistSet_sq_le_four_mul_talagrandConvexDist_sq {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : Convex ℝ K) (hA : ({y ∈ K | Discrepancy.IsSignVector y}).Nonempty)
    {x : Fin d → ℝ} (hx : Discrepancy.IsSignVector x) :
    euclidDistSet x K ^ 2 ≤
      4 * (ProbabilityTheory.talagrandConvexDist x
        {y ∈ K | Discrepancy.IsSignVector y}).toReal ^ 2 := by
  set A : Set (Fin d → ℝ) := {y ∈ K | Discrepancy.IsSignVector y}
  obtain ⟨v, ⟨hvK, hv_eq⟩, _⟩ :=
    ProbabilityTheory.exists_mem_convexHull_disagreementVec_norm_eq x hA
  set S : Set (Fin d → ℝ) := {u : Fin d → ℝ | ∃ y ∈ K, ∀ i, |x i - y i| ≤ 2 * u i}
  have hsub : ProbabilityTheory.talagrandDisagreementVec x '' A ⊆ S := by
    rintro _ ⟨y, hyA, rfl⟩
    refine ⟨y, hyA.1, fun i ↦ ?_⟩
    by_cases hxy : x i = y i
    · simp [hxy]
    · rw [ProbabilityTheory.talagrandDisagreementVec_apply_of_ne hxy, mul_one]
      have hx1 : |x i| = 1 := hx.abs_eq_one i
      have hy1 : |y i| = 1 := hyA.2.abs_eq_one i
      linarith [abs_sub_le (x i) 0 (y i), show |x i - 0| = 1 by simpa using hx1,
        show |0 - y i| = 1 by simpa using hy1]
  have hS_conv : Convex ℝ S := by
    rintro u₁ ⟨y₁, hy₁, h₁⟩ u₂ ⟨y₂, hy₂, h₂⟩ p q hp hq hpq
    refine ⟨p • y₁ + q • y₂, hK hy₁ hy₂ hp hq hpq, fun i ↦ ?_⟩
    have hsplit : x i - (p • y₁ + q • y₂) i = p * (x i - y₁ i) + q * (x i - y₂ i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination x i * hpq.symm
    calc |x i - (p • y₁ + q • y₂) i|
        ≤ |p * (x i - y₁ i)| + |q * (x i - y₂ i)| := by rw [hsplit]; exact abs_add_le _ _
      _ = p * |x i - y₁ i| + q * |x i - y₂ i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
      _ ≤ p * (2 * u₁ i) + q * (2 * u₂ i) := by gcongr; exacts [h₁ i, h₂ i]
      _ = 2 * (p • u₁ + q • u₂) i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨y, hyK, hy_bound⟩ := convexHull_min hsub hS_conv hvK
  have hv_sq : ∑ i, v i ^ 2 = (ProbabilityTheory.talagrandConvexDist x A).toReal ^ 2 := by
    have := congrArg ENNReal.toReal hv_eq
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
    rw [← this, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hdist_le : euclidDistSet x K ^ 2 ≤ euclidNorm (x - y) ^ 2 :=
    pow_le_pow_left₀ (euclidDistSet_nonneg x K) (euclidDistSet_le_euclidNorm_sub hyK) 2
  have hsum_le : ∑ i : Fin d, (x i - y i) ^ 2 ≤ 4 * ∑ i : Fin d, v i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : (x i - y i) ^ 2 ≤ (2 * v i) ^ 2 := by
      rw [← sq_abs (x i - y i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy_bound i) 2
    linarith
  calc euclidDistSet x K ^ 2
      ≤ euclidNorm (x - y) ^ 2 := hdist_le
    _ = ∑ i : Fin d, (x i - y i) ^ 2 := euclidNorm_sq (x - y)
    _ ≤ 4 * ∑ i : Fin d, v i ^ 2 := hsum_le
    _ = 4 * (ProbabilityTheory.talagrandConvexDist x A).toReal ^ 2 := by rw [hv_sq]

/-! ### 4. Main Hypercube Concentration Theorem -/

/-- **Talagrand's Euclidean-distance concentration inequality on the sign hypercube**:
for any convex set `K ⊆ Fin d → ℝ` with `0 < (Discrepancy.rademacherPiFin d).real K`,
`∫ ε, exp (euclidDistSet ε K ^ 2 / 16) ∂(Discrepancy.rademacherPiFin d) ≤ 1 / P(K)`
(requiring no closedness assumption on `K`). -/
theorem talagrand_euclidDistSet_exp_le (d : ℕ) {K : Set (Fin d → ℝ)} (hK : Convex ℝ K)
    (hpos : 0 < (Discrepancy.rademacherPiFin d).real K) :
    ∫ ε, Real.exp (euclidDistSet ε K ^ 2 / 16) ∂(Discrepancy.rademacherPiFin d) ≤
      1 / (Discrepancy.rademacherPiFin d).real K := by
  classical
  let A : Set (Fin d → ℝ) := {y ∈ K | Discrepancy.IsSignVector y}
  let B : Set (Fin d → Bool) := {b | Discrepancy.signVecOfBool b ∈ K}
  have hmeas_eq : (Discrepancy.rademacherPiFin d).real K =
      ((Finset.univ.filter (· ∈ B)).card : ℝ) / (2 : ℝ) ^ d := by
    simpa [B] using rademacherPiFin_real_eq_card_filter d (· ∈ K)
  have hB : B.Nonempty := by
    rw [hmeas_eq] at hpos
    have hcard_pos : 0 < (Finset.univ.filter (· ∈ B)).card := by
      by_contra h0
      have hcz : (Finset.univ.filter (· ∈ B)).card = 0 := by omega
      simp [hcz] at hpos
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨b, (Finset.mem_filter.mp hb).2⟩
  have hA : A.Nonempty := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨Discrepancy.signVecOfBool b, hb, Discrepancy.isSignVector_signVecOfBool b⟩
  have himg : Discrepancy.signVecOfBool '' B = A := by
    ext y
    simp only [Set.mem_image, B, A, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, hbK, rfl⟩
      exact ⟨hbK, Discrepancy.isSignVector_signVecOfBool b⟩
    · rintro ⟨hyK, hy_sign⟩
      obtain ⟨b, rfl⟩ := Discrepancy.exists_bool_eq_signVecOfBool hy_sign
      exact ⟨b, hyK, rfl⟩
  have hint_eq : ∫ ε, Real.exp (euclidDistSet ε K ^ 2 / 16) ∂(Discrepancy.rademacherPiFin d) =
      ((2 : ℝ) ^ d)⁻¹ * ∑ b : Fin d → Bool,
        Real.exp (euclidDistSet (Discrepancy.signVecOfBool b) K ^ 2 / 16) := by
    rw [integral_rademacherPiFin, smul_eq_mul]
  have hint_le : ∫ ε, Real.exp (euclidDistSet ε K ^ 2 / 16) ∂(Discrepancy.rademacherPiFin d) ≤
      ((2 : ℝ) ^ d)⁻¹ * ∑ b : Fin d → Bool,
        Real.exp ((ProbabilityTheory.talagrandConvexDist b B).toReal ^ 2 / 4) := by
    rw [hint_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ Real.exp_le_exp.mpr ?_)
      (by positivity)
    have hdom := euclidDistSet_sq_le_four_mul_talagrandConvexDist_sq hK hA
      (Discrepancy.isSignVector_signVecOfBool b)
    have hdist : ProbabilityTheory.talagrandConvexDist (Discrepancy.signVecOfBool b) A =
        ProbabilityTheory.talagrandConvexDist b B := by
      rw [← himg]
      exact talagrandConvexDist_signVecOfBool_image b B
    change _ ≤ (ProbabilityTheory.talagrandConvexDist b B).toReal ^ 2 / 4
    rw [← hdist]
    linarith
  have hprod_le : (Discrepancy.rademacherPiFin d).real K *
      ∫ ε, Real.exp (euclidDistSet ε K ^ 2 / 16) ∂(Discrepancy.rademacherPiFin d) ≤ 1 := by
    calc (Discrepancy.rademacherPiFin d).real K *
          ∫ ε, Real.exp (euclidDistSet ε K ^ 2 / 16) ∂(Discrepancy.rademacherPiFin d)
      _ ≤ (Discrepancy.rademacherPiFin d).real K * (((2 : ℝ) ^ d)⁻¹ * ∑ b : Fin d → Bool,
            Real.exp ((ProbabilityTheory.talagrandConvexDist b B).toReal ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left hint_le hpos.le
      _ = (((Finset.univ.filter (· ∈ B)).card : ℝ) / (2 : ℝ) ^ d) *
            (((2 : ℝ) ^ d)⁻¹ * ∑ b : Fin d → Bool,
              Real.exp ((ProbabilityTheory.talagrandConvexDist b B).toReal ^ 2 / 4)) := by
          rw [hmeas_eq]
      _ ≤ 1 := talagrand_exp_moment_bool d hB
  exact (le_div_iff₀' hpos).mpr hprod_le

end Papers.arxiv_2609_34471
