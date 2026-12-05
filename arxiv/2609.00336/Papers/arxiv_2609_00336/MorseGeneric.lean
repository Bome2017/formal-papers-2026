module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Goncalo Oliveira, "Critical points of point charge potentials along lines", arXiv:2609.00336,
https://arxiv.org/abs/2609.00336. Original paper copyright (c) 2026 Goncalo Oliveira, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_00336.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Sard.EqualDimension

/-!
# Generic Morse Perturbations for Collinear Planar Potentials

Proves that any collinear planar point-charge potential `U_q` (`p > 0`, pairwise distinct source
locations `x_1, ..., x_m`, nonzero charges `q_r ≠ 0`) admits an arbitrarily small perturbation `q'`
of the charges such that all `q'_r ≠ 0`, the total charge `∑ r, q'_r ≠ 0`, and all critical points
of `U_{q'}` on `ℝ² \ {(x_r, 0)}` are nondegenerate.

The proof treats `m = 1` directly (no critical points exist) and, for `2 ≤ m`, uses linearity of
`∇ U_q` in `q` to parametrize the critical loci explicitly over the remaining charges and critical
location, applying the equal-dimensional Sard lemma
`TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin` on-axis and off-axis together with
`MeasureTheory.Measure.addHaar_submodule` for the coordinate and total-charge hyperplanes.

## Main declarations

- `Papers.arxiv_2609_00336.exists_morse_perturbation`: existence of an arbitrarily close Morse
  perturbation `q'` with nonzero individual charges and nonzero total charge.

## Source correspondence

Corresponds to `line_restriction.tex`, Section 3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00336

open Filter MeasureTheory Module Set Topology

/-! ### 1. Basic power, differentiability, and hyperplane helpers -/

private lemma rpow_mul_rpow_neg_self {u : ℝ} (hu : 0 < u) (s : ℝ) : u ^ s * u ^ (-s) = 1 := by
  rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero]

private lemma differentiableAt_fst_apply {k : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (j : Fin k) (y : (Fin k → ℝ) × G) :
    DifferentiableAt ℝ (fun w : (Fin k → ℝ) × G ↦ w.1 j) y :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).comp
    (ContinuousLinearMap.fst ℝ (Fin k → ℝ) G)).differentiableAt

private lemma hasFDerivAt_prod_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (y : E × F) :
    HasFDerivAt (fun w : E × F ↦ w.2) (ContinuousLinearMap.snd ℝ E F) y :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt

private lemma differentiableAt_prod_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (y : E × F) :
    DifferentiableAt ℝ (fun w : E × F ↦ w.2) y :=
  (hasFDerivAt_prod_snd y).differentiableAt

private lemma differentiableAt_sub_sq_rpow (xr s : ℝ) {a : ℝ} (ha : a ≠ xr) :
    DifferentiableAt ℝ (fun t : ℝ ↦ ((t - xr) ^ 2) ^ s) a := by
  have hpos : 0 < (a - xr) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ha)
  have hsq : DifferentiableAt ℝ (fun t : ℝ ↦ (t - xr) ^ 2) a :=
    ((ContinuousLinearMap.id ℝ ℝ).differentiableAt.sub_const xr).pow 2
  exact ((Real.hasDerivAt_rpow_const (p := s) (Or.inl hpos.ne')).comp_hasFDerivAt a
    hsq.hasFDerivAt).differentiableAt

private lemma differentiableAt_sq_add_sq_rpow (xr s : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < (z 0 - xr) ^ 2 + (z 1) ^ 2) :
    DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((w 0 - xr) ^ 2 + (w 1) ^ 2) ^ s) z := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 - xr) ^ 2) z :=
    (p0.differentiableAt.sub_const xr).pow 2
  have h1 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1) ^ 2) z :=
    p1.differentiableAt.pow 2
  exact ((Real.hasDerivAt_rpow_const (p := s) (Or.inl hz.ne')).comp_hasFDerivAt z
    (h0.add h1).hasFDerivAt).differentiableAt

private lemma addHaar_coord_eq_zero {m : ℕ} (r : Fin m) :
    (Measure.addHaar : Measure (Fin m → ℝ)) {q' : Fin m → ℝ | q' r = 0} = 0 := by
  let S : Submodule ℝ (Fin m → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r)
  have hne : S ≠ ⊤ := fun htop ↦ by
    have hmem : (Pi.single r (1 : ℝ) : Fin m → ℝ) ∈ S := by rw [htop]; trivial
    rw [LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_same] at hmem
    exact one_ne_zero hmem
  exact Measure.addHaar_submodule Measure.addHaar S hne

private lemma addHaar_sum_eq_zero {m : ℕ} (hm : 0 < m) :
    (Measure.addHaar : Measure (Fin m → ℝ)) {q' : Fin m → ℝ | ∑ r, q' r = 0} = 0 := by
  let L : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun q' := ∑ r, q' r
      map_add' _ _ := Finset.sum_add_distrib
      map_smul' c q' := by simp [Finset.mul_sum] }
  let S : Submodule ℝ (Fin m → ℝ) := LinearMap.ker L
  have hne : S ≠ ⊤ := fun htop ↦ by
    have hmem : (fun _ : Fin m ↦ (1 : ℝ)) ∈ S := by rw [htop]; trivial
    rw [LinearMap.mem_ker] at hmem
    simp [L, hm.ne'] at hmem
  exact Measure.addHaar_submodule Measure.addHaar S hne

/-! ### 2. Case `m = 1`: absence of critical points -/

private lemma exists_morse_perturbation_one {x : Fin 1 → ℝ} {p : ℝ} (hp : 0 < p)
    {q : Fin 1 → ℝ} (hq : ∀ r, q r ≠ 0) {O : Set (Fin 1 → ℝ)} (hO : O ∈ 𝓝 q) :
    ∃ q' ∈ O, (∀ r, q' r ≠ 0) ∧ (∑ r, q' r) ≠ 0 ∧
      TauCeti.HasNondegenerateCriticalPointsOn (collinearPotential q' x p) (collinearDomain x) := by
  refine ⟨q, mem_of_mem_nhds hO, hq, by simpa using hq 0,
    TauCeti.hasNondegenerateCriticalPointsOn_iff.mpr fun z hz hcrit ↦ ?_⟩
  exfalso
  have hne : z ≠ pt2 (x 0) 0 := (mem_collinearDomain_iff x z).mp hz 0
  have hpos : 0 < (z 0 - x 0) ^ 2 + (z 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : z 0 - x 0 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (z 0 - x 0), sq_nonneg (z 1)])
    have h1 : z 1 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (z 0 - x 0), sq_nonneg (z 1)])
    exact hne (by rw [← pt2_eta z, sub_eq_zero.mp h0, h1])
  have hrpow_pos : 0 < ((z 0 - x 0) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) :=
    Real.rpow_pos_of_pos hpos _
  have hparts := (fderiv_collinearPotential_eq_zero_iff q x p hz).mp hcrit
  have hA : p * (q 0 * (x 0 - z 0) * ((z 0 - x 0) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) = 0 := by
    simpa [collinearPartialA_def] using hparts.1
  have hB : -p * z 1 * (q 0 * ((z 0 - x 0) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) = 0 := by
    simpa [collinearPartialB_def] using hparts.2
  have hz0 : z 0 = x 0 := by
    rcases mul_eq_zero.mp hA with hp0 | hrest
    · exact absurd hp0 hp.ne'
    · rcases mul_eq_zero.mp hrest with hq0 | hr0
      · exact (sub_eq_zero.mp ((mul_eq_zero.mp hq0).resolve_left (hq 0))).symm
      · exact absurd hr0 hrpow_pos.ne'
  have hz1 : z 1 = 0 := by
    rcases mul_eq_zero.mp hB with hpb | hrest
    · exact (mul_eq_zero.mp hpb).resolve_left (neg_ne_zero.mpr hp.ne')
    · rcases mul_eq_zero.mp hrest with hq0 | hr0
      · exact absurd hq0 (hq 0)
      · exact absurd hr0 hrpow_pos.ne'
  exact hne (by rw [← pt2_eta z, hz0, hz1])

/-! ### 3. On-axis critical locus and Sard nullity (`2 ≤ m`) -/

private def onAxisEquiv {m : ℕ} (hm : 1 ≤ m) : Fin ((m - 1) + 1) ≃ Fin m :=
  finCongr (Nat.sub_add_cancel hm)

private def onAxisSucc {m : ℕ} (hm : 1 ≤ m) (j : Fin (m - 1)) : Fin m :=
  onAxisEquiv hm j.succ

private lemma sum_fin_eq_zero_add {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) :
    ∑ r : Fin m, f r = f ⟨0, hm⟩ + ∑ j : Fin (m - 1), f (onAxisSucc hm j) := by
  rw [← Fintype.sum_equiv (onAxisEquiv hm) (fun k ↦ f (onAxisEquiv hm k)) f (fun _ ↦ rfl),
    Fin.sum_univ_succ]
  rfl

private def onAxisZeroCharge {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) (p : ℝ)
    (qRest : Fin (m - 1) → ℝ) (a : ℝ) : ℝ :=
  -((x ⟨0, hm⟩ - a)⁻¹ * ((a - x ⟨0, hm⟩) ^ 2) ^ ((p + 2) / 2)) *
    ∑ j : Fin (m - 1), qRest j * (x (onAxisSucc hm j) - a) *
      ((a - x (onAxisSucc hm j)) ^ 2) ^ (-(p + 2) / 2)

private def onAxisChargeMap {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) (p : ℝ)
    (y : (Fin (m - 1) → ℝ) × ℝ) : Fin m → ℝ :=
  fun r ↦ Fin.cons (α := fun _ ↦ ℝ) (onAxisZeroCharge hm x p y.1 y.2) y.1 ((onAxisEquiv hm).symm r)

private lemma onAxisChargeMap_zero {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) (p : ℝ)
    (qRest : Fin (m - 1) → ℝ) (a : ℝ) :
    onAxisChargeMap hm x p (qRest, a) ⟨0, hm⟩ = onAxisZeroCharge hm x p qRest a := by
  have h0 : (onAxisEquiv hm).symm ⟨0, hm⟩ = 0 := (onAxisEquiv hm).symm_apply_eq.mpr rfl
  rw [onAxisChargeMap, h0, Fin.cons_zero]

private lemma onAxisChargeMap_succ {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) (p : ℝ)
    (qRest : Fin (m - 1) → ℝ) (a : ℝ) (j : Fin (m - 1)) :
    onAxisChargeMap hm x p (qRest, a) (onAxisSucc hm j) = qRest j := by
  have hj : (onAxisEquiv hm).symm (onAxisSucc hm j) = j.succ :=
    (onAxisEquiv hm).symm_apply_eq.mpr rfl
  rw [onAxisChargeMap, hj, Fin.cons_succ]

private lemma collinearPartialA_onAxisChargeMap {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) (p : ℝ)
    (qRest : Fin (m - 1) → ℝ) {a : ℝ} (ha : ∀ r, a ≠ x r) :
    collinearPartialA (onAxisChargeMap hm x p (qRest, a)) x p a 0 = 0 := by
  rw [collinearPartialA_def, sum_fin_eq_zero_add hm]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    onAxisChargeMap_zero, onAxisChargeMap_succ]
  have hx0 : x ⟨0, hm⟩ - a ≠ 0 := sub_ne_zero.mpr (ha ⟨0, hm⟩).symm
  have hpos0 : 0 < (a - x ⟨0, hm⟩) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ha ⟨0, hm⟩))
  rw [onAxisZeroCharge]
  set S := ∑ j : Fin (m - 1),
    qRest j * (x (onAxisSucc hm j) - a) * ((a - x (onAxisSucc hm j)) ^ 2) ^ (-(p + 2) / 2)
  have hfirst : -((x ⟨0, hm⟩ - a)⁻¹ * ((a - x ⟨0, hm⟩) ^ 2) ^ ((p + 2) / 2)) * S *
      (x ⟨0, hm⟩ - a) * ((a - x ⟨0, hm⟩) ^ 2) ^ (-(p + 2) / 2) = -S := by
    calc -((x ⟨0, hm⟩ - a)⁻¹ * ((a - x ⟨0, hm⟩) ^ 2) ^ ((p + 2) / 2)) * S *
          (x ⟨0, hm⟩ - a) * ((a - x ⟨0, hm⟩) ^ 2) ^ (-(p + 2) / 2)
        = -(((x ⟨0, hm⟩ - a)⁻¹ * (x ⟨0, hm⟩ - a)) *
            (((a - x ⟨0, hm⟩) ^ 2) ^ ((p + 2) / 2) * ((a - x ⟨0, hm⟩) ^ 2) ^ (-(p + 2) / 2)) *
            S) := by ring
      _ = -(1 * 1 * S) := by
            rw [inv_mul_cancel₀ hx0, show -(p + 2) / 2 = -((p + 2) / 2) by ring,
              rpow_mul_rpow_neg_self hpos0]
      _ = -S := by ring
  rw [hfirst, neg_add_cancel, mul_zero]

private lemma eq_onAxisChargeMap_of_collinearPartialA {m : ℕ} (hm : 1 ≤ m) {x : Fin m → ℝ}
    {p : ℝ} (hp : 0 < p) {q' : Fin m → ℝ} {a : ℝ} (ha : ∀ r, a ≠ x r)
    (hA : collinearPartialA q' x p a 0 = 0) :
    q' = onAxisChargeMap hm x p (fun j ↦ q' (onAxisSucc hm j), a) := by
  rw [collinearPartialA_def, sum_fin_eq_zero_add hm] at hA
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hA
  have hsum : q' ⟨0, hm⟩ * (x ⟨0, hm⟩ - a) * ((a - x ⟨0, hm⟩) ^ 2) ^ (-(p + 2) / 2) +
      ∑ j : Fin (m - 1), q' (onAxisSucc hm j) * (x (onAxisSucc hm j) - a) *
        ((a - x (onAxisSucc hm j)) ^ 2) ^ (-(p + 2) / 2) = 0 :=
    (mul_eq_zero.mp hA).resolve_left hp.ne'
  have hx0 : x ⟨0, hm⟩ - a ≠ 0 := sub_ne_zero.mpr (ha ⟨0, hm⟩).symm
  have hpos0 : 0 < (a - x ⟨0, hm⟩) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ha ⟨0, hm⟩))
  have hmul : q' ⟨0, hm⟩ * (x ⟨0, hm⟩ - a) * ((a - x ⟨0, hm⟩) ^ 2) ^ (-(p + 2) / 2) =
      -(∑ j : Fin (m - 1), q' (onAxisSucc hm j) * (x (onAxisSucc hm j) - a) *
        ((a - x (onAxisSucc hm j)) ^ 2) ^ (-(p + 2) / 2)) := eq_neg_of_add_eq_zero_left hsum
  have h0 : q' ⟨0, hm⟩ = onAxisZeroCharge hm x p (fun j ↦ q' (onAxisSucc hm j)) a := by
    rw [onAxisZeroCharge]
    calc q' ⟨0, hm⟩
        = ((x ⟨0, hm⟩ - a)⁻¹ * (x ⟨0, hm⟩ - a)) *
            (((a - x ⟨0, hm⟩) ^ 2) ^ ((p + 2) / 2) *
              ((a - x ⟨0, hm⟩) ^ 2) ^ (-(p + 2) / 2)) * q' ⟨0, hm⟩ := by
          rw [inv_mul_cancel₀ hx0, show -(p + 2) / 2 = -((p + 2) / 2) by ring,
            rpow_mul_rpow_neg_self hpos0, one_mul, one_mul]
      _ = ((x ⟨0, hm⟩ - a)⁻¹ * ((a - x ⟨0, hm⟩) ^ 2) ^ ((p + 2) / 2)) *
            (q' ⟨0, hm⟩ * (x ⟨0, hm⟩ - a) * ((a - x ⟨0, hm⟩) ^ 2) ^ (-(p + 2) / 2)) := by ring
      _ = -((x ⟨0, hm⟩ - a)⁻¹ * ((a - x ⟨0, hm⟩) ^ 2) ^ ((p + 2) / 2)) *
            ∑ j : Fin (m - 1), q' (onAxisSucc hm j) * (x (onAxisSucc hm j) - a) *
              ((a - x (onAxisSucc hm j)) ^ 2) ^ (-(p + 2) / 2) := by rw [hmul]; ring
  ext r
  obtain ⟨k, rfl⟩ := (onAxisEquiv hm).surjective r
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · exact (onAxisChargeMap_zero hm x p (fun j ↦ q' (onAxisSucc hm j)) a).symm ▸ h0
  · exact (onAxisChargeMap_succ hm x p (fun j ↦ q' (onAxisSucc hm j)) a j).symm

private lemma differentiableAt_onAxisChargeMap {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) (p : ℝ)
    {y : (Fin (m - 1) → ℝ) × ℝ} (ha : ∀ r, y.2 ≠ x r) :
    DifferentiableAt ℝ (onAxisChargeMap hm x p) y := by
  refine differentiableAt_pi.mpr fun r ↦ ?_
  have hzero : DifferentiableAt ℝ (fun w : (Fin (m - 1) → ℝ) × ℝ ↦
      onAxisZeroCharge hm x p w.1 w.2) y := by
    have hinv : DifferentiableAt ℝ (fun w : (Fin (m - 1) → ℝ) × ℝ ↦ (x ⟨0, hm⟩ - w.2)⁻¹) y :=
      ((differentiableAt_const _).sub (differentiableAt_prod_snd y)).inv
        (sub_ne_zero.mpr (ha ⟨0, hm⟩).symm)
    have hrpow0 := (differentiableAt_sub_sq_rpow (x ⟨0, hm⟩) ((p + 2) / 2) (ha ⟨0, hm⟩)).comp y
      (differentiableAt_prod_snd y)
    have hsum : DifferentiableAt ℝ (fun w : (Fin (m - 1) → ℝ) × ℝ ↦
        ∑ j : Fin (m - 1), w.1 j * (x (onAxisSucc hm j) - w.2) *
          ((w.2 - x (onAxisSucc hm j)) ^ 2) ^ (-(p + 2) / 2)) y := by
      refine DifferentiableAt.fun_sum fun j _ ↦ ?_
      have hrpowj := (differentiableAt_sub_sq_rpow (x (onAxisSucc hm j)) (-(p + 2) / 2)
        (ha (onAxisSucc hm j))).comp y (differentiableAt_prod_snd y)
      exact ((differentiableAt_fst_apply j y).mul
        ((differentiableAt_const _).sub (differentiableAt_prod_snd y))).mul hrpowj
    exact (hinv.mul hrpow0).neg.mul hsum
  rcases Fin.eq_zero_or_eq_succ ((onAxisEquiv hm).symm r) with hk0 | ⟨j, hkj⟩
  · simpa [onAxisChargeMap, hk0] using hzero
  · simpa [onAxisChargeMap, hkj] using differentiableAt_fst_apply j y

private lemma isNondegenerateCriticalPoint_onAxis_of_partialAA_ne_zero {m : ℕ} {q' x : Fin m → ℝ}
    {p : ℝ} (hp : 0 < p) {a : ℝ} (hz : pt2 a 0 ∈ collinearDomain x)
    (hcrit : fderiv ℝ (collinearPotential q' x p) (pt2 a 0) = 0)
    (haa : collinearPartialAA q' x p a 0 ≠ 0) :
    TauCeti.IsNondegenerateCriticalPoint (collinearPotential q' x p) (pt2 a 0) := by
  have hrel := axis_hessian_relation_collinearPotential q' x p a hz
  rw [hessianMatrix_collinearPotential_00 q' x p hz,
    hessianMatrix_collinearPotential_11 q' x p hz, pt2_zero, pt2_one] at hrel
  have hp1 : p + 1 ≠ 0 := by linarith
  have hbb : collinearPartialBB q' x p a 0 = -collinearPartialAA q' x p a 0 / (p + 1) := by
    field_simp [hp1]; linarith
  have hdet : (Matrix.hessianMatrix (collinearPotential q' x p) (pt2 a 0)).det < 0 := by
    rw [Matrix.det_fin_two, hessianMatrix_collinearPotential_00 q' x p hz,
      hessianMatrix_collinearPotential_01 q' x p hz,
      hessianMatrix_collinearPotential_10 q' x p hz,
      hessianMatrix_collinearPotential_11 q' x p hz, pt2_zero, pt2_one,
      collinearPartialAB_zero, mul_zero, sub_zero, hbb]
    have hnum : 0 < (collinearPartialAA q' x p a 0) ^ 2 := sq_pos_of_ne_zero haa
    rw [show collinearPartialAA q' x p a 0 * (-collinearPartialAA q' x p a 0 / (p + 1)) =
      -(collinearPartialAA q' x p a 0 ^ 2) / (p + 1) by ring]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (by linarith)
  exact ((isSaddlePoint_iff_det_hessian_neg (contDiffAt_collinearPotential q' x p 2 hz)
    hcrit).mpr hdet).1

private lemma not_surjective_fderiv_onAxisChargeMap_of_partialAA_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {x : Fin m → ℝ} {p : ℝ} (hp : 0 < p) {y : (Fin (m - 1) → ℝ) × ℝ}
    (ha : ∀ r, y.2 ≠ x r)
    (haa : collinearPartialAA (onAxisChargeMap hm x p y) x p y.2 0 = 0) :
    ¬ Function.Surjective (fderiv ℝ (onAxisChargeMap hm x p) y) := by
  set a := y.2
  set q' := onAxisChargeMap hm x p y
  have hz : pt2 a 0 ∈ collinearDomain x := (mem_collinearDomain_pt2_iff x a 0).mpr fun _ ↦ ha
  let Φ₀ : (Fin m → ℝ) × ℝ → ℝ := fun w ↦ collinearPartialA w.1 x p w.2 0
  have hΦ₀_diff : DifferentiableAt ℝ Φ₀ (q', a) := by
    have hΦ₀_eq : Φ₀ = fun w : (Fin m → ℝ) × ℝ ↦
        p * ∑ r : Fin m, w.1 r * (x r - w.2) * ((w.2 - x r) ^ 2) ^ (-(p + 2) / 2) := by
      ext w
      simp [Φ₀, collinearPartialA_def]
    rw [hΦ₀_eq]
    refine (DifferentiableAt.fun_sum fun r _ ↦ ?_).const_mul p
    have hq := differentiableAt_fst_apply r (q', a)
    have hxa : DifferentiableAt ℝ (fun w : (Fin m → ℝ) × ℝ ↦ x r - w.2) (q', a) :=
      (differentiableAt_const _).sub (differentiableAt_prod_snd (q', a))
    have hrpow : DifferentiableAt ℝ (fun w : (Fin m → ℝ) × ℝ ↦
        ((w.2 - x r) ^ 2) ^ (-(p + 2) / 2)) (q', a) :=
      ((differentiableAt_sub_sq_rpow (x r) (-(p + 2) / 2) (a := a) (ha r)).comp (q', a)
        (differentiableAt_prod_snd (q', a)) : DifferentiableAt ℝ
        ((fun t : ℝ ↦ ((t - x r) ^ 2) ^ (-(p + 2) / 2)) ∘ fun w : (Fin m → ℝ) × ℝ ↦ w.2)
        (q', a))
    exact (hq.mul hxa).mul hrpow
  let L₀ : (Fin m → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (pt2 1 0)).comp (collinearPotentialFDerivLM x p (pt2 a 0))
  have hL₀_apply (u : Fin m → ℝ) : L₀ u = collinearPartialA u x p a 0 := by
    simp [L₀, collinearPotentialFDerivLM_apply]
  have hΦ₀_inl : (fderiv ℝ Φ₀ (q', a)).comp
      (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ) = L₀ := by
    have h1 : HasFDerivAt (fun u : Fin m → ℝ ↦ Φ₀ (u, a)) L₀ q' := by
      rw [show (fun u : Fin m → ℝ ↦ Φ₀ (u, a)) = L₀ from funext fun u ↦ (hL₀_apply u).symm]
      exact L₀.hasFDerivAt
    have h2 : HasFDerivAt (fun u : Fin m → ℝ ↦ (u, a))
        (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ) q' := by
      simpa using (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ).hasFDerivAt.add_const (0, a)
    exact (hΦ₀_diff.hasFDerivAt.comp (f := fun u : Fin m → ℝ ↦ (u, a)) q' h2).unique h1
  have hS₀ : IsOpen {b : ℝ | ∀ r, b ≠ x r} := by
    rw [show {b : ℝ | ∀ r, b ≠ x r} = ⋂ r : Fin m, {b : ℝ | b ≠ x r} from by ext b; simp]
    exact isOpen_iInter_of_finite fun _ ↦ isOpen_ne
  have hΦ₀_inr : fderiv ℝ Φ₀ (q', a) (0, 1) = 0 := by
    have hev : (fun b : ℝ ↦ fderiv ℝ (collinearPotential q' x p) (pt2 b 0) (pt2 1 0)) =ᶠ[𝓝 a]
        fun b ↦ Φ₀ (q', b) := by
      filter_upwards [hS₀.mem_nhds ha] with b hb
      have hbz : pt2 b 0 ∈ collinearDomain x := (mem_collinearDomain_pt2_iff x b 0).mpr fun _ ↦ hb
      simp [Φ₀, fderiv_collinearPotential_apply q' x p hbz]
    have hU2 : HasFDerivAt (fderiv ℝ (collinearPotential q' x p))
        (fderiv ℝ (fderiv ℝ (collinearPotential q' x p)) (pt2 a 0)) (pt2 a 0) :=
      (contDiffAt_collinearPotential q' x p 2 hz).hasFDerivAt_fderiv le_rfl
    have hline : HasDerivAt (fun b : ℝ ↦ pt2 b 0) (pt2 1 0) a := by
      rw [show (fun b : ℝ ↦ pt2 b 0) = fun b ↦ b • pt2 1 0 from by
        ext b i; fin_cases i <;> simp]
      simpa using (hasDerivAt_id a).smul_const (pt2 1 0)
    have hder1 : HasDerivAt (fun b : ℝ ↦ Φ₀ (q', b))
        (fderiv ℝ (fderiv ℝ (collinearPotential q' x p)) (pt2 a 0) (pt2 1 0) (pt2 1 0)) a :=
      ((ContinuousLinearMap.apply ℝ ℝ (pt2 1 0)).hasFDerivAt.comp_hasDerivAt a
        (hU2.comp_hasDerivAt a hline)).congr_of_eventuallyEq hev.symm
    have hder2 : HasDerivAt (fun b : ℝ ↦ Φ₀ (q', b)) (fderiv ℝ Φ₀ (q', a) (0, 1)) a := by
      have hγ : HasDerivAt (fun b : ℝ ↦ (q', b)) (0, (1 : ℝ)) a := by
        simpa using (hasDerivAt_const a q').prodMk (hasDerivAt_id a)
      exact hΦ₀_diff.hasFDerivAt.comp_hasDerivAt a hγ
    have heq := hder2.unique hder1
    have h00 : fderiv ℝ (fderiv ℝ (collinearPotential q' x p)) (pt2 a 0) (pt2 1 0) (pt2 1 0) =
        collinearPartialAA q' x p a 0 := by
      rw [show pt2 1 0 = EuclideanSpace.single (0 : Fin 2) 1 from by ext i; fin_cases i <;> rfl,
        ← Matrix.hessianMatrix_apply, hessianMatrix_collinearPotential_00 q' x p hz,
        pt2_zero, pt2_one]
    rw [heq, h00, haa]
  have hs₀ : IsOpen ((Set.univ : Set (Fin (m - 1) → ℝ)) ×ˢ {b : ℝ | ∀ r, b ≠ x r}) :=
    isOpen_univ.prod hS₀
  have hzero_comp : (fun w : (Fin (m - 1) → ℝ) × ℝ ↦ Φ₀ (onAxisChargeMap hm x p w, w.2)) =ᶠ[𝓝 y]
      fun _ ↦ 0 := by
    filter_upwards [hs₀.mem_nhds ⟨Set.mem_univ _, ha⟩] with w hw
    exact collinearPartialA_onAxisChargeMap hm x p w.1 hw.2
  have hcomp_diff : HasFDerivAt
      (fun w : (Fin (m - 1) → ℝ) × ℝ ↦ Φ₀ (onAxisChargeMap hm x p w, w.2))
      ((fderiv ℝ Φ₀ (q', a)).comp
        ((fderiv ℝ (onAxisChargeMap hm x p) y).prod
          (ContinuousLinearMap.snd ℝ (Fin (m - 1) → ℝ) ℝ))) y :=
    hΦ₀_diff.hasFDerivAt.comp (f := fun w : (Fin (m - 1) → ℝ) × ℝ ↦
      (onAxisChargeMap hm x p w, w.2)) y
      ((differentiableAt_onAxisChargeMap hm x p ha).hasFDerivAt.prodMk
        (hasFDerivAt_prod_snd y))
  have hfderiv0 : (fderiv ℝ Φ₀ (q', a)).comp
      ((fderiv ℝ (onAxisChargeMap hm x p) y).prod
        (ContinuousLinearMap.snd ℝ (Fin (m - 1) → ℝ) ℝ)) = 0 :=
    hcomp_diff.unique (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const 0 y) hzero_comp)
  have hvanish (v : (Fin (m - 1) → ℝ) × ℝ) :
      L₀ (fderiv ℝ (onAxisChargeMap hm x p) y v) = 0 := by
    have hv := DFunLike.congr_fun hfderiv0 v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply] at hv
    change fderiv ℝ Φ₀ (q', a) (fderiv ℝ (onAxisChargeMap hm x p) y v, v.2) = 0 at hv
    have hsplit : (fderiv ℝ (onAxisChargeMap hm x p) y v, v.2) =
        ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ (fderiv ℝ (onAxisChargeMap hm x p) y v) +
          v.2 • (0, (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, map_smul, ← ContinuousLinearMap.comp_apply, hΦ₀_inl, hΦ₀_inr,
      smul_zero, add_zero] at hv
    exact hv
  have hL₀_ne : L₀ (Pi.single ⟨0, hm⟩ 1) ≠ 0 := by
    rw [hL₀_apply, collinearPartialA_def]
    classical
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hx0 : x ⟨0, hm⟩ - a ≠ 0 := sub_ne_zero.mpr (ha ⟨0, hm⟩).symm
    have hrpow : ((a - x ⟨0, hm⟩) ^ 2) ^ (-(p + 2) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (ha ⟨0, hm⟩))) _).ne'
    exact mul_ne_zero hp.ne' (mul_ne_zero hx0 hrpow)
  intro hsurj
  obtain ⟨v, hv⟩ := hsurj (Pi.single ⟨0, hm⟩ 1)
  exact hL₀_ne (by rw [← hv]; exact hvanish v)

private lemma addHaar_onAxis_bad_eq_zero {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) (p : ℝ) :
    let s₀' : Set ((Fin (m - 1) → ℝ) × ℝ) :=
      {y | (∀ r, y.2 ≠ x r) ∧ ¬ Function.Surjective (fderiv ℝ (onAxisChargeMap hm x p) y)}
    (Measure.addHaar : Measure (Fin m → ℝ)) (onAxisChargeMap hm x p '' s₀') = 0 := by
  intro s₀'
  have hdim : Module.finrank ℝ ((Fin (m - 1) → ℝ) × ℝ) = Module.finrank ℝ (Fin m → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_self]
    omega
  refine TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin
    (f' := fderiv ℝ (onAxisChargeMap hm x p)) Measure.addHaar hdim ?_ ?_
  · intro y hy
    exact (differentiableAt_onAxisChargeMap hm x p hy.1).hasFDerivAt.hasFDerivWithinAt
  · intro y hy
    exact hy.2

/-! ### 4. Off-axis critical locus and Sard nullity (`2 ≤ m`) -/

private def offAxisEquiv {m : ℕ} (hm2 : 2 ≤ m) : Fin ((m - 2) + 2) ≃ Fin m :=
  finCongr (Nat.sub_add_cancel hm2)

private def offAxisTail {m : ℕ} (hm2 : 2 ≤ m) (j : Fin (m - 2)) : Fin m :=
  ⟨j.1 + 2, by omega⟩

private lemma sum_fin_eq_zero_one_add {m : ℕ} (hm2 : 2 ≤ m) (f : Fin m → ℝ) :
    ∑ r : Fin m, f r =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ j : Fin (m - 2), f (offAxisTail hm2 j) := by
  rw [← Fintype.sum_equiv (offAxisEquiv hm2) (fun k ↦ f (offAxisEquiv hm2 k)) f (fun _ ↦ rfl),
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : offAxisEquiv hm2 0 = ⟨0, by omega⟩ := Fin.ext rfl
  have h1 : offAxisEquiv hm2 (0 : Fin ((m - 2) + 1)).succ = ⟨1, by omega⟩ := Fin.ext rfl
  have ht (j : Fin (m - 2)) : offAxisEquiv hm2 j.succ.succ = offAxisTail hm2 j := Fin.ext rfl
  simp only [h0, h1, ht, add_assoc]

private def offAxisChargeEntry {m : ℕ} (hm2 : 2 ≤ m) (x : Fin m → ℝ) (p : ℝ) (i a : Fin m)
    (qRest : Fin (m - 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x i - x a)⁻¹ * (((z 0 - x i) ^ 2 + (z 1) ^ 2) ^ ((p + 2) / 2)) *
    ∑ j : Fin (m - 2), qRest j * (x a - x (offAxisTail hm2 j)) *
      (((z 0 - x (offAxisTail hm2 j)) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2))

private def offAxisChargeMap {m : ℕ} (hm2 : 2 ≤ m) (x : Fin m → ℝ) (p : ℝ)
    (y : (Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2)) : Fin m → ℝ :=
  fun r ↦
    if h0 : r.1 = 0 then offAxisChargeEntry hm2 x p ⟨0, by omega⟩ ⟨1, by omega⟩ y.1 y.2
    else if h1 : r.1 = 1 then offAxisChargeEntry hm2 x p ⟨1, by omega⟩ ⟨0, by omega⟩ y.1 y.2
    else y.1 ⟨r.1 - 2, by omega⟩

private lemma offAxisChargeMap_zero {m : ℕ} (hm2 : 2 ≤ m) (x : Fin m → ℝ) (p : ℝ)
    (qRest : Fin (m - 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    offAxisChargeMap hm2 x p (qRest, z) ⟨0, by omega⟩ =
      offAxisChargeEntry hm2 x p ⟨0, by omega⟩ ⟨1, by omega⟩ qRest z := by
  simp [offAxisChargeMap]

private lemma offAxisChargeMap_one {m : ℕ} (hm2 : 2 ≤ m) (x : Fin m → ℝ) (p : ℝ)
    (qRest : Fin (m - 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    offAxisChargeMap hm2 x p (qRest, z) ⟨1, by omega⟩ =
      offAxisChargeEntry hm2 x p ⟨1, by omega⟩ ⟨0, by omega⟩ qRest z := by
  simp [offAxisChargeMap]

private lemma offAxisChargeMap_tail {m : ℕ} (hm2 : 2 ≤ m) (x : Fin m → ℝ) (p : ℝ)
    (qRest : Fin (m - 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) (j : Fin (m - 2)) :
    offAxisChargeMap hm2 x p (qRest, z) (offAxisTail hm2 j) = qRest j := by
  simp [offAxisChargeMap, offAxisTail]

private lemma offAxisChargeEntry_mul_rpow {m : ℕ} (hm2 : 2 ≤ m) (x : Fin m → ℝ) (p : ℝ)
    (i a : Fin m) (qRest : Fin (m - 2) → ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : z 1 ≠ 0) :
    offAxisChargeEntry hm2 x p i a qRest z * ((z 0 - x i) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) =
      (x i - x a)⁻¹ * ∑ j : Fin (m - 2), (x a - x (offAxisTail hm2 j)) *
        (qRest j * ((z 0 - x (offAxisTail hm2 j)) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) := by
  have hpos : 0 < (z 0 - x i) ^ 2 + (z 1) ^ 2 := by
    linarith [sq_nonneg (z 0 - x i), sq_pos_of_ne_zero hz]
  have hr : ((z 0 - x i) ^ 2 + (z 1) ^ 2) ^ ((p + 2) / 2) *
      ((z 0 - x i) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) = 1 := by
    rw [show -(p + 2) / 2 = -((p + 2) / 2) by ring]
    exact rpow_mul_rpow_neg_self hpos _
  rw [offAxisChargeEntry]
  have hsum : (∑ j : Fin (m - 2), qRest j * (x a - x (offAxisTail hm2 j)) *
        ((z 0 - x (offAxisTail hm2 j)) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) =
      ∑ j : Fin (m - 2), (x a - x (offAxisTail hm2 j)) *
        (qRest j * ((z 0 - x (offAxisTail hm2 j)) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  calc (x i - x a)⁻¹ * ((z 0 - x i) ^ 2 + (z 1) ^ 2) ^ ((p + 2) / 2) *
        (∑ j : Fin (m - 2), (x a - x (offAxisTail hm2 j)) *
          (qRest j * ((z 0 - x (offAxisTail hm2 j)) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2))) *
        ((z 0 - x i) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)
      = (x i - x a)⁻¹ *
          (((z 0 - x i) ^ 2 + (z 1) ^ 2) ^ ((p + 2) / 2) *
            ((z 0 - x i) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) *
          ∑ j : Fin (m - 2), (x a - x (offAxisTail hm2 j)) *
            (qRest j * ((z 0 - x (offAxisTail hm2 j)) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) := by
        ring
    _ = (x i - x a)⁻¹ * ∑ j : Fin (m - 2), (x a - x (offAxisTail hm2 j)) *
          (qRest j * ((z 0 - x (offAxisTail hm2 j)) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) := by
        rw [hr, mul_one]

private lemma offAxisChargeMap_pair_sums {m : ℕ} (hm2 : 2 ≤ m) {x : Fin m → ℝ}
    (hx : Pairwise fun r s ↦ x r ≠ x s) (p : ℝ) (qRest : Fin (m - 2) → ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z 1 ≠ 0) :
    (∑ r : Fin m, offAxisChargeMap hm2 x p (qRest, z) r *
        ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) = 0) ∧
      (∑ r : Fin m, offAxisChargeMap hm2 x p (qRest, z) r * x r *
        ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) = 0) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hdx : x i0 - x i1 ≠ 0 := sub_ne_zero.mpr (hx hi01)
  let w : Fin (m - 2) → ℝ := fun j ↦
    qRest j * ((z 0 - x (offAxisTail hm2 j)) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)
  have hq0 : offAxisChargeMap hm2 x p (qRest, z) i0 *
      ((z 0 - x i0) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) =
      (x i0 - x i1)⁻¹ * ∑ j : Fin (m - 2), (x i1 - x (offAxisTail hm2 j)) * w j := by
    rw [offAxisChargeMap_zero]; exact offAxisChargeEntry_mul_rpow hm2 x p i0 i1 qRest hz
  have hq1 : offAxisChargeMap hm2 x p (qRest, z) i1 *
      ((z 0 - x i1) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) =
      (x i1 - x i0)⁻¹ * ∑ j : Fin (m - 2), (x i0 - x (offAxisTail hm2 j)) * w j := by
    rw [offAxisChargeMap_one]; exact offAxisChargeEntry_mul_rpow hm2 x p i1 i0 qRest hz
  have hinv_neg : (x i1 - x i0)⁻¹ = -(x i0 - x i1)⁻¹ := by
    rw [show x i1 - x i0 = -(x i0 - x i1) by ring, inv_neg]
  constructor
  · rw [sum_fin_eq_zero_one_add hm2]
    change offAxisChargeMap hm2 x p (qRest, z) i0 *
          ((z 0 - x i0) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) +
        offAxisChargeMap hm2 x p (qRest, z) i1 *
          ((z 0 - x i1) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) +
        ∑ j : Fin (m - 2), offAxisChargeMap hm2 x p (qRest, z) (offAxisTail hm2 j) *
          ((z 0 - x (offAxisTail hm2 j)) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) = 0
    rw [hq0, hq1, hinv_neg]
    simp_rw [offAxisChargeMap_tail]
    change (x i0 - x i1)⁻¹ * ∑ j, (x i1 - x (offAxisTail hm2 j)) * w j +
        -(x i0 - x i1)⁻¹ * ∑ j, (x i0 - x (offAxisTail hm2 j)) * w j + ∑ j, w j = 0
    have hid : ∑ j : Fin (m - 2),
        ((x i1 - x (offAxisTail hm2 j)) * w j - (x i0 - x (offAxisTail hm2 j)) * w j) =
        -(x i0 - x i1) * ∑ j : Fin (m - 2), w j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib, hid,
      ← mul_assoc, mul_neg, inv_mul_cancel₀ hdx, neg_one_mul, neg_add_cancel]
  · rw [sum_fin_eq_zero_one_add hm2]
    change offAxisChargeMap hm2 x p (qRest, z) i0 * x i0 *
          ((z 0 - x i0) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) +
        offAxisChargeMap hm2 x p (qRest, z) i1 * x i1 *
          ((z 0 - x i1) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) +
        ∑ j : Fin (m - 2), offAxisChargeMap hm2 x p (qRest, z) (offAxisTail hm2 j) *
          x (offAxisTail hm2 j) *
          ((z 0 - x (offAxisTail hm2 j)) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) = 0
    have hxmul0 : offAxisChargeMap hm2 x p (qRest, z) i0 * x i0 *
        ((z 0 - x i0) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) =
        (x i0 - x i1)⁻¹ * ∑ j, x i0 * ((x i1 - x (offAxisTail hm2 j)) * w j) := by
      rw [← Finset.mul_sum, ← mul_left_comm, ← hq0]; ring
    have hxmul1 : offAxisChargeMap hm2 x p (qRest, z) i1 * x i1 *
        ((z 0 - x i1) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) =
        (x i0 - x i1)⁻¹ * ∑ j, -(x i1 * ((x i0 - x (offAxisTail hm2 j)) * w j)) := by
      rw [mul_right_comm, hq1, hinv_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    have htail : ∑ j : Fin (m - 2), qRest j * x (offAxisTail hm2 j) *
          ((z 0 - x (offAxisTail hm2 j)) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) =
        ∑ j : Fin (m - 2), x (offAxisTail hm2 j) * w j :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [w]; ring
    have hid : ∑ j : Fin (m - 2),
        (x i0 * ((x i1 - x (offAxisTail hm2 j)) * w j) +
          -(x i1 * ((x i0 - x (offAxisTail hm2 j)) * w j))) =
        -(x i0 - x i1) * ∑ j : Fin (m - 2), x (offAxisTail hm2 j) * w j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [offAxisChargeMap_tail]
    rw [hxmul0, hxmul1, htail, ← mul_add, ← Finset.sum_add_distrib, hid, ← mul_assoc, mul_neg,
      inv_mul_cancel₀ hdx, neg_one_mul, neg_add_cancel]

private lemma mem_collinearDomain_of_snd_ne_zero {m : ℕ} (x : Fin m → ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z 1 ≠ 0) : z ∈ collinearDomain x :=
  (mem_collinearDomain_iff x z).mpr fun r hzr ↦ hz (by simpa using congrArg (· 1) hzr)

private lemma fderiv_collinearPotential_offAxisChargeMap {m : ℕ} (hm2 : 2 ≤ m) {x : Fin m → ℝ}
    (hx : Pairwise fun r s ↦ x r ≠ x s) (p : ℝ) (qRest : Fin (m - 2) → ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z 1 ≠ 0) :
    fderiv ℝ (collinearPotential (offAxisChargeMap hm2 x p (qRest, z)) x p) z = 0 := by
  have hz_dom := mem_collinearDomain_of_snd_ne_zero x hz
  rw [fderiv_collinearPotential_eq_zero_iff _ x p hz_dom]
  have ⟨hs0, hs1⟩ := offAxisChargeMap_pair_sums hm2 hx p qRest hz
  constructor
  · rw [collinearPartialA_def]
    have hsplit : ∑ r : Fin m, offAxisChargeMap hm2 x p (qRest, z) r * (x r - z 0) *
          ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) =
        (∑ r : Fin m, offAxisChargeMap hm2 x p (qRest, z) r * x r *
            ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) -
          z 0 * ∑ r : Fin m, offAxisChargeMap hm2 x p (qRest, z) r *
            ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsplit, hs1, hs0, mul_zero, sub_zero, mul_zero]
  · rw [collinearPartialB_def, hs0, mul_zero]

private lemma eq_offAxisChargeMap_of_fderiv_eq_zero {m : ℕ} (hm2 : 2 ≤ m) {x : Fin m → ℝ}
    (hx : Pairwise fun r s ↦ x r ≠ x s) {p : ℝ} (hp : 0 < p) {q' : Fin m → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z 1 ≠ 0)
    (hcrit : fderiv ℝ (collinearPotential q' x p) z = 0) :
    q' = offAxisChargeMap hm2 x p (fun j ↦ q' (offAxisTail hm2 j), z) := by
  have hz_dom := mem_collinearDomain_of_snd_ne_zero x hz
  have hparts := (fderiv_collinearPotential_eq_zero_iff q' x p hz_dom).mp hcrit
  have hB : ∑ r : Fin m, q' r * ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) = 0 := by
    rw [collinearPartialB_def] at hparts
    exact (mul_eq_zero.mp hparts.2).resolve_left (mul_ne_zero (neg_ne_zero.mpr hp.ne') hz)
  have hA : ∑ r : Fin m, q' r * x r * ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) = 0 := by
    rw [collinearPartialA_def] at hparts
    have h1 := (mul_eq_zero.mp hparts.1).resolve_left hp.ne'
    have hsplit : ∑ r : Fin m, q' r * (x r - z 0) *
          ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) =
        (∑ r : Fin m, q' r * x r * ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) -
          z 0 * ∑ r : Fin m, q' r * ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsplit, hB, mul_zero, sub_zero] at h1
    exact h1
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let w : Fin m → ℝ := fun r ↦ q' r * ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)
  have hsum0 : w i0 + w i1 = -∑ j : Fin (m - 2), w (offAxisTail hm2 j) := by
    rw [sum_fin_eq_zero_one_add hm2] at hB
    exact eq_neg_of_add_eq_zero_left hB
  have hsum1 : x i0 * w i0 + x i1 * w i1 =
      -∑ j : Fin (m - 2), x (offAxisTail hm2 j) * w (offAxisTail hm2 j) := by
    rw [sum_fin_eq_zero_one_add hm2] at hA
    have hA' : x i0 * w i0 + x i1 * w i1 +
        ∑ j : Fin (m - 2), x (offAxisTail hm2 j) * w (offAxisTail hm2 j) = 0 := by
      simpa only [w, mul_assoc, mul_left_comm] using hA
    exact eq_neg_of_add_eq_zero_left hA'
  have recover_entry (i a : Fin m) (hia : i ≠ a)
      (hlin : (x i - x a) * w i =
        ∑ j : Fin (m - 2), (x a - x (offAxisTail hm2 j)) * w (offAxisTail hm2 j)) :
      q' i = offAxisChargeEntry hm2 x p i a (fun j ↦ q' (offAxisTail hm2 j)) z := by
    have hpos : 0 < (z 0 - x i) ^ 2 + (z 1) ^ 2 := by
      linarith [sq_nonneg (z 0 - x i), sq_pos_of_ne_zero hz]
    have hdx : x i - x a ≠ 0 := sub_ne_zero.mpr (hx hia)
    rw [offAxisChargeEntry]
    calc q' i
        = ((x i - x a)⁻¹ * (x i - x a)) *
            (((z 0 - x i) ^ 2 + (z 1) ^ 2) ^ ((p + 2) / 2) *
              ((z 0 - x i) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) * q' i := by
          rw [inv_mul_cancel₀ hdx, show -(p + 2) / 2 = -((p + 2) / 2) by ring,
            rpow_mul_rpow_neg_self hpos, one_mul, one_mul]
      _ = (x i - x a)⁻¹ * ((z 0 - x i) ^ 2 + (z 1) ^ 2) ^ ((p + 2) / 2) *
            ((x i - x a) * w i) := by simp only [w]; ring
      _ = (x i - x a)⁻¹ * ((z 0 - x i) ^ 2 + (z 1) ^ 2) ^ ((p + 2) / 2) *
            ∑ j : Fin (m - 2), q' (offAxisTail hm2 j) * (x a - x (offAxisTail hm2 j)) *
              ((z 0 - x (offAxisTail hm2 j)) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) := by
          rw [hlin]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ by simp only [w]; ring
  have hlin0 : (x i0 - x i1) * w i0 =
      ∑ j : Fin (m - 2), (x i1 - x (offAxisTail hm2 j)) * w (offAxisTail hm2 j) := by
    have h1 : (x i0 - x i1) * w i0 = (x i0 * w i0 + x i1 * w i1) - x i1 * (w i0 + w i1) := by
      ring
    rw [h1, hsum1, hsum0, mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin1 : (x i1 - x i0) * w i1 =
      ∑ j : Fin (m - 2), (x i0 - x (offAxisTail hm2 j)) * w (offAxisTail hm2 j) := by
    have h1 : (x i1 - x i0) * w i1 = (x i0 * w i0 + x i1 * w i1) - x i0 * (w i0 + w i1) := by
      ring
    rw [h1, hsum1, hsum0, mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hq0 := recover_entry i0 i1 hi01 hlin0
  have hq1 := recover_entry i1 i0 hi01.symm hlin1
  ext r
  by_cases h0 : r.1 = 0
  · have hr : r = i0 := Fin.ext h0
    rw [hr, offAxisChargeMap_zero]; exact hq0
  · by_cases h1 : r.1 = 1
    · have hr : r = i1 := Fin.ext h1
      rw [hr, offAxisChargeMap_one]; exact hq1
    · have hr : r = offAxisTail hm2 ⟨r.1 - 2, by omega⟩ := Fin.ext (by simp [offAxisTail]; omega)
      rw [hr, offAxisChargeMap_tail]

private lemma differentiableAt_offAxisChargeEntry {m : ℕ} (hm2 : 2 ≤ m) (x : Fin m → ℝ)
    (p : ℝ) (i a : Fin m) {y : (Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2)}
    (hz : y.2 1 ≠ 0) :
    DifferentiableAt ℝ (fun w : (Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2) ↦
      offAxisChargeEntry hm2 x p i a w.1 w.2) y := by
  have hpos : ∀ r : Fin m, 0 < (y.2 0 - x r) ^ 2 + (y.2 1) ^ 2 := fun r ↦ by
    linarith [sq_nonneg (y.2 0 - x r), sq_pos_of_ne_zero hz]
  have hi := (differentiableAt_sq_add_sq_rpow (x i) ((p + 2) / 2) (hpos i)).comp y
    (differentiableAt_prod_snd y)
  have hsum : DifferentiableAt ℝ (fun w : (Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2) ↦
      ∑ j : Fin (m - 2), w.1 j * (x a - x (offAxisTail hm2 j)) *
        ((w.2 0 - x (offAxisTail hm2 j)) ^ 2 + (w.2 1) ^ 2) ^ (-(p + 2) / 2)) y := by
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    have hrpow := (differentiableAt_sq_add_sq_rpow (x (offAxisTail hm2 j)) (-(p + 2) / 2)
      (hpos (offAxisTail hm2 j))).comp y (differentiableAt_prod_snd y)
    exact ((differentiableAt_fst_apply j y).mul_const _).mul hrpow
  exact ((differentiableAt_const _).mul hi).mul hsum

private lemma differentiableAt_offAxisChargeMap {m : ℕ} (hm2 : 2 ≤ m) (x : Fin m → ℝ) (p : ℝ)
    {y : (Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2)} (hz : y.2 1 ≠ 0) :
    DifferentiableAt ℝ (offAxisChargeMap hm2 x p) y := by
  refine differentiableAt_pi.mpr fun r ↦ ?_
  by_cases h0 : r.1 = 0
  · simpa [offAxisChargeMap, h0] using
      differentiableAt_offAxisChargeEntry hm2 x p ⟨0, by omega⟩ ⟨1, by omega⟩ hz
  · by_cases h1 : r.1 = 1
    · simpa [offAxisChargeMap, h0, h1] using
        differentiableAt_offAxisChargeEntry hm2 x p ⟨1, by omega⟩ ⟨0, by omega⟩ hz
    · simpa [offAxisChargeMap, h0, h1] using differentiableAt_fst_apply ⟨r.1 - 2, by omega⟩ y

private lemma surjective_collinearPotentialFDerivLM {m : ℕ} (hm2 : 2 ≤ m) {x : Fin m → ℝ}
    (hx : Pairwise fun r s ↦ x r ≠ x s) {p : ℝ} (hp : 0 < p) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z 1 ≠ 0) :
    Function.Surjective (collinearPotentialFDerivLM x p z) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hpos : ∀ r : Fin m, 0 < (z 0 - x r) ^ 2 + (z 1) ^ 2 := fun r ↦ by
    linarith [sq_nonneg (z 0 - x r), sq_pos_of_ne_zero hz]
  let U0 := ((z 0 - x i0) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)
  let U1 := ((z 0 - x i1) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)
  have hU0 : 0 < U0 := Real.rpow_pos_of_pos (hpos i0) _
  have hU1 : 0 < U1 := Real.rpow_pos_of_pos (hpos i1) _
  let a0 := p * (x i0 - z 0) * U0
  let b0 := -p * z 1 * U0
  let a1 := p * (x i1 - z 0) * U1
  let b1 := -p * z 1 * U1
  let det := a0 * b1 - a1 * b0
  have hdet_eq : det = p ^ 2 * z 1 * (x i1 - x i0) * U0 * U1 := by
    simp only [det, a0, b0, a1, b1]; ring
  have hdet : det ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp.ne') hz)
      (sub_ne_zero.mpr (hx hi01.symm))) hU0.ne') hU1.ne'
  intro ℓ
  let α := ℓ (pt2 1 0)
  let β := ℓ (pt2 0 1)
  let c0 := (b1 * α - a1 * β) / det
  let c1 := (-b0 * α + a0 * β) / det
  refine ⟨c0 • Pi.single i0 (1 : ℝ) + c1 • Pi.single i1 (1 : ℝ), ?_⟩
  rw [map_add, map_smul, map_smul, collinearPotentialFDerivLM_single,
    collinearPotentialFDerivLM_single]
  change c0 • (a0 • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      b0 • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
    c1 • (a1 • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      b1 • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) = ℓ
  have hc0 : c0 * a0 + c1 * a1 = α := by
    simp only [c0, c1]; field_simp [hdet]; simp only [det]; ring
  have hc1 : c0 * b0 + c1 * b1 = β := by
    simp only [c0, c1]; field_simp [hdet]; simp only [det]; ring
  ext v
  have hv : v = v 0 • pt2 1 0 + v 1 • pt2 0 1 := by ext i; fin_cases i <;> simp
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  calc c0 * (a0 * v 0 + b0 * v 1) + c1 * (a1 * v 0 + b1 * v 1)
      = (c0 * a0 + c1 * a1) * v 0 + (c0 * b0 + c1 * b1) * v 1 := by ring
    _ = α * v 0 + β * v 1 := by rw [hc0, hc1]
    _ = ℓ (v 0 • pt2 1 0 + v 1 • pt2 0 1) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; simp only [α, β]; ring
    _ = ℓ v := by rw [← hv]

private lemma not_surjective_fderiv_offAxisChargeMap_of_not_isNondegenerate {m : ℕ}
    (hm2 : 2 ≤ m) {x : Fin m → ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s) {p : ℝ} (hp : 0 < p)
    {y : (Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2)} (hz : y.2 1 ≠ 0)
    (hnd : ¬ TauCeti.IsNondegenerateCriticalPoint
      (collinearPotential (offAxisChargeMap hm2 x p y) x p) y.2) :
    ¬ Function.Surjective (fderiv ℝ (offAxisChargeMap hm2 x p) y) := by
  set z := y.2
  set q' := offAxisChargeMap hm2 x p y
  have hz_dom := mem_collinearDomain_of_snd_ne_zero x hz
  let G : (Fin m → ℝ) × EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    fun w ↦ fderiv ℝ (collinearPotential w.1 x p) w.2
  let G' : (Fin m → ℝ) × EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    fun w ↦ collinearPotentialFDerivLM x p w.2 w.1
  have hG_ev : G' =ᶠ[𝓝 (q', z)] G := by
    filter_upwards [(isOpen_univ.prod (isOpen_collinearDomain x)).mem_nhds
      ⟨Set.mem_univ _, hz_dom⟩] with w hw
    simp only [G, G', (hasFDerivAt_collinearPotential w.1 x p hw.2).fderiv,
      collinearPotentialFDerivLM_apply]
  have hpos : ∀ r : Fin m, 0 < (z 0 - x r) ^ 2 + (z 1) ^ 2 := fun r ↦ by
    linarith [sq_nonneg (z 0 - x r), sq_pos_of_ne_zero hz]
  have hG'_diff : DifferentiableAt ℝ G' (q', z) := by
    have hA : DifferentiableAt ℝ (fun w : (Fin m → ℝ) × EuclideanSpace ℝ (Fin 2) ↦
        collinearPartialA w.1 x p (w.2 0) (w.2 1)) (q', z) := by
      change DifferentiableAt ℝ (fun w : (Fin m → ℝ) × EuclideanSpace ℝ (Fin 2) ↦
        p * ∑ r : Fin m, w.1 r * (x r - w.2 0) *
          ((w.2 0 - x r) ^ 2 + (w.2 1) ^ 2) ^ (-(p + 2) / 2)) (q', z)
      refine (DifferentiableAt.fun_sum fun r _ ↦ ?_).const_mul p
      have hxz : DifferentiableAt ℝ (fun w : (Fin m → ℝ) × EuclideanSpace ℝ (Fin 2) ↦
          x r - w.2 0) (q', z) :=
        (differentiableAt_const _).sub
          ((EuclideanSpace.proj (0 : Fin 2) :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp
            (q', z) (differentiableAt_prod_snd (q', z)))
      have hrpow := (differentiableAt_sq_add_sq_rpow (x r) (-(p + 2) / 2)
        (hpos r)).comp (q', z) (differentiableAt_prod_snd (q', z))
      exact ((differentiableAt_fst_apply r (q', z)).mul hxz).mul hrpow
    have hB : DifferentiableAt ℝ (fun w : (Fin m → ℝ) × EuclideanSpace ℝ (Fin 2) ↦
        collinearPartialB w.1 x p (w.2 0) (w.2 1)) (q', z) := by
      change DifferentiableAt ℝ (fun w : (Fin m → ℝ) × EuclideanSpace ℝ (Fin 2) ↦
        -p * w.2 1 * ∑ r : Fin m, w.1 r *
          ((w.2 0 - x r) ^ 2 + (w.2 1) ^ 2) ^ (-(p + 2) / 2)) (q', z)
      have hz1 := ((EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp
        (q', z) (differentiableAt_prod_snd (q', z))).const_mul (-p)
      have hsum : DifferentiableAt ℝ (fun w : (Fin m → ℝ) × EuclideanSpace ℝ (Fin 2) ↦
          ∑ r : Fin m, w.1 r * ((w.2 0 - x r) ^ 2 + (w.2 1) ^ 2) ^ (-(p + 2) / 2)) (q', z) := by
        refine DifferentiableAt.fun_sum fun r _ ↦ ?_
        have hrpow := (differentiableAt_sq_add_sq_rpow (x r) (-(p + 2) / 2)
          (hpos r)).comp (q', z) (differentiableAt_prod_snd (q', z))
        exact (differentiableAt_fst_apply r (q', z)).mul hrpow
      exact hz1.mul hsum
    change DifferentiableAt ℝ (fun w : (Fin m → ℝ) × EuclideanSpace ℝ (Fin 2) ↦
      collinearPartialA w.1 x p (w.2 0) (w.2 1) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      collinearPartialB w.1 x p (w.2 0) (w.2 1) •
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (q', z)
    exact (hA.smul_const _).add (hB.smul_const _)
  have hG_diff : DifferentiableAt ℝ G (q', z) := hG'_diff.congr_of_eventuallyEq hG_ev.symm
  have hG_inl : (fderiv ℝ G (q', z)).comp
      (ContinuousLinearMap.inl ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin 2))) =
      collinearPotentialFDerivLM x p z := by
    have hγ : HasFDerivAt (fun u : Fin m → ℝ ↦ (u, z))
        (ContinuousLinearMap.inl ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin 2))) q' := by
      simpa using (ContinuousLinearMap.inl ℝ (Fin m → ℝ)
        (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.add_const (0, z)
    exact (hG_diff.hasFDerivAt.comp (f := fun u : Fin m → ℝ ↦ (u, z)) q' hγ).unique
      (hasFDerivAt_fderiv_collinearPotential_charge x p hz_dom q')
  have hG_inr : (fderiv ℝ G (q', z)).comp
      (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin 2))) =
      fderiv ℝ (fderiv ℝ (collinearPotential q' x p)) z := by
    have hγ : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (q', w))
        (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin 2))) z := by
      simpa using (ContinuousLinearMap.inr ℝ (Fin m → ℝ)
        (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.const_add (q', 0)
    exact (hG_diff.hasFDerivAt.comp (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ (q', w))
      z hγ).unique ((contDiffAt_collinearPotential q' x p 2 hz_dom).hasFDerivAt_fderiv le_rfl)
  have hS : IsOpen {w : EuclideanSpace ℝ (Fin 2) | w 1 ≠ 0} :=
    isOpen_ne.preimage
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hs : IsOpen ((Set.univ : Set (Fin (m - 2) → ℝ)) ×ˢ
      {w : EuclideanSpace ℝ (Fin 2) | w 1 ≠ 0}) :=
    isOpen_univ.prod hS
  have hzero_comp : (fun w : (Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2) ↦
      G (offAxisChargeMap hm2 x p w, w.2)) =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [hs.mem_nhds ⟨Set.mem_univ _, hz⟩] with w hw
    exact fderiv_collinearPotential_offAxisChargeMap hm2 hx p w.1 hw.2
  have hcomp_diff : HasFDerivAt
      (fun w : (Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2) ↦
        G (offAxisChargeMap hm2 x p w, w.2))
      ((fderiv ℝ G (q', z)).comp
        ((fderiv ℝ (offAxisChargeMap hm2 x p) y).prod
          (ContinuousLinearMap.snd ℝ (Fin (m - 2) → ℝ) (EuclideanSpace ℝ (Fin 2))))) y :=
    hG_diff.hasFDerivAt.comp (f := fun w : (Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2) ↦
      (offAxisChargeMap hm2 x p w, w.2)) y
      ((differentiableAt_offAxisChargeMap hm2 x p hz).hasFDerivAt.prodMk
        (hasFDerivAt_prod_snd y))
  have hfderiv0 : (fderiv ℝ G (q', z)).comp
      ((fderiv ℝ (offAxisChargeMap hm2 x p) y).prod
        (ContinuousLinearMap.snd ℝ (Fin (m - 2) → ℝ) (EuclideanSpace ℝ (Fin 2)))) = 0 :=
    hcomp_diff.unique (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const 0 y) hzero_comp)
  have hchain (v : (Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fderiv ℝ (collinearPotential q' x p)) z v.2 =
        -(collinearPotentialFDerivLM x p z (fderiv ℝ (offAxisChargeMap hm2 x p) y v)) := by
    have hv := DFunLike.congr_fun hfderiv0 v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply] at hv
    change fderiv ℝ G (q', z) (fderiv ℝ (offAxisChargeMap hm2 x p) y v, v.2) = 0 at hv
    have hsplit : (fderiv ℝ (offAxisChargeMap hm2 x p) y v, v.2) =
        ContinuousLinearMap.inl ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin 2))
            (fderiv ℝ (offAxisChargeMap hm2 x p) y v) +
          ContinuousLinearMap.inr ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin 2)) v.2 := by
      ext <;> simp
    have hv1 : fderiv ℝ G (q', z)
        (ContinuousLinearMap.inl ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin 2))
          (fderiv ℝ (offAxisChargeMap hm2 x p) y v)) =
        collinearPotentialFDerivLM x p z (fderiv ℝ (offAxisChargeMap hm2 x p) y v) :=
      DFunLike.congr_fun hG_inl _
    have hv2 : fderiv ℝ G (q', z)
        (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin 2)) v.2) =
        fderiv ℝ (fderiv ℝ (collinearPotential q' x p)) z v.2 :=
      DFunLike.congr_fun hG_inr _
    rw [hsplit, map_add, hv1, hv2] at hv
    exact eq_neg_of_add_eq_zero_right hv
  intro hsurj_psi
  have hsurj_H : Function.Surjective (fderiv ℝ (fderiv ℝ (collinearPotential q' x p)) z) := by
    intro ℓ
    obtain ⟨u, hu⟩ := surjective_collinearPotentialFDerivLM hm2 hx hp hz (-ℓ)
    obtain ⟨v, hv⟩ := hsurj_psi u
    refine ⟨v.2, ?_⟩
    rw [hchain v, hv, hu, neg_neg]
  have hinv := ContinuousLinearMap.isInvertible_of_surjective hsurj_H
  exact hnd ⟨contDiffAt_collinearPotential q' x p 2 hz_dom,
    fderiv_collinearPotential_offAxisChargeMap hm2 hx p y.1 hz, hinv⟩

private lemma addHaar_offAxis_bad_eq_zero {m : ℕ} (hm2 : 2 ≤ m) (x : Fin m → ℝ) (p : ℝ) :
    let s' : Set ((Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2)) :=
      {y | y.2 1 ≠ 0 ∧ ¬ Function.Surjective (fderiv ℝ (offAxisChargeMap hm2 x p) y)}
    (Measure.addHaar : Measure (Fin m → ℝ)) (offAxisChargeMap hm2 x p '' s') = 0 := by
  intro s'
  have hdim : Module.finrank ℝ ((Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ (Fin m → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      finrank_euclideanSpace_fin]
    omega
  refine TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin
    (f' := fderiv ℝ (offAxisChargeMap hm2 x p)) Measure.addHaar hdim ?_ ?_
  · intro y hy
    exact (differentiableAt_offAxisChargeMap hm2 x p hy.1).hasFDerivAt.hasFDerivWithinAt
  · intro y hy
    exact hy.2

/-! ### 5. Main theorem (`lem:generic-morse`) -/

/-- Any collinear planar point-charge potential with pairwise distinct locations `x`, positive
exponent `p`, and nonzero initial charges `q` admits an arbitrarily small perturbation `q' ∈ O`
such that every `q' r ≠ 0`, `∑ r, q' r ≠ 0`, and all critical points of `collinearPotential q' x p`
on `collinearDomain x` are nondegenerate. -/
theorem exists_morse_perturbation {m : ℕ} (hm : 0 < m) {x : Fin m → ℝ}
    (hx : Pairwise fun r s ↦ x r ≠ x s) {p : ℝ} (hp : 0 < p) {q : Fin m → ℝ}
    (hq : ∀ r, q r ≠ 0) {O : Set (Fin m → ℝ)} (hO : O ∈ 𝓝 q) :
    ∃ q' ∈ O, (∀ r, q' r ≠ 0) ∧ (∑ r, q' r) ≠ 0 ∧
      TauCeti.HasNondegenerateCriticalPointsOn (collinearPotential q' x p) (collinearDomain x) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm_gt
  · exact exists_morse_perturbation_one hp hq hO
  have hm2 : 2 ≤ m := hm_gt
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm2
  let μ : Measure (Fin m → ℝ) := Measure.addHaar
  let badCoord : Set (Fin m → ℝ) := ⋃ r : Fin m, {q' : Fin m → ℝ | q' r = 0}
  let badSum : Set (Fin m → ℝ) := {q' : Fin m → ℝ | ∑ r, q' r = 0}
  let s₀' : Set ((Fin (m - 1) → ℝ) × ℝ) :=
    {y | (∀ r, y.2 ≠ x r) ∧ ¬ Function.Surjective (fderiv ℝ (onAxisChargeMap hm1 x p) y)}
  let badAxis : Set (Fin m → ℝ) := onAxisChargeMap hm1 x p '' s₀'
  let s' : Set ((Fin (m - 2) → ℝ) × EuclideanSpace ℝ (Fin 2)) :=
    {y | y.2 1 ≠ 0 ∧ ¬ Function.Surjective (fderiv ℝ (offAxisChargeMap hm2 x p) y)}
  let badOff : Set (Fin m → ℝ) := offAxisChargeMap hm2 x p '' s'
  let bad : Set (Fin m → ℝ) := badCoord ∪ badSum ∪ badAxis ∪ badOff
  have hbadCoord : μ badCoord = 0 := measure_iUnion_null fun r ↦ addHaar_coord_eq_zero r
  have hbadSum : μ badSum = 0 := addHaar_sum_eq_zero hm
  have hbadAxis : μ badAxis = 0 := addHaar_onAxis_bad_eq_zero hm1 x p
  have hbadOff : μ badOff = 0 := addHaar_offAxis_bad_eq_zero hm2 x p
  have hbad : μ bad = 0 :=
    measure_union_null (measure_union_null (measure_union_null hbadCoord hbadSum) hbadAxis)
      hbadOff
  have hae : ∀ᵐ q' ∂μ, q' ∈ badᶜ := ae_iff.mpr (by simpa using hbad)
  have hdense : Dense badᶜ := Measure.dense_of_ae hae
  obtain ⟨U, hUO, hUopen, hqU⟩ := mem_nhds_iff.mp hO
  obtain ⟨q', hq'U, hq'compl⟩ := hdense.inter_open_nonempty U hUopen ⟨q, hqU⟩
  have hq'not : q' ∉ bad := hq'compl
  refine ⟨q', hUO hq'U, ?_, ?_,
    TauCeti.hasNondegenerateCriticalPointsOn_iff.mpr fun z hz hcrit ↦ ?_⟩
  · intro r hqr
    exact hq'not (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨r, hqr⟩))))
  · intro hsum
    exact hq'not (Or.inl (Or.inl (Or.inr hsum)))
  · by_cases hz1 : z 1 = 0
    · have hz_eq : z = pt2 (z 0) 0 := by rw [← hz1, pt2_eta]
      have hz' : pt2 (z 0) 0 ∈ collinearDomain x := hz_eq ▸ hz
      have hcrit' : fderiv ℝ (collinearPotential q' x p) (pt2 (z 0) 0) = 0 := hz_eq ▸ hcrit
      have ha : ∀ r, z 0 ≠ x r := (mem_collinearDomain_pt2_iff x (z 0) 0).mp hz' rfl
      have hA : collinearPartialA q' x p (z 0) 0 = 0 :=
        ((fderiv_collinearPotential_eq_zero_iff q' x p hz').mp hcrit').1
      have hq'_eq := eq_onAxisChargeMap_of_collinearPartialA hm1 hp ha hA
      by_contra hnd
      have haa : collinearPartialAA q' x p (z 0) 0 = 0 := by
        by_contra haa_ne
        exact hnd (hz_eq ▸
          isNondegenerateCriticalPoint_onAxis_of_partialAA_ne_zero hp hz' hcrit' haa_ne)
      have haa' : collinearPartialAA
          (onAxisChargeMap hm1 x p (fun j ↦ q' (onAxisSucc hm1 j), z 0)) x p (z 0) 0 = 0 := by
        simpa [← hq'_eq] using haa
      have hns := not_surjective_fderiv_onAxisChargeMap_of_partialAA_eq_zero hm1 hp ha haa'
      exact hq'not (Or.inl (Or.inr ⟨(fun j ↦ q' (onAxisSucc hm1 j), z 0),
        ⟨ha, hns⟩, hq'_eq.symm⟩))
    · have hq'_eq := eq_offAxisChargeMap_of_fderiv_eq_zero hm2 hx hp hz1 hcrit
      by_contra hnd
      have hnd' : ¬ TauCeti.IsNondegenerateCriticalPoint
          (collinearPotential (offAxisChargeMap hm2 x p
            (fun j ↦ q' (offAxisTail hm2 j), z)) x p) z := by
        simpa [← hq'_eq] using hnd
      have hns := not_surjective_fderiv_offAxisChargeMap_of_not_isNondegenerate hm2 hx hp hz1 hnd'
      exact hq'not (Or.inr ⟨(fun j ↦ q' (offAxisTail hm2 j), z), ⟨hz1, hns⟩, hq'_eq.symm⟩)

end Papers.arxiv_2609_00336
