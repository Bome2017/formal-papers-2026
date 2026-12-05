module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Goncalo Oliveira, "Critical points of point charge potentials along lines", arXiv:2609.00336,
https://arxiv.org/abs/2609.00336. Original paper copyright (c) 2026 Goncalo Oliveira, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_00336.Defs

import PaperLib.Geometry.Manifold.PoincareHopf.DiskIndex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Morse Critical-Point Count for Nondegenerate Collinear Planar Potentials

Proves the exact critical-point count `m - 1` for a collinear planar potential
`U(a, b) = ∑ r, q r / ((a - x r)^2 + b^2)^(p / 2)` (`p > 0`) with pairwise distinct charge
locations `x r`, nonzero charge strengths `q r`, nonzero total charge `Q = ∑ r, q r ≠ 0`, and
nondegenerate critical points on `collinearDomain x`.

The proof establishes the explicit gradient sum formula, far-field monopole asymptotics and
near-charge dominance bounds, patches the gradient across small disks around each charge `(x r, 0)`
by a smooth-to-linear radial model of local index `+1`, and applies
`PoincareHopf.circleDegree_eq_sum_vectorFieldIndex` on a large disk of boundary degree `+1` together
with `sign_det_fderiv_gradient_collinearPotential` (`-1` at every nondegenerate critical point).

## Main declarations

- `Papers.arxiv_2609_00336.gradient_collinearPotential_eq_sum`: explicit radial-sum formula for
  `gradient (collinearPotential q x p)` on `collinearDomain x`.
- `Papers.arxiv_2609_00336.norm_gradient_collinearPotential_sub_monopole_le`: far-field monopole
  asymptotic bound `‖∇ U(z) - (-p Q ‖z‖^{-p-2}) z‖ ≤ C ‖z‖^{-p-2}`.
- `Papers.arxiv_2609_00336.norm_gradient_collinearPotential_sub_charge_le`: local charge
  asymptotic bound near each singularity `pt2 (x r) 0`.
- `Papers.arxiv_2609_00336.morseCount_collinearPotential`: finiteness, saddle characterization,
  and exact count `crit.ncard = m - 1` for nondegenerate collinear potentials with `∑ r, q r ≠ 0`.

## Source correspondence

Corresponds to `line_restriction.tex`, Section 3:
- `\label{eq:monopole-asymptotics}`:
  `Papers.arxiv_2609_00336.norm_gradient_collinearPotential_sub_monopole_le`.
- `\label{eq:charge-local-morse}`:
  `Papers.arxiv_2609_00336.norm_gradient_collinearPotential_sub_charge_le`.
- `\label{prop:morse-count}`:
  `Papers.arxiv_2609_00336.morseCount_collinearPotential`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00336

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Manifold

/-! ### 1. Gradient formula and monopole asymptotics -/

section GradientAndAsymptotics

private lemma rpow_neg_two_sub_eq {r p : ℝ} (hr : 0 ≤ r) :
    r ^ (-p - 2) = (r ^ 2) ^ (-(p + 2) / 2) := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr, Nat.cast_ofNat]
  congr 1; ring

private lemma norm_pt2_axis (a : ℝ) : ‖pt2 a 0‖ = |a| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_pt2_sq, sq_abs]; ring

private lemma rpow_neg_sub_three_mul_self {r p : ℝ} (hr : 0 < r) :
    r ^ (-p - 3) * r = r ^ (-p - 2) := by
  conv_rhs => rw [show -p - 2 = (-p - 3) + 1 by ring, Real.rpow_add hr, Real.rpow_one]

private lemma rpow_neg_sub_two_mul_self {r p : ℝ} (hr : 0 < r) :
    r ^ (-p - 2) * r = r ^ (-p - 1) := by
  conv_rhs => rw [show -p - 1 = (-p - 2) + 1 by ring, Real.rpow_add hr, Real.rpow_one]

private lemma norm_rpow_neg_two_sub_le {p a t₁ t₂ : ℝ} (hp : 0 < p) (ha : 0 < a)
    (ht₁ : a ≤ t₁) (ht₂ : a ≤ t₂) :
    |t₂ ^ (-p - 2) - t₁ ^ (-p - 2)| ≤ (p + 2) * a ^ (-p - 3) * |t₂ - t₁| := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-p - 2)
  let f' : ℝ → ℝ := fun t ↦ (-p - 2) * t ^ (-p - 3)
  have hf : ∀ t ∈ Set.Ici a, HasDerivWithinAt f (f' t) (Set.Ici a) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht
    have hd := (Real.hasDerivAt_rpow_const (p := -p - 2) (Or.inl ht_pos.ne')).hasDerivWithinAt
      (s := Set.Ici a)
    rwa [show (-p - 2) - 1 = -p - 3 by ring] at hd
  have hbound : ∀ t ∈ Set.Ici a, ‖f' t‖ ≤ (p + 2) * a ^ (-p - 3) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht
    rw [Real.norm_eq_abs, abs_mul, show |-p - 2| = p + 2 by
      rw [← abs_neg, show -(-p - 2) = p + 2 by ring, abs_of_pos (by linarith)],
      abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha ht (by linarith)) (by linarith)
  simpa only [Real.norm_eq_abs] using
    (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le hf hbound ht₁ ht₂

/-- On `collinearDomain x`, the gradient of `collinearPotential q x p` equals the sum of the
point-charge radial gradients `(-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (z - pt2 (x r) 0)`. -/
theorem gradient_collinearPotential_eq_sum {m : ℕ} (q x : Fin m → ℝ) (p : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x) :
    gradient (collinearPotential q x p) z =
      ∑ r, (-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (z - pt2 (x r) 0) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hgrad : ⟪gradient (collinearPotential q x p) z, v⟫_ℝ =
      fderiv ℝ (collinearPotential q x p) z v := by
    rw [gradient, toDual_symm_apply]
  rw [hgrad, fderiv_collinearPotential_apply q x p hz v, collinearPartialA_def,
    collinearPartialB_def, sum_inner]
  have hrhs : ∀ r : Fin m,
      ⟪(-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (z - pt2 (x r) 0), v⟫_ℝ =
        p * (q r * (x r - z 0) * ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) * v 0 +
          (-p * z 1 * (q r * ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2))) * v 1 :=
    fun r ↦ by
      have hsq : ‖z - pt2 (x r) 0‖ ^ 2 = (z 0 - x r) ^ 2 + (z 1) ^ 2 := by
        conv_lhs => rw [← pt2_eta z, pt2_sub, sub_zero, norm_pt2_sq]
      have hinn : ⟪z - pt2 (x r) 0, v⟫_ℝ = (z 0 - x r) * v 0 + z 1 * v 1 := by
        conv_lhs => rw [← pt2_eta z, ← pt2_eta v, pt2_sub, sub_zero, inner_pt2]
      rw [real_inner_smul_left, hinn, rpow_neg_two_sub_eq (norm_nonneg _), hsq]
      ring
  simp_rw [hrhs, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]

/-- Far-field monopole asymptotic bound for `collinearPotential`: for `‖z‖ ≥ 2 * (1 + ∑ r, |x r|)`,
`z ∈ collinearDomain x` and `‖∇ U(z) - (-p Q ‖z‖^{-p-2}) z‖ ≤ C ‖z‖^{-p-2}`. -/
theorem norm_gradient_collinearPotential_sub_monopole_le {m : ℕ} (q x : Fin m → ℝ) {p : ℝ}
    (hp : 0 < p) :
    ∃ C ≥ 0, ∀ z : EuclideanSpace ℝ (Fin 2), 2 * (1 + ∑ r, |x r|) ≤ ‖z‖ →
      z ∈ collinearDomain x ∧
        ‖gradient (collinearPotential q x p) z -
          (-p * (∑ r, q r) * ‖z‖ ^ (-p - 2)) • z‖ ≤ C * ‖z‖ ^ (-p - 2) := by
  let K : ℝ := (p + 2) * (1 / 2 : ℝ) ^ (-p - 3) + (1 / 2 : ℝ) ^ (-p - 2)
  have hK : 0 ≤ K := by positivity
  let C : ℝ := ∑ r : Fin m, p * |q r| * K * |x r|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ r, |x r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hz_pos : 0 < ‖z‖ := by linarith
  have hxr_le : ∀ r : Fin m, ‖pt2 (x r) 0‖ ≤ (1 / 2 : ℝ) * ‖z‖ := fun r ↦ by
    rw [norm_pt2_axis]
    have hle : |x r| ≤ ∑ s, |x s| :=
      Finset.single_le_sum (fun s _ ↦ abs_nonneg (x s)) (Finset.mem_univ r)
    linarith
  have hhalf_le : ∀ r : Fin m, (1 / 2 : ℝ) * ‖z‖ ≤ ‖z - pt2 (x r) 0‖ := fun r ↦ by
    linarith [norm_sub_norm_le z (pt2 (x r) 0), hxr_le r]
  have hdom : z ∈ collinearDomain x := (mem_collinearDomain_iff x z).2 fun r h0 ↦ by
    have hpos : 0 < ‖z - pt2 (x r) 0‖ := by linarith [hhalf_le r]
    rw [h0, sub_self, norm_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨hdom, ?_⟩
  rw [gradient_collinearPotential_eq_sum q x p hdom]
  have hmon : (-p * (∑ r, q r) * ‖z‖ ^ (-p - 2)) • z =
      ∑ r, (-p * q r * ‖z‖ ^ (-p - 2)) • z := by
    simp_rw [← Finset.sum_smul, Finset.mul_sum, Finset.sum_mul]
  rw [hmon, ← Finset.sum_sub_distrib,
    show C * ‖z‖ ^ (-p - 2) = ∑ r : Fin m, p * |q r| * K * |x r| * ‖z‖ ^ (-p - 2) from
      Finset.sum_mul _ _ _]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  have hsplit : (-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (z - pt2 (x r) 0) -
      (-p * q r * ‖z‖ ^ (-p - 2)) • z =
      (-p * q r * (‖z - pt2 (x r) 0‖ ^ (-p - 2) - ‖z‖ ^ (-p - 2))) • z +
        (-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (-pt2 (x r) 0) := by
    module
  rw [hsplit]
  have hmvt : |‖z - pt2 (x r) 0‖ ^ (-p - 2) - ‖z‖ ^ (-p - 2)| ≤
      (p + 2) * ((1 / 2 : ℝ) * ‖z‖) ^ (-p - 3) * |x r| := by
    have h1 := norm_rpow_neg_two_sub_le hp (by positivity : 0 < (1 / 2 : ℝ) * ‖z‖)
      (by linarith : (1 / 2 : ℝ) * ‖z‖ ≤ ‖z‖) (hhalf_le r)
    have h2 : |‖z - pt2 (x r) 0‖ - ‖z‖| ≤ |x r| := by
      simpa only [sub_sub_cancel_left, norm_neg, norm_pt2_axis] using
        abs_norm_sub_norm_le (z - pt2 (x r) 0) z
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hterm1 : ‖(-p * q r * (‖z - pt2 (x r) 0‖ ^ (-p - 2) - ‖z‖ ^ (-p - 2))) • z‖ ≤
      p * |q r| * ((p + 2) * (1 / 2 : ℝ) ^ (-p - 3)) * |x r| * ‖z‖ ^ (-p - 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hp]
    calc p * |q r| * |‖z - pt2 (x r) 0‖ ^ (-p - 2) - ‖z‖ ^ (-p - 2)| * ‖z‖
        ≤ p * |q r| * ((p + 2) * ((1 / 2 : ℝ) * ‖z‖) ^ (-p - 3) * |x r|) * ‖z‖ := by
          gcongr
      _ = p * |q r| * ((p + 2) * (1 / 2 : ℝ) ^ (-p - 3)) * |x r| *
            (‖z‖ ^ (-p - 3) * ‖z‖) := by
          rw [Real.mul_rpow (by norm_num) (norm_nonneg z)]; ring
      _ = p * |q r| * ((p + 2) * (1 / 2 : ℝ) ^ (-p - 3)) * |x r| * ‖z‖ ^ (-p - 2) := by
          rw [rpow_neg_sub_three_mul_self hz_pos]
  have hterm2 : ‖(-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (-pt2 (x r) 0)‖ ≤
      p * |q r| * (1 / 2 : ℝ) ^ (-p - 2) * |x r| * ‖z‖ ^ (-p - 2) := by
    rw [norm_smul, norm_neg, norm_pt2_axis, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos hp, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc p * |q r| * ‖z - pt2 (x r) 0‖ ^ (-p - 2) * |x r|
        ≤ p * |q r| * ((1 / 2 : ℝ) * ‖z‖) ^ (-p - 2) * |x r| := by
          have hrpow : ‖z - pt2 (x r) 0‖ ^ (-p - 2) ≤ ((1 / 2 : ℝ) * ‖z‖) ^ (-p - 2) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hz_pos) (hhalf_le r) (by linarith)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow (by positivity)) (abs_nonneg _)
      _ = p * |q r| * (1 / 2 : ℝ) ^ (-p - 2) * |x r| * ‖z‖ ^ (-p - 2) := by
          rw [Real.mul_rpow (by norm_num) (norm_nonneg z)]; ring
  calc ‖(-p * q r * (‖z - pt2 (x r) 0‖ ^ (-p - 2) - ‖z‖ ^ (-p - 2))) • z +
        (-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (-pt2 (x r) 0)‖
      ≤ ‖(-p * q r * (‖z - pt2 (x r) 0‖ ^ (-p - 2) - ‖z‖ ^ (-p - 2))) • z‖ +
          ‖(-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (-pt2 (x r) 0)‖ := norm_add_le _ _
    _ ≤ p * |q r| * ((p + 2) * (1 / 2 : ℝ) ^ (-p - 3)) * |x r| * ‖z‖ ^ (-p - 2) +
          p * |q r| * (1 / 2 : ℝ) ^ (-p - 2) * |x r| * ‖z‖ ^ (-p - 2) := add_le_add hterm1 hterm2
    _ = p * |q r| * K * |x r| * ‖z‖ ^ (-p - 2) := by simp only [K]; ring

private lemma exists_outer_radius {m : ℕ} (q x : Fin m → ℝ) {p : ℝ} (hp : 0 < p)
    (hQ : (∑ r, q r) ≠ 0) :
    ∃ R > 1 + ∑ r, |x r|, ∀ z : EuclideanSpace ℝ (Fin 2), R ≤ ‖z‖ →
      z ∈ collinearDomain x ∧
        ‖gradient (collinearPotential q x p) z -
          (-p * (∑ r, q r) * ‖z‖ ^ (-p - 2)) • z‖ ≤
            (1 / 2) * ‖(-p * (∑ r, q r) * ‖z‖ ^ (-p - 2)) • z‖ := by
  obtain ⟨C, hC, hbd⟩ := norm_gradient_collinearPotential_sub_monopole_le q x hp
  let Q : ℝ := ∑ r, q r
  have hpQ : 0 < p * |Q| := mul_pos hp (abs_pos.mpr hQ)
  let R : ℝ := max (2 * (1 + ∑ r, |x r|)) (2 * C / (p * |Q|))
  have hM_pos : 1 ≤ 1 + ∑ r, |x r| :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hR_gt : 1 + ∑ r, |x r| < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨R, hR_gt, fun z hz ↦ ?_⟩
  have hz2M : 2 * (1 + ∑ r, |x r|) ≤ ‖z‖ := le_trans (le_max_left _ _) hz
  obtain ⟨hdom, hnorm⟩ := hbd z hz2M
  refine ⟨hdom, hnorm.trans ?_⟩
  have hz_pos : 0 < ‖z‖ := by linarith
  have hR_C : 2 * C / (p * |Q|) ≤ ‖z‖ := le_trans (le_max_right _ _) hz
  have hC_le : C ≤ (1 / 2) * p * |Q| * ‖z‖ := by
    have hmul := (div_le_iff₀ hpQ).mp hR_C
    linarith
  have hnorm_mon : ‖(-p * Q * ‖z‖ ^ (-p - 2)) • z‖ = p * |Q| * ‖z‖ ^ (-p - 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hp,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), mul_assoc, mul_assoc,
      rpow_neg_sub_two_mul_self hz_pos, ← mul_assoc]
  rw [hnorm_mon]
  calc C * ‖z‖ ^ (-p - 2)
      ≤ ((1 / 2) * p * |Q| * ‖z‖) * ‖z‖ ^ (-p - 2) :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (norm_nonneg z) _)
    _ = (1 / 2) * (p * |Q| * (‖z‖ ^ (-p - 2) * ‖z‖)) := by ring
    _ = (1 / 2) * (p * |Q| * ‖z‖ ^ (-p - 1)) := by rw [rpow_neg_sub_two_mul_self hz_pos]

end GradientAndAsymptotics

/-! ### 2. Local charge asymptotics and inner isolation radius -/

section LocalChargeAsymptotics

private lemma exists_local_sep_bound {m : ℕ} (hm : 0 < m) (q x : Fin m → ℝ) {p : ℝ} (hp : 0 < p)
    (hx : Pairwise fun r s ↦ x r ≠ x s) :
    ∃ δ > 0, ∃ M ≥ 0,
      δ ≤ 1 / 2 ∧
      (∀ r s : Fin m, r ≠ s → 2 * δ < dist (pt2 (x r) 0) (pt2 (x s) 0)) ∧
      (∀ r : Fin m, ∀ z ∈ Metric.closedBall (pt2 (x r) 0) δ,
        (∀ s ∈ Finset.univ.erase r, z ≠ pt2 (x s) 0) ∧
          ‖∑ s ∈ Finset.univ.erase r,
            (-p * q s * ‖z - pt2 (x s) 0‖ ^ (-p - 2)) • (z - pt2 (x s) 0)‖ ≤ M) := by
  classical
  have hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
  let fsep : Fin m × Fin m → ℝ := fun pair ↦ if pair.1 = pair.2 then 1 else |x pair.1 - x pair.2|
  let δsep : ℝ := Finset.univ.inf' hne fsep
  have hδsep_pos : 0 < δsep := by
    rw [Finset.lt_inf'_iff]
    rintro ⟨r, s⟩ -
    by_cases hrs : r = s
    · simp [fsep, hrs]
    · simp only [fsep, hrs, ↓reduceIte, abs_pos, sub_ne_zero]; exact hx hrs
  let δ : ℝ := min (1 / 2) (δsep / 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have h3δ_le : 3 * δ ≤ δsep := by linarith [min_le_right (1 / 2) (δsep / 3)]
  have hdist : ∀ r s : Fin m, r ≠ s → δsep ≤ dist (pt2 (x r) 0) (pt2 (x s) 0) :=
    fun r s hrs ↦ by
      have hinf := Finset.inf'_le fsep (Finset.mem_univ (r, s))
      simp only [fsep, hrs, ↓reduceIte] at hinf
      simpa only [dist_eq_norm, pt2_sub, sub_zero, norm_pt2_axis] using hinf
  let M : ℝ := ∑ s : Fin m, p * |q s| * (2 * δ) ^ (-p - 1)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨δ, hδ_pos, M, hM, hδ_half, fun r s hrs ↦ by linarith [hdist r s hrs], fun r z hz ↦ ?_⟩
  have hz_ball : ‖z - pt2 (x r) 0‖ ≤ δ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hlow : ∀ s ∈ Finset.univ.erase r, 2 * δ ≤ ‖z - pt2 (x s) 0‖ := fun s hs ↦ by
    have hsr : r ≠ s := (Finset.mem_erase.mp hs).1.symm
    have hcs : dist (pt2 (x r) 0) (pt2 (x s) 0) ≤
        ‖z - pt2 (x r) 0‖ + ‖z - pt2 (x s) 0‖ := by
      rw [dist_eq_norm]
      calc ‖pt2 (x r) 0 - pt2 (x s) 0‖
          = ‖(z - pt2 (x s) 0) - (z - pt2 (x r) 0)‖ := by congr 1; abel
        _ ≤ ‖z - pt2 (x s) 0‖ + ‖z - pt2 (x r) 0‖ := norm_sub_le _ _
        _ = ‖z - pt2 (x r) 0‖ + ‖z - pt2 (x s) 0‖ := add_comm _ _
    linarith [hdist r s hsr]
  refine ⟨fun s hs h0 ↦ ?_, ?_⟩
  · have hpos := lt_of_lt_of_le (by positivity : 0 < 2 * δ) (hlow s hs)
    rw [h0, sub_self, norm_zero] at hpos; exact lt_irrefl 0 hpos
  · calc ‖∑ s ∈ Finset.univ.erase r,
            (-p * q s * ‖z - pt2 (x s) 0‖ ^ (-p - 2)) • (z - pt2 (x s) 0)‖
        ≤ ∑ s ∈ Finset.univ.erase r,
            ‖(-p * q s * ‖z - pt2 (x s) 0‖ ^ (-p - 2)) • (z - pt2 (x s) 0)‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.univ.erase r, p * |q s| * (2 * δ) ^ (-p - 1) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hzs_pos : 0 < ‖z - pt2 (x s) 0‖ := lt_of_lt_of_le (by positivity) (hlow s hs)
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hp,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc,
            rpow_neg_sub_two_mul_self hzs_pos]
          have h2δ_pos : 0 < 2 * δ := by positivity
          have hp1 : -p - 1 ≤ 0 := by linarith
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos h2δ_pos (hlow s hs) hp1) (by positivity)
      _ ≤ M := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity

/-- Near each charge `pt2 (x r) 0`, the gradient of `collinearPotential` is dominated by the
`r`-th point-charge term up to a bounded remainder (`O(1)`). -/
theorem norm_gradient_collinearPotential_sub_charge_le {m : ℕ} (q x : Fin m → ℝ) {p : ℝ}
    (hp : 0 < p) (hx : Pairwise fun r s ↦ x r ≠ x s) (r : Fin m) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ z ∈ Metric.closedBall (pt2 (x r) 0) δ, z ≠ pt2 (x r) 0 →
      z ∈ collinearDomain x ∧
        ‖gradient (collinearPotential q x p) z -
          (-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (z - pt2 (x r) 0)‖ ≤ M := by
  have hm : 0 < m := r.pos
  obtain ⟨δ, hδ, M, hM, -, -, hloc⟩ := exists_local_sep_bound hm q x hp hx
  refine ⟨δ, hδ, M, hM, fun z hz hzr ↦ ?_⟩
  obtain ⟨hother, herr⟩ := hloc r z hz
  have hdom : z ∈ collinearDomain x := (mem_collinearDomain_iff x z).2 fun s ↦ by
    by_cases hsr : s = r
    · exact hsr ▸ hzr
    · exact hother s (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩)
  refine ⟨hdom, ?_⟩
  rw [gradient_collinearPotential_eq_sum q x p hdom,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r), add_sub_cancel_left]
  exact herr

private lemma exists_inner_radius {m : ℕ} (hm : 0 < m) (q x : Fin m → ℝ) {p : ℝ} (hp : 0 < p)
    (hx : Pairwise fun r s ↦ x r ≠ x s) (hq : ∀ r, q r ≠ 0) {R : ℝ}
    (hR : 1 + ∑ r, |x r| < R) :
    ∃ ε > 0,
      (∀ r s : Fin m, r ≠ s → 2 * ε < dist (pt2 (x r) 0) (pt2 (x s) 0)) ∧
      (∀ r : Fin m, Metric.closedBall (pt2 (x r) 0) ε ⊆ Metric.ball 0 R) ∧
      (∀ r : Fin m, ∀ z ∈ Metric.closedBall (pt2 (x r) 0) ε,
        (∀ s ∈ Finset.univ.erase r, z ≠ pt2 (x s) 0) ∧
          ‖∑ s ∈ Finset.univ.erase r,
            (-p * q s * ‖z - pt2 (x s) 0‖ ^ (-p - 2)) • (z - pt2 (x s) 0)‖ ≤
              (1 / 2) * p * |q r| * ε ^ (-p - 1)) := by
  classical
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨δ, hδ, M, hM, hδ_half, hsep, hloc⟩ := exists_local_sep_bound hm q x hp hx
  let qmin : ℝ := Finset.univ.inf' hne fun r : Fin m ↦ |q r|
  have hqmin_pos : 0 < qmin := by
    rw [Finset.lt_inf'_iff]; exact fun r _ ↦ abs_pos.mpr (hq r)
  let c₀ : ℝ := (p * qmin) / (2 * (M + 1))
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos hp hqmin_pos) (by linarith)
  let ε : ℝ := min δ (c₀ ^ (1 / (p + 1)))
  have hε_pos : 0 < ε := lt_min hδ (Real.rpow_pos_of_pos hc₀_pos _)
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  have hε_pow : ε ^ (p + 1) ≤ c₀ := by
    have h1 : ε ^ (p + 1) ≤ (c₀ ^ (1 / (p + 1))) ^ (p + 1) :=
      Real.rpow_le_rpow hε_pos.le (min_le_right _ _) (by linarith)
    have hp1 : p + 1 ≠ 0 := by linarith
    rw [← Real.rpow_mul hc₀_pos.le, show (1 / (p + 1)) * (p + 1) = 1 by field_simp [hp1],
      Real.rpow_one] at h1
    exact h1
  refine ⟨ε, hε_pos, fun r s hrs ↦ by linarith [hsep r s hrs], fun r z hz ↦ ?_,
    fun r z hz ↦ ?_⟩
  · rw [mem_ball_zero_iff]
    have hzc : ‖z - pt2 (x r) 0‖ ≤ ε := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hxr_le : ‖pt2 (x r) 0‖ ≤ ∑ s, |x s| := by
      rw [norm_pt2_axis]
      exact Finset.single_le_sum (fun s _ ↦ abs_nonneg (x s)) (Finset.mem_univ r)
    calc ‖z‖ = ‖(z - pt2 (x r) 0) + pt2 (x r) 0‖ := by congr 1; abel
      _ ≤ ‖z - pt2 (x r) 0‖ + ‖pt2 (x r) 0‖ := norm_add_le _ _
      _ ≤ ε + ∑ s, |x s| := add_le_add hzc hxr_le
      _ < R := by linarith
  · have hzδ : z ∈ Metric.closedBall (pt2 (x r) 0) δ :=
      Metric.closedBall_subset_closedBall hε_le_δ hz
    obtain ⟨hother, hleM⟩ := hloc r z hzδ
    refine ⟨hother, hleM.trans ?_⟩
    have hqr_ge : qmin ≤ |q r| :=
      Finset.inf'_le (f := fun s : Fin m ↦ |q s|) (Finset.mem_univ r)
    have hM_mul : M * ε ^ (p + 1) ≤ (1 / 2) * p * |q r| := by
      calc M * ε ^ (p + 1)
          ≤ (M + 1) * c₀ := mul_le_mul (by linarith) hε_pow (by positivity) (by linarith)
        _ = (1 / 2) * p * qmin := by
            simp only [c₀]; field_simp [(by linarith : M + 1 ≠ 0)]
        _ ≤ (1 / 2) * p * |q r| := by gcongr
    have hε_inv : ε ^ (p + 1) * ε ^ (-p - 1) = 1 := by
      rw [← Real.rpow_add hε_pos, show (p + 1) + (-p - 1) = 0 by ring, Real.rpow_zero]
    calc M = M * (ε ^ (p + 1) * ε ^ (-p - 1)) := by rw [hε_inv, mul_one]
      _ = (M * ε ^ (p + 1)) * ε ^ (-p - 1) := by ring
      _ ≤ ((1 / 2) * p * |q r|) * ε ^ (-p - 1) :=
          mul_le_mul_of_nonneg_right hM_mul (Real.rpow_nonneg hε_pos.le _)
      _ = (1 / 2) * p * |q r| * ε ^ (-p - 1) := by ring

end LocalChargeAsymptotics

/-! ### 3. Patched vector field and Poincare-Hopf count -/

section MorseCount

open PaperLib

private lemma continuousOn_biUnion_of_isClosed {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) (s : Finset ι) (A : ι → Set X)
    (hclosed : ∀ i ∈ s, IsClosed (A i)) (hcont : ∀ i ∈ s, ContinuousOn f (A i)) :
    ContinuousOn f (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousOn_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hcont a (Finset.mem_insert_self a s)).union_of_isClosed
      (ih (fun i hi ↦ hclosed i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi)))
      (hclosed a (Finset.mem_insert_self a s))
      (s.finite_toSet.isClosed_biUnion fun i hi ↦ hclosed i (Finset.mem_insert_of_mem hi))

private lemma circleDegree_eq_one_of_near_radial {g : ℂ → ℂ} (hg : Continuous g)
    (u : C(Circle, Circle)) (hu : ∀ w : Circle, (u w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w)
    {β : ℝ} (hβ : β ≠ 0) (hclose : ∀ w : Circle, ‖g (w : ℂ) - β • (w : ℂ)‖ ≤ (1 / 2) * |β|) :
    u.circleDegree = 1 := by
  let H₀ : unitInterval × Circle → ℂ := fun p ↦
    (1 - (p.1 : ℝ)) • g (p.2 : ℂ) + (p.1 : ℝ) • (β • (p.2 : ℂ))
  have hH₀_cont : Continuous H₀ :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hg.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((continuous_const (y := β)).smul (continuous_subtype_val.comp continuous_snd)))
  have hH₀_ne : ∀ p : unitInterval × Circle, H₀ p ≠ 0 := fun ⟨t, w⟩ ↦ by
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have hdiff : H₀ (t, w) - β • (w : ℂ) = (1 - (t : ℝ)) • (g (w : ℂ) - β • (w : ℂ)) := by
      dsimp only [H₀]; module
    have hbd : ‖H₀ (t, w) - β • (w : ℂ)‖ ≤ (1 / 2) * |β| := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht1]
      calc (1 - (t : ℝ)) * ‖g (w : ℂ) - β • (w : ℂ)‖
          ≤ 1 * ((1 / 2) * |β|) :=
            mul_le_mul (by linarith) (hclose w) (norm_nonneg _) zero_le_one
        _ = (1 / 2) * |β| := one_mul _
    have hbw : ‖β • (w : ℂ)‖ = |β| := by
      rw [norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one]
    have htri : |β| ≤ ‖H₀ (t, w)‖ + (1 / 2) * |β| := by
      calc |β| = ‖β • (w : ℂ)‖ := hbw.symm
        _ ≤ ‖H₀ (t, w)‖ + ‖H₀ (t, w) - β • (w : ℂ)‖ := norm_le_norm_add_norm_sub _ _
        _ ≤ ‖H₀ (t, w)‖ + (1 / 2) * |β| := by gcongr
    exact norm_ne_zero_iff.mp (by linarith [abs_pos.mpr hβ])
  let u₀ : C(Circle, Circle) :=
    if 0 < β then ContinuousMap.id Circle else -ContinuousMap.id Circle
  have hu₀_deg : u₀.circleDegree = 1 := by
    by_cases hpos : 0 < β
    · simp [u₀, hpos]
    · simp [u₀, hpos]
  let H : u.Homotopy u₀ :=
    { toFun p := ⟨(‖H₀ p‖⁻¹ : ℝ) • H₀ p, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hH₀_ne p))])⟩
      continuous_toFun :=
        (((continuous_norm.comp hH₀_cont).inv₀ fun p ↦
          norm_ne_zero_iff.2 (hH₀_ne p)).smul hH₀_cont).subtype_mk _
      map_zero_left w := by
        ext
        change (‖H₀ (0, w)‖⁻¹ : ℝ) • H₀ (0, w) = (u w : ℂ)
        have h0 : H₀ (0, w) = g (w : ℂ) := by simp [H₀]
        rw [h0, hu w]
      map_one_left w := by
        ext
        change (‖H₀ (1, w)‖⁻¹ : ℝ) • H₀ (1, w) = (u₀ w : ℂ)
        have h1 : H₀ (1, w) = β • (w : ℂ) := by simp [H₀]
        rw [h1, norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one, smul_smul]
        rcases lt_or_gt_of_ne hβ with hneg | hpos
        · have hsgn : |β|⁻¹ * β = -1 := by
            rw [abs_of_neg hneg]; field_simp [hβ]
          rw [hsgn, neg_one_smul]
          simp [u₀, not_lt.mpr hneg.le]
        · have hsgn : |β|⁻¹ * β = 1 := by
            rw [abs_of_pos hpos]; field_simp [hβ]
          rw [hsgn, one_smul]
          simp [u₀, hpos] }
  rw [ContinuousMap.circleDegree_eq_of_homotopic ⟨H⟩, hu₀_deg]

private def chargeErr {m : ℕ} (q x : Fin m → ℝ) (p : ℝ) (r : Fin m)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ s ∈ Finset.univ.erase r, (-p * q s * ‖z - pt2 (x s) 0‖ ^ (-p - 2)) • (z - pt2 (x s) 0)

private def radialBlendField {m : ℕ} (q x : Fin m → ℝ) (p ε : ℝ) (r : Fin m)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-p * q r * (max (ε / 2) ‖z - pt2 (x r) 0‖) ^ (-p - 2)) • (z - pt2 (x r) 0) +
    max 0 (2 * ‖z - pt2 (x r) 0‖ / ε - 1) • chargeErr q x p r z

private lemma radialBlendField_eq_linear {m : ℕ} (q x : Fin m → ℝ) {p ε : ℝ} (hε : 0 < ε)
    (r : Fin m) {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z - pt2 (x r) 0‖ ≤ ε / 2) :
    radialBlendField q x p ε r z =
      (-p * q r * (ε / 2) ^ (-p - 2)) • (z - pt2 (x r) 0) := by
  dsimp only [radialBlendField]
  have hmax1 : max (ε / 2) ‖z - pt2 (x r) 0‖ = ε / 2 := max_eq_left hz
  have hle0 : 2 * ‖z - pt2 (x r) 0‖ / ε - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hε]; linarith
  rw [hmax1, max_eq_left hle0, zero_smul, add_zero]

private lemma norm_charge_term_ge {p q ε : ℝ} (hp : 0 < p) {v : EuclideanSpace ℝ (Fin 2)}
    (hv_pos : 0 < ‖v‖) (hv_le : ‖v‖ ≤ ε) :
    p * |q| * ε ^ (-p - 1) ≤ ‖(-p * q * ‖v‖ ^ (-p - 2)) • v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hp,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc (p * |q|),
    rpow_neg_sub_two_mul_self hv_pos]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hv_pos hv_le (by linarith)) (by positivity)

private lemma radialBlendField_eq_zero_iff {m : ℕ} (q x : Fin m → ℝ) {p ε : ℝ} (hp : 0 < p)
    (hε : 0 < ε) (hq : ∀ r, q r ≠ 0) (r : Fin m)
    (herr : ∀ z ∈ Metric.closedBall (pt2 (x r) 0) ε,
      ‖chargeErr q x p r z‖ ≤ (1 / 2) * p * |q r| * ε ^ (-p - 1))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Metric.closedBall (pt2 (x r) 0) ε) :
    radialBlendField q x p ε r z = 0 ↔ z = pt2 (x r) 0 := by
  constructor
  · intro hv0
    have hz_le : ‖z - pt2 (x r) 0‖ ≤ ε := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    by_cases hhalf : ‖z - pt2 (x r) 0‖ ≤ ε / 2
    · rw [radialBlendField_eq_linear q x hε r hhalf, smul_eq_zero] at hv0
      rcases hv0 with hc | hsub
      · have hne : -p * q r * (ε / 2) ^ (-p - 2) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp.ne') (hq r)) ?_
          exact (Real.rpow_pos_of_pos (half_pos hε) _).ne'
        exact absurd hc hne
      · exact sub_eq_zero.mp hsub
    · push Not at hhalf
      have hmax1 : max (ε / 2) ‖z - pt2 (x r) 0‖ = ‖z - pt2 (x r) 0‖ := max_eq_right hhalf.le
      have hle1 : max 0 (2 * ‖z - pt2 (x r) 0‖ / ε - 1) ≤ 1 := by
        refine max_le zero_le_one ?_
        rw [sub_le_iff_le_add, div_le_iff₀ hε]
        linarith
      have hnn0 : 0 ≤ max 0 (2 * ‖z - pt2 (x r) 0‖ / ε - 1) := le_max_left _ _
      have herr_le : ‖max 0 (2 * ‖z - pt2 (x r) 0‖ / ε - 1) • chargeErr q x p r z‖ ≤
          (1 / 2) * p * |q r| * ε ^ (-p - 1) := by
        rw [norm_smul, Real.norm_of_nonneg hnn0]
        calc max 0 (2 * ‖z - pt2 (x r) 0‖ / ε - 1) * ‖chargeErr q x p r z‖
            ≤ 1 * ‖chargeErr q x p r z‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
          _ = ‖chargeErr q x p r z‖ := one_mul _
          _ ≤ (1 / 2) * p * |q r| * ε ^ (-p - 1) := herr z hz
      have hmain_ge : p * |q r| * ε ^ (-p - 1) ≤
          ‖(-p * q r * (max (ε / 2) ‖z - pt2 (x r) 0‖) ^ (-p - 2)) • (z - pt2 (x r) 0)‖ := by
        rw [hmax1]
        exact norm_charge_term_ge hp (lt_trans (half_pos hε) hhalf) hz_le
      have hvr_pos : 0 < ‖radialBlendField q x p ε r z‖ := by
        have htri :
            ‖(-p * q r * (max (ε / 2) ‖z - pt2 (x r) 0‖) ^ (-p - 2)) • (z - pt2 (x r) 0)‖ ≤
              ‖radialBlendField q x p ε r z‖ +
                ‖max 0 (2 * ‖z - pt2 (x r) 0‖ / ε - 1) • chargeErr q x p r z‖ := by
          calc ‖(-p * q r * (max (ε / 2) ‖z - pt2 (x r) 0‖) ^ (-p - 2)) • (z - pt2 (x r) 0)‖
              = ‖radialBlendField q x p ε r z -
                  max 0 (2 * ‖z - pt2 (x r) 0‖ / ε - 1) • chargeErr q x p r z‖ := by
                dsimp only [radialBlendField]; rw [add_sub_cancel_right]
            _ ≤ ‖radialBlendField q x p ε r z‖ +
                  ‖max 0 (2 * ‖z - pt2 (x r) 0‖ / ε - 1) • chargeErr q x p r z‖ := norm_sub_le _ _
        have hhalf_pos : 0 < (1 / 2) * p * |q r| * ε ^ (-p - 1) :=
          mul_pos (mul_pos (mul_pos (by norm_num) hp) (abs_pos.mpr (hq r)))
            (Real.rpow_pos_of_pos hε _)
        linarith
      rw [hv0, norm_zero] at hvr_pos
      exact absurd hvr_pos (lt_irrefl 0)
  · rintro rfl
    rw [radialBlendField_eq_linear q x hε r (by simpa using (half_pos hε).le), sub_self, smul_zero]

private lemma radialBlendField_eq_gradient_sphere {m : ℕ} (q x : Fin m → ℝ) {p ε : ℝ}
    (hε : 0 < ε) (r : Fin m) {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z - pt2 (x r) 0‖ = ε)
    (hother : ∀ s ∈ Finset.univ.erase r, z ≠ pt2 (x s) 0) :
    radialBlendField q x p ε r z = gradient (collinearPotential q x p) z := by
  have hdom : z ∈ collinearDomain x := (mem_collinearDomain_iff x z).2 fun s ↦ by
    by_cases hsr : s = r
    · intro h0; subst hsr; rw [h0, sub_self, norm_zero] at hz; linarith
    · exact hother s (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩)
  rw [gradient_collinearPotential_eq_sum q x p hdom,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  dsimp only [radialBlendField, chargeErr]
  have hmax1 : max (ε / 2) ‖z - pt2 (x r) 0‖ = ‖z - pt2 (x r) 0‖ := max_eq_right (by linarith)
  have hmax2 : max 0 (2 * ‖z - pt2 (x r) 0‖ / ε - 1) = 1 := by
    rw [hz, show 2 * ε / ε - 1 = 1 by field_simp [hε.ne']; ring]
    exact max_eq_right zero_le_one
  rw [hmax1, hmax2, one_smul]

private lemma continuousOn_radialBlendField {m : ℕ} (q x : Fin m → ℝ) {p ε : ℝ} (hε : 0 < ε)
    (r : Fin m)
    (hother : ∀ z ∈ Metric.closedBall (pt2 (x r) 0) ε,
      ∀ s ∈ Finset.univ.erase r, z ≠ pt2 (x s) 0) :
    ContinuousOn (radialBlendField q x p ε r) (Metric.closedBall (pt2 (x r) 0) ε) := by
  have hmax_ne : ∀ z : EuclideanSpace ℝ (Fin 2), max (ε / 2) ‖z - pt2 (x r) 0‖ ≠ 0 := fun z ↦
    (lt_of_lt_of_le (half_pos hε) (le_max_left _ _)).ne'
  have hterm1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (-p * q r * (max (ε / 2) ‖z - pt2 (x r) 0‖) ^ (-p - 2)) • (z - pt2 (x r) 0)) :=
    (continuous_const.mul
      ((continuous_const.max (continuous_id.sub continuous_const).norm).rpow_const
        fun z ↦ Or.inl (hmax_ne z))).smul (continuous_id.sub continuous_const)
  have hcoeff2 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      max 0 (2 * ‖z - pt2 (x r) 0‖ / ε - 1)) :=
    continuous_const.max
      (((continuous_const.mul (continuous_id.sub continuous_const).norm).div_const ε).sub
        continuous_const)
  have herr_cont : ContinuousOn (chargeErr q x p r) (Metric.closedBall (pt2 (x r) 0) ε) := by
    refine continuousOn_finsetSum (Finset.univ.erase r) fun s hs ↦ ?_
    have hs_ne : ∀ z ∈ Metric.closedBall (pt2 (x r) 0) ε, ‖z - pt2 (x s) 0‖ ≠ 0 := fun z hz ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hother z hz s hs))
    have hpow : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - pt2 (x s) 0‖ ^ (-p - 2))
        (Metric.closedBall (pt2 (x r) 0) ε) :=
      ((continuous_id.sub continuous_const).norm.continuousOn).rpow_const
        fun z hz ↦ Or.inl (hs_ne z hz)
    exact (continuousOn_const.mul hpow).smul (continuous_id.sub continuous_const).continuousOn
  exact hterm1.continuousOn.add (hcoeff2.continuousOn.smul herr_cont)

private lemma vectorFieldIndex_rescaled_linear {m : ℕ} (q x : Fin m → ℝ) {p R ε : ℝ}
    (hp : 0 < p) (hR : 0 < R) (hε : 0 < ε) (hq : ∀ r, q r ≠ 0)
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {g : ℂ → ℂ} (hg : Continuous g)
    (hg_eq : ∀ w, g w = complexEquivPlane.symm (V (R • complexEquivPlane w)))
    (hV_eq : ∀ r, ∀ z ∈ Metric.closedBall (pt2 (x r) 0) ε, V z = radialBlendField q x p ε r z)
    (r : Fin m) :
    let w₀ := complexEquivPlane.symm (R⁻¹ • pt2 (x r) 0)
    g w₀ = 0 →
    PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
      (v := fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x))
      (PoincareHopf.continuous_totalSpaceMk_model hg) w₀ = 1 := by
  intro w₀ hg0
  have htoC : R • complexEquivPlane w₀ = pt2 (x r) 0 := by
    dsimp only [w₀]
    rw [complexEquivPlane.apply_symm_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  let α : ℝ := -p * q r * (ε / 2) ^ (-p - 2) * R
  have hα_ne : α ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp.ne') (hq r)) ?_) hR.ne'
    exact (Real.rpow_pos_of_pos (half_pos hε) _).ne'
  let A : ℂ →L[ℝ] ℂ := α • ContinuousLinearMap.id ℝ ℂ
  have hA_det : A.det = α ^ 2 := by
    rw [ContinuousLinearMap.det, show A.toLinearMap = α • (LinearMap.id : ℂ →ₗ[ℝ] ℂ) from rfl,
      LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, mul_one]
  have hA_det_pos : 0 < A.det := by rw [hA_det]; exact sq_pos_of_ne_zero hα_ne
  have hev : g =ᶠ[𝓝 w₀] fun w ↦ α • (w - w₀) := by
    filter_upwards [Metric.ball_mem_nhds w₀ (by positivity : 0 < ε / (2 * R))] with w hw
    have hdist_ball : ‖R • complexEquivPlane w - pt2 (x r) 0‖ ≤ ε / 2 := by
      have hw' : ‖w - w₀‖ < ε / (2 * R) := mem_ball_iff_norm.1 hw
      refine le_of_lt <| calc ‖R • complexEquivPlane w - pt2 (x r) 0‖
          = ‖R • complexEquivPlane (w - w₀)‖ := by rw [map_sub, smul_sub, htoC]
        _ = R * ‖w - w₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg hR.le, complexEquivPlane.norm_map]
        _ < R * (ε / (2 * R)) := mul_lt_mul_of_pos_left hw' hR
        _ = ε / 2 := by field_simp [hR.ne']
    have hz_cb : R • complexEquivPlane w ∈ Metric.closedBall (pt2 (x r) 0) ε := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    rw [hg_eq w, hV_eq r _ hz_cb, radialBlendField_eq_linear q x hε r hdist_ball]
    have hsub_eq : R • complexEquivPlane w - pt2 (x r) 0 = R • complexEquivPlane (w - w₀) := by
      rw [map_sub, smul_sub, htoC]
    rw [hsub_eq, smul_smul, map_smul, complexEquivPlane.symm_apply_apply]
  have hderiv : HasFDerivAt g A w₀ :=
    (((hasFDerivAt_id w₀).sub_const w₀).const_smul α).congr_of_eventuallyEq hev
  rw [PoincareHopf.vectorFieldIndex_model_of_hasFDerivAt Complex.finrank_real_complex
    (PoincareHopf.continuous_totalSpaceMk_model hg) hg0 hderiv hA_det_pos.ne',
    sign_pos hA_det_pos]
  rfl

private lemma vectorFieldIndex_rescaled_crit {m : ℕ} (q x : Fin m → ℝ) {p R ε : ℝ}
    (hp : 0 < p) (hR : 0 < R)
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {g : ℂ → ℂ} (hg : Continuous g)
    (hg_eq : ∀ w, g w = complexEquivPlane.symm (V (R • complexEquivPlane w)))
    (hV_grad : ∀ z ∈ (⋃ r : Fin m, Metric.closedBall (pt2 (x r) 0) ε)ᶜ,
      V z = gradient (collinearPotential q x p) z)
    {z : EuclideanSpace ℝ (Fin 2)} (hz_dom : z ∈ collinearDomain x)
    (hz_not_in : z ∉ ⋃ r : Fin m, Metric.closedBall (pt2 (x r) 0) ε)
    (hnd : TauCeti.IsNondegenerateCriticalPoint (collinearPotential q x p) z) :
    let w₀ := complexEquivPlane.symm (R⁻¹ • z)
    g w₀ = 0 →
    PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
      (v := fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x))
      (PoincareHopf.continuous_totalSpaceMk_model hg) w₀ = -1 := by
  intro w₀ hg0
  have htoC : R • complexEquivPlane w₀ = z := by
    dsimp only [w₀]
    rw [complexEquivPlane.apply_symm_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  let S_in : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ r : Fin m, Metric.closedBall (pt2 (x r) 0) ε
  have hSin_compl_open : IsOpen S_inᶜ :=
    (isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall).isOpen_compl
  have hev : g =ᶠ[𝓝 w₀] fun w ↦
      complexEquivPlane.symm (gradient (collinearPotential q x p) (R • complexEquivPlane w)) := by
    have hz_compl : R • complexEquivPlane w₀ ∈ S_inᶜ := by rw [htoC]; exact hz_not_in
    have hpre : (fun w ↦ R • complexEquivPlane w) ⁻¹' S_inᶜ ∈ 𝓝 w₀ :=
      ((continuous_const (y := R)).smul complexEquivPlane.continuous).continuousAt.preimage_mem_nhds
        (hSin_compl_open.mem_nhds hz_compl)
    filter_upwards [hpre] with w hw
    rw [hg_eq w, hV_grad _ hw]
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fderiv ℝ (gradient (collinearPotential q x p)) z
  have hgrad_diff : DifferentiableAt ℝ (gradient (collinearPotential q x p)) z :=
    ((contDiffAt_collinearPotential q x p 2 hz_dom).gradient_right (m := 1)
      le_rfl).differentiableAt one_ne_zero
  let Lin : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := R • complexEquivPlane.toContinuousLinearMap
  let Lout : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := complexEquivPlane.symm.toContinuousLinearMap
  let A : ℂ →L[ℝ] ℂ := Lout.comp (B.comp Lin)
  have hgrad_at : HasFDerivAt (gradient (collinearPotential q x p)) B (Lin w₀) := by
    change HasFDerivAt (gradient (collinearPotential q x p)) B (R • complexEquivPlane w₀)
    rw [htoC]
    exact hgrad_diff.hasFDerivAt
  have hmid : HasFDerivAt
      (fun w ↦ gradient (collinearPotential q x p) (R • complexEquivPlane w)) (B.comp Lin) w₀ :=
    hgrad_at.comp w₀ Lin.hasFDerivAt
  have hcomp_deriv : HasFDerivAt
      (fun w ↦ complexEquivPlane.symm
        (gradient (collinearPotential q x p) (R • complexEquivPlane w))) A w₀ :=
    (Lout.hasFDerivAt (x := gradient (collinearPotential q x p)
      (R • complexEquivPlane w₀))).comp w₀ hmid
  have hderiv : HasFDerivAt g A w₀ := hcomp_deriv.congr_of_eventuallyEq hev
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ := complexEquivPlane.symm.toLinearEquiv
  have hA_eq : A.toLinearMap = R • ((e : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) ∘ₗ B.toLinearMap ∘ₗ
      (e.symm : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) := by
    ext v
    change complexEquivPlane.symm (B (R • complexEquivPlane v)) =
      R • complexEquivPlane.symm (B (complexEquivPlane v))
    rw [map_smul, map_smul]
  have hA_det : A.det = R ^ 2 * B.det := by
    rw [ContinuousLinearMap.det, hA_eq, LinearMap.det_smul, Complex.finrank_real_complex,
      LinearMap.det_conj B.toLinearMap e]
  have hB_neg : B.det < 0 := det_fderiv_gradient_collinearPotential_neg hp hz_dom hnd
  have hA_det_neg : A.det < 0 := by
    rw [hA_det]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hR) hB_neg
  rw [PoincareHopf.vectorFieldIndex_model_of_hasFDerivAt Complex.finrank_real_complex
    (PoincareHopf.continuous_totalSpaceMk_model hg) hg0 hderiv hA_det_neg.ne,
    sign_neg hA_det_neg]
  rfl

private lemma gradient_collinearPotential_ne_zero_near_charge {m : ℕ} (q x : Fin m → ℝ)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) (hq : ∀ r, q r ≠ 0)
    (herr_bd : ∀ r : Fin m, ∀ z ∈ Metric.closedBall (pt2 (x r) 0) ε,
      (∀ s ∈ Finset.univ.erase r, z ≠ pt2 (x s) 0) ∧
        ‖chargeErr q x p r z‖ ≤ (1 / 2) * p * |q r| * ε ^ (-p - 1))
    (r : Fin m) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Metric.closedBall (pt2 (x r) 0) ε)
    (hzr : z ≠ pt2 (x r) 0) :
    z ∈ collinearDomain x ∧ gradient (collinearPotential q x p) z ≠ 0 := by
  have hother := (herr_bd r z hz).1
  have hdom : z ∈ collinearDomain x := (mem_collinearDomain_iff x z).2 fun s ↦ by
    by_cases hsr : s = r
    · exact hsr ▸ hzr
    · exact hother s (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩)
  refine ⟨hdom, fun h0 ↦ ?_⟩
  have hz_pos : 0 < ‖z - pt2 (x r) 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzr)
  have hz_le : ‖z - pt2 (x r) 0‖ ≤ ε := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hsplit : gradient (collinearPotential q x p) z =
      (-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (z - pt2 (x r) 0) + chargeErr q x p r z := by
    rw [gradient_collinearPotential_eq_sum q x p hdom,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    rfl
  rw [h0] at hsplit
  have herr_norm : ‖(-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (z - pt2 (x r) 0)‖ =
      ‖chargeErr q x p r z‖ := by
    rw [show (-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (z - pt2 (x r) 0) =
        -chargeErr q x p r z from eq_neg_of_add_eq_zero_left hsplit.symm, norm_neg]
  have hmain_ge : p * |q r| * ε ^ (-p - 1) ≤
      ‖(-p * q r * ‖z - pt2 (x r) 0‖ ^ (-p - 2)) • (z - pt2 (x r) 0)‖ :=
    norm_charge_term_ge hp hz_pos hz_le
  have herr_le : ‖chargeErr q x p r z‖ ≤ (1 / 2) * p * |q r| * ε ^ (-p - 1) :=
    (herr_bd r z hz).2
  have hhalf_pos : 0 < (1 / 2) * p * |q r| * ε ^ (-p - 1) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hp) (abs_pos.mpr (hq r)))
      (Real.rpow_pos_of_pos hε _)
  linarith

private def patchedCollinearField {m : ℕ} (q x : Fin m → ℝ) (p ε : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := by
  classical
  exact if h : ∃ r : Fin m, z ∈ Metric.closedBall (pt2 (x r) 0) ε then
    radialBlendField q x p ε (Classical.choose h) z
  else gradient (collinearPotential q x p) z

private lemma closedBall_disjoint_index {m : ℕ} {x : Fin m → ℝ} {ε : ℝ}
    (hsep : ∀ r s : Fin m, r ≠ s → 2 * ε < dist (pt2 (x r) 0) (pt2 (x s) 0))
    {r s : Fin m} {z : EuclideanSpace ℝ (Fin 2)}
    (hzr : z ∈ Metric.closedBall (pt2 (x r) 0) ε)
    (hzs : z ∈ Metric.closedBall (pt2 (x s) 0) ε) : r = s := by
  by_contra hrs
  have h1 : dist (pt2 (x r) 0) (pt2 (x s) 0) ≤
      dist (pt2 (x r) 0) z + dist z (pt2 (x s) 0) := dist_triangle _ _ _
  rw [dist_comm (pt2 (x r) 0) z] at h1
  linarith [hsep r s hrs, Metric.mem_closedBall.mp hzr, Metric.mem_closedBall.mp hzs]

private lemma patchedCollinearField_eq_radialBlendField {m : ℕ} (q x : Fin m → ℝ) {p ε : ℝ}
    (hsep : ∀ r s : Fin m, r ≠ s → 2 * ε < dist (pt2 (x r) 0) (pt2 (x s) 0))
    {r : Fin m} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Metric.closedBall (pt2 (x r) 0) ε) :
    patchedCollinearField q x p ε z = radialBlendField q x p ε r z := by
  classical
  have hex : ∃ s : Fin m, z ∈ Metric.closedBall (pt2 (x s) 0) ε := ⟨r, hz⟩
  dsimp only [patchedCollinearField]
  rw [dite_eq_left hex,
    closedBall_disjoint_index hsep (Classical.choose_spec hex) hz]

private lemma patchedCollinearField_eq_gradient {m : ℕ} (q x : Fin m → ℝ) {p ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ r s : Fin m, r ≠ s → 2 * ε < dist (pt2 (x r) 0) (pt2 (x s) 0))
    (hother : ∀ r : Fin m, ∀ z ∈ Metric.closedBall (pt2 (x r) 0) ε,
      ∀ s ∈ Finset.univ.erase r, z ≠ pt2 (x s) 0)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ (⋃ r : Fin m, Metric.ball (pt2 (x r) 0) ε)ᶜ) :
    patchedCollinearField q x p ε z = gradient (collinearPotential q x p) z := by
  classical
  dsimp only [patchedCollinearField]
  by_cases hex : ∃ r : Fin m, z ∈ Metric.closedBall (pt2 (x r) 0) ε
  · obtain ⟨r, hr⟩ := hex
    have hnot_ball : z ∉ Metric.ball (pt2 (x r) 0) ε := fun hb ↦ hz (Set.mem_iUnion.2 ⟨r, hb⟩)
    have hdist_eq : ‖z - pt2 (x r) 0‖ = ε := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hr
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot_ball
      exact le_antisymm hr hnot_ball
    have hex' : ∃ s : Fin m, z ∈ Metric.closedBall (pt2 (x s) 0) ε := ⟨r, hr⟩
    rw [dite_eq_left hex', closedBall_disjoint_index hsep (Classical.choose_spec hex') hr]
    exact radialBlendField_eq_gradient_sphere q x hε r hdist_eq (hother r z hr)
  · rw [dite_eq_right hex]

private lemma continuous_patchedCollinearField {m : ℕ} (q x : Fin m → ℝ) {p ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ r s : Fin m, r ≠ s → 2 * ε < dist (pt2 (x r) 0) (pt2 (x s) 0))
    (hother : ∀ r : Fin m, ∀ z ∈ Metric.closedBall (pt2 (x r) 0) ε,
      ∀ s ∈ Finset.univ.erase r, z ≠ pt2 (x s) 0) :
    Continuous (patchedCollinearField q x p ε) := by
  let S_in : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ r : Fin m, Metric.closedBall (pt2 (x r) 0) ε
  let S_out : Set (EuclideanSpace ℝ (Fin 2)) := (⋃ r : Fin m, Metric.ball (pt2 (x r) 0) ε)ᶜ
  have hS_out_sub : S_out ⊆ collinearDomain x := fun z hz ↦
    (mem_collinearDomain_iff x z).2 fun r h0 ↦
      hz (Set.mem_iUnion.2 ⟨r, by rw [h0]; exact Metric.mem_ball_self hε⟩)
  have hV_cont_in : ContinuousOn (patchedCollinearField q x p ε) S_in := by
    have hS_in_eq : S_in =
        ⋃ r ∈ (Finset.univ : Finset (Fin m)), Metric.closedBall (pt2 (x r) 0) ε := by
      ext z; simp [S_in]
    rw [hS_in_eq]
    refine continuousOn_biUnion_of_isClosed (patchedCollinearField q x p ε) Finset.univ
      (fun r ↦ Metric.closedBall (pt2 (x r) 0) ε) (fun _ _ ↦ Metric.isClosed_closedBall)
      fun r _ ↦ (continuousOn_radialBlendField q x hε r (hother r)).congr
        fun z hz ↦ patchedCollinearField_eq_radialBlendField q x hsep hz
  have hV_cont_out : ContinuousOn (patchedCollinearField q x p ε) S_out := by
    have hgrad_cont : ContinuousOn (gradient (collinearPotential q x p)) (collinearDomain x) :=
      fun z hz ↦ ((contDiffAt_collinearPotential q x p 1 hz).gradient_right (m := 0)
        (by simp)).continuousAt.continuousWithinAt
    exact (hgrad_cont.mono hS_out_sub).congr
      fun z hz ↦ patchedCollinearField_eq_gradient q x hε hsep hother hz
  rw [← continuousOn_univ, ← show S_in ∪ S_out = Set.univ from by
    ext z; simp only [S_in, S_out, Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff,
      Set.mem_univ, iff_true, not_exists]
    by_cases h : ∃ r, z ∈ Metric.ball (pt2 (x r) 0) ε
    · obtain ⟨r, hr⟩ := h; exact Or.inl ⟨r, Metric.ball_subset_closedBall hr⟩
    · exact Or.inr fun r hr ↦ h ⟨r, hr⟩]
  exact hV_cont_in.union_of_isClosed hV_cont_out
    (isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall)
    (isOpen_iUnion fun _ ↦ Metric.isOpen_ball).isClosed_compl

private lemma patchedCollinearField_eq_zero_iff {m : ℕ} (q x : Fin m → ℝ) {p ε : ℝ}
    (hp : 0 < p) (hε : 0 < ε)
    (hsep : ∀ r s : Fin m, r ≠ s → 2 * ε < dist (pt2 (x r) 0) (pt2 (x s) 0))
    (hq : ∀ r, q r ≠ 0)
    (herr_bd : ∀ r : Fin m, ∀ z ∈ Metric.closedBall (pt2 (x r) 0) ε,
      (∀ s ∈ Finset.univ.erase r, z ≠ pt2 (x s) 0) ∧
        ‖chargeErr q x p r z‖ ≤ (1 / 2) * p * |q r| * ε ^ (-p - 1))
    (hgrad_ne : ∀ r : Fin m, ∀ z ∈ Metric.closedBall (pt2 (x r) 0) ε,
      z ≠ pt2 (x r) 0 → z ∈ collinearDomain x ∧ gradient (collinearPotential q x p) z ≠ 0)
    (z : EuclideanSpace ℝ (Fin 2)) :
    patchedCollinearField q x p ε z = 0 ↔
      (∃ r, z = pt2 (x r) 0) ∨
        (z ∈ collinearDomain x ∧ fderiv ℝ (collinearPotential q x p) z = 0) := by
  let crit := {w ∈ collinearDomain x | fderiv ℝ (collinearPotential q x p) w = 0}
  let S_in : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ r : Fin m, Metric.closedBall (pt2 (x r) 0) ε
  let S_out : Set (EuclideanSpace ℝ (Fin 2)) := (⋃ r : Fin m, Metric.ball (pt2 (x r) 0) ε)ᶜ
  have hS_out_sub : S_out ⊆ collinearDomain x := fun w hw ↦
    (mem_collinearDomain_iff x w).2 fun r h0 ↦
      hw (Set.mem_iUnion.2 ⟨r, by rw [h0]; exact Metric.mem_ball_self hε⟩)
  have hcrit_not_in : ∀ w ∈ crit, w ∉ S_in := fun w hw hmem ↦ by
    obtain ⟨r, hr⟩ := Set.mem_iUnion.1 hmem
    exact (hgrad_ne r w hr (hw.1 r)).2 (TauCeti.gradient_eq_zero_iff.2 hw.2)
  by_cases hex : ∃ r : Fin m, z ∈ Metric.closedBall (pt2 (x r) 0) ε
  · obtain ⟨r, hr⟩ := hex
    rw [patchedCollinearField_eq_radialBlendField q x hsep hr]
    rw [radialBlendField_eq_zero_iff q x hp hε hq r (fun w hw ↦ (herr_bd r w hw).2) hr]
    refine ⟨fun hzr ↦ Or.inl ⟨r, hzr⟩, ?_⟩
    rintro (⟨s, hzs⟩ | hcrit)
    · subst hzs
      exact congrArg (fun k ↦ pt2 (x k) 0)
        (closedBall_disjoint_index hsep (Metric.mem_closedBall_self hε.le) hr)
    · exact absurd (Set.mem_iUnion.2 ⟨r, hr⟩) (hcrit_not_in z hcrit)
  · have hz_out : z ∈ S_out := fun hmem ↦ by
      obtain ⟨r, hr⟩ := Set.mem_iUnion.1 hmem
      exact hex ⟨r, Metric.ball_subset_closedBall hr⟩
    rw [patchedCollinearField_eq_gradient q x hε hsep (fun r w hw ↦ (herr_bd r w hw).1) hz_out]
    refine ⟨fun h0 ↦ Or.inr ⟨hS_out_sub hz_out, TauCeti.gradient_eq_zero_iff.mp h0⟩, ?_⟩
    rintro (⟨r, rfl⟩ | hcrit)
    · exact absurd ⟨r, Metric.mem_closedBall_self hε.le⟩ hex
    · exact TauCeti.gradient_eq_zero_iff.2 hcrit.2

private lemma circleDegree_rescaled_monopole {m : ℕ} (q x : Fin m → ℝ) {p R ε : ℝ}
    (hp : 0 < p) (hR : 0 < R) (hQ : (∑ r, q r) ≠ 0)
    (hR_bd : ∀ z : EuclideanSpace ℝ (Fin 2), R ≤ ‖z‖ →
      z ∈ collinearDomain x ∧
        ‖gradient (collinearPotential q x p) z -
          (-p * (∑ r, q r) * ‖z‖ ^ (-p - 2)) • z‖ ≤
            (1 / 2) * ‖(-p * (∑ r, q r) * ‖z‖ ^ (-p - 2)) • z‖)
    (hc_in_ball : ∀ r : Fin m, Metric.closedBall (pt2 (x r) 0) ε ⊆ Metric.ball 0 R)
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {g : ℂ → ℂ} (hg : Continuous g)
    (hg_eq : ∀ w, g w = complexEquivPlane.symm (V (R • complexEquivPlane w)))
    (hV_grad : ∀ z ∈ (⋃ r : Fin m, Metric.ball (pt2 (x r) 0) ε)ᶜ,
      V z = gradient (collinearPotential q x p) z)
    (u : C(Circle, Circle)) (hu : ∀ w : Circle, (u w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w) :
    u.circleDegree = 1 := by
  let Q : ℝ := ∑ r, q r
  let β : ℝ := -p * Q * R ^ (-p - 1)
  have hβ_ne : β ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp.ne') hQ)
    (Real.rpow_pos_of_pos hR _).ne'
  refine circleDegree_eq_one_of_near_radial hg u hu hβ_ne fun w ↦ ?_
  let z : EuclideanSpace ℝ (Fin 2) := R • complexEquivPlane (w : ℂ)
  have hz_norm : ‖z‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, complexEquivPlane.norm_map, Circle.norm_coe, mul_one]
  have hz_out : z ∈ (⋃ r : Fin m, Metric.ball (pt2 (x r) 0) ε)ᶜ := fun hmem ↦ by
    obtain ⟨r, hr⟩ := Set.mem_iUnion.1 hmem
    have hlt := mem_ball_zero_iff.1 (hc_in_ball r (Metric.ball_subset_closedBall hr))
    linarith
  have hβ_eq : β • (w : ℂ) = complexEquivPlane.symm ((-p * Q * ‖z‖ ^ (-p - 2)) • z) := by
    rw [hz_norm, map_smul, map_smul, complexEquivPlane.symm_apply_apply, smul_smul]
    congr 1; dsimp only [β]; rw [← rpow_neg_sub_two_mul_self hR]; ring
  rw [show g (w : ℂ) = complexEquivPlane.symm (gradient (collinearPotential q x p) z) from by
      rw [hg_eq, hV_grad z hz_out],
    hβ_eq, ← map_sub, complexEquivPlane.symm.norm_map]
  obtain ⟨-, hbd⟩ := hR_bd z hz_norm.ge
  calc ‖gradient (collinearPotential q x p) z - (-p * Q * ‖z‖ ^ (-p - 2)) • z‖
      ≤ (1 / 2) * ‖(-p * Q * ‖z‖ ^ (-p - 2)) • z‖ := hbd
    _ = (1 / 2) * ‖β • (w : ℂ)‖ := by rw [hβ_eq, complexEquivPlane.symm.norm_map]
    _ = (1 / 2) * |β| := by rw [norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one]

/-- **Morse count for nondegenerate collinear potentials**: if `p > 0`, charge positions `x r` are
pairwise distinct, all charges `q r` are nonzero, total charge `∑ r, q r ≠ 0`, and all critical
points of `collinearPotential q x p` on `collinearDomain x` are nondegenerate, then the critical
set is finite, every critical point is a saddle, and there are exactly `m - 1` critical points. -/
theorem morseCount_collinearPotential {m : ℕ} {p : ℝ} (hp : 0 < p) {x q : Fin m → ℝ}
    (hx : Pairwise fun r s ↦ x r ≠ x s) (hq : ∀ r, q r ≠ 0) (hQ : (∑ r, q r) ≠ 0)
    (hMorse : TauCeti.HasNondegenerateCriticalPointsOn (collinearPotential q x p)
      (collinearDomain x)) :
    let crit := {z ∈ collinearDomain x | fderiv ℝ (collinearPotential q x p) z = 0}
    crit.Finite ∧ (∀ z ∈ crit, IsSaddlePoint (collinearPotential q x p) z) ∧
      crit.ncard = m - 1 := by
  classical
  intro crit
  have hm : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    simp at hQ
  let U : EuclideanSpace ℝ (Fin 2) → ℝ := collinearPotential q x p
  let c : Fin m → EuclideanSpace ℝ (Fin 2) := fun r ↦ pt2 (x r) 0
  let Q : ℝ := ∑ r, q r
  obtain ⟨R, hR_gt, hR_bd⟩ := exists_outer_radius q x hp hQ
  have hR_pos : 0 < R := by
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ abs_nonneg (x r), hR_gt]
  obtain ⟨ε, hε_pos, hsep, hc_in_ball, herr_bd⟩ := exists_inner_radius hm q x hp hx hq hR_gt
  have hcrit_sub_ball : crit ⊆ Metric.ball 0 R := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    by_contra hge; push Not at hge
    have hz_pos : 0 < ‖z‖ := by linarith
    obtain ⟨-, hnorm⟩ := hR_bd z hge
    rw [TauCeti.gradient_eq_zero_iff.2 hz.2, zero_sub, norm_neg] at hnorm
    have hmon_pos : 0 < ‖(-p * Q * ‖z‖ ^ (-p - 2)) • z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hp,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
      exact mul_pos (mul_pos (mul_pos hp (abs_pos.mpr hQ)) (Real.rpow_pos_of_pos hz_pos _)) hz_pos
    linarith
  have hgrad_ne_inner : ∀ r, ∀ z ∈ Metric.closedBall (c r) ε, z ≠ c r →
      z ∈ collinearDomain x ∧ gradient U z ≠ 0 := fun r z hz hzr ↦
    gradient_collinearPotential_ne_zero_near_charge q x hp hε_pos hq herr_bd r hz hzr
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall 0 R \ ⋃ r : Fin m, Metric.ball (c r) ε
  have hK_sub_dom : K ⊆ collinearDomain x := fun z hz ↦ (mem_collinearDomain_iff x z).2 fun r h0 ↦
    hz.2 (Set.mem_iUnion.2 ⟨r, by rw [h0]; exact Metric.mem_ball_self hε_pos⟩)
  have hcrit_eq_K : crit = {z ∈ K | fderiv ℝ U z = 0} := by
    ext z
    refine ⟨fun hz ↦ ⟨⟨Metric.ball_subset_closedBall (hcrit_sub_ball hz), fun hmem ↦ ?_⟩, hz.2⟩,
      fun hz ↦ ⟨hK_sub_dom hz.1, hz.2⟩⟩
    obtain ⟨r, hr⟩ := Set.mem_iUnion.1 hmem
    exact (hgrad_ne_inner r z (Metric.ball_subset_closedBall hr) (hz.1 r)).2
      (TauCeti.gradient_eq_zero_iff.2 hz.2)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).diff
      (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
  have hK_fderiv_cont : ContinuousOn (fderiv ℝ U) K := fun z hz ↦
    ((contDiffAt_collinearPotential q x p 1 (hK_sub_dom hz)).continuousAt_fderiv
      one_ne_zero).continuousWithinAt
  have hcrit_fin : crit.Finite := by
    rw [hcrit_eq_K]
    exact (hMorse.mono hK_sub_dom).finite_setOfPred_fderiv_eq_zero hK_compact hK_fderiv_cont
  have hsaddle : ∀ z ∈ crit, IsSaddlePoint U z := fun z hz ↦
    collinearPotential_isSaddlePoint_of_isNondegenerateCriticalPoint hp hz.1
      (TauCeti.hasNondegenerateCriticalPointsOn_iff.1 hMorse hz.1 hz.2)
  let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := patchedCollinearField q x p ε
  have hV_eq_vr : ∀ r, ∀ z ∈ Metric.closedBall (c r) ε, V z = radialBlendField q x p ε r z :=
    fun r z hz ↦ patchedCollinearField_eq_radialBlendField q x hsep hz
  let S_in : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ r : Fin m, Metric.closedBall (c r) ε
  let S_out : Set (EuclideanSpace ℝ (Fin 2)) := (⋃ r : Fin m, Metric.ball (c r) ε)ᶜ
  have hV_eq_grad : ∀ z ∈ S_out, V z = gradient U z := fun z hz ↦
    patchedCollinearField_eq_gradient q x hε_pos hsep (fun r w hw ↦ (herr_bd r w hw).1) hz
  have hV_cont : Continuous V :=
    continuous_patchedCollinearField q x hε_pos hsep (fun r w hw ↦ (herr_bd r w hw).1)
  have hcrit_not_mem_S_in : ∀ z ∈ crit, z ∉ S_in := fun z hz hmem ↦ by
    obtain ⟨r, hr⟩ := Set.mem_iUnion.1 hmem
    exact (hgrad_ne_inner r z hr (hz.1 r)).2 (TauCeti.gradient_eq_zero_iff.2 hz.2)
  have hV_zero_iff : ∀ z, V z = 0 ↔ (∃ r, z = c r) ∨ z ∈ crit := fun z ↦
    patchedCollinearField_eq_zero_iff q x hp hε_pos hsep hq herr_bd hgrad_ne_inner z
  let g : ℂ → ℂ := fun w ↦ complexEquivPlane.symm (V (R • complexEquivPlane w))
  have hg_cont : Continuous g :=
    complexEquivPlane.symm.continuous.comp
      (hV_cont.comp ((continuous_const (y := R)).smul complexEquivPlane.continuous))
  have hg_sphere : ∀ w : Circle, g (w : ℂ) ≠ 0 := fun w h0 ↦ by
    have hV0 : V (R • complexEquivPlane (w : ℂ)) = 0 :=
      complexEquivPlane.symm.injective (h0.trans (map_zero _).symm)
    have hnorm : ‖R • complexEquivPlane (w : ℂ)‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le, complexEquivPlane.norm_map,
        Circle.norm_coe, mul_one]
    rcases (hV_zero_iff _).1 hV0 with ⟨r, hr⟩ | hcrit
    · have hlt : ‖c r‖ < R :=
        mem_ball_zero_iff.1 (hc_in_ball r (Metric.mem_closedBall_self hε_pos.le))
      rw [← hr, hnorm] at hlt; linarith
    · have hlt := mem_ball_zero_iff.1 (hcrit_sub_ball hcrit)
      rw [hnorm] at hlt; linarith
  let u : C(Circle, Circle) :=
    ⟨fun w ↦ ⟨(‖g w‖⁻¹ : ℝ) • g w, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hg_sphere w))])⟩,
     (((continuous_norm.comp (hg_cont.comp continuous_subtype_val)).inv₀
       (fun w ↦ norm_ne_zero_iff.2 (hg_sphere w))).smul
       (hg_cont.comp continuous_subtype_val)).subtype_mk _⟩
  have hu_spec : ∀ w : Circle, (u w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w := fun _ ↦ rfl
  have hu_deg : u.circleDegree = 1 :=
    circleDegree_rescaled_monopole q x hp hR_pos hQ hR_bd hc_in_ball hg_cont (fun _ ↦ rfl)
      hV_eq_grad u hu_spec
  let toC : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦ complexEquivPlane.symm (R⁻¹ • z)
  have htoC_inj : Function.Injective toC := fun z₁ z₂ h ↦
    smul_right_injective _ (inv_ne_zero hR_pos.ne') (complexEquivPlane.symm.injective h)
  have htoC_spec : ∀ z, R • complexEquivPlane (toC z) = z := fun z ↦ by
    dsimp only [toC]
    rw [complexEquivPlane.apply_symm_apply, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
  let critFin : Finset (EuclideanSpace ℝ (Fin 2)) := hcrit_fin.toFinset
  let Z_charge : Finset ℂ := Finset.univ.image fun r ↦ toC (c r)
  let Z_crit : Finset ℂ := critFin.image toC
  let Z : Finset ℂ := Z_charge ∪ Z_crit
  have hZ_disj : Disjoint Z_charge Z_crit := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    rcases Finset.mem_image.1 hw1 with ⟨r, -, rfl⟩
    rcases Finset.mem_image.1 hw2 with ⟨z, hz, hzw⟩
    exact ((hcrit_fin.mem_toFinset).1 hz).1 r (htoC_inj hzw)
  have hZ_spec : ∀ w, w ∈ Z ↔ g w = 0 := fun w ↦ by
    let z : EuclideanSpace ℝ (Fin 2) := R • complexEquivPlane w
    have hw_eq : w = toC z := by
      dsimp only [toC, z]
      rw [smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul, complexEquivPlane.symm_apply_apply]
    have hg0 : g w = 0 ↔ V z = 0 :=
      ⟨fun h ↦ complexEquivPlane.symm.injective (h.trans (map_zero _).symm),
        fun h ↦ by dsimp only [g, z]; rw [h, map_zero]⟩
    rw [hg0, hV_zero_iff z]
    simp only [Z, Finset.mem_union, Z_charge, Z_crit, Finset.mem_image, Finset.mem_univ,
      true_and, critFin, hcrit_fin.mem_toFinset]
    constructor
    · rintro (⟨r, hcr⟩ | ⟨z', hz', hzw⟩)
      · exact Or.inl ⟨r, by rw [← htoC_spec z, ← hw_eq, ← hcr, htoC_spec]⟩
      · exact Or.inr (by rwa [← htoC_spec z, ← hw_eq, ← hzw, htoC_spec])
    · rintro (⟨r, hzr⟩ | hz_crit)
      · exact Or.inl ⟨r, by rw [← hzr, hw_eq]⟩
      · exact Or.inr ⟨z, hz_crit, hw_eq.symm⟩
  have hZ_ball : ∀ w ∈ Z, ‖w‖ < 1 := fun w hw ↦ by
    have hV0 : V (R • complexEquivPlane w) = 0 :=
      complexEquivPlane.symm.injective (((hZ_spec w).1 hw).trans (map_zero _).symm)
    have hnorm_lt : ‖R • complexEquivPlane w‖ < R := by
      rcases (hV_zero_iff _).1 hV0 with ⟨r, hr⟩ | hcrit
      · exact mem_ball_zero_iff.1 (hc_in_ball r (hr ▸ Metric.mem_closedBall_self hε_pos.le))
      · exact mem_ball_zero_iff.1 (hcrit_sub_ball hcrit)
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, complexEquivPlane.norm_map] at hnorm_lt
    nlinarith
  let idx : ℂ → ℤ :=
    PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
      (v := fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x))
      (PoincareHopf.continuous_totalSpaceMk_model hg_cont)
  have hsum_deg : u.circleDegree = ∑ w ∈ Z, idx w :=
    PoincareHopf.circleDegree_eq_sum_vectorFieldIndex hg_cont hZ_spec hZ_ball u hu_spec
  have hV_grad_compl : ∀ z ∈ S_inᶜ, V z = gradient U z := fun z hz ↦
    hV_eq_grad z fun hmem ↦ by
      obtain ⟨r, hr⟩ := Set.mem_iUnion.1 hmem
      exact hz (Set.mem_iUnion.2 ⟨r, Metric.ball_subset_closedBall hr⟩)
  have hidx_charge : ∀ r : Fin m, idx (toC (c r)) = 1 := fun r ↦
    vectorFieldIndex_rescaled_linear q x hp hR_pos hε_pos hq hg_cont (fun _ ↦ rfl) hV_eq_vr r
      ((hZ_spec _).1 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨r, Finset.mem_univ r, rfl⟩)))
  have hidx_crit : ∀ z ∈ crit, idx (toC z) = -1 := fun z hz ↦
    vectorFieldIndex_rescaled_crit q x hp hR_pos hg_cont (fun _ ↦ rfl) hV_grad_compl hz.1
      (hcrit_not_mem_S_in z hz) (TauCeti.hasNondegenerateCriticalPointsOn_iff.1 hMorse hz.1 hz.2)
      ((hZ_spec _).1 (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨z, (hcrit_fin.mem_toFinset).2 hz, rfl⟩)))
  have hsum_charge : (∑ w ∈ Z_charge, idx w) = (m : ℤ) := by
    have hinj : Function.Injective (fun r : Fin m ↦ toC (c r)) := fun r s hrs ↦ by
      by_contra hne; exact hx hne (pt2_inj.mp (htoC_inj hrs)).1
    rw [Finset.sum_image (fun r _ s _ h ↦ hinj h)]
    simp only [hidx_charge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have hsum_crit : (∑ w ∈ Z_crit, idx w) = -(crit.ncard : ℤ) := by
    rw [Finset.sum_image (fun z₁ _ z₂ _ h ↦ htoC_inj h)]
    have hconst : ∀ z ∈ critFin, idx (toC z) = -1 := fun z hz ↦
      hidx_crit z ((hcrit_fin.mem_toFinset).1 hz)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_neg_one,
      Set.ncard_eq_toFinset_card crit hcrit_fin]
  have hcount_int : (1 : ℤ) = (m : ℤ) + -(crit.ncard : ℤ) := by
    calc (1 : ℤ) = u.circleDegree := hu_deg.symm
      _ = ∑ w ∈ Z, idx w := hsum_deg
      _ = (m : ℤ) + -(crit.ncard : ℤ) := by
          rw [Finset.sum_union hZ_disj, hsum_charge, hsum_crit]
  refine ⟨hcrit_fin, hsaddle, ?_⟩
  omega

end MorseCount

end Papers.arxiv_2609_00336
