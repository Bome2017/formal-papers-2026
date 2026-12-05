/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Van Phu Cuong Le, Riccardo
   Molinarolo, "On fractional semilinear wave equations in non-cylindrical domains",
   arXiv:2601.18355, https://arxiv.org/abs/2601.18355, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130729. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import Papers.arxiv_2601_18355.Defs

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain

/-!
# Expanding Space-Time Frustum Geometry, Energy Discrepancy Counterexample, and Non-Vacuity Data

Explicit strictly expanding space-time frustum domains $\Omega_t = B(0, r_0 + \alpha t)$,
counterexample refuting the unshifted non-cylindrical energy inequality in `arXiv:2601.18355v3`
when $W(0) > 0$, and joint intended-domain non-vacuity data with quadratic potential and smooth
compactly supported fields under standard Lean axioms.

## Main declarations

* `expandingFrustumSlice`, `nonempty_expandingFrustumSlice`,
  `isBoundedLipschitzDomain_expandingFrustumSlice`, `expandingFrustumSlice_mono`,
  `volume_expandingFrustumSlice_strictMono`, `toReal_volume_expandingFrustumSlice_strictMono`,
  `isOpen_nonCylindricalDomain_expandingFrustumSlice`,
  `convex_nonCylindricalDomain_expandingFrustumSlice`,
  `isBounded_nonCylindricalDomain_expandingFrustumSlice`,
  `exists_isLipschitzDomainWith_expandingFrustumSlice`.
* `constOnePotential`, `constOnePotential_spec`, `not_exists_unshifted_energy_constOnePotential`,
  `errata_counterexample_unshifted_energy`, `errata_counterexample_unshifted_energy_fin_two`.
* `quadraticPotential`, `contDiff_quadraticPotential`, `quadraticPotential_nonneg`,
  `quadraticPotential_zero`, `gradient_quadraticPotential`, `lipschitz_gradient_quadraticPotential`,
  `exists_nonzero_frustum_initial_and_forcing`, `exists_joint_nonvacuity_expandingFrustum`,
  `exists_joint_nonvacuity_expandingFrustum_fin_two`.

## Source correspondence

`Revision_BoLeMo.tex` (`arXiv:2601.18355v3`):

* `\label{hyp on h}`: `expandingFrustumSlice`, `nonempty_expandingFrustumSlice`,
  `isBoundedLipschitzDomain_expandingFrustumSlice`, `expandingFrustumSlice_mono`,
  `volume_expandingFrustumSlice_strictMono`, `toReal_volume_expandingFrustumSlice_strictMono`,
  `isOpen_nonCylindricalDomain_expandingFrustumSlice`,
  `convex_nonCylindricalDomain_expandingFrustumSlice`,
  `isBounded_nonCylindricalDomain_expandingFrustumSlice`,
  `exists_isLipschitzDomainWith_expandingFrustumSlice`.
* `\label{eq: nabla W}`, `\label{eq:f}`, `\label{eq: u_0 v_0}`, `\label{property of W}`:
  `constOnePotential`, `constOnePotential_spec`, `quadraticPotential`,
  `contDiff_quadraticPotential`, `quadraticPotential_nonneg`, `quadraticPotential_zero`,
  `gradient_quadraticPotential`, `lipschitz_gradient_quadraticPotential`,
  `exists_nonzero_frustum_initial_and_forcing`, `exists_joint_nonvacuity_expandingFrustum`,
  `exists_joint_nonvacuity_expandingFrustum_fin_two`.
* `\label{thm main result}`, `\label{eq: en ineq for u}`:
  `not_exists_unshifted_energy_constOnePotential`, `errata_counterexample_unshifted_energy`,
  `errata_counterexample_unshifted_energy_fin_two`.

## Formalization notes

In `Revision_BoLeMo.tex` (`arXiv:2601.18355v3`, Section 3), hypothesis
`\eqref{eq: nabla W}` assumes only that $W \in C^1(\mathbb{R}^m)$ is non-negative
with Lipschitz gradient, while Remark 2 (`\label{property of W}`) notes that
`\eqref{def eq u weak sol}` is invariant under constant shifts of $W$. However, Definition 4
(`\label{def energy}`) and Theorem 5 (`\label{thm main result}`,
`\eqref{eq: en ineq for u}`) state the energy inequality using the unshifted
potential $W$, and Step 1 of the proof in Section 4 invokes
$\|W(0)\|_{L^1(\Omega_t \setminus \Omega_{t^n_{k-1}})} = 0$. When $W(0) > 0$ on a strictly
expanding domain ($|\Omega_T| > |\Omega_0|$), the unshifted inequality does not hold: on
$\Omega_t = B(0, 1 + t)$ ($T = 1$) with $W \equiv 1$, $u_0 = 0$, $v_0 = 0$, and $f = 0$, all
standing Section 3 hypotheses hold, yet $E(u(1)) \ge |\Omega_1| > |\Omega_0| = E_0$ for every
$(u, u')$ (`errata_counterexample_unshifted_energy`), requiring the Remark 2 normalization
$W(0) = 0$ (or shifting $W$ by $-W(0)$ in the energy functional).
-/

public section
noncomputable section
namespace Papers.arxiv_2601_18355

open Bornology Filter FractionalSobolev Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Strictly Expanding Space-Time Frustum Geometry -/

/-- Spatial slice `Ω(t) = B(0, r₀ + α * t)` of an affine-radius space-time frustum in `ℝ^d`. -/
def expandingFrustumSlice (d : ℕ) (r₀ α t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball 0 (r₀ + α * t)
theorem expandingFrustumSlice_def (d : ℕ) (r₀ α t : ℝ) :
    expandingFrustumSlice d r₀ α t = Metric.ball 0 (r₀ + α * t) := by rfl
@[simp, grind =] theorem mem_expandingFrustumSlice_iff {d : ℕ} {r₀ α t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ expandingFrustumSlice d r₀ α t ↔ ‖x‖ < r₀ + α * t := by
  rw [expandingFrustumSlice_def, mem_ball_zero_iff]
/-- Every slice `expandingFrustumSlice d r₀ α t` (`t ∈ [0, T]`) is nonempty (`0 < r₀`, `0 ≤ α`). -/
theorem nonempty_expandingFrustumSlice {d : ℕ} {T r₀ α : ℝ} (hr₀ : 0 < r₀) (hα : 0 ≤ α) :
    ∀ t ∈ Icc 0 T, (expandingFrustumSlice d r₀ α t).Nonempty := fun t ht ↦
  ⟨0, by rw [mem_expandingFrustumSlice_iff, norm_zero]
         exact add_pos_of_pos_of_nonneg hr₀ (mul_nonneg hα ht.1)⟩
/-- Every slice `expandingFrustumSlice d r₀ α t` (`t ∈ [0, T]`) is a bounded Lipschitz domain in
`ℝ^d` when `1 ≤ d`, `0 < r₀`, and `0 ≤ α`. -/
theorem isBoundedLipschitzDomain_expandingFrustumSlice {d : ℕ} (hd : 1 ≤ d) {T r₀ α : ℝ}
    (hr₀ : 0 < r₀) (hα : 0 ≤ α) :
    ∀ t ∈ Icc 0 T, MeasureTheory.IsBoundedLipschitzDomain (expandingFrustumSlice d r₀ α t) :=
  fun t ht ↦ expandingFrustumSlice_def d r₀ α t ▸
    MeasureTheory.isBoundedLipschitzDomain_ball hd 0
      (add_pos_of_pos_of_nonneg hr₀ (mul_nonneg hα ht.1))
/-- Monotonicity `expandingFrustumSlice d r₀ α t₁ ⊆ expandingFrustumSlice d r₀ α t₂` (`0 ≤ α`). -/
theorem expandingFrustumSlice_mono {d : ℕ} {T r₀ α : ℝ} (hα : 0 ≤ α) :
    ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      expandingFrustumSlice d r₀ α t₁ ⊆ expandingFrustumSlice d r₀ α t₂ :=
  fun _ _ _ ht₁₂ _ _ hx ↦ by
    rw [mem_expandingFrustumSlice_iff] at hx ⊢
    exact hx.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left ht₁₂ hα) r₀)
/-- Strict Lebesgue-volume monotonicity of `expandingFrustumSlice d r₀ α` in dimension `1 ≤ d` for
`0 < r₀`, `0 < α`, and `0 ≤ t₁ < t₂`. -/
theorem volume_expandingFrustumSlice_strictMono {d : ℕ} (hd : 1 ≤ d) {r₀ α : ℝ} (hr₀ : 0 < r₀)
    (hα : 0 < α) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) :
    volume (expandingFrustumSlice d r₀ α t₁) < volume (expandingFrustumSlice d r₀ α t₂) := by
  let R₁ : ℝ := r₀ + α * t₁; let R₂ : ℝ := r₀ + α * t₂
  have hR₁_pos : 0 < R₁ := add_pos_of_pos_of_nonneg hr₀ (mul_nonneg hα.le ht₁)
  have hR₁₂ : R₁ < R₂ := add_lt_add_right (mul_lt_mul_of_pos_left ht₁₂ hα) r₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let mid : ℝ := (R₁ + R₂) / 2; let δ : ℝ := (R₂ - R₁) / 2
  have hmid : mid = (R₁ + R₂) / 2 := rfl; have hδ : δ = (R₂ - R₁) / 2 := rfl
  have hmid_pos : 0 < mid := by linarith
  have hδ_pos : 0 < δ := by linarith
  let c : EuclideanSpace ℝ (Fin d) := mid • e₀
  have hc_norm : ‖c‖ = mid := by rw [norm_smul, Real.norm_of_nonneg hmid_pos.le, he₀_norm, mul_one]
  have hdisj : Disjoint (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₁) (Metric.ball c δ) :=
    Set.disjoint_left.mpr fun x hx₁ hxB ↦ by
      rw [mem_ball_zero_iff] at hx₁; rw [mem_ball, dist_eq_norm] at hxB
      have htri : ‖c‖ ≤ ‖x‖ + ‖c - x‖ := by
        simpa only [add_sub_cancel] using norm_add_le x (c - x)
      rw [norm_sub_rev, hc_norm] at htri; linarith
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₁ ∪ Metric.ball c δ ⊆
      Metric.ball 0 R₂ := by
    rintro x (hx₁ | hxB)
    · exact ball_subset_ball hR₁₂.le hx₁
    · rw [mem_ball, dist_eq_norm] at hxB; rw [mem_ball_zero_iff]
      have htri : ‖x‖ ≤ ‖x - c‖ + ‖c‖ := by simpa only [sub_add_cancel] using norm_add_le (x - c) c
      rw [hc_norm] at htri; linarith
  rw [expandingFrustumSlice_def, expandingFrustumSlice_def]
  calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₁)
      < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₁) + volume (Metric.ball c δ) :=
        ENNReal.lt_add_right measure_ball_lt_top.ne (measure_ball_pos volume c hδ_pos).ne'
    _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₁ ∪ Metric.ball c δ) :=
        (measure_union hdisj isOpen_ball.measurableSet).symm
    _ ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₂) := measure_mono hsub
/-- Strict real-valued volume monotonicity `(volume (expandingFrustumSlice d r₀ α t₁)).toReal <
(volume (expandingFrustumSlice d r₀ α t₂)).toReal` for `1 ≤ d`, `0 < r₀`, `0 < α`, and
`0 ≤ t₁ < t₂`. -/
theorem toReal_volume_expandingFrustumSlice_strictMono {d : ℕ} (hd : 1 ≤ d) {r₀ α : ℝ}
    (hr₀ : 0 < r₀) (hα : 0 < α) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) :
    (volume (expandingFrustumSlice d r₀ α t₁)).toReal <
      (volume (expandingFrustumSlice d r₀ α t₂)).toReal := by
  have hfin : volume (expandingFrustumSlice d r₀ α t₂) ≠ ⊤ := by
    rw [expandingFrustumSlice_def]; exact measure_ball_lt_top.ne
  have hlt := volume_expandingFrustumSlice_strictMono hd hr₀ hα ht₁ ht₁₂
  exact (ENNReal.toReal_lt_toReal (hlt.trans_le le_top).ne hfin).mpr hlt
/-- Openness of the space-time frustum `nonCylindricalDomain T (expandingFrustumSlice d r₀ α)` in
`WithLp 2 (ℝ × ℝ^d)`. -/
theorem isOpen_nonCylindricalDomain_expandingFrustumSlice (d : ℕ) (T r₀ α : ℝ) :
    IsOpen (nonCylindricalDomain T (expandingFrustumSlice d r₀ α)) := by
  have h_eq : nonCylindricalDomain T (expandingFrustumSlice d r₀ α) =
      ((fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ p.fst) ⁻¹' Ioo 0 T) ∩
        { p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) | ‖p.snd‖ < r₀ + α * p.fst } := by
    ext p; simp only [mem_nonCylindricalDomain_iff, mem_expandingFrustumSlice_iff, mem_inter_iff,
      mem_preimage, mem_ofPred_eq]
  rw [h_eq]
  exact (isOpen_Ioo.preimage (WithLp.continuous_fst 2 ℝ _)).inter
    (isOpen_lt (WithLp.continuous_snd 2 ℝ _).norm
      (continuous_const.add (continuous_const.mul (WithLp.continuous_fst 2 ℝ _))))
/-- Convexity of the space-time frustum `nonCylindricalDomain T (expandingFrustumSlice d r₀ α)` in
`WithLp 2 (ℝ × ℝ^d)`. -/
theorem convex_nonCylindricalDomain_expandingFrustumSlice (d : ℕ) (T r₀ α : ℝ) :
    Convex ℝ (nonCylindricalDomain T (expandingFrustumSlice d r₀ α)) := by
  intro p hp q hq a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa only [zero_smul, one_smul, zero_add] using hq
  rw [mem_nonCylindricalDomain_iff, mem_expandingFrustumSlice_iff] at hp hq ⊢
  refine ⟨convex_Ioo 0 T hp.1 hq.1 ha hb hab, ?_⟩
  change ‖a • p.snd + b • q.snd‖ < r₀ + α * (a * p.fst + b * q.fst)
  calc ‖a • p.snd + b • q.snd‖ ≤ ‖a • p.snd‖ + ‖b • q.snd‖ := norm_add_le _ _
    _ = a * ‖p.snd‖ + b * ‖q.snd‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg hb]
    _ < a * (r₀ + α * p.fst) + b * (r₀ + α * q.fst) :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2 ha_pos)
          (mul_le_mul_of_nonneg_left hq.2.le hb)
    _ = (a + b) * r₀ + α * (a * p.fst + b * q.fst) := by ring
    _ = r₀ + α * (a * p.fst + b * q.fst) := by rw [hab, one_mul]
/-- Boundedness of the space-time frustum `nonCylindricalDomain T (expandingFrustumSlice d r₀ α)`.
-/
theorem isBounded_nonCylindricalDomain_expandingFrustumSlice (d : ℕ) (T r₀ α : ℝ) :
    IsBounded (nonCylindricalDomain T (expandingFrustumSlice d r₀ α)) := by
  set B : ℝ := |T| + (|r₀| + |α| * |T|) + 1 with hB_def
  refine (isBounded_ball (x := (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (r := B)).subset
    fun p hp ↦ ?_
  rw [mem_nonCylindricalDomain_iff, mem_expandingFrustumSlice_iff] at hp
  have hfst : |p.fst| ≤ |T| := by
    rw [abs_of_pos hp.1.1]; exact hp.1.2.le.trans (le_abs_self T)
  have hsnd : ‖p.snd‖ ≤ |r₀| + |α| * |T| := by
    have h1 : r₀ + α * p.fst ≤ |r₀| + |α| * |p.fst| := by
      have habs : α * p.fst ≤ |α * p.fst| := le_abs_self _
      rw [abs_mul] at habs; linarith [le_abs_self r₀]
    exact hp.2.le.trans (h1.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hfst (abs_nonneg α)) |r₀|))
  rw [mem_ball_zero_iff]
  have hB_pos : 0 < B := by rw [hB_def]; positivity
  refine (sq_lt_sq₀ (norm_nonneg p) hB_pos.le).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, hB_def]
  have hsq1 : |p.fst| ^ 2 ≤ |T| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfst 2
  have hsq2 : ‖p.snd‖ ^ 2 ≤ (|r₀| + |α| * |T|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsnd 2
  nlinarith [abs_nonneg T, abs_nonneg r₀, abs_nonneg α]
/-- Uniform `Set.IsLipschitzDomainWith` regularity of the space-time frustum
`nonCylindricalDomain T (expandingFrustumSlice d r₀ α)` via bounded open convex regularity. -/
theorem exists_isLipschitzDomainWith_expandingFrustumSlice (d : ℕ) (T r₀ α : ℝ) :
    ∃ L : ℝ≥0, Set.IsLipschitzDomainWith (nonCylindricalDomain T (expandingFrustumSlice d r₀ α))
      L :=
  have hc := convex_nonCylindricalDomain_expandingFrustumSlice d T r₀ α
  hc.exists_isLipschitzDomainWith_of_isBounded
    (isOpen_nonCylindricalDomain_expandingFrustumSlice d T r₀ α)
    (isBounded_nonCylindricalDomain_expandingFrustumSlice d T r₀ α)

/-! ### Section 2: Erratum Counterexample for Unshifted Energy Inequality (`W(0) > 0`) -/

/-- Constant positive potential `W(y) = 1` on `ℝ^m`. -/
def constOnePotential (m : ℕ) : EuclideanSpace ℝ (Fin m) → ℝ := fun _ ↦ 1
theorem constOnePotential_def (m : ℕ) : constOnePotential m = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem constOnePotential_apply (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    constOnePotential m y = 1 := by rfl
@[simp, grind =] theorem gradient_constOnePotential (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    gradient (constOnePotential m) y = 0 := by simp [constOnePotential_def, gradient]
/-- `constOnePotential m` is `C¹`, non-negative, has `1`-Lipschitz (identically zero) gradient, and
satisfies `constOnePotential m 0 = 1`. -/
theorem constOnePotential_spec (m : ℕ) :
    ContDiff ℝ 1 (constOnePotential m) ∧ (∀ y, 0 ≤ constOnePotential m y) ∧
      (∀ x y, ‖gradient (constOnePotential m) x - gradient (constOnePotential m) y‖ ≤
        1 * ‖x - y‖) ∧ constOnePotential m 0 = 1 :=
  ⟨by rw [constOnePotential_def]; exact contDiff_const, fun _ ↦ zero_le_one,
    fun x y ↦ by simp, rfl⟩
/-- On the strictly expanding frustum `Ω(t) = B(0, 1 + t)` (`1 ≤ d`) with `W = constOnePotential m`,
`u₀ = 0`, `v₀ = 0`, and `f = 0`, no pair `(u, u')` satisfies the unshifted energy inequality at
`t = 1`. -/
theorem not_exists_unshifted_energy_constOnePotential {d m : ℕ} (hd : 1 ≤ d) (s : ℝ) :
    ¬ ∃ (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
        (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      nonCylEnergy (expandingFrustumSlice d 1 1) (constOnePotential m) u u' 1 ≤
        nonCylInitialEnergy (s := s) (expandingFrustumSlice d 1 1 0) (constOnePotential m) 0 0 +
          ∫ τ in Ioo (0 : ℝ) 1, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (expandingFrustumSlice d 1 1 τ)
              ((0 : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 volume) τ),
            LpToLpRestrictCLM _ _ ℝ volume 2 (expandingFrustumSlice d 1 1 τ) (u' τ)⟫_ℝ := by
  rintro ⟨u, u', hineq⟩
  set Ω := expandingFrustumSlice d 1 1
  have hvol_lt : (volume (Ω 0)).toReal < (volume (Ω 1)).toReal :=
    toReal_volume_expandingFrustumSlice_strictMono hd zero_lt_one zero_lt_one le_rfl zero_lt_one
  have henergy1 : (volume (Ω 1)).toReal ≤ nonCylEnergy Ω (constOnePotential m) u u' 1 := by
    rw [nonCylEnergy_def]
    simp only [constOnePotential_apply, abs_one, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real]
    have h1 : 0 ≤ (1 / 2 : ℝ) * ‖LpToLpRestrictCLM _ _ ℝ volume 2 (Ω 1) (u' 1)‖ ^ 2 := by
      positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * (u 1).fracSeminormSq :=
      mul_nonneg (by positivity) (VecFracSobolev.fracSeminormSq_nonneg (u 1))
    linarith
  have henergy0 : nonCylInitialEnergy (s := s) (Ω 0) (constOnePotential m) 0 0 =
      (volume (Ω 0)).toReal := by
    rw [nonCylInitialEnergy_def]; simp [constOnePotential_apply, Measure.real]
  have hint0 : ∫ τ in Ioo (0 : ℝ) 1, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ)
      ((0 : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 volume) τ),
    LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (u' τ)⟫_ℝ = 0 := by simp
  linarith
/-- Self-contained erratum counterexample on `Ω(t) = B(0, 1 + t)` (`T = 1`, `1 ≤ d`, `1 ≤ m`,
`0 < s`) with `W = constOnePotential m`, `u₀ = 0`, `v₀ = 0`, and `f = 0`: every unshifted domain,
potential, initial, and forcing hypothesis holds, yet no pair `(u, u')` (and hence no weak solution)
satisfies the unshifted energy inequality. -/
theorem errata_counterexample_unshifted_energy {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {s : ℝ}
    (hs : 0 < s) :
    1 ≤ d ∧ 1 ≤ m ∧ 0 < s ∧ (0 : ℝ) < 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (expandingFrustumSlice d 1 1 t).Nonempty) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MeasureTheory.IsBoundedLipschitzDomain
        (expandingFrustumSlice d 1 1 t)) ∧
      (∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 →
        expandingFrustumSlice d 1 1 t₁ ⊆ expandingFrustumSlice d 1 1 t₂) ∧
      (∃ L : ℝ≥0, Set.IsLipschitzDomainWith (nonCylindricalDomain 1 (expandingFrustumSlice d 1 1))
        L) ∧ ContDiff ℝ 1 (constOnePotential m) ∧ (∀ y, 0 ≤ constOnePotential m y) ∧
      (∃ K > 0, ∀ x y, ‖gradient (constOnePotential m) x - gradient (constOnePotential m) y‖ ≤
        K * ‖x - y‖) ∧
      MemLp (0 : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
        ⊤ (volume.restrict (Ioo 0 1)) ∧
      (IsClosed (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) ∧
        (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) ⊆
          nonCylindricalDomain 1 (expandingFrustumSlice d 1 1) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 1), ∀ᵐ x ∂volume,
          WithLp.toLp 2 (t, x) ∉ (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) →
            ((0 : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 volume) t) x = 0) ∧
      (¬ ∃ (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
          (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 volume),
        nonCylEnergy (expandingFrustumSlice d 1 1) (constOnePotential m) u u' 1 ≤
          nonCylInitialEnergy (s := s) (expandingFrustumSlice d 1 1 0) (constOnePotential m) 0 0 +
            ∫ τ in Ioo (0 : ℝ) 1, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (expandingFrustumSlice d 1 1 τ)
                ((0 : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 volume) τ),
              LpToLpRestrictCLM _ _ ℝ volume 2 (expandingFrustumSlice d 1 1 τ) (u' τ)⟫_ℝ) ∧
      (¬ ∃ (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
          (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 volume),
        IsNonCylWeakSolution 1 s (expandingFrustumSlice d 1 1) (constOnePotential m) 0 0 0 u u' ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
          nonCylEnergy (expandingFrustumSlice d 1 1) (constOnePotential m) u u' t ≤
            nonCylInitialEnergy (s := s) (expandingFrustumSlice d 1 1 0) (constOnePotential m) 0 0 +
              ∫ τ in Ioo (0 : ℝ) t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2
                  (expandingFrustumSlice d 1 1 τ) ((0 : ℝ → Lp _ 2 volume) τ),
                LpToLpRestrictCLM _ _ ℝ volume 2 (expandingFrustumSlice d 1 1 τ) (u' τ)⟫_ℝ) := by
  obtain ⟨hW_cd, hW_nn, hW_lip, -⟩ := constOnePotential_spec m
  have hrefute := not_exists_unshifted_energy_constOnePotential (m := m) hd s
  refine ⟨hd, hm, hs, zero_lt_one, nonempty_expandingFrustumSlice zero_lt_one zero_le_one,
    isBoundedLipschitzDomain_expandingFrustumSlice hd zero_lt_one zero_le_one,
    expandingFrustumSlice_mono zero_le_one,
    exists_isLipschitzDomainWith_expandingFrustumSlice d 1 1 1, hW_cd, hW_nn,
    ⟨1, zero_lt_one, hW_lip⟩, MemLp.zero, ⟨isClosed_empty, empty_subset _, .of_forall fun _ ↦ ?_⟩,
    hrefute, fun ⟨u, u', _, hall⟩ ↦ hrefute ⟨u, u', hall 1 ⟨zero_le_one, le_rfl⟩⟩⟩
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2
    (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx _
  exact hx
/-- Parameter-free specialization of `errata_counterexample_unshifted_energy` at `d = 2`, `m = 2`,
and `s = 1 / 2`. -/
theorem errata_counterexample_unshifted_energy_fin_two :
    1 ≤ 2 ∧ 1 ≤ 2 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (expandingFrustumSlice 2 1 1 t).Nonempty) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MeasureTheory.IsBoundedLipschitzDomain
        (expandingFrustumSlice 2 1 1 t)) ∧
      (∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 →
        expandingFrustumSlice 2 1 1 t₁ ⊆ expandingFrustumSlice 2 1 1 t₂) ∧
      (∃ L : ℝ≥0, Set.IsLipschitzDomainWith (nonCylindricalDomain 1 (expandingFrustumSlice 2 1 1))
        L) ∧ ContDiff ℝ 1 (constOnePotential 2) ∧ (∀ y, 0 ≤ constOnePotential 2 y) ∧
      (∃ K > 0, ∀ x y, ‖gradient (constOnePotential 2) x - gradient (constOnePotential 2) y‖ ≤
        K * ‖x - y‖) ∧
      MemLp (0 : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
        ⊤ (volume.restrict (Ioo 0 1)) ∧
      (IsClosed (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) ∧
        (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) ⊆
          nonCylindricalDomain 1 (expandingFrustumSlice 2 1 1) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 1), ∀ᵐ x ∂volume,
          WithLp.toLp 2 (t, x) ∉ (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) →
            ((0 : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 volume) t) x = 0) ∧
      (¬ ∃ (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin 2)) 2 (1 / 2))
          (u' : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 volume),
        nonCylEnergy (expandingFrustumSlice 2 1 1) (constOnePotential 2) u u' 1 ≤
          nonCylInitialEnergy (s := 1 / 2) (expandingFrustumSlice 2 1 1 0) (constOnePotential 2)
            0 0 + ∫ τ in Ioo (0 : ℝ) 1, ⟪LpToLpRestrictCLM _ _ ℝ volume 2
                (expandingFrustumSlice 2 1 1 τ) ((0 : ℝ → Lp _ 2 volume) τ),
              LpToLpRestrictCLM _ _ ℝ volume 2 (expandingFrustumSlice 2 1 1 τ) (u' τ)⟫_ℝ) ∧
      (¬ ∃ (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin 2)) 2 (1 / 2))
          (u' : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 volume),
        IsNonCylWeakSolution 1 (1 / 2) (expandingFrustumSlice 2 1 1) (constOnePotential 2)
            0 0 0 u u' ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          nonCylEnergy (expandingFrustumSlice 2 1 1) (constOnePotential 2) u u' t ≤
            nonCylInitialEnergy (s := 1 / 2) (expandingFrustumSlice 2 1 1 0) (constOnePotential 2)
              0 0 + ∫ τ in Ioo (0 : ℝ) t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2
                  (expandingFrustumSlice 2 1 1 τ) ((0 : ℝ → Lp _ 2 volume) τ),
                LpToLpRestrictCLM _ _ ℝ volume 2 (expandingFrustumSlice 2 1 1 τ) (u' τ)⟫_ℝ) :=
  errata_counterexample_unshifted_energy (by decide) (by decide) (by norm_num)

/-! ### Section 3: Genuine Intended-Domain Non-Vacuity Data -/

/-- Normalized quadratic potential `W(y) = (1 / 2) * ‖y‖ ^ 2` on `ℝ^m`. -/
def quadraticPotential (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) : ℝ := (1 / 2 : ℝ) * ‖y‖ ^ 2
theorem quadraticPotential_def (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    quadraticPotential m y = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by rfl
/-- `quadraticPotential m` is `C¹` on `ℝ^m`. -/
theorem contDiff_quadraticPotential (m : ℕ) : ContDiff ℝ 1 (quadraticPotential m) := by
  have heq : quadraticPotential m = fun y : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 :=
    funext (quadraticPotential_def m)
  rw [heq]; exact contDiff_const.mul (contDiff_norm_sq ℝ)
/-- Non-negativity `0 ≤ quadraticPotential m y` for all `y ∈ ℝ^m`. -/
theorem quadraticPotential_nonneg (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ quadraticPotential m y := by rw [quadraticPotential_def]; positivity
@[simp, grind =] theorem quadraticPotential_zero (m : ℕ) : quadraticPotential m 0 = 0 := by
  simp [quadraticPotential_def]
private lemma hasGradientAt_quadraticPotential (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (quadraticPotential m) y y := by
  have heq : quadraticPotential m = fun z : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
    funext (quadraticPotential_def m)
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  refine ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  ring
@[simp, grind =] theorem gradient_quadraticPotential (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    gradient (quadraticPotential m) y = y :=
  (hasGradientAt_quadraticPotential m y).gradient
/-- `1`-Lipschitz continuity of `gradient (quadraticPotential m)`. -/
theorem lipschitz_gradient_quadraticPotential (m : ℕ) (x y : EuclideanSpace ℝ (Fin m)) :
    ‖gradient (quadraticPotential m) x - gradient (quadraticPotential m) y‖ ≤ 1 * ‖x - y‖ := by
  simp
/-- Smooth compactly supported nontrivial initial and forcing witnesses `(u₀, v₀, f)` on the
expanding frustum `Ω(t) = B(0, 1 + t)` (`T = 1`) for any `d : ℕ`, `1 ≤ m`, and `s : ℝ`. -/
theorem exists_nonzero_frustum_initial_and_forcing {d m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    ∃ (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s
          (expandingFrustumSlice d 1 1 0))
      (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (expandingFrustumSlice d 1 1 0)))
      (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ MemLp f ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        ¬ (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), f t = 0) ∧
        ∃ K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))), IsClosed K ∧
          K ⊆ nonCylindricalDomain 1 (expandingFrustumSlice d 1 1) ∧
          ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ x ∂volume,
            WithLp.toLp 2 (t, x) ∉ K → f t x = 0 := by
  set Ω := expandingFrustumSlice d 1 1
  have hΩ0_open : IsOpen (Ω 0) := by
    rw [show Ω 0 = Metric.ball 0 (1 + 1 * 0) from expandingFrustumSlice_def d 1 1 0]
    exact isOpen_ball
  obtain ⟨u_raw, hu_mem, hu_ne⟩ := VecFracSobolev.exists_nonzero_mem_zeroOutsideSubmodule hm
    hΩ0_open (nonempty_expandingFrustumSlice (T := 1) zero_lt_one zero_le_one 0
      ⟨le_rfl, zero_le_one⟩)
  let u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω 0) :=
    ⟨u_raw, hu_mem⟩
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ hu_ne (congrArg Subtype.val h)
  let v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω 0)) :=
    VecFracSobolev.toL2DomainCLM _ m s (Ω 0) u₀
  have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦ hu₀_ne
    (VecFracSobolev.injective_toL2DomainCLM hΩ0_open.measurableSet (hv0.trans (map_zero _).symm))
  let η : ContDiffBump (1 / 2 : ℝ) :=
    { rIn := 1 / 8, rOut := 1 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hn : ‖e₀‖ = 1 := by simp [e₀]
    rw [h0, norm_zero] at hn; norm_num at hn
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) := fun x ↦ b x • e₀
  have hψ_cont : Continuous ψ := b.continuous.smul continuous_const
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) fun x hx ↦
      ball_subset_closedBall (b.support_eq ▸ Function.mem_support.mpr fun hb0 ↦
        hx (by simp [ψ, hb0]))
  have hψ_memLp : MemLp ψ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hψ_cont.memLp_of_hasCompactSupport hψ_cs
  let g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hψ_memLp.toLp ψ
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hae : ψ =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) := by
      refine hψ_memLp.coeFn_toLp.symm.trans ?_
      change (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) =ᵐ[volume] 0
      rw [hg0]; exact Lp.coeFn_zero _ 2 volume
    have h0_eq : ψ 0 = 0 :=
      Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) isOpen_univ hψ_cont.continuousOn
        continuousOn_const (mem_univ 0)
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    exact he₀_ne (by simpa [ψ, hb0] using h0_eq)
  let f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun t ↦ η t • g
  have hf_cont : Continuous f := η.continuous.smul continuous_const
  have hf_memLp : MemLp f ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine memLp_top_of_bound hf_cont.aestronglyMeasurable ‖g‖ (.of_forall fun t ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg η.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg g) η.le_one
  have hf_not_ae_zero : ¬ (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), f t = 0) := fun hae ↦ by
    have heq_half : f (1 / 2) = 0 :=
      Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hf_cont.continuousOn continuousOn_const
        ⟨by norm_num, by norm_num⟩
    have hη_half : η (1 / 2) = 1 := η.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    change η (1 / 2) • g = 0 at heq_half
    rw [hη_half, one_smul] at heq_half; exact hg_ne heq_half
  let K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
    { p | p.fst ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 4) ∧
        p.snd ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) }
  have hK_closed : IsClosed K :=
    (isClosed_closedBall.preimage (WithLp.continuous_fst 2 ℝ _)).inter
      (isClosed_closedBall.preimage (WithLp.continuous_snd 2 ℝ _))
  have hK_sub : K ⊆ nonCylindricalDomain 1 Ω := fun p ⟨hfst, hsnd⟩ ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hfst
    rw [mem_closedBall_zero_iff] at hsnd
    rw [mem_nonCylindricalDomain_iff, mem_expandingFrustumSlice_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  refine ⟨u₀, v₀, f, hu₀_ne, hv₀_ne, hf_memLp, hf_not_ae_zero, K, hK_closed, hK_sub,
    .of_forall fun t ↦ ?_⟩
  filter_upwards [Lp.coeFn_smul (η t) g, hψ_memLp.coeFn_toLp] with x hsmul hg_ae hnotK
  rw [show f t = η t • g from rfl, hsmul, Pi.smul_apply, hg_ae]
  by_cases ht : t ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 4)
  · have hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
      fun hx_in ↦ hnotK ⟨ht, hx_in⟩
    have hbx : b x = 0 := Function.notMem_support.mp fun hsupp ↦
      hx (ball_subset_closedBall (b.support_eq ▸ hsupp))
    simp [ψ, hbx]
  · have hηt : η t = 0 := Function.notMem_support.mp fun hsupp ↦
      ht (ball_subset_closedBall (η.support_eq ▸ hsupp))
    simp [hηt]
/-- Joint intended-domain non-vacuity on the strictly expanding frustum `Ω(t) = B(0, 1 + t)`
(`T = 1`, `1 ≤ d`, `1 ≤ m`, `0 < s`) with `W = quadraticPotential m`, exhibiting simultaneous
satisfaction of all repaired problem hypotheses (`W(0) = 0`, strict domain expansion, Lipschitz
space-time boundary, Lipschitz gradient) together with nonzero `u₀`, `v₀`, and `f`. -/
theorem exists_joint_nonvacuity_expandingFrustum {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {s : ℝ}
    (hs : 0 < s) :
    ∃ (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s
          (expandingFrustumSlice d 1 1 0))
      (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (expandingFrustumSlice d 1 1 0)))
      (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      (0 : ℝ) < 1 ∧ 0 < s ∧ (∀ t ∈ Icc (0 : ℝ) 1, (expandingFrustumSlice d 1 1 t).Nonempty) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, MeasureTheory.IsBoundedLipschitzDomain
          (expandingFrustumSlice d 1 1 t)) ∧
        (∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 →
          expandingFrustumSlice d 1 1 t₁ ⊆ expandingFrustumSlice d 1 1 t₂) ∧
        (volume (expandingFrustumSlice d 1 1 0)).toReal <
          (volume (expandingFrustumSlice d 1 1 1)).toReal ∧
        (∃ L : ℝ≥0, Set.IsLipschitzDomainWith (nonCylindricalDomain 1 (expandingFrustumSlice d 1 1))
          L) ∧ ContDiff ℝ 1 (quadraticPotential m) ∧ (∀ y, 0 ≤ quadraticPotential m y) ∧
        quadraticPotential m 0 = 0 ∧ (∃ K > 0, ∀ x y,
          ‖gradient (quadraticPotential m) x - gradient (quadraticPotential m) y‖ ≤ K * ‖x - y‖) ∧
        u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ MemLp f ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        ¬ (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), f t = 0) ∧
        ∃ K_supp : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))), IsClosed K_supp ∧
          K_supp ⊆ nonCylindricalDomain 1 (expandingFrustumSlice d 1 1) ∧
          ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ x ∂volume,
            WithLp.toLp 2 (t, x) ∉ K_supp → f t x = 0 := by
  obtain ⟨u₀, v₀, f, hu₀_ne, hv₀_ne, hf_memLp, hf_ne, K_supp, hK_cl, hK_sub, hK_zero⟩ :=
    exists_nonzero_frustum_initial_and_forcing (d := d) hm s
  exact ⟨u₀, v₀, f, zero_lt_one, hs, nonempty_expandingFrustumSlice zero_lt_one zero_le_one,
    isBoundedLipschitzDomain_expandingFrustumSlice hd zero_lt_one zero_le_one,
    expandingFrustumSlice_mono zero_le_one,
    toReal_volume_expandingFrustumSlice_strictMono hd zero_lt_one zero_lt_one le_rfl zero_lt_one,
    exists_isLipschitzDomainWith_expandingFrustumSlice d 1 1 1, contDiff_quadraticPotential m,
    quadraticPotential_nonneg m, quadraticPotential_zero m,
    ⟨1, zero_lt_one, lipschitz_gradient_quadraticPotential m⟩,
    hu₀_ne, hv₀_ne, hf_memLp, hf_ne, K_supp, hK_cl, hK_sub, hK_zero⟩
/-- Parameter-free joint intended-domain non-vacuity witness at `d = 2`, `m = 2`, and `s = 1 / 2`.
-/
theorem exists_joint_nonvacuity_expandingFrustum_fin_two :
    ∃ (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin 2)) 2 (1 / 2)
          (expandingFrustumSlice 2 1 1 0))
      (v₀ : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (expandingFrustumSlice 2 1 1 0)))
      (f : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (expandingFrustumSlice 2 1 1 t).Nonempty) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, MeasureTheory.IsBoundedLipschitzDomain
          (expandingFrustumSlice 2 1 1 t)) ∧
        (∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 →
          expandingFrustumSlice 2 1 1 t₁ ⊆ expandingFrustumSlice 2 1 1 t₂) ∧
        (volume (expandingFrustumSlice 2 1 1 0)).toReal <
          (volume (expandingFrustumSlice 2 1 1 1)).toReal ∧
        (∃ L : ℝ≥0, Set.IsLipschitzDomainWith (nonCylindricalDomain 1 (expandingFrustumSlice 2 1 1))
          L) ∧ ContDiff ℝ 1 (quadraticPotential 2) ∧ (∀ y, 0 ≤ quadraticPotential 2 y) ∧
        quadraticPotential 2 0 = 0 ∧ (∃ K > 0, ∀ x y,
          ‖gradient (quadraticPotential 2) x - gradient (quadraticPotential 2) y‖ ≤ K * ‖x - y‖) ∧
        u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ MemLp f ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        ¬ (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), f t = 0) ∧
        ∃ K_supp : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))), IsClosed K_supp ∧
          K_supp ⊆ nonCylindricalDomain 1 (expandingFrustumSlice 2 1 1) ∧
          ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ x ∂volume,
            WithLp.toLp 2 (t, x) ∉ K_supp → f t x = 0 :=
  exists_joint_nonvacuity_expandingFrustum (by decide) (by decide) (by norm_num)

end Papers.arxiv_2601_18355
