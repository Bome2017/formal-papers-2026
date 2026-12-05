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

public import Papers.arxiv_2601_18355.FrustumErrata
public import Papers.arxiv_2601_18355.PenaltyMethod
public import Papers.arxiv_2601_18355.TimeDiscretization

/-!
# Main Non-Cylindrical Fractional Wave Existence Theorems and Non-Vacuity Corollaries

Consolidated main existence theorem, shifted-potential energy form, energy-discrepancy summary,
and concrete intended-domain non-vacuity solutions on the strictly expanding frustum for
`arXiv:2601.18355v3`, proved under standard Lean axioms.

## Main declarations

* `exists_nonCylWeakSolution`: main non-cylindrical existence and moving-domain energy inequality
  on expanding bounded Lipschitz domains (`W 0 = 0`), deduced from time discretization (`§4`,
  also proved via the penalty method in `§5`).
* `exists_nonCylWeakSolution_shifted_energy`: existence of weak solutions for `W ∈ C¹` with
  `W 0 ≤ W y` and Lipschitz gradient, satisfying the shifted moving-domain energy inequality for
  `y ↦ W y - W 0` via the penalty method and potential shift invariance (`Remark 2`).
* `errata_summary_constOnePotential`: on the expanding frustum with `W ≡ 1`, `u₀ = 0`, `v₀ = 0`,
  and `f = 0`, a weak solution exists while no pair satisfies the unshifted energy inequality.
* `exists_joint_nonvacuity_expandingFrustum_solution`,
  `exists_joint_nonvacuity_expandingFrustum_fin_two_solution`: concrete non-degenerate existence
  and energy-inequality witnesses on `Ω(t) = B(0, 1 + t)` with quadratic potential and nonzero
  smooth compactly supported initial/forcing data.

## Source correspondence

`Revision_BoLeMo.tex` (`arXiv:2601.18355v3`):

* `\label{thm main result}`, `\label{eq: en ineq for u}`, `\label{property of W}`:
  `exists_nonCylWeakSolution`, `exists_nonCylWeakSolution_shifted_energy`.
* `\label{eq: nabla W}`, `\label{def energy}`, `\label{thm main result}`:
  `errata_summary_constOnePotential`, `exists_joint_nonvacuity_expandingFrustum_solution`,
  `exists_joint_nonvacuity_expandingFrustum_fin_two_solution`.

## Formalization notes

See `README.md` (`## Formalization Notes`): when `W(0) > 0` on a strictly expanding domain, weak
solutions still exist (`exists_nonCylWeakSolution_penalty_of_nonneg`), whereas the unshifted energy
inequality can fail (`errata_counterexample_unshifted_energy`), requiring `W(0) = 0` or the
shifted energy `W(·) - W(0)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_18355

open FractionalSobolev MeasureTheory Set
open scoped InnerProductSpace NNReal

/-! ### Consolidated Main Existence Theorems -/

/-- Main existence theorem for fractional semilinear wave equations in non-cylindrical expanding
bounded Lipschitz domains: for `1 ≤ d, m`, `0 < s, T`, non-decreasing nonempty bounded Lipschitz
slices `Ω t` whose space-time union `nonCylindricalDomain T Ω` is a Lipschitz domain, `C¹`
non-negative potential `W` with `W 0 = 0` and Lipschitz gradient, forcing
`f ∈ L^∞(0, T; L²(ℝ^d))`, and initial data `(u₀, v₀) ∈ H̃^s(Ω₀) × L²(Ω₀)`, there exists a
non-cylindrical weak solution `(u, u')` satisfying the moving-domain energy inequality for every
`t ∈ [0, T]`. -/
theorem exists_nonCylWeakSolution {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {s T : ℝ} (hs : 0 < s)
    (hT : 0 < T) {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_lip : ∀ t ∈ Icc 0 T, MeasureTheory.IsBoundedLipschitzDomain (Ω t))
    (hΩ_ne : ∀ t ∈ Icc 0 T, (Ω t).Nonempty)
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    (hCylLip : ∃ L : ℝ≥0, Set.IsLipschitzDomainWith (nonCylindricalDomain T Ω) L)
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W) (hW_nonneg : ∀ y, 0 ≤ W y)
    (hW_zero : W 0 = 0)
    (hLip_W : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω 0))
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω 0))) :
    ∃ (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
      (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsNonCylWeakSolution T s Ω W f u₀ v₀ u u' ∧
      ∀ t ∈ Icc 0 T,
        nonCylEnergy Ω W u u' t ≤
          nonCylInitialEnergy (Ω 0) W u₀ v₀ +
          ∫ τ in Ioo 0 t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (f τ),
            LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (u' τ)⟫_ℝ := by
  have hΩ_open : ∀ t ∈ Icc 0 T, IsOpen (Ω t) := fun t ht ↦ (hΩ_lip t ht).isOpen
  have hΩT_bdd : Bornology.IsBounded (Ω T) :=
    (MeasureTheory.isBoundedLipschitzDomain_iff.mp (hΩ_lip T ⟨hT.le, le_rfl⟩)).1
  have hCylOpen : IsOpen (nonCylindricalDomain T Ω) := by
    obtain ⟨_, hL⟩ := hCylLip
    exact ((Set.isLipschitzDomainWith_iff _ _).mp hL).1
  exact exists_nonCylWeakSolution_timeDiscretization hd hm hs hT hΩ_open hΩ_ne hΩT_bdd hmono
    hCylOpen hW hW_nonneg hW_zero hLip_W hf u₀ v₀

/-- Shifted-potential non-cylindrical existence and energy inequality: whenever `W ∈ C¹(ℝ^m)`
attains its minimum at `0` (`∀ y, W 0 ≤ W y`) with Lipschitz gradient, there exists a weak
solution `(u, u')` to `IsNonCylWeakSolution T s Ω W f u₀ v₀ u u'` satisfying the moving-domain
energy inequality with respect to the normalized potential `fun y ↦ W y - W 0`. -/
theorem exists_nonCylWeakSolution_shifted_energy {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {s T : ℝ}
    (hs : 0 < s) (hT : 0 < T) {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_lip : ∀ t ∈ Icc 0 T, MeasureTheory.IsBoundedLipschitzDomain (Ω t))
    (hΩT_ne : (Ω T).Nonempty)
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    (hCylLip : ∃ L : ℝ≥0, Set.IsLipschitzDomainWith (nonCylindricalDomain T Ω) L)
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W) (hW_min : ∀ y, W 0 ≤ W y)
    (hLip_W : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω 0))
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω 0))) :
    ∃ (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
      (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsNonCylWeakSolution T s Ω W f u₀ v₀ u u' ∧
      ∀ t ∈ Icc 0 T,
        nonCylEnergy Ω (fun y ↦ W y - W 0) u u' t ≤
          nonCylInitialEnergy (Ω 0) (fun y ↦ W y - W 0) u₀ v₀ +
          ∫ τ in Ioo 0 t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (f τ),
            LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (u' τ)⟫_ℝ := by
  have hΩ_open : ∀ t ∈ Icc 0 T, IsOpen (Ω t) := fun t ht ↦ (hΩ_lip t ht).isOpen
  have hΩT_bdd : Bornology.IsBounded (Ω T) :=
    (MeasureTheory.isBoundedLipschitzDomain_iff.mp (hΩ_lip T ⟨hT.le, le_rfl⟩)).1
  have hCylOpen : IsOpen (nonCylindricalDomain T Ω) := by
    obtain ⟨_, hL⟩ := hCylLip
    exact ((Set.isLipschitzDomainWith_iff _ _).mp hL).1
  let W₀ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ W y - W 0
  have hW₀_eq : W₀ = fun y ↦ W y + (-W 0) := funext fun _ ↦ sub_eq_add_neg _ _
  have hW₀_cd : ContDiff ℝ 1 W₀ := hW.sub contDiff_const
  have hW₀_nn : ∀ y, 0 ≤ W₀ y := fun y ↦ sub_nonneg.mpr (hW_min y)
  have hW₀_zero : W₀ 0 = 0 := sub_self (W 0)
  have hW₀_lip : ∃ K > 0, ∀ x y, ‖gradient W₀ x - gradient W₀ y‖ ≤ K * ‖x - y‖ := by
    simpa only [hW₀_eq, gradient_add_const] using hLip_W
  obtain ⟨u, u', hsol, henergy⟩ := exists_nonCylWeakSolution_penalty hd hm hs hT hΩ_open hΩT_ne
    hΩT_bdd hmono hCylOpen hW₀_cd hW₀_nn hW₀_zero hW₀_lip hf u₀ v₀
  rw [hW₀_eq, isNonCylWeakSolution_add_const_iff] at hsol
  exact ⟨u, u', hsol, henergy⟩

/-! ### Energy Discrepancy Summary and Non-Vacuity Existence Witnesses -/

/-- Existence vs unshifted-energy failure on `expandingFrustumSlice d 1 1` (`T = 1`) with
`W = constOnePotential m` (`W(0) = 1 > 0`), `u₀ = 0`, `v₀ = 0`, and `f = 0`: weak solutions
exist (`exists_nonCylWeakSolution_penalty_of_nonneg`), yet no pair `(u, u')` satisfies the
unshifted energy inequality (`errata_counterexample_unshifted_energy`). -/
theorem errata_summary_constOnePotential {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {s : ℝ}
    (hs : 0 < s) :
    (∃ (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
        (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsNonCylWeakSolution 1 s (expandingFrustumSlice d 1 1) (constOnePotential m) 0 0 0 u u') ∧
    (¬ ∃ (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
        (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      nonCylEnergy (expandingFrustumSlice d 1 1) (constOnePotential m) u u' 1 ≤
        nonCylInitialEnergy (s := s) (expandingFrustumSlice d 1 1 0) (constOnePotential m) 0 0 +
          ∫ τ in Ioo (0 : ℝ) 1, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (expandingFrustumSlice d 1 1 τ)
              ((0 : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 volume) τ),
            LpToLpRestrictCLM _ _ ℝ volume 2 (expandingFrustumSlice d 1 1 τ) (u' τ)⟫_ℝ) := by
  have hΩ_open : ∀ t ∈ Icc (0 : ℝ) 1, IsOpen (expandingFrustumSlice d 1 1 t) := fun t ht ↦
    (isBoundedLipschitzDomain_expandingFrustumSlice hd zero_lt_one zero_le_one t ht).isOpen
  have hΩ1_ne : (expandingFrustumSlice d 1 1 1).Nonempty :=
    nonempty_expandingFrustumSlice zero_lt_one zero_le_one 1 ⟨zero_le_one, le_rfl⟩
  have hΩ1_bdd : Bornology.IsBounded (expandingFrustumSlice d 1 1 1) :=
    (MeasureTheory.isBoundedLipschitzDomain_iff.mp
      (isBoundedLipschitzDomain_expandingFrustumSlice hd zero_lt_one zero_le_one 1
        ⟨zero_le_one, le_rfl⟩)).1
  obtain ⟨hW_cd, hW_nn, hW_lip, -⟩ := constOnePotential_spec m
  obtain ⟨u, u', hsol, -⟩ := exists_nonCylWeakSolution_penalty_of_nonneg hd hm hs zero_lt_one
    hΩ_open hΩ1_ne hΩ1_bdd (expandingFrustumSlice_mono zero_le_one)
    (isOpen_nonCylindricalDomain_expandingFrustumSlice d 1 1 1) hW_cd hW_nn
    ⟨1, zero_lt_one, hW_lip⟩ (MemLp.zero : MemLp (0 : ℝ → _) ⊤ _) 0 0
  exact ⟨⟨u, u', hsol⟩, not_exists_unshifted_energy_constOnePotential (m := m) hd s⟩

/-- Non-degenerate intended-domain existence witness on the strictly expanding frustum
`Ω(t) = B(0, 1 + t)` (`T = 1`, `1 ≤ d, m`, `0 < s`) with `W = quadraticPotential m` (`W(0) = 0`)
and nonzero smooth compactly supported `(u₀, v₀, f)`, exhibiting a weak solution `(u, u')` from
`exists_nonCylWeakSolution` together with the moving-domain energy inequality. -/
theorem exists_joint_nonvacuity_expandingFrustum_solution {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {s : ℝ} (hs : 0 < s) :
    ∃ (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s
          (expandingFrustumSlice d 1 1 0))
      (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (expandingFrustumSlice d 1 1 0)))
      (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
      (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ MemLp f ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        ¬ (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), f t = 0) ∧
        (volume (expandingFrustumSlice d 1 1 0)).toReal <
          (volume (expandingFrustumSlice d 1 1 1)).toReal ∧
        IsNonCylWeakSolution 1 s (expandingFrustumSlice d 1 1) (quadraticPotential m) f u₀ v₀ u
          u' ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          nonCylEnergy (expandingFrustumSlice d 1 1) (quadraticPotential m) u u' t ≤
            nonCylInitialEnergy (expandingFrustumSlice d 1 1 0) (quadraticPotential m) u₀ v₀ +
            ∫ τ in Ioo 0 t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2
                (expandingFrustumSlice d 1 1 τ) (f τ),
              LpToLpRestrictCLM _ _ ℝ volume 2 (expandingFrustumSlice d 1 1 τ) (u' τ)⟫_ℝ := by
  obtain ⟨u₀, v₀, f, -, -, hne, hlip, hmono, hvol, hCylLip, hW_cd, hW_nn, hW_zero, hW_lip,
      hu₀_ne, hv₀_ne, hf_mem, hf_ne, -⟩ :=
    exists_joint_nonvacuity_expandingFrustum hd hm hs
  obtain ⟨u, u', hsol, henergy⟩ := exists_nonCylWeakSolution hd hm hs zero_lt_one hlip hne hmono
    hCylLip hW_cd hW_nn hW_zero hW_lip hf_mem u₀ v₀
  exact ⟨u₀, v₀, f, u, u', hu₀_ne, hv₀_ne, hf_mem, hf_ne, hvol, hsol, henergy⟩

/-- Parameter-free specialization of `exists_joint_nonvacuity_expandingFrustum_solution` at
`d = 2`, `m = 2`, and `s = 1 / 2`. -/
theorem exists_joint_nonvacuity_expandingFrustum_fin_two_solution :
    ∃ (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin 2)) 2 (1 / 2)
          (expandingFrustumSlice 2 1 1 0))
      (v₀ : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (expandingFrustumSlice 2 1 1 0)))
      (f : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin 2)) 2 (1 / 2))
      (u' : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
      u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ MemLp f ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        ¬ (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), f t = 0) ∧
        (volume (expandingFrustumSlice 2 1 1 0)).toReal <
          (volume (expandingFrustumSlice 2 1 1 1)).toReal ∧
        IsNonCylWeakSolution 1 (1 / 2) (expandingFrustumSlice 2 1 1) (quadraticPotential 2) f u₀
          v₀ u u' ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          nonCylEnergy (expandingFrustumSlice 2 1 1) (quadraticPotential 2) u u' t ≤
            nonCylInitialEnergy (expandingFrustumSlice 2 1 1 0) (quadraticPotential 2) u₀ v₀ +
            ∫ τ in Ioo 0 t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2
                (expandingFrustumSlice 2 1 1 τ) (f τ),
              LpToLpRestrictCLM _ _ ℝ volume 2 (expandingFrustumSlice 2 1 1 τ) (u' τ)⟫_ℝ :=
  exists_joint_nonvacuity_expandingFrustum_solution (by decide) (by decide) (by norm_num)

end Papers.arxiv_2601_18355
