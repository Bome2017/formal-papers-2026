module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.CircleBlowUp

/-!
# Normalized Circle Blow-Up Conjugacy, Fiber Correspondence, and Odd-Period Exclusion

This module establishes, in Lean with standard axioms, the topological conjugacy from the
Hubbard–Sparrow circle blow-up covering `blowUpCircleMap f c` of a topologically expansive
decreasing Lorenz map $f$ to the negative-doubling circle endomorphism $m_{-2}$, together with its
full-case and nonfull-case interval consequences and exclusion of odd $m_{-2}$-periods of the
kneading addresses:
- existence and uniqueness of the orientation-preserving circle homeomorphism normalizing any
  chosen fixed point $x_0$ of `blowUpCircleMap f c` to $0$ and conjugating `blowUpCircleMap f c` to
  `mNegTwo`;
- the outer-endpoint normalized conjugacy `blowUpConj f c` at $x_0 = 0$ and its $[0, 1]$-normalized
  strictly increasing lift `blowUpConjLift f c : ℝ → ℝ` satisfying $\Phi(0) = 0$, $\Phi(1) = 1$,
  $\Phi(x + 1) = \Phi(x) + 1$, and $\Phi(\widetilde{F}(x)) = 1 - 2\Phi(x)$;
- in the full case $(k_-(f), k_+(f)) = (\ell_0, r_0)$, identification of $\Phi$ on $[0, 1]$ with
  $\pi_{-2} \circ \tau_f(\cdot\pm)$ and topological conjugacy to `negDoublingMap` off $c$;
- in the nonfull case $(k_-(f), k_+(f)) \ne (\ell_0, r_0)$, identification of the rescaled fiber
  endpoints $\Phi(e_-(x) / L) = \pi_{-2}(\tau_f(x-))$ and $\Phi(e_+(x) / L) = \pi_{-2}(\tau_f(x+))$
  (in particular $\Phi(e_-(c) / L) = A$ and $\Phi(e_+(c) / L) = B$), first-entry depth $k$ of the
  interior of the level-$k$ inserted fiber into $(A, B)$, forward invariance of the complement of
  fiber interiors, bijection from `precriticalSet f c` onto `maximalCollapsedIntervals`, and exact
  fiber equivalence between `blowUpUnitCollapse f c` and `cantorMooreQuotient k_- k_+ ∘ Φ`;
- non-periodicity of $[k_-]$ and $[k_+]$ under odd iterates of `mNegTwo`.

## Main declarations

* `IsExpansiveDecreasingLorenzMap.existsUnique_orientationPreserving_conj_blowUpCircleMap`:
  existence and uniqueness of the orientation-preserving circle conjugacy to `mNegTwo` normalized
  at any fixed point $x_0$ of `blowUpCircleMap f c`.
* `Papers.arxiv_2610_03327.blowUpConj`, `blowUpConjLift`: the normalized circle conjugacy at
  $x_0 = 0$ and its $[0, 1]$-normalized lift $\Phi : \mathbb{R} \to \mathbb{R}$.
* `Papers.arxiv_2610_03327.IsExpansiveDecreasingLorenzMap.blowUpConjLift_eq_piNegTwo_of_eq_full`,
  `IsExpansiveDecreasingLorenzMap.blowUpConjLift_apply_eq_negDoublingMap_of_eq_full`: full-case
  itinerary address formula and interval conjugacy to `negDoublingMap`.
* `Papers.arxiv_2610_03327.IsExpansiveDecreasingLorenzMap.blowUpConjLift_blowUpLeft_self_div`,
  `IsExpansiveDecreasingLorenzMap.blowUpConjLift_blowUpRight_self_div`,
  `IsExpansiveDecreasingLorenzMap.bijOn_image_blowUpConjLift_maximalCollapsedIntervals`,
  `IsExpansiveDecreasingLorenzMap.blowUpUnitCollapse_eq_iff_cantorMooreQuotient_eq`: nonfull-case
  critical endpoint addresses, bijection of inserted fibers onto `maximalCollapsedIntervals`, and
  exact quotient fiber equivalence on $[0, 1]$.
* `Papers.arxiv_2610_03327.IsDecreasingAdmissible.mNegTwo_iterate_circleAddr_ne_of_odd`,
  `IsExpansiveDecreasingLorenzMap.mNegTwo_iterate_circleAddr_ne_of_odd`: exclusion of odd
  `mNegTwo`-periods for the kneading addresses $[k_-]$ and $[k_+]$.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 3.3: `existsUnique_orientationPreserving_conj_blowUpCircleMap`,
    `blowUpConj`, `blowUpConjLift`.
  - Section 3.3 (post-`por2` full and nonfull fiber correspondence, lines 1562–1572):
    `blowUpConjLift_eq_piNegTwo_of_eq_full`, `blowUpConjLift_apply_eq_negDoublingMap_of_eq_full`,
    `blowUpConjLift_blowUpLeft_self_div`, `blowUpConjLift_blowUpRight_self_div`,
    `firstEntry_blowUpConjLift_Ioo_of_mem_precriticalLevel`,
    `bijOn_image_blowUpConjLift_maximalCollapsedIntervals`,
    `blowUpUnitCollapse_eq_iff_cantorMooreQuotient_eq`.
  - Section 3.3:
    `IsDecreasingAdmissible.mNegTwo_iterate_circleAddr_ne_of_odd`,
    `IsExpansiveDecreasingLorenzMap.mNegTwo_iterate_circleAddr_ne_of_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. Fixed-point normalized circle conjugacy and `[0, 1]`-normalized lift -/

/-- For each fixed point `x₀` of `blowUpCircleMap f c`, there exists a unique
orientation-preserving circle homeomorphism `φ : UnitAddCircle ≃ₜ UnitAddCircle` sending `x₀` to
`0` and conjugating `blowUpCircleMap f c` to `mNegTwo`. -/
theorem IsExpansiveDecreasingLorenzMap.existsUnique_orientationPreserving_conj_blowUpCircleMap
    {f : ℝ → ℝ} {c : ℝ} (hf : IsExpansiveDecreasingLorenzMap f c) {x₀ : UnitAddCircle}
    (hx₀ : blowUpCircleMap f c x₀ = x₀) :
    ∃! φ : UnitAddCircle ≃ₜ UnitAddCircle,
      Dynamics.IsOrientationPreservingCircleHomeo φ ∧ φ x₀ = 0 ∧
        ∀ z : UnitAddCircle, φ (blowUpCircleMap f c z) = mNegTwo (φ z) := by
  obtain ⟨φ₀, ⟨hφ₀_homeo, hφ₀_x₀, hφ₀_conj⟩, hφ₀_uniq⟩ :=
    hf.isOrientationReversingDegNegTwoCovering_blowUpCircleMap
      |>.existsUnique_orientationPreserving_conj_mNegTwo hf.isPositivelyExpansive_blowUpCircleMap
      hx₀
  refine ⟨hφ₀_homeo.toHomeomorph, ⟨?_, ?_, ?_⟩, fun ψ hψ ↦ DFunLike.coe_injective ?_⟩
  · rw [hφ₀_homeo.coe_toHomeomorph]; exact hφ₀_homeo
  · rw [hφ₀_homeo.coe_toHomeomorph]; exact hφ₀_x₀
  · intro z; rw [hφ₀_homeo.coe_toHomeomorph]; exact hφ₀_conj z
  · rw [hφ₀_homeo.coe_toHomeomorph]
    exact hφ₀_uniq ⇑ψ hψ

/-- Outer-endpoint normalized orientation-preserving circle conjugacy
`φ : UnitAddCircle ≃ₜ UnitAddCircle` sending `0` to `0` and conjugating `blowUpCircleMap f c` to
`mNegTwo` (defaulting to `Homeomorph.refl UnitAddCircle` off `IsExpansiveDecreasingLorenzMap`). -/
noncomputable def blowUpConj (f : ℝ → ℝ) (c : ℝ) : UnitAddCircle ≃ₜ UnitAddCircle :=
  @dite _ (IsExpansiveDecreasingLorenzMap f c) (Classical.propDecidable _)
    (fun hf ↦
      (hf.existsUnique_orientationPreserving_conj_blowUpCircleMap
        hf.blowUpCircleMap_zero).exists.choose)
    (fun _ ↦ Homeomorph.refl UnitAddCircle)

theorem blowUpConj_def (f : ℝ → ℝ) (c : ℝ) :
    blowUpConj f c =
      @dite _ (IsExpansiveDecreasingLorenzMap f c) (Classical.propDecidable _)
        (fun hf ↦ (hf.existsUnique_orientationPreserving_conj_blowUpCircleMap
          hf.blowUpCircleMap_zero).exists.choose)
        (fun _ ↦ Homeomorph.refl UnitAddCircle) := rfl

/-- `blowUpConj f c` is an orientation-preserving circle homeomorphism. -/
theorem IsExpansiveDecreasingLorenzMap.isOrientationPreservingCircleHomeo_blowUpConj
    {f : ℝ → ℝ} {c : ℝ} (hf : IsExpansiveDecreasingLorenzMap f c) :
    Dynamics.IsOrientationPreservingCircleHomeo (blowUpConj f c) := by
  classical
  rw [blowUpConj_def]
  split_ifs
  exact (hf.existsUnique_orientationPreserving_conj_blowUpCircleMap
    hf.blowUpCircleMap_zero).exists.choose_spec.1

/-- `[0, 1]`-normalized lift `Φ : ℝ → ℝ` of `blowUpConj f c` satisfying `Φ 0 = 0`, `Φ 1 = 1`,
`Φ (x + 1) = Φ x + 1`, and `Φ (blowUpCircleLift f c x) = 1 - 2 * Φ x` (defaulting to `id` off
`IsExpansiveDecreasingLorenzMap`). -/
noncomputable def blowUpConjLift (f : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  @dite _ (IsExpansiveDecreasingLorenzMap f c) (Classical.propDecidable _)
    (fun hf ↦
      hf.isOrientationPreservingCircleHomeo_blowUpConj.lift x -
        hf.isOrientationPreservingCircleHomeo_blowUpConj.lift 0)
    (fun _ ↦ x)

theorem blowUpConjLift_def (f : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    blowUpConjLift f c x =
      @dite _ (IsExpansiveDecreasingLorenzMap f c) (Classical.propDecidable _)
        (fun hf ↦
          hf.isOrientationPreservingCircleHomeo_blowUpConj.lift x -
            hf.isOrientationPreservingCircleHomeo_blowUpConj.lift 0)
        (fun _ ↦ x) := rfl

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- `blowUpConj f c` fixes `0 : UnitAddCircle`. -/
@[simp]
theorem blowUpConj_zero (hf : IsExpansiveDecreasingLorenzMap f c) :
    blowUpConj f c 0 = 0 := by
  classical
  rw [blowUpConj_def]
  split_ifs
  exact (hf.existsUnique_orientationPreserving_conj_blowUpCircleMap
    hf.blowUpCircleMap_zero).exists.choose_spec.2.1

/-- `blowUpConj f c` conjugates `blowUpCircleMap f c` to `mNegTwo`. -/
@[simp]
theorem blowUpConj_blowUpCircleMap (hf : IsExpansiveDecreasingLorenzMap f c)
    (z : UnitAddCircle) :
    blowUpConj f c (blowUpCircleMap f c z) = mNegTwo (blowUpConj f c z) := by
  classical
  rw [blowUpConj_def]
  split_ifs
  exact (hf.existsUnique_orientationPreserving_conj_blowUpCircleMap
    hf.blowUpCircleMap_zero).exists.choose_spec.2.2 z

/-- Any orientation-preserving circle homeomorphism fixing `0` and conjugating
`blowUpCircleMap f c` to `mNegTwo` coincides with `blowUpConj f c`. -/
theorem eq_blowUpConj_of_conj (hf : IsExpansiveDecreasingLorenzMap f c)
    {ψ : UnitAddCircle → UnitAddCircle} (hψ : Dynamics.IsOrientationPreservingCircleHomeo ψ)
    (hψ0 : ψ 0 = 0) (hconj : ∀ z : UnitAddCircle, ψ (blowUpCircleMap f c z) = mNegTwo (ψ z)) :
    ψ = ⇑(blowUpConj f c) :=
  eq_of_isOrientationPreservingCircleHomeo_conj_mNegTwo hψ
    hf.isOrientationPreservingCircleHomeo_blowUpConj hψ0 hf.blowUpConj_zero hconj
    hf.blowUpConj_blowUpCircleMap

private theorem blowUpConjLift_eq_lift_sub (hf : IsExpansiveDecreasingLorenzMap f c) (x : ℝ) :
    blowUpConjLift f c x =
      hf.isOrientationPreservingCircleHomeo_blowUpConj.lift x -
        hf.isOrientationPreservingCircleHomeo_blowUpConj.lift 0 := by
  classical
  rw [blowUpConjLift_def]
  split_ifs
  rfl

/-- `blowUpConjLift f c` maps `0` to `0`. -/
@[simp]
theorem blowUpConjLift_zero (hf : IsExpansiveDecreasingLorenzMap f c) :
    blowUpConjLift f c 0 = 0 := by
  rw [hf.blowUpConjLift_eq_lift_sub 0, sub_self]

/-- Degree-`1` translation equivariance `Φ (x + 1) = Φ x + 1` of `blowUpConjLift f c`. -/
theorem blowUpConjLift_add_one (hf : IsExpansiveDecreasingLorenzMap f c) (x : ℝ) :
    blowUpConjLift f c (x + 1) = blowUpConjLift f c x + 1 := by
  rw [hf.blowUpConjLift_eq_lift_sub, hf.blowUpConjLift_eq_lift_sub, CircleDeg1Lift.map_add_one]
  ring

/-- `blowUpConjLift f c` maps `1` to `1`. -/
@[simp]
theorem blowUpConjLift_one (hf : IsExpansiveDecreasingLorenzMap f c) :
    blowUpConjLift f c 1 = 1 := by
  simpa [hf.blowUpConjLift_zero] using hf.blowUpConjLift_add_one 0

/-- Integer translation equivariance `Φ (x + k) = Φ x + k` of `blowUpConjLift f c`. -/
theorem blowUpConjLift_add_int (hf : IsExpansiveDecreasingLorenzMap f c) (x : ℝ) (k : ℤ) :
    blowUpConjLift f c (x + k) = blowUpConjLift f c x + (k : ℝ) := by
  rw [hf.blowUpConjLift_eq_lift_sub, hf.blowUpConjLift_eq_lift_sub, CircleDeg1Lift.map_add_int]
  ring

/-- Unit shift down `Φ (x - 1) = Φ x - 1` of `blowUpConjLift f c`. -/
theorem blowUpConjLift_sub_one (hf : IsExpansiveDecreasingLorenzMap f c) (x : ℝ) :
    blowUpConjLift f c (x - 1) = blowUpConjLift f c x - 1 := by
  simpa [sub_eq_add_neg] using hf.blowUpConjLift_add_int x (-1)

/-- `blowUpConjLift f c` is bijective on `ℝ`. -/
theorem bijective_blowUpConjLift (hf : IsExpansiveDecreasingLorenzMap f c) :
    Bijective (blowUpConjLift f c) := by
  set L₀ := hf.isOrientationPreservingCircleHomeo_blowUpConj.lift
  have hbij : Bijective L₀ := hf.isOrientationPreservingCircleHomeo_blowUpConj.bijective_lift
  have heq : blowUpConjLift f c = (fun y ↦ y - L₀ 0) ∘ L₀ :=
    funext fun x ↦ hf.blowUpConjLift_eq_lift_sub x
  rw [heq]
  exact (Equiv.subRight (L₀ 0)).bijective.comp hbij

/-- `blowUpConjLift f c` is strictly increasing on `ℝ`. -/
theorem strictMono_blowUpConjLift (hf : IsExpansiveDecreasingLorenzMap f c) :
    StrictMono (blowUpConjLift f c) := by
  have hmono : Monotone (blowUpConjLift f c) := fun a b hab ↦ by
    rw [hf.blowUpConjLift_eq_lift_sub, hf.blowUpConjLift_eq_lift_sub]
    exact sub_le_sub_right
      (hf.isOrientationPreservingCircleHomeo_blowUpConj.lift.monotone hab) _
  exact hmono.strictMono_of_injective hf.bijective_blowUpConjLift.1

/-- `blowUpConjLift f c` is continuous on `ℝ`. -/
theorem continuous_blowUpConjLift (hf : IsExpansiveDecreasingLorenzMap f c) :
    Continuous (blowUpConjLift f c) := by
  let H : CircleDeg1Lift := ⟨⟨blowUpConjLift f c, hf.strictMono_blowUpConjLift.monotone⟩,
    hf.blowUpConjLift_add_one⟩
  exact H.continuous_iff_surjective.mpr hf.bijective_blowUpConjLift.2

/-- Projection `(blowUpConjLift f c x : UnitAddCircle) = blowUpConj f c (x : UnitAddCircle)`. -/
@[simp]
theorem coe_blowUpConjLift (hf : IsExpansiveDecreasingLorenzMap f c) (x : ℝ) :
    (blowUpConjLift f c x : UnitAddCircle) = blowUpConj f c (x : UnitAddCircle) := by
  set hφ := hf.isOrientationPreservingCircleHomeo_blowUpConj
  rw [hf.blowUpConjLift_eq_lift_sub, AddCircle.coe_sub, ← CircleDeg1Lift.toCircle_coe,
    ← CircleDeg1Lift.toCircle_coe, hφ.toCircle_lift, AddCircle.coe_zero, hf.blowUpConj_zero,
    sub_zero]

/-- Lift semiconjugacy `Φ (blowUpCircleLift f c x) = 1 - 2 * Φ x` for all `x : ℝ`. -/
@[simp]
theorem blowUpConjLift_blowUpCircleLift (hf : IsExpansiveDecreasingLorenzMap f c) (x : ℝ) :
    blowUpConjLift f c (blowUpCircleLift f c x) = 1 - 2 * blowUpConjLift f c x := by
  let g : ℝ → ℝ := fun t ↦ blowUpConjLift f c (blowUpCircleLift f c t) + 2 * blowUpConjLift f c t
  have hg_cont : Continuous g :=
    (hf.continuous_blowUpConjLift.comp hf.isCircleMapLift_blowUpCircleLift.1.1).add
      (continuous_const.mul hf.continuous_blowUpConjLift)
  have hg_coe : ∀ t : ℝ, (g t : UnitAddCircle) = 0 := fun t ↦ by
    dsimp [g]
    have h1 : ((blowUpConjLift f c (blowUpCircleLift f c t) : ℝ) : UnitAddCircle) =
        blowUpConj f c (blowUpCircleMap f c (t : UnitAddCircle)) := by
      rw [hf.coe_blowUpConjLift, blowUpCircleMap_coe]
    have h2 : ((2 * blowUpConjLift f c t : ℝ) : UnitAddCircle) =
        -mNegTwo (blowUpConj f c (t : UnitAddCircle)) := by
      rw [← hf.coe_blowUpConjLift, mNegTwo_coe, ← AddCircle.coe_neg]; congr 1; ring
    rw [h1, h2, hf.blowUpConj_blowUpCircleMap, add_neg_cancel]
  obtain ⟨m, hm⟩ := CircleDeg1Lift.exists_int_of_continuous_of_forall_mem_zmultiples
    (φ := g) hg_cont hg_coe
  have hm0 : (m : ℝ) = 1 := by
    have h0 := hm 0
    dsimp [g] at h0
    rw [hf.blowUpCircleLift_zero, hf.blowUpConjLift_one, hf.blowUpConjLift_zero] at h0
    linarith
  have hx := hm x
  dsimp [g] at hx
  linarith

/-- `blowUpConjLift f c` maps `[0, 1]` onto `[0, 1]`. -/
theorem image_blowUpConjLift_Icc (hf : IsExpansiveDecreasingLorenzMap f c) :
    blowUpConjLift f c '' Icc 0 1 = Icc 0 1 := by
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hf.blowUpConjLift_zero ▸ hf.strictMono_blowUpConjLift.monotone hx.1,
      hf.blowUpConjLift_one ▸ hf.strictMono_blowUpConjLift.monotone hx.2⟩
  · rw [← hf.blowUpConjLift_zero, ← hf.blowUpConjLift_one] at hy
    exact intermediate_value_Icc zero_le_one hf.continuous_blowUpConjLift.continuousOn hy

/-- Membership in `[0, 1]` is preserved and reflected by `blowUpConjLift f c`. -/
theorem blowUpConjLift_mem_Icc_iff (hf : IsExpansiveDecreasingLorenzMap f c) {x : ℝ} :
    blowUpConjLift f c x ∈ Icc 0 1 ↔ x ∈ Icc 0 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · exact hf.strictMono_blowUpConjLift.le_iff_le.mp (hf.blowUpConjLift_zero.symm ▸ h.1)
  · exact hf.strictMono_blowUpConjLift.le_iff_le.mp (hf.blowUpConjLift_one.symm ▸ h.2)
  · exact hf.blowUpConjLift_zero ▸ hf.strictMono_blowUpConjLift.monotone h.1
  · exact hf.blowUpConjLift_one ▸ hf.strictMono_blowUpConjLift.monotone h.2

/-- Uniqueness of `blowUpConjLift f c`: any bijective monotone degree-`1` lift fixing `0` and
conjugating `blowUpCircleLift f c` to `y ↦ 1 - 2 * y` equals `blowUpConjLift f c`. -/
theorem eq_blowUpConjLift_of_semiconj (hf : IsExpansiveDecreasingLorenzMap f c) {Ψ : ℝ → ℝ}
    (hmono : Monotone Ψ) (hbij : Bijective Ψ) (hadd1 : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1)
    (h0 : Ψ 0 = 0) (hsemi : ∀ x : ℝ, Ψ (blowUpCircleLift f c x) = 1 - 2 * Ψ x) :
    Ψ = blowUpConjLift f c := by
  let H : CircleDeg1Lift := ⟨⟨Ψ, hmono⟩, hadd1⟩
  have hH_cont : Continuous Ψ := H.continuous_iff_surjective.mpr hbij.2
  have hH_homeo : Dynamics.IsOrientationPreservingCircleHomeo H.toCircle :=
    H.isOrientationPreservingCircleHomeo_toCircle hbij
  have hH_zero : H.toCircle 0 = 0 := by
    rw [← AddCircle.coe_zero, CircleDeg1Lift.toCircle_coe]
    change (Ψ 0 : UnitAddCircle) = 0
    rw [h0, AddCircle.coe_zero]
  have hH_conj : ∀ z : UnitAddCircle, H.toCircle (blowUpCircleMap f c z) = mNegTwo (H.toCircle z) :=
    fun z ↦ QuotientAddGroup.induction_on z fun x ↦ by
      rw [blowUpCircleMap_coe, CircleDeg1Lift.toCircle_coe, CircleDeg1Lift.toCircle_coe,
        mNegTwo_coe]
      change (Ψ (blowUpCircleLift f c x) : UnitAddCircle) = ((-2 * Ψ x : ℝ) : UnitAddCircle)
      rw [hsemi x, show (1 - 2 * Ψ x : ℝ) = -2 * Ψ x + (1 : ℤ) by push_cast; ring,
        UnitAddCircle.coe_add_int]
  have hcircle_eq : H.toCircle = ⇑(blowUpConj f c) :=
    hf.eq_blowUpConj_of_conj hH_homeo hH_zero hH_conj
  have hdiff_coe : ∀ x : ℝ, ((Ψ x - blowUpConjLift f c x : ℝ) : UnitAddCircle) = 0 := fun x ↦ by
    rw [AddCircle.coe_sub, hf.coe_blowUpConjLift, ← hcircle_eq, CircleDeg1Lift.toCircle_coe]
    exact sub_self _
  obtain ⟨m, hm⟩ := CircleDeg1Lift.exists_int_of_continuous_of_forall_mem_zmultiples
    (φ := fun x ↦ Ψ x - blowUpConjLift f c x)
    (hH_cont.sub hf.continuous_blowUpConjLift) hdiff_coe
  have hm0 : (m : ℝ) = 0 := by
    have := hm 0
    rw [h0, hf.blowUpConjLift_zero, sub_self] at this
    exact this.symm
  ext x
  have hx := hm x
  linarith

/-! ### 2. Full-case conjugacy to `negDoublingMap` -/

/-- In the full case `(kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)`, `blowUpConjLift f c`
agrees on `[0, 1]` with both `piNegTwo (lowerItinerary f c x)` and
`piNegTwo (upperItinerary f c x)`. -/
theorem blowUpConjLift_eq_piNegTwo_of_eq_full (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    blowUpConjLift f c x = piNegTwo (lowerItinerary f c x) ∧
      blowUpConjLift f c x = piNegTwo (upperItinerary f c x) := by
  obtain ⟨H, hbij, h0, hIcc, hsemi⟩ := hf.full_case_itinerary_conj hfull
  have heq : ⇑H = blowUpConjLift f c :=
    hf.eq_blowUpConjLift_of_semiconj H.monotone hbij H.map_add_one h0 hsemi
  simpa [heq] using hIcc x hx

/-- In the full case, `blowUpConjLift f c c = 1 / 2`. -/
theorem blowUpConjLift_self_of_eq_full (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) :
    blowUpConjLift f c c = 1 / 2 := by
  have hkN : kneadingNeg f c = ellZero := congr_arg Prod.fst hfull
  rw [(hf.blowUpConjLift_eq_piNegTwo_of_eq_full hfull hf.isDecreasingLorenzMap.c_mem_Icc).1,
    ← kneadingNeg_def, hkN, piNegTwo_ellZero]

/-- In the full case, `blowUpConjLift f c (limLeft f c) = 0`. -/
theorem blowUpConjLift_limLeft_of_eq_full (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) :
    blowUpConjLift f c (limLeft f c) = 0 := by
  rw [(hf.limLeft_and_limRight_of_eq_full hfull).1, hf.blowUpConjLift_zero]

/-- In the full case, `blowUpConjLift f c (limRight f c) = 1`. -/
theorem blowUpConjLift_limRight_of_eq_full (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) :
    blowUpConjLift f c (limRight f c) = 1 := by
  rw [(hf.limLeft_and_limRight_of_eq_full hfull).2, hf.blowUpConjLift_one]

/-- In the full case, `blowUpConjLift f c` conjugates `f` to `negDoublingMap` at every `x ∈ [0, 1]`
with `x ≠ c`. -/
theorem blowUpConjLift_apply_eq_negDoublingMap_of_eq_full
    (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hxc : x ≠ c) :
    blowUpConjLift f c (f x) = negDoublingMap (blowUpConjLift f c x) := by
  have hsemi := hf.blowUpConjLift_blowUpCircleLift x
  rw [hf.blowUpCircleLift_of_eq_full_mem_Icc hfull hx] at hsemi
  rcases lt_or_gt_of_ne hxc with hlt | hgt
  · rw [ite_eq_left hlt] at hsemi
    have hΦ_lt : blowUpConjLift f c x < 1 / 2 :=
      hf.blowUpConjLift_self_of_eq_full hfull ▸ hf.strictMono_blowUpConjLift hlt
    rw [negDoublingMap_of_lt hΦ_lt, hsemi]
  · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_right hgt.ne', hf.blowUpConjLift_sub_one] at hsemi
    have hΦ_gt : 1 / 2 < blowUpConjLift f c x :=
      hf.blowUpConjLift_self_of_eq_full hfull ▸ hf.strictMono_blowUpConjLift hgt
    rw [negDoublingMap_of_gt hΦ_gt]; linarith

/-! ### 3. Nonfull-case endpoint addresses, inserted fibers, and quotient equivalence -/

/-- In the nonfull case `(kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)`, the critical
addresses satisfy `piNegTwo (kneadingNeg f c) < piNegTwo (kneadingPos f c)`. -/
theorem piNegTwo_kneadingNeg_lt_kneadingPos (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    piNegTwo (kneadingNeg f c) < piNegTwo (kneadingPos f c) := by
  have hadm := hf.isDecreasingAdmissible
  refine lt_of_le_of_ne
    (piNegTwo_mono (altLe_of_altLt (altLt_of_head_one_two hadm.1 hadm.2.1))) fun heq ↦ ?_
  obtain ⟨h1, h2⟩ := hadm.piNegTwo_eq_iff.mp heq
  exact hfull (Prod.ext h1 h2)

private theorem abs_blowUpConjLift_sub_piNegTwo_le (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ Icc 0 1 \ precriticalSet f c →
      |blowUpConjLift f c (blowUpLeft f c x / blowUpLength f c) -
        piNegTwo (itinerary f c x)| ≤ (1 / 2 : ℝ) ^ n
  | 0, x, hx => by
    have hL_pos := hf.blowUpLength_pos
    have hu01 : blowUpLeft f c x / blowUpLength f c ∈ Icc 0 1 :=
      ⟨div_nonneg (hf.blowUpLeft_mem_Icc hx.1).1 hL_pos.le,
        (div_le_one hL_pos).mpr (hf.blowUpLeft_mem_Icc hx.1).2⟩
    have hΦ01 : blowUpConjLift f c (blowUpLeft f c x / blowUpLength f c) ∈ Icc 0 1 :=
      hf.blowUpConjLift_mem_Icc_iff.mpr hu01
    have hπ01 := piNegTwo_mem_Icc (itinerary f c x)
    rw [pow_zero, abs_sub_le_iff]
    exact ⟨by linarith [hΦ01.2, hπ01.1], by linarith [hπ01.2, hΦ01.1]⟩
  | n + 1, x, hx => by
    have hD := hf.isDecreasingLorenzMap
    have hL_pos := hf.blowUpLength_pos
    have hL_ne : blowUpLength f c ≠ 0 := hL_pos.ne'
    have hx_ne : x ≠ c := fun hEq ↦ hx.2 (mem_precriticalSet_iff.mpr
      ⟨0, by rw [hD.precriticalLevel_zero, mem_singleton_iff]; exact hEq⟩)
    have hfx_not : f x ∈ Icc 0 1 \ precriticalSet f c :=
      ⟨hD.mapsTo hx.1, fun hmem ↦ hx.2 <| by
        obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hmem
        exact mem_precriticalSet_iff.mpr ⟨k + 1, hD.mem_precriticalLevel_succ_iff.mpr
          ⟨hx.1, hx_ne, hk⟩⟩⟩
    have ih := hf.abs_blowUpConjLift_sub_piNegTwo_le hfull n hfx_not
    set L := blowUpLength f c
    set γ := blowUpGamma f c
    set u := blowUpLeft f c x / L
    have hu01 : u ∈ Icc 0 1 :=
      ⟨div_nonneg (hf.blowUpLeft_mem_Icc hx.1).1 hL_pos.le,
        (div_le_one hL_pos).mpr (hf.blowUpLeft_mem_Icc hx.1).2⟩
    have hfx_eq := hD.blowUpRight_sub_blowUpLeft_of_notMem hfx_not.2
    have hsemi := hf.blowUpConjLift_blowUpCircleLift u
    have hlift := hf.blowUpCircleLift_of_ne_full_mem_Icc hfull hu01
    dsimp only at hlift
    rcases lt_or_gt_of_ne hx_ne with hxc | hcx
    · have hu_le : u ≤ blowUpLeft f c c / L :=
        div_le_div_of_nonneg_right
          ((hD.blowUpLeft_le_blowUpRight x).trans
            (hf.blowUpRight_lt_blowUpLeft_of_lt hx.1 hD.c_mem_Icc hxc).le) hL_pos.le
      have hcoord := (hD.blowUpExtLeft_coord hfull ⟨hx.1.1, hxc⟩).2
      have hFu : blowUpCircleLift f c u = blowUpLeft f c (f x) / L := by
        rw [hlift, ite_eq_left hu_le]
        dsimp [u]
        have : 1 - γ * (blowUpLeft f c x / L) = (L - γ * blowUpLeft f c x) / L := by
          field_simp
        rw [this, hcoord, hfx_eq]
      rw [hFu] at hsemi
      have hpi := piNegTwo_eq_head_shift (itinerary f c x)
      rw [itinerary_zero_eq_one_iff.mpr hxc, Sym.toReal_one, shift_one_itinerary] at hpi
      have hdiff : blowUpConjLift f c u - piNegTwo (itinerary f c x) =
          -(blowUpConjLift f c (blowUpLeft f c (f x) / L) - piNegTwo (itinerary f c (f x))) / 2 :=
        by linarith
      rw [hdiff, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num, pow_succ]
      linarith
    · have huPos_lt : blowUpRight f c c / L < u :=
        div_lt_div_of_pos_right (hf.blowUpRight_lt_blowUpLeft_of_lt hD.c_mem_Icc hx.1 hcx) hL_pos
      have huNeg_lt : blowUpLeft f c c / L < u :=
        (div_le_div_of_nonneg_right (hD.blowUpLeft_le_blowUpRight c) hL_pos.le).trans_lt huPos_lt
      have hcoord := (hD.blowUpExtRight_coord hfull ⟨hcx, hx.1.2⟩).2
      have hFu : blowUpCircleLift f c u = blowUpLeft f c (f x) / L - 1 := by
        rw [hlift, ite_eq_right (not_le_of_gt huNeg_lt), ite_eq_right (not_le_of_gt huPos_lt)]
        dsimp [u]
        have : γ * (1 - blowUpLeft f c x / L) - 1 = (γ * (L - blowUpLeft f c x)) / L - 1 := by
          field_simp
        rw [this, hcoord, hfx_eq]
      rw [hFu, hf.blowUpConjLift_sub_one] at hsemi
      have hpi := piNegTwo_eq_head_shift (itinerary f c x)
      rw [itinerary_zero_eq_two_iff.mpr hcx.le, Sym.toReal_two, shift_one_itinerary] at hpi
      have hdiff : blowUpConjLift f c u - piNegTwo (itinerary f c x) =
          -(blowUpConjLift f c (blowUpLeft f c (f x) / L) - piNegTwo (itinerary f c (f x))) / 2 :=
        by linarith
      rw [hdiff, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num, pow_succ]
      linarith

/-- In the nonfull case, for every non-precritical point `x ∈ [0, 1] \ precriticalSet f c`,
`blowUpConjLift f c (blowUpLeft f c x / blowUpLength f c) = piNegTwo (itinerary f c x)`. -/
theorem blowUpConjLift_blowUpLeft_div_of_notMem (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {x : ℝ}
    (hx : x ∈ Icc 0 1 \ precriticalSet f c) :
    blowUpConjLift f c (blowUpLeft f c x / blowUpLength f c) = piNegTwo (itinerary f c x) := by
  by_contra hne
  have hpos : 0 < |blowUpConjLift f c (blowUpLeft f c x / blowUpLength f c) -
      piNegTwo (itinerary f c x)| := abs_sub_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  exact hn.not_ge (hf.abs_blowUpConjLift_sub_piNegTwo_le hfull n hx)

/-- In the nonfull case, for every `x ∈ [0, 1]`, the rescaled left fiber coordinate satisfies
`blowUpConjLift f c (blowUpLeft f c x / blowUpLength f c) = piNegTwo (lowerItinerary f c x)`. -/
theorem blowUpConjLift_blowUpLeft_div (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    blowUpConjLift f c (blowUpLeft f c x / blowUpLength f c) =
      piNegTwo (lowerItinerary f c x) := by
  have hD := hf.isDecreasingLorenzMap
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · rw [hD.blowUpLeft_zero, zero_div, hf.blowUpConjLift_zero, hD.lowerItinerary_zero,
      piNegTwo_eZero]
  · by_contra hne
    set a := blowUpConjLift f c (blowUpLeft f c x / blowUpLength f c)
    set b := piNegTwo (lowerItinerary f c x)
    let ε := |a - b| / 2
    have hε : 0 < ε := half_pos (abs_sub_pos.mpr hne)
    have ht1 : Tendsto (fun y ↦ blowUpConjLift f c (blowUpLeft f c y / blowUpLength f c))
        (𝓝[<] x) (𝓝 a) :=
      ((hf.continuous_blowUpConjLift.comp (continuous_id.div_const _)).tendsto _).comp
        (hf.tendsto_blowUpLeft_nhdsLT ⟨hx_pos, hx.2⟩)
    have ht2 : Tendsto (fun y ↦ piNegTwo (itinerary f c y)) (𝓝[<] x) (𝓝 b) :=
      (continuous_piNegTwo.tendsto _).comp (hD.tendsto_itinerary_nhdsLT ⟨hx_pos, hx.2⟩)
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx_pos).mp
      (Filter.inter_mem (ht1 (Metric.ball_mem_nhds a hε)) (ht2 (Metric.ball_mem_nhds b hε)))
    obtain ⟨y, hyIoo, hy_not⟩ := hD.nonempty_Ioo_sdiff_precriticalSet (max_lt hx_pos hu)
    obtain ⟨hd1, hd2⟩ := hsub ⟨(le_max_right 0 u).trans_lt hyIoo.1, hyIoo.2⟩
    have hy_eq := hf.blowUpConjLift_blowUpLeft_div_of_notMem hfull
      ⟨⟨(le_max_left 0 u).trans hyIoo.1.le, hyIoo.2.le.trans hx.2⟩, hy_not⟩
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hd1
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, ← hy_eq] at hd2
    have htri := abs_sub_le a (blowUpConjLift f c (blowUpLeft f c y / blowUpLength f c)) b
    dsimp [ε] at hd1 hd2
    linarith

/-- In the nonfull case, for every `x ∈ [0, 1]`, the rescaled right fiber coordinate satisfies
`blowUpConjLift f c (blowUpRight f c x / blowUpLength f c) = piNegTwo (upperItinerary f c x)`. -/
theorem blowUpConjLift_blowUpRight_div (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    blowUpConjLift f c (blowUpRight f c x / blowUpLength f c) =
      piNegTwo (upperItinerary f c x) := by
  have hD := hf.isDecreasingLorenzMap
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · rw [hD.blowUpRight_one, div_self hf.blowUpLength_pos.ne', hf.blowUpConjLift_one,
      hD.upperItinerary_one, piNegTwo_eOne]
  · by_contra hne
    set a := blowUpConjLift f c (blowUpRight f c x / blowUpLength f c)
    set b := piNegTwo (upperItinerary f c x)
    let ε := |a - b| / 2
    have hε : 0 < ε := half_pos (abs_sub_pos.mpr hne)
    have ht1 : Tendsto (fun y ↦ blowUpConjLift f c (blowUpRight f c y / blowUpLength f c))
        (𝓝[>] x) (𝓝 a) :=
      ((hf.continuous_blowUpConjLift.comp (continuous_id.div_const _)).tendsto _).comp
        (hf.tendsto_blowUpRight_nhdsGT ⟨hx.1, hx_lt⟩)
    have ht2 : Tendsto (fun y ↦ piNegTwo (itinerary f c y)) (𝓝[>] x) (𝓝 b) :=
      (continuous_piNegTwo.tendsto _).comp (hD.tendsto_itinerary_nhdsGT ⟨hx.1, hx_lt⟩)
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hx_lt).mp
      (Filter.inter_mem (ht1 (Metric.ball_mem_nhds a hε)) (ht2 (Metric.ball_mem_nhds b hε)))
    obtain ⟨y, hyIoo, hy_not⟩ := hD.nonempty_Ioo_sdiff_precriticalSet (lt_min hx_lt hu)
    obtain ⟨hd1, hd2⟩ := hsub ⟨hyIoo.1, hyIoo.2.trans_le (min_le_right 1 u)⟩
    have hy_eq : blowUpConjLift f c (blowUpRight f c y / blowUpLength f c) =
        piNegTwo (itinerary f c y) := by
      rw [← hD.blowUpRight_sub_blowUpLeft_of_notMem hy_not]
      exact hf.blowUpConjLift_blowUpLeft_div_of_notMem hfull
        ⟨⟨hx.1.trans hyIoo.1.le, hyIoo.2.le.trans (min_le_left 1 u)⟩, hy_not⟩
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hd1
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, ← hy_eq] at hd2
    have htri := abs_sub_le a (blowUpConjLift f c (blowUpRight f c y / blowUpLength f c)) b
    dsimp [ε] at hd1 hd2
    linarith

/-- In the nonfull case, the left critical endpoint maps to `piNegTwo (kneadingNeg f c)`. -/
theorem blowUpConjLift_blowUpLeft_self_div (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    blowUpConjLift f c (blowUpLeft f c c / blowUpLength f c) = piNegTwo (kneadingNeg f c) :=
  hf.blowUpConjLift_blowUpLeft_div hfull hf.isDecreasingLorenzMap.c_mem_Icc

/-- In the nonfull case, the right critical endpoint maps to `piNegTwo (kneadingPos f c)`. -/
theorem blowUpConjLift_blowUpRight_self_div (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    blowUpConjLift f c (blowUpRight f c c / blowUpLength f c) = piNegTwo (kneadingPos f c) :=
  hf.blowUpConjLift_blowUpRight_div hfull hf.isDecreasingLorenzMap.c_mem_Icc

/-- In the nonfull case, every point `u ∈ [0, 1]` outside the open precritical fiber interiors has
forward `mNegTwo`-orbit avoiding `circleIoo (piNegTwo (kneadingNeg f c))
(piNegTwo (kneadingPos f c))` for all `n : ℕ`. -/
theorem mNegTwo_iterate_notMem_circleIoo_of_notMem_precritical_Ioo
    (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {u : ℝ} (hu : u ∈ Icc 0 1)
    (hnot : u ∉ ⋃ x ∈ precriticalSet f c,
      Ioo (blowUpLeft f c x / blowUpLength f c) (blowUpRight f c x / blowUpLength f c))
    (n : ℕ) :
    mNegTwo^[n] (blowUpConjLift f c u : UnitAddCircle) ∉
      Dynamics.circleIoo (piNegTwo (kneadingNeg f c)) (piNegTwo (kneadingPos f c)) := by
  have hD := hf.isDecreasingLorenzMap
  have hadm := hf.isDecreasingAdmissible
  set L := blowUpLength f c
  have hL_pos := hf.blowUpLength_pos
  let x := blowUpUnitCollapse f c u
  have hx01 : x ∈ Icc 0 1 := blowUpCollapse_mem_Icc f c (L * u)
  have hLu_mem : L * u ∈ Icc 0 L :=
    ⟨mul_nonneg hL_pos.le hu.1, mul_le_of_le_one_right hL_pos.le hu.2⟩
  have hLu_fib : L * u ∈ Icc (blowUpLeft f c x) (blowUpRight f c x) := by
    rw [← hf.inter_preimage_blowUpCollapse_singleton hx01]; exact ⟨hLu_mem, rfl⟩
  have hu_fib : u ∈ Icc (blowUpLeft f c x / L) (blowUpRight f c x / L) :=
    ⟨(div_le_iff₀ hL_pos).mpr (by linarith [hLu_fib.1]),
      (le_div_iff₀ hL_pos).mpr (by linarith [hLu_fib.2])⟩
  have hend : u = blowUpLeft f c x / L ∨ u = blowUpRight f c x / L := by
    by_cases hxC : x ∈ precriticalSet f c
    · rcases hu_fib.1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      · rcases hu_fib.2.eq_or_lt with h2 | h2
        · exact Or.inr h2
        · exact (hnot (mem_iUnion₂.mpr ⟨x, hxC, ⟨h1, h2⟩⟩)).elim
    · have heq := hD.blowUpRight_sub_blowUpLeft_of_notMem hxC
      exact Or.inl (le_antisymm (hu_fib.2.trans_eq (by rw [heq])) hu_fib.1)
  have hω : ∃ ω ∈ omegaSpace (kneadingNeg f c) (kneadingPos f c),
      blowUpConjLift f c u = piNegTwo ω := by
    rcases hend with hu_eq | hu_eq
    · refine ⟨lowerItinerary f c x, ?_, ?_⟩
      · rw [← hD.kneadingSpace_eq_omegaSpace]; exact hD.lowerItinerary_mem_kneadingSpace hx01
      · rw [hu_eq]; exact hf.blowUpConjLift_blowUpLeft_div hfull hx01
    · refine ⟨upperItinerary f c x, ?_, ?_⟩
      · rw [← hD.kneadingSpace_eq_omegaSpace]; exact hD.upperItinerary_mem_kneadingSpace hx01
      · rw [hu_eq]; exact hf.blowUpConjLift_blowUpRight_div hfull hx01
  obtain ⟨ω, hω_mem, hΦu⟩ := hω
  rw [hΦu, ← circleAddr_def, mNegTwo_iterate_circleAddr]
  exact hadm.circleAddr_notMem_circleIoo_of_mem_omegaSpace
    (mapsTo_shift_omegaSpace _ _ n hω_mem)

private theorem image_blowUpConjLift_Icc_and_Ioo (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (hab : a ≤ b) :
    blowUpConjLift f c '' Icc a b = Icc (blowUpConjLift f c a) (blowUpConjLift f c b) ∧
      blowUpConjLift f c '' Ioo a b = Ioo (blowUpConjLift f c a) (blowUpConjLift f c b) := by
  refine ⟨Subset.antisymm ?_ fun y hy ↦
      intermediate_value_Icc hab hf.continuous_blowUpConjLift.continuousOn hy,
    Subset.antisymm ?_ fun y hy ↦ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨hf.strictMono_blowUpConjLift.monotone hu.1, hf.strictMono_blowUpConjLift.monotone hu.2⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨hf.strictMono_blowUpConjLift hu.1, hf.strictMono_blowUpConjLift hu.2⟩
  · rcases hab.eq_or_lt with rfl | hlt
    · simp at hy
    · exact intermediate_value_Ioo hlt.le hf.continuous_blowUpConjLift.continuousOn hy

private theorem blowUpLeft_div_lt_blowUpRight_div_of_mem_precriticalSet
    (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {x : ℝ}
    (hx : x ∈ precriticalSet f c) :
    0 < blowUpLeft f c x / blowUpLength f c ∧
      blowUpLeft f c x / blowUpLength f c < blowUpRight f c x / blowUpLength f c ∧
      blowUpRight f c x / blowUpLength f c < 1 := by
  have hD := hf.isDecreasingLorenzMap
  have hL_pos := hf.blowUpLength_pos
  have hxIoo := hD.mem_Ioo_of_mem_precriticalSet hx
  obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hx
  have hjump := hD.blowUpRight_sub_blowUpLeft_of_mem_precriticalLevel hfull hk
  have hγ_pos : 0 < (blowUpGamma f c)⁻¹ ^ k := by have := blowUpGamma_pos f c; positivity
  have hleft_pos : 0 < blowUpLeft f c x := by
    have := hf.blowUpRight_lt_blowUpLeft_of_lt ⟨le_rfl, zero_le_one⟩ ⟨hxIoo.1.le, hxIoo.2.le⟩
      hxIoo.1
    linarith [hD.blowUpRight_zero]
  have hright_lt : blowUpRight f c x < blowUpLength f c := by
    have := hf.blowUpRight_lt_blowUpLeft_of_lt ⟨hxIoo.1.le, hxIoo.2.le⟩ ⟨zero_le_one, le_rfl⟩
      hxIoo.2
    linarith [hD.blowUpLeft_one]
  exact ⟨div_pos hleft_pos hL_pos, div_lt_div_of_pos_right (by linarith) hL_pos,
    (div_lt_one hL_pos).mpr hright_lt⟩

private theorem mNegTwo_iterate_endpoints_notMem_circleIoo
    (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {y : ℝ}
    (hy : y ∈ precriticalSet f c) (n : ℕ) :
    mNegTwo^[n] (blowUpConjLift f c (blowUpLeft f c y / blowUpLength f c) : UnitAddCircle) ∉
      Dynamics.circleIoo (piNegTwo (kneadingNeg f c)) (piNegTwo (kneadingPos f c)) ∧
    mNegTwo^[n] (blowUpConjLift f c (blowUpRight f c y / blowUpLength f c) : UnitAddCircle) ∉
      Dynamics.circleIoo (piNegTwo (kneadingNeg f c)) (piNegTwo (kneadingPos f c)) := by
  have hD := hf.isDecreasingLorenzMap
  have hL_pos := hf.blowUpLength_pos
  obtain ⟨h0, hlt, h1⟩ := hf.blowUpLeft_div_lt_blowUpRight_div_of_mem_precriticalSet hfull hy
  refine ⟨hf.mNegTwo_iterate_notMem_circleIoo_of_notMem_precritical_Ioo hfull
      ⟨h0.le, (hlt.trans h1).le⟩ ?_ n,
    hf.mNegTwo_iterate_notMem_circleIoo_of_notMem_precritical_Ioo hfull
      ⟨(h0.trans hlt).le, h1.le⟩ ?_ n⟩
  · intro hmem; obtain ⟨w, hwC, hw⟩ := mem_iUnion₂.mp hmem
    have hy01 := hD.mem_Ioo_of_mem_precriticalSet hy
    have hw01 := hD.mem_Ioo_of_mem_precriticalSet hwC
    rcases lt_trichotomy w y with hwy | rfl | hyw
    · exact hw.2.not_ge (div_le_div_of_nonneg_right
        (hf.blowUpRight_lt_blowUpLeft_of_lt ⟨hw01.1.le, hw01.2.le⟩
          ⟨hy01.1.le, hy01.2.le⟩ hwy).le hL_pos.le)
    · exact hw.1.ne rfl
    · exact hw.1.not_ge (div_le_div_of_nonneg_right
        ((hD.blowUpLeft_le_blowUpRight y).trans
          (hf.blowUpRight_lt_blowUpLeft_of_lt ⟨hy01.1.le, hy01.2.le⟩
            ⟨hw01.1.le, hw01.2.le⟩ hyw).le) hL_pos.le)
  · intro hmem; obtain ⟨w, hwC, hw⟩ := mem_iUnion₂.mp hmem
    have hy01 := hD.mem_Ioo_of_mem_precriticalSet hy
    have hw01 := hD.mem_Ioo_of_mem_precriticalSet hwC
    rcases lt_trichotomy w y with hwy | rfl | hyw
    · exact hw.2.not_ge (div_le_div_of_nonneg_right
        ((hf.blowUpRight_lt_blowUpLeft_of_lt ⟨hw01.1.le, hw01.2.le⟩
          ⟨hy01.1.le, hy01.2.le⟩ hwy).le.trans (hD.blowUpLeft_le_blowUpRight y)) hL_pos.le)
    · exact hw.2.ne rfl
    · exact hw.1.not_ge (div_le_div_of_nonneg_right
        (hf.blowUpRight_lt_blowUpLeft_of_lt ⟨hy01.1.le, hy01.2.le⟩
          ⟨hw01.1.le, hw01.2.le⟩ hyw).le hL_pos.le)

/-- In the nonfull case, for `x ∈ precriticalLevel f c k`, the interior
`Ioo (Φ (blowUpLeft f c x / L)) (Φ (blowUpRight f c x / L))` avoids
`circleIcc (piNegTwo k_-) (piNegTwo k_+)` for `j < k` and enters
`circleIoo (piNegTwo k_-) (piNegTwo k_+)` at time `k`, while both endpoints avoid
`circleIoo (piNegTwo k_-) (piNegTwo k_+)` under all forward iterates of `mNegTwo`. -/
theorem firstEntry_blowUpConjLift_Ioo_of_mem_precriticalLevel
    (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    ∀ {k : ℕ} {x : ℝ}, x ∈ precriticalLevel f c k →
      let L := blowUpLength f c
      let Φ := blowUpConjLift f c
      let A := piNegTwo (kneadingNeg f c)
      let B := piNegTwo (kneadingPos f c)
      (∀ z ∈ Ioo (Φ (blowUpLeft f c x / L)) (Φ (blowUpRight f c x / L)),
        (∀ j < k, mNegTwo^[j] (z : UnitAddCircle) ∉ Dynamics.circleIcc A B) ∧
          mNegTwo^[k] (z : UnitAddCircle) ∈ Dynamics.circleIoo A B) ∧
      (∀ n : ℕ,
        mNegTwo^[n] (Φ (blowUpLeft f c x / L) : UnitAddCircle) ∉ Dynamics.circleIoo A B ∧
          mNegTwo^[n] (Φ (blowUpRight f c x / L) : UnitAddCircle) ∉ Dynamics.circleIoo A B)
  | 0, x, hx => by
    have hD := hf.isDecreasingLorenzMap
    have hxc : x = c := by rwa [hD.precriticalLevel_zero, mem_singleton_iff] at hx
    subst hxc
    refine ⟨fun z hz ↦ ⟨fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, ?_⟩,
      hf.mNegTwo_iterate_endpoints_notMem_circleIoo hfull (mem_precriticalSet_iff.mpr ⟨0, hx⟩)⟩
    rw [hf.blowUpConjLift_blowUpLeft_self_div hfull,
      hf.blowUpConjLift_blowUpRight_self_div hfull] at hz
    exact (Dynamics.mem_circleIoo_iff _ _ _).mpr ⟨z, hz, rfl⟩
  | k + 1, x, hx => by
    have hD := hf.isDecreasingLorenzMap
    have hadm := hf.isDecreasingAdmissible
    have hL_pos := hf.blowUpLength_pos
    have hL_ne : blowUpLength f c ≠ 0 := hL_pos.ne'
    obtain ⟨hx01, hxc, hfx⟩ := hD.mem_precriticalLevel_succ_iff.mp hx
    have hxC : x ∈ precriticalSet f c := mem_precriticalSet_iff.mpr ⟨k + 1, hx⟩
    obtain ⟨hu0, hult, hu1⟩ := hf.blowUpLeft_div_lt_blowUpRight_div_of_mem_precriticalSet hfull hxC
    refine ⟨fun z hz ↦ ?_, hf.mNegTwo_iterate_endpoints_notMem_circleIoo hfull hxC⟩
    set L := blowUpLength f c
    set γ := blowUpGamma f c
    set Φ := blowUpConjLift f c
    set A := piNegTwo (kneadingNeg f c)
    set B := piNegTwo (kneadingPos f c)
    obtain ⟨u, hu, rfl⟩ := (hf.image_blowUpConjLift_Icc_and_Ioo hult.le).2.symm ▸ hz
    have hu01 : u ∈ Icc 0 1 := ⟨hu0.le.trans hu.1.le, hu.2.le.trans hu1.le⟩
    have hΦu_01 : Φ u ∈ Icc 0 1 := hf.blowUpConjLift_mem_Icc_iff.mpr hu01
    have hj0 : (Φ u : UnitAddCircle) ∉ Dynamics.circleIcc A B := by
      rintro ⟨w, hw, hwu⟩
      have hwIoo : w ∈ Ioo 0 1 :=
        ⟨hadm.piNegTwo_kNeg_pos.trans_le hw.1, hw.2.trans_lt hadm.piNegTwo_kPos_lt_one⟩
      have heq_w : Φ u = w := (coe_eq_coe_iff_of_mem_Icc_of_mem_Ioo hΦu_01 hwIoo).mp hwu.symm
      rcases lt_or_gt_of_ne hxc with hlt | hgt
      · have hsep : Φ (blowUpRight f c x / L) < A := by
          dsimp only [A]
          rw [← hf.blowUpConjLift_blowUpLeft_self_div hfull]
          exact hf.strictMono_blowUpConjLift (div_lt_div_of_pos_right
            (hf.blowUpRight_lt_blowUpLeft_of_lt hx01 hD.c_mem_Icc hlt) hL_pos)
        linarith [hz.2, hw.1]
      · have hsep : B < Φ (blowUpLeft f c x / L) := by
          dsimp only [B]
          rw [← hf.blowUpConjLift_blowUpRight_self_div hfull]
          exact hf.strictMono_blowUpConjLift (div_lt_div_of_pos_right
            (hf.blowUpRight_lt_blowUpLeft_of_lt hD.c_mem_Icc hx01 hgt) hL_pos)
        linarith [hz.1, hw.2]
    have hstep : ∃ v ∈ Ioo (blowUpLeft f c (f x) / L) (blowUpRight f c (f x) / L),
        (Φ v : UnitAddCircle) = mNegTwo (Φ u : UnitAddCircle) := by
      have hlift := hf.blowUpCircleLift_of_ne_full_mem_Icc hfull hu01
      dsimp only at hlift
      have hsemi : Φ (blowUpCircleLift f c u) = 1 - 2 * Φ u :=
        hf.blowUpConjLift_blowUpCircleLift u
      have hγ_pos := blowUpGamma_pos f c
      have hLu : L * u ∈ Ioo (blowUpLeft f c x) (blowUpRight f c x) := by
        have h1 := (div_lt_iff₀ hL_pos).mp hu.1
        have h2 := (lt_div_iff₀ hL_pos).mp hu.2
        exact ⟨by linarith, by linarith⟩
      rcases lt_or_gt_of_ne hxc with hlt | hgt
      · obtain ⟨hc1, hc2⟩ := hD.blowUpExtLeft_coord hfull ⟨hx01.1, hlt⟩
        have hu_le : u ≤ blowUpLeft f c c / L := hu.2.le.trans (div_le_div_of_nonneg_right
          (hf.blowUpRight_lt_blowUpLeft_of_lt hx01 hD.c_mem_Icc hlt).le hL_pos.le)
        refine ⟨1 - γ * u, ⟨?_, ?_⟩, ?_⟩
        · rw [show 1 - γ * u = (L - γ * (L * u)) / L by field_simp]
          exact div_lt_div_of_pos_right (by nlinarith [hLu.2]) hL_pos
        · rw [show 1 - γ * u = (L - γ * (L * u)) / L by field_simp]
          exact div_lt_div_of_pos_right (by nlinarith [hLu.1]) hL_pos
        · have hFu : blowUpCircleLift f c u = 1 - γ * u := by rw [hlift, ite_eq_left hu_le]
          rw [← hFu, hsemi, mNegTwo_coe,
            show (1 - 2 * Φ u : ℝ) = -2 * Φ u + (1 : ℤ) by push_cast; ring,
            UnitAddCircle.coe_add_int]
      · obtain ⟨hc1, hc2⟩ := hD.blowUpExtRight_coord hfull ⟨hgt, hx01.2⟩
        have huPos_lt : blowUpRight f c c / L < u := (div_lt_div_of_pos_right
          (hf.blowUpRight_lt_blowUpLeft_of_lt hD.c_mem_Icc hx01 hgt) hL_pos).trans hu.1
        have huNeg_lt : blowUpLeft f c c / L < u :=
          (div_le_div_of_nonneg_right (hD.blowUpLeft_le_blowUpRight c) hL_pos.le).trans_lt huPos_lt
        refine ⟨γ * (1 - u), ⟨?_, ?_⟩, ?_⟩
        · rw [show γ * (1 - u) = (γ * (L - L * u)) / L by field_simp]
          exact div_lt_div_of_pos_right (by nlinarith [hLu.2]) hL_pos
        · rw [show γ * (1 - u) = (γ * (L - L * u)) / L by field_simp]
          exact div_lt_div_of_pos_right (by nlinarith [hLu.1]) hL_pos
        · have hFu : blowUpCircleLift f c u = γ * (1 - u) - 1 := by
            rw [hlift, ite_eq_right (not_le_of_gt huNeg_lt), ite_eq_right (not_le_of_gt huPos_lt)]
          have hsub : Φ (γ * (1 - u) - 1) = Φ (γ * (1 - u)) - 1 :=
            hf.blowUpConjLift_sub_one (γ * (1 - u))
          rw [hFu, hsub] at hsemi
          have hval : Φ (γ * (1 - u)) = 2 - 2 * Φ u := by linarith
          rw [hval, mNegTwo_coe,
            show (2 - 2 * Φ u : ℝ) = -2 * Φ u + (2 : ℤ) by push_cast; ring,
            UnitAddCircle.coe_add_int]
    obtain ⟨v, hv, hΦv_eq⟩ := hstep
    have hΦv_in : Φ v ∈ Ioo (Φ (blowUpLeft f c (f x) / L)) (Φ (blowUpRight f c (f x) / L)) :=
      ⟨hf.strictMono_blowUpConjLift hv.1, hf.strictMono_blowUpConjLift hv.2⟩
    obtain ⟨ih_avoid, ih_hit⟩ :=
      (hf.firstEntry_blowUpConjLift_Ioo_of_mem_precriticalLevel hfull hfx).1 (Φ v) hΦv_in
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · cases j with
      | zero => simpa using hj0
      | succ j =>
        rw [Function.iterate_succ_apply, ← hΦv_eq]
        exact ih_avoid j (Nat.lt_of_succ_lt_succ hj)
    · rw [Function.iterate_succ_apply, ← hΦv_eq]
      exact ih_hit

/-- In the nonfull case, for each `x ∈ precriticalSet f c`, the image
`blowUpConjLift f c '' Icc (blowUpLeft f c x / L) (blowUpRight f c x / L)` is a maximal collapsed
interval of `(kneadingNeg f c, kneadingPos f c)`. -/
theorem image_blowUpConjLift_Icc_mem_maximalCollapsedIntervals
    (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {x : ℝ}
    (hx : x ∈ precriticalSet f c) :
    blowUpConjLift f c '' Icc (blowUpLeft f c x / blowUpLength f c)
        (blowUpRight f c x / blowUpLength f c) ∈
      maximalCollapsedIntervals (kneadingNeg f c) (kneadingPos f c) := by
  obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hx
  obtain ⟨hu0, hult, hu1⟩ := hf.blowUpLeft_div_lt_blowUpRight_div_of_mem_precriticalSet hfull hx
  set L := blowUpLength f c
  set Φ := blowUpConjLift f c
  set A := piNegTwo (kneadingNeg f c)
  set B := piNegTwo (kneadingPos f c)
  set a := Φ (blowUpLeft f c x / L)
  set b := Φ (blowUpRight f c x / L)
  have hab : a < b := hf.strictMono_blowUpConjLift hult
  have ha0 : 0 < a := hf.blowUpConjLift_zero ▸ hf.strictMono_blowUpConjLift hu0
  have hb1 : b < 1 := hf.blowUpConjLift_one ▸ hf.strictMono_blowUpConjLift hu1
  have himg_eq : Φ '' Icc (blowUpLeft f c x / L) (blowUpRight f c x / L) = Icc a b :=
    (hf.image_blowUpConjLift_Icc_and_Ioo hult.le).1
  rw [himg_eq]
  obtain ⟨hint, hend⟩ := hf.firstEntry_blowUpConjLift_Ioo_of_mem_precriticalLevel hfull hk
  let z₀ := (a + b) / 2
  have hz₀ : z₀ ∈ Ioo a b := ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩
  have hz₀_01 : z₀ ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hz₀.1, hz₀.2.trans hb1⟩
  let S : ℕ → Set ℝ := fun n ↦
    {y ∈ Ioo (0 : ℝ) 1 | mNegTwo^[n] (y : UnitAddCircle) ∈ Dynamics.circleIoo A B}
  have hIoo_sub : Ioo a b ⊆ S k := fun y hy ↦
    ⟨⟨ha0.trans hy.1, hy.2.trans hb1⟩, (hint y hy).2⟩
  have hcomp_eq : connectedComponentIn (S k) z₀ = Ioo a b := by
    refine Subset.antisymm (fun y hy ↦ ?_)
      (isPreconnected_Ioo.subset_connectedComponentIn hz₀ hIoo_sub)
    have hyS : y ∈ S k := connectedComponentIn_subset (S k) z₀ hy
    have hz₀_comp : z₀ ∈ connectedComponentIn (S k) z₀ :=
      mem_connectedComponentIn (hIoo_sub hz₀)
    refine ⟨lt_of_not_ge fun hle ↦ (hend k).1 ?_, lt_of_not_ge fun hge ↦ (hend k).2 ?_⟩
    · exact (connectedComponentIn_subset (S k) z₀
        (isPreconnected_connectedComponentIn.Icc_subset hy hz₀_comp ⟨hle, hz₀.1.le⟩)).2
    · exact (connectedComponentIn_subset (S k) z₀
        (isPreconnected_connectedComponentIn.Icc_subset hz₀_comp hy ⟨hz₀.2.le, hge⟩)).2
  have hcol : Icc a b ∈ collapsedIntervals (kneadingNeg f c) (kneadingPos f c) :=
    ⟨k, z₀, hz₀_01, (hint z₀ hz₀).2, by rw [hcomp_eq, closure_Ioo hab.ne]⟩
  refine ⟨hcol, fun K hK hsub ↦ ?_⟩
  obtain ⟨n, x₁, hx₁_01, hx₁_in, rfl⟩ := hK
  let C := connectedComponentIn (S n) x₁
  have hz₀_cl : z₀ ∈ closure C := hsub (Ioo_subset_Icc_self hz₀)
  obtain ⟨w, hw_ab, hwC⟩ := (mem_closure_iff.mp hz₀_cl) (Ioo a b) isOpen_Ioo hz₀
  have hC_sub : C ⊆ Ioo a b := fun y hy ↦ by
    refine ⟨lt_of_not_ge fun hle ↦ (hend n).1 ?_, lt_of_not_ge fun hge ↦ (hend n).2 ?_⟩
    · exact (connectedComponentIn_subset (S n) x₁
        (isPreconnected_connectedComponentIn.Icc_subset hy hwC ⟨hle, hw_ab.1.le⟩)).2
    · exact (connectedComponentIn_subset (S n) x₁
        (isPreconnected_connectedComponentIn.Icc_subset hwC hy ⟨hw_ab.2.le, hge⟩)).2
  exact Subset.antisymm hsub ((closure_mono hC_sub).trans_eq (closure_Ioo hab.ne))

/-- In the nonfull case, `x ↦ blowUpConjLift f c '' Icc (blowUpLeft f c x / L)
(blowUpRight f c x / L)` is a bijection from `precriticalSet f c` onto
`maximalCollapsedIntervals (kneadingNeg f c) (kneadingPos f c)`. -/
theorem bijOn_image_blowUpConjLift_maximalCollapsedIntervals
    (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    BijOn (fun x ↦ blowUpConjLift f c ''
        Icc (blowUpLeft f c x / blowUpLength f c) (blowUpRight f c x / blowUpLength f c))
      (precriticalSet f c) (maximalCollapsedIntervals (kneadingNeg f c) (kneadingPos f c)) := by
  have hD := hf.isDecreasingLorenzMap
  have hadm := hf.isDecreasingAdmissible
  have hAB := hf.piNegTwo_kneadingNeg_lt_kneadingPos hfull
  have hL_pos := hf.blowUpLength_pos
  set L := blowUpLength f c
  set Φ := blowUpConjLift f c
  refine ⟨fun x hx ↦ hf.image_blowUpConjLift_Icc_mem_maximalCollapsedIntervals hfull hx,
    fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun M hM ↦ ?_⟩
  · dsimp only at heq
    by_contra hne
    have hx₁_01 := hD.mem_Ioo_of_mem_precriticalSet hx₁
    have hx₂_01 := hD.mem_Ioo_of_mem_precriticalSet hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep : Φ (blowUpRight f c x₁ / L) < Φ (blowUpLeft f c x₂ / L) :=
        hf.strictMono_blowUpConjLift (div_lt_div_of_pos_right
          (hf.blowUpRight_lt_blowUpLeft_of_lt ⟨hx₁_01.1.le, hx₁_01.2.le⟩
            ⟨hx₂_01.1.le, hx₂_01.2.le⟩ hlt) hL_pos)
      have hmem : Φ (blowUpLeft f c x₂ / L) ∈
          Φ '' Icc (blowUpLeft f c x₂ / L) (blowUpRight f c x₂ / L) :=
        ⟨blowUpLeft f c x₂ / L, ⟨le_rfl, div_le_div_of_nonneg_right
          (hD.blowUpLeft_le_blowUpRight x₂) hL_pos.le⟩, rfl⟩
      rw [← heq, (hf.image_blowUpConjLift_Icc_and_Ioo (div_le_div_of_nonneg_right
        (hD.blowUpLeft_le_blowUpRight x₁) hL_pos.le)).1] at hmem
      exact hsep.not_ge hmem.2
    · have hsep : Φ (blowUpRight f c x₂ / L) < Φ (blowUpLeft f c x₁ / L) :=
        hf.strictMono_blowUpConjLift (div_lt_div_of_pos_right
          (hf.blowUpRight_lt_blowUpLeft_of_lt ⟨hx₂_01.1.le, hx₂_01.2.le⟩
            ⟨hx₁_01.1.le, hx₁_01.2.le⟩ hgt) hL_pos)
      have hmem : Φ (blowUpLeft f c x₁ / L) ∈
          Φ '' Icc (blowUpLeft f c x₁ / L) (blowUpRight f c x₁ / L) :=
        ⟨blowUpLeft f c x₁ / L, ⟨le_rfl, div_le_div_of_nonneg_right
          (hD.blowUpLeft_le_blowUpRight x₁) hL_pos.le⟩, rfl⟩
      rw [heq, (hf.image_blowUpConjLift_Icc_and_Ioo (div_le_div_of_nonneg_right
        (hD.blowUpLeft_le_blowUpRight x₂) hL_pos.le)).1] at hmem
      exact hsep.not_ge hmem.2
  · obtain ⟨n, z₁, hz₁_01, hz₁_in, hMeq⟩ := hM.1
    have hz₁_M : z₁ ∈ M := by
      rw [hMeq]; exact subset_closure (mem_connectedComponentIn ⟨hz₁_01, hz₁_in⟩)
    have hz₁_img : z₁ ∈ Φ '' Icc 0 1 := by
      rw [hf.image_blowUpConjLift_Icc]; exact ⟨hz₁_01.1.le, hz₁_01.2.le⟩
    obtain ⟨u, hu01, rfl⟩ := hz₁_img
    have hu_in : u ∈ ⋃ x ∈ precriticalSet f c, Ioo (blowUpLeft f c x / L) (blowUpRight f c x / L) :=
      by_contra fun hnot ↦
        hf.mNegTwo_iterate_notMem_circleIoo_of_notMem_precritical_Ioo hfull hu01 hnot n hz₁_in
    obtain ⟨x, hxC, hux⟩ := mem_iUnion₂.mp hu_in
    have hMx := hf.image_blowUpConjLift_Icc_mem_maximalCollapsedIntervals hfull hxC
    refine ⟨x, hxC, ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hadm.disjoint_of_mem_maximalCollapsedIntervals hAB hMx hM hne)
      ⟨u, Ioo_subset_Icc_self hux, rfl⟩ hz₁_M

/-- Exact fiber equivalence on `[0, 1]` in the nonfull case: `blowUpUnitCollapse f c` identifies
`u₁, u₂ ∈ [0, 1]` if and only if `cantorMooreQuotient (kneadingNeg f c) (kneadingPos f c)`
identifies `blowUpConjLift f c u₁` and `blowUpConjLift f c u₂`. -/
theorem blowUpUnitCollapse_eq_iff_cantorMooreQuotient_eq
    (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Icc 0 1) (hu₂ : u₂ ∈ Icc 0 1) :
    blowUpUnitCollapse f c u₁ = blowUpUnitCollapse f c u₂ ↔
      cantorMooreQuotient (kneadingNeg f c) (kneadingPos f c) (blowUpConjLift f c u₁) =
        cantorMooreQuotient (kneadingNeg f c) (kneadingPos f c) (blowUpConjLift f c u₂) := by
  have hD := hf.isDecreasingLorenzMap
  have hadm := hf.isDecreasingAdmissible
  have hAB := hf.piNegTwo_kneadingNeg_lt_kneadingPos hfull
  have hL_pos := hf.blowUpLength_pos
  set L := blowUpLength f c
  set Φ := blowUpConjLift f c
  have hΦu₁ : Φ u₁ ∈ Icc 0 1 := hf.blowUpConjLift_mem_Icc_iff.mpr hu₁
  have hΦu₂ : Φ u₂ ∈ Icc 0 1 := hf.blowUpConjLift_mem_Icc_iff.mpr hu₂
  rw [hadm.cantorMooreQuotient_eq_iff hAB hΦu₁ hΦu₂]
  refine ⟨fun hcoll ↦ ?_, ?_⟩
  · let x := blowUpUnitCollapse f c u₁
    have hx01 : x ∈ Icc 0 1 := blowUpCollapse_mem_Icc f c (L * u₁)
    have h₁ : L * u₁ ∈ Icc (blowUpLeft f c x) (blowUpRight f c x) := by
      rw [← hf.inter_preimage_blowUpCollapse_singleton hx01]
      exact ⟨⟨mul_nonneg hL_pos.le hu₁.1, mul_le_of_le_one_right hL_pos.le hu₁.2⟩, rfl⟩
    have h₂ : L * u₂ ∈ Icc (blowUpLeft f c x) (blowUpRight f c x) := by
      rw [← hf.inter_preimage_blowUpCollapse_singleton hx01]
      exact ⟨⟨mul_nonneg hL_pos.le hu₂.1, mul_le_of_le_one_right hL_pos.le hu₂.2⟩, hcoll.symm⟩
    have hu₁_fib : u₁ ∈ Icc (blowUpLeft f c x / L) (blowUpRight f c x / L) :=
      ⟨(div_le_iff₀ hL_pos).mpr (by linarith [h₁.1]),
        (le_div_iff₀ hL_pos).mpr (by linarith [h₁.2])⟩
    have hu₂_fib : u₂ ∈ Icc (blowUpLeft f c x / L) (blowUpRight f c x / L) :=
      ⟨(div_le_iff₀ hL_pos).mpr (by linarith [h₂.1]),
        (le_div_iff₀ hL_pos).mpr (by linarith [h₂.2])⟩
    by_cases hxC : x ∈ precriticalSet f c
    · exact Or.inr ⟨_, hf.image_blowUpConjLift_Icc_mem_maximalCollapsedIntervals hfull hxC,
        ⟨u₁, hu₁_fib, rfl⟩, ⟨u₂, hu₂_fib, rfl⟩⟩
    · have heq := hD.blowUpRight_sub_blowUpLeft_of_notMem hxC
      have hu_eq : u₁ = u₂ := by
        have h1 : u₁ = blowUpLeft f c x / L :=
          le_antisymm (hu₁_fib.2.trans_eq (by rw [heq])) hu₁_fib.1
        have h2 : u₂ = blowUpLeft f c x / L :=
          le_antisymm (hu₂_fib.2.trans_eq (by rw [heq])) hu₂_fib.1
        exact h1.trans h2.symm
      exact Or.inl (congrArg Φ hu_eq)
  · rintro (hΦeq | ⟨M, hM, hm₁, hm₂⟩)
    · rw [hf.strictMono_blowUpConjLift.injective hΦeq]
    · obtain ⟨x, hxC, rfl⟩ :=
        (hf.bijOn_image_blowUpConjLift_maximalCollapsedIntervals hfull).surjOn hM
      have hx01 : x ∈ Icc 0 1 :=
        ⟨(hD.mem_Ioo_of_mem_precriticalSet hxC).1.le, (hD.mem_Ioo_of_mem_precriticalSet hxC).2.le⟩
      obtain ⟨v₁, hv₁, hΦv₁⟩ := hm₁
      obtain ⟨v₂, hv₂, hΦv₂⟩ := hm₂
      have hv₁_eq : v₁ = u₁ := hf.strictMono_blowUpConjLift.injective hΦv₁
      have hv₂_eq : v₂ = u₂ := hf.strictMono_blowUpConjLift.injective hΦv₂
      rw [hv₁_eq] at hv₁
      rw [hv₂_eq] at hv₂
      have hLu₁ : L * u₁ ∈ Icc (blowUpLeft f c x) (blowUpRight f c x) :=
        ⟨by have := (div_le_iff₀ hL_pos).mp hv₁.1; linarith,
          by have := (le_div_iff₀ hL_pos).mp hv₁.2; linarith⟩
      have hLu₂ : L * u₂ ∈ Icc (blowUpLeft f c x) (blowUpRight f c x) :=
        ⟨by have := (div_le_iff₀ hL_pos).mp hv₂.1; linarith,
          by have := (le_div_iff₀ hL_pos).mp hv₂.2; linarith⟩
      rw [blowUpUnitCollapse_apply, blowUpUnitCollapse_apply,
        hf.blowUpCollapse_eq_of_mem_Icc hx01 hLu₁, hf.blowUpCollapse_eq_of_mem_Icc hx01 hLu₂]

end IsExpansiveDecreasingLorenzMap

/-! ### 4. Exclusion of odd `mNegTwo`-periods for the kneading addresses -/

/-- For any decreasing-admissible pair `(kNeg, kPos)` and any odd integer `p : ℕ`, neither
`circleAddr kNeg` nor `circleAddr kPos` is fixed by `mNegTwo^[p]`. -/
theorem IsDecreasingAdmissible.mNegTwo_iterate_circleAddr_ne_of_odd {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) {p : ℕ} (hp : Odd p) :
    mNegTwo^[p] (circleAddr kNeg) ≠ circleAddr kNeg ∧
      mNegTwo^[p] (circleAddr kPos) ≠ circleAddr kPos := by
  rcases eq_or_lt_of_le (piNegTwo_mono (altLe_of_altLt (altLt_of_head_one_two h.1 h.2.1))) with
    heq | hlt
  · obtain ⟨rfl, rfl⟩ := h.piNegTwo_eq_iff.mp heq
    obtain ⟨j, rfl⟩ := hp
    have hhalf : mNegTwo ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
      rw [mNegTwo_coe, show (-2 * (1 / 2) : ℝ) = (0 : ℝ) - (1 : ℤ) by push_cast; ring,
        UnitAddCircle.coe_sub_int, AddCircle.coe_zero]
    have hit : mNegTwo^[2 * j + 1] ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
      rw [Function.iterate_succ_apply, hhalf, Function.IsFixedPt.iterate mNegTwo_zero (2 * j)]
    have hne0 : (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := fun h0 ↦ by
      rw [← AddCircle.coe_zero] at h0
      have := (coe_eq_coe_iff_of_mem_Icc_of_mem_Ioo ⟨le_rfl, zero_le_one⟩
        ⟨by norm_num, by norm_num⟩).mp h0
      norm_num at this
    rw [circleAddr_def, circleAddr_def, piNegTwo_ellZero, piNegTwo_rZero, hit]
    exact ⟨hne0, hne0⟩
  · rw [circleAddr_def, circleAddr_def]
    exact h.not_mNegTwo_odd_endpoint_fix hlt hp

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Neither `[kneadingNeg f c]` nor `[kneadingPos f c]` is periodic under an odd iterate of
`mNegTwo`. -/
theorem mNegTwo_iterate_circleAddr_ne_of_odd (hf : IsExpansiveDecreasingLorenzMap f c) {p : ℕ}
    (hp : Odd p) :
    mNegTwo^[p] (circleAddr (kneadingNeg f c)) ≠ circleAddr (kneadingNeg f c) ∧
      mNegTwo^[p] (circleAddr (kneadingPos f c)) ≠ circleAddr (kneadingPos f c) :=
  hf.isDecreasingAdmissible.mNegTwo_iterate_circleAddr_ne_of_odd hp

/-- `[kneadingNeg f c]` is never fixed by an odd iterate `mNegTwo^[p]`. -/
theorem mNegTwo_iterate_circleAddr_kneadingNeg_ne_of_odd
    (hf : IsExpansiveDecreasingLorenzMap f c) {p : ℕ} (hp : Odd p) :
    mNegTwo^[p] (circleAddr (kneadingNeg f c)) ≠ circleAddr (kneadingNeg f c) :=
  (hf.mNegTwo_iterate_circleAddr_ne_of_odd hp).1

/-- `[kneadingPos f c]` is never fixed by an odd iterate `mNegTwo^[p]`. -/
theorem mNegTwo_iterate_circleAddr_kneadingPos_ne_of_odd
    (hf : IsExpansiveDecreasingLorenzMap f c) {p : ℕ} (hp : Odd p) :
    mNegTwo^[p] (circleAddr (kneadingPos f c)) ≠ circleAddr (kneadingPos f c) :=
  (hf.mNegTwo_iterate_circleAddr_ne_of_odd hp).2

end IsExpansiveDecreasingLorenzMap

end Papers.arxiv_2610_03327
