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

public import PaperLib.Dynamics.Circle.ExpandingMap
public import PaperLib.Dynamics.Circle.MapLift
public import PaperLib.Dynamics.Topological.Expansivity
public import Papers.arxiv_2610_03327.SymbolicDefs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Circle Covering Realizations and Preimage Nesting Dichotomy

This module develops, in Lean with standard axioms, the circle-covering conjugacy and
preimage-arc nesting machinery for topologically expansive decreasing Lorenz maps:
- continuous orientation-reversing degree-$(-2)$ circle coverings on `UnitAddCircle`, verified on
  $m_{-2}(\theta) = -2\theta \pmod 1$ together with positive expansivity;
- exact count of $3$ fixed points and existence/uniqueness of the normalized orientation-preserving
  conjugacy to $m_{-2}$ for every positively expansive orientation-reversing degree-$(-2)$ circle
  covering;
- preimage arcs of $J_0 = (A, B)$ under iterates of $m_{-2}$ in both circle and $(0, 1)$ interval
  coordinates, and the nesting/disjoint-closure dichotomy for decreasing-admissible pairs.

## Main declarations

* `Papers.arxiv_2610_03327.IsOrientationReversingDegNegTwoCovering`: continuous
  orientation-reversing circle coverings of degree $-2$, instantiated on `mNegTwo`.
* `Papers.arxiv_2610_03327.IsOrientationReversingDegNegTwoCovering.card_fixedPoints`,
  `IsOrientationReversingDegNegTwoCovering.existsUnique_orientationPreserving_conj_mNegTwo`,
  `fixedPoints_and_existsUnique_conj_mNegTwo`,
  `eq_of_isOrientationPreservingCircleHomeo_conj_mNegTwo`: exact cardinality $3$ of fixed points
  and existence/uniqueness of normalized orientation-preserving conjugacies to `mNegTwo`.
* `Papers.arxiv_2610_03327.IsDecreasingAdmissible.nested_or_disjoint_closure_connectedComponentIn`
  and `IsDecreasingAdmissible.nested_or_disjoint_closure_connectedComponentIn_Ioo`: nesting or
  disjoint-closure dichotomy for preimage components of $J_0$ on `UnitAddCircle` and in $(0, 1)$.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 1: `eq_of_isOrientationPreservingCircleHomeo_conj_mNegTwo`.
  - Section 3.1: `IsOrientationReversingDegNegTwoCovering`,
    `isOrientationReversingDegNegTwoCovering_mNegTwo`, `isPositivelyExpansive_mNegTwo`,
    `IsOrientationReversingDegNegTwoCovering.finite_fixedPoints`,
    `IsOrientationReversingDegNegTwoCovering.card_fixedPoints`,
    `IsOrientationReversingDegNegTwoCovering.existsUnique_orientationPreserving_conj_mNegTwo`,
    `fixedPoints_and_existsUnique_conj_mNegTwo`.
  - Section 3.2:
    `IsDecreasingAdmissible.nested_or_disjoint_closure_connectedComponentIn`,
    `IsDecreasingAdmissible.nested_or_disjoint_closure_connectedComponentIn_Ioo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift

/-! ### 1. Orientation-reversing degree `-2` circle coverings and conjugacy to `mNegTwo` -/

/-- A self-map `g : UnitAddCircle → UnitAddCircle` is a continuous orientation-reversing covering
of degree `-2` if it admits a continuous strictly decreasing lift `G : ℝ → ℝ` satisfying
`G (x + 1) = G x - 2` for all `x : ℝ`. -/
def IsOrientationReversingDegNegTwoCovering (g : UnitAddCircle → UnitAddCircle) : Prop :=
  ∃ G : ℝ → ℝ, Dynamics.IsCircleMapLift G g ∧ StrictAnti G ∧ ∀ x : ℝ, G (x + 1) = G x - 2

theorem isOrientationReversingDegNegTwoCovering_def (g : UnitAddCircle → UnitAddCircle) :
    IsOrientationReversingDegNegTwoCovering g =
      (∃ G : ℝ → ℝ, Dynamics.IsCircleMapLift G g ∧ StrictAnti G ∧
        ∀ x : ℝ, G (x + 1) = G x - 2) := rfl

@[simp, grind =]
theorem isOrientationReversingDegNegTwoCovering_iff {g : UnitAddCircle → UnitAddCircle} :
    IsOrientationReversingDegNegTwoCovering g ↔
      ∃ G : ℝ → ℝ, Dynamics.IsCircleMapLift G g ∧ StrictAnti G ∧
        ∀ x : ℝ, G (x + 1) = G x - 2 := Iff.rfl

/-- Every orientation-reversing degree-`(-2)` circle covering is continuous. -/
theorem IsOrientationReversingDegNegTwoCovering.continuous {g : UnitAddCircle → UnitAddCircle}
    (hg : IsOrientationReversingDegNegTwoCovering g) : Continuous g :=
  let ⟨_, hG, _, _⟩ := hg; hG.continuous_circleMap

/-- Every orientation-reversing degree-`(-2)` circle covering has `circleMapDegree` equal to `-2`.
-/
theorem IsOrientationReversingDegNegTwoCovering.circleMapDegree_eq
    {g : UnitAddCircle → UnitAddCircle} (hg : IsOrientationReversingDegNegTwoCovering g) :
    Dynamics.circleMapDegree g = -2 := by
  obtain ⟨G, hG, _, hper⟩ := hg; rw [hG.circleMapDegree_eq]
  exact (Dynamics.eq_circleLiftDegree_of_map_add_one (d := -2) fun x ↦ by
    push_cast; linarith [hper x]).symm

/-- `x ↦ -2 * x` is a continuous lift of `mNegTwo` on `UnitAddCircle`. -/
theorem isCircleMapLift_neg_two_mul_mNegTwo :
    Dynamics.IsCircleMapLift (fun x : ℝ ↦ -2 * x) mNegTwo :=
  ⟨by fun_prop, fun x ↦ (mNegTwo_coe x).symm⟩

/-- The canonical map `mNegTwo` is an orientation-reversing degree-`(-2)` circle covering. -/
theorem isOrientationReversingDegNegTwoCovering_mNegTwo :
    IsOrientationReversingDegNegTwoCovering mNegTwo :=
  ⟨fun x : ℝ ↦ -2 * x, isCircleMapLift_neg_two_mul_mNegTwo,
    fun _ _ hxy ↦ by linarith, fun x ↦ by ring⟩

/-- `mNegTwo` is distance-expanding at scale `1 / 8` with factor `2`. -/
theorem isDistanceExpandingAtScale_mNegTwo :
    Dynamics.IsDistanceExpandingAtScale mNegTwo (1 / 8) 2 := by
  rcases Dynamics.isDistanceExpandingAtScale_circleMulMap_inv_four_mul (m := 2) (by omega) with
    ⟨_, _, hexp⟩
  refine ⟨by norm_num, by norm_num, fun x y hxy ↦ ?_⟩
  rw [mNegTwo_eq_neg_circleMulMap_two, mNegTwo_eq_neg_circleMulMap_two, dist_neg_neg]
  exact hexp x y (by linarith)

/-- `mNegTwo` is positively expansive on `UnitAddCircle` with constant `1 / 8`. -/
theorem isPositivelyExpansiveWith_mNegTwo :
    Dynamics.IsPositivelyExpansiveWith (1 / 8) mNegTwo :=
  isDistanceExpandingAtScale_mNegTwo.isPositivelyExpansiveWith

/-- `mNegTwo` is positively expansive on `UnitAddCircle`. -/
theorem isPositivelyExpansive_mNegTwo : Dynamics.IsPositivelyExpansive mNegTwo :=
  ⟨1 / 8, isPositivelyExpansiveWith_mNegTwo⟩

private theorem add_int_of_step_sub {F : ℝ → ℝ} {d : ℝ} (hstep : ∀ x : ℝ, F (x + 1) = F x - d)
    (x : ℝ) (k : ℤ) : F (x + k) = F x - d * k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    push_cast at ih ⊢; rw [show x + ((m : ℝ) + 1) = (x + m) + 1 by ring, hstep, ih]; ring
  | pred m ih =>
    push_cast at ih ⊢
    have h2 := hstep (x + (-(m : ℝ) - 1))
    rw [show x + (-(m : ℝ) - 1) + 1 = x + -(m : ℝ) by ring, ih] at h2; linarith

private theorem bijective_of_strictAnti_step {F : ℝ → ℝ} {d : ℝ} (hcont : Continuous F)
    (hanti : StrictAnti F) (hd : 0 < d) (hstep : ∀ x : ℝ, F (x + 1) = F x - d) :
    Bijective F := by
  refine ⟨hanti.injective, fun y ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (|y - F 0| / d)
  have hdN : |y - F 0| < (N : ℝ) * d := (div_lt_iff₀ hd).mp hN
  have hle : (-(N : ℝ)) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hlow : F (N : ℝ) ≤ y := by
    have h := add_int_of_step_sub hstep 0 (N : ℤ); rw [zero_add, Int.cast_natCast] at h
    linarith [(abs_lt.mp hdN).1]
  have hhigh : y ≤ F (-(N : ℝ)) := by
    have h := add_int_of_step_sub hstep 0 (-(N : ℤ))
    rw [zero_add, Int.cast_neg, Int.cast_natCast] at h; linarith [(abs_lt.mp hdN).2]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hle hcont.continuousOn ⟨hlow, hhigh⟩
  exact ⟨x, hx⟩

private noncomputable def fixedPointEquivFinThree {g : UnitAddCircle → UnitAddCircle} {G : ℝ → ℝ}
    (hG : Dynamics.IsCircleMapLift G g) (hanti : StrictAnti G)
    (hper : ∀ x : ℝ, G (x + 1) = G x - 2) : {x : UnitAddCircle | g x = x} ≃ Fin 3 := by
  let H : ℝ → ℝ := fun x ↦ G x - x
  have hH_anti : StrictAnti H := fun a b hab ↦ by dsimp [H]; linarith [hanti hab]
  have hH_step : ∀ x : ℝ, H (x + 1) = H x - 3 := fun x ↦ by dsimp [H]; linarith [hper x]
  have hH_bij : Bijective H := bijective_of_strictAnti_step
    (hG.continuous_lift.sub continuous_id) hH_anti (by norm_num) hH_step
  let eH : ℝ ≃ ℝ := Equiv.ofBijective H hH_bij
  let r₀ : ℝ := eH.symm 0
  have hr₀ : H r₀ = 0 := eH.apply_symm_apply 0
  have hr₀_end : H (r₀ + 1) = -3 := by linarith [hH_step r₀]
  have hmem_Ico : ∀ i : Fin 3, eH.symm (-(i.1 : ℝ)) ∈ Ico r₀ (r₀ + 1) := fun i ↦ by
    have hi0 : (-(i.1 : ℝ)) ≤ H r₀ := by rw [hr₀]; linarith
    have hi1 : H (r₀ + 1) < -(i.1 : ℝ) := by
      rw [hr₀_end]; have := i.isLt; exact_mod_cast (by omega : (-3 : ℤ) < -(i.1 : ℤ))
    have hsym : H (eH.symm (-(i.1 : ℝ))) = -(i.1 : ℝ) := eH.apply_symm_apply _
    exact ⟨by by_contra! hlt; linarith [hH_anti hlt],
      by by_contra! hge; linarith [hH_anti.antitone hge]⟩
  have hfix : ∀ i : Fin 3, g ((eH.symm (-(i.1 : ℝ)) : ℝ) : UnitAddCircle) =
      ((eH.symm (-(i.1 : ℝ)) : ℝ) : UnitAddCircle) := fun i ↦ by
    set t := eH.symm (-(i.1 : ℝ))
    have h1 : G t - t = -(i.1 : ℝ) := eH.apply_symm_apply _
    rw [← hG.semiconj t]
    exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (G t) t).mpr
      ⟨-(i.1 : ℤ), by push_cast; exact h1⟩
  refine Equiv.symm (Equiv.ofBijective (fun i : Fin 3 ↦ ⟨_, hfix i⟩) ⟨fun i j hij ↦ ?_, ?_⟩)
  · have hteq := UnitAddCircle.injOn_coe_Ico r₀ (hmem_Ico i) (hmem_Ico j) (congrArg Subtype.val hij)
    have hval : -(i.1 : ℝ) = -(j.1 : ℝ) := by simpa [eH] using congrArg eH hteq
    exact Fin.ext (Nat.cast_injective (R := ℝ) (neg_inj.mp hval))
  · rintro ⟨z, hz⟩
    let x : ℝ := (AddCircle.equivIco (1 : ℝ) r₀ z : ℝ)
    have hx_mem : x ∈ Ico r₀ (r₀ + 1) := (AddCircle.equivIco (1 : ℝ) r₀ z).2
    have hx_coe : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
    obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (G x) x).mp
      (by rw [hG.semiconj x, hx_coe]; exact hz)
    have hHx_le : H x ≤ 0 := hr₀ ▸ hH_anti.antitone hx_mem.1
    have hHx_gt : -3 < H x := hr₀_end ▸ hH_anti hx_mem.2
    have hm_le : m ≤ 0 := by exact_mod_cast (show (m : ℝ) ≤ 0 by dsimp [H] at hHx_le; linarith)
    have hm_gt : -3 < m := by exact_mod_cast (show (-3 : ℝ) < m by dsimp [H] at hHx_gt; linarith)
    let k : ℕ := (-m).toNat
    have hk_eq : -(k : ℝ) = H x := by
      have hm_real : (m : ℝ) = -(k : ℝ) := by
        have : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        exact_mod_cast (by omega : m = -(k : ℤ))
      dsimp [H]; linarith
    refine ⟨⟨k, by omega⟩, Subtype.ext ?_⟩
    dsimp only
    rw [hk_eq, show eH.symm (H x) = eH.symm (eH x) from rfl, eH.symm_apply_apply x, hx_coe]

/-- Every orientation-reversing degree-`(-2)` circle covering has finitely many fixed points. -/
theorem IsOrientationReversingDegNegTwoCovering.finite_fixedPoints
    {g : UnitAddCircle → UnitAddCircle} (hg : IsOrientationReversingDegNegTwoCovering g) :
    {x : UnitAddCircle | g x = x}.Finite := by
  obtain ⟨G, hG, hanti, hper⟩ := hg
  have : Finite {x : UnitAddCircle | g x = x} :=
    Finite.of_equiv (Fin 3) (fixedPointEquivFinThree hG hanti hper).symm
  exact Set.toFinite _

/-- Every orientation-reversing degree-`(-2)` circle covering has exactly `3` fixed points. -/
theorem IsOrientationReversingDegNegTwoCovering.card_fixedPoints
    {g : UnitAddCircle → UnitAddCircle} (hg : IsOrientationReversingDegNegTwoCovering g) :
    Nat.card {x : UnitAddCircle | g x = x} = 3 := by
  obtain ⟨G, hG, hanti, hper⟩ := hg
  rw [Nat.card_congr (fixedPointEquivFinThree hG hanti hper), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Rigidity of `mNegTwo`: the identity is the unique orientation-preserving circle homeomorphism
fixing `0` and commuting with `mNegTwo`. -/
theorem eq_id_of_isOrientationPreservingCircleHomeo_comm_mNegTwo
    {ψ : UnitAddCircle → UnitAddCircle} (hψ : Dynamics.IsOrientationPreservingCircleHomeo ψ)
    (h0 : ψ 0 = 0) (hcomm : ∀ z : UnitAddCircle, ψ (mNegTwo z) = mNegTwo (ψ z)) : ψ = id := by
  let Ψ₀ : CircleDeg1Lift := hψ.lift
  have hΨ₀_cont : Continuous Ψ₀ := Ψ₀.continuous_iff_surjective.mpr hψ.bijective_lift.2
  obtain ⟨k₀, hk₀⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (Ψ₀ 0) 0).mp
    (by rw [← CircleDeg1Lift.toCircle_coe, hψ.toCircle_lift, AddCircle.coe_zero, h0])
  let Ψ : ℝ → ℝ := fun x ↦ Ψ₀ x - k₀
  have hΨ_cont : Continuous Ψ := hΨ₀_cont.sub continuous_const
  have hΨ_mono : Monotone Ψ := fun a b hab ↦ sub_le_sub_right (Ψ₀.monotone hab) _
  have hΨ_zero : Ψ 0 = 0 := by dsimp [Ψ]; linarith
  have hΨ_int : ∀ (x : ℝ) (m : ℤ), Ψ (x + m) = Ψ x + m := fun x m ↦ by
    dsimp [Ψ]; rw [Ψ₀.map_add_int]; ring
  have hΨ_coe : ∀ x : ℝ, (Ψ x : UnitAddCircle) = ψ (x : UnitAddCircle) := fun x ↦ by
    change ((Ψ₀ x - k₀ : ℝ) : UnitAddCircle) = ψ (x : UnitAddCircle)
    rw [UnitAddCircle.coe_sub_int, ← CircleDeg1Lift.toCircle_coe, hψ.toCircle_lift]
  have hdiff_zero : ∀ x : ℝ, ((Ψ (-2 * x) + 2 * Ψ x : ℝ) : UnitAddCircle) = 0 := fun x ↦ by
    have h1 : ((Ψ (-2 * x) : ℝ) : UnitAddCircle) = ψ (mNegTwo (x : UnitAddCircle)) := by
      rw [hΨ_coe, mNegTwo_coe]
    have h2 : ((2 * Ψ x : ℝ) : UnitAddCircle) = -mNegTwo (ψ (x : UnitAddCircle)) := by
      rw [← hΨ_coe, mNegTwo_coe, ← AddCircle.coe_neg]; congr 1; ring
    rw [AddCircle.coe_add, h1, h2, hcomm, add_neg_cancel]
  obtain ⟨c, hc⟩ := CircleDeg1Lift.exists_int_of_continuous_of_forall_mem_zmultiples
    (φ := fun x ↦ Ψ (-2 * x) + 2 * Ψ x) (by fun_prop) hdiff_zero
  have hc0 : (c : ℝ) = 0 := by have := hc 0; simp [hΨ_zero] at this; linarith
  have hΨ_scale : ∀ x : ℝ, Ψ (-2 * x) = -2 * Ψ x := fun x ↦ by have hx := hc x; linarith
  have hΨ_four : ∀ (k : ℕ) (x : ℝ), Ψ ((4 : ℝ) ^ k * x) = (4 : ℝ) ^ k * Ψ x := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [show (4 : ℝ) ^ (k + 1) * x = -2 * (-2 * ((4 : ℝ) ^ k * x)) by rw [pow_succ']; ring,
        hΨ_scale, hΨ_scale, ih]; ring
  have hΨ_bdd : ∀ y : ℝ, |Ψ y - y| ≤ 1 := fun y ↦ by
    let m : ℤ := ⌊y⌋
    have hlo : (m : ℝ) ≤ Ψ y :=
      (show Ψ m = m by simpa [hΨ_zero] using hΨ_int 0 m) ▸ hΨ_mono (Int.floor_le y)
    have hhi : Ψ y ≤ (m : ℝ) + 1 :=
      (show Ψ ((m : ℝ) + 1) = (m : ℝ) + 1 by simpa [hΨ_zero] using hΨ_int 0 (m + 1)) ▸
        hΨ_mono (Int.lt_floor_add_one y).le
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one y], by linarith [Int.floor_le y]⟩
  have hΨ_id : ∀ x : ℝ, Ψ x = x := fun x ↦ by
    by_contra hne
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr hne))
      (by norm_num : (1 / 4 : ℝ) < 1)
    have hb := hΨ_bdd ((4 : ℝ) ^ k * x)
    have hsub : (4 : ℝ) ^ k * Ψ x - (4 : ℝ) ^ k * x = (4 : ℝ) ^ k * (Ψ x - x) := by ring
    rw [hΨ_four k x, hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)] at hb
    have hmul := mul_lt_mul_of_pos_left hk (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)
    have h1 : (4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linarith
  ext z; induction z using QuotientAddGroup.induction_on with | H x =>
  rw [← hΨ_coe, hΨ_id, id_eq]

/-- Normalized uniqueness of the orientation-preserving circle conjugacy to `mNegTwo`: for any
chosen fixed point (or basepoint) `x₀` sent to `0`, at most one orientation-preserving circle
homeomorphism semiconjugates `g` to `mNegTwo`. -/
theorem eq_of_isOrientationPreservingCircleHomeo_conj_mNegTwo
    {g : UnitAddCircle → UnitAddCircle} {x₀ : UnitAddCircle}
    {φ₁ φ₂ : UnitAddCircle → UnitAddCircle}
    (hφ₁ : Dynamics.IsOrientationPreservingCircleHomeo φ₁)
    (hφ₂ : Dynamics.IsOrientationPreservingCircleHomeo φ₂)
    (h0₁ : φ₁ x₀ = 0) (h0₂ : φ₂ x₀ = 0)
    (hc₁ : ∀ x : UnitAddCircle, φ₁ (g x) = mNegTwo (φ₁ x))
    (hc₂ : ∀ x : UnitAddCircle, φ₂ (g x) = mNegTwo (φ₂ x)) : φ₁ = φ₂ := by
  let F₁ : CircleDeg1Lift := hφ₁.lift
  have hbij₁ : Bijective F₁ := hφ₁.bijective_lift
  have hsm₁ : StrictMono F₁ := F₁.monotone.strictMono_of_injective hbij₁.1
  let e₁ : ℝ ≃ ℝ := Equiv.ofBijective F₁ hbij₁
  have he₁_mono : Monotone e₁.symm := fun a b hab ↦ by
    by_contra! hlt; have := hsm₁ hlt
    rw [show F₁ (e₁.symm b) = b from e₁.apply_symm_apply b,
      show F₁ (e₁.symm a) = a from e₁.apply_symm_apply a] at this; linarith
  have he₁_per : ∀ y : ℝ, e₁.symm (y + 1) = e₁.symm y + 1 := fun y ↦ hbij₁.1 (by
    rw [F₁.map_add_one, show F₁ (e₁.symm (y + 1)) = y + 1 from e₁.apply_symm_apply _,
      show F₁ (e₁.symm y) = y from e₁.apply_symm_apply _])
  let G₁ : CircleDeg1Lift := ⟨⟨e₁.symm, he₁_mono⟩, he₁_per⟩
  have hleft : ∀ w : UnitAddCircle, G₁.toCircle (φ₁ w) = w := fun w ↦ by
    induction w using QuotientAddGroup.induction_on with | H x =>
    rw [← hφ₁.toCircle_lift, CircleDeg1Lift.toCircle_coe, CircleDeg1Lift.toCircle_coe]
    change (e₁.symm (e₁ x) : UnitAddCircle) = (x : UnitAddCircle); rw [e₁.symm_apply_apply]
  have hright : ∀ z : UnitAddCircle, φ₁ (G₁.toCircle z) = z := fun z ↦ by
    induction z using QuotientAddGroup.induction_on with | H y =>
    rw [← hφ₁.toCircle_lift, CircleDeg1Lift.toCircle_coe, CircleDeg1Lift.toCircle_coe]
    change (e₁ (e₁.symm y) : UnitAddCircle) = (y : UnitAddCircle); rw [e₁.apply_symm_apply]
  let ψ : UnitAddCircle → UnitAddCircle := φ₂ ∘ G₁.toCircle
  have hψ_homeo : Dynamics.IsOrientationPreservingCircleHomeo ψ :=
    hφ₂.comp (G₁.isOrientationPreservingCircleHomeo_toCircle e₁.symm.bijective)
  have hψ0 : ψ 0 = 0 := by change φ₂ (G₁.toCircle 0) = 0; nth_rw 1 [← h0₁]; rw [hleft, h0₂]
  have hψ_comm : ∀ z : UnitAddCircle, ψ (mNegTwo z) = mNegTwo (ψ z) := fun z ↦ by
    dsimp [ψ]
    rw [show G₁.toCircle (mNegTwo z) = g (G₁.toCircle z) by
      rw [← hright z, ← hc₁ (G₁.toCircle z), hleft, hleft], hc₂]
  have hid := eq_id_of_isOrientationPreservingCircleHomeo_comm_mNegTwo hψ_homeo hψ0 hψ_comm
  ext x; have hval := congr_fun hid (φ₁ x); dsimp [ψ] at hval; rw [hleft] at hval; exact hval.symm

private theorem finite_of_disjoint_Icc_subset_zero_two {S : Set ℕ} {a b : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hsub : ∀ n ∈ S, 0 ≤ a n ∧ b n ≤ 2 ∧ c < b n - a n)
    (hdisj : S.PairwiseDisjoint fun n ↦ Icc (a n) (b n)) : S.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / c)
  have hM_pos : (0 : ℝ) < M := (div_pos two_pos hc).trans hM
  have hcM : 2 < (M : ℝ) * c := (div_lt_iff₀ hc).mp hM
  have hgrid : ∀ n : S, ∃ r : Fin M, (2 * ((r.1 : ℝ) + 1)) / M ∈ Icc (a n.1) (b n.1) := by
    rintro ⟨n, hn⟩; obtain ⟨ha0, hb2, hlen⟩ := hsub n hn
    let k : ℕ := ⌊(M : ℝ) * a n / 2⌋₊
    have hk_le : (k : ℝ) ≤ (M : ℝ) * a n / 2 := Nat.floor_le (by positivity)
    have hk_gt : (M : ℝ) * a n / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2k_lt : 2 * ((k : ℝ) + 1) < (M : ℝ) * b n := by nlinarith
    have hk_lt_M : k < M := by exact_mod_cast (show (k : ℝ) < M by nlinarith)
    exact ⟨⟨k, hk_lt_M⟩, by dsimp only; exact (le_div_iff₀ hM_pos).mpr (by linarith),
      by dsimp only; exact (div_le_iff₀ hM_pos).mpr (by linarith)⟩
  choose idx hidx using hgrid
  have : Finite S := Finite.of_injective idx fun x y hxy ↦ Subtype.ext <| by
    by_contra hne; exact Set.disjoint_left.mp (hdisj x.2 y.2 hne) (hidx x) (hxy ▸ hidx y)
  exact Set.toFinite S

private theorem not_strictMono_lift_fixing_interval_of_expansive
    {f : UnitAddCircle → UnitAddCircle} {R : ℝ → ℝ} {p q : ℝ}
    (hR : Dynamics.IsCircleMapLift R f) (hmono : StrictMono R)
    (hpq : p < q) (hpq1 : q - p < 1) (hp : R p = p) (hq : R q = q)
    (hexp : Dynamics.IsPositivelyExpansive f) : False := by
  obtain ⟨c, hc, hexp_c⟩ := hexp
  have hne_coe : ∀ {x y : ℝ}, x ∈ Icc p q → y ∈ Icc p q → x ≠ y →
      (x : UnitAddCircle) ≠ (y : UnitAddCircle) := fun hx hy hxy heq ↦
    hxy (UnitAddCircle.injOn_coe_Icc hpq1 hx hy heq)
  have hdist_le : ∀ (j : ℕ) (x y : ℝ),
      dist (f^[j] (x : UnitAddCircle)) (f^[j] (y : UnitAddCircle)) ≤ |R^[j] x - R^[j] y| := by
    intro j x y; rw [← (hR.iterate j).semiconj x, ← (hR.iterate j).semiconj y]
    simpa using UnitAddCircle.dist_coe_le_abs_add_int_sub (R^[j] x) (R^[j] y) 0
  by_cases hall : ∀ x ∈ Ioo p q, R x = x
  · let y := min q (p + c)
    have hpy : p < y := lt_min hpq (by linarith)
    have hyq : y ≤ q := min_le_left q (p + c)
    have hRy : R y = y := (eq_or_lt_of_le hyq).elim (fun hy_eq ↦ by rw [hy_eq, hq])
      (fun hlt ↦ hall y ⟨hpy, hlt⟩)
    refine hne_coe ⟨le_rfl, hpq.le⟩ ⟨hpy.le, hyq⟩ hpy.ne (hexp_c fun j ↦ (hdist_le j p y).trans ?_)
    rw [Function.IsFixedPt.iterate hp j, Function.IsFixedPt.iterate hRy j, abs_sub_comm,
      abs_of_pos (sub_pos.mpr hpy)]; linarith [min_le_right q (p + c)]
  · push Not at hall; obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hall
    rcases lt_or_gt_of_ne hx₀_ne with hlt | hgt
    · let S : Set ℝ := {t ∈ Icc p x₀ | R t = t}
      have hS_bdd : BddAbove S := ⟨x₀, fun _ ht ↦ ht.1.2⟩
      let a := sSup S
      have ha_mem : a ∈ S := (isClosed_Icc.inter
        (isClosed_eq hR.continuous_lift continuous_id)).csSup_mem ⟨p, ⟨le_rfl, hx₀_mem.1.le⟩, hp⟩
        hS_bdd
      have ha_lt : a < x₀ := lt_of_le_of_ne ha_mem.1.2 fun h ↦ hlt.ne (h ▸ ha_mem.2)
      have hRt_lt : ∀ t ∈ Ioc a x₀, R t < t := fun t ht ↦ by
        by_contra! hge; rcases eq_or_lt_of_le hge with heq | hgt'
        · exact ht.1.not_ge (le_csSup hS_bdd ⟨⟨ha_mem.1.1.trans ht.1.le, ht.2⟩, heq.symm⟩)
        · have h0_mem : (0 : ℝ) ∈ Icc (R x₀ - x₀) (R t - t) := ⟨by linarith, by linarith⟩
          obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' (f := fun s ↦ R s - s) ht.2
            (hR.continuous_lift.sub continuous_id).continuousOn h0_mem
          exact (ht.1.trans_le hz_mem.1).not_ge (le_csSup hS_bdd
            ⟨⟨ha_mem.1.1.trans (ht.1.le.trans hz_mem.1), hz_mem.2⟩, sub_eq_zero.mp hz_eq⟩)
      let y := min x₀ (a + c)
      have hay : a < y := lt_min ha_lt (by linarith)
      have hyx₀ : y ≤ x₀ := min_le_left x₀ (a + c)
      have hy_it : ∀ j : ℕ, a < R^[j] y ∧ R^[j] y ≤ y := fun j ↦ by
        induction j with
        | zero => exact ⟨hay, le_rfl⟩
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact ⟨ha_mem.2 ▸ hmono ih.1, (hRt_lt _ ⟨ih.1, ih.2.trans hyx₀⟩).le.trans ih.2⟩
      refine hne_coe ⟨ha_mem.1.1, ha_lt.le.trans hx₀_mem.2.le⟩
        ⟨ha_mem.1.1.trans hay.le, hyx₀.trans hx₀_mem.2.le⟩ hay.ne (hexp_c fun j ↦ ?_)
      refine (hdist_le j a y).trans ?_
      rw [Function.IsFixedPt.iterate ha_mem.2 j, abs_sub_comm, abs_of_pos (sub_pos.mpr (hy_it j).1)]
      linarith [(hy_it j).2, min_le_right x₀ (a + c)]
    · let S : Set ℝ := {t ∈ Icc x₀ q | R t = t}
      have hS_bdd : BddBelow S := ⟨x₀, fun _ ht ↦ ht.1.1⟩
      let b := sInf S
      have hb_mem : b ∈ S := (isClosed_Icc.inter
        (isClosed_eq hR.continuous_lift continuous_id)).csInf_mem ⟨q, ⟨hx₀_mem.2.le, le_rfl⟩, hq⟩
        hS_bdd
      have hx₀_lt : x₀ < b := lt_of_le_of_ne hb_mem.1.1 fun h ↦ hgt.ne' (h.symm ▸ hb_mem.2)
      have ht_lt_R : ∀ t ∈ Ico x₀ b, t < R t := fun t ht ↦ by
        by_contra! hle; rcases eq_or_lt_of_le hle with heq | hlt'
        · exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans hb_mem.1.2⟩, heq⟩)
        · have h0_mem : (0 : ℝ) ∈ Icc (R t - t) (R x₀ - x₀) := ⟨by linarith, by linarith⟩
          obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' (f := fun s ↦ R s - s) ht.1
            (hR.continuous_lift.sub continuous_id).continuousOn h0_mem
          exact (hz_mem.2.trans_lt ht.2).not_ge (csInf_le hS_bdd
            ⟨⟨hz_mem.1, (hz_mem.2.trans_lt ht.2).le.trans hb_mem.1.2⟩, sub_eq_zero.mp hz_eq⟩)
      let y := max x₀ (b - c)
      have hyb : y < b := max_lt hx₀_lt (by linarith)
      have hx₀y : x₀ ≤ y := le_max_left x₀ (b - c)
      have hy_it : ∀ j : ℕ, y ≤ R^[j] y ∧ R^[j] y < b := fun j ↦ by
        induction j with
        | zero => exact ⟨le_rfl, hyb⟩
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact ⟨ih.1.trans (ht_lt_R _ ⟨hx₀y.trans ih.1, ih.2⟩).le, hb_mem.2 ▸ hmono ih.2⟩
      refine hne_coe ⟨hx₀_mem.1.le.trans hx₀y, hyb.le.trans hb_mem.1.2⟩
        ⟨hx₀_mem.1.le.trans hx₀_lt.le, hb_mem.1.2⟩ hyb.ne (hexp_c fun j ↦ ?_)
      refine (hdist_le j y b).trans ?_
      rw [Function.IsFixedPt.iterate hb_mem.2 j, abs_sub_comm, abs_of_pos (sub_pos.mpr (hy_it j).2)]
      linarith [(hy_it j).1, le_max_right x₀ (b - c)]

private theorem exists_conj_of_zero_fixed {g₀ : UnitAddCircle → UnitAddCircle} {G₀ : ℝ → ℝ}
    (hG₀ : Dynamics.IsCircleMapLift G₀ g₀) (hanti : StrictAnti G₀) (hG₀_zero : G₀ 0 = 0)
    (hper : ∀ x : ℝ, G₀ (x + 1) = G₀ x - 2) (hexp : Dynamics.IsPositivelyExpansive g₀) :
    ∃ φ₀ : UnitAddCircle → UnitAddCircle,
      Dynamics.IsOrientationPreservingCircleHomeo φ₀ ∧ φ₀ 0 = 0 ∧
        ∀ z : UnitAddCircle, φ₀ (g₀ z) = mNegTwo (φ₀ z) := by
  let w : ℝ → ℝ := fun y ↦ G₀ y + 2 * y
  have hw_cont : Continuous w := hG₀.continuous_lift.add (by fun_prop)
  have hw_per : Periodic w 1 := fun y ↦ by dsimp [w]; linarith [hper y]
  have hw_int : ∀ (y : ℝ) (k : ℤ), w (y + k) = w y := fun y k ↦ by simpa using hw_per.int_mul k y
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (continuous_norm.comp hw_cont).continuousOn
  let C : ℝ := max M 0
  have hw_bdd : ∀ y : ℝ, ‖w y‖ ≤ C := fun y ↦ by
    have hfr : y - ⌊y⌋ ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le y), by linarith [Int.lt_floor_add_one y]⟩
    have heq := hw_int (y - ⌊y⌋) ⌊y⌋; rw [sub_add_cancel] at heq; rw [heq]
    exact (hM ⟨y - ⌊y⌋, hfr, rfl⟩).trans (le_max_left M 0)
  let term : ℕ → ℝ → ℝ := fun n x ↦ w (G₀^[n] x) / (-2 : ℝ) ^ (n + 1)
  have hterm_norm : ∀ (n : ℕ) (x : ℝ), ‖term n x‖ ≤ (C / 2) * (1 / 2 : ℝ) ^ n := fun n x ↦ by
    change ‖w (G₀^[n] x) / (-2 : ℝ) ^ (n + 1)‖ ≤ (C / 2) * (1 / 2 : ℝ) ^ n
    rw [Real.norm_eq_abs, abs_div, abs_pow, show |(-2 : ℝ)| = 2 by norm_num, pow_succ',
      ← Real.norm_eq_abs]
    calc ‖w (G₀^[n] x)‖ / (2 * (2 : ℝ) ^ n) ≤ C / (2 * (2 : ℝ) ^ n) := by gcongr; exact hw_bdd _
      _ = (C / 2) * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow]; ring
  have hbound_sum : Summable (fun n : ℕ ↦ (C / 2) * (1 / 2 : ℝ) ^ n) :=
    summable_geometric_two.mul_left (C / 2)
  have hterm_sum : ∀ x : ℝ, Summable (fun n : ℕ ↦ term n x) := fun x ↦
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_norm · x) hbound_sum
  let Φ : ℝ → ℝ := fun x ↦ x + ∑' n : ℕ, term n x
  have hΦ_cont : Continuous Φ := continuous_id.add <|
    continuous_tsum (fun n ↦ ((hw_cont.comp (hG₀.continuous_lift.iterate n)).div_const _))
      hbound_sum hterm_norm
  have hpartial : ∀ (N : ℕ) (x : ℝ),
      x + (∑ n ∈ Finset.range N, term n x) = G₀^[N] x / (-2 : ℝ) ^ N := fun N ↦ by
    induction N with
    | zero => intro x; simp
    | succ N ih =>
      intro x; rw [Finset.sum_range_succ, ← add_assoc, ih x, Function.iterate_succ_apply']
      dsimp [term, w]; rw [pow_succ (-2 : ℝ) N]; field_simp; ring
  have hΦ_tendsto : ∀ x : ℝ, Tendsto (fun N : ℕ ↦ G₀^[N] x / (-2 : ℝ) ^ N) atTop (nhds (Φ x)) :=
    fun x ↦ by
      simpa only [hpartial] using
        tendsto_const_nhds (x := x).add (hterm_sum x).hasSum.tendsto_sum_nat
  have hG₀_even_mono : ∀ k : ℕ, StrictMono (G₀^[2 * k]) := fun k ↦ by
    induction k with
    | zero => exact strictMono_id
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add]
      exact (hanti.comp hanti).comp ih
  have hΦ_mono : Monotone Φ := fun x y hxy ↦ by
    have hmul_t : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k by omega) tendsto_id
    refine le_of_tendsto_of_tendsto ((hΦ_tendsto x).comp hmul_t) ((hΦ_tendsto y).comp hmul_t)
      (Eventually.of_forall fun k ↦ div_le_div_of_nonneg_right ((hG₀_even_mono k).monotone hxy) ?_)
    rw [pow_mul]; positivity
  have hΦ_zero : Φ 0 = 0 := by
    have h0_it : ∀ n : ℕ, G₀^[n] 0 = 0 := Function.IsFixedPt.iterate hG₀_zero
    dsimp [Φ]; simp [term, w, h0_it, hG₀_zero]
  have hG₀_it_add_one : ∀ (n : ℕ) (x : ℝ), G₀^[n] (x + 1) = G₀^[n] x + ((-2 : ℤ) ^ n : ℤ) := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x; rw [Function.iterate_succ_apply', ih x, Function.iterate_succ_apply',
        add_int_of_step_sub hper (G₀^[n] x) ((-2 : ℤ) ^ n), pow_succ']; push_cast; ring
  have hΦ_add_one : ∀ x : ℝ, Φ (x + 1) = Φ x + 1 := fun x ↦ by
    have hterm_eq : (fun n : ℕ ↦ term n (x + 1)) = fun n : ℕ ↦ term n x := by
      ext n; dsimp [term]; rw [hG₀_it_add_one n x, hw_int]
    dsimp [Φ]; rw [hterm_eq]; ring
  have hΦ_add_int : ∀ (x : ℝ) (k : ℤ), Φ (x + k) = Φ x + k := fun x k ↦
    (⟨⟨Φ, hΦ_mono⟩, hΦ_add_one⟩ : CircleDeg1Lift).map_add_int x k
  have hΦ_semiconj : ∀ x : ℝ, Φ (G₀ x) = -2 * Φ x := fun x ↦ by
    have ht2 : Tendsto (fun N : ℕ ↦ -2 * (G₀^[N + 1] x / (-2 : ℝ) ^ (N + 1))) atTop
        (nhds (-2 * Φ x)) :=
      tendsto_const_nhds.mul ((hΦ_tendsto x).comp (tendsto_add_atTop_nat 1))
    have heq : (fun N : ℕ ↦ G₀^[N] (G₀ x) / (-2 : ℝ) ^ N) =
        fun N : ℕ ↦ -2 * (G₀^[N + 1] x / (-2 : ℝ) ^ (N + 1)) := by
      ext N; rw [← Function.iterate_succ_apply, pow_succ (-2 : ℝ) N]; field_simp
    exact tendsto_nhds_unique (hΦ_tendsto (G₀ x)) (heq ▸ ht2)
  have hΦ_it : ∀ (n : ℕ) (x : ℝ), Φ (G₀^[n] x) = (-2 : ℝ) ^ n * Φ x := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [Function.iterate_succ_apply', hΦ_semiconj, ih x, pow_succ']; ring
  have hG₀_bij : Bijective G₀ :=
    bijective_of_strictAnti_step hG₀.continuous_lift hanti (by norm_num) hper
  have hΦ_inj : Injective Φ := by
    intro a₀ b₀ hab₀; by_contra hne
    wlog hab : a₀ < b₀ generalizing a₀ b₀
    · exact this hab₀.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hne))
    set z₀ : ℝ := Φ a₀
    let u : ℕ → ℝ := fun n ↦ if Even n then G₀^[n] a₀ else G₀^[n] b₀
    let v : ℕ → ℝ := fun n ↦ if Even n then G₀^[n] b₀ else G₀^[n] a₀
    have hG₀_odd_anti : ∀ k : ℕ, StrictAnti (G₀^[2 * k + 1]) := fun k ↦ by
      rw [Function.iterate_succ']; exact hanti.comp_strictMono (hG₀_even_mono k)
    have huv_lt : ∀ n : ℕ, u n < v n := fun n ↦ by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · simpa [u, v, ← two_mul] using hG₀_even_mono k hab
      · have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
        dsimp [u, v]; rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]; exact hG₀_odd_anti k hab
    have hΦ_uv : ∀ (n : ℕ), ∀ x ∈ Icc (u n) (v n), Φ x = (-2 : ℝ) ^ n * z₀ := fun n x hx ↦ by
      have hu_val : Φ (u n) = (-2 : ℝ) ^ n * z₀ := by
        dsimp [u]; split_ifs <;> simp [hΦ_it, z₀, hab₀]
      have hv_val : Φ (v n) = (-2 : ℝ) ^ n * z₀ := by
        dsimp [v]; split_ifs <;> simp [hΦ_it, z₀, hab₀]
      exact le_antisymm (hv_val ▸ hΦ_mono hx.2) (hu_val ▸ hΦ_mono hx.1)
    have huv_lt_one : ∀ n : ℕ, v n - u n < 1 := fun n ↦ by
      by_contra! hge
      have h1 := hΦ_uv n (u n + 1) ⟨by linarith, by linarith⟩
      have h2 := hΦ_uv n (u n) ⟨le_rfl, (huv_lt n).le⟩
      linarith [hΦ_add_one (u n)]
    by_cases hper_z : ∃ m n : ℕ, m < n ∧ ∃ k : ℤ, (-2 : ℝ) ^ n * z₀ = (-2 : ℝ) ^ m * z₀ + k
    · obtain ⟨m, n, hmn, k, hk⟩ := hper_z
      let w₀ : ℝ := (-2 : ℝ) ^ m * z₀
      let d : ℕ := n - m
      have hdw : (-2 : ℝ) ^ d * w₀ = w₀ + k := by
        rw [show n = d + m by omega, pow_add, mul_assoc] at hk; exact hk
      let k' : ℤ := k + (-2 : ℤ) ^ d * k
      have h2dw : (4 : ℝ) ^ d * w₀ = w₀ + k' := by
        rw [show (4 : ℝ) ^ d = (-2 : ℝ) ^ d * (-2 : ℝ) ^ d by rw [← mul_pow]; norm_num,
          mul_assoc, hdw, mul_add, hdw]; dsimp only [k']; push_cast; ring
      let F : Set ℝ := Φ ⁻¹' {w₀}
      have hum_F : u m ∈ F := hΦ_uv m (u m) ⟨le_rfl, (huv_lt m).le⟩
      have hvm_F : v m ∈ F := hΦ_uv m (v m) ⟨(huv_lt m).le, le_rfl⟩
      have hF_closed : IsClosed F := isClosed_singleton.preimage hΦ_cont
      have hF_bddAbove : BddAbove F := ⟨u m + 1, fun x hx ↦ by
        by_contra! hgt; have h1 := hΦ_mono hgt.le
        rw [hΦ_add_one, show Φ (u m) = w₀ from hum_F, show Φ x = w₀ from hx] at h1; linarith⟩
      have hF_bddBelow : BddBelow F := ⟨u m - 1, fun x hx ↦ by
        by_contra! hlt; have h1 := hΦ_mono hlt.le
        have h2 := hΦ_add_one (u m - 1); rw [sub_add_cancel] at h2
        have : Φ (u m) = w₀ := hum_F; have : Φ x = w₀ := hx; linarith⟩
      let p := sInf F; let q := sSup F
      have hp_F : p ∈ F := hF_closed.csInf_mem ⟨u m, hum_F⟩ hF_bddBelow
      have hq_F : q ∈ F := hF_closed.csSup_mem ⟨v m, hvm_F⟩ hF_bddAbove
      have hpq : p < q := (csInf_le hF_bddBelow hum_F).trans_lt
        ((huv_lt m).trans_le (le_csSup hF_bddAbove hvm_F))
      have hpq1 : q - p < 1 := by
        by_contra! hge; have h1 := hΦ_mono (show p + 1 ≤ q by linarith)
        rw [hΦ_add_one, show Φ p = w₀ from hp_F, show Φ q = w₀ from hq_F] at h1; linarith
      let R : ℝ → ℝ := fun x ↦ G₀^[2 * d] x - k'
      have hR_lift : Dynamics.IsCircleMapLift R (g₀^[2 * d]) :=
        ⟨(hG₀.continuous_lift.iterate (2 * d)).sub continuous_const, fun x ↦ by
          change ((G₀^[2 * d] x - k' : ℝ) : UnitAddCircle) = g₀^[2 * d] (x : UnitAddCircle)
          rw [UnitAddCircle.coe_sub_int]; exact (hG₀.iterate (2 * d)).semiconj x⟩
      have hR_mono : StrictMono R := fun x y hxy ↦ sub_lt_sub_right (hG₀_even_mono d hxy) _
      have hR_bij : Bijective R := ⟨hR_mono.injective, fun y ↦
        let ⟨x, hx⟩ := (hG₀_bij.iterate (2 * d)).2 (y + k'); ⟨x, by dsimp [R]; linarith⟩⟩
      have hR_mem_iff : ∀ x : ℝ, R x ∈ F ↔ x ∈ F := fun x ↦ by
        have hΦR : Φ (R x) = (4 : ℝ) ^ d * Φ x - k' := by
          dsimp [R]; have h := hΦ_add_int (G₀^[2 * d] x) (-k')
          rw [Int.cast_neg, ← sub_eq_add_neg] at h
          rw [h, hΦ_it (2 * d) x, pow_mul]; norm_num; ring
        simp only [F, mem_preimage, mem_singleton_iff, hΦR]
        have hpow_ne : (4 : ℝ) ^ d ≠ 0 := by positivity
        exact ⟨fun h ↦ mul_left_cancel₀ hpow_ne (by linarith [h2dw]), fun h ↦ by rw [h]; linarith⟩
      have hp_fix : R p = p := by
        obtain ⟨x, hx⟩ := hR_bij.2 p
        have hRp : R p ≤ R x := hR_mono.monotone (csInf_le hF_bddBelow ((hR_mem_iff x).mp
          (hx.symm ▸ hp_F)))
        rw [hx] at hRp; exact le_antisymm hRp (csInf_le hF_bddBelow ((hR_mem_iff p).mpr hp_F))
      have hq_fix : R q = q := by
        obtain ⟨x, hx⟩ := hR_bij.2 q
        have hqR : R x ≤ R q := hR_mono.monotone (le_csSup hF_bddAbove ((hR_mem_iff x).mp
          (hx.symm ▸ hq_F)))
        rw [hx] at hqR; exact le_antisymm (le_csSup hF_bddAbove ((hR_mem_iff q).mpr hq_F)) hqR
      exact not_strictMono_lift_fixing_interval_of_expansive hR_lift hR_mono hpq hpq1 hp_fix hq_fix
        ((Dynamics.isPositivelyExpansive_iterate_iff_of_compactSpace hG₀.continuous_circleMap
          (by omega : 0 < 2 * d)).mpr hexp)
    · push Not at hper_z; obtain ⟨c, hc, hexp_c⟩ := hexp
      let a' : ℕ → ℝ := fun n ↦ u n - ⌊u n⌋
      let b' : ℕ → ℝ := fun n ↦ v n - ⌊u n⌋
      have hdisj : (Set.univ : Set ℕ).PairwiseDisjoint fun n ↦ Icc (a' n) (b' n) := by
        intro m _ n _ hmn; change Disjoint (Icc (a' m) (b' m)) (Icc (a' n) (b' n))
        rw [Set.disjoint_left]; intro x hxm hxn
        have hm_val := hΦ_uv m (x + ⌊u m⌋) ⟨by linarith [show u m - ⌊u m⌋ ≤ x from hxm.1],
          by linarith [show x ≤ v m - ⌊u m⌋ from hxm.2]⟩
        have hn_val := hΦ_uv n (x + ⌊u n⌋) ⟨by linarith [show u n - ⌊u n⌋ ≤ x from hxn.1],
          by linarith [show x ≤ v n - ⌊u n⌋ from hxn.2]⟩
        rw [hΦ_add_int] at hm_val hn_val
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · exact hper_z m n hlt (⌊u n⌋ - ⌊u m⌋) (by push_cast; linarith)
        · exact hper_z n m hgt (⌊u m⌋ - ⌊u n⌋) (by push_cast; linarith)
      let bigS : Set ℕ := {n : ℕ | c < b' n - a' n}
      have hfin : bigS.Finite := finite_of_disjoint_Icc_subset_zero_two (S := bigS) hc
        (fun n hn ↦ ⟨sub_nonneg.mpr (Int.floor_le (u n)),
          by change v n - ⌊u n⌋ ≤ 2; linarith [Int.lt_floor_add_one (u n), huv_lt_one n], hn⟩)
        (hdisj.subset (subset_univ _))
      obtain ⟨B_idx, hB_idx⟩ := hfin.bddAbove
      let N₀ := B_idx + 1
      have hsmall : ∀ j : ℕ, v (N₀ + j) - u (N₀ + j) ≤ c := fun j ↦ by
        by_contra! hgt
        have hmem : N₀ + j ∈ bigS := by
          change c < (v (N₀ + j) - ⌊u (N₀ + j)⌋) - (u (N₀ + j) - ⌊u (N₀ + j)⌋); linarith
        have := hB_idx hmem; omega
      have hne_N₀ : (u N₀ : UnitAddCircle) ≠ (v N₀ : UnitAddCircle) := fun heq ↦
        (huv_lt N₀).ne (UnitAddCircle.injOn_coe_Icc (huv_lt_one N₀)
          ⟨le_rfl, (huv_lt N₀).le⟩ ⟨(huv_lt N₀).le, le_rfl⟩ heq)
      refine hne_N₀ (hexp_c fun j ↦ ?_)
      have habs_uv : ∀ n : ℕ, |G₀^[n] a₀ - G₀^[n] b₀| = v n - u n := fun n ↦ by
        have hpos : 0 < v n - u n := sub_pos.mpr (huv_lt n)
        dsimp only [u, v] at hpos ⊢; split_ifs at hpos ⊢
        · rw [abs_sub_comm, abs_of_pos hpos]
        · rw [abs_of_pos hpos]
      have habs_step : |G₀^[j] (u N₀) - G₀^[j] (v N₀)| = v (N₀ + j) - u (N₀ + j) := by
        have h1 : |G₀^[j] (u N₀) - G₀^[j] (v N₀)| =
            |G₀^[j] (G₀^[N₀] a₀) - G₀^[j] (G₀^[N₀] b₀)| := by
          dsimp only [u, v]; split_ifs; exacts [rfl, abs_sub_comm _ _]
        rw [h1, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm j N₀]
        exact habs_uv (N₀ + j)
      rw [← (hG₀.iterate j).semiconj (u N₀), ← (hG₀.iterate j).semiconj (v N₀)]
      have hle0 : dist (G₀^[j] (u N₀) : UnitAddCircle) (G₀^[j] (v N₀) : UnitAddCircle) ≤
          |G₀^[j] (u N₀) - G₀^[j] (v N₀)| := by
        simpa using UnitAddCircle.dist_coe_le_abs_add_int_sub (G₀^[j] (u N₀)) (G₀^[j] (v N₀)) 0
      exact hle0.trans (habs_step ▸ hsmall j)
  let Φ_lift : CircleDeg1Lift := ⟨⟨Φ, hΦ_mono⟩, hΦ_add_one⟩
  have hΦ_bij : Bijective Φ_lift := ⟨hΦ_inj, Φ_lift.continuous_iff_surjective.mp hΦ_cont⟩
  refine ⟨Φ_lift.toCircle, Φ_lift.isOrientationPreservingCircleHomeo_toCircle hΦ_bij, ?_, ?_⟩
  · rw [← AddCircle.coe_zero, CircleDeg1Lift.toCircle_coe]
    change (Φ 0 : UnitAddCircle) = 0; rw [hΦ_zero, AddCircle.coe_zero]
  · intro z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [← hG₀.semiconj x, CircleDeg1Lift.toCircle_coe, CircleDeg1Lift.toCircle_coe, mNegTwo_coe]
    change (Φ (G₀ x) : UnitAddCircle) = ((-2 * Φ x : ℝ) : UnitAddCircle); rw [hΦ_semiconj]

/-- For each fixed point `x₀` of a positively expansive orientation-reversing degree-`(-2)` circle
covering `g`, there exists a unique orientation-preserving circle homeomorphism `φ` with
`φ x₀ = 0` and `φ ∘ g = mNegTwo ∘ φ`. -/
theorem IsOrientationReversingDegNegTwoCovering.existsUnique_orientationPreserving_conj_mNegTwo
    {g : UnitAddCircle → UnitAddCircle} (hg : IsOrientationReversingDegNegTwoCovering g)
    (hexp : Dynamics.IsPositivelyExpansive g) {x₀ : UnitAddCircle} (hx₀ : g x₀ = x₀) :
    ∃! φ : UnitAddCircle → UnitAddCircle,
      Dynamics.IsOrientationPreservingCircleHomeo φ ∧ φ x₀ = 0 ∧
        ∀ x : UnitAddCircle, φ (g x) = mNegTwo (φ x) := by
  obtain ⟨G, hG, hanti, hper⟩ := hg
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective x₀
  obtain ⟨k₀, hk₀⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (G r₀) r₀).mp
    ((hG.semiconj r₀).trans hx₀)
  let g₀ : UnitAddCircle → UnitAddCircle :=
    fun z ↦ g (z + (r₀ : UnitAddCircle)) - (r₀ : UnitAddCircle)
  let G₀ : ℝ → ℝ := fun t ↦ G (t + r₀) - r₀ - k₀
  have hG₀_lift : Dynamics.IsCircleMapLift G₀ g₀ :=
    ⟨((hG.continuous_lift.comp (continuous_id.add continuous_const)).sub continuous_const).sub
        continuous_const, fun t ↦ by
      change (((G (t + r₀) - r₀) - k₀ : ℝ) : UnitAddCircle) =
        g ((t : UnitAddCircle) + (r₀ : UnitAddCircle)) - (r₀ : UnitAddCircle)
      rw [UnitAddCircle.coe_sub_int, AddCircle.coe_sub, hG.semiconj (t + r₀), AddCircle.coe_add]⟩
  have hG₀_anti : StrictAnti G₀ := fun a b hab ↦ by
    have hab' := hanti (show a + r₀ < b + r₀ by linarith); dsimp [G₀]; linarith
  have hexp_g₀ : Dynamics.IsPositivelyExpansive g₀ :=
    (Dynamics.isPositivelyExpansive_iff_of_homeomorph_compactSpace
      (h := Homeomorph.addRight (r₀ : UnitAddCircle))
      (fun z ↦ by simp [g₀, Homeomorph.addRight])).mpr hexp
  obtain ⟨φ₀, hφ₀_homeo, hφ₀_zero, hφ₀_conj⟩ := exists_conj_of_zero_fixed hG₀_lift hG₀_anti
    (by dsimp [G₀]; rw [zero_add]; linarith)
    (fun t ↦ by dsimp [G₀]; rw [show t + 1 + r₀ = (t + r₀) + 1 by ring, hper]; ring) hexp_g₀
  let φ : UnitAddCircle → UnitAddCircle := fun z ↦ φ₀ (-(r₀ : UnitAddCircle) + z)
  have hφ_homeo : Dynamics.IsOrientationPreservingCircleHomeo φ :=
    hφ₀_homeo.comp (Dynamics.isOrientationPreservingCircleHomeo_addLeft (-(r₀ : UnitAddCircle)))
  have hφ_x₀ : φ (r₀ : UnitAddCircle) = 0 := by dsimp [φ]; rw [neg_add_cancel, hφ₀_zero]
  have hφ_conj : ∀ x : UnitAddCircle, φ (g x) = mNegTwo (φ x) := fun x ↦ by
    dsimp [φ]
    rw [show -(r₀ : UnitAddCircle) + g x = g₀ (-(r₀ : UnitAddCircle) + x) by dsimp [g₀]; abel_nf,
      hφ₀_conj]
  exact ⟨φ, ⟨hφ_homeo, hφ_x₀, hφ_conj⟩, fun ψ ⟨hψ_homeo, hψ_x₀, hψ_conj⟩ ↦
    eq_of_isOrientationPreservingCircleHomeo_conj_mNegTwo hψ_homeo hφ_homeo
      hψ_x₀ hφ_x₀ hψ_conj hφ_conj⟩

/-- Every positively expansive continuous orientation-reversing degree-`(-2)` circle covering `g`
has exactly three fixed points, and for each fixed point `x₀` admits a unique
orientation-preserving circle homeomorphism sending `x₀` to `0` and conjugating `g` to `mNegTwo`.
-/
theorem fixedPoints_and_existsUnique_conj_mNegTwo {g : UnitAddCircle → UnitAddCircle}
    (hg : IsOrientationReversingDegNegTwoCovering g) (hexp : Dynamics.IsPositivelyExpansive g) :
    ({x : UnitAddCircle | g x = x}.Finite ∧ Nat.card {x : UnitAddCircle | g x = x} = 3) ∧
      ∀ x₀ : UnitAddCircle, g x₀ = x₀ →
        ∃! φ : UnitAddCircle → UnitAddCircle,
          Dynamics.IsOrientationPreservingCircleHomeo φ ∧ φ x₀ = 0 ∧
            ∀ x : UnitAddCircle, φ (g x) = mNegTwo (φ x) :=
  ⟨⟨hg.finite_fixedPoints, hg.card_fixedPoints⟩,
    fun _ hx₀ ↦ hg.existsUnique_orientationPreserving_conj_mNegTwo hexp hx₀⟩

/-! ### 2. Preimage arcs of `J₀ = (A, B)` under `mNegTwo` and nesting dichotomy -/

/-- Evaluation of `mNegTwo^[n]` on real representatives:
`mNegTwo^[n] (x : UnitAddCircle) = ((-2) ^ n * x : UnitAddCircle)`. -/
@[simp] theorem mNegTwo_iterate_coe (n : ℕ) (x : ℝ) :
    mNegTwo^[n] (x : UnitAddCircle) = (((-2 : ℝ) ^ n * x : ℝ) : UnitAddCircle) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, mNegTwo_coe, ih, pow_succ]; congr 1; ring

theorem coe_eq_coe_iff_of_mem_Icc_of_mem_Ioo {y z : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    (y : UnitAddCircle) = (z : UnitAddCircle) ↔ y = z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub y z).mp h
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith [hy.1, hz.2])
  have hk2 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hy.2, hz.1])
  have hk0 : (k : ℝ) = 0 := by exact_mod_cast (show k = 0 by omega)
  linarith

theorem coe_mem_circleIoo_iff_of_mem_Icc {A B y : ℝ}
    (hA : 0 < A) (hB : B < 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (y : UnitAddCircle) ∈ Dynamics.circleIoo A B ↔ y ∈ Ioo A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ (Dynamics.mem_circleIoo_iff A B _).mpr ⟨y, h, rfl⟩⟩
  obtain ⟨w, hw, hwy⟩ := (Dynamics.mem_circleIoo_iff A B _).mp h
  exact ((coe_eq_coe_iff_of_mem_Icc_of_mem_Ioo hy ⟨hA.trans hw.1, hw.2.trans hB⟩).mp hwy.symm) ▸ hw

/-- For any decreasing-admissible pair `(kNeg, kPos)`, `0 : UnitAddCircle` does not belong to
`circleIcc (piNegTwo kNeg) (piNegTwo kPos)`. -/
theorem IsDecreasingAdmissible.zero_notMem_circleIcc {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    (0 : UnitAddCircle) ∉ Dynamics.circleIcc (piNegTwo kNeg) (piNegTwo kPos) := by
  rintro ⟨w, hw, hw0⟩; rw [← AddCircle.coe_zero] at hw0
  have heq := (coe_eq_coe_iff_of_mem_Icc_of_mem_Ioo ⟨le_rfl, zero_le_one⟩
    ⟨h.piNegTwo_kNeg_pos.trans_le hw.1, hw.2.trans_lt h.piNegTwo_kPos_lt_one⟩).mp hw0.symm
  linarith [h.piNegTwo_kNeg_pos, hw.1]

/-- For any decreasing-admissible pair `(kNeg, kPos)` and `n : ℕ`, `0 : UnitAddCircle` avoids
`(mNegTwo^[n]) ⁻¹' circleIcc (piNegTwo kNeg) (piNegTwo kPos)`. -/
theorem IsDecreasingAdmissible.zero_notMem_preimage_mNegTwo_iterate_circleIcc
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos) (n : ℕ) :
    (0 : UnitAddCircle) ∉
      (mNegTwo^[n]) ⁻¹' Dynamics.circleIcc (piNegTwo kNeg) (piNegTwo kPos) := by
  intro h0
  rw [mem_preimage, Function.IsFixedPt.iterate mNegTwo_zero n] at h0
  exact h.zero_notMem_circleIcc h0

/-- Every sequence `u ∈ omegaSpace kNeg kPos` has circle address avoiding
`circleIoo (piNegTwo kNeg) (piNegTwo kPos)` when `(kNeg, kPos)` is decreasing-admissible. -/
theorem IsDecreasingAdmissible.circleAddr_notMem_circleIoo_of_mem_omegaSpace
    {kNeg kPos u : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hu : u ∈ omegaSpace kNeg kPos) :
    circleAddr u ∉ Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos) := by
  rw [circleAddr_def, coe_mem_circleIoo_iff_of_mem_Icc h.piNegTwo_kNeg_pos
    h.piNegTwo_kPos_lt_one (piNegTwo_mem_Icc u)]
  rintro ⟨h1, h2⟩
  rcases (mem_omegaSpace_iff_altLe_or_altLe.mp hu) 0 with hle | hge <;>
    rw [shift_zero] at * <;> linarith [piNegTwo_mono ‹_›]

/-- Forward `mNegTwo`-iterates of `[kNeg]` avoid `J₀ = circleIoo (piNegTwo kNeg) (piNegTwo kPos)`.
-/
theorem IsDecreasingAdmissible.mNegTwo_iterate_kNeg_notMem_circleIoo
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos) (n : ℕ) :
    mNegTwo^[n] (piNegTwo kNeg : UnitAddCircle) ∉
      Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos) := by
  rw [← circleAddr_def, mNegTwo_iterate_circleAddr]
  exact h.circleAddr_notMem_circleIoo_of_mem_omegaSpace
    (mapsTo_shift_omegaSpace kNeg kPos n h.isWeakAdmissible.1)

/-- Forward `mNegTwo`-iterates of `[kPos]` avoid `J₀ = circleIoo (piNegTwo kNeg) (piNegTwo kPos)`.
-/
theorem IsDecreasingAdmissible.mNegTwo_iterate_kPos_notMem_circleIoo
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos) (n : ℕ) :
    mNegTwo^[n] (piNegTwo kPos : UnitAddCircle) ∉
      Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos) := by
  rw [← circleAddr_def, mNegTwo_iterate_circleAddr]
  exact h.circleAddr_notMem_circleIoo_of_mem_omegaSpace
    (mapsTo_shift_omegaSpace kNeg kPos n h.isWeakAdmissible.2)

private theorem IsDecreasingAdmissible.shift_endpoint_eq_of_mNegTwo_iterate_eq
    {kNeg kPos u v : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hlt : piNegTwo kNeg < piNegTwo kPos) (hu : u ∈ omegaSpace kNeg kPos)
    (hv : v ∈ omegaSpace kNeg kPos) (hv_mem : piNegTwo v ∈ Ioo (0 : ℝ) 1) {d : ℕ}
    (heq : mNegTwo^[d] (piNegTwo u : UnitAddCircle) = (piNegTwo v : UnitAddCircle)) :
    shift d u = v := by
  rw [← circleAddr_def, mNegTwo_iterate_circleAddr, circleAddr_def] at heq
  exact h.injOn_piNegTwo hlt (mapsTo_shift_omegaSpace kNeg kPos d hu) hv
    ((coe_eq_coe_iff_of_mem_Icc_of_mem_Ioo (piNegTwo_mem_Icc _) hv_mem).mp heq)

theorem IsDecreasingAdmissible.not_mNegTwo_even_endpoint_swap
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hlt : piNegTwo kNeg < piNegTwo kPos) {d : ℕ} (hd : Even d) :
    mNegTwo^[d] (piNegTwo kNeg : UnitAddCircle) ≠ (piNegTwo kPos : UnitAddCircle) ∧
      mNegTwo^[d] (piNegTwo kPos : UnitAddCircle) ≠ (piNegTwo kNeg : UnitAddCircle) := by
  obtain ⟨j, rfl⟩ := hd; have hk_lt := altLt_of_head_one_two h.1 h.2.1
  have hA_Ioo : piNegTwo kNeg ∈ Ioo (0 : ℝ) 1 :=
    ⟨h.piNegTwo_kNeg_pos, hlt.trans h.piNegTwo_kPos_lt_one⟩
  have hB_Ioo : piNegTwo kPos ∈ Ioo (0 : ℝ) 1 :=
    ⟨h.piNegTwo_kNeg_pos.trans hlt, h.piNegTwo_kPos_lt_one⟩
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hs := h.shift_endpoint_eq_of_mNegTwo_iterate_eq hlt
      h.isWeakAdmissible.1 h.isWeakAdmissible.2 hB_Ioo heq
    exact (h.2.2.2 j).1 ⟨by rw [two_mul, hs]; exact hk_lt, by rw [two_mul, hs]; exact altLe_refl _⟩
  · have hs := h.shift_endpoint_eq_of_mNegTwo_iterate_eq hlt
      h.isWeakAdmissible.2 h.isWeakAdmissible.1 hA_Ioo heq
    exact (h.2.2.2 j).2.1
      ⟨by rw [two_mul, hs]; exact altLe_refl _, by rw [two_mul, hs]; exact hk_lt⟩

theorem IsDecreasingAdmissible.not_mNegTwo_odd_endpoint_fix
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hlt : piNegTwo kNeg < piNegTwo kPos) {d : ℕ} (hd : Odd d) :
    mNegTwo^[d] (piNegTwo kNeg : UnitAddCircle) ≠ (piNegTwo kNeg : UnitAddCircle) ∧
      mNegTwo^[d] (piNegTwo kPos : UnitAddCircle) ≠ (piNegTwo kPos : UnitAddCircle) := by
  obtain ⟨j, rfl⟩ := hd; have hk_lt := altLt_of_head_one_two h.1 h.2.1
  have hA_Ioo : piNegTwo kNeg ∈ Ioo (0 : ℝ) 1 :=
    ⟨h.piNegTwo_kNeg_pos, hlt.trans h.piNegTwo_kPos_lt_one⟩
  have hB_Ioo : piNegTwo kPos ∈ Ioo (0 : ℝ) 1 :=
    ⟨h.piNegTwo_kNeg_pos.trans hlt, h.piNegTwo_kPos_lt_one⟩
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hs := h.shift_endpoint_eq_of_mNegTwo_iterate_eq hlt
      h.isWeakAdmissible.1 h.isWeakAdmissible.1 hA_Ioo heq
    exact (h.2.2.2 j).2.2.1 ⟨by rw [hs]; exact altLe_refl _, by rw [hs]; exact hk_lt⟩
  · have hs := h.shift_endpoint_eq_of_mNegTwo_iterate_eq hlt
      h.isWeakAdmissible.2 h.isWeakAdmissible.2 hB_Ioo heq
    exact (h.2.2.2 j).2.2.2 ⟨by rw [hs]; exact hk_lt, by rw [hs]; exact altLe_refl _⟩

/-- Left endpoint of the `m`-th preimage interval of `(A, B)` under `(-2)^n * x - m ∈ (A, B)`. -/
noncomputable def preimageLeft (A B : ℝ) (n : ℕ) (m : ℤ) : ℝ :=
  if Even n then ((m : ℝ) + A) / (2 : ℝ) ^ n else (-(m : ℝ) - B) / (2 : ℝ) ^ n

/-- Right endpoint of the `m`-th preimage interval of `(A, B)` under `(-2)^n * x - m ∈ (A, B)`. -/
noncomputable def preimageRight (A B : ℝ) (n : ℕ) (m : ℤ) : ℝ :=
  if Even n then ((m : ℝ) + B) / (2 : ℝ) ^ n else (-(m : ℝ) - A) / (2 : ℝ) ^ n

theorem preimageLeft_def (A B : ℝ) (n : ℕ) (m : ℤ) :
    preimageLeft A B n m =
      if Even n then ((m : ℝ) + A) / (2 : ℝ) ^ n else (-(m : ℝ) - B) / (2 : ℝ) ^ n := rfl

theorem preimageRight_def (A B : ℝ) (n : ℕ) (m : ℤ) :
    preimageRight A B n m =
      if Even n then ((m : ℝ) + B) / (2 : ℝ) ^ n else (-(m : ℝ) - A) / (2 : ℝ) ^ n := rfl

@[simp] theorem preimageLeft_zero_zero (A B : ℝ) : preimageLeft A B 0 0 = A := by
  simp [preimageLeft_def]

@[simp] theorem preimageRight_zero_zero (A B : ℝ) : preimageRight A B 0 0 = B := by
  simp [preimageRight_def]

theorem preimageRight_sub_preimageLeft (A B : ℝ) (n : ℕ) (m : ℤ) :
    preimageRight A B n m - preimageLeft A B n m = (B - A) / (2 : ℝ) ^ n := by
  dsimp [preimageLeft, preimageRight]; split_ifs <;> ring

theorem preimageLeft_lt_preimageRight {A B : ℝ} (hAB : A < B) (n : ℕ) (m : ℤ) :
    preimageLeft A B n m < preimageRight A B n m := by
  have h := preimageRight_sub_preimageLeft A B n m
  linarith [div_pos (sub_pos.mpr hAB) (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]

private theorem neg_two_pow_eq_ite (n : ℕ) :
    (-2 : ℝ) ^ n = if Even n then (2 : ℝ) ^ n else -(2 : ℝ) ^ n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [← two_mul, pow_mul]
  · have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, pow_succ, pow_mul, pow_succ, pow_mul]; norm_num

theorem neg_two_pow_mul_preimageLeft (A B : ℝ) (n : ℕ) (m : ℤ) :
    (-2 : ℝ) ^ n * preimageLeft A B n m - m = if Even n then A else B := by
  have : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [neg_two_pow_eq_ite]; dsimp [preimageLeft]; split_ifs <;> field_simp <;> ring

theorem neg_two_pow_mul_preimageRight (A B : ℝ) (n : ℕ) (m : ℤ) :
    (-2 : ℝ) ^ n * preimageRight A B n m - m = if Even n then B else A := by
  have : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [neg_two_pow_eq_ite]; dsimp [preimageRight]; split_ifs <;> field_simp <;> ring

theorem mem_Ioo_preimage_iff (A B : ℝ) (n : ℕ) (m : ℤ) (x : ℝ) :
    x ∈ Ioo (preimageLeft A B n m) (preimageRight A B n m) ↔ (-2 : ℝ) ^ n * x - m ∈ Ioo A B := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [neg_two_pow_eq_ite]; dsimp [preimageLeft, preimageRight]
  split_ifs <;> rw [mem_Ioo, mem_Ioo, div_lt_iff₀ hpos, lt_div_iff₀ hpos] <;>
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

theorem mem_Icc_preimage_iff (A B : ℝ) (n : ℕ) (m : ℤ) (x : ℝ) :
    x ∈ Icc (preimageLeft A B n m) (preimageRight A B n m) ↔ (-2 : ℝ) ^ n * x - m ∈ Icc A B := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [neg_two_pow_eq_ite]; dsimp [preimageLeft, preimageRight]
  split_ifs <;> rw [mem_Icc, mem_Icc, div_le_iff₀ hpos, le_div_iff₀ hpos] <;>
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

theorem eq_of_Icc_preimage_inter_nonempty {A B : ℝ} (hA : 0 < A) (hB : B < 1)
    {n : ℕ} {m₁ m₂ : ℤ}
    (hne : (Icc (preimageLeft A B n m₁) (preimageRight A B n m₁) ∩
      Icc (preimageLeft A B n m₂) (preimageRight A B n m₂)).Nonempty) : m₁ = m₂ := by
  obtain ⟨x, hx1, hx2⟩ := hne
  rcases (mem_Icc_preimage_iff A B n m₁ x).mp hx1 with ⟨hx1a, hx1b⟩
  rcases (mem_Icc_preimage_iff A B n m₂ x).mp hx2 with ⟨hx2a, hx2b⟩
  have h1 : (-1 : ℤ) < m₁ - m₂ := by
    exact_mod_cast (show (-1 : ℝ) < ((m₁ - m₂ : ℤ) : ℝ) by push_cast; linarith)
  have h2 : m₁ - m₂ < (1 : ℤ) := by
    exact_mod_cast (show ((m₁ - m₂ : ℤ) : ℝ) < 1 by push_cast; linarith)
  omega

private theorem intCast_notMem_Icc_preimage {A B : ℝ} (hA : 0 < A) (hB : B < 1)
    (n : ℕ) (m k : ℤ) : (k : ℝ) ∉ Icc (preimageLeft A B n m) (preimageRight A B n m) := by
  rw [mem_Icc_preimage_iff]; rintro ⟨h1, h2⟩
  let z : ℤ := (-2 : ℤ) ^ n * k - m
  have hz_eq : (z : ℝ) = (-2 : ℝ) ^ n * k - m := by dsimp [z]; push_cast; ring
  have hz0 : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℝ) < z by linarith)
  have hz1 : z < (1 : ℤ) := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
  omega

theorem Icc_preimage_subset_Ioo_of_inter_Icc {A B : ℝ} (hA : 0 < A) (hB : B < 1)
    {n : ℕ} {m : ℤ}
    (hne : (Icc (preimageLeft A B n m) (preimageRight A B n m) ∩ Icc (0 : ℝ) 1).Nonempty) :
    Icc (preimageLeft A B n m) (preimageRight A B n m) ⊆ Ioo (0 : ℝ) 1 := by
  obtain ⟨x, hx_uv, hx_01⟩ := hne
  have hu_pos : 0 < preimageLeft A B n m := by
    by_contra! hle
    exact intCast_notMem_Icc_preimage hA hB n m 0 (by simp [hle, hx_01.1.trans hx_uv.2])
  have hv_lt : preimageRight A B n m < 1 := by
    by_contra! hge
    exact intCast_notMem_Icc_preimage hA hB n m 1 (by simp [hx_uv.1.trans hx_01.2, hge])
  exact fun y hy ↦ ⟨hu_pos.trans_le hy.1, hy.2.trans_lt hv_lt⟩

theorem nested_or_disjoint_preimage_intervals {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    (a b : ℕ) (ma mb : ℤ) :
    let A := piNegTwo kNeg; let B := piNegTwo kPos
    Ioo (preimageLeft A B a ma) (preimageRight A B a ma) ⊆
        Ioo (preimageLeft A B b mb) (preimageRight A B b mb) ∨
      Ioo (preimageLeft A B b mb) (preimageRight A B b mb) ⊆
        Ioo (preimageLeft A B a ma) (preimageRight A B a ma) ∨
      Disjoint (Icc (preimageLeft A B a ma) (preimageRight A B a ma))
        (Icc (preimageLeft A B b mb) (preimageRight A B b mb)) := by
  wlog hab_ord : a ≤ b generalizing a b ma mb
  · rcases this b a mb ma (by omega) with h1 | h2 | h3
    exacts [Or.inr (Or.inl h1), Or.inl h2, Or.inr (Or.inr h3.symm)]
  set A := piNegTwo kNeg; set B := piNegTwo kPos
  have hA := h.piNegTwo_kNeg_pos; have hB := h.piNegTwo_kPos_lt_one
  set ua := preimageLeft A B a ma; set va := preimageRight A B a ma
  set ub := preimageLeft A B b mb; set vb := preimageRight A B b mb
  have huva := preimageLeft_lt_preimageRight hlt a ma
  have huvb := preimageLeft_lt_preimageRight hlt b mb
  rcases eq_or_lt_of_le hab_ord with rfl | hab_lt
  · by_cases hm : ma = mb
    · subst hm; exact Or.inl Subset.rfl
    · refine Or.inr (Or.inr (Set.disjoint_iff_inter_eq_empty.mpr ?_))
      by_contra hne
      exact hm (eq_of_Icc_preimage_inter_nonempty hA hB (nonempty_iff_ne_empty.mpr hne))
  · let d : ℕ := b - a; have hba : b = d + a := by omega
    by_cases hover : (Ioo ua va ∩ Ioo ub vb).Nonempty
    · obtain ⟨w, hwa, hwb⟩ := hover
      by_cases hsub : Ioo ub vb ⊆ Ioo ua va
      · exact Or.inr (Or.inl hsub)
      · exfalso
        have hend_in : ua ∈ Ioo ub vb ∨ va ∈ Ioo ub vb := by
          by_contra! hnot; refine hsub fun z hz ↦ ⟨?_, ?_⟩
          · by_contra! hza; exact (hnot.1 ⟨lt_of_lt_of_le hz.1 hza, hwa.1.trans hwb.2⟩).elim
          · by_contra! haz; exact (hnot.2 ⟨hwb.1.trans hwa.2, lt_of_le_of_lt haz hz.2⟩).elim
        have hreach : ∀ e : ℝ, ((-2 : ℝ) ^ a * e - ma = A ∨ (-2 : ℝ) ^ a * e - ma = B) →
            e ∈ Ioo ub vb → False := fun e he heb ↦ by
          have hm_b : mNegTwo^[b] (e : UnitAddCircle) ∈ Dynamics.circleIoo A B := by
            rw [mNegTwo_iterate_coe]
            exact (Dynamics.mem_circleIoo_iff A B _).mpr ⟨(-2 : ℝ) ^ b * e - mb,
              (mem_Ioo_preimage_iff A B b mb e).mp heb, UnitAddCircle.coe_sub_int _ mb⟩
          have hm_a : ∀ E : ℝ, (-2 : ℝ) ^ a * e - ma = E →
              mNegTwo^[a] (e : UnitAddCircle) = (E : UnitAddCircle) := fun E hE ↦ by
            rw [mNegTwo_iterate_coe, ← hE]; exact (UnitAddCircle.coe_sub_int _ ma).symm
          rw [hba, Function.iterate_add_apply] at hm_b
          rcases he with hEA | hEB
          · rw [hm_a A hEA] at hm_b; exact h.mNegTwo_iterate_kNeg_notMem_circleIoo d hm_b
          · rw [hm_a B hEB] at hm_b; exact h.mNegTwo_iterate_kPos_notMem_circleIoo d hm_b
        rcases hend_in with hua | hva
        · exact hreach ua (by rw [neg_two_pow_mul_preimageLeft]; split_ifs <;> simp) hua
        · exact hreach va (by rw [neg_two_pow_mul_preimageRight]; split_ifs <;> simp) hva
    · refine Or.inr (Or.inr ?_); by_contra hnot_disj
      obtain ⟨x, hxa, hxb⟩ := Set.not_disjoint_iff.mp hnot_disj
      have hsep : va ≤ ub ∨ vb ≤ ua := by
        by_contra! hmid
        have hlt_m : max ua ub < min va vb := lt_min (max_lt huva hmid.1) (max_lt hmid.2 huvb)
        exact hover ⟨(max ua ub + min va vb) / 2,
          ⟨by linarith [le_max_left ua ub], by linarith [min_le_left va vb]⟩,
          ⟨by linarith [le_max_right ua ub], by linarith [min_le_right va vb]⟩⟩
      have hx_cases : (x = va ∧ x = ub) ∨ (x = ua ∧ x = vb) :=
        hsep.elim (fun _ ↦ Or.inl ⟨by linarith [hxa.2, hxb.1], by linarith [hxa.2, hxb.1]⟩)
          (fun _ ↦ Or.inr ⟨by linarith [hxa.1, hxb.2], by linarith [hxa.1, hxb.2]⟩)
      have hd_step : ∀ Ea Eb : ℝ, (-2 : ℝ) ^ a * x - ma = Ea → (-2 : ℝ) ^ b * x - mb = Eb →
          mNegTwo^[d] (Ea : UnitAddCircle) = (Eb : UnitAddCircle) := fun Ea Eb hEa hEb ↦ by
        have h1 : mNegTwo^[a] (x : UnitAddCircle) = (Ea : UnitAddCircle) := by
          rw [mNegTwo_iterate_coe, ← hEa]; exact (UnitAddCircle.coe_sub_int _ ma).symm
        have h2 : mNegTwo^[b] (x : UnitAddCircle) = (Eb : UnitAddCircle) := by
          rw [mNegTwo_iterate_coe, ← hEb]; exact (UnitAddCircle.coe_sub_int _ mb).symm
        rw [← h1, ← Function.iterate_add_apply, ← hba, h2]
      have hLA := neg_two_pow_mul_preimageLeft A B a ma
      have hRA := neg_two_pow_mul_preimageRight A B a ma
      have hLB := neg_two_pow_mul_preimageLeft A B b mb
      have hRB := neg_two_pow_mul_preimageRight A B b mb
      rcases Nat.even_or_odd a with hea | hoa <;> rcases Nat.even_or_odd b with heb | hob
      · have hed : Even d := by
          obtain ⟨ka, rfl⟩ := hea; obtain ⟨kb, rfl⟩ := heb; exact ⟨kb - ka, by omega⟩
        simp only [hea, heb, ↓reduceIte] at hLA hRA hLB hRB
        rcases hx_cases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · exact (h.not_mNegTwo_even_endpoint_swap hlt hed).2 (hd_step B A (hx1 ▸ hRA) (hx2 ▸ hLB))
        · exact (h.not_mNegTwo_even_endpoint_swap hlt hed).1 (hd_step A B (hx1 ▸ hLA) (hx2 ▸ hRB))
      · have hod : Odd d := by
          obtain ⟨ka, rfl⟩ := hea; obtain ⟨kb, rfl⟩ := hob; exact ⟨kb - ka, by omega⟩
        have hnob := Nat.not_even_iff_odd.mpr hob
        simp only [hea, hnob, ↓reduceIte] at hLA hRA hLB hRB
        rcases hx_cases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · exact (h.not_mNegTwo_odd_endpoint_fix hlt hod).2 (hd_step B B (hx1 ▸ hRA) (hx2 ▸ hLB))
        · exact (h.not_mNegTwo_odd_endpoint_fix hlt hod).1 (hd_step A A (hx1 ▸ hLA) (hx2 ▸ hRB))
      · have hod : Odd d := by
          obtain ⟨ka, rfl⟩ := hoa; obtain ⟨kb, rfl⟩ := heb; exact ⟨kb - ka - 1, by omega⟩
        have hnoa := Nat.not_even_iff_odd.mpr hoa
        simp only [hnoa, heb, ↓reduceIte] at hLA hRA hLB hRB
        rcases hx_cases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · exact (h.not_mNegTwo_odd_endpoint_fix hlt hod).1 (hd_step A A (hx1 ▸ hRA) (hx2 ▸ hLB))
        · exact (h.not_mNegTwo_odd_endpoint_fix hlt hod).2 (hd_step B B (hx1 ▸ hLA) (hx2 ▸ hRB))
      · have hed : Even d := by
          obtain ⟨ka, rfl⟩ := hoa; obtain ⟨kb, rfl⟩ := hob; exact ⟨kb - ka, by omega⟩
        have hnoa := Nat.not_even_iff_odd.mpr hoa; have hnob := Nat.not_even_iff_odd.mpr hob
        simp only [hnoa, hnob, ↓reduceIte] at hLA hRA hLB hRB
        rcases hx_cases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · exact (h.not_mNegTwo_even_endpoint_swap hlt hed).1 (hd_step A B (hx1 ▸ hRA) (hx2 ▸ hLB))
        · exact (h.not_mNegTwo_even_endpoint_swap hlt hed).2 (hd_step B A (hx1 ▸ hLA) (hx2 ▸ hRB))

private theorem preimageEndpoint_notMem_circleIoo {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hB : B < 1) (n : ℕ) (m : ℤ) :
    mNegTwo^[n] (preimageLeft A B n m : UnitAddCircle) ∉ Dynamics.circleIoo A B ∧
      mNegTwo^[n] (preimageRight A B n m : UnitAddCircle) ∉ Dynamics.circleIoo A B := by
  have hnotA : (A : UnitAddCircle) ∉ Dynamics.circleIoo A B := by
    rw [coe_mem_circleIoo_iff_of_mem_Icc hA hB ⟨hA.le, hAB.trans hB.le⟩]; simp
  have hnotB : (B : UnitAddCircle) ∉ Dynamics.circleIoo A B := by
    rw [coe_mem_circleIoo_iff_of_mem_Icc hA hB ⟨(hA.trans_le hAB).le, hB.le⟩]; simp
  refine ⟨?_, ?_⟩
  · rw [mNegTwo_iterate_coe, ← UnitAddCircle.coe_sub_int ((-2 : ℝ) ^ n * preimageLeft A B n m) m,
      neg_two_pow_mul_preimageLeft]; split_ifs <;> assumption
  · rw [mNegTwo_iterate_coe, ← UnitAddCircle.coe_sub_int ((-2 : ℝ) ^ n * preimageRight A B n m) m,
      neg_two_pow_mul_preimageRight]; split_ifs <;> assumption

theorem exists_preimage_interval_of_mem_Ioo {A B : ℝ} (hA : 0 < A) (hAB : A < B)
    (hB : B < 1) {n : ℕ} {x : ℝ} (hx01 : x ∈ Ioo (0 : ℝ) 1)
    (hxJ : mNegTwo^[n] (x : UnitAddCircle) ∈ Dynamics.circleIoo A B) :
    ∃ m : ℤ, x ∈ Ioo (preimageLeft A B n m) (preimageRight A B n m) ∧
      Icc (preimageLeft A B n m) (preimageRight A B n m) ⊆ Ioo (0 : ℝ) 1 ∧
      connectedComponentIn
        {y ∈ Ioo (0 : ℝ) 1 | mNegTwo^[n] (y : UnitAddCircle) ∈ Dynamics.circleIoo A B} x =
          Ioo (preimageLeft A B n m) (preimageRight A B n m) := by
  rw [mNegTwo_iterate_coe] at hxJ
  obtain ⟨w, hw, hwx⟩ := (Dynamics.mem_circleIoo_iff A B _).mp hxJ
  obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((-2 : ℝ) ^ n * x) w).mp hwx.symm
  have hx_mem : x ∈ Ioo (preimageLeft A B n m) (preimageRight A B n m) :=
    (mem_Ioo_preimage_iff A B n m x).mpr
      (by rw [show (-2 : ℝ) ^ n * x - m = w by linarith]; exact hw)
  have hsub_01 : Icc (preimageLeft A B n m) (preimageRight A B n m) ⊆ Ioo (0 : ℝ) 1 :=
    Icc_preimage_subset_Ioo_of_inter_Icc hA hB ⟨x, Ioo_subset_Icc_self hx_mem,
      Ioo_subset_Icc_self hx01⟩
  let P : Set ℝ := {y ∈ Ioo (0 : ℝ) 1 | mNegTwo^[n] (y : UnitAddCircle) ∈ Dynamics.circleIoo A B}
  have hIoo_P : Ioo (preimageLeft A B n m) (preimageRight A B n m) ⊆ P := fun y hy ↦
    ⟨hsub_01 (Ioo_subset_Icc_self hy), by
      rw [mNegTwo_iterate_coe]; exact (Dynamics.mem_circleIoo_iff A B _).mpr
        ⟨(-2 : ℝ) ^ n * y - m, (mem_Ioo_preimage_iff A B n m y).mp hy,
          UnitAddCircle.coe_sub_int _ m⟩⟩
  obtain ⟨hend1, hend2⟩ := preimageEndpoint_notMem_circleIoo hA hAB.le hB n m
  refine ⟨m, hx_mem, hsub_01, Subset.antisymm (fun z hz ↦ ?_)
    (isPreconnected_Ioo.subset_connectedComponentIn hx_mem hIoo_P)⟩
  have hx_C := mem_connectedComponentIn (hIoo_P hx_mem)
  refine ⟨by by_contra! hzu; exact hend1 (connectedComponentIn_subset P x
      (isPreconnected_connectedComponentIn.Icc_subset hz hx_C ⟨hzu, hx_mem.1.le⟩)).2,
    by by_contra! hzv; exact hend2 (connectedComponentIn_subset P x
      (isPreconnected_connectedComponentIn.Icc_subset hx_C hz ⟨hx_mem.2.le, hzv⟩)).2⟩

private theorem exists_preimage_circleIoo_of_mem {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {n : ℕ} {z : UnitAddCircle}
    (hz : z ∈ (mNegTwo^[n]) ⁻¹' Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos)) :
    ∃ m : ℤ,
      Icc (preimageLeft (piNegTwo kNeg) (piNegTwo kPos) n m)
        (preimageRight (piNegTwo kNeg) (piNegTwo kPos) n m) ⊆ Ioo (0 : ℝ) 1 ∧
      connectedComponentIn
        ((mNegTwo^[n]) ⁻¹' Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos)) z =
          Dynamics.circleIoo (preimageLeft (piNegTwo kNeg) (piNegTwo kPos) n m)
            (preimageRight (piNegTwo kNeg) (piNegTwo kPos) n m) := by
  set A := piNegTwo kNeg; set B := piNegTwo kPos
  have hA := h.piNegTwo_kNeg_pos; have hB := h.piNegTwo_kPos_lt_one
  have hz_ne0 : z ≠ 0 := fun h0 ↦ h.zero_notMem_preimage_mNegTwo_iterate_circleIcc n
    (Dynamics.circleIoo_subset_circleIcc A B (h0 ▸ hz))
  let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  have hx_Ico : x ∈ Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2
  have hx_coe : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
  have hx_pos : 0 < x := lt_of_le_of_ne hx_Ico.1 fun h0 ↦
    hz_ne0 (by rw [← hx_coe, ← h0, AddCircle.coe_zero])
  obtain ⟨m, hx_mem, hsub_01, _⟩ := exists_preimage_interval_of_mem_Ioo hA hlt hB
    ⟨hx_pos, hx_Ico.2⟩ (hx_coe.symm ▸ hz)
  set u := preimageLeft A B n m; set v := preimageRight A B n m
  let Qn : Set UnitAddCircle := (mNegTwo^[n]) ⁻¹' Dynamics.circleIoo A B
  have hsub_Qn : Dynamics.circleIoo u v ⊆ Qn := by
    rintro _ ⟨y, hy, rfl⟩; change mNegTwo^[n] (y : UnitAddCircle) ∈ Dynamics.circleIoo A B
    rw [mNegTwo_iterate_coe]; exact (Dynamics.mem_circleIoo_iff A B _).mpr
      ⟨(-2 : ℝ) ^ n * y - m, (mem_Ioo_preimage_iff A B n m y).mp hy, UnitAddCircle.coe_sub_int _ m⟩
  have hz_in : z ∈ Dynamics.circleIoo u v :=
    (Dynamics.mem_circleIoo_iff u v z).mpr ⟨x, hx_mem, hx_coe⟩
  refine ⟨m, hsub_01, Subset.antisymm (fun w hw ↦ ?_)
    ((isPreconnected_Ioo.image _ (AddCircle.continuous_mk' 1).continuousOn
      ).subset_connectedComponentIn hz_in hsub_Qn)⟩
  by_contra hw_not
  obtain ⟨hend1, hend2⟩ := preimageEndpoint_notMem_circleIoo hA hlt.le hB n m
  have hcov : connectedComponentIn Qn z ⊆ Dynamics.circleIoo u v ∪ (Dynamics.circleIcc u v)ᶜ := by
    intro p hp; by_cases hp_Icc : p ∈ Dynamics.circleIcc u v
    · obtain ⟨t, ht, rfl⟩ := (Dynamics.mem_circleIcc_iff u v p).mp hp_Icc
      have hp_Qn : (t : UnitAddCircle) ∈ Qn := connectedComponentIn_subset Qn z hp
      have htu : t ≠ u := by rintro rfl; exact hend1 hp_Qn
      have htv : t ≠ v := by rintro rfl; exact hend2 hp_Qn
      exact Or.inl ((Dynamics.mem_circleIoo_iff u v _).mpr
        ⟨t, ⟨lt_of_le_of_ne ht.1 htu.symm, lt_of_le_of_ne ht.2 htv⟩, rfl⟩)
    · exact Or.inr hp_Icc
  obtain ⟨q, _, hq1, hq2⟩ := isPreconnected_connectedComponentIn
    (Dynamics.circleIoo u v) (Dynamics.circleIcc u v)ᶜ
    (Dynamics.isOpen_circleIoo u v) (Dynamics.isClosed_circleIcc u v).isOpen_compl hcov
    ⟨z, mem_connectedComponentIn hz, hz_in⟩ ⟨w, hw, (hcov hw).resolve_left hw_not⟩
  exact hq2 (Dynamics.circleIoo_subset_circleIcc u v hq1)

/-- **Interval nesting or disjoint-closure dichotomy**: for a decreasing-admissible pair
`(kNeg, kPos)`, any two connected components of the `(0, 1)` preimages of
`J₀ = circleIoo (piNegTwo kNeg) (piNegTwo kPos)` under `mNegTwo^[a]` and `mNegTwo^[b]` either have
one contained in the other or have disjoint closures in `ℝ`. -/
theorem IsDecreasingAdmissible.nested_or_disjoint_closure_connectedComponentIn_Ioo
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos) (a b : ℕ) (x y : ℝ) :
    let J₀ := Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos)
    let Pa := {t ∈ Ioo (0 : ℝ) 1 | mNegTwo^[a] (t : UnitAddCircle) ∈ J₀}
    let Pb := {t ∈ Ioo (0 : ℝ) 1 | mNegTwo^[b] (t : UnitAddCircle) ∈ J₀}
    connectedComponentIn Pa x ⊆ connectedComponentIn Pb y ∨
      connectedComponentIn Pb y ⊆ connectedComponentIn Pa x ∨
      Disjoint (closure (connectedComponentIn Pa x)) (closure (connectedComponentIn Pb y)) := by
  intro J₀ Pa Pb; by_cases hlt : piNegTwo kNeg < piNegTwo kPos
  · by_cases hxa : x ∈ Pa
    · by_cases hyb : y ∈ Pb
      · obtain ⟨ma, _, _, hCa⟩ := exists_preimage_interval_of_mem_Ioo
          h.piNegTwo_kNeg_pos hlt h.piNegTwo_kPos_lt_one hxa.1 hxa.2
        obtain ⟨mb, _, _, hCb⟩ := exists_preimage_interval_of_mem_Ioo
          h.piNegTwo_kNeg_pos hlt h.piNegTwo_kPos_lt_one hyb.1 hyb.2
        rw [hCa, hCb, closure_Ioo (preimageLeft_lt_preimageRight hlt a ma).ne,
          closure_Ioo (preimageLeft_lt_preimageRight hlt b mb).ne]
        exact nested_or_disjoint_preimage_intervals h hlt a b ma mb
      · rw [connectedComponentIn_eq_empty hyb]; exact Or.inr (Or.inl (empty_subset _))
    · rw [connectedComponentIn_eq_empty hxa]; exact Or.inl (empty_subset _)
  · have hPa : Pa = ∅ := by ext t; simp [Pa, J₀, Dynamics.circleIoo_eq_empty_of_le (not_lt.mp hlt)]
    rw [hPa, connectedComponentIn_eq_empty (notMem_empty x)]; exact Or.inl (empty_subset _)

/-- **Circle nesting or disjoint-closure dichotomy**: for a decreasing-admissible pair
`(kNeg, kPos)`, any two connected components `J_a` and `J_b` of `(mNegTwo^[a]) ⁻¹' J₀` and
`(mNegTwo^[b]) ⁻¹' J₀` on `UnitAddCircle` (where `J₀ = circleIoo (piNegTwo kNeg) (piNegTwo kPos)`)
either satisfy `J_a ⊆ J_b`, `J_b ⊆ J_a`, or `Disjoint (closure J_a) (closure J_b)`. -/
theorem IsDecreasingAdmissible.nested_or_disjoint_closure_connectedComponentIn
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (a b : ℕ) (x y : UnitAddCircle) :
    let J₀ := Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos)
    connectedComponentIn ((mNegTwo^[a]) ⁻¹' J₀) x ⊆
        connectedComponentIn ((mNegTwo^[b]) ⁻¹' J₀) y ∨
      connectedComponentIn ((mNegTwo^[b]) ⁻¹' J₀) y ⊆
        connectedComponentIn ((mNegTwo^[a]) ⁻¹' J₀) x ∨
      Disjoint (closure (connectedComponentIn ((mNegTwo^[a]) ⁻¹' J₀) x))
        (closure (connectedComponentIn ((mNegTwo^[b]) ⁻¹' J₀) y)) := by
  intro J₀; by_cases hlt : piNegTwo kNeg < piNegTwo kPos
  · by_cases hxa : x ∈ (mNegTwo^[a]) ⁻¹' J₀
    · by_cases hyb : y ∈ (mNegTwo^[b]) ⁻¹' J₀
      · obtain ⟨ma, hsub_a, hCa⟩ := exists_preimage_circleIoo_of_mem h hlt hxa
        obtain ⟨mb, hsub_b, hCb⟩ := exists_preimage_circleIoo_of_mem h hlt hyb
        rw [hCa, hCb,
          Dynamics.closure_circleIoo_eq_circleIcc (preimageLeft_lt_preimageRight hlt a ma),
          Dynamics.closure_circleIoo_eq_circleIcc (preimageLeft_lt_preimageRight hlt b mb)]
        rcases nested_or_disjoint_preimage_intervals h hlt a b ma mb with h1 | h2 | hdisj
        · exact Or.inl (image_mono h1)
        · exact Or.inr (Or.inl (image_mono h2))
        · refine Or.inr (Or.inr (Set.disjoint_left.mpr fun w hwa hwb ↦ ?_))
          obtain ⟨ta, hta, rfl⟩ := (Dynamics.mem_circleIcc_iff _ _ w).mp hwa
          obtain ⟨tb, htb, htab⟩ := (Dynamics.mem_circleIcc_iff _ _ _).mp hwb
          have hteq := UnitAddCircle.injOn_coe_Ico 0
            ⟨(hsub_a hta).1.le, by linarith [(hsub_a hta).2]⟩
            ⟨(hsub_b htb).1.le, by linarith [(hsub_b htb).2]⟩ htab.symm
          exact Set.disjoint_left.mp hdisj hta (hteq ▸ htb)
      · rw [connectedComponentIn_eq_empty hyb]; exact Or.inr (Or.inl (empty_subset _))
    · rw [connectedComponentIn_eq_empty hxa]; exact Or.inl (empty_subset _)
  · rw [show J₀ = ∅ from Dynamics.circleIoo_eq_empty_of_le (not_lt.mp hlt), preimage_empty,
      connectedComponentIn_eq_empty (notMem_empty x)]
    exact Or.inl (empty_subset _)

end Papers.arxiv_2610_03327
