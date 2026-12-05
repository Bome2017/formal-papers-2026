module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.Simplex.Divergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2606_21363.SimplexHalfspaceVolume

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Varsi's Simplex-Halfspace Slicing Algorithm and Exact Rational DP

Geometric slicing identity and linear-time dynamic program computing the exact rational value of
`simplexHalfFrac w` for arbitrary rational weights `w` (`arXiv:2606.21363v1`, proved under standard
Lean axioms):

1. Opposite-sign slicing step (`simplexHalfFrac_slice_zero_one`): splitting `halfSimplexSet w`
   along the `w = 0` hyperplane via two triangular affine maps (`sliceEquivZero`, `sliceEquivOne`)
   with upper-triangular determinants `1 - θ` and `θ`.
2. Varsi's recursive formula `varsiRec` and `O(|neg| · |pos|)` rational dynamic program `varsiDP`,
   proved equal (`varsiDP_eq_varsiRec`) and equal to `simplexHalfFrac w`
   (`simplexHalfFrac_eq_varsiDP`).

## Main declarations

* `simplexHalfFrac_slice_zero_one`: Varsi slicing identity for opposite-sign weights
  `w 0 < 0 < w 1`.
* `varsiRec`, `varsiRow`, `varsiTable`, `varsiDP`: exact rational recurrence and DP table.
* `varsiDP_eq_varsiRec`, `simplexHalfFrac_eq_varsiDP`: exact rational evaluation of
  `simplexHalfFrac`.

## Source correspondence (`skeleton.tex`)

* `\label{thm:zombie}` (2), `\label{cor:zombies-cronin}` (2), `\label{tab:zombie-fractions}`:
  computes the exact rational asymptotic volume ratio `1 - z_∞` for `ValenceSchema` coefficients.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Pointwise Topology

namespace Papers.arxiv_2606_21363

/-! ### Section 1: Opposite-Sign Simplex-Halfspace Slicing Identity -/

section SimplexSlicing

private lemma volume_real_affineEquiv_image {k : ℕ} (f : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ))
    (S : Set (Fin k → ℝ)) :
    MeasureTheory.Measure.real MeasureTheory.volume (f '' S) =
      |LinearMap.det (f.linear : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))| *
        MeasureTheory.Measure.real MeasureTheory.volume S := by
  have hfeq : ∀ u : Fin k → ℝ, f u = f 0 + f.linear u := fun u ↦ by
    have h := f.toAffineMap.linear_apply_vsub u 0
    simp only [AffineEquiv.coe_toAffineMap, vsub_eq_sub, sub_zero] at h
    exact eq_add_of_sub_eq' h.symm
  have himg : f '' S = f 0 +ᵥ (f.linear.symm ⁻¹' S) := by
    ext x; simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_preimage, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨f.linear y, by simpa using hy, hyx ▸ (hfeq y).symm⟩,
      fun ⟨v, hv, hvx⟩ ↦ ⟨f.linear.symm v, hv, by rw [hfeq, LinearEquiv.apply_symm_apply, hvx]⟩⟩
  rw [Measure.real_def, Measure.real_def, himg, measure_vadd,
    Measure.addHaar_preimage_linearEquiv volume f.linear.symm S, LinearEquiv.symm_symm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private noncomputable def sliceMapZero {m : ℕ} (θ : ℝ) :
    (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun u := fun i ↦ if i = 0 then (1 - θ) * u 0 else u i
  map_add' u v := funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]; ring
  map_smul' r u := funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]; ring

private noncomputable def sliceEquivZero {m : ℕ} {θ : ℝ} (hθ1 : 1 - θ ≠ 0) :
    (Fin (m + 1) → ℝ) ≃ᵃ[ℝ] (Fin (m + 1) → ℝ) :=
  let invMap : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun x i ↦ if i = 0 then x 0 / (1 - θ) else x i
      map_add' := fun x y ↦ funext fun i ↦ by
        by_cases hi : i = 0 <;> simp [hi, add_div]
      map_smul' := fun r x ↦ funext fun i ↦ by
        by_cases hi : i = 0 <;> simp [hi]; ring }
  (LinearEquiv.ofLinearMap (sliceMapZero θ) invMap
    (LinearMap.ext fun x ↦ funext fun i ↦ by
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply, sliceMapZero, invMap,
        LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hi : i = 0
      · simp [hi, mul_div_cancel₀ _ hθ1]
      · simp [hi])
    (LinearMap.ext fun u ↦ funext fun i ↦ by
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply, sliceMapZero, invMap,
        LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hi : i = 0
      · simp [hi, mul_div_cancel_left₀ _ hθ1]
      · simp [hi])).toAffineEquiv

private noncomputable def sliceMapOneLin {m : ℕ} (θ : ℝ) :
    (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun u := fun i ↦ if i = 0 then θ * u 0 - (1 - θ) * ∑ l : Fin m, u l.succ else u i
  map_add' u v := funext fun i ↦ by
    by_cases hi : i = 0 <;> simp [hi, Finset.sum_add_distrib]; ring
  map_smul' r u := funext fun i ↦ by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      calc
        θ * (r * u 0) - (1 - θ) * ∑ l : Fin m, (r * u l.succ)
          = r * (θ * u 0) - (1 - θ) * (r * ∑ l : Fin m, u l.succ) := by
              rw [← Finset.mul_sum]; ring
        _ = r * (θ * u 0 - (1 - θ) * ∑ l : Fin m, u l.succ) := by ring
    · simp [hi]

private noncomputable def sliceMapOneLinInv {m : ℕ} (θ : ℝ) :
    (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun x := fun i ↦ if i = 0 then (x 0 + (1 - θ) * ∑ l : Fin m, x l.succ) / θ else x i
  map_add' x y := funext fun i ↦ by
    by_cases hi : i = 0 <;> simp [hi, Finset.sum_add_distrib]; ring
  map_smul' r x := funext fun i ↦ by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      calc
        (r * x 0 + (1 - θ) * ∑ l : Fin m, (r * x l.succ)) / θ
          = (r * x 0 + (1 - θ) * (r * ∑ l : Fin m, x l.succ)) / θ := by rw [← Finset.mul_sum]
        _ = r * ((x 0 + (1 - θ) * ∑ l : Fin m, x l.succ) / θ) := by ring
    · simp [hi]

private noncomputable def sliceEquivOne {m : ℕ} {θ : ℝ} (hθ0 : θ ≠ 0) :
    (Fin (m + 1) → ℝ) ≃ᵃ[ℝ] (Fin (m + 1) → ℝ) :=
  let lin : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    LinearEquiv.ofLinearMap (sliceMapOneLin θ) (sliceMapOneLinInv θ)
      (LinearMap.ext fun x ↦ funext fun i ↦ by
        dsimp only [LinearMap.comp_apply, LinearMap.id_apply, sliceMapOneLin, sliceMapOneLinInv,
          LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hi : i = 0
        · subst hi
          simp only [↓reduceIte, Fin.succ_ne_zero]
          field_simp [hθ0]; ring
        · simp [hi])
      (LinearMap.ext fun u ↦ funext fun i ↦ by
        dsimp only [LinearMap.comp_apply, LinearMap.id_apply, sliceMapOneLin, sliceMapOneLinInv,
          LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hi : i = 0
        · subst hi
          simp only [↓reduceIte, Fin.succ_ne_zero]
          field_simp [hθ0]; ring
        · simp [hi])
  let c : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then 1 - θ else 0
  let cinv : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then -(1 - θ) / θ else 0
  { toFun := fun u ↦ lin u + c
    invFun := fun x ↦ lin.symm x + cinv
    left_inv := fun u ↦ by
      dsimp only
      rw [map_add, lin.symm_apply_apply]
      ext i
      rw [Pi.add_apply, Pi.add_apply]
      change u i + sliceMapOneLinInv θ c i + cinv i = u i
      by_cases hi : i = 0
      · subst hi
        have hsum : ∑ l : Fin m, c l.succ = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [c, Fin.succ_ne_zero]
        dsimp only [sliceMapOneLinInv, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [↓reduceIte, hsum, mul_zero, add_zero, c, cinv]
        field_simp [hθ0]; ring
      · dsimp only [sliceMapOneLinInv, LinearMap.coe_mk, AddHom.coe_mk, c, cinv]
        simp [hi]
    right_inv := fun x ↦ by
      dsimp only
      rw [map_add, lin.apply_symm_apply]
      ext i
      rw [Pi.add_apply, Pi.add_apply]
      change x i + sliceMapOneLin θ cinv i + c i = x i
      by_cases hi : i = 0
      · subst hi
        have hsum : ∑ l : Fin m, cinv l.succ = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [cinv, Fin.succ_ne_zero]
        dsimp only [sliceMapOneLin, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [↓reduceIte, hsum, mul_zero, sub_zero, c, cinv]
        field_simp [hθ0]; ring
      · dsimp only [sliceMapOneLin, LinearMap.coe_mk, AddHom.coe_mk, c, cinv]
        simp [hi]
    linear := lin
    map_vadd' := fun p v ↦ by
      dsimp only [vadd_eq_add]
      change lin (v + p) + c = lin v + (lin p + c)
      rw [map_add]; abel }

private lemma det_upper_update_zero {m : ℕ} (L : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))
    (c : ℝ) (hc : L (Pi.single 0 1) 0 = c)
    (hcol0 : ∀ i : Fin (m + 1), i ≠ 0 → L (Pi.single 0 1) i = 0)
    (hother : ∀ j : Fin (m + 1), j ≠ 0 → ∀ i : Fin (m + 1), i ≠ 0 →
      L (Pi.single j 1) i = if i = j then 1 else 0) :
    LinearMap.det L = c := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin (m + 1))) (Pi.basisFun ℝ (Fin (m + 1))) L
  have hMij : ∀ i j : Fin (m + 1), M i j = L (Pi.single j 1) i := fun i j ↦ by simp [M]
  have hupper : M.IsUpperTriangular := by
    intro i j hij
    rw [hMij i j]
    have hij' : j < i := by simpa using hij
    have hi0 : i ≠ 0 := fun h ↦ by subst h; exact not_lt_zero hij'
    by_cases hj0 : j = 0
    · subst hj0; exact hcol0 i hi0
    · simp [hother j hj0 i hi0, ne_of_gt hij']
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin (m + 1))) L]
  change M.det = c
  rw [Matrix.det_of_isUpperTriangular hupper, Fin.prod_univ_succ, hMij 0 0, hc]
  have htail : ∏ i : Fin m, M i.succ i.succ = 1 := Finset.prod_eq_one fun i _ ↦ by
    rw [hMij i.succ i.succ, hother i.succ (Fin.succ_ne_zero i) i.succ (Fin.succ_ne_zero i)]
    simp
  rw [htail, mul_one]

/-- **Varsi Slicing Step (Indices `0` and `1`)**: if `w 0 < 0` and `0 < w 1`, then with
`θ = w 1 / (w 1 - w 0)`,
`simplexHalfFrac w = (1 - θ) * simplexHalfFrac (Function.update w 1 0) + θ * simplexHalfFrac
(Function.update w 0 0)`. -/
theorem simplexHalfFrac_slice_zero_one {m : ℕ} (w : Fin (m + 2) → ℝ)
    (hw0 : w 0 < 0) (hw1 : 0 < w 1) :
    let θ : ℝ := w 1 / (w 1 - w 0)
    simplexHalfFrac w =
      (1 - θ) * simplexHalfFrac (Function.update w 1 0) +
        θ * simplexHalfFrac (Function.update w 0 0) := by
  intro θ
  have hden_pos : 0 < w 1 - w 0 := sub_pos.mpr (hw0.trans hw1)
  have hθ_pos : 0 < θ := div_pos hw1 hden_pos
  have h1mθ_eq : 1 - θ = -w 0 / (w 1 - w 0) := by
    dsimp only [θ]; field_simp [hden_pos.ne']; ring
  have h1mθ_pos : 0 < 1 - θ := by rw [h1mθ_eq]; exact div_pos (neg_pos.mpr hw0) hden_pos
  have hcomb0 : θ * w 0 + (1 - θ) * w 1 = 0 := by
    dsimp only [θ]; field_simp [hden_pos.ne']; ring
  let T0 : (Fin (m + 1) → ℝ) ≃ᵃ[ℝ] (Fin (m + 1) → ℝ) := sliceEquivZero h1mθ_pos.ne'
  let T1 : (Fin (m + 1) → ℝ) ≃ᵃ[ℝ] (Fin (m + 1) → ℝ) := sliceEquivOne hθ_pos.ne'
  let H0 : Set (Fin (m + 1) → ℝ) :=
    {x | θ * x 0 ≤ (1 - θ) * (1 - ∑ i : Fin (m + 1), x i)}
  let H1 : Set (Fin (m + 1) → ℝ) :=
    {x | (1 - θ) * (1 - ∑ i : Fin (m + 1), x i) ≤ θ * x 0}
  have hT0_apply : ∀ u i, T0 u i = if i = 0 then (1 - θ) * u 0 else u i := fun _ _ ↦ rfl
  have hT1_apply : ∀ u i, T1 u i =
      if i = 0 then (1 - θ) + θ * u 0 - (1 - θ) * ∑ l : Fin m, u l.succ else u i := fun u i ↦ by
    change sliceMapOneLin θ u i + (if i = 0 then 1 - θ else 0) = _
    dsimp only [sliceMapOneLin, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> ring
  have h1_succ : (1 : Fin (m + 2)) = Fin.succ 0 := (Fin.succ_zero_eq_one).symm
  have h1_ne0 : (1 : Fin (m + 2)) ≠ 0 := fun h ↦ Fin.succ_ne_zero 0 (h1_succ.symm.trans h)
  have hT0_bary : ∀ u : Fin (m + 1) → ℝ, ∀ j : Fin (m + 2),
      TauCeti.Hyperboloid.baryCoord (T0 u) j =
        if j = 0 then TauCeti.Hyperboloid.baryCoord u 0 + θ * TauCeti.Hyperboloid.baryCoord u 1
        else if j = 1 then (1 - θ) * TauCeti.Hyperboloid.baryCoord u 1
        else TauCeti.Hyperboloid.baryCoord u j := fun u j ↦ by
    cases j using Fin.cases with
    | zero =>
      simp only [↓reduceIte, TauCeti.Hyperboloid.baryCoord_zero, Fin.sum_univ_succ, hT0_apply]
      have htail : ∑ l : Fin m, (if l.succ = (0 : Fin (m + 1)) then (1 - θ) * u 0 else u l.succ) =
          ∑ l : Fin m, u l.succ := Finset.sum_congr rfl fun l _ ↦ by simp [Fin.succ_ne_zero]
      rw [htail, h1_succ, TauCeti.Hyperboloid.baryCoord_succ]; ring
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        rw [← h1_succ]
        simp only [h1_ne0, ↓reduceIte]
        rw [h1_succ, TauCeti.Hyperboloid.baryCoord_succ, TauCeti.Hyperboloid.baryCoord_succ,
          hT0_apply]
        simp
      | succ l =>
        have h1ne : (l.succ.succ : Fin (m + 2)) ≠ 1 := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [TauCeti.Hyperboloid.baryCoord_succ, hT0_apply, h1ne, Fin.succ_ne_zero]
  have hT1_bary : ∀ u : Fin (m + 1) → ℝ, ∀ j : Fin (m + 2),
      TauCeti.Hyperboloid.baryCoord (T1 u) j =
        if j = 0 then θ * TauCeti.Hyperboloid.baryCoord u 0
        else if j = 1 then (1 - θ) * TauCeti.Hyperboloid.baryCoord u 0 +
          TauCeti.Hyperboloid.baryCoord u 1
        else TauCeti.Hyperboloid.baryCoord u j := fun u j ↦ by
    have hsum_T1 : ∑ i : Fin (m + 1), T1 u i =
        1 - θ * (1 - ∑ i : Fin (m + 1), u i) := by
      rw [Fin.sum_univ_succ, hT1_apply u 0]
      simp only [↓reduceIte]
      have htail : ∑ l : Fin m, T1 u l.succ = ∑ l : Fin m, u l.succ :=
        Finset.sum_congr rfl fun l _ ↦ by rw [hT1_apply]; simp [Fin.succ_ne_zero]
      rw [htail, Fin.sum_univ_succ]; ring
    cases j using Fin.cases with
    | zero =>
      simp only [↓reduceIte, TauCeti.Hyperboloid.baryCoord_zero, hsum_T1]; ring
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        rw [← h1_succ]
        simp only [h1_ne0, ↓reduceIte]
        rw [h1_succ, TauCeti.Hyperboloid.baryCoord_succ, hT1_apply,
          TauCeti.Hyperboloid.baryCoord_zero]
        simp only [↓reduceIte]
        rw [TauCeti.Hyperboloid.baryCoord_succ, Fin.sum_univ_succ]; ring
      | succ l =>
        have h1ne : (l.succ.succ : Fin (m + 2)) ≠ 1 := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [TauCeti.Hyperboloid.baryCoord_succ, hT1_apply, h1ne, Fin.succ_ne_zero]
  have hT0_fun : ∀ u : Fin (m + 1) → ℝ,
      (∑ j : Fin (m + 2), w j * TauCeti.Hyperboloid.baryCoord (T0 u) j) =
        ∑ j : Fin (m + 2), Function.update w 1 0 j * TauCeti.Hyperboloid.baryCoord u j := fun u ↦ by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [hT0_bary, ↓reduceIte, Fin.succ_ne_zero, Function.update_apply]
    rw [← h1_succ]
    simp only [h1_ne0.symm, ↓reduceIte]
    have hrest : (∑ x : Fin m, w x.succ.succ *
        (if x.succ.succ = 1 then (1 - θ) * TauCeti.Hyperboloid.baryCoord u 1 else
          TauCeti.Hyperboloid.baryCoord u x.succ.succ)) =
        ∑ x : Fin m, (if x.succ.succ = 1 then 0 else w x.succ.succ) *
          TauCeti.Hyperboloid.baryCoord u x.succ.succ :=
      Finset.sum_congr rfl fun x _ ↦ by
        have hx1 : x.succ.succ ≠ (1 : Fin (m + 2)) := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        simp [hx1]
    rw [hrest]
    simp only [zero_mul]
    have h01 : w 0 * (TauCeti.Hyperboloid.baryCoord u 0 + θ * TauCeti.Hyperboloid.baryCoord u 1) +
        w 1 * ((1 - θ) * TauCeti.Hyperboloid.baryCoord u 1) =
        w 0 * TauCeti.Hyperboloid.baryCoord u 0 := by
      have heq : w 0 * (TauCeti.Hyperboloid.baryCoord u 0 + θ * TauCeti.Hyperboloid.baryCoord u 1) +
          w 1 * ((1 - θ) * TauCeti.Hyperboloid.baryCoord u 1) =
          w 0 * TauCeti.Hyperboloid.baryCoord u 0 +
            (θ * w 0 + (1 - θ) * w 1) * TauCeti.Hyperboloid.baryCoord u 1 := by ring
      rw [heq, hcomb0, zero_mul, add_zero]
    linarith
  have hT1_fun : ∀ u : Fin (m + 1) → ℝ,
      (∑ j : Fin (m + 2), w j * TauCeti.Hyperboloid.baryCoord (T1 u) j) =
        ∑ j : Fin (m + 2), Function.update w 0 0 j * TauCeti.Hyperboloid.baryCoord u j := fun u ↦ by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [hT1_bary, ↓reduceIte, Fin.succ_ne_zero, Function.update_apply]
    rw [← h1_succ]
    simp only [↓reduceIte]
    have hrest : (∑ x : Fin m, w x.succ.succ *
        (if x.succ.succ = 1 then (1 - θ) * TauCeti.Hyperboloid.baryCoord u 0 +
          TauCeti.Hyperboloid.baryCoord u 1 else
          TauCeti.Hyperboloid.baryCoord u x.succ.succ)) =
        ∑ x : Fin m, w x.succ.succ * TauCeti.Hyperboloid.baryCoord u x.succ.succ :=
      Finset.sum_congr rfl fun x _ ↦ by
        have hx1 : x.succ.succ ≠ (1 : Fin (m + 2)) := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        simp [hx1]
    rw [hrest]
    have h01 : w 0 * (θ * TauCeti.Hyperboloid.baryCoord u 0) +
        w 1 * ((1 - θ) * TauCeti.Hyperboloid.baryCoord u 0 + TauCeti.Hyperboloid.baryCoord u 1) =
        w 1 * TauCeti.Hyperboloid.baryCoord u 1 := by
      have heq : w 0 * (θ * TauCeti.Hyperboloid.baryCoord u 0) +
          w 1 * ((1 - θ) * TauCeti.Hyperboloid.baryCoord u 0 + TauCeti.Hyperboloid.baryCoord u 1) =
          (θ * w 0 + (1 - θ) * w 1) * TauCeti.Hyperboloid.baryCoord u 0 +
            w 1 * TauCeti.Hyperboloid.baryCoord u 1 := by ring
      rw [heq, hcomb0, zero_mul, zero_add]
    linarith
  have hT0_simp : T0 '' TauCeti.Hyperboloid.stdSimplexSet (m + 1) =
      TauCeti.Hyperboloid.stdSimplexSet (m + 1) ∩ H0 := by
    ext x; simp only [Set.mem_image, Set.mem_inter_iff, TauCeti.Hyperboloid.mem_stdSimplexSet,
      Set.mem_ofPred_eq, H0]
    constructor
    · rintro ⟨u, ⟨hu_nn, hu_sum⟩, rfl⟩
      have hx_sum : ∑ i : Fin (m + 1), T0 u i = (∑ i, u i) - θ * u 0 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [hT0_apply, ↓reduceIte, Fin.succ_ne_zero]; ring
      refine ⟨⟨fun i ↦ ?_, by rw [hx_sum]; nlinarith [hu_nn 0]⟩, ?_⟩
      · rw [hT0_apply]
        split_ifs
        · exact mul_nonneg h1mθ_pos.le (hu_nn 0)
        · exact hu_nn i
      · rw [hT0_apply]; simp only [↓reduceIte, hx_sum]; nlinarith [hu_sum]
    · rintro ⟨⟨hx_nn, hx_sum⟩, hx_H0⟩
      refine ⟨T0.symm x, ⟨fun i ↦ ?_, ?_⟩, T0.apply_symm_apply x⟩
      · have hs : T0 (T0.symm x) = x := T0.apply_symm_apply x
        have hi := congrFun hs i
        rw [hT0_apply] at hi
        split_ifs at hi with h0
        · subst h0
          exact nonneg_of_mul_nonneg_right (hi ▸ hx_nn 0) h1mθ_pos
        · exact hi ▸ hx_nn i
      · have hs : T0 (T0.symm x) = x := T0.apply_symm_apply x
        have hx0 : (1 - θ) * T0.symm x 0 = x 0 := by simpa [hT0_apply] using congrFun hs 0
        have hxt : ∀ l : Fin m, T0.symm x l.succ = x l.succ := fun l ↦ by
          simpa [hT0_apply, Fin.succ_ne_zero] using congrFun hs l.succ
        rw [Fin.sum_univ_succ]
        have hmul : (1 - θ) * (T0.symm x 0 + ∑ l : Fin m, T0.symm x l.succ) ≤ (1 - θ) * 1 := by
          have hs_eq : (1 - θ) * ∑ l : Fin m, T0.symm x l.succ =
              (1 - θ) * ∑ l : Fin m, x l.succ := by
            rw [Finset.sum_congr rfl fun l _ ↦ hxt l]
          rw [mul_add, hx0, hs_eq, mul_one]
          rw [Fin.sum_univ_succ] at hx_sum hx_H0
          linarith
        exact le_of_mul_le_mul_left hmul h1mθ_pos
  have hT1_simp : T1 '' TauCeti.Hyperboloid.stdSimplexSet (m + 1) =
      TauCeti.Hyperboloid.stdSimplexSet (m + 1) ∩ H1 := by
    ext x; simp only [Set.mem_image, Set.mem_inter_iff, TauCeti.Hyperboloid.mem_stdSimplexSet,
      Set.mem_ofPred_eq, H1]
    constructor
    · rintro ⟨u, ⟨hu_nn, hu_sum⟩, rfl⟩
      have hx_sum : ∑ i : Fin (m + 1), T1 u i = 1 - θ * (1 - ∑ i : Fin (m + 1), u i) := by
        rw [Fin.sum_univ_succ]
        simp only [hT1_apply, ↓reduceIte, Fin.succ_ne_zero]
        rw [Fin.sum_univ_succ]; ring
      refine ⟨⟨fun i ↦ ?_, by rw [hx_sum]; nlinarith⟩, ?_⟩
      · rw [hT1_apply]; split_ifs with hi0
        · rw [Fin.sum_univ_succ] at hu_sum; nlinarith [hu_nn 0]
        · exact hu_nn i
      · rw [hT1_apply]; simp only [↓reduceIte, hx_sum, Fin.sum_univ_succ]; nlinarith [hu_nn 0]
    · rintro ⟨⟨hx_nn, hx_sum⟩, hx_H1⟩
      refine ⟨T1.symm x, ⟨fun i ↦ ?_, ?_⟩, T1.apply_symm_apply x⟩
      · have hs := congrFun (T1.apply_symm_apply x)
        have hx0 := hs 0
        rw [hT1_apply] at hx0; simp only [↓reduceIte] at hx0
        have hxt : ∀ l : Fin m, T1.symm x l.succ = x l.succ := fun l ↦ by
          simpa [hT1_apply, Fin.succ_ne_zero] using hs l.succ
        by_cases hi0 : i = 0
        · subst hi0
          have hsum_t : ∑ l : Fin m, T1.symm x l.succ = ∑ l : Fin m, x l.succ :=
            Finset.sum_congr rfl fun l _ ↦ hxt l
          rw [hsum_t] at hx0
          rw [Fin.sum_univ_succ] at hx_sum hx_H1
          exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ θ * T1.symm x 0) hθ_pos
        · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hi0
          rw [hxt l]; exact hx_nn l.succ
      · have hs := congrFun (T1.apply_symm_apply x)
        have hx0 := hs 0
        rw [hT1_apply] at hx0; simp only [↓reduceIte] at hx0
        have hxt : ∀ l : Fin m, T1.symm x l.succ = x l.succ := fun l ↦ by
          simpa [hT1_apply, Fin.succ_ne_zero] using hs l.succ
        have hsum_t : ∑ l : Fin m, T1.symm x l.succ = ∑ l : Fin m, x l.succ :=
          Finset.sum_congr rfl fun l _ ↦ hxt l
        rw [hsum_t] at hx0
        rw [Fin.sum_univ_succ, hsum_t]
        have hmul : θ * (T1.symm x 0 + ∑ l : Fin m, x l.succ) ≤ θ * 1 := by
          rw [Fin.sum_univ_succ] at hx_sum; rw [mul_one]; linarith
        exact le_of_mul_le_mul_left hmul hθ_pos
  have hT0_half : T0 '' halfSimplexSet (Function.update w 1 0) = halfSimplexSet w ∩ H0 := by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_halfSimplexSet] at hu
      have hx_mem : T0 u ∈ TauCeti.Hyperboloid.stdSimplexSet (m + 1) ∩ H0 :=
        hT0_simp ▸ ⟨u, hu.1, rfl⟩
      exact ⟨⟨hx_mem.1, (hT0_fun u).symm ▸ hu.2⟩, hx_mem.2⟩
    · rintro ⟨hx, hx_H0⟩
      rw [mem_halfSimplexSet] at hx
      have hx_img : x ∈ T0 '' TauCeti.Hyperboloid.stdSimplexSet (m + 1) :=
        hT0_simp.symm ▸ ⟨hx.1, hx_H0⟩
      obtain ⟨u, hu_s, rfl⟩ := hx_img
      exact ⟨u, mem_halfSimplexSet.mpr ⟨hu_s, (hT0_fun u).symm ▸ hx.2⟩, rfl⟩
  have hT1_half : T1 '' halfSimplexSet (Function.update w 0 0) = halfSimplexSet w ∩ H1 := by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_halfSimplexSet] at hu
      have hx_mem : T1 u ∈ TauCeti.Hyperboloid.stdSimplexSet (m + 1) ∩ H1 :=
        hT1_simp ▸ ⟨u, hu.1, rfl⟩
      exact ⟨⟨hx_mem.1, (hT1_fun u).symm ▸ hu.2⟩, hx_mem.2⟩
    · rintro ⟨hx, hx_H1⟩
      rw [mem_halfSimplexSet] at hx
      have hx_img : x ∈ T1 '' TauCeti.Hyperboloid.stdSimplexSet (m + 1) :=
        hT1_simp.symm ▸ ⟨hx.1, hx_H1⟩
      obtain ⟨u, hu_s, rfl⟩ := hx_img
      exact ⟨u, mem_halfSimplexSet.mpr ⟨hu_s, (hT1_fun u).symm ▸ hx.2⟩, rfl⟩
  have hdet0 : |LinearMap.det (T0.linear : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))| =
      1 - θ := by
    have hdet : LinearMap.det (T0.linear : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) = 1 - θ :=
      det_upper_update_zero _ (1 - θ)
        (by
          change sliceMapZero θ (Pi.single 0 1) 0 = 1 - θ
          simp [sliceMapZero])
        (fun i hi ↦ by
          change sliceMapZero θ (Pi.single 0 1) i = 0
          simp [sliceMapZero, hi])
        (fun j hj i hi ↦ by
          change sliceMapZero θ (Pi.single j 1) i = if i = j then 1 else 0
          simp [sliceMapZero, hi, Pi.single_apply, eq_comm])
    rw [hdet, abs_of_pos h1mθ_pos]
  have hdet1 : |LinearMap.det (T1.linear : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))| = θ := by
    have hdet : LinearMap.det (T1.linear : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) = θ :=
      det_upper_update_zero _ θ
        (by
          change sliceMapOneLin θ (Pi.single 0 (1 : ℝ)) 0 = θ
          dsimp only [sliceMapOneLin, LinearMap.coe_mk, AddHom.coe_mk]
          simp [Fin.succ_ne_zero])
        (fun i hi ↦ by
          change sliceMapOneLin θ (Pi.single 0 (1 : ℝ)) i = 0
          dsimp only [sliceMapOneLin, LinearMap.coe_mk, AddHom.coe_mk]
          simp [hi])
        (fun j hj i hi ↦ by
          change sliceMapOneLin θ (Pi.single j (1 : ℝ)) i = if i = j then 1 else 0
          dsimp only [sliceMapOneLin, LinearMap.coe_mk, AddHom.coe_mk]
          simp [hi, Pi.single_apply, eq_comm])
    rw [hdet, abs_of_pos hθ_pos]
  have hinter_null :
      MeasureTheory.volume ((halfSimplexSet w ∩ H0) ∩ (halfSimplexSet w ∩ H1)) = 0 := by
    let φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ θ * x 0 + (1 - θ) * ∑ i : Fin (m + 1), x i
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]; ring
        map_smul' := fun r x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]
          calc
            θ * (r * x 0) + (1 - θ) * ∑ i : Fin (m + 1), r * x i
              = r * (θ * x 0) + (1 - θ) * (r * ∑ i : Fin (m + 1), x i) := by
                  rw [← Finset.mul_sum]; ring
            _ = r * (θ * x 0 + (1 - θ) * ∑ i : Fin (m + 1), x i) := by ring }
    let p0 : Fin (m + 1) → ℝ := Pi.single 0 (1 - θ)
    have hp0_eq : p0 = (1 - θ) • Pi.single 0 (1 : ℝ) := by
      ext i; by_cases hi : i = 0 <;> simp [p0, hi]
    have hφ0 : φ (Pi.single 0 (1 : ℝ)) = 1 := by simp [φ]
    have hp0_val : φ p0 = 1 - θ := by
      rw [hp0_eq, map_smul, smul_eq_mul, hφ0, mul_one]
    let A : AffineSubspace ℝ (Fin (m + 1) → ℝ) := AffineSubspace.mk' p0 (LinearMap.ker φ)
    have hAne : A ≠ ⊤ := fun htop ↦ by
      have hm : (0 : Fin (m + 1) → ℝ) ∈ A := by rw [htop]; trivial
      rw [AffineSubspace.mem_mk', vsub_eq_sub, zero_sub, LinearMap.mem_ker, map_neg, hp0_val] at hm
      exact h1mθ_pos.ne' (neg_eq_zero.mp hm)
    refine measure_mono_null (fun x ⟨⟨_, hx0⟩, ⟨_, hx1⟩⟩ ↦ ?_)
      (Measure.addHaar_affineSubspace volume A hAne)
    have heq : θ * x 0 = (1 - θ) * (1 - ∑ i : Fin (m + 1), x i) := le_antisymm hx0 hx1
    change x ∈ A
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, hp0_val]
    change φ x - (1 - θ) = 0
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]; linarith
  have hunion : halfSimplexSet w = (halfSimplexSet w ∩ H0) ∪ (halfSimplexSet w ∩ H1) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, H0, H1]
    exact ⟨fun hx ↦ (le_total (θ * x 0) ((1 - θ) * (1 - ∑ i, x i))).imp
      (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩), fun h ↦ h.elim And.left And.left⟩
  have hmeas1 : MeasurableSet (halfSimplexSet w ∩ H1) :=
    (measurableSet_halfSimplexSet w).inter
      (isClosed_le (continuous_const.mul (continuous_const.sub (by fun_prop)))
        (continuous_const.mul (continuous_apply 0))).measurableSet
  have hfin0 : MeasureTheory.volume (halfSimplexSet w ∩ H0) ≠ ⊤ :=
    ne_top_of_le_ne_top (TauCeti.Hyperboloid.isBounded_stdSimplexSet (m + 1)).measure_lt_top.ne
      (measure_mono fun _ h ↦ (mem_halfSimplexSet.mp h.1).1)
  have hfin1 : MeasureTheory.volume (halfSimplexSet w ∩ H1) ≠ ⊤ :=
    ne_top_of_le_ne_top (TauCeti.Hyperboloid.isBounded_stdSimplexSet (m + 1)).measure_lt_top.ne
      (measure_mono fun _ h ↦ (mem_halfSimplexSet.mp h.1).1)
  have hvol_add : MeasureTheory.Measure.real MeasureTheory.volume (halfSimplexSet w) =
      MeasureTheory.Measure.real MeasureTheory.volume (halfSimplexSet w ∩ H0) +
        MeasureTheory.Measure.real MeasureTheory.volume (halfSimplexSet w ∩ H1) := by
    conv_lhs => rw [hunion]
    rw [Measure.real_def, Measure.real_def, Measure.real_def]
    have hsplit := MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume)
      (halfSimplexSet w ∩ H0) hmeas1
    rw [hinter_null, add_zero] at hsplit
    rw [hsplit, ENNReal.toReal_add hfin0 hfin1]
  have hvol0 := volume_real_affineEquiv_image T0 (halfSimplexSet (Function.update w 1 0))
  have hvol1 := volume_real_affineEquiv_image T1 (halfSimplexSet (Function.update w 0 0))
  rw [hT0_half, hdet0] at hvol0
  rw [hT1_half, hdet1] at hvol1
  rw [simplexHalfFrac_def, simplexHalfFrac_def, simplexHalfFrac_def, hvol_add, hvol0, hvol1]
  ring

end SimplexSlicing

/-! ### Section 2: Varsi Dynamic Program and Exact Rational Evaluation -/

section VarsiDP

/-- Exact Varsi recurrence over negative (`< 0`) and positive (`> 0`) rational weights. -/
@[expose] def varsiRec : List ℚ → List ℚ → ℚ
  | [], _ => 0
  | _ :: _, [] => 1
  | a :: as, b :: bs =>
      ((-a) / (b - a)) * varsiRec (a :: as) bs + (b / (b - a)) * varsiRec as (b :: bs)
termination_by neg pos => neg.length + pos.length

/-- Single linear scan updating a row of the Varsi dynamic programming table. -/
@[expose] def varsiRow (a cur : ℚ) : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | b :: bs, old :: olds =>
      let nxt := ((-a) / (b - a)) * cur + (b / (b - a)) * old
      nxt :: varsiRow a nxt bs olds
  | _ :: _, [] => []

/-- Full `O(|neg| · |pos|)` Varsi DP row builder. -/
@[expose] def varsiTable (pos : List ℚ) : List ℚ → List ℚ
  | [] => List.replicate pos.length 0
  | a :: as => varsiRow a 1 pos (varsiTable pos as)

/-- Linear-time `O(|neg| · |pos|)` rational Varsi evaluator matching `varsiRec`. -/
@[expose] def varsiDP (neg pos : List ℚ) : ℚ :=
  match neg, pos with
  | [], _ => 0
  | _ :: _, [] => 1
  | _ :: _, _ :: _ => (varsiTable pos.reverse neg).getLastD 0

/-- Equation lemma for `varsiRow` on an empty positive-weight list. -/
theorem varsiRow_nil (a cur : ℚ) (olds : List ℚ) : varsiRow a cur [] olds = [] := by
  cases olds <;> rfl

/-- Equation lemma for `varsiRow` on nonempty lists. -/
theorem varsiRow_cons (a cur b old : ℚ) (bs olds : List ℚ) :
    varsiRow a cur (b :: bs) (old :: olds) =
      let nxt := ((-a) / (b - a)) * cur + (b / (b - a)) * old
      nxt :: varsiRow a nxt bs olds := rfl

/-- Equation lemma for `varsiTable` on an empty negative-weight list. -/
theorem varsiTable_nil (pos : List ℚ) :
    varsiTable pos [] = List.replicate pos.length 0 := rfl

/-- Equation lemma for `varsiTable` on a nonempty negative-weight list. -/
theorem varsiTable_cons (pos : List ℚ) (a : ℚ) (as : List ℚ) :
    varsiTable pos (a :: as) = varsiRow a 1 pos (varsiTable pos as) := rfl

/-- Equation lemma for `varsiDP` when both weight lists are nonempty. -/
theorem varsiDP_cons_cons (a : ℚ) (as : List ℚ) (b : ℚ) (bs : List ℚ) :
    varsiDP (a :: as) (b :: bs) = (varsiTable (b :: bs).reverse (a :: as)).getLastD 0 := rfl

private def prefLists (pref : List ℚ) : List ℚ → List (List ℚ)
  | [] => []
  | b :: bs => (b :: pref) :: prefLists (b :: pref) bs

private lemma prefLists_length (pref bs : List ℚ) : (prefLists pref bs).length = bs.length := by
  induction bs generalizing pref with
  | nil => rfl
  | cons _ _ ih => simp [prefLists, ih]

private lemma varsiRow_spec (a : ℚ) (as pref bs : List ℚ) (cur : ℚ) (olds : List ℚ)
    (hcur : cur = varsiRec (a :: as) pref)
    (holds : olds = (prefLists pref bs).map (varsiRec as)) :
    varsiRow a cur bs olds = (prefLists pref bs).map (varsiRec (a :: as)) := by
  induction bs generalizing pref cur olds with
  | nil => simp [varsiRow, prefLists]
  | cons b bs ih =>
    subst holds
    simp only [prefLists, List.map_cons]
    dsimp only [varsiRow]
    have hnxt : ((-a) / (b - a)) * cur + (b / (b - a)) * varsiRec as (b :: pref) =
        varsiRec (a :: as) (b :: pref) := by
      rw [hcur, varsiRec]
    rw [hnxt]
    congr 1
    exact ih (b :: pref) _ _ rfl rfl

private lemma varsiTable_spec (pos neg : List ℚ) :
    varsiTable pos neg = (prefLists [] pos).map (varsiRec neg) := by
  induction neg with
  | nil =>
    simp only [varsiTable]
    refine List.ext_getElem (by simp [prefLists_length]) fun i hi1 hi2 ↦ ?_
    simp [varsiRec]
  | cons a as ih =>
    rw [varsiTable, ih]
    exact varsiRow_spec a as [] pos 1 _ (by rw [varsiRec]) rfl

private lemma prefLists_getLast? (pref : List ℚ) (b : ℚ) (bs : List ℚ) :
    (prefLists pref (b :: bs)).getLast? = some ((b :: bs).reverse ++ pref) := by
  induction bs generalizing pref b with
  | nil => simp [prefLists]
  | cons b' bs ih =>
    have hih := ih (b :: pref) b'
    change ((b :: pref) :: (b' :: b :: pref) :: prefLists (b' :: b :: pref) bs).getLast? = _
    rw [List.getLast?_cons_cons]
    simpa [prefLists, List.reverse_cons, List.append_assoc] using hih

private lemma getLastD_eq_getLast?_getD {α : Type*} (l : List α) (d : α) :
    l.getLastD d = l.getLast?.getD d := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b bs => simpa [List.getLastD] using ih

/-- `varsiDP neg pos` equals `varsiRec neg pos` identically. -/
theorem varsiDP_eq_varsiRec (neg pos : List ℚ) : varsiDP neg pos = varsiRec neg pos := by
  cases neg with
  | nil => simp [varsiDP, varsiRec]
  | cons a as =>
    cases pos with
    | nil => simp [varsiDP, varsiRec]
    | cons b bs =>
      dsimp only [varsiDP]
      rw [varsiTable_spec, getLastD_eq_getLast?_getD]
      obtain ⟨r, rs, hrev⟩ : ∃ r rs, (b :: bs).reverse = r :: rs := by
        cases h : (b :: bs).reverse with
        | nil =>
          have := congrArg List.length h
          simp at this
        | cons r rs => exact ⟨r, rs, rfl⟩
      rw [hrev, List.getLast?_map, prefLists_getLast?, List.append_nil, ← hrev,
        List.reverse_reverse]
      rfl

private lemma ofFn_comp_perm {α : Type*} {n : ℕ} (f : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (f ∘ σ)).Perm (List.ofFn f) := by
  classical
  rw [List.perm_iff_count]
  intro x
  have hcount : ∀ g : Fin n → α,
      (List.ofFn g).count x = (Finset.univ.filter fun i : Fin n ↦ g i = x).card := by
    intro g
    clear σ f
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.count_cons, ih (fun i ↦ g i.succ)]
      have hsplit : (Finset.univ.filter fun i : Fin (m + 1) ↦ g i = x) =
          (if g 0 = x then {0} else ∅) ∪
            ((Finset.univ.filter fun i : Fin m ↦ g i.succ = x).image Fin.succ) := by
        ext j; cases j using Fin.cases with
        | zero =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Fin.succ_ne_zero, and_false, exists_false, or_false]
          split_ifs with h0
          · simp [h0]
          · simp [h0]
        | succ i =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image]
          constructor
          · intro h; exact Or.inr ⟨i, h, rfl⟩
          · rintro (h | ⟨i', hi', heq⟩)
            · split_ifs at h <;> simp at h
            · rw [Fin.succ_inj.mp heq] at hi'; exact hi'
      have hdisj : Disjoint (if g 0 = x then ({0} : Finset (Fin (m + 1))) else ∅)
          ((Finset.univ.filter fun i : Fin m ↦ g i.succ = x).image Fin.succ) := by
        split_ifs <;> simp [Fin.succ_ne_zero]
      rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.succ_injective m)]
      by_cases h0 : g 0 = x
      · simp [h0, Nat.add_comm]
      · simp [h0]
  rw [hcount (f ∘ σ), hcount f]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)

private lemma perm_fin_swap_cons {α : Type*} {n : ℕ} (f : Fin (n + 1) → α)
    (j : Fin (n + 1)) (x : α) :
    (List.ofFn f).Perm (f j :: List.ofFn (Fin.tail (f ∘ Equiv.swap 0 j))) ∧
      (List.ofFn (Function.update f j x)).Perm
        (x :: List.ofFn (Fin.tail (f ∘ Equiv.swap 0 j))) := by
  have h1 : (f ∘ Equiv.swap 0 j) = Fin.cons (f j) (Fin.tail (f ∘ Equiv.swap 0 j)) := by
    ext i; cases i using Fin.cases with
    | zero => simp
    | succ l => simp [Fin.tail]
  have h2 : (Function.update f j x ∘ Equiv.swap 0 j) =
      Fin.cons x (Fin.tail (f ∘ Equiv.swap 0 j)) := by
    ext i; cases i using Fin.cases with
    | zero => simp [Function.update]
    | succ l =>
      have hne : (Equiv.swap (0 : Fin (n + 1)) j) l.succ ≠ j := fun h ↦
        Fin.succ_ne_zero l ((Equiv.swap (0 : Fin (n + 1)) j).injective
          (h.trans (Equiv.swap_apply_left 0 j).symm))
      simp [Function.update, Fin.tail, hne]
  refine ⟨?_, ?_⟩
  · have := ofFn_comp_perm f (Equiv.swap 0 j)
    rw [h1, List.ofFn_succ] at this
    exact this.symm
  · have := ofFn_comp_perm (Function.update f j x) (Equiv.swap 0 j)
    rw [h2, List.ofFn_succ] at this
    exact this.symm

private lemma simplexHalfFrac_eq_varsiRec_aux :
    ∀ (N : ℕ) {k : ℕ} (w : Fin (k + 1) → ℝ) (neg pos : List ℚ) (z : ℕ),
      2 * (neg.length + pos.length) + z ≤ N →
      (∀ a ∈ neg, a < 0) →
      (∀ b ∈ pos, 0 < b) →
      (neg ≠ [] ∨ pos ≠ []) →
      (List.ofFn w).Perm (neg.map (↑) ++ pos.map (↑) ++ List.replicate z (0 : ℝ)) →
      simplexHalfFrac w = (varsiRec neg pos : ℝ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro k w neg pos z hN hneg hpos hne hperm
    rcases z with _ | z'
    · cases neg with
      | nil =>
        rcases hne with h | h
        · exact absurd rfl h
        · cases pos with
          | nil => exact absurd rfl h
          | cons b bs =>
            have hall_nn : ∀ j : Fin (k + 1), 0 ≤ w j := fun j ↦ by
              have hm : w j ∈ List.ofFn w := List.mem_ofFn.mpr ⟨j, rfl⟩
              have hm' := hperm.mem_iff.mp hm
              simp only [List.map_nil, List.nil_append, List.replicate_zero, List.append_nil,
                List.mem_map] at hm'
              rcases hm' with ⟨q, hq, hqw⟩
              rw [← hqw]; exact_mod_cast (hpos q hq).le
            have hj0 : 0 < w 0 := by
              have hm : w 0 ∈ List.ofFn w := List.mem_ofFn.mpr ⟨0, rfl⟩
              have hm' := hperm.mem_iff.mp hm
              simp only [List.map_nil, List.nil_append, List.replicate_zero, List.append_nil,
                List.mem_map] at hm'
              rcases hm' with ⟨q, hq, hqw⟩
              rw [← hqw]; exact_mod_cast hpos q hq
            rw [simplexHalfFrac_of_all_nonneg_exists_pos hall_nn ⟨0, hj0⟩]
            simp [varsiRec]
      | cons a as =>
        cases pos with
        | nil =>
          have hall_np : ∀ j : Fin (k + 1), w j ≤ 0 := fun j ↦ by
            have hm : w j ∈ List.ofFn w := List.mem_ofFn.mpr ⟨j, rfl⟩
            have hm' := hperm.mem_iff.mp hm
            simp only [List.map_nil, List.append_nil, List.replicate_zero, List.mem_map] at hm'
            rcases hm' with ⟨q, hq, hqw⟩
            rw [← hqw]; exact_mod_cast (hneg q hq).le
          rw [simplexHalfFrac_of_all_nonpos hall_np]
          simp [varsiRec]
        | cons b bs =>
          have ha_mem : (a : ℝ) ∈ List.ofFn w := hperm.mem_iff.mpr (by simp)
          have hb_mem : (b : ℝ) ∈ List.ofFn w := hperm.mem_iff.mpr (by simp)
          obtain ⟨ia, hia⟩ := List.mem_ofFn.mp ha_mem
          obtain ⟨ib, hib⟩ := List.mem_ofFn.mp hb_mem
          have ha_lt : w ia < 0 := by rw [hia]; exact_mod_cast hneg a (by simp)
          have hb_gt : 0 < w ib := by rw [hib]; exact_mod_cast hpos b (by simp)
          have hab_ne : ia ≠ ib := fun h ↦ by rw [h] at ha_lt; linarith
          cases k with
          | zero => exact absurd ((Fin.eq_zero ia).trans (Fin.eq_zero ib).symm) hab_ne
          | succ m =>
            let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 ia
            let j1 : Fin (m + 2) := τ₁.symm ib
            have hj1_ne0 : j1 ≠ 0 := fun h ↦ by
              have heq := congrArg τ₁ h
              simp only [j1, Equiv.apply_symm_apply] at heq
              exact hab_ne heq.symm
            let σ : Equiv.Perm (Fin (m + 2)) := (Equiv.swap 1 j1).trans τ₁
            have hσ0 : σ 0 = ia := by
              simp [σ, τ₁, Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hj1_ne0.symm]
            have hσ1 : σ 1 = ib := by simp [σ, τ₁, j1]
            let w' := w ∘ σ
            have hw'0 : w' 0 < 0 := by simpa [w', hσ0] using ha_lt
            have hw'1 : 0 < w' 1 := by simpa [w', hσ1] using hb_gt
            have hw'_perm : (List.ofFn w').Perm
                ((a :: as).map (↑) ++ (b :: bs).map (↑)) := by
              change (List.ofFn (w ∘ σ)).Perm ((a :: as).map (↑) ++ (b :: bs).map (↑))
              simpa [List.replicate_zero, List.append_nil] using (ofFn_comp_perm w σ).trans hperm
            have h1_perm : (List.ofFn (Function.update w' 1 0)).Perm
                ((a :: as).map (↑) ++ bs.map (↑) ++ List.replicate 1 (0 : ℝ)) := by
              obtain ⟨hA, hB⟩ := perm_fin_swap_cons w' 1 (0 : ℝ)
              have hw'1_val : w' 1 = (b : ℝ) := by simp [w', hσ1, hib]
              rw [hw'1_val] at hA
              have htail : ((b : ℝ) :: List.ofFn (Fin.tail (w' ∘ Equiv.swap 0 1))).Perm
                  ((b : ℝ) :: ((a :: as).map (↑) ++ bs.map (↑))) :=
                hA.symm.trans (hw'_perm.trans (by
                  simp only [List.map_cons]; exact List.perm_middle))
              have htail' := htail.cons_inv
              refine hB.trans ((htail'.cons (0 : ℝ)).trans ?_)
              rw [List.replicate_one]
              exact (List.perm_append_singleton (0 : ℝ) _).symm
            have h0_perm : (List.ofFn (Function.update w' 0 0)).Perm
                (as.map (↑) ++ (b :: bs).map (↑) ++ List.replicate 1 (0 : ℝ)) := by
              obtain ⟨hA, hB⟩ := perm_fin_swap_cons w' 0 (0 : ℝ)
              have hw'0_val : w' 0 = (a : ℝ) := by simp [w', hσ0, hia]
              rw [hw'0_val] at hA
              have htail : ((a : ℝ) :: List.ofFn (Fin.tail (w' ∘ Equiv.swap 0 0))).Perm
                  ((a : ℝ) :: (as.map (↑) ++ (b :: bs).map (↑))) :=
                hA.symm.trans hw'_perm
              have htail' := htail.cons_inv
              refine hB.trans ((htail'.cons (0 : ℝ)).trans ?_)
              rw [List.replicate_one]
              exact (List.perm_append_singleton (0 : ℝ) _).symm
            have hrec1 : simplexHalfFrac (Function.update w' 1 0) =
                (varsiRec (a :: as) bs : ℝ) := by
              apply ih (2 * ((a :: as).length + bs.length) + 1) (by simp at hN ⊢; omega)
                (Function.update w' 1 0) (a :: as) bs 1 le_rfl
                hneg (fun x hx ↦ hpos x (by simp [hx])) (Or.inl (by simp)) h1_perm
            have hrec0 : simplexHalfFrac (Function.update w' 0 0) =
                (varsiRec as (b :: bs) : ℝ) := by
              apply ih (2 * (as.length + (b :: bs).length) + 1) (by simp at hN ⊢; omega)
                (Function.update w' 0 0) as (b :: bs) 1 le_rfl
                (fun x hx ↦ hneg x (by simp [hx])) hpos (Or.inr (by simp)) h0_perm
            rw [← simplexHalfFrac_comp_perm w σ]
            change simplexHalfFrac w' = _
            rw [simplexHalfFrac_slice_zero_one w' hw'0 hw'1, hrec1, hrec0]
            have hw'0_val : w' 0 = (a : ℝ) := by simp [w', hσ0, hia]
            have hw'1_val : w' 1 = (b : ℝ) := by simp [w', hσ1, hib]
            rw [hw'0_val, hw'1_val, varsiRec]
            have hden : (b : ℝ) - (a : ℝ) ≠ 0 := by
              have : (a : ℝ) < (b : ℝ) := by
                exact_mod_cast (hneg a (by simp)).trans (hpos b (by simp))
              linarith
            have h1mθ :
                1 - (b : ℝ) / ((b : ℝ) - (a : ℝ)) = (-((a : ℝ))) / ((b : ℝ) - (a : ℝ)) := by
              field_simp [hden]; ring
            simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_neg, Rat.cast_sub]
            rw [h1mθ]
    · have h0_mem : (0 : ℝ) ∈ List.ofFn w := by
        refine hperm.mem_iff.mpr ?_
        simp [List.replicate_succ]
      obtain ⟨j0, hj0⟩ := List.mem_ofFn.mp h0_mem
      have hk1 : 1 ≤ k := by
        have hlen := hperm.length_eq
        simp only [List.length_ofFn, List.length_append, List.length_map,
          List.length_replicate] at hlen
        rcases hne with h | h <;> { cases neg <;> cases pos <;> simp at h hlen <;> omega }
      cases k with
      | zero => omega
      | succ m =>
        let σ := Equiv.swap (0 : Fin (m + 2)) j0
        let w' := w ∘ σ
        have hw'0 : w' 0 = 0 := by simp [w', σ, hj0]
        have hw'_cons : w' = Fin.cons 0 (Fin.tail w') := by
          ext i; cases i using Fin.cases with
          | zero => simp [hw'0]
          | succ l => simp [Fin.tail]
        have hperm' : (List.ofFn (Fin.tail w')).Perm
            (neg.map (↑) ++ pos.map (↑) ++ List.replicate z' (0 : ℝ)) := by
          have hA : ((0 : ℝ) :: List.ofFn (Fin.tail w')).Perm
              ((0 : ℝ) :: (neg.map (↑) ++ pos.map (↑) ++ List.replicate z' (0 : ℝ))) := by
            have hof : (0 : ℝ) :: List.ofFn (Fin.tail w') = List.ofFn (w ∘ σ) := by
              rw [← hw'0]
              change w' 0 :: List.ofFn (fun i ↦ w' i.succ) = List.ofFn w'
              exact (@List.ofFn_succ ℝ (m + 1) w').symm
            rw [hof]
            refine (ofFn_comp_perm w σ).trans (hperm.trans ?_)
            rw [List.replicate_succ]
            exact List.perm_middle
          exact hA.cons_inv
        rw [← simplexHalfFrac_comp_perm w σ]
        change simplexHalfFrac w' = _
        rw [hw'_cons, simplexHalfFrac_cons_zero]
        exact ih (2 * (neg.length + pos.length) + z') (by omega)
          (Fin.tail w') neg pos z' le_rfl hneg hpos hne hperm'

/-- **Exact Varsi Formula**: whenever `List.ofFn w` is a permutation of
`neg.map (↑) ++ pos.map (↑) ++ List.replicate z 0` with `neg < 0`, `pos > 0`, and
`neg ≠ [] ∨ pos ≠ []`, `simplexHalfFrac w` equals the rational DP value `(varsiDP neg pos : ℝ)`. -/
theorem simplexHalfFrac_eq_varsiDP {k : ℕ} (w : Fin (k + 1) → ℝ)
    (neg pos : List ℚ) (z : ℕ)
    (hneg : ∀ a ∈ neg, a < 0) (hpos : ∀ b ∈ pos, 0 < b)
    (hne : neg ≠ [] ∨ pos ≠ [])
    (hperm : (List.ofFn w).Perm (neg.map (↑) ++ pos.map (↑) ++ List.replicate z (0 : ℝ))) :
    simplexHalfFrac w = (varsiDP neg pos : ℝ) := by
  rw [varsiDP_eq_varsiRec]
  exact simplexHalfFrac_eq_varsiRec_aux _ w neg pos z le_rfl hneg hpos hne hperm

end VarsiDP

end Papers.arxiv_2606_21363
