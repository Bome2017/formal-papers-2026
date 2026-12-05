module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enkai Zhang, "Exact diameter compression
   for four-point sumset cardinalities", arXiv:2610.02216, https://arxiv.org/abs/2610.02216.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02216.LatticeTools

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minkowski Lower Bounds for Four-Mark `B_h`-Rulers and Universal Diameter

Establishes lower bounds under standard Lean axioms for the normalized diameter of four-element
`B_h`-sets (`defect h A = 0`, equivalently `(h • A).card = multisetCount h`) and the universal
interval diameter `universalDiameter h 4` via Minkowski's convex body theorem applied to the real
relation-degree octagon in `Fin 2 → ℝ`.

## Main declarations

* `choose_le_diam_of_defect_zero`, `choose_le_normDiam_of_defect_zero`: `Nat.choose (h + 2) 2 ≤
  normDiam A` for every four-element `B_h`-set `A`.
* `maxRulerDiam_le_diam_of_defect_zero`, `maxRulerDiam_le_normDiam_of_defect_zero`:
  `maxRulerDiam h ≤ normDiam A` for every four-element `B_h`-set `A` with `2 ≤ h ≤ 10`.
* `multisetCount_mem_sumsetCardSpectrum`: `multisetCount h ∈ sumsetCardSpectrum h 4` for all `h`.
* `choose_le_universalDiameter`, `maxRulerDiam_le_universalDiameter`: lower bounds on
  `universalDiameter h 4` for all `h : ℕ` and for `2 ≤ h ≤ 10`.
* `choose_le_minDefectDiam_zero`, `maxRulerDiam_le_minDefectDiam_zero`: lower bounds on
  `minDefectDiam h 0`.

## Source correspondence

* `main.tex`: `\label{thm:compression}`,
  `\label{eq:shinbounds}`.
* `computation.tex`: `\label{thm:finite}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2610_02216

/-! ### Real Relation-Degree Norm and Convex Octagon -/

section RealRelDeg

private def liftCoord (α β : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![(α - 1) * p 0 + (β - 1) * p 1, p 0, p 1, -(α * p 0 + β * p 1)]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring

private def realRelDeg (α β : ℝ) (p : Fin 2 → ℝ) : ℝ := ∑ i : Fin 4, max (liftCoord α β p i) 0

private def octBody (α β r : ℝ) : Set (Fin 2 → ℝ) := {p | realRelDeg α β p < r}

private lemma realRelDeg_neg (α β : ℝ) (p : Fin 2 → ℝ) :
    realRelDeg α β (-p) = realRelDeg α β p := by
  have hsum : ∑ i : Fin 4, liftCoord α β p i = 0 := by
    rw [Fin.sum_univ_four]
    simp only [liftCoord, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hsub : ∀ x : ℝ, max (-x) 0 - max x 0 = -x := fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · rw [max_eq_left (by linarith), max_eq_right hx]; ring
    · rw [max_eq_right (by linarith), max_eq_left hx.le]; ring
  have hdiff : realRelDeg α β (-p) - realRelDeg α β p = 0 := by
    simp only [realRelDeg, map_neg, Pi.neg_apply, ← Finset.sum_sub_distrib, hsub,
      Finset.sum_neg_distrib, hsum, neg_zero]
  linarith

private lemma realRelDeg_smul_of_nonneg (α β : ℝ) {c : ℝ} (hc : 0 ≤ c) (p : Fin 2 → ℝ) :
    realRelDeg α β (c • p) = c * realRelDeg α β p := by
  simp only [realRelDeg, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_max_of_nonneg _ _ hc, mul_zero]

private lemma realRelDeg_add_le (α β : ℝ) (p q : Fin 2 → ℝ) :
    realRelDeg α β (p + q) ≤ realRelDeg α β p + realRelDeg α β q := by
  simp only [realRelDeg, map_add, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

private lemma octBody_symm (α β r : ℝ) : ∀ p ∈ octBody α β r, -p ∈ octBody α β r :=
  fun p hp ↦ by change realRelDeg α β (-p) < r; rwa [realRelDeg_neg]

private lemma octBody_convex (α β r : ℝ) : Convex ℝ (octBody α β r) := by
  intro p hp q hq t s ht hs hts
  change realRelDeg α β (t • p + s • q) < r
  have hle : realRelDeg α β (t • p + s • q) ≤ t * realRelDeg α β p + s * realRelDeg α β q :=
    (realRelDeg_add_le α β _ _).trans_eq (by
      rw [realRelDeg_smul_of_nonneg α β ht, realRelDeg_smul_of_nonneg α β hs])
  have hp' : realRelDeg α β p < r := hp; have hq' : realRelDeg α β q < r := hq
  have htr : t * r + s * r = r := by rw [← add_mul, hts, one_mul]
  rcases eq_or_lt_of_le ht with rfl | ht'
  · rw [zero_add] at hts; subst hts; simp only [zero_mul, one_mul, zero_add] at hle; linarith
  · linarith [mul_lt_mul_of_pos_left hp' ht', mul_le_mul_of_nonneg_left hq'.le hs]

private lemma octBody_eq_smul (α β : ℝ) {r : ℝ} (hr : 0 < r) :
    octBody α β r = r • octBody α β 1 := by
  ext p; simp only [octBody, Set.mem_ofPred_eq, Set.mem_smul_set]
  refine ⟨fun hp ↦ ⟨r⁻¹ • p, ?_, smul_inv_smul₀ hr.ne' p⟩, fun ⟨q, hq, hqp⟩ ↦ ?_⟩
  · rw [realRelDeg_smul_of_nonneg α β (inv_nonneg.mpr hr.le)]
    exact (inv_mul_lt_iff₀ hr).mpr (by simpa using hp)
  · rw [← hqp, realRelDeg_smul_of_nonneg α β hr.le]; nlinarith

private lemma realRelDeg_eq_relDeg {a b D : ℕ} (hD : 0 < D) {z : Fin 4 → ℤ}
    (hz : z ∈ relLattice (fourVec a b D)) :
    realRelDeg ((a : ℝ) / (D : ℝ)) ((b : ℝ) / (D : ℝ)) ![(z 1 : ℝ), (z 2 : ℝ)] =
      (relDeg z : ℝ) := by
  obtain ⟨hsum, hdot⟩ := mem_relLattice_iff.mp hz
  rw [Fin.sum_univ_four] at hsum hdot
  simp only [fourVec_zero, fourVec_one, fourVec_two, fourVec_three, mul_zero, zero_add] at hdot
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hsumR : (z 0 : ℝ) + (z 1 : ℝ) + (z 2 : ℝ) + (z 3 : ℝ) = 0 := by exact_mod_cast hsum
  have hdotR : (z 1 : ℝ) * (a : ℝ) + (z 2 : ℝ) * (b : ℝ) + (z 3 : ℝ) * (D : ℝ) = 0 := by
    exact_mod_cast hdot
  have hcoord : ∀ i : Fin 4,
      liftCoord ((a : ℝ) / (D : ℝ)) ((b : ℝ) / (D : ℝ)) ![(z 1 : ℝ), (z 2 : ℝ)] i = (z i : ℝ) := by
    intro i; fin_cases i
    · change ((a : ℝ) / (D : ℝ) - 1) * (z 1 : ℝ) + ((b : ℝ) / (D : ℝ) - 1) * (z 2 : ℝ) = (z 0 : ℝ)
      field_simp; linear_combination hdotR - (D : ℝ) * hsumR
    · rfl
    · rfl
    · change -((a : ℝ) / (D : ℝ) * (z 1 : ℝ) + (b : ℝ) / (D : ℝ) * (z 2 : ℝ)) = (z 3 : ℝ)
      field_simp; linear_combination -hdotR
  have hmax : ∀ x : ℤ, max (x : ℝ) 0 = (x.toNat : ℝ) := fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [max_eq_left (by exact_mod_cast hx)]; exact_mod_cast (Int.toNat_of_nonneg hx).symm
    · rw [max_eq_right (by exact_mod_cast hx.le), Int.toNat_of_nonpos hx.le, Nat.cast_zero]
  rw [realRelDeg, relDeg_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i, hmax, posPart_def]

end RealRelDeg

/-! ### Unit Triangle Volume and Octagon Volume Lower Bound -/

section OctagonVolume

private def unitTri : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}

private lemma isOpen_unitTri : IsOpen unitTri :=
  (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).inter
    ((isOpen_lt continuous_const (continuous_apply (1 : Fin 2))).inter
      (isOpen_lt ((continuous_apply (0 : Fin 2)).add (continuous_apply (1 : Fin 2)))
        continuous_const))

private lemma volume_unitTri : MeasureTheory.volume unitTri = ENNReal.ofReal (1 / 2) := by
  let sq : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1
  let upperTri : Set (Fin 2 → ℝ) := {p | p 0 < 1 ∧ p 1 < 1 ∧ 1 < p 0 + p 1}
  let diag : Set (Fin 2 → ℝ) := {p | p 0 + p 1 = 1}
  have hsq_vol : MeasureTheory.volume sq = 1 := by
    simp [sq, MeasureTheory.volume_pi_pi, Real.volume_Ioo]
  have hupper_vol : MeasureTheory.volume upperTri = MeasureTheory.volume unitTri := by
    have heq : upperTri = ((-(fun _ : Fin 2 ↦ (1 : ℝ))) + ·) ⁻¹' ((-1 : ℝ) • unitTri) := by
      ext q; simp only [upperTri, unitTri, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0),
        inv_neg, inv_one, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply]
      exact ⟨fun ⟨h0, h1, hs⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
        fun ⟨h0, h1, hs⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
    rw [heq, MeasureTheory.measure_preimage_add, MeasureTheory.Measure.addHaar_smul]; simp
  have hdiag_vol : MeasureTheory.volume diag = 0 := by
    let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
      ⟨⟨fun p ↦ p 0 + p 1, fun _ _ ↦ by simp; ring⟩, fun _ _ ↦ by simp; ring⟩
    have hker_ne : LinearMap.ker f ≠ ⊤ := fun htop ↦ by
      have hmem : (![1, 0] : Fin 2 → ℝ) ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem; change (1 : ℝ) + 0 = 0 at hmem; norm_num at hmem
    have heq : diag = ((-(![1, 0] : Fin 2 → ℝ)) + ·) ⁻¹' (LinearMap.ker f : Set (Fin 2 → ℝ)) := by
      ext p; simp only [diag, f, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
        LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.neg_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [heq, MeasureTheory.measure_preimage_add]
    exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker f) hker_ne
  have hopen_upper : IsOpen upperTri :=
    (isOpen_lt (continuous_apply (0 : Fin 2)) continuous_const).inter
      ((isOpen_lt (continuous_apply (1 : Fin 2)) continuous_const).inter
        (isOpen_lt continuous_const
          ((continuous_apply (0 : Fin 2)).add (continuous_apply (1 : Fin 2)))))
  have hdisj : Disjoint unitTri upperTri :=
    Set.disjoint_left.mpr fun _ hp1 hp2 ↦ by linarith [hp1.2.2, hp2.2.2]
  have hsub1 : unitTri ∪ upperTri ⊆ sq := fun p hp i _ ↦ by
    rcases hp with ⟨h0, h1, hsum⟩ | ⟨h0, h1, hsum⟩ <;>
      match i with | 0 | 1 => exact ⟨by linarith, by linarith⟩
  have hsub2 : sq ⊆ (unitTri ∪ upperTri) ∪ diag := fun p hp ↦ by
    have hp0 := hp 0 (Set.mem_univ _); have hp1 := hp 1 (Set.mem_univ _)
    rcases lt_trichotomy (p 0 + p 1) 1 with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hp0.1, hp1.1, hlt⟩)
    · exact Or.inr heq
    · exact Or.inl (Or.inr ⟨hp0.2, hp1.2, hgt⟩)
  have htwo : 2 * MeasureTheory.volume unitTri = 1 := by
    rw [two_mul]; nth_rw 2 [← hupper_vol]
    refine le_antisymm
      ((MeasureTheory.measure_union hdisj hopen_upper.measurableSet).symm.trans_le
        ((MeasureTheory.measure_mono hsub1).trans_eq hsq_vol)) ?_
    calc (1 : ENNReal) = MeasureTheory.volume sq := hsq_vol.symm
      _ ≤ MeasureTheory.volume ((unitTri ∪ upperTri) ∪ diag) := MeasureTheory.measure_mono hsub2
      _ ≤ MeasureTheory.volume (unitTri ∪ upperTri) + MeasureTheory.volume diag :=
        MeasureTheory.measure_union_le _ _
      _ = MeasureTheory.volume unitTri + MeasureTheory.volume upperTri := by
        rw [MeasureTheory.measure_union hdisj hopen_upper.measurableSet, hdiag_vol, add_zero]
  calc MeasureTheory.volume unitTri
      = (2 : ENNReal)⁻¹ * (2 * MeasureTheory.volume unitTri) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ = ENNReal.ofReal (1 / 2) := by
      rw [htwo, mul_one, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private def triMap (v w : Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := p 0 • v + p 1 • w
  map_add' p q := by ext i; simp; ring
  map_smul' c p := by ext i; simp; ring

private def openTri (v w : Fin 2 → ℝ) : Set (Fin 2 → ℝ) := triMap v w '' unitTri

private lemma det_triMap (v w : Fin 2 → ℝ) :
    LinearMap.det (triMap v w) = v 0 * w 1 - v 1 * w 0 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]; simp [triMap]; ring

private lemma volume_openTri (v w : Fin 2 → ℝ) :
    MeasureTheory.volume (openTri v w) = ENNReal.ofReal (|v 0 * w 1 - v 1 * w 0| / 2) := by
  rw [openTri, MeasureTheory.Measure.addHaar_image_linearMap, det_triMap, volume_unitTri,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]

private lemma measurableSet_openTri {v w : Fin 2 → ℝ} (hdet : v 0 * w 1 - v 1 * w 0 ≠ 0) :
    MeasurableSet (openTri v w) := by
  let e := ((triMap v w).equivOfDetNeZero (by rwa [det_triMap])).toContinuousLinearEquiv
  have heq : openTri v w = e.symm ⁻¹' unitTri := by
    rw [← ContinuousLinearEquiv.image_eq_preimage_symm e unitTri]; rfl
  rw [heq]; exact (isOpen_unitTri.preimage e.symm.continuous).measurableSet

private noncomputable def octVert (α β : ℝ) : Fin 8 → (Fin 2 → ℝ)
  | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![-((1 - β) / (1 - α)), 1] | 3 => ![-1, α / β]
  | 4 => ![-1, 0] | 5 => ![0, -1] | 6 => ![(1 - β) / (1 - α), -1] | 7 => ![1, -(α / β)]

private noncomputable def octTri (α β : ℝ) (k : Fin 8) : Set (Fin 2 → ℝ) :=
  openTri (octVert α β k) (octVert α β (k + 1))

private noncomputable def octArea (α β : ℝ) : ℝ :=
  2 + (α + (1 - β)) + α * (1 - β) * (β - α) / (β * (1 - α))

private noncomputable def octDet (α β : ℝ) (k : Fin 8) : ℝ :=
  octVert α β k 0 * octVert α β (k + 1) 1 - octVert α β k 1 * octVert α β (k + 1) 0

private lemma octVert_add_four (α β : ℝ) (k : Fin 8) : octVert α β (k + 4) = -octVert α β k := by
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => ext i; fin_cases i <;> simp [octVert]

private lemma octDet_add_four (α β : ℝ) (k : Fin 8) : octDet α β (k + 4) = octDet α β k := by
  simp only [octDet, add_right_comm k 4 1, octVert_add_four, Pi.neg_apply]; ring

private lemma liftCoord_octVert {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    liftCoord α β (octVert α β 0) = ![α - 1, 1, 0, -α] ∧
    liftCoord α β (octVert α β 1) = ![β - 1, 0, 1, -β] ∧
    liftCoord α β (octVert α β 2) = ![0, -((1 - β) / (1 - α)), 1, (α - β) / (1 - α)] ∧
    liftCoord α β (octVert α β 3) = ![(β - α) / β, -1, α / β, 0] := by
  have h1α : 1 - α ≠ 0 := by linarith
  have hβ0 : β ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i; match i with
      | 0 | 1 | 2 | 3 =>
        simp only [liftCoord, LinearMap.coe_mk, AddHom.coe_mk, octVert,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        first | done | (ring; done) | (field_simp [h1α, hβ0]; done) |
          (field_simp [h1α, hβ0]; ring))

private lemma realRelDeg_octVert {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    (k : Fin 8) : realRelDeg α β (octVert α β k) = 1 := by
  obtain ⟨hv0, hv1, hv2, hv3⟩ := liftCoord_octVert hα hαβ hβ
  have h1α : 0 < 1 - α := by linarith
  have hβ0 : 0 < β := by linarith
  have hc1 : 0 < (1 - β) / (1 - α) := div_pos (by linarith) h1α
  have hc2 : 0 < α / β := div_pos hα hβ0
  have hlow : ∀ j : Fin 8, j.val < 4 → realRelDeg α β (octVert α β j) = 1 := fun j hj ↦ by
    rw [realRelDeg, Fin.sum_univ_four]
    match j with
    | 0 =>
      rw [hv0]; dsimp
      rw [max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right (le_refl _), max_eq_right (by linarith)]; ring
    | 1 =>
      rw [hv1]; dsimp
      rw [max_eq_right (by linarith), max_eq_right (le_refl _),
        max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    | 2 =>
      rw [hv2]; dsimp
      rw [max_eq_right (le_refl _), max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) h1α.le)]; ring
    | 3 =>
      rw [hv3]; dsimp
      rw [max_eq_left (div_nonneg (by linarith) hβ0.le), max_eq_right (by linarith),
        max_eq_left hc2.le, max_eq_right (le_refl _)]; field_simp [hβ0.ne']; ring
    | 4 | 5 | 6 | 7 => omega
  by_cases hk : k.val < 4
  · exact hlow k hk
  · have hkeq : k = ⟨k.val - 4, by omega⟩ + 4 := by ext; simp [Fin.val_add]; omega
    rw [hkeq, octVert_add_four, realRelDeg_neg]; exact hlow ⟨k.val - 4, by omega⟩ (by omega)

private def octSign : Fin 8 → Fin 4 → Bool
  | 0 => ![false, true, true, false]  | 1 => ![false, false, true, false]
  | 2 => ![true, false, true, false]  | 3 => ![true, false, true, true]
  | 4 => ![true, false, false, true]  | 5 => ![true, true, false, true]
  | 6 => ![false, true, false, true]  | 7 => ![false, true, false, false]

private def signProp : Bool → ℝ → Prop
  | true, x => 0 < x
  | false, x => x < 0

private lemma octSign_add_four : ∀ (k : Fin 8) (m : Fin 4), octSign (k + 4) m = !octSign k m := by
  decide

private lemma octSign_diff : ∀ i j : Fin 8, i ≠ j → ∃ m : Fin 4, octSign i m ≠ octSign j m := by
  decide

private lemma octTri_sign {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    (k : Fin 8) {q : Fin 2 → ℝ} (hq : q ∈ octTri α β k) (m : Fin 4) :
    signProp (octSign k m) (liftCoord α β q m) := by
  obtain ⟨p, ⟨hp0, hp1, _⟩, rfl⟩ := hq
  change signProp (octSign k m)
    (liftCoord α β (p 0 • octVert α β k + p 1 • octVert α β (k + 1)) m)
  rw [map_add, map_smul, map_smul]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨hv0, hv1, hv2, hv3⟩ := liftCoord_octVert hα hαβ hβ
  have h1α : 0 < 1 - α := by linarith
  have hβ0 : 0 < β := by linarith
  have hc1 : 0 < (1 - β) / (1 - α) := div_pos (by linarith) h1α
  have hc2 : 0 < α / β := div_pos hα hβ0
  have h23 : (α - β) / (1 - α) < 0 := div_neg_of_neg_of_pos (by linarith) h1α
  have h30 : 0 < (β - α) / β := div_pos (by linarith) hβ0
  have hv4 : liftCoord α β (octVert α β 4) = ![1 - α, -1, 0, α] := by
    rw [show (4 : Fin 8) = 0 + 4 from rfl, octVert_add_four, map_neg, hv0]
    ext i; fin_cases i <;> simp
  have hlow : ∀ k₀ : Fin 8, k₀.val < 4 → ∀ m₀ : Fin 4, signProp (octSign k₀ m₀)
        (p 0 * liftCoord α β (octVert α β k₀) m₀ +
         p 1 * liftCoord α β (octVert α β (k₀ + 1)) m₀) := fun k₀ hk₀ m₀ ↦ by
    match k₀ with
    | 0 =>
      rw [show (0 : Fin 8) + 1 = 1 from rfl, hv0, hv1]
      match m₀ with | 0 | 1 | 2 | 3 => dsimp [octSign, signProp]; nlinarith
    | 1 =>
      rw [show (1 : Fin 8) + 1 = 2 from rfl, hv1, hv2]
      match m₀ with | 0 | 1 | 2 | 3 => dsimp [octSign, signProp]; nlinarith
    | 2 =>
      rw [show (2 : Fin 8) + 1 = 3 from rfl, hv2, hv3]
      match m₀ with | 0 | 1 | 2 | 3 => dsimp [octSign, signProp]; nlinarith
    | 3 =>
      rw [show (3 : Fin 8) + 1 = 4 from rfl, hv3, hv4]
      match m₀ with | 0 | 1 | 2 | 3 => dsimp [octSign, signProp]; nlinarith
    | 4 | 5 | 6 | 7 => omega
  by_cases hk : k.val < 4
  · exact hlow k hk m
  · let k₀ : Fin 8 := ⟨k.val - 4, by omega⟩
    have hkeq : k = k₀ + 4 := by ext; simp [k₀, Fin.val_add]; omega
    have hflip : ∀ b : Bool, ∀ x : ℝ, signProp b x → signProp (!b) (-x) := fun b x hx ↦ by
      cases b
      · exact neg_pos.mpr hx
      · exact neg_lt_zero.mpr hx
    rw [hkeq, octSign_add_four k₀ m, octVert_add_four, add_right_comm, octVert_add_four,
      map_neg, map_neg, Pi.neg_apply, Pi.neg_apply,
      show p 0 * -liftCoord α β (octVert α β k₀) m +
        p 1 * -liftCoord α β (octVert α β (k₀ + 1)) m =
        -(p 0 * liftCoord α β (octVert α β k₀) m +
          p 1 * liftCoord α β (octVert α β (k₀ + 1)) m) by ring]
    exact hflip _ _ (hlow k₀ (by simp [k₀]; omega) m)

private lemma volume_octBody_scale_ge {α β r : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    (hr : 0 < r) :
    ENNReal.ofReal (r ^ 2 * octArea α β) ≤ MeasureTheory.volume (octBody α β r) := by
  have h1α : 0 < 1 - α := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hβ0 : 0 < β := by linarith
  have hd0 : octDet α β 0 = 1 := by simp [octDet, octVert]
  have hd1 : octDet α β 1 = (1 - β) / (1 - α) := by
    change 0 * 1 - 1 * -((1 - β) / (1 - α)) = _; ring
  have hd2 : octDet α β 2 = (β - α) / (β * (1 - α)) := by
    change -((1 - β) / (1 - α)) * (α / β) - 1 * -1 = _; field_simp [h1α.ne', hβ0.ne']; ring
  have hd3 : octDet α β 3 = α / β := by change -1 * 0 - α / β * -1 = _; ring
  have hdet_pos : ∀ k : Fin 8, 0 < octDet α β k := fun k ↦ by
    have hlow : ∀ j : Fin 8, j.val < 4 → 0 < octDet α β j := fun j hj ↦ by
      match j with
      | 0 => rw [hd0]; positivity
      | 1 => rw [hd1]; positivity
      | 2 => rw [hd2]; exact div_pos (by linarith) (by positivity)
      | 3 => rw [hd3]; positivity
      | 4 | 5 | 6 | 7 => omega
    by_cases hk : k.val < 4
    · exact hlow k hk
    · have hkeq : k = ⟨k.val - 4, by omega⟩ + 4 := by ext; simp [Fin.val_add]; omega
      rw [hkeq, octDet_add_four]; exact hlow ⟨k.val - 4, by omega⟩ (by omega)
  have hsum_det : ∑ k : Fin 8, octDet α β k / 2 = octArea α β := by
    rw [Fin.sum_univ_eight]
    change octDet α β 0 / 2 + octDet α β 1 / 2 + octDet α β 2 / 2 + octDet α β 3 / 2 +
      octDet α β (0 + 4) / 2 + octDet α β (1 + 4) / 2 + octDet α β (2 + 4) / 2 +
      octDet α β (3 + 4) / 2 = octArea α β
    rw [octDet_add_four, octDet_add_four, octDet_add_four, octDet_add_four, hd0, hd1, hd2, hd3,
      octArea]; field_simp [h1α.ne', hβ0.ne']; ring
  have hdisj : Set.Pairwise ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))
      (Function.onFun Disjoint (octTri α β)) := fun i _ j _ hij ↦
    Set.disjoint_left.mpr fun q hqi hqj ↦ by
      obtain ⟨m, hm⟩ := octSign_diff i j hij
      have hi := octTri_sign hα hαβ hβ i hqi m; have hj := octTri_sign hα hαβ hβ j hqj m
      cases hbi : octSign i m <;> cases hbj : octSign j m <;>
        simp only [hbi, hbj, signProp] at hi hj hm
      · exact hm rfl
      · linarith
      · linarith
      · exact hm rfl
  have hsub : (⋃ k ∈ (Finset.univ : Finset (Fin 8)), octTri α β k) ⊆ octBody α β 1 :=
    Set.iUnion₂_subset fun k _ _ ⟨p, ⟨hp0, hp1, hpsum⟩, hp⟩ ↦ by
      rw [← hp]; change realRelDeg α β (p 0 • octVert α β k + p 1 • octVert α β (k + 1)) < 1
      calc realRelDeg α β (p 0 • octVert α β k + p 1 • octVert α β (k + 1))
          ≤ realRelDeg α β (p 0 • octVert α β k) + realRelDeg α β (p 1 • octVert α β (k + 1)) :=
            realRelDeg_add_le α β _ _
        _ = p 0 + p 1 := by
            rw [realRelDeg_smul_of_nonneg α β hp0.le, realRelDeg_smul_of_nonneg α β hp1.le,
              realRelDeg_octVert hα hαβ hβ k, realRelDeg_octVert hα hαβ hβ (k + 1),
              mul_one, mul_one]
        _ < 1 := hpsum
  have hvol1 : ENNReal.ofReal (octArea α β) ≤ MeasureTheory.volume (octBody α β 1) := by
    calc ENNReal.ofReal (octArea α β)
        = ENNReal.ofReal (∑ k : Fin 8, octDet α β k / 2) := by rw [hsum_det]
      _ = ∑ k : Fin 8, ENNReal.ofReal (octDet α β k / 2) :=
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ div_nonneg (hdet_pos k).le (by norm_num)
      _ = ∑ k : Fin 8, MeasureTheory.volume (octTri α β k) := Finset.sum_congr rfl fun k _ ↦ by
          rw [octTri, volume_openTri]
          change ENNReal.ofReal (octDet α β k / 2) = ENNReal.ofReal (|octDet α β k| / 2)
          rw [abs_of_pos (hdet_pos k)]
      _ = MeasureTheory.volume (⋃ k ∈ (Finset.univ : Finset (Fin 8)), octTri α β k) :=
          (MeasureTheory.measure_biUnion_finset hdisj
            fun k _ ↦ measurableSet_openTri (hdet_pos k).ne').symm
      _ ≤ MeasureTheory.volume (octBody α β 1) := MeasureTheory.measure_mono hsub
  rw [octBody_eq_smul α β hr, MeasureTheory.Measure.addHaar_smul_of_nonneg _ hr.le,
    Module.finrank_fin_fun, ENNReal.ofReal_mul (sq_nonneg r)]
  exact mul_le_mul_of_nonneg_left hvol1 (zero_le : (0 : ENNReal) ≤ _)

end OctagonVolume

/-! ### Minkowski Bound on Zero-Defect Relation Lattices -/

section MinkowskiBound

private lemma lt_relDeg_of_defect_zero {a b D h : ℕ} (hzero : defect h (fourSet a b D) = 0)
    {z : Fin 4 → ℤ} (hzL : z ∈ relLattice (fourVec a b D)) (hz0 : z ≠ 0) : h < relDeg z := by
  by_contra hle; push Not at hle
  have hle_def := multisetCount_sub_relDeg_le_defect (mem_activeRelFinset.mpr ⟨hzL, hz0, hle⟩)
  have hpos : 1 ≤ multisetCount (h - relDeg z) :=
    multisetCount_zero ▸ multisetCount_mono (Nat.zero_le _)
  omega

private lemma minkowski_diam_ineq {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hzero : defect h (fourSet a b D) = 0) :
    (h + 1) ^ 2 * (2 * D + (a + (D - b))) < 4 * D ^ 2 := by
  let α : ℝ := (a : ℝ) / (D : ℝ); let β : ℝ := (b : ℝ) / (D : ℝ)
  have hDpos : 0 < D := by omega
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hα : 0 < α := div_pos (Nat.cast_pos.mpr ha) hDR
  have hαβ : α < β := div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hDR
  have hβ : β < 1 := (div_lt_one hDR).mpr (Nat.cast_lt.mpr hbD)
  have hpos_extra : 0 < α * (1 - β) * (β - α) / (β * (1 - α)) :=
    div_pos (mul_pos (mul_pos hα (by linarith)) (by linarith)) (mul_pos (by linarith) (by linarith))
  have harea_le : ((h + 1 : ℕ) : ℝ) ^ 2 * octArea α β ≤ 4 * (D : ℝ) := by
    by_contra hgt; push Not at hgt
    obtain ⟨e₁, e₂, he₁, he₂, hdet, _⟩ := exists_relLattice_basis ha hab hgcd
    let b₁ : Fin 2 → ℝ := ![(e₁ 1 : ℝ), (e₁ 2 : ℝ)]
    let b₂ : Fin 2 → ℝ := ![(e₂ 1 : ℝ), (e₂ 2 : ℝ)]
    let v : Fin 2 → (Fin 2 → ℝ) := ![b₁, b₂]
    have hdetR : (e₁ 1 : ℝ) * (e₂ 2 : ℝ) - (e₁ 2 : ℝ) * (e₂ 1 : ℝ) = (D : ℝ) := by
      exact_mod_cast hdet
    have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      rw [Fin.sum_univ_two] at hc
      have h0 : c 0 * (e₁ 1 : ℝ) + c 1 * (e₂ 1 : ℝ) = 0 := by
        simpa [v, b₁, b₂] using congrFun hc 0
      have h1 : c 0 * (e₁ 2 : ℝ) + c 1 * (e₂ 2 : ℝ) = 0 := by
        simpa [v, b₁, b₂] using congrFun hc 1
      have hm0 : c 0 * (D : ℝ) = 0 := by
        linear_combination (e₂ 2 : ℝ) * h0 - (e₂ 1 : ℝ) * h1 - c 0 * hdetR
      have hm1 : c 1 * (D : ℝ) = 0 := by
        linear_combination (e₁ 1 : ℝ) * h1 - (e₁ 2 : ℝ) * h0 - c 1 * hdetR
      match i with
      | 0 => exact (mul_eq_zero.mp hm0).resolve_right hDR.ne'
      | 1 => exact (mul_eq_zero.mp hm1).resolve_right hDR.ne'
    let bas : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hbas_coe : (bas : Fin 2 → Fin 2 → ℝ) = v :=
      coe_basisOfLinearIndependentOfCardEqFinrank hli _
    let L : Submodule ℤ (Fin 2 → ℝ) := Submodule.span ℤ (Set.range bas)
    have _ : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
    have hvolF : MeasureTheory.volume (ZSpan.fundamentalDomain bas) = ENNReal.ofReal (D : ℝ) := by
      rw [ZSpan.volume_fundamentalDomain bas, hbas_coe, Matrix.det_fin_two]
      change ENNReal.ofReal |(e₁ 1 : ℝ) * (e₂ 2 : ℝ) - (e₁ 2 : ℝ) * (e₂ 1 : ℝ)| = _
      rw [hdetR, abs_of_pos hDR]
    have hmink_lt : MeasureTheory.volume (ZSpan.fundamentalDomain bas) *
        2 ^ Module.finrank ℝ (Fin 2 → ℝ) <
        MeasureTheory.volume (octBody α β ((h + 1 : ℕ) : ℝ)) := by
      have hposR : 0 < ((h + 1 : ℕ) : ℝ) ^ 2 * octArea α β := by
        have : 0 < octArea α β := by simp only [octArea]; linarith
        positivity
      calc MeasureTheory.volume (ZSpan.fundamentalDomain bas) * 2 ^ Module.finrank ℝ (Fin 2 → ℝ)
          = ENNReal.ofReal (D : ℝ) * ENNReal.ofReal 4 := by
            rw [hvolF, Module.finrank_fin_fun]; norm_num
        _ = ENNReal.ofReal (4 * (D : ℝ)) := by rw [← ENNReal.ofReal_mul hDR.le, mul_comm]
        _ < ENNReal.ofReal (((h + 1 : ℕ) : ℝ) ^ 2 * octArea α β) :=
            (ENNReal.ofReal_lt_ofReal_iff hposR).mpr hgt
        _ ≤ MeasureTheory.volume (octBody α β ((h + 1 : ℕ) : ℝ)) :=
            volume_octBody_scale_ge hα hαβ hβ (by positivity)
    obtain ⟨x, hx0, hxK⟩ :=
      MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
        (ZSpan.isAddFundamentalDomain' bas MeasureTheory.volume)
        (octBody_symm α β _) (octBody_convex α β _) hmink_lt
    have hxrep := (bas.mem_span_iff_repr_mem ℤ (x : Fin 2 → ℝ)).mp x.2
    obtain ⟨m, hm⟩ := hxrep 0; obtain ⟨n, hn⟩ := hxrep 1
    have hx_eq : (x : Fin 2 → ℝ) = (m : ℝ) • b₁ + (n : ℝ) • b₂ := by
      have hsum := bas.sum_repr (x : Fin 2 → ℝ); rw [Fin.sum_univ_two] at hsum
      rw [← hsum, show bas 0 = b₁ by simpa [v] using congrFun hbas_coe 0,
        show bas 1 = b₂ by simpa [v] using congrFun hbas_coe 1,
        show bas.repr (x : Fin 2 → ℝ) 0 = (m : ℝ) by simpa using hm.symm,
        show bas.repr (x : Fin 2 → ℝ) 1 = (n : ℝ) by simpa using hn.symm]
    let z : Fin 4 → ℤ := m • e₁ + n • e₂
    have hzL : z ∈ relLattice (fourVec a b D) :=
      (relLattice (fourVec a b D)).add_mem
        ((relLattice _).smul_mem m he₁) ((relLattice _).smul_mem n he₂)
    have hzx : ![(z 1 : ℝ), (z 2 : ℝ)] = (x : Fin 2 → ℝ) := by
      rw [hx_eq]; ext i; fin_cases i <;> simp [z, b₁, b₂]
    have hz0 : z ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (by rw [← hzx, h0]; ext i; fin_cases i <;> simp))
    have hdeg_nat : relDeg z < h + 1 := by
      exact_mod_cast (show (relDeg z : ℝ) < ((h + 1 : ℕ) : ℝ) by
        rw [← realRelDeg_eq_relDeg hDpos hzL, hzx]; exact hxK)
    have := lt_relDeg_of_defect_zero hzero hzL hz0; omega
  have hstrict : ((h + 1 : ℕ) : ℝ) ^ 2 * (2 + (α + (1 - β))) < 4 * (D : ℝ) := by
    have : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) ^ 2 := by positivity
    simp only [octArea] at harea_le; nlinarith
  have hsum_eq : (2 + (α + (1 - β))) * (D : ℝ) = 2 * (D : ℝ) + ((a + (D - b) : ℕ) : ℝ) := by
    simp only [α, β, Nat.cast_add, Nat.cast_sub hbD.le]; field_simp [hDR.ne']
  have hmulD : ((h + 1 : ℕ) : ℝ) ^ 2 * (2 * (D : ℝ) + ((a + (D - b) : ℕ) : ℝ)) <
      4 * (D : ℝ) ^ 2 := by
    calc ((h + 1 : ℕ) : ℝ) ^ 2 * (2 * (D : ℝ) + ((a + (D - b) : ℕ) : ℝ))
        = ((h + 1 : ℕ) : ℝ) ^ 2 * (2 + (α + (1 - β))) * (D : ℝ) := by rw [← hsum_eq]; ring
      _ < 4 * (D : ℝ) * (D : ℝ) := mul_lt_mul_of_pos_right hstrict hDR
      _ = 4 * (D : ℝ) ^ 2 := by ring
  exact_mod_cast hmulD

private lemma gcd_mul_succ_le_edge_sum {a b D h : ℕ} (ha : 0 < a) (hbD : b < D)
    (hzero : defect h (fourSet a b D) = 0) : Nat.gcd a (D - b) * (h + 1) ≤ a + (D - b) := by
  let g := Nat.gcd a (D - b); let a' := a / g; let c' := (D - b) / g
  have ha_eq : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a (D - b))
  have hc_eq : g * c' = D - b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a (D - b))
  have ha'_pos : 0 < a' :=
    Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a (D - b))) (Nat.gcd_pos_of_pos_left _ ha)
  let w : Fin 4 → ℤ := ![-(c' : ℤ), (c' : ℤ), (a' : ℤ), -(a' : ℤ)]
  have hwL : w ∈ relLattice (fourVec a b D) := by
    rw [mem_relLattice_iff, Fin.sum_univ_four, Fin.sum_univ_four]
    change -(c' : ℤ) + (c' : ℤ) + (a' : ℤ) + -(a' : ℤ) = 0 ∧
      -(c' : ℤ) * 0 + (c' : ℤ) * (a : ℤ) + (a' : ℤ) * (b : ℤ) + -(a' : ℤ) * (D : ℤ) = 0
    refine ⟨by ring, ?_⟩
    have haZ : (a : ℤ) = (g : ℤ) * (a' : ℤ) := by exact_mod_cast ha_eq.symm
    have hDbZ : (D : ℤ) - (b : ℤ) = (g : ℤ) * (c' : ℤ) := by
      have : ((D - b : ℕ) : ℤ) = (g : ℤ) * (c' : ℤ) := by exact_mod_cast hc_eq.symm
      omega
    linear_combination (c' : ℤ) * haZ - (a' : ℤ) * hDbZ
  have hw0 : w ≠ 0 := fun h0 ↦ by have h2 : (a' : ℤ) = 0 := congrFun h0 2; omega
  have hdeg : relDeg w = a' + c' := by
    rw [relDeg_def, Fin.sum_univ_four]
    change (-(c' : ℤ)).toNat + (c' : ℤ).toNat + (a' : ℤ).toNat + (-(a' : ℤ)).toNat = a' + c'
    rw [Int.toNat_of_nonpos (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg c')),
      Int.toNat_of_nonpos (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg a')),
      Int.toNat_natCast, Int.toNat_natCast]; omega
  have hlt := lt_relDeg_of_defect_zero hzero hwL hw0; rw [hdeg] at hlt
  calc g * (h + 1) ≤ g * (a' + c') := Nat.mul_le_mul_left g hlt
    _ = a + (D - b) := by rw [Nat.mul_add, ha_eq, hc_eq]

private lemma two_mul_choose_add_two (h : ℕ) : 2 * Nat.choose (h + 2) 2 = (h + 2) * (h + 1) := by
  rw [Nat.choose_two_right, show h + 2 - 1 = h + 1 by omega]
  exact Nat.mul_div_cancel' (mul_comm (h + 2) (h + 1) ▸ (Nat.even_mul_succ_self (h + 1)).two_dvd)

end MinkowskiBound

/-! ### Ruler Lower Bounds and Universal Diameter Bounds -/

section MainLowerBounds

/-- Every normalized four-element `B_h`-set `fourSet a b D` satisfies `Nat.choose (h + 2) 2 ≤ D`. -/
theorem choose_le_diam_of_defect_zero {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hzero : defect h (fourSet a b D) = 0) :
    Nat.choose (h + 2) 2 ≤ D := by
  by_contra hlt; push Not at hlt
  have hmink := minkowski_diam_ineq ha hab hbD hgcd hzero
  have hedge : h + 1 ≤ a + (D - b) := by
    have := gcd_mul_succ_le_edge_sum ha hbD hzero
    have : 1 ≤ Nat.gcd a (D - b) := Nat.gcd_pos_of_pos_left (D - b) ha
    nlinarith
  have hltZ : ((h : ℤ) + 1) ^ 2 * (2 * (D : ℤ) + (h : ℤ) + 1) < 4 * (D : ℤ) ^ 2 := by
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.add_le_add_left hedge _)).trans_lt hmink
  have h2DZ : 2 * (D : ℤ) ≤ (h : ℤ) ^ 2 + 3 * (h : ℤ) := by
    exact_mod_cast (by have := two_mul_choose_add_two h; nlinarith : 2 * D ≤ h ^ 2 + 3 * h)
  have hprod : 0 ≤ (2 * (D : ℤ) - 2) * ((h : ℤ) ^ 2 + 3 * (h : ℤ) - 2 * (D : ℤ)) :=
    mul_nonneg (by omega) (by linarith)
  have hid : ((h : ℤ) + 1) ^ 2 * (2 * (D : ℤ) + (h : ℤ) + 1) - 4 * (D : ℤ) ^ 2 =
      (2 * (D : ℤ) - 2) * ((h : ℤ) ^ 2 + 3 * (h : ℤ) - 2 * (D : ℤ)) +
      ((h : ℤ) + 1) * ((h : ℤ) ^ 2 + 3 * (h : ℤ) - 2 * (D : ℤ)) +
      ((h : ℤ) ^ 2 + 6 * (h : ℤ) + 1) := by ring
  nlinarith

/-- Every four-element integer `B_h`-set satisfies `Nat.choose (h + 2) 2 ≤ normDiam A`. -/
theorem choose_le_normDiam_of_defect_zero {A : Finset ℤ} (hA : A.card = 4) {h : ℕ}
    (hzero : defect h A = 0) : Nat.choose (h + 2) 2 ≤ normDiam A := by
  obtain ⟨a, b, D, ha, hab, hbD, hgcd, _, hDnd, hcard_eq⟩ :=
    exists_normalized_fourSet_eq_card_nsmul A hA h
  have hzero' : defect h (fourSet a b D) = 0 := by rw [defect_def, hcard_eq, ← defect_def, hzero]
  exact hDnd ▸ choose_le_diam_of_defect_zero ha hab hbD hgcd hzero'

private lemma not_defect_zero_of_rel_witness {a b D h : ℕ}
    (hzero : defect h (fourSet a b D) = 0) (z : Fin 4 → ℤ)
    (hsum : z 0 + z 1 + z 2 + z 3 = 0) (hdot : z 1 * a + z 2 * b + z 3 * D = 0)
    (hz0 : z 2 ≠ 0) (hdeg : relDeg z ≤ h) : False := by
  have hzL : z ∈ relLattice (fourVec a b D) := by
    rw [mem_relLattice_iff, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [fourVec_zero, fourVec_one, fourVec_two, fourVec_three, mul_zero, zero_add]
    exact ⟨hsum, hdot⟩
  have hlt := lt_relDeg_of_defect_zero hzero hzL (fun h0 ↦ hz0 (congrFun h0 2))
  omega

/-- For `2 ≤ h ≤ 10`, every normalized four-element `B_h`-set `fourSet a b D` with `a + b ≤ D`
satisfies `maxRulerDiam h ≤ D`. -/
theorem maxRulerDiam_le_diam_of_defect_zero {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (habD : a + b ≤ D) (hh : 2 ≤ h) (hh10 : h ≤ 10)
    (hzero : defect h (fourSet a b D) = 0) : maxRulerDiam h ≤ D := by
  have hch : Nat.choose (h + 2) 2 ≤ D := choose_le_diam_of_defect_zero ha hab hbD hgcd hzero
  rw [maxRulerDiam_def]
  rcases Nat.mod_two_eq_zero_or_one h with heven | hodd
  · rw [heven, add_zero]; exact hch
  · rw [hodd]; by_contra hlt; push Not at hlt
    have hD : D = Nat.choose (h + 2) 2 := by omega
    have h2D : 2 * D = (h + 2) * (h + 1) := hD ▸ two_mul_choose_add_two h
    have hmink := minkowski_diam_ineq ha hab hbD hgcd hzero
    have h4D : 4 * D ^ 2 = (h + 1) ^ 2 * (2 * D + (h + 2)) := by
      rw [show 4 * D ^ 2 = (2 * D) ^ 2 by ring, h2D]; ring
    have hedge_lt : a + (D - b) < h + 2 := by
      rw [h4D] at hmink; have := Nat.lt_of_mul_lt_mul_left hmink; omega
    have hgcd_le := gcd_mul_succ_le_edge_sum ha hbD hzero
    have hg1 : 1 ≤ Nat.gcd a (D - b) := Nat.gcd_pos_of_pos_left (D - b) ha
    have hedge_eq : a + (D - b) = h + 1 := by nlinarith
    have hcop : Nat.gcd a (h + 1 - a) = 1 := by
      have : Nat.gcd a (D - b) = 1 := by nlinarith
      rwa [show h + 1 - a = D - b by omega]
    have h2a : 2 * a ≤ h + 1 := by omega
    have ha5 : a ≤ 5 := by omega
    interval_cases h <;> try omega
    all_goals
      interval_cases a <;> try omega
      all_goals try exact absurd hcop (by decide)
    · exact not_defect_zero_of_rel_witness hzero ![0, -1, 3, -2]
        (by norm_num) (by dsimp; omega) (by norm_num) (by decide)
    · exact not_defect_zero_of_rel_witness hzero ![0, -1, 4, -3]
        (by norm_num) (by dsimp; omega) (by norm_num) (by decide)
    · exact not_defect_zero_of_rel_witness hzero ![0, -1, 5, -4]
        (by norm_num) (by dsimp; omega) (by norm_num) (by decide)
    · exact not_defect_zero_of_rel_witness hzero ![1, -2, 6, -5]
        (by norm_num) (by dsimp; omega) (by norm_num) (by decide)
    · exact not_defect_zero_of_rel_witness hzero ![0, -1, 6, -5]
        (by norm_num) (by dsimp; omega) (by norm_num) (by decide)
    · exact not_defect_zero_of_rel_witness hzero ![1, -2, 7, -6]
        (by norm_num) (by dsimp; omega) (by norm_num) (by decide)

/-- For `2 ≤ h ≤ 10`, every four-element integer `B_h`-set satisfies
`maxRulerDiam h ≤ normDiam A`. -/
theorem maxRulerDiam_le_normDiam_of_defect_zero {A : Finset ℤ} (hA : A.card = 4) {h : ℕ}
    (hh : 2 ≤ h) (hh10 : h ≤ 10) (hzero : defect h A = 0) : maxRulerDiam h ≤ normDiam A := by
  obtain ⟨a, b, D, ha, hab, hbD, hgcd, habD, hDnd, hcard_eq⟩ :=
    exists_normalized_fourSet_eq_card_nsmul A hA h
  have hzero' : defect h (fourSet a b D) = 0 := by rw [defect_def, hcard_eq, ← defect_def, hzero]
  exact hDnd ▸ maxRulerDiam_le_diam_of_defect_zero ha hab hbD hgcd habD hh hh10 hzero'

/-- The maximal four-point sumset cardinality `multisetCount h` lies in `sumsetCardSpectrum h 4`
for every `h : ℕ`. -/
theorem multisetCount_mem_sumsetCardSpectrum (h : ℕ) :
    multisetCount h ∈ sumsetCardSpectrum h 4 := by
  let B : ℕ := h + 2
  have h1B : 1 < B := by omega
  have hBB : B < B ^ 2 := by nlinarith
  refine mem_sumsetCardSpectrum_iff.mpr
    ⟨fourSet 1 B (B ^ 2), fourSet_card Nat.one_pos h1B hBB, ?_⟩
  apply (rank_le_one_card Nat.one_pos h1B hBB).1
  rw [activeRank_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
  intro z hz; obtain ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz
  obtain ⟨hsum, hdot⟩ := mem_relLattice_iff.mp hzL; rw [Fin.sum_univ_four] at hsum hdot
  simp only [fourVec_zero, fourVec_one, fourVec_two, fourVec_three,
    mul_zero, zero_add, Nat.cast_one, mul_one, Nat.cast_pow] at hdot
  have habs : ∀ i : Fin 4, |z i| ≤ (h : ℤ) := fun i ↦ by
    simpa using (abs_sum_subset_le_relDeg hzL {i}).trans (Int.ofNat_le.mpr hdeg)
  have hBZ : (B : ℤ) = (h : ℤ) + 2 := by omega
  have hzero_of_dvd : ∀ i : Fin 4, (B : ℤ) ∣ z i → z i = 0 := fun i ⟨k, hk⟩ ↦ by
    have := abs_le.mp (habs i); have : k = 0 := by nlinarith
    simp [hk, this]
  have hz1 : z 1 = 0 := hzero_of_dvd 1 ⟨-(z 2 + (B : ℤ) * z 3), by linarith⟩
  have hz2 : z 2 = 0 := by
    rw [hz1, zero_add] at hdot
    have h23 : z 2 + (B : ℤ) * z 3 = 0 :=
      (mul_eq_zero.mp (by linarith : (B : ℤ) * (z 2 + (B : ℤ) * z 3) = 0)).resolve_left (by omega)
    exact hzero_of_dvd 2 ⟨-z 3, by linarith⟩
  have hz3 : z 3 = 0 := by
    rw [hz1, hz2, zero_add, zero_mul, zero_add] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right (by positivity)
  have hz0' : z 0 = 0 := by linarith
  exact hz0 (funext fun i ↦ by fin_cases i <;> assumption)

private lemma normDiam_le_of_subset_Icc {A : Finset ℤ} {D : ℕ}
    (hsub : A ⊆ Finset.Icc 0 (D : ℤ)) : normDiam A ≤ D := by
  calc normDiam A ≤ diam A := Nat.div_le_self _ _
    _ ≤ D := by
      by_cases hne : A.Nonempty
      · rw [diam_of_nonempty hne]
        have hmin : 0 ≤ A.min' hne := (Finset.mem_Icc.mp (hsub (Finset.min'_mem A hne))).1
        have hmax : A.max' hne ≤ (D : ℤ) := (Finset.mem_Icc.mp (hsub (Finset.max'_mem A hne))).2
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, diam_empty]; exact Nat.zero_le D

/-- For every `h : ℕ`, `Nat.choose (h + 2) 2 ≤ universalDiameter h 4`. -/
theorem choose_le_universalDiameter (h : ℕ) : Nat.choose (h + 2) 2 ≤ universalDiameter h 4 := by
  have hmem := multisetCount_mem_sumsetCardSpectrum h
  rw [universalDiameter_spec h 4, mem_intervalSumsetCardSpectrum_iff] at hmem
  obtain ⟨A, hsub, hcard, hnsmul⟩ := hmem
  exact (choose_le_normDiam_of_defect_zero hcard ((defect_eq_zero_iff hcard h).mpr hnsmul)).trans
    (normDiam_le_of_subset_Icc hsub)

/-- For `2 ≤ h ≤ 10`, `maxRulerDiam h ≤ universalDiameter h 4`. -/
theorem maxRulerDiam_le_universalDiameter {h : ℕ} (hh : 2 ≤ h) (hh10 : h ≤ 10) :
    maxRulerDiam h ≤ universalDiameter h 4 := by
  have hmem := multisetCount_mem_sumsetCardSpectrum h
  rw [universalDiameter_spec h 4, mem_intervalSumsetCardSpectrum_iff] at hmem
  obtain ⟨A, hsub, hcard, hnsmul⟩ := hmem
  exact (maxRulerDiam_le_normDiam_of_defect_zero hcard hh hh10
    ((defect_eq_zero_iff hcard h).mpr hnsmul)).trans (normDiam_le_of_subset_Icc hsub)

/-- For every `h : ℕ`, `Nat.choose (h + 2) 2 ≤ minDefectDiam h 0`. -/
theorem choose_le_minDefectDiam_zero (h : ℕ) : Nat.choose (h + 2) 2 ≤ minDefectDiam h 0 := by
  obtain ⟨A, hcard, hnsmul⟩ :=
    mem_sumsetCardSpectrum_iff.mp (multisetCount_mem_sumsetCardSpectrum h)
  exact le_minDefectDiam ⟨A, hcard, (defect_eq_zero_iff hcard h).mpr hnsmul⟩
    fun _ hB hdef ↦ choose_le_normDiam_of_defect_zero hB hdef

/-- For `2 ≤ h ≤ 10`, `maxRulerDiam h ≤ minDefectDiam h 0`. -/
theorem maxRulerDiam_le_minDefectDiam_zero {h : ℕ} (hh : 2 ≤ h) (hh10 : h ≤ 10) :
    maxRulerDiam h ≤ minDefectDiam h 0 := by
  obtain ⟨A, hcard, hnsmul⟩ :=
    mem_sumsetCardSpectrum_iff.mp (multisetCount_mem_sumsetCardSpectrum h)
  exact le_minDefectDiam ⟨A, hcard, (defect_eq_zero_iff hcard h).mpr hnsmul⟩
    fun _ hB hdef ↦ maxRulerDiam_le_normDiam_of_defect_zero hB hh hh10 hdef

end MainLowerBounds

end Papers.arxiv_2610_02216

end
