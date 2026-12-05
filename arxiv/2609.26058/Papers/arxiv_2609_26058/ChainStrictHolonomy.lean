module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.PolygonCriterion
public import Papers.arxiv_2609_26058.SideAssignment
public import Papers.arxiv_2609_26058.ProjectiveHolonomy
public import Papers.arxiv_2609_26058.ChainGeometry
public import PaperLib.Geometry.Polygon.Convex.Basic

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import PaperLib.Geometry.Polygon.Convex.FanDissection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Positive Transfer Recurrence and Strict Chain Holonomy

Formalization of the positive transfer recurrence (`eq:positive-transfer`) and the strict
holonomy theorem (`eq:strict-holonomy`) inside Lemma `lem:chain-holonomy` of
`arXiv:2609.26058` (Section 3.2):

* `positive_transfer_recurrence`: positivity and upper bounds for the reciprocal displacement
  recurrence along a convex chain.
* `chain_strict_holonomy`: `chainProj` maps `X_1` to `C_{ℓ+1}` and maps `X_0` into the open
  segment `(C_{ℓ+1}, C_ℓ)`.

All declarations live in `namespace Papers.arxiv_2609_26058` under standard Lean axioms.
-/

public section

open scoped ComplexConjugate Pointwise RealInnerProductSpace
open Matrix Set

namespace Papers.arxiv_2609_26058

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Positive Transfer Recurrence and Strict Holonomy (`eq:strict-holonomy`) -/

section PositiveTransferAndStrictHolonomy

/-- **Positive transfer recurrence (`eq:positive-transfer`)**: given strictly ordered slopes
`s 1 = d 1`, `d i < s i < d (i + 1)` (`2 ≤ i ≤ ℓ`), `h i > 0`, and contact fractions
`0 < γ i < 1`, the reciprocal horizontal displacements `x i = 1 / r i` satisfy the strictly
positive recurrence and remain strictly bounded by `0 < r i < γ i * h i`. -/
theorem positive_transfer_recurrence {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (h d s γ : Fin (ℓ + 2) → ℝ)
    (hh : ∀ i : Fin (ℓ + 2), 1 ≤ i.1 → 0 < h i)
    (hγ0 : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → 0 < γ i)
    (hγ1 : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → γ i < 1)
    (hs1 : s ⟨1, by omega⟩ = d ⟨1, by omega⟩)
    (hd_mono : ∀ i : Fin (ℓ + 2), 1 ≤ i.1 → (hiℓ : i.1 ≤ ℓ) →
      d i < d ⟨i.1 + 1, by omega⟩)
    (hs_between : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → (hiℓ : i.1 ≤ ℓ) →
      d i < s i ∧ s i < d ⟨i.1 + 1, by omega⟩) :
    ∃ x r : Fin (ℓ + 2) → ℝ,
      x ⟨1, by omega⟩ = 1 / h ⟨1, by omega⟩ ∧
      (∀ i : Fin (ℓ + 2), 1 ≤ i.1 → i.1 ≤ ℓ → 0 < x i ∧ r i = 1 / x i) ∧
      (∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
        let im1 : Fin (ℓ + 2) := ⟨i.1 - 1, by omega⟩
        x i = ((1 - γ i) * (s i - d i)) / (γ i * (d i - s im1)) * x im1 +
          (s i - s im1) / (γ i * h i * (d i - s im1)) ∧
        0 < r i ∧
        r i < γ i * h i * (d i - s im1) / (s i - s im1) ∧
        r i < γ i * h i) := by
  let xAux : ℕ → ℝ := Nat.rec 0 fun k prev ↦
    if hk : 1 ≤ k + 1 ∧ k + 1 ≤ ℓ then
      if hk1 : k + 1 = 1 then 1 / h ⟨1, by omega⟩
      else
        let i : Fin (ℓ + 2) := ⟨k + 1, by omega⟩
        let im1 : Fin (ℓ + 2) := ⟨k, by omega⟩
        ((1 - γ i) * (s i - d i)) / (γ i * (d i - s im1)) * prev +
          (s i - s im1) / (γ i * h i * (d i - s im1))
    else 0
  have hs_prev_lt : ∀ k : ℕ, 1 ≤ k → (hkℓ : k + 1 ≤ ℓ) →
      s (⟨k, by omega⟩ : Fin (ℓ + 2)) < d (⟨k + 1, by omega⟩ : Fin (ℓ + 2)) := by
    intro k hk1 hkℓ
    rcases eq_or_lt_of_le hk1 with rfl | hgt
    · rw [hs1]; exact hd_mono ⟨1, by omega⟩ le_rfl (by change 1 ≤ ℓ; omega)
    · exact (hs_between (⟨k, by omega⟩ : Fin (ℓ + 2)) (by dsimp; omega) (by dsimp; omega)).2
  have hxAux_pos : ∀ k : ℕ, 1 ≤ k → k ≤ ℓ → 0 < xAux k := by
    intro k hk1 hkℓ
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · have hk : 1 ≤ 0 + 1 ∧ 0 + 1 ≤ ℓ := ⟨le_rfl, by omega⟩
        have hk1 : 0 + 1 = 1 := rfl
        dsimp only [xAux]
        simp only [hk, and_self, hk1, ↓reduceDIte]
        exact one_div_pos.mpr (hh ⟨1, by omega⟩ le_rfl)
      · have hm1 : 1 ≤ m := by omega
        have hprev : 0 < xAux m := ih hm1 (by omega)
        have hstep : xAux (m + 1) =
            ((1 - γ ⟨m + 1, by omega⟩) * (s ⟨m + 1, by omega⟩ - d ⟨m + 1, by omega⟩)) /
              (γ ⟨m + 1, by omega⟩ * (d ⟨m + 1, by omega⟩ - s ⟨m, by omega⟩)) * xAux m +
            (s ⟨m + 1, by omega⟩ - s ⟨m, by omega⟩) /
              (γ ⟨m + 1, by omega⟩ * h ⟨m + 1, by omega⟩ *
                (d ⟨m + 1, by omega⟩ - s ⟨m, by omega⟩)) := by
          have hk : 1 ≤ m + 1 ∧ m + 1 ≤ ℓ := ⟨by omega, hkℓ⟩
          have hk1 : ¬(m + 1 = 1) := by omega
          dsimp only [xAux]
          simp only [hk, and_self, hk1, ↓reduceDIte]
        rw [hstep]
        have hγp := hγ0 ⟨m + 1, by omega⟩ (by dsimp; omega)
        have hγl := hγ1 ⟨m + 1, by omega⟩ (by dsimp; omega)
        have hhp := hh ⟨m + 1, by omega⟩ (by dsimp; omega)
        have hsd := (hs_between ⟨m + 1, by omega⟩ (by dsimp; omega) hkℓ).1
        have hds := hs_prev_lt m hm1 hkℓ
        have ht1 : 0 <
            ((1 - γ ⟨m + 1, by omega⟩) * (s ⟨m + 1, by omega⟩ - d ⟨m + 1, by omega⟩)) /
              (γ ⟨m + 1, by omega⟩ * (d ⟨m + 1, by omega⟩ - s ⟨m, by omega⟩)) *
              xAux m :=
          mul_pos (div_pos (mul_pos (sub_pos.mpr hγl) (sub_pos.mpr hsd))
            (mul_pos hγp (sub_pos.mpr hds))) hprev
        have ht2 : 0 < (s ⟨m + 1, by omega⟩ - s ⟨m, by omega⟩) /
            (γ ⟨m + 1, by omega⟩ * h ⟨m + 1, by omega⟩ *
              (d ⟨m + 1, by omega⟩ - s ⟨m, by omega⟩)) :=
          div_pos (by linarith) (mul_pos (mul_pos hγp hhp) (sub_pos.mpr hds))
        linarith
  let x : Fin (ℓ + 2) → ℝ := fun i ↦ xAux i.1
  let r : Fin (ℓ + 2) → ℝ := fun i ↦ 1 / x i
  refine ⟨x, r, ?_, fun i hi1 hiℓ ↦ ⟨hxAux_pos i.1 hi1 hiℓ, rfl⟩, fun i hi2 hiℓ ↦ ?_⟩
  · have hk : 1 ≤ 0 + 1 ∧ 0 + 1 ≤ ℓ := ⟨le_rfl, by omega⟩
    have hk1 : 0 + 1 = 1 := rfl
    change xAux (0 + 1) = 1 / h ⟨1, by omega⟩
    dsimp only [xAux]
    simp only [hk, and_self, hk1, ↓reduceDIte]
  · obtain ⟨m, hm⟩ : ∃ m, i.1 = m + 1 := ⟨i.1 - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hrec : x i = ((1 - γ i) * (s i - d i)) /
          (γ i * (d i - s ⟨i.1 - 1, by omega⟩)) * x ⟨i.1 - 1, by omega⟩ +
        (s i - s ⟨i.1 - 1, by omega⟩) /
          (γ i * h i * (d i - s ⟨i.1 - 1, by omega⟩)) := by
      have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext hm
      have him1_eq : (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hk : 1 ≤ m + 1 ∧ m + 1 ≤ ℓ := ⟨by omega, by omega⟩
      have hk1 : ¬(m + 1 = 1) := by omega
      have hx_lhs : x i = xAux (m + 1) := congrArg xAux hm
      have hx_prev : x ⟨i.1 - 1, by omega⟩ = xAux m := congrArg xAux (by dsimp; omega)
      rw [hx_lhs, hx_prev]
      dsimp only [xAux]
      simp only [hk, and_self, hk1, ↓reduceDIte, ← hi_eq, ← him1_eq]
    have hγp := hγ0 i hi2
    have hγl := hγ1 i hi2
    have hhp := hh i (by omega)
    have hsd := (hs_between i hi2 hiℓ).1
    have hds : s ⟨i.1 - 1, by omega⟩ < d i := by
      have him1_eq : (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext hm
      calc s ⟨i.1 - 1, by omega⟩ = s ⟨m, by omega⟩ := congrArg s him1_eq
        _ < d ⟨m + 1, by omega⟩ := hs_prev_lt m hm1 (by omega)
        _ = d i := congrArg d hi_eq.symm
    have hx_prev : 0 < x ⟨i.1 - 1, by omega⟩ := hxAux_pos (i.1 - 1) (by omega) (by omega)
    have hx_pos : 0 < x i := hxAux_pos i.1 (by omega) hiℓ
    have ht1 : 0 < ((1 - γ i) * (s i - d i)) / (γ i * (d i - s ⟨i.1 - 1, by omega⟩)) *
        x ⟨i.1 - 1, by omega⟩ :=
      mul_pos (div_pos (mul_pos (sub_pos.mpr hγl) (sub_pos.mpr hsd))
        (mul_pos hγp (sub_pos.mpr hds))) hx_prev
    have hterm2_pos : 0 < (s i - s ⟨i.1 - 1, by omega⟩) /
        (γ i * h i * (d i - s ⟨i.1 - 1, by omega⟩)) :=
      div_pos (by linarith) (mul_pos (mul_pos hγp hhp) (sub_pos.mpr hds))
    have hx_gt : (s i - s ⟨i.1 - 1, by omega⟩) / (γ i * h i * (d i - s ⟨i.1 - 1, by omega⟩)) <
        x i := by linarith
    have hr_lt1 : r i < γ i * h i * (d i - s ⟨i.1 - 1, by omega⟩) /
        (s i - s ⟨i.1 - 1, by omega⟩) := by
      dsimp [r]
      rw [one_div, inv_lt_comm₀ hx_pos (div_pos (mul_pos (mul_pos hγp hhp) (sub_pos.mpr hds))
        (by linarith)), inv_div]
      exact hx_gt
    have hr_lt2 : γ i * h i * (d i - s ⟨i.1 - 1, by omega⟩) /
        (s i - s ⟨i.1 - 1, by omega⟩) < γ i * h i := by
      rw [div_lt_iff₀ (by linarith : 0 < s i - s ⟨i.1 - 1, by omega⟩)]
      nlinarith [mul_pos hγp hhp]
    exact ⟨hrec, one_div_pos.mpr hx_pos, hr_lt1, hr_lt1.trans hr_lt2⟩

private lemma projLine_eq_ker_annihilator {L : AffineSubspace ℝ ℂ}
    (hL : Module.finrank ℝ L.direction = 1) {ζ : Fin 3 → ℝ} (hζ_ne : ζ ≠ 0)
    (hζ_iff : ∀ z : ℂ, z ∈ L ↔ ζ ⬝ᵥ homogLift z = 0) (X : Fin 3 → ℝ) :
    X ∈ projLine L ↔ ζ ⬝ᵥ X = 0 := by
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun Y ↦ ζ ⬝ᵥ Y
      map_add' := dotProduct_add ζ
      map_smul' := fun c Y ↦ dotProduct_smul c ζ Y }
  have hle : projLine L ≤ LinearMap.ker φ := by
    rw [projLine_def, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    exact (hζ_iff z).mp hz
  have hsurj : LinearMap.range φ = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦ by
    have hsq : ζ ⬝ᵥ ζ ≠ 0 := fun h0 ↦ hζ_ne (funext fun i ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (ζ j)).mp
        h0 i (Finset.mem_univ i)))
    exact ⟨(r / (ζ ⬝ᵥ ζ)) • ζ, by
      change ζ ⬝ᵥ ((r / (ζ ⬝ᵥ ζ)) • ζ) = r
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hsq]⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk; omega
  have heq : projLine L = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_projLine_eq_two hL, hker_dim])
  rw [heq]; rfl

private lemma projMap_apply_eq_smul_of_combo {A B : AffineSubspace ℝ ℂ}
    (hA : Module.finrank ℝ A.direction = 1) (hB : Module.finrank ℝ B.direction = 1)
    {c : ℂ} (hcA : c ∉ A) (hcB : c ∉ B) {v : projLine A} {w : projLine B}
    {a b : ℝ} (ha : a ≠ 0) (hw : w.1 = a • v.1 + b • homogLift c) :
    (projMap hA hB c hcA hcB v).1 = a⁻¹ • w.1 := by
  have hηB := lineAnnihilator_spec hB
  have hcB_ne : lineAnnihilator hB ⬝ᵥ homogLift c ≠ 0 := fun h0 ↦ hcB ((hηB.2.2 c).mpr h0)
  have hw0 : lineAnnihilator hB ⬝ᵥ w.1 = 0 := (hηB.2.1 w.1).mp w.2
  rw [hw, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hw0
  have hdiv : (lineAnnihilator hB ⬝ᵥ v.1) / (lineAnnihilator hB ⬝ᵥ homogLift c) = -(b / a) := by
    field_simp [ha, hcB_ne]; linarith
  rw [projMap_apply_coe, hdiv, hw]
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp [ha]; ring

private noncomputable def affineHomogRow (φ : ℂ →ᵃ[ℝ] ℝ) : Fin 3 → ℝ :=
  ![φ.linear 1, φ.linear Complex.I, φ 0]

private lemma affineHomogRow_dot (φ : ℂ →ᵃ[ℝ] ℝ) (z : ℂ) :
    affineHomogRow φ ⬝ᵥ homogLift z = φ z := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
  have hφz : φ z = z.re * φ.linear 1 + z.im * φ.linear Complex.I + φ 0 := by
    calc φ z = φ (z +ᵥ (0 : ℂ)) := by simp
      _ = φ.linear z +ᵥ φ 0 := φ.map_vadd 0 z
      _ = φ.linear (z.re • (1 : ℂ) + z.im • Complex.I) + φ 0 := by rw [← hz, vadd_eq_add]
      _ = z.re * φ.linear 1 + z.im * φ.linear Complex.I + φ 0 := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [dotProduct, Fin.sum_univ_three, hφz]
  simp [affineHomogRow]; ring

private lemma edgeAffine_nonneg_on_hull {N : ℕ} {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (j : Fin N) {x : ℂ}
    (hx : x ∈ poly.hull ℝ) :
    0 ≤ Complex.orientation.areaForm (poly.edgeVec j) (x - poly j) :=
  Polygon.mem_closedEdgeHalfPlane_iff.mp
    (mem_iInter.mp (hpoly.hull_eq_iInter_closedEdgeHalfPlane ▸ hx) j)

private noncomputable def vertexSumAffine {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (j : Fin N) :
    ℂ →ᵃ[ℝ] ℝ :=
  AffineMap.mk'
    (fun z ↦ Complex.orientation.areaForm (poly.edgeVec (j - 1)) (z - poly (j - 1)) +
      Complex.orientation.areaForm (poly.edgeVec j) (z - poly j))
    (Complex.orientation.areaForm (poly.edgeVec (j - 1)) +
      Complex.orientation.areaForm (poly.edgeVec j))
    (poly j)
    fun z ↦ by
      have hv1 : poly.edgeVec (j - 1) = poly j - poly (j - 1) := by
        rw [Polygon.edgeVec_def, finRotate_apply, sub_add_cancel, vsub_eq_sub]
      simp only [vadd_eq_add, vsub_eq_sub, LinearMap.add_apply]
      have h1 : Complex.orientation.areaForm (poly.edgeVec (j - 1)) (poly j - poly (j - 1)) = 0 :=
        by rw [← hv1, Complex.orientation.areaForm_apply_self]
      have h2 : z - poly (j - 1) = (z - poly j) + (poly j - poly (j - 1)) := by abel
      rw [h2, map_add, h1, add_zero, sub_self, map_zero, add_zero, add_zero]

private lemma vertexSumAffine_self {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (j : Fin N) :
    vertexSumAffine poly j (poly j) = 0 := by
  have hv1 : poly.edgeVec (j - 1) = poly j - poly (j - 1) := by
    rw [Polygon.edgeVec_def, finRotate_apply, sub_add_cancel, vsub_eq_sub]
  change Complex.orientation.areaForm (poly.edgeVec (j - 1)) (poly j - poly (j - 1)) +
    Complex.orientation.areaForm (poly.edgeVec j) (poly j - poly j) = 0
  rw [← hv1, Complex.orientation.areaForm_apply_self, sub_self, map_zero, add_zero]

private lemma vertexSumAffine_pos_of_ne {N : ℕ} [NeZero N] {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (j : Fin N) {x : ℂ}
    (hx : x ∈ poly.hull ℝ) (hne : x ≠ poly j) :
    0 < vertexSumAffine poly j x := by
  have hnn1 := edgeAffine_nonneg_on_hull hpoly (j - 1) hx
  have hnn2 := edgeAffine_nonneg_on_hull hpoly j hx
  refine lt_of_le_of_ne (add_nonneg hnn1 hnn2) fun h0 ↦ hne ?_
  change 0 = Complex.orientation.areaForm (poly.edgeVec (j - 1)) (x - poly (j - 1)) +
    Complex.orientation.areaForm (poly.edgeVec j) (x - poly j) at h0
  have h1 : Complex.orientation.areaForm (poly.edgeVec (j - 1)) (x - poly (j - 1)) = 0 := by
    linarith
  have h2 : Complex.orientation.areaForm (poly.edgeVec j) (x - poly j) = 0 := by
    linarith
  have hv1 : poly.edgeVec (j - 1) = poly j - poly (j - 1) := by
    rw [Polygon.edgeVec_def, finRotate_apply, sub_add_cancel, vsub_eq_sub]
  have h1' : Complex.orientation.areaForm (poly.edgeVec (j - 1)) (x - poly j) = 0 := by
    have hsub : x - poly (j - 1) = (x - poly j) + (poly j - poly (j - 1)) := by abel
    rw [hsub, map_add, ← hv1, Complex.orientation.areaForm_apply_self, add_zero] at h1
    exact h1
  have hpos := hpoly.areaForm_edgeVec_pos (j - 1)
  rw [finRotate_apply, sub_add_cancel] at hpos
  have hx0 : x - poly j = 0 := by
    by_contra hnz
    have hdep1 : ∃ s : ℝ, x - poly j = s • poly.edgeVec (j - 1) := by
      have hne1 : poly.edgeVec (j - 1) ≠ 0 := by
        intro h0'; rw [h0', map_zero, LinearMap.zero_apply] at hpos; exact lt_irrefl 0 hpos
      have hnot : ¬ LinearIndependent ℝ ![poly.edgeVec (j - 1), x - poly j] := fun hli ↦
        Complex.orientation.areaForm_ne_zero_iff_linearIndependent.mpr hli h1'
      rw [LinearIndependent.pair_iff] at hnot; push Not at hnot
      obtain ⟨s, t, hst, hst_ne⟩ := hnot
      have ht : t ≠ 0 := fun ht0 ↦ by
        subst ht0; simp only [zero_smul, add_zero, smul_eq_zero] at hst
        exact hst_ne (hst.resolve_right hne1) rfl
      exact ⟨-s / t, by
        apply smul_right_injective ℂ ht
        dsimp only
        rw [smul_smul, mul_div_cancel₀ _ ht, neg_smul]
        exact eq_neg_of_add_eq_zero_right hst⟩
    obtain ⟨s, hs⟩ := hdep1
    have hs0 : s ≠ 0 := fun h ↦ hnz (by simp [hs, h])
    rw [hs, map_smul, smul_eq_mul, Complex.orientation.areaForm_swap] at h2
    have := (mul_eq_zero.mp h2).resolve_left hs0
    linarith
  exact sub_eq_zero.mp hx0

private lemma det_three_homogLift (M : Matrix (Fin 3) (Fin 3) ℝ) (a b c : ℂ) :
    let u := fun z : ℂ ↦ (M *ᵥ homogLift z) 0
    let v := fun z : ℂ ↦ (M *ᵥ homogLift z) 1
    let w := fun z : ℂ ↦ (M *ᵥ homogLift z) 2
    (u a * (v b * w c - v c * w b) - u b * (v a * w c - v c * w a) +
      u c * (v a * w b - v b * w a)) =
      M.det * Complex.orientation.areaForm (b - a) (c - a) := by
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![a.re, b.re, c.re], ![a.im, b.im, c.im], ![1, 1, 1]]
  have hprod : M * B = Matrix.of
      ![![(M *ᵥ homogLift a) 0, (M *ᵥ homogLift b) 0, (M *ᵥ homogLift c) 0],
        ![(M *ᵥ homogLift a) 1, (M *ᵥ homogLift b) 1, (M *ᵥ homogLift c) 1],
        ![(M *ᵥ homogLift a) 2, (M *ᵥ homogLift b) 2, (M *ᵥ homogLift c) 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdet := Matrix.det_mul M B
  rw [hprod] at hdet
  have hB : B.det = Complex.orientation.areaForm (b - a) (c - a) := by
    rw [Matrix.det_fin_three, complex_areaForm_explicit]
    simp [B]; ring
  rw [Matrix.det_fin_three, hB] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at hdet
  dsimp only at hdet ⊢
  linear_combination hdet

private lemma det_projPhi_eq (M : Matrix (Fin 3) (Fin 3) ℝ) {a b c : ℂ}
    (ha : (M *ᵥ homogLift a) 2 ≠ 0) (hb : (M *ᵥ homogLift b) 2 ≠ 0)
    (hc : (M *ᵥ homogLift c) 2 ≠ 0) :
    let tx := fun z : ℂ ↦ (M *ᵥ homogLift z) 0 / (M *ᵥ homogLift z) 2
    let fx := fun z : ℂ ↦ (M *ᵥ homogLift z) 1 / (M *ᵥ homogLift z) 2
    (tx b - tx a) * (fx c - fx a) - (fx b - fx a) * (tx c - tx a) =
      M.det * Complex.orientation.areaForm (b - a) (c - a) /
        ((M *ᵥ homogLift a) 2 * (M *ᵥ homogLift b) 2 * (M *ᵥ homogLift c) 2) := by
  have h := det_three_homogLift M a b c
  dsimp only at h ⊢
  rw [← h]
  field_simp [ha, hb, hc]
  ring

private lemma slope_diff_eq (t₀ t₁ t₂ f₀ f₁ f₂ : ℝ) (h1 : t₁ - t₀ ≠ 0) (h2 : t₂ - t₁ ≠ 0) :
    (t₁ - t₀) * (t₂ - t₁) * ((f₂ - f₁) / (t₂ - t₁) - (f₁ - f₀) / (t₁ - t₀)) =
      (t₁ - t₀) * (f₂ - f₀) - (f₁ - f₀) * (t₂ - t₀) := by
  field_simp [h1, h2]; ring

private lemma line_slope_eq_left (t₀ t₁ f₀ f₁ s : ℝ) (h1 : t₁ - t₀ ≠ 0) :
    (f₀ - f₁) - s * (t₀ - t₁) = (t₁ - t₀) * (s - (f₁ - f₀) / (t₁ - t₀)) := by
  field_simp [h1]; ring

private lemma line_slope_eq_right (t₁ t₂ f₁ f₂ s : ℝ) (h2 : t₂ - t₁ ≠ 0) :
    (f₂ - f₁) - s * (t₂ - t₁) = (t₂ - t₁) * ((f₂ - f₁) / (t₂ - t₁) - s) := by
  field_simp [h2]

private lemma contact_ratio_eq (a b x₀ x₁ η₀ η₁ : ℝ) (hab : a + b = 1)
    (hη₀ : η₀ ≠ 0) (hη₁ : η₁ ≠ 0) (hηC : a * η₀ + b * η₁ ≠ 0) :
    (a * x₀ + b * x₁) / (a * η₀ + b * η₁) =
      x₁ / η₁ - (a * η₀ / (a * η₀ + b * η₁)) * (x₁ / η₁ - x₀ / η₀) := by
  have hb : b = 1 - a := by linarith
  subst hb
  field_simp [hη₀, hη₁, hηC]; ring

private lemma strict_holonomy_z_combo
    (t_i f_i h_i d_i s_i s_im1 γ_i r_i r_im1 x_i x_im1 : ℝ)
    (hx_rec : x_i = ((1 - γ_i) * (s_i - d_i)) / (γ_i * (d_i - s_im1)) * x_im1 +
      (s_i - s_im1) / (γ_i * h_i * (d_i - s_im1)))
    (hxi_pos : 0 < x_i) (hxim1_pos : 0 < x_im1)
    (hri : r_i = 1 / x_i) (hrim1 : r_im1 = 1 / x_im1)
    (hγ0 : 0 < γ_i) (hhi : h_i ≠ 0) (hsd : d_i - s_im1 ≠ 0)
    (hden_pos : 0 < (1 - γ_i) * h_i + r_im1) :
    let α := (γ_i * h_i - r_i) / ((1 - γ_i) * h_i + r_im1)
    let t_im1 := t_i - h_i
    let f_im1 := f_i - h_i * d_i
    let C_t := t_i - γ_i * h_i
    let C_f := f_i - γ_i * h_i * d_i
    ![t_i - r_i, f_i - r_i * s_i, (1 : ℝ)] =
      (-α) • ![t_im1 - r_im1, f_im1 - r_im1 * s_im1, (1 : ℝ)] +
      (1 + α) • ![C_t, C_f, (1 : ℝ)] := by
  let D := (1 - γ_i) * h_i + r_im1
  have hD_ne : D ≠ 0 := hden_pos.ne'
  have hdet0 : ((1 - γ_i) * h_i + r_im1) * (γ_i * h_i * d_i - r_i * s_i) -
      ((1 - γ_i) * h_i * d_i + r_im1 * s_im1) * (γ_i * h_i - r_i) = 0 := by
    rw [hri, hrim1]
    have hmul := congrArg (· * (γ_i * h_i * (d_i - s_im1))) hx_rec
    field_simp [hγ0.ne', hhi, hsd, hxi_pos.ne', hxim1_pos.ne'] at hmul ⊢
    linear_combination hmul
  have hcoord : ∀ (D' : ℝ), D' = D → D' ≠ 0 →
      ![t_i - r_i, f_i - r_i * s_i, (1 : ℝ)] =
        (-((γ_i * h_i - r_i) / D')) • ![t_i - h_i - r_im1, f_i - h_i * d_i - r_im1 * s_im1, 1] +
        (1 + (γ_i * h_i - r_i) / D') • ![t_i - γ_i * h_i, f_i - γ_i * h_i * d_i, 1] := by
    intro D' hD' hD'ne
    ext j; fin_cases j
    · change t_i - r_i = (-((γ_i * h_i - r_i) / D')) * (t_i - h_i - r_im1) +
        (1 + (γ_i * h_i - r_i) / D') * (t_i - γ_i * h_i)
      field_simp [hD'ne]; rw [hD']; dsimp [D]; ring
    · change f_i - r_i * s_i =
        (-((γ_i * h_i - r_i) / D')) * (f_i - h_i * d_i - r_im1 * s_im1) +
        (1 + (γ_i * h_i - r_i) / D') * (f_i - γ_i * h_i * d_i)
      field_simp [hD'ne]; rw [hD']; dsimp [D]; linear_combination hdet0
    · change (1 : ℝ) = (-((γ_i * h_i - r_i) / D')) * 1 + (1 + (γ_i * h_i - r_i) / D') * 1
      field_simp [hD'ne]; ring
  exact hcoord D rfl hD_ne

private lemma strict_holonomy_coords_setup {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i)) :
    let X : Fin (ℓ + 2) → ℂ := chainVertex poly k₀ ε
    ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (η₀ η ψ : ℂ →ᵃ[ℝ] ℝ)
      (t f h d s γ : Fin (ℓ + 2) → ℝ),
      IsUnit M.det ∧
      (∀ z : ℂ, M *ᵥ homogLift z = ![η₀ z, ψ z, η z]) ∧
      (∀ z ∈ poly.hull ℝ, 0 < η z) ∧
      η₀ (X ⟨0, by omega⟩) = 0 ∧
      η₀ (X ⟨ℓ + 1, by omega⟩) = η (X ⟨ℓ + 1, by omega⟩) ∧
      ψ (X ⟨0, by omega⟩) = 0 ∧
      ψ (X ⟨ℓ + 1, by omega⟩) = 0 ∧
      (∀ i : Fin (ℓ + 2), t i = η₀ (X i) / η (X i)) ∧
      (∀ i : Fin (ℓ + 2), f i = ψ (X i) / η (X i)) ∧
      (∀ i : Fin (ℓ + 2), h i = t i - t ⟨i.1 - 1, by omega⟩) ∧
      (∀ i : Fin (ℓ + 2), d i = (f i - f ⟨i.1 - 1, by omega⟩) / h i) ∧
      t ⟨0, by omega⟩ = 0 ∧ f ⟨0, by omega⟩ = 0 ∧
      t ⟨ℓ + 1, by omega⟩ = 1 ∧ f ⟨ℓ + 1, by omega⟩ = 0 ∧
      (∀ i : Fin (ℓ + 2), 1 ≤ i.1 → 0 < h i) ∧
      (∀ i : Fin (ℓ + 2), 1 ≤ i.1 → (hiℓ : i.1 ≤ ℓ) → d i < d ⟨i.1 + 1, by omega⟩) ∧
      s ⟨1, by omega⟩ = d ⟨1, by omega⟩ ∧
      (∀ i : Fin (ℓ + 2), 2 ≤ i.1 → (hiℓ : i.1 ≤ ℓ) →
        d i < s i ∧ s i < d ⟨i.1 + 1, by omega⟩ ∧
        ∀ z : ℂ, z ∈ L i ↔
          (![-s i, 1, s i * t i - f i] : Fin 3 → ℝ) ⬝ᵥ (M *ᵥ homogLift z) = 0) ∧
      (∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
        0 < γ i ∧ γ i < 1 ∧
        η₀ (C i) / η (C i) = t i - γ i * h i ∧
        ψ (C i) / η (C i) = f i - γ i * h i * d i) := by
  classical
  let X : Fin (ℓ + 2) → ℂ := chainVertex poly k₀ ε
  let idx : Fin (ℓ + 2) → Fin N := fun i ↦ k₀ + finOfInt N (ε * (i.1 : ℤ))
  let η₀ : ℂ →ᵃ[ℝ] ℝ := vertexSumAffine poly (idx ⟨0, by omega⟩)
  let η₁ : ℂ →ᵃ[ℝ] ℝ := vertexSumAffine poly (idx ⟨ℓ + 1, by omega⟩)
  let η : ℂ →ᵃ[ℝ] ℝ := AffineMap.mk' (fun z ↦ η₀ z + η₁ z) (η₀.linear + η₁.linear) 0 fun z ↦ by
    have h0 := η₀.map_vadd 0 z; have h1 := η₁.map_vadd 0 z
    simp only [vadd_eq_add, add_zero, vsub_eq_sub, sub_zero, LinearMap.add_apply] at h0 h1 ⊢
    rw [h0, h1]; ring
  let ψ : ℂ →ᵃ[ℝ] ℝ := AffineMap.mk'
    (fun z ↦ (ε : ℝ) * Complex.orientation.areaForm
      (X ⟨ℓ + 1, by omega⟩ - X ⟨0, by omega⟩) (z - X ⟨0, by omega⟩))
    ((ε : ℝ) • Complex.orientation.areaForm (X ⟨ℓ + 1, by omega⟩ - X ⟨0, by omega⟩))
    (X ⟨0, by omega⟩) fun z ↦ by simp [vadd_eq_add, vsub_eq_sub]
  have hη₀_0 : η₀ (X ⟨0, by omega⟩) = 0 := vertexSumAffine_self poly (idx ⟨0, by omega⟩)
  have hη₁_end : η₁ (X ⟨ℓ + 1, by omega⟩) = 0 := vertexSumAffine_self poly (idx ⟨ℓ + 1, by omega⟩)
  have hη₀_pos : ∀ z ∈ poly.hull ℝ, z ≠ X ⟨0, by omega⟩ → 0 < η₀ z := fun z hz hne ↦
    vertexSumAffine_pos_of_ne hpoly (idx ⟨0, by omega⟩) hz hne
  have hη₁_pos : ∀ z ∈ poly.hull ℝ, z ≠ X ⟨ℓ + 1, by omega⟩ → 0 < η₁ z := fun z hz hne ↦
    vertexSumAffine_pos_of_ne hpoly (idx ⟨ℓ + 1, by omega⟩) hz hne
  have hX0_ne_end : X ⟨0, by omega⟩ ≠ X ⟨ℓ + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (chainVertex_injective hN hpoly k₀ hε h); dsimp at this; omega
  have hη_pos : ∀ z ∈ poly.hull ℝ, 0 < η z := fun z hz ↦ by
    change 0 < η₀ z + η₁ z
    by_cases h0 : z = X ⟨0, by omega⟩
    · subst h0; rw [hη₀_0, zero_add]; exact hη₁_pos _ hz hX0_ne_end
    · by_cases h1 : z = X ⟨ℓ + 1, by omega⟩
      · subst h1; rw [hη₁_end, add_zero]; exact hη₀_pos _ hz hX0_ne_end.symm
      · exact add_pos (hη₀_pos z hz h0) (hη₁_pos z hz h1)
  have hψ_0 : ψ (X ⟨0, by omega⟩) = 0 := by change (ε : ℝ) * _ = 0; simp
  have hψ_end : ψ (X ⟨ℓ + 1, by omega⟩) = 0 := by
    change (ε : ℝ) * Complex.orientation.areaForm _ _ = 0
    rw [Complex.orientation.areaForm_apply_self, mul_zero]
  have hψ_neg : ∀ i : Fin (ℓ + 2), 1 ≤ i.1 → i.1 ≤ ℓ → ψ (X i) < 0 := fun i hi1 hiℓ ↦ by
    have hpos := chainVertex_areaForm_pos hN hpoly k₀ hε
      (a := ⟨0, by omega⟩) (b := i) (c := ⟨ℓ + 1, by omega⟩)
      (by rw [Fin.lt_def]; dsimp; omega) (by rw [Fin.lt_def]; dsimp; omega)
    change (ε : ℝ) * Complex.orientation.areaForm _ _ < 0
    rw [Complex.orientation.areaForm_swap]; linarith
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![affineHomogRow η₀, affineHomogRow ψ, affineHomogRow η]
  have hM_mul : ∀ z : ℂ, M *ᵥ homogLift z = ![η₀ z, ψ z, η z] := fun z ↦ by
    ext j; fin_cases j <;>
      simpa [M, Matrix.mulVec, Matrix.of_apply] using affineHomogRow_dot _ z
  have hM0 : ∀ z : ℂ, (M *ᵥ homogLift z) 0 = η₀ z := fun z ↦ by rw [hM_mul]; rfl
  have hM1 : ∀ z : ℂ, (M *ᵥ homogLift z) 1 = ψ z := fun z ↦ by rw [hM_mul]; rfl
  have hM2 : ∀ z : ℂ, (M *ᵥ homogLift z) 2 = η z := fun z ↦ by rw [hM_mul]; rfl
  let t : Fin (ℓ + 2) → ℝ := fun i ↦ η₀ (X i) / η (X i)
  let f : Fin (ℓ + 2) → ℝ := fun i ↦ ψ (X i) / η (X i)
  have ht0 : t ⟨0, by omega⟩ = 0 := by
    change η₀ (X ⟨0, by omega⟩) / η (X ⟨0, by omega⟩) = 0; rw [hη₀_0, zero_div]
  have hf0 : f ⟨0, by omega⟩ = 0 := by
    change ψ (X ⟨0, by omega⟩) / η (X ⟨0, by omega⟩) = 0; rw [hψ_0, zero_div]
  have ht_end : t ⟨ℓ + 1, by omega⟩ = 1 := by
    dsimp [t]
    have hpos := hη₀_pos (X ⟨ℓ + 1, by omega⟩) (poly.apply_mem_hull ℝ _) hX0_ne_end.symm
    change η₀ (X ⟨ℓ + 1, by omega⟩) / (η₀ (X ⟨ℓ + 1, by omega⟩) + η₁ (X ⟨ℓ + 1, by omega⟩)) = 1
    rw [hη₁_end, add_zero, div_self hpos.ne']
  have hf_end : f ⟨ℓ + 1, by omega⟩ = 0 := by dsimp [f]; rw [hψ_end, zero_div]
  have hf_neg : ∀ i : Fin (ℓ + 2), 1 ≤ i.1 → i.1 ≤ ℓ → f i < 0 := fun i hi1 hiℓ ↦
    div_neg_of_neg_of_pos (hψ_neg i hi1 hiℓ) (hη_pos (X i) (poly.apply_mem_hull ℝ _))
  have ht_01 : ∀ i : Fin (ℓ + 2), 1 ≤ i.1 → i.1 ≤ ℓ → 0 < t i ∧ t i < 1 := fun i hi1 hiℓ ↦ by
    have hne0 : X i ≠ X ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (chainVertex_injective hN hpoly k₀ hε h); dsimp at this; omega
    have hne1 : X i ≠ X ⟨ℓ + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (chainVertex_injective hN hpoly k₀ hε h); dsimp at this; omega
    have h0p := hη₀_pos (X i) (poly.apply_mem_hull ℝ _) hne0
    have h1p := hη₁_pos (X i) (poly.apply_mem_hull ℝ _) hne1
    have hηp : 0 < η (X i) := hη_pos (X i) (poly.apply_mem_hull ℝ _)
    refine ⟨div_pos h0p hηp, (div_lt_one hηp).mpr ?_⟩
    change η₀ (X i) < η₀ (X i) + η₁ (X i); linarith
  have hMdet_sign : 0 < (ε : ℝ) * M.det := by
    have hdet1 := det_projPhi_eq M
      (a := X ⟨0, by omega⟩) (b := X ⟨1, by omega⟩) (c := X ⟨ℓ + 1, by omega⟩)
      (by rw [hM2]; exact (hη_pos _ (poly.apply_mem_hull ℝ _)).ne')
      (by rw [hM2]; exact (hη_pos _ (poly.apply_mem_hull ℝ _)).ne')
      (by rw [hM2]; exact (hη_pos _ (poly.apply_mem_hull ℝ _)).ne')
    simp only [hM0, hM1, hM2] at hdet1
    change (t ⟨1, by omega⟩ - t ⟨0, by omega⟩) * (f ⟨ℓ + 1, by omega⟩ - f ⟨0, by omega⟩) -
      (f ⟨1, by omega⟩ - f ⟨0, by omega⟩) * (t ⟨ℓ + 1, by omega⟩ - t ⟨0, by omega⟩) = _ at hdet1
    rw [ht0, hf0, ht_end, hf_end] at hdet1
    have hlhs : 0 < -f ⟨1, by omega⟩ :=
      neg_pos.mpr (hf_neg ⟨1, by omega⟩ le_rfl (by change 1 ≤ ℓ; omega))
    have hden : 0 < η (X ⟨0, by omega⟩) * η (X ⟨1, by omega⟩) * η (X ⟨ℓ + 1, by omega⟩) :=
      mul_pos (mul_pos (hη_pos _ (poly.apply_mem_hull ℝ _)) (hη_pos _ (poly.apply_mem_hull ℝ _)))
        (hη_pos _ (poly.apply_mem_hull ℝ _))
    have hnum_pos : 0 < M.det * Complex.orientation.areaForm
        (X ⟨1, by omega⟩ - X ⟨0, by omega⟩) (X ⟨ℓ + 1, by omega⟩ - X ⟨0, by omega⟩) := by
      have hmul : -f ⟨1, by omega⟩ = M.det * Complex.orientation.areaForm
          (X ⟨1, by omega⟩ - X ⟨0, by omega⟩) (X ⟨ℓ + 1, by omega⟩ - X ⟨0, by omega⟩) /
          (η (X ⟨0, by omega⟩) * η (X ⟨1, by omega⟩) * η (X ⟨ℓ + 1, by omega⟩)) := by linarith
      rw [hmul, div_pos_iff_of_pos_right hden] at hlhs; exact hlhs
    have harea := chainVertex_areaForm_pos hN hpoly k₀ hε
      (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (c := ⟨ℓ + 1, by omega⟩)
      (Fin.lt_def.mpr (by change (0 : ℕ) < 1; omega))
      (Fin.lt_def.mpr (by change (1 : ℕ) < ℓ + 1; omega))
    have hsq : (ε : ℝ) * (ε : ℝ) = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hprod : ((ε : ℝ) * M.det) * ((ε : ℝ) * Complex.orientation.areaForm
        (X ⟨1, by omega⟩ - X ⟨0, by omega⟩) (X ⟨ℓ + 1, by omega⟩ - X ⟨0, by omega⟩)) > 0 := by
      calc ((ε : ℝ) * M.det) * ((ε : ℝ) * Complex.orientation.areaForm _ _)
          = ((ε : ℝ) * (ε : ℝ)) * (M.det * Complex.orientation.areaForm _ _) := by ring
        _ = M.det * Complex.orientation.areaForm _ _ := by rw [hsq, one_mul]
        _ > 0 := hnum_pos
    exact pos_of_mul_pos_left hprod harea.le
  have hMdet_ne : M.det ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hMdet_sign; exact lt_irrefl 0 hMdet_sign
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet_ne
  have hPhi_pos : ∀ a b c : Fin (ℓ + 2), a < b → b < c →
      0 < (t b - t a) * (f c - f a) - (f b - f a) * (t c - t a) := by
    intro a b c hab hbc
    have hdet := det_projPhi_eq M (a := X a) (b := X b) (c := X c)
      (by rw [hM2]; exact (hη_pos _ (poly.apply_mem_hull ℝ _)).ne')
      (by rw [hM2]; exact (hη_pos _ (poly.apply_mem_hull ℝ _)).ne')
      (by rw [hM2]; exact (hη_pos _ (poly.apply_mem_hull ℝ _)).ne')
    simp only [hM0, hM1, hM2] at hdet
    change (t b - t a) * (f c - f a) - (f b - f a) * (t c - t a) = _ at hdet
    rw [hdet]
    have hden : 0 < η (X a) * η (X b) * η (X c) :=
      mul_pos (mul_pos (hη_pos _ (poly.apply_mem_hull ℝ _)) (hη_pos _ (poly.apply_mem_hull ℝ _)))
        (hη_pos _ (poly.apply_mem_hull ℝ _))
    have harea := chainVertex_areaForm_pos hN hpoly k₀ hε hab hbc
    have hsq : (ε : ℝ) * (ε : ℝ) = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hnum : 0 < M.det * Complex.orientation.areaForm (X b - X a) (X c - X a) := by
      have : M.det * Complex.orientation.areaForm (X b - X a) (X c - X a) =
          ((ε : ℝ) * M.det) * ((ε : ℝ) * Complex.orientation.areaForm (X b - X a) (X c - X a)) := by
        calc M.det * _ = ((ε : ℝ) * (ε : ℝ)) * (M.det * _) := by rw [hsq, one_mul]
          _ = _ := by ring
      rw [this]; exact mul_pos hMdet_sign harea
    exact div_pos hnum hden
  have ht_step : ∀ i : Fin (ℓ + 2), 1 ≤ i.1 → t ⟨i.1 - 1, by omega⟩ < t i := by
    intro i hi1
    rcases eq_or_lt_of_le hi1 with hi_eq | hi2
    · have hi1' : i = ⟨1, by omega⟩ := Fin.ext hi_eq.symm
      have him1 : (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [him1, hi1', ht0]; exact (ht_01 ⟨1, by omega⟩ le_rfl (by change 1 ≤ ℓ; omega)).1
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.2) with hi_end | hiℓ
      · have hi' : i = ⟨ℓ + 1, by omega⟩ := Fin.ext hi_end
        have him1 : (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)) = ⟨ℓ, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [him1, hi', ht_end]; exact (ht_01 ⟨ℓ, by omega⟩ (by dsimp; omega) le_rfl).2
      · let im1 : Fin (ℓ + 2) := ⟨i.1 - 1, by omega⟩
        have h01 := ht_01 im1 (by dsimp [im1]; omega) (by dsimp [im1]; omega)
        have hfn := hf_neg im1 (by dsimp [im1]; omega) (by dsimp [im1]; omega)
        have hd1 := hPhi_pos ⟨0, by omega⟩ im1 i
          (by rw [Fin.lt_def]; dsimp [im1]; omega) (by rw [Fin.lt_def]; dsimp [im1]; omega)
        have hd2 := hPhi_pos im1 i ⟨ℓ + 1, by omega⟩
          (by rw [Fin.lt_def]; dsimp [im1]; omega) (by rw [Fin.lt_def]; omega)
        rw [ht0, hf0] at hd1; rw [ht_end, hf_end] at hd2
        have hcomb : (-f im1) * (t i - t im1) =
            (1 - t im1) * ((t im1 - 0) * (f i - 0) - (f im1 - 0) * (t i - 0)) +
            t im1 * ((t i - t im1) * (0 - f im1) - (f i - f im1) * (1 - t im1)) := by ring
        have hpos_prod : 0 < (-f im1) * (t i - t im1) := by
          rw [hcomb]; nlinarith [h01.1, h01.2, hd1, hd2]
        have hsub_pos : 0 < t i - t im1 := pos_of_mul_pos_right hpos_prod (by linarith)
        linarith
  let h : Fin (ℓ + 2) → ℝ := fun i ↦ t i - t ⟨i.1 - 1, by omega⟩
  let d : Fin (ℓ + 2) → ℝ := fun i ↦ (f i - f ⟨i.1 - 1, by omega⟩) / h i
  have hh_pos : ∀ i : Fin (ℓ + 2), 1 ≤ i.1 → 0 < h i := fun i hi1 ↦ sub_pos.mpr (ht_step i hi1)
  have hd_mono : ∀ i : Fin (ℓ + 2), 1 ≤ i.1 → (hiℓ : i.1 ≤ ℓ) →
      d i < d ⟨i.1 + 1, by omega⟩ := by
    intro i hi1 hiℓ
    let im1 : Fin (ℓ + 2) := ⟨i.1 - 1, by omega⟩
    let ip1 : Fin (ℓ + 2) := ⟨i.1 + 1, by omega⟩
    have hhi : 0 < h i := hh_pos i hi1
    have hhip1 : 0 < h ip1 := hh_pos ip1 (by dsimp [ip1]; omega)
    have hdet := hPhi_pos im1 i ip1
      (by rw [Fin.lt_def]; dsimp [im1]; omega) (by rw [Fin.lt_def]; dsimp [ip1]; omega)
    have hdiff : h i * h ip1 * (d ip1 - d i) =
        (t i - t im1) * (f ip1 - f im1) - (f i - f im1) * (t ip1 - t im1) := by
      have him1_eq : (⟨ip1.1 - 1, by omega⟩ : Fin (ℓ + 2)) = i := Fin.ext rfl
      have hne1 : t i - t im1 ≠ 0 := hhi.ne'
      have hne2 : t ip1 - t i ≠ 0 := by
        simpa [h, ip1, him1_eq] using hhip1.ne'
      change (t i - t im1) * (t ip1 - t ⟨ip1.1 - 1, by omega⟩) *
        ((f ip1 - f ⟨ip1.1 - 1, by omega⟩) / (t ip1 - t ⟨ip1.1 - 1, by omega⟩) -
          (f i - f im1) / (t i - t im1)) = _
      rw [him1_eq]
      exact slope_diff_eq (t im1) (t i) (t ip1) (f im1) (f i) (f ip1) hne1 hne2
    have hprod_pos : 0 < h i * h ip1 * (d ip1 - d i) := by rw [hdiff]; exact hdet
    have := pos_of_mul_pos_right hprod_pos (mul_pos hhi hhip1).le
    linarith
  have hex_slope : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → (hiℓ : i.1 ≤ ℓ) →
      ∃ (s_i : ℝ) (β_i : ℝ), 0 < β_i ∧ d i < s_i ∧ s_i < d ⟨i.1 + 1, by omega⟩ ∧
        ∀ z : ℂ, z ∈ L i ↔
          (![-s_i, 1, s_i * t i - f i] : Fin 3 → ℝ) ⬝ᵥ (M *ᵥ homogLift z) = 0 := by
    intro i hi2 hiℓ
    obtain ⟨_, _, _, φ, _, hφ_iff, hφ_nn⟩ := (hL i hi2 hiℓ).isSupportingLine
    let rφ : Fin 3 → ℝ := affineHomogRow φ
    let cvec : Fin 3 → ℝ := M⁻¹ᵀ *ᵥ rφ
    have hφ_eq : ∀ z : ℂ, φ z = cvec ⬝ᵥ (M *ᵥ homogLift z) := fun z ↦ by
      rw [← affineHomogRow_dot φ z]
      change rφ ⬝ᵥ homogLift z = (M⁻¹ᵀ *ᵥ rφ) ⬝ᵥ (M *ᵥ homogLift z)
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hM_unit, Matrix.transpose_one,
        Matrix.one_mulVec]
    have hφ_pos : ∀ z ∈ poly.hull ℝ, z ≠ X i → 0 < φ z := fun z hz hne ↦
      lt_of_le_of_ne (hφ_nn z hz) fun h0 ↦ hne ((hL i hi2 hiℓ).eq_of_mem ((hφ_iff z).mp h0.symm) hz)
    have hφ_Xi : φ (X i) = 0 := (hφ_iff (X i)).mpr (hL i hi2 hiℓ).mem_line
    have hne0 : X ⟨0, by omega⟩ ≠ X i := fun h ↦ by
      have := congrArg Fin.val (chainVertex_injective hN hpoly k₀ hε h); dsimp at this; omega
    have hne_end : X ⟨ℓ + 1, by omega⟩ ≠ X i := fun h ↦ by
      have := congrArg Fin.val (chainVertex_injective hN hpoly k₀ hε h); dsimp at this; omega
    have hne_prev : X ⟨i.1 - 1, by omega⟩ ≠ X i := fun h ↦ by
      have := congrArg Fin.val (chainVertex_injective hN hpoly k₀ hε h); dsimp at this; omega
    have hne_next : X ⟨i.1 + 1, by omega⟩ ≠ X i := fun h ↦ by
      have := congrArg Fin.val (chainVertex_injective hN hpoly k₀ hε h); dsimp at this; omega
    have hc_val : ∀ j : Fin (ℓ + 2),
        φ (X j) / η (X j) = cvec 0 * t j + cvec 1 * f j + cvec 2 := fun j ↦ by
      have hηj := (hη_pos (X j) (poly.apply_mem_hull ℝ _)).ne'
      rw [hφ_eq (X j)]
      simp only [t, f, dotProduct, Fin.sum_univ_three, hM0, hM1, hM2]
      field_simp [hηj]
    have hc2_pos : 0 < cvec 2 := by
      have h0 := hc_val ⟨0, by omega⟩; rw [ht0, hf0] at h0
      have hp := div_pos (hφ_pos (X ⟨0, by omega⟩) (poly.apply_mem_hull ℝ _) hne0)
        (hη_pos (X ⟨0, by omega⟩) (poly.apply_mem_hull ℝ _))
      linarith
    have hc02_pos : 0 < cvec 0 + cvec 2 := by
      have h1 := hc_val ⟨ℓ + 1, by omega⟩; rw [ht_end, hf_end] at h1
      have hp := div_pos (hφ_pos (X ⟨ℓ + 1, by omega⟩) (poly.apply_mem_hull ℝ _) hne_end)
        (hη_pos (X ⟨ℓ + 1, by omega⟩) (poly.apply_mem_hull ℝ _))
      linarith
    have hci_zero : cvec 0 * t i + cvec 1 * f i + cvec 2 = 0 := by
      have hi_v := hc_val i; rw [hφ_Xi, zero_div] at hi_v; linarith
    have ht_i01 := ht_01 i (by omega) hiℓ
    have hf_in := hf_neg i (by omega) hiℓ
    have hc1_pos : 0 < cvec 1 := by
      have hcomb : 0 < (1 - t i) * cvec 2 + t i * (cvec 0 + cvec 2) := by nlinarith
      have hlin : (1 - t i) * cvec 2 + t i * (cvec 0 + cvec 2) = cvec 1 * (-f i) := by linarith
      rw [hlin] at hcomb
      exact pos_of_mul_pos_left hcomb (by linarith)
    let s_i : ℝ := -cvec 0 / cvec 1
    have hform : ∀ a b : ℝ, cvec 0 * a + cvec 1 * b + cvec 2 =
        cvec 1 * ((b - f i) - s_i * (a - t i)) := fun a b ↦ by
      dsimp [s_i]; field_simp [hc1_pos.ne']; linarith
    have hd_lt : d i < s_i := by
      let im1 : Fin (ℓ + 2) := ⟨i.1 - 1, by omega⟩
      have hp := div_pos (hφ_pos (X im1) (poly.apply_mem_hull ℝ _) hne_prev)
        (hη_pos (X im1) (poly.apply_mem_hull ℝ _))
      rw [hc_val im1, hform] at hp
      have hpos1 := pos_of_mul_pos_right hp hc1_pos.le
      have hhi := hh_pos i (by omega)
      have heq : (f im1 - f i) - s_i * (t im1 - t i) = h i * (s_i - d i) :=
        line_slope_eq_left (t im1) (t i) (f im1) (f i) s_i hhi.ne'
      rw [heq] at hpos1
      linarith [pos_of_mul_pos_right hpos1 hhi.le]
    have hs_lt : s_i < d ⟨i.1 + 1, by omega⟩ := by
      let ip1 : Fin (ℓ + 2) := ⟨i.1 + 1, by omega⟩
      have hp := div_pos (hφ_pos (X ip1) (poly.apply_mem_hull ℝ _) hne_next)
        (hη_pos (X ip1) (poly.apply_mem_hull ℝ _))
      rw [hc_val ip1, hform] at hp
      have hpos1 := pos_of_mul_pos_right hp hc1_pos.le
      have hhip1 := hh_pos ip1 (by dsimp [ip1]; omega)
      have him1_eq : (⟨ip1.1 - 1, by omega⟩ : Fin (ℓ + 2)) = i := Fin.ext rfl
      have heq : (f ip1 - f i) - s_i * (t ip1 - t i) = h ip1 * (d ip1 - s_i) := by
        have hne : t ip1 - t i ≠ 0 := by simpa [h, ip1, him1_eq] using hhip1.ne'
        change (f ip1 - f i) - s_i * (t ip1 - t i) =
          (t ip1 - t ⟨ip1.1 - 1, by omega⟩) *
            ((f ip1 - f ⟨ip1.1 - 1, by omega⟩) / (t ip1 - t ⟨ip1.1 - 1, by omega⟩) - s_i)
        rw [him1_eq]
        exact line_slope_eq_right (t i) (t ip1) (f i) (f ip1) s_i hne
      rw [heq] at hpos1
      linarith [pos_of_mul_pos_right hpos1 hhip1.le]
    refine ⟨s_i, cvec 1, hc1_pos, hd_lt, hs_lt, fun z ↦ ?_⟩
    rw [← hφ_iff z, hφ_eq z, hM_mul z]
    have hdot : cvec ⬝ᵥ ![η₀ z, ψ z, η z] =
        cvec 1 * ((![-s_i, 1, s_i * t i - f i] : Fin 3 → ℝ) ⬝ᵥ ![η₀ z, ψ z, η z]) := by
      simp only [dotProduct, Fin.sum_univ_three]
      change cvec 0 * η₀ z + cvec 1 * ψ z + cvec 2 * η z =
        cvec 1 * ((-s_i) * η₀ z + 1 * ψ z + (s_i * t i - f i) * η z)
      dsimp only [s_i]
      field_simp [hc1_pos.ne']; linear_combination η z * hci_zero
    rw [hdot, mul_eq_zero, or_iff_right hc1_pos.ne']
  let s : Fin (ℓ + 2) → ℝ := fun i ↦
    if hi : 2 ≤ i.1 ∧ i.1 ≤ ℓ then (hex_slope i hi.1 hi.2).choose else d ⟨1, by omega⟩
  have hs1 : s ⟨1, by omega⟩ = d ⟨1, by omega⟩ := by
    dsimp [s]
  have hs_spec : ∀ i : Fin (ℓ + 2), (hi2 : 2 ≤ i.1) → (hiℓ : i.1 ≤ ℓ) →
      d i < s i ∧ s i < d ⟨i.1 + 1, by omega⟩ ∧
      ∀ z : ℂ, z ∈ L i ↔
        (![-s i, 1, s i * t i - f i] : Fin 3 → ℝ) ⬝ᵥ (M *ᵥ homogLift z) = 0 :=
    fun i hi2 hiℓ ↦ by
      have hs_eq : s i = (hex_slope i hi2 hiℓ).choose := by
        dsimp [s]; rw [dite_eq_left ⟨hi2, hiℓ⟩]
      rw [hs_eq]
      obtain ⟨_, _, h1, h2, h3⟩ := (hex_slope i hi2 hiℓ).choose_spec
      exact ⟨h1, h2, h3⟩
  have hC_phi : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      ∃ γ_i : ℝ, 0 < γ_i ∧ γ_i < 1 ∧
        η₀ (C i) / η (C i) = t i - γ_i * h i ∧
        ψ (C i) / η (C i) = f i - γ_i * h i * d i := by
    intro i hi2
    let im1 : Fin (ℓ + 2) := ⟨i.1 - 1, by omega⟩
    obtain ⟨a, b, ha, hb, hab, hCi⟩ := hC i hi2
    have hη_Ci : η (C i) = a * η (X im1) + b * η (X i) := by
      have := congrArg η hCi
      rw [show a • X im1 + b • X i = AffineMap.lineMap (X im1) (X i) b by
          rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith],
        AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        show 1 - b = a by linarith] at this
      simpa [smul_eq_mul] using this.symm
    have hη₀_Ci : η₀ (C i) = a * η₀ (X im1) + b * η₀ (X i) := by
      have := congrArg η₀ hCi
      rw [show a • X im1 + b • X i = AffineMap.lineMap (X im1) (X i) b by
          rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith],
        AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        show 1 - b = a by linarith] at this
      simpa [smul_eq_mul] using this.symm
    have hψ_Ci : ψ (C i) = a * ψ (X im1) + b * ψ (X i) := by
      have := congrArg ψ hCi
      rw [show a • X im1 + b • X i = AffineMap.lineMap (X im1) (X i) b by
          rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith],
        AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        show 1 - b = a by linarith] at this
      simpa [smul_eq_mul] using this.symm
    have hη1p := hη_pos (X im1) (poly.apply_mem_hull ℝ _)
    have hη2p := hη_pos (X i) (poly.apply_mem_hull ℝ _)
    have hηCp : 0 < η (C i) := by rw [hη_Ci]; exact add_pos (mul_pos ha hη1p) (mul_pos hb hη2p)
    let γ_i : ℝ := a * η (X im1) / η (C i)
    have hneC : a * η (X im1) + b * η (X i) ≠ 0 := by rw [← hη_Ci]; exact hηCp.ne'
    refine ⟨γ_i, div_pos (mul_pos ha hη1p) hηCp,
      (div_lt_one hηCp).mpr (by linarith [mul_pos hb hη2p]), ?_, ?_⟩
    · rw [hη₀_Ci, hη_Ci]
      have hcr := contact_ratio_eq a b (η₀ (X im1)) (η₀ (X i)) (η (X im1)) (η (X i))
        hab hη1p.ne' hη2p.ne' hneC
      rw [hcr, ← hη_Ci]
    · rw [hψ_Ci, hη_Ci]
      have hcr := contact_ratio_eq a b (ψ (X im1)) (ψ (X i)) (η (X im1)) (η (X i))
        hab hη1p.ne' hη2p.ne' hneC
      rw [hcr, ← hη_Ci]
      have hhi_ne : (t i - t im1) ≠ 0 := (hh_pos i (by omega)).ne'
      have hd_mul : h i * d i = f i - f im1 := by
        change (t i - t im1) * ((f i - f im1) / (t i - t im1)) = f i - f im1
        exact mul_div_cancel₀ _ hhi_ne
      change f i - γ_i * (f i - f im1) = f i - γ_i * h i * d i
      rw [← hd_mul]; ring
  let γ : Fin (ℓ + 2) → ℝ := fun i ↦ if hi : 2 ≤ i.1 then (hC_phi i hi).choose else 1 / 2
  have hγ_spec : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      0 < γ i ∧ γ i < 1 ∧
      η₀ (C i) / η (C i) = t i - γ i * h i ∧
      ψ (C i) / η (C i) = f i - γ i * h i * d i := fun i hi2 ↦ by
    have hγ_eq : γ i = (hC_phi i hi2).choose := by
      dsimp [γ]; rw [dite_eq_left hi2]
    rw [hγ_eq]; exact (hC_phi i hi2).choose_spec
  have hη₀_end : η₀ (X ⟨ℓ + 1, by omega⟩) = η (X ⟨ℓ + 1, by omega⟩) := by
    change η₀ (X ⟨ℓ + 1, by omega⟩) = η₀ (X ⟨ℓ + 1, by omega⟩) + η₁ (X ⟨ℓ + 1, by omega⟩)
    rw [hη₁_end, add_zero]
  exact ⟨M, η₀, η, ψ, t, f, h, d, s, γ, hM_unit, hM_mul, hη_pos,
    hη₀_0, hη₀_end, hψ_0, hψ_end, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    ht0, hf0, ht_end, hf_end, hh_pos, hd_mono, hs1, hs_spec, hγ_spec⟩

private lemma strict_holonomy_track {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε ⟨i.1 - 1, by omega⟩) (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (hX0 : homogLift (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))) ∈
      projLine (chainLambda poly k₀ ε ℓ))
    (M : Matrix (Fin 3) (Fin 3) ℝ) (η₀ η ψ : ℂ →ᵃ[ℝ] ℝ)
    (t f h d s γ x r : Fin (ℓ + 2) → ℝ)
    (hM_unit : IsUnit M.det)
    (hM_mul : ∀ z : ℂ, M *ᵥ homogLift z = ![η₀ z, ψ z, η z])
    (hη_pos : ∀ z ∈ poly.hull ℝ, 0 < η z)
    (hη₀_0 : η₀ (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))) = 0)
    (hψ_0 : ψ (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))) = 0)
    (hh_def : ∀ i : Fin (ℓ + 2), h i = t i - t ⟨i.1 - 1, by omega⟩)
    (hd_def : ∀ i : Fin (ℓ + 2), d i = (f i - f ⟨i.1 - 1, by omega⟩) / h i)
    (ht0 : t ⟨0, by omega⟩ = 0) (hf0 : f ⟨0, by omega⟩ = 0)
    (hh_pos : ∀ i : Fin (ℓ + 2), 1 ≤ i.1 → 0 < h i)
    (hd_mono : ∀ i : Fin (ℓ + 2), 1 ≤ i.1 → (hiℓ : i.1 ≤ ℓ) → d i < d ⟨i.1 + 1, by omega⟩)
    (hs1 : s ⟨1, by omega⟩ = d ⟨1, by omega⟩)
    (hs_spec : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → (hiℓ : i.1 ≤ ℓ) →
      d i < s i ∧ s i < d ⟨i.1 + 1, by omega⟩ ∧
      ∀ z : ℂ, z ∈ L i ↔
        (![-s i, 1, s i * t i - f i] : Fin 3 → ℝ) ⬝ᵥ (M *ᵥ homogLift z) = 0)
    (hγ_spec : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      0 < γ i ∧ γ i < 1 ∧
      η₀ (C i) / η (C i) = t i - γ i * h i ∧
      ψ (C i) / η (C i) = f i - γ i * h i * d i)
    (hx1 : x ⟨1, by omega⟩ = 1 / h ⟨1, by omega⟩)
    (hxr : ∀ i : Fin (ℓ + 2), 1 ≤ i.1 → i.1 ≤ ℓ → 0 < x i ∧ r i = 1 / x i)
    (hrec : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      let im1 : Fin (ℓ + 2) := ⟨i.1 - 1, by omega⟩
      x i = ((1 - γ i) * (s i - d i)) / (γ i * (d i - s im1)) * x im1 +
        (s i - s im1) / (γ i * h i * (d i - s im1)) ∧
      0 < r i ∧
      r i < γ i * h i * (d i - s im1) / (s i - s im1) ∧
      r i < γ i * h i)
    (Z : Fin (ℓ + 2) → Fin 3 → ℝ)
    (hZ : ∀ i : Fin (ℓ + 2), Z i = ![t i - r i, f i - r i * s i, 1]) :
    (∀ m : ℕ, 1 ≤ m → (hm : m ≤ ℓ) →
      M⁻¹ *ᵥ Z ⟨m, by omega⟩ ∈ projLine (chainLineAt poly k₀ ε L m hm)) ∧
    (∀ m : ℕ, (hm1 : 1 ≤ m) → (hm : m ≤ ℓ) →
      ∃ k : ℝ, k ≠ 0 ∧
        (chainProjTo hℓ hN hpoly k₀ hε hC hL m hm1 hm
          ⟨homogLift (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))), hX0⟩).1 =
          k • (M⁻¹ *ᵥ Z ⟨m, by omega⟩)) := by
  let X : Fin (ℓ + 2) → ℂ := chainVertex poly k₀ ε
  have h1ℓ : (⟨1, by omega⟩ : Fin (ℓ + 2)).1 ≤ ℓ := Nat.le_of_lt hℓ
  have hr1 : r ⟨1, by omega⟩ = h ⟨1, by omega⟩ := by
    rw [(hxr ⟨1, by omega⟩ le_rfl h1ℓ).2, hx1, one_div_one_div]
  have hZ1 : Z ⟨1, by omega⟩ = homogLift (0 : ℂ) := by
    have him1_0 : (⟨(⟨1, by omega⟩ : Fin (ℓ + 2)).1 - 1, by omega⟩ : Fin (ℓ + 2)) =
        ⟨0, by omega⟩ := Fin.ext rfl
    have hhi : h ⟨1, by omega⟩ = t ⟨1, by omega⟩ := by
      rw [hh_def ⟨1, by omega⟩, him1_0, ht0, sub_zero]
    have hf1 : f ⟨1, by omega⟩ - h ⟨1, by omega⟩ * d ⟨1, by omega⟩ = 0 := by
      rw [hd_def ⟨1, by omega⟩, him1_0, mul_div_cancel₀ _ (hh_pos ⟨1, by omega⟩ le_rfl).ne',
        hf0, sub_zero, sub_self]
    rw [hZ]
    ext j; fin_cases j
    · change t ⟨1, by omega⟩ - r ⟨1, by omega⟩ = 0; rw [hr1, hhi, sub_self]
    · change f ⟨1, by omega⟩ - r ⟨1, by omega⟩ * s ⟨1, by omega⟩ = 0
      rw [hr1, hs1]; exact hf1
    · rfl
  have hMX0 : M *ᵥ homogLift (X ⟨0, by omega⟩) = η (X ⟨0, by omega⟩) • Z ⟨1, by omega⟩ := by
    rw [hM_mul, hZ1, hη₀_0, hψ_0]
    ext j; fin_cases j <;> simp
  have hZ_proj : ∀ m : ℕ, 1 ≤ m → (hm : m ≤ ℓ) →
      M⁻¹ *ᵥ Z ⟨m, by omega⟩ ∈ projLine (chainLineAt poly k₀ ε L m hm) := by
    intro m hm1 hm
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · have hV1 : M⁻¹ *ᵥ Z ⟨1, by omega⟩ =
          (η (X ⟨0, by omega⟩))⁻¹ • homogLift (X ⟨0, by omega⟩) := by
        have hη0 := (hη_pos (X ⟨0, by omega⟩) (poly.apply_mem_hull ℝ _)).ne'
        calc M⁻¹ *ᵥ Z ⟨1, by omega⟩
            = M⁻¹ *ᵥ ((η (X ⟨0, by omega⟩))⁻¹ • (M *ᵥ homogLift (X ⟨0, by omega⟩))) := by
              rw [hMX0, smul_smul, inv_mul_cancel₀ hη0, one_smul]
          _ = (η (X ⟨0, by omega⟩))⁻¹ • (M⁻¹ *ᵥ (M *ᵥ homogLift (X ⟨0, by omega⟩))) := by
              rw [Matrix.mulVec_smul]
          _ = (η (X ⟨0, by omega⟩))⁻¹ • homogLift (X ⟨0, by omega⟩) := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit, Matrix.one_mulVec]
      rw [chainLineAt_one, hV1]
      exact Submodule.smul_mem _ _ hX0
    · rw [chainLineAt_of_two_le _ _ _ _ hm2]
      let i : Fin (ℓ + 2) := ⟨m, by omega⟩
      let ζ : Fin 3 → ℝ := Mᵀ *ᵥ ![-s i, 1, s i * t i - f i]
      have hζ_ne : ζ ≠ 0 := by
        intro h0
        have h1 : ![-s i, 1, s i * t i - f i] = (0 : Fin 3 → ℝ) := by
          have := congrArg (M⁻¹ᵀ *ᵥ ·) h0
          rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
            Matrix.mul_nonsing_inv _ hM_unit, Matrix.transpose_one, Matrix.one_mulVec] at this
          exact this
        have := congrFun h1 1; simp at this
      have hζ_iff : ∀ z : ℂ, z ∈ L i ↔ ζ ⬝ᵥ homogLift z = 0 := fun z ↦ by
        rw [(hs_spec i (by dsimp [i]; omega) hm).2.2 z]
        dsimp [ζ]; rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [projLine_eq_ker_annihilator (hL i (by dsimp [i]; omega) hm).isSupportingLine.1
        hζ_ne hζ_iff]
      dsimp [ζ]
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hM_unit, Matrix.transpose_one,
        Matrix.one_mulVec, hZ i]
      simp only [dotProduct, Fin.sum_univ_three]
      change (-s i) * (t i - r i) + 1 * (f i - r i * s i) + (s i * t i - f i) * 1 = 0
      ring
  refine ⟨hZ_proj, ?_⟩
  intro m hm1 hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨η (X ⟨0, by omega⟩), (hη_pos _ (poly.apply_mem_hull ℝ _)).ne', ?_⟩
      rw [chainProjTo_one_coe hℓ hN hpoly k₀ hε hC hL hm]
      calc homogLift (X ⟨0, by omega⟩)
          = M⁻¹ *ᵥ (M *ᵥ homogLift (X ⟨0, by omega⟩)) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit, Matrix.one_mulVec]
        _ = η (X ⟨0, by omega⟩) • (M⁻¹ *ᵥ Z ⟨1, by omega⟩) := by
            rw [hMX0, Matrix.mulVec_smul]
    | succ m' =>
      obtain ⟨k, hk, hih⟩ := ih (by omega) (by omega)
      let i : Fin (ℓ + 2) := ⟨m' + 2, by omega⟩
      let im1 : Fin (ℓ + 2) := ⟨m' + 1, by omega⟩
      have hrec_i := hrec i (by dsimp [i]; omega) hm
      have hγ_i := hγ_spec i (by dsimp [i]; omega)
      have hhi := hh_pos i (by dsimp [i]; omega)
      have hri_pos := hrec_i.2.1
      have hrim1_pos : 0 < r im1 := by
        rw [(hxr im1 (by dsimp [im1]; omega) (by dsimp [im1]; omega)).2]
        exact one_div_pos.mpr (hxr im1 (by dsimp [im1]; omega) (by dsimp [im1]; omega)).1
      have hden_pos : 0 < (1 - γ i) * h i + r im1 :=
        add_pos (mul_pos (sub_pos.mpr hγ_i.2.1) hhi) hrim1_pos
      have hnum_pos : 0 < γ i * h i - r i := sub_pos.mpr hrec_i.2.2.2
      let α : ℝ := (γ i * h i - r i) / ((1 - γ i) * h i + r im1)
      have hα_pos : 0 < α := div_pos hnum_pos hden_pos
      have hZ_combo : Z i = (-α) • Z im1 + (1 + α) •
          (![η₀ (C i) / η (C i), ψ (C i) / η (C i), 1] : Fin 3 → ℝ) := by
        have him1_fin : (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)) = im1 := Fin.ext rfl
        have ht_im1 : t im1 = t i - h i := by rw [hh_def i, him1_fin]; ring
        have hf_im1 : f im1 = f i - h i * d i := by
          rw [hd_def i, him1_fin, mul_div_cancel₀ _ hhi.ne']; ring
        have hxi := (hxr i (by dsimp [i]; omega) hm).2
        have hxim1 := (hxr im1 (by dsimp [im1]; omega) (by dsimp [im1]; omega)).2
        have hsd : d i - s im1 ≠ 0 := by
          rcases eq_or_lt_of_le (show 1 ≤ m' + 1 by omega) with hm0 | hm2
          · have him1_1 : im1 = ⟨1, by omega⟩ := Fin.ext (by change m' + 1 = 1; omega)
            rw [him1_1, hs1]
            have hlt := hd_mono ⟨1, by omega⟩ le_rfl h1ℓ
            have hi2' : i = ⟨2, by omega⟩ := Fin.ext (by change m' + 2 = 2; omega)
            rw [hi2']; linarith
          · have hlt := (hs_spec im1 (by dsimp [im1]; omega) (by dsimp [im1]; omega)).2.1
            have hi_eq : (⟨(m' + 1) + 1, by omega⟩ : Fin (ℓ + 2)) = i := Fin.ext rfl
            change s im1 < d (⟨(m' + 1) + 1, by omega⟩ : Fin (ℓ + 2)) at hlt
            rw [hi_eq] at hlt; linarith
        have hxi_pos := (hxr i (by dsimp [i]; omega) hm).1
        have hxim1_pos := (hxr im1 (by dsimp [im1]; omega) (by dsimp [im1]; omega)).1
        have hrec' := hrec_i.1
        rw [him1_fin] at hrec'
        have hcombo := strict_holonomy_z_combo (t i) (f i) (h i) (d i) (s i) (s im1) (γ i)
          (r i) (r im1) (x i) (x im1) hrec' hxi_pos hxim1_pos hxi hxim1 hγ_i.1 hhi.ne' hsd
          hden_pos
        dsimp only at hcombo
        rw [← ht_im1, ← hf_im1, ← hγ_i.2.2.1, ← hγ_i.2.2.2] at hcombo
        rw [hZ i, hZ im1]
        exact hcombo
      have hMC : M *ᵥ homogLift (C i) = η (C i) •
          (![η₀ (C i) / η (C i), ψ (C i) / η (C i), 1] : Fin 3 → ℝ) := by
        have hηC := (hη_pos (C i) (contact_mem_hull k₀ ε hC (by dsimp [i]; omega))).ne'
        rw [hM_mul]; ext j; fin_cases j
        · change η₀ (C i) = η (C i) * (η₀ (C i) / η (C i)); rw [mul_div_cancel₀ _ hηC]
        · change ψ (C i) = η (C i) * (ψ (C i) / η (C i)); rw [mul_div_cancel₀ _ hηC]
        · change η (C i) = η (C i) * 1; rw [mul_one]
      have hV_combo : M⁻¹ *ᵥ Z ⟨m' + 2, by omega⟩ =
          (-α) • (M⁻¹ *ᵥ Z ⟨m' + 1, by omega⟩) +
          ((1 + α) / η (C i)) • homogLift (C i) := by
        have hηC := (hη_pos (C i) (contact_mem_hull k₀ ε hC (by dsimp [i]; omega))).ne'
        have hinvC : M⁻¹ *ᵥ (![η₀ (C i) / η (C i), ψ (C i) / η (C i), 1] : Fin 3 → ℝ) =
            (η (C i))⁻¹ • homogLift (C i) := by
          calc M⁻¹ *ᵥ _ = M⁻¹ *ᵥ ((η (C i))⁻¹ • (M *ᵥ homogLift (C i))) := by
                rw [hMC, smul_smul, inv_mul_cancel₀ hηC, one_smul]
            _ = (η (C i))⁻¹ • (M⁻¹ *ᵥ (M *ᵥ homogLift (C i))) := Matrix.mulVec_smul _ _ _
            _ = (η (C i))⁻¹ • homogLift (C i) := by
                rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit, Matrix.one_mulVec]
        change M⁻¹ *ᵥ Z i = (-α) • (M⁻¹ *ᵥ Z im1) + ((1 + α) / η (C i)) • homogLift (C i)
        rw [hZ_combo, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hinvC,
          smul_smul, div_eq_mul_inv]
      let vPrev : projLine (chainLineAt poly k₀ ε L (m' + 1) (by omega)) :=
        ⟨M⁻¹ *ᵥ Z ⟨m' + 1, by omega⟩, hZ_proj (m' + 1) (by omega) (by omega)⟩
      let vCurr : projLine (chainLineAt poly k₀ ε L (m' + 2) hm) :=
        ⟨M⁻¹ *ᵥ Z ⟨m' + 2, by omega⟩, hZ_proj (m' + 2) (by omega) hm⟩
      have hprev_eq : chainProjTo hℓ hN hpoly k₀ hε hC hL (m' + 1) (by omega) (by omega)
          ⟨homogLift (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))), hX0⟩ = k • vPrev :=
        Subtype.ext hih
      have hstep_map : (projMap (finrank_chainLineAt hN hpoly k₀ hε hL (m' + 1) (by omega))
          (finrank_chainLineAt hN hpoly k₀ hε hL (m' + 2) hm)
          (C ⟨m' + 2, by omega⟩)
          (contact_not_mem_chainLineAt_prev hℓ hN hpoly k₀ hε hC hL (m' + 1) (by omega) hm)
          (contact_not_mem_chainLineAt_curr hN hpoly k₀ hε hC hL (m' + 1) (by omega) hm)
          vPrev).1 = (-α)⁻¹ • vCurr.1 := projMap_apply_eq_smul_of_combo
        (finrank_chainLineAt hN hpoly k₀ hε hL (m' + 1) (by omega))
        (finrank_chainLineAt hN hpoly k₀ hε hL (m' + 2) hm)
        (contact_not_mem_chainLineAt_prev hℓ hN hpoly k₀ hε hC hL (m' + 1) (by omega) hm)
        (contact_not_mem_chainLineAt_curr hN hpoly k₀ hε hC hL (m' + 1) (by omega) hm)
        (v := vPrev) (w := vCurr) (neg_ne_zero.mpr hα_pos.ne') hV_combo
      refine ⟨k * (-α)⁻¹, mul_ne_zero hk (inv_ne_zero (neg_ne_zero.mpr hα_pos.ne')), ?_⟩
      have hstep_eq : chainProjTo hℓ hN hpoly k₀ hε hC hL (m' + 2) (by omega) hm =
          (chainProjTo hℓ hN hpoly k₀ hε hC hL (m' + 1) (by omega) (by omega)).trans
            (projMap (finrank_chainLineAt hN hpoly k₀ hε hL (m' + 1) (by omega))
              (finrank_chainLineAt hN hpoly k₀ hε hL (m' + 2) hm)
              (C ⟨m' + 2, by omega⟩)
              (contact_not_mem_chainLineAt_prev hℓ hN hpoly k₀ hε hC hL (m' + 1) (by omega) hm)
              (contact_not_mem_chainLineAt_curr hN hpoly k₀ hε hC hL
                (m' + 1) (by omega) hm)) := rfl
      rw [hstep_eq, LinearEquiv.trans_apply, hprev_eq, map_smul, Submodule.coe_smul, hstep_map,
        smul_smul]

private lemma strict_holonomy_closing {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε ⟨i.1 - 1, by omega⟩) (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (hX0 : homogLift (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))) ∈
      projLine (chainLambda poly k₀ ε ℓ))
    (M : Matrix (Fin 3) (Fin 3) ℝ) (η₀ η ψ : ℂ →ᵃ[ℝ] ℝ)
    (t f h d s γ r : Fin (ℓ + 2) → ℝ)
    (hM_unit : IsUnit M.det)
    (hM_mul : ∀ z : ℂ, M *ᵥ homogLift z = ![η₀ z, ψ z, η z])
    (hη_pos : ∀ z ∈ poly.hull ℝ, 0 < η z)
    (hη₀_end : η₀ (chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2))) =
      η (chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2))))
    (hψ_end : ψ (chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2))) = 0)
    (hh_def : ∀ i : Fin (ℓ + 2), h i = t i - t ⟨i.1 - 1, by omega⟩)
    (hd_def : ∀ i : Fin (ℓ + 2), d i = (f i - f ⟨i.1 - 1, by omega⟩) / h i)
    (ht_end : t ⟨ℓ + 1, by omega⟩ = 1) (hf_end : f ⟨ℓ + 1, by omega⟩ = 0)
    (hh_pos : ∀ i : Fin (ℓ + 2), 1 ≤ i.1 → 0 < h i)
    (hs_spec : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → (hiℓ : i.1 ≤ ℓ) →
      d i < s i ∧ s i < d ⟨i.1 + 1, by omega⟩ ∧
      ∀ z : ℂ, z ∈ L i ↔
        (![-s i, 1, s i * t i - f i] : Fin 3 → ℝ) ⬝ᵥ (M *ᵥ homogLift z) = 0)
    (hγ_spec : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      0 < γ i ∧ γ i < 1 ∧
      η₀ (C i) / η (C i) = t i - γ i * h i ∧
      ψ (C i) / η (C i) = f i - γ i * h i * d i)
    (hrec_ℓ :
      let iℓ : Fin (ℓ + 2) := ⟨ℓ, by omega⟩
      0 < r iℓ ∧ r iℓ < γ iℓ * h iℓ)
    (Z : Fin (ℓ + 2) → Fin 3 → ℝ)
    (hZ : ∀ i : Fin (ℓ + 2), Z i = ![t i - r i, f i - r i * s i, 1])
    (hZ_proj_ℓ : M⁻¹ *ᵥ Z ⟨ℓ, by omega⟩ ∈ projLine (chainLineAt poly k₀ ε L ℓ le_rfl))
    {kℓ : ℝ} (hkℓ : kℓ ≠ 0)
    (htrack_ℓ : (chainProjTo hℓ hN hpoly k₀ hε hC hL ℓ (by omega) le_rfl
      ⟨homogLift (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))), hX0⟩).1 =
        kℓ • (M⁻¹ *ᵥ Z ⟨ℓ, by omega⟩)) :
    ∃ W ∈ openSegment ℝ (C ⟨ℓ + 1, by omega⟩) (C ⟨ℓ, by omega⟩),
      IsFiniteProjPoint (chainProj hℓ hN hpoly k₀ hε hC hL
        ⟨homogLift (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))), hX0⟩) W := by
  let X : Fin (ℓ + 2) → ℂ := chainVertex poly k₀ ε
  let iℓ : Fin (ℓ + 2) := ⟨ℓ, by omega⟩
  let iℓ1 : Fin (ℓ + 2) := ⟨ℓ + 1, by omega⟩
  have hγ_ℓ := hγ_spec iℓ hℓ
  have hγ_ℓ1 := hγ_spec iℓ1 (by dsimp [iℓ1]; omega)
  have hs_ℓ := hs_spec iℓ hℓ le_rfl
  have hH_pos : 0 < h iℓ1 := hh_pos iℓ1 (by dsimp [iℓ1]; omega)
  have hg_pos : 0 < γ iℓ * h iℓ := mul_pos hγ_ℓ.1 (hh_pos iℓ (by dsimp [iℓ]; omega))
  have hr_pos : 0 < r iℓ := hrec_ℓ.1
  have hr_lt_g : r iℓ < γ iℓ * h iℓ := hrec_ℓ.2
  let G : ℝ → ℝ → ℝ := fun u v ↦
    (t iℓ1 - (t iℓ - r iℓ)) * (v - (f iℓ - r iℓ * s iℓ)) -
    (f iℓ1 - (f iℓ - r iℓ * s iℓ)) * (u - (t iℓ - r iℓ))
  have hiℓ1_prev : (⟨iℓ1.1 - 1, by omega⟩ : Fin (ℓ + 2)) = iℓ := Fin.ext rfl
  have ht_ℓ1 : t iℓ1 = t iℓ + h iℓ1 := by rw [hh_def iℓ1, hiℓ1_prev]; ring
  have hf_ℓ1 : f iℓ1 = f iℓ + h iℓ1 * d iℓ1 := by
    rw [hd_def iℓ1, hiℓ1_prev, hh_def iℓ1, hiℓ1_prev]
    have hne : t iℓ1 - t iℓ ≠ 0 := by simpa [hh_def iℓ1, hiℓ1_prev] using hH_pos.ne'
    field_simp [hne]; ring
  have hG_Cℓ : 0 < G (η₀ (C iℓ) / η (C iℓ)) (ψ (C iℓ) / η (C iℓ)) := by
    rw [hγ_ℓ.2.2.1, hγ_ℓ.2.2.2]
    have hval : G (t iℓ - γ iℓ * h iℓ) (f iℓ - γ iℓ * h iℓ * d iℓ) =
        h iℓ1 * (γ iℓ * h iℓ - r iℓ) * (d iℓ1 - s iℓ) +
        (γ iℓ * h iℓ) * (h iℓ1 + r iℓ) * (s iℓ - d iℓ) := by
      dsimp [G]; rw [ht_ℓ1, hf_ℓ1]; ring
    rw [hval]
    have h1 : 0 < h iℓ1 * (γ iℓ * h iℓ - r iℓ) * (d iℓ1 - s iℓ) :=
      mul_pos (mul_pos hH_pos (sub_pos.mpr hr_lt_g)) (sub_pos.mpr hs_ℓ.2.1)
    have h2 : 0 < (γ iℓ * h iℓ) * (h iℓ1 + r iℓ) * (s iℓ - d iℓ) :=
      mul_pos (mul_pos hg_pos (add_pos hH_pos hr_pos)) (sub_pos.mpr hs_ℓ.1)
    linarith
  have hG_Cℓ1 : G (η₀ (C iℓ1) / η (C iℓ1)) (ψ (C iℓ1) / η (C iℓ1)) < 0 := by
    rw [hγ_ℓ1.2.2.1, hγ_ℓ1.2.2.2]
    have hval : G (t iℓ1 - γ iℓ1 * h iℓ1) (f iℓ1 - γ iℓ1 * h iℓ1 * d iℓ1) =
        -(γ iℓ1 * h iℓ1 * r iℓ * (d iℓ1 - s iℓ)) := by
      dsimp [G]; rw [ht_ℓ1, hf_ℓ1]; ring
    rw [hval]
    exact neg_lt_zero.mpr (mul_pos (mul_pos (mul_pos hγ_ℓ1.1 hH_pos) hr_pos)
      (sub_pos.mpr hs_ℓ.2.1))
  set g₁ := G (η₀ (C iℓ) / η (C iℓ)) (ψ (C iℓ) / η (C iℓ))
  set g₂ := G (η₀ (C iℓ1) / η (C iℓ1)) (ψ (C iℓ1) / η (C iℓ1))
  let lam : ℝ := (-g₂) / (g₁ - g₂)
  have hlam0 : 0 < lam := div_pos (neg_pos.mpr hG_Cℓ1) (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hηCℓ := hη_pos (C iℓ) (contact_mem_hull k₀ ε hC hℓ)
  have hηCℓ1 := hη_pos (C iℓ1) (contact_mem_hull k₀ ε hC (by dsimp [iℓ1]; omega))
  let p : ℝ := (1 - lam) / η (C iℓ1)
  let q : ℝ := lam / η (C iℓ)
  have hp_pos : 0 < p := div_pos (sub_pos.mpr hlam1) hηCℓ1
  have hq_pos : 0 < q := div_pos hlam0 hηCℓ
  let W : ℂ := (p / (p + q)) • C iℓ1 + (q / (p + q)) • C iℓ
  have hW_open : W ∈ openSegment ℝ (C iℓ1) (C iℓ) :=
    ⟨p / (p + q), q / (p + q), div_pos hp_pos (add_pos hp_pos hq_pos),
      div_pos hq_pos (add_pos hp_pos hq_pos), by field_simp [(add_pos hp_pos hq_pos).ne'], rfl⟩
  have hW_K : W ∈ chainTargetLine C := by
    have hseg : W ∈ segment ℝ (C iℓ) (C iℓ1) :=
      segment_symm ℝ (C iℓ1) (C iℓ) ▸ openSegment_subset_segment ℝ _ _ hW_open
    exact (chainTargetLine C).convex.segment_subset (left_mem_affineSpan_pair ℝ _ _)
      (right_mem_affineSpan_pair ℝ _ _) hseg
  let uW : ℝ := (1 - lam) * (η₀ (C iℓ1) / η (C iℓ1)) + lam * (η₀ (C iℓ) / η (C iℓ))
  let vW : ℝ := (1 - lam) * (ψ (C iℓ1) / η (C iℓ1)) + lam * (ψ (C iℓ) / η (C iℓ))
  have hMW : (p + q) • (M *ᵥ homogLift W) = ![uW, vW, 1] := by
    have hW_lift : homogLift W =
        (p / (p + q)) • homogLift (C iℓ1) + (q / (p + q)) • homogLift (C iℓ) := by
      have : W = AffineMap.lineMap (C iℓ1) (C iℓ) (q / (p + q)) := by
        rw [AffineMap.lineMap_apply_module]
        have h1 : 1 - q / (p + q) = p / (p + q) := by
          field_simp [(add_pos hp_pos hq_pos).ne']; ring
        rw [h1]
      rw [this, homogLift_lineMap]
      have h1 : 1 - q / (p + q) = p / (p + q) := by
        field_simp [(add_pos hp_pos hq_pos).ne']; ring
      rw [h1]
    rw [hW_lift, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_smul,
      smul_smul, mul_div_cancel₀ _ (add_pos hp_pos hq_pos).ne',
      mul_div_cancel₀ _ (add_pos hp_pos hq_pos).ne', hM_mul, hM_mul]
    ext j; fin_cases j
    · dsimp [uW, p, q]; field_simp [hηCℓ1.ne', hηCℓ.ne']
    · dsimp [vW, p, q]; field_simp [hηCℓ1.ne', hηCℓ.ne']
    · dsimp [p, q]; field_simp [hηCℓ1.ne', hηCℓ.ne']; ring
  have hG_W : G uW vW = 0 := by
    have hlin : G uW vW = (1 - lam) * g₂ + lam * g₁ := by dsimp [G, uW, vW, g₁, g₂]; ring
    rw [hlin]; dsimp [lam]; field_simp [(by linarith : g₁ - g₂ ≠ 0)]; ring
  have hdx_pos : 0 < t iℓ1 - (t iℓ - r iℓ) := by rw [ht_ℓ1]; linarith
  let θ : ℝ := (uW - (t iℓ - r iℓ)) / (t iℓ1 - (t iℓ - r iℓ))
  have hθ_mul : θ * (t iℓ1 - (t iℓ - r iℓ)) = uW - (t iℓ - r iℓ) :=
    div_mul_cancel₀ _ hdx_pos.ne'
  have hW_Z : (![uW, vW, 1] : Fin 3 → ℝ) = (1 - θ) • Z iℓ +
      θ • (![t iℓ1, f iℓ1, 1] : Fin 3 → ℝ) := by
    rw [hZ iℓ]
    ext j; fin_cases j
    · change uW = (1 - θ) * (t iℓ - r iℓ) + θ * t iℓ1; linarith [hθ_mul]
    · change vW = (1 - θ) * (f iℓ - r iℓ * s iℓ) + θ * f iℓ1
      have hG_W' : (t iℓ1 - (t iℓ - r iℓ)) * (vW - (f iℓ - r iℓ * s iℓ)) =
          (f iℓ1 - (f iℓ - r iℓ * s iℓ)) * (uW - (t iℓ - r iℓ)) :=
        sub_eq_zero.mp hG_W
      have hprod : (t iℓ1 - (t iℓ - r iℓ)) * vW =
          (t iℓ1 - (t iℓ - r iℓ)) * ((1 - θ) * (f iℓ - r iℓ * s iℓ) + θ * f iℓ1) := by
        calc (t iℓ1 - (t iℓ - r iℓ)) * vW
            = (t iℓ1 - (t iℓ - r iℓ)) * (vW - (f iℓ - r iℓ * s iℓ)) +
                (t iℓ1 - (t iℓ - r iℓ)) * (f iℓ - r iℓ * s iℓ) := by ring
          _ = (f iℓ1 - (f iℓ - r iℓ * s iℓ)) * (θ * (t iℓ1 - (t iℓ - r iℓ))) +
                (t iℓ1 - (t iℓ - r iℓ)) * (f iℓ - r iℓ * s iℓ) := by rw [hG_W', hθ_mul]
          _ = (t iℓ1 - (t iℓ - r iℓ)) * ((1 - θ) * (f iℓ - r iℓ * s iℓ) + θ * f iℓ1) := by ring
      exact mul_left_cancel₀ hdx_pos.ne' hprod
    · dsimp; ring
  have hM_end : M *ᵥ homogLift (X iℓ1) = η (X iℓ1) • (![t iℓ1, f iℓ1, 1] : Fin 3 → ℝ) := by
    have hX_eq : X iℓ1 = chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) := rfl
    rw [hM_mul, ht_end, hf_end, hX_eq, hη₀_end, hψ_end]
    ext j; fin_cases j <;> simp
  have h1mθ_ne : 1 - θ ≠ 0 := by
    intro h0
    have hθ1 : θ = 1 := by linarith
    rw [hθ1, sub_self, zero_smul, zero_add, one_smul] at hW_Z
    have hW_eq_end : (p + q) • homogLift W = (η (X iℓ1))⁻¹ • homogLift (X iℓ1) := by
      have hηe := (hη_pos (X iℓ1) (poly.apply_mem_hull ℝ _)).ne'
      calc (p + q) • homogLift W
          = M⁻¹ *ᵥ ((p + q) • (M *ᵥ homogLift W)) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit,
              Matrix.one_mulVec]
        _ = M⁻¹ *ᵥ ((η (X iℓ1))⁻¹ • (M *ᵥ homogLift (X iℓ1))) := by
            rw [hMW, hW_Z, hM_end, smul_smul, inv_mul_cancel₀ hηe, one_smul]
        _ = (η (X iℓ1))⁻¹ • homogLift (X iℓ1) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit,
              Matrix.one_mulVec]
    have hW_eq : W = X iℓ1 := by
      have hfp := congrArg fromHomogProj hW_eq_end
      rw [fromHomogProj_smul (add_pos hp_pos hq_pos).ne', fromHomogProj_homogLift,
        fromHomogProj_smul (inv_ne_zero (hη_pos (X iℓ1) (poly.apply_mem_hull ℝ _)).ne'),
        fromHomogProj_homogLift] at hfp
      exact hfp
    rw [hW_eq] at hW_K
    exact chainEnd_not_mem_chainTargetLine hℓ hN hpoly k₀ hε hC hW_K
  have hW_V : (p + q) • homogLift W =
      (1 - θ) • (M⁻¹ *ᵥ Z iℓ) + (θ / η (X iℓ1)) • homogLift (X iℓ1) := by
    have hηe := (hη_pos (X iℓ1) (poly.apply_mem_hull ℝ _)).ne'
    have h1 := congrArg (M⁻¹ *ᵥ ·) hMW
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit,
      Matrix.one_mulVec, hW_Z, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at h1
    have hinv_e : M⁻¹ *ᵥ (![t iℓ1, f iℓ1, 1] : Fin 3 → ℝ) =
        (η (X iℓ1))⁻¹ • homogLift (X iℓ1) := by
      calc M⁻¹ *ᵥ _ = M⁻¹ *ᵥ ((η (X iℓ1))⁻¹ • (M *ᵥ homogLift (X iℓ1))) := by
            rw [hM_end, smul_smul, inv_mul_cancel₀ hηe, one_smul]
        _ = (η (X iℓ1))⁻¹ • homogLift (X iℓ1) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit,
              Matrix.one_mulVec]
    rw [hinv_e, smul_smul, ← div_eq_mul_inv] at h1
    exact h1
  let vℓ : projLine (chainLineAt poly k₀ ε L ℓ le_rfl) := ⟨M⁻¹ *ᵥ Z iℓ, hZ_proj_ℓ⟩
  let vW' : projLine (chainTargetLine C) :=
    ⟨(p + q) • homogLift W, Submodule.smul_mem _ _
      ((mem_projLine_homogLift_iff (finrank_chainTargetLine hℓ hN hpoly k₀ hε hC) W).mp hW_K)⟩
  have hfin_step := projMap_apply_eq_smul_of_combo
    (finrank_chainLineAt hN hpoly k₀ hε hL ℓ le_rfl)
    (finrank_chainTargetLine hℓ hN hpoly k₀ hε hC)
    (by
      rw [chainLineAt_of_two_le _ _ _ _ hℓ]
      exact chainEnd_not_mem_exposingLine hℓ hN hpoly k₀ hε hL)
    (chainEnd_not_mem_chainTargetLine hℓ hN hpoly k₀ hε hC)
    (v := vℓ) (w := vW') h1mθ_ne hW_V
  have hℓ_sub : chainProjTo hℓ hN hpoly k₀ hε hC hL ℓ (by omega) le_rfl
      ⟨homogLift (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))), hX0⟩ = kℓ • vℓ :=
    Subtype.ext htrack_ℓ
  refine ⟨W, hW_open, ?_⟩
  have hfinal_val : (chainProj hℓ hN hpoly k₀ hε hC hL
      ⟨homogLift (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))), hX0⟩).1 =
      (kℓ * (1 - θ)⁻¹ * (p + q)) • homogLift W := by
    have hproj_eq : chainProj hℓ hN hpoly k₀ hε hC hL =
        (chainProjTo hℓ hN hpoly k₀ hε hC hL ℓ (by omega) le_rfl).trans
          (projMap (finrank_chainLineAt hN hpoly k₀ hε hL ℓ le_rfl)
            (finrank_chainTargetLine hℓ hN hpoly k₀ hε hC)
            (chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)))
            (by
              rw [chainLineAt_of_two_le _ _ _ _ hℓ]
              exact chainEnd_not_mem_exposingLine hℓ hN hpoly k₀ hε hL)
            (chainEnd_not_mem_chainTargetLine hℓ hN hpoly k₀ hε hC)) := rfl
    rw [hproj_eq, LinearEquiv.trans_apply, hℓ_sub, map_smul, Submodule.coe_smul, hfin_step]
    change kℓ • ((1 - θ)⁻¹ • ((p + q) • homogLift W)) = _
    rw [smul_smul, smul_smul]
  have hcoef_ne : kℓ * (1 - θ)⁻¹ * (p + q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hkℓ (inv_ne_zero h1mθ_ne)) (add_pos hp_pos hq_pos).ne'
  exact ⟨by rw [hfinal_val]; simp [hcoef_ne], kℓ * (1 - θ)⁻¹ * (p + q), hcoef_ne, hfinal_val⟩

/-- **Strict holonomy (`eq:strict-holonomy`)**: `chainProj` maps `X_1` to `C_{ℓ+1}` and maps `X_0`
to a finite point strictly inside the open segment `(C_{ℓ+1}, C_ℓ)`. -/
theorem chain_strict_holonomy {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε ⟨i.1 - 1, by omega⟩) (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (hX1 : homogLift (chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2))) ∈
      projLine (chainLambda poly k₀ ε ℓ))
    (hX0 : homogLift (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))) ∈
      projLine (chainLambda poly k₀ ε ℓ)) :
    IsFiniteProjPoint (chainProj hℓ hN hpoly k₀ hε hC hL
        ⟨homogLift (chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2))), hX1⟩)
      (C ⟨ℓ + 1, by omega⟩) ∧
    ∃ W ∈ openSegment ℝ (C ⟨ℓ + 1, by omega⟩) (C ⟨ℓ, by omega⟩),
      IsFiniteProjPoint (chainProj hℓ hN hpoly k₀ hε hC hL
        ⟨homogLift (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))), hX0⟩) W := by
  have hpart1 : IsFiniteProjPoint (chainProj hℓ hN hpoly k₀ hε hC hL
      ⟨homogLift (chainVertex poly k₀ ε ⟨1, by omega⟩), hX1⟩) (C ⟨ℓ + 1, by omega⟩) := by
    have hproj_apply : chainProj hℓ hN hpoly k₀ hε hC hL
        ⟨homogLift (chainVertex poly k₀ ε ⟨1, by omega⟩), hX1⟩ =
        projMap (finrank_chainLineAt hN hpoly k₀ hε hL ℓ le_rfl)
          (finrank_chainTargetLine hℓ hN hpoly k₀ hε hC)
          (chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)))
          (by
            rw [chainLineAt_of_two_le _ _ _ _ hℓ]
            exact chainEnd_not_mem_exposingLine hℓ hN hpoly k₀ hε hL)
          (chainEnd_not_mem_chainTargetLine hℓ hN hpoly k₀ hε hC)
          (chainProjTo hℓ hN hpoly k₀ hε hC hL ℓ (by omega) le_rfl
            ⟨homogLift (chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2))), hX1⟩) := rfl
    rw [hproj_apply]
    exact (chainProjTo_apply_X1 hℓ hN hpoly k₀ hε hC hL ℓ (by omega) le_rfl hX1).projMap_collinear
      (finrank_chainLineAt hN hpoly k₀ hε hL ℓ le_rfl)
      (finrank_chainTargetLine hℓ hN hpoly k₀ hε hC) _ _
      (right_mem_affineSpan_pair ℝ _ _)
      (mem_affineSpan_of_mem_openSegment_swap (hC ⟨ℓ + 1, by omega⟩ (by dsimp; omega)))
  refine ⟨hpart1, ?_⟩
  obtain ⟨M, η₀, η, ψ, t, f, h, d, s, γ, hM_unit, hM_mul, hη_pos, hη₀_0, hη₀_end,
    hψ_0, hψ_end, _, _, hh_def, hd_def, ht0, hf0, ht_end, hf_end, hh_pos, hd_mono, hs1,
    hs_spec, hγ_spec⟩ := strict_holonomy_coords_setup hℓ hN hpoly k₀ hε hC hL
  obtain ⟨x, r, hx1, hxr, hrec⟩ := positive_transfer_recurrence hℓ h d s γ
    hh_pos (fun i hi2 ↦ (hγ_spec i hi2).1) (fun i hi2 ↦ (hγ_spec i hi2).2.1)
    hs1 hd_mono (fun i hi2 hiℓ ↦ ⟨(hs_spec i hi2 hiℓ).1, (hs_spec i hi2 hiℓ).2.1⟩)
  let Z : Fin (ℓ + 2) → Fin 3 → ℝ := fun i ↦ ![t i - r i, f i - r i * s i, 1]
  obtain ⟨hZ_proj, htrack⟩ := strict_holonomy_track hℓ hN hpoly k₀ hε hC hL hX0
    M η₀ η ψ t f h d s γ x r hM_unit hM_mul hη_pos hη₀_0 hψ_0 hh_def hd_def ht0 hf0
    hh_pos hd_mono hs1 hs_spec hγ_spec hx1 hxr hrec Z (fun _ ↦ rfl)
  obtain ⟨kℓ, hkℓ, htrack_ℓ⟩ := htrack ℓ (by omega) le_rfl
  have hrec_ℓ := hrec ⟨ℓ, by omega⟩ hℓ le_rfl
  exact strict_holonomy_closing hℓ hN hpoly k₀ hε hC hL hX0
    M η₀ η ψ t f h d s γ r hM_unit hM_mul hη_pos hη₀_end hψ_end hh_def hd_def
    ht_end hf_end hh_pos hs_spec hγ_spec ⟨hrec_ℓ.2.1, hrec_ℓ.2.2.2⟩ Z (fun _ ↦ rfl)
    (hZ_proj ℓ (by omega) le_rfl) hkℓ htrack_ℓ

end PositiveTransferAndStrictHolonomy

end Papers.arxiv_2609_26058
