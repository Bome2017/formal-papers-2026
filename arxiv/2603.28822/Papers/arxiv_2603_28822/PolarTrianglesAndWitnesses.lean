module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Murad, "A Symmetric
   Polynomial Approach to Poncelet Triangles Inscribed in a circle and circumscribed about
   Central Conics", arXiv:2603.28822 (v1), https://arxiv.org/abs/2603.28822v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28822.OrthicPolarInvariants
public import Papers.arxiv_2603_28822.PolarCirclesAndLocus
public import Papers.arxiv_2603_28822.TangentialInvariants
public import Papers.arxiv_2603_28822.HomotheticSequences
public import Papers.arxiv_2603_28822.InellipseConstructions
public import Papers.arxiv_2603_28822.ExtremalAreas
import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# General Polar Triangles, Counterexamples, and Non-Vacuity Witnesses

Formalizes the general polar triangle construction (`\label{def:5.2}`, first sentence) of
`arXiv:2603.28822v1` together with concrete canonical-carrier disproofs of un-repaired source
statements and joint standing-hypothesis non-vacuity witnesses under standard Lean axioms (`0`
megatheorems):

* General polar triangle `polarTriangle`: vertex coordinates
  `polarTrianglePoints`, polar-line incidence `polarTrianglePoints_mem_polarLine`, affine
  independence `polarTrianglePoints_affineIndependent`, sideline polarity
  `polarTriangle_sideline_eq_polarLine`, and circumcircle specialization
  `polarTriangle_eq_tangentialTriangle_of_circumsphere`.
* Counterexamples to un-repaired source claims:
  - `thm_1_1_converse_counterexample` (`\label{thm:1.1}` converse without `S ∩ D.exteriorRegion`)
  - `prop_2_3_b_exterior_pedal_counterexample` (`\label{prop:2.3}`(b) exterior pedal point)
  - `prop_2_4_b_exterior_pedal_counterexample` (`\label{prop:2.4}`(b) hyperbola pedal point)
  - `cor_5_6_obtuse_sign_counterexample` (`\label{cor:5.6}` / `\label{eq:5.5}` missing `|·|`)
  - `poncelet_orthic_inverse_counterexample_exists` (`\label{cor:5.11}` center-coincident case)
  - `prop_locus_orthic_obtuse_counterexample` (`\label{prop:locus-orthic}` obtuse regime)
* Joint non-vacuity witness `poncelet_headline_nonvacuity_witnesses` across acute/obtuse center-
  and focus-coincident Poncelet regimes.

## Source correspondence

* `main.tex` (`arXiv:2603.28822v1`): Section 1 (`thm:1.1`),
  Section 2 (`prop:2.3`, `prop:2.4`), Section 5.1 (`cor:5.6`, `cor:5.11`, `prop:locus-orthic`),
  and Section 5.2 (`def:5.2`, `main.tex:1110`).
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Real
open scoped RealInnerProductSpace Affine

section Helpers

private def cycJ (i : Fin 3) : Fin 3 :=
  match i with | 0 => 1 | 1 => 2 | 2 => 0

private def cycK (i : Fin 3) : Fin 3 :=
  match i with | 0 => 2 | 1 => 0 | 2 => 1

private lemma cycJ_ne_cycK (i : Fin 3) : cycJ i ≠ cycK i := by
  fin_cases i <;> decide

private lemma cycJ_ne_self (i : Fin 3) : cycJ i ≠ i := by
  fin_cases i <;> decide

private lemma cycK_ne_self (i : Fin 3) : cycK i ≠ i := by
  fin_cases i <;> decide

private lemma sideline_eq_cycJK (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    sideline T i = line[ℝ, T.points (cycJ i), T.points (cycK i)] := by
  fin_cases i
  · exact sideline_zero T
  · exact sideline_one T
  · exact sideline_two T

private lemma quadForm_mulVec_symm (D : CentralConic) (x y : Fin 2 → ℝ) :
    dotProduct (D.quadForm.mulVec x) y = dotProduct x (D.quadForm.mulVec y) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, D.quadForm_symm_entry]
  ring

private lemma mem_line_of_det_eq_zero {p q x : Plane} (hpq : p ≠ q)
    (hdet : (x 0 - p 0) * (q 1 - p 1) - (x 1 - p 1) * (q 0 - p 0) = 0) :
    x ∈ line[ℝ, p, q] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  by_cases hdx : q 0 - p 0 = 0
  · have hdy : q 1 - p 1 ≠ 0 := fun h ↦ hpq (plane_ext (by linarith) (by linarith))
    have hq0 : q.ofLp 0 = p.ofLp 0 := sub_eq_zero.mp hdx
    have hmul : (x 0 - p 0) * (q 1 - p 1) = 0 := by
      rw [hdx, mul_zero, sub_zero] at hdet
      exact hdet
    have hx0 : x.ofLp 0 = p.ofLp 0 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdy)
    refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
    rw [AffineMap.lineMap_apply_module]
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hx0, hq0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hdy' : q.ofLp 1 - p.ofLp 1 ≠ 0 := hdy
      field_simp [hdy']; ring
  · have hx1 : x.ofLp 1 = (x.ofLp 0 - p.ofLp 0) / (q.ofLp 0 - p.ofLp 0) *
        (q.ofLp 1 - p.ofLp 1) + p.ofLp 1 := by
      have hdx' : q.ofLp 0 - p.ofLp 0 ≠ 0 := hdx
      have hdet' : (x.ofLp 0 - p.ofLp 0) * (q.ofLp 1 - p.ofLp 1) -
          (x.ofLp 1 - p.ofLp 1) * (q.ofLp 0 - p.ofLp 0) = 0 := hdet
      field_simp [hdx']
      linear_combination -hdet'
    refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
    rw [AffineMap.lineMap_apply_module]
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hdx' : q.ofLp 0 - p.ofLp 0 ≠ 0 := hdx
      field_simp [hdx']; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hx1]; ring

private lemma subtype_ne_zero_eq_zero (g : {x : Fin 3 // x ≠ 0} → ℝ)
    (h1 : g ⟨1, by decide⟩ = 0) (h2 : g ⟨2, by decide⟩ = 0) :
    ∀ k : {x : Fin 3 // x ≠ 0}, g k = 0 := by
  rintro ⟨m, hm⟩
  fin_cases m <;> first | exact absurd rfl hm | exact h1 | exact h2

private lemma affineIndependent_of_det_ne_zero {p₀ p₁ p₂ : Plane}
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    AffineIndependent ℝ ![p₀, p₁, p₂] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] 0, Fintype.linearIndependent_iff]
  intro g hg
  have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [hfin, Finset.sum_pair (by decide)] at hg
  set c₁ := g ⟨1, by decide⟩
  set c₂ := g ⟨2, by decide⟩
  have h0 : c₁ * (p₁ 0 - p₀ 0) + c₂ * (p₂ 0 - p₀ 0) = 0 := by
    have := congr_arg (fun v : Plane ↦ v 0) hg
    simpa [c₁, c₂, vsub_eq_sub] using this
  have h1 : c₁ * (p₁ 1 - p₀ 1) + c₂ * (p₂ 1 - p₀ 1) = 0 := by
    have := congr_arg (fun v : Plane ↦ v 1) hg
    simpa [c₁, c₂, vsub_eq_sub] using this
  have hc₁ : c₁ = 0 :=
    (mul_eq_zero.mp (by linear_combination (p₂ 1 - p₀ 1) * h0 - (p₂ 0 - p₀ 0) * h1 :
      c₁ * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) = 0)).resolve_right
      hdet
  have hc₂ : c₂ = 0 :=
    (mul_eq_zero.mp (by linear_combination (p₁ 0 - p₀ 0) * h1 - (p₁ 1 - p₀ 1) * h0 :
      c₂ * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) = 0)).resolve_right
      hdet
  exact subtype_ne_zero_eq_zero g hc₁ hc₂

end Helpers

/-! ### General Polar Triangle -/

section PolarTriangle

/-- Vertex $P_i$ of the polar triangle of `T` with respect to central conic `D`,
defined as the intersection of the polar lines of the other two vertices `T.points j` and
`T.points k`. -/
noncomputable def polarTrianglePoints (D : CentralConic) (T : Affine.Triangle ℝ Plane)
    (i : Fin 3) : Plane :=
  let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
  let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
  let u := D.quadForm.mulVec (WithLp.ofLp (T.points j - D.center))
  let v := D.quadForm.mulVec (WithLp.ofLp (T.points k - D.center))
  let d := u 0 * v 1 - u 1 * v 0
  D.center + pt ((v 1 - u 1) / d) ((u 0 - v 0) / d)

theorem polarTrianglePoints_def (D : CentralConic) (T : Affine.Triangle ℝ Plane)
    (i : Fin 3) :
    polarTrianglePoints D T i =
      let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
      let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
      let u := D.quadForm.mulVec (WithLp.ofLp (T.points j - D.center))
      let v := D.quadForm.mulVec (WithLp.ofLp (T.points k - D.center))
      D.center +
        pt ((v 1 - u 1) / (u 0 * v 1 - u 1 * v 0)) ((u 0 - v 0) / (u 0 * v 1 - u 1 * v 0)) := by
  rfl

private lemma polarTrianglePoints_eq_cycJK (D : CentralConic) (T : Affine.Triangle ℝ Plane)
    (i : Fin 3) :
    let u := D.quadForm.mulVec (WithLp.ofLp (T.points (cycJ i) - D.center))
    let v := D.quadForm.mulVec (WithLp.ofLp (T.points (cycK i) - D.center))
    let d := u 0 * v 1 - u 1 * v 0
    polarTrianglePoints D T i = D.center + pt ((v 1 - u 1) / d) ((u 0 - v 0) / d) := by
  fin_cases i <;> rfl

private lemma polarTriangle_det_ne_zero {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hC : ∀ i : Fin 3, D.center ∉ sideline T i) (i : Fin 3) :
    let u := D.quadForm.mulVec (WithLp.ofLp (T.points (cycJ i) - D.center))
    let v := D.quadForm.mulVec (WithLp.ofLp (T.points (cycK i) - D.center))
    u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  intro u v
  set p := T.points (cycJ i) - D.center
  set q := T.points (cycK i) - D.center
  have hpq_det : p 0 * q 1 - p 1 * q 0 ≠ 0 := by
    intro h0
    apply hC i
    rw [sideline_eq_cycJK]
    refine mem_line_of_det_eq_zero (vertices_ne T (cycJ_ne_cycK i)) ?_
    have hid :
        (D.center 0 - T.points (cycJ i) 0) * (T.points (cycK i) 1 - T.points (cycJ i) 1) -
          (D.center 1 - T.points (cycJ i) 1) * (T.points (cycK i) 0 - T.points (cycJ i) 0) =
          -(p 0 * q 1 - p 1 * q 0) := by
      change (D.center.ofLp 0 - (T.points (cycJ i)).ofLp 0) *
            ((T.points (cycK i)).ofLp 1 - (T.points (cycJ i)).ofLp 1) -
          (D.center.ofLp 1 - (T.points (cycJ i)).ofLp 1) *
            ((T.points (cycK i)).ofLp 0 - (T.points (cycJ i)).ofLp 0) =
          -(((T.points (cycJ i)).ofLp 0 - D.center.ofLp 0) *
              ((T.points (cycK i)).ofLp 1 - D.center.ofLp 1) -
            ((T.points (cycJ i)).ofLp 1 - D.center.ofLp 1) *
              ((T.points (cycK i)).ofLp 0 - D.center.ofLp 0))
      ring
    rw [hid, h0, neg_zero]
  have hdet_eq : u 0 * v 1 - u 1 * v 0 = D.quadForm.det * (p 0 * q 1 - p 1 * q 0) := by
    rw [det_fin_two]
    simp only [u, v, mulVec, dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, p, q]
    ring
  rw [hdet_eq]
  exact mul_ne_zero D.det_ne_zero hpq_det

/-- For `j ≠ i`, the polar triangle vertex `polarTrianglePoints D T i` lies on the polar line
`D.polarLine (T.points j)`. -/
theorem polarTrianglePoints_mem_polarLine {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hC : ∀ i : Fin 3, D.center ∉ sideline T i) {i j : Fin 3} (hji : j ≠ i) :
    polarTrianglePoints D T i ∈ D.polarLine (T.points j) := by
  rw [CentralConic.mem_polarLine_iff, polarTrianglePoints_eq_cycJK]
  set u := D.quadForm.mulVec (WithLp.ofLp (T.points (cycJ i) - D.center))
  set v := D.quadForm.mulVec (WithLp.ofLp (T.points (cycK i) - D.center))
  set d := u 0 * v 1 - u 1 * v 0
  have hd : d ≠ 0 := polarTriangle_det_ne_zero hC i
  have hsub : WithLp.ofLp (D.center + pt ((v 1 - u 1) / d) ((u 0 - v 0) / d) - D.center) =
      ![(v 1 - u 1) / d, (u 0 - v 0) / d] := by
    rw [add_sub_cancel_left, ofLp_pt]
  rw [hsub]
  have hcases : j = cycJ i ∨ j = cycK i := by
    fin_cases i <;> fin_cases j <;> simp_all [cycJ, cycK]
  rcases hcases with rfl | rfl
  · change dotProduct ![(v 1 - u 1) / d, (u 0 - v 0) / d] u = 1
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnum : (v 1 - u 1) / d * u 0 + (u 0 - v 0) / d * u 1 = d / d := by
      dsimp [d]; ring
    rw [hnum, div_self hd]
  · change dotProduct ![(v 1 - u 1) / d, (u 0 - v 0) / d] v = 1
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnum : (v 1 - u 1) / d * v 0 + (u 0 - v 0) / d * v 1 = d / d := by
      dsimp [d]; ring
    rw [hnum, div_self hd]

private lemma not_all_dotProduct_eq_one (T : Affine.Triangle ℝ Plane) (M₀ : Plane)
    (w : Fin 2 → ℝ) :
    ¬ ∀ i : Fin 3, dotProduct w (WithLp.ofLp (T.points i - M₀)) = 1 := by
  intro hw
  have h1 : dotProduct w (WithLp.ofLp (T.points 1 - T.points 0)) = 0 := by
    have hsub : WithLp.ofLp (T.points 1 - T.points 0) =
        WithLp.ofLp (T.points 1 - M₀) - WithLp.ofLp (T.points 0 - M₀) := by
      ext m; simp
    rw [hsub, dotProduct_sub, hw 1, hw 0, sub_self]
  have h2 : dotProduct w (WithLp.ofLp (T.points 2 - T.points 0)) = 0 := by
    have hsub : WithLp.ofLp (T.points 2 - T.points 0) =
        WithLp.ofLp (T.points 2 - M₀) - WithLp.ofLp (T.points 0 - M₀) := by
      ext m; simp
    rw [hsub, dotProduct_sub, hw 2, hw 0, sub_self]
  simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply] at h1 h2
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
  rw [Fintype.linearIndependent_iff] at hli
  set e₁ := T.points 1 - T.points 0
  set e₂ := T.points 2 - T.points 0
  have he10 : e₁ 0 = T.points 1 0 - T.points 0 0 := rfl
  have he11 : e₁ 1 = T.points 1 1 - T.points 0 1 := rfl
  have he20 : e₂ 0 = T.points 2 0 - T.points 0 0 := rfl
  have he21 : e₂ 1 = T.points 2 1 - T.points 0 1 := rfl
  rw [← he10, ← he11] at h1
  rw [← he20, ← he21] at h2
  have hsum_zero : ∀ a b : ℝ, a • e₁ + b • e₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    let g : {x : Fin 3 // x ≠ 0} → ℝ := fun x ↦ if x.1 = 1 then a else b
    have hg : ∑ x : {x : Fin 3 // x ≠ 0}, g x • (T.points x -ᵥ T.points 0) = 0 := by
      have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [hfin, Finset.sum_insert (by decide), Finset.sum_singleton]
      simpa [g, e₁, e₂, vsub_eq_sub] using hab
    exact ⟨by simpa [g] using hli g hg ⟨1, by decide⟩,
      by simpa [g] using hli g hg ⟨2, by decide⟩⟩
  have hdet : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0 := by
    intro h0
    obtain ⟨hg1, hg2⟩ := hsum_zero (e₂ 1) (-e₁ 1) (plane_ext
      (by simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
          linear_combination h0)
      (by simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring))
    have hg2' : e₁ 1 = 0 := neg_eq_zero.mp hg2
    obtain ⟨hg1', _⟩ := hsum_zero (e₂ 0) (-e₁ 0) (plane_ext
      (by simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring)
      (by simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hg1, hg2',
            mul_zero, add_zero]))
    exact vertices_ne T (by decide : (2 : Fin 3) ≠ 0) (sub_eq_zero.mp (plane_ext hg1' hg1))
  have hw0 : w 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination e₂ 1 * h1 - e₁ 1 * h2 :
      w 0 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) = 0)).resolve_right hdet
  have hw1 : w 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination e₁ 0 * h2 - e₂ 0 * h1 :
      w 1 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) = 0)).resolve_right hdet
  have h0 := hw 0
  simp only [dotProduct, Fin.sum_univ_two, hw0, hw1, zero_mul, add_zero] at h0
  norm_num at h0

/-- The three vertices of the polar triangle are affinely independent whenever `D.center` lies off
all three sidelines of `T`. -/
theorem polarTrianglePoints_affineIndependent {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hC : ∀ i : Fin 3, D.center ∉ sideline T i) :
    AffineIndependent ℝ (polarTrianglePoints D T) := by
  let P := polarTrianglePoints D T
  let x : Fin 3 → Fin 2 → ℝ := fun i ↦ WithLp.ofLp (T.points i - D.center)
  let p : Fin 3 → Fin 2 → ℝ := fun i ↦ WithLp.ofLp (P i - D.center)
  have hmem : ∀ {i j : Fin 3}, j ≠ i → dotProduct (p j) (D.quadForm.mulVec (x i)) = 1 :=
    fun {i j} hji ↦ (CentralConic.mem_polarLine_iff D (T.points i) (P j)).mp
      (polarTrianglePoints_mem_polarLine hC hji.symm)
  have hdiag : ∀ i : Fin 3, dotProduct (p i) (D.quadForm.mulVec (x i)) ≠ 1 := by
    intro i heq
    refine not_all_dotProduct_eq_one T D.center (D.quadForm.mulVec (p i)) fun k ↦ ?_
    change dotProduct (D.quadForm.mulVec (p i)) (x k) = 1
    rw [quadForm_mulVec_symm D (p i) (x k)]
    rcases eq_or_ne i k with rfl | hik
    · exact heq
    · exact hmem hik
  rw [affineIndependent_iff_linearIndependent_vsub ℝ P 0, Fintype.linearIndependent_iff]
  intro g hg
  have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [hfin, Finset.sum_insert (by decide), Finset.sum_singleton] at hg
  set c₁ := g ⟨1, by decide⟩
  set c₂ := g ⟨2, by decide⟩
  set c₀ := -(c₁ + c₂)
  have hcomb : c₀ • p 0 + c₁ • p 1 + c₂ • p 2 = 0 := by
    ext m
    have hm := congr_arg (fun v : Plane ↦ v m) hg
    simp only [vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.sub_apply,
      smul_eq_mul] at hm
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, p, PiLp.sub_apply]
    dsimp only [c₀, c₁, c₂]
    linarith
  have hdot (i : Fin 3) :
      c₀ * dotProduct (p 0) (D.quadForm.mulVec (x i)) +
        c₁ * dotProduct (p 1) (D.quadForm.mulVec (x i)) +
        c₂ * dotProduct (p 2) (D.quadForm.mulVec (x i)) = 0 := by
    have h0 := congr_arg (fun v : Fin 2 → ℝ ↦ dotProduct v (D.quadForm.mulVec (x i))) hcomb
    simpa only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] using h0
  have hc₀ : c₀ = 0 := by
    have hd := hdot 0
    rw [hmem (by decide : (1 : Fin 3) ≠ 0), hmem (by decide : (2 : Fin 3) ≠ 0)] at hd
    have hmul : c₀ * (dotProduct (p 0) (D.quadForm.mulVec (x 0)) - 1) = 0 := by
      dsimp [c₀] at hd ⊢; linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hdiag 0))
  have hc₁ : c₁ = 0 := by
    have hd := hdot 1
    rw [hmem (by decide : (0 : Fin 3) ≠ 1), hmem (by decide : (2 : Fin 3) ≠ 1)] at hd
    have hmul : c₁ * (dotProduct (p 1) (D.quadForm.mulVec (x 1)) - 1) = 0 := by
      dsimp [c₀] at hd; linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hdiag 1))
  have hc₂ : c₂ = 0 := by
    have hd := hdot 2
    rw [hmem (by decide : (0 : Fin 3) ≠ 2), hmem (by decide : (1 : Fin 3) ≠ 2)] at hd
    have hmul : c₂ * (dotProduct (p 2) (D.quadForm.mulVec (x 2)) - 1) = 0 := by
      dsimp [c₀] at hd; linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hdiag 2))
  exact subtype_ne_zero_eq_zero g hc₁ hc₂

/-- The polar triangle of `T` with respect to central conic `D`. -/
noncomputable def polarTriangle {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hC : ∀ i : Fin 3, D.center ∉ sideline T i) : Affine.Triangle ℝ Plane :=
  ⟨polarTrianglePoints D T, polarTrianglePoints_affineIndependent hC⟩

@[simp]
theorem polarTriangle_points {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hC : ∀ i : Fin 3, D.center ∉ sideline T i) (i : Fin 3) :
    (polarTriangle hC).points i = polarTrianglePoints D T i := by rfl

/-- Each sideline of `polarTriangle hC` coincides with the polar line of the corresponding
vertex of `T` with respect to `D`. -/
theorem polarTriangle_sideline_eq_polarLine {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hC : ∀ i : Fin 3, D.center ∉ sideline T i) (i : Fin 3) :
    sideline (polarTriangle hC) i = D.polarLine (T.points i) := by
  set P := polarTriangle hC
  set p := P.points (cycJ i)
  set q := P.points (cycK i)
  have hp_mem : p ∈ D.polarLine (T.points i) :=
    polarTrianglePoints_mem_polarLine hC (cycJ_ne_self i).symm
  have hq_mem : q ∈ D.polarLine (T.points i) :=
    polarTrianglePoints_mem_polarLine hC (cycK_ne_self i).symm
  rw [sideline_eq_cycJK]
  refine le_antisymm (affineSpan_le.mpr ?_) fun x hx ↦ ?_
  · rintro y (rfl | rfl)
    · exact hp_mem
    · exact hq_mem
  · rw [CentralConic.mem_polarLine_iff] at hp_mem hq_mem hx
    set w := D.quadForm.mulVec (WithLp.ofLp (T.points i - D.center))
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      rw [hw0, dotProduct_zero] at hp_mem
      norm_num at hp_mem
    have hqp : dotProduct w (WithLp.ofLp (q - p)) = 0 := by
      have hsub : WithLp.ofLp (q - p) =
          WithLp.ofLp (q - D.center) - WithLp.ofLp (p - D.center) := by ext m; simp
      rw [dotProduct_comm, hsub, sub_dotProduct, hq_mem, hp_mem, sub_self]
    have hxp : dotProduct w (WithLp.ofLp (x - p)) = 0 := by
      have hsub : WithLp.ofLp (x - p) =
          WithLp.ofLp (x - D.center) - WithLp.ofLp (p - D.center) := by ext m; simp
      rw [dotProduct_comm, hsub, sub_dotProduct, hx, hp_mem, sub_self]
    simp only [dotProduct, Fin.sum_univ_two, PiLp.sub_apply] at hqp hxp
    refine mem_line_of_det_eq_zero (vertices_ne P (cycJ_ne_cycK i)) ?_
    by_cases hw0 : w 0 = 0
    · have hw1 : w 1 ≠ 0 := fun hw1 ↦ hw_ne (funext fun m ↦ by fin_cases m <;> assumption)
      exact (mul_eq_zero.mp (by
        linear_combination (x 0 - p 0) * hqp - (q 0 - p 0) * hxp :
        w 1 * ((x 0 - p 0) * (q 1 - p 1) - (x 1 - p 1) * (q 0 - p 0)) = 0)).resolve_left hw1
    · exact (mul_eq_zero.mp (by
        linear_combination (q 1 - p 1) * hxp - (x 1 - p 1) * hqp :
        w 0 * ((x 0 - p 0) * (q 1 - p 1) - (x 1 - p 1) * (q 0 - p 0)) = 0)).resolve_left hw0

private lemma conicAt_quadForm (C₀ : Plane) {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    (CentralConic.conicAt C₀ α β hα hβ).quadForm = Matrix.of ![![α⁻¹, 0], ![0, β⁻¹]] := by
  have hB : (CentralConic.conicAt C₀ α β hα hβ).invQuadForm⁻¹ =
      (CentralConic.conicAt C₀ α β hα hβ).quadForm := by
    rw [CentralConic.invQuadForm_def, Matrix.nonsing_inv_nonsing_inv]
    exact isUnit_iff_ne_zero.mpr (CentralConic.conicAt C₀ α β hα hβ).det_ne_zero
  rw [← hB, CentralConic.conicAt_invQuadForm C₀ hα hβ, Matrix.inv_def, Ring.inverse_eq_inv']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two, Matrix.adjugate_fin_two] <;> field_simp [hα.ne', hβ]

/-- For every oblique triangle `T`, `T.circumcenter` lies strictly off all three sidelines. -/
theorem circumcenter_not_mem_sideline_of_oblique {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) : T.circumcenter ∉ sideline T i := by
  intro hmem
  rw [sideline_eq_cycJK, mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  obtain ⟨t, ht⟩ := hmem
  set O := T.circumcenter
  set R := T.circumradius
  set u := T.points (cycJ i) - O
  set v := T.points (cycK i) - O
  set w := T.points i - O
  have huv_rel : (t - 1) • u = t • v := by
    rw [AffineMap.lineMap_apply_module] at ht
    ext m
    have hm := congr_arg (fun p : Plane ↦ p m) ht
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, u, v] at hm ⊢
    linarith
  have ht_half : t = 1 / 2 := by
    have hnorm := congr_arg (fun x : Plane ↦ ⟪x, x⟫) huv_rel
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial] at hnorm
    rw [inner_vertex_sub_circumcenter_self T (cycJ i),
      inner_vertex_sub_circumcenter_self T (cycK i)] at hnorm
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 (circumradius_pos T).ne'
    have hsq : (t - 1) ^ 2 = t ^ 2 := mul_right_cancel₀ hR2 (by linear_combination hnorm)
    linarith
  have hv_neg : v = -u := by
    rw [ht_half] at huv_rel
    ext m
    have hm := congr_arg (fun p : Plane ↦ p m) huv_rel
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hm ⊢
    linarith
  have hinner : ⟪T.points (cycJ i) - T.points i, T.points (cycK i) - T.points i⟫ = 0 := by
    have h1 : T.points (cycJ i) - T.points i = u - w := by dsimp [u, w]; abel
    have h2 : T.points (cycK i) - T.points i = -(u + w) := by
      rw [show T.points (cycK i) - T.points i = v - w by dsimp [v, w]; abel, hv_neg]; abel
    rw [h1, h2, inner_neg_right, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_comm w u, inner_vertex_sub_circumcenter_self T (cycJ i),
      inner_vertex_sub_circumcenter_self T i]
    ring
  have hcos : Real.cos (interiorAngle T i) = 0 := by
    have hci := cos_interiorAngle_eq_inner T i
    fin_cases i <;> rw [hci] <;> simp only [cycJ, cycK] at hinner <;> simp only [hinner, zero_div]
  exact (isObliqueTriangle_iff T).mp hob i
    ((cos_eq_zero_iff_eq_pi_div_two (interiorAngle_pos T i) (interiorAngle_lt_pi T i)).mp hcos)

private lemma tangentialPoints_eq_cycJK (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    let O := T.circumcenter
    let R := T.circumradius
    let u := T.points (cycJ i) - O
    let v := T.points (cycK i) - O
    let d := u 0 * v 1 - u 1 * v 0
    tangentialPoints T i = O + pt (R ^ 2 * (v 1 - u 1) / d) (R ^ 2 * (u 0 - v 0) / d) := by
  rw [tangentialPoints_def]
  fin_cases i <;> rfl

private lemma inv_sq_cramer_ratio {r x y z w p q : ℝ} (hr : r ≠ 0) :
    (r * p - r * q) / ((r * x) * (r * y) - (r * z) * (r * w)) =
      r⁻¹ * (p - q) / (x * y - z * w) := by
  have hnum : r * p - r * q = r * (p - q) := by ring
  have hden : (r * x) * (r * y) - (r * z) * (r * w) = r * (r * (x * y - z * w)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hr, div_mul_eq_div_div_swap, div_eq_mul_inv _ r,
    mul_comm _ r⁻¹, ← mul_div_assoc]

/-- The polar triangle of an oblique triangle `T` with respect to its circumcircle coincides with
its tangential triangle `tangentialTriangle hob`. -/
theorem polarTriangle_eq_tangentialTriangle_of_circumsphere
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} (hob : IsObliqueTriangle T)
    (hD : D = CentralConic.conicAt T.circumcenter (T.circumradius ^ 2) (T.circumradius ^ 2)
      (sq_pos_of_pos (circumradius_pos T)) (pow_ne_zero 2 (circumradius_pos T).ne'))
    (hC : ∀ i : Fin 3, D.center ∉ sideline T i := fun i ↦ by
      rw [hD, CentralConic.conicAt_center]
      exact circumcenter_not_mem_sideline_of_oblique hob i) :
    polarTriangle hC = tangentialTriangle hob := by
  subst hD
  apply Affine.Simplex.ext
  intro i
  rw [polarTriangle_points, tangentialTriangle_points, polarTrianglePoints_eq_cycJK,
    tangentialPoints_eq_cycJK]
  set R := T.circumradius
  have hR2 : (R ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (circumradius_pos T).ne')
  have hq := conicAt_quadForm T.circumcenter (sq_pos_of_pos (circumradius_pos T))
    (pow_ne_zero 2 (circumradius_pos T).ne')
  rw [CentralConic.conicAt_center, hq]
  set u' := T.points (cycJ i) - T.circumcenter
  set v' := T.points (cycK i) - T.circumcenter
  have hmv0 (x : Plane) :
      (Matrix.of ![![(R ^ 2)⁻¹, 0], ![0, (R ^ 2)⁻¹]]).mulVec (WithLp.ofLp x) 0 =
        (R ^ 2)⁻¹ * x 0 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hmv1 (x : Plane) :
      (Matrix.of ![![(R ^ 2)⁻¹, 0], ![0, (R ^ 2)⁻¹]]).mulVec (WithLp.ofLp x) 1 =
        (R ^ 2)⁻¹ * x 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  rw [hmv0 u', hmv1 u', hmv0 v', hmv1 v']
  congr 1
  apply plane_ext <;> simp only [pt_apply_zero, pt_apply_one]
  · rw [inv_sq_cramer_ratio hR2, inv_inv]
  · rw [inv_sq_cramer_ratio hR2, inv_inv]

end PolarTriangle

/-! ### Standard-Conic Witness Helpers -/

section WitnessHelpers

private lemma standardConic_invariants {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) (hβα : β ≤ α) :
    let D := CentralConic.standardConic α β hα hβ
    D.alpha = α ∧ D.beta = β ∧ D.semiMajor = Real.sqrt α ∧
      D.semiMinor = Real.sqrt |β| ∧ D.linearEccentricity = Real.sqrt (α - β) ∧
      D.quadForm = Matrix.of ![![α⁻¹, 0], ![0, β⁻¹]] := by
  intro D
  have hEq := standardConic_eq_conicAt hα hβ
  have hαD : D.alpha = α := by dsimp [D]; rw [hEq, CentralConic.conicAt_alpha 0 hα hβ hβα]
  have hβD : D.beta = β := by dsimp [D]; rw [hEq, CentralConic.conicAt_beta 0 hα hβ hβα]
  refine ⟨hαD, hβD, ?_, ?_, ?_, ?_⟩
  · rw [D.semiMajor_def, hαD]
  · rw [D.semiMinor_def, hβD]
  · rw [D.linearEccentricity_def, hαD, hβD]
  · dsimp [D]; rw [hEq, conicAt_quadForm 0 hα hβ]

private lemma standardConic_mem_exteriorRegion_iff {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    (hβα : β ≤ α) (p : Plane) :
    p ∈ (CentralConic.standardConic α β hα hβ).exteriorRegion ↔
      0 < β * (p 0 ^ 2 / α + p 1 ^ 2 / β - 1) := by
  obtain ⟨_, hβD, _, _, _, hqD⟩ := standardConic_invariants hα hβ hβα
  rw [CentralConic.mem_exteriorRegion_iff, hβD, CentralConic.standardConic_center, sub_zero,
    quadEval2_apply, hqD]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hid :
      p 0 * (α⁻¹ * p 0 + 0 * p 1) + p 1 * (0 * p 0 + β⁻¹ * p 1) =
        p 0 ^ 2 / α + p 1 ^ 2 / β := by
    ring
  rw [hid]

private lemma mem_sphere_pt_iff (c : Plane) {R : ℝ} (hR : 0 < R) (x y : ℝ) :
    pt x y ∈ ({ center := c, radius := R } : EuclideanGeometry.Sphere Plane) ↔
      (x - c 0) ^ 2 + (y - c 1) ^ 2 = R ^ 2 := by
  rw [EuclideanGeometry.mem_sphere, ← sq_eq_sq₀ dist_nonneg hR.le, dist_sq_plane_eq,
    pt_apply_zero, pt_apply_one]

private lemma standardConic_isThreePonceletPair {α β c x₀ R : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    (hβα : β ≤ α) (hR : 0 < R) (hc : c ^ 2 = α - β)
    (hce : (R ^ 2 - (x₀ - c) ^ 2) * (R ^ 2 - (x₀ + c) ^ 2) = 4 * β * R ^ 2)
    {q : Plane}
    (hqS : q ∈ ({ center := pt x₀ 0, radius := R } : EuclideanGeometry.Sphere Plane))
    (hqE : 0 < β * (q 0 ^ 2 / α + q 1 ^ 2 / β - 1)) :
    IsThreePonceletPair { center := pt x₀ 0, radius := R }
      (CentralConic.standardConic α β hα hβ) := by
  let D := CentralConic.standardConic α β hα hβ
  let S : EuclideanGeometry.Sphere Plane := { center := pt x₀ 0, radius := R }
  obtain ⟨_, hβD, _, _, _, _⟩ := standardConic_invariants hα hβ hβα
  have hF : D.IsFocus (pt c 0) := tangential_standardConic_isFocus hα hβ hc
  refine (poncelet_chapple_euler_iff (D := D) (S := S) hR hF).mpr ⟨?_, q, hqS, ?_⟩
  · have hd1 : dist S.center (pt c 0) ^ 2 = (x₀ - c) ^ 2 := by
      rw [dist_sq_plane_eq]; simp [S]
    have hd2 : dist S.center (Equiv.pointReflection D.center (pt c 0)) ^ 2 = (x₀ + c) ^ 2 := by
      rw [CentralConic.standardConic_center, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add,
        dist_sq_plane_eq]
      simp only [S, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, pt_apply_zero, pt_apply_one]
      ring
    have hsign : 4 * D.conicSign * D.semiMinor ^ 2 * S.radius ^ 2 = 4 * β * R ^ 2 := by
      rw [mul_assoc 4, D.conicSign_mul_semiMinor_sq, hβD]
    change (S.radius ^ 2 - dist S.center (pt c 0) ^ 2) *
      (S.radius ^ 2 - dist S.center (Equiv.pointReflection D.center (pt c 0)) ^ 2) = _
    rw [hd1, hd2, hsign]
    exact hce
  · exact (standardConic_mem_exteriorRegion_iff hα hβ hβα q).mpr hqE

private lemma not_exists_poncelet_vertex_of_not_mem_exteriorRegion
    {S : EuclideanGeometry.Sphere Plane} {D : CentralConic} {p : Plane}
    (hpE : p ∉ D.exteriorRegion) :
    ¬ ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.points 0 = p := by
  rintro ⟨T, hT, rfl⟩
  exact hpE (poncelet_vertex_mem_exteriorRegion_and_not_pedalCurve hT 0).1

private lemma acute_center_witness_triple :
    let D := CentralConic.standardConic (25 / 16) (9 / 16) (by norm_num) (by norm_num)
    let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := 2 }
    ∃ (T₀ : Affine.Triangle ℝ Plane) (_ha₀ : IsAcuteTriangle T₀),
      IsInPonceletFamily S D T₀ ∧ S.center = D.center ∧
      0 < D.linearEccentricity ∧ D.semiMinor < D.semiMajor := by
  let D := CentralConic.standardConic (25 / 16) (9 / 16) (by norm_num) (by norm_num)
  let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := 2 }
  obtain ⟨_, hβD, haD, hbD, hcD, _⟩ :=
    standardConic_invariants (α := 25 / 16) (β := 9 / 16) (by norm_num) (by norm_num) (by norm_num)
  have hEll : D.IsEllipse := (D.isEllipse_iff).mpr (by rw [hβD]; norm_num)
  have ha_val : D.semiMajor = 5 / 4 := by
    rw [haD, show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb_val : D.semiMinor = 3 / 4 := by
    rw [hbD, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16),
      show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc_pos : 0 < D.linearEccentricity := by rw [hcD]; exact Real.sqrt_pos.mpr (by norm_num)
  have hba : D.semiMinor < D.semiMajor := by rw [ha_val, hb_val]; norm_num
  have hOD : S.center = D.center := (CentralConic.standardConic_center _ _ _ _).symm
  have hR_eq : S.radius = D.semiMajor + D.semiMinor := by
    change (2 : ℝ) = _; rw [ha_val, hb_val]; norm_num
  have hpS : pt 2 0 ∈ S :=
    (mem_sphere_pt_iff 0 (by norm_num : (0 : ℝ) < 2) 2 0).mpr (by simp)
  obtain ⟨T₀, hT₀, ha₀, _⟩ := converse_acute_of_center_radius_add hEll hOD hR_eq (pt 2 0) hpS
  exact ⟨T₀, ha₀, hT₀, hOD, hc_pos, hba⟩

private lemma obtuse_center_witness_pair :
    let D := CentralConic.standardConic (169 / 64) (25 / 64) (by norm_num) (by norm_num)
    let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := 1 }
    D.IsEllipse ∧ S.center = D.center ∧ D.linearEccentricity = 3 / 2 ∧
      D.semiMinor < D.semiMajor ∧ IsThreePonceletPair S D ∧
      pt 1 0 ∈ S ∧ pt 1 0 ∉ D.exteriorRegion := by
  let D := CentralConic.standardConic (169 / 64) (25 / 64) (by norm_num) (by norm_num)
  let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := 1 }
  obtain ⟨_, hβD, haD, hbD, hcD, _⟩ := standardConic_invariants
    (α := 169 / 64) (β := 25 / 64) (by norm_num) (by norm_num) (by norm_num)
  have hEll : D.IsEllipse := (D.isEllipse_iff).mpr (by rw [hβD]; norm_num)
  have hOD : S.center = D.center := (CentralConic.standardConic_center _ _ _ _).symm
  have hc_val : D.linearEccentricity = 3 / 2 := by
    rw [hcD, show (169 / 64 - 25 / 64 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha_val : D.semiMajor = 13 / 8 := by
    rw [haD, show (169 / 64 : ℝ) = (13 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb_val : D.semiMinor = 5 / 8 := by
    rw [hbD, abs_of_pos (by norm_num : (0 : ℝ) < 25 / 64),
      show (25 / 64 : ℝ) = (5 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hba : D.semiMinor < D.semiMajor := by rw [ha_val, hb_val]; norm_num
  have hS0 : S = { center := pt 0 0, radius := 1 } := by simp [S]
  have hqS : pt 0 1 ∈ S := (mem_sphere_pt_iff 0 (by norm_num : (0 : ℝ) < 1) 0 1).mpr (by simp)
  have hPair : IsThreePonceletPair S D := by
    rw [hS0]
    exact standardConic_isThreePonceletPair (α := 169 / 64) (β := 25 / 64) (c := 3 / 2) (x₀ := 0)
      (R := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [hS0] using hqS) (by simp; norm_num)
  have hpS : pt 1 0 ∈ S := (mem_sphere_pt_iff 0 (by norm_num : (0 : ℝ) < 1) 1 0).mpr (by simp)
  have hpE : pt 1 0 ∉ D.exteriorRegion := by
    rw [standardConic_mem_exteriorRegion_iff (by norm_num) (by norm_num) (by norm_num)]
    simp
    norm_num
  exact ⟨hEll, hOD, hc_val, hba, hPair, hpS, hpE⟩

private lemma hyperbola_focus_witness_pair :
    let D := CentralConic.standardConic (9 / 16) (-7 / 16) (by norm_num) (by norm_num)
    let S : EuclideanGeometry.Sphere Plane := { center := pt 1 0, radius := 3 / 2 }
    D.IsHyperbola ∧ D.IsFocus S.center ∧ 0 < D.linearEccentricity ∧
      IsThreePonceletPair S D ∧ pt (5 / 2) 0 ∈ S ∧ pt (5 / 2) 0 ∉ D.exteriorRegion := by
  let D := CentralConic.standardConic (9 / 16) (-7 / 16) (by norm_num) (by norm_num)
  let S : EuclideanGeometry.Sphere Plane := { center := pt 1 0, radius := 3 / 2 }
  obtain ⟨_, hβD, _, _, hcD, _⟩ := standardConic_invariants
    (α := 9 / 16) (β := -7 / 16) (by norm_num) (by norm_num) (by norm_num)
  have hHyp : D.IsHyperbola := (D.isHyperbola_iff).mpr (by rw [hβD]; norm_num)
  have hF : D.IsFocus S.center := tangential_standardConic_isFocus _ _ (by norm_num)
  have hc_pos : 0 < D.linearEccentricity := by rw [hcD]; exact Real.sqrt_pos.mpr (by norm_num)
  have hqS : pt (-1 / 2) 0 ∈ S :=
    (mem_sphere_pt_iff (pt 1 0) (by norm_num : (0 : ℝ) < 3 / 2) (-1 / 2) 0).mpr
      (by simp; norm_num)
  have hPair : IsThreePonceletPair S D :=
    standardConic_isThreePonceletPair (α := 9 / 16) (β := -7 / 16) (c := 1) (x₀ := 1)
      (R := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hqS (by simp; norm_num)
  have hpS : pt (5 / 2) 0 ∈ S :=
    (mem_sphere_pt_iff (pt 1 0) (by norm_num : (0 : ℝ) < 3 / 2) (5 / 2) 0).mpr
      (by simp; norm_num)
  have hpE : pt (5 / 2) 0 ∉ D.exteriorRegion := by
    rw [standardConic_mem_exteriorRegion_iff (by norm_num) (by norm_num) (by norm_num)]
    simp
    norm_num
  exact ⟨hHyp, hF, hc_pos, hPair, hpS, hpE⟩

end WitnessHelpers

/-! ### Concrete Disproof Witnesses & Standing-Hypothesis Non-Vacuity -/

section CounterexamplesAndWitnesses

/-- Disproof of the un-repaired converse of Theorem `thm:1.1`:
for `S = { center := 0, radius := 1 }` and `D = standardConic 25 16`, `D` is an ellipse and the
Chapple--Euler identity `(R^2 - d_+^2)(R^2 - d_-^2) = 4 ε b^2 R^2` holds for both foci, yet
`S ⊆ (D.exteriorRegion)ᶜ` and `¬ IsThreePonceletPair S D`. -/
theorem thm_1_1_converse_counterexample :
    ∃ (S : EuclideanGeometry.Sphere Plane) (D : CentralConic),
      0 < S.radius ∧ D.IsEllipse ∧ 0 < D.linearEccentricity ∧
      (∀ F : Plane, D.IsFocus F →
        (S.radius ^ 2 - dist S.center F ^ 2) *
            (S.radius ^ 2 - dist S.center (Equiv.pointReflection D.center F) ^ 2) =
          4 * D.conicSign * D.semiMinor ^ 2 * S.radius ^ 2) ∧
      (∀ p ∈ S, p ∉ D.exteriorRegion) ∧
      ¬ IsThreePonceletPair S D := by
  let D := CentralConic.standardConic 25 16 (by norm_num) (by norm_num)
  let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := 1 }
  obtain ⟨hαD, hβD, _, hbD, hcD, _⟩ :=
    standardConic_invariants (α := 25) (β := 16) (by norm_num) (by norm_num) (by norm_num)
  have hEll : D.IsEllipse := (D.isEllipse_iff).mpr (by rw [hβD]; norm_num)
  have hc_pos : 0 < D.linearEccentricity := by rw [hcD]; exact Real.sqrt_pos.mpr (by norm_num)
  have hce : ∀ F : Plane, D.IsFocus F →
      (S.radius ^ 2 - dist S.center F ^ 2) *
          (S.radius ^ 2 - dist S.center (Equiv.pointReflection D.center F) ^ 2) =
        4 * D.conicSign * D.semiMinor ^ 2 * S.radius ^ 2 := by
    intro F hF
    have hd1 : dist S.center F = D.linearEccentricity := by
      change dist (0 : Plane) F = _
      rw [← CentralConic.standardConic_center 25 16 (by norm_num) (by norm_num),
        dist_comm, D.dist_focus_center hF]
    have hd2 : dist S.center (Equiv.pointReflection D.center F) = D.linearEccentricity := by
      change dist (0 : Plane) _ = _
      rw [← CentralConic.standardConic_center 25 16 (by norm_num) (by norm_num), dist_comm,
        D.dist_focus_center (CentralConic.isFocus_pointReflection_center hF)]
    rw [hd1, hd2, D.linearEccentricity_sq, hαD, hβD, D.conicSign_of_isEllipse hEll, hbD,
      abs_of_pos (by norm_num : (0 : ℝ) < 16), Real.sq_sqrt (by norm_num)]
    norm_num
  have hout : ∀ p ∈ S, p ∉ D.exteriorRegion := by
    intro p hpS
    rw [EuclideanGeometry.mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1),
      dist_sq_plane_eq] at hpS
    simp only [S, PiLp.zero_apply, sub_zero, one_pow] at hpS
    rw [standardConic_mem_exteriorRegion_iff (by norm_num) (by norm_num) (by norm_num)]
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  refine ⟨S, D, by norm_num, hEll, hc_pos, hce, hout, fun hPair ↦ ?_⟩
  obtain ⟨F, hF⟩ := D.exists_focus
  obtain ⟨_, p, hpS, hpE⟩ :=
    (poncelet_chapple_euler_iff (by norm_num : (0 : ℝ) < S.radius) hF).mp hPair
  exact hout p hpS hpE

private lemma not_exists_poncelet_vertex_of_mem_pedalCurve
    {S : EuclideanGeometry.Sphere Plane} {D : CentralConic} {p : Plane}
    (hpP : p ∈ D.pedalCurve S.center) :
    ¬ ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.points 0 = p := by
  rintro ⟨T, hT, rfl⟩
  exact (poncelet_triangle_vertex_properties hT 0).2 hpP

/-- Disproof of the un-repaired vertex-completion claim in Proposition `prop:2.3`(b): in the obtuse
center-coincident pair `(S, D)` with `R = 1` and `c = 3 / 2` (`α = 169 / 64`, `β = 25 / 64`),
`IsThreePonceletPair S D` holds and the exterior pedal point `p = pt (√(13/48)) (√(35/48))`
satisfies `p ∈ S ∩ D.exteriorRegion ∩ D.pedalCurve S.center`, yet `p` is not a vertex of any
triangle in `P(S, D)`. -/
theorem prop_2_3_b_exterior_pedal_counterexample :
    ∃ (S : EuclideanGeometry.Sphere Plane) (D : CentralConic) (p : Plane),
      0 < S.radius ∧ D.IsEllipse ∧ S.center = D.center ∧
      S.radius < D.linearEccentricity ∧
      IsThreePonceletPair S D ∧
      p ∈ S ∧ p ∈ D.exteriorRegion ∧ p ∈ D.pedalCurve S.center ∧
      ¬ ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.points 0 = p := by
  obtain ⟨hEll, hOD, hc_val, _, hPair, _, _⟩ := obtuse_center_witness_pair
  let D := CentralConic.standardConic (169 / 64) (25 / 64) (by norm_num) (by norm_num)
  let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := 1 }
  have hped_eq := pedal_inter_circumsphere_center_coords (R := 1) (c := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  set x₀ : ℝ :=
    Real.sqrt ((1 ^ 2 + (3 / 2) ^ 2) * (3 * 1 ^ 2 - (3 / 2) ^ 2)) / (2 * (3 / 2))
  set y₀ : ℝ :=
    Real.sqrt (-(1 - 3 / 2) * (1 + 3 / 2) * (3 * 1 ^ 2 + (3 / 2) ^ 2)) / (2 * (3 / 2))
  have hx0_sq : x₀ ^ 2 = 13 / 48 := by
    dsimp [x₀]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hy0_sq : y₀ ^ 2 = 35 / 48 := by
    dsimp [y₀]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hmem_ped_std : pt x₀ y₀ ∈
      (({ center := (0 : Plane), radius := 1 } : EuclideanGeometry.Sphere Plane) : Set Plane) ∩
        (CentralConic.standardConic ((1 ^ 2 + (3 / 2) ^ 2) ^ 2 / (4 * 1 ^ 2))
          ((1 ^ 2 - (3 / 2) ^ 2) ^ 2 / (4 * 1 ^ 2)) (by positivity)
          (by norm_num)).pedalCurve 0 := by
    rw [hped_eq]
    simp
  have hD_eq :
      CentralConic.standardConic ((1 ^ 2 + (3 / 2) ^ 2) ^ 2 / (4 * 1 ^ 2))
        ((1 ^ 2 - (3 / 2) ^ 2) ^ 2 / (4 * 1 ^ 2)) (by positivity) (by norm_num) = D := by
    apply CentralConic.ext_locus
    ext q
    rw [CentralConic.mem_standardConic_locus_iff, CentralConic.mem_standardConic_locus_iff]
    norm_num
  have hpS : pt x₀ y₀ ∈ S := hmem_ped_std.1
  have hpP : pt x₀ y₀ ∈ D.pedalCurve S.center := by
    change pt x₀ y₀ ∈ D.pedalCurve (0 : Plane)
    rw [← hD_eq]
    exact hmem_ped_std.2
  have hpE : pt x₀ y₀ ∈ D.exteriorRegion := by
    rw [standardConic_mem_exteriorRegion_iff (by norm_num) (by norm_num) (by norm_num)]
    simp only [pt_apply_zero, pt_apply_one, hx0_sq, hy0_sq]
    norm_num
  refine ⟨S, D, pt x₀ y₀, by norm_num, hEll, hOD, ?_, hPair, hpS, hpE, hpP,
    not_exists_poncelet_vertex_of_mem_pedalCurve hpP⟩
  rw [hc_val]; norm_num

/-- Disproof of the un-repaired vertex-completion claim in Proposition `prop:2.4`(b): for the
hyperbola focus-coincident pair `(S, D)` with `R = 3 / 2` and `c = 1` (`α = 9 / 16`,
`β = -7 / 16`), `IsThreePonceletPair S D` holds and the exterior pedal point
`p = pt (-11 / 32) (√455 / 32)` satisfies `p ∈ S ∩ D.exteriorRegion ∩ D.pedalCurve S.center`, yet
`p` is not a vertex of any triangle in `P(S, D)`. -/
theorem prop_2_4_b_exterior_pedal_counterexample :
    ∃ (S : EuclideanGeometry.Sphere Plane) (D : CentralConic) (p : Plane),
      0 < S.radius ∧ D.IsHyperbola ∧ D.IsFocus S.center ∧
      0 < D.linearEccentricity ∧
      IsThreePonceletPair S D ∧
      p ∈ S ∧ p ∈ D.exteriorRegion ∧ p ∈ D.pedalCurve S.center ∧
      ¬ ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.points 0 = p := by
  obtain ⟨hHyp, hF, hc_pos, hPair, _, _⟩ := hyperbola_focus_witness_pair
  let D := CentralConic.standardConic (9 / 16) (-7 / 16) (by norm_num) (by norm_num)
  let S : EuclideanGeometry.Sphere Plane := { center := pt 1 0, radius := 3 / 2 }
  have hped_eq := (pedal_inter_circumsphere_focus_coords (R := 3 / 2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num)).2.1 (by norm_num)
  set x₀ : ℝ := -(3 * (3 / 2 : ℝ) ^ 2 - 4 * 1 ^ 2) / (8 * 1)
  set y₀ : ℝ := Real.sqrt (-((3 / 2 : ℝ) - 2 * 1) * (3 / 2 + 2 * 1) *
    (3 * (3 / 2) - 2 * 1) * (3 * (3 / 2) + 2 * 1)) / (8 * 1)
  have hx0_val : x₀ = -11 / 32 := by dsimp [x₀]; norm_num
  have hy0_sq : y₀ ^ 2 = 455 / 1024 := by
    dsimp [y₀]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hD_eq :
      CentralConic.standardConic ((3 / 2 : ℝ) ^ 2 / 4) ((3 / 2 : ℝ) ^ 2 / 4 - 1 ^ 2)
        (by positivity) (by norm_num) = D := by
    apply CentralConic.ext_locus
    ext q
    rw [CentralConic.mem_standardConic_locus_iff, CentralConic.mem_standardConic_locus_iff]
    norm_num
  have hmem_ped : pt x₀ y₀ ∈ (S : Set Plane) ∩ D.pedalCurve (pt 1 0) := by
    rw [← hD_eq, show S = { center := pt (1 : ℝ) 0, radius := 3 / 2 } from rfl, hped_eq]
    simp
  have hpS : pt x₀ y₀ ∈ S := hmem_ped.1
  have hpP : pt x₀ y₀ ∈ D.pedalCurve S.center := hmem_ped.2
  have hpE : pt x₀ y₀ ∈ D.exteriorRegion := by
    rw [standardConic_mem_exteriorRegion_iff (by norm_num) (by norm_num) (by norm_num)]
    simp only [pt_apply_zero, pt_apply_one, hx0_val, hy0_sq]
    norm_num
  exact ⟨S, D, pt x₀ y₀, by norm_num, hHyp, hF, hc_pos, hPair, hpS, hpE, hpP,
    not_exists_poncelet_vertex_of_mem_pedalCurve hpP⟩

/-- Concrete obtuse triangle `![pt (-1) 0, pt 1 0, pt 0 (1 / 2)]` refuting the un-repaired sign in
Corollary `cor:5.6`, where `T.volume / (orthicTriangle hob).volume > 0` while
`4 * T.circumradius ^ 2 / (T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2) < 0`. -/
theorem cor_5_6_obtuse_sign_counterexample :
    ∃ (T : Affine.Triangle ℝ Plane) (hob : IsObliqueTriangle T),
      T.points = ![pt (-1) 0, pt 1 0, pt 0 (1 / 2)] ∧
      IsObtuseTriangle T ∧
      T.volume / (orthicTriangle hob).volume ≠
        4 * T.circumradius ^ 2 / (T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2) := by
  have hdet :
      (pt 1 0 0 - pt (-1) 0 0) * (pt 0 (1 / 2) 1 - pt (-1) 0 1) -
        (pt 1 0 1 - pt (-1) 0 1) * (pt 0 (1 / 2) 0 - pt (-1) 0 0) ≠ 0 := by
    simp
  let T : Affine.Triangle ℝ Plane :=
    ⟨![pt (-1) 0, pt 1 0, pt 0 (1 / 2)], affineIndependent_of_det_ne_zero hdet⟩
  have hobt : IsObtuseTriangle T := by
    refine (isObtuseTriangle_iff T).mpr ⟨2, ?_⟩
    refine (cos_neg_iff_pi_div_two_lt (interiorAngle_pos T 2) (interiorAngle_lt_pi T 2)).mp ?_
    rw [cos_interiorAngle_eq_inner T 2]
    have hnum : ⟪T.points 0 - T.points 2, T.points 1 - T.points 2⟫ < 0 := by
      rw [inner_plane_eq]
      simp [T]
      norm_num
    have hden : 0 < dist (T.points 0) (T.points 2) * dist (T.points 1) (T.points 2) :=
      mul_pos (dist_pos.mpr (vertices_ne T (by decide))) (dist_pos.mpr (vertices_ne T (by decide)))
    exact div_neg_of_neg_of_pos hnum hden
  have hob : IsObliqueTriangle T :=
    (isObliqueTriangle_iff_not_isRightTriangle T).mpr fun hr ↦
      ((isObtuseTriangle_iff_dist_orthocenter T).mp hobt).ne'
        ((isRightTriangle_iff_dist_orthocenter T).mp hr)
  refine ⟨T, hob, rfl, hobt, ?_⟩
  have hlhs : 0 < T.volume / (orthicTriangle hob).volume :=
    div_pos (Affine.Simplex.volume_pos T) (Affine.Simplex.volume_pos (orthicTriangle hob))
  have hrhs :
      4 * T.circumradius ^ 2 / (T.circumradius ^ 2 -
        dist T.circumcenter T.orthocenter ^ 2) < 0 := by
    have hR := circumradius_pos T
    have hOH := (isObtuseTriangle_iff_dist_orthocenter T).mp hobt
    exact div_neg_of_pos_of_neg (by positivity)
      (by nlinarith [dist_nonneg (x := T.circumcenter) (y := T.orthocenter)])
  linarith

/-- Explicit witness instantiating `poncelet_orthic_inverse_fails_of_center` on
`D = standardConic (25 / 16) (9 / 16)` and `S = { center := 0, radius := 2 }`. -/
theorem poncelet_orthic_inverse_counterexample_exists :
    ∃ (S : EuclideanGeometry.Sphere Plane) (D : CentralConic)
      (T₀ : Affine.Triangle ℝ Plane) (ha₀ : IsAcuteTriangle T₀),
      IsInPonceletFamily S D T₀ ∧ S.center = D.center ∧ 0 < D.linearEccentricity ∧
      ∃ U : Affine.Triangle ℝ Plane,
        U.circumsphere = (orthicTriangle ha₀.isOblique).circumsphere ∧
        (∀ i : Fin 3, (orthicTriangle ha₀.isOblique).insphere.IsTangent (sideline U i)) ∧
        ∀ (T : Affine.Triangle ℝ Plane) (hob : IsObliqueTriangle T),
          IsInPonceletFamily S D T →
            Set.range (orthicTriangle hob).points ≠ Set.range U.points := by
  obtain ⟨T₀, ha₀, hT₀, hOD, hc_pos, _⟩ := acute_center_witness_triple
  exact ⟨{ center := 0, radius := 2 },
    CentralConic.standardConic (25 / 16) (9 / 16) (by norm_num) (by norm_num),
    T₀, ha₀, hT₀, hOD, hc_pos, poncelet_orthic_inverse_fails_of_center hT₀ ha₀ hOD hc_pos⟩

/-- Counterexample to the un-repaired obtuse converse of Proposition `prop:locus-orthic`: for
`D = standardConic (169 / 64) (25 / 64)` (`c = 3 / 2`) and `S = { center := 0, radius := 1 }`,
`IsThreePonceletPair S D` holds and `pt (R cos 0) (R sin 0) ∈ S`, yet neither
`pt (R cos 0) (R sin 0)` nor `pt (orthicLocusX R c 0) (orthicLocusY R c 0)` (= `pt (-13 / 8) 0`)
belongs to the Poncelet family or its orthic vertex locus. -/
theorem prop_locus_orthic_obtuse_counterexample :
    ∃ (S : EuclideanGeometry.Sphere Plane) (D : CentralConic) (θ : ℝ),
      0 < S.radius ∧ D.IsEllipse ∧ S.center = D.center ∧ S.center = 0 ∧
      (∃ (α β : ℝ) (hα : 0 < α) (hβ : β ≠ 0),
        β < α ∧ D = CentralConic.standardConic α β hα hβ) ∧
      S.radius < D.linearEccentricity ∧
      IsThreePonceletPair S D ∧
      0 ≤ θ ∧ θ < 2 * Real.pi ∧
      pt (S.radius * Real.cos θ) (S.radius * Real.sin θ) ∈ S ∧
      (¬ ∃ T : Affine.Triangle ℝ Plane,
        IsInPonceletFamily S D T ∧
        T.points 0 = pt (S.radius * Real.cos θ) (S.radius * Real.sin θ)) ∧
      ¬ ∃ (T : Affine.Triangle ℝ Plane) (i : Fin 3),
        IsInPonceletFamily S D T ∧
        T.altitudeFoot i =
          pt (orthicLocusX S.radius D.linearEccentricity θ)
            (orthicLocusY S.radius D.linearEccentricity θ) := by
  obtain ⟨hEll, hOD, hc_val, _, hPair, hpS, hpE⟩ := obtuse_center_witness_pair
  let D := CentralConic.standardConic (169 / 64) (25 / 64) (by norm_num) (by norm_num)
  let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := 1 }
  refine ⟨S, D, 0, by norm_num, hEll, hOD, rfl,
    ⟨169 / 64, 25 / 64, by norm_num, by norm_num, by norm_num, rfl⟩, ?_, hPair,
    le_rfl, mul_pos zero_lt_two Real.pi_pos, ?_, ?_, ?_⟩
  · rw [hc_val]; norm_num
  · simpa [S] using hpS
  · simpa [S] using not_exists_poncelet_vertex_of_not_mem_exteriorRegion hpE
  · rintro ⟨T, i, hT, hfoot⟩
    have hpS_i : dist (T.points i) 0 = 1 := by
      have hm := T.mem_circumsphere i
      rw [((isInPonceletFamily_iff S D T).mp hT).1] at hm
      simpa [S, EuclideanGeometry.mem_sphere] using hm
    have hsq_i : T.points i 0 ^ 2 + T.points i 1 ^ 2 = 1 := by
      have h := congr_arg (· ^ 2) hpS_i
      rw [dist_sq_plane_eq] at h
      simpa using h
    let θ' : ℝ := Complex.arg (toC (T.points i))
    have hnorm_c : ‖toC (T.points i)‖ = 1 := by
      simpa [Complex.norm_eq_sqrt_sq_add_sq, toC_re, toC_im, Real.sqrt_one] using
        congr_arg Real.sqrt hsq_i
    have hpt_i : T.points i = pt (1 * Real.cos θ') (1 * Real.sin θ') := by
      have hz := Complex.norm_mul_exp_arg_mul_I (toC (T.points i))
      rw [hnorm_c, Complex.ofReal_one, one_mul, Complex.exp_mul_I] at hz
      apply plane_ext
      · have hre := congr_arg Complex.re hz
        simpa [θ', Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
          Complex.I_re, Complex.I_im, toC_re] using hre.symm
      · have him := congr_arg Complex.im hz
        simpa [θ', Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
          Complex.I_re, Complex.I_im, toC_im] using him.symm
    have hfwd := poncelet_orthic_vertex_locus_forward (α := 169 / 64) (β := 25 / 64) (R := 1)
      (by norm_num) (by norm_num) (by norm_num) hT i θ' hpt_i
    rw [hfwd, show D.linearEccentricity = 3 / 2 from hc_val] at hfoot
    have hy_eq : orthicLocusY 1 (3 / 2) θ' = orthicLocusY 1 (3 / 2) 0 := by
      have h := congr_arg (fun q : Plane ↦ q 1) hfoot
      simpa [S, pt_apply_one] using h
    rw [orthicLocusY_def, orthicLocusY_def] at hy_eq
    have hy0 : orthicLocusY 1 (3 / 2) 0 = 0 := by
      rw [orthicLocusY_def]; simp
    have hcs2 : Real.cos θ' ^ 2 ≤ 1 := Real.cos_sq_le_one θ'
    have hden_pos :
        0 < 2 * (1 : ℝ) ^ 2 * ((1 ^ 2 + (3 / 2) ^ 2) ^ 2 - 4 * 1 ^ 2 * (3 / 2) ^ 2 *
          Real.cos θ' ^ 2) := by
      nlinarith
    have hnum_zero :
        -(1 * Real.sin θ' * ((1 : ℝ) ^ 2 - (3 / 2) ^ 2) *
          ((1 ^ 2 + (3 / 2) ^ 2) ^ 2 + 4 * 1 ^ 2 * (3 / 2) ^ 2 * Real.cos θ' ^ 2)) = 0 := by
      have h := (div_eq_zero_iff.mp (by rw [orthicLocusY_def] at hy0; rw [hy_eq,
        hy0])).resolve_right
        hden_pos.ne'
      exact h
    have hfac_pos :
        0 < (1 ^ 2 + (3 / 2 : ℝ) ^ 2) ^ 2 + 4 * 1 ^ 2 * (3 / 2) ^ 2 * Real.cos θ' ^ 2 := by
      positivity
    have hsin0 : Real.sin θ' = 0 := by
      have hprod : Real.sin θ' * ((1 : ℝ) ^ 2 - (3 / 2) ^ 2) *
          ((1 ^ 2 + (3 / 2) ^ 2) ^ 2 + 4 * 1 ^ 2 * (3 / 2) ^ 2 * Real.cos θ' ^ 2) = 0 := by
        linarith
      rcases mul_eq_zero.mp hprod with h12 | h3
      · rcases mul_eq_zero.mp h12 with hs | hc
        · exact hs
        · norm_num at hc
      · exact absurd h3 hfac_pos.ne'
    have hcos_sq : Real.cos θ' ^ 2 = 1 := by
      have htr := Real.cos_sq_add_sin_sq θ'
      rw [hsin0] at htr
      linarith
    have hmemE : T.points i ∈ D.exteriorRegion :=
      (poncelet_triangle_vertex_properties hT i).1
    rw [standardConic_mem_exteriorRegion_iff (by norm_num) (by norm_num) (by norm_num),
      hpt_i, pt_apply_zero, pt_apply_one, hsin0, mul_zero, one_mul] at hmemE
    have hval :
        (25 / 64 : ℝ) * (Real.cos θ' ^ 2 / (169 / 64) + 0 ^ 2 / (25 / 64) - 1) < 0 := by
      rw [hcos_sq]; norm_num
    linarith

/-- Joint standing-hypothesis non-vacuity witness theorem across all four Poncelet regimes:
acute center-coincident, obtuse center-coincident, acute ellipse focus-coincident, and obtuse
hyperbola focus-coincident triangles. -/
theorem poncelet_headline_nonvacuity_witnesses :
    (∃ (S : EuclideanGeometry.Sphere Plane) (D : CentralConic) (T : Affine.Triangle ℝ Plane),
      IsInPonceletFamily S D T ∧ D.IsEllipse ∧ S.center = D.center ∧
      0 < D.linearEccentricity ∧ D.semiMinor < D.semiMajor ∧ IsAcuteTriangle T) ∧
    (∃ (S : EuclideanGeometry.Sphere Plane) (D : CentralConic) (T : Affine.Triangle ℝ Plane),
      IsInPonceletFamily S D T ∧ D.IsEllipse ∧ S.center = D.center ∧
      0 < D.linearEccentricity ∧ D.semiMinor < D.semiMajor ∧ IsObtuseTriangle T) ∧
    (∃ (S : EuclideanGeometry.Sphere Plane) (D : CentralConic) (T : Affine.Triangle ℝ Plane),
      IsInPonceletFamily S D T ∧ D.IsEllipse ∧ D.IsFocus S.center ∧
      0 < D.linearEccentricity ∧ D.semiMinor < D.semiMajor ∧ IsAcuteTriangle T) ∧
    (∃ (S : EuclideanGeometry.Sphere Plane) (D : CentralConic) (T : Affine.Triangle ℝ Plane),
      IsInPonceletFamily S D T ∧ D.IsHyperbola ∧ D.IsFocus S.center ∧
      0 < D.linearEccentricity ∧ IsObtuseTriangle T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨T₀, ha₀, hT₀, hOD, hc_pos, hba⟩ := acute_center_witness_triple
    exact ⟨{ center := 0, radius := 2 },
      CentralConic.standardConic (25 / 16) (9 / 16) (by norm_num) (by norm_num),
      T₀, hT₀, isEllipse_of_circumscribed_center ((isInPonceletFamily_iff _ _ _).mp hT₀).2
        ((poncelet_circumcenter_eq hT₀).trans hOD), hOD, hc_pos, hba, ha₀⟩
  · obtain ⟨hEll, hOD, hc_val, hba, hPair, _, _⟩ := obtuse_center_witness_pair
    obtain ⟨T, hT⟩ := (isThreePonceletPair_iff _ _).mp hPair
    have hobt : IsObtuseTriangle T :=
      (isObtuseTriangle_iff_lt_linearEccentricity_of_center hT hOD).mpr (by rw [hc_val]; norm_num)
    exact ⟨{ center := 0, radius := 1 },
      CentralConic.standardConic (169 / 64) (25 / 64) (by norm_num) (by norm_num),
      T, hT, hEll, hOD, by rw [hc_val]; norm_num, hba, hobt⟩
  · obtain ⟨S, D, T, hAc, hT, hF, hEll, hba, _⟩ := cor_5_20_fails_of_focus
    have hc_pos : 0 < D.linearEccentricity := by
      have hsq : D.linearEccentricity ^ 2 = D.semiMajor ^ 2 - D.semiMinor ^ 2 := by
        rw [D.linearEccentricity_sq, D.semiMajor_sq, D.semiMinor_sq,
          abs_of_pos ((D.isEllipse_iff).mp hEll)]
      have hdiff : 0 < D.semiMajor ^ 2 - D.semiMinor ^ 2 :=
        sub_pos.mpr (sq_lt_sq' (by linarith [D.semiMinor_pos]) hba)
      nlinarith [D.linearEccentricity_nonneg]
    exact ⟨S, D, T, hT, hEll, hF, hc_pos, hba, hAc⟩
  · obtain ⟨hHyp, hF, hc_pos, hPair, _, _⟩ := hyperbola_focus_witness_pair
    obtain ⟨T, hT⟩ := (isThreePonceletPair_iff _ _).mp hPair
    exact ⟨{ center := pt 1 0, radius := 3 / 2 },
      CentralConic.standardConic (9 / 16) (-7 / 16) (by norm_num) (by norm_num),
      T, hT, hHyp, hF, hc_pos, (isObtuseTriangle_iff_isHyperbola_of_focus hT hF).mpr hHyp⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2603_28822
