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

public import Papers.arxiv_2603_28822.PonceletComplex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Fundamental Poncelet Closure, Chapple--Euler, Orthocenter Locus, and Invariance Theorems

Establishes Section 1 of `arXiv:2603.28822v1` and the two foundational theorems cited from
`Dragovic-Murad2025c` directly under standard Lean axioms:

* Theorem `thm:1.1` (`eq:1.1`): Chapple--Euler relation `(R^2 - d₊^2)(R^2 - d₋^2) = 4 ε b^2 R^2`,
  both the forward direction and the repaired converse requiring a point of the circumcircle
  to lie in `D.exteriorRegion`.
* Theorem `thm:1.2` (`eq:1.2`): orthocenter circle
  `dist H (pointReflection D.center O) = d₊ d₋ / R`.
* Corollary `cor:1.1`: when a focus coincides with `O`, `H` coincides with the opposite focus.
* Theorem `thm:1.3`: ellipse iff both foci lie inside or both lie outside the circumcircle;
  hyperbola iff one focus lies inside and one lies outside.
* Vertex completion: every point `p ∈ (S ∩ D.exteriorRegion) \ Bad` outside a finite exception
  set of at most 10 points completes uniquely (up to vertex swap) to a circumscribed triangle on
  `S`.
* Confocal uniqueness (`Dragovic-Murad2025c`, Lemma 3.2) and `|OH|` invariance iff `O` is the
  conic center or a focus (`Dragovic-Murad2025c`, Theorem 3.4).

## Source correspondence

* `main.tex` (`arXiv:2603.28822v1`):
  Section 1, and Section 5 (`|OH|` invariance
  and confocal uniqueness).

## Formalization Notes

* Theorem `thm:1.1` (converse): the arithmetic relation `(R^2 - d₊^2)(R^2 - d₋^2) = 4 ε b^2 R^2`
  alone does not guarantee real circumscribed triangles; it also requires the circle to meet
  `D.exteriorRegion` (`((S : Set Plane) ∩ D.exteriorRegion).Nonempty`).
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Complex Polynomial
open scoped RealInnerProductSpace

section ComplexRootMachinery

private lemma complex_ne_zero_of_mul_star {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z * star z = (R : ℂ) ^ 2) : z ≠ 0 := by
  intro h
  rw [h, zero_mul] at hz
  have hre := congr_arg Complex.re hz
  have hR2 : ((R : ℂ) ^ 2).re = R ^ 2 := by
    have : (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [Complex.zero_re, hR2] at hre
  nlinarith [sq_pos_of_pos hR]

/-- Real evaluation of `ponceletCE D.beta R (toC (D.center - O)) (toC (F - D.center))`:
`ponceletCE = 0 ↔ (R^2 - dist O F₊ ^ 2) * (R^2 - dist O F₋ ^ 2) = 4 ε b^2 R^2`. -/
theorem ponceletCE_eq_ofReal (D : CentralConic) {F : Plane} (_hF : D.IsFocus F)
    (O : Plane) (R : ℝ) :
    ponceletCE D.beta R (toC (D.center - O)) (toC (F - D.center)) =
      (((R ^ 2 - dist O F ^ 2) * (R ^ 2 - dist O (Equiv.pointReflection D.center F) ^ 2) -
        4 * D.conicSign * D.semiMinor ^ 2 * R ^ 2 : ℝ) : ℂ) := by
  let m := toC (D.center - O)
  let f₀ := toC (F - D.center)
  have h1 : (m + f₀) * (star m + star f₀) = ((dist O F ^ 2 : ℝ) : ℂ) := by
    have hadd : m + f₀ = toC (F - O) := by
      dsimp [m, f₀]; rw [← toC_add, show (D.center - O) + (F - D.center) = F - O by abel]
    rw [hadd, show star m + star f₀ = star (m + f₀) by simp, hadd, toC_mul_star,
      ← dist_eq_norm, dist_comm F O]
    push_cast; ring
  have h2 : (m - f₀) * (star m - star f₀) =
      ((dist O (Equiv.pointReflection D.center F) ^ 2 : ℝ) : ℂ) := by
    have hsub : m - f₀ = toC (Equiv.pointReflection D.center F - O) := by
      dsimp [m, f₀]; rw [← toC_sub]
      congr 1
      rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
      abel
    rw [hsub, show star m - star f₀ = star (m - f₀) by simp, hsub, toC_mul_star,
      ← dist_eq_norm, dist_comm (Equiv.pointReflection D.center F) O]
    push_cast; ring
  have hsign : D.conicSign * D.semiMinor ^ 2 = D.beta := D.conicSign_mul_semiMinor_sq
  rw [ponceletCE_def, h1, h2, ← hsign]
  push_cast
  ring

theorem ponceletCE_eq_zero_iff (D : CentralConic) {F : Plane} (hF : D.IsFocus F)
    (O : Plane) (R : ℝ) :
    ponceletCE D.beta R (toC (D.center - O)) (toC (F - D.center)) = 0 ↔
      (R ^ 2 - dist O F ^ 2) * (R ^ 2 - dist O (Equiv.pointReflection D.center F) ^ 2) =
        4 * D.conicSign * D.semiMinor ^ 2 * R ^ 2 := by
  rw [ponceletCE_eq_ofReal D hF O R, Complex.ofReal_eq_zero, sub_eq_zero]

private lemma exists_complex_roots_quadratic {a b c : ℂ} (ha : a ≠ 0) :
    ∃ w₁ w₂ : ℂ,
      a * w₁ ^ 2 + b * w₁ + c = 0 ∧
      a * w₂ ^ 2 + b * w₂ + c = 0 ∧
      a * (w₁ + w₂) + b = 0 ∧
      a * (w₁ * w₂) - c = 0 ∧
      (w₁ - w₂) ^ 2 = (b ^ 2 - 4 * a * c) / a ^ 2 := by
  obtain ⟨s, hs⟩ := Complex.isSquare (discrim a b c)
  have hq : ∀ x : ℂ, a * x ^ 2 + b * x + c = 0 ↔
      x = (-b + s) / (2 * a) ∨ x = (-b - s) / (2 * a) := by
    intro x
    simpa [sq] using quadratic_eq_zero_iff ha hs x
  refine ⟨(-b + s) / (2 * a), (-b - s) / (2 * a), ?_, ?_, ?_, ?_, ?_⟩
  · exact (hq _).mpr (Or.inl rfl)
  · exact (hq _).mpr (Or.inr rfl)
  · field_simp [ha]
    ring
  · have hs2 : s ^ 2 = b ^ 2 - 4 * a * c := by
      calc s ^ 2 = s * s := by ring
        _ = discrim a b c := hs.symm
        _ = b ^ 2 - 4 * a * c := rfl
    field_simp [ha]
    linear_combination -hs2
  · have hs2 : s ^ 2 = b ^ 2 - 4 * a * c := by
      calc s ^ 2 = s * s := by ring
        _ = discrim a b c := hs.symm
        _ = b ^ 2 - 4 * a * c := rfl
    field_simp [ha]
    linear_combination 4 * hs2

private lemma complex_re_eq_sub_star (z : ℂ) : (z.re : ℂ) = (z + star z) / 2 := by
  rw [Complex.star_def, Complex.add_conj]
  push_cast; ring

private lemma complex_im_eq_sub_star (z : ℂ) : (z.im : ℂ) = (z - star z) / (2 * Complex.I) := by
  have h := Complex.sub_conj z
  have h' : z - star z = 2 * Complex.I * (z.im : ℂ) := by
    rw [Complex.star_def, h]; push_cast; ring
  rw [h', mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]

private lemma diff_coord0_eq_complex (a b : Plane) :
    (a 0 : ℂ) - (b 0 : ℂ) = (toC (a - b) + star (toC (a - b))) / 2 := by
  have hre : a 0 - b 0 = (toC (a - b)).re := by simp
  have hc : (a 0 : ℂ) - (b 0 : ℂ) = ((toC (a - b)).re : ℂ) := by exact_mod_cast hre
  rw [hc, complex_re_eq_sub_star]

private lemma diff_coord1_eq_complex (a b : Plane) :
    (a 1 : ℂ) - (b 1 : ℂ) = (toC (a - b) - star (toC (a - b))) / (2 * Complex.I) := by
  have him : a 1 - b 1 = (toC (a - b)).im := by simp
  have hc : (a 1 : ℂ) - (b 1 : ℂ) = ((toC (a - b)).im : ℂ) := by exact_mod_cast him
  rw [hc, complex_im_eq_sub_star]

private lemma complex_I_pow_four : Complex.I ^ 4 = 1 := by
  calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [Complex.I_sq]
    _ = 1 := by ring

/-- Real-to-complex characterization of the quadratic self-vanishing `ponceletQ u u = 0`:
on `|u| = R`, `ponceletQ u u = 0` iff the tangent line to `S` at `p` satisfies the conic tangency
normal equation `quadEval2 D.invQuadForm (p - O) = ((p - O) · (center - p))^2`. -/
theorem ponceletQ_self_eq_iff {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {O : Plane} {R : ℝ} (hR : 0 < R) {p : Plane} (hp : dist p O = R) :
    let u := toC (p - O)
    let m := toC (D.center - O)
    let f₀ := toC (F - D.center)
    ponceletQ D.beta R m f₀ u u =
      4 * u ^ 2 * ((quadEval2 D.invQuadForm (WithLp.ofLp (p - O)) -
        (dotProduct (WithLp.ofLp (p - O)) (WithLp.ofLp (D.center - p))) ^ 2 : ℝ) : ℂ) := by
  intro u m f₀
  have hu : u * star u = (R : ℂ) ^ 2 := by
    rw [toC_mul_star, ← dist_eq_norm, hp]
  have hsu := star_eq_sq_div_of_norm hR hu
  have hu0 := complex_ne_zero_of_mul_star hR hu
  have hB := D.invQuadForm_eq_of_focus hF
  have hquad : quadEval2 D.invQuadForm (WithLp.ofLp (p - O)) =
      D.beta * ((p 0 - O 0) ^ 2 + (p 1 - O 1) ^ 2) +
        ((p 0 - O 0) * (F 0 - D.center 0) + (p 1 - O 1) * (F 1 - D.center 1)) ^ 2 := by
    rw [quadEval2_apply, hB]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_sub,
      Pi.sub_apply]
    ring
  have hdot : dotProduct (WithLp.ofLp (p - O)) (WithLp.ofLp (D.center - p)) =
      (p 0 - O 0) * ((D.center 0 - O 0) - (p 0 - O 0)) +
        (p 1 - O 1) * ((D.center 1 - O 1) - (p 1 - O 1)) := by
    simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply]
    ring
  have hux : (p 0 : ℂ) - (O 0 : ℂ) = (u + star u) / 2 := diff_coord0_eq_complex p O
  have huy : (p 1 : ℂ) - (O 1 : ℂ) = (u - star u) / (2 * Complex.I) := diff_coord1_eq_complex p O
  have hfx : (F 0 : ℂ) - (D.center 0 : ℂ) = (f₀ + star f₀) / 2 :=
    diff_coord0_eq_complex F D.center
  have hfy : (F 1 : ℂ) - (D.center 1 : ℂ) = (f₀ - star f₀) / (2 * Complex.I) :=
    diff_coord1_eq_complex F D.center
  have hmx : (D.center 0 : ℂ) - (O 0 : ℂ) = (m + star m) / 2 :=
    diff_coord0_eq_complex D.center O
  have hmy : (D.center 1 : ℂ) - (O 1 : ℂ) = (m - star m) / (2 * Complex.I) :=
    diff_coord1_eq_complex D.center O
  rw [hquad, hdot]
  push_cast
  rw [hux, huy, hfx, hfy, hmx, hmy, ponceletQ_def, ponceletNF_def, hsu]
  field_simp [hu0, Complex.I_ne_zero]
  rw [Complex.I_sq, complex_I_pow_four]
  ring

/-- Relation between `ponceletNF D.beta R f₀ u u` and `quadEval2 D.invQuadForm (p - O)` on
`|u| = R`. -/
theorem ponceletNF_self_eq {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {O : Plane} {R : ℝ} (hR : 0 < R) {p : Plane} (hp : dist p O = R) :
    let u := toC (p - O)
    let f₀ := toC (F - D.center)
    ponceletNF D.beta R f₀ u u =
      4 * u ^ 2 * ((quadEval2 D.invQuadForm (WithLp.ofLp (p - O)) : ℝ) : ℂ) := by
  intro u f₀
  have hu : u * star u = (R : ℂ) ^ 2 := by
    rw [toC_mul_star, ← dist_eq_norm, hp]
  have hsu := star_eq_sq_div_of_norm hR hu
  have hu0 := complex_ne_zero_of_mul_star hR hu
  have hB := D.invQuadForm_eq_of_focus hF
  have hquad : quadEval2 D.invQuadForm (WithLp.ofLp (p - O)) =
      D.beta * ((p 0 - O 0) ^ 2 + (p 1 - O 1) ^ 2) +
        ((p 0 - O 0) * (F 0 - D.center 0) + (p 1 - O 1) * (F 1 - D.center 1)) ^ 2 := by
    rw [quadEval2_apply, hB]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_sub,
      Pi.sub_apply]
    ring
  have hux : (p 0 : ℂ) - (O 0 : ℂ) = (u + star u) / 2 := diff_coord0_eq_complex p O
  have huy : (p 1 : ℂ) - (O 1 : ℂ) = (u - star u) / (2 * Complex.I) := diff_coord1_eq_complex p O
  have hfx : (F 0 : ℂ) - (D.center 0 : ℂ) = (f₀ + star f₀) / 2 :=
    diff_coord0_eq_complex F D.center
  have hfy : (F 1 : ℂ) - (D.center 1 : ℂ) = (f₀ - star f₀) / (2 * Complex.I) :=
    diff_coord1_eq_complex F D.center
  rw [hquad]
  push_cast
  rw [hux, huy, hfx, hfy, ponceletNF_def, hsu]
  field_simp [hu0, Complex.I_ne_zero]
  rw [Complex.I_sq, complex_I_pow_four]
  ring

/-- When `p ∈ D.pedalCurve O` and `dist p O = R > 0`, `ponceletQ D.beta R m f₀ u u = 0`. -/
theorem ponceletQ_self_eq_zero_of_mem_pedalCurve {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {O : Plane} {R : ℝ} (hR : 0 < R) {p : Plane} (hp : dist p O = R)
    (hped : p ∈ D.pedalCurve O) :
    ponceletQ D.beta R (toC (D.center - O)) (toC (F - D.center))
      (toC (p - O)) (toC (p - O)) = 0 := by
  rw [CentralConic.mem_pedalCurve_iff] at hped
  rcases hped with ⟨L, hLT, hpL, hperp⟩
  let n : Fin 2 → ℝ := WithLp.ofLp (p - O)
  have hn_ne : n ≠ 0 := by
    intro h0
    have hpO : p = O := by
      apply plane_ext
      · have := congr_fun h0 0; change p 0 - O 0 = 0 at this; linarith
      · have := congr_fun h0 1; change p 1 - O 1 = 0 at this; linarith
    rw [hpO, dist_self] at hp
    linarith
  have hLT' := hLT
  rw [D.isTangent_iff] at hLT'
  rcases hLT' with ⟨r, hrT⟩
  rw [D.isTangentAt_def] at hrT
  rcases hrT with ⟨_, _, hfin, _⟩
  have hL_eq : ∀ x : Plane, x ∈ L ↔ dotProduct n (WithLp.ofLp (x - p)) = 0 := by
    intro x
    constructor
    · intro hxL
      have h0 := hperp x hxL
      rw [vsub_eq_sub, vsub_eq_sub, inner_plane_eq] at h0
      simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, n]
      have h0' : (O 0 - p 0) * (x 0 - p 0) + (O 1 - p 1) * (x 1 - p 1) = 0 := h0
      linarith
    · intro hx0
      have hxL' : ∃ y ∈ L, y ≠ p := by
        by_contra hnone
        push Not at hnone
        have hdir0 : L.direction = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro v hv
          have hvp : v +ᵥ p ∈ L := AffineSubspace.vadd_mem_of_mem_direction hv hpL
          have hpeq := hnone (v +ᵥ p) hvp
          simpa [vadd_eq_add] using hpeq
        have hfin0 : Module.finrank ℝ L.direction = 0 := by rw [hdir0]; simp
        linarith
      rcases hxL' with ⟨y, hyL, hyp⟩
      have hy_perp : dotProduct n (WithLp.ofLp (y - p)) = 0 := by
        have h0 := hperp y hyL
        rw [vsub_eq_sub, vsub_eq_sub, inner_plane_eq] at h0
        simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, n]
        have h0' : (O 0 - p 0) * (y 0 - p 0) + (O 1 - p 1) * (y 1 - p 1) = 0 := h0
        linarith
      have hcol : ∃ c : ℝ, x - p = c • (y - p) := by
        have hnx : n 0 * (x 0 - p 0) + n 1 * (x 1 - p 1) = 0 := by
          simpa [dotProduct, Fin.sum_univ_two, n] using hx0
        have hny : n 0 * (y 0 - p 0) + n 1 * (y 1 - p 1) = 0 := by
          simpa [dotProduct, Fin.sum_univ_two, n] using hy_perp
        by_cases hn0 : n 0 = 0
        · have hn1 : n 1 ≠ 0 := by
            intro hn1
            apply hn_ne
            ext i; fin_cases i <;> simp [hn0, hn1]
          have hx1 : x 1 = p 1 := by
            have h1 : n 1 * (x 1 - p 1) = 0 := by linear_combination hnx - (x 0 - p 0) * hn0
            linarith [(mul_eq_zero.mp h1).resolve_left hn1]
          have hy1 : y 1 = p 1 := by
            have h1 : n 1 * (y 1 - p 1) = 0 := by linear_combination hny - (y 0 - p 0) * hn0
            linarith [(mul_eq_zero.mp h1).resolve_left hn1]
          have hy0 : y 0 - p 0 ≠ 0 := by
            intro h0; apply hyp; exact plane_ext (by linarith) hy1
          refine ⟨(x 0 - p 0) / (y 0 - p 0), plane_ext ?_ ?_⟩
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hy0]
          · simp [hx1, hy1]
        · have hy1 : y 1 - p 1 ≠ 0 := by
            intro h1
            have h0 : n 0 * (y 0 - p 0) = 0 := by linear_combination hny - n 1 * h1
            have hy0 : y 0 = p 0 := by linarith [(mul_eq_zero.mp h0).resolve_left hn0]
            apply hyp; exact plane_ext hy0 (by linarith)
          refine ⟨(x 1 - p 1) / (y 1 - p 1), plane_ext ?_ ?_⟩
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hy1]
            have hcomb : n 0 * ((x 0 - p 0) * (y 1 - p 1) - (x 1 - p 1) * (y 0 - p 0)) = 0 := by
              linear_combination (y 1 - p 1) * hnx - (x 1 - p 1) * hny
            have hzero := (mul_eq_zero.mp hcomb).resolve_left hn0
            linear_combination hzero
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hy1]
      rcases hcol with ⟨c, hc⟩
      have hmem : x -ᵥ p ∈ L.direction := by
        rw [vsub_eq_sub, hc]
        exact L.direction.smul_mem c (AffineSubspace.vsub_mem_direction hyL hpL)
      simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hmem hpL
  have hnorm := (isTangent_of_normal_iff D hfin hn_ne hL_eq).mp hLT
  rw [ponceletQ_self_eq_iff hF hR hp, hnorm.1, sub_self]
  simp

private lemma inner_ponceletL_product {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {O : Plane} {R : ℝ} (hR : 0 < R) {p : Plane} (hp : dist p O = R) :
    let u := toC (p - O)
    let m := toC (D.center - O)
    let f₀ := toC (F - D.center)
    let cw := (R : ℂ) ^ 2 - star m * u
    let c₀ := (R : ℂ) ^ 2 * (u - m)
    cw ^ 2 * ponceletC R m f₀ u - cw * c₀ * ponceletB D.beta R m f₀ u +
        c₀ ^ 2 * ponceletA R m f₀ u =
      -4 * (R : ℂ) ^ 4 * u ^ 2 * (D.alpha : ℂ) * (D.beta : ℂ) *
        ((quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) : ℝ) : ℂ) := by
  intro u m f₀ cw c₀
  have hu : u * star u = (R : ℂ) ^ 2 := by
    rw [toC_mul_star, ← dist_eq_norm, hp]
  have hsu := star_eq_sq_div_of_norm hR hu
  have hu0 := complex_ne_zero_of_mul_star hR hu
  have hdetB : D.invQuadForm.det = D.alpha * D.beta := D.alpha_mul_beta.symm
  have hA_eq : D.quadForm = (D.alpha * D.beta)⁻¹ • D.invQuadForm.adjugate := by
    have hinv : D.invQuadForm⁻¹ = D.quadForm := by
      rw [CentralConic.invQuadForm_def, Matrix.nonsing_inv_nonsing_inv]
      exact isUnit_iff_ne_zero.mpr D.det_ne_zero
    rw [← hinv, Matrix.inv_def, Ring.inverse_eq_inv', hdetB]
  have hc2 : (F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2 = D.alpha - D.beta := by
    have hd := D.dist_focus_center hF
    have hd2 : dist F D.center ^ 2 = D.linearEccentricity ^ 2 := by rw [hd]
    rwa [dist_sq_plane_eq, D.linearEccentricity_sq] at hd2
  have hα_c : (D.alpha : ℂ) = (D.beta : ℂ) + f₀ * star f₀ := by
    have hfs : f₀ * star f₀ =
        (((F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2 : ℝ) : ℂ) := by
      rw [show star f₀ = (starRingEnd ℂ) f₀ from rfl, Complex.mul_conj,
        Complex.normSq_apply]
      have hf0 : f₀.re = F 0 - D.center 0 := by simp [f₀]
      have hf1 : f₀.im = F 1 - D.center 1 := by simp [f₀]
      rw [hf0, hf1]
      push_cast; ring
    rw [hfs, hc2]
    push_cast; ring
  have hq_real : D.alpha * D.beta *
      quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) =
      D.alpha * ((p 0 - D.center 0) ^ 2 + (p 1 - D.center 1) ^ 2) -
        ((p 0 - D.center 0) * (F 0 - D.center 0) +
          (p 1 - D.center 1) * (F 1 - D.center 1)) ^ 2 := by
    have hB := D.invQuadForm_eq_of_focus hF
    have h00 : D.invQuadForm 0 0 = D.beta + (F 0 - D.center 0) ^ 2 := by
      have := congr_fun (congr_fun hB 0) 0; simpa using this
    have h01 : D.invQuadForm 0 1 = (F 0 - D.center 0) * (F 1 - D.center 1) := by
      have := congr_fun (congr_fun hB 0) 1; simpa using this
    have h10 : D.invQuadForm 1 0 = (F 0 - D.center 0) * (F 1 - D.center 1) := by
      have := congr_fun (congr_fun hB 1) 0; simpa using this
    have h11 : D.invQuadForm 1 1 = D.beta + (F 1 - D.center 1) ^ 2 := by
      have := congr_fun (congr_fun hB 1) 1; simpa using this
    have hmat_mul : D.invQuadForm.adjugate.mulVec (WithLp.ofLp (p - D.center)) =
        ![(D.beta + (F 1 - D.center 1) ^ 2) * (p 0 - D.center 0) -
            (F 0 - D.center 0) * (F 1 - D.center 1) * (p 1 - D.center 1),
          -(F 0 - D.center 0) * (F 1 - D.center 1) * (p 0 - D.center 0) +
            (D.beta + (F 0 - D.center 0) ^ 2) * (p 1 - D.center 1)] := by
      ext i; fin_cases i <;>
        simp [adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11] <;> ring
    have hquad_eval : quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) =
        (D.alpha * D.beta)⁻¹ *
          ((p 0 - D.center 0) * ((D.beta + (F 1 - D.center 1) ^ 2) * (p 0 - D.center 0) -
              (F 0 - D.center 0) * (F 1 - D.center 1) * (p 1 - D.center 1)) +
            (p 1 - D.center 1) * (-(F 0 - D.center 0) * (F 1 - D.center 1) * (p 0 - D.center 0) +
              (D.beta + (F 0 - D.center 0) ^ 2) * (p 1 - D.center 1))) := by
      rw [quadEval2_def, hA_eq, smul_mulVec, dotProduct_smul, smul_eq_mul, hmat_mul]
      simp [dotProduct, Fin.sum_univ_two]
    rw [hquad_eval]
    have hab : D.alpha * D.beta ≠ 0 := mul_ne_zero D.alpha_ne_zero D.beta_ne_zero
    rw [mul_inv_cancel_left₀ hab]
    linear_combination ((p 0 - D.center 0) ^ 2 + (p 1 - D.center 1) ^ 2) * hc2
  have hzx : (p 0 : ℂ) - (D.center 0 : ℂ) = ((u - m) + star (u - m)) / 2 := by
    simpa [u, m, toC_sub] using diff_coord0_eq_complex p D.center
  have hzy : (p 1 : ℂ) - (D.center 1 : ℂ) = ((u - m) - star (u - m)) / (2 * Complex.I) := by
    simpa [u, m, toC_sub] using diff_coord1_eq_complex p D.center
  have hfx : (F 0 : ℂ) - (D.center 0 : ℂ) = (f₀ + star f₀) / 2 :=
    diff_coord0_eq_complex F D.center
  have hfy : (F 1 : ℂ) - (D.center 1 : ℂ) = (f₀ - star f₀) / (2 * Complex.I) :=
    diff_coord1_eq_complex F D.center
  have hq_c : ((D.alpha : ℂ) * (D.beta : ℂ) *
      ((quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) : ℝ) : ℂ)) =
      (D.alpha : ℂ) * (((p 0 : ℂ) - (D.center 0 : ℂ)) ^ 2 +
        ((p 1 : ℂ) - (D.center 1 : ℂ)) ^ 2) -
        (((p 0 : ℂ) - (D.center 0 : ℂ)) * ((F 0 : ℂ) - (D.center 0 : ℂ)) +
          ((p 1 : ℂ) - (D.center 1 : ℂ)) * ((F 1 : ℂ) - (D.center 1 : ℂ))) ^ 2 := by
    have : D.alpha * D.beta * quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) =
        D.alpha * ((p 0 - D.center 0) ^ 2 + (p 1 - D.center 1) ^ 2) -
          ((p 0 - D.center 0) * (F 0 - D.center 0) +
            (p 1 - D.center 1) * (F 1 - D.center 1)) ^ 2 := hq_real
    exact_mod_cast this
  calc cw ^ 2 * ponceletC R m f₀ u - cw * c₀ * ponceletB D.beta R m f₀ u +
        c₀ ^ 2 * ponceletA R m f₀ u
      = -4 * (R : ℂ) ^ 4 * u ^ 2 *
          ((D.alpha : ℂ) * (((p 0 : ℂ) - (D.center 0 : ℂ)) ^ 2 +
              ((p 1 : ℂ) - (D.center 1 : ℂ)) ^ 2) -
            (((p 0 : ℂ) - (D.center 0 : ℂ)) * ((F 0 : ℂ) - (D.center 0 : ℂ)) +
              ((p 1 : ℂ) - (D.center 1 : ℂ)) * ((F 1 : ℂ) - (D.center 1 : ℂ))) ^ 2) := by
          rw [hzx, hzy, hfx, hfy, hα_c, star_sub, ponceletA_def, ponceletB_def, ponceletC_def,
            hsu]
          dsimp [cw, c₀]
          field_simp [hu0, Complex.I_ne_zero]
          rw [Complex.I_sq, complex_I_pow_four]
          ring
    _ = -4 * (R : ℂ) ^ 4 * u ^ 2 * (D.alpha : ℂ) * (D.beta : ℂ) *
          ((quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) : ℝ) : ℂ) := by
          rw [← hq_c]; ring

private noncomputable def ponceletLPoly (R : ℝ) (β : ℝ) (m f₀ : ℂ) : Polynomial ℂ :=
  (C ((R : ℂ) ^ 2) - C (star m) * X) ^ 2 *
      (-C ((R : ℂ) ^ 4) * (X - C (m + f₀)) * (X - C (m - f₀))) -
    (C ((R : ℂ) ^ 2) - C (star m) * X) * (C ((R : ℂ) ^ 2) * (X - C m)) *
      (C (2 * (R : ℂ) ^ 2) * (C ((R : ℂ) ^ 2 * m) + C (star m) * X ^ 2 +
        C (-(R : ℂ) ^ 2 + 2 * (β : ℂ) + f₀ * star f₀ - m * star m) * X)) +
    (C ((R : ℂ) ^ 2) * (X - C m)) ^ 2 *
      ((C (-(R : ℂ) ^ 2) + C (star f₀ + star m) * X) *
        (C ((R : ℂ) ^ 2) + C (star f₀ - star m) * X))

private lemma ponceletLPoly_eval (R : ℝ) (β : ℝ) (m f₀ u : ℂ) :
    (ponceletLPoly R β m f₀).eval u =
      ((R : ℂ) ^ 2 - star m * u) ^ 2 * ponceletC R m f₀ u -
        ((R : ℂ) ^ 2 - star m * u) * ((R : ℂ) ^ 2 * (u - m)) * ponceletB β R m f₀ u +
        ((R : ℂ) ^ 2 * (u - m)) ^ 2 * ponceletA R m f₀ u := by
  simp only [ponceletLPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_neg, eval_C, eval_X]
  rw [ponceletA_def, ponceletB_def, ponceletC_def]
  ring

private lemma ponceletLPoly_ne_zero {R : ℝ} (hR : 0 < R) (β : ℝ) (hβ : β ≠ 0) (m f₀ : ℂ) :
    ponceletLPoly R β m f₀ ≠ 0 := by
  intro h0
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  by_cases hf : f₀ = 0
  · subst hf
    have hpoly : ∀ z : ℂ, (ponceletLPoly R β m 0).eval z =
        -4 * (R : ℂ) ^ 4 * (β : ℂ) * z * (z - m) * ((R : ℂ) ^ 2 - star m * z) := by
      intro z
      rw [ponceletLPoly_eval, ponceletA_def, ponceletB_def, ponceletC_def, star_zero]
      ring
    have hzero : ∀ z : ℂ, z ≠ 0 → z = m ∨ (R : ℂ) ^ 2 - star m * z = 0 := by
      intro z hz0
      have hev := congr_arg (eval z) h0
      rw [eval_zero, hpoly z] at hev
      have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
      have hfac0 : (z - m) * ((R : ℂ) ^ 2 - star m * z) = 0 := by
        have hcoeff : -4 * (R : ℂ) ^ 4 * (β : ℂ) * z ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hR0)) hβc) hz0
        rw [show -4 * (R : ℂ) ^ 4 * (β : ℂ) * z * (z - m) * ((R : ℂ) ^ 2 - star m * z) =
          (-4 * (R : ℂ) ^ 4 * (β : ℂ) * z) * ((z - m) * ((R : ℂ) ^ 2 - star m * z)) by ring] at hev
        exact (mul_eq_zero.mp hev).resolve_left hcoeff
      rcases mul_eq_zero.mp hfac0 with hzm | hsm
      · exact Or.inl (sub_eq_zero.mp hzm)
      · exact Or.inr hsm
    have h1 := hzero 1 (by norm_num)
    have h2 := hzero 2 (by norm_num)
    have h3 := hzero 3 (by norm_num)
    have hnot_both : ∀ a b : ℂ, a ≠ b →
        ¬ ((R : ℂ) ^ 2 - star m * a = 0 ∧ (R : ℂ) ^ 2 - star m * b = 0) := by
      intro a b hab ⟨ha, hb⟩
      have hdiff : star m * (b - a) = 0 := by linear_combination ha - hb
      have hsm0 : star m = 0 := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hab.symm)
      have hR2 : (R : ℂ) ^ 2 = 0 := by linear_combination ha + a * hsm0
      exact pow_ne_zero 2 hR0 hR2
    rcases h1 with hm1 | hs1 <;> rcases h2 with hm2 | hs2
    · norm_num [← hm1] at hm2
    · rcases h3 with hm3 | hs3
      · norm_num [← hm1] at hm3
      · exact hnot_both 2 3 (by norm_num) ⟨hs2, hs3⟩
    · rcases h3 with hm3 | hs3
      · norm_num [← hm2] at hm3
      · exact hnot_both 1 3 (by norm_num) ⟨hs1, hs3⟩
    · exact hnot_both 1 2 (by norm_num) ⟨hs1, hs2⟩
  · have hev0 := congr_arg (eval 0) h0
    rw [ponceletLPoly_eval, ponceletA_def, ponceletB_def, ponceletC_def] at hev0
    have hid :
        ((R : ℂ) ^ 2 - star m * 0) ^ 2 * (-(R : ℂ) ^ 4 * (0 - m - f₀) * (0 - m + f₀)) -
          ((R : ℂ) ^ 2 - star m * 0) * ((R : ℂ) ^ 2 * (0 - m)) *
            (2 * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 * m + star m * 0 ^ 2 +
              0 * (-(R : ℂ) ^ 2 + 2 * (β : ℂ) + f₀ * star f₀ - m * star m))) +
          ((R : ℂ) ^ 2 * (0 - m)) ^ 2 *
            ((-(R : ℂ) ^ 2 + (star f₀ + star m) * 0) * ((R : ℂ) ^ 2 + (star f₀ - star m) * 0)) =
        (R : ℂ) ^ 8 * f₀ ^ 2 := by ring
    rw [eval_zero, hid] at hev0
    exact mul_ne_zero (pow_ne_zero 8 hR0) (pow_ne_zero 2 hf) hev0

private noncomputable def ponceletQSelfPoly (R : ℝ) (β : ℝ) (m f₀ : ℂ) : Polynomial ℂ :=
  C (4 * (β : ℂ) * (R : ℂ) ^ 2) * X ^ 2 +
    (C ((R : ℂ) ^ 2 * f₀) + C (star f₀) * X ^ 2) ^ 2 -
    (C (2 * (R : ℂ) ^ 2) * X - C ((R : ℂ) ^ 2 * m) - C (star m) * X ^ 2) ^ 2

private lemma ponceletQSelfPoly_eval (R : ℝ) (β : ℝ) (m f₀ u : ℂ) :
    (ponceletQSelfPoly R β m f₀).eval u = ponceletQ β R m f₀ u u := by
  simp only [ponceletQSelfPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  rw [ponceletQ_def, ponceletNF_def]
  ring

private lemma ponceletQSelfPoly_ne_zero {R : ℝ} (hR : 0 < R) {β : ℝ} (hβ : β ≠ 0)
    {m f₀ : ℂ} (hCE : ponceletCE β R m f₀ = 0) :
    ponceletQSelfPoly R β m f₀ ≠ 0 := by
  intro h0
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have h0' := congr_arg (eval 0) h0
  have h1 := congr_arg (eval 1) h0
  have hm1 := congr_arg (eval (-1)) h0
  have h2 := congr_arg (eval 2) h0
  have hm2 := congr_arg (eval (-2)) h0
  rw [eval_zero, ponceletQSelfPoly_eval] at h0'
  rw [ponceletQSelfPoly_eval] at h1 hm1 h2 hm2
  rw [ponceletQ_def, ponceletNF_def] at h0' h1 hm1 h2 hm2
  have h1' : 4 * (β : ℂ) * (R : ℂ) ^ 2 + ((R : ℂ) ^ 2 * f₀ + star f₀) ^ 2 -
      (2 * (R : ℂ) ^ 2 - (R : ℂ) ^ 2 * m - star m) ^ 2 = 0 := by
    rw [show eval (1 : ℂ) (0 : ℂ[X]) = 0 by simp] at h1
    linear_combination h1
  have hm1' : 4 * (β : ℂ) * (R : ℂ) ^ 2 + ((R : ℂ) ^ 2 * f₀ + star f₀) ^ 2 -
      (-2 * (R : ℂ) ^ 2 - (R : ℂ) ^ 2 * m - star m) ^ 2 = 0 := by
    rw [show eval (-1 : ℂ) (0 : ℂ[X]) = 0 by simp] at hm1
    linear_combination hm1
  have h2' : 16 * (β : ℂ) * (R : ℂ) ^ 2 + ((R : ℂ) ^ 2 * f₀ + 4 * star f₀) ^ 2 -
      (4 * (R : ℂ) ^ 2 - (R : ℂ) ^ 2 * m - 4 * star m) ^ 2 = 0 := by
    rw [show eval (2 : ℂ) (0 : ℂ[X]) = 0 by simp] at h2
    linear_combination h2
  have hm2' : 16 * (β : ℂ) * (R : ℂ) ^ 2 + ((R : ℂ) ^ 2 * f₀ + 4 * star f₀) ^ 2 -
      (-4 * (R : ℂ) ^ 2 - (R : ℂ) ^ 2 * m - 4 * star m) ^ 2 = 0 := by
    rw [show eval (-2 : ℂ) (0 : ℂ[X]) = 0 by simp] at hm2
    linear_combination hm2
  have hsm_mul : 48 * (R : ℂ) ^ 2 * star m = 0 := by
    linear_combination (h2' - hm2') - 2 * (h1' - hm1')
  have hsm : star m = 0 :=
    (mul_eq_zero.mp hsm_mul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hR0))
  have hm0 : m = 0 := star_eq_zero.mp hsm
  have hf_mul : (R : ℂ) ^ 4 * (f₀ ^ 2 - m ^ 2) = 0 := by
    linear_combination h0'
  rw [hm0, zero_pow (by norm_num), sub_zero] at hf_mul
  have hf0 : f₀ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hf_mul).resolve_left (pow_ne_zero 4 hR0))
  have hR_mul : -4 * (R : ℂ) ^ 4 + 4 * (β : ℂ) * (R : ℂ) ^ 2 = 0 := by
    rw [hm0, hf0, star_zero] at h1'
    linear_combination h1'
  have hR_eq : (R : ℂ) ^ 2 = (β : ℂ) := by
    have hfac : -4 * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - (β : ℂ)) = 0 := by linear_combination hR_mul
    have h4R : -4 * (R : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hR0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h4R)
  rw [hm0, hf0, ponceletCE_def, star_zero] at hCE
  have hCE' : (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - 4 * (β : ℂ)) = 0 := by linear_combination hCE
  rw [hR_eq] at hCE'
  have hβ2 : -3 * (β : ℂ) ^ 2 = 0 := by linear_combination hCE'
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hβc) hβ2

private noncomputable def ponceletL12Poly (R : ℝ) (β : ℝ) (m f₀ : ℂ) : Polynomial ℂ :=
  -C ((R : ℂ) ^ 2) * (C (2 * (R : ℂ) ^ 2) * (C ((R : ℂ) ^ 2 * m) + C (star m) * X ^ 2 +
      C (-(R : ℂ) ^ 2 + 2 * (β : ℂ) + f₀ * star f₀ - m * star m) * X)) -
    C ((R : ℂ) ^ 2 * m) * ((C (-(R : ℂ) ^ 2) + C (star f₀ + star m) * X) *
      (C ((R : ℂ) ^ 2) + C (star f₀ - star m) * X)) -
    C (star m) * (-C ((R : ℂ) ^ 4) * (X - C (m + f₀)) * (X - C (m - f₀)))

private lemma ponceletL12Poly_eval (R : ℝ) (β : ℝ) (m f₀ u : ℂ) :
    (ponceletL12Poly R β m f₀).eval u =
      -(R : ℂ) ^ 2 * ponceletB β R m f₀ u - (R : ℂ) ^ 2 * m * ponceletA R m f₀ u -
        star m * ponceletC R m f₀ u := by
  simp only [ponceletL12Poly, eval_sub, eval_add, eval_mul, eval_pow, eval_neg, eval_C, eval_X]
  rw [ponceletA_def, ponceletB_def, ponceletC_def]
  ring

private lemma ponceletL12Poly_ne_zero {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {O : Plane} {R : ℝ} (hR : 0 < R)
    (hCE : ponceletCE D.beta R (toC (D.center - O)) (toC (F - D.center)) = 0) :
    ponceletL12Poly R D.beta (toC (D.center - O)) (toC (F - D.center)) ≠ 0 := by
  let m := toC (D.center - O)
  let f₀ := toC (F - D.center)
  let β := D.beta
  change ponceletL12Poly R β m f₀ ≠ 0
  intro h0
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hc2 : (F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2 = D.alpha - D.beta := by
    have hd := D.dist_focus_center hF
    have hd2 : dist F D.center ^ 2 = D.linearEccentricity ^ 2 := by rw [hd]
    rwa [dist_sq_plane_eq, D.linearEccentricity_sq] at hd2
  have hα_c : (D.alpha : ℂ) = (β : ℂ) + f₀ * star f₀ := by
    have hfs : f₀ * star f₀ =
        (((F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2 : ℝ) : ℂ) := by
      rw [show star f₀ = (starRingEnd ℂ) f₀ from rfl, Complex.mul_conj, Complex.normSq_apply]
      have hf0 : f₀.re = F 0 - D.center 0 := by simp [f₀]
      have hf1 : f₀.im = F 1 - D.center 1 := by simp [f₀]
      rw [hf0, hf1]; push_cast; ring
    rw [hfs, hc2]; push_cast; ring
  have hev0 := congr_arg (eval 0) h0
  have h1 := congr_arg (eval 1) h0
  have hm1 := congr_arg (eval (-1)) h0
  rw [eval_zero, ponceletL12Poly_eval] at hev0
  rw [ponceletL12Poly_eval] at h1 hm1
  have hm1' : -(R : ℂ) ^ 2 * ponceletB β R m f₀ (-1) - (R : ℂ) ^ 2 * m * ponceletA R m f₀ (-1) -
      star m * ponceletC R m f₀ (-1) = 0 := by
    rw [show eval (-1 : ℂ) (0 : ℂ[X]) = 0 by simp] at hm1
    exact hm1
  have h1' : -(R : ℂ) ^ 2 * ponceletB β R m f₀ 1 - (R : ℂ) ^ 2 * m * ponceletA R m f₀ 1 -
      star m * ponceletC R m f₀ 1 = 0 := by
    rw [show eval (1 : ℂ) (0 : ℂ[X]) = 0 by simp] at h1
    exact h1
  rw [ponceletA_def, ponceletB_def, ponceletC_def] at hev0 h1' hm1'
  have hc1 : 4 * (R : ℂ) ^ 4 * (-(R : ℂ) ^ 2 + 2 * (β : ℂ) + f₀ * star f₀ + m * star m) = 0 := by
    linear_combination -(h1' - hm1')
  have hR2_eq : (R : ℂ) ^ 2 = 2 * (β : ℂ) + f₀ * star f₀ + m * star m := by
    have hfac := (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 hR0))
    linear_combination -hfac
  have hc2_eq : -(R : ℂ) ^ 2 *
      ((R : ℂ) ^ 2 * star m + (star f₀) ^ 2 * m - m * (star m) ^ 2) = 0 := by
    linear_combination (h1' + hm1' - 2 * hev0) / 2
  have hc2_fac : (R : ℂ) ^ 2 * star m + (star f₀) ^ 2 * m - m * (star m) ^ 2 = 0 :=
    (mul_eq_zero.mp hc2_eq).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hR0))
  rw [hR2_eq] at hc2_fac
  let k : ℂ := f₀ * star m + star f₀ * m
  have hexpr : 2 * (β : ℂ) * star m + star f₀ * k = 0 := by
    dsimp [k]
    simp only [Complex.star_def] at hc2_fac ⊢
    linear_combination hc2_fac
  have hexpr_bar : 2 * (β : ℂ) * m + f₀ * k = 0 := by
    have hs := congr_arg star hexpr
    simp only [star_add, star_mul, star_zero, Complex.star_def, star_ofNat, Complex.conj_ofReal]
      at hs
    have hk_bar : (starRingEnd ℂ) k = k := by
      dsimp [k]; simp [add_comm]
    have hf_ss : (starRingEnd ℂ) ((starRingEnd ℂ) f₀) = f₀ := star_star f₀
    have hm_ss : (starRingEnd ℂ) ((starRingEnd ℂ) m) = m := star_star m
    rw [hf_ss, hm_ss, hk_bar] at hs
    linear_combination hs
  have h2kα : 2 * k * (D.alpha : ℂ) = 0 := by
    rw [hα_c]
    calc 2 * k * ((β : ℂ) + f₀ * star f₀)
        = f₀ * (2 * (β : ℂ) * star m + star f₀ * k) +
            star f₀ * (2 * (β : ℂ) * m + f₀ * k) := by dsimp [k]; ring
      _ = 0 := by rw [hexpr, hexpr_bar, mul_zero, mul_zero, add_zero]
  have hk0 : k = 0 :=
    (mul_eq_zero.mp h2kα).resolve_right (Complex.ofReal_ne_zero.mpr D.alpha_ne_zero) |> fun h ↦
      (mul_eq_zero.mp h).resolve_left (by norm_num)
  rw [hk0, mul_zero, add_zero] at hexpr_bar
  have hm0 : m = 0 :=
    (mul_eq_zero.mp hexpr_bar).resolve_left
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr D.beta_ne_zero))
  have hsm0 : star m = 0 := by rw [hm0, star_zero]
  rw [hm0, star_zero, mul_zero, add_zero] at hR2_eq
  have hCE_id : ponceletCE β R m f₀ = -4 * (β : ℂ) * (D.alpha : ℂ) := by
    rw [ponceletCE_def, hm0, star_zero, hR2_eq, hα_c]
    ring
  rw [hCE_id] at hCE
  exact mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr D.beta_ne_zero))
    (Complex.ofReal_ne_zero.mpr D.alpha_ne_zero) hCE

/-- Three pairwise distinct points on a circle are non-collinear (hence form a triangle). -/
theorem circle_three_points_not_collinear {O : Plane} {R : ℝ} {p q r : Plane}
    (hp : dist p O = R) (hq : dist q O = R) (hr : dist r O = R)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ Collinear ℝ ({p, q, r} : Set Plane) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, v, hp_mem⟩
  obtain ⟨tp, rfl⟩ := hp_mem p (by simp)
  obtain ⟨tq, rfl⟩ := hp_mem q (by simp)
  obtain ⟨tr, rfl⟩ := hp_mem r (by simp)
  have hnorm : ∀ t : ℝ, ‖(t • v +ᵥ p₀) - O‖ ^ 2 = R ^ 2 →
      ‖v‖ ^ 2 * t ^ 2 + 2 * ⟪v, p₀ - O⟫ * t + (‖p₀ - O‖ ^ 2 - R ^ 2) = 0 := by
    intro t ht
    have hrew : (t • v +ᵥ p₀) - O = t • v + (p₀ - O) := by
      rw [vadd_eq_add]; abel
    rw [hrew, ← real_inner_self_eq_norm_sq] at ht
    rw [← real_inner_self_eq_norm_sq (p₀ - O), ← real_inner_self_eq_norm_sq v]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial] at ht
    have hcomm : ⟪p₀ - O, v⟫ = ⟪v, p₀ - O⟫ := real_inner_comm v (p₀ - O)
    rw [hcomm] at ht
    linear_combination ht
  have hp2 := hnorm tp (by
    have hp' : ‖(tp • v +ᵥ p₀) - O‖ = R := by rwa [← dist_eq_norm]
    exact congr_arg (· ^ 2) hp')
  have hq2 := hnorm tq (by
    have hq' : ‖(tq • v +ᵥ p₀) - O‖ = R := by rwa [← dist_eq_norm]
    exact congr_arg (· ^ 2) hq')
  have hr2 := hnorm tr (by
    have hr' : ‖(tr • v +ᵥ p₀) - O‖ = R := by rwa [← dist_eq_norm]
    exact congr_arg (· ^ 2) hr')
  have htpq : tp ≠ tq := fun e ↦ hpq (by subst e; rfl)
  have htpr : tp ≠ tr := fun e ↦ hpr (by subst e; rfl)
  have htqr : tq ≠ tr := fun e ↦ hqr (by subst e; rfl)
  have hsub_pq : (tq - tp) * (‖v‖ ^ 2 * (tq + tp) + 2 * ⟪v, p₀ - O⟫) = 0 := by
    linear_combination hq2 - hp2
  have hsub_pr : (tr - tp) * (‖v‖ ^ 2 * (tr + tp) + 2 * ⟪v, p₀ - O⟫) = 0 := by
    linear_combination hr2 - hp2
  have h1 : ‖v‖ ^ 2 * (tq + tp) + 2 * ⟪v, p₀ - O⟫ = 0 :=
    (mul_eq_zero.mp hsub_pq).resolve_left (sub_ne_zero.mpr htpq.symm)
  have h2 : ‖v‖ ^ 2 * (tr + tp) + 2 * ⟪v, p₀ - O⟫ = 0 :=
    (mul_eq_zero.mp hsub_pr).resolve_left (sub_ne_zero.mpr htpr.symm)
  have hdiff : ‖v‖ ^ 2 * (tr - tq) = 0 := by linear_combination h2 - h1
  have hv0 : ‖v‖ = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr htqr.symm))
  have hv_zero : v = 0 := norm_eq_zero.mp hv0
  apply hpq
  simp [hv_zero]

/-- Explicit triangle on `S` from three pairwise distinct points of `S`. -/
noncomputable def circleTriangleOfDistinct {S : EuclideanGeometry.Sphere Plane} {p q r : Plane}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Affine.Triangle ℝ Plane where
  points := ![p, q, r]
  independent := affineIndependent_iff_not_collinear_set.mpr
    (circle_three_points_not_collinear (EuclideanGeometry.mem_sphere.mp hp)
      (EuclideanGeometry.mem_sphere.mp hq) (EuclideanGeometry.mem_sphere.mp hr) hpq hpr hqr)

lemma circleTriangleOfDistinct_circumsphere {S : EuclideanGeometry.Sphere Plane} {p q r : Plane}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (circleTriangleOfDistinct hp hq hr hpq hpr hqr).circumsphere = S := by
  let T := circleTriangleOfDistinct hp hq hr hpq hpr hqr
  change T.circumsphere = S
  have hsub : Set.range T.points ⊆ (S : Set Plane) := by
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  have hmem : S.center ∈ affineSpan ℝ (Set.range T.points) := by
    have hsp : affineSpan ℝ (Set.range T.points) = ⊤ :=
      T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
        rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    rw [hsp]
    exact AffineSubspace.mem_top ℝ Plane S.center
  have hu := T.circumsphere_unique_dist_eq
  exact (hu.2 S ⟨hmem, fun _ hx ↦ hsub hx⟩).symm

/-- The finite exceptional set of circle vertices where roots collide with the vertex or
tangency degenerates into an asymptote direction (`ponceletNF = 0`). -/
noncomputable def ponceletExceptionSet (D : CentralConic) (F : Plane)
    (S : EuclideanGeometry.Sphere Plane) : Set Plane :=
  let m := toC (D.center - S.center)
  let f₀ := toC (F - D.center)
  {p | (ponceletQSelfPoly S.radius D.beta m f₀).IsRoot (toC (p - S.center)) ∨
    (ponceletLPoly S.radius D.beta m f₀).IsRoot (toC (p - S.center)) ∨
    (ponceletL12Poly S.radius D.beta m f₀).IsRoot (toC (p - S.center))}

theorem ponceletExceptionSet_finite {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {S : EuclideanGeometry.Sphere Plane} (hR : 0 < S.radius)
    (hCE : ponceletCE D.beta S.radius (toC (D.center - S.center)) (toC (F - D.center)) = 0) :
    (ponceletExceptionSet D F S).Finite := by
  let m := toC (D.center - S.center)
  let f₀ := toC (F - D.center)
  let g : Plane → ℂ := fun p ↦ toC (p - S.center)
  have hg : Function.Injective g := fun p q h ↦ sub_left_inj.mp (toC_inj h)
  have h1 : {z : ℂ | (ponceletQSelfPoly S.radius D.beta m f₀).IsRoot z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (ponceletQSelfPoly_ne_zero hR D.beta_ne_zero hCE)
  have h2 : {z : ℂ | (ponceletLPoly S.radius D.beta m f₀).IsRoot z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (ponceletLPoly_ne_zero hR D.beta D.beta_ne_zero m f₀)
  have h3 : {z : ℂ | (ponceletL12Poly S.radius D.beta m f₀).IsRoot z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (ponceletL12Poly_ne_zero hF hR hCE)
  have hunion : {z : ℂ | (ponceletQSelfPoly S.radius D.beta m f₀).IsRoot z ∨
      (ponceletLPoly S.radius D.beta m f₀).IsRoot z ∨
      (ponceletL12Poly S.radius D.beta m f₀).IsRoot z}.Finite := by
    have hunion' : ({z : ℂ | (ponceletQSelfPoly S.radius D.beta m f₀).IsRoot z} ∪
        {z : ℂ | (ponceletLPoly S.radius D.beta m f₀).IsRoot z} ∪
        {z : ℂ | (ponceletL12Poly S.radius D.beta m f₀).IsRoot z}).Finite :=
      (h1.union h2).union h3
    simpa [Set.union_def, or_assoc] using hunion'
  exact hunion.preimage hg.injOn

private lemma poncelet_circle_cayley {O p₀ : Plane} {R : ℝ} (hR : 0 < R) (hp₀ : dist p₀ O = R) :
    let q : ℝ → Plane := fun t ↦
      O + ((1 - t ^ 2) / (1 + t ^ 2)) • (p₀ - O) +
        ((2 * t) / (1 + t ^ 2)) • pt (-(p₀ 1 - O 1)) (p₀ 0 - O 0)
    Continuous q ∧ Function.Injective q ∧ q 0 = p₀ ∧ ∀ t : ℝ, dist (q t) O = R := by
  intro q
  let v := p₀ - O
  let vperp := pt (-(p₀ 1 - O 1)) (p₀ 0 - O 0)
  have hcont : Continuous q := by
    have hden : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t ↦ by positivity
    refine Continuous.add ?_ (Continuous.smul
      (Continuous.div (by fun_prop) (by fun_prop) hden) continuous_const)
    exact continuous_const.add (Continuous.smul
      (Continuous.div (by fun_prop) (by fun_prop) hden) continuous_const)
  have hvv : ⟪v, v⟫ = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hp₀]
  have hvpvp : ⟪vperp, vperp⟫ = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sq_plane_eq]
    have hnorm := hvv
    rw [real_inner_self_eq_norm_sq, norm_sq_plane_eq] at hnorm
    have h0 : vperp 0 = -(v 1) := by simp [vperp, v]
    have h1 : vperp 1 = v 0 := by simp [vperp, v]
    rw [h0, h1]
    linarith
  have hvvp : ⟪v, vperp⟫ = 0 := by
    rw [inner_plane_eq]
    have h0 : vperp 0 = -(v 1) := by simp [vperp, v]
    have h1 : vperp 1 = v 0 := by simp [vperp, v]
    rw [h0, h1]
    change v 0 * (-(v 1)) + v 1 * v 0 = 0
    ring
  have hq0 : q 0 = p₀ := by
    dsimp [q]
    simp
  have hdist : ∀ t : ℝ, dist (q t) O = R := by
    intro t
    have hsq : dist (q t) O ^ 2 = R ^ 2 := by
      have hsub : q t - O = ((1 - t ^ 2) / (1 + t ^ 2)) • v + ((2 * t) / (1 + t ^ 2)) • vperp := by
        dsimp [q, v, vperp]
        abel
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, hsub]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [starRingEnd_apply, star_trivial, hvv, hvpvp]
      have hvpv : ⟪vperp, v⟫ = 0 := by rw [real_inner_comm]; exact hvvp
      rw [hvvp, hvpv]
      have hden : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    nlinarith [dist_nonneg (x := q t) (y := O), hR]
  have hinj : Function.Injective q := by
    intro t₁ t₂ hqt
    have hin1 : ∀ t : ℝ, ⟪q t - O, v⟫ = ((1 - t ^ 2) / (1 + t ^ 2)) * R ^ 2 := by
      intro t
      have hsub : q t - O = ((1 - t ^ 2) / (1 + t ^ 2)) • v + ((2 * t) / (1 + t ^ 2)) • vperp := by
        dsimp [q, v, vperp]; abel
      have hvpv : ⟪vperp, v⟫ = 0 := by rw [real_inner_comm]; exact hvvp
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, hvv, hvpv]
      simp
    have hin2 : ∀ t : ℝ, ⟪q t - O, vperp⟫ = ((2 * t) / (1 + t ^ 2)) * R ^ 2 := by
      intro t
      have hsub : q t - O = ((1 - t ^ 2) / (1 + t ^ 2)) • v + ((2 * t) / (1 + t ^ 2)) • vperp := by
        dsimp [q, v, vperp]; abel
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, hvvp, hvpvp]
      simp
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
    have he1 : (1 - t₁ ^ 2) / (1 + t₁ ^ 2) = (1 - t₂ ^ 2) / (1 + t₂ ^ 2) := by
      have hi := congr_arg (fun x : Plane ↦ ⟪x - O, v⟫) hqt
      rw [hin1 t₁, hin1 t₂] at hi
      exact mul_right_cancel₀ hR2 hi
    have he2 : (2 * t₁) / (1 + t₁ ^ 2) = (2 * t₂) / (1 + t₂ ^ 2) := by
      have hi := congr_arg (fun x : Plane ↦ ⟪x - O, vperp⟫) hqt
      rw [hin2 t₁, hin2 t₂] at hi
      exact mul_right_cancel₀ hR2 hi
    have hden1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + t₂ ^ 2 ≠ 0 := by positivity
    have hid : ∀ t : ℝ, (2 * t) / (1 + t ^ 2) / (1 + (1 - t ^ 2) / (1 + t ^ 2)) = t := by
      intro t
      have hden : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    calc t₁ = (2 * t₁) / (1 + t₁ ^ 2) / (1 + (1 - t₁ ^ 2) / (1 + t₁ ^ 2)) := (hid t₁).symm
      _ = (2 * t₂) / (1 + t₂ ^ 2) / (1 + (1 - t₂ ^ 2) / (1 + t₂ ^ 2)) := by rw [he1, he2]
      _ = t₂ := hid t₂
  exact ⟨hcont, hinj, hq0, hdist⟩

/-- Every infinite open arc around `p₀ ∈ S ∩ D.exteriorRegion` contains infinitely many points
of `(S ∩ D.exteriorRegion) \ F` for any finite set `F`. -/
theorem infinite_exterior_circle_arc_sdiff {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} (hR : 0 < S.radius)
    {p₀ : Plane} (hp₀S : p₀ ∈ S) (hp₀E : p₀ ∈ D.exteriorRegion) (Bad : Set Plane)
    (hBad : Bad.Finite) :
    (((S : Set Plane) ∩ D.exteriorRegion) \ Bad).Infinite := by
  obtain ⟨hcont, hinj, hq0, hdist⟩ :=
    poncelet_circle_cayley hR (EuclideanGeometry.mem_sphere.mp hp₀S)
  let q : ℝ → Plane := fun t ↦
    S.center + ((1 - t ^ 2) / (1 + t ^ 2)) • (p₀ - S.center) +
      ((2 * t) / (1 + t ^ 2)) • pt (-(p₀ 1 - S.center 1)) (p₀ 0 - S.center 0)
  change Continuous q at hcont
  change Function.Injective q at hinj
  change q 0 = p₀ at hq0
  change ∀ t : ℝ, dist (q t) S.center = S.radius at hdist
  let φ : Plane → ℝ := fun p ↦ D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1)
  have hφ_cont : Continuous φ := by
    have h0 : Continuous fun p : Plane ↦ p 0 - D.center 0 :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp (Continuous.sub continuous_id continuous_const)
    have h1 : Continuous fun p : Plane ↦ p 1 - D.center 1 :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp (Continuous.sub continuous_id continuous_const)
    have heq : φ = fun p ↦ D.beta *
        ((p 0 - D.center 0) * (D.quadForm 0 0 * (p 0 - D.center 0) +
            D.quadForm 0 1 * (p 1 - D.center 1)) +
          (p 1 - D.center 1) * (D.quadForm 1 0 * (p 0 - D.center 0) +
            D.quadForm 1 1 * (p 1 - D.center 1)) - 1) := by
      ext p
      dsimp [φ]
      rw [quadEval2_apply]
      rfl
    rw [heq]
    exact continuous_const.mul ((Continuous.add
      (h0.mul ((continuous_const.mul h0).add (continuous_const.mul h1)))
      (h1.mul ((continuous_const.mul h0).add (continuous_const.mul h1)))).sub continuous_const)
  have hcomp_cont : Continuous (fun t : ℝ ↦ φ (q t)) := hφ_cont.comp hcont
  have hpos0 : 0 < φ (q 0) := by
    rw [hq0]
    exact (CentralConic.mem_exteriorRegion_iff D p₀).mp hp₀E
  have hev : ∀ᶠ t in nhds (0 : ℝ), 0 < φ (q t) :=
    hcomp_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos0)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδpos, hδ⟩
  have hsub : q '' Set.Ioo (-δ) δ ⊆ (S : Set Plane) ∩ D.exteriorRegion := by
    rintro p ⟨t, ht, rfl⟩
    refine ⟨EuclideanGeometry.mem_sphere.mpr (hdist t), ?_⟩
    rw [CentralConic.mem_exteriorRegion_iff]
    exact hδ (by simpa [Real.dist_eq] using abs_lt.mpr ht)
  have hinf_arc : (q '' Set.Ioo (-δ) δ).Infinite :=
    (Set.Ioo_infinite (by linarith)).image (fun _ _ _ _ h ↦ hinj h)
  exact (hinf_arc.sdiff hBad).mono (Set.sdiff_subset_sdiff_left hsub)

/-- Vertex completion outside `ponceletExceptionSet`: any vertex `p ∈ (S ∩ D.exteriorRegion) \ Bad`
determines a unique pair of companion vertices completing `p` to a triangle in `P(S, D)`. -/
theorem poncelet_vertex_completion {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {S : EuclideanGeometry.Sphere Plane} (hR : 0 < S.radius)
    (hCE : ponceletCE D.beta S.radius (toC (D.center - S.center)) (toC (F - D.center)) = 0)
    {p : Plane} (hpS : p ∈ S) (hpE : p ∈ D.exteriorRegion)
    (hpBad : p ∉ ponceletExceptionSet D F S) :
    ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.points 0 = p := by
  let O := S.center
  let R := S.radius
  let u := toC (p - O)
  let m := toC (D.center - O)
  let f₀ := toC (F - D.center)
  have hp_dist : dist p O = R := EuclideanGeometry.mem_sphere.mp hpS
  have hu : u * star u = (R : ℂ) ^ 2 := by rw [toC_mul_star, ← dist_eq_norm, hp_dist]
  have hpF1 : p ≠ F := fun e ↦ focus_not_mem_exteriorRegion hF (e ▸ hpE)
  have hpF2 : p ≠ Equiv.pointReflection D.center F :=
    fun e ↦ focus_not_mem_exteriorRegion (CentralConic.isFocus_pointReflection_center hF) (e ▸ hpE)
  have hup : u ≠ m + f₀ := by
    intro h
    apply hpF1
    have hc : toC (p - O) = toC (F - O) := by
      have : F - O = (D.center - O) + (F - D.center) := by abel
      rw [this, toC_add]; exact h
    exact sub_left_inj.mp (toC_inj hc)
  have hum : u ≠ m - f₀ := by
    intro h
    apply hpF2
    have hc : toC (p - O) = toC (Equiv.pointReflection D.center F - O) := by
      have hdiff : Equiv.pointReflection D.center F - O = (D.center - O) - (F - D.center) := by
        rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel
      rw [hdiff, toC_sub (D.center - O) (F - D.center)]
      exact h
    exact sub_left_inj.mp (toC_inj hc)
  let A := ponceletA R m f₀ u
  let B := ponceletB D.beta R m f₀ u
  let C := ponceletC R m f₀ u
  have hA : A ≠ 0 := ponceletA_ne_zero_of_ne_focus hR hu hup hum
  have hC : C ≠ 0 := ponceletC_ne_zero_of_ne_focus hR hup hum
  obtain ⟨w₁, w₂, hw1_q, hw2_q, hsum, hprod, hdiff_sq⟩ := exists_complex_roots_quadratic hA
  have hw1_Q : ponceletQ D.beta R m f₀ u w₁ = 0 := by
    rw [ponceletQ_eq_quadratic]; exact hw1_q
  have hw2_Q : ponceletQ D.beta R m f₀ u w₂ = 0 := by
    rw [ponceletQ_eq_quadratic]; exact hw2_q
  have hdisc_ne : B ^ 2 - 4 * A * C ≠ 0 := by
    dsimp [A, B, C]
    rw [poncelet_discriminant_eq hF hR hp_dist]
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hu0 := complex_ne_zero_of_mul_star hR hu
    have hα0 : (D.alpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.alpha_ne_zero
    have he0 : ((D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((CentralConic.mem_exteriorRegion_iff D p).mp hpE).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hR0))
      (pow_ne_zero 2 hu0)) hα0) he0
  have hw12 : w₁ ≠ w₂ := by
    intro e
    rw [e, sub_self, zero_pow (by norm_num)] at hdiff_sq
    exact hdisc_ne (div_eq_zero_iff.mp hdiff_sq.symm |>.resolve_right (pow_ne_zero 2 hA))
  obtain ⟨hw1_circ, hw2_circ⟩ :=
    (poncelet_roots_on_circle hF hR hp_dist hpF1 hpF2 hw12 hw1_Q hw2_Q).mpr hpE
  have hnot_root_self : ¬ (ponceletQSelfPoly R D.beta m f₀).IsRoot u :=
    fun hr ↦ hpBad (Or.inl hr)
  have hnot_root_L : ¬ (ponceletLPoly R D.beta m f₀).IsRoot u :=
    fun hr ↦ hpBad (Or.inr (Or.inl hr))
  have hnot_root_L12 : ¬ (ponceletL12Poly R D.beta m f₀).IsRoot u :=
    fun hr ↦ hpBad (Or.inr (Or.inr hr))
  have hQuu_ne : ponceletQ D.beta R m f₀ u u ≠ 0 := by
    rw [← ponceletQSelfPoly_eval]; exact hnot_root_self
  have huw1 : u ≠ w₁ := fun e ↦ hQuu_ne (e ▸ hw1_Q)
  have huw2 : u ≠ w₂ := fun e ↦ hQuu_ne (e ▸ hw2_Q)
  have hLpoly_ne : ((R : ℂ) ^ 2 - star m * u) ^ 2 * C -
      ((R : ℂ) ^ 2 - star m * u) * ((R : ℂ) ^ 2 * (u - m)) * B +
      ((R : ℂ) ^ 2 * (u - m)) ^ 2 * A ≠ 0 := by
    rw [← ponceletLPoly_eval]; exact hnot_root_L
  have hLprod : ((R : ℂ) ^ 2 * (u + w₁) - (R : ℂ) ^ 2 * m - star m * u * w₁) *
      ((R : ℂ) ^ 2 * (u + w₂) - (R : ℂ) ^ 2 * m - star m * u * w₂) ≠ 0 := by
    intro h0
    apply hLpoly_ne
    have hS : A * (w₁ + w₂) = -B := eq_neg_of_add_eq_zero_left hsum
    have hP : A * (w₁ * w₂) = C := sub_eq_zero.mp hprod
    have hid : ((R : ℂ) ^ 2 - star m * u) ^ 2 * C -
        ((R : ℂ) ^ 2 - star m * u) * ((R : ℂ) ^ 2 * (u - m)) * B +
        ((R : ℂ) ^ 2 * (u - m)) ^ 2 * A =
        A * (((R : ℂ) ^ 2 * (u + w₁) - (R : ℂ) ^ 2 * m - star m * u * w₁) *
          ((R : ℂ) ^ 2 * (u + w₂) - (R : ℂ) ^ 2 * m - star m * u * w₂)) := by
      have hid' : ((R : ℂ) ^ 2 - star m * u) ^ 2 * (A * (w₁ * w₂)) -
          ((R : ℂ) ^ 2 - star m * u) * ((R : ℂ) ^ 2 * (u - m)) * (-(A * (w₁ + w₂))) +
          ((R : ℂ) ^ 2 * (u - m)) ^ 2 * A =
          A * (((R : ℂ) ^ 2 * (u + w₁) - (R : ℂ) ^ 2 * m - star m * u * w₁) *
            ((R : ℂ) ^ 2 * (u + w₂) - (R : ℂ) ^ 2 * m - star m * u * w₂)) := by ring
      rw [hP, hS, neg_neg] at hid'
      exact hid'
    rw [hid, h0, mul_zero]
  have hLu1 : (R : ℂ) ^ 2 * (u + w₁) - (R : ℂ) ^ 2 * m - star m * u * w₁ ≠ 0 :=
    (mul_ne_zero_iff.mp hLprod).1
  have hLu2 : (R : ℂ) ^ 2 * (u + w₂) - (R : ℂ) ^ 2 * m - star m * u * w₂ ≠ 0 :=
    (mul_ne_zero_iff.mp hLprod).2
  have hnf1 : ponceletNF D.beta R f₀ u w₁ ≠ 0 := by
    intro hnf
    rw [ponceletQ_def] at hw1_Q
    rw [hnf, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hw1_Q
    exact hLu1 hw1_Q
  have hnf2 : ponceletNF D.beta R f₀ u w₂ ≠ 0 := by
    intro hnf
    rw [ponceletQ_def] at hw2_Q
    rw [hnf, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hw2_Q
    exact hLu2 hw2_Q
  have hQ12 : ponceletQ D.beta R m f₀ w₁ w₂ = 0 := by
    have hdiv := poncelet_vieta_Q_division D.beta R m f₀ u w₁ w₂ hsum hprod
    change A ^ 2 * ponceletQ D.beta R m f₀ w₁ w₂ =
        (R : ℂ) ^ 4 * ponceletCE D.beta R m f₀ * ponceletQ D.beta R m f₀ u u at hdiv
    rw [hCE, mul_zero, zero_mul] at hdiv
    exact (mul_eq_zero.mp hdiv).resolve_left (pow_ne_zero 2 hA)
  have hL12 : (R : ℂ) ^ 2 * (w₁ + w₂) - (R : ℂ) ^ 2 * m - star m * w₁ * w₂ ≠ 0 := by
    intro h0
    apply hnot_root_L12
    rw [IsRoot.def, ponceletL12Poly_eval]
    have hS : A * (w₁ + w₂) = -B := eq_neg_of_add_eq_zero_left hsum
    have hP : A * (w₁ * w₂) = C := sub_eq_zero.mp hprod
    have hid : -(R : ℂ) ^ 2 * B - (R : ℂ) ^ 2 * m * A - star m * C =
        A * ((R : ℂ) ^ 2 * (w₁ + w₂) - (R : ℂ) ^ 2 * m - star m * w₁ * w₂) := by
      have hid' : -(R : ℂ) ^ 2 * (-(A * (w₁ + w₂))) - (R : ℂ) ^ 2 * m * A -
          star m * (A * (w₁ * w₂)) =
          A * ((R : ℂ) ^ 2 * (w₁ + w₂) - (R : ℂ) ^ 2 * m - star m * w₁ * w₂) := by ring
      rw [hS, neg_neg, hP] at hid'
      exact hid'
    rw [hid, h0, mul_zero]
  have hnf12 : ponceletNF D.beta R f₀ w₁ w₂ ≠ 0 := by
    intro hnf
    rw [ponceletQ_def] at hQ12
    rw [hnf, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hQ12
    exact hL12 hQ12
  let q : Plane := O + pt w₁.re w₁.im
  let r : Plane := O + pt w₂.re w₂.im
  have hqC : toC (q - O) = w₁ := by
    dsimp [q]
    rw [show O + pt w₁.re w₁.im - O = pt w₁.re w₁.im by abel, ofC_toC]
  have hrC : toC (r - O) = w₂ := by
    dsimp [r]
    rw [show O + pt w₂.re w₂.im - O = pt w₂.re w₂.im by abel, ofC_toC]
  have hqS : q ∈ S := by
    rw [EuclideanGeometry.mem_sphere]
    have hsq : dist q O ^ 2 = R ^ 2 := by
      have hmul : (w₁ * star w₁).re = ((R : ℂ) ^ 2).re := congr_arg Complex.re hw1_circ
      have hre1 : (w₁ * star w₁).re = w₁.re ^ 2 + w₁.im ^ 2 := by
        simp [Complex.mul_re, sq]
      have hre2 : ((R : ℂ) ^ 2).re = R ^ 2 := by
        have : (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [dist_sq_plane_eq]
      have h0 : q 0 - O 0 = w₁.re := by simp [q]
      have h1 : q 1 - O 1 = w₁.im := by simp [q]
      rw [h0, h1, ← hre1, hmul, hre2]
    nlinarith [dist_nonneg (x := q) (y := O), hR]
  have hrS : r ∈ S := by
    rw [EuclideanGeometry.mem_sphere]
    have hsq : dist r O ^ 2 = R ^ 2 := by
      have hmul : (w₂ * star w₂).re = ((R : ℂ) ^ 2).re := congr_arg Complex.re hw2_circ
      have hre1 : (w₂ * star w₂).re = w₂.re ^ 2 + w₂.im ^ 2 := by
        simp [Complex.mul_re, sq]
      have hre2 : ((R : ℂ) ^ 2).re = R ^ 2 := by
        have : (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [dist_sq_plane_eq]
      have h0 : r 0 - O 0 = w₂.re := by simp [r]
      have h1 : r 1 - O 1 = w₂.im := by simp [r]
      rw [h0, h1, ← hre1, hmul, hre2]
    nlinarith [dist_nonneg (x := r) (y := O), hR]
  have hpq : p ≠ q := fun e ↦ huw1 (by dsimp [u]; rw [e, hqC])
  have hpr : p ≠ r := fun e ↦ huw2 (by dsimp [u]; rw [e, hrC])
  have hqr : q ≠ r := fun e ↦ hw12 (by rw [← hqC, ← hrC, e])
  let T := circleTriangleOfDistinct hpS hqS hrS hpq hpr hqr
  refine ⟨T, ?_, rfl⟩
  rw [isInPonceletFamily_iff]
  refine ⟨circleTriangleOfDistinct_circumsphere hpS hqS hrS hpq hpr hqr, ?_⟩
  rw [isCircumscribed_iff]
  intro i
  fin_cases i
  · change D.IsTangent (sideline T 0)
    rw [sideline_zero]
    change D.IsTangent (line[ℝ, q, r])
    exact (isTangent_line_iff_ponceletQ hF hR (EuclideanGeometry.mem_sphere.mp hqS)
      (EuclideanGeometry.mem_sphere.mp hrS) hqr).mpr
      (by rw [hqC, hrC]; exact ⟨hQ12, hnf12⟩)
  · change D.IsTangent (sideline T 1)
    rw [sideline_one]
    change D.IsTangent (line[ℝ, r, p])
    refine (isTangent_line_iff_ponceletQ hF hR (EuclideanGeometry.mem_sphere.mp hrS)
      hp_dist hpr.symm).mpr ?_
    change ponceletQ D.beta R m f₀ (toC (r - O)) u = 0 ∧
      ponceletNF D.beta R f₀ (toC (r - O)) u ≠ 0
    rw [hrC, ponceletQ_symm]
    have hnf2' : ponceletNF D.beta R f₀ w₂ u ≠ 0 := by
      simpa only [ponceletNF_def, mul_comm, mul_assoc, mul_left_comm] using hnf2
    exact ⟨hw2_Q, hnf2'⟩
  · change D.IsTangent (sideline T 2)
    rw [sideline_two]
    change D.IsTangent (line[ℝ, p, q])
    exact (isTangent_line_iff_ponceletQ hF hR hp_dist
      (EuclideanGeometry.mem_sphere.mp hqS) hpq).mpr
      (by rw [hqC]; exact ⟨hw1_Q, hnf1⟩)

end ComplexRootMachinery

end Papers.arxiv_2603_28822

