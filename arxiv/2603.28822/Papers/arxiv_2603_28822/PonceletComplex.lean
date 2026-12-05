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

public import Papers.arxiv_2603_28822.TriangleIdentities
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Complex Poncelet Tangency Polynomials and Symmetric Division Identities

Establishes the real-to-complex tangency bridge for chords of a circle circumscribed about a
central conic $\mathcal{D}$, together with the symmetric polynomial division identities underlying
the Chapple--Euler and orthocenter-locus theorems (`\label{thm:1.1}` and `\label{thm:1.2}`).

## Main declarations

* `toC`: embedding of `Plane` into `ℂ` with norm and inner-product bridge lemmas.
* `isTangent_line_iff_invQuadForm`: characterization of tangency of `line[ℝ, p, q]` to `D` via
  `quadEval2 D.invQuadForm n = lc ^ 2 ∧ quadEval2 D.invQuadForm n ≠ 0`.
* `ponceletNF`, `ponceletQ`, `ponceletA`, `ponceletB`, `ponceletC`, `ponceletCE`: complex
  bivariate tangency polynomial `Q(u, v) = A(u) v^2 + B(u) v + C(u)` and its Chapple--Euler
  factor `ponceletCE`.
* `isTangent_line_iff_ponceletQ`: equivalence between tangency of a chord on a circle and
  `ponceletQ = 0 ∧ ponceletNF ≠ 0`.
* `poncelet_discriminant_eq`, `poncelet_AC_eq`, `poncelet_roots_on_circle`: discriminant
  characterization of `D.exteriorRegion` and conjugate-reciprocal root circle closure.
* `poncelet_vieta_Q_division`, `poncelet_vieta_orthocenter_division`: explicit algebraic division
  identities yielding Chapple--Euler and `|H - \hat{O}| = d_+ d_- / R`.

## Source correspondence

* `main.tex` (`arXiv:2603.28822v1`):
  Supporting symmetric-polynomial machinery for Section 1.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Complex
open scoped RealInnerProductSpace

section ComplexCoords

/-- Embeds a Euclidean point `(x, y) : Plane` into `ℂ` as `x + i y`. -/
noncomputable def toC (p : Plane) : ℂ := ⟨p 0, p 1⟩

theorem toC_def (p : Plane) : toC p = ⟨p 0, p 1⟩ := by rfl

@[simp]
theorem toC_re (p : Plane) : (toC p).re = p 0 := by rfl

@[simp]
theorem toC_im (p : Plane) : (toC p).im = p 1 := by rfl

@[simp]
theorem toC_zero : toC (0 : Plane) = 0 := by
  apply Complex.ext <;> simp

@[simp]
theorem toC_add (p q : Plane) : toC (p + q) = toC p + toC q := by
  apply Complex.ext <;> simp

@[simp]
theorem toC_sub (p q : Plane) : toC (p - q) = toC p - toC q := by
  apply Complex.ext <;> simp

@[simp]
theorem toC_neg (p : Plane) : toC (-p) = -toC p := by
  apply Complex.ext <;> simp

@[simp]
theorem toC_smul (r : ℝ) (p : Plane) : toC (r • p) = (r : ℂ) * toC p := by
  apply Complex.ext <;> simp

theorem toC_inj : Function.Injective toC := by
  intro p q h
  exact plane_ext (congr_arg Complex.re h) (congr_arg Complex.im h)

theorem toC_pt (x y : ℝ) : toC (pt x y) = ⟨x, y⟩ := by
  apply Complex.ext <;> simp

theorem ofC_toC (z : ℂ) : toC (pt z.re z.im) = z := by
  apply Complex.ext <;> simp

theorem toC_mul_star (p : Plane) : toC p * star (toC p) = (‖p‖ : ℂ) ^ 2 := by
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := norm_sq_plane_eq p
  have hcast : (‖p‖ : ℂ) ^ 2 = ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ) := by
    rw [← hn]; push_cast; ring
  rw [hcast]
  apply Complex.ext
  · simp only [Complex.mul_re, star_def, Complex.conj_re, Complex.conj_im, toC_re, toC_im,
      mul_neg, sub_neg_eq_add, Complex.ofReal_re]
    ring
  · simp only [Complex.mul_im, star_def, Complex.conj_re, Complex.conj_im, toC_re, toC_im,
      mul_neg, Complex.ofReal_im]
    ring

theorem normSq_toC (p : Plane) : Complex.normSq (toC p) = ‖p‖ ^ 2 := by
  rw [norm_sq_plane_eq, Complex.normSq_apply]
  simp [sq]

theorem toC_pointReflection (c p : Plane) :
    toC (Equiv.pointReflection c p) = 2 * toC c - toC p := by
  rw [Equiv.pointReflection_apply]
  simp only [vsub_eq_sub, vadd_eq_add, toC_add, toC_sub]
  ring

theorem star_eq_sq_div_of_norm {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z * star z = (R : ℂ) ^ 2) : star z = (R : ℂ) ^ 2 / z := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hz
    have hre := congr_arg Complex.re hz
    have hR2 : ((R : ℂ) ^ 2).re = R ^ 2 := by
      have : (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [Complex.zero_re, hR2] at hre
    nlinarith [sq_pos_of_pos hR]
  exact eq_div_of_mul_eq hz0 (by rw [mul_comm, hz])

end ComplexCoords

section LineTangencyBridge

/-- Normal vector `!(p 1 - q 1, q 0 - p 0)` to the line through `p` and `q`. -/
def chordNormal (p q : Plane) : Fin 2 → ℝ := ![p 1 - q 1, q 0 - p 0]

theorem chordNormal_ne_zero {p q : Plane} (hpq : p ≠ q) : chordNormal p q ≠ 0 := by
  intro h
  apply hpq
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  simp only [chordNormal, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  exact plane_ext (by linarith) (by linarith)

theorem mem_line_iff_dotProduct_chordNormal {p q x : Plane} (hpq : p ≠ q) :
    x ∈ line[ℝ, p, q] ↔ dotProduct (chordNormal p q) (WithLp.ofLp (x - p)) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [AffineMap.lineMap_apply_module]
    simp only [chordNormal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    simp only [chordNormal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, WithLp.ofLp_sub, Pi.sub_apply] at h
    by_cases hdx : q 0 - p 0 = 0
    · have hdy : q 1 - p 1 ≠ 0 := by
        intro hdy
        apply hpq
        exact plane_ext (by linarith) (by linarith)
      have hx0 : x 0 = p 0 := by
        have h1 : (p 1 - q 1) * (x 0 - p 0) = 0 := by
          linear_combination h - (x 1 - p 1) * hdx
        have h2 : p 1 - q 1 ≠ 0 := fun e ↦ hdy (by linarith)
        linarith [(mul_eq_zero.mp h1).resolve_left h2]
      refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
      rw [AffineMap.lineMap_apply_module]
      apply plane_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hq0 : q 0 = p 0 := by linarith
        rw [hx0, hq0]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdy]; ring
    · refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
      rw [AffineMap.lineMap_apply_module]
      apply plane_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdx]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdx]; linear_combination -h

private lemma finrank_line_eq_one {p q : Plane} (hpq : p ≠ q) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (sub_ne_zero.mpr hpq)

private lemma exists_smul_of_dotProduct_perp {a b : Fin 2 → ℝ} (ha : a ≠ 0)
    (horth : ∀ u : Fin 2 → ℝ, dotProduct a u = 0 → dotProduct b u = 0) :
    ∃ t : ℝ, b = t • a := by
  let u₀ : Fin 2 → ℝ := ![-a 1, a 0]
  have hu₀ : dotProduct a u₀ = 0 := by
    simp [u₀, dotProduct, Fin.sum_univ_two]; ring
  have hbu₀ : dotProduct b u₀ = 0 := horth u₀ hu₀
  simp only [u₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hbu₀
  have ha_sq : a 0 ^ 2 + a 1 ^ 2 ≠ 0 := by
    intro h
    apply ha
    ext i; fin_cases i
    · have : a 0 ^ 2 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      exact sq_eq_zero_iff.mp this
    · have : a 1 ^ 2 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      exact sq_eq_zero_iff.mp this
  refine ⟨(a 0 * b 0 + a 1 * b 1) / (a 0 ^ 2 + a 1 ^ 2), ?_⟩
  ext i
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ha_sq]; linear_combination -a 1 * hbu₀
  · simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ha_sq]; linear_combination a 0 * hbu₀

/-- General characterization of tangency of any line `{x | n · (x - p) = 0}` (`n ≠ 0`) to a
central conic `D`: `quadEval2 D.invQuadForm n = (n · (D.center - p)) ^ 2` and
`quadEval2 D.invQuadForm n ≠ 0`. -/
theorem isTangent_of_normal_iff (D : CentralConic) {L : AffineSubspace ℝ Plane} {p : Plane}
    (hfin : Module.finrank ℝ L.direction = 1) {n : Fin 2 → ℝ} (hn : n ≠ 0)
    (hL : ∀ x : Plane, x ∈ L ↔ dotProduct n (WithLp.ofLp (x - p)) = 0) :
    D.IsTangent L ↔
      quadEval2 D.invQuadForm n = (dotProduct n (WithLp.ofLp (D.center - p))) ^ 2 ∧
        quadEval2 D.invQuadForm n ≠ 0 := by
  let lc := dotProduct n (WithLp.ofLp (D.center - p))
  constructor
  · intro hT
    rw [D.isTangent_iff] at hT
    rcases hT with ⟨r, hrT⟩
    rw [D.isTangentAt_def] at hrT
    rcases hrT with ⟨hrD, hrL, _, hr_orth⟩
    let w : Fin 2 → ℝ := D.quadForm.mulVec (WithLp.ofLp (r - D.center))
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [CentralConic.mem_locus_iff, quadEval2_def] at hrD
      change dotProduct (WithLp.ofLp (r - D.center)) w = 1 at hrD
      rw [hw0, dotProduct_zero] at hrD
      norm_num at hrD
    have horth_n : ∀ u : Fin 2 → ℝ, dotProduct n u = 0 → dotProduct w u = 0 := by
      intro u hu
      let x : Plane := r + WithLp.toLp 2 u
      have hxL : x ∈ L := by
        rw [hL]
        have hx_sub : WithLp.ofLp (x - p) = WithLp.ofLp (r - p) + u := by
          ext i; simp [x]; ring
        rw [hx_sub, dotProduct_add, (hL r).mp hrL, hu, zero_add]
      have hxu := hr_orth x hxL
      have hxr : WithLp.ofLp (x - r) = u := by ext i; simp [x]
      rw [hxr, dotProduct_comm] at hxu
      exact hxu
    obtain ⟨t, ht⟩ := exists_smul_of_dotProduct_perp hn horth_n
    have ht_ne : t ≠ 0 := by
      intro h
      rw [h, zero_smul] at ht
      exact hw_ne ht
    have hr_vec : WithLp.ofLp (r - D.center) = t • D.invQuadForm.mulVec n := by
      have hmul : D.invQuadForm.mulVec w = WithLp.ofLp (r - D.center) := by
        dsimp [w]
        rw [mulVec_mulVec, D.invQuadForm_mul, one_mulVec]
      rw [← hmul, ht, mulVec_smul]
    have hr1 : t ^ 2 * quadEval2 D.invQuadForm n = 1 := by
      rw [CentralConic.mem_locus_iff, quadEval2_def] at hrD
      change dotProduct (WithLp.ofLp (r - D.center)) w = 1 at hrD
      rw [hr_vec, ht, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hrD
      rw [dotProduct_comm (D.invQuadForm.mulVec n) n, ← quadEval2_def] at hrD
      linarith
    have hq_ne : quadEval2 D.invQuadForm n ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hr1
      norm_num at hr1
    have hr_lc : lc = -t * quadEval2 D.invQuadForm n := by
      have hrp : dotProduct n (WithLp.ofLp (r - p)) = 0 := (hL r).mp hrL
      have hsplit : WithLp.ofLp (D.center - p) =
          WithLp.ofLp (r - p) - WithLp.ofLp (r - D.center) := by
        ext i; simp
      dsimp [lc]
      change dotProduct n (WithLp.ofLp (D.center - p)) = -t * quadEval2 D.invQuadForm n
      rw [hsplit, dotProduct_sub, hrp, zero_sub, hr_vec, dotProduct_smul, smul_eq_mul,
        quadEval2_def]
      ring
    refine ⟨?_, hq_ne⟩
    calc quadEval2 D.invQuadForm n
        = (t ^ 2 * quadEval2 D.invQuadForm n) * quadEval2 D.invQuadForm n := by rw [hr1, one_mul]
      _ = (-t * quadEval2 D.invQuadForm n) ^ 2 := by ring
      _ = lc ^ 2 := by rw [hr_lc]
  · rintro ⟨hlc, hq_ne⟩
    have hlc_ne : lc ≠ 0 := by
      intro h
      have h' : lc ^ 2 = 0 := by rw [h, sq, mul_zero]
      have hlc' : quadEval2 D.invQuadForm n = lc ^ 2 := hlc
      rw [h'] at hlc'
      exact hq_ne hlc'
    let v : Fin 2 → ℝ := (-lc⁻¹) • D.invQuadForm.mulVec n
    let r : Plane := D.center + WithLp.toLp 2 v
    rw [D.isTangent_iff]
    refine ⟨r, ?_⟩
    rw [D.isTangentAt_def]
    refine ⟨?_, ?_, hfin, ?_⟩
    · rw [CentralConic.mem_locus_iff, quadEval2_def]
      have hrc : WithLp.ofLp (r - D.center) = v := by ext i; simp [r]
      rw [hrc]
      have hmul : D.quadForm.mulVec v = (-lc⁻¹) • n := by
        dsimp [v]
        rw [mulVec_smul, mulVec_mulVec, D.mul_invQuadForm, one_mulVec]
      rw [hmul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm (D.invQuadForm.mulVec n) n, ← quadEval2_def, hlc]
      change (-lc⁻¹) * ((-lc⁻¹) * lc ^ 2) = 1
      field_simp [hlc_ne]
    · rw [hL]
      have hrp : WithLp.ofLp (r - p) = v + WithLp.ofLp (D.center - p) := by
        ext i; simp [r]; ring
      rw [hrp, dotProduct_add, dotProduct_smul, smul_eq_mul, ← quadEval2_def, hlc]
      change (-lc⁻¹) * lc ^ 2 + lc = 0
      field_simp [hlc_ne]
      ring
    · intro x hxL
      have hrc : WithLp.ofLp (r - D.center) = v := by ext i; simp [r]
      have hmul : D.quadForm.mulVec v = (-lc⁻¹) • n := by
        dsimp [v]
        rw [mulVec_smul, mulVec_mulVec, D.mul_invQuadForm, one_mulVec]
      rw [hrc, hmul, dotProduct_smul, smul_eq_mul]
      have hxr : WithLp.ofLp (x - r) = WithLp.ofLp (x - p) - v - WithLp.ofLp (D.center - p) := by
        ext i; simp [r]; ring
      have hdx : dotProduct (WithLp.ofLp (x - r)) n = 0 := by
        rw [dotProduct_comm, hxr, dotProduct_sub, dotProduct_sub, (hL x).mp hxL,
          dotProduct_smul, smul_eq_mul, ← quadEval2_def, hlc]
        change 0 - (-lc⁻¹) * lc ^ 2 - lc = 0
        field_simp [hlc_ne]
        ring
      rw [hdx, mul_zero]

/-- Characterization of tangency of `line[ℝ, p, q]` (`p ≠ q`) to `D`. -/
theorem isTangent_line_iff_invQuadForm (D : CentralConic) {p q : Plane} (hpq : p ≠ q) :
    D.IsTangent (line[ℝ, p, q]) ↔
      quadEval2 D.invQuadForm (chordNormal p q) =
          (dotProduct (chordNormal p q) (WithLp.ofLp (D.center - p))) ^ 2 ∧
        quadEval2 D.invQuadForm (chordNormal p q) ≠ 0 :=
  isTangent_of_normal_iff D (finrank_line_eq_one hpq)
    (chordNormal_ne_zero hpq) (fun _ ↦ mem_line_iff_dotProduct_chordNormal hpq)

/-- Tangency to a central conic cannot occur along a line passing through a focus. -/
theorem focus_not_mem_of_isTangent {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {L : AffineSubspace ℝ Plane} (hL : D.IsTangent L) : F ∉ L := by
  intro hFL
  rw [D.isTangent_iff] at hL
  rcases hL with ⟨r, hrT⟩
  rw [D.isTangentAt_def] at hrT
  rcases hrT with ⟨hrD, hrL, _, hr_orth⟩
  let w : Fin 2 → ℝ := D.quadForm.mulVec (WithLp.ofLp (r - D.center))
  have hr1 : dotProduct (WithLp.ofLp (r - D.center)) w = 1 := by
    rw [CentralConic.mem_locus_iff, quadEval2_def] at hrD
    exact hrD
  have hFr : dotProduct (WithLp.ofLp (F - r)) w = 0 := hr_orth F hFL
  have hFc : dotProduct (WithLp.ofLp (F - D.center)) w = 1 := by
    have hsplit : WithLp.ofLp (F - D.center) =
        WithLp.ofLp (F - r) + WithLp.ofLp (r - D.center) := by
      ext i; simp
    rw [hsplit]
    change dotProduct (WithLp.ofLp (F - r) + WithLp.ofLp (r - D.center)) w = 1
    rw [add_dotProduct, hFr, hr1, zero_add]
  have hquad : quadEval2 D.invQuadForm w = (dotProduct w (WithLp.ofLp (F - D.center))) ^ 2 := by
    have hinv : D.invQuadForm.mulVec w = WithLp.ofLp (r - D.center) := by
      dsimp [w]
      rw [mulVec_mulVec, D.invQuadForm_mul, one_mulVec]
    rw [quadEval2_def, dotProduct_comm, hinv, hr1, dotProduct_comm, hFc, one_pow]
  have hB : quadEval2 D.invQuadForm w = D.beta * (w 0 ^ 2 + w 1 ^ 2) +
      (w 0 * (F 0 - D.center 0) + w 1 * (F 1 - D.center 1)) ^ 2 := by
    rw [quadEval2_apply, CentralConic.invQuadForm_eq_of_focus hF]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdot : dotProduct w (WithLp.ofLp (F - D.center)) =
      w 0 * (F 0 - D.center 0) + w 1 * (F 1 - D.center 1) := by
    simp [dotProduct, Fin.sum_univ_two]
  rw [hB, hdot] at hquad
  have hbw : D.beta * (w 0 ^ 2 + w 1 ^ 2) = 0 := by linarith
  have hw0 : w 0 ^ 2 + w 1 ^ 2 = 0 := (mul_eq_zero.mp hbw).resolve_left D.beta_ne_zero
  have hw_zero : w = 0 := by
    ext i
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])
    · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])
  rw [hw_zero, dotProduct_zero] at hr1
  norm_num at hr1

/-- No tangent line to a central conic passes through its center. -/
theorem center_not_mem_of_isTangent {D : CentralConic} {L : AffineSubspace ℝ Plane}
    (hL : D.IsTangent L) : D.center ∉ L := by
  intro hcL
  rw [D.isTangent_iff] at hL
  rcases hL with ⟨r, hrT⟩
  rw [D.isTangentAt_def] at hrT
  rcases hrT with ⟨hrD, _, _, hr_orth⟩
  have hcr := hr_orth D.center hcL
  rw [CentralConic.mem_locus_iff, quadEval2_def] at hrD
  have hneg : WithLp.ofLp (D.center - r) = -WithLp.ofLp (r - D.center) := by
    ext i; simp
  rw [hneg, neg_dotProduct] at hcr
  linarith

end LineTangencyBridge

section ComplexPolynomials

/-- The complex normal-form factor `4 β R² u v + (R² f₀ + star f₀ u v)²`. -/
def ponceletNF (β : ℝ) (R : ℝ) (f₀ : ℂ) (u v : ℂ) : ℂ :=
  4 * (β : ℂ) * (R : ℂ) ^ 2 * u * v + ((R : ℂ) ^ 2 * f₀ + star f₀ * u * v) ^ 2

/-- The complex Poncelet bivariate tangency polynomial `Q(u, v)` in circle-centered coordinates. -/
def ponceletQ (β : ℝ) (R : ℝ) (m f₀ : ℂ) (u v : ℂ) : ℂ :=
  ponceletNF β R f₀ u v - ((R : ℂ) ^ 2 * (u + v) - (R : ℂ) ^ 2 * m - star m * u * v) ^ 2

/-- Leading `v²`-coefficient `A(u)` of `ponceletQ β R m f₀ u v`. -/
def ponceletA (R : ℝ) (m f₀ : ℂ) (u : ℂ) : ℂ :=
  (-(R : ℂ) ^ 2 + (star f₀ + star m) * u) * ((R : ℂ) ^ 2 + (star f₀ - star m) * u)

/-- Linear `v`-coefficient `B(u)` of `ponceletQ β R m f₀ u v`. -/
def ponceletB (β : ℝ) (R : ℝ) (m f₀ : ℂ) (u : ℂ) : ℂ :=
  2 * (R : ℂ) ^ 2 *
    ((R : ℂ) ^ 2 * m + star m * u ^ 2 +
      u * (-(R : ℂ) ^ 2 + 2 * (β : ℂ) + f₀ * star f₀ - m * star m))

/-- Constant `v`-coefficient `C(u)` of `ponceletQ β R m f₀ u v`. -/
def ponceletC (R : ℝ) (m f₀ : ℂ) (u : ℂ) : ℂ :=
  -(R : ℂ) ^ 4 * (u - m - f₀) * (u - m + f₀)

/-- Complex Chapple--Euler defect `(R² - d₊²)(R² - d₋²) - 4 β R²`. -/
def ponceletCE (β : ℝ) (R : ℝ) (m f₀ : ℂ) : ℂ :=
  ((R : ℂ) ^ 2 - (m + f₀) * (star m + star f₀)) *
      ((R : ℂ) ^ 2 - (m - f₀) * (star m - star f₀)) -
    4 * (β : ℂ) * (R : ℂ) ^ 2

theorem ponceletNF_def (β R : ℝ) (f₀ u v : ℂ) :
    ponceletNF β R f₀ u v =
      4 * (β : ℂ) * (R : ℂ) ^ 2 * u * v + ((R : ℂ) ^ 2 * f₀ + star f₀ * u * v) ^ 2 := by rfl

theorem ponceletQ_def (β R : ℝ) (m f₀ u v : ℂ) :
    ponceletQ β R m f₀ u v =
      ponceletNF β R f₀ u v - ((R : ℂ) ^ 2 * (u + v) - (R : ℂ) ^ 2 * m - star m * u * v) ^ 2 :=
  by rfl

theorem ponceletA_def (R : ℝ) (m f₀ u : ℂ) :
    ponceletA R m f₀ u =
      (-(R : ℂ) ^ 2 + (star f₀ + star m) * u) * ((R : ℂ) ^ 2 + (star f₀ - star m) * u) := by rfl

theorem ponceletB_def (β R : ℝ) (m f₀ u : ℂ) :
    ponceletB β R m f₀ u =
      2 * (R : ℂ) ^ 2 *
        ((R : ℂ) ^ 2 * m + star m * u ^ 2 +
          u * (-(R : ℂ) ^ 2 + 2 * (β : ℂ) + f₀ * star f₀ - m * star m)) := by rfl

theorem ponceletC_def (R : ℝ) (m f₀ u : ℂ) :
    ponceletC R m f₀ u = -(R : ℂ) ^ 4 * (u - m - f₀) * (u - m + f₀) := by rfl

theorem ponceletCE_def (β R : ℝ) (m f₀ : ℂ) :
    ponceletCE β R m f₀ =
      ((R : ℂ) ^ 2 - (m + f₀) * (star m + star f₀)) *
          ((R : ℂ) ^ 2 - (m - f₀) * (star m - star f₀)) -
        4 * (β : ℂ) * (R : ℂ) ^ 2 := by rfl

theorem ponceletQ_symm (β : ℝ) (R : ℝ) (m f₀ u v : ℂ) :
    ponceletQ β R m f₀ u v = ponceletQ β R m f₀ v u := by
  simp only [ponceletQ, ponceletNF]
  ring

theorem ponceletQ_eq_quadratic (β : ℝ) (R : ℝ) (m f₀ u v : ℂ) :
    ponceletQ β R m f₀ u v =
      ponceletA R m f₀ u * v ^ 2 + ponceletB β R m f₀ u * v + ponceletC R m f₀ u := by
  simp only [ponceletQ, ponceletNF, ponceletA, ponceletB, ponceletC]
  ring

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

theorem ponceletA_ne_zero_of_ne_focus {R : ℝ} (hR : 0 < R) {m f₀ u : ℂ}
    (hu : u * star u = (R : ℂ) ^ 2) (hp : u ≠ m + f₀) (hm : u ≠ m - f₀) :
    ponceletA R m f₀ u ≠ 0 := by
  have hstar := star_eq_sq_div_of_norm hR hu
  have hu0 := complex_ne_zero_of_mul_star hR hu
  have h1 : -(R : ℂ) ^ 2 + (star f₀ + star m) * u ≠ 0 := by
    intro h
    apply hp
    have hconj : star u = star (m + f₀) := by
      rw [hstar, div_eq_iff hu0, star_add]
      linear_combination -h
    exact star_injective hconj
  have h2 : (R : ℂ) ^ 2 + (star f₀ - star m) * u ≠ 0 := by
    intro h
    apply hm
    have hconj : star u = star (m - f₀) := by
      rw [hstar, div_eq_iff hu0, star_sub]
      linear_combination h
    exact star_injective hconj
  exact mul_ne_zero h1 h2

theorem ponceletC_ne_zero_of_ne_focus {R : ℝ} (hR : 0 < R) {m f₀ u : ℂ}
    (hp : u ≠ m + f₀) (hm : u ≠ m - f₀) : ponceletC R m f₀ u ≠ 0 := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 hR0)) ?_) ?_
  · intro h; apply hp; linear_combination h
  · intro h; apply hm; linear_combination h

theorem ponceletA_star_eq {R : ℝ} (hR : 0 < R) {m f₀ u : ℂ}
    (hu : u * star u = (R : ℂ) ^ 2) :
    u ^ 2 * star (ponceletA R m f₀ u) = ponceletC R m f₀ u := by
  have hstar := star_eq_sq_div_of_norm hR hu
  have hu0 := complex_ne_zero_of_mul_star hR hu
  simp only [ponceletA, ponceletC, star_mul, star_add, star_sub, star_neg, star_pow,
    Complex.star_def, Complex.conj_ofReal]
  have hcc : ∀ z : ℂ, (starRingEnd ℂ) ((starRingEnd ℂ) z) = z := star_star
  rw [hcc f₀, hcc m]
  have hsu' : (starRingEnd ℂ) u = (R : ℂ) ^ 2 / u := hstar
  rw [hsu']
  field_simp [hu0]
  ring

theorem ponceletB_star_eq {β R : ℝ} (hR : 0 < R) {m f₀ u : ℂ}
    (hu : u * star u = (R : ℂ) ^ 2) :
    u ^ 2 * star (ponceletB β R m f₀ u) = (R : ℂ) ^ 2 * ponceletB β R m f₀ u := by
  have hstar := star_eq_sq_div_of_norm hR hu
  have hu0 := complex_ne_zero_of_mul_star hR hu
  simp only [ponceletB, star_mul, star_add, star_sub, star_neg, star_pow,
    Complex.star_def, Complex.conj_ofReal, star_ofNat]
  have hcc : ∀ z : ℂ, (starRingEnd ℂ) ((starRingEnd ℂ) z) = z := star_star
  rw [hcc m, hcc f₀]
  have hsu' : (starRingEnd ℂ) u = (R : ℂ) ^ 2 / u := hstar
  rw [hsu']
  field_simp [hu0]
  ring

theorem ponceletC_star_eq {R : ℝ} (hR : 0 < R) {m f₀ u : ℂ}
    (hu : u * star u = (R : ℂ) ^ 2) :
    u ^ 2 * star (ponceletC R m f₀ u) = (R : ℂ) ^ 4 * ponceletA R m f₀ u := by
  have hA := ponceletA_star_eq (m := m) (f₀ := f₀) hR hu
  have hstar_A : ponceletA R m f₀ u * (star u) ^ 2 = star (ponceletC R m f₀ u) := by
    simpa [star_mul, star_pow, star_star, mul_comm] using congr_arg star hA
  rw [← hstar_A]
  have hu_pow : u ^ 2 * (star u) ^ 2 = (R : ℂ) ^ 4 := by
    calc u ^ 2 * (star u) ^ 2 = (u * star u) ^ 2 := by ring
      _ = ((R : ℂ) ^ 2) ^ 2 := by rw [hu]
      _ = (R : ℂ) ^ 4 := by ring
  calc u ^ 2 * (ponceletA R m f₀ u * (star u) ^ 2)
      = (u ^ 2 * (star u) ^ 2) * ponceletA R m f₀ u := by ring
    _ = (R : ℂ) ^ 4 * ponceletA R m f₀ u := by rw [hu_pow]

private lemma complex_sub_star_div (z : ℂ) : (z - star z) / (2 * Complex.I) = (z.im : ℂ) := by
  have h := Complex.sub_conj z
  have h' : z - star z = 2 * Complex.I * (z.im : ℂ) := by
    have hs : star z = (starRingEnd ℂ) z := rfl
    rw [hs, h]
    push_cast
    ring
  rw [h', mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]

private lemma complex_add_star_div (z : ℂ) : (z + star z) / 2 = (z.re : ℂ) := by
  rw [Complex.star_def, Complex.add_conj]
  push_cast; ring

/-- Real-to-complex evaluation of `quadEval2 D.invQuadForm` and `lc^2` along a circle chord. -/
theorem isTangent_line_iff_ponceletQ {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {O : Plane} {R : ℝ} (hR : 0 < R) {p q : Plane}
    (hp : dist p O = R) (hq : dist q O = R) (hpq : p ≠ q) :
    let u := toC (p - O)
    let v := toC (q - O)
    let m := toC (D.center - O)
    let f₀ := toC (F - D.center)
    D.IsTangent (line[ℝ, p, q]) ↔
      ponceletQ D.beta R m f₀ u v = 0 ∧ ponceletNF D.beta R f₀ u v ≠ 0 := by
  intro u v m f₀
  rw [isTangent_line_iff_invQuadForm D hpq]
  have hu : u * star u = (R : ℂ) ^ 2 := by
    rw [toC_mul_star, ← dist_eq_norm, hp]
  have hv : v * star v = (R : ℂ) ^ 2 := by
    rw [toC_mul_star, ← dist_eq_norm, hq]
  have hu0 := complex_ne_zero_of_mul_star hR hu
  have hv0 := complex_ne_zero_of_mul_star hR hv
  have huv_ne : u - v ≠ 0 := by
    intro h
    apply hpq
    exact sub_left_inj.mp (toC_inj (sub_eq_zero.mp h))
  have hsu := star_eq_sq_div_of_norm hR hu
  have hsv := star_eq_sq_div_of_norm hR hv
  have hB := D.invQuadForm_eq_of_focus hF
  have hn_eval : (quadEval2 D.invQuadForm (chordNormal p q) : ℂ) =
      -(v - u) ^ 2 / (4 * u ^ 2 * v ^ 2) * ponceletNF D.beta R f₀ u v := by
    have hq_real : quadEval2 D.invQuadForm (chordNormal p q) =
        D.beta * ((p 1 - q 1) ^ 2 + (q 0 - p 0) ^ 2) +
          ((p 1 - q 1) * (F 0 - D.center 0) + (q 0 - p 0) * (F 1 - D.center 1)) ^ 2 := by
      rw [quadEval2_apply, hB]
      simp only [chordNormal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hq_real]
    have hdx : (p 1 : ℂ) - (q 1 : ℂ) = (u.im : ℂ) - (v.im : ℂ) := by simp [u, v]
    have hdy : (q 0 : ℂ) - (p 0 : ℂ) = (v.re : ℂ) - (u.re : ℂ) := by simp [u, v]
    have hfx : (F 0 : ℂ) - (D.center 0 : ℂ) = (f₀.re : ℂ) := by simp [f₀]
    have hfy : (F 1 : ℂ) - (D.center 1 : ℂ) = (f₀.im : ℂ) := by simp [f₀]
    push_cast
    rw [hdx, hdy, hfx, hfy, ← complex_sub_star_div u, ← complex_sub_star_div v,
      ← complex_add_star_div u, ← complex_add_star_div v,
      ← complex_add_star_div f₀, ← complex_sub_star_div f₀, hsu, hsv]
    simp only [ponceletNF]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hu0, hv0, Complex.I_ne_zero]
    rw [hI2]
    ring
  have hlc_eval : ((dotProduct (chordNormal p q) (WithLp.ofLp (D.center - p)) : ℝ) : ℂ) ^ 2 =
      -(v - u) ^ 2 / (4 * u ^ 2 * v ^ 2) *
        ((R : ℂ) ^ 2 * (u + v) - (R : ℂ) ^ 2 * m - star m * u * v) ^ 2 := by
    have hdot : dotProduct (chordNormal p q) (WithLp.ofLp (D.center - p)) =
        (p 1 - q 1) * ((D.center 0 - O 0) - (p 0 - O 0)) +
          (q 0 - p 0) * ((D.center 1 - O 1) - (p 1 - O 1)) := by
      simp only [chordNormal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, WithLp.ofLp_sub, Pi.sub_apply]
      ring
    rw [hdot]
    have hdx : (p 1 : ℂ) - (q 1 : ℂ) = (u.im : ℂ) - (v.im : ℂ) := by simp [u, v]
    have hdy : (q 0 : ℂ) - (p 0 : ℂ) = (v.re : ℂ) - (u.re : ℂ) := by simp [u, v]
    have hmx : (D.center 0 : ℂ) - (O 0 : ℂ) = (m.re : ℂ) := by simp [m]
    have hmy : (D.center 1 : ℂ) - (O 1 : ℂ) = (m.im : ℂ) := by simp [m]
    have hpx : (p 0 : ℂ) - (O 0 : ℂ) = (u.re : ℂ) := by simp [u]
    have hpy : (p 1 : ℂ) - (O 1 : ℂ) = (u.im : ℂ) := by simp [u]
    push_cast
    rw [hdx, hdy, hmx, hmy, hpx, hpy, ← complex_sub_star_div u, ← complex_sub_star_div v,
      ← complex_add_star_div u, ← complex_add_star_div v,
      ← complex_add_star_div m, ← complex_sub_star_div m, hsu, hsv]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hu0, hv0, Complex.I_ne_zero]
    rw [hI2]
    ring
  have hfac_ne : -(v - u) ^ 2 / (4 * u ^ 2 * v ^ 2) ≠ 0 := by
    have hvmu : v - u ≠ 0 := fun h ↦ huv_ne (by linear_combination -h)
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hvmu))
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0)) (pow_ne_zero 2 hv0))
  constructor
  · rintro ⟨h1, h2⟩
    have h1c : (quadEval2 D.invQuadForm (chordNormal p q) : ℂ) =
        ((dotProduct (chordNormal p q) (WithLp.ofLp (D.center - p)) : ℝ) : ℂ) ^ 2 := by
      exact_mod_cast h1
    rw [hn_eval, hlc_eval] at h1c
    have hdiff : -(v - u) ^ 2 / (4 * u ^ 2 * v ^ 2) * ponceletQ D.beta R m f₀ u v = 0 := by
      rw [ponceletQ]
      linear_combination h1c
    have h2c : (quadEval2 D.invQuadForm (chordNormal p q) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr h2
    rw [hn_eval] at h2c
    exact ⟨(mul_eq_zero.mp hdiff).resolve_left hfac_ne,
      fun hnf ↦ h2c (by rw [hnf, mul_zero])⟩
  · rintro ⟨hQ, hnf⟩
    have h1c : (quadEval2 D.invQuadForm (chordNormal p q) : ℂ) =
        ((dotProduct (chordNormal p q) (WithLp.ofLp (D.center - p)) : ℝ) : ℂ) ^ 2 := by
      rw [hn_eval, hlc_eval]
      have : ponceletNF D.beta R f₀ u v =
          ((R : ℂ) ^ 2 * (u + v) - (R : ℂ) ^ 2 * m - star m * u * v) ^ 2 := by
        rw [ponceletQ] at hQ
        exact sub_eq_zero.mp hQ
      rw [this]
    have h1 : quadEval2 D.invQuadForm (chordNormal p q) =
        (dotProduct (chordNormal p q) (WithLp.ofLp (D.center - p))) ^ 2 := by
      exact_mod_cast h1c
    have h2 : quadEval2 D.invQuadForm (chordNormal p q) ≠ 0 := by
      intro h0
      have h0c : (quadEval2 D.invQuadForm (chordNormal p q) : ℂ) = 0 := by
        exact_mod_cast h0
      rw [hn_eval] at h0c
      rcases mul_eq_zero.mp h0c with h | h
      · exact hfac_ne h
      · exact hnf h
    exact ⟨h1, h2⟩

end ComplexPolynomials

section DiscriminantAndAlgebra

/-- Discriminant of `ponceletQ` in `v` expressed via the conic exterior-region quantity
`β (q(p) - 1)`. -/
theorem poncelet_discriminant_eq {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {O : Plane} {R : ℝ} (hR : 0 < R) {p : Plane} (hp : dist p O = R) :
    let u := toC (p - O)
    let m := toC (D.center - O)
    let f₀ := toC (F - D.center)
    ponceletB D.beta R m f₀ u ^ 2 - 4 * ponceletA R m f₀ u * ponceletC R m f₀ u =
      -16 * (R : ℂ) ^ 4 * u ^ 2 * (D.alpha : ℂ) *
        ((D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1) : ℝ) : ℂ) := by
  intro u m f₀
  have hu : u * star u = (R : ℂ) ^ 2 := by
    rw [toC_mul_star, ← dist_eq_norm, hp]
  have hu0 := complex_ne_zero_of_mul_star hR hu
  have hsu := star_eq_sq_div_of_norm hR hu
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
    have hfs : f₀ * star f₀ = (((F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2 : ℝ) : ℂ) := by
      rw [show star f₀ = (starRingEnd ℂ) f₀ from rfl, Complex.mul_conj,
        Complex.normSq_apply]
      have hf0 : f₀.re = F 0 - D.center 0 := rfl
      have hf1 : f₀.im = F 1 - D.center 1 := rfl
      rw [hf0, hf1]
      push_cast; ring
    rw [hfs, hc2]
    push_cast; ring
  have hq_real : D.alpha * D.beta *
      (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1) =
      D.alpha * ((p 0 - D.center 0) ^ 2 + (p 1 - D.center 1) ^ 2) -
        ((p 0 - D.center 0) * (F 0 - D.center 0) +
          (p 1 - D.center 1) * (F 1 - D.center 1)) ^ 2 -
        D.alpha * D.beta := by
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
    have hcancel :
        D.alpha * D.beta * ((D.alpha * D.beta)⁻¹ *
          ((p 0 - D.center 0) * ((D.beta + (F 1 - D.center 1) ^ 2) * (p 0 - D.center 0) -
              (F 0 - D.center 0) * (F 1 - D.center 1) * (p 1 - D.center 1)) +
            (p 1 - D.center 1) * (-(F 0 - D.center 0) * (F 1 - D.center 1) * (p 0 - D.center 0) +
              (D.beta + (F 0 - D.center 0) ^ 2) * (p 1 - D.center 1))) - 1) =
        ((p 0 - D.center 0) * ((D.beta + (F 1 - D.center 1) ^ 2) * (p 0 - D.center 0) -
              (F 0 - D.center 0) * (F 1 - D.center 1) * (p 1 - D.center 1)) +
            (p 1 - D.center 1) * (-(F 0 - D.center 0) * (F 1 - D.center 1) * (p 0 - D.center 0) +
              (D.beta + (F 0 - D.center 0) ^ 2) * (p 1 - D.center 1))) -
          D.alpha * D.beta := by
      rw [mul_sub, mul_one, mul_inv_cancel_left₀ hab]
    rw [hcancel]
    linear_combination ((p 0 - D.center 0) ^ 2 + (p 1 - D.center 1) ^ 2) * hc2
  have hz_eq : ((D.alpha * D.beta *
        (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1) : ℝ) : ℂ) =
      (D.beta : ℂ) * ((u - m) * (star u - star m) - (D.beta : ℂ) - f₀ * star f₀) -
        ((u - m) * star f₀ - (star u - star m) * f₀) ^ 2 / 4 := by
    have hzx : ((p 0 - D.center 0 : ℝ) : ℂ) = ((u - m).re : ℂ) := by
      have hre : p 0 - D.center 0 = (u - m).re := by
        simp only [u, m, Complex.sub_re, toC_re, PiLp.sub_apply]
        ring
      rw [hre]
    have hzy : ((p 1 - D.center 1 : ℝ) : ℂ) = ((u - m).im : ℂ) := by
      have him : p 1 - D.center 1 = (u - m).im := by
        simp only [u, m, Complex.sub_im, toC_im, PiLp.sub_apply]
        ring
      rw [him]
    have hfx : ((F 0 - D.center 0 : ℝ) : ℂ) = (f₀.re : ℂ) := by
      have hre : F 0 - D.center 0 = f₀.re := rfl
      rw [hre]
    have hfy : ((F 1 - D.center 1 : ℝ) : ℂ) = (f₀.im : ℂ) := by
      have him : F 1 - D.center 1 = f₀.im := rfl
      rw [him]
    have hzre : (((u - m) + star (u - m)) / 2) = ((u - m).re : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
      push_cast; ring
    have hzim : (((u - m) - star (u - m)) / (2 * Complex.I)) = ((u - m).im : ℂ) := by
      have h := Complex.sub_conj (u - m)
      have h' : (u - m) - star (u - m) = 2 * Complex.I * ((u - m).im : ℂ) := by
        simpa [Complex.star_def, mul_comm, mul_assoc] using h
      rw [h', mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
    have hfre : ((f₀ + star f₀) / 2) = (f₀.re : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
      push_cast; ring
    have hfim : ((f₀ - star f₀) / (2 * Complex.I)) = (f₀.im : ℂ) := by
      have h := Complex.sub_conj f₀
      have h' : f₀ - star f₀ = 2 * Complex.I * (f₀.im : ℂ) := by
        simpa [Complex.star_def, mul_comm, mul_assoc] using h
      rw [h', mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
    have hq_c : ((D.alpha * D.beta *
        (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1) : ℝ) : ℂ) =
        ((D.alpha : ℂ) * (((p 0 - D.center 0 : ℝ) : ℂ) ^ 2 +
            ((p 1 - D.center 1 : ℝ) : ℂ) ^ 2) -
          (((p 0 - D.center 0 : ℝ) : ℂ) * ((F 0 - D.center 0 : ℝ) : ℂ) +
            ((p 1 - D.center 1 : ℝ) : ℂ) * ((F 1 - D.center 1 : ℝ) : ℂ)) ^ 2 -
          (D.alpha : ℂ) * (D.beta : ℂ)) := by
      rw [hq_real]
      push_cast
      ring
    rw [hq_c, hzx, hzy, hfx, hfy, hα_c, ← hzre, ← hzim, ← hfre, ← hfim, star_sub]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hI2]
        _ = 1 := by ring
    field_simp [Complex.I_ne_zero]
    rw [hI2, hI4]
    ring
  have hRHS : -16 * (R : ℂ) ^ 4 * u ^ 2 * (D.alpha : ℂ) *
        ((D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1) : ℝ) : ℂ) =
      -16 * (R : ℂ) ^ 4 * u ^ 2 *
        ((D.beta : ℂ) * ((u - m) * (star u - star m) - (D.beta : ℂ) - f₀ * star f₀) -
          ((u - m) * star f₀ - (star u - star m) * f₀) ^ 2 / 4) := by
    rw [← hz_eq]
    push_cast; ring
  rw [hRHS, hsu]
  simp only [ponceletB, ponceletA, ponceletC]
  field_simp [hu0]
  ring

/-- On `|u| = R`, `A(u) C(u) = R⁴ u² |u - m - f₀|² |u - m + f₀|²`. -/
theorem poncelet_AC_eq {R : ℝ} (hR : 0 < R) (m f₀ : ℂ) {u : ℂ}
    (hu : u * star u = (R : ℂ) ^ 2) :
    ponceletA R m f₀ u * ponceletC R m f₀ u =
      (R : ℂ) ^ 4 * u ^ 2 *
        (((Complex.normSq (u - m - f₀) * Complex.normSq (u - m + f₀) : ℝ)) : ℂ) := by
  have hsu := star_eq_sq_div_of_norm hR hu
  have hu0 := complex_ne_zero_of_mul_star hR hu
  have hn1 : ((Complex.normSq (u - m - f₀) : ℝ) : ℂ) =
      (u - m - f₀) * (star u - star m - star f₀) := by
    rw [← Complex.mul_conj]
    simp [sub_eq_add_neg]
  have hn2 : ((Complex.normSq (u - m + f₀) : ℝ) : ℂ) =
      (u - m + f₀) * (star u - star m + star f₀) := by
    rw [← Complex.mul_conj]
    simp [sub_eq_add_neg]
  push_cast
  rw [hn1, hn2, hsu]
  simp only [ponceletA, ponceletC]
  field_simp [hu0]
  ring

/-- A focus cannot lie in `D.exteriorRegion`. -/
theorem focus_not_mem_exteriorRegion {D : CentralConic} {F : Plane} (hF : D.IsFocus F) :
    F ∉ D.exteriorRegion := by
  rw [CentralConic.mem_exteriorRegion_iff]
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
  have hB := D.invQuadForm_eq_of_focus hF
  have h00 : D.invQuadForm 0 0 = D.beta + (F 0 - D.center 0) ^ 2 := by
    have := congr_fun (congr_fun hB 0) 0; simpa using this
  have h01 : D.invQuadForm 0 1 = (F 0 - D.center 0) * (F 1 - D.center 1) := by
    have := congr_fun (congr_fun hB 0) 1; simpa using this
  have h10 : D.invQuadForm 1 0 = (F 0 - D.center 0) * (F 1 - D.center 1) := by
    have := congr_fun (congr_fun hB 1) 0; simpa using this
  have h11 : D.invQuadForm 1 1 = D.beta + (F 1 - D.center 1) ^ 2 := by
    have := congr_fun (congr_fun hB 1) 1; simpa using this
  have hmat_mul : D.invQuadForm.adjugate.mulVec (WithLp.ofLp (F - D.center)) =
      ![D.beta * (F 0 - D.center 0), D.beta * (F 1 - D.center 1)] := by
    ext i; fin_cases i <;>
      simp [adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11] <;> ring
  have hq : D.alpha * (quadEval2 D.quadForm (WithLp.ofLp (F - D.center))) = D.alpha - D.beta := by
    rw [quadEval2_def, hA_eq, smul_mulVec, dotProduct_smul, smul_eq_mul, hmat_mul]
    simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hq_num :
        D.alpha * ((D.alpha * D.beta)⁻¹ *
          ((F 0 - D.center 0) * (D.beta * (F 0 - D.center 0)) +
            (F 1 - D.center 1) * (D.beta * (F 1 - D.center 1)))) =
        (F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2 := by
      field_simp [D.alpha_ne_zero, D.beta_ne_zero]
    rw [hq_num, hc2]
  have hval : D.alpha * (D.beta * (quadEval2 D.quadForm (WithLp.ofLp (F - D.center)) - 1)) =
      -(D.beta ^ 2) := by
    linear_combination D.beta * hq
  have hneg : -(D.beta ^ 2) < 0 := by
    have := sq_pos_of_ne_zero D.beta_ne_zero
    linarith
  intro hpos
  have := mul_pos D.alpha_pos hpos
  linarith

/-- If `w₁ ≠ w₂` are the two roots of `ponceletQ` at `p ∈ S`, then `|w₁| = |w₂| = R` iff
`p ∈ D.exteriorRegion`. -/
theorem poncelet_roots_on_circle {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {O : Plane} {R : ℝ} (hR : 0 < R) {p : Plane} (hp : dist p O = R)
    (hpF1 : p ≠ F) (hpF2 : p ≠ Equiv.pointReflection D.center F)
    {w₁ w₂ : ℂ} (hw_ne : w₁ ≠ w₂)
    (hw1 : ponceletQ D.beta R (toC (D.center - O)) (toC (F - D.center)) (toC (p - O)) w₁ = 0)
    (hw2 : ponceletQ D.beta R (toC (D.center - O)) (toC (F - D.center)) (toC (p - O)) w₂ = 0) :
    (w₁ * star w₁ = (R : ℂ) ^ 2 ∧ w₂ * star w₂ = (R : ℂ) ^ 2) ↔ p ∈ D.exteriorRegion := by
  let u := toC (p - O)
  let m := toC (D.center - O)
  let f₀ := toC (F - D.center)
  have hu : u * star u = (R : ℂ) ^ 2 := by
    rw [toC_mul_star, ← dist_eq_norm, hp]
  have hu0 := complex_ne_zero_of_mul_star hR hu
  have hup : u ≠ m + f₀ := by
    intro h
    apply hpF1
    have hc : toC (p - O) = toC (F - O) := by
      have : F - O = (D.center - O) + (F - D.center) := by abel
      rw [this, toC_add]
      exact h
    exact sub_left_inj.mp (toC_inj hc)
  have hum : u ≠ m - f₀ := by
    intro h
    apply hpF2
    have hc : toC (p - O) = toC (Equiv.pointReflection D.center F - O) := by
      have : Equiv.pointReflection D.center F - O = (D.center - O) - (F - D.center) := by
        rw [Equiv.pointReflection_apply]; simp [vsub_eq_sub, vadd_eq_add]; abel
      rw [this, toC_sub]
      exact h
    exact sub_left_inj.mp (toC_inj hc)
  let A := ponceletA R m f₀ u
  let B := ponceletB D.beta R m f₀ u
  let C := ponceletC R m f₀ u
  have hA : A ≠ 0 := ponceletA_ne_zero_of_ne_focus hR hu hup hum
  have hC : C ≠ 0 := ponceletC_ne_zero_of_ne_focus hR hup hum
  rw [ponceletQ_eq_quadratic] at hw1 hw2
  have hvieta : w₁ + w₂ = -B / A ∧ w₁ * w₂ = C / A := by
    have hdiff : A * (w₁ - w₂) * (w₁ + w₂ + B / A) = 0 := by
      field_simp [hA]
      linear_combination hw1 - hw2
    have hsum : w₁ + w₂ = -B / A := by
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact absurd (mul_eq_zero.mp h0) (not_or.mpr ⟨hA, sub_ne_zero.mpr hw_ne⟩)
      · exact eq_neg_of_add_eq_zero_left h0 |> fun e ↦ by rw [e, neg_div]
    have hprod_eq : A * (w₁ * w₂ - C / A) = 0 := by
      have h1 : A * w₁ ^ 2 + B * w₁ + C = 0 := hw1
      have h2 : A * (w₁ + w₂) + B = 0 := by
        rw [hsum]; field_simp [hA]; ring
      have hid : A * (w₁ * w₂ - C / A) =
          w₁ * (A * (w₁ + w₂) + B) - (A * w₁ ^ 2 + B * w₁ + C) := by
        field_simp [hA]; ring
      rw [hid, h1, h2, mul_zero, sub_zero]
    have hprod : w₁ * w₂ = C / A :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod_eq).resolve_left hA)
    exact ⟨hsum, hprod⟩
  have hw1_ne : w₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hvieta
    exact div_ne_zero hC hA hvieta.2.symm
  have hw2_ne : w₂ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hvieta
    exact div_ne_zero hC hA hvieta.2.symm
  have hdisc := poncelet_discriminant_eq hF hR hp
  have hAC := poncelet_AC_eq hR m f₀ hu
  have hnorm_pos : 0 < Complex.normSq (u - m - f₀) * Complex.normSq (u - m + f₀) :=
    mul_pos (Complex.normSq_pos.mpr (by intro h; apply hup; linear_combination h))
      (Complex.normSq_pos.mpr (by intro h; apply hum; linear_combination h))
  have hratio_w : (w₁ - w₂) ^ 2 / (w₁ * w₂) = (B ^ 2 - 4 * A * C) / (A * C) := by
    have hsq : (w₁ - w₂) ^ 2 = (w₁ + w₂) ^ 2 - 4 * (w₁ * w₂) := by ring
    rw [hsq, hvieta.1, hvieta.2]
    field_simp [hA, hC]
  have hratio_ext : (B ^ 2 - 4 * A * C) / (A * C) =
      ((-16 * D.alpha * (D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1)) /
        (Complex.normSq (u - m - f₀) * Complex.normSq (u - m + f₀)) : ℝ) : ℂ) := by
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hR4u2 : (R : ℂ) ^ 4 * u ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 4 hR0) (pow_ne_zero 2 hu0)
    have hnp_c : ((Complex.normSq (u - m - f₀) * Complex.normSq (u - m + f₀) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    dsimp [A, B, C]
    rw [hdisc, hAC]
    have hu_def : toC (p - O) = u := rfl
    have hq_eq : quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) =
        quadEval2 D.quadForm (p.ofLp - D.center.ofLp) := rfl
    rw [hu_def, hq_eq]
    push_cast
    field_simp [hR4u2, hnp_c, hR0, hu0]
  constructor
  · rintro ⟨hw1c, hw2c⟩
    have hneg_w : (w₁ - w₂) ^ 2 / (w₁ * w₂) =
        ((-(Complex.normSq (w₁ - w₂) / R ^ 2) : ℝ) : ℂ) := by
      have hw1s := star_eq_sq_div_of_norm hR hw1c
      have hw2s := star_eq_sq_div_of_norm hR hw2c
      have hnm : ((Complex.normSq (w₁ - w₂) : ℝ) : ℂ) = (w₁ - w₂) * (star w₁ - star w₂) := by
        rw [← Complex.mul_conj]; simp only [starRingEnd_apply, star_sub]
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      push_cast
      rw [hnm, hw1s, hw2s]
      field_simp [hw1_ne, hw2_ne, hR0]
      ring
    rw [hratio_w, hratio_ext] at hneg_w
    have hreal := congr_arg Complex.re hneg_w
    simp only [Complex.ofReal_re] at hreal
    have hnm_pos : 0 < Complex.normSq (w₁ - w₂) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hw_ne)
    have hneg_real : -(Complex.normSq (w₁ - w₂) / R ^ 2) < 0 := by
      have : 0 < Complex.normSq (w₁ - w₂) / R ^ 2 := div_pos hnm_pos (sq_pos_of_pos hR)
      linarith
    have hlhs_neg : -16 * D.alpha *
        (D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1)) /
          (Complex.normSq (u - m - f₀) * Complex.normSq (u - m + f₀)) < 0 := by
      linarith [hreal]
    have hnum_neg :
        -16 * D.alpha * (D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1)) < 0 := by
      nlinarith [div_mul_cancel₀ (-16 * D.alpha *
        (D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1))) hnorm_pos.ne']
    rw [CentralConic.mem_exteriorRegion_iff]
    nlinarith [D.alpha_pos]
  · intro hpext
    rw [CentralConic.mem_exteriorRegion_iff] at hpext
    have hconj_root : ∀ w : ℂ, w ≠ 0 → A * w ^ 2 + B * w + C = 0 →
        A * ((R : ℂ) ^ 2 / star w) ^ 2 + B * ((R : ℂ) ^ 2 / star w) + C = 0 := by
      intro w hw0 hQw
      have hstar_eq : star (A * w ^ 2 + B * w + C) = 0 := by rw [hQw, star_zero]
      simp only [star_add, star_mul, star_pow] at hstar_eq
      have hmul : u ^ 2 * (star A * (star w) ^ 2 + star B * star w + star C) = 0 := by
        have hreord : star A * (star w) ^ 2 + star B * star w + star C =
            star w ^ 2 * star A + star w * star B + star C := by ring
        rw [hreord, hstar_eq, mul_zero]
      have hAs : u ^ 2 * star A = C := ponceletA_star_eq hR hu
      have hBs : u ^ 2 * star B = (R : ℂ) ^ 2 * B := ponceletB_star_eq hR hu
      have hCs : u ^ 2 * star C = (R : ℂ) ^ 4 * A := ponceletC_star_eq hR hu
      have hcomb : C * (star w) ^ 2 + (R : ℂ) ^ 2 * B * star w + (R : ℂ) ^ 4 * A = 0 := by
        calc C * (star w) ^ 2 + (R : ℂ) ^ 2 * B * star w + (R : ℂ) ^ 4 * A
            = (u ^ 2 * star A) * (star w) ^ 2 + (u ^ 2 * star B) * star w +
                (u ^ 2 * star C) := by rw [hAs, hBs, hCs]
          _ = u ^ 2 * (star A * (star w) ^ 2 + star B * star w + star C) := by ring
          _ = 0 := hmul
      have hsw0 : star w ≠ 0 := star_ne_zero.mpr hw0
      field_simp [hsw0]
      linear_combination hcomb
    have htilde1 := hconj_root w₁ hw1_ne hw1
    have htilde1_cases : (R : ℂ) ^ 2 / star w₁ = w₁ ∨ (R : ℂ) ^ 2 / star w₁ = w₂ := by
      have hfac : A * ((R : ℂ) ^ 2 / star w₁ - w₁) * ((R : ℂ) ^ 2 / star w₁ - w₂) = 0 := by
        have h1 : w₁ + w₂ = -B / A := hvieta.1
        have h2 : w₁ * w₂ = C / A := hvieta.2
        field_simp [hA] at h1 h2 ⊢
        linear_combination htilde1 - ((R : ℂ) ^ 2 / star w₁) * h1 + h2
      rcases mul_eq_zero.mp hfac with h0 | h0
      · left; exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hA)
      · right; exact sub_eq_zero.mp h0
    rcases htilde1_cases with ht1 | ht1
    · have hw1_circ : w₁ * star w₁ = (R : ℂ) ^ 2 := by
        have hsw0 : star w₁ ≠ 0 := star_ne_zero.mpr hw1_ne
        have hmul : (R : ℂ) ^ 2 = w₁ * star w₁ := (div_eq_iff hsw0).mp ht1
        exact hmul.symm
      have htilde2 := hconj_root w₂ hw2_ne hw2
      have htilde2_cases : (R : ℂ) ^ 2 / star w₂ = w₁ ∨ (R : ℂ) ^ 2 / star w₂ = w₂ := by
        have hfac : A * ((R : ℂ) ^ 2 / star w₂ - w₁) * ((R : ℂ) ^ 2 / star w₂ - w₂) = 0 := by
          have h1 : w₁ + w₂ = -B / A := hvieta.1
          have h2 : w₁ * w₂ = C / A := hvieta.2
          field_simp [hA] at h1 h2 ⊢
          linear_combination htilde2 - ((R : ℂ) ^ 2 / star w₂) * h1 + h2
        rcases mul_eq_zero.mp hfac with h0 | h0
        · left; exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hA)
        · right; exact sub_eq_zero.mp h0
      rcases htilde2_cases with ht2 | ht2
      · exfalso
        have hsw1 : star w₁ = (R : ℂ) ^ 2 / w₁ := star_eq_sq_div_of_norm hR hw1_circ
        have hsw2 : star w₂ = (R : ℂ) ^ 2 / w₁ := by
          have hsw0 : star w₂ ≠ 0 := star_ne_zero.mpr hw2_ne
          have hmul : (R : ℂ) ^ 2 = w₁ * star w₂ := (div_eq_iff hsw0).mp ht2
          exact eq_div_of_mul_eq hw1_ne (by linear_combination -hmul)
        exact hw_ne (star_injective (hsw1.trans hsw2.symm))
      · have hw2_circ : w₂ * star w₂ = (R : ℂ) ^ 2 := by
          have hsw0 : star w₂ ≠ 0 := star_ne_zero.mpr hw2_ne
          have hmul : (R : ℂ) ^ 2 = w₂ * star w₂ := (div_eq_iff hsw0).mp ht2
          exact hmul.symm
        exact ⟨hw1_circ, hw2_circ⟩
    · exfalso
      have hw2_eq : w₂ = (R : ℂ) ^ 2 / star w₁ := ht1.symm
      have hratio_pos : (w₁ - w₂) ^ 2 / (w₁ * w₂) =
          (((Complex.normSq w₁ - R ^ 2) ^ 2 / (R ^ 2 * Complex.normSq w₁) : ℝ) : ℂ) := by
        have hsw0 : star w₁ ≠ 0 := star_ne_zero.mpr hw1_ne
        have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
        have hn : ((Complex.normSq w₁ : ℝ) : ℂ) = w₁ * star w₁ := (Complex.mul_conj w₁).symm
        push_cast
        rw [hn, hw2_eq]
        field_simp [hw1_ne, hsw0, hR0]
      rw [hratio_w, hratio_ext] at hratio_pos
      have hreal := congr_arg Complex.re hratio_pos
      simp only [Complex.ofReal_re] at hreal
      have hnw : 0 < Complex.normSq w₁ := Complex.normSq_pos.mpr hw1_ne
      have hnn : 0 ≤ (Complex.normSq w₁ - R ^ 2) ^ 2 / (R ^ 2 * Complex.normSq w₁) := by
        positivity
      have hneg_rhs : -16 * D.alpha *
          (D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1)) /
            (Complex.normSq (u - m - f₀) * Complex.normSq (u - m + f₀)) < 0 :=
        div_neg_of_neg_of_pos (by nlinarith [D.alpha_pos]) hnorm_pos
      linarith

/-- Symmetric polynomial division identity for `ponceletQ w₁ w₂`:
when `w₁ + w₂ = -B(u)/A(u)` and `w₁ w₂ = C(u)/A(u)`, `A(u)² Q(w₁, w₂) = R⁴ CE Q(u, u)`. -/
theorem poncelet_vieta_Q_division (β R : ℝ) (m f₀ u w₁ w₂ : ℂ)
    (hsum : ponceletA R m f₀ u * (w₁ + w₂) + ponceletB β R m f₀ u = 0)
    (hprod : ponceletA R m f₀ u * (w₁ * w₂) - ponceletC R m f₀ u = 0) :
    ponceletA R m f₀ u ^ 2 * ponceletQ β R m f₀ w₁ w₂ =
      (R : ℂ) ^ 4 * ponceletCE β R m f₀ * ponceletQ β R m f₀ u u := by
  let A := ponceletA R m f₀ u
  let B := ponceletB β R m f₀ u
  let C := ponceletC R m f₀ u
  have hS : A * (w₁ + w₂) = -B := eq_neg_of_add_eq_zero_left hsum
  have hP : A * (w₁ * w₂) = C := sub_eq_zero.mp hprod
  have hQ12 : A ^ 2 * ponceletQ β R m f₀ w₁ w₂ =
      4 * (β : ℂ) * (R : ℂ) ^ 2 * (A * C) + ((R : ℂ) ^ 2 * f₀ * A + star f₀ * C) ^ 2 -
        ((R : ℂ) ^ 2 * (-B) - (R : ℂ) ^ 2 * m * A - star m * C) ^ 2 := by
    simp only [ponceletQ, ponceletNF]
    rw [← hS, ← hP]
    ring
  rw [hQ12]
  dsimp [A, B, C, ponceletA, ponceletB, ponceletC, ponceletCE, ponceletQ, ponceletNF]
  ring

/-- Orthocenter division identity: when `w₁ + w₂ = -B(u)/A(u)`, `w₁ w₂ = C(u)/A(u)`,
`|u| = R`, and `H = u + w₁ + w₂`, `ponceletCE = 0` forces `|H - 2m|² = d₊² d₋² / R²`. -/
theorem poncelet_vieta_orthocenter_division {β R : ℝ} (hR : 0 < R) (m f₀ u w₁ w₂ : ℂ)
    (hu : u * star u = (R : ℂ) ^ 2)
    (hsum : ponceletA R m f₀ u * (w₁ + w₂) + ponceletB β R m f₀ u = 0)
    (hstar_sum : ponceletC R m f₀ u * (star w₁ + star w₂) +
      (R : ℂ) ^ 2 * ponceletB β R m f₀ u = 0) :
    u * ponceletA R m f₀ u * ponceletC R m f₀ u * (R : ℂ) ^ 2 *
      (((u + w₁ + w₂ - 2 * m) * (star u + star w₁ + star w₂ - 2 * star m)) -
        ((m + f₀) * (star m + star f₀) * ((m - f₀) * (star m - star f₀))) / (R : ℂ) ^ 2) =
      (R : ℂ) ^ 4 * u * ponceletCE β R m f₀ *
        ((R : ℂ) ^ 4 * f₀ ^ 2 - (R : ℂ) ^ 4 * m ^ 2 + (R : ℂ) ^ 4 * u ^ 2 -
          4 * (R : ℂ) ^ 2 * (β : ℂ) * u ^ 2 - 2 * (R : ℂ) ^ 2 * f₀ ^ 2 * star m * u -
          2 * (R : ℂ) ^ 2 * f₀ * star f₀ * u ^ 2 + 2 * (R : ℂ) ^ 2 * m ^ 2 * star m * u -
          2 * (R : ℂ) ^ 2 * m * star m * u ^ 2 - f₀ ^ 2 * (star f₀) ^ 2 * u ^ 2 +
          f₀ ^ 2 * (star m) ^ 2 * u ^ 2 + (star f₀) ^ 2 * m ^ 2 * u ^ 2 -
          2 * (star f₀) ^ 2 * m * u ^ 3 + (star f₀) ^ 2 * u ^ 4 - m ^ 2 * (star m) ^ 2 * u ^ 2 +
          2 * m * (star m) ^ 2 * u ^ 3 - (star m) ^ 2 * u ^ 4) := by
  let A := ponceletA R m f₀ u
  let B := ponceletB β R m f₀ u
  let C := ponceletC R m f₀ u
  have hS : A * (w₁ + w₂) = -B := eq_neg_of_add_eq_zero_left hsum
  have hSC : C * (star w₁ + star w₂) = -(R : ℂ) ^ 2 * B := by
    linear_combination hstar_sum
  have hstar_u := star_eq_sq_div_of_norm hR hu
  have hu0 := complex_ne_zero_of_mul_star hR hu
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hLHS :
      u * A * C * (R : ℂ) ^ 2 *
        (((u + w₁ + w₂ - 2 * m) * (star u + star w₁ + star w₂ - 2 * star m)) -
          ((m + f₀) * (star m + star f₀) * ((m - f₀) * (star m - star f₀))) / (R : ℂ) ^ 2) =
        (R : ℂ) ^ 2 * (A * u - B - 2 * m * A) *
            ((R : ℂ) ^ 2 * C - (R : ℂ) ^ 2 * u * B - 2 * star m * u * C) -
          (m + f₀) * (star m + star f₀) * ((m - f₀) * (star m - star f₀)) * u * A * C := by
    rw [hstar_u]
    have h1 : A * (u + w₁ + w₂ - 2 * m) = A * u - B - 2 * m * A := by
      calc A * (u + w₁ + w₂ - 2 * m)
          = A * u + A * (w₁ + w₂) - 2 * m * A := by ring
        _ = A * u - B - 2 * m * A := by rw [hS]; ring
    have h2 : u * C * ((R : ℂ) ^ 2 / u + (star w₁ + star w₂) - 2 * star m) =
        (R : ℂ) ^ 2 * C - (R : ℂ) ^ 2 * u * B - 2 * star m * u * C := by
      have huC : u * C * ((R : ℂ) ^ 2 / u) = (R : ℂ) ^ 2 * C := by
        field_simp [hu0]
      calc u * C * ((R : ℂ) ^ 2 / u + (star w₁ + star w₂) - 2 * star m)
          = u * C * ((R : ℂ) ^ 2 / u) + u * (C * (star w₁ + star w₂)) - 2 * star m * u * C := by
              ring
        _ = (R : ℂ) ^ 2 * C - (R : ℂ) ^ 2 * u * B - 2 * star m * u * C := by
              rw [huC, hSC]; ring
    have hprod_left :
        u * A * C *
            ((u + w₁ + w₂ - 2 * m) * ((R : ℂ) ^ 2 / u + (star w₁ + star w₂) - 2 * star m)) =
          (A * u - B - 2 * m * A) *
            ((R : ℂ) ^ 2 * C - (R : ℂ) ^ 2 * u * B - 2 * star m * u * C) := by
      calc u * A * C *
            ((u + w₁ + w₂ - 2 * m) * ((R : ℂ) ^ 2 / u + (star w₁ + star w₂) - 2 * star m))
          = (A * (u + w₁ + w₂ - 2 * m)) *
              (u * C * ((R : ℂ) ^ 2 / u + (star w₁ + star w₂) - 2 * star m)) := by ring
        _ = (A * u - B - 2 * m * A) *
              ((R : ℂ) ^ 2 * C - (R : ℂ) ^ 2 * u * B - 2 * star m * u * C) := by rw [h1, h2]
    have hR2_mul :
        (R : ℂ) ^ 2 *
          (((m + f₀) * (star m + star f₀) * ((m - f₀) * (star m - star f₀))) / (R : ℂ) ^ 2) =
          (m + f₀) * (star m + star f₀) * ((m - f₀) * (star m - star f₀)) := by
      field_simp [hR0]
    calc u * A * C * (R : ℂ) ^ 2 *
          (((u + w₁ + w₂ - 2 * m) * ((R : ℂ) ^ 2 / u + star w₁ + star w₂ - 2 * star m)) -
            ((m + f₀) * (star m + star f₀) * ((m - f₀) * (star m - star f₀))) / (R : ℂ) ^ 2)
        = (R : ℂ) ^ 2 * (u * A * C * ((u + w₁ + w₂ - 2 * m) *
              ((R : ℂ) ^ 2 / u + (star w₁ + star w₂) - 2 * star m))) -
            u * A * C * ((R : ℂ) ^ 2 * (((m + f₀) * (star m + star f₀) *
              ((m - f₀) * (star m - star f₀))) / (R : ℂ) ^ 2)) := by ring
      _ = (R : ℂ) ^ 2 * (A * u - B - 2 * m * A) *
            ((R : ℂ) ^ 2 * C - (R : ℂ) ^ 2 * u * B - 2 * star m * u * C) -
            (m + f₀) * (star m + star f₀) * ((m - f₀) * (star m - star f₀)) * u * A * C := by
              rw [hprod_left, hR2_mul]; ring
  rw [hLHS]
  dsimp [A, B, C, ponceletA, ponceletB, ponceletC, ponceletCE]
  ring

end DiscriminantAndAlgebra

end Papers.arxiv_2603_28822
