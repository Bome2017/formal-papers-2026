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

public import Papers.arxiv_2603_28822.ExtremalAreas

/-!
# Section 7: Tangency-Point Ratios for Extremal Poncelet Triangles

Formalizes the coordinate-free Joachimsthal tangency-point ratio identity and Theorems 7.3
(`thm:7.3`) and 7.4 (`thm:7.4`) of `arXiv:2603.28822v1` under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2603.28822v1`): Section 7 (`thm:7.3`,
  `thm:7.4`).
* Note: the source proof of `thm:7.3`(b) contains a sign/formula typo in the displayed coordinates
  of $B$ and $C$, whereas the theorem statement itself is completely valid and proved here without
  modification.
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace
open scoped RealInnerProductSpace

section JoachimsthalRatio

private lemma mem_polarLine_of_isTangentAt {D : CentralConic} {P_tan x : Plane}
    {L : AffineSubspace ℝ Plane} (hTan : D.IsTangentAt P_tan L) (hx : x ∈ L) :
    dotProduct (WithLp.ofLp (x - D.center))
      (D.quadForm.mulVec (WithLp.ofLp (P_tan - D.center))) = 1 := by
  rw [CentralConic.isTangentAt_def] at hTan
  have hloc := (CentralConic.mem_locus_iff D P_tan).mp hTan.1
  rw [quadEval2_def] at hloc
  have horth := hTan.2.2.2 x hx
  have hsub : WithLp.ofLp (x - D.center) =
      WithLp.ofLp (x - P_tan) + WithLp.ofLp (P_tan - D.center) := by
    ext i; simp
  rw [hsub, add_dotProduct, horth, hloc, zero_add]

private lemma not_mem_locus_of_mem_exteriorRegion {D : CentralConic} {p : Plane}
    (hp : p ∈ D.exteriorRegion) : p ∉ D.locus := by
  rw [CentralConic.mem_exteriorRegion_iff] at hp
  intro hloc
  rw [CentralConic.mem_locus_iff] at hloc
  rw [hloc, sub_self, mul_zero] at hp
  exact lt_irrefl 0 hp

private lemma quadForm_dot_symm (D : CentralConic) (u v : Fin 2 → ℝ) :
    dotProduct u (D.quadForm.mulVec v) = dotProduct v (D.quadForm.mulVec u) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, D.quadForm_symm_entry]
  ring

/-- Coordinate-free Joachimsthal tangency-point ratio: if `line[ℝ, A, B]` is tangent to a central
conic `D` at `P_tan` with `A ≠ B` and `B ∉ D.locus`, then `|A P_tan| / |P_tan B| = |S_AB / S_BB|`,
holding uniformly whether `P_tan` lies inside or outside the segment `AB`. -/
theorem dist_tangency_ratio_eq_abs_joachimsthal
    {D : CentralConic} {A B P_tan : Plane}
    (hAB : A ≠ B) (hB : B ∉ D.locus)
    (hTan : D.IsTangentAt P_tan line[ℝ, A, B]) :
    dist A P_tan / dist P_tan B =
      |(dotProduct (WithLp.ofLp (A - D.center))
          (D.quadForm.mulVec (WithLp.ofLp (B - D.center))) - 1) /
        (quadEval2 D.quadForm (WithLp.ofLp (B - D.center)) - 1)| := by
  have hP_mem : P_tan ∈ line[ℝ, A, B] := by
    rw [CentralConic.isTangentAt_def] at hTan; exact hTan.2.1
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hP_mem
  have hB_pol : dotProduct (WithLp.ofLp (B - D.center))
      (D.quadForm.mulVec (WithLp.ofLp (P_tan - D.center))) = 1 :=
    mem_polarLine_of_isTangentAt hTan (right_mem_affineSpan_pair ℝ A B)
  have hP_sub : P_tan - D.center = (1 - t) • (A - D.center) + t • (B - D.center) := by
    rw [← ht, AffineMap.lineMap_apply_module]; module
  have hP_ofLp : WithLp.ofLp (P_tan - D.center) =
      (1 - t) • WithLp.ofLp (A - D.center) + t • WithLp.ofLp (B - D.center) := by
    rw [hP_sub]; ext i; simp
  set S_AB := dotProduct (WithLp.ofLp (A - D.center))
    (D.quadForm.mulVec (WithLp.ofLp (B - D.center))) - 1
  set S_BB := quadEval2 D.quadForm (WithLp.ofLp (B - D.center)) - 1
  have hSBB_ne : S_BB ≠ 0 := by
    intro h0
    apply hB
    rw [CentralConic.mem_locus_iff]
    linarith
  have h1mt_ne : 1 - t ≠ 0 := by
    intro h0
    have ht1 : t = 1 := by linarith
    have hPB : P_tan = B := by rw [← ht, ht1, AffineMap.lineMap_apply_one]
    rw [CentralConic.isTangentAt_def] at hTan
    exact hB (hPB ▸ hTan.1)
  have hlin : (1 - t) * S_AB + t * S_BB = 0 := by
    rw [hP_ofLp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      quadForm_dot_symm D (WithLp.ofLp (B - D.center)) (WithLp.ofLp (A - D.center))] at hB_pol
    have hBB : dotProduct (WithLp.ofLp (B - D.center))
        (D.quadForm.mulVec (WithLp.ofLp (B - D.center))) = S_BB + 1 := by
      dsimp only [S_BB]; rw [quadEval2_def]; ring
    have hAB_eq : dotProduct (WithLp.ofLp (A - D.center))
        (D.quadForm.mulVec (WithLp.ofLp (B - D.center))) = S_AB + 1 := by
      dsimp only [S_AB]; ring
    rw [hBB, hAB_eq] at hB_pol
    linarith
  have hratio_t : t / (1 - t) = -S_AB / S_BB := by
    field_simp [h1mt_ne, hSBB_ne]
    linarith
  have hdAP : dist A P_tan = |t| * dist A B := by
    rw [dist_comm, dist_eq_norm, ← ht, AffineMap.lineMap_apply_module]
    have h1 : (1 - t) • A + t • B - A = t • (B - A) := by module
    rw [h1, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
  have hdPB : dist P_tan B = |1 - t| * dist A B := by
    rw [dist_comm, dist_eq_norm, ← ht, AffineMap.lineMap_apply_module]
    have h1 : B - ((1 - t) • A + t • B) = (1 - t) • (B - A) := by module
    rw [h1, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
  have hdAB_ne : dist A B ≠ 0 := dist_ne_zero.mpr hAB
  rw [hdAP, hdPB, mul_div_mul_right _ _ hdAB_ne, ← abs_div, hratio_t, neg_div, abs_neg]

end JoachimsthalRatio

section FocalFrame

private noncomputable def frameE1 (D : CentralConic) (F : Plane) : Plane :=
  D.linearEccentricity⁻¹ • (F - D.center)

private noncomputable def frameE2 (D : CentralConic) (F : Plane) : Plane :=
  pt (-(frameE1 D F 1)) (frameE1 D F 0)

private lemma frameE1_norm_sq {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) :
    frameE1 D F 0 ^ 2 + frameE1 D F 1 ^ 2 = 1 := by
  have hd : dist F D.center ^ 2 = D.linearEccentricity ^ 2 := by rw [D.dist_focus_center hF]
  rw [dist_sq_plane_eq] at hd
  have h0 : frameE1 D F 0 = D.linearEccentricity⁻¹ * (F 0 - D.center 0) := by
    simp [frameE1]
  have h1 : frameE1 D F 1 = D.linearEccentricity⁻¹ * (F 1 - D.center 1) := by
    simp [frameE1]
  rw [h0, h1]
  have hcne : D.linearEccentricity ≠ 0 := hc.ne'
  field_simp [hcne]
  linarith

private lemma frame_inner_e1_e1 {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) :
    ⟪frameE1 D F, frameE1 D F⟫ = 1 := by
  rw [inner_plane_eq]; nlinarith [frameE1_norm_sq hF hc]

private lemma frame_inner_e2_e2 {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) :
    ⟪frameE2 D F, frameE2 D F⟫ = 1 := by
  rw [inner_plane_eq]; simp only [frameE2, pt_apply_zero, pt_apply_one]
  nlinarith [frameE1_norm_sq hF hc]

private lemma frame_inner_e1_e2 (D : CentralConic) (F : Plane) :
    ⟪frameE1 D F, frameE2 D F⟫ = 0 := by
  rw [inner_plane_eq]; simp only [frameE2, pt_apply_zero, pt_apply_one]; ring

private lemma frame_expand {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (u : Plane) :
    u = ⟪u, frameE1 D F⟫ • frameE1 D F + ⟪u, frameE2 D F⟫ • frameE2 D F := by
  have h1 := frameE1_norm_sq hF hc
  apply plane_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_plane_eq, frameE2,
      pt_apply_zero, pt_apply_one]
    linear_combination -u 0 * h1
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_plane_eq, frameE2,
      pt_apply_zero, pt_apply_one]
    linear_combination -u 1 * h1

private lemma frame_dist_sq {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (p q : Plane) :
    dist p q ^ 2 =
      (⟪p - D.center, frameE1 D F⟫ - ⟪q - D.center, frameE1 D F⟫) ^ 2 +
        (⟪p - D.center, frameE2 D F⟫ - ⟪q - D.center, frameE2 D F⟫) ^ 2 := by
  have h1 := frameE1_norm_sq hF hc
  rw [dist_sq_plane_eq]
  simp only [inner_plane_eq, PiLp.sub_apply, frameE2, pt_apply_zero, pt_apply_one]
  have hid :
      ((p 0 - D.center 0) * frameE1 D F 0 + (p 1 - D.center 1) * frameE1 D F 1 -
        ((q 0 - D.center 0) * frameE1 D F 0 + (q 1 - D.center 1) * frameE1 D F 1)) ^ 2 +
      ((p 0 - D.center 0) * -frameE1 D F 1 + (p 1 - D.center 1) * frameE1 D F 0 -
        ((q 0 - D.center 0) * -frameE1 D F 1 + (q 1 - D.center 1) * frameE1 D F 0)) ^ 2 =
      ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * (frameE1 D F 0 ^ 2 + frameE1 D F 1 ^ 2) := by ring
  rw [hid, h1, mul_one]

private lemma frame_focus_coords {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) :
    ⟪F - D.center, frameE1 D F⟫ = D.linearEccentricity ∧ ⟪F - D.center, frameE2 D F⟫ = 0 := by
  have hF_eq : F - D.center = D.linearEccentricity • frameE1 D F := by
    simp [frameE1, smul_smul, mul_inv_cancel₀ hc.ne']
  rw [hF_eq, inner_smul_left, inner_smul_left, frame_inner_e1_e1 hF hc, frame_inner_e1_e2]
  simp

private lemma frame_invQuadForm_mulVec_e1 {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) :
    D.invQuadForm.mulVec (WithLp.ofLp (frameE1 D F)) =
      D.alpha • WithLp.ofLp (frameE1 D F) := by
  have h1 := frameE1_norm_sq hF hc
  have hF0 : F 0 - D.center 0 = D.linearEccentricity * frameE1 D F 0 := by
    simp [frameE1, mul_inv_cancel_left₀ hc.ne']
  have hF1 : F 1 - D.center 1 = D.linearEccentricity * frameE1 D F 1 := by
    simp [frameE1, mul_inv_cancel_left₀ hc.ne']
  have hα := D.alpha_eq_beta_add_linearEccentricity_sq
  ext i
  rw [D.invQuadForm_eq_of_focus hF]
  fin_cases i
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.mk_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hF0, hF1]
    linear_combination -frameE1 D F 0 * hα + D.linearEccentricity ^ 2 * frameE1 D F 0 * h1
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hF0, hF1]
    linear_combination -frameE1 D F 1 * hα + D.linearEccentricity ^ 2 * frameE1 D F 1 * h1

private lemma frame_invQuadForm_mulVec_e2 {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) :
    D.invQuadForm.mulVec (WithLp.ofLp (frameE2 D F)) =
      D.beta • WithLp.ofLp (frameE2 D F) := by
  have hF0 : F 0 - D.center 0 = D.linearEccentricity * frameE1 D F 0 := by
    simp [frameE1, mul_inv_cancel_left₀ hc.ne']
  have hF1 : F 1 - D.center 1 = D.linearEccentricity * frameE1 D F 1 := by
    simp [frameE1, mul_inv_cancel_left₀ hc.ne']
  ext i
  rw [D.invQuadForm_eq_of_focus hF]
  fin_cases i
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.mk_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, frameE2,
      pt_apply_zero, pt_apply_one, hF0, hF1]
    ring
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, frameE2,
      pt_apply_zero, pt_apply_one, hF0, hF1]
    ring

private lemma frame_quadForm_mulVec_e1 {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) :
    D.quadForm.mulVec (WithLp.ofLp (frameE1 D F)) =
      D.alpha⁻¹ • WithLp.ofLp (frameE1 D F) := by
  have h := congr_arg D.quadForm.mulVec (frame_invQuadForm_mulVec_e1 hF hc)
  rw [Matrix.mulVec_mulVec, D.mul_invQuadForm, Matrix.one_mulVec, Matrix.mulVec_smul] at h
  have h2 := congr_arg (D.alpha⁻¹ • ·) h.symm
  rw [smul_smul, inv_mul_cancel₀ D.alpha_ne_zero, one_smul] at h2
  exact h2

private lemma frame_quadForm_mulVec_e2 {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) :
    D.quadForm.mulVec (WithLp.ofLp (frameE2 D F)) =
      D.beta⁻¹ • WithLp.ofLp (frameE2 D F) := by
  have h := congr_arg D.quadForm.mulVec (frame_invQuadForm_mulVec_e2 hF hc)
  rw [Matrix.mulVec_mulVec, D.mul_invQuadForm, Matrix.one_mulVec, Matrix.mulVec_smul] at h
  have h2 := congr_arg (D.beta⁻¹ • ·) h.symm
  rw [smul_smul, inv_mul_cancel₀ D.beta_ne_zero, one_smul] at h2
  exact h2

private lemma frame_dot_quadForm {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (u v : Plane) :
    dotProduct (WithLp.ofLp u) (D.quadForm.mulVec (WithLp.ofLp v)) =
      ⟪u, frameE1 D F⟫ * ⟪v, frameE1 D F⟫ / D.alpha +
        ⟪u, frameE2 D F⟫ * ⟪v, frameE2 D F⟫ / D.beta := by
  have hu : WithLp.ofLp u =
      ⟪u, frameE1 D F⟫ • WithLp.ofLp (frameE1 D F) +
        ⟪u, frameE2 D F⟫ • WithLp.ofLp (frameE2 D F) := by
    conv_lhs => rw [frame_expand hF hc u]
    ext i; simp
  have hv : WithLp.ofLp v =
      ⟪v, frameE1 D F⟫ • WithLp.ofLp (frameE1 D F) +
        ⟪v, frameE2 D F⟫ • WithLp.ofLp (frameE2 D F) := by
    conv_lhs => rw [frame_expand hF hc v]
    ext i; simp
  have hd11 : dotProduct (WithLp.ofLp (frameE1 D F)) (WithLp.ofLp (frameE1 D F)) = 1 := by
    have h := frame_inner_e1_e1 hF hc
    rw [inner_plane_eq] at h
    simpa [dotProduct, Fin.sum_univ_two] using h
  have hd22 : dotProduct (WithLp.ofLp (frameE2 D F)) (WithLp.ofLp (frameE2 D F)) = 1 := by
    have h := frame_inner_e2_e2 hF hc
    rw [inner_plane_eq] at h
    simpa [dotProduct, Fin.sum_univ_two] using h
  have hd12 : dotProduct (WithLp.ofLp (frameE1 D F)) (WithLp.ofLp (frameE2 D F)) = 0 := by
    have h := frame_inner_e1_e2 D F
    rw [inner_plane_eq] at h
    simpa [dotProduct, Fin.sum_univ_two] using h
  have hd21 : dotProduct (WithLp.ofLp (frameE2 D F)) (WithLp.ofLp (frameE1 D F)) = 0 := by
    rw [dotProduct_comm, hd12]
  rw [hu, hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    frame_quadForm_mulVec_e1 hF hc, frame_quadForm_mulVec_e2 hF hc]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hd11, hd22, hd12, hd21]
  ring

private lemma frame_quadEval2 {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (u : Plane) :
    quadEval2 D.quadForm (WithLp.ofLp u) =
      ⟪u, frameE1 D F⟫ ^ 2 / D.alpha + ⟪u, frameE2 D F⟫ ^ 2 / D.beta := by
  rw [quadEval2_def, frame_dot_quadForm hF hc]; ring

private lemma frame_dual_conic_eq {D : CentralConic} {F P Q : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (hTan : D.IsTangent line[ℝ, P, Q]) :
    let xP := ⟪P - D.center, frameE1 D F⟫
    let yP := ⟪P - D.center, frameE2 D F⟫
    let xQ := ⟪Q - D.center, frameE1 D F⟫
    let yQ := ⟪Q - D.center, frameE2 D F⟫
    D.alpha * (yQ - yP) ^ 2 + D.beta * (xQ - xP) ^ 2 = (xP * yQ - yP * xQ) ^ 2 := by
  intro xP yP xQ yQ
  obtain ⟨P_tan, hPtan⟩ := (CentralConic.isTangent_iff D _).mp hTan
  have hloc : ⟪P_tan - D.center, frameE1 D F⟫ ^ 2 / D.alpha +
      ⟪P_tan - D.center, frameE2 D F⟫ ^ 2 / D.beta = 1 := by
    rw [← frame_quadEval2 hF hc, ← CentralConic.mem_locus_iff]
    rw [CentralConic.isTangentAt_def] at hPtan; exact hPtan.1
  have hP := mem_polarLine_of_isTangentAt hPtan (left_mem_affineSpan_pair ℝ P Q)
  have hQ := mem_polarLine_of_isTangentAt hPtan (right_mem_affineSpan_pair ℝ P Q)
  rw [frame_dot_quadForm hF hc] at hP hQ
  set u := ⟪P_tan - D.center, frameE1 D F⟫ / D.alpha
  set v := ⟪P_tan - D.center, frameE2 D F⟫ / D.beta
  have hP' : xP * u + yP * v = 1 := by
    have : xP * ⟪P_tan - D.center, frameE1 D F⟫ / D.alpha +
      yP * ⟪P_tan - D.center, frameE2 D F⟫ / D.beta = 1 := hP
    simp only [u, v]; linarith [mul_div_assoc xP ⟪P_tan - D.center, frameE1 D F⟫ D.alpha,
      mul_div_assoc yP ⟪P_tan - D.center, frameE2 D F⟫ D.beta]
  have hQ' : xQ * u + yQ * v = 1 := by
    have : xQ * ⟪P_tan - D.center, frameE1 D F⟫ / D.alpha +
      yQ * ⟪P_tan - D.center, frameE2 D F⟫ / D.beta = 1 := hQ
    simp only [u, v]; linarith [mul_div_assoc xQ ⟪P_tan - D.center, frameE1 D F⟫ D.alpha,
      mul_div_assoc yQ ⟪P_tan - D.center, frameE2 D F⟫ D.beta]
  have hu : (xP * yQ - yP * xQ) * u = yQ - yP := by
    linear_combination yQ * hP' - yP * hQ'
  have hv : (xP * yQ - yP * xQ) * v = -(xQ - xP) := by
    linear_combination xP * hQ' - xQ * hP'
  have hαu : D.alpha * u ^ 2 + D.beta * v ^ 2 = 1 := by
    simp only [u, v]
    have hαne := D.alpha_ne_zero; have hβne := D.beta_ne_zero
    field_simp [hαne, hβne] at hloc ⊢
    linarith
  calc D.alpha * (yQ - yP) ^ 2 + D.beta * (xQ - xP) ^ 2
      = D.alpha * ((xP * yQ - yP * xQ) * u) ^ 2 +
          D.beta * (-((xP * yQ - yP * xQ) * v)) ^ 2 := by rw [hu, hv, neg_neg]
    _ = (xP * yQ - yP * xQ) ^ 2 * (D.alpha * u ^ 2 + D.beta * v ^ 2) := by ring
    _ = (xP * yQ - yP * xQ) ^ 2 := by rw [hαu, mul_one]

private lemma reflectAcrossAxis_focal_coords {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (p : Plane) :
    let r := reflectAcrossAxis D.center (F - D.center) p
    ⟪r - D.center, frameE1 D F⟫ = ⟪p - D.center, frameE1 D F⟫ ∧
      ⟪r - D.center, frameE2 D F⟫ = -⟪p - D.center, frameE2 D F⟫ := by
  intro r
  have hF_eq : F - D.center = D.linearEccentricity • frameE1 D F := by
    simp [frameE1, smul_smul, mul_inv_cancel₀ hc.ne']
  have hnorm : ‖F - D.center‖ ^ 2 = D.linearEccentricity ^ 2 := by
    rw [← dist_eq_norm, D.dist_focus_center hF]
  have hr : r - D.center =
      (2 * ⟪p - D.center, frameE1 D F⟫) • frameE1 D F - (p - D.center) := by
    dsimp only [r]
    rw [reflectAcrossAxis_def, add_sub_cancel_left, hnorm, hF_eq, inner_smul_right, smul_smul]
    congr 1; congr 1
    field_simp [hc.ne']
  constructor
  · rw [hr, inner_sub_left, inner_smul_left, frame_inner_e1_e1 hF hc]; simp; ring
  · rw [hr, inner_sub_left, inner_smul_left, frame_inner_e1_e2]; simp

private lemma reflectAcrossAxis_minor_coords {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (p : Plane) :
    let v := pt (-(F 1 - D.center 1)) (F 0 - D.center 0)
    let r := reflectAcrossAxis D.center v p
    ⟪r - D.center, frameE1 D F⟫ = -⟪p - D.center, frameE1 D F⟫ ∧
      ⟪r - D.center, frameE2 D F⟫ = ⟪p - D.center, frameE2 D F⟫ := by
  intro v r
  have hv_eq : v = D.linearEccentricity • frameE2 D F := by
    apply plane_ext
    · simp [v, frameE2, frameE1, mul_inv_cancel_left₀ hc.ne']
    · simp [v, frameE2, frameE1, mul_inv_cancel_left₀ hc.ne']
  have hnorm : ‖v‖ ^ 2 = D.linearEccentricity ^ 2 := by
    rw [norm_sq_plane_eq]
    have hd : dist F D.center ^ 2 = D.linearEccentricity ^ 2 := by rw [D.dist_focus_center hF]
    rw [dist_sq_plane_eq] at hd
    simp only [v, pt_apply_zero, pt_apply_one]; linarith
  have hr : r - D.center =
      (2 * ⟪p - D.center, frameE2 D F⟫) • frameE2 D F - (p - D.center) := by
    dsimp only [r]
    rw [reflectAcrossAxis_def, add_sub_cancel_left, hnorm, hv_eq, inner_smul_right, smul_smul]
    congr 1; congr 1
    field_simp [hc.ne']
  have h21 : ⟪frameE2 D F, frameE1 D F⟫ = 0 := by
    rw [real_inner_comm]; exact frame_inner_e1_e2 D F
  constructor
  · rw [hr, inner_sub_left, inner_smul_left, h21]; simp
  · rw [hr, inner_sub_left, inner_smul_left, frame_inner_e2_e2 hF hc]; simp; ring

private lemma frame_eq_of_coords {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) {p q : Plane}
    (hx : ⟪p - D.center, frameE1 D F⟫ = ⟪q - D.center, frameE1 D F⟫)
    (hy : ⟪p - D.center, frameE2 D F⟫ = ⟪q - D.center, frameE2 D F⟫) : p = q := by
  have hd : dist p q ^ 2 = 0 := by rw [frame_dist_sq hF hc, hx, hy]; ring
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp hd)

private lemma triangle_not_all_y_zero {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (T : Affine.Triangle ℝ Plane)
    (h0 : ⟪T.points 0 - D.center, frameE2 D F⟫ = 0)
    (h1 : ⟪T.points 1 - D.center, frameE2 D F⟫ = 0)
    (h2 : ⟪T.points 2 - D.center, frameE2 D F⟫ = 0) : False := by
  have hli : LinearIndependent ℝ (fun i : Fin 2 ↦ T.points i.succ -ᵥ T.points 0) :=
    ((affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent).comp
      (fun i : Fin 2 ↦ ⟨i.succ, Fin.succ_ne_zero i⟩)
      (fun a b h ↦ Fin.succ_injective 2 (Subtype.ext_iff.mp h))
  set u := T.points 1 - T.points 0
  set v := T.points 2 - T.points 0
  have hu2 : ⟪u, frameE2 D F⟫ = 0 := by
    have hdiff : u = (T.points 1 - D.center) - (T.points 0 - D.center) :=
      (sub_sub_sub_cancel_right (T.points 1) (T.points 0) D.center).symm
    rw [hdiff, inner_sub_left, h1, h0, sub_zero]
  have hv2 : ⟪v, frameE2 D F⟫ = 0 := by
    have hdiff : v = (T.points 2 - D.center) - (T.points 0 - D.center) :=
      (sub_sub_sub_cancel_right (T.points 2) (T.points 0) D.center).symm
    rw [hdiff, inner_sub_left, h2, h0, sub_zero]
  set a := ⟪v, frameE1 D F⟫
  set b := -⟪u, frameE1 D F⟫
  have hw : a • u + b • v = 0 := by
    rw [frame_expand hF hc (a • u + b • v)]
    have hw1 : ⟪a • u + b • v, frameE1 D F⟫ = 0 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
      ring
    have hw2 : ⟪a • u + b • v, frameE2 D F⟫ = 0 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hu2, hv2]
      ring
    rw [hw1, hw2, zero_smul, zero_smul, add_zero]
  have hsum : ∑ i : Fin 2, ![a, b] i • (T.points i.succ -ᵥ T.points 0) = 0 := by
    rw [Fin.sum_univ_two]
    exact hw
  have hb : b = 0 := Fintype.linearIndependent_iff.mp hli ![a, b] hsum 1
  have hu1 : ⟪u, frameE1 D F⟫ = 0 := by linarith
  have hu0 : u = 0 := by
    rw [frame_expand hF hc u, hu1, hu2, zero_smul, zero_smul, add_zero]
  exact T.independent.injective.ne (by decide) (sub_eq_zero.mp hu0)

private lemma triangle_not_all_x_zero {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (T : Affine.Triangle ℝ Plane)
    (h0 : ⟪T.points 0 - D.center, frameE1 D F⟫ = 0)
    (h1 : ⟪T.points 1 - D.center, frameE1 D F⟫ = 0)
    (h2 : ⟪T.points 2 - D.center, frameE1 D F⟫ = 0) : False := by
  have hli : LinearIndependent ℝ (fun i : Fin 2 ↦ T.points i.succ -ᵥ T.points 0) :=
    ((affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent).comp
      (fun i : Fin 2 ↦ ⟨i.succ, Fin.succ_ne_zero i⟩)
      (fun a b h ↦ Fin.succ_injective 2 (Subtype.ext_iff.mp h))
  set u := T.points 1 - T.points 0
  set v := T.points 2 - T.points 0
  have hu1 : ⟪u, frameE1 D F⟫ = 0 := by
    have hdiff : u = (T.points 1 - D.center) - (T.points 0 - D.center) :=
      (sub_sub_sub_cancel_right (T.points 1) (T.points 0) D.center).symm
    rw [hdiff, inner_sub_left, h1, h0, sub_zero]
  have hv1 : ⟪v, frameE1 D F⟫ = 0 := by
    have hdiff : v = (T.points 2 - D.center) - (T.points 0 - D.center) :=
      (sub_sub_sub_cancel_right (T.points 2) (T.points 0) D.center).symm
    rw [hdiff, inner_sub_left, h2, h0, sub_zero]
  set a := ⟪v, frameE2 D F⟫
  set b := -⟪u, frameE2 D F⟫
  have hw : a • u + b • v = 0 := by
    rw [frame_expand hF hc (a • u + b • v)]
    have hw1 : ⟪a • u + b • v, frameE1 D F⟫ = 0 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hu1, hv1]
      ring
    have hw2 : ⟪a • u + b • v, frameE2 D F⟫ = 0 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
      ring
    rw [hw1, hw2, zero_smul, zero_smul, add_zero]
  have hsum : ∑ i : Fin 2, ![a, b] i • (T.points i.succ -ᵥ T.points 0) = 0 := by
    rw [Fin.sum_univ_two]
    exact hw
  have hb : b = 0 := Fintype.linearIndependent_iff.mp hli ![a, b] hsum 1
  have hu2 : ⟪u, frameE2 D F⟫ = 0 := by linarith
  have hu0 : u = 0 := by
    rw [frame_expand hF hc u, hu1, hu2, zero_smul, zero_smul, add_zero]
  exact T.independent.injective.ne (by decide) (sub_eq_zero.mp hu0)

private lemma triangle_invol_fixed_and_swap {r : Plane → Plane} {T : Affine.Triangle ℝ Plane}
    (hinv : ∀ p, r (r p) = p)
    (himg : r '' Set.range T.points = Set.range T.points)
    (hnotall : ¬ (r (T.points 0) = T.points 0 ∧ r (T.points 1) = T.points 1 ∧
      r (T.points 2) = T.points 2)) :
    (r (T.points 0) = T.points 0 ∧ r (T.points 1) = T.points 2) ∨
    (r (T.points 1) = T.points 1 ∧ r (T.points 0) = T.points 2) ∨
    (r (T.points 2) = T.points 2 ∧ r (T.points 0) = T.points 1) := by
  have hr_inj : Function.Injective r := fun a b h ↦ by
    calc a = r (r a) := (hinv a).symm
      _ = r (r b) := congr_arg r h
      _ = b := hinv b
  have hmem (i : Fin 3) : ∃ j : Fin 3, r (T.points i) = T.points j := by
    have h : r (T.points i) ∈ Set.range T.points := himg ▸ ⟨T.points i, ⟨i, rfl⟩, rfl⟩
    rcases h with ⟨j, hj⟩; exact ⟨j, hj.symm⟩
  obtain ⟨j0, hj0⟩ := hmem 0
  fin_cases j0 <;> dsimp only at hj0 <;>
    simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hj0
  · obtain ⟨j1, hj1⟩ := hmem 1
    fin_cases j1 <;> dsimp only at hj1 <;>
      simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hj1
    · exact absurd (hr_inj (hj0.trans hj1.symm)) (vertices_ne T (by decide))
    · obtain ⟨j2, hj2⟩ := hmem 2
      fin_cases j2 <;> dsimp only at hj2 <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hj2
      · exact absurd (hr_inj (hj0.trans hj2.symm)) (vertices_ne T (by decide))
      · exact absurd (hr_inj (hj1.trans hj2.symm)) (vertices_ne T (by decide))
      · exact absurd ⟨hj0, hj1, hj2⟩ hnotall
    · exact Or.inl ⟨hj0, hj1⟩
  · have hj1 : r (T.points 1) = T.points 0 := by rw [← hj0, hinv]
    obtain ⟨j2, hj2⟩ := hmem 2
    fin_cases j2 <;> dsimp only at hj2 <;>
      simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hj2
    · exact absurd (hr_inj (hj1.trans hj2.symm)) (vertices_ne T (by decide))
    · exact absurd (hr_inj (hj0.trans hj2.symm)) (vertices_ne T (by decide))
    · exact Or.inr (Or.inr ⟨hj2, hj0⟩)
  · have hj2 : r (T.points 2) = T.points 0 := by rw [← hj0, hinv]
    obtain ⟨j1, hj1⟩ := hmem 1
    fin_cases j1 <;> dsimp only at hj1 <;>
      simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hj1
    · exact absurd (hr_inj (hj2.trans hj1.symm)) (vertices_ne T (by decide))
    · exact Or.inr (Or.inl ⟨hj1, hj0⟩)
    · exact absurd (hr_inj (hj0.trans hj1.symm)) (vertices_ne T (by decide))

private lemma reflect_focal_isTangent {D : CentralConic} {F P Q : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (hPQ : P ≠ Q) (hTan : D.IsTangent line[ℝ, P, Q]) :
    let r := reflectAcrossAxis D.center (F - D.center)
    D.IsTangent line[ℝ, r P, r Q] := by
  intro r
  obtain ⟨P_tan, hPtan⟩ := (CentralConic.isTangent_iff D _).mp hTan
  have hinv : ∀ p, r (r p) = p := fun p ↦ by
    have ⟨hx1, hy1⟩ := reflectAcrossAxis_focal_coords hF hc (r p)
    have ⟨hx2, hy2⟩ := reflectAcrossAxis_focal_coords hF hc p
    exact frame_eq_of_coords hF hc (by linarith) (by linarith)
  have haff (a b : Plane) (t : ℝ) : r (AffineMap.lineMap a b t) =
      AffineMap.lineMap (r a) (r b) t := by
    have hL (u : Plane) : ⟪AffineMap.lineMap a b t - D.center, u⟫ =
        (1 - t) * ⟪a - D.center, u⟫ + t * ⟪b - D.center, u⟫ := by
      have hsub : AffineMap.lineMap a b t - D.center =
          (1 - t) • (a - D.center) + t • (b - D.center) := by
        rw [AffineMap.lineMap_apply_module]; module
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left]; simp
    have hR (u : Plane) : ⟪AffineMap.lineMap (r a) (r b) t - D.center, u⟫ =
        (1 - t) * ⟪r a - D.center, u⟫ + t * ⟪r b - D.center, u⟫ := by
      have hsub : AffineMap.lineMap (r a) (r b) t - D.center =
          (1 - t) • (r a - D.center) + t • (r b - D.center) := by
        rw [AffineMap.lineMap_apply_module]; module
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left]; simp
    have ⟨hx, hy⟩ := reflectAcrossAxis_focal_coords hF hc (AffineMap.lineMap a b t)
    have ⟨hxa, hya⟩ := reflectAcrossAxis_focal_coords hF hc a
    have ⟨hxb, hyb⟩ := reflectAcrossAxis_focal_coords hF hc b
    exact frame_eq_of_coords hF hc
      (by rw [hx, hL, hR, hxa, hxb])
      (by rw [hy, hL, hR, hya, hyb]; ring)
  rw [CentralConic.isTangent_iff]
  refine ⟨r P_tan, ?_⟩
  rw [CentralConic.isTangentAt_def] at hPtan ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [CentralConic.mem_locus_iff, frame_quadEval2 hF hc]
    have ⟨hx, hy⟩ := reflectAcrossAxis_focal_coords hF hc P_tan
    rw [hx, hy, neg_sq, ← frame_quadEval2 hF hc, ← CentralConic.mem_locus_iff]
    exact hPtan.1
  · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hPtan.2.1
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨t, by rw [← haff, ht]⟩
  · have hrPQ : r P ≠ r Q := fun heq ↦ hPQ (by simpa [hinv] using congr_arg r heq)
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hrPQ)]
  · intro x hx
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    have hrx_mem : r x ∈ line[ℝ, P, Q] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      exact ⟨t, by rw [← ht, haff, hinv, hinv]⟩
    have horth := hPtan.2.2.2 (r x) hrx_mem
    have hsub1_1 : ⟪x - r P_tan, frameE1 D F⟫ =
        ⟪x - D.center, frameE1 D F⟫ - ⟪r P_tan - D.center, frameE1 D F⟫ := by
      rw [show x - r P_tan = (x - D.center) - (r P_tan - D.center) by abel, inner_sub_left]
    have hsub1_2 : ⟪x - r P_tan, frameE2 D F⟫ =
        ⟪x - D.center, frameE2 D F⟫ - ⟪r P_tan - D.center, frameE2 D F⟫ := by
      rw [show x - r P_tan = (x - D.center) - (r P_tan - D.center) by abel, inner_sub_left]
    have hsub2_1 : ⟪r x - P_tan, frameE1 D F⟫ =
        ⟪r x - D.center, frameE1 D F⟫ - ⟪P_tan - D.center, frameE1 D F⟫ := by
      rw [show r x - P_tan = (r x - D.center) - (P_tan - D.center) by abel, inner_sub_left]
    have hsub2_2 : ⟪r x - P_tan, frameE2 D F⟫ =
        ⟪r x - D.center, frameE2 D F⟫ - ⟪P_tan - D.center, frameE2 D F⟫ := by
      rw [show r x - P_tan = (r x - D.center) - (P_tan - D.center) by abel, inner_sub_left]
    rw [frame_dot_quadForm hF hc, hsub1_1, hsub1_2]
    rw [frame_dot_quadForm hF hc, hsub2_1, hsub2_2] at horth
    have ⟨hx1, hy1⟩ := reflectAcrossAxis_focal_coords hF hc x
    have ⟨hx2, hy2⟩ := reflectAcrossAxis_focal_coords hF hc P_tan
    change ⟪r x - D.center, frameE1 D F⟫ = _ at hx1
    change ⟪r x - D.center, frameE2 D F⟫ = _ at hy1
    change ⟪r P_tan - D.center, frameE1 D F⟫ = _ at hx2
    change ⟪r P_tan - D.center, frameE2 D F⟫ = _ at hy2
    rw [hx2, hy2]
    rw [hx1, hy1] at horth
    linear_combination horth

private noncomputable def mkTri {S : EuclideanGeometry.Sphere Plane}
    {p q r : Plane} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : Affine.Triangle ℝ Plane where
  points := ![p, q, r]
  independent := affineIndependent_iff_not_collinear_set.mpr
    (circle_three_points_not_collinear (EuclideanGeometry.mem_sphere.mp hp)
      (EuclideanGeometry.mem_sphere.mp hq) (EuclideanGeometry.mem_sphere.mp hr) hpq hpr hqr)

private lemma mkTri_circumsphere {S : EuclideanGeometry.Sphere Plane}
    {p q r : Plane} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (mkTri hp hq hr hpq hpr hqr).circumsphere = S := by
  let T := mkTri hp hq hr hpq hpr hqr
  have hmem : S.center ∈ affineSpan ℝ (Set.range T.points) := by
    rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]
    exact AffineSubspace.mem_top _ _ _
  exact (T.circumsphere_unique_dist_eq.2 S ⟨hmem, fun _ ⟨i, e⟩ ↦
    e ▸ by fin_cases i <;> [exact hp; exact hq; exact hr]⟩).symm

private lemma reflect_focal_preserves_poncelet {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane}
    {T : Affine.Triangle ℝ Plane} {F : Plane} (hT : IsInPonceletFamily S D T)
    (hF : D.IsFocus F) (hc : 0 < D.linearEccentricity) (hSF : S.center = F) :
    let r := reflectAcrossAxis D.center (F - D.center)
    ∃ T' : Affine.Triangle ℝ Plane,
      IsInPonceletFamily S D T' ∧
      T'.points 0 = r (T.points 0) ∧
      T'.points 1 = r (T.points 1) ∧
      T'.points 2 = r (T.points 2) := by
  intro r
  have hinv : ∀ p, r (r p) = p := fun p ↦ by
    have ⟨hx1, hy1⟩ := reflectAcrossAxis_focal_coords hF hc (r p)
    have ⟨hx2, hy2⟩ := reflectAcrossAxis_focal_coords hF hc p
    exact frame_eq_of_coords hF hc (by linarith) (by linarith)
  have hTeq := (isInPonceletFamily_iff S D T).mp hT
  have hrS (i : Fin 3) : r (T.points i) ∈ S := by
    have hi : T.points i ∈ S := by
      rw [← hTeq.1]; exact T.mem_circumsphere i
    rw [EuclideanGeometry.mem_sphere] at hi ⊢
    have hF_coords := frame_focus_coords hF hc
    have ⟨hx, hy⟩ := reflectAcrossAxis_focal_coords hF hc (T.points i)
    have hd2 : dist (r (T.points i)) S.center ^ 2 = dist (T.points i) S.center ^ 2 := by
      rw [frame_dist_sq hF hc, frame_dist_sq hF hc, hSF, hF_coords.1, hF_coords.2, hx, hy]
      ring
    exact ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp hd2).trans hi
  have hne (i j : Fin 3) (hij : i ≠ j) : r (T.points i) ≠ r (T.points j) := fun heq ↦
    T.independent.injective.ne hij (by simpa [hinv] using congr_arg r heq)
  let T' := mkTri (hrS 0) (hrS 1) (hrS 2)
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
  have hpts0 : T'.points 0 = r (T.points 0) := rfl
  have hpts1 : T'.points 1 = r (T.points 1) := rfl
  have hpts2 : T'.points 2 = r (T.points 2) := rfl
  refine ⟨T', ?_, hpts0, hpts1, hpts2⟩
  rw [isInPonceletFamily_iff]
  refine ⟨mkTri_circumsphere _ _ _ _ _ _, (isCircumscribed_iff _ D).mpr ?_⟩
  have hcirc := (isCircumscribed_iff T D).mp hTeq.2
  intro i; fin_cases i <;> dsimp
  · rw [sideline_zero, hpts1, hpts2]
    have ht0 := hcirc 0; rw [sideline_zero] at ht0
    exact reflect_focal_isTangent hF hc (T.independent.injective.ne (by decide)) ht0
  · rw [sideline_one, hpts2, hpts0]
    have ht1 := hcirc 1; rw [sideline_one] at ht1
    exact reflect_focal_isTangent hF hc (T.independent.injective.ne (by decide)) ht1
  · rw [sideline_two, hpts0, hpts1]
    have ht2 := hcirc 2; rw [sideline_two] at ht2
    exact reflect_focal_isTangent hF hc (T.independent.injective.ne (by decide)) ht2

end FocalFrame

private lemma isCircumscribed_tangent_line {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hCirc : IsCircumscribed T D) {a b : Fin 3} (hab : a ≠ b) :
    D.IsTangent line[ℝ, T.points a, T.points b] := by
  have hsub := (isCircumscribed_iff T D).mp hCirc
  have h0 := hsub 0; rw [sideline_zero] at h0
  have h1 := hsub 1; rw [sideline_one] at h1
  have h2 := hsub 2; rw [sideline_two] at h2
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | exact h0 | exact h1 | exact h2 |
      (rw [AffineSubspace.affineSpan_pair_comm]; first | exact h0 | exact h1 | exact h2)

private lemma frame_tangency_ratio_eq {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    {F P_tan : Plane} (hCirc : IsCircumscribed T D) (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity)
    (hTan : D.IsTangentAt P_tan line[ℝ, T.points 0, T.points 1]) :
    dist (T.points 0) P_tan / dist P_tan (T.points 1) =
      |(⟪T.points 0 - D.center, frameE1 D F⟫ * ⟪T.points 1 - D.center, frameE1 D F⟫ / D.alpha +
          ⟪T.points 0 - D.center, frameE2 D F⟫ * ⟪T.points 1 - D.center, frameE2 D F⟫ / D.beta -
          1) /
        (⟪T.points 1 - D.center, frameE1 D F⟫ ^ 2 / D.alpha +
          ⟪T.points 1 - D.center, frameE2 D F⟫ ^ 2 / D.beta - 1)| := by
  have hT : IsInPonceletFamily T.circumsphere D T :=
    (isInPonceletFamily_iff T.circumsphere D T).mpr ⟨rfl, hCirc⟩
  have hB_not_loc : T.points 1 ∉ D.locus :=
    not_mem_locus_of_mem_exteriorRegion
      (poncelet_vertex_mem_exteriorRegion_and_not_pedalCurve hT 1).1
  rw [dist_tangency_ratio_eq_abs_joachimsthal (T.independent.injective.ne (by decide))
    hB_not_loc hTan, frame_dot_quadForm hF hc, frame_quadEval2 hF hc]

section Theorem73

private lemma minor_axis_apex_coords {D : CentralConic} {T : Affine.Triangle ℝ Plane} {F : Plane}
    (hCirc : IsCircumscribed T D) (hCenter : T.circumcenter = D.center)
    (hF : D.IsFocus F) (hc : 0 < D.linearEccentricity)
    {i j k : Fin 3} (hij : i ≠ j) (_hik : i ≠ k) (hjk : j ≠ k)
    (hFix : reflectAcrossAxis D.center (pt (-(F 1 - D.center 1)) (F 0 - D.center 0))
      (T.points i) = T.points i)
    (hSwap : reflectAcrossAxis D.center (pt (-(F 1 - D.center 1)) (F 0 - D.center 0))
      (T.points j) = T.points k) :
    let R := T.circumradius
    let c := D.linearEccentricity
    let xP := ⟪T.points i - D.center, frameE1 D F⟫
    let yP := ⟪T.points i - D.center, frameE2 D F⟫
    let xQ := ⟪T.points j - D.center, frameE1 D F⟫
    let yQ := ⟪T.points j - D.center, frameE2 D F⟫
    xP = 0 ∧ yP ^ 2 = R ^ 2 ∧
      yQ ^ 2 = (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) ∧
      xQ ^ 2 = (R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2) / (4 * R ^ 2) ∧
      yP * yQ = -(R ^ 2 - c ^ 2) / 2 ∧
      dist (T.points j) (T.points i) ^ 2 = 3 * R ^ 2 - c ^ 2 ∧
      dist (T.points j) (T.points k) ^ 2 = (3 * R ^ 2 - c ^ 2) * (R ^ 2 + c ^ 2) / R ^ 2 := by
  intro R c xP yP xQ yQ
  have hT : IsInPonceletFamily T.circumsphere D T :=
    (isInPonceletFamily_iff T.circumsphere D T).mpr ⟨rfl, hCirc⟩
  have hR : 0 < R := T.circumradius_pos
  have hAxes := isEllipse_and_axes_of_poncelet_center hT hCenter
  rw [Affine.Simplex.circumsphere_radius] at hAxes
  have hα : D.alpha = (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) := by
    rw [← D.semiMajor_sq, hAxes.2.1]; ring
  have hβ : D.beta = (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) := by
    have h1 : D.beta = |D.beta| := (abs_of_pos ((D.isEllipse_iff).mp hAxes.1)).symm
    rw [h1, ← D.semiMinor_sq, hAxes.2.2, div_pow, sq_abs]; ring
  have hRc_ne : R ^ 2 - c ^ 2 ≠ 0 := by
    intro h0
    have hβ0 : D.beta = 0 := by rw [hβ, h0]; ring
    exact D.beta_ne_zero hβ0
  have hxP : xP = 0 := by
    have ⟨hx, _⟩ := reflectAcrossAxis_minor_coords hF hc (T.points i)
    dsimp only at hx
    rw [hFix] at hx; linarith
  have hP_sq : xP ^ 2 + yP ^ 2 = R ^ 2 := by
    have hd : dist (T.points i) D.center ^ 2 = R ^ 2 := by
      rw [← hCenter, T.dist_circumcenter_eq_circumradius i]
    rw [frame_dist_sq hF hc] at hd
    simpa [xP, yP] using hd
  have hyP2 : yP ^ 2 = R ^ 2 := by rw [hxP] at hP_sq; linarith
  have hQ_sq : xQ ^ 2 + yQ ^ 2 = R ^ 2 := by
    have hd : dist (T.points j) D.center ^ 2 = R ^ 2 := by
      rw [← hCenter, T.dist_circumcenter_eq_circumradius j]
    rw [frame_dist_sq hF hc] at hd
    simpa [xQ, yQ] using hd
  have hSwap_coords := reflectAcrossAxis_minor_coords hF hc (T.points j)
  dsimp only at hSwap_coords
  rw [hSwap] at hSwap_coords
  have hxQ_ne : xQ ≠ 0 := by
    intro h0
    have hjk_eq : T.points j = T.points k :=
      frame_eq_of_coords hF hc (by linarith [hSwap_coords.1]) hSwap_coords.2.symm
    exact hjk (T.independent.injective hjk_eq)
  have htan_jk : D.IsTangent line[ℝ, T.points j, T.points k] :=
    isCircumscribed_tangent_line hCirc hjk
  have htan_ij : D.IsTangent line[ℝ, T.points i, T.points j] :=
    isCircumscribed_tangent_line hCirc hij
  have hdual_jk := frame_dual_conic_eq hF hc htan_jk
  dsimp only at hdual_jk
  rw [hSwap_coords.1, hSwap_coords.2] at hdual_jk
  have hyQ2 : yQ ^ 2 = (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) := by
    have hfac : (D.beta - yQ ^ 2) * (4 * xQ ^ 2) = 0 := by
      have : D.alpha * (yQ - yQ) ^ 2 + D.beta * (-xQ - xQ) ^ 2 = (xQ * yQ - yQ * -xQ) ^ 2 :=
        hdual_jk
      linarith
    have hβeq : D.beta - yQ ^ 2 = 0 :=
      (mul_eq_zero.mp hfac).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero 2 hxQ_ne))
    linarith [hβ]
  have hxQ2 : xQ ^ 2 = (R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2) / (4 * R ^ 2) := by
    rw [show xQ ^ 2 = R ^ 2 - yQ ^ 2 by linarith [hQ_sq], hyQ2]
    field_simp [hR.ne']; ring
  have hdual_ij := frame_dual_conic_eq hF hc htan_ij
  dsimp only at hdual_ij
  have hyPyQ_sq : (yP * yQ) ^ 2 = ((R ^ 2 - c ^ 2) / 2) ^ 2 := by
    calc (yP * yQ) ^ 2 = yP ^ 2 * yQ ^ 2 := by ring
      _ = R ^ 2 * ((R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2)) := by rw [hyP2, hyQ2]
      _ = ((R ^ 2 - c ^ 2) / 2) ^ 2 := by field_simp [hR.ne']; ring
  have hyPyQ : yP * yQ = -(R ^ 2 - c ^ 2) / 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hyPyQ_sq with hpos | hneg
    · exfalso
      have hsub_sq : (yQ - yP) ^ 2 = (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) := by
        have : (yQ - yP) ^ 2 = yQ ^ 2 - 2 * (yP * yQ) + yP ^ 2 := by ring
        rw [this, hyQ2, hyP2, hpos]; field_simp [hR.ne']; ring
      have hbad : (R ^ 2 + c ^ 2) ^ 2 * (R ^ 2 - c ^ 2) = 0 := by
        have h1 : D.alpha * (yQ - yP) ^ 2 + D.beta * (xQ - xP) ^ 2 - (xP * yQ - yP * xQ) ^ 2 =
            -(R ^ 2 + c ^ 2) ^ 2 * (R ^ 2 - c ^ 2) / (2 * R ^ 2) := by
          rw [hxP, sub_zero, zero_mul, zero_sub, neg_sq, mul_pow, hα, hβ, hsub_sq, hxQ2, hyP2]
          field_simp [hR.ne']; ring
        have h2 : -(R ^ 2 + c ^ 2) ^ 2 * (R ^ 2 - c ^ 2) / (2 * R ^ 2) = 0 := by
          linarith [hdual_ij]
        have h3 : -(R ^ 2 + c ^ 2) ^ 2 * (R ^ 2 - c ^ 2) = 0 :=
          (div_eq_zero_iff.mp h2).resolve_right (by positivity)
        linarith
      rcases mul_eq_zero.mp hbad with h1 | h2
      · have hsum0 : R ^ 2 + c ^ 2 = 0 := sq_eq_zero_iff.mp h1
        have hpos2 : 0 < R ^ 2 + c ^ 2 := by positivity
        linarith
      · exact hRc_ne h2
    · linarith
  have hd_ji : dist (T.points j) (T.points i) ^ 2 = 3 * R ^ 2 - c ^ 2 := by
    rw [frame_dist_sq hF hc]
    change (xQ - xP) ^ 2 + (yQ - yP) ^ 2 = 3 * R ^ 2 - c ^ 2
    rw [hxP, sub_zero]
    have h1 : xQ ^ 2 + (yQ - yP) ^ 2 = (xQ ^ 2 + yQ ^ 2) + yP ^ 2 - 2 * (yP * yQ) := by ring
    rw [h1, hQ_sq, hyP2, hyPyQ]; ring
  have hd_jk : dist (T.points j) (T.points k) ^ 2 =
      (3 * R ^ 2 - c ^ 2) * (R ^ 2 + c ^ 2) / R ^ 2 := by
    rw [frame_dist_sq hF hc, hSwap_coords.1, hSwap_coords.2]
    change (xQ - -xQ) ^ 2 + (yQ - yQ) ^ 2 = (3 * R ^ 2 - c ^ 2) * (R ^ 2 + c ^ 2) / R ^ 2
    rw [show (xQ - -xQ) ^ 2 + (yQ - yQ) ^ 2 = 4 * xQ ^ 2 by ring, hxQ2]
    field_simp [hR.ne']
  exact ⟨hxP, hyP2, hyQ2, hxQ2, hyPyQ, hd_ji, hd_jk⟩

private lemma focal_axis_apex_coords {D : CentralConic} {T : Affine.Triangle ℝ Plane} {F : Plane}
    (hCirc : IsCircumscribed T D) (hCenter : T.circumcenter = D.center)
    (hF : D.IsFocus F) (hc : 0 < D.linearEccentricity)
    {i j k : Fin 3} (hij : i ≠ j) (_hik : i ≠ k) (hjk : j ≠ k)
    (hFix : reflectAcrossAxis D.center (F - D.center) (T.points i) = T.points i)
    (hSwap : reflectAcrossAxis D.center (F - D.center) (T.points j) = T.points k) :
    let R := T.circumradius
    let c := D.linearEccentricity
    let xP := ⟪T.points i - D.center, frameE1 D F⟫
    let yP := ⟪T.points i - D.center, frameE2 D F⟫
    let xQ := ⟪T.points j - D.center, frameE1 D F⟫
    let yQ := ⟪T.points j - D.center, frameE2 D F⟫
    yP = 0 ∧ xP ^ 2 = R ^ 2 ∧ c < R ∧
      xQ ^ 2 = (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) ∧
      yQ ^ 2 = (R ^ 2 - c ^ 2) * (3 * R ^ 2 + c ^ 2) / (4 * R ^ 2) ∧
      xP * xQ = -(R ^ 2 + c ^ 2) / 2 ∧
      dist (T.points j) (T.points i) ^ 2 = 3 * R ^ 2 + c ^ 2 ∧
      dist (T.points j) (T.points k) ^ 2 = (3 * R ^ 2 + c ^ 2) * (R ^ 2 - c ^ 2) / R ^ 2 := by
  intro R c xP yP xQ yQ
  have hT : IsInPonceletFamily T.circumsphere D T :=
    (isInPonceletFamily_iff T.circumsphere D T).mpr ⟨rfl, hCirc⟩
  have hR : 0 < R := T.circumradius_pos
  have hAxes := isEllipse_and_axes_of_poncelet_center hT hCenter
  rw [Affine.Simplex.circumsphere_radius] at hAxes
  have hα : D.alpha = (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) := by
    rw [← D.semiMajor_sq, hAxes.2.1]; ring
  have hβ : D.beta = (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) := by
    have h1 : D.beta = |D.beta| := (abs_of_pos ((D.isEllipse_iff).mp hAxes.1)).symm
    rw [h1, ← D.semiMinor_sq, hAxes.2.2, div_pow, sq_abs]; ring
  have hyP : yP = 0 := by
    have ⟨_, hy⟩ := reflectAcrossAxis_focal_coords hF hc (T.points i)
    rw [hFix] at hy; linarith
  have hP_sq : xP ^ 2 + yP ^ 2 = R ^ 2 := by
    have hd : dist (T.points i) D.center ^ 2 = R ^ 2 := by
      rw [← hCenter, T.dist_circumcenter_eq_circumradius i]
    rw [frame_dist_sq hF hc] at hd
    simpa [xP, yP] using hd
  have hxP2 : xP ^ 2 = R ^ 2 := by rw [hyP] at hP_sq; linarith
  have hQ_sq : xQ ^ 2 + yQ ^ 2 = R ^ 2 := by
    have hd : dist (T.points j) D.center ^ 2 = R ^ 2 := by
      rw [← hCenter, T.dist_circumcenter_eq_circumradius j]
    rw [frame_dist_sq hF hc] at hd
    simpa [xQ, yQ] using hd
  have hSwap_coords := reflectAcrossAxis_focal_coords hF hc (T.points j)
  dsimp only at hSwap_coords
  rw [hSwap] at hSwap_coords
  have hyQ_ne : yQ ≠ 0 := by
    intro h0
    have hjk_eq : T.points j = T.points k :=
      frame_eq_of_coords hF hc hSwap_coords.1.symm (by linarith [hSwap_coords.2])
    exact hjk (T.independent.injective hjk_eq)
  have htan_jk : D.IsTangent line[ℝ, T.points j, T.points k] :=
    isCircumscribed_tangent_line hCirc hjk
  have htan_ij : D.IsTangent line[ℝ, T.points i, T.points j] :=
    isCircumscribed_tangent_line hCirc hij
  have hdual_jk := frame_dual_conic_eq hF hc htan_jk
  dsimp only at hdual_jk
  rw [hSwap_coords.1, hSwap_coords.2] at hdual_jk
  have hxQ2 : xQ ^ 2 = (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) := by
    have hfac : (D.alpha - xQ ^ 2) * (4 * yQ ^ 2) = 0 := by
      have : D.alpha * (-yQ - yQ) ^ 2 + D.beta * (xQ - xQ) ^ 2 = (xQ * -yQ - yQ * xQ) ^ 2 :=
        hdual_jk
      linarith
    have hαeq : D.alpha - xQ ^ 2 = 0 :=
      (mul_eq_zero.mp hfac).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero 2 hyQ_ne))
    linarith [hα]
  have hyQ2 : yQ ^ 2 = (R ^ 2 - c ^ 2) * (3 * R ^ 2 + c ^ 2) / (4 * R ^ 2) := by
    rw [show yQ ^ 2 = R ^ 2 - xQ ^ 2 by linarith [hQ_sq], hxQ2]
    field_simp [hR.ne']; ring
  have hcR : c < R := by
    have hpos : 0 < (R ^ 2 - c ^ 2) * (3 * R ^ 2 + c ^ 2) / (4 * R ^ 2) := by
      rw [← hyQ2]; exact sq_pos_of_ne_zero hyQ_ne
    have hnum : 0 < (R ^ 2 - c ^ 2) * (3 * R ^ 2 + c ^ 2) :=
      (div_pos_iff_of_pos_right (by positivity)).mp hpos
    have hdiff : 0 < R ^ 2 - c ^ 2 := (mul_pos_iff_of_pos_right (by positivity)).mp hnum
    exact lt_of_pow_lt_pow_left₀ 2 hR.le (by linarith)
  have hdual_ij := frame_dual_conic_eq hF hc htan_ij
  dsimp only at hdual_ij
  have hxPxQ_sq : (xP * xQ) ^ 2 = ((R ^ 2 + c ^ 2) / 2) ^ 2 := by
    calc (xP * xQ) ^ 2 = xP ^ 2 * xQ ^ 2 := by ring
      _ = R ^ 2 * ((R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2)) := by rw [hxP2, hxQ2]
      _ = ((R ^ 2 + c ^ 2) / 2) ^ 2 := by field_simp [hR.ne']; ring
  have hxPxQ : xP * xQ = -(R ^ 2 + c ^ 2) / 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxPxQ_sq with hpos | hneg
    · exfalso
      have hsub_sq : (xQ - xP) ^ 2 = (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) := by
        have : (xQ - xP) ^ 2 = xQ ^ 2 - 2 * (xP * xQ) + xP ^ 2 := by ring
        rw [this, hxQ2, hxP2, hpos]; field_simp [hR.ne']; ring
      have hbad : (R ^ 2 - c ^ 2) ^ 2 * (R ^ 2 + c ^ 2) = 0 := by
        have h1 : D.alpha * (yQ - yP) ^ 2 + D.beta * (xQ - xP) ^ 2 - (xP * yQ - yP * xQ) ^ 2 =
            -(R ^ 2 - c ^ 2) ^ 2 * (R ^ 2 + c ^ 2) / (2 * R ^ 2) := by
          rw [hyP, sub_zero, zero_mul, sub_zero, mul_pow, hα, hβ, hsub_sq, hyQ2, hxP2]
          field_simp [hR.ne']; ring
        have h2 : -(R ^ 2 - c ^ 2) ^ 2 * (R ^ 2 + c ^ 2) / (2 * R ^ 2) = 0 := by
          linarith [hdual_ij]
        have h3 : -(R ^ 2 - c ^ 2) ^ 2 * (R ^ 2 + c ^ 2) = 0 :=
          (div_eq_zero_iff.mp h2).resolve_right (by positivity)
        linarith
      rcases mul_eq_zero.mp hbad with h1 | h2
      · have hsq0 : R ^ 2 - c ^ 2 = 0 := sq_eq_zero_iff.mp h1
        have hdiff0 : R - c = 0 := by
          rcases mul_eq_zero.mp (show (R - c) * (R + c) = 0 by linear_combination hsq0) with
            h | h <;> [exact h; linarith]
        linarith
      · have hpos2 : 0 < R ^ 2 + c ^ 2 := by positivity
        linarith
    · linarith
  have hd_ji : dist (T.points j) (T.points i) ^ 2 = 3 * R ^ 2 + c ^ 2 := by
    rw [frame_dist_sq hF hc]
    change (xQ - xP) ^ 2 + (yQ - yP) ^ 2 = 3 * R ^ 2 + c ^ 2
    rw [hyP, sub_zero]
    have h1 : (xQ - xP) ^ 2 + yQ ^ 2 = (xQ ^ 2 + yQ ^ 2) + xP ^ 2 - 2 * (xP * xQ) := by ring
    rw [h1, hQ_sq, hxP2, hxPxQ]; ring
  have hd_jk : dist (T.points j) (T.points k) ^ 2 =
      (3 * R ^ 2 + c ^ 2) * (R ^ 2 - c ^ 2) / R ^ 2 := by
    rw [frame_dist_sq hF hc, hSwap_coords.1, hSwap_coords.2]
    change (xQ - xQ) ^ 2 + (yQ - -yQ) ^ 2 = (3 * R ^ 2 + c ^ 2) * (R ^ 2 - c ^ 2) / R ^ 2
    rw [show (xQ - xQ) ^ 2 + (yQ - -yQ) ^ 2 = 4 * yQ ^ 2 by ring, hyQ2]
    field_simp [hR.ne']
  exact ⟨hyP, hxP2, hcR, hxQ2, hyQ2, hxPxQ, hd_ji, hd_jk⟩

/-- Theorem `thm:7.3`(a): if `T` is circumscribed about a non-circular ellipse `D` (`a > b > 0`)
with `T.circumcenter = D.center`, is symmetric with respect to the minor axis with apex `A = T 0`
(`|AB| = |AC|`), and `P_tan` is the tangency point of `D` with side `AB`, then
`|A P_tan| / |P_tan B| = a / b` (uniformly for acute and obtuse triangles). -/
theorem thm_7_3_minor_axis
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} {P_tan : Plane}
    (hCirc : IsCircumscribed T D) (hEll : D.IsEllipse) (_hab : D.semiMinor < D.semiMajor)
    (hCenter : T.circumcenter = D.center)
    (hSym : IsSymmetricWrtMinorAxis D T)
    (hApex : dist (T.points 0) (T.points 1) = dist (T.points 0) (T.points 2))
    (hTan : D.IsTangentAt P_tan line[ℝ, T.points 0, T.points 1]) :
    dist (T.points 0) P_tan / dist P_tan (T.points 1) = D.semiMajor / D.semiMinor := by
  obtain ⟨F, hF, hFc, himg⟩ := (isSymmetricWrtMinorAxis_iff D T).mp hSym
  have hc : 0 < D.linearEccentricity := by
    rw [← D.dist_focus_center hF]; exact dist_pos.mpr hFc
  have hT : IsInPonceletFamily T.circumsphere D T :=
    (isInPonceletFamily_iff T.circumsphere D T).mpr ⟨rfl, hCirc⟩
  have hR : 0 < T.circumradius := T.circumradius_pos
  have hc3 : D.linearEccentricity ^ 2 < 3 * T.circumradius ^ 2 := by
    simpa [Affine.Simplex.circumsphere_radius] using poncelet_center_circumradius_ineq hT hCenter
  let v := pt (-(F 1 - D.center 1)) (F 0 - D.center 0)
  let r := reflectAcrossAxis D.center v
  have hinv : ∀ p, r (r p) = p := fun p ↦ by
    have ⟨hx1, hy1⟩ := reflectAcrossAxis_minor_coords hF hc (r p)
    have ⟨hx2, hy2⟩ := reflectAcrossAxis_minor_coords hF hc p
    exact frame_eq_of_coords hF hc (by linarith) (by linarith)
  have hnotall : ¬ (r (T.points 0) = T.points 0 ∧ r (T.points 1) = T.points 1 ∧
      r (T.points 2) = T.points 2) := by
    rintro ⟨h0, h1, h2⟩
    have hx0 : ⟪T.points 0 - D.center, frameE1 D F⟫ = 0 := by
      have ⟨hx, _⟩ := reflectAcrossAxis_minor_coords hF hc (T.points 0)
      change ⟪r (T.points 0) - D.center, frameE1 D F⟫ = _ at hx
      rw [h0] at hx; linarith
    have hx1 : ⟪T.points 1 - D.center, frameE1 D F⟫ = 0 := by
      have ⟨hx, _⟩ := reflectAcrossAxis_minor_coords hF hc (T.points 1)
      change ⟪r (T.points 1) - D.center, frameE1 D F⟫ = _ at hx
      rw [h1] at hx; linarith
    have hx2 : ⟪T.points 2 - D.center, frameE1 D F⟫ = 0 := by
      have ⟨hx, _⟩ := reflectAcrossAxis_minor_coords hF hc (T.points 2)
      change ⟪r (T.points 2) - D.center, frameE1 D F⟫ = _ at hx
      rw [h2] at hx; linarith
    exact triangle_not_all_x_zero hF hc T hx0 hx1 hx2
  have habsurd {j k : Fin 3} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk : j ≠ k)
      (hFix : r (T.points j) = T.points j) (hSwap : r (T.points 0) = T.points k)
      (heq_dist : dist (T.points 0) (T.points j) = dist (T.points 0) (T.points k)) : False := by
    obtain ⟨_, _, _, _, _, hd0j, hd0k⟩ :=
      minor_axis_apex_coords hCirc hCenter hF hc hj0 hjk hk0.symm hFix hSwap
    have hsq : dist (T.points 0) (T.points j) ^ 2 = dist (T.points 0) (T.points k) ^ 2 := by
      rw [heq_dist]
    rw [hd0j, hd0k] at hsq
    have hbad : (3 * T.circumradius ^ 2 - D.linearEccentricity ^ 2) *
        D.linearEccentricity ^ 2 = 0 := by
      have h1 : (3 * T.circumradius ^ 2 - D.linearEccentricity ^ 2) -
          (3 * T.circumradius ^ 2 - D.linearEccentricity ^ 2) *
            (T.circumradius ^ 2 + D.linearEccentricity ^ 2) / T.circumradius ^ 2 =
          -(3 * T.circumradius ^ 2 - D.linearEccentricity ^ 2) *
            D.linearEccentricity ^ 2 / T.circumradius ^ 2 := by
        field_simp [hR.ne']; ring
      have h2 : -(3 * T.circumradius ^ 2 - D.linearEccentricity ^ 2) *
          D.linearEccentricity ^ 2 / T.circumradius ^ 2 = 0 := by
        linarith [hsq]
      have h3 : -(3 * T.circumradius ^ 2 - D.linearEccentricity ^ 2) *
          D.linearEccentricity ^ 2 = 0 :=
        (div_eq_zero_iff.mp h2).resolve_right (pow_ne_zero 2 hR.ne')
      linarith
    rcases mul_eq_zero.mp hbad with h1 | h2
    · linarith
    · exact hc.ne' (sq_eq_zero_iff.mp h2)
  have hFixSwap : r (T.points 0) = T.points 0 ∧ r (T.points 1) = T.points 2 := by
    rcases triangle_invol_fixed_and_swap hinv himg hnotall with h | h | h
    · exact h
    · exact absurd (habsurd (by decide) (by decide) (by decide) h.1 h.2 hApex) id
    · exact absurd (habsurd (by decide) (by decide) (by decide) h.1 h.2 hApex.symm) id
  obtain ⟨hxA, _, hyB2, hxB2, hyAyB, _, _⟩ :=
    minor_axis_apex_coords hCirc hCenter hF hc (by decide) (by decide) (by decide)
      hFixSwap.1 hFixSwap.2
  rw [frame_tangency_ratio_eq hCirc hF hc hTan]
  have hAxes := isEllipse_and_axes_of_poncelet_center hT hCenter
  rw [Affine.Simplex.circumsphere_radius] at hAxes
  set R := T.circumradius
  set c := D.linearEccentricity
  have hα : D.alpha = (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) := by
    rw [← D.semiMajor_sq, hAxes.2.1]; ring
  have hβ : D.beta = (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) := by
    have h1 : D.beta = |D.beta| := (abs_of_pos ((D.isEllipse_iff).mp hEll)).symm
    rw [h1, ← D.semiMinor_sq, hAxes.2.2, div_pow, sq_abs]; ring
  have hRc_ne : R ^ 2 - c ^ 2 ≠ 0 := by
    intro h0; exact D.beta_ne_zero (by rw [hβ, h0]; ring)
  have h3pos : 0 < 3 * R ^ 2 - c ^ 2 := by linarith
  have hsum_pos : 0 < R ^ 2 + c ^ 2 := by positivity
  have hSAB :
      ⟪T.points 0 - D.center, frameE1 D F⟫ * ⟪T.points 1 - D.center, frameE1 D F⟫ / D.alpha +
        ⟪T.points 0 - D.center, frameE2 D F⟫ * ⟪T.points 1 - D.center, frameE2 D F⟫ / D.beta - 1 =
      -(3 * R ^ 2 - c ^ 2) / (R ^ 2 - c ^ 2) := by
    rw [hxA, zero_mul, zero_div, zero_add, hyAyB, hβ]
    field_simp [hR.ne', hRc_ne]; ring
  have hSBB :
      ⟪T.points 1 - D.center, frameE1 D F⟫ ^ 2 / D.alpha +
        ⟪T.points 1 - D.center, frameE2 D F⟫ ^ 2 / D.beta - 1 =
      (3 * R ^ 2 - c ^ 2) / (R ^ 2 + c ^ 2) := by
    rw [hxB2, hyB2, hα, hβ]
    field_simp [hR.ne', hRc_ne, hsum_pos.ne']; ring
  have hquot :
      (-(3 * R ^ 2 - c ^ 2) / (R ^ 2 - c ^ 2)) / ((3 * R ^ 2 - c ^ 2) / (R ^ 2 + c ^ 2)) =
        -((R ^ 2 + c ^ 2) / (R ^ 2 - c ^ 2)) := by
    field_simp [h3pos.ne', hRc_ne, hsum_pos.ne']
  have hdiv_ab : D.semiMajor / D.semiMinor = (R ^ 2 + c ^ 2) / |R ^ 2 - c ^ 2| := by
    rw [hAxes.2.1, hAxes.2.2]
    field_simp [hR.ne', abs_ne_zero.mpr hRc_ne]
  rw [hSAB, hSBB, hquot, abs_neg, abs_div, abs_of_pos hsum_pos, hdiv_ab]

/-- Theorem `thm:7.3`(b): if `T` is circumscribed about a non-circular ellipse `D` (`a > b > 0`)
with `T.circumcenter = D.center`, is symmetric with respect to the focal axis with apex `A = T 0`
(`|AB| = |AC|`), and `P_tan` is the tangency point of `D` with side `AB`, then
`|A P_tan| / |P_tan B| = b / a`. -/
theorem thm_7_3_focal_axis
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} {P_tan : Plane}
    (hCirc : IsCircumscribed T D) (hEll : D.IsEllipse) (_hab : D.semiMinor < D.semiMajor)
    (hCenter : T.circumcenter = D.center)
    (hSym : IsSymmetricWrtFocalAxis D T)
    (hApex : dist (T.points 0) (T.points 1) = dist (T.points 0) (T.points 2))
    (hTan : D.IsTangentAt P_tan line[ℝ, T.points 0, T.points 1]) :
    dist (T.points 0) P_tan / dist P_tan (T.points 1) = D.semiMinor / D.semiMajor := by
  obtain ⟨F, hF, hFc, himg⟩ := (isSymmetricWrtFocalAxis_iff D T).mp hSym
  have hc : 0 < D.linearEccentricity := by
    rw [← D.dist_focus_center hF]; exact dist_pos.mpr hFc
  have hT : IsInPonceletFamily T.circumsphere D T :=
    (isInPonceletFamily_iff T.circumsphere D T).mpr ⟨rfl, hCirc⟩
  have hR : 0 < T.circumradius := T.circumradius_pos
  let r := reflectAcrossAxis D.center (F - D.center)
  have hinv : ∀ p, r (r p) = p := fun p ↦ by
    have ⟨hx1, hy1⟩ := reflectAcrossAxis_focal_coords hF hc (r p)
    have ⟨hx2, hy2⟩ := reflectAcrossAxis_focal_coords hF hc p
    exact frame_eq_of_coords hF hc (by linarith) (by linarith)
  have hnotall : ¬ (r (T.points 0) = T.points 0 ∧ r (T.points 1) = T.points 1 ∧
      r (T.points 2) = T.points 2) := by
    rintro ⟨h0, h1, h2⟩
    have hy0 : ⟪T.points 0 - D.center, frameE2 D F⟫ = 0 := by
      have ⟨_, hy⟩ := reflectAcrossAxis_focal_coords hF hc (T.points 0)
      change ⟪r (T.points 0) - D.center, frameE2 D F⟫ = _ at hy
      rw [h0] at hy; linarith
    have hy1 : ⟪T.points 1 - D.center, frameE2 D F⟫ = 0 := by
      have ⟨_, hy⟩ := reflectAcrossAxis_focal_coords hF hc (T.points 1)
      change ⟪r (T.points 1) - D.center, frameE2 D F⟫ = _ at hy
      rw [h1] at hy; linarith
    have hy2 : ⟪T.points 2 - D.center, frameE2 D F⟫ = 0 := by
      have ⟨_, hy⟩ := reflectAcrossAxis_focal_coords hF hc (T.points 2)
      change ⟪r (T.points 2) - D.center, frameE2 D F⟫ = _ at hy
      rw [h2] at hy; linarith
    exact triangle_not_all_y_zero hF hc T hy0 hy1 hy2
  have habsurd {j k : Fin 3} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk : j ≠ k)
      (hFix : r (T.points j) = T.points j) (hSwap : r (T.points 0) = T.points k)
      (heq_dist : dist (T.points 0) (T.points j) = dist (T.points 0) (T.points k)) : False := by
    obtain ⟨_, _, _, _, _, _, hd0j, hd0k⟩ :=
      focal_axis_apex_coords hCirc hCenter hF hc hj0 hjk hk0.symm hFix hSwap
    have hsq : dist (T.points 0) (T.points j) ^ 2 = dist (T.points 0) (T.points k) ^ 2 := by
      rw [heq_dist]
    rw [hd0j, hd0k] at hsq
    have hbad : (3 * T.circumradius ^ 2 + D.linearEccentricity ^ 2) *
        D.linearEccentricity ^ 2 = 0 := by
      have h1 : (3 * T.circumradius ^ 2 + D.linearEccentricity ^ 2) -
          (3 * T.circumradius ^ 2 + D.linearEccentricity ^ 2) *
            (T.circumradius ^ 2 - D.linearEccentricity ^ 2) / T.circumradius ^ 2 =
          (3 * T.circumradius ^ 2 + D.linearEccentricity ^ 2) *
            D.linearEccentricity ^ 2 / T.circumradius ^ 2 := by
        field_simp [hR.ne']; ring
      have h2 : (3 * T.circumradius ^ 2 + D.linearEccentricity ^ 2) *
          D.linearEccentricity ^ 2 / T.circumradius ^ 2 = 0 := by
        linarith [hsq]
      exact (div_eq_zero_iff.mp h2).resolve_right (pow_ne_zero 2 hR.ne')
    rcases mul_eq_zero.mp hbad with h1 | h2
    · have hpos2 : 0 < 3 * T.circumradius ^ 2 + D.linearEccentricity ^ 2 := by positivity
      linarith
    · exact hc.ne' (sq_eq_zero_iff.mp h2)
  have hFixSwap : r (T.points 0) = T.points 0 ∧ r (T.points 1) = T.points 2 := by
    rcases triangle_invol_fixed_and_swap hinv himg hnotall with h | h | h
    · exact h
    · exact absurd (habsurd (by decide) (by decide) (by decide) h.1 h.2 hApex) id
    · exact absurd (habsurd (by decide) (by decide) (by decide) h.1 h.2 hApex.symm) id
  obtain ⟨hyA, _, hcR, hxB2, hyB2, hxAxB, _, _⟩ :=
    focal_axis_apex_coords hCirc hCenter hF hc (by decide) (by decide) (by decide)
      hFixSwap.1 hFixSwap.2
  rw [frame_tangency_ratio_eq hCirc hF hc hTan]
  have hAxes := isEllipse_and_axes_of_poncelet_center hT hCenter
  rw [Affine.Simplex.circumsphere_radius] at hAxes
  set R := T.circumradius
  set c := D.linearEccentricity
  have hα : D.alpha = (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) := by
    rw [← D.semiMajor_sq, hAxes.2.1]; ring
  have hβ : D.beta = (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) := by
    have h1 : D.beta = |D.beta| := (abs_of_pos ((D.isEllipse_iff).mp hEll)).symm
    rw [h1, ← D.semiMinor_sq, hAxes.2.2, div_pow, sq_abs]; ring
  have hdiff_pos : 0 < R ^ 2 - c ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hcR)
  have hsum_pos : 0 < R ^ 2 + c ^ 2 := by positivity
  have h3pos : 0 < 3 * R ^ 2 + c ^ 2 := by positivity
  have hSAB :
      ⟪T.points 0 - D.center, frameE1 D F⟫ * ⟪T.points 1 - D.center, frameE1 D F⟫ / D.alpha +
        ⟪T.points 0 - D.center, frameE2 D F⟫ * ⟪T.points 1 - D.center, frameE2 D F⟫ / D.beta - 1 =
      -(3 * R ^ 2 + c ^ 2) / (R ^ 2 + c ^ 2) := by
    rw [hyA, zero_mul, zero_div, add_zero, hxAxB, hα]
    field_simp [hR.ne', hsum_pos.ne']; ring
  have hSBB :
      ⟪T.points 1 - D.center, frameE1 D F⟫ ^ 2 / D.alpha +
        ⟪T.points 1 - D.center, frameE2 D F⟫ ^ 2 / D.beta - 1 =
      (3 * R ^ 2 + c ^ 2) / (R ^ 2 - c ^ 2) := by
    rw [hxB2, hyB2, hα, hβ]
    field_simp [hR.ne', hdiff_pos.ne', hsum_pos.ne']; ring
  have hquot :
      (-(3 * R ^ 2 + c ^ 2) / (R ^ 2 + c ^ 2)) / ((3 * R ^ 2 + c ^ 2) / (R ^ 2 - c ^ 2)) =
        -((R ^ 2 - c ^ 2) / (R ^ 2 + c ^ 2)) := by
    field_simp [h3pos.ne', hdiff_pos.ne', hsum_pos.ne']
  have hdiv_ba : D.semiMinor / D.semiMajor = (R ^ 2 - c ^ 2) / (R ^ 2 + c ^ 2) := by
    rw [hAxes.2.1, hAxes.2.2, abs_of_pos hdiff_pos]
    field_simp [hR.ne', hsum_pos.ne']
  rw [hSAB, hSBB, hquot, abs_neg, abs_of_pos (div_pos hdiff_pos hsum_pos), hdiv_ba]

end Theorem73

section Theorem74

private lemma focus_extremal_vertex_symm {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hCirc : IsCircumscribed T D) (hFocus : D.IsFocus T.circumcenter)
    (hc : 0 < D.linearEccentricity)
    (hyA : ⟪T.points 0 - D.center, frameE2 D T.circumcenter⟫ = 0) :
    let F := T.circumcenter
    ⟪T.points 2 - D.center, frameE1 D F⟫ = ⟪T.points 1 - D.center, frameE1 D F⟫ ∧
      ⟪T.points 2 - D.center, frameE2 D F⟫ = -⟪T.points 1 - D.center, frameE2 D F⟫ ∧
      ⟪T.points 1 - D.center, frameE2 D F⟫ ≠ 0 := by
  set F := T.circumcenter
  have hT : IsInPonceletFamily T.circumsphere D T :=
    (isInPonceletFamily_iff T.circumsphere D T).mpr ⟨rfl, hCirc⟩
  obtain ⟨T', hT', hp0, hp1, hp2⟩ := reflect_focal_preserves_poncelet hT hFocus hc rfl
  let r := reflectAcrossAxis D.center (F - D.center)
  have hrA : r (T.points 0) = T.points 0 := by
    have ⟨hx, hy⟩ := reflectAcrossAxis_focal_coords hFocus hc (T.points 0)
    exact frame_eq_of_coords hFocus hc hx (by linarith)
  have hrange : Set.range T'.points = Set.range T.points :=
    poncelet_unique_triangle_at_vertex hT' hT
      ⟨0, by change T'.points 0 = r (T.points 0) at hp0; rw [hp0, hrA]⟩ ⟨0, rfl⟩
  have himg : r '' Set.range T.points = Set.range T.points := by
    conv_rhs => rw [← hrange]
    ext p
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
        [exact hp0; exact hp1; exact hp2]
    · rintro ⟨i, rfl⟩
      refine ⟨T.points i, ⟨i, rfl⟩, ?_⟩
      fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
        [exact hp0.symm; exact hp1.symm; exact hp2.symm]
  have hinv : ∀ p, r (r p) = p := fun p ↦ by
    have ⟨hx1, hy1⟩ := reflectAcrossAxis_focal_coords hFocus hc (r p)
    have ⟨hx2, hy2⟩ := reflectAcrossAxis_focal_coords hFocus hc p
    exact frame_eq_of_coords hFocus hc (by linarith) (by linarith)
  have hnotall : ¬ (r (T.points 0) = T.points 0 ∧ r (T.points 1) = T.points 1 ∧
      r (T.points 2) = T.points 2) := by
    rintro ⟨h0, h1, h2⟩
    have hy0 : ⟪T.points 0 - D.center, frameE2 D F⟫ = 0 := by
      have ⟨_, hy⟩ := reflectAcrossAxis_focal_coords hFocus hc (T.points 0)
      change ⟪r (T.points 0) - D.center, frameE2 D F⟫ = _ at hy
      rw [h0] at hy; linarith
    have hy1 : ⟪T.points 1 - D.center, frameE2 D F⟫ = 0 := by
      have ⟨_, hy⟩ := reflectAcrossAxis_focal_coords hFocus hc (T.points 1)
      change ⟪r (T.points 1) - D.center, frameE2 D F⟫ = _ at hy
      rw [h1] at hy; linarith
    have hy2 : ⟪T.points 2 - D.center, frameE2 D F⟫ = 0 := by
      have ⟨_, hy⟩ := reflectAcrossAxis_focal_coords hFocus hc (T.points 2)
      change ⟪r (T.points 2) - D.center, frameE2 D F⟫ = _ at hy
      rw [h2] at hy; linarith
    exact triangle_not_all_y_zero hFocus hc T hy0 hy1 hy2
  have hrBC : r (T.points 1) = T.points 2 := by
    rcases triangle_invol_fixed_and_swap hinv himg hnotall with h | h | h
    · exact h.2
    · exfalso
      have h02 : T.points 0 = T.points 2 := by rw [← hrA, h.2]
      exact T.independent.injective.ne (by decide) h02
    · exfalso
      have h01 : T.points 0 = T.points 1 := by rw [← hrA, h.2]
      exact T.independent.injective.ne (by decide) h01
  have ⟨hxB, hyB⟩ := reflectAcrossAxis_focal_coords hFocus hc (T.points 1)
  change ⟪r (T.points 1) - D.center, frameE1 D F⟫ = _ at hxB
  change ⟪r (T.points 1) - D.center, frameE2 D F⟫ = _ at hyB
  rw [hrBC] at hxB hyB
  have hyB_ne : ⟪T.points 1 - D.center, frameE2 D F⟫ ≠ 0 := by
    intro h0
    have h12 : T.points 1 = T.points 2 :=
      frame_eq_of_coords hFocus hc hxB.symm (by linarith)
    exact T.independent.injective.ne (by decide) h12
  exact ⟨hxB, hyB, hyB_ne⟩

private lemma focus_other_coords {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) :
    ⟪Equiv.pointReflection D.center F - D.center, frameE1 D F⟫ = -D.linearEccentricity ∧
      ⟪Equiv.pointReflection D.center F - D.center, frameE2 D F⟫ = 0 := by
  have hsub : Equiv.pointReflection D.center F - D.center = -(F - D.center) := by
    simp only [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel
  rw [hsub, inner_neg_left, inner_neg_left, (frame_focus_coords hF hc).1,
    (frame_focus_coords hF hc).2, neg_zero]
  exact ⟨rfl, rfl⟩

private lemma focus_vertical_chord_x_sq {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hCirc : IsCircumscribed T D) (hFocus : D.IsFocus T.circumcenter)
    (hc : 0 < D.linearEccentricity)
    (hxBC : ⟪T.points 2 - D.center, frameE1 D T.circumcenter⟫ =
      ⟪T.points 1 - D.center, frameE1 D T.circumcenter⟫)
    (hyBC : ⟪T.points 2 - D.center, frameE2 D T.circumcenter⟫ =
      -⟪T.points 1 - D.center, frameE2 D T.circumcenter⟫)
    (hyB_ne : ⟪T.points 1 - D.center, frameE2 D T.circumcenter⟫ ≠ 0) :
    ⟪T.points 1 - D.center, frameE1 D T.circumcenter⟫ ^ 2 = D.alpha := by
  have htan_BC : D.IsTangent line[ℝ, T.points 1, T.points 2] :=
    isCircumscribed_tangent_line hCirc (by decide)
  have hdual_BC := frame_dual_conic_eq hFocus hc htan_BC
  dsimp only at hdual_BC
  rw [hxBC, hyBC] at hdual_BC
  set xB := ⟪T.points 1 - D.center, frameE1 D T.circumcenter⟫
  set yB := ⟪T.points 1 - D.center, frameE2 D T.circumcenter⟫
  have hfac : (D.alpha - xB ^ 2) * (4 * yB ^ 2) = 0 := by
    have : D.alpha * (-yB - yB) ^ 2 + D.beta * (xB - xB) ^ 2 = (xB * -yB - yB * xB) ^ 2 :=
      hdual_BC
    linarith
  have hαeq : D.alpha - xB ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero 2 hyB_ne))
  linarith

private lemma focus_axis_point_mem_and_dist {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hFocus : D.IsFocus T.circumcenter) (hc : 0 < D.linearEccentricity) (s : ℝ) (hs : s ^ 2 = 1) :
    let F := T.circumcenter
    let F' := Equiv.pointReflection D.center F
    let p := D.center + (D.linearEccentricity + s * T.circumradius) • frameE1 D F
    p ∈ T.circumsphere ∧
      dist p F' ^ 2 =
        T.circumradius ^ 2 +
          4 * D.linearEccentricity * (D.linearEccentricity + s * T.circumradius) := by
  intro F F' p
  set R := T.circumradius
  set c := D.linearEccentricity
  have hR : 0 < R := T.circumradius_pos
  have hp_coords : ⟪p - D.center, frameE1 D F⟫ = c + s * R ∧
      ⟪p - D.center, frameE2 D F⟫ = 0 := by
    dsimp only [p]
    rw [add_sub_cancel_left, inner_smul_left, inner_smul_left,
      frame_inner_e1_e1 hFocus hc, frame_inner_e1_e2, conj_trivial, mul_one, mul_zero]
    exact ⟨rfl, rfl⟩
  have hF'_coords := focus_other_coords hFocus hc
  refine ⟨?_, ?_⟩
  · rw [EuclideanGeometry.mem_sphere, Affine.Simplex.circumsphere_center,
      Affine.Simplex.circumsphere_radius]
    have hd2 : dist p F ^ 2 = R ^ 2 := by
      rw [frame_dist_sq hFocus hc, hp_coords.1, hp_coords.2,
        (frame_focus_coords hFocus hc).1, (frame_focus_coords hFocus hc).2]
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
    exact (sq_eq_sq₀ dist_nonneg hR.le).mp hd2
  · rw [frame_dist_sq hFocus hc, hp_coords.1, hp_coords.2, hF'_coords.1, hF'_coords.2]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

private lemma focus_extremal_tangency_ratio
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} {P_tan : Plane}
    (hCirc : IsCircumscribed T D) (hFocus : D.IsFocus T.circumcenter)
    (hc : 0 < D.linearEccentricity)
    (hTan : D.IsTangentAt P_tan line[ℝ, T.points 0, T.points 1])
    (s : ℝ) (hs : s ^ 2 = 1)
    (hExt : ∀ p ∈ T.circumsphere,
      s * dist p (Equiv.pointReflection D.center T.circumcenter) ^ 2 ≤
        s * dist (T.points 0) (Equiv.pointReflection D.center T.circumcenter) ^ 2) :
    dist (T.points 0) P_tan / dist P_tan (T.points 1) = |1 + s * D.eccentricity| ∧
      0 ≤ D.eccentricity := by
  set F := T.circumcenter
  set F' := Equiv.pointReflection D.center F
  set R := T.circumradius
  set c := D.linearEccentricity
  have hT : IsInPonceletFamily T.circumsphere D T :=
    (isInPonceletFamily_iff T.circumsphere D T).mpr ⟨rfl, hCirc⟩
  have hR : 0 < R := T.circumradius_pos
  have hc3 : 2 * c < 3 * R := by
    simpa [Affine.Simplex.circumsphere_radius] using poncelet_focus_circumradius_ineq hT hFocus
  have hAxes := axes_of_poncelet_focus hT hFocus
  rw [Affine.Simplex.circumsphere_radius] at hAxes
  have hα : D.alpha = R ^ 2 / 4 := by rw [← D.semiMajor_sq, hAxes.1]; ring
  have hβ : D.beta = R ^ 2 / 4 - c ^ 2 := by
    have := D.alpha_eq_beta_add_linearEccentricity_sq; linarith
  have hR2c_ne : R - 2 * c ≠ 0 := by
    intro h0; exact D.beta_ne_zero (by rw [hβ, sub_eq_zero.mp h0]; ring)
  have hR2c_sum : R + 2 * c ≠ 0 := by linarith
  have hdiff_ne : R ^ 2 - 4 * c ^ 2 ≠ 0 := by
    rw [show R ^ 2 - 4 * c ^ 2 = (R - 2 * c) * (R + 2 * c) by ring]
    exact mul_ne_zero hR2c_ne hR2c_sum
  have hR2sc_ne : R + 2 * s * c ≠ 0 := by
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · intro h0; exact hR2c_sum (by linear_combination h0)
    · intro h0; exact hR2c_ne (by linear_combination h0)
  have ⟨hp_mem, hdist_p_F'⟩ := focus_axis_point_mem_and_dist hFocus hc s hs
  have hsq_le := hExt _ hp_mem
  have hdp : dist (D.center + (c + s * R) • frameE1 D F) F' ^ 2 = R ^ 2 + 4 * c * (c + s * R) :=
    hdist_p_F'
  set xA := ⟪T.points 0 - D.center, frameE1 D F⟫
  set yA := ⟪T.points 0 - D.center, frameE2 D F⟫
  have hA_circ : (xA - c) ^ 2 + yA ^ 2 = R ^ 2 := by
    have hd : dist (T.points 0) F ^ 2 = R ^ 2 := by rw [T.dist_circumcenter_eq_circumradius 0]
    rw [frame_dist_sq hFocus hc, (frame_focus_coords hFocus hc).1,
      (frame_focus_coords hFocus hc).2] at hd
    simpa [xA, yA] using hd
  have hF'_coords := focus_other_coords hFocus hc
  have hdistA_F' : dist (T.points 0) F' ^ 2 = R ^ 2 + 4 * c * xA := by
    rw [frame_dist_sq hFocus hc, hF'_coords.1, hF'_coords.2]
    change (xA - -c) ^ 2 + (yA - 0) ^ 2 = R ^ 2 + 4 * c * xA
    linear_combination hA_circ
  have hxA : xA = c + s * R := by
    have hle1 : s * (c + s * R) ≤ s * xA := by
      have h1 : s * (R ^ 2 + 4 * c * (c + s * R)) ≤ s * (R ^ 2 + 4 * c * xA) := by
        rw [← hdp, ← hdistA_F']; exact hsq_le
      have h2 : 0 ≤ (4 * c) * (s * xA - s * (c + s * R)) := by linarith [h1]
      linarith [(mul_nonneg_iff_of_pos_left (by positivity)).mp h2]
    have hle2 : s * xA ≤ s * (c + s * R) := by
      have hprod : (s * xA - s * (c + s * R)) * (s * xA - s * (c + s * R) + 2 * R) = -yA ^ 2 := by
        rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linear_combination hA_circ
      have hnonpos : (s * xA - s * (c + s * R)) * (s * xA - s * (c + s * R) + 2 * R) ≤ 0 := by
        linarith [sq_nonneg yA]
      by_contra! hlt
      have hpos_prod : 0 < (s * xA - s * (c + s * R)) * (s * xA - s * (c + s * R) + 2 * R) :=
        mul_pos (sub_pos.mpr hlt) (by linarith [hR])
      linarith
    have hseq : s * xA = s * (c + s * R) := le_antisymm hle2 hle1
    calc xA = s ^ 2 * xA := by rw [hs, one_mul]
      _ = s * (s * xA) := by ring
      _ = s * (s * (c + s * R)) := by rw [hseq]
      _ = s ^ 2 * (c + s * R) := by ring
      _ = c + s * R := by rw [hs, one_mul]
  have hyA : yA = 0 := by
    have hy2 : yA ^ 2 = 0 := by
      rw [hxA] at hA_circ
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith
    exact sq_eq_zero_iff.mp hy2
  obtain ⟨hxBC, hyBC, hyB_ne⟩ := focus_extremal_vertex_symm hCirc hFocus hc hyA
  set xB := ⟪T.points 1 - D.center, frameE1 D F⟫
  set yB := ⟪T.points 1 - D.center, frameE2 D F⟫
  have hB_circ : (xB - c) ^ 2 + yB ^ 2 = R ^ 2 := by
    have hd : dist (T.points 1) F ^ 2 = R ^ 2 := by rw [T.dist_circumcenter_eq_circumradius 1]
    rw [frame_dist_sq hFocus hc, (frame_focus_coords hFocus hc).1,
      (frame_focus_coords hFocus hc).2] at hd
    simpa [xB, yB] using hd
  have hxB2 : xB ^ 2 = R ^ 2 / 4 := by
    linarith [focus_vertical_chord_x_sq hCirc hFocus hc hxBC hyBC hyB_ne, hα]
  have htan_AB : D.IsTangent line[ℝ, T.points 0, T.points 1] :=
    (CentralConic.isTangent_iff D _).mpr ⟨P_tan, hTan⟩
  have hdual_AB := frame_dual_conic_eq hFocus hc htan_AB
  dsimp only at hdual_AB
  have hxB : xB = -(s * (R / 2)) := by
    have hsq : xB ^ 2 = (s * (R / 2)) ^ 2 := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exfalso
      have hyB2 : yB ^ 2 = (R + 2 * s * c) * (3 * R - 2 * s * c) / 4 := by
        rw [hpos] at hB_circ
        rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith
      have hbad : (R + 2 * s * c) ^ 2 * R ^ 2 = 0 := by
        have h1 : D.alpha * (yB - yA) ^ 2 + D.beta * (xB - xA) ^ 2 - (xA * yB - yA * xB) ^ 2 =
            -(R + 2 * s * c) ^ 2 * R ^ 2 / 2 := by
          rw [hxA, hyA, hpos, sub_zero, zero_mul, sub_zero, mul_pow, hyB2, hα, hβ]
          rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
        have h4 : -(R + 2 * s * c) ^ 2 * R ^ 2 / 2 = 0 := by linarith [hdual_AB]
        linarith
      exact mul_ne_zero (pow_ne_zero 2 hR2sc_ne) (pow_ne_zero 2 hR.ne') hbad
    · exact hneg
  have hyB2 : yB ^ 2 = (R - 2 * s * c) * (3 * R + 2 * s * c) / 4 := by
    rw [hxB] at hB_circ
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith
  rw [frame_tangency_ratio_eq hCirc hFocus hc hTan]
  have hSAB : xA * xB / D.alpha + yA * yB / D.beta - 1 = -(3 * R + 2 * s * c) / R := by
    rw [hxA, hyA, hxB, hα]
    field_simp [hR.ne']
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
  have hSBB :
      xB ^ 2 / D.alpha + yB ^ 2 / D.beta - 1 = (3 * R + 2 * s * c) / (R + 2 * s * c) := by
    rw [hxB2, hyB2, hα, hβ]
    field_simp [hR.ne', hdiff_ne]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
  have h3pos : 0 < 3 * R + 2 * s * c := by
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith
  have hquot :
      (-(3 * R + 2 * s * c) / R) / ((3 * R + 2 * s * c) / (R + 2 * s * c)) =
        -((R + 2 * s * c) / R) := by
    field_simp [h3pos.ne', hR.ne', hR2sc_ne]
  have hecc : 1 + s * D.eccentricity = (R + 2 * s * c) / R := by
    rw [D.eccentricity_def, hAxes.1]
    change 1 + s * (c / (R / 2)) = (R + 2 * s * c) / R
    field_simp [hR.ne']
  have he0 : 0 ≤ D.eccentricity := by
    rw [D.eccentricity_def, hAxes.1]
    positivity
  refine ⟨?_, he0⟩
  rw [hSAB, hSBB, hquot, abs_neg, hecc]

/-- Theorem `thm:7.4`(a): if `T` is circumscribed about a non-circular central conic `D` with focus
`O = T.circumcenter`, vertex `A = T 0` is closest on `T.circumsphere` to the other focus `F'`, and
`P_tan` is the tangency point of `D` with side `AB`, then `|A P_tan| / |P_tan B| = |1 - e|`
(uniformly for ellipses and hyperbolas). -/
theorem thm_7_4_closest
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} {P_tan : Plane}
    (hCirc : IsCircumscribed T D) (hFocus : D.IsFocus T.circumcenter)
    (hc : 0 < D.linearEccentricity)
    (hClosest : ∀ p ∈ T.circumsphere,
      dist (T.points 0) (Equiv.pointReflection D.center T.circumcenter) ≤
        dist p (Equiv.pointReflection D.center T.circumcenter))
    (hTan : D.IsTangentAt P_tan line[ℝ, T.points 0, T.points 1]) :
    dist (T.points 0) P_tan / dist P_tan (T.points 1) = |1 - D.eccentricity| := by
  have h := focus_extremal_tangency_ratio hCirc hFocus hc hTan (-1) (by norm_num) fun p hp ↦ by
    have hle := pow_le_pow_left₀ dist_nonneg (hClosest p hp) 2
    linarith
  simpa [neg_one_mul, ← sub_eq_add_neg] using h.1

/-- Theorem `thm:7.4`(b): if `T` is circumscribed about a non-circular central conic `D` with focus
`O = T.circumcenter`, vertex `A = T 0` is farthest on `T.circumsphere` from the other focus `F'`,
and `P_tan` is the tangency point of `D` with side `AB`, then `|A P_tan| / |P_tan B| = 1 + e`. -/
theorem thm_7_4_farthest
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} {P_tan : Plane}
    (hCirc : IsCircumscribed T D) (hFocus : D.IsFocus T.circumcenter)
    (hc : 0 < D.linearEccentricity)
    (hFarthest : ∀ p ∈ T.circumsphere,
      dist p (Equiv.pointReflection D.center T.circumcenter) ≤
        dist (T.points 0) (Equiv.pointReflection D.center T.circumcenter))
    (hTan : D.IsTangentAt P_tan line[ℝ, T.points 0, T.points 1]) :
    dist (T.points 0) P_tan / dist P_tan (T.points 1) = 1 + D.eccentricity := by
  have h := focus_extremal_tangency_ratio hCirc hFocus hc hTan 1 (by norm_num) fun p hp ↦ by
    have hle := pow_le_pow_left₀ dist_nonneg (hFarthest p hp) 2
    linarith
  have hpos : 0 < 1 + D.eccentricity := by linarith [h.2]
  simpa [one_mul, abs_of_pos hpos] using h.1

end Theorem74

end Papers.arxiv_2603_28822
