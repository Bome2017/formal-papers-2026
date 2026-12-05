module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gábor P. Nagy, Douglas S. McNeil, Attila Vajda,
"Carlet's cyclic-additive conjecture for the Kasami monomials", arXiv:2610.07905,
https://arxiv.org/abs/2610.07905. Original paper copyright (c) 2026 Gábor P. Nagy,
Douglas S. McNeil, Attila Vajda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_07905.FermatCubic

/-!
# Frobenius Endomorphism, `ℤ[π]` Factorisation, and Quotient Coordinates on the Fermat Cubic

This module formalizes the Frobenius endomorphism on the projective Fermat cubic in characteristic
two, its complex-multiplication relation `π² = [-2]`, the odd-dimension rational kernel theorem,
and the even-dimension `ℤ[π]` factorisation, group annihilator, and explicit degree-three quotient
coordinates from Sections 8.1 and 8.3--8.4 of Gábor P. Nagy, Douglas S. McNeil, and Attila Vajda,
*Carlet's cyclic-additive conjecture for the Kasami monomials* (`arXiv:2610.07905`).

## Main declarations

- Affine Hessian addition laws and `3`-torsion points:
  `FermatCubic.hessian_eq_zero_iff`, `FermatCubic.neg_mkAffine`, `FermatCubic.two_nsmul_mkAffine`,
  `FermatCubic.three_nsmul_mkAffine_eq_zero_iff`, `FermatCubic.mkAffine_add_mkAffine`,
  `FermatCubic.mkAffine_add_mkInf`, `FermatCubic.three_nsmul_mkInf`, `FermatCubic.T3`,
  `FermatCubic.neg_mkProj_add_T3`.
- Frobenius endomorphism and odd-dimension rational kernel:
  `FermatCubic.frob`, `FermatCubic.frob_frob`, `FermatCubic.add_frob_eq_zero_iff`,
  `FermatCubic.iterate_frob_eq_self`, `FermatCubic.add_iterate_frob_eq_zero_iff`,
  `FermatCubic.bijective_add_iterate_frob`, `FermatCubic.bijective_neg_add_iterate_frob_add_T3`.
- Even-dimension `ℤ[π]` factorisation, annihilator, and explicit quotient coordinates:
  `FermatCubic.factorCoeffA`, `FermatCubic.factorCoeffB`, `FermatCubic.factorG`,
  `FermatCubic.factorH`, `FermatCubic.add_factorG`, `FermatCubic.factorG_add`,
  `FermatCubic.factorH_factorG`, `FermatCubic.factorG_factorH`, `FermatCubic.bijective_factorG`,
  `FermatCubic.annihilatorConst`, `FermatCubic.annihilator`, `FermatCubic.annihilator_zsmul`,
  `FermatCubic.bijective_factorG_point`, `FermatCubic.quotientT_cub`,
  `FermatCubic.quotient_hessianD0_ne_zero`, `FermatCubic.mkAffine_add_frob_quotient`.

## Source correspondence

`conjecture-proof-v3.tex` (`arXiv:2610.07905`) under standard Lean
axioms:
- Section 8.1:
  `FermatCubic.hessian_eq_zero_iff`, `FermatCubic.neg_mkAffine`, `FermatCubic.two_nsmul_mkAffine`,
  `FermatCubic.three_nsmul_mkAffine_eq_zero_iff`, `FermatCubic.mkAffine_add_mkAffine`,
  `FermatCubic.mkAffine_add_mkInf`, `FermatCubic.three_nsmul_mkInf`, `FermatCubic.T3`,
  `FermatCubic.neg_mkProj_add_T3`,
  `FermatCubic.frob`, `FermatCubic.frob_frob`, `FermatCubic.add_frob_eq_zero_iff`,
  `FermatCubic.iterate_frob_eq_self`.
- Section 8.3:
  `FermatCubic.add_iterate_frob_eq_zero_iff`, `FermatCubic.bijective_add_iterate_frob`,
  `FermatCubic.bijective_neg_add_iterate_frob_add_T3`.
- Section 8.4:
  `FermatCubic.factorCoeffA`, `FermatCubic.factorCoeffB`, `FermatCubic.factorG`,
  `FermatCubic.factorH`, `FermatCubic.add_factorG`, `FermatCubic.factorG_add`,
  `FermatCubic.factorH_factorG`, `FermatCubic.factorG_factorH`, `FermatCubic.bijective_factorG`,
  `FermatCubic.annihilatorConst`, `FermatCubic.annihilator`, `FermatCubic.annihilator_zsmul`,
  `FermatCubic.bijective_factorG_point`, `FermatCubic.quotientT_cub`,
  `FermatCubic.quotient_hessianD0_ne_zero`, `FermatCubic.mkAffine_add_frob_quotient`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07905.FermatCubic

section AffineHessianLaws

open scoped CharTwo

variable {L : Type*} [Field L] [CharP L 2]

omit [CharP L 2] in
private lemma affine_triple_ne_zero (w t : L) : (w, t, (1 : L)) ≠ (0, 0, 0) := by
  simp

omit [CharP L 2] in
private lemma inf_triple_ne_zero (a : L) : ((1 : L), a, (0 : L)) ≠ (0, 0, 0) := by
  simp

private lemma affine_triple_cubic {w t : L} (h : w ^ 3 + t ^ 3 = 1) :
    w ^ 3 + t ^ 3 + (1 : L) ^ 3 = 0 := by
  rw [h, one_pow, CharTwo.add_self_eq_zero]

private lemma inf_triple_cubic {a : L} (ha : a ^ 3 = 1) :
    (1 : L) ^ 3 + a ^ 3 + (0 : L) ^ 3 = 0 := by
  rw [one_pow, ha, zero_pow three_ne_zero, add_zero, CharTwo.add_self_eq_zero]

omit [CharP L 2] in
private lemma map_triple_cubic {L' : Type*} [Field L'] (f : L →+* L') {X Y Z : L}
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    (f X) ^ 3 + (f Y) ^ 3 + (f Z) ^ 3 = 0 := by
  simpa [map_add, map_pow] using congr_arg f hcub

/-! ### Affine Hessian addition laws and 3-torsion -/

/-- Part (1) of the affine Hessian addition laws: `D₀`, `Nₓ`, and `N_y` vanish simultaneously if
and only if `(w₁, t₁) - (w₂, t₂)` is a point at infinity. -/
theorem hessian_eq_zero_iff {w₁ t₁ w₂ t₂ : L}
    (h₁ : w₁ ^ 3 + t₁ ^ 3 = 1) (h₂ : w₂ ^ 3 + t₂ ^ 3 = 1) :
    (hessianD0 w₁ t₁ w₂ t₂ = 0 ∧ hessianNx w₁ t₁ w₂ t₂ = 0 ∧ hessianNy w₁ t₁ w₂ t₂ = 0) ↔
      ∃ (a : L) (ha : a ^ 3 = 1), mkAffine w₁ t₁ h₁ - mkAffine w₂ t₂ h₂ = mkInf a ha := by
  have hM := projHessian_eq_zero_iff (affine_triple_ne_zero w₁ t₁) (affine_triple_cubic h₁)
    (affine_triple_ne_zero w₂ t₂) (affine_triple_cubic h₂)
  rw [projHessianX_one, projHessianY_one, projHessianZ_one, Prod.mk.injEq, Prod.mk.injEq] at hM
  rw [mkAffine_def, mkAffine_def, ← hM]
  tauto

/-- Part (4a) of the affine Hessian addition laws: `-(w, t) = (t, w)`. -/
@[simp, grind =]
theorem neg_mkAffine (w t : L) (h : w ^ 3 + t ^ 3 = 1) :
    -mkAffine w t h = mkAffine t w (by rw [add_comm]; exact h) := by
  rw [mkAffine_def, neg_mkProj, mkAffine_def]

/-- Part (4b) of the affine Hessian addition laws: `[2](w, t) = (t⁴, w⁴)`. -/
theorem two_nsmul_mkAffine (w t : L) (h : w ^ 3 + t ^ 3 = 1) :
    (2 : ℕ) • mkAffine w t h =
      mkAffine (t ^ 4) (w ^ 4) (by
        have h4 : (t ^ 4) ^ 3 + (w ^ 4) ^ 3 = (w ^ 3 + t ^ 3) ^ 4 := by ring_nf; simp
        rw [h4, h, one_pow]) := by
  rw [mkAffine_def, two_nsmul_mkProj, mkAffine_def, mkProj_eq_mkProj_iff]
  exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩

/-- Part (2) of the affine Hessian addition laws: an affine Fermat point `(w, t)` is `3`-torsion
if and only if `w = 0` or `t = 0`. -/
theorem three_nsmul_mkAffine_eq_zero_iff (w t : L) (h : w ^ 3 + t ^ 3 = 1) :
    (3 : ℕ) • mkAffine w t h = 0 ↔ w = 0 ∨ t = 0 := by
  have h3 : (3 : ℕ) • mkAffine w t h = 0 ↔ (2 : ℕ) • mkAffine w t h = -mkAffine w t h := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, add_eq_zero_iff_eq_neg]
  rw [h3, two_nsmul_mkAffine, neg_mkAffine, mkAffine_inj]
  have hw4 : w ^ 4 = w ↔ w = 0 ∨ w ^ 3 = 1 := by
    by_cases hw : w = 0
    · simp [hw]
    · constructor
      · intro h4
        right
        exact mul_left_cancel₀ hw (by rw [← pow_succ', h4, mul_one])
      · rintro (rfl | h3')
        · exact absurd rfl hw
        · rw [pow_succ', h3', mul_one]
  have ht4 : t ^ 4 = t ↔ t = 0 ∨ t ^ 3 = 1 := by
    by_cases ht : t = 0
    · simp [ht]
    · constructor
      · intro h4
        right
        exact mul_left_cancel₀ ht (by rw [← pow_succ', h4, mul_one])
      · rintro (rfl | h3')
        · exact absurd rfl ht
        · rw [pow_succ', h3', mul_one]
  rw [hw4, ht4]
  constructor
  · rintro ⟨ht, hw⟩
    rcases ht with rfl | ht3
    · right; rfl
    · rcases hw with rfl | hw3
      · left; rfl
      · exfalso
        have h11 : (1 : L) + 1 = 1 := by
          have h' := h
          rw [hw3, ht3] at h'
          exact h'
        simp at h11
  · rintro (rfl | rfl)
    · have ht3 : t ^ 3 = 1 := by simpa using h
      exact ⟨Or.inr ht3, Or.inl rfl⟩
    · have hw3 : w ^ 3 = 1 := by simpa using h
      exact ⟨Or.inl rfl, Or.inr hw3⟩

lemma hessian_cubic_div {w₁ t₁ w₂ t₂ : L}
    (h₁ : w₁ ^ 3 + t₁ ^ 3 = 1) (h₂ : w₂ ^ 3 + t₂ ^ 3 = 1)
    (hd : hessianD0 w₁ t₁ w₂ t₂ ≠ 0) :
    (hessianNx w₁ t₁ w₂ t₂ / hessianD0 w₁ t₁ w₂ t₂) ^ 3 +
      (hessianNy w₁ t₁ w₂ t₂ / hessianD0 w₁ t₁ w₂ t₂) ^ 3 = 1 := by
  have hcub := projHessian_cubic (affine_triple_cubic h₁) (affine_triple_cubic h₂)
  rw [projHessianX_one, projHessianY_one, projHessianZ_one] at hcub
  exact div_cubic_of_proj hd hcub

/-- Part (3) of the affine Hessian addition laws: if `D₀ ≠ 0`, then
`(w₁, t₁) + (w₂, t₂) = (Nₓ / D₀, N_y / D₀)`. -/
theorem mkAffine_add_mkAffine {w₁ t₁ w₂ t₂ : L}
    (h₁ : w₁ ^ 3 + t₁ ^ 3 = 1) (h₂ : w₂ ^ 3 + t₂ ^ 3 = 1)
    (hd : hessianD0 w₁ t₁ w₂ t₂ ≠ 0) :
    mkAffine w₁ t₁ h₁ + mkAffine w₂ t₂ h₂ =
      mkAffine (hessianNx w₁ t₁ w₂ t₂ / hessianD0 w₁ t₁ w₂ t₂)
        (hessianNy w₁ t₁ w₂ t₂ / hessianD0 w₁ t₁ w₂ t₂) (hessian_cubic_div h₁ h₂ hd) := by
  have hne₃ : (projHessianX w₁ t₁ 1 w₂ t₂ 1, projHessianY w₁ t₁ 1 w₂ t₂ 1,
      projHessianZ w₁ t₁ 1 w₂ t₂ 1) ≠ (0, 0, 0) := by
    intro h
    simp only [Prod.mk.injEq, projHessianZ_one] at h
    exact hd h.2.2
  rw [mkAffine_def, mkAffine_def, mkProj_add_mkProj _ _ _ _ hne₃]
  have hdiv := mkProj_eq_mkAffine_of_ne_zero hne₃
    (projHessian_cubic (affine_triple_cubic h₁) (affine_triple_cubic h₂))
    (by rw [projHessianZ_one]; exact hd)
  rw [hdiv, mkAffine_inj]
  exact ⟨by rw [projHessianX_one, projHessianZ_one], by rw [projHessianY_one, projHessianZ_one]⟩

/-- Part (5a) of the affine Hessian addition laws: translation by a point at infinity
`(w, t) + (1 : a : 0) = (a * w, a² * t)` for `a³ = 1`. -/
@[simp, grind =]
theorem mkAffine_add_mkInf (w t a : L) (h : w ^ 3 + t ^ 3 = 1) (ha : a ^ 3 = 1) :
    mkAffine w t h + mkInf a ha =
      mkAffine (a * w) (a ^ 2 * t) (by
        calc (a * w) ^ 3 + (a ^ 2 * t) ^ 3 = a ^ 3 * w ^ 3 + (a ^ 3) ^ 2 * t ^ 3 := by ring
          _ = w ^ 3 + t ^ 3 := by rw [ha]; ring
          _ = 1 := h) := by
  have ha_ne : a ≠ 0 := by intro ha0; subst ha0; simp at ha
  have hZ : projHessianZ w t 1 1 a 0 = a := by rw [projHessianZ_def]; ring
  have hX : projHessianX w t 1 1 a 0 = a ^ 2 * w := by rw [projHessianX_def]; ring
  have hY : projHessianY w t 1 1 a 0 = t := by rw [projHessianY_def]; ring
  have hne₃ : (projHessianX w t 1 1 a 0, projHessianY w t 1 1 a 0,
      projHessianZ w t 1 1 a 0) ≠ (0, 0, 0) := by
    intro hc
    simp only [Prod.mk.injEq, hZ] at hc
    exact ha_ne hc.2.2
  rw [mkAffine_def, mkInf_def, mkProj_add_mkProj _ _ _ _ hne₃]
  have hdiv := mkProj_eq_mkAffine_of_ne_zero hne₃
    (projHessian_cubic (affine_triple_cubic h) (inf_triple_cubic ha)) (by rwa [hZ])
  rw [hdiv]
  simp only [mkAffine_inj, hX, hY, hZ]
  constructor
  · apply mul_right_cancel₀ ha_ne
    calc (a ^ 2 * w / a) * a = a ^ 2 * w := div_mul_cancel₀ _ ha_ne
      _ = (a * w) * a := by ring
  · apply mul_right_cancel₀ ha_ne
    calc (t / a) * a = t := div_mul_cancel₀ t ha_ne
      _ = a ^ 3 * t := by rw [ha, one_mul]
      _ = (a ^ 2 * t) * a := by ring

/-- Part (5b) of the affine Hessian addition laws: every point at infinity is `3`-torsion. -/
@[simp]
theorem three_nsmul_mkInf (a : L) (ha : a ^ 3 = 1) :
    (3 : ℕ) • mkInf a ha = 0 := by
  have ha2_3 : (a ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, ha, one_pow]
  have h2 : (2 : ℕ) • mkInf a ha = mkInf (a ^ 2) ha2_3 := by
    rw [mkInf_def, two_nsmul_mkProj]
    have ha_ne : a ≠ 0 := by intro h0; subst h0; simp at ha
    rw [mkInf_def, mkProj_eq_mkProj_iff]
    refine ⟨(a ^ 4)⁻¹, inv_ne_zero (pow_ne_zero 4 ha_ne), ?_, ?_, by simp⟩
    · exact (inv_mul_cancel₀ (pow_ne_zero 4 ha_ne)).symm
    · have ha4 : a ^ 4 = a := by rw [pow_succ, ha, one_mul]
      rw [ha4, one_pow]
      apply mul_left_cancel₀ ha_ne
      calc a * a ^ 2 = a ^ 3 := by ring
        _ = 1 := ha
        _ = a * (a⁻¹ * 1) := by field_simp
  have h3 : (3 : ℕ) • mkInf a ha = (2 : ℕ) • mkInf a ha + mkInf a ha := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul]
  rw [h3, h2]
  have hcub10 : (1 : L) ^ 3 + 0 ^ 3 = 1 := by simp
  have hcub_a2 : (a ^ 2 * 1) ^ 3 + ((a ^ 2) ^ 2 * 0) ^ 3 = 1 := by
    simp [ha2_3]
  have hT : mkAffine (1 : L) 0 hcub10 + mkInf (a ^ 2) ha2_3 =
      mkAffine (a ^ 2 * 1) ((a ^ 2) ^ 2 * 0) hcub_a2 :=
    mkAffine_add_mkInf (1 : L) 0 (a ^ 2) hcub10 ha2_3
  have hT2 : mkAffine (a ^ 2 * 1) ((a ^ 2) ^ 2 * 0) hcub_a2 + mkInf a ha =
      mkAffine (1 : L) 0 hcub10 := by
    rw [mkAffine_add_mkInf, mkAffine_inj]
    refine ⟨?_, by simp⟩
    calc a * (a ^ 2 * 1) = a ^ 3 := by ring
      _ = 1 := ha
  have hcomb : mkAffine (1 : L) 0 hcub10 + (mkInf (a ^ 2) ha2_3 + mkInf a ha) =
      mkAffine (1 : L) 0 hcub10 + 0 := by
    rw [add_zero, ← add_assoc, hT, hT2]
  exact add_left_cancel hcomb

/-- The canonical affine `3`-torsion point `T₃ = (1, 0)` on the Fermat cubic. -/
def T3 : Point L :=
  mkAffine 1 0 (by simp)

lemma T3_def : (T3 : Point L) = mkAffine 1 0 (by simp) := rfl

@[simp]
theorem three_nsmul_T3 : (3 : ℕ) • (T3 : Point L) = 0 := by
  rw [T3_def, three_nsmul_mkAffine_eq_zero_iff]
  right; rfl

@[simp]
theorem map_T3 {L' : Type*} [Field L'] [CharP L' 2] (f : L →+* L') :
    map f (T3 : Point L) = T3 := by
  rw [T3_def, T3_def, map_mkAffine]
  simp

/-- Formula for `-P + T₃` when `P = (Nx : Ny : D₀)` has all three homogeneous coordinates
nonzero: `-(Nx : Ny : D₀) + T₃ = (Nx / Ny, D₀ / Ny)`. -/
theorem neg_mkProj_add_T3 {Nx Ny D0 : L} (hNx : Nx ≠ 0) (hNy : Ny ≠ 0) (hD0 : D0 ≠ 0)
    (hcub : Nx ^ 3 + Ny ^ 3 + D0 ^ 3 = 0) :
    -mkProj Nx Ny D0 (fun h ↦ hD0 (by simp only [Prod.mk.injEq] at h; exact h.2.2)) hcub + T3 =
      mkAffine (Nx / Ny) (D0 / Ny) (div_cubic_of_proj hNy (by
        rw [← hcub]; ring)) := by
  rw [neg_mkProj, T3_def, mkAffine_def]
  have hX : projHessianX Ny Nx D0 1 0 1 = Nx ^ 2 := by rw [projHessianX_def]; ring
  have hY : projHessianY Ny Nx D0 1 0 1 = Nx * D0 := by rw [projHessianY_def]; ring
  have hZ : projHessianZ Ny Nx D0 1 0 1 = Nx * Ny := by rw [projHessianZ_def]; ring
  have hne₃ : (projHessianX Ny Nx D0 1 0 1, projHessianY Ny Nx D0 1 0 1,
      projHessianZ Ny Nx D0 1 0 1) ≠ (0, 0, 0) := by
    intro h
    simp only [Prod.mk.injEq, hX] at h
    exact hNx ((pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp h.1)
  rw [mkProj_add_mkProj _ _ _ _ hne₃]
  have hdiv := mkProj_eq_mkAffine_of_ne_zero hne₃
    (projHessian_cubic (by rw [add_comm (Ny ^ 3)]; exact hcub) (affine_triple_cubic (by simp)))
    (by rw [hZ]; exact mul_ne_zero hNx hNy)
  rw [hdiv]
  simp only [mkAffine_inj, hX, hY, hZ]
  refine ⟨?_, ?_⟩
  · field_simp
  · field_simp

end AffineHessianLaws


/-! ### Frobenius endomorphism and odd-dimension rational kernel -/

section Frobenius

open scoped CharTwo

variable {L : Type*} [Field L] [CharP L 2]

/-- The Frobenius endomorphism `π : E(L) →+ E(L)` induced by `x ↦ x²`. -/
noncomputable def frob : Point L →+ Point L :=
  map (frobenius L 2)

lemma frob_def : (frob : Point L →+ Point L) = map (frobenius L 2) := rfl

@[simp, grind =]
theorem frob_mkProj (X Y Z : L) (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    frob (mkProj X Y Z hne hcub) =
      mkProj (X ^ 2) (Y ^ 2) (Z ^ 2)
        (by simpa [frobenius_def] using map_triple_ne_zero (frobenius L 2) hne)
        (by simpa [frobenius_def] using map_triple_cubic (frobenius L 2) hcub) := by
  rw [frob_def, map_mkProj, mkProj_eq_mkProj_iff]
  exact ⟨1, one_ne_zero, by simp [frobenius_def], by simp [frobenius_def], by simp [frobenius_def]⟩

@[simp, grind =]
theorem frob_mkAffine (w t : L) (h : w ^ 3 + t ^ 3 = 1) :
    frob (mkAffine w t h) =
      mkAffine (w ^ 2) (t ^ 2) (by
        have h2 : (w ^ 2) ^ 3 + (t ^ 2) ^ 3 = (w ^ 3 + t ^ 3) ^ 2 := by ring_nf; simp
        rw [h2, h, one_pow]) := by
  rw [frob_def, map_mkAffine, mkAffine_inj]
  exact ⟨by simp [frobenius_def], by simp [frobenius_def]⟩

@[simp, grind =]
theorem frob_mkInf (a : L) (ha : a ^ 3 = 1) :
    frob (mkInf a ha) =
      mkInf (a ^ 2) (by rw [← pow_mul, mul_comm, pow_mul, ha, one_pow]) := by
  rw [frob_def, map_mkInf, mkInf_inj]
  simp [frobenius_def]

@[simp]
theorem iterate_frob_mkProj (k : ℕ) (X Y Z : L) (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    (frob^[k]) (mkProj X Y Z hne hcub) =
      mkProj (X ^ 2 ^ k) (Y ^ 2 ^ k) (Z ^ 2 ^ k)
        (by simpa [iterateFrobenius_def] using map_triple_ne_zero (iterateFrobenius L 2 k) hne)
        (by simpa [iterateFrobenius_def] using
          map_triple_cubic (iterateFrobenius L 2 k) hcub) := by
  induction k generalizing X Y Z with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, frob_mkProj, mkProj_eq_mkProj_iff]
    refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩ <;> rw [one_mul, ← pow_mul, ← pow_succ]

@[simp]
theorem iterate_frob_mkAffine (k : ℕ) (w t : L) (h : w ^ 3 + t ^ 3 = 1) :
    (frob^[k]) (mkAffine w t h) =
      mkAffine (w ^ 2 ^ k) (t ^ 2 ^ k) (by
        have hk : (w ^ 2 ^ k) ^ 3 + (t ^ 2 ^ k) ^ 3 = (w ^ 3 + t ^ 3) ^ 2 ^ k := by
          have hm := (map_add (iterateFrobenius L 2 k) (w ^ 3) (t ^ 3)).symm
          simp only [iterateFrobenius_def] at hm
          rw [← hm, ← pow_mul, ← pow_mul, mul_comm (2 ^ k) 3, pow_mul, pow_mul]
        rw [hk, h, one_pow]) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, frob_mkAffine, mkAffine_inj]
    exact ⟨by rw [← pow_mul, ← pow_succ], by rw [← pow_mul, ← pow_succ]⟩

@[simp]
theorem iterate_frob_mkInf (k : ℕ) (a : L) (ha : a ^ 3 = 1) :
    (frob^[k]) (mkInf a ha) =
      mkInf (a ^ 2 ^ k) (by rw [← pow_mul, mul_comm, pow_mul, ha, one_pow]) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, frob_mkInf, mkInf_inj, ← pow_mul, ← pow_succ]

theorem iterate_frob_map {L' : Type*} [Field L'] [CharP L' 2]
    (f : L →+* L') (k : ℕ) (P : Point L) :
    (frob^[k]) (map f P) = map f ((frob^[k]) P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rcases exists_mkProj ((frob^[k]) P) with ⟨X, Y, Z, hne, hcub, hQ⟩
    rw [hQ, map_mkProj, frob_mkProj, frob_mkProj, map_mkProj, mkProj_eq_mkProj_iff]
    exact ⟨1, one_ne_zero, by simp [map_pow], by simp [map_pow], by simp [map_pow]⟩

/-- CM relation (`π² = [-2]`) on `Point L` for every field `L` of characteristic two. -/
@[simp]
theorem frob_frob (P : Point L) : frob (frob P) = (-2 : ℤ) • P := by
  have hneg2 : (-2 : ℤ) • P = -((2 : ℕ) • P) := by
    rw [neg_zsmul]
    rfl
  rw [hneg2]
  rcases eq_mkAffine_or_eq_mkInf P with (⟨w, t, h, rfl⟩ | ⟨a, ha, rfl⟩)
  · rw [frob_mkAffine, frob_mkAffine, two_nsmul_mkAffine, neg_mkAffine]
    simp only [mkAffine_inj]
    exact ⟨by ring, by ring⟩
  · rw [frob_mkInf, frob_mkInf, mkInf_def, mkInf_def, two_nsmul_mkProj, neg_mkProj,
      mkProj_eq_mkProj_iff]
    exact ⟨1, one_ne_zero, by simp, by ring, by simp⟩

/-- Kernel of `1 + π`: `P + π(P) = 0` if and only if `P` is a point at infinity `(1 : a : 0)` with
`a³ = 1`. -/
theorem add_frob_eq_zero_iff (P : Point L) :
    P + frob P = 0 ↔ ∃ (a : L) (ha : a ^ 3 = 1), P = mkInf a ha := by
  constructor
  · intro h
    have hfrob : frob P = -P := add_eq_zero_iff_eq_neg.mp (by rwa [add_comm] at h)
    rcases eq_mkAffine_or_eq_mkInf P with (⟨w, t, hw, rfl⟩ | ⟨a, ha, rfl⟩)
    · rw [frob_mkAffine, neg_mkAffine, mkAffine_inj] at hfrob
      rcases hfrob with ⟨hw2, ht2⟩
      have hw4 : w ^ 4 = w := by
        calc w ^ 4 = (w ^ 2) ^ 2 := by ring
          _ = t ^ 2 := by rw [hw2]
          _ = w := ht2
      have hw_cases : w = 0 ∨ w ^ 3 = 1 := by
        by_cases hw0 : w = 0
        · exact Or.inl hw0
        · exact Or.inr (mul_left_cancel₀ hw0 (by rw [← pow_succ', hw4, mul_one]))
      rcases hw_cases with rfl | hw3
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hw2
        subst hw2
        simp at hw
      · have ht3 : t ^ 3 = 0 := by
          have h1t : 1 + t ^ 3 = 1 := by simpa [hw3] using hw
          have := congr_arg ((1 : L) + ·) h1t
          simpa [← add_assoc] using this
        have ht0 : t = 0 := (pow_eq_zero_iff three_ne_zero).mp ht3
        subst ht0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at ht2
        subst ht2
        simp at hw
    · exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    rw [add_eq_zero_iff_eq_neg, frob_mkInf, mkInf_def, mkInf_def, neg_mkProj,
      mkProj_eq_mkProj_iff]
    have ha_ne : a ≠ 0 := by intro h0; subst h0; simp at ha
    refine ⟨a ^ 2, pow_ne_zero 2 ha_ne, by ring, ?_, by simp⟩
    calc (1 : L) = a ^ 3 := ha.symm
      _ = a ^ 2 * a := by ring

/-- Finite-field rationality: if `|K| = 2^n`, then `π^n(P) = P` for all `P : Point K`. -/
@[simp]
theorem iterate_frob_eq_self {K : Type*} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (hcard : Fintype.card K = 2 ^ n) (P : Point K) :
    (frob^[n]) P = P := by
  rcases exists_mkProj P with ⟨X, Y, Z, hne, hcub, rfl⟩
  rw [iterate_frob_mkProj, mkProj_eq_mkProj_iff]
  refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩
  · rw [one_mul, ← hcard, FiniteField.pow_card]
  · rw [one_mul, ← hcard, FiniteField.pow_card]
  · rw [one_mul, ← hcard, FiniteField.pow_card]

/-! ### Odd-dimension rational kernel -/

/-- Over a finite field `K` of order `2^n` with `n` odd and `gcd(k, n) = 1`, the kernel of
`1 + π^k` on `Point K` is trivial. -/
theorem add_iterate_frob_eq_zero_iff {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k : ℕ} (hcard : Fintype.card K = 2 ^ n) (hn : Odd n) (hcop : Nat.Coprime k n)
    (P : Point K) :
    P + (frob^[k]) P = 0 ↔ P = 0 := by
  constructor
  · intro h
    have hfrob : (frob^[k]) P = -P := add_eq_zero_iff_eq_neg.mp (by rwa [add_comm] at h)
    rcases eq_mkAffine_or_eq_mkInf P with (⟨w, t, hw, rfl⟩ | ⟨a, ha, rfl⟩)
    · exfalso
      rw [iterate_frob_mkAffine, neg_mkAffine, mkAffine_inj] at hfrob
      rcases hfrob with ⟨hwk, htk⟩
      have hw2k : w ^ 2 ^ (2 * k) = w := by
        calc w ^ 2 ^ (2 * k) = w ^ (2 ^ k * 2 ^ k) := by rw [two_mul, pow_add]
          _ = (w ^ 2 ^ k) ^ 2 ^ k := by rw [pow_mul]
          _ = t ^ 2 ^ k := by rw [hwk]
          _ = w := htk
      have hwn : w ^ 2 ^ n = w := by
        calc w ^ 2 ^ n = w ^ Fintype.card K := by rw [hcard]
          _ = w := FiniteField.pow_card w
      have hcop2 : Nat.Coprime (2 * k) n := (Nat.coprime_two_left.mpr hn).mul_left hcop
      by_cases hw0 : w = 0
      · subst hw0
        have hkpos : 2 ^ k ≠ 0 := pow_ne_zero k two_ne_zero
        rw [zero_pow hkpos] at hwk
        have ht0 : t = 0 := hwk.symm
        subst ht0
        simp at hw
      · have hord : orderOf w ∣ Nat.gcd (2 ^ (2 * k) - 1) (2 ^ n - 1) := by
          apply Nat.dvd_gcd
          · rw [orderOf_dvd_iff_pow_eq_one]
            apply mul_left_cancel₀ hw0
            rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), mul_one,
              hw2k]
          · rw [orderOf_dvd_iff_pow_eq_one]
            apply mul_left_cancel₀ hw0
            rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), mul_one,
              hwn]
        rw [Nat.pow_sub_one_gcd_pow_sub_one, hcop2.gcd_eq_one, pow_one] at hord
        have hw1 : w = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)
        subst hw1
        rw [one_pow] at hwk
        have ht1 : t = 1 := hwk.symm
        subst ht1
        simp at hw
    · have ha_ne : a ≠ 0 := by intro h0; subst h0; simp at ha
      have hord : orderOf a ∣ Nat.gcd 3 (2 ^ n - 1) := by
        apply Nat.dvd_gcd
        · exact orderOf_dvd_iff_pow_eq_one.mpr ha
        · rw [orderOf_dvd_iff_pow_eq_one]
          apply mul_left_cancel₀ ha_ne
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), mul_one,
            ← hcard, FiniteField.pow_card]
      have hnot3 : ¬(3 ∣ 2 ^ n - 1) := by
        intro hdvd
        have hmod : 2 ^ n ≡ 1 [MOD 3] := by
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
          exact (Nat.modEq_iff_dvd' h1).mpr hdvd |>.symm
        rcases hn with ⟨r, rfl⟩
        have hpow : 2 ^ (2 * r + 1) ≡ 2 [MOD 3] := by
          rw [pow_add, pow_mul, pow_one]
          have h4 : (2 ^ 2) ^ r ≡ 1 ^ r [MOD 3] := Nat.ModEq.pow r (by decide : 2 ^ 2 ≡ 1 [MOD 3])
          simpa using h4.mul_right 2
        have : 2 ≡ 1 [MOD 3] := hpow.symm.trans hmod
        revert this; decide
      have hgcd : Nat.gcd 3 (2 ^ n - 1) = 1 :=
        (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnot3
      rw [hgcd] at hord
      have ha1 : a = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)
      subst ha1
      exact mkInf_one
  · rintro rfl
    simp

/-- Over a finite field `K` of order `2^n` with `n` odd and `gcd(k, n) = 1`, the endomorphism
`P ↦ P + π^k(P)` is a bijection on `Point K`. -/
theorem bijective_add_iterate_frob {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k : ℕ} (hcard : Fintype.card K = 2 ^ n) (hn : Odd n) (hcop : Nat.Coprime k n) :
    Function.Bijective (fun P : Point K ↦ P + (frob^[k]) P) := by
  have hinj : Function.Injective (fun P : Point K ↦ P + (frob^[k]) P) := by
    intro P₁ P₂ h
    have hdiff : (P₁ - P₂) + (frob^[k]) (P₁ - P₂) = 0 := by
      have hmap : ∀ j : ℕ, (frob^[j]) (P₁ - P₂) = (frob^[j]) P₁ - (frob^[j]) P₂ := fun j ↦ by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, map_sub]
      rw [hmap k]
      calc (P₁ - P₂) + ((frob^[k]) P₁ - (frob^[k]) P₂)
          = (P₁ + (frob^[k]) P₁) - (P₂ + (frob^[k]) P₂) := by abel
        _ = 0 := sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((add_iterate_frob_eq_zero_iff hcard hn hcop (P₁ - P₂)).mp hdiff)
  exact Finite.injective_iff_bijective.mp hinj

/-- Over a finite field `K` of order `2^n` with `n` odd and `gcd(k, n) = 1`, the map
`Φ_k(P) = -(P + π^k(P)) + T₃` is a bijection on `Point K`. -/
theorem bijective_neg_add_iterate_frob_add_T3 {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k : ℕ} (hcard : Fintype.card K = 2 ^ n) (hn : Odd n) (hcop : Nat.Coprime k n) :
    Function.Bijective (fun P : Point K ↦ -(P + (frob^[k]) P) + T3) := by
  have h1 := bijective_add_iterate_frob hcard hn hcop
  have h2 : Function.Bijective (fun Q : Point K ↦ -Q + T3) :=
    (Equiv.neg (Point K)).trans (Equiv.addRight (T3 : Point K)) |>.bijective
  exact h2.comp h1

end Frobenius

/-! ### Even-dimension factorisation, annihilator, and quotient coordinates -/

section Factorisation

/-- Integer coefficient `a = (1 + 2 * (-2) ^ (k / 2)) / 3` in the `ℤ[π]` factorisation of
`1 + π^k` for odd `k`. -/
def factorCoeffA (k : ℕ) : ℤ :=
  (1 + 2 * (-2 : ℤ) ^ (k / 2)) / 3

lemma factorCoeffA_def (k : ℕ) :
    factorCoeffA k = (1 + 2 * (-2 : ℤ) ^ (k / 2)) / 3 := rfl

/-- Integer coefficient `b = (1 - (-2) ^ (k / 2)) / 3` in the `ℤ[π]` factorisation of
`1 + π^k` for odd `k`. -/
def factorCoeffB (k : ℕ) : ℤ :=
  (1 - (-2 : ℤ) ^ (k / 2)) / 3

lemma factorCoeffB_def (k : ℕ) :
    factorCoeffB k = (1 - (-2 : ℤ) ^ (k / 2)) / 3 := rfl

private lemma neg_two_pow_mod_three (r : ℕ) : (-2 : ℤ) ^ r ≡ 1 [ZMOD 3] := by
  have hbase : (-2 : ℤ) ≡ 1 [ZMOD 3] := by decide
  simpa using hbase.pow r

private lemma dvd_one_sub_neg_two_pow (r : ℕ) : (3 : ℤ) ∣ 1 - (-2 : ℤ) ^ r := by
  rw [← Int.modEq_iff_dvd]
  exact neg_two_pow_mod_three r

private lemma dvd_one_add_two_neg_two_pow (r : ℕ) : (3 : ℤ) ∣ 1 + 2 * (-2 : ℤ) ^ r := by
  have h : 1 + 2 * (-2 : ℤ) ^ r = 3 * (-2 : ℤ) ^ r + (1 - (-2 : ℤ) ^ r) := by ring
  rw [h]
  exact dvd_add (dvd_mul_right 3 _) (dvd_one_sub_neg_two_pow r)

/-- Identity `a + 2b = 1` for the `ℤ[π]` factorisation coefficients. -/
theorem factorCoeffA_add_two_mul_factorCoeffB (k : ℕ) :
    factorCoeffA k + 2 * factorCoeffB k = 1 := by
  unfold factorCoeffA factorCoeffB
  have ha := Int.mul_ediv_cancel' (dvd_one_add_two_neg_two_pow (k / 2))
  have hb := Int.mul_ediv_cancel' (dvd_one_sub_neg_two_pow (k / 2))
  linarith

/-- Identity `a - b = (-2) ^ (k / 2)` for the `ℤ[π]` factorisation coefficients. -/
theorem factorCoeffA_sub_factorCoeffB (k : ℕ) :
    factorCoeffA k - factorCoeffB k = (-2 : ℤ) ^ (k / 2) := by
  unfold factorCoeffA factorCoeffB
  have ha := Int.mul_ediv_cancel' (dvd_one_add_two_neg_two_pow (k / 2))
  have hb := Int.mul_ediv_cancel' (dvd_one_sub_neg_two_pow (k / 2))
  linarith

/-- Norm identity `a² + 2b² = m` when `k` is odd and `2^k + 1 = 3m`. -/
theorem factorCoeffA_sq_add_two_mul_factorCoeffB_sq {k m : ℕ} (hk : Odd k)
    (hm : 2 ^ k + 1 = 3 * m) :
    factorCoeffA k ^ 2 + 2 * factorCoeffB k ^ 2 = m := by
  have h1 := factorCoeffA_add_two_mul_factorCoeffB k
  have h2 := factorCoeffA_sub_factorCoeffB k
  rcases hk with ⟨r, rfl⟩
  have hr : (2 * r + 1) / 2 = r := by omega
  have hpow : (2 : ℤ) ^ (2 * r + 1) = 2 * ((-2 : ℤ) ^ r) ^ 2 := by
    have h4 : ((-2 : ℤ) ^ r) ^ 2 = (2 : ℤ) ^ (2 * r) := by
      rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by ring, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show r * 2 = 2 * r from mul_comm r 2]
      norm_num
    rw [h4, pow_succ, mul_comm]
  have hmZ : (2 : ℤ) ^ (2 * r + 1) + 1 = 3 * (m : ℤ) := by exact_mod_cast hm
  have h3 : 3 * (factorCoeffA (2 * r + 1) ^ 2 + 2 * factorCoeffB (2 * r + 1) ^ 2) =
      (factorCoeffA (2 * r + 1) + 2 * factorCoeffB (2 * r + 1)) ^ 2 +
        2 * (factorCoeffA (2 * r + 1) - factorCoeffB (2 * r + 1)) ^ 2 := by
    ring
  rw [h1, h2, hr, one_pow, ← hpow, add_comm 1 ((2 : ℤ) ^ (2 * r + 1)), hmZ] at h3
  linarith

/-- Endomorphism `G = a · id - b · π` associated to odd `k` on any abelian group with an
endomorphism `π`. -/
def factorG {A : Type*} [AddCommGroup A] (k : ℕ) (π : A →+ A) : A →+ A :=
  factorCoeffA k • AddMonoidHom.id A - factorCoeffB k • π

lemma factorG_def {A : Type*} [AddCommGroup A] (k : ℕ) (π : A →+ A) (x : A) :
    factorG k π x = factorCoeffA k • x - factorCoeffB k • π x := rfl

/-- Conjugate endomorphism `H = a · id + b · π` associated to odd `k`. -/
def factorH {A : Type*} [AddCommGroup A] (k : ℕ) (π : A →+ A) : A →+ A :=
  factorCoeffA k • AddMonoidHom.id A + factorCoeffB k • π

lemma factorH_def {A : Type*} [AddCommGroup A] (k : ℕ) (π : A →+ A) (x : A) :
    factorH k π x = factorCoeffA k • x + factorCoeffB k • π x := rfl

private lemma iterate_cm_even {A : Type*} [AddCommGroup A] (π : A →+ A)
    (hcm : ∀ x, π (π x) = (-2 : ℤ) • x) (r : ℕ) (x : A) :
    (π^[2 * r]) x = (-2 : ℤ) ^ r • x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    have h2 : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [h2, Function.iterate_add_apply, Function.iterate_succ_apply',
      Function.iterate_one, hcm, ih, ← mul_zsmul, mul_comm, ← pow_succ']

private lemma iterate_cm_odd {A : Type*} [AddCommGroup A] (π : A →+ A)
    (hcm : ∀ x, π (π x) = (-2 : ℤ) • x) {k : ℕ} (hk : Odd k) (x : A) :
    (π^[k]) x = (-2 : ℤ) ^ (k / 2) • π x := by
  rcases hk with ⟨r, rfl⟩
  have hr : (2 * r + 1) / 2 = r := by omega
  rw [hr, show 2 * r + 1 = 2 * r + 1 from rfl, Function.iterate_add_apply,
    Function.iterate_one, iterate_cm_even π hcm]

/-- Factorisation `(1 + π)(G(x)) = x + π^k(x)`. -/
theorem add_factorG {A : Type*} [AddCommGroup A] (π : A →+ A)
    (hcm : ∀ x, π (π x) = (-2 : ℤ) • x) {k : ℕ} (hk : Odd k) (x : A) :
    factorG k π x + π (factorG k π x) = x + (π^[k]) x := by
  rw [factorG_def, map_sub, π.map_zsmul, π.map_zsmul, hcm, iterate_cm_odd π hcm hk]
  have h1 := factorCoeffA_add_two_mul_factorCoeffB k
  have h2 := factorCoeffA_sub_factorCoeffB k
  calc (factorCoeffA k • x - factorCoeffB k • π x) +
        (factorCoeffA k • π x - factorCoeffB k • ((-2 : ℤ) • x))
      = (factorCoeffA k + 2 * factorCoeffB k) • x +
          (factorCoeffA k - factorCoeffB k) • π x := by
        module
    _ = x + (-2 : ℤ) ^ (k / 2) • π x := by rw [h1, h2, one_zsmul]

/-- Commutativity `G(x + π(x)) = x + π^k(x)`. -/
theorem factorG_add {A : Type*} [AddCommGroup A] (π : A →+ A)
    (hcm : ∀ x, π (π x) = (-2 : ℤ) • x) {k : ℕ} (hk : Odd k) (x : A) :
    factorG k π (x + π x) = x + (π^[k]) x := by
  rw [map_add, factorG_def, factorG_def, hcm, iterate_cm_odd π hcm hk]
  have h1 := factorCoeffA_add_two_mul_factorCoeffB k
  have h2 := factorCoeffA_sub_factorCoeffB k
  calc (factorCoeffA k • x - factorCoeffB k • π x) +
        (factorCoeffA k • π x - factorCoeffB k • ((-2 : ℤ) • x))
      = (factorCoeffA k + 2 * factorCoeffB k) • x +
          (factorCoeffA k - factorCoeffB k) • π x := by
        module
    _ = x + (-2 : ℤ) ^ (k / 2) • π x := by rw [h1, h2, one_zsmul]

/-- Norm identity `H(G(x)) = m • x`. -/
theorem factorH_factorG {A : Type*} [AddCommGroup A] (π : A →+ A)
    (hcm : ∀ x, π (π x) = (-2 : ℤ) • x) {k m : ℕ} (hk : Odd k) (hm : 2 ^ k + 1 = 3 * m)
    (x : A) :
    factorH k π (factorG k π x) = (m : ℤ) • x := by
  rw [factorG_def, factorH_def, map_sub, π.map_zsmul, π.map_zsmul, hcm]
  have hm_eq := factorCoeffA_sq_add_two_mul_factorCoeffB_sq hk hm
  calc (factorCoeffA k • (factorCoeffA k • x - factorCoeffB k • π x)) +
        factorCoeffB k • (factorCoeffA k • π x - factorCoeffB k • ((-2 : ℤ) • x))
      = (factorCoeffA k ^ 2 + 2 * factorCoeffB k ^ 2) • x := by
        module
    _ = (m : ℤ) • x := by rw [hm_eq]

/-- Norm identity `G(H(x)) = m • x`. -/
theorem factorG_factorH {A : Type*} [AddCommGroup A] (π : A →+ A)
    (hcm : ∀ x, π (π x) = (-2 : ℤ) • x) {k m : ℕ} (hk : Odd k) (hm : 2 ^ k + 1 = 3 * m)
    (x : A) :
    factorG k π (factorH k π x) = (m : ℤ) • x := by
  rw [factorH_def, factorG_def, map_add, π.map_zsmul, π.map_zsmul, hcm]
  have hm_eq := factorCoeffA_sq_add_two_mul_factorCoeffB_sq hk hm
  calc (factorCoeffA k • (factorCoeffA k • x + factorCoeffB k • π x)) -
        factorCoeffB k • (factorCoeffA k • π x + factorCoeffB k • ((-2 : ℤ) • x))
      = (factorCoeffA k ^ 2 + 2 * factorCoeffB k ^ 2) • x := by
        module
    _ = (m : ℤ) • x := by rw [hm_eq]

/-- If `M` annihilates `A` and `IsCoprime m M`, then `G` is bijective. -/
theorem bijective_factorG {A : Type*} [AddCommGroup A] (π : A →+ A)
    (hcm : ∀ x, π (π x) = (-2 : ℤ) • x) {k m : ℕ} (hk : Odd k) (hm : 2 ^ k + 1 = 3 * m)
    {M : ℤ} (hM : ∀ x : A, M • x = 0) (hcop : IsCoprime (m : ℤ) M) :
    Function.Bijective (factorG k π) := by
  rcases hcop with ⟨s, t, hst⟩
  refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
  · have hH : factorH k π (factorG k π x₁) = factorH k π (factorG k π x₂) := congr_arg _ h
    rw [factorH_factorG π hcm hk hm, factorH_factorG π hcm hk hm] at hH
    have hs : s • ((m : ℤ) • x₁) = s • ((m : ℤ) • x₂) := congr_arg (s • ·) hH
    have hcalc (x : A) : s • ((m : ℤ) • x) = x := by
      calc s • ((m : ℤ) • x) = (s * (m : ℤ)) • x := (mul_zsmul x s (m : ℤ)).symm
        _ = (s * (m : ℤ) + t * M) • x := by
          rw [add_zsmul, mul_zsmul x t M, hM x, zsmul_zero, add_zero]
        _ = (1 : ℤ) • x := by rw [hst]
        _ = x := one_zsmul x
    rwa [hcalc x₁, hcalc x₂] at hs
  · refine ⟨s • factorH k π y, ?_⟩
    rw [(factorG k π).map_zsmul, factorG_factorH π hcm hk hm]
    calc s • ((m : ℤ) • y) = (s * (m : ℤ)) • y := (mul_zsmul y s (m : ℤ)).symm
      _ = (s * (m : ℤ) + t * M) • y := by
        rw [add_zsmul, mul_zsmul y t M, hM y, zsmul_zero, add_zero]
      _ = (1 : ℤ) • y := by rw [hst]
      _ = y := one_zsmul y

/-! ### Even-dimension annihilator and bijectivity -/

/-- Constant `c_n = (-2) ^ (n / 2)` for even `n`. -/
def annihilatorConst (n : ℕ) : ℤ :=
  (-2 : ℤ) ^ (n / 2)

lemma annihilatorConst_def (n : ℕ) : annihilatorConst n = (-2 : ℤ) ^ (n / 2) := rfl

/-- Annihilator `𝒩 = c_n - 1` of `Point K` for `|K| = 2^n` with `n` even. -/
def annihilator (n : ℕ) : ℤ :=
  annihilatorConst n - 1

lemma annihilator_def (n : ℕ) : annihilator n = annihilatorConst n - 1 := rfl

/-- Identity `c_n^2 = 2^n` for even `n`. -/
theorem annihilatorConst_sq {n : ℕ} (hn : Even n) :
    annihilatorConst n ^ 2 = (2 : ℤ) ^ n := by
  rcases hn with ⟨r, rfl⟩
  rw [annihilatorConst_def, show (r + r) / 2 = r by omega, ← pow_mul, mul_comm, pow_mul]
  simp [← two_mul, pow_mul]

/-- Divisibility `𝒩 ∣ 2^n - 1` for even `n`. -/
theorem annihilator_dvd {n : ℕ} (hn : Even n) :
    annihilator n ∣ (2 : ℤ) ^ n - 1 := by
  rw [← annihilatorConst_sq hn]
  refine ⟨annihilatorConst n + 1, ?_⟩
  rw [annihilator_def]
  ring

/-- `𝒩` annihilates every `K`-rational point when `|K| = 2^n` and `n` is even. -/
theorem annihilator_zsmul {K : Type*} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (hcard : Fintype.card K = 2 ^ n) (hn : Even n) (P : Point K) :
    annihilator n • P = 0 := by
  rcases hn with ⟨r, rfl⟩
  have h1 : (frob^[r + r]) P = P := iterate_frob_eq_self hcard P
  have h2 : (frob^[r + r]) P = annihilatorConst (r + r) • P := by
    rw [← two_mul, iterate_cm_even frob frob_frob, annihilatorConst_def,
      show 2 * r / 2 = r by omega]
  rw [annihilator_def, sub_zsmul, one_zsmul, ← h2, h1, add_neg_cancel]

/-- Coprimality inheritance `Nat.Coprime m (2^n - 1) → IsCoprime (m : ℤ) 𝒩`. -/
theorem isCoprime_annihilator {n m : ℕ} (hn : Even n) (hcop : Nat.Coprime m (2 ^ n - 1)) :
    IsCoprime (m : ℤ) (annihilator n) := by
  have hZ : IsCoprime (m : ℤ) ((2 : ℤ) ^ n - 1) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have hcast : ((2 ^ n - 1 : ℕ) : ℤ) = (2 : ℤ) ^ n - 1 := by
      rw [Nat.cast_sub h1]; simp
    rw [← hcast]
    exact Nat.isCoprime_iff_coprime.mpr hcop
  exact hZ.of_isCoprime_of_dvd_right (annihilator_dvd hn)

/-- Bijectivity of `G = a · id - b · π` on `Point K` in even dimension. -/
theorem bijective_factorG_point {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k m : ℕ} (hcard : Fintype.card K = 2 ^ n) (hn : Even n) (hk : Odd k)
    (hm : 2 ^ k + 1 = 3 * m) (hcop : Nat.Coprime m (2 ^ n - 1)) :
    Function.Bijective (factorG k (frob : Point K →+ Point K)) :=
  bijective_factorG frob frob_frob hk hm (annihilator_zsmul hcard hn)
    (isCoprime_annihilator hn hcop)

end Factorisation

/-! ### Explicit degree-three quotient coordinates -/

section QuotientCoordinates

open scoped CharTwo

variable {L : Type*} [Field L] [CharP L 2]

private lemma quotient_denom_ne_zero {x y : L} (hxy : x ^ 3 + y ^ 3 = 1) : x + y ≠ 0 := by
  intro h
  have h1 : x = y := CharTwo.add_eq_zero.mp h
  subst h1
  have : x ^ 3 + x ^ 3 = 1 := hxy
  rw [CharTwo.add_self_eq_zero] at this
  exact zero_ne_one this

private lemma quotient_sum_ne_zero {x y : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ^ 3 + y ^ 3 = 1) : 1 + x + y ≠ 0 := by
  intro h
  have h1 : x + y = 1 := by
    have := congr_arg (1 + ·) h
    simpa [add_assoc] using this
  have hcube : (x + y) ^ 3 = 1 := by rw [h1, one_pow]
  have hpoly : (x + y) ^ 3 = (x ^ 3 + y ^ 3) + 3 * x * y * (x + y) := by ring
  rw [hpoly, hxy, h1, mul_one] at hcube
  have h3xy : 3 * x * y = 0 := by
    have := congr_arg (1 + ·) hcube
    simpa [add_assoc] using this.symm
  have h3 : (3 : L) = 1 := by simp
  have h3xy' : x * y = 0 := by
    have : (3 : L) * (x * y) = 0 := by simpa [mul_assoc] using h3xy
    rwa [h3, one_mul] at this
  rcases mul_eq_zero.mp h3xy' with rfl | rfl
  · exact hx rfl
  · exact hy rfl

private lemma quotient_W_ne_zero {x y W : L} (hy : y ≠ 0)
    (hxy : x ^ 3 + y ^ 3 = 1) (hW : W ^ 3 = (x + 1) / (x + y)) : W ≠ 0 := by
  intro hW0
  subst hW0
  rw [zero_pow three_ne_zero] at hW
  have hden : x + y ≠ 0 := quotient_denom_ne_zero hxy
  have hx1 : x + 1 = 0 := by
    have := congr_arg (· * (x + y)) hW.symm
    simpa [div_mul_cancel₀ _ hden] using this
  have hx_eq : x = 1 := CharTwo.add_eq_zero.mp hx1
  subst hx_eq
  have hy3 : y ^ 3 = 0 := by
    have := congr_arg (1 + ·) hxy
    simpa [add_assoc] using this
  exact hy ((pow_eq_zero_iff three_ne_zero).mp hy3)

private lemma quotient_T_ne_zero {x y W : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ^ 3 + y ^ 3 = 1) (hW : W ^ 3 = (x + 1) / (x + y)) :
    W⁻¹ * ((1 + x + y) / (x + y)) ≠ 0 :=
  mul_ne_zero (inv_ne_zero (quotient_W_ne_zero hy hxy hW))
    (div_ne_zero (quotient_sum_ne_zero hx hy hxy) (quotient_denom_ne_zero hxy))

/-- Cube of the quotient `T`-coordinate: `T³ = (y + 1) / (x + y)`. -/
theorem quotientT_cub {x y W : L} (hy : y ≠ 0) (hxy : x ^ 3 + y ^ 3 = 1)
    (hW : W ^ 3 = (x + 1) / (x + y)) :
    (W⁻¹ * ((1 + x + y) / (x + y))) ^ 3 = (y + 1) / (x + y) := by
  have hden : x + y ≠ 0 := quotient_denom_ne_zero hxy
  have hW_ne : W ≠ 0 := quotient_W_ne_zero hy hxy hW
  have hx1 : x + 1 ≠ 0 := by
    intro h
    have hx_eq : x = 1 := CharTwo.add_eq_zero.mp h
    subst hx_eq
    have hy3 : y ^ 3 = 0 := by
      have := congr_arg (1 + ·) hxy
      simpa [add_assoc] using this
    exact hy ((pow_eq_zero_iff three_ne_zero).mp hy3)
  have hpoly : (1 + x + y) ^ 3 = (y + 1) * (x + 1) * (x + y) := by
    apply CharTwo.add_eq_zero.mp
    have hcub : x ^ 3 + y ^ 3 + 1 = 0 := by
      have := CharTwo.add_eq_zero.mpr hxy
      simpa [add_assoc] using this
    have hpow3 : (1 + x + y) ^ 3 + (y + 1) * (x + 1) * (x + y) = x ^ 3 + y ^ 3 + 1 := by
      ring_nf
      simp
    rw [hpow3, hcub]
  rw [mul_pow, inv_pow, hW, div_pow, hpoly]
  field_simp

/-- Fermat cubic equation `W³ + T³ = 1` for the explicit quotient coordinates. -/
theorem quotient_cubic {x y W : L} (hy : y ≠ 0) (hxy : x ^ 3 + y ^ 3 = 1)
    (hW : W ^ 3 = (x + 1) / (x + y)) :
    W ^ 3 + (W⁻¹ * ((1 + x + y) / (x + y))) ^ 3 = 1 := by
  have hden : x + y ≠ 0 := quotient_denom_ne_zero hxy
  rw [hW, quotientT_cub hy hxy hW, ← add_div]
  have hnum : (x + 1) + (y + 1) = x + y := by
    calc (x + 1) + (y + 1) = x + y + (1 + 1) := by ring
      _ = x + y := by simp
  rw [hnum, div_self hden]

private lemma quotient_WT_eq {x y W : L} (hy : y ≠ 0) (hxy : x ^ 3 + y ^ 3 = 1)
    (hW : W ^ 3 = (x + 1) / (x + y)) :
    W * (W⁻¹ * ((1 + x + y) / (x + y))) = (1 + x + y) / (x + y) ∧
      1 + W * (W⁻¹ * ((1 + x + y) / (x + y))) = 1 / (x + y) := by
  have hden : x + y ≠ 0 := quotient_denom_ne_zero hxy
  have hW_ne : W ≠ 0 := quotient_W_ne_zero hy hxy hW
  have hs : W * (W⁻¹ * ((1 + x + y) / (x + y))) = (1 + x + y) / (x + y) := by
    calc W * (W⁻¹ * ((1 + x + y) / (x + y)))
        = (W * W⁻¹) * ((1 + x + y) / (x + y)) := by ring
      _ = (1 + x + y) / (x + y) := by rw [mul_inv_cancel₀ hW_ne, one_mul]
  refine ⟨hs, ?_⟩
  rw [hs]
  field_simp
  calc (x + y) + (1 + x + y) = 1 + 2 * (x + y) := by ring
    _ = 1 := by simp

private lemma quotient_hessianD0_eq {x y W : L} (hy : y ≠ 0) (hxy : x ^ 3 + y ^ 3 = 1)
    (hW : W ^ 3 = (x + 1) / (x + y)) :
    hessianD0 W (W⁻¹ * ((1 + x + y) / (x + y))) (W ^ 2)
        ((W⁻¹ * ((1 + x + y) / (x + y))) ^ 2) =
      ((1 + x + y) / (x + y)) * (1 / (x + y)) := by
  set T := W⁻¹ * ((1 + x + y) / (x + y))
  obtain ⟨hs, h1s⟩ := quotient_WT_eq hy hxy hW
  have hD0 : hessianD0 W T (W ^ 2) (T ^ 2) = (W * T) * (1 + W * T) := by
    rw [hessianD0_def]
    ring
  rw [hD0, h1s, hs]

/-- Nonvanishing of the Hessian denominator `D₀` on `(W, T)` and `(W², T²)`. -/
theorem quotient_hessianD0_ne_zero {x y W : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ^ 3 + y ^ 3 = 1) (hW : W ^ 3 = (x + 1) / (x + y)) :
    hessianD0 W (W⁻¹ * ((1 + x + y) / (x + y))) (W ^ 2)
      ((W⁻¹ * ((1 + x + y) / (x + y))) ^ 2) ≠ 0 := by
  rw [quotient_hessianD0_eq hy hxy hW]
  have hden : x + y ≠ 0 := quotient_denom_ne_zero hxy
  have hsum : 1 + x + y ≠ 0 := quotient_sum_ne_zero hx hy hxy
  exact mul_ne_zero (div_ne_zero hsum hden) (div_ne_zero one_ne_zero hden)

/-- Explicit `w`-ratio `Nₓ / D₀ = x`. -/
theorem quotient_hessianNx_div_hessianD0 {x y W : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ^ 3 + y ^ 3 = 1) (hW : W ^ 3 = (x + 1) / (x + y)) :
    hessianNx W (W⁻¹ * ((1 + x + y) / (x + y))) (W ^ 2)
        ((W⁻¹ * ((1 + x + y) / (x + y))) ^ 2) /
      hessianD0 W (W⁻¹ * ((1 + x + y) / (x + y))) (W ^ 2)
        ((W⁻¹ * ((1 + x + y) / (x + y))) ^ 2) = x := by
  have hden : x + y ≠ 0 := quotient_denom_ne_zero hxy
  set T := W⁻¹ * ((1 + x + y) / (x + y))
  obtain ⟨hs, -⟩ := quotient_WT_eq hy hxy hW
  have hNx : hessianNx W T (W ^ 2) (T ^ 2) = (W * T) * (W * T + T ^ 3) := by
    rw [hessianNx_def]; ring
  have hT3 : T ^ 3 = (y + 1) / (x + y) := quotientT_cub hy hxy hW
  have hs_ne : W * T ≠ 0 := by
    rw [hs]; exact div_ne_zero (quotient_sum_ne_zero hx hy hxy) hden
  rw [hNx, quotient_hessianD0_eq hy hxy hW, ← hs, mul_div_mul_left _ _ hs_ne, hs, hT3]
  field_simp
  calc (1 + x + y) + (y + 1) = x + 2 * (1 + y) := by ring
    _ = x := by simp

/-- Explicit `t`-ratio `N_y / D₀ = y`. -/
theorem quotient_hessianNy_div_hessianD0 {x y W : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ^ 3 + y ^ 3 = 1) (hW : W ^ 3 = (x + 1) / (x + y)) :
    hessianNy W (W⁻¹ * ((1 + x + y) / (x + y))) (W ^ 2)
        ((W⁻¹ * ((1 + x + y) / (x + y))) ^ 2) /
      hessianD0 W (W⁻¹ * ((1 + x + y) / (x + y))) (W ^ 2)
        ((W⁻¹ * ((1 + x + y) / (x + y))) ^ 2) = y := by
  have hden : x + y ≠ 0 := quotient_denom_ne_zero hxy
  set T := W⁻¹ * ((1 + x + y) / (x + y))
  obtain ⟨hs, -⟩ := quotient_WT_eq hy hxy hW
  have hNy : hessianNy W T (W ^ 2) (T ^ 2) = (W * T) * (W * T + W ^ 3) := by
    rw [hessianNy_def]; ring
  have hs_ne : W * T ≠ 0 := by
    rw [hs]; exact div_ne_zero (quotient_sum_ne_zero hx hy hxy) hden
  rw [hNy, quotient_hessianD0_eq hy hxy hW, ← hs, mul_div_mul_left _ _ hs_ne, hs, hW]
  field_simp
  calc (1 + x + y) + (x + 1) = y + 2 * (1 + x) := by ring
    _ = y := by simp

/-- Degree-three quotient identity `(W, T) + π(W, T) = (x, y)`. -/
theorem mkAffine_add_frob_quotient {x y W : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ^ 3 + y ^ 3 = 1) (hW : W ^ 3 = (x + 1) / (x + y)) :
    mkAffine W (W⁻¹ * ((1 + x + y) / (x + y))) (quotient_cubic hy hxy hW) +
        frob (mkAffine W (W⁻¹ * ((1 + x + y) / (x + y))) (quotient_cubic hy hxy hW)) =
      mkAffine x y hxy := by
  rw [frob_mkAffine, mkAffine_add_mkAffine _ _ (quotient_hessianD0_ne_zero hx hy hxy hW)]
  simp only [mkAffine_inj]
  exact ⟨quotient_hessianNx_div_hessianD0 hx hy hxy hW,
    quotient_hessianNy_div_hessianD0 hx hy hxy hW⟩

end QuotientCoordinates

end Papers.arxiv_2610_07905.FermatCubic
