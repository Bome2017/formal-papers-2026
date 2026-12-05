module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "Cyclic-by-abelian
   counterexamples to the second and third Zassenhaus conjectures", arXiv:2608.03254v1,
   https://arxiv.org/abs/2608.03254v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03254.MuUnit
public import Papers.arxiv_2608_03254.PullbackRings

/-!
# The Integral Unit `ν` and Congruences Modulo `5` and `3`

Formalization of Section 5.2 (`\eqref{eq:nu}`–`\eqref{eq:numod3}`) of Brecht F. Verbeken's paper
(`arXiv:2608.03254v1`) under standard Lean axioms, with `Λ₃ / 5Λ₃` and `𝔽₃[H]` boundary bridges.

## Main declarations

- `Papers.«arxiv-2608.03254».nuElement`, `nuElementInv`, `nuUnitIn`, `nuPowThree_eq`,
  `nuPowThree_sub_z_mod_five`, `nuPowThree_sub_mu_mod_three`, `nuG3Unit`, `nuLambda3Unit`,
  `nuVerbekenUnit`, `muHMod3Unit`, `nuPowThree_mod_three_eq_mu_HMod3`,
  `conj_nu3_on_Lambda3Mod5_eq_id`.

## Source correspondence (`arXiv:2608.03254v1`)

- `\eqref{eq:nu}`–`\eqref{eq:numod3}`: `nuElement`, `nuElementInv`, `nuUnitIn`, `nuPowThree_eq`,
  `nuPowThree_sub_z_mod_five`, `nuPowThree_sub_mu_mod_three`, `conj_nu3_on_Lambda3Mod5_eq_id`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03254

open MonoidAlgebra

/-! ### 1. Generic Integral Unit `ν` and Its Inverse (`\eqref{eq:nu}`, `\eqref{eq:nuinverse}`) -/

/-- Integral element `ν = 1 + (1 - w^4)(1 + w + w⁻¹)` in `MonoidAlgebra R X`. -/
noncomputable def nuElement (R : Type*) [CommRing R] {X : Type*} [Group X] (w : X) :
    MonoidAlgebra R X :=
  1 + (1 - single (w ^ 4) 1) * (1 + single w 1 + single w⁻¹ 1)
theorem nuElement_def (R : Type*) [CommRing R] {X : Type*} [Group X] (w : X) :
    nuElement R w = 1 + (1 - single (w ^ 4) 1) * (1 + single w 1 + single w⁻¹ 1) := by rfl

/-- Explicit inverse `ν⁻¹ = 2 - w^4 - (w + w⁻¹) + w^4 (w + w⁻¹)` in `MonoidAlgebra R X`. -/
noncomputable def nuElementInv (R : Type*) [CommRing R] {X : Type*} [Group X] (w : X) :
    MonoidAlgebra R X :=
  2 - single (w ^ 4) 1 - wSumElem R w + single (w ^ 4) 1 * wSumElem R w
theorem nuElementInv_def (R : Type*) [CommRing R] {X : Type*} [Group X] (w : X) :
    nuElementInv R w =
      2 - single (w ^ 4) 1 - wSumElem R w + single (w ^ 4) 1 * wSumElem R w := by rfl

private lemma nuElement_eq_one_add_mul (R : Type*) [CommRing R] {X : Type*} [Group X] (w : X) :
    nuElement R w = 1 + (1 - single (w ^ 4) 1) * (1 + wSumElem R w) := by
  rw [nuElement_def, wSumElem_def, add_assoc]
private lemma nuElementInv_eq_one_add_mul (R : Type*) [CommRing R] {X : Type*} [Group X] (w : X) :
    nuElementInv R w = 1 + (1 - single (w ^ 4) 1) * (1 - wSumElem R w) := by
  rw [nuElementInv_def, sub_mul, one_mul, mul_sub, mul_one,
    show (2 : MonoidAlgebra R X) = 1 + 1 by norm_num]; abel
private lemma commute_one_sub_z_wSumElem (R : Type*) [CommRing R] {X : Type*} [Group X] (w : X) :
    Commute (1 - single (w ^ 4) (1 : R)) (wSumElem R w) := by
  have hwz : Commute (w ^ 4) w := Commute.pow_left (Commute.refl w) 4
  rw [commute_iff_eq, wSumElem_def, sub_mul, mul_sub, one_mul, mul_one, mul_add, add_mul]
  simp only [single_mul_single, mul_one, hwz.eq, hwz.inv_right.eq]
private lemma single_z_sq (R : Type*) [CommRing R] {X : Type*} [Group X] {w : X}
    (hw8 : w ^ 8 = 1) : single (w ^ 4) (1 : R) * single (w ^ 4) (1 : R) = 1 := by
  rw [single_mul_single, one_mul, ← pow_add, show 4 + 4 = 8 by norm_num, hw8,
    ← MonoidAlgebra.one_def]
private lemma one_sub_z_mul_self (R : Type*) [CommRing R] {X : Type*} [Group X] {w : X}
    (hw8 : w ^ 8 = 1) :
    (1 - single (w ^ 4) (1 : R)) * (1 - single (w ^ 4) (1 : R)) =
      (2 : R) • (1 - single (w ^ 4) (1 : R)) := by
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, single_z_sq R hw8,
    two_smul R (1 - single (w ^ 4) (1 : R))]; abel
private lemma one_sub_z_mul_wSumElem_sq (R : Type*) [CommRing R] {X : Type*} [Group X] {w : X}
    (hw8 : w ^ 8 = 1) :
    (1 - single (w ^ 4) (1 : R)) * wSumElem R w ^ 2 =
      (2 : R) • (1 - single (w ^ 4) (1 : R)) := by
  have hwinv2 : w⁻¹ ^ 2 = w ^ 4 * w ^ 2 := by
    rw [inv_pow]; exact inv_eq_of_mul_eq_one_right
      (by calc w ^ 2 * (w ^ 4 * w ^ 2) = w ^ 8 := by group
        _ = 1 := hw8)
  have hs2 : wSumElem R w ^ 2 = (2 : R) • (1 : MonoidAlgebra R X) +
      (1 + single (w ^ 4) (1 : R)) * single (w ^ 2) (1 : R) := by
    rw [sq, wSumElem_def, add_mul, mul_add, mul_add, single_mul_single, single_mul_single,
      single_mul_single, single_mul_single, one_mul, mul_inv_cancel, inv_mul_cancel, ← sq w,
      ← sq w⁻¹, hwinv2, ← MonoidAlgebra.one_def, add_mul, one_mul, single_mul_single, one_mul,
      ← add_assoc, add_right_comm _ 1 1, two_smul R (1 : MonoidAlgebra R X)]; abel
  have hz0 : (1 - single (w ^ 4) (1 : R)) * (1 + single (w ^ 4) (1 : R)) = 0 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, single_z_sq R hw8]; abel
  rw [hs2, mul_add, ← mul_assoc, hz0, zero_mul, add_zero, mul_smul_comm, mul_one]

private lemma nuBasis_comb_mul (R : Type*) [CommRing R] {X : Type*} [Group X] {w : X}
    (hw8 : w ^ 8 = 1) (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    let u := 1 - single (w ^ 4) (1 : R); let us := u * wSumElem R w
    (a₁ • (1 : MonoidAlgebra R X) + b₁ • u + c₁ • us) *
        (a₂ • (1 : MonoidAlgebra R X) + b₂ • u + c₂ • us) =
      (a₁ * a₂) • 1 + (a₁ * b₂ + a₂ * b₁ + 2 * b₁ * b₂ + 4 * c₁ * c₂) • u +
        (a₁ * c₂ + a₂ * c₁ + 2 * b₁ * c₂ + 2 * c₁ * b₂) • us := by
  intro u us
  have hc := commute_one_sub_z_wSumElem R w
  have hu2 : u * u = (2 : R) • u := one_sub_z_mul_self R hw8
  have husu : us * u = (2 : R) • us := by
    dsimp only [us]; rw [mul_assoc, hc.symm.eq, ← mul_assoc, hu2, smul_mul_assoc]
  have huus : u * us = (2 : R) • us := by
    dsimp only [us]; rw [← mul_assoc, hu2, smul_mul_assoc]
  have hus2 : us * us = (4 : R) • u := by
    calc us * us = u * ((wSumElem R w * u) * wSumElem R w) := by
          dsimp only [us]; simp only [mul_assoc]
      _ = (u * u) * wSumElem R w ^ 2 := by
          rw [hc.symm.eq, sq]; dsimp only [u]; simp only [mul_assoc]
      _ = (4 : R) • u := by
          rw [hu2, smul_mul_assoc, one_sub_z_mul_wSumElem_sq R hw8, smul_smul,
            show (2 * 2 : R) = 4 by norm_num]
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hu2, huus, husu, hus2,
    smul_smul]
  have h1 : (a₁ * b₂) • u + (b₁ * a₂) • u + (b₁ * b₂ * 2) • u + (c₁ * c₂ * 4) • u =
      (a₁ * b₂ + a₂ * b₁ + 2 * b₁ * b₂ + 4 * c₁ * c₂) • u := by
    simp only [← add_smul]; congr 1; ring
  have h2 : (a₁ * c₂) • us + (b₁ * c₂ * 2) • us + ((c₁ * a₂) • us + (c₁ * b₂ * 2) • us) =
      (a₁ * c₂ + a₂ * c₁ + 2 * b₁ * c₂ + 2 * c₁ * b₂) • us := by
    simp only [← add_smul]; congr 1; ring
  rw [← h1, ← h2]; abel

private lemma nuElement_eq_comb (R : Type*) [CommRing R] {X : Type*} [Group X] (w : X) :
    nuElement R w = (1 : R) • (1 : MonoidAlgebra R X) + (1 : R) • (1 - single (w ^ 4) 1) +
      (1 : R) • ((1 - single (w ^ 4) 1) * wSumElem R w) := by
  rw [nuElement_eq_one_add_mul, mul_add, mul_one, one_smul, one_smul, one_smul, add_assoc]
private lemma nuElementInv_eq_comb (R : Type*) [CommRing R] {X : Type*} [Group X] (w : X) :
    nuElementInv R w = (1 : R) • (1 : MonoidAlgebra R X) + (1 : R) • (1 - single (w ^ 4) 1) +
      (-1 : R) • ((1 - single (w ^ 4) 1) * wSumElem R w) := by
  rw [nuElementInv_eq_one_add_mul, mul_sub, mul_one, one_smul, one_smul, neg_smul, one_smul,
    ← sub_eq_add_neg, add_sub_assoc]

/-- `nuElement R w` and `nuElementInv R w` commute. -/
theorem commute_nuElement_nuElementInv (R : Type*) [CommRing R] {X : Type*} [Group X] (w : X) :
    Commute (nuElement R w) (nuElementInv R w) := by
  rw [nuElement_eq_one_add_mul, nuElementInv_eq_one_add_mul]
  have h := commute_one_sub_z_wSumElem R w
  exact (Commute.one_left _).add_left (((Commute.one_right _).add_right
    ((Commute.refl _).mul_right ((Commute.one_right _).sub_right h))).mul_left
      ((Commute.one_left _).add_left ((Commute.one_right _).add_right
        (h.symm.mul_right ((Commute.one_right _).sub_right (Commute.refl _))))))

/-- `nuElement R w * nuElementInv R w = 1` whenever `w ^ 8 = 1`. -/
theorem nuElement_mul_nuElementInv (R : Type*) [CommRing R] {X : Type*} [Group X] {w : X}
    (hw8 : w ^ 8 = 1) : nuElement R w * nuElementInv R w = 1 := by
  rw [nuElement_eq_comb, nuElementInv_eq_comb, nuBasis_comb_mul R hw8]; norm_num

/-- `nuElementInv R w * nuElement R w = 1` whenever `w ^ 8 = 1`. -/
theorem nuElementInv_mul_nuElement (R : Type*) [CommRing R] {X : Type*} [Group X] {w : X}
    (hw8 : w ^ 8 = 1) : nuElementInv R w * nuElement R w = 1 := by
  rw [(commute_nuElement_nuElementInv R w).eq.symm]; exact nuElement_mul_nuElementInv R hw8

/-- Unit `ν` in `MonoidAlgebra R X` associated to a group homomorphism `f : W →* X`. -/
noncomputable def nuUnitIn (R : Type*) [CommRing R] {X : Type*} [Group X] (f : W →* X) :
    (MonoidAlgebra R X)ˣ where
  val := nuElement R (f wGen); inv := nuElementInv R (f wGen)
  val_inv := nuElement_mul_nuElementInv R (by rw [← map_pow, wGen_pow_eight, map_one])
  inv_val := nuElementInv_mul_nuElement R (by rw [← map_pow, wGen_pow_eight, map_one])
theorem nuUnitIn_def (R : Type*) [CommRing R] {X : Type*} [Group X] (f : W →* X) :
    (nuUnitIn R f : MonoidAlgebra R X) = nuElement R (f wGen) := by rfl
@[simp, grind =] theorem coe_nuUnitIn (R : Type*) [CommRing R] {X : Type*} [Group X]
    (f : W →* X) : (nuUnitIn R f : MonoidAlgebra R X) = nuElement R (f wGen) := by rfl
@[simp, grind =] theorem coe_inv_nuUnitIn (R : Type*) [CommRing R] {X : Type*} [Group X]
    (f : W →* X) : (↑(nuUnitIn R f)⁻¹ : MonoidAlgebra R X) = nuElementInv R (f wGen) := by rfl

/-! ### 2. Rational Expression, Cube Formula, and Congruences Mod 5 and Mod 3 -/

private lemma ofNat_smul_one_eq (R : Type*) [CommRing R] {X : Type*} [Group X] (n : ℕ)
    [n.AtLeastTwo] : (OfNat.ofNat n : R) • (1 : MonoidAlgebra R X) = OfNat.ofNat n := by
  rw [← Nat.cast_ofNat, Nat.cast_smul_eq_nsmul, nsmul_one, Nat.cast_ofNat]
private lemma two_smul_one_sub_halfIdem (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (z : X) : (2 : R) • (1 - halfIdem R z) = 1 - single z (1 : R) := by
  rw [smul_sub, halfIdem_def, smul_smul, mul_invOf_self, one_smul,
    two_smul R (1 : MonoidAlgebra R X)]; abel

/-- Rational expression `ν = e + (1 - e)(3 + 2s)` when `2` is invertible in `R`. -/
theorem nuElement_eq_halfIdem (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (w : X) :
    nuElement R w =
      halfIdem R (w ^ 4) + (1 - halfIdem R (w ^ 4)) * (3 + (2 : R) • wSumElem R w) := by
  have hs : (3 : MonoidAlgebra R X) + (2 : R) • wSumElem R w =
      1 + (2 : R) • (1 + wSumElem R w) := by rw [smul_add, two_smul R, two_smul R,
    show (3 : MonoidAlgebra R X) = 1 + 1 + 1 by norm_num]; abel
  rw [hs, mul_add, mul_one, mul_smul_comm, ← smul_mul_assoc,
    two_smul_one_sub_halfIdem R (w ^ 4), nuElement_eq_one_add_mul]; abel

/-- Rational expression `ν⁻¹ = e + (1 - e)(3 - 2s)` when `2` is invertible in `R`. -/
theorem nuElementInv_eq_halfIdem (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (w : X) :
    nuElementInv R w =
      halfIdem R (w ^ 4) + (1 - halfIdem R (w ^ 4)) * (3 - (2 : R) • wSumElem R w) := by
  have hs : (3 : MonoidAlgebra R X) - (2 : R) • wSumElem R w =
      1 + (2 : R) • (1 - wSumElem R w) := by rw [smul_sub, two_smul R, two_smul R,
    show (3 : MonoidAlgebra R X) = 1 + 1 + 1 by norm_num]; abel
  rw [hs, mul_add, mul_one, mul_smul_comm, ← smul_mul_assoc,
    two_smul_one_sub_halfIdem R (w ^ 4), nuElementInv_eq_one_add_mul]; abel

private lemma nuPowThree_smul_eq (R : Type*) [CommRing R] {X : Type*} [Group X] {w : X}
    (hw8 : w ^ 8 = 1) : nuElement R w ^ 3 = 1 + (49 : R) • (1 - single (w ^ 4) 1) +
      (35 : R) • ((1 - single (w ^ 4) 1) * wSumElem R w) := by
  have hsq : nuElement R w ^ 2 = (1 : R) • (1 : MonoidAlgebra R X) + (8 : R) • (1 - single
      (w ^ 4) 1) + (6 : R) • ((1 - single (w ^ 4) 1) * wSumElem R w) := by
    rw [sq, nuElement_eq_comb, nuBasis_comb_mul R hw8]; norm_num
  rw [pow_succ, hsq, nuElement_eq_comb, nuBasis_comb_mul R hw8]; norm_num

/-- Exact integral cube formula `\eqref{eq:nucube}`:
`ν^3 = 1 + (1 - w^4)(49 + 35(w + w⁻¹))` whenever `w ^ 8 = 1`. -/
theorem nuPowThree_eq (R : Type*) [CommRing R] {X : Type*} [Group X] {w : X} (hw8 : w ^ 8 = 1) :
    nuElement R w ^ 3 = 1 + (1 - single (w ^ 4) 1) * (49 + (35 : R) • wSumElem R w) := by
  rw [nuPowThree_smul_eq R hw8, add_assoc, mul_add, ← ofNat_smul_one_eq R 49, mul_smul_comm,
    mul_one, mul_smul_comm]

/-- Rational cube formula `\eqref{eq:nucube}`:
`ν^3 = e + (1 - e)(99 + 70s)` when `2` is invertible in `R` and `w ^ 8 = 1`. -/
theorem nuPowThree_eq_halfIdem (R : Type*) [CommRing R] [Invertible (2 : R)] {X : Type*}
    [Group X] {w : X} (hw8 : w ^ 8 = 1) :
    nuElement R w ^ 3 =
      halfIdem R (w ^ 4) + (1 - halfIdem R (w ^ 4)) * (99 + (70 : R) • wSumElem R w) := by
  rw [nuPowThree_smul_eq R hw8, ← two_smul_one_sub_halfIdem R (w ^ 4), smul_mul_assoc,
    smul_smul, smul_smul, show (35 * 2 : R) = 70 by norm_num, mul_add, ← ofNat_smul_one_eq R 99,
    mul_smul_comm, mul_one, mul_smul_comm, show (99 : R) = 1 + 49 * 2 by norm_num, add_smul,
    one_smul]; abel

/-- Congruence `\eqref{eq:numod5}`:
`ν^3 - z = 5 * ((1 - z)(10 + 7s))` in `MonoidAlgebra R X` whenever `w ^ 8 = 1`. -/
theorem nuPowThree_sub_z_mod_five (R : Type*) [CommRing R] {X : Type*} [Group X] {w : X}
    (hw8 : w ^ 8 = 1) : nuElement R w ^ 3 - single (w ^ 4) 1 =
      (5 : R) • ((1 - single (w ^ 4) 1) * (10 + (7 : R) • wSumElem R w)) := by
  rw [nuPowThree_smul_eq R hw8, mul_add, ← ofNat_smul_one_eq R 10, mul_smul_comm, mul_one,
    mul_smul_comm, smul_add, smul_smul, smul_smul, show (5 * 10 : R) = 1 + 49 by norm_num,
    show (5 * 7 : R) = 35 by norm_num, add_smul, one_smul]; abel

/-- Congruence `\eqref{eq:numod3}`:
`ν^3 - μ = 3 * ((1 - e)(33 + 23s))` when `2` is invertible in `R` and `w ^ 8 = 1`. -/
theorem nuPowThree_sub_mu_mod_three (R : Type*) [CommRing R] [Invertible (2 : R)] {X : Type*}
    [Group X] {w : X} (hw8 : w ^ 8 = 1) : nuElement R w ^ 3 - muElement R w =
      (3 : R) • ((1 - halfIdem R (w ^ 4)) * (33 + (23 : R) • wSumElem R w)) := by
  rw [nuPowThree_eq_halfIdem R hw8, muElement_def]
  simp only [mul_add, ← ofNat_smul_one_eq, mul_smul_comm, mul_one, smul_add, smul_smul]
  rw [show (3 * 33 : R) = 99 by norm_num, show (3 * 23 : R) = 70 - 1 by norm_num, sub_smul,
    one_smul]; abel

/-! ### 3. Functoriality and Specializations to `G₃`, `Λ₃`, `G_r`, and Boundary Bridges -/

/-- `MonoidAlgebra.mapRingHom X φ` sends `nuElement R w` to `nuElement S w`. -/
theorem mapRingHom_nuElement {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {X : Type*} [Group X] (w : X) : mapRingHom X φ (nuElement R w) = nuElement S w := by
  rw [nuElement_def, nuElement_def]
  simp only [map_add, map_sub, map_mul, map_one, mapRingHom_single]

/-- `MonoidAlgebra.mapDomainRingHom R φ` sends `nuElement R w` to `nuElement R (φ w)`. -/
theorem mapDomainRingHom_nuElement (R : Type*) [CommRing R] {X Y : Type*} [Group X] [Group Y]
    (φ : X →* Y) (w : X) : mapDomainRingHom R φ (nuElement R w) = nuElement R (φ w) := by
  rw [nuElement_def, nuElement_def]
  simp only [map_add, map_sub, map_mul, map_one, mapDomainRingHom_apply, mapDomain_single,
    map_pow, map_inv]

/-- Element `ν ∈ ℤ[G₃]`. -/
noncomputable def nuG3 (r : ℕ) : MonoidAlgebra ℤ (G3Group r) :=
  nuElement ℤ (SemidirectProduct.inr wGen)
theorem nuG3_def (r : ℕ) : nuG3 r = nuElement ℤ (SemidirectProduct.inr wGen) := by rfl

/-- Unit `ν ∈ (ℤ[G₃])ˣ`. -/
noncomputable def nuG3Unit (r : ℕ) : (MonoidAlgebra ℤ (G3Group r))ˣ :=
  nuUnitIn ℤ (SemidirectProduct.inr : W →* G3Group r)
theorem nuG3Unit_def (r : ℕ) :
    nuG3Unit r = nuUnitIn ℤ (SemidirectProduct.inr : W →* G3Group r) := by rfl
@[simp, grind =] theorem coe_nuG3Unit (r : ℕ) :
    (nuG3Unit r : MonoidAlgebra ℤ (G3Group r)) = nuG3 r := by rfl
@[simp, grind =] theorem coe_inv_nuG3Unit (r : ℕ) :
    (↑(nuG3Unit r)⁻¹ : MonoidAlgebra ℤ (G3Group r)) =
      nuElementInv ℤ (SemidirectProduct.inr wGen) := by rfl

/-- Image of `ν^3` as a unit in `(Λ₃)ˣ = (ℤ[G₃] ⧸ (N̂))ˣ`. -/
noncomputable def nuLambda3Unit (r : ℕ) : (Lambda3Ring r)ˣ :=
  Units.map (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)}) :
    MonoidAlgebra ℤ (G3Group r) →* Lambda3Ring r) (nuG3Unit r ^ 3)
theorem nuLambda3Unit_def (r : ℕ) : nuLambda3Unit r = Units.map (Ideal.Quotient.mk (Ideal.span
    {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)}) :
      MonoidAlgebra ℤ (G3Group r) →* Lambda3Ring r) (nuG3Unit r ^ 3) := by rfl
@[simp, grind =] theorem coe_nuLambda3Unit (r : ℕ) :
    (nuLambda3Unit r : Lambda3Ring r) =
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)})
        (nuG3 r ^ 3) := by
  rw [nuLambda3Unit_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val,
    coe_nuG3Unit]
@[simp, grind =] theorem coe_inv_nuLambda3Unit (r : ℕ) :
    (↑(nuLambda3Unit r)⁻¹ : Lambda3Ring r) =
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)})
        (nuElementInv ℤ (SemidirectProduct.inr wGen) ^ 3) := by
  rw [nuLambda3Unit_def, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass,
    show (nuG3Unit r ^ 3)⁻¹ = (nuG3Unit r)⁻¹ ^ 3 from inv_pow _ 3, Units.val_pow_eq_pow_val,
    coe_inv_nuG3Unit]

/-- Element `ν ∈ ℤ[G_r]`. -/
noncomputable def nuVerbeken (r : ℕ) : IntG r := nuElement ℤ (wElem r)
theorem nuVerbeken_def (r : ℕ) : nuVerbeken r = nuElement ℤ (wElem r) := by rfl
/-- Unit `ν ∈ (ℤ[G_r])ˣ`. -/
noncomputable def nuVerbekenUnit (r : ℕ) : (IntG r)ˣ :=
  nuUnitIn ℤ (SemidirectProduct.inr : W →* VerbekenGroup r)
theorem nuVerbekenUnit_def (r : ℕ) :
    nuVerbekenUnit r = nuUnitIn ℤ (SemidirectProduct.inr : W →* VerbekenGroup r) := by rfl
@[simp, grind =] theorem coe_nuVerbekenUnit (r : ℕ) :
    (nuVerbekenUnit r : IntG r) = nuVerbeken r := by
  rw [nuVerbekenUnit_def, coe_nuUnitIn, nuVerbeken_def, wElem_def]
@[simp, grind =] theorem coe_inv_nuVerbekenUnit (r : ℕ) :
    (↑(nuVerbekenUnit r)⁻¹ : IntG r) = nuElementInv ℤ (wElem r) := by
  rw [nuVerbekenUnit_def, coe_inv_nuUnitIn, wElem_def]

/-- Explicit witness `Invertible (2 : ZMod 3)` (non-instance). -/
@[instance_reducible]
def zmodThreeInvTwo : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩

/-- Element `μ ∈ 𝔽₃[H]`. -/
noncomputable def muHMod3 (r : ℕ) : MonoidAlgebra (ZMod 3) (HGroup r) :=
  let _ : Invertible (2 : ZMod 3) := zmodThreeInvTwo
  muElement (ZMod 3) (SemidirectProduct.inr wGen)
theorem muHMod3_def (r : ℕ) :
    muHMod3 r = @muElement (ZMod 3) _ zmodThreeInvTwo (HGroup r) _
      (SemidirectProduct.inr wGen) := by rfl
/-- Unit `μ ∈ (𝔽₃[H])ˣ`. -/
noncomputable def muHMod3Unit (r : ℕ) : (MonoidAlgebra (ZMod 3) (HGroup r))ˣ :=
  let _ : Invertible (2 : ZMod 3) := zmodThreeInvTwo; muUnitH (ZMod 3) r
theorem muHMod3Unit_def (r : ℕ) :
    muHMod3Unit r = @muUnitH (ZMod 3) _ zmodThreeInvTwo r := by rfl
@[simp, grind =] theorem coe_muHMod3Unit (r : ℕ) :
    (muHMod3Unit r : MonoidAlgebra (ZMod 3) (HGroup r)) = muHMod3 r := by
  rw [muHMod3Unit_def, coe_muUnitH, muHMod3_def]
@[simp, grind =] theorem coe_inv_muHMod3Unit (r : ℕ) :
    (↑(muHMod3Unit r)⁻¹ : MonoidAlgebra (ZMod 3) (HGroup r)) =
      @muElementInv (ZMod 3) _ zmodThreeInvTwo (HGroup r) _ (SemidirectProduct.inr wGen) := by
  rw [muHMod3Unit_def, coe_inv_muUnitH]

/-- Modulo `3` in `𝔽₃[H]`, `ν^3` equals `μ`. -/
theorem nuPowThree_mod_three_eq_mu_HMod3 (r : ℕ) :
    hToHMod3 r (nuElement ℤ (SemidirectProduct.inr wGen : HGroup r) ^ 3) = muHMod3 r := by
  let _ : Invertible (2 : ZMod 3) := zmodThreeInvTwo
  rw [hToHMod3_def, map_pow, mapRingHom_nuElement, muHMod3_def, ← sub_eq_zero,
    nuPowThree_sub_mu_mod_three (ZMod 3) (by rw [← map_pow, wGen_pow_eight, map_one]),
    show (3 : ZMod 3) = 0 by decide, zero_smul]

/-- Under `lambda3ToHMod3 r : Λ₃ →+* 𝔽₃[H]`, `nuLambda3Unit r` maps to `muHMod3Unit r`. -/
theorem lambda3ToHMod3_nuLambda3Unit (r : ℕ) :
    lambda3ToHMod3 r (nuLambda3Unit r : Lambda3Ring r) =
      (muHMod3Unit r : MonoidAlgebra (ZMod 3) (HGroup r)) := by
  rw [coe_nuLambda3Unit, lambda3ToHMod3_mk, map_pow, nuG3_def, mapDomainRingHom_nuElement,
    show g3ToHHom r (SemidirectProduct.inr wGen) = SemidirectProduct.inr wGen by ext <;> simp,
    nuPowThree_mod_three_eq_mu_HMod3, coe_muHMod3Unit]

/-- Under `lambda3ToHMod3 r`, `(nuLambda3Unit r)⁻¹` maps to `(muHMod3Unit r)⁻¹`. -/
theorem lambda3ToHMod3_inv_nuLambda3Unit (r : ℕ) :
    lambda3ToHMod3 r (↑(nuLambda3Unit r)⁻¹ : Lambda3Ring r) =
      (↑(muHMod3Unit r)⁻¹ : MonoidAlgebra (ZMod 3) (HGroup r)) := by
  have h1 := congrArg (fun x ↦ (↑(muHMod3Unit r)⁻¹ : MonoidAlgebra (ZMod 3) (HGroup r)) * x)
    (by rw [← lambda3ToHMod3_nuLambda3Unit r, ← map_mul, Units.mul_inv, map_one] :
      (muHMod3Unit r : MonoidAlgebra (ZMod 3) (HGroup r)) *
        lambda3ToHMod3 r (↑(nuLambda3Unit r)⁻¹ : Lambda3Ring r) = 1)
  rwa [← mul_assoc, Units.inv_mul, one_mul, mul_one] at h1

private lemma mapDomainRingEquiv_sigmaH_symm_eq (R : Type*) [CommRing R] (r : ℕ) :
    (mapDomainRingEquiv R (sigmaH r)).symm = mapDomainRingEquiv R (sigmaH r) := by
  refine RingEquiv.ext fun x ↦ ?_; rw [RingEquiv.symm_apply_eq]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
  | single g c =>
    simp only [mapDomainRingEquiv_single, show sigmaH r (sigmaH r g) = g by ext <;> simp]

/-- On `R[H]`, `RingEquiv.conj (muUnitH R r)` equals `(RingEquiv.conj (muUnitH R r)).symm`. -/
theorem ringEquiv_conj_muUnitH_eq_symm (R : Type*) [CommRing R] [Invertible (2 : R)] (r : ℕ) :
    RingEquiv.conj (muUnitH R r) = (RingEquiv.conj (muUnitH R r)).symm := by
  have hconj := congrArg RingEquiv.symm (mapDomainRingEquiv_sigmaH_eq_conj_in R r)
  rw [mapDomainRingEquiv_sigmaH_symm_eq, RingEquiv.symm_symm] at hconj
  exact hconj.symm.trans (mapDomainRingEquiv_sigmaH_eq_conj_in R r)

/-- Compatibility of `hToHMod3 r` with `sigmaH r` and `muHMod3Unit r`. -/
theorem hToHMod3_mapDomainRingEquiv_sigmaH (r : ℕ) (a : MonoidAlgebra ℤ (HGroup r)) :
    hToHMod3 r (mapDomainRingEquiv ℤ (sigmaH r) a) =
      (RingEquiv.conj (muHMod3Unit r)).symm (hToHMod3 r a) := by
  let _ : Invertible (2 : ZMod 3) := zmodThreeInvTwo
  rw [muHMod3Unit_def, ← mapDomainRingEquiv_sigmaH_eq_conj_in (ZMod 3) r]
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single g c => simp [hToHMod3_single]

/-- Compatibility of `lambda3ToHMod3 r` with `(RingEquiv.conj (nuLambda3Unit r)).symm`. -/
theorem lambda3ToHMod3_conj_symm_nuLambda3Unit (r : ℕ) (b : Lambda3Ring r) :
    lambda3ToHMod3 r ((RingEquiv.conj (nuLambda3Unit r)).symm b) =
      (RingEquiv.conj (muHMod3Unit r)).symm (lambda3ToHMod3 r b) := by
  rw [RingEquiv.conj_symm_apply, RingEquiv.conj_symm_apply, map_mul, map_mul,
    lambda3ToHMod3_nuLambda3Unit, lambda3ToHMod3_inv_nuLambda3Unit]

/-- Compatibility of `lambda3ToHMod3 r` with `RingEquiv.conj (nuLambda3Unit r)`. -/
theorem lambda3ToHMod3_conj_nuLambda3Unit (r : ℕ) (b : Lambda3Ring r) :
    lambda3ToHMod3 r (RingEquiv.conj (nuLambda3Unit r) b) =
      (RingEquiv.conj (muHMod3Unit r)).symm (lambda3ToHMod3 r b) := by
  let _ : Invertible (2 : ZMod 3) := zmodThreeInvTwo
  rw [RingEquiv.conj_apply, map_mul, map_mul, lambda3ToHMod3_nuLambda3Unit,
    lambda3ToHMod3_inv_nuLambda3Unit, ← RingEquiv.conj_apply, muHMod3Unit_def]
  nth_rw 1 [ringEquiv_conj_muUnitH_eq_symm (ZMod 3) r]

/-- Forward gluing between `σ_H` on `ℤ[H]` and `conj(ν^3)` on `Λ₃`. -/
theorem hToHMod3_sigmaH_eq_lambda3ToHMod3_conj_symm_nuLambda3Unit (r : ℕ)
    {a : MonoidAlgebra ℤ (HGroup r)} {b : Lambda3Ring r}
    (hab : hToHMod3 r a = lambda3ToHMod3 r b) :
    hToHMod3 r (mapDomainRingEquiv ℤ (sigmaH r) a) =
      lambda3ToHMod3 r ((RingEquiv.conj (nuLambda3Unit r)).symm b) := by
  rw [hToHMod3_mapDomainRingEquiv_sigmaH, lambda3ToHMod3_conj_symm_nuLambda3Unit, hab]

/-- Inverse gluing between `σ_H⁻¹` on `ℤ[H]` and `(conj(ν^3))⁻¹` on `Λ₃`. -/
theorem hToHMod3_sigmaH_symm_eq_lambda3ToHMod3_conj_nuLambda3Unit (r : ℕ)
    {a : MonoidAlgebra ℤ (HGroup r)} {b : Lambda3Ring r}
    (hab : hToHMod3 r a = lambda3ToHMod3 r b) :
    hToHMod3 r ((mapDomainRingEquiv ℤ (sigmaH r)).symm a) =
      lambda3ToHMod3 r (RingEquiv.conj (nuLambda3Unit r) b) := by
  rw [mapDomainRingEquiv_sigmaH_symm_eq, hToHMod3_mapDomainRingEquiv_sigmaH,
    lambda3ToHMod3_conj_nuLambda3Unit, hab]

private lemma single_zGen_g3_mem_center (r : ℕ) :
    single (SemidirectProduct.inr zGen : G3Group r) (1 : ℤ) ∈
      Set.center (MonoidAlgebra ℤ (G3Group r)) := by
  have hz : (SemidirectProduct.inr zGen : G3Group r) ∈ Subgroup.center (G3Group r) := by
    rw [Subgroup.mem_center_iff]; intro g
    have hzact : g3Action r zGen = 1 := by
      rw [← wGen_pow_four, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, map_pow, map_pow,
        show g3Action r wGen ^ 2 = 1 by ext x : 1; simp [sq, MulAut.mul_apply], one_pow]
    ext <;> simp [hzact, Subgroup.mem_center_iff.mp zGen_mem_center g.right]
  rw [_root_.Semigroup.mem_center_iff]; intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | single g c =>
    rw [single_mul_single, single_mul_single, Subgroup.mem_center_iff.mp hz g, one_mul, mul_one]

/-- The image of `nuLambda3Unit r` in `Λ₃ / 5Λ₃` is central. -/
theorem lambda3ToMod5_nuLambda3Unit_mem_center (r : ℕ) :
    lambda3ToMod5 r (nuLambda3Unit r : Lambda3Ring r) ∈ Set.center (Lambda3Mod5 r) := by
  let π₃ : MonoidAlgebra ℤ (G3Group r) →+* Lambda3Ring r :=
    Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)})
  have heq : lambda3ToMod5 r (nuLambda3Unit r : Lambda3Ring r) =
      lambda3ToMod5 r (π₃ (single (SemidirectProduct.inr zGen : G3Group r) (1 : ℤ))) := by
    rw [coe_nuLambda3Unit, nuG3_def]
    change lambda3ToMod5 r (π₃ (nuElement ℤ (SemidirectProduct.inr wGen : G3Group r) ^ 3)) = _
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← wGen_pow_four, map_pow,
      nuPowThree_sub_z_mod_five ℤ (by rw [← map_pow, wGen_pow_eight, map_one]),
      show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, map_mul,
      map_mul, map_natCast, map_natCast,
      (by exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _) :
        ((5 : ℕ) : Lambda3Mod5 r) = 0), zero_mul]
  rw [heq, _root_.Semigroup.mem_center_iff]; intro x
  obtain ⟨y, rfl⟩ := lambda3ToMod5_surjective r x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  dsimp only [π₃]
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul,
    _root_.Semigroup.mem_center_iff.mp (single_zGen_g3_mem_center r) a]

/-- Conjugation by `ν^3` on `Λ₃ / 5Λ₃` is the identity (`RingEquiv.refl`). -/
theorem conj_nu3_on_Lambda3Mod5_eq_id (r : ℕ) :
    (RingEquiv.conj (Units.map (lambda3ToMod5 r : Lambda3Ring r →* Lambda3Mod5 r)
      (nuLambda3Unit r))).symm = RingEquiv.refl (Lambda3Mod5 r) := by
  refine RingEquiv.ext fun x ↦ ?_
  let u := Units.map (lambda3ToMod5 r : Lambda3Ring r →* Lambda3Mod5 r) (nuLambda3Unit r)
  have hz : x * (u : Lambda3Mod5 r) = (u : Lambda3Mod5 r) * x :=
    _root_.Semigroup.mem_center_iff.mp (lambda3ToMod5_nuLambda3Unit_mem_center r) x
  rw [RingEquiv.conj_symm_apply, RingEquiv.refl_apply, mul_assoc]
  change (↑u⁻¹ : Lambda3Mod5 r) * (x * (u : Lambda3Mod5 r)) = x
  rw [hz, ← mul_assoc, u.inv_mul, one_mul]

/-- Direct conjugation by `ν^3` on `Λ₃ / 5Λ₃` is also `RingEquiv.refl`. -/
theorem conj_nu3_on_Lambda3Mod5_eq_refl (r : ℕ) :
    RingEquiv.conj (Units.map (lambda3ToMod5 r : Lambda3Ring r →* Lambda3Mod5 r)
      (nuLambda3Unit r)) = RingEquiv.refl (Lambda3Mod5 r) := by
  simpa using congrArg RingEquiv.symm (conj_nu3_on_Lambda3Mod5_eq_id r)

/-- Conjugating by `(nuLambda3Unit r)⁻¹` on the left commutes with `lambda3ToMod5 r`. -/
theorem lambda3ToMod5_conj_symm_nuLambda3Unit (r : ℕ) (b : Lambda3Ring r) :
    lambda3ToMod5 r ((RingEquiv.conj (nuLambda3Unit r)).symm b) = lambda3ToMod5 r b := by
  simpa [RingEquiv.conj_symm_apply] using
    RingEquiv.congr_fun (conj_nu3_on_Lambda3Mod5_eq_id r) (lambda3ToMod5 r b)

/-- Conjugating by `nuLambda3Unit r` on the left commutes with `lambda3ToMod5 r`. -/
theorem lambda3ToMod5_conj_nuLambda3Unit (r : ℕ) (b : Lambda3Ring r) :
    lambda3ToMod5 r (RingEquiv.conj (nuLambda3Unit r) b) = lambda3ToMod5 r b := by
  simpa [RingEquiv.conj_apply] using
    RingEquiv.congr_fun (conj_nu3_on_Lambda3Mod5_eq_refl r) (lambda3ToMod5 r b)

end Papers.arxiv_2608_03254
