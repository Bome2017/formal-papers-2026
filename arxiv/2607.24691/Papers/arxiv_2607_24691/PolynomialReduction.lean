module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Matić, Radoš Radoičić, "A
   computer-assisted proof of Kuperberg's six-cylinder conjecture", arXiv:2607.24691,
   https://arxiv.org/abs/2607.24691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2607_24691.DelsarteBochner
public import Papers.arxiv_2607_24691.QuatGeometry
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Homogenized Safe Zone and Polynomial Reduction of the Six-Cylinder Bound

Homogenization of the safe-zone inequalities `U_h` (degree `4`) and `Q_h` (degree `8`) on `ℝ⁴`,
cone invariance and sphere uniqueness (`def:UhQh`, `lem:homogQ`), and the polynomial
reformulation of the Delsarte–Bochner upper bound under hypotheses `(H1)`–`(H6)` (`thm:polyform`).

## Main declarations

* `Papers.arxiv_2607_24691.uhPolyInt`, `qhPolyInt`, `uhPoly`, `qhPoly`, `coneK`:
  homogenized degree-`4` and degree-`8` safe-zone polynomials and the cone `K ⊆ ℝ⁴ \ {0}`.
* `Papers.arxiv_2607_24691.uhPolyInt_isHomogeneous`, `qhPolyInt_isHomogeneous`,
  `eval_uhPoly_of_unit`, `eval_qhPoly_of_unit`, `mem_coneK_iff`, `coneK_smul`, `coneK_neg`,
  `safeZone_eq_image_coneK`, `eq_of_isHomogeneous_of_eval_eq_on_sphere`, `uhPoly_unique`,
  `qhPoly_unique`: homogeneity, unit-sphere evaluation, cone invariance, and uniqueness
  (`lem:homogQ`).
* `Papers.arxiv_2607_24691.polyP`, `polyG`, `polyform_ncard_le_six`,
  `polyform_cylinders_ncard_le_six`, `polyform_bound`: polynomial Delsarte–Bochner reduction
  concluding `|X| ≤ 6` and `|S| ≤ 6` under `(H1)`–`(H6)` (`thm:polyform`).

## Source correspondence

* `cylindersKuperberg.tex` (`arXiv:2607.24691`):
  - Section 5.3: `\label{def:UhQh}` and `\label{lem:homogQ}`.
  - Section 5.4: `\label{thm:polyform}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24691

open scoped Matrix Quaternion RealInnerProductSpace

/-! ### 1. Homogenization (`subsec:homogQ`) -/

/-- Homogenized separation polynomial vector `𝕎` with entries in `MvPolynomial (Fin 4) ℤ`. -/
private noncomputable def vecWPolyInt (i : Fin 3) : MvPolynomial (Fin 4) ℤ :=
  ![2 * quatRotPolyInt 0 2, 2 * quatRotPolyInt 1 2, 2 * quatRotPolyInt 2 2 - 2 * normSqPolyInt] i

/-- Squared norm `|𝕎|²` in `MvPolynomial (Fin 4) ℤ`. -/
private noncomputable def normSqWPolyInt : MvPolynomial (Fin 4) ℤ :=
  vecWPolyInt 0 ^ 2 + vecWPolyInt 1 ^ 2 + vecWPolyInt 2 ^ 2

/-- Homogenized dot product `𝕎 · 𝔻₂` in `MvPolynomial (Fin 4) ℤ`. -/
private noncomputable def dotWD2PolyInt : MvPolynomial (Fin 4) ℤ :=
  vecWPolyInt 0 * quatRotPolyInt 0 0 +
    vecWPolyInt 1 * quatRotPolyInt 1 0 +
    vecWPolyInt 2 * quatRotPolyInt 2 0

/-- Definition `def:UhQh`: homogenized degree-`4` polynomial `U_h ∈ ℤ[q₀, q₁, q₂, q₃]`. -/
noncomputable def uhPolyInt : MvPolynomial (Fin 4) ℤ :=
  normSqWPolyInt - 4 * quatRotPolyInt 0 2 ^ 2 - 4 * normSqPolyInt ^ 2

/-- Definition `def:UhQh`: homogenized degree-`8` polynomial `Q_h ∈ ℤ[q₀, q₁, q₂, q₃]`. -/
noncomputable def qhPolyInt : MvPolynomial (Fin 4) ℤ :=
  (normSqWPolyInt - 4 * normSqPolyInt ^ 2) * (quatRotPolyInt 1 0 ^ 2 + quatRotPolyInt 2 0 ^ 2) -
    (normSqPolyInt ^ 2 * (2 * quatRotPolyInt 0 2) ^ 2 -
      2 * quatRotPolyInt 0 0 * (2 * quatRotPolyInt 0 2) * dotWD2PolyInt +
      dotWD2PolyInt ^ 2)

theorem uhPolyInt_def :
    uhPolyInt =
      ((2 * quatRotPolyInt 0 2) ^ 2 + (2 * quatRotPolyInt 1 2) ^ 2 +
          (2 * quatRotPolyInt 2 2 - 2 * normSqPolyInt) ^ 2) -
        4 * quatRotPolyInt 0 2 ^ 2 - 4 * normSqPolyInt ^ 2 := by
  rw [uhPolyInt, normSqWPolyInt]; rfl

theorem qhPolyInt_def :
    qhPolyInt =
      (((2 * quatRotPolyInt 0 2) ^ 2 + (2 * quatRotPolyInt 1 2) ^ 2 +
            (2 * quatRotPolyInt 2 2 - 2 * normSqPolyInt) ^ 2) -
          4 * normSqPolyInt ^ 2) *
        (quatRotPolyInt 1 0 ^ 2 + quatRotPolyInt 2 0 ^ 2) -
      (normSqPolyInt ^ 2 * (2 * quatRotPolyInt 0 2) ^ 2 -
        2 * quatRotPolyInt 0 0 * (2 * quatRotPolyInt 0 2) *
          (2 * quatRotPolyInt 0 2 * quatRotPolyInt 0 0 +
            2 * quatRotPolyInt 1 2 * quatRotPolyInt 1 0 +
            (2 * quatRotPolyInt 2 2 - 2 * normSqPolyInt) * quatRotPolyInt 2 0) +
        (2 * quatRotPolyInt 0 2 * quatRotPolyInt 0 0 +
          2 * quatRotPolyInt 1 2 * quatRotPolyInt 1 0 +
          (2 * quatRotPolyInt 2 2 - 2 * normSqPolyInt) * quatRotPolyInt 2 0) ^ 2) := by
  rw [qhPolyInt, normSqWPolyInt, dotWD2PolyInt]; rfl

/-- Real lift `U_h ∈ ℝ[q₀, q₁, q₂, q₃]`. -/
noncomputable def uhPoly : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.map (Int.castRingHom ℝ) uhPolyInt

/-- Real lift `Q_h ∈ ℝ[q₀, q₁, q₂, q₃]`. -/
noncomputable def qhPoly : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.map (Int.castRingHom ℝ) qhPolyInt

theorem uhPoly_def : uhPoly = MvPolynomial.map (Int.castRingHom ℝ) uhPolyInt := by rw [uhPoly]
theorem qhPoly_def : qhPoly = MvPolynomial.map (Int.castRingHom ℝ) qhPolyInt := by rw [qhPoly]

/-- Definition `def:UhQh`: the safe-zone cone
`K = {q ∈ ℝ⁴ \ {0} | Q_h(q) ≥ 0 ∧ U_h(q) ≥ 0}`. -/
def coneK : Set (Fin 4 → ℝ) :=
  {q | q ≠ 0 ∧ 0 ≤ MvPolynomial.eval q qhPoly ∧ 0 ≤ MvPolynomial.eval q uhPoly}

theorem coneK_def :
    coneK = {q | q ≠ 0 ∧ 0 ≤ MvPolynomial.eval q qhPoly ∧ 0 ≤ MvPolynomial.eval q uhPoly} := by
  rw [coneK]

@[simp] theorem mem_coneK_def (q : Fin 4 → ℝ) :
    q ∈ coneK ↔ q ≠ 0 ∧ 0 ≤ MvPolynomial.eval q qhPoly ∧ 0 ≤ MvPolynomial.eval q uhPoly := by
  rw [coneK_def, Set.mem_ofPred_eq]

private lemma isHomogeneous_ofNat_mul {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 4) R} (k : ℕ) (hp : p.IsHomogeneous n) :
    ((k : MvPolynomial (Fin 4) R) * p).IsHomogeneous n := by
  have h := (MvPolynomial.isHomogeneous_C (Fin 4) (k : R)).mul hp
  simpa [map_natCast] using h

private lemma quatRotPolyInt_isHomogeneous (i j : Fin 3) :
    (quatRotPolyInt i j).IsHomogeneous 2 := by
  have hx (k : Fin 4) : (MvPolynomial.X k : MvPolynomial (Fin 4) ℤ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℤ k
  have hsq (k : Fin 4) : ((MvPolynomial.X k : MvPolynomial (Fin 4) ℤ) ^ 2).IsHomogeneous 2 :=
    (hx k).pow 2
  have hmul (a b : Fin 4) :
      ((MvPolynomial.X a : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X b).IsHomogeneous 2 :=
    (hx a).mul (hx b)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    quatRotPolyInt_zero_zero, quatRotPolyInt_zero_one, quatRotPolyInt_zero_two,
    quatRotPolyInt_one_zero, quatRotPolyInt_one_one, quatRotPolyInt_one_two,
    quatRotPolyInt_two_zero, quatRotPolyInt_two_one, quatRotPolyInt_two_two]
  · exact (((hsq 0).add (hsq 1)).sub (hsq 2)).sub (hsq 3)
  · exact isHomogeneous_ofNat_mul 2 ((hmul 1 2).sub (hmul 0 3))
  · exact isHomogeneous_ofNat_mul 2 ((hmul 1 3).add (hmul 0 2))
  · exact isHomogeneous_ofNat_mul 2 ((hmul 1 2).add (hmul 0 3))
  · exact (((hsq 0).sub (hsq 1)).add (hsq 2)).sub (hsq 3)
  · exact isHomogeneous_ofNat_mul 2 ((hmul 2 3).sub (hmul 0 1))
  · exact isHomogeneous_ofNat_mul 2 ((hmul 1 3).sub (hmul 0 2))
  · exact isHomogeneous_ofNat_mul 2 ((hmul 2 3).add (hmul 0 1))
  · exact (((hsq 0).sub (hsq 1)).sub (hsq 2)).add (hsq 3)

private lemma normSqPolyInt_isHomogeneous : normSqPolyInt.IsHomogeneous 2 := by
  rw [normSqPolyInt_def]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ (MvPolynomial.isHomogeneous_X ℤ i).pow 2

private lemma vecWPolyInt_isHomogeneous (i : Fin 3) : (vecWPolyInt i).IsHomogeneous 2 := by
  fin_cases i
  · exact isHomogeneous_ofNat_mul 2 (quatRotPolyInt_isHomogeneous 0 2)
  · exact isHomogeneous_ofNat_mul 2 (quatRotPolyInt_isHomogeneous 1 2)
  · exact (isHomogeneous_ofNat_mul 2 (quatRotPolyInt_isHomogeneous 2 2)).sub
      (isHomogeneous_ofNat_mul 2 normSqPolyInt_isHomogeneous)

private lemma normSqWPolyInt_isHomogeneous : normSqWPolyInt.IsHomogeneous 4 :=
  (((vecWPolyInt_isHomogeneous 0).pow 2).add ((vecWPolyInt_isHomogeneous 1).pow 2)).add
    ((vecWPolyInt_isHomogeneous 2).pow 2)

private lemma dotWD2PolyInt_isHomogeneous : dotWD2PolyInt.IsHomogeneous 4 :=
  (((vecWPolyInt_isHomogeneous 0).mul (quatRotPolyInt_isHomogeneous 0 0)).add
    ((vecWPolyInt_isHomogeneous 1).mul (quatRotPolyInt_isHomogeneous 1 0))).add
    ((vecWPolyInt_isHomogeneous 2).mul (quatRotPolyInt_isHomogeneous 2 0))

/-- Lemma `lem:homogQ` (a): `U_h` is homogeneous of degree `4`. -/
theorem uhPolyInt_isHomogeneous : uhPolyInt.IsHomogeneous 4 := by
  rw [uhPolyInt]
  exact (normSqWPolyInt_isHomogeneous.sub
    (isHomogeneous_ofNat_mul 4 ((quatRotPolyInt_isHomogeneous 0 2).pow 2))).sub
    (isHomogeneous_ofNat_mul 4 (normSqPolyInt_isHomogeneous.pow 2))

/-- Lemma `lem:homogQ` (a): `Q_h` is homogeneous of degree `8`. -/
theorem qhPolyInt_isHomogeneous : qhPolyInt.IsHomogeneous 8 := by
  rw [qhPolyInt]
  have hL1 : (normSqWPolyInt - 4 * normSqPolyInt ^ 2).IsHomogeneous 4 :=
    normSqWPolyInt_isHomogeneous.sub
      (isHomogeneous_ofNat_mul 4 (normSqPolyInt_isHomogeneous.pow 2))
  have hL2 : (quatRotPolyInt 1 0 ^ 2 + quatRotPolyInt 2 0 ^ 2).IsHomogeneous 4 :=
    ((quatRotPolyInt_isHomogeneous 1 0).pow 2).add ((quatRotPolyInt_isHomogeneous 2 0).pow 2)
  have hR1 : (normSqPolyInt ^ 2 * (2 * quatRotPolyInt 0 2) ^ 2).IsHomogeneous 8 :=
    (normSqPolyInt_isHomogeneous.pow 2).mul
      ((isHomogeneous_ofNat_mul 2 (quatRotPolyInt_isHomogeneous 0 2)).pow 2)
  have hR2 :
      (2 * quatRotPolyInt 0 0 * (2 * quatRotPolyInt 0 2) * dotWD2PolyInt).IsHomogeneous 8 :=
    ((isHomogeneous_ofNat_mul 2 (quatRotPolyInt_isHomogeneous 0 0)).mul
      (isHomogeneous_ofNat_mul 2 (quatRotPolyInt_isHomogeneous 0 2))).mul
      dotWD2PolyInt_isHomogeneous
  have hR3 : (dotWD2PolyInt ^ 2).IsHomogeneous 8 := dotWD2PolyInt_isHomogeneous.pow 2
  exact (hL1.mul hL2).sub ((hR1.sub hR2).add hR3)

theorem uhPoly_isHomogeneous : uhPoly.IsHomogeneous 4 :=
  uhPolyInt_isHomogeneous.map (Int.castRingHom ℝ)

theorem qhPoly_isHomogeneous : qhPoly.IsHomogeneous 8 :=
  qhPolyInt_isHomogeneous.map (Int.castRingHom ℝ)

private lemma eval_map_int_normSqPolyInt (q : Fin 4 → ℝ) :
    MvPolynomial.eval q (MvPolynomial.map (Int.castRingHom ℝ) normSqPolyInt) =
      ∑ i : Fin 4, q i ^ 2 := by
  simp [normSqPolyInt_def, map_sum, map_pow]

private lemma eval_map_int_quatRotPolyInt (q : Fin 4 → ℝ) (i j : Fin 3) :
    MvPolynomial.eval q (MvPolynomial.map (Int.castRingHom ℝ) (quatRotPolyInt i j)) =
      Quaternion.rotMatrix (quatOfFin4 q) i j := by
  have h := congrFun (congrFun (eval_quatRotPoly_eq_rotMatrix q) i) j
  simpa only [Matrix.map_apply, quatRotPolyR_apply] using h

/-- Lemma `lem:homogQ` (b) for coordinate vectors: on the unit sphere `|q|² = 1`,
`U_h(q) = U₁²(R(q)) - 4`. -/
theorem eval_uhPoly_of_unit_fin4 {q : Fin 4 → ℝ} (hq : ∑ i : Fin 4, q i ^ 2 = 1) :
    MvPolynomial.eval q uhPoly =
      u1Sq ⟨Quaternion.rotMatrix (quatOfFin4 q),
        Quaternion.rotMatrix_mem_specialOrthogonalGroup (by rw [normSq_quatOfFin4, hq])⟩ - 4 := by
  let g : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨Quaternion.rotMatrix (quatOfFin4 q),
      Quaternion.rotMatrix_mem_specialOrthogonalGroup (by rw [normSq_quatOfFin4, hq])⟩
  rw [uhPoly_def, uhPolyInt_def, u1Sq_def, norm_sq_vecW g, inner_vecW_vecD1 g]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval_map_int_normSqPolyInt,
    eval_map_int_quatRotPolyInt, hq]
  change ((2 * g.1 0 2) ^ 2 + (2 * g.1 1 2) ^ 2 + (2 * g.1 2 2 - 2 * 1) ^ 2) -
      4 * g.1 0 2 ^ 2 - 4 * 1 ^ 2 =
    ((2 * g.1 0 2) ^ 2 + (2 * g.1 1 2) ^ 2 + (2 * g.1 2 2 - 2) ^ 2) - (2 * g.1 0 2) ^ 2 - 4
  ring

/-- Lemma `lem:homogQ` (b) for coordinate vectors: on the unit sphere `|q|² = 1`,
`Q_h(q) = Q(R(q))`. -/
theorem eval_qhPoly_of_unit_fin4 {q : Fin 4 → ℝ} (hq : ∑ i : Fin 4, q i ^ 2 = 1) :
    MvPolynomial.eval q qhPoly =
      qAlg ⟨Quaternion.rotMatrix (quatOfFin4 q),
        Quaternion.rotMatrix_mem_specialOrthogonalGroup (by rw [normSq_quatOfFin4, hq])⟩ := by
  let g : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨Quaternion.rotMatrix (quatOfFin4 q),
      Quaternion.rotMatrix_mem_specialOrthogonalGroup (by rw [normSq_quatOfFin4, hq])⟩
  rw [qhPoly_def, qhPolyInt_def, qAlg_def, norm_sq_vecW g, normSqN2_eq_sq_add_sq g,
    gammaQ_def g, inner_vecW_vecD1 g, inner_vecW_vecD2 g, inner_vecD1_vecD2 g]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval_map_int_normSqPolyInt,
    eval_map_int_quatRotPolyInt, hq]
  change (((2 * g.1 0 2) ^ 2 + (2 * g.1 1 2) ^ 2 + (2 * g.1 2 2 - 2 * 1) ^ 2) - 4 * 1 ^ 2) *
        (g.1 1 0 ^ 2 + g.1 2 0 ^ 2) -
      (1 ^ 2 * (2 * g.1 0 2) ^ 2 -
        2 * g.1 0 0 * (2 * g.1 0 2) *
          (2 * g.1 0 2 * g.1 0 0 + 2 * g.1 1 2 * g.1 1 0 + (2 * g.1 2 2 - 2 * 1) * g.1 2 0) +
        (2 * g.1 0 2 * g.1 0 0 + 2 * g.1 1 2 * g.1 1 0 + (2 * g.1 2 2 - 2 * 1) * g.1 2 0) ^ 2) =
    (((2 * g.1 0 2) ^ 2 + (2 * g.1 1 2) ^ 2 + (2 * g.1 2 2 - 2) ^ 2) - 4) *
        (g.1 1 0 ^ 2 + g.1 2 0 ^ 2) -
      ((2 * g.1 0 2) ^ 2 -
        2 * (2 * g.1 0 2) *
          (2 * g.1 0 2 * g.1 0 0 + 2 * g.1 1 2 * g.1 1 0 + (2 * g.1 2 2 - 2) * g.1 2 0) *
          g.1 0 0 +
        (2 * g.1 0 2 * g.1 0 0 + 2 * g.1 1 2 * g.1 1 0 + (2 * g.1 2 2 - 2) * g.1 2 0) ^ 2)
  ring

/-- Lemma `lem:homogQ` (b) for unit quaternions `q : ℍ[ℝ]`. -/
theorem eval_uhPoly_of_unit {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    MvPolynomial.eval (fin4OfQuat q) uhPoly =
      u1Sq ⟨Quaternion.rotMatrix q, Quaternion.rotMatrix_mem_specialOrthogonalGroup hq⟩ - 4 := by
  have hsum : ∑ i : Fin 4, fin4OfQuat q i ^ 2 = 1 := by rw [sum_sq_fin4OfQuat, hq]
  simpa using eval_uhPoly_of_unit_fin4 hsum

/-- Lemma `lem:homogQ` (b) for unit quaternions `q : ℍ[ℝ]`. -/
theorem eval_qhPoly_of_unit {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    MvPolynomial.eval (fin4OfQuat q) qhPoly =
      qAlg ⟨Quaternion.rotMatrix q, Quaternion.rotMatrix_mem_specialOrthogonalGroup hq⟩ := by
  have hsum : ∑ i : Fin 4, fin4OfQuat q i ^ 2 = 1 := by rw [sum_sq_fin4OfQuat, hq]
  simpa using eval_qhPoly_of_unit_fin4 hsum

/-- Radial normalization `q̂ = q / |q|` on `ℝ⁴`. -/
noncomputable def normalizeFin4 (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (Real.sqrt (∑ i : Fin 4, q i ^ 2))⁻¹ • q

theorem normalizeFin4_def (q : Fin 4 → ℝ) :
    normalizeFin4 q = (Real.sqrt (∑ i : Fin 4, q i ^ 2))⁻¹ • q := by
  rw [normalizeFin4]

theorem sum_sq_pos_of_ne_zero {q : Fin 4 → ℝ} (hq : q ≠ 0) : 0 < ∑ i : Fin 4, q i ^ 2 := by
  have hex : ∃ i : Fin 4, q i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq (funext hall)
  rcases hex with ⟨i, hi⟩
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (q j)) (Finset.mem_univ i))

theorem sum_sq_normalizeFin4 {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    ∑ i : Fin 4, normalizeFin4 q i ^ 2 = 1 := by
  have hpos : 0 < ∑ i : Fin 4, q i ^ 2 := sum_sq_pos_of_ne_zero hq
  rw [normalizeFin4_def]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
  rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']

theorem eval_smul_of_isHomogeneous {n : ℕ} {p : MvPolynomial (Fin 4) ℝ}
    (hp : p.IsHomogeneous n) (c : ℝ) (q : Fin 4 → ℝ) :
    MvPolynomial.eval (c • q) p = c ^ n * MvPolynomial.eval q p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i : Fin 4, d i = n := by
    have hcoeff : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hp hcoeff
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
    Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- Lemma `lem:homogQ` (c): `q ∈ K` if and only if `R(q̂) ∈ safeZone`. -/
theorem mem_coneK_iff {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    q ∈ coneK ↔
      (⟨Quaternion.rotMatrix (quatOfFin4 (normalizeFin4 q)),
        Quaternion.rotMatrix_mem_specialOrthogonalGroup
          (by rw [normSq_quatOfFin4, sum_sq_normalizeFin4 hq])⟩ :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∈ safeZone := by
  set r : ℝ := Real.sqrt (∑ i : Fin 4, q i ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (sum_sq_pos_of_ne_zero hq)
  have hq_eq : q = r • normalizeFin4 q := by
    rw [normalizeFin4_def, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  have huh : MvPolynomial.eval q uhPoly = r ^ 4 * MvPolynomial.eval (normalizeFin4 q) uhPoly := by
    conv_lhs => rw [hq_eq]
    exact eval_smul_of_isHomogeneous uhPoly_isHomogeneous r (normalizeFin4 q)
  have hqh : MvPolynomial.eval q qhPoly = r ^ 8 * MvPolynomial.eval (normalizeFin4 q) qhPoly := by
    conv_lhs => rw [hq_eq]
    exact eval_smul_of_isHomogeneous qhPoly_isHomogeneous r (normalizeFin4 q)
  rw [mem_coneK_def, mem_safeZone_iff_qAlg_and_u1Sq, huh, hqh,
    eval_uhPoly_of_unit_fin4 (sum_sq_normalizeFin4 hq),
    eval_qhPoly_of_unit_fin4 (sum_sq_normalizeFin4 hq)]
  have hr4 : 0 < r ^ 4 := pow_pos hr_pos 4
  have hr8 : 0 < r ^ 8 := pow_pos hr_pos 8
  constructor
  · rintro ⟨_, hq0, hu0⟩
    refine ⟨nonneg_of_mul_nonneg_right hq0 hr8, ?_⟩
    linarith [nonneg_of_mul_nonneg_right hu0 hr4]
  · rintro ⟨hq0, hu4⟩
    exact ⟨hq, mul_nonneg hr8.le hq0, mul_nonneg hr4.le (by linarith)⟩

/-- Lemma `lem:homogQ` (c): `K` is invariant under nonzero real scaling (in particular a cone). -/
theorem coneK_smul {q : Fin 4 → ℝ} {c : ℝ} (hc : c ≠ 0) (hq : q ∈ coneK) :
    (c • q) ∈ coneK := by
  rw [mem_coneK_def] at hq ⊢
  rcases hq with ⟨hq0, hqh, huh⟩
  refine ⟨smul_ne_zero hc hq0, ?_, ?_⟩
  · rw [eval_smul_of_isHomogeneous qhPoly_isHomogeneous c q]
    exact mul_nonneg (Even.pow_nonneg (by decide) c) hqh
  · rw [eval_smul_of_isHomogeneous uhPoly_isHomogeneous c q]
    exact mul_nonneg (Even.pow_nonneg (by decide) c) huh

/-- Lemma `lem:homogQ` (c): `K` is invariant under `q ↦ -q`. -/
theorem coneK_neg {q : Fin 4 → ℝ} (hq : q ∈ coneK) : (-q) ∈ coneK := by
  have h := coneK_smul (c := (-1 : ℝ)) (by norm_num) hq
  simpa using h

/-- Lemma `lem:homogQ` (c): `safeZone = {R(q) | q ∈ K, |q|² = 1}`. -/
theorem safeZone_eq_image_coneK :
    safeZone =
      {g : Matrix.specialOrthogonalGroup (Fin 3) ℝ |
        ∃ q ∈ coneK, (∑ i : Fin 4, q i ^ 2 = 1) ∧
          Quaternion.rotMatrix (quatOfFin4 q) = g.1} := by
  ext g
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hg
    obtain ⟨q, hq1, hrot⟩ := exists_unit_fin4_rotMatrix_eq g
    have hq0 : q ≠ 0 := by
      intro h0
      simp [h0] at hq1
    have hnorm : normalizeFin4 q = q := by
      rw [normalizeFin4_def, hq1, Real.sqrt_one, inv_one, one_smul]
    refine ⟨q, ?_, hq1, hrot⟩
    rw [mem_coneK_iff hq0]
    convert hg using 1
    apply Subtype.ext
    change Quaternion.rotMatrix (quatOfFin4 (normalizeFin4 q)) = g.1
    rw [hnorm, hrot]
  · rintro ⟨q, hqK, hq1, hrot⟩
    have hq0 : q ≠ 0 := (mem_coneK_def q).mp hqK |>.1
    have hnorm : normalizeFin4 q = q := by
      rw [normalizeFin4_def, hq1, Real.sqrt_one, inv_one, one_smul]
    have hmem := (mem_coneK_iff hq0).mp hqK
    convert hmem using 1
    apply Subtype.ext
    change g.1 = Quaternion.rotMatrix (quatOfFin4 (normalizeFin4 q))
    rw [hnorm, hrot]

/-- Lemma `lem:homogQ` (d): two homogeneous polynomials in `ℝ[q₀, q₁, q₂, q₃]` of the same degree
that agree on the unit sphere `|q|² = 1` are equal. -/
theorem eq_of_isHomogeneous_of_eval_eq_on_sphere {d : ℕ}
    {p₁ p₂ : MvPolynomial (Fin 4) ℝ}
    (hp₁ : p₁.IsHomogeneous d) (hp₂ : p₂.IsHomogeneous d)
    (heq : ∀ q : Fin 4 → ℝ, (∑ i : Fin 4, q i ^ 2 = 1) →
      MvPolynomial.eval q p₁ = MvPolynomial.eval q p₂) :
    p₁ = p₂ := by
  apply MvPolynomial.funext
  intro q
  by_cases hq : q = 0
  · subst hq
    let e₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
    have he₀ : ∑ i : Fin 4, e₀ i ^ 2 = 1 := by simp [e₀, Fin.sum_univ_four]
    have h0 : (0 : Fin 4 → ℝ) = (0 : ℝ) • e₀ := by simp
    rw [h0, eval_smul_of_isHomogeneous hp₁, eval_smul_of_isHomogeneous hp₂, heq e₀ he₀]
  · set r : ℝ := Real.sqrt (∑ i : Fin 4, q i ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (sum_sq_pos_of_ne_zero hq)
    have hq_eq : q = r • normalizeFin4 q := by
      rw [normalizeFin4_def, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    rw [hq_eq, eval_smul_of_isHomogeneous hp₁, eval_smul_of_isHomogeneous hp₂,
      heq (normalizeFin4 q) (sum_sq_normalizeFin4 hq)]

/-- Lemma `lem:homogQ` (d): uniqueness of `U_h`. -/
theorem uhPoly_unique {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 4)
    (heq : ∀ q : Fin 4 → ℝ, (hq : ∑ i : Fin 4, q i ^ 2 = 1) →
      MvPolynomial.eval q p =
        u1Sq ⟨Quaternion.rotMatrix (quatOfFin4 q),
          Quaternion.rotMatrix_mem_specialOrthogonalGroup (by rw [normSq_quatOfFin4, hq])⟩ - 4) :
    p = uhPoly :=
  eq_of_isHomogeneous_of_eval_eq_on_sphere hp uhPoly_isHomogeneous fun q hq ↦
    (heq q hq).trans (eval_uhPoly_of_unit_fin4 hq).symm

/-- Lemma `lem:homogQ` (d): uniqueness of `Q_h`. -/
theorem qhPoly_unique {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 8)
    (heq : ∀ q : Fin 4 → ℝ, (hq : ∑ i : Fin 4, q i ^ 2 = 1) →
      MvPolynomial.eval q p =
        qAlg ⟨Quaternion.rotMatrix (quatOfFin4 q),
          Quaternion.rotMatrix_mem_specialOrthogonalGroup (by rw [normSq_quatOfFin4, hq])⟩) :
    p = qhPoly :=
  eq_of_isHomogeneous_of_eval_eq_on_sphere hp qhPoly_isHomogeneous fun q hq ↦
    (heq q hq).trans (eval_qhPoly_of_unit_fin4 hq).symm

/-! ### 2. Polynomial reformulation of the Delsarte–Bochner bound (`thm:polyform`) -/

/-- The degree-`8` homogenized Delsarte–Bochner polynomial `P(q)` of Theorem `thm:polyform`. -/
noncomputable def polyP {n : Fin 4 → ℕ}
    (w : ∀ l : Fin 4, Fin (n l) → ℝ)
    (T_h : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) (MvPolynomial (Fin 4) ℝ))
    (C : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) ℝ) : MvPolynomial (Fin 4) ℝ :=
  ∑ l : Fin 4, (MvPolynomial.normSq (Fin 4) ℝ) ^ (3 - l.1) *
    ∑ i : Fin (n l), ∑ j : Fin (n l), MvPolynomial.C (C l i j / w l j) * T_h l i j

theorem polyP_def {n : Fin 4 → ℕ}
    (w : ∀ l : Fin 4, Fin (n l) → ℝ)
    (T_h : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) (MvPolynomial (Fin 4) ℝ))
    (C : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) ℝ) :
    polyP w T_h C =
      ∑ l : Fin 4, (MvPolynomial.normSq (Fin 4) ℝ) ^ (3 - l.1) *
        ∑ i : Fin (n l), ∑ j : Fin (n l), MvPolynomial.C (C l i j / w l j) * T_h l i j := by
  rw [polyP]

/-- The degree-`8` certificate polynomial `G(q) = -(19/20) |q|⁸ - P(q)` of Theorem `thm:polyform`.
-/
noncomputable def polyG {n : Fin 4 → ℕ}
    (w : ∀ l : Fin 4, Fin (n l) → ℝ)
    (T_h : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) (MvPolynomial (Fin 4) ℝ))
    (C : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) ℝ) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.C (-19 / 20 : ℝ) * (MvPolynomial.normSq (Fin 4) ℝ) ^ 4 - polyP w T_h C

theorem polyG_def {n : Fin 4 → ℕ}
    (w : ∀ l : Fin 4, Fin (n l) → ℝ)
    (T_h : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) (MvPolynomial (Fin 4) ℝ))
    (C : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) ℝ) :
    polyG w T_h C =
      MvPolynomial.C (-19 / 20 : ℝ) * (MvPolynomial.normSq (Fin 4) ℝ) ^ 4 - polyP w T_h C := by
  rw [polyG]

private def concatFin4 (p q : Fin 4 → ℝ) : Fin 8 → ℝ :=
  fun k ↦ if h : k.1 < 4 then p ⟨k.1, h⟩ else q ⟨k.1 - 4, by omega⟩

private lemma eval_quatMulPolyR_concatFin4 (p q : Fin 4 → ℝ) (i : Fin 4) :
    MvPolynomial.eval (concatFin4 p q) (quatMulPolyR i) =
      fin4OfQuat (quatOfFin4 p * quatOfFin4 q) i := by
  fin_cases i <;> simp [quatMulPolyR_def, concatFin4] <;> ring

private lemma eval_aeval_eq (f : Fin 4 → MvPolynomial (Fin 8) ℝ) (x : Fin 8 → ℝ)
    (p : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p₁ k h₁ => simp [h₁]

private lemma posDef_diagonal_of_pos {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    (Matrix.diagonal w).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint w (IsSelfAdjoint.all w), fun x hx ↦ ?_⟩
  have hsum : star x ⬝ᵥ (Matrix.diagonal w *ᵥ x) = ∑ i : Fin m, w i * (x i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_trivial, sq]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  have hex : ∃ i : Fin m, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hex with ⟨i, hi⟩
  exact lt_of_lt_of_le (mul_pos (hw i) (sq_pos_of_ne_zero hi))
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg (x j))) (Finset.mem_univ i))

/-- Theorem `thm:polyform` (SO(3) bound): under `(H1)`–`(H6)`, every finite non-overlapping subset
`X ⊆ SO(3)` has cardinality at most `6`. -/
theorem polyform_ncard_le_six {n : Fin 4 → ℕ}
    {w : ∀ l : Fin 4, Fin (n l) → ℝ}
    {T_h : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) (MvPolynomial (Fin 4) ℝ)}
    {C : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    (hw : ∀ l i, 0 < w l i)
    (hHom : ∀ l i j, (T_h l i j).IsHomogeneous (2 * (l.1 + 1)))
    (hMul : ∀ l, (T_h l).map (MvPolynomial.aeval quatMulPolyR) =
      (T_h l).map (MvPolynomial.aeval (quatLeftVar ℝ)) *
        (T_h l).map (MvPolynomial.aeval (quatRightVar ℝ)))
    (hOrth : ∀ l, (T_h l)ᵀ * (Matrix.diagonal (w l)).map MvPolynomial.C * T_h l =
      (MvPolynomial.normSq (Fin 4) ℝ) ^ (2 * (l.1 + 1)) •
        (Matrix.diagonal (w l)).map MvPolynomial.C)
    (hPsd : ∀ l, (C l).PosSemidef)
    (hTrace : ∑ l : Fin 4, ∑ i : Fin (n l), C l i i / w l i ≤ 23017 / 4096)
    (hCover : ∀ q ∈ coneK, 0 ≤ MvPolynomial.eval q (polyG w T_h C))
    {X : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)}
    (hXfin : X.Finite) (hX : IsNonOverlapping X) :
    X.ncard ≤ 6 := by
  classical
  let qRep : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 4 → ℝ :=
    fun g ↦ Classical.choose (exists_unit_fin4_rotMatrix_eq g)
  have hqRep_unit : ∀ g, ∑ i : Fin 4, qRep g i ^ 2 = 1 :=
    fun g ↦ (Classical.choose_spec (exists_unit_fin4_rotMatrix_eq g)).1
  have hqRep_rot : ∀ g, Quaternion.rotMatrix (quatOfFin4 (qRep g)) = g.1 :=
    fun g ↦ (Classical.choose_spec (exists_unit_fin4_rotMatrix_eq g)).2
  let D : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) ℝ := fun l ↦ Matrix.diagonal (w l)
  let T : ∀ l : Fin 4, Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      Matrix (Fin (n l)) (Fin (n l)) ℝ :=
    fun l g ↦ (T_h l).map (MvPolynomial.eval (qRep g))
  have hT_well : ∀ l g (q : Fin 4 → ℝ), (∑ i : Fin 4, q i ^ 2 = 1) →
      Quaternion.rotMatrix (quatOfFin4 q) = g.1 →
      (T_h l).map (MvPolynomial.eval q) = T l g := by
    intro l g q hq1 hrot
    have hq_norm : Quaternion.normSq (quatOfFin4 q) = 1 := by rw [normSq_quatOfFin4, hq1]
    have hg_norm : Quaternion.normSq (quatOfFin4 (qRep g)) = 1 := by
      rw [normSq_quatOfFin4, hqRep_unit g]
    have heq_rot : Quaternion.rotMatrix (quatOfFin4 q) =
        Quaternion.rotMatrix (quatOfFin4 (qRep g)) := hrot.trans (hqRep_rot g).symm
    rcases (rotMatrix_eq_iff hq_norm hg_norm).mp heq_rot with heq | hneg
    · have hqeq : q = qRep g := by
        rw [← fin4OfQuat_quatOfFin4 q, ← fin4OfQuat_quatOfFin4 (qRep g), heq]
      rw [hqeq]
    · have hqneg : q = (-1 : ℝ) • qRep g := by
        ext i
        have hi := congrArg (fun x ↦ fin4OfQuat x i) hneg
        fin_cases i <;> simpa using hi
      refine Matrix.ext fun i j ↦ ?_
      simp only [T, Matrix.map_apply, hqneg]
      rw [eval_smul_of_isHomogeneous (hHom l i j) (-1) (qRep g)]
      have heven : (-1 : ℝ) ^ (2 * (l.1 + 1)) = 1 := by rw [pow_mul]; norm_num
      rw [heven, one_mul]
  have hD : ∀ l, (D l).PosDef := fun l ↦ posDef_diagonal_of_pos (hw l)
  have hT_mul : ∀ l g₁ g₂, T l (g₁ * g₂) = T l g₁ * T l g₂ := by
    intro l g₁ g₂
    let p := qRep g₁
    let q := qRep g₂
    let pq : Fin 4 → ℝ := fin4OfQuat (quatOfFin4 p * quatOfFin4 q)
    have hpq_unit : ∑ i : Fin 4, pq i ^ 2 = 1 := by
      rw [sum_sq_fin4OfQuat, map_mul, normSq_quatOfFin4, normSq_quatOfFin4,
        hqRep_unit g₁, hqRep_unit g₂, mul_one]
    have hpq_rot : Quaternion.rotMatrix (quatOfFin4 pq) = (g₁ * g₂).1 := by
      rw [quatOfFin4_fin4OfQuat, Quaternion.rotMatrix_mul, hqRep_rot g₁, hqRep_rot g₂]
      rfl
    rw [← hT_well l (g₁ * g₂) pq hpq_unit hpq_rot]
    refine Matrix.ext fun i j ↦ ?_
    have hmul_ij := congrArg (MvPolynomial.eval (concatFin4 p q))
      (congrFun (congrFun (hMul l) i) j)
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, eval_aeval_eq] at hmul_ij
    have hleft : (fun k : Fin 4 ↦ MvPolynomial.eval (concatFin4 p q) (quatLeftVar ℝ k)) = p := by
      ext k; simp [concatFin4, k.2]
    have hright : (fun k : Fin 4 ↦ MvPolynomial.eval (concatFin4 p q) (quatRightVar ℝ k)) = q := by
      ext k
      have hk : ¬ (k.1 + 4 < 4) := by omega
      simp [concatFin4, hk]
    have hprod : (fun k : Fin 4 ↦ MvPolynomial.eval (concatFin4 p q) (quatMulPolyR k)) = pq := by
      ext k; exact eval_quatMulPolyR_concatFin4 p q k
    rw [hprod, hleft, hright] at hmul_ij
    simpa [T, p, q, Matrix.map_apply, Matrix.mul_apply] using hmul_ij
  have hT_orth : ∀ l g, (T l g)ᵀ * D l * T l g = D l := by
    intro l g
    refine Matrix.ext fun i j ↦ ?_
    have horth_ij := congrArg (MvPolynomial.eval (qRep g))
      (congrFun (congrFun (hOrth l) i) j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_normSq, hqRep_unit g, one_pow, one_mul] at horth_ij
    simpa [T, D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] using horth_ij
  have hP_eq : ∀ g, MvPolynomial.eval (qRep g) (polyP w T_h C) = dbSum D T C g := by
    intro g
    rw [polyP_def, dbSum_def]
    simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_normSq,
      hqRep_unit g, one_pow, one_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [trace_diagonal_inv_mul_eq (fun i ↦ (hw l i).ne') (hPsd l).isHermitian]
    rfl
  have hSup_le : dbSup D T C ≤ -19 / 20 := by
    apply dbSup_le
    intro g hg
    have hq0 : qRep g ≠ 0 := by
      intro h0; have := hqRep_unit g; simp [h0] at this
    have hnorm : normalizeFin4 (qRep g) = qRep g := by
      rw [normalizeFin4_def, hqRep_unit g, Real.sqrt_one, inv_one, one_smul]
    have hqK : qRep g ∈ coneK := by
      rw [mem_coneK_iff hq0]
      convert hg using 1
      apply Subtype.ext
      change Quaternion.rotMatrix (quatOfFin4 (normalizeFin4 (qRep g))) = g.1
      rw [hnorm, hqRep_rot g]
    have hG := hCover (qRep g) hqK
    rw [polyG_def, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_normSq,
      hqRep_unit g, one_pow, mul_one, hP_eq g] at hG
    linarith
  have hbound := card_le_dbBound hD hT_mul hT_orth hPsd hSup_le (by norm_num) hXfin hX
  have htr_eq : ∑ l : Fin 4, ((D l)⁻¹ * C l).trace =
      ∑ l : Fin 4, ∑ i : Fin (n l), C l i i / w l i := by
    refine Finset.sum_congr rfl fun l _ ↦
      trace_diagonal_inv_mul_one_eq fun i ↦ (hw l i).ne'
  rw [htr_eq] at hbound
  have hdiv_lt : (∑ l : Fin 4, ∑ i : Fin (n l), C l i i / w l i) / -(-19 / 20 : ℝ) < 6 := by
    have h1 : (∑ l : Fin 4, ∑ i : Fin (n l), C l i i / w l i) / (19 / 20 : ℝ) ≤
        (23017 / 4096 : ℝ) / (19 / 20 : ℝ) :=
      div_le_div_of_nonneg_right hTrace (by norm_num)
    linarith
  have hfloor_lt : Nat.floor
      ((∑ l : Fin 4, ∑ i : Fin (n l), C l i i / w l i) / -(-19 / 20 : ℝ)) < 6 := by
    rw [Nat.floor_lt']
    · exact_mod_cast hdiv_lt
    · norm_num
  omega

/-- Theorem `thm:polyform` (cylinders bound): under `(H1)`–`(H6)`, at most `6` pairwise
non-overlapping infinite unit cylinders can touch the unit ball. -/
theorem polyform_cylinders_ncard_le_six {n : Fin 4 → ℕ}
    {w : ∀ l : Fin 4, Fin (n l) → ℝ}
    {T_h : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) (MvPolynomial (Fin 4) ℝ)}
    {C : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    (hw : ∀ l i, 0 < w l i)
    (hHom : ∀ l i j, (T_h l i j).IsHomogeneous (2 * (l.1 + 1)))
    (hMul : ∀ l, (T_h l).map (MvPolynomial.aeval quatMulPolyR) =
      (T_h l).map (MvPolynomial.aeval (quatLeftVar ℝ)) *
        (T_h l).map (MvPolynomial.aeval (quatRightVar ℝ)))
    (hOrth : ∀ l, (T_h l)ᵀ * (Matrix.diagonal (w l)).map MvPolynomial.C * T_h l =
      (MvPolynomial.normSq (Fin 4) ℝ) ^ (2 * (l.1 + 1)) •
        (Matrix.diagonal (w l)).map MvPolynomial.C)
    (hPsd : ∀ l, (C l).PosSemidef)
    (hTrace : ∑ l : Fin 4, ∑ i : Fin (n l), C l i i / w l i ≤ 23017 / 4096)
    (hCover : ∀ q ∈ coneK, 0 ≤ MvPolynomial.eval q (polyG w T_h C))
    {S : Set (Set (EuclideanSpace ℝ (Fin 3)))}
    (hSfin : S.Finite)
    (hCyl : ∀ c ∈ S, IsUnitCylinder c)
    (hTouch : ∀ c ∈ S, TouchesUnitBall c)
    (hDisj : S.Pairwise fun c₁ c₂ ↦ Disjoint (interior c₁) (interior c₂)) :
    S.ncard ≤ 6 := by
  obtain ⟨X, hX, f, hbij⟩ := nonOverlapping_of_touching_cylinders S hCyl hTouch hDisj
  have : Finite S := hSfin.to_subtype
  have hXfin : X.Finite := Set.finite_coe_iff.mp (Finite.of_equiv S (Equiv.ofBijective f hbij))
  have hcard : S.ncard = X.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_congr (Equiv.ofBijective f hbij)]
  rw [hcard]
  exact polyform_ncard_le_six hw hHom hMul hOrth hPsd hTrace hCover hXfin hX

/-- Combined statement of Theorem `thm:polyform`: under `(H1)`–`(H6)`, both `X.ncard ≤ 6` for
finite non-overlapping `X ⊆ SO(3)` and `S.ncard ≤ 6` for finite touching non-overlapping families
of unit cylinders. -/
theorem polyform_bound {n : Fin 4 → ℕ}
    {w : ∀ l : Fin 4, Fin (n l) → ℝ}
    {T_h : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) (MvPolynomial (Fin 4) ℝ)}
    {C : ∀ l : Fin 4, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    (hw : ∀ l i, 0 < w l i)
    (hHom : ∀ l i j, (T_h l i j).IsHomogeneous (2 * (l.1 + 1)))
    (hMul : ∀ l, (T_h l).map (MvPolynomial.aeval quatMulPolyR) =
      (T_h l).map (MvPolynomial.aeval (quatLeftVar ℝ)) *
        (T_h l).map (MvPolynomial.aeval (quatRightVar ℝ)))
    (hOrth : ∀ l, (T_h l)ᵀ * (Matrix.diagonal (w l)).map MvPolynomial.C * T_h l =
      (MvPolynomial.normSq (Fin 4) ℝ) ^ (2 * (l.1 + 1)) •
        (Matrix.diagonal (w l)).map MvPolynomial.C)
    (hPsd : ∀ l, (C l).PosSemidef)
    (hTrace : ∑ l : Fin 4, ∑ i : Fin (n l), C l i i / w l i ≤ 23017 / 4096)
    (hCover : ∀ q ∈ coneK, 0 ≤ MvPolynomial.eval q (polyG w T_h C)) :
    (∀ X : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      X.Finite → IsNonOverlapping X → X.ncard ≤ 6) ∧
    (∀ S : Set (Set (EuclideanSpace ℝ (Fin 3))),
      S.Finite → (∀ c ∈ S, IsUnitCylinder c) → (∀ c ∈ S, TouchesUnitBall c) →
      (S.Pairwise fun c₁ c₂ ↦ Disjoint (interior c₁) (interior c₂)) → S.ncard ≤ 6) :=
  ⟨fun _ hfin hX ↦ polyform_ncard_le_six hw hHom hMul hOrth hPsd hTrace hCover hfin hX,
   fun _ hfin hCyl hTouch hDisj ↦
     polyform_cylinders_ncard_le_six hw hHom hMul hOrth hPsd hTrace hCover hfin hCyl hTouch hDisj⟩

end Papers.arxiv_2607_24691
