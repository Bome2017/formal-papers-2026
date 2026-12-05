module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronan Egan, Pádraig Ó Catháin, "On complete
   morphisms of Butson Hadamard matrices", arXiv:2610.28394v1, https://arxiv.org/abs/2610.28394.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Monomial
public import Papers.arxiv_2610_28394.Defs
public import Papers.arxiv_2610_28394.ButsonMorphisms

/-!
# Explicit Complete Morphisms $\mathrm{BH}(n, 7) \to \mathrm{BH}(6n, 6)$

This module formalizes the explicit $6 \times 6$ matrices $U_1$, $U_2$, and $Z$ over
$\mathbb{Q}(\zeta_6)$, proves that $(U_1, Z)$ and $(U_2, Z)$ are distinct non-monomial
$(7, 6)$-amiable pairs, and deduces the existence of complete morphisms
$\mathrm{BH}(n, 7) \to \mathrm{BH}(6n, 6)$ from Ronan Egan and Pádraig Ó Catháin,
*On complete morphisms of Butson Hadamard matrices* (`arXiv:2610.28394v1`). It also constructs the
concrete $42 \times 42$ sixth-root Butson Hadamard matrix obtained by applying the first morphism
to the $7 \times 7$ Fourier matrix $F_7 \in \mathrm{BH}(7, 7)$.

## Main declarations

- `coe_zetaRoot_six_sq`, `eganOCathainZExp`, `eganOCathainZ`, `eganOCathainZ_apply`,
  `eganOCathainZ_apply_zetaRoot_three`
- `eganOCathainTwoU1`, `eganOCathainU1`, `two_smul_eganOCathainU1`, `eganOCathainThreeU2`,
  `eganOCathainU2`, `three_smul_eganOCathainU2`
- `eganOCathainU1_mem_unitaryGroup`, `eganOCathainU2_mem_unitaryGroup`,
  `aeval_cyclotomic_eganOCathainU1`, `aeval_cyclotomic_eganOCathainU2`
- `isButsonHadamard_eganOCathainZ_three`, `isButsonHadamard_eganOCathainZ`,
  `isButsonHadamard_pow_eganOCathainU1_mul_Z`, `isButsonHadamard_pow_eganOCathainU2_mul_Z`
- `isFlatPair_eganOCathain1`, `isFlatPair_eganOCathain2`, `isAmiablePair_eganOCathain1`,
  `isAmiablePair_eganOCathain2`, `eganOCathainAmiablePair1`, `eganOCathainAmiablePair2`
- `not_isGeneralizedPermutation_eganOCathainU1`, `not_isGeneralizedPermutation_eganOCathainU2`,
  `eganOCathainU1_ne_eganOCathainU2`
- `eganOCathainCompleteMorphism1`, `eganOCathainCompleteMorphism2`,
  `eganOCathainCompleteMorphism1_ne_eganOCathainCompleteMorphism2`
- `nonempty_completeMorphism_seven_six`, `exists_completeMorphism_seven_six`,
  `eganOCathainFortyTwoButson`, `isButsonHadamard_eganOCathainFortyTwoButson`

## Source correspondence

- `OCathainEganCompleteMorphisms.tex` (`arXiv:2610.28394v1`):
  - Section 3 (`\label{sec:morphisms}`), lines 176–207: `eganOCathainZExp`, `eganOCathainZ`,
    `eganOCathainTwoU1`, `eganOCathainU1`, `eganOCathainThreeU2`, `eganOCathainU2`,
    `eganOCathainU1_mem_unitaryGroup`, `eganOCathainU2_mem_unitaryGroup`,
    `aeval_cyclotomic_eganOCathainU1`, `aeval_cyclotomic_eganOCathainU2`,
    `isButsonHadamard_eganOCathainZ_three`, `isButsonHadamard_eganOCathainZ`,
    `isButsonHadamard_pow_eganOCathainU1_mul_Z`, `isButsonHadamard_pow_eganOCathainU2_mul_Z`,
    `isFlatPair_eganOCathain1`, `isFlatPair_eganOCathain2`, `isAmiablePair_eganOCathain1`,
    `isAmiablePair_eganOCathain2`, `eganOCathainAmiablePair1`, `eganOCathainAmiablePair2`,
    `not_isGeneralizedPermutation_eganOCathainU1`, `not_isGeneralizedPermutation_eganOCathainU2`,
    `eganOCathainU1_ne_eganOCathainU2`, `eganOCathainCompleteMorphism1`,
    `eganOCathainCompleteMorphism2`,
    `eganOCathainCompleteMorphism1_ne_eganOCathainCompleteMorphism2`.
  - Theorem 3.1 (`\label{thm:main}`): `nonempty_completeMorphism_seven_six`,
    `exists_completeMorphism_seven_six`, `eganOCathainFortyTwoButson`,
    `isButsonHadamard_eganOCathainFortyTwoButson`.
-/

public section

namespace Papers.arxiv_2610_28394

open Matrix
open scoped Polynomial

/-- Squaring the canonical primitive sixth root of unity $\zeta_6 = \exp(2\pi i / 6)$ gives the
canonical primitive third root of unity $\zeta_3 = \exp(2\pi i / 3)$. -/
theorem coe_zetaRoot_six_sq :
    (((zetaRoot 6 (by decide) : ℂˣ) : ℂ)) ^ 2 = (((zetaRoot 3 (by decide) : ℂˣ) : ℂ)) := by
  rw [coe_zetaRoot, coe_zetaRoot, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

section ExplicitMatrices

/-- Exponent table $(z_{ij})_{0 \le i, j < 6}$ with entries in $\{0, 1, 2\}$ defining the base
Butson Hadamard matrix $Z = (\zeta_3^{z_{ij}})$ of the $(7, 6)$-amiable pairs at block size $6$. -/
def eganOCathainZExp (i j : Fin 6) : ℕ :=
  match i.val with
  | 0 => ![0, 0, 0, 0, 0, 0] j | 1 => ![0, 0, 1, 1, 2, 2] j | 2 => ![0, 1, 0, 2, 1, 2] j
  | 3 => ![0, 2, 1, 2, 0, 1] j | 4 => ![0, 2, 2, 1, 1, 0] j | _ => ![0, 1, 2, 0, 2, 1] j

lemma eganOCathainZExp_def (i j : Fin 6) :
    eganOCathainZExp i j = match i.val with
      | 0 => ![0, 0, 0, 0, 0, 0] j | 1 => ![0, 0, 1, 1, 2, 2] j | 2 => ![0, 1, 0, 2, 1, 2] j
      | 3 => ![0, 2, 1, 2, 0, 1] j | 4 => ![0, 2, 2, 1, 1, 0] j | _ => ![0, 1, 2, 0, 2, 1] j :=
  (rfl)

/-- The $6 \times 6$ base matrix $Z = (\zeta_6^{2 z_{ij}}) = (\zeta_3^{z_{ij}})$ shared by both
explicit $(7, 6)$-amiable pairs of Egan and Ó Catháin. -/
noncomputable def eganOCathainZ : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j ↦ (((zetaRoot 6 (by decide) : ℂˣ) : ℂ)) ^ (2 * eganOCathainZExp i j)

lemma eganOCathainZ_def :
    eganOCathainZ = Matrix.of fun i j ↦
      (((zetaRoot 6 (by decide) : ℂˣ) : ℂ)) ^ (2 * eganOCathainZExp i j) := (rfl)

@[simp, grind =]
theorem eganOCathainZ_apply (i j : Fin 6) :
    eganOCathainZ i j = (((zetaRoot 6 (by decide) : ℂˣ) : ℂ)) ^ (2 * eganOCathainZExp i j) := (rfl)

/-- Entrywise expression of `eganOCathainZ` as powers $\zeta_3^{z_{ij}}$ of the primitive third root
of unity. -/
theorem eganOCathainZ_apply_zetaRoot_three (i j : Fin 6) :
    eganOCathainZ i j = (((zetaRoot 3 (by decide) : ℂˣ) : ℂ)) ^ eganOCathainZExp i j := by
  rw [eganOCathainZ_apply, pow_mul, coe_zetaRoot_six_sq]

/-- The unscaled $6 \times 6$ matrix $2 U_1$ over $\mathbb{Z}[\zeta_6]$ from the first
$(7, 6)$-amiable pair of Egan and Ó Catháin. -/
noncomputable def eganOCathainTwoU1 : Matrix (Fin 6) (Fin 6) ℂ :=
  let ζ : ℂ := (((zetaRoot 6 (by decide) : ℂˣ) : ℂ))
  Matrix.of fun i j ↦ match i.val with
    | 0 => ![0, 0, 0, 0, 0, 2] j | 1 => ![1, ζ ^ 2, 1, ζ ^ 5, 0, 0] j
    | 2 => ![0, 1, ζ ^ 2, ζ ^ 5, 1, 0] j | 3 => ![ζ ^ 3, ζ ^ 3, 0, ζ ^ 4, ζ, 0] j
    | 4 => ![ζ ^ 4, ζ ^ 2, ζ ^ 2, 0, ζ ^ 4, 0] j | _ => ![ζ ^ 4, 0, 1, ζ, 1, 0] j

lemma eganOCathainTwoU1_def :
    eganOCathainTwoU1 =
      let ζ : ℂ := (((zetaRoot 6 (by decide) : ℂˣ) : ℂ))
      Matrix.of fun i j ↦ match i.val with
        | 0 => ![0, 0, 0, 0, 0, 2] j | 1 => ![1, ζ ^ 2, 1, ζ ^ 5, 0, 0] j
        | 2 => ![0, 1, ζ ^ 2, ζ ^ 5, 1, 0] j | 3 => ![ζ ^ 3, ζ ^ 3, 0, ζ ^ 4, ζ, 0] j
        | 4 => ![ζ ^ 4, ζ ^ 2, ζ ^ 2, 0, ζ ^ 4, 0] j | _ => ![ζ ^ 4, 0, 1, ζ, 1, 0] j := (rfl)

@[simp, grind =]
theorem eganOCathainTwoU1_apply (i j : Fin 6) :
    eganOCathainTwoU1 i j =
      let ζ : ℂ := (((zetaRoot 6 (by decide) : ℂˣ) : ℂ))
      match i.val with
      | 0 => ![0, 0, 0, 0, 0, 2] j | 1 => ![1, ζ ^ 2, 1, ζ ^ 5, 0, 0] j
      | 2 => ![0, 1, ζ ^ 2, ζ ^ 5, 1, 0] j | 3 => ![ζ ^ 3, ζ ^ 3, 0, ζ ^ 4, ζ, 0] j
      | 4 => ![ζ ^ 4, ζ ^ 2, ζ ^ 2, 0, ζ ^ 4, 0] j | _ => ![ζ ^ 4, 0, 1, ζ, 1, 0] j := (rfl)

/-- The $6 \times 6$ unitary matrix $U_1 = \frac{1}{2}(2 U_1)$ from the first $(7, 6)$-amiable pair
of Egan and Ó Catháin. -/
noncomputable def eganOCathainU1 : Matrix (Fin 6) (Fin 6) ℂ :=
  (2⁻¹ : ℂ) • eganOCathainTwoU1

lemma eganOCathainU1_def : eganOCathainU1 = (2⁻¹ : ℂ) • eganOCathainTwoU1 := (rfl)

@[simp, grind =]
theorem eganOCathainU1_apply (i j : Fin 6) :
    eganOCathainU1 i j = (2⁻¹ : ℂ) * eganOCathainTwoU1 i j := (rfl)

@[simp]
theorem two_smul_eganOCathainU1 : (2 : ℂ) • eganOCathainU1 = eganOCathainTwoU1 := by
  rw [eganOCathainU1_def, smul_smul]; norm_num

/-- The unscaled $6 \times 6$ matrix $3 U_2$ over $\mathbb{Z}[\zeta_6]$ from the second
$(7, 6)$-amiable pair of Egan and Ó Catháin. -/
noncomputable def eganOCathainThreeU2 : Matrix (Fin 6) (Fin 6) ℂ :=
  let ζ : ℂ := (((zetaRoot 6 (by decide) : ℂˣ) : ℂ))
  Matrix.of fun i j ↦ match i.val with
    | 0 => ![1, 1, 1, ζ ^ 4, 2 * ζ, ζ ^ 4] j | 1 => ![ζ ^ 2, ζ ^ 2, 2 * ζ ^ 5, 1, 1, 1] j
    | 2 => ![ζ ^ 2, ζ ^ 2, ζ ^ 2, 2 * ζ ^ 3, 1, 1] j
    | 3 => ![1, 2 * ζ ^ 3, 1, ζ ^ 4, ζ ^ 4, ζ ^ 4] j
    | 4 => ![2 * ζ ^ 3, 1, 1, ζ ^ 4, ζ ^ 4, ζ ^ 4] j
    | _ => ![ζ ^ 2, ζ ^ 2, ζ ^ 2, 1, 1, 2 * ζ ^ 3] j

lemma eganOCathainThreeU2_def :
    eganOCathainThreeU2 =
      let ζ : ℂ := (((zetaRoot 6 (by decide) : ℂˣ) : ℂ))
      Matrix.of fun i j ↦ match i.val with
        | 0 => ![1, 1, 1, ζ ^ 4, 2 * ζ, ζ ^ 4] j | 1 => ![ζ ^ 2, ζ ^ 2, 2 * ζ ^ 5, 1, 1, 1] j
        | 2 => ![ζ ^ 2, ζ ^ 2, ζ ^ 2, 2 * ζ ^ 3, 1, 1] j
        | 3 => ![1, 2 * ζ ^ 3, 1, ζ ^ 4, ζ ^ 4, ζ ^ 4] j
        | 4 => ![2 * ζ ^ 3, 1, 1, ζ ^ 4, ζ ^ 4, ζ ^ 4] j
        | _ => ![ζ ^ 2, ζ ^ 2, ζ ^ 2, 1, 1, 2 * ζ ^ 3] j := (rfl)

@[simp, grind =]
theorem eganOCathainThreeU2_apply (i j : Fin 6) :
    eganOCathainThreeU2 i j =
      let ζ : ℂ := (((zetaRoot 6 (by decide) : ℂˣ) : ℂ))
      match i.val with
      | 0 => ![1, 1, 1, ζ ^ 4, 2 * ζ, ζ ^ 4] j | 1 => ![ζ ^ 2, ζ ^ 2, 2 * ζ ^ 5, 1, 1, 1] j
      | 2 => ![ζ ^ 2, ζ ^ 2, ζ ^ 2, 2 * ζ ^ 3, 1, 1] j
      | 3 => ![1, 2 * ζ ^ 3, 1, ζ ^ 4, ζ ^ 4, ζ ^ 4] j
      | 4 => ![2 * ζ ^ 3, 1, 1, ζ ^ 4, ζ ^ 4, ζ ^ 4] j
      | _ => ![ζ ^ 2, ζ ^ 2, ζ ^ 2, 1, 1, 2 * ζ ^ 3] j := (rfl)

/-- The $6 \times 6$ unitary matrix $U_2 = \frac{1}{3}(3 U_2)$ from the second $(7, 6)$-amiable pair
of Egan and Ó Catháin. -/
noncomputable def eganOCathainU2 : Matrix (Fin 6) (Fin 6) ℂ :=
  (3⁻¹ : ℂ) • eganOCathainThreeU2

lemma eganOCathainU2_def : eganOCathainU2 = (3⁻¹ : ℂ) • eganOCathainThreeU2 := (rfl)

@[simp, grind =]
theorem eganOCathainU2_apply (i j : Fin 6) :
    eganOCathainU2 i j = (3⁻¹ : ℂ) * eganOCathainThreeU2 i j := (rfl)

@[simp]
theorem three_smul_eganOCathainU2 : (3 : ℂ) • eganOCathainU2 = eganOCathainThreeU2 := by
  rw [eganOCathainU2_def, smul_smul]; norm_num

end ExplicitMatrices

/-! ### Computable arithmetic in $\mathbb{Z}[\zeta_6]$ and flat-orbit verification -/

section EisensteinVerification

@[ext]
private structure EisensteinPair where
  re : ℤ
  im : ℤ
  deriving DecidableEq

private instance : Zero EisensteinPair := ⟨⟨0, 0⟩⟩
private instance : One EisensteinPair := ⟨⟨1, 0⟩⟩
private instance : Add EisensteinPair := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg EisensteinPair := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
private instance : Sub EisensteinPair := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul EisensteinPair :=
  ⟨fun x y ↦ ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩
private instance : SMul ℕ EisensteinPair := ⟨fun n x ↦ ⟨n * x.re, n * x.im⟩⟩
private instance : SMul ℤ EisensteinPair := ⟨fun z x ↦ ⟨z * x.re, z * x.im⟩⟩
private instance : NatCast EisensteinPair := ⟨fun n ↦ ⟨n, 0⟩⟩
private instance : IntCast EisensteinPair := ⟨fun z ↦ ⟨z, 0⟩⟩

private instance : CommRing EisensteinPair := by
  have hzero : (0 : EisensteinPair) = ⟨0, 0⟩ := rfl
  have hone : (1 : EisensteinPair) = ⟨1, 0⟩ := rfl
  have hadd : ∀ x y : EisensteinPair, x + y = ⟨x.re + y.re, x.im + y.im⟩ := fun _ _ ↦ rfl
  have hneg : ∀ x : EisensteinPair, -x = ⟨-x.re, -x.im⟩ := fun _ ↦ rfl
  have hsub : ∀ x y : EisensteinPair, x - y = ⟨x.re - y.re, x.im - y.im⟩ := fun _ _ ↦ rfl
  have hmul : ∀ x y : EisensteinPair, x * y =
      ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩ := fun _ _ ↦ rfl
  have hnsmul : ∀ (n : ℕ) (x : EisensteinPair), n • x = ⟨n * x.re, n * x.im⟩ := fun _ _ ↦ rfl
  have hzsmul : ∀ (z : ℤ) (x : EisensteinPair), z • x = ⟨z * x.re, z * x.im⟩ := fun _ _ ↦ rfl
  have hnat : ∀ n : ℕ, (n : EisensteinPair) = ⟨n, 0⟩ := fun _ ↦ rfl
  have hint : ∀ z : ℤ, (z : EisensteinPair) = ⟨z, 0⟩ := fun _ ↦ rfl
  refine
    { nsmul := (· • ·), zsmul := (· • ·),
      add_assoc := ?_, zero_add := ?_, add_zero := ?_, add_comm := ?_,
      left_distrib := ?_, right_distrib := ?_, zero_mul := ?_, mul_zero := ?_,
      mul_assoc := ?_, one_mul := ?_, mul_one := ?_, mul_comm := ?_,
      sub_eq_add_neg := ?_, neg_add_cancel := ?_,
      nsmul_zero := ?_, nsmul_succ := ?_, zsmul_zero' := ?_, zsmul_succ' := ?_,
      zsmul_neg' := ?_, natCast_zero := rfl, natCast_succ := ?_,
      intCast_ofNat := fun _ ↦ rfl, intCast_negSucc := ?_ }
  all_goals
    intros
    simp only [hzero, hone, hadd, hneg, hsub, hmul, hnsmul, hzsmul, hnat, hint, Int.negSucc_eq]
    ext <;> push_cast <;> ring

private def EisensteinPair.conj (x : EisensteinPair) : EisensteinPair := ⟨x.re + x.im, -x.im⟩

private instance : StarRing EisensteinPair where
  star := EisensteinPair.conj
  star_involutive _ := by ext <;> dsimp [EisensteinPair.conj] <;> ring
  star_mul _ _ := by
    have hmul : ∀ a b : EisensteinPair, a * b =
        ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re + a.im * b.im⟩ := fun _ _ ↦ rfl
    simp only [hmul]; ext <;> dsimp [EisensteinPair.conj] <;> ring
  star_add _ _ := by
    have hadd : ∀ a b : EisensteinPair, a + b = ⟨a.re + b.re, a.im + b.im⟩ := fun _ _ ↦ rfl
    simp only [hadd]; ext <;> dsimp [EisensteinPair.conj] <;> ring

private noncomputable abbrev zetaSix : ℂ := (((zetaRoot 6 (by decide) : ℂˣ) : ℂ))

private lemma zetaSix_sq : zetaSix ^ 2 = zetaSix - 1 := by
  have hz : IsPrimitiveRoot zetaSix 6 := isPrimitiveRoot_zetaRoot 6 (by decide)
  have h3_ne : zetaSix ^ 3 ≠ 1 := fun h ↦ absurd (hz.dvd_of_pow_eq_one 3 h) (by decide)
  have h2_ne : zetaSix ^ 2 ≠ 1 := fun h ↦ absurd (hz.dvd_of_pow_eq_one 2 h) (by decide)
  have hfac6 : (zetaSix ^ 3 - 1) * ((zetaSix + 1) * (zetaSix ^ 2 - zetaSix + 1)) = 0 := by
    linear_combination hz.pow_eq_one
  have h1_ne : zetaSix + 1 ≠ 0 := fun h ↦ h2_ne (by linear_combination (zetaSix - 1) * h)
  have hquad : zetaSix ^ 2 - zetaSix + 1 = 0 :=
    ((mul_eq_zero.mp ((mul_eq_zero.mp hfac6).resolve_left
      (sub_ne_zero.mpr h3_ne))).resolve_left h1_ne)
  linear_combination hquad

private lemma star_zetaSix : star zetaSix = 1 - zetaSix := by
  have hz : IsPrimitiveRoot zetaSix 6 := isPrimitiveRoot_zetaRoot 6 (by decide)
  have hnorm : ‖zetaSix‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)
  have hconj : zetaSix * star zetaSix = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  have hinv : zetaSix * (1 - zetaSix) = 1 := by linear_combination -zetaSix_sq
  exact mul_left_cancel₀ (hz.ne_zero (by decide)) (hconj.trans hinv.symm)

private noncomputable def toComplex : EisensteinPair →+* ℂ where
  toFun x := (x.re : ℂ) + (x.im : ℂ) * zetaSix
  map_one' := by change ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * zetaSix = 1; simp
  map_mul' x y := by
    change ((x.re * y.re - x.im * y.im : ℤ) : ℂ) +
      ((x.re * y.im + x.im * y.re + x.im * y.im : ℤ) : ℂ) * zetaSix = _
    push_cast; linear_combination (x.im : ℂ) * (y.im : ℂ) * zetaSix_sq.symm
  map_zero' := by change ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * zetaSix = 0; simp
  map_add' x y := by
    change ((x.re + y.re : ℤ) : ℂ) + ((x.im + y.im : ℤ) : ℂ) * zetaSix = _
    push_cast; ring

private lemma toComplex_conj (x : EisensteinPair) :
    toComplex (EisensteinPair.conj x) = star (toComplex x) := by
  change ((x.re + x.im : ℤ) : ℂ) + ((-x.im : ℤ) : ℂ) * zetaSix =
    star ((x.re : ℂ) + (x.im : ℂ) * zetaSix)
  simp only [star_add, star_mul', star_intCast, star_zetaSix]; push_cast; ring

private lemma map_toComplex_conjTranspose (M : Matrix (Fin 6) (Fin 6) EisensteinPair) :
    Mᴴ.map toComplex = (M.map toComplex)ᴴ := Matrix.ext fun i j ↦ toComplex_conj (M j i)

private lemma map_toComplex_nsmul (c : ℕ) (M : Matrix (Fin 6) (Fin 6) EisensteinPair) :
    (c • M).map toComplex = (c : ℂ) • M.map toComplex := Matrix.ext fun i j ↦ by
  change toComplex (c • M i j) = (c : ℂ) * toComplex (M i j); simp [nsmul_eq_mul]

private lemma map_toComplex_one :
    (1 : Matrix (Fin 6) (Fin 6) EisensteinPair).map toComplex = 1 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h, Matrix.one_apply]

private def zetaSixInt : EisensteinPair := ⟨0, 1⟩

private lemma toComplex_zetaSixInt : toComplex zetaSixInt = zetaSix := by
  change ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * zetaSix = zetaSix; simp

private lemma zetaSixInt_pow_six : zetaSixInt ^ 6 = 1 := by decide

private def ZInt : Matrix (Fin 6) (Fin 6) EisensteinPair :=
  Matrix.of fun i j ↦ zetaSixInt ^ (2 * eganOCathainZExp i j)

private def twoU1Int : Matrix (Fin 6) (Fin 6) EisensteinPair :=
  let ζ := zetaSixInt
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 0     | 0, 1 => 0     | 0, 2 => 0     | 0, 3 => 0     | 0, 4 => 0     | 0, 5 => 2
    | 1, 0 => 1     | 1, 1 => ζ ^ 2 | 1, 2 => 1     | 1, 3 => ζ ^ 5 | 1, 4 => 0     | 1, 5 => 0
    | 2, 0 => 0     | 2, 1 => 1     | 2, 2 => ζ ^ 2 | 2, 3 => ζ ^ 5 | 2, 4 => 1     | 2, 5 => 0
    | 3, 0 => ζ ^ 3 | 3, 1 => ζ ^ 3 | 3, 2 => 0     | 3, 3 => ζ ^ 4 | 3, 4 => ζ     | 3, 5 => 0
    | 4, 0 => ζ ^ 4 | 4, 1 => ζ ^ 2 | 4, 2 => ζ ^ 2 | 4, 3 => 0     | 4, 4 => ζ ^ 4 | 4, 5 => 0
    | 5, 0 => ζ ^ 4 | 5, 1 => 0     | 5, 2 => 1     | 5, 3 => ζ     | 5, 4 => 1     | 5, 5 => 0
    | _, _ => 0

private def threeU2Int : Matrix (Fin 6) (Fin 6) EisensteinPair :=
  let ζ := zetaSixInt
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => ζ ^ 4 | 0, 4 => 2 * ζ | 0, 5 => ζ ^ 4
    | 1, 0 => ζ ^ 2 | 1, 1 => ζ ^ 2 | 1, 2 => 2 * ζ ^ 5 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 1
    | 2, 0 => ζ ^ 2 | 2, 1 => ζ ^ 2 | 2, 2 => ζ ^ 2 | 2, 3 => 2 * ζ ^ 3 | 2, 4 => 1 | 2, 5 => 1
    | 3, 0 => 1 | 3, 1 => 2 * ζ ^ 3 | 3, 2 => 1 | 3, 3 => ζ ^ 4 | 3, 4 => ζ ^ 4 | 3, 5 => ζ ^ 4
    | 4, 0 => 2 * ζ ^ 3 | 4, 1 => 1 | 4, 2 => 1 | 4, 3 => ζ ^ 4 | 4, 4 => ζ ^ 4 | 4, 5 => ζ ^ 4
    | 5, 0 => ζ ^ 2 | 5, 1 => ζ ^ 2 | 5, 2 => ζ ^ 2 | 5, 3 => 1 | 5, 4 => 1 | 5, 5 => 2 * ζ ^ 3
    | _, _ => 0

private lemma map_ZInt : ZInt.map toComplex = eganOCathainZ :=
  Matrix.ext fun i j ↦ by simp [ZInt, eganOCathainZ_apply, toComplex_zetaSixInt]

private lemma map_twoU1Int : twoU1Int.map toComplex = eganOCathainTwoU1 := Matrix.ext fun i j ↦ by
  fin_cases i <;> fin_cases j <;>
    simp [twoU1Int, eganOCathainTwoU1_apply, toComplex_zetaSixInt, map_ofNat]

private lemma map_threeU2Int : threeU2Int.map toComplex = eganOCathainThreeU2 :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [threeU2Int, eganOCathainThreeU2_apply, toComplex_zetaSixInt, map_ofNat]

private lemma ZInt_mul_conjTranspose :
    ZInt * ZIntᴴ = (6 : ℕ) • (1 : Matrix (Fin 6) (Fin 6) EisensteinPair) :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

private lemma twoU1Int_mul_conjTranspose :
    twoU1Int * twoU1Intᴴ = (4 : ℕ) • (1 : Matrix (Fin 6) (Fin 6) EisensteinPair) :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

private lemma threeU2Int_mul_conjTranspose :
    threeU2Int * threeU2Intᴴ = (9 : ℕ) • (1 : Matrix (Fin 6) (Fin 6) EisensteinPair) :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

private def row6 (a b c d e f : ℕ) (s : Fin 6) : ℕ :=
  match s.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

private def orb1Exp (j : Fin 7) (r s : Fin 6) : ℕ :=
  match j.val with
  | 0 => 2 * eganOCathainZExp r s
  | 1 => match r.val with
    | 0 => row6 0 2 4 0 4 2 s | 1 => row6 0 2 0 4 0 0 s | 2 => row6 0 4 2 2 4 0 s
    | 3 => row6 3 3 5 3 3 1 s | 4 => row6 3 3 3 5 5 5 s | _ => row6 0 4 4 4 2 4 s
  | 2 => match r.val with
    | 0 => row6 0 4 4 4 2 4 s | 1 => row6 1 3 3 1 3 1 s | 2 => row6 2 2 4 4 0 0 s
    | 3 => row6 3 5 3 1 1 5 s | 4 => row6 2 0 2 4 2 2 s | _ => row6 4 4 2 4 4 0 s
  | 3 => match r.val with
    | 0 => row6 4 4 2 4 4 0 s | 1 => row6 2 4 4 4 0 4 s | 2 => row6 2 4 2 0 2 2 s
    | 3 => row6 3 1 1 5 5 3 s | 4 => row6 4 4 0 2 0 2 s | _ => row6 3 1 3 3 1 1 s
  | 4 => match r.val with
    | 0 => row6 3 1 3 3 1 1 s | 1 => row6 3 5 1 5 3 1 s | 2 => row6 3 5 5 3 5 3 s
    | 3 => row6 0 0 0 2 2 2 s | 4 => row6 3 1 5 1 3 5 s | _ => row6 3 3 1 1 1 3 s
  | 5 => match r.val with
    | 0 => row6 3 3 1 1 1 3 s | 1 => row6 4 0 4 2 0 2 s | 2 => row6 4 0 0 0 2 0 s
    | 3 => row6 5 3 5 1 5 5 s | 4 => row6 0 0 2 0 0 4 s | _ => row6 2 0 0 2 4 4 s
  | _ => match r.val with
    | 0 => row6 2 0 0 2 4 4 s | 1 => row6 4 2 0 0 2 4 s | 2 => row6 5 1 3 1 5 3 s
    | 3 => row6 1 1 3 5 3 5 s | 4 => row6 0 2 0 4 4 2 s | _ => row6 0 0 0 0 0 0 s

private def orb2Exp (j : Fin 7) (r s : Fin 6) : ℕ :=
  match j.val with
  | 0 => 2 * eganOCathainZExp r s
  | 1 => match r.val with
    | 0 => row6 0 0 0 3 3 0 s | 1 => row6 0 2 4 3 1 2 s | 2 => row6 2 2 4 1 3 0 s
    | 3 => row6 4 2 0 5 1 0 s | 4 => row6 4 2 2 3 3 4 s | _ => row6 2 4 2 3 1 0 s
  | 2 => match r.val with
    | 0 => row6 0 2 4 3 4 5 s | 1 => row6 2 2 2 5 2 5 s | 2 => row6 2 4 2 3 4 3 s
    | 3 => row6 2 0 0 1 4 5 s | 4 => row6 2 2 4 1 0 3 s | _ => row6 4 2 0 5 4 3 s
  | 3 => match r.val with
    | 0 => row6 2 3 4 3 2 4 s | 1 => row6 2 3 0 1 4 2 s | 2 => row6 4 3 4 5 0 2 s
    | 3 => row6 0 5 4 3 4 2 s | 4 => row6 2 5 2 5 2 2 s | _ => row6 2 5 4 1 0 0 s
  | 4 => match r.val with
    | 0 => row6 3 3 3 0 3 3 s | 1 => row6 3 5 3 4 5 1 s | 2 => row6 3 5 1 0 1 5 s
    | 3 => row6 5 3 3 4 1 5 s | 4 => row6 5 3 1 0 5 1 s | _ => row6 5 5 1 4 3 3 s
  | 5 => match r.val with
    | 0 => row6 3 4 2 1 0 2 s | 1 => row6 5 4 0 5 0 4 s | 2 => row6 5 0 0 1 4 2 s
    | 3 => row6 3 2 0 1 2 4 s | 4 => row6 3 0 0 3 0 0 s | _ => row6 5 2 4 1 0 0 s
  | _ => match r.val with
    | 0 => row6 4 0 1 5 0 2 s | 1 => row6 4 0 5 1 2 0 s | 2 => row6 0 0 3 3 0 0 s
    | 3 => row6 2 0 3 1 4 2 s | 4 => row6 0 0 5 5 4 4 s | _ => row6 2 0 1 3 2 4 s

private def orb1 (j : Fin 7) : Matrix (Fin 6) (Fin 6) EisensteinPair :=
  Matrix.of fun r s ↦ zetaSixInt ^ orb1Exp j r s

private def orb2 (j : Fin 7) : Matrix (Fin 6) (Fin 6) EisensteinPair :=
  Matrix.of fun r s ↦ zetaSixInt ^ orb2Exp j r s

private lemma zetaSixInt_pow_mul_six (n : ℕ) : (zetaSixInt ^ n) ^ 6 = 1 := by
  rw [← pow_mul, mul_comm _ 6, pow_mul, zetaSixInt_pow_six, one_pow]

private lemma two_smul_orb1_succ (j : Fin 6) :
    (2 : ℕ) • orb1 j.succ = twoU1Int * orb1 j.castSucc := by
  fin_cases j <;> (refine Matrix.ext fun i k ↦ ?_; fin_cases i <;> fin_cases k <;> decide)

private lemma three_smul_orb2_succ (j : Fin 6) :
    (3 : ℕ) • orb2 j.succ = threeU2Int * orb2 j.castSucc := by
  fin_cases j <;> (refine Matrix.ext fun i k ↦ ?_; fin_cases i <;> fin_cases k <;> decide)

private lemma sum_orb1_eq_zero : ∑ j : Fin 7, orb1 j = 0 :=
  Matrix.ext fun i k ↦ by fin_cases i <;> fin_cases k <;> decide

private lemma sum_orb2_eq_zero : ∑ j : Fin 7, orb2 j = 0 :=
  Matrix.ext fun i k ↦ by fin_cases i <;> fin_cases k <;> decide

private lemma eganOCathainZ_mul_conjTranspose :
    eganOCathainZ * eganOCathainZᴴ = (6 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  have h := congrArg (fun M ↦ M.map toComplex) ZInt_mul_conjTranspose
  rwa [Matrix.map_mul, map_toComplex_conjTranspose, map_ZInt,
    map_toComplex_nsmul 6, map_toComplex_one, Nat.cast_ofNat] at h

private lemma mem_unitaryGroup_of_int_gram {k : ℕ} (hk : (k : ℂ) ≠ 0)
    {MInt : Matrix (Fin 6) (Fin 6) EisensteinPair} {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U = ((k : ℂ)⁻¹) • MInt.map toComplex)
    (hgram : MInt * MIntᴴ = (k * k) • (1 : Matrix (Fin 6) (Fin 6) EisensteinPair)) :
    U ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hU, conjTranspose_smul, star_inv₀,
    star_natCast, smul_mul_assoc, mul_smul_comm, ← map_toComplex_conjTranspose,
    ← Matrix.map_mul, hgram, map_toComplex_nsmul, map_toComplex_one, Nat.cast_mul,
    smul_smul, smul_smul]
  have hcancel : (k : ℂ)⁻¹ * (k : ℂ)⁻¹ * ((k : ℂ) * (k : ℂ)) = 1 := by field_simp
  rw [hcancel, one_smul]

private lemma pow_mul_eganOCathainZ_eq_map_orb {k : ℕ} (hk : (k : ℂ) ≠ 0)
    {MInt : Matrix (Fin 6) (Fin 6) EisensteinPair} {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U = ((k : ℂ)⁻¹) • MInt.map toComplex)
    (orb : Fin 7 → Matrix (Fin 6) (Fin 6) EisensteinPair) (horb0 : orb 0 = ZInt)
    (hstep : ∀ j : Fin 6, k • orb j.succ = MInt * orb j.castSucc) :
    ∀ (j : ℕ) (hj : j < 7), U ^ j * eganOCathainZ = (orb ⟨j, hj⟩).map toComplex
  | 0, _ => by simpa [horb0] using map_ZInt.symm
  | j + 1, hj => by
    let j6 : Fin 6 := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    have ih := pow_mul_eganOCathainZ_eq_map_orb hk hU orb horb0 hstep j (Nat.lt_of_succ_lt hj)
    have hmap := congrArg (fun M ↦ M.map toComplex) (hstep j6)
    rw [map_toComplex_nsmul k, Matrix.map_mul] at hmap
    have hinv := congrArg (((k : ℂ)⁻¹) • ·) hmap
    rw [smul_smul, inv_mul_cancel₀ hk, one_smul, ← smul_mul_assoc, ← hU] at hinv
    have hcast : orb ⟨j, Nat.lt_of_succ_lt hj⟩ = orb j6.castSucc := rfl
    have hsucc : orb ⟨j + 1, hj⟩ = orb j6.succ := rfl
    rw [pow_succ', mul_assoc, ih, hcast, ← hinv, hsucc]

private lemma aeval_cyclotomic_seven_of_orb {U : Matrix (Fin 6) (Fin 6) ℂ}
    (orb : Fin 7 → Matrix (Fin 6) (Fin 6) EisensteinPair)
    (hpow : ∀ j : Fin 7, U ^ j.val * eganOCathainZ = (orb j).map toComplex)
    (hsum : ∑ j : Fin 7, orb j = 0) :
    Polynomial.aeval U (Polynomial.cyclotomic 7 ℂ) = 0 := by
  have hsumZ : (∑ j : Fin 7, U ^ j.val) * eganOCathainZ = 0 := by
    rw [Finset.sum_mul]
    have hrew : ∑ j : Fin 7, U ^ j.val * eganOCathainZ = (∑ j : Fin 7, orb j).map toComplex :=
      Matrix.ext fun r s ↦ by simp [hpow, Matrix.sum_apply]
    rw [hrew, hsum]; exact Matrix.ext fun r s ↦ by simp
  have hsum6 : (6 : ℂ) • (∑ j : Fin 7, U ^ j.val) = 0 := by
    simpa [mul_assoc, eganOCathainZ_mul_conjTranspose, mul_smul_comm] using
      congrArg (· * eganOCathainZᴴ) hsumZ
  have hsumU : ∑ j : Fin 7, U ^ j.val = 0 := (smul_eq_zero.mp hsum6).resolve_left (by norm_num)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [Polynomial.cyclotomic_prime ℂ 7, map_sum]
  simp only [map_pow, Polynomial.aeval_X]
  rwa [← Fin.sum_univ_eq_sum_range]

end EisensteinVerification

/-! ### Unitarity, cyclotomic annihilation, and $(7, 6)$-amiability -/

section AmiablePairs

/-- The matrix `eganOCathainU1` belongs to the unitary group $\mathrm{U}_6(\mathbb{C})$. -/
theorem eganOCathainU1_mem_unitaryGroup : eganOCathainU1 ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
  mem_unitaryGroup_of_int_gram (k := 2) (by norm_num)
    (by rw [eganOCathainU1_def, map_twoU1Int]; norm_num) twoU1Int_mul_conjTranspose

/-- The matrix `eganOCathainU2` belongs to the unitary group $\mathrm{U}_6(\mathbb{C})$. -/
theorem eganOCathainU2_mem_unitaryGroup : eganOCathainU2 ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
  mem_unitaryGroup_of_int_gram (k := 3) (by norm_num)
    (by rw [eganOCathainU2_def, map_threeU2Int]; norm_num) threeU2Int_mul_conjTranspose

private lemma pow_eganOCathainU1_mul_Z_eq_orb1 (j : ℕ) (hj : j < 7) :
    eganOCathainU1 ^ j * eganOCathainZ = (orb1 ⟨j, hj⟩).map toComplex :=
  pow_mul_eganOCathainZ_eq_map_orb (k := 2) (by norm_num)
    (by rw [eganOCathainU1_def, map_twoU1Int]; norm_num) orb1 rfl two_smul_orb1_succ j hj

private lemma pow_eganOCathainU2_mul_Z_eq_orb2 (j : ℕ) (hj : j < 7) :
    eganOCathainU2 ^ j * eganOCathainZ = (orb2 ⟨j, hj⟩).map toComplex :=
  pow_mul_eganOCathainZ_eq_map_orb (k := 3) (by norm_num)
    (by rw [eganOCathainU2_def, map_threeU2Int]; norm_num) orb2 rfl three_smul_orb2_succ j hj

/-- The matrix `eganOCathainU1` is annihilated by the seventh cyclotomic polynomial $\Phi_7(X)$. -/
theorem aeval_cyclotomic_eganOCathainU1 :
    Polynomial.aeval eganOCathainU1 (Polynomial.cyclotomic 7 ℂ) = 0 :=
  aeval_cyclotomic_seven_of_orb orb1 (fun j ↦ pow_eganOCathainU1_mul_Z_eq_orb1 j.val j.isLt)
    sum_orb1_eq_zero

/-- The matrix `eganOCathainU2` is annihilated by the seventh cyclotomic polynomial $\Phi_7(X)$. -/
theorem aeval_cyclotomic_eganOCathainU2 :
    Polynomial.aeval eganOCathainU2 (Polynomial.cyclotomic 7 ℂ) = 0 :=
  aeval_cyclotomic_seven_of_orb orb2 (fun j ↦ pow_eganOCathainU2_mul_Z_eq_orb2 j.val j.isLt)
    sum_orb2_eq_zero

/-- The base matrix `eganOCathainZ` belongs to the third-root Butson class $\mathrm{BH}(6, 3)$. -/
theorem isButsonHadamard_eganOCathainZ_three : IsButsonHadamard 3 eganOCathainZ := by
  rw [isButsonHadamard_iff_mul_conjTranspose (by decide)]
  refine ⟨fun i j ↦ ?_, by simpa using eganOCathainZ_mul_conjTranspose⟩
  rw [eganOCathainZ_apply_zetaRoot_three, ← pow_mul, mul_comm _ 3, pow_mul,
    (isPrimitiveRoot_zetaRoot 3 (by decide)).pow_eq_one, one_pow]

/-- The base matrix `eganOCathainZ` belongs to the sixth-root Butson class $\mathrm{BH}(6, 6)$. -/
theorem isButsonHadamard_eganOCathainZ : IsButsonHadamard 6 eganOCathainZ :=
  isButsonHadamard_eganOCathainZ_three.mono_dvd (by decide)

/-- The pair `(eganOCathainU1, eganOCathainZ)` is $(7, 6)$-flat. -/
theorem isFlatPair_eganOCathain1 : IsFlatPair 7 6 eganOCathainU1 eganOCathainZ := by
  rw [isFlatPair_iff]
  refine ⟨eganOCathainU1_mem_unitaryGroup, aeval_cyclotomic_eganOCathainU1, fun j hj r s ↦ ?_⟩
  rw [pow_eganOCathainU1_mul_Z_eq_orb1 j hj, Matrix.map_apply, ← map_pow]
  change toComplex ((zetaSixInt ^ orb1Exp ⟨j, hj⟩ r s) ^ 6) = 1
  rw [zetaSixInt_pow_mul_six, map_one]

/-- The pair `(eganOCathainU2, eganOCathainZ)` is $(7, 6)$-flat. -/
theorem isFlatPair_eganOCathain2 : IsFlatPair 7 6 eganOCathainU2 eganOCathainZ := by
  rw [isFlatPair_iff]
  refine ⟨eganOCathainU2_mem_unitaryGroup, aeval_cyclotomic_eganOCathainU2, fun j hj r s ↦ ?_⟩
  rw [pow_eganOCathainU2_mul_Z_eq_orb2 j hj, Matrix.map_apply, ← map_pow]
  change toComplex ((zetaSixInt ^ orb2Exp ⟨j, hj⟩ r s) ^ 6) = 1
  rw [zetaSixInt_pow_mul_six, map_one]

/-- The pair `(eganOCathainU1, eganOCathainZ)` is a $(7, 6)$-amiable pair of $6 \times 6$
matrices. -/
theorem isAmiablePair_eganOCathain1 : IsAmiablePair 7 6 eganOCathainU1 eganOCathainZ :=
  isAmiablePair_iff.mpr ⟨isFlatPair_eganOCathain1, eganOCathainZ_mul_conjTranspose⟩

/-- The pair `(eganOCathainU2, eganOCathainZ)` is a $(7, 6)$-amiable pair of $6 \times 6$
matrices. -/
theorem isAmiablePair_eganOCathain2 : IsAmiablePair 7 6 eganOCathainU2 eganOCathainZ :=
  isAmiablePair_iff.mpr ⟨isFlatPair_eganOCathain2, eganOCathainZ_mul_conjTranspose⟩

/-- Every matrix $U_1^j Z$ belongs to $\mathrm{BH}(6, 6)$. -/
theorem isButsonHadamard_pow_eganOCathainU1_mul_Z (j : ℕ) :
    IsButsonHadamard 6 (eganOCathainU1 ^ j * eganOCathainZ) :=
  isAmiablePair_eganOCathain1.isButsonHadamard_pow_mul (by decide) (by decide) j

/-- Every matrix $U_2^j Z$ belongs to $\mathrm{BH}(6, 6)$. -/
theorem isButsonHadamard_pow_eganOCathainU2_mul_Z (j : ℕ) :
    IsButsonHadamard 6 (eganOCathainU2 ^ j * eganOCathainZ) :=
  isAmiablePair_eganOCathain2.isButsonHadamard_pow_mul (by decide) (by decide) j

/-- First bundled $(7, 6)$-amiable pair $(U_1, Z)$ of $6 \times 6$ matrices constructed by Egan and
Ó Catháin. -/
noncomputable def eganOCathainAmiablePair1 : AmiablePair 6 7 6 :=
  AmiablePair.ofIsAmiablePair eganOCathainU1 eganOCathainZ isAmiablePair_eganOCathain1

lemma eganOCathainAmiablePair1_def :
    eganOCathainAmiablePair1 =
      AmiablePair.ofIsAmiablePair eganOCathainU1 eganOCathainZ isAmiablePair_eganOCathain1 := (rfl)

@[simp, grind =]
theorem eganOCathainAmiablePair1_U : eganOCathainAmiablePair1.U = eganOCathainU1 :=
  AmiablePair.ofIsAmiablePair_U eganOCathainU1 eganOCathainZ isAmiablePair_eganOCathain1

@[simp, grind =]
theorem eganOCathainAmiablePair1_Z : eganOCathainAmiablePair1.Z = eganOCathainZ :=
  AmiablePair.ofIsAmiablePair_Z eganOCathainU1 eganOCathainZ isAmiablePair_eganOCathain1

/-- Second bundled $(7, 6)$-amiable pair $(U_2, Z)$ of $6 \times 6$ matrices constructed by Egan and
Ó Catháin. -/
noncomputable def eganOCathainAmiablePair2 : AmiablePair 6 7 6 :=
  AmiablePair.ofIsAmiablePair eganOCathainU2 eganOCathainZ isAmiablePair_eganOCathain2

lemma eganOCathainAmiablePair2_def :
    eganOCathainAmiablePair2 =
      AmiablePair.ofIsAmiablePair eganOCathainU2 eganOCathainZ isAmiablePair_eganOCathain2 := (rfl)

@[simp, grind =]
theorem eganOCathainAmiablePair2_U : eganOCathainAmiablePair2.U = eganOCathainU2 :=
  AmiablePair.ofIsAmiablePair_U eganOCathainU2 eganOCathainZ isAmiablePair_eganOCathain2

@[simp, grind =]
theorem eganOCathainAmiablePair2_Z : eganOCathainAmiablePair2.Z = eganOCathainZ :=
  AmiablePair.ofIsAmiablePair_Z eganOCathainU2 eganOCathainZ isAmiablePair_eganOCathain2

end AmiablePairs

/-! ### Non-monomiality, distinctness, and induced complete morphisms -/

section MorphismsAndNonMonomiality

/-- The unitary matrix `eganOCathainU1` is not a generalized permutation (monomial) matrix. -/
theorem not_isGeneralizedPermutation_eganOCathainU1 :
    ¬ eganOCathainU1.IsGeneralizedPermutation := by
  rw [isGeneralizedPermutation_iff]
  rintro ⟨σ, w, _, hU⟩
  have h10 : eganOCathainU1 1 0 ≠ 0 := by simp [eganOCathainU1_apply]
  have h12 : eganOCathainU1 1 2 ≠ 0 := by simp [eganOCathainU1_apply]
  have hs0 : σ 0 = 1 := by_contra fun h ↦ h10 (by simpa [h] using hU 1 0)
  have hs2 : σ 2 = 1 := by_contra fun h ↦ h12 (by simpa [h] using hU 1 2)
  exact absurd (σ.injective (hs0.trans hs2.symm)) (by decide)

/-- The unitary matrix `eganOCathainU2` is not a generalized permutation (monomial) matrix. -/
theorem not_isGeneralizedPermutation_eganOCathainU2 :
    ¬ eganOCathainU2.IsGeneralizedPermutation := by
  rw [isGeneralizedPermutation_iff]
  rintro ⟨σ, w, _, hU⟩
  have h00 : eganOCathainU2 0 0 ≠ 0 := by norm_num [eganOCathainU2_apply]
  have h01 : eganOCathainU2 0 1 ≠ 0 := by norm_num [eganOCathainU2_apply]
  have hs0 : σ 0 = 0 := by_contra fun h ↦ h00 (by simpa [h] using hU 0 0)
  have hs1 : σ 1 = 0 := by_contra fun h ↦ h01 (by simpa [h] using hU 0 1)
  exact absurd (σ.injective (hs0.trans hs1.symm)) (by decide)

/-- The unitary matrices `eganOCathainU1` and `eganOCathainU2` are distinct. -/
theorem eganOCathainU1_ne_eganOCathainU2 : eganOCathainU1 ≠ eganOCathainU2 := by
  intro h
  have h00 := congr($h 0 0)
  norm_num [eganOCathainU1_apply, eganOCathainU2_apply] at h00

/-- First complete morphism $\mathrm{BH}(n, 7) \to \mathrm{BH}(6n, 6)$, sending $\zeta_7^j$ to
$U_1^j Z$. -/
noncomputable def eganOCathainCompleteMorphism1 : CompleteMorphism 7 6 6 :=
  (completeMorphismEquivAmiablePair (by decide) (by decide) (by decide)).symm
    eganOCathainAmiablePair1

lemma eganOCathainCompleteMorphism1_def :
    eganOCathainCompleteMorphism1 =
      (completeMorphismEquivAmiablePair (by decide) (by decide) (by decide)).symm
        eganOCathainAmiablePair1 := (rfl)

@[simp, grind =]
theorem completeMorphismEquivAmiablePair_eganOCathainCompleteMorphism1
    (hk : 0 < 7) (hm : 0 < 6) (ht : 0 < 6) :
    completeMorphismEquivAmiablePair hk hm ht eganOCathainCompleteMorphism1 =
      eganOCathainAmiablePair1 :=
  (completeMorphismEquivAmiablePair hk hm ht).apply_symm_apply eganOCathainAmiablePair1

@[simp, grind =]
theorem eganOCathainCompleteMorphism1_zetaRoot_pow (j : ℕ) :
    eganOCathainCompleteMorphism1 (zetaRoot 7 (by decide) ^ j) =
      eganOCathainU1 ^ j * eganOCathainZ := by
  simp [eganOCathainCompleteMorphism1_def]

/-- Second complete morphism $\mathrm{BH}(n, 7) \to \mathrm{BH}(6n, 6)$, sending $\zeta_7^j$ to
$U_2^j Z$. -/
noncomputable def eganOCathainCompleteMorphism2 : CompleteMorphism 7 6 6 :=
  (completeMorphismEquivAmiablePair (by decide) (by decide) (by decide)).symm
    eganOCathainAmiablePair2

lemma eganOCathainCompleteMorphism2_def :
    eganOCathainCompleteMorphism2 =
      (completeMorphismEquivAmiablePair (by decide) (by decide) (by decide)).symm
        eganOCathainAmiablePair2 := (rfl)

@[simp, grind =]
theorem completeMorphismEquivAmiablePair_eganOCathainCompleteMorphism2
    (hk : 0 < 7) (hm : 0 < 6) (ht : 0 < 6) :
    completeMorphismEquivAmiablePair hk hm ht eganOCathainCompleteMorphism2 =
      eganOCathainAmiablePair2 :=
  (completeMorphismEquivAmiablePair hk hm ht).apply_symm_apply eganOCathainAmiablePair2

@[simp, grind =]
theorem eganOCathainCompleteMorphism2_zetaRoot_pow (j : ℕ) :
    eganOCathainCompleteMorphism2 (zetaRoot 7 (by decide) ^ j) =
      eganOCathainU2 ^ j * eganOCathainZ := by
  simp [eganOCathainCompleteMorphism2_def]

/-- The complete morphisms `eganOCathainCompleteMorphism1` and `eganOCathainCompleteMorphism2` are
distinct. -/
theorem eganOCathainCompleteMorphism1_ne_eganOCathainCompleteMorphism2 :
    eganOCathainCompleteMorphism1 ≠ eganOCathainCompleteMorphism2 := by
  intro h
  have hpair := congrArg
    (completeMorphismEquivAmiablePair (by decide) (by decide) (by decide)) h
  rw [completeMorphismEquivAmiablePair_eganOCathainCompleteMorphism1,
    completeMorphismEquivAmiablePair_eganOCathainCompleteMorphism2] at hpair
  exact eganOCathainU1_ne_eganOCathainU2 (by simpa using congrArg AmiablePair.U hpair)

/-- There exists a complete morphism $\mathrm{BH}(n, 7) \to \mathrm{BH}(6n, 6)$. -/
theorem nonempty_completeMorphism_seven_six : Nonempty (CompleteMorphism 7 6 6) :=
  ⟨eganOCathainCompleteMorphism1⟩

/-- Explicit existential form of the existence of a complete morphism
$\mathrm{BH}(n, 7) \to \mathrm{BH}(6n, 6)$ mapping every seventh-root Butson Hadamard matrix
$H \in \mathrm{BH}(n, 7)$ to a sixth-root Butson Hadamard matrix $H^\phi \in \mathrm{BH}(6n, 6)$. -/
theorem exists_completeMorphism_seven_six :
    ∃ φ : CompleteMorphism 7 6 6, ∀ ⦃n : ℕ⦄ (H : Matrix (Fin n) (Fin n) ℂ)
      (hH : IsButsonHadamard 7 H), IsButsonHadamard 6 (butsonBlockImage φ H hH) :=
  ⟨eganOCathainCompleteMorphism1, eganOCathainCompleteMorphism1.map_isButsonHadamard⟩

/-- Concrete $42 \times 42$ sixth-root Butson Hadamard matrix obtained by applying
`eganOCathainCompleteMorphism1` to the $7 \times 7$ Fourier matrix
`fourierButson 7` in $\mathrm{BH}(7, 7)$. -/
noncomputable def eganOCathainFortyTwoButson : Matrix (Fin 42) (Fin 42) ℂ :=
  butsonBlockImage eganOCathainCompleteMorphism1 (fourierButson 7)
    (isButsonHadamard_fourierButson (by decide))

lemma eganOCathainFortyTwoButson_def :
    eganOCathainFortyTwoButson =
      butsonBlockImage eganOCathainCompleteMorphism1 (fourierButson 7)
        (isButsonHadamard_fourierButson (by decide)) := (rfl)

/-- The $42 \times 42$ blockwise image `eganOCathainFortyTwoButson` belongs to
$\mathrm{BH}(42, 6)$. -/
theorem isButsonHadamard_eganOCathainFortyTwoButson :
    IsButsonHadamard 6 eganOCathainFortyTwoButson :=
  eganOCathainCompleteMorphism1.map_isButsonHadamard (fourierButson 7)
    (isButsonHadamard_fourierButson (by decide))

end MorphismsAndNonMonomiality

end Papers.arxiv_2610_28394
