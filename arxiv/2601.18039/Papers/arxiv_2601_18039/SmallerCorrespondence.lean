module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
public import Papers.arxiv_2601_18039.Combinatorics
public import Papers.arxiv_2601_18039.MatrixEmbed
public import Papers.arxiv_2601_18039.RationalCorrespondences
public import Papers.arxiv_2601_18039.SonnetEquation18
public import Papers.arxiv_2601_18039.TripleOperation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-Parameter $R$-Correspondence (§7)

This module formalizes the core two-parameter $R$-correspondence and quasi-inverse from
Section 7 of the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
(see `SmallerSonnet.lean` for the birational coincidence theorem and $15$-dimensionality, and
`VerySmallR.lean` for Section 8):

1. **Section 7.1 (`L1448–1520`)**: The two-parameter $c$-upper triangular matrix
   $A(a, b) = \begin{pmatrix} a & b \\ b^{-1} & 0 \end{pmatrix}$ (`smallMat`), its $121$/$212$
   triple products, the $7$-dimensional open correspondence `SmallROpen` in
   $\mathbb{A}^6 \times \mathbb{A}^6$, goodness (`isGoodAffineCorr_smallROpen`), and Zariski
   irreducibility (`isIrreducible_affineZariski_smallROpen`).
2. **Section 7.2--7.25 (`L1521–2173`)**: All elementary $R$ and $L$ steps on $\mathbb{A}^{12}_K$,
   repaired closed rational formulas `smallUpper12Closed` and `smallLower12Closed`, and upper-path
   parametrization `mem_smallCPlusOpen_iff`.
3. **Section 7.26 (`L2174–2206`)**: The quasi-inverse correspondence `smallSOpen` and the identity
   `SR = Id` upon setting only $a''_1 = a_1$ (`smallS_comp_smallR_id`).

## Main declarations

* `Papers.arxiv_2601_18039.smallMat`, `SmallR`, `SmallROpen`, `smallRParam`,
  `smallROpen_eq_image_smallRParam`, `isGoodAffineCorr_smallROpen`,
  `isIrreducible_affineZariski_smallROpen`.
* `Papers.arxiv_2601_18039.smallCPlusOpen`, `smallCMinusOpen`, `smallUpper12`, `smallLower12`,
  `smallUpper12_eq_closed`, `smallLower12_eq_closed`, `mem_smallCPlusOpen_iff`.
* `Papers.arxiv_2601_18039.smallSOpen`, `smallS_comp_smallR_eq`, `smallS_comp_smallR_id`.

## Source correspondence

* Section 7.1 (`bz-wronskians6.tex:1448-1520`): `smallMat`, `smallTriple121`, `smallTriple212`,
  `SmallR`, `SmallROpen`, `smallRParam`.
* Section 7.2--7.25 (`bz-wronskians6.tex:1521-2173`): `smallR12Open`, `smallL12`,
  `smallCPlusOpen`, `smallCMinusOpen`, `smallUpper12_eq_closed`, `smallLower12_eq_closed`,
  `mem_smallCPlusOpen_iff`.
* Section 7.26 (`bz-wronskians6.tex:2174-2206`): `smallSOpen`, `smallS_comp_smallR_eq`,
  `smallS_comp_smallR_id`.

## Formalization Notes

* Section 7 (`L1681`, `L1722`, `L1748`, `L1932`, `L1954`, `L1973`, `L1980`, `L2005`, `L2028`,
  `L2055–2167`): typos substituting `b_6^{iv}` for `b_5^{iv}` (`L1681`, `L1722`), `a_2^v` for
  `a_2^{vi}` (`L1932`), and `b_1` for `a_6 b_4 b_5 b_6 / (a_2''' b_2 b_3)` (`L1973`) introduce
  spurious constraints `(1b1)`, `(2b2)`, `(4a1)`, `(4b2)`. When all steps are composed faithfully,
  `C_+^m` and `C_-^m` still coincide birationally (`small_sonnet12_birationalEq`), and both
  `f_+` and `f_-` are $15$-dimensional rather than $12$-dimensional (`smallUpper15_injOn`; see
  `ErrataCounterexamples.lean`).
* Section 7.26 (`L2196–2199`): `(SR)(x)` prints $a''_2 = a_2 b_1 / b_3$ instead of $a''_2 = a_2$,
  and consequently over-specifies $b_1 = b_3$ alongside $a''_1 = a_1$ to obtain `SR = Id`
  (`smallS_comp_smallR_eq`, `smallS_comp_smallR_id`; see `ErrataCounterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open AlgebraicGeometry Matrix

/-! ### 1. The Two-Parameter $R$-Correspondence in $\mathbb{A}^6 \times \mathbb{A}^6$ (§7.1) -/

section SmallRSection

/-- The $2 \times 2$ matrix $A(a, b) = \begin{pmatrix} a & b \\ b^{-1} & 0 \end{pmatrix}$
(`L1452–1455`). -/
def smallMat {K : Type*} [Field K] (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  matABC a b b⁻¹

@[simp] theorem smallMat_00 {K : Type*} [Field K] (a b : K) : smallMat a b 0 0 = a := rfl
@[simp] theorem smallMat_01 {K : Type*} [Field K] (a b : K) : smallMat a b 0 1 = b := rfl
@[simp] theorem smallMat_10 {K : Type*} [Field K] (a b : K) : smallMat a b 1 0 = b⁻¹ := rfl
@[simp] theorem smallMat_11 {K : Type*} [Field K] (a b : K) : smallMat a b 1 1 = 0 := rfl

/-- Explicit $121$ triple product $A(a_1, b_1)_1 A(a_2, b_2)_2 A(a_3, b_3)_1$ (`L1459–1464`). -/
theorem smallTriple121 {K : Type*} [Field K] (a₁ b₁ a₂ b₂ a₃ b₃ : K) :
    phiEmbed 3 0 (smallMat a₁ b₁) * phiEmbed 3 1 (smallMat a₂ b₂) *
        phiEmbed 3 0 (smallMat a₃ b₃) =
      !![a₁ * a₃ + b₁ * a₂ * b₃⁻¹, a₁ * b₃, b₁ * b₂;
         b₁⁻¹ * a₃, b₁⁻¹ * b₃, 0;
         b₂⁻¹ * b₃⁻¹, 0, 0] :=
  triple121 a₁ b₁ b₁⁻¹ a₂ b₂ b₂⁻¹ a₃ b₃ b₃⁻¹

/-- Explicit $212$ triple product $A(a_1, b_1)_2 A(a_2, b_2)_1 A(a_3, b_3)_2$ (`L1468–1473`). -/
theorem smallTriple212 {K : Type*} [Field K] (a₁ b₁ a₂ b₂ a₃ b₃ : K) :
    phiEmbed 3 1 (smallMat a₁ b₁) * phiEmbed 3 0 (smallMat a₂ b₂) *
        phiEmbed 3 1 (smallMat a₃ b₃) =
      !![a₂, b₂ * a₃, b₂ * b₃;
         a₁ * b₂⁻¹, b₁ * b₃⁻¹, 0;
         b₁⁻¹ * b₂⁻¹, 0, 0] :=
  triple212 a₁ b₁ b₁⁻¹ a₂ b₂ b₂⁻¹ a₃ b₃ b₃⁻¹

/-- The $R$-correspondence `SmallR K ⊂ (Fin 6 → K) × (Fin 6 → K)` (`L1477`). -/
def SmallR (K : Type*) [Field K] : Set ((Fin 6 → K) × (Fin 6 → K)) :=
  {p | phiEmbed 3 0 (smallMat (p.1 0) (p.1 1)) *
        phiEmbed 3 1 (smallMat (p.1 2) (p.1 3)) *
        phiEmbed 3 0 (smallMat (p.1 4) (p.1 5)) =
      phiEmbed 3 1 (smallMat (p.2 0) (p.2 1)) *
        phiEmbed 3 0 (smallMat (p.2 2) (p.2 3)) *
        phiEmbed 3 1 (smallMat (p.2 4) (p.2 5))}

/-- Six-equation characterization of `SmallR K` (`L1481–1496`). -/
theorem mem_smallR_iff {K : Type*} [Field K] {x y : Fin 6 → K} :
    (x, y) ∈ SmallR K ↔
      x 0 * x 4 + x 1 * x 2 * (x 5)⁻¹ = y 2 ∧
      x 0 * x 5 = y 3 * y 4 ∧
      x 1 * x 3 = y 3 * y 5 ∧
      (x 1)⁻¹ * x 4 = y 0 * (y 3)⁻¹ ∧
      (x 1)⁻¹ * x 5 = y 1 * (y 5)⁻¹ ∧
      (x 3)⁻¹ * (x 5)⁻¹ = (y 1)⁻¹ * (y 3)⁻¹ := by
  simp only [SmallR, Set.mem_ofPred_eq, smallTriple121, smallTriple212]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h00 := congrFun (congrFun h 0) 0; simpa using h00
    · have h01 := congrFun (congrFun h 0) 1; simpa using h01
    · have h02 := congrFun (congrFun h 0) 2; simpa using h02
    · have h10 := congrFun (congrFun h 1) 0; simpa using h10
    · have h11 := congrFun (congrFun h 1) 1; simpa using h11
    · have h20 := congrFun (congrFun h 2) 0; simpa using h20
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6

/-- Nonzero open cell `SmallROpen K` of `SmallR K` (`L1498–1519`). -/
def SmallROpen (K : Type*) [Field K] : Set ((Fin 6 → K) × (Fin 6 → K)) :=
  {p ∈ SmallR K | (∀ i, p.1 i ≠ 0) ∧ (∀ i, p.2 i ≠ 0)}

@[simp]
theorem mem_smallROpen_iff {K : Type*} [Field K] {p : (Fin 6 → K) × (Fin 6 → K)} :
    p ∈ SmallROpen K ↔ p ∈ SmallR K ∧ (∀ i, p.1 i ≠ 0) ∧ (∀ i, p.2 i ≠ 0) :=
  Iff.rfl

/-- Elementary two-parameter $R$-update formula (`L1515–1518`). -/
def smallRStep {K : Type*} [Field K] (x : Fin 6 → K) (ap₁ : K) : Fin 6 → K :=
  of6 ap₁ (x 4 * x 3 * x 5 / (ap₁ * x 1)) ((x 0 * x 4 * x 5 + x 2 * x 1) / x 5)
    (ap₁ * x 1 / x 4) (x 0 * x 4 * x 5 / (ap₁ * x 1)) (x 4 * x 3 / ap₁)

/-- Definitional formula for `smallRStep`. -/
theorem smallRStep_def {K : Type*} [Field K] (x : Fin 6 → K) (ap₁ : K) :
    smallRStep x ap₁ =
      of6 ap₁ (x 4 * x 3 * x 5 / (ap₁ * x 1)) ((x 0 * x 4 * x 5 + x 2 * x 1) / x 5)
        (ap₁ * x 1 / x 4) (x 0 * x 4 * x 5 / (ap₁ * x 1)) (x 4 * x 3 / ap₁) :=
  rfl

@[simp] theorem smallRStep_0 {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallRStep x p 0 = p := rfl
@[simp] theorem smallRStep_1 {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallRStep x p 1 = x 4 * x 3 * x 5 / (p * x 1) := rfl
@[simp] theorem smallRStep_2 {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallRStep x p 2 = (x 0 * x 4 * x 5 + x 2 * x 1) / x 5 := rfl
@[simp] theorem smallRStep_3 {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallRStep x p 3 = p * x 1 / x 4 := rfl
@[simp] theorem smallRStep_4 {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallRStep x p 4 = x 0 * x 4 * x 5 / (p * x 1) := rfl
@[simp] theorem smallRStep_5 {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallRStep x p 5 = x 4 * x 3 / p := rfl

/-- Seven-dimensional parametrization of `SmallROpen K` (`L1508–1519`). -/
def smallRParam {K : Type*} [Field K] (u : Fin 7 → K) : (Fin 6 → K) × (Fin 6 → K) :=
  (fun i ↦ u i.castSucc, smallRStep (fun i ↦ u i.castSucc) (u 6))

/-- Definitional formula for `smallRParam`. -/
theorem smallRParam_def {K : Type*} [Field K] (u : Fin 7 → K) :
    smallRParam u = (fun i ↦ u i.castSucc, smallRStep (fun i ↦ u i.castSucc) (u 6)) :=
  rfl

/-- Regular open domain for `smallRParam`. -/
def smallRParamDom (K : Type*) [Field K] : Set (Fin 7 → K) :=
  {u | (∀ i, u i ≠ 0) ∧ u 0 * u 4 * u 5 + u 2 * u 1 ≠ 0}

theorem smallRParam_mem_smallR {K : Type*} [Field K] {u : Fin 7 → K} (hu : ∀ i, u i ≠ 0) :
    smallRParam u ∈ SmallR K := by
  rw [mem_smallR_iff]
  have h0 : u (Fin.castSucc 0) ≠ 0 := hu (Fin.castSucc 0)
  have h1 : u (Fin.castSucc 1) ≠ 0 := hu (Fin.castSucc 1)
  have h3 : u (Fin.castSucc 3) ≠ 0 := hu (Fin.castSucc 3)
  have h4 : u (Fin.castSucc 4) ≠ 0 := hu (Fin.castSucc 4)
  have h5 : u (Fin.castSucc 5) ≠ 0 := hu (Fin.castSucc 5)
  have h6 : u 6 ≠ 0 := hu 6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [smallRParam, smallRStep, of6_0, of6_1, of6_2, of6_3, of6_4, of6_5] <;>
    field_simp

/-- Characterization `SmallROpen K = smallRParam '' smallRParamDom K` (`L1498–1519`). -/
theorem smallROpen_eq_image_smallRParam (K : Type*) [Field K] :
    SmallROpen K = smallRParam '' smallRParamDom K := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hR, hx, hy⟩
    rw [mem_smallR_iff] at hR
    rcases hR with ⟨h1, h2, h3, h4, h5, h6⟩
    let u : Fin 7 → K := fun i ↦ if h : i.val < 6 then x ⟨i.val, h⟩ else y 0
    have hu_nz : ∀ i, u i ≠ 0 := fun i ↦ by
      fin_cases i <;> simp [u, hx, hy]
    have hdet : u 0 * u 4 * u 5 + u 2 * u 1 ≠ 0 := by
      have ha1 : x 0 ≠ 0 := hx 0; have hb1 : x 1 ≠ 0 := hx 1
      have ha2 : x 2 ≠ 0 := hx 2; have ha3 : x 4 ≠ 0 := hx 4
      have hb3 : x 5 ≠ 0 := hx 5
      change x 0 * x 4 * x 5 + x 2 * x 1 ≠ 0
      have hmul : x 0 * x 4 * x 5 + x 2 * x 1 = y 2 * x 5 := by
        rw [← h1]; field_simp
      rw [hmul]
      exact mul_ne_zero (hy 2) hb3
    refine ⟨u, ⟨hu_nz, hdet⟩, ?_⟩
    ext i
    · fin_cases i <;> rfl
    · have hb1 : x 1 ≠ 0 := hx 1; have hb2 : x 3 ≠ 0 := hx 3
      have ha3 : x 4 ≠ 0 := hx 4; have hb3 : x 5 ≠ 0 := hx 5
      have hy0 : y 0 ≠ 0 := hy 0; have hy1 : y 1 ≠ 0 := hy 1
      have hy3 : y 3 ≠ 0 := hy 3; have hy5 : y 5 ≠ 0 := hy 5
      fin_cases i <;> simp only [smallRParam, smallRStep]
      · rfl
      · change x 4 * x 3 * x 5 / (y 0 * x 1) = y 1
        rw [div_eq_iff (mul_ne_zero hy0 hb1)]
        have h3' : x 1 * x 3 = y 3 * y 5 := h3
        have h4' : y 0 * x 1 = x 4 * y 3 := by
          have := h4; field_simp at this; linear_combination -this
        have h5' : x 5 * y 5 = y 1 * x 1 := by
          have := h5; field_simp at this; linear_combination this
        calc x 4 * x 3 * x 5 = x 4 * (x 3 * x 5) := by ring
          _ = y 1 * (x 4 * y 3) := by
            have hd : x 1 * x 3 * x 5 * y 5 = y 1 * (y 3 * y 5) * x 1 := by
              calc x 1 * x 3 * x 5 * y 5 = (x 1 * x 3) * (x 5 * y 5) := by ring
                _ = (y 3 * y 5) * (y 1 * x 1) := by rw [h3', h5']
                _ = y 1 * (y 3 * y 5) * x 1 := by ring
            have hd1 : x 1 ≠ 0 := hb1; have hd2 : y 5 ≠ 0 := hy5
            have hd3 : x 3 * x 5 = y 1 * y 3 := by
              apply mul_left_cancel₀ hd1
              apply mul_right_cancel₀ hd2
              linear_combination hd
            rw [hd3]; ring
          _ = y 1 * (y 0 * x 1) := by rw [← h4']
      · change (x 0 * x 4 * x 5 + x 2 * x 1) / x 5 = y 2
        rw [div_eq_iff hb3, ← h1]; field_simp
      · change y 0 * x 1 / x 4 = y 3
        rw [div_eq_iff ha3]; field_simp at h4; linear_combination -h4
      · change x 0 * x 4 * x 5 / (y 0 * x 1) = y 4
        rw [div_eq_iff (mul_ne_zero hy0 hb1)]
        have h4' : y 0 * x 1 = x 4 * y 3 := by
          have := h4; field_simp at this; linear_combination -this
        calc x 0 * x 4 * x 5 = x 4 * (x 0 * x 5) := by ring
          _ = x 4 * (y 3 * y 4) := by rw [h2]
          _ = y 4 * (x 4 * y 3) := by ring
          _ = y 4 * (y 0 * x 1) := by rw [h4']
      · change x 4 * x 3 / y 0 = y 5
        rw [div_eq_iff hy0]
        have h4' : y 0 * x 1 = x 4 * y 3 := by
          have := h4; field_simp at this; linear_combination -this
        apply mul_left_cancel₀ hb1
        calc x 1 * (x 4 * x 3) = x 4 * (x 1 * x 3) := by ring
          _ = x 4 * (y 3 * y 5) := by rw [h3]
          _ = (x 4 * y 3) * y 5 := by ring
          _ = (y 0 * x 1) * y 5 := by rw [h4']
          _ = x 1 * (y 5 * y 0) := by ring
  · rintro ⟨u, ⟨hu, hdet⟩, hxy⟩
    have hx' : x = (smallRParam u).1 := (congrArg Prod.fst hxy).symm
    have hy' : y = (smallRParam u).2 := (congrArg Prod.snd hxy).symm
    rw [hx', hy']
    refine ⟨smallRParam_mem_smallR hu, fun i ↦ hu i.castSucc, fun i ↦ ?_⟩
    fin_cases i <;> simp only [smallRParam, smallRStep]
    · exact hu 6
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (hu 4) (hu 3)) (hu 5))
        (mul_ne_zero (hu 6) (hu 1))
    · exact div_ne_zero hdet (hu 5)
    · exact div_ne_zero (mul_ne_zero (hu 6) (hu 1)) (hu 4)
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (hu 0) (hu 4)) (hu 5))
        (mul_ne_zero (hu 6) (hu 1))
    · exact div_ne_zero (mul_ne_zero (hu 4) (hu 3)) (hu 6)

/-- `SmallROpen K` is a good affine correspondence over every infinite field `K`. -/
theorem isGoodAffineCorr_smallROpen (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (SmallROpen K) := by
  let U : Set (Fin 6 → K) := {x | (∀ i, x i ≠ 0) ∧ x 0 * x 4 * x 5 + x 2 * x 1 ≠ 0}
  let V : Set (Fin 6 → K) :=
    {y | (∀ i, y i ≠ 0) ∧ y 2 * y 1 - y 0 * y 4 * y 5 ≠ 0}
  have hU_open : @IsOpen (Fin 6 → K) (affineZariskiTopology K (Fin 6)) U := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 6, MvPolynomial.X i) *
        (MvPolynomial.X 0 * MvPolynomial.X 4 * MvPolynomial.X 5 +
          MvPolynomial.X 2 * MvPolynomial.X 1)) using 1
    ext x; simp [U, Finset.prod_ne_zero_iff]
  have hV_open : @IsOpen (Fin 6 → K) (affineZariskiTopology K (Fin 6)) V := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 6, MvPolynomial.X i) *
        (MvPolynomial.X 2 * MvPolynomial.X 1 -
          MvPolynomial.X 0 * MvPolynomial.X 4 * MvPolynomial.X 5)) using 1
    ext y; simp [V, Finset.prod_ne_zero_iff]
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_neg_one K
  have hU_ne : U.Nonempty := by
    refine ⟨of6 1 1 t 1 1 1, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [ht0]
    · simp only [of6_0, of6_1, of6_2, of6_4, of6_5]; exact fun h ↦ ht1 (by linear_combination h)
  obtain ⟨s, hs0, hs1⟩ : ∃ s : K, s ≠ 0 ∧ s ≠ 1 := by
    classical
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({(0 : K), 1} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    exact ⟨s, hs.1, hs.2⟩
  have hV_ne : V.Nonempty := by
    refine ⟨of6 1 1 s 1 1 1, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [hs0]
    · simp only [of6_0, of6_1, of6_2, of6_4, of6_5]
      exact fun h ↦ hs1 (by linear_combination h)
  refine ⟨⟨U, hU_open, hU_ne, fun x ⟨hx, hdet⟩ ↦ ?_⟩,
    ⟨V, hV_open, hV_ne, fun y ⟨hy, hdet⟩ ↦ ?_⟩⟩
  · let u : Fin 7 → K := fun i ↦ if h : i.val < 6 then x ⟨i.val, h⟩ else 1
    have hu : u ∈ smallRParamDom K := ⟨fun i ↦ by fin_cases i <;> simp [u, hx], hdet⟩
    refine ⟨(x, smallRStep x 1), (smallROpen_eq_image_smallRParam K).symm ▸ ⟨u, hu, ?_⟩, rfl⟩
    ext i <;> simp [smallRParam, u]
  · have hy0 : y 0 ≠ 0 := hy 0; have hy1 : y 1 ≠ 0 := hy 1
    have hy3 : y 3 ≠ 0 := hy 3; have hy4 : y 4 ≠ 0 := hy 4; have hy5 : y 5 ≠ 0 := hy 5
    let x : Fin 6 → K :=
      of6 (y 3 * y 4 * y 5 / y 1) 1 ((y 2 * y 1 - y 0 * y 4 * y 5) / y 5)
        (y 3 * y 5) (y 0 / y 3) (y 1 / y 5)
    have hx_nz : ∀ i, x i ≠ 0 := fun i ↦ by
      fin_cases i <;> simp only [x]
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hy3 hy4) hy5) hy1
      · exact one_ne_zero
      · exact div_ne_zero hdet hy5
      · exact mul_ne_zero hy3 hy5
      · exact div_ne_zero hy0 hy3
      · exact div_ne_zero hy1 hy5
    refine ⟨(x, y), ⟨?_, hx_nz, hy⟩, rfl⟩
    rw [mem_smallR_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [x, of6_0, of6_1, of6_2, of6_3, of6_4, of6_5] <;>
      field_simp
    ring

private noncomputable def smallRNum (K : Type*) [Field K] : Fin 12 → MvPolynomial (Fin 7) K :=
  let X := MvPolynomial.X (R := K)
  fun i ↦
    if h : i.val < 6 then X ⟨i.val, by omega⟩
    else of6 (X 6) (X 4 * X 3 * X 5) (X 0 * X 4 * X 5 + X 2 * X 1) (X 6 * X 1)
      (X 0 * X 4 * X 5) (X 4 * X 3) ⟨i.val - 6, by omega⟩

private noncomputable def smallRDen (K : Type*) [Field K] : Fin 12 → MvPolynomial (Fin 7) K :=
  let X := MvPolynomial.X (R := K)
  fun i ↦
    if _ : i.val < 6 then 1
    else of6 1 (X 6 * X 1) (X 5) (X 4) (X 6 * X 1) (X 6) ⟨i.val - 6, by omega⟩

private lemma pairFinEquiv_6_6_apply {K : Type*} (x y : Fin 6 → K) (i : Fin 12) :
    pairFinEquiv 6 6 K (x, y) i =
      if h : i.val < 6 then x ⟨i.val, h⟩ else y ⟨i.val - 6, by omega⟩ :=
  pairFinEquiv_apply (x, y) i

/-- Over any infinite field `K`, `SmallROpen K` (in $\mathbb{A}^{12}_K$) is Zariski irreducible. -/
theorem isIrreducible_affineZariski_smallROpen (K : Type*) [Field K] [Infinite K] :
    @IsIrreducible (Fin 12 → K) (affineZariskiTopology K (Fin 12))
      (pairFinEquiv 6 6 K '' SmallROpen K) := by
  have hdom_open : @IsOpen (Fin 7 → K) (affineZariskiTopology K (Fin 7)) (smallRParamDom K) := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 7, MvPolynomial.X i) *
        (MvPolynomial.X 0 * MvPolynomial.X 4 * MvPolynomial.X 5 +
          MvPolynomial.X 2 * MvPolynomial.X 1)) using 1
    ext u; simp [smallRParamDom, Finset.prod_ne_zero_iff]
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_neg_one K
  have hdom_ne : (smallRParamDom K).Nonempty := by
    let u : Fin 7 → K := fun i ↦ if i = 2 then t else 1
    refine ⟨u, fun i ↦ by fin_cases i <;> simp [u, ht0], ?_⟩
    dsimp only [u]; simp only [Fin.reduceEq, ↓reduceIte, mul_one]
    intro h; apply ht1; linear_combination h
  have hdom_irr := isIrreducible_affineZariski_open_nonempty hdom_open hdom_ne
  have hQ : ∀ u ∈ smallRParamDom K, ∀ i : Fin 12, MvPolynomial.aeval u (smallRDen K i) ≠ 0 := by
    rintro u ⟨hu, _⟩ i
    fin_cases i <;> simp [smallRDen, hu]
  have himg : pairFinEquiv 6 6 K '' SmallROpen K =
      (fun u i ↦ MvPolynomial.aeval u (smallRNum K i) /
        MvPolynomial.aeval u (smallRDen K i)) '' smallRParamDom K := by
    rw [smallROpen_eq_image_smallRParam]
    ext z
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      ext i
      fin_cases i <;> simp [pairFinEquiv_6_6_apply, smallRNum, smallRDen, smallRParam, smallRStep]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨smallRParam u, ⟨u, hu, rfl⟩, ?_⟩
      ext i
      fin_cases i <;> simp [pairFinEquiv_6_6_apply, smallRNum, smallRDen, smallRParam, smallRStep]
  rw [himg]
  exact isIrreducible_affineZariski_image_rat (smallRNum K) (smallRDen K) hdom_irr hQ

end SmallRSection

/-! ### 2. 12-Coordinate Correspondences, Birational Sonnet Equation, and 15-D Fiber (§7.2–7.25) -/

section Sonnet12Section

/-- Extract a length-`6` block at offset `2 * k` (`k : Fin 4`) from a `12`-tuple. -/
def smallSlice6 {K : Type*} (k : Fin 4) (x : Fin 12 → K) : Fin 6 → K :=
  fun i ↦ x ⟨2 * k.val + i.val, by omega⟩

/-- Single elementary $R$-step `smallStep k x p` on `Fin 12 → K`. -/
def smallStep {K : Type*} [Field K] (k : Fin 4) (x : Fin 12 → K) (p : K) : Fin 12 → K :=
  fun j ↦
    if hj : 2 * k.val ≤ j.val ∧ j.val < 2 * k.val + 6 then
      smallRStep (smallSlice6 k x) p ⟨j.val - 2 * k.val, by omega⟩
    else x j

lemma smallStep_eq {K : Type*} [Field K] (k : Fin 4) (x : Fin 12 → K) (p : K) (j : Fin 12) :
    smallStep k x p j =
      if hj : 2 * k.val ≤ j.val ∧ j.val < 2 * k.val + 6 then
        smallRStep (smallSlice6 k x) p ⟨j.val - 2 * k.val, by omega⟩
      else x j := rfl

/-- Elementary $12$-coordinate correspondence $\mathbf{R}(k + 1)$ (`k : Fin 4`) (`L1536–1572`). -/
def smallR12Open (K : Type*) [Field K] (k : Fin 4) : Set ((Fin 12 → K) × (Fin 12 → K)) :=
  {p | (smallSlice6 k p.1, smallSlice6 k p.2) ∈ SmallROpen K ∧
    (∀ j : Fin 12, ¬ (2 * k.val ≤ j.val ∧ j.val < 2 * k.val + 6) → p.1 j = p.2 j) ∧
    (∀ j, p.1 j ≠ 0) ∧ (∀ j, p.2 j ≠ 0)}

/-- Swap adjacent parameter pairs `2 * i, 2 * i + 1` and `2 * i + 2, 2 * i + 3` (`i : Fin 5`). -/
def smallSwapPairs {K : Type*} (i : Fin 5) (x : Fin 12 → K) : Fin 12 → K :=
  fun j ↦
    if hj0 : j.val = 2 * i.val then x ⟨2 * i.val + 2, by omega⟩
    else if hj1 : j.val = 2 * i.val + 1 then x ⟨2 * i.val + 3, by omega⟩
    else if hj2 : j.val = 2 * i.val + 2 then x ⟨2 * i.val, by omega⟩
    else if hj3 : j.val = 2 * i.val + 3 then x ⟨2 * i.val + 1, by omega⟩
    else x j

lemma smallSwapPairs_ne_zero {K : Type*} [Zero K] (i : Fin 5) {x : Fin 12 → K}
    (hx : ∀ j, x j ≠ 0) (j : Fin 12) : smallSwapPairs i x j ≠ 0 := by
  dsimp only [smallSwapPairs]; split_ifs <;> exact hx _

/-- Elementary transposition correspondence $\mathbf{L}(i + 1)$ (`i : Fin 5`). -/
def smallL12 (K : Type*) (i : Fin 5) : Set ((Fin 12 → K) × (Fin 12 → K)) :=
  {p | p.2 = smallSwapPairs i p.1}

@[simp]
theorem mem_smallL12_iff {K : Type*} {i : Fin 5} {x y : Fin 12 → K} :
    (x, y) ∈ smallL12 K i ↔ y = smallSwapPairs i x := Iff.rfl

/-- Composite correspondence $\mathbf{L}(5)\mathbf{L}(2)$ (`L1596–1604`). -/
def smallL5L2 (K : Type*) : Set ((Fin 12 → K) × (Fin 12 → K)) :=
  corrComp (smallL12 K 4) (smallL12 K 1)

/-- Composite correspondence $\mathbf{L}(1)\mathbf{L}(4)$ (`L1870–1887`). -/
def smallL1L4 (K : Type*) : Set ((Fin 12 → K) × (Fin 12 → K)) :=
  corrComp (smallL12 K 0) (smallL12 K 3)

/-- General characterization of `smallR12Open K k`. -/
theorem mem_smallR12Open_iff {K : Type*} [Field K] (k : Fin 4) {x y : Fin 12 → K} :
    (x, y) ∈ smallR12Open K k ↔
      (∀ i, x i ≠ 0) ∧ y ⟨2 * k.val, by omega⟩ ≠ 0 ∧
      x ⟨2 * k.val, by omega⟩ * x ⟨2 * k.val + 4, by omega⟩ * x ⟨2 * k.val + 5, by omega⟩ +
        x ⟨2 * k.val + 2, by omega⟩ * x ⟨2 * k.val + 1, by omega⟩ ≠ 0 ∧
      y = smallStep k x (y ⟨2 * k.val, by omega⟩) := by
  constructor
  · rintro ⟨hslice, hout, hx, hy⟩
    rw [smallROpen_eq_image_smallRParam] at hslice
    obtain ⟨u, ⟨hu, hdet⟩, huxy⟩ := hslice
    have hux : ∀ i : Fin 6, u i.castSucc = smallSlice6 k x i := fun i ↦
      congrFun (congrArg Prod.fst huxy) i
    have hux_fn : (fun i : Fin 6 ↦ u i.castSucc) = smallSlice6 k x := funext hux
    have huy0 : u 6 = y ⟨2 * k.val, by omega⟩ :=
      congrFun (congrArg Prod.snd huxy) 0
    have hdet' : x ⟨2 * k.val, by omega⟩ * x ⟨2 * k.val + 4, by omega⟩ *
        x ⟨2 * k.val + 5, by omega⟩ +
        x ⟨2 * k.val + 2, by omega⟩ * x ⟨2 * k.val + 1, by omega⟩ ≠ 0 := by
      change smallSlice6 k x 0 * smallSlice6 k x 4 * smallSlice6 k x 5 +
        smallSlice6 k x 2 * smallSlice6 k x 1 ≠ 0
      rw [← hux 0, ← hux 1, ← hux 2, ← hux 4, ← hux 5]
      exact hdet
    have hu_eq : u = fun i : Fin 7 ↦
        if hi : i.val < 6 then smallSlice6 k x ⟨i.val, hi⟩ else y ⟨2 * k.val, by omega⟩ := by
      ext m; fin_cases m
      · exact hux 0
      · exact hux 1
      · exact hux 2
      · exact hux 3
      · exact hux 4
      · exact hux 5
      · exact huy0
    refine ⟨hx, hy _, hdet', ?_⟩
    ext j
    rw [smallStep_eq]
    split_ifs with hj
    · have hsub := congrFun (congrArg Prod.snd huxy) ⟨j.val - 2 * k.val, by omega⟩
      have hj_eq : (⟨2 * k.val + (j.val - 2 * k.val), by omega⟩ : Fin 12) = j :=
        Fin.ext (by dsimp; omega)
      simp only [smallSlice6, hj_eq] at hsub
      rw [← hsub, hu_eq]
      simp [smallRParam]
    · exact (hout j hj).symm
  · rintro ⟨hx, hp0, hdet, hy⟩
    let u : Fin 7 → K := fun i ↦
      if hi : i.val < 6 then smallSlice6 k x ⟨i.val, hi⟩ else y ⟨2 * k.val, by omega⟩
    have hu : u ∈ smallRParamDom K := ⟨fun i ↦ by fin_cases i <;> simp [u, smallSlice6, hx, hp0],
      by simpa [u, smallSlice6] using hdet⟩
    have hs : (smallSlice6 k x, smallSlice6 k y) ∈ SmallROpen K := by
      rw [hy, smallROpen_eq_image_smallRParam]
      refine ⟨u, hu, ?_⟩
      ext i
      · simp [smallRParam, u]
      · simp only [smallRParam, smallSlice6, smallStep_eq]
        have hi_lt : 2 * k.val ≤ (⟨2 * k.val + i.val, by omega⟩ : Fin 12).val ∧
            (⟨2 * k.val + i.val, by omega⟩ : Fin 12).val < 2 * k.val + 6 := by
          dsimp; omega
        rw [dite_eq_left hi_lt]
        have heq1 : (⟨(2 * k.val + i.val) - 2 * k.val, by omega⟩ : Fin 6) = i :=
          Fin.ext (by dsimp; omega)
        rw [heq1]
        congr 1
        ext m; simp [u]
    refine ⟨hs, fun j hj ↦ ?_, hx, fun j ↦ ?_⟩
    · dsimp only; rw [hy, smallStep_eq, dite_eq_right hj]
    · by_cases hj : 2 * k.val ≤ j.val ∧ j.val < 2 * k.val + 6
      · have hm := hs.2.2 ⟨j.val - 2 * k.val, by omega⟩
        have hj_eq : (⟨2 * k.val + (j.val - 2 * k.val), by omega⟩ : Fin 12) = j :=
          Fin.ext (by dsimp; omega)
        simpa [smallSlice6, hj_eq] using hm
      · dsimp only; rw [hy, smallStep_eq, dite_eq_right hj]; exact hx j

/-- First polynomial invariant $P_1 = a_1 a_3 b_3 + b_1 c_2$ in 12 input coordinates. -/
def smallP1 {K : Type*} [Ring K] (x : Fin 12 → K) : K := x 0 * x 4 * x 5 + x 2 * x 1

/-- Definitional formula for `smallP1`. -/
theorem smallP1_def {K : Type*} [Ring K] (x : Fin 12 → K) :
    smallP1 x = x 0 * x 4 * x 5 + x 2 * x 1 :=
  rfl

/-- Second polynomial invariant $P_2 = a_3 a_6 b_6 + b_3 c_5$ in 12 input coordinates. -/
def smallP2 {K : Type*} [Ring K] (x : Fin 12 → K) : K := x 4 * x 10 * x 11 + x 8 * x 5

/-- Definitional formula for `smallP2`. -/
theorem smallP2_def {K : Type*} [Ring K] (x : Fin 12 → K) :
    smallP2 x = x 4 * x 10 * x 11 + x 8 * x 5 :=
  rfl

/-- Third polynomial invariant $P_3 = a_1 a_5 b_3 b_5 + a_4 b_1 b_2$ in 12 input coordinates. -/
def smallP3 {K : Type*} [Ring K] (x : Fin 12 → K) : K :=
  x 0 * x 8 * x 5 * x 9 + x 6 * x 1 * x 3

/-- Definitional formula for `smallP3`. -/
theorem smallP3_def {K : Type*} [Ring K] (x : Fin 12 → K) :
    smallP3 x = x 0 * x 8 * x 5 * x 9 + x 6 * x 1 * x 3 :=
  rfl

/-- Fourth polynomial invariant $P_4 = a_2 a_6 b_5 b_6 + a_4 b_2 b_3$ in 12 input coordinates. -/
def smallP4 {K : Type*} [Ring K] (x : Fin 12 → K) : K :=
  x 2 * x 10 * x 9 * x 11 + x 6 * x 3 * x 5

/-- Definitional formula for `smallP4`. -/
theorem smallP4_def {K : Type*} [Ring K] (x : Fin 12 → K) :
    smallP4 x = x 2 * x 10 * x 9 * x 11 + x 6 * x 3 * x 5 :=
  rfl

/-- Fifth polynomial invariant $P_5$ in 12 input coordinates. -/
def smallP5 {K : Type*} [Ring K] (x : Fin 12 → K) : K :=
  x 0 * x 4 * x 10 * x 5 * x 9 * x 11 + x 0 * x 8 * x 5 ^ 2 * x 9 +
    x 2 * x 10 * x 1 * x 9 * x 11 + x 6 * x 1 * x 3 * x 5

/-- Definitional formula for `smallP5`. -/
theorem smallP5_def {K : Type*} [Ring K] (x : Fin 12 → K) :
    smallP5 x =
      x 0 * x 4 * x 10 * x 5 * x 9 * x 11 + x 0 * x 8 * x 5 ^ 2 * x 9 +
        x 2 * x 10 * x 1 * x 9 * x 11 + x 6 * x 1 * x 3 * x 5 :=
  rfl

/-- Upper path composite correspondence
$\mathbf{C}_+^m = \mathbf{L}(3)\mathbf{R}(1)\mathbf{R}(3)\mathbf{L}(5)$
$\mathbf{L}(2)\mathbf{R}(3)\mathbf{R}(1)$ (`L1738`). -/
def smallCPlusOpen (K : Type*) [Field K] : Set ((Fin 12 → K) × (Fin 12 → K)) :=
  corrComp (smallL12 K 2)
    (corrComp (smallR12Open K 0)
      (corrComp (smallR12Open K 2)
        (corrComp (smallL5L2 K)
          (corrComp (smallR12Open K 2) (smallR12Open K 0)))))

/-- Lower path composite correspondence
$\mathbf{C}_-^m = \mathbf{R}(4)\mathbf{R}(2)\mathbf{L}(1)\mathbf{L}(4)$
$\mathbf{R}(2)\mathbf{R}(4)\mathbf{L}(3)$ (`L1965`). -/
def smallCMinusOpen (K : Type*) [Field K] : Set ((Fin 12 → K) × (Fin 12 → K)) :=
  corrComp (smallR12Open K 3)
    (corrComp (smallR12Open K 1)
      (corrComp (smallL1L4 K)
        (corrComp (smallR12Open K 1)
          (corrComp (smallR12Open K 3) (smallL12 K 2)))))

/-- Sequential evaluation of the upper path at input `x` and parameters `u : Fin 4 → K`. -/
def smallUpper12 {K : Type*} [Field K] (x : Fin 12 → K) (u : Fin 4 → K) : Fin 12 → K :=
  let s1 := smallStep 0 x (u 0)
  let s2 := smallStep 2 s1 (u 1)
  let s3 := smallSwapPairs 4 (smallSwapPairs 1 s2)
  let s4 := smallStep 2 s3 (u 2)
  let s5 := smallStep 0 s4 (u 3)
  smallSwapPairs 2 s5

/-- Sequential evaluation of the lower path at input `x` and parameters `v : Fin 4 → K`. -/
def smallLower12 {K : Type*} [Field K] (x : Fin 12 → K) (v : Fin 4 → K) : Fin 12 → K :=
  let t1 := smallSwapPairs 2 x
  let t2 := smallStep 3 t1 (v 0)
  let t3 := smallStep 1 t2 (v 1)
  let t4 := smallSwapPairs 0 (smallSwapPairs 3 t3)
  let t5 := smallStep 1 t4 (v 2)
  smallStep 3 t5 (v 3)

/-- Definitional formula for `smallLower12`. -/
theorem smallLower12_def {K : Type*} [Field K] (x : Fin 12 → K) (v : Fin 4 → K) :
    smallLower12 x v =
      let t1 := smallSwapPairs 2 x
      let t2 := smallStep 3 t1 (v 0)
      let t3 := smallStep 1 t2 (v 1)
      let t4 := smallSwapPairs 0 (smallSwapPairs 3 t3)
      let t5 := smallStep 1 t4 (v 2)
      smallStep 3 t5 (v 3) :=
  rfl

/-- Repaired closed rational formula for `smallUpper12` (`L1746–1761`, fixing `L1748`
by removing the spurious `a₃''` and replacing `a₅ b₄` with `b₆`). -/
def smallUpper12Closed {K : Type*} [Field K] (x : Fin 12 → K) (u : Fin 4 → K) : Fin 12 → K :=
  of12 (u 3) (x 10 * x 7 * x 9 * x 11 / (u 3 * x 3 * x 5))
    (u 2 * u 0 * smallP2 x / (x 4 * x 10 * x 11))
    (u 3 * x 4 * x 3 * x 5 / (u 2 * u 0 * x 1))
    (smallP5 x / (x 5 * x 9 * x 11))
    (u 2 * u 0 * x 1 / (x 4 * x 10))
    (x 4 * x 10 * u 1 * x 11 / (u 3 * x 8 * x 5))
    (u 2 * x 8 * u 0 * x 7 * x 9 / (u 3 * x 4 * u 1 * x 3))
    (x 4 * x 10 * x 11 * smallP1 x / (u 2 * u 0 * x 1 * x 5))
    (x 4 * x 10 * u 1 * x 3 / (u 2 * x 8 * u 0))
    (x 0 * x 8 * x 5 * x 9 / (u 1 * x 1 * x 3))
    (x 8 * x 7 / u 1)

/-- Definitional formula for `smallUpper12Closed`. -/
theorem smallUpper12Closed_def {K : Type*} [Field K] (x : Fin 12 → K) (u : Fin 4 → K) :
    smallUpper12Closed x u =
      of12 (u 3) (x 10 * x 7 * x 9 * x 11 / (u 3 * x 3 * x 5))
        (u 2 * u 0 * smallP2 x / (x 4 * x 10 * x 11))
        (u 3 * x 4 * x 3 * x 5 / (u 2 * u 0 * x 1))
        (smallP5 x / (x 5 * x 9 * x 11))
        (u 2 * u 0 * x 1 / (x 4 * x 10))
        (x 4 * x 10 * u 1 * x 11 / (u 3 * x 8 * x 5))
        (u 2 * x 8 * u 0 * x 7 * x 9 / (u 3 * x 4 * u 1 * x 3))
        (x 4 * x 10 * x 11 * smallP1 x / (u 2 * u 0 * x 1 * x 5))
        (x 4 * x 10 * u 1 * x 3 / (u 2 * x 8 * u 0))
        (x 0 * x 8 * x 5 * x 9 / (u 1 * x 1 * x 3))
        (x 8 * x 7 / u 1) :=
  rfl

/-- Repaired closed rational formula for `smallLower12` (`L1973–1988`, fixing `b₁^{vii}` at
`L1973` and `a₂^{vi}` in `b₄^{vii}` at `L1980`). -/
def smallLower12Closed {K : Type*} [Field K] (x : Fin 12 → K) (v : Fin 4 → K) : Fin 12 → K :=
  of12 (v 1) (x 10 * x 7 * x 9 * x 11 / (v 1 * x 3 * x 5))
    (v 2) (v 1 * x 3 * x 5 * smallP2 x / (v 2 * x 10 * x 1 * x 11))
    (smallP5 x / (x 5 * x 9 * x 11))
    (v 2 * x 1 * x 11 / smallP2 x)
    (v 3) (v 2 * x 4 * x 10 ^ 2 * x 7 * x 9 * x 11 ^ 2 / (v 3 * v 1 ^ 2 * x 3 * x 5 * smallP2 x))
    (smallP1 x * smallP2 x / (v 2 * x 1 * x 5))
    (v 3 * v 1 * x 3 * x 5 * smallP2 x / (v 2 * x 4 * x 10 * x 11 ^ 2))
    (x 0 * x 4 * x 10 * x 9 * x 11 / (v 3 * v 1 * x 1 * x 3))
    (x 4 * x 10 * x 7 * x 11 / (v 3 * v 1 * x 5))

/-- Definitional formula for `smallLower12Closed`. -/
theorem smallLower12Closed_def {K : Type*} [Field K] (x : Fin 12 → K) (v : Fin 4 → K) :
    smallLower12Closed x v =
      of12 (v 1) (x 10 * x 7 * x 9 * x 11 / (v 1 * x 3 * x 5))
        (v 2) (v 1 * x 3 * x 5 * smallP2 x / (v 2 * x 10 * x 1 * x 11))
        (smallP5 x / (x 5 * x 9 * x 11))
        (v 2 * x 1 * x 11 / smallP2 x)
        (v 3) (v 2 * x 4 * x 10 ^ 2 * x 7 * x 9 * x 11 ^ 2 /
          (v 3 * v 1 ^ 2 * x 3 * x 5 * smallP2 x))
        (smallP1 x * smallP2 x / (v 2 * x 1 * x 5))
        (v 3 * v 1 * x 3 * x 5 * smallP2 x / (v 2 * x 4 * x 10 * x 11 ^ 2))
        (x 0 * x 4 * x 10 * x 9 * x 11 / (v 3 * v 1 * x 1 * x 3))
        (x 4 * x 10 * x 7 * x 11 / (v 3 * v 1 * x 5)) :=
  rfl

/-- Open parameter domain for `smallUpper12`. -/
def smallUpper12Dom (K : Type*) [Field K] : Set ((Fin 12 → K) × (Fin 4 → K)) :=
  {p | (∀ i, p.1 i ≠ 0) ∧ (∀ j, p.2 j ≠ 0) ∧
    smallP1 p.1 ≠ 0 ∧ smallP2 p.1 ≠ 0 ∧ smallP3 p.1 ≠ 0 ∧ smallP5 p.1 ≠ 0}

/-- Open parameter domain for `smallLower12`. -/
def smallLower12Dom (K : Type*) [Field K] : Set ((Fin 12 → K) × (Fin 4 → K)) :=
  {p | (∀ i, p.1 i ≠ 0) ∧ (∀ j, p.2 j ≠ 0) ∧
    smallP1 p.1 ≠ 0 ∧ smallP2 p.1 ≠ 0 ∧ smallP4 p.1 ≠ 0 ∧ smallP5 p.1 ≠ 0}

lemma smallStep0_of12 {K : Type*} [Field K] (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 p : K) :
    smallStep 0 (of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) p =
      of12 p (a4 * a3 * a5 / (p * a1)) ((a0 * a4 * a5 + a2 * a1) / a5)
        (p * a1 / a4) (a0 * a4 * a5 / (p * a1)) (a4 * a3 / p)
        a6 a7 a8 a9 a10 a11 := by
  ext j; fin_cases j <;> simp [smallStep_eq, smallSlice6, smallRStep]

lemma smallStep1_of12 {K : Type*} [Field K] (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 p : K) :
    smallStep 1 (of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) p =
      of12 a0 a1 p (a6 * a5 * a7 / (p * a3)) ((a2 * a6 * a7 + a4 * a3) / a7)
        (p * a3 / a6) (a2 * a6 * a7 / (p * a3)) (a6 * a5 / p)
        a8 a9 a10 a11 := by
  ext j; fin_cases j <;> simp [smallStep_eq, smallSlice6, smallRStep]

lemma smallStep2_of12 {K : Type*} [Field K] (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 p : K) :
    smallStep 2 (of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) p =
      of12 a0 a1 a2 a3 p (a8 * a7 * a9 / (p * a5)) ((a4 * a8 * a9 + a6 * a5) / a9)
        (p * a5 / a8) (a4 * a8 * a9 / (p * a5)) (a8 * a7 / p)
        a10 a11 := by
  ext j; fin_cases j <;> simp [smallStep_eq, smallSlice6, smallRStep]

lemma smallStep3_of12 {K : Type*} [Field K] (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 p : K) :
    smallStep 3 (of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) p =
      of12 a0 a1 a2 a3 a4 a5 p (a10 * a9 * a11 / (p * a7)) ((a6 * a10 * a11 + a8 * a7) / a11)
        (p * a7 / a10) (a6 * a10 * a11 / (p * a7)) (a10 * a9 / p) := by
  ext j; fin_cases j <;> simp [smallStep_eq, smallSlice6, smallRStep]

lemma smallSwapPairs0_of12 {K : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : K) :
    smallSwapPairs 0 (of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
      of12 a2 a3 a0 a1 a4 a5 a6 a7 a8 a9 a10 a11 := by
  ext j; fin_cases j <;> rfl

lemma smallSwapPairs1_of12 {K : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : K) :
    smallSwapPairs 1 (of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
      of12 a0 a1 a4 a5 a2 a3 a6 a7 a8 a9 a10 a11 := by
  ext j; fin_cases j <;> rfl

lemma smallSwapPairs2_of12 {K : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : K) :
    smallSwapPairs 2 (of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
      of12 a0 a1 a2 a3 a6 a7 a4 a5 a8 a9 a10 a11 := by
  ext j; fin_cases j <;> rfl

lemma smallSwapPairs3_of12 {K : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : K) :
    smallSwapPairs 3 (of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
      of12 a0 a1 a2 a3 a4 a5 a8 a9 a6 a7 a10 a11 := by
  ext j; fin_cases j <;> rfl

lemma smallSwapPairs4_of12 {K : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : K) :
    smallSwapPairs 4 (of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
      of12 a0 a1 a2 a3 a4 a5 a6 a7 a10 a11 a8 a9 := by
  ext j; fin_cases j <;> rfl

lemma of12_self {K : Type*} (x : Fin 12 → K) :
    of12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) = x := by
  ext j; fin_cases j <;> rfl

/-- Closed formula agreement `smallUpper12 x u = smallUpper12Closed x u`. -/
theorem smallUpper12_eq_closed {K : Type*} [Field K] {x : Fin 12 → K} {u : Fin 4 → K}
    (hx : ∀ i, x i ≠ 0) (hu : ∀ j, u j ≠ 0) :
    smallUpper12 x u = smallUpper12Closed x u := by
  have hx1 := hx 1; have hx3 := hx 3; have hx4 := hx 4; have hx5 := hx 5
  have hx7 := hx 7; have hx8 := hx 8; have hx9 := hx 9; have hx10 := hx 10; have hx11 := hx 11
  have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2; have hu3 := hu 3
  dsimp only [smallUpper12]
  conv_lhs =>
    rw [← of12_self x, smallStep0_of12, smallStep2_of12, smallSwapPairs1_of12,
      smallSwapPairs4_of12, smallStep2_of12, smallStep0_of12, smallSwapPairs2_of12]
  ext j
  fin_cases j <;>
    simp only [smallUpper12Closed, smallP1, smallP2, smallP5, of12_0, of12_1, of12_2, of12_3,
      of12_4, of12_5, of12_6, of12_7, of12_8, of12_9, of12_10, of12_11, Fin.isValue,
      Fin.reduceFinMk] <;>
    field_simp
  ring

/-- Closed formula agreement `smallLower12 x v = smallLower12Closed x v`. -/
theorem smallLower12_eq_closed {K : Type*} [Field K] {x : Fin 12 → K} {v : Fin 4 → K}
    (hx : ∀ i, x i ≠ 0) (hv : ∀ j, v j ≠ 0) (hp2 : smallP2 x ≠ 0) :
    smallLower12 x v = smallLower12Closed x v := by
  have hx1 := hx 1; have hx3 := hx 3; have hx4 := hx 4; have hx5 := hx 5
  have hx7 := hx 7; have hx8 := hx 8; have hx9 := hx 9; have hx10 := hx 10; have hx11 := hx 11
  have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2; have hv3 := hv 3
  have hp2' : x 4 * x 10 * x 11 + x 8 * x 5 ≠ 0 := hp2
  dsimp only [smallLower12]
  conv_lhs =>
    rw [← of12_self x, smallSwapPairs2_of12, smallStep3_of12, smallStep1_of12,
      smallSwapPairs3_of12, smallSwapPairs0_of12, smallStep1_of12, smallStep3_of12]
  ext j
  fin_cases j <;>
    simp only [smallLower12Closed, smallP1, smallP2, smallP5, of12_0, of12_1, of12_2, of12_3,
      of12_4, of12_5, of12_6, of12_7, of12_8, of12_9, of12_10, of12_11, Fin.isValue,
      Fin.reduceFinMk] <;>
    field_simp
  ring

/-- Membership characterization of the upper composite correspondence `smallCPlusOpen K`. -/
theorem mem_smallCPlusOpen_iff {K : Type*} [Field K] {x z : Fin 12 → K} :
    (x, z) ∈ smallCPlusOpen K ↔
      ∃ u : Fin 4 → K, (x, u) ∈ smallUpper12Dom K ∧ z = smallUpper12 x u := by
  constructor
  · rintro ⟨s5, ⟨s4, ⟨s3, ⟨s2, ⟨s1, hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hz⟩
    dsimp only at hs1 hs2 hs3 hs4 hs5 hz
    rcases hs3 with ⟨s2a, hs2a, hs3b⟩
    dsimp only at hs2a hs3b
    rw [mem_smallR12Open_iff 0] at hs1
    rw [mem_smallR12Open_iff 2] at hs2
    rw [mem_smallL12_iff] at hs2a hs3b hz
    rw [mem_smallR12Open_iff 2] at hs4
    rw [mem_smallR12Open_iff 0] at hs5
    rcases hs1 with ⟨hx, hs1_0, hp1, hs1_eq⟩
    rcases hs2 with ⟨hs1_nz, hs2_4, hp3_raw, hs2_eq⟩
    rcases hs4 with ⟨hs3_nz, hs4_4, hp5_raw, hs4_eq⟩
    rcases hs5 with ⟨hs4_nz, hs5_0, hp2_raw, hs5_eq⟩
    simp only [show (0 : Fin 4).val = 0 from rfl, show (2 : Fin 4).val = 2 from rfl,
      Nat.mul_zero, Nat.reduceMul, Nat.reduceAdd,
      Fin.reduceFinMk] at hs1_0 hs1_eq hs2_4 hp3_raw hs2_eq hs4_4 hp5_raw hs4_eq
    simp only [show (0 : Fin 4).val = 0 from rfl, Nat.mul_zero, Nat.zero_add,
      Fin.reduceFinMk] at hs5_0 hp2_raw hs5_eq
    have hx0 := hx 0; have hx1 := hx 1; have hx3 := hx 3; have hx4 := hx 4; have hx5 := hx 5
    have hx7 := hx 7; have hx8 := hx 8; have hx9 := hx 9; have hx10 := hx 10; have hx11 := hx 11
    have hp3 : smallP3 x ≠ 0 := by
      rw [hs1_eq, ← of12_self x, smallStep0_of12] at hp3_raw
      simp only [of12_4, of12_5, of12_6, of12_8, of12_9] at hp3_raw
      have hne : x 4 * smallP3 x / (s1 0 * x 1) ≠ 0 := by
        dsimp only [smallP3]; convert hp3_raw using 1; field_simp
      intro h0; apply hne; rw [h0]; simp
    have hs2_nz : ∀ i, s2 i ≠ 0 := by
      intro i
      rw [hs2_eq, hs1_eq, ← of12_self x, smallStep0_of12, smallStep2_of12]
      fin_cases i
      · exact hs1_0
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx4 hx3) hx5) (mul_ne_zero hs1_0 hx1)
      · exact div_ne_zero hp1 hx5
      · exact div_ne_zero (mul_ne_zero hs1_0 hx1) hx4
      · exact hs2_4
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx8 hx7) hx9)
          (mul_ne_zero hs2_4 (div_ne_zero (mul_ne_zero hx4 hx3) hs1_0))
      · exact div_ne_zero (by
          rw [show (x 0 * x 4 * x 5 / (s1 0 * x 1)) * x 8 * x 9 + x 6 * (x 4 * x 3 / s1 0) =
              x 4 * smallP3 x / (s1 0 * x 1) by dsimp only [smallP3]; field_simp]
          exact div_ne_zero (mul_ne_zero hx4 hp3) (mul_ne_zero hs1_0 hx1)) hx9
      · exact div_ne_zero (mul_ne_zero hs2_4 (div_ne_zero (mul_ne_zero hx4 hx3) hs1_0)) hx8
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hx0 hx4)
          hx5) (mul_ne_zero hs1_0 hx1)) hx8) hx9) (mul_ne_zero hs2_4 (div_ne_zero (mul_ne_zero
          hx4 hx3) hs1_0))
      · exact div_ne_zero (mul_ne_zero hx8 hx7) hs2_4
      · exact hx10
      · exact hx11
    have hp5 : smallP5 x ≠ 0 := by
      rw [hs3b, hs2a, hs2_eq, hs1_eq, ← of12_self x, smallStep0_of12, smallStep2_of12,
        smallSwapPairs1_of12, smallSwapPairs4_of12] at hp5_raw
      simp only [of12_4, of12_5, of12_6, of12_8, of12_9] at hp5_raw
      have hne : smallP5 x / (x 5 * x 9) ≠ 0 := by
        dsimp only [smallP5]; convert hp5_raw using 1; field_simp; ring
      intro h0; apply hne; rw [h0]; simp
    have hp2 : smallP2 x ≠ 0 := by
      rw [hs4_eq, hs3b, hs2a, hs2_eq, hs1_eq, ← of12_self x, smallStep0_of12, smallStep2_of12,
        smallSwapPairs1_of12, smallSwapPairs4_of12, smallStep2_of12] at hp2_raw
      simp only [of12_0, of12_1, of12_2, of12_4, of12_5] at hp2_raw
      have hne : x 4 * s2 4 * x 3 * smallP2 x / (x 8 * s1 0 * x 1) ≠ 0 := by
        dsimp only [smallP2]; convert hp2_raw using 1; field_simp
      intro h0; apply hne; rw [h0]; simp
    let u : Fin 4 → K := ![s1 0, s2 4, s4 4, s5 0]
    refine ⟨u, ⟨hx, fun j ↦ ?_, hp1, hp2, hp3, hp5⟩, ?_⟩
    · fin_cases j <;> assumption
    · dsimp only [smallUpper12]
      rw [hz, hs5_eq, hs4_eq, hs3b, hs2a, hs2_eq, hs1_eq]
      rfl
  · rintro ⟨u, ⟨hx, hu, hp1, hp2, hp3, hp5⟩, rfl⟩
    have hx0 := hx 0; have hx1 := hx 1; have hx3 := hx 3; have hx4 := hx 4
    have hx5 := hx 5; have hx7 := hx 7; have hx8 := hx 8; have hx9 := hx 9
    have hx10 := hx 10; have hx11 := hx 11
    have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2; have hu3 := hu 3
    let s1 := smallStep 0 x (u 0)
    let s2 := smallStep 2 s1 (u 1)
    let s3 := smallSwapPairs 4 (smallSwapPairs 1 s2)
    let s4 := smallStep 2 s3 (u 2)
    let s5 := smallStep 0 s4 (u 3)
    have hs1 : (x, s1) ∈ smallR12Open K 0 := (mem_smallR12Open_iff 0).mpr ⟨hx, hu0, hp1, rfl⟩
    have hs1_nz : ∀ i, s1 i ≠ 0 := fun i ↦ by
      dsimp only [s1]
      rw [← of12_self x, smallStep0_of12]
      fin_cases i
      · exact hu0
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx4 hx3) hx5) (mul_ne_zero hu0 hx1)
      · exact div_ne_zero hp1 hx5
      · exact div_ne_zero (mul_ne_zero hu0 hx1) hx4
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx0 hx4) hx5) (mul_ne_zero hu0 hx1)
      · exact div_ne_zero (mul_ne_zero hx4 hx3) hu0
      · exact hx 6
      · exact hx7
      · exact hx8
      · exact hx9
      · exact hx10
      · exact hx11
    have hs2_det : s1 ⟨4, by decide⟩ * s1 ⟨8, by decide⟩ * s1 ⟨9, by decide⟩ +
        s1 ⟨6, by decide⟩ * s1 ⟨5, by decide⟩ ≠ 0 := by
      have heq : s1 ⟨4, by decide⟩ * s1 ⟨8, by decide⟩ * s1 ⟨9, by decide⟩ +
          s1 ⟨6, by decide⟩ * s1 ⟨5, by decide⟩ = x 4 * smallP3 x / (u 0 * x 1) := by
        dsimp only [s1, smallP3]
        conv_lhs => rw [← of12_self x, smallStep0_of12]
        simp only [of12_4, of12_5, of12_6, of12_8, of12_9, Fin.isValue, Fin.reduceFinMk]
        field_simp
      rw [heq]
      exact div_ne_zero (mul_ne_zero hx4 hp3) (mul_ne_zero hu0 hx1)
    have hs2 : (s1, s2) ∈ smallR12Open K 2 :=
      (mem_smallR12Open_iff 2).mpr ⟨hs1_nz, hu1, hs2_det, rfl⟩
    have hs3 : (s2, s3) ∈ smallL5L2 K := ⟨smallSwapPairs 1 s2, rfl, rfl⟩
    have hs2_nz : ∀ i, s2 i ≠ 0 := fun i ↦ by
      dsimp only [s2, s1]
      rw [← of12_self x, smallStep0_of12, smallStep2_of12]
      fin_cases i
      · exact hu0
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx4 hx3) hx5) (mul_ne_zero hu0 hx1)
      · exact div_ne_zero hp1 hx5
      · exact div_ne_zero (mul_ne_zero hu0 hx1) hx4
      · exact hu1
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx8 hx7) hx9)
          (mul_ne_zero hu1 (div_ne_zero (mul_ne_zero hx4 hx3) hu0))
      · exact div_ne_zero (by
          rw [show (x 0 * x 4 * x 5 / (u 0 * x 1)) * x 8 * x 9 + x 6 * (x 4 * x 3 / u 0) =
              x 4 * smallP3 x / (u 0 * x 1) by dsimp only [smallP3]; field_simp]
          exact div_ne_zero (mul_ne_zero hx4 hp3) (mul_ne_zero hu0 hx1)) hx9
      · exact div_ne_zero (mul_ne_zero hu1 (div_ne_zero (mul_ne_zero hx4 hx3) hu0)) hx8
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hx0 hx4)
          hx5) (mul_ne_zero hu0 hx1)) hx8) hx9) (mul_ne_zero hu1 (div_ne_zero (mul_ne_zero
          hx4 hx3) hu0))
      · exact div_ne_zero (mul_ne_zero hx8 hx7) hu1
      · exact hx10
      · exact hx11
    have hs3_nz : ∀ i, s3 i ≠ 0 :=
      smallSwapPairs_ne_zero 4 (smallSwapPairs_ne_zero 1 hs2_nz)
    have hs4_det : s3 ⟨4, by decide⟩ * s3 ⟨8, by decide⟩ * s3 ⟨9, by decide⟩ +
        s3 ⟨6, by decide⟩ * s3 ⟨5, by decide⟩ ≠ 0 := by
      have heq : s3 ⟨4, by decide⟩ * s3 ⟨8, by decide⟩ * s3 ⟨9, by decide⟩ +
          s3 ⟨6, by decide⟩ * s3 ⟨5, by decide⟩ = smallP5 x / (x 5 * x 9) := by
        dsimp only [s3, s2, s1, smallP5]
        conv_lhs =>
          rw [← of12_self x, smallStep0_of12, smallStep2_of12, smallSwapPairs1_of12,
            smallSwapPairs4_of12]
        simp only [of12_4, of12_5, of12_6, of12_8, of12_9, Fin.isValue, Fin.reduceFinMk]
        field_simp; ring
      rw [heq]
      exact div_ne_zero hp5 (mul_ne_zero hx5 hx9)
    have hs4 : (s3, s4) ∈ smallR12Open K 2 :=
      (mem_smallR12Open_iff 2).mpr ⟨hs3_nz, hu2, hs4_det, rfl⟩
    have hs4_nz : ∀ i, s4 i ≠ 0 := fun i ↦ by
      dsimp only [s4, s3, s2, s1]
      rw [← of12_self x, smallStep0_of12, smallStep2_of12, smallSwapPairs1_of12,
        smallSwapPairs4_of12, smallStep2_of12]
      fin_cases i
      · exact hu0
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx4 hx3) hx5) (mul_ne_zero hu0 hx1)
      · exact hu1
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx8 hx7) hx9)
          (mul_ne_zero hu1 (div_ne_zero (mul_ne_zero hx4 hx3) hu0))
      · exact hu2
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx10
          (div_ne_zero (mul_ne_zero hu1 (div_ne_zero (mul_ne_zero hx4 hx3) hu0)) hx8)) hx11)
          (mul_ne_zero hu2 (div_ne_zero (mul_ne_zero hu0 hx1) hx4))
      · exact div_ne_zero (by
          have : (x 0 * x 4 * x 5 + x 2 * x 1) / x 5 * x 10 * x 11 +
              ((x 0 * x 4 * x 5 / (u 0 * x 1)) * x 8 * x 9 + x 6 * (x 4 * x 3 / u 0)) / x 9 *
                (u 0 * x 1 / x 4) =
              smallP5 x / (x 5 * x 9) := by
            dsimp only [smallP5]; field_simp; ring
          rw [this]; exact div_ne_zero hp5 (mul_ne_zero hx5 hx9)) hx11
      · exact div_ne_zero (mul_ne_zero hu2 (div_ne_zero (mul_ne_zero hu0 hx1) hx4)) hx10
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hp1 hx5) hx10) hx11)
          (mul_ne_zero hu2 (div_ne_zero (mul_ne_zero hu0 hx1) hx4))
      · exact div_ne_zero (mul_ne_zero hx10
          (div_ne_zero (mul_ne_zero hu1 (div_ne_zero (mul_ne_zero hx4 hx3) hu0)) hx8)) hu2
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hx0 hx4)
          hx5) (mul_ne_zero hu0 hx1)) hx8) hx9) (mul_ne_zero hu1 (div_ne_zero (mul_ne_zero
          hx4 hx3) hu0))
      · exact div_ne_zero (mul_ne_zero hx8 hx7) hu1
    have hs5_det : s4 ⟨0, by decide⟩ * s4 ⟨4, by decide⟩ * s4 ⟨5, by decide⟩ +
        s4 ⟨2, by decide⟩ * s4 ⟨1, by decide⟩ ≠ 0 := by
      have heq : s4 ⟨0, by decide⟩ * s4 ⟨4, by decide⟩ * s4 ⟨5, by decide⟩ +
          s4 ⟨2, by decide⟩ * s4 ⟨1, by decide⟩ =
          x 4 * u 1 * x 3 * smallP2 x / (x 8 * u 0 * x 1) := by
        dsimp only [s4, s3, s2, s1, smallP2]
        conv_lhs =>
          rw [← of12_self x, smallStep0_of12, smallStep2_of12, smallSwapPairs1_of12,
            smallSwapPairs4_of12, smallStep2_of12]
        simp only [of12_0, of12_1, of12_2, of12_4, of12_5, Fin.isValue, Fin.reduceFinMk]
        field_simp
      rw [heq]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx4 hu1) hx3) hp2)
        (mul_ne_zero (mul_ne_zero hx8 hu0) hx1)
    have hs5 : (s4, s5) ∈ smallR12Open K 0 :=
      (mem_smallR12Open_iff 0).mpr ⟨hs4_nz, hu3, hs5_det, rfl⟩
    exact ⟨s5, ⟨s4, ⟨s3, ⟨s2, ⟨s1, hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, rfl⟩

/-- Coordinate permutation on `Fin 12` underlying `smallSwapPairs i`. -/
def smallSwapPairsEquiv (i : Fin 5) : Fin 12 ≃ Fin 12 where
  toFun j :=
    if _ : j.val = 2 * i.val then ⟨2 * i.val + 2, by omega⟩
    else if _ : j.val = 2 * i.val + 1 then ⟨2 * i.val + 3, by omega⟩
    else if _ : j.val = 2 * i.val + 2 then ⟨2 * i.val, by omega⟩
    else if _ : j.val = 2 * i.val + 3 then ⟨2 * i.val + 1, by omega⟩
    else j
  invFun j :=
    if _ : j.val = 2 * i.val then ⟨2 * i.val + 2, by omega⟩
    else if _ : j.val = 2 * i.val + 1 then ⟨2 * i.val + 3, by omega⟩
    else if _ : j.val = 2 * i.val + 2 then ⟨2 * i.val, by omega⟩
    else if _ : j.val = 2 * i.val + 3 then ⟨2 * i.val + 1, by omega⟩
    else j
  left_inv j := by fin_cases i <;> fin_cases j <;> decide
  right_inv j := by fin_cases i <;> fin_cases j <;> decide

@[simp]
theorem smallSwapPairs_involutive {K : Type*} (i : Fin 5) (x : Fin 12 → K) :
    smallSwapPairs i (smallSwapPairs i x) = x := by
  have hcomp : ∀ y : Fin 12 → K, smallSwapPairs i y = y ∘ smallSwapPairsEquiv i := fun y ↦ by
    ext j
    dsimp only [smallSwapPairs, Function.comp_apply, smallSwapPairsEquiv, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  rw [hcomp, hcomp]
  ext j
  simp only [Function.comp_apply]
  exact congrArg x ((smallSwapPairsEquiv i).left_inv j)

lemma smallL12_eq_graph (K : Type*) (i : Fin 5) :
    smallL12 K i = {p : (Fin 12 → K) × (Fin 12 → K) | p.2 = p.1 ∘ smallSwapPairsEquiv i} := by
  ext ⟨x, y⟩
  simp only [mem_smallL12_iff, Set.mem_ofPred_eq]
  have hcomp : smallSwapPairs i x = x ∘ smallSwapPairsEquiv i := by
    ext j
    dsimp only [smallSwapPairs, Function.comp_apply, smallSwapPairsEquiv, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  rw [hcomp]

/-- Every elementary swap correspondence `smallL12 K i` is a good affine correspondence. -/
theorem isGoodAffineCorr_smallL12 (K : Type*) [Field K] (i : Fin 5) :
    IsGoodAffineCorr K (smallL12 K i) := by
  rw [smallL12_eq_graph]
  exact isGoodAffineCorr_of_equiv (smallSwapPairsEquiv i)

private def smallR12Back {K : Type*} [Field K] (k : Fin 4) (y : Fin 12 → K) : Fin 12 → K :=
  fun j ↦
    if _ : 2 * k.val ≤ j.val ∧ j.val < 2 * k.val + 6 then
      let s := smallSlice6 k y
      of6 (s 3 * s 4 * s 5 / s 1) 1 ((s 2 * s 1 - s 0 * s 4 * s 5) / s 5)
        (s 3 * s 5) (s 0 / s 3) (s 1 / s 5) ⟨j.val - 2 * k.val, by omega⟩
    else y j

/-- Over any infinite field `K`, every elementary correspondence `smallR12Open K k` is a good
affine correspondence. -/
theorem isGoodAffineCorr_smallR12Open (K : Type*) [Field K] [Infinite K] (k : Fin 4) :
    IsGoodAffineCorr K (smallR12Open K k) := by
  let X := MvPolynomial.X (R := K) (σ := Fin 12)
  let U : Set (Fin 12 → K) :=
    {x | (∀ i, x i ≠ 0) ∧
      x ⟨2 * k.val, by omega⟩ * x ⟨2 * k.val + 4, by omega⟩ * x ⟨2 * k.val + 5, by omega⟩ +
        x ⟨2 * k.val + 2, by omega⟩ * x ⟨2 * k.val + 1, by omega⟩ ≠ 0}
  let V : Set (Fin 12 → K) :=
    {y | (∀ i, y i ≠ 0) ∧
      y ⟨2 * k.val + 2, by omega⟩ * y ⟨2 * k.val + 1, by omega⟩ -
        y ⟨2 * k.val, by omega⟩ * y ⟨2 * k.val + 4, by omega⟩ * y ⟨2 * k.val + 5, by omega⟩ ≠ 0}
  have hU_open : @IsOpen (Fin 12 → K) (affineZariskiTopology K (Fin 12)) U := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 12, X i) *
        (X ⟨2 * k.val, by omega⟩ * X ⟨2 * k.val + 4, by omega⟩ * X ⟨2 * k.val + 5, by omega⟩ +
          X ⟨2 * k.val + 2, by omega⟩ * X ⟨2 * k.val + 1, by omega⟩)) using 1
    ext x; simp [U, X, Finset.prod_ne_zero_iff]
  have hV_open : @IsOpen (Fin 12 → K) (affineZariskiTopology K (Fin 12)) V := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 12, X i) *
        (X ⟨2 * k.val + 2, by omega⟩ * X ⟨2 * k.val + 1, by omega⟩ -
          X ⟨2 * k.val, by omega⟩ * X ⟨2 * k.val + 4, by omega⟩ * X ⟨2 * k.val + 5, by omega⟩))
      using 1
    ext y; simp [V, X, Finset.prod_ne_zero_iff]
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_neg_one K
  have hU_ne : U.Nonempty := by
    let x : Fin 12 → K := fun j ↦ if j.val = 2 * k.val + 2 then t else 1
    refine ⟨x, fun i ↦ by dsimp [x]; split_ifs <;> simp [ht0], ?_⟩
    have h0 : x ⟨2 * k.val, by omega⟩ = 1 := by simp [x]
    have h1 : x ⟨2 * k.val + 1, by omega⟩ = 1 := by simp [x]
    have h2 : x ⟨2 * k.val + 2, by omega⟩ = t := by simp [x]
    have h4 : x ⟨2 * k.val + 4, by omega⟩ = 1 := by simp [x]
    have h5 : x ⟨2 * k.val + 5, by omega⟩ = 1 := by simp [x]
    rw [h0, h1, h2, h4, h5]
    exact fun h ↦ ht1 (by linear_combination h)
  obtain ⟨s, hs⟩ := by
    classical
    exact Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  rcases hs with ⟨hs0, hs1⟩
  have hV_ne : V.Nonempty := by
    let y : Fin 12 → K := fun j ↦ if j.val = 2 * k.val + 2 then s else 1
    refine ⟨y, fun i ↦ by dsimp [y]; split_ifs <;> simp [hs0], ?_⟩
    have h0 : y ⟨2 * k.val, by omega⟩ = 1 := by simp [y]
    have h1 : y ⟨2 * k.val + 1, by omega⟩ = 1 := by simp [y]
    have h2 : y ⟨2 * k.val + 2, by omega⟩ = s := by simp [y]
    have h4 : y ⟨2 * k.val + 4, by omega⟩ = 1 := by simp [y]
    have h5 : y ⟨2 * k.val + 5, by omega⟩ = 1 := by simp [y]
    rw [h0, h1, h2, h4, h5]
    exact fun h ↦ hs1 (by linear_combination h)
  refine ⟨⟨U, hU_open, hU_ne, fun x ⟨hx, hdet⟩ ↦ ?_⟩,
    ⟨V, hV_open, hV_ne, fun y ⟨hy, hdet⟩ ↦ ?_⟩⟩
  · refine ⟨(x, smallStep k x 1), (mem_smallR12Open_iff k).mpr ?_, rfl⟩
    have e0 : smallStep k x 1 ⟨2 * k.val, by omega⟩ = 1 := by
      rw [smallStep_eq]
      split_ifs with h
      · have hidx : (⟨(2 * k.val : ℕ) - 2 * k.val, by omega⟩ : Fin 6) = 0 :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; rfl
      · exfalso; apply h; dsimp; omega
    rw [e0]
    exact ⟨hx, one_ne_zero, hdet, rfl⟩
  · have hslice_R : (smallSlice6 k (smallR12Back k y), smallSlice6 k y) ∈ SmallR K := by
      rw [mem_smallR_iff]
      have hs : smallSlice6 k (smallR12Back k y) =
          of6 (smallSlice6 k y 3 * smallSlice6 k y 4 * smallSlice6 k y 5 / smallSlice6 k y 1) 1
            ((smallSlice6 k y 2 * smallSlice6 k y 1 -
              smallSlice6 k y 0 * smallSlice6 k y 4 * smallSlice6 k y 5) / smallSlice6 k y 5)
            (smallSlice6 k y 3 * smallSlice6 k y 5) (smallSlice6 k y 0 / smallSlice6 k y 3)
            (smallSlice6 k y 1 / smallSlice6 k y 5) := by
        ext i
        fin_cases k <;> fin_cases i <;> dsimp [smallSlice6, smallR12Back]
      rw [hs]
      have hy1 : smallSlice6 k y 1 ≠ 0 := hy _
      have hy3 : smallSlice6 k y 3 ≠ 0 := hy _
      have hy5 : smallSlice6 k y 5 ≠ 0 := hy _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5] <;>
        field_simp
      ring
    have hout : ∀ j : Fin 12, ¬ (2 * k.val ≤ j.val ∧ j.val < 2 * k.val + 6) →
        smallR12Back k y j = y j := fun j hj ↦ by
      dsimp only [smallR12Back]
      rw [dite_eq_right_iff]
      exact fun h ↦ absurd h hj
    have hback_nz : ∀ j : Fin 12, smallR12Back k y j ≠ 0 := by
      intro j
      rw [smallR12Back]
      split_ifs with h
      · have hslice_nz : ∀ m : Fin 6,
            of6 (smallSlice6 k y 3 * smallSlice6 k y 4 * smallSlice6 k y 5 / smallSlice6 k y 1) 1
              ((smallSlice6 k y 2 * smallSlice6 k y 1 -
                smallSlice6 k y 0 * smallSlice6 k y 4 * smallSlice6 k y 5) / smallSlice6 k y 5)
              (smallSlice6 k y 3 * smallSlice6 k y 5) (smallSlice6 k y 0 / smallSlice6 k y 3)
              (smallSlice6 k y 1 / smallSlice6 k y 5) m ≠ 0 := by
          intro m
          fin_cases m <;>
            simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5, Fin.isValue, Fin.reduceFinMk]
          · exact div_ne_zero (mul_ne_zero (mul_ne_zero (hy _) (hy _)) (hy _)) (hy _)
          · exact one_ne_zero
          · exact div_ne_zero hdet (hy _)
          · exact mul_ne_zero (hy _) (hy _)
          · exact div_ne_zero (hy _) (hy _)
          · exact div_ne_zero (hy _) (hy _)
        exact hslice_nz ⟨j.val - 2 * k.val, by omega⟩
      · exact hy j
    exact ⟨(smallR12Back k y, y),
      ⟨⟨hslice_R, fun m ↦ by fin_cases m <;> exact hback_nz _,
        fun m ↦ by fin_cases m <;> exact hy _⟩, hout, hback_nz, hy⟩, rfl⟩

end Sonnet12Section

/-! ### 3. Quasi-Inverse Correspondence $S$ and $SR = \mathrm{Id}$ (§7.26, L2174–2206) -/

section SmallQuasiInverse

/-- Elementary update map for the quasi-inverse correspondence `S` (`L2179–2182`). -/
def smallSStep {K : Type*} [Field K] (x : Fin 6 → K) (p : K) : Fin 6 → K :=
  of6 p (x 4 * x 3 * x 5 / (p * x 1)) ((-x 0 * x 4 * x 5 + x 2 * x 1) / x 5)
    (p * x 1 / x 4) (x 0 * x 4 * x 5 / (p * x 1)) (x 4 * x 3 / p)

/-- Definitional formula for `smallSStep`. -/
theorem smallSStep_def {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallSStep x p =
      of6 p (x 4 * x 3 * x 5 / (p * x 1)) ((-x 0 * x 4 * x 5 + x 2 * x 1) / x 5)
        (p * x 1 / x 4) (x 0 * x 4 * x 5 / (p * x 1)) (x 4 * x 3 / p) :=
  rfl

@[simp] theorem smallSStep_0 {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallSStep x p 0 = p := rfl
@[simp] theorem smallSStep_1 {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallSStep x p 1 = x 4 * x 3 * x 5 / (p * x 1) := rfl
@[simp] theorem smallSStep_2 {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallSStep x p 2 = (-x 0 * x 4 * x 5 + x 2 * x 1) / x 5 := rfl
@[simp] theorem smallSStep_3 {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallSStep x p 3 = p * x 1 / x 4 := rfl
@[simp] theorem smallSStep_4 {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallSStep x p 4 = x 0 * x 4 * x 5 / (p * x 1) := rfl
@[simp] theorem smallSStep_5 {K : Type*} [Field K] (x : Fin 6 → K) (p : K) :
    smallSStep x p 5 = x 4 * x 3 / p := rfl

/-- Open quasi-inverse correspondence `smallSOpen K ⊂ (Fin 6 → K) × (Fin 6 → K)` (`L2177–2184`). -/
def smallSOpen (K : Type*) [Field K] : Set ((Fin 6 → K) × (Fin 6 → K)) :=
  {q | (∀ i, q.1 i ≠ 0) ∧ (∀ i, q.2 i ≠ 0) ∧ q.2 = smallSStep q.1 (q.2 0)}

/-- Over any infinite field `K`, `smallSOpen K` is a good affine correspondence. -/
theorem isGoodAffineCorr_smallSOpen (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (smallSOpen K) := by
  let X := MvPolynomial.X (R := K) (σ := Fin 6)
  let U : Set (Fin 6 → K) := {x | (∀ i, x i ≠ 0) ∧ -x 0 * x 4 * x 5 + x 2 * x 1 ≠ 0}
  let V : Set (Fin 6 → K) := {y | (∀ i, y i ≠ 0) ∧ y 2 * y 1 + y 0 * y 4 * y 5 ≠ 0}
  have hU_open : @IsOpen (Fin 6 → K) (affineZariskiTopology K (Fin 6)) U := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 6, X i) * (-X 0 * X 4 * X 5 + X 2 * X 1)) using 1
    ext x; simp [U, X, Finset.prod_ne_zero_iff]
  have hV_open : @IsOpen (Fin 6 → K) (affineZariskiTopology K (Fin 6)) V := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 6, X i) * (X 2 * X 1 + X 0 * X 4 * X 5)) using 1
    ext y; simp [V, X, Finset.prod_ne_zero_iff]
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_neg_one K
  obtain ⟨s, hs⟩ := by
    classical
    exact Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  rcases hs with ⟨hs0, hs1⟩
  have hU_ne : U.Nonempty := by
    refine ⟨of6 1 1 s 1 1 1, fun i ↦ by fin_cases i <;> simp [hs0], ?_⟩
    simp only [of6_0, of6_1, of6_2, of6_4, of6_5]
    exact fun h ↦ hs1 (by linear_combination h)
  have hV_ne : V.Nonempty := by
    refine ⟨of6 1 1 t 1 1 1, fun i ↦ by fin_cases i <;> simp [ht0], ?_⟩
    simp only [of6_0, of6_1, of6_2, of6_4, of6_5]
    exact fun h ↦ ht1 (by linear_combination h)
  refine ⟨⟨U, hU_open, hU_ne, fun x ⟨hx, hdet⟩ ↦ ?_⟩,
    ⟨V, hV_open, hV_ne, fun y ⟨hy, hdet⟩ ↦ ?_⟩⟩
  · refine ⟨(x, smallSStep x 1), ⟨hx, fun i ↦ ?_, rfl⟩, rfl⟩
    fin_cases i <;> simp only [smallSStep]
    · exact one_ne_zero
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (hx 4) (hx 3)) (hx 5))
        (mul_ne_zero one_ne_zero (hx 1))
    · exact div_ne_zero hdet (hx 5)
    · exact div_ne_zero (mul_ne_zero one_ne_zero (hx 1)) (hx 4)
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (hx 0) (hx 4)) (hx 5))
        (mul_ne_zero one_ne_zero (hx 1))
    · exact div_ne_zero (mul_ne_zero (hx 4) (hx 3)) one_ne_zero
  · have hy0 := hy 0; have hy1 := hy 1; have hy3 := hy 3; have hy4 := hy 4; have hy5 := hy 5
    let x : Fin 6 → K :=
      of6 (y 3 * y 4 * y 5 / y 1) 1 ((y 2 * y 1 + y 0 * y 4 * y 5) / y 5)
        (y 3 * y 5) (y 0 / y 3) (y 1 / y 5)
    have hx_nz : ∀ i, x i ≠ 0 := fun i ↦ by
      fin_cases i <;> simp only [x]
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hy3 hy4) hy5) hy1
      · exact one_ne_zero
      · exact div_ne_zero hdet hy5
      · exact mul_ne_zero hy3 hy5
      · exact div_ne_zero hy0 hy3
      · exact div_ne_zero hy1 hy5
    refine ⟨(x, y), ⟨hx_nz, hy, ?_⟩, rfl⟩
    ext i
    fin_cases i <;>
      simp only [smallSStep, x, of6_0, of6_1, of6_2, of6_3, of6_4, of6_5,
        Fin.isValue, Fin.reduceFinMk] <;>
      field_simp
    ring

/-- **Repaired Proposition (§7.26, `L2195–2198`)**: explicit composition formula for
`SR = smallSOpen ∘ SmallROpen` (fixing the `a₂ b₁ / b₃` typo in `L2196` to `a₂`). -/
theorem smallS_comp_smallR_eq {K : Type*} [Field K] {x y z : Fin 6 → K}
    (hR : (x, y) ∈ SmallROpen K) (hS : (y, z) ∈ smallSOpen K) :
    z = of6 (z 0) (x 0 * x 1 / z 0) (x 2) (z 0 * x 3 / x 0)
      (x 0 * x 4 / z 0) (x 0 * x 5 / z 0) := by
  have hx := hR.2.1
  have hy := hR.2.2
  have hz := hS.2.1
  have hz_eq : z = smallSStep y (z 0) := hS.2.2
  rw [smallROpen_eq_image_smallRParam] at hR
  obtain ⟨u, -, huv⟩ := hR
  have hy_step : y = smallRStep x (y 0) := by
    have hx' : (fun i ↦ u i.castSucc) = x := congrArg Prod.fst huv
    have hy' : smallRStep (fun i ↦ u i.castSucc) (u 6) = y := congrArg Prod.snd huv
    have hu6 : u 6 = y 0 :=
      (smallRStep_0 (fun i ↦ u i.castSucc) (u 6)).symm.trans (congrFun hy' 0)
    conv_lhs => rw [← hy', hx', hu6]
  have hx0 := hx 0; have hx1 := hx 1; have hx3 := hx 3; have hx4 := hx 4; have hx5 := hx 5
  have hy0 := hy 0; have hz0 := hz 0
  rw [hz_eq, hy_step]
  ext i
  fin_cases i <;>
    simp only [smallSStep, smallRStep, of6_0, of6_1, of6_2, of6_3, of6_4, of6_5,
      Fin.isValue, Fin.reduceFinMk] <;>
    field_simp
  ring

/-- **Repaired Corollary (§7.26, `L2199`)**: specializing only `a''₁ = a₁` (`z 0 = x 0`) already
reduces `SR` to the identity map (without needing `b₁ = b₃`). -/
theorem smallS_comp_smallR_id {K : Type*} [Field K] {x y z : Fin 6 → K}
    (hR : (x, y) ∈ SmallROpen K) (hS : (y, z) ∈ smallSOpen K)
    (hz0 : z 0 = x 0) : z = x := by
  rw [smallS_comp_smallR_eq hR hS, hz0]
  have hx0 := hR.2.1 0
  ext i
  fin_cases i <;>
    simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5, Fin.isValue, Fin.reduceFinMk] <;>
    field_simp

end SmallQuasiInverse

end Papers.arxiv_2601_18039
