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

public import Papers.arxiv_2601_18039.Combinatorics
public import Papers.arxiv_2601_18039.MatrixEmbed
public import Papers.arxiv_2601_18039.SmallerCorrespondence
public import Papers.arxiv_2601_18039.TripleOperation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Very Small $R$-Matrix ($b = 1$ Specialization) and Its Sonnet Equation (§8)

This module formalizes Section 8 (`bz-wronskians6.tex:2208-2451`, and the $b = 1$ remark from
Section 7.26, `L2203–2206`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Matrix & $R$-matrix (`L2213–2250`)**: The $b = 1$ matrix $A(a) = \begin{pmatrix} a & 1 \\
   1 & 0 \end{pmatrix}$ (`verySmallMat`), its $121$ and $212$ triple products, the polynomial
   $R$-matrix `(a₁, a₂, a₃) ↦ (a₃, a₁ a₃ + a₂, a₁)` (`verySmallR`), its inverse `verySmallRInv`,
   and specialization from `SmallROpen` and `smallSOpen`.
2. **Upper and lower roads on $\mathbb{A}^6$ (`L2251–2450`)**: All elementary $R(k)$ and $L(i)$
   maps, all intermediate compositions along the upper path `C_+^{mm}` and lower path `C_6^{mm}`,
   exact agreement `verySmallUpper_eq_verySmallLower` over any commutative ring, `IsGoodAffineCorr`
   for elementary step graphs, and the resulting `SonnetEquation CorrSpace` and
   `TetrahedronEquation CorrSpace` functors.

## Main declarations

* `Papers.arxiv_2601_18039.verySmallMat`, `verySmallTriple121`, `verySmallTriple212`.
* `Papers.arxiv_2601_18039.verySmallR`, `verySmallRInv`, `verySmallR_triple_iff`,
  `verySmallRInv_comp_verySmallR`, `verySmallR_comp_verySmallRInv`,
  `smallROpen_b_one_iff_verySmallR`, `smallSOpen_b_one_iff_verySmallRInv`.
* `Papers.arxiv_2601_18039.verySmallR6`, `verySmallR6Inv`, `verySmallL6`, `verySmallUpper`,
  `verySmallLower`, `verySmallUpper_eq_verySmallLower`, `isGoodAffineCorr_verySmallR6`,
  `isGoodAffineCorr_verySmallL6`, `verySmallSonnetFunctor`, `verySmallTetrahedronFunctor`.

## Source correspondence

* Section 7.26 (`bz-wronskians6.tex:2203-2206`) and Section 8 (`bz-wronskians6.tex:2208-2451`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open CategoryTheory Matrix

/-! ### 1. The Very Small Matrix, $R$-Matrix, and Its Inverse (§8.1, §7.26 b=1) -/

section VerySmallBase

/-- The $b = 1$ matrix $A(a) = \begin{pmatrix} a & 1 \\ 1 & 0 \end{pmatrix}$ (`L2215–2219`). -/
def verySmallMat {K : Type*} [CommRing K] (a : K) : Matrix (Fin 2) (Fin 2) K :=
  matABC a 1 1

/-- Explicit $121$ triple product $A(a_1)_1 A(a_2)_2 A(a_3)_1$ (`L2222–2227`). -/
theorem verySmallTriple121 {K : Type*} [CommRing K] (a₁ a₂ a₃ : K) :
    phiEmbed 3 0 (verySmallMat a₁) * phiEmbed 3 1 (verySmallMat a₂) *
        phiEmbed 3 0 (verySmallMat a₃) =
      !![a₁ * a₃ + a₂, a₁, 1;
         a₃, 1, 0;
         1, 0, 0] := by
  simpa [verySmallMat] using triple121 a₁ 1 1 a₂ 1 1 a₃ 1 1

/-- Explicit $212$ triple product $A(a_1)_2 A(a_2)_1 A(a_3)_2$ (`L2231–2236`). -/
theorem verySmallTriple212 {K : Type*} [CommRing K] (a₁ a₂ a₃ : K) :
    phiEmbed 3 1 (verySmallMat a₁) * phiEmbed 3 0 (verySmallMat a₂) *
        phiEmbed 3 1 (verySmallMat a₃) =
      !![a₂, a₃, 1;
         a₁, 1, 0;
         1, 0, 0] := by
  simpa [verySmallMat] using triple212 a₁ 1 1 a₂ 1 1 a₃ 1 1

/-- The polynomial very small $R$-matrix $\mathbf{R}(a_1, a_2, a_3) = (a_3, a_1 a_3 + a_2, a_1)$
(`L2244`). -/
def verySmallR {K : Type*} [CommRing K] (a : Fin 3 → K) : Fin 3 → K :=
  ![a 2, a 0 * a 2 + a 1, a 0]

/-- Inverse of the very small $R$-matrix: `(a₁, a₂, a₃) ↦ (a₃, -a₁ a₃ + a₂, a₁)` (`L2248`). -/
def verySmallRInv {K : Type*} [CommRing K] (a : Fin 3 → K) : Fin 3 → K :=
  ![a 2, -a 0 * a 2 + a 1, a 0]

/-- Uniqueness characterization: `A(a₁)₁ A(a₂)₂ A(a₃)₁ = A(b₁)₂ A(b₂)₁ A(b₃)₂` iff
`b = verySmallR a` (`L2238–2245`). -/
theorem verySmallR_triple_iff {K : Type*} [CommRing K] (a b : Fin 3 → K) :
    phiEmbed 3 0 (verySmallMat (a 0)) * phiEmbed 3 1 (verySmallMat (a 1)) *
        phiEmbed 3 0 (verySmallMat (a 2)) =
      phiEmbed 3 1 (verySmallMat (b 0)) * phiEmbed 3 0 (verySmallMat (b 1)) *
        phiEmbed 3 1 (verySmallMat (b 2)) ↔
      b = verySmallR a := by
  rw [verySmallTriple121, verySmallTriple212]
  constructor
  · intro h
    ext i
    fin_cases i
    · simpa [verySmallR] using (congrFun (congrFun h 1) 0).symm
    · simpa [verySmallR] using (congrFun (congrFun h 0) 0).symm
    · simpa [verySmallR] using (congrFun (congrFun h 0) 1).symm
  · rintro rfl
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [verySmallR]

/-- Left-inverse identity `verySmallRInv (verySmallR a) = a` (`L2246–2249`). -/
@[simp]
theorem verySmallRInv_comp_verySmallR {K : Type*} [CommRing K] (a : Fin 3 → K) :
    verySmallRInv (verySmallR a) = a := by
  ext i
  fin_cases i <;> simp [verySmallR, verySmallRInv]; ring

/-- Right-inverse identity `verySmallR (verySmallRInv a) = a` (`L2246–2249`). -/
@[simp]
theorem verySmallR_comp_verySmallRInv {K : Type*} [CommRing K] (a : Fin 3 → K) :
    verySmallR (verySmallRInv a) = a := by
  ext i
  fin_cases i <;> simp [verySmallR, verySmallRInv]; ring

/-- Specialization of `SmallROpen` at $b_i = b'_i = 1$ yields `verySmallR` (`L2171–2172`). -/
theorem smallROpen_b_one_iff_verySmallR {K : Type*} [Field K] (a b : Fin 3 → K) :
    (of6 (a 0) 1 (a 1) 1 (a 2) 1, of6 (b 0) 1 (b 1) 1 (b 2) 1) ∈ SmallROpen K ↔
      (∀ i, a i ≠ 0) ∧ a 0 * a 2 + a 1 ≠ 0 ∧ b = verySmallR a := by
  constructor
  · rintro ⟨hR, ha6, hb6⟩
    have ha : ∀ i, a i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact ha6 0
      · exact ha6 2
      · exact ha6 4
    rw [mem_smallR_iff] at hR
    have hb : b = verySmallR a := by
      ext i
      fin_cases i
      · have h := hR.2.2.2.1.symm
        simp only [of6_0, of6_1, of6_3, of6_4, inv_one, one_mul, mul_one] at h
        exact h
      · have h := hR.1.symm
        simp only [of6_0, of6_1, of6_2, of6_4, of6_5, inv_one, one_mul, mul_one] at h
        exact h
      · have h := hR.2.1.symm
        simp only [of6_0, of6_3, of6_4, of6_5, one_mul, mul_one] at h
        exact h
    refine ⟨ha, ?_, hb⟩
    have h1 := hb6 2
    rw [hb] at h1
    simpa [verySmallR] using h1
  · rintro ⟨ha, hsum, rfl⟩
    refine ⟨mem_smallR_iff.mpr ?_, fun i ↦ by fin_cases i <;> simp [ha],
      fun i ↦ by fin_cases i <;> simp [verySmallR, ha, hsum]⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [verySmallR]

/-- Specialization of `smallSOpen` at $b_i = b'_i = 1$ yields `verySmallRInv` (`L2203–2206`). -/
theorem smallSOpen_b_one_iff_verySmallRInv {K : Type*} [Field K] (a b : Fin 3 → K) :
    (of6 (a 0) 1 (a 1) 1 (a 2) 1, of6 (b 0) 1 (b 1) 1 (b 2) 1) ∈ smallSOpen K ↔
      (∀ i, a i ≠ 0) ∧ -a 0 * a 2 + a 1 ≠ 0 ∧ b = verySmallRInv a := by
  constructor
  · rintro ⟨ha6, hb6, hstep⟩
    have ha : ∀ i, a i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact ha6 0
      · exact ha6 2
      · exact ha6 4
    have hb0 : b 0 = a 2 := by
      have h3 := congrFun hstep 3
      simp only [smallSStep_3, of6_0, of6_1, of6_3, of6_4, mul_one] at h3
      exact ((eq_div_iff (ha 2)).mp h3).symm.trans (one_mul (a 2))
    have hb : b = verySmallRInv a := by
      ext i
      fin_cases i
      · exact hb0
      · have h2 := congrFun hstep 2
        simpa [smallSStep_2, verySmallRInv] using h2
      · have h4 := congrFun hstep 4
        simp only [smallSStep_4, of6_0, of6_1, of6_4, of6_5, mul_one] at h4
        rw [hb0, mul_div_cancel_right₀ _ (ha 2)] at h4
        exact h4
    refine ⟨ha, ?_, hb⟩
    have h1 := hb6 2
    rw [hb] at h1
    simpa [verySmallRInv] using h1
  · rintro ⟨ha, hsum, rfl⟩
    have ha2 := ha 2
    refine ⟨fun i ↦ by fin_cases i <;> simp [ha],
      fun i ↦ by fin_cases i <;> simp [verySmallRInv, ha, -neg_mul, hsum], ?_⟩
    ext i
    fin_cases i <;> simp [smallSStep_0, smallSStep_1, smallSStep_2, smallSStep_3, smallSStep_4,
      smallSStep_5, verySmallRInv] <;> field_simp

end VerySmallBase

/-! ### 2. Sonnet Equations on $\mathbb{A}^6$ (`§8.2–8.12`, L2251–2450) -/

section VerySmallSonnet

/-- Elementary map $\mathbf{R}(k + 1)$ (`k : Fin 4`) acting on `(k, k + 1, k + 2)` in `Fin 6 → K`
(`L2256–2270`, `L2356–2368`). -/
def verySmallR6 {K : Type*} [CommRing K] (k : Fin 4) (a : Fin 6 → K) : Fin 6 → K :=
  fun j ↦
    if j.val = k.val then a ⟨k.val + 2, by omega⟩
    else if j.val = k.val + 1 then
      a ⟨k.val, by omega⟩ * a ⟨k.val + 2, by omega⟩ + a ⟨k.val + 1, by omega⟩
    else if j.val = k.val + 2 then a ⟨k.val, by omega⟩
    else a j

/-- Elementary transposition $\mathbf{L}(i + 1)$ (`i : Fin 5`) swapping `i` and `i + 1` in
`Fin 6 → K` (`L2282`, `L2323`, `L2382`, `L2425`). -/
def verySmallL6 {K : Type*} (i : Fin 5) (a : Fin 6 → K) : Fin 6 → K :=
  a ∘ Equiv.swap i.castSucc i.succ

private lemma verySmallR6_0 {K : Type*} [CommRing K] (a0 a1 a2 a3 a4 a5 : K) :
    verySmallR6 0 ![a0, a1, a2, a3, a4, a5] = ![a2, a0 * a2 + a1, a0, a3, a4, a5] := by
  ext j; fin_cases j <;> simp [verySmallR6]

private lemma verySmallR6_1 {K : Type*} [CommRing K] (a0 a1 a2 a3 a4 a5 : K) :
    verySmallR6 1 ![a0, a1, a2, a3, a4, a5] = ![a0, a3, a1 * a3 + a2, a1, a4, a5] := by
  ext j; fin_cases j <;> simp [verySmallR6]

private lemma verySmallR6_2 {K : Type*} [CommRing K] (a0 a1 a2 a3 a4 a5 : K) :
    verySmallR6 2 ![a0, a1, a2, a3, a4, a5] = ![a0, a1, a4, a2 * a4 + a3, a2, a5] := by
  ext j; fin_cases j <;> simp [verySmallR6]

private lemma verySmallR6_3 {K : Type*} [CommRing K] (a0 a1 a2 a3 a4 a5 : K) :
    verySmallR6 3 ![a0, a1, a2, a3, a4, a5] = ![a0, a1, a2, a5, a3 * a5 + a4, a3] := by
  ext j; fin_cases j <;> simp [verySmallR6]

private lemma verySmallL6_0 {K : Type*} (a0 a1 a2 a3 a4 a5 : K) :
    verySmallL6 0 ![a0, a1, a2, a3, a4, a5] = ![a1, a0, a2, a3, a4, a5] := by
  ext j; fin_cases j <;> rfl

private lemma verySmallL6_1 {K : Type*} (a0 a1 a2 a3 a4 a5 : K) :
    verySmallL6 1 ![a0, a1, a2, a3, a4, a5] = ![a0, a2, a1, a3, a4, a5] := by
  ext j; fin_cases j <;> rfl

private lemma verySmallL6_2 {K : Type*} (a0 a1 a2 a3 a4 a5 : K) :
    verySmallL6 2 ![a0, a1, a2, a3, a4, a5] = ![a0, a1, a3, a2, a4, a5] := by
  ext j; fin_cases j <;> rfl

private lemma verySmallL6_3 {K : Type*} (a0 a1 a2 a3 a4 a5 : K) :
    verySmallL6 3 ![a0, a1, a2, a3, a4, a5] = ![a0, a1, a2, a4, a3, a5] := by
  ext j; fin_cases j <;> rfl

private lemma verySmallL6_4 {K : Type*} (a0 a1 a2 a3 a4 a5 : K) :
    verySmallL6 4 ![a0, a1, a2, a3, a4, a5] = ![a0, a1, a2, a3, a5, a4] := by
  ext j; fin_cases j <;> rfl

private lemma fin6_vec {K : Type*} (a : Fin 6 → K) :
    a = ![a 0, a 1, a 2, a 3, a 4, a 5] := by
  ext j; fin_cases j <;> rfl

/-- Upper road $C_+^{mm} = \mathbf{L}(3)\mathbf{R}(1)\mathbf{R}(3)\mathbf{L}(5)$
$\mathbf{L}(2)\mathbf{R}(3)\mathbf{R}(1)$ (`L2339`). -/
def verySmallUpper {K : Type*} [CommRing K] (a : Fin 6 → K) : Fin 6 → K :=
  verySmallL6 2 (verySmallR6 0 (verySmallR6 2 (verySmallL6 4 (verySmallL6 1
    (verySmallR6 2 (verySmallR6 0 a))))))

/-- Lower road $C_6^{mm} = \mathbf{R}(4)\mathbf{R}(2)\mathbf{L}(1)\mathbf{L}(4)$
$\mathbf{R}(2)\mathbf{R}(4)\mathbf{L}(3)$ (`L2442`). -/
def verySmallLower {K : Type*} [CommRing K] (a : Fin 6 → K) : Fin 6 → K :=
  verySmallR6 3 (verySmallR6 1 (verySmallL6 0 (verySmallL6 3
    (verySmallR6 1 (verySmallR6 3 (verySmallL6 2 a))))))

/-- Closed polynomial formula for `verySmallUpper` (`L2277`, `L2292`, `L2317`, `L2333`, `L2343`). -/
theorem verySmallUpper_eq {K : Type*} [CommRing K] (a : Fin 6 → K) :
    verySmallUpper a =
      ![a 5, a 2 * a 5 + a 4,
        a 0 * a 2 * a 5 + a 1 * a 5 + a 0 * a 4 + a 3,
        a 2, a 0 * a 2 + a 1, a 0] := by
  dsimp only [verySmallUpper]
  conv_lhs =>
    rw [fin6_vec a, verySmallR6_0, verySmallR6_2, verySmallL6_1, verySmallL6_4,
      verySmallR6_2, verySmallR6_0, verySmallL6_2]
  ext j; fin_cases j <;> simp; ring

/-- Closed polynomial formula for `verySmallLower` (`L2376`, `L2392`, `L2419`, `L2435`, `L2446`). -/
theorem verySmallLower_eq {K : Type*} [CommRing K] (a : Fin 6 → K) :
    verySmallLower a =
      ![a 5, a 2 * a 5 + a 4,
        a 0 * a 2 * a 5 + a 1 * a 5 + a 0 * a 4 + a 3,
        a 2, a 0 * a 2 + a 1, a 0] := by
  dsimp only [verySmallLower]
  conv_lhs =>
    rw [fin6_vec a, verySmallL6_2, verySmallR6_3, verySmallR6_1, verySmallL6_3,
      verySmallL6_0, verySmallR6_1, verySmallR6_3]
  ext j; fin_cases j <;> simp; ring

/-- **Main Theorem (§8, `L2446–2450`)**: Over any commutative ring `K`, the upper road `C_+^{mm}`
and lower road `C_6^{mm}` of the very small $R$-matrix agree identically. -/
theorem verySmallUpper_eq_verySmallLower {K : Type*} [CommRing K] (a : Fin 6 → K) :
    verySmallUpper a = verySmallLower a := by
  rw [verySmallUpper_eq, verySmallLower_eq]

/-- Involutivity of elementary swap `verySmallL6 i`. -/
@[simp]
theorem verySmallL6_involutive {K : Type*} (i : Fin 5) (a : Fin 6 → K) :
    verySmallL6 i (verySmallL6 i a) = a := by
  ext j
  simp [verySmallL6, Equiv.swap_apply_self]

/-- Far-apart swaps `verySmallL6 i` and `verySmallL6 j` (`i + 2 ≤ j`) commute. -/
theorem verySmallL6_comm {K : Type*} {i j : Fin 5} (hij : i.val + 2 ≤ j.val) (a : Fin 6 → K) :
    verySmallL6 i (verySmallL6 j a) = verySmallL6 j (verySmallL6 i a) := by
  revert hij
  fin_cases i <;> fin_cases j <;> intro hij
  all_goals first | exact absurd hij (by decide) | (ext k; fin_cases k <;> rfl)

/-- Polynomial inverse of `verySmallR6 k` acting on `(k, k + 1, k + 2)` in `Fin 6 → K`. -/
def verySmallR6Inv {K : Type*} [CommRing K] (k : Fin 4) (a : Fin 6 → K) : Fin 6 → K :=
  fun j ↦
    if j.val = k.val then a ⟨k.val + 2, by omega⟩
    else if j.val = k.val + 1 then
      -a ⟨k.val, by omega⟩ * a ⟨k.val + 2, by omega⟩ + a ⟨k.val + 1, by omega⟩
    else if j.val = k.val + 2 then a ⟨k.val, by omega⟩
    else a j

@[simp]
theorem verySmallR6_verySmallR6Inv {K : Type*} [CommRing K] (k : Fin 4) (a : Fin 6 → K) :
    verySmallR6 k (verySmallR6Inv k a) = a := by
  ext j
  fin_cases k <;> fin_cases j <;> simp [verySmallR6, verySmallR6Inv] <;> ring

@[simp]
theorem verySmallR6Inv_verySmallR6 {K : Type*} [CommRing K] (k : Fin 4) (a : Fin 6 → K) :
    verySmallR6Inv k (verySmallR6 k a) = a := by
  ext j
  fin_cases k <;> fin_cases j <;> simp [verySmallR6, verySmallR6Inv] <;> ring

/-- Over every field `K`, the graph of `verySmallR6 k` is a good affine correspondence. -/
theorem isGoodAffineCorr_verySmallR6 (K : Type*) [Field K] (k : Fin 4) :
    IsGoodAffineCorr K {p : (Fin 6 → K) × (Fin 6 → K) | p.2 = verySmallR6 k p.1} := by
  refine ⟨⟨Set.univ, @isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology K (Fin 6)),
      ⟨fun _ ↦ 0, Set.mem_univ _⟩, fun x _ ↦ ⟨(x, verySmallR6 k x), rfl, rfl⟩⟩,
    ⟨Set.univ, @isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology K (Fin 6)),
      ⟨fun _ ↦ 0, Set.mem_univ _⟩,
      fun y _ ↦ ⟨(verySmallR6Inv k y, y), (verySmallR6_verySmallR6Inv k y).symm, rfl⟩⟩⟩

/-- Over every field `K`, the graph of `verySmallL6 i` is a good affine correspondence. -/
theorem isGoodAffineCorr_verySmallL6 (K : Type*) [Field K] (i : Fin 5) :
    IsGoodAffineCorr K {p : (Fin 6 → K) × (Fin 6 → K) | p.2 = verySmallL6 i p.1} := by
  refine ⟨⟨Set.univ, @isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology K (Fin 6)),
      ⟨fun _ ↦ 0, Set.mem_univ _⟩, fun x _ ↦ ⟨(x, verySmallL6 i x), rfl, rfl⟩⟩,
    ⟨Set.univ, @isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology K (Fin 6)),
      ⟨fun _ ↦ 0, Set.mem_univ _⟩,
      fun y _ ↦ ⟨(verySmallL6 i y, y), (verySmallL6_involutive i y).symm, rfl⟩⟩⟩

/-- Graph correspondence `{p | p.2 = f p.1}` in `CorrSpace`. -/
def verySmallGraph {K : Type*} (f : (Fin 6 → K) → (Fin 6 → K)) :
    (⟨Fin 6 → K⟩ : CorrSpace) ⟶ (⟨Fin 6 → K⟩ : CorrSpace) :=
  {p | p.2 = f p.1}

private lemma verySmallGraph_comp {K : Type*} (f g : (Fin 6 → K) → (Fin 6 → K)) :
    verySmallGraph f ≫ verySmallGraph g = verySmallGraph (fun x ↦ g (f x)) := by
  refine Set.ext fun ⟨x, z⟩ ↦ ?_
  change (x, z) ∈ corrComp {p | p.2 = g p.1} {p | p.2 = f p.1} ↔ z = g (f x)
  simp

private lemma verySmallGraph_id {K : Type*} :
    verySmallGraph (fun x : Fin 6 → K ↦ x) = 𝟙 (⟨Fin 6 → K⟩ : CorrSpace) := by
  refine Set.ext fun ⟨x, y⟩ ↦ ?_
  change y = x ↔ x = y
  exact eq_comm

/-- Generator assignment on `GenA42` into `CorrSpace` for the very small $R$-matrix (`§8`). -/
def verySmallGenMap {K : Type*} [CommRing K] {X Y : A42Obj} :
    GenA42 X Y → ((⟨Fin 6 → K⟩ : CorrSpace) ⟶ (⟨Fin 6 → K⟩ : CorrSpace))
  | .R1_1 | .R1_2 => verySmallGraph (verySmallR6 0)
  | .R2_1 | .R2_2 => verySmallGraph (verySmallR6 1)
  | .R3_1 | .R3_2 => verySmallGraph (verySmallR6 2)
  | .R4_1 | .R4_2 => verySmallGraph (verySmallR6 3)
  | .L1_lr_f | .L1_lr_b | .L1_ll_f | .L1_ll_b => verySmallGraph (verySmallL6 0)
  | .L2_ul_f | .L2_ul_b | .L2_ur_f | .L2_ur_b => verySmallGraph (verySmallL6 1)
  | .L3_top_f | .L3_top_b | .L3_bot_f | .L3_bot_b => verySmallGraph (verySmallL6 2)
  | .L4_ll_f | .L4_ll_b | .L4_lr_f | .L4_lr_b => verySmallGraph (verySmallL6 3)
  | .L5_ur_f | .L5_ur_b | .L5_ul_f | .L5_ul_b => verySmallGraph (verySmallL6 4)

/-- Functor on `Paths A42Obj` into `CorrSpace` underlying `verySmallSonnetFunctor`. -/
def pathsVerySmall (K : Type*) [CommRing K] :
    CategoryTheory.Paths A42Obj ⥤ CorrSpace :=
  CategoryTheory.Paths.lift
    { obj := fun _ ↦ (⟨Fin 6 → K⟩ : CorrSpace)
      map := fun e ↦ verySmallGenMap e }

private lemma pathsVerySmall_comp {K : Type*} [CommRing K] {X Y Z : A42Obj}
    (f : Quiver.Path (V := A42Obj) X Y) (g : Quiver.Path (V := A42Obj) Y Z) :
    (pathsVerySmall K).map (f.comp g : Quiver.Path (V := A42Obj) X Z) =
      (pathsVerySmall K).map (f : Quiver.Path (V := A42Obj) X Y) ≫
        (pathsVerySmall K).map (g : Quiver.Path (V := A42Obj) Y Z) :=
  (pathsVerySmall K).map_comp
    (f : (CategoryTheory.Paths.of A42Obj).obj X ⟶ (CategoryTheory.Paths.of A42Obj).obj Y)
    (g : (CategoryTheory.Paths.of A42Obj).obj Y ⟶ (CategoryTheory.Paths.of A42Obj).obj Z)

private lemma pathsVerySmall_step {K : Type*} [CommRing K] {X Y : A42Obj} (e : GenA42 X Y) :
    (pathsVerySmall K).map (stepA42 e : Quiver.Path (V := A42Obj) X Y) = verySmallGenMap e := by
  dsimp [pathsVerySmall, stepA42]
  rw [CategoryTheory.Paths.lift_toPath]

private lemma verySmallGraph_L_sq {K : Type*} (i : Fin 5) :
    verySmallGraph (verySmallL6 (K := K) i) ≫ verySmallGraph (verySmallL6 i) =
      𝟙 (⟨Fin 6 → K⟩ : CorrSpace) := by
  rw [verySmallGraph_comp]
  have hfun : (fun x : Fin 6 → K ↦ verySmallL6 i (verySmallL6 i x)) = fun x ↦ x :=
    funext (verySmallL6_involutive i)
  rw [hfun, verySmallGraph_id]

private lemma pathCPlus_eq :
    (pathCPlus : Quiver.Path (V := A42Obj) .w121321 .w321323) =
      (((((((stepA42 .R1_1).comp (stepA42 .R3_1)).comp (stepA42 .L2_ul_f)).comp
        (stepA42 .L5_ur_f)).comp (stepA42 .R3_2)).comp (stepA42 .R1_2)).comp
          (stepA42 .L3_bot_f)) :=
  rfl

private lemma pathCMinus_eq :
    (pathCMinus : Quiver.Path (V := A42Obj) .w121321 .w321323) =
      (((((((stepA42 .L3_top_f).comp (stepA42 .R4_1)).comp (stepA42 .R2_1)).comp
        (stepA42 .L4_ll_f)).comp (stepA42 .L1_lr_f)).comp (stepA42 .R2_2)).comp
          (stepA42 .R4_2)) :=
  rfl

/-- `pathsVerySmall K` respects the defining relations `RelA42` of `CatA42`. -/
theorem pathsVerySmall_rel {K : Type*} [CommRing K]
    {X Y : CategoryTheory.Paths A42Obj} {f g : X ⟶ Y} (h : RelA42 f g) :
    (pathsVerySmall K).map f = (pathsVerySmall K).map g := by
  cases h with
  | L3_top_fb | L3_top_bf | L3_bot_fb | L3_bot_bf =>
    rw [pathsVerySmall_comp, pathsVerySmall_step, pathsVerySmall_step]
    exact verySmallGraph_L_sq 2
  | L2_ul_fb | L2_ul_bf | L2_ur_fb | L2_ur_bf =>
    rw [pathsVerySmall_comp, pathsVerySmall_step, pathsVerySmall_step]
    exact verySmallGraph_L_sq 1
  | L5_ur_fb | L5_ur_bf | L5_ul_fb | L5_ul_bf =>
    rw [pathsVerySmall_comp, pathsVerySmall_step, pathsVerySmall_step]
    exact verySmallGraph_L_sq 4
  | L4_ll_fb | L4_ll_bf | L4_lr_fb | L4_lr_bf =>
    rw [pathsVerySmall_comp, pathsVerySmall_step, pathsVerySmall_step]
    exact verySmallGraph_L_sq 3
  | L1_lr_fb | L1_lr_bf | L1_ll_fb | L1_ll_bf =>
    rw [pathsVerySmall_comp, pathsVerySmall_step, pathsVerySmall_step]
    exact verySmallGraph_L_sq 0
  | comm_upper =>
    simp only [pathsVerySmall_comp, pathsVerySmall_step, verySmallGenMap]
    change verySmallGraph (verySmallL6 1) ≫ verySmallGraph (verySmallL6 4) =
      verySmallGraph (verySmallL6 4) ≫ verySmallGraph (verySmallL6 1)
    rw [verySmallGraph_comp, verySmallGraph_comp]
    congr 1; funext a; exact (verySmallL6_comm (by decide) a).symm
  | comm_lower =>
    simp only [pathsVerySmall_comp, pathsVerySmall_step, verySmallGenMap]
    change verySmallGraph (verySmallL6 3) ≫ verySmallGraph (verySmallL6 0) =
      verySmallGraph (verySmallL6 0) ≫ verySmallGraph (verySmallL6 3)
    rw [verySmallGraph_comp, verySmallGraph_comp]
    congr 1; funext a; exact verySmallL6_comm (by decide) a
  | sonnet =>
    simp only [pathCPlus_eq, pathCMinus_eq, pathsVerySmall_comp, pathsVerySmall_step,
      verySmallGenMap]
    change (((((verySmallGraph (verySmallR6 0) ≫ verySmallGraph (verySmallR6 2)) ≫
          verySmallGraph (verySmallL6 1)) ≫ verySmallGraph (verySmallL6 4)) ≫
        verySmallGraph (verySmallR6 2)) ≫ verySmallGraph (verySmallR6 0)) ≫
      verySmallGraph (verySmallL6 2) =
      (((((verySmallGraph (verySmallL6 2) ≫ verySmallGraph (verySmallR6 3)) ≫
          verySmallGraph (verySmallR6 1)) ≫ verySmallGraph (verySmallL6 3)) ≫
        verySmallGraph (verySmallL6 0)) ≫ verySmallGraph (verySmallR6 1)) ≫
      verySmallGraph (verySmallR6 3)
    simp only [verySmallGraph_comp]
    congr 1; funext a; exact verySmallUpper_eq_verySmallLower a

/-- Functorial realization of the polynomial very small $R$-matrix in `CorrSpace` as a
`SonnetEquation CorrSpace` (`§8`). -/
def verySmallSonnetFunctor (K : Type*) [CommRing K] : SonnetEquation CorrSpace :=
  CategoryTheory.Quotient.lift RelA42 (pathsVerySmall K) fun _ _ _ _ h ↦ pathsVerySmall_rel h

/-- On the upper path `pathCPlus`, `verySmallSonnetFunctor K` evaluates to the graph of
`verySmallUpper`. -/
theorem verySmallSonnetFunctor_map_pathCPlus (K : Type*) [CommRing K] :
    (verySmallSonnetFunctor K).map ((CategoryTheory.Quotient.functor RelA42).map
        (pathCPlus : Quiver.Path (V := A42Obj) .w121321 .w321323)) =
      ({p : (Fin 6 → K) × (Fin 6 → K) | p.2 = verySmallUpper p.1} :
        ((⟨Fin 6 → K⟩ : CorrSpace) ⟶ (⟨Fin 6 → K⟩ : CorrSpace))) := by
  change (pathsVerySmall K).map (pathCPlus : Quiver.Path (V := A42Obj) .w121321 .w321323) = _
  simp only [pathCPlus_eq, pathsVerySmall_comp, pathsVerySmall_step, verySmallGenMap]
  change (((((verySmallGraph (verySmallR6 0) ≫ verySmallGraph (verySmallR6 2)) ≫
        verySmallGraph (verySmallL6 1)) ≫ verySmallGraph (verySmallL6 4)) ≫
      verySmallGraph (verySmallR6 2)) ≫ verySmallGraph (verySmallR6 0)) ≫
    verySmallGraph (verySmallL6 2) = _
  simp only [verySmallGraph_comp]
  rfl

/-- On the lower path `pathCMinus`, `verySmallSonnetFunctor K` evaluates to the graph of
`verySmallLower`. -/
theorem verySmallSonnetFunctor_map_pathCMinus (K : Type*) [CommRing K] :
    (verySmallSonnetFunctor K).map ((CategoryTheory.Quotient.functor RelA42).map
        (pathCMinus : Quiver.Path (V := A42Obj) .w121321 .w321323)) =
      ({p : (Fin 6 → K) × (Fin 6 → K) | p.2 = verySmallLower p.1} :
        ((⟨Fin 6 → K⟩ : CorrSpace) ⟶ (⟨Fin 6 → K⟩ : CorrSpace))) := by
  change (pathsVerySmall K).map (pathCMinus : Quiver.Path (V := A42Obj) .w121321 .w321323) = _
  simp only [pathCMinus_eq, pathsVerySmall_comp, pathsVerySmall_step, verySmallGenMap]
  change (((((verySmallGraph (verySmallL6 2) ≫ verySmallGraph (verySmallR6 3)) ≫
        verySmallGraph (verySmallR6 1)) ≫ verySmallGraph (verySmallL6 3)) ≫
      verySmallGraph (verySmallL6 0)) ≫ verySmallGraph (verySmallR6 1)) ≫
    verySmallGraph (verySmallR6 3) = _
  simp only [verySmallGraph_comp]
  rfl

/-- Functorial realization of the polynomial very small $R$-matrix in `CorrSpace` as a
`TetrahedronEquation CorrSpace` (`§8`). -/
@[no_expose] noncomputable def verySmallTetrahedronFunctor (K : Type*) [CommRing K] :
    TetrahedronEquation CorrSpace :=
  sectCatB42ToCatA42 ⋙ verySmallSonnetFunctor K

end VerySmallSonnet

end Papers.arxiv_2601_18039
