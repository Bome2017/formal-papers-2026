module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Single-Shot and Few-Shot
   Decoding via Stabilizer Redundancy in Bivariate Bicycle Codes", arXiv:2601.01137 (v1),
   https://arxiv.org/abs/2601.01137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01137.CirculantAlgebra
public import Papers.arxiv_2601_01137.SyndromeCode

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Coprime Bivariate Bicycle Codes and Stabilizer Redundancy

This module formalizes Section III and Section III-A of Mohammad Rowshan, *"Single-Shot and
Few-Shot Decoding via Stabilizer Redundancy in Bivariate Bicycle Codes"*, `arXiv:2601.01137v1`,
realizing coprime bivariate bicycle (BB) codes on the canonical `QuantumCoding.CSSCode` carrier:

* CSS commutativity `C.HX * C.HZᵀ = 0` and `C.toCSSCode.Commutes`.
* Divisibility, nonvanishing, degree bound, and check-polynomial factorization for
  `g(z) = gcd(a(z), b(z), z^N - 1)` and `h(z) = (z^N - 1) / g(z)`.
* Column-space identifications `range(hX) = C(g)` and `range(hZ) = C(g*)` together with Postema's
  rank and logical-dimension formulas `rank(hX) = rank(hZ) = N - deg g(z)` and `k = 2 * deg g(z)`.
* **Theorem 1 (`thm:redundancy`)**:
  1. Redundant stabilizer counts `rX = rZ = deg g(z) = k / 2`.
  2. Cyclicity and generator polynomials of the X- and Z-syndrome codes `C_S^X = C(g)` and
     `C_S^Z = C(g*)` (coinciding iff `g* = g`; `syndromeCodeZ_eq_syndromeCodeX_iff`).
  3. Cyclicity and check-polynomial dual characterizations of the X- and Z-stabilizer relation
     spaces `ker(hX.vecMulLinear) = C(g)^⊥ = C(h*)` and `ker(hZ.vecMulLinear) = C(g*)^⊥ = C(h)`.
* Rate–redundancy equality `rX / N = rZ / N = k / n`.

## Source correspondence

* Section III & III-A
  (`Single-Shot_Decoding_from_Stabilizer_Redundancy_in_Bivariate_Bicycle_Codes5.tex`,
  lines 264–350): `eq:bb-dimension`, Theorem 1 (`thm:redundancy`), and rate–redundancy equality.
* Target preprint: `arXiv:2601.01137v1`.

## Formalization notes

See `Papers/arxiv_2601_01137/README.md` (`## Formalization Notes`) regarding the reciprocal
polynomial `g*(z) = g.reverse` in `C_S^Z = cyclicCodeOfGenPoly N g.reverse` and
`ker(hX.vecMulLinear) = cyclicCodeOfGenPoly N checkPoly.reverse` when `g.reverse ≠ g`.
-/

public section

namespace Papers.arxiv_2601_01137

open Polynomial QuantumCoding TauCeti
open scoped Matrix

namespace CoprimeBBCode

variable {ℓ m : ℕ} (C : CoprimeBBCode ℓ m)

/-! ### CSS Commutativity and Generator Polynomial Properties -/

/-- Commutativity of X- and Z-checks: `HX * HZᵀ = [A | B] * [B | A]ᵀ = AB + BA = 0` over `𝔽₂`. -/
theorem HX_mul_HZ_transpose : C.HX * C.HZᵀ = 0 := by
  ext i j
  rw [HX_def, HZ_def]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply,
    Matrix.zero_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.transpose_apply]
  have hcomm : (C.matrixA * C.matrixB) i j = (C.matrixB * C.matrixA) i j :=
    congrFun (congrFun (polyCirculantMatrix_comm C.N C.a C.b) i) j
  simp only [Matrix.mul_apply] at hcomm
  rw [add_comm, ← hcomm, CharTwo.add_self_eq_zero]

/-- `C.toCSSCode` satisfies the CSS commutativity condition `hX * hZᵀ = 0`. -/
theorem toCSSCode_commutes : C.toCSSCode.Commutes :=
  (CSSCode.commutes_iff C.toCSSCode).mpr C.HX_mul_HZ_transpose

/-- `g(z)` divides `z^N - 1`. -/
theorem g_dvd_X_pow_sub_one : C.g ∣ X ^ C.N - 1 :=
  EuclideanDomain.gcd_dvd_right _ _

/-- `g(z)` is nonzero. -/
theorem g_ne_zero : C.g ≠ 0 :=
  ne_zero_of_dvd_X_pow_sub_one C.g_dvd_X_pow_sub_one

/-- `deg g(z) ≤ N`. -/
theorem natDegree_g_le_N : C.g.natDegree ≤ C.N :=
  natDegree_le_of_dvd_X_pow_sub_one C.g_dvd_X_pow_sub_one

/-- Fundamental factorization `g(z) * h(z) = z^N - 1`. -/
theorem g_mul_checkPoly : C.g * C.checkPoly = X ^ C.N - 1 :=
  EuclideanDomain.mul_div_cancel' C.g_ne_zero C.g_dvd_X_pow_sub_one

/-- The reciprocal polynomial `g*(z) = g.reverse` divides `z^N - 1`. -/
theorem g_reverse_dvd_X_pow_sub_one : C.g.reverse ∣ X ^ C.N - 1 :=
  reverse_dvd_X_pow_sub_one C.g_mul_checkPoly

/-! ### Column Spaces, Ranks, and Logical Dimension (`eq:bb-dimension`) -/

/-- The column space `LinearMap.range C.toCSSCode.hX.mulVecLin` equals the cyclic code generated
by `g(z)`. -/
theorem range_HX_eq_cyclicCode :
    LinearMap.range C.toCSSCode.hX.mulVecLin = cyclicCodeOfGenPoly C.N C.g := by
  change LinearMap.range C.HX.mulVecLin = cyclicCodeOfGenPoly C.N C.g
  have hsup : LinearMap.range C.HX.mulVecLin =
      LinearMap.range C.matrixA.mulVecLin ⊔ LinearMap.range C.matrixB.mulVecLin := by
    ext y
    rw [HX_def]
    simp only [LinearMap.mem_range, Submodule.mem_sup, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨C.matrixA *ᵥ fun k ↦ v (finSumFinEquiv (Sum.inl k)),
        ⟨fun k ↦ v (finSumFinEquiv (Sum.inl k)), rfl⟩,
        C.matrixB *ᵥ fun k ↦ v (finSumFinEquiv (Sum.inr k)),
        ⟨fun k ↦ v (finSumFinEquiv (Sum.inr k)), rfl⟩, ?_⟩
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.add_apply]
      rw [← Equiv.sum_comp finSumFinEquiv]
      simp [Fintype.sum_sum_type]
    · rintro ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
      refine ⟨fun idx ↦ Sum.elim u w (finSumFinEquiv.symm idx), ?_⟩
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.add_apply]
      rw [← Equiv.sum_comp finSumFinEquiv]
      simp [Fintype.sum_sum_type]
  rw [hsup, matrixA_def, matrixB_def, range_polyCirculantMatrix_eq_cyclicCode,
    range_polyCirculantMatrix_eq_cyclicCode]
  ext v
  simp only [Submodule.mem_sup, mem_cyclicCodeOfGenPoly]
  have hg_a : C.g ∣ C.a :=
    dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left C.a C.b)
  have hg_b : C.g ∣ C.b :=
    dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right C.a C.b)
  constructor
  · rintro ⟨u, ⟨qu, hqu⟩, w, ⟨qw, hqw⟩, rfl⟩
    rw [map_add, hqu, hqw]
    have hg1 : C.g ∣ EuclideanDomain.gcd C.a (X ^ C.N - 1) :=
      EuclideanDomain.dvd_gcd hg_a C.g_dvd_X_pow_sub_one
    have hg2 : C.g ∣ EuclideanDomain.gcd C.b (X ^ C.N - 1) :=
      EuclideanDomain.dvd_gcd hg_b C.g_dvd_X_pow_sub_one
    exact dvd_add (dvd_mul_of_dvd_left hg1 _) (dvd_mul_of_dvd_left hg2 _)
  · intro hv
    set d₁ := EuclideanDomain.gcd C.a (X ^ C.N - 1)
    set d₂ := EuclideanDomain.gcd C.b (X ^ C.N - 1)
    have hdiv_g : EuclideanDomain.gcd d₁ d₂ ∣ C.g := by
      refine EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd ?_ ?_) ?_
      · exact dvd_trans (EuclideanDomain.gcd_dvd_left d₁ d₂) (EuclideanDomain.gcd_dvd_left _ _)
      · exact dvd_trans (EuclideanDomain.gcd_dvd_right d₁ d₂) (EuclideanDomain.gcd_dvd_left _ _)
      · exact dvd_trans (EuclideanDomain.gcd_dvd_left d₁ d₂) (EuclideanDomain.gcd_dvd_right _ _)
    obtain ⟨q, hq⟩ := dvd_trans hdiv_g hv
    have hbez := EuclideanDomain.gcd_eq_gcd_ab d₁ d₂
    let p₁ := (EuclideanDomain.gcdA d₁ d₂ * q) % (X ^ C.N - 1)
    let p₂ := (EuclideanDomain.gcdB d₁ d₂ * q) % (X ^ C.N - 1)
    refine ⟨polyToCodeword C.N (d₁ * p₁ % (X ^ C.N - 1)), ?_,
      polyToCodeword C.N (d₂ * p₂ % (X ^ C.N - 1)), ?_, ?_⟩
    · rw [codewordToPoly_polyToCodeword_of_natDegree_lt (mod_X_pow_sub_one_natDegree_lt _),
        dvd_mod_X_pow_sub_one_iff (EuclideanDomain.gcd_dvd_right C.a (X ^ C.N - 1))]
      exact dvd_mul_right d₁ p₁
    · rw [codewordToPoly_polyToCodeword_of_natDegree_lt (mod_X_pow_sub_one_natDegree_lt _),
        dvd_mod_X_pow_sub_one_iff (EuclideanDomain.gcd_dvd_right C.b (X ^ C.N - 1))]
      exact dvd_mul_right d₂ p₂
    · apply codewordToPoly_injective
      rw [map_add, codewordToPoly_polyToCodeword_of_natDegree_lt (mod_X_pow_sub_one_natDegree_lt _),
        codewordToPoly_polyToCodeword_of_natDegree_lt (mod_X_pow_sub_one_natDegree_lt _),
        mul_mod_X_pow_sub_one, mul_mod_X_pow_sub_one, mod_add_mod_X_pow_sub_one]
      have hcw_mod : codewordToPoly v = (codewordToPoly v) % (X ^ C.N - 1) :=
        (mod_X_pow_sub_one_eq_of_natDegree_lt (natDegree_codewordToPoly_lt v)).symm
      rw [hcw_mod, mod_X_pow_sub_one_eq_iff, hq, hbez]
      have hrew : d₁ * (EuclideanDomain.gcdA d₁ d₂ * q) + d₂ * (EuclideanDomain.gcdB d₁ d₂ * q) -
          (d₁ * EuclideanDomain.gcdA d₁ d₂ + d₂ * EuclideanDomain.gcdB d₁ d₂) * q = 0 := by ring
      rw [hrew]
      exact dvd_zero _

/-- **Postema's X-rank formula**: `rank(hX) = N - deg g(z)`. -/
theorem rank_HX : C.toCSSCode.hX.rank = C.N - C.g.natDegree := by
  rw [← finrank_range_mulVecLin, C.range_HX_eq_cyclicCode,
    finrank_cyclicCodeOfGenPoly C.g_dvd_X_pow_sub_one]

private lemma HZ_mulVec_comp_coordRev (v : Fin (C.N + C.N) → ZMod 2) :
    (C.HZ *ᵥ v) ∘ coordRevPerm C.N =
      C.HX *ᵥ (fun idx ↦
        Sum.elim ((fun k ↦ v (finSumFinEquiv (Sum.inr k))) ∘ coordRevPerm C.N)
          ((fun k ↦ v (finSumFinEquiv (Sum.inl k))) ∘ coordRevPerm C.N)
          (finSumFinEquiv.symm idx)) := by
  ext i
  rw [HX_def, HZ_def]
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Equiv.sum_comp finSumFinEquiv, ← Equiv.sum_comp finSumFinEquiv]
  simp only [Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
    Matrix.transpose_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [add_comm]
  have hrev_i : coordRevPerm C.N (coordRevPerm C.N i) = i := by rw [coordRevPerm_def]; simp
  have hA : ∑ j : Fin C.N, C.matrixA j (coordRevPerm C.N i) * v (finSumFinEquiv (Sum.inr j)) =
      ∑ j : Fin C.N, C.matrixA i j *
        ((fun k ↦ v (finSumFinEquiv (Sum.inr k))) ∘ coordRevPerm C.N) j := by
    have h0 := polyCirculantMatrix_transpose_mulVec C.N C.a
      (fun k ↦ v (finSumFinEquiv (Sum.inr k))) (coordRevPerm C.N i)
    rw [hrev_i] at h0
    simpa [matrixA_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h0
  have hB : ∑ j : Fin C.N, C.matrixB j (coordRevPerm C.N i) * v (finSumFinEquiv (Sum.inl j)) =
      ∑ j : Fin C.N, C.matrixB i j *
        ((fun k ↦ v (finSumFinEquiv (Sum.inl k))) ∘ coordRevPerm C.N) j := by
    have h0 := polyCirculantMatrix_transpose_mulVec C.N C.b
      (fun k ↦ v (finSumFinEquiv (Sum.inl k))) (coordRevPerm C.N i)
    rw [hrev_i] at h0
    simpa [matrixB_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h0
  rw [hA, hB]

/-- The column space `LinearMap.range C.toCSSCode.hZ.mulVecLin` equals the cyclic code generated
by the reciprocal polynomial `g*(z) = g.reverse`. -/
theorem range_HZ_eq_cyclicCode_reverse :
    LinearMap.range C.toCSSCode.hZ.mulVecLin = cyclicCodeOfGenPoly C.N C.g.reverse := by
  have hrev_range : ∀ y : Fin C.N → ZMod 2,
      y ∈ LinearMap.range C.toCSSCode.hZ.mulVecLin ↔
        y ∘ coordRevPerm C.N ∈ LinearMap.range C.toCSSCode.hX.mulVecLin := by
    intro y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    change (∃ v, C.HZ *ᵥ v = y) ↔ (∃ v, C.HX *ᵥ v = y ∘ coordRevPerm C.N)
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, (C.HZ_mulVec_comp_coordRev v).symm⟩
    · rintro ⟨v, hv⟩
      let v' : Fin (C.N + C.N) → ZMod 2 := fun idx ↦
        Sum.elim ((fun k ↦ v (finSumFinEquiv (Sum.inr k))) ∘ coordRevPerm C.N)
          ((fun k ↦ v (finSumFinEquiv (Sum.inl k))) ∘ coordRevPerm C.N)
          (finSumFinEquiv.symm idx)
      refine ⟨v', ?_⟩
      have hcomp := C.HZ_mulVec_comp_coordRev v'
      have hsimpl :
          (fun idx ↦
            Sum.elim ((fun k ↦ v' (finSumFinEquiv (Sum.inr k))) ∘ coordRevPerm C.N)
              ((fun k ↦ v' (finSumFinEquiv (Sum.inl k))) ∘ coordRevPerm C.N)
              (finSumFinEquiv.symm idx)) = v := by
        ext idx
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
        dsimp only [v']
        rw [Equiv.symm_apply_apply]
        rcases s with k | k
        · simp only [Sum.elim_inl, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
          congr 1
          rw [coordRevPerm_def]
          simp
        · simp only [Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
          congr 1
          rw [coordRevPerm_def]
          simp
      rw [hsimpl, hv] at hcomp
      ext i
      simpa [coordRevPerm_def] using congrFun hcomp (coordRevPerm C.N i)
  ext w
  rw [hrev_range, C.range_HX_eq_cyclicCode, mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly,
    dvd_codewordToPoly_coordRev_iff C.g_dvd_X_pow_sub_one]

/-- **Postema's Z-rank formula**: `rank(hZ) = N - deg g(z)`. -/
theorem rank_HZ : C.toCSSCode.hZ.rank = C.N - C.g.natDegree := by
  rw [← finrank_range_mulVecLin, C.range_HZ_eq_cyclicCode_reverse,
    finrank_cyclicCodeOfGenPoly C.g_reverse_dvd_X_pow_sub_one,
    natDegree_reverse_of_dvd_X_pow_sub_one C.g_dvd_X_pow_sub_one]

/-- **Postema's logical-dimension formula**: `k = 2 * deg g(z)`. -/
theorem logicalDim_eq : C.toCSSCode.logicalDim = 2 * C.g.natDegree := by
  rw [CSSCode.logicalDim_def, Fintype.card_fin, C.rank_HX, C.rank_HZ]
  have hle : C.g.natDegree ≤ C.N := C.natDegree_g_le_N
  omega

/-! ### Theorem 1 (`thm:redundancy`) and Rate–Redundancy Equality -/

/-- **Theorem 1 (item 1a)**: the number of independent redundant X-stabilizers equals `deg g(z)`. -/
theorem redundancyX_eq : redundancyX C.toCSSCode = C.g.natDegree := by
  rw [redundancyX_def, Fintype.card_fin, C.rank_HX]
  have hle : C.g.natDegree ≤ C.N := C.natDegree_g_le_N
  omega

/-- **Theorem 1 (item 1b)**: the number of independent redundant Z-stabilizers equals `deg g(z)`. -/
theorem redundancyZ_eq : redundancyZ C.toCSSCode = C.g.natDegree := by
  rw [redundancyZ_def, Fintype.card_fin, C.rank_HZ]
  have hle : C.g.natDegree ≤ C.N := C.natDegree_g_le_N
  omega

/-- **Theorem 1 (item 1c)**: `2 * rX = k` and `2 * rZ = k`. -/
theorem two_mul_redundancy_eq_logicalDim :
    2 * redundancyX C.toCSSCode = C.toCSSCode.logicalDim ∧
      2 * redundancyZ C.toCSSCode = C.toCSSCode.logicalDim := by
  rw [C.redundancyX_eq, C.redundancyZ_eq, C.logicalDim_eq]
  exact ⟨rfl, rfl⟩

/-- **Theorem 1 (item 2a)**: the X-syndrome code `syndromeCodeX C.toCSSCode RX` is the binary
cyclic code of length `N` generated by `g(z)` with dimension `N - deg g(z)`. -/
theorem syndromeCodeX_eq_cyclicCode {rX : ℕ}
    {RX : Matrix (Fin rX) (Fin C.N) (ZMod 2)} (hRX : IsLeftNullspaceBasis C.toCSSCode.hX RX) :
    syndromeCodeX C.toCSSCode RX = cyclicCodeOfGenPoly C.N C.g ∧
      Module.finrank (ZMod 2) (syndromeCodeX C.toCSSCode RX) = C.N - C.g.natDegree := by
  have hcode : syndromeCodeX C.toCSSCode RX = cyclicCodeOfGenPoly C.N C.g := by
    rw [syndromeCodeX_eq_range hRX, C.range_HX_eq_cyclicCode]
  exact ⟨hcode, by rw [hcode, finrank_cyclicCodeOfGenPoly C.g_dvd_X_pow_sub_one]⟩

/-- **Theorem 1 (item 2a, cyclicity)**: `syndromeCodeX C.toCSSCode RX` is a cyclic code. -/
theorem isCyclicCode_syndromeCodeX {rX : ℕ}
    {RX : Matrix (Fin rX) (Fin C.N) (ZMod 2)} (hRX : IsLeftNullspaceBasis C.toCSSCode.hX RX) :
    IsCyclicCode (syndromeCodeX C.toCSSCode RX) := by
  rw [(C.syndromeCodeX_eq_cyclicCode hRX).1]
  exact isCyclicCode_cyclicCodeOfGenPoly C.g_dvd_X_pow_sub_one

/-- **Theorem 1 (item 2b)**: the Z-syndrome code `syndromeCodeZ C.toCSSCode RZ` is the binary
cyclic code of length `N` generated by the reciprocal polynomial `g*(z) = g.reverse` with
dimension `N - deg g(z)`. -/
theorem syndromeCodeZ_eq_cyclicCode_reverse {rZ : ℕ}
    {RZ : Matrix (Fin rZ) (Fin C.N) (ZMod 2)} (hRZ : IsLeftNullspaceBasis C.toCSSCode.hZ RZ) :
    syndromeCodeZ C.toCSSCode RZ = cyclicCodeOfGenPoly C.N C.g.reverse ∧
      Module.finrank (ZMod 2) (syndromeCodeZ C.toCSSCode RZ) = C.N - C.g.natDegree := by
  have hcode : syndromeCodeZ C.toCSSCode RZ = cyclicCodeOfGenPoly C.N C.g.reverse := by
    rw [syndromeCodeZ_eq_range hRZ, C.range_HZ_eq_cyclicCode_reverse]
  refine ⟨hcode, ?_⟩
  rw [hcode, finrank_cyclicCodeOfGenPoly C.g_reverse_dvd_X_pow_sub_one,
    natDegree_reverse_of_dvd_X_pow_sub_one C.g_dvd_X_pow_sub_one]

/-- **Theorem 1 (item 2b, cyclicity)**: `syndromeCodeZ C.toCSSCode RZ` is a cyclic code. -/
theorem isCyclicCode_syndromeCodeZ {rZ : ℕ}
    {RZ : Matrix (Fin rZ) (Fin C.N) (ZMod 2)} (hRZ : IsLeftNullspaceBasis C.toCSSCode.hZ RZ) :
    IsCyclicCode (syndromeCodeZ C.toCSSCode RZ) := by
  rw [(C.syndromeCodeZ_eq_cyclicCode_reverse hRZ).1]
  exact isCyclicCode_cyclicCodeOfGenPoly C.g_reverse_dvd_X_pow_sub_one

/-- When `g(z)` is self-reciprocal (`g.reverse = g`), the X- and Z-syndrome codes coincide as
sets: `syndromeCodeZ C.toCSSCode RZ = syndromeCodeX C.toCSSCode RX`. -/
theorem syndromeCodeZ_eq_syndromeCodeX_of_reverse_eq {rX rZ : ℕ}
    {RX : Matrix (Fin rX) (Fin C.N) (ZMod 2)} (hRX : IsLeftNullspaceBasis C.toCSSCode.hX RX)
    {RZ : Matrix (Fin rZ) (Fin C.N) (ZMod 2)} (hRZ : IsLeftNullspaceBasis C.toCSSCode.hZ RZ)
    (hself : C.g.reverse = C.g) :
    syndromeCodeZ C.toCSSCode RZ = syndromeCodeX C.toCSSCode RX := by
  rw [(C.syndromeCodeZ_eq_cyclicCode_reverse hRZ).1, (C.syndromeCodeX_eq_cyclicCode hRX).1, hself]

/-- The X- and Z-syndrome codes of `C` coincide as subsets of `Fin C.N → ZMod 2` iff
`g(z)` is self-reciprocal (`C.g.reverse = C.g`). -/
theorem syndromeCodeZ_eq_syndromeCodeX_iff {rX rZ : ℕ}
    {RX : Matrix (Fin rX) (Fin C.N) (ZMod 2)} (hRX : IsLeftNullspaceBasis C.toCSSCode.hX RX)
    {RZ : Matrix (Fin rZ) (Fin C.N) (ZMod 2)} (hRZ : IsLeftNullspaceBasis C.toCSSCode.hZ RZ) :
    syndromeCodeZ C.toCSSCode RZ = syndromeCodeX C.toCSSCode RX ↔ C.g.reverse = C.g := by
  refine ⟨fun h ↦ ?_, C.syndromeCodeZ_eq_syndromeCodeX_of_reverse_eq hRX hRZ⟩
  rw [(C.syndromeCodeZ_eq_cyclicCode_reverse hRZ).1, (C.syndromeCodeX_eq_cyclicCode hRX).1] at h
  have hz1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := fun x hx ↦ by
    rcases x with ⟨_ | _ | k, hk⟩
    · exact absurd (Fin.ext rfl) hx
    · rfl
    · simp at hk
  have hmonic : ∀ p : (ZMod 2)[X], p ≠ 0 → p.Monic :=
    fun p hp ↦ hz1 _ (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hgrev_ne : C.g.reverse ≠ 0 := ne_zero_of_dvd_X_pow_sub_one C.g_reverse_dvd_X_pow_sub_one
  by_cases hdeg : C.g.natDegree < C.N
  · have hdeg_rev : C.g.reverse.natDegree < C.N := by
      rwa [natDegree_reverse_of_dvd_X_pow_sub_one C.g_dvd_X_pow_sub_one]
    have hg_mem : polyToCodeword C.N C.g ∈ cyclicCodeOfGenPoly C.N C.g := by
      rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hdeg]
    have hgrev_mem : polyToCodeword C.N C.g.reverse ∈ cyclicCodeOfGenPoly C.N C.g.reverse := by
      rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hdeg_rev]
    rw [← h] at hg_mem
    rw [h] at hgrev_mem
    rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hdeg] at hg_mem
    rw [mem_cyclicCodeOfGenPoly,
      codewordToPoly_polyToCodeword_of_natDegree_lt hdeg_rev] at hgrev_mem
    exact Polynomial.eq_of_monic_of_associated (hmonic _ hgrev_ne) (hmonic _ C.g_ne_zero)
      (associated_of_dvd_dvd hg_mem hgrev_mem)
  · have hdeg_eq : C.g.natDegree = C.N := le_antisymm C.natDegree_g_le_N (not_lt.mp hdeg)
    obtain ⟨q, hq⟩ := C.g_dvd_X_pow_sub_one
    have hX_ne : (X ^ C.N - 1 : (ZMod 2)[X]) ≠ 0 := by
      simpa only [C_1] using (monic_X_pow_sub_C (1 : ZMod 2) (NeZero.ne C.N)).ne_zero
    have hq_ne : q ≠ 0 := fun hq0 ↦ hX_ne (by simp [hq, hq0])
    have hX_deg : (X ^ C.N - 1 : (ZMod 2)[X]).natDegree = C.N := by
      simpa only [C_1] using natDegree_X_pow_sub_C (R := ZMod 2) (n := C.N) (a := 1)
    have hdeg_sum : (C.g * q).natDegree = C.g.natDegree + q.natDegree :=
      Polynomial.natDegree_mul C.g_ne_zero hq_ne
    rw [← hq, hX_deg, hdeg_eq] at hdeg_sum
    have hq_deg0 : q.natDegree = 0 := by omega
    have hq_eq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
    have hq_c0 : q.coeff 0 = 1 := hz1 _ fun h0 ↦ hq_ne (by rw [hq_eq_C, h0, map_zero])
    have hq1 : q = 1 := by rw [hq_eq_C, hq_c0, map_one]
    have hg_eq : C.g = X ^ C.N - 1 := by rw [hq, hq1, mul_one]
    rw [hg_eq, reverse_X_pow_sub_one, CharTwo.neg_eq]

private lemma ker_vecMulLinear_eq_euclideanDual_range {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    LinearMap.ker H.vecMulLinear = Submodule.euclideanDual (LinearMap.range H.mulVecLin) := by
  ext u
  rw [LinearMap.mem_ker, Submodule.mem_euclideanDual]
  constructor
  · intro hu y hy
    obtain ⟨v, rfl⟩ := hy
    have hdot : (H.mulVecLin v) ⬝ᵥ u = (u ᵥ* H) ⬝ᵥ v := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot, show u ᵥ* H = H.vecMulLinear u from rfl, hu, zero_dotProduct]
  · intro h
    ext j
    have hj := h (H.mulVecLin (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hj
    simpa [Matrix.vecMul, dotProduct, mul_comm] using hj

/-- **Theorem 1 (item 3, X-sector)**: the space of X-stabilizer relations
`LinearMap.ker C.toCSSCode.hX.vecMulLinear` is the Euclidean dual of `cyclicCodeOfGenPoly C.N C.g`,
equivalently the cyclic `[N, deg g(z)]` code generated by `h*(z) = checkPoly.reverse`. -/
theorem leftNullspace_HX_eq_cyclicCode_checkPoly_reverse :
    LinearMap.ker C.toCSSCode.hX.vecMulLinear =
        Submodule.euclideanDual (cyclicCodeOfGenPoly C.N C.g) ∧
      LinearMap.ker C.toCSSCode.hX.vecMulLinear = cyclicCodeOfGenPoly C.N C.checkPoly.reverse ∧
      Module.finrank (ZMod 2) (LinearMap.ker C.toCSSCode.hX.vecMulLinear) = C.g.natDegree := by
  have hdual : LinearMap.ker C.toCSSCode.hX.vecMulLinear =
      Submodule.euclideanDual (cyclicCodeOfGenPoly C.N C.g) := by
    rw [ker_vecMulLinear_eq_euclideanDual_range, C.range_HX_eq_cyclicCode]
  have hcyc : Submodule.euclideanDual (cyclicCodeOfGenPoly C.N C.g) =
      cyclicCodeOfGenPoly C.N C.checkPoly.reverse :=
    euclideanDual_cyclicCodeOfGenPoly_of_dvd C.g_dvd_X_pow_sub_one
  refine ⟨hdual, hdual.trans hcyc, ?_⟩
  rw [finrank_ker_vecMulLinear, C.rank_HX]
  have hle : C.g.natDegree ≤ C.N := C.natDegree_g_le_N
  omega

/-- **Theorem 1 (item 3, X-sector cyclicity)**: `LinearMap.ker C.toCSSCode.hX.vecMulLinear` is a
cyclic code. -/
theorem isCyclicCode_leftNullspace_HX :
    IsCyclicCode (LinearMap.ker C.toCSSCode.hX.vecMulLinear) := by
  rw [(C.leftNullspace_HX_eq_cyclicCode_checkPoly_reverse).1]
  exact (isCyclicCode_cyclicCodeOfGenPoly C.g_dvd_X_pow_sub_one).euclideanDual

/-- **Theorem 1 (item 3, Z-sector)**: the space of Z-stabilizer relations
`LinearMap.ker C.toCSSCode.hZ.vecMulLinear` is the Euclidean dual of
`cyclicCodeOfGenPoly C.N C.g.reverse`, equivalently the cyclic `[N, deg g(z)]` code generated by
the check polynomial `h(z) = (z^N - 1) / g(z)`. -/
theorem leftNullspace_HZ_eq_cyclicCode_checkPoly :
    LinearMap.ker C.toCSSCode.hZ.vecMulLinear =
        Submodule.euclideanDual (cyclicCodeOfGenPoly C.N C.g.reverse) ∧
      LinearMap.ker C.toCSSCode.hZ.vecMulLinear = cyclicCodeOfGenPoly C.N C.checkPoly ∧
      Module.finrank (ZMod 2) (LinearMap.ker C.toCSSCode.hZ.vecMulLinear) = C.g.natDegree := by
  have hdual : LinearMap.ker C.toCSSCode.hZ.vecMulLinear =
      Submodule.euclideanDual (cyclicCodeOfGenPoly C.N C.g.reverse) := by
    rw [ker_vecMulLinear_eq_euclideanDual_range, C.range_HZ_eq_cyclicCode_reverse]
  have hchk_dvd : C.checkPoly ∣ X ^ C.N - 1 := ⟨C.g, by rw [← C.g_mul_checkPoly, mul_comm]⟩
  have hrev_mul : C.checkPoly.reverse * C.g.reverse = X ^ C.N - 1 := by
    rw [← Polynomial.reverse_mul_of_domain, mul_comm, C.g_mul_checkPoly, reverse_X_pow_sub_one,
      CharTwo.neg_eq]
  have hchk_rev_rev : C.checkPoly.reverse.reverse = C.checkPoly := by
    ext k
    rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse,
      natDegree_reverse_of_dvd_X_pow_sub_one hchk_dvd, revAt_invol]
  have hcyc : Submodule.euclideanDual (cyclicCodeOfGenPoly C.N C.g.reverse) =
      cyclicCodeOfGenPoly C.N C.checkPoly := by
    rw [euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hrev_mul, hchk_rev_rev]
  refine ⟨hdual, hdual.trans hcyc, ?_⟩
  rw [finrank_ker_vecMulLinear, C.rank_HZ]
  have hle : C.g.natDegree ≤ C.N := C.natDegree_g_le_N
  omega

/-- **Theorem 1 (item 3, Z-sector cyclicity)**: `LinearMap.ker C.toCSSCode.hZ.vecMulLinear` is a
cyclic code. -/
theorem isCyclicCode_leftNullspace_HZ :
    IsCyclicCode (LinearMap.ker C.toCSSCode.hZ.vecMulLinear) := by
  rw [(C.leftNullspace_HZ_eq_cyclicCode_checkPoly).1]
  exact (isCyclicCode_cyclicCodeOfGenPoly C.g_reverse_dvd_X_pow_sub_one).euclideanDual

/-- **Rate–redundancy equality**: in every coprime BB code of length `n = 2N`, the stabilizer
redundancy density `rX / N = rZ / N` equals the quantum encoding rate `k / n`. -/
theorem rate_redundancy_eq :
    (redundancyX C.toCSSCode : ℚ) / C.N = (C.toCSSCode.logicalDim : ℚ) / C.length ∧
      (redundancyZ C.toCSSCode : ℚ) / C.N = (C.toCSSCode.logicalDim : ℚ) / C.length := by
  have hN : (C.N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne C.N)
  have hrX : (redundancyX C.toCSSCode : ℚ) = C.g.natDegree := by
    exact_mod_cast C.redundancyX_eq
  have hrZ : (redundancyZ C.toCSSCode : ℚ) = C.g.natDegree := by
    exact_mod_cast C.redundancyZ_eq
  have hk : (C.toCSSCode.logicalDim : ℚ) = 2 * C.g.natDegree := by
    exact_mod_cast C.logicalDim_eq
  have hn : (C.length : ℚ) = 2 * C.N := by
    change ((ℓ * m + ℓ * m : ℕ) : ℚ) = 2 * ((ℓ * m : ℕ) : ℚ)
    push_cast
    ring
  rw [hrX, hrZ, hk, hn]
  refine ⟨?_, ?_⟩ <;> field_simp [hN]

end CoprimeBBCode

end Papers.arxiv_2601_01137
