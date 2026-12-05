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

public import PaperLib.InformationTheory.Coding.BCHBound
public import Papers.arxiv_2601_01137.BivariateBicycle

import PaperLib.InformationTheory.Coding.SingletonBound
import TauCeti.InformationTheory.Coding.Reindex

/-!
# Syndrome Distance Bounds for Coprime Bivariate Bicycle Codes

This module formalizes the basis-independence, X/Z distance symmetry, BCH lower bound
(Theorem 2), and Singleton upper bound (Theorem 3) for the minimum Hamming distances `d_S^X`,
`d_S^Z` and one-round bounded-distance correction radii `t_S^X = ⌊(d_S^X - 1)/2⌋`,
`t_S^Z = ⌊(d_S^Z - 1)/2⌋` of the classical syndrome codes of coprime bivariate bicycle (BB) codes.

## Main declarations

* `Papers.arxiv_2601_01137.syndromeDistanceX_def`,
  `Papers.arxiv_2601_01137.syndromeDistanceZ_def`,
  `Papers.arxiv_2601_01137.syndromeDistanceX_eq_hammingMinDist_range`,
  `Papers.arxiv_2601_01137.syndromeDistanceZ_eq_hammingMinDist_range`: defining equations and
  basis-independence of the syndrome minimum distances `d_S^X` and `d_S^Z`.
* `Papers.arxiv_2601_01137.oneRoundRadiusX_def`,
  `Papers.arxiv_2601_01137.oneRoundRadiusZ_def`,
  `Papers.arxiv_2601_01137.two_mul_oneRoundRadiusX_add_one_le`,
  `Papers.arxiv_2601_01137.two_mul_oneRoundRadiusZ_add_one_le`: defining equations and
  bounded-distance packing inequalities `2 * t_S^{X/Z} + 1 ≤ d_S^{X/Z}`.
* `Papers.arxiv_2601_01137.CoprimeBBCode.syndromeDistanceZ_eq_syndromeDistanceX`,
  `Papers.arxiv_2601_01137.CoprimeBBCode.oneRoundRadiusZ_eq_oneRoundRadiusX`: equality of X- and
  Z-syndrome distances and radii (`d_S^Z = d_S^X` and `t_S^Z = t_S^X`) via coordinate reversal.
* `Papers.arxiv_2601_01137.CoprimeBBCode.bch_bound_syndromeDistanceX`,
  `Papers.arxiv_2601_01137.CoprimeBBCode.bch_bound_syndromeDistanceZ`,
  `Papers.arxiv_2601_01137.CoprimeBBCode.bch_bound_syndromeDistanceZ_of_reverse`: BCH lower
  bound `d_S^{X/Z} ≥ δ` from `δ - 1` consecutive powers of a primitive `N`-th root of unity
  (Theorem 2, `thm:BCH`).
* `Papers.arxiv_2601_01137.CoprimeBBCode.singleton_bound_syndromeDistance`,
  `Papers.arxiv_2601_01137.CoprimeBBCode.singleton_bound_oneRoundRadius`: Singleton upper
  bounds `d_S^{X/Z} ≤ deg g(z) + 1 = k / 2 + 1` and
  `t_S^{X/Z} ≤ ⌊deg g(z) / 2⌋ = ⌊k / 4⌋` for all coprime BB codes (Theorem 3,
  `thm:singleton-syndrome`).

## Source correspondence

* Section III-B (`Single-Shot_Decoding_from_Stabilizer_Redundancy_in_Bivariate_Bicycle_Codes5.tex`,
  lines 351–404): Theorem 2 (`thm:BCH`) and Theorem 3 (`thm:singleton-syndrome`).
* Target preprint: `arXiv:2601.01137v1`.

## Formalization notes

None in Section III-B; note that for `C_S^Z = cyclicCodeOfGenPoly N g.reverse`, Theorem 2 and
Theorem 3 apply equally because `C_S^Z` and `C_S^X = cyclicCodeOfGenPoly N g` are related by the
coordinate-reversal permutation `coordRevPerm N`, giving `d_S^Z = d_S^X`.
-/

public section

namespace Papers.arxiv_2601_01137

open Polynomial QuantumCoding TauCeti
open scoped Matrix

/-! ### Syndrome Code Minimum Distances and One-Round Correction Radii -/

/-- Defining equation for `syndromeDistanceX`. -/
theorem syndromeDistanceX_def {mX mZ n rX : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ))
    (RX : Matrix (Fin rX) (Fin mX) (ZMod 2)) :
    syndromeDistanceX C RX = (syndromeCodeX C RX : Set (Fin mX → ZMod 2)).hammingMinDist := rfl

/-- Defining equation for `syndromeDistanceZ`. -/
theorem syndromeDistanceZ_def {mX mZ n rZ : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ))
    (RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)) :
    syndromeDistanceZ C RZ = (syndromeCodeZ C RZ : Set (Fin mZ → ZMod 2)).hammingMinDist := rfl

/-- Basis-independence of `syndromeDistanceX`: for any left-nullspace basis `RX` of `C.hX`,
`d_S^X` equals the minimum Hamming distance of `LinearMap.range C.hX.mulVecLin`. -/
theorem syndromeDistanceX_eq_hammingMinDist_range {mX mZ n rX : ℕ}
    {C : CSSCode (Fin n) (Fin mX) (Fin mZ)} {RX : Matrix (Fin rX) (Fin mX) (ZMod 2)}
    (hRX : IsLeftNullspaceBasis C.hX RX) :
    syndromeDistanceX C RX =
      (LinearMap.range C.hX.mulVecLin : Set (Fin mX → ZMod 2)).hammingMinDist := by
  rw [syndromeDistanceX_def, syndromeCodeX_eq_range hRX]

/-- Basis-independence of `syndromeDistanceZ`: for any left-nullspace basis `RZ` of `C.hZ`,
`d_S^Z` equals the minimum Hamming distance of `LinearMap.range C.hZ.mulVecLin`. -/
theorem syndromeDistanceZ_eq_hammingMinDist_range {mX mZ n rZ : ℕ}
    {C : CSSCode (Fin n) (Fin mX) (Fin mZ)} {RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)}
    (hRZ : IsLeftNullspaceBasis C.hZ RZ) :
    syndromeDistanceZ C RZ =
      (LinearMap.range C.hZ.mulVecLin : Set (Fin mZ → ZMod 2)).hammingMinDist := by
  rw [syndromeDistanceZ_def, syndromeCodeZ_eq_range hRZ]

/-- Defining equation for `oneRoundRadiusX`. -/
theorem oneRoundRadiusX_def {mX mZ n rX : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ))
    (RX : Matrix (Fin rX) (Fin mX) (ZMod 2)) :
    oneRoundRadiusX C RX = (syndromeDistanceX C RX - 1) / 2 := rfl

/-- Defining equation for `oneRoundRadiusZ`. -/
theorem oneRoundRadiusZ_def {mX mZ n rZ : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ))
    (RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)) :
    oneRoundRadiusZ C RZ = (syndromeDistanceZ C RZ - 1) / 2 := rfl

/-- When `1 ≤ d_S^X`, the one-round radius satisfies `2 * t_S^X + 1 ≤ d_S^X`. -/
theorem two_mul_oneRoundRadiusX_add_one_le {mX mZ n rX : ℕ}
    (C : CSSCode (Fin n) (Fin mX) (Fin mZ)) (RX : Matrix (Fin rX) (Fin mX) (ZMod 2))
    (hd : 1 ≤ syndromeDistanceX C RX) :
    2 * oneRoundRadiusX C RX + 1 ≤ syndromeDistanceX C RX := by
  rw [oneRoundRadiusX_def]
  omega

/-- When `1 ≤ d_S^Z`, the one-round radius satisfies `2 * t_S^Z + 1 ≤ d_S^Z`. -/
theorem two_mul_oneRoundRadiusZ_add_one_le {mX mZ n rZ : ℕ}
    (C : CSSCode (Fin n) (Fin mX) (Fin mZ)) (RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2))
    (hd : 1 ≤ syndromeDistanceZ C RZ) :
    2 * oneRoundRadiusZ C RZ + 1 ≤ syndromeDistanceZ C RZ := by
  rw [oneRoundRadiusZ_def]
  omega

namespace CoprimeBBCode

variable {ℓ m : ℕ} (C : CoprimeBBCode ℓ m)

/-! ### X/Z Syndrome Distance Symmetry -/

/-- In every coprime BB code, the Z- and X-syndrome minimum distances coincide (`d_S^Z = d_S^X`),
because coordinate reversal `w ↦ w ∘ coordRevPerm C.N` is a Hamming-isometric isomorphism between
`cyclicCodeOfGenPoly C.N C.g.reverse` and `cyclicCodeOfGenPoly C.N C.g`. -/
theorem syndromeDistanceZ_eq_syndromeDistanceX {rX rZ : ℕ}
    {RX : Matrix (Fin rX) (Fin C.N) (ZMod 2)}
    (hRX : IsLeftNullspaceBasis C.toCSSCode.hX RX)
    {RZ : Matrix (Fin rZ) (Fin C.N) (ZMod 2)}
    (hRZ : IsLeftNullspaceBasis C.toCSSCode.hZ RZ) :
    syndromeDistanceZ C.toCSSCode RZ = syndromeDistanceX C.toCSSCode RX := by
  rw [syndromeDistanceZ_def, (C.syndromeCodeZ_eq_cyclicCode_reverse hRZ).1,
    syndromeDistanceX_def, (C.syndromeCodeX_eq_cyclicCode hRX).1]
  have hcode : cyclicCodeOfGenPoly C.N C.g.reverse =
      TauCeti.reindex (cyclicCodeOfGenPoly C.N C.g) (coordRevPerm C.N) := by
    have hinv : ∀ j : Fin C.N, coordRevPerm C.N (coordRevPerm C.N j) = j := by
      intro j
      rw [coordRevPerm_def]
      simp
    ext w
    rw [mem_cyclicCodeOfGenPoly, TauCeti.mem_reindex,
      ← dvd_codewordToPoly_coordRev_iff C.g_dvd_X_pow_sub_one, ← mem_cyclicCodeOfGenPoly]
    refine ⟨fun hw ↦ ⟨w ∘ coordRevPerm C.N, hw, fun j ↦ by simp [hinv]⟩, ?_⟩
    rintro ⟨x, hx, hxw⟩
    have heq : w ∘ coordRevPerm C.N = x := funext fun j ↦ by
      rw [Function.comp_apply, ← hxw, hinv]
    rwa [heq]
  rw [hcode, TauCeti.hammingMinDist_reindex]

/-- In every coprime BB code, the Z- and X-syndrome one-round correction radii coincide
(`t_S^Z = t_S^X`). -/
theorem oneRoundRadiusZ_eq_oneRoundRadiusX {rX rZ : ℕ}
    {RX : Matrix (Fin rX) (Fin C.N) (ZMod 2)}
    (hRX : IsLeftNullspaceBasis C.toCSSCode.hX RX)
    {RZ : Matrix (Fin rZ) (Fin C.N) (ZMod 2)}
    (hRZ : IsLeftNullspaceBasis C.toCSSCode.hZ RZ) :
    oneRoundRadiusZ C.toCSSCode RZ = oneRoundRadiusX C.toCSSCode RX := by
  rw [oneRoundRadiusZ_def, oneRoundRadiusX_def, C.syndromeDistanceZ_eq_syndromeDistanceX hRX hRZ]

/-! ### Theorem 2 (`thm:BCH`): BCH Bound for `C_S^X` and `C_S^Z` -/

/-- **Theorem 2 (X-sector, `thm:BCH`)**: if `α` is a primitive `N`-th root of unity in an extension
field `K` of `𝔽₂`, `2 ≤ δ`, `deg g(z) < N`, and `g(α^b) = g(α^(b+1)) = ⋯ = g(α^(b+δ-2)) = 0`, then
`d_S^X ≥ δ`. The strict degree bound `deg g(z) < N` ensures `C_S^X ≠ ⊥` (since `g(z) = z^N - 1`
gives `C_S^X = ⊥` with Hamming minimum distance `0` even though it vanishes at every `N`-th root
of unity). -/
theorem bch_bound_syndromeDistanceX {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {α : K} (hα : IsPrimitiveRoot α C.N) {b δ : ℕ} (hδ : 2 ≤ δ)
    (hdeg : C.g.natDegree < C.N)
    (hroots : ∀ j ∈ Finset.range (δ - 1), aeval (α ^ (b + j)) C.g = 0)
    {rX : ℕ} {RX : Matrix (Fin rX) (Fin C.N) (ZMod 2)}
    (hRX : IsLeftNullspaceBasis C.toCSSCode.hX RX) :
    δ ≤ syndromeDistanceX C.toCSSCode RX := by
  rw [syndromeDistanceX_def, (C.syndromeCodeX_eq_cyclicCode hRX).1]
  exact le_hammingMinDist_cyclicCodeOfGenPoly_of_dvd_of_aeval_pow_eq_zero
    hα hδ C.g_dvd_X_pow_sub_one hdeg hroots

/-- **Theorem 2 (Z-sector, `thm:BCH`)**: under the same consecutive-root hypothesis on `g(z)`, the
Z-syndrome code `C_S^Z = cyclicCodeOfGenPoly N g.reverse` also satisfies `d_S^Z ≥ δ`. -/
theorem bch_bound_syndromeDistanceZ {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {α : K} (hα : IsPrimitiveRoot α C.N) {b δ : ℕ} (hδ : 2 ≤ δ)
    (hdeg : C.g.natDegree < C.N)
    (hroots : ∀ j ∈ Finset.range (δ - 1), aeval (α ^ (b + j)) C.g = 0)
    {rZ : ℕ} {RZ : Matrix (Fin rZ) (Fin C.N) (ZMod 2)}
    (hRZ : IsLeftNullspaceBasis C.toCSSCode.hZ RZ) :
    δ ≤ syndromeDistanceZ C.toCSSCode RZ := by
  obtain ⟨RX, hRX⟩ := exists_isLeftNullspaceBasis C.toCSSCode.hX
  rw [C.syndromeDistanceZ_eq_syndromeDistanceX hRX hRZ]
  exact C.bch_bound_syndromeDistanceX hα hδ hdeg hroots hRX

/-- **Theorem 2 (Z-sector via `g*(z)`, `thm:BCH`)**: if `α` is a primitive `N`-th root of unity in
an extension field `K` of `𝔽₂`, `2 ≤ δ`, `deg g(z) < N`, and the reciprocal polynomial satisfies
`g*(α^b) = g*(α^(b+1)) = ⋯ = g*(α^(b+δ-2)) = 0`, then `d_S^Z ≥ δ`. -/
theorem bch_bound_syndromeDistanceZ_of_reverse {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {α : K} (hα : IsPrimitiveRoot α C.N) {b δ : ℕ} (hδ : 2 ≤ δ)
    (hdeg : C.g.natDegree < C.N)
    (hroots : ∀ j ∈ Finset.range (δ - 1), aeval (α ^ (b + j)) C.g.reverse = 0)
    {rZ : ℕ} {RZ : Matrix (Fin rZ) (Fin C.N) (ZMod 2)}
    (hRZ : IsLeftNullspaceBasis C.toCSSCode.hZ RZ) :
    δ ≤ syndromeDistanceZ C.toCSSCode RZ := by
  rw [syndromeDistanceZ_def, (C.syndromeCodeZ_eq_cyclicCode_reverse hRZ).1]
  have hdeg_rev : C.g.reverse.natDegree < C.N := by
    rwa [natDegree_reverse_of_dvd_X_pow_sub_one C.g_dvd_X_pow_sub_one]
  exact le_hammingMinDist_cyclicCodeOfGenPoly_of_dvd_of_aeval_pow_eq_zero
    hα hδ C.g_reverse_dvd_X_pow_sub_one hdeg_rev hroots

/-! ### Theorem 3 (`thm:singleton-syndrome`): Singleton Bound for `d_S` and `t_S` -/

/-- **Theorem 3 (Part 1, `thm:singleton-syndrome`)**: for every coprime BB code, the syndrome
minimum distances satisfy `d_S^X ≤ deg g(z) + 1` and `d_S^Z ≤ deg g(z) + 1`, equivalently
`2 * d_S^{X/Z} ≤ k + 2`. -/
theorem singleton_bound_syndromeDistance
    {rX rZ : ℕ} {RX : Matrix (Fin rX) (Fin C.N) (ZMod 2)}
    (hRX : IsLeftNullspaceBasis C.toCSSCode.hX RX)
    {RZ : Matrix (Fin rZ) (Fin C.N) (ZMod 2)}
    (hRZ : IsLeftNullspaceBasis C.toCSSCode.hZ RZ) :
    syndromeDistanceX C.toCSSCode RX ≤ C.g.natDegree + 1 ∧
      syndromeDistanceZ C.toCSSCode RZ ≤ C.g.natDegree + 1 ∧
      2 * syndromeDistanceX C.toCSSCode RX ≤ C.toCSSCode.logicalDim + 2 ∧
      2 * syndromeDistanceZ C.toCSSCode RZ ≤ C.toCSSCode.logicalDim + 2 := by
  have hk := C.logicalDim_eq
  have hle : C.g.natDegree ≤ C.N := C.natDegree_g_le_N
  by_cases hdeg : C.g.natDegree < C.N
  · have hX_info := C.syndromeCodeX_eq_cyclicCode hRX
    have hZ_info := C.syndromeCodeZ_eq_cyclicCode_reverse hRZ
    have hX_ne : syndromeCodeX C.toCSSCode RX ≠ ⊥ := by
      intro hbot
      have hfr := hX_info.2
      rw [hbot, finrank_bot] at hfr
      omega
    have hZ_ne : syndromeCodeZ C.toCSSCode RZ ≠ ⊥ := by
      intro hbot
      have hfr := hZ_info.2
      rw [hbot, finrank_bot] at hfr
      omega
    have hsbX := finrank_add_hammingMinDist_le_card_add_one hX_ne
    have hsbZ := finrank_add_hammingMinDist_le_card_add_one hZ_ne
    rw [hX_info.2, Fintype.card_fin, ← syndromeDistanceX_def] at hsbX
    rw [hZ_info.2, Fintype.card_fin, ← syndromeDistanceZ_def] at hsbZ
    refine ⟨by omega, by omega, by omega, by omega⟩
  · have hfrX : Module.finrank (ZMod 2) (syndromeCodeX C.toCSSCode RX) = 0 := by
      rw [(C.syndromeCodeX_eq_cyclicCode hRX).2]
      omega
    have hbotX : syndromeCodeX C.toCSSCode RX = ⊥ := Submodule.finrank_eq_zero.mp hfrX
    have hdX0 : syndromeDistanceX C.toCSSCode RX = 0 := by
      rw [syndromeDistanceX_def, hbotX, Submodule.bot_coe]
      exact Set.hammingMinDist_eq_zero_of_subsingleton Set.subsingleton_singleton
    have hdZ0 : syndromeDistanceZ C.toCSSCode RZ = 0 := by
      rw [C.syndromeDistanceZ_eq_syndromeDistanceX hRX hRZ, hdX0]
    refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Theorem 3 (Part 2, `thm:singleton-syndrome`)**: for every coprime BB code, the one-round
measurement radii `t_S^{X/Z} = ⌊(d_S^{X/Z} - 1)/2⌋` obey
`t_S^{X/Z} ≤ ⌊deg g(z) / 2⌋ = ⌊k / 4⌋`. -/
theorem singleton_bound_oneRoundRadius
    {rX rZ : ℕ} {RX : Matrix (Fin rX) (Fin C.N) (ZMod 2)}
    (hRX : IsLeftNullspaceBasis C.toCSSCode.hX RX)
    {RZ : Matrix (Fin rZ) (Fin C.N) (ZMod 2)}
    (hRZ : IsLeftNullspaceBasis C.toCSSCode.hZ RZ) :
    oneRoundRadiusX C.toCSSCode RX ≤ C.g.natDegree / 2 ∧
      oneRoundRadiusZ C.toCSSCode RZ ≤ C.g.natDegree / 2 ∧
      oneRoundRadiusX C.toCSSCode RX ≤ C.toCSSCode.logicalDim / 4 ∧
      oneRoundRadiusZ C.toCSSCode RZ ≤ C.toCSSCode.logicalDim / 4 := by
  obtain ⟨hdX, hdZ, _, _⟩ := C.singleton_bound_syndromeDistance hRX hRZ
  have hk := C.logicalDim_eq
  rw [oneRoundRadiusX_def, oneRoundRadiusZ_def]
  refine ⟨by omega, by omega, by omega, by omega⟩

end CoprimeBBCode

end Papers.arxiv_2601_01137
