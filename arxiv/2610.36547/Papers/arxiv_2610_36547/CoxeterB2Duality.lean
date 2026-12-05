module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shota Maehara, "On an exponent-preserving
   duality for Coxeter multiarrangements of type $B_2$", arXiv:2610.36547,
   https://arxiv.org/abs/2610.36547. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36547.ApolarPairing
public import Papers.arxiv_2610_36547.DimensionTwoReduction
public import PaperLib.Geometry.HyperplaneArrangement.PeakPoint
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.CharP.Lemmas

/-!
# Exponent-Preserving Duality for Coxeter Multiarrangements of Type `B₂`

Formalizes the Coxeter arrangement `A(B₂)` in `Fin 2 → K` (reusing the canonical definitions and
basic properties from `PaperLib.Geometry.HyperplaneArrangement.PeakPoint`, together with its
characteristic-`2` degeneration), the dual multiplicity `m^⊥` (`m^⊥(H) + m(H) = |m| / 2`), its
involution and balancedness properties, the prime-characteristic border case
`|m| ∈ {2p, 2p + 2}`, the isomorphism `ker σ ≃ₗ[K] D(A(B₂), m^⊥)_{s - 1}`, the main
exponent-preserving duality theorem (`arXiv:2610.36547v1`, Section 1 and Section 3), and
standalone non-vacuity witnesses in characteristic zero and positive characteristic.

## Main declarations

* `Papers.arxiv_2610_36547.coxeterB2LineX`, `Papers.arxiv_2610_36547.coxeterB2LineY`,
  `Papers.arxiv_2610_36547.coxeterB2LineXSubY`,
  `Papers.arxiv_2610_36547.coxeterB2LineXAddY`,
  `Papers.arxiv_2610_36547.coxeterB2Arrangement`,
  `Papers.arxiv_2610_36547.coxeterB2Arrangement_char_two`:
  the four reflecting lines `x = 0`, `y = 0`, `x - y = 0`, `x + y = 0`, the arrangement `A(B₂)`,
  and its characteristic-`2` degeneration `xy(x - y)(x + y) = xy(x + y)^2`.
* `Papers.arxiv_2610_36547.dualMultiplicity`,
  `Papers.arxiv_2610_36547.pos_dualMultiplicity`,
  `Papers.arxiv_2610_36547.dualMultiplicity_add`,
  `Papers.arxiv_2610_36547.dualMultiplicity_involutive`,
  `Papers.arxiv_2610_36547.sum_dualMultiplicity`,
  `Papers.arxiv_2610_36547.isBalancedMulti_dualMultiplicity`:
  the apolar-dual multiplicity `m^⊥` and its algebraic properties.
* `Papers.arxiv_2610_36547.multiExponents_coxeterB2_border`:
  positive-characteristic border case (`|m| = 2p` or `2p + 2`).
* `Papers.arxiv_2610_36547.kerSigmaEquivLogDerDual`,
  `Papers.arxiv_2610_36547.homogLogDerDim_coxeterB2_eq_dual`:
  isomorphism `ker σ ≃ₗ[K] D(A(B₂), m^⊥)_{s - 1}` and resulting dimension equality.
* `Papers.arxiv_2610_36547.multiExponents_coxeterB2_dual`,
  `Papers.arxiv_2610_36547.exists_multiExponents_coxeterB2_dual_charZero`,
  `Papers.arxiv_2610_36547.exists_multiExponents_coxeterB2_dual_charPos`:
  exponent-preserving duality `exp(A(B₂), m^⊥) = exp(A(B₂), m)` for balanced even-size
  multiplicities when `ringChar K = 0` or `3 ≤ ringChar K ∧ |m| ≤ 2 * ringChar K + 2`, together
  with non-vacuity witnesses over `ℚ` and `ZMod 3`.

## Source correspondence

- `100_section1.tex`: Definition `definition:dual`,
  characteristic-`2` degeneration, Theorem `theorem:main`.
- `300_section3.tex`: Corollary `corollary:border`, Proof of
  `theorem:main`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36547

open scoped LinearAlgebra.Projectivization Finset
open HyperplaneArrangement
open Module (Dual finrank)
open MvPolynomial (C X pderiv homogeneousSubmodule)

/-! ### 1. The Coxeter arrangement `A(B₂)` and dual multiplicity `m^⊥` -/

section CoxeterB2Lines

private noncomputable def b2FormX (K : Type*) [Field K] : Dual K (Fin 2 → K) :=
  LinearMap.proj (R := K) (0 : Fin 2)

private noncomputable def b2FormY (K : Type*) [Field K] : Dual K (Fin 2 → K) :=
  LinearMap.proj (R := K) (1 : Fin 2)

private noncomputable def b2FormXSubY (K : Type*) [Field K] : Dual K (Fin 2 → K) :=
  (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) - LinearMap.proj (1 : Fin 2)

private noncomputable def b2FormXAddY (K : Type*) [Field K] : Dual K (Fin 2 → K) :=
  (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) + LinearMap.proj (1 : Fin 2)

private lemma b2FormX_ne_zero (K : Type*) [Field K] : b2FormX K ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single 0 (1 : K))
  simp [b2FormX] at this

private lemma b2FormY_ne_zero (K : Type*) [Field K] : b2FormY K ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single 1 (1 : K))
  simp [b2FormY] at this

private lemma b2FormXSubY_ne_zero (K : Type*) [Field K] : b2FormXSubY K ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single 0 (1 : K))
  simp [b2FormXSubY] at this

private lemma b2FormXAddY_ne_zero (K : Type*) [Field K] : b2FormXAddY K ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single 0 (1 : K))
  simp [b2FormXAddY] at this

private lemma linearPoly_b2FormX (K : Type*) [Field K] :
    linearPoly (b2FormX K) = (X 0 : MvPolynomial (Fin 2) K) := by
  rw [linearPoly_def, Fin.sum_univ_two]
  simp [b2FormX]

private lemma linearPoly_b2FormY (K : Type*) [Field K] :
    linearPoly (b2FormY K) = (X 1 : MvPolynomial (Fin 2) K) := by
  rw [linearPoly_def, Fin.sum_univ_two]
  simp [b2FormY]

private lemma linearPoly_b2FormXSubY (K : Type*) [Field K] :
    linearPoly (b2FormXSubY K) = (X 0 - X 1 : MvPolynomial (Fin 2) K) := by
  rw [linearPoly_def, Fin.sum_univ_two]
  simp [b2FormXSubY, sub_eq_add_neg]

private lemma linearPoly_b2FormXAddY (K : Type*) [Field K] :
    linearPoly (b2FormXAddY K) = (X 0 + X 1 : MvPolynomial (Fin 2) K) := by
  rw [linearPoly_def, Fin.sum_univ_two]
  simp [b2FormXAddY]

/-- The line `x = 0` in `ℙ K (Dual K (Fin 2 → K))`. -/
public noncomputable abbrev coxeterB2LineX (K : Type*) [Field K] : ℙ K (Dual K (Fin 2 → K)) :=
  HyperplaneArrangement.coxeterB2LineX K

/-- The line `y = 0` in `ℙ K (Dual K (Fin 2 → K))`. -/
public noncomputable abbrev coxeterB2LineY (K : Type*) [Field K] : ℙ K (Dual K (Fin 2 → K)) :=
  HyperplaneArrangement.coxeterB2LineY K

/-- The line `x - y = 0` in `ℙ K (Dual K (Fin 2 → K))`. -/
public noncomputable abbrev coxeterB2LineXSubY (K : Type*) [Field K] :
    ℙ K (Dual K (Fin 2 → K)) :=
  HyperplaneArrangement.coxeterB2LineXSubY K

/-- The line `x + y = 0` in `ℙ K (Dual K (Fin 2 → K))`. -/
public noncomputable abbrev coxeterB2LineXAddY (K : Type*) [Field K] :
    ℙ K (Dual K (Fin 2 → K)) :=
  HyperplaneArrangement.coxeterB2LineXAddY K

private lemma coxeterB2LineX_eq_mk (K : Type*) [Field K] :
    coxeterB2LineX K = Projectivization.mk K (b2FormX K) (b2FormX_ne_zero K) :=
  PaperLib.Projectivization.hyperplane_injective (by
    rw [coxeterB2LineX, HyperplaneArrangement.hyperplane_coxeterB2LineX,
      PaperLib.Projectivization.hyperplane_mk, b2FormX])

private lemma coxeterB2LineY_eq_mk (K : Type*) [Field K] :
    coxeterB2LineY K = Projectivization.mk K (b2FormY K) (b2FormY_ne_zero K) :=
  PaperLib.Projectivization.hyperplane_injective (by
    rw [coxeterB2LineY, HyperplaneArrangement.hyperplane_coxeterB2LineY,
      PaperLib.Projectivization.hyperplane_mk, b2FormY])

private lemma coxeterB2LineXSubY_eq_mk (K : Type*) [Field K] :
    coxeterB2LineXSubY K = Projectivization.mk K (b2FormXSubY K) (b2FormXSubY_ne_zero K) :=
  PaperLib.Projectivization.hyperplane_injective (by
    rw [coxeterB2LineXSubY, HyperplaneArrangement.hyperplane_coxeterB2LineXSubY,
      PaperLib.Projectivization.hyperplane_mk, b2FormXSubY])

private lemma coxeterB2LineXAddY_eq_mk (K : Type*) [Field K] :
    coxeterB2LineXAddY K = Projectivization.mk K (b2FormXAddY K) (b2FormXAddY_ne_zero K) :=
  PaperLib.Projectivization.hyperplane_injective (by
    rw [coxeterB2LineXAddY, HyperplaneArrangement.hyperplane_coxeterB2LineXAddY,
      PaperLib.Projectivization.hyperplane_mk, b2FormXAddY])

private lemma two_ne_zero_of_ringChar_ne_two (K : Type*) [Field K] (hp : ringChar K ≠ 2) :
    (2 : K) ≠ 0 := by
  have : CharP K (ringChar K) := ringChar.charP K
  rw [ne_eq, ← Nat.cast_two (R := K), CharP.cast_eq_zero_iff K (ringChar K)]
  intro hdvd
  have hp_prime := (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right
    (fun hp0 ↦ by simp [hp0] at hdvd)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact hp_prime.ne_one h1
  · exact hp h2

/-- Distinctness of `H_x` and `H_y` in `A(B₂)`. -/
public theorem coxeterB2LineX_ne_Y (K : Type*) [Field K] :
    coxeterB2LineX K ≠ coxeterB2LineY K :=
  HyperplaneArrangement.coxeterB2LineX_ne_Y K

/-- Distinctness of `H_x` and `H_{x-y}` in `A(B₂)`. -/
public theorem coxeterB2LineX_ne_XSubY (K : Type*) [Field K] :
    coxeterB2LineX K ≠ coxeterB2LineXSubY K :=
  HyperplaneArrangement.coxeterB2LineX_ne_XSubY K

/-- Distinctness of `H_x` and `H_{x+y}` in `A(B₂)`. -/
public theorem coxeterB2LineX_ne_XAddY (K : Type*) [Field K] :
    coxeterB2LineX K ≠ coxeterB2LineXAddY K :=
  HyperplaneArrangement.coxeterB2LineX_ne_XAddY K

/-- Distinctness of `H_y` and `H_{x-y}` in `A(B₂)`. -/
public theorem coxeterB2LineY_ne_XSubY (K : Type*) [Field K] :
    coxeterB2LineY K ≠ coxeterB2LineXSubY K :=
  HyperplaneArrangement.coxeterB2LineY_ne_XSubY K

/-- Distinctness of `H_y` and `H_{x+y}` in `A(B₂)`. -/
public theorem coxeterB2LineY_ne_XAddY (K : Type*) [Field K] :
    coxeterB2LineY K ≠ coxeterB2LineXAddY K :=
  HyperplaneArrangement.coxeterB2LineY_ne_XAddY K

/-- Distinctness of `H_{x-y}` and `H_{x+y}` in `A(B₂)` when `ringChar K ≠ 2`. -/
public theorem coxeterB2LineXSubY_ne_XAddY (K : Type*) [Field K] (hp : ringChar K ≠ 2) :
    coxeterB2LineXSubY K ≠ coxeterB2LineXAddY K :=
  HyperplaneArrangement.coxeterB2LineXSubY_ne_XAddY K hp

/-- The Coxeter arrangement `A(B₂) = {H_x, H_y, H_{x-y}, H_{x+y}}` in `Fin 2 → K`. -/
public noncomputable abbrev coxeterB2Arrangement (K : Type*) [Field K] :
    Finset (ℙ K (Dual K (Fin 2 → K))) :=
  HyperplaneArrangement.coxeterB2Arrangement K

/-- Membership characterization for `coxeterB2Arrangement K`. -/
public theorem mem_coxeterB2Arrangement_iff (K : Type*) [Field K]
    {H : ℙ K (Dual K (Fin 2 → K))} :
    H ∈ coxeterB2Arrangement K ↔
      H = coxeterB2LineX K ∨ H = coxeterB2LineY K ∨
        H = coxeterB2LineXSubY K ∨ H = coxeterB2LineXAddY K :=
  HyperplaneArrangement.mem_coxeterB2Arrangement_iff K H

/-- Cardinality of `coxeterB2Arrangement K` away from characteristic `2`. -/
public theorem card_coxeterB2Arrangement (K : Type*) [Field K] (hp : ringChar K ≠ 2) :
    (coxeterB2Arrangement K).card = 4 :=
  HyperplaneArrangement.card_coxeterB2Arrangement K hp

/-- Multiplicity sum over `coxeterB2Arrangement K` away from characteristic `2`. -/
public theorem sum_coxeterB2Arrangement (K : Type*) [Field K] (hp : ringChar K ≠ 2)
    (m : ℙ K (Dual K (Fin 2 → K)) → ℕ) :
    ∑ H ∈ coxeterB2Arrangement K, m H =
      m (coxeterB2LineX K) + m (coxeterB2LineY K) +
        m (coxeterB2LineXSubY K) + m (coxeterB2LineXAddY K) :=
  HyperplaneArrangement.sum_coxeterB2Arrangement K hp m

private lemma associated_linearPoly_rep_of_mk_eq {K : Type*} [Field K]
    {H : ℙ K (Dual K (Fin 2 → K))} {α : Dual K (Fin 2 → K)} (hα : α ≠ 0)
    (hmk : Projectivization.mk K α hα = H) :
    ∃ c : Kˣ, H.rep = (c : K) • α ∧ linearPoly H.rep = C (c : K) * linearPoly α := by
  have heq : Projectivization.mk K α hα = Projectivization.mk K H.rep H.rep_ne_zero := by
    rw [hmk, Projectivization.mk_rep]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K α H.rep hα H.rep_ne_zero).mp heq
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hα (by simpa using hc.symm)
  let u : Kˣ := (Units.mk0 c hc0)⁻¹
  have hrep : H.rep = (u : K) • α := by
    rw [← hc]
    change H.rep = c⁻¹ • (c • H.rep)
    rw [inv_smul_smul₀ hc0]
  refine ⟨u, hrep, ?_⟩
  rw [hrep, linearPoly_smul]

/-- The multi-defining polynomial of `A(B₂)` is associated to
`x^{m(H_x)} y^{m(H_y)} (x - y)^{m(H_{x-y})} (x + y)^{m(H_{x+y})}` when `ringChar K ≠ 2`. -/
public theorem associated_multiDefiningPoly_coxeterB2 (K : Type*) [Field K] (hp : ringChar K ≠ 2)
    (m : ℙ K (Dual K (Fin 2 → K)) → ℕ) :
    Associated (multiDefiningPoly (coxeterB2Arrangement K) m)
      ((X 0 : MvPolynomial (Fin 2) K) ^ m (coxeterB2LineX K) *
        (X 1 : MvPolynomial (Fin 2) K) ^ m (coxeterB2LineY K) *
        (X 0 - X 1 : MvPolynomial (Fin 2) K) ^ m (coxeterB2LineXSubY K) *
        (X 0 + X 1 : MvPolynomial (Fin 2) K) ^ m (coxeterB2LineXAddY K)) :=
  HyperplaneArrangement.associated_multiDefiningPoly_coxeterB2 K hp m

/-- The defining polynomial of `A(B₂)` is associated to `x y (x - y) (x + y)` when
`ringChar K ≠ 2`. -/
public theorem associated_definingPoly_coxeterB2 (K : Type*) [Field K] (hp : ringChar K ≠ 2) :
    Associated (definingPoly (coxeterB2Arrangement K))
      ((X 0 : MvPolynomial (Fin 2) K) * X 1 * (X 0 - X 1) * (X 0 + X 1)) :=
  HyperplaneArrangement.associated_definingPoly_coxeterB2 K hp

/-- Characteristic-`2` degeneration of `A(B₂)`: `H_{x-y} = H_{x+y}`, `|A(B₂)| = 3`,
`Q(A(B₂))` is associated to `x y (x + y)`, and `x y (x - y) (x + y) = x y (x + y)^2`. -/
public theorem coxeterB2Arrangement_char_two (K : Type*) [Field K] (hp : ringChar K = 2) :
    coxeterB2LineXSubY K = coxeterB2LineXAddY K ∧
      (coxeterB2Arrangement K).card = 3 ∧
      Associated (definingPoly (coxeterB2Arrangement K))
        ((X 0 : MvPolynomial (Fin 2) K) * X 1 * (X 0 + X 1)) ∧
      (X 0 : MvPolynomial (Fin 2) K) * X 1 * (X 0 - X 1) * (X 0 + X 1) =
        X 0 * X 1 * (X 0 + X 1) ^ 2 := by
  refine ⟨HyperplaneArrangement.coxeterB2LineXSubY_eq_XAddY K hp,
    HyperplaneArrangement.card_coxeterB2Arrangement_char_two K hp,
    HyperplaneArrangement.associated_definingPoly_coxeterB2_char_two K hp, ?_⟩
  have htwo : (2 : K) = 0 := (CharP.cast_eq_zero_iff K (ringChar K) 2).mpr (by simp [hp])
  have hneg : -(X 1 : MvPolynomial (Fin 2) K) = X 1 := by
    have hsum : (X 1 : MvPolynomial (Fin 2) K) + X 1 = 0 := by
      calc (X 1 : MvPolynomial (Fin 2) K) + X 1
          = C (2 : K) * X 1 := by
              simp only [map_ofNat]
              ring
        _ = 0 := by rw [htwo, map_zero, zero_mul]
    exact add_eq_zero_iff_neg_eq.mp hsum
  rw [sub_eq_add_neg, hneg]
  ring

/-- Membership characterization in `logDerMultiSubmodule (coxeterB2Arrangement K) m`. -/
theorem mem_logDerMultiSubmodule_coxeterB2_iff {K : Type*} [Field K]
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    {θ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)} :
    θ ∈ logDerMultiSubmodule (coxeterB2Arrangement K) m ↔
      (X 0 : MvPolynomial (Fin 2) K) ^ m (coxeterB2LineX K) ∣ θ (X 0) ∧
      (X 1 : MvPolynomial (Fin 2) K) ^ m (coxeterB2LineY K) ∣ θ (X 1) ∧
      (X 0 - X 1 : MvPolynomial (Fin 2) K) ^ m (coxeterB2LineXSubY K) ∣ θ (X 0 - X 1) ∧
      (X 0 + X 1 : MvPolynomial (Fin 2) K) ^ m (coxeterB2LineXAddY K) ∣ θ (X 0 + X 1) := by
  rw [mem_logDerMultiSubmodule_iff]
  have hx := dvd_deriv_linearPoly_pow_iff_of_mk_eq (b2FormX_ne_zero K)
    (coxeterB2LineX_eq_mk K).symm (m (coxeterB2LineX K)) θ
  have hy := dvd_deriv_linearPoly_pow_iff_of_mk_eq (b2FormY_ne_zero K)
    (coxeterB2LineY_eq_mk K).symm (m (coxeterB2LineY K)) θ
  have hm := dvd_deriv_linearPoly_pow_iff_of_mk_eq (b2FormXSubY_ne_zero K)
    (coxeterB2LineXSubY_eq_mk K).symm (m (coxeterB2LineXSubY K)) θ
  have hadd := dvd_deriv_linearPoly_pow_iff_of_mk_eq (b2FormXAddY_ne_zero K)
    (coxeterB2LineXAddY_eq_mk K).symm (m (coxeterB2LineXAddY K)) θ
  rw [linearPoly_b2FormX] at hx
  rw [linearPoly_b2FormY] at hy
  rw [linearPoly_b2FormXSubY] at hm
  rw [linearPoly_b2FormXAddY] at hadd
  constructor
  · intro h
    exact ⟨hx.mpr (h _ ((mem_coxeterB2Arrangement_iff K).mpr (Or.inl rfl))),
      hy.mpr (h _ ((mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inl rfl)))),
      hm.mpr (h _ ((mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inl rfl))))),
      hadd.mpr (h _ ((mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inr rfl)))))⟩
  · rintro ⟨h1, h2, h3, h4⟩ H hH
    rcases (mem_coxeterB2Arrangement_iff K).mp hH with rfl | rfl | rfl | rfl
    · exact hx.mp h1
    · exact hy.mp h2
    · exact hm.mp h3
    · exact hadd.mp h4

/-- `coxeterB2Arrangement K` is defined over the prime subfield `𝔽_p` whenever
`p = ringChar K > 0`. -/
theorem isDefinedOverPrimeField_coxeterB2Arrangement (K : Type*) [Field K]
    (hp : 0 < ringChar K) :
    IsDefinedOverPrimeField (coxeterB2Arrangement K) := by
  rw [isDefinedOverPrimeField_def]
  refine ⟨hp, fun H hH ↦ ?_⟩
  rcases (mem_coxeterB2Arrangement_iff K).mp hH with rfl | rfl | rfl | rfl
  · refine ⟨b2FormX K, b2FormX_ne_zero K, (coxeterB2LineX_eq_mk K).symm, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨1, by simp [b2FormX]⟩
    · exact ⟨0, by simp [b2FormX]⟩
  · refine ⟨b2FormY K, b2FormY_ne_zero K, (coxeterB2LineY_eq_mk K).symm, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨0, by simp [b2FormY]⟩
    · exact ⟨1, by simp [b2FormY]⟩
  · refine ⟨b2FormXSubY K, b2FormXSubY_ne_zero K, (coxeterB2LineXSubY_eq_mk K).symm, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨1, by simp [b2FormXSubY]⟩
    · exact ⟨-1, by simp [b2FormXSubY]⟩
  · refine ⟨b2FormXAddY K, b2FormXAddY_ne_zero K, (coxeterB2LineXAddY_eq_mk K).symm, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨1, by simp [b2FormXAddY]⟩
    · exact ⟨1, by simp [b2FormXAddY]⟩

/-- The apolar-dual multiplicity `m^⊥(H) = |m| / 2 - m(H)` on `coxeterB2Arrangement K`. -/
noncomputable def dualMultiplicity (K : Type*) [Field K]
    (m : ℙ K (Dual K (Fin 2 → K)) → ℕ) : ℙ K (Dual K (Fin 2 → K)) → ℕ :=
  fun H ↦ (∑ J ∈ coxeterB2Arrangement K, m J) / 2 - m H

lemma dualMultiplicity_def (K : Type*) [Field K]
    (m : ℙ K (Dual K (Fin 2 → K)) → ℕ) (H : ℙ K (Dual K (Fin 2 → K))) :
    dualMultiplicity K m H = (∑ J ∈ coxeterB2Arrangement K, m J) / 2 - m H := by
  rw [dualMultiplicity]

/-- Positivity of the dual multiplicity: when `|m|` is even and `m` is balanced,
`1 ≤ m^⊥(H)` for every `H ∈ A(B₂)`. -/
theorem pos_dualMultiplicity {K : Type*} [Field K] {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    {H : ℙ K (Dual K (Fin 2 → K))} (hH : H ∈ coxeterB2Arrangement K) :
    1 ≤ dualMultiplicity K m H := by
  obtain ⟨s, hs⟩ := heven
  have hlt : m H < s := by
    have h2 := (isBalancedMulti_iff.mp hbal) H hH
    omega
  have hdiv : 2 * s / 2 = s := by omega
  rw [dualMultiplicity_def, show ∑ J ∈ coxeterB2Arrangement K, m J = 2 * s by omega, hdiv]
  omega

/-- Defining equation (`definition:dual`): when `|m|` is even and `m` is balanced,
`m^⊥(H) + m(H) = |m| / 2` for every `H ∈ A(B₂)`. -/
theorem dualMultiplicity_add {K : Type*} [Field K] {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    {H : ℙ K (Dual K (Fin 2 → K))} (hH : H ∈ coxeterB2Arrangement K) :
    dualMultiplicity K m H + m H = (∑ J ∈ coxeterB2Arrangement K, m J) / 2 := by
  obtain ⟨s, hs⟩ := heven
  have hlt : m H < s := by
    have h2 := (isBalancedMulti_iff.mp hbal) H hH
    omega
  have hdiv : 2 * s / 2 = s := by omega
  rw [dualMultiplicity_def, show ∑ J ∈ coxeterB2Arrangement K, m J = 2 * s by omega, hdiv]
  omega

/-- Size preservation: `|m^⊥| = |m|` when `ringChar K ≠ 2`, `|m|` is even, and `m` is
balanced. -/
theorem sum_dualMultiplicity {K : Type*} [Field K] (hp : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H)) :
    ∑ H ∈ coxeterB2Arrangement K, dualMultiplicity K m H =
      ∑ H ∈ coxeterB2Arrangement K, m H := by
  obtain ⟨s, hs⟩ := heven
  have hsum_eq : ∑ H ∈ coxeterB2Arrangement K, m H = 2 * s := by omega
  have hdiv : 2 * s / 2 = s := by omega
  have hle : ∀ H ∈ coxeterB2Arrangement K, m H ≤ s := fun H hH ↦ by
    have h2 := (isBalancedMulti_iff.mp hbal) H hH
    omega
  simp only [dualMultiplicity_def, hsum_eq, hdiv]
  zify
  rw [Finset.sum_congr rfl fun H hH ↦ Nat.cast_sub (hle H hH), Finset.sum_sub_distrib,
    Finset.sum_const, card_coxeterB2Arrangement K hp]
  have hz : ((∑ H ∈ coxeterB2Arrangement K, m H : ℕ) : ℤ) = 2 * (s : ℤ) := by
    exact_mod_cast hsum_eq
  simp only [nsmul_eq_mul, ← Nat.cast_sum, hz]
  ring

/-- Involution property: `(m^⊥)^⊥ = m` on `A(B₂)` when `ringChar K ≠ 2`, `|m|` is even, and
`m` is balanced. -/
theorem dualMultiplicity_involutive {K : Type*} [Field K] (hp : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    {H : ℙ K (Dual K (Fin 2 → K))} (hH : H ∈ coxeterB2Arrangement K) :
    dualMultiplicity K (dualMultiplicity K m) H = m H := by
  obtain ⟨s, hs⟩ := heven
  have hsum_eq : ∑ H ∈ coxeterB2Arrangement K, m H = 2 * s := by omega
  have hdiv : 2 * s / 2 = s := by omega
  have hsum_dual := sum_dualMultiplicity hp hbal ⟨s, hs⟩
  have hle : m H ≤ s := by
    have h2 := (isBalancedMulti_iff.mp hbal) H hH
    omega
  rw [dualMultiplicity_def, hsum_dual, dualMultiplicity_def, hsum_eq, hdiv]
  omega

/-- Balancedness of `m^⊥` when `ringChar K ≠ 2`, `1 ≤ m` on `A(B₂)`, `|m|` is even, and `m` is
balanced. -/
theorem isBalancedMulti_dualMultiplicity {K : Type*} [Field K] (hp : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H)) :
    IsBalancedMulti (coxeterB2Arrangement K) (dualMultiplicity K m) := by
  rw [isBalancedMulti_iff, sum_dualMultiplicity hp hbal heven]
  obtain ⟨s, hs⟩ := heven
  have hsum_eq : ∑ H ∈ coxeterB2Arrangement K, m H = 2 * s := by omega
  have hdiv : 2 * s / 2 = s := by omega
  intro H hH
  have hmH := hm1 H hH
  have h2 := (isBalancedMulti_iff.mp hbal) H hH
  rw [dualMultiplicity_def, hsum_eq, hdiv]
  omega

end CoxeterB2Lines

/-! ### 2. The prime-characteristic border case (`|m| ∈ {2p, 2p + 2}`) -/

section CoxeterB2Border

/-- Border-case exponent evaluation on `A(B₂)`: if `3 ≤ p = ringChar K`, `m` is balanced, and
`|m| = 2 * p ∨ |m| = 2 * p + 2`, then `exp(A(B₂), m) = {p, |m| - p}`. -/
theorem multiExponents_coxeterB2_of_balanced_border {K : Type*} [Field K]
    (hp3 : 3 ≤ ringChar K) {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (hsize : ∑ H ∈ coxeterB2Arrangement K, m H = 2 * ringChar K ∨
      ∑ H ∈ coxeterB2Arrangement K, m H = 2 * ringChar K + 2) :
    multiExponents (coxeterB2Arrangement K) m =
      {ringChar K, (∑ H ∈ coxeterB2Arrangement K, m H) - ringChar K} := by
  have hdef := isDefinedOverPrimeField_coxeterB2Arrangement K (by omega)
  have hmax : ∀ H ∈ coxeterB2Arrangement K, m H ≤ ringChar K := fun H hH ↦ by
    have h2 := (isBalancedMulti_iff.mp hbal) H hH
    omega
  have hhalf : 2 * ringChar K ≤ ∑ H ∈ coxeterB2Arrangement K, m H := by omega
  exact multiExponents_border hdef hmax hhalf

/-- **Corollary (`corollary:border`)**: the exponent-preserving duality holds for
`A(B₂)` when `3 ≤ p = ringChar K`, `1 ≤ m` on `A(B₂)`, `m` is balanced, and
`|m| = 2 * p ∨ |m| = 2 * p + 2`. -/
theorem multiExponents_coxeterB2_border {K : Type*} [Field K] (hp3 : 3 ≤ ringChar K)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (hsize : ∑ H ∈ coxeterB2Arrangement K, m H = 2 * ringChar K ∨
      ∑ H ∈ coxeterB2Arrangement K, m H = 2 * ringChar K + 2) :
    multiExponents (coxeterB2Arrangement K) (dualMultiplicity K m) =
      multiExponents (coxeterB2Arrangement K) m := by
  have hp2 : ringChar K ≠ 2 := by omega
  have heven : Even (∑ H ∈ coxeterB2Arrangement K, m H) := by
    rcases hsize with h | h
    · exact ⟨ringChar K, by omega⟩
    · exact ⟨ringChar K + 1, by omega⟩
  have hbal_dual := isBalancedMulti_dualMultiplicity hp2 hm1 hbal heven
  have hsum_dual := sum_dualMultiplicity hp2 hbal heven
  have hsize_dual : ∑ H ∈ coxeterB2Arrangement K, dualMultiplicity K m H = 2 * ringChar K ∨
      ∑ H ∈ coxeterB2Arrangement K, dualMultiplicity K m H = 2 * ringChar K + 2 := by
    rwa [hsum_dual]
  rw [multiExponents_coxeterB2_of_balanced_border hp3 hbal_dual hsize_dual,
    multiExponents_coxeterB2_of_balanced_border hp3 hbal hsize, hsum_dual]

end CoxeterB2Border

/-! ### 3. Isomorphism `ker σ ≃ₗ[K] D(A(B₂), m^⊥)_{s - 1}` and main duality theorem -/

section MainTheorem

private lemma dvd_C_unit_mul_iff {K : Type*} [Field K] (u : Kˣ)
    (a b : MvPolynomial (Fin 2) K) :
    C (u : K) * a ∣ b ↔ a ∣ b := by
  refine ⟨fun h ↦ dvd_trans ⟨C (u : K), by rw [mul_comm]⟩ h, fun ⟨q, hq⟩ ↦ ?_⟩
  refine ⟨C (↑u⁻¹ : K) * q, ?_⟩
  calc
    b = a * q := hq
    _ = (C (u : K) * a) * (C (↑u⁻¹ : K) * q) := by
        rw [mul_assoc, mul_left_comm a, ← mul_assoc (C (u : K)), ← map_mul,
          u.mul_inv, map_one, one_mul]

private lemma dvd_smul_unit_iff {K : Type*} [Field K] (u : Kˣ)
    (a b : MvPolynomial (Fin 2) K) :
    a ∣ (u : K) • b ↔ a ∣ b := by
  rw [MvPolynomial.smul_eq_C_mul]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨C (↑u⁻¹ : K) * q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨C (u : K) * q, by
    rw [hq]; ring⟩⟩
  calc
    b = C (↑u⁻¹ : K) * (C (u : K) * b) := by
        rw [← mul_assoc, ← map_mul, u.inv_mul, map_one, one_mul]
    _ = C (↑u⁻¹ : K) * (a * q) := by rw [hq]
    _ = a * (C (↑u⁻¹ : K) * q) := by ring

private lemma pderiv_zero_b2FormX {K : Type*} [Field K] :
    pderiv (R := K) (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 :=
  MvPolynomial.pderiv_X_self 0

private lemma pderiv_one_b2FormX {K : Type*} [Field K] :
    pderiv (R := K) (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 :=
  MvPolynomial.pderiv_X_of_ne (by decide)

private lemma pderiv_zero_b2FormY {K : Type*} [Field K] :
    pderiv (R := K) (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 :=
  MvPolynomial.pderiv_X_of_ne (by decide)

private lemma pderiv_one_b2FormY {K : Type*} [Field K] :
    pderiv (R := K) (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 :=
  MvPolynomial.pderiv_X_self 1

private lemma pderiv_zero_b2FormXSubY {K : Type*} [Field K] :
    pderiv (R := K) (0 : Fin 2) (X 0 - X 1 : MvPolynomial (Fin 2) K) = 1 := by
  simp [map_sub]

private lemma pderiv_one_b2FormXSubY {K : Type*} [Field K] :
    pderiv (R := K) (1 : Fin 2) (X 0 - X 1 : MvPolynomial (Fin 2) K) = -1 := by
  simp [map_sub]

private lemma pderiv_zero_b2FormXAddY {K : Type*} [Field K] :
    pderiv (R := K) (0 : Fin 2) (X 0 + X 1 : MvPolynomial (Fin 2) K) = 1 := by
  simp [map_add]

private lemma pderiv_one_b2FormXAddY {K : Type*} [Field K] :
    pderiv (R := K) (1 : Fin 2) (X 0 + X 1 : MvPolynomial (Fin 2) K) = 1 := by
  simp [map_add]

private lemma dvd_smul_inv_unit_iff {K : Type*} [Field K] (u : Kˣ)
    (a b : MvPolynomial (Fin 2) K) :
    a ∣ (u : K)⁻¹ • b ↔ a ∣ b := by
  simpa [Units.val_inv_eq_inv_val] using dvd_smul_unit_iff u⁻¹ a b

private lemma four_le_sum_of_pos {K : Type*} [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H) :
    4 ≤ ∑ H ∈ coxeterB2Arrangement K, m H := by
  have hsum : ∑ H ∈ coxeterB2Arrangement K, (1 : ℕ) ≤ ∑ H ∈ coxeterB2Arrangement K, m H :=
    Finset.sum_le_sum fun H hH ↦ hm1 H hH
  simpa [card_coxeterB2Arrangement K hp2] using hsum

private noncomputable def b2RepUnit {K : Type*} [Field K]
    (H : ℙ K (Dual K (Fin 2 → K))) (α : Dual K (Fin 2 → K)) (hα : α ≠ 0)
    (hmk : Projectivization.mk K α hα = H) : Kˣ :=
  Classical.choose (associated_linearPoly_rep_of_mk_eq hα hmk)

private lemma linearPoly_b2RepUnit {K : Type*} [Field K]
    (H : ℙ K (Dual K (Fin 2 → K))) (α : Dual K (Fin 2 → K)) (hα : α ≠ 0)
    (hmk : Projectivization.mk K α hα = H) :
    linearPoly H.rep = C (b2RepUnit H α hα hmk : K) * linearPoly α :=
  (Classical.choose_spec (associated_linearPoly_rep_of_mk_eq hα hmk)).2

private noncomputable def cxUnit (K : Type*) [Field K] : Kˣ :=
  b2RepUnit (coxeterB2LineX K) (b2FormX K) (b2FormX_ne_zero K) (coxeterB2LineX_eq_mk K).symm

private noncomputable def cyUnit (K : Type*) [Field K] : Kˣ :=
  b2RepUnit (coxeterB2LineY K) (b2FormY K) (b2FormY_ne_zero K) (coxeterB2LineY_eq_mk K).symm

private noncomputable def cmUnit (K : Type*) [Field K] : Kˣ :=
  b2RepUnit (coxeterB2LineXSubY K) (b2FormXSubY K) (b2FormXSubY_ne_zero K)
    (coxeterB2LineXSubY_eq_mk K).symm

private noncomputable def cpUnit (K : Type*) [Field K] : Kˣ :=
  b2RepUnit (coxeterB2LineXAddY K) (b2FormXAddY K) (b2FormXAddY_ne_zero K)
    (coxeterB2LineXAddY_eq_mk K).symm

private lemma linearPoly_lineX (K : Type*) [Field K] :
    linearPoly (coxeterB2LineX K).rep = C (cxUnit K : K) * X 0 := by
  rw [cxUnit, linearPoly_b2RepUnit _ (b2FormX K) (b2FormX_ne_zero K)
    (coxeterB2LineX_eq_mk K).symm, linearPoly_b2FormX]

private lemma linearPoly_lineY (K : Type*) [Field K] :
    linearPoly (coxeterB2LineY K).rep = C (cyUnit K : K) * X 1 := by
  rw [cyUnit, linearPoly_b2RepUnit _ (b2FormY K) (b2FormY_ne_zero K)
    (coxeterB2LineY_eq_mk K).symm, linearPoly_b2FormY]

private lemma linearPoly_lineXSubY (K : Type*) [Field K] :
    linearPoly (coxeterB2LineXSubY K).rep = C (cmUnit K : K) * (X 0 - X 1) := by
  rw [cmUnit, linearPoly_b2RepUnit _ (b2FormXSubY K) (b2FormXSubY_ne_zero K)
    (coxeterB2LineXSubY_eq_mk K).symm, linearPoly_b2FormXSubY]

private lemma linearPoly_lineXAddY (K : Type*) [Field K] :
    linearPoly (coxeterB2LineXAddY K).rep = C (cpUnit K : K) * (X 0 + X 1) := by
  rw [cpUnit, linearPoly_b2RepUnit _ (b2FormXAddY K) (b2FormXAddY_ne_zero K)
    (coxeterB2LineXAddY_eq_mk K).symm, linearPoly_b2FormXAddY]

private lemma sum_b2_finset {K : Type*} [Field K] (hp2 : ringChar K ≠ 2) {M : Type*}
    [AddCommMonoid M] (f : ℙ K (Dual K (Fin 2 → K)) → M) :
    ∑ H ∈ coxeterB2Arrangement K, f H =
      f (coxeterB2LineX K) + (f (coxeterB2LineY K) +
        (f (coxeterB2LineXSubY K) + f (coxeterB2LineXAddY K))) := by
  classical
  rw [coxeterB2Arrangement, HyperplaneArrangement.coxeterB2Arrangement_def,
    Finset.sum_insert (by
      simp [coxeterB2LineX_ne_Y, coxeterB2LineX_ne_XSubY, coxeterB2LineX_ne_XAddY]),
    Finset.sum_insert (by simp [coxeterB2LineY_ne_XSubY, coxeterB2LineY_ne_XAddY]),
    Finset.sum_insert (by simp [coxeterB2LineXSubY_ne_XAddY K hp2]),
    Finset.sum_singleton]

private lemma sigmaMap_b2_expand {K : Type*} [Field K] (hp2 : ringChar K ≠ 2)
    (m : ℙ K (Dual K (Fin 2 → K)) → ℕ) (n : ℕ)
    (B : LinearMap.BilinForm K (homogeneousSubmodule (Fin 2) K n))
    (g : ∀ H : coxeterB2Arrangement K,
      leftOrthogonal B (homogMulIdealSubmodule K (Fin 2) H.1.rep (m H.1) n)) :
    (sigmaMap (coxeterB2Arrangement K) m n B g 0 : MvPolynomial (Fin 2) K) =
      (cxUnit K : K) •
        (g ⟨coxeterB2LineX K, (mem_coxeterB2Arrangement_iff K).mpr (Or.inl rfl)⟩ :
          MvPolynomial (Fin 2) K) +
      (cmUnit K : K) •
        (g ⟨coxeterB2LineXSubY K,
          (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩ :
          MvPolynomial (Fin 2) K) +
      (cpUnit K : K) •
        (g ⟨coxeterB2LineXAddY K,
          (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩ :
          MvPolynomial (Fin 2) K) ∧
    (sigmaMap (coxeterB2Arrangement K) m n B g 1 : MvPolynomial (Fin 2) K) =
      (cyUnit K : K) •
        (g ⟨coxeterB2LineY K, (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inl rfl))⟩ :
          MvPolynomial (Fin 2) K) -
      (cmUnit K : K) •
        (g ⟨coxeterB2LineXSubY K,
          (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩ :
          MvPolynomial (Fin 2) K) +
      (cpUnit K : K) •
        (g ⟨coxeterB2LineXAddY K,
          (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩ :
          MvPolynomial (Fin 2) K) := by
  classical
  have hx_mem : coxeterB2LineX K ∈ coxeterB2Arrangement K :=
    (mem_coxeterB2Arrangement_iff K).mpr (Or.inl rfl)
  have hy_mem : coxeterB2LineY K ∈ coxeterB2Arrangement K :=
    (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inl rfl))
  have hm_mem : coxeterB2LineXSubY K ∈ coxeterB2Arrangement K :=
    (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hp_mem : coxeterB2LineXAddY K ∈ coxeterB2Arrangement K :=
    (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hsum_eq : ∀ i : Fin 2,
      (sigmaMap (coxeterB2Arrangement K) m n B g i : MvPolynomial (Fin 2) K) =
        ∑ H ∈ coxeterB2Arrangement K,
          if hH : H ∈ coxeterB2Arrangement K then
            (g ⟨H, hH⟩ : MvPolynomial (Fin 2) K) * pderiv i (linearPoly H.rep)
          else 0 := fun i ↦ by
    rw [sigmaMap_apply, ← Finset.sum_coe_sort (coxeterB2Arrangement K)
      fun H ↦ if hH : H ∈ coxeterB2Arrangement K then
        (g ⟨H, hH⟩ : MvPolynomial (Fin 2) K) * pderiv i (linearPoly H.rep) else 0]
    exact Finset.sum_congr rfl fun H _ ↦ by simp
  constructor
  · rw [hsum_eq 0, sum_b2_finset hp2]
    simp only [hx_mem, hy_mem, hm_mem, hp_mem, ↓reduceDIte,
      linearPoly_lineX, linearPoly_lineY, linearPoly_lineXSubY, linearPoly_lineXAddY,
      MvPolynomial.pderiv_C_mul, pderiv_zero_b2FormX, pderiv_zero_b2FormY,
      pderiv_zero_b2FormXSubY, pderiv_zero_b2FormXAddY, MvPolynomial.smul_eq_C_mul]
    ring
  · rw [hsum_eq 1, sum_b2_finset hp2]
    simp only [hx_mem, hy_mem, hm_mem, hp_mem, ↓reduceDIte,
      linearPoly_lineX, linearPoly_lineY, linearPoly_lineXSubY, linearPoly_lineXAddY,
      MvPolynomial.pderiv_C_mul, pderiv_one_b2FormX, pderiv_one_b2FormY,
      pderiv_one_b2FormXSubY, pderiv_one_b2FormXAddY, MvPolynomial.smul_eq_C_mul]
    ring

private noncomputable def b2KerSigmaToLogDer (K : Type*) [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    (hp_pair : ringChar K = 0 ∨
      (2 ≤ ringChar K ∧ ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) < ringChar K)) :
    LinearMap.ker (sigmaMap (coxeterB2Arrangement K) m
        ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)
        (apolarPairing K ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1))) →
      logDerHomogSubmodule K (Fin 2) (coxeterB2Arrangement K)
        (dualMultiplicity K m) ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) := by
  classical
  let A := coxeterB2Arrangement K
  let s := (∑ H ∈ A, m H) / 2
  let n := s - 1
  let B := apolarPairing K n
  have hs_sum : ∑ H ∈ A, m H = 2 * s := by
    obtain ⟨s', hs'⟩ := heven
    dsimp only [s, A] at *
    omega
  have h4 : 4 ≤ ∑ H ∈ A, m H := four_le_sum_of_pos hp2 hm1
  have hmn : ∀ H ∈ A, m H ≤ n := fun H hH ↦ by
    have h2 := (isBalancedMulti_iff.mp hbal) H hH
    dsimp only [n, s, A] at *
    omega
  have hdual_eq : ∀ H ∈ A, n - m H + 1 = dualMultiplicity K m H := fun H hH ↦ by
    have h2 := (isBalancedMulti_iff.mp hbal) H hH
    rw [dualMultiplicity_def]
    dsimp only [n, s, A] at *
    omega
  have hdual_le : ∀ H ∈ A, dualMultiplicity K m H ≤ n := fun H hH ↦ by
    have h1 := hm1 H hH
    have h2 := (isBalancedMulti_iff.mp hbal) H hH
    rw [dualMultiplicity_def]
    dsimp only [n, s, A] at *
    omega
  have hx_mem : coxeterB2LineX K ∈ A := (mem_coxeterB2Arrangement_iff K).mpr (Or.inl rfl)
  have hy_mem : coxeterB2LineY K ∈ A :=
    (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inl rfl))
  have hm_mem : coxeterB2LineXSubY K ∈ A :=
    (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hp_mem : coxeterB2LineXAddY K ∈ A :=
    (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hortho : ∀ H ∈ A,
      leftOrthogonal B (homogMulIdealSubmodule K (Fin 2) H.rep (m H) n) =
        homogMulIdealSubmodule K (Fin 2) H.rep (dualMultiplicity K m H) n := fun H hH ↦ by
    rw [← hdual_eq H hH]
    exact leftOrthogonal_apolarPairing_eq K n (m H) (hm1 H hH) (hmn H hH)
      hp_pair H.rep H.rep_ne_zero
  intro ⟨g, hg⟩
  let gx : MvPolynomial (Fin 2) K := (cxUnit K : K) • (g ⟨coxeterB2LineX K, hx_mem⟩ : _)
  let gy : MvPolynomial (Fin 2) K := (cyUnit K : K) • (g ⟨coxeterB2LineY K, hy_mem⟩ : _)
  let gm : MvPolynomial (Fin 2) K := (cmUnit K : K) • (g ⟨coxeterB2LineXSubY K, hm_mem⟩ : _)
  let gp : MvPolynomial (Fin 2) K := (cpUnit K : K) • (g ⟨coxeterB2LineXAddY K, hp_mem⟩ : _)
  have h0 : gx + gm + gp = 0 := by
    have hsig := congrArg (fun x ↦ (x 0 : MvPolynomial (Fin 2) K)) (LinearMap.mem_ker.mp hg)
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero] at hsig
    rw [(sigmaMap_b2_expand hp2 m n B g).1] at hsig
    exact hsig
  have h1 : gy - gm + gp = 0 := by
    have hsig := congrArg (fun x ↦ (x 1 : MvPolynomial (Fin 2) K)) (LinearMap.mem_ker.mp hg)
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero] at hsig
    rw [(sigmaMap_b2_expand hp2 m n B g).2] at hsig
    exact hsig
  let θ := coordDeriv ![gx, gy]
  have hθ_hom : IsHomogeneousDeriv θ n := isHomogeneousDeriv_iff.mpr fun i ↦ by
    fin_cases i
    · simpa [θ, coordDeriv_X, gx] using
        (MvPolynomial.mem_homogeneousSubmodule n _).mp
          ((homogeneousSubmodule (Fin 2) K n).smul_mem (cxUnit K : K)
            (g ⟨coxeterB2LineX K, hx_mem⟩).1.2)
    · simpa [θ, coordDeriv_X, gy] using
        (MvPolynomial.mem_homogeneousSubmodule n _).mp
          ((homogeneousSubmodule (Fin 2) K n).smul_mem (cyUnit K : K)
            (g ⟨coxeterB2LineY K, hy_mem⟩).1.2)
  have hdvd_fn : ∀ (H : ℙ K (Dual K (Fin 2 → K))) (hH : H ∈ A) (c : Kˣ)
      (αp : MvPolynomial (Fin 2) K), linearPoly H.rep = C (c : K) * αp →
      αp ^ dualMultiplicity K m H ∣
        (c : K) • (g ⟨H, hH⟩ : MvPolynomial (Fin 2) K) := fun H hH c αp hpoly ↦ by
    let val : homogeneousSubmodule (Fin 2) K n := (g ⟨H, hH⟩).1
    have hval : val ∈ leftOrthogonal B (homogMulIdealSubmodule K (Fin 2) H.rep (m H) n) :=
      (g ⟨H, hH⟩).2
    rw [hortho H hH, mem_homogMulIdealSubmodule_iff H.rep (hdual_le H hH),
      hpoly, mul_pow, ← map_pow] at hval
    have hdvd1 := (dvd_C_unit_mul_iff (c ^ dualMultiplicity K m H)
      (αp ^ dualMultiplicity K m H) _).mp (by simpa [Units.val_pow_eq_pow_val] using hval)
    exact (dvd_smul_unit_iff c (αp ^ dualMultiplicity K m H) _).mpr hdvd1
  have hθ_mem : θ ∈ logDerMultiSubmodule A (dualMultiplicity K m) := by
    rw [mem_logDerMultiSubmodule_coxeterB2_iff]
    have hx_dvd : X 0 ^ dualMultiplicity K m (coxeterB2LineX K) ∣ θ (X 0) := by
      simpa [θ, coordDeriv_X, gx] using hdvd_fn _ hx_mem (cxUnit K) _ (linearPoly_lineX K)
    have hy_dvd : X 1 ^ dualMultiplicity K m (coxeterB2LineY K) ∣ θ (X 1) := by
      simpa [θ, coordDeriv_X, gy] using hdvd_fn _ hy_mem (cyUnit K) _ (linearPoly_lineY K)
    have hm_dvd : (X 0 - X 1) ^ dualMultiplicity K m (coxeterB2LineXSubY K) ∣
        θ (X 0 - X 1) := by
      have hsub : θ (X 0 - X 1) = C (-2 : K) * gm := by
        rw [map_sub]
        simp only [θ, coordDeriv_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        change gx - gy = C (-2 : K) * gm
        calc
          gx - gy = (gx + gm + gp) - (gy - gm + gp) + C (-2 : K) * gm := by
              simp only [map_neg, map_ofNat]
              ring
          _ = C (-2 : K) * gm := by rw [h0, h1, sub_self, zero_add]
      rw [hsub]
      exact dvd_mul_of_dvd_right (hdvd_fn _ hm_mem (cmUnit K) _ (linearPoly_lineXSubY K)) _
    have hp_dvd : (X 0 + X 1) ^ dualMultiplicity K m (coxeterB2LineXAddY K) ∣
        θ (X 0 + X 1) := by
      have hadd : θ (X 0 + X 1) = C (-2 : K) * gp := by
        rw [map_add]
        simp only [θ, coordDeriv_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        change gx + gy = C (-2 : K) * gp
        calc
          gx + gy = (gx + gm + gp) + (gy - gm + gp) + C (-2 : K) * gp := by
              simp only [map_neg, map_ofNat]
              ring
          _ = C (-2 : K) * gp := by rw [h0, h1, add_zero, zero_add]
      rw [hadd]
      exact dvd_mul_of_dvd_right (hdvd_fn _ hp_mem (cpUnit K) _ (linearPoly_lineXAddY K)) _
    exact ⟨hx_dvd, hy_dvd, hm_dvd, hp_dvd⟩
  exact ⟨⟨θ, (mem_homogDerivSubmodule_iff K (Fin 2)).mpr hθ_hom⟩,
    (mem_logDerHomogSubmodule_iff).mpr hθ_mem⟩

private lemma b2KerSigmaToLogDer_apply_X (K : Type*) [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    (hp_pair : ringChar K = 0 ∨
      (2 ≤ ringChar K ∧ ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) < ringChar K))
    (g : LinearMap.ker (sigmaMap (coxeterB2Arrangement K) m
        ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)
        (apolarPairing K ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)))) :
    (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair g).1.1 (X 0) =
      (cxUnit K : K) •
        (g.1 ⟨coxeterB2LineX K, (mem_coxeterB2Arrangement_iff K).mpr (Or.inl rfl)⟩ :
          MvPolynomial (Fin 2) K) ∧
    (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair g).1.1 (X 1) =
      (cyUnit K : K) •
        (g.1 ⟨coxeterB2LineY K, (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inl rfl))⟩ :
          MvPolynomial (Fin 2) K) := by
  rcases g with ⟨g, hg⟩
  simp [b2KerSigmaToLogDer, coordDeriv_X]

private noncomputable def b2DualLogDerToKerSigma (K : Type*) [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    (hp_pair : ringChar K = 0 ∨
      (2 ≤ ringChar K ∧ ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) < ringChar K)) :
    logDerHomogSubmodule K (Fin 2) (coxeterB2Arrangement K)
        (dualMultiplicity K m) ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) →
      LinearMap.ker (sigmaMap (coxeterB2Arrangement K) m
        ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)
        (apolarPairing K ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1))) := by
  classical
  let A := coxeterB2Arrangement K
  let s := (∑ H ∈ A, m H) / 2
  let n := s - 1
  let B := apolarPairing K n
  have hs_sum : ∑ H ∈ A, m H = 2 * s := by
    obtain ⟨s', hs'⟩ := heven
    dsimp only [s, A] at *
    omega
  have h4 : 4 ≤ ∑ H ∈ A, m H := four_le_sum_of_pos hp2 hm1
  have hmn : ∀ H ∈ A, m H ≤ n := fun H hH ↦ by
    have h2 := (isBalancedMulti_iff.mp hbal) H hH
    dsimp only [n, s, A] at *
    omega
  have hdual_eq : ∀ H ∈ A, n - m H + 1 = dualMultiplicity K m H := fun H hH ↦ by
    have h2 := (isBalancedMulti_iff.mp hbal) H hH
    rw [dualMultiplicity_def]
    dsimp only [n, s, A] at *
    omega
  have hdual_le : ∀ H ∈ A, dualMultiplicity K m H ≤ n := fun H hH ↦ by
    have h1 := hm1 H hH
    have h2 := (isBalancedMulti_iff.mp hbal) H hH
    rw [dualMultiplicity_def]
    dsimp only [n, s, A] at *
    omega
  have hortho : ∀ H ∈ A,
      leftOrthogonal B (homogMulIdealSubmodule K (Fin 2) H.rep (m H) n) =
        homogMulIdealSubmodule K (Fin 2) H.rep (dualMultiplicity K m H) n := fun H hH ↦ by
    rw [← hdual_eq H hH]
    exact leftOrthogonal_apolarPairing_eq K n (m H) (hm1 H hH) (hmn H hH)
      hp_pair H.rep H.rep_ne_zero
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two K hp2
  intro ⟨⟨θ, hθ_hom⟩, hθ_mem⟩
  let fx : homogeneousSubmodule (Fin 2) K n :=
    ⟨θ (X 0), (MvPolynomial.mem_homogeneousSubmodule n _).mpr
      ((isHomogeneousDeriv_iff.mp ((mem_homogDerivSubmodule_iff K (Fin 2)).mp hθ_hom)) 0)⟩
  let fy : homogeneousSubmodule (Fin 2) K n :=
    ⟨θ (X 1), (MvPolynomial.mem_homogeneousSubmodule n _).mpr
      ((isHomogeneousDeriv_iff.mp ((mem_homogDerivSubmodule_iff K (Fin 2)).mp hθ_hom)) 1)⟩
  let qFun : ℙ K (Dual K (Fin 2 → K)) → homogeneousSubmodule (Fin 2) K n := fun H ↦
    if H = coxeterB2LineX K then (cxUnit K : K)⁻¹ • fx
    else if H = coxeterB2LineY K then (cyUnit K : K)⁻¹ • fy
    else if H = coxeterB2LineXSubY K then (cmUnit K : K)⁻¹ • ((-(2 : K)⁻¹) • (fx - fy))
    else (cpUnit K : K)⁻¹ • ((-(2 : K)⁻¹) • (fx + fy))
  have hmem_log := mem_logDerMultiSubmodule_coxeterB2_iff.mp
    ((mem_logDerHomogSubmodule_iff).mp hθ_mem)
  have hq_mem : ∀ H : A, qFun H.1 ∈
      leftOrthogonal B (homogMulIdealSubmodule K (Fin 2) H.1.rep (m H.1) n) := fun ⟨H, hH⟩ ↦ by
    rw [hortho H hH, mem_homogMulIdealSubmodule_iff H.rep (hdual_le H hH)]
    rcases (mem_coxeterB2Arrangement_iff K).mp hH with rfl | rfl | rfl | rfl
    · simp only [qFun, ↓reduceIte, Submodule.coe_smul_of_tower, linearPoly_lineX, mul_pow,
        ← map_pow]
      rw [← Units.val_pow_eq_pow_val, dvd_C_unit_mul_iff (cxUnit K ^ _),
        dvd_smul_inv_unit_iff (cxUnit K)]
      exact hmem_log.1
    · simp only [qFun, (coxeterB2LineX_ne_Y K).symm, ↓reduceIte,
        Submodule.coe_smul_of_tower, linearPoly_lineY, mul_pow, ← map_pow]
      rw [← Units.val_pow_eq_pow_val, dvd_C_unit_mul_iff (cyUnit K ^ _),
        dvd_smul_inv_unit_iff (cyUnit K)]
      exact hmem_log.2.1
    · simp only [qFun, (coxeterB2LineX_ne_XSubY K).symm, (coxeterB2LineY_ne_XSubY K).symm,
        ↓reduceIte, Submodule.coe_smul_of_tower, Submodule.coe_sub, linearPoly_lineXSubY,
        mul_pow, ← map_pow]
      rw [← Units.val_pow_eq_pow_val, dvd_C_unit_mul_iff (cmUnit K ^ _),
        dvd_smul_inv_unit_iff (cmUnit K)]
      have h_eq : (-(2 : K)⁻¹) • (fx.1 - fy.1) = C (-(2 : K)⁻¹) * θ (X 0 - X 1) := by
        rw [map_sub, MvPolynomial.smul_eq_C_mul]
      rw [h_eq]
      exact dvd_mul_of_dvd_right hmem_log.2.2.1 _
    · simp only [qFun, (coxeterB2LineX_ne_XAddY K).symm, (coxeterB2LineY_ne_XAddY K).symm,
        (coxeterB2LineXSubY_ne_XAddY K hp2).symm, ↓reduceIte,
        Submodule.coe_smul_of_tower, Submodule.coe_add, linearPoly_lineXAddY, mul_pow, ← map_pow]
      rw [← Units.val_pow_eq_pow_val, dvd_C_unit_mul_iff (cpUnit K ^ _),
        dvd_smul_inv_unit_iff (cpUnit K)]
      have h_eq : (-(2 : K)⁻¹) • (fx.1 + fy.1) = C (-(2 : K)⁻¹) * θ (X 0 + X 1) := by
        rw [map_add, MvPolynomial.smul_eq_C_mul]
      rw [h_eq]
      exact dvd_mul_of_dvd_right hmem_log.2.2.2 _
  let q : ∀ H : A, leftOrthogonal B
      (homogMulIdealSubmodule K (Fin 2) H.1.rep (m H.1) n) :=
    fun H ↦ ⟨qFun H.1, hq_mem H⟩
  have hq_ker : q ∈ LinearMap.ker (sigmaMap A m n B) := by
    rw [LinearMap.mem_ker]
    funext i
    apply Subtype.ext
    fin_cases i
    · change (sigmaMap (coxeterB2Arrangement K) m n B q 0 : MvPolynomial (Fin 2) K) =
        ((0 : (i : Fin 2) → homogeneousSubmodule (Fin 2) K n) 0 : MvPolynomial (Fin 2) K)
      rw [(sigmaMap_b2_expand hp2 m n B q).1, Pi.zero_apply, ZeroMemClass.coe_zero]
      simp only [q, qFun, ↓reduceIte,
        (coxeterB2LineX_ne_XSubY K).symm, (coxeterB2LineY_ne_XSubY K).symm,
        (coxeterB2LineX_ne_XAddY K).symm, (coxeterB2LineY_ne_XAddY K).symm,
        (coxeterB2LineXSubY_ne_XAddY K hp2).symm, Submodule.coe_smul_of_tower,
        Submodule.coe_sub, Submodule.coe_add, MvPolynomial.smul_eq_C_mul]
      have h2 : C (2 : K) * C (2 : K)⁻¹ = (1 : MvPolynomial (Fin 2) K) := by
        rw [← map_mul, mul_inv_cancel₀ h2ne, map_one]
      have hcx' : C (cxUnit K : K) * C (cxUnit K : K)⁻¹ = (1 : MvPolynomial (Fin 2) K) := by
        rw [← map_mul, mul_inv_cancel₀ (cxUnit K).ne_zero, map_one]
      have hcm' : C (cmUnit K : K) * C (cmUnit K : K)⁻¹ = (1 : MvPolynomial (Fin 2) K) := by
        rw [← map_mul, mul_inv_cancel₀ (cmUnit K).ne_zero, map_one]
      have hcp' : C (cpUnit K : K) * C (cpUnit K : K)⁻¹ = (1 : MvPolynomial (Fin 2) K) := by
        rw [← map_mul, mul_inv_cancel₀ (cpUnit K).ne_zero, map_one]
      calc
        C (cxUnit K : K) * (C (cxUnit K : K)⁻¹ * fx.1) +
            C (cmUnit K : K) * (C (cmUnit K : K)⁻¹ * (C (-(2 : K)⁻¹) * (fx.1 - fy.1))) +
            C (cpUnit K : K) * (C (cpUnit K : K)⁻¹ * (C (-(2 : K)⁻¹) * (fx.1 + fy.1)))
          = (C (cxUnit K : K) * C (cxUnit K : K)⁻¹) * fx.1 +
              (C (cmUnit K : K) * C (cmUnit K : K)⁻¹) *
                (C (-(2 : K)⁻¹) * (fx.1 - fy.1)) +
              (C (cpUnit K : K) * C (cpUnit K : K)⁻¹) *
                (C (-(2 : K)⁻¹) * (fx.1 + fy.1)) := by ring
        _ = fx.1 + C (-(2 : K)⁻¹) * (fx.1 - fy.1) + C (-(2 : K)⁻¹) * (fx.1 + fy.1) := by
            rw [hcx', hcm', hcp', one_mul, one_mul, one_mul]
        _ = fx.1 - (C (2 : K) * C (2 : K)⁻¹) * fx.1 := by
            simp only [map_neg, map_ofNat]
            ring
        _ = 0 := by rw [h2, one_mul, sub_self]
    · change (sigmaMap (coxeterB2Arrangement K) m n B q 1 : MvPolynomial (Fin 2) K) =
        ((0 : (i : Fin 2) → homogeneousSubmodule (Fin 2) K n) 1 : MvPolynomial (Fin 2) K)
      rw [(sigmaMap_b2_expand hp2 m n B q).2, Pi.zero_apply, ZeroMemClass.coe_zero]
      simp only [q, qFun, ↓reduceIte, (coxeterB2LineX_ne_Y K).symm,
        (coxeterB2LineX_ne_XSubY K).symm, (coxeterB2LineY_ne_XSubY K).symm,
        (coxeterB2LineX_ne_XAddY K).symm, (coxeterB2LineY_ne_XAddY K).symm,
        (coxeterB2LineXSubY_ne_XAddY K hp2).symm, Submodule.coe_smul_of_tower,
        Submodule.coe_sub, Submodule.coe_add, MvPolynomial.smul_eq_C_mul]
      have h2 : C (2 : K) * C (2 : K)⁻¹ = (1 : MvPolynomial (Fin 2) K) := by
        rw [← map_mul, mul_inv_cancel₀ h2ne, map_one]
      have hcy' : C (cyUnit K : K) * C (cyUnit K : K)⁻¹ = (1 : MvPolynomial (Fin 2) K) := by
        rw [← map_mul, mul_inv_cancel₀ (cyUnit K).ne_zero, map_one]
      have hcm' : C (cmUnit K : K) * C (cmUnit K : K)⁻¹ = (1 : MvPolynomial (Fin 2) K) := by
        rw [← map_mul, mul_inv_cancel₀ (cmUnit K).ne_zero, map_one]
      have hcp' : C (cpUnit K : K) * C (cpUnit K : K)⁻¹ = (1 : MvPolynomial (Fin 2) K) := by
        rw [← map_mul, mul_inv_cancel₀ (cpUnit K).ne_zero, map_one]
      calc
        C (cyUnit K : K) * (C (cyUnit K : K)⁻¹ * fy.1) -
            C (cmUnit K : K) * (C (cmUnit K : K)⁻¹ * (C (-(2 : K)⁻¹) * (fx.1 - fy.1))) +
            C (cpUnit K : K) * (C (cpUnit K : K)⁻¹ * (C (-(2 : K)⁻¹) * (fx.1 + fy.1)))
          = (C (cyUnit K : K) * C (cyUnit K : K)⁻¹) * fy.1 -
              (C (cmUnit K : K) * C (cmUnit K : K)⁻¹) *
                (C (-(2 : K)⁻¹) * (fx.1 - fy.1)) +
              (C (cpUnit K : K) * C (cpUnit K : K)⁻¹) *
                (C (-(2 : K)⁻¹) * (fx.1 + fy.1)) := by ring
        _ = fy.1 - C (-(2 : K)⁻¹) * (fx.1 - fy.1) + C (-(2 : K)⁻¹) * (fx.1 + fy.1) := by
            rw [hcy', hcm', hcp', one_mul, one_mul, one_mul]
        _ = fy.1 - (C (2 : K) * C (2 : K)⁻¹) * fy.1 := by
            simp only [map_neg, map_ofNat]
            ring
        _ = 0 := by rw [h2, one_mul, sub_self]
  exact ⟨q, hq_ker⟩

private lemma b2DualLogDerToKerSigma_apply (K : Type*) [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    (hp_pair : ringChar K = 0 ∨
      (2 ≤ ringChar K ∧ ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) < ringChar K))
    (θ : logDerHomogSubmodule K (Fin 2) (coxeterB2Arrangement K)
        (dualMultiplicity K m) ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)) :
    (((b2DualLogDerToKerSigma K hp2 hm1 hbal heven hp_pair θ).1
      ⟨coxeterB2LineX K, (mem_coxeterB2Arrangement_iff K).mpr (Or.inl rfl)⟩ :
      MvPolynomial (Fin 2) K) = (cxUnit K : K)⁻¹ • θ.1.1 (X 0)) ∧
    (((b2DualLogDerToKerSigma K hp2 hm1 hbal heven hp_pair θ).1
      ⟨coxeterB2LineY K, (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inl rfl))⟩ :
      MvPolynomial (Fin 2) K) = (cyUnit K : K)⁻¹ • θ.1.1 (X 1)) ∧
    (((b2DualLogDerToKerSigma K hp2 hm1 hbal heven hp_pair θ).1
      ⟨coxeterB2LineXSubY K,
        (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩ :
      MvPolynomial (Fin 2) K) =
        (cmUnit K : K)⁻¹ • ((-(2 : K)⁻¹) • (θ.1.1 (X 0) - θ.1.1 (X 1)))) ∧
    (((b2DualLogDerToKerSigma K hp2 hm1 hbal heven hp_pair θ).1
      ⟨coxeterB2LineXAddY K,
        (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩ :
      MvPolynomial (Fin 2) K) =
        (cpUnit K : K)⁻¹ • ((-(2 : K)⁻¹) • (θ.1.1 (X 0) + θ.1.1 (X 1)))) := by
  rcases θ with ⟨⟨θ, hθ_hom⟩, hθ_mem⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [b2DualLogDerToKerSigma]
  · simp [b2DualLogDerToKerSigma, (coxeterB2LineX_ne_Y K).symm]
  · simp [b2DualLogDerToKerSigma, (coxeterB2LineX_ne_XSubY K).symm,
      (coxeterB2LineY_ne_XSubY K).symm]
  · simp [b2DualLogDerToKerSigma, (coxeterB2LineX_ne_XAddY K).symm,
      (coxeterB2LineY_ne_XAddY K).symm, (coxeterB2LineXSubY_ne_XAddY K hp2).symm]
    abel

private lemma b2KerSigmaToLogDer_add (K : Type*) [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    (hp_pair : ringChar K = 0 ∨
      (2 ≤ ringChar K ∧ ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) < ringChar K))
    (g₁ g₂ : LinearMap.ker (sigmaMap (coxeterB2Arrangement K) m
        ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)
        (apolarPairing K ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)))) :
    b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair (g₁ + g₂) =
      b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair g₁ +
        b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair g₂ :=
  Subtype.ext (Subtype.ext (deriv_ext_X fun i ↦ by
    have h1 := b2KerSigmaToLogDer_apply_X K hp2 hm1 hbal heven hp_pair g₁
    have h2 := b2KerSigmaToLogDer_apply_X K hp2 hm1 hbal heven hp_pair g₂
    have h12 := b2KerSigmaToLogDer_apply_X K hp2 hm1 hbal heven hp_pair (g₁ + g₂)
    fin_cases i
    · change (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair (g₁ + g₂)).1.1 (X 0) =
        (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair g₁).1.1 (X 0) +
          (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair g₂).1.1 (X 0)
      rw [h12.1, h1.1, h2.1]
      simp [Submodule.coe_add, smul_add]
    · change (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair (g₁ + g₂)).1.1 (X 1) =
        (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair g₁).1.1 (X 1) +
          (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair g₂).1.1 (X 1)
      rw [h12.2, h1.2, h2.2]
      simp [Submodule.coe_add, smul_add]))

private lemma b2KerSigmaToLogDer_smul (K : Type*) [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    (hp_pair : ringChar K = 0 ∨
      (2 ≤ ringChar K ∧ ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) < ringChar K))
    (c : K) (g : LinearMap.ker (sigmaMap (coxeterB2Arrangement K) m
        ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)
        (apolarPairing K ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)))) :
    b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair (c • g) =
      c • b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair g :=
  Subtype.ext (Subtype.ext (deriv_ext_X fun i ↦ by
    have hg := b2KerSigmaToLogDer_apply_X K hp2 hm1 hbal heven hp_pair g
    have hcg := b2KerSigmaToLogDer_apply_X K hp2 hm1 hbal heven hp_pair (c • g)
    fin_cases i
    · change (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair (c • g)).1.1 (X 0) =
        c • (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair g).1.1 (X 0)
      rw [hcg.1, hg.1]
      simp only [SetLike.val_smul, Pi.smul_apply]
      rw [smul_comm]
    · change (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair (c • g)).1.1 (X 1) =
        c • (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair g).1.1 (X 1)
      rw [hcg.2, hg.2]
      simp only [SetLike.val_smul, Pi.smul_apply]
      rw [smul_comm]))

private lemma b2KerSigma_left_inv (K : Type*) [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    (hp_pair : ringChar K = 0 ∨
      (2 ≤ ringChar K ∧ ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) < ringChar K))
    (g : LinearMap.ker (sigmaMap (coxeterB2Arrangement K) m
        ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)
        (apolarPairing K ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)))) :
    b2DualLogDerToKerSigma K hp2 hm1 hbal heven hp_pair
      (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair g) = g :=
  Subtype.ext (funext fun ⟨H, hH⟩ ↦ Subtype.ext (Subtype.ext (by
    rcases g with ⟨g, hg⟩
    let n := (∑ J ∈ coxeterB2Arrangement K, m J) / 2 - 1
    have hx_mem : coxeterB2LineX K ∈ coxeterB2Arrangement K :=
      (mem_coxeterB2Arrangement_iff K).mpr (Or.inl rfl)
    have hy_mem : coxeterB2LineY K ∈ coxeterB2Arrangement K :=
      (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inl rfl))
    have hm_mem : coxeterB2LineXSubY K ∈ coxeterB2Arrangement K :=
      (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hp_mem : coxeterB2LineXAddY K ∈ coxeterB2Arrangement K :=
      (mem_coxeterB2Arrangement_iff K).mpr (Or.inr (Or.inr (Or.inr rfl)))
    have h0 : (cxUnit K : K) • (g ⟨coxeterB2LineX K, hx_mem⟩ : MvPolynomial (Fin 2) K) +
        (cmUnit K : K) • (g ⟨coxeterB2LineXSubY K, hm_mem⟩ : MvPolynomial (Fin 2) K) +
        (cpUnit K : K) • (g ⟨coxeterB2LineXAddY K, hp_mem⟩ : MvPolynomial (Fin 2) K) = 0 := by
      have hsig := congrArg (fun x ↦ (x 0 : MvPolynomial (Fin 2) K)) (LinearMap.mem_ker.mp hg)
      simp only [Pi.zero_apply, ZeroMemClass.coe_zero] at hsig
      rw [(sigmaMap_b2_expand hp2 m n (apolarPairing K n) g).1] at hsig
      exact hsig
    have h1 : (cyUnit K : K) • (g ⟨coxeterB2LineY K, hy_mem⟩ : MvPolynomial (Fin 2) K) -
        (cmUnit K : K) • (g ⟨coxeterB2LineXSubY K, hm_mem⟩ : MvPolynomial (Fin 2) K) +
        (cpUnit K : K) • (g ⟨coxeterB2LineXAddY K, hp_mem⟩ : MvPolynomial (Fin 2) K) = 0 := by
      have hsig := congrArg (fun x ↦ (x 1 : MvPolynomial (Fin 2) K)) (LinearMap.mem_ker.mp hg)
      simp only [Pi.zero_apply, ZeroMemClass.coe_zero] at hsig
      rw [(sigmaMap_b2_expand hp2 m n (apolarPairing K n) g).2] at hsig
      exact hsig
    have hto := b2KerSigmaToLogDer_apply_X K hp2 hm1 hbal heven hp_pair ⟨g, hg⟩
    have hinv := b2DualLogDerToKerSigma_apply K hp2 hm1 hbal heven hp_pair
      (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair ⟨g, hg⟩)
    have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two K hp2
    rcases (mem_coxeterB2Arrangement_iff K).mp hH with rfl | rfl | rfl | rfl
    · rw [hinv.1, hto.1, inv_smul_smul₀ (cxUnit K).ne_zero]
    · rw [hinv.2.1, hto.2, inv_smul_smul₀ (cyUnit K).ne_zero]
    · have hsub : (cxUnit K : K) • (g ⟨coxeterB2LineX K, hx_mem⟩ : MvPolynomial (Fin 2) K) -
          (cyUnit K : K) • (g ⟨coxeterB2LineY K, hy_mem⟩ : MvPolynomial (Fin 2) K) =
          (-2 : K) • ((cmUnit K : K) • (g ⟨coxeterB2LineXSubY K, hm_mem⟩ :
            MvPolynomial (Fin 2) K)) := by
        simp only [MvPolynomial.smul_eq_C_mul] at h0 h1 ⊢
        have h01 := congrArg₂ (· - ·) h0 h1
        simp only [sub_zero] at h01
        calc
          C (cxUnit K : K) * (g ⟨coxeterB2LineX K, hx_mem⟩ : MvPolynomial (Fin 2) K) -
              C (cyUnit K : K) * (g ⟨coxeterB2LineY K, hy_mem⟩ : MvPolynomial (Fin 2) K)
            = (C (cxUnit K : K) * (g ⟨coxeterB2LineX K, hx_mem⟩ : MvPolynomial (Fin 2) K) +
                C (cmUnit K : K) *
                  (g ⟨coxeterB2LineXSubY K, hm_mem⟩ : MvPolynomial (Fin 2) K) +
                C (cpUnit K : K) *
                  (g ⟨coxeterB2LineXAddY K, hp_mem⟩ : MvPolynomial (Fin 2) K) -
                (C (cyUnit K : K) * (g ⟨coxeterB2LineY K, hy_mem⟩ : MvPolynomial (Fin 2) K) -
                  C (cmUnit K : K) * (g ⟨coxeterB2LineXSubY K, hm_mem⟩ :
                    MvPolynomial (Fin 2) K) +
                  C (cpUnit K : K) * (g ⟨coxeterB2LineXAddY K, hp_mem⟩ :
                    MvPolynomial (Fin 2) K))) +
                C (-2 : K) * (C (cmUnit K : K) *
                  (g ⟨coxeterB2LineXSubY K, hm_mem⟩ : MvPolynomial (Fin 2) K)) := by
                simp only [map_neg, map_ofNat]
                ring
          _ = C (-2 : K) * (C (cmUnit K : K) *
                (g ⟨coxeterB2LineXSubY K, hm_mem⟩ : MvPolynomial (Fin 2) K)) := by
                rw [h01, zero_add]
      rw [hinv.2.2.1, hto.1, hto.2, hsub, ← mul_smul (-(2 : K)⁻¹) (-2 : K),
        show (-(2 : K)⁻¹) * (-2 : K) = 1 by field_simp [h2ne], one_smul,
        inv_smul_smul₀ (cmUnit K).ne_zero]
    · have hadd : (cxUnit K : K) • (g ⟨coxeterB2LineX K, hx_mem⟩ : MvPolynomial (Fin 2) K) +
          (cyUnit K : K) • (g ⟨coxeterB2LineY K, hy_mem⟩ : MvPolynomial (Fin 2) K) =
          (-2 : K) • ((cpUnit K : K) • (g ⟨coxeterB2LineXAddY K, hp_mem⟩ :
            MvPolynomial (Fin 2) K)) := by
        simp only [MvPolynomial.smul_eq_C_mul] at h0 h1 ⊢
        have h01 := congrArg₂ (· + ·) h0 h1
        simp only [add_zero] at h01
        calc
          C (cxUnit K : K) * (g ⟨coxeterB2LineX K, hx_mem⟩ : MvPolynomial (Fin 2) K) +
              C (cyUnit K : K) * (g ⟨coxeterB2LineY K, hy_mem⟩ : MvPolynomial (Fin 2) K)
            = (C (cxUnit K : K) * (g ⟨coxeterB2LineX K, hx_mem⟩ : MvPolynomial (Fin 2) K) +
                C (cmUnit K : K) *
                  (g ⟨coxeterB2LineXSubY K, hm_mem⟩ : MvPolynomial (Fin 2) K) +
                C (cpUnit K : K) *
                  (g ⟨coxeterB2LineXAddY K, hp_mem⟩ : MvPolynomial (Fin 2) K) +
                (C (cyUnit K : K) * (g ⟨coxeterB2LineY K, hy_mem⟩ : MvPolynomial (Fin 2) K) -
                  C (cmUnit K : K) * (g ⟨coxeterB2LineXSubY K, hm_mem⟩ :
                    MvPolynomial (Fin 2) K) +
                  C (cpUnit K : K) * (g ⟨coxeterB2LineXAddY K, hp_mem⟩ :
                    MvPolynomial (Fin 2) K))) +
                C (-2 : K) * (C (cpUnit K : K) *
                  (g ⟨coxeterB2LineXAddY K, hp_mem⟩ : MvPolynomial (Fin 2) K)) := by
                simp only [map_neg, map_ofNat]
                ring
          _ = C (-2 : K) * (C (cpUnit K : K) *
                (g ⟨coxeterB2LineXAddY K, hp_mem⟩ : MvPolynomial (Fin 2) K)) := by
                rw [h01, zero_add]
      rw [hinv.2.2.2, hto.1, hto.2, hadd, ← mul_smul (-(2 : K)⁻¹) (-2 : K),
        show (-(2 : K)⁻¹) * (-2 : K) = 1 by field_simp [h2ne], one_smul,
        inv_smul_smul₀ (cpUnit K).ne_zero])))

private lemma b2KerSigma_right_inv (K : Type*) [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    (hp_pair : ringChar K = 0 ∨
      (2 ≤ ringChar K ∧ ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) < ringChar K))
    (θ : logDerHomogSubmodule K (Fin 2) (coxeterB2Arrangement K)
        (dualMultiplicity K m) ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)) :
    b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair
      (b2DualLogDerToKerSigma K hp2 hm1 hbal heven hp_pair θ) = θ :=
  Subtype.ext (Subtype.ext (deriv_ext_X fun i ↦ by
    have hto := b2KerSigmaToLogDer_apply_X K hp2 hm1 hbal heven hp_pair
      (b2DualLogDerToKerSigma K hp2 hm1 hbal heven hp_pair θ)
    have hinv := b2DualLogDerToKerSigma_apply K hp2 hm1 hbal heven hp_pair θ
    fin_cases i
    · change (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair
          (b2DualLogDerToKerSigma K hp2 hm1 hbal heven hp_pair θ)).1.1 (X 0) = θ.1.1 (X 0)
      rw [hto.1, hinv.1, smul_inv_smul₀ (cxUnit K).ne_zero]
    · change (b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair
          (b2DualLogDerToKerSigma K hp2 hm1 hbal heven hp_pair θ)).1.1 (X 1) = θ.1.1 (X 1)
      rw [hto.2, hinv.2.1, smul_inv_smul₀ (cyUnit K).ne_zero]))

/-- Key linear isomorphism `ker σ ≃ₗ[K] D(A(B₂), m^⊥)_{s - 1}` for `s = |m| / 2`, where `σ` is
built with the apolar pairing `B_{s - 1}`. -/
noncomputable def kerSigmaEquivLogDerDual (K : Type*) [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    (hp_pair : ringChar K = 0 ∨
      (2 ≤ ringChar K ∧ ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) < ringChar K)) :
    LinearMap.ker (sigmaMap (coxeterB2Arrangement K) m
        ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1)
        (apolarPairing K ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1))) ≃ₗ[K]
      logDerHomogSubmodule K (Fin 2) (coxeterB2Arrangement K)
        (dualMultiplicity K m) ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) where
  toFun := b2KerSigmaToLogDer K hp2 hm1 hbal heven hp_pair
  invFun := b2DualLogDerToKerSigma K hp2 hm1 hbal heven hp_pair
  map_add' := b2KerSigmaToLogDer_add K hp2 hm1 hbal heven hp_pair
  map_smul' := b2KerSigmaToLogDer_smul K hp2 hm1 hbal heven hp_pair
  left_inv := b2KerSigma_left_inv K hp2 hm1 hbal heven hp_pair
  right_inv := b2KerSigma_right_inv K hp2 hm1 hbal heven hp_pair

/-- Dimension equality `dim_K D(A(B₂), m)_{s - 1} = dim_K D(A(B₂), m^⊥)_{s - 1}` for
`s = |m| / 2` in the apolarity range `ringChar K = 0` or `3 ≤ ringChar K ∧ s - 1 < ringChar K`. -/
theorem homogLogDerDim_coxeterB2_eq_dual (K : Type*) [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    (hp_pair : ringChar K = 0 ∨
      (2 ≤ ringChar K ∧ ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) < ringChar K)) :
    homogLogDerDim K (Fin 2) (coxeterB2Arrangement K) m
        ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) =
      homogLogDerDim K (Fin 2) (coxeterB2Arrangement K) (dualMultiplicity K m)
        ((∑ H ∈ coxeterB2Arrangement K, m H) / 2 - 1) := by
  set A := coxeterB2Arrangement K
  set s := (∑ H ∈ A, m H) / 2
  set n := s - 1
  obtain ⟨s', hs'⟩ := heven
  have h4 : 4 ≤ ∑ H ∈ A, m H := four_le_sum_of_pos hp2 hm1
  have hs2 : 2 ≤ s := by omega
  have hsum_eq : ∑ H ∈ A, m H = 2 * (n + 1) := by omega
  have hmn : ∀ H ∈ A, m H ≤ n := fun H hH ↦ by
    have h2 := (isBalancedMulti_iff.mp hbal) H hH
    omega
  rw [homogLogDerDim_dimTwo_eq K A m n hmn (by omega) (nondegenerate_apolarPairing K n hp_pair),
    hsum_eq, Nat.sub_self, add_zero, homogLogDerDim_def]
  exact (kerSigmaEquivLogDerDual K hp2 hm1 hbal ⟨s', hs'⟩ hp_pair).finrank_eq

/-- **Main Theorem (`theorem:main`)**: for the Coxeter arrangement `A(B₂)` over a field `K` with
`ringChar K ≠ 2`, if `m : A(B₂) → ℤ_{>0}` is balanced and of even size `|m|`, and either
`ringChar K = 0` or `3 ≤ ringChar K ∧ |m| ≤ 2 * ringChar K + 2`, then
`exp(A(B₂), m^⊥) = exp(A(B₂), m)`. -/
theorem multiExponents_coxeterB2_dual (K : Type*) [Field K] (hp2 : ringChar K ≠ 2)
    {m : ℙ K (Dual K (Fin 2 → K)) → ℕ} (hm1 : ∀ H ∈ coxeterB2Arrangement K, 1 ≤ m H)
    (hbal : IsBalancedMulti (coxeterB2Arrangement K) m)
    (heven : Even (∑ H ∈ coxeterB2Arrangement K, m H))
    (hp : ringChar K = 0 ∨
      (3 ≤ ringChar K ∧ ∑ H ∈ coxeterB2Arrangement K, m H ≤ 2 * ringChar K + 2)) :
    multiExponents (coxeterB2Arrangement K) (dualMultiplicity K m) =
      multiExponents (coxeterB2Arrangement K) m := by
  set A := coxeterB2Arrangement K
  set s := (∑ H ∈ A, m H) / 2
  obtain ⟨s', hs'⟩ := heven
  have hs_eq : ∑ H ∈ A, m H = 2 * s := by omega
  have h4 : 4 ≤ ∑ H ∈ A, m H := four_le_sum_of_pos hp2 hm1
  have hs_pos : 1 ≤ s := by omega
  rcases hp with hp0 | ⟨hp3, hle⟩
  · have hp_pair : ringChar K = 0 ∨ (2 ≤ ringChar K ∧ s - 1 < ringChar K) := Or.inl hp0
    have hsum_dual : ∑ H ∈ A, dualMultiplicity K m H = 2 * s := by
      rw [sum_dualMultiplicity hp2 hbal ⟨s', hs'⟩, hs_eq]
    have hdim := homogLogDerDim_coxeterB2_eq_dual K hp2 hm1 hbal ⟨s', hs'⟩ hp_pair
    exact (multiExponents_eq_of_homogLogDerDim_half_sub_one_eq
      hs_eq hsum_dual hs_pos hdim).symm
  · have hcases : ∑ H ∈ A, m H ≤ 2 * ringChar K - 2 ∨
        (∑ H ∈ A, m H = 2 * ringChar K ∨ ∑ H ∈ A, m H = 2 * ringChar K + 2) := by omega
    rcases hcases with hlt | hborder
    · have hp_pair : ringChar K = 0 ∨ (2 ≤ ringChar K ∧ s - 1 < ringChar K) :=
        Or.inr ⟨by omega, by omega⟩
      have hsum_dual : ∑ H ∈ A, dualMultiplicity K m H = 2 * s := by
        rw [sum_dualMultiplicity hp2 hbal ⟨s', hs'⟩, hs_eq]
      have hdim := homogLogDerDim_coxeterB2_eq_dual K hp2 hm1 hbal ⟨s', hs'⟩ hp_pair
      exact (multiExponents_eq_of_homogLogDerDim_half_sub_one_eq
        hs_eq hsum_dual hs_pos hdim).symm
    · exact multiExponents_coxeterB2_border hp3 hm1 hbal hborder

end MainTheorem

/-! ### 4. Non-vacuity witnesses in characteristic zero and positive characteristic -/

section Witnesses

/-- Non-vacuity witness for `multiExponents_coxeterB2_dual` in characteristic zero: over `ℚ`, the
non-constant balanced even-size multiplicity `(1, 2, 2, 3)` (`|m| = 8`) on
`coxeterB2Arrangement ℚ` satisfies `1 ≤ m H`, `IsBalancedMulti`, `Even |m|`, and
`exp(A(B₂), m^⊥) = exp(A(B₂), m)`. -/
public theorem exists_multiExponents_coxeterB2_dual_charZero :
    ∃ m : ℙ ℚ (Dual ℚ (Fin 2 → ℚ)) → ℕ,
      (∀ H ∈ coxeterB2Arrangement ℚ, 1 ≤ m H) ∧
      IsBalancedMulti (coxeterB2Arrangement ℚ) m ∧
      Even (∑ H ∈ coxeterB2Arrangement ℚ, m H) ∧
      ∑ H ∈ coxeterB2Arrangement ℚ, m H = 8 ∧
      multiExponents (coxeterB2Arrangement ℚ) (dualMultiplicity ℚ m) =
        multiExponents (coxeterB2Arrangement ℚ) m := by
  classical
  have hp0 : ringChar ℚ = 0 := ringChar.eq_zero
  have hp2 : ringChar ℚ ≠ 2 := by omega
  let m : ℙ ℚ (Dual ℚ (Fin 2 → ℚ)) → ℕ := fun H ↦
    if H = coxeterB2LineX ℚ then 1
    else if H = coxeterB2LineY ℚ then 2
    else if H = coxeterB2LineXSubY ℚ then 2
    else if H = coxeterB2LineXAddY ℚ then 3
    else 0
  have hmx : m (coxeterB2LineX ℚ) = 1 := by simp [m]
  have hmy : m (coxeterB2LineY ℚ) = 2 := by simp [m, (coxeterB2LineX_ne_Y ℚ).symm]
  have hmsub : m (coxeterB2LineXSubY ℚ) = 2 := by
    simp [m, (coxeterB2LineX_ne_XSubY ℚ).symm, (coxeterB2LineY_ne_XSubY ℚ).symm]
  have hmadd : m (coxeterB2LineXAddY ℚ) = 3 := by
    simp [m, (coxeterB2LineX_ne_XAddY ℚ).symm, (coxeterB2LineY_ne_XAddY ℚ).symm,
      (coxeterB2LineXSubY_ne_XAddY ℚ hp2).symm]
  have hsum : ∑ H ∈ coxeterB2Arrangement ℚ, m H = 8 := by
    rw [sum_coxeterB2Arrangement ℚ hp2 m, hmx, hmy, hmsub, hmadd]
  have hm1 : ∀ H ∈ coxeterB2Arrangement ℚ, 1 ≤ m H := fun H hH ↦ by
    rcases (mem_coxeterB2Arrangement_iff ℚ).mp hH with rfl | rfl | rfl | rfl
    · rw [hmx]
    · rw [hmy]; omega
    · rw [hmsub]; omega
    · rw [hmadd]; omega
  have hbal : IsBalancedMulti (coxeterB2Arrangement ℚ) m := by
    rw [isBalancedMulti_iff, hsum]
    intro H hH
    rcases (mem_coxeterB2Arrangement_iff ℚ).mp hH with rfl | rfl | rfl | rfl
    · rw [hmx]; omega
    · rw [hmy]; omega
    · rw [hmsub]; omega
    · rw [hmadd]; omega
  have heven : Even (∑ H ∈ coxeterB2Arrangement ℚ, m H) := ⟨4, by rw [hsum]⟩
  exact ⟨m, hm1, hbal, heven, hsum,
    multiExponents_coxeterB2_dual ℚ hp2 hm1 hbal heven (Or.inl hp0)⟩

/-- Non-vacuity witness for `multiExponents_coxeterB2_dual` in positive characteristic: over
`ZMod 3`, the balanced even-size multiplicity `(1, 1, 2, 2)` (`|m| = 6 = 2 * 3`) on
`coxeterB2Arrangement (ZMod 3)` satisfies `1 ≤ m H`, `IsBalancedMulti`, `|m| = 6`, and
`exp(A(B₂), m^⊥) = exp(A(B₂), m) = {3, 3}`. -/
public theorem exists_multiExponents_coxeterB2_dual_charPos :
    ∃ m : ℙ (ZMod 3) (Dual (ZMod 3) (Fin 2 → ZMod 3)) → ℕ,
      ringChar (ZMod 3) = 3 ∧
      (∀ H ∈ coxeterB2Arrangement (ZMod 3), 1 ≤ m H) ∧
      IsBalancedMulti (coxeterB2Arrangement (ZMod 3)) m ∧
      ∑ H ∈ coxeterB2Arrangement (ZMod 3), m H = 6 ∧
      multiExponents (coxeterB2Arrangement (ZMod 3)) (dualMultiplicity (ZMod 3) m) = {3, 3} ∧
      multiExponents (coxeterB2Arrangement (ZMod 3)) m = {3, 3} := by
  classical
  have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  have hp2 : ringChar (ZMod 3) ≠ 2 := by omega
  let m : ℙ (ZMod 3) (Dual (ZMod 3) (Fin 2 → ZMod 3)) → ℕ := fun H ↦
    if H = coxeterB2LineX (ZMod 3) then 1
    else if H = coxeterB2LineY (ZMod 3) then 1
    else if H = coxeterB2LineXSubY (ZMod 3) then 2
    else if H = coxeterB2LineXAddY (ZMod 3) then 2
    else 0
  have hmx : m (coxeterB2LineX (ZMod 3)) = 1 := by simp [m]
  have hmy : m (coxeterB2LineY (ZMod 3)) = 1 := by
    simp [m, (coxeterB2LineX_ne_Y (ZMod 3)).symm]
  have hmsub : m (coxeterB2LineXSubY (ZMod 3)) = 2 := by
    simp [m, (coxeterB2LineX_ne_XSubY (ZMod 3)).symm, (coxeterB2LineY_ne_XSubY (ZMod 3)).symm]
  have hmadd : m (coxeterB2LineXAddY (ZMod 3)) = 2 := by
    simp [m, (coxeterB2LineX_ne_XAddY (ZMod 3)).symm, (coxeterB2LineY_ne_XAddY (ZMod 3)).symm,
      (coxeterB2LineXSubY_ne_XAddY (ZMod 3) hp2).symm]
  have hsum : ∑ H ∈ coxeterB2Arrangement (ZMod 3), m H = 6 := by
    rw [sum_coxeterB2Arrangement (ZMod 3) hp2 m, hmx, hmy, hmsub, hmadd]
  have hm1 : ∀ H ∈ coxeterB2Arrangement (ZMod 3), 1 ≤ m H := fun H hH ↦ by
    rcases (mem_coxeterB2Arrangement_iff (ZMod 3)).mp hH with rfl | rfl | rfl | rfl
    · rw [hmx]
    · rw [hmy]
    · rw [hmsub]; omega
    · rw [hmadd]; omega
  have hbal : IsBalancedMulti (coxeterB2Arrangement (ZMod 3)) m := by
    rw [isBalancedMulti_iff, hsum]
    intro H hH
    rcases (mem_coxeterB2Arrangement_iff (ZMod 3)).mp hH with rfl | rfl | rfl | rfl
    · rw [hmx]; omega
    · rw [hmy]; omega
    · rw [hmsub]; omega
    · rw [hmadd]; omega
  have heven : Even (∑ H ∈ coxeterB2Arrangement (ZMod 3), m H) := ⟨3, by rw [hsum]⟩
  have hexp : multiExponents (coxeterB2Arrangement (ZMod 3)) m = {3, 3} := by
    have h := multiExponents_coxeterB2_of_balanced_border (by rw [hchar]) hbal
      (Or.inl (by rw [hsum, hchar]))
    simpa [hchar, hsum] using h
  have hexp_dual :
      multiExponents (coxeterB2Arrangement (ZMod 3)) (dualMultiplicity (ZMod 3) m) = {3, 3} := by
    rw [multiExponents_coxeterB2_dual (ZMod 3) hp2 hm1 hbal heven
      (Or.inr ⟨by rw [hchar], by rw [hsum, hchar]; omega⟩), hexp]
  exact ⟨m, hchar, hm1, hbal, hsum, hexp_dual, hexp⟩

end Witnesses

end Papers.arxiv_2610_36547
