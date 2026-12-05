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

public import Papers.arxiv_2610_07905.Defs
public import PaperLib.NumberTheory.MulChar.Orthogonality

/-!
# Gauss Sums, Phase Closed Forms, and Twisted Root-Count Identities

This module formalizes the characteristic-two Gauss-sum identities and multiplicative Fourier
inversion from Section 6 and the complete analysis of Section 7 of Gábor P. Nagy,
Douglas S. McNeil, and Attila Vajda, *Carlet's cyclic-additive conjecture for the Kasami monomials*
(`arXiv:2610.07905`), transforming any function `S : K → ℂ` satisfying the all-character Walsh
formula into explicit twisted root counts.

## Main declarations

- Gauss-sum identities and multiplicative Fourier inversion:
  `gaussSum_one_of_isPrimitive`, `gaussSum_mul_inv_of_isPrimitive_char_two`,
  `gaussSum_ne_zero_of_isPrimitive`, `finsum_gaussSum_inv_mul_apply_unit`,
  `finsum_gaussSum_inv_mul_apply`.
- Cube roots of unity and twisted exponential/root-count objects:
  `mu3Set`, `cubeRootsSubgroup`, `twistedPhi`, `twistedPhiHat`, `twistedWeilSum`,
  `twistedRootCount`, `bijective_pow_of_modEq`, `sum_addChar_mul_pow_eq_ite`, `ncard_mu3Set`,
  `bijOn_inv_pow_mu3Set`, `exists_pow_three_eq_of_ncard_mu3Set_eq_one`.
- Closed-form Walsh evaluation, Parseval, Weil sum, and phase-to-root-count identities:
  `finsum_gaussSum_pow_three_mul_inv`, `two_mul_walsh_closed_form`,
  `walsh_eq_zero_of_not_exists_cube`, `two_mul_walsh_cube_eq_twistedPhiHat`,
  `eight_mul_phaseTripleSum_mul_ncard_mu3Set`, `sum_twistedPhi_eq_zero`,
  `sum_twistedPhiHat_mul_three`, `sum_twistedPhi_mul_three_eq_weilSum`,
  `twistedWeilSum_eq_card_mul_twistedRootCount_sub_one`,
  `phaseTripleSum_cube_eq_twistedRootCount`, `phaseTripleSum_cube_one_add_eq_twistedRootCount`,
  `phaseTripleSum_eq_zero_of_not_exists_cube`, `one_le_twistedRootCount_of_rootEqSolvable`,
  `phaseTripleSum_cube_one_add_im_eq_zero`,
  `phaseTripleSum_cube_one_add_re_nonneg_of_rootEqSolvable`.

## Source correspondence

`conjecture-proof-v3.tex` (`arXiv:2610.07905`) under standard Lean
axioms:
- Section 6: `gaussSum_one_of_isPrimitive`,
  `gaussSum_mul_inv_of_isPrimitive_char_two`, `gaussSum_ne_zero_of_isPrimitive`,
  `finsum_gaussSum_inv_mul_apply_unit`, `finsum_gaussSum_inv_mul_apply`.
- Section 7:
  `mu3Set`, `cubeRootsSubgroup`, `twistedPhi`, `twistedPhiHat`, `twistedWeilSum`,
  `twistedRootCount`, `bijective_pow_of_modEq`, `sum_addChar_mul_pow_eq_ite`, `ncard_mu3Set`,
  `bijOn_inv_pow_mu3Set`, `gaussSum_pow_three_mul_div`, `finsum_gaussSum_pow_three_mul_inv`,
  `two_mul_walsh_closed_form`, `walsh_eq_zero_of_not_exists_cube`,
  `two_mul_walsh_cube_eq_twistedPhiHat`, `eight_mul_phaseTripleSum_mul_ncard_mu3Set`,
  `sum_twistedPhi_eq_zero`, `sum_twistedPhiHat_mul_three`, `sum_twistedPhi_mul_three_eq_weilSum`,
  `twistedWeilSum_eq_card_mul_twistedRootCount_sub_one`,
  `phaseTripleSum_cube_eq_twistedRootCount`, `phaseTripleSum_cube_one_add_eq_twistedRootCount`,
  `phaseTripleSum_eq_zero_of_not_exists_cube`, `one_le_twistedRootCount_of_rootEqSolvable`,
  `phaseTripleSum_cube_one_add_im_eq_zero`,
  `phaseTripleSum_cube_one_add_re_nonneg_of_rootEqSolvable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07905

open FiniteField

/-! ### Characteristic-two Gauss sums and multiplicative Fourier inversion -/

section GaussSums

variable {K : Type*} [Field K] [Fintype K]

/-- For a primitive additive character `ψ : AddChar K ℂ` on a finite field `K`, the Gauss sum at
the trivial multiplicative character equals `-1`. -/
theorem gaussSum_one_of_isPrimitive {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (1 : MulChar K ℂ) ψ = -1 := by
  have hne : ψ ≠ 1 := by
    have h1 := hψ (one_ne_zero (α := K))
    rwa [AddChar.mulShift_one] at h1
  exact gaussSum_one_left hne

/-- In a finite field `K` of characteristic `2`, for any nontrivial multiplicative character
`χ : MulChar K ℂ` and primitive additive character `ψ : AddChar K ℂ`,
`gaussSum χ ψ * gaussSum χ⁻¹ ψ = Fintype.card K`. -/
theorem gaussSum_mul_inv_of_isPrimitive_char_two [CharP K 2] {χ : MulChar K ℂ} (hχ : χ ≠ 1)
    {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ * gaussSum χ⁻¹ ψ = (Fintype.card K : ℂ) := by
  have hinv : ψ⁻¹ = ψ := by
    ext x
    rw [AddChar.inv_apply, CharTwo.neg_eq]
  rw [← gaussSum_mul_gaussSum_eq_card hχ hψ, hinv]

/-- For a primitive additive character `ψ : AddChar K ℂ` on a finite field `K`, `gaussSum χ ψ ≠ 0`
for every multiplicative character `χ : MulChar K ℂ` (both trivial and nontrivial). -/
theorem gaussSum_ne_zero_of_isPrimitive (χ : MulChar K ℂ) {ψ : AddChar K ℂ}
    (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ≠ 0 := by
  by_cases hχ : χ = 1
  · rw [hχ, gaussSum_one_of_isPrimitive hψ]
    exact neg_ne_zero.mpr one_ne_zero
  · exact gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hχ hψ

private lemma gaussSum_eq_sum_units [Fintype Kˣ] (χ : MulChar K ℂ) (ψ : AddChar K ℂ) :
    gaussSum χ ψ = ∑ u : Kˣ, χ (u : K) * ψ (u : K) := by
  classical
  rw [gaussSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)),
    MulChar.map_zero, zero_mul, zero_add]
  refine Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
    (fun u _ ↦ ⟨(u : K), Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩,
      Units.ext rfl⟩) (fun _ _ ↦ rfl)

private lemma gaussSum_inv_eq_fourierTransform [Fintype Kˣ] (χ : MulChar K ℂ) (ψ : AddChar K ℂ) :
    gaussSum χ⁻¹ ψ = MulChar.fourierTransform (R := ℂ) ψ χ := by
  rw [gaussSum_eq_sum_units, MulChar.fourierTransform_apply]
  simp only [smul_eq_mul]

/-- Multiplicative Fourier inversion on units `Kˣ`: for any `ψ : AddChar K ℂ` and `x : Kˣ`,
`∑ᶠ χ : MulChar K ℂ, gaussSum χ⁻¹ ψ * χ x = (Fintype.card K - 1) * ψ x`. -/
theorem finsum_gaussSum_inv_mul_apply_unit (ψ : AddChar K ℂ) (x : Kˣ) :
    ∑ᶠ χ : MulChar K ℂ, gaussSum χ⁻¹ ψ * χ (x : K) =
      ((Fintype.card K - 1 : ℕ) : ℂ) * ψ (x : K) := by
  classical
  let _ : NeZero (Monoid.exponent Kˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Kˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  have hterm (χ : MulChar K ℂ) :
      gaussSum χ⁻¹ ψ * χ (x : K) = χ (x : K) • MulChar.fourierTransform (R := ℂ) ψ χ := by
    rw [gaussSum_inv_eq_fourierTransform, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  rw [MulChar.finsum_smul_fourierTransform_unit, Nat.card_eq_fintype_card, Fintype.card_units,
    smul_eq_mul]

/-- Multiplicative Fourier inversion on nonzero elements of `K`: for any `ψ : AddChar K ℂ` and
`x : K` with `x ≠ 0`, `∑ᶠ χ : MulChar K ℂ, gaussSum χ⁻¹ ψ * χ x = (Fintype.card K - 1) * ψ x`. -/
theorem finsum_gaussSum_inv_mul_apply (ψ : AddChar K ℂ) {x : K} (hx : x ≠ 0) :
    ∑ᶠ χ : MulChar K ℂ, gaussSum χ⁻¹ ψ * χ x = ((Fintype.card K - 1 : ℕ) : ℂ) * ψ x :=
  finsum_gaussSum_inv_mul_apply_unit ψ (Units.mk0 x hx)

end GaussSums

/-! ### Cube roots of unity, twisted exponential sums, and twisted root counts -/

/-- The set `μ₃ = {u : K | u ^ 3 = 1}` of cube roots of unity in a semiring `K`. -/
def mu3Set (K : Type*) [Semiring K] : Set K := {u : K | u ^ 3 = 1}

lemma mu3Set_def (K : Type*) [Semiring K] : mu3Set K = {u : K | u ^ 3 = 1} := rfl

@[simp, grind =]
lemma mem_mu3Set_iff {K : Type*} [Semiring K] {u : K} : u ∈ mu3Set K ↔ u ^ 3 = 1 := Iff.rfl

lemma one_mem_mu3Set (K : Type*) [Semiring K] : (1 : K) ∈ mu3Set K := one_pow 3

/-- The subgroup of cube roots of unity `{u : Kˣ | u ^ 3 = 1}` inside the unit group `Kˣ` of a
commutative monoid `K`. -/
def cubeRootsSubgroup (K : Type*) [CommMonoid K] : Subgroup Kˣ :=
  (powMonoidHom 3 : Kˣ →* Kˣ).ker

lemma cubeRootsSubgroup_def (K : Type*) [CommMonoid K] :
    cubeRootsSubgroup K = (powMonoidHom 3 : Kˣ →* Kˣ).ker := rfl

@[simp, grind =]
lemma mem_cubeRootsSubgroup_iff {K : Type*} [CommMonoid K] {u : Kˣ} :
    u ∈ cubeRootsSubgroup K ↔ u ^ 3 = 1 := Iff.rfl

section RootCountDefs

/-- Twisted cube-root sum `Φ(x) = ∑ᶠ u ∈ mu3Set K, ψ (u * x ^ D)`. -/
noncomputable def twistedPhi {K : Type*} [Semiring K] (ψ : AddChar K ℂ) (D : ℕ) (x : K) : ℂ :=
  ∑ᶠ u ∈ mu3Set K, ψ (u * x ^ D)

lemma twistedPhi_def {K : Type*} [Semiring K] (ψ : AddChar K ℂ) (D : ℕ) (x : K) :
    twistedPhi ψ D x = ∑ᶠ u ∈ mu3Set K, ψ (u * x ^ D) := rfl

/-- Finite-sum representation of `twistedPhi` over `(Set.toFinite (mu3Set K)).toFinset`
when `K` is finite. -/
theorem twistedPhi_eq_sum {K : Type*} [Semiring K] [Finite K] (ψ : AddChar K ℂ) (D : ℕ) (x : K) :
    twistedPhi ψ D x = ∑ u ∈ (Set.toFinite (mu3Set K)).toFinset, ψ (u * x ^ D) :=
  finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite (mu3Set K))

/-- `Finset.filter` representation of `twistedPhi` under `[Fintype K]` and `[DecidableEq K]`. -/
theorem twistedPhi_eq_sum_filter {K : Type*} [Semiring K] [Fintype K] [DecidableEq K]
    (ψ : AddChar K ℂ) (D : ℕ) (x : K) :
    twistedPhi ψ D x = ∑ u ∈ Finset.univ.filter (fun u : K ↦ u ^ 3 = 1), ψ (u * x ^ D) := by
  rw [twistedPhi_eq_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp

/-- Additive Fourier transform `Φ̂(z) = ∑ᶠ t : K, twistedPhi ψ D t * ψ (z * t)`. -/
noncomputable def twistedPhiHat {K : Type*} [Semiring K] (ψ : AddChar K ℂ) (D : ℕ) (z : K) : ℂ :=
  ∑ᶠ t : K, twistedPhi ψ D t * ψ (z * t)

lemma twistedPhiHat_def {K : Type*} [Semiring K] (ψ : AddChar K ℂ) (D : ℕ) (z : K) :
    twistedPhiHat ψ D z = ∑ᶠ t : K, twistedPhi ψ D t * ψ (z * t) := rfl

/-- Finite-sum representation of `twistedPhiHat` over `K` when `[Fintype K]` holds. -/
theorem twistedPhiHat_eq_sum {K : Type*} [Semiring K] [Fintype K] (ψ : AddChar K ℂ) (D : ℕ)
    (z : K) :
    twistedPhiHat ψ D z = ∑ t : K, twistedPhi ψ D t * ψ (z * t) :=
  finsum_eq_sum_of_fintype _

/-- Two-variable twisted Weil sum
`W_{u,v}(A, B) = ∑ᶠ p : K × K, ψ (u * p.1 ^ D + v * (A * p.1 + B * p.2) ^ D + p.2 ^ D)`. -/
noncomputable def twistedWeilSum {K : Type*} [Semiring K] (ψ : AddChar K ℂ) (D : ℕ)
    (u v A B : K) : ℂ :=
  ∑ᶠ p : K × K, ψ (u * p.1 ^ D + v * (A * p.1 + B * p.2) ^ D + p.2 ^ D)

lemma twistedWeilSum_def {K : Type*} [Semiring K] (ψ : AddChar K ℂ) (D : ℕ) (u v A B : K) :
    twistedWeilSum ψ D u v A B =
      ∑ᶠ p : K × K, ψ (u * p.1 ^ D + v * (A * p.1 + B * p.2) ^ D + p.2 ^ D) := rfl

/-- Finite-sum representation of `twistedWeilSum` over `K × K` when `[Fintype K]` holds. -/
theorem twistedWeilSum_eq_sum {K : Type*} [Semiring K] [Fintype K] (ψ : AddChar K ℂ) (D : ℕ)
    (u v A B : K) :
    twistedWeilSum ψ D u v A B =
      ∑ x : K, ∑ y : K, ψ (u * x ^ D + v * (A * x + B * y) ^ D + y ^ D) := by
  rw [twistedWeilSum_def, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]

/-- Twisted root count `R_{u,v}(A, B) = {t : K | u * t ^ D + v * (A * t + B) ^ D = 1}.ncard`. -/
noncomputable def twistedRootCount {K : Type*} [Semiring K] (D : ℕ) (u v A B : K) : ℕ :=
  {t : K | u * t ^ D + v * (A * t + B) ^ D = 1}.ncard

lemma twistedRootCount_def {K : Type*} [Semiring K] (D : ℕ) (u v A B : K) :
    twistedRootCount D u v A B = {t : K | u * t ^ D + v * (A * t + B) ^ D = 1}.ncard := rfl

/-- `Finset.filter` cardinality representation of `twistedRootCount` under
`[Fintype K] [DecidableEq K]`. -/
theorem twistedRootCount_eq_card_filter {K : Type*} [Semiring K] [Fintype K] [DecidableEq K]
    (D : ℕ) (u v A B : K) :
    twistedRootCount D u v A B =
      (Finset.univ.filter fun t : K ↦ u * t ^ D + v * (A * t + B) ^ D = 1).card := by
  let F := Finset.univ.filter fun t : K ↦ u * t ^ D + v * (A * t + B) ^ D = 1
  have hF : (F : Set K) = {t : K | u * t ^ D + v * (A * t + B) ^ D = 1} := by ext t; simp [F]
  rw [twistedRootCount_def, ← hF, Set.ncard_coe_finset]

end RootCountDefs

/-! ### Preliminaries on the inverse power exponent `D` and cube roots `μ₃` -/

section PowerMapPreliminaries

variable {K : Type*} [Field K] [Fintype K]

private lemma pow_mul_eq_self_of_modEq {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) (x : K) :
    x ^ (m * D) = x := by
  simpa using pow_eq_pow_of_modEq_card_sub_one x (Nat.mul_pos hm hD) (le_refl 1) hmD

private lemma pow_pow_eq_self_left_of_modEq {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) (x : K) :
    (x ^ D) ^ m = x := by
  rw [← pow_mul, mul_comm, pow_mul_eq_self_of_modEq hm hD hmD]

private lemma pow_pow_eq_self_right_of_modEq {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) (x : K) :
    (x ^ m) ^ D = x := by
  rw [← pow_mul, pow_mul_eq_self_of_modEq hm hD hmD]

private lemma leftInverse_pow_of_modEq {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) :
    Function.LeftInverse (fun x : K ↦ x ^ m) (fun x : K ↦ x ^ D) :=
  pow_pow_eq_self_left_of_modEq hm hD hmD

private lemma rightInverse_pow_of_modEq {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) :
    Function.RightInverse (fun x : K ↦ x ^ m) (fun x : K ↦ x ^ D) :=
  pow_pow_eq_self_right_of_modEq hm hD hmD

/-- Under `1 ≤ m`, `1 ≤ D`, and `m * D ≡ 1 [MOD Fintype.card K - 1]`, `x ↦ x ^ D` is bijective on
`K` and fixes `0` and `1`. -/
theorem bijective_pow_of_modEq {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) :
    Function.Bijective (fun x : K ↦ x ^ D) ∧ (0 : K) ^ D = 0 ∧ (1 : K) ^ D = 1 :=
  ⟨⟨(leftInverse_pow_of_modEq hm hD hmD).injective,
    (rightInverse_pow_of_modEq hm hD hmD).surjective⟩,
    zero_pow (by omega), one_pow D⟩

/-- Under `1 ≤ m`, `1 ≤ D`, and `m * D ≡ 1 [MOD Fintype.card K - 1]`, `x ↦ x ^ m` is bijective on
`K` and fixes `0` and `1`. -/
theorem bijective_pow_inv_of_modEq {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) :
    Function.Bijective (fun x : K ↦ x ^ m) ∧ (0 : K) ^ m = 0 ∧ (1 : K) ^ m = 1 :=
  bijective_pow_of_modEq hD hm (mul_comm D m ▸ hmD)

/-- For a primitive additive character `ψ : AddChar K ℂ`, `C ≠ 0`, and `m * D ≡ 1 [MOD #K - 1]`
with `1 ≤ m` and `1 ≤ D`, the twisted character sum `∑ y : K, ψ (C * y ^ D)` vanishes. -/
theorem sum_addChar_mul_pow_eq_zero {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive)
    {C : K} (hC : C ≠ 0) :
    ∑ y : K, ψ (C * y ^ D) = 0 := by
  classical
  have hbij := (bijective_pow_of_modEq hm hD hmD).1
  have hsum : ∑ y : K, ψ (C * y ^ D) = ∑ x : K, ψ (C * x) :=
    Fintype.sum_bijective (fun y : K ↦ y ^ D) hbij _ _ fun _ ↦ rfl
  rw [hsum]
  simp_rw [mul_comm C]
  rw [AddChar.sum_mulShift C hψ, ite_eq_right hC, Nat.cast_zero]

/-- Complete evaluation of `∑ y : K, ψ (C * y ^ D)` when `ψ` is primitive and
`m * D ≡ 1 [MOD #K - 1]` with `1 ≤ m` and `1 ≤ D`: equals `#K` if `C = 0` and `0` otherwise. -/
theorem sum_addChar_mul_pow_eq_ite [DecidableEq K] {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (C : K) :
    ∑ y : K, ψ (C * y ^ D) = if C = 0 then (Fintype.card K : ℂ) else 0 := by
  split_ifs with hC
  · simp [hC]
  · exact sum_addChar_mul_pow_eq_zero hm hD hmD hψ hC

end PowerMapPreliminaries

section Mu3Preliminaries

lemma ne_zero_of_mem_mu3Set {K : Type*} [Semiring K] [Nontrivial K] {u : K} (hu : u ∈ mu3Set K) :
    u ≠ 0 := by
  intro h0
  rw [mem_mu3Set_iff, h0, zero_pow three_ne_zero] at hu
  exact zero_ne_one hu

lemma zero_notMem_mu3Set (K : Type*) [Semiring K] [Nontrivial K] : (0 : K) ∉ mu3Set K :=
  fun h ↦ ne_zero_of_mem_mu3Set h rfl

section Mu3Field

variable {K : Type*} [Field K]

/-- In a field `K`, `Nat.card (cubeRootsSubgroup K) = (mu3Set K).ncard`. -/
theorem natCard_cubeRootsSubgroup_eq_ncard_mu3Set :
    Nat.card (cubeRootsSubgroup K) = (mu3Set K).ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun u ↦ ⟨(u.1 : K), by
        rw [mem_mu3Set_iff, ← Units.val_pow_eq_pow_val, mem_cubeRootsSubgroup_iff.mp u.2,
          Units.val_one]⟩
      invFun := fun v ↦ ⟨Units.mk0 v.1 (ne_zero_of_mem_mu3Set v.2), by
        rw [mem_cubeRootsSubgroup_iff]
        ext
        simp [mem_mu3Set_iff.mp v.2]⟩
      left_inv := fun u ↦ by ext; simp
      right_inv := fun v ↦ by ext; simp }

/-- For any nonzero `A : K`, the nonzero cube fibre `{b : K | b ≠ 0 ∧ b ^ 3 = A ^ 3}` coincides
with the coset `(fun u ↦ A * u) '' mu3Set K`. -/
theorem cube_fiber_ne_zero_eq_image_mu3Set {A : K} (hA : A ≠ 0) :
    {b : K | b ≠ 0 ∧ b ^ 3 = A ^ 3} = (fun u ↦ A * u) '' mu3Set K := by
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_mu3Set_iff]
  refine ⟨fun ⟨_, hb⟩ ↦ ⟨A⁻¹ * b, ?_, mul_inv_cancel_left₀ hA b⟩, ?_⟩
  · rw [mul_pow, inv_pow, hb, inv_mul_cancel₀ (pow_ne_zero 3 hA)]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨mul_ne_zero hA (ne_zero_of_mem_mu3Set hu), ?_⟩
    rw [mul_pow, hu, mul_one]

/-- For any nonzero `A : K`, `{b : K | b ^ 3 = A ^ 3} = (fun u ↦ A * u) '' mu3Set K`. -/
theorem cube_fiber_eq_image_mu3Set {A : K} (hA : A ≠ 0) :
    {b : K | b ^ 3 = A ^ 3} = (fun u ↦ A * u) '' mu3Set K := by
  rw [← cube_fiber_ne_zero_eq_image_mu3Set hA]
  ext b
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hb ↦ ⟨?_, hb⟩, fun h ↦ h.2⟩
  intro h0
  rw [h0, zero_pow three_ne_zero] at hb
  exact pow_ne_zero 3 hA hb.symm

/-- For any nonzero `A : K`, `{b : K | b ≠ 0 ∧ b ^ 3 = A ^ 3}` has `ncard` equal to
`(mu3Set K).ncard`. -/
theorem ncard_cube_fiber_ne_zero {A : K} (hA : A ≠ 0) :
    {b : K | b ≠ 0 ∧ b ^ 3 = A ^ 3}.ncard = (mu3Set K).ncard := by
  rw [cube_fiber_ne_zero_eq_image_mu3Set hA,
    Set.ncard_image_of_injective _ (mul_right_injective₀ hA)]

/-- For any nonzero `A : K`, `{b : K | b ^ 3 = A ^ 3}` has `ncard` equal to `(mu3Set K).ncard`. -/
theorem ncard_cube_fiber {A : K} (hA : A ≠ 0) :
    {b : K | b ^ 3 = A ^ 3}.ncard = (mu3Set K).ncard := by
  rw [cube_fiber_eq_image_mu3Set hA, Set.ncard_image_of_injective _ (mul_right_injective₀ hA)]

/-- For `b ∈ mu3Set K`, right multiplication by `b⁻¹` maps `mu3Set K` bijectively onto itself. -/
theorem bijOn_mul_inv_mu3Set {b : K} (hb : b ∈ mu3Set K) :
    Set.BijOn (fun a : K ↦ a * b⁻¹) (mu3Set K) (mu3Set K) := by
  have hb0 : b ≠ 0 := ne_zero_of_mem_mu3Set hb
  refine ⟨fun a ha ↦ ?_, (mul_left_injective₀ (inv_ne_zero hb0)).injOn, fun c hc ↦ ?_⟩
  · rw [mem_mu3Set_iff, mul_pow, inv_pow, mem_mu3Set_iff.mp ha, mem_mu3Set_iff.mp hb, inv_one,
      mul_one]
  · refine ⟨c * b, ?_, mul_inv_cancel_right₀ hb0 c⟩
    rw [mem_mu3Set_iff, mul_pow, mem_mu3Set_iff.mp hc, mem_mu3Set_iff.mp hb, mul_one]

end Mu3Field

section Mu3Finite

variable {K : Type*} [Field K] [Finite K]

/-- In a finite field `K`, `0 < (mu3Set K).ncard`. -/
theorem ncard_mu3Set_pos : 0 < (mu3Set K).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, one_mem_mu3Set K⟩

/-- In a finite field `K`, `(mu3Set K).ncard ≠ 0`. -/
theorem ncard_mu3Set_ne_zero : (mu3Set K).ncard ≠ 0 :=
  ncard_mu3Set_pos.ne'

/-- When `(mu3Set K).ncard = 1`, every nonzero element of `K` has a nonzero cube root in `K`. -/
theorem exists_ne_zero_pow_three_eq_of_ncard_mu3Set_eq_one (hc : (mu3Set K).ncard = 1) {a : K}
    (ha : a ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ b ^ 3 = a := by
  have hker : Nat.card (powMonoidHom 3 : Kˣ →* Kˣ).ker = 1 := by
    rw [← cubeRootsSubgroup_def, natCard_cubeRootsSubgroup_eq_ncard_mu3Set, hc]
  have hinj : Function.Injective (powMonoidHom 3 : Kˣ →* Kˣ) := by
    rw [injective_iff_map_eq_one]
    intro u hu
    have hsub : Subsingleton (powMonoidHom 3 : Kˣ →* Kˣ).ker :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [hker])
    exact congrArg Subtype.val (hsub.elim ⟨u, hu⟩ ⟨1, (powMonoidHom 3).map_one⟩)
  have hsurj : Function.Surjective (powMonoidHom 3 : Kˣ →* Kˣ) :=
    Finite.injective_iff_surjective.mp hinj
  obtain ⟨u, hu⟩ := hsurj (Units.mk0 a ha)
  have huval : ((u ^ 3 : Kˣ) : K) = a := by simpa [powMonoidHom_apply] using congrArg Units.val hu
  exact ⟨(u : K), u.ne_zero, by rwa [Units.val_pow_eq_pow_val] at huval⟩

/-- When `(mu3Set K).ncard = 1`, every element of `K` is a cube in `K`. -/
theorem exists_pow_three_eq_of_ncard_mu3Set_eq_one (hc : (mu3Set K).ncard = 1) (a : K) :
    ∃ b : K, b ^ 3 = a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, zero_pow three_ne_zero⟩
  · obtain ⟨b, _, hb⟩ := exists_ne_zero_pow_three_eq_of_ncard_mu3Set_eq_one hc ha
    exact ⟨b, hb⟩

end Mu3Finite

section Mu3Fintype

variable {K : Type*} [Field K] [Fintype K]

/-- In a finite field `K`, `Nat.card (cubeRootsSubgroup K) = Nat.gcd 3 (Fintype.card K - 1)`. -/
theorem natCard_cubeRootsSubgroup :
    Nat.card (cubeRootsSubgroup K) = Nat.gcd 3 (Fintype.card K - 1) := by
  classical
  rw [cubeRootsSubgroup_def, ← Subgroup.index_range, IsCyclic.index_powMonoidHom_range,
    Nat.card_eq_fintype_card, Fintype.card_units, Nat.gcd_comm]

/-- In a finite field `K`, `(mu3Set K).ncard = Nat.gcd 3 (Fintype.card K - 1)`. -/
theorem ncard_mu3Set : (mu3Set K).ncard = Nat.gcd 3 (Fintype.card K - 1) := by
  rw [← natCard_cubeRootsSubgroup_eq_ncard_mu3Set, natCard_cubeRootsSubgroup]

/-- When `Fintype.card K = 2 ^ n` with `1 ≤ n` and `Even n`, `(mu3Set K).ncard = 3`. -/
theorem ncard_mu3Set_eq_three_of_even {n : ℕ} (hK : Fintype.card K = 2 ^ n) (hn1 : 1 ≤ n)
    (hn : Even n) :
    (mu3Set K).ncard = 3 := by
  rw [ncard_mu3Set, hK]
  rcases hn with ⟨j, rfl⟩
  have hj : 1 ≤ j := by omega
  have h4 : 4 ^ j ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow j
  have h2n : 2 ^ (j + j) = 4 ^ j := by rw [← two_mul, pow_mul]; rfl
  have hdvd : 3 ∣ 2 ^ (j + j) - 1 := by
    rw [h2n]
    have h1 : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
    have hmod : (4 ^ j - 1) % 3 = 0 := by
      have hm := h4
      rw [Nat.ModEq] at hm
      omega
    exact Nat.dvd_of_mod_eq_zero hmod
  exact Nat.gcd_eq_left hdvd

/-- When `Fintype.card K = 2 ^ n` with `Odd n`, `(mu3Set K).ncard = 1`. -/
theorem ncard_mu3Set_eq_one_of_odd {n : ℕ} (hK : Fintype.card K = 2 ^ n) (hn : Odd n) :
    (mu3Set K).ncard = 1 := by
  rw [ncard_mu3Set, hK]
  rcases hn with ⟨j, rfl⟩
  have h4 : 4 ^ j ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow j
  have hpow : 2 ^ (2 * j + 1) ≡ 2 [MOD 3] := by
    rw [pow_succ, pow_mul]
    simpa using h4.mul_right 2
  have hnotdvd : ¬ (3 ∣ 2 ^ (2 * j + 1) - 1) := by
    rw [Nat.ModEq] at hpow
    rintro ⟨q, hq⟩
    have h1 : 1 ≤ 2 ^ (2 * j + 1) := Nat.one_le_two_pow
    omega
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnotdvd

/-- Under `1 ≤ m`, `1 ≤ D`, and `m * D ≡ 1 [MOD #K - 1]`, `u ↦ (u⁻¹) ^ D` maps `mu3Set K`
bijectively onto `mu3Set K`, with explicit inverse `v ↦ (v ^ m)⁻¹` on `mu3Set K`. -/
theorem bijOn_inv_pow_mu3Set {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) :
    Set.BijOn (fun u : K ↦ u⁻¹ ^ D) (mu3Set K) (mu3Set K) ∧
      Set.LeftInvOn (fun v : K ↦ (v ^ m)⁻¹) (fun u : K ↦ u⁻¹ ^ D) (mu3Set K) ∧
      Set.RightInvOn (fun v : K ↦ (v ^ m)⁻¹) (fun u : K ↦ u⁻¹ ^ D) (mu3Set K) := by
  have hmaps₁ : Set.MapsTo (fun u : K ↦ u⁻¹ ^ D) (mu3Set K) (mu3Set K) := fun u hu ↦ by
    rw [mem_mu3Set_iff, ← pow_mul, mul_comm D 3, pow_mul, inv_pow, mem_mu3Set_iff.mp hu, inv_one,
      one_pow]
  have hmaps₂ : Set.MapsTo (fun v : K ↦ (v ^ m)⁻¹) (mu3Set K) (mu3Set K) := fun v hv ↦ by
    rw [mem_mu3Set_iff, inv_pow, ← pow_mul, mul_comm m 3, pow_mul, mem_mu3Set_iff.mp hv, one_pow,
      inv_one]
  have hleft : Set.LeftInvOn (fun v : K ↦ (v ^ m)⁻¹) (fun u : K ↦ u⁻¹ ^ D) (mu3Set K) :=
    fun u _ ↦ by dsimp only; rw [pow_pow_eq_self_left_of_modEq hm hD hmD, inv_inv]
  have hright : Set.RightInvOn (fun v : K ↦ (v ^ m)⁻¹) (fun u : K ↦ u⁻¹ ^ D) (mu3Set K) :=
    fun v _ ↦ by dsimp only; rw [inv_inv, pow_pow_eq_self_right_of_modEq hm hD hmD]
  exact ⟨Set.InvOn.bijOn ⟨hleft, hright⟩ hmaps₁ hmaps₂, hleft, hright⟩

end Mu3Fintype

end Mu3Preliminaries

/-! ### Closed form of the phase and evaluation at cubes and non-cubes -/

section ClosedForm

variable {K : Type*} [Field K] [Fintype K]

/-- Orthogonality for Gauss-sum products: for every `a ≠ 0` in a finite field `K`,
`∑ᶠ χ : MulChar K ℂ, gaussSum ((χ ^ 3) ^ m) ψ * gaussSum (χ ^ 3)⁻¹ ψ * χ a` equals
`(#K - 1) * ∑ᶠ x : Kˣ, ∑ᶠ y ∈ {y : K | y ^ 3 = a * (x : K) ^ (3 * m)}, ψ ((x : K) + y)`. -/
theorem finsum_gaussSum_pow_three_mul_inv (ψ : AddChar K ℂ) (m : ℕ) {a : K} (ha : a ≠ 0) :
    ∑ᶠ χ : MulChar K ℂ, gaussSum ((χ ^ 3) ^ m) ψ * gaussSum (χ ^ 3)⁻¹ ψ * χ a =
      ((Fintype.card K - 1 : ℕ) : ℂ) *
        ∑ᶠ x : Kˣ, ∑ᶠ y ∈ {y : K | y ^ 3 = a * (x : K) ^ (3 * m)}, ψ ((x : K) + y) := by
  classical
  let _ : NeZero (Monoid.exponent Kˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Kˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hexp (χ : MulChar K ℂ) :
      gaussSum ((χ ^ 3) ^ m) ψ * gaussSum (χ ^ 3)⁻¹ ψ * χ a =
        ∑ x : Kˣ, ∑ y : Kˣ,
          χ ((x : K) ^ (3 * m) * ((y : K) ^ 3)⁻¹ * a) * ψ ((x : K) + (y : K)) := by
    rw [gaussSum_eq_sum_units, gaussSum_eq_sum_units, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hx : ((χ ^ 3) ^ m) (x : K) = χ ((x : K) ^ (3 * m)) := by
      rw [← pow_mul, ← Units.val_pow_eq_pow_val, MulChar.pow_apply_coe, ← map_pow,
        Units.val_pow_eq_pow_val]
    have hy : (χ ^ 3)⁻¹ (y : K) = χ (((y : K) ^ 3)⁻¹) := by
      have hyu : (((y ^ 3)⁻¹ : Kˣ) : K) = ((y : K) ^ 3)⁻¹ := by
        rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      rw [MulChar.inv_apply_unit, MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val,
        inv_pow, ← hyu]
    rw [hx, hy, AddChar.map_add_eq_mul, map_mul, map_mul]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, MulChar.sum_apply_eq_ite, Nat.card_eq_fintype_card,
    Fintype.card_units, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hset : (Set.toFinite {y : K | y ^ 3 = a * (x : K) ^ (3 * m)}).toFinset =
      (Finset.univ.filter fun y : Kˣ ↦ (y : K) ^ 3 = a * (x : K) ^ (3 * m)).map
        ⟨Units.val, Units.val_injective⟩ := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    refine ⟨fun hz ↦ ?_, fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hy⟩
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, zero_pow three_ne_zero] at hz
      exact mul_ne_zero ha (pow_ne_zero (3 * m) x.ne_zero) hz.symm
    exact ⟨Units.mk0 z hz0, by simpa using hz, Units.val_mk0 hz0⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), hset, Finset.sum_map,
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hcond : (x : K) ^ (3 * m) * ((y : K) ^ 3)⁻¹ * a = 1 ↔
      (y : K) ^ 3 = a * (x : K) ^ (3 * m) := by
    have hy3 : (y : K) ^ 3 ≠ 0 := pow_ne_zero 3 y.ne_zero
    rw [show (x : K) ^ (3 * m) * ((y : K) ^ 3)⁻¹ * a = a * (x : K) ^ (3 * m) * ((y : K) ^ 3)⁻¹ by
      ring, mul_inv_eq_one₀ hy3, eq_comm]
  by_cases h : (y : K) ^ 3 = a * (x : K) ^ (3 * m)
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h, zero_mul]

/-- Gauss-ratio decomposition when `χ ^ 3 = 1` with primitive `ψ`. -/
theorem gaussSum_pow_three_mul_div_of_eq_one {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (m : ℕ)
    {χ : MulChar K ℂ} (hχ : χ ^ 3 = 1) :
    gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ =
      gaussSum ((χ ^ 3) ^ m) ψ * gaussSum (χ ^ 3)⁻¹ ψ / (Fintype.card K : ℂ) +
        (1 - 1 / (Fintype.card K : ℂ)) := by
  have hQ : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [pow_mul, hχ, one_pow, inv_one, gaussSum_one_of_isPrimitive hψ]
  field_simp
  ring

section CharTwoClosedForm

variable [CharP K 2]

/-- Gauss-ratio decomposition when `χ ^ 3 ≠ 1` in characteristic `2` with primitive `ψ`. -/
theorem gaussSum_pow_three_mul_div_of_ne_one {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (m : ℕ)
    {χ : MulChar K ℂ} (hχ : χ ^ 3 ≠ 1) :
    gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ =
      gaussSum ((χ ^ 3) ^ m) ψ * gaussSum (χ ^ 3)⁻¹ ψ / (Fintype.card K : ℂ) := by
  have hQ : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hGne : gaussSum (χ ^ 3) ψ ≠ 0 := gaussSum_ne_zero_of_isPrimitive (χ ^ 3) hψ
  have hGinv : gaussSum (χ ^ 3)⁻¹ ψ ≠ 0 := gaussSum_ne_zero_of_isPrimitive (χ ^ 3)⁻¹ hψ
  have hprod := gaussSum_mul_inv_of_isPrimitive_char_two hχ hψ
  rw [pow_mul, ← hprod]
  field_simp

/-- Uniform Gauss-ratio decomposition in characteristic `2` for every multiplicative character
`χ : MulChar K ℂ` and primitive additive character `ψ`. -/
theorem gaussSum_pow_three_mul_div {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (m : ℕ)
    (χ : MulChar K ℂ) [Decidable (χ ^ 3 = 1)] :
    gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ =
      gaussSum ((χ ^ 3) ^ m) ψ * gaussSum (χ ^ 3)⁻¹ ψ / (Fintype.card K : ℂ) +
        if χ ^ 3 = 1 then 1 - 1 / (Fintype.card K : ℂ) else 0 := by
  split_ifs with hχ
  · exact gaussSum_pow_three_mul_div_of_eq_one hψ m hχ
  · rw [add_zero]
    exact gaussSum_pow_three_mul_div_of_ne_one hψ m hχ

/-- Closed form of `2 * S a` at any nonzero `a : K` for any function `S : K → ℂ` satisfying the
all-character Walsh formula with exponent `3 * m`. -/
theorem two_mul_walsh_closed_form {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {m : ℕ} {S : K → ℂ}
    (hS : ∀ a : K, a ≠ 0 →
      2 * S a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a)
    {a : K} (ha : a ≠ 0) :
    2 * S a = ({b : K | b ^ 3 = a}.ncard : ℂ) +
      ∑ᶠ x : Kˣ, ∑ᶠ y ∈ {y : K | y ^ 3 = a * (x : K) ^ (3 * m)}, ψ ((x : K) + y) := by
  classical
  let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  have hQ : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
  have hN : ((Fintype.card K - 1 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hNcast : ((Fintype.card K - 1 : ℕ) : ℂ) = (Fintype.card K : ℂ) - 1 := by
    rw [Nat.cast_sub h1lt.le, Nat.cast_one]
  rw [hS a ha, finsum_eq_sum_of_fintype]
  simp_rw [gaussSum_pow_three_mul_div hψ m, add_mul]
  rw [Finset.sum_add_distrib]
  have hfirst :
      ∑ χ : MulChar K ℂ,
          gaussSum ((χ ^ 3) ^ m) ψ * gaussSum (χ ^ 3)⁻¹ ψ / (Fintype.card K : ℂ) * χ a =
        ((Fintype.card K - 1 : ℕ) : ℂ) / (Fintype.card K : ℂ) *
          ∑ᶠ x : Kˣ, ∑ᶠ y ∈ {y : K | y ^ 3 = a * (x : K) ^ (3 * m)}, ψ ((x : K) + y) := by
    have hpull :
        ∑ χ : MulChar K ℂ,
            gaussSum ((χ ^ 3) ^ m) ψ * gaussSum (χ ^ 3)⁻¹ ψ / (Fintype.card K : ℂ) * χ a =
          (1 / (Fintype.card K : ℂ)) *
            ∑ᶠ χ : MulChar K ℂ, gaussSum ((χ ^ 3) ^ m) ψ * gaussSum (χ ^ 3)⁻¹ ψ * χ a := by
      rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ by ring
    rw [hpull, finsum_gaussSum_pow_three_mul_inv ψ m ha]
    ring
  have hsecond :
      ∑ χ : MulChar K ℂ,
          (if χ ^ 3 = 1 then 1 - 1 / (Fintype.card K : ℂ) else 0) * χ a =
        (1 - 1 / (Fintype.card K : ℂ)) * ({b : K | b ^ 3 = a}.ncard : ℂ) := by
    have hfilt :
        ∑ χ : MulChar K ℂ,
            (if χ ^ 3 = 1 then 1 - 1 / (Fintype.card K : ℂ) else 0) * χ a =
          (1 - 1 / (Fintype.card K : ℂ)) * ∑ χ ∈ MulChar.torsionFinset K ℂ 3, χ a := by
      have htors : Finset.univ.filter (fun χ : MulChar K ℂ ↦ χ ^ 3 = 1) =
          MulChar.torsionFinset K ℂ 3 := by
        ext χ; simp [MulChar.mem_torsionFinset]
      rw [← htors, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      split_ifs <;> ring
    rw [hfilt]
    congr 1
    have h1mem : (1 : MulChar K ℂ) ∈ MulChar.torsionFinset K ℂ 3 := by
      rw [MulChar.mem_torsionFinset, one_pow]
    have h1a : (1 : MulChar K ℂ) a = 1 := MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)
    rw [← Finset.add_sum_erase _ _ h1mem, h1a,
      ← MulChar.card_toFinset_pow_eq_one_add_sum_torsionFinset_erase (by decide : 0 < 3) a]
    congr 1
    have hfin : {b : K | b ^ 3 = a}.Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hfin]
    congr 1
    ext b
    simp
  rw [hfirst, hsecond]
  have hcoeff1 :
      (Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ) *
        (((Fintype.card K - 1 : ℕ) : ℂ) / (Fintype.card K : ℂ)) = 1 := by
    field_simp
  have hcoeff2 :
      (Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ) *
        (1 - 1 / (Fintype.card K : ℂ)) = 1 := by
    rw [hNcast] at hN ⊢
    field_simp
  linear_combination
    (∑ᶠ x : Kˣ, ∑ᶠ y ∈ {y : K | y ^ 3 = a * (x : K) ^ (3 * m)}, ψ ((x : K) + y)) * hcoeff1 +
      ({b : K | b ^ 3 = a}.ncard : ℂ) * hcoeff2

/-- Vanishing at non-cubes: if `a ≠ 0` is not a cube in `K` and `S` satisfies the all-character
Walsh formula, then `S a = 0`. -/
theorem walsh_eq_zero_of_not_exists_cube {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {m : ℕ}
    {S : K → ℂ}
    (hS : ∀ a : K, a ≠ 0 →
      2 * S a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a)
    {a : K} (ha : a ≠ 0) (hnc : ¬ ∃ b : K, b ^ 3 = a) :
    S a = 0 := by
  have h2S := two_mul_walsh_closed_form hψ hS ha
  have hempty1 : {b : K | b ^ 3 = a} = ∅ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hb ↦ hnc ⟨b, hb⟩
  have hempty2 (x : Kˣ) : {y : K | y ^ 3 = a * (x : K) ^ (3 * m)} = ∅ := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hy
    refine hnc ⟨y * ((x : K) ^ m)⁻¹, ?_⟩
    have hx3m : (x : K) ^ (3 * m) ≠ 0 := pow_ne_zero (3 * m) x.ne_zero
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm m 3, hy, mul_inv_cancel_right₀ hx3m]
  simp_rw [hempty1, hempty2, Set.ncard_empty, Nat.cast_zero, finsum_mem_empty, finsum_zero,
    add_zero] at h2S
  exact (mul_eq_zero.mp h2S).resolve_left two_ne_zero

/-- Transform identity at cubes: for every nonzero `A : K`, `2 * S (A ^ 3) = twistedPhiHat ψ D A`
whenever `S` satisfies the all-character Walsh formula and `m * D ≡ 1 [MOD #K - 1]` with
`1 ≤ m` and `1 ≤ D`. -/
theorem two_mul_walsh_cube_eq_twistedPhiHat {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {m D : ℕ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {S : K → ℂ}
    (hS : ∀ a : K, a ≠ 0 →
      2 * S a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a)
    {A : K} (hA : A ≠ 0) :
    2 * S (A ^ 3) = twistedPhiHat ψ D A := by
  classical
  let M : Finset K := (Set.toFinite (mu3Set K)).toFinset
  have hMcard : (M.card : ℂ) = ((mu3Set K).ncard : ℂ) := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have h2S := two_mul_walsh_closed_form hψ hS (pow_ne_zero 3 hA)
  rw [ncard_cube_fiber hA, finsum_eq_sum_of_fintype] at h2S
  have hinner (x : Kˣ) :
      (∑ᶠ y ∈ {y : K | y ^ 3 = A ^ 3 * (x : K) ^ (3 * m)}, ψ ((x : K) + y)) =
        ∑ u ∈ M, ψ ((x : K) + u * A * (x : K) ^ m) := by
    have hAxm : A * (x : K) ^ m ≠ 0 := mul_ne_zero hA (pow_ne_zero m x.ne_zero)
    have hpow : A ^ 3 * (x : K) ^ (3 * m) = (A * (x : K) ^ m) ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm m 3]
    have hset :
        (Set.toFinite {y : K | y ^ 3 = A ^ 3 * (x : K) ^ (3 * m)}).toFinset =
          M.map ⟨fun u ↦ (A * (x : K) ^ m) * u, mul_right_injective₀ hAxm⟩ := by
      ext y
      simp only [Set.Finite.mem_toFinset, hpow, cube_fiber_eq_image_mu3Set hAxm,
        Set.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk, M]
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), hset, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk]
    rw [show (A * (x : K) ^ m) * u = u * A * (x : K) ^ m by ring]
  simp_rw [hinner] at h2S
  rw [Finset.sum_comm, ← hMcard] at h2S
  have hrestore :
      (M.card : ℂ) + ∑ u ∈ M, ∑ x : Kˣ, ψ ((x : K) + u * A * (x : K) ^ m) =
        ∑ u ∈ M, ∑ x : K, ψ (x + u * A * x ^ m) := by
    have hterm (u : K) :
        1 + ∑ x : Kˣ, ψ ((x : K) + u * A * (x : K) ^ m) =
          ∑ x : K, ψ (x + u * A * x ^ m) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K))]
      have h0 : ψ ((0 : K) + u * A * (0 : K) ^ m) = 1 := by
        rw [zero_pow (by omega), mul_zero, add_zero, AddChar.map_zero_eq_one]
      rw [h0]
      congr 1
      exact (Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
        (fun w _ ↦ ⟨(w : K), Finset.mem_erase.mpr ⟨Units.ne_zero w, Finset.mem_univ _⟩,
          Units.ext rfl⟩) (fun _ _ ↦ rfl)).symm
    have hones : (M.card : ℂ) = ∑ _ ∈ M, (1 : ℂ) := by simp
    rw [hones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ hterm u
  rw [hrestore] at h2S
  have hsub (u : K) (hu : u ∈ M) :
      ∑ x : K, ψ (x + u * A * x ^ m) = ∑ t : K, ψ (u⁻¹ ^ D * t ^ D + A * t) := by
    have hu3 : u ∈ mu3Set K := (Set.Finite.mem_toFinset _).mp hu
    have hu0 : u ≠ 0 := ne_zero_of_mem_mu3Set hu3
    have hτ : u⁻¹ ^ D ≠ 0 := pow_ne_zero D (inv_ne_zero hu0)
    have hbij : Function.Bijective (fun t : K ↦ u⁻¹ ^ D * t ^ D) :=
      (mulLeft_bijective₀ _ hτ).comp (bijective_pow_of_modEq hm hD hmD).1
    refine (Fintype.sum_bijective (fun t : K ↦ u⁻¹ ^ D * t ^ D) hbij _ _ fun t ↦ ?_).symm
    have hxm : (u⁻¹ ^ D * t ^ D) ^ m = u⁻¹ * t := by
      rw [mul_pow, pow_pow_eq_self_left_of_modEq hm hD hmD,
        pow_pow_eq_self_left_of_modEq hm hD hmD]
    rw [hxm, show u * A * (u⁻¹ * t) = A * (u * u⁻¹) * t by ring, mul_inv_cancel₀ hu0, mul_one]
  rw [Finset.sum_congr rfl hsub] at h2S
  have hbijM := (bijOn_inv_pow_mu3Set (K := K) hm hD hmD).1
  have hperm :
      ∑ u ∈ M, ∑ t : K, ψ (u⁻¹ ^ D * t ^ D + A * t) =
        ∑ v ∈ M, ∑ t : K, ψ (v * t ^ D + A * t) := by
    refine Finset.sum_bij (fun u _ ↦ u⁻¹ ^ D) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro u hu
      exact (Set.Finite.mem_toFinset _).mpr (hbijM.mapsTo ((Set.Finite.mem_toFinset _).mp hu))
    · intro u₁ hu₁ u₂ hu₂ h
      exact hbijM.injOn ((Set.Finite.mem_toFinset _).mp hu₁)
        ((Set.Finite.mem_toFinset _).mp hu₂) h
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := hbijM.surjOn ((Set.Finite.mem_toFinset _).mp hv)
      exact ⟨u, (Set.Finite.mem_toFinset _).mpr hu, rfl⟩
  rw [hperm, Finset.sum_comm] at h2S
  rw [h2S, twistedPhiHat_eq_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [AddChar.map_add_eq_mul]
  rw [← Finset.sum_mul, twistedPhi_eq_sum]

/-- Fibrewise reindexing of the phase triple sum: for nonzero `A, B : K`,
`8 * phaseTripleSum S (A ^ 3) (B ^ 3) * #(mu3Set K)` equals
`∑ᶠ z : Kˣ, twistedPhiHat ψ D z * twistedPhiHat ψ D (A * z) * twistedPhiHat ψ D (B * z)`. -/
theorem eight_mul_phaseTripleSum_mul_ncard_mu3Set {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive)
    {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D) (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {S : K → ℂ}
    (hS : ∀ a : K, a ≠ 0 →
      2 * S a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a)
    {A B : K} (hA : A ≠ 0) (hB : B ≠ 0) :
    8 * phaseTripleSum S (A ^ 3) (B ^ 3) * ((mu3Set K).ncard : ℂ) =
      ∑ᶠ z : Kˣ, twistedPhiHat ψ D (z : K) * twistedPhiHat ψ D (A * (z : K)) *
        twistedPhiHat ψ D (B * (z : K)) := by
  classical
  rw [phaseTripleSum_eq_sum, finsum_eq_sum_of_fintype]
  let f : Kˣ → ℂ := fun w ↦ 8 * (S (w : K) * S (A ^ 3 * (w : K)) * S (B ^ 3 * (w : K)))
  have hfz (z : Kˣ) :
      twistedPhiHat ψ D (z : K) * twistedPhiHat ψ D (A * (z : K)) *
          twistedPhiHat ψ D (B * (z : K)) =
        f (z ^ 3) := by
    have hz : (z : K) ≠ 0 := z.ne_zero
    have hAz : A * (z : K) ≠ 0 := mul_ne_zero hA hz
    have hBz : B * (z : K) ≠ 0 := mul_ne_zero hB hz
    rw [← two_mul_walsh_cube_eq_twistedPhiHat hψ hm hD hmD hS hz,
      ← two_mul_walsh_cube_eq_twistedPhiHat hψ hm hD hmD hS hAz,
      ← two_mul_walsh_cube_eq_twistedPhiHat hψ hm hD hmD hS hBz]
    dsimp only [f]
    rw [Units.val_pow_eq_pow_val, mul_pow, mul_pow]
    ring
  simp_rw [hfz]
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun z : Kˣ ↦ z ^ 3) (fun _ _ ↦ Finset.mem_univ _) (fun z ↦ f (z ^ 3))).symm
  rw [hfib]
  have hterm (w : Kˣ) :
      ∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ z ^ 3 = w), f (z ^ 3) =
        ((mu3Set K).ncard : ℂ) * f w := by
    have hcongr : ∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ z ^ 3 = w), f (z ^ 3) =
        ((Finset.univ.filter (fun z : Kˣ ↦ z ^ 3 = w)).card : ℂ) * f w := by
      rw [Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2], Finset.sum_const,
        nsmul_eq_mul]
    rw [hcongr]
    by_cases hcube : ∃ z₀ : Kˣ, z₀ ^ 3 = w
    · obtain ⟨z₀, rfl⟩ := hcube
      congr 1
      have hcard : (Finset.univ.filter (fun z : Kˣ ↦ z ^ 3 = z₀ ^ 3)).card =
          {b : K | b ^ 3 = (z₀ : K) ^ 3}.ncard := by
        have hfin : {b : K | b ^ 3 = (z₀ : K) ^ 3}.Finite := Set.toFinite _
        rw [Set.ncard_eq_toFinset_card _ hfin]
        refine Finset.card_bij (fun z _ ↦ (z : K))
          (fun z hz ↦ (Set.Finite.mem_toFinset _).mpr ?_)
          (fun _ _ _ _ h ↦ Units.ext h)
          (fun b hb ↦ ?_)
        · have heq := congrArg Units.val (Finset.mem_filter.mp hz).2
          simpa [Units.val_pow_eq_pow_val] using heq
        · have hb3 : b ^ 3 = (z₀ : K) ^ 3 := (Set.Finite.mem_toFinset _).mp hb
          have hb0 : b ≠ 0 := by
            intro h0
            rw [h0, zero_pow three_ne_zero] at hb3
            exact pow_ne_zero 3 z₀.ne_zero hb3.symm
          exact ⟨Units.mk0 b hb0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Units.ext (by simpa [Units.val_pow_eq_pow_val] using hb3)⟩, Units.val_mk0 hb0⟩
      rw [hcard, ncard_cube_fiber z₀.ne_zero]
    · have hnc : ¬ ∃ b : K, b ^ 3 = (w : K) := by
        rintro ⟨b, hb⟩
        have hb0 : b ≠ 0 := by
          intro h0
          rw [h0, zero_pow three_ne_zero] at hb
          exact w.ne_zero hb.symm
        exact hcube ⟨Units.mk0 b hb0, Units.ext (by simpa [Units.val_pow_eq_pow_val] using hb)⟩
      have hSw : S (w : K) = 0 := walsh_eq_zero_of_not_exists_cube hψ hS w.ne_zero hnc
      have hfw : f w = 0 := by simp [f, hSw]
      rw [hfw, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, ← Finset.mul_sum]
  dsimp only [f]
  rw [← Finset.mul_sum]
  ring

end CharTwoClosedForm

end ClosedForm

/-! ### Vanishing mass, Parseval, symmetrisation, and Weil sum evaluation -/

section ParsevalAndWeil

variable {K : Type*} [Field K] [Fintype K]

/-- Vanishing mass (`Finset` form): when `ψ` is primitive and `m * D ≡ 1 [MOD #K - 1]` with
`1 ≤ m` and `1 ≤ D`, `∑ t : K, twistedPhi ψ D t = 0`. -/
theorem sum_twistedPhi_eq_zero {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) :
    ∑ t : K, twistedPhi ψ D t = 0 := by
  simp_rw [twistedPhi_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  exact sum_addChar_mul_pow_eq_zero hm hD hmD hψ
    (ne_zero_of_mem_mu3Set ((Set.Finite.mem_toFinset _).mp hu))

/-- Vanishing mass (`finsum` form): when `ψ` is primitive and `m * D ≡ 1 [MOD #K - 1]` with
`1 ≤ m` and `1 ≤ D`, `∑ᶠ t : K, twistedPhi ψ D t = 0`. -/
theorem finsum_twistedPhi_eq_zero {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) :
    ∑ᶠ t : K, twistedPhi ψ D t = 0 := by
  rw [finsum_eq_sum_of_fintype, sum_twistedPhi_eq_zero hm hD hmD hψ]

/-- Vanishing at zero: `twistedPhiHat ψ D 0 = 0` when `ψ` is primitive and
`m * D ≡ 1 [MOD #K - 1]` with `1 ≤ m` and `1 ≤ D`. -/
theorem twistedPhiHat_zero {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) :
    twistedPhiHat ψ D 0 = 0 := by
  rw [twistedPhiHat_eq_sum]
  simp [sum_twistedPhi_eq_zero hm hD hmD hψ]

/-- Symmetrisation (`Finset` form): under `1 ≤ m`, `1 ≤ D`, and `m * D ≡ 1 [MOD #K - 1]`,
`∑ x : K, ∑ y : K, Φ(x) * Φ(y) * Φ(A * x + B * y)` equals
`#(mu3Set K) * ∑ u ∈ M, ∑ v ∈ M, twistedWeilSum ψ D u v A B`. -/
theorem sum_twistedPhi_mul_three_eq_weilSum {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) (ψ : AddChar K ℂ) (A B : K) :
    ∑ x : K, ∑ y : K, twistedPhi ψ D x * twistedPhi ψ D y * twistedPhi ψ D (A * x + B * y) =
      ((mu3Set K).ncard : ℂ) *
        ∑ u ∈ (Set.toFinite (mu3Set K)).toFinset,
          ∑ v ∈ (Set.toFinite (mu3Set K)).toFinset, twistedWeilSum ψ D u v A B := by
  let M : Finset K := (Set.toFinite (mu3Set K)).toFinset
  let V : K → K → K → ℂ := fun a b g ↦
    ∑ p : K × K, ψ (a * p.1 ^ D + g * (A * p.1 + B * p.2) ^ D + b * p.2 ^ D)
  have hexp :
      ∑ x : K, ∑ y : K, twistedPhi ψ D x * twistedPhi ψ D y * twistedPhi ψ D (A * x + B * y) =
        ∑ b ∈ M, ∑ a ∈ M, ∑ g ∈ M, V a b g := by
    have hprod : ∑ x : K, ∑ y : K,
        twistedPhi ψ D x * twistedPhi ψ D y * twistedPhi ψ D (A * x + B * y) =
        ∑ p : K × K,
          twistedPhi ψ D p.1 * twistedPhi ψ D p.2 * twistedPhi ψ D (A * p.1 + B * p.2) :=
      (Fintype.sum_prod_type fun p : K × K ↦
        twistedPhi ψ D p.1 * twistedPhi ψ D p.2 * twistedPhi ψ D (A * p.1 + B * p.2)).symm
    rw [hprod]
    have hpt (p : K × K) :
        twistedPhi ψ D p.1 * twistedPhi ψ D p.2 * twistedPhi ψ D (A * p.1 + B * p.2) =
          ∑ b ∈ M, ∑ a ∈ M, ∑ g ∈ M,
            ψ (a * p.1 ^ D + g * (A * p.1 + B * p.2) ^ D + b * p.2 ^ D) := by
      rw [twistedPhi_eq_sum ψ D p.1, twistedPhi_eq_sum ψ D p.2,
        twistedPhi_eq_sum ψ D (A * p.1 + B * p.2),
        mul_comm (∑ a ∈ M, ψ (a * p.1 ^ D)) (∑ b ∈ M, ψ (b * p.2 ^ D)),
        mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact Finset.sum_comm
  rw [hexp]
  have hslice (b : K) (hb : b ∈ M) :
      ∑ a ∈ M, ∑ g ∈ M, V a b g = ∑ u ∈ M, ∑ v ∈ M, twistedWeilSum ψ D u v A B := by
    have hb3 : b ∈ mu3Set K := (Set.Finite.mem_toFinset _).mp hb
    have hb0 : b ≠ 0 := ne_zero_of_mem_mu3Set hb3
    let τ : K := b⁻¹ ^ m
    have hτ0 : τ ≠ 0 := pow_ne_zero m (inv_ne_zero hb0)
    have hτD : τ ^ D = b⁻¹ := pow_pow_eq_self_right_of_modEq hm hD hmD b⁻¹
    have hV (a g : K) : V a b g = twistedWeilSum ψ D (a * b⁻¹) (g * b⁻¹) A B := by
      dsimp only [V]
      rw [twistedWeilSum_def, finsum_eq_sum_of_fintype]
      have hbijP : Function.Bijective (fun p : K × K ↦ (τ * p.1, τ * p.2)) :=
        (mulLeft_bijective₀ τ hτ0).prodMap (mulLeft_bijective₀ τ hτ0)
      refine (Fintype.sum_bijective _ hbijP _ _ fun p ↦ ?_).symm
      dsimp only
      congr 1
      have hlin : A * (τ * p.1) + B * (τ * p.2) = τ * (A * p.1 + B * p.2) := by ring
      rw [hlin, mul_pow, mul_pow, mul_pow, hτD]
      have hbb : b * (b⁻¹ * p.2 ^ D) = p.2 ^ D := mul_inv_cancel_left₀ hb0 (p.2 ^ D)
      have heq : a * (b⁻¹ * p.1 ^ D) + g * (b⁻¹ * (A * p.1 + B * p.2) ^ D) + b * (b⁻¹ * p.2 ^ D) =
          a * b⁻¹ * p.1 ^ D + g * b⁻¹ * (A * p.1 + B * p.2) ^ D + p.2 ^ D := by
        rw [hbb]
        ring
      exact heq.symm
    simp_rw [hV]
    have hbij := bijOn_mul_inv_mu3Set hb3
    have hsum1 (a : K) :
        ∑ g ∈ M, twistedWeilSum ψ D (a * b⁻¹) (g * b⁻¹) A B =
          ∑ v ∈ M, twistedWeilSum ψ D (a * b⁻¹) v A B := by
      refine Finset.sum_bij (fun g _ ↦ g * b⁻¹) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · exact fun g hg ↦ (Set.Finite.mem_toFinset _).mpr
          (hbij.mapsTo ((Set.Finite.mem_toFinset _).mp hg))
      · exact fun g₁ hg₁ g₂ hg₂ h ↦ hbij.injOn ((Set.Finite.mem_toFinset _).mp hg₁)
          ((Set.Finite.mem_toFinset _).mp hg₂) h
      · intro v hv
        obtain ⟨g, hg, rfl⟩ := hbij.surjOn ((Set.Finite.mem_toFinset _).mp hv)
        exact ⟨g, (Set.Finite.mem_toFinset _).mpr hg, rfl⟩
    simp_rw [hsum1]
    refine Finset.sum_bij (fun a _ ↦ a * b⁻¹) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · exact fun a ha ↦ (Set.Finite.mem_toFinset _).mpr
        (hbij.mapsTo ((Set.Finite.mem_toFinset _).mp ha))
    · exact fun a₁ ha₁ a₂ ha₂ h ↦ hbij.injOn ((Set.Finite.mem_toFinset _).mp ha₁)
        ((Set.Finite.mem_toFinset _).mp ha₂) h
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := hbij.surjOn ((Set.Finite.mem_toFinset _).mp hu)
      exact ⟨a, (Set.Finite.mem_toFinset _).mpr ha, rfl⟩
  rw [Finset.sum_congr rfl hslice, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- Symmetrisation (`finsum` form): under `1 ≤ m`, `1 ≤ D`, and `m * D ≡ 1 [MOD #K - 1]`,
`∑ᶠ p : K × K, twistedPhi ψ D p.1 * twistedPhi ψ D p.2 * twistedPhi ψ D (A * p.1 + B * p.2)`
equals `#(mu3Set K) * ∑ᶠ u ∈ mu3Set K, ∑ᶠ v ∈ mu3Set K, twistedWeilSum ψ D u v A B`. -/
theorem finsum_twistedPhi_mul_three_eq_weilSum {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) (ψ : AddChar K ℂ) (A B : K) :
    ∑ᶠ p : K × K,
        twistedPhi ψ D p.1 * twistedPhi ψ D p.2 * twistedPhi ψ D (A * p.1 + B * p.2) =
      ((mu3Set K).ncard : ℂ) *
        ∑ᶠ u ∈ mu3Set K, ∑ᶠ v ∈ mu3Set K, twistedWeilSum ψ D u v A B := by
  have hfin : (mu3Set K).Finite := Set.toFinite _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    sum_twistedPhi_mul_three_eq_weilSum hm hD hmD ψ A B, finsum_mem_eq_finite_toFinset_sum _ hfin]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ (finsum_mem_eq_finite_toFinset_sum _ hfin).symm

section CharTwoParsevalAndWeil

variable [CharP K 2]

/-- Parseval identity (`Finset` form) for `twistedPhiHat` and `twistedPhi` in characteristic `2`
with primitive `ψ : AddChar K ℂ`. -/
theorem sum_twistedPhiHat_mul_three {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (D : ℕ) (A B : K) :
    ∑ z : K, twistedPhiHat ψ D z * twistedPhiHat ψ D (A * z) * twistedPhiHat ψ D (B * z) =
      (Fintype.card K : ℂ) *
        ∑ x : K, ∑ y : K,
          twistedPhi ψ D x * twistedPhi ψ D y * twistedPhi ψ D (A * x + B * y) := by
  classical
  have hexp (z : K) :
      twistedPhiHat ψ D z * twistedPhiHat ψ D (A * z) * twistedPhiHat ψ D (B * z) =
        ∑ w : K, ∑ x : K, ∑ y : K,
          twistedPhi ψ D w * twistedPhi ψ D x * twistedPhi ψ D y *
            ψ (z * (w + (A * x + B * y))) := by
    rw [twistedPhiHat_eq_sum ψ D z, twistedPhiHat_eq_sum ψ D (A * z),
      twistedPhiHat_eq_sum ψ D (B * z), mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hψmul : ψ (z * w) * ψ (A * z * x) * ψ (B * z * y) =
        ψ (z * (w + (A * x + B * y))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [← hψmul]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext w; arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hw (w : K) :
      ∑ z : K, twistedPhi ψ D w * twistedPhi ψ D x * twistedPhi ψ D y *
          ψ (z * (w + (A * x + B * y))) =
        if w = A * x + B * y then
          (Fintype.card K : ℂ) * (twistedPhi ψ D x * twistedPhi ψ D y * twistedPhi ψ D w)
        else 0 := by
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ hψ]
    have hzero : w + (A * x + B * y) = 0 ↔ w = A * x + B * y := by
      rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
    by_cases h : w = A * x + B * y
    · rw [ite_eq_left (hzero.mpr h), ite_eq_left h]; ring
    · rw [ite_eq_right (mt hzero.mp h), ite_eq_right h, Nat.cast_zero, mul_zero]
  simp_rw [hw]
  simp

/-- Parseval identity (`finsum` form) for `twistedPhiHat` and `twistedPhi` in characteristic `2`
with primitive `ψ : AddChar K ℂ`. -/
theorem finsum_twistedPhiHat_mul_three {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (D : ℕ) (A B : K) :
    ∑ᶠ z : K, twistedPhiHat ψ D z * twistedPhiHat ψ D (A * z) * twistedPhiHat ψ D (B * z) =
      (Fintype.card K : ℂ) *
        ∑ᶠ p : K × K,
          twistedPhi ψ D p.1 * twistedPhi ψ D p.2 * twistedPhi ψ D (A * p.1 + B * p.2) := by
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    sum_twistedPhiHat_mul_three hψ D A B]

/-- Weil sum evaluation: for `u, v ∈ mu3Set K` and `A ^ 3 ≠ 1` in characteristic `2` with
primitive `ψ` and `m * D ≡ 1 [MOD #K - 1]` (`1 ≤ m`, `1 ≤ D`),
`twistedWeilSum ψ D u v A B = #K * (twistedRootCount D u v A B - 1)`. -/
theorem twistedWeilSum_eq_card_mul_twistedRootCount_sub_one {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive)
    {u v A : K} (hu : u ∈ mu3Set K) (hv : v ∈ mu3Set K) (hA1 : A ^ 3 ≠ 1) (B : K) :
    twistedWeilSum ψ D u v A B =
      (Fintype.card K : ℂ) * ((twistedRootCount D u v A B : ℂ) - 1) := by
  classical
  have huvA : u + v * A ^ D ≠ 0 := by
    intro h0
    have heq : u = v * A ^ D := by rwa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h0
    have hcube : u ^ 3 = (v * A ^ D) ^ 3 := congrArg (· ^ 3) heq
    rw [mem_mu3Set_iff.mp hu, mul_pow, mem_mu3Set_iff.mp hv, one_mul, ← pow_mul, mul_comm D 3,
      pow_mul] at hcube
    have hm1 := congrArg (· ^ m) hcube.symm
    rw [pow_pow_eq_self_left_of_modEq hm hD hmD, one_pow] at hm1
    exact hA1 hm1
  rw [twistedWeilSum_eq_sum, Finset.sum_comm,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K))]
  have hy0 : ∑ x : K, ψ (u * x ^ D + v * (A * x + B * 0) ^ D + (0 : K) ^ D) = 0 := by
    have hsimp (x : K) :
        u * x ^ D + v * (A * x + B * 0) ^ D + (0 : K) ^ D = (u + v * A ^ D) * x ^ D := by
      rw [mul_zero, add_zero, zero_pow (by omega), add_zero, mul_pow]
      ring
    simp_rw [hsimp]
    exact sum_addChar_mul_pow_eq_zero hm hD hmD hψ huvA
  rw [hy0, zero_add]
  have hyne (y : K) (hy : y ∈ Finset.univ.erase (0 : K)) :
      ∑ x : K, ψ (u * x ^ D + v * (A * x + B * y) ^ D + y ^ D) =
        ∑ t : K, ψ ((u * t ^ D + v * (A * t + B) ^ D + 1) * y ^ D) := by
    have hy0' : y ≠ 0 := (Finset.mem_erase.mp hy).1
    refine (Fintype.sum_bijective (fun t : K ↦ t * y) (mulRight_bijective₀ y hy0') _ _
      fun t ↦ ?_).symm
    congr 1
    have hlin : A * (t * y) + B * y = (A * t + B) * y := by ring
    rw [hlin, mul_pow, mul_pow]
    ring
  rw [Finset.sum_congr rfl hyne, Finset.sum_comm]
  have ht (t : K) :
      ∑ y ∈ Finset.univ.erase (0 : K), ψ ((u * t ^ D + v * (A * t + B) ^ D + 1) * y ^ D) =
        (if u * t ^ D + v * (A * t + B) ^ D = 1 then (Fintype.card K : ℂ) else 0) - 1 := by
    set C := u * t ^ D + v * (A * t + B) ^ D + 1
    have hfull := sum_addChar_mul_pow_eq_ite hm hD hmD hψ C
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)),
      zero_pow (by omega), mul_zero, AddChar.map_zero_eq_one] at hfull
    have hC0 : C = 0 ↔ u * t ^ D + v * (A * t + B) ^ D = 1 := by
      dsimp only [C]
      rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
    rw [eq_sub_of_add_eq' hfull]
    by_cases h : u * t ^ D + v * (A * t + B) ^ D = 1
    · rw [ite_eq_left (hC0.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hC0.mp h), ite_eq_right h]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one]
  have hcast :
      (∑ t : K, if u * t ^ D + v * (A * t + B) ^ D = 1 then (Fintype.card K : ℂ) else 0) =
        (Fintype.card K : ℂ) * (twistedRootCount D u v A B : ℂ) := by
    rw [twistedRootCount_eq_card_filter, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> [rw [Nat.cast_one, mul_one]; rw [Nat.cast_zero, mul_zero]]
  rw [hcast]
  ring

/-! ### Phase-to-root-count theorem and corollaries -/

/-- Phase-to-root-count identity (`(A ^ 3, B ^ 3)` form): if `ψ` is primitive,
`m * D ≡ 1 [MOD #K - 1]` with `1 ≤ m` and `1 ≤ D`, `S` satisfies the all-character Walsh formula,
`A ≠ 0`, `A ^ 3 + B ^ 3 = 1`, and `A ^ 3 ≠ 1`, then
`phaseTripleSum S (A ^ 3) (B ^ 3) = (#K ^ 2 / 8) * (∑ u, v ∈ mu3Set K, R_{u,v}(A, B) - c ^ 2)`. -/
theorem phaseTripleSum_cube_eq_twistedRootCount {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {m D : ℕ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {S : K → ℂ}
    (hS : ∀ a : K, a ≠ 0 →
      2 * S a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a)
    {A B : K} (hA : A ≠ 0) (hAB : A ^ 3 + B ^ 3 = 1) (hA1 : A ^ 3 ≠ 1) :
    phaseTripleSum S (A ^ 3) (B ^ 3) =
      ((Fintype.card K : ℂ) ^ 2 / 8) *
        ((∑ᶠ u ∈ mu3Set K, ∑ᶠ v ∈ mu3Set K, (twistedRootCount D u v A B : ℂ)) -
          ((mu3Set K).ncard : ℂ) ^ 2) := by
  classical
  have hB : B ≠ 0 := by
    intro h0
    rw [h0, zero_pow three_ne_zero, add_zero] at hAB
    exact hA1 hAB
  have h8Z := eight_mul_phaseTripleSum_mul_ncard_mu3Set hψ hm hD hmD hS hA hB
  have hfull :
      (∑ᶠ z : Kˣ, twistedPhiHat ψ D (z : K) * twistedPhiHat ψ D (A * (z : K)) *
          twistedPhiHat ψ D (B * (z : K))) =
        ∑ z : K, twistedPhiHat ψ D z * twistedPhiHat ψ D (A * z) * twistedPhiHat ψ D (B * z) := by
    rw [finsum_eq_sum_of_fintype,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)),
      twistedPhiHat_zero hm hD hmD hψ, zero_mul, zero_mul, zero_add]
    exact (Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun w _ ↦ ⟨(w : K), Finset.mem_erase.mpr ⟨Units.ne_zero w, Finset.mem_univ _⟩,
        Units.ext rfl⟩) (fun _ _ ↦ rfl)).symm
  rw [hfull, sum_twistedPhiHat_mul_three hψ D A B,
    sum_twistedPhi_mul_three_eq_weilSum hm hD hmD ψ A B] at h8Z
  let M : Finset K := (Set.toFinite (mu3Set K)).toFinset
  have hweil :
      ∑ u ∈ M, ∑ v ∈ M, twistedWeilSum ψ D u v A B =
        (Fintype.card K : ℂ) *
          ((∑ᶠ u ∈ mu3Set K, ∑ᶠ v ∈ mu3Set K, (twistedRootCount D u v A B : ℂ)) -
            ((mu3Set K).ncard : ℂ) ^ 2) := by
    have hrow (u : K) (hu : u ∈ M) :
        ∑ v ∈ M, twistedWeilSum ψ D u v A B =
          (Fintype.card K : ℂ) * ((∑ v ∈ M, (twistedRootCount D u v A B : ℂ)) - (M.card : ℂ)) := by
      have hu3 : u ∈ mu3Set K := (Set.Finite.mem_toFinset _).mp hu
      have hv (v : K) (hvM : v ∈ M) :
          twistedWeilSum ψ D u v A B =
            (Fintype.card K : ℂ) * ((twistedRootCount D u v A B : ℂ) - 1) :=
        twistedWeilSum_eq_card_mul_twistedRootCount_sub_one hm hD hmD hψ hu3
          ((Set.Finite.mem_toFinset _).mp hvM) hA1 B
      rw [Finset.sum_congr rfl hv, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_one]
    rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← sq]
    have hMcard : (M.card : ℂ) = ((mu3Set K).ncard : ℂ) := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    have hfin : (mu3Set K).Finite := Set.toFinite _
    have hdouble :
        (∑ᶠ u ∈ mu3Set K, ∑ᶠ v ∈ mu3Set K, (twistedRootCount D u v A B : ℂ)) =
          ∑ u ∈ M, ∑ v ∈ M, (twistedRootCount D u v A B : ℂ) := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.sum_congr rfl fun u _ ↦ finsum_mem_eq_finite_toFinset_sum _ hfin
    rw [hdouble, hMcard]
  change _ = (Fintype.card K : ℂ) * (((mu3Set K).ncard : ℂ) * ∑ u ∈ M, ∑ v ∈ M, _) at h8Z
  rw [hweil] at h8Z
  have hcne : ((mu3Set K).ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ncard_mu3Set_ne_zero
  apply mul_right_cancel₀ hcne
  apply mul_left_cancel₀ (by norm_num : (8 : ℂ) ≠ 0)
  linear_combination h8Z

/-- Phase-to-root-count identity (`(A ^ 3, 1 + A ^ 3)` slope form): under the hypotheses of
`phaseTripleSum_cube_eq_twistedRootCount`, `1 + A ^ 3 = B ^ 3` in characteristic `2`, so
`phaseTripleSum S (A ^ 3) (1 + A ^ 3)` equals
`(#K ^ 2 / 8) * (∑ u, v ∈ mu3Set K, R_{u,v}(A, B) - c ^ 2)`. -/
theorem phaseTripleSum_cube_one_add_eq_twistedRootCount {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive)
    {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D) (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {S : K → ℂ}
    (hS : ∀ a : K, a ≠ 0 →
      2 * S a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a)
    {A B : K} (hA : A ≠ 0) (hAB : A ^ 3 + B ^ 3 = 1) (hA1 : A ^ 3 ≠ 1) :
    phaseTripleSum S (A ^ 3) (1 + A ^ 3) =
      ((Fintype.card K : ℂ) ^ 2 / 8) *
        ((∑ᶠ u ∈ mu3Set K, ∑ᶠ v ∈ mu3Set K, (twistedRootCount D u v A B : ℂ)) -
          ((mu3Set K).ncard : ℂ) ^ 2) := by
  have hB3 : 1 + A ^ 3 = B ^ 3 := by
    calc 1 + A ^ 3 = (A ^ 3 + B ^ 3) + A ^ 3 := by rw [hAB]
      _ = (A ^ 3 + A ^ 3) + B ^ 3 := by ring
      _ = B ^ 3 := by rw [CharTwo.add_self_eq_zero, zero_add]
  rw [hB3]
  exact phaseTripleSum_cube_eq_twistedRootCount hψ hm hD hmD hS hA hAB hA1

/-- Cube-support collapse: if `S` satisfies the all-character Walsh formula and either `ρ` or
`1 + ρ` is not a cube in `K`, then `phaseTripleSum S ρ (1 + ρ) = 0`. -/
theorem phaseTripleSum_eq_zero_of_not_exists_cube {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {m : ℕ}
    {S : K → ℂ}
    (hS : ∀ a : K, a ≠ 0 →
      2 * S a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a)
    {ρ : K} (hnc : (¬ ∃ A : K, A ^ 3 = ρ) ∨ (¬ ∃ B : K, B ^ 3 = 1 + ρ)) :
    phaseTripleSum S ρ (1 + ρ) = 0 := by
  classical
  rw [phaseTripleSum_eq_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hprod_zero {σ : K} (hσ : ¬ ∃ C : K, C ^ 3 = σ) : S (u : K) * S (σ * (u : K)) = 0 := by
    have hσ0 : σ ≠ 0 := fun h0 ↦ hσ ⟨0, by rw [h0, zero_pow three_ne_zero]⟩
    by_cases hu_cube : ∃ b : K, b ^ 3 = (u : K)
    · obtain ⟨b, hb⟩ := hu_cube
      have hb0 : b ≠ 0 := by
        intro h0
        rw [h0, zero_pow three_ne_zero] at hb
        exact u.ne_zero hb.symm
      have hnc_mul : ¬ ∃ c : K, c ^ 3 = σ * (u : K) := by
        rintro ⟨c, hc⟩
        refine hσ ⟨c * b⁻¹, ?_⟩
        rw [mul_pow, inv_pow, hc, ← hb, mul_inv_cancel_right₀ (pow_ne_zero 3 hb0)]
      rw [walsh_eq_zero_of_not_exists_cube hψ hS (mul_ne_zero hσ0 u.ne_zero) hnc_mul, mul_zero]
    · rw [walsh_eq_zero_of_not_exists_cube hψ hS u.ne_zero hu_cube, zero_mul]
  rcases hnc with hρ | h1ρ
  · rw [hprod_zero hρ, zero_mul]
  · rw [show S (u : K) * S (ρ * (u : K)) * S ((1 + ρ) * (u : K)) =
        (S (u : K) * S ((1 + ρ) * (u : K))) * S (ρ * (u : K)) by ring,
      hprod_zero h1ρ, zero_mul]

/-- Root existence yields `1 ≤ twistedRootCount D u v A B` for all `u, v ∈ mu3Set K` whenever
`A ≠ 0`, `A ^ 3 ≠ 1`, `A ^ 3 + B ^ 3 = 1`, `m * D ≡ 1 [MOD #K - 1]` (`1 ≤ m`, `1 ≤ D`), and
`RootEqSolvable m K` holds. -/
theorem one_le_twistedRootCount_of_rootEqSolvable {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) (hsolv : RootEqSolvable m K)
    {A B : K} (hA : A ≠ 0) (hA1 : A ^ 3 ≠ 1) (hAB : A ^ 3 + B ^ 3 = 1)
    {u v : K} (hu : u ∈ mu3Set K) (hv : v ∈ mu3Set K) :
    1 ≤ twistedRootCount D u v A B := by
  have hB : B ≠ 0 := by
    intro h0
    rw [h0, zero_pow three_ne_zero, add_zero] at hAB
    exact hA1 hAB
  have hu0 : u ≠ 0 := ne_zero_of_mem_mu3Set hu
  have hv0 : v ≠ 0 := ne_zero_of_mem_mu3Set hv
  set a := u ^ m
  set b := v ^ m
  have ha0 : a ≠ 0 := pow_ne_zero m hu0
  have hb0 : b ≠ 0 := pow_ne_zero m hv0
  have ha3 : a ^ 3 = 1 := by
    dsimp only [a]; rw [← pow_mul, mul_comm m 3, pow_mul, mem_mu3Set_iff.mp hu, one_pow]
  have hb3 : b ^ 3 = 1 := by
    dsimp only [b]; rw [← pow_mul, mul_comm m 3, pow_mul, mem_mu3Set_iff.mp hv, one_pow]
  set p := b * A / a
  set q := b * B
  have hp0 : p ≠ 0 := div_ne_zero (mul_ne_zero hb0 hA) ha0
  have hq0 : q ≠ 0 := mul_ne_zero hb0 hB
  have hpq3 : p ^ 3 + q ^ 3 = 1 := by
    dsimp only [p, q]
    rw [div_pow, mul_pow, mul_pow, ha3, hb3, div_one, one_mul, one_mul, hAB]
  obtain ⟨w, z, hwz, heq⟩ := rootEqSolvable_iff.mp hsolv p q hp0 hq0 hpq3
  have hwm : w ^ m = p * z ^ m + q := by
    calc w ^ m = (w ^ m + p * z ^ m) + p * z ^ m := by
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = p * z ^ m + q := by rw [heq, add_comm]
  set t := z ^ m / a
  have htD : u * t ^ D = z := by
    have htm : t = (z / u) ^ m := by dsimp only [t, a]; rw [div_pow]
    rw [htm, pow_pow_eq_self_right_of_modEq hm hD hmD, mul_div_cancel₀ z hu0]
  have hAtB : v * (A * t + B) ^ D = w := by
    have hlin : A * t + B = (w / v) ^ m := by
      rw [div_pow, show v ^ m = b from rfl, hwm]
      dsimp only [t, p, q]
      field_simp
    rw [hlin, pow_pow_eq_self_right_of_modEq hm hD hmD, mul_div_cancel₀ w hv0]
  have hmem : t ∈ {x : K | u * x ^ D + v * (A * x + B) ^ D = 1} := by
    rw [Set.mem_ofPred_eq, htD, hAtB, add_comm, hwz]
  rw [twistedRootCount_def]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨t, hmem⟩

private lemma phaseTripleSum_cube_one_add_eq_ofReal {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive)
    {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D) (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {S : K → ℂ}
    (hS : ∀ a : K, a ≠ 0 →
      2 * S a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a)
    {A B : K} (hA : A ≠ 0) (hAB : A ^ 3 + B ^ 3 = 1) (hA1 : A ^ 3 ≠ 1) :
    phaseTripleSum S (A ^ 3) (1 + A ^ 3) =
      ((((Fintype.card K : ℝ) ^ 2 / 8) *
        ((∑ u ∈ (Set.toFinite (mu3Set K)).toFinset,
            ∑ v ∈ (Set.toFinite (mu3Set K)).toFinset, (twistedRootCount D u v A B : ℝ)) -
          ((mu3Set K).ncard : ℝ) ^ 2) : ℝ) : ℂ) := by
  have hfin : (mu3Set K).Finite := Set.toFinite _
  rw [phaseTripleSum_cube_one_add_eq_twistedRootCount hψ hm hD hmD hS hA hAB hA1,
    finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hinner (u : K) :
      (∑ᶠ v ∈ mu3Set K, (twistedRootCount D u v A B : ℂ)) =
        ∑ v ∈ hfin.toFinset, (twistedRootCount D u v A B : ℂ) :=
    finsum_mem_eq_finite_toFinset_sum _ hfin
  simp_rw [hinner]
  push_cast
  rfl

/-- Real-valuedness at admissible cube slopes: under the all-character Walsh formula,
`(phaseTripleSum S (A ^ 3) (1 + A ^ 3)).im = 0` when `A ≠ 0`, `A ^ 3 + B ^ 3 = 1`, and
`A ^ 3 ≠ 1`. -/
theorem phaseTripleSum_cube_one_add_im_eq_zero {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {m D : ℕ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {S : K → ℂ}
    (hS : ∀ a : K, a ≠ 0 →
      2 * S a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a)
    {A B : K} (hA : A ≠ 0) (hAB : A ^ 3 + B ^ 3 = 1) (hA1 : A ^ 3 ≠ 1) :
    (phaseTripleSum S (A ^ 3) (1 + A ^ 3)).im = 0 := by
  rw [phaseTripleSum_cube_one_add_eq_ofReal hψ hm hD hmD hS hA hAB hA1, Complex.ofReal_im]

/-- Positivity from `RootEqSolvable m K`: under the all-character Walsh formula and
`RootEqSolvable m K`, `0 ≤ (phaseTripleSum S (A ^ 3) (1 + A ^ 3)).re` for every admissible cube
slope `A ^ 3` with `A ≠ 0`, `A ^ 3 + B ^ 3 = 1`, and `A ^ 3 ≠ 1`. -/
theorem phaseTripleSum_cube_one_add_re_nonneg_of_rootEqSolvable {ψ : AddChar K ℂ}
    (hψ : ψ.IsPrimitive) {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {S : K → ℂ}
    (hS : ∀ a : K, a ≠ 0 →
      2 * S a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a)
    (hsolv : RootEqSolvable m K) {A B : K} (hA : A ≠ 0) (hAB : A ^ 3 + B ^ 3 = 1)
    (hA1 : A ^ 3 ≠ 1) :
    0 ≤ (phaseTripleSum S (A ^ 3) (1 + A ^ 3)).re := by
  have hfin : (mu3Set K).Finite := Set.toFinite _
  let M : Finset K := hfin.toFinset
  rw [phaseTripleSum_cube_one_add_eq_ofReal hψ hm hD hmD hS hA hAB hA1, Complex.ofReal_re]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  have hle : M.card * M.card ≤ ∑ u ∈ M, ∑ v ∈ M, twistedRootCount D u v A B := by
    have hrow (u : K) (hu : u ∈ M) :
        M.card ≤ ∑ v ∈ M, twistedRootCount D u v A B := by
      have hu3 : u ∈ mu3Set K := (Set.Finite.mem_toFinset _).mp hu
      calc M.card = ∑ _ ∈ M, 1 := by simp
        _ ≤ ∑ v ∈ M, twistedRootCount D u v A B :=
          Finset.sum_le_sum fun v hv ↦ one_le_twistedRootCount_of_rootEqSolvable hm hD hmD hsolv
            hA hA1 hAB hu3 ((Set.Finite.mem_toFinset _).mp hv)
    calc M.card * M.card = ∑ _ ∈ M, M.card := by simp
      _ ≤ ∑ u ∈ M, ∑ v ∈ M, twistedRootCount D u v A B := Finset.sum_le_sum hrow
  have hMcard : (M.card : ℝ) = ((mu3Set K).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [← hMcard, sq]
  exact_mod_cast hle

/-- Combined real-valuedness and nonnegativity of `phaseTripleSum S (A ^ 3) (1 + A ^ 3)` under
the all-character Walsh formula and `RootEqSolvable m K`. -/
theorem phaseTripleSum_cube_one_add_im_eq_zero_and_re_nonneg_of_rootEqSolvable
    {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    (hmD : m * D ≡ 1 [MOD Fintype.card K - 1]) {S : K → ℂ}
    (hS : ∀ a : K, a ≠ 0 →
      2 * S a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a)
    (hsolv : RootEqSolvable m K) {A B : K} (hA : A ≠ 0) (hAB : A ^ 3 + B ^ 3 = 1)
    (hA1 : A ^ 3 ≠ 1) :
    (phaseTripleSum S (A ^ 3) (1 + A ^ 3)).im = 0 ∧
      0 ≤ (phaseTripleSum S (A ^ 3) (1 + A ^ 3)).re :=
  ⟨phaseTripleSum_cube_one_add_im_eq_zero hψ hm hD hmD hS hA hAB hA1,
    phaseTripleSum_cube_one_add_re_nonneg_of_rootEqSolvable hψ hm hD hmD hS hsolv hA hAB hA1⟩

end CharTwoParsevalAndWeil

/-- Existence of a positive modular inverse `D ≥ 1` with `m * D ≡ 1 [MOD Fintype.card K - 1]`
whenever `Nat.Coprime m (Fintype.card K - 1)`. -/
theorem exists_pos_mod_inv_of_coprime {m : ℕ} (hcop : Nat.Coprime m (Fintype.card K - 1)) :
    ∃ D : ℕ, 1 ≤ D ∧ m * D ≡ 1 [MOD Fintype.card K - 1] := by
  set N := Fintype.card K - 1
  have hN : 1 ≤ N := by
    have := Fintype.one_lt_card (α := K)
    omega
  have : NeZero N := ⟨by omega⟩
  refine ⟨(m : ZMod N)⁻¹.val + N, by omega, ?_⟩
  have hval := congrArg ZMod.val (ZMod.mul_inv_of_unit (m : ZMod N)
    ((ZMod.isUnit_iff_coprime m N).mpr hcop))
  rw [ZMod.val_mul] at hval
  rw [Nat.ModEq]
  calc (m * ((m : ZMod N)⁻¹.val + N)) % N
      = (m * (m : ZMod N)⁻¹.val) % N := by rw [mul_add, Nat.add_mul_mod_self_right]
    _ = ((m : ZMod N).val * (m : ZMod N)⁻¹.val) % N := by rw [ZMod.val_natCast, Nat.mod_mul_mod]
    _ = 1 % N := hval.trans (by simpa using ZMod.val_natCast (n := N) 1)

end ParsevalAndWeil

end Papers.arxiv_2610_07905
