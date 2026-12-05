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

public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum

/-!
# Foundational Objects, Parameter Reduction, and Counting Identities for Kasami Monomials

This module formalizes the statement-level objects, characteristic-two trace character properties,
parameter reduction and Frobenius transport, half-size Walsh and slope-average identities,
parameter and coefficient normalization, and the average-forcing lemma from Sections 1--5, 7, and 9
of Gábor P. Nagy, Douglas S. McNeil, and Attila Vajda, *Carlet's cyclic-additive conjecture for the
Kasami monomials* (`arXiv:2610.07905`).

## Main declarations

- Trace character (`FiniteField.traceAddChar 2 K`): `traceAddChar_two_sq_eq_one`,
  `traceAddChar_two_eq_one_or_neg_one`, `traceAddChar_two_eq_one_iff_trace_eq_zero`,
  `traceAddChar_two_eq_neg_one_iff_trace_eq_one`, `traceAddChar_two_im_eq_zero`,
  `traceAddChar_two_conj`, `traceAddChar_two_pow_two_pow`.
- Difference sets, Kasami objects, slopes, Walsh sums, and root solvability:
  `coeffPairCount`, `IsSingerCyclicDiffSet`, `coeffTripleCount`,
  `IsSingerCyclicAdditiveDiffSet`, `kasamiExp`, `two_pow_le_four_pow`, `one_le_kasamiExp`,
  `kasamiExp_pos`, `natCast_kasamiExp_int`, `kasamiDeriv`, `kasamiDerivSet`,
  `kasamiTripleCount`, `slopeCount`, `IsAdmissibleSlope`, `admissibleSlopeSet`,
  `ncard_admissibleSlopeSet`, `walshCoeff`, `phaseTripleSum`, `walshPhaseTripleSum`,
  `RootEqSolvable`.
- Reductions, counting identities, normalization, and forcing:
  `coeffTripleCount_eq_slopeCount`, `kasamiTripleCount_eq_slopeCount`, `isAdmissibleSlope_div`,
  `coeffTripleCount_eq_of_forall_isAdmissibleSlope`, `card_sq_div_eight_eq_two_pow`,
  `card_sq_div_eight_eq_two_pow_complex`, `kasamiExp_modEq_mod`,
  `pow_eq_pow_of_modEq_card_sub_one`, `kasamiDeriv_eq_mod`, `kasamiDerivSet_eq_mod`,
  `kasamiTripleCount_eq_mod`, `two_le_of_card_eq_two_pow_of_ne`,
  `one_le_mod_and_lt_and_coprime`, `kasamiDeriv_eq_kasamiDeriv_sub_pow`,
  `kasamiDerivSet_eq_image_pow`, `ncard_kasamiDerivSet_eq_sub`,
  `slopeCount_eq_card_sq_div_eight_add_walshPhaseTripleSum`,
  `slopeCount_eq_card_sq_div_eight_add_re_walshPhaseTripleSum`,
  `walshPhaseTripleSum_traceAddChar_im_eq_zero`, `admissibleSlope_sum_slopeCount`,
  `admissibleSlope_average_slopeCount`, `exists_normalized_kasami_param`,
  `exists_normalized_kasami_param_Ioo`, `exists_kasamiTripleCount_eq_sub`,
  `eq_and_eq_zero_of_average_eq`.

## Source correspondence

`conjecture-proof-v3.tex` (`arXiv:2610.07905`) under standard Lean
axioms:
- Section 1.1 (`\eqref{eq:carlet}`): `coeffPairCount`, `IsSingerCyclicDiffSet`,
  `coeffTripleCount`, `IsSingerCyclicAdditiveDiffSet`.
- Section 2 (`\label{sec:defs}`, `\eqref{eq:mainterm}`, `\eqref{eq:zeroinDelta}`):
  `traceAddChar_two_sq_eq_one`, `traceAddChar_two_eq_one_or_neg_one`,
  `traceAddChar_two_eq_one_iff_trace_eq_zero`, `traceAddChar_two_eq_neg_one_iff_trace_eq_one`,
  `traceAddChar_two_im_eq_zero`, `traceAddChar_two_conj`, `traceAddChar_two_pow_two_pow`,
  `kasamiExp`, `two_pow_le_four_pow`, `one_le_kasamiExp`, `kasamiExp_pos`,
  `natCast_kasamiExp_int`, `kasamiDeriv`, `kasamiDeriv_zero`, `kasamiDeriv_one`,
  `kasamiDeriv_add_one`, `kasamiDerivSet`, `kasamiDeriv_mem_kasamiDerivSet`,
  `zero_mem_kasamiDerivSet`, `kasamiTripleCount`, `slopeCount`, `IsAdmissibleSlope`,
  `admissibleSlopeSet`, `ncard_admissibleSlopeSet`, `walshCoeff`, `walshCoeff_zero`,
  `walshCoeff_im_eq_zero`, `phaseTripleSum`, `phaseTripleSum_eq_sum`, `walshPhaseTripleSum`,
  `coeffTripleCount_eq_slopeCount`, `kasamiTripleCount_eq_slopeCount`, `isAdmissibleSlope_div`,
  `coeffTripleCount_eq_of_forall_isAdmissibleSlope`, `card_sq_div_eight_eq_two_pow`,
  `card_sq_div_eight_eq_two_pow_complex`.
- Section 3: `kasamiExp_modEq_mod`, `pow_eq_pow_of_modEq_card_sub_one`,
  `kasamiDeriv_eq_mod`, `kasamiDerivSet_eq_mod`, `kasamiTripleCount_eq_mod`,
  `two_le_of_card_eq_two_pow_of_ne`, `one_le_mod_and_lt_and_coprime`,
  `kasamiDeriv_eq_kasamiDeriv_sub_pow`, `kasamiDerivSet_eq_image_pow`,
  `ncard_kasamiDerivSet_eq_sub`.
- Section 4:
  `slopeCount_eq_card_sq_div_eight_add_walshPhaseTripleSum`,
  `slopeCount_eq_card_sq_div_eight_add_re_walshPhaseTripleSum`,
  `walshPhaseTripleSum_traceAddChar_im_eq_zero`, `admissibleSlope_sum_slopeCount`,
  `admissibleSlope_average_slopeCount`.
- Section 5:
  `exists_normalized_kasami_param`, `exists_normalized_kasami_param_Ioo`,
  `exists_kasamiTripleCount_eq_sub`.
- Section 7 (`\eqref{eq:solvable}`): `RootEqSolvable`.
- Section 9: `eq_and_eq_zero_of_average_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07905

open FiniteField

attribute [local instance] ZMod.algebra

/-! ### Characteristic-two trace additive character properties -/

section TraceCharTwo

variable {K : Type*} [Field K] [CharP K 2]

/-- On a field `K` of characteristic `2`, `(FiniteField.traceAddChar 2 K x) ^ 2 = 1`. -/
@[grind =]
theorem traceAddChar_two_sq_eq_one (x : K) : (FiniteField.traceAddChar 2 K x) ^ 2 = 1 := by
  rw [sq, ← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]

/-- On a field `K` of characteristic `2`, `FiniteField.traceAddChar 2 K` takes only `1` and `-1`. -/
theorem traceAddChar_two_eq_one_or_neg_one (x : K) :
    FiniteField.traceAddChar 2 K x = 1 ∨ FiniteField.traceAddChar 2 K x = -1 :=
  sq_eq_one_iff.mp (traceAddChar_two_sq_eq_one x)

/-- `FiniteField.traceAddChar 2 K x = 1` if and only if the `ZMod 2`-trace of `x` vanishes. -/
@[grind =]
theorem traceAddChar_two_eq_one_iff_trace_eq_zero (x : K) :
    FiniteField.traceAddChar 2 K x = 1 ↔ Algebra.trace (ZMod 2) K x = 0 :=
  traceAddChar_eq_one_iff 2 x

/-- `FiniteField.traceAddChar 2 K x = -1` if and only if the `ZMod 2`-trace of `x` equals `1`. -/
@[grind =]
theorem traceAddChar_two_eq_neg_one_iff_trace_eq_one (x : K) :
    FiniteField.traceAddChar 2 K x = -1 ↔ Algebra.trace (ZMod 2) K x = 1 := by
  set t := Algebra.trace (ZMod 2) K x
  have h01 : t = 0 ∨ t = 1 := by
    have hlt : t.val < 2 := ZMod.val_lt t
    have hcast : (t.val : ZMod 2) = t := ZMod.natCast_zmod_val t
    interval_cases t.val <;> simp [← hcast]
  rcases traceAddChar_two_eq_one_or_neg_one x with hψ | hψ
  · have htr : t = 0 := (traceAddChar_two_eq_one_iff_trace_eq_zero x).mp hψ
    rw [hψ, htr]; exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h zero_ne_one⟩
  · have htr_ne : t ≠ 0 := fun htr ↦ by
      have h1 := (traceAddChar_two_eq_one_iff_trace_eq_zero x).mpr htr
      rw [hψ] at h1; norm_num at h1
    simp [hψ, h01.resolve_left htr_ne]

/-- Every value of `FiniteField.traceAddChar 2 K` has zero imaginary part. -/
@[grind =]
theorem traceAddChar_two_im_eq_zero (x : K) : (FiniteField.traceAddChar 2 K x).im = 0 := by
  rcases traceAddChar_two_eq_one_or_neg_one x with h | h <;> simp [h]

/-- Complex conjugation fixes every value of `FiniteField.traceAddChar 2 K`. -/
@[grind =]
theorem traceAddChar_two_conj (x : K) :
    starRingEnd ℂ (FiniteField.traceAddChar 2 K x) = FiniteField.traceAddChar 2 K x := by
  rcases traceAddChar_two_eq_one_or_neg_one x with h | h <;> simp [h]

/-- Iterated Frobenius invariance of `FiniteField.traceAddChar 2 K`. -/
@[grind =]
theorem traceAddChar_two_pow_two_pow (j : ℕ) (x : K) :
    FiniteField.traceAddChar 2 K (x ^ (2 ^ j)) = FiniteField.traceAddChar 2 K x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, traceAddChar_pow_char 2, ih]

end TraceCharTwo

/-! ### Difference sets, Kasami derivatives, slopes, and Walsh phase sums -/

section SemiringDefs

variable {K : Type*} [Semiring K]

/-- Number of pairs `(x, y) ∈ Δ × Δ` satisfying `v₁ * x + v₂ * y = 0`. -/
noncomputable def coeffPairCount (Δ : Set K) (v₁ v₂ : K) : ℕ :=
  {p : K × K | p.1 ∈ Δ ∧ p.2 ∈ Δ ∧ v₁ * p.1 + v₂ * p.2 = 0}.ncard
lemma coeffPairCount_def (Δ : Set K) (v₁ v₂ : K) :
    coeffPairCount Δ v₁ v₂ = {p : K × K | p.1 ∈ Δ ∧ p.2 ∈ Δ ∧ v₁ * p.1 + v₂ * p.2 = 0}.ncard := rfl

/-- Number of triples `(x, y, z) ∈ Δ × Δ × Δ` satisfying `v₁ * x + v₂ * y + (v₁ + v₂) * z = 0`. -/
noncomputable def coeffTripleCount (Δ : Set K) (v₁ v₂ : K) : ℕ :=
  {p : K × K × K |
    p.1 ∈ Δ ∧ p.2.1 ∈ Δ ∧ p.2.2 ∈ Δ ∧ v₁ * p.1 + v₂ * p.2.1 + (v₁ + v₂) * p.2.2 = 0}.ncard
lemma coeffTripleCount_def (Δ : Set K) (v₁ v₂ : K) :
    coeffTripleCount Δ v₁ v₂ =
      {p : K × K × K |
        p.1 ∈ Δ ∧ p.2.1 ∈ Δ ∧ p.2.2 ∈ Δ ∧
          v₁ * p.1 + v₂ * p.2.1 + (v₁ + v₂) * p.2.2 = 0}.ncard := rfl

end SemiringDefs

section SingerDefs

variable {K : Type*} [Field K]

/-- A subset `Δ` of nonzero elements of `K` is a cyclic difference set with Singer-like parameters
at degree `n` if `Δ.ncard = 2 ^ (n - 1)` and `coeffPairCount Δ v₁ v₂ = 2 ^ (n - 2)` for all
distinct nonzero `v₁, v₂ : K`. -/
def IsSingerCyclicDiffSet (n : ℕ) (Δ : Set K) : Prop :=
  Δ ⊆ {x : K | x ≠ 0} ∧ Δ.ncard = 2 ^ (n - 1) ∧
    ∀ v₁ v₂ : K, v₁ ≠ 0 → v₂ ≠ 0 → v₁ ≠ v₂ → coeffPairCount Δ v₁ v₂ = 2 ^ (n - 2)
lemma isSingerCyclicDiffSet_def (n : ℕ) (Δ : Set K) :
    IsSingerCyclicDiffSet n Δ =
      (Δ ⊆ {x : K | x ≠ 0} ∧ Δ.ncard = 2 ^ (n - 1) ∧
        ∀ v₁ v₂ : K, v₁ ≠ 0 → v₂ ≠ 0 → v₁ ≠ v₂ → coeffPairCount Δ v₁ v₂ = 2 ^ (n - 2)) := rfl
@[grind =] lemma isSingerCyclicDiffSet_iff {n : ℕ} {Δ : Set K} :
    IsSingerCyclicDiffSet n Δ ↔
      Δ ⊆ {x : K | x ≠ 0} ∧ Δ.ncard = 2 ^ (n - 1) ∧
        ∀ v₁ v₂ : K, v₁ ≠ 0 → v₂ ≠ 0 → v₁ ≠ v₂ → coeffPairCount Δ v₁ v₂ = 2 ^ (n - 2) := Iff.rfl

/-- A subset `Δ ⊆ K` is a cyclic-additive difference set with Singer-like parameters at degree `n`
if `coeffTripleCount Δ v₁ v₂ = 2 ^ (2 * n - 3)` for all distinct nonzero `v₁, v₂ : K`. -/
def IsSingerCyclicAdditiveDiffSet (n : ℕ) (Δ : Set K) : Prop :=
  ∀ v₁ v₂ : K, v₁ ≠ 0 → v₂ ≠ 0 → v₁ ≠ v₂ → coeffTripleCount Δ v₁ v₂ = 2 ^ (2 * n - 3)
lemma isSingerCyclicAdditiveDiffSet_def (n : ℕ) (Δ : Set K) :
    IsSingerCyclicAdditiveDiffSet n Δ =
      ∀ v₁ v₂ : K, v₁ ≠ 0 → v₂ ≠ 0 → v₁ ≠ v₂ → coeffTripleCount Δ v₁ v₂ = 2 ^ (2 * n - 3) := rfl
@[grind =] lemma isSingerCyclicAdditiveDiffSet_iff {n : ℕ} {Δ : Set K} :
    IsSingerCyclicAdditiveDiffSet n Δ ↔
      ∀ v₁ v₂ : K, v₁ ≠ 0 → v₂ ≠ 0 → v₁ ≠ v₂ →
        coeffTripleCount Δ v₁ v₂ = 2 ^ (2 * n - 3) := Iff.rfl

end SingerDefs

/-- The Kasami exponent `d_k = 4 ^ k - 2 ^ k + 1`. -/
def kasamiExp (k : ℕ) : ℕ := 4 ^ k - 2 ^ k + 1
lemma kasamiExp_def (k : ℕ) : kasamiExp k = 4 ^ k - 2 ^ k + 1 := rfl
@[simp, grind =] lemma kasamiExp_zero : kasamiExp 0 = 1 := rfl

/-- For every `k : ℕ`, `2 ^ k ≤ 4 ^ k`. -/
theorem two_pow_le_four_pow (k : ℕ) : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k

/-- Every Kasami exponent satisfies `1 ≤ kasamiExp k`. -/
theorem one_le_kasamiExp (k : ℕ) : 1 ≤ kasamiExp k := Nat.le_add_left 1 (4 ^ k - 2 ^ k)

/-- Every Kasami exponent is strictly positive. -/
theorem kasamiExp_pos (k : ℕ) : 0 < kasamiExp k := one_le_kasamiExp k

/-- Cast of `kasamiExp k` to `ℤ` without truncated subtraction. -/
theorem natCast_kasamiExp_int (k : ℕ) : (kasamiExp k : ℤ) = (4 : ℤ) ^ k - (2 : ℤ) ^ k + 1 := by
  rw [kasamiExp_def, Nat.cast_add, Nat.cast_sub (two_pow_le_four_pow k)]; simp

/-- Normalized direction-one derivative `δ_k(b) = (b + 1) ^ d_k + b ^ d_k + 1` of `x ↦ x ^ d_k`. -/
def kasamiDeriv {K : Type*} [Semiring K] (k : ℕ) (b : K) : K :=
  (b + 1) ^ kasamiExp k + b ^ kasamiExp k + 1
lemma kasamiDeriv_def {K : Type*} [Semiring K] (k : ℕ) (b : K) :
    kasamiDeriv k b = (b + 1) ^ kasamiExp k + b ^ kasamiExp k + 1 := rfl

/-- The image `Δ_k = Set.range (kasamiDeriv k)` of the normalized Kasami derivative on `K`. -/
def kasamiDerivSet (K : Type*) [Semiring K] (k : ℕ) : Set K := Set.range (kasamiDeriv k : K → K)
lemma kasamiDerivSet_def (K : Type*) [Semiring K] (k : ℕ) :
    kasamiDerivSet K k = Set.range (kasamiDeriv k : K → K) := rfl

section KasamiSemiring

variable {K : Type*} [Semiring K]

@[simp, grind =] lemma mem_kasamiDerivSet_iff {k : ℕ} {y : K} :
    y ∈ kasamiDerivSet K k ↔ ∃ b : K, kasamiDeriv k b = y := Iff.rfl

/-- Every evaluation `kasamiDeriv k b` belongs to `kasamiDerivSet K k`. -/
lemma kasamiDeriv_mem_kasamiDerivSet (k : ℕ) (b : K) : kasamiDeriv k b ∈ kasamiDerivSet K k :=
  ⟨b, rfl⟩

/-- Three-variable linear solution count `N_k(v₁, v₂)` on `kasamiDerivSet K k`. -/
noncomputable def kasamiTripleCount (k : ℕ) (v₁ v₂ : K) : ℕ :=
  coeffTripleCount (kasamiDerivSet K k) v₁ v₂
lemma kasamiTripleCount_def (k : ℕ) (v₁ v₂ : K) :
    kasamiTripleCount k v₁ v₂ = coeffTripleCount (kasamiDerivSet K k) v₁ v₂ := rfl

/-- Slope-form solution count `N(ρ)` for triples in `Δ × Δ × Δ` satisfying
`x + ρ * y + (1 + ρ) * z = 0`. -/
noncomputable def slopeCount (Δ : Set K) (ρ : K) : ℕ :=
  {p : K × K × K |
    p.1 ∈ Δ ∧ p.2.1 ∈ Δ ∧ p.2.2 ∈ Δ ∧ p.1 + ρ * p.2.1 + (1 + ρ) * p.2.2 = 0}.ncard
lemma slopeCount_def (Δ : Set K) (ρ : K) :
    slopeCount Δ ρ =
      {p : K × K × K |
        p.1 ∈ Δ ∧ p.2.1 ∈ Δ ∧ p.2.2 ∈ Δ ∧ p.1 + ρ * p.2.1 + (1 + ρ) * p.2.2 = 0}.ncard := rfl

end KasamiSemiring

section KasamiCharTwo

variable {K : Type*} [Ring K] [CharP K 2]

/-- In characteristic `2`, `kasamiDeriv k 0 = 0`. -/
@[simp, grind =]
theorem kasamiDeriv_zero (k : ℕ) : kasamiDeriv k (0 : K) = 0 := by
  rw [kasamiDeriv_def, zero_add, one_pow, zero_pow (kasamiExp_pos k).ne', add_zero]
  exact CharTwo.add_self_eq_zero 1

/-- In characteristic `2`, `kasamiDeriv k 1 = 0`. -/
@[simp, grind =]
theorem kasamiDeriv_one (k : ℕ) : kasamiDeriv k (1 : K) = 0 := by
  rw [kasamiDeriv_def, CharTwo.add_self_eq_zero, zero_pow (kasamiExp_pos k).ne', one_pow, zero_add]
  exact CharTwo.add_self_eq_zero 1

/-- Shift-by-one symmetry `δ_k(b + 1) = δ_k(b)` in characteristic `2`. -/
theorem kasamiDeriv_add_one (k : ℕ) (b : K) : kasamiDeriv k (b + 1) = kasamiDeriv k b := by
  rw [kasamiDeriv_def, kasamiDeriv_def, add_assoc b 1 1, CharTwo.add_self_eq_zero, add_zero,
    add_comm (b ^ kasamiExp k)]

/-- In characteristic `2`, `0` lies in `kasamiDerivSet K k` as `kasamiDeriv k 0 = 0`. -/
theorem zero_mem_kasamiDerivSet (k : ℕ) : (0 : K) ∈ kasamiDerivSet K k := ⟨0, kasamiDeriv_zero k⟩

end KasamiCharTwo

/-- A slope `ρ` is admissible if `ρ ≠ 0` and `ρ ≠ 1`. -/
def IsAdmissibleSlope {K : Type*} [Zero K] [One K] (ρ : K) : Prop := ρ ≠ 0 ∧ ρ ≠ 1
lemma isAdmissibleSlope_def {K : Type*} [Zero K] [One K] (ρ : K) :
    IsAdmissibleSlope ρ = (ρ ≠ 0 ∧ ρ ≠ 1) := rfl
@[grind =] lemma isAdmissibleSlope_iff {K : Type*} [Zero K] [One K] {ρ : K} :
    IsAdmissibleSlope ρ ↔ ρ ≠ 0 ∧ ρ ≠ 1 := Iff.rfl

/-- The set `𝒮 = {ρ : K | ρ ≠ 0 ∧ ρ ≠ 1}` of admissible slopes in `K`. -/
def admissibleSlopeSet (K : Type*) [Zero K] [One K] : Set K := {ρ : K | IsAdmissibleSlope ρ}
lemma admissibleSlopeSet_def (K : Type*) [Zero K] [One K] :
    admissibleSlopeSet K = {ρ : K | IsAdmissibleSlope ρ} := rfl
@[simp, grind =] lemma mem_admissibleSlopeSet_iff {K : Type*} [Zero K] [One K] {ρ : K} :
    ρ ∈ admissibleSlopeSet K ↔ IsAdmissibleSlope ρ := Iff.rfl

/-- In a finite field `K`, `admissibleSlopeSet K` has cardinality `Fintype.card K - 2`. -/
theorem ncard_admissibleSlopeSet (K : Type*) [Field K] [Fintype K] :
    (admissibleSlopeSet K).ncard = Fintype.card K - 2 := by
  have heq : admissibleSlopeSet K = Set.univ \ ({0, 1} : Set K) := by
    ext ρ; simp [isAdmissibleSlope_iff, not_or]
  rw [heq, Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
    Nat.card_eq_fintype_card, Set.ncard_pair zero_ne_one]

/-- Walsh coefficient `S(a) = ∑ᶠ x ∈ Δ, ψ (a * x)` of `Δ ⊆ K` with respect to `ψ : AddChar K ℂ`. -/
noncomputable def walshCoeff {K : Type*} [Ring K] (ψ : AddChar K ℂ) (Δ : Set K) (a : K) : ℂ :=
  ∑ᶠ x ∈ Δ, ψ (a * x)
lemma walshCoeff_def {K : Type*} [Ring K] (ψ : AddChar K ℂ) (Δ : Set K) (a : K) :
    walshCoeff ψ Δ a = ∑ᶠ x ∈ Δ, ψ (a * x) := rfl

/-- Evaluation of `walshCoeff` at `0` over a finite ring equals `(Δ.ncard : ℂ)`. -/
@[simp, grind =]
theorem walshCoeff_zero {K : Type*} [Ring K] [Finite K] (ψ : AddChar K ℂ) (Δ : Set K) :
    walshCoeff ψ Δ 0 = (Δ.ncard : ℂ) := by
  have hfin : Δ.Finite := Set.toFinite Δ
  rw [walshCoeff_def, finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp [Set.ncard_eq_toFinset_card Δ hfin]

/-- With respect to `FiniteField.traceAddChar 2 K`, every Walsh coefficient has zero imaginary
part. -/
@[simp, grind =]
theorem walshCoeff_im_eq_zero {K : Type*} [Field K] [CharP K 2] (Δ : Set K) (a : K) :
    (walshCoeff (FiniteField.traceAddChar 2 K) Δ a).im = 0 := by
  rw [walshCoeff_def]
  by_cases h : (Δ ∩ Function.support fun x ↦ FiniteField.traceAddChar 2 K (a * x)).Finite
  · rw [finsum_mem_eq_sum _ h, Complex.im_sum]
    exact Finset.sum_eq_zero fun x _ ↦ traceAddChar_two_im_eq_zero (a * x)
  · rw [finsum_mem_eq_zero_of_infinite (Set.not_finite.mp h), Complex.zero_im]

/-- Phase triple sum `∑ᶠ u : Kˣ, S u * S (ρ * u) * S (σ * u)` over `Kˣ` for slopes `(ρ, σ)`. -/
noncomputable def phaseTripleSum {K : Type*} [Field K] (S : K → ℂ) (ρ σ : K) : ℂ :=
  ∑ᶠ u : Kˣ, S (u : K) * S (ρ * (u : K)) * S (σ * (u : K))
lemma phaseTripleSum_def {K : Type*} [Field K] (S : K → ℂ) (ρ σ : K) :
    phaseTripleSum S ρ σ = ∑ᶠ u : Kˣ, S (u : K) * S (ρ * (u : K)) * S (σ * (u : K)) := rfl

/-- Finite-sum representation of `phaseTripleSum` when `[Fintype Kˣ]` is available. -/
theorem phaseTripleSum_eq_sum {K : Type*} [Field K] [Fintype Kˣ] (S : K → ℂ) (ρ σ : K) :
    phaseTripleSum S ρ σ = ∑ u : Kˣ, S (u : K) * S (ρ * (u : K)) * S (σ * (u : K)) :=
  finsum_eq_sum_of_fintype _

/-- Walsh phase triple sum `Z(ρ) = phaseTripleSum (walshCoeff ψ Δ) ρ (1 + ρ)` of `Δ ⊆ K`. -/
noncomputable def walshPhaseTripleSum {K : Type*} [Field K] (ψ : AddChar K ℂ) (Δ : Set K)
    (ρ : K) : ℂ := phaseTripleSum (walshCoeff ψ Δ) ρ (1 + ρ)
lemma walshPhaseTripleSum_def {K : Type*} [Field K] (ψ : AddChar K ℂ) (Δ : Set K) (ρ : K) :
    walshPhaseTripleSum ψ Δ ρ = phaseTripleSum (walshCoeff ψ Δ) ρ (1 + ρ) := rfl

/-- Arithmetic solvability condition `RootEqSolvable m K`: for all nonzero `p, q : K` satisfying
`p ^ 3 + q ^ 3 = 1`, there exist `w, z : K` with `w + z = 1` and `w ^ m + p * z ^ m = q`. -/
def RootEqSolvable (m : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ p q : K, p ≠ 0 → q ≠ 0 → p ^ 3 + q ^ 3 = 1 → ∃ w z : K, w + z = 1 ∧ w ^ m + p * z ^ m = q
lemma rootEqSolvable_def (m : ℕ) (K : Type*) [Field K] :
    RootEqSolvable m K =
      (∀ p q : K, p ≠ 0 → q ≠ 0 → p ^ 3 + q ^ 3 = 1 →
        ∃ w z : K, w + z = 1 ∧ w ^ m + p * z ^ m = q) := rfl
@[grind =] lemma rootEqSolvable_iff {m : ℕ} {K : Type*} [Field K] :
    RootEqSolvable m K ↔
      ∀ p q : K, p ≠ 0 → q ≠ 0 → p ^ 3 + q ^ 3 = 1 →
        ∃ w z : K, w + z = 1 ∧ w ^ m + p * z ^ m = q := Iff.rfl

/-! ### Coefficient form versus slope form and main-term arithmetic -/

section CoeffSlope

variable {K : Type*} [Field K]

/-- Dividing by `v₁ ≠ 0` identifies `coeffTripleCount Δ v₁ v₂` with `slopeCount Δ (v₂ / v₁)`. -/
theorem coeffTripleCount_eq_slopeCount (Δ : Set K) {v₁ : K} (hv₁ : v₁ ≠ 0) (v₂ : K) :
    coeffTripleCount Δ v₁ v₂ = slopeCount Δ (v₂ / v₁) := by
  rw [coeffTripleCount_def, slopeCount_def]; congr 1; ext ⟨x, y, z⟩
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hmul : v₁ * (x + v₂ / v₁ * y + (1 + v₂ / v₁) * z) = v₁ * x + v₂ * y + (v₁ + v₂) * z := by
    field_simp
  rw [← hmul, mul_eq_zero_iff_left hv₁]

/-- Specialization of `coeffTripleCount_eq_slopeCount` to `kasamiDerivSet K k`. -/
theorem kasamiTripleCount_eq_slopeCount (k : ℕ) {v₁ : K} (hv₁ : v₁ ≠ 0) (v₂ : K) :
    kasamiTripleCount k v₁ v₂ = slopeCount (kasamiDerivSet K k) (v₂ / v₁) :=
  coeffTripleCount_eq_slopeCount (kasamiDerivSet K k) hv₁ v₂

/-- For distinct nonzero `v₁, v₂ : K`, the ratio `v₂ / v₁` is an admissible slope. -/
theorem isAdmissibleSlope_div {v₁ v₂ : K} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) :
    IsAdmissibleSlope (v₂ / v₁) :=
  ⟨div_ne_zero hv₂ hv₁, by rw [ne_eq, div_eq_one_iff_eq hv₁]; exact hne.symm⟩

/-- If `slopeCount Δ ρ = c` for every admissible slope `ρ`, then `coeffTripleCount Δ v₁ v₂ = c`
for all distinct nonzero coefficients `v₁, v₂ : K`. -/
theorem coeffTripleCount_eq_of_forall_isAdmissibleSlope {Δ : Set K} {c : ℕ}
    (h : ∀ ρ : K, IsAdmissibleSlope ρ → slopeCount Δ ρ = c) (v₁ v₂ : K) (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) : coeffTripleCount Δ v₁ v₂ = c := by
  rw [coeffTripleCount_eq_slopeCount Δ hv₁ v₂]
  exact h (v₂ / v₁) (isAdmissibleSlope_div hv₁ hv₂ hne)

end CoeffSlope

/-- When `Fintype.card K = 2 ^ n` and `2 ≤ n`, `(Fintype.card K : ℝ) ^ 2 / 8 = 2 ^ (2 * n - 3)`. -/
theorem card_sq_div_eight_eq_two_pow {K : Type*} [Fintype K] {n : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hn : 2 ≤ n) :
    (Fintype.card K : ℝ) ^ 2 / 8 = ((2 ^ (2 * n - 3) : ℕ) : ℝ) := by
  have h2n : 2 * n = (2 * n - 3) + 3 := by omega
  rw [hK, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm n 2, h2n, pow_add]
  norm_num

/-- Complex-valued version of `card_sq_div_eight_eq_two_pow`. -/
theorem card_sq_div_eight_eq_two_pow_complex {K : Type*} [Fintype K] {n : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hn : 2 ≤ n) :
    (Fintype.card K : ℂ) ^ 2 / 8 = ((2 ^ (2 * n - 3) : ℕ) : ℂ) := by
  simpa using congrArg (Complex.ofReal : ℝ → ℂ) (card_sq_div_eight_eq_two_pow hK hn)

/-! ### Parameter reduction modulo the degree and Frobenius transport -/

/-- Periodicity of `kasamiExp` modulo `2 ^ n - 1` for all `n, k : ℕ`. -/
theorem kasamiExp_modEq_mod (n k : ℕ) : kasamiExp k ≡ kasamiExp (k % n) [MOD 2 ^ n - 1] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hbase : 2 ^ n ≡ 1 [MOD 2 ^ n - 1] := by
    rw [Nat.modEq_iff_dvd, Nat.cast_sub (Nat.one_le_two_pow (n := n))]
    exact ⟨-1, by push_cast; ring⟩
  have h2 : 2 ^ k ≡ 2 ^ (k % n) [MOD 2 ^ n - 1] := by
    conv_lhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (2 ^ (k % n))).mul (hbase.pow (k / n))
  have h4 : 4 ^ k ≡ 4 ^ (k % n) [MOD 2 ^ n - 1] := by
    have h4eq : ∀ j : ℕ, 4 ^ j = (2 ^ j) ^ 2 := fun j ↦ by rw [← pow_mul, mul_comm, pow_mul]; rfl
    rw [h4eq k, h4eq (k % n)]; exact h2.pow 2
  rw [Nat.modEq_iff_dvd] at h2 h4 ⊢; rw [natCast_kasamiExp_int, natCast_kasamiExp_int]
  have hdiff :
      ((4 : ℤ) ^ (k % n) - (2 : ℤ) ^ (k % n) + 1) - ((4 : ℤ) ^ k - (2 : ℤ) ^ k + 1) =
        (((4 : ℤ) ^ (k % n) - (4 : ℤ) ^ k) - ((2 : ℤ) ^ (k % n) - (2 : ℤ) ^ k)) := by ring
  rw [hdiff]; exact dvd_sub (by simpa using h4) (by simpa using h2)

section ParameterReduction

variable {K : Type*} [Field K] [Fintype K]

/-- Positive exponents congruent modulo `Fintype.card K - 1` define equal power maps on `K`. -/
theorem pow_eq_pow_of_modEq_card_sub_one (x : K) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a ≡ b [MOD Fintype.card K - 1]) : x ^ a = x ^ b := by
  by_cases hx : x = 0
  · rw [hx, zero_pow (by omega), zero_pow (by omega)]
  · set N := Fintype.card K - 1
    have hxN : x ^ N = 1 := FiniteField.pow_card_sub_one_eq_one x hx
    have hmod : ∀ e : ℕ, x ^ e = x ^ (e % N) := fun e ↦ by
      conv_lhs => rw [← Nat.mod_add_div e N, pow_add, pow_mul, hxN, one_pow, mul_one]
    rw [hmod a, hmod b, hab]

/-- When `Fintype.card K = 2 ^ n`, replacing `k` by `k % n` leaves `kasamiDeriv` unchanged. -/
theorem kasamiDeriv_eq_mod {n : ℕ} (hK : Fintype.card K = 2 ^ n) (k : ℕ) (b : K) :
    kasamiDeriv k b = kasamiDeriv (k % n) b := by
  have hmod : kasamiExp k ≡ kasamiExp (k % n) [MOD Fintype.card K - 1] :=
    hK ▸ kasamiExp_modEq_mod n k
  rw [kasamiDeriv_def, kasamiDeriv_def,
    pow_eq_pow_of_modEq_card_sub_one (b + 1) (one_le_kasamiExp k) (one_le_kasamiExp _) hmod,
    pow_eq_pow_of_modEq_card_sub_one b (one_le_kasamiExp k) (one_le_kasamiExp _) hmod]

/-- When `Fintype.card K = 2 ^ n`, replacing `k` by `k % n` leaves `kasamiDerivSet` unchanged. -/
theorem kasamiDerivSet_eq_mod {n : ℕ} (hK : Fintype.card K = 2 ^ n) (k : ℕ) :
    kasamiDerivSet K k = kasamiDerivSet K (k % n) := by ext y; simp [kasamiDeriv_eq_mod hK k]

/-- When `Fintype.card K = 2 ^ n`, replacing `k` by `k % n` leaves `kasamiTripleCount` unchanged. -/
theorem kasamiTripleCount_eq_mod {n : ℕ} (hK : Fintype.card K = 2 ^ n) (k : ℕ) (v₁ v₂ : K) :
    kasamiTripleCount k v₁ v₂ = kasamiTripleCount (k % n) v₁ v₂ := by
  rw [kasamiTripleCount_def, kasamiTripleCount_def, kasamiDerivSet_eq_mod hK k]

/-- If `Fintype.card K = 2 ^ n` and `K` has two distinct nonzero elements `v₁, v₂`, then `2 ≤ n`. -/
theorem two_le_of_card_eq_two_pow_of_ne {n : ℕ} (hK : Fintype.card K = 2 ^ n) {v₁ v₂ : K}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) : 2 ≤ n := by
  classical
  have hcard : 3 ≤ Fintype.card K := by
    have h3 : ({0, v₁, v₂} : Finset K).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [hv₁.symm, hv₂.symm]
    simpa [h3] using Finset.card_le_card (Finset.subset_univ ({0, v₁, v₂} : Finset K))
  rw [hK] at hcard; by_contra! hlt; interval_cases n <;> norm_num at hcard

end ParameterReduction

/-- When `2 ≤ n` and `Nat.Coprime k n`, `k % n` satisfies `1 ≤ k % n`, `k % n < n`, and
`Nat.Coprime (k % n) n`. -/
theorem one_le_mod_and_lt_and_coprime {k n : ℕ} (hn : 2 ≤ n) (hk : Nat.Coprime k n) :
    1 ≤ k % n ∧ k % n < n ∧ Nat.Coprime (k % n) n := by
  have hcop : Nat.Coprime (k % n) n := by rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hk
  have hne : k % n ≠ 0 := fun h0 ↦ by
    have hn1 : n = 1 := by simpa [Nat.Coprime, h0] using hcop
    omega
  exact ⟨Nat.pos_of_ne_zero hne, Nat.mod_lt k (by omega), hcop⟩

private lemma add_pow_two_pow_char_two {R : Type*} [CommSemiring R] [CharP R 2] (j : ℕ)
    (x y : R) : (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]

private lemma pow_two_pow_injective_char_two {K : Type*} [Field K] [CharP K 2] (j : ℕ) :
    Function.Injective (fun x : K ↦ x ^ (2 ^ j)) := by
  intro x y hxy; dsimp only at hxy
  have h0 : (x + y) ^ (2 ^ j) = 0 := by
    rw [add_pow_two_pow_char_two, hxy, CharTwo.add_self_eq_zero]
  have hadd : x + y = 0 := by simpa using h0
  rwa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at hadd

section FrobeniusComplement

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Frobenius transport for `kasamiDeriv`: when `Fintype.card K = 2 ^ n` and `k ≤ n`,
`kasamiDeriv k b = (kasamiDeriv (n - k) b) ^ (2 ^ (2 * k))`. -/
theorem kasamiDeriv_eq_kasamiDeriv_sub_pow {n k : ℕ} (hK : Fintype.card K = 2 ^ n) (hkn : k ≤ n)
    (b : K) : kasamiDeriv k b = (kasamiDeriv (n - k) b) ^ (2 ^ (2 * k)) := by
  have hmod : kasamiExp k ≡ kasamiExp (n - k) * 2 ^ (2 * k) [MOD Fintype.card K - 1] := by
    rw [hK, Nat.modEq_iff_dvd, Nat.cast_sub (Nat.one_le_two_pow (n := n)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul, natCast_kasamiExp_int, natCast_kasamiExp_int,
      Nat.cast_pow, Nat.cast_ofNat]
    have h4 : ∀ j : ℕ, (4 : ℤ) ^ j = (2 : ℤ) ^ (2 * j) := fun j ↦ by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4 k, h4 (n - k)]
    have hsub1 : (2 : ℤ) ^ (2 * (n - k)) * (2 : ℤ) ^ (2 * k) = ((2 : ℤ) ^ n) ^ 2 := by
      rw [← pow_add, ← pow_mul, mul_comm n 2]; congr 1; omega
    have hsub2 : (2 : ℤ) ^ (n - k) * (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ k * (2 : ℤ) ^ n := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    exact ⟨(2 : ℤ) ^ n - (2 : ℤ) ^ k + 1, by linear_combination hsub1 - hsub2⟩
  have hposR : 1 ≤ kasamiExp (n - k) * 2 ^ (2 * k) :=
    Nat.mul_pos (kasamiExp_pos (n - k)) (by positivity)
  have hpow : ∀ x : K, x ^ kasamiExp k = (x ^ kasamiExp (n - k)) ^ (2 ^ (2 * k)) := fun x ↦ by
    rw [← pow_mul]; exact pow_eq_pow_of_modEq_card_sub_one x (one_le_kasamiExp k) hposR hmod
  rw [kasamiDeriv_def, kasamiDeriv_def, add_pow_two_pow_char_two, add_pow_two_pow_char_two,
    one_pow, hpow (b + 1), hpow b]

/-- When `Fintype.card K = 2 ^ n` and `k ≤ n`, `kasamiDerivSet K k` is the image of
`kasamiDerivSet K (n - k)` under `x ↦ x ^ (2 ^ (2 * k))`. -/
theorem kasamiDerivSet_eq_image_pow {n k : ℕ} (hK : Fintype.card K = 2 ^ n) (hkn : k ≤ n) :
    kasamiDerivSet K k = (fun x : K ↦ x ^ (2 ^ (2 * k))) '' kasamiDerivSet K (n - k) := by
  ext y; simp [kasamiDeriv_eq_kasamiDeriv_sub_pow hK hkn]

/-- Complementary Kasami derivative images have equal cardinality when `Fintype.card K = 2 ^ n` and
`k ≤ n`. -/
theorem ncard_kasamiDerivSet_eq_sub {n k : ℕ} (hK : Fintype.card K = 2 ^ n) (hkn : k ≤ n) :
    (kasamiDerivSet K k).ncard = (kasamiDerivSet K (n - k)).ncard := by
  rw [kasamiDerivSet_eq_image_pow hK hkn,
    Set.ncard_image_of_injective _ (pow_two_pow_injective_char_two (2 * k))]

end FrobeniusComplement

/-! ### Counting identities from half-size alone -/

private lemma slopeCount_eq_sum_boole {K : Type*} [Semiring K] [DecidableEq K] {Δ : Set K}
    (hfin : Δ.Finite) (ρ : K) :
    slopeCount Δ ρ =
      ∑ p ∈ hfin.toFinset ×ˢ (hfin.toFinset ×ˢ hfin.toFinset),
        if p.1 + ρ * p.2.1 + (1 + ρ) * p.2.2 = 0 then 1 else 0 := by
  let F := (hfin.toFinset ×ˢ (hfin.toFinset ×ˢ hfin.toFinset)).filter
    fun p ↦ p.1 + ρ * p.2.1 + (1 + ρ) * p.2.2 = 0
  have hFset : (F : Set (K × K × K)) =
      {p : K × K × K |
        p.1 ∈ Δ ∧ p.2.1 ∈ Δ ∧ p.2.2 ∈ Δ ∧ p.1 + ρ * p.2.1 + (1 + ρ) * p.2.2 = 0} := by
    ext ⟨x, y, z⟩; simp [F, and_assoc]
  rw [slopeCount_def, ← hFset, Set.ncard_coe_finset]; simp [F, Finset.sum_boole]

/-- Walsh triple-count decomposition: for any half-size subset `Δ ⊆ K` (`2 * Δ.ncard = #K`) and
primitive additive character `ψ : AddChar K ℂ`,
`(slopeCount Δ ρ : ℂ) = (#K) ^ 2 / 8 + walshPhaseTripleSum ψ Δ ρ / #K`. -/
theorem slopeCount_eq_card_sq_div_eight_add_walshPhaseTripleSum {K : Type*} [Field K] [Fintype K]
    {Δ : Set K} {ψ : AddChar K ℂ} (hΔ : 2 * Δ.ncard = Fintype.card K) (hψ : ψ.IsPrimitive)
    (ρ : K) :
    (slopeCount Δ ρ : ℂ) =
      (Fintype.card K : ℂ) ^ 2 / 8 + walshPhaseTripleSum ψ Δ ρ / (Fintype.card K : ℂ) := by
  classical
  have hfin : Δ.Finite := Set.toFinite Δ
  let D : Finset K := hfin.toFinset
  have hN : (slopeCount Δ ρ : ℂ) =
      ∑ p ∈ D ×ˢ (D ×ˢ D),
        if p.1 + ρ * p.2.1 + (1 + ρ) * p.2.2 = 0 then (1 : ℂ) else 0 := by
    rw [slopeCount_eq_sum_boole hfin ρ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
  have horth : ∀ t : K, ∑ a : K, ψ (a * t) = if t = 0 then (Fintype.card K : ℂ) else 0 := fun t ↦ by
    rw [AddChar.sum_mulShift t hψ]; split_ifs <;> simp
  have hQN : (Fintype.card K : ℂ) * (slopeCount Δ ρ : ℂ) =
      ∑ a : K, walshCoeff ψ Δ a * walshCoeff ψ Δ (ρ * a) * walshCoeff ψ Δ ((1 + ρ) * a) := by
    rw [hN, Finset.mul_sum]
    have hite : ∀ p : K × K × K,
        (Fintype.card K : ℂ) * (if p.1 + ρ * p.2.1 + (1 + ρ) * p.2.2 = 0 then (1 : ℂ) else 0) =
          ∑ a : K, ψ (a * (p.1 + ρ * p.2.1 + (1 + ρ) * p.2.2)) := fun p ↦ by
      rw [horth]; split_ifs <;> ring
    simp_rw [hite]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hW : ∀ b : K, walshCoeff ψ Δ b = ∑ x ∈ D, ψ (b * x) := fun b ↦
      finsum_mem_eq_finite_toFinset_sum (fun x ↦ ψ (b * x)) hfin
    rw [hW a, hW (ρ * a), hW ((1 + ρ) * a), mul_assoc, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_; dsimp only
    rw [mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      ← mul_assoc a ρ, mul_comm a ρ, ← mul_assoc a (1 + ρ), mul_comm a (1 + ρ), mul_assoc]
  have hsplit : ∑ a : K, walshCoeff ψ Δ a * walshCoeff ψ Δ (ρ * a) * walshCoeff ψ Δ ((1 + ρ) * a) =
      (Fintype.card K : ℂ) ^ 3 / 8 + walshPhaseTripleSum ψ Δ ρ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K))]
    have h0 : walshCoeff ψ Δ 0 * walshCoeff ψ Δ (ρ * 0) * walshCoeff ψ Δ ((1 + ρ) * 0) =
        (Fintype.card K : ℂ) ^ 3 / 8 := by
      rw [mul_zero, mul_zero, walshCoeff_zero]
      have hQ : (Fintype.card K : ℂ) = 2 * (Δ.ncard : ℂ) := by exact_mod_cast hΔ.symm
      rw [hQ]; ring
    have hunits :
        ∑ a ∈ Finset.univ.erase (0 : K),
          walshCoeff ψ Δ a * walshCoeff ψ Δ (ρ * a) * walshCoeff ψ Δ ((1 + ρ) * a) =
        walshPhaseTripleSum ψ Δ ρ := by
      rw [walshPhaseTripleSum_def, phaseTripleSum_eq_sum]
      exact Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
        (fun u _ ↦ ⟨(u : K), Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩,
          Units.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [h0, hunits]
  have hQne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsplit] at hQN
  calc (slopeCount Δ ρ : ℂ) =
      ((Fintype.card K : ℂ) * (slopeCount Δ ρ : ℂ)) / (Fintype.card K : ℂ) := by field_simp
    _ = (Fintype.card K : ℂ) ^ 2 / 8 + walshPhaseTripleSum ψ Δ ρ / (Fintype.card K : ℂ) := by
      rw [hQN]; field_simp

/-- Real-part version of `slopeCount_eq_card_sq_div_eight_add_walshPhaseTripleSum`. -/
theorem slopeCount_eq_card_sq_div_eight_add_re_walshPhaseTripleSum {K : Type*} [Field K]
    [Fintype K] {Δ : Set K} {ψ : AddChar K ℂ} (hΔ : 2 * Δ.ncard = Fintype.card K)
    (hψ : ψ.IsPrimitive) (ρ : K) :
    (slopeCount Δ ρ : ℝ) =
      (Fintype.card K : ℝ) ^ 2 / 8 + (walshPhaseTripleSum ψ Δ ρ).re / (Fintype.card K : ℝ) := by
  have h1 : ((slopeCount Δ ρ : ℝ) : ℂ) =
      (((Fintype.card K : ℝ) ^ 2 / 8 : ℝ) : ℂ) +
        walshPhaseTripleSum ψ Δ ρ * (((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) := by
    simpa [div_eq_mul_inv] using
      slopeCount_eq_card_sq_div_eight_add_walshPhaseTripleSum hΔ hψ ρ
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv] at h2
  exact h2

/-- For `FiniteField.traceAddChar 2 K`, the Walsh phase triple sum has zero imaginary part. -/
@[simp, grind =]
theorem walshPhaseTripleSum_traceAddChar_im_eq_zero {K : Type*} [Field K] [CharP K 2]
    (Δ : Set K) (ρ : K) :
    (walshPhaseTripleSum (FiniteField.traceAddChar 2 K) Δ ρ).im = 0 := by
  rw [walshPhaseTripleSum_def, phaseTripleSum_def]
  let f : Kˣ → ℂ := fun u ↦
    walshCoeff (FiniteField.traceAddChar 2 K) Δ (u : K) *
      walshCoeff (FiniteField.traceAddChar 2 K) Δ (ρ * (u : K)) *
      walshCoeff (FiniteField.traceAddChar 2 K) Δ ((1 + ρ) * (u : K))
  have hfim : ∀ u : Kˣ, (f u).im = 0 := fun u ↦ by simp [f, Complex.mul_im, walshCoeff_im_eq_zero]
  change (∑ᶠ u : Kˣ, f u).im = 0
  by_cases h : f.HasFiniteSupport
  · rw [finsum_eq_sum f h, Complex.im_sum]; exact Finset.sum_eq_zero fun u _ ↦ hfim u
  · rw [finsum_of_infinite_support h, Complex.zero_im]

private lemma char_two_add_eq_zero_iff {K : Type*} [Ring K] [CharP K 2] {a b : K} :
    a + b = 0 ↔ a = b := by rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

private lemma inner_admissibleSlope_count {K : Type*} [Field K] [CharP K 2] [DecidableEq K]
    (S : Finset K) (hS : ∀ ρ : K, ρ ∈ S ↔ ρ ≠ 0 ∧ ρ ≠ 1) (x y z : K) :
    (∑ ρ ∈ S, if x + ρ * y + (1 + ρ) * z = 0 then 1 else 0) =
      if y = z then (if x = z then S.card else 0) else (if x ≠ y ∧ x ≠ z then 1 else 0) := by
  have hlin : ∀ ρ : K, x + ρ * y + (1 + ρ) * z = (x + z) + ρ * (y + z) := fun ρ ↦ by ring
  simp_rw [hlin]
  by_cases hyz : y = z
  · subst hyz; simp_rw [CharTwo.add_self_eq_zero, mul_zero, add_zero, char_two_add_eq_zero_iff]
    by_cases hxy : x = y <;> simp [hxy]
  · have hyz0 : y + z ≠ 0 := mt char_two_add_eq_zero_iff.mp hyz
    have hsol : ∀ ρ : K, (x + z) + ρ * (y + z) = 0 ↔ ρ = (x + z) / (y + z) := fun ρ ↦ by
      rw [char_two_add_eq_zero_iff, eq_comm, eq_div_iff hyz0]
    simp_rw [hsol]; rw [Finset.sum_ite_eq' S ((x + z) / (y + z))]
    have hmem : (x + z) / (y + z) ∈ S ↔ x ≠ y ∧ x ≠ z := by
      rw [hS, ne_eq, div_eq_zero_iff, not_or, ne_eq, div_eq_one_iff_eq hyz0]
      exact ⟨fun ⟨⟨hxz, _⟩, hxy⟩ ↦ ⟨fun h ↦ hxy (by rw [h]), mt char_two_add_eq_zero_iff.mpr hxz⟩,
        fun ⟨hxy, hxz⟩ ↦ ⟨⟨mt char_two_add_eq_zero_iff.mp hxz, hyz0⟩,
          fun h ↦ hxy (add_right_cancel h)⟩⟩
    simp only [hyz, ↓reduceIte, hmem]

section SlopeAverage

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Un-divided slope conservation sum: for any half-size subset `Δ ⊆ K` (`2 * Δ.ncard = #K`) of a
characteristic-two finite field `K`, the sum of `slopeCount Δ ρ` over all admissible slopes equals
`(#K - 2) * (#K ^ 2 / 8)`. -/
theorem admissibleSlope_sum_slopeCount {Δ : Set K} (hΔ : 2 * Δ.ncard = Fintype.card K) :
    ∑ᶠ ρ ∈ admissibleSlopeSet K, (slopeCount Δ ρ : ℝ) =
      ((Fintype.card K - 2 : ℕ) : ℝ) * ((Fintype.card K : ℝ) ^ 2 / 8) := by
  classical
  have hfin : Δ.Finite := Set.toFinite Δ
  let D : Finset K := hfin.toFinset
  have hSfin : (admissibleSlopeSet K).Finite := Set.toFinite _
  let S : Finset K := hSfin.toFinset
  have hDcard : D.card = Δ.ncard := (Set.ncard_eq_toFinset_card Δ hfin).symm
  have hScard : S.card = Fintype.card K - 2 := by
    rw [← Set.ncard_eq_toFinset_card _ hSfin, ncard_admissibleSlopeSet]
  have hSmem : ∀ ρ : K, ρ ∈ S ↔ ρ ≠ 0 ∧ ρ ≠ 1 := fun ρ ↦ by simp [S, isAdmissibleSlope_iff]
  have hnat : ∑ ρ ∈ S, slopeCount Δ ρ =
      D.card * S.card + D.card * (D.card - 1) * (D.card - 2) := by
    simp_rw [slopeCount_eq_sum_boole hfin]; rw [Finset.sum_comm]
    simp_rw [inner_admissibleSlope_count S hSmem, Finset.sum_product]
    have hrow : ∀ x ∈ D,
        (∑ y ∈ D, ∑ z ∈ D,
          if y = z then (if x = z then S.card else 0) else (if x ≠ y ∧ x ≠ z then 1 else 0)) =
        S.card + (D.card - 1) * (D.card - 2) := by
      intro x hx; rw [← Finset.add_sum_erase D _ hx]
      have hy_eq : (∑ z ∈ D, if x = z then (if x = z then S.card else 0)
            else (if x ≠ x ∧ x ≠ z then 1 else 0)) = S.card := by
        rw [← Finset.add_sum_erase D _ hx]; simp only [ite_true]
        rw [Finset.sum_eq_zero fun z hz ↦ by simp [(Finset.mem_erase.mp hz).1.symm], add_zero]
      have hy_ne : ∀ y ∈ D.erase x, (∑ z ∈ D, if y = z then (if x = z then S.card else 0)
            else (if x ≠ y ∧ x ≠ z then 1 else 0)) = D.card - 2 := by
        intro y hy
        obtain ⟨hyx, hyD⟩ := Finset.mem_erase.mp hy
        rw [← Finset.add_sum_erase D _ hyD]
        have hhead : (if y = y then (if x = y then S.card else 0)
            else (if x ≠ y ∧ x ≠ y then 1 else 0)) = 0 := by simp [hyx.symm]
        rw [hhead, zero_add]
        have hz_ne : ∀ z ∈ D.erase y, (if y = z then (if x = z then S.card else 0)
            else (if x ≠ y ∧ x ≠ z then 1 else 0)) = if z ≠ x then 1 else 0 := fun z hz ↦ by
          simp [(Finset.mem_erase.mp hz).1.symm, hyx.symm, ne_comm]
        rw [Finset.sum_congr rfl hz_ne, ← Finset.card_filter]
        have hfilt : (D.erase y).filter (fun z ↦ z ≠ x) = (D.erase y).erase x := by
          ext z; simp [Finset.mem_erase, and_comm]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx.symm, hx⟩),
          Finset.card_erase_of_mem hyD]; omega
      rw [hy_eq, Finset.sum_congr rfl hy_ne, Finset.sum_const, Finset.card_erase_of_mem hx,
        smul_eq_mul]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_add, mul_assoc]
  rw [finsum_mem_eq_finite_toFinset_sum _ hSfin]; change (∑ ρ ∈ S, (slopeCount Δ ρ : ℝ)) = _
  rw [← Nat.cast_sum, hnat, hDcard, hScard]
  have hfall : ((Δ.ncard * (Δ.ncard - 1) * (Δ.ncard - 2) : ℕ) : ℝ) =
      (Δ.ncard : ℝ) * ((Δ.ncard : ℝ) - 1) * ((Δ.ncard : ℝ) - 2) := by
    rcases Δ.ncard with _ | _ | m
    · simp
    · simp
    · change (((m + 2) * (m + 1) * m : ℕ) : ℝ) = _; push_cast; ring
  have h2le : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hQ : (Fintype.card K : ℝ) = 2 * (Δ.ncard : ℝ) := by exact_mod_cast hΔ.symm
  rw [Nat.cast_add, Nat.cast_mul, hfall, Nat.cast_sub h2le, Nat.cast_ofNat, hQ]; ring

/-- Exact slope average: for any half-size subset `Δ ⊆ K` (`2 * Δ.ncard = #K`) of a
characteristic-two finite field `K` with `2 < Fintype.card K`, the average of `slopeCount Δ` over
`admissibleSlopeSet K` equals `(Fintype.card K : ℝ) ^ 2 / 8`. -/
theorem admissibleSlope_average_slopeCount (hQ : 2 < Fintype.card K) {Δ : Set K}
    (hΔ : 2 * Δ.ncard = Fintype.card K) :
    ((admissibleSlopeSet K).ncard : ℝ)⁻¹ *
      (∑ᶠ ρ ∈ admissibleSlopeSet K, (slopeCount Δ ρ : ℝ)) = (Fintype.card K : ℝ) ^ 2 / 8 := by
  rw [ncard_admissibleSlopeSet, admissibleSlope_sum_slopeCount hΔ]
  have hne : ((Fintype.card K - 2 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card K - 2 ≠ 0 by omega)
  exact inv_mul_cancel_left₀ hne _

end SlopeAverage

/-! ### Normalization of the parameter and Frobenius transport of coefficients -/

private lemma three_dvd_two_pow_add_one_of_odd {k : ℕ} (hk : Odd k) : 3 ∣ 2 ^ k + 1 := by
  rcases hk with ⟨j, rfl⟩
  have h4 : 4 ^ j ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow j
  have hmod : 2 ^ (2 * j + 1) + 1 ≡ 0 [MOD 3] := by
    rw [pow_succ, pow_mul]; exact (h4.mul_right 2).add_right 1
  exact Nat.dvd_of_mod_eq_zero hmod

private lemma not_nine_dvd_two_pow_add_one {k : ℕ} (hk : Odd k) (hk6 : k % 6 ≠ 3) :
    ¬ (9 ∣ 2 ^ k + 1) := by
  have hr : k % 6 = 1 ∨ k % 6 = 5 := by rcases hk with ⟨j, rfl⟩; omega
  have h64 : (2 ^ 6) ^ (k / 6) ≡ 1 [MOD 9] := by
    simpa using (show 2 ^ 6 ≡ 1 [MOD 9] by decide).pow (k / 6)
  have hpow : 2 ^ k ≡ 2 ^ (k % 6) [MOD 9] := by
    conv_lhs => rw [← Nat.mod_add_div k 6, pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (2 ^ (k % 6))).mul h64
  have hmod := hpow.add_right 1
  rw [Nat.ModEq] at hmod; intro hdvd; rw [Nat.dvd_iff_mod_eq_zero.mp hdvd] at hmod
  rcases hr with h1 | h5 <;> [rw [h1] at hmod; rw [h5] at hmod] <;> norm_num at hmod

private lemma not_three_dvd_two_pow_sub_one_of_odd {n : ℕ} (hn : Odd n) :
    ¬ (3 ∣ 2 ^ n - 1) := by
  rcases hn with ⟨j, rfl⟩
  have h4 : 4 ^ j ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow j
  have hpow : 2 ^ (2 * j + 1) ≡ 2 [MOD 3] := by
    rw [pow_succ, pow_mul]; simpa using h4.mul_right 2
  rw [Nat.ModEq] at hpow; rintro ⟨q, hq⟩
  have hmod : (3 * q + 1) % 3 = 2 % 3 :=
    Nat.eq_add_of_sub_eq (Nat.one_le_two_pow (n := 2 * j + 1)) hq ▸ hpow
  omega

private lemma coprime_m_two_pow_sub_one_of_odd {k₀ n : ℕ} (hn_pos : 0 < n) (hk₀ : Odd k₀)
    (hcop : Nat.Coprime k₀ n) (hcond : Odd n ∨ k₀ % 6 ≠ 3) :
    ∃ m : ℕ, 2 ^ k₀ + 1 = 3 * m ∧ Nat.Coprime m (2 ^ n - 1) := by
  obtain ⟨m, hm⟩ := three_dvd_two_pow_add_one_of_odd hk₀
  refine ⟨m, hm, ?_⟩; set g := Nat.gcd m (2 ^ n - 1)
  have hg_m : g ∣ m := Nat.gcd_dvd_left m (2 ^ n - 1)
  have hg_2n : g ∣ 2 ^ n - 1 := Nat.gcd_dvd_right m (2 ^ n - 1)
  have hg_22k : g ∣ 2 ^ (2 * k₀) - 1 := by
    have hm_dvd : m ∣ 2 ^ k₀ + 1 := ⟨3, by linarith⟩
    have hprod : (2 ^ k₀ + 1) * (2 ^ k₀ - 1) = 2 ^ (2 * k₀) - 1 := by
      zify [(Nat.one_le_two_pow (n := k₀)), (Nat.one_le_two_pow (n := 2 * k₀))]
      rw [mul_comm 2 k₀, pow_mul]; ring
    exact hg_m.trans (hm_dvd.trans ⟨2 ^ k₀ - 1, hprod.symm⟩)
  have hg_gcd : g ∣ 2 ^ Nat.gcd (2 * k₀) n - 1 := by
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]; exact Nat.dvd_gcd hg_22k hg_2n
  have hgcd_2k : Nat.gcd (2 * k₀) n = 1 ∨ Nat.gcd (2 * k₀) n = 2 := by
    have heq : Nat.gcd (2 * k₀) n = Nat.gcd 2 n := by
      rw [Nat.gcd_comm, mul_comm 2 k₀, hcop.gcd_mul_left_cancel_right 2, Nat.gcd_comm]
    rw [heq]
    have hpos : 0 < Nat.gcd 2 n := Nat.gcd_pos_of_pos_right 2 hn_pos
    have hle : Nat.gcd 2 n ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 2 n)
    omega
  have hg_dvd_3 : g ∣ 3 := by
    rcases hgcd_2k with h1 | h2
    · rw [h1] at hg_gcd; exact hg_gcd.trans (by decide)
    · rwa [h2] at hg_gcd
  rcases (Nat.dvd_prime Nat.prime_three).mp hg_dvd_3 with hg1 | hg3
  · exact hg1
  · exfalso; rw [hg3] at hg_m hg_2n
    rcases hcond with hn_odd | hk6
    · exact not_three_dvd_two_pow_sub_one_of_odd hn_odd hg_2n
    · obtain ⟨q, rfl⟩ := hg_m; exact not_nine_dvd_two_pow_add_one hk₀ hk6 ⟨q, by linarith⟩

/-- Parameter normalization: for any `k < n` with `Nat.Coprime k n`, there exist
`k₀ ∈ {k, n - k}` and `m : ℕ` such that `Odd k₀`, `Nat.Coprime k₀ n`, `2 ^ k₀ + 1 = 3 * m`, and
`Nat.Coprime m (2 ^ n - 1)`. -/
theorem exists_normalized_kasami_param {k n : ℕ} (hkn : k < n) (hk : Nat.Coprime k n) :
    ∃ k₀ m : ℕ, (k₀ = k ∨ k₀ = n - k) ∧ Odd k₀ ∧ Nat.Coprime k₀ n ∧
      2 ^ k₀ + 1 = 3 * m ∧ Nat.Coprime m (2 ^ n - 1) := by
  have hn_pos : 0 < n := by omega
  have hcop_sub : Nat.Coprime (n - k) n := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hn1 : n = 1 := by simpa [Nat.Coprime] using hk
      subst hn1; decide
    · exact (Nat.coprime_self_sub_left hkn.le).mpr hk
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have hk_odd : Odd k := by
      rcases Nat.even_or_odd k with hk_even | hk_odd
      · exfalso
        have h2 : 2 ∣ Nat.gcd k n :=
          Nat.dvd_gcd (even_iff_two_dvd.mp hk_even) (even_iff_two_dvd.mp hn_even)
        rw [hk] at h2; omega
      · exact hk_odd
    have hsub_odd : Odd (n - k) := by
      rcases hn_even with ⟨a, rfl⟩; rcases hk_odd with ⟨b, rfl⟩; exact ⟨a - b - 1, by omega⟩
    by_cases hk6 : k % 6 ≠ 3
    · obtain ⟨m, hm, hcopm⟩ := coprime_m_two_pow_sub_one_of_odd hn_pos hk_odd hk (Or.inr hk6)
      exact ⟨k, m, Or.inl rfl, hk_odd, hk, hm, hcopm⟩
    · push Not at hk6
      have hnot3n : ¬ (3 ∣ n) := fun h3n ↦ by
        have h3 : 3 ∣ Nat.gcd k n := Nat.dvd_gcd (by omega) h3n; rw [hk] at h3; omega
      have hsub6 : (n - k) % 6 ≠ 3 := by rcases hn_even with ⟨a, rfl⟩; omega
      obtain ⟨m, hm, hcopm⟩ :=
        coprime_m_two_pow_sub_one_of_odd hn_pos hsub_odd hcop_sub (Or.inr hsub6)
      exact ⟨n - k, m, Or.inr rfl, hsub_odd, hcop_sub, hm, hcopm⟩
  · rcases Nat.even_or_odd k with hk_even | hk_odd
    · have hsub_odd : Odd (n - k) := by
        rcases hn_odd with ⟨a, rfl⟩; rcases hk_even with ⟨b, rfl⟩; exact ⟨a - b, by omega⟩
      obtain ⟨m, hm, hcopm⟩ :=
        coprime_m_two_pow_sub_one_of_odd hn_pos hsub_odd hcop_sub (Or.inl hn_odd)
      exact ⟨n - k, m, Or.inr rfl, hsub_odd, hcop_sub, hm, hcopm⟩
    · obtain ⟨m, hm, hcopm⟩ := coprime_m_two_pow_sub_one_of_odd hn_pos hk_odd hk (Or.inl hn_odd)
      exact ⟨k, m, Or.inl rfl, hk_odd, hk, hm, hcopm⟩

/-- Range-refined parameter normalization: when `1 ≤ k`, `k < n`, and `Nat.Coprime k n`, the
normalized odd parameter `k₀ ∈ {k, n - k}` also satisfies `1 ≤ k₀` and `k₀ < n`. -/
theorem exists_normalized_kasami_param_Ioo {k n : ℕ} (hk₁ : 1 ≤ k) (hkn : k < n)
    (hk : Nat.Coprime k n) :
    ∃ k₀ m : ℕ, (k₀ = k ∨ k₀ = n - k) ∧ 1 ≤ k₀ ∧ k₀ < n ∧ Odd k₀ ∧ Nat.Coprime k₀ n ∧
      2 ^ k₀ + 1 = 3 * m ∧ Nat.Coprime m (2 ^ n - 1) := by
  obtain ⟨k₀, m, hor, hodd, hcop, hm, hcopm⟩ := exists_normalized_kasami_param hkn hk
  refine ⟨k₀, m, hor, ?_, ?_, hodd, hcop, hm, hcopm⟩ <;> rcases hor with rfl | rfl <;> omega

/-- Coefficient transport between `k` and `n - k`: when `Fintype.card K = 2 ^ n` and `k ≤ n` in a
characteristic-two finite field `K`, for any distinct nonzero `v₁, v₂ : K` there exist distinct
nonzero `w₁, w₂ : K` with `kasamiTripleCount k v₁ v₂ = kasamiTripleCount (n - k) w₁ w₂`. -/
theorem exists_kasamiTripleCount_eq_sub {K : Type*} [Field K] [Fintype K] [CharP K 2] {n k : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hkn : k ≤ n) {v₁ v₂ : K} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hne : v₁ ≠ v₂) :
    ∃ w₁ w₂ : K, w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ w₁ ≠ w₂ ∧
      kasamiTripleCount k v₁ v₂ = kasamiTripleCount (n - k) w₁ w₂ := by
  let φ : K →+* K :=
    { toFun := fun x ↦ x ^ (2 ^ (2 * k)), map_one' := one_pow _,
      map_mul' := fun x y ↦ mul_pow x y _, map_zero' := zero_pow (by positivity),
      map_add' := add_pow_two_pow_char_two (2 * k) }
  let e : K ≃+* K := RingEquiv.ofBijective φ (Finite.injective_iff_bijective.mp φ.injective)
  have he_apply : ∀ x : K, e x = x ^ (2 ^ (2 * k)) := fun _ ↦ rfl
  refine ⟨e.symm v₁, e.symm v₂, by simpa using hv₁, by simpa using hv₂,
    fun h ↦ hne (e.symm.injective h), ?_⟩
  have hmem : ∀ x : K, x ∈ kasamiDerivSet K k ↔ e.symm x ∈ kasamiDerivSet K (n - k) := fun x ↦ by
    rw [kasamiDerivSet_eq_image_pow hK hkn]; simp_rw [← he_apply]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ by simpa [← hux] using hu,
      fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
  let E : K × K × K ≃ K × K × K :=
    e.symm.toEquiv.prodCongr (e.symm.toEquiv.prodCongr e.symm.toEquiv)
  rw [kasamiTripleCount_def, kasamiTripleCount_def, coeffTripleCount_def, coeffTripleCount_def,
    ← Set.ncard_image_of_injective _ E.injective]
  congr 1; ext ⟨x, y, z⟩; constructor
  · rintro ⟨⟨a, b, c⟩, ⟨ha, hb, hc, heq⟩, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, hEq'⟩; rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
    exact ⟨(hmem a).mp ha, (hmem b).mp hb, (hmem c).mp hc,
      by simpa [map_add, map_mul] using congrArg e.symm heq⟩
  · rintro ⟨hx, hy, hz, heq⟩
    refine ⟨(e x, e y, e z), ⟨(hmem (e x)).mpr (by simpa using hx),
      (hmem (e y)).mpr (by simpa using hy), (hmem (e z)).mpr (by simpa using hz), ?_⟩, by simp [E]⟩
    simpa [map_add, map_mul] using congrArg e heq

/-! ### Average-forcing rigidity lemma -/

/-- Forcing from a conserved average and pointwise nonnegativity: if `s` is nonempty, `0 < Q`,
`N i = c + Z i / Q` with `0 ≤ Z i` for all `i ∈ s`, and the average of `N` over `s` equals `c`,
then `N i = c` and `Z i = 0` for every `i ∈ s`. -/
theorem eq_and_eq_zero_of_average_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {Q c : ℝ}
    (hQ : 0 < Q) {N Z : ι → ℝ} (hN : ∀ i ∈ s, N i = c + Z i / Q) (hZ : ∀ i ∈ s, 0 ≤ Z i)
    (havg : (s.card : ℝ)⁻¹ * ∑ i ∈ s, N i = c) : ∀ i ∈ s, N i = c ∧ Z i = 0 := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hsumN1 : ∑ i ∈ s, N i = (s.card : ℝ) * c := by
    simpa [← mul_assoc, mul_inv_cancel₀ hcard] using congrArg ((s.card : ℝ) * ·) havg
  have hsumN2 : ∑ i ∈ s, N i = (s.card : ℝ) * c + (∑ i ∈ s, Z i) / Q := by
    rw [Finset.sum_congr rfl hN, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_div]
  have hdiv0 : (∑ i ∈ s, Z i) / Q = 0 := by linarith
  have hZ0 : ∀ i ∈ s, Z i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hZ).mp ((div_eq_zero_iff.mp hdiv0).resolve_right hQ.ne')
  intro i hi; exact ⟨by rw [hN i hi, hZ0 i hi, zero_div, add_zero], hZ0 i hi⟩

end Papers.arxiv_2610_07905
