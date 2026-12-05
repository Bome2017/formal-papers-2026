module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Data.Real.Basic
public import Papers.arxiv_2609_40291.FriedrichsCriterion
public import Papers.arxiv_2609_40291.WordAlgebra

import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Permutation Word Algebra, Right `S_n`-Action, and First Eulerian Projector

This module formalizes the worked Lie/shuffle examples, permutation descent/ascent statistics,
multilinear word algebra, right `S_n`-action on words, and the first Eulerian projector
`eulerianProj` together with its canonical word-pairing adjoint `adjointEulerianProj` from
Section 4.1 and Appendix E.3 of `arXiv:2609.40291v1`, under standard Lean axioms:

- Worked three-letter Lie and shuffle polynomial examples `exampleP1`, `exampleP2`, `exampleP3`
  on `FreeAlgebra ℝ (Fin 3)` and their inner products against `a ⧢ bc`.
- Permutation ascent finset `ascentSet`, complementary partition of the `n - 1` adjacent positions
  with `Equiv.Perm.descentSet`, and the four worked `S_4` descent examples.
- Tuple words `wordOfTuple`, multilinear permutation words `wordOfPerm`, multilinear subspace
  `multilinearSubspace` with coordinate equivalence `multilinearEquiv`, and the right `S_n`-action
  `permRightAction` satisfying `permRightAction_mul`, `wordPairing_permRightAction`, and worked
  `S_3` examples.
- Signed Eulerian weight `eulerianWeight`, first Eulerian projector `eulerianProj`, word-pairing
  adjoint `adjointEulerianProj`, adjunction `wordPairing_adjointEulerianProj`, and worked `n = 2, 3`
  commutator evaluations (`eulerianProj_two` and `eulerianProj_three`).

## Main declarations

- `Papers.«arxiv-2609.40291».exampleP1`, `Papers.«arxiv-2609.40291».exampleP2`,
  `Papers.«arxiv-2609.40291».exampleP3`, `Papers.«arxiv-2609.40291».exampleP1_mem_lieSpan`,
  `Papers.«arxiv-2609.40291».exampleP2_not_mem_lieSpan`,
  `Papers.«arxiv-2609.40291».exampleP3_not_mem_lieSpan`.
- `Papers.«arxiv-2609.40291».ascentSet`, `Papers.«arxiv-2609.40291».disjoint_descentSet_ascentSet`,
  `Papers.«arxiv-2609.40291».descentCount_add_card_ascentSet`,
  `Papers.«arxiv-2609.40291».descent_examples_S4`.
- `Papers.«arxiv-2609.40291».wordOfTuple`, `Papers.«arxiv-2609.40291».wordOfPerm`,
  `Papers.«arxiv-2609.40291».multilinearSubspace`, `Papers.«arxiv-2609.40291».multilinearEquiv`,
  `Papers.«arxiv-2609.40291».permRightAction`, `Papers.«arxiv-2609.40291».permRightAction_mul`,
  `Papers.«arxiv-2609.40291».wordPairing_permRightAction`,
  `Papers.«arxiv-2609.40291».permRightAction_examples_S3`.
- `Papers.«arxiv-2609.40291».eulerianWeight`, `Papers.«arxiv-2609.40291».eulerianProj`,
  `Papers.«arxiv-2609.40291».adjointEulerianProj`,
  `Papers.«arxiv-2609.40291».wordPairing_adjointEulerianProj`,
  `Papers.«arxiv-2609.40291».eulerianProj_two`,
  `Papers.«arxiv-2609.40291».eulerianProj_three`.

## Source correspondence

- `arXiv:2609.40291v1`, Section 4 (`eq:PermDescentSet`, `eq:S4-descent-examples`,
  `eq:PermAscentSet`, `eq:P2`, `eq:PermRightAction`, `eq:PermutationAdjointScalarProduct`,
  `eq:e1-def`, `eq:AdjointEulerian1`, `eq:AdjointEulerian2`), and Appendix E.3
  (`sec:Dyson-Magnus-Eulerian`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open TensorProduct
open scoped TensorProduct BigOperators Papers.arxiv_2609_40291

private lemma freeAlgebra_lie_def {R A : Type*} [CommRing R] (x y : FreeAlgebra R A) :
    ⁅x, y⁆ = x * y - y * x := rfl

/-! ### Section 4.1 worked Lie and shuffle polynomial examples -/

/-- Worked three-letter Lie polynomial
`P₁ = (1/2) abc - (1/4) acb - (1/4) bac - (1/4) bca - (1/4) cab + (1/2) cba`
in `FreeAlgebra ℝ (Fin 3)` (`0, 1, 2` representing `a, b, c`). -/
noncomputable def exampleP1 : FreeAlgebra ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2) -
    (1 / 4 : ℝ) • (FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 2 * FreeAlgebra.ι ℝ 1) -
    (1 / 4 : ℝ) • (FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 2) -
    (1 / 4 : ℝ) • (FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2 * FreeAlgebra.ι ℝ 0) -
    (1 / 4 : ℝ) • (FreeAlgebra.ι ℝ 2 * FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 1) +
    (1 / 2 : ℝ) • (FreeAlgebra.ι ℝ 2 * FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 0)

/-- Definitional expansion of `exampleP1`. -/
lemma exampleP1_def :
    exampleP1 =
      (1 / 2 : ℝ) • (FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2) -
        (1 / 4 : ℝ) • (FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 2 * FreeAlgebra.ι ℝ 1) -
        (1 / 4 : ℝ) • (FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 2) -
        (1 / 4 : ℝ) • (FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2 * FreeAlgebra.ι ℝ 0) -
        (1 / 4 : ℝ) • (FreeAlgebra.ι ℝ 2 * FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 1) +
        (1 / 2 : ℝ) • (FreeAlgebra.ι ℝ 2 * FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 0) := by
  rfl

/-- Worked three-letter shuffle polynomial `P₂ = abc + bac + bca` in `FreeAlgebra ℝ (Fin 3)`. -/
noncomputable def exampleP2 : FreeAlgebra ℝ (Fin 3) :=
  FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2 +
    FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 2 +
    FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2 * FreeAlgebra.ι ℝ 0

/-- Definitional expansion of `exampleP2`. -/
lemma exampleP2_def :
    exampleP2 =
      FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2 +
        FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 2 +
        FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2 * FreeAlgebra.ι ℝ 0 := by
  rfl

/-- Worked three-letter polynomial `P₃ = abc - acb` in `FreeAlgebra ℝ (Fin 3)`. -/
noncomputable def exampleP3 : FreeAlgebra ℝ (Fin 3) :=
  FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2 -
    FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 2 * FreeAlgebra.ι ℝ 1

/-- Definitional expansion of `exampleP3`. -/
lemma exampleP3_def :
    exampleP3 =
      FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2 -
        FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 2 * FreeAlgebra.ι ℝ 1 := by
  rfl

/-- Nested commutator representation `P₁ = (1/4) [a, [b, c]] + (1/4) [c, [b, a]]`. -/
theorem exampleP1_eq_commutators :
    exampleP1 =
      (1 / 4 : ℝ) •
          ⁅FreeAlgebra.ι ℝ (0 : Fin 3), ⁅FreeAlgebra.ι ℝ (1 : Fin 3), FreeAlgebra.ι ℝ 2⁆⁆ +
        (1 / 4 : ℝ) •
          ⁅FreeAlgebra.ι ℝ (2 : Fin 3), ⁅FreeAlgebra.ι ℝ (1 : Fin 3), FreeAlgebra.ι ℝ 0⁆⁆ := by
  rw [exampleP1_def]
  simp only [freeAlgebra_lie_def, mul_sub, sub_mul, ← mul_assoc]
  module

/-- `exampleP1` belongs to the Lie polynomial subalgebra `lieSpan ℝ (Fin 3)`. -/
theorem exampleP1_mem_lieSpan : exampleP1 ∈ lieSpan ℝ (Fin 3) := by
  rw [exampleP1_eq_commutators]
  have hmem (i : Fin 3) : FreeAlgebra.ι ℝ i ∈ lieSpan ℝ (Fin 3) := by
    rw [lieSpan_def]; exact LieSubalgebra.subset_lieSpan (Set.mem_range_self i)
  exact (lieSpan ℝ (Fin 3)).add_mem
    ((lieSpan ℝ (Fin 3)).smul_mem _ ((lieSpan ℝ (Fin 3)).lie_mem (hmem 0)
      ((lieSpan ℝ (Fin 3)).lie_mem (hmem 1) (hmem 2))))
    ((lieSpan ℝ (Fin 3)).smul_mem _ ((lieSpan ℝ (Fin 3)).lie_mem (hmem 2)
      ((lieSpan ℝ (Fin 3)).lie_mem (hmem 1) (hmem 0))))

private lemma wordBasis_two {R A : Type*} [CommRing R] (a b : A) :
    FreeAlgebra.ι R a * FreeAlgebra.ι R b = wordBasis R (FreeMonoid.ofList [a, b]) := by
  have h : FreeMonoid.ofList [a, b] = FreeMonoid.of a * FreeMonoid.of b := rfl
  rw [h, wordBasis_mul, wordBasis_of, wordBasis_of]

private lemma wordBasis_three {R A : Type*} [CommRing R] (a b c : A) :
    FreeAlgebra.ι R a * FreeAlgebra.ι R b * FreeAlgebra.ι R c =
      wordBasis R (FreeMonoid.ofList [a, b, c]) := by
  have h : FreeMonoid.ofList [a, b, c] =
      FreeMonoid.of a * FreeMonoid.of b * FreeMonoid.of c := rfl
  rw [h, wordBasis_mul, wordBasis_mul, wordBasis_of, wordBasis_of, wordBasis_of]

private lemma wordPairing_wordBasis_eq_zero_of_length_ne {R A : Type*} [CommRing R]
    (u v : FreeMonoid A) (h : u.toList.length ≠ v.toList.length) :
    wordPairing (wordBasis R u) (wordBasis R v) = 0 := by
  classical
  rw [wordPairing_wordBasis_left, wordCoeff_wordBasis]
  exact ite_eq_right_iff.mpr fun huv ↦
    False.elim (h (congr_arg (List.length ∘ FreeMonoid.toList) huv).symm)

private lemma shuffleProduct_ι_mul_ι_ι {R A : Type*} [CommRing R] (a b c : A) :
    shuffleProduct (FreeAlgebra.ι R a) (FreeAlgebra.ι R b * FreeAlgebra.ι R c) =
      FreeAlgebra.ι R a * FreeAlgebra.ι R b * FreeAlgebra.ι R c +
        FreeAlgebra.ι R b * FreeAlgebra.ι R a * FreeAlgebra.ι R c +
        FreeAlgebra.ι R b * FreeAlgebra.ι R c * FreeAlgebra.ι R a := by
  classical
  refine wordCoeff_inj R fun w ↦ ?_
  rw [← wordPairing_wordBasis_left, ← wordPairing_wordBasis_left, wordPairing_shuffleProduct_eq]
  by_cases hlen : w.toList.length = 3
  · have hw : w = FreeMonoid.ofList w.toList := (FreeMonoid.ofList_toList w).symm
    rcases hL : w.toList with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, us⟩⟩⟩⟩
    · rw [hL] at hlen; cases hlen
    · rw [hL] at hlen; simp only [List.length_cons, List.length_nil] at hlen; omega
    · rw [hL] at hlen; simp only [List.length_cons, List.length_nil] at hlen; omega
    swap
    · rw [hL] at hlen; simp only [List.length_cons] at hlen; omega
    rw [hw, hL, ← wordBasis_three x y z, map_mul (shuffleCoprod R A),
      map_mul (shuffleCoprod R A), shuffleCoprod_ι, shuffleCoprod_ι, shuffleCoprod_ι]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      map_add, LinearMap.add_apply, tensorWordPairing_tmul]
    have h0_one (q : A) : wordPairing (1 : FreeAlgebra R A) (FreeAlgebra.ι R q) = 0 := by
      simpa using wordPairing_one_ι_mul (R := R) (1 : FreeAlgebra R A) q
    have h0_two (q₁ q₂ q₃ : A) :
        wordPairing (FreeAlgebra.ι R q₁ * FreeAlgebra.ι R q₂) (FreeAlgebra.ι R q₃) = 0 := by
      rw [wordBasis_two, ← wordBasis_of R q₃]
      exact wordPairing_wordBasis_eq_zero_of_length_ne _ _ (by simp)
    have h0_three (q₁ q₂ q₃ q₄ : A) :
        wordPairing (FreeAlgebra.ι R q₁ * FreeAlgebra.ι R q₂ * FreeAlgebra.ι R q₃)
          (FreeAlgebra.ι R q₄) = 0 := by
      rw [wordBasis_three, ← wordBasis_of R q₄]
      exact wordPairing_wordBasis_eq_zero_of_length_ne _ _ (by simp)
    rw [h0_one, h0_two, h0_two, h0_two, h0_three]
    simp only [zero_mul, add_zero, zero_add]
    have h1 (p q : A) : wordPairing (FreeAlgebra.ι R p) (FreeAlgebra.ι R q) =
        if p = q then 1 else 0 := by
      rw [← wordBasis_of R p, ← wordBasis_of R q, wordPairing_wordBasis_left, wordCoeff_wordBasis]
      simp [FreeMonoid.ext_iff, eq_comm]
    have h2 (p₁ p₂ q₁ q₂ : A) :
        wordPairing (FreeAlgebra.ι R p₁ * FreeAlgebra.ι R p₂)
          (FreeAlgebra.ι R q₁ * FreeAlgebra.ι R q₂) =
        (if p₁ = q₁ then (1 : R) else 0) * (if p₂ = q₂ then 1 else 0) := by
      rw [wordPairing_ι_mul_left, h1]; split_ifs <;> simp
    have h3 (p₁ p₂ p₃ q₁ q₂ q₃ : A) :
        wordPairing (FreeAlgebra.ι R p₁ * FreeAlgebra.ι R p₂ * FreeAlgebra.ι R p₃)
          (FreeAlgebra.ι R q₁ * FreeAlgebra.ι R q₂ * FreeAlgebra.ι R q₃) =
        (if p₁ = q₁ then (1 : R) else 0) * (if p₂ = q₂ then 1 else 0) *
          (if p₃ = q₃ then 1 else 0) := by
      rw [wordPairing_mul_ι_right, h2]; split_ifs <;> simp
    rw [h1, h1, h1, h2, h2, h2, h3, h3, h3]
    ring
  · rcases shuffleCoprod_wordBasis_length (R := R) w with ⟨L, hcop, hL⟩
    have h0L : tensorWordPairing (shuffleCoprod R A (wordBasis R w))
        (FreeAlgebra.ι R a ⊗ₜ[R] (FreeAlgebra.ι R b * FreeAlgebra.ι R c)) = 0 := by
      change (tensorWordPairing.flip
        (FreeAlgebra.ι R a ⊗ₜ[R] (FreeAlgebra.ι R b * FreeAlgebra.ι R c)))
        (shuffleCoprod R A (wordBasis R w)) = 0
      rw [hcop, map_list_sum]
      refine List.sum_eq_zero fun r hr ↦ ?_
      rcases List.mem_map.mp hr with ⟨t', ht', rfl⟩
      rcases List.mem_map.mp ht' with ⟨p, hp, rfl⟩
      have hpl := hL p hp
      change tensorWordPairing (wordBasis R p.1 ⊗ₜ[R] wordBasis R p.2) _ = 0
      rw [tensorWordPairing_tmul, ← wordBasis_of R a, wordBasis_two b c]
      by_cases hp1 : p.1.toList.length = 1
      · rw [wordPairing_wordBasis_eq_zero_of_length_ne p.2 _ (by simp; omega), mul_zero]
      · rw [wordPairing_wordBasis_eq_zero_of_length_ne p.1 _ (by simpa using hp1), zero_mul]
    rw [h0L, map_add, map_add, wordBasis_three, wordBasis_three, wordBasis_three,
      wordPairing_wordBasis_eq_zero_of_length_ne w _ (by simpa using hlen),
      wordPairing_wordBasis_eq_zero_of_length_ne w _ (by simpa using hlen),
      wordPairing_wordBasis_eq_zero_of_length_ne w _ (by simpa using hlen), add_zero, add_zero]

/-- Shuffle representation `P₂ = a ⧢ bc`. -/
theorem exampleP2_eq_shuffle :
    exampleP2 =
      shuffleProduct (FreeAlgebra.ι ℝ (0 : Fin 3))
        (FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2) := by
  rw [exampleP2_def, shuffleProduct_ι_mul_ι_ι]

/-- Inner product `⟨P₂, a ⧢ bc⟩ = 3`. -/
theorem wordPairing_exampleP2_shuffle :
    wordPairing exampleP2
      (shuffleProduct (FreeAlgebra.ι ℝ (0 : Fin 3))
        (FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2)) = 3 := by
  rw [← exampleP2_eq_shuffle, exampleP2_def]
  simp only [wordBasis_three, map_add, LinearMap.add_apply, wordPairing_wordBasis_left,
    wordCoeff_wordBasis, FreeMonoid.ext_iff]
  norm_num

/-- Inner product `⟨P₃, a ⧢ bc⟩ = 1`. -/
theorem wordPairing_exampleP3_shuffle :
    wordPairing exampleP3
      (shuffleProduct (FreeAlgebra.ι ℝ (0 : Fin 3))
        (FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2)) = 1 := by
  rw [← exampleP2_eq_shuffle, exampleP3_def, exampleP2_def]
  simp only [wordBasis_three, map_sub, map_add, LinearMap.sub_apply,
    wordPairing_wordBasis_left, wordCoeff_wordBasis, FreeMonoid.ext_iff]
  norm_num

/-- Inner product `⟨P₁, a ⧢ bc⟩ = 0`. -/
theorem wordPairing_exampleP1_shuffle :
    wordPairing exampleP1
      (shuffleProduct (FreeAlgebra.ι ℝ (0 : Fin 3))
        (FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2)) = 0 := by
  refine friedrichs_criterion exampleP1_mem_lieSpan (wordEpsilon_ι ℝ (Fin 3) 0) ?_
  rw [map_mul, wordEpsilon_ι, zero_mul]

/-- By Friedrichs' criterion, `exampleP2` is not a Lie polynomial. -/
theorem exampleP2_not_mem_lieSpan : exampleP2 ∉ lieSpan ℝ (Fin 3) := by
  intro hmem
  have h0 := friedrichs_criterion hmem (wordEpsilon_ι ℝ (Fin 3) 0)
    (by simp : wordEpsilon ℝ (Fin 3) (FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2) = 0)
  rw [wordPairing_exampleP2_shuffle] at h0
  norm_num at h0

/-- By Friedrichs' criterion, `exampleP3` is not a Lie polynomial. -/
theorem exampleP3_not_mem_lieSpan : exampleP3 ∉ lieSpan ℝ (Fin 3) := by
  intro hmem
  have h0 := friedrichs_criterion hmem (wordEpsilon_ι ℝ (Fin 3) 0)
    (by simp : wordEpsilon ℝ (Fin 3) (FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 2) = 0)
  rw [wordPairing_exampleP3_shuffle] at h0
  norm_num at h0

/-! ### Ascent sets, descent/ascent partition, and `S_4` worked examples -/

/-- Ascent finset `A(ρ) = {0, …, n - 2} \ D(ρ)` of `ρ : Equiv.Perm (Fin n)` (`eq:PermAscentSet`). -/
def ascentSet {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n) \ ρ.descentSet

lemma ascentSet_def {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    ascentSet ρ = (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n) \ ρ.descentSet := by
  rfl

/-- Membership in `ascentSet ρ` holds iff `i + 1 < n` and `ρ i < ρ (i + 1)`. -/
@[simp] lemma mem_ascentSet_iff {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ ascentSet ρ ↔ ∃ h : (i : ℕ) + 1 < n, ρ i < ρ ⟨(i : ℕ) + 1, h⟩ := by
  rw [ascentSet_def, Finset.mem_sdiff, Finset.mem_filter, and_iff_right (Finset.mem_univ i),
    Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
  constructor
  · rintro ⟨hlt, hnd⟩
    refine ⟨hlt, lt_of_le_of_ne (not_lt.mp fun h ↦ hnd ⟨hlt, h⟩) fun heq ↦ ?_⟩
    exact absurd (congr_arg Fin.val (ρ.injective heq)) (Nat.ne_of_lt (Nat.lt_succ_self i))
  · exact fun ⟨hlt, ha⟩ ↦ ⟨hlt, fun ⟨_, hd⟩ ↦ lt_asymm ha hd⟩

/-- The descent finset and ascent finset of `ρ` are disjoint. -/
theorem disjoint_descentSet_ascentSet {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    Disjoint ρ.descentSet (ascentSet ρ) := by
  rw [ascentSet_def]; exact Finset.disjoint_sdiff

/-- The union of `ρ.descentSet` and `ascentSet ρ` is the set of all `n - 1` adjacent positions. -/
theorem descentSet_union_ascentSet {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    ρ.descentSet ∪ ascentSet ρ = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n := by
  rw [ascentSet_def, Finset.union_sdiff_of_subset]
  intro i hi
  rcases (Equiv.Perm.isDescentAt_iff ρ i).mp ((Equiv.Perm.mem_descentSet_iff ρ i).mp hi) with
    ⟨hlt, _⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩

/-- Complementary cardinality identity `d(ρ) + |A(ρ)| = n - 1`. -/
theorem descentCount_add_card_ascentSet {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    ρ.descentCount + (ascentSet ρ).card = n - 1 := by
  rw [Equiv.Perm.descentCount_def,
    ← Finset.card_union_of_disjoint (disjoint_descentSet_ascentSet ρ),
    descentSet_union_ascentSet]
  rcases n with _ | m
  · simp
  · have hset : (Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) + 1 < m + 1) =
        (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m) := by
      ext i
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i), Finset.mem_erase,
        and_iff_left (Finset.mem_univ i), ne_eq, Fin.ext_iff, Fin.val_last]
      have hi := i.isLt; omega
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]

/-- Permutation `(2 3 4 1)` in one-line notation on `Fin 4` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 0`). -/
def permS4_2341 : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Permutation `(3 4 2 1)` in one-line notation on `Fin 4` (`0 ↦ 2, 1 ↦ 3, 2 ↦ 1, 3 ↦ 0`). -/
def permS4_3421 : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 1, 0]
  invFun := ![3, 2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Worked `S_4` descent examples (`1234`, `2341`, `3421`, `4321`) matching `eq:S4-descent-examples`
(with `0`-based adjacent indices `0, 1, 2` corresponding to `1, 2, 3`). -/
theorem descent_examples_S4 :
    (1 : Equiv.Perm (Fin 4)).descentSet = ∅ ∧
      (1 : Equiv.Perm (Fin 4)).descentCount = 0 ∧
      permS4_2341.descentSet = {2} ∧
      permS4_2341.descentCount = 1 ∧
      permS4_3421.descentSet = {1, 2} ∧
      permS4_3421.descentCount = 2 ∧
      (Fin.revPerm : Equiv.Perm (Fin 4)).descentSet = {0, 1, 2} ∧
      (Fin.revPerm : Equiv.Perm (Fin 4)).descentCount = 3 := by
  decide

/-! ### Tuple words, multilinear permutation words, and right `S_n`-action -/

/-- Word `u(0) u(1) … u(n - 1)` in `FreeAlgebra R A` associated to `u : Fin n → A`. -/
noncomputable def wordOfTuple (R : Type*) [CommRing R] {A : Type*} {n : ℕ}
    (u : Fin n → A) : FreeAlgebra R A :=
  wordBasis R (FreeMonoid.ofList (List.ofFn u))

lemma wordOfTuple_def (R : Type*) [CommRing R] {A : Type*} {n : ℕ} (u : Fin n → A) :
    wordOfTuple R u = wordBasis R (FreeMonoid.ofList (List.ofFn u)) := by
  rfl

@[simp] lemma wordOfTuple_zero (R : Type*) [CommRing R] {A : Type*} (u : Fin 0 → A) :
    wordOfTuple R u = 1 := by
  rw [wordOfTuple_def, List.ofFn_zero]; exact wordBasis_one R

lemma wordOfTuple_two (R : Type*) [CommRing R] {A : Type*} (a b : A) :
    wordOfTuple R ![a, b] = FreeAlgebra.ι R a * FreeAlgebra.ι R b := by
  rw [wordOfTuple_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact (wordBasis_two a b).symm

lemma wordOfTuple_three (R : Type*) [CommRing R] {A : Type*} (a b c : A) :
    wordOfTuple R ![a, b, c] =
      FreeAlgebra.ι R a * FreeAlgebra.ι R b * FreeAlgebra.ι R c := by
  rw [wordOfTuple_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact (wordBasis_three a b c).symm

/-- `wordOfTuple R u` is homogeneous of word degree `n`. -/
@[simp] lemma wordHomog_wordOfTuple (R : Type*) [CommRing R] {A : Type*} {n : ℕ}
    (m : ℕ) (u : Fin n → A) :
    wordHomog R m (wordOfTuple R u) = if n = m then wordOfTuple R u else 0 := by
  rw [wordOfTuple_def, wordHomog_wordBasis, FreeMonoid.toList_ofList, List.length_ofFn]

/-- Canonical pairing of two tuple words of the same length `n`. -/
@[simp] lemma wordPairing_wordOfTuple {R A : Type*} [CommRing R] [DecidableEq A] {n : ℕ}
    (u v : Fin n → A) :
    wordPairing (wordOfTuple R u) (wordOfTuple R v) = if u = v then 1 else 0 := by
  rw [wordOfTuple_def, wordOfTuple_def, wordPairing_wordBasis_left, wordCoeff_wordBasis]
  have hinj : FreeMonoid.ofList (List.ofFn v) = FreeMonoid.ofList (List.ofFn u) ↔ u = v := by
    rw [FreeMonoid.ext_iff, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
      List.ofFn_inj, eq_comm]
  simp [hinj]

/-- Counit of a non-empty tuple word vanishes. -/
lemma wordEpsilon_wordOfTuple (R : Type*) [CommRing R] {A : Type*} {n : ℕ} (hn : 1 ≤ n)
    (u : Fin n → A) : wordEpsilon R A (wordOfTuple R u) = 0 := by
  classical
  rw [wordOfTuple_def, wordEpsilon_wordBasis]
  refine ite_eq_right_iff.mpr fun h ↦ ?_
  have hl := congr_arg (List.length ∘ FreeMonoid.toList) h
  simp only [Function.comp_apply, List.length_ofFn, FreeMonoid.toList_one, List.length_nil] at hl
  omega

/-- Multilinear word `w_ρ = ρ(0) ρ(1) … ρ(n - 1)` in `FreeAlgebra R (Fin n)` associated to a
permutation `ρ : Equiv.Perm (Fin n)`. -/
noncomputable def wordOfPerm (R : Type*) [CommRing R] {n : ℕ}
    (ρ : Equiv.Perm (Fin n)) : FreeAlgebra R (Fin n) :=
  wordOfTuple R ρ

lemma wordOfPerm_def (R : Type*) [CommRing R] {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    wordOfPerm R ρ = wordOfTuple R ρ := by
  rfl

@[simp] lemma wordOfPerm_zero (R : Type*) [CommRing R] (ρ : Equiv.Perm (Fin 0)) :
    wordOfPerm R ρ = 1 :=
  wordOfTuple_zero R ρ

/-- Orthonormality of permutation words: `⟨w_ρ, w_σ⟩ = δ_{ρ, σ}`. -/
@[simp] theorem wordPairing_wordOfPerm {R : Type*} [CommRing R] {n : ℕ}
    (ρ σ : Equiv.Perm (Fin n)) :
    wordPairing (wordOfPerm R ρ) (wordOfPerm R σ) = if ρ = σ then 1 else 0 := by
  rw [wordOfPerm_def, wordOfPerm_def, wordPairing_wordOfTuple]; simp [DFunLike.coe_fn_eq]

/-- For `n ≥ 1`, every permutation word has vanishing constant term `ε(w_ρ) = 0`. -/
@[simp] theorem wordEpsilon_wordOfPerm (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (ρ : Equiv.Perm (Fin n)) : wordEpsilon R (Fin n) (wordOfPerm R ρ) = 0 :=
  wordEpsilon_wordOfTuple R hn ρ

/-- Multilinear word subspace `E_n ⊆ FreeAlgebra R (Fin n)` spanned by `{w_ρ | ρ ∈ S_n}`. -/
noncomputable def multilinearSubspace (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R (FreeAlgebra R (Fin n)) :=
  Submodule.span R (Set.range (wordOfPerm R (n := n)))

lemma multilinearSubspace_def (R : Type*) [CommRing R] (n : ℕ) :
    multilinearSubspace R n = Submodule.span R (Set.range (wordOfPerm R (n := n))) := by
  rfl

lemma wordOfPerm_mem_multilinearSubspace (R : Type*) [CommRing R] {n : ℕ}
    (ρ : Equiv.Perm (Fin n)) : wordOfPerm R ρ ∈ multilinearSubspace R n :=
  Submodule.subset_span ⟨ρ, rfl⟩

/-- Linear isomorphism `(S_n → R) ≃ₗ[R] E_n` identifying formal linear combinations of
permutations with multilinear polynomials (`eq:using-words-perms-interchangeably`). -/
noncomputable def multilinearEquiv (R : Type*) [CommRing R] (n : ℕ) :
    (Equiv.Perm (Fin n) → R) ≃ₗ[R] multilinearSubspace R n where
  toFun f := ⟨∑ ρ : Equiv.Perm (Fin n), f ρ • wordOfPerm R ρ,
    Submodule.sum_mem _ fun ρ _ ↦
      Submodule.smul_mem _ _ (wordOfPerm_mem_multilinearSubspace R ρ)⟩
  map_add' f g := by ext1; simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by ext1; simp [Finset.smul_sum, smul_smul]
  invFun P ρ := wordPairing (wordOfPerm R ρ) P.1
  left_inv f := by
    ext ρ
    simp only [map_sum, map_smul, wordPairing_wordOfPerm, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  right_inv := by
    rintro ⟨P, hP⟩; ext1; dsimp only
    rw [multilinearSubspace_def] at hP
    induction hP using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨σ, rfl⟩; simp [wordPairing_wordOfPerm]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]
    | smul c x _ hx => simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]

@[simp] lemma multilinearEquiv_apply_coe (R : Type*) [CommRing R] {n : ℕ}
    (f : Equiv.Perm (Fin n) → R) :
    ((multilinearEquiv R n f : multilinearSubspace R n) : FreeAlgebra R (Fin n)) =
      ∑ ρ : Equiv.Perm (Fin n), f ρ • wordOfPerm R ρ := by
  rfl

@[simp] lemma multilinearEquiv_symm_apply (R : Type*) [CommRing R] {n : ℕ}
    (P : multilinearSubspace R n) (ρ : Equiv.Perm (Fin n)) :
    (multilinearEquiv R n).symm P ρ = wordPairing (wordOfPerm R ρ) P.1 := by
  rfl

/-- Right action `X ↦ X ρ` of `ρ : Equiv.Perm (Fin n)` on `FreeAlgebra R A`, permuting positions
of length-`n` words via `(a₀ … a_{n-1}) ρ = a_{ρ(0)} … a_{ρ(n-1)}` and annihilating words of
length `≠ n` (`eq:PermRightAction`). -/
noncomputable def permRightAction (R : Type*) [CommRing R] {A : Type*} {n : ℕ}
    (ρ : Equiv.Perm (Fin n)) : FreeAlgebra R A →ₗ[R] FreeAlgebra R A :=
  (Finsupp.lsum R fun w : FreeMonoid A ↦
    LinearMap.id.smulRight
      (if h : w.toList.length = n then
        wordOfTuple R (fun i : Fin n ↦ w.toList[ρ i]'(by omega))
      else 0)).comp
    (freeAlgebraFinsupp R (A := A)).toLinearMap

lemma permRightAction_wordBasis (R : Type*) [CommRing R] {A : Type*} {n : ℕ}
    (ρ : Equiv.Perm (Fin n)) (w : FreeMonoid A) :
    permRightAction R ρ (wordBasis R w) =
      if h : w.toList.length = n then
        wordOfTuple R (fun i : Fin n ↦ w.toList[ρ i]'(by omega))
      else 0 := by
  simp [permRightAction]

/-- Right action of `ρ` on an `n`-tuple word sends `wordOfTuple R u` to `wordOfTuple R (u ∘ ρ)`. -/
@[simp] theorem permRightAction_wordOfTuple (R : Type*) [CommRing R] {A : Type*} {n : ℕ}
    (ρ : Equiv.Perm (Fin n)) (u : Fin n → A) :
    permRightAction R ρ (wordOfTuple R u) = wordOfTuple R (u ∘ ρ) := by
  rw [wordOfTuple_def, permRightAction_wordBasis]
  have hlen : (FreeMonoid.ofList (List.ofFn u)).toList.length = n := by simp
  rw [dite_eq_left hlen]; congr 1; ext i; simp

/-- Right action of `ρ` on a permutation word satisfies `(w_σ) ρ = w_{σ * ρ}`. -/
@[simp] theorem permRightAction_wordOfPerm (R : Type*) [CommRing R] {n : ℕ}
    (σ ρ : Equiv.Perm (Fin n)) :
    permRightAction R ρ (wordOfPerm R σ) = wordOfPerm R (σ * ρ) := by
  rw [wordOfPerm_def, permRightAction_wordOfTuple, wordOfPerm_def]; rfl

/-- Acting by `1 : Equiv.Perm (Fin n)` coincides with the degree-`n` projection `wordHomog R n`. -/
@[simp] theorem permRightAction_one (R : Type*) [CommRing R] {A : Type*} (n : ℕ)
    (X : FreeAlgebra R A) :
    permRightAction R (1 : Equiv.Perm (Fin n)) X = wordHomog R n X := by
  rw [eq_sum_wordBasis R X, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, map_smul, permRightAction_wordBasis, wordHomog_wordBasis]; congr 1
  by_cases h : w.toList.length = n
  · rw [dite_eq_left h, ite_eq_left_iff.mpr fun hc ↦ absurd h hc, wordOfTuple_def]
    congr 1; apply FreeMonoid.ext; rw [FreeMonoid.toList_ofList]; subst h; simp
  · rw [dite_eq_right h, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- Right-action composition law `(X ρ₁) ρ₂ = X (ρ₁ * ρ₂)` (Footnote 9). -/
theorem permRightAction_mul (R : Type*) [CommRing R] {A : Type*} {n : ℕ}
    (ρ₁ ρ₂ : Equiv.Perm (Fin n)) (X : FreeAlgebra R A) :
    permRightAction R ρ₂ (permRightAction R ρ₁ X) = permRightAction R (ρ₁ * ρ₂) X := by
  rw [eq_sum_wordBasis R X, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, map_smul, map_smul]; congr 1
  rw [permRightAction_wordBasis, permRightAction_wordBasis]
  by_cases h : w.toList.length = n
  · rw [dite_eq_left h, dite_eq_left h, permRightAction_wordOfTuple]; rfl
  · rw [dite_eq_right h, dite_eq_right h, map_zero]

/-- Adjointness of `permRightAction` with respect to the canonical word pairing:
`⟨X, Y ρ⟩ = ⟨X ρ⁻¹, Y⟩` (`eq:PermutationAdjointScalarProduct`). -/
theorem wordPairing_permRightAction {R A : Type*} [CommRing R] {n : ℕ}
    (ρ : Equiv.Perm (Fin n)) (X Y : FreeAlgebra R A) :
    wordPairing X (permRightAction R ρ Y) = wordPairing (permRightAction R ρ⁻¹ X) Y := by
  classical
  have hword (u v : FreeMonoid A) :
      wordPairing (wordBasis R u) (permRightAction R ρ (wordBasis R v)) =
        wordPairing (permRightAction R ρ⁻¹ (wordBasis R u)) (wordBasis R v) := by
    rw [permRightAction_wordBasis, permRightAction_wordBasis]
    by_cases hu : u.toList.length = n <;> by_cases hv : v.toList.length = n
    · rw [dite_eq_left hv, dite_eq_left hu]
      have hu_eq : wordBasis R u = wordOfTuple R (fun i : Fin n ↦ u.toList[i]'(by omega)) := by
        have h1 := permRightAction_wordBasis R (1 : Equiv.Perm (Fin n)) u
        rw [dite_eq_left hu, permRightAction_one, wordHomog_wordBasis,
          ite_eq_left_iff.mpr fun hc ↦ absurd hu hc] at h1
        exact h1
      have hv_eq : wordBasis R v = wordOfTuple R (fun i : Fin n ↦ v.toList[i]'(by omega)) := by
        have h1 := permRightAction_wordBasis R (1 : Equiv.Perm (Fin n)) v
        rw [dite_eq_left hv, permRightAction_one, wordHomog_wordBasis,
          ite_eq_left_iff.mpr fun hc ↦ absurd hv hc] at h1
        exact h1
      rw [hu_eq, hv_eq, wordPairing_wordOfTuple, wordPairing_wordOfTuple]
      have heq : (fun i : Fin n ↦ u.toList[i]'(by omega)) =
          (fun i : Fin n ↦ v.toList[ρ i]'(by omega)) ↔
          (fun i : Fin n ↦ u.toList[ρ⁻¹ i]'(by omega)) =
          (fun i : Fin n ↦ v.toList[i]'(by omega)) :=
        ⟨fun h ↦ funext fun i ↦ by simpa using congr_fun h (ρ⁻¹ i),
          fun h ↦ funext fun i ↦ by simpa using congr_fun h (ρ i)⟩
      rw [if_congr heq rfl rfl]
    · rw [dite_eq_right hv, dite_eq_left hu, map_zero, wordOfTuple_def]
      exact (wordPairing_wordBasis_eq_zero_of_length_ne _ v (by simpa using Ne.symm hv)).symm
    · rw [dite_eq_left hv, dite_eq_right hu, map_zero, LinearMap.zero_apply, wordOfTuple_def]
      exact wordPairing_wordBasis_eq_zero_of_length_ne u _ (by simpa using hu)
    · rw [dite_eq_right hv, dite_eq_right hu, map_zero, map_zero, LinearMap.zero_apply]
  rw [eq_sum_wordBasis R X, eq_sum_wordBasis R Y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [hword v u]

/-- Permutation `(2 3 1)` in one-line notation on `Fin 3` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`). -/
def permS3_231 : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Permutation `(3 1 2)` in one-line notation on `Fin 3` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`). -/
def permS3_312 : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Worked `S_3` right-action and inverse examples on `abc` (`lines 2170`, `2183–2186`). -/
theorem permRightAction_examples_S3 {R A : Type*} [CommRing R] (a b c : A) :
    permRightAction R (Fin.revPerm : Equiv.Perm (Fin 3))
        (FreeAlgebra.ι R a * FreeAlgebra.ι R b * FreeAlgebra.ι R c) =
      FreeAlgebra.ι R c * FreeAlgebra.ι R b * FreeAlgebra.ι R a ∧
    permRightAction R permS3_231
        (FreeAlgebra.ι R a * FreeAlgebra.ι R b * FreeAlgebra.ι R c) =
      FreeAlgebra.ι R b * FreeAlgebra.ι R c * FreeAlgebra.ι R a ∧
    permRightAction R permS3_312
        (FreeAlgebra.ι R a * FreeAlgebra.ι R b * FreeAlgebra.ι R c) =
      FreeAlgebra.ι R c * FreeAlgebra.ι R a * FreeAlgebra.ι R b ∧
    (Fin.revPerm : Equiv.Perm (Fin 3))⁻¹ = Fin.revPerm ∧
    permS3_231⁻¹ = permS3_312 ∧
    permRightAction R permS3_231⁻¹
        (FreeAlgebra.ι R a * FreeAlgebra.ι R b * FreeAlgebra.ι R c) =
      FreeAlgebra.ι R c * FreeAlgebra.ι R a * FreeAlgebra.ι R b := by
  have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin 3))⁻¹ = Fin.revPerm := by decide
  have h231_inv : permS3_231⁻¹ = permS3_312 := by decide
  have habc : FreeAlgebra.ι R a * FreeAlgebra.ι R b * FreeAlgebra.ι R c =
      wordOfTuple R ![a, b, c] := (wordOfTuple_three R a b c).symm
  have h1 : permRightAction R (Fin.revPerm : Equiv.Perm (Fin 3)) (wordOfTuple R ![a, b, c]) =
      wordOfTuple R ![c, b, a] := by
    rw [permRightAction_wordOfTuple]; congr 1; ext i; fin_cases i <;> rfl
  have h2 : permRightAction R permS3_231 (wordOfTuple R ![a, b, c]) =
      wordOfTuple R ![b, c, a] := by
    rw [permRightAction_wordOfTuple]; congr 1; ext i; fin_cases i <;> rfl
  have h3 : permRightAction R permS3_312 (wordOfTuple R ![a, b, c]) =
      wordOfTuple R ![c, a, b] := by
    rw [permRightAction_wordOfTuple]; congr 1; ext i; fin_cases i <;> rfl
  rw [habc, h1, h2, h3, h231_inv, h3, wordOfTuple_three, wordOfTuple_three, wordOfTuple_three]
  exact ⟨rfl, rfl, rfl, hrev_inv, rfl, rfl⟩

/-! ### First Eulerian projector and adjoint projector -/

/-- Signed chain-Murua weight `(-1)^d / (n * choose (n - 1) d)` of a permutation on `n` letters
with `d` descents (`eq:e1-def`, `eq:AdjointEulerian2`). -/
noncomputable def eulerianWeight (R : Type*) [Field R] [CharZero R] (n d : ℕ) : R :=
  Rat.castHom R ((-1 : ℚ) ^ d / ((n : ℚ) * (Nat.choose (n - 1) d : ℚ)))

lemma eulerianWeight_def (R : Type*) [Field R] [CharZero R] (n d : ℕ) :
    eulerianWeight R n d = (-1 : R) ^ d / ((n : R) * (Nat.choose (n - 1) d : R)) := by
  change Rat.castHom R ((-1 : ℚ) ^ d / ((n : ℚ) * (Nat.choose (n - 1) d : ℚ))) = _
  simp only [map_div₀, map_pow, map_neg, map_one, map_mul, map_natCast]

@[simp] lemma eulerianWeight_one_zero (R : Type*) [Field R] [CharZero R] :
    eulerianWeight R 1 0 = 1 := by
  rw [eulerianWeight_def]; simp

/-- Homogeneous degree-`n` component of the first Eulerian projector `π₁`. -/
noncomputable def eulerianProjHomog (R A : Type*) [Field R] [CharZero R] (n : ℕ) :
    FreeAlgebra R A →ₗ[R] FreeAlgebra R A :=
  if n = 0 then 0
  else ∑ ρ : Equiv.Perm (Fin n), eulerianWeight R n ρ.descentCount • permRightAction R ρ

lemma eulerianProjHomog_def (R A : Type*) [Field R] [CharZero R] (n : ℕ) :
    eulerianProjHomog R A n =
      if n = 0 then 0
      else ∑ ρ : Equiv.Perm (Fin n),
        eulerianWeight R n ρ.descentCount • permRightAction R ρ := by
  rfl

/-- Homogeneous degree-`n` component of the adjoint first Eulerian projector `π₁*`
(`eq:AdjointEulerian1`, `eq:AdjointEulerian2`). -/
noncomputable def adjointEulerianProjHomog (R A : Type*) [Field R] [CharZero R] (n : ℕ) :
    FreeAlgebra R A →ₗ[R] FreeAlgebra R A :=
  if n = 0 then 0
  else ∑ ρ : Equiv.Perm (Fin n), eulerianWeight R n ρ.descentCount • permRightAction R ρ⁻¹

lemma adjointEulerianProjHomog_def (R A : Type*) [Field R] [CharZero R] (n : ℕ) :
    adjointEulerianProjHomog R A n =
      if n = 0 then 0
      else ∑ ρ : Equiv.Perm (Fin n),
        eulerianWeight R n ρ.descentCount • permRightAction R ρ⁻¹ := by
  rfl

private lemma permRightAction_eq_zero_of_maxWordLen_lt {R A : Type*} [CommRing R] {n : ℕ}
    (ρ : Equiv.Perm (Fin n)) (P : FreeAlgebra R A) (hP : maxWordLen P < n) :
    permRightAction R ρ P = 0 := by
  rw [eq_sum_wordBasis R P, map_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hne : w.toList.length ≠ n := Nat.ne_of_lt (lt_of_le_of_lt (length_le_maxWordLen hw) hP)
  rw [map_smul, permRightAction_wordBasis, dite_eq_right hne, smul_zero]

private lemma eulerianProjHomog_eq_zero_of_maxWordLen_lt {R A : Type*} [Field R] [CharZero R]
    (P : FreeAlgebra R A) {n : ℕ} (hP : maxWordLen P < n) :
    eulerianProjHomog R A n P = 0 := by
  rw [eulerianProjHomog_def]; split_ifs
  · rfl
  · simp [permRightAction_eq_zero_of_maxWordLen_lt _ P hP]

private lemma adjointEulerianProjHomog_eq_zero_of_maxWordLen_lt {R A : Type*} [Field R]
    [CharZero R] (P : FreeAlgebra R A) {n : ℕ} (hP : maxWordLen P < n) :
    adjointEulerianProjHomog R A n P = 0 := by
  rw [adjointEulerianProjHomog_def]; split_ifs
  · rfl
  · simp [permRightAction_eq_zero_of_maxWordLen_lt _ P hP]

/-- Maximum word length of a single monomial `wordBasis R w` is at most `w.toList.length`. -/
lemma maxWordLen_wordBasis_le {R A : Type*} [CommRing R] (w : FreeMonoid A) :
    maxWordLen (wordBasis R w) ≤ w.toList.length := by
  classical
  refine maxWordLen_le_iff.mpr fun u hu ↦ ?_
  rw [freeAlgebraFinsupp_wordBasis] at hu
  rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hu) with rfl
  exact le_rfl

private lemma gradedWordSum_eq_of_le {R A : Type*} [CommRing R]
    (F : ℕ → FreeAlgebra R A →ₗ[R] FreeAlgebra R A)
    (hvan : ∀ X n, maxWordLen X < n → F n X = 0)
    (X : FreeAlgebra R A) {N : ℕ} (hN : maxWordLen X ≤ N) :
    (∑ n ∈ Finset.Icc 1 (maxWordLen X), F n X) = ∑ n ∈ Finset.Icc 1 N, F n X := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun n hnN hn ↦ ?_
  rw [Finset.mem_Icc] at hnN
  simp only [Finset.mem_Icc, not_and, not_le] at hn
  exact hvan X n (hn hnN.1)

private lemma gradedWordSum_add {R A : Type*} [CommRing R]
    (F : ℕ → FreeAlgebra R A →ₗ[R] FreeAlgebra R A)
    (hvan : ∀ X n, maxWordLen X < n → F n X = 0) (P Q : FreeAlgebra R A) :
    (∑ n ∈ Finset.Icc 1 (maxWordLen (P + Q)), F n (P + Q)) =
      (∑ n ∈ Finset.Icc 1 (maxWordLen P), F n P) +
        ∑ n ∈ Finset.Icc 1 (maxWordLen Q), F n Q := by
  classical
  have hadd : maxWordLen (P + Q) ≤ max (maxWordLen P) (maxWordLen Q) := by
    refine maxWordLen_le_iff.mpr fun w hw ↦ ?_
    rw [map_add] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with hwP | hwQ
    · exact (length_le_maxWordLen hwP).trans (le_max_left _ _)
    · exact (length_le_maxWordLen hwQ).trans (le_max_right _ _)
  rw [gradedWordSum_eq_of_le F hvan P (le_max_left _ _),
    gradedWordSum_eq_of_le F hvan Q (le_max_right _ _),
    gradedWordSum_eq_of_le F hvan (P + Q) hadd, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ map_add (F n) P Q

private lemma gradedWordSum_smul {R A : Type*} [CommRing R]
    (F : ℕ → FreeAlgebra R A →ₗ[R] FreeAlgebra R A)
    (hvan : ∀ X n, maxWordLen X < n → F n X = 0) (c : R) (P : FreeAlgebra R A) :
    (∑ n ∈ Finset.Icc 1 (maxWordLen (c • P)), F n (c • P)) =
      c • ∑ n ∈ Finset.Icc 1 (maxWordLen P), F n P := by
  have hsmul : maxWordLen (c • P) ≤ maxWordLen P := by
    refine maxWordLen_le_iff.mpr fun w hw ↦ length_le_maxWordLen ?_
    rw [map_smul] at hw; exact Finsupp.support_smul hw
  rw [gradedWordSum_eq_of_le F hvan (c • P) hsmul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ map_smul (F n) c P

/-- First Eulerian projector `π₁ : FreeAlgebra R A →ₗ[R] FreeAlgebra R A` (`eq:e1-def`). -/
noncomputable def eulerianProj {R A : Type*} [Field R] [CharZero R] :
    FreeAlgebra R A →ₗ[R] FreeAlgebra R A where
  toFun P := ∑ n ∈ Finset.Icc 1 (maxWordLen P), eulerianProjHomog R A n P
  map_add' := gradedWordSum_add _ fun X _ h ↦ eulerianProjHomog_eq_zero_of_maxWordLen_lt X h
  map_smul' c P := by
    simpa using gradedWordSum_smul _
      (fun X _ h ↦ eulerianProjHomog_eq_zero_of_maxWordLen_lt X h) c P

lemma eulerianProj_apply {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A) :
    eulerianProj P = ∑ n ∈ Finset.Icc 1 (maxWordLen P), eulerianProjHomog R A n P := by
  rfl

lemma eulerianProj_eq_sum_of_le {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A)
    {N : ℕ} (hN : maxWordLen P ≤ N) :
    eulerianProj P = ∑ n ∈ Finset.Icc 1 N, eulerianProjHomog R A n P :=
  gradedWordSum_eq_of_le _ (fun X _ h ↦ eulerianProjHomog_eq_zero_of_maxWordLen_lt X h) P hN

/-- Adjoint first Eulerian projector `π₁* : FreeAlgebra R A →ₗ[R] FreeAlgebra R A`
(`eq:AdjointEulerian1`, `eq:AdjointEulerian2`). -/
noncomputable def adjointEulerianProj {R A : Type*} [Field R] [CharZero R] :
    FreeAlgebra R A →ₗ[R] FreeAlgebra R A where
  toFun P := ∑ n ∈ Finset.Icc 1 (maxWordLen P), adjointEulerianProjHomog R A n P
  map_add' :=
    gradedWordSum_add _ fun X _ h ↦ adjointEulerianProjHomog_eq_zero_of_maxWordLen_lt X h
  map_smul' c P := by
    simpa using gradedWordSum_smul _
      (fun X _ h ↦ adjointEulerianProjHomog_eq_zero_of_maxWordLen_lt X h) c P

lemma adjointEulerianProj_apply {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A) :
    adjointEulerianProj P =
      ∑ n ∈ Finset.Icc 1 (maxWordLen P), adjointEulerianProjHomog R A n P := by
  rfl

lemma adjointEulerianProj_eq_sum_of_le {R A : Type*} [Field R] [CharZero R]
    (P : FreeAlgebra R A) {N : ℕ} (hN : maxWordLen P ≤ N) :
    adjointEulerianProj P = ∑ n ∈ Finset.Icc 1 N, adjointEulerianProjHomog R A n P :=
  gradedWordSum_eq_of_le _
    (fun X _ h ↦ adjointEulerianProjHomog_eq_zero_of_maxWordLen_lt X h) P hN

@[simp] lemma eulerianProj_one {R A : Type*} [Field R] [CharZero R] :
    eulerianProj (1 : FreeAlgebra R A) = 0 := by
  rw [← wordBasis_one R, eulerianProj_eq_sum_of_le _ (maxWordLen_wordBasis_le _)]; simp

@[simp] lemma adjointEulerianProj_one {R A : Type*} [Field R] [CharZero R] :
    adjointEulerianProj (1 : FreeAlgebra R A) = 0 := by
  rw [← wordBasis_one R, adjointEulerianProj_eq_sum_of_le _ (maxWordLen_wordBasis_le _)]; simp

private lemma permRightAction_wordOfTuple_of_ne (R : Type*) [CommRing R] {A : Type*} {n m : ℕ}
    (hnm : n ≠ m) (ρ : Equiv.Perm (Fin m)) (u : Fin n → A) :
    permRightAction R ρ (wordOfTuple R u) = 0 := by
  rw [wordOfTuple_def, permRightAction_wordBasis]
  exact dite_eq_right (by simpa using hnm)

/-- Action of `eulerianProj` on a non-empty tuple word (`n ≥ 1`). -/
@[simp] theorem eulerianProj_wordOfTuple {R A : Type*} [Field R] [CharZero R] {n : ℕ}
    (hn : 1 ≤ n) (u : Fin n → A) :
    eulerianProj (wordOfTuple R u) =
      ∑ ρ : Equiv.Perm (Fin n), eulerianWeight R n ρ.descentCount • wordOfTuple R (u ∘ ρ) := by
  have hle : maxWordLen (wordOfTuple R u) ≤ n := by
    rw [wordOfTuple_def]; exact (maxWordLen_wordBasis_le (R := R) _).trans_eq (by simp)
  rw [eulerianProj_eq_sum_of_le _ hle,
    Finset.sum_eq_single_of_mem n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)]
  · rw [eulerianProjHomog_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
    simp [LinearMap.sum_apply]
  · intro m _ hmn; rw [eulerianProjHomog_def]; split_ifs
    · rfl
    · simp [LinearMap.sum_apply, permRightAction_wordOfTuple_of_ne R hmn.symm]

/-- Action of `adjointEulerianProj` on a non-empty tuple word (`n ≥ 1`). -/
@[simp] theorem adjointEulerianProj_wordOfTuple {R A : Type*} [Field R] [CharZero R] {n : ℕ}
    (hn : 1 ≤ n) (u : Fin n → A) :
    adjointEulerianProj (wordOfTuple R u) =
      ∑ ρ : Equiv.Perm (Fin n),
        eulerianWeight R n ρ.descentCount • wordOfTuple R (u ∘ ⇑ρ⁻¹) := by
  have hle : maxWordLen (wordOfTuple R u) ≤ n := by
    rw [wordOfTuple_def]; exact (maxWordLen_wordBasis_le (R := R) _).trans_eq (by simp)
  rw [adjointEulerianProj_eq_sum_of_le _ hle,
    Finset.sum_eq_single_of_mem n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)]
  · rw [adjointEulerianProjHomog_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
    simp [LinearMap.sum_apply]
  · intro m _ hmn; rw [adjointEulerianProjHomog_def]; split_ifs
    · rfl
    · simp [LinearMap.sum_apply, permRightAction_wordOfTuple_of_ne R hmn.symm]

/-- Action of `eulerianProj` on a permutation word (`n ≥ 1`). -/
@[simp] theorem eulerianProj_wordOfPerm {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    eulerianProj (wordOfPerm R σ) =
      ∑ ρ : Equiv.Perm (Fin n), eulerianWeight R n ρ.descentCount • wordOfPerm R (σ * ρ) := by
  rw [wordOfPerm_def, eulerianProj_wordOfTuple hn]; rfl

/-- Action of `adjointEulerianProj` on a permutation word (`n ≥ 1`). -/
@[simp] theorem adjointEulerianProj_wordOfPerm {R : Type*} [Field R] [CharZero R] {n : ℕ}
    (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    adjointEulerianProj (wordOfPerm R σ) =
      ∑ ρ : Equiv.Perm (Fin n),
        eulerianWeight R n ρ.descentCount • wordOfPerm R (σ * ρ⁻¹) := by
  rw [wordOfPerm_def, adjointEulerianProj_wordOfTuple hn]; rfl

/-- Canonical word-pairing adjunction `⟨X, π₁*(Y)⟩ = ⟨π₁(X), Y⟩`. -/
theorem wordPairing_adjointEulerianProj {R A : Type*} [Field R] [CharZero R]
    (X Y : FreeAlgebra R A) :
    wordPairing X (adjointEulerianProj Y) = wordPairing (eulerianProj X) Y := by
  let N := max (maxWordLen X) (maxWordLen Y)
  rw [adjointEulerianProj_eq_sum_of_le Y (le_max_right _ _ : maxWordLen Y ≤ N),
    eulerianProj_eq_sum_of_le X (le_max_left _ _ : maxWordLen X ≤ N),
    map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hn0 : n ≠ 0 := by omega
  rw [adjointEulerianProjHomog_def, eulerianProjHomog_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hn0,
    ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun ρ _ ↦ by rw [wordPairing_permRightAction, inv_inv]

/-- Worked length-`2` evaluation `π₁(a b) = (1/2) [a, b]` (`line 2217`). -/
theorem eulerianProj_two {R A : Type*} [Field R] [CharZero R] (a b : A) :
    eulerianProj (FreeAlgebra.ι R a * FreeAlgebra.ι R b) =
      (1 / 2 : R) • ⁅FreeAlgebra.ι R a, FreeAlgebra.ι R b⁆ := by
  rw [← wordOfTuple_two R a b, eulerianProj_wordOfTuple (by omega : 1 ≤ 2),
    ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Finset.univ_unique, Finset.sum_singleton,
    Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1]
  have hd0 : (Equiv.Perm.decomposeFin.symm ((0 : Fin 2), (1 : Equiv.Perm (Fin 1)))).descentCount =
      0 := by decide
  have hd1 : (Equiv.Perm.decomposeFin.symm ((1 : Fin 2), (1 : Equiv.Perm (Fin 1)))).descentCount =
      1 := by decide
  have ht0 : ![a, b] ∘ Equiv.Perm.decomposeFin.symm ((0 : Fin 2), (1 : Equiv.Perm (Fin 1))) =
      ![a, b] := by ext i; fin_cases i <;> rfl
  have ht1 : ![a, b] ∘ Equiv.Perm.decomposeFin.symm ((1 : Fin 2), (1 : Equiv.Perm (Fin 1))) =
      ![b, a] := by ext i; fin_cases i <;> rfl
  rw [hd0, hd1, ht0, ht1, wordOfTuple_two, wordOfTuple_two, eulerianWeight_def, eulerianWeight_def,
    freeAlgebra_lie_def]
  have hw0 : (-1 : R) ^ 0 / (((2 : ℕ) : R) * (Nat.choose (2 - 1) 0 : R)) = 1 / 2 := by norm_num
  have hw1 : (-1 : R) ^ 1 / (((2 : ℕ) : R) * (Nat.choose (2 - 1) 1 : R)) = -(1 / 2) := by norm_num
  rw [hw0, hw1]; module

/-- Worked length-`3` evaluation `π₁(a b c) = (1/6) ([a, [b, c]] + [[a, b], c])` (`line 2226`). -/
theorem eulerianProj_three {R A : Type*} [Field R] [CharZero R] (a b c : A) :
    eulerianProj (FreeAlgebra.ι R a * FreeAlgebra.ι R b * FreeAlgebra.ι R c) =
      (1 / 6 : R) •
        (⁅FreeAlgebra.ι R a, ⁅FreeAlgebra.ι R b, FreeAlgebra.ι R c⁆⁆ +
          ⁅⁅FreeAlgebra.ι R a, FreeAlgebra.ι R b⁆, FreeAlgebra.ι R c⁆) := by
  rw [← wordOfTuple_three R a b c, eulerianProj_wordOfTuple (by omega : 1 ≤ 3),
    ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton,
    Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1]
  let mkP (i : Fin 3) (j : Fin 2) : Equiv.Perm (Fin 3) :=
    Equiv.Perm.decomposeFin.symm (i, Equiv.Perm.decomposeFin.symm (j, 1))
  have hd : (mkP 0 0).descentCount = 0 ∧ (mkP 0 1).descentCount = 1 ∧
      (mkP 1 0).descentCount = 1 ∧ (mkP 1 1).descentCount = 1 ∧
      (mkP 2 0).descentCount = 2 ∧ (mkP 2 1).descentCount = 1 := by decide
  have ht00 : ![a, b, c] ∘ mkP 0 0 = ![a, b, c] := by ext i; fin_cases i <;> rfl
  have ht01 : ![a, b, c] ∘ mkP 0 1 = ![a, c, b] := by ext i; fin_cases i <;> rfl
  have ht10 : ![a, b, c] ∘ mkP 1 0 = ![b, a, c] := by ext i; fin_cases i <;> rfl
  have ht11 : ![a, b, c] ∘ mkP 1 1 = ![b, c, a] := by ext i; fin_cases i <;> rfl
  have ht20 : ![a, b, c] ∘ mkP 2 0 = ![c, b, a] := by ext i; fin_cases i <;> rfl
  have ht21 : ![a, b, c] ∘ mkP 2 1 = ![c, a, b] := by ext i; fin_cases i <;> rfl
  change eulerianWeight R 3 (mkP 0 0).descentCount • wordOfTuple R (![a, b, c] ∘ mkP 0 0) +
      eulerianWeight R 3 (mkP 0 1).descentCount • wordOfTuple R (![a, b, c] ∘ mkP 0 1) +
      (eulerianWeight R 3 (mkP 1 0).descentCount • wordOfTuple R (![a, b, c] ∘ mkP 1 0) +
        eulerianWeight R 3 (mkP 1 1).descentCount • wordOfTuple R (![a, b, c] ∘ mkP 1 1)) +
      (eulerianWeight R 3 (mkP 2 0).descentCount • wordOfTuple R (![a, b, c] ∘ mkP 2 0) +
        eulerianWeight R 3 (mkP 2 1).descentCount • wordOfTuple R (![a, b, c] ∘ mkP 2 1)) = _
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2,
    ht00, ht01, ht10, ht11, ht20, ht21]
  simp only [wordOfTuple_three, eulerianWeight_def, freeAlgebra_lie_def, mul_sub, sub_mul,
    ← mul_assoc]
  have hw0 : (-1 : R) ^ 0 / (((3 : ℕ) : R) * (Nat.choose (3 - 1) 0 : R)) = 1 / 3 := by norm_num
  have hw1 : (-1 : R) ^ 1 / (((3 : ℕ) : R) * (Nat.choose (3 - 1) 1 : R)) = -(1 / 6) := by norm_num
  have hw2 : (-1 : R) ^ 2 / (((3 : ℕ) : R) * (Nat.choose (3 - 1) 2 : R)) = 1 / 3 := by norm_num
  rw [hw0, hw1, hw2]; module

end Papers.arxiv_2609_40291
