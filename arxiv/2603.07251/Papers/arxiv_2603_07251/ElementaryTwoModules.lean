module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Paul, Shameek Paul, "$\{\pm
   1\}$-weighted zero-sum constants", arXiv:2603.07251 (v1), https://arxiv.org/abs/2603.07251.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.Olson
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2603_07251.UpperBounds

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Section 4: Zero-Sum Constants over $\mathbb{Z}/2\mathbb{Z}$ and Elementary $2$-Modules

This module formalizes in Lean with standard Lean axioms Section 4 of Krishnendu Paul and
Shameek Paul, *$\{\pm 1\}$-weighted zero-sum constants* (`arXiv:2603.07251v1`), together with the
Erratum 4 counterexample for the trivial $\mathbb{Z}/2\mathbb{Z}$-module and the repaired proof of
Theorem 4.2 for nontrivial finite $\mathbb{Z}/2\mathbb{Z}$-modules.

## Main declarations

- **Weight reduction & Observation 4.1**:
  `zmodTwo_pmOne_eq_singleton_one`, `isDoublyWeightedZeroSum_zmodTwo_one_iff`,
  `isDoublyWeightedZeroSum_zmodTwo_of_even_length`,
  `isDoublyWeightedZeroSum_zmodTwo_pmOne_of_even_length`.
- **Theorem 4.2 (, repaired for `[Nontrivial M]`)**:
  `doublyWeightedConsecZeroSum_zmodTwo_one_eq`, `doublyWeightedDavenport_zmodTwo_one_eq`,
  `doublyWeightedDavenport_zmodTwo_one_eq_davenportConstant`,
  `doublyWeightedZeroSumConstE_zmodTwo_one_eq`.
- **Erratum 4 trivial-module obstruction**:
  `doublyWeightedZeroSumConstE_zmodTwo_one_eq_zero_of_subsingleton`,
  `erratum_d11_counterexample_trivial_module`.
- **Evaluations on $(\mathbb{Z}/2\mathbb{Z})^r$ and finite $\mathbb{Z}/2\mathbb{Z}$-modules**:
  `weightedConsecZeroSum_pi_zmodTwo`, `weightedDavenport_pi_zmodTwo`,
  `weightedZeroSumConstE_pi_zmodTwo`, `doublyWeightedConsecZeroSum_pi_zmodTwo`,
  `doublyWeightedDavenport_pi_zmodTwo`, `doublyWeightedZeroSumConstE_pi_zmodTwo`,
  `weightedConsecZeroSum_zmodTwo_eq_two_pow_finrank`,
  `weightedDavenport_zmodTwo_eq_finrank_add_one`,
  `weightedZeroSumConstE_zmodTwo_eq_two_pow_add_finrank`,
  `doublyWeightedConsecZeroSum_zmodTwo_one_eq_two_pow_succ`,
  `doublyWeightedDavenport_zmodTwo_one_eq_finrank_add_two`,
  `doublyWeightedZeroSumConstE_zmodTwo_one_eq_two_pow_add_finrank`, and
  `elementaryTwo_finTwo_witness`.

## Source correspondence

Corresponds to Section 4 (lines 184–205) of `Plus_minus_1.tex`
(`arXiv:2603.07251v1`):
- Observation 4.1 (, lines 187–189):
  `isDoublyWeightedZeroSum_zmodTwo_of_even_length`.
- Theorem 4.2 (, lines 192–202): `doublyWeightedConsecZeroSum_zmodTwo_one_eq`,
  `doublyWeightedDavenport_zmodTwo_one_eq`, `doublyWeightedZeroSumConstE_zmodTwo_one_eq`.
- Line 204 evaluations for $M \cong (\mathbb{Z}/2\mathbb{Z})^r$:
  `weightedConsecZeroSum_pi_zmodTwo`, `weightedDavenport_pi_zmodTwo`,
  `weightedZeroSumConstE_pi_zmodTwo`, and their general `finrank` and doubly-weighted versions.

## Formalization Notes

- **Erratum 4 (Theorem 4.2, )**: Theorem 4.2 states $E_{\mathbf{1},\mathbf{1}}(M) =
  E(M)$ for every finite $\mathbb{Z}/2\mathbb{Z}$-module $M$, without assuming $M$ is nontrivial.
  When $M = \{0\}$ (so $|M| = 1$, $r = 0$), every $(\{1\}, \{1\})$-weighted zero-sum sequence has
  even length and hence no sequence can have a length-$1$ $(\{1\}, \{1\})$-weighted zero-sum
  subsequence; thus $E_{\{1\}}(M) = 1$ while the defining set for $E_{\{1\},\{1\}}(M)$ is empty
  (`erratum_d11_counterexample_trivial_module`). Adding `[Nontrivial M]` forces $|M| = 2^r$ to be
  even ($r \ge 1$) and repairs Theorem 4.2 (`doublyWeightedZeroSumConstE_zmodTwo_one_eq`).
-/

public section

open scoped BigOperators List

namespace Papers.arxiv_2603_07251

section ZModTwoObservation

/-- Over $\mathbb{Z}/2\mathbb{Z}$, the weight set $\{\pm 1\}$ coincides with $\{1\}$ since
$-1 = 1$. -/
theorem zmodTwo_pmOne_eq_singleton_one :
    ({1, -1} : Set (ZMod 2)) = ({1} : Set (ZMod 2)) := by
  ext x
  simp [show (-1 : ZMod 2) = 1 by decide]

/-- Over $\mathbb{Z}/2\mathbb{Z}$, a sequence $S$ in a $\mathbb{Z}/2\mathbb{Z}$-module $M$ is
$(\{1\}, \{1\})$-weighted zero-sum if and only if $S$ sums to $0$ and has even length. -/
theorem isDoublyWeightedZeroSum_zmodTwo_one_iff {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {S : List M} :
    IsDoublyWeightedZeroSum ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) S ↔
      S.sum = 0 ∧ Even S.length := by
  rw [isDoublyWeightedZeroSum_singleton_one_both, ZMod.natCast_eq_zero_iff_even]

/-- In any $\mathbb{Z}/2\mathbb{Z}$-module $M$, every zero-sum sequence of even length is a
$(\{1\}, \{1\})$-weighted zero-sum sequence. -/
theorem isDoublyWeightedZeroSum_zmodTwo_of_even_length {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {S : List M} (heven : Even S.length) (hsum : S.sum = 0) :
    IsDoublyWeightedZeroSum ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) S :=
  isDoublyWeightedZeroSum_zmodTwo_one_iff.mpr ⟨hsum, heven⟩

/-- In any $\mathbb{Z}/2\mathbb{Z}$-module $M$, every zero-sum sequence of even length is a
$(\{\pm 1\}, \{1\})$-weighted zero-sum sequence. -/
theorem isDoublyWeightedZeroSum_zmodTwo_pmOne_of_even_length {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {S : List M} (heven : Even S.length) (hsum : S.sum = 0) :
    IsDoublyWeightedZeroSum ({1, -1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) S := by
  rw [zmodTwo_pmOne_eq_singleton_one]
  exact isDoublyWeightedZeroSum_zmodTwo_of_even_length heven hsum

end ZModTwoObservation

section TheoremD11

private lemma zmodTwo_exists_linearEquiv (M : Type*) [AddCommGroup M] [Module (ZMod 2) M]
    [Finite M] :
    Nonempty (M ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) M) → ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨(Module.finBasis (ZMod 2) M).equivFun⟩

private lemma card_zmodTwo_eq_two_pow_finrank (M : Type*) [AddCommGroup M] [Module (ZMod 2) M]
    [Finite M] : Nat.card M = 2 ^ Module.finrank (ZMod 2) M := by
  obtain ⟨e⟩ := zmodTwo_exists_linearEquiv M
  calc Nat.card M
      = Nat.card (Fin (Module.finrank (ZMod 2) M) → ZMod 2) := Nat.card_congr e.toEquiv
    _ = 2 ^ Module.finrank (ZMod 2) M := by simp

/-- For every finite $\mathbb{Z}/2\mathbb{Z}$-module $M$,
$C_{\{1\},\{1\}}(M) = 2 C_{\{1\}}(M)$. -/
theorem doublyWeightedConsecZeroSum_zmodTwo_one_eq (M : Type*) [AddCommGroup M]
    [Module (ZMod 2) M] [Finite M] :
    doublyWeightedConsecZeroSum (ZMod 2) M ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) =
      2 * Module.weightedConsecZeroSum (ZMod 2) M ({1} : Set (ZMod 2)) := by
  have h := doublyWeightedConsecZeroSum_pmOne_one_eq (ZMod 2) M
  rwa [zmodTwo_pmOne_eq_singleton_one] at h

private lemma hasDoublyWeightedZeroSumSubseq_zmodTwo_of_even_finset {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {n : ℕ} {S : List M} (hS : S.length = n) (U : Finset (Fin n))
    (hUne : U.Nonempty) (hUeven : Even U.card) (hUsum : ∑ i ∈ U, S[i.cast hS.symm] = 0) :
    HasDoublyWeightedZeroSumSubseq ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) S := by
  let U' : Finset (Fin S.length) := U.map (finCongr hS.symm).toEmbedding
  have hsum' : ∑ i ∈ U', (1 : ZMod 2) • S[i] = 0 := by
    simpa [U', one_smul] using hUsum
  have hscal' : ∑ i ∈ U', (1 : ZMod 2) * (1 : ZMod 2) = 0 := by
    simpa [U', ZMod.natCast_eq_zero_iff_even] using hUeven
  rcases exists_sublist_of_finset_isDoublyWeightedZeroSum U' (fun _ ↦ (1 : ZMod 2))
    (fun _ ↦ (1 : ZMod 2)) (fun _ _ ↦ Set.mem_singleton 1) (fun _ _ ↦ Set.mem_singleton 1)
    hsum' hscal' with ⟨T, hTlen, hTsub, hTzs⟩
  have hU'ne : U'.Nonempty := hUne.map
  rw [hasDoublyWeightedZeroSumSubseq_iff]
  exact ⟨T, List.length_pos_iff.mp (hTlen.symm ▸ hU'ne.card_pos), hTsub, hTzs⟩

/-- For every finite $\mathbb{Z}/2\mathbb{Z}$-module $M$,
$D_{\{1\},\{1\}}(M) = D_{\{1\}}(M) + 1$. -/
theorem doublyWeightedDavenport_zmodTwo_one_eq (M : Type*) [AddCommGroup M]
    [Module (ZMod 2) M] [Finite M] :
    doublyWeightedDavenport (ZMod 2) M ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) =
      Module.weightedDavenport (ZMod 2) M ({1} : Set (ZMod 2)) + 1 := by
  classical
  have hlow :
      Module.weightedDavenport (ZMod 2) M ({1} : Set (ZMod 2)) + 1 ≤
        doublyWeightedDavenport (ZMod 2) M ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) :=
    weightedDavenport_add_one_le (Set.singleton_nonempty 1) (Set.singleton_nonempty 1)
      (by simp) (by simp)
      (Or.inl fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha]; exact isUnit_one)
      (by rw [ZMod.ringChar_zmod_n]; decide)
  set d := Module.weightedDavenport (ZMod 2) M ({1} : Set (ZMod 2))
  have hd_eq : d = AddCommGroup.davenportConstant M :=
    (weightedDavenport_one_eq_int_one (ZMod 2) M).trans
      (weightedDavenport_int_one_eq_davenportConstant M)
  have hup :
      doublyWeightedDavenport (ZMod 2) M ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) ≤ d + 1 := by
    refine doublyWeightedDavenport_le_of_forall (Nat.succ_pos d) fun S hS ↦ ?_
    let g : Fin (d + 1) → M := fun i ↦ S[i.cast hS.symm]
    have hnotA := AddCommGroup.not_isZeroSumFree_of_davenportConstant_le
      (hd_eq ▸ Nat.le_succ d) g
    rcases AddCommMonoid.not_isZeroSumFree_iff.mp hnotA with ⟨A, hAne, hAsum⟩
    by_cases hAeven : Even A.card
    · exact hasDoublyWeightedZeroSumSubseq_zmodTwo_of_even_finset hS A hAne hAeven hAsum
    · rcases hAne with ⟨i₀, hi₀A⟩
      let g' : Fin d → M := fun j ↦ g (i₀.succAbove j)
      have hnotB := AddCommGroup.not_isZeroSumFree_of_davenportConstant_le hd_eq.symm.le g'
      rcases AddCommMonoid.not_isZeroSumFree_iff.mp hnotB with ⟨B', hB'ne, hB'sum⟩
      let emb : Fin d ↪ Fin (d + 1) :=
        ⟨i₀.succAbove, fun _ _ h ↦ Fin.succAbove_inj.mp h⟩
      let B : Finset (Fin (d + 1)) := B'.map emb
      have hBne : B.Nonempty := hB'ne.map
      have hBsum : ∑ i ∈ B, g i = 0 := by rw [Finset.sum_map]; exact hB'sum
      by_cases hBeven : Even B.card
      · exact hasDoublyWeightedZeroSumSubseq_zmodTwo_of_even_finset hS B hBne hBeven hBsum
      · let U : Finset (Fin (d + 1)) := symmDiff A B
        have hi₀B : i₀ ∉ B := by
          intro hmem
          rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
          exact Fin.succAbove_ne i₀ j hj
        have hUne : U.Nonempty := ⟨i₀, Finset.mem_symmDiff.mpr (Or.inl ⟨hi₀A, hi₀B⟩)⟩
        have hUcard : U.card + 2 * (A ∩ B).card = A.card + B.card := by
          have h1 := Finset.card_sdiff_add_card_inter A B
          have h2 := Finset.card_sdiff_add_card_inter B A
          rw [Finset.inter_comm] at h2
          have hu : U.card = (A \ B).card + (B \ A).card := by
            rw [show U = A \ B ∪ B \ A from Finset.symmDiff_def A B,
              Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
          omega
        have hUeven : Even U.card := by
          rw [Nat.even_iff] at hAeven hBeven ⊢
          omega
        have h2 : ∀ x : M, x + x = 0 := fun x ↦ by
          rw [← one_smul (ZMod 2) x, ← add_smul,
            show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]
        have hUsum : ∑ i ∈ U, g i = 0 := by
          have hA : ∑ i ∈ A \ B, g i + ∑ i ∈ A ∩ B, g i = ∑ i ∈ A, g i := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
          have hB : ∑ i ∈ B \ A, g i + ∑ i ∈ A ∩ B, g i = ∑ i ∈ B, g i := by
            rw [Finset.inter_comm A B, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
              Finset.sdiff_union_inter]
          calc ∑ i ∈ U, g i
              = ∑ i ∈ A \ B, g i + ∑ i ∈ B \ A, g i +
                  (∑ i ∈ A ∩ B, g i + ∑ i ∈ A ∩ B, g i) := by
                rw [show U = A \ B ∪ B \ A from Finset.symmDiff_def A B,
                  Finset.sum_union disjoint_sdiff_sdiff, h2, add_zero]
            _ = (∑ i ∈ A \ B, g i + ∑ i ∈ A ∩ B, g i) +
                  (∑ i ∈ B \ A, g i + ∑ i ∈ A ∩ B, g i) := by abel
            _ = ∑ i ∈ A, g i + ∑ i ∈ B, g i := by rw [hA, hB]
            _ = 0 := by rw [hAsum, hBsum, add_zero]
        exact hasDoublyWeightedZeroSumSubseq_zmodTwo_of_even_finset hS U hUne hUeven hUsum
  omega

/-- For every finite $\mathbb{Z}/2\mathbb{Z}$-module $M$,
$D_{\{1\},\{1\}}(M) = D(M) + 1$. -/
theorem doublyWeightedDavenport_zmodTwo_one_eq_davenportConstant (M : Type*) [AddCommGroup M]
    [Module (ZMod 2) M] [Finite M] :
    doublyWeightedDavenport (ZMod 2) M ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) =
      AddCommGroup.davenportConstant M + 1 := by
  rw [doublyWeightedDavenport_zmodTwo_one_eq, weightedDavenport_one_eq_int_one,
    weightedDavenport_int_one_eq_davenportConstant]

/-- For every nontrivial finite $\mathbb{Z}/2\mathbb{Z}$-module $M$,
$E_{\{1\},\{1\}}(M) = E_{\{1\}}(M)$. -/
theorem doublyWeightedZeroSumConstE_zmodTwo_one_eq {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] [Finite M] [Nontrivial M] :
    doublyWeightedZeroSumConstE (ZMod 2) M ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) =
      weightedZeroSumConstE (ZMod 2) M ({1} : Set (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrpos : 0 < Module.finrank (ZMod 2) M := Module.finrank_pos
  have hm : Even (Nat.card M) := by
    rw [card_zmodTwo_eq_two_pow_finrank]
    rcases Nat.exists_eq_succ_of_ne_zero hrpos.ne' with ⟨k, hk⟩
    rw [hk, pow_succ']
    exact ⟨2 ^ k, by omega⟩
  have hchar : Even (ringChar (ZMod 2)) := by rw [ZMod.ringChar_zmod_n]; exact ⟨1, rfl⟩
  have hD :
      doublyWeightedDavenport (ZMod 2) M ({1, -1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) =
        Module.weightedDavenport (ZMod 2) M ({1, -1} : Set (ZMod 2)) + 1 := by
    rw [zmodTwo_pmOne_eq_singleton_one]
    exact doublyWeightedDavenport_zmodTwo_one_eq M
  have hE := doublyWeightedZeroSumConstE_pmOne_one_eq_weightedZeroSumConstE_of_even hchar hm hD
  rwa [zmodTwo_pmOne_eq_singleton_one] at hE

end TheoremD11

section ErratumD11

/-- For any subsingleton $\mathbb{Z}/2\mathbb{Z}$-module $M$ (so $|M| = 1$), no length-$k$
sequence can contain a $(\{1\}, \{1\})$-weighted zero-sum subsequence of length $|M| = 1$, hence
`doublyWeightedZeroSumConstE (ZMod 2) M {1} {1} = 0`. -/
theorem doublyWeightedZeroSumConstE_zmodTwo_one_eq_zero_of_subsingleton (M : Type*)
    [AddCommGroup M] [Module (ZMod 2) M] [Subsingleton M] :
    doublyWeightedZeroSumConstE (ZMod 2) M ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) = 0 := by
  have he :
      {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k →
        HasDoublyWeightedZeroSumSubseqOfLength ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2))
          (Nat.card M) S} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun k ⟨_, hk⟩ ↦ ?_
    rcases hasDoublyWeightedZeroSumSubseqOfLength_iff.mp
      (hk (List.replicate k 0) List.length_replicate) with ⟨T, _, hTlen, _, hT⟩
    have hcard : Nat.card M = 1 := Nat.card_unique
    have heven : Even T.length := (isDoublyWeightedZeroSum_zmodTwo_one_iff.mp hT).2
    rw [hcard] at hTlen
    rw [hTlen] at heven
    exact Nat.not_even_one heven
  rw [doublyWeightedZeroSumConstE_def, he, Nat.sInf_empty]

/-- Counterexample on the trivial $\mathbb{Z}/2\mathbb{Z}$-module showing nontriviality is
needed for the $E_{\{1\},\{1\}}(M) = E_{\{1\}}(M)$ identity: for $R = \mathbb{Z}/2\mathbb{Z}$
and $M = (\mathrm{Fin}\, 0 \to \mathbb{Z}/2\mathbb{Z})$, $E_{\{1\}}(M) = 1$ while
$E_{\{1\},\{1\}}(M) = 0$ (empty threshold set), so $E_{\{1\},\{1\}}(M) \ne E_{\{1\}}(M)$. -/
theorem erratum_d11_counterexample_trivial_module :
    weightedZeroSumConstE (ZMod 2) (Fin 0 → ZMod 2) ({1} : Set (ZMod 2)) = 1 ∧
      doublyWeightedZeroSumConstE (ZMod 2) (Fin 0 → ZMod 2)
        ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) = 0 ∧
      doublyWeightedZeroSumConstE (ZMod 2) (Fin 0 → ZMod 2)
          ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) ≠
        weightedZeroSumConstE (ZMod 2) (Fin 0 → ZMod 2) ({1} : Set (ZMod 2)) := by
  have hpos := weightedZeroSumConstE_pos (ZMod 2) (Fin 0 → ZMod 2) (Set.singleton_nonempty 1)
  have hle := weightedZeroSumConstE_le_card_mul_pred_add_one (ZMod 2) (Fin 0 → ZMod 2)
    (Set.singleton_nonempty 1)
  simp only [Nat.card_fun, Nat.card_fin, pow_zero, tsub_self, mul_zero, zero_add] at hle
  have hE1 : weightedZeroSumConstE (ZMod 2) (Fin 0 → ZMod 2) ({1} : Set (ZMod 2)) = 1 := by
    omega
  have hE11 :
      doublyWeightedZeroSumConstE (ZMod 2) (Fin 0 → ZMod 2)
        ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) = 0 :=
    doublyWeightedZeroSumConstE_zmodTwo_one_eq_zero_of_subsingleton (Fin 0 → ZMod 2)
  exact ⟨hE1, hE11, by omega⟩

end ErratumD11

section Evaluations

private lemma exists_not_hasWeightedConsecZeroSum_pi_zmodTwo :
    ∀ r : ℕ, ∃ S : List (Fin r → ZMod 2), S.length = 2 ^ r - 1 ∧
      ¬ S.HasWeightedConsecZeroSum ({1} : Set (ZMod 2))
  | 0 => ⟨[], rfl, List.not_hasWeightedConsecZeroSum_nil _⟩
  | r + 1 => by
    rcases exists_not_hasWeightedConsecZeroSum_pi_zmodTwo r with ⟨S₀, hlen₀, hnot₀⟩
    let ι : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin (r + 1) → ZMod 2) :=
      { toFun := fun v ↦ Fin.cons (0 : ZMod 2) v
        map_add' := fun u v ↦ by
          ext i
          refine Fin.cases (by simp) (fun j ↦ by simp) i
        map_smul' := fun c v ↦ by
          ext i
          refine Fin.cases (by simp) (fun j ↦ by simp) i }
    have hι_inj : Function.Injective ι := fun u v h ↦ funext fun i ↦ by
      have hi := congr_fun h i.succ
      simpa [ι] using hi
    let e₀ : Fin (r + 1) → ZMod 2 := Fin.cons 1 0
    let S₁ : List (Fin (r + 1) → ZMod 2) := S₀.map ι
    refine ⟨S₁ ++ [e₀] ++ S₁, ?_, ?_⟩
    · have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      simp only [List.length_append, List.length_singleton, S₁, List.length_map, hlen₀,
        pow_succ']
      omega
    · intro hhas
      rcases List.HasWeightedConsecZeroSum.infix_split hhas with
        hL | hR | ⟨U, V, hU, hV, hUV⟩
      · rw [show S₁ = S₀.map ι from rfl] at hL
        have hL' : (S₀.map ι).HasWeightedConsecZeroSum (RingHom.id (ZMod 2) '' {1}) := by
          simpa using hL
        exact hnot₀ ((List.hasWeightedConsecZeroSum_map_iff_of_injective hι_inj).mp hL')
      · rw [show S₁ = S₀.map ι from rfl] at hR
        have hR' : (S₀.map ι).HasWeightedConsecZeroSum (RingHom.id (ZMod 2) '' {1}) := by
          simpa using hR
        exact hnot₀ ((List.hasWeightedConsecZeroSum_map_iff_of_injective hι_inj).mp hR')
      · have hsum : (U ++ [e₀] ++ V).sum = 0 := List.isWeightedZeroSum_singleton_one.mp hUV
        have hU0 : ∀ x ∈ U, x 0 = 0 := fun x hx ↦ by
          rcases List.mem_map.mp (hU.subset hx) with ⟨y, _, rfl⟩
          rfl
        have hV0 : ∀ x ∈ V, x 0 = 0 := fun x hx ↦ by
          rcases List.mem_map.mp (hV.subset hx) with ⟨y, _, rfl⟩
          rfl
        let π₀ : (Fin (r + 1) → ZMod 2) →+ ZMod 2 := Pi.evalAddMonoidHom _ 0
        have hπU : (U.map π₀).sum = 0 :=
          List.sum_eq_zero fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
            exact hU0 x hx
        have hπV : (V.map π₀).sum = 0 :=
          List.sum_eq_zero fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
            exact hV0 x hx
        have h0 : π₀ (U ++ [e₀] ++ V).sum = 0 := by rw [hsum, map_zero]
        rw [List.sum_append, List.sum_append, List.sum_singleton, map_add, map_add,
          map_list_sum, map_list_sum, hπU, hπV] at h0
        have he0 : π₀ e₀ = (1 : ZMod 2) := rfl
        rw [he0, zero_add, add_zero] at h0
        exact one_ne_zero h0

/-- Evaluation of the unweighted consecutive zero-sum constant on $(\mathbb{Z}/2\mathbb{Z})^r$:
$C_{\{1\}}((\mathbb{Z}/2\mathbb{Z})^r) = 2^r$. -/
theorem weightedConsecZeroSum_pi_zmodTwo (r : ℕ) :
    Module.weightedConsecZeroSum (ZMod 2) (Fin r → ZMod 2) ({1} : Set (ZMod 2)) = 2 ^ r := by
  have hup :
      Module.weightedConsecZeroSum (ZMod 2) (Fin r → ZMod 2) ({1} : Set (ZMod 2)) ≤ 2 ^ r := by
    simpa [Nat.card_fun] using
      Module.weightedConsecZeroSum_le_card (ZMod 2) (Fin r → ZMod 2) (Set.singleton_nonempty 1)
  have hlt : 2 ^ r - 1 <
      Module.weightedConsecZeroSum (ZMod 2) (Fin r → ZMod 2) ({1} : Set (ZMod 2)) :=
    (Module.lt_weightedConsecZeroSum_iff (Set.singleton_nonempty 1)).mpr
      (exists_not_hasWeightedConsecZeroSum_pi_zmodTwo r)
  omega

/-- Evaluation of the unweighted Davenport constant on $(\mathbb{Z}/2\mathbb{Z})^r$:
$D_{\{1\}}((\mathbb{Z}/2\mathbb{Z})^r) = r + 1$. -/
theorem weightedDavenport_pi_zmodTwo (r : ℕ) :
    Module.weightedDavenport (ZMod 2) (Fin r → ZMod 2) ({1} : Set (ZMod 2)) = r + 1 := by
  rw [weightedDavenport_one_eq_int_one, weightedDavenport_int_one_eq_davenportConstant]
  simpa [add_comm] using
    AddCommGroup.davenportConstant_pi_zmod_prime_pow Nat.prime_two (ι := Fin r) (fun _ ↦ 1)

private lemma choose_two_pow_mod_two (m : ℕ) :
    ∀ j : ℕ, Nat.choose m (2 ^ j) % 2 = (m / 2 ^ j) % 2
  | 0 => by simp
  | j + 1 => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m) (k := 2 ^ (j + 1))
      (p := 2)
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
    have h1 : (2 ^ (j + 1)) % 2 = 0 := by rw [hpow, Nat.mul_mod_right]
    have h2 : (2 ^ (j + 1)) / 2 = 2 ^ j := by rw [hpow, Nat.mul_div_right _ (by decide)]
    rw [Nat.ModEq, h1, Nat.choose_zero_right, one_mul, h2] at hmod
    rw [hmod, choose_two_pow_mod_two (m / 2) j, Nat.div_div_eq_div_mul, ← pow_succ']

private lemma two_pow_dvd_of_choose_zmodTwo_eq_zero :
    ∀ (r m : ℕ), (∀ j < r, (Nat.choose m (2 ^ j) : ZMod 2) = 0) → 2 ^ r ∣ m
  | 0, m, _ => one_dvd m
  | r + 1, m, h => by
    have h0 : m % 2 = 0 := by
      have hz := h 0 (Nat.succ_pos r)
      rw [ZMod.natCast_eq_zero_iff] at hz
      simpa [Nat.dvd_iff_mod_eq_zero] using hz
    have hdiv : 2 ^ r ∣ m / 2 := by
      refine two_pow_dvd_of_choose_zmodTwo_eq_zero r (m / 2) fun j hj ↦ ?_
      have hj1 := h (j + 1) (Nat.succ_lt_succ hj)
      rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at hj1 ⊢
      have h1 := choose_two_pow_mod_two m (j + 1)
      have h2 := choose_two_pow_mod_two (m / 2) j
      rw [h2, Nat.div_div_eq_div_mul, ← pow_succ', ← h1, hj1]
    have hm : m = 2 * (m / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)).symm
    rw [pow_succ', hm]
    exact Nat.mul_dvd_mul_left 2 hdiv

private lemma sum_fin_two_pow : ∀ r : ℕ, (∑ j : Fin r, 2 ^ j.1) = 2 ^ r - 1
  | 0 => by simp
  | r + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, sum_fin_two_pow r, pow_succ']
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega

private lemma lt_two_pow_nat : ∀ r : ℕ, r < 2 ^ r
  | 0 => by simp
  | r + 1 => by
    have ih := lt_two_pow_nat r
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [pow_succ']
    omega

private lemma totalDegree_esymm_le {σ R : Type*} [CommSemiring R] [Nontrivial R] [Fintype σ]
    (k : ℕ) : (MvPolynomial.esymm σ R k).totalDegree ≤ k := by
  rw [MvPolynomial.esymm]
  refine MvPolynomial.totalDegree_finsetSum_le fun t ht ↦ ?_
  have htcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
  calc (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial σ R)).totalDegree
      ≤ ∑ i ∈ t, (MvPolynomial.X i : MvPolynomial σ R).totalDegree :=
        MvPolynomial.totalDegree_finsetProd t _
    _ = k := by simp [htcard]

private lemma zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma eval_esymm_zmodTwo {N : ℕ} (x : Fin N → ZMod 2) (k : ℕ) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin N) (ZMod 2) k) =
      (Nat.choose (Finset.univ.filter fun i : Fin N ↦ x i = 1).card k : ZMod 2) := by
  let U : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ x i = 1
  have hprod : ∀ t : Finset (Fin N),
      (∏ i ∈ t, x i) = if t ⊆ U then (1 : ZMod 2) else 0 := by
    intro t
    split_ifs with hsub
    · exact Finset.prod_eq_one fun i hi ↦ (Finset.mem_filter.mp (hsub hi)).2
    · rw [Finset.not_subset] at hsub
      rcases hsub with ⟨i, hit, hiU⟩
      have hx0 : x i = 0 := by
        rcases zmodTwo_eq_zero_or_one (x i) with h0 | h1
        · exact h0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hiU
      exact Finset.prod_eq_zero hit hx0
  have hfilt : ((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun t ↦ t ⊆ U) =
      U.powersetCard k := by
    ext t
    simp [Finset.mem_powersetCard, and_comm]
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    Finset.esymm_map_val]
  simp_rw [hprod, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_powersetCard]
  rfl

/-- Unweighted length-$2^r$ zero-sum constant on $(\mathbb{Z}/2\mathbb{Z})^r$ (Mondal–Paul–Paul):
$E_{\{1\}}((\mathbb{Z}/2\mathbb{Z})^r) = 2^r + r$ for all $r \ge 0$. -/
theorem weightedZeroSumConstE_pi_zmodTwo (r : ℕ) :
    weightedZeroSumConstE (ZMod 2) (Fin r → ZMod 2) ({1} : Set (ZMod 2)) = 2 ^ r + r := by
  have hlow :
      2 ^ r + r ≤ weightedZeroSumConstE (ZMod 2) (Fin r → ZMod 2) ({1} : Set (ZMod 2)) := by
    have h1 := card_sub_one_add_weightedDavenport_le_weightedZeroSumConstE
      (R := ZMod 2) (M := Fin r → ZMod 2) (Set.singleton_nonempty 1)
    rw [weightedDavenport_pi_zmodTwo] at h1
    have hcard : Nat.card (Fin r → ZMod 2) = 2 ^ r := by simp
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega
  have hup :
      weightedZeroSumConstE (ZMod 2) (Fin r → ZMod 2) ({1} : Set (ZMod 2)) ≤ 2 ^ r + r := by
    set N := 2 ^ r + r
    have hNpos : 0 < N := by positivity
    refine weightedZeroSumConstE_le_of_forall hNpos fun S hS ↦ ?_
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let g : Fin N → (Fin r → ZMod 2) := fun i ↦ S[i.cast hS.symm]
    let f : Fin r ⊕ Fin r → MvPolynomial (Fin N) (ZMod 2) := fun
      | Sum.inl c => ∑ i : Fin N, MvPolynomial.C (g i c) * MvPolynomial.X i
      | Sum.inr j => MvPolynomial.esymm (Fin N) (ZMod 2) (2 ^ j.1)
    have hdeg_inl : ∀ c : Fin r, (f (Sum.inl c)).totalDegree ≤ 1 := fun c ↦ by
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      calc (MvPolynomial.C (g i c) * MvPolynomial.X i).totalDegree
          ≤ (MvPolynomial.C (g i c) : MvPolynomial (Fin N) (ZMod 2)).totalDegree +
              (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = 1 := by simp
    have hdeg_sum : (∑ q : Fin r ⊕ Fin r, (f q).totalDegree) < Fintype.card (Fin N) := by
      rw [Fintype.sum_sum_type, Fintype.card_fin]
      have h1 : (∑ c : Fin r, (f (Sum.inl c)).totalDegree) ≤ r :=
        (Finset.sum_le_sum fun c _ ↦ hdeg_inl c).trans_eq (by simp)
      have h2 : (∑ j : Fin r, (f (Sum.inr j)).totalDegree) ≤ 2 ^ r - 1 := by
        calc (∑ j : Fin r, (f (Sum.inr j)).totalDegree)
            ≤ ∑ j : Fin r, 2 ^ j.1 := Finset.sum_le_sum fun j _ ↦ totalDegree_esymm_le _
          _ = 2 ^ r - 1 := sum_fin_two_pow r
      have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega
    have hdvd : 2 ∣ Fintype.card { x : Fin N → ZMod 2 // ∀ q, MvPolynomial.eval x (f q) = 0 } :=
      char_dvd_card_solutions_of_fintype_sum_lt 2 hdeg_sum
    have h0_sol : ∀ q : Fin r ⊕ Fin r, MvPolynomial.eval (0 : Fin N → ZMod 2) (f q) = 0 := by
      rintro (c | j)
      · simp [f]
      · rw [eval_esymm_zmodTwo]
        have hpos : 0 < 2 ^ j.1 := pow_pos (by decide) j.1
        have hfilt0 : (Finset.univ.filter fun i : Fin N ↦ (0 : Fin N → ZMod 2) i = 1) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by simp
        rw [hfilt0, Finset.card_empty, Nat.choose_eq_zero_of_lt hpos, Nat.cast_zero]
    let Sol := { x : Fin N → ZMod 2 // ∀ q, MvPolynomial.eval x (f q) = 0 }
    have hcard_pos : 0 < Fintype.card Sol :=
      Fintype.card_pos_iff.mpr ⟨⟨0, h0_sol⟩⟩
    have hcard_ge2 : 2 ≤ Fintype.card Sol := Nat.le_of_dvd hcard_pos hdvd
    have hnontriv : Nontrivial Sol := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨⟨x, hx⟩, hne0⟩ := exists_ne (⟨0, h0_sol⟩ : Sol)
    have hx_ne0 : x ≠ 0 := fun h ↦ hne0 (Subtype.ext h)
    let U : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ x i = 1
    have hUne : U.Nonempty := by
      by_contra hUempty
      apply hx_ne0
      ext i
      rcases zmodTwo_eq_zero_or_one (x i) with h0 | h1
      · exact h0
      · exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩⟩ hUempty
    have hchoose : ∀ j < r, (Nat.choose U.card (2 ^ j) : ZMod 2) = 0 := fun j hj ↦ by
      have hj_sol := hx (Sum.inr ⟨j, hj⟩)
      dsimp [f] at hj_sol
      rwa [eval_esymm_zmodTwo] at hj_sol
    have h2r_dvd : 2 ^ r ∣ U.card := two_pow_dvd_of_choose_zmodTwo_eq_zero r U.card hchoose
    have hUcard_le : U.card ≤ N := (Finset.card_le_univ U).trans_eq (Fintype.card_fin N)
    have hlt_pow : r < 2 ^ r := lt_two_pow_nat r
    have hUcard_eq : U.card = 2 ^ r := by
      rcases h2r_dvd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        by_contra hq0
        have hq_eq : q = 0 := by omega
        rw [hq_eq, mul_zero] at hq
        exact hUne.card_pos.ne' hq
      have hq2 : q < 2 := by
        by_contra hq_ge
        have h2le : 2 * 2 ^ r ≤ 2 ^ r * q := by nlinarith
        omega
      have : q = 1 := by omega
      rw [this, mul_one] at hq
      exact hq
    have hUsum : ∑ i ∈ U, g i = 0 := by
      ext c
      rw [Finset.sum_apply, Pi.zero_apply]
      have hc_sol := hx (Sum.inl c)
      dsimp [f] at hc_sol
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hc_sol
      have hsplit : (∑ i : Fin N, g i c * x i) = ∑ i ∈ U, g i c := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ x i = 1)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ x i = 1), g i c * x i =
            ∑ i ∈ U, g i c :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, mul_one]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ x i = 1), g i c * x i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hne1 : x i ≠ 1 := (Finset.mem_filter.mp hi).2
            have hx0 : x i = 0 := (zmodTwo_eq_zero_or_one (x i)).resolve_right hne1
            rw [hx0, mul_zero]
        rw [h1, h2, add_zero]
      exact hsplit.symm.trans hc_sol
    let U' : Finset (Fin S.length) := U.map (finCongr hS.symm).toEmbedding
    have hU'sum : ∑ i ∈ U', (1 : ZMod 2) • S[i] = 0 := by
      simpa [U', g, one_smul] using hUsum
    rcases exists_sublist_of_finset_isWeightedZeroSum U' (fun _ ↦ (1 : ZMod 2))
      (fun _ _ ↦ Set.mem_singleton 1) hU'sum with ⟨T, hTlen, hTsub, hTzs⟩
    have hU'card : U'.card = 2 ^ r := by simp [U', hUcard_eq]
    have hTne : T ≠ [] := List.length_pos_iff.mp (by rw [hTlen, hU'card]; exact Nat.two_pow_pos r)
    have hcard_pi : Nat.card (Fin r → ZMod 2) = 2 ^ r := by simp
    rw [hasWeightedZeroSumSubseqOfLength_iff]
    exact ⟨T, hTne, by rw [hTlen, hU'card, hcard_pi], hTsub, hTzs⟩
  omega

/-- Doubly-weighted consecutive constant on $(\mathbb{Z}/2\mathbb{Z})^r$:
$C_{\{1\},\{1\}}((\mathbb{Z}/2\mathbb{Z})^r) = 2^{r+1}$. -/
theorem doublyWeightedConsecZeroSum_pi_zmodTwo (r : ℕ) :
    doublyWeightedConsecZeroSum (ZMod 2) (Fin r → ZMod 2)
      ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) = 2 ^ (r + 1) := by
  rw [doublyWeightedConsecZeroSum_zmodTwo_one_eq, weightedConsecZeroSum_pi_zmodTwo, pow_succ']

/-- Doubly-weighted Davenport constant on $(\mathbb{Z}/2\mathbb{Z})^r$:
$D_{\{1\},\{1\}}((\mathbb{Z}/2\mathbb{Z})^r) = r + 2$. -/
theorem doublyWeightedDavenport_pi_zmodTwo (r : ℕ) :
    doublyWeightedDavenport (ZMod 2) (Fin r → ZMod 2)
      ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) = r + 2 := by
  rw [doublyWeightedDavenport_zmodTwo_one_eq, weightedDavenport_pi_zmodTwo]

/-- Doubly-weighted length-$|M|$ constant on $(\mathbb{Z}/2\mathbb{Z})^r$ for $r \ge 1$:
$E_{\{1\},\{1\}}((\mathbb{Z}/2\mathbb{Z})^r) = 2^r + r$. -/
theorem doublyWeightedZeroSumConstE_pi_zmodTwo (r : ℕ) (hr : 1 ≤ r) :
    doublyWeightedZeroSumConstE (ZMod 2) (Fin r → ZMod 2)
      ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) = 2 ^ r + r := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nontrivial (Fin r → ZMod 2) := Function.nontrivial
  rw [doublyWeightedZeroSumConstE_zmodTwo_one_eq, weightedZeroSumConstE_pi_zmodTwo]

/-- Evaluation of the unweighted consecutive zero-sum constant on an arbitrary finite
$\mathbb{Z}/2\mathbb{Z}$-module $M$: $C_{\{1\}}(M) = 2^{\dim M}$. -/
theorem weightedConsecZeroSum_zmodTwo_eq_two_pow_finrank (M : Type*) [AddCommGroup M]
    [Module (ZMod 2) M] [Finite M] :
    Module.weightedConsecZeroSum (ZMod 2) M ({1} : Set (ZMod 2)) =
      2 ^ Module.finrank (ZMod 2) M := by
  obtain ⟨e⟩ := zmodTwo_exists_linearEquiv M
  rw [Module.weightedConsecZeroSum_congr_linearEquiv e, weightedConsecZeroSum_pi_zmodTwo]

/-- Evaluation of the unweighted Davenport constant on an arbitrary finite
$\mathbb{Z}/2\mathbb{Z}$-module $M$: $D_{\{1\}}(M) = \dim M + 1$. -/
theorem weightedDavenport_zmodTwo_eq_finrank_add_one (M : Type*) [AddCommGroup M]
    [Module (ZMod 2) M] [Finite M] :
    Module.weightedDavenport (ZMod 2) M ({1} : Set (ZMod 2)) =
      Module.finrank (ZMod 2) M + 1 := by
  obtain ⟨e⟩ := zmodTwo_exists_linearEquiv M
  rw [Module.weightedDavenport_congr_linearEquiv e, weightedDavenport_pi_zmodTwo]

/-- Evaluation of the unweighted length-$|M|$ zero-sum constant on an arbitrary finite
$\mathbb{Z}/2\mathbb{Z}$-module $M$: $E_{\{1\}}(M) = 2^{\dim M} + \dim M$. -/
theorem weightedZeroSumConstE_zmodTwo_eq_two_pow_add_finrank (M : Type*) [AddCommGroup M]
    [Module (ZMod 2) M] [Finite M] :
    weightedZeroSumConstE (ZMod 2) M ({1} : Set (ZMod 2)) =
      2 ^ Module.finrank (ZMod 2) M + Module.finrank (ZMod 2) M := by
  obtain ⟨e⟩ := zmodTwo_exists_linearEquiv M
  rw [weightedZeroSumConstE_congr_linearEquiv e, weightedZeroSumConstE_pi_zmodTwo]

/-- Evaluation of the doubly-weighted consecutive zero-sum constant on an arbitrary finite
$\mathbb{Z}/2\mathbb{Z}$-module $M$: $C_{\{1\},\{1\}}(M) = 2^{\dim M + 1}$. -/
theorem doublyWeightedConsecZeroSum_zmodTwo_one_eq_two_pow_succ (M : Type*) [AddCommGroup M]
    [Module (ZMod 2) M] [Finite M] :
    doublyWeightedConsecZeroSum (ZMod 2) M ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) =
      2 ^ (Module.finrank (ZMod 2) M + 1) := by
  rw [doublyWeightedConsecZeroSum_zmodTwo_one_eq,
    weightedConsecZeroSum_zmodTwo_eq_two_pow_finrank, pow_succ']

/-- Evaluation of the doubly-weighted Davenport constant on an arbitrary finite
$\mathbb{Z}/2\mathbb{Z}$-module $M$: $D_{\{1\},\{1\}}(M) = \dim M + 2$. -/
theorem doublyWeightedDavenport_zmodTwo_one_eq_finrank_add_two (M : Type*) [AddCommGroup M]
    [Module (ZMod 2) M] [Finite M] :
    doublyWeightedDavenport (ZMod 2) M ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) =
      Module.finrank (ZMod 2) M + 2 := by
  rw [doublyWeightedDavenport_zmodTwo_one_eq, weightedDavenport_zmodTwo_eq_finrank_add_one]

/-- Evaluation of the doubly-weighted length-$|M|$ zero-sum constant on an arbitrary nontrivial
finite $\mathbb{Z}/2\mathbb{Z}$-module $M$:
$E_{\{1\},\{1\}}(M) = 2^{\dim M} + \dim M$. -/
theorem doublyWeightedZeroSumConstE_zmodTwo_one_eq_two_pow_add_finrank (M : Type*)
    [AddCommGroup M] [Module (ZMod 2) M] [Finite M] [Nontrivial M] :
    doublyWeightedZeroSumConstE (ZMod 2) M ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) =
      2 ^ Module.finrank (ZMod 2) M + Module.finrank (ZMod 2) M := by
  rw [doublyWeightedZeroSumConstE_zmodTwo_one_eq,
    weightedZeroSumConstE_zmodTwo_eq_two_pow_add_finrank]

/-- Concrete $r = 2$ non-vacuity check on $(\mathbb{Z}/2\mathbb{Z})^2$:
$C_{\{1\},\{1\}} = 8$, $D_{\{1\},\{1\}} = 4$, and $E_{\{1\},\{1\}} = 6$. -/
theorem elementaryTwo_finTwo_witness :
    Nontrivial (Fin 2 → ZMod 2) ∧
      doublyWeightedConsecZeroSum (ZMod 2) (Fin 2 → ZMod 2)
        ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) = 8 ∧
      doublyWeightedDavenport (ZMod 2) (Fin 2 → ZMod 2)
        ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) = 4 ∧
      doublyWeightedZeroSumConstE (ZMod 2) (Fin 2 → ZMod 2)
        ({1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) = 6 := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · simpa using doublyWeightedConsecZeroSum_pi_zmodTwo 2
  · simpa using doublyWeightedDavenport_pi_zmodTwo 2
  · simpa using doublyWeightedZeroSumConstE_pi_zmodTwo 2 (by decide)

end Evaluations

end Papers.arxiv_2603_07251
