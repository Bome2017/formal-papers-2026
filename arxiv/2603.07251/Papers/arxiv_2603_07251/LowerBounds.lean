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

public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_2603_07251.Constants

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.CharP.Basic

/-!
# Positive-Characteristic Pigeonhole Bounds and Section 2 Lower Bounds

This module formalizes in Lean under standard Lean axioms the positive-characteristic
doubly-weighted pigeonhole upper bounds, the general lower bounds of Section 2 (Observation 2.1,
Proposition 2.2, and Proposition 2.3), and the characteristic-zero obstruction witnesses for
Krishnendu Paul and Shameek Paul, *$\{\pm 1\}$-weighted zero-sum constants*
(`arXiv:2603.07251v1`).

## Main declarations

- **Positive-characteristic pigeonhole**:
  `hasDoublyWeightedConsecZeroSum_of_ringChar_mul_card_le`,
  `doublyWeightedConsecZeroSum_le_ringChar_mul_card`,
  `doublyWeightedConsecZeroSum_pos_of_ringChar_pos`,
  `doublyWeightedDavenport_pos_of_ringChar_pos`,
  `doublyWeightedDavenport_le_ringChar_mul_card`, and
  `doublyWeightedConsecZeroSum_le_card_sq_of_ringChar_dvd`.
- **Section 2 lower bounds**: `two_le_length_of_isDoublyWeightedZeroSum`,
  `exists_not_hasDoublyWeightedConsecZeroSum_two_mul_sub_one`,
  `two_mul_weightedConsecZeroSum_le_of_pos`, `two_mul_weightedConsecZeroSum_le`,
  `exists_not_hasDoublyWeightedZeroSumSubseq_weightedDavenport`,
  `weightedDavenport_add_one_le_of_pos`, and `weightedDavenport_add_one_le`.
- **Characteristic-zero counterexamples**:
  `not_exists_pos_hasDoublyWeightedZeroSumSubseq_int_zmod_two`,
  `not_exists_pos_hasDoublyWeightedConsecZeroSum_int_zmod_two`,
  `int_zmod_two_counterexample_assumptions`,
  `not_two_mul_weightedConsecZeroSum_le_int_zmod_two`, and
  `not_weightedDavenport_add_one_le_int_zmod_two`.

## Source correspondence

Corresponds to Section 2 (lines 94–117) and the comparison bound $C_{A,B}(M) \le m^2$ in
Section 6 (line 227) of `Plus_minus_1.tex` (`arXiv:2603.07251v1`):
-  (Observation 2.1, lines 98–100): `two_le_length_of_isDoublyWeightedZeroSum`.
-  (Proposition 2.2, lines 102–108): `two_mul_weightedConsecZeroSum_le_of_pos`,
  `two_mul_weightedConsecZeroSum_le`, `exists_not_hasDoublyWeightedConsecZeroSum_two_mul_sub_one`.
-  (Proposition 2.3, lines 110–116): `weightedDavenport_add_one_le_of_pos`,
  `weightedDavenport_add_one_le`, `exists_not_hasDoublyWeightedZeroSumSubseq_weightedDavenport`.

## Formalization Notes

In `arXiv:2603.07251v1`, Section 1 (lines 57–60) defines $D_{A,B}(M)$ and $C_{A,B}(M)$ for
arbitrary nonempty $A, B \subseteq R \setminus \{0\}$ over an arbitrary ring $R$, and Section 2
states $C_{A,B}(M) \ge 2 C_A(M)$ and $D_{A,B}(M) \ge D_A(M) + 1$
over an arbitrary ring $R$. When $\mathrm{char}(R) = 0$ — e.g. $R = \mathbb{Z}$,
$M = \mathbb{Z}/2\mathbb{Z}$, $A = B = \{1\} \subseteq R^\times$ — every nonempty subsequence of
length $r \ge 1$ has scalar weight sum $r > 0$ in $\mathbb{Z}$, so no $k > 0$ satisfies the
defining property (`not_exists_pos_hasDoublyWeightedZeroSumSubseq_int_zmod_two`,
`not_exists_pos_hasDoublyWeightedConsecZeroSum_int_zmod_two`). We prove the obstruction witnesses
unconditionally over any semiring $R$, prove positivity of $C_{A,B}(M)$ and $D_{A,B}(M)$ when
$0 < \mathrm{ringChar}(R)$, and prove the constant bounds under positivity or
$0 < \mathrm{ringChar}(R)$.
-/

public section

open scoped BigOperators List

namespace Papers.arxiv_2603_07251

section PositiveCharacteristic

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Finite M]

/-- **Positive-characteristic consecutive doubly-weighted pigeonhole**: over any ring $R$ and
finite $R$-module $M$, if $A, B \subseteq R$ are nonempty and $0 < \mathrm{ringChar}(R)$, then
every sequence in $M$ of length at least $\mathrm{ringChar}(R) \cdot |M|$ has a consecutive
$(A, B)$-weighted zero-sum subsequence. -/
theorem hasDoublyWeightedConsecZeroSum_of_ringChar_mul_card_le {A B : Set R} (hA : A.Nonempty)
    (hB : B.Nonempty) (hchar : 0 < ringChar R) {S : List M}
    (hS : ringChar R * Nat.card M ≤ S.length) :
    HasDoublyWeightedConsecZeroSum A B S := by
  let _ : Fintype M := Fintype.ofFinite M
  set c := ringChar R
  set n := Nat.card M
  let pref : Fin (n + 1) → M := fun j ↦ (S.take (j.1 * c)).sum
  have hcard : Fintype.card M < Fintype.card (Fin (n + 1)) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  obtain ⟨j₁, j₂, hjne, hpref⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  suffices ∀ x y : Fin (n + 1), x < y → pref x = pref y →
      HasDoublyWeightedConsecZeroSum A B S by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact this j₁ j₂ hlt hpref
    · exact (hjne rfl).elim
    · exact this j₂ j₁ hgt hpref.symm
  intro x y hxy heq
  have hxlt : x.1 * c < y.1 * c := Nat.mul_lt_mul_of_pos_right hxy hchar
  have hyle : y.1 * c ≤ S.length := by
    calc
      y.1 * c ≤ n * c := Nat.mul_le_mul_right c (Nat.le_of_lt_succ y.2)
      _ = c * n := Nat.mul_comm n c
      _ ≤ S.length := hS
  let T : List M := (S.take (y.1 * c)).drop (x.1 * c)
  have hTlen0 : T.length = y.1 * c - x.1 * c := by simp [T, List.length_take_of_le hyle]
  have hTlen : T.length = (y.1 - x.1) * c := hTlen0.trans (Nat.sub_mul y.1 x.1 c).symm
  have hTne : T ≠ [] := List.length_pos_iff.mp (by omega)
  have htake_split : S.take (x.1 * c) ++ T = S.take (y.1 * c) := by
    have h1 : (S.take (y.1 * c)).take (x.1 * c) = S.take (x.1 * c) := by
      rw [List.take_take, Nat.min_eq_left hxlt.le]
    rw [← h1]; exact List.take_append_drop (x.1 * c) (S.take (y.1 * c))
  have hTinf : T <:+: S := ⟨S.take (x.1 * c), S.drop (y.1 * c),
    by rw [htake_split, List.take_append_drop]⟩
  have hTsum : T.sum = 0 := by
    have hadd : (S.take (x.1 * c)).sum + T.sum = (S.take (y.1 * c)).sum := by
      rw [← List.sum_append, htake_split]
    exact add_left_cancel (by rw [add_zero, hadd]; exact heq.symm)
  rcases hA with ⟨a₀, ha₀⟩
  rcases hB with ⟨b₀, hb₀⟩
  rw [hasDoublyWeightedConsecZeroSum_iff]
  refine ⟨T, hTne, hTinf, ?_⟩
  rw [isDoublyWeightedZeroSum_iff]
  refine ⟨fun _ ↦ a₀, fun _ ↦ b₀, fun _ ↦ ha₀, fun _ ↦ hb₀, ?_, ?_⟩
  · have hsum' : ∑ i : Fin T.length, T[i] = 0 := by simpa [Fin.sum_univ_getElem] using hTsum
    rw [← Finset.smul_sum, hsum', smul_zero]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hTlen,
      Nat.cast_mul]
    have hc0 : (c : R) = 0 := ringChar.Nat.cast_ringChar
    rw [hc0, mul_zero, zero_mul]

variable (R M) in
/-- Upper bound $C_{A,B}(M) \le \mathrm{ringChar}(R) \cdot |M|$ for any ring $R$, finite
$R$-module $M$, nonempty $A, B \subseteq R$, and $0 < \mathrm{ringChar}(R)$. -/
theorem doublyWeightedConsecZeroSum_le_ringChar_mul_card {A B : Set R} (hA : A.Nonempty)
    (hB : B.Nonempty) (hchar : 0 < ringChar R) :
    doublyWeightedConsecZeroSum R M A B ≤ ringChar R * Nat.card M :=
  doublyWeightedConsecZeroSum_le_of_forall (Nat.mul_pos hchar Nat.card_pos)
    fun _ hS ↦ hasDoublyWeightedConsecZeroSum_of_ringChar_mul_card_le hA hB hchar hS.ge

variable (R M) in
/-- Positivity of $C_{A,B}(M)$ for any ring $R$, finite $R$-module $M$, nonempty $A, B
\subseteq R$, and $0 < \mathrm{ringChar}(R)$. -/
theorem doublyWeightedConsecZeroSum_pos_of_ringChar_pos {A B : Set R} (hA : A.Nonempty)
    (hB : B.Nonempty) (hchar : 0 < ringChar R) :
    0 < doublyWeightedConsecZeroSum R M A B :=
  (doublyWeightedConsecZeroSum_pos_and_le_of_forall (Nat.mul_pos hchar Nat.card_pos)
    fun _ hS ↦ hasDoublyWeightedConsecZeroSum_of_ringChar_mul_card_le hA hB hchar hS.ge).1

variable (R M) in
/-- Positivity of $D_{A,B}(M)$ for any ring $R$, finite $R$-module $M$, nonempty $A, B
\subseteq R$, and $0 < \mathrm{ringChar}(R)$. -/
theorem doublyWeightedDavenport_pos_of_ringChar_pos {A B : Set R} (hA : A.Nonempty)
    (hB : B.Nonempty) (hchar : 0 < ringChar R) :
    0 < doublyWeightedDavenport R M A B :=
  (doublyWeightedDavenport_le_doublyWeightedConsecZeroSum_of_pos
    (doublyWeightedConsecZeroSum_pos_of_ringChar_pos R M hA hB hchar)).1

variable (R M) in
/-- Upper bound $D_{A,B}(M) \le \mathrm{ringChar}(R) \cdot |M|$ for any ring $R$, finite
$R$-module $M$, nonempty $A, B \subseteq R$, and $0 < \mathrm{ringChar}(R)$. -/
theorem doublyWeightedDavenport_le_ringChar_mul_card {A B : Set R} (hA : A.Nonempty)
    (hB : B.Nonempty) (hchar : 0 < ringChar R) :
    doublyWeightedDavenport R M A B ≤ ringChar R * Nat.card M :=
  (doublyWeightedDavenport_le_doublyWeightedConsecZeroSum_of_pos
    (doublyWeightedConsecZeroSum_pos_of_ringChar_pos R M hA hB hchar)).2.trans
    (doublyWeightedConsecZeroSum_le_ringChar_mul_card R M hA hB hchar)

variable (R M) in
/-- Quadratic upper bound $C_{A,B}(M) \le |M|^2$ for any ring $R$, finite $R$-module $M$, and
nonempty $A, B \subseteq R$ when $0 < \mathrm{ringChar}(R)$ and $\mathrm{ringChar}(R) \mid |M|$. -/
theorem doublyWeightedConsecZeroSum_le_card_sq_of_ringChar_dvd {A B : Set R} (hA : A.Nonempty)
    (hB : B.Nonempty) (hchar : 0 < ringChar R) (hdvd : ringChar R ∣ Nat.card M) :
    doublyWeightedConsecZeroSum R M A B ≤ Nat.card M ^ 2 := by
  have hle : ringChar R ≤ Nat.card M := Nat.le_of_dvd Nat.card_pos hdvd
  calc
    doublyWeightedConsecZeroSum R M A B ≤ ringChar R * Nat.card M :=
      doublyWeightedConsecZeroSum_le_ringChar_mul_card R M hA hB hchar
    _ ≤ Nat.card M * Nat.card M := Nat.mul_le_mul_right _ hle
    _ = Nat.card M ^ 2 := (sq (Nat.card M)).symm

end PositiveCharacteristic

section LowerBounds

private lemma isWeightedZeroSum_of_append_zero_right {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {A : Set R} {T₁ T₂ : List M} (h0 : ∀ x ∈ T₂, x = 0)
    (h : (T₁ ++ T₂).IsWeightedZeroSum A) : T₁.IsWeightedZeroSum A := by
  have hp : (T₂ ++ T₁).IsWeightedZeroSum A :=
    (isWeightedZeroSum_perm_iff List.perm_append_comm).mp h
  rcases List.isWeightedZeroSum_iff.mp hp with ⟨a, ha, hsum⟩
  rw [List.isWeightedZeroSum_iff]
  let a₁ : Fin T₁.length → R := fun j ↦ a ((Fin.natAdd T₂.length j).cast List.length_append.symm)
  refine ⟨a₁, fun j ↦ ha _, ?_⟩
  have hsplit : ∑ i : Fin (T₂ ++ T₁).length, a i • (T₂ ++ T₁)[i] =
      ∑ j : Fin T₁.length, a₁ j • T₁[j] := by
    refine (Fintype.sum_equiv (finCongr List.length_append) _
      (fun i : Fin (T₂.length + T₁.length) ↦
        a (i.cast List.length_append.symm) • (T₂ ++ T₁)[i.1]) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]
    have hl : ∑ i : Fin T₂.length, a ((Fin.castAdd T₁.length i).cast List.length_append.symm) •
        (T₂ ++ T₁)[(Fin.castAdd T₁.length i).1] = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        change a _ • (T₂ ++ T₁)[i.1] = 0
        rw [List.getElem_append_left i.2, h0 T₂[i.1] (List.getElem_mem i.2), smul_zero]
    have hr : ∑ j : Fin T₁.length, a ((Fin.natAdd T₂.length j).cast List.length_append.symm) •
        (T₂ ++ T₁)[(Fin.natAdd T₂.length j).1] = ∑ j : Fin T₁.length, a₁ j • T₁[j] :=
      Finset.sum_congr rfl fun j _ ↦ by simp [a₁, List.getElem_append_right]
    rw [hl, hr, zero_add]
  exact hsplit.symm.trans hsum

/-- Every nonempty $(A, B)$-weighted zero-sum sequence over a semiring $R$ and module $M$ with
$0 \notin A \cup B$ and either $A \subseteq R^\times$ or $B \subseteq R^\times$ has length at
least $2$. -/
theorem two_le_length_of_isDoublyWeightedZeroSum {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {A B : Set R} {T : List M} (hne : T ≠ []) (h0A : (0 : R) ∉ A)
    (h0B : (0 : R) ∉ B) (hunit : (∀ a ∈ A, IsUnit a) ∨ (∀ b ∈ B, IsUnit b))
    (hT : IsDoublyWeightedZeroSum A B T) : 2 ≤ T.length := by
  have hpos : 0 < T.length := List.length_pos_iff.mpr hne
  by_contra hlt
  rcases List.length_eq_one_iff.mp (by omega : T.length = 1) with ⟨x, rfl⟩
  rcases isDoublyWeightedZeroSum_singleton.mp hT with ⟨a, ha, b, hb, -, hba⟩
  rcases hunit with hAu | hBu
  · rcases hAu a ha with ⟨u, rfl⟩
    have hb0 : b = 0 := by
      calc b = b * ((u : R) * ↑u⁻¹) := by simp
        _ = (b * u) * ↑u⁻¹ := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hba, zero_mul]
    exact h0B (hb0 ▸ hb)
  · rcases hBu b hb with ⟨u, rfl⟩
    have ha0 : a = 0 := by
      calc a = ((↑u⁻¹ : R) * u) * a := by simp
        _ = (↑u⁻¹ : R) * (u * a) := mul_assoc _ _ _
        _ = 0 := by rw [hba, mul_zero]
    exact h0A (ha0 ▸ ha)

private def altZeroSeq {M : Type*} [Zero M] : List M → List M
  | [] => [0]
  | x :: tl => 0 :: x :: altZeroSeq tl

private lemma altZeroSeq_length {M : Type*} [Zero M] :
    ∀ L : List M, (altZeroSeq L).length = 2 * L.length + 1
  | [] => rfl
  | _ :: tl => by simp [altZeroSeq, altZeroSeq_length tl]; omega

private lemma altZeroSeq_getElem_even {M : Type*} [Zero M] :
    ∀ {L : List M} {j : ℕ} (hj : j < (altZeroSeq L).length), j % 2 = 0 → (altZeroSeq L)[j] = 0
  | [], 0, _, _ => rfl
  | [], j + 1, hj, _ => by simp [altZeroSeq] at hj
  | _ :: _, 0, _, _ => rfl
  | _ :: _, 1, _, hev => by omega
  | _ :: tl, j + 2, hj, hev => altZeroSeq_getElem_even (L := tl) (by simpa [altZeroSeq] using hj)
      (by omega)

private lemma altZeroSeq_getElem_odd {M : Type*} [Zero M] :
    ∀ {L : List M} {i : ℕ} (hi : i < L.length),
      (altZeroSeq L)[2 * i + 1]'(by rw [altZeroSeq_length]; omega) = L[i]
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: tl, i + 1, hi => by
    have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
    have hidx : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
    simpa [altZeroSeq, hidx] using altZeroSeq_getElem_odd hi'

/-- Unconditional extremal witness for the consecutive lower bound: over any semiring $R$ and
finite $R$-module $M$, if $A \subseteq R$ is nonempty, $0 \notin A \cup B$, and either
$A \subseteq R^\times$ or $B \subseteq R^\times$, then there exists a sequence in $M$ of length
$2 C_A(M) - 1$ having no consecutive $(A, B)$-weighted zero-sum subsequence. -/
theorem exists_not_hasDoublyWeightedConsecZeroSum_two_mul_sub_one {R M : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [Finite M] {A B : Set R} (hA : A.Nonempty)
    (h0A : (0 : R) ∉ A) (h0B : (0 : R) ∉ B)
    (hunit : (∀ a ∈ A, IsUnit a) ∨ (∀ b ∈ B, IsUnit b)) :
    ∃ S : List M, S.length = 2 * Module.weightedConsecZeroSum R M A - 1 ∧
      ¬ HasDoublyWeightedConsecZeroSum A B S := by
  have hk1 : 1 ≤ Module.weightedConsecZeroSum R M A := Module.one_le_weightedConsecZeroSum R M hA
  rcases Module.exists_not_hasWeightedConsecZeroSum_sub_one R M hA with ⟨S', hS'len, hS'not⟩
  refine ⟨altZeroSeq S', by rw [altZeroSeq_length, hS'len]; omega, ?_⟩
  rw [hasDoublyWeightedConsecZeroSum_iff]
  rintro ⟨T, hTne, ⟨L₀, R₀, hLR⟩, hT⟩
  have hT2 : 2 ≤ T.length := two_le_length_of_isDoublyWeightedZeroSum hTne h0A h0B hunit hT
  rcases List.isWeightedZeroSum_iff.mp hT.isWeightedZeroSum with ⟨a, ha, hsum⟩
  let s := L₀.length
  have hst : s + T.length ≤ 2 * S'.length + 1 := by
    have := congrArg List.length hLR
    rw [List.length_append, List.length_append, altZeroSeq_length] at this; omega
  have hTget : ∀ m : Fin T.length,
      T[m] = (altZeroSeq S')[s + m.1]'(by rw [altZeroSeq_length]; omega) := by
    intro m
    have hLR' : L₀ ++ (T ++ R₀) = altZeroSeq S' := by rwa [← List.append_assoc]
    have h1 : (L₀ ++ (T ++ R₀))[s + m.1]'(by rw [hLR', altZeroSeq_length]; omega) =
        (T ++ R₀)[m.1]'(by rw [List.length_append]; omega) := by
      simp [s, List.getElem_append_right]
    have h2 : (T ++ R₀)[m.1]'(by rw [List.length_append]; omega) = T[m] :=
      List.getElem_append_left m.2
    simpa [hLR'] using (h1.trans h2).symm
  let p := s / 2
  let q := (s + T.length) / 2
  have hpq : p < q := by dsimp [p, q]; omega
  have hqle : q ≤ S'.length := by dsimp [q]; omega
  let U : List M := (S'.take q).drop p
  have hUlen : U.length = q - p := by simp [U, List.length_take_of_le hqle]
  have hUne : U ≠ [] := List.length_pos_iff.mp (by omega)
  have hUinf : U <:+: S' := List.infix_iff_suffix_prefix.mpr
    ⟨S'.take q, List.drop_suffix _ _, List.take_prefix _ _⟩
  let emb : Fin U.length ↪ Fin T.length :=
    ⟨fun r ↦ ⟨2 * (p + r.1) + 1 - s, by have := r.2; dsimp [p, q] at *; omega⟩,
     fun r₁ r₂ h ↦ Fin.ext (by
       have hv : 2 * (p + r₁.1) + 1 - s = 2 * (p + r₂.1) + 1 - s := congrArg Fin.val h
       dsimp [p] at hv; omega)⟩
  have hUzs : U.IsWeightedZeroSum A := by
    rw [List.isWeightedZeroSum_iff]
    refine ⟨fun r ↦ a (emb r), fun r ↦ ha (emb r), ?_⟩
    have hterm : ∀ r : Fin U.length, a (emb r) • U[r] = a (emb r) • T[emb r] := by
      intro r
      have hr : r.1 < q - p := hUlen ▸ r.2
      have hUget : U[r] = S'[p + r.1]'(by omega) := by simp [U]
      have hemb_val : (emb r).1 = 2 * (p + r.1) + 1 - s := rfl
      have hidx : s + (emb r).1 = 2 * (p + r.1) + 1 := by rw [hemb_val]; dsimp [p]; omega
      have hTeq : T[emb r] = S'[p + r.1]'(by omega) := by
        rw [hTget (emb r)]; simpa [hidx] using altZeroSeq_getElem_odd (L := S') (i := p + r.1)
          (by omega)
      rw [hUget, hTeq]
    calc
      ∑ r : Fin U.length, a (emb r) • U[r]
        = ∑ r : Fin U.length, a (emb r) • T[emb r] := Finset.sum_congr rfl fun r _ ↦ hterm r
      _ = ∑ m ∈ Finset.univ.map emb, a m • T[m] :=
          (Finset.sum_map Finset.univ emb fun m ↦ a m • T[m]).symm
      _ = ∑ m : Fin T.length, a m • T[m] := by
          refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
          have hev : (s + m.1) % 2 = 0 := by
            by_contra hodd
            let idx := (s + m.1) / 2
            have hidx_bounds : p ≤ idx ∧ idx < q := by
              have := m.2; dsimp [p, q, idx]; omega
            let r₀ : Fin U.length := ⟨idx - p, by omega⟩
            have hemb : emb r₀ = m := Fin.ext (by
              change 2 * (p + (idx - p)) + 1 - s = m.1; dsimp [p, idx]; omega)
            exact hm (Finset.mem_map.mpr ⟨r₀, Finset.mem_univ r₀, hemb⟩)
          rw [hTget m, altZeroSeq_getElem_even _ hev, smul_zero]
      _ = 0 := hsum
  exact hS'not (List.hasWeightedConsecZeroSum_iff.mpr ⟨U, hUne, hUinf, hUzs⟩)

/-- Lower bound $2 C_A(M) \le C_{A,B}(M)$ over any semiring $R$ and finite $R$-module $M$ whenever
$C_{A,B}(M) > 0$, $A$ is nonempty, $0 \notin A \cup B$, and either $A \subseteq R^\times$ or
$B \subseteq R^\times$. -/
theorem two_mul_weightedConsecZeroSum_le_of_pos {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [Finite M] {A B : Set R} (hA : A.Nonempty) (h0A : (0 : R) ∉ A)
    (h0B : (0 : R) ∉ B) (hunit : (∀ a ∈ A, IsUnit a) ∨ (∀ b ∈ B, IsUnit b))
    (hpos : 0 < doublyWeightedConsecZeroSum R M A B) :
    2 * Module.weightedConsecZeroSum R M A ≤ doublyWeightedConsecZeroSum R M A B := by
  have hk1 : 1 ≤ Module.weightedConsecZeroSum R M A := Module.one_le_weightedConsecZeroSum R M hA
  have hlt := (lt_doublyWeightedConsecZeroSum_iff_of_pos hpos).mpr
    (exists_not_hasDoublyWeightedConsecZeroSum_two_mul_sub_one hA h0A h0B hunit)
  omega

/-- Consecutive lower bound $2 C_A(M) \le C_{A,B}(M)$ over a ring $R$ of positive characteristic
and a finite $R$-module $M$ when $A, B \subseteq R \setminus \{0\}$ are nonempty and either
$A \subseteq R^\times$ or $B \subseteq R^\times$. -/
theorem two_mul_weightedConsecZeroSum_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Finite M] {A B : Set R} (hA : A.Nonempty) (hB : B.Nonempty) (h0A : (0 : R) ∉ A)
    (h0B : (0 : R) ∉ B) (hunit : (∀ a ∈ A, IsUnit a) ∨ (∀ b ∈ B, IsUnit b))
    (hchar : 0 < ringChar R) :
    2 * Module.weightedConsecZeroSum R M A ≤ doublyWeightedConsecZeroSum R M A B :=
  two_mul_weightedConsecZeroSum_le_of_pos hA h0A h0B hunit
    (doublyWeightedConsecZeroSum_pos_of_ringChar_pos R M hA hB hchar)

/-- Unconditional extremal witness for the Davenport lower bound: over any semiring $R$ and finite
$R$-module $M$, if $A \subseteq R$ is nonempty, $0 \notin A \cup B$, and either
$A \subseteq R^\times$ or $B \subseteq R^\times$, then there exists a sequence in $M$ of length
$D_A(M)$ having no $(A, B)$-weighted zero-sum subsequence. -/
theorem exists_not_hasDoublyWeightedZeroSumSubseq_weightedDavenport {R M : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [Finite M] {A B : Set R} (hA : A.Nonempty)
    (h0A : (0 : R) ∉ A) (h0B : (0 : R) ∉ B)
    (hunit : (∀ a ∈ A, IsUnit a) ∨ (∀ b ∈ B, IsUnit b)) :
    ∃ S : List M, S.length = Module.weightedDavenport R M A ∧
      ¬ HasDoublyWeightedZeroSumSubseq A B S := by
  have hk1 : 1 ≤ Module.weightedDavenport R M A := Module.one_le_weightedDavenport R M hA
  rcases Module.exists_not_hasWeightedZeroSumSubseq_sub_one R M hA with ⟨S', hS'len, hS'not⟩
  refine ⟨S' ++ [0], by simp [hS'len]; omega, ?_⟩
  rw [hasDoublyWeightedZeroSumSubseq_iff]
  rintro ⟨T, hTne, hTsub, hT⟩
  have hT2 : 2 ≤ T.length := two_le_length_of_isDoublyWeightedZeroSum hTne h0A h0B hunit hT
  rcases List.sublist_append_iff.mp hTsub with ⟨T₁, T₂, rfl, hT₁, hT₂⟩
  have hT₂len : T₂.length ≤ 1 := by simpa using hT₂.length_le
  have hT₁ne : T₁ ≠ [] := by
    rw [← List.length_pos_iff]; rw [List.length_append] at hT2; omega
  have h0 : ∀ x ∈ T₂, x = (0 : M) := fun x hx ↦ List.mem_singleton.mp (hT₂.subset hx)
  exact hS'not (List.hasWeightedZeroSumSubseq_iff.mpr
    ⟨T₁, hT₁ne, hT₁, isWeightedZeroSum_of_append_zero_right h0 hT.isWeightedZeroSum⟩)

/-- Lower bound $D_A(M) + 1 \le D_{A,B}(M)$ over any semiring $R$ and finite $R$-module $M$
whenever $D_{A,B}(M) > 0$, $A$ is nonempty, $0 \notin A \cup B$, and either $A \subseteq R^\times$
or $B \subseteq R^\times$. -/
theorem weightedDavenport_add_one_le_of_pos {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [Finite M] {A B : Set R} (hA : A.Nonempty) (h0A : (0 : R) ∉ A)
    (h0B : (0 : R) ∉ B) (hunit : (∀ a ∈ A, IsUnit a) ∨ (∀ b ∈ B, IsUnit b))
    (hpos : 0 < doublyWeightedDavenport R M A B) :
    Module.weightedDavenport R M A + 1 ≤ doublyWeightedDavenport R M A B := by
  have hlt := (lt_doublyWeightedDavenport_iff_of_pos hpos).mpr
    (exists_not_hasDoublyWeightedZeroSumSubseq_weightedDavenport hA h0A h0B hunit)
  omega

/-- Davenport lower bound $D_A(M) + 1 \le D_{A,B}(M)$ over a ring $R$ of positive characteristic
and a finite $R$-module $M$ when $A, B \subseteq R \setminus \{0\}$ are nonempty and either
$A \subseteq R^\times$ or $B \subseteq R^\times$. -/
theorem weightedDavenport_add_one_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Finite M] {A B : Set R} (hA : A.Nonempty) (hB : B.Nonempty) (h0A : (0 : R) ∉ A)
    (h0B : (0 : R) ∉ B) (hunit : (∀ a ∈ A, IsUnit a) ∨ (∀ b ∈ B, IsUnit b))
    (hchar : 0 < ringChar R) :
    Module.weightedDavenport R M A + 1 ≤ doublyWeightedDavenport R M A B :=
  weightedDavenport_add_one_le_of_pos hA h0A h0B hunit
    (doublyWeightedDavenport_pos_of_ringChar_pos R M hA hB hchar)

/-- Characteristic-zero counterexample for `HasDoublyWeightedZeroSumSubseq`: over $R = \mathbb{Z}$
and the finite $\mathbb{Z}$-module $M = \mathbb{Z}/2\mathbb{Z}$ with unit weight sets
$A = B = \{1\} \subseteq \mathbb{Z}^\times$, no positive integer $k$ forces every length-$k$
sequence to have a $(\{1\}, \{1\})$-weighted zero-sum subsequence. -/
theorem not_exists_pos_hasDoublyWeightedZeroSumSubseq_int_zmod_two :
    ¬ ∃ k : ℕ, 0 < k ∧ ∀ S : List (ZMod 2), S.length = k →
      HasDoublyWeightedZeroSumSubseq ({1} : Set ℤ) ({1} : Set ℤ) S := by
  rintro ⟨k, _, hall⟩
  rcases hasDoublyWeightedZeroSumSubseq_iff.mp
    (hall (List.replicate k 0) List.length_replicate) with ⟨T, hne, _, hT⟩
  have hlen0 : (T.length : ℤ) = 0 := (isDoublyWeightedZeroSum_singleton_one_both.mp hT).2
  exact hne (List.length_eq_zero_iff.mp (Int.natCast_eq_zero.mp hlen0))

/-- Characteristic-zero counterexample for `HasDoublyWeightedConsecZeroSum`: over $R = \mathbb{Z}$
and $M = \mathbb{Z}/2\mathbb{Z}$ with $A = B = \{1\} \subseteq \mathbb{Z}^\times$, no positive
integer $k$ forces every length-$k$ sequence to have a consecutive $(\{1\}, \{1\})$-weighted
zero-sum subsequence. -/
theorem not_exists_pos_hasDoublyWeightedConsecZeroSum_int_zmod_two :
    ¬ ∃ k : ℕ, 0 < k ∧ ∀ S : List (ZMod 2), S.length = k →
      HasDoublyWeightedConsecZeroSum ({1} : Set ℤ) ({1} : Set ℤ) S :=
  fun ⟨k, hk, hall⟩ ↦ not_exists_pos_hasDoublyWeightedZeroSumSubseq_int_zmod_two
    ⟨k, hk, fun S hS ↦ (hall S hS).hasDoublyWeightedZeroSumSubseq⟩

/-- Verification that $R = \mathbb{Z}$, $M = \mathbb{Z}/2\mathbb{Z}$, and $A = B = \{1\}$ satisfy
all standing and local hypotheses ($A, B$ nonempty subsets of $R^\times \subseteq R \setminus
\{0\}$ on a nontrivial finite $R$-module), while `doublyWeightedDavenport` and
`doublyWeightedConsecZeroSum` vanish in characteristic zero. -/
theorem int_zmod_two_counterexample_assumptions :
    ({1} : Set ℤ).Nonempty ∧ (0 : ℤ) ∉ ({1} : Set ℤ) ∧
      (∀ a ∈ ({1} : Set ℤ), IsUnit a) ∧ Nontrivial (ZMod 2) ∧
      doublyWeightedDavenport ℤ (ZMod 2) ({1} : Set ℤ) ({1} : Set ℤ) = 0 ∧
      doublyWeightedConsecZeroSum ℤ (ZMod 2) ({1} : Set ℤ) ({1} : Set ℤ) = 0 := by
  refine ⟨Set.singleton_nonempty 1, by simp, fun a ha ↦ ?_, inferInstance, ?_, ?_⟩
  · rw [Set.mem_singleton_iff.mp ha]; exact isUnit_one
  · have he : {k : ℕ | 0 < k ∧ ∀ S : List (ZMod 2), S.length = k →
        HasDoublyWeightedZeroSumSubseq ({1} : Set ℤ) ({1} : Set ℤ) S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk ↦
        not_exists_pos_hasDoublyWeightedZeroSumSubseq_int_zmod_two ⟨k, hk⟩
    rw [doublyWeightedDavenport_def, he, Nat.sInf_empty]
  · have he : {k : ℕ | 0 < k ∧ ∀ S : List (ZMod 2), S.length = k →
        HasDoublyWeightedConsecZeroSum ({1} : Set ℤ) ({1} : Set ℤ) S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk ↦
        not_exists_pos_hasDoublyWeightedConsecZeroSum_int_zmod_two ⟨k, hk⟩
    rw [doublyWeightedConsecZeroSum_def, he, Nat.sInf_empty]

/-- Explicit disproof of the characteristic-unrestricted consecutive lower bound
$2 C_A(M) \le C_{A,B}(M)$ at $R = \mathbb{Z}$, $M = \mathbb{Z}/2\mathbb{Z}$, and
$A = B = \{1\}$. -/
theorem not_two_mul_weightedConsecZeroSum_le_int_zmod_two :
    ¬ (2 * Module.weightedConsecZeroSum ℤ (ZMod 2) ({1} : Set ℤ) ≤
      doublyWeightedConsecZeroSum ℤ (ZMod 2) ({1} : Set ℤ) ({1} : Set ℤ)) := by
  have h0 := int_zmod_two_counterexample_assumptions.2.2.2.2.2
  have h1 := Module.one_le_weightedConsecZeroSum ℤ (ZMod 2) (Set.singleton_nonempty 1)
  omega

/-- Explicit disproof of the characteristic-unrestricted Davenport lower bound
$D_A(M) + 1 \le D_{A,B}(M)$ at $R = \mathbb{Z}$, $M = \mathbb{Z}/2\mathbb{Z}$, and
$A = B = \{1\}$. -/
theorem not_weightedDavenport_add_one_le_int_zmod_two :
    ¬ (Module.weightedDavenport ℤ (ZMod 2) ({1} : Set ℤ) + 1 ≤
      doublyWeightedDavenport ℤ (ZMod 2) ({1} : Set ℤ) ({1} : Set ℤ)) := by
  have h0 := int_zmod_two_counterexample_assumptions.2.2.2.2.1
  omega

end LowerBounds

end Papers.arxiv_2603_07251
