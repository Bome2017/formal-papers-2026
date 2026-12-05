module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, "Data
   Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection
   Profiles", arXiv:2609.10989 (v1), https://arxiv.org/abs/2609.10989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_10989.RedundancyBounds

/-!
# Classical Plotkin and Sphere-Packing Bounds for FCSPC-DP

This module formalizes Section 7 (`\label{sec:bounds}`) of Anamika Singh and Abhay Kumar Singh,
*"Data Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection
Profiles"* (`arXiv:2609.10989v1`):

1. **Irregular $b$-symbol and pair Plotkin bounds**: `IsBSymbolMatrixCode`,
   `minLengthBSymbolMatrix` ($N_b(\boldsymbol{B})$), the irregular $b$-symbol Plotkin bound
   `minLengthBSymbolMatrix_plotkin`, its $b = 2$ specialization `minLengthPairMatrix_plotkin` on
   $N_p(\boldsymbol{B})$, and the J-PDM Plotkin lower bound `optRedundancyPair_plotkin_jpdm`.
2. **Preimage-profile Plotkin bounds**: `fibreSqSum` ($\Phi_f$), the preimage-profile Plotkin
   bound `optRedundancyPair_plotkin` on $r_p^f(k, d_d, d_f)$, and its plain FCSPC specialization
   `optRedundancyPairPlain_plotkin` on $r_p^f(k, d_f)$.
3. **Sphere-packing bounds**: `minFibreCard` ($\ell$), `minUnionPairBallCard`,
   `minUnionSeparatedPairBallCard`, `spherePackMinLengthFCSPC`, `spherePackMinLengthFCSPCDP`,
   `spherePackMinLengthExplicit`, and the three sphere-packing bounds
   `spherePackMinLengthFCSPC_le_length` / `optRedundancyPairPlain_ge_spherePack`,
   `spherePackMinLengthFCSPCDP_le_length` / `optRedundancyPair_ge_spherePack`, and
   `spherePackMinLengthExplicit_le_dp` / `optRedundancyPair_ge_spherePack_explicit`.

## Main declarations

* `Papers.«arxiv-2609.10989».IsBSymbolMatrixCode`,
  `Papers.«arxiv-2609.10989».minLengthBSymbolMatrix`,
  `Papers.«arxiv-2609.10989».minLengthBSymbolMatrix_two_eq`,
  `Papers.«arxiv-2609.10989».minLengthBSymbolMatrix_plotkin`,
  `Papers.«arxiv-2609.10989».minLengthPairMatrix_plotkin`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_plotkin_jpdm`.
* `Papers.«arxiv-2609.10989».fibreSqSum`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_plotkin`,
  `Papers.«arxiv-2609.10989».optRedundancyPairPlain_plotkin`.
* `Papers.«arxiv-2609.10989».minFibreCard`,
  `Papers.«arxiv-2609.10989».minUnionPairBallCard`,
  `Papers.«arxiv-2609.10989».minUnionSeparatedPairBallCard`,
  `Papers.«arxiv-2609.10989».spherePackMinLengthFCSPC`,
  `Papers.«arxiv-2609.10989».spherePackMinLengthFCSPCDP`,
  `Papers.«arxiv-2609.10989».spherePackMinLengthExplicit`,
  `Papers.«arxiv-2609.10989».spherePackMinLengthFCSPC_le_length`,
  `Papers.«arxiv-2609.10989».optRedundancyPairPlain_ge_spherePack`,
  `Papers.«arxiv-2609.10989».spherePackMinLengthFCSPCDP_le_length`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_ge_spherePack`,
  `Papers.«arxiv-2609.10989».spherePackMinLengthExplicit_le_dp`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_ge_spherePack_explicit`.

## Source correspondence

* `\label{lem:plotkin-b}`: `IsBSymbolMatrixCode`, `minLengthBSymbolMatrix`,
  `minLengthBSymbolMatrix_plotkin`.
* `\label{lem:plotkin-qary}`: `minLengthPairMatrix_plotkin`.
* `\label{cor:plotkin-jpdm}`: `optRedundancyPair_plotkin_jpdm`.
* `\label{thm:plotkin}`: `fibreSqSum`, `optRedundancyPair_plotkin`.
* `\label{cor:plotkin-fcspc}`: `optRedundancyPairPlain_plotkin`.
* `\label{thm:sphere-pack-fcspc}`: `minFibreCard`, `minUnionPairBallCard`,
  `spherePackMinLengthFCSPC`, `spherePackMinLengthFCSPC_le_length`,
  `optRedundancyPairPlain_ge_spherePack`.
* `\label{thm:sphere-pack-dp}`: `minUnionSeparatedPairBallCard`,
  `spherePackMinLengthFCSPCDP`, `spherePackMinLengthFCSPCDP_le_length`,
  `optRedundancyPair_ge_spherePack`.
* `\label{cor:sphere-pack-explicit}`: `spherePackMinLengthExplicit`,
  `spherePackMinLengthExplicit_le_dp`, `optRedundancyPair_ge_spherePack_explicit`.
-/

@[expose] public section

namespace Papers.arxiv_2609_10989

open TauCeti Finset

/-! ### 1. Irregular $b$-Symbol and Pair Plotkin Bounds -/

section IrregularPlotkin

/-- Predicate that `p : Fin M → (Fin r → F)` realizes a `B`-irregular-$b$-symbol-distance
code: `B i j ≤ bSymbolDist b (p i) (p j)` for all `i, j : Fin M`. -/
def IsBSymbolMatrixCode {M r : ℕ} {F : Type*} [DecidableEq F]
    (b : ℕ) (B : Matrix (Fin M) (Fin M) ℕ) (p : Fin M → (Fin r → F)) : Prop :=
  ∀ i j : Fin M, B i j ≤ bSymbolDist b (p i) (p j)

/-- Definitional expansion of `IsBSymbolMatrixCode`. -/
theorem isBSymbolMatrixCode_def {M r : ℕ} {F : Type*} [DecidableEq F]
    (b : ℕ) (B : Matrix (Fin M) (Fin M) ℕ) (p : Fin M → (Fin r → F)) :
    IsBSymbolMatrixCode b B p = ∀ i j : Fin M, B i j ≤ bSymbolDist b (p i) (p j) := rfl

/-- Equivalence characterization of `IsBSymbolMatrixCode`. -/
@[simp, grind =]
theorem isBSymbolMatrixCode_iff {M r : ℕ} {F : Type*} [DecidableEq F]
    {b : ℕ} {B : Matrix (Fin M) (Fin M) ℕ} {p : Fin M → (Fin r → F)} :
    IsBSymbolMatrixCode b B p ↔ ∀ i j : Fin M, B i j ≤ bSymbolDist b (p i) (p j) := Iff.rfl

/-- At `b = 2`, `IsBSymbolMatrixCode` coincides with `IsPairMatrixCode`. -/
theorem isBSymbolMatrixCode_two_iff {M r : ℕ} {F : Type*} [DecidableEq F]
    {B : Matrix (Fin M) (Fin M) ℕ} {p : Fin M → (Fin r → F)} :
    IsBSymbolMatrixCode 2 B p ↔ IsPairMatrixCode B p := Iff.rfl

/-- Minimum length `N_b(B)` of an irregular-$b$-symbol-distance code realizing `B` over `F`. -/
noncomputable def minLengthBSymbolMatrix (F : Type*) [DecidableEq F] (b : ℕ) {M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) : ℕ :=
  sInf {r : ℕ | ∃ p : Fin M → (Fin r → F), IsBSymbolMatrixCode b B p}

/-- Definitional expansion of `minLengthBSymbolMatrix`. -/
theorem minLengthBSymbolMatrix_def (F : Type*) [DecidableEq F] (b : ℕ) {M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) :
    minLengthBSymbolMatrix F b B =
      sInf {r : ℕ | ∃ p : Fin M → (Fin r → F), IsBSymbolMatrixCode b B p} := rfl

/-- At `b = 2`, `minLengthBSymbolMatrix` coincides with `minLengthPairMatrix`. -/
@[simp, grind =]
theorem minLengthBSymbolMatrix_two_eq (F : Type*) [DecidableEq F] {M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) :
    minLengthBSymbolMatrix F 2 B = minLengthPairMatrix F B := rfl

/-- Upper bound on `minLengthBSymbolMatrix` from any realizing code. -/
theorem minLengthBSymbolMatrix_le {F : Type*} [DecidableEq F] {b M r : ℕ}
    {B : Matrix (Fin M) (Fin M) ℕ} {p : Fin M → (Fin r → F)}
    (hp : IsBSymbolMatrixCode b B p) :
    minLengthBSymbolMatrix F b B ≤ r :=
  Nat.sInf_le ⟨p, hp⟩

private lemma hammingDist_le_bSymbolDist_of_pos {b n : ℕ} (hb : 1 ≤ b) {α : Type*} [DecidableEq α]
    (x y : Fin n → α) :
    hammingDist x y ≤ bSymbolDist b x y := by
  rw [bSymbolDist_def, hammingDist, hammingDist]
  refine Finset.card_le_card fun t ht ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at ht ⊢
  intro heq
  have h0 := congrFun heq ⟨0, hb⟩
  simp only [bSymbolRead_apply, pow_zero, Equiv.Perm.one_apply] at h0
  exact ht h0

/-- Existence of a `B`-irregular-$b$-symbol-distance code when `1 ≤ b` and `B` has vanishing
diagonal over a field `F`. -/
theorem exists_isBSymbolMatrixCode {F : Type*} [Field F] [DecidableEq F] {b : ℕ} (hb : 1 ≤ b)
    {M : ℕ} (B : Matrix (Fin M) (Fin M) ℕ) (hdiag : ∀ i, B i i = 0) :
    ∃ r : ℕ, ∃ p : Fin M → (Fin r → F), IsBSymbolMatrixCode b B p := by
  let Bmax := (Finset.univ ×ˢ Finset.univ).sup fun ij : Fin M × Fin M ↦ B ij.1 ij.2
  obtain ⟨r, p, hp⟩ := exists_isHammingDistCode (F := F) M Bmax
  refine ⟨r, p, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · let ij : Fin M × Fin M := (i, j)
    have hle : B i j ≤ Bmax :=
      Finset.le_sup (f := fun q : Fin M × Fin M ↦ B q.1 q.2)
        (Finset.mem_product.mpr ⟨Finset.mem_univ ij.1, Finset.mem_univ ij.2⟩)
    exact hle.trans ((hp.2 i j hij).trans (hammingDist_le_bSymbolDist_of_pos hb (p i) (p j)))

/-- Attainment of `minLengthBSymbolMatrix F b B` when `1 ≤ b` and `B` has vanishing diagonal
over a field `F`. -/
theorem exists_isBSymbolMatrixCode_eq {F : Type*} [Field F] [DecidableEq F] {b : ℕ}
    (hb : 1 ≤ b) {M : ℕ} (B : Matrix (Fin M) (Fin M) ℕ) (hdiag : ∀ i, B i i = 0) :
    ∃ p : Fin M → (Fin (minLengthBSymbolMatrix F b B) → F), IsBSymbolMatrixCode b B p :=
  Nat.sInf_mem (s := {r : ℕ | ∃ p : Fin M → (Fin r → F), IsBSymbolMatrixCode b B p})
    (exists_isBSymbolMatrixCode (F := F) hb B hdiag)

private lemma coord_eq_sum_sq_count {M N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin M → (Fin N → α)) (c : Fin N) :
    (∑ i : Fin M, ∑ j : Fin M, if y i c = y j c then (1 : ℕ) else 0) =
      ∑ a : α, (Finset.univ.filter fun i : Fin M ↦ y i c = a).card ^ 2 := by
  have hterm (i j : Fin M) :
      (if y i c = y j c then (1 : ℕ) else 0) =
        ∑ a : α, (if y i c = a then (1 : ℕ) else 0) * (if y j c = a then 1 else 0) := by
    by_cases hij : y i c = y j c
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hia : y i c = a
      · subst hia; simp [Ne.symm hij]
      · simp [hia]
  simp_rw [hterm, Finset.card_filter, sq, Finset.sum_mul_sum]
  calc
    (∑ i : Fin M, ∑ j : Fin M, ∑ a : α,
        (if y i c = a then 1 else 0) * (if y j c = a then 1 else 0))
      = ∑ i : Fin M, ∑ a : α, ∑ j : Fin M,
          (if y i c = a then 1 else 0) * (if y j c = a then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a : α, ∑ i : Fin M, ∑ j : Fin M,
          (if y i c = a then 1 else 0) * (if y j c = a then 1 else 0) :=
        Finset.sum_comm

private lemma coord_ne_sum_eq_sq_sub {M N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin M → (Fin N → α)) (c : Fin N) :
    (∑ i : Fin M, ∑ j : Fin M, if y i c ≠ y j c then (1 : ℕ) else 0) =
      M ^ 2 - ∑ a : α, (Finset.univ.filter fun i : Fin M ↦ y i c = a).card ^ 2 := by
  have htot :
      (∑ i : Fin M, ∑ j : Fin M, if y i c ≠ y j c then (1 : ℕ) else 0) +
        (∑ i : Fin M, ∑ j : Fin M, if y i c = y j c then (1 : ℕ) else 0) = M ^ 2 := by
    simp_rw [← Finset.sum_add_distrib]
    have h1 (i j : Fin M) :
        (if y i c ≠ y j c then 1 else 0) + (if y i c = y j c then 1 else 0) = 1 := by
      by_cases h : y i c = y j c <;> simp [h]
    simp_rw [h1]
    simp [sq]
  rw [coord_eq_sum_sq_count] at htot
  omega

private lemma sum_hammingDist_indexed_eq {M N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (y : Fin M → (Fin N → α)) :
    (∑ i : Fin M, ∑ j : Fin M, hammingDist (y i) (y j)) =
      ∑ c : Fin N, (M ^ 2 - ∑ a : α, (Finset.univ.filter fun i : Fin M ↦ y i c = a).card ^ 2) := by
  calc
    (∑ i : Fin M, ∑ j : Fin M, hammingDist (y i) (y j))
      = ∑ i : Fin M, ∑ j : Fin M, ∑ c : Fin N, if y i c ≠ y j c then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hammingDist, Finset.card_filter]
    _ = ∑ i : Fin M, ∑ c : Fin N, ∑ j : Fin M, if y i c ≠ y j c then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : Fin N, ∑ i : Fin M, ∑ j : Fin M, if y i c ≠ y j c then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ c : Fin N,
          (M ^ 2 - ∑ a : α, (Finset.univ.filter fun i : Fin M ↦ y i c = a).card ^ 2) :=
        Finset.sum_congr rfl fun c _ ↦ coord_ne_sum_eq_sq_sub y c

private lemma rem_mul_sub_le_sq_mul_sub_one {M Q : ℕ} (hQ : 0 < Q) :
    (M % Q) * (Q - M % Q) ≤ M ^ 2 * (Q - 1) := by
  set m := M % Q
  have hm_lt : m < Q := Nat.mod_lt M hQ
  rcases lt_or_ge M Q with hlt | hle
  · have hm_eq : m = M := Nat.mod_eq_of_lt hlt
    rw [hm_eq]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have h1 : Q - M ≤ Q - 1 := Nat.sub_le_sub_left hM Q
      have h2 : Q - 1 ≤ M * (Q - 1) := Nat.le_mul_of_pos_left (Q - 1) hM
      calc
        M * (Q - M) ≤ M * (M * (Q - 1)) := Nat.mul_le_mul_left M (h1.trans h2)
        _ = M ^ 2 * (Q - 1) := by ring
  · have h1 : m ≤ Q - 1 := Nat.le_pred_of_lt hm_lt
    have h2 : Q - m ≤ M ^ 2 := by
      calc
        Q - m ≤ Q := Nat.sub_le Q m
        _ ≤ M := hle
        _ ≤ M * M := Nat.le_mul_of_pos_left M (hQ.trans_le hle)
        _ = M ^ 2 := (sq M).symm
    calc
      m * (Q - m) ≤ (Q - 1) * M ^ 2 := Nat.mul_le_mul h1 h2
      _ = M ^ 2 * (Q - 1) := mul_comm _ _

private lemma card_mul_sub_sum_sq_le {M : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (f : Fin M → α) :
    Fintype.card α * (M ^ 2 - ∑ a : α, (Finset.univ.filter fun i : Fin M ↦ f i = a).card ^ 2) ≤
      M ^ 2 * (Fintype.card α - 1) -
        (M % Fintype.card α) * (Fintype.card α - M % Fintype.card α) := by
  set Q := Fintype.card α
  set k := M / Q
  set m := M % Q
  set cnt : α → ℕ := fun a ↦ (Finset.univ.filter fun i : Fin M ↦ f i = a).card
  have hsum_cnt : ∑ a : α, cnt a = M := by
    simp_rw [cnt, Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have hsum_sq_le : ∑ a : α, cnt a ^ 2 ≤ M ^ 2 := by
    rw [← hsum_cnt, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [sq]
    exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha)
  have hdiv_mod : Q * k + m = M := Nat.div_add_mod M Q
  have hm_lt : m < Q := Nat.mod_lt M hα
  have hrem_le : m * (Q - m) ≤ M ^ 2 * (Q - 1) := rem_mul_sub_le_sq_mul_sub_one hα
  have hpt (a : α) :
      (2 * (k : ℤ) + 1) * (cnt a : ℤ) - (k : ℤ) * ((k : ℤ) + 1) ≤ (cnt a : ℤ) ^ 2 := by
    rcases le_or_gt (cnt a : ℤ) (k : ℤ) with h | h <;> nlinarith
  have hsumZ :
      (2 * (k : ℤ) + 1) * (M : ℤ) - (Q : ℤ) * (k : ℤ) * ((k : ℤ) + 1) ≤
        ∑ a : α, (cnt a : ℤ) ^ 2 := by
    calc
      (2 * (k : ℤ) + 1) * (M : ℤ) - (Q : ℤ) * (k : ℤ) * ((k : ℤ) + 1)
        = ∑ a : α, ((2 * (k : ℤ) + 1) * (cnt a : ℤ) - (k : ℤ) * ((k : ℤ) + 1)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ]
          have hcast : (∑ a : α, (cnt a : ℤ)) = (M : ℤ) := by exact_mod_cast hsum_cnt
          rw [hcast, nsmul_eq_mul]
          ring
      _ ≤ ∑ a : α, (cnt a : ℤ) ^ 2 := Finset.sum_le_sum fun a _ ↦ hpt a
  have hdivZ : (Q : ℤ) * (k : ℤ) + (m : ℤ) = (M : ℤ) := by exact_mod_cast hdiv_mod
  have hpolyZ :
      (Q : ℤ) * ((M : ℤ) ^ 2 - ((2 * (k : ℤ) + 1) * (M : ℤ) - (Q : ℤ) * (k : ℤ) * ((k : ℤ) + 1))) =
        (M : ℤ) ^ 2 * ((Q : ℤ) - 1) - (m : ℤ) * ((Q : ℤ) - (m : ℤ)) := by
    rw [← hdivZ]
    ring
  have hQ_nonneg : (0 : ℤ) ≤ (Q : ℤ) := Nat.cast_nonneg Q
  have hineqZ :
      (Q : ℤ) * ((M : ℤ) ^ 2 - ∑ a : α, (cnt a : ℤ) ^ 2) ≤
        (M : ℤ) ^ 2 * ((Q : ℤ) - 1) - (m : ℤ) * ((Q : ℤ) - (m : ℤ)) := by
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hsumZ ((M : ℤ) ^ 2)) hQ_nonneg
    exact hmul.trans_eq hpolyZ
  have hcastL :
      ((Q * (M ^ 2 - ∑ a : α, cnt a ^ 2) : ℕ) : ℤ) =
        (Q : ℤ) * ((M : ℤ) ^ 2 - ∑ a : α, (cnt a : ℤ) ^ 2) := by
    rw [Nat.cast_mul, Nat.cast_sub hsum_sq_le]
    push_cast
    rfl
  have hcastR :
      ((M ^ 2 * (Q - 1) - m * (Q - m) : ℕ) : ℤ) =
        (M : ℤ) ^ 2 * ((Q : ℤ) - 1) - (m : ℤ) * ((Q : ℤ) - (m : ℤ)) := by
    rw [Nat.cast_sub hrem_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hα,
      Nat.cast_sub (le_of_lt hm_lt)]
    push_cast
    rfl
  exact Int.ofNat_le.mp (hcastL.symm ▸ hcastR.symm ▸ hineqZ)

private lemma pow_card_mul_sum_bSymbolDist_le {M N b : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (p : Fin M → (Fin N → α)) :
    Fintype.card α ^ b * ∑ i : Fin M, ∑ j : Fin M, bSymbolDist b (p i) (p j) ≤
      N * (M ^ 2 * (Fintype.card α ^ b - 1) -
        (M % Fintype.card α ^ b) * (Fintype.card α ^ b - M % Fintype.card α ^ b)) := by
  let y : Fin M → (Fin N → (Fin b → α)) := fun i ↦ bSymbolRead b N (p i)
  have hdist : (∑ i : Fin M, ∑ j : Fin M, bSymbolDist b (p i) (p j)) =
      ∑ i : Fin M, ∑ j : Fin M, hammingDist (y i) (y j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact bSymbolDist_def b (p i) (p j)
  have hcard_tuple : Fintype.card (Fin b → α) = Fintype.card α ^ b := by
    simp
  have hpos_tuple : 0 < Fintype.card (Fin b → α) := by
    rw [hcard_tuple]
    exact Nat.pow_pos hα
  rw [hdist, sum_hammingDist_indexed_eq, Finset.mul_sum]
  calc
    ∑ c : Fin N, Fintype.card α ^ b *
        (M ^ 2 - ∑ a : Fin b → α, (Finset.univ.filter fun i : Fin M ↦ y i c = a).card ^ 2)
      ≤ ∑ _c : Fin N,
          (M ^ 2 * (Fintype.card α ^ b - 1) -
            (M % Fintype.card α ^ b) * (Fintype.card α ^ b - M % Fintype.card α ^ b)) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        have hc := card_mul_sub_sum_sq_le hpos_tuple (fun i : Fin M ↦ y i c)
        simpa only [hcard_tuple] using hc
    _ = N * (M ^ 2 * (Fintype.card α ^ b - 1) -
          (M % Fintype.card α ^ b) * (Fintype.card α ^ b - M % Fintype.card α ^ b)) := by
        simp

private lemma two_mul_upper_sum_le_sum_bSymbolDist {M N b : ℕ} {α : Type*} [DecidableEq α]
    (B : Matrix (Fin M) (Fin M) ℕ) (p : Fin M → (Fin N → α)) (hp : IsBSymbolMatrixCode b B p) :
    2 * ∑ ij ∈ Finset.univ.filter (fun q : Fin M × Fin M ↦ q.1 < q.2), B ij.1 ij.2 ≤
      ∑ i : Fin M, ∑ j : Fin M, bSymbolDist b (p i) (p j) := by
  let S₁ := Finset.univ.filter (fun q : Fin M × Fin M ↦ q.1 < q.2)
  let S₂ := Finset.univ.filter (fun q : Fin M × Fin M ↦ q.2 < q.1)
  have h1 : (∑ ij ∈ S₁, B ij.1 ij.2) ≤ ∑ ij ∈ S₁, bSymbolDist b (p ij.1) (p ij.2) :=
    Finset.sum_le_sum fun ij _ ↦ hp ij.1 ij.2
  have h2 : (∑ ij ∈ S₁, B ij.1 ij.2) ≤ ∑ ij ∈ S₂, bSymbolDist b (p ij.1) (p ij.2) := by
    calc
      ∑ ij ∈ S₁, B ij.1 ij.2 ≤ ∑ ij ∈ S₁, bSymbolDist b (p ij.1) (p ij.2) := h1
      _ = ∑ ij ∈ S₁, bSymbolDist b (p ij.2) (p ij.1) := by
          refine Finset.sum_congr rfl fun ij _ ↦ bSymbolDist_comm b (p ij.1) (p ij.2)
      _ = ∑ ij ∈ S₂, bSymbolDist b (p ij.1) (p ij.2) := by
          refine Finset.sum_bij (fun ij _ ↦ (ij.2, ij.1)) ?_ ?_ ?_ ?_
          · intro ij hij
            simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
            exact hij
          · intro a _ b _ hab
            exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
          · intro ij hij
            refine ⟨(ij.2, ij.1), ?_, rfl⟩
            simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
            exact hij
          · intro _ _; rfl
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro ij h1' h2'
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
    exact lt_asymm h1' h2'
  have hunion : (∑ ij ∈ S₁, bSymbolDist b (p ij.1) (p ij.2)) +
      (∑ ij ∈ S₂, bSymbolDist b (p ij.1) (p ij.2)) ≤
      ∑ i : Fin M, ∑ j : Fin M, bSymbolDist b (p i) (p j) := by
    rw [← Finset.sum_union hdisj, ← Fintype.sum_prod_type']
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  dsimp only [S₁, S₂] at h1 h2 hunion
  omega

/-- **Irregular $b$-symbol Plotkin bound** (`lem:plotkin-b`): for any `1 ≤ b` and any
`B : Matrix (Fin M) (Fin M) ℕ` with vanishing diagonal over a finite field `F` of size
`q = Fintype.card F`, writing `m = M % q ^ b`, the minimum length `minLengthBSymbolMatrix F b B`
satisfies both the division-free natural-number inequality and the real division inequality. -/
theorem minLengthBSymbolMatrix_plotkin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b M : ℕ} (hb : 1 ≤ b) (B : Matrix (Fin M) (Fin M) ℕ) (hdiag : ∀ i, B i i = 0) :
    let q := Fintype.card F
    let m := M % q ^ b
    (M ^ 2 * (q ^ b - 1) - m * (q ^ b - m)) * minLengthBSymbolMatrix F b B ≥
        2 * q ^ b * ∑ ij ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), B ij.1 ij.2 ∧
      (minLengthBSymbolMatrix F b B : ℝ) ≥
        (2 * (q : ℝ) ^ b / ((M : ℝ) ^ 2 * ((q : ℝ) ^ b - 1) - (m : ℝ) * ((q : ℝ) ^ b - m))) *
          ∑ ij ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), (B ij.1 ij.2 : ℝ) := by
  intro q m
  obtain ⟨p, hp⟩ := exists_isBSymbolMatrixCode_eq (F := F) hb B hdiag
  have hq_pos : 0 < q := Fintype.card_pos
  have hqb_pos : 0 < q ^ b := Nat.pow_pos hq_pos
  have hnat :
      2 * q ^ b * ∑ ij ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), B ij.1 ij.2 ≤
        (M ^ 2 * (q ^ b - 1) - m * (q ^ b - m)) * minLengthBSymbolMatrix F b B := by
    have h1 := two_mul_upper_sum_le_sum_bSymbolDist B p hp
    have h2 := pow_card_mul_sum_bSymbolDist_le (b := b) hq_pos p
    have hmul1 :
        2 * q ^ b * ∑ ij ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), B ij.1 ij.2 ≤
          q ^ b * ∑ i : Fin M, ∑ j : Fin M, bSymbolDist b (p i) (p j) := by
      calc
        2 * q ^ b * ∑ ij ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), B ij.1 ij.2
          = q ^ b * (2 * ∑ ij ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2),
              B ij.1 ij.2) := by ring
        _ ≤ q ^ b * ∑ i : Fin M, ∑ j : Fin M, bSymbolDist b (p i) (p j) :=
            Nat.mul_le_mul_left (q ^ b) h1
    exact hmul1.trans (h2.trans_eq (mul_comm _ _))
  refine ⟨hnat, ?_⟩
  set D_nat := M ^ 2 * (q ^ b - 1) - m * (q ^ b - m)
  set D_real : ℝ := (M : ℝ) ^ 2 * ((q : ℝ) ^ b - 1) - (m : ℝ) * ((q : ℝ) ^ b - m)
  set S_nat := ∑ ij ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), B ij.1 ij.2
  have hm_lt : m < q ^ b := Nat.mod_lt M hqb_pos
  have hrem_le : m * (q ^ b - m) ≤ M ^ 2 * (q ^ b - 1) := rem_mul_sub_le_sq_mul_sub_one hqb_pos
  have hD_eq : (D_nat : ℝ) = D_real := by
    simp only [D_nat, D_real]
    rw [Nat.cast_sub hrem_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqb_pos,
      Nat.cast_sub (le_of_lt hm_lt)]
    push_cast
    rfl
  have hS_eq :
      (∑ ij ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), (B ij.1 ij.2 : ℝ)) =
        (S_nat : ℝ) := by
    simp [S_nat]
  rw [hS_eq]
  rcases Nat.eq_zero_or_pos D_nat with hD0 | hDpos
  · have hDr0 : D_real = 0 := by rw [← hD_eq, hD0, Nat.cast_zero]
    simp [hDr0]
  · have hDr_pos : 0 < D_real := hD_eq ▸ Nat.cast_pos.mpr hDpos
    rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ hDr_pos, ← hD_eq]
    have hnatR : ((2 * q ^ b * S_nat : ℕ) : ℝ) ≤ ((D_nat * minLengthBSymbolMatrix F b B : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hnatR
    linarith

/-- **Irregular symbol-pair Plotkin bound** (`lem:plotkin-qary`): specialization `b = 2` of
`minLengthBSymbolMatrix_plotkin` on `minLengthPairMatrix F B` ($N_p(\boldsymbol{B})$). -/
theorem minLengthPairMatrix_plotkin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {M : ℕ} (B : Matrix (Fin M) (Fin M) ℕ) (hdiag : ∀ i, B i i = 0) :
    let q := Fintype.card F
    let m := M % q ^ 2
    (M ^ 2 * (q ^ 2 - 1) - m * (q ^ 2 - m)) * minLengthPairMatrix F B ≥
        2 * q ^ 2 * ∑ ij ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), B ij.1 ij.2 ∧
      (minLengthPairMatrix F B : ℝ) ≥
        (2 * (q : ℝ) ^ 2 / ((M : ℝ) ^ 2 * ((q : ℝ) ^ 2 - 1) - (m : ℝ) * ((q : ℝ) ^ 2 - m))) *
          ∑ ij ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), (B ij.1 ij.2 : ℝ) := by
  simpa only [minLengthBSymbolMatrix_two_eq] using
    minLengthBSymbolMatrix_plotkin (F := F) (b := 2) (by omega) B hdiag

/-- **J-PDM Plotkin lower bound on optimal redundancy** (`cor:plotkin-jpdm`): for any
`f : (Fin k → F) → β` and any ordering `u : Fin (q ^ k) → (Fin k → F)` of `Fin k → F`,
writing `D₁ = jpdm1 f d_d d_f u` and `m = q ^ k % q ^ 2`, `optRedundancyPair F f d_d d_f` satisfies
both the division-free natural-number Plotkin inequality and the real division Plotkin inequality.
-/
theorem optRedundancyPair_plotkin_jpdm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) (d_d d_f : ℕ)
    (u : Fin (Fintype.card F ^ k) → (Fin k → F)) :
    let q := Fintype.card F
    let D₁ := jpdm1 f d_d d_f u
    let m := q ^ k % q ^ 2
    ((q ^ k) ^ 2 * (q ^ 2 - 1) - m * (q ^ 2 - m)) * optRedundancyPair F f d_d d_f ≥
        2 * q ^ 2 *
          ∑ ij ∈ Finset.univ.filter
            (fun p : Fin (Fintype.card F ^ k) × Fin (Fintype.card F ^ k) ↦ p.1 < p.2),
            D₁ ij.1 ij.2 ∧
      (optRedundancyPair F f d_d d_f : ℝ) ≥
        (2 * (q : ℝ) ^ 2 /
            (((q ^ k : ℕ) : ℝ) ^ 2 * ((q : ℝ) ^ 2 - 1) - (m : ℝ) * ((q : ℝ) ^ 2 - m))) *
          ∑ ij ∈ Finset.univ.filter
            (fun p : Fin (Fintype.card F ^ k) × Fin (Fintype.card F ^ k) ↦ p.1 < p.2),
            (D₁ ij.1 ij.2 : ℝ) := by
  intro q D₁ m
  obtain ⟨hnat, hreal⟩ := minLengthPairMatrix_plotkin (F := F) D₁ (jpdm1_diag f d_d d_f u)
  have hle := minLengthPairMatrix_jpdm1_le_optRedundancyPair (F := F) f d_d d_f u
  have hnat' :
      ((q ^ k) ^ 2 * (q ^ 2 - 1) - m * (q ^ 2 - m)) * optRedundancyPair F f d_d d_f ≥
        2 * q ^ 2 *
          ∑ ij ∈ Finset.univ.filter
            (fun p : Fin (Fintype.card F ^ k) × Fin (Fintype.card F ^ k) ↦ p.1 < p.2),
            D₁ ij.1 ij.2 :=
    hnat.trans (Nat.mul_le_mul_left _ hle)
  have hreal' :
      (optRedundancyPair F f d_d d_f : ℝ) ≥
        (2 * (q : ℝ) ^ 2 /
            (((q ^ k : ℕ) : ℝ) ^ 2 * ((q : ℝ) ^ 2 - 1) - (m : ℝ) * ((q : ℝ) ^ 2 - m))) *
          ∑ ij ∈ Finset.univ.filter
            (fun p : Fin (Fintype.card F ^ k) × Fin (Fintype.card F ^ k) ↦ p.1 < p.2),
            (D₁ ij.1 ij.2 : ℝ) := by
    have hleR : (minLengthPairMatrix F D₁ : ℝ) ≤ (optRedundancyPair F f d_d d_f : ℝ) :=
      Nat.cast_le.mpr hle
    exact hreal.trans hleR
  exact ⟨hnat', hreal'⟩

end IrregularPlotkin


/-! ### 2. Preimage-Profile Plotkin Bounds -/

section PreimagePlotkin

/-- Sum of squared preimage sizes `\Phi_f = \sum_{\alpha \in \mathrm{Im}(f)} |f^{-1}(\alpha)|^2`
for `f : (Fin k → F) → β`. -/
def fibreSqSum {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq β]
    (f : (Fin k → F) → β) : ℕ :=
  ∑ a ∈ Finset.univ.image f, (Finset.univ.filter fun x ↦ f x = a).card ^ 2

/-- Definitional expansion of `fibreSqSum`. -/
theorem fibreSqSum_def {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq β]
    (f : (Fin k → F) → β) :
    fibreSqSum f = ∑ a ∈ Finset.univ.image f, (Finset.univ.filter fun x ↦ f x = a).card ^ 2 := rfl

private lemma sum_fibreCard_eq {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq β]
    (f : (Fin k → F) → β) :
    ∑ a ∈ Finset.univ.image f, (Finset.univ.filter fun x ↦ f x = a).card = Fintype.card F ^ k := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin k → F))) (t := Finset.univ.image f) (f := f)
    (fun x _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ x))
  simpa using h.symm

private lemma fibreSqSum_le_pow_two_mul {k : ℕ} {F β : Type*} [Fintype F]
    [DecidableEq β] (f : (Fin k → F) → β) :
    fibreSqSum f ≤ Fintype.card F ^ (2 * k) := by
  rw [fibreSqSum_def]
  have hsum := sum_fibreCard_eq f
  have hle : (∑ a ∈ Finset.univ.image f, (Finset.univ.filter fun x ↦ f x = a).card ^ 2) ≤
      (∑ a ∈ Finset.univ.image f, (Finset.univ.filter fun x ↦ f x = a).card) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [sq]
    exact Nat.mul_le_mul_left _ (Finset.single_le_sum
      (f := fun b ↦ (Finset.univ.filter fun x ↦ f x = b).card) (fun _ _ ↦ Nat.zero_le _) ha)
  rw [hsum, ← pow_mul, mul_comm k 2] at hle
  exact hle

private lemma sum_ite_ne_func_eq_sub_fibreSqSum {k : ℕ} {F β : Type*} [Fintype F]
    [DecidableEq β] (f : (Fin k → F) → β) :
    (∑ x : Fin k → F, ∑ y : Fin k → F, if f x ≠ f y then (1 : ℕ) else 0) =
      Fintype.card F ^ (2 * k) - fibreSqSum f := by
  have htot :
      (∑ x : Fin k → F, ∑ y : Fin k → F, if f x ≠ f y then (1 : ℕ) else 0) +
        (∑ x : Fin k → F, ∑ y : Fin k → F, if f x = f y then (1 : ℕ) else 0) =
        Fintype.card F ^ (2 * k) := by
    simp_rw [← Finset.sum_add_distrib]
    have h1 (x y : Fin k → F) :
        (if f x ≠ f y then 1 else 0) + (if f x = f y then 1 else 0) = 1 := by
      by_cases h : f x = f y <;> simp [h]
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin, smul_eq_mul, mul_one]
    ring
  have heq : (∑ x : Fin k → F, ∑ y : Fin k → F, if f x = f y then (1 : ℕ) else 0) =
      fibreSqSum f := by
    have hterm (x y : Fin k → F) :
        (if f x = f y then (1 : ℕ) else 0) =
          ∑ a ∈ Finset.univ.image f,
            (if f x = a then (1 : ℕ) else 0) * (if f y = a then 1 else 0) := by
      by_cases hxy : f x = f y
      · have hx : f x ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ x)
        simp only [hxy, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ hx]
        have hzero : ∑ a ∈ (Finset.univ.image f).erase (f x),
            (if f x = a then (1 : ℕ) else 0) * (if f y = a then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hne : f x ≠ a := (Finset.mem_erase.mp ha).1.symm
          simp [hne]
        simp [hxy]
      · simp only [hxy, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases hxa : f x = a
        · subst hxa; simp [Ne.symm hxy]
        · simp [hxa]
    simp_rw [hterm, fibreSqSum_def, Finset.card_filter, sq, Finset.sum_mul_sum]
    calc
      (∑ x : Fin k → F, ∑ y : Fin k → F, ∑ a ∈ Finset.univ.image f,
          (if f x = a then 1 else 0) * (if f y = a then 1 else 0))
        = ∑ x : Fin k → F, ∑ a ∈ Finset.univ.image f, ∑ y : Fin k → F,
            (if f x = a then 1 else 0) * (if f y = a then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a ∈ Finset.univ.image f, ∑ x : Fin k → F, ∑ y : Fin k → F,
            (if f x = a then 1 else 0) * (if f y = a then 1 else 0) :=
          Finset.sum_comm
  rw [heq] at htot
  omega

private lemma lower_sum_bSymbolDist_of_isFCSPCDP {k r d_d d_f : ℕ} {F β : Type*} [Fintype F]
    [DecidableEq F] [DecidableEq β] {f : (Fin k → F) → β} (hdf : d_d ≤ d_f)
    {enc : (Fin k → F) → (Fin (k + r) → F)} (henc : IsFCSPCDP f d_d d_f enc) :
    (d_f - d_d) * (Fintype.card F ^ (2 * k) - fibreSqSum f) +
        d_d * Fintype.card F ^ k * (Fintype.card F ^ k - 1) ≤
      ∑ x : Fin k → F, ∑ y : Fin k → F, bSymbolDist 2 (enc x) (enc y) := by
  let q := Fintype.card F
  let g : (Fin k → F) → (Fin k → F) → ℕ := fun x y ↦
    if f x ≠ f y then d_f else if x ≠ y then d_d else 0
  have hpt_le (x y : Fin k → F) : g x y ≤ bSymbolDist 2 (enc x) (enc y) := by
    dsimp only [g]
    split_ifs with hf hxy
    · exact henc.2.2 x y hf
    · exact henc.2.1 x y hxy
    · exact Nat.zero_le _
  have hpt_eq (x y : Fin k → F) :
      g x y + (if x = y then d_d else 0) = d_d + (if f x ≠ f y then d_f - d_d else 0) := by
    dsimp only [g]
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hf : f x = f y
      · simp [hxy, hf]
      · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, hxy, add_zero]
        omega
  have hsum_eq :
      (∑ x : Fin k → F, ∑ y : Fin k → F, g x y) + q ^ k * d_d =
        q ^ (2 * k) * d_d + (d_f - d_d) * (q ^ (2 * k) - fibreSqSum f) := by
    have h1 :
        (∑ x : Fin k → F, ∑ y : Fin k → F, (g x y + if x = y then d_d else 0)) =
          ∑ x : Fin k → F, ∑ y : Fin k → F, (d_d + if f x ≠ f y then d_f - d_d else 0) :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hpt_eq x y
    simp_rw [Finset.sum_add_distrib] at h1
    have hdiag : (∑ x : Fin k → F, ∑ y : Fin k → F, if x = y then d_d else 0) = q ^ k * d_d := by
      simp [q]
    have hconst : (∑ _x : Fin k → F, ∑ _y : Fin k → F, d_d) = q ^ (2 * k) * d_d := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Fintype.card_fin, smul_eq_mul, q]
      ring
    have hcross : (∑ x : Fin k → F, ∑ y : Fin k → F, if f x ≠ f y then d_f - d_d else 0) =
        (d_f - d_d) * (q ^ (2 * k) - fibreSqSum f) := by
      have hite (x y : Fin k → F) :
          (if f x ≠ f y then d_f - d_d else 0) =
            (d_f - d_d) * (if f x ≠ f y then 1 else 0) := by
        by_cases h : f x ≠ f y <;> simp [h]
      simp_rw [hite, ← Finset.mul_sum, sum_ite_ne_func_eq_sub_fibreSqSum f]
      rfl
    rw [hdiag, hconst, hcross] at h1
    exact h1
  have hpow_sub : q ^ (2 * k) * d_d - q ^ k * d_d = d_d * q ^ k * (q ^ k - 1) := by
    have hq2k : q ^ (2 * k) = q ^ k * q ^ k := by
      rw [two_mul, pow_add]
    rw [hq2k]
    rcases Nat.eq_zero_or_pos (q ^ k) with h0 | hpos
    · simp [h0]
    · calc
        q ^ k * q ^ k * d_d - q ^ k * d_d = d_d * q ^ k * q ^ k - d_d * q ^ k * 1 := by ring_nf
        _ = d_d * q ^ k * (q ^ k - 1) := (Nat.mul_sub_left_distrib (d_d * q ^ k) (q ^ k) 1).symm
  have hsum_g :
      (d_f - d_d) * (q ^ (2 * k) - fibreSqSum f) + d_d * q ^ k * (q ^ k - 1) ≤
        ∑ x : Fin k → F, ∑ y : Fin k → F, g x y := by
    have hle_diag : q ^ k * d_d ≤ q ^ (2 * k) * d_d := by
      rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · subst hk0; simp [q, hq0]
        · have h1 : q ^ k = 0 := by simp [q, hq0, zero_pow (Nat.ne_of_gt hkpos)]
          have h2 : q ^ (2 * k) = 0 := by simp [q, hq0, zero_pow (by omega : 2 * k ≠ 0)]
          simp [h1, h2]
      · exact Nat.mul_le_mul_right d_d (Nat.pow_le_pow_right hqpos (by omega))
    omega
  exact hsum_g.trans (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt_le x y)

/-- **Preimage-profile Plotkin bound on optimal redundancy** (`thm:plotkin`): for any
non-constant `f : (Fin k → F) → β` (`∃ x₁ x₂, f x₁ ≠ f x₂`) over a finite field `F` of size
`q = Fintype.card F` and any `d_d ≤ d_f`, `optRedundancyPair F f d_d d_f` satisfies both the
division-free natural-number inequality and the real division inequality in terms of
`fibreSqSum f`. -/
theorem optRedundancyPair_plotkin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) {d_d d_f : ℕ}
    (hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂) (hdf : d_d ≤ d_f) :
    let q := Fintype.card F
    ((d_f - d_d) * (q ^ (2 * k) - fibreSqSum f) + d_d * q ^ k * (q ^ k - 1)) ≤
        (optRedundancyPair F f d_d d_f + k) * q ^ (2 * k - 2) * (q ^ 2 - 1) ∧
      (optRedundancyPair F f d_d d_f : ℝ) ≥
        (((d_f - d_d : ℕ) : ℝ) * ((q : ℝ) ^ (2 * k) - fibreSqSum f) +
            (d_d : ℝ) * (q : ℝ) ^ k * ((q : ℝ) ^ k - 1)) /
          ((q : ℝ) ^ (2 * k - 2) * ((q : ℝ) ^ 2 - 1)) - k := by
  intro q
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    obtain ⟨x₁, x₂, hne⟩ := hnc
    exact hne (congrArg f (Subsingleton.elim x₁ x₂))
  obtain ⟨enc, henc⟩ := exists_isFCSPCDP_eq f d_d d_f
  let r := optRedundancyPair F f d_d d_f
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_gt_one : 1 < q := Fintype.one_lt_card
  have hq2_pos : 0 < q ^ 2 := Nat.pow_pos hq_pos
  have hcard_dom : Fintype.card (Fin k → F) = q ^ k := by simp [q]
  let e : Fin (q ^ k) ≃ (Fin k → F) :=
    (finCongr hcard_dom).symm.trans (Fintype.equivFin (Fin k → F)).symm
  have hup := pow_card_mul_sum_bSymbolDist_le (b := 2) hq_pos (enc ∘ e)
  have hsum_eq :
      (∑ i : Fin (q ^ k), ∑ j : Fin (q ^ k), bSymbolDist 2 ((enc ∘ e) i) ((enc ∘ e) j)) =
        ∑ x : Fin k → F, ∑ y : Fin k → F, bSymbolDist 2 (enc x) (enc y) := by
    have hinner (x : Fin k → F) :
        (∑ j : Fin (q ^ k), bSymbolDist 2 (enc x) (enc (e j))) =
          ∑ y : Fin k → F, bSymbolDist 2 (enc x) (enc y) :=
      Equiv.sum_comp e (fun y ↦ bSymbolDist 2 (enc x) (enc y))
    calc
      (∑ i : Fin (q ^ k), ∑ j : Fin (q ^ k), bSymbolDist 2 ((enc ∘ e) i) ((enc ∘ e) j))
        = ∑ i : Fin (q ^ k), ∑ y : Fin k → F, bSymbolDist 2 (enc (e i)) (enc y) :=
            Finset.sum_congr rfl fun i _ ↦ hinner (e i)
      _ = ∑ x : Fin k → F, ∑ y : Fin k → F, bSymbolDist 2 (enc x) (enc y) :=
            Equiv.sum_comp e (fun x ↦ ∑ y : Fin k → F, bSymbolDist 2 (enc x) (enc y))
  rw [hsum_eq] at hup
  have hsub_le :
      (q ^ k) ^ 2 * (q ^ 2 - 1) - (q ^ k % q ^ 2) * (q ^ 2 - q ^ k % q ^ 2) ≤
        (q ^ k) ^ 2 * (q ^ 2 - 1) := Nat.sub_le _ _
  have hpow_split : (q ^ k) ^ 2 = q ^ 2 * q ^ (2 * k - 2) := by
    rw [← pow_mul, mul_comm k 2, ← pow_add]
    congr 1
    omega
  have hup_mul :
      q ^ 2 * ∑ x : Fin k → F, ∑ y : Fin k → F, bSymbolDist 2 (enc x) (enc y) ≤
        q ^ 2 * ((r + k) * q ^ (2 * k - 2) * (q ^ 2 - 1)) := by
    calc
      q ^ 2 * ∑ x : Fin k → F, ∑ y : Fin k → F, bSymbolDist 2 (enc x) (enc y)
        ≤ (k + r) * ((q ^ k) ^ 2 * (q ^ 2 - 1) - (q ^ k % q ^ 2) * (q ^ 2 - q ^ k % q ^ 2)) :=
          hup
      _ ≤ (k + r) * ((q ^ k) ^ 2 * (q ^ 2 - 1)) := Nat.mul_le_mul_left (k + r) hsub_le
      _ = q ^ 2 * ((r + k) * q ^ (2 * k - 2) * (q ^ 2 - 1)) := by
          rw [hpow_split]; ring
  have hup_cancel :
      ∑ x : Fin k → F, ∑ y : Fin k → F, bSymbolDist 2 (enc x) (enc y) ≤
        (r + k) * q ^ (2 * k - 2) * (q ^ 2 - 1) :=
    Nat.le_of_mul_le_mul_left hup_mul hq2_pos
  have hlow := lower_sum_bSymbolDist_of_isFCSPCDP hdf henc
  have hnat :
      (d_f - d_d) * (q ^ (2 * k) - fibreSqSum f) + d_d * q ^ k * (q ^ k - 1) ≤
        (r + k) * q ^ (2 * k - 2) * (q ^ 2 - 1) :=
    hlow.trans hup_cancel
  refine ⟨hnat, ?_⟩
  have hfib_le : fibreSqSum f ≤ q ^ (2 * k) := fibreSqSum_le_pow_two_mul f
  have hqk_pos : 1 ≤ q ^ k := Nat.one_le_pow k q hq_pos
  have hq2_ge : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq_pos
  set num_nat := (d_f - d_d) * (q ^ (2 * k) - fibreSqSum f) + d_d * q ^ k * (q ^ k - 1)
  set den_nat := q ^ (2 * k - 2) * (q ^ 2 - 1)
  have hnum_eq :
      (num_nat : ℝ) =
        ((d_f - d_d : ℕ) : ℝ) * ((q : ℝ) ^ (2 * k) - fibreSqSum f) +
          (d_d : ℝ) * (q : ℝ) ^ k * ((q : ℝ) ^ k - 1) := by
    simp only [num_nat]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hfib_le, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hqk_pos]
    push_cast
    rfl
  have hden_eq : (den_nat : ℝ) = (q : ℝ) ^ (2 * k - 2) * ((q : ℝ) ^ 2 - 1) := by
    simp only [den_nat]
    rw [Nat.cast_mul, Nat.cast_sub hq2_ge]
    push_cast
    rfl
  have hden_pos_nat : 0 < den_nat := by
    have h1 : 0 < q ^ (2 * k - 2) := Nat.pow_pos hq_pos
    have h2 : 0 < q ^ 2 - 1 := by
      have : 4 ≤ q ^ 2 := by nlinarith
      omega
    exact Nat.mul_pos h1 h2
  have hden_pos : (0 : ℝ) < (den_nat : ℝ) := Nat.cast_pos.mpr hden_pos_nat
  rw [← hnum_eq, ← hden_eq, ge_iff_le]
  have hdiv : (num_nat : ℝ) / (den_nat : ℝ) ≤ (r : ℝ) + (k : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    have hnatR : (num_nat : ℝ) ≤ (((r + k) * den_nat : ℕ) : ℝ) := by
      exact Nat.cast_le.mpr (by simpa [num_nat, den_nat, mul_assoc] using hnat)
    push_cast at hnatR
    exact hnatR
  linarith

private lemma two_le_bSymbolDist_of_isSystematicEncoding {k r : ℕ} {F : Type*} [DecidableEq F]
    (hlen : 2 ≤ k + r) {enc : (Fin k → F) → (Fin (k + r) → F)}
    (henc : IsSystematicEncoding enc) {x₁ x₂ : Fin k → F} (hne : x₁ ≠ x₂) :
    2 ≤ bSymbolDist 2 (enc x₁) (enc x₂) := by
  have henc_ne : enc x₁ ≠ enc x₂ := henc.injective.ne hne
  have hpos : 0 < hammingDist (enc x₁) (enc x₂) :=
    Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr henc_ne)
  rcases eq_or_lt_of_le (hammingDist_le_card_fintype (x := enc x₁) (y := enc x₂)) with heq | hlt
  · simp only [Fintype.card_fin] at heq
    rw [bSymbolDist_eq_of_hammingDist_eq heq]
    exact hlen
  · simp only [Fintype.card_fin] at hlt
    have hcb := hammingDist_add_one_le_bSymbolDist hpos hlt
    omega

/-- Every plain `(f : d_f)_p`-FCSPC for a non-constant function `f` with `2 ≤ d_f` satisfies
`d_p(enc) ≥ 2`, hence is an `(f : 2, d_f)_p`-FCSPC-DP. -/
theorem IsFCSPC.toIsFCSPCDP_two {k r d_f : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} (hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂) (hd : 2 ≤ d_f)
    {enc : (Fin k → F) → (Fin (k + r) → F)} (henc : IsFCSPC f d_f enc) :
    IsFCSPCDP f 2 d_f enc := by
  obtain ⟨u, v, huv⟩ := hnc
  have hlen : 2 ≤ k + r := hd.trans ((henc.2 u v huv).trans (bSymbolDist_le 2 (enc u) (enc v)))
  exact ⟨henc.1, fun x₁ x₂ hne ↦ two_le_bSymbolDist_of_isSystematicEncoding hlen henc.1 hne,
    henc.2⟩

/-- For a non-constant function `f` and `2 ≤ d_f`, plain FCSPC optimal redundancy equals FCSPC-DP
optimal redundancy with `d_d = 2`:
`optRedundancyPairPlain F f d_f = optRedundancyPair F f 2 d_f`. -/
theorem optRedundancyPairPlain_eq_optRedundancyPair_two {F : Type*} [DecidableEq F]
    {k : ℕ} {β : Type*} (f : (Fin k → F) → β) (hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂)
    {d_f : ℕ} (hd : 2 ≤ d_f) :
    optRedundancyPairPlain F f d_f = optRedundancyPair F f 2 d_f := by
  refine le_antisymm (optRedundancyPairPlain_le_optRedundancyPair f 2 d_f) ?_
  obtain ⟨enc, henc⟩ := exists_isFCSPC_eq f d_f
  exact optRedundancyPair_le (henc.toIsFCSPCDP_two hnc hd)

/-- **Preimage-profile Plotkin bound for plain FCSPC** (`cor:plotkin-fcspc`): specialization
`d_d = 2` of `optRedundancyPair_plotkin` on `optRedundancyPairPlain F f d_f` for `2 ≤ d_f`. -/
theorem optRedundancyPairPlain_plotkin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β)
    (hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂) {d_f : ℕ} (hd : 2 ≤ d_f) :
    let q := Fintype.card F
    ((d_f - 2) * (q ^ (2 * k) - fibreSqSum f) + 2 * q ^ k * (q ^ k - 1)) ≤
        (optRedundancyPairPlain F f d_f + k) * q ^ (2 * k - 2) * (q ^ 2 - 1) ∧
      (optRedundancyPairPlain F f d_f : ℝ) ≥
        (((d_f - 2 : ℕ) : ℝ) * ((q : ℝ) ^ (2 * k) - fibreSqSum f) +
            2 * (q : ℝ) ^ k * ((q : ℝ) ^ k - 1)) /
          ((q : ℝ) ^ (2 * k - 2) * ((q : ℝ) ^ 2 - 1)) - k := by
  rw [optRedundancyPairPlain_eq_optRedundancyPair_two f hnc hd]
  simpa using optRedundancyPair_plotkin (F := F) f (d_d := 2) (d_f := d_f) hnc hd

end PreimagePlotkin


/-! ### 3. Sphere-Packing Bounds -/

section SpherePacking

/-- Minimum preimage cardinality `\ell = \min_{\alpha \in \mathrm{Im}(f)} |f^{-1}(\alpha)|`
for `f : (Fin k → F) → β` (returning `0` when the domain is empty). -/
def minFibreCard {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq β]
    (f : (Fin k → F) → β) : ℕ :=
  if h : (Finset.univ.image f).Nonempty then
    (Finset.univ.image f).inf' h fun a ↦ (Finset.univ.filter fun x ↦ f x = a).card
  else 0

/-- Definitional expansion of `minFibreCard`. -/
theorem minFibreCard_def {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq β]
    (f : (Fin k → F) → β) :
    minFibreCard f =
      if h : (Finset.univ.image f).Nonempty then
        (Finset.univ.image f).inf' h fun a ↦ (Finset.univ.filter fun x ↦ f x = a).card
      else 0 := rfl

private lemma minFibreCard_le_fibre {k : ℕ} {F β : Type*} [Fintype F]
    [DecidableEq β] (f : (Fin k → F) → β) {a : β} (ha : a ∈ Finset.univ.image f) :
    minFibreCard f ≤ (Finset.univ.filter fun x ↦ f x = a).card := by
  have hne : (Finset.univ.image f).Nonempty := ⟨a, ha⟩
  rw [minFibreCard_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le (fun b ↦ (Finset.univ.filter fun x ↦ f x = b).card) ha

/-- Minimum cardinality of a union of `ℓ` closed symbol-pair balls of radius `t` centered at
distinct words in `Fin n' → F`. -/
noncomputable def minUnionPairBallCard (F : Type*) [Fintype F] [DecidableEq F]
    (n' ℓ t : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ v : Fin ℓ → (Fin n' → F), Function.Injective v ∧
    (Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t).card = m}

/-- Definitional expansion of `minUnionPairBallCard`. -/
theorem minUnionPairBallCard_def (F : Type*) [Fintype F] [DecidableEq F] (n' ℓ t : ℕ) :
    minUnionPairBallCard F n' ℓ t =
      sInf {m : ℕ | ∃ v : Fin ℓ → (Fin n' → F), Function.Injective v ∧
        (Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t).card = m} := rfl

private lemma minUnionPairBallCard_le {F : Type*} [Fintype F] [DecidableEq F]
    {n' ℓ t : ℕ} {v : Fin ℓ → (Fin n' → F)} (hv : Function.Injective v) :
    minUnionPairBallCard F n' ℓ t ≤
      (Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t).card :=
  Nat.sInf_le ⟨v, hv, rfl⟩

/-- Minimum cardinality of a union of `ℓ` closed symbol-pair balls of radius `t` whose centers in
`Fin n' → F` are pairwise at symbol-pair distance at least `d_d`. -/
noncomputable def minUnionSeparatedPairBallCard (F : Type*) [Fintype F] [DecidableEq F]
    (n' ℓ d_d t : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ v : Fin ℓ → (Fin n' → F), Function.Injective v ∧
    (∀ i j, i ≠ j → d_d ≤ bSymbolDist 2 (v i) (v j)) ∧
    (Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t).card = m}

/-- Definitional expansion of `minUnionSeparatedPairBallCard`. -/
theorem minUnionSeparatedPairBallCard_def (F : Type*) [Fintype F] [DecidableEq F]
    (n' ℓ d_d t : ℕ) :
    minUnionSeparatedPairBallCard F n' ℓ d_d t =
      sInf {m : ℕ | ∃ v : Fin ℓ → (Fin n' → F), Function.Injective v ∧
        (∀ i j, i ≠ j → d_d ≤ bSymbolDist 2 (v i) (v j)) ∧
        (Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t).card = m} := rfl

private lemma minUnionSeparatedPairBallCard_le {F : Type*} [Fintype F] [DecidableEq F]
    {n' ℓ d_d t : ℕ} {v : Fin ℓ → (Fin n' → F)} (hv : Function.Injective v)
    (hsep : ∀ i j, i ≠ j → d_d ≤ bSymbolDist 2 (v i) (v j)) :
    minUnionSeparatedPairBallCard F n' ℓ d_d t ≤
      (Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t).card :=
  Nat.sInf_le ⟨v, hv, hsep, rfl⟩

/-- Sphere-packing minimum block length for a plain `(f : 2 * t + 1)_p`-FCSPC
(`thm:sphere-pack-fcspc`). -/
noncomputable def spherePackMinLengthFCSPC (F : Type*) [Fintype F] [DecidableEq F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) (t : ℕ) : ℕ :=
  sInf {n' : ℕ |
    (∃ v : Fin (minFibreCard f) → (Fin n' → F), Function.Injective v) ∧
    (Finset.univ.image f).card *
      minUnionPairBallCard F n' (minFibreCard f) t ≤ Fintype.card F ^ n'}

/-- Definitional expansion of `spherePackMinLengthFCSPC`. -/
theorem spherePackMinLengthFCSPC_def (F : Type*) [Fintype F] [DecidableEq F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) (t : ℕ) :
    spherePackMinLengthFCSPC F f t =
      sInf {n' : ℕ |
        (∃ v : Fin (minFibreCard f) → (Fin n' → F), Function.Injective v) ∧
        (Finset.univ.image f).card *
          minUnionPairBallCard F n' (minFibreCard f) t ≤ Fintype.card F ^ n'} := rfl

/-- Sphere-packing minimum block length for an `(f : d_d, d_f)_p`-FCSPC-DP
(`thm:sphere-pack-dp`). -/
noncomputable def spherePackMinLengthFCSPCDP (F : Type*) [Fintype F] [DecidableEq F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) (d_d d_f : ℕ) : ℕ :=
  sInf {n' : ℕ |
    (∃ v : Fin (minFibreCard f) → (Fin n' → F), Function.Injective v ∧
      ∀ i j, i ≠ j → d_d ≤ bSymbolDist 2 (v i) (v j)) ∧
    (Finset.univ.image f).card *
      minUnionSeparatedPairBallCard F n' (minFibreCard f) d_d ((d_f - 1) / 2) ≤
      Fintype.card F ^ n'}

/-- Definitional expansion of `spherePackMinLengthFCSPCDP`. -/
theorem spherePackMinLengthFCSPCDP_def (F : Type*) [Fintype F] [DecidableEq F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) (d_d d_f : ℕ) :
    spherePackMinLengthFCSPCDP F f d_d d_f =
      sInf {n' : ℕ |
        (∃ v : Fin (minFibreCard f) → (Fin n' → F), Function.Injective v ∧
          ∀ i j, i ≠ j → d_d ≤ bSymbolDist 2 (v i) (v j)) ∧
        (Finset.univ.image f).card *
          minUnionSeparatedPairBallCard F n' (minFibreCard f) d_d ((d_f - 1) / 2) ≤
          Fintype.card F ^ n'} := rfl

/-- Explicit volume-based sphere-packing minimum block length (`cor:sphere-pack-explicit`). -/
noncomputable def spherePackMinLengthExplicit (F : Type*) [Fintype F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) (d_d : ℕ) : ℕ :=
  sInf {n' : ℕ |
    (Finset.univ.image f).card * minFibreCard f *
      bSymbolBallVolume 2 (Fintype.card F) n' ((d_d - 1) / 2) ≤ Fintype.card F ^ n'}

/-- Definitional expansion of `spherePackMinLengthExplicit`. -/
theorem spherePackMinLengthExplicit_def (F : Type*) [Fintype F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) (d_d : ℕ) :
    spherePackMinLengthExplicit F f d_d =
      sInf {n' : ℕ |
        (Finset.univ.image f).card * minFibreCard f *
          bSymbolBallVolume 2 (Fintype.card F) n' ((d_d - 1) / 2) ≤ Fintype.card F ^ n'} := rfl

private lemma exists_inj_from_minFibreCard {k : ℕ} {F β : Type*} [Fintype F]
    [DecidableEq β] (f : (Fin k → F) → β) {a : β} (ha : a ∈ Finset.univ.image f) :
    ∃ g : Fin (minFibreCard f) → (Fin k → F),
      Function.Injective g ∧ ∀ j, g j ∈ Finset.univ.filter fun x ↦ f x = a := by
  let Fa := Finset.univ.filter fun x ↦ f x = a
  have hle : minFibreCard f ≤ Fa.card := minFibreCard_le_fibre f ha
  let eFa : Fa ≃ Fin Fa.card := (Fintype.equivFin Fa).trans (finCongr (Fintype.card_coe Fa))
  refine ⟨fun j ↦ (eFa.symm ⟨j.1, j.2.trans_le hle⟩).1, fun j₁ j₂ h ↦ ?_, fun j ↦ ?_⟩
  · have hsub : eFa.symm ⟨j₁.1, j₁.2.trans_le hle⟩ = eFa.symm ⟨j₂.1, j₂.2.trans_le hle⟩ :=
      Subtype.ext h
    have hfin := congrArg Fin.val (eFa.symm.injective hsub)
    exact Fin.ext hfin
  · exact (eFa.symm ⟨j.1, j.2.trans_le hle⟩).2

private lemma mem_spherePackSet_of_isFCSPC {k r : ℕ} {F β : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq β] {f : (Fin k → F) → β} {t : ℕ}
    {enc : (Fin k → F) → (Fin (k + r) → F)} (henc : IsFCSPC f (2 * t + 1) enc) :
    (∃ v : Fin (minFibreCard f) → (Fin (k + r) → F), Function.Injective v) ∧
      (Finset.univ.image f).card *
        minUnionPairBallCard F (k + r) (minFibreCard f) t ≤ Fintype.card F ^ (k + r) := by
  let U : β → Finset (Fin (k + r) → F) := fun a ↦
    (Finset.univ.filter fun x ↦ f x = a).biUnion fun x ↦ bSymbolBall 2 (enc x) t
  have hdisj : (Finset.univ.image f : Set β).PairwiseDisjoint U := by
    intro a₁ _ a₂ _ hne
    change Disjoint (U a₁) (U a₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_biUnion.mp hy₁ with ⟨x₁, hx₁, hyb₁⟩
    rcases Finset.mem_biUnion.mp hy₂ with ⟨x₂, hx₂, hyb₂⟩
    have hf₁ : f x₁ = a₁ := (Finset.mem_filter.mp hx₁).2
    have hf₂ : f x₂ = a₂ := (Finset.mem_filter.mp hx₂).2
    have hfx : f x₁ ≠ f x₂ := hf₁ ▸ hf₂ ▸ hne
    have hdist : 2 * t + 1 ≤ bSymbolDist 2 (enc x₁) (enc x₂) := henc.2 x₁ x₂ hfx
    have hd₁ : bSymbolDist 2 (enc x₁) y ≤ t := mem_bSymbolBall.mp hyb₁
    have hd₂ : bSymbolDist 2 y (enc x₂) ≤ t := by
      rw [bSymbolDist_comm]
      exact mem_bSymbolBall.mp hyb₂
    have htri := bSymbolDist_triangle 2 (enc x₁) y (enc x₂)
    omega
  have hfibre_le : ∀ a ∈ Finset.univ.image f,
      minUnionPairBallCard F (k + r) (minFibreCard f) t ≤ (U a).card := by
    intro a ha
    obtain ⟨g, hg_inj, hg_mem⟩ := exists_inj_from_minFibreCard f ha
    let v : Fin (minFibreCard f) → (Fin (k + r) → F) := fun j ↦ enc (g j)
    have hv_inj : Function.Injective v := henc.1.injective.comp hg_inj
    have hsub : (Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t) ⊆ U a := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨j, -, hyj⟩
      exact Finset.mem_biUnion.mpr ⟨g j, hg_mem j, hyj⟩
    exact (minUnionPairBallCard_le hv_inj).trans (Finset.card_le_card hsub)
  have hex_v : ∃ v : Fin (minFibreCard f) → (Fin (k + r) → F), Function.Injective v := by
    by_cases himg : (Finset.univ.image f).Nonempty
    · obtain ⟨a, ha⟩ := himg
      obtain ⟨g, hg_inj, -⟩ := exists_inj_from_minFibreCard f ha
      exact ⟨fun j ↦ enc (g j), henc.1.injective.comp hg_inj⟩
    · have hmin0 : minFibreCard f = 0 := by
        rw [minFibreCard_def, dite_eq_right_of_eq_false (eq_false himg)]
      rw [hmin0]
      exact ⟨fun j ↦ Fin.elim0 j, fun j₁ ↦ Fin.elim0 j₁⟩
  refine ⟨hex_v, ?_⟩
  calc
    (Finset.univ.image f).card * minUnionPairBallCard F (k + r) (minFibreCard f) t
      = ∑ _a ∈ Finset.univ.image f, minUnionPairBallCard F (k + r) (minFibreCard f) t := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ Finset.univ.image f, (U a).card := Finset.sum_le_sum hfibre_le
    _ = ((Finset.univ.image f).biUnion U).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin (k + r) → F)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card F ^ (k + r) := by simp

/-- **Sphere-packing block-length bound for plain FCSPC** (`thm:sphere-pack-fcspc`): every
`(f : 2 * t + 1)_p`-FCSPC of length `k + r` satisfies `spherePackMinLengthFCSPC F f t ≤ k + r`. -/
theorem spherePackMinLengthFCSPC_le_length {k r : ℕ} {F β : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq β] (f : (Fin k → F) → β) (t : ℕ)
    {enc : (Fin k → F) → (Fin (k + r) → F)} (henc : IsFCSPC f (2 * t + 1) enc) :
    spherePackMinLengthFCSPC F f t ≤ k + r :=
  Nat.sInf_le (mem_spherePackSet_of_isFCSPC henc)

/-- **Sphere-packing redundancy lower bound for plain FCSPC** (`thm:sphere-pack-fcspc`):
`spherePackMinLengthFCSPC F f t - k ≤ optRedundancyPairPlain F f (2 * t + 1)`. -/
theorem optRedundancyPairPlain_ge_spherePack {F : Type*} [Fintype F] [DecidableEq F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) (t : ℕ) :
    spherePackMinLengthFCSPC F f t - k ≤ optRedundancyPairPlain F f (2 * t + 1) := by
  obtain ⟨enc, henc⟩ := exists_isFCSPC_eq f (2 * t + 1)
  have hle := spherePackMinLengthFCSPC_le_length f t henc
  omega

private lemma two_mul_pred_div_two_add_one_le {d : ℕ} (hd : 1 ≤ d) :
    2 * ((d - 1) / 2) + 1 ≤ d := by
  omega

private lemma mem_spherePackDPSet_of_isFCSPCDP {k r : ℕ} {F β : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq β] {f : (Fin k → F) → β} {d_d d_f : ℕ}
    {enc : (Fin k → F) → (Fin (k + r) → F)} (henc : IsFCSPCDP f d_d d_f enc) :
    (∃ v : Fin (minFibreCard f) → (Fin (k + r) → F), Function.Injective v ∧
      ∀ i j, i ≠ j → d_d ≤ bSymbolDist 2 (v i) (v j)) ∧
    (Finset.univ.image f).card *
      minUnionSeparatedPairBallCard F (k + r) (minFibreCard f) d_d ((d_f - 1) / 2) ≤
      Fintype.card F ^ (k + r) := by
  set t_f := (d_f - 1) / 2
  let U : β → Finset (Fin (k + r) → F) := fun a ↦
    (Finset.univ.filter fun x ↦ f x = a).biUnion fun x ↦ bSymbolBall 2 (enc x) t_f
  have hdisj : (Finset.univ.image f : Set β).PairwiseDisjoint U := by
    intro a₁ _ a₂ _ hne
    change Disjoint (U a₁) (U a₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_biUnion.mp hy₁ with ⟨x₁, hx₁, hyb₁⟩
    rcases Finset.mem_biUnion.mp hy₂ with ⟨x₂, hx₂, hyb₂⟩
    have hf₁ : f x₁ = a₁ := (Finset.mem_filter.mp hx₁).2
    have hf₂ : f x₂ = a₂ := (Finset.mem_filter.mp hx₂).2
    have hfx : f x₁ ≠ f x₂ := hf₁ ▸ hf₂ ▸ hne
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hfx (congrArg f h)
    have henc_ne : enc x₁ ≠ enc x₂ := henc.1.injective.ne hx_ne
    have hpos : 1 ≤ bSymbolDist 2 (enc x₁) (enc x₂) :=
      (bSymbolDist_pos_iff (b := 2) (by omega)).mpr henc_ne
    have hdf_le : d_f ≤ bSymbolDist 2 (enc x₁) (enc x₂) := henc.2.2 x₁ x₂ hfx
    have hsep : 2 * t_f + 1 ≤ bSymbolDist 2 (enc x₁) (enc x₂) := by
      rcases Nat.eq_zero_or_pos d_f with hdf0 | hdfpos
      · subst hdf0
        simpa [t_f] using hpos
      · exact (two_mul_pred_div_two_add_one_le hdfpos).trans hdf_le
    have hd₁ : bSymbolDist 2 (enc x₁) y ≤ t_f := mem_bSymbolBall.mp hyb₁
    have hd₂ : bSymbolDist 2 y (enc x₂) ≤ t_f := by
      rw [bSymbolDist_comm]
      exact mem_bSymbolBall.mp hyb₂
    have htri := bSymbolDist_triangle 2 (enc x₁) y (enc x₂)
    omega
  have hfibre_le : ∀ a ∈ Finset.univ.image f,
      minUnionSeparatedPairBallCard F (k + r) (minFibreCard f) d_d t_f ≤ (U a).card := by
    intro a ha
    obtain ⟨g, hg_inj, hg_mem⟩ := exists_inj_from_minFibreCard f ha
    let v : Fin (minFibreCard f) → (Fin (k + r) → F) := fun j ↦ enc (g j)
    have hv_inj : Function.Injective v := henc.1.injective.comp hg_inj
    have hv_sep : ∀ i j, i ≠ j → d_d ≤ bSymbolDist 2 (v i) (v j) := fun i j hij ↦
      henc.2.1 (g i) (g j) (hg_inj.ne hij)
    have hsub : (Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t_f) ⊆ U a := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨j, -, hyj⟩
      exact Finset.mem_biUnion.mpr ⟨g j, hg_mem j, hyj⟩
    exact (minUnionSeparatedPairBallCard_le hv_inj hv_sep).trans (Finset.card_le_card hsub)
  have hex_v :
      ∃ v : Fin (minFibreCard f) → (Fin (k + r) → F), Function.Injective v ∧
        ∀ i j, i ≠ j → d_d ≤ bSymbolDist 2 (v i) (v j) := by
    by_cases himg : (Finset.univ.image f).Nonempty
    · obtain ⟨a, ha⟩ := himg
      obtain ⟨g, hg_inj, -⟩ := exists_inj_from_minFibreCard f ha
      exact ⟨fun j ↦ enc (g j), henc.1.injective.comp hg_inj,
        fun i j hij ↦ henc.2.1 (g i) (g j) (hg_inj.ne hij)⟩
    · have hmin0 : minFibreCard f = 0 := by
        rw [minFibreCard_def, dite_eq_right_of_eq_false (eq_false himg)]
      rw [hmin0]
      exact ⟨fun j ↦ Fin.elim0 j, fun j₁ ↦ Fin.elim0 j₁, fun j₁ ↦ Fin.elim0 j₁⟩
  refine ⟨hex_v, ?_⟩
  calc
    (Finset.univ.image f).card *
        minUnionSeparatedPairBallCard F (k + r) (minFibreCard f) d_d t_f
      = ∑ _a ∈ Finset.univ.image f,
          minUnionSeparatedPairBallCard F (k + r) (minFibreCard f) d_d t_f := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ Finset.univ.image f, (U a).card := Finset.sum_le_sum hfibre_le
    _ = ((Finset.univ.image f).biUnion U).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin (k + r) → F)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card F ^ (k + r) := by simp

/-- **Sphere-packing block-length bound for FCSPC-DP** (`thm:sphere-pack-dp`): every
`(f : d_d, d_f)_p`-FCSPC-DP of length `k + r` satisfies
`spherePackMinLengthFCSPCDP F f d_d d_f ≤ k + r`. -/
theorem spherePackMinLengthFCSPCDP_le_length {k r : ℕ} {F β : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq β] (f : (Fin k → F) → β) (d_d d_f : ℕ)
    {enc : (Fin k → F) → (Fin (k + r) → F)} (henc : IsFCSPCDP f d_d d_f enc) :
    spherePackMinLengthFCSPCDP F f d_d d_f ≤ k + r :=
  Nat.sInf_le (mem_spherePackDPSet_of_isFCSPCDP henc)

/-- **Sphere-packing redundancy lower bound for FCSPC-DP** (`thm:sphere-pack-dp`):
`spherePackMinLengthFCSPCDP F f d_d d_f - k ≤ optRedundancyPair F f d_d d_f`. -/
theorem optRedundancyPair_ge_spherePack {F : Type*} [Fintype F] [DecidableEq F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) (d_d d_f : ℕ) :
    spherePackMinLengthFCSPCDP F f d_d d_f - k ≤ optRedundancyPair F f d_d d_f := by
  obtain ⟨enc, henc⟩ := exists_isFCSPCDP_eq f d_d d_f
  have hle := spherePackMinLengthFCSPCDP_le_length f d_d d_f henc
  omega

/-- **Explicit volume comparison for sphere-packing bounds** (`cor:sphere-pack-explicit`):
for `d_d ≤ d_f`, `spherePackMinLengthExplicit F f d_d ≤ spherePackMinLengthFCSPCDP F f d_d d_f`.
-/
theorem spherePackMinLengthExplicit_le_dp {F : Type*} [Fintype F] [DecidableEq F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) {d_d d_f : ℕ}
    (hdf : d_d ≤ d_f) :
    spherePackMinLengthExplicit F f d_d ≤ spherePackMinLengthFCSPCDP F f d_d d_f := by
  obtain ⟨r, enc, henc⟩ := exists_isFCSPCDP f d_d d_f
  have hne :
      {n' : ℕ |
        (∃ v : Fin (minFibreCard f) → (Fin n' → F), Function.Injective v ∧
          ∀ i j, i ≠ j → d_d ≤ bSymbolDist 2 (v i) (v j)) ∧
        (Finset.univ.image f).card *
          minUnionSeparatedPairBallCard F n' (minFibreCard f) d_d ((d_f - 1) / 2) ≤
          Fintype.card F ^ n'}.Nonempty :=
    ⟨k + r, mem_spherePackDPSet_of_isFCSPCDP henc⟩
  refine csInf_le_csInf (OrderBot.bddBelow _) hne ?_
  rintro n' ⟨⟨v₀, hv₀_inj, hv₀_sep⟩, hvol⟩
  set t_d := (d_d - 1) / 2
  set t_f := (d_f - 1) / 2
  have htd_le : t_d ≤ t_f := Nat.div_le_div_right (Nat.sub_le_sub_right hdf 1)
  have hball_le :
      minFibreCard f * bSymbolBallVolume 2 (Fintype.card F) n' t_d ≤
        minUnionSeparatedPairBallCard F n' (minFibreCard f) d_d t_f := by
    have hne_balls :
        {m : ℕ | ∃ v : Fin (minFibreCard f) → (Fin n' → F), Function.Injective v ∧
          (∀ i j, i ≠ j → d_d ≤ bSymbolDist 2 (v i) (v j)) ∧
          (Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t_f).card = m}.Nonempty :=
      ⟨_, v₀, hv₀_inj, hv₀_sep, rfl⟩
    refine le_csInf hne_balls ?_
    rintro m ⟨v, hv_inj, hv_sep, rfl⟩
    have hdisj :
        (Set.univ : Set (Fin (minFibreCard f))).PairwiseDisjoint
          fun j ↦ bSymbolBall 2 (v j) t_d := by
      intro i _ j _ hij
      change Disjoint (bSymbolBall 2 (v i) t_d) (bSymbolBall 2 (v j) t_d)
      rw [Finset.disjoint_left]
      intro y hyi hyj
      have hne_v : v i ≠ v j := hv_inj.ne hij
      have hpos : 1 ≤ bSymbolDist 2 (v i) (v j) :=
        (bSymbolDist_pos_iff (b := 2) (by omega)).mpr hne_v
      have hd_le : d_d ≤ bSymbolDist 2 (v i) (v j) := hv_sep i j hij
      have hsep_d : 2 * t_d + 1 ≤ bSymbolDist 2 (v i) (v j) := by
        rcases Nat.eq_zero_or_pos d_d with hd0 | hdpos
        · subst hd0
          simpa [t_d] using hpos
        · exact (two_mul_pred_div_two_add_one_le hdpos).trans hd_le
      have hdi : bSymbolDist 2 (v i) y ≤ t_d := mem_bSymbolBall.mp hyi
      have hdj : bSymbolDist 2 y (v j) ≤ t_d := by
        rw [bSymbolDist_comm]
        exact mem_bSymbolBall.mp hyj
      have htri := bSymbolDist_triangle 2 (v i) y (v j)
      omega
    have hsub :
        (Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t_d) ⊆
          Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t_f := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨j, -, hyj⟩
      exact Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, mem_bSymbolBall.mpr ((mem_bSymbolBall.mp hyj).trans htd_le)⟩
    calc
      minFibreCard f * bSymbolBallVolume 2 (Fintype.card F) n' t_d
        = ∑ _j : Fin (minFibreCard f), bSymbolBallVolume 2 (Fintype.card F) n' t_d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = ∑ j : Fin (minFibreCard f), (bSymbolBall 2 (v j) t_d).card := by
            refine Finset.sum_congr rfl fun j _ ↦ (card_bSymbolBall 2 (v j) t_d).symm
      _ = (Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t_d).card :=
            (Finset.card_biUnion (hdisj.subset (Set.subset_univ _))).symm
      _ ≤ (Finset.univ.biUnion fun j ↦ bSymbolBall 2 (v j) t_f).card :=
            Finset.card_le_card hsub
  calc
    (Finset.univ.image f).card * minFibreCard f *
        bSymbolBallVolume 2 (Fintype.card F) n' t_d
      = (Finset.univ.image f).card *
          (minFibreCard f * bSymbolBallVolume 2 (Fintype.card F) n' t_d) := by ring
    _ ≤ (Finset.univ.image f).card *
          minUnionSeparatedPairBallCard F n' (minFibreCard f) d_d t_f :=
        Nat.mul_le_mul_left _ hball_le
    _ ≤ Fintype.card F ^ n' := hvol

/-- **Explicit volume sphere-packing redundancy lower bound** (`cor:sphere-pack-explicit`):
for `d_d ≤ d_f`, `spherePackMinLengthExplicit F f d_d - k ≤ optRedundancyPair F f d_d d_f`. -/
theorem optRedundancyPair_ge_spherePack_explicit {F : Type*} [Fintype F] [DecidableEq F]
    {k : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) {d_d d_f : ℕ}
    (hdf : d_d ≤ d_f) :
    spherePackMinLengthExplicit F f d_d - k ≤ optRedundancyPair F f d_d d_f := by
  have h1 := spherePackMinLengthExplicit_le_dp f hdf
  have h2 := optRedundancyPair_ge_spherePack f d_d d_f
  omega

end SpherePacking

end Papers.arxiv_2609_10989
