module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On the leading and penultimate leading coefficients for NRS(2) applied to a cubic
polynomial", arXiv:2603.10728 (2026-03-11), https://arxiv.org/abs/2603.10728. Original paper
copyright (c) 2026 Mario DeFranco, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2603_10728.ShiftIdentities
public import Papers.arxiv_2603_10728.ParityCone

/-!
# Multiset Embeddings, Parity Cones, and Canonical Lifts in $\tilde{\mathrm{CH}}_2$

This module bridges the non-commutative Chebyshev shift ring $\tilde{\mathrm{CH}}_2$
(`Papers.«arxiv-2603.10728».ChebyshevShift`) and integer multiset parity cones
(`Papers.«arxiv-2603.10728».ParityCone`), formalizing lines 250–397 of Mario DeFranco,
*On the leading and penultimate leading coefficients for NRS(2) applied to a cubic polynomial*
(`arXiv:2603.10728`), together with the multiset evaluation of $W_0$ and a constructive cone-lift
operator for `proj ℤ (tiMultiset M) • tiMultiset N`.

## Main declarations

- **Multiset embeddings into $\tilde{\mathrm{CH}}_2$ and $\mathrm{CH}_2$**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.tiMultiset`: embedding sending `M : Multiset ℤ` to
    $\sum_{i \in M} \tilde{h}_i$, with `tiMultiset_def`, `tiMultiset_zero`, `tiMultiset_singleton`,
    `tiMultiset_add`, `tiMultiset_sum`, `toFinsupp_tiMultiset`, `tiMultiset_eq_sum_count`,
    `tiMultiset_injective`, `shift_tiMultiset`, `tiMultiset_minkowskiAdd_eq_sum`,
    `tiMultiset_minkowskiAdd_eq_sum_count`, `W₀_tiMultiset`, and `W₀_tiMultiset_eq_proj_smul`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.hMultiset`: image in $\mathbb{Z}[X]$ sending `M` to
    $\sum_{i \in M} S_i$, with `hMultiset_def`, `hMultiset_zero`, `hMultiset_singleton`,
    `hMultiset_add`, `hMultiset_sum`, `proj_tiMultiset`, and `hMultiset_mem_chPos`.
- **Positive cones $\tilde{\mathrm{CH}}_2^+$ and $\tilde{\mathrm{CH}}_2(c)$**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.IsTildeCHPos` and
    `Papers.«arxiv-2603.10728».ChebyshevShift.IsTildeCHCone`, with `_def` lemmas,
    `isTildeCHPos_zero`, `isTildeCHPos_ti`, `IsTildeCHPos.add`, `IsTildeCHPos.proj_mem_chPos`,
    `isTildeCHCone_zero`, `isTildeCHCone_ti`, `IsTildeCHCone.add`, `isTildeCHCone_succ_subset`,
    `IsTildeCHCone.mono`, `IsTildeCHCone.shift`, and `IsTildeCHCone.mul`.
- **Left multiplication and positivity (`\label{l left Rc}`, `\label{l pos}`)**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.ti_nat_mul_tiMultiset`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.ti_nat_mul_tiMultiset_mem_parityCone`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.ti_nat_mul_tiMultiset_mem_tildeCHCone`, and
    `Papers.«arxiv-2603.10728».ChebyshevShift.ti_of_nonneg_mul_tiMultiset_mem_tildeCHCone`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.posWitnessMultiset`,
    `count_neg_sub_two_le_of_parityCone`, `proj_tiMultiset_eq_posWitnessMultiset`,
    `mem_posWitnessMultiset_imp_mem`, `proj_tiMultiset_mem_chPos`, and
    `IsTildeCHCone.proj_mem_chPos`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.liftConeMul`, `proj_tiMultiset_smul_tiMultiset`,
    `Papers.«arxiv-2603.10728».ParityCone.liftConeMul`, `forall_le_liftConeMul`, and
    `natDegree_proj_tiMultiset_le`.

## Source correspondence

- `NRS_2_d3_pen.tex` (lines 250–397):
  - Definition of $\tilde{h}(M)$, $\tilde{\mathrm{CH}}_2^+$, and $\mathrm{CH}_2^+$ (lines 250–261):
    `tiMultiset`, `IsTildeCHPos`, `IsCHPos`, `hMultiset_mem_chPos`, `IsTildeCHPos.proj_mem_chPos`.
  - Definition `\label{d Rc}` of $\tilde{\mathrm{CH}}_2(c)$ (lines 313–317): `IsTildeCHCone`,
    `isTildeCHCone_succ_subset`, `IsTildeCHCone.shift`.
  - Lemma 6 (`\label{l left Rc}`, lines 354–370): `ti_nat_mul_tiMultiset`,
    `ti_nat_mul_tiMultiset_mem_parityCone`, `ti_nat_mul_tiMultiset_mem_tildeCHCone`,
    `ti_of_nonneg_mul_tiMultiset_mem_tildeCHCone`.
  - Lemma 7 (`\label{l pos}`, lines 372–396): `count_neg_sub_two_le_of_parityCone`,
    `posWitnessMultiset`, `proj_tiMultiset_eq_posWitnessMultiset`, `proj_tiMultiset_mem_chPos`,
    `IsTildeCHCone.proj_mem_chPos`.
  - Section 4 $W_0$ multiset identity and lifted cone multiplication:
    `W₀_tiMultiset`, `W₀_tiMultiset_eq_proj_smul`, `liftConeMul`,
    `proj_tiMultiset_smul_tiMultiset`, `Papers.«arxiv-2603.10728».ParityCone.liftConeMul`,
    `forall_le_liftConeMul`, `natDegree_proj_tiMultiset_le`.

## Formalization notes

- In the proof of Lemma 6 (`\label{l left Rc}`, line 363), the shift sum is printed as
  $\sum_{j=-i}^i S_{-i+2j}$ rather than $\sum_{j=0}^i S_{-i+2j}$, and line 367 writes
  $\tilde{h}([-i,i]+M) \in R(0+c)$ instead of $[-i,i]+M \in R(0+c)$ (meaning
  $\tilde{h}([-i,i]+M) \in \tilde{\mathrm{CH}}_2(0+c)$).
- For the step-2 parity-cone discrepancy in `\label{d Rc}` (line 305 vs. `\eqref{Rc}`), see
  `Papers.«arxiv-2603.10728».ParityCone`.
-/

namespace Papers.arxiv_2603_10728

open Polynomial
open scoped Polynomial

public section

namespace ChebyshevShift

/-! ### 1. Multiset embeddings into `ChebyshevShift ℤ` and `ℤ[X]` -/

section MultisetEmbeddings

/-- Canonical embedding of a finite integer multiset `M` into `ChebyshevShift ℤ`, sending `M` to
the sum of `ti ℤ i` over `i ∈ M` counted with multiplicity. -/
@[expose] noncomputable def tiMultiset (M : Multiset ℤ) : ChebyshevShift ℤ :=
  (M.map (ti ℤ)).sum

/-- Definitional unfolding of `tiMultiset`. -/
theorem tiMultiset_def (M : Multiset ℤ) : tiMultiset M = (M.map (ti ℤ)).sum := rfl

@[simp, grind =] theorem tiMultiset_zero : tiMultiset 0 = 0 := by simp [tiMultiset_def]

@[simp, grind =] theorem tiMultiset_singleton (i : ℤ) : tiMultiset {i} = ti ℤ i := by
  simp [tiMultiset_def]

@[simp, grind =] theorem tiMultiset_add (M₁ M₂ : Multiset ℤ) :
    tiMultiset (M₁ + M₂) = tiMultiset M₁ + tiMultiset M₂ := by simp [tiMultiset_def]

/-- `tiMultiset` commutes with multiset sums of integer multisets. -/
theorem tiMultiset_sum (S : Multiset (Multiset ℤ)) :
    tiMultiset S.sum = (S.map tiMultiset).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons M S ih => simp [ih]

@[simp, grind =]
theorem toFinsupp_tiMultiset (M : Multiset ℤ) (i : ℤ) :
    (tiMultiset M).toFinsupp i = (M.count i : ℤ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [← Multiset.singleton_add, tiMultiset_add, toFinsupp_add, Finsupp.add_apply,
      tiMultiset_singleton, toFinsupp_ti, Finsupp.single_apply, Multiset.count_add,
      Multiset.count_singleton, ih]
    by_cases h : a = i
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Multiplicity expansion of `tiMultiset M` over `M.toFinset`. -/
theorem tiMultiset_eq_sum_count (M : Multiset ℤ) :
    tiMultiset M = ∑ i ∈ M.toFinset, (M.count i : ℤ) • ti ℤ i := by
  rw [tiMultiset_def, Finset.sum_multiset_map_count]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [natCast_zsmul]

/-- Distinct integer multisets map to distinct elements under `tiMultiset`. -/
theorem tiMultiset_injective : Function.Injective tiMultiset := by
  intro M₁ M₂ h
  ext i
  have hc := congrArg (fun g : ChebyshevShift ℤ ↦ g.toFinsupp i) h
  simp only [toFinsupp_tiMultiset] at hc
  exact Int.ofNat.inj hc

@[simp, grind =]
theorem shift_tiMultiset (k : ℤ) (M : Multiset ℤ) :
    shift ℤ k (tiMultiset M) = tiMultiset (multisetShift k M) := by
  rw [tiMultiset_def, map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, shift_ti]
  rw [tiMultiset_def, multisetShift_eq_map, Multiset.map_map]
  rfl

/-- Expansion of `tiMultiset (minkowskiAdd M₁ M₂)` as a sum of pairwise generator sums. -/
theorem tiMultiset_minkowskiAdd_eq_sum (M₁ M₂ : Multiset ℤ) :
    tiMultiset (minkowskiAdd M₁ M₂) =
      (M₁.bind fun a ↦ M₂.map fun b ↦ ti ℤ (a + b)).sum := by
  rw [tiMultiset_def, minkowskiAdd_def, Multiset.map_bind]
  congr 1
  exact Multiset.bind_congr fun a _ ↦ by
    simp only [Multiset.map_map, Function.comp_def]

/-- Multiplicity-weighted `Finset.sum` expansion of `tiMultiset (minkowskiAdd M₁ M₂)`. -/
theorem tiMultiset_minkowskiAdd_eq_sum_count (M₁ M₂ : Multiset ℤ) :
    tiMultiset (minkowskiAdd M₁ M₂) =
      ∑ a ∈ M₁.toFinset, ∑ b ∈ M₂.toFinset,
        ((M₁.count a : ℤ) * (M₂.count b : ℤ)) • ti ℤ (a + b) := by
  rw [tiMultiset_minkowskiAdd_eq_sum, Multiset.sum_bind, Finset.sum_multiset_map_count]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_multiset_map_count, ← natCast_zsmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← natCast_zsmul, ← mul_smul]

/-- Evaluation of `W₀` on three `tiMultiset` elements via Minkowski addition. -/
theorem W₀_tiMultiset (M₁ M₂ M₃ : Multiset ℤ) :
    W₀ ℤ (tiMultiset M₁) (tiMultiset M₂) (tiMultiset M₃) =
      tiMultiset M₂ * tiMultiset (minkowskiAdd M₁ M₃) := by
  have hbase : ∀ (a : ℤ) (g₂ : ChebyshevShift ℤ) (c : ℤ),
      W₀ ℤ (ti ℤ a) g₂ (ti ℤ c) = g₂ * ti ℤ (a + c) := fun a g₂ c ↦ by
    rw [W₀_def, shift_ti, shift_ti, ← sub_eq_add_neg, ← sub_eq_add_neg,
      ti_mul_ti_sub_ti_pred_mul_ti_pred, add_comm c a]
  have hright : ∀ (a : ℤ) (M : Multiset ℤ),
      W₀ ℤ (ti ℤ a) (tiMultiset M₂) (tiMultiset M) =
        tiMultiset M₂ * tiMultiset (M.map fun c ↦ a + c) := by
    intro a M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons c M ih =>
      rw [← Multiset.singleton_add, tiMultiset_add, tiMultiset_singleton, W₀_add_right, hbase, ih,
        Multiset.map_add, tiMultiset_add, Multiset.map_singleton, tiMultiset_singleton, mul_add]
  induction M₁ using Multiset.induction_on with
  | empty => simp
  | cons a M₁ ih =>
    rw [← Multiset.singleton_add, tiMultiset_add, tiMultiset_singleton, W₀_add_left, hright, ih,
      minkowskiAdd_add_left, singleton_minkowskiAdd, tiMultiset_add, mul_add]

/-- Action form of `W₀_tiMultiset`: `W₀ ℤ (tiMultiset M₁) (tiMultiset M₂) (tiMultiset M₃)` equals
`proj ℤ (tiMultiset M₂) • tiMultiset (minkowskiAdd M₁ M₃)`. -/
theorem W₀_tiMultiset_eq_proj_smul (M₁ M₂ M₃ : Multiset ℤ) :
    W₀ ℤ (tiMultiset M₁) (tiMultiset M₂) (tiMultiset M₃) =
      proj ℤ (tiMultiset M₂) • tiMultiset (minkowskiAdd M₁ M₃) := by
  rw [W₀_tiMultiset, mul_eq_proj_smul]

/-- Image of a finite integer multiset `M` in `ℤ[X]`, sending `M` to the sum of
`Polynomial.Chebyshev.S ℤ i` over `i ∈ M` counted with multiplicity. -/
@[expose] noncomputable def hMultiset (M : Multiset ℤ) : ℤ[X] :=
  (M.map (Polynomial.Chebyshev.S ℤ)).sum

/-- Definitional unfolding of `hMultiset`. -/
theorem hMultiset_def (M : Multiset ℤ) :
    hMultiset M = (M.map (Polynomial.Chebyshev.S ℤ)).sum := rfl

@[simp, grind =] theorem hMultiset_zero : hMultiset 0 = 0 := by simp [hMultiset_def]

@[simp, grind =] theorem hMultiset_singleton (i : ℤ) :
    hMultiset {i} = Polynomial.Chebyshev.S ℤ i := by simp [hMultiset_def]

@[simp, grind =] theorem hMultiset_add (M₁ M₂ : Multiset ℤ) :
    hMultiset (M₁ + M₂) = hMultiset M₁ + hMultiset M₂ := by simp [hMultiset_def]

/-- `hMultiset` commutes with multiset sums of integer multisets. -/
theorem hMultiset_sum (S : Multiset (Multiset ℤ)) :
    hMultiset S.sum = (S.map hMultiset).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons M S ih => simp [ih]

/-- Compatibility of `proj ℤ` with the multiset embeddings `tiMultiset` and `hMultiset`. -/
theorem proj_tiMultiset (M : Multiset ℤ) : proj ℤ (tiMultiset M) = hMultiset M := by
  rw [tiMultiset_def, hMultiset_def, map_multiset_sum, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun i _ ↦ proj_ti ℤ i

/-- Every nonnegative integer multiset maps into `IsCHPos` under `hMultiset`. -/
theorem hMultiset_mem_chPos {M : Multiset ℤ} (hM : IsNonnegMultiset M) :
    IsCHPos (hMultiset M) := by
  rw [isCHPos_def]
  exact ⟨M, (isNonnegMultiset_def M).mp hM, hMultiset_def M⟩

end MultisetEmbeddings

/-! ### 2. Positive cones `IsTildeCHPos` and `IsTildeCHCone` -/

section PositiveCones

/-- The positive cone $\tilde{\mathrm{CH}}_2^+$ of elements `tiMultiset M` for nonnegative
multisets `M : Multiset ℤ`. -/
def IsTildeCHPos (g : ChebyshevShift ℤ) : Prop :=
  ∃ M : Multiset ℤ, IsNonnegMultiset M ∧ g = tiMultiset M

/-- Definitional characterization of `IsTildeCHPos`. -/
theorem isTildeCHPos_def (g : ChebyshevShift ℤ) :
    IsTildeCHPos g ↔ ∃ M : Multiset ℤ, IsNonnegMultiset M ∧ g = tiMultiset M :=
  Iff.rfl

/-- The parity cone $\tilde{\mathrm{CH}}_2(c)$ of elements `tiMultiset M` for
`ParityCone c M`. -/
def IsTildeCHCone (c : ℤ) (g : ChebyshevShift ℤ) : Prop :=
  ∃ M : Multiset ℤ, ParityCone c M ∧ g = tiMultiset M

/-- Definitional characterization of `IsTildeCHCone`. -/
theorem isTildeCHCone_def (c : ℤ) (g : ChebyshevShift ℤ) :
    IsTildeCHCone c g ↔ ∃ M : Multiset ℤ, ParityCone c M ∧ g = tiMultiset M :=
  Iff.rfl

@[simp]
theorem isTildeCHPos_zero : IsTildeCHPos 0 :=
  ⟨0, isNonnegMultiset_zero, tiMultiset_zero.symm⟩

/-- Every generator `ti ℤ i` with `0 ≤ i` belongs to `IsTildeCHPos`. -/
theorem isTildeCHPos_ti {i : ℤ} (hi : 0 ≤ i) : IsTildeCHPos (ti ℤ i) :=
  ⟨{i}, isNonnegMultiset_singleton.mpr hi, (tiMultiset_singleton i).symm⟩

/-- `IsTildeCHPos` is closed under addition. -/
theorem IsTildeCHPos.add {g₁ g₂ : ChebyshevShift ℤ}
    (h₁ : IsTildeCHPos g₁) (h₂ : IsTildeCHPos g₂) : IsTildeCHPos (g₁ + g₂) := by
  rcases (isTildeCHPos_def g₁).mp h₁ with ⟨M₁, hM₁, rfl⟩
  rcases (isTildeCHPos_def g₂).mp h₂ with ⟨M₂, hM₂, rfl⟩
  exact ⟨M₁ + M₂, hM₁.add hM₂, (tiMultiset_add M₁ M₂).symm⟩

/-- `proj ℤ` maps `IsTildeCHPos` into `IsCHPos`. -/
theorem IsTildeCHPos.proj_mem_chPos {g : ChebyshevShift ℤ} (hg : IsTildeCHPos g) :
    IsCHPos (proj ℤ g) := by
  rcases (isTildeCHPos_def g).mp hg with ⟨M, hM, rfl⟩
  rw [proj_tiMultiset]
  exact hMultiset_mem_chPos hM

@[simp]
theorem isTildeCHCone_zero (c : ℤ) : IsTildeCHCone c 0 :=
  ⟨0, parityCone_zero c, tiMultiset_zero.symm⟩

/-- Every generator `ti ℤ i` with `c ≤ i` belongs to `IsTildeCHCone c`. -/
theorem isTildeCHCone_ti {c i : ℤ} (hi : c ≤ i) : IsTildeCHCone c (ti ℤ i) :=
  ⟨{i}, singleton_mem_parityCone hi, (tiMultiset_singleton i).symm⟩

/-- `IsTildeCHCone c` is closed under addition. -/
theorem IsTildeCHCone.add {c : ℤ} {g₁ g₂ : ChebyshevShift ℤ}
    (h₁ : IsTildeCHCone c g₁) (h₂ : IsTildeCHCone c g₂) : IsTildeCHCone c (g₁ + g₂) := by
  rcases (isTildeCHCone_def c g₁).mp h₁ with ⟨M₁, hM₁, rfl⟩
  rcases (isTildeCHCone_def c g₂).mp h₂ with ⟨M₂, hM₂, rfl⟩
  exact ⟨M₁ + M₂, hM₁.add hM₂, (tiMultiset_add M₁ M₂).symm⟩

/-- Downward inclusion `IsTildeCHCone (c + 1) ⊆ IsTildeCHCone c`. -/
theorem isTildeCHCone_succ_subset {c : ℤ} {g : ChebyshevShift ℤ}
    (h : IsTildeCHCone (c + 1) g) : IsTildeCHCone c g := by
  rcases (isTildeCHCone_def (c + 1) g).mp h with ⟨M, hM, rfl⟩
  exact ⟨M, parityCone_succ_subset hM, rfl⟩

/-- Downward monotonicity of `IsTildeCHCone`: if `c₁ ≤ c₂`, then
`IsTildeCHCone c₂ ⊆ IsTildeCHCone c₁`. -/
theorem IsTildeCHCone.mono {c₁ c₂ : ℤ} {g : ChebyshevShift ℤ}
    (hc : c₁ ≤ c₂) (hg : IsTildeCHCone c₂ g) : IsTildeCHCone c₁ g := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hc)
  have hc2 : c₂ = c₁ + k := by omega
  rw [hc2] at hg
  clear hc hc2 hk
  revert hg
  induction k with
  | zero => simp
  | succ k ih =>
    intro hg
    exact ih (isTildeCHCone_succ_subset (by simpa [Nat.cast_add, add_assoc] using hg))

/-- Shifting by `k` maps `IsTildeCHCone c` into `IsTildeCHCone (c + k)`. -/
theorem IsTildeCHCone.shift {c : ℤ} {g : ChebyshevShift ℤ}
    (hg : IsTildeCHCone c g) (k : ℤ) : IsTildeCHCone (c + k) (shift ℤ k g) := by
  rcases (isTildeCHCone_def c g).mp hg with ⟨M, hM, rfl⟩
  exact ⟨multisetShift k M, hM.multisetShift k, shift_tiMultiset k M⟩

end PositiveCones

/-! ### 3. Left multiplication by `ti ℤ i` (`\label{l left Rc}`) -/

section LeftMulCone

private theorem ti_nat_mul_ti_eq_tiMultiset_stepTwoInterval_add (i : ℕ) (b : ℤ) :
    ti ℤ i * ti ℤ b =
      tiMultiset (minkowskiAdd (stepTwoInterval (-i) i) {b}) := by
  rw [ti_mul_ti_nat, minkowskiAdd_singleton, tiMultiset_def, Multiset.map_map, stepTwoInterval_def]
  have hle : -(i : ℤ) ≤ (i : ℤ) := by omega
  have hev : Even ((i : ℤ) - -(i : ℤ)) := ⟨(i : ℤ), by omega⟩
  simp only [hle, hev, and_self, ↓reduceIte, Multiset.map_map]
  rw [show ((i : ℤ) - -(i : ℤ)).toNat / 2 + 1 = i + 1 by omega]
  rw [Finset.sum_eq_multiset_sum, Finset.range_val]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ ↦ ?_)
  dsimp only [Function.comp_def]
  congr 1
  omega

/-- Left multiplication of `tiMultiset M` by `ti ℤ i` (`i : ℕ`) corresponds to Minkowski addition
with the centered step-2 interval `[-i, i]`. -/
theorem ti_nat_mul_tiMultiset (i : ℕ) (M : Multiset ℤ) :
    ti ℤ i * tiMultiset M =
      tiMultiset (minkowskiAdd (stepTwoInterval (-i) i) M) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons b M ih =>
    rw [← Multiset.singleton_add, tiMultiset_add, tiMultiset_singleton, mul_add, ih,
      ti_nat_mul_ti_eq_tiMultiset_stepTwoInterval_add, minkowskiAdd_add_right, tiMultiset_add]

/-- Minkowski addition with `[-i, i]` preserves `ParityCone c`. -/
theorem ti_nat_mul_tiMultiset_mem_parityCone {c : ℤ} {M : Multiset ℤ}
    (hM : ParityCone c M) (i : ℕ) :
    ParityCone c (minkowskiAdd (stepTwoInterval (-i) i) M) := by
  have h := (stepTwoInterval_neg_mem_parityCone_zero (i : ℤ)).minkowskiAdd hM
  rwa [zero_add] at h

/-- Left multiplication by `ti ℤ i` (`i : ℕ`) preserves `IsTildeCHCone c` on `tiMultiset M`. -/
theorem ti_nat_mul_tiMultiset_mem_tildeCHCone {c : ℤ} {M : Multiset ℤ}
    (hM : ParityCone c M) (i : ℕ) :
    IsTildeCHCone c (ti ℤ i * tiMultiset M) :=
  ⟨minkowskiAdd (stepTwoInterval (-i) i) M,
    ti_nat_mul_tiMultiset_mem_parityCone hM i, ti_nat_mul_tiMultiset i M⟩

/-- Left multiplication by `ti ℤ i` (`0 ≤ i`) preserves `IsTildeCHCone c` on `tiMultiset M`. -/
theorem ti_of_nonneg_mul_tiMultiset_mem_tildeCHCone {c : ℤ} {M : Multiset ℤ}
    (hM : ParityCone c M) {i : ℤ} (hi : 0 ≤ i) :
    IsTildeCHCone c (ti ℤ i * tiMultiset M) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  exact ti_nat_mul_tiMultiset_mem_tildeCHCone hM n

end LeftMulCone

/-! ### 4. Positivity of `proj ℤ` (`\label{l pos}`) and canonical constructive lift -/

section PositivityAndLift

/-- Constructive nonnegative-index witness multiset representing the net Chebyshev multiplicities
`M.count i - M.count (-i - 2)` for `0 ≤ i` in `M`. -/
@[expose] def posWitnessMultiset (M : Multiset ℤ) : Multiset ℕ :=
  (M.dedup.filter (0 ≤ ·)).bind fun i ↦
    Multiset.replicate (M.count i - M.count (-i - 2)) i.toNat

/-- Definitional unfolding of `posWitnessMultiset`. -/
theorem posWitnessMultiset_def (M : Multiset ℤ) :
    posWitnessMultiset M =
      (M.dedup.filter (0 ≤ ·)).bind fun i ↦
        Multiset.replicate (M.count i - M.count (-i - 2)) i.toNat :=
  rfl

@[simp, grind =]
theorem posWitnessMultiset_zero : posWitnessMultiset 0 = 0 := by
  simp [posWitnessMultiset_def]

@[simp, grind =]
theorem count_posWitnessMultiset (M : Multiset ℤ) (n : ℕ) :
    (posWitnessMultiset M).count n = M.count (n : ℤ) - M.count (-(n : ℤ) - 2) := by
  rw [posWitnessMultiset_def, Multiset.count_bind]
  set S := M.dedup.filter (0 ≤ ·)
  have hnodup : S.Nodup := (Multiset.nodup_dedup M).filter _
  have hmap :
      (S.map fun i ↦ (Multiset.replicate (M.count i - M.count (-i - 2)) i.toNat).count n) =
        S.map fun i ↦ if i = (n : ℤ) then M.count (n : ℤ) - M.count (-(n : ℤ) - 2) else 0 := by
    refine Multiset.map_congr rfl fun i hi ↦ ?_
    have hi0 : 0 ≤ i := (Multiset.mem_filter.mp hi).2
    rw [Multiset.count_replicate]
    split_ifs with h1 h2 h2
    · have heq : i = (n : ℤ) := by omega
      subst heq; rfl
    · omega
    · omega
    · rfl
  rw [hmap]
  by_cases hn : (n : ℤ) ∈ S
  · rw [← Multiset.cons_erase hn, Multiset.map_cons, Multiset.sum_cons]
    simp only [↓reduceIte]
    have hnot : (n : ℤ) ∉ S.erase (n : ℤ) :=
      (Multiset.nodup_cons.mp (by rwa [Multiset.cons_erase hn])).1
    have hzero :
        ((S.erase (n : ℤ)).map
            fun i ↦ if i = (n : ℤ) then M.count (n : ℤ) - M.count (-(n : ℤ) - 2) else 0).sum =
          0 := by
      refine Multiset.sum_eq_zero fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩
      simp [show i ≠ (n : ℤ) from fun heq ↦ hnot (heq ▸ hi)]
    rw [hzero, add_zero]
  · have hzero :
        (S.map
            fun i ↦ if i = (n : ℤ) then M.count (n : ℤ) - M.count (-(n : ℤ) - 2) else 0).sum =
          0 := by
      refine Multiset.sum_eq_zero fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩
      simp [show i ≠ (n : ℤ) from fun heq ↦ hn (heq ▸ hi)]
    have hnM : (n : ℤ) ∉ M := fun hmem ↦
      hn (Multiset.mem_filter.mpr ⟨Multiset.mem_dedup.mpr hmem, Int.natCast_nonneg n⟩)
    rw [hzero, Multiset.count_eq_zero_of_notMem hnM, Nat.zero_sub]

/-- Every index appearing in `posWitnessMultiset M` belongs to `M` as an integer. -/
theorem mem_posWitnessMultiset_imp_mem {M : Multiset ℤ} {i : ℕ}
    (hi : i ∈ posWitnessMultiset M) : (i : ℤ) ∈ M := by
  have hpos : 0 < (posWitnessMultiset M).count i := Multiset.count_pos.mpr hi
  rw [count_posWitnessMultiset] at hpos
  exact Multiset.count_pos.mp (by omega)

private theorem parityCone_zero_of_nonneg {c : ℤ} {M : Multiset ℤ}
    (hc : 0 ≤ c) (hM : ParityCone c M) : ParityCone 0 M := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hc
  clear hc
  revert hM
  induction k with
  | zero => exact id
  | succ k ih =>
    intro hM
    exact ih (parityCone_succ_subset (by simpa [Nat.cast_add] using hM))

/-- Reflection multiplicity inequality for `ParityCone c` with `0 ≤ c`:
`M.count (-i - 2) ≤ M.count i` for every `i : ℕ`. -/
theorem count_neg_sub_two_le_of_parityCone {c : ℤ} {M : Multiset ℤ}
    (hc : 0 ≤ c) (hM : ParityCone c M) (i : ℕ) :
    M.count (-(i : ℤ) - 2) ≤ M.count (i : ℤ) := by
  have h0 := (parityCone_def 0 M).mp (parityCone_zero_of_nonneg hc hM) i
  rw [zero_sub, zero_add] at h0
  exact h0.1.trans h0.2

private theorem sum_range_count_singleton_chebyshevS {a : ℤ} {B : ℕ} (hB : a.natAbs + 2 ≤ B) :
    ∑ n ∈ Finset.range B,
        ((({a} : Multiset ℤ).count (n : ℤ) : ℤ) -
          (({a} : Multiset ℤ).count (-(n : ℤ) - 2) : ℤ)) •
          Polynomial.Chebyshev.S ℤ n =
      Polynomial.Chebyshev.S ℤ a := by
  simp_rw [sub_smul, Finset.sum_sub_distrib, Multiset.count_singleton]
  rcases lt_trichotomy a (-1) with ha | rfl | ha
  · have h1 :
        ∑ n ∈ Finset.range B,
            ((if (n : ℤ) = a then (1 : ℕ) else 0 : ℕ) : ℤ) • Polynomial.Chebyshev.S ℤ n = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        have hne : (n : ℤ) ≠ a := by omega
        simp [hne]
    have h2 :
        ∑ n ∈ Finset.range B,
            ((if -(n : ℤ) - 2 = a then (1 : ℕ) else 0 : ℕ) : ℤ) •
              Polynomial.Chebyshev.S ℤ n =
          Polynomial.Chebyshev.S ℤ ((-a - 2).toNat : ℤ) := by
      have hkB : (-a - 2).toNat ∈ Finset.range B := Finset.mem_range.mpr (by omega)
      have hkeq : -((-a - 2).toNat : ℤ) - 2 = a := by omega
      refine (Finset.sum_eq_single (-a - 2).toNat (fun n _ hn ↦ ?_) (fun hk ↦ absurd hkB hk)).trans
        ?_
      · have hne : -(n : ℤ) - 2 ≠ a := by omega
        simp [hne]
      · simp only [hkeq, ↓reduceIte, Nat.cast_one, one_smul]
    rw [h1, h2, zero_sub]
    conv_rhs =>
      rw [show a = -((-a - 2).toNat : ℤ) - 2 by omega, Polynomial.Chebyshev.S_neg_sub_two]
  · simp [show ∀ n : ℕ, (n : ℤ) ≠ -1 from fun n ↦ by omega,
      show ∀ n : ℕ, -(n : ℤ) - 2 ≠ -1 from fun n ↦ by omega]
  · have ha0 : 0 ≤ a := by omega
    have h1 :
        ∑ n ∈ Finset.range B,
            ((if (n : ℤ) = a then (1 : ℕ) else 0 : ℕ) : ℤ) • Polynomial.Chebyshev.S ℤ n =
          Polynomial.Chebyshev.S ℤ (a.toNat : ℤ) := by
      have hkB : a.toNat ∈ Finset.range B := Finset.mem_range.mpr (by omega)
      have hkeq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
      refine (Finset.sum_eq_single a.toNat (fun n _ hn ↦ ?_) (fun hk ↦ absurd hkB hk)).trans ?_
      · have hne : (n : ℤ) ≠ a := by omega
        simp [hne]
      · simp only [hkeq, ↓reduceIte, Nat.cast_one, one_smul]
    have h2 :
        ∑ n ∈ Finset.range B,
            ((if -(n : ℤ) - 2 = a then (1 : ℕ) else 0 : ℕ) : ℤ) •
              Polynomial.Chebyshev.S ℤ n = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        have hne : -(n : ℤ) - 2 ≠ a := by omega
        simp [hne]
    rw [h1, h2, sub_zero, Int.toNat_of_nonneg ha0]

private theorem hMultiset_eq_sum_range (M : Multiset ℤ) {B : ℕ}
    (hB : ∀ a ∈ M, a.natAbs + 2 ≤ B) :
    hMultiset M =
      ∑ n ∈ Finset.range B,
        ((M.count (n : ℤ) : ℤ) - (M.count (-(n : ℤ) - 2) : ℤ)) •
          Polynomial.Chebyshev.S ℤ n := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have haB : a.natAbs + 2 ≤ B := hB a (Multiset.mem_cons_self a M)
    have hMB : ∀ x ∈ M, x.natAbs + 2 ≤ B := fun x hx ↦ hB x (Multiset.mem_cons_of_mem hx)
    rw [← Multiset.singleton_add, hMultiset_add, hMultiset_singleton, ih hMB,
      ← sum_range_count_singleton_chebyshevS haB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← add_smul, Multiset.count_add, Multiset.count_add]
    push_cast
    congr 1
    ring

/-- Under `0 ≤ c` and `ParityCone c M`, `proj ℤ (tiMultiset M)` equals the Chebyshev sum
over the constructive nonnegative witness multiset `posWitnessMultiset M`. -/
theorem proj_tiMultiset_eq_posWitnessMultiset {c : ℤ} {M : Multiset ℤ}
    (hc : 0 ≤ c) (hM : ParityCone c M) :
    proj ℤ (tiMultiset M) =
      ((posWitnessMultiset M).map fun i : ℕ ↦ Polynomial.Chebyshev.S ℤ i).sum := by
  let B : ℕ := (M.map fun a : ℤ ↦ a.natAbs + 2).sum
  have hB : ∀ a ∈ M, a.natAbs + 2 ≤ B := fun a ha ↦ by
    have hmem : a.natAbs + 2 ∈ M.map fun x : ℤ ↦ x.natAbs + 2 :=
      Multiset.mem_map.mpr ⟨a, ha, rfl⟩
    dsimp only [B]
    rw [← Multiset.cons_erase hmem, Multiset.sum_cons]
    exact Nat.le_add_right _ _
  rw [proj_tiMultiset, hMultiset_eq_sum_range M hB, Finset.sum_multiset_map_count]
  have hsub : (posWitnessMultiset M).toFinset ⊆ Finset.range B := fun n hn ↦ by
    have hmem := mem_posWitnessMultiset_imp_mem (Multiset.mem_toFinset.mp hn)
    have hle := hB (n : ℤ) hmem
    exact Finset.mem_range.mpr (by omega)
  symm
  rw [Finset.sum_subset hsub (fun n _ hnot ↦ by
    have h0 : (posWitnessMultiset M).count n = 0 :=
      Multiset.count_eq_zero_of_notMem (fun hm ↦ hnot (Multiset.mem_toFinset.mpr hm))
    simp [h0])]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← natCast_zsmul, count_posWitnessMultiset,
    Int.ofNat_sub (count_neg_sub_two_le_of_parityCone hc hM n)]

/-- Positivity of `proj ℤ (tiMultiset M)`: if `0 ≤ c` and `ParityCone c M`, then
`proj ℤ (tiMultiset M)` lies in `IsCHPos`. -/
theorem proj_tiMultiset_mem_chPos {c : ℤ} {M : Multiset ℤ}
    (hc : 0 ≤ c) (hM : ParityCone c M) : IsCHPos (proj ℤ (tiMultiset M)) :=
  (isCHPos_iff_exists_multisetNat (proj ℤ (tiMultiset M))).mpr
    ⟨posWitnessMultiset M, proj_tiMultiset_eq_posWitnessMultiset hc hM⟩

/-- Positivity of `proj ℤ g`: if `0 ≤ c` and `IsTildeCHCone c g`, then `proj ℤ g` lies in
`IsCHPos`. -/
theorem IsTildeCHCone.proj_mem_chPos {c : ℤ} {g : ChebyshevShift ℤ}
    (hc : 0 ≤ c) (hg : IsTildeCHCone c g) : IsCHPos (proj ℤ g) := by
  rcases (isTildeCHCone_def c g).mp hg with ⟨M, hM, rfl⟩
  exact proj_tiMultiset_mem_chPos hc hM

/-- Constructive multiset lift operator representing `proj ℤ (tiMultiset M) • tiMultiset N`
as an explicit integer multiset. -/
@[expose] def liftConeMul (M N : Multiset ℤ) : Multiset ℤ :=
  ((posWitnessMultiset M).map fun i : ℕ ↦
    minkowskiAdd (stepTwoInterval (-i) i) N).sum

/-- Definitional unfolding of `liftConeMul`. -/
theorem liftConeMul_def (M N : Multiset ℤ) :
    liftConeMul M N =
      ((posWitnessMultiset M).map fun i : ℕ ↦
        minkowskiAdd (stepTwoInterval (-i) i) N).sum :=
  rfl

@[simp, grind =] theorem liftConeMul_zero_left (N : Multiset ℤ) : liftConeMul 0 N = 0 := by
  simp [liftConeMul_def]

@[simp, grind =] theorem liftConeMul_zero_right (M : Multiset ℤ) : liftConeMul M 0 = 0 := by
  simp [liftConeMul_def]

/-- Action of `proj ℤ (tiMultiset M)` on `tiMultiset N` lifts constructively to
`tiMultiset (liftConeMul M N)` whenever `0 ≤ c₁` and `ParityCone c₁ M`. -/
theorem proj_tiMultiset_smul_tiMultiset {c₁ : ℤ} {M N : Multiset ℤ}
    (hc₁ : 0 ≤ c₁) (hM : ParityCone c₁ M) :
    proj ℤ (tiMultiset M) • tiMultiset N = tiMultiset (liftConeMul M N) := by
  rw [proj_tiMultiset_eq_posWitnessMultiset hc₁ hM, liftConeMul_def]
  induction posWitnessMultiset M using Multiset.induction_on with
  | empty => simp
  | cons i P ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_smul, chebyshevS_smul_eq_ti_mul,
      ti_nat_mul_tiMultiset, ih, Multiset.map_cons, Multiset.sum_cons, tiMultiset_add]

end PositivityAndLift

end ChebyshevShift

/-- The constructive lift `ChebyshevShift.liftConeMul M N` preserves the parity cone
`ParityCone c` of the right factor `N`. -/
theorem ParityCone.liftConeMul {c : ℤ} {N : Multiset ℤ}
    (hN : ParityCone c N) (M : Multiset ℤ) :
    ParityCone c (ChebyshevShift.liftConeMul M N) := by
  rw [ChebyshevShift.liftConeMul_def]
  refine parityCone_sum fun J hJ ↦ ?_
  rcases Multiset.mem_map.mp hJ with ⟨i, _, rfl⟩
  exact ChebyshevShift.ti_nat_mul_tiMultiset_mem_parityCone hN i

namespace ChebyshevShift

section LiftBounds

private theorem mem_multiset_sum_map_iff {α β : Type*} (P : Multiset α) (f : α → Multiset β)
    (x : β) : x ∈ (P.map f).sum ↔ ∃ a ∈ P, x ∈ f a := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.mem_add, Multiset.mem_cons, ih]
    constructor
    · rintro (hx | ⟨b, hb, hx⟩)
      · exact ⟨a, Or.inl rfl, hx⟩
      · exact ⟨b, Or.inr hb, hx⟩
    · rintro ⟨b, rfl | hb, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨b, hb, hx⟩

/-- Upper bound on elements of `liftConeMul M N` from upper bounds on `M` and `N`. -/
theorem forall_le_liftConeMul {d₁ d₂ : ℤ} {M N : Multiset ℤ}
    (hMd : ∀ x ∈ M, x ≤ d₁) (hNd : ∀ y ∈ N, y ≤ d₂) :
    ∀ z ∈ liftConeMul M N, z ≤ d₁ + d₂ := by
  intro z hz
  rw [liftConeMul_def, mem_multiset_sum_map_iff] at hz
  rcases hz with ⟨i, hi, hzJ⟩
  rcases mem_minkowskiAdd.mp hzJ with ⟨a, ha, b, hb, rfl⟩
  have ha_le : a ≤ (i : ℤ) := (mem_stepTwoInterval.mp ha).2.1
  have hi_le : (i : ℤ) ≤ d₁ := hMd (i : ℤ) (mem_posWitnessMultiset_imp_mem hi)
  have hb_le : b ≤ d₂ := hNd b hb
  omega

private theorem natDegree_chebyshevS_natCast_le (n : ℕ) :
    (Polynomial.Chebyshev.S ℤ n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    push_cast
    rw [Polynomial.Chebyshev.S_add_two]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add Polynomial.natDegree_X_le ih1).trans (by omega)))
      (ih0.trans (by omega)))

/-- Degree bound on `proj ℤ (tiMultiset M)` when `0 ≤ c`, `ParityCone c M`, and all
elements of `M` are at most `d`. -/
theorem natDegree_proj_tiMultiset_le {c : ℤ} {d : ℕ} {M : Multiset ℤ}
    (hc : 0 ≤ c) (hM : ParityCone c M) (hMd : ∀ x ∈ M, x ≤ (d : ℤ)) :
    (proj ℤ (tiMultiset M)).natDegree ≤ d := by
  rw [proj_tiMultiset_eq_posWitnessMultiset hc hM]
  have hbound : ∀ i ∈ posWitnessMultiset M, i ≤ d := fun i hi ↦ by
    have hle := hMd (i : ℤ) (mem_posWitnessMultiset_imp_mem hi)
    omega
  suffices h : ∀ P : Multiset ℕ, (∀ i ∈ P, i ≤ d) →
      ((P.map fun i : ℕ ↦ Polynomial.Chebyshev.S ℤ i).sum).natDegree ≤ d from
    h (posWitnessMultiset M) hbound
  intro P hP
  induction P using Multiset.induction_on with
  | empty => simp
  | cons i P ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_chebyshevS_natCast_le i).trans
        (hP i (Multiset.mem_cons_self i P))
    · exact ih fun j hj ↦ hP j (Multiset.mem_cons_of_mem hj)

/-- Left multiplication by an element of `IsTildeCHCone c₁` (`0 ≤ c₁`) preserves `IsTildeCHCone c₂`.
-/
theorem IsTildeCHCone.mul {c₁ c₂ : ℤ} {g₁ g₂ : ChebyshevShift ℤ}
    (hc₁ : 0 ≤ c₁) (h₁ : IsTildeCHCone c₁ g₁) (h₂ : IsTildeCHCone c₂ g₂) :
    IsTildeCHCone c₂ (g₁ * g₂) := by
  rcases (isTildeCHCone_def c₁ g₁).mp h₁ with ⟨M₁, hM₁, rfl⟩
  rcases (isTildeCHCone_def c₂ g₂).mp h₂ with ⟨M₂, hM₂, rfl⟩
  refine ⟨liftConeMul M₁ M₂, hM₂.liftConeMul M₁, ?_⟩
  rw [mul_eq_proj_smul, proj_tiMultiset_smul_tiMultiset hc₁ hM₁]

end LiftBounds

end ChebyshevShift

end

end Papers.arxiv_2603_10728
