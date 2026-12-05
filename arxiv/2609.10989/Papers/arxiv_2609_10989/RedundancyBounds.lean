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

public import Papers.arxiv_2609_10989.Preliminaries

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Redundancy Bounds and Joint Pair-Distance Matrices for FCSPC-DP

This module formalizes Section 3 (`\label{sec:fcspc-dp}`) and the associated Section 2 metric
definitions (`\label{def:FCC-DP}`, `\label{def: opt_r_H}`) of Anamika Singh and Abhay Kumar Singh,
*"Data Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection
Profiles"* (`arXiv:2609.10989v1`):

1. **Minimum distances of systematic encodings**: `codeMinPairDist` ($d_p(C_f)$),
   `codeMinHammingDist` ($d_H(C_f)$), `funcMinPairDist` ($d_p^f(C_f)$), and
   `funcMinHammingDist` ($d_H^f(C_f)$), together with `codeMinPairDist_le_funcMinPairDist`
   ($d_p(C_f) \le d_p^f(C_f)$ for non-constant `f`).
2. **Hamming vs. symbol-pair minimum distance**: Cassuto–Blaum pointwise and code-level bounds
   (`hammingDist_add_one_le_bSymbolDist`, `bSymbolDist_le_two_mul_hammingDist`,
   `bSymbolDist_eq_of_hammingDist_eq`, `code_cassuto_blaum_bounds`) and their extension to
   function minimum distances (`funcMinHammingDist_add_one_le_funcMinPairDist`,
   `funcMinPairDist_le_two_mul_funcMinHammingDist`).
3. **FCSPC-DP, FCC-DP, and optimal redundancies**: `IsFCCDP`, `IsFCSPCDP`,
   `optRedundancyHamming` ($r_H^f(k, d_d, d_f)$), `optRedundancyPair` ($r_p^f(k, d_d, d_f)$),
   `optRedundancyPairPlain` ($r_p^f(k, d_f)$), non-vacuity attainment over arbitrary fields,
   monotonicity `optRedundancyPairPlain_le_optRedundancyPair`, and the binary OR example.
4. **Metric transfer bounds and sharpness**: `IsFCCDP.toIsFCSPCDP_succ`, the repaired
   redundancy transfer bound `optRedundancyPair_succ_le_optRedundancyHamming` (under
   `d_f < k + optRedundancyHamming F f d_d d_f`), a compiling binary counterexample showing the
   strict necessity of that length hypothesis, the converse ceiling transfer
   `optRedundancyHamming_ceil_le_optRedundancyPair`, and the least-frequent-bit example.
5. **Joint pair-distance matrices (J-PDM)**: `jpdm1`, `jpdm2`, the sandwich theorem
   `optRedundancyPair_sandwich_jpdm` ($N_p(\boldsymbol{D}_f^{(1)}) \le r_p^f(k, d_d, d_f) \le
   N_p(\boldsymbol{D}_f^{(2)})$), and the explicit lower bound `sub_three_le_optRedundancyPair`
   ($r_p^f(k, d_d, d_f) \ge d_f - 3$).

## Main declarations

* `Papers.«arxiv-2609.10989».codeMinPairDist`, `Papers.«arxiv-2609.10989».codeMinHammingDist`,
  `Papers.«arxiv-2609.10989».funcMinPairDist`, `Papers.«arxiv-2609.10989».funcMinHammingDist`,
  `Papers.«arxiv-2609.10989».codeMinPairDist_le_funcMinPairDist`.
* `Papers.«arxiv-2609.10989».code_cassuto_blaum_bounds`,
  `Papers.«arxiv-2609.10989».funcMinHammingDist_add_one_le_funcMinPairDist`,
  `Papers.«arxiv-2609.10989».funcMinPairDist_le_two_mul_funcMinHammingDist`.
* `Papers.«arxiv-2609.10989».IsFCCDP`, `Papers.«arxiv-2609.10989».IsFCSPCDP`,
  `Papers.«arxiv-2609.10989».optRedundancyHamming`, `Papers.«arxiv-2609.10989».optRedundancyPair`,
  `Papers.«arxiv-2609.10989».optRedundancyPairPlain`,
  `Papers.«arxiv-2609.10989».optRedundancyPairPlain_le_optRedundancyPair`.
* `Papers.«arxiv-2609.10989».IsFCCDP.toIsFCSPCDP_succ`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_succ_le_optRedundancyHamming`,
  `Papers.«arxiv-2609.10989».counterexample_prop_hamming_symbol_red_up`,
  `Papers.«arxiv-2609.10989».IsFCSPCDP.toIsFCCDP_ceil`,
  `Papers.«arxiv-2609.10989».optRedundancyHamming_ceil_le_optRedundancyPair`.
* `Papers.«arxiv-2609.10989».jpdm1`, `Papers.«arxiv-2609.10989».jpdm2`,
  `Papers.«arxiv-2609.10989».minLengthPairMatrix_jpdm1_le_optRedundancyPair`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_le_minLengthPairMatrix_jpdm2`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_sandwich_jpdm`,
  `Papers.«arxiv-2609.10989».sub_three_le_optRedundancyPair`.

## Source correspondence

* `\label{def:FCC-DP}`, `\label{def: opt_r_H}`: `IsFCCDP`, `optRedundancyHamming`.
* `\label{def:min-dist-data}`, `\label{def:min-dist-function}`: `codeMinPairDist`,
  `codeMinHammingDist`, `funcMinPairDist`, `funcMinHammingDist`.
* `\label{rem:dd-leq-df}`: `codeMinPairDist_le_funcMinPairDist`.
* `\label{lem:hamming-pair-distance}`, `\label{prop:pair-hamming-func-dist-reln}`:
  `hammingDist_add_one_le_bSymbolDist`, `bSymbolDist_le_two_mul_hammingDist`,
  `bSymbolDist_eq_of_hammingDist_eq`, `code_cassuto_blaum_bounds`,
  `funcMinHammingDist_add_one_le_funcMinPairDist`,
  `funcMinPairDist_le_two_mul_funcMinHammingDist`.
* `\label{def:FCSPC-DP}`, `\label{def: opt_r}`, `\label{rem:r_f-r_d_f}`:
  `IsFCSPCDP`, `optRedundancyPair`, `optRedundancyPairPlain`,
  `optRedundancyPairPlain_le_optRedundancyPair`.
* `\label{ex:or-function}`: `binaryOr`, `orEnc1`, `orEnc2`.
* `\label{prop:hamming_symbol_red_up}`: `IsFCCDP.toIsFCSPCDP_succ`,
  `optRedundancyPair_succ_le_optRedundancyHamming`,
  `counterexample_prop_hamming_symbol_red_up`.
* `\label{lem: hamming_symbol_red_low}`: `IsFCSPCDP.toIsFCCDP_ceil`,
  `optRedundancyHamming_ceil_le_optRedundancyPair`, `leastFreqBit`, `leastFreqBitEnc`.
* `\label{def:J-PDM}`: `jpdm1`, `jpdm2`.
* `\label{thm:jpdm-sandwich}`: `minLengthPairMatrix_jpdm1_le_optRedundancyPair`,
  `optRedundancyPair_le_minLengthPairMatrix_jpdm2`, `optRedundancyPair_sandwich_jpdm`,
  `sub_three_le_optRedundancyPair`.

## Formalization Notes

* `prop:hamming_symbol_red_up` (`arXiv:2609.10989v1`): Sentence 2 states
  `r_p^f(k, d_d + 1, d_f + 1) ≤ r_H^f(k, d_d, d_f)` unconditionally without assuming
  `d_f < k + r_H^f(k, d_d, d_f)`. At `q = 2, k = 1, f = id, d_d = 2, d_f = 2`, we have
  `r_H^f(1, 2, 2) = 1` (with optimal length `k + r = 2 = d_f`) while `r_p^f(1, 3, 3) = 2 > 1`
  (`counterexample_prop_hamming_symbol_red_up`). Adding `d_f < k + optRedundancyHamming F f d_d d_f`
  restores the inequality (`optRedundancyPair_succ_le_optRedundancyHamming`).
-/

@[expose] public section

namespace Papers.arxiv_2609_10989

open TauCeti Finset

/-! ### 1. Minimum Distances of Systematic Encodings -/

section MinimumDistances

/-- Minimum symbol-pair distance `d_p(C_f)` of an encoding `enc : (Fin k → F) → (Fin (k + r) → F)`.
-/
noncomputable def codeMinPairDist {k r : ℕ} {F : Type*} [DecidableEq F]
    (enc : (Fin k → F) → (Fin (k + r) → F)) : ℕ :=
  sInf {d : ℕ | ∃ x₁ x₂ : Fin k → F, x₁ ≠ x₂ ∧ bSymbolDist 2 (enc x₁) (enc x₂) = d}

/-- Definitional expansion of `codeMinPairDist`. -/
theorem codeMinPairDist_def {k r : ℕ} {F : Type*} [DecidableEq F]
    (enc : (Fin k → F) → (Fin (k + r) → F)) :
    codeMinPairDist enc =
      sInf {d : ℕ | ∃ x₁ x₂ : Fin k → F, x₁ ≠ x₂ ∧ bSymbolDist 2 (enc x₁) (enc x₂) = d} := rfl

/-- For any injective (in particular systematic) encoding, `codeMinPairDist enc` agrees with
`bSymbolMinDist 2 (Set.range enc)`. -/
theorem codeMinPairDist_eq_bSymbolMinDist {k r : ℕ} {F : Type*} [DecidableEq F]
    {enc : (Fin k → F) → (Fin (k + r) → F)} (henc : Function.Injective enc) :
    codeMinPairDist enc = bSymbolMinDist 2 (Set.range enc) := by
  rw [codeMinPairDist_def, bSymbolMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨x₁, x₂, hne, rfl⟩
    exact ⟨enc x₁, ⟨x₁, rfl⟩, enc x₂, ⟨x₂, rfl⟩, henc.ne hne, rfl⟩
  · rintro ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, hne, rfl⟩
    exact ⟨x₁, x₂, fun h ↦ hne (congrArg enc h), rfl⟩

/-- Minimum Hamming distance `d_H(C_f)` of an encoding `enc : (Fin k → F) → (Fin (k + r) → F)`. -/
noncomputable def codeMinHammingDist {k r : ℕ} {F : Type*} [DecidableEq F]
    (enc : (Fin k → F) → (Fin (k + r) → F)) : ℕ :=
  sInf {d : ℕ | ∃ x₁ x₂ : Fin k → F, x₁ ≠ x₂ ∧ hammingDist (enc x₁) (enc x₂) = d}

/-- Definitional expansion of `codeMinHammingDist`. -/
theorem codeMinHammingDist_def {k r : ℕ} {F : Type*} [DecidableEq F]
    (enc : (Fin k → F) → (Fin (k + r) → F)) :
    codeMinHammingDist enc =
      sInf {d : ℕ | ∃ x₁ x₂ : Fin k → F, x₁ ≠ x₂ ∧ hammingDist (enc x₁) (enc x₂) = d} := rfl

/-- Function minimum symbol-pair distance `d_p^f(C_f)` of an encoding `enc` with respect to `f`.
-/
noncomputable def funcMinPairDist {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (enc : (Fin k → F) → (Fin (k + r) → F)) : ℕ :=
  sInf {d : ℕ | ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂ ∧ bSymbolDist 2 (enc x₁) (enc x₂) = d}

/-- Definitional expansion of `funcMinPairDist`. -/
theorem funcMinPairDist_def {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (enc : (Fin k → F) → (Fin (k + r) → F)) :
    funcMinPairDist f enc =
      sInf {d : ℕ | ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂ ∧ bSymbolDist 2 (enc x₁) (enc x₂) = d} := rfl

/-- Function minimum Hamming distance `d_H^f(C_f)` of an encoding `enc` with respect to `f`. -/
noncomputable def funcMinHammingDist {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (enc : (Fin k → F) → (Fin (k + r) → F)) : ℕ :=
  sInf {d : ℕ | ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂ ∧ hammingDist (enc x₁) (enc x₂) = d}

/-- Definitional expansion of `funcMinHammingDist`. -/
theorem funcMinHammingDist_def {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (enc : (Fin k → F) → (Fin (k + r) → F)) :
    funcMinHammingDist f enc =
      sInf {d : ℕ | ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂ ∧ hammingDist (enc x₁) (enc x₂) = d} := rfl

/-- Upper bound on `codeMinPairDist` from any distinct pair of messages. -/
theorem codeMinPairDist_le {k r : ℕ} {F : Type*} [DecidableEq F]
    (enc : (Fin k → F) → (Fin (k + r) → F)) {x₁ x₂ : Fin k → F} (hne : x₁ ≠ x₂) :
    codeMinPairDist enc ≤ bSymbolDist 2 (enc x₁) (enc x₂) :=
  Nat.sInf_le ⟨x₁, x₂, hne, rfl⟩

/-- Upper bound on `funcMinPairDist` from any pair of messages with distinct function values. -/
theorem funcMinPairDist_le {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (enc : (Fin k → F) → (Fin (k + r) → F))
    {x₁ x₂ : Fin k → F} (hne : f x₁ ≠ f x₂) :
    funcMinPairDist f enc ≤ bSymbolDist 2 (enc x₁) (enc x₂) :=
  Nat.sInf_le ⟨x₁, x₂, hne, rfl⟩

/-- Upper bound on `funcMinHammingDist` from any pair of messages with distinct function values. -/
theorem funcMinHammingDist_le {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (enc : (Fin k → F) → (Fin (k + r) → F))
    {x₁ x₂ : Fin k → F} (hne : f x₁ ≠ f x₂) :
    funcMinHammingDist f enc ≤ hammingDist (enc x₁) (enc x₂) :=
  Nat.sInf_le ⟨x₁, x₂, hne, rfl⟩

/-- Attainment of `funcMinPairDist` whenever `f` is non-constant. -/
theorem exists_eq_funcMinPairDist {k r : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} (hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂)
    (enc : (Fin k → F) → (Fin (k + r) → F)) :
    ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂ ∧ bSymbolDist 2 (enc x₁) (enc x₂) = funcMinPairDist f enc :=
  let ⟨x₁, x₂, h⟩ := hnc
  Nat.sInf_mem (s := {d | ∃ u v, f u ≠ f v ∧ bSymbolDist 2 (enc u) (enc v) = d})
    ⟨_, x₁, x₂, h, rfl⟩

/-- Attainment of `funcMinHammingDist` whenever `f` is non-constant. -/
theorem exists_eq_funcMinHammingDist {k r : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} (hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂)
    (enc : (Fin k → F) → (Fin (k + r) → F)) :
    ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂ ∧ hammingDist (enc x₁) (enc x₂) = funcMinHammingDist f enc :=
  let ⟨x₁, x₂, h⟩ := hnc
  Nat.sInf_mem (s := {d | ∃ u v, f u ≠ f v ∧ hammingDist (enc u) (enc v) = d})
    ⟨_, x₁, x₂, h, rfl⟩

/-- For any non-constant function `f` and any encoding `enc`, `codeMinPairDist enc ≤
funcMinPairDist f enc`. -/
theorem codeMinPairDist_le_funcMinPairDist {k r : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} (hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂)
    (enc : (Fin k → F) → (Fin (k + r) → F)) :
    codeMinPairDist enc ≤ funcMinPairDist f enc := by
  obtain ⟨x₁, x₂, hf⟩ := hnc
  refine le_csInf ⟨_, x₁, x₂, hf, rfl⟩ ?_
  rintro d ⟨u, v, huv, rfl⟩
  exact Nat.sInf_le ⟨u, v, fun h ↦ huv (congrArg f h), rfl⟩

end MinimumDistances

/-! ### 2. Cassuto–Blaum Bounds and Function Minimum Distance Relations -/

section CassutoBlaumAndFuncDist

/-- Pointwise Cassuto–Blaum lower bound: if `0 < hammingDist x y < n`, then
`1 + hammingDist x y ≤ bSymbolDist 2 x y`. -/
theorem hammingDist_add_one_le_bSymbolDist {n : ℕ} {α : Type*} [DecidableEq α]
    {x y : Fin n → α} (hpos : 0 < hammingDist x y) (hlt : hammingDist x y < n) :
    1 + hammingDist x y ≤ bSymbolDist 2 x y := by
  have hr : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlt
  have : NeZero n := ⟨Nat.ne_of_gt hr⟩
  let z : Fin n → ZMod 2 := fun t ↦ if x t = y t then 0 else 1
  have heq : bSymbolDist 2 x y = bSymbolWeight 2 z := by
    rw [bSymbolDist_def, bSymbolWeight_def, hammingDist, hammingNorm]
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    refine not_congr ⟨fun h ↦ funext fun s ↦ ?_, fun h ↦ funext fun s ↦ ?_⟩
    · have hs := congrFun h s
      rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at hs
      rw [bSymbolRead_apply_val]
      simp [z, hs]
    · have hs := congrFun h s
      rw [bSymbolRead_apply_val] at hs
      have hs' : x ⟨(t.1 + s.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ =
          y ⟨(t.1 + s.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
        by_contra hne
        simp [z, hne] at hs
      rw [bSymbolRead_apply_val, bSymbolRead_apply_val, hs']
  have hnorm : hammingNorm z = hammingDist x y := by
    rw [hammingNorm, hammingDist]; congr 1; ext t; simp [z]
  have hcb := hammingNorm_add_sub_one_le_bSymbolWeight (b := 2) (n := n)
    (by omega) (by omega) (y := z) (by omega) (by omega)
  omega

/-- Pointwise Cassuto–Blaum upper bound: `bSymbolDist 2 x y ≤ 2 * hammingDist x y`. -/
theorem bSymbolDist_le_two_mul_hammingDist {n : ℕ} {α : Type*} [DecidableEq α]
    (x y : Fin n → α) :
    bSymbolDist 2 x y ≤ 2 * hammingDist x y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bSymbolDist_def, hammingDist]
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    let z : Fin n → ZMod 2 := fun t ↦ if x t = y t then 0 else 1
    have heq : bSymbolDist 2 x y = bSymbolWeight 2 z := by
      rw [bSymbolDist_def, bSymbolWeight_def, hammingDist, hammingNorm]
      congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      refine not_congr ⟨fun h ↦ funext fun s ↦ ?_, fun h ↦ funext fun s ↦ ?_⟩
      · have hs := congrFun h s
        rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at hs
        rw [bSymbolRead_apply_val]
        simp [z, hs]
      · have hs := congrFun h s
        rw [bSymbolRead_apply_val] at hs
        have hs' : x ⟨(t.1 + s.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ =
            y ⟨(t.1 + s.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
          by_contra hne
          simp [z, hne] at hs
        rw [bSymbolRead_apply_val, bSymbolRead_apply_val, hs']
    have hnorm : hammingNorm z = hammingDist x y := by
      rw [hammingNorm, hammingDist]; congr 1; ext t; simp [z]
    have hmul := bSymbolWeight_le_mul_hammingNorm (b := 2) (n := n) z
    omega

/-- Pointwise Hamming dominance: `hammingDist x y ≤ bSymbolDist 2 x y` for all words. -/
theorem hammingDist_le_bSymbolDist {n : ℕ} {α : Type*} [DecidableEq α]
    (x y : Fin n → α) :
    hammingDist x y ≤ bSymbolDist 2 x y := by
  rw [bSymbolDist_def, hammingDist, hammingDist]
  refine Finset.card_le_card fun t ht ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at ht ⊢
  intro heq
  exact ht (by simpa using congrFun heq 0)

/-- Boundary equality: if `hammingDist x y = n`, then `bSymbolDist 2 x y = n`. -/
theorem bSymbolDist_eq_of_hammingDist_eq {n : ℕ} {α : Type*} [DecidableEq α]
    {x y : Fin n → α} (heq : hammingDist x y = n) :
    bSymbolDist 2 x y = n := by
  have h1 := hammingDist_le_bSymbolDist x y
  have h2 := bSymbolDist_le 2 x y
  omega

/-- Code-level Cassuto–Blaum distance bounds (`lem:hamming-pair-distance`): for any code
`C : Set (Fin n → α)` with `0 < Set.hammingMinDist C` and `Set.hammingMinDist C < n`,
`1 + Set.hammingMinDist C ≤ bSymbolMinDist 2 C` and
`bSymbolMinDist 2 C ≤ 2 * Set.hammingMinDist C`. -/
theorem code_cassuto_blaum_bounds {n : ℕ} {α : Type*} [DecidableEq α]
    {C : Set (Fin n → α)} (hpos : 0 < Set.hammingMinDist C) (hlt : Set.hammingMinDist C < n) :
    1 + Set.hammingMinDist C ≤ bSymbolMinDist 2 C ∧
      bSymbolMinDist 2 C ≤ 2 * Set.hammingMinDist C := by
  rw [← bSymbolMinDist_one_eq_hammingMinDist] at hpos hlt ⊢
  have hnt : C.Nontrivial := (bSymbolMinDist_pos_iff le_rfl).mp hpos
  constructor
  · obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_bSymbolDist_eq_bSymbolMinDist (b := 2) hnt
    rw [← heq]
    have hH_le : bSymbolMinDist 1 C ≤ hammingDist x y := by
      rw [← bSymbolDist_one]
      exact bSymbolMinDist_le hx hy hxy
    have hH_pos : 0 < hammingDist x y := lt_of_lt_of_le hpos hH_le
    rcases eq_or_lt_of_le (hammingDist_le_card_fintype (x := x) (y := y)) with hfull | hlt'
    · simp only [Fintype.card_fin] at hfull
      rw [bSymbolDist_eq_of_hammingDist_eq hfull]
      omega
    · simp only [Fintype.card_fin] at hlt'
      have hcb := hammingDist_add_one_le_bSymbolDist hH_pos hlt'
      omega
  · obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_bSymbolDist_eq_bSymbolMinDist (b := 1) hnt
    rw [bSymbolDist_one] at heq
    rw [← heq]
    exact (bSymbolMinDist_le (b := 2) hx hy hxy).trans (bSymbolDist_le_two_mul_hammingDist x y)

/-- Lower bound relating function minimum Hamming and symbol-pair distances
(`prop:pair-hamming-func-dist-reln`): if `f` is non-constant, `enc` is systematic, and
`funcMinHammingDist f enc < k + r`, then
`1 + funcMinHammingDist f enc ≤ funcMinPairDist f enc`. -/
theorem funcMinHammingDist_add_one_le_funcMinPairDist {k r : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} (hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂)
    {enc : (Fin k → F) → (Fin (k + r) → F)} (henc : IsSystematicEncoding enc)
    (hlt : funcMinHammingDist f enc < k + r) :
    1 + funcMinHammingDist f enc ≤ funcMinPairDist f enc := by
  obtain ⟨x, y, hxy, hpair⟩ := exists_eq_funcMinPairDist hnc enc
  rw [← hpair]
  have hxy_dom : x ≠ y := fun h ↦ hxy (congrArg f h)
  have henc_ne : enc x ≠ enc y := henc.injective.ne hxy_dom
  have hH_pos : 0 < hammingDist (enc x) (enc y) :=
    Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr henc_ne)
  have hH_le : funcMinHammingDist f enc ≤ hammingDist (enc x) (enc y) :=
    funcMinHammingDist_le f enc hxy
  rcases eq_or_lt_of_le (hammingDist_le_card_fintype (x := enc x) (y := enc y)) with heq | hlt'
  · simp only [Fintype.card_fin] at heq
    rw [bSymbolDist_eq_of_hammingDist_eq heq]
    omega
  · simp only [Fintype.card_fin] at hlt'
    have hcb := hammingDist_add_one_le_bSymbolDist hH_pos hlt'
    omega

/-- Upper bound relating function minimum symbol-pair and Hamming distances
(`prop:pair-hamming-func-dist-reln`): if `f` is non-constant, then for any encoding `enc`,
`funcMinPairDist f enc ≤ 2 * funcMinHammingDist f enc`. -/
theorem funcMinPairDist_le_two_mul_funcMinHammingDist {k r : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} (hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂)
    (enc : (Fin k → F) → (Fin (k + r) → F)) :
    funcMinPairDist f enc ≤ 2 * funcMinHammingDist f enc := by
  obtain ⟨x, y, hxy, hham⟩ := exists_eq_funcMinHammingDist hnc enc
  rw [← hham]
  exact (funcMinPairDist_le f enc hxy).trans (bSymbolDist_le_two_mul_hammingDist (enc x) (enc y))

end CassutoBlaumAndFuncDist

/-! ### 3. FCSPC-DP, FCC-DP, and Optimal Redundancies -/

section OptimalRedundancies

/-- Predicate that `enc : (Fin k → F) → (Fin (k + r) → F)` is an
`(f : d_d, d_f)_H`-function-correcting code with data protection (`def:FCC-DP`). -/
def IsFCCDP {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (d_d d_f : ℕ)
    (enc : (Fin k → F) → (Fin (k + r) → F)) : Prop :=
  IsSystematicEncoding enc ∧
    (∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ hammingDist (enc x₁) (enc x₂)) ∧
    (∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ hammingDist (enc x₁) (enc x₂))

/-- Definitional expansion of `IsFCCDP`. -/
theorem isFCCDP_def {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (d_d d_f : ℕ) (enc : (Fin k → F) → (Fin (k + r) → F)) :
    IsFCCDP f d_d d_f enc = (IsSystematicEncoding enc ∧
      (∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ hammingDist (enc x₁) (enc x₂)) ∧
      (∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ hammingDist (enc x₁) (enc x₂))) := rfl

/-- Equivalence characterization of `IsFCCDP`. -/
@[simp, grind =]
theorem isFCCDP_iff {k r : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} {d_d d_f : ℕ} {enc : (Fin k → F) → (Fin (k + r) → F)} :
    IsFCCDP f d_d d_f enc ↔ IsSystematicEncoding enc ∧
      (∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ hammingDist (enc x₁) (enc x₂)) ∧
      (∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ hammingDist (enc x₁) (enc x₂)) := Iff.rfl

/-- Predicate that `enc : (Fin k → F) → (Fin (k + r) → F)` is an
`(f : d_d, d_f)_p`-function-correcting symbol-pair code with data protection (`def:FCSPC-DP`). -/
def IsFCSPCDP {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (d_d d_f : ℕ)
    (enc : (Fin k → F) → (Fin (k + r) → F)) : Prop :=
  IsSystematicEncoding enc ∧
    (∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ bSymbolDist 2 (enc x₁) (enc x₂)) ∧
    (∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ bSymbolDist 2 (enc x₁) (enc x₂))

/-- Definitional expansion of `IsFCSPCDP`. -/
theorem isFCSPCDP_def {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (d_d d_f : ℕ) (enc : (Fin k → F) → (Fin (k + r) → F)) :
    IsFCSPCDP f d_d d_f enc = (IsSystematicEncoding enc ∧
      (∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ bSymbolDist 2 (enc x₁) (enc x₂)) ∧
      (∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ bSymbolDist 2 (enc x₁) (enc x₂))) := rfl

/-- Equivalence characterization of `IsFCSPCDP`. -/
@[simp, grind =]
theorem isFCSPCDP_iff {k r : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} {d_d d_f : ℕ} {enc : (Fin k → F) → (Fin (k + r) → F)} :
    IsFCSPCDP f d_d d_f enc ↔ IsSystematicEncoding enc ∧
      (∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ bSymbolDist 2 (enc x₁) (enc x₂)) ∧
      (∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ bSymbolDist 2 (enc x₁) (enc x₂)) := Iff.rfl

/-- Every `(f : d_d, d_f)_p`-FCSPC-DP is in particular an `(f : d_f)_p`-FCSPC. -/
theorem IsFCSPCDP.toIsFCSPC {k r : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} {d_d d_f : ℕ} {enc : (Fin k → F) → (Fin (k + r) → F)}
    (h : IsFCSPCDP f d_d d_f enc) :
    IsFCSPC f d_f enc :=
  ⟨h.1, h.2.2⟩

/-- Optimal redundancy `r_H^f(k, d_d, d_f)` of an `(f : d_d, d_f)_H`-FCC-DP (`def: opt_r_H`). -/
noncomputable def optRedundancyHamming (F : Type*) [DecidableEq F] {k : ℕ} {β : Type*}
    (f : (Fin k → F) → β) (d_d d_f : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ enc : (Fin k → F) → (Fin (k + r) → F), IsFCCDP f d_d d_f enc}

/-- Optimal redundancy `r_p^f(k, d_d, d_f)` of an `(f : d_d, d_f)_p`-FCSPC-DP (`def: opt_r`). -/
noncomputable def optRedundancyPair (F : Type*) [DecidableEq F] {k : ℕ} {β : Type*}
    (f : (Fin k → F) → β) (d_d d_f : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ enc : (Fin k → F) → (Fin (k + r) → F), IsFCSPCDP f d_d d_f enc}

/-- Optimal redundancy `r_p^f(k, d_f)` of a plain `(f : d_f)_p`-FCSPC without data protection. -/
noncomputable def optRedundancyPairPlain (F : Type*) [DecidableEq F] {k : ℕ} {β : Type*}
    (f : (Fin k → F) → β) (d_f : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ enc : (Fin k → F) → (Fin (k + r) → F), IsFCSPC f d_f enc}

/-- Unconditional existence of an `(f : d_d, d_f)_H`-FCC-DP over any alphabet `F`:
`optRedundancyHamming F f d_d d_f` is always attained. -/
theorem exists_isFCCDP {F : Type*} [DecidableEq F] {k : ℕ}
    {β : Type*} (f : (Fin k → F) → β) (d_d d_f : ℕ) :
    ∃ r : ℕ, ∃ enc : (Fin k → F) → (Fin (k + r) → F), IsFCCDP f d_d d_f enc := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun x ↦ Fin.append x (fun i ↦ Fin.elim0 i),
      ⟨fun x i ↦ Fin.elim0 i, fun x₁ x₂ hne ↦ absurd (Subsingleton.elim x₁ x₂) hne,
        fun x₁ x₂ hne ↦ absurd (congrArg f (Subsingleton.elim x₁ x₂)) hne⟩⟩
  · let D := max d_d d_f + 1
    let p : (Fin k → F) → (Fin (D * k) → F) := fun x idx ↦ x ⟨idx.1 % k, Nat.mod_lt _ hk⟩
    have hdist : ∀ u v : Fin k → F,
        u ≠ v → max d_d d_f ≤ hammingDist (Fin.append u (p u)) (Fin.append v (p v)) := by
      intro u v huv
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp huv
      let emb : Fin D ↪ Fin (D * k) :=
        ⟨fun m ↦ ⟨m.1 * k + j₀.1, by nlinarith [m.2, j₀.2]⟩, fun a b hab ↦ Fin.ext (by
          have hval : a.1 * k + j₀.1 = b.1 * k + j₀.1 := congrArg Fin.val hab
          have hmul : a.1 * k = b.1 * k := by omega
          exact Nat.eq_of_mul_eq_mul_right hk hmul)⟩
      have hsub : Finset.univ.image emb ⊆
          Finset.univ.filter fun idx : Fin (D * k) ↦ p u idx ≠ p v idx := by
        intro idx hidx
        rcases Finset.mem_image.mp hidx with ⟨m, -, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hmod : ((m.1 * k + j₀.1) % k) = j₀.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₀.2]
        have hfin : (⟨(emb m).1 % k, Nat.mod_lt _ hk⟩ : Fin k) = j₀ := Fin.ext hmod
        simpa [p, hfin] using hj₀
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
        at hcard
      have hp_dist : D ≤ hammingDist (p u) (p v) := hcard
      have happ : hammingDist (p u) (p v) ≤
          hammingDist (Fin.append u (p u)) (Fin.append v (p v)) := by
        rw [hammingDist, hammingDist]
        refine Finset.card_le_card_of_injOn (Fin.natAdd k)
          (fun idx hidx ↦ by simpa using hidx) (Fin.natAdd_injective (D * k) k).injOn
      omega
    refine ⟨D * k, fun x ↦ Fin.append x (p x),
      ⟨fun x i ↦ Fin.append_left x (p x) i, fun x₁ x₂ hne ↦ ?_, fun x₁ x₂ hne ↦ ?_⟩⟩
    · dsimp only
      exact le_trans (le_max_left _ _) (hdist x₁ x₂ hne)
    · dsimp only
      exact le_trans (le_max_right _ _) (hdist x₁ x₂ (fun h ↦ hne (congrArg f h)))

/-- Unconditional existence of an `(f : d_d, d_f)_p`-FCSPC-DP over any alphabet `F`:
`optRedundancyPair F f d_d d_f` is always attained. -/
theorem exists_isFCSPCDP {F : Type*} [DecidableEq F] {k : ℕ} {β : Type*}
    (f : (Fin k → F) → β) (d_d d_f : ℕ) :
    ∃ r : ℕ, ∃ enc : (Fin k → F) → (Fin (k + r) → F), IsFCSPCDP f d_d d_f enc := by
  obtain ⟨r, enc, henc, hd, hf⟩ := exists_isFCCDP f d_d d_f
  exact ⟨r, enc, henc,
    fun x₁ x₂ hne ↦ (hd x₁ x₂ hne).trans (hammingDist_le_bSymbolDist (enc x₁) (enc x₂)),
    fun x₁ x₂ hne ↦ (hf x₁ x₂ hne).trans (hammingDist_le_bSymbolDist (enc x₁) (enc x₂))⟩

/-- Attainment of `optRedundancyPair F f d_d d_f` over any alphabet `F`. -/
theorem exists_isFCSPCDP_eq {F : Type*} [DecidableEq F] {k : ℕ} {β : Type*}
    (f : (Fin k → F) → β) (d_d d_f : ℕ) :
    ∃ enc : (Fin k → F) → (Fin (k + optRedundancyPair F f d_d d_f) → F),
      IsFCSPCDP f d_d d_f enc :=
  Nat.sInf_mem
    (s := {r : ℕ | ∃ enc : (Fin k → F) → (Fin (k + r) → F), IsFCSPCDP f d_d d_f enc})
    (exists_isFCSPCDP f d_d d_f)

/-- Attainment of `optRedundancyHamming F f d_d d_f` over any alphabet `F`. -/
theorem exists_isFCCDP_eq {F : Type*} [DecidableEq F] {k : ℕ} {β : Type*}
    (f : (Fin k → F) → β) (d_d d_f : ℕ) :
    ∃ enc : (Fin k → F) → (Fin (k + optRedundancyHamming F f d_d d_f) → F),
      IsFCCDP f d_d d_f enc :=
  Nat.sInf_mem
    (s := {r : ℕ | ∃ enc : (Fin k → F) → (Fin (k + r) → F), IsFCCDP f d_d d_f enc})
    (exists_isFCCDP f d_d d_f)

/-- Attainment of `optRedundancyPairPlain F f d_f` over any alphabet `F`. -/
theorem exists_isFCSPC_eq {F : Type*} [DecidableEq F] {k : ℕ} {β : Type*}
    (f : (Fin k → F) → β) (d_f : ℕ) :
    ∃ enc : (Fin k → F) → (Fin (k + optRedundancyPairPlain F f d_f) → F),
      IsFCSPC f d_f enc := by
  obtain ⟨r, enc, h⟩ := exists_isFCSPCDP f 0 d_f
  exact Nat.sInf_mem
    (s := {r : ℕ | ∃ enc : (Fin k → F) → (Fin (k + r) → F), IsFCSPC f d_f enc})
    ⟨r, enc, h.toIsFCSPC⟩

/-- Upper bound on `optRedundancyPair` from any valid `IsFCSPCDP` encoding. -/
theorem optRedundancyPair_le {F : Type*} [DecidableEq F] {k r : ℕ} {β : Type*}
    {f : (Fin k → F) → β} {d_d d_f : ℕ} {enc : (Fin k → F) → (Fin (k + r) → F)}
    (h : IsFCSPCDP f d_d d_f enc) :
    optRedundancyPair F f d_d d_f ≤ r :=
  Nat.sInf_le ⟨enc, h⟩

/-- Upper bound on `optRedundancyHamming` from any valid `IsFCCDP` encoding. -/
theorem optRedundancyHamming_le {F : Type*} [DecidableEq F] {k r : ℕ} {β : Type*}
    {f : (Fin k → F) → β} {d_d d_f : ℕ} {enc : (Fin k → F) → (Fin (k + r) → F)}
    (h : IsFCCDP f d_d d_f enc) :
    optRedundancyHamming F f d_d d_f ≤ r :=
  Nat.sInf_le ⟨enc, h⟩

/-- Upper bound on `optRedundancyPairPlain` from any valid `IsFCSPC` encoding. -/
theorem optRedundancyPairPlain_le {F : Type*} [DecidableEq F] {k r : ℕ} {β : Type*}
    {f : (Fin k → F) → β} {d_f : ℕ} {enc : (Fin k → F) → (Fin (k + r) → F)}
    (h : IsFCSPC f d_f enc) :
    optRedundancyPairPlain F f d_f ≤ r :=
  Nat.sInf_le ⟨enc, h⟩

/-- Plain FCSPC optimal redundancy never exceeds FCSPC-DP optimal redundancy (`rem:r_f-r_d_f`):
`r_p^f(k, d_f) ≤ r_p^f(k, d_d, d_f)`. -/
theorem optRedundancyPairPlain_le_optRedundancyPair {F : Type*} [DecidableEq F]
    {k : ℕ} {β : Type*} (f : (Fin k → F) → β) (d_d d_f : ℕ) :
    optRedundancyPairPlain F f d_f ≤ optRedundancyPair F f d_d d_f := by
  obtain ⟨enc, henc⟩ := exists_isFCSPCDP_eq f d_d d_f
  exact optRedundancyPairPlain_le henc.toIsFCSPC

/-! ### 4. Binary OR Example and Metric Transfer Bounds -/

/-- The binary OR function `f(x_0, x_1) = x_0 ∨ x_1` on `Fin 2 → ZMod 2` (`ex:or-function`). -/
def binaryOr (x : Fin 2 → ZMod 2) : ZMod 2 :=
  if x 0 = 0 ∧ x 1 = 0 then 0 else 1

/-- First systematic encoding `C_f^{(1)}` of redundancy `r = 2` for `binaryOr`
(`ex:or-function`). -/
def orEnc1 (x : Fin 2 → ZMod 2) : Fin (2 + 2) → ZMod 2 :=
  ![x 0, x 1, binaryOr x, binaryOr x]

/-- Second systematic encoding `C_f^{(2)}` of redundancy `r = 2` for `binaryOr`
(`ex:or-function`). -/
def orEnc2 (x : Fin 2 → ZMod 2) : Fin (2 + 2) → ZMod 2 :=
  ![x 0, x 1, if x 0 = 1 ∧ x 1 = 1 then 0 else binaryOr x, binaryOr x]

/-- For the binary OR example (`ex:or-function`), `orEnc1` is an `(f : 4)_p`-FCSPC with
`d_p(C_f^{(1)}) = 2` and `d_p^f(C_f^{(1)}) = 4`, so it is not an `(f : 3, 4)_p`-FCSPC-DP. -/
theorem orEnc1_properties :
    IsFCSPC binaryOr 4 orEnc1 ∧ ¬ IsFCSPCDP binaryOr 3 4 orEnc1 := by
  constructor
  · have h1 : ∀ x y : Fin 2 → ZMod 2,
        binaryOr x ≠ binaryOr y → 4 ≤ bSymbolDist 2 (orEnc1 x) (orEnc1 y) := by decide
    exact ⟨fun x i ↦ by fin_cases i <;> rfl, h1⟩
  · rintro ⟨_, hd, -⟩
    have hne : (![0, 1] : Fin 2 → ZMod 2) ≠ ![1, 1] := by decide
    have hdist := hd ![0, 1] ![1, 1] hne
    have hval : bSymbolDist 2 (orEnc1 ![0, 1]) (orEnc1 ![1, 1]) = 2 := by decide
    omega

/-- For the binary OR example (`ex:or-function`), `orEnc2` is an `(f : 3, 4)_p`-FCSPC-DP. -/
theorem orEnc2_isFCSPCDP : IsFCSPCDP binaryOr 3 4 orEnc2 := by
  have h1 : ∀ x y : Fin 2 → ZMod 2, x ≠ y → 3 ≤ bSymbolDist 2 (orEnc2 x) (orEnc2 y) := by decide
  have h2 : ∀ x y : Fin 2 → ZMod 2,
      binaryOr x ≠ binaryOr y → 4 ≤ bSymbolDist 2 (orEnc2 x) (orEnc2 y) := by decide
  exact ⟨fun x i ↦ by fin_cases i <;> rfl, h1, h2⟩

/-- Hamming-to-pair code transfer (`prop:hamming_symbol_red_up`): any `(f : d_d, d_f)_H`-FCC-DP of
length `k + r` with `d_d ≤ d_f` and `d_f < k + r` is an `(f : d_d + 1, d_f + 1)_p`-FCSPC-DP. -/
theorem IsFCCDP.toIsFCSPCDP_succ {k r d_d d_f : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} {enc : (Fin k → F) → (Fin (k + r) → F)}
    (h : IsFCCDP f d_d d_f enc) (hdf : d_d ≤ d_f) (hlen : d_f < k + r) :
    IsFCSPCDP f (d_d + 1) (d_f + 1) enc := by
  refine ⟨h.1, fun x₁ x₂ hne ↦ ?_, fun x₁ x₂ hne ↦ ?_⟩
  · have hd := h.2.1 x₁ x₂ hne
    have henc_ne : enc x₁ ≠ enc x₂ := h.1.injective.ne hne
    have hpos : 0 < hammingDist (enc x₁) (enc x₂) :=
      Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr henc_ne)
    rcases eq_or_lt_of_le (hammingDist_le_card_fintype (x := enc x₁) (y := enc x₂)) with heq | hlt
    · simp only [Fintype.card_fin] at heq
      rw [bSymbolDist_eq_of_hammingDist_eq heq]
      omega
    · simp only [Fintype.card_fin] at hlt
      have hcb := hammingDist_add_one_le_bSymbolDist hpos hlt
      omega
  · have hf := h.2.2 x₁ x₂ hne
    have hx_ne : x₁ ≠ x₂ := fun eq ↦ hne (congrArg f eq)
    have henc_ne : enc x₁ ≠ enc x₂ := h.1.injective.ne hx_ne
    have hpos : 0 < hammingDist (enc x₁) (enc x₂) :=
      Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr henc_ne)
    rcases eq_or_lt_of_le (hammingDist_le_card_fintype (x := enc x₁) (y := enc x₂)) with heq | hlt
    · simp only [Fintype.card_fin] at heq
      rw [bSymbolDist_eq_of_hammingDist_eq heq]
      omega
    · simp only [Fintype.card_fin] at hlt
      have hcb := hammingDist_add_one_le_bSymbolDist hpos hlt
      omega

/-- Hamming-to-pair redundancy transfer (`prop:hamming_symbol_red_up`, repaired): when `d_d ≤ d_f`
and `d_f < k + optRedundancyHamming F f d_d d_f`,
`optRedundancyPair F f (d_d + 1) (d_f + 1) ≤ optRedundancyHamming F f d_d d_f`. -/
theorem optRedundancyPair_succ_le_optRedundancyHamming {F : Type*} [DecidableEq F]
    {k : ℕ} {β : Type*} (f : (Fin k → F) → β) {d_d d_f : ℕ}
    (hdf : d_d ≤ d_f) (hlen : d_f < k + optRedundancyHamming F f d_d d_f) :
    optRedundancyPair F f (d_d + 1) (d_f + 1) ≤ optRedundancyHamming F f d_d d_f := by
  obtain ⟨enc, henc⟩ := exists_isFCCDP_eq f d_d d_f
  exact optRedundancyPair_le (henc.toIsFCSPCDP_succ hdf hlen)

/-- Compiling counterexample to the unguarded second sentence of `prop:hamming_symbol_red_up`
(`arXiv:2609.10989v1`): for `F = ZMod 2`, `k = 1`, `f = id`, `d_d = 2`, `d_f = 2`,
`optRedundancyHamming (ZMod 2) id 2 2 = 1` (optimal length `k + r = 2 = d_f`) whereas
`optRedundancyPair (ZMod 2) id 3 3 = 2 > 1`. -/
theorem counterexample_prop_hamming_symbol_red_up :
    optRedundancyHamming (ZMod 2) (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 2 2 = 1 ∧
      optRedundancyPair (ZMod 2) (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 3 3 = 2 ∧
      ¬ (optRedundancyPair (ZMod 2) (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 3 3 ≤
        optRedundancyHamming (ZMod 2) (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 2 2) := by
  have hH : optRedundancyHamming (ZMod 2) (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 2 2 = 1 := by
    refine le_antisymm ?_ ?_
    · have h1 : ∀ x y : Fin 1 → ZMod 2,
          x ≠ y → 2 ≤ hammingDist (![x 0, x 0] : Fin 2 → ZMod 2) ![y 0, y 0] := by decide
      exact optRedundancyHamming_le (enc := fun x : Fin 1 → ZMod 2 ↦ ![x 0, x 0])
        ⟨fun x i ↦ by fin_cases i; rfl, h1, fun x y hxy ↦ h1 x y hxy⟩
    · obtain ⟨enc, henc⟩ := exists_isFCCDP_eq (F := ZMod 2)
        (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 2 2
      have hne : (![0] : Fin 1 → ZMod 2) ≠ ![1] := by decide
      have hd := henc.2.1 ![0] ![1] hne
      have hle := hammingDist_le_card_fintype (x := enc ![0]) (y := enc ![1])
      simp only [Fintype.card_fin] at hle
      omega
  have hP : optRedundancyPair (ZMod 2) (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 3 3 = 2 := by
    refine le_antisymm ?_ ?_
    · have h1 : ∀ x y : Fin 1 → ZMod 2,
          x ≠ y → 3 ≤ bSymbolDist 2 (![x 0, x 0, x 0] : Fin 3 → ZMod 2) ![y 0, y 0, y 0] := by
        decide
      exact optRedundancyPair_le (enc := fun x : Fin 1 → ZMod 2 ↦ ![x 0, x 0, x 0])
        ⟨fun x i ↦ by fin_cases i; rfl, h1, fun x y hxy ↦ h1 x y hxy⟩
    · obtain ⟨enc, henc⟩ := exists_isFCSPCDP_eq (F := ZMod 2)
        (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 3 3
      have hne : (![0] : Fin 1 → ZMod 2) ≠ ![1] := by decide
      have hd := henc.2.1 ![0] ![1] hne
      have hle := bSymbolDist_le 2 (enc ![0]) (enc ![1])
      omega
  exact ⟨hH, hP, by omega⟩

/-- Pair-to-Hamming code transfer (`lem: hamming_symbol_red_low`): any `(f : d_d, d_f)_p`-FCSPC-DP
is an `(f : (d_d + 1) / 2, (d_f + 1) / 2)_H`-FCC-DP. -/
theorem IsFCSPCDP.toIsFCCDP_ceil {k r d_d d_f : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} {enc : (Fin k → F) → (Fin (k + r) → F)}
    (h : IsFCSPCDP f d_d d_f enc) :
    IsFCCDP f ((d_d + 1) / 2) ((d_f + 1) / 2) enc := by
  refine ⟨h.1, fun x₁ x₂ hne ↦ ?_, fun x₁ x₂ hne ↦ ?_⟩
  · have hd := h.2.1 x₁ x₂ hne
    have h2 := bSymbolDist_le_two_mul_hammingDist (enc x₁) (enc x₂)
    omega
  · have hf := h.2.2 x₁ x₂ hne
    have h2 := bSymbolDist_le_two_mul_hammingDist (enc x₁) (enc x₂)
    omega

/-- Pair-to-Hamming redundancy transfer (`lem: hamming_symbol_red_low`):
`r_H^f(k, (d_d + 1) / 2, (d_f + 1) / 2) ≤ r_p^f(k, d_d, d_f)`. -/
theorem optRedundancyHamming_ceil_le_optRedundancyPair {F : Type*} [DecidableEq F]
    {k : ℕ} {β : Type*} (f : (Fin k → F) → β) (d_d d_f : ℕ) :
    optRedundancyHamming F f ((d_d + 1) / 2) ((d_f + 1) / 2) ≤
      optRedundancyPair F f d_d d_f := by
  obtain ⟨enc, henc⟩ := exists_isFCSPCDP_eq f d_d d_f
  exact optRedundancyHamming_le henc.toIsFCCDP_ceil

/-- The least-frequent-bit function `f : (Fin 3 → ZMod 2) → Fin 4` returning the unique minority
coordinate position (or `0` for constant words). -/
def leastFreqBit (x : Fin 3 → ZMod 2) : Fin 4 :=
  if x 0 = x 1 ∧ x 1 = x 2 then 0
  else if x 1 = x 2 then 1
  else if x 0 = x 2 then 2
  else 3

/-- The 9-bit systematic encoding `C_f` for `leastFreqBit`. -/
def leastFreqBitEnc (x : Fin 3 → ZMod 2) : Fin (3 + 6) → ZMod 2 :=
  fun i ↦ match i with
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => if leastFreqBit x = 1 ∨ leastFreqBit x = 2 then 1 else 0
  | ⟨4, _⟩ => if leastFreqBit x = 1 ∨ leastFreqBit x = 2 then 1 else 0
  | ⟨5, _⟩ => if leastFreqBit x = 1 ∨ leastFreqBit x = 3 then 1 else 0
  | ⟨6, _⟩ => if leastFreqBit x = 1 ∨ leastFreqBit x = 3 then 1 else 0
  | ⟨7, _⟩ => if leastFreqBit x = 2 ∨ leastFreqBit x = 3 then 1 else 0
  | ⟨8, _⟩ => if leastFreqBit x = 2 ∨ leastFreqBit x = 3 then 1 else 0

/-- Verification of the least-frequent-bit encoding: `leastFreqBitEnc` is both a
`(leastFreqBit : 3, 5)_H`-FCC-DP and a `(leastFreqBit : 4, 6)_p`-FCSPC-DP (with `d_p = 4` and
`d_p^f = 7`), witnessing `r_p^f(3, 4, 6) ≤ 6`. -/
theorem leastFreqBitEnc_properties :
    IsFCCDP leastFreqBit 3 5 leastFreqBitEnc ∧
      IsFCSPCDP leastFreqBit 4 6 leastFreqBitEnc ∧
      codeMinPairDist leastFreqBitEnc = 4 ∧
      funcMinPairDist leastFreqBit leastFreqBitEnc = 7 ∧
      optRedundancyPair (ZMod 2) leastFreqBit 4 6 ≤ 6 := by
  have hfcc : IsFCCDP leastFreqBit 3 5 leastFreqBitEnc := by
    have h1 : ∀ x y : Fin 3 → ZMod 2,
        x ≠ y → 3 ≤ hammingDist (leastFreqBitEnc x) (leastFreqBitEnc y) := by decide
    have h2 : ∀ x y : Fin 3 → ZMod 2, leastFreqBit x ≠ leastFreqBit y →
        5 ≤ hammingDist (leastFreqBitEnc x) (leastFreqBitEnc y) := by decide
    exact ⟨fun x i ↦ by fin_cases i <;> rfl, h1, h2⟩
  have hfcspc : IsFCSPCDP leastFreqBit 4 6 leastFreqBitEnc :=
    hfcc.toIsFCSPCDP_succ (by omega) (by omega)
  have hminP : codeMinPairDist leastFreqBitEnc = 4 := by
    refine le_antisymm ?_ ?_
    · have hne : (![0, 0, 0] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] := by decide
      have hle := codeMinPairDist_le leastFreqBitEnc hne
      have heq : bSymbolDist 2 (leastFreqBitEnc ![0, 0, 0]) (leastFreqBitEnc ![1, 1, 1]) = 4 := by
        decide
      omega
    · refine le_csInf ⟨_, ![0, 0, 0], ![1, 1, 1], by decide, rfl⟩ ?_
      rintro d ⟨x, y, hxy, rfl⟩
      exact hfcspc.2.1 x y hxy
  have hfuncP : funcMinPairDist leastFreqBit leastFreqBitEnc = 7 := by
    refine le_antisymm ?_ ?_
    · have hne : leastFreqBit ![0, 0, 0] ≠ leastFreqBit ![1, 0, 0] := by decide
      have hle := funcMinPairDist_le leastFreqBit leastFreqBitEnc hne
      have heq : bSymbolDist 2 (leastFreqBitEnc ![0, 0, 0]) (leastFreqBitEnc ![1, 0, 0]) = 7 := by
        decide
      omega
    · refine le_csInf ⟨_, ![0, 0, 0], ![1, 0, 0], by decide, rfl⟩ ?_
      rintro d ⟨x, y, hxy, rfl⟩
      have h : ∀ u v : Fin 3 → ZMod 2, leastFreqBit u ≠ leastFreqBit v →
          7 ≤ bSymbolDist 2 (leastFreqBitEnc u) (leastFreqBitEnc v) := by decide
      exact h x y hxy
  exact ⟨hfcc, hfcspc, hminP, hfuncP, optRedundancyPair_le (r := 6) hfcspc⟩

end OptimalRedundancies

/-! ### 5. Joint Pair-Distance Matrices and Sandwich Theorem -/

section JointPairDistanceMatrices

/-- The first joint pair-distance requirement matrix `D_f^{(1)}(d_d, d_f, u_0, ..., u_{M-1})`
(`def:J-PDM`). -/
def jpdm1 {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (d_d d_f : ℕ) (u : Fin M → (Fin k → F)) :
    Matrix (Fin M) (Fin M) ℕ :=
  Matrix.of fun i j ↦
    if f (u i) ≠ f (u j) then d_f - 1 - bSymbolDist 2 (u i) (u j)
    else if u i ≠ u j then d_d - 1 - bSymbolDist 2 (u i) (u j)
    else 0

/-- The second joint pair-distance requirement matrix `D_f^{(2)}(d_d, d_f, u_0, ..., u_{M-1})`
(`def:J-PDM`). -/
def jpdm2 {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (d_d d_f : ℕ) (u : Fin M → (Fin k → F)) :
    Matrix (Fin M) (Fin M) ℕ :=
  Matrix.of fun i j ↦
    if f (u i) ≠ f (u j) then d_f + 1 - bSymbolDist 2 (u i) (u j)
    else if u i ≠ u j then d_d + 1 - bSymbolDist 2 (u i) (u j)
    else 0

/-- Entry evaluation of `jpdm1`. -/
@[simp, grind =]
theorem jpdm1_apply {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (d_d d_f : ℕ) (u : Fin M → (Fin k → F)) (i j : Fin M) :
    jpdm1 f d_d d_f u i j =
      if f (u i) ≠ f (u j) then d_f - 1 - bSymbolDist 2 (u i) (u j)
      else if u i ≠ u j then d_d - 1 - bSymbolDist 2 (u i) (u j)
      else 0 := rfl

/-- Entry evaluation of `jpdm2`. -/
@[simp, grind =]
theorem jpdm2_apply {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (d_d d_f : ℕ) (u : Fin M → (Fin k → F)) (i j : Fin M) :
    jpdm2 f d_d d_f u i j =
      if f (u i) ≠ f (u j) then d_f + 1 - bSymbolDist 2 (u i) (u j)
      else if u i ≠ u j then d_d + 1 - bSymbolDist 2 (u i) (u j)
      else 0 := rfl

/-- Diagonal entries of `jpdm1` vanish identically. -/
theorem jpdm1_diag {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (d_d d_f : ℕ) (u : Fin M → (Fin k → F)) (i : Fin M) :
    jpdm1 f d_d d_f u i i = 0 := by simp

/-- Diagonal entries of `jpdm2` vanish identically. -/
theorem jpdm2_diag {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (d_d d_f : ℕ) (u : Fin M → (Fin k → F)) (i : Fin M) :
    jpdm2 f d_d d_f u i i = 0 := by simp

/-- Lower bound of the J-PDM sandwich (`thm:jpdm-sandwich`): for any
`u : Fin M → (Fin k → F)`,
`minLengthPairMatrix F (jpdm1 f d_d d_f u) ≤ optRedundancyPair F f d_d d_f`. -/
theorem minLengthPairMatrix_jpdm1_le_optRedundancyPair {F : Type*} [DecidableEq F]
    {k M : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) (d_d d_f : ℕ)
    (u : Fin M → (Fin k → F)) :
    minLengthPairMatrix F (jpdm1 f d_d d_f u) ≤ optRedundancyPair F f d_d d_f := by
  obtain ⟨enc, henc⟩ := exists_isFCSPCDP_eq f d_d d_f
  obtain ⟨p, hp⟩ := (isSystematicEncoding_iff_exists_append enc).mp henc.1
  refine minLengthPairMatrix_le (p := fun i ↦ p (u i)) fun i j ↦ ?_
  rw [jpdm1_apply]
  split_ifs with hf huv
  · have hdist := henc.2.2 (u i) (u j) hf
    rw [hp (u i), hp (u j)] at hdist
    have hup := bSymbolDist_append_le (u i) (u j) (p (u i)) (p (u j))
    dsimp only
    omega
  · have hdist := henc.2.1 (u i) (u j) huv
    rw [hp (u i), hp (u j)] at hdist
    have hup := bSymbolDist_append_le (u i) (u j) (p (u i)) (p (u j))
    dsimp only
    omega
  · exact Nat.zero_le _

/-- Upper bound of the J-PDM sandwich (`thm:jpdm-sandwich`): for any `d_d ≤ d_f` and any bijective
enumeration `u : Fin M → (Fin k → F)` of `Fin k → F`,
`optRedundancyPair F f d_d d_f ≤ minLengthPairMatrix F (jpdm2 f d_d d_f u)`. -/
theorem optRedundancyPair_le_minLengthPairMatrix_jpdm2 {F : Type*} [Field F] [DecidableEq F]
    {k M : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) {d_d d_f : ℕ}
    (hdf : d_d ≤ d_f) {u : Fin M → (Fin k → F)} (hu : Function.Bijective u) :
    optRedundancyPair F f d_d d_f ≤ minLengthPairMatrix F (jpdm2 f d_d d_f u) := by
  obtain ⟨p, hp⟩ := exists_isPairMatrixCode_eq (F := F) (jpdm2 f d_d d_f u) (jpdm2_diag f d_d d_f u)
  let eqv := Equiv.ofBijective u hu
  let enc : (Fin k → F) → (Fin (k + minLengthPairMatrix F (jpdm2 f d_d d_f u)) → F) :=
    fun x ↦ Fin.append x (p (eqv.symm x))
  refine optRedundancyPair_le (enc := enc) ⟨fun x i ↦ Fin.append_left x _ i, ?_, ?_⟩
  · intro x₁ x₂ hne
    dsimp only [enc]
    have hmat : jpdm2 f d_d d_f u (eqv.symm x₁) (eqv.symm x₂) ≤
        bSymbolDist 2 (p (eqv.symm x₁)) (p (eqv.symm x₂)) := hp _ _
    have hx₁ : u (eqv.symm x₁) = x₁ := eqv.apply_symm_apply x₁
    have hx₂ : u (eqv.symm x₂) = x₂ := eqv.apply_symm_apply x₂
    rw [jpdm2_apply, hx₁, hx₂] at hmat
    have hlow := le_bSymbolDist_append_add_one x₁ x₂ (p (eqv.symm x₁)) (p (eqv.symm x₂))
    split_ifs at hmat <;> omega
  · intro x₁ x₂ hne
    dsimp only [enc]
    have hmat : jpdm2 f d_d d_f u (eqv.symm x₁) (eqv.symm x₂) ≤
        bSymbolDist 2 (p (eqv.symm x₁)) (p (eqv.symm x₂)) := hp _ _
    have hx₁ : u (eqv.symm x₁) = x₁ := eqv.apply_symm_apply x₁
    have hx₂ : u (eqv.symm x₂) = x₂ := eqv.apply_symm_apply x₂
    rw [jpdm2_apply, hx₁, hx₂] at hmat
    have hlow := le_bSymbolDist_append_add_one x₁ x₂ (p (eqv.symm x₁)) (p (eqv.symm x₂))
    split_ifs at hmat
    omega

/-- **J-PDM sandwich theorem** (`thm:jpdm-sandwich`): for any `d_d ≤ d_f` and any bijective
enumeration `u : Fin M → (Fin k → F)` of `Fin k → F`,
`minLengthPairMatrix F (jpdm1 f d_d d_f u) ≤ optRedundancyPair F f d_d d_f ≤
  minLengthPairMatrix F (jpdm2 f d_d d_f u)`. -/
theorem optRedundancyPair_sandwich_jpdm {F : Type*} [Field F] [DecidableEq F]
    {k M : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) {d_d d_f : ℕ}
    (hdf : d_d ≤ d_f) {u : Fin M → (Fin k → F)} (hu : Function.Bijective u) :
    minLengthPairMatrix F (jpdm1 f d_d d_f u) ≤ optRedundancyPair F f d_d d_f ∧
      optRedundancyPair F f d_d d_f ≤ minLengthPairMatrix F (jpdm2 f d_d d_f u) :=
  ⟨minLengthPairMatrix_jpdm1_le_optRedundancyPair f d_d d_f u,
    optRedundancyPair_le_minLengthPairMatrix_jpdm2 f hdf hu⟩

private lemma exists_hammingDist_le_one_of_ne {k : ℕ} {F : Type*} [DecidableEq F]
    {β : Type*} (f : (Fin k → F) → β) (hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂) :
    ∃ x y : Fin k → F, f x ≠ f y ∧ hammingDist x y ≤ 1 := by
  obtain ⟨x₁, x₂, hne⟩ := hnc
  let h : ℕ → (Fin k → F) := fun m i ↦ if i.1 < m then x₂ i else x₁ i
  have h0 : h 0 = x₁ := by ext i; simp [h]
  have hk : h k = x₂ := by ext i; simp [h, i.2]
  have hex : ∃ m : ℕ, m < k ∧ f (h m) ≠ f (h (m + 1)) := by
    by_contra hcon
    push Not at hcon
    have hconst : ∀ m ≤ k, f (h m) = f (h 0) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih => exact (hcon m (by omega)).symm.trans (ih (by omega))
    exact hne (h0 ▸ hk ▸ (hconst k le_rfl).symm)
  obtain ⟨m, hm, hfm⟩ := hex
  refine ⟨h m, h (m + 1), hfm, ?_⟩
  rw [hammingDist]
  have hsub : (Finset.univ.filter fun i : Fin k ↦ h m i ≠ h (m + 1) i) ⊆ {⟨m, hm⟩} := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, h] at hi
    rw [Finset.mem_singleton]
    ext
    dsimp only
    by_contra him
    have hiff : i.1 < m ↔ i.1 < m + 1 := by omega
    simp [hiff] at hi
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Explicit linear redundancy lower bound from a distance-1 transition pair: for any non-constant
function `f` (`|Im(f)| ≥ 2`), `d_f - 3 ≤ optRedundancyPair F f d_d d_f` and
`(d_f : ℤ) - 3 ≤ (optRedundancyPair F f d_d d_f : ℤ)`. -/
theorem sub_three_le_optRedundancyPair {F : Type*} [Field F] [DecidableEq F]
    {k : ℕ} {β : Type*} (f : (Fin k → F) → β)
    (hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂) (d_d d_f : ℕ) :
    d_f - 3 ≤ optRedundancyPair F f d_d d_f ∧
      (d_f : ℤ) - 3 ≤ (optRedundancyPair F f d_d d_f : ℤ) := by
  classical
  obtain ⟨x, y, hxy, hH⟩ := exists_hammingDist_le_one_of_ne f hnc
  have hP : bSymbolDist 2 x y ≤ 2 :=
    (bSymbolDist_le_two_mul_hammingDist x y).trans (by omega)
  let u : Fin 2 → (Fin k → F) := ![x, y]
  have hmin := minLengthPairMatrix_jpdm1_le_optRedundancyPair (F := F) f d_d d_f u
  obtain ⟨p, hp⟩ := exists_isPairMatrixCode_eq (F := F) (jpdm1 f d_d d_f u) (jpdm1_diag f d_d d_f u)
  have hmat := hp 0 1
  simp only [jpdm1_apply, u, Matrix.cons_val_zero, Matrix.cons_val_one, hxy, ne_eq,
    not_false_eq_true, ↓reduceIte] at hmat
  have hlen := bSymbolDist_le 2 (p 0) (p 1)
  have hnat : d_f - 3 ≤ optRedundancyPair F f d_d d_f := by omega
  exact ⟨hnat, by omega⟩

end JointPairDistanceMatrices

end Papers.arxiv_2609_10989
