module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gülnaz Boruzanlı Ekinci, Csilla Bujtás,
   Didem Gözüpek, Aslıhan Gür, "S-packing chromatic critical paths and cycles",
   arXiv:2604.02267, https://arxiv.org/abs/2604.02267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SPackingColoring
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Nat.Log

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Shared Sequence Classes, Ruler Colorings, and Graph Coloring Helpers

Foundational definitions and reusable path/cycle coloring utilities for the formalization of
*S-packing chromatic critical paths and cycles* (`arXiv:2604.02267`) on canonical
`SimpleGraph` and `SimpleGraph.PackingSequence` carriers.

## Main declarations

* Sequence classes: `InS1`, `InSClass`, `InS2`, `InS3`, `InS3Bar2`, `InS4`, `InS4Bar3`, and
  equivalence lemmas relating `InSClass 2`, `InSClass 3`, and `InSClass 4` to prefix classes.
* `obs_basic`: monotonicity of `spackingChromaticNumber` with respect to pointwise domination of
  packing sequences.
* `halveSeq`, `oddCeilThreshold`: halved packing sequence $s'_i = \lfloor s_{i+1}/2 \rfloor$ and
  odd-ceiling rounding threshold $2\lceil (s_i + 1)/2 \rceil - 1$.
* `twoVal`, `rulerColor`: $2$-adic valuation and the binary-ruler coloring for paths, together with
  `isSPackingColoring_rulerColor` and `isSPackingColoring_rulerColor_of_lt_pow`.
* Path and cycle distance characterizations of $S$-packing colorings and small-path evaluations.

## Source correspondence

Corresponds to Sections 1.1 and 3 (`\label{eq:def-S-k}`, `\label{obs:basic}`,
`\label{eq:coloring}`) of `S-critical-A.tex` (`arXiv:2604.02267`,
lines 104–125 and 284–291).
-/

public section

namespace Papers.arxiv_2604_02267

open SimpleGraph

/-! ### 1. Packing Sequence Families and Basic Observation -/

section SequenceFamilies

/-- The family $\mathcal{S}_1$ of packing sequences with first entry `S 0 = 1`. -/
def InS1 (S : PackingSequence) : Prop :=
  S 0 = 1

/-- Definitional expansion of `InS1`. -/
theorem inS1_def (S : PackingSequence) : InS1 S = (S 0 = 1) := by rfl

/-- Characterization of `InS1`. -/
@[simp, grind =]
theorem inS1_iff (S : PackingSequence) : InS1 S ↔ S 0 = 1 := by rfl

/-- The family $\mathcal{S}(k)$ for $k \ge 2$: `2 ^ i ≤ S i < 2 ^ (i + 1)` for `i + 1 < k`
(matching $2^{i-1} \le s_i < 2^i$ for $1 \le i \le k - 1$ in 1-based indexing) and
`S (k - 1) < 2 ^ (k - 1)` ($s_k < 2^{k-1}$). -/
def InSClass (k : ℕ) (S : PackingSequence) : Prop :=
  2 ≤ k ∧ (∀ i : ℕ, i + 1 < k → 2 ^ i ≤ S i ∧ S i < 2 ^ (i + 1)) ∧ S (k - 1) < 2 ^ (k - 1)

/-- Definitional expansion of `InSClass`. -/
theorem inSClass_def (k : ℕ) (S : PackingSequence) :
    InSClass k S =
      (2 ≤ k ∧ (∀ i : ℕ, i + 1 < k → 2 ^ i ≤ S i ∧ S i < 2 ^ (i + 1)) ∧
        S (k - 1) < 2 ^ (k - 1)) := by
  rfl

/-- Characterization of `InSClass`. -/
@[simp, grind =]
theorem inSClass_iff (k : ℕ) (S : PackingSequence) :
    InSClass k S ↔
      2 ≤ k ∧ (∀ i : ℕ, i + 1 < k → 2 ^ i ≤ S i ∧ S i < 2 ^ (i + 1)) ∧
        S (k - 1) < 2 ^ (k - 1) := by
  rfl

/-- Every sequence in `InSClass k` belongs to `InS1`. -/
theorem InSClass.inS1 {k : ℕ} {S : PackingSequence} (h : InSClass k S) : InS1 S := by
  obtain ⟨hk, hlt, _⟩ := h
  have h0 := hlt 0 (by omega)
  rw [inS1_iff]
  omega

/-- The prefix family $\mathcal{S}_{a_1, a_2}$ of packing sequences with `S 0 = a₁`, `S 1 = a₂`. -/
def InS2 (a₁ a₂ : ℕ) (S : PackingSequence) : Prop :=
  S 0 = a₁ ∧ S 1 = a₂

/-- Definitional expansion of `InS2`. -/
theorem inS2_def (a₁ a₂ : ℕ) (S : PackingSequence) :
    InS2 a₁ a₂ S = (S 0 = a₁ ∧ S 1 = a₂) := by rfl

/-- Characterization of `InS2`. -/
@[simp, grind =]
theorem inS2_iff (a₁ a₂ : ℕ) (S : PackingSequence) :
    InS2 a₁ a₂ S ↔ S 0 = a₁ ∧ S 1 = a₂ := by rfl

/-- The prefix family $\mathcal{S}_{a_1, a_2, a_3}$ (`S 0 = a₁`, `S 1 = a₂`, `S 2 = a₃`). -/
def InS3 (a₁ a₂ a₃ : ℕ) (S : PackingSequence) : Prop :=
  S 0 = a₁ ∧ S 1 = a₂ ∧ S 2 = a₃

/-- Definitional expansion of `InS3`. -/
theorem inS3_def (a₁ a₂ a₃ : ℕ) (S : PackingSequence) :
    InS3 a₁ a₂ a₃ S = (S 0 = a₁ ∧ S 1 = a₂ ∧ S 2 = a₃) := by rfl

/-- Characterization of `InS3`. -/
@[simp, grind =]
theorem inS3_iff (a₁ a₂ a₃ : ℕ) (S : PackingSequence) :
    InS3 a₁ a₂ a₃ S ↔ S 0 = a₁ ∧ S 1 = a₂ ∧ S 2 = a₃ := by rfl

/-- The range-prefix family $\mathcal{S}_{a_1, \overline{a_2}, a_3}$:
`S 0 = a₁`, `a₂ ≤ S 1 ≤ a₃`, and `S 2 = a₃`. -/
def InS3Bar2 (a₁ a₂ a₃ : ℕ) (S : PackingSequence) : Prop :=
  S 0 = a₁ ∧ a₂ ≤ S 1 ∧ S 1 ≤ a₃ ∧ S 2 = a₃

/-- Definitional expansion of `InS3Bar2`. -/
theorem inS3Bar2_def (a₁ a₂ a₃ : ℕ) (S : PackingSequence) :
    InS3Bar2 a₁ a₂ a₃ S = (S 0 = a₁ ∧ a₂ ≤ S 1 ∧ S 1 ≤ a₃ ∧ S 2 = a₃) := by rfl

/-- Characterization of `InS3Bar2`. -/
@[simp, grind =]
theorem inS3Bar2_iff (a₁ a₂ a₃ : ℕ) (S : PackingSequence) :
    InS3Bar2 a₁ a₂ a₃ S ↔ S 0 = a₁ ∧ a₂ ≤ S 1 ∧ S 1 ≤ a₃ ∧ S 2 = a₃ := by rfl

/-- The prefix family $\mathcal{S}_{a_1, a_2, a_3, a_4}$. -/
def InS4 (a₁ a₂ a₃ a₄ : ℕ) (S : PackingSequence) : Prop :=
  S 0 = a₁ ∧ S 1 = a₂ ∧ S 2 = a₃ ∧ S 3 = a₄

/-- Definitional expansion of `InS4`. -/
theorem inS4_def (a₁ a₂ a₃ a₄ : ℕ) (S : PackingSequence) :
    InS4 a₁ a₂ a₃ a₄ S = (S 0 = a₁ ∧ S 1 = a₂ ∧ S 2 = a₃ ∧ S 3 = a₄) := by rfl

/-- Characterization of `InS4`. -/
@[simp, grind =]
theorem inS4_iff (a₁ a₂ a₃ a₄ : ℕ) (S : PackingSequence) :
    InS4 a₁ a₂ a₃ a₄ S ↔ S 0 = a₁ ∧ S 1 = a₂ ∧ S 2 = a₃ ∧ S 3 = a₄ := by rfl

/-- The range-prefix family $\mathcal{S}_{a_1, a_2, \overline{a_3}, a_4}$:
`S 0 = a₁`, `S 1 = a₂`, `a₃ ≤ S 2 ≤ a₄`, and `S 3 = a₄`. -/
def InS4Bar3 (a₁ a₂ a₃ a₄ : ℕ) (S : PackingSequence) : Prop :=
  S 0 = a₁ ∧ S 1 = a₂ ∧ a₃ ≤ S 2 ∧ S 2 ≤ a₄ ∧ S 3 = a₄

/-- Definitional expansion of `InS4Bar3`. -/
theorem inS4Bar3_def (a₁ a₂ a₃ a₄ : ℕ) (S : PackingSequence) :
    InS4Bar3 a₁ a₂ a₃ a₄ S =
      (S 0 = a₁ ∧ S 1 = a₂ ∧ a₃ ≤ S 2 ∧ S 2 ≤ a₄ ∧ S 3 = a₄) := by
  rfl

/-- Characterization of `InS4Bar3`. -/
@[simp, grind =]
theorem inS4Bar3_iff (a₁ a₂ a₃ a₄ : ℕ) (S : PackingSequence) :
    InS4Bar3 a₁ a₂ a₃ a₄ S ↔ S 0 = a₁ ∧ S 1 = a₂ ∧ a₃ ≤ S 2 ∧ S 2 ≤ a₄ ∧ S 3 = a₄ := by
  rfl

/-- Equivalence $\mathcal{S}(2) = \mathcal{S}_{1, 1}$. -/
theorem inSClass_two_iff_inS2 (S : PackingSequence) : InSClass 2 S ↔ InS2 1 1 S := by
  rw [inSClass_iff, inS2_iff]
  constructor
  · rintro ⟨_, hlt, h1⟩
    have h0 := hlt 0 (by omega)
    have hpos := S.pos_apply 1
    simp only [Nat.reduceSub, Nat.reducePow] at h0 h1
    omega
  · rintro ⟨h0, h1⟩
    refine ⟨le_rfl, fun i hi ↦ ?_, by simp only [Nat.reduceSub, Nat.reducePow]; omega⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Nat.reducePow]
    omega

/-- Equivalence $\mathcal{S}(3) = \mathcal{S}_{1, 2, 2} \cup \mathcal{S}_{1, \overline{2}, 3}$. -/
theorem inSClass_three_iff_inS3_or_inS3Bar2 (S : PackingSequence) :
    InSClass 3 S ↔ InS3 1 2 2 S ∨ InS3Bar2 1 2 3 S := by
  rw [inSClass_iff, inS3_iff, inS3Bar2_iff]
  constructor
  · rintro ⟨_, hlt, h2⟩
    have h0 := hlt 0 (by omega)
    have h1 := hlt 1 (by omega)
    have hm : S 1 ≤ S 2 := S.mono_apply (by decide)
    simp only [Nat.reduceSub, Nat.reducePow] at h0 h1 h2
    omega
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1a, h1b, h2⟩) <;>
    · refine ⟨by omega, fun i hi ↦ ?_, by simp only [Nat.reduceSub, Nat.reducePow]; omega⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      · simp only [Nat.reducePow]
        omega

/-- Explicit numerical characterization of `InSClass 4 S`. -/
theorem inSClass_four_iff (S : PackingSequence) :
    InSClass 4 S ↔ S 0 = 1 ∧ (S 1 = 2 ∨ S 1 = 3) ∧ 4 ≤ S 2 ∧ S 2 ≤ 7 ∧ S 3 ≤ 7 := by
  rw [inSClass_iff]
  constructor
  · rintro ⟨_, hlt, h3⟩
    have h0 := hlt 0 (by omega)
    have h1 := hlt 1 (by omega)
    have h2 := hlt 2 (by omega)
    simp only [Nat.reduceSub, Nat.reducePow] at h0 h1 h2 h3
    omega
  · rintro ⟨h0, h1, h2a, h2b, h3⟩
    refine ⟨by omega, fun i hi ↦ ?_, by simp only [Nat.reduceSub, Nat.reducePow]; omega⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    · simp only [Nat.reducePow]
      omega

/-- Monotonicity of the $S$-packing chromatic number under pointwise dominance of packing
sequences (`\label{obs:basic}`). -/
theorem obs_basic {V : Type*} (G : SimpleGraph V) {S S' : PackingSequence}
    (h : ∀ i : ℕ, S i ≤ S' i) :
    G.spackingChromaticNumber S ≤ G.spackingChromaticNumber S' :=
  SimpleGraph.spackingChromaticNumber_mono_seq h

end SequenceFamilies

/-! ### 2. Halving and Odd-Ceiling Sequence Operations -/

section SequenceOps

/-- Given a packing sequence `S` with `2 ≤ S 1`, the halved packing sequence
$s'_i = \lfloor s_{i+1} / 2 \rfloor$. -/
def halveSeq (S : PackingSequence) (h2 : 2 ≤ S 1) : PackingSequence where
  seq i := S (i + 1) / 2
  pos i := by
    have hm : 2 ≤ S (i + 1) := le_trans h2 (S.mono_apply (by omega))
    omega
  mono i j hij := Nat.div_le_div_right (S.mono_apply (Nat.add_le_add_right hij 1))

/-- Definitional expansion of `halveSeq`. -/
theorem halveSeq_def (S : PackingSequence) (h2 : 2 ≤ S 1) :
    ⇑(halveSeq S h2) = fun i ↦ S (i + 1) / 2 := by rfl

/-- Pointwise evaluation of `halveSeq`. -/
@[simp, grind =]
theorem halveSeq_apply (S : PackingSequence) (h2 : 2 ≤ S 1) (i : ℕ) :
    halveSeq S h2 i = S (i + 1) / 2 := by rfl

/-- If `S ∈ InSClass (k + 1)` with `2 ≤ k`, then `2 ≤ S 1`. -/
theorem two_le_one_of_inSClass_succ {k : ℕ} (hk : 2 ≤ k) {S : PackingSequence}
    (hS : InSClass (k + 1) S) : 2 ≤ S 1 := by
  have h1 := (inSClass_iff (k + 1) S).mp hS |>.2.1 1 (by omega)
  omega

/-- If `S ∈ InSClass (k + 1)` with `2 ≤ k`, then `halveSeq S ... ∈ InSClass k`. -/
theorem halveSeq_inSClass {k : ℕ} (hk : 2 ≤ k) {S : PackingSequence}
    (hS : InSClass (k + 1) S) :
    InSClass k (halveSeq S (two_le_one_of_inSClass_succ hk hS)) := by
  rw [inSClass_iff] at hS ⊢
  obtain ⟨_, hlt, hlast⟩ := hS
  refine ⟨hk, fun i hi ↦ ?_, ?_⟩
  · have hstep := hlt (i + 1) (by omega)
    rw [halveSeq_apply]
    rw [pow_succ', pow_succ'] at hstep
    omega
  · rw [halveSeq_apply, show k - 1 + 1 = k by omega]
    rw [show k + 1 - 1 = k by omega] at hlast
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [show k' + 1 - 1 = k' by omega]
    rw [pow_succ'] at hlast
    omega

/-- The odd-ceiling threshold $2 \lceil (m + 1) / 2 \rceil - 1 = 2 \lfloor (m + 2) / 2 \rfloor - 1$,
which equals `m + 1` when `m` is even and `m` when `m` is odd. -/
def oddCeilThreshold (m : ℕ) : ℕ :=
  2 * ((m + 2) / 2) - 1

/-- Definitional expansion of `oddCeilThreshold`. -/
theorem oddCeilThreshold_def (m : ℕ) :
    oddCeilThreshold m = 2 * ((m + 2) / 2) - 1 := by rfl

/-- Parity characterization of `oddCeilThreshold`. -/
theorem oddCeilThreshold_eq_ite (m : ℕ) :
    oddCeilThreshold m = if m % 2 = 0 then m + 1 else m := by
  rw [oddCeilThreshold_def]
  split_ifs <;> omega

/-- Lower bound `m ≤ oddCeilThreshold m`. -/
theorem le_oddCeilThreshold (m : ℕ) : m ≤ oddCeilThreshold m := by
  rw [oddCeilThreshold_eq_ite]
  split_ifs <;> omega

/-- Upper bound `oddCeilThreshold m ≤ m + 1`. -/
theorem oddCeilThreshold_le_add_one (m : ℕ) : oddCeilThreshold m ≤ m + 1 := by
  rw [oddCeilThreshold_eq_ite]
  split_ifs <;> omega

/-- Monotonicity of `oddCeilThreshold`. -/
theorem oddCeilThreshold_mono : Monotone oddCeilThreshold := by
  intro a b hab
  rw [oddCeilThreshold_eq_ite, oddCeilThreshold_eq_ite]
  split_ifs <;> omega

end SequenceOps

/-! ### 3. 2-Adic Valuation and Binary Ruler Colorings -/

section RulerColoring

/-- The `2`-adic valuation $\nu_2(m)$ of a natural number (`twoVal 0 = 0`). -/
def twoVal : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then twoVal ((n + 1) / 2) + 1 else 0
termination_by n => n
decreasing_by omega

/-- Recursion equation for `twoVal` on positive naturals. -/
theorem twoVal_succ (n : ℕ) :
    twoVal (n + 1) = if (n + 1) % 2 = 0 then twoVal ((n + 1) / 2) + 1 else 0 := by
  rw [twoVal]

/-- `twoVal` at `0` equals `0`. -/
@[simp]
theorem twoVal_zero : twoVal 0 = 0 := by
  rw [twoVal]

/-- For every `m ≥ 1`, `2 ^ twoVal m` divides `m`. -/
theorem two_pow_twoVal_dvd : ∀ {m : ℕ}, 1 ≤ m → 2 ^ twoVal m ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [twoVal_succ]
    split_ifs with heven
    · have hq : 1 ≤ (n + 1) / 2 := by omega
      have hlt : (n + 1) / 2 < n + 1 := by omega
      obtain ⟨t, ht⟩ := ih ((n + 1) / 2) hlt hq
      refine ⟨t, ?_⟩
      have h2 : n + 1 = 2 * ((n + 1) / 2) := by omega
      calc n + 1 = 2 * ((n + 1) / 2) := h2
        _ = 2 * (2 ^ twoVal ((n + 1) / 2) * t) := congrArg (2 * ·) ht
        _ = 2 ^ (twoVal ((n + 1) / 2) + 1) * t := by ring
    · simp

/-- For every `m ≥ 1`, `2 ^ (twoVal m + 1)` does not divide `m`. -/
theorem not_two_pow_succ_twoVal_dvd : ∀ {m : ℕ}, 1 ≤ m → ¬ (2 ^ (twoVal m + 1) ∣ m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [twoVal_succ]
    split_ifs with heven
    · have hq : 1 ≤ (n + 1) / 2 := by omega
      have hlt : (n + 1) / 2 < n + 1 := by omega
      intro ⟨t, ht⟩
      apply ih ((n + 1) / 2) hlt hq
      refine ⟨t, ?_⟩
      have h2 : n + 1 = 2 * ((n + 1) / 2) := by omega
      have hmul : 2 * ((n + 1) / 2) = 2 * (2 ^ (twoVal ((n + 1) / 2) + 1) * t) := by
        calc 2 * ((n + 1) / 2) = n + 1 := h2.symm
          _ = 2 ^ (twoVal ((n + 1) / 2) + 1 + 1) * t := ht
          _ = 2 * (2 ^ (twoVal ((n + 1) / 2) + 1) * t) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
    · rintro ⟨t, ht⟩
      rw [zero_add, pow_one] at ht
      omega

/-- Exact modular characterization of `twoVal (i + 1)`:
`twoVal (i + 1) = j` iff `(i + 1) % 2 ^ (j + 1) = 2 ^ j`, and `r ≤ twoVal (i + 1)` iff
`(i + 1) % 2 ^ r = 0`. -/
theorem le_twoVal_iff_modEq_zero {i r : ℕ} :
    r ≤ twoVal (i + 1) ↔ (i + 1) % 2 ^ r = 0 := by
  constructor
  · intro hr
    rw [← Nat.dvd_iff_mod_eq_zero]
    exact dvd_trans (Nat.pow_dvd_pow 2 hr) (two_pow_twoVal_dvd (by omega))
  · intro hmod
    have hdvd : 2 ^ r ∣ i + 1 := Nat.dvd_iff_mod_eq_zero.mpr hmod
    by_contra! hlt
    have hpow : 2 ^ (twoVal (i + 1) + 1) ∣ 2 ^ r := Nat.pow_dvd_pow 2 hlt
    exact not_two_pow_succ_twoVal_dvd (by omega) (dvd_trans hpow hdvd)

/-- Modular congruence characterization of `twoVal (i + 1) = j`. -/
theorem twoVal_eq_iff_mod {i j : ℕ} :
    twoVal (i + 1) = j ↔ (i + 1) % 2 ^ (j + 1) = 2 ^ j := by
  constructor
  · intro hj
    have hd1 : 2 ^ j ∣ i + 1 := by
      rw [← hj]
      exact two_pow_twoVal_dvd (by omega)
    have hnd2 : ¬ (2 ^ (j + 1) ∣ i + 1) := by
      rw [← hj]
      exact not_two_pow_succ_twoVal_dvd (by omega)
    obtain ⟨t, ht⟩ := hd1
    have ht_odd : t % 2 = 1 := by
      by_contra hne
      apply hnd2
      refine ⟨t / 2, ?_⟩
      have h2t : t = 2 * (t / 2) := by omega
      calc i + 1 = 2 ^ j * t := ht
        _ = 2 ^ j * (2 * (t / 2)) := congrArg (2 ^ j * ·) h2t
        _ = 2 ^ (j + 1) * (t / 2) := by ring
    have hq : i + 1 = 2 ^ (j + 1) * (t / 2) + 2 ^ j := by
      have h2t : t = 2 * (t / 2) + 1 := by omega
      calc i + 1 = 2 ^ j * t := ht
        _ = 2 ^ j * (2 * (t / 2) + 1) := congrArg (2 ^ j * ·) h2t
        _ = 2 ^ (j + 1) * (t / 2) + 2 ^ j := by ring
    have hlt2 : 2 ^ j < 2 ^ (j + 1) := by
      rw [pow_succ']
      have hp : 0 < 2 ^ j := pow_pos (by decide) j
      omega
    rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
  · intro hmod
    have hle : j ≤ twoVal (i + 1) := by
      rw [le_twoVal_iff_modEq_zero, ← Nat.dvd_iff_mod_eq_zero]
      have hd : 2 ^ j ∣ (i + 1) % 2 ^ (j + 1) := by rw [hmod]
      have hp : 2 ^ j ∣ 2 ^ (j + 1) := ⟨2, by ring⟩
      have hdiv := Nat.div_add_mod (i + 1) (2 ^ (j + 1))
      rw [← hdiv]
      exact dvd_add (dvd_trans hp (dvd_mul_right _ _)) hd
    have hnot : ¬ (j + 1 ≤ twoVal (i + 1)) := by
      rw [le_twoVal_iff_modEq_zero, hmod]
      exact Nat.ne_of_gt (pow_pos (by decide) j)
    omega

/-- Any two distinct indices `u < v` with `twoVal (u + 1) = j = twoVal (v + 1)` satisfy
`2 ^ (j + 1) ≤ v - u`. -/
theorem two_pow_succ_le_sub_of_twoVal_eq {u v j : ℕ} (huv : u < v)
    (hu : twoVal (u + 1) = j) (hv : twoVal (v + 1) = j) :
    2 ^ (j + 1) ≤ v - u := by
  obtain ⟨p, hp⟩ : 2 ^ j ∣ u + 1 := hu ▸ two_pow_twoVal_dvd (by omega)
  obtain ⟨q, hq⟩ : 2 ^ j ∣ v + 1 := hv ▸ two_pow_twoVal_dvd (by omega)
  have hndp : ¬ (2 ^ (j + 1) ∣ u + 1) := hu ▸ not_two_pow_succ_twoVal_dvd (by omega)
  have hndq : ¬ (2 ^ (j + 1) ∣ v + 1) := hv ▸ not_two_pow_succ_twoVal_dvd (by omega)
  have hp_odd : p % 2 = 1 := by
    by_contra hne
    apply hndp
    refine ⟨p / 2, ?_⟩
    have h2p : p = 2 * (p / 2) := by omega
    calc u + 1 = 2 ^ j * p := hp
      _ = 2 ^ j * (2 * (p / 2)) := congrArg (2 ^ j * ·) h2p
      _ = 2 ^ (j + 1) * (p / 2) := by ring
  have hq_odd : q % 2 = 1 := by
    by_contra hne
    apply hndq
    refine ⟨q / 2, ?_⟩
    have h2q : q = 2 * (q / 2) := by omega
    calc v + 1 = 2 ^ j * q := hq
      _ = 2 ^ j * (2 * (q / 2)) := congrArg (2 ^ j * ·) h2q
      _ = 2 ^ (j + 1) * (q / 2) := by ring
  have hpq : p < q := by
    by_contra! hle
    have : v + 1 ≤ u + 1 := by
      rw [hp, hq]
      exact Nat.mul_le_mul_left (2 ^ j) hle
    omega
  have h2le : 2 ≤ q - p := by omega
  have hdiff : v - u = 2 ^ j * (q - p) := by
    calc v - u = (v + 1) - (u + 1) := by omega
      _ = 2 ^ j * q - 2 ^ j * p := by rw [hq, hp]
      _ = 2 ^ j * (q - p) := (Nat.mul_sub (2 ^ j) q p).symm
  rw [hdiff, pow_succ]
  exact Nat.mul_le_mul_left (2 ^ j) h2le

/-- Any two distinct indices `u < v` with `r ≤ twoVal (u + 1)` and `r ≤ twoVal (v + 1)` satisfy
`2 ^ r ≤ v - u`. -/
theorem two_pow_le_sub_of_le_twoVal {u v r : ℕ} (huv : u < v)
    (hu : r ≤ twoVal (u + 1)) (hv : r ≤ twoVal (v + 1)) :
    2 ^ r ≤ v - u := by
  have hdu : 2 ^ r ∣ u + 1 := Nat.dvd_of_mod_eq_zero (le_twoVal_iff_modEq_zero.mp hu)
  have hdv : 2 ^ r ∣ v + 1 := Nat.dvd_of_mod_eq_zero (le_twoVal_iff_modEq_zero.mp hv)
  have hdvd : 2 ^ r ∣ v - u := by
    rw [show v - u = (v + 1) - (u + 1) by omega]
    exact Nat.dvd_sub hdv hdu
  exact Nat.le_of_dvd (by omega) hdvd

/-- If `i + 1 < 2 ^ r`, then `twoVal (i + 1) < r`. -/
theorem twoVal_lt_of_lt_two_pow {i r : ℕ} (hi : i + 1 < 2 ^ r) :
    twoVal (i + 1) < r := by
  by_contra! hle
  have hd : 2 ^ r ≤ i + 1 :=
    Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (le_twoVal_iff_modEq_zero.mp hle))
  omega

/-- The binary-ruler coloring (`\label{eq:coloring}`) assigning to vertex `i` (`0`-indexed,
representing $v_{i+1}$) the color `min (k - 1) (twoVal (i + 1)) : Fin k`. -/
def rulerColor (k : ℕ) (hk : 1 ≤ k) (i : ℕ) : Fin k :=
  ⟨min (k - 1) (twoVal (i + 1)), by omega⟩

/-- Definitional expansion of `rulerColor`. -/
theorem rulerColor_def (k : ℕ) (hk : 1 ≤ k) (i : ℕ) :
    rulerColor k hk i = ⟨min (k - 1) (twoVal (i + 1)), by omega⟩ := by rfl

/-- Value of `rulerColor`. -/
@[simp, grind =]
theorem rulerColor_val (k : ℕ) (hk : 1 ≤ k) (i : ℕ) :
    (rulerColor k hk i).val = min (k - 1) (twoVal (i + 1)) := by rfl

/-- Equivalence between `rulerColor` and the modular congruences of `\label{eq:coloring}`:
`(rulerColor k hk i).val = j` iff either `j < k - 1 ∧ (i + 1) % 2 ^ (j + 1) = 2 ^ j` or
`j = k - 1 ∧ (i + 1) % 2 ^ (k - 1) = 0`. -/
theorem rulerColor_val_eq_iff {k : ℕ} (hk : 1 ≤ k) {i j : ℕ} :
    (rulerColor k hk i).val = j ↔
      (j < k - 1 ∧ (i + 1) % 2 ^ (j + 1) = 2 ^ j) ∨
        (j = k - 1 ∧ (i + 1) % 2 ^ (k - 1) = 0) := by
  rw [rulerColor_val, ← twoVal_eq_iff_mod, ← le_twoVal_iff_modEq_zero]
  omega

end RulerColoring

/-! ### 4. Path and Cycle $S$-Packing Characterization Helpers -/

section GraphHelpers

/-- On `pathGraph n`, a coloring `c : Fin n → Fin k` is an $S$-packing coloring if and only if
for all `u < v` with `c u = c v`, `S (c u).val < v.val - u.val`. -/
theorem isSPackingColoring_pathGraph_iff {n k : ℕ} {S : PackingSequence} {c : Fin n → Fin k} :
    (pathGraph n).IsSPackingColoring S c ↔
      ∀ u v : Fin n, u < v → c u = c v → S (c u).val < v.val - u.val := by
  rw [isSPackingColoring_iff_edist]
  constructor
  · intro hc u v huv heq
    have hed := hc huv.ne heq
    rw [edist_pathGraph, Nat.cast_lt] at hed
    have hlt : u.val < v.val := huv
    omega
  · intro h u v hne heq
    rw [edist_pathGraph, Nat.cast_lt]
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with huv | hvu
    · have hres := h u v huv heq
      omega
    · have hres := h v u hvu heq.symm
      rw [← heq] at hres
      omega

/-- The binary-ruler coloring `rulerColor k` is an $S$-packing `k`-coloring of `pathGraph n`
whenever `S j < 2 ^ (j + 1)` for `j + 1 < k` and `S (k - 1) < 2 ^ (k - 1)`. -/
theorem isSPackingColoring_rulerColor {n k : ℕ} (hk : 1 ≤ k) {S : PackingSequence}
    (hlt : ∀ j : ℕ, j + 1 < k → S j < 2 ^ (j + 1)) (hlast : S (k - 1) < 2 ^ (k - 1)) :
    (pathGraph n).IsSPackingColoring S (fun i : Fin n ↦ rulerColor k hk i.val) := by
  rw [isSPackingColoring_pathGraph_iff]
  intro u v huv heq
  have hval : (rulerColor k hk u.val).val = (rulerColor k hk v.val).val := congrArg Fin.val heq
  simp only [rulerColor_val] at hval ⊢
  set cu := min (k - 1) (twoVal (u.val + 1))
  by_cases hlt_k : cu < k - 1
  · have hcu : twoVal (u.val + 1) = cu := by omega
    have hcv : twoVal (v.val + 1) = cu := by omega
    have hsub := two_pow_succ_le_sub_of_twoVal_eq (Fin.lt_def.mp huv) hcu hcv
    have hs := hlt cu (by omega)
    omega
  · have hcu_eq : cu = k - 1 := by omega
    have hle_u : k - 1 ≤ twoVal (u.val + 1) := by omega
    have hle_v : k - 1 ≤ twoVal (v.val + 1) := by omega
    have hsub := two_pow_le_sub_of_le_twoVal (Fin.lt_def.mp huv) hle_u hle_v
    rw [hcu_eq]
    omega

/-- When `n < 2 ^ k` (`1 ≤ k`), the binary-ruler coloring `rulerColor k` is an $S$-packing
`k`-coloring of `pathGraph n` under the weaker assumption `∀ j < k, S j < 2 ^ (j + 1)`. -/
theorem isSPackingColoring_rulerColor_of_lt_pow {n k : ℕ} (hk : 1 ≤ k) (hn : n < 2 ^ k)
    {S : PackingSequence} (hlt : ∀ j : ℕ, j < k → S j < 2 ^ (j + 1)) :
    (pathGraph n).IsSPackingColoring S (fun i : Fin n ↦ rulerColor k hk i.val) := by
  rw [isSPackingColoring_pathGraph_iff]
  intro u v huv heq
  have hval : (rulerColor k hk u.val).val = (rulerColor k hk v.val).val := congrArg Fin.val heq
  simp only [rulerColor_val] at hval ⊢
  have hvu_lt : twoVal (u.val + 1) < k := twoVal_lt_of_lt_two_pow (by have hu := u.isLt; omega)
  have hvv_lt : twoVal (v.val + 1) < k := twoVal_lt_of_lt_two_pow (by have hv := v.isLt; omega)
  have hmu : min (k - 1) (twoVal (u.val + 1)) = twoVal (u.val + 1) := min_eq_right (by omega)
  have hmv : min (k - 1) (twoVal (v.val + 1)) = twoVal (v.val + 1) := min_eq_right (by omega)
  rw [hmu] at hval ⊢
  rw [hmv] at hval
  have hsub := two_pow_succ_le_sub_of_twoVal_eq (Fin.lt_def.mp huv) rfl hval.symm
  have hs := hlt (twoVal (u.val + 1)) hvu_lt
  omega

/-- On `cycleGraph n`, a coloring `c : Fin n → Fin k` is an $S$-packing coloring if and only if
for all `u ≠ v` with `c u = c v`, `S (c u).val < min (u - v).val (v - u).val`. -/
theorem isSPackingColoring_cycleGraph_iff {n k : ℕ} {S : PackingSequence} {c : Fin n → Fin k} :
    (cycleGraph n).IsSPackingColoring S c ↔
      ∀ u v : Fin n, u ≠ v → c u = c v → S (c u).val < min (u - v).val (v - u).val := by
  rw [isSPackingColoring_iff_edist]
  refine ⟨fun h u v hne heq ↦ ?_, fun h u v hne heq ↦ ?_⟩
  · have hed := h hne heq
    rw [edist_cycleGraph, Nat.cast_lt] at hed
    exact hed
  · rw [edist_cycleGraph, Nat.cast_lt]
    exact h u v hne heq

/-- Integer-coordinate cyclic-distance characterization on `cycleGraph n`: `c : Fin n → Fin k` is
an $S$-packing coloring iff for all `u < v` with `c u = c v`,
`S (c u).val < min (v.val - u.val) (n - (v.val - u.val))`. -/
theorem isSPackingColoring_cycleGraph_lt_iff {n k : ℕ} {S : PackingSequence}
    {c : Fin n → Fin k} :
    (cycleGraph n).IsSPackingColoring S c ↔
      ∀ u v : Fin n, u < v → c u = c v →
        S (c u).val < min (v.val - u.val) (n - (v.val - u.val)) := by
  rw [isSPackingColoring_cycleGraph_iff]
  have hdiff : ∀ {u v : Fin n}, u < v →
      min (u - v).val (v - u).val = min (v.val - u.val) (n - (v.val - u.val)) := by
    intro u v huv
    have hvu : (v - u).val = v.val - u.val := Fin.sub_val_of_le (le_of_lt huv)
    have huv_sub : (u - v).val = n - (v.val - u.val) := by
      rw [Fin.coe_sub_iff_lt.mpr huv]
      have hu := u.isLt
      have hv := v.isLt
      have hlt : u.val < v.val := huv
      omega
    rw [huv_sub, hvu, min_comm]
  constructor
  · intro hc u v huv heq
    rw [← hdiff huv]
    exact hc u v huv.ne heq
  · intro h u v hne heq
    rcases lt_or_gt_of_ne hne with huv | hvu
    · rw [hdiff huv]
      exact h u v huv heq
    · rw [min_comm, hdiff hvu]
      rw [heq]
      exact h v u hvu heq.symm

/-- For every `n : ℕ` and packing sequence `S`,
`(pathGraph n).spackingChromaticNumber S ≤ (cycleGraph n).spackingChromaticNumber S`. -/
theorem spackingChromaticNumber_pathGraph_le_cycleGraph (n : ℕ) (S : PackingSequence) :
    (pathGraph n).spackingChromaticNumber S ≤ (cycleGraph n).spackingChromaticNumber S :=
  spackingChromaticNumber_mono_of_injective_hom
    ⟨id, fun hadj ↦ pathGraph_le_cycleGraph hadj⟩ Function.injective_id S

/-- `pathGraph 0` has $S$-packing chromatic number `0`. -/
@[simp]
theorem spackingChromaticNumber_pathGraph_zero (S : PackingSequence) :
    (pathGraph 0).spackingChromaticNumber S = 0 := by
  rw [spackingChromaticNumber_eq_zero_iff]
  exact Fin.isEmpty'

/-- `pathGraph 1` has $S$-packing chromatic number `1`. -/
@[simp]
theorem spackingChromaticNumber_pathGraph_one (S : PackingSequence) :
    (pathGraph 1).spackingChromaticNumber S = 1 := by
  rw [spackingChromaticNumber_eq_one_iff]
  refine ⟨⟨0⟩, eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ ?_⟩
  rw [pathGraph_adj] at hadj
  have hu := u.isLt
  have hv := v.isLt
  omega

/-- For every packing sequence `S`, `pathGraph 2` has $S$-packing chromatic number `2`. -/
@[simp]
theorem spackingChromaticNumber_pathGraph_two (S : PackingSequence) :
    (pathGraph 2).spackingChromaticNumber S = 2 := by
  refine le_antisymm ?_ ?_
  · simpa using (pathGraph 2).spackingChromaticNumber_le_card S
  · change ((2 : ℕ) : ℕ∞) ≤ (pathGraph 2).spackingChromaticNumber S
    rw [le_spackingChromaticNumber_iff]
    intro m hm
    by_contra! hm2
    have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl
    · exact (isSPackingColorable_zero_iff.mp hm).false (0 : Fin 2)
    · have hbot : pathGraph 2 = ⊥ := isSPackingColorable_one_iff.mp hm
      have hadj : (pathGraph 2).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
      rw [hbot] at hadj
      exact hadj

end GraphHelpers

end Papers.arxiv_2604_02267
