module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Data.Nat.Zeckendorf

/-!
# Slow Fibonacci Walks, Golden Ratio Identities, and Candidate Linear System

Foundational definitions for Fibonacci walks, maximal indices, good pairs, golden-ratio
identities, fractional phases, and the candidate `2 × 2` linear system from Sections 1 and 2 of
Yaping Mao and Qinghong Zhao, *Gap spectra and densities of slow Fibonacci walks*
(`Manuscript.tex`, `arXiv:2608.19886`).

## Main declarations

* **Fibonacci walks and slow walks**: `fibWalk`, `walkMaxIndex`, `maxSlowIndex`, `IsGoodPair`,
  `exists_isGoodPair`.
* **Golden ratio identities**: `goldenRatio_eq_one_add_inv`, `goldenRatio_add_inv_eq_sqrt5`,
  `goldenRatio_mul_fib_add_fib`, `fib_sub_goldenRatio_mul_fib`,
  `goldenRatio_mul_fib_sub_fib_succ`.
* **Phase functions and candidate linear system**: `delta`, `eSeq`, `vSeq`, `aCand`, `bCand`,
  `fib_aCand_add_fib_bCand`, `fib_succ_aCand_add_fib_bCand`, `unique_cand_sol`,
  `aCand_cast_eq`, `bCand_cast_eq`, `aCand_succ`, `bCand_succ`, `aCand_add_two`, `bCand_add_two`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`):
  * Section 1 (`lines 109–113`): `fibWalk`, `walkMaxIndex`, `maxSlowIndex`, `IsGoodPair`.
  * Section 2, `\eqref{eq:fib-phi-identities}` (`lines 178–185`):
    `goldenRatio_mul_fib_add_fib`, `fib_sub_goldenRatio_mul_fib`,
    `goldenRatio_mul_fib_sub_fib_succ`, `delta`.
  * Section 2, Lemma `\label{lem:candidate}`(i) linear system (`lines 195–207`):
    `eSeq`, `vSeq`, `aCand`, `bCand`, `fib_aCand_add_fib_bCand`,
    `fib_succ_aCand_add_fib_bCand`, `unique_cand_sol`, `aCand_cast_eq`, `bCand_cast_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open scoped goldenRatio

/-! ### 1. Fibonacci walks and slow walks -/
section FibWalk

/-- Fibonacci walk with initial pair `(a₁, a₂)`: `0 ↦ 0`, `1 ↦ a₁`, `2 ↦ a₂`,
`k + 3 ↦ fibWalk a₁ a₂ (k + 1) + fibWalk a₁ a₂ (k + 2)`. -/
def fibWalk (a₁ a₂ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => ((fun p : ℕ × ℕ ↦ (p.2, p.1 + p.2))^[k] (a₁, a₂)).1

private lemma fibWalk_pair_eq (a₁ a₂ k : ℕ) :
    (fun p : ℕ × ℕ ↦ (p.2, p.1 + p.2))^[k] (a₁, a₂) =
      (fibWalk a₁ a₂ (k + 1), fibWalk a₁ a₂ (k + 2)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [fibWalk, Function.iterate_succ_apply']

/-- Explicit recursive characterization of `fibWalk`. -/
theorem fibWalk_def (a₁ a₂ n : ℕ) : fibWalk a₁ a₂ n = match n with
    | 0 => 0 | 1 => a₁ | 2 => a₂
    | k + 3 => fibWalk a₁ a₂ (k + 1) + fibWalk a₁ a₂ (k + 2) := by
  rcases n with _ | _ | _ | j <;> try rfl
  change ((fun p : ℕ × ℕ ↦ (p.2, p.1 + p.2))^[j + 2] (a₁, a₂)).1 = _
  rw [show j + 2 = (j + 1) + 1 from rfl, Function.iterate_succ_apply',
    Function.iterate_succ_apply', fibWalk_pair_eq]

@[simp] theorem fibWalk_zero (a₁ a₂ : ℕ) : fibWalk a₁ a₂ 0 = 0 := by rfl
@[simp] theorem fibWalk_one (a₁ a₂ : ℕ) : fibWalk a₁ a₂ 1 = a₁ := by rfl
@[simp] theorem fibWalk_two (a₁ a₂ : ℕ) : fibWalk a₁ a₂ 2 = a₂ := by rfl

/-- Recurrence `fibWalk a₁ a₂ (k + 2) = fibWalk a₁ a₂ k + fibWalk a₁ a₂ (k + 1)` for `1 ≤ k`. -/
theorem fibWalk_add_two {a₁ a₂ k : ℕ} (hk : 1 ≤ k) :
    fibWalk a₁ a₂ (k + 2) = fibWalk a₁ a₂ k + fibWalk a₁ a₂ (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + 1 + 2 = m + 3 by omega, fibWalk_def]

private lemma fibWalk_add_three_eq (a₁ a₂ m : ℕ) :
    fibWalk a₁ a₂ (m + 3) = a₁ * Nat.fib (m + 1) + a₂ * Nat.fib (m + 2) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [fibWalk_add_two (by decide : 1 ≤ 1)]
  | one =>
    rw [show 1 + 3 = 2 + 2 by omega, fibWalk_add_two (by decide : 1 ≤ 2),
      fibWalk_add_two (by decide : 1 ≤ 1)]
    simp [Nat.fib_add_two]; ring
  | more m ih0 ih1 =>
    have hs := fibWalk_add_two (a₁ := a₁) (a₂ := a₂) (show 1 ≤ m + 3 by omega)
    have hf3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have hf4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    rw [show m + 2 + 3 = m + 3 + 2 by omega, hs, show m + 3 + 1 = m + 1 + 3 by omega, ih0, ih1,
      show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega,
      show m + 2 + 1 = m + 3 by omega, show m + 2 + 2 = m + 4 by omega, hf4, hf3]; ring

/-- Linear formula `fibWalk a₁ a₂ k = a₁ * F_{k - 2} + a₂ * F_{k - 1}` for `3 ≤ k`. -/
theorem fibWalk_eq_fib_linear {a₁ a₂ k : ℕ} (hk : 3 ≤ k) :
    fibWalk a₁ a₂ k = a₁ * Nat.fib (k - 2) + a₂ * Nat.fib (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.add_sub_cancel] using fibWalk_add_three_eq a₁ a₂ m

@[simp] theorem fibWalk_one_one (k : ℕ) : fibWalk 1 1 k = Nat.fib k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    cases k with
    | zero => rfl
    | succ m =>
      rw [show m + 1 + 2 = (m + 1) + 2 by rfl, fibWalk_add_two (by omega), ih0, ih1]
      conv_rhs => rw [Nat.fib_add_two]

/-- Every positive-index term of a positive Fibonacci walk is at least `1`. -/
theorem one_le_fibWalk {a₁ a₂ k : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hk : 1 ≤ k) :
    1 ≤ fibWalk a₁ a₂ k := by
  rcases lt_or_ge k 3 with hk3 | hk3
  · interval_cases k <;> simpa
  · rw [fibWalk_eq_fib_linear hk3]
    have := Nat.fib_pos.mpr (show 0 < k - 1 by omega); nlinarith

/-- A positive Fibonacci walk is strictly monotone on indices `k ≥ 2`. -/
theorem fibWalk_strictMonoOn {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    StrictMonoOn (fibWalk a₁ a₂) (Set.Ici 2) := by
  have hm : StrictMono (fun m ↦ fibWalk a₁ a₂ (m + 2)) := strictMono_nat_of_lt_succ fun m ↦ by
    have h1 := fibWalk_add_two (a₁ := a₁) (a₂ := a₂) (show 1 ≤ m + 1 by omega)
    rw [show m + 1 + 1 = m + 2 by omega] at h1
    have := one_le_fibWalk ha₁ ha₂ (show 1 ≤ m + 1 by omega); omega
  intro a ha b hb hab
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  exact hm (by omega)

/-- Any positive index `s` hitting `n` on a positive Fibonacci walk satisfies `s ≤ n + 2`. -/
theorem le_add_two_of_fibWalk_eq {a₁ a₂ s n : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hs : 1 ≤ s) (h : fibWalk a₁ a₂ s = n) : s ≤ n + 2 := by
  rcases lt_or_ge s 3 with hs3 | hs3
  · omega
  · have hlin := fibWalk_eq_fib_linear (a₁ := a₁) (a₂ := a₂) hs3
    have hfib : Nat.fib s ≤ n := by
      rw [← h, hlin, show s = (s - 2) + 2 by omega, Nat.fib_add_two,
        show s - 2 + 2 - 2 = s - 2 by omega, show s - 2 + 2 - 1 = s - 2 + 1 by omega]
      exact add_le_add (Nat.le_mul_of_pos_left _ ha₁) (Nat.le_mul_of_pos_left _ ha₂)
    have := Nat.le_fib_add_one s; omega

/-- Largest index `s ≥ 1` where `fibWalk a₁ a₂ s = n`, or `⊥` if none exists or unbounded. -/
noncomputable def walkMaxIndex (n a₁ a₂ : ℕ) : WithBot ℕ :=
  @ite _ ({s | 1 ≤ s ∧ fibWalk a₁ a₂ s = n}.Nonempty ∧
      BddAbove {s | 1 ≤ s ∧ fibWalk a₁ a₂ s = n})
    (Classical.propDecidable _) (↑(sSup {s | 1 ≤ s ∧ fibWalk a₁ a₂ s = n})) ⊥

theorem walkMaxIndex_def (n a₁ a₂ : ℕ) :
    walkMaxIndex n a₁ a₂ = @ite _ ({s | 1 ≤ s ∧ fibWalk a₁ a₂ s = n}.Nonempty ∧
      BddAbove {s | 1 ≤ s ∧ fibWalk a₁ a₂ s = n})
      (Classical.propDecidable _) (↑(sSup {s | 1 ≤ s ∧ fibWalk a₁ a₂ s = n})) ⊥ := by rfl

private lemma bddAbove_fibWalk_eq {a₁ a₂ n : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    BddAbove {s | 1 ≤ s ∧ fibWalk a₁ a₂ s = n} :=
  ⟨n + 2, fun _ ⟨hs, h⟩ ↦ le_add_two_of_fibWalk_eq ha₁ ha₂ hs h⟩

/-- `walkMaxIndex n a₁ a₂ = ⊥` iff `n` never appears at `s ≥ 1`. -/
theorem walkMaxIndex_eq_bot_iff {n a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    walkMaxIndex n a₁ a₂ = ⊥ ↔ ∀ s ≥ 1, fibWalk a₁ a₂ s ≠ n := by
  have hbdd := bddAbove_fibWalk_eq (n := n) ha₁ ha₂; rw [walkMaxIndex_def]; split_ifs with h
  · constructor
    · intro hc; cases hc
    · intro hn; obtain ⟨s, hs1, hs2⟩ := h.1; exact absurd hs2 (hn s hs1)
  · exact ⟨fun _ s hs hsn ↦ h ⟨⟨s, hs, hsn⟩, hbdd⟩, fun _ ↦ rfl⟩

/-- If a positive Fibonacci walk hits `n` at `s ≥ 2`, then `walkMaxIndex n a₁ a₂ = ↑s`. -/
theorem walkMaxIndex_eq_of_two_le {n a₁ a₂ s : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hs : 2 ≤ s) (h : fibWalk a₁ a₂ s = n) : walkMaxIndex n a₁ a₂ = ↑s := by
  have hne : {k | 1 ≤ k ∧ fibWalk a₁ a₂ k = n}.Nonempty := ⟨s, by omega, h⟩
  have hbdd := bddAbove_fibWalk_eq (n := n) ha₁ ha₂; rw [walkMaxIndex_def]; split_ifs with hc
  · congr 1
    refine le_antisymm (csSup_le hne fun k ⟨_, hkh⟩ ↦ ?_) (le_csSup hbdd ⟨by omega, h⟩)
    by_contra hgt
    have hlt : fibWalk a₁ a₂ s < fibWalk a₁ a₂ k :=
      fibWalk_strictMonoOn ha₁ ha₂ hs (show 2 ≤ k by omega) (by omega)
    rw [h, hkh] at hlt; exact lt_irrefl _ hlt
  · exact absurd ⟨hne, hbdd⟩ hc

/-- Maximality properties extracted from `walkMaxIndex n a₁ a₂ = ↑s`. -/
theorem fibWalk_of_walkMaxIndex_eq_coe {n a₁ a₂ s : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (h : walkMaxIndex n a₁ a₂ = ↑s) :
    1 ≤ s ∧ fibWalk a₁ a₂ s = n ∧ ∀ k ≥ 1, fibWalk a₁ a₂ k = n → k ≤ s := by
  have hbdd := bddAbove_fibWalk_eq (n := n) ha₁ ha₂; rw [walkMaxIndex_def] at h
  split_ifs at h with hne
  · have hs_eq : sSup {k | 1 ≤ k ∧ fibWalk a₁ a₂ k = n} = s := WithBot.coe_injective h
    have hmem : s ∈ {k | 1 ≤ k ∧ fibWalk a₁ a₂ k = n} := hs_eq ▸ Nat.sSup_mem hne.1 hbdd
    exact ⟨hmem.1, hmem.2, fun k hk1 hkh ↦ hs_eq ▸ le_csSup hbdd ⟨hk1, hkh⟩⟩
  · cases h

/-- Maximum slow Fibonacci walk index `s(n) = max_{a₁, a₂ ≥ 1} s(n; a₁, a₂)`. -/
noncomputable def maxSlowIndex (n : ℕ) : ℕ :=
  sSup {s : ℕ | ∃ a₁ a₂, 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ walkMaxIndex n a₁ a₂ = ↑s}

theorem maxSlowIndex_def (n : ℕ) :
    maxSlowIndex n = sSup {s : ℕ | ∃ a₁ a₂, 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ walkMaxIndex n a₁ a₂ = ↑s} := by
  rfl

private lemma bddAbove_maxSlowIndex (n : ℕ) :
    BddAbove {s : ℕ | ∃ a₁ a₂, 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ walkMaxIndex n a₁ a₂ = ↑s} :=
  ⟨n + 2, fun _ ⟨_, _, ha₁, ha₂, hs⟩ ↦
    let h := fibWalk_of_walkMaxIndex_eq_coe ha₁ ha₂ hs
    le_add_two_of_fibWalk_eq ha₁ ha₂ h.1 h.2.1⟩

/-- Upper bound `walkMaxIndex n a₁ a₂ ≤ ↑(maxSlowIndex n)`. -/
theorem walkMaxIndex_le_maxSlowIndex {n a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    walkMaxIndex n a₁ a₂ ≤ ↑(maxSlowIndex n) := by
  rcases eq_or_ne (walkMaxIndex n a₁ a₂) ⊥ with hbot | hne
  · simp [hbot]
  · obtain ⟨s, hs⟩ := WithBot.ne_bot_iff_exists.mp hne; rw [← hs]
    exact WithBot.coe_le_coe.mpr
      (le_csSup (bddAbove_maxSlowIndex n) ⟨a₁, a₂, ha₁, ha₂, hs.symm⟩)

/-- A pair `(a₁, a₂)` is `n`-good if `a₁, a₂ ≥ 1` and `s(n; a₁, a₂) = s(n)`. -/
def IsGoodPair (n a₁ a₂ : ℕ) : Prop :=
  1 ≤ a₁ ∧ 1 ≤ a₂ ∧ walkMaxIndex n a₁ a₂ = ↑(maxSlowIndex n)

@[simp] theorem isGoodPair_iff {n a₁ a₂ : ℕ} :
    IsGoodPair n a₁ a₂ ↔ 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ walkMaxIndex n a₁ a₂ = ↑(maxSlowIndex n) := by rfl

/-- Every positive integer `n ≥ 1` admits at least one `n`-good pair. -/
theorem exists_isGoodPair {n : ℕ} (hn : 1 ≤ n) : ∃ a₁ a₂, IsGoodPair n a₁ a₂ := by
  have hne : {s : ℕ | ∃ a₁ a₂, 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ walkMaxIndex n a₁ a₂ = ↑s}.Nonempty :=
    ⟨2, 1, n, le_rfl, hn, walkMaxIndex_eq_of_two_le le_rfl hn le_rfl (fibWalk_two 1 n)⟩
  obtain ⟨a₁, a₂, ha₁, ha₂, h⟩ := Nat.sSup_mem hne (bddAbove_maxSlowIndex n)
  exact ⟨a₁, a₂, ha₁, ha₂, h⟩

end FibWalk

/-! ### 2. Golden ratio and Fibonacci identities -/
section GoldenIdentities

/-- Golden ratio reciprocal identity `φ = 1 + φ⁻¹`. -/
theorem goldenRatio_eq_one_add_inv : Real.goldenRatio = 1 + Real.goldenRatio⁻¹ :=
  mul_left_cancel₀ Real.goldenRatio_ne_zero (calc
    φ * φ = φ ^ 2 := by ring
    _ = φ + 1 := Real.goldenRatio_sq
    _ = φ * (1 + φ⁻¹) := by rw [mul_add, mul_one, mul_inv_cancel₀ Real.goldenRatio_ne_zero])

/-- Golden ratio sum identity `φ + φ⁻¹ = √5`. -/
theorem goldenRatio_add_inv_eq_sqrt5 : Real.goldenRatio + Real.goldenRatio⁻¹ = √5 := by
  have h1 := Real.goldenRatio_sub_goldenConj
  rw [show ψ = -(φ⁻¹) from by rw [Real.inv_goldenRatio, neg_neg]] at h1; linarith

/-- For `1 ≤ s`, `φ * F_s + F_{s - 1} = φ ^ s`. -/
theorem goldenRatio_mul_fib_add_fib {s : ℕ} (hs : 1 ≤ s) :
    Real.goldenRatio * (Nat.fib s : ℝ) + (Nat.fib (s - 1) : ℝ) = Real.goldenRatio ^ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simpa [Nat.add_sub_cancel] using Real.goldenRatio_mul_fib_succ_add_fib k

/-- For `1 ≤ s`, `F_s - φ * F_{s - 1} = (-1) ^ (s + 1) * φ ^ (1 - s)`. -/
theorem fib_sub_goldenRatio_mul_fib {s : ℕ} (hs : 1 ≤ s) :
    (Nat.fib s : ℝ) - Real.goldenRatio * (Nat.fib (s - 1) : ℝ) =
      (-1 : ℝ) ^ (s + 1) * Real.goldenRatio ^ (1 - (s : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hp : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by rw [pow_succ, pow_succ]; ring
  rw [Nat.add_sub_cancel, Real.fib_succ_sub_goldenRatio_mul_fib k,
    show ψ = -(φ⁻¹) from by rw [Real.inv_goldenRatio, neg_neg],
    show (-(φ⁻¹)) ^ k = (-1 : ℝ) ^ k * (φ⁻¹) ^ k by ring,
    show (1 - ((k + 1 : ℕ) : ℤ)) = -(k : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow, hp]

/-- For every `s : ℕ`, `φ * F_s - F_{s + 1} = (-1) ^ (s + 1) * φ ^ (-s)`. -/
theorem goldenRatio_mul_fib_sub_fib_succ (s : ℕ) :
    Real.goldenRatio * (Nat.fib s : ℝ) - (Nat.fib (s + 1) : ℝ) =
      (-1 : ℝ) ^ (s + 1) * Real.goldenRatio ^ (-(s : ℤ)) := by
  have h2 : φ * (Nat.fib s : ℝ) - (Nat.fib (s + 1) : ℝ) = -(ψ ^ s) := by
    linarith [Real.fib_succ_sub_goldenRatio_mul_fib s]
  rw [h2, show ψ = -(φ⁻¹) from by rw [Real.inv_goldenRatio, neg_neg],
    show -((-(φ⁻¹)) ^ s) = (-1 : ℝ) ^ (s + 1) * (φ⁻¹) ^ s by rw [pow_succ]; ring,
    zpow_neg, zpow_natCast, ← inv_pow]

end GoldenIdentities

/-! ### 3. Phase functions and candidate linear system -/
section PhaseAndCandidate

/-- Phase function `δ_n = {φ n}` for `n : ℕ`. -/
noncomputable def delta (n : ℕ) : ℝ := Int.fract (Real.goldenRatio * n)

theorem delta_def (n : ℕ) : delta n = Int.fract (Real.goldenRatio * n) := by rfl

@[simp] theorem delta_zero : delta 0 = 0 := by simp [delta_def]

/-- Nonnegativity `0 ≤ δ_n`. -/
theorem delta_nonneg (n : ℕ) : 0 ≤ delta n := Int.fract_nonneg _

/-- Strict upper bound `δ_n < 1`. -/
theorem delta_lt_one (n : ℕ) : delta n < 1 := Int.fract_lt_one _

/-- Alternative expression `δ_n = {φ⁻¹ n}`. -/
theorem delta_eq_fract_inv (n : ℕ) : delta n = Int.fract (Real.goldenRatio⁻¹ * n) := by
  conv_lhs => rw [delta_def, goldenRatio_eq_one_add_inv]
  rw [add_mul, one_mul, show (n : ℝ) + φ⁻¹ * n = φ⁻¹ * n + (n : ℕ) by ring,
    Int.fract_add_natCast]

private lemma goldenRatio_mul_nat_not_int {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio * (n : ℝ) ∉ Set.range Int.cast := by
  rintro ⟨z, hz⟩; apply Real.goldenRatio_irrational; refine ⟨(z : ℚ) / n, ?_⟩
  push_cast; rw [hz, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Positivity `0 < δ_n` for `1 ≤ n`. -/
theorem delta_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 0 < delta n :=
  lt_of_le_of_ne (delta_nonneg n) (Ne.symm <| by
    rw [delta_def, ne_eq, Int.fract_eq_zero_iff]; exact goldenRatio_mul_nat_not_int hn)

/-- Shift identity `δ_m = {δ_n + φ⁻¹ h}` for `(m : ℤ) = n + h`. -/
theorem delta_add_int {n m : ℕ} {h : ℤ} (hm : (m : ℤ) = n + h) :
    delta m = Int.fract (delta n + Real.goldenRatio⁻¹ * h) := by
  have hcast : (m : ℝ) = (n : ℝ) + (h : ℝ) := by exact_mod_cast hm
  have hfract : φ⁻¹ * n = ⌊φ⁻¹ * n⌋ + delta n := by rw [delta_eq_fract_inv, Int.fract]; ring
  rw [delta_eq_fract_inv, hcast, mul_add, hfract,
    show (⌊φ⁻¹ * n⌋ : ℝ) + delta n + φ⁻¹ * h = (delta n + φ⁻¹ * h) + (⌊φ⁻¹ * n⌋ : ℤ) by ring,
    Int.fract_add_intCast]

/-- Shift identity `δ_{n + h} = {δ_n + φ⁻¹ h}` for `h : ℕ`. -/
theorem delta_add_nat (n h : ℕ) :
    delta (n + h) = Int.fract (delta n + Real.goldenRatio⁻¹ * h) := by
  simpa using delta_add_int (n := n) (m := n + h) (h := h) (by push_cast; ring)

/-- Parity-alternating phase sequence `e_s(n) = {(-1)^s φ n}`. -/
noncomputable def eSeq (s n : ℕ) : ℝ := Int.fract ((-1 : ℝ) ^ s * Real.goldenRatio * n)

theorem eSeq_def (s n : ℕ) :
    eSeq s n = Int.fract ((-1 : ℝ) ^ s * Real.goldenRatio * n) := by rfl

/-- Even-parity phase `e_s(n) = δ_n`. -/
theorem eSeq_even {s : ℕ} (hs : Even s) (n : ℕ) : eSeq s n = delta n := by
  simp [eSeq_def, delta_def, hs.neg_one_pow]

/-- Odd-parity phase `e_s(n) = 1 - δ_n` for `1 ≤ n`. -/
theorem eSeq_odd {s n : ℕ} (hs : Odd s) (hn : 1 ≤ n) : eSeq s n = 1 - delta n := by
  rw [eSeq_def, hs.neg_one_pow, neg_one_mul, neg_mul, Int.fract_neg, delta_def]
  simp [show Int.fract (φ * n) ≠ 0 from (delta_pos_of_pos hn).ne']

/-- Nonnegativity `0 ≤ e_s(n)`. -/
theorem eSeq_nonneg (s n : ℕ) : 0 ≤ eSeq s n := Int.fract_nonneg _

/-- Strict upper bound `e_s(n) < 1`. -/
theorem eSeq_lt_one (s n : ℕ) : eSeq s n < 1 := Int.fract_lt_one _

/-- Positivity `0 < e_s(n)` for `1 ≤ n`. -/
theorem eSeq_pos_of_pos (s : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < eSeq s n := by
  rcases Nat.even_or_odd s with hs | hs
  · rw [eSeq_even hs]; exact delta_pos_of_pos hn
  · rw [eSeq_odd hs hn]; linarith [delta_lt_one n]

@[simp] theorem eSeq_add_two (s n : ℕ) : eSeq (s + 2) n = eSeq s n := by simp [eSeq_def, pow_add]

/-- Complement relation `e_{s + 1}(n) = 1 - e_s(n)` for `1 ≤ n`. -/
theorem eSeq_succ (s : ℕ) {n : ℕ} (hn : 1 ≤ n) : eSeq (s + 1) n = 1 - eSeq s n := by
  rcases Nat.even_or_odd s with hs | hs
  · rw [eSeq_even hs, eSeq_odd hs.add_one hn]
  · rw [eSeq_odd hs hn, eSeq_even hs.add_one]; ring

/-- Integer approximation `v_s(n)`: `⌊φ n⌋` for even `s` and `⌈φ n⌉` for odd `s`. -/
noncomputable def vSeq (s n : ℕ) : ℤ :=
  if Even s then ⌊Real.goldenRatio * n⌋ else ⌈Real.goldenRatio * n⌉

theorem vSeq_def (s n : ℕ) :
    vSeq s n = if Even s then ⌊Real.goldenRatio * n⌋ else ⌈Real.goldenRatio * n⌉ := by rfl

/-- Real identity `(v_s(n) : ℝ) = φ n + (-1)^(s + 1) * e_s(n)`. -/
theorem vSeq_eq_real (s n : ℕ) :
    (vSeq s n : ℝ) = Real.goldenRatio * n + (-1 : ℝ) ^ (s + 1) * eSeq s n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [vSeq_def, eSeq_def]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0; rw [vSeq_def]; split_ifs with he
    · rw [eSeq_even he, he.add_one.neg_one_pow, neg_one_mul, delta_def, Int.fract]; ring
    · have ho := Nat.not_even_iff_odd.mp he
      rw [eSeq_odd ho hn, ho.add_one.neg_one_pow, one_mul,
        Int.ceil_eq_add_one_sub_fract (delta_pos_of_pos hn).ne', delta_def]; ring

/-- Parity step identity `v_{s + 1}(n) = v_s(n) + (-1)^s` for `1 ≤ n`. -/
theorem vSeq_add_one (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    vSeq (s + 1) n = vSeq s n + (-1 : ℤ) ^ s := by
  have hceil : ⌈φ * n⌉ = ⌊φ * n⌋ + 1 :=
    (Int.ceil_eq_floor_add_one_iff_notMem _).mpr (goldenRatio_mul_nat_not_int hn)
  rw [vSeq_def, vSeq_def]; rcases Nat.even_or_odd s with hs | hs
  · simp only [hs, ↓reduceIte, Nat.not_even_iff_odd.mpr hs.add_one, hs.neg_one_pow, hceil]
  · simp only [hs.add_one, ↓reduceIte, Nat.not_even_iff_odd.mpr hs, hs.neg_one_pow, hceil]; ring

/-- First candidate coefficient `a_s(n)` solving the canonical `2 × 2` linear system. -/
noncomputable def aCand (s n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (s + 1) * ((Nat.fib s : ℤ) * n - Nat.fib (s - 1) * vSeq s n)

theorem aCand_def (s n : ℕ) :
    aCand s n = (-1 : ℤ) ^ (s + 1) * ((Nat.fib s : ℤ) * n - Nat.fib (s - 1) * vSeq s n) := by
  rfl

/-- Second candidate coefficient `b_s(n)` solving the canonical `2 × 2` linear system. -/
noncomputable def bCand (s n : ℕ) : ℤ :=
  (-1 : ℤ) ^ s * ((Nat.fib (s + 1) : ℤ) * n - Nat.fib s * vSeq s n)

theorem bCand_def (s n : ℕ) :
    bCand s n = (-1 : ℤ) ^ s * ((Nat.fib (s + 1) : ℤ) * n - Nat.fib s * vSeq s n) := by rfl

private lemma cassini_neg_eq {s : ℕ} (hs : 1 ≤ s) :
    (Nat.fib s : ℤ) ^ 2 - Nat.fib (s - 1) * Nat.fib (s + 1) = (-1 : ℤ) ^ (s + 1) := by
  calc _ = -((Nat.fib (s + 1) : ℤ) * Nat.fib (s - 1) - (Nat.fib s : ℤ) ^ 2) := by ring
    _ = -((-1 : ℤ) ^ s) := by rw [Nat.fib_add_one_mul_fib_sub_one_sub_sq hs]
    _ = (-1 : ℤ) ^ (s + 1) := by rw [pow_succ]; ring

private lemma neg_one_pow_sq_int (k : ℕ) : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- First system equation: `F_s * a_s(n) + F_{s - 1} * b_s(n) = n` for `1 ≤ s`. -/
theorem fib_aCand_add_fib_bCand {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (Nat.fib s : ℤ) * aCand s n + (Nat.fib (s - 1) : ℤ) * bCand s n = n := by
  rw [aCand_def, bCand_def, pow_succ (-1 : ℤ) s]
  calc _ = (-1 : ℤ) ^ (s + 1) *
        ((Nat.fib s : ℤ) ^ 2 - Nat.fib (s - 1) * Nat.fib (s + 1)) * n := by
        rw [pow_succ]; ring
    _ = ((-1 : ℤ) ^ (s + 1)) ^ 2 * n := by rw [cassini_neg_eq hs]; ring
    _ = n := by rw [neg_one_pow_sq_int, one_mul]

/-- Second system equation: `F_{s + 1} * a_s(n) + F_s * b_s(n) = v_s(n)` for `1 ≤ s`. -/
theorem fib_succ_aCand_add_fib_bCand {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (Nat.fib (s + 1) : ℤ) * aCand s n + (Nat.fib s : ℤ) * bCand s n = vSeq s n := by
  rw [aCand_def, bCand_def]
  calc _ = (-1 : ℤ) ^ (s + 1) *
          ((Nat.fib s : ℤ) ^ 2 - Nat.fib (s - 1) * Nat.fib (s + 1)) * vSeq s n := by
        rw [pow_succ]; ring
    _ = ((-1 : ℤ) ^ (s + 1)) ^ 2 * vSeq s n := by rw [cassini_neg_eq hs]; ring
    _ = vSeq s n := by rw [neg_one_pow_sq_int, one_mul]

/-- Uniqueness of integer solutions `(a, b)` to the `2 × 2` candidate system for `1 ≤ s`. -/
theorem unique_cand_sol {s : ℕ} (hs : 1 ≤ s) {n : ℕ} {a b : ℤ}
    (h1 : (Nat.fib s : ℤ) * a + (Nat.fib (s - 1) : ℤ) * b = n)
    (h2 : (Nat.fib (s + 1) : ℤ) * a + (Nat.fib s : ℤ) * b = vSeq s n) :
    a = aCand s n ∧ b = bCand s n := by
  have hcass := cassini_neg_eq hs; have hsq := neg_one_pow_sq_int (s + 1)
  have ha : (-1 : ℤ) ^ (s + 1) * a = (Nat.fib s : ℤ) * n - Nat.fib (s - 1) * vSeq s n := by
    rw [← h1, ← h2, ← hcass]; ring
  have hb : (-1 : ℤ) ^ (s + 1) * b = -((Nat.fib (s + 1) : ℤ) * n - Nat.fib s * vSeq s n) := by
    rw [← h1, ← h2, ← hcass]; ring
  exact ⟨by rw [← one_mul a, ← hsq, sq, mul_assoc, ha, aCand_def],
    by rw [← one_mul b, ← hsq, sq, mul_assoc, hb, bCand_def, pow_succ]; ring⟩

/-- Real formula `a_s(n) = φ ^ (1 - s) * n - F_{s - 1} * e_s(n)` for `1 ≤ s`. -/
theorem aCand_cast_eq {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (aCand s n : ℝ) =
      Real.goldenRatio ^ (1 - (s : ℤ)) * n - (Nat.fib (s - 1) : ℝ) * eSeq s n := by
  have hsq : ((-1 : ℝ) ^ (s + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [aCand_def]; push_cast; rw [vSeq_eq_real]
  calc _ = (-1 : ℝ) ^ (s + 1) * ((Nat.fib s : ℝ) - φ * Nat.fib (s - 1)) * n -
          ((-1 : ℝ) ^ (s + 1)) ^ 2 * (Nat.fib (s - 1) : ℝ) * eSeq s n := by ring
    _ = φ ^ (1 - (s : ℤ)) * n - (Nat.fib (s - 1) : ℝ) * eSeq s n := by
        rw [fib_sub_goldenRatio_mul_fib hs, ← mul_assoc, ← sq, hsq, one_mul]; ring_nf

/-- Real formula `b_s(n) = φ ^ (-s) * n + F_s * e_s(n)`. -/
theorem bCand_cast_eq (s n : ℕ) :
    (bCand s n : ℝ) = Real.goldenRatio ^ (-(s : ℤ)) * n + (Nat.fib s : ℝ) * eSeq s n := by
  have hsq : ((-1 : ℝ) ^ (s + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [bCand_def]; push_cast; rw [vSeq_eq_real]
  calc _ = (-1 : ℝ) ^ (s + 1) * (φ * (Nat.fib s : ℝ) - Nat.fib (s + 1)) * n +
          ((-1 : ℝ) ^ (s + 1)) ^ 2 * (Nat.fib s : ℝ) * eSeq s n := by rw [pow_succ]; ring
    _ = φ ^ (-(s : ℤ)) * n + (Nat.fib s : ℝ) * eSeq s n := by
        rw [goldenRatio_mul_fib_sub_fib_succ, ← mul_assoc, ← sq, hsq, one_mul]; ring_nf

/-- Identity `φ * b_s(n) - a_s(n) = φ ^ s * e_s(n)` for `1 ≤ s`. -/
theorem phi_mul_bCand_sub_aCand {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    Real.goldenRatio * (bCand s n : ℝ) - aCand s n = Real.goldenRatio ^ s * eSeq s n := by
  have hpow : φ * φ ^ (-(s : ℤ)) = φ ^ (1 - (s : ℤ)) := by
    rw [show (1 - (s : ℤ)) = 1 + -(s : ℤ) by ring, zpow_add₀ Real.goldenRatio_ne_zero, zpow_one]
  rw [aCand_cast_eq hs n, bCand_cast_eq s n]
  calc _ = (φ * φ ^ (-(s : ℤ)) - φ ^ (1 - (s : ℤ))) * n +
          (φ * Nat.fib s + Nat.fib (s - 1)) * eSeq s n := by ring
    _ = φ ^ s * eSeq s n := by
        rw [hpow, sub_self, zero_mul, zero_add, goldenRatio_mul_fib_add_fib hs]

/-- Index shift `a_{s + 1}(n) = b_s(n) - F_s` for `1 ≤ n`. -/
theorem aCand_succ (s : ℕ) {n : ℕ} (hn : 1 ≤ n) : aCand (s + 1) n = bCand s n - Nat.fib s := by
  rw [aCand_def, bCand_def, Nat.add_sub_cancel, vSeq_add_one s hn]
  calc _ = (-1 : ℤ) ^ s * ((Nat.fib (s + 1) : ℤ) * n - Nat.fib s * vSeq s n) -
          ((-1 : ℤ) ^ s) ^ 2 * Nat.fib s := by rw [pow_add (-1 : ℤ) s 2]; norm_num; ring
    _ = _ := by rw [neg_one_pow_sq_int, one_mul]

/-- Index shift `b_{s + 1}(n) = a_s(n) - b_s(n) + F_{s + 1}` for `1 ≤ s`, `1 ≤ n`. -/
theorem bCand_succ {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    bCand (s + 1) n = aCand s n - bCand s n + Nat.fib (s + 1) := by
  have hf1 : (Nat.fib (s + 2) : ℤ) = Nat.fib s + Nat.fib (s + 1) := by
    exact_mod_cast Nat.fib_add_two
  have hf2 : (Nat.fib (s + 1) : ℤ) = Nat.fib (s - 1) + Nat.fib s := by
    exact_mod_cast Nat.fib_add_one (by omega)
  rw [bCand_def, aCand_def, bCand_def, vSeq_add_one s hn, hf1, hf2]
  calc _ = (-1 : ℤ) ^ (s + 1) * ((Nat.fib s : ℤ) * n - Nat.fib (s - 1) * vSeq s n) -
          (-1 : ℤ) ^ s * (((Nat.fib (s - 1) : ℤ) + Nat.fib s) * n - Nat.fib s * vSeq s n) +
          ((-1 : ℤ) ^ s) ^ 2 * (Nat.fib (s - 1) + Nat.fib s) := by rw [pow_succ]; ring
    _ = _ := by rw [neg_one_pow_sq_int, one_mul]

/-- Two-step shift `a_{s + 2}(n) = a_s(n) - b_s(n)` for `1 ≤ s`, `1 ≤ n`. -/
theorem aCand_add_two {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    aCand (s + 2) n = aCand s n - bCand s n := by
  rw [show s + 2 = s + 1 + 1 from rfl, aCand_succ (s + 1) hn, bCand_succ hs hn]; ring

/-- Two-step shift `b_{s + 2}(n) = 2 * b_s(n) - a_s(n)` for `1 ≤ s`, `1 ≤ n`. -/
theorem bCand_add_two {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    bCand (s + 2) n = 2 * bCand s n - aCand s n := by
  rw [show s + 2 = s + 1 + 1 from rfl, bCand_succ (by omega) hn, aCand_succ s hn,
    bCand_succ hs hn, Nat.fib_add_two]; push_cast; ring

end PhaseAndCandidate

end Papers.arxiv_2608_19886
