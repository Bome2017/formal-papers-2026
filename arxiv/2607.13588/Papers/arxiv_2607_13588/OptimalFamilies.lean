module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Optimal Non-Binary
   Single-Track Gray Code", arXiv:2607.13588 (v1), https://arxiv.org/abs/2607.13588v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13588.RecursiveConstruction
public import Papers.arxiv_2607_13588.SeedTernary
public import Papers.arxiv_2607_13588.ExamplesAndDiff

/-!
# Infinite Families of Optimal Non-Binary Single-Track Gray Codes

This module combines the odd-prime recursive seed-lifting step
(`exists_recursiveSeedArrangement_succ`) with the concrete `p = 3` (`729`-word period-`27`) and
`p = 5` (`125`-word period-`25`) recursive seed bases to derive the main infinite families of
full-period single-track Gray codes over `ZMod 3` and `ZMod 5`, as well as the conditional odd-prime
family for `p ≥ 5` from a `t = 2` seed, for Tuvi Etzion, *"Optimal Non-Binary Single-Track Gray
Code"* (`arXiv:2607.13588v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_13588.exists_recursiveSeedArrangement_ge_of_seed`,
  `Papers.arxiv_2607_13588.exists_recursiveSeedArrangement_prime_ge_five_of_seed`,
  `Papers.arxiv_2607_13588.exists_initialSDSArrangement_P1_P2_of_seed`,
  `Papers.arxiv_2607_13588.exists_fullPeriod_stgc_prime_of_seed`,
  `Papers.arxiv_2607_13588.exists_fullPeriod_stgc_prime_ge_five_of_seed`:
  general inductive propagation of recursive seed arrangements, `(P1)`/`(P2)` initial SDS
  arrangements, and full-period length-`p ^ k` STGCs for any odd prime seed (`p ≥ 5` from `t = 2`,
  or `p ≥ 3` from `4 ≤ p ^ (t₀ - 1)`).
* `Papers.arxiv_2607_13588.exists_recursiveSeedArrangement_three_ge_three`,
  `Papers.arxiv_2607_13588.exists_initialSDSArrangement_P1_P2_three`,
  `Papers.arxiv_2607_13588.exists_fullPeriod_stgc_three`:
  infinite ternary family of length-`3 ^ k`, period-`3 ^ (3 ^ k)` full-period STGCs (`k ≥ 1`).
* `Papers.arxiv_2607_13588.exists_recursiveSeedArrangement_five_ge_two`,
  `Papers.arxiv_2607_13588.exists_initialSDSArrangement_P1_P2_five`,
  `Papers.arxiv_2607_13588.exists_fullPeriod_stgc_five`:
  infinite quinary family of length-`5 ^ k`, period-`5 ^ (5 ^ k)` full-period STGCs (`k ≥ 1`).

## Source correspondence

* Abstract (`STGC_NoBin.tex:218–221`), `\label{sec:recursive}`
  (`STGC_NoBin.tex:1063–1065`), `\label{sec:conclude}` (`STGC_NoBin.tex:1070–1075`), and
  Appendices `\label{sec:seed_p3}`, `\label{sec:seed_p5}` —
  `exists_fullPeriod_stgc_three`, `exists_fullPeriod_stgc_five`, and
  `exists_fullPeriod_stgc_prime_ge_five_of_seed`.
-/

public section

namespace Papers.arxiv_2607_13588

open InformationTheory.Coding

section GeneralSeedPropagation

private lemma isFullPeriodSingleTrackGrayCode_cast {α : Type*} [Fintype α]
    {P₁ P₂ n₁ n₂ : ℕ} (hP : P₁ = P₂) (hn : n₁ = n₂) {W : Fin P₁ → Fin n₁ → α}
    (hW : IsFullPeriodSingleTrackGrayCode W) :
    IsFullPeriodSingleTrackGrayCode
      (fun i : Fin P₂ ↦ fun j : Fin n₂ ↦ W (Fin.cast hP.symm i) (Fin.cast hn.symm j)) := by
  subst hP; subst hn; exact hW

/-- Given any recursive seed arrangement at prime `p ≥ 3` and level `t₀` satisfying
`4 ≤ p ^ (t₀ - 1)`, recursive seed arrangements exist at all higher levels `t ≥ t₀`. -/
theorem exists_recursiveSeedArrangement_ge_of_seed {p t₀ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hL4 : 4 ≤ p ^ (t₀ - 1))
    {X₀ : Fin (p ^ (p ^ (t₀ - 1) - t₀)) → Fin (p ^ (t₀ - 1)) → ZMod p}
    (hX₀ : IsRecursiveSeedArrangement p t₀ X₀) :
    ∀ t ≥ t₀, ∃ X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p,
      IsRecursiveSeedArrangement p t X := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨X₀, hX₀⟩
  | succ t ht_le ih =>
    obtain ⟨X, hX⟩ := ih
    have hLt4 : 4 ≤ p ^ (t - 1) :=
      hL4.trans (Nat.pow_le_pow_right hp.pos (Nat.sub_le_sub_right ht_le 1))
    exact exists_recursiveSeedArrangement_succ hp hp3 hLt4 hX

/-- For every prime `p ≥ 5`, a base recursive seed arrangement at `t = 2` (period `p ^ 2`) yields
recursive seed arrangements `IsRecursiveSeedArrangement p t` at all levels `t ≥ 2`. -/
theorem exists_recursiveSeedArrangement_prime_ge_five_of_seed {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {X₀ : Fin (p ^ (p ^ (2 - 1) - 2)) → Fin (p ^ (2 - 1)) → ZMod p}
    (hX₀ : IsRecursiveSeedArrangement p 2 X₀) :
    ∀ t ≥ 2, ∃ X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p,
      IsRecursiveSeedArrangement p t X :=
  exists_recursiveSeedArrangement_ge_of_seed hp (by omega) (by simp; omega) hX₀

/-- From any recursive seed arrangement at prime `p ≥ 3` and level `t₀` (`4 ≤ p ^ (t₀ - 1)`),
every level `t ≥ t₀` admits an initial SDS arrangement of length `p ^ t` satisfying Properties
`(P1)` and `(P2)`. -/
theorem exists_initialSDSArrangement_P1_P2_of_seed {p t₀ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hL4 : 4 ≤ p ^ (t₀ - 1))
    {X₀ : Fin (p ^ (p ^ (t₀ - 1) - t₀)) → Fin (p ^ (t₀ - 1)) → ZMod p}
    (hX₀ : IsRecursiveSeedArrangement p t₀ X₀) :
    ∀ (t : ℕ) (ht : t₀ ≤ t),
      ∃ S : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ t) → ZMod p,
        IsInitialSDSArrangement p (p ^ (t - 1)) (p ^ (p ^ (t - 1) - t))
          (fun i j ↦ S i (Fin.cast (by
            have ht2 := hX₀.two_le_t
            rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]) j)) ∧
        SatisfiesPropertyP1 p t (p ^ (p ^ (t - 1) - t)) S ∧
        SatisfiesPropertyP2 p t (p ^ (p ^ (t - 1) - t)) S := by
  intro t ht
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨X, hX⟩ := exists_recursiveSeedArrangement_ge_of_seed hp hp3 hL4 hX₀ t ht
  refine ⟨fun i ↦ sdsOfWord p t (X i), ?_, hX.satisfiesPropertyP1, hX.satisfiesPropertyP2⟩
  have hcast :
      (fun (i : Fin (p ^ (p ^ (t - 1) - t))) (j : Fin (p * p ^ (t - 1))) ↦
        sdsOfWord p t (X i) (Fin.cast (by
          have ht2 := hX₀.two_le_t
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]) j)) =
        fun i ↦ sdsExtend p (X i) := by
    ext i j
    exact sdsOfWord_cast_eq_sdsExtend (by have := hX.two_le_t; omega) (X i) j
  rw [hcast]
  exact hX.toSDSArrangement

/-- From any recursive seed arrangement at prime `p ≥ 3` and level `t₀` (`4 ≤ p ^ (t₀ - 1)`),
full-period single-track Gray codes of codeword length `p ^ k` and period `p ^ (p ^ k)` exist for
every `k ≥ t₀ - 1`. -/
theorem exists_fullPeriod_stgc_prime_of_seed {p t₀ : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hL4 : 4 ≤ p ^ (t₀ - 1))
    {X₀ : Fin (p ^ (p ^ (t₀ - 1) - t₀)) → Fin (p ^ (t₀ - 1)) → ZMod p}
    (hX₀ : IsRecursiveSeedArrangement p t₀ X₀) :
    ∀ k ≥ t₀ - 1, ∃ W : Fin (p ^ (p ^ k)) → Fin (p ^ k) → ZMod p,
      IsFullPeriodSingleTrackGrayCode W := by
  intro k hk
  have hp : p.Prime := Fact.out
  have ht : t₀ ≤ k + 1 := by have := hX₀.two_le_t; omega
  obtain ⟨X, hX⟩ := exists_recursiveSeedArrangement_ge_of_seed hp hp3 hL4 hX₀ (k + 1) ht
  exact hX.exists_fullPeriod_stgc

/-- For every prime `p ≥ 5`, a base recursive seed arrangement at `t = 2` implies the existence of
full-period single-track Gray codes of length `p ^ k` and period `p ^ (p ^ k)` over `ZMod p` for
all `k ≥ 1`. -/
theorem exists_fullPeriod_stgc_prime_ge_five_of_seed {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {X₀ : Fin (p ^ (p ^ (2 - 1) - 2)) → Fin (p ^ (2 - 1)) → ZMod p}
    (hX₀ : IsRecursiveSeedArrangement p 2 X₀) :
    ∀ k ≥ 1, ∃ W : Fin (p ^ (p ^ k)) → Fin (p ^ k) → ZMod p,
      IsFullPeriodSingleTrackGrayCode W :=
  exists_fullPeriod_stgc_prime_of_seed (by omega) (by simp; omega) hX₀

end GeneralSeedPropagation

section TernaryFamily

/-- Existence of a ternary recursive seed arrangement `IsRecursiveSeedArrangement 3 t` for all
`t ≥ 3`. -/
theorem exists_recursiveSeedArrangement_three_ge_three :
    ∀ t ≥ 3, ∃ X : Fin (3 ^ (3 ^ (t - 1) - t)) → Fin (3 ^ (t - 1)) → ZMod 3,
      IsRecursiveSeedArrangement 3 t X := by
  obtain ⟨X₀, hX₀⟩ := exists_recursiveSeedArrangement_three_three
  exact exists_recursiveSeedArrangement_ge_of_seed Nat.prime_three (by decide) (by decide) hX₀

/-- For every `t ≥ 3`, there exists an initial arrangement of `3 ^ (3 ^ (t - 1) - t)` ternary
period-`3 ^ t` self-dual sequences satisfying Properties `(P1)` and `(P2)`. -/
theorem exists_initialSDSArrangement_P1_P2_three :
    ∀ (t : ℕ) (ht : 3 ≤ t),
      ∃ S : Fin (3 ^ (3 ^ (t - 1) - t)) → Fin (3 ^ t) → ZMod 3,
        IsInitialSDSArrangement 3 (3 ^ (t - 1)) (3 ^ (3 ^ (t - 1) - t))
          (fun i j ↦ S i (Fin.cast (by
            rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]) j)) ∧
        SatisfiesPropertyP1 3 t (3 ^ (3 ^ (t - 1) - t)) S ∧
        SatisfiesPropertyP2 3 t (3 ^ (3 ^ (t - 1) - t)) S := by
  obtain ⟨X₀, hX₀⟩ := exists_recursiveSeedArrangement_three_three
  exact exists_initialSDSArrangement_P1_P2_of_seed Nat.prime_three (by decide) (by decide) hX₀

/-- **Main ternary theorem**: for every `k ≥ 1`, there exists a full-period ternary single-track
Gray code of codeword length `3 ^ k` and period `3 ^ (3 ^ k)` over `ZMod 3`. -/
theorem exists_fullPeriod_stgc_three :
    ∀ k ≥ 1, ∃ W : Fin (3 ^ (3 ^ k)) → Fin (3 ^ k) → ZMod 3,
      IsFullPeriodSingleTrackGrayCode W := by
  intro k hk
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · exact ⟨_, isFullPeriodSingleTrackGrayCode_cast (by decide) (by decide) exm_stgc_three_three⟩
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨X₀, hX₀⟩ := exists_recursiveSeedArrangement_three_three
    exact exists_fullPeriod_stgc_prime_of_seed (by decide) (by decide) hX₀ k (by omega)

end TernaryFamily

section QuinaryFamily

/-- Existence of a quinary recursive seed arrangement `IsRecursiveSeedArrangement 5 t` for all
`t ≥ 2`. -/
theorem exists_recursiveSeedArrangement_five_ge_two :
    ∀ t ≥ 2, ∃ X : Fin (5 ^ (5 ^ (t - 1) - t)) → Fin (5 ^ (t - 1)) → ZMod 5,
      IsRecursiveSeedArrangement 5 t X := by
  obtain ⟨X₀, hX₀⟩ := exists_recursiveSeedArrangement_five_two
  exact exists_recursiveSeedArrangement_prime_ge_five_of_seed (by decide) (by decide) hX₀

/-- For every `t ≥ 2`, there exists an initial arrangement of `5 ^ (5 ^ (t - 1) - t)` quinary
period-`5 ^ t` self-dual sequences satisfying Properties `(P1)` and `(P2)`. -/
theorem exists_initialSDSArrangement_P1_P2_five :
    ∀ (t : ℕ) (ht : 2 ≤ t),
      ∃ S : Fin (5 ^ (5 ^ (t - 1) - t)) → Fin (5 ^ t) → ZMod 5,
        IsInitialSDSArrangement 5 (5 ^ (t - 1)) (5 ^ (5 ^ (t - 1) - t))
          (fun i j ↦ S i (Fin.cast (by
            rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]) j)) ∧
        SatisfiesPropertyP1 5 t (5 ^ (5 ^ (t - 1) - t)) S ∧
        SatisfiesPropertyP2 5 t (5 ^ (5 ^ (t - 1) - t)) S := by
  obtain ⟨X₀, hX₀⟩ := exists_recursiveSeedArrangement_five_two
  exact exists_initialSDSArrangement_P1_P2_of_seed (by decide) (by decide) (by simp) hX₀

/-- **Main quinary theorem**: for every `k ≥ 1`, there exists a full-period quinary single-track
Gray code of codeword length `5 ^ k` and period `5 ^ (5 ^ k)` over `ZMod 5`. -/
theorem exists_fullPeriod_stgc_five :
    ∀ k ≥ 1, ∃ W : Fin (5 ^ (5 ^ k)) → Fin (5 ^ k) → ZMod 5,
      IsFullPeriodSingleTrackGrayCode W := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨X₀, hX₀⟩ := exists_recursiveSeedArrangement_five_two
  exact exists_fullPeriod_stgc_prime_ge_five_of_seed (by decide) hX₀

end QuinaryFamily

end Papers.arxiv_2607_13588
