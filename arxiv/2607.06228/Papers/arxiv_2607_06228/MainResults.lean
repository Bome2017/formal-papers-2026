module

/- Source paper attribution (adapted work):
   Creators: Bill Jackson, Shin-ichi Tanigawa
   Title: Symmetric Powers of Matroids
   Source: arXiv:2607.06228 (https://arxiv.org/abs/2607.06228), arXiv math.CO (2026)
   Copyright: Copyright © 2026 Bill Jackson, Shin-ichi Tanigawa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Distributed without warranties of any kind (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import Papers.arxiv_2607_06228.Counterexamples
public import Papers.arxiv_2607_06228.RigidityConnection

/-!
# Main Results, Mason's Rank Conjecture, and Mason's Maximality Question

This module combines the positive theorems (`DualAndMainPositive`) and counterexample constructions
(`RigidityConnection`, `Counterexamples`) to state and prove the complete Section 2.3 primal main
theorems of Bill Jackson and Shin-ichi Tanigawa, *Symmetric Powers of Matroids*
(`arXiv:2607.06228`), together with Mason's Rank Conjecture (Section 1.1) and Mason's Maximality
Question (Section 7.2):

1. **Combined primal main theorems (Section 2.3)**:
   - `thm_2_weak_part_b` and `thm_2_weak`: complete four-way weak-order
     equivalence for `k = 2` plus separation from `Multilinearity`.
   - `thm_k_part_b` and `thm_k`: general `k ≥ 2` positive implication from
     `(SPRankProp, StrongOrderMultilinearity)`, plus the `k ≥ 3` free-matroid counterexample.
   - `thm_mason_k_3_part_b` and `thm_mason_k_3`: positive verdict for
     non-free uniform matroids at `k = 3`, contrasted with the `k = 4` counterexample for
     `U_n^{n-1}` (`n ≥ 4`).
2. **Mason's Rank Conjecture (Section 1.1)**:
   - `MasonRankConjectureLiteral` and `not_masonRankConjectureLiteral`: explicit disproof of the
     literal source typo `\binom{\rank M + 1}{k}` at `k = 3`, `|V| = 2`, `M = freeOn univ`.
   - `MasonRankConjecture`, `masonRankConjecture_two`, `masonRankConjecture_three_uniform`, and
     `not_masonRankConjecture`: the intended conjecture `\binom{\rank M + k - 1}{k}`, verified
     for `k = 2` and non-free uniform matroids at `k = 3`, and refuted for `k = 3` in general.
3. **Mason's Maximality Question (Section 7.2)**:
   - `MasonMaximalityQuestion`, `masonMaximalityQuestion_iff_unique_maximal`, and the uniqueness
     sanity check `isSymPower_freeOn_unique`.

## Main declarations

- `thm_2_weak_part_b`, `thm_2_weak`, `thm_k_part_b`, `thm_k`, `thm_mason_k_3_part_b`,
  `thm_mason_k_3`.
- `MasonRankConjectureLiteral`, `masonRankConjectureLiteral_def`,
  `not_masonRankConjectureLiteral`, `MasonRankConjecture`, `masonRankConjecture_def`,
  `masonRankConjecture_two`, `masonRankConjecture_three_uniform`, `not_masonRankConjecture`.
- `MasonMaximalityQuestion`, `masonMaximalityQuestion_def`,
  `masonMaximalityQuestion_iff_unique_maximal`, `isSymPower_freeOn_unique`.

## Source correspondence

In Bill Jackson and Shin-ichi Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`):

- `\label{conj:And}` (Section 1.1): `MasonRankConjectureLiteral`,
  `not_masonRankConjectureLiteral`, `MasonRankConjecture`, `masonRankConjecture_two`,
  `masonRankConjecture_three_uniform`, `not_masonRankConjecture`.
- `\label{thm:2_weak}` (Section 2.3): `thm_2_weak_part_b`, `thm_2_weak`.
- `\label{thm:k}` (Section 2.3): `thm_k_part_b`, `thm_k`.
- `\label{thm:mason_k_3}` (Section 2.3): `thm_mason_k_3_part_b`, `thm_mason_k_3`.
- Section 7.2 Problem (*Mason's Maximality Question*): `MasonMaximalityQuestion`,
  `masonMaximalityQuestion_iff_unique_maximal`.

## Formalization Notes

- In Conjecture `\label{conj:And}` (lines 240–247), the source prints `\binom{\rank M + 1}{k}`
  rather than `\binom{\rank M + k - 1}{k}` (and writes `$N_k$` for `$N$` in the final sentence);
  `not_masonRankConjectureLiteral` disproves the literal formula already on `freeOn` for `k = 3`
  and `|V| = 2`, while `MasonRankConjecture` states the intended `SP-rank` equivalence.
- Note that `thm_2`, `thm_2_weak_part_a`, `thm_k_part_a`, `thm_k_weak`, and `thm_mason_k_3_part_a`
  already live in `Papers.arxiv_2607_06228.DualAndMainPositive`.
-/

@[expose] public section

open Set Function Matroid

namespace Papers.arxiv_2607_06228

section Helpers

private lemma loopyOn_dual_eq_freeOn (V : Type*) :
    (loopyOn (Set.univ : Set V))✶ = freeOn (Set.univ : Set V) := by
  refine ext_indep (by simp) fun I _ ↦ ?_
  simp

private lemma freeOn_flatProp {V : Type*} {k : ℕ} (hk : 1 ≤ k) :
    FlatProp (freeOn (Set.univ : Set (Sym V k))) (freeOn (Set.univ : Set V)) hk := by
  intro F _
  refine isFlat_iff_closure_eq.mpr ?_
  simp

private lemma freeOn_univ_rank {α : Type*} :
    (freeOn (Set.univ : Set α)).rank = Nat.card α := by
  rw [rank_def, eRank_freeOn, ← Set.ncard_def, Set.ncard_univ]

private lemma unifOn_pred_ne_freeOn {V : Type*} [Finite V] (hV : 1 ≤ Nat.card V) :
    unifOn (Set.univ : Set V) (Nat.card V - 1) ≠ freeOn (Set.univ : Set V) := by
  intro heq
  have h1 : (unifOn (Set.univ : Set V) (Nat.card V - 1)).rank = Nat.card V - 1 := by
    rw [rank_def, unifOn_eRank_eq, ← Set.finite_univ.cast_ncard_eq, Set.ncard_univ,
      min_eq_right (Nat.cast_le.mpr (Nat.sub_le _ 1))]
    rfl
  have h2 := congrArg Matroid.rank heq
  rw [h1, freeOn_univ_rank] at h2
  omega

end Helpers

section MainPrimalTheorems

universe u

/-- Separation part of Theorem `thm:2_weak`(b): there exists a finite set
`V` and matroids `M'` on `V`, `N'` on `Sym V 2` satisfying `SPRankProp` and `FlatProp` while
failing `Multilinearity`. -/
theorem thm_2_weak_part_b :
    ∃ (V : Type) (_ : Finite V) (M' : Matroid V) (N' : Matroid (Sym V 2)),
      M'.E = Set.univ ∧ N'.E = Set.univ ∧ SPRankProp N' M' ∧
        FlatProp N' M' (by omega) ∧ ¬ Multilinearity N' M' (by omega) :=
  thm_example

/-- Full Theorem `thm:2_weak`: the four-way equivalence of Lovász-type
weak conditions for `k = 2`, together with the counterexample showing they do not imply
`Multilinearity`. -/
theorem thm_2_weak {V : Type*} [Finite V] {N : Matroid (Sym V 2)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) :
    List.TFAE
      [ SPRankProp N M ∧ FlatProp N M (by omega),
        FlatProp N M (by omega) ∧ WeakOrderMultilinearity N M (by omega),
        StrongSPRankProp N M (by omega) ∧ WeakOrderMultilinearity N M (by omega),
        SPRankProp N M ∧ ClosureProp N M (by omega) ∧ WeakOrderMultilinearity N M (by omega) ] ∧
    ∃ (V₀ : Type) (_ : Finite V₀) (M' : Matroid V₀) (N' : Matroid (Sym V₀ 2)),
      M'.E = Set.univ ∧ N'.E = Set.univ ∧ SPRankProp N' M' ∧
        FlatProp N' M' (by omega) ∧ ¬ Multilinearity N' M' (by omega) :=
  ⟨thm_2_weak_part_a hME hNE, thm_2_weak_part_b⟩

/-- Counterexample part of Theorem `thm:k`(b): for any `3 ≤ k` and finite `V`
with `3 ≤ Nat.card V`, there exists a `k`-th symmetric quasi-power of the free matroid on `V`
satisfying `FlatProp` while failing `SPRankProp`. -/
theorem thm_k_part_b {k : ℕ} (hk : 3 ≤ k) {V : Type*} [Finite V] (hV : 3 ≤ Nat.card V) :
    ∃ N : Matroid (Sym V k), N.E = Set.univ ∧
      FlatProp N (freeOn (Set.univ : Set V)) (by omega) ∧
      SymQPower N (freeOn (Set.univ : Set V)) (by omega) ∧
      ¬ SPRankProp N (freeOn (Set.univ : Set V)) := by
  have hrz := thm_rank_zero V hV k hk
  let M₀ := loopyOn (Set.univ : Set V)
  let N₀ := rankZeroCounterexampleMatroid V k
  have hM₀E : M₀.E = Set.univ := rfl
  have hN₀E : N₀.E = Set.univ := rankZeroCounterexampleMatroid_ground V k
  have hk1 : 1 ≤ k := by omega
  have hFlat : FlatProp N₀✶ M₀✶ hk1 :=
    (cycP_iff_dual_flatProp hM₀E hN₀E hk1).mp hrz.2.1
  have hSQP : SymQPower N₀✶ M₀✶ hk1 :=
    (dualSymQPower_iff_dual hN₀E hk1).mp hrz.1
  have hNotSP : ¬ SPRankProp N₀✶ M₀✶ := fun hSP ↦
    hrz.2.2 ((rrp_iff_dual_spRankProp hM₀E hN₀E).mpr hSP)
  rw [loopyOn_dual_eq_freeOn V] at hFlat hSQP hNotSP
  exact ⟨N₀✶, dual_ground.trans hN₀E, hFlat, hSQP, hNotSP⟩

/-- Full Theorem `thm:k`: positive implications for `2 ≤ k` from `SPRankProp`
and `StrongOrderMultilinearity`, together with the `3 ≤ k` counterexample to the converse. -/
theorem thm_k {V : Type*} [Finite V] {k : ℕ} (hk : 2 ≤ k)
    {N : Matroid (Sym V k)} {M : Matroid V} (hME : M.E = Set.univ) (hNE : N.E = Set.univ) :
    (SPRankProp N M → StrongOrderMultilinearity N M (by omega) →
      Multilinearity N M (by omega) ∧ FlatProp N M (by omega) ∧
        StrongSPRankProp N M (by omega) ∧ ClosureProp N M (by omega)) ∧
    (3 ≤ k → ∃ (V₀ : Type u) (_ : Finite V₀) (M₀ : Matroid V₀) (N₀ : Matroid (Sym V₀ k)),
      M₀.E = Set.univ ∧ N₀.E = Set.univ ∧ FlatProp N₀ M₀ (by omega) ∧
        SymQPower N₀ M₀ (by omega) ∧ ¬ SPRankProp N₀ M₀) := by
  refine ⟨thm_k_part_a hk hME hNE, fun hk3 ↦ ?_⟩
  let V₀ := ULift.{u} (Fin 3)
  have _ : Finite V₀ := Finite.of_equiv _ Equiv.ulift.symm
  have hVcard : Nat.card V₀ = 3 := by simp [V₀]
  obtain ⟨N₀, hN₀E, hFlat, hSQP, hNotSP⟩ := thm_k_part_b hk3 (V := V₀) (by omega)
  exact ⟨V₀, inferInstance, freeOn Set.univ, N₀, rfl, hN₀E, hFlat, hSQP, hNotSP⟩

/-- Counterexample part of Theorem `thm:mason_k_3`(b): for any finite
`V` with `4 ≤ Nat.card V`, `M = unifOn Set.univ (Nat.card V - 1)` is a uniform matroid distinct
from the free matroid admitting a matroid `N` on `Sym V 4` that satisfies `FlatProp` and
`SymQPower` (hence `Multilinearity`) while failing `SPRankProp`. -/
theorem thm_mason_k_3_part_b {V : Type*} [Finite V] (hV : 4 ≤ Nat.card V) :
    let M := unifOn (Set.univ : Set V) (Nat.card V - 1)
    (∃ r, M = unifOn Set.univ r) ∧ M ≠ freeOn Set.univ ∧
    ∃ N : Matroid (Sym V 4), N.E = Set.univ ∧
      FlatProp N M (by omega) ∧ SymQPower N M (by omega) ∧
      Multilinearity N M (by omega) ∧ ¬ SPRankProp N M := by
  intro M
  have hct := thm_counterexample V hV
  let N₀ := augmentedIncidenceMatroid V
  let M₀ := unifOn (Set.univ : Set V) 1
  have hM₀E : M₀.E = Set.univ := unifOn_ground Set.univ 1
  have hN₀E : N₀.E = Set.univ := augmentedIncidenceMatroid_ground V
  have hk4 : 1 ≤ 4 := by omega
  have hMdual : M₀✶ = M := by
    simpa [M₀, M, Set.ncard_univ] using unifOn_dual_eq (E := (Set.univ : Set V)) Set.finite_univ
      (by rw [Set.ncard_univ]; omega)
  have hFlat : FlatProp N₀✶ M hk4 :=
    hMdual ▸ (cycP_iff_dual_flatProp hM₀E hN₀E hk4).mp hct.2.1
  have hSQP : SymQPower N₀✶ M hk4 :=
    hMdual ▸ (dualSymQPower_iff_dual hN₀E hk4).mp hct.1
  have hMult : Multilinearity N₀✶ M hk4 := hSQP.multilinearity
  have hNotSP : ¬ SPRankProp N₀✶ M := fun hSP ↦
    hct.2.2 ((rrp_iff_dual_spRankProp hM₀E hN₀E).mpr (hMdual ▸ hSP))
  refine ⟨⟨Nat.card V - 1, rfl⟩, unifOn_pred_ne_freeOn (by omega),
    N₀✶, dual_ground.trans hN₀E, hFlat, hSQP, hMult, hNotSP⟩

/-- Full Theorem `thm:mason_k_3`: positive resolution of Mason's rank
conjecture for non-free uniform matroids when `k = 3`, contrasted with a non-free uniform
counterexample when `k = 4`. -/
theorem thm_mason_k_3 {V : Type*} [Finite V] {M : Matroid V}
    (hUnif : ∃ r, M = unifOn Set.univ r) (hNeFree : M ≠ freeOn Set.univ) :
    (∀ {N : Matroid (Sym V 3)}, N.E = Set.univ →
      FlatProp N M (by omega) → Multilinearity N M (by omega) → SPRankProp N M) ∧
    ∃ (V₀ : Type u) (_ : Finite V₀) (M₀ : Matroid V₀),
      (∃ r, M₀ = unifOn Set.univ r) ∧ M₀ ≠ freeOn Set.univ ∧
      ∃ N₀ : Matroid (Sym V₀ 4), N₀.E = Set.univ ∧
        FlatProp N₀ M₀ (by omega) ∧ Multilinearity N₀ M₀ (by omega) ∧ ¬ SPRankProp N₀ M₀ := by
  refine ⟨fun hNE hFlat hMult ↦ thm_mason_k_3_part_a hUnif hNeFree hNE hFlat hMult, ?_⟩
  let V₀ := ULift.{u} (Fin 4)
  have _ : Finite V₀ := Finite.of_equiv _ Equiv.ulift.symm
  have hVcard : Nat.card V₀ = 4 := by simp [V₀]
  obtain ⟨hU, hNF, N₀, hN₀E, hFlat, _, hMult, hNotSP⟩ :=
    thm_mason_k_3_part_b (V := V₀) (by omega)
  exact ⟨V₀, inferInstance, _, hU, hNF, N₀, hN₀E, hFlat, hMult, hNotSP⟩

end MainPrimalTheorems

section MasonsRankConjecture

universe u

/-- Literal statement of Conjecture `conj:And` (`main.tex:240-247`), which prints
`\binom{\rank M + 1}{k}` instead of `\binom{\rank M + k - 1}{k}`. -/
def MasonRankConjectureLiteral : Prop :=
  ∀ {k : ℕ} (hk : 1 ≤ k) {V : Type u} [Finite V] {M : Matroid V} {N : Matroid (Sym V k)},
    M.E = Set.univ → N.E = Set.univ → SymQPower N M hk →
      (N.rank = (M.rank + 1).choose k ↔ FlatProp N M hk)

lemma masonRankConjectureLiteral_def :
    MasonRankConjectureLiteral.{u} ↔
      ∀ {k : ℕ} (hk : 1 ≤ k) {V : Type u} [Finite V] {M : Matroid V} {N : Matroid (Sym V k)},
        M.E = Set.univ → N.E = Set.univ → SymQPower N M hk →
          (N.rank = (M.rank + 1).choose k ↔ FlatProp N M hk) :=
  Iff.rfl

/-- Explicit finite counterexample disproving the literal typo in Conjecture `conj:And`:
taking `k = 3`, `V = ULift (Fin 2)`, `M = freeOn univ`, and `N = freeOn univ` yields a
symmetric quasi-power satisfying `FlatProp` whose rank is `4` rather than `\binom{2 + 1}{3} = 1`. -/
theorem not_masonRankConjectureLiteral : ¬ MasonRankConjectureLiteral.{u} := by
  intro hconj
  let V := ULift.{u} (Fin 2)
  have _ : Finite V := Finite.of_equiv _ Equiv.ulift.symm
  have hVcard : Nat.card V = 2 := by simp [V]
  have hk3 : 1 ≤ 3 := by omega
  have hSP := (freeOn_isSymPower V hk3).2
  have hFlat : FlatProp (freeOn (Set.univ : Set (Sym V 3))) (freeOn (Set.univ : Set V)) hk3 :=
    freeOn_flatProp hk3
  have hiff := hconj hk3 (V := V) (M := freeOn Set.univ) (N := freeOn Set.univ) rfl rfl hSP.1
  have hrk_eq := hiff.mpr hFlat
  have hM : (freeOn (Set.univ : Set V)).rank = 2 := by rw [freeOn_univ_rank, hVcard]
  have hN : (freeOn (Set.univ : Set (Sym V 3))).rank = 4 := by
    rw [freeOn_univ_rank, Sym.natCard_sym_eq_choose, hVcard]; decide
  rw [hM, hN] at hrk_eq
  norm_num at hrk_eq

/-- Repaired **Mason's Rank Conjecture**: for every `k`-th symmetric
quasi-power `N` of a finite matroid `M`, `N` satisfies `SPRankProp` iff it satisfies `FlatProp`. -/
def MasonRankConjecture : Prop :=
  ∀ {k : ℕ} (hk : 1 ≤ k) {V : Type u} [Finite V] {M : Matroid V} {N : Matroid (Sym V k)},
    M.E = Set.univ → N.E = Set.univ → SymQPower N M hk →
      (SPRankProp N M ↔ FlatProp N M hk)

lemma masonRankConjecture_def :
    MasonRankConjecture.{u} ↔
      ∀ {k : ℕ} (hk : 1 ≤ k) {V : Type u} [Finite V] {M : Matroid V} {N : Matroid (Sym V k)},
        M.E = Set.univ → N.E = Set.univ → SymQPower N M hk →
          (SPRankProp N M ↔ FlatProp N M hk) :=
  Iff.rfl

/-- Mason's Rank Conjecture holds for all finite matroids when `k = 2`. -/
theorem masonRankConjecture_two {V : Type*} [Finite V] {M : Matroid V} {N : Matroid (Sym V 2)}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hSQP : SymQPower N M (by omega)) :
    SPRankProp N M ↔ FlatProp N M (by omega) := by
  have hMult := hSQP.multilinearity
  have hSOM := (hMult.circuitMultilinearity hNE).strongOrderMultilinearity hME hNE
  have h25 := (thm_2 hME hNE).out 2 5
  exact ⟨fun hSP ↦ (h25.mp ⟨hSP, hMult⟩).1, fun hFlat ↦ (h25.mpr ⟨hFlat, hSOM⟩).1⟩

/-- Mason's Rank Conjecture holds when `k = 3` and `M` is a uniform matroid distinct from the free
matroid. -/
theorem masonRankConjecture_three_uniform {V : Type*} [Finite V] {M : Matroid V}
    (hUnif : ∃ r, M = unifOn Set.univ r) (hNeFree : M ≠ freeOn Set.univ)
    {N : Matroid (Sym V 3)} (hNE : N.E = Set.univ) (hSQP : SymQPower N M (by omega)) :
    SPRankProp N M ↔ FlatProp N M (by omega) := by
  have hME : M.E = Set.univ := by
    obtain ⟨r, rfl⟩ := hUnif
    exact unifOn_ground Set.univ r
  have hMult := hSQP.multilinearity
  refine ⟨fun hSP ↦ ?_, fun hFlat ↦ thm_mason_k_3_part_a hUnif hNeFree hNE hFlat hMult⟩
  have hSOM := (hMult.circuitMultilinearity hNE).strongOrderMultilinearity hME hNE
  exact (thm_k_part_a (by omega : 2 ≤ 3) hME hNE hSP hSOM).2.1

/-- Mason's Rank Conjecture fails in general (already for `k = 3` and `M = freeOn univ` on a
three-element set). -/
theorem not_masonRankConjecture : ¬ MasonRankConjecture.{u} := by
  intro hconj
  let V := ULift.{u} (Fin 3)
  have _ : Finite V := Finite.of_equiv _ Equiv.ulift.symm
  have hVcard : Nat.card V = 3 := by simp [V]
  obtain ⟨N, hNE, hFlat, hSQP, hNotSP⟩ := thm_k_part_b (by omega : 3 ≤ 3) (V := V) (by omega)
  exact hNotSP ((hconj (by omega : 1 ≤ 3) rfl hNE hSQP).mpr hFlat)

end MasonsRankConjecture

section MasonsMaximalityQuestion

universe u

/-- **Mason's Maximality Question** (Section 7.2): for every `k ≥ 2` and every finite matroid
`M` admitting a `k`-th symmetric power, is there a greatest (equivalently, unique maximal) `k`-th
symmetric power of `M` under the weak order? -/
def MasonMaximalityQuestion : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) {V : Type u} [Finite V] {M : Matroid V}, M.E = Set.univ →
    (∃ N : Matroid (Sym V k), N.E = Set.univ ∧ IsSymPower N M (by omega)) →
    ∃ N : Matroid (Sym V k), N.E = Set.univ ∧ IsSymPower N M (by omega) ∧
      ∀ N' : Matroid (Sym V k), N'.E = Set.univ → IsSymPower N' M (by omega) →
        N'.WeakOrder N

lemma masonMaximalityQuestion_def :
    MasonMaximalityQuestion.{u} ↔
      ∀ {k : ℕ} (hk : 2 ≤ k) {V : Type u} [Finite V] {M : Matroid V}, M.E = Set.univ →
        (∃ N : Matroid (Sym V k), N.E = Set.univ ∧ IsSymPower N M (by omega)) →
        ∃ N : Matroid (Sym V k), N.E = Set.univ ∧ IsSymPower N M (by omega) ∧
          ∀ N' : Matroid (Sym V k), N'.E = Set.univ → IsSymPower N' M (by omega) →
            N'.WeakOrder N :=
  Iff.rfl

/-- On the finite poset of `k`-th symmetric powers of `M`, having a weak-order greatest element is
equivalent to having a unique weak-order maximal element. -/
theorem masonMaximalityQuestion_iff_unique_maximal :
    MasonMaximalityQuestion.{u} ↔
      ∀ {k : ℕ} (hk : 2 ≤ k) {V : Type u} [Finite V] {M : Matroid V}, M.E = Set.univ →
        (∃ N : Matroid (Sym V k), N.E = Set.univ ∧ IsSymPower N M (by omega)) →
        ∃! N : Matroid (Sym V k), N.E = Set.univ ∧ IsSymPower N M (by omega) ∧
          ∀ N' : Matroid (Sym V k), N'.E = Set.univ → IsSymPower N' M (by omega) →
            N.WeakOrder N' → N' = N := by
  classical
  constructor
  · intro hQ k hk V _ M hME hex
    obtain ⟨N, hNE, hNP, hmax⟩ := hQ hk hME hex
    refine ⟨N, ⟨hNE, hNP, fun N' hN'E hN'P hle ↦
      (hle.antisymm (hmax N' hN'E hN'P)).symm⟩, ?_⟩
    rintro N₁ ⟨hN₁E, hN₁P, hN₁max⟩
    exact (hN₁max N hNE hNP (hmax N₁ hN₁E hN₁P)).symm
  · intro hU k hk V _ M hME hex
    obtain ⟨N, ⟨hNE, hNP, hNmax⟩, hNuniq⟩ := hU hk hME hex
    cases nonempty_fintype V
    refine ⟨N, hNE, hNP, fun N' hN'E hN'P ↦ ?_⟩
    let indSet : Matroid (Sym V k) → Finset (Finset (Sym V k)) := fun L ↦
      Finset.univ.filter fun I : Finset (Sym V k) ↦ L.Indep (I : Set (Sym V k))
    have hinj : ∀ L₁ L₂ : Matroid (Sym V k), L₁.E = Set.univ → L₂.E = Set.univ →
        indSet L₁ = indSet L₂ → L₁ = L₂ := by
      intro L₁ L₂ h1 h2 heq
      refine ext_indep (h1.trans h2.symm) fun I hI ↦ ?_
      have hIf : I.Finite := Set.toFinite I
      have hmem := Finset.ext_iff.mp heq hIf.toFinset
      simpa [indSet, Set.Finite.coe_toFinset] using hmem
    have hweak_strict : ∀ L₁ L₂ : Matroid (Sym V k), L₁.E = Set.univ → L₂.E = Set.univ →
        L₁.WeakOrder L₂ → L₁ ≠ L₂ → (indSet L₁).card < (indSet L₂).card := by
      intro L₁ L₂ h1 h2 hle hne
      refine Finset.card_lt_card ⟨fun S hS ↦ ?_, fun hsub ↦ hne (hinj L₁ L₂ h1 h2 ?_)⟩
      · simp only [indSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        exact hle.indep hS
      · exact Finset.Subset.antisymm (fun S hS ↦ by
          simp only [indSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
          exact hle.indep hS) hsub
    let P : Set (Finset (Finset (Sym V k))) :=
      { S | ∃ L : Matroid (Sym V k), L.E = Set.univ ∧ IsSymPower L M (by omega) ∧
        N'.WeakOrder L ∧ indSet L = S }
    let PFin : Finset (Finset (Finset (Sym V k))) := (Set.toFinite P).toFinset
    have hPne : PFin.Nonempty := by
      rw [Set.Finite.toFinset_nonempty]
      exact ⟨indSet N', N', hN'E, hN'P, WeakOrder.refl N', rfl⟩
    obtain ⟨Smax, hSmax, hmaxCard⟩ := Finset.exists_max_image PFin Finset.card hPne
    rw [Set.Finite.mem_toFinset] at hSmax
    obtain ⟨L, hLE, hLP, hN'L, hLind⟩ := hSmax
    have hLmax : ∀ L' : Matroid (Sym V k), L'.E = Set.univ → IsSymPower L' M (by omega) →
        L.WeakOrder L' → L' = L := by
      intro L' hL'E hL'P hLL'
      by_contra hne
      have hlt : (indSet L).card < (indSet L').card := hweak_strict L L' hLE hL'E hLL' (Ne.symm hne)
      have hL'mem : indSet L' ∈ PFin := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨L', hL'E, hL'P, hN'L.trans hLL', rfl⟩
      have hle_card := hmaxCard (indSet L') hL'mem
      rw [hLind] at hlt
      omega
    have hLN : L = N := hNuniq L ⟨hLE, hLP, hLmax⟩
    exact hLN ▸ hN'L

/-- Intended-domain sanity check for `MasonMaximalityQuestion`: for every finite `V` and `1 ≤ k`,
`freeOn Set.univ` is the unique `k`-th symmetric power of `freeOn Set.univ`. -/
theorem isSymPower_freeOn_unique {V : Type*} [Finite V] {k : ℕ} (hk : 1 ≤ k) :
    ∃! N : Matroid (Sym V k), N.E = Set.univ ∧ IsSymPower N (freeOn (Set.univ : Set V)) hk := by
  refine ⟨freeOn Set.univ, ⟨rfl, (freeOn_isSymPower V hk).2⟩, fun N ⟨hNE, hNP⟩ ↦ ?_⟩
  have hSP : SPRankProp N (freeOn (Set.univ : Set V)) := hNP.2
  have hrk : N.rank = N.E.ncard := by
    change N.rank = ((freeOn (Set.univ : Set V)).rank + k - 1).choose k at hSP
    rw [hSP, freeOn_univ_rank, ← Sym.natCard_sym_eq_choose, hNE, Set.ncard_univ]
  have _ : N.Finite := ⟨hNE ▸ Set.finite_univ⟩
  obtain ⟨B, hB⟩ := N.exists_isBase
  have hB_eq : B = N.E :=
    Set.eq_of_subset_of_ncard_le hB.subset_ground (by rw [hB.ncard_eq_rank, hrk])
      (hNE ▸ Set.finite_univ)
  have hE_ind : N.Indep N.E := hB_eq ▸ hB.indep
  refine ext_indep (hNE.trans freeOn_ground.symm) fun I hI ↦ ?_
  simp only [freeOn_indep_iff]
  exact ⟨fun _ ↦ hNE ▸ hI, fun _ ↦ hE_ind.subset hI⟩

end MasonsMaximalityQuestion

end Papers.arxiv_2607_06228
