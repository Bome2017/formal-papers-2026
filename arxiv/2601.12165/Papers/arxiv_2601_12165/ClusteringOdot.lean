module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v3), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.ClusteringSlack

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Fock-Space Matrix-Element Factorization Across `cylOdot`

Formalization of Fock-space matrix-element factorization across the cylinder shift-concatenation
product `⊙` (`cylOdot`) via `createFromRight` and graded CCR/CAR (`CylFockOperators`), with zero
coordinate integration:
- `cylCreateList_createFromRight_lt`, `cylCreateList_createFromRight_gt`: exact creation-word
  construction of concatenated Slater/permanent basis states from left or right.
- `inner_cylOdot_word_left`, `inner_cylOdot_word_right`: factorization of single-word matrix
  elements `⟪u₁ ⊙ v₁, (c_X^* c_Y)(u₂ ⊙ v₂)⟫` supported strictly below or weakly above
  `S = q N₁ + b₁.lastVal`.
- `inner_cylOdot_mul_sep`: simultaneous factorization of `⟪u₁ ⊙ v₁, (A B)(u₂ ⊙ v₂)⟫` whenever
  `A.maxSupp < S ≤ B.minSupp`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open InnerProductSpace
open scoped ComplexConjugate

section AlgebraicOdotFactorization

/-- Tail of a nonempty ordered partition `mu : OrdPartition (M + 1)`. -/
@[expose] def ordPartTail {M : ℕ} (mu : OrdPartition (M + 1)) : OrdPartition M where
  toFun i := mu i.succ
  monotone' _ _ h := mu.monotone (Fin.succ_le_succ_iff.mpr h)

/-- Creation list inserting `mu : OrdPartition M` from largest entry to smallest (`mu 0` applied
last via `cylCreateList_append`). -/
@[expose] def createFromRight : {M : ℕ} → OrdPartition M → List ℕ
  | 0, _ => []
  | _ + 1, mu => createFromRight (ordPartTail mu) ++ [mu 0]

@[simp] theorem length_createFromRight {M : ℕ} (mu : OrdPartition M) :
    (createFromRight mu).length = M := by
  induction M with
  | zero => rfl
  | succ M ih => simp [createFromRight, ih]

theorem mem_createFromRight_exists {M : ℕ} {mu : OrdPartition M} {z : ℕ}
    (hz : z ∈ createFromRight mu) : ∃ i : Fin M, mu i = z := by
  induction M with
  | zero => simp [createFromRight] at hz
  | succ M ih =>
    simp only [createFromRight, List.mem_append, List.mem_singleton] at hz
    rcases hz with htail | rfl
    · obtain ⟨i, rfl⟩ := ih htail; exact ⟨i.succ, rfl⟩
    · exact ⟨0, rfl⟩

private lemma occ_ordPartTail_self {M : ℕ} (mu : OrdPartition (M + 1)) :
    mu.occ (mu 0) = (ordPartTail mu).occ (mu 0) + 1 := by
  simp only [OrdPartition.occ_def, Finset.card_filter]
  rw [Fin.sum_univ_succ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_comm]
  rfl

private lemma occ_ordPartTail_ne {M : ℕ} (mu : OrdPartition (M + 1)) {z : ℕ} (hz : z ≠ mu 0) :
    mu.occ z = (ordPartTail mu).occ z := by
  simp only [OrdPartition.occ_def, Finset.card_filter]
  rw [Fin.sum_univ_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hz.symm, zero_add]
  rfl

private lemma occFact_succ_head {M : ℕ} (mu : OrdPartition (M + 1)) :
    mu.occFact = ((ordPartTail mu).occ (mu 0) + 1) * (ordPartTail mu).occFact := by
  let B : ℕ := mu (Fin.last M)
  have hB_mu : ∀ i : Fin (M + 1), mu i ≤ B := fun i ↦ mu.monotone (Fin.le_last i)
  have hB_tail : ∀ i : Fin M, ordPartTail mu i ≤ B := fun i ↦ hB_mu i.succ
  rw [mu.occFact_eq_prod_of_le hB_mu, (ordPartTail mu).occFact_eq_prod_of_le hB_tail]
  have hmem : mu 0 ∈ Finset.range (B + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hB_mu 0))
  rw [← Finset.mul_prod_erase (Finset.range (B + 1)) (fun j ↦ (mu.occ j).factorial) hmem,
    ← Finset.mul_prod_erase (Finset.range (B + 1))
      (fun j ↦ ((ordPartTail mu).occ j).factorial) hmem,
    occ_ordPartTail_self mu, Nat.factorial_succ, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun z hz ↦ by
    rw [occ_ordPartTail_ne mu (Finset.ne_of_mem_erase hz)]

private lemma concatOrd_occ_eq {N₁ N₂ : ℕ} (p₁ : OrdPartition N₁) (p₂ : OrdPartition N₂)
    (hle : ∀ i, ∀ j, p₁ i ≤ p₂ j) (z : ℕ) :
    (concatOrd p₁ p₂ hle).occ z = p₁.occ z + p₂.occ z := by
  simp only [OrdPartition.occ_def, Finset.card_filter, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [concatOrd_apply_ge _ _ _ (Nat.le_add_right N₁ j.1)]; simp

private lemma cylSlaterCore_cast_eq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {A B : ℕ}
    (h : A = B) (p : OrdPartition A) :
    cylSlaterCore q γ (p.cast h) = cylSlaterCore q γ p := by
  subst h; rfl

private lemma ordPartition_cast_occ_eq {A B : ℕ} (h : A = B) (p : OrdPartition A) (z : ℕ) :
    (p.cast h).occ z = p.occ z := by
  subst h; rfl

private lemma occFact_zero_part (mu : OrdPartition 0) : mu.occFact = 1 := by
  rw [mu.occFact_eq_prod_of_le (fun i ↦ Fin.elim0 i), Finset.prod_range_one]
  have h0 : mu.occ 0 = 0 := by
    rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i ↦ Fin.elim0 i
  rw [h0]; rfl

/-- Left insertion via `createFromRight`: when `∀ i j, mu i < eta j`, creating `mu` onto `Φ_eta`
produces `√(mu.occFact) • Φ_{concatOrd mu eta}` with zero sign (`ltCount = 0` at each step). -/
theorem cylCreateList_createFromRight_lt (q : ℕ) (γ : ℝ) [Fact (0 < γ)] :
    ∀ {M K : ℕ} (mu : OrdPartition M) (eta : OrdPartition K)
      (_hlt : ∀ i : Fin M, ∀ j : Fin K, mu i < eta j)
      (hle : ∀ i : Fin M, ∀ j : Fin K, mu i ≤ eta j),
      cylCreateList q γ (createFromRight mu) (cylSlaterCore q γ eta) =
        (Real.sqrt (mu.occFact : ℝ) : ℂ) • cylSlaterCore q γ (concatOrd mu eta hle)
  | 0, K, mu, eta, _, hle => by
    have hcat : concatOrd mu eta hle = eta.cast (Nat.zero_add K).symm :=
      OrdPartition.ext (funext fun k ↦ by
        rw [concatOrd_apply_ge _ _ _ (Nat.zero_le k.1)]
        exact congrArg eta (Fin.ext (by simp)))
    rw [createFromRight, cylCreateList_nil, one_apply_eq_self, occFact_zero_part mu, Nat.cast_one,
      Real.sqrt_one, Complex.ofReal_one, one_smul, hcat, cylSlaterCore_cast_eq]
  | M + 1, K, mu, eta, hlt, hle => by
    let mu' := ordPartTail mu
    have hlt' : ∀ i : Fin M, ∀ j : Fin K, mu' i < eta j := fun i j ↦ hlt i.succ j
    have hle' : ∀ i : Fin M, ∀ j : Fin K, mu' i ≤ eta j := fun i j ↦ (hlt' i j).le
    rw [createFromRight, cylCreateList_append, mul_apply_eq_comp,
      cylCreateList_createFromRight_lt q γ mu' eta hlt' hle',
      cylCreateList_cons, cylCreateList_nil, one_mul, map_smul, cylCreate_cylSlaterCore, smul_smul]
    have hltc0 : ltCount (mu 0) (concatOrd mu' eta hle') = 0 := by
      rw [ltCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      by_cases hr : r.1 < M
      · rw [concatOrd_apply_lt _ _ _ hr]
        exact not_lt.mpr (mu.monotone (Fin.zero_le _))
      · rw [concatOrd_apply_ge _ _ _ (not_lt.mp hr)]
        exact not_lt.mpr (hlt 0 _).le
    have heta_occ0 : eta.occ (mu 0) = 0 := by
      rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; exact (hlt 0 j).ne'
    have hcat_occ : (concatOrd mu' eta hle').occ (mu 0) = mu'.occ (mu 0) := by
      rw [concatOrd_occ_eq, heta_occ0, add_zero]
    have hins_eq : ordPartInsert (mu 0) (concatOrd mu' eta hle') =
        (concatOrd mu eta hle).cast (by omega : M + 1 + K = M + K + 1) := by
      refine ordPartition_eq_of_occ_eq fun z ↦ ?_
      rw [ordPartition_cast_occ_eq, concatOrd_occ_eq]
      by_cases hz : z = mu 0
      · subst hz
        rw [ordPartInsert_occ_self, concatOrd_occ_eq, occ_ordPartTail_self]
        dsimp only [mu']; omega
      · rw [ordPartInsert_occ_ne _ hz, concatOrd_occ_eq, occ_ordPartTail_ne mu hz]
    rw [hltc0, mul_zero, pow_zero, one_mul, hcat_occ, hins_eq, cylSlaterCore_cast_eq]
    congr 1
    rw [occFact_succ_head mu, Nat.cast_mul, Real.sqrt_mul (by positivity), Complex.ofReal_mul,
      mul_comm]
    push_cast; rfl

/-- Right insertion via `createFromRight`: when `∀ i j, xi i < mu j`, creating `mu` onto `Φ_xi`
produces `(-1)^(q * (M * K)) * √(mu.occFact) • Φ_{concatOrd xi mu}` (`ltCount = K` at each step). -/
theorem cylCreateList_createFromRight_gt (q : ℕ) (γ : ℝ) [Fact (0 < γ)] :
    ∀ {M K : ℕ} (xi : OrdPartition K) (mu : OrdPartition M)
      (_hlt : ∀ i : Fin K, ∀ j : Fin M, xi i < mu j)
      (hle : ∀ i : Fin K, ∀ j : Fin M, xi i ≤ mu j),
      cylCreateList q γ (createFromRight mu) (cylSlaterCore q γ xi) =
        ((-1 : ℂ) ^ (q * (M * K)) * (Real.sqrt (mu.occFact : ℝ) : ℂ)) •
          cylSlaterCore q γ (concatOrd xi mu hle)
  | 0, K, xi, mu, _, hle => by
    have hcat : concatOrd xi mu hle = xi.cast (Nat.add_zero K).symm :=
      OrdPartition.ext (funext fun k ↦ by
        rw [concatOrd_apply_lt _ _ _ (by have := k.isLt; omega)]; rfl)
    rw [createFromRight, cylCreateList_nil, one_apply_eq_self, zero_mul, mul_zero, pow_zero,
      one_mul, occFact_zero_part mu, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_smul,
      hcat, cylSlaterCore_cast_eq]
  | M + 1, K, xi, mu, hlt, hle => by
    let mu' := ordPartTail mu
    have hlt' : ∀ i : Fin K, ∀ j : Fin M, xi i < mu' j := fun i j ↦ hlt i j.succ
    have hle' : ∀ i : Fin K, ∀ j : Fin M, xi i ≤ mu' j := fun i j ↦ (hlt' i j).le
    rw [createFromRight, cylCreateList_append, mul_apply_eq_comp,
      cylCreateList_createFromRight_gt q γ xi mu' hlt' hle',
      cylCreateList_cons, cylCreateList_nil, one_mul, map_smul, cylCreate_cylSlaterCore, smul_smul]
    have hltcK : ltCount (mu 0) (concatOrd xi mu' hle') = K := by
      rw [ltCount_def]
      have hfilt : (Finset.univ.filter fun r : Fin (K + M) ↦ concatOrd xi mu' hle' r < mu 0) =
          Finset.univ.filter (fun r : Fin (K + M) ↦ r.1 < K) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hr : r.1 < K
        · rw [concatOrd_apply_lt _ _ _ hr]
          exact ⟨fun _ ↦ hr, fun _ ↦ hlt ⟨r.1, hr⟩ 0⟩
        · rw [concatOrd_apply_ge _ _ _ (not_lt.mp hr)]
          have hge0 : mu 0 ≤ mu' ⟨r.1 - K, by omega⟩ := mu.monotone (Fin.zero_le _)
          exact ⟨fun h ↦ absurd h (not_lt.mpr hge0), fun h ↦ absurd h hr⟩
      rw [hfilt]
      have hbij : (Finset.univ.filter fun r : Fin (K + M) ↦ r.1 < K).card =
          (Finset.univ : Finset (Fin K)).card :=
        Finset.card_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hxi_occ0 : xi.occ (mu 0) = 0 := by
      rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; exact (hlt i 0).ne
    have hcat_occ : (concatOrd xi mu' hle').occ (mu 0) = mu'.occ (mu 0) := by
      rw [concatOrd_occ_eq, hxi_occ0, zero_add]
    have hins_eq : ordPartInsert (mu 0) (concatOrd xi mu' hle') = concatOrd xi mu hle := by
      refine ordPartition_eq_of_occ_eq fun z ↦ ?_
      rw [concatOrd_occ_eq]
      by_cases hz : z = mu 0
      · subst hz
        rw [ordPartInsert_occ_self, concatOrd_occ_eq, occ_ordPartTail_self]
        dsimp only [mu']; omega
      · rw [ordPartInsert_occ_ne _ hz, concatOrd_occ_eq, occ_ordPartTail_ne mu hz]
    rw [hltcK, hcat_occ, hins_eq]
    congr 1
    have hpow : (-1 : ℂ) ^ (q * (M * K)) * (-1 : ℂ) ^ (q * K) =
        (-1 : ℂ) ^ (q * ((M + 1) * K)) := by
      rw [← pow_add]; congr 1; ring
    have hsqrt : (Real.sqrt (mu'.occFact : ℝ) : ℂ) * (Real.sqrt (mu'.occ (mu 0) + 1 : ℝ) : ℂ) =
        (Real.sqrt (mu.occFact : ℝ) : ℂ) := by
      rw [occFact_succ_head mu, Nat.cast_mul, Real.sqrt_mul (by positivity), Complex.ofReal_mul,
        mul_comm]
      push_cast; rfl
    calc ((-1 : ℂ) ^ (q * (M * K)) * (Real.sqrt (mu'.occFact : ℝ) : ℂ)) *
            ((-1 : ℂ) ^ (q * K) * (Real.sqrt (mu'.occ (mu 0) + 1 : ℝ) : ℂ))
        = ((-1 : ℂ) ^ (q * (M * K)) * (-1 : ℂ) ^ (q * K)) *
            ((Real.sqrt (mu'.occFact : ℝ) : ℂ) * (Real.sqrt (mu'.occ (mu 0) + 1 : ℝ) : ℂ)) := by
          ring
      _ = (-1 : ℂ) ^ (q * ((M + 1) * K)) * (Real.sqrt (mu.occFact : ℝ) : ℂ) := by
          rw [hpow, hsqrt]

/-- Commuting a single creation operator `cylCreate q γ k` past `cylCreateList q γ L`. -/
theorem cylCreate_cylCreateList_comm (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k : ℕ) (L : List ℕ)
    (x : CylFockCore q γ) :
    cylCreate q γ k (cylCreateList q γ L x) =
      ((-1 : ℂ) ^ (q * L.length)) • cylCreateList q γ L (cylCreate q γ k x) := by
  induction L generalizing x with
  | nil => simp
  | cons l L ih =>
    have hcomm : cylCreate q γ k (cylCreate q γ l x) =
        ((-1 : ℂ) ^ q) • cylCreate q γ l (cylCreate q γ k x) :=
      sub_eq_zero.mp (cylCreate_comm q γ k l x)
    simp only [cylCreateList_cons, mul_apply_eq_comp, List.length_cons]
    rw [ih (cylCreate q γ l x), hcomm, map_smul, smul_smul, ← pow_add, mul_add, mul_one]

/-- Graded commutation of two creation words `cylCreateList q γ L₁` and `cylCreateList q γ L₂`. -/
theorem cylCreateList_comm (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (L₁ L₂ : List ℕ)
    (x : CylFockCore q γ) :
    cylCreateList q γ L₁ (cylCreateList q γ L₂ x) =
      ((-1 : ℂ) ^ (q * (L₁.length * L₂.length))) •
        cylCreateList q γ L₂ (cylCreateList q γ L₁ x) := by
  induction L₁ generalizing x with
  | nil => simp
  | cons k L₁ ih =>
    simp only [cylCreateList_cons, mul_apply_eq_comp, List.length_cons]
    rw [cylCreate_cylCreateList_comm, map_smul, ih, smul_smul, ← pow_add]
    exact congrArg (· • _) (congrArg ((-1 : ℂ) ^ ·) (by ring))

theorem LocalObs.le_maxSupp_of_mem_create {O : LocalObs} {x : ℕ} (hx : x ∈ O.createList) :
    x ≤ O.maxSupp :=
  O.le_maxSupp_of_mem (by
    rw [LocalObs.supp_def]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr hx))

theorem LocalObs.le_maxSupp_of_mem_annihil {O : LocalObs} {x : ℕ} (hx : x ∈ O.annihilList) :
    x ≤ O.maxSupp :=
  O.le_maxSupp_of_mem (by
    rw [LocalObs.supp_def]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx))

theorem LocalObs.minSupp_le_of_mem_create {O : LocalObs} {x : ℕ} (hx : x ∈ O.createList) :
    O.minSupp ≤ x :=
  O.minSupp_le_of_mem (by
    rw [LocalObs.supp_def]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr hx))

theorem LocalObs.minSupp_le_of_mem_annihil {O : LocalObs} {x : ℕ} (hx : x ∈ O.annihilList) :
    O.minSupp ≤ x :=
  O.minSupp_le_of_mem (by
    rw [LocalObs.supp_def]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx))

/-- Separated product formula for `A.toEnd * B.toEnd` when `A.maxSupp < B.minSupp`, written directly
in terms of `B.createList ++ A.createList` and `A.annihilList ++ B.annihilList`. -/
theorem LocalObs.toEnd_mul_apply_of_sep (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {A B : LocalObs}
    (hsep : A.maxSupp < B.minSupp) (x : CylFockCore q γ) :
    (A.toEnd q γ * B.toEnd q γ) x =
      ((-1 : ℂ) ^ (q * (A.annihilList.length * B.createList.length))) •
        ((cylCreateList q γ (B.createList ++ A.createList) *
          cylAnnihilList q γ (A.annihilList ++ B.annihilList)) x) := by
  have hdisj : ∀ k ∈ A.annihilList, k ∉ B.createList := fun k hk hl ↦ by
    have hk' := A.le_maxSupp_of_mem_annihil hk
    have hl' := B.minSupp_le_of_mem_create hl
    omega
  simp only [LocalObs.toEnd_def, mul_apply_eq_comp, cylCreateList_append, cylAnnihilList_append]
  rw [cylAnnihilList_cylCreateList_of_disjoint q γ hdisj (cylAnnihilList q γ B.annihilList x),
    map_smul]

private lemma inner_cylSlaterFock_concatOrd_sep (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    {N₁ N₂ S : ℕ} (p₁ q₁ : OrdPartition N₁) (p₂ q₂ : OrdPartition N₂)
    (hp₁ : ∀ i, p₁ i < S) (hq₁ : ∀ i, q₁ i < S)
    (hp₂ : ∀ j, S ≤ p₂ j) (hq₂ : ∀ j, S ≤ q₂ j)
    (hlep : ∀ i j, p₁ i ≤ p₂ j) (hleq : ∀ i j, q₁ i ≤ q₂ j) :
    ⟪cylSlaterFock q γ (concatOrd p₁ p₂ hlep), cylSlaterFock q γ (concatOrd q₁ q₂ hleq)⟫_ℂ =
      ⟪cylSlaterFock q γ p₁, cylSlaterFock q γ q₁⟫_ℂ *
        ⟪cylSlaterFock q γ p₂, cylSlaterFock q γ q₂⟫_ℂ := by
  have hltp : ∀ i j, p₁ i < p₂ j := fun i j ↦ (hp₁ i).trans_le (hp₂ j)
  have hltq : ∀ i j, q₁ i < q₂ j := fun i j ↦ (hq₁ i).trans_le (hq₂ j)
  have hsm_iff : ∀ (a : OrdPartition N₁) (c : OrdPartition N₂)
      (hlt : ∀ i j, a i < c j) (hle : ∀ i j, a i ≤ c j),
      (Odd q → StrictMono (concatOrd a c hle)) ↔
        (Odd q → StrictMono a) ∧ (Odd q → StrictMono c) := by
    intro a c hlt hle
    refine ⟨fun h ↦ ⟨fun hq i j hij ↦ ?_, fun hq i j hij ↦ ?_⟩,
      fun ⟨h1, h2⟩ hq ↦ concatOrd_strictMono hlt (h1 hq) (h2 hq)⟩
    · have hm := h hq (show Fin.castAdd N₂ i < Fin.castAdd N₂ j from Fin.lt_def.mpr hij)
      rwa [concatOrd_apply_lt _ _ _ (Fin.castAdd_lt N₂ i),
        concatOrd_apply_lt _ _ _ (Fin.castAdd_lt N₂ j)] at hm
    · have hm := h hq (show Fin.natAdd N₁ i < Fin.natAdd N₁ j from
        Fin.lt_def.mpr (Nat.add_lt_add_left hij N₁))
      rw [concatOrd_apply_ge _ _ _ (Nat.le_add_right N₁ i.1),
        concatOrd_apply_ge _ _ _ (Nat.le_add_right N₁ j.1)] at hm
      have h1 : (⟨(Fin.natAdd N₁ i).1 - N₁, by simp⟩ : Fin N₂) = i := Fin.ext (by simp)
      have h2 : (⟨(Fin.natAdd N₁ j).1 - N₁, by simp⟩ : Fin N₂) = j := Fin.ext (by simp)
      rwa [h1, h2] at hm
  by_cases hvp : (Odd q → StrictMono p₁) ∧ (Odd q → StrictMono p₂)
  · by_cases hvq : (Odd q → StrictMono q₁) ∧ (Odd q → StrictMono q₂)
    · have hvp_cat : Odd q → StrictMono (concatOrd p₁ p₂ hlep) :=
        (hsm_iff p₁ p₂ hltp hlep).mpr hvp
      have hvq_cat : Odd q → StrictMono (concatOrd q₁ q₂ hleq) :=
        (hsm_iff q₁ q₂ hltq hleq).mpr hvq
      let sp : SectorPart q (N₁ + N₂) := ⟨concatOrd p₁ p₂ hlep, hvp_cat⟩
      let sq : SectorPart q (N₁ + N₂) := ⟨concatOrd q₁ q₂ hleq, hvq_cat⟩
      let sp₁ : SectorPart q N₁ := ⟨p₁, hvp.1⟩; let sq₁ : SectorPart q N₁ := ⟨q₁, hvq.1⟩
      let sp₂ : SectorPart q N₂ := ⟨p₂, hvp.2⟩; let sq₂ : SectorPart q N₂ := ⟨q₂, hvq.2⟩
      have hsf : ∀ {M : ℕ} (x : SectorPart q M),
          cylSlaterFock q γ x.1 = cylFockOfSector q γ M (cylSectorOrbital q γ M x) := by
        intro M x; rw [← coe_coreOfSector, coreOfSector_cylSectorOrbital, coe_cylSlaterCore]
      rw [show concatOrd p₁ p₂ hlep = sp.1 from rfl, show concatOrd q₁ q₂ hleq = sq.1 from rfl,
        show p₁ = sp₁.1 from rfl, show q₁ = sq₁.1 from rfl,
        show p₂ = sp₂.1 from rfl, show q₂ = sq₂.1 from rfl,
        hsf sp, hsf sq, hsf sp₁, hsf sq₁, hsf sp₂, hsf sq₂,
        LinearIsometry.inner_map_map, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map,
        orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ (N₁ + N₂)),
        orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N₁),
        orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N₂)]
      by_cases h1 : sp₁ = sq₁ <;> by_cases h2 : sp₂ = sq₂
      · have h12 : sp = sq := SectorPart.ext (OrdPartition.ext (funext fun k ↦ by
          change concatOrd p₁ p₂ hlep k = concatOrd q₁ q₂ hleq k
          by_cases hk : k.1 < N₁
          · rw [concatOrd_apply_lt _ _ _ hk, concatOrd_apply_lt _ _ _ hk]
            exact congrArg (fun x : SectorPart q N₁ ↦ x.1 ⟨k.1, hk⟩) h1
          · rw [concatOrd_apply_ge _ _ _ (not_lt.mp hk), concatOrd_apply_ge _ _ _ (not_lt.mp hk)]
            exact congrArg (fun x : SectorPart q N₂ ↦ x.1 ⟨k.1 - N₁, by omega⟩) h2))
        simp [h1, h2, h12]
      · have hne : sp ≠ sq := fun h ↦ h2 (SectorPart.ext (OrdPartition.ext (funext fun j ↦ by
          have hj : concatOrd p₁ p₂ hlep ⟨N₁ + j.1, by omega⟩ =
              concatOrd q₁ q₂ hleq ⟨N₁ + j.1, by omega⟩ :=
            congrArg (fun x : SectorPart q (N₁ + N₂) ↦ x.1 ⟨N₁ + j.1, by omega⟩) h
          rw [concatOrd_apply_ge _ _ _ (Nat.le_add_right N₁ j.1),
            concatOrd_apply_ge _ _ _ (Nat.le_add_right N₁ j.1)] at hj
          have hjeq : (⟨N₁ + j.1 - N₁, by omega⟩ : Fin N₂) = j := Fin.ext (by simp)
          rwa [hjeq] at hj)))
        simp [h1, h2, hne]
      · have hne : sp ≠ sq := fun h ↦ h1 (SectorPart.ext (OrdPartition.ext (funext fun i ↦ by
          have hi : concatOrd p₁ p₂ hlep ⟨i.1, by omega⟩ =
              concatOrd q₁ q₂ hleq ⟨i.1, by omega⟩ :=
            congrArg (fun x : SectorPart q (N₁ + N₂) ↦ x.1 ⟨i.1, by omega⟩) h
          rwa [concatOrd_apply_lt _ _ _ i.isLt, concatOrd_apply_lt _ _ _ i.isLt] at hi)))
        simp [h1, h2, hne]
      · have hne : sp ≠ sq := fun h ↦ h1 (SectorPart.ext (OrdPartition.ext (funext fun i ↦ by
          have hi : concatOrd p₁ p₂ hlep ⟨i.1, by omega⟩ =
              concatOrd q₁ q₂ hleq ⟨i.1, by omega⟩ :=
            congrArg (fun x : SectorPart q (N₁ + N₂) ↦ x.1 ⟨i.1, by omega⟩) h
          rwa [concatOrd_apply_lt _ _ _ i.isLt, concatOrd_apply_lt _ _ _ i.isLt] at hi)))
        simp [h1, h2, hne]
    · have hnq_cat : ¬ (Odd q → StrictMono (concatOrd q₁ q₂ hleq)) :=
        fun h ↦ hvq ((hsm_iff q₁ q₂ hltq hleq).mp h)
      push Not at hnq_cat
      rw [cylSlaterFock_eq_zero_of_not_strictMono γ hnq_cat.1 hnq_cat.2, inner_zero_right]
      by_cases hvq1 : Odd q → StrictMono q₁
      · have hvq2 : ¬ (Odd q → StrictMono q₂) := fun h2 ↦ hvq ⟨hvq1, h2⟩
        push Not at hvq2
        rw [cylSlaterFock_eq_zero_of_not_strictMono γ hvq2.1 hvq2.2, inner_zero_right, mul_zero]
      · push Not at hvq1
        rw [cylSlaterFock_eq_zero_of_not_strictMono γ hvq1.1 hvq1.2, inner_zero_right, zero_mul]
  · have hnp_cat : ¬ (Odd q → StrictMono (concatOrd p₁ p₂ hlep)) :=
      fun h ↦ hvp ((hsm_iff p₁ p₂ hltp hlep).mp h)
    push Not at hnp_cat
    rw [cylSlaterFock_eq_zero_of_not_strictMono γ hnp_cat.1 hnp_cat.2, inner_zero_left]
    by_cases hvp1 : Odd q → StrictMono p₁
    · have hvp2 : ¬ (Odd q → StrictMono p₂) := fun h2 ↦ hvp ⟨hvp1, h2⟩
      push Not at hvp2
      rw [cylSlaterFock_eq_zero_of_not_strictMono γ hvp2.1 hvp2.2, inner_zero_left, mul_zero]
    · push Not at hvp1
      rw [cylSlaterFock_eq_zero_of_not_strictMono γ hvp1.1 hvp1.2, inner_zero_left, zero_mul]

private lemma inner_cylSlaterFock_word_eq_zero_of_length_ne {q K : ℕ} (γ : ℝ) [Fact (0 < γ)]
    (mu lam : OrdPartition K) {X Y : List ℕ} (hlen : X.length ≠ Y.length) :
    ⟪cylSlaterFock q γ mu,
      ((cylCreateList q γ X * cylAnnihilList q γ Y) (cylSlaterCore q γ lam) :
        CylFockSpace q γ)⟫_ℂ = 0 := by
  by_contra hne
  have hc := (inner_cylSlaterFock_word_ne_zero γ hne).1
  omega

private lemma sign_inv_mul_cancel (s r c : ℂ) (hs : s * s = 1) (hr : r ≠ 0) :
    (s * r⁻¹) * c * (s * r) = c := by
  calc (s * r⁻¹) * c * (s * r) = c * (s * s) * (r⁻¹ * r) := by ring
    _ = c := by rw [hs, mul_one, inv_mul_cancel₀ hr, mul_one]

/-- Basis-level left-supported word factorization across `concatOrd` (`∀ z ∈ X ++ Y, z < S`). -/
private lemma inner_concatOrd_word_left_basis (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    {N₁ N₂ S : ℕ} (X Y : List ℕ) (hXY : ∀ z ∈ X ++ Y, z < S)
    (mu₁ nu₁ : OrdPartition N₁) (v₁ v₂ : OrdPartition N₂)
    (hmu₁ : ∀ i, mu₁ i < S) (hnu₁ : ∀ i, nu₁ i < S)
    (hv₁ : ∀ j, S ≤ v₁ j) (hv₂ : ∀ j, S ≤ v₂ j)
    (hle₁ : ∀ i j, mu₁ i ≤ v₁ j) (hle₂ : ∀ i j, nu₁ i ≤ v₂ j) :
    ⟪cylSlaterFock q γ (concatOrd mu₁ v₁ hle₁),
      ((cylCreateList q γ X * cylAnnihilList q γ Y)
        (cylSlaterCore q γ (concatOrd nu₁ v₂ hle₂)) : CylFockSpace q γ)⟫_ℂ =
      ⟪cylSlaterFock q γ mu₁,
        ((cylCreateList q γ X * cylAnnihilList q γ Y)
          (cylSlaterCore q γ nu₁) : CylFockSpace q γ)⟫_ℂ *
        ⟪cylSlaterFock q γ v₁, cylSlaterFock q γ v₂⟫_ℂ := by
  by_cases hlen : X.length = Y.length
  · have hlt₂ : ∀ i j, nu₁ i < v₂ j := fun i j ↦ (hnu₁ i).trans_le (hv₂ j)
    have hsqrt_ne : (Real.sqrt (v₂.occFact : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr v₂.occFact_pos)).ne'
    have hp : (-1 : ℂ) ^ (q * (N₂ * N₁)) * (-1 : ℂ) ^ (q * (N₂ * N₁)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hcat₂ : cylSlaterCore q γ (concatOrd nu₁ v₂ hle₂) =
        ((-1 : ℂ) ^ (q * (N₂ * N₁)) * (Real.sqrt (v₂.occFact : ℝ) : ℂ)⁻¹) •
          cylCreateList q γ (createFromRight v₂) (cylSlaterCore q γ nu₁) := by
      rw [cylCreateList_createFromRight_gt q γ nu₁ v₂ hlt₂ hle₂, smul_smul]
      have h1 := sign_inv_mul_cancel ((-1 : ℂ) ^ (q * (N₂ * N₁)))
        (Real.sqrt (v₂.occFact : ℝ) : ℂ) 1 hp hsqrt_ne
      rw [mul_one] at h1; rw [h1, one_smul]
    have hdisjY : ∀ k ∈ Y, k ∉ createFromRight v₂ := fun k hk hm ↦ by
      obtain ⟨j, rfl⟩ := mem_createFromRight_exists hm
      exact absurd (hv₂ j) (not_le.mpr (hXY (v₂ j) (List.mem_append_right X hk)))
    rw [hcat₂, map_smul, mul_apply_eq_comp,
      cylAnnihilList_cylCreateList_of_disjoint q γ hdisjY, map_smul,
      cylCreateList_comm q γ X (createFromRight v₂), smul_smul, smul_smul]
    have hsign_even : (-1 : ℂ) ^ (q * (Y.length * (createFromRight v₂).length)) *
        (-1 : ℂ) ^ (q * (X.length * (createFromRight v₂).length)) = 1 := by
      rw [length_createFromRight, hlen, ← pow_add,
        show q * (Y.length * N₂) + q * (Y.length * N₂) = 2 * (q * (Y.length * N₂)) by ring,
        pow_mul, neg_one_sq, one_pow]
    rw [mul_assoc ((-1 : ℂ) ^ (q * (N₂ * N₁)) * _), hsign_even, mul_one]
    rcases cylAnnihilList_cylSlaterCore_spec q γ Y nu₁ with h0 | ⟨hYN, c₁, xi, hxi_occ, _, hxi_eq⟩
    · simp [mul_apply_eq_comp, h0]
    · obtain ⟨c₂, eta', heta'_occ, _, heta'_eq⟩ := cylCreateList_cylSlaterCore_spec q γ X xi
      have hN_eq : N₁ - Y.length + X.length = N₁ := by omega
      let eta : OrdPartition N₁ := eta'.cast hN_eq
      have hcore_eta : cylSlaterCore q γ eta' = cylSlaterCore q γ eta :=
        (cylSlaterCore_cast_eq q γ hN_eq eta').symm
      have heta_lt : ∀ i : Fin N₁, eta i < S := by
        intro i; by_contra hge
        have hpos : 0 < eta.occ (eta i) := Finset.card_pos.mpr ⟨i, by simp⟩
        rw [ordPartition_cast_occ_eq hN_eq eta', heta'_occ, (hxi_occ (eta i)).2] at hpos
        have hnu_o : nu₁.occ (eta i) = 0 := by
          rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _; have := hnu₁ r; omega
        have hX_o : X.count (eta i) = 0 := List.count_eq_zero.mpr fun hm ↦
          hge (hXY _ (List.mem_append_left Y hm))
        omega
      have hlt_eta : ∀ i j, eta i < v₂ j := fun i j ↦ (heta_lt i).trans_le (hv₂ j)
      have hle_eta : ∀ i j, eta i ≤ v₂ j := fun i j ↦ (hlt_eta i j).le
      rw [hxi_eq, map_smul, heta'_eq, hcore_eta, smul_smul, map_smul,
        cylCreateList_createFromRight_gt q γ eta v₂ hlt_eta hle_eta, smul_smul, smul_smul,
        Submodule.coe_smul, coe_cylSlaterCore, inner_smul_right,
        inner_cylSlaterFock_concatOrd_sep q γ mu₁ eta v₁ v₂ hmu₁ heta_lt hv₁ hv₂ hle₁ hle_eta,
        sign_inv_mul_cancel _ _ (c₁ * c₂) hp hsqrt_ne]
      conv_rhs =>
        rw [mul_apply_eq_comp, hxi_eq, map_smul, heta'_eq, hcore_eta, smul_smul,
          Submodule.coe_smul, coe_cylSlaterCore, inner_smul_right]
      exact (mul_assoc _ _ _).symm
  · exact (inner_cylSlaterFock_word_eq_zero_of_length_ne γ _ _ hlen).trans
      (mul_eq_zero.mpr (Or.inl
        (inner_cylSlaterFock_word_eq_zero_of_length_ne γ _ _ hlen))).symm

/-- Basis-level right-supported word factorization across `concatOrd` (`∀ z ∈ X ++ Y, S ≤ z`). -/
private lemma inner_concatOrd_word_right_basis (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    {N₁ N₂ S : ℕ} (X Y : List ℕ) (hXY : ∀ z ∈ X ++ Y, S ≤ z)
    (mu₁ nu₁ : OrdPartition N₁) (v₁ v₂ : OrdPartition N₂)
    (hmu₁ : ∀ i, mu₁ i < S) (hnu₁ : ∀ i, nu₁ i < S)
    (hv₁ : ∀ j, S ≤ v₁ j) (hv₂ : ∀ j, S ≤ v₂ j)
    (hle₁ : ∀ i j, mu₁ i ≤ v₁ j) (hle₂ : ∀ i j, nu₁ i ≤ v₂ j) :
    ⟪cylSlaterFock q γ (concatOrd mu₁ v₁ hle₁),
      ((cylCreateList q γ X * cylAnnihilList q γ Y)
        (cylSlaterCore q γ (concatOrd nu₁ v₂ hle₂)) : CylFockSpace q γ)⟫_ℂ =
      ⟪cylSlaterFock q γ mu₁, cylSlaterFock q γ nu₁⟫_ℂ *
        ⟪cylSlaterFock q γ v₁,
          ((cylCreateList q γ X * cylAnnihilList q γ Y)
            (cylSlaterCore q γ v₂) : CylFockSpace q γ)⟫_ℂ := by
  by_cases hlen : X.length = Y.length
  · have hlt₂ : ∀ i j, nu₁ i < v₂ j := fun i j ↦ (hnu₁ i).trans_le (hv₂ j)
    have hsqrt_ne : (Real.sqrt (nu₁.occFact : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr nu₁.occFact_pos)).ne'
    have hcat₂ : cylSlaterCore q γ (concatOrd nu₁ v₂ hle₂) =
        (Real.sqrt (nu₁.occFact : ℝ) : ℂ)⁻¹ •
          cylCreateList q γ (createFromRight nu₁) (cylSlaterCore q γ v₂) := by
      rw [cylCreateList_createFromRight_lt q γ nu₁ v₂ hlt₂ hle₂, smul_smul,
        inv_mul_cancel₀ hsqrt_ne, one_smul]
    have hdisjY : ∀ k ∈ Y, k ∉ createFromRight nu₁ := fun k hk hm ↦ by
      obtain ⟨i, rfl⟩ := mem_createFromRight_exists hm
      exact absurd (hXY (nu₁ i) (List.mem_append_right X hk)) (not_le.mpr (hnu₁ i))
    rw [hcat₂, map_smul, mul_apply_eq_comp,
      cylAnnihilList_cylCreateList_of_disjoint q γ hdisjY, map_smul,
      cylCreateList_comm q γ X (createFromRight nu₁), smul_smul, smul_smul]
    have hsign_even : (-1 : ℂ) ^ (q * (Y.length * (createFromRight nu₁).length)) *
        (-1 : ℂ) ^ (q * (X.length * (createFromRight nu₁).length)) = 1 := by
      rw [length_createFromRight, hlen, ← pow_add,
        show q * (Y.length * N₁) + q * (Y.length * N₁) = 2 * (q * (Y.length * N₁)) by ring,
        pow_mul, neg_one_sq, one_pow]
    rw [mul_assoc (Real.sqrt (nu₁.occFact : ℝ) : ℂ)⁻¹, hsign_even, mul_one]
    rcases cylAnnihilList_cylSlaterCore_spec q γ Y v₂ with h0 | ⟨hYN, c₁, xi, hxi_occ, _, hxi_eq⟩
    · simp [mul_apply_eq_comp, h0]
    · obtain ⟨c₂, eta', heta'_occ, _, heta'_eq⟩ := cylCreateList_cylSlaterCore_spec q γ X xi
      have hN_eq : N₂ - Y.length + X.length = N₂ := by omega
      let eta : OrdPartition N₂ := eta'.cast hN_eq
      have hcore_eta : cylSlaterCore q γ eta' = cylSlaterCore q γ eta :=
        (cylSlaterCore_cast_eq q γ hN_eq eta').symm
      have heta_ge : ∀ j : Fin N₂, S ≤ eta j := by
        intro j; by_contra hlt_s
        have hpos : 0 < eta.occ (eta j) := Finset.card_pos.mpr ⟨j, by simp⟩
        rw [ordPartition_cast_occ_eq hN_eq eta', heta'_occ, (hxi_occ (eta j)).2] at hpos
        have hv_o : v₂.occ (eta j) = 0 := by
          rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _; have := hv₂ r; omega
        have hX_o : X.count (eta j) = 0 := List.count_eq_zero.mpr fun hm ↦
          hlt_s (hXY _ (List.mem_append_left Y hm))
        omega
      have hlt_eta : ∀ i j, nu₁ i < eta j := fun i j ↦ (hnu₁ i).trans_le (heta_ge j)
      have hle_eta : ∀ i j, nu₁ i ≤ eta j := fun i j ↦ (hlt_eta i j).le
      rw [hxi_eq, map_smul, heta'_eq, hcore_eta, smul_smul, map_smul,
        cylCreateList_createFromRight_lt q γ nu₁ eta hlt_eta hle_eta, smul_smul, smul_smul,
        Submodule.coe_smul, coe_cylSlaterCore, inner_smul_right,
        inner_cylSlaterFock_concatOrd_sep q γ mu₁ nu₁ v₁ eta hmu₁ hnu₁ hv₁ heta_ge hle₁ hle_eta]
      have hcancel : (Real.sqrt (nu₁.occFact : ℝ) : ℂ)⁻¹ *
          (c₁ * c₂) * (Real.sqrt (nu₁.occFact : ℝ) : ℂ) = c₁ * c₂ := by
        calc _ = (c₁ * c₂) * ((Real.sqrt (nu₁.occFact : ℝ) : ℂ)⁻¹ *
              (Real.sqrt (nu₁.occFact : ℝ) : ℂ)) := by ring
          _ = c₁ * c₂ := by rw [inv_mul_cancel₀ hsqrt_ne, mul_one]
      rw [hcancel]
      conv_rhs =>
        rw [mul_apply_eq_comp, hxi_eq, map_smul, heta'_eq, hcore_eta, smul_smul,
          Submodule.coe_smul, coe_cylSlaterCore, inner_smul_right]
      rw [← mul_assoc, mul_comm (c₁ * c₂), mul_assoc]
  · have hL0 : ⟪cylSlaterFock q γ (concatOrd mu₁ v₁ hle₁),
        ((cylCreateList q γ X * cylAnnihilList q γ Y)
          (cylSlaterCore q γ (concatOrd nu₁ v₂ hle₂)) : CylFockSpace q γ)⟫_ℂ = 0 := by
      by_contra hne
      have hc := (inner_cylSlaterFock_word_ne_zero γ hne).1; omega
    have hR0 : ⟪cylSlaterFock q γ v₁,
        ((cylCreateList q γ X * cylAnnihilList q γ Y)
          (cylSlaterCore q γ v₂) : CylFockSpace q γ)⟫_ℂ = 0 := by
      by_contra hne
      have hc := (inner_cylSlaterFock_word_ne_zero γ hne).1; omega
    exact hL0.trans (mul_eq_zero.mpr (Or.inr hR0)).symm

/-- Extension helper from `SectorPart` basis elements to arbitrary `CylSectorSpace` vectors for a
pair of continuous sesquilinear/bilinear forms built from abstract continuous linear maps, avoiding
any `lp` unfolding during continuity and linearity checks. -/
private lemma eq_of_basis_four_clm {q N₁ N₂ S : ℕ} (γ : ℝ) [Fact (0 < γ)]
    {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {u₁ u₂ : CylSectorSpace q γ N₁} (v₁ v₂ : CylSectorSpace q γ N₂)
    (hu₁ : ∀ m : SectorPart q N₁, ⟪cylSectorOrbital q γ N₁ m, u₁⟫_ℂ ≠ 0 →
      ∀ i : Fin N₁, m.1 i < S)
    (hu₂ : ∀ m : SectorPart q N₁, ⟪cylSectorOrbital q γ N₁ m, u₂⟫_ℂ ≠ 0 →
      ∀ i : Fin N₁, m.1 i < S)
    (sgn : ℂ)
    (T : CylSectorSpace q γ N₁ →L[ℂ] CylSectorSpace q γ N₂ →L[ℂ] CylSectorSpace q γ (N₁ + N₂))
    (A₁₂ B₁₂ : CylSectorSpace q γ (N₁ + N₂) →L[ℂ] H)
    (A₁ B₁ : CylSectorSpace q γ N₁ →L[ℂ] H₁)
    (A₂ B₂ : CylSectorSpace q γ N₂ →L[ℂ] H₂)
    (hbasis : ∀ (m₁ n₁ : SectorPart q N₁) (m₂ n₂ : SectorPart q N₂),
      (∀ i, m₁.1 i < S) → (∀ i, n₁.1 i < S) →
      sgn * ⟪A₁₂ (T (cylSectorOrbital q γ N₁ m₁) (cylSectorOrbital q γ N₂ m₂)),
          B₁₂ (T (cylSectorOrbital q γ N₁ n₁) (cylSectorOrbital q γ N₂ n₂))⟫_ℂ =
        ⟪A₁ (cylSectorOrbital q γ N₁ m₁), B₁ (cylSectorOrbital q γ N₁ n₁)⟫_ℂ *
          ⟪A₂ (cylSectorOrbital q γ N₂ m₂), B₂ (cylSectorOrbital q γ N₂ n₂)⟫_ℂ) :
    sgn * ⟪A₁₂ (T u₁ v₁), B₁₂ (T u₂ v₂)⟫_ℂ = ⟪A₁ u₁, B₁ u₂⟫_ℂ * ⟪A₂ v₁, B₂ v₂⟫_ℂ := by
  let F₁ (a : CylSectorSpace q γ N₁) (b : CylSectorSpace q γ N₂)
      (c : CylSectorSpace q γ N₁) (d : CylSectorSpace q γ N₂) : ℂ :=
    sgn * ⟪A₁₂ (T a b), B₁₂ (T c d)⟫_ℂ
  let F₂ (a : CylSectorSpace q γ N₁) (b : CylSectorSpace q γ N₂)
      (c : CylSectorSpace q γ N₁) (d : CylSectorSpace q γ N₂) : ℂ :=
    ⟪A₁ a, B₁ c⟫_ℂ * ⟪A₂ b, B₂ d⟫_ℂ
  have hzero_of_add_cont : ∀ {M : ℕ} (G : CylSectorSpace q γ M → ℂ)
      (hG_cont : Continuous G) (hG_add : ∀ x y, G (x + y) = G x + G y) (hG0 : G 0 = 0)
      (w : CylSectorSpace q γ M)
      (hw_term : ∀ m : SectorPart q M,
        G ((cylSectorBasis q γ M).repr w m • cylSectorBasis q γ M m) = 0),
      G w = 0 := by
    intro M G hG_cont hG_add hG0 w hw_term
    let ga : CylSectorSpace q γ M →+ ℂ :=
      { toFun := G, map_zero' := hG0, map_add' := hG_add }
    have hs := ((cylSectorBasis q γ M).hasSum_repr w).map ga hG_cont
    have hfun : (⇑ga ∘ fun m ↦ (cylSectorBasis q γ M).repr w m • cylSectorBasis q γ M m) =
        fun _ ↦ 0 := funext hw_term
    rw [hfun] at hs
    exact hs.unique hasSum_zero
  have hc₄ : ∀ a b c, Continuous (fun d ↦ F₁ a b c d - F₂ a b c d) :=
    fun a b c ↦ by dsimp [F₁, F₂]; fun_prop
  have hs₄ : ∀ a b c α x, F₁ a b c (α • x) - F₂ a b c (α • x) = α * (F₁ a b c x - F₂ a b c x) :=
    fun a b c α x ↦ by dsimp [F₁, F₂]; simp [map_smul, inner_smul_right]; ring
  have ha₄ : ∀ a b c x y, F₁ a b c (x + y) - F₂ a b c (x + y) =
      (F₁ a b c x - F₂ a b c x) + (F₁ a b c y - F₂ a b c y) :=
    fun a b c x y ↦ by dsimp [F₁, F₂]; simp [map_add, inner_add_right]; ring
  have hc₃ : ∀ a b d, Continuous (fun c ↦ F₁ a b c d - F₂ a b c d) :=
    fun a b d ↦ by dsimp [F₁, F₂]; fun_prop
  have hs₃ : ∀ a b d α x, F₁ a b (α • x) d - F₂ a b (α • x) d = α * (F₁ a b x d - F₂ a b x d) :=
    fun a b d α x ↦ by dsimp [F₁, F₂]; simp [map_smul, smul_apply, inner_smul_right]; ring
  have ha₃ : ∀ a b x y d, F₁ a b (x + y) d - F₂ a b (x + y) d =
      (F₁ a b x d - F₂ a b x d) + (F₁ a b y d - F₂ a b y d) :=
    fun a b x y d ↦ by dsimp [F₁, F₂]; simp [map_add, add_apply, inner_add_right]; ring
  have hc₂ : ∀ a c d, Continuous (fun b ↦ F₁ a b c d - F₂ a b c d) :=
    fun a c d ↦ by dsimp [F₁, F₂]; fun_prop
  have hs₂ : ∀ a c d α x,
      F₁ a (α • x) c d - F₂ a (α • x) c d = starRingEnd ℂ α * (F₁ a x c d - F₂ a x c d) :=
    fun a c d α x ↦ by dsimp [F₁, F₂]; simp [map_smul, inner_smul_left]; ring
  have ha₂ : ∀ a x y c d, F₁ a (x + y) c d - F₂ a (x + y) c d =
      (F₁ a x c d - F₂ a x c d) + (F₁ a y c d - F₂ a y c d) :=
    fun a x y c d ↦ by dsimp [F₁, F₂]; simp [map_add, inner_add_left]; ring
  have hc₁ : ∀ b c d, Continuous (fun a ↦ F₁ a b c d - F₂ a b c d) :=
    fun b c d ↦ by dsimp [F₁, F₂]; fun_prop
  have hs₁ : ∀ b c d α x,
      F₁ (α • x) b c d - F₂ (α • x) b c d = starRingEnd ℂ α * (F₁ x b c d - F₂ x b c d) :=
    fun b c d α x ↦ by dsimp [F₁, F₂]; simp [map_smul, smul_apply, inner_smul_left]; ring
  have ha₁ : ∀ x y b c d, F₁ (x + y) b c d - F₂ (x + y) b c d =
      (F₁ x b c d - F₂ x b c d) + (F₁ y b c d - F₂ y b c d) :=
    fun x y b c d ↦ by dsimp [F₁, F₂]; simp [map_add, add_apply, inner_add_left]; ring
  suffices hd : F₁ u₁ v₁ u₂ v₂ - F₂ u₁ v₁ u₂ v₂ = 0 from sub_eq_zero.mp hd
  refine hzero_of_add_cont (fun a ↦ F₁ a v₁ u₂ v₂ - F₂ a v₁ u₂ v₂) (hc₁ v₁ u₂ v₂)
    (fun x y ↦ ha₁ x y v₁ u₂ v₂) (by simpa using hs₁ v₁ u₂ v₂ 0 0) u₁ fun m₁ ↦ ?_
  by_cases h1 : (cylSectorBasis q γ N₁).repr u₁ m₁ = 0
  · rw [h1, zero_smul]; simpa using hs₁ v₁ u₂ v₂ 0 0
  · rw [hs₁, mul_eq_zero]; right
    have hm₁_lt := hu₁ m₁ (by simpa [HilbertBasis.repr_apply_apply] using h1)
    rw [coe_cylSectorBasis]
    refine hzero_of_add_cont (fun b ↦ F₁ _ b u₂ v₂ - F₂ _ b u₂ v₂) (hc₂ _ u₂ v₂)
      (fun x y ↦ ha₂ _ x y u₂ v₂) (by simpa using hs₂ _ u₂ v₂ 0 0) v₁ fun m₂ ↦ ?_
    rw [hs₂, mul_eq_zero]; right; rw [coe_cylSectorBasis]
    refine hzero_of_add_cont (fun c ↦ F₁ _ _ c v₂ - F₂ _ _ c v₂) (hc₃ _ _ v₂)
      (fun x y ↦ ha₃ _ _ x y v₂) (by simpa using hs₃ _ _ v₂ 0 0) u₂ fun n₁ ↦ ?_
    by_cases h2 : (cylSectorBasis q γ N₁).repr u₂ n₁ = 0
    · rw [h2, zero_smul]; simpa using hs₃ _ _ v₂ 0 0
    · rw [hs₃, mul_eq_zero]; right
      have hn₁_lt := hu₂ n₁ (by simpa [HilbertBasis.repr_apply_apply] using h2)
      rw [coe_cylSectorBasis]
      refine hzero_of_add_cont (fun d ↦ F₁ _ _ _ d - F₂ _ _ _ d) (hc₄ _ _ _)
        (fun x y ↦ ha₄ _ _ _ x y) (by simpa using hs₄ _ _ _ 0 0) v₂ fun n₂ ↦ ?_
      rw [hs₄, mul_eq_zero]; right; rw [coe_cylSectorBasis]
      exact sub_eq_zero.mpr (hbasis m₁ n₁ m₂ n₂ hm₁_lt hn₁_lt)

private lemma coreOfSector_cylOdot_orbital {q N₁ N₂ : ℕ} (γ : ℝ) [Fact (0 < γ)]
    (b₁ : OrdPartition N₁) (m₁ : SectorPart q N₁) (m₂ : SectorPart q N₂)
    (hm₁ : ∀ i : Fin N₁, m₁.1 i < q * N₁ + b₁.lastVal) :
    coreOfSector q γ (N₁ + N₂)
        (cylOdot q γ b₁ (cylSectorOrbital q γ N₁ m₁) (cylSectorOrbital q γ N₂ m₂)) =
      cylSlaterCore q γ (concatOrd m₁.1 (shiftOrdPart (q * N₁ + b₁.lastVal) m₂.1)
        (fun i j ↦ (hm₁ i).le.trans (by
          rw [shiftOrdPart_apply]; exact Nat.le_add_right _ _))) := by
  have hlt : ∀ i j, m₁.1 i < shiftOrdPart (q * N₁ + b₁.lastVal) m₂.1 j := fun i j ↦ by
    rw [shiftOrdPart_apply]; exact (hm₁ i).trans_le (Nat.le_add_right _ _)
  rw [← cylSectorFromOrd_of_sectorPart q γ m₁, ← cylSectorFromOrd_of_sectorPart q γ m₂,
    cylOdot_apply, cylOrbitalShift_fromOrd,
    cylSymmTensorProd_fromOrd_of_lt q γ m₁.1 _ hlt, coreOfSector_cylSectorFromOrd]

private lemma coreOfSector_cylOrbitalShift_orbital {q N₂ : ℕ} (γ : ℝ) [Fact (0 < γ)] (S : ℕ)
    (m₂ : SectorPart q N₂) :
    coreOfSector q γ N₂ (cylOrbitalShift q γ S N₂ (cylSectorOrbital q γ N₂ m₂)) =
      cylSlaterCore q γ (shiftOrdPart S m₂.1) := by
  rw [← cylSectorFromOrd_of_sectorPart q γ m₂, cylOrbitalShift_fromOrd,
    coreOfSector_cylSectorFromOrd]

/-- Left Fock word matrix-element factorization across `cylOdot`: when `∀ z ∈ X ++ Y, z < S`
(`S = q * N₁ + b₁.lastVal`) and `u₁, u₂` have active orbitals `< S`,
`⟪u₁ ⊙ v₁, (c_X^* c_Y)(u₂ ⊙ v₂)⟫ = ⟪u₁, (c_X^* c_Y) u₂⟫ * ⟪v₁, v₂⟫`. -/
theorem inner_cylOdot_word_left (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    (b₁ : OrdPartition N₁) (X Y : List ℕ)
    (hXY : ∀ z ∈ X ++ Y, z < q * N₁ + b₁.lastVal)
    (u₁ u₂ : CylSectorSpace q γ N₁) (v₁ v₂ : CylSectorSpace q γ N₂)
    (hu₁ : ∀ m : SectorPart q N₁, ⟪cylSectorOrbital q γ N₁ m, u₁⟫_ℂ ≠ 0 →
      ∀ i : Fin N₁, m.1 i < q * N₁ + b₁.lastVal)
    (hu₂ : ∀ m : SectorPart q N₁, ⟪cylSectorOrbital q γ N₁ m, u₂⟫_ℂ ≠ 0 →
      ∀ i : Fin N₁, m.1 i < q * N₁ + b₁.lastVal) :
    ⟪(coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u₁ v₁) : CylFockSpace q γ),
      ((cylCreateList q γ X * cylAnnihilList q γ Y)
        (coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u₂ v₂)) : CylFockSpace q γ)⟫_ℂ =
      ⟪(coreOfSector q γ N₁ u₁ : CylFockSpace q γ),
        ((cylCreateList q γ X * cylAnnihilList q γ Y)
          (coreOfSector q γ N₁ u₂) : CylFockSpace q γ)⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  let S := q * N₁ + b₁.lastVal
  obtain ⟨W₁₂, hW₁₂, _⟩ := exists_clm_cylWord q γ X Y (N₁ + N₂)
  obtain ⟨W₁, hW₁, _⟩ := exists_clm_cylWord q γ X Y N₁
  let emb₁₂ := (cylFockOfSector q γ (N₁ + N₂)).toContinuousLinearMap
  let emb₁ := (cylFockOfSector q γ N₁).toContinuousLinearMap
  have hemb₁₂ : ∀ x, (coreOfSector q γ (N₁ + N₂) x : CylFockSpace q γ) = emb₁₂ x :=
    fun x ↦ coe_coreOfSector q γ (N₁ + N₂) x
  have hemb₁ : ∀ x, (coreOfSector q γ N₁ x : CylFockSpace q γ) = emb₁ x :=
    fun x ↦ coe_coreOfSector q γ N₁ x
  rw [hW₁₂, hW₁, hemb₁₂, hemb₁, ← one_mul ⟪emb₁₂ _, _⟫_ℂ]
  refine eq_of_basis_four_clm (S := S) γ v₁ v₂ hu₁ hu₂ 1 (cylOdot q γ b₁) emb₁₂ W₁₂ emb₁ W₁
    (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
    fun m₁ n₁ m₂ n₂ hm₁ hn₁ ↦ ?_
  simp only [one_mul, ContinuousLinearMap.id_apply]
  rw [← hemb₁₂, ← hemb₁, ← hW₁₂, ← hW₁,
    coreOfSector_cylOdot_orbital γ b₁ m₁ m₂ hm₁,
    coreOfSector_cylOdot_orbital γ b₁ n₁ n₂ hn₁,
    coe_cylSlaterCore, coreOfSector_cylSectorOrbital, coreOfSector_cylSectorOrbital,
    coe_cylSlaterCore]
  have hge_m : ∀ j, S ≤ shiftOrdPart S m₂.1 j := fun j ↦ by
    rw [shiftOrdPart_apply]; exact Nat.le_add_right S _
  have hge_n : ∀ j, S ≤ shiftOrdPart S n₂.1 j := fun j ↦ by
    rw [shiftOrdPart_apply]; exact Nat.le_add_right S _
  rw [inner_concatOrd_word_left_basis q γ X Y hXY m₁.1 n₁.1 _ _ hm₁ hn₁ hge_m hge_n]
  congr 1
  rw [← coe_cylSlaterCore, ← coreOfSector_cylOrbitalShift_orbital γ S m₂,
    ← coe_cylSlaterCore, ← coreOfSector_cylOrbitalShift_orbital γ S n₂,
    coe_coreOfSector, coe_coreOfSector, LinearIsometry.inner_map_map,
    LinearIsometry.inner_map_map]

/-- Right Fock word matrix-element factorization across `cylOdot`: when `∀ z ∈ X ++ Y, S ≤ z`
(`S = q * N₁ + b₁.lastVal`) and `u₁, u₂` have active orbitals `< S`,
`⟪u₁ ⊙ v₁, (c_X^* c_Y)(u₂ ⊙ v₂)⟫ = ⟪u₁, u₂⟫ * ⟪shift_S v₁, (c_X^* c_Y)(shift_S v₂)⟫`. -/
theorem inner_cylOdot_word_right (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    (b₁ : OrdPartition N₁) (X Y : List ℕ)
    (hXY : ∀ z ∈ X ++ Y, q * N₁ + b₁.lastVal ≤ z)
    (u₁ u₂ : CylSectorSpace q γ N₁) (v₁ v₂ : CylSectorSpace q γ N₂)
    (hu₁ : ∀ m : SectorPart q N₁, ⟪cylSectorOrbital q γ N₁ m, u₁⟫_ℂ ≠ 0 →
      ∀ i : Fin N₁, m.1 i < q * N₁ + b₁.lastVal)
    (hu₂ : ∀ m : SectorPart q N₁, ⟪cylSectorOrbital q γ N₁ m, u₂⟫_ℂ ≠ 0 →
      ∀ i : Fin N₁, m.1 i < q * N₁ + b₁.lastVal) :
    ⟪(coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u₁ v₁) : CylFockSpace q γ),
      ((cylCreateList q γ X * cylAnnihilList q γ Y)
        (coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u₂ v₂)) : CylFockSpace q γ)⟫_ℂ =
      ⟪u₁, u₂⟫_ℂ *
        ⟪(coreOfSector q γ N₂
            (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂ v₁) : CylFockSpace q γ),
          ((cylCreateList q γ X * cylAnnihilList q γ Y)
            (coreOfSector q γ N₂
              (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂ v₂)) : CylFockSpace q γ)⟫_ℂ := by
  let S := q * N₁ + b₁.lastVal
  obtain ⟨W₁₂, hW₁₂, _⟩ := exists_clm_cylWord q γ X Y (N₁ + N₂)
  obtain ⟨W₂, hW₂, _⟩ := exists_clm_cylWord q γ X Y N₂
  let emb₁₂ := (cylFockOfSector q γ (N₁ + N₂)).toContinuousLinearMap
  let emb₂_sh := (cylFockOfSector q γ N₂).toContinuousLinearMap.comp
    (cylOrbitalShift q γ S N₂).toContinuousLinearMap
  let W₂_sh := W₂.comp (cylOrbitalShift q γ S N₂).toContinuousLinearMap
  have hemb₁₂ : ∀ x, (coreOfSector q γ (N₁ + N₂) x : CylFockSpace q γ) = emb₁₂ x :=
    fun x ↦ coe_coreOfSector q γ (N₁ + N₂) x
  have hemb₂ : ∀ x, (coreOfSector q γ N₂ (cylOrbitalShift q γ S N₂ x) : CylFockSpace q γ) =
      emb₂_sh x := fun x ↦ coe_coreOfSector q γ N₂ (cylOrbitalShift q γ S N₂ x)
  have hW₂_sh : ∀ x, ((cylCreateList q γ X * cylAnnihilList q γ Y)
      (coreOfSector q γ N₂ (cylOrbitalShift q γ S N₂ x)) : CylFockSpace q γ) = W₂_sh x :=
    fun x ↦ hW₂ (cylOrbitalShift q γ S N₂ x)
  rw [hW₁₂, hW₂_sh, hemb₁₂, hemb₂, ← one_mul ⟪emb₁₂ _, _⟫_ℂ]
  refine eq_of_basis_four_clm (S := S) γ v₁ v₂ hu₁ hu₂ 1 (cylOdot q γ b₁) emb₁₂ W₁₂
    (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) emb₂_sh W₂_sh
    fun m₁ n₁ m₂ n₂ hm₁ hn₁ ↦ ?_
  simp only [one_mul, ContinuousLinearMap.id_apply]
  rw [← hemb₁₂, ← hemb₂, ← hW₁₂, ← hW₂_sh,
    coreOfSector_cylOdot_orbital γ b₁ m₁ m₂ hm₁,
    coreOfSector_cylOdot_orbital γ b₁ n₁ n₂ hn₁,
    coe_cylSlaterCore, coreOfSector_cylOrbitalShift_orbital γ S m₂,
    coreOfSector_cylOrbitalShift_orbital γ S n₂, coe_cylSlaterCore]
  have hge_m : ∀ j, S ≤ shiftOrdPart S m₂.1 j := fun j ↦ by
    rw [shiftOrdPart_apply]; exact Nat.le_add_right S _
  have hge_n : ∀ j, S ≤ shiftOrdPart S n₂.1 j := fun j ↦ by
    rw [shiftOrdPart_apply]; exact Nat.le_add_right S _
  rw [inner_concatOrd_word_right_basis q γ X Y hXY m₁.1 n₁.1 _ _ hm₁ hn₁ hge_m hge_n]
  refine congrArg (· * _) ?_
  rw [← coe_cylSlaterCore, ← coreOfSector_cylSectorOrbital,
    ← coe_cylSlaterCore, ← coreOfSector_cylSectorOrbital,
    coe_coreOfSector, coe_coreOfSector, LinearIsometry.inner_map_map]

private lemma exists_clm_annihil_sec (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (Y : List ℕ) :
    ∀ N : ℕ, ∃ (M : ℕ) (T : CylSectorSpace q γ N →L[ℂ] CylSectorSpace q γ M),
      ∀ v, cylAnnihilList q γ Y (coreOfSector q γ N v) = coreOfSector q γ M (T v) := by
  induction Y with
  | nil => intro N; exact ⟨N, ContinuousLinearMap.id ℂ _, fun _ ↦ by simp⟩
  | cons y Y ih =>
    intro N; obtain ⟨M, T, hT⟩ := ih N
    cases M with
    | zero =>
      refine ⟨0, 0, fun v ↦ ?_⟩
      rw [cylAnnihilList_cons, mul_apply_eq_comp, hT, cylAnnihil_coreOfSector_zero]; simp
    | succ M =>
      refine ⟨M, cylSectorAnnihil q γ M y ∘L T, fun v ↦ ?_⟩
      rw [cylAnnihilList_cons, mul_apply_eq_comp, hT, cylAnnihil_coreOfSector_succ]; rfl

private lemma exists_clm_create_sec (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (X : List ℕ) :
    ∀ M : ℕ, ∃ (K : ℕ) (S : CylSectorSpace q γ M →L[ℂ] CylSectorSpace q γ K),
      ∀ w, cylCreateList q γ X (coreOfSector q γ M w) = coreOfSector q γ K (S w) := by
  induction X with
  | nil => intro M; exact ⟨M, ContinuousLinearMap.id ℂ _, fun _ ↦ by simp⟩
  | cons x X ih =>
    intro M; obtain ⟨K, S, hS⟩ := ih (M + 1)
    refine ⟨K, S ∘L cylSectorCreate q γ M x, fun w ↦ ?_⟩
    rw [cylCreateList_cons, mul_apply_eq_comp, cylCreate_coreOfSector, hS]; rfl

private lemma exists_clm_two_words (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    (XA YA XB YB : List ℕ) (N : ℕ) :
    ∃ W : CylSectorSpace q γ N →L[ℂ] CylFockSpace q γ,
      ∀ v : CylSectorSpace q γ N,
        (((cylCreateList q γ XA * cylAnnihilList q γ YA) *
          (cylCreateList q γ XB * cylAnnihilList q γ YB))
            (coreOfSector q γ N v) : CylFockSpace q γ) = W v := by
  obtain ⟨M₁, T_B, hTB⟩ := exists_clm_annihil_sec q γ YB N
  obtain ⟨M₂, S_B, hSB⟩ := exists_clm_create_sec q γ XB M₁
  obtain ⟨M₃, T_A, hTA⟩ := exists_clm_annihil_sec q γ YA M₂
  obtain ⟨M₄, S_A, hSA⟩ := exists_clm_create_sec q γ XA M₃
  refine ⟨(cylFockOfSector q γ M₄).toContinuousLinearMap ∘L S_A ∘L T_A ∘L S_B ∘L T_B, fun v ↦ ?_⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hTB, hSB, hTA, hSA,
    coe_coreOfSector]
  rfl

private lemma right_word_concatOrd_step (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    {N₁ N₂ S : ℕ} (XB YB : List ℕ)
    (hB_supp : ∀ z ∈ XB ++ YB, S ≤ z) (hlenB : XB.length = YB.length)
    (q₁ : OrdPartition N₁) (q₂ : OrdPartition N₂)
    (hn₁ : ∀ i, q₁ i < S) (hq₂ : ∀ j, S ≤ q₂ j) (hle_n : ∀ i j, q₁ i ≤ q₂ j) :
    (cylCreateList q γ XB * cylAnnihilList q γ YB)
        (cylSlaterCore q γ (concatOrd q₁ q₂ hle_n)) =
      (Real.sqrt (q₁.occFact : ℝ) : ℂ)⁻¹ •
        cylCreateList q γ (createFromRight q₁)
          (cylCreateList q γ XB (cylAnnihilList q γ YB (cylSlaterCore q γ q₂))) := by
  have hlt_n : ∀ i j, q₁ i < q₂ j := fun i j ↦ (hn₁ i).trans_le (hq₂ j)
  have hsqrt_ne : (Real.sqrt (q₁.occFact : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr q₁.occFact_pos)).ne'
  have hcat_n : cylSlaterCore q γ (concatOrd q₁ q₂ hle_n) =
      (Real.sqrt (q₁.occFact : ℝ) : ℂ)⁻¹ •
        cylCreateList q γ (createFromRight q₁) (cylSlaterCore q γ q₂) := by
    rw [cylCreateList_createFromRight_lt q γ q₁ q₂ hlt_n hle_n, smul_smul,
      inv_mul_cancel₀ hsqrt_ne, one_smul]
  have hdisjBY : ∀ k ∈ YB, k ∉ createFromRight q₁ := fun k hk hm ↦ by
    obtain ⟨i, rfl⟩ := mem_createFromRight_exists hm
    exact absurd (hB_supp (q₁ i) (List.mem_append_right XB hk)) (not_le.mpr (hn₁ i))
  have hsign_even : (-1 : ℂ) ^ (q * (YB.length * (createFromRight q₁).length)) *
      (-1 : ℂ) ^ (q * (XB.length * (createFromRight q₁).length)) = 1 := by
    rw [length_createFromRight, hlenB, ← pow_add,
      show q * (YB.length * N₁) + q * (YB.length * N₁) = 2 * (q * (YB.length * N₁)) by ring,
      pow_mul, neg_one_sq, one_pow]
  rw [hcat_n, map_smul, mul_apply_eq_comp,
    cylAnnihilList_cylCreateList_of_disjoint q γ hdisjBY, map_smul,
    cylCreateList_comm q γ XB (createFromRight q₁), smul_smul, smul_smul,
    mul_assoc (Real.sqrt (q₁.occFact : ℝ) : ℂ)⁻¹, hsign_even, mul_one]

private lemma right_word_concatOrd_core_eq (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    {N₁ N₂ S : ℕ} (XB YB : List ℕ)
    (hB_supp : ∀ z ∈ XB ++ YB, S ≤ z) (hlenB : XB.length = YB.length)
    (q₁ : OrdPartition N₁) (q₂ : OrdPartition N₂)
    (hn₁ : ∀ i, q₁ i < S) (hq₂ : ∀ j, S ≤ q₂ j) (hle_n : ∀ i j, q₁ i ≤ q₂ j) :
    ((cylCreateList q γ XB * cylAnnihilList q γ YB)
        (cylSlaterCore q γ (concatOrd q₁ q₂ hle_n)) = 0 ∧
      (cylCreateList q γ XB * cylAnnihilList q γ YB) (cylSlaterCore q γ q₂) = 0) ∨
    ∃ (c : ℂ) (eta₂ : OrdPartition N₂) (_ : ∀ j, S ≤ eta₂ j) (hle_eta : ∀ i j, q₁ i ≤ eta₂ j),
      (cylCreateList q γ XB * cylAnnihilList q γ YB)
          (cylSlaterCore q γ (concatOrd q₁ q₂ hle_n)) =
        c • cylSlaterCore q γ (concatOrd q₁ eta₂ hle_eta) ∧
      (cylCreateList q γ XB * cylAnnihilList q γ YB) (cylSlaterCore q γ q₂) =
        c • cylSlaterCore q γ eta₂ := by
  have hstep := right_word_concatOrd_step q γ XB YB hB_supp hlenB q₁ q₂ hn₁ hq₂ hle_n
  rcases cylAnnihilList_cylSlaterCore_spec q γ YB q₂ with
      h0 | ⟨hBN, d₁, xi₂, hxi₂_occ, _, hxi₂_eq⟩
  · left
    refine ⟨?_, by rw [mul_apply_eq_comp, h0, map_zero]⟩
    rw [hstep, h0, map_zero, map_zero, smul_zero]
  · right
    obtain ⟨d₂, eta₂', heta₂'_occ, _, heta₂'_eq⟩ :=
      cylCreateList_cylSlaterCore_spec q γ XB xi₂
    have hN₂_eq : N₂ - YB.length + XB.length = N₂ := by omega
    obtain ⟨eta₂, heta₂_def⟩ : ∃ e : OrdPartition N₂, e = eta₂'.cast hN₂_eq := ⟨_, rfl⟩
    have hcore_eta₂ : cylSlaterCore q γ eta₂' = cylSlaterCore q γ eta₂ := by
      rw [heta₂_def]; exact (cylSlaterCore_cast_eq q γ hN₂_eq eta₂').symm
    have heta₂_ge : ∀ j : Fin N₂, S ≤ eta₂ j := by
      intro j; by_contra hlt_s
      have hpos : 0 < eta₂.occ (eta₂ j) := Finset.card_pos.mpr ⟨j, by simp⟩
      rw [heta₂_def] at hlt_s
      rw [heta₂_def, ordPartition_cast_occ_eq hN₂_eq eta₂', heta₂'_occ,
        (hxi₂_occ (eta₂'.cast hN₂_eq j)).2] at hpos
      have hq_o : q₂.occ (eta₂'.cast hN₂_eq j) = 0 := by
        rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _; have := hq₂ r; omega
      have hX_o : XB.count (eta₂'.cast hN₂_eq j) = 0 := List.count_eq_zero.mpr fun hm ↦
        hlt_s (hB_supp _ (List.mem_append_left YB hm))
      omega
    have hlt_n_eta₂ : ∀ i j, q₁ i < eta₂ j := fun i j ↦ (hn₁ i).trans_le (heta₂_ge j)
    have hle_n_eta₂ : ∀ i j, q₁ i ≤ eta₂ j := fun i j ↦ (hlt_n_eta₂ i j).le
    have hsqrt_ne : (Real.sqrt (q₁.occFact : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr q₁.occFact_pos)).ne'
    have hcancel_n : (Real.sqrt (q₁.occFact : ℝ) : ℂ)⁻¹ *
        (d₁ * d₂) * (Real.sqrt (q₁.occFact : ℝ) : ℂ) = d₁ * d₂ := by
      calc _ = (d₁ * d₂) * ((Real.sqrt (q₁.occFact : ℝ) : ℂ)⁻¹ *
            (Real.sqrt (q₁.occFact : ℝ) : ℂ)) := by ring
        _ = d₁ * d₂ := by rw [inv_mul_cancel₀ hsqrt_ne, mul_one]
    refine ⟨d₁ * d₂, eta₂, heta₂_ge, hle_n_eta₂, ?_, ?_⟩
    · rw [hstep, hxi₂_eq, map_smul, heta₂'_eq, hcore_eta₂, smul_smul, map_smul,
        cylCreateList_createFromRight_lt q γ q₁ eta₂ hlt_n_eta₂ hle_n_eta₂,
        smul_smul, smul_smul, hcancel_n]
    · rw [mul_apply_eq_comp, hxi₂_eq, map_smul, heta₂'_eq, hcore_eta₂, smul_smul]

private lemma inner_concatOrd_mul_sep_basis_ne (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    {N₁ N₂ S : ℕ} {A B : LocalObs}
    (hA_supp : ∀ z ∈ A.createList ++ A.annihilList, z < S)
    (hB_supp : ∀ z ∈ B.createList ++ B.annihilList, S ≤ z)
    (p₁ q₁ : OrdPartition N₁) (p₂ q₂ : OrdPartition N₂)
    (hm₁ : ∀ i, p₁ i < S) (hn₁ : ∀ i, q₁ i < S)
    (hp₂ : ∀ j, S ≤ p₂ j) (hq₂ : ∀ j, S ≤ q₂ j)
    (hle_m : ∀ i j, p₁ i ≤ p₂ j) (hle_n : ∀ i j, q₁ i ≤ q₂ j)
    (hlenB : B.createList.length ≠ B.annihilList.length) :
    ⟪cylSlaterFock q γ (concatOrd p₁ p₂ hle_m),
      ((cylCreateList q γ (B.createList ++ A.createList) *
        cylAnnihilList q γ (A.annihilList ++ B.annihilList))
        (cylSlaterCore q γ (concatOrd q₁ q₂ hle_n)) : CylFockSpace q γ)⟫_ℂ = 0 := by
  set cm0 := concatOrd p₁ p₂ hle_m
  set cn0 := concatOrd q₁ q₂ hle_n
  by_contra hne'
  obtain ⟨_, hocc, _⟩ := inner_cylSlaterFock_word_ne_zero γ hne'
  let M_top : ℕ := max S (B.maxSupp + 1) + max (p₂.lastVal + 1) (q₂.lastVal + 1)
  have hcnt_cat : ∀ (x₁ : OrdPartition N₁) (x₂ : OrdPartition N₂)
      (hx₁ : ∀ i, x₁ i < S) (hx₂ : ∀ j, S ≤ x₂ j) (hx_le : ∀ i j, x₁ i ≤ x₂ j)
      (hx_top : ∀ j, x₂ j < M_top),
      ∑ k ∈ Finset.Ico S M_top, (concatOrd x₁ x₂ hx_le).occ k = N₂ := by
    intro x₁ x₂ hx₁ hx₂ hx_le hx_top
    simp_rw [concatOrd_occ_eq]; rw [Finset.sum_add_distrib]
    have h0_1 : ∑ k ∈ Finset.Ico S M_top, x₁.occ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; have := hx₁ i; have := (Finset.mem_Ico.mp hk).1; omega
    rw [h0_1, zero_add]
    simp only [OrdPartition.occ_def, Finset.card_filter]; rw [Finset.sum_comm]
    calc ∑ j : Fin N₂, ∑ k ∈ Finset.Ico S M_top, (if x₂ j = k then 1 else 0)
        = ∑ _j : Fin N₂, 1 := Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_ite_eq]; simp [Finset.mem_Ico.mpr ⟨hx₂ j, hx_top j⟩]
      _ = N₂ := by simp
  have hcnt_cm := hcnt_cat p₁ p₂ hm₁ hp₂ hle_m fun j ↦ by
    have := p₂.le_lastVal j; dsimp [M_top]; omega
  have hcnt_cn := hcnt_cat q₁ q₂ hn₁ hq₂ hle_n fun j ↦ by
    have := q₂.le_lastVal j; dsimp [M_top]; omega
  have hlist_cnt : ∀ (L : List ℕ), (∀ x ∈ L, S ≤ x ∧ x < M_top) →
      ∑ k ∈ Finset.Ico S M_top, L.count k = L.length := by
    intro L; induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hL
      have hx := hL x List.mem_cons_self
      have hxs := ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
      have hstep : ∑ k ∈ Finset.Ico S M_top, (x :: xs).count k =
          ∑ k ∈ Finset.Ico S M_top, (xs.count k + if k = x then 1 else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases hkx : k = x
          · subst hkx; simp [List.count_cons_self]
          · rw [List.count_cons_of_ne (Ne.symm hkx)]; simp [hkx]
      rw [hstep, Finset.sum_add_distrib, hxs, Finset.sum_ite_eq']
      simp [Finset.mem_Ico.mpr hx, List.length_cons]
  have hBX_cnt : ∑ k ∈ Finset.Ico S M_top, B.createList.count k = B.createList.length :=
    hlist_cnt B.createList fun x hx ↦ ⟨hB_supp x (List.mem_append_left _ hx), by
      have := B.le_maxSupp_of_mem_create hx; dsimp [M_top]; omega⟩
  have hBY_cnt : ∑ k ∈ Finset.Ico S M_top, B.annihilList.count k = B.annihilList.length :=
    hlist_cnt B.annihilList fun x hx ↦ ⟨hB_supp x (List.mem_append_right _ hx), by
      have := B.le_maxSupp_of_mem_annihil hx; dsimp [M_top]; omega⟩
  have hpt : ∀ k ∈ Finset.Ico S M_top,
      cm0.occ k + B.annihilList.count k = cn0.occ k + B.createList.count k := by
    intro k hk
    have hkS := (Finset.mem_Ico.mp hk).1
    have hAX0 : A.createList.count k = 0 := List.count_eq_zero.mpr fun hm ↦
      not_lt.mpr hkS (hA_supp k (List.mem_append_left _ hm))
    have hAY0 : A.annihilList.count k = 0 := List.count_eq_zero.mpr fun hm ↦
      not_lt.mpr hkS (hA_supp k (List.mem_append_right _ hm))
    have hk_occ := hocc k
    simp only [List.count_append, hAX0, hAY0, add_zero, zero_add] at hk_occ
    omega
  have hsum_eq := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcnt_cm, hcnt_cn, hBX_cnt, hBY_cnt]
    at hsum_eq
  omega

private lemma inner_concatOrd_two_obs_basis (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    {N₁ N₂ S : ℕ} {A B : LocalObs} (hA : A.maxSupp < S) (hB : S ≤ B.minSupp)
    (p₁ q₁ : OrdPartition N₁) (p₂ q₂ : OrdPartition N₂)
    (hm₁ : ∀ i, p₁ i < S) (hn₁ : ∀ i, q₁ i < S)
    (hp₂ : ∀ j, S ≤ p₂ j) (hq₂ : ∀ j, S ≤ q₂ j)
    (hle_m : ∀ i j, p₁ i ≤ p₂ j) (hle_n : ∀ i j, q₁ i ≤ q₂ j) :
    ⟪cylSlaterFock q γ (concatOrd p₁ p₂ hle_m),
      (((cylCreateList q γ A.createList * cylAnnihilList q γ A.annihilList) *
        (cylCreateList q γ B.createList * cylAnnihilList q γ B.annihilList))
          (cylSlaterCore q γ (concatOrd q₁ q₂ hle_n)) : CylFockSpace q γ)⟫_ℂ =
      ⟪cylSlaterFock q γ p₁,
        ((cylCreateList q γ A.createList * cylAnnihilList q γ A.annihilList)
          (cylSlaterCore q γ q₁) : CylFockSpace q γ)⟫_ℂ *
      ⟪cylSlaterFock q γ p₂,
        ((cylCreateList q γ B.createList * cylAnnihilList q γ B.annihilList)
          (cylSlaterCore q γ q₂) : CylFockSpace q γ)⟫_ℂ := by
  have hA_supp : ∀ z ∈ A.createList ++ A.annihilList, z < S := fun z hz ↦ by
    have hm : z ∈ A.supp := by
      rw [LocalObs.supp_def, ← List.toFinset_append]; exact List.mem_toFinset.mpr hz
    exact (A.le_maxSupp_of_mem hm).trans_lt hA
  have hB_supp : ∀ z ∈ B.createList ++ B.annihilList, S ≤ z := fun z hz ↦ by
    have hm : z ∈ B.supp := by
      rw [LocalObs.supp_def, ← List.toFinset_append]; exact List.mem_toFinset.mpr hz
    exact hB.trans (B.minSupp_le_of_mem hm)
  by_cases hlenB : B.createList.length = B.annihilList.length
  · rw [mul_apply_eq_comp]
    rcases right_word_concatOrd_core_eq q γ B.createList B.annihilList hB_supp hlenB
        q₁ q₂ hn₁ hq₂ hle_n with ⟨h10, h20⟩ | ⟨c, eta₂, heta₂_ge, hle_n_eta₂, h1c, h2c⟩
    · rw [h10, h20, map_zero, ZeroMemClass.coe_zero, inner_zero_right, inner_zero_right, mul_zero]
    · rw [h1c, h2c, map_smul, Submodule.coe_smul, Submodule.coe_smul, coe_cylSlaterCore,
        inner_smul_right, inner_smul_right,
        inner_concatOrd_word_left_basis q γ A.createList A.annihilList hA_supp p₁ q₁ p₂ eta₂
          hm₁ hn₁ hp₂ heta₂_ge hle_m hle_n_eta₂]
      generalize ⟪cylSlaterFock q γ p₁,
          ((cylCreateList q γ A.createList * cylAnnihilList q γ A.annihilList)
            (cylSlaterCore q γ q₁) : CylFockSpace q γ)⟫_ℂ = zA
      generalize ⟪cylSlaterFock q γ p₂, cylSlaterFock q γ eta₂⟫_ℂ = zB
      ring
  · have hR0 := inner_cylSlaterFock_word_eq_zero_of_length_ne (q := q) γ p₂ q₂ hlenB
    have hL0 := inner_concatOrd_mul_sep_basis_ne q γ hA_supp hB_supp p₁ q₁ p₂ q₂
      hm₁ hn₁ hp₂ hq₂ hle_m hle_n hlenB
    have hmul_eq :
        ((cylCreateList q γ A.createList * cylAnnihilList q γ A.annihilList) *
          (cylCreateList q γ B.createList * cylAnnihilList q γ B.annihilList))
            (cylSlaterCore q γ (concatOrd q₁ q₂ hle_n)) =
        ((-1 : ℂ) ^ (q * (A.annihilList.length * B.createList.length))) •
          ((cylCreateList q γ (B.createList ++ A.createList) *
            cylAnnihilList q γ (A.annihilList ++ B.annihilList))
            (cylSlaterCore q γ (concatOrd q₁ q₂ hle_n))) := by
      rw [← LocalObs.toEnd_def, ← LocalObs.toEnd_def]
      exact LocalObs.toEnd_mul_apply_of_sep q γ (hA.trans_le hB) _
    rw [hmul_eq, Submodule.coe_smul, inner_smul_right, hL0, hR0, mul_zero, mul_zero]

private lemma inner_cylOdot_mul_sep_orbital (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    (b₁ : OrdPartition N₁) {A B : LocalObs}
    (hA : A.maxSupp < q * N₁ + b₁.lastVal) (hB : q * N₁ + b₁.lastVal ≤ B.minSupp)
    (W_AB : CylSectorSpace q γ (N₁ + N₂) →L[ℂ] CylFockSpace q γ)
    (hW_AB : ∀ v, (((cylCreateList q γ A.createList * cylAnnihilList q γ A.annihilList) *
      (cylCreateList q γ B.createList * cylAnnihilList q γ B.annihilList))
        (coreOfSector q γ (N₁ + N₂) v) : CylFockSpace q γ) = W_AB v)
    (W_A : CylSectorSpace q γ N₁ →L[ℂ] CylFockSpace q γ)
    (hW_A : ∀ v, ((cylCreateList q γ A.createList * cylAnnihilList q γ A.annihilList)
      (coreOfSector q γ N₁ v) : CylFockSpace q γ) = W_A v)
    (W_B : CylSectorSpace q γ N₂ →L[ℂ] CylFockSpace q γ)
    (hW_B : ∀ v, ((cylCreateList q γ B.createList * cylAnnihilList q γ B.annihilList)
      (coreOfSector q γ N₂ v) : CylFockSpace q γ) = W_B v)
    (m₁ n₁ : SectorPart q N₁) (m₂ n₂ : SectorPart q N₂)
    (hm₁ : ∀ i, m₁.1 i < q * N₁ + b₁.lastVal) (hn₁ : ∀ i, n₁.1 i < q * N₁ + b₁.lastVal) :
    (1 : ℂ) *
      ⟪(cylFockOfSector q γ (N₁ + N₂)).toContinuousLinearMap
          (cylOdot q γ b₁ (cylSectorOrbital q γ N₁ m₁) (cylSectorOrbital q γ N₂ m₂)),
        W_AB (cylOdot q γ b₁ (cylSectorOrbital q γ N₁ n₁) (cylSectorOrbital q γ N₂ n₂))⟫_ℂ =
      ⟪(cylFockOfSector q γ N₁).toContinuousLinearMap (cylSectorOrbital q γ N₁ m₁),
        W_A (cylSectorOrbital q γ N₁ n₁)⟫_ℂ *
      ⟪((cylFockOfSector q γ N₂).toContinuousLinearMap.comp
          (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂).toContinuousLinearMap)
          (cylSectorOrbital q γ N₂ m₂),
        (W_B.comp (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂).toContinuousLinearMap)
          (cylSectorOrbital q γ N₂ n₂)⟫_ℂ := by
  have h1a : (cylFockOfSector q γ (N₁ + N₂)).toContinuousLinearMap
      (cylOdot q γ b₁ (cylSectorOrbital q γ N₁ m₁) (cylSectorOrbital q γ N₂ m₂)) =
      cylSlaterFock q γ (concatOrd m₁.1 (shiftOrdPart (q * N₁ + b₁.lastVal) m₂.1)
        (fun i j ↦ (hm₁ i).le.trans (by rw [shiftOrdPart_apply]; exact Nat.le_add_right _ _))) := by
    rw [LinearIsometry.coe_toContinuousLinearMap, ← coe_coreOfSector,
      coreOfSector_cylOdot_orbital γ b₁ m₁ m₂ hm₁, coe_cylSlaterCore]
  have h1b : W_AB (cylOdot q γ b₁ (cylSectorOrbital q γ N₁ n₁) (cylSectorOrbital q γ N₂ n₂)) =
      (((cylCreateList q γ A.createList * cylAnnihilList q γ A.annihilList) *
        (cylCreateList q γ B.createList * cylAnnihilList q γ B.annihilList))
          (cylSlaterCore q γ (concatOrd n₁.1 (shiftOrdPart (q * N₁ + b₁.lastVal) n₂.1)
            (fun i j ↦ (hn₁ i).le.trans
              (by rw [shiftOrdPart_apply]; exact Nat.le_add_right _ _)))) : CylFockSpace q γ) := by
    rw [← hW_AB, coreOfSector_cylOdot_orbital γ b₁ n₁ n₂ hn₁]
  have h2a : (cylFockOfSector q γ N₁).toContinuousLinearMap (cylSectorOrbital q γ N₁ m₁) =
      cylSlaterFock q γ m₁.1 := by
    rw [LinearIsometry.coe_toContinuousLinearMap, ← coe_coreOfSector,
      coreOfSector_cylSectorOrbital, coe_cylSlaterCore]
  have h2b : W_A (cylSectorOrbital q γ N₁ n₁) =
      ((cylCreateList q γ A.createList * cylAnnihilList q γ A.annihilList)
        (cylSlaterCore q γ n₁.1) : CylFockSpace q γ) := by
    rw [← hW_A, coreOfSector_cylSectorOrbital]
  have h3a : ((cylFockOfSector q γ N₂).toContinuousLinearMap.comp
      (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂).toContinuousLinearMap)
        (cylSectorOrbital q γ N₂ m₂) =
      cylSlaterFock q γ (shiftOrdPart (q * N₁ + b₁.lastVal) m₂.1) := by
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.coe_toContinuousLinearMap, ← coe_coreOfSector,
      coreOfSector_cylOrbitalShift_orbital γ _ m₂, coe_cylSlaterCore]
  have h3b : (W_B.comp (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂).toContinuousLinearMap)
      (cylSectorOrbital q γ N₂ n₂) =
      ((cylCreateList q γ B.createList * cylAnnihilList q γ B.annihilList)
        (cylSlaterCore q γ (shiftOrdPart (q * N₁ + b₁.lastVal) n₂.1)) : CylFockSpace q γ) := by
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, ← hW_B,
      coreOfSector_cylOrbitalShift_orbital γ _ n₂]
  have hp₂ : ∀ j, q * N₁ + b₁.lastVal ≤ shiftOrdPart (q * N₁ + b₁.lastVal) m₂.1 j := fun j ↦ by
    rw [shiftOrdPart_apply]; exact Nat.le_add_right _ _
  have hq₂ : ∀ j, q * N₁ + b₁.lastVal ≤ shiftOrdPart (q * N₁ + b₁.lastVal) n₂.1 j := fun j ↦ by
    rw [shiftOrdPart_apply]; exact Nat.le_add_right _ _
  exact (one_mul _).trans ((congrArg₂ (inner ℂ) h1a h1b).trans
    ((inner_concatOrd_two_obs_basis q γ hA hB m₁.1 n₁.1 _ _ hm₁ hn₁ hp₂ hq₂ _ _).trans
      (congrArg₂ (· * ·) (congrArg₂ (inner ℂ) h2a.symm h2b.symm)
        (congrArg₂ (inner ℂ) h3a.symm h3b.symm))))

/-- Two-observable factorization across `cylOdot`: when `A.maxSupp < S ≤ B.minSupp`
(`S = q * N₁ + b₁.lastVal`) and `u₁, u₂` have active orbitals `< S`,
`⟪u₁ ⊙ v₁, (A B)(u₂ ⊙ v₂)⟫ = ⟪u₁, A u₂⟫ * ⟪shift_S v₁, B (shift_S v₂)⟫`. -/
theorem inner_cylOdot_mul_sep (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    (b₁ : OrdPartition N₁) {A B : LocalObs}
    (hA : A.maxSupp < q * N₁ + b₁.lastVal) (hB : q * N₁ + b₁.lastVal ≤ B.minSupp)
    (u₁ u₂ : CylSectorSpace q γ N₁) (v₁ v₂ : CylSectorSpace q γ N₂)
    (hu₁ : ∀ m : SectorPart q N₁, ⟪cylSectorOrbital q γ N₁ m, u₁⟫_ℂ ≠ 0 →
      ∀ i : Fin N₁, m.1 i < q * N₁ + b₁.lastVal)
    (hu₂ : ∀ m : SectorPart q N₁, ⟪cylSectorOrbital q γ N₁ m, u₂⟫_ℂ ≠ 0 →
      ∀ i : Fin N₁, m.1 i < q * N₁ + b₁.lastVal) :
    ⟪(coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u₁ v₁) : CylFockSpace q γ),
      ((A.toEnd q γ * B.toEnd q γ)
        (coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u₂ v₂)) : CylFockSpace q γ)⟫_ℂ =
      ⟪(coreOfSector q γ N₁ u₁ : CylFockSpace q γ),
        (A.toEnd q γ (coreOfSector q γ N₁ u₂) : CylFockSpace q γ)⟫_ℂ *
        ⟪(coreOfSector q γ N₂
            (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂ v₁) : CylFockSpace q γ),
          (B.toEnd q γ
            (coreOfSector q γ N₂
              (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂ v₂)) : CylFockSpace q γ)⟫_ℂ := by
  obtain ⟨W_AB, hW_AB⟩ := exists_clm_two_words q γ A.createList A.annihilList
    B.createList B.annihilList (N₁ + N₂)
  obtain ⟨W_A, hW_A, _⟩ := exists_clm_cylWord q γ A.createList A.annihilList N₁
  obtain ⟨W_B, hW_B, _⟩ := exists_clm_cylWord q γ B.createList B.annihilList N₂
  have h1a : (coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u₁ v₁) : CylFockSpace q γ) =
      (cylFockOfSector q γ (N₁ + N₂)).toContinuousLinearMap (cylOdot q γ b₁ u₁ v₁) :=
    coe_coreOfSector q γ (N₁ + N₂) _
  have h1b : ((A.toEnd q γ * B.toEnd q γ)
      (coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u₂ v₂)) : CylFockSpace q γ) =
      W_AB (cylOdot q γ b₁ u₂ v₂) := by
    rw [LocalObs.toEnd_def q γ A, LocalObs.toEnd_def q γ B]; exact hW_AB _
  have h2a : (coreOfSector q γ N₁ u₁ : CylFockSpace q γ) =
      (cylFockOfSector q γ N₁).toContinuousLinearMap u₁ := coe_coreOfSector q γ N₁ u₁
  have h2b : (A.toEnd q γ (coreOfSector q γ N₁ u₂) : CylFockSpace q γ) = W_A u₂ := by
    rw [LocalObs.toEnd_def q γ A]; exact hW_A u₂
  have h3a : (coreOfSector q γ N₂
      (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂ v₁) : CylFockSpace q γ) =
      ((cylFockOfSector q γ N₂).toContinuousLinearMap.comp
        (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂).toContinuousLinearMap) v₁ :=
    coe_coreOfSector q γ N₂ _
  have h3b : (B.toEnd q γ (coreOfSector q γ N₂
      (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂ v₂)) : CylFockSpace q γ) =
      (W_B.comp (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂).toContinuousLinearMap) v₂ := by
    rw [LocalObs.toEnd_def q γ B]; exact hW_B _
  have hmain := eq_of_basis_four_clm (S := q * N₁ + b₁.lastVal) γ v₁ v₂ hu₁ hu₂ 1
    (cylOdot q γ b₁) (cylFockOfSector q γ (N₁ + N₂)).toContinuousLinearMap W_AB
    (cylFockOfSector q γ N₁).toContinuousLinearMap W_A
    ((cylFockOfSector q γ N₂).toContinuousLinearMap.comp
      (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂).toContinuousLinearMap)
    (W_B.comp (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂).toContinuousLinearMap)
    (inner_cylOdot_mul_sep_orbital q γ b₁ hA hB W_AB hW_AB W_A hW_A W_B hW_B)
  exact (congrArg₂ (inner ℂ) h1a h1b).trans
    (((one_mul _).symm.trans hmain).trans
      (congrArg₂ (· * ·) (congrArg₂ (inner ℂ) h2a.symm h2b.symm)
        (congrArg₂ (inner ℂ) h3a.symm h3b.symm)))

end AlgebraicOdotFactorization

end Papers.arxiv_2601_12165

end
