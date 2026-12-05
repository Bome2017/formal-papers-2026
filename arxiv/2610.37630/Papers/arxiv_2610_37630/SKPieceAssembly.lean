module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.SKColorCoding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduced Polynomial Piece Assembly for Colorful SK Clusters

Formalization under standard Lean axioms of the reduced polynomial piece-combination algebra and
exact accepting-coefficient identity in Section 4.3 ("Combining the pieces", L1053–1184) of
Qiang Wu, *"Approximate Counting for Mixed $p$-Spin
Glasses in Weak External Fields via Cluster Expansion"* (`arXiv:2610.37630v1`).

## Main declarations

- `Papers.arxiv_2610_37630.degState`, `Papers.arxiv_2610_37630.degStateAdd`,
  `Papers.arxiv_2610_37630.degState_add`, `Papers.arxiv_2610_37630.degState_sum`,
  `Papers.arxiv_2610_37630.degState_eq_four_iff`,
  `Papers.arxiv_2610_37630.degState_mem_acceptZero_iff`.
- `Papers.arxiv_2610_37630.SKArrayIdx`, `Papers.arxiv_2610_37630.card_skArrayIdx`,
  `Papers.arxiv_2610_37630.SKArray`, `Papers.arxiv_2610_37630.skArrayMul`.
- `Papers.arxiv_2610_37630.skPiecePoly`, `Papers.arxiv_2610_37630.skPiecePoly_eq_sum_pieces`,
  `Papers.arxiv_2610_37630.skExpIter`, `Papers.arxiv_2610_37630.skExpPoly`,
  `Papers.arxiv_2610_37630.skAssembledPoly`, `Papers.arxiv_2610_37630.skAcceptingSum`,
  `Papers.arxiv_2610_37630.skAcceptingSum_eq_colorfulGraphSum`.

## Source correspondence & errata

- `main.tex` (`arXiv:2610.37630v1`), Section 4.3
  (`\eqref{eq:sk-piece-polynomial}`–`\eqref{eq:sk-array-size}`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset
open scoped BigOperators

section DegreeStateAlgebra
/-- Degree-state reduction `degState d : Fin 6` (`\eqref{eq:sk-degree-reduction}`). -/
def degState (d : ℕ) : Fin 6 := if h : d ≤ 3 then ⟨d, by omega⟩ else if d % 2 = 0 then 4 else 5
lemma degState_def (d : ℕ) :
    degState d = if h : d ≤ 3 then ⟨d, by omega⟩ else if d % 2 = 0 then 4 else 5 := by
  unfold degState; rfl
@[simp] lemma degState_zero : degState 0 = 0 := by decide
@[simp] lemma degState_one : degState 1 = 1 := by decide
@[simp] lemma degState_two : degState 2 = 2 := by decide
@[simp] lemma degState_three : degState 3 = 3 := by decide
@[simp] lemma degState_val (x : Fin 6) : degState x.1 = x := by fin_cases x <;> decide
/-- Reduced addition on degree states $\mathrm{Fin}\,6$ induced by $y_a^6 = y_a^4$. -/
def degStateAdd (x y : Fin 6) : Fin 6 := degState (x.1 + y.1)
lemma degStateAdd_def (x y : Fin 6) : degStateAdd x y = degState (x.1 + y.1) := by
  unfold degStateAdd; rfl
/-- Homomorphism law `degState (a + b) = degStateAdd (degState a) (degState b)`. -/
lemma degState_add (a b : ℕ) : degState (a + b) = degStateAdd (degState a) (degState b) := by
  rw [degStateAdd_def]; unfold degState at *; apply Fin.ext; split_ifs <;> simp at * <;> omega
lemma degStateAdd_comm (x y : Fin 6) : degStateAdd x y = degStateAdd y x := by
  simp [degStateAdd_def, add_comm]
lemma degStateAdd_assoc (x y z : Fin 6) :
    degStateAdd (degStateAdd x y) z = degStateAdd x (degStateAdd y z) := by
  rw [← degState_val x, ← degState_val y, ← degState_val z, ← degState_add, ← degState_add,
    add_assoc, degState_add, degState_add]
@[simp] lemma zero_degStateAdd (x : Fin 6) : degStateAdd 0 x = x := by simp [degStateAdd_def]
@[simp] lemma degStateAdd_zero (x : Fin 6) : degStateAdd x 0 = x := by simp [degStateAdd_def]
/-- Commutativity instance for folding `degStateAdd` over finite sets. -/
instance instCommutativeDegStateAdd : Std.Commutative degStateAdd := ⟨degStateAdd_comm⟩
/-- Associativity instance for folding `degStateAdd` over finite sets. -/
instance instAssociativeDegStateAdd : Std.Associative degStateAdd := ⟨degStateAdd_assoc⟩
/-- Degree state of a finite sum equals the `Finset.fold` of individual degree states. -/
lemma degState_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    degState (∑ i ∈ s, f i) = s.fold degStateAdd 0 (fun i ↦ degState (f i)) := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => rw [sum_insert ha, fold_insert ha, degState_add, ih]
/-- State $4$ characterizes even degrees $d \ge 4$. -/
lemma degState_eq_four_iff (d : ℕ) : degState d = 4 ↔ Even d ∧ 4 ≤ d := by
  unfold degState; rw [Nat.even_iff]; split_ifs <;> simp [Fin.ext_iff] <;> omega
/-- Membership in the accepting state set $\{0, 2, 4\}$ characterizes even degrees. -/
lemma degState_mem_acceptZero_iff (d : ℕ) :
    degState d ∈ ({0, 2, 4} : Finset (Fin 6)) ↔ Even d := by
  unfold degState; rw [Nat.even_iff]; split_ifs <;> simp [Fin.ext_iff] <;> omega
variable {N : ℕ} {A : Finset (Fin N)}
/-- Pointwise degree-state addition on `enlargedSet A → Fin 6`. -/
def degVecAdd (d₁ d₂ : enlargedSet A → Fin 6) : enlargedSet A → Fin 6 :=
  fun u ↦ degStateAdd (d₁ u) (d₂ u)
lemma degVecAdd_def (d₁ d₂ : enlargedSet A → Fin 6) :
    degVecAdd d₁ d₂ = fun u ↦ degStateAdd (d₁ u) (d₂ u) := by unfold degVecAdd; rfl
@[simp] lemma degVecAdd_apply (d₁ d₂ : enlargedSet A → Fin 6) (u : enlargedSet A) :
    degVecAdd d₁ d₂ u = degStateAdd (d₁ u) (d₂ u) := by unfold degVecAdd; rfl
lemma degVecAdd_comm (d₁ d₂ : enlargedSet A → Fin 6) : degVecAdd d₁ d₂ = degVecAdd d₂ d₁ :=
  funext fun _ ↦ degStateAdd_comm _ _
lemma degVecAdd_assoc (d₁ d₂ d₃ : enlargedSet A → Fin 6) :
    degVecAdd (degVecAdd d₁ d₂) d₃ = degVecAdd d₁ (degVecAdd d₂ d₃) :=
  funext fun _ ↦ degStateAdd_assoc _ _ _
@[simp] lemma zero_degVecAdd (d : enlargedSet A → Fin 6) : degVecAdd (fun _ ↦ 0) d = d :=
  funext fun _ ↦ zero_degStateAdd _
@[simp] lemma degVecAdd_zero (d : enlargedSet A → Fin 6) : degVecAdd d (fun _ ↦ 0) = d :=
  funext fun _ ↦ degStateAdd_zero _
end DegreeStateAlgebra

section CoefficientArray
/-- Coefficient index $(k, S, d)$ for reduced piece polynomials (`\eqref{eq:sk-array-size}`). -/
abbrev SKArrayIdx (N : ℕ) (A : Finset (Fin N)) (L : ℕ) : Type :=
  Fin (L + 1) × Finset (Fin (2 * L)) × (enlargedSet A → Fin 6)
/-- Exact entry count $K_{b,L} = (L + 1) 2^{2L} 6^{|A| + 1}$ (`\eqref{eq:sk-array-size}`). -/
lemma card_skArrayIdx (N : ℕ) (A : Finset (Fin N)) (L : ℕ) :
    Fintype.card (SKArrayIdx N A L) = (L + 1) * 2 ^ (2 * L) * 6 ^ (A.card + 1) := by
  simp [Fintype.card_prod, Fintype.card_finset, card_enlargedSet, mul_assoc]
/-- Real coefficient array storing a reduced polynomial on `SKArrayIdx N A L`. -/
abbrev SKArray (N : ℕ) (A : Finset (Fin N)) (L : ℕ) : Type := SKArrayIdx N A L → ℝ
variable {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
/-- Truncated monomial term $c \, t^k x_S y^d$ in `SKArray N A L` ($0$ when $k > L$). -/
noncomputable def skArrayTerm (k : ℕ) (S : Finset (Fin (2 * L))) (d : enlargedSet A → Fin 6)
    (c : ℝ) : SKArray N A L := fun idx ↦ if idx.1.1 = k ∧ idx.2.1 = S ∧ idx.2.2 = d then c else 0
lemma skArrayTerm_def (k : ℕ) (S : Finset (Fin (2 * L))) (d : enlargedSet A → Fin 6) (c : ℝ) :
    skArrayTerm k S d c = fun idx ↦ if idx.1.1 = k ∧ idx.2.1 = S ∧ idx.2.2 = d then c else 0 := by
  unfold skArrayTerm; rfl
@[simp] lemma skArrayTerm_apply (k : ℕ) (S : Finset (Fin (2 * L))) (d : enlargedSet A → Fin 6)
    (c : ℝ) (idx : SKArrayIdx N A L) :
    skArrayTerm k S d c idx = if idx.1.1 = k ∧ idx.2.1 = S ∧ idx.2.2 = d then c else 0 := by
  unfold skArrayTerm; rfl
/-- Single-entry coefficient array equal to `c` at `idx₀` and `0` elsewhere. -/
noncomputable def skArraySingle (idx₀ : SKArrayIdx N A L) (c : ℝ) : SKArray N A L :=
  fun idx ↦ if idx = idx₀ then c else 0
lemma skArraySingle_def (idx₀ : SKArrayIdx N A L) (c : ℝ) :
    skArraySingle idx₀ c = fun idx ↦ if idx = idx₀ then c else 0 := by unfold skArraySingle; rfl
@[simp] lemma skArraySingle_apply (idx₀ idx : SKArrayIdx N A L) (c : ℝ) :
    skArraySingle idx₀ c idx = if idx = idx₀ then c else 0 := by unfold skArraySingle; rfl
lemma skArraySingle_eq_term (idx₀ : SKArrayIdx N A L) (c : ℝ) : skArraySingle idx₀ c =
    skArrayTerm idx₀.1.1 idx₀.2.1 idx₀.2.2 c := by ext; simp [Prod.ext_iff, Fin.ext_iff]
/-- Zero coefficient array. -/
noncomputable def skArrayZero : SKArray N A L := fun _ ↦ 0
lemma skArrayZero_def : (skArrayZero : SKArray N A L) = fun _ ↦ 0 := by unfold skArrayZero; rfl
@[simp] lemma skArrayZero_apply (idx : SKArrayIdx N A L) : skArrayZero idx = 0 := by
  unfold skArrayZero; rfl
@[simp] lemma skArrayTerm_zero (k : ℕ) (S : Finset (Fin (2 * L))) (d : enlargedSet A → Fin 6) :
    skArrayTerm k S d 0 = skArrayZero := by ext; simp
lemma skArrayTerm_of_gt {k : ℕ} (hk : L < k) (S : Finset (Fin (2 * L)))
    (d : enlargedSet A → Fin 6) (c : ℝ) : skArrayTerm k S d c = skArrayZero := by
  ext idx; have := idx.1.isLt; simp [show idx.1.1 ≠ k by omega]
lemma skArrayTerm_sum {ι : Type*} (k : ℕ) (S : Finset (Fin (2 * L))) (d : enlargedSet A → Fin 6)
    (s : Finset ι) (f : ι → ℝ) :
    skArrayTerm k S d (∑ i ∈ s, f i) = ∑ i ∈ s, skArrayTerm k S d (f i) := by
  ext idx; by_cases h : idx.1.1 = k ∧ idx.2.1 = S ∧ idx.2.2 = d <;> simp [h]
/-- Multiplicative identity coefficient array ($1$ at $(0, \varnothing, 0)$ and $0$ elsewhere). -/
noncomputable def skArrayOne : SKArray N A L := fun idx ↦ if idx = (0, ∅, fun _ ↦ 0) then 1 else 0
lemma skArrayOne_def : (skArrayOne : SKArray N A L) =
    fun idx ↦ if idx = (0, ∅, fun _ ↦ 0) then 1 else 0 := by unfold skArrayOne; rfl
@[simp] lemma skArrayOne_apply (idx : SKArrayIdx N A L) :
    skArrayOne idx = if idx = (0, ∅, fun _ ↦ 0) then 1 else 0 := by unfold skArrayOne; rfl
lemma skArrayOne_eq_term : (skArrayOne : SKArray N A L) = skArrayTerm 0 ∅ (fun _ ↦ 0) 1 := by
  rw [skArrayOne_def, ← skArraySingle_def, skArraySingle_eq_term]; rfl
/-- Pointwise sum of two coefficient arrays. -/
noncomputable def skArrayAdd (F G : SKArray N A L) : SKArray N A L := fun idx ↦ F idx + G idx
lemma skArrayAdd_def (F G : SKArray N A L) : skArrayAdd F G = fun idx ↦ F idx + G idx := by
  unfold skArrayAdd; rfl
@[simp] lemma skArrayAdd_apply (F G : SKArray N A L) (idx : SKArrayIdx N A L) :
    skArrayAdd F G idx = F idx + G idx := by unfold skArrayAdd; rfl
lemma skArrayAdd_comm (F G : SKArray N A L) : skArrayAdd F G = skArrayAdd G F :=
  funext fun _ ↦ add_comm _ _
lemma skArrayAdd_assoc (F G H : SKArray N A L) :
    skArrayAdd (skArrayAdd F G) H = skArrayAdd F (skArrayAdd G H) := funext fun _ ↦ add_assoc _ _ _
@[simp] lemma zero_skArrayAdd (F : SKArray N A L) : skArrayAdd skArrayZero F = F :=
  funext fun _ ↦ zero_add _
@[simp] lemma skArrayAdd_zero (F : SKArray N A L) : skArrayAdd F skArrayZero = F :=
  funext fun _ ↦ add_zero _
/-- Scalar multiple of a coefficient array. -/
noncomputable def skArraySmul (c : ℝ) (F : SKArray N A L) : SKArray N A L := fun idx ↦ c * F idx
lemma skArraySmul_def (c : ℝ) (F : SKArray N A L) : skArraySmul c F = fun idx ↦ c * F idx := by
  unfold skArraySmul; rfl
@[simp] lemma skArraySmul_apply (c : ℝ) (F : SKArray N A L) (idx : SKArrayIdx N A L) :
    skArraySmul c F idx = c * F idx := by unfold skArraySmul; rfl
lemma skArray_eq_sum_term (F : SKArray N A L) :
    F = ∑ idx₀ : SKArrayIdx N A L, skArrayTerm idx₀.1.1 idx₀.2.1 idx₀.2.2 (F idx₀) := by
  ext; simp [← skArraySingle_eq_term]
/-- Reduced polynomial multiplication on `SKArray N A L` enforcing $t^{L+1} = 0$, $x_i^2 = 0$,
and $y_a^6 = y_a^4$ (`\eqref{eq:sk-array-relations}`, `\eqref{eq:sk-degree-reduction}`). -/
noncomputable def skArrayMul (F G : SKArray N A L) : SKArray N A L := fun idx ↦
  ∑ p : SKArrayIdx N A L × SKArrayIdx N A L,
    if p.1.1.1 + p.2.1.1 = idx.1.1 ∧ Disjoint p.1.2.1 p.2.2.1 ∧
        p.1.2.1 ∪ p.2.2.1 = idx.2.1 ∧ degVecAdd p.1.2.2 p.2.2.2 = idx.2.2 then F p.1 * G p.2 else 0
lemma skArrayMul_def (F G : SKArray N A L) : skArrayMul F G = fun idx ↦
    ∑ p : SKArrayIdx N A L × SKArrayIdx N A L, if p.1.1.1 + p.2.1.1 = idx.1.1 ∧
        Disjoint p.1.2.1 p.2.2.1 ∧ p.1.2.1 ∪ p.2.2.1 = idx.2.1 ∧
        degVecAdd p.1.2.2 p.2.2.2 = idx.2.2 then F p.1 * G p.2 else 0 := by
  unfold skArrayMul; rfl
lemma skArrayMul_apply (F G : SKArray N A L) (idx : SKArrayIdx N A L) : skArrayMul F G idx =
    ∑ p : SKArrayIdx N A L × SKArrayIdx N A L, if p.1.1.1 + p.2.1.1 = idx.1.1 ∧
        Disjoint p.1.2.1 p.2.2.1 ∧ p.1.2.1 ∪ p.2.2.1 = idx.2.1 ∧
        degVecAdd p.1.2.2 p.2.2.2 = idx.2.2 then F p.1 * G p.2 else 0 := by
  unfold skArrayMul; rfl
lemma skArrayMul_comm (F G : SKArray N A L) : skArrayMul F G = skArrayMul G F := by
  ext; simp only [skArrayMul_apply]; refine (Fintype.sum_equiv (Equiv.prodComm _ _) _ _ ?_).symm
  intro; simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, add_comm, disjoint_comm,
    union_comm, degVecAdd_comm, mul_comm]
@[simp] lemma zero_skArrayMul (F : SKArray N A L) : skArrayMul skArrayZero F = skArrayZero := by
  ext; simp [skArrayMul_apply]
@[simp] lemma skArrayMul_zero (F : SKArray N A L) : skArrayMul F skArrayZero = skArrayZero := by
  rw [skArrayMul_comm, zero_skArrayMul]
lemma skArrayMul_add (F G H : SKArray N A L) : skArrayMul F (skArrayAdd G H) =
    skArrayAdd (skArrayMul F G) (skArrayMul F H) := by
  ext; simp only [skArrayMul_apply, skArrayAdd_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
lemma add_skArrayMul (F G H : SKArray N A L) : skArrayMul (skArrayAdd F G) H =
    skArrayAdd (skArrayMul F H) (skArrayMul G H) := by
  rw [skArrayMul_comm, skArrayMul_add, skArrayMul_comm F, skArrayMul_comm G]
lemma skArrayMul_smul (c : ℝ) (F G : SKArray N A L) : skArrayMul F (skArraySmul c G) =
    skArraySmul c (skArrayMul F G) := by
  ext; simp only [skArrayMul_apply, skArraySmul_apply, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
lemma smul_skArrayMul (c : ℝ) (F G : SKArray N A L) : skArrayMul (skArraySmul c F) G =
    skArraySmul c (skArrayMul F G) := by rw [skArrayMul_comm, skArrayMul_smul, skArrayMul_comm]
lemma skArrayMul_sum {ι : Type*} (F : SKArray N A L) (s : Finset ι) (g : ι → SKArray N A L) :
    skArrayMul F (∑ i ∈ s, g i) = ∑ i ∈ s, skArrayMul F (g i) := by
  classical induction s using Finset.induction_on with
  | empty => exact skArrayMul_zero F
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih, show g a + ∑ x ∈ s, g x =
      skArrayAdd (g a) (∑ x ∈ s, g x) from rfl, skArrayMul_add]; rfl
lemma sum_skArrayMul {ι : Type*} (s : Finset ι) (f : ι → SKArray N A L) (G : SKArray N A L) :
    skArrayMul (∑ i ∈ s, f i) G = ∑ i ∈ s, skArrayMul (f i) G := by
  rw [skArrayMul_comm, skArrayMul_sum]; exact sum_congr rfl fun _ _ ↦ skArrayMul_comm _ _
/-- Reduced multiplication of two monomial terms `skArrayTerm`. -/
lemma skArrayMul_term (k₁ k₂ : ℕ) (S₁ S₂ : Finset (Fin (2 * L)))
    (d₁ d₂ : enlargedSet A → Fin 6) (c₁ c₂ : ℝ) :
    skArrayMul (skArrayTerm k₁ S₁ d₁ c₁) (skArrayTerm k₂ S₂ d₂ c₂) =
      if Disjoint S₁ S₂ then skArrayTerm (k₁ + k₂) (S₁ ∪ S₂) (degVecAdd d₁ d₂) (c₁ * c₂)
      else skArrayZero := by
  by_cases hk : k₁ ≤ L ∧ k₂ ≤ L
  · ext idx
    rw [skArrayMul_apply, sum_eq_single ((⟨k₁, by omega⟩, S₁, d₁), (⟨k₂, by omega⟩, S₂, d₂))]
    · by_cases hd : Disjoint S₁ S₂ <;> simp [hd, eq_comm]
    · intro p _ hp; by_cases hc : (p.1.1.1 = k₁ ∧ p.1.2.1 = S₁ ∧ p.1.2.2 = d₁) ∧
          (p.2.1.1 = k₂ ∧ p.2.2.1 = S₂ ∧ p.2.2.2 = d₂)
      · exact absurd (by ext <;> simp [hc]) hp
      · rw [not_and_or] at hc; rcases hc with h | h <;> simp [h]
    · exact fun h ↦ absurd (mem_univ _) h
  · rcases not_and_or.mp hk with h | h
    · rw [skArrayTerm_of_gt (by omega), zero_skArrayMul, skArrayTerm_of_gt (by omega)]
      split_ifs <;> rfl
    · rw [skArrayTerm_of_gt (k := k₂) (by omega), skArrayMul_zero, skArrayTerm_of_gt (by omega)]
      split_ifs <;> rfl
/-- Scatter-sum representation of `skArrayMul` over all index pairs `(p.1, p.2)`. -/
lemma skArrayMul_eq_sum_single (F G : SKArray N A L) :
    skArrayMul F G = ∑ p : SKArrayIdx N A L × SKArrayIdx N A L,
      if h : p.1.1.1 + p.2.1.1 ≤ L ∧ Disjoint p.1.2.1 p.2.2.1 then
        skArraySingle (⟨p.1.1.1 + p.2.1.1, Nat.lt_succ_of_le h.1⟩,
          p.1.2.1 ∪ p.2.2.1, degVecAdd p.1.2.2 p.2.2.2) (F p.1 * G p.2) else skArrayZero := by
  ext idx; rw [skArrayMul_apply, Finset.sum_apply]; refine sum_congr rfl fun p _ ↦ ?_
  simp only [apply_dite (fun X : SKArray N A L ↦ X idx), skArraySingle_apply, skArrayZero_apply,
    Prod.ext_iff, Fin.ext_iff]; have := idx.1.isLt; split_ifs <;> first | rfl | (exfalso; simp_all)
lemma skArrayMul_assoc (F G H : SKArray N A L) :
    skArrayMul (skArrayMul F G) H = skArrayMul F (skArrayMul G H) := by
  conv_lhs => rw [skArray_eq_sum_term F, skArray_eq_sum_term G, skArray_eq_sum_term H]
  conv_rhs => rw [skArray_eq_sum_term F, skArray_eq_sum_term G, skArray_eq_sum_term H]
  simp only [sum_skArrayMul, skArrayMul_sum]
  refine sum_congr rfl fun iH _ ↦ sum_congr rfl fun iG _ ↦ sum_congr rfl fun iF _ ↦ ?_
  by_cases hFG : Disjoint iF.2.1 iG.2.1 <;> by_cases hGH : Disjoint iG.2.1 iH.2.1 <;>
    by_cases hFH : Disjoint iF.2.1 iH.2.1 <;>
    simp [skArrayMul_term, hFG, hGH, hFH, add_assoc, union_assoc, degVecAdd_assoc, mul_assoc]
@[simp] lemma one_skArrayMul (F : SKArray N A L) : skArrayMul skArrayOne F = F := by
  conv_lhs => rw [skArrayOne_eq_term, skArray_eq_sum_term F, skArrayMul_sum]
  conv_rhs => rw [skArray_eq_sum_term F]
  exact sum_congr rfl fun i _ ↦ by rw [skArrayMul_term]; simp [skArrayTerm_def, zero_degVecAdd]
@[simp] lemma skArrayMul_one (F : SKArray N A L) : skArrayMul F skArrayOne = F := by
  rw [skArrayMul_comm, one_skArrayMul]
end CoefficientArray

section PiecePolynomial
variable {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ) (ω : Interaction M N → ℝ)
  (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L)
/-- Reduced polynomial monomial of an augmented edge set $H$ (`0` when `origEdgeCount H > L`). -/
noncomputable def skAugMonomial (H : Finset (AugEdge N)) : SKArray N A L :=
  skArrayTerm (origEdgeCount H) (augColorSet A χ H) (fun u ↦ degState (augDegree H u.1))
    (augPieceWeight hM h ω H)
lemma skAugMonomial_def (H : Finset (AugEdge N)) : skAugMonomial hM h ω A L χ H =
    skArrayTerm (origEdgeCount H) (augColorSet A χ H) (fun u ↦ degState (augDegree H u.1))
      (augPieceWeight hM h ω H) := by unfold skAugMonomial; rfl
@[simp] lemma skAugMonomial_empty : skAugMonomial hM h ω A L χ ∅ = skArrayOne := by
  rw [skAugMonomial_def, skArrayOne_eq_term]; simp
private lemma disjoint_augOutside_of_disjoint_color {H₁ H₂ : Finset (AugEdge N)}
    (hd : Disjoint (augColorSet A χ H₁) (augColorSet A χ H₂)) :
    Disjoint (augOutsideVertices A H₁) (augOutsideVertices A H₂) := disjoint_left.mpr fun _ h1 h2 ↦
  disjoint_left.mp hd (augColorSet_def A χ H₁ ▸ mem_image_of_mem χ h1)
    (augColorSet_def A χ H₂ ▸ mem_image_of_mem χ h2)
private lemma skArrayMul_skAugMonomial {H₁ H₂ : Finset (AugEdge N)}
    (hdisj : Disjoint (augOutsideVertices A H₁) (augOutsideVertices A H₂) → Disjoint H₁ H₂) :
    skArrayMul (skAugMonomial hM h ω A L χ H₁) (skAugMonomial hM h ω A L χ H₂) =
      if Disjoint (augColorSet A χ H₁) (augColorSet A χ H₂) then
        skAugMonomial hM h ω A L χ (H₁ ∪ H₂) else skArrayZero := by
  rw [skAugMonomial_def, skAugMonomial_def, skArrayMul_term]
  by_cases hdc : Disjoint (augColorSet A χ H₁) (augColorSet A χ H₂); swap; · simp [hdc]
  have hdH := hdisj (disjoint_augOutside_of_disjoint_color A L χ hdc)
  simp only [hdc, ↓reduceIte, skAugMonomial_def, origEdgeCount_union_of_disjoint hdH,
    augColorSet_union, augPieceWeight_union_of_disjoint hM h ω hdH]
  congr 1; funext u; rw [degVecAdd_apply, ← degState_add, augDegree_union_of_disjoint hdH]
/-- Colorful path and cycle pieces $Q \in \mathscr P_A \cup \mathscr C_A$ meeting $A^c$ with at
most $L$ original edges. -/
noncomputable def colorfulNonDirectPieces : Finset (Finset (AugEdge N)) := by
  classical exact (pathPieces N A ∪ cyclePieces N A).filter fun Q ↦
    IsColorfulAugGraph A χ Q ∧ (augOutsideVertices A Q).Nonempty ∧ origEdgeCount Q ≤ L
@[simp] lemma mem_colorfulNonDirectPieces_iff (Q : Finset (AugEdge N)) :
    Q ∈ colorfulNonDirectPieces A L χ ↔ Q ∈ pathPieces N A ∪ cyclePieces N A ∧
      IsColorfulAugGraph A χ Q ∧ (augOutsideVertices A Q).Nonempty ∧ origEdgeCount Q ≤ L := by
  unfold colorfulNonDirectPieces; classical simp
/-- Piece polynomial $\Psi_A$ from $\zeta(S)$, $p_{aa'}(S)$, and $q_a(S)$
(`\eqref{eq:sk-piece-polynomial}`). -/
noncomputable def skPiecePoly : SKArray N A L :=
  let z₀ : enlargedSet A := ⟨0, zero_mem_enlargedSet A⟩
  (∑ S, if 3 ≤ S.card then skArrayTerm S.card S (fun _ ↦ 0) (skCycleClose hM h ω A χ S)
    else skArrayZero) +
  (∑ a, ∑ a', ∑ S, if 0 < a.1 ∧ a.1 < a'.1 ∧ 1 ≤ S.card then skArrayTerm (S.card + 1) S
    (fun u ↦ if u = a ∨ u = a' then 1 else 0) (skPathClose hM h ω A χ a a' S) else skArrayZero) +
  (∑ a, ∑ S, if 0 < a.1 ∧ 2 ≤ S.card then skArrayTerm (S.card + 1) S
    (fun u ↦ if u = a then 2 else 0) (skReturnClose hM h ω A χ a S) else skArrayZero) +
  (∑ a, ∑ S, if 0 < a.1 ∧ 1 ≤ S.card then skArrayTerm S.card S
    (fun u ↦ if u = z₀ ∨ u = a then 1 else 0) (skPathClose hM h ω A χ z₀ a S) else skArrayZero) +
  (∑ S, if 2 ≤ S.card then skArrayTerm (S.card - 1) S
    (fun u ↦ if u = z₀ then 2 else 0) (skReturnClose hM h ω A χ z₀ S) else skArrayZero)
lemma skPiecePoly_def : skPiecePoly hM h ω A L χ =
    let z₀ : enlargedSet A := ⟨0, zero_mem_enlargedSet A⟩
    (∑ S, if 3 ≤ S.card then skArrayTerm S.card S (fun _ ↦ 0) (skCycleClose hM h ω A χ S)
      else skArrayZero) +
    (∑ a, ∑ a', ∑ S, if 0 < a.1 ∧ a.1 < a'.1 ∧ 1 ≤ S.card then skArrayTerm (S.card + 1) S
      (fun u ↦ if u = a ∨ u = a' then 1 else 0) (skPathClose hM h ω A χ a a' S) else skArrayZero) +
    (∑ a, ∑ S, if 0 < a.1 ∧ 2 ≤ S.card then skArrayTerm (S.card + 1) S
      (fun u ↦ if u = a then 2 else 0) (skReturnClose hM h ω A χ a S) else skArrayZero) +
    (∑ a, ∑ S, if 0 < a.1 ∧ 1 ≤ S.card then skArrayTerm S.card S
      (fun u ↦ if u = z₀ ∨ u = a then 1 else 0) (skPathClose hM h ω A χ z₀ a S)
      else skArrayZero) +
    (∑ S, if 2 ≤ S.card then skArrayTerm (S.card - 1) S
      (fun u ↦ if u = z₀ then 2 else 0) (skReturnClose hM h ω A χ z₀ S) else skArrayZero) := by
  unfold skPiecePoly; rfl
/-- Pointwise evaluation formula for `skPiecePoly` at `idx = (k, S, d)`. -/
lemma skPiecePoly_apply (idx : SKArrayIdx N A L) : skPiecePoly hM h ω A L χ idx =
    let z₀ : enlargedSet A := ⟨0, zero_mem_enlargedSet A⟩
    let k := idx.1.1; let S := idx.2.1; let d := idx.2.2
    (if 3 ≤ S.card ∧ k = S.card ∧ d = fun _ ↦ 0 then skCycleClose hM h ω A χ S else 0) +
    (∑ a, ∑ a', if 0 < a.1 ∧ a.1 < a'.1 ∧ 1 ≤ S.card ∧ k = S.card + 1 ∧
        d = (fun u ↦ if u = a ∨ u = a' then 1 else 0) then skPathClose hM h ω A χ a a' S else 0) +
    (∑ a, if 0 < a.1 ∧ 2 ≤ S.card ∧ k = S.card + 1 ∧ d = (fun u ↦ if u = a then 2 else 0) then
      skReturnClose hM h ω A χ a S else 0) +
    (∑ a, if 0 < a.1 ∧ 1 ≤ S.card ∧ k = S.card ∧ d = (fun u ↦ if u = z₀ ∨ u = a then 1 else 0)
      then skPathClose hM h ω A χ z₀ a S else 0) +
    (if 2 ≤ S.card ∧ k = S.card - 1 ∧ d = (fun u ↦ if u = z₀ then 2 else 0) then
      skReturnClose hM h ω A χ z₀ S else 0) := by
  have hcol (p : Finset (Fin (2 * L)) → Prop) [DecidablePred p] (fk : _ → ℕ)
      (fd : _ → enlargedSet A → Fin 6) (fw : _ → ℝ) :
      (∑ S, (if p S then skArrayTerm (fk S) S (fd S) (fw S) else skArrayZero) idx) =
      if p idx.2.1 ∧ idx.1.1 = fk idx.2.1 ∧ idx.2.2 = fd idx.2.1 then fw idx.2.1 else 0 := by
    rw [sum_eq_single idx.2.1]; · split_ifs <;> simp_all
    · intro S _ hne; split_ifs <;> simp [hne.symm]
    · exact fun h ↦ absurd (mem_univ _) h
  rw [skPiecePoly_def]; simp only [Pi.add_apply, Finset.sum_apply, hcol, ← and_assoc]
private lemma card_inter_enlarged_add_augOutside {Q : Finset (AugEdge N)}
    {S : Finset (Fin (2 * L))} (hcol : IsColorfulAugGraph A χ Q) (hcs : augColorSet A χ Q = S) :
    (augUsedVertices Q ∩ enlargedSet A).card + S.card = (augUsedVertices Q).card := by
  have hout := card_image_of_injOn ((isColorfulAugGraph_iff A χ Q).mp hcol)
  rw [← augColorSet_def, hcs, card_augOutsideVertices] at hout
  rw [hout, ← card_union_of_disjoint (Disjoint.mono inf_le_right inf_le_right
    (disjoint_enlargedSet_outsideSet A)), ← inter_union_distrib_left,
    enlargedSet_union_outsideSet, inter_univ]
private lemma path_inter_enlarged {N : ℕ} {A : Finset (Fin N)} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {v : Fin (ℓ + 1) → Fin (N + 1)} (hinj : Function.Injective v) (hv0 : v 0 ∈ enlargedSet A)
    (hvl : v (Fin.last ℓ) ∈ enlargedSet A)
    (hvint : ∀ k : Fin (ℓ + 1), k ≠ 0 → k ≠ Fin.last ℓ → v k ∈ outsideSet A) :
    augUsedVertices (pathWalkEdges v hinj) ∩ enlargedSet A = {v 0, v (Fin.last ℓ)} := by
  ext x; rw [augUsedVertices_pathWalkEdges hℓ]
  simp only [mem_inter, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  refine ⟨fun ⟨⟨k, hk⟩, hx⟩ ↦ ?_,
    fun hx ↦ hx.elim (· ▸ ⟨⟨0, rfl⟩, hv0⟩) (· ▸ ⟨⟨Fin.last ℓ, rfl⟩, hvl⟩)⟩
  by_cases hk0 : k = 0; · exact Or.inl (hk0 ▸ hk.symm)
  by_cases hkl : k = Fin.last ℓ; · exact Or.inr (hkl ▸ hk.symm)
  exact absurd (hk ▸ hx) ((mem_outsideSet_iff_notMem_enlargedSet A _).mp (hvint k hk0 hkl))
private lemma skAugMonomial_pathPiece {a a' : enlargedSet A} (haa' : a.1 < a'.1)
    {S : Finset (Fin (2 * L))} {Q : Finset (AugEdge N)}
    (hQ : Q ∈ colorfulPathPiecesBetween A χ a a' S) : skAugMonomial hM h ω A L χ Q =
      skArrayTerm (if a.1 = 0 then S.card else S.card + 1) S
        (fun u ↦ if u = a ∨ u = a' then 1 else 0) (augPieceWeight hM h ω Q) := by
  obtain ⟨hp, hcol, hcs, henl⟩ := (mem_colorfulPathPiecesBetween_iff A χ a a' S Q).mp hQ
  obtain ⟨ℓ, hℓ, v, hinj, hv0, hvl, hvint, rfl⟩ :=
    (isPathPiece_iff A Q).mp ((mem_pathPieces_iff A Q).mp hp)
  have htot := card_inter_enlarged_add_augOutside A L χ hcol hcs
  rw [henl, card_pair (ne_of_lt haa'), augUsedVertices_pathWalkEdges hℓ,
    card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at htot
  have hpair := path_inter_enlarged hℓ hinj hv0 hvl hvint
  have hdeg (u : enlargedSet A) :
      augDegree (pathWalkEdges v hinj) u.1 = if u = a ∨ u = a' then 1 else 0 := by
    by_cases hua : u = a ∨ u = a'
    · have hu_m : u.1 ∈ ({v 0, v (Fin.last ℓ)} : Finset _) := by
        rw [← hpair, henl]; rcases hua with rfl | rfl <;> simp
      simp only [hua, ↓reduceIte]; rcases mem_insert.mp hu_m with h0 | hl
      · rw [h0, augDegree_pathWalkEdges_zero hℓ]
      · rw [mem_singleton.mp hl, augDegree_pathWalkEdges_last hℓ]
    · simp only [hua, ↓reduceIte, augDegree_eq_zero_iff]; intro hused
      rcases mem_insert.mp (henl ▸ mem_inter.mpr ⟨hused, u.2⟩) with h1 | h2
      · exact hua (Or.inl (Subtype.ext h1))
      · exact hua (Or.inr (Subtype.ext (mem_singleton.mp h2)))
  have hna' : (⟨0, zero_mem_enlargedSet A⟩ : enlargedSet A) ≠ a' := fun heq ↦
    (ne_of_lt (lt_of_le_of_lt (Fin.zero_le a.1) haa')) (congrArg Subtype.val heq)
  have hsum := augDegree_zero_add_origEdgeCount (pathWalkEdges v hinj)
  rw [show augDegree (pathWalkEdges v hinj) 0 = if a.1 = 0 then 1 else 0 by
      simpa [hna', Subtype.ext_iff, eq_comm] using hdeg ⟨0, zero_mem_enlargedSet A⟩,
    card_pathWalkEdges] at hsum
  rw [skAugMonomial_def, show origEdgeCount (pathWalkEdges v hinj) =
    if a.1 = 0 then S.card else S.card + 1 by split_ifs at hsum ⊢ <;> omega, hcs]
  congr 1; funext u; rw [hdeg u]; split_ifs <;> simp
private lemma skAugMonomial_cyclePiece {S : Finset (Fin (2 * L))} {Q : Finset (AugEdge N)}
    (hc : Q ∈ cyclePieces N A) (hcol : IsColorfulAugGraph A χ Q) (hcs : augColorSet A χ Q = S)
    {T : Finset (Fin (N + 1))} (henl : augUsedVertices Q ∩ enlargedSet A = T) (hT : T.card ≤ 1)
    (hmT : ∀ u : enlargedSet A, u.1 ∈ T → augDegree Q u.1 = 2) :
    T.card + S.card ≥ 3 ∧ skAugMonomial hM h ω A L χ Q = skArrayTerm
      (if T = ∅ then S.card else if (0 : Fin (N + 1)) ∈ T then S.card - 1 else S.card + 1) S
      (fun u ↦ if u.1 ∈ T then 2 else 0) (augPieceWeight hM h ω Q) := by
  obtain ⟨ℓ, hℓ, v, hinj, _, rfl⟩ := (isCyclePiece_iff A Q).mp ((mem_cyclePieces_iff A Q).mp hc)
  have htot := card_inter_enlarged_add_augOutside A L χ hcol hcs
  rw [henl, augUsedVertices_cycleWalkEdges hℓ, card_image_of_injective _ hinj, card_univ,
    Fintype.card_fin] at htot
  have hdeg (u : enlargedSet A) :
      augDegree (cycleWalkEdges hℓ v hinj) u.1 = if u.1 ∈ T then 2 else 0 := by
    by_cases hu : u.1 ∈ T; · simp only [hu, ↓reduceIte]; exact hmT u hu
    · simp only [hu, ↓reduceIte, augDegree_eq_zero_iff]
      exact fun hused ↦ hu (henl ▸ mem_inter.mpr ⟨hused, u.2⟩)
  have hT_eo : T = ∅ ∨ T.card = 1 := by rw [← card_eq_zero]; omega
  have hsum := augDegree_zero_add_origEdgeCount (cycleWalkEdges hℓ v hinj)
  rw [hdeg ⟨0, zero_mem_enlargedSet A⟩, card_cycleWalkEdges hℓ] at hsum
  have hm_eq : origEdgeCount (cycleWalkEdges hℓ v hinj) = if T = ∅ then S.card
      else if (0 : Fin (N + 1)) ∈ T then S.card - 1 else S.card + 1 := by
    rcases hT_eo with rfl | h1
    · simp only [notMem_empty, ↓reduceIte] at hsum ⊢; rw [card_empty, zero_add] at htot; omega
    · have : T ≠ ∅ := by rintro rfl; simp at h1
      simp only [this, ↓reduceIte]; split_ifs at hsum ⊢ <;> omega
  refine ⟨by rcases hT_eo with rfl | h1 <;> [simp at htot; rw [h1] at htot] <;> omega, ?_⟩
  rw [skAugMonomial_def, hm_eq, hcs]; congr 1; funext u; rw [hdeg u]; split_ifs <;> simp
/-- The piece polynomial `skPiecePoly` ($\Psi_A$) equals the sum of piece monomials over all
colorful non-direct pieces $Q \in \mathscr P_A \cup \mathscr C_A$ with `origEdgeCount Q ≤ L`. -/
theorem skPiecePoly_eq_sum_pieces : skPiecePoly hM h ω A L χ =
    ∑ Q ∈ colorfulNonDirectPieces A L χ, skAugMonomial hM h ω A L χ Q := by
  classical
  let z₀ : enlargedSet A := ⟨0, zero_mem_enlargedSet A⟩
  let Pset := (pathPieces N A).filter fun Q ↦
    IsColorfulAugGraph A χ Q ∧ (augOutsideVertices A Q).Nonempty
  let Cset := (cyclePieces N A).filter fun Q ↦
    IsColorfulAugGraph A χ Q ∧ (augOutsideVertices A Q).Nonempty
  have hne_pos {Q S} (hcs : augColorSet A χ Q = S) (hS : 1 ≤ S.card) :
      (augOutsideVertices A Q).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ by
    have : S.card = 0 := by rw [← hcs, augColorSet_def, h]; simp
    omega
  have hCout {S Q} (hQ : Q ∈ colorfulOutsideCyclePieces A χ S) :
      3 ≤ S.card ∧ skAugMonomial hM h ω A L χ Q =
        skArrayTerm S.card S (fun _ ↦ 0) (augPieceWeight hM h ω Q) := by
    obtain ⟨hc, hcol, hcs, henl⟩ := (mem_colorfulOutsideCyclePieces_iff A χ _ _).mp hQ
    simpa using skAugMonomial_cyclePiece hM h ω A L χ hc hcol hcs henl (by simp)
      fun _ hu ↦ absurd hu (notMem_empty _)
  have hCanc {a : enlargedSet A} {S Q} (hQ : Q ∈ colorfulAnchoredCyclePieces A χ a S) :
      2 ≤ S.card ∧ skAugMonomial hM h ω A L χ Q = skArrayTerm
        (if a.1 = 0 then S.card - 1 else S.card + 1) S (fun u ↦ if u = a then 2 else 0)
        (augPieceWeight hM h ω Q) := by
    obtain ⟨hc, hcol, hcs, henl⟩ := (mem_colorfulAnchoredCyclePieces_iff A χ a S Q).mp hQ
    have hres := skAugMonomial_cyclePiece hM h ω A L χ hc hcol hcs henl (by simp) fun u hu ↦
      augDegree_eq_two_of_mem_cyclePieces hc ((mem_inter.mp (henl ▸ hu)).1)
    simp only [card_singleton, singleton_ne_empty, ↓reduceIte, mem_singleton] at hres
    refine ⟨by omega, ?_⟩; rw [hres.2]; congr 1; · simp [eq_comm]
    · funext u; by_cases hu : u = a
      · simp [hu]
      · simp [hu, mt Subtype.ext hu]
  have hdropL : ∑ Q ∈ colorfulNonDirectPieces A L χ, skAugMonomial hM h ω A L χ Q =
      (∑ Q ∈ Pset, skAugMonomial hM h ω A L χ Q) + ∑ Q ∈ Cset, skAugMonomial hM h ω A L χ Q := by
    have hsub : colorfulNonDirectPieces A L χ = (Pset ∪ Cset).filter (origEdgeCount · ≤ L) := by
      ext Q; simp only [mem_colorfulNonDirectPieces_iff, mem_filter, mem_union, Pset, Cset]; tauto
    rw [hsub, sum_filter, sum_union (disjoint_filter_filter (disjoint_pathPieces_cyclePieces N A))]
    have hkill (s : Finset (Finset (AugEdge N))) : (∑ Q ∈ s, if origEdgeCount Q ≤ L then
        skAugMonomial hM h ω A L χ Q else 0) = ∑ Q ∈ s, skAugMonomial hM h ω A L χ Q :=
      sum_congr rfl fun Q _ ↦ by
        split_ifs with hL; · rfl
        · symm; rw [skAugMonomial_def, skArrayTerm_of_gt (by omega)]; rfl
    rw [hkill, hkill]
  have hCout_eq : ∑ Q ∈ Cset.filter (augUsedVertices · ∩ enlargedSet A = ∅),
      skAugMonomial hM h ω A L χ Q = ∑ S, if 3 ≤ S.card then
        skArrayTerm S.card S (fun _ ↦ 0) (skCycleClose hM h ω A χ S) else skArrayZero := by
    rw [← sum_fiberwise (g := augColorSet A χ)]; refine sum_congr rfl fun S _ ↦ ?_
    rw [show (Cset.filter (augUsedVertices · ∩ enlargedSet A = ∅)).filter (augColorSet A χ · = S) =
        colorfulOutsideCyclePieces A χ S by
      ext Q; simp only [Cset, mem_filter, mem_colorfulOutsideCyclePieces_iff]
      exact ⟨fun h ↦ ⟨h.1.1.1, h.1.1.2.1, h.2, h.1.2⟩, fun ⟨hc, hcol, hcs, henl⟩ ↦ ⟨⟨⟨hc, hcol,
        hne_pos hcs (by have := (hCout ((mem_colorfulOutsideCyclePieces_iff A χ S Q).mpr
          ⟨hc, hcol, hcs, henl⟩)).1; omega)⟩, henl⟩, hcs⟩⟩]
    by_cases hS : 3 ≤ S.card
    · simp only [hS, ↓reduceIte]; rw [skCycleClose_eq_sum, skArrayTerm_sum]
      exact sum_congr rfl fun _ hQ ↦ (hCout hQ).2
    · simp only [hS, ↓reduceIte]; exact sum_eq_zero fun _ hQ ↦ absurd (hCout hQ).1 hS
  have hCanc_all : ∑ Q ∈ Cset.filter (augUsedVertices · ∩ enlargedSet A ≠ ∅),
      skAugMonomial hM h ω A L χ Q = ∑ a : enlargedSet A, ∑ S, if 2 ≤ S.card then skArrayTerm
        (if a.1 = 0 then S.card - 1 else S.card + 1) S (fun u ↦ if u = a then 2 else 0)
        (skReturnClose hM h ω A χ a S) else skArrayZero := by
    rw [show Cset.filter (augUsedVertices · ∩ enlargedSet A ≠ ∅) =
        (univ : Finset (enlargedSet A)).biUnion fun a ↦ (univ : Finset (Finset (Fin (2 * L))))
          |>.biUnion fun S ↦ colorfulAnchoredCyclePieces A χ a S by
        ext Q; simp only [Cset, mem_biUnion, mem_univ, true_and, mem_filter]; constructor
        · rintro ⟨⟨hc, hcol, _⟩, hne⟩
          obtain ⟨ℓ, hℓ, v, hinj, hle, rfl⟩ :=
            (isCyclePiece_iff A Q).mp ((mem_cyclePieces_iff A Q).mp hc)
          rw [← augUsedVertices_cycleWalkEdges hℓ v hinj] at hle
          have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
          obtain ⟨x, hx⟩ := card_eq_one.mp (by omega :
            (augUsedVertices (cycleWalkEdges hℓ v hinj) ∩ enlargedSet A).card = 1)
          exact ⟨⟨x, (mem_inter.mp (hx ▸ mem_singleton_self x)).2⟩, augColorSet A χ _,
            (mem_colorfulAnchoredCyclePieces_iff A χ _ _ _).mpr ⟨hc, hcol, rfl, hx⟩⟩
        · rintro ⟨a, S, hQ⟩
          obtain ⟨hc, hcol, hcs, henl⟩ := (mem_colorfulAnchoredCyclePieces_iff A χ a S Q).mp hQ
          exact ⟨⟨hc, hcol, hne_pos hcs (by have := (hCanc hQ).1; omega)⟩,
            henl ▸ singleton_ne_empty _⟩,
      sum_biUnion fun a₁ _ a₂ _ hne ↦ disjoint_left.mpr fun Q h1 h2 ↦ by
        obtain ⟨S₁, _, h1m⟩ := mem_biUnion.mp h1; obtain ⟨S₂, _, h2m⟩ := mem_biUnion.mp h2
        exact hne (Subtype.ext (singleton_injective
          (((mem_colorfulAnchoredCyclePieces_iff A χ a₁ S₁ Q).mp h1m).2.2.2.symm.trans
            ((mem_colorfulAnchoredCyclePieces_iff A χ a₂ S₂ Q).mp h2m).2.2.2)))]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_biUnion fun S₁ _ S₂ _ hne ↦ disjoint_left.mpr fun Q h1 h2 ↦ hne
      (((mem_colorfulAnchoredCyclePieces_iff A χ a S₁ Q).mp h1).2.2.1.symm.trans
        ((mem_colorfulAnchoredCyclePieces_iff A χ a S₂ Q).mp h2).2.2.1)]
    refine sum_congr rfl fun S _ ↦ ?_; by_cases hS : 2 ≤ S.card
    · simp only [hS, ↓reduceIte]; rw [skReturnClose_eq_sum, skArrayTerm_sum]
      exact sum_congr rfl fun _ hQ ↦ (hCanc hQ).2
    · simp only [hS, ↓reduceIte]; exact sum_eq_zero fun _ hQ ↦ absurd (hCanc hQ).1 hS
  have hPset_all : ∑ Q ∈ Pset, skAugMonomial hM h ω A L χ Q =
      ∑ a : enlargedSet A, ∑ a' : enlargedSet A, ∑ S, if a.1 < a'.1 ∧ 1 ≤ S.card then
        skArrayTerm (if a.1 = 0 then S.card else S.card + 1) S
          (fun u ↦ if u = a ∨ u = a' then 1 else 0) (skPathClose hM h ω A χ a a' S)
      else skArrayZero := by
    let P_a (a : enlargedSet A) := (univ.filter fun a' : enlargedSet A ↦ a.1 < a'.1).biUnion
      fun a' ↦ (univ.filter fun S : Finset (Fin (2 * L)) ↦ 1 ≤ S.card).biUnion
        fun S ↦ colorfulPathPiecesBetween A χ a a' S
    have hP_eq : Pset = univ.biUnion P_a := by
      ext Q; simp only [Pset, P_a, mem_biUnion, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨hp, hcol, hne⟩
        obtain ⟨ℓ, hℓ, v, hinj, hv0, hvl, hvint, rfl⟩ :=
          (isPathPiece_iff A Q).mp ((mem_pathPieces_iff A Q).mp hp)
        have hne_end : v 0 ≠ v (Fin.last ℓ) := hinj.ne (Fin.ne_of_val_ne (by simp; omega))
        let a : enlargedSet A :=
          if v 0 < v (Fin.last ℓ) then ⟨v 0, hv0⟩ else ⟨v (Fin.last ℓ), hvl⟩
        let a' : enlargedSet A :=
          if v 0 < v (Fin.last ℓ) then ⟨v (Fin.last ℓ), hvl⟩ else ⟨v 0, hv0⟩
        exact ⟨a, a', by dsimp [a, a']; split_ifs with hlt <;>
            first | exact hlt | exact lt_of_le_of_ne (le_of_not_gt hlt) hne_end.symm,
          augColorSet A χ _, card_pos.mpr (augColorSet_def A χ _ ▸ hne.image χ),
          (mem_colorfulPathPiecesBetween_iff A χ a a' _ _).mpr ⟨hp, hcol, rfl, by
            rw [path_inter_enlarged hℓ hinj hv0 hvl hvint]; dsimp [a, a']
            split_ifs <;> simp [pair_comm]⟩⟩
      · rintro ⟨a, a', _, S, hS1, hQ⟩
        obtain ⟨hp, hcol, hcs, _⟩ := (mem_colorfulPathPiecesBetween_iff A χ a a' S Q).mp hQ
        exact ⟨hp, hcol, hne_pos hcs hS1⟩
    rw [hP_eq, sum_biUnion fun a₁ _ a₂ _ hne ↦ disjoint_left.mpr fun Q h1 h2 ↦ by
      simp only [P_a, mem_biUnion, mem_filter, mem_univ, true_and] at h1 h2
      obtain ⟨a₁', hlt1, _, _, h1p⟩ := h1; obtain ⟨a₂', hlt2, _, _, h2p⟩ := h2
      have hmem (x) := Finset.ext_iff.mp
        (((mem_colorfulPathPiecesBetween_iff A χ _ _ _ Q).mp h1p).2.2.2.symm.trans
          ((mem_colorfulPathPiecesBetween_iff A χ _ _ _ Q).mp h2p).2.2.2) x
      simp only [mem_insert, mem_singleton] at hmem
      have := hmem a₁.1; have := hmem a₂.1; exact hne (Subtype.ext (Fin.ext (by omega)))]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_biUnion fun a₁' h1' a₂' h2' hne ↦ disjoint_left.mpr fun Q h1 h2 ↦ by
      obtain ⟨_, _, h1m⟩ := mem_biUnion.mp h1; obtain ⟨_, _, h2m⟩ := mem_biUnion.mp h2
      have hlt1 := (mem_filter.mp h1').2; have hlt2 := (mem_filter.mp h2').2
      have hmem (x) := Finset.ext_iff.mp
        (((mem_colorfulPathPiecesBetween_iff A χ _ _ _ Q).mp h1m).2.2.2.symm.trans
          ((mem_colorfulPathPiecesBetween_iff A χ _ _ _ Q).mp h2m).2.2.2) x
      simp only [mem_insert, mem_singleton] at hmem
      have := hmem a₁'.1; have := hmem a₂'.1; exact hne (Subtype.ext (Fin.ext (by omega))),
      sum_filter]
    refine sum_congr rfl fun a' _ ↦ ?_; by_cases haa' : a.1 < a'.1
    · simp only [haa', ↓reduceIte]
      rw [sum_biUnion fun S₁ _ S₂ _ hne ↦ disjoint_left.mpr fun Q h1 h2 ↦ hne
          (((mem_colorfulPathPiecesBetween_iff A χ a a' S₁ Q).mp h1).2.2.1.symm.trans
            ((mem_colorfulPathPiecesBetween_iff A χ a a' S₂ Q).mp h2).2.2.1), sum_filter]
      refine sum_congr rfl fun S _ ↦ ?_; by_cases hS : 1 ≤ S.card
      · simp only [hS, ↓reduceIte]
        rw [skPathClose_eq_sum hM h ω A χ haa' hS, skArrayTerm_sum]
        exact sum_congr rfl fun _ hQ ↦ skAugMonomial_pathPiece hM h ω A L χ haa' hQ
      · simp only [hS, ↓reduceIte]; rfl
    · simp only [haa', false_and, ↓reduceIte]; exact (sum_const_zero).symm
  have hsplit0 (f g : enlargedSet A → SKArray N A L) (hpos : ∀ a, 0 < a.1 → f a = g a)
      (h0 : ∀ a, ¬ 0 < a.1 → g a = 0) : (∑ a, f a) = (∑ a, g a) + f z₀ := by
    rw [← sum_erase_add _ _ (mem_univ z₀), ← sum_erase_add _ _ (mem_univ z₀), h0 z₀ (by simp [z₀]),
      add_zero]
    exact congrArg (· + f z₀) (sum_congr rfl fun a ha ↦ hpos a (Fin.pos_iff_ne_zero.mpr fun h ↦
      (mem_erase.mp ha).1 (Subtype.ext h)))
  rw [hdropL, ← sum_filter_add_sum_filter_not Cset (augUsedVertices · ∩ enlargedSet A = ∅),
    hCout_eq, hCanc_all, hPset_all, hsplit0 _ (fun a ↦ ∑ S, if 0 < a.1 ∧ 2 ≤ S.card then
      skArrayTerm (S.card + 1) S (fun u ↦ if u = a then 2 else 0) (skReturnClose hM h ω A χ a S)
      else skArrayZero) (fun a ha ↦ sum_congr rfl fun S _ ↦ by simp [ne_of_gt ha, ha])
      (fun a ha ↦ sum_eq_zero fun S _ ↦ by simp [ha]; rfl),
    hsplit0 _ (fun a ↦ ∑ a', ∑ S, if 0 < a.1 ∧ a.1 < a'.1 ∧ 1 ≤ S.card then
      skArrayTerm (S.card + 1) S (fun u ↦ if u = a ∨ u = a' then 1 else 0)
        (skPathClose hM h ω A χ a a' S) else skArrayZero)
      (fun a ha ↦ sum_congr rfl fun a' _ ↦ sum_congr rfl fun S _ ↦ by simp [ne_of_gt ha, ha])
      (fun a ha ↦ sum_eq_zero fun a' _ ↦ sum_eq_zero fun S _ ↦ by simp [ha]; rfl),
    skPiecePoly_def]
  simp only [z₀, Fin.pos_iff_ne_zero, ne_eq, Subtype.ext_iff, ↓reduceIte]
  ext idx; simp only [Pi.add_apply]; ring
end PiecePolynomial

section ExponentialAndDirectEdges
variable {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ) (ω : Interaction M N → ℝ)
  (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L)
/-- Iterated exponential term $Y_j = \Psi_A^j / j!$ via $Y_0 = 1$,
$Y_{j+1} = \frac{1}{j+1} Y_j \Psi_A$. -/
noncomputable def skExpIter : ℕ → SKArray N A L
  | 0 => skArrayOne
  | j + 1 => skArraySmul ((j + 1 : ℝ)⁻¹) (skArrayMul (skExpIter j) (skPiecePoly hM h ω A L χ))
@[simp] lemma skExpIter_zero : skExpIter hM h ω A L χ 0 = skArrayOne := by rw [skExpIter]
lemma skExpIter_succ (j : ℕ) : skExpIter hM h ω A L χ (j + 1) = skArraySmul ((j + 1 : ℝ)⁻¹)
    (skArrayMul (skExpIter hM h ω A L χ j) (skPiecePoly hM h ω A L χ)) := by rw [skExpIter]
/-- Truncated piece exponential $E_A = \sum_{j=0}^L Y_j$. -/
noncomputable def skExpPoly : SKArray N A L := ∑ j ∈ range (L + 1), skExpIter hM h ω A L χ j
lemma skExpPoly_def :
    skExpPoly hM h ω A L χ = ∑ j ∈ range (L + 1), skExpIter hM h ω A L χ j := by
  unfold skExpPoly; rfl
lemma skExpPoly_apply (idx : SKArrayIdx N A L) : skExpPoly hM h ω A L χ idx =
    ∑ j ∈ range (L + 1), skExpIter hM h ω A L χ j idx := by rw [skExpPoly_def, Finset.sum_apply]
/-- Auxiliary direct-edge factor $1 + \omega_{0a} y_0 y_a$ for $a \in A$. -/
noncomputable def skAuxEdgeFactor (a : Fin N) : SKArray N A L := skArrayAdd skArrayOne
  (skArrayTerm 0 ∅ (fun u ↦ if u.1 = 0 ∨ u.1 = Fin.succ a then 1 else 0)
    (augPairWeight hM h ω 0 (Fin.succ a)))
lemma skAuxEdgeFactor_def (a : Fin N) : skAuxEdgeFactor hM h ω A L a = skArrayAdd skArrayOne
    (skArrayTerm 0 ∅ (fun u ↦ if u.1 = 0 ∨ u.1 = Fin.succ a then 1 else 0)
      (augPairWeight hM h ω 0 (Fin.succ a))) := by unfold skAuxEdgeFactor; rfl
/-- Original direct-edge factor $1 + t \omega_{aa'} y_a y_{a'}$ (truncated at $t^{L+1} = 0$). -/
noncomputable def skOrigEdgeFactor (a a' : Fin N) : SKArray N A L := skArrayAdd skArrayOne
  (skArrayTerm 1 ∅ (fun u ↦ if u.1 = Fin.succ a ∨ u.1 = Fin.succ a' then 1 else 0)
    (augPairWeight hM h ω (Fin.succ a) (Fin.succ a')))
lemma skOrigEdgeFactor_def (a a' : Fin N) : skOrigEdgeFactor hM h ω A L a a' = skArrayAdd skArrayOne
    (skArrayTerm 1 ∅ (fun u ↦ if u.1 = Fin.succ a ∨ u.1 = Fin.succ a' then 1 else 0)
      (augPairWeight hM h ω (Fin.succ a) (Fin.succ a'))) := by unfold skOrigEdgeFactor; rfl
/-- Canonical duplicate-free list of branching vertices $a \in A$ in increasing order. -/
def skBranchList : List (Fin N) := (List.finRange N).filter (· ∈ A)
lemma skBranchList_def : skBranchList A = (List.finRange N).filter (· ∈ A) := by
  unfold skBranchList; rfl
@[simp] lemma mem_skBranchList_iff (a : Fin N) :
    a ∈ skBranchList A ↔ a ∈ A := by simp [skBranchList_def]
lemma nodup_skBranchList : (skBranchList A).Nodup := (List.nodup_finRange N).filter _
@[simp] lemma length_skBranchList : (skBranchList A).length = A.card := by
  rw [← List.dedup_eq_self.mpr (nodup_skBranchList A), ← List.card_toFinset,
    show (skBranchList A).toFinset = A by ext; simp]
/-- Canonical duplicate-free list of ordered branching pairs $(a, a') \in A \times A$, $a < a'$. -/
def skBranchPairs : List (Fin N × Fin N) :=
  (skBranchList A).flatMap fun a ↦ ((skBranchList A).filter (a < ·)).map fun a' ↦ (a, a')
lemma skBranchPairs_def : skBranchPairs A = (skBranchList A).flatMap fun a ↦
    ((skBranchList A).filter (a < ·)).map fun a' ↦ (a, a') := by unfold skBranchPairs; rfl
@[simp] lemma mem_skBranchPairs_iff (p : Fin N × Fin N) :
    p ∈ skBranchPairs A ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 := by
  rcases p with ⟨a, a'⟩; simp only [skBranchPairs_def, List.mem_flatMap, List.mem_map,
    List.mem_filter, mem_skBranchList_iff, decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨fun ⟨_, hx, _, ⟨hy, hlt⟩, rfl, rfl⟩ ↦ ⟨hx, hy, hlt⟩,
    fun ⟨ha, ha', hlt⟩ ↦ ⟨a, ha, a', ⟨ha', hlt⟩, rfl, rfl⟩⟩
lemma nodup_skBranchPairs : (skBranchPairs A).Nodup := by
  rw [skBranchPairs_def, List.nodup_flatMap]
  refine ⟨fun _ _ ↦ ((nodup_skBranchList A).filter _).map fun _ _ h ↦ (Prod.mk.inj h).2,
    (nodup_skBranchList A).pairwise_of_forall_ne fun a _ b _ _ ↦ ?_⟩
  rw [Function.onFun, List.disjoint_left]; rintro ⟨x, y⟩ hx hy
  simp only [List.mem_map, List.mem_filter, Prod.mk.injEq] at hx hy; omega
lemma length_skBranchPairs_le : (skBranchPairs A).length ≤ A.card * A.card := by
  have hc := Finset.card_le_card (show (skBranchPairs A).toFinset ⊆ A ×ˢ A from fun p hp ↦ by
    rw [List.mem_toFinset, mem_skBranchPairs_iff] at hp; exact mem_product.mpr ⟨hp.1, hp.2.1⟩)
  rwa [card_product, List.card_toFinset, List.dedup_eq_self.mpr (nodup_skBranchPairs A)] at hc
/-- Polynomial obtained from `skExpPoly` after folding all auxiliary direct-edge factors. -/
noncomputable def skAuxUpdatedPoly : SKArray N A L := (skBranchList A).foldl
  (fun F a ↦ skArrayMul (skAuxEdgeFactor hM h ω A L a) F) (skExpPoly hM h ω A L χ)
lemma skAuxUpdatedPoly_def : skAuxUpdatedPoly hM h ω A L χ = (skBranchList A).foldl
    (fun F a ↦ skArrayMul (skAuxEdgeFactor hM h ω A L a) F) (skExpPoly hM h ω A L χ) := by
  unfold skAuxUpdatedPoly; rfl
/-- Assembled piece polynomial $F_A$ combining `skExpPoly` with all auxiliary and original
direct-edge factors within $A^+$ (`\eqref{eq:sk-assembled-polynomial}`). -/
noncomputable def skAssembledPoly : SKArray N A L := (skBranchPairs A).foldl
  (fun F p ↦ skArrayMul (skOrigEdgeFactor hM h ω A L p.1 p.2) F) (skAuxUpdatedPoly hM h ω A L χ)
lemma skAssembledPoly_def : skAssembledPoly hM h ω A L χ = (skBranchPairs A).foldl
    (fun F p ↦ skArrayMul (skOrigEdgeFactor hM h ω A L p.1 p.2) F)
    (skAuxUpdatedPoly hM h ω A L χ) := by unfold skAssembledPoly; rfl
private lemma foldl_skArrayMul_eq_foldr {α : Type*} (g : α → SKArray N A L) (l : List α)
    (init : SKArray N A L) :
    l.foldl (fun F x ↦ skArrayMul (g x) F) init = l.foldr (fun x F ↦ skArrayMul (g x) F) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, List.foldr_cons, ih]; clear ih
    induction l generalizing init with
    | nil => rfl
    | cons b l ihl =>
      simp only [List.foldr_cons]
      rw [ihl, ← skArrayMul_assoc, skArrayMul_comm (g b), skArrayMul_assoc]
lemma skAuxUpdatedPoly_eq_foldr : skAuxUpdatedPoly hM h ω A L χ = (skBranchList A).foldr
    (fun a F ↦ skArrayMul (skAuxEdgeFactor hM h ω A L a) F) (skExpPoly hM h ω A L χ) := by
  rw [skAuxUpdatedPoly_def]; exact foldl_skArrayMul_eq_foldr A L _ _ _
lemma skAssembledPoly_eq_foldr : skAssembledPoly hM h ω A L χ = (skBranchPairs A).foldr
    (fun p F ↦ skArrayMul (skOrigEdgeFactor hM h ω A L p.1 p.2) F)
    (skAuxUpdatedPoly hM h ω A L χ) := by
  rw [skAssembledPoly_def]; exact foldl_skArrayMul_eq_foldr A L _ _ _
private lemma exists_mem_outsideSet_of_mem_nonDirectPiece {Q : Finset (AugEdge N)}
    (hQ : Q ∈ pathPieces N A ∪ cyclePieces N A) (hne : (augOutsideVertices A Q).Nonempty)
    {e : AugEdge N} (he : e ∈ Q) : ∃ u ∈ e.1, u ∈ outsideSet A := by
  by_contra hno; push Not at hno
  have he_enl : e.1 ⊆ enlargedSet A := fun u hu ↦ by
    by_contra hn; exact hno u hu ((mem_outsideSet_iff_notMem_enlargedSet A u).mpr hn)
  rcases mem_union.mp hQ with hp | hc
  · obtain ⟨ℓ, _, v, hinj, _, _, hvint, rfl⟩ :=
      (isPathPiece_iff A Q).mp ((mem_pathPieces_iff A Q).mp hp)
    rw [pathWalkEdges_def] at he; obtain ⟨j, _, rfl⟩ := mem_image.mp he
    have hkill (k) (hk0 : k ≠ 0) (hkl : k ≠ Fin.last ℓ) : v k ∉ (mkAugEdge (hinj.ne
        j.castSucc_lt_succ.ne) : AugEdge N).1 := fun hm ↦
      (mem_outsideSet_iff_notMem_enlargedSet A _).mp (hvint k hk0 hkl) (he_enl hm)
    rcases eq_or_ne ℓ 1 with rfl | _
    · obtain ⟨_, hw⟩ := (augOutsideVertices_nonempty_iff A _).mp hne
      obtain ⟨k, _, rfl⟩ := mem_image.mp
        ((augUsedVertices_pathWalkEdges le_rfl v hinj) ▸ (mem_inter.mp hw).1)
      fin_cases j; fin_cases k <;> exact (mem_outsideSet_iff_notMem_enlargedSet A _).mp
        (mem_inter.mp hw).2 (he_enl (by simp))
    · by_cases hj0 : j.1 = 0
      · exact hkill j.succ (Fin.succ_ne_zero j) (Fin.ne_of_val_ne (by simp [hj0]; omega)) (by simp)
      · exact hkill j.castSucc (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; have := j.isLt; omega)) (by simp)
  · obtain ⟨ℓ, hℓ, v, hinj, _, rfl⟩ := (isCyclePiece_iff A Q).mp ((mem_cyclePieces_iff A Q).mp hc)
    have hcard := Finset.card_le_card (augUsedVertices_cycleWalkEdges hℓ v hinj ▸ fun u hu ↦
      mem_inter.mpr ⟨(mem_augUsedVertices_iff _ u).mpr ⟨e, he, hu⟩, he_enl hu⟩)
    rw [e.2] at hcard; omega
private lemma outsideVertex_of_mem_outsideSet {u : Fin (N + 1)} (hu : u ∈ outsideSet A) :
    ∃ v : OutsideVertex N A, Fin.succ v.1 = u := by
  cases u using Fin.cases with
  | zero => exact absurd hu (zero_notMem_outsideSet A)
  | succ i => exact ⟨⟨i, mem_sdiff.mpr ⟨mem_univ i, (succ_mem_outsideSet_iff A i).mp hu⟩⟩, rfl⟩
private noncomputable def validPieceCols : Finset (Finset (Finset (AugEdge N))) := by
  classical exact (colorfulNonDirectPieces A L χ).powerset.filter fun 𝒞 ↦
    (𝒞 : Set (Finset (AugEdge N))).PairwiseDisjoint (augColorSet A χ)
private lemma mem_validPieceCols_iff {𝒞 : Finset (Finset (AugEdge N))} :
    𝒞 ∈ validPieceCols A L χ ↔ 𝒞 ⊆ colorfulNonDirectPieces A L χ ∧
      (𝒞 : Set (Finset (AugEdge N))).PairwiseDisjoint (augColorSet A χ) := by
  unfold validPieceCols; classical simp
private lemma pairwiseDisjoint_edges_of_validPieceCols {𝒞 : Finset (Finset (AugEdge N))}
    (h𝒞 : 𝒞 ∈ validPieceCols A L χ) : (𝒞 : Set (Finset (AugEdge N))).PairwiseDisjoint id ∧
      ∀ Q₁ ∈ 𝒞, ∀ Q₂ ∈ 𝒞, Q₁ ≠ Q₂ → augUsedVertices Q₁ ∩ augUsedVertices Q₂ ⊆ enlargedSet A := by
  obtain ⟨hsub, hpcol⟩ := (mem_validPieceCols_iff A L χ).mp h𝒞
  have hsep : ∀ Q₁ ∈ 𝒞, ∀ Q₂ ∈ 𝒞, Q₁ ≠ Q₂ →
      augUsedVertices Q₁ ∩ augUsedVertices Q₂ ⊆ enlargedSet A := fun Q₁ h1 Q₂ h2 hne u hu ↦ by
    by_contra hn; obtain ⟨v, rfl⟩ := outsideVertex_of_mem_outsideSet A
      ((mem_outsideSet_iff_notMem_enlargedSet A u).mpr hn)
    exact disjoint_left.mp (disjoint_augOutside_of_disjoint_color A L χ (hpcol h1 h2 hne))
      ((mem_augOutsideVertices_iff A Q₁ v).mpr (mem_inter.mp hu).1)
      ((mem_augOutsideVertices_iff A Q₂ v).mpr (mem_inter.mp hu).2)
  refine ⟨fun Q₁ h1 Q₂ h2 hne ↦ disjoint_left.mpr fun e he1 he2 ↦ ?_, hsep⟩
  obtain ⟨hQ₁, _, hne1, _⟩ := (mem_colorfulNonDirectPieces_iff A L χ Q₁).mp (hsub h1)
  obtain ⟨u, hue, hu_out⟩ := exists_mem_outsideSet_of_mem_nonDirectPiece A hQ₁ hne1 he1
  exact (mem_outsideSet_iff_notMem_enlargedSet A u).mp hu_out (hsep Q₁ h1 Q₂ h2 hne
    (mem_inter.mpr ⟨(mem_augUsedVertices_iff Q₁ u).mpr ⟨e, he1, hue⟩,
      (mem_augUsedVertices_iff Q₂ u).mpr ⟨e, he2, hue⟩⟩))
private lemma skExpIter_eq_sum_validPieceCols (j : ℕ) :
    skExpIter hM h ω A L χ j = ∑ 𝒞 ∈ (validPieceCols A L χ).filter (·.card = j),
      skAugMonomial hM h ω A L χ (𝒞.biUnion id) := by
  classical let μ := skAugMonomial hM h ω A L χ
  induction j with
  | zero =>
    rw [show (validPieceCols A L χ).filter (·.card = 0) = {∅} from ext fun 𝒞 ↦ by
      simp only [mem_filter, mem_validPieceCols_iff, card_eq_zero, mem_singleton]
      exact ⟨(·.2), by rintro rfl; exact ⟨⟨empty_subset _, by simp⟩, rfl⟩⟩,
      skExpIter_zero, sum_singleton, biUnion_empty, skAugMonomial_empty]
  | succ j ih =>
    rw [skExpIter_succ, ih, skPiecePoly_eq_sum_pieces, sum_skArrayMul]
    let Vj := (validPieceCols A L χ).filter (·.card = j)
    let Vj1 := (validPieceCols A L χ).filter (·.card = j + 1)
    let 𝒬 := colorfulNonDirectPieces A L χ
    let LHS := (Vj ×ˢ 𝒬).filter fun p ↦
      Disjoint (augColorSet A χ (p.1.biUnion id)) (augColorSet A χ p.2)
    let RHS := (Vj1 ×ˢ 𝒬).filter fun q ↦ q.2 ∈ q.1
    have hnot_mem p (hp : p ∈ LHS) (hmem : p.2 ∈ p.1) : False := by
      have hemp := disjoint_self.mp (Disjoint.mono_left ((augColorSet_biUnion A χ p.1 id).symm ▸
        subset_biUnion_of_mem (augColorSet A χ) hmem) (mem_filter.mp hp).2)
      rw [Finset.bot_eq_empty, augColorSet_def, image_eq_empty] at hemp
      exact ((mem_colorfulNonDirectPieces_iff A L χ p.2).mp
        (mem_product.mp (mem_filter.mp hp).1).2).2.2.1.ne_empty hemp
    ext idx; simp only [skArraySmul_apply, Finset.sum_apply]
    have hprod : (∑ 𝒞 ∈ Vj, skArrayMul (μ (𝒞.biUnion id)) (∑ Q ∈ 𝒬, μ Q) idx) =
        ∑ p ∈ LHS, μ ((insert p.2 p.1).biUnion id) idx := by
      simp only [LHS, sum_filter, sum_product]; refine sum_congr rfl fun 𝒞 _ ↦ ?_
      rw [skArrayMul_sum, Finset.sum_apply]; refine sum_congr rfl fun Q hQ ↦ ?_
      obtain ⟨hQ_pc, _, hQ_ne, _⟩ := (mem_colorfulNonDirectPieces_iff A L χ Q).mp hQ
      rw [skArrayMul_skAugMonomial hM h ω A L χ fun hd_out ↦ disjoint_left.mpr fun e he1 he2 ↦ by
        obtain ⟨u, hue, hu_out⟩ := exists_mem_outsideSet_of_mem_nonDirectPiece A hQ_pc hQ_ne he2
        obtain ⟨v, rfl⟩ := outsideVertex_of_mem_outsideSet A hu_out
        exact disjoint_left.mp hd_out ((mem_augOutsideVertices_iff A _ v).mpr
          ((mem_augUsedVertices_iff _ _).mpr ⟨e, he1, hue⟩)) ((mem_augOutsideVertices_iff A _ v).mpr
          ((mem_augUsedVertices_iff _ _).mpr ⟨e, he2, hue⟩))]
      split_ifs; · dsimp only [μ]; rw [biUnion_insert, id, union_comm]
      · rfl
    have hrhs : ((j + 1 : ℝ) * ∑ 𝒞' ∈ Vj1, μ (𝒞'.biUnion id) idx) =
        ∑ q ∈ RHS, μ (q.1.biUnion id) idx := by
      simp only [RHS, sum_filter, sum_product, mul_sum]; refine sum_congr rfl fun 𝒞' h𝒞' ↦ ?_
      have hsub' := ((mem_validPieceCols_iff A L χ).mp (mem_filter.mp h𝒞').1).1
      rw [← sum_filter, show 𝒬.filter (· ∈ 𝒞') = 𝒞' from ext fun Q ↦
          ⟨fun h ↦ (mem_filter.mp h).2, fun hc ↦ mem_filter.mpr ⟨hsub' hc, hc⟩⟩,
        sum_const, (mem_filter.mp h𝒞').2, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hbij : (∑ p ∈ LHS, μ ((insert p.2 p.1).biUnion id) idx) =
        ∑ q ∈ RHS, μ (q.1.biUnion id) idx := sum_nbij' (fun p ↦ (insert p.2 p.1, p.2))
      (fun q ↦ (q.1.erase q.2, q.2)) (fun p hp ↦ by
        obtain ⟨hp_prod, hdc⟩ := mem_filter.mp hp; obtain ⟨h𝒞, hQ_mem⟩ := mem_product.mp hp_prod
        obtain ⟨hsub, hpcol⟩ := (mem_validPieceCols_iff A L χ).mp (mem_filter.mp h𝒞).1
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨(mem_validPieceCols_iff A L χ).mpr
          ⟨insert_subset hQ_mem hsub, (coe_insert (s := p.1) (a := p.2)) ▸ hpcol.insert
            fun Q' hQ' _ ↦ (by rw [← disjoint_biUnion_left, ← augColorSet_biUnion]; exact hdc :
              ∀ Q' ∈ p.1, Disjoint (augColorSet A χ Q') (augColorSet A χ p.2)) Q' hQ' |>.symm⟩,
          by rw [card_insert_of_notMem (hnot_mem p hp), (mem_filter.mp h𝒞).2]⟩, hQ_mem⟩,
          mem_insert_self _ _⟩)
      (fun q hq ↦ by
        obtain ⟨hq_prod, hQ_in⟩ := mem_filter.mp hq; obtain ⟨h𝒞', hQ_mem⟩ := mem_product.mp hq_prod
        obtain ⟨hsub', hpcol'⟩ := (mem_validPieceCols_iff A L χ).mp (mem_filter.mp h𝒞').1
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨(mem_validPieceCols_iff A L χ).mpr
          ⟨(erase_subset q.2 q.1).trans hsub', hpcol'.subset (erase_subset q.2 q.1)⟩,
          by rw [card_erase_of_mem hQ_in, (mem_filter.mp h𝒞').2]; rfl⟩, hQ_mem⟩, ?_⟩
        rw [augColorSet_biUnion, disjoint_biUnion_left]
        exact fun Q' hQ' ↦ hpcol' (mem_erase.mp hQ').2 hQ_in (mem_erase.mp hQ').1)
      (fun p hp ↦ Prod.ext (erase_insert (hnot_mem p hp)) rfl)
      (fun q hq ↦ Prod.ext (insert_erase (mem_filter.mp hq).2) rfl) fun _ _ ↦ rfl
    change (j + 1 : ℝ)⁻¹ * (∑ 𝒞 ∈ Vj, skArrayMul (μ (𝒞.biUnion id)) (∑ Q ∈ 𝒬, μ Q) idx) =
      ∑ 𝒞' ∈ Vj1, μ (𝒞'.biUnion id) idx
    rw [hprod, hbij, ← hrhs, inv_mul_cancel_left₀ (by positivity)]
private lemma skExpPoly_eq_sum_validPieceCols : skExpPoly hM h ω A L χ =
    ∑ 𝒞 ∈ validPieceCols A L χ, skAugMonomial hM h ω A L χ (𝒞.biUnion id) := by
  classical rw [skExpPoly_def]; simp only [skExpIter_eq_sum_validPieceCols hM h ω A L χ]
  rw [show (∑ j ∈ range (L + 1), ∑ 𝒞 ∈ (validPieceCols A L χ).filter (·.card = j),
        skAugMonomial hM h ω A L χ (𝒞.biUnion id)) = ∑ 𝒞 ∈ (validPieceCols A L χ).filter
        (·.card ≤ L), skAugMonomial hM h ω A L χ (𝒞.biUnion id) by
    rw [← sum_fiberwise_of_maps_to
      (fun _ h𝒞 ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h𝒞).2))]
    exact sum_congr rfl fun j hj ↦ sum_congr (ext fun 𝒞 ↦ by
      simp only [mem_filter]; exact ⟨fun ⟨h1, rfl⟩ ↦ ⟨⟨h1, Nat.le_of_lt_succ (mem_range.mp hj)⟩,
        rfl⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩) fun _ _ ↦ rfl, sum_filter]
  refine sum_congr rfl fun 𝒞 h𝒞 ↦ ?_; split_ifs; · rfl
  · symm; have hm_ge : 𝒞.card ≤ origEdgeCount (𝒞.biUnion id) := by
      rw [origEdgeCount_biUnion_of_pairwiseDisjoint
        (pairwiseDisjoint_edges_of_validPieceCols A L χ h𝒞).1, card_eq_sum_ones]
      exact sum_le_sum fun Q hQ ↦ by
        obtain ⟨hpc, _, hne, _⟩ := (mem_colorfulNonDirectPieces_iff A L χ Q).mp
          (((mem_validPieceCols_iff A L χ).mp h𝒞).1 hQ)
        exact one_le_origEdgeCount_of_outsideSet_nonempty hpc
          ((augOutsideVertices_nonempty_iff A Q).mp hne)
    rw [skAugMonomial_def, skArrayTerm_of_gt (by omega)]; rfl
private noncomputable def directEdges : Finset (AugEdge N) := univ.filter (·.1 ⊆ enlargedSet A)
private lemma mem_directEdges_iff {e : AugEdge N} :
    e ∈ directEdges A ↔ e.1 ⊆ enlargedSet A := by unfold directEdges; simp
private lemma augOutside_singleton_eq_empty {e : AugEdge N} (he : e.1 ⊆ enlargedSet A) :
    augOutsideVertices A {e} = ∅ := (augOutsideVertices_eq_empty_iff A {e}).mpr
  ((augUsedVertices_inter_outsideSet_eq_empty_iff
    (mem_union_left _ (singleton_mem_pathPieces_of_subset_enlargedSet he))).mpr
    ((isDirectEdgePiece_iff A {e}).mpr ⟨e, he, rfl⟩))
private lemma skAugMonomial_mkAugEdge {u v : Fin (N + 1)} (huv : u ≠ v)
    (hu : u ∈ enlargedSet A) (hv : v ∈ enlargedSet A) :
    skAugMonomial hM h ω A L χ {mkAugEdge huv} =
      skArrayTerm (if u = 0 ∨ v = 0 then 0 else 1) ∅
        (fun w ↦ if w.1 = u ∨ w.1 = v then 1 else 0) (augPairWeight hM h ω u v) := by
  let e : AugEdge N := mkAugEdge huv
  have hcol : augColorSet A χ {e} = ∅ := by
    rw [augColorSet_def, augOutside_singleton_eq_empty A fun x hx ↦ by
      rcases (mem_mkAugEdge_iff huv).mp hx with rfl | rfl <;> assumption]; simp
  have hm : origEdgeCount ({e} : Finset (AugEdge N)) = if u = 0 ∨ v = 0 then 0 else 1 := by
    rw [origEdgeCount_def, filter_singleton]; by_cases h0 : u = 0 ∨ v = 0
    · simp [e, h0, h0.elim (Or.inl ·.symm) (Or.inr ·.symm)]
    · simp [e, h0, show (0 : Fin (N + 1)) ∉ e.1 from fun hm0 ↦ h0
        (((mem_mkAugEdge_iff huv).mp hm0).elim (Or.inl ·.symm) (Or.inr ·.symm))]
  have hdeg : (fun w : enlargedSet A ↦ degState (augDegree {e} w.1)) =
      fun w ↦ if w.1 = u ∨ w.1 = v then 1 else 0 := funext fun w ↦ by
    rw [augDegree_def, filter_singleton]; by_cases hw : w.1 = u ∨ w.1 = v
    · simp [e, hw]
    · simp [hw, show w.1 ∉ e.1 from fun hc ↦ hw ((mem_mkAugEdge_iff huv).mp hc)]
  rw [skAugMonomial_def, hm, hcol, hdeg, augPieceWeight_def, prod_singleton,
    augPairWeight_of_ne hM h ω huv]
private lemma foldr_directEdge_monomial (l : List (AugEdge N)) (hl_nodup : l.Nodup)
    (hl_dir : ∀ e ∈ l, e.1 ⊆ enlargedSet A) {H₀ : Finset (AugEdge N)} (hH₀ : ∀ e ∈ l, e ∉ H₀) :
    l.foldr (fun e F ↦ skArrayMul (skArrayAdd skArrayOne (skAugMonomial hM h ω A L χ {e})) F)
        (skAugMonomial hM h ω A L χ H₀) =
      ∑ D ∈ l.toFinset.powerset, skAugMonomial hM h ω A L χ (D ∪ H₀) := by
  classical induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨he_l, hl_nd⟩ := List.nodup_cons.mp hl_nodup; have he_H₀ := hH₀ e List.mem_cons_self
    rw [List.foldr_cons, ih hl_nd (fun x hx ↦ hl_dir x (List.mem_cons_of_mem e hx))
      (fun x hx ↦ hH₀ x (List.mem_cons_of_mem e hx)), skArrayMul_sum, List.toFinset_cons,
      powerset_insert, sum_union (disjoint_left.mpr fun D hD₁ hD₂ ↦ by
        obtain ⟨D', _, rfl⟩ := mem_image.mp hD₂
        exact he_l (List.mem_toFinset.mp (mem_powerset.mp hD₁ (mem_insert_self e D')))),
      sum_image fun D₁ hD₁ D₂ hD₂ heq ↦ by
        rw [← erase_insert fun hm ↦ he_l (List.mem_toFinset.mp (mem_powerset.mp hD₁ hm)), heq,
          erase_insert fun hm ↦ he_l (List.mem_toFinset.mp (mem_powerset.mp hD₂ hm))],
      ← sum_add_distrib]
    refine sum_congr rfl fun D hD ↦ ?_
    have hdc : Disjoint (augColorSet A χ {e}) (augColorSet A χ (D ∪ H₀)) := by
      rw [augColorSet_def, augOutside_singleton_eq_empty A (hl_dir e List.mem_cons_self)]; simp
    rw [add_skArrayMul, one_skArrayMul, skArrayMul_skAugMonomial hM h ω A L χ fun _ ↦
      disjoint_singleton_left.mpr fun hm ↦ (mem_union.mp hm).elim
        (fun h1 ↦ he_l (List.mem_toFinset.mp (mem_powerset.mp hD h1))) he_H₀]
    simp only [hdc, ↓reduceIte, insert_union, singleton_union]; rfl
private def origDirectEdge (p : Fin N × Fin N) : AugEdge N :=
  if h : p.1 < p.2 then mkAugEdge ((Fin.succ_injective N).ne (ne_of_lt h)) else auxAugEdge p.1
private lemma skAssembledPoly_eq_sum : skAssembledPoly hM h ω A L χ =
    ∑ 𝒞 ∈ validPieceCols A L χ, ∑ D ∈ (directEdges A).powerset,
      skAugMonomial hM h ω A L χ (D ∪ 𝒞.biUnion id) := by
  classical let fullList := (skBranchPairs A).map origDirectEdge ++ (skBranchList A).map auxAugEdge
  let step (e : AugEdge N) (F : SKArray N A L) : SKArray N A L :=
    skArrayMul (skArrayAdd skArrayOne (skAugMonomial hM h ω A L χ {e})) F
  have hfold_map {α : Type} (l : List α) (m : α → AugEdge N) (g : α → SKArray N A L →
      SKArray N A L) (init : SKArray N A L) (hm : ∀ x ∈ l, ∀ acc, g x acc = step (m x) acc) :
      l.foldr g init = (l.map m).foldr step init := by
    induction l with | nil => rfl | cons a tl ih =>
      rw [List.map_cons, List.foldr_cons, List.foldr_cons, hm a List.mem_cons_self,
        ih fun x hx ↦ hm x (List.mem_cons_of_mem a hx)]
  have haux_f := hfold_map (skBranchList A) auxAugEdge
    (fun a F ↦ skArrayMul (skAuxEdgeFactor hM h ω A L a) F) (skExpPoly hM h ω A L χ)
    fun a ha F ↦ by
      have hm := skAugMonomial_mkAugEdge hM h ω A L χ (Fin.succ_ne_zero a).symm
        (zero_mem_enlargedSet A)
        ((succ_mem_enlargedSet_iff A a).mpr ((mem_skBranchList_iff A a).mp ha))
      simp only [true_or, ↓reduceIte] at hm
      simp only [step, auxAugEdge_def, skAuxEdgeFactor_def, hm]
  have horig_f := hfold_map (skBranchPairs A) origDirectEdge
    (fun p F ↦ skArrayMul (skOrigEdgeFactor hM h ω A L p.1 p.2) F) (skAuxUpdatedPoly hM h ω A L χ)
    fun p hp F ↦ by
      obtain ⟨ha, ha', hlt⟩ := (mem_skBranchPairs_iff A p).mp hp
      have hm := skAugMonomial_mkAugEdge hM h ω A L χ ((Fin.succ_injective N).ne (ne_of_lt hlt))
        ((succ_mem_enlargedSet_iff A p.1).mpr ha) ((succ_mem_enlargedSet_iff A p.2).mpr ha')
      simp only [Fin.succ_ne_zero, or_self, ↓reduceIte] at hm
      simp only [step, origDirectEdge, hlt, ↓reduceDIte, skOrigEdgeFactor_def, hm]
  have hnodup_full : fullList.Nodup := List.nodup_append.mpr
    ⟨(List.nodup_map_iff_inj_on (nodup_skBranchPairs A)).mpr fun p₁ hp₁ p₂ hp₂ heq ↦ by
      obtain ⟨_, _, h1⟩ := (mem_skBranchPairs_iff A p₁).mp hp₁
      obtain ⟨_, _, h2⟩ := (mem_skBranchPairs_iff A p₂).mp hp₂
      simp only [origDirectEdge, h1, h2, ↓reduceDIte] at heq
      rcases (mkAugEdge_eq_iff _ _).mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Prod.ext (Fin.succ_injective N e1) (Fin.succ_injective N e2)
      · exact absurd (lt_trans h1 (Fin.succ_injective N e2 ▸ Fin.succ_injective N e1 ▸ h2))
          (lt_irrefl _),
     (nodup_skBranchList A).map auxAugEdge_injective, fun e₁ ho e₂ ha h_eq ↦ by
      subst h_eq; obtain ⟨p, hp_m, hp⟩ := List.mem_map.mp ho
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, hlt⟩ := (mem_skBranchPairs_iff A p).mp hp_m
      simp only [origDirectEdge, hlt, ↓reduceDIte] at hp
      rcases (mem_mkAugEdge_iff _).mp (hp ▸ zero_mem_auxAugEdge a) with h1 | h2 <;>
        exact (Fin.succ_ne_zero _) (by symm; assumption)⟩
  have htoFinset : fullList.toFinset = directEdges A := by
    ext e; simp only [fullList, List.toFinset_append, mem_union, List.mem_toFinset,
      mem_directEdges_iff]; constructor
    · rintro (ho | ha)
      · obtain ⟨p, hp_m, rfl⟩ := List.mem_map.mp ho
        obtain ⟨ha, ha', hlt⟩ := (mem_skBranchPairs_iff A p).mp hp_m
        simp only [origDirectEdge, hlt, ↓reduceDIte]
        exact fun u hu ↦ by rcases (mem_mkAugEdge_iff _).mp hu with rfl | rfl <;> simp [ha, ha']
      · obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; intro u hu
        rw [auxAugEdge_def, mem_mkAugEdge_iff] at hu
        rcases hu with rfl | rfl <;> simp [(mem_skBranchList_iff A a).mp ha_m]
    · intro henl; by_cases h0 : (0 : Fin (N + 1)) ∈ e.1
      · obtain ⟨a, rfl⟩ := (zero_mem_augEdge_iff e).mp h0
        exact Or.inr (List.mem_map.mpr ⟨a, (mem_skBranchList_iff A a).mpr
          ((succ_mem_enlargedSet_iff A a).mp (henl ((succ_mem_auxAugEdge_iff a a).mpr rfl))), rfl⟩)
      · obtain ⟨u, v, huv, rfl⟩ := exists_eq_mkAugEdge e
        have hnz : ∀ w ∈ ({u, v} : Finset _), w ≠ 0 := fun w hw hc ↦ h0 (hc ▸ by
          rcases mem_insert.mp hw with rfl | hw2
          · exact (mem_mkAugEdge_iff huv).mpr (Or.inl rfl)
          · rw [mem_singleton.mp hw2]; exact (mem_mkAugEdge_iff huv).mpr (Or.inr rfl))
        obtain ⟨a, ha⟩ : ∃ a : Fin N, Fin.succ a = u :=
          ⟨u.pred (hnz u (mem_insert_self _ _)), Fin.succ_pred u _⟩
        obtain ⟨a', ha'⟩ : ∃ a' : Fin N, Fin.succ a' = v :=
          ⟨v.pred (hnz v (mem_insert_of_mem (mem_singleton_self _))), Fin.succ_pred v _⟩
        subst ha ha'
        have haA := (succ_mem_enlargedSet_iff A a).mp
          (henl ((mem_mkAugEdge_iff huv).mpr (Or.inl rfl)))
        have ha'A := (succ_mem_enlargedSet_iff A a').mp
          (henl ((mem_mkAugEdge_iff huv).mpr (Or.inr rfl)))
        rcases lt_or_gt_of_ne (fun hc : a = a' ↦ huv (congrArg Fin.succ hc)) with hlt | hgt
        · exact Or.inl (List.mem_map.mpr ⟨(a, a'), (mem_skBranchPairs_iff A _).mpr ⟨haA, ha'A, hlt⟩,
            by simp [origDirectEdge, hlt]⟩)
        · exact Or.inl (List.mem_map.mpr ⟨(a', a), (mem_skBranchPairs_iff A _).mpr ⟨ha'A, haA, hgt⟩,
            by simp [origDirectEdge, hgt, mkAugEdge_comm huv]⟩)
  have hfull_dir e (he : e ∈ fullList) : e.1 ⊆ enlargedSet A :=
    (mem_directEdges_iff A).mp (htoFinset ▸ List.mem_toFinset.mpr he)
  have hfold_sum (l : List (AugEdge N)) (s : Finset (Finset (Finset (AugEdge N))))
      (f : Finset (Finset (AugEdge N)) → SKArray N A L) :
      l.foldr step (∑ c ∈ s, f c) = ∑ c ∈ s, l.foldr step (f c) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldr_cons, ih, step, skArrayMul_sum]
  rw [skAssembledPoly_eq_foldr, horig_f, skAuxUpdatedPoly_eq_foldr, haux_f, ← List.foldr_append,
    skExpPoly_eq_sum_validPieceCols hM h ω A L χ, hfold_sum]
  refine sum_congr rfl fun 𝒞 h𝒞 ↦ ?_
  have hno_dir e (he : e ∈ fullList) (hmem : e ∈ 𝒞.biUnion id) : False := by
    obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp hmem
    obtain ⟨hpc, _, hne, _⟩ := (mem_colorfulNonDirectPieces_iff A L χ Q).mp
      (((mem_validPieceCols_iff A L χ).mp h𝒞).1 hQ)
    obtain ⟨u, hue, hu_out⟩ := exists_mem_outsideSet_of_mem_nonDirectPiece A hpc hne heQ
    exact (mem_outsideSet_iff_notMem_enlargedSet A u).mp hu_out (hfull_dir e he hue)
  change fullList.foldr (fun e F ↦ skArrayMul (skArrayAdd skArrayOne
    (skAugMonomial hM h ω A L χ {e})) F) (skAugMonomial hM h ω A L χ (𝒞.biUnion id)) = _
  rw [foldr_directEdge_monomial hM h ω A L χ fullList hnodup_full hfull_dir hno_dir, htoFinset]
end ExponentialAndDirectEdges

section AcceptingSumAndMainIdentity
/-- Target degree-state vector on `enlargedSet A` assigning state `d₀` to `0` and `4` on $A$. -/
def skAcceptingDeg (N : ℕ) (A : Finset (Fin N)) (d₀ : Fin 6) : enlargedSet A → Fin 6 :=
  fun u ↦ if u.1 = 0 then d₀ else 4
lemma skAcceptingDeg_def (N : ℕ) (A : Finset (Fin N)) (d₀ : Fin 6) :
    skAcceptingDeg N A d₀ = fun u ↦ if u.1 = 0 then d₀ else 4 := by unfold skAcceptingDeg; rfl
@[simp] lemma skAcceptingDeg_apply (N : ℕ) (A : Finset (Fin N)) (d₀ : Fin 6) (u : enlargedSet A) :
    skAcceptingDeg N A d₀ u = if u.1 = 0 then d₀ else 4 := by unfold skAcceptingDeg; rfl
/-- Accepting coefficient sum $\sum_{d_0 \in \{0, 2, 4\}} F(k, S, d^{(d_0)})$
(`\eqref{eq:sk-accepting-coefficient}`). -/
noncomputable def skAcceptingSum {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (F : SKArray N A L) (k : Fin (L + 1)) (S : Finset (Fin (2 * L))) : ℝ :=
  ∑ d₀ ∈ ({0, 2, 4} : Finset (Fin 6)), F (k, S, skAcceptingDeg N A d₀)
lemma skAcceptingSum_def {N : ℕ} {A : Finset (Fin N)} {L : ℕ} (F : SKArray N A L)
    (k : Fin (L + 1)) (S : Finset (Fin (2 * L))) : skAcceptingSum F k S =
      ∑ d₀ ∈ ({0, 2, 4} : Finset (Fin 6)), F (k, S, skAcceptingDeg N A d₀) := by
  unfold skAcceptingSum; rfl
lemma skAcceptingSum_sum {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (s : Finset ι) (f : ι → SKArray N A L) (k : Fin (L + 1)) (S : Finset (Fin (2 * L))) :
    skAcceptingSum (∑ i ∈ s, f i) k S = ∑ i ∈ s, skAcceptingSum (f i) k S := by
  simp only [skAcceptingSum_def, Finset.sum_apply]; exact sum_comm
private lemma skAcceptingSum_skAugMonomial {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} {h : ℝ}
    {ω : Interaction M N → ℝ} {A : Finset (Fin N)} {L : ℕ} {χ : SKColoring N A L}
    (H : Finset (AugEdge N)) (k : Fin (L + 1)) (S : Finset (Fin (2 * L))) :
    skAcceptingSum (skAugMonomial hM h ω A L χ H) k S =
      if origEdgeCount H = k.1 ∧ augColorSet A χ H = S ∧ Even (augDegree H 0) ∧
          (∀ a ∈ A, Even (augDegree H (Fin.succ a)) ∧ 4 ≤ augDegree H (Fin.succ a)) then
        augPieceWeight hM h ω H else 0 := by
  rw [skAcceptingSum_def, skAugMonomial_def]
  have hd_iff (d₀ : Fin 6) : (k.1 = origEdgeCount H ∧ S = augColorSet A χ H ∧
        skAcceptingDeg N A d₀ = fun u ↦ degState (augDegree H u.1)) ↔
      d₀ = degState (augDegree H 0) ∧ origEdgeCount H = k.1 ∧ augColorSet A χ H = S ∧
        ∀ a ∈ A, Even (augDegree H (Fin.succ a)) ∧ 4 ≤ augDegree H (Fin.succ a) := by
    rw [funext_iff]; simp only [skAcceptingDeg_apply]; constructor
    · rintro ⟨hk, hS, hd⟩
      have hd0 := hd ⟨0, zero_mem_enlargedSet A⟩; simp only [↓reduceIte] at hd0
      refine ⟨hd0, hk.symm, hS.symm, fun a ha ↦ (degState_eq_four_iff _).mp (by
        simpa [Fin.succ_ne_zero] using
          (hd ⟨Fin.succ a, (succ_mem_enlargedSet_iff A a).mpr ha⟩).symm)⟩
    · rintro ⟨rfl, hk, hS, hA⟩; refine ⟨hk.symm, hS.symm, fun ⟨v, hv⟩ ↦ ?_⟩
      cases v using Fin.cases with
      | zero => simp
      | succ a => simpa [Fin.succ_ne_zero] using
          ((degState_eq_four_iff _).mpr (hA a ((succ_mem_enlargedSet_iff A a).mp hv))).symm
  simp only [skArrayTerm_apply, hd_iff]; split_ifs with hc
  · rw [sum_eq_single (degState (augDegree H 0))]
    · split_ifs with hcond
      · rfl
      · exact absurd ⟨rfl, hc.1, hc.2.1, hc.2.2.2⟩ hcond
    · intro d₀ _ hne; simp [hne]
    · exact fun hnot ↦ absurd ((degState_mem_acceptZero_iff _).mpr hc.2.2.1) hnot
  · refine sum_eq_zero fun d₀ hd₀ ↦ ?_; split_ifs with h0
    · exact absurd ⟨h0.2.1, h0.2.2.1, (degState_mem_acceptZero_iff _).mp (h0.1 ▸ hd₀), h0.2.2.2⟩ hc
    · rfl
/-- Main piece-assembly identity (`\eqref{eq:sk-accepting-coefficient}`): the accepting
coefficient sum of `skAssembledPoly` ($F_A$) at `(k, S)` equals `colorfulGraphSum h ω A χ k.1 S`
($f_A^\chi(k, S)$). -/
theorem skAcceptingSum_eq_colorfulGraphSum {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L)
    (k : Fin (L + 1)) (S : Finset (Fin (2 * L))) :
    skAcceptingSum (skAssembledPoly hM h ω A L χ) k S = colorfulGraphSum h ω A χ k.1 S := by
  classical rw [skAssembledPoly_eq_sum hM h ω A L χ, colorfulGraphSum_def]
  simp only [skAcceptingSum_sum, skAcceptingSum_skAugMonomial hM]
  let sing := fun D : Finset (AugEdge N) ↦ D.image ({·} : AugEdge N → Finset (AugEdge N))
  let pairs := validPieceCols A L χ ×ˢ (directEdges A).powerset
  let goodPairs := pairs.filter fun p ↦
    let H := p.2 ∪ p.1.biUnion id
    origEdgeCount H = k.1 ∧ augColorSet A χ H = S ∧ Even (augDegree H 0) ∧
      ∀ a ∈ A, Even (augDegree H (Fin.succ a)) ∧ 4 ≤ augDegree H (Fin.succ a)
  rw [← sum_product', ← sum_filter]
  have hbi_sing (D : Finset (AugEdge N)) : (sing D).biUnion id = D := by
    ext x; simp only [sing, mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hx⟩ ↦ (mem_singleton.mp hx) ▸ he,
      fun hx ↦ ⟨{x}, ⟨x, hx, rfl⟩, mem_singleton_self x⟩⟩
  have hfull_decomp : ∀ p ∈ pairs, let 𝒬f := sing p.2 ∪ p.1
      𝒬f ⊆ pathPieces N A ∪ cyclePieces N A ∧ (𝒬f : Set (Finset (AugEdge N))).PairwiseDisjoint id ∧
      𝒬f.biUnion id = p.2 ∪ p.1.biUnion id ∧
      (∀ Q₁ ∈ 𝒬f, ∀ Q₂ ∈ 𝒬f, Q₁ ≠ Q₂ → augUsedVertices Q₁ ∩ augUsedVertices Q₂ ⊆ enlargedSet A) ∧
      IsColorfulAugGraph A χ (p.2 ∪ p.1.biUnion id) := by
    rintro ⟨𝒞, D⟩ hp; obtain ⟨h𝒞, hD⟩ := mem_product.mp hp
    obtain ⟨h𝒞_sub, h𝒞_pcol⟩ := (mem_validPieceCols_iff A L χ).mp h𝒞
    obtain ⟨h𝒞_disj, h𝒞_sep⟩ := pairwiseDisjoint_edges_of_validPieceCols A L χ h𝒞
    have hD_dir e (he : e ∈ D) : e.1 ⊆ enlargedSet A :=
      (mem_directEdges_iff A).mp (mem_powerset.mp hD he)
    have hno_share e (he : e ∈ D) Q (hQ : Q ∈ 𝒞) (heQ : e ∈ Q) : False := by
      obtain ⟨hpc, _, hne, _⟩ := (mem_colorfulNonDirectPieces_iff A L χ Q).mp (h𝒞_sub hQ)
      obtain ⟨u, hue, hu_out⟩ := exists_mem_outsideSet_of_mem_nonDirectPiece A hpc hne heQ
      exact (mem_outsideSet_iff_notMem_enlargedSet A u).mp hu_out (hD_dir e he hue)
    refine ⟨union_subset (fun Q hQ ↦ ?_) (fun Q hQ ↦
        ((mem_colorfulNonDirectPieces_iff A L χ Q).mp (h𝒞_sub hQ)).1),
      fun Q₁ h1 Q₂ h2 hne ↦ ?_, by dsimp only; rw [union_biUnion, hbi_sing],
      fun Q₁ h1 Q₂ h2 hne ↦ ?_, ?_⟩
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hQ
      exact mem_union_left _ (singleton_mem_pathPieces_of_subset_enlargedSet (hD_dir e he))
    · rw [mem_coe] at h1 h2
      rcases mem_union.mp h1 with hd1 | hc1 <;> rcases mem_union.mp h2 with hd2 | hc2
      · obtain ⟨_, _, rfl⟩ := mem_image.mp hd1; obtain ⟨_, _, rfl⟩ := mem_image.mp hd2
        exact disjoint_singleton.mpr fun hc ↦ hne (by rw [hc])
      · obtain ⟨e₁, he₁, rfl⟩ := mem_image.mp hd1
        exact disjoint_singleton_left.mpr (hno_share e₁ he₁ Q₂ hc2)
      · obtain ⟨e₂, he₂, rfl⟩ := mem_image.mp hd2
        exact disjoint_singleton_right.mpr (hno_share e₂ he₂ Q₁ hc1)
      · exact h𝒞_disj hc1 hc2 hne
    · rcases mem_union.mp h1 with hd1 | hc1
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hd1
        exact inf_le_left.trans (by simpa using hD_dir e he)
      · rcases mem_union.mp h2 with hd2 | hc2
        · obtain ⟨e, he, rfl⟩ := mem_image.mp hd2
          exact inf_le_right.trans (by simpa using hD_dir e he)
        · exact h𝒞_sep Q₁ hc1 Q₂ hc2 hne
    · have hout_D : augOutsideVertices A D = ∅ := by
        rw [augOutsideVertices_eq_empty_iff]; ext u
        simp only [mem_inter, mem_augUsedVertices_iff, notMem_empty, iff_false, not_and]
        rintro ⟨e, he, hue⟩ hu_out
        exact (mem_outsideSet_iff_notMem_enlargedSet A u).mp hu_out (hD_dir e he hue)
      rw [isColorfulAugGraph_iff, augOutsideVertices_union, hout_D, empty_union,
        augOutsideVertices_biUnion]
      intro v₁ hv₁ v₂ hv₂ hχ; rw [mem_coe, mem_biUnion] at hv₁ hv₂
      obtain ⟨Q₁, hQ₁, hv₁Q⟩ := hv₁; obtain ⟨Q₂, hQ₂, hv₂Q⟩ := hv₂
      by_cases hQeq : Q₁ = Q₂
      · subst hQeq; exact ((isColorfulAugGraph_iff A χ Q₁).mp
          ((mem_colorfulNonDirectPieces_iff A L χ Q₁).mp (h𝒞_sub hQ₁)).2.1) hv₁Q hv₂Q hχ
      · exact False.elim (disjoint_left.mp (h𝒞_pcol hQ₁ hQ₂ hQeq)
          (augColorSet_def A χ Q₁ ▸ mem_image_of_mem χ hv₁Q)
          (hχ ▸ augColorSet_def A χ Q₂ ▸ mem_image_of_mem χ hv₂Q))
  have heven_of_good p (hp : p ∈ goodPairs) (v : Fin (N + 1)) :
      Even (augDegree (p.2 ∪ p.1.biUnion id) v) := by
    obtain ⟨hp_m, _, _, he0, hA_deg⟩ := mem_filter.mp hp
    obtain ⟨hsub, hdisj, hbi, hsep, _⟩ := hfull_decomp p hp_m
    cases v using Fin.cases with
    | zero => exact he0
    | succ i =>
      by_cases hi : i ∈ A; · exact (hA_deg i hi).1
      · rcases (hbi ▸ ((sk_piece_converse hM A _ hsub hdisj hsep).1 _
          ((succ_mem_outsideSet_iff A i).mpr hi)).1) with h0 | h2
        · rw [h0]; exact Even.zero
        · rw [h2]; exact ⟨1, rfl⟩
  refine sum_bij (fun p _ ↦ restrictOrigEdges hM (p.2 ∪ p.1.biUnion id))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun Γ hΓ ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hp_m, hk_eq, hS_eq, _, hA_deg⟩ := mem_filter.mp hp
    obtain ⟨hsub, hdisj, hbi, hsep, hcol_H⟩ := hfull_decomp p hp_m
    have hres := (sk_piece_converse hM A _ hsub hdisj hsep).2.2
      (hbi.symm ▸ heven_of_good p hp) (hbi.symm ▸ fun a ha ↦ (hA_deg a ha).2)
    dsimp only at hres; rw [hbi] at hres; obtain ⟨hbr, haug, -, -, hcard, -⟩ := hres
    exact (mem_colorfulGraphs_iff A χ k.1 S _).mpr
      ⟨(isColorfulAugGraph_augmentSKGraph_iff hM A χ _).mp (haug.symm ▸ hcol_H),
        hbr, hcard.symm.trans hk_eq, by rw [← augColorSet_augmentSKGraph hM A χ, haug, hS_eq]⟩
  · have hH_eq : p₁.2 ∪ p₁.1.biUnion id = p₂.2 ∪ p₂.1.biUnion id := by
      rw [← augmentSKGraph_restrictOrigEdges_of_even hM (heven_of_good p₁ hp₁), heq,
        augmentSKGraph_restrictOrigEdges_of_even hM (heven_of_good p₂ hp₂)]
    obtain ⟨hsub₁, hdisj₁, hbi₁, hsep₁, _⟩ := hfull_decomp p₁ (mem_filter.mp hp₁).1
    obtain ⟨hsub₂, hdisj₂, hbi₂, hsep₂, _⟩ := hfull_decomp p₂ (mem_filter.mp hp₂).1
    have hdeg_out u (hu_out : u ∈ outsideSet A)
        (hu_used : u ∈ augUsedVertices (p₁.2 ∪ p₁.1.biUnion id)) :
        augDegree (p₁.2 ∪ p₁.1.biUnion id) u = 2 :=
      (hbi₁ ▸ ((sk_piece_converse hM A _ hsub₁ hdisj₁ hsep₁).1 u hu_out).2).mpr hu_used
    have h𝒬_eq : sing p₁.2 ∪ p₁.1 = sing p₂.2 ∪ p₂.1 :=
      ((existsUnique_piece_decomposition A _ hdeg_out).choose_spec.2 _
        ⟨hsub₁, hdisj₁, hbi₁, hsep₁⟩).trans
        (((existsUnique_piece_decomposition A _ hdeg_out).choose_spec.2 _
          ⟨hsub₂, hdisj₂, hbi₂.trans hH_eq.symm, hsep₂⟩).symm)
    have hrec p (hp : p ∈ pairs) :
        (sing p.2 ∪ p.1).filter (fun Q ↦ (augOutsideVertices A Q).Nonempty) = p.1 ∧
        (directEdges A).filter (fun e ↦ {e} ∈ sing p.2 ∪ p.1) = p.2 := by
      rcases p with ⟨𝒞, D⟩; obtain ⟨h𝒞, hD⟩ := mem_product.mp hp
      have h𝒞_sub := ((mem_validPieceCols_iff A L χ).mp h𝒞).1
      refine ⟨ext fun Q ↦ ?_, ext fun e ↦ ?_⟩
      · simp only [sing, mem_filter, mem_union, mem_image]
        exact ⟨fun h ↦ h.1.elim (fun ⟨_, he, heq⟩ ↦ absurd (augOutside_singleton_eq_empty A
            ((mem_directEdges_iff A).mp (mem_powerset.mp hD he))) (heq ▸ h.2).ne_empty) id,
          fun hQ ↦ ⟨Or.inr hQ, ((mem_colorfulNonDirectPieces_iff A L χ Q).mp (h𝒞_sub hQ)).2.2.1⟩⟩
      · simp only [sing, mem_filter, mem_union, mem_image, singleton_inj, exists_eq_right]
        exact ⟨fun ⟨he_dir, h⟩ ↦ h.elim id (fun heC ↦ absurd (augOutside_singleton_eq_empty A
            ((mem_directEdges_iff A).mp he_dir))
            ((mem_colorfulNonDirectPieces_iff A L χ {e}).mp (h𝒞_sub heC)).2.2.1.ne_empty),
          fun heD ↦ ⟨mem_powerset.mp hD heD, Or.inl heD⟩⟩
    exact Prod.ext
      (by rw [← (hrec p₁ (mem_filter.mp hp₁).1).1, h𝒬_eq, (hrec p₂ (mem_filter.mp hp₂).1).1])
      (by rw [← (hrec p₁ (mem_filter.mp hp₁).1).2, h𝒬_eq, (hrec p₂ (mem_filter.mp hp₂).1).2])
  · obtain ⟨hcol, hbr, hcard, himg⟩ := (mem_colorfulGraphs_iff A χ k.1 S Γ).mp hΓ
    obtain ⟨𝒬, ⟨h𝒬_sub, h𝒬_disj, h𝒬_bi, h𝒬_sep⟩, -⟩ := sk_piece_decomposition hM Γ A hbr
    let H := augmentSKGraph hM Γ
    have hH_col := (isColorfulAugGraph_augmentSKGraph_iff hM A χ Γ).mpr hcol
    let 𝒞 := 𝒬.filter (fun Q ↦ (augOutsideVertices A Q).Nonempty)
    let D := (directEdges A).filter (({·} : AugEdge N → Finset (AugEdge N)) · ∈ 𝒬)
    have h𝒬_split : sing D ∪ 𝒞 = 𝒬 := by
      ext Q; simp only [sing, 𝒞, D, mem_union, mem_image, mem_filter]
      refine ⟨fun h ↦ h.elim (fun ⟨_, h, he⟩ ↦ he ▸ h.2) (·.1), fun hQ ↦ ?_⟩
      by_cases hne : (augOutsideVertices A Q).Nonempty; · exact Or.inr ⟨hQ, hne⟩
      · rw [not_nonempty_iff_eq_empty, augOutsideVertices_eq_empty_iff,
          augUsedVertices_inter_outsideSet_eq_empty_iff (h𝒬_sub hQ), isDirectEdgePiece_iff] at hne
        obtain ⟨e, he, rfl⟩ := hne; exact Or.inl ⟨e, ⟨(mem_directEdges_iff A).mpr he, hQ⟩, rfl⟩
    have hH_eq : D ∪ 𝒞.biUnion id = H := by rw [← hbi_sing D, ← union_biUnion, h𝒬_split, h𝒬_bi]
    have h𝒞_valid : 𝒞 ∈ validPieceCols A L χ := by
      rw [mem_validPieceCols_iff]; refine ⟨fun Q hQ ↦ ?_, fun Q₁ h1 Q₂ h2 hne ↦ ?_⟩
      · obtain ⟨hQ_in, hne⟩ := mem_filter.mp hQ
        have hQ_sub : Q ⊆ H := fun e he ↦ by
          dsimp [H]; rw [← h𝒬_bi]; exact mem_biUnion.mpr ⟨Q, hQ_in, he⟩
        have hQ_col := (isColorfulAugGraph_iff A χ Q).mpr
          (((isColorfulAugGraph_iff A χ H).mp hH_col).mono fun v hv ↦
            (mem_augOutsideVertices_iff A H v).mpr
              (augUsedVertices_mono hQ_sub ((mem_augOutsideVertices_iff A Q v).mp hv)))
        have hle_H : origEdgeCount Q ≤ origEdgeCount H := by
          rw [origEdgeCount_def, origEdgeCount_def]
          exact card_le_card (filter_subset_filter _ hQ_sub)
        have hkL := Nat.le_of_lt_succ k.isLt; dsimp [H] at hle_H
        rw [origEdgeCount_augmentSKGraph hM Γ, hcard] at hle_H
        exact (mem_colorfulNonDirectPieces_iff A L χ Q).mpr ⟨h𝒬_sub hQ_in, hQ_col, hne, by omega⟩
      · rw [mem_coe] at h1 h2; dsimp only [Function.onFun]; rw [disjoint_left]; intro c hc1 hc2
        rw [augColorSet_def] at hc1 hc2
        obtain ⟨v₁, hv₁, rfl⟩ := mem_image.mp hc1; obtain ⟨v₂, hv₂, hχeq⟩ := mem_image.mp hc2
        have hv_H {Q₀} {v} (hQ₀ : Q₀ ∈ 𝒬) (hv : v ∈ augOutsideVertices A Q₀) :
            v ∈ augOutsideVertices A H := (mem_augOutsideVertices_iff A H v).mpr (by
          dsimp [H]; rw [← h𝒬_bi]; exact augUsedVertices_mono
            (fun e he ↦ mem_biUnion.mpr ⟨Q₀, hQ₀, he⟩) ((mem_augOutsideVertices_iff A Q₀ v).mp hv))
        obtain rfl : v₁ = v₂ := ((isColorfulAugGraph_iff A χ H).mp hH_col)
          (hv_H (mem_filter.mp h1).1 hv₁) (hv_H (mem_filter.mp h2).1 hv₂) hχeq.symm
        exact succ_notMem_enlargedSet_of_outsideVertex v₁
          (h𝒬_sep Q₁ (mem_filter.mp h1).1 Q₂ (mem_filter.mp h2).1 hne
            (mem_inter.mpr ⟨(mem_augOutsideVertices_iff A Q₁ v₁).mp hv₁,
              (mem_augOutsideVertices_iff A Q₂ v₁).mp hv₂⟩))
    refine ⟨(𝒞, D), mem_filter.mpr
        ⟨mem_product.mpr ⟨h𝒞_valid, mem_powerset.mpr (filter_subset _ _)⟩, ?_⟩, ?_⟩
    · dsimp only; rw [hH_eq]
      exact ⟨by dsimp [H]; rw [origEdgeCount_augmentSKGraph, hcard],
        by dsimp [H]; rw [augColorSet_augmentSKGraph, himg],
        even_augDegree_augmentSKGraph hM Γ 0, fun a ha ↦
          ⟨even_augDegree_augmentSKGraph hM Γ (Fin.succ a),
            (mem_branchingVertices_iff_four_le_augDegree hM Γ a).mp (hbr ▸ ha)⟩⟩
    · dsimp only; rw [hH_eq]; exact restrictOrigEdges_augmentSKGraph hM Γ
  · rw [augPieceWeight_def, ← prod_augEdgeWeight_augmentSKGraph hM h ω,
      augmentSKGraph_restrictOrigEdges_of_even hM (heven_of_good p hp)]
end AcceptingSumAndMainIdentity
end Papers.arxiv_2610_37630
