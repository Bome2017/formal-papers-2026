module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02132.Lifting

import PaperLib.GroupTheory.FiniteAbelian.Olson
import Mathlib.Tactic.FinCases

/-!
# The Minimal Zero-Sum Atom $V$ over $(\mathbb{Z}/3\mathbb{Z})^5$ and Rank $\ge 5$ Non-Minimality

Formalizes the ten-term sequence $V$ over $(\mathbb{Z}/3\mathbb{Z})^5$, Lemma 3.3, and the $r
\ge 5$ non-minimality direction of Theorem 3.5 from Section 3 of Guoqing Wang, *The universal
zero-sum
invariant and weighted zero-sum for infinite abelian groups II* (`arXiv:2607.02132v1`), under
standard Lean axioms. All declarations live strictly inside `namespace Papers.arxiv_2607_02132`.

## Main declarations

* **Sequence $V$ over $(\mathbb{Z}/3\mathbb{Z})^5$ and Davenport constant of
  $(\mathbb{Z}/3\mathbb{Z})^r$**:
  `vBasis`, `vBasis_def`, `vBasis_apply`, `vAux`, `vAux_def`, `vAux_apply`, `vAux_eq_sub_pred`,
  `vTuple`, `vTuple_def`, `vSeq`, `vSeq_def`, `vSeq_eq_add`, `card_vSeq`, `mem_vSeq_iff`,
  `vTuple_injective`, `nodup_vSeq`, `davenportConstant_pi_zmod_three`,
  `card_vSeq_eq_davenportConstant_sub_one`.
* **Lemma 3.3**:
  `sum_vSeq`, `isMinimalZeroSum_vSeq`, `vSeq_mem_minimalZeroSumSequences`, `subseqSums_vSeq`,
  `exists_minimalZeroSum_cons_vSeq_ne`, `exists_vAtom_of_addEquiv`.
* **Rank $r \ge 5$ non-minimality for $(\mathbb{Z}/3\mathbb{Z})^r$**:
  `universalZeroSumInvariant_sdiff_vSeq_eq_davenportConstant`,
  `not_isMinimalDavenportSet_pi_zmod_three_of_five_le`,
  `not_isMinimalDavenportSet_of_addEquiv_pi_zmod_three_of_five_le`.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`, Section 3):
* Equations `\eqref{eq:ai}` and `\eqref{eq:V}` — `vBasis`, `vAux`, `vAux_eq_sub_pred`, `vTuple`,
  `vSeq`, `vSeq_eq_add`, `card_vSeq`, `card_vSeq_eq_davenportConstant_sub_one`.
* Lemma 3.1 (`\label{Lemma Davenport precise value}`, $p = 3$ elementary case) —
  `davenportConstant_pi_zmod_three`.
* Lemma 3.3 — `isMinimalZeroSum_vSeq`, `vSeq_mem_minimalZeroSumSequences`,
  `subseqSums_vSeq`, `exists_minimalZeroSum_cons_vSeq_ne`, `exists_vAtom_of_addEquiv`.
* Theorem 3.5 (`\label{theorem in group exp(G)geq 6}`, $r \ge 5$ direction) —
  `not_isMinimalDavenportSet_pi_zmod_three_of_five_le`,
  `not_isMinimalDavenportSet_of_addEquiv_pi_zmod_three_of_five_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup

/-! ### 1. Sequence $V$ over $(\mathbb{Z}/3\mathbb{Z})^5$ and Davenport constant -/

section VDefinition

/-- Standard basis vector $e_i$ of $(\mathbb{Z}/3\mathbb{Z})^5 = \mathrm{Fin}\,5 \to
\mathrm{ZMod}\,3$. -/
def vBasis (i : Fin 5) : Fin 5 → ZMod 3 :=
  Pi.single i 1

theorem vBasis_def (i : Fin 5) : vBasis i = Pi.single i 1 := by rfl

@[simp]
theorem vBasis_apply (i j : Fin 5) : vBasis i j = if j = i then 1 else 0 := by
  rw [vBasis_def, Pi.single_apply]

/-- Auxiliary vector $a_i = e_i - e_{i-1} - e_{i-2}$ in $(\mathbb{Z}/3\mathbb{Z})^5$, written with
cyclic shifts $i + 4 \equiv i - 1$ and $i + 3 \equiv i - 2 \pmod{5}$. -/
def vAux (i : Fin 5) : Fin 5 → ZMod 3 :=
  vBasis i - vBasis (i + 4) - vBasis (i + 3)

theorem vAux_def (i : Fin 5) : vAux i = vBasis i - vBasis (i + 4) - vBasis (i + 3) := by rfl

@[simp]
theorem vAux_apply (i j : Fin 5) :
    vAux i j =
      (if j = i then 1 else 0) - (if j = i + 4 then 1 else 0) - (if j = i + 3 then 1 else 0) := by
  simp [vAux_def]

private lemma fin5_sub_one_eq_add_four : ∀ i : Fin 5, i - 1 = i + 4 := by decide

private lemma fin5_sub_two_eq_add_three : ∀ i : Fin 5, i - 2 = i + 3 := by decide

/-- Equivalence between the additive shift form `i + 4`, `i + 3` and the subtraction form
$a_i = e_i - e_{i-1} - e_{i-2}$ modulo $5$. -/
theorem vAux_eq_sub_pred (i : Fin 5) :
    vAux i = vBasis i - vBasis (i - 1) - vBasis (i - 2) := by
  rw [vAux_def, fin5_sub_one_eq_add_four, fin5_sub_two_eq_add_three]

/-- Ordered $10$-tuple listing $(a_0, \dots, a_4, e_0, \dots, e_4)$ in
$(\mathbb{Z}/3\mathbb{Z})^5$. -/
def vTuple : Fin 10 → (Fin 5 → ZMod 3) :=
  Sum.elim vAux vBasis ∘ (finSumFinEquiv (m := 5) (n := 5)).symm

theorem vTuple_def :
    vTuple = Sum.elim vAux vBasis ∘ (finSumFinEquiv (m := 5) (n := 5)).symm := by rfl

/-- The unordered $10$-element sequence $V = (\prod_{i=0}^4 a_i) \cdot (\prod_{i=0}^4 e_i)$ over
$(\mathbb{Z}/3\mathbb{Z})^5$. -/
def vSeq : Multiset (Fin 5 → ZMod 3) :=
  ofFn vTuple

theorem vSeq_def : vSeq = ofFn vTuple := by rfl

/-- Decomposition of $V$ into the concatenation of $(a_0, \dots, a_4)$ and $(e_0, \dots, e_4)$. -/
theorem vSeq_eq_add : vSeq = ofFn vAux + ofFn vBasis := by
  rw [vSeq_def, vTuple_def]
  exact ofFn_sum_elim_finSumFinEquiv vAux vBasis

@[simp]
theorem card_vSeq : vSeq.card = 10 := by
  rw [vSeq_def, card_ofFn]

/-- Membership in `vSeq` characterizes its ten terms $a_0, \dots, a_4, e_0, \dots, e_4$. -/
theorem mem_vSeq_iff {x : Fin 5 → ZMod 3} :
    x ∈ vSeq ↔ (∃ i : Fin 5, vAux i = x) ∨ (∃ i : Fin 5, vBasis i = x) := by
  rw [vSeq_eq_add, Multiset.mem_add, mem_ofFn, mem_ofFn]

/-- All ten entries of `vTuple` are pairwise distinct in $(\mathbb{Z}/3\mathbb{Z})^5$. -/
theorem vTuple_injective : Function.Injective vTuple := by
  have hdec : ∀ i j : Fin 10, i ≠ j → ∃ k : Fin 5, vTuple i k ≠ vTuple j k := by
    decide
  intro i j hij
  by_contra hne
  obtain ⟨k, hk⟩ := hdec i j hne
  exact hk (congrFun hij k)

/-- The sequence $V$ has no repeated terms. -/
theorem nodup_vSeq : vSeq.Nodup := by
  rw [vSeq_def, ofFn_eq_univ_val_map]
  exact Finset.univ.nodup.map vTuple_injective

/-- Exact Davenport constant $\mathrm{D}((\mathbb{Z}/3\mathbb{Z})^r) = 2r + 1$ for every rank
$r \in \mathbb{N}$, obtained from Olson's $p$-group formula. -/
theorem davenportConstant_pi_zmod_three (r : ℕ) :
    davenportConstant (Fin r → ZMod 3) = 2 * r + 1 := by
  have h := davenportConstant_pi_zmod_prime_pow Nat.prime_three (fun _ : Fin r ↦ 1)
  change davenportConstant (Fin r → ZMod 3) = 1 + ∑ _ : Fin r, 2 at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

/-- The sequence $V$ has length $|V| = 10 = \mathrm{D}((\mathbb{Z}/3\mathbb{Z})^5) - 1$. -/
theorem card_vSeq_eq_davenportConstant_sub_one :
    vSeq.card = davenportConstant (Fin 5 → ZMod 3) - 1 := by
  rw [card_vSeq, davenportConstant_pi_zmod_three]

end VDefinition

/-! ### 2. Lemma 3.3 (`Lemma:Vatom`): atomicity, full subsequence sums, and non-isolatability -/

section LemmaVAtom

/-- The sequence $V$ sums to $0$ in $(\mathbb{Z}/3\mathbb{Z})^5$. -/
theorem sum_vSeq : vSeq.sum = 0 := by
  rw [vSeq_eq_add, Multiset.sum_add, sum_ofFn, sum_ofFn]
  have h4 : ∑ i : Fin 5, vBasis (i + 4) = ∑ i : Fin 5, vBasis i :=
    Equiv.sum_comp (Equiv.addRight (4 : Fin 5)) vBasis
  have h3 : ∑ i : Fin 5, vBasis (i + 3) = ∑ i : Fin 5, vBasis i :=
    Equiv.sum_comp (Equiv.addRight (3 : Fin 5)) vBasis
  have haux : ∑ i : Fin 5, vAux i =
      ∑ i : Fin 5, vBasis i - ∑ i : Fin 5, vBasis (i + 4) - ∑ i : Fin 5, vBasis (i + 3) := by
    simp only [vAux_def, Finset.sum_sub_distrib]
  rw [haux, h4, h3]
  abel

private lemma fin5_eq_add_iff_eq_sub : ∀ i j d : Fin 5, (i = j + d) ↔ (j = i - d) := by decide

private lemma sum_vBasis_shift_apply (S : Finset (Fin 5)) (d i : Fin 5) :
    (∑ j ∈ S, vBasis (j + d)) i = if i - d ∈ S then 1 else 0 := by
  rw [Finset.sum_apply]
  simp only [vBasis_apply, fin5_eq_add_iff_eq_sub]
  by_cases h : i - d ∈ S
  · rw [Finset.sum_eq_single (i - d)]
    · simp [h]
    · intro j _ hj; simp [hj]
    · intro hn; exact absurd h hn
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j hj
      have hne : j ≠ i - d := fun heq ↦ h (heq ▸ hj)
      simp [hne]

private lemma sum_vBasis_apply (B : Finset (Fin 5)) (i : Fin 5) :
    (∑ j ∈ B, vBasis j) i = if i ∈ B then 1 else 0 := by
  simpa only [add_zero, sub_zero] using sum_vBasis_shift_apply B 0 i

private lemma sum_vAux_apply (A : Finset (Fin 5)) (i : Fin 5) :
    (∑ j ∈ A, vAux j) i =
      (if i ∈ A then 1 else 0) - (if i + 1 ∈ A then 1 else 0) -
        (if i + 2 ∈ A then 1 else 0) := by
  have h4 : i - 4 = i + 1 := by fin_cases i <;> decide
  have h3 : i - 3 = i + 2 := by fin_cases i <;> decide
  simp only [vAux_def, Finset.sum_sub_distrib, Pi.sub_apply, sum_vBasis_apply,
    sum_vBasis_shift_apply, h4, h3]

/-- Odd-cycle alternation step from the proof of Lemma 3.3(i): if the cyclic binary indicator of
$A \subseteq \mathrm{Fin}\,5$ avoids both `011` and `100` in the sense that
$-\gamma_i + \gamma_{i+1} + \gamma_{i+2} \neq 2 \pmod 3$ for every $i$, then $A$ must be constant
($\varnothing$ or $\mathrm{Finset.univ}$). -/
private lemma finset_eq_empty_or_univ_of_no_forbidden_triples (A : Finset (Fin 5))
    (hforb : ∀ i : Fin 5,
      -((if i ∈ A then (1 : ZMod 3) else 0)) +
        (if i + 1 ∈ A then 1 else 0) + (if i + 2 ∈ A then 1 else 0) ≠ 2) :
    A = ∅ ∨ A = Finset.univ := by
  let b : Fin 5 → Bool := fun i ↦ decide (i ∈ A)
  have hstep : ∀ i : Fin 5, b (i + 1) = !b i → b (i + 2) = !b (i + 1) := by
    intro i hbi
    have hf := hforb i
    by_cases hi : i ∈ A
    · have hb0 : b i = true := decide_eq_true hi
      have hb1 : b (i + 1) = false := by simpa [hb0] using hbi
      have hi1 : i + 1 ∉ A := of_decide_eq_false hb1
      have hi2 : i + 2 ∈ A := by
        by_contra hni2
        refine hf ?_
        simp only [hi, hi1, hni2, ↓reduceIte]
        decide
      simp [b, hb1, hi2]
    · have hb0 : b i = false := decide_eq_false hi
      have hb1 : b (i + 1) = true := by simpa [hb0] using hbi
      have hi1 : i + 1 ∈ A := of_decide_eq_true hb1
      have hi2 : i + 2 ∉ A := by
        intro hi2
        refine hf ?_
        simp only [hi, hi1, hi2, ↓reduceIte]
        decide
      simp [b, hb1, hi2]
  have hconst : ∀ i : Fin 5, b (i + 1) = b i := by
    intro i
    by_contra hne
    have h1 : b (i + 1) = !b i := by
      cases hbi : b i <;> cases hbi1 : b (i + 1) <;> simp_all
    have h2 : b (i + 2) = !b (i + 1) := hstep i h1
    have h3 : b (i + 3) = !b (i + 2) := by
      have ha1 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      have ha2 : i + 1 + 2 = i + 3 := by fin_cases i <;> decide
      simpa [ha1, ha2] using hstep (i + 1) (ha1.symm ▸ h2)
    have h4 : b (i + 4) = !b (i + 3) := by
      have ha1 : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
      have ha2 : i + 2 + 2 = i + 4 := by fin_cases i <;> decide
      simpa [ha1, ha2] using hstep (i + 2) (ha1.symm ▸ h3)
    have h5 : b i = !b (i + 4) := by
      have ha1 : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      have ha2 : i + 3 + 2 = i := by fin_cases i <;> decide
      simpa [ha1, ha2] using hstep (i + 3) (ha1.symm ▸ h4)
    rw [h4, h3, h2, h1] at h5
    cases b i <;> simp at h5
  have hall : ∀ i : Fin 5, b i = b 0 := by
    have h10 : b 1 = b 0 := hconst 0
    have h20 : b 2 = b 0 := (hconst 1).trans h10
    have h30 : b 3 = b 0 := (hconst 2).trans h20
    have h40 : b 4 = b 0 := (hconst 3).trans h30
    intro i; fin_cases i
    · rfl
    · exact h10
    · exact h20
    · exact h30
    · exact h40
  by_cases h0 : (0 : Fin 5) ∈ A
  · right; ext i; simp only [Finset.mem_univ, iff_true]
    exact of_decide_eq_true ((hall i).trans (decide_eq_true h0))
  · left; ext i; simp only [Finset.notMem_empty, iff_false]
    exact of_decide_eq_false ((hall i).trans (decide_eq_false h0))

/-- **Lemma 3.3(i)**: the sequence $V$ is a minimal zero-sum sequence over
$(\mathbb{Z}/3\mathbb{Z})^5$. -/
theorem isMinimalZeroSum_vSeq : IsMinimalZeroSum vSeq := by
  refine isMinimalZeroSum_iff.mpr ⟨?_, sum_vSeq, fun U hU hUne hUsum ↦ ?_⟩
  · intro h0; have hc := congrArg Multiset.card h0; rw [card_vSeq, Multiset.card_zero] at hc; omega
  · rw [vSeq_eq_add] at hU
    obtain ⟨U₁, hU₁, U₂, hU₂, rfl⟩ := exists_add_of_le_add hU
    obtain ⟨A, rfl⟩ := le_ofFn_iff.mp hU₁
    obtain ⟨B, rfl⟩ := le_ofFn_iff.mp hU₂
    have hcoord : ∀ i : Fin 5,
        (if i ∈ B then (1 : ZMod 3) else 0) =
          -(if i ∈ A then 1 else 0) + (if i + 1 ∈ A then 1 else 0) +
            (if i + 2 ∈ A then 1 else 0) := by
      intro i
      have hsum' : (∑ j ∈ A, vAux j) + (∑ j ∈ B, vBasis j) = 0 := by
        simpa [Multiset.sum_add] using hUsum
      have hi := congrFun hsum' i
      rw [Pi.add_apply, sum_vAux_apply, sum_vBasis_apply] at hi
      rw [eq_neg_of_add_eq_zero_right hi]; abel
    have hforb : ∀ i : Fin 5,
        -((if i ∈ A then (1 : ZMod 3) else 0)) +
          (if i + 1 ∈ A then 1 else 0) + (if i + 2 ∈ A then 1 else 0) ≠ 2 := by
      intro i h2
      have hb := (hcoord i).trans h2
      by_cases hiB : i ∈ B <;> simp only [hiB, ↓reduceIte] at hb <;> exact absurd hb (by decide)
    rcases finset_eq_empty_or_univ_of_no_forbidden_triples A hforb with rfl | rfl
    · have hB : B = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]
        intro hiB; have hb := hcoord i; simp [hiB] at hb
      subst hB; simp at hUne
    · have hB : B = Finset.univ := by
        ext i; simp only [Finset.mem_univ, iff_true]
        by_contra hniB; have hb := hcoord i; simp [hniB] at hb
      subst hB
      rw [vSeq_eq_add, ofFn_eq_univ_val_map, ofFn_eq_univ_val_map]

/-- Membership form of Lemma 3.3(i): $V \in \mathcal{A}((\mathbb{Z}/3\mathbb{Z})^5)$. -/
theorem vSeq_mem_minimalZeroSumSequences :
    vSeq ∈ minimalZeroSumSequences (Fin 5 → ZMod 3) :=
  mem_minimalZeroSumSequences.mpr isMinimalZeroSum_vSeq

/-- Cyclic-equivariant bit selector choosing $A \subseteq \mathrm{Fin}\,5$ for a target vector
$y \in (\mathbb{Z}/3\mathbb{Z})^5$ so that $y - \sum_{j \in A} a_j \in \{0, 1\}^5$. -/
private def chooseAuxBit (a b c d e : ZMod 3) : Bool :=
  if a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 ∧ d ≠ 2 ∧ e ≠ 2 then false
  else if a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ d ≠ 1 ∧ e ≠ 1 then true
  else match a.val, b.val, c.val, d.val, e.val with
    | 0, 0, 1, 2, 0 | 0, 1, 1, 2, 2 | 0, 2, 0, 0, 1 | 1, 0, 0, 0, 2
    | 1, 0, 0, 1, 2 | 1, 0, 0, 2, 0 | 1, 0, 0, 2, 2 | 1, 0, 1, 0, 2
    | 1, 0, 1, 2, 0 | 1, 0, 1, 2, 1 | 1, 0, 1, 2, 2 | 1, 0, 2, 1, 2
    | 1, 1, 0, 0, 2 | 1, 1, 0, 1, 2 | 1, 1, 0, 2, 0 | 1, 1, 0, 2, 2
    | 1, 1, 1, 0, 2 | 1, 1, 1, 2, 0 | 1, 1, 1, 2, 1 | 1, 1, 1, 2, 2
    | 1, 1, 2, 1, 1 | 1, 1, 2, 2, 0 | 1, 2, 0, 0, 0 | 1, 2, 0, 0, 1
    | 1, 2, 0, 0, 2 | 1, 2, 0, 1, 2 | 1, 2, 0, 2, 2 | 1, 2, 1, 0, 0
    | 1, 2, 1, 0, 1 | 1, 2, 1, 0, 2 | 1, 2, 1, 2, 0 | 1, 2, 1, 2, 1
    | 1, 2, 1, 2, 2 | 1, 2, 2, 0, 0 | 1, 2, 2, 0, 2 | 1, 2, 2, 1, 2
    | 1, 2, 2, 2, 2 | 2, 0, 0, 1, 0 | 2, 0, 0, 1, 1 | 2, 0, 0, 1, 2
    | 2, 0, 0, 2, 1 | 2, 0, 1, 0, 2 | 2, 0, 1, 2, 0 | 2, 0, 1, 2, 2
    | 2, 0, 2, 1, 2 | 2, 0, 2, 2, 1 | 2, 1, 0, 1, 1 | 2, 1, 0, 2, 0
    | 2, 1, 0, 2, 2 | 2, 1, 1, 0, 1 | 2, 1, 1, 2, 0 | 2, 1, 1, 2, 2
    | 2, 1, 2, 1, 1 | 2, 2, 2, 1, 2 => true
    | _, _, _, _, _ => false

private lemma chooseAuxBit_spec :
    ∀ a b c d e : ZMod 3,
      a - ((if chooseAuxBit a b c d e = true then (1 : ZMod 3) else 0) -
        (if chooseAuxBit b c d e a = true then 1 else 0) -
        (if chooseAuxBit c d e a b = true then 1 else 0)) ≠ 2 := by
  intro a b; fin_cases a <;> fin_cases b <;> decide

private def chooseAuxSet (y : Fin 5 → ZMod 3) : Finset (Fin 5) :=
  Finset.univ.filter fun i ↦
    chooseAuxBit (y i) (y (i + 1)) (y (i + 2)) (y (i + 3)) (y (i + 4))

private lemma zmod3_ite_eq_self_of_ne_two :
    ∀ z : ZMod 3, z ≠ 2 → (if z = 1 then (1 : ZMod 3) else 0) = z := by decide

private lemma chooseAuxSet_sub_ne_two (y : Fin 5 → ZMod 3) (i : Fin 5) :
    y i - (∑ j ∈ chooseAuxSet y, vAux j) i ≠ 2 := by
  rw [sum_vAux_apply]
  have s1 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
  have s2 : i + 1 + 2 = i + 3 := by fin_cases i <;> decide
  have s3 : i + 1 + 3 = i + 4 := by fin_cases i <;> decide
  have s4 : i + 1 + 4 = i := by fin_cases i <;> decide
  have t3 : i + 2 + 3 = i := by fin_cases i <;> decide
  have t4 : i + 2 + 4 = i + 1 := by fin_cases i <;> decide
  have t1 : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
  have t2 : i + 2 + 2 = i + 4 := by fin_cases i <;> decide
  simp only [chooseAuxSet, Finset.mem_filter, Finset.mem_univ, true_and, s1, s2, s3, s4,
    t1, t2, t3, t4]
  exact chooseAuxBit_spec (y i) (y (i + 1)) (y (i + 2)) (y (i + 3)) (y (i + 4))

/-- **Lemma 3.3(ii)**: the nonempty subsequence sums of $V$ cover the entire group
$(\mathbb{Z}/3\mathbb{Z})^5$, i.e., $\Sigma(V) = (\mathbb{Z}/3\mathbb{Z})^5$. -/
theorem subseqSums_vSeq : subseqSums vSeq = Set.univ := by
  ext y
  simp only [mem_subseqSums, Set.mem_univ, iff_true]
  by_cases hy0 : y = 0
  · subst hy0
    exact ⟨vSeq, le_rfl, isMinimalZeroSum_vSeq.ne_zero, sum_vSeq⟩
  · let A : Finset (Fin 5) := chooseAuxSet y
    let B : Finset (Fin 5) := Finset.univ.filter fun i ↦ y i - (∑ j ∈ A, vAux j) i = 1
    let U : Multiset (Fin 5 → ZMod 3) := A.val.map vAux + B.val.map vBasis
    have hUle : U ≤ vSeq := by
      rw [vSeq_eq_add]
      exact add_le_add (le_ofFn_iff.mpr ⟨A, rfl⟩) (le_ofFn_iff.mpr ⟨B, rfl⟩)
    have hUsum : U.sum = y := by
      ext i
      have hsum_eq : U.sum = (∑ j ∈ A, vAux j) + (∑ j ∈ B, vBasis j) := by
        simp [U, Multiset.sum_add]
      rw [hsum_eq, Pi.add_apply, sum_vBasis_apply]
      have hBmem : (i ∈ B) ↔ y i - (∑ j ∈ A, vAux j) i = 1 := by simp [B]
      simp only [hBmem]
      have hd : (if y i - (∑ j ∈ A, vAux j) i = 1 then (1 : ZMod 3) else 0) =
          y i - (∑ j ∈ A, vAux j) i :=
        zmod3_ite_eq_self_of_ne_two _ (chooseAuxSet_sub_ne_two y i)
      rw [hd, add_sub_cancel]
    have hUne : U ≠ 0 := fun h0 ↦ hy0 (by rw [← hUsum, h0, Multiset.sum_zero])
    exact ⟨U, hUle, hUne, hUsum⟩

/-- Five-term atom $e_i^2 a_i e_{i-1} e_{i-2}$ witnessing Lemma 3.3(iii) for $x = e_i$. -/
private def vBasisWitness (i : Fin 5) : Fin 5 → (Fin 5 → ZMod 3) :=
  ![vBasis i, vBasis i, vAux i, vBasis (i + 4), vBasis (i + 3)]

private lemma isMinimalZeroSum_vBasisWitness (i : Fin 5) :
    IsMinimalZeroSum (ofFn (vBasisWitness i)) := by
  refine isMinimalZeroSum_ofFn_of_forall_finset (by decide) (vBasisWitness i) ?_ ?_
  · fin_cases i <;> decide
  · fin_cases i <;> decide

private lemma ofFn_vBasisWitness_le (i : Fin 5) :
    ofFn (vBasisWitness i) ≤ vBasis i ::ₘ vSeq := by
  rw [ofFn_succ]
  refine Multiset.cons_le_cons (vBasis i) ?_
  rw [vSeq_def]
  let idx : Fin 4 → Fin 5 ⊕ Fin 5 :=
    ![Sum.inr i, Sum.inl i, Sum.inr (i + 4), Sum.inr (i + 3)]
  have hidx_inj : Function.Injective idx := by
    fin_cases i <;> decide
  let emb : Fin 4 ↪ Fin 10 :=
    ⟨finSumFinEquiv ∘ idx, finSumFinEquiv.injective.comp hidx_inj⟩
  refine ofFn_le_ofFn_of_embedding emb fun k ↦ ?_
  fin_cases k <;> simp [emb, idx, vTuple_def, vBasisWitness]

/-- Six-term atom $a_i^2 a_{i-1} e_i e_{i-1} e_{i+2}$ witnessing Lemma 3.3(iii) for $x = a_i$. -/
private def vAuxWitness (i : Fin 5) : Fin 6 → (Fin 5 → ZMod 3) :=
  ![vAux i, vAux i, vAux (i + 4), vBasis i, vBasis (i + 4), vBasis (i + 2)]

private lemma isMinimalZeroSum_vAuxWitness (i : Fin 5) :
    IsMinimalZeroSum (ofFn (vAuxWitness i)) := by
  refine isMinimalZeroSum_ofFn_of_forall_finset (by decide) (vAuxWitness i) ?_ ?_
  · fin_cases i <;> decide
  · fin_cases i <;> decide

private lemma ofFn_vAuxWitness_le (i : Fin 5) :
    ofFn (vAuxWitness i) ≤ vAux i ::ₘ vSeq := by
  rw [ofFn_succ]
  refine Multiset.cons_le_cons (vAux i) ?_
  rw [vSeq_def]
  let idx : Fin 5 → Fin 5 ⊕ Fin 5 :=
    ![Sum.inl i, Sum.inl (i + 4), Sum.inr i, Sum.inr (i + 4), Sum.inr (i + 2)]
  have hidx_inj : Function.Injective idx := by
    fin_cases i <;> decide
  let emb : Fin 5 ↪ Fin 10 :=
    ⟨finSumFinEquiv ∘ idx, finSumFinEquiv.injective.comp hidx_inj⟩
  refine ofFn_le_ofFn_of_embedding emb fun k ↦ ?_
  fin_cases k <;> simp [emb, idx, vTuple_def, vAuxWitness]

/-- **Lemma 3.3(iii)**: for every $x \in (\mathbb{Z}/3\mathbb{Z})^5$, the sequence $x \cdot V$
contains a minimal zero-sum subsequence distinct from $V$. -/
theorem exists_minimalZeroSum_cons_vSeq_ne (x : Fin 5 → ZMod 3) :
    ∃ U ≤ x ::ₘ vSeq, IsMinimalZeroSum U ∧ U ≠ vSeq := by
  by_cases hx : x ∈ vSeq
  · rcases mem_vSeq_iff.mp hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨ofFn (vAuxWitness i), ofFn_vAuxWitness_le i, isMinimalZeroSum_vAuxWitness i, ?_⟩
      intro heq
      have hc := congrArg Multiset.card heq
      rw [card_ofFn, card_vSeq] at hc
      omega
    · refine ⟨ofFn (vBasisWitness i), ofFn_vBasisWitness_le i,
        isMinimalZeroSum_vBasisWitness i, ?_⟩
      intro heq
      have hc := congrArg Multiset.card heq
      rw [card_ofFn, card_vSeq] at hc
      omega
  · exact exists_minimalZeroSum_cons_ne_of_notMem
      vSeq_mem_minimalZeroSumSequences subseqSums_vSeq hx

/-- **Lemma 3.3 (`\label{Lemma:Vatom}`, isomorphism-invariant form)**: for every finite additive
abelian group $H \simeq_+ (\mathbb{Z}/3\mathbb{Z})^5$, there exists $V \in \mathcal{A}(H)$ of
length $|V| = 10 = \mathrm{D}(H) - 1$ with $\Sigma(V) = H$ such that for every $x \in H$,
$x \cdot V$ contains a minimal zero-sum subsequence distinct from $V$. -/
theorem exists_vAtom_of_addEquiv {H : Type*} [AddCommGroup H] [Finite H]
    (e : H ≃+ (Fin 5 → ZMod 3)) :
    ∃ V : Multiset H,
      V.card = 10 ∧
      V.card = davenportConstant H - 1 ∧
      V ∈ minimalZeroSumSequences H ∧
      subseqSums V = Set.univ ∧
      ∀ x : H, ∃ U ≤ x ::ₘ V, IsMinimalZeroSum U ∧ U ≠ V := by
  refine ⟨vSeq.map e.symm, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [Multiset.card_map, davenportConstant_congr e, card_vSeq_eq_davenportConstant_sub_one]
  · rw [mem_minimalZeroSumSequences, isMinimalZeroSum_map_addEquiv_iff]
    exact isMinimalZeroSum_vSeq
  · change subseqSums (vSeq.map e.symm.toAddMonoidHom) = Set.univ
    rw [subseqSums_map, subseqSums_vSeq, Set.image_univ]
    exact e.symm.surjective.range_eq
  · intro x
    obtain ⟨U₀, hU₀le, hU₀min, hU₀ne⟩ := exists_minimalZeroSum_cons_vSeq_ne (e x)
    refine ⟨U₀.map e.symm, ?_, (isMinimalZeroSum_map_addEquiv_iff e.symm).mpr hU₀min,
      fun heq ↦ hU₀ne (Multiset.map_injective e.symm.injective heq)⟩
    have hmap := Multiset.map_le_map (f := e.symm) hU₀le
    simpa using hmap

end LemmaVAtom

/-! ### 3. Rank $r \ge 5$ non-minimality for $(\mathbb{Z}/3\mathbb{Z})^r$ -/

section RankAtLeastFive

/-- Zero-padding additive group embedding $(\mathbb{Z}/3\mathbb{Z})^5 \hookrightarrow
(\mathbb{Z}/3\mathbb{Z})^r$ for $r \ge 5$. -/
private def embedFinFive {r : ℕ} (_ : 5 ≤ r) : (Fin 5 → ZMod 3) →+ (Fin r → ZMod 3) where
  toFun y j := if hj : j.val < 5 then y ⟨j.val, hj⟩ else 0
  map_zero' := by ext j; by_cases hj : j.val < 5 <;> simp [hj]
  map_add' y₁ y₂ := by ext j; by_cases hj : j.val < 5 <;> simp [hj]

private lemma embedFinFive_injective {r : ℕ} (hr : 5 ≤ r) :
    Function.Injective (embedFinFive hr) := by
  intro y₁ y₂ h
  ext i
  have hj := congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
  simpa [embedFinFive, i.isLt] using hj

/-- Lifting $V$ along $(\mathbb{Z}/3\mathbb{Z})^5 \hookrightarrow (\mathbb{Z}/3\mathbb{Z})^r$ via
Lemma 3.4 preserves the Davenport threshold upon removing $V$ from
$\mathcal{A}((\mathbb{Z}/3\mathbb{Z})^r)$. -/
theorem universalZeroSumInvariant_sdiff_vSeq_eq_davenportConstant {r : ℕ} (hr : 5 ≤ r) :
    ∃ W ∈ minimalZeroSumSequences (Fin r → ZMod 3),
      universalZeroSumInvariant (Fin r → ZMod 3)
        (minimalZeroSumSequences (Fin r → ZMod 3) \ {W}) =
        (davenportConstant (Fin r → ZMod 3) : ℕ∞) := by
  refine ⟨vSeq.map (embedFinFive hr), ?_, ?_⟩
  · rw [mem_minimalZeroSumSequences]
    exact (isMinimalZeroSum_map_injective_iff (embedFinFive hr) (embedFinFive_injective hr)).mpr
      isMinimalZeroSum_vSeq
  · exact universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one_injective
      (embedFinFive hr) (embedFinFive_injective hr) vSeq_mem_minimalZeroSumSequences
      card_vSeq_eq_davenportConstant_sub_one subseqSums_vSeq exists_minimalZeroSum_cons_vSeq_ne

/-- **Theorem 3.5 ($r \ge 5$ direction)**: for every integer $r \ge 5$, the set
$\mathcal{A}((\mathbb{Z}/3\mathbb{Z})^r)$ is not a minimal set with respect to the Davenport
constant $\mathrm{D}((\mathbb{Z}/3\mathbb{Z})^r)$. -/
theorem not_isMinimalDavenportSet_pi_zmod_three_of_five_le :
    ∀ r : ℕ, 5 ≤ r →
      ¬ IsMinimalDavenportSet (Fin r → ZMod 3) (minimalZeroSumSequences (Fin r → ZMod 3)) := by
  intro r hr hmin
  obtain ⟨W, hW, hinv⟩ := universalZeroSumInvariant_sdiff_vSeq_eq_davenportConstant hr
  exact (isMinimalDavenportSet_minimalZeroSumSequences_iff_forall_diff_singleton
    (Fin r → ZMod 3)).mp hmin W hW hinv

/-- Isomorphism-invariant form of the $r \ge 5$ direction of Theorem 3.5: if
$G \simeq_+ (\mathbb{Z}/3\mathbb{Z})^r$ with $r \ge 5$, then $\mathcal{A}(G)$ is not a minimal set
with respect to $\mathrm{D}(G)$. -/
theorem not_isMinimalDavenportSet_of_addEquiv_pi_zmod_three_of_five_le
    {G : Type*} [AddCommGroup G] [Finite G] {r : ℕ} (hr : 5 ≤ r)
    (e : G ≃+ (Fin r → ZMod 3)) :
    ¬ IsMinimalDavenportSet G (minimalZeroSumSequences G) := by
  rw [isMinimalDavenportSet_minimalZeroSumSequences_iff_of_addEquiv e]
  exact not_isMinimalDavenportSet_pi_zmod_three_of_five_le r hr

end RankAtLeastFive

end Papers.arxiv_2607_02132
