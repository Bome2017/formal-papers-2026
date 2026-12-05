module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh, "Probabilistic GC-Constraints for
Composite DNA", arXiv:2610.09998 (v1), https://arxiv.org/abs/2610.09998. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2610_09998.DeterministicReduction
public import Papers.arxiv_2610_09998.Types

/-!
# Type-Class Cardinality, Allowed Type Sets, and Constrained Code Capacity

This module formalizes Section III.A (Definition 10, Proposition 11, and Definition 12) and the
proof of Proposition 11 in Appendix A of H. Bodur, F. Walter, and A. Wachter-Zeh,
*"Probabilistic GC-Constraints for Composite DNA"* (`arXiv:2610.09998v1`):

1. **Type-class cardinality** (Proposition 11, Eq. (6)): exact multinomial-product formulas
   `card_typeClass_eq_multinomial_mul_prod`, `card_typeClass`, `cast_card_typeClass`, and
   nonemptiness `typeClass_nonempty`.
2. **Allowed type set and valid global-GC sequences** (Definition 10, Eq. (5)):
   `allowedTypeSet`, `validGlobalGCSeqs`, disjoint union decomposition
   `validGlobalGCSeqs_eq_biUnion_typeClass`, summed cardinality `card_validGlobalGCSeqs`, and
   deterministic characterization `mem_allowedTypeSet_zero_iff`.
3. **Constrained code capacity** (Definition 12, Eq. (7)): `HasConstrainedCapacity`,
   `constrainedCapacity`, and `globalGCCapacity`.

## Source correspondence

* Section III.A & Appendix A:
  * Definition 10 & Eq. (5): `allowedTypeSet`, `validGlobalGCSeqs`,
    `mem_validGlobalGCSeqs_iff_seqType_mem_allowedTypeSet`,
    `validGlobalGCSeqs_eq_biUnion_typeClass`, `mem_allowedTypeSet_zero_iff`.
  * Proposition 11 & Eq. (6):
    `card_typeClass_eq_multinomial_mul_prod`, `card_typeClass`, `cast_card_typeClass`,
    `card_validGlobalGCSeqs`, `cast_card_validGlobalGCSeqs`.
  * Definition 12 & Eq. (7): `HasConstrainedCapacity`,
    `constrainedCapacity`, `globalGCCapacity`.

## Formalization Notes

None for the results in this module. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2610_09998

open Filter
open scoped Nat Topology

/-! ### 1. Type-Class Cardinality (Proposition 11) -/

private lemma seqType_succ {k n : ℕ} (S : Fin (n + 1) → CompositeSymbol k) (i : Fin (k + 1)) :
    seqType S i =
      seqType (S ∘ Fin.castSucc) i + if (S (Fin.last n)).binIndex = i then 1 else 0 := by
  simp only [seqType_def, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]; rfl

private def splitLastEmb (k n : ℕ) :
    (Fin (n + 1) → CompositeSymbol k) ↪ (Fin n → CompositeSymbol k) × CompositeSymbol k where
  toFun S := (S ∘ Fin.castSucc, S (Fin.last n))
  inj' S₁ S₂ h := by
    have h₁ : S₁ ∘ Fin.castSucc = S₂ ∘ Fin.castSucc := congrArg Prod.fst h
    have h₂ : S₁ (Fin.last n) = S₂ (Fin.last n) := congrArg Prod.snd h
    funext j
    exact Fin.lastCases h₂ (fun i ↦ congrFun h₁ i) j

private lemma seqType_lastCases_eq_iff {k n : ℕ} (S' : Fin n → CompositeSymbol k)
    (a : CompositeSymbol k) (t : Fin (k + 1) → ℕ) :
    seqType (Fin.lastCases a S') = t ↔
      0 < t a.binIndex ∧ seqType S' = Function.update t a.binIndex (t a.binIndex - 1) := by
  have hinit : Fin.lastCases a S' ∘ Fin.castSucc = S' := by funext j; simp
  constructor
  · intro h
    have ha : seqType (Fin.lastCases a S') a.binIndex = t a.binIndex := congrFun h a.binIndex
    simp only [seqType_succ, hinit, Fin.lastCases_last, ↓reduceIte] at ha
    refine ⟨by omega, ?_⟩
    funext i
    have hi : seqType (Fin.lastCases a S') i = t i := congrFun h i
    rw [seqType_succ, hinit, Fin.lastCases_last] at hi
    by_cases hia : i = a.binIndex
    · subst hia; rw [Function.update_self]; omega
    · have hia' : a.binIndex ≠ i := Ne.symm hia
      simp only [hia', ↓reduceIte, add_zero] at hi
      rw [Function.update_of_ne hia, hi]
  · rintro ⟨hpos, hS'⟩
    funext i
    rw [seqType_succ, hinit, Fin.lastCases_last, hS']
    by_cases hia : i = a.binIndex
    · subst hia; simp only [Function.update_self, ↓reduceIte]; omega
    · have hia' : a.binIndex ≠ i := Ne.symm hia
      simp [Function.update_of_ne hia, hia']

private lemma map_splitLastEmb_typeClass {k n : ℕ} (t : Fin (k + 1) → ℕ) :
    (typeClass (k := k) (n := n + 1) t).map (splitLastEmb k n) =
      (Finset.univ.filter fun i₀ : Fin (k + 1) ↦ 0 < t i₀).biUnion
        (fun i₀ ↦
          typeClass (k := k) (n := n) (Function.update t i₀ (t i₀ - 1)) ×ˢ
            probabilityBin k i₀) := by
  ext ⟨S', a⟩
  simp only [Finset.mem_map, mem_typeClass, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_product, mem_probabilityBin]
  change (∃ S : Fin (n + 1) → CompositeSymbol k,
      seqType S = t ∧ (S ∘ Fin.castSucc, S (Fin.last n)) = (S', a)) ↔ _
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨S, rfl, h1, h2⟩
    have hS : Fin.lastCases a S' = S := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simpa using h2.symm
      · intro i; simpa using (congrFun h1 i).symm
    have hiff := (seqType_lastCases_eq_iff S' a (seqType S)).mp (by rw [hS])
    exact ⟨a.binIndex, hiff.1, hiff.2, rfl⟩
  · rintro ⟨i₀, hpos, hS', rfl⟩
    refine ⟨Fin.lastCases a S', (seqType_lastCases_eq_iff S' a t).mpr ⟨hpos, hS'⟩, ?_, ?_⟩
    · funext j; simp
    · simp

private lemma card_typeClass_succ {k n : ℕ} (t : Fin (k + 1) → ℕ) :
    (typeClass (k := k) (n := n + 1) t).card =
      ∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin (k + 1) ↦ 0 < t i₀),
        (typeClass (k := k) (n := n) (Function.update t i₀ (t i₀ - 1))).card *
          (probabilityBin k i₀).card := by
  rw [← Finset.card_map (splitLastEmb k n), map_splitLastEmb_typeClass]
  have hdisj :
      ((Finset.univ.filter fun i₀ : Fin (k + 1) ↦ 0 < t i₀) : Set (Fin (k + 1))).PairwiseDisjoint
        (fun i₀ ↦
          typeClass (k := k) (n := n) (Function.update t i₀ (t i₀ - 1)) ×ˢ
            probabilityBin k i₀) := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro ⟨S', a⟩ h₁ h₂
    rw [Finset.mem_product, mem_probabilityBin] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [Finset.card_product]

private lemma isCompositionType_update_sub_one {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k (n + 1) t) {i₀ : Fin (k + 1)} (hi₀ : 0 < t i₀) :
    IsCompositionType k n (Function.update t i₀ (t i₀ - 1)) := by
  rw [isCompositionType_iff] at ht ⊢
  have hsum := Finset.add_sum_erase Finset.univ (Function.update t i₀ (t i₀ - 1))
    (Finset.mem_univ i₀)
  have hsum_t := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i₀)
  have herase :
      ∑ j ∈ Finset.univ.erase i₀, Function.update t i₀ (t i₀ - 1) j =
        ∑ j ∈ Finset.univ.erase i₀, t j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← hsum, Function.update_self, herase]; omega

private lemma prod_pow_update_sub_one_mul {k : ℕ} (f : Fin (k + 1) → ℕ) (t : Fin (k + 1) → ℕ)
    {i₀ : Fin (k + 1)} (hi₀ : 0 < t i₀) :
    (∏ i : Fin (k + 1), f i ^ Function.update t i₀ (t i₀ - 1) i) * f i₀ =
      ∏ i : Fin (k + 1), f i ^ t i := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i ^ Function.update t i₀ (t i₀ - 1) i)
      (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ f i ^ t i) (Finset.mem_univ i₀),
    Function.update_self]
  have herase :
      ∏ i ∈ Finset.univ.erase i₀, f i ^ Function.update t i₀ (t i₀ - 1) i =
        ∏ i ∈ Finset.univ.erase i₀, f i ^ t i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [herase, mul_right_comm, ← pow_succ, Nat.sub_add_cancel hi₀]

private lemma prod_factorial_eq_mul_prod_factorial_update_sub_one {k : ℕ} (t : Fin (k + 1) → ℕ)
    {i₀ : Fin (k + 1)} (hi₀ : 0 < t i₀) :
    ∏ j : Fin (k + 1), (t j)! =
      t i₀ * ∏ j : Fin (k + 1), (Function.update t i₀ (t i₀ - 1) j)! := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (t j)!) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ (Function.update t i₀ (t i₀ - 1) j)!)
      (Finset.mem_univ i₀),
    Function.update_self]
  have herase :
      ∏ j ∈ Finset.univ.erase i₀, (Function.update t i₀ (t i₀ - 1) j)! =
        ∏ j ∈ Finset.univ.erase i₀, (t j)! := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [herase, ← mul_assoc, Nat.mul_factorial_pred hi₀.ne']

private lemma sum_multinomial_update_sub_one {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k (n + 1) t) :
    (∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin (k + 1) ↦ 0 < t i₀),
      Nat.multinomial Finset.univ (Function.update t i₀ (t i₀ - 1))) =
      Nat.multinomial Finset.univ t := by
  have hP : 0 < ∏ j : Fin (k + 1), (t j)! := Finset.prod_pos fun j _ ↦ Nat.factorial_pos (t j)
  apply Nat.eq_of_mul_eq_mul_left hP
  rw [Finset.mul_sum, Nat.multinomial_spec, ht, Nat.factorial_succ, ← ht, Finset.sum_mul]
  calc
    ∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin (k + 1) ↦ 0 < t i₀),
        (∏ j : Fin (k + 1), (t j)!) *
          Nat.multinomial Finset.univ (Function.update t i₀ (t i₀ - 1)) =
      ∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin (k + 1) ↦ 0 < t i₀), t i₀ * n ! := by
      refine Finset.sum_congr rfl fun i₀ hi₀ ↦ ?_
      rw [Finset.mem_filter] at hi₀
      rw [prod_factorial_eq_mul_prod_factorial_update_sub_one t hi₀.2, mul_assoc,
        Nat.multinomial_spec, isCompositionType_update_sub_one ht hi₀.2]
    _ = ∑ i₀ : Fin (k + 1), t i₀ * n ! := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i₀ _ hnot ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
      simp [hnot]

/-- **Proposition 11 (Type-Class Cardinality, Multinomial Form)**: For any valid length-$n$
composition type $\mathbf{t} = (t_0, \dots, t_k)$, the cardinality of the type-class
$\mathcal{T}_{\mathbf{t}}$ is
$|\mathcal{T}_{\mathbf{t}}| = \binom{n}{t_0, \dots, t_k} \prod_{i=0}^k |\mathcal{B}_i|^{t_i}$. -/
theorem card_typeClass_eq_multinomial_mul_prod {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    (typeClass (n := n) t).card =
      Nat.multinomial Finset.univ t * ∏ i : Fin (k + 1), (probabilityBin k i).card ^ t i := by
  induction n generalizing t with
  | zero =>
    rw [isCompositionType_iff, Finset.sum_eq_zero_iff] at ht
    have ht0 : ∀ i : Fin (k + 1), t i = 0 := fun i ↦ ht i (Finset.mem_univ i)
    have htype : typeClass (k := k) (n := 0) t = Finset.univ := by
      ext S
      simp only [mem_typeClass, Finset.mem_univ, iff_true]
      ext i
      rw [ht0 i, seqType_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j; exact Fin.elim0 j
    rw [htype, Finset.card_univ, Fintype.card_pi]
    simp [Nat.multinomial, ht0]
  | succ n ih =>
    rw [card_typeClass_succ]
    calc
      ∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin (k + 1) ↦ 0 < t i₀),
          (typeClass (k := k) (n := n) (Function.update t i₀ (t i₀ - 1))).card *
            (probabilityBin k i₀).card =
        ∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin (k + 1) ↦ 0 < t i₀),
          Nat.multinomial Finset.univ (Function.update t i₀ (t i₀ - 1)) *
            ∏ i : Fin (k + 1), (probabilityBin k i).card ^ t i := by
        refine Finset.sum_congr rfl fun i₀ hi₀ ↦ ?_
        rw [Finset.mem_filter] at hi₀
        rw [ih (isCompositionType_update_sub_one ht hi₀.2), mul_assoc,
          prod_pow_update_sub_one_mul (fun i ↦ (probabilityBin k i).card) t hi₀.2]
      _ = (∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin (k + 1) ↦ 0 < t i₀),
            Nat.multinomial Finset.univ (Function.update t i₀ (t i₀ - 1))) *
          ∏ i : Fin (k + 1), (probabilityBin k i).card ^ t i := by
        rw [Finset.sum_mul]
      _ = Nat.multinomial Finset.univ t *
          ∏ i : Fin (k + 1), (probabilityBin k i).card ^ t i := by
        rw [sum_multinomial_update_sub_one ht]

/-- **Proposition 11 (Type-Class Cardinality, Factorial Form)**: For any valid length-$n$
composition type $\mathbf{t} = (t_0, \dots, t_k)$, the total number of composite DNA sequences in
the type-class $\mathcal{T}_{\mathbf{t}}$ is
$|\mathcal{T}_{\mathbf{t}}| = \frac{n!}{\prod_{i=0}^k t_i!} \prod_{i=0}^k |\mathcal{B}_i|^{t_i}$. -/
theorem card_typeClass {k n : ℕ} {t : Fin (k + 1) → ℕ} (ht : IsCompositionType k n t) :
    (typeClass (n := n) t).card =
      (n.factorial / ∏ i : Fin (k + 1), (t i).factorial) *
        ∏ i : Fin (k + 1), (probabilityBin k i).card ^ t i := by
  rw [card_typeClass_eq_multinomial_mul_prod ht, Nat.multinomial, ht]

/-- **Proposition 11 (Type-Class Cardinality, Real-Cast Form)**: For any valid length-$n$
composition type $\mathbf{t} = (t_0, \dots, t_k)$, the real-cast cardinality of the type-class
$\mathcal{T}_{\mathbf{t}}$ is
$|\mathcal{T}_{\mathbf{t}}| = \frac{n!}{\prod_{i=0}^k t_i!} \prod_{i=0}^k |\mathcal{B}_i|^{t_i}$. -/
theorem cast_card_typeClass {k n : ℕ} {t : Fin (k + 1) → ℕ} (ht : IsCompositionType k n t) :
    ((typeClass (n := n) t).card : ℝ) =
      ((n.factorial : ℝ) / ∏ i : Fin (k + 1), ((t i).factorial : ℝ)) *
        ∏ i : Fin (k + 1), ((probabilityBin k i).card : ℝ) ^ t i := by
  rw [card_typeClass ht, Nat.cast_mul,
    Nat.cast_div (ht ▸ Nat.prod_factorial_dvd_factorial_sum Finset.univ t)]
  · push_cast; rfl
  · exact Nat.cast_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (t i))

/-- Every valid length-$n$ composition type $\mathbf{t}$ has a strictly positive number of
sequences in its type-class $\mathcal{T}_{\mathbf{t}}$. -/
theorem card_typeClass_pos {k n : ℕ} {t : Fin (k + 1) → ℕ} (ht : IsCompositionType k n t) :
    0 < (typeClass (n := n) t).card := by
  rw [card_typeClass_eq_multinomial_mul_prod ht]
  refine Nat.mul_pos (Nat.multinomial_pos Finset.univ t) ?_
  exact Finset.prod_pos fun i _ ↦ pow_pos (card_probabilityBin_pos k i) (t i)

/-- Every valid length-$n$ composition type $\mathbf{t}$ has a nonempty type-class
$\mathcal{T}_{\mathbf{t}}$. -/
theorem typeClass_nonempty {k n : ℕ} {t : Fin (k + 1) → ℕ} (ht : IsCompositionType k n t) :
    (typeClass (n := n) t).Nonempty :=
  Finset.card_pos.mp (card_typeClass_pos ht)

/-! ### 2. Allowed Type Set $\mathcal{P}_\epsilon$ and Valid Global-GC Sequences (Definition 10) -/

/-- The allowed type set $\mathcal{P}_\epsilon = \{\mathbf{t} : \Pr(Y_{\mathbf{t}} < n\alpha) +
\Pr(Y_{\mathbf{t}} > n\beta) \le \epsilon\}$ of all length-$n$ composition types at resolution $k$
that satisfy the global $\epsilon$-probabilistic GC constraint. -/
noncomputable def allowedTypeSet (k n : ℕ) (α β ε : ℝ) : Finset (Fin (k + 1) → ℕ) := by
  classical exact (compositionTypes k n).filter fun t ↦ typeGCViolationProb n α β t ≤ ε

/-- Definitional formula for `allowedTypeSet`. -/
theorem allowedTypeSet_def (k n : ℕ) (α β ε : ℝ) :
    allowedTypeSet k n α β ε = by
      classical exact (compositionTypes k n).filter fun t ↦ typeGCViolationProb n α β t ≤ ε := rfl

@[simp]
theorem mem_allowedTypeSet {k n : ℕ} {α β ε : ℝ} {t : Fin (k + 1) → ℕ} :
    t ∈ allowedTypeSet k n α β ε ↔
      IsCompositionType k n t ∧ typeGCViolationProb n α β t ≤ ε := by
  classical simp [allowedTypeSet_def]

/-- Every allowed composition type is a valid length-$n$ composition type. -/
theorem allowedTypeSet_subset_compositionTypes (k n : ℕ) (α β ε : ℝ) :
    allowedTypeSet k n α β ε ⊆ compositionTypes k n := by
  classical rw [allowedTypeSet_def]; exact Finset.filter_subset _ _

/-- The finite set $\mathcal{V}_{\text{global-GC}} \subseteq \mathcal{A}_k^n$ of all length-$n$
composite DNA sequences at resolution $k$ that satisfy the global $\epsilon$-probabilistic GC
constraint. -/
noncomputable def validGlobalGCSeqs (k n : ℕ) (α β ε : ℝ) : Finset (Fin n → CompositeSymbol k) := by
  classical exact Finset.univ.filter (CompliesProbGC α β ε)

/-- Definitional formula for `validGlobalGCSeqs`. -/
theorem validGlobalGCSeqs_def (k n : ℕ) (α β ε : ℝ) :
    validGlobalGCSeqs k n α β ε = by
      classical exact Finset.univ.filter (CompliesProbGC α β ε) := rfl

@[simp]
theorem mem_validGlobalGCSeqs {k n : ℕ} {α β ε : ℝ} {S : Fin n → CompositeSymbol k} :
    S ∈ validGlobalGCSeqs k n α β ε ↔ CompliesProbGC α β ε S := by
  classical rw [validGlobalGCSeqs_def]; exact Finset.mem_filter_univ S

/-- A composite DNA sequence $\mathbf{S} \in \mathcal{A}_k^n$ belongs to
$\mathcal{V}_{\text{global-GC}}$ if and only if its composition type `seqType S` belongs to the
allowed type set $\mathcal{P}_\epsilon$. -/
theorem mem_validGlobalGCSeqs_iff_seqType_mem_allowedTypeSet {k n : ℕ} (α β ε : ℝ)
    (S : Fin n → CompositeSymbol k) :
    S ∈ validGlobalGCSeqs k n α β ε ↔ seqType S ∈ allowedTypeSet k n α β ε := by
  rw [mem_validGlobalGCSeqs, mem_allowedTypeSet,
    compliesProbGC_iff_typeGCViolationProb_seqType_le]
  exact ⟨fun h ↦ ⟨isCompositionType_seqType S, h⟩, And.right⟩

/-- The valid global-GC sequence set $\mathcal{V}_{\text{global-GC}}$ is the disjoint union of the
type-classes $\mathcal{T}_{\mathbf{t}}$ over all allowed types
$\mathbf{t} \in \mathcal{P}_\epsilon$. -/
theorem validGlobalGCSeqs_eq_biUnion_typeClass (k n : ℕ) (α β ε : ℝ) :
    validGlobalGCSeqs k n α β ε = (allowedTypeSet k n α β ε).biUnion typeClass := by
  ext S
  rw [mem_validGlobalGCSeqs_iff_seqType_mem_allowedTypeSet, Finset.mem_biUnion]
  constructor
  · intro h; exact ⟨seqType S, h, mem_typeClass.mpr rfl⟩
  · rintro ⟨t, ht, hS⟩; rw [mem_typeClass] at hS; rwa [hS]

/-- The total number of valid global-GC sequences $|\mathcal{V}_{\text{global-GC}}|$ equals the
sum over $\mathbf{t} \in \mathcal{P}_\epsilon$ of the type-class cardinalities
$\frac{n!}{\prod_{i=0}^k t_i!} \prod_{i=0}^k |\mathcal{B}_i|^{t_i}$. -/
theorem card_validGlobalGCSeqs (k n : ℕ) (α β ε : ℝ) :
    (validGlobalGCSeqs k n α β ε).card =
      ∑ t ∈ allowedTypeSet k n α β ε,
        (n.factorial / ∏ i : Fin (k + 1), (t i).factorial) *
          ∏ i : Fin (k + 1), (probabilityBin k i).card ^ t i := by
  rw [validGlobalGCSeqs_eq_biUnion_typeClass,
    Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_typeClass hne)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  exact card_typeClass (mem_allowedTypeSet.mp ht).1

/-- Real-cast version of `card_validGlobalGCSeqs`. -/
theorem cast_card_validGlobalGCSeqs (k n : ℕ) (α β ε : ℝ) :
    ((validGlobalGCSeqs k n α β ε).card : ℝ) =
      ∑ t ∈ allowedTypeSet k n α β ε,
        ((n.factorial : ℝ) / ∏ i : Fin (k + 1), ((t i).factorial : ℝ)) *
          ∏ i : Fin (k + 1), ((probabilityBin k i).card : ℝ) ^ t i := by
  rw [validGlobalGCSeqs_eq_biUnion_typeClass,
    Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_typeClass hne), Nat.cast_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  exact cast_card_typeClass (mem_allowedTypeSet.mp ht).1

/-- For any composite DNA sequence $\mathbf{S}$, the guaranteed minimum GC count
$\sum_{j=1}^n \mathbb{I}_{\min}(S_j)$ equals the pure-GC bin count $t_k(\mathbf{S})$. -/
theorem sum_indMin_eq_seqType_last {k n : ℕ} (S : Fin n → CompositeSymbol k) :
    ∑ j : Fin n, (S j).indMin = seqType S (Fin.last k) := by
  rw [seqType_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [CompositeSymbol.indMin_def, Fin.ext_iff, CompositeSymbol.val_binIndex, Fin.val_last]

/-- For any composite DNA sequence $\mathbf{S}$, the potential maximum GC count
$\sum_{j=1}^n \mathbb{I}_{\max}(S_j)$ plus the pure-AT bin count $t_0(\mathbf{S})$ equals $n$. -/
theorem sum_indMax_add_seqType_zero {k n : ℕ} (S : Fin n → CompositeSymbol k) :
    (∑ j : Fin n, (S j).indMax) + seqType S 0 = n := by
  rw [seqType_def, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ j : Fin n, (S j).indMax + (if (S j).binIndex = 0 then 1 else 0) = 1 := by
    intro j
    simp only [CompositeSymbol.indMax_def, Fin.ext_iff, CompositeSymbol.val_binIndex, Fin.val_zero]
    split_ifs <;> omega
  simp [h1]

/-- A sequence $\mathbf{S} \in \mathcal{A}_k^n$ satisfies the deterministic GC constraint
`CompliesDetGC α β S` if and only if its type satisfies $t_k(\mathbf{S}) \ge n\alpha$ and
$t_0(\mathbf{S}) \ge n(1 - \beta)$. -/
theorem compliesDetGC_iff_seqType {k n : ℕ} (α β : ℝ) (S : Fin n → CompositeSymbol k) :
    CompliesDetGC α β S ↔
      (n : ℝ) * α ≤ (seqType S (Fin.last k) : ℝ) ∧
        (n : ℝ) * (1 - β) ≤ (seqType S 0 : ℝ) := by
  rw [compliesDetGC_iff]
  have hmin : (∑ j : Fin n, ((S j).indMin : ℝ)) = (seqType S (Fin.last k) : ℝ) := by
    exact_mod_cast sum_indMin_eq_seqType_last S
  have hmax : (∑ j : Fin n, ((S j).indMax : ℝ)) + (seqType S 0 : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_indMax_add_seqType_zero S
  rw [hmin]
  refine and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- At zero error tolerance $\epsilon = 0$ and positive resolution $k > 0$, a valid composition
type $\mathbf{t} \in \mathrm{compositionTypes}(k, n)$ belongs to the deterministic allowed type set
$\mathcal{P}_0$ if and only if $t_k \ge n\alpha$ and $t_0 \ge n(1 - \beta)$. -/
theorem mem_allowedTypeSet_zero_iff {k n : ℕ} (hk : 0 < k) (α β : ℝ) {t : Fin (k + 1) → ℕ}
    (ht : t ∈ compositionTypes k n) :
    t ∈ allowedTypeSet k n α β 0 ↔
      (n : ℝ) * α ≤ (t (Fin.last k) : ℝ) ∧ (n : ℝ) * (1 - β) ≤ (t 0 : ℝ) := by
  have ht' : IsCompositionType k n t := mem_compositionTypes.mp ht
  obtain ⟨S, hS⟩ := typeClass_nonempty ht'
  have hSt : seqType S = t := mem_typeClass.mp hS
  rw [mem_allowedTypeSet, and_iff_right ht',
    ← compliesProbGC_iff_typeGCViolationProb_le α β 0 hS,
    compliesProbGC_zero_iff_compliesDetGC hk, compliesDetGC_iff_seqType, hSt]

/-! ### 3. Constrained Code Capacity (Definition 12) -/

/-- A family of constrained codebooks $\mathcal{V}_n \subseteq \mathcal{A}_k^n$ has constrained
code capacity $C \in \mathbb{R}$ if $\lim_{n \to \infty} \frac{\log_2 |\mathcal{V}_n|}{n} = C$. -/
def HasConstrainedCapacity {k : ℕ} (V : ∀ n : ℕ, Finset (Fin n → CompositeSymbol k))
    (C : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 ((V n).card : ℝ) / (n : ℝ)) Filter.atTop (nhds C)

/-- Definitional expansion of `HasConstrainedCapacity`. -/
theorem hasConstrainedCapacity_def {k : ℕ} (V : ∀ n : ℕ, Finset (Fin n → CompositeSymbol k))
    (C : ℝ) :
    HasConstrainedCapacity V C =
      Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 ((V n).card : ℝ) / (n : ℝ)) Filter.atTop (nhds C) :=
  rfl

@[simp, grind =]
theorem hasConstrainedCapacity_iff {k : ℕ} {V : ∀ n : ℕ, Finset (Fin n → CompositeSymbol k)}
    {C : ℝ} :
    HasConstrainedCapacity V C ↔
      Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 ((V n).card : ℝ) / (n : ℝ)) Filter.atTop (nhds C) :=
  Iff.rfl

/-- The constrained code capacity $C_{\mathsf{p}} = \lim_{n \to \infty}
\frac{\log_2 |\mathcal{V}_n|}{n}$ of a family of constrained codebooks
$\mathcal{V}_n \subseteq \mathcal{A}_k^n$. -/
noncomputable def constrainedCapacity {k : ℕ}
    (V : ∀ n : ℕ, Finset (Fin n → CompositeSymbol k)) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ ↦ Real.logb 2 ((V n).card : ℝ) / (n : ℝ))

/-- Definitional formula for `constrainedCapacity`. -/
theorem constrainedCapacity_def {k : ℕ} (V : ∀ n : ℕ, Finset (Fin n → CompositeSymbol k)) :
    constrainedCapacity V =
      limUnder Filter.atTop (fun n : ℕ ↦ Real.logb 2 ((V n).card : ℝ) / (n : ℝ)) := rfl

/-- If a family of constrained codebooks $\mathcal{V}_n$ has capacity $C$, then
`constrainedCapacity V = C`. -/
theorem HasConstrainedCapacity.constrainedCapacity_eq {k : ℕ}
    {V : ∀ n : ℕ, Finset (Fin n → CompositeSymbol k)} {C : ℝ}
    (h : HasConstrainedCapacity V C) :
    constrainedCapacity V = C :=
  h.limUnder_eq

/-- The global $\epsilon$-probabilistic GC constrained capacity
$C_{\text{global-GC}}(\epsilon) = \lim_{n \to \infty}
\frac{1}{n} \log_2 |\mathcal{V}_{\text{global-GC}}(n)|$. -/
noncomputable def globalGCCapacity (k : ℕ) (α β ε : ℝ) : ℝ :=
  constrainedCapacity (fun n ↦ validGlobalGCSeqs k n α β ε)

/-- Definitional formula for `globalGCCapacity`. -/
theorem globalGCCapacity_def (k : ℕ) (α β ε : ℝ) :
    globalGCCapacity k α β ε = constrainedCapacity (fun n ↦ validGlobalGCSeqs k n α β ε) := rfl

/-- If the family of valid global-GC codebooks `validGlobalGCSeqs k n α β ε` has capacity $C$, then
`globalGCCapacity k α β ε = C`. -/
theorem HasConstrainedCapacity.globalGCCapacity_eq {k : ℕ} {α β ε C : ℝ}
    (h : HasConstrainedCapacity (fun n ↦ validGlobalGCSeqs k n α β ε) C) :
    globalGCCapacity k α β ε = C :=
  h.constrainedCapacity_eq

end Papers.arxiv_2610_09998
end
