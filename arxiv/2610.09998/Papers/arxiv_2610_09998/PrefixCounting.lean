module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh, "Probabilistic GC-Constraints for
Composite DNA", arXiv:2610.09998 (v1), https://arxiv.org/abs/2610.09998. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09998.TypeCardinality

/-!
# Prefix-Completion Counting and Conditional Branching Probabilities

This module formalizes Proposition 17 (Equations (13)–(14)), its proof in Appendix A, and
flow conservation on the prefix tree and conditional branching probabilities underlying
Section IV of
H. Bodur, F. Walter, and A. Wachter-Zeh, *"Probabilistic GC-Constraints for Composite DNA"*
(`arXiv:2610.09998v1`):

1. **Prefix extensions and remaining bin requirements**: prefix relation `ExtendsPrefix`, prefix
   bin count `prefixBinCount`, signed and natural remaining requirements `remainingBinReqInt` and
   `remainingBinReq`, and remaining composition-type validity `isCompositionType_remainingBinReq`.
2. **Proposition 17 (Unified Prefix-Completion Count, Equations (13)–(14))**: per-type and
   unified prefix extensions (`typePrefixExtensions`, `validPrefixExtensions`), continuation counts
   (`typePrefixCount`, `multinomialPrefixCount`, `unifiedPrefixCount`), exact multinomial formula
   (`typePrefixCount_eq_multinomialPrefixCount`, `typePrefixCount_eq_ite`,
   `typePrefixCount_eq_ite_remainingBinReqInt`), and unified sum decomposition
   (`unifiedPrefixCount_eq_sum_typePrefixCount`, `unifiedPrefixCount_eq_sum_ite`).
3. **Prefix-tree flow conservation and branching probabilities**: root and leaf evaluations
   (`unifiedPrefixCount_nil`, `unifiedPrefixCount_ofFn_of_mem`, `unifiedPrefixCount_ofFn_pos_iff`),
   one-step partition conservation (`unifiedPrefixCount_eq_sum_snoc`), and conditional branching
   probabilities `branchingProb` (`branchingProb_nonneg`, `branchingProb_le_one`,
   `sum_branchingProb_eq_one`).

## Source correspondence

* Section IV: Proposition 17,
  Equations (13)–(14), conditional branching probabilities $P(a \mid \tilde{\mathbf{S}})$.
* Appendix A: Proof of Proposition 17.

## Formalization Notes

None for the results in this module. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_09998

/-! ### 1. Prefix Extensions, Prefix Bin Counts, and Remaining Requirements -/

/-- A length-$n$ composite DNA sequence $\mathbf{S} : \mathrm{Fin}\,n \to \mathcal{A}_k$ extends
a prefix $\tilde{\mathbf{S}} = p \in \mathcal{A}_k^\ell$ if $p$ is a list prefix of
`List.ofFn S`. -/
def ExtendsPrefix {k n : ℕ} (p : List (CompositeSymbol k))
    (S : Fin n → CompositeSymbol k) : Prop :=
  p <+: List.ofFn S

/-- Definitional expansion of `ExtendsPrefix`. -/
theorem extendsPrefix_def {k n : ℕ} (p : List (CompositeSymbol k))
    (S : Fin n → CompositeSymbol k) : ExtendsPrefix p S = (p <+: List.ofFn S) := by rfl

@[simp, grind =]
theorem extendsPrefix_iff {k n : ℕ} {p : List (CompositeSymbol k)}
    {S : Fin n → CompositeSymbol k} : ExtendsPrefix p S ↔ p <+: List.ofFn S := by rfl

/-- Every length-$n$ sequence extends the empty prefix `[]`. -/
theorem extendsPrefix_nil {k n : ℕ} (S : Fin n → CompositeSymbol k) : ExtendsPrefix [] S :=
  List.nil_prefix

/-- Every length-$n$ sequence extends its full symbol list `List.ofFn S`. -/
theorem extendsPrefix_ofFn_self {k n : ℕ} (S : Fin n → CompositeSymbol k) :
    ExtendsPrefix (List.ofFn S) S := List.prefix_rfl

/-- If a length-$n$ sequence extends prefix $p$, then the length of $p$ is at most $n$. -/
theorem ExtendsPrefix.length_le {k n : ℕ} {p : List (CompositeSymbol k)}
    {S : Fin n → CompositeSymbol k} (h : ExtendsPrefix p S) : p.length ≤ n := by
  simpa using List.IsPrefix.length_le h

/-- A full length-$n$ list `List.ofFn S₁` is a prefix of `List.ofFn S₂` iff $S_1 = S_2$. -/
theorem isPrefix_ofFn_iff_eq {k n : ℕ} (S₁ S₂ : Fin n → CompositeSymbol k) :
    List.ofFn S₁ <+: List.ofFn S₂ ↔ S₁ = S₂ := by
  refine ⟨fun h ↦ List.ofFn_injective (h.eq_of_length (by simp)), ?_⟩
  rintro rfl; exact List.prefix_rfl

/-- The prefix bin count $c_i(\tilde{\mathbf{S}})$, defined as the number of composite symbols in
the prefix $p$ that belong to probability-mass bin $\mathcal{B}_i$. -/
def prefixBinCount {k : ℕ} (p : List (CompositeSymbol k)) (i : Fin (k + 1)) : ℕ :=
  (p.filter fun S ↦ S.binIndex = i).length

/-- Definitional formula for `prefixBinCount`. -/
theorem prefixBinCount_def {k : ℕ} (p : List (CompositeSymbol k)) (i : Fin (k + 1)) :
    prefixBinCount p i = (p.filter fun S ↦ S.binIndex = i).length := by rfl

/-- Pointwise evaluation formula for `prefixBinCount`. -/
theorem prefixBinCount_apply {k : ℕ} (p : List (CompositeSymbol k)) (i : Fin (k + 1)) :
    prefixBinCount p i = (p.filter fun S ↦ S.binIndex = i).length := by rfl

/-- The empty prefix has zero symbols in every probability bin. -/
@[simp]
theorem prefixBinCount_nil {k : ℕ} (i : Fin (k + 1)) :
    prefixBinCount ([] : List (CompositeSymbol k)) i = 0 := by rfl

/-- Prefix bin count of a cons list `a :: p`. -/
@[simp]
theorem prefixBinCount_cons {k : ℕ} (a : CompositeSymbol k) (p : List (CompositeSymbol k))
    (i : Fin (k + 1)) :
    prefixBinCount (a :: p) i = prefixBinCount p i + if a.binIndex = i then 1 else 0 := by
  rw [prefixBinCount_def, List.filter_cons]
  by_cases h : a.binIndex = i <;> simp [prefixBinCount_def, h]

/-- Prefix bin count distributes additively over list concatenation `p ++ q`. -/
@[simp]
theorem prefixBinCount_append {k : ℕ} (p q : List (CompositeSymbol k)) (i : Fin (k + 1)) :
    prefixBinCount (p ++ q) i = prefixBinCount p i + prefixBinCount q i := by
  simp [prefixBinCount_def, List.filter_append]

/-- Prefix bin count after appending a single symbol `p ++ [a]`. -/
theorem prefixBinCount_append_singleton {k : ℕ} (p : List (CompositeSymbol k))
    (a : CompositeSymbol k) (i : Fin (k + 1)) :
    prefixBinCount (p ++ [a]) i = prefixBinCount p i + if a.binIndex = i then 1 else 0 := by
  rw [prefixBinCount_append, prefixBinCount_cons, prefixBinCount_nil, zero_add]

/-- The sum of the prefix bin counts $c_0(\tilde{\mathbf{S}}), \dots, c_k(\tilde{\mathbf{S}})$
equals the prefix length $\ell = |\tilde{\mathbf{S}}|$. -/
@[simp]
theorem sum_prefixBinCount {k : ℕ} (p : List (CompositeSymbol k)) :
    ∑ i : Fin (k + 1), prefixBinCount p i = p.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [prefixBinCount_cons, Finset.sum_add_distrib, ih, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, List.length_cons]

private lemma length_filter_eq_sum_map_ite {α : Type*} (P : α → Prop) [DecidablePred P]
    (l : List α) : (l.filter P).length = (l.map fun x ↦ if P x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases h : P a <;> simp [h, Nat.add_comm]

/-- For any length-$n$ sequence $\mathbf{S}$, the prefix bin count of `List.ofFn S` coincides with
the sequence composition type `seqType S`. -/
@[simp]
theorem prefixBinCount_ofFn {k n : ℕ} (S : Fin n → CompositeSymbol k) (i : Fin (k + 1)) :
    prefixBinCount (List.ofFn S) i = seqType S i := by
  rw [prefixBinCount_def, length_filter_eq_sum_map_ite, List.map_ofFn, List.sum_ofFn,
    seqType_def, Finset.card_filter]; rfl

/-- If a sequence $\mathbf{S}$ extends prefix $p$, then $c_i(p) \le t_i(\mathbf{S})$ for all $i$. -/
theorem prefixBinCount_le_seqType_of_isPrefix {k n : ℕ} {p : List (CompositeSymbol k)}
    {S : Fin n → CompositeSymbol k} (h : p <+: List.ofFn S) (i : Fin (k + 1)) :
    prefixBinCount p i ≤ seqType S i := by
  rcases h with ⟨q, hq⟩
  have h1 : prefixBinCount (List.ofFn S) i = prefixBinCount p i + prefixBinCount q i := by
    rw [← hq, prefixBinCount_append]
  rw [prefixBinCount_ofFn] at h1; omega

/-- The integer remaining per-bin requirement
$t_i(\tilde{\mathbf{S}}) = t_i - c_i(\tilde{\mathbf{S}}) \in \mathbb{Z}$ needed from probability
bin $\mathcal{B}_i$ to complete composition type $\mathbf{t}$. -/
def remainingBinReqInt {k : ℕ} (t : Fin (k + 1) → ℕ)
    (p : List (CompositeSymbol k)) (i : Fin (k + 1)) : ℤ :=
  (t i : ℤ) - (prefixBinCount p i : ℤ)

/-- Definitional formula for `remainingBinReqInt`. -/
theorem remainingBinReqInt_def {k : ℕ} (t : Fin (k + 1) → ℕ)
    (p : List (CompositeSymbol k)) (i : Fin (k + 1)) :
    remainingBinReqInt t p i = (t i : ℤ) - (prefixBinCount p i : ℤ) := by rfl

@[simp]
theorem remainingBinReqInt_apply {k : ℕ} (t : Fin (k + 1) → ℕ)
    (p : List (CompositeSymbol k)) (i : Fin (k + 1)) :
    remainingBinReqInt t p i = (t i : ℤ) - (prefixBinCount p i : ℤ) := by rfl

/-- The integer remaining bin requirement $t_i(\tilde{\mathbf{S}})$ is nonnegative iff
$c_i(\tilde{\mathbf{S}}) \le t_i$. -/
theorem remainingBinReqInt_nonneg_iff {k : ℕ} {t : Fin (k + 1) → ℕ}
    {p : List (CompositeSymbol k)} {i : Fin (k + 1)} :
    0 ≤ remainingBinReqInt t p i ↔ prefixBinCount p i ≤ t i := by
  rw [remainingBinReqInt_def, sub_nonneg, Nat.cast_le]

/-- The natural-number remaining per-bin requirement $t_i(\tilde{\mathbf{S}}) =
t_i - c_i(\tilde{\mathbf{S}}) \in \mathbb{N}$ needed from probability bin $\mathcal{B}_i$ to
complete composition type $\mathbf{t}$. -/
def remainingBinReq {k : ℕ} (t : Fin (k + 1) → ℕ)
    (p : List (CompositeSymbol k)) (i : Fin (k + 1)) : ℕ :=
  t i - prefixBinCount p i

/-- Definitional formula for `remainingBinReq`. -/
theorem remainingBinReq_def {k : ℕ} (t : Fin (k + 1) → ℕ)
    (p : List (CompositeSymbol k)) (i : Fin (k + 1)) :
    remainingBinReq t p i = t i - prefixBinCount p i := by rfl

@[simp]
theorem remainingBinReq_apply {k : ℕ} (t : Fin (k + 1) → ℕ)
    (p : List (CompositeSymbol k)) (i : Fin (k + 1)) :
    remainingBinReq t p i = t i - prefixBinCount p i := by rfl

/-- When $c_i(p) \le t_i$ for all bins $i$ and $\sum_i t_i = n$, the prefix length satisfies
$|p| \le n$. -/
theorem length_le_of_prefixBinCount_le {k n : ℕ} {t : Fin (k + 1) → ℕ}
    {p : List (CompositeSymbol k)} (ht : IsCompositionType k n t)
    (h : ∀ i : Fin (k + 1), prefixBinCount p i ≤ t i) : p.length ≤ n := by
  rw [← sum_prefixBinCount p, ← isCompositionType_iff.mp ht]
  exact Finset.sum_le_sum fun i _ ↦ h i

/-- When $c_i(p) \le t_i$ for all bins $i$ and $\mathbf{t}$ is a length-$n$ composition type, the
remaining requirement vector `remainingBinReq t p` is a valid length-$(n - |p|)$ composition
type. -/
theorem isCompositionType_remainingBinReq {k n : ℕ} {t : Fin (k + 1) → ℕ}
    {p : List (CompositeSymbol k)} (ht : IsCompositionType k n t)
    (h : ∀ i : Fin (k + 1), prefixBinCount p i ≤ t i) :
    IsCompositionType k (n - p.length) (remainingBinReq t p) := by
  rw [isCompositionType_iff]
  have hsum : (∑ i : Fin (k + 1), (t i - prefixBinCount p i)) +
      ∑ i : Fin (k + 1), prefixBinCount p i = ∑ i : Fin (k + 1), t i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (h i)
  rw [sum_prefixBinCount, isCompositionType_iff.mp ht] at hsum
  change (∑ i : Fin (k + 1), (t i - prefixBinCount p i)) = n - p.length; omega

/-! ### 2. Unified Prefix-Completion Count (Proposition 17 & Appendix A Proof) -/

/-- The finite set of length-$n$ composite sequences of composition type $\mathbf{t}$ that extend
the prefix $p$. -/
def typePrefixExtensions {k : ℕ} (n : ℕ) (t : Fin (k + 1) → ℕ)
    (p : List (CompositeSymbol k)) : Finset (Fin n → CompositeSymbol k) :=
  (typeClass (n := n) t).filter (fun S ↦ p <+: List.ofFn S)

/-- Definitional formula for `typePrefixExtensions`. -/
theorem typePrefixExtensions_def {k : ℕ} (n : ℕ) (t : Fin (k + 1) → ℕ)
    (p : List (CompositeSymbol k)) :
    typePrefixExtensions n t p =
      (typeClass (n := n) t).filter (fun S ↦ p <+: List.ofFn S) := by rfl

@[simp]
theorem mem_typePrefixExtensions {k n : ℕ} {t : Fin (k + 1) → ℕ}
    {p : List (CompositeSymbol k)} {S : Fin n → CompositeSymbol k} :
    S ∈ typePrefixExtensions n t p ↔ seqType S = t ∧ p <+: List.ofFn S := by
  simp [typePrefixExtensions_def]

/-- The per-type continuation count $N_{\mathbf{t}}(\tilde{\mathbf{S}})$, defined as the number of
length-$n$ composite sequences in $\mathcal{T}_{\mathbf{t}}$ that extend prefix $p$. -/
def typePrefixCount {k : ℕ} (n : ℕ) (t : Fin (k + 1) → ℕ)
    (p : List (CompositeSymbol k)) : ℕ :=
  (typePrefixExtensions n t p).card

/-- Definitional formula for `typePrefixCount`. -/
theorem typePrefixCount_def {k : ℕ} (n : ℕ) (t : Fin (k + 1) → ℕ)
    (p : List (CompositeSymbol k)) :
    typePrefixCount n t p = (typePrefixExtensions n t p).card := by rfl

/-- The closed-form multinomial prefix-completion count formula (Equation 14 of Proposition 17),
parameterized over general bin cardinalities `binSize : Fin r → ℕ`. -/
@[expose] def multinomialPrefixCount {r : ℕ} (binSize : Fin r → ℕ) (n ℓ : ℕ)
    (t c : Fin r → ℕ) : ℕ :=
  if (∀ i : Fin r, c i ≤ t i) ∧ ∑ i : Fin r, t i = n then
    ((n - ℓ).factorial / ∏ i : Fin r, (t i - c i).factorial) *
      ∏ i : Fin r, (binSize i) ^ (t i - c i)
  else 0

/-- Definitional formula for `multinomialPrefixCount`. -/
theorem multinomialPrefixCount_def {r : ℕ} (binSize : Fin r → ℕ) (n ℓ : ℕ)
    (t c : Fin r → ℕ) :
    multinomialPrefixCount binSize n ℓ t c =
      if (∀ i : Fin r, c i ≤ t i) ∧ ∑ i : Fin r, t i = n then
        ((n - ℓ).factorial / ∏ i : Fin r, (t i - c i).factorial) *
          ∏ i : Fin r, (binSize i) ^ (t i - c i)
      else 0 := rfl

private def dropPrefixSeq {k n : ℕ} (p : List (CompositeSymbol k)) (hℓ : p.length ≤ n)
    (S : Fin n → CompositeSymbol k) : Fin (n - p.length) → CompositeSymbol k :=
  fun j ↦ S ⟨p.length + j.1, by omega⟩

private def appendPrefixSeq {k n : ℕ} (p : List (CompositeSymbol k)) (hℓ : p.length ≤ n)
    (S' : Fin (n - p.length) → CompositeSymbol k) : Fin n → CompositeSymbol k :=
  fun j ↦ if hj : j.1 < p.length then p[j.1]'hj else S' ⟨j.1 - p.length, by omega⟩

private lemma ofFn_appendPrefixSeq {k n : ℕ} (p : List (CompositeSymbol k)) (hℓ : p.length ≤ n)
    (S' : Fin (n - p.length) → CompositeSymbol k) :
    List.ofFn (appendPrefixSeq p hℓ S') = p ++ List.ofFn S' := by
  refine List.ext_getElem (by simp [Nat.add_sub_of_le hℓ]) fun j hj₁ hj₂ ↦ ?_
  rw [List.getElem_ofFn]; simp only [appendPrefixSeq]
  by_cases hj : j < p.length
  · simp [hj, List.getElem_append_left hj]
  · simp [hj, List.getElem_append_right (Nat.not_lt.mp hj)]

private lemma seqType_appendPrefixSeq {k n : ℕ} (p : List (CompositeSymbol k)) (hℓ : p.length ≤ n)
    (S' : Fin (n - p.length) → CompositeSymbol k) (i : Fin (k + 1)) :
    seqType (appendPrefixSeq p hℓ S') i = prefixBinCount p i + seqType S' i := by
  rw [← prefixBinCount_ofFn (appendPrefixSeq p hℓ S'), ofFn_appendPrefixSeq,
    prefixBinCount_append, prefixBinCount_ofFn]

private lemma dropPrefixSeq_appendPrefixSeq {k n : ℕ} (p : List (CompositeSymbol k))
    (hℓ : p.length ≤ n) (S' : Fin (n - p.length) → CompositeSymbol k) :
    dropPrefixSeq p hℓ (appendPrefixSeq p hℓ S') = S' := by
  funext j; simp only [dropPrefixSeq, appendPrefixSeq]
  have hj : ¬ (p.length + j.1 < p.length) := by omega
  simp only [hj, ↓reduceDIte]; congr 1; ext; dsimp; omega

private lemma appendPrefixSeq_dropPrefixSeq {k n : ℕ} {p : List (CompositeSymbol k)}
    (hℓ : p.length ≤ n) {S : Fin n → CompositeSymbol k} (hp : p <+: List.ofFn S) :
    appendPrefixSeq p hℓ (dropPrefixSeq p hℓ S) = S := by
  funext j; simp only [appendPrefixSeq, dropPrefixSeq]
  by_cases hj : j.1 < p.length
  · simp only [hj, ↓reduceDIte]; simpa using hp.getElem hj
  · simp only [hj, ↓reduceDIte]; congr 1; ext; dsimp; omega

/-- **Proposition 17, Part 1 (Per-Type Multinomial Continuation Count)**: For any prefix
$p \in \mathcal{A}_k^\ell$ and any vector $\mathbf{t} : \mathrm{Fin}(k+1) \to \mathbb{N}$, the
per-type continuation count $N_{\mathbf{t}}(p)$ equals
`multinomialPrefixCount (fun i ↦ (probabilityBin k i).card) n p.length t (prefixBinCount p)`. -/
theorem typePrefixCount_eq_multinomialPrefixCount {k : ℕ} (n : ℕ) (t : Fin (k + 1) → ℕ)
    (p : List (CompositeSymbol k)) :
    typePrefixCount n t p =
      multinomialPrefixCount (fun i ↦ (probabilityBin k i).card) n p.length t
        (prefixBinCount p) := by
  rw [typePrefixCount_def, multinomialPrefixCount_def]
  split_ifs with hcond
  · rcases hcond with ⟨hle, hsum⟩
    have ht : IsCompositionType k n t := isCompositionType_iff.mpr hsum
    have hℓ : p.length ≤ n := length_le_of_prefixBinCount_le ht hle
    have hrem : IsCompositionType k (n - p.length) (remainingBinReq t p) :=
      isCompositionType_remainingBinReq ht hle
    have hbij : (typePrefixExtensions n t p).card =
        (typeClass (n := n - p.length) (remainingBinReq t p)).card := by
      refine Finset.card_bij (fun S _ ↦ dropPrefixSeq p hℓ S) ?_ ?_ ?_
      · intro S hS
        rw [mem_typePrefixExtensions] at hS; rw [mem_typeClass]; funext i
        have h1 := seqType_appendPrefixSeq p hℓ (dropPrefixSeq p hℓ S) i
        rw [appendPrefixSeq_dropPrefixSeq hℓ hS.2, hS.1] at h1
        rw [remainingBinReq_apply]; omega
      · intro S₁ hS₁ S₂ hS₂ hEq
        rw [mem_typePrefixExtensions] at hS₁ hS₂
        calc
          S₁ = appendPrefixSeq p hℓ (dropPrefixSeq p hℓ S₁) :=
            (appendPrefixSeq_dropPrefixSeq hℓ hS₁.2).symm
          _ = appendPrefixSeq p hℓ (dropPrefixSeq p hℓ S₂) := by rw [hEq]
          _ = S₂ := appendPrefixSeq_dropPrefixSeq hℓ hS₂.2
      · intro S' hS'
        rw [mem_typeClass] at hS'
        refine ⟨appendPrefixSeq p hℓ S', ?_, dropPrefixSeq_appendPrefixSeq p hℓ S'⟩
        rw [mem_typePrefixExtensions]; refine ⟨?_, ?_⟩
        · funext i
          rw [seqType_appendPrefixSeq, hS', remainingBinReq_apply, Nat.add_sub_of_le (hle i)]
        · rw [ofFn_appendPrefixSeq]; exact List.prefix_append p (List.ofFn S')
    rw [hbij, card_typeClass hrem]; rfl
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS; rw [mem_typePrefixExtensions] at hS
    exact hcond ⟨fun i ↦ hS.1 ▸ prefixBinCount_le_seqType_of_isPrefix hS.2 i,
      hS.1 ▸ sum_seqType S⟩

/-- **Proposition 17, Part 1 (Equation 14 Piecewise Form)**: For any length-$n$ composition type
$\mathbf{t} \in \mathrm{compositionTypes}(k, n)$ and any prefix $p \in \mathcal{A}_k^\ell$,
$N_{\mathbf{t}}(p) = \frac{(n - |p|)!}{\prod_{i=0}^k (t_i - c_i(p))!} \prod_{i=0}^k
|\mathcal{B}_i|^{t_i - c_i(p)}$ if $c_i(p) \le t_i$ for all $i$, and $0$ otherwise. -/
theorem typePrefixCount_eq_ite {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) (p : List (CompositeSymbol k)) :
    typePrefixCount n t p =
      if ∀ i : Fin (k + 1), prefixBinCount p i ≤ t i then
        ((n - p.length).factorial / ∏ i : Fin (k + 1), (t i - prefixBinCount p i).factorial) *
          ∏ i : Fin (k + 1), (probabilityBin k i).card ^ (t i - prefixBinCount p i)
      else 0 := by
  rw [typePrefixCount_eq_multinomialPrefixCount, multinomialPrefixCount_def]
  simp only [isCompositionType_iff.mp ht, and_true]

/-- **Proposition 17, Part 1 (Signed Requirement Form)**: Equation (14) written in terms of the
nonnegativity condition $t_i(\tilde{\mathbf{S}}) \ge 0$ on `remainingBinReqInt t p i`. -/
theorem typePrefixCount_eq_ite_remainingBinReqInt {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) (p : List (CompositeSymbol k)) :
    typePrefixCount n t p =
      if ∀ i : Fin (k + 1), 0 ≤ remainingBinReqInt t p i then
        ((n - p.length).factorial / ∏ i : Fin (k + 1), (remainingBinReq t p i).factorial) *
          ∏ i : Fin (k + 1), (probabilityBin k i).card ^ (remainingBinReq t p i)
      else 0 := by
  simp only [remainingBinReqInt_nonneg_iff, remainingBinReq_apply]
  exact typePrefixCount_eq_ite ht p

/-- If $t_i < c_i(p)$ for any probability bin $i$, then $N_{\mathbf{t}}(p) = 0$. -/
theorem typePrefixCount_eq_zero_of_lt {k n : ℕ} (t : Fin (k + 1) → ℕ)
    (p : List (CompositeSymbol k)) {i : Fin (k + 1)} (hi : t i < prefixBinCount p i) :
    typePrefixCount n t p = 0 := by
  rw [typePrefixCount_eq_multinomialPrefixCount, multinomialPrefixCount_def, ite_eq_right_iff]
  rintro ⟨hle, _⟩; exact (Nat.not_le_of_gt hi (hle i)).elim

/-- The finite set of valid global-GC length-$n$ sequences in $\mathcal{V}_{\text{global-GC}}$ that
extend prefix $p$. -/
noncomputable def validPrefixExtensions (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) : Finset (Fin n → CompositeSymbol k) :=
  (validGlobalGCSeqs k n α β ε).filter (fun S ↦ p <+: List.ofFn S)

/-- Definitional formula for `validPrefixExtensions`. -/
theorem validPrefixExtensions_def (k n : ℕ) (α β ε : ℝ) (p : List (CompositeSymbol k)) :
    validPrefixExtensions k n α β ε p =
      (validGlobalGCSeqs k n α β ε).filter (fun S ↦ p <+: List.ofFn S) := by rfl

@[simp]
theorem mem_validPrefixExtensions {k n : ℕ} {α β ε : ℝ} {p : List (CompositeSymbol k)}
    {S : Fin n → CompositeSymbol k} :
    S ∈ validPrefixExtensions k n α β ε p ↔
      S ∈ validGlobalGCSeqs k n α β ε ∧ p <+: List.ofFn S := by
  simp [validPrefixExtensions_def]

/-- The valid prefix extensions of $p$ decompose as the disjoint union of the per-type prefix
extensions `typePrefixExtensions n t p` over all $\mathbf{t} \in \mathcal{P}_\epsilon$. -/
theorem validPrefixExtensions_eq_biUnion_typePrefixExtensions (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) :
    validPrefixExtensions k n α β ε p =
      (allowedTypeSet k n α β ε).biUnion (fun t ↦ typePrefixExtensions n t p) := by
  rw [validPrefixExtensions_def, validGlobalGCSeqs_eq_biUnion_typeClass, Finset.filter_biUnion]
  rfl

/-- The unified prefix-completion count $N(\tilde{\mathbf{S}})$, defined as the total number of
valid length-$n$ codewords in $\mathcal{V}_{\text{global-GC}}$ that extend prefix $p$. -/
noncomputable def unifiedPrefixCount (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) : ℕ :=
  (validPrefixExtensions k n α β ε p).card

/-- Definitional formula for `unifiedPrefixCount`. -/
theorem unifiedPrefixCount_def (k n : ℕ) (α β ε : ℝ) (p : List (CompositeSymbol k)) :
    unifiedPrefixCount k n α β ε p = (validPrefixExtensions k n α β ε p).card := by rfl

/-- **Proposition 17, Part 2 (Unified Prefix-Completion Count, Equation 13)**: The total number of
valid length-$n$ composite sequences extending prefix $p$ is the sum over all allowed types
$\mathbf{t} \in \mathcal{P}_\epsilon$ of the per-type continuation counts $N_{\mathbf{t}}(p)$. -/
theorem unifiedPrefixCount_eq_sum_typePrefixCount (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) :
    unifiedPrefixCount k n α β ε p =
      ∑ t ∈ allowedTypeSet k n α β ε, typePrefixCount n t p := by
  rw [unifiedPrefixCount_def, validPrefixExtensions_eq_biUnion_typePrefixExtensions,
    Finset.card_biUnion]
  · rfl
  · intro t₁ _ t₂ _ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (disjoint_typeClass hne)

/-- **Proposition 17 (Combined Closed-Form Unified Prefix-Completion Count)**: For any prefix
$p \in \mathcal{A}_k^\ell$, $N(p)$ equals the sum over $\mathbf{t} \in \mathcal{P}_\epsilon$ of
the closed-form multinomial continuation counts (Equation 13 & Equation 14). -/
theorem unifiedPrefixCount_eq_sum_ite (k n : ℕ) (α β ε : ℝ) (p : List (CompositeSymbol k)) :
    unifiedPrefixCount k n α β ε p =
      ∑ t ∈ allowedTypeSet k n α β ε,
        if ∀ i : Fin (k + 1), prefixBinCount p i ≤ t i then
          ((n - p.length).factorial /
              ∏ i : Fin (k + 1), (t i - prefixBinCount p i).factorial) *
            ∏ i : Fin (k + 1), (probabilityBin k i).card ^ (t i - prefixBinCount p i)
        else 0 := by
  rw [unifiedPrefixCount_eq_sum_typePrefixCount]
  exact Finset.sum_congr rfl fun t ht ↦ typePrefixCount_eq_ite (mem_allowedTypeSet.mp ht).1 p

/-! ### 3. Prefix-Tree Flow Conservation and Conditional Branching Probabilities -/

/-- The valid extensions of `[]` are all valid codewords in $\mathcal{V}_{\text{global-GC}}$. -/
@[simp]
theorem validPrefixExtensions_nil (k n : ℕ) (α β ε : ℝ) :
    validPrefixExtensions k n α β ε [] = validGlobalGCSeqs k n α β ε := by ext S; simp

/-- At the root prefix `[]`, $N(\emptyset) = |\mathcal{V}_{\text{global-GC}}|$. -/
@[simp]
theorem unifiedPrefixCount_nil (k n : ℕ) (α β ε : ℝ) :
    unifiedPrefixCount k n α β ε [] = (validGlobalGCSeqs k n α β ε).card := by
  simp [unifiedPrefixCount_def]

/-- If $|p| > n$, no length-$n$ sequence can extend $p$. -/
theorem validPrefixExtensions_eq_empty_of_length_gt (k n : ℕ) (α β ε : ℝ)
    {p : List (CompositeSymbol k)} (h : n < p.length) :
    validPrefixExtensions k n α β ε p = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
  have hle := (mem_validPrefixExtensions.mp hS).2.length_le
  simp only [List.length_ofFn] at hle; omega

/-- If $|p| > n$, the unified prefix-completion count vanishes: $N(p) = 0$. -/
theorem unifiedPrefixCount_eq_zero_of_length_gt (k n : ℕ) (α β ε : ℝ)
    {p : List (CompositeSymbol k)} (h : n < p.length) :
    unifiedPrefixCount k n α β ε p = 0 := by
  rw [unifiedPrefixCount_def, validPrefixExtensions_eq_empty_of_length_gt k n α β ε h,
    Finset.card_empty]

/-- For a complete valid codeword $\mathbf{S} \in \mathcal{V}_{\text{global-GC}}$, the only valid
length-$n$ extension of `List.ofFn S` is $\mathbf{S}$ itself. -/
theorem validPrefixExtensions_ofFn_of_mem {k n : ℕ} {α β ε : ℝ}
    {S : Fin n → CompositeSymbol k} (hS : S ∈ validGlobalGCSeqs k n α β ε) :
    validPrefixExtensions k n α β ε (List.ofFn S) = {S} := by
  ext S'
  simp only [mem_validPrefixExtensions, isPrefix_ofFn_iff_eq, Finset.mem_singleton]
  exact ⟨fun ⟨_, hEq⟩ ↦ hEq.symm, fun hEq ↦ hEq.symm ▸ ⟨hS, rfl⟩⟩

/-- For a complete valid codeword $\mathbf{S} \in \mathcal{V}_{\text{global-GC}}$,
$N(\mathbf{S}) = 1$. -/
theorem unifiedPrefixCount_ofFn_of_mem {k n : ℕ} {α β ε : ℝ}
    {S : Fin n → CompositeSymbol k} (hS : S ∈ validGlobalGCSeqs k n α β ε) :
    unifiedPrefixCount k n α β ε (List.ofFn S) = 1 := by
  rw [unifiedPrefixCount_def, validPrefixExtensions_ofFn_of_mem hS, Finset.card_singleton]

/-- For an invalid length-$n$ sequence $\mathbf{S} \notin \mathcal{V}_{\text{global-GC}}$,
$N(\mathbf{S}) = 0$. -/
theorem unifiedPrefixCount_ofFn_of_notMem {k n : ℕ} {α β ε : ℝ}
    {S : Fin n → CompositeSymbol k} (hS : S ∉ validGlobalGCSeqs k n α β ε) :
    unifiedPrefixCount k n α β ε (List.ofFn S) = 0 := by
  rw [unifiedPrefixCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S' hS'; rw [mem_validPrefixExtensions, isPrefix_ofFn_iff_eq] at hS'
  exact hS (hS'.2.symm ▸ hS'.1)

/-- For any length-$n$ sequence $\mathbf{S}$, $N(\mathbf{S}) > 0$ iff
$\mathbf{S} \in \mathcal{V}_{\text{global-GC}}$. -/
theorem unifiedPrefixCount_ofFn_pos_iff {k n : ℕ} {α β ε : ℝ}
    (S : Fin n → CompositeSymbol k) :
    0 < unifiedPrefixCount k n α β ε (List.ofFn S) ↔ S ∈ validGlobalGCSeqs k n α β ε := by
  by_cases hS : S ∈ validGlobalGCSeqs k n α β ε
  · rw [unifiedPrefixCount_ofFn_of_mem hS]; exact ⟨fun _ ↦ hS, fun _ ↦ Nat.one_pos⟩
  · rw [unifiedPrefixCount_ofFn_of_notMem hS]
    exact ⟨fun h ↦ (Nat.lt_irrefl 0 h).elim, fun h ↦ (hS h).elim⟩

/-- A one-step extension `p ++ [a]` (with $|p| < n$) is a prefix of `List.ofFn S` iff $p$ is
a prefix of `List.ofFn S` and the next symbol $S_{|p|}$ equals $a$. -/
theorem isPrefix_append_singleton_ofFn_iff {k n : ℕ} {p : List (CompositeSymbol k)}
    (hℓ : p.length < n) (a : CompositeSymbol k) (S : Fin n → CompositeSymbol k) :
    p ++ [a] <+: List.ofFn S ↔ p <+: List.ofFn S ∧ S ⟨p.length, hℓ⟩ = a := by
  constructor
  · intro h
    refine ⟨(List.prefix_append p [a]).trans h, ?_⟩
    simpa using (h.getElem (i := p.length) (by simp)).symm
  · rintro ⟨hp, rfl⟩
    rw [List.prefix_iff_eq_take] at hp ⊢
    simp only [List.length_append, List.length_singleton]
    have hlt : p.length < (List.ofFn S).length := by simpa using hℓ
    rw [List.take_add_one, ← hp]; simp [List.getElem?_eq_getElem hlt]

/-- For distinct candidate symbols $a_1 \ne a_2$, the sets of valid extensions of $p ++ [a_1]$ and
$p ++ [a_2]$ are disjoint. -/
theorem disjoint_validPrefixExtensions_append_singleton (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) {a₁ a₂ : CompositeSymbol k} (hne : a₁ ≠ a₂) :
    Disjoint (validPrefixExtensions k n α β ε (p ++ [a₁]))
      (validPrefixExtensions k n α β ε (p ++ [a₂])) := by
  rw [Finset.disjoint_left]; intro S h₁ h₂
  rw [mem_validPrefixExtensions] at h₁ h₂
  have hlen : p.length < n := by
    have hle := h₁.2.length_le
    simp only [List.length_append, List.length_singleton, List.length_ofFn] at hle; omega
  rw [isPrefix_append_singleton_ofFn_iff hlen] at h₁ h₂
  exact hne (h₁.2.2.symm.trans h₂.2.2)

/-- For any prefix $p$ with $|p| < n$, the valid extensions of $p$ partition into the valid
extensions of $p ++ [a]$ over $a \in \mathcal{A}_k$. -/
theorem biUnion_validPrefixExtensions_append_singleton (k n : ℕ) (α β ε : ℝ)
    {p : List (CompositeSymbol k)} (hℓ : p.length < n) :
    (compositeAlphabet k).biUnion (fun a ↦ validPrefixExtensions k n α β ε (p ++ [a])) =
      validPrefixExtensions k n α β ε p := by
  ext S
  simp only [Finset.mem_biUnion, mem_compositeAlphabet, true_and, mem_validPrefixExtensions,
    isPrefix_append_singleton_ofFn_iff hℓ]
  exact ⟨fun ⟨a, hS, hp, _⟩ ↦ ⟨hS, hp⟩, fun ⟨hS, hp⟩ ↦ ⟨S ⟨p.length, hℓ⟩, hS, hp, rfl⟩⟩

/-- **Prefix-tree flow conservation**: For any prefix $p$ of length $|p| < n$,
$N(p) = \sum_{a \in \mathcal{A}_k} N(p a)$. -/
theorem unifiedPrefixCount_eq_sum_snoc (k n : ℕ) (α β ε : ℝ)
    {p : List (CompositeSymbol k)} (hℓ : p.length < n) :
    unifiedPrefixCount k n α β ε p =
      ∑ a ∈ compositeAlphabet k, unifiedPrefixCount k n α β ε (p ++ [a]) := by
  rw [unifiedPrefixCount_def, ← biUnion_validPrefixExtensions_append_singleton k n α β ε hℓ,
    Finset.card_biUnion]
  · rfl
  · intro a₁ _ a₂ _ hne
    exact disjoint_validPrefixExtensions_append_singleton k n α β ε p hne

/-- The conditional branching probability $P(a \mid \tilde{\mathbf{S}}) =
N(\tilde{\mathbf{S}}a) / N(\tilde{\mathbf{S}})$ that a valid sequence extending prefix $p$
continues with symbol $a \in \mathcal{A}_k$. -/
noncomputable def branchingProb (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) (a : CompositeSymbol k) : ℝ :=
  (unifiedPrefixCount k n α β ε (p ++ [a]) : ℝ) / (unifiedPrefixCount k n α β ε p : ℝ)

/-- Definitional formula for `branchingProb`. -/
theorem branchingProb_def (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) (a : CompositeSymbol k) :
    branchingProb k n α β ε p a =
      (unifiedPrefixCount k n α β ε (p ++ [a]) : ℝ) /
        (unifiedPrefixCount k n α β ε p : ℝ) := by rfl

/-- The conditional branching probability $P(a \mid p)$ is always nonnegative. -/
theorem branchingProb_nonneg (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) (a : CompositeSymbol k) :
    0 ≤ branchingProb k n α β ε p a := by
  rw [branchingProb_def]; positivity

/-- For any prefix $p$ of length $|p| < n$, $P(a \mid p) \le 1$. -/
theorem branchingProb_le_one (k n : ℕ) (α β ε : ℝ)
    {p : List (CompositeSymbol k)} (hℓ : p.length < n) (a : CompositeSymbol k) :
    branchingProb k n α β ε p a ≤ 1 := by
  rw [branchingProb_def]
  rcases Nat.eq_zero_or_pos (unifiedPrefixCount k n α β ε p) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (by
      rw [unifiedPrefixCount_eq_sum_snoc k n α β ε hℓ]
      exact Finset.single_le_sum (f := fun b ↦ unifiedPrefixCount k n α β ε (p ++ [b]))
        (fun _ _ ↦ Nat.zero_le _) (mem_compositeAlphabet a))

/-- For any prefix $p$ of length $|p| < n$ with $N(p) > 0$, the conditional branching probabilities
$P(a \mid p)$ sum to $1$ over $a \in \mathcal{A}_k$. -/
theorem sum_branchingProb_eq_one (k n : ℕ) (α β ε : ℝ)
    {p : List (CompositeSymbol k)} (hℓ : p.length < n)
    (hpos : 0 < unifiedPrefixCount k n α β ε p) :
    ∑ a ∈ compositeAlphabet k, branchingProb k n α β ε p a = 1 := by
  simp only [branchingProb_def, ← Finset.sum_div]
  have hsum : (∑ a ∈ compositeAlphabet k, (unifiedPrefixCount k n α β ε (p ++ [a]) : ℝ)) =
      (unifiedPrefixCount k n α β ε p : ℝ) := by
    exact_mod_cast (unifiedPrefixCount_eq_sum_snoc k n α β ε hℓ).symm
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hpos.ne')]

end Papers.arxiv_2610_09998
end
