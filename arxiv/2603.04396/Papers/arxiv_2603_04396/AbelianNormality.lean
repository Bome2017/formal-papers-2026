module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Abelian-normal decimal
   expansions", arXiv:2603.04396 (v2), https://arxiv.org/abs/2603.04396. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Bifix
public import Papers.arxiv_2603_04396.PillaiBridge

/-!
# Permutation-Class Counts, Abelian Block Counts, and Abelian Normality

Formalization of Section 1 (`PureAbelianV446.tex`, lines 66–136) for John M. Campbell,
*Abelian-normal decimal expansions* (`arXiv:2603.04396v2`), scoped inside
`Papers.arxiv_2603_04396` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Permutation equivalence classes and pure multinomial sizes**: `permFinset` (`[E]_~`) and
   `pureWeight` (`|[E]_~|`), with
   `(∏ c : α, (E.count c).factorial) * pureWeight E = E.length.factorial`.
2. **Word occurrence and abelian word counts**: `wordOccCount` (bridged to `Nat.subwordCount`),
   `abelianWordCount`, `abelianWordCount_eq_sum_permFinset`, horizon monotonicity, and
   bounded-increment estimates.
3. **Digit-block and abelian block counts**: `digitBlockCount` (`A_{E, B}`), `abelianBlockCount`
   (`B_{E, B}`), the Pillai bridge `isNormalInBase_of_isNormalWordSeq`, and
   `isNormalInBase_iff_tendsto_digitBlockCount`.
4. **Champernowne base-`10` digit stream and constant**: `c10Digits` and `c10Const` built on
   `Nat.champernowneSeq 10` and `Real.ofDigits`, verifying `Real.IsNormalInBase 10` and the
   50-digit prefix display `champernowneDisplay50` (`A_{12}(C_{10}, 50) = 3`,
   `B_{12}(C_{10}, 50) = 5`).
5. **Abelian normality (Definition 2)**: `IsAbelianNormal` on infinite words and
   `IsAbelianNormalInBase` on positive reals, proofs that normal sequences and base-`B` normal
   positive reals are abelian-normal, and abelian normality of `c10Const`.
-/

public section

namespace Papers.arxiv_2603_04396

open List Real PaperLib

/-! ### 1. Permutation Equivalence Classes and Pure Multinomial Weights -/

section PermFinsetAndPureWeight

variable {α : Type*} [DecidableEq α]

/-- The `Finset` of all distinct permutations of a finite word `E : List α`. -/
@[expose]
def permFinset (E : List α) : Finset (List α) := E.permutations.toFinset

/-- Definitional expansion of `permFinset`. -/
theorem permFinset_def (E : List α) : permFinset E = E.permutations.toFinset := rfl

/-- A word `u` belongs to `permFinset E` if and only if `u.Perm E`. -/
@[simp, grind =]
theorem mem_permFinset {u E : List α} : u ∈ permFinset E ↔ u.Perm E := by
  rw [permFinset_def, List.mem_toFinset, List.mem_permutations]

/-- Every word belongs to its own `permFinset`. -/
theorem self_mem_permFinset (E : List α) : E ∈ permFinset E :=
  mem_permFinset.mpr (List.Perm.refl E)

/-- `permFinset E` is always nonempty. -/
theorem permFinset_nonempty (E : List α) : (permFinset E).Nonempty := ⟨E, self_mem_permFinset E⟩

@[simp]
theorem permFinset_nil : permFinset ([] : List α) = {[]} := by ext u; simp

@[simp]
theorem permFinset_singleton (a : α) : permFinset ([a] : List α) = {[a]} := by ext u; simp

/-- Permutation-equivalent words have identical `permFinset`s. -/
theorem permFinset_eq_of_perm {E₁ E₂ : List α} (h : E₁.Perm E₂) :
    permFinset E₁ = permFinset E₂ := by
  ext u
  rw [mem_permFinset, mem_permFinset]
  exact ⟨fun hu ↦ hu.trans h, fun hu ↦ hu.trans h.symm⟩

/-- Every element of `permFinset E` has the same length as `E`. -/
theorem length_eq_of_mem_permFinset {u E : List α} (hu : u ∈ permFinset E) :
    u.length = E.length :=
  (mem_permFinset.mp hu).length_eq

/-- Number of distinct permutations `|[E]_~|` of a finite word `E`. -/
@[expose]
def pureWeight (E : List α) : ℕ := (permFinset E).card

/-- Definitional expansion of `pureWeight`. -/
theorem pureWeight_def (E : List α) : pureWeight E = (permFinset E).card := rfl

@[simp]
theorem pureWeight_nil : pureWeight ([] : List α) = 1 := by
  rw [pureWeight_def, permFinset_nil, Finset.card_singleton]

@[simp]
theorem pureWeight_singleton (a : α) : pureWeight ([a] : List α) = 1 := by
  rw [pureWeight_def, permFinset_singleton, Finset.card_singleton]

/-- Every finite word `E` has strictly positive `pureWeight`. -/
theorem pureWeight_pos (E : List α) : 0 < pureWeight E := (permFinset_nonempty E).card_pos

/-- Permutation-equivalent words have equal `pureWeight`. -/
theorem pureWeight_eq_of_perm {E₁ E₂ : List α} (h : E₁.Perm E₂) :
    pureWeight E₁ = pureWeight E₂ := by
  rw [pureWeight_def, pureWeight_def, permFinset_eq_of_perm h]

private lemma pureWeight_eq_sum_erase {E : List α} (hE : E ≠ []) :
    pureWeight E = ∑ c ∈ E.toFinset, pureWeight (E.erase c) := by
  have hpart :
      permFinset E =
        E.toFinset.biUnion fun c ↦
          (permFinset (E.erase c)).map ⟨List.cons c, List.cons_injective⟩ := by
    ext u
    simp only [mem_permFinset, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hu
      rcases u with _ | ⟨c, u'⟩
      · exact False.elim (hE (List.perm_nil.mp hu.symm))
      · have hc : c ∈ E := hu.subset (List.mem_cons_self ..)
        exact ⟨c, hc, u', (List.perm_cons c).mp (hu.trans (List.perm_cons_erase hc)), rfl⟩
    · rintro ⟨c, hc, u', hu', rfl⟩
      exact ((List.perm_cons c).mpr hu').trans (List.perm_cons_erase hc).symm
  have hdisj :
      (E.toFinset : Set α).PairwiseDisjoint fun c ↦
        (permFinset (E.erase c)).map ⟨List.cons c, List.cons_injective⟩ := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    rcases Finset.mem_map.mp hu₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_map.mp hu₂ with ⟨v₂, _, heq⟩
    exact hne (List.cons.inj heq).1.symm
  rw [pureWeight_def, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.card_map, pureWeight_def]

private lemma prod_factorial_count_eq_mul_erase [Fintype α] {E : List α} {c : α} (hc : c ∈ E) :
    ∏ a : α, (E.count a).factorial =
      E.count c * ∏ a : α, ((E.erase c).count a).factorial := by
  have hpos : 0 < E.count c := List.count_pos_iff.mpr hc
  have hc_univ : c ∈ (Finset.univ : Finset α) := Finset.mem_univ c
  rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ (E.count a).factorial) hc_univ,
    ← Finset.mul_prod_erase Finset.univ (fun a ↦ ((E.erase c).count a).factorial) hc_univ]
  have hfac : (E.count c).factorial = E.count c * ((E.erase c).count c).factorial := by
    rw [List.count_erase_self]
    conv_lhs => rw [show E.count c = (E.count c - 1) + 1 by omega, Nat.factorial_succ]
    congr 1; omega
  have herase :
      ∏ a ∈ Finset.univ.erase c, (E.count a).factorial =
        ∏ a ∈ Finset.univ.erase c, ((E.erase c).count a).factorial :=
    Finset.prod_congr rfl fun a ha ↦ by rw [List.count_erase_of_ne (Finset.ne_of_mem_erase ha)]
  rw [hfac, herase, mul_assoc]

/-- Multinomial product identity (`\eqref{equivalenceclasssize}`): multiplying `pureWeight E`
by `∏ c : α, (E.count c).factorial` equals `E.length.factorial`. -/
theorem prod_factorial_count_mul_pureWeight [Fintype α] (E : List α) :
    (∏ c : α, (E.count c).factorial) * pureWeight E = E.length.factorial := by
  suffices ∀ n : ℕ, ∀ L : List α, L.length = n →
      (∏ c : α, (L.count c).factorial) * pureWeight L = n.factorial from
    this E.length E rfl
  intro n
  induction n with
  | zero => intro L hL; rw [List.length_eq_zero_iff.mp hL]; simp
  | succ n ih =>
    intro L hL
    have hne : L ≠ [] := by intro hnil; simp [hnil] at hL
    rw [pureWeight_eq_sum_erase hne, Finset.mul_sum]
    have hterm :
        ∀ c ∈ L.toFinset,
          (∏ a : α, (L.count a).factorial) * pureWeight (L.erase c) =
            L.count c * n.factorial := by
      intro c hc
      have hc_mem : c ∈ L := List.mem_toFinset.mp hc
      have hlen_er : (L.erase c).length = n := by
        rw [List.length_erase_of_mem hc_mem, hL, Nat.add_sub_cancel]
      rw [prod_factorial_count_eq_mul_erase hc_mem, mul_assoc, ih (L.erase c) hlen_er]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, List.sum_toFinset_count_eq_length, hL,
      Nat.factorial_succ]

/-- Explicit multinomial quotient formula (`\eqref{equivalenceclasssize}`):
`pureWeight E = E.length.factorial / ∏ c : α, (E.count c).factorial`. -/
theorem pureWeight_eq_factorial_div_prod [Fintype α] (E : List α) :
    pureWeight E = E.length.factorial / ∏ c : α, (E.count c).factorial := by
  have hpos : 0 < ∏ c : α, (E.count c).factorial :=
    Finset.prod_pos fun c _ ↦ Nat.factorial_pos (E.count c)
  rw [← prod_factorial_count_mul_pureWeight E, Nat.mul_div_right _ hpos]

end PermFinsetAndPureWeight

/-! ### 2. Word Occurrence Counts and Abelian Word Counts -/

section AbelianWordCount

variable {α : Type*} [DecidableEq α]

/-- Number of overlapping occurrences of `u` inside a finite word `w` (`w.length` when `u = []`).
-/
@[expose]
def wordOccCount (u w : List α) : ℕ :=
  ((Finset.range w.length).filter fun i ↦ i + u.length ≤ w.length ∧
    (w.drop i).take u.length = u).card

/-- Definitional expansion of `wordOccCount`. -/
theorem wordOccCount_def (u w : List α) :
    wordOccCount u w =
      ((Finset.range w.length).filter
        fun i ↦ i + u.length ≤ w.length ∧ (w.drop i).take u.length = u).card := rfl

@[simp, grind =]
theorem wordOccCount_nil_right (u : List α) : wordOccCount u [] = 0 := by
  simp [wordOccCount_def]

/-- For a singleton `[a]`, `wordOccCount [a] w` equals `w.count a`. -/
@[simp]
theorem wordOccCount_singleton (a : α) (w : List α) : wordOccCount [a] w = w.count a := by
  rw [wordOccCount_def]
  simp only [List.length_singleton]
  induction w with
  | nil => simp
  | cons b w ih =>
    let f : ℕ → Prop := fun i ↦ i + 1 ≤ w.length + 1 ∧ ((b :: w).drop i).take 1 = [a]
    let g : ℕ → Prop := fun i ↦ i + 1 ≤ w.length ∧ (w.drop i).take 1 = [a]
    have hrange :
        Finset.range (w.length + 1) =
          insert 0 ((Finset.range w.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext i
      rcases i with _ | i <;> simp
    have h0not : 0 ∉ (Finset.range w.length).map ⟨Nat.succ, Nat.succ_injective⟩ := by simp
    have hf0 : f 0 ↔ b = a := by simp [f]
    have hfg : ∀ i : ℕ, f (i + 1) ↔ g i := fun i ↦ by simp [f, g]
    have hmap :
        ((Finset.range w.length).map ⟨Nat.succ, Nat.succ_injective⟩).filter f =
          ((Finset.range w.length).filter g).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext j
      rcases j with _ | j
      · simp
      · simp [hfg]
    have hshift :
        ((Finset.range (w.length + 1)).filter f).card =
          (if b = a then 1 else 0) + ((Finset.range w.length).filter g).card := by
      rw [hrange, Finset.filter_insert]
      by_cases hba : b = a
      · have hf0' : f 0 := hf0.mpr hba
        simp [hf0', hba, hmap, Finset.card_insert_of_notMem, add_comm]
      · have hf0' : ¬ f 0 := mt hf0.mp hba
        simp [hf0', hba, hmap]
    rw [List.length_cons]
    change ((Finset.range (w.length + 1)).filter f).card = (b :: w).count a
    rw [hshift, ih, List.count_cons, add_comm]
    by_cases hba : b = a <;> simp [hba, Ne.symm]

/-- For `1 ≤ u.length`, `wordOccCount u (List.infPrefix x n)` equals the `Finset.range`
occurrence count over `i < n + 1 - u.length`. -/
theorem wordOccCount_infPrefix_eq_card_filter {u : List α} (x : ℕ → α) (n : ℕ)
    (hu : 1 ≤ u.length) :
    wordOccCount u (List.infPrefix x n) =
      ((Finset.range (n + 1 - u.length)).filter
        fun i ↦ List.infSlice x i u.length = u).card := by
  rw [wordOccCount_def, List.length_infPrefix]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hik, htake⟩
    have hslice : ((List.infPrefix x n).drop i).take u.length = List.infSlice x i u.length := by
      rw [List.infPrefix_drop, List.infSlice_take, Nat.min_eq_left (by omega)]
    exact ⟨by omega, hslice ▸ htake⟩
  · rintro ⟨hi, hslice⟩
    have hik : i + u.length ≤ n := by omega
    have htake : ((List.infPrefix x n).drop i).take u.length = List.infSlice x i u.length := by
      rw [List.infPrefix_drop, List.infSlice_take, Nat.min_eq_left (by omega)]
    exact ⟨by omega, hik, htake.trans hslice⟩

/-- Bridge from `wordOccCount (List.ofFn w) (List.infPrefix x n)` (`1 ≤ k`) to
`Nat.subwordCount x w (n + 1 - k)`. -/
theorem wordOccCount_ofFn_infPrefix_eq_subwordCount {k : ℕ} (hk : 1 ≤ k) (w : Fin k → α)
    (x : ℕ → α) (n : ℕ) :
    wordOccCount (List.ofFn w) (List.infPrefix x n) =
      Nat.subwordCount x w (n + 1 - k) := by
  have hk' : 1 ≤ (List.ofFn w).length := by simpa only [List.length_ofFn] using hk
  rw [wordOccCount_infPrefix_eq_card_filter x n hk', List.length_ofFn, Nat.subwordCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  rw [List.infSlice_eq_ofFn, List.ofFn_inj, funext_iff]

/-- Number of occurrences (allowing overlaps) of `E` and of any permutation of `E` inside a finite
word `w` (`w.length` when `E = []`). -/
@[expose]
def abelianWordCount (E w : List α) : ℕ :=
  ((Finset.range w.length).filter
    fun i ↦ i + E.length ≤ w.length ∧ ((w.drop i).take E.length).Perm E).card

/-- Definitional expansion of `abelianWordCount`. -/
theorem abelianWordCount_def (E w : List α) :
    abelianWordCount E w =
      ((Finset.range w.length).filter
        fun i ↦ i + E.length ≤ w.length ∧ ((w.drop i).take E.length).Perm E).card := rfl

@[simp, grind =]
theorem abelianWordCount_nil_right (E : List α) : abelianWordCount E [] = 0 := by
  simp [abelianWordCount_def]

@[simp, grind =]
theorem abelianWordCount_nil (w : List α) : abelianWordCount [] w = w.length := by
  simp only [abelianWordCount_def, List.length_nil, add_zero, List.take_zero, List.Perm.refl,
    and_true]
  rw [Finset.filter_true_of_mem fun i hi ↦ (Finset.mem_range.mp hi).le, Finset.card_range]

/-- `abelianWordCount E w` never exceeds `w.length`. -/
theorem abelianWordCount_le_length (E w : List α) : abelianWordCount E w ≤ w.length :=
  (Finset.card_filter_le (Finset.range w.length) _).trans_eq (Finset.card_range w.length)

/-- Permutation-equivalent patterns have identical `abelianWordCount`. -/
theorem abelianWordCount_eq_of_perm {E₁ E₂ : List α} (h : E₁.Perm E₂) (w : List α) :
    abelianWordCount E₁ w = abelianWordCount E₂ w := by
  rw [abelianWordCount_def, abelianWordCount_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_range, h.length_eq]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hp ↦ hp.trans h, fun hp ↦ hp.trans h.symm⟩

/-- Exact decomposition of `abelianWordCount E w` as the sum of ordinary occurrence counts
`wordOccCount u w` over all distinct permutations `u ∈ permFinset E`. -/
theorem abelianWordCount_eq_sum_permFinset (E w : List α) :
    abelianWordCount E w = ∑ u ∈ permFinset E, wordOccCount u w := by
  let occ : List α → Finset ℕ := fun u ↦
    (Finset.range w.length).filter fun i ↦ i + u.length ≤ w.length ∧ (w.drop i).take u.length = u
  have hpart :
      ((Finset.range w.length).filter
          fun i ↦ i + E.length ≤ w.length ∧ ((w.drop i).take E.length).Perm E) =
        (permFinset E).biUnion occ := by
    ext i
    simp only [occ, Finset.mem_biUnion, mem_permFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hik, hperm⟩
      exact ⟨(w.drop i).take E.length, hperm, hi, by rwa [hperm.length_eq],
        by rw [hperm.length_eq]⟩
    · rintro ⟨u, hu, hi, hik, htake⟩
      rw [hu.length_eq] at hik htake
      exact ⟨hi, hik, htake ▸ hu⟩
  have hdisj : (permFinset E : Set (List α)).PairwiseDisjoint occ := by
    intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    simp only [occ, Finset.mem_filter] at hi₁ hi₂
    have hl₁ : u₁.length = E.length := (mem_permFinset.mp hu₁).length_eq
    have hl₂ : u₂.length = E.length := (mem_permFinset.mp hu₂).length_eq
    apply hne
    calc u₁ = (w.drop i).take E.length := by rw [← hl₁, hi₁.2.2]
      _ = u₂ := by rw [← hl₂, hi₂.2.2]
  rw [abelianWordCount_def, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [wordOccCount_def]

/-- For a singleton word `[a]`, `abelianWordCount [a] w` reduces to `w.count a`. -/
@[simp]
theorem abelianWordCount_singleton (a : α) (w : List α) :
    abelianWordCount [a] w = w.count a := by
  rw [abelianWordCount_eq_sum_permFinset, permFinset_singleton, Finset.sum_singleton,
    wordOccCount_singleton]

/-- For a nonempty pattern `E` (`1 ≤ E.length`), `abelianWordCount E (List.infPrefix x n)` counts
the starting indices `i < n + 1 - E.length` whose slice `List.infSlice x i E.length` is a
permutation of `E`. -/
theorem abelianWordCount_infPrefix_eq_card_filter {E : List α} (x : ℕ → α) (n : ℕ)
    (hE : 1 ≤ E.length) :
    abelianWordCount E (List.infPrefix x n) =
      ((Finset.range (n + 1 - E.length)).filter
        fun i ↦ (List.infSlice x i E.length).Perm E).card := by
  rw [abelianWordCount_def, List.length_infPrefix]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hik, hperm⟩
    have hslice : ((List.infPrefix x n).drop i).take E.length = List.infSlice x i E.length := by
      rw [List.infPrefix_drop, List.infSlice_take, Nat.min_eq_left (by omega)]
    exact ⟨by omega, hslice ▸ hperm⟩
  · rintro ⟨hi, hperm⟩
    have hik : i + E.length ≤ n := by omega
    have hslice : ((List.infPrefix x n).drop i).take E.length = List.infSlice x i E.length := by
      rw [List.infPrefix_drop, List.infSlice_take, Nat.min_eq_left (by omega)]
    exact ⟨by omega, hik, hslice.symm ▸ hperm⟩

/-- For a nonempty pattern `E` (`1 ≤ E.length`), `abelianWordCount E (List.infPrefix x n)` is at
most `n + 1 - E.length`. -/
theorem abelianWordCount_infPrefix_le_sub (E : List α) (x : ℕ → α) (n : ℕ)
    (hE : 1 ≤ E.length) :
    abelianWordCount E (List.infPrefix x n) ≤ n + 1 - E.length := by
  rw [abelianWordCount_infPrefix_eq_card_filter x n hE]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- `abelianWordCount E (List.infPrefix x ·)` is monotone in the prefix horizon. -/
theorem abelianWordCount_infPrefix_mono (E : List α) (x : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    abelianWordCount E (List.infPrefix x m) ≤ abelianWordCount E (List.infPrefix x n) := by
  rcases E with _ | ⟨a, es⟩
  · simp [hmn]
  · have hE : 1 ≤ (a :: es).length := by simp
    rw [abelianWordCount_infPrefix_eq_card_filter x m hE,
      abelianWordCount_infPrefix_eq_card_filter x n hE]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

/-- Extending a prefix horizon from `m` to `n ≥ m` increases `abelianWordCount E` by at most
`n - m` when `1 ≤ E.length`. -/
theorem abelianWordCount_infPrefix_sub_le {E : List α} (hE : 1 ≤ E.length) (x : ℕ → α)
    {m n : ℕ} (hmn : m ≤ n) :
    abelianWordCount E (List.infPrefix x n) - abelianWordCount E (List.infPrefix x m) ≤
      n - m := by
  rw [abelianWordCount_infPrefix_eq_card_filter x m hE,
    abelianWordCount_infPrefix_eq_card_filter x n hE]
  set A := m + 1 - E.length
  set B := n + 1 - E.length
  set P : ℕ → Prop := fun i ↦ (List.infSlice x i E.length).Perm E
  have hunion : Finset.range B = Finset.range A ∪ Finset.Ico A B := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint ((Finset.range A).filter P) ((Finset.Ico A B).filter P) := by
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi₁ hi₂; omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
  exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)

end AbelianWordCount

/-! ### 3. Digit-Block Counts, Abelian Block Counts, and Normality Bridges in `ℝ` -/

section DigitAndAbelianBlockCounts

/-- Number of occurrences `A_{E, B}(α, n)` (allowing overlaps) of a digit block `E : List (Fin B)`
within the first `n` post-radix greedy base-`B` digits of `Int.fract α`. -/
@[expose]
noncomputable def digitBlockCount (B : ℕ) [NeZero B] (E : List (Fin B)) (α : ℝ) (n : ℕ) : ℕ :=
  wordOccCount E (List.infPrefix (Real.digits (Int.fract α) B) n)

/-- Definitional expansion of `digitBlockCount`. -/
theorem digitBlockCount_def (B : ℕ) [NeZero B] (E : List (Fin B)) (α : ℝ) (n : ℕ) :
    digitBlockCount B E α n =
      wordOccCount E (List.infPrefix (Real.digits (Int.fract α) B) n) := rfl

@[simp, grind =]
theorem digitBlockCount_zero (B : ℕ) [NeZero B] (E : List (Fin B)) (α : ℝ) :
    digitBlockCount B E α 0 = 0 := by simp [digitBlockCount_def]

private lemma count_infPrefix_eq_card_filter {B : ℕ} (f : ℕ → Fin B) (d : Fin B) (n : ℕ) :
    (List.infPrefix f n).count d = ((Finset.range n).filter fun i ↦ f i = d).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.infPrefix_succ, List.count_append, List.count_singleton, ih,
      Finset.range_add_one, Finset.filter_insert]
    have hnot : n ∉ (Finset.range n).filter fun i ↦ f i = d :=
      fun h ↦ Nat.lt_irrefl n (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    by_cases hfd : f n = d
    · simp [hfd, Finset.card_insert_of_notMem hnot]
    · simp [hfd]

/-- For a single digit `d : Fin B`, `digitBlockCount B [d] α n` equals
`digitCount B α d n`. -/
@[simp]
theorem digitBlockCount_singleton (B : ℕ) [NeZero B] (d : Fin B) (α : ℝ) (n : ℕ) :
    digitBlockCount B [d] α n = digitCount B α (d : ℕ) n := by
  rw [digitBlockCount_def, wordOccCount_singleton, digitCount_eq_card_digits,
    count_infPrefix_eq_card_filter]

/-- Finite-horizon bridge between `digitBlockCount` on `List.ofFn w` (`1 ≤ k`) and
`Real.wordCount`: occurrences within the first `n` digits correspond to starting indices strictly
below `n + 1 - k`. -/
theorem digitBlockCount_ofFn_eq_wordCount {B : ℕ} [NeZero B] {k : ℕ} (hk : 1 ≤ k)
    (w : Fin k → Fin B) (α : ℝ) (n : ℕ) :
    digitBlockCount B (List.ofFn w) α n = wordCount B α w (n + 1 - k) := by
  have hk' : 1 ≤ (List.ofFn w).length := by simpa only [List.length_ofFn] using hk
  rw [digitBlockCount_def, wordOccCount_infPrefix_eq_card_filter _ n hk',
    List.length_ofFn, wordCount_eq_card_digits]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  rw [List.infSlice_eq_ofFn, List.ofFn_inj, funext_iff]

private lemma tendsto_add_sub_nat_div_nat (k : ℕ) (f : ℕ → ℕ) {L : ℝ}
    (h : Filter.Tendsto (fun N : ℕ ↦ (f N : ℝ) / (N : ℝ)) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun N : ℕ ↦ (f (N + 1 - k) : ℝ) / ((N + 1 - k : ℕ) : ℝ))
      Filter.atTop (nhds L) :=
  h.comp (Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M + k, fun _ hN ↦ by omega⟩)

private lemma tendsto_div_nat_of_add_sub {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℕ) {L : ℝ}
    (h : Filter.Tendsto (fun N : ℕ ↦ (f (N + 1 - k) : ℝ) / ((N + 1 - k : ℕ) : ℝ))
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun N : ℕ ↦ (f N : ℝ) / (N : ℝ)) Filter.atTop (nhds L) := by
  have hshift := h.comp (Filter.tendsto_add_atTop_nat (k - 1))
  refine hshift.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  dsimp only [Function.comp_def]
  rw [show N + (k - 1) + 1 - k = N by omega]

private lemma tendsto_div_add_sub_to_div_nat {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℕ) {L : ℝ}
    (h : Filter.Tendsto (fun N : ℕ ↦ (f (N + 1 - k) : ℝ) / ((N + 1 - k : ℕ) : ℝ))
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun N : ℕ ↦ (f (N + 1 - k) : ℝ) / (N : ℝ)) Filter.atTop (nhds L) := by
  have hratio :
      Filter.Tendsto (fun N : ℕ ↦ ((N + 1 - k : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) := by
    have hev : (fun N : ℕ ↦ ((N + 1 - k : ℕ) : ℝ) / (N : ℝ)) =ᶠ[Filter.atTop]
        fun N : ℕ ↦ 1 - ((k - 1 : ℕ) : ℝ) / (N : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop k] with N hN
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((N + 1 - k : ℕ) : ℝ) = (N : ℝ) - ((k - 1 : ℕ) : ℝ) := by
        have hk1 : k - 1 ≤ N := by omega
        rw [show N + 1 - k = N - (k - 1) by omega, Nat.cast_sub hk1]
      rw [hcast, sub_div, div_self hN_ne]
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hmul := h.mul hratio
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with N hN
  have hsub_ne : ((N + 1 - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_div_cancel₀ hsub_ne]

/-- Base-`B` normality implies the overlapping block-frequency limit
`digitBlockCount B E α n / n → 1 / B ^ E.length` for every nonempty block `E`. -/
theorem tendsto_digitBlockCount_div_of_isNormalInBase {B : ℕ} [NeZero B] {α : ℝ}
    (hα : Real.IsNormalInBase B α) {E : List (Fin B)} (hE : E ≠ []) :
    Filter.Tendsto (fun n : ℕ ↦ (digitBlockCount B E α n : ℝ) / (n : ℝ)) Filter.atTop
      (nhds (1 / (B : ℝ) ^ E.length)) := by
  have hlen : 1 ≤ E.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hE)
  let w : Fin E.length → Fin B := fun t ↦ E[t]
  have hw : List.ofFn w = E := List.ofFn_getElem
  have hlim := tendsto_div_add_sub_to_div_nat hlen (wordCount B α w)
    (tendsto_add_sub_nat_div_nat E.length (wordCount B α w) (hα.tendsto_wordCount_div w))
  refine hlim.congr fun n ↦ ?_
  rw [← digitBlockCount_ofFn_eq_wordCount hlen w α n, hw]

/-- Characterization of `Real.IsNormalInBase B α` (`1 < B`) by asymptotic occurrence frequencies
`digitBlockCount B E α n / n → 1 / B ^ E.length` for all nonempty digit blocks `E`. -/
theorem isNormalInBase_iff_tendsto_digitBlockCount {B : ℕ} [NeZero B] (hB : 1 < B) {α : ℝ} :
    Real.IsNormalInBase B α ↔
      ∀ E : List (Fin B), E ≠ [] →
        Filter.Tendsto (fun n : ℕ ↦ (digitBlockCount B E α n : ℝ) / (n : ℝ)) Filter.atTop
          (nhds (1 / (B : ℝ) ^ E.length)) := by
  constructor
  · intro h E hE
    exact tendsto_digitBlockCount_div_of_isNormalInBase h hE
  · intro h
    rw [isNormalInBase_iff_isNormalWordSeq hB, Nat.isNormalWordSeq_iff]
    intro k hk w
    have hne : List.ofFn w ≠ [] := by simp [Nat.pos_iff_ne_zero.mp hk]
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (wordCount B α w (n + 1 - k) : ℝ) / (n : ℝ))
        Filter.atTop (nhds ((B : ℝ)⁻¹ ^ k)) := by
      simpa only [List.length_ofFn, one_div, ← inv_pow] using
        (h (List.ofFn w) hne).congr fun n ↦ by
          rw [digitBlockCount_ofFn_eq_wordCount hk w α n]
    have hshift := hlim.comp (Filter.tendsto_add_atTop_nat (k - 1))
    have hratio : Filter.Tendsto (fun N : ℕ ↦ ((N + (k - 1) : ℕ) : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1) := by
      have hev : (fun N : ℕ ↦ ((N + (k - 1) : ℕ) : ℝ) / (N : ℝ)) =ᶠ[Filter.atTop]
          fun N : ℕ ↦ 1 + ((k - 1 : ℕ) : ℝ) / (N : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_add, add_div, div_self hN_ne]
      refine Filter.Tendsto.congr' hev.symm ?_
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hmul := hshift.mul hratio
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNk_ne : ((N + (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_def]
    rw [show N + (k - 1) + 1 - k = N by omega, div_mul_div_cancel₀ hNk_ne,
      wordCount_eq_card_digits, Nat.subwordCount_def]

/-- Number of occurrences `B_{E, B}(α, n)` (allowing overlaps) of `E` and any permutation of `E`
within the first `n` post-radix greedy base-`B` digits of `Int.fract α`
(`PureAbelianV446.tex`, Definition 1). -/
@[expose]
noncomputable def abelianBlockCount (B : ℕ) [NeZero B] (E : List (Fin B)) (α : ℝ) (n : ℕ) : ℕ :=
  abelianWordCount E (List.infPrefix (Real.digits (Int.fract α) B) n)

/-- Definitional expansion of `abelianBlockCount`. -/
theorem abelianBlockCount_def (B : ℕ) [NeZero B] (E : List (Fin B)) (α : ℝ) (n : ℕ) :
    abelianBlockCount B E α n =
      abelianWordCount E (List.infPrefix (Real.digits (Int.fract α) B) n) := rfl

@[simp, grind =]
theorem abelianBlockCount_zero (B : ℕ) [NeZero B] (E : List (Fin B)) (α : ℝ) :
    abelianBlockCount B E α 0 = 0 := by simp [abelianBlockCount_def]

@[simp]
theorem abelianBlockCount_singleton (B : ℕ) [NeZero B] (d : Fin B) (α : ℝ) (n : ℕ) :
    abelianBlockCount B [d] α n = digitCount B α (d : ℕ) n := by
  rw [abelianBlockCount_def, abelianWordCount_singleton, digitCount_eq_card_digits,
    count_infPrefix_eq_card_filter]

/-- Permutation-equivalent digit blocks have identical `abelianBlockCount`. -/
theorem abelianBlockCount_eq_of_perm {B : ℕ} [NeZero B] {E₁ E₂ : List (Fin B)}
    (h : E₁.Perm E₂) (α : ℝ) (n : ℕ) :
    abelianBlockCount B E₁ α n = abelianBlockCount B E₂ α n := by
  rw [abelianBlockCount_def, abelianBlockCount_def, abelianWordCount_eq_of_perm h]

/-- `abelianBlockCount B E α n` equals the sum of `digitBlockCount B u α n` over all distinct
permutations `u ∈ permFinset E`. -/
theorem abelianBlockCount_eq_sum_permFinset (B : ℕ) [NeZero B] (E : List (Fin B)) (α : ℝ)
    (n : ℕ) :
    abelianBlockCount B E α n = ∑ u ∈ permFinset E, digitBlockCount B u α n := by
  rw [abelianBlockCount_def, abelianWordCount_eq_sum_permFinset]
  rfl

end DigitAndAbelianBlockCounts

/-! ### 4. Champernowne Base-`10` Stream `c10Digits`, Constant `c10Const`, and 50-Digit Prefix -/

section ChampernowneBase10

/-- Post-decimal base-`10` digit stream of Champernowne's constant `C₁₀`, obtained by
concatenating the canonical MSB-first decimal expansions of `1, 2, 3, …`. -/
@[expose]
def c10Digits (i : ℕ) : Fin 10 := Nat.champernowneSeq 10 (by decide) i

/-- Unapplied definitional expansion of `c10Digits`. -/
theorem c10Digits_def : c10Digits = Nat.champernowneSeq 10 (by decide) := rfl

/-- Pointwise evaluation of `c10Digits`. -/
@[simp]
theorem c10Digits_apply (i : ℕ) : c10Digits i = Nat.champernowneSeq 10 (by decide) i := rfl

/-- Champernowne's base-`10` digit stream `c10Digits` satisfies `Nat.IsNormalWordSeq`. -/
theorem isNormalWordSeq_c10Digits : Nat.IsNormalWordSeq c10Digits := by
  rw [c10Digits_def]
  exact Nat.isNormalWordSeq_champernowneSeq (by decide)

/-- `c10Digits` is a proper base-`10` greedy digit expansion (infinitely many digits `< 9`). -/
theorem isProperDigits_c10Digits : Real.IsProperDigits c10Digits := by
  rw [isProperDigits_iff]
  intro N
  obtain ⟨i, hi, h0⟩ :=
    Nat.exists_ge_subword_champernowneSeq (b := 10) (by decide) (fun _ : Fin 1 ↦ (0 : Fin 10)) N
  refine ⟨i, hi, ?_⟩
  have hval : (c10Digits i : ℕ) = 0 := congrArg Fin.val (h0 0)
  omega

/-- The first `50` post-decimal base-`10` digits of Champernowne's constant `C₁₀`, formed by
concatenating `1, 2, …, 29` followed by the leading digit `3` of `30` (`\eqref{displayC10}`). -/
@[expose]
def champernowneDisplay50 : List (Fin 10) :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 0, 1, 1, 1, 2, 1, 3, 1, 4, 1, 5, 1, 6, 1, 7,
   1, 8, 1, 9, 2, 0, 2, 1, 2, 2, 2, 3, 2, 4, 2, 5, 2, 6, 2, 7, 2, 8, 2, 9, 3]

/-- Definitional expansion of `champernowneDisplay50`. -/
theorem champernowneDisplay50_def :
    champernowneDisplay50 =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 0, 1, 1, 1, 2, 1, 3, 1, 4, 1, 5, 1, 6, 1, 7,
       1, 8, 1, 9, 2, 0, 2, 1, 2, 2, 2, 3, 2, 4, 2, 5, 2, 6, 2, 7, 2, 8, 2, 9, 3] := rfl

@[simp]
theorem length_champernowneDisplay50 : champernowneDisplay50.length = 50 := rfl

/-- The first `50` digits of `c10Digits` equal `champernowneDisplay50`. -/
theorem infPrefix_c10Digits_fifty : List.infPrefix c10Digits 50 = champernowneDisplay50 := by
  decide

/-- Among the first `50` digits of `C₁₀`, the block `[1, 2]` occurs `3` times. -/
theorem wordOccCount_twelve_champernowneDisplay50 :
    wordOccCount [1, 2] champernowneDisplay50 = 3 := by decide

/-- Among the first `50` digits of `C₁₀`, the permuted block `[2, 1]` occurs `2` times. -/
theorem wordOccCount_twentyOne_champernowneDisplay50 :
    wordOccCount [2, 1] champernowneDisplay50 = 2 := by decide

/-- Among the first `50` digits of `C₁₀`, the abelian occurrence count of `[1, 2]` equals `5`. -/
theorem abelianWordCount_twelve_champernowneDisplay50 :
    abelianWordCount [1, 2] champernowneDisplay50 = 5 := by decide

/-- For any real number `α` whose first `50` base-`10` fractional digits equal
`champernowneDisplay50`, `A_{12}(α, 50) = 3` and `B_{12}(α, 50) = 5`. -/
theorem digitBlockCount_and_abelianBlockCount_of_champernowneDisplay50 {α : ℝ}
    (hα : List.infPrefix (Real.digits (Int.fract α) 10) 50 = champernowneDisplay50) :
    digitBlockCount 10 [1, 2] α 50 = 3 ∧ abelianBlockCount 10 [1, 2] α 50 = 5 := by
  rw [digitBlockCount_def, abelianBlockCount_def, hα]
  exact ⟨wordOccCount_twelve_champernowneDisplay50,
    abelianWordCount_twelve_champernowneDisplay50⟩

/-- Champernowne's base-`10` constant `C₁₀ = 0.123456789101112… ∈ (0, 1)`. -/
@[expose]
noncomputable def c10Const : ℝ := Real.ofDigits c10Digits

/-- Definitional expansion of `c10Const` as `Real.ofDigits c10Digits`. -/
theorem c10Const_def : c10Const = Real.ofDigits c10Digits := rfl

/-- `c10Const` is strictly positive. -/
theorem c10Const_pos : 0 < c10Const := by
  rw [c10Const_def]
  refine lt_of_le_of_ne (Real.ofDigits_nonneg c10Digits) fun h ↦ ?_
  have h0 := (Real.ofDigits_eq_zero_iff.mp h.symm) 0
  have hc0 : (c10Digits 0 : ℕ) = 1 := by decide
  omega

/-- `c10Const` is strictly less than `1`. -/
theorem c10Const_lt_one : c10Const < 1 :=
  (isProperDigits_c10Digits.ofDigits_mem_Ico (by decide)).2

/-- Greedy base-`10` digits of `c10Const` recover `c10Digits`. -/
theorem digits_c10Const : Real.digits c10Const 10 = c10Digits :=
  Real.digits_ofDigits_of_isProperDigits (by decide) isProperDigits_c10Digits

/-- Greedy base-`10` digits of `Int.fract c10Const` recover `c10Digits`. -/
@[simp]
theorem digits_fract_c10Const : Real.digits (Int.fract c10Const) 10 = c10Digits := by
  rw [Int.fract_eq_self.mpr ⟨c10Const_pos.le, c10Const_lt_one⟩, digits_c10Const]

/-- Champernowne's constant `C₁₀` is normal in base `10`. -/
theorem isNormalInBase_c10Const : Real.IsNormalInBase 10 c10Const :=
  isNormalInBase_ofDigits_of_isNormalWordSeq (by decide) isNormalWordSeq_c10Digits
    isProperDigits_c10Digits

/-- Concrete evaluation on `c10Const` at horizon `50`: `A_{12}(C₁₀, 50) = 3` and
`B_{12}(C₁₀, 50) = 5` (Example 1). -/
theorem digitBlockCount_and_abelianBlockCount_c10Const :
    digitBlockCount 10 [1, 2] c10Const 50 = 3 ∧ abelianBlockCount 10 [1, 2] c10Const 50 = 5 := by
  refine digitBlockCount_and_abelianBlockCount_of_champernowneDisplay50 ?_
  rw [digits_fract_c10Const, infPrefix_c10Digits_fifty]

end ChampernowneBase10

/-! ### 5. Abelian Normality (Definition 2) -/

section AbelianNormality

/-- An infinite sequence `x : ℕ → Fin B` is *abelian-normal* if for every nonempty word `E`,
`(1 / pureWeight E) * (abelianWordCount E (List.infPrefix x n) / n)` tends to `1 / B ^ E.length`. -/
@[expose]
def IsAbelianNormal {B : ℕ} (x : ℕ → Fin B) : Prop :=
  ∀ E : List (Fin B), E ≠ [] →
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 / (pureWeight E : ℝ)) * ((abelianWordCount E (List.infPrefix x n) : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (1 / (B : ℝ) ^ E.length))

theorem isAbelianNormal_def {B : ℕ} (x : ℕ → Fin B) :
    IsAbelianNormal x =
      (∀ E : List (Fin B), E ≠ [] →
        Filter.Tendsto
          (fun n : ℕ ↦
            (1 / (pureWeight E : ℝ)) * ((abelianWordCount E (List.infPrefix x n) : ℝ) / (n : ℝ)))
          Filter.atTop (nhds (1 / (B : ℝ) ^ E.length))) := rfl

@[simp, grind =]
theorem isAbelianNormal_iff {B : ℕ} {x : ℕ → Fin B} :
    IsAbelianNormal x ↔
      ∀ E : List (Fin B), E ≠ [] →
        Filter.Tendsto
          (fun n : ℕ ↦
            (1 / (pureWeight E : ℝ)) * ((abelianWordCount E (List.infPrefix x n) : ℝ) / (n : ℝ)))
          Filter.atTop (nhds (1 / (B : ℝ) ^ E.length)) := Iff.rfl

/-- Every sequence satisfying `Nat.IsNormalWordSeq` is abelian-normal. -/
theorem isAbelianNormal_of_isNormalWordSeq {B : ℕ} {x : ℕ → Fin B}
    (hx : Nat.IsNormalWordSeq x) : IsAbelianNormal x := by
  intro E hE
  have hlen : 1 ≤ E.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hE)
  have hsum_eq :
      (fun n : ℕ ↦ (abelianWordCount E (List.infPrefix x n) : ℝ) / (n : ℝ)) =
        fun n : ℕ ↦ ∑ u ∈ permFinset E, (wordOccCount u (List.infPrefix x n) : ℝ) / (n : ℝ) := by
    ext n
    rw [abelianWordCount_eq_sum_permFinset, Nat.cast_sum, Finset.sum_div]
  have hterm :
      ∀ u ∈ permFinset E,
        Filter.Tendsto (fun n : ℕ ↦ (wordOccCount u (List.infPrefix x n) : ℝ) / (n : ℝ))
          Filter.atTop (nhds (1 / (B : ℝ) ^ E.length)) := by
    intro u hu
    have hulen : u.length = E.length := length_eq_of_mem_permFinset hu
    have hu1 : 1 ≤ u.length := hulen ▸ hlen
    let w : Fin u.length → Fin B := fun t ↦ u[t]
    have hw : List.ofFn w = u := List.ofFn_getElem
    have hsub := (Nat.isNormalWordSeq_iff x).mp hx u.length hu1 w
    have hlim := tendsto_div_add_sub_to_div_nat hu1 (Nat.subwordCount x w)
      (tendsto_add_sub_nat_div_nat u.length (Nat.subwordCount x w) hsub)
    rw [inv_pow, ← one_div] at hlim
    rw [← hulen]
    refine hlim.congr fun n ↦ ?_
    rw [← wordOccCount_ofFn_infPrefix_eq_subwordCount hu1 w x n, hw]
  have hsum_tend := tendsto_finsetSum (permFinset E) hterm
  rw [Finset.sum_const, nsmul_eq_mul, ← pureWeight_def, ← hsum_eq] at hsum_tend
  have hmul := (tendsto_const_nhds (x := 1 / (pureWeight E : ℝ))).mul hsum_tend
  have hw_ne : (pureWeight E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pureWeight_pos E).ne'
  rwa [← mul_assoc, one_div_mul_cancel hw_ne, one_mul] at hmul

/-- A positive real number `α` is *abelian-normal* in base `B` (`B > 1`) if for every nonempty
block `E : List (Fin B)`, `(1 / |[E]_~|) * (B_E(α, n) / n)` tends to `1 / B ^ E.length` as
`n → ∞` (`PureAbelianV446.tex`, Definition 2). -/
@[expose]
def IsAbelianNormalInBase (B : ℕ) [NeZero B] (α : ℝ) : Prop :=
  1 < B ∧ 0 < α ∧
    ∀ E : List (Fin B), E ≠ [] →
      Filter.Tendsto
        (fun n : ℕ ↦ (1 / (pureWeight E : ℝ)) * ((abelianBlockCount B E α n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds (1 / (B : ℝ) ^ E.length))

theorem isAbelianNormalInBase_def (B : ℕ) [NeZero B] (α : ℝ) :
    IsAbelianNormalInBase B α =
      (1 < B ∧ 0 < α ∧
        ∀ E : List (Fin B), E ≠ [] →
          Filter.Tendsto
            (fun n : ℕ ↦
              (1 / (pureWeight E : ℝ)) * ((abelianBlockCount B E α n : ℝ) / (n : ℝ)))
            Filter.atTop (nhds (1 / (B : ℝ) ^ E.length))) := rfl

@[simp, grind =]
theorem isAbelianNormalInBase_iff {B : ℕ} [NeZero B] {α : ℝ} :
    IsAbelianNormalInBase B α ↔
      1 < B ∧ 0 < α ∧
        ∀ E : List (Fin B), E ≠ [] →
          Filter.Tendsto
            (fun n : ℕ ↦
              (1 / (pureWeight E : ℝ)) * ((abelianBlockCount B E α n : ℝ) / (n : ℝ)))
            Filter.atTop (nhds (1 / (B : ℝ) ^ E.length)) := Iff.rfl

theorem isAbelianNormalInBase_iff_isAbelianNormal {B : ℕ} [NeZero B] {α : ℝ} :
    IsAbelianNormalInBase B α ↔
      1 < B ∧ 0 < α ∧ IsAbelianNormal (Real.digits (Int.fract α) B) := by
  simp only [isAbelianNormalInBase_iff, isAbelianNormal_iff, abelianBlockCount_def]

/-- Every positive real number `α` that is normal in base `B` is abelian-normal in base `B`
(`PureAbelianV446.tex`, Section 1, lines 125–130). -/
theorem isAbelianNormalInBase_of_isNormalInBase {B : ℕ} [NeZero B] {α : ℝ}
    (h : Real.IsNormalInBase B α) (hα : 0 < α) : IsAbelianNormalInBase B α := by
  rw [isAbelianNormalInBase_iff_isAbelianNormal]
  exact ⟨h.one_lt, hα,
    isAbelianNormal_of_isNormalWordSeq (isNormalWordSeq_digits_fract_of_isNormalInBase h)⟩

/-- Champernowne's constant `C₁₀` is abelian-normal in base `10`. -/
theorem isAbelianNormalInBase_c10Const : IsAbelianNormalInBase 10 c10Const :=
  isAbelianNormalInBase_of_isNormalInBase isNormalInBase_c10Const c10Const_pos

end AbelianNormality

end Papers.arxiv_2603_04396
