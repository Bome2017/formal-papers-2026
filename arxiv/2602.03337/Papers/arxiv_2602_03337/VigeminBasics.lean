module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.Preliminaries
public import Mathlib.Data.List.MinMax

import Mathlib.Data.Finset.Card

/-!
# Vigemers, Vigemins, Autocorrelation Matrix, and Specialized Alphabets

This module formalizes Sections 2.1 (second half) and 2.2 of Florian Ingels, Antoine Limasset,
Camille Marchet, and Mikaël Salson, *Vigemers: on the number of $k$-mers sharing the same XOR-based
minimizer* (`arXiv:2602.03337v1`):

1. **Vigemers, vigemins, and the bucket counting function $\pi_k^\gamma(w)$**: the vigemer set
   `vigemers` ($V_\gamma(x)$), leftmost XOR-minimizer `vigemin` ($\vmin_\gamma(x)$, Definition 1),
   characterization `vigemin_eq_iff`, specialization to the leftmost
   lexicographical minimizer at $\gamma = 0$ (`vigemin_zero_eq_iff`), the family of $|\Sigma|^m$
   distinct strict total orders `keyXorLt` on $\Sigma^m$, and the counting function `piCount`
   ($\pi_k^\gamma(w)$).
2. **Autocorrelation matrix $\mathbf{R}$ and specialized alphabets $\Sigma_i$**: lower-triangular
   comparison entries `autocorr` ($\mathbf{R}_{i,j} \in \{<, =, >\}$), indicator predicates and
   `0`/`1` counts (`autocorrLt`, `autocorrEq`, `autocorrGt`), diagonal equality
   $\mathbf{R}_{i,1}^= = 1$, row-monotonicity of `<`, prefix equality under
   $\mathbf{R}_{i,j}^= = 1$, and specialized alphabets `specAlphabet` ($\Sigma_i$, Definition 3).

## Main declarations

- `Papers.arxiv_2602_03337.vigemers`, `Papers.arxiv_2602_03337.vigemin`,
  `Papers.arxiv_2602_03337.vigemin_eq_iff`, `Papers.arxiv_2602_03337.keyXorLt`,
  `Papers.arxiv_2602_03337.keyXorLt_injective`, `Papers.arxiv_2602_03337.piCount`:
  vigemers, leftmost vigemin, induced key orders on $\Sigma^m$, and the counting function
  $\pi_k^\gamma(w)$.
- `Papers.arxiv_2602_03337.autocorr`, `Papers.arxiv_2602_03337.autocorrLt`,
  `Papers.arxiv_2602_03337.autocorrEq`, `Papers.arxiv_2602_03337.autocorrGt`,
  `Papers.arxiv_2602_03337.specAlphabet`: autocorrelation matrix $\mathbf{R}$ and specialized
  alphabets $\Sigma_i$.

## Source correspondence

- `vigemer.tex` (Sections 2.1–2.2, lines 32–67):
  - Definition 1: `vigemers`, `vigemin`, `vigemin_eq_iff`.
  - Equation for $\pi_k^\gamma(w)$: `piCount`.
  - Autocorrelation matrix $\mathbf{R}$: `autocorr`, `autocorrLt`, `autocorrEq`, `autocorrGt`.
  - Definition 3: `specAlphabet`.

-/

public section

namespace Papers.arxiv_2602_03337

/-! ### 1. Vigemers, Vigemins, Key Orders, and Bucket Counts $\pi_k^\gamma(w)$ -/

section Vigemin

variable {α : Type*} {m : ℕ}

section VigeminDefs

variable [Add α] [LinearOrder α]

/-- The set $V_\gamma(x) = \{w \oplus \gamma : (w \in \Sigma^m) \wedge (w \subseteq x)\}$ of
vigemers of a word `x` with respect to key `γ`. -/
@[expose] def vigemers (γ : List.Vector α m) (x : List α) : Finset (List α) :=
  if _h : m ≤ x.length then
    (Finset.range (x.length - m + 1)).image fun j ↦ wordXor (factorAt x j m) γ.toList
  else
    ∅

/-- Definitional unfolding of `vigemers`. -/
theorem vigemers_def (γ : List.Vector α m) (x : List α) :
    vigemers γ x =
      if _h : m ≤ x.length then
        (Finset.range (x.length - m + 1)).image fun j ↦ wordXor (factorAt x j m) γ.toList
      else
        ∅ :=
  rfl

/-- Membership characterization for `vigemers γ x` when `m ≤ x.length`. -/
@[simp, grind =]
theorem mem_vigemers_iff (γ : List.Vector α m) (x : List α) (hx : m ≤ x.length) (u : List α) :
    u ∈ vigemers γ x ↔ ∃ j ≤ x.length - m, wordXor (factorAt x j m) γ.toList = u := by
  rw [vigemers_def]
  split_ifs
  rw [Finset.mem_image]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- The leftmost vigemin $\vmin_\gamma(x)$ of `x` (when `m ≤ x.length`), i.e., the leftmost
contiguous `m`-mer `w` of `x` minimizing `wordXor w γ.toList` in lexicographical order. -/
@[expose] def vigemin (γ : List.Vector α m) (x : List α) (hx : m ≤ x.length) : List.Vector α m :=
  let j₀ :=
    ((List.range (x.length - m + 1)).argmin
      fun j ↦ wordXor (factorAt x j m) γ.toList).get
      (by
        have hne : List.range (x.length - m + 1) ≠ [] := by simp
        exact Option.isSome_iff_ne_none.mpr (mt List.argmin_eq_none.mp hne))
  ⟨factorAt x j₀ m, by
    apply length_factorAt
    have hj₀ : j₀ ∈ List.range (x.length - m + 1) :=
      List.argmin_mem (Option.get_mem _)
    rw [List.mem_range] at hj₀
    omega⟩

/-- Definitional unfolding of `vigemin`. -/
theorem vigemin_def (γ : List.Vector α m) (x : List α) (hx : m ≤ x.length) :
    vigemin γ x hx =
      ⟨factorAt x
        (((List.range (x.length - m + 1)).argmin
          fun j ↦ wordXor (factorAt x j m) γ.toList).get
          (Option.isSome_iff_ne_none.mpr
            (mt List.argmin_eq_none.mp (by simp)))) m,
        by
          apply length_factorAt
          have hj₀ :
              (((List.range (x.length - m + 1)).argmin
                fun j ↦ wordXor (factorAt x j m) γ.toList).get
                (Option.isSome_iff_ne_none.mpr
                  (mt List.argmin_eq_none.mp (by simp)))) ∈
              List.range (x.length - m + 1) :=
            List.argmin_mem (Option.get_mem _)
          rw [List.mem_range] at hj₀
          omega⟩ :=
  rfl

private theorem idxOf_range_eq {n j : ℕ} (hj : j ∈ List.range n) :
    (List.range n).idxOf j = j := by
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    rw [List.range_succ, List.idxOf_append]
    rw [List.mem_range] at hj
    split_ifs with hmem
    · rw [List.mem_range] at hmem
      exact ih (List.mem_range.mpr hmem)
    · rw [List.mem_range, not_lt] at hmem
      have hjn : j = n := by omega
      subst hjn
      simp

/-- Exact leftmost-minimum characterization of `vigemin γ x hx = w`: `w` occurs at some index
`j ≤ x.length - m`, all `m`-mers strictly to the left of `j` have strictly larger XOR value, and
all `m`-mers to the right of `j` have greater-or-equal XOR value. -/
theorem vigemin_eq_iff (γ : List.Vector α m) (x : List α) (hx : m ≤ x.length)
    (w : List.Vector α m) :
    vigemin γ x hx = w ↔
      ∃ j ≤ x.length - m,
        factorAt x j m = w.toList ∧
        (∀ j' < j, wordXor w.toList γ.toList < wordXor (factorAt x j' m) γ.toList) ∧
        (∀ j' ≤ x.length - m, j ≤ j' →
          wordXor w.toList γ.toList ≤ wordXor (factorAt x j' m) γ.toList) := by
  let f : ℕ → List α := fun j ↦ wordXor (factorAt x j m) γ.toList
  let pos := List.range (x.length - m + 1)
  have hne : pos ≠ [] := by simp [pos]
  set j₀ := (pos.argmin f).get (Option.isSome_iff_ne_none.mpr (mt List.argmin_eq_none.mp hne))
  have hj₀_some : pos.argmin f = some j₀ := (Option.some_get _).symm
  have hj₀_spec : j₀ ∈ pos ∧ (∀ b ∈ pos, f j₀ ≤ f b) ∧
      (∀ b ∈ pos, f b ≤ f j₀ → pos.idxOf j₀ ≤ pos.idxOf b) := by
    rw [← List.argmin_eq_some_iff]
    convert hj₀_some
  rcases hj₀_spec with ⟨hj₀_mem, hj₀_min, hj₀_left⟩
  have hj₀_le : j₀ ≤ x.length - m := by
    simpa [pos, Nat.lt_succ_iff] using hj₀_mem
  have hvig : (vigemin γ x hx).toList = factorAt x j₀ m := rfl
  constructor
  · rintro rfl
    refine ⟨j₀, hj₀_le, hvig.symm, ?_, ?_⟩
    · intro j' hj'
      have hj'_mem : j' ∈ pos := List.mem_range.mpr (by omega)
      by_contra hnot
      rw [not_lt] at hnot
      have hidx := hj₀_left j' hj'_mem hnot
      rw [idxOf_range_eq hj₀_mem, idxOf_range_eq hj'_mem] at hidx
      omega
    · intro j' hj' _
      have hj'_mem : j' ∈ pos := List.mem_range.mpr (by omega)
      simpa [f, hvig] using hj₀_min j' hj'_mem
  · rintro ⟨j, hj_le, hfac, hlt, hle⟩
    have hj_mem : j ∈ pos := List.mem_range.mpr (by omega)
    have hjj₀ : j = j₀ := by
      rcases lt_trichotomy j j₀ with h1 | rfl | h2
      · have hle' : f j ≤ f j₀ := by
          simpa [f, hfac] using hle j₀ hj₀_le (le_of_lt h1)
        have hidx := hj₀_left j hj_mem hle'
        rw [idxOf_range_eq hj₀_mem, idxOf_range_eq hj_mem] at hidx
        omega
      · rfl
      · have hstrict : f j < f j₀ := by
          simpa [f, hfac] using hlt j₀ h2
        have hmin := hj₀_min j hj_mem
        exact (not_le_of_gt hstrict hmin).elim
    subst hjj₀
    apply List.Vector.toList_injective
    rw [hvig, hfac]

/-- Strict key-XOR order on `m`-mers induced by a key `γ : List.Vector α m`:
`w₁ < w₂` iff `wordXor w₁.toList γ.toList < wordXor w₂.toList γ.toList`. -/
@[expose] def keyXorLt (γ : List.Vector α m) (w₁ w₂ : List.Vector α m) : Prop :=
  wordXor w₁.toList γ.toList < wordXor w₂.toList γ.toList

/-- Definitional unfolding of `keyXorLt`. -/
theorem keyXorLt_def (γ w₁ w₂ : List.Vector α m) :
    keyXorLt γ w₁ w₂ = (wordXor w₁.toList γ.toList < wordXor w₂.toList γ.toList) :=
  rfl

/-- Predicate asserting that a word `x` has length at least `m` and admits `w` as its vigemin
under key `γ`. -/
@[expose] def hasVigemin (γ : List.Vector α m) (x : List α) (w : List.Vector α m) : Prop :=
  ∃ hx : m ≤ x.length, vigemin γ x hx = w

/-- Definitional unfolding of `hasVigemin`. -/
theorem hasVigemin_def (γ : List.Vector α m) (x : List α) (w : List.Vector α m) :
    hasVigemin γ x w = (∃ hx : m ≤ x.length, vigemin γ x hx = w) :=
  rfl

/-- Unfolding of `hasVigemin` when a length proof `hx : m ≤ x.length` is in scope. -/
theorem hasVigemin_iff_of_le (γ : List.Vector α m) {x : List α} (hx : m ≤ x.length)
    (w : List.Vector α m) : hasVigemin γ x w ↔ vigemin γ x hx = w :=
  ⟨fun ⟨_, e⟩ ↦ e, fun e ↦ ⟨hx, e⟩⟩

instance instDecidableHasVigemin (γ : List.Vector α m) (x : List α) (w : List.Vector α m) :
    Decidable (hasVigemin γ x w) :=
  if h : m ≤ x.length then
    decidable_of_iff (vigemin γ x h = w) (hasVigemin_iff_of_le γ h w).symm
  else
    isFalse fun ⟨h', _⟩ ↦ h h'

/-- The vigemin counting function $\pi_k^\gamma(w) = |\{x \in \Sigma^k : \vmin_\gamma(x) = w\}|$,
counting how many `k`-mers over `α` admit `w` as their vigemin with respect to key `γ`. -/
@[expose] def piCount [Fintype α] (k : ℕ) (γ w : List.Vector α m) : ℕ :=
  (Finset.univ.filter fun x : List.Vector α k ↦ hasVigemin γ x.toList w).card

/-- Definitional unfolding of `piCount`. -/
theorem piCount_def [Fintype α] (k : ℕ) (γ w : List.Vector α m) :
    piCount k γ w =
      (Finset.univ.filter fun x : List.Vector α k ↦ hasVigemin γ x.toList w).card :=
  rfl

/-- Characterization of `piCount k γ w` when `m ≤ k`. -/
theorem piCount_eq_card_of_le [Fintype α] (k : ℕ) (hmk : m ≤ k) (γ w : List.Vector α m) :
    piCount k γ w =
      (Finset.univ.filter fun x : List.Vector α k ↦
        vigemin γ x.toList (x.2.symm ▸ hmk) = w).card := by
  rw [piCount_def]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hasVigemin_iff_of_le γ (x.2.symm ▸ hmk) w

/-- When `k < m`, no `k`-mer can contain an `m`-mer, so $\pi_k^\gamma(w) = 0$. -/
theorem piCount_eq_zero_of_lt [Fintype α] (k : ℕ) (hkm : k < m) (γ w : List.Vector α m) :
    piCount k γ w = 0 := by
  rw [piCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ ⟨hx, _⟩
  have hlen : x.toList.length = k := x.2
  omega

/-- When `m = 0`, every `k`-mer admits the unique empty `0`-mer as its vigemin, so
$\pi_k^\gamma(w) = |\Sigma|^k$. -/
theorem piCount_of_m_zero [Fintype α] (k : ℕ) (γ w : List.Vector α 0) :
    piCount k γ w = (Fintype.card α) ^ k := by
  rw [piCount_eq_card_of_le k (Nat.zero_le k) γ w, Finset.filter_true_of_mem]
  · simp [card_vector]
  · intro x _
    apply List.Vector.toList_injective
    have hw0 : w.toList = [] := List.eq_nil_of_length_eq_zero w.2
    rw [hw0]
    exact List.eq_nil_of_length_eq_zero (List.Vector.toList_length _)

end VigeminDefs

/-- When `γ = 0`, `vigemin` reduces to the standard leftmost lexicographical minimizer. -/
theorem vigemin_zero_eq_iff [AddMonoid α] [LinearOrder α]
    (x : List α) (hx : m ≤ x.length) (w : List.Vector α m) :
    vigemin (⟨List.replicate m 0, List.length_replicate⟩ : List.Vector α m) x hx = w ↔
      ∃ j ≤ x.length - m,
        factorAt x j m = w.toList ∧
        (∀ j' < j, w.toList < factorAt x j' m) ∧
        (∀ j' ≤ x.length - m, j ≤ j' → w.toList ≤ factorAt x j' m) := by
  have hmain := vigemin_eq_iff
    (⟨List.replicate m 0, List.length_replicate⟩ : List.Vector α m) x hx w
  rw [hmain]
  have hw : wordXor w.toList
      (List.Vector.toList (⟨List.replicate m 0, List.length_replicate⟩ : List.Vector α m)) =
      w.toList :=
    wordXor_replicate_zero w.toList m (by simp)
  rw [hw]
  refine exists_congr fun j ↦ and_congr_right fun hj ↦ and_congr_right fun _ ↦ ?_
  have hfac : ∀ j' ≤ x.length - m,
      wordXor (factorAt x j' m)
        (List.Vector.toList (⟨List.replicate m 0, List.length_replicate⟩ : List.Vector α m)) =
        factorAt x j' m := by
    intro j' hj'
    exact wordXor_replicate_zero _ m (by rw [length_factorAt x j' m (by omega)])
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j' hj' ↦ ?_, fun j' hj' hjj' ↦ ?_⟩
    · rw [← hfac j' (by omega)]
      exact h1 j' hj'
    · rw [← hfac j' hj']
      exact h2 j' hj' hjj'
  · rintro ⟨h1, h2⟩
    refine ⟨fun j' hj' ↦ ?_, fun j' hj' hjj' ↦ ?_⟩
    · rw [hfac j' (by omega)]
      exact h1 j' hj'
    · rw [hfac j' hj']
      exact h2 j' hj' hjj'

variable [AddCommGroup α] [Module (ZMod 2) α] [LinearOrder α]

/-- `keyXorLt γ` is a strict total order on `List.Vector α m`, yielding `|Σ| ^ m` orders on
`m`-mers parameterized by `γ`. -/
theorem isStrictTotalOrder_keyXorLt (γ : List.Vector α m) :
    IsStrictTotalOrder (List.Vector α m) (keyXorLt γ) where
  irrefl w h := lt_irrefl _ h
  trans _ _ _ h₁ h₂ := lt_trans h₁ h₂
  trichotomous w₁ w₂ h₁ h₂ := by
    rcases lt_trichotomy (wordXor w₁.toList γ.toList) (wordXor w₂.toList γ.toList) with
      hlt | heq | hgt
    · exact absurd hlt h₁
    · exact List.Vector.toList_injective
        ((wordXor_eq_iff w₁.toList w₂.toList γ.toList (by simp) (by simp)).mp heq)
    · exact absurd hgt h₂

/-- Distinct keys `γ₁ ≠ γ₂` induce distinct strict orders `keyXorLt γ₁ ≠ keyXorLt γ₂` on
`Σ^m` (giving `|Σ|^m` distinct orders on `m`-mers). -/
theorem keyXorLt_injective : Function.Injective (keyXorLt (α := α) (m := m)) := by
  intro γ₁ γ₂ h
  let u₀ : List α := List.replicate m 0
  by_cases hm : m = 0
  · subst hm
    apply List.Vector.toList_injective
    have h1 : γ₁.toList = [] := List.eq_nil_of_length_eq_zero γ₁.2
    have h2 : γ₂.toList = [] := List.eq_nil_of_length_eq_zero γ₂.2
    rw [h1, h2]
  · by_contra hne
    have hlist : γ₁.toList ≠ γ₂.toList := fun heq ↦ hne (List.Vector.toList_injective heq)
    have hcomm : wordXor γ₁.toList γ₂.toList = wordXor γ₂.toList γ₁.toList := by
      have aux : ∀ l₁ l₂ : List α, wordXor l₁ l₂ = wordXor l₂ l₁ := by
        intro l₁ l₂
        induction l₁ generalizing l₂ with
        | nil => simp
        | cons a tl ih =>
          cases l₂ with
          | nil => simp
          | cons b tl2 => simp [add_comm, ih tl2]
      exact aux γ₁.toList γ₂.toList
    have hself1 : wordXor γ₁.toList γ₁.toList = u₀ := by
      have aux : ∀ l : List α, wordXor l l = List.replicate l.length 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons a tl ih => simp [List.replicate_succ, ih]
      simpa [u₀] using aux γ₁.toList
    have hself2 : wordXor γ₂.toList γ₂.toList = u₀ := by
      have aux : ∀ l : List α, wordXor l l = List.replicate l.length 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons a tl ih => simp [List.replicate_succ, ih]
      simpa [u₀] using aux γ₂.toList
    have hd_ne : wordXor γ₁.toList γ₂.toList ≠ u₀ := by
      intro heq
      rw [← hself2, wordXor_eq_iff γ₁.toList γ₂.toList γ₂.toList (by simp) (by simp)] at heq
      exact hlist heq
    rcases lt_trichotomy u₀ (wordXor γ₁.toList γ₂.toList) with hlt | heq | hgt
    · have hk1 : keyXorLt γ₁ γ₁ γ₂ := by
        rw [keyXorLt_def, hself1, ← hcomm]
        exact hlt
      rw [h, keyXorLt_def, hself2] at hk1
      exact lt_asymm hlt hk1
    · exact hd_ne heq.symm
    · have hk2 : keyXorLt γ₂ γ₁ γ₂ := by
        rw [keyXorLt_def, hself2]
        exact hgt
      rw [← h, keyXorLt_def, hself1, ← hcomm] at hk2
      exact lt_asymm hgt hk2

/-- The set `Set.range keyXorLt` of strict total orders on `m`-mers induced by keys
`γ : List.Vector α m` is in bijection with `Fin ((Fintype.card α) ^ m)`, establishing that
`vigemin` encompasses `|Σ| ^ m` distinct orders on `m`-mers. -/
theorem nonempty_vigemerOrders_equiv_fin [Fintype α] :
    Nonempty (Set.range (keyXorLt (α := α) (m := m)) ≃ Fin ((Fintype.card α) ^ m)) :=
  ⟨(Equiv.ofInjective (keyXorLt (α := α) (m := m)) keyXorLt_injective).symm.trans
    (Fintype.equivFinOfCardEq (card_vector m))⟩

end Vigemin

/-! ### 2. Autocorrelation Matrix $\mathbf{R}$ and Specialized Alphabets $\Sigma_i$ -/

section AutocorrelationAndAlphabets

variable {α : Type*} {m : ℕ}

section AutocorrBasic

variable [Add α] [LinearOrder α]

/-- Entry $\mathbf{R}_{i,j} \in \{<, =, >\}$ of the lower-triangular autocorrelation matrix of
`w = a₁⋯aₘ` XORed by `γ = c₁⋯cₘ` (1-indexed `1 ≤ j ≤ i ≤ m`), comparing
`(aⱼ⋯aᵢ) ⊕ (c₁⋯c_{i-j+1})` against `(a₁⋯a_{i-j+1}) ⊕ (c₁⋯c_{i-j+1})` in lexicographical
order. -/
@[expose] def autocorr (w γ : List.Vector α m) (i j : ℕ) : Ordering :=
  let len := i + 1 - j
  let lhs := wordXor ((w.toList.drop (j - 1)).take len) (γ.toList.take len)
  let rhs := wordXor (w.toList.take len) (γ.toList.take len)
  if lhs < rhs then Ordering.lt else if lhs = rhs then Ordering.eq else Ordering.gt

/-- Definitional unfolding of `autocorr`. -/
theorem autocorr_def (w γ : List.Vector α m) (i j : ℕ) :
    autocorr w γ i j =
      let len := i + 1 - j
      let lhs := wordXor ((w.toList.drop (j - 1)).take len) (γ.toList.take len)
      let rhs := wordXor (w.toList.take len) (γ.toList.take len)
      if lhs < rhs then Ordering.lt else if lhs = rhs then Ordering.eq else Ordering.gt :=
  rfl

/-- Binary indicator (`0` or `1`) $\mathbf{R}_{i,j}^< = [\mathbf{R}_{i,j} = <]$. -/
@[expose] def autocorrLt (w γ : List.Vector α m) (i j : ℕ) : ℕ :=
  if autocorr w γ i j = Ordering.lt then 1 else 0

/-- Binary indicator (`0` or `1`) $\mathbf{R}_{i,j}^= = [\mathbf{R}_{i,j} = =]$. -/
@[expose] def autocorrEq (w γ : List.Vector α m) (i j : ℕ) : ℕ :=
  if autocorr w γ i j = Ordering.eq then 1 else 0

/-- Binary indicator (`0` or `1`) $\mathbf{R}_{i,j}^> = [\mathbf{R}_{i,j} = >]$. -/
@[expose] def autocorrGt (w γ : List.Vector α m) (i j : ℕ) : ℕ :=
  if autocorr w γ i j = Ordering.gt then 1 else 0

theorem autocorrLt_def (w γ : List.Vector α m) (i j : ℕ) :
    autocorrLt w γ i j = if autocorr w γ i j = Ordering.lt then 1 else 0 :=
  rfl

theorem autocorrEq_def (w γ : List.Vector α m) (i j : ℕ) :
    autocorrEq w γ i j = if autocorr w γ i j = Ordering.eq then 1 else 0 :=
  rfl

theorem autocorrGt_def (w γ : List.Vector α m) (i j : ℕ) :
    autocorrGt w γ i j = if autocorr w γ i j = Ordering.gt then 1 else 0 :=
  rfl

@[simp]
theorem autocorr_eq_lt_iff (w γ : List.Vector α m) (i j : ℕ) :
    autocorr w γ i j = Ordering.lt ↔
      wordXor ((w.toList.drop (j - 1)).take (i + 1 - j)) (γ.toList.take (i + 1 - j)) <
        wordXor (w.toList.take (i + 1 - j)) (γ.toList.take (i + 1 - j)) := by
  rw [autocorr_def]
  dsimp only
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

@[simp]
theorem autocorr_eq_eq_iff (w γ : List.Vector α m) (i j : ℕ) :
    autocorr w γ i j = Ordering.eq ↔
      wordXor ((w.toList.drop (j - 1)).take (i + 1 - j)) (γ.toList.take (i + 1 - j)) =
        wordXor (w.toList.take (i + 1 - j)) (γ.toList.take (i + 1 - j)) := by
  rw [autocorr_def]
  dsimp only
  split_ifs with h1 h2
  · simp [ne_of_lt h1]
  · simp [h2]
  · simp [h2]

@[simp]
theorem autocorr_eq_gt_iff (w γ : List.Vector α m) (i j : ℕ) :
    autocorr w γ i j = Ordering.gt ↔
      wordXor (w.toList.take (i + 1 - j)) (γ.toList.take (i + 1 - j)) <
        wordXor ((w.toList.drop (j - 1)).take (i + 1 - j)) (γ.toList.take (i + 1 - j)) := by
  rw [autocorr_def]
  dsimp only
  split_ifs with h1 h2
  · simp [not_lt_of_gt h1]
  · simp [h2]
  · simp [lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)]

@[simp, grind =]
theorem autocorrLt_eq_one_iff (w γ : List.Vector α m) (i j : ℕ) :
    autocorrLt w γ i j = 1 ↔
      wordXor ((w.toList.drop (j - 1)).take (i + 1 - j)) (γ.toList.take (i + 1 - j)) <
        wordXor (w.toList.take (i + 1 - j)) (γ.toList.take (i + 1 - j)) := by
  rw [autocorrLt_def]
  split_ifs <;> simp_all

@[simp, grind =]
theorem autocorrEq_eq_one_iff (w γ : List.Vector α m) (i j : ℕ) :
    autocorrEq w γ i j = 1 ↔
      wordXor ((w.toList.drop (j - 1)).take (i + 1 - j)) (γ.toList.take (i + 1 - j)) =
        wordXor (w.toList.take (i + 1 - j)) (γ.toList.take (i + 1 - j)) := by
  rw [autocorrEq_def]
  split_ifs <;> simp_all

@[simp, grind =]
theorem autocorrGt_eq_one_iff (w γ : List.Vector α m) (i j : ℕ) :
    autocorrGt w γ i j = 1 ↔
      wordXor (w.toList.take (i + 1 - j)) (γ.toList.take (i + 1 - j)) <
        wordXor ((w.toList.drop (j - 1)).take (i + 1 - j)) (γ.toList.take (i + 1 - j)) := by
  rw [autocorrGt_def]
  split_ifs <;> simp_all

/-- On the first column `j = 1`, we always have $\mathbf{R}_{i,1}^= = 1$. -/
@[simp, grind =]
theorem autocorrEq_col_one (w γ : List.Vector α m) (i : ℕ) :
    autocorrEq w γ i 1 = 1 := by
  simp

/-- Trichotomy of $\mathbf{R}_{i,j}$: either `<`, `=`, or `>` holds. -/
theorem autocorr_trichotomy (w γ : List.Vector α m) (i j : ℕ) :
    autocorrLt w γ i j = 1 ∨ autocorrEq w γ i j = 1 ∨ autocorrGt w γ i j = 1 := by
  rw [autocorrLt_eq_one_iff, autocorrEq_eq_one_iff, autocorrGt_eq_one_iff]
  exact lt_trichotomy _ _

/-- If $\mathbf{R}_{i,j}^< = 1$ for some `1 ≤ j ≤ i ≤ m`, then $\mathbf{R}_{m,j}^< = 1$ as
well (prefix comparison extends to the full suffix `aⱼ⋯aₘ`). -/
theorem autocorrLt_m_of_le (w γ : List.Vector α m) {i j : ℕ}
    (hij : j ≤ i) (him : i ≤ m) (h : autocorrLt w γ i j = 1) :
    autocorrLt w γ m j = 1 := by
  rw [autocorrLt_eq_one_iff] at h ⊢
  apply list_lt_of_take_lt (n := i + 1 - j)
  rw [wordXor_take, wordXor_take, List.take_take, List.take_take, List.take_take]
  have hmin : min (i + 1 - j) (m + 1 - j) = i + 1 - j := by omega
  rw [hmin]
  exact h

/-- When $\mathbf{R}_{i,j}^= = 1$, the substring `w[j-1..i-1]` equals the prefix
`w[0..i-j]`. -/
theorem wordXor_take_eq_take_of_autocorrEq {β : Type*}
    [AddCommGroup β] [Module (ZMod 2) β] [LinearOrder β]
    (w γ : List.Vector β m) {i j : ℕ}
    (heq : autocorrEq w γ i j = 1) :
    (w.toList.drop (j - 1)).take (i + 1 - j) = w.toList.take (i + 1 - j) := by
  have hw : w.toList.length = m := w.2
  have hg : γ.toList.length = m := γ.2
  rw [autocorrEq_eq_one_iff] at heq
  refine (wordXor_eq_iff _ _ (γ.toList.take (i + 1 - j)) ?_ ?_).mp heq <;> simp [hw, hg]

end AutocorrBasic

variable [AddCommGroup α] [LinearOrder α]

/-- The `i`-th specialized alphabet
$\Sigma_i = \{a \in \Sigma : (a \oplus c_i) > (a_i \oplus c_i)\}$ for `1 ≤ i ≤ m`, and
$\Sigma_{m+1} = \Sigma$ (with $\Sigma_0 = \Sigma$ as boundary default). -/
@[expose] def specAlphabet [Fintype α] (w γ : List.Vector α m) (i : ℕ) : Finset α :=
  if hi : 1 ≤ i ∧ i ≤ m then
    Finset.univ.filter fun a : α ↦
      w.toList[i - 1]'(by simp; omega) + γ.toList[i - 1]'(by simp; omega) <
        a + γ.toList[i - 1]'(by simp; omega)
  else
    Finset.univ

/-- Definitional unfolding of `specAlphabet`. -/
theorem specAlphabet_def [Fintype α] (w γ : List.Vector α m) (i : ℕ) :
    specAlphabet w γ i =
      if hi : 1 ≤ i ∧ i ≤ m then
        Finset.univ.filter fun a : α ↦
          w.toList[i - 1]'(by simp; omega) + γ.toList[i - 1]'(by simp; omega) <
            a + γ.toList[i - 1]'(by simp; omega)
      else
        Finset.univ :=
  rfl

/-- Membership in `specAlphabet w γ i` for `1 ≤ i ≤ m`. -/
@[simp, grind =]
theorem mem_specAlphabet_iff [Fintype α] (w γ : List.Vector α m) {i : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) (a : α) :
    a ∈ specAlphabet w γ i ↔
      w.toList[i - 1]'(by simp; omega) + γ.toList[i - 1]'(by simp; omega) <
        a + γ.toList[i - 1]'(by simp; omega) := by
  rw [specAlphabet_def]
  split_ifs with h
  · rw [Finset.mem_filter]
    simp
  · exact (h ⟨hi1, him⟩).elim

/-- For `i = m + 1`, `specAlphabet w γ (m + 1) = Finset.univ` ($\Sigma_{m+1} = \Sigma$). -/
@[simp, grind =]
theorem specAlphabet_succ_m [Fintype α] (w γ : List.Vector α m) :
    specAlphabet w γ (m + 1) = Finset.univ := by
  simp [specAlphabet_def]

/-- Every letter `a ∈ specAlphabet w γ i` (`1 ≤ i ≤ m`) satisfies `a ≠ aᵢ`. -/
theorem ne_of_mem_specAlphabet [Fintype α] (w γ : List.Vector α m) {i : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) {a : α} (ha : a ∈ specAlphabet w γ i) :
    a ≠ w.toList[i - 1]'(by simp; omega) := by
  rw [mem_specAlphabet_iff w γ hi1 him] at ha
  rintro rfl
  exact lt_irrefl _ ha

/-- `a ∈ specAlphabet w γ i ∪ {aᵢ}` iff `(a ⊕ cᵢ) ≥ (aᵢ ⊕ cᵢ)` (for `1 ≤ i ≤ m`). -/
theorem mem_specAlphabet_insert_iff [Fintype α] (w γ : List.Vector α m) {i : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) (a : α) :
    a ∈ insert (w.toList[i - 1]'(by simp; omega)) (specAlphabet w γ i) ↔
      w.toList[i - 1]'(by simp; omega) + γ.toList[i - 1]'(by simp; omega) ≤
        a + γ.toList[i - 1]'(by simp; omega) := by
  rw [Finset.mem_insert, mem_specAlphabet_iff w γ hi1 him, le_iff_lt_or_eq]
  constructor
  · rintro (rfl | hlt)
    · exact Or.inr rfl
    · exact Or.inl hlt
  · rintro (hlt | heq)
    · exact Or.inr hlt
    · exact Or.inl ((xor_right_inj a _ _).mp heq.symm)

end AutocorrelationAndAlphabets

end Papers.arxiv_2602_03337
