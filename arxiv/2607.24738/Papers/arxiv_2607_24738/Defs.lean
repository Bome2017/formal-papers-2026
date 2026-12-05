module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Antipath

import Mathlib.Tactic.Linarith

/-!
# Definitions and Core Infrastructure for Antipaths and Antipath Blow-ups

Foundational definitions and API for Gao–Lo (`arXiv:2607.24738v1`): alternating chain/list
reversal and concatenation, maximum antipath length (`IsMaxAntipathLength`), antipath blow-up
families (`IsAntipathBlowupFamily`), and two-end antipath blow-ups (`IsTwoEndAntipathBlowup`).

## Main declarations

- `Papers.arxiv_2607_24738.isAlternatingChain_reverseList_iff`,
  `Papers.arxiv_2607_24738.isAlternatingList_reverseList_iff`,
  `Papers.arxiv_2607_24738.isAlternatingChain_append`,
  `Papers.arxiv_2607_24738.isAlternatingList_append`,
  `Papers.arxiv_2607_24738.isAlternatingList_append_singleton`
- `Papers.arxiv_2607_24738.IsMaxAntipathLength`,
  `Papers.arxiv_2607_24738.exists_isMaxAntipathLength`,
  `Papers.arxiv_2607_24738.exists_isMaxAntipathLength_of_one_le_pseudoSemidegree`
- `Papers.arxiv_2607_24738.IsAntipathBlowupFamily`,
  `Papers.arxiv_2607_24738.twoEndBlowupFamily`,
  `Papers.arxiv_2607_24738.IsTwoEndAntipathBlowup`,
  `Papers.arxiv_2607_24738.blowupMidFinset`

## Source correspondence

- `antipath_submitted.tex` (`arXiv:2607.24738v1`):
  - Section 2 (antipath blow-up definitions, lines 242–249):
    `IsAntipathBlowupFamily`, `twoEndBlowupFamily`, `IsTwoEndAntipathBlowup`,
    `blowupMidFinset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

/-! ### Section 1: Alternating Chain and List Reversal and Splicing -/

section AlternatingReversalAndSplicing

variable {V : Type*}

private lemma parity_reverse_dir (b : Bool) (n i : ℕ) (hi : i + 1 < n) :
    (if i % 2 = 0 then (if (n - 1) % 2 = 0 then b else !b)
      else !(if (n - 1) % 2 = 0 then b else !b)) =
      !(if (n - 2 - i) % 2 = 0 then b else !b) := by
  by_cases hn : (n - 1) % 2 = 0 <;> by_cases hi2 : i % 2 = 0
  · simp [hn, hi2, show (n - 2 - i) % 2 ≠ 0 by omega]
  · simp [hn, hi2, show (n - 2 - i) % 2 = 0 by omega]
  · simp [hn, hi2, show (n - 2 - i) % 2 = 0 by omega]
  · simp [hn, hi2, show (n - 2 - i) % 2 ≠ 0 by omega]

/-- Reversing a vertex list flips the starting parity of `IsAlternatingChain` iff `L.length - 1`
is odd. -/
theorem isAlternatingChain_reverseList_iff {D : Digraph V} {b : Bool} {L : List V} :
    D.IsAlternatingChain (if (L.length - 1) % 2 = 0 then b else !b) L.reverse ↔
      D.IsAlternatingChain b L := by
  suffices h : ∀ (b' : Bool) (M : List V),
      D.IsAlternatingChain b' M →
      D.IsAlternatingChain (if (M.length - 1) % 2 = 0 then b' else !b') M.reverse by
    refine ⟨fun hr ↦ ?_, h b L⟩
    have hr' := h (if (L.length - 1) % 2 = 0 then b else !b) L.reverse hr
    rw [List.reverse_reverse, List.length_reverse] at hr'
    by_cases hpar : (L.length - 1) % 2 = 0 <;> simpa [hpar] using hr'
  intro b' M hM; rw [isAlternatingChain_iff_forall_getElem] at hM ⊢
  intro i hi; rw [List.length_reverse] at hi
  have hstep := hM (M.length - 2 - i) (by omega)
  have hget1 : M.reverse[i]'(by omega) = M[M.length - 1 - i]'(by omega) := by
    simp [List.getElem_reverse]
  have hget2 : M.reverse[i + 1]'(by omega) = M[M.length - 2 - i]'(by omega) := by
    simp [List.getElem_reverse, show M.length - 1 - (i + 1) = M.length - 2 - i by omega]
  have heq : M.length - 2 - i + 1 = M.length - 1 - i := by omega
  simp only [heq] at hstep; rw [hget1, hget2, parity_reverse_dir b' M.length i hi]
  cases hdir : (if (M.length - 2 - i) % 2 = 0 then b' else !b') <;> simpa [hdir] using hstep

/-- Reversing a vertex list preserves `IsAlternatingChain` with endpoint-adjusted starting
direction. -/
theorem isAlternatingChain_reverseList {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingChain b L) :
    D.IsAlternatingChain (if (L.length - 1) % 2 = 0 then b else !b) L.reverse :=
  isAlternatingChain_reverseList_iff.mpr h

/-- Reversing a vertex list preserves `IsAlternatingList` with endpoint-adjusted starting
direction. -/
theorem isAlternatingList_reverseList_iff {D : Digraph V} {b : Bool} {L : List V} :
    D.IsAlternatingList (if (L.length - 1) % 2 = 0 then b else !b) L.reverse ↔
      D.IsAlternatingList b L := by
  simp only [isAlternatingList_iff, ne_eq, List.reverse_eq_nil_iff, List.nodup_reverse,
    isAlternatingChain_reverseList_iff]

/-- Reversing an alternating vertex list yields an alternating vertex list with endpoint-adjusted
starting direction. -/
theorem isAlternatingList_reverseList {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) :
    D.IsAlternatingList (if (L.length - 1) % 2 = 0 then b else !b) L.reverse :=
  isAlternatingList_reverseList_iff.mpr h

private lemma parity_append_ge (b₁ b₂ : Bool) (n i : ℕ) (hi : n ≤ i)
    (hdir : b₂ = if n % 2 = 0 then b₁ else !b₁) :
    (if i % 2 = 0 then b₁ else !b₁) = if (i - n) % 2 = 0 then b₂ else !b₂ := by
  subst hdir
  by_cases hn2 : n % 2 = 0 <;> by_cases hi2 : i % 2 = 0
  · simp [hn2, hi2, show (i - n) % 2 = 0 by omega]
  · simp [hn2, hi2, show (i - n) % 2 ≠ 0 by omega]
  · simp [hn2, hi2, show (i - n) % 2 ≠ 0 by omega]
  · simp [hn2, hi2, show (i - n) % 2 = 0 by omega]

/-- Concatenating two nonempty alternating chains whose boundary arc matches the endpoint parity
yields an alternating chain. -/
theorem isAlternatingChain_append {D : Digraph V} {b₁ b₂ : Bool} {L₁ L₂ : List V}
    (hL₁ : L₁ ≠ []) (hL₂ : L₂ ≠ [])
    (hc₁ : D.IsAlternatingChain b₁ L₁) (hc₂ : D.IsAlternatingChain b₂ L₂)
    (harc : if (if (L₁.length - 1) % 2 = 0 then b₁ else !b₁)
        then D.Adj (L₁.getLast hL₁) (L₂.head hL₂)
        else D.Adj (L₂.head hL₂) (L₁.getLast hL₁))
    (hdir : b₂ = if L₁.length % 2 = 0 then b₁ else !b₁) :
    D.IsAlternatingChain b₁ (L₁ ++ L₂) := by
  rw [isAlternatingChain_iff_forall_getElem] at hc₁ hc₂ ⊢
  intro i hi; rw [List.length_append] at hi
  have hlen₁ : 1 ≤ L₁.length := List.length_pos_iff.mpr hL₁
  have hlen₂ : 1 ≤ L₂.length := List.length_pos_iff.mpr hL₂
  by_cases hi1 : i + 1 < L₁.length
  · simpa [List.getElem_append_left hi1, List.getElem_append_left (Nat.lt_of_succ_lt hi1)]
      using hc₁ i hi1
  · by_cases heq : i + 1 = L₁.length
    · have hget1 : (L₁ ++ L₂)[i]'(by omega) = L₁.getLast hL₁ := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1; omega
      have hget2 : (L₁ ++ L₂)[i + 1]'(by omega) = L₂.head hL₂ := by
        rw [List.getElem_append_right (by omega), List.head_eq_getElem]; simp [heq]
      rwa [hget1, hget2, show i = L₁.length - 1 by omega]
    · have hge : L₁.length ≤ i := by omega
      have hget2 : (L₁ ++ L₂)[i + 1]'(by omega) = L₂[i - L₁.length + 1]'(by omega) := by
        rw [List.getElem_append_right (by omega)]; congr 1; omega
      rw [List.getElem_append_right hge, hget2, parity_append_ge b₁ b₂ L₁.length i hge hdir]
      exact hc₂ (i - L₁.length) (by omega)

/-- Concatenating two disjoint alternating vertex lists whose boundary arc matches the endpoint
parity yields an alternating vertex list. -/
theorem isAlternatingList_append {D : Digraph V} {b₁ b₂ : Bool} {L₁ L₂ : List V}
    (h₁ : D.IsAlternatingList b₁ L₁) (h₂ : D.IsAlternatingList b₂ L₂)
    (hdisj : List.Disjoint L₁ L₂)
    (harc : if (if (L₁.length - 1) % 2 = 0 then b₁ else !b₁)
        then D.Adj (L₁.getLast h₁.ne_nil) (L₂.head h₂.ne_nil)
        else D.Adj (L₂.head h₂.ne_nil) (L₁.getLast h₁.ne_nil))
    (hdir : b₂ = if L₁.length % 2 = 0 then b₁ else !b₁) :
    D.IsAlternatingList b₁ (L₁ ++ L₂) :=
  ⟨List.append_ne_nil_of_left_ne_nil h₁.ne_nil _,
    List.nodup_append.mpr ⟨h₁.nodup, h₂.nodup, List.disjoint_iff_ne.mp hdisj⟩,
    isAlternatingChain_append h₁.ne_nil h₂.ne_nil h₁.isAlternatingChain
      h₂.isAlternatingChain harc hdir⟩

/-- Appending a fresh vertex `u ∉ L` onto the right end of an alternating vertex list `L` with
matching arc orientation yields an alternating vertex list `L ++ [u]`. -/
theorem isAlternatingList_append_singleton {D : Digraph V} {b : Bool} {L : List V} {u : V}
    (hL : D.IsAlternatingList b L) (hu : u ∉ L)
    (harc : if (if (L.length - 1) % 2 = 0 then b else !b)
        then D.Adj (L.getLast hL.ne_nil) u
        else D.Adj u (L.getLast hL.ne_nil)) :
    D.IsAlternatingList b (L ++ [u]) :=
  isAlternatingList_append hL (isAlternatingList_singleton D _ u)
    (List.disjoint_singleton.mpr hu) (by simpa using harc) rfl

end AlternatingReversalAndSplicing

/-! ### Section 2: Maximum Antipath Length -/

section MaxAntipathLength

variable {V W : Type*}

/-- `IsMaxAntipathLength D m` holds when `D` contains an `m`-antipath and no longer antipath. -/
def IsMaxAntipathLength (D : Digraph V) (m : ℕ) : Prop :=
  D.ContainsAntipath m ∧ ∀ m', D.ContainsAntipath m' → m' ≤ m
/-- Definitional unfolding of `IsMaxAntipathLength`. -/
lemma isMaxAntipathLength_def (D : Digraph V) (m : ℕ) :
    IsMaxAntipathLength D m = (D.ContainsAntipath m ∧ ∀ m', D.ContainsAntipath m' → m' ≤ m) :=
  (rfl)
/-- Characterization of `IsMaxAntipathLength`. -/
@[grind =] theorem isMaxAntipathLength_iff {D : Digraph V} {m : ℕ} :
    IsMaxAntipathLength D m ↔ D.ContainsAntipath m ∧ ∀ m', D.ContainsAntipath m' → m' ≤ m := by
  rw [isMaxAntipathLength_def]
theorem IsMaxAntipathLength.containsAntipath {D : Digraph V} {m : ℕ}
    (h : IsMaxAntipathLength D m) : D.ContainsAntipath m := h.1
theorem IsMaxAntipathLength.le_of_containsAntipath {D : Digraph V} {m m' : ℕ}
    (h : IsMaxAntipathLength D m) (hm' : D.ContainsAntipath m') : m' ≤ m := h.2 m' hm'
theorem IsMaxAntipathLength.not_containsAntipath_succ {D : Digraph V} {m : ℕ}
    (h : IsMaxAntipathLength D m) : ¬ D.ContainsAntipath (m + 1) :=
  fun hs ↦ Nat.not_succ_le_self m (h.le_of_containsAntipath hs)
theorem IsMaxAntipathLength.not_containsAntipath_of_lt {D : Digraph V} {m m' : ℕ}
    (h : IsMaxAntipathLength D m) (hlt : m < m') : ¬ D.ContainsAntipath m' :=
  fun hm' ↦ Nat.not_le_of_gt hlt (h.le_of_containsAntipath hm')
theorem IsMaxAntipathLength.unique {D : Digraph V} {m₁ m₂ : ℕ}
    (h₁ : IsMaxAntipathLength D m₁) (h₂ : IsMaxAntipathLength D m₂) : m₁ = m₂ :=
  Nat.le_antisymm (h₂.le_of_containsAntipath h₁.containsAntipath)
    (h₁.le_of_containsAntipath h₂.containsAntipath)

/-- A digraph has maximum antipath length `m` iff it contains an `m`-antipath and no
`(m + 1)`-antipath. -/
theorem isMaxAntipathLength_iff_not_succ {D : Digraph V} {m : ℕ} :
    IsMaxAntipathLength D m ↔ D.ContainsAntipath m ∧ ¬ D.ContainsAntipath (m + 1) := by
  refine ⟨fun h ↦ ⟨h.containsAntipath, h.not_containsAntipath_succ⟩, fun ⟨hm, hno⟩ ↦ ⟨hm, ?_⟩⟩
  intro m' hm'; by_contra hlt; exact hno (hm'.of_le (by omega))

@[simp] theorem isMaxAntipathLength_reverse_iff {D : Digraph V} {m : ℕ} :
    IsMaxAntipathLength D.reverse m ↔ IsMaxAntipathLength D m := by
  simp only [isMaxAntipathLength_iff, containsAntipath_reverse_iff]

/-- Digraph isomorphisms preserve and reflect `IsMaxAntipathLength`. -/
theorem iso_isMaxAntipathLength_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (m : ℕ) :
    IsMaxAntipathLength D m ↔ IsMaxAntipathLength E m := by
  rw [isMaxAntipathLength_iff, isMaxAntipathLength_iff]
  exact and_congr (φ.containsAntipath_iff m)
    (forall_congr' fun k ↦ imp_congr_left (φ.containsAntipath_iff k))

private lemma containsAntipath_card_lt [Fintype V] {D : Digraph V} {m : ℕ}
    (h : D.ContainsAntipath m) : m < Fintype.card V := by
  obtain ⟨_, ⟨f⟩⟩ := h; have hcard := f.card_le; rw [Fintype.card_fin] at hcard; omega

/-- Every nonempty finite digraph admits a maximum antipath length. -/
theorem exists_isMaxAntipathLength [Finite V] [Nonempty V] (D : Digraph V) :
    ∃ m, IsMaxAntipathLength D m := by
  classical
  cases nonempty_fintype V
  let S : Finset ℕ := (Finset.range (Fintype.card V)).filter fun m ↦ D.ContainsAntipath m
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr Fintype.card_pos,
    by simpa using (isAlternatingList_singleton D true v₀).containsAntipath⟩⟩
  exact ⟨S.max' hne, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2, fun m' hm' ↦
    Finset.le_max' S m'
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (containsAntipath_card_lt hm'), hm'⟩)⟩

/-- Every finite oriented digraph with `1 ≤ D.minPseudoSemidegree` admits a maximum antipath length
`m ≥ 1`. -/
theorem exists_isMaxAntipathLength_of_one_le_pseudoSemidegree [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hp : 1 ≤ D.minPseudoSemidegree) :
    ∃ m, 1 ≤ m ∧ IsMaxAntipathLength D m := by
  have h1 := containsAntipath_one_of_one_le_minPseudoSemidegree hD hp
  have ⟨_, ⟨f⟩⟩ := h1; obtain ⟨m, hm⟩ := @exists_isMaxAntipathLength V _ ⟨f 0⟩ D
  exact ⟨m, hm.le_of_containsAntipath h1, hm⟩

end MaxAntipathLength

/-! ### Section 3: Antipath Blow-ups -/

section AntipathBlowup

variable {V : Type*}

/-- `IsAntipathBlowupFamily D ℓ S` holds when `S : Fin (2 * ℓ + 2) → Finset V` consists of
nonempty pairwise disjoint vertex sets such that every transversal `u` with `u i ∈ S i` forms an
alternating list in `D` starting with a forward arc. -/
def IsAntipathBlowupFamily (D : Digraph V) (ℓ : ℕ) (S : Fin (2 * ℓ + 2) → Finset V) : Prop :=
  (∀ i, (S i).Nonempty) ∧ Pairwise (Disjoint on S) ∧
    ∀ u : Fin (2 * ℓ + 2) → V, (∀ i, u i ∈ S i) → D.IsAlternatingList true (List.ofFn u)
/-- Definitional unfolding of `IsAntipathBlowupFamily`. -/
lemma isAntipathBlowupFamily_def (D : Digraph V) (ℓ : ℕ) (S : Fin (2 * ℓ + 2) → Finset V) :
    IsAntipathBlowupFamily D ℓ S =
      ((∀ i, (S i).Nonempty) ∧ Pairwise (Disjoint on S) ∧
        ∀ u : Fin (2 * ℓ + 2) → V, (∀ i, u i ∈ S i) → D.IsAlternatingList true (List.ofFn u)) :=
  (rfl)
/-- Characterization of `IsAntipathBlowupFamily`. -/
@[simp, grind =] theorem isAntipathBlowupFamily_iff {D : Digraph V} {ℓ : ℕ}
    {S : Fin (2 * ℓ + 2) → Finset V} :
    IsAntipathBlowupFamily D ℓ S ↔
      (∀ i, (S i).Nonempty) ∧ Pairwise (Disjoint on S) ∧
        ∀ u : Fin (2 * ℓ + 2) → V, (∀ i, u i ∈ S i) → D.IsAlternatingList true (List.ofFn u) := by
  rw [isAntipathBlowupFamily_def]

/-- Reversing the order of a blow-up family `S` gives a blow-up family in `D.reverse`. -/
theorem IsAntipathBlowupFamily.reverse {D : Digraph V} {ℓ : ℕ}
    {S : Fin (2 * ℓ + 2) → Finset V} (h : IsAntipathBlowupFamily D ℓ S) :
    IsAntipathBlowupFamily D.reverse ℓ (S ∘ Fin.rev) := by
  refine ⟨fun i ↦ h.1 i.rev, fun i j hij ↦ h.2.1 (Fin.rev_injective.ne hij), fun u hu ↦ ?_⟩
  have hu' : ∀ i, (u ∘ Fin.rev) i ∈ S i := fun i ↦ by simpa [Fin.rev_rev] using hu i.rev
  have hL := isAlternatingList_reverseList (h.2.2 (u ∘ Fin.rev) hu')
  have hpar : ((List.ofFn (u ∘ Fin.rev)).length - 1) % 2 ≠ 0 := by rw [List.length_ofFn]; omega
  simp only [hpar, ↓reduceIte] at hL
  have hrev_eq : (List.ofFn (u ∘ Fin.rev)).reverse = List.ofFn u := by
    apply List.ext_getElem (by simp) fun i hi1 _ ↦ by
      rw [List.length_reverse, List.length_ofFn] at hi1
      simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, comp_apply, Fin.rev]
      congr 1; apply Fin.ext; simp; omega
  rw [hrev_eq] at hL
  exact isAlternatingList_reverse_iff.mpr (by simpa using hL)

/-- Family of `2 * ℓ + 2` vertex sets putting `V₀` at `0`, `V_last` at `Fin.last (2 * ℓ + 1)`,
and singletons `{v ⟨j, hj⟩}` at intermediate positions `⟨j + 1, _⟩`. -/
def twoEndBlowupFamily {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (V_last : Finset V) :
    Fin (2 * ℓ + 2) → Finset V :=
  Fin.cases V₀ (Fin.snoc (fun j ↦ {v j}) V_last)
/-- Definitional unfolding of `twoEndBlowupFamily`. -/
lemma twoEndBlowupFamily_def {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (V_last : Finset V) :
    twoEndBlowupFamily V₀ v V_last = Fin.cases V₀ (Fin.snoc (fun j ↦ {v j}) V_last) := (rfl)
@[simp] theorem twoEndBlowupFamily_zero {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) : twoEndBlowupFamily V₀ v V_last 0 = V₀ := by
  rw [twoEndBlowupFamily_def]; rfl
@[simp] theorem twoEndBlowupFamily_last {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) : twoEndBlowupFamily V₀ v V_last (Fin.last (2 * ℓ + 1)) = V_last := by
  rw [twoEndBlowupFamily_def, ← Fin.succ_last]; dsimp only; rw [Fin.cases_succ, Fin.snoc_last]
@[simp] theorem twoEndBlowupFamily_succ {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) (j : Fin (2 * ℓ)) :
    twoEndBlowupFamily V₀ v V_last j.castSucc.succ = {v j} := by
  rw [twoEndBlowupFamily_def]; dsimp only; rw [Fin.cases_succ, Fin.snoc_castSucc]
theorem twoEndBlowupFamily_mk_succ {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) {j : ℕ} (hj : j < 2 * ℓ) :
    twoEndBlowupFamily V₀ v V_last ⟨j + 1, by omega⟩ = {v ⟨j, hj⟩} :=
  twoEndBlowupFamily_succ V₀ v V_last ⟨j, hj⟩
@[simp] theorem twoEndBlowupFamily_comp_rev {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) :
    twoEndBlowupFamily V₀ v V_last ∘ Fin.rev = twoEndBlowupFamily V_last (v ∘ Fin.rev) V₀ := by
  funext i; refine Fin.cases (by simp [Fin.rev_zero]) (fun i' ↦ Fin.lastCases ?_ (fun j ↦ ?_) i') i
  · change twoEndBlowupFamily V₀ v V_last (Fin.last (2 * ℓ)).succ.rev =
      twoEndBlowupFamily V_last (v ∘ Fin.rev) V₀ (Fin.last (2 * ℓ)).succ
    rw [Fin.succ_last, Fin.rev_last, twoEndBlowupFamily_zero, twoEndBlowupFamily_last]
  · change twoEndBlowupFamily V₀ v V_last (j.castSucc.succ).rev =
      twoEndBlowupFamily V_last (v ∘ Fin.rev) V₀ j.castSucc.succ
    rw [show (j.castSucc.succ : Fin (2 * ℓ + 2)).rev = j.rev.castSucc.succ from
      Fin.ext (by simp [Fin.rev]; omega), twoEndBlowupFamily_succ, twoEndBlowupFamily_succ]; rfl

/-- `IsTwoEndAntipathBlowup D ℓ V₀ v V_last` holds when `V₀` and `V_last` blow up the endpoints
of the antipath whose internal vertices are `v : Fin (2 * ℓ) → V`. -/
def IsTwoEndAntipathBlowup (D : Digraph V) (ℓ : ℕ) (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) : Prop :=
  IsAntipathBlowupFamily D ℓ (twoEndBlowupFamily V₀ v V_last)
/-- Definitional unfolding of `IsTwoEndAntipathBlowup`. -/
lemma isTwoEndAntipathBlowup_def (D : Digraph V) (ℓ : ℕ) (V₀ : Finset V) (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) :
    IsTwoEndAntipathBlowup D ℓ V₀ v V_last =
      IsAntipathBlowupFamily D ℓ (twoEndBlowupFamily V₀ v V_last) := (rfl)
/-- Unfolding `IsTwoEndAntipathBlowup` into `IsAntipathBlowupFamily`. -/
theorem isTwoEndAntipathBlowup_iff {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} :
    IsTwoEndAntipathBlowup D ℓ V₀ v V_last ↔
      IsAntipathBlowupFamily D ℓ (twoEndBlowupFamily V₀ v V_last) := by
  rw [isTwoEndAntipathBlowup_def]

/-- The finite set of internal vertices `Finset.univ.image v` of a two-end antipath blow-up. -/
noncomputable def blowupMidFinset {ℓ : ℕ} (v : Fin (2 * ℓ) → V) : Finset V := by
  classical exact Finset.univ.image v
/-- Definitional unfolding of `blowupMidFinset`. -/
lemma blowupMidFinset_def {ℓ : ℕ} (v : Fin (2 * ℓ) → V) :
    blowupMidFinset v = by classical exact Finset.univ.image v := (rfl)
@[simp, grind =] theorem mem_blowupMidFinset {ℓ : ℕ} {v : Fin (2 * ℓ) → V} {x : V} :
    x ∈ blowupMidFinset v ↔ ∃ i : Fin (2 * ℓ), v i = x := by classical simp [blowupMidFinset_def]
theorem card_blowupMidFinset_of_injective {ℓ : ℕ} {v : Fin (2 * ℓ) → V} (hv : Injective v) :
    #(blowupMidFinset v) = 2 * ℓ := by
  classical rw [blowupMidFinset_def, Finset.card_image_of_injective _ hv, Finset.card_fin]
@[simp] theorem blowupMidFinset_comp_rev {ℓ : ℕ} (v : Fin (2 * ℓ) → V) :
    blowupMidFinset (v ∘ Fin.rev) = blowupMidFinset v := by
  classical ext x; simp only [mem_blowupMidFinset, comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa [Fin.rev_rev] using hi⟩⟩

private def twoEndTransversal {ℓ : ℕ} (x : V) (v : Fin (2 * ℓ) → V) (y : V) :
    Fin (2 * ℓ + 2) → V := Fin.cases x (Fin.snoc v y)
private lemma twoEndTransversal_zero {ℓ : ℕ} (x : V) (v : Fin (2 * ℓ) → V) (y : V) :
    twoEndTransversal x v y 0 = x := rfl
private lemma twoEndTransversal_last {ℓ : ℕ} (x : V) (v : Fin (2 * ℓ) → V) (y : V) :
    twoEndTransversal x v y (Fin.last (2 * ℓ + 1)) = y := by
  rw [twoEndTransversal, ← Fin.succ_last, Fin.cases_succ, Fin.snoc_last]
private lemma twoEndTransversal_mk_succ {ℓ : ℕ} (x : V) (v : Fin (2 * ℓ) → V) (y : V)
    {j : ℕ} (hj : j < 2 * ℓ) : twoEndTransversal x v y ⟨j + 1, by omega⟩ = v ⟨j, hj⟩ := by
  change Fin.cases x (Fin.snoc v y) (⟨j, hj⟩ : Fin (2 * ℓ)).castSucc.succ = v ⟨j, hj⟩
  rw [Fin.cases_succ, Fin.snoc_castSucc]

private lemma list_ofFn_twoEndTransversal {ℓ : ℕ} (x : V) (v : Fin (2 * ℓ) → V) (y : V) :
    List.ofFn (twoEndTransversal x v y) = [x] ++ List.ofFn v ++ [y] := by
  have hsnoc : List.ofFn (Fin.snoc v y : Fin (2 * ℓ + 1) → V) = List.ofFn v ++ [y] := by
    apply List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    rw [List.length_ofFn] at hi1; rw [List.getElem_ofFn]
    by_cases hi : i < 2 * ℓ
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn,
        show (⟨i, hi1⟩ : Fin (2 * ℓ + 1)) = (⟨i, hi⟩ : Fin (2 * ℓ)).castSucc from rfl,
        Fin.snoc_castSucc]
    · have hil : i = 2 * ℓ := by omega
      subst hil
      have hle : (List.ofFn v).length ≤ 2 * ℓ := by simp
      rw [List.getElem_append_right hle]; simp only [List.length_ofFn, tsub_self,
        List.getElem_singleton, show (⟨2 * ℓ, hi1⟩ : Fin (2 * ℓ + 1)) = Fin.last (2 * ℓ) from rfl,
        Fin.snoc_last]
  change List.ofFn (Fin.cases x (Fin.snoc v y)) = [x] ++ List.ofFn v ++ [y]
  rw [List.ofFn_succ]; simp only [Fin.cases_zero, Fin.cases_succ, hsnoc, List.cons_append,
    List.nil_append]

private lemma twoEndTransversal_mem {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} {x y : V} (hx : x ∈ V₀) (hy : y ∈ V_last) :
    ∀ i : Fin (2 * ℓ + 2), twoEndTransversal x v y i ∈ twoEndBlowupFamily V₀ v V_last i := by
  intro i; refine Fin.cases (by simpa [twoEndTransversal] using hx)
    (fun i' ↦ Fin.lastCases ?_ (fun j ↦ ?_) i') i
  · change Fin.cases x (Fin.snoc v y) (Fin.last (2 * ℓ)).succ ∈
      twoEndBlowupFamily V₀ v V_last (Fin.last (2 * ℓ)).succ
    rw [Fin.succ_last, twoEndBlowupFamily_last]; simpa [twoEndTransversal, ← Fin.succ_last] using hy
  · change Fin.cases x (Fin.snoc v y) j.castSucc.succ ∈
      twoEndBlowupFamily V₀ v V_last j.castSucc.succ
    rw [twoEndBlowupFamily_succ, Fin.cases_succ, Fin.snoc_castSucc, Finset.mem_singleton]

namespace IsTwoEndAntipathBlowup

theorem left_nonempty {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) : V₀.Nonempty := by
  simpa using (isTwoEndAntipathBlowup_iff.mp h).1 0
theorem right_nonempty {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) : V_last.Nonempty := by
  simpa using (isTwoEndAntipathBlowup_iff.mp h).1 (Fin.last (2 * ℓ + 1))
theorem disjoint_ends {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) : Disjoint V₀ V_last := by
  have hne : (0 : Fin (2 * ℓ + 2)) ≠ Fin.last (2 * ℓ + 1) :=
    Fin.ne_of_lt (by rw [Fin.lt_def]; simp)
  simpa [Function.onFun] using (isTwoEndAntipathBlowup_iff.mp h).2.1 hne
theorem injective_mid {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) : Injective v := by
  intro i j hij; by_contra hne
  have hdisj := (isTwoEndAntipathBlowup_iff.mp h).2.1
    (fun heq ↦ hne (Fin.castSucc_inj.mp (Fin.succ_inj.mp heq)))
  simp only [Function.onFun, twoEndBlowupFamily_succ, hij] at hdisj
  exact Finset.disjoint_singleton.mp hdisj rfl
theorem nodup_ofFn_mid {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) : (List.ofFn v).Nodup :=
  List.nodup_ofFn.mpr h.injective_mid
theorem card_blowupMidFinset {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) :
    #(blowupMidFinset v) = 2 * ℓ := card_blowupMidFinset_of_injective h.injective_mid
theorem disjoint_left_mid {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) :
    Disjoint V₀ (blowupMidFinset v) := Finset.disjoint_left.mpr fun _ hx0 hxmid ↦ by
  obtain ⟨i, rfl⟩ := mem_blowupMidFinset.mp hxmid
  have hdisj := (isTwoEndAntipathBlowup_iff.mp h).2.1 (Fin.succ_ne_zero i.castSucc).symm
  simp only [Function.onFun, twoEndBlowupFamily_zero, twoEndBlowupFamily_succ] at hdisj
  exact Finset.disjoint_singleton_right.mp hdisj hx0
theorem disjoint_right_mid {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) :
    Disjoint V_last (blowupMidFinset v) := Finset.disjoint_left.mpr fun _ hyL hymid ↦ by
  obtain ⟨i, rfl⟩ := mem_blowupMidFinset.mp hymid
  have hne : (Fin.last (2 * ℓ + 1) : Fin (2 * ℓ + 2)) ≠ i.castSucc.succ := by
    intro heq; have := congrArg Fin.val heq; simp at this; omega
  have hdisj := (isTwoEndAntipathBlowup_iff.mp h).2.1 hne
  simp only [Function.onFun, twoEndBlowupFamily_last, twoEndBlowupFamily_succ] at hdisj
  exact Finset.disjoint_singleton_right.mp hdisj hyL
theorem notMem_left_mid {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (i : Fin (2 * ℓ)) :
    v i ∉ V₀ := Finset.disjoint_right.mp h.disjoint_left_mid (mem_blowupMidFinset.mpr ⟨i, rfl⟩)
theorem notMem_right_mid {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (i : Fin (2 * ℓ)) :
    v i ∉ V_last := Finset.disjoint_right.mp h.disjoint_right_mid (mem_blowupMidFinset.mpr ⟨i, rfl⟩)

/-- Every transversal `(x, v, y)` with `x ∈ V₀` and `y ∈ V_last` yields a forward-starting
alternating list `[x] ++ List.ofFn v ++ [y]` in `D`. -/
theorem isAlternatingList_of_mem {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {x y : V} (hx : x ∈ V₀) (hy : y ∈ V_last) :
    D.IsAlternatingList true ([x] ++ List.ofFn v ++ [y]) := by
  rw [← list_ofFn_twoEndTransversal]
  exact (isTwoEndAntipathBlowup_iff.mp h).2.2 (twoEndTransversal x v y)
    (twoEndTransversal_mem hx hy)

private lemma twoEndTransversal_adj_step {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {x y : V} (hx : x ∈ V₀) (hy : y ∈ V_last) (i : ℕ) (hi : i + 1 < 2 * ℓ + 2) :
    if i % 2 = 0 then
      D.Adj (twoEndTransversal x v y ⟨i, by omega⟩) (twoEndTransversal x v y ⟨i + 1, hi⟩)
    else
      D.Adj (twoEndTransversal x v y ⟨i + 1, hi⟩) (twoEndTransversal x v y ⟨i, by omega⟩) := by
  have hL := ((isTwoEndAntipathBlowup_iff.mp h).2.2 (twoEndTransversal x v y)
    (twoEndTransversal_mem hx hy)).isAlternatingChain
  rw [isAlternatingChain_iff_forall_getElem] at hL
  have hstep := hL i (by simpa using hi); simp only [List.getElem_ofFn] at hstep
  by_cases hp : i % 2 = 0
  · simp only [hp, ↓reduceIte] at hstep ⊢; exact hstep
  · simp only [hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hstep ⊢; exact hstep

theorem adj_left_first {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hℓ : 1 ≤ ℓ)
    {x : V} (hx : x ∈ V₀) : D.Adj x (v ⟨0, by omega⟩) := by
  obtain ⟨y, hy⟩ := h.right_nonempty
  simpa [show twoEndTransversal x v y 0 = x from rfl,
    show twoEndTransversal x v y 1 = v ⟨0, by omega⟩ from
      twoEndTransversal_mk_succ x v y (j := 0) (by omega)] using
    twoEndTransversal_adj_step h hx hy 0 (by omega)
theorem adj_last_right {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hℓ : 1 ≤ ℓ)
    {y : V} (hy : y ∈ V_last) : D.Adj (v ⟨2 * ℓ - 1, by omega⟩) y := by
  obtain ⟨x, hx⟩ := h.left_nonempty
  have hstep := twoEndTransversal_adj_step h hx hy (2 * ℓ) (by omega)
  simp only [Nat.mul_mod_right 2 ℓ, ↓reduceIte] at hstep
  rwa [show (⟨2 * ℓ, by omega⟩ : Fin (2 * ℓ + 2)) = ⟨(2 * ℓ - 1) + 1, by omega⟩ from
    Fin.ext (by simp; omega), twoEndTransversal_mk_succ x v y (by omega),
    show (⟨2 * ℓ + 1, _⟩ : Fin (2 * ℓ + 2)) = Fin.last (2 * ℓ + 1) from rfl,
    twoEndTransversal_last] at hstep
theorem adj_even_prev {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) {i : ℕ}
    (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    D.Adj (v ⟨2 * i - 1, by omega⟩) (v ⟨2 * i - 2, by omega⟩) := by
  obtain ⟨x, hx⟩ := h.left_nonempty; obtain ⟨y, hy⟩ := h.right_nonempty
  have hstep := twoEndTransversal_adj_step h hx hy (2 * i - 1) (by omega)
  simp only [show (2 * i - 1) % 2 ≠ 0 by omega, ↓reduceIte] at hstep
  rwa [show (⟨2 * i - 1, by omega⟩ : Fin (2 * ℓ + 2)) = ⟨(2 * i - 2) + 1, by omega⟩ from
    Fin.ext (by simp; omega),
    show (⟨2 * i - 1 + 1, by omega⟩ : Fin (2 * ℓ + 2)) = ⟨(2 * i - 1) + 1, by omega⟩ from rfl,
    twoEndTransversal_mk_succ x v y (by omega), twoEndTransversal_mk_succ x v y (by omega)] at hstep
theorem adj_even_next {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) {i : ℕ}
    (hi1 : 1 ≤ i) (hiℓ : i < ℓ) :
    D.Adj (v ⟨2 * i - 1, by omega⟩) (v ⟨2 * i, by omega⟩) := by
  obtain ⟨x, hx⟩ := h.left_nonempty; obtain ⟨y, hy⟩ := h.right_nonempty
  have hstep := twoEndTransversal_adj_step h hx hy (2 * i) (by omega)
  simp only [Nat.mul_mod_right 2 i, ↓reduceIte] at hstep
  rwa [show (⟨2 * i, by omega⟩ : Fin (2 * ℓ + 2)) = ⟨(2 * i - 1) + 1, by omega⟩ from
    Fin.ext (by simp; omega),
    twoEndTransversal_mk_succ x v y (by omega), twoEndTransversal_mk_succ x v y (by omega)] at hstep
theorem isAlternatingChain_mid {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) :
    D.IsAlternatingChain false (List.ofFn v) := by
  rw [isAlternatingChain_iff_forall_getElem]; intro j hj; rw [List.length_ofFn] at hj
  simp only [List.getElem_ofFn]
  by_cases hp : j % 2 = 0
  · simp only [hp, ↓reduceIte]
    simpa [show 2 * (j / 2 + 1) - 1 = j + 1 by omega, show 2 * (j / 2 + 1) - 2 = j by omega] using
      h.adj_even_prev (i := j / 2 + 1) (by omega) (by omega)
  · simp only [hp, ↓reduceIte]
    simpa [show 2 * ((j + 1) / 2) - 1 = j by omega, show 2 * ((j + 1) / 2) = j + 1 by omega] using
      h.adj_even_next (i := (j + 1) / 2) (by omega) (by omega)
/-- Every two-end antipath blow-up of parameter `ℓ` witnesses a `(2 * ℓ + 1)`-antipath in `D`. -/
theorem containsAntipath {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) :
    D.ContainsAntipath (2 * ℓ + 1) := by
  obtain ⟨x, hx⟩ := h.left_nonempty; obtain ⟨y, hy⟩ := h.right_nonempty
  exact (show ([x] ++ List.ofFn v ++ [y]).length - 1 = 2 * ℓ + 1 by simp) ▸
    (h.isAlternatingList_of_mem hx hy).containsAntipath

end IsTwoEndAntipathBlowup

/-- Explicit structural characterization of `IsTwoEndAntipathBlowup` for `1 ≤ ℓ`. -/
theorem isTwoEndAntipathBlowup_iff_of_pos {D : Digraph V} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V} :
    IsTwoEndAntipathBlowup D ℓ V₀ v V_last ↔
      V₀.Nonempty ∧ V_last.Nonempty ∧ Disjoint V₀ V_last ∧ Injective v ∧
        Disjoint V₀ (blowupMidFinset v) ∧ Disjoint V_last (blowupMidFinset v) ∧
        D.IsAlternatingChain false (List.ofFn v) ∧
        (∀ x ∈ V₀, D.Adj x (v ⟨0, by omega⟩)) ∧
        (∀ y ∈ V_last, D.Adj (v ⟨2 * ℓ - 1, by omega⟩) y) := by
  refine ⟨fun h ↦ ⟨h.left_nonempty, h.right_nonempty, h.disjoint_ends, h.injective_mid,
    h.disjoint_left_mid, h.disjoint_right_mid, h.isAlternatingChain_mid,
    fun _ hx ↦ h.adj_left_first hℓ hx, fun _ hy ↦ h.adj_last_right hℓ hy⟩, ?_⟩
  rintro ⟨hV₀, hV_last, hdisj_ends, hinv, hdisj_l, hdisj_r, hchain, hleft, hright⟩
  rw [isTwoEndAntipathBlowup_iff, isAntipathBlowupFamily_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun u hu ↦ ?_⟩
  · refine Fin.cases hV₀ (Fin.lastCases ?_ fun _ ↦ ?_) i
    · rw [Fin.succ_last, twoEndBlowupFamily_last]; exact hV_last
    · rw [twoEndBlowupFamily_succ]; exact Finset.singleton_nonempty _
  · have hclass : ∀ c : Fin (2 * ℓ + 2),
        (c = 0 ∧ twoEndBlowupFamily V₀ v V_last c = V₀) ∨
        (c = Fin.last (2 * ℓ + 1) ∧ twoEndBlowupFamily V₀ v V_last c = V_last) ∨
        ∃ k : Fin (2 * ℓ), c = k.castSucc.succ ∧
          twoEndBlowupFamily V₀ v V_last c = {v k} :=
      Fin.cases (.inl ⟨rfl, twoEndBlowupFamily_zero _ _ _⟩)
        (Fin.lastCases (.inr (.inl ⟨Fin.succ_last _,
        twoEndBlowupFamily_last _ _ _⟩)) fun k ↦ .inr (.inr ⟨k, rfl,
        twoEndBlowupFamily_succ _ _ _ _⟩))
    have hmid_mem : ∀ k, v k ∈ blowupMidFinset v := fun k ↦ mem_blowupMidFinset.mpr ⟨k, rfl⟩
    rcases hclass i with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨ki, rfl, hi⟩ <;>
      rcases hclass j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨kj, rfl, hj⟩ <;>
      simp only [Function.onFun, hi, hj]
    exacts [absurd rfl hij, hdisj_ends,
      Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj_l (hmid_mem kj)),
      hdisj_ends.symm, absurd rfl hij,
      Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj_r (hmid_mem kj)),
      Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hdisj_l (hmid_mem ki)),
      Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hdisj_r (hmid_mem ki)),
      Finset.disjoint_singleton.mpr (hinv.ne fun heq ↦ hij (by subst heq; rfl))]
  · have hx : u 0 ∈ V₀ := by simpa using hu 0
    have hy : u (Fin.last (2 * ℓ + 1)) ∈ V_last := by simpa using hu (Fin.last (2 * ℓ + 1))
    have hu_eq : u = twoEndTransversal (u 0) v (u (Fin.last (2 * ℓ + 1))) := by
      funext i; refine Fin.cases rfl (fun i' ↦ Fin.lastCases ?_ (fun j ↦ ?_) i') i
      · dsimp only [twoEndTransversal]; rw [Fin.cases_succ, Fin.snoc_last, Fin.succ_last]
      · have hj := hu j.castSucc.succ
        simp only [twoEndBlowupFamily_succ, Finset.mem_singleton] at hj
        simpa [twoEndTransversal] using hj
    rw [hu_eq, list_ofFn_twoEndTransversal]
    have hmid_list : D.IsAlternatingList false (List.ofFn v) :=
      ⟨fun hnil ↦ by have hlen := congrArg List.length hnil; simp at hlen; omega,
        List.nodup_ofFn.mpr hinv, hchain⟩
    have hx_not : u 0 ∉ List.ofFn v := fun hm ↦ let ⟨j, hj⟩ := List.mem_ofFn.mp hm
      Finset.disjoint_left.mp hdisj_l hx (mem_blowupMidFinset.mpr ⟨j, hj⟩)
    have hcons : D.IsAlternatingList true (u 0 :: List.ofFn v) :=
      hmid_list.cons hx_not (by rw [List.head_eq_getElem, List.getElem_ofFn]; exact hleft (u 0) hx)
    have hy_not : u (Fin.last (2 * ℓ + 1)) ∉ u 0 :: List.ofFn v := by
      rw [List.mem_cons]; rintro (heq | hm)
      · exact Finset.disjoint_left.mp hdisj_ends hx (heq ▸ hy)
      · exact Finset.disjoint_right.mp hdisj_r
          (mem_blowupMidFinset.mpr ⟨_, (List.mem_ofFn.mp hm).choose_spec⟩) hy
    have hfinal := isAlternatingList_append_singleton hcons hy_not (by
      have hlast : (u 0 :: List.ofFn v).getLast hcons.ne_nil = v ⟨2 * ℓ - 1, by omega⟩ := by
        rw [List.getLast_cons hmid_list.ne_nil, List.getLast_eq_getElem, List.getElem_ofFn]
        congr 1; apply Fin.ext; simp
      rw [hlast]; simpa using hright (u (Fin.last (2 * ℓ + 1))) hy)
    simpa [List.append_assoc] using hfinal

/-- Explicit characterization of `IsTwoEndAntipathBlowup` when `ℓ = 0`. -/
theorem isTwoEndAntipathBlowup_zero_iff {D : Digraph V} {V₀ : Finset V} {v : Fin (2 * 0) → V}
    {V_last : Finset V} :
    IsTwoEndAntipathBlowup D 0 V₀ v V_last ↔
      V₀.Nonempty ∧ V_last.Nonempty ∧ Disjoint V₀ V_last ∧ ∀ x ∈ V₀, ∀ y ∈ V_last, D.Adj x y := by
  have hlast1 : (1 : Fin 2) = Fin.last 1 := rfl
  refine ⟨fun h ↦ ⟨h.left_nonempty, h.right_nonempty, h.disjoint_ends, fun x hx y hy ↦ by
    have hnil : List.ofFn v = [] := by simp
    simpa [hnil] using (h.isAlternatingList_of_mem hx hy).isAlternatingChain⟩, ?_⟩
  rintro ⟨hV₀, hV_last, hdisj, hadj⟩
  rw [isTwoEndAntipathBlowup_iff, isAntipathBlowupFamily_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun u hu ↦ ?_⟩
  · fin_cases i
    · simpa using hV₀
    · change (twoEndBlowupFamily V₀ v V_last 1).Nonempty
      rw [hlast1, twoEndBlowupFamily_last]; exact hV_last
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change Disjoint (twoEndBlowupFamily V₀ v V_last 0) (twoEndBlowupFamily V₀ v V_last 1)
      rw [hlast1, twoEndBlowupFamily_zero, twoEndBlowupFamily_last]; exact hdisj
    · change Disjoint (twoEndBlowupFamily V₀ v V_last 1) (twoEndBlowupFamily V₀ v V_last 0)
      rw [hlast1, twoEndBlowupFamily_zero, twoEndBlowupFamily_last]; exact hdisj.symm
    · exact absurd rfl hij
  · have hx : u 0 ∈ V₀ := by simpa using hu 0
    have hy : u 1 ∈ V_last := by have h1 := hu 1; rwa [hlast1, twoEndBlowupFamily_last] at h1
    have hof : List.ofFn u = [u 0, u 1] := List.ofFn_succ.trans (by simp)
    rw [hof]
    exact isAlternatingList_pair (fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy))
      (hadj (u 0) hx (u 1) hy)

/-- Construct a two-end antipath blow-up from a vertex list `L` of length `2 * ℓ` (`1 ≤ ℓ`). -/
theorem IsTwoEndAntipathBlowup.ofList {D : Digraph V} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {V₀ V_last : Finset V} {L : List V} (hV₀ : V₀.Nonempty) (hV_last : V_last.Nonempty)
    (hdisj_ends : Disjoint V₀ V_last) (hlen : L.length = 2 * ℓ) (hnodup : L.Nodup)
    (hchain : D.IsAlternatingChain false L)
    (hdisj_left : ∀ x ∈ V₀, x ∉ L) (hdisj_right : ∀ y ∈ V_last, y ∉ L)
    (harc_left : ∀ x ∈ V₀, D.Adj x (L[0]'(by omega)))
    (harc_right : ∀ y ∈ V_last, D.Adj (L[2 * ℓ - 1]'(by omega)) y) :
    IsTwoEndAntipathBlowup D ℓ V₀ (fun i : Fin (2 * ℓ) ↦ L[i.val]'(by omega)) V_last := by
  have hv_ofFn : List.ofFn (fun i : Fin (2 * ℓ) ↦ L[i.val]'(by omega)) = L := by
    apply List.ext_getElem <;> simp [hlen]
  rw [isTwoEndAntipathBlowup_iff_of_pos hℓ]
  refine ⟨hV₀, hV_last, hdisj_ends, fun _ _ hij ↦ Fin.ext (hnodup.getElem_inj_iff.mp hij),
    Finset.disjoint_left.mpr fun _ hx hmid ↦ ?_, Finset.disjoint_left.mpr fun _ hy hmid ↦ ?_,
    ?_, harc_left, harc_right⟩
  · obtain ⟨_, rfl⟩ := mem_blowupMidFinset.mp hmid; exact hdisj_left _ hx (List.getElem_mem _)
  · obtain ⟨_, rfl⟩ := mem_blowupMidFinset.mp hmid; exact hdisj_right _ hy (List.getElem_mem _)
  · rwa [hv_ofFn]

/-- Shrinking the end sets `V₀' ⊆ V₀` and `V_last' ⊆ V_last` (while keeping them nonempty)
preserves `IsTwoEndAntipathBlowup`. -/
theorem IsTwoEndAntipathBlowup.mono_ends {D : Digraph V} {ℓ : ℕ} {V₀ V₀' V_last V_last' : Finset V}
    {v : Fin (2 * ℓ) → V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (h₀ne : V₀'.Nonempty) (hlne : V_last'.Nonempty) (h₀sub : V₀' ⊆ V₀) (hlsub : V_last' ⊆ V_last) :
    IsTwoEndAntipathBlowup D ℓ V₀' v V_last' := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [isTwoEndAntipathBlowup_zero_iff] at h ⊢
    exact ⟨h₀ne, hlne, h.2.2.1.mono h₀sub hlsub, fun x hx y hy ↦ h.2.2.2 x (h₀sub hx) y (hlsub hy)⟩
  · rw [isTwoEndAntipathBlowup_iff_of_pos hℓ] at h ⊢
    exact ⟨h₀ne, hlne, h.2.2.1.mono h₀sub hlsub, h.2.2.2.1, h.2.2.2.2.1.mono_left h₀sub,
      h.2.2.2.2.2.1.mono_left hlsub, h.2.2.2.2.2.2.1,
      fun x hx ↦ h.2.2.2.2.2.2.2.1 x (h₀sub hx), fun y hy ↦ h.2.2.2.2.2.2.2.2 y (hlsub hy)⟩

/-- Every copy `f : (antipath true (2 * ℓ + 1)).Copy D` yields a singleton-ended two-end
antipath blow-up. -/
theorem IsTwoEndAntipathBlowup.of_copy {D : Digraph V} {ℓ : ℕ}
    (f : (antipath true (2 * ℓ + 1)).Copy D) :
    IsTwoEndAntipathBlowup D ℓ {f 0} (fun i : Fin (2 * ℓ) ↦ f ⟨i.val + 1, by omega⟩)
      {f (Fin.last (2 * ℓ + 1))} := by
  have hpt : ∀ x : Fin (2 * ℓ + 2),
      twoEndBlowupFamily {f 0} (fun k : Fin (2 * ℓ) ↦ f ⟨k.val + 1, by omega⟩)
        {f (Fin.last (2 * ℓ + 1))} x = {f x} :=
    Fin.cases (twoEndBlowupFamily_zero _ _ _) (Fin.lastCases (by
        rw [Fin.succ_last, twoEndBlowupFamily_last])
      fun _ ↦ by rw [twoEndBlowupFamily_succ]; rfl)
  rw [isTwoEndAntipathBlowup_iff, isAntipathBlowupFamily_iff]
  refine ⟨fun _ ↦ by simp [hpt], fun _ _ hij ↦ by simp [Function.onFun, hpt, f.injective.ne hij],
    fun u hu ↦ ?_⟩
  rw [show u = f from funext fun x ↦ by simpa [hpt] using hu x]
  exact f.isAlternatingList_toAlternatingList

/-- Reversing the digraph swaps the end sets `V₀` and `V_last` and reverses the internal sequence
`v ∘ Fin.rev`. -/
theorem IsTwoEndAntipathBlowup.reverse {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) :
    IsTwoEndAntipathBlowup D.reverse ℓ V_last (v ∘ Fin.rev) V₀ := by
  rw [isTwoEndAntipathBlowup_iff, ← twoEndBlowupFamily_comp_rev]
  exact IsAntipathBlowupFamily.reverse (isTwoEndAntipathBlowup_iff.mp h)

@[simp] theorem isTwoEndAntipathBlowup_reverse_iff {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} :
    IsTwoEndAntipathBlowup D.reverse ℓ V₀ v V_last ↔
      IsTwoEndAntipathBlowup D ℓ V_last (v ∘ Fin.rev) V₀ := by
  refine ⟨fun h ↦ by have hr := h.reverse; rwa [reverse_reverse] at hr, fun h ↦ ?_⟩
  simpa [Function.comp_assoc, show Fin.rev ∘ Fin.rev = id from funext Fin.rev_rev] using
    (h.reverse : IsTwoEndAntipathBlowup D.reverse ℓ V₀ ((v ∘ Fin.rev) ∘ Fin.rev) V_last)

end AntipathBlowup

end Papers.arxiv_2607_24738
