module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Paul Huber, Guillaume
   Lagarde, Akka Zemmari, "The k-bit Sensitivity of LZ77", arXiv:2602.19649,
   https://arxiv.org/abs/2602.19649. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19649.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 5: Algorithmic Analysis of `k-MODIFS` (`main.tex:1567-1850`)

This module formalizes the definitions, sound combinatorial components, and concrete binary
refutations of the four structural pillars in Section 5 (`\label{sec:algorithm}`,
`main.tex:1567-1850`) of Bathie, Huber, Lagarde, and Zemmari (`arXiv:2602.19649`):

- **Definitions**: `IsKModifsWitness`, `IsPositiveKModifsInstance`, `splitBlockIndices`,
  `reverseExactTripleIndices` (the set $B$ of blocks of $\mathrm{LZ77}(w')$ split into exact 3
  blocks of $\mathrm{LZ77}(w)$), `firstTwoSplitConcat` ($b_1 b_2$), `IsStrictFactor` ($\subset$),
  `consecutiveBlockPairs` ($\mathcal{P}$), `IsHasseCover`, `HasseReachableIn`, `IsHasseDist`,
  `hasseDist` ($d(x)$), `residueClass` ($\mathcal{R}$), `IsSparsestResidue`, and `replaceSubword`.
- **Sound combinatorial lemmas**:
  - `exists_isSparsestResidue` and `card_sparsest_residue_le`: pigeonhole size bound
    $t \cdot |\mathcal{R}| \le |\mathcal{P}|$ (second assertion of Lemma 15, `main.tex:1675`).
  - `exists_interval_cover_card_le`: the greedy interval-covering bound from Section 5.2
    (`main.tex:1805-1818`), showing that any covering of $\{0, \dots, k - 1\}$ by intervals of
    cardinality $\ge 2$ admits a subcover of size at most $\lceil 2k / 3 \rceil$.
- **Public standard-Lean-axioms refutations (and standing-hypothesis non-vacuity)**:
  - `not_lemma_two_struct` (refuting Lemma 13, `main.tex:1612-1624`)
    with `lemma_two_struct_hypotheses_nonvacuous`.
  - `not_corollary_inclusions` and `not_corollary_inclusions_from_triples` (refuting Corollary
    14, `main.tex:1634-1642`).
  - `not_lemma_hitting` (refuting the hitting-set assertion of Lemma 15,
    `main.tex:1673-1676`).
  - `not_lemma_witness` (refuting Lemma 16, `main.tex:1688-1692`).

Because Theorems 3 (`\label{theorem:algorithm}`, `main.tex:300`) and 4
(`\label{theorem:algorithm-two-edits}`, `main.tex:311`) depend directly on these refuted pillars
(`main.tex:1716-1720, 1762-1765, 1793`), those two downstream theorem statements are omitted and
documented in `Papers/arxiv_2602_19649/README.md`.
-/

public section

namespace Papers.arxiv_2602_19649

/-! ## Section 5.1 Definitions: `k-MODIFS`, reverse triple blocks, and the factor Hasse poset -/

section Section5Defs

variable {α : Type*}

/-- Strict contiguous factor order $u \subset v$ (`main.tex:1622, 1663`). -/
@[expose] def IsStrictFactor (u v : List α) : Prop :=
  u <:+: v ∧ u ≠ v

instance [DecidableEq α] : DecidableRel (IsStrictFactor (α := α)) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

theorem length_lt_of_isStrictFactor {u v : List α} (h : IsStrictFactor u v) :
    u.length < v.length := by
  obtain ⟨⟨s, t, rfl⟩, hne⟩ := h
  have hst : s.length + t.length ≠ 0 := by
    intro h0
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hne (by simp [hs, ht])
  simp only [List.length_append]
  omega

theorem isStrictFactor_trans {u v w : List α} (h1 : IsStrictFactor u v)
    (h2 : IsStrictFactor v w) : IsStrictFactor u w := by
  refine ⟨h1.1.trans h2.1, fun heq ↦ ?_⟩
  have l1 := length_lt_of_isStrictFactor h1
  have l2 := length_lt_of_isStrictFactor h2
  rw [heq] at l1
  omega

/-- Replace the length-`x.length` window starting at `pos` in `w` by `x`. -/
@[expose] def replaceSubword (w : List α) (pos : ℕ) (x : List α) : List α :=
  w.take pos ++ x ++ w.drop (pos + x.length)

theorem length_replaceSubword {w x : List α} {pos : ℕ} (h : pos + x.length ≤ w.length) :
    (replaceSubword w pos x).length = w.length := by
  simp only [replaceSubword, List.length_append, List.length_take, List.length_drop]
  omega

section DecidableDefs

variable [DecidableEq α]

/-- A word `w'` witnesses that `(w, p)` is a positive instance of `k-MODIFS` (`main.tex:1573-1577`):
`w'` has the same length as `w`, lies at exact Hamming distance `k` from `w`, and at least a
proportion `p` of the blocks of `lz77Parse w'` contain three or more starting positions of blocks
from `lz77Parse w`. -/
@[expose] def IsKModifsWitness (k : ℕ) (w w' : List α) (p : ℝ) : Prop :=
  w'.length = w.length ∧ wordHammingDist w w' = k ∧
    p * (lz77Complexity w' : ℝ) ≤ (countPhrasesWithStartsAtLeast w' w 3 : ℝ)

/-- Decision predicate for `k-MODIFS` (`main.tex:1573-1577`): there exists a `k`-edit witness `w'`
achieving threshold `p`. -/
@[expose] def IsPositiveKModifsInstance (k : ℕ) (w : List α) (p : ℝ) : Prop :=
  ∃ w' : List α, IsKModifsWitness k w w' p

/-- Ordered list of block indices of `lz77Parse w` whose starting positions lie inside the `j`-th
block of `lz77Parse w'` (`main.tex:1599-1600`). -/
@[expose] def splitBlockIndices (w w' : List α) (j : ℕ) : List ℕ :=
  (List.range (lz77Complexity w)).filter fun i ↦
    phraseStart (lz77Parse w') j ≤ phraseStart (lz77Parse w) i ∧
      phraseStart (lz77Parse w) i ≤ phraseEnd (lz77Parse w') j

theorem length_splitBlockIndices (w w' : List α) (j : ℕ) :
    (splitBlockIndices w w' j).length =
      phraseStartsIn w (phraseStart (lz77Parse w') j) (phraseEnd (lz77Parse w') j) := by
  rw [phraseStartsIn_eq_card_filter]
  unfold splitBlockIndices
  have h1 : ∀ n (P : ℕ → Prop) [DecidablePred P],
      ((List.range n).filter (fun i ↦ decide (P i))).length =
        ((Finset.range n).filter P).card := by
    intro n P _
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, Finset.range_add_one,
        Finset.filter_insert]
      by_cases hP : P n
      · simp [hP, ih]
      · simp [hP, ih]
  exact h1 (lz77Complexity w) fun i ↦
    phraseStart (lz77Parse w') j ≤ phraseStart (lz77Parse w) i ∧
      phraseStart (lz77Parse w) i ≤ phraseEnd (lz77Parse w') j

/-- The set $B$ of indices of blocks in $\mathrm{LZ77}(w')$ that are split into exact three
blocks in $\mathrm{LZ77}(w)$ (`main.tex:1601, 1614`). -/
@[expose] def reverseExactTripleIndices (w w' : List α) : Finset ℕ :=
  (Finset.range (lz77Complexity w')).filter fun j ↦
    phraseStartsIn w (phraseStart (lz77Parse w') j) (phraseEnd (lz77Parse w') j) = 3

/-- Concatenation $b_1 b_2$ of the first two blocks of $\mathrm{LZ77}(w)$ starting inside block `j`
of $\mathrm{LZ77}(w')$ (`main.tex:1617-1622`). -/
@[expose] def firstTwoSplitConcat (w w' : List α) (j : ℕ) : List α :=
  match splitBlockIndices w w' j with
  | i₁ :: i₂ :: _ => (lz77Parse w).getD i₁ [] ++ (lz77Parse w).getD i₂ []
  | _ => []

/-- The poset $\mathcal{P}$ of all concatenations of two consecutive blocks of $\mathrm{LZ77}(w)$
(`main.tex:1662-1663`). -/
@[expose] def consecutiveBlockPairs (w : List α) : Finset (List α) :=
  (Finset.range ((lz77Complexity w) - 1)).image fun i ↦
    (lz77Parse w).getD i [] ++ (lz77Parse w).getD (i + 1) []

/-- Covering relation $u \lessdot v$ in the Hasse diagram of `(S, ⊂)` (`main.tex:1664-1665`). -/
@[expose] def IsHasseCover (S : Finset (List α)) (u v : List α) : Prop :=
  u ∈ S ∧ v ∈ S ∧ IsStrictFactor u v ∧
    ∀ z ∈ S, ¬ (IsStrictFactor u z ∧ IsStrictFactor z v)

instance (S : Finset (List α)) : DecidableRel (IsHasseCover S) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Reachability from `u` to `v` in `d` cover steps in the Hasse diagram of `(S, ⊂)`. -/
@[expose] def HasseReachableIn (S : Finset (List α)) : ℕ → List α → List α → Prop
  | 0, u, v => u ∈ S ∧ u = v
  | d + 1, u, v => ∃ z ∈ S, HasseReachableIn S d u z ∧ IsHasseCover S z v

/-- Decision procedure for `HasseReachableIn`. -/
@[expose] def decHasseReachableIn (S : Finset (List α)) :
    ∀ d u v, Decidable (HasseReachableIn S d u v)
  | 0, _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | d + 1, u, v =>
    have : ∀ z, Decidable (HasseReachableIn S d u z) := fun z ↦ decHasseReachableIn S d u z
    inferInstanceAs (Decidable (∃ z ∈ S, HasseReachableIn S d u z ∧ IsHasseCover S z v))

instance (S : Finset (List α)) (d : ℕ) (u v : List α) :
    Decidable (HasseReachableIn S d u v) :=
  decHasseReachableIn S d u v

theorem exists_hasseReachableIn (P : Finset (List α)) :
    ∀ x ∈ insert [] P, ∃ d, HasseReachableIn (insert [] P) d [] x := by
  intro x hx
  induction hlen : x.length using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    rcases eq_or_ne x [] with rfl | hx_ne
    · exact ⟨0, Finset.mem_insert_self [] P, rfl⟩
    · let below := (insert [] P).filter fun z ↦ IsStrictFactor z x
      have hbelow_ne : below.Nonempty := by
        refine ⟨[], Finset.mem_filter.mpr ⟨Finset.mem_insert_self [] P, List.nil_infix, ?_⟩⟩
        exact hx_ne.symm
      obtain ⟨z, hz_mem, hz_max⟩ := below.exists_max_image List.length hbelow_ne
      have hz_in : z ∈ insert [] P := (Finset.mem_filter.mp hz_mem).1
      have hz_lt : IsStrictFactor z x := (Finset.mem_filter.mp hz_mem).2
      have hcov : IsHasseCover (insert [] P) z x := by
        refine ⟨hz_in, hx, hz_lt, fun y hy ⟨hzy, hyx⟩ ↦ ?_⟩
        have hy_mem : y ∈ below := Finset.mem_filter.mpr ⟨hy, hyx⟩
        have hlen_le := hz_max y hy_mem
        have hlen_lt := length_lt_of_isStrictFactor hzy
        omega
      have hz_len : z.length < m := hlen ▸ length_lt_of_isStrictFactor hz_lt
      obtain ⟨d, hd⟩ := ih z.length hz_len z hz_in rfl
      exact ⟨d + 1, z, hz_in, hd, hcov⟩

/-- Shortest-path distance $d(x)$ of `x` from the bottom element `[]` in the Hasse diagram of
`P ∪ {[]}` (`main.tex:1664-1665`). -/
@[expose] def IsHasseDist (P : Finset (List α)) (x : List α) (d : ℕ) : Prop :=
  HasseReachableIn (insert [] P) d [] x ∧
    ∀ d', HasseReachableIn (insert [] P) d' [] x → d ≤ d'

theorem isHasseDist_unique {P : Finset (List α)} {x : List α} {d₁ d₂ : ℕ}
    (h1 : IsHasseDist P x d₁) (h2 : IsHasseDist P x d₂) : d₁ = d₂ :=
  le_antisymm (h1.2 d₂ h2.1) (h2.2 d₁ h1.1)

/-- Canonical Hasse-diagram distance $d(x)$ from `[]` in `P ∪ {[]}` (`main.tex:1664-1665`),
defaulting to `0` outside `insert [] P`. -/
noncomputable def hasseDist (P : Finset (List α)) (x : List α) : ℕ :=
  if hx : x ∈ insert [] P then Nat.find (exists_hasseReachableIn P x hx) else 0

theorem isHasseDist_hasseDist {P : Finset (List α)} {x : List α} (hx : x ∈ insert [] P) :
    IsHasseDist P x (hasseDist P x) := by
  simp only [hasseDist, hx, ↓reduceDIte]
  exact ⟨Nat.find_spec (exists_hasseReachableIn P x hx), fun _ hd ↦ Nat.find_min' _ hd⟩

theorem hasseDist_eq_of_isHasseDist {P : Finset (List α)} {x : List α} {d : ℕ}
    (hx : x ∈ insert [] P) (hd : IsHasseDist P x d) : hasseDist P x = d :=
  isHasseDist_unique (isHasseDist_hasseDist hx) hd

/-- Residue class $\mathcal{R}_r = \{x \in \mathcal{P} : d(x) \equiv r \pmod t\}$
(`main.tex:1669`). -/
noncomputable def residueClass (P : Finset (List α)) (t r : ℕ) : Finset (List α) :=
  P.filter fun x ↦ hasseDist P x % t = r

/-- `i₀` is a sparsest residue class modulo `t` in `P` (`main.tex:1671`). -/
def IsSparsestResidue (P : Finset (List α)) (t i₀ : ℕ) : Prop :=
  i₀ < t ∧ ∀ r < t, (residueClass P t i₀).card ≤ (residueClass P t r).card

end DecidableDefs

end Section5Defs

/-! ## Sound Combinatorial Components of Section 5 -/

section PositiveResults

variable {α : Type*} [DecidableEq α]

/-- Existence of a sparsest residue class modulo any positive `t`. -/
theorem exists_isSparsestResidue (P : Finset (List α)) {t : ℕ} (ht : 0 < t) :
    ∃ i₀, IsSparsestResidue P t i₀ := by
  have hne : (Finset.range t).Nonempty := ⟨0, Finset.mem_range.mpr ht⟩
  obtain ⟨i₀, hi₀, hmin⟩ :=
    (Finset.range t).exists_min_image (fun r ↦ (residueClass P t r).card) hne
  exact ⟨i₀, Finset.mem_range.mp hi₀, fun r hr ↦ hmin r (Finset.mem_range.mpr hr)⟩

/-- **Sound size bound of Lemma 15 (`\label{lem:hitting}`, `main.tex:1675`)**: any sparsest residue
class `i₀` modulo `t > 0` satisfies $t \cdot |\mathcal{R}| \le |\mathcal{P}|$. -/
theorem card_sparsest_residue_le {P : Finset (List α)} {t i₀ : ℕ} (ht : 0 < t)
    (hi₀ : IsSparsestResidue P t i₀) :
    t * (residueClass P t i₀).card ≤ P.card := by
  have hsum : ∑ r ∈ Finset.range t, (residueClass P t r).card = P.card := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := fun x ↦ hasseDist P x % t) (s := P) (t := Finset.range t)
      (fun x _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ ht))
    simpa [residueClass] using hcard.symm
  calc t * (residueClass P t i₀).card
      = ∑ _r ∈ Finset.range t, (residueClass P t i₀).card := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ r ∈ Finset.range t, (residueClass P t r).card :=
          Finset.sum_le_sum fun r hr ↦ hi₀.2 r (Finset.mem_range.mp hr)
    _ = P.card := hsum

/-- **Greedy interval-covering lemma of Section 5.2 (`main.tex:1805-1818`)**: if a finite family
`F` of closed integer intervals `[a, b]` of cardinality at least `2` (`a < b`) covers
`{0, ..., k - 1}`, then there exists a subfamily `S ⊆ F` covering `{0, ..., k - 1}` of size at most
$\lceil 2 k / 3 \rceil$ (equivalently `3 * S.card ≤ 2 * k + 2`). -/
theorem exists_interval_cover_card_le {k : ℕ} {F : Finset (ℕ × ℕ)}
    (hlen : ∀ e ∈ F, e.1 < e.2)
    (hcov : ∀ i < k, ∃ e ∈ F, e.1 ≤ i ∧ i ≤ e.2) :
    ∃ S ⊆ F, (∀ i < k, ∃ e ∈ S, e.1 ≤ i ∧ i ≤ e.2) ∧ S.card ≤ (2 * k + 2) / 3 := by
  suffices ∀ (r : ℕ) (start : ℕ), start + r = k →
      ∃ S ⊆ F, (∀ i, start ≤ i → i < k → ∃ e ∈ S, e.1 ≤ i ∧ i ≤ e.2) ∧
        S.card ≤ (2 * r + 2) / 3 by
    obtain ⟨S, hSF, hScov, hScard⟩ := this k 0 (Nat.zero_add k)
    exact ⟨S, hSF, fun i hi ↦ hScov i (Nat.zero_le i) hi, hScard⟩
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro start hsr
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact ⟨∅, Finset.empty_subset _, fun _ h1 h2 ↦ by omega, by simp⟩
    · rcases eq_or_ne r 1 with rfl | hr_ne1
      · obtain ⟨e, heF, he1, he2⟩ := hcov start (by omega)
        refine ⟨{e}, Finset.singleton_subset_iff.mpr heF, fun i h1 h2 ↦ ?_, by simp⟩
        have : i = start := by omega
        exact ⟨e, Finset.mem_singleton_self _, this ▸ he1, this ▸ he2⟩
      · rcases eq_or_ne r 2 with rfl | hr_ne2
        · obtain ⟨e₁, he₁F, h1a, h1b⟩ := hcov start (by omega)
          obtain ⟨e₂, he₂F, h2a, h2b⟩ := hcov (start + 1) (by omega)
          refine ⟨{e₁, e₂}, ?_, fun i h1 h2 ↦ ?_, ?_⟩
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact he₁F
            · exact Finset.mem_singleton.mp he' ▸ he₂F
          · have : i = start ∨ i = start + 1 := by omega
            rcases this with rfl | rfl
            · exact ⟨e₁, Finset.mem_insert_self _ _, h1a, h1b⟩
            · exact ⟨e₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h2a, h2b⟩
          · have hcard : ({e₁, e₂} : Finset (ℕ × ℕ)).card ≤ 2 := Finset.card_le_two
            omega
        · have hr3 : 3 ≤ r := by omega
          let C1 := F.filter fun e ↦ e.1 ≤ start ∧ start ≤ e.2
          have hC1_ne : C1.Nonempty := by
            obtain ⟨e, heF, he1, he2⟩ := hcov start (by omega)
            exact ⟨e, Finset.mem_filter.mpr ⟨heF, he1, he2⟩⟩
          obtain ⟨e₁, he₁_mem, he₁_max⟩ := C1.exists_max_image Prod.snd hC1_ne
          have he₁F : e₁ ∈ F := (Finset.mem_filter.mp he₁_mem).1
          have h1a : e₁.1 ≤ start := (Finset.mem_filter.mp he₁_mem).2.1
          have h1b : start ≤ e₁.2 := (Finset.mem_filter.mp he₁_mem).2.2
          by_cases hcase1 : start + 1 ≤ e₁.2
          · by_cases hdone : k ≤ e₁.2 + 1
            · refine ⟨{e₁}, Finset.singleton_subset_iff.mpr he₁F, fun i h1 h2 ↦ ?_,
                by simp; omega⟩
              exact ⟨e₁, Finset.mem_singleton_self _, h1a.trans h1, by omega⟩
            · obtain ⟨e₂, he₂F, h2a, h2b⟩ := hcov (e₁.2 + 1) (by omega)
              let nxt := min k (e₂.2 + 1)
              have hnxt_sub : k - nxt < r := by omega
              have hnxt_step : k - nxt + 3 ≤ r := by omega
              obtain ⟨S', hS'F, hS'cov, hS'card⟩ := ih (k - nxt) hnxt_sub nxt (by omega)
              refine ⟨insert e₁ (insert e₂ S'), ?_, fun i h1 h2 ↦ ?_, ?_⟩
              · exact Finset.insert_subset he₁F (Finset.insert_subset he₂F hS'F)
              · by_cases hi1 : i ≤ e₁.2
                · exact ⟨e₁, Finset.mem_insert_self _ _, h1a.trans h1, hi1⟩
                · by_cases hi2 : i ≤ e₂.2
                  · exact ⟨e₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by omega,
                      hi2⟩
                  · obtain ⟨e, heS', hea, heb⟩ := hS'cov i (by omega) h2
                    exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem heS'), hea, heb⟩
              · have hc1 : (insert e₁ (insert e₂ S')).card ≤ S'.card + 2 := by
                  have := Finset.card_insert_le e₁ (insert e₂ S')
                  have := Finset.card_insert_le e₂ S'
                  omega
                omega
          · have hb_eq : e₁.2 = start := by omega
            obtain ⟨e₂, he₂F, h2a, h2b⟩ := hcov (start + 1) (by omega)
            have he₂_start : e₂.1 = start + 1 := by
              by_contra hne
              have hle : e₂.1 ≤ start := by omega
              have hmem_C1 : e₂ ∈ C1 := Finset.mem_filter.mpr ⟨he₂F, hle, by omega⟩
              have hle_max := he₁_max e₂ hmem_C1
              omega
            have he₂_end : start + 2 ≤ e₂.2 := by
              have := hlen e₂ he₂F
              omega
            let nxt := min k (e₂.2 + 1)
            have hnxt_sub : k - nxt < r := by omega
            have hnxt_step : k - nxt + 3 ≤ r := by omega
            obtain ⟨S', hS'F, hS'cov, hS'card⟩ := ih (k - nxt) hnxt_sub nxt (by omega)
            refine ⟨insert e₁ (insert e₂ S'), ?_, fun i h1 h2 ↦ ?_, ?_⟩
            · exact Finset.insert_subset he₁F (Finset.insert_subset he₂F hS'F)
            · by_cases hi1 : i = start
              · exact ⟨e₁, Finset.mem_insert_self _ _, hi1 ▸ h1a, hi1 ▸ h1b⟩
              · by_cases hi2 : i ≤ e₂.2
                · exact ⟨e₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by omega,
                    hi2⟩
                · obtain ⟨e, heS', hea, heb⟩ := hS'cov i (by omega) h2
                  exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem heS'), hea, heb⟩
            · have hc1 : (insert e₁ (insert e₂ S')).card ≤ S'.card + 2 := by
                have := Finset.card_insert_le e₁ (insert e₂ S')
                have := Finset.card_insert_le e₂ S'
                omega
              omega

end PositiveResults

/-! ## Concrete Binary Refutations of Section 5.1 Structural Pillars -/

section Refutations

/-! ### 1. Refutation of Lemma 13 (`\label{lem:two-struct}`, `main.tex:1612-1624`) -/

/-- 24-bit unedited word `000000011001001000001000` witnessing the refutation of Lemma 13. -/
@[expose] def wTwoStruct : List Bool :=
  [false, false, false, false, false, false, false, true, true, false, false, true,
   false, false, true, false, false, false, false, false, true, false, false, false]

/-- 24-bit edited word `001000001001001000001000` at Hamming distance 2 from `wTwoStruct`
(edits at 0-based indices 2 and 7). -/
@[expose] def wTwoStruct' : List Bool :=
  [false, false, true, false, false, false, false, false, true, false, false, true,
   false, false, true, false, false, false, false, false, true, false, false, false]

private theorem lz77Parse_wTwoStruct :
    lz77Parse wTwoStruct =
      [[false], [false, false], [false, false, false, false], [true], [true, false],
       [false, true, false], [false, true, false, false], [false, false, false, true, false],
       [false, false]] := by
  refine lz77Parse_eq_of_isLZ77Exhaustive (by decide) ?_ ?_
  · simp only [isLZ77History_cons, isLZ77History_nil]; decide
  · simp only [isLZ77Exhaustive_cons, isLZ77Exhaustive_nil]; decide

private theorem lz77Parse_wTwoStruct' :
    lz77Parse wTwoStruct' =
      [[false], [false, true], [false, false, false], [false, false, true, false, false, true],
       [false, false, true, false, false, false, false, false, true, false, false, false]] := by
  refine lz77Parse_eq_of_isLZ77Exhaustive (by decide) ?_ ?_
  · simp only [isLZ77History_cons, isLZ77History_nil]; decide
  · simp only [isLZ77Exhaustive_cons, isLZ77Exhaustive_nil]; decide

/-- **Standing-hypothesis non-vacuity for Lemma 13**: there exist
nonempty equal-length binary words `w, w'` at exact Hamming distance 2 and two distinct blocks
`j < j'` in `reverseExactTripleIndices w w'`. -/
theorem lemma_two_struct_hypotheses_nonvacuous :
    ∃ (w w' : List Bool) (j j' : ℕ),
      w ≠ [] ∧ w'.length = w.length ∧ wordHammingDist w w' = 2 ∧
      j ∈ reverseExactTripleIndices w w' ∧ j' ∈ reverseExactTripleIndices w w' ∧ j < j' := by
  refine ⟨wTwoStruct, wTwoStruct', 3, 4, by decide, by decide, by decide, ?_, ?_, by omega⟩
  · simp only [reverseExactTripleIndices, lz77Complexity_eq_length_lz77Parse,
      phraseStartsIn_eq_card_filter, lz77Parse_wTwoStruct, lz77Parse_wTwoStruct']
    decide
  · simp only [reverseExactTripleIndices, lz77Complexity_eq_length_lz77Parse,
      phraseStartsIn_eq_card_filter, lz77Parse_wTwoStruct, lz77Parse_wTwoStruct']
    decide

/-- **Refutation of Lemma 13 (`\label{lem:two-struct}`, `main.tex:1612-1624`)**: there exist
binary words `w, w'` of length 24 at exact Hamming distance 2 and blocks `j < j'` in
`reverseExactTripleIndices w w'` (both split into exact 3 blocks of `lz77Parse w`) whose first-two
block concatenations fail even the weak factor relation (`110` is not a factor of `010000010`),
refuting $b_1 b_2 \subset b'_1 b'_2$. -/
theorem not_lemma_two_struct :
    ¬ ∀ (w w' : List Bool), w'.length = w.length → wordHammingDist w w' = 2 →
      ∀ j ∈ reverseExactTripleIndices w w', ∀ j' ∈ reverseExactTripleIndices w w', j < j' →
        IsStrictFactor (firstTwoSplitConcat w w' j) (firstTwoSplitConcat w w' j') := by
  intro h
  have hj3 : 3 ∈ reverseExactTripleIndices wTwoStruct wTwoStruct' := by
    simp only [reverseExactTripleIndices, lz77Complexity_eq_length_lz77Parse,
      phraseStartsIn_eq_card_filter, lz77Parse_wTwoStruct, lz77Parse_wTwoStruct']
    decide
  have hj4 : 4 ∈ reverseExactTripleIndices wTwoStruct wTwoStruct' := by
    simp only [reverseExactTripleIndices, lz77Complexity_eq_length_lz77Parse,
      phraseStartsIn_eq_card_filter, lz77Parse_wTwoStruct, lz77Parse_wTwoStruct']
    decide
  have hsf := h wTwoStruct wTwoStruct' (by decide) (by decide) 3 hj3 4 hj4 (by omega)
  have hnot : ¬ IsStrictFactor (firstTwoSplitConcat wTwoStruct wTwoStruct' 3)
      (firstTwoSplitConcat wTwoStruct wTwoStruct' 4) := by
    simp only [firstTwoSplitConcat, splitBlockIndices, lz77Complexity_eq_length_lz77Parse,
      lz77Parse_wTwoStruct, lz77Parse_wTwoStruct']
    decide
  exact hnot hsf

/-! ### 2. Refutation of Corollary 14 (`\label{corollary:inclusions}`, `main.tex:1634-1642`) -/

/-- 7-bit unedited word `0001100` witnessing the refutation of Corollary 14. -/
@[expose] def wCorInclusions : List Bool :=
  [false, false, false, true, true, false, false]

/-- 7-bit edited word `1101100` at Hamming distance 2 from `wCorInclusions`. -/
@[expose] def wCorInclusions' : List Bool :=
  [true, true, false, true, true, false, false]

private theorem lz77Parse_wCorInclusions :
    lz77Parse wCorInclusions = [[false], [false, false], [true], [true, false], [false]] := by
  refine lz77Parse_eq_of_isLZ77Exhaustive (by decide) ?_ ?_
  · simp only [isLZ77History_cons, isLZ77History_nil]; decide
  · simp only [isLZ77Exhaustive_cons, isLZ77Exhaustive_nil]; decide

private theorem lz77Parse_wCorInclusions' :
    lz77Parse wCorInclusions' = [[true], [true, false], [true, true, false, false]] := by
  refine lz77Parse_eq_of_isLZ77Exhaustive (by decide) ?_ ?_
  · simp only [isLZ77History_cons, isLZ77History_nil]; decide
  · simp only [isLZ77Exhaustive_cons, isLZ77Exhaustive_nil]; decide

/-- **Refutation of Corollary 14 (`\label{corollary:inclusions}`, `main.tex:1634-1642`)**:
for `w = 0001100` and threshold `p = 1/3 ∈ [0, 1]`, `w` is a positive instance of `2-MODIFS`
(witnessed by `w' = 1101100`, where `C(w') = 3`, `1` block contains 3 starts of `lz77Parse w`, and
`1 ≥ (1/3) * 3`), yet every element of `consecutiveBlockPairs w` has length 3, so no strictly
nested chain in `consecutiveBlockPairs w` can have length $\ge p \cdot C(w) = 5/3$. -/
theorem not_corollary_inclusions :
    ¬ ∀ (w : List Bool) (p : ℝ), 0 ≤ p → p ≤ 1 →
      IsPositiveKModifsInstance 2 w p →
        ∃ chain : List (List Bool),
          (∀ x ∈ chain, x ∈ consecutiveBlockPairs w) ∧
          chain.Pairwise IsStrictFactor ∧
          p * (lz77Complexity w : ℝ) ≤ (chain.length : ℝ) := by
  intro h
  have hpos : IsPositiveKModifsInstance 2 wCorInclusions (1 / 3 : ℝ) := by
    refine ⟨wCorInclusions', by decide, by decide, ?_⟩
    have hc' : lz77Complexity wCorInclusions' = 3 := by
      simp [lz77Complexity_eq_length_lz77Parse, lz77Parse_wCorInclusions']
    have hcnt : countPhrasesWithStartsAtLeast wCorInclusions' wCorInclusions 3 = 1 := by
      simp only [countPhrasesWithStartsAtLeast_eq_card_filter,
        lz77Complexity_eq_length_lz77Parse, phraseStartsIn_eq_card_filter,
        lz77Parse_wCorInclusions, lz77Parse_wCorInclusions']
      decide
    rw [hc', hcnt]
    norm_num
  obtain ⟨chain, hmem, hpair, hlen⟩ := h wCorInclusions (1 / 3) (by norm_num) (by norm_num) hpos
  have hall_len3 : ∀ x ∈ consecutiveBlockPairs wCorInclusions, x.length = 3 := by
    simp only [consecutiveBlockPairs, lz77Complexity_eq_length_lz77Parse, lz77Parse_wCorInclusions]
    decide
  have hchain_le1 : chain.length ≤ 1 := by
    rcases chain with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp
    · simp
    · exfalso
      have hxy : IsStrictFactor x y :=
        (List.pairwise_cons.mp hpair).1 y List.mem_cons_self
      have hx3 : x.length = 3 := hall_len3 x (hmem x List.mem_cons_self)
      have hy3 : y.length = 3 := hall_len3 y (hmem y (List.mem_cons_of_mem x List.mem_cons_self))
      have hlt := length_lt_of_isStrictFactor hxy
      omega
  have hc_w : lz77Complexity wCorInclusions = 5 := by
    simp [lz77Complexity_eq_length_lz77Parse, lz77Parse_wCorInclusions]
  rw [hc_w] at hlen
  have hlen_real : (chain.length : ℝ) ≤ 1 := by exact_mod_cast hchain_le1
  linarith

/-- **Stronger refutation of Corollary 14 for chains drawn from triple-split pairs**: on the 24-bit
pair `(wTwoStruct, wTwoStruct')` at `p = 2 / 9`, both `p * C(w') ≤ count` and `p * C(w) ≤ count`
hold (2 triples out of `C(w) = 9` and `C(w') = 5`), yet no strictly nested chain of length
`≥ (2 / 9) * 9 = 2` exists among the first-two block concatenations of triple-split blocks. -/
theorem not_corollary_inclusions_from_triples :
    (0 : ℝ) ≤ 2 / 9 ∧ (2 / 9 : ℝ) ≤ 1 ∧
    IsKModifsWitness 2 wTwoStruct wTwoStruct' (2 / 9) ∧
    (2 / 9 : ℝ) * (lz77Complexity wTwoStruct : ℝ) ≤
      (countPhrasesWithStartsAtLeast wTwoStruct' wTwoStruct 3 : ℝ) ∧
    ¬ ∃ chain : List (List Bool),
      (∀ x ∈ chain, ∃ j ∈ reverseExactTripleIndices wTwoStruct wTwoStruct',
        x = firstTwoSplitConcat wTwoStruct wTwoStruct' j) ∧
      chain.Pairwise IsStrictFactor ∧
      (2 / 9 : ℝ) * (lz77Complexity wTwoStruct : ℝ) ≤ (chain.length : ℝ) := by
  have hc_w : lz77Complexity wTwoStruct = 9 := by
    simp [lz77Complexity_eq_length_lz77Parse, lz77Parse_wTwoStruct]
  have hc_w' : lz77Complexity wTwoStruct' = 5 := by
    simp [lz77Complexity_eq_length_lz77Parse, lz77Parse_wTwoStruct']
  have hcnt : countPhrasesWithStartsAtLeast wTwoStruct' wTwoStruct 3 = 2 := by
    simp only [countPhrasesWithStartsAtLeast_eq_card_filter,
      lz77Complexity_eq_length_lz77Parse, phraseStartsIn_eq_card_filter,
      lz77Parse_wTwoStruct, lz77Parse_wTwoStruct']
    decide
  refine ⟨by norm_num, by norm_num, ⟨by decide, by decide, by rw [hc_w', hcnt]; norm_num⟩,
    by rw [hc_w, hcnt]; norm_num, ?_⟩
  rintro ⟨chain, hmem, hpair, hlen⟩
  rw [hc_w] at hlen
  have hge2 : 2 ≤ chain.length := by
    have : (2 : ℝ) ≤ (chain.length : ℝ) := by linarith
    exact_mod_cast this
  rcases chain with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at hge2
  · simp at hge2
  · have hxy : IsStrictFactor x y :=
      (List.pairwise_cons.mp hpair).1 y List.mem_cons_self
    obtain ⟨jx, hjx, hx_eq⟩ := hmem x List.mem_cons_self
    obtain ⟨jy, hjy, hy_eq⟩ := hmem y (List.mem_cons_of_mem x List.mem_cons_self)
    rw [hx_eq, hy_eq] at hxy
    have hB : reverseExactTripleIndices wTwoStruct wTwoStruct' = {3, 4} := by
      simp only [reverseExactTripleIndices, lz77Complexity_eq_length_lz77Parse,
        phraseStartsIn_eq_card_filter, lz77Parse_wTwoStruct, lz77Parse_wTwoStruct']
      decide
    rw [hB] at hjx hjy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjx hjy
    have hnot : ∀ j₁ ∈ ([3, 4] : List ℕ), ∀ j₂ ∈ ([3, 4] : List ℕ),
        ¬ IsStrictFactor (firstTwoSplitConcat wTwoStruct wTwoStruct' j₁)
          (firstTwoSplitConcat wTwoStruct wTwoStruct' j₂) := by
      simp only [firstTwoSplitConcat, splitBlockIndices, lz77Complexity_eq_length_lz77Parse,
        lz77Parse_wTwoStruct, lz77Parse_wTwoStruct']
      decide
    exact hnot jx (by rcases hjx with rfl | rfl <;> simp)
      jy (by rcases hjy with rfl | rfl <;> simp) hxy

/-! ### 3. Refutation of Lemma 15 (`\label{lem:hitting}`, `main.tex:1673-1676`) -/

/-- 7-bit word `0101010` witnessing the refutation of Lemma 15 (the hitting-set property fails for
non-saturated strictly nested chains). -/
@[expose] def wHitting : List Bool :=
  [false, true, false, true, false, true, false]

private theorem lz77Parse_wHitting :
    lz77Parse wHitting = [[false], [true], [false, true, false], [true, false]] := by
  refine lz77Parse_eq_of_isLZ77Exhaustive (by decide) ?_ ?_
  · simp only [isLZ77History_cons, isLZ77History_nil]; decide
  · simp only [isLZ77Exhaustive_cons, isLZ77Exhaustive_nil]; decide

/-- **Refutation of Lemma 15 (`\label{lem:hitting}`, `main.tex:1673-1676`)**: on `w = 0101010`
with `p = 1 / 2` and `t = ⌈p C(w)⌉ = 2`, the consecutive block-pair poset is
`P = {01, 1010, 01010}` with Hasse distances `d(01) = 1`, `d(1010) = 2`, `d(01010) = 3`. The
unique sparsest residue class modulo `t = 2` is `i₀ = 0` (`R = {1010}`), yet the strictly nested
chain `[01, 01010]` of length `2 ≥ t` is completely disjoint from `R`. -/
theorem not_lemma_hitting :
    ¬ ∀ (w : List Bool) (p : ℝ), 0 < p → p ≤ 1 →
      let P := consecutiveBlockPairs w
      let t := Nat.ceil (p * (lz77Complexity w : ℝ))
      ∀ i₀, IsSparsestResidue P t i₀ →
        ∀ chain : List (List Bool),
          (∀ x ∈ chain, x ∈ P) → chain.Pairwise IsStrictFactor → t ≤ chain.length →
            ∃ x ∈ chain, x ∈ residueClass P t i₀ := by
  intro h
  have hc_w : lz77Complexity wHitting = 4 := by
    simp [lz77Complexity_eq_length_lz77Parse, lz77Parse_wHitting]
  have ht : Nat.ceil ((1 / 2 : ℝ) * (lz77Complexity wHitting : ℝ)) = 2 := by
    rw [hc_w]
    have : (1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = (2 : ℕ) := by norm_num
    rw [this, Nat.ceil_natCast]
  let P := consecutiveBlockPairs wHitting
  have hP_eq : P = {[false, true], [true, false, true, false],
      [false, true, false, true, false]} := by
    simp only [P, consecutiveBlockPairs, lz77Complexity_eq_length_lz77Parse, lz77Parse_wHitting]
    decide
  have hd1 : hasseDist P [false, true] = 1 := by
    refine hasseDist_eq_of_isHasseDist (by rw [hP_eq]; decide) ⟨?_, ?_⟩
    · rw [hP_eq]; decide
    · intro d' hd'
      rcases d' with _ | d'
      · rw [hP_eq] at hd'; simp [HasseReachableIn] at hd'
      · omega
  have hd2 : hasseDist P [true, false, true, false] = 2 := by
    refine hasseDist_eq_of_isHasseDist (by rw [hP_eq]; decide) ⟨?_, ?_⟩
    · rw [hP_eq]; decide
    · intro d' hd'
      rcases d' with _ | _ | d'
      · rw [hP_eq] at hd'; simp [HasseReachableIn] at hd'
      · exfalso
        have hnot : ¬ HasseReachableIn (insert [] P) 1 [] [true, false, true, false] := by
          rw [hP_eq]; decide
        exact hnot hd'
      · omega
  have hd3 : hasseDist P [false, true, false, true, false] = 3 := by
    refine hasseDist_eq_of_isHasseDist (by rw [hP_eq]; decide) ⟨?_, ?_⟩
    · rw [hP_eq]; decide
    · intro d' hd'
      rcases d' with _ | _ | _ | d'
      · rw [hP_eq] at hd'; simp [HasseReachableIn] at hd'
      · exfalso
        have hnot : ¬ HasseReachableIn (insert [] P) 1 [] [false, true, false, true, false] := by
          rw [hP_eq]; decide
        exact hnot hd'
      · exfalso
        have hnot : ¬ HasseReachableIn (insert [] P) 2 [] [false, true, false, true, false] := by
          rw [hP_eq]; decide
        exact hnot hd'
      · omega
  have hP_mem : ∀ x, x ∈ P ↔ x = [false, true] ∨ x = [true, false, true, false] ∨
      x = [false, true, false, true, false] := by
    intro x; rw [hP_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have hR0 : residueClass P 2 0 = {[true, false, true, false]} := by
    ext x
    simp only [residueClass, Finset.mem_filter, Finset.mem_singleton, hP_mem]
    constructor
    · rintro ⟨rfl | rfl | rfl, hmod⟩
      · rw [hd1] at hmod; omega
      · rfl
      · rw [hd3] at hmod; omega
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), by rw [hd2]⟩
  have hR1 : residueClass P 2 1 = {[false, true], [false, true, false, true, false]} := by
    ext x
    simp only [residueClass, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hP_mem]
    constructor
    · rintro ⟨rfl | rfl | rfl, hmod⟩
      · exact Or.inl rfl
      · rw [hd2] at hmod; omega
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by rw [hd1]⟩
      · exact ⟨Or.inr (Or.inr rfl), by rw [hd3]⟩
  have hsp0 : IsSparsestResidue P 2 0 := by
    refine ⟨by omega, fun r hr ↦ ?_⟩
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl
    · exact le_rfl
    · rw [hR0, hR1]; decide
  have hsp0' : IsSparsestResidue P (Nat.ceil ((1 / 2 : ℝ) * (lz77Complexity wHitting : ℝ))) 0 := by
    rwa [ht]
  have hchain := h wHitting (1 / 2) (by norm_num) (by norm_num) 0 hsp0'
    [[false, true], [false, true, false, true, false]]
    (by
      intro x hx
      change x ∈ P
      rw [hP_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide)
    (by decide)
    (by rw [ht]; simp)
  rw [ht, hR0] at hchain
  obtain ⟨x, hx_c, hx_r⟩ := hchain
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_singleton] at hx_c hx_r
  rcases hx_c with rfl | rfl <;> simp at hx_r

/-! ### 4. Refutation of Lemma 16 (`\label{lem:witness}`, `main.tex:1688-1692`) -/

/-- 12-bit unedited word `000001100100` witnessing the refutation of Lemma 16. -/
@[expose] def wWitness : List Bool :=
  [false, false, false, false, false, true, true, false, false, true, false, false]

/-- 12-bit edited word `000001000000` at Hamming distance 2 from `wWitness`
(edits at 0-based indices 6 and 9). -/
@[expose] def wWitness' : List Bool :=
  [false, false, false, false, false, true, false, false, false, false, false, false]

private theorem lz77Parse_wWitness :
    lz77Parse wWitness =
      [[false], [false, false], [false, false, true], [true, false],
       [false, true, false], [false]] := by
  refine lz77Parse_eq_of_isLZ77Exhaustive (by decide) ?_ ?_
  · simp only [isLZ77History_cons, isLZ77History_nil]; decide
  · simp only [isLZ77Exhaustive_cons, isLZ77Exhaustive_nil]; decide

private theorem lz77Parse_wWitness' :
    lz77Parse wWitness' =
      [[false], [false, false], [false, false, true],
       [false, false, false, false, false, false]] := by
  refine lz77Parse_eq_of_isLZ77Exhaustive (by decide) ?_ ?_
  · simp only [isLZ77History_cons, isLZ77History_nil]; decide
  · simp only [isLZ77Exhaustive_cons, isLZ77Exhaustive_nil]; decide

/-- **Refutation of Lemma 16 (`\label{lem:witness}`, `main.tex:1688-1692`)**: on the 12-bit binary
word `w = 000001100100` at threshold `p = 1 / 4`, `w` is a positive `2-MODIFS` instance (witnessed
by `w' = 000001000000`, where `C(w') = 4` and 1 block contains 3 starts of `lz77Parse w`), and
`t = ⌈(1/4) * C(w)⌉ = ⌈6/4⌉ = 2`. The unique sparsest residue class modulo `2` is `i₀ = 0`,
yielding `R = {00001}`. Every occurrence of `00001` in `w` at Hamming distance 2 (at offsets `5`
and `7`) produces a candidate edited word `w_cand` with `0` triple-split blocks, so no candidate
from `R` meets threshold `p = 1/4`. -/
theorem not_lemma_witness :
    ¬ ∀ (w : List Bool) (p : ℝ), 0 < p → p ≤ 1 →
      IsPositiveKModifsInstance 2 w p →
        let P := consecutiveBlockPairs w
        let t := Nat.ceil (p * (lz77Complexity w : ℝ))
        ∀ i₀, IsSparsestResidue P t i₀ →
          ∃ x ∈ residueClass P t i₀, ∃ pos : ℕ, pos + x.length ≤ w.length ∧
            wordHammingDist (subword w pos (pos + x.length)) x = 2 ∧
            ∀ w_cand : List Bool, w_cand.length = w.length →
              mismatchPositions w w_cand =
                (mismatchPositions (subword w pos (pos + x.length)) x).image (pos + ·) →
              IsKModifsWitness 2 w w_cand p := by
  intro h
  have hc_w : lz77Complexity wWitness = 6 := by
    simp [lz77Complexity_eq_length_lz77Parse, lz77Parse_wWitness]
  have hc_w' : lz77Complexity wWitness' = 4 := by
    simp [lz77Complexity_eq_length_lz77Parse, lz77Parse_wWitness']
  have hpos : IsPositiveKModifsInstance 2 wWitness (1 / 4 : ℝ) := by
    refine ⟨wWitness', by decide, by decide, ?_⟩
    have hcnt : countPhrasesWithStartsAtLeast wWitness' wWitness 3 = 1 := by
      simp only [countPhrasesWithStartsAtLeast_eq_card_filter,
        lz77Complexity_eq_length_lz77Parse, phraseStartsIn_eq_card_filter,
        lz77Parse_wWitness, lz77Parse_wWitness']
      decide
    rw [hc_w', hcnt]
    norm_num
  have ht : Nat.ceil ((1 / 4 : ℝ) * (lz77Complexity wWitness : ℝ)) = 2 := by
    rw [hc_w]
    rw [Nat.ceil_eq_iff (by omega : 2 ≠ 0)]
    norm_num
  let P := consecutiveBlockPairs wWitness
  have hP_eq : P =
      {[false, false, false], [false, false, false, false, true],
       [false, false, true, true, false], [true, false, false, true, false],
       [false, true, false, false]} := by
    simp only [P, consecutiveBlockPairs, lz77Complexity_eq_length_lz77Parse, lz77Parse_wWitness]
    decide
  have hd_one : ∀ u ∈ ({[false, false, false], [false, false, true, true, false],
      [true, false, false, true, false], [false, true, false, false]} : Finset (List Bool)),
      hasseDist P u = 1 := by
    intro u hu
    have huP : u ∈ insert [] P := by
      rw [hP_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> decide
    refine hasseDist_eq_of_isHasseDist huP ⟨?_, ?_⟩
    · rw [hP_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> decide
    · intro d' hd'
      rcases d' with _ | d'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> simp [HasseReachableIn] at hd'
      · omega
  have hd_two : hasseDist P [false, false, false, false, true] = 2 := by
    refine hasseDist_eq_of_isHasseDist (by rw [hP_eq]; decide) ⟨?_, ?_⟩
    · rw [hP_eq]; decide
    · intro d' hd'
      rcases d' with _ | _ | d'
      · simp [HasseReachableIn] at hd'
      · exfalso
        have hnot : ¬ HasseReachableIn (insert [] P) 1 []
            [false, false, false, false, true] := by
          rw [hP_eq]; decide
        exact hnot hd'
      · omega
  have hP_mem : ∀ u, u ∈ P ↔ u = [false, false, false] ∨ u = [false, false, false, false, true] ∨
      u = [false, false, true, true, false] ∨ u = [true, false, false, true, false] ∨
      u = [false, true, false, false] := by
    intro u; rw [hP_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have hR0 : residueClass P 2 0 = {[false, false, false, false, true]} := by
    ext u
    simp only [residueClass, Finset.mem_filter, Finset.mem_singleton, hP_mem]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hmod⟩
      · rw [hd_one _ (by decide)] at hmod; omega
      · rfl
      · rw [hd_one _ (by decide)] at hmod; omega
      · rw [hd_one _ (by decide)] at hmod; omega
      · rw [hd_one _ (by decide)] at hmod; omega
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), by rw [hd_two]⟩
  have hR1 : residueClass P 2 1 =
      {[false, false, false], [false, false, true, true, false],
       [true, false, false, true, false], [false, true, false, false]} := by
    ext u
    simp only [residueClass, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hP_mem]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hmod⟩
      · exact Or.inl rfl
      · rw [hd_two] at hmod; omega
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by rw [hd_one _ (by decide)]⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rw [hd_one _ (by decide)]⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [hd_one _ (by decide)]⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by rw [hd_one _ (by decide)]⟩
  have hsp0 : IsSparsestResidue P 2 0 := by
    refine ⟨by omega, fun r hr ↦ ?_⟩
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl
    · exact le_rfl
    · rw [hR0, hR1]; decide
  have hsp0' : IsSparsestResidue P (Nat.ceil ((1 / 4 : ℝ) * (lz77Complexity wWitness : ℝ))) 0 := by
    rwa [ht]
  obtain ⟨x, hxR, pos, hpos_le, hdist2, hcand⟩ :=
    h wWitness (1 / 4) (by norm_num) (by norm_num) hpos 0 hsp0'
  rw [ht, hR0, Finset.mem_singleton] at hxR
  subst hxR
  have hpos_cases : pos = 5 ∨ pos = 7 := by
    have hpos_bound : pos ≤ 7 := by
      simp [wWitness] at hpos_le
      omega
    have hdec : ∀ p : Fin 8,
        wordHammingDist (subword wWitness p.1 (p.1 + 5))
          [false, false, false, false, true] = 2 → p.1 = 5 ∨ p.1 = 7 := by decide
    exact hdec ⟨pos, by omega⟩ (by simpa using hdist2)
  let wc := replaceSubword wWitness pos [false, false, false, false, true]
  have hwc_len : wc.length = wWitness.length := length_replaceSubword hpos_le
  have hwc_mism : mismatchPositions wWitness wc =
      (mismatchPositions (subword wWitness pos (pos + 5))
        [false, false, false, false, true]).image (pos + ·) := by
    rcases hpos_cases with rfl | rfl <;> decide
  have hwit := hcand wc hwc_len hwc_mism
  have hcnt0 : countPhrasesWithStartsAtLeast wc wWitness 3 = 0 ∧ 0 < lz77Complexity wc := by
    rcases hpos_cases with rfl | rfl
    · have hpwc : lz77Parse (replaceSubword wWitness 5 [false, false, false, false, true]) =
          [[false], [false, false], [false, false, false, false],
           [false, false, true], [false, false]] := by
        refine lz77Parse_eq_of_isLZ77Exhaustive (by decide) ?_ ?_
        · simp only [isLZ77History_cons, isLZ77History_nil]; decide
        · simp only [isLZ77Exhaustive_cons, isLZ77Exhaustive_nil]; decide
      refine ⟨?_, ?_⟩
      · simp only [wc, countPhrasesWithStartsAtLeast_eq_card_filter,
          lz77Complexity_eq_length_lz77Parse, phraseStartsIn_eq_card_filter,
          lz77Parse_wWitness, hpwc]
        decide
      · simp [wc, lz77Complexity_eq_length_lz77Parse, hpwc]
    · have hpwc : lz77Parse (replaceSubword wWitness 7 [false, false, false, false, true]) =
          [[false], [false, false], [false, false, true], [true, false],
           [false, false, false, true]] := by
        refine lz77Parse_eq_of_isLZ77Exhaustive (by decide) ?_ ?_
        · simp only [isLZ77History_cons, isLZ77History_nil]; decide
        · simp only [isLZ77Exhaustive_cons, isLZ77Exhaustive_nil]; decide
      refine ⟨?_, ?_⟩
      · simp only [wc, countPhrasesWithStartsAtLeast_eq_card_filter,
          lz77Complexity_eq_length_lz77Parse, phraseStartsIn_eq_card_filter,
          lz77Parse_wWitness, hpwc]
        decide
      · simp [wc, lz77Complexity_eq_length_lz77Parse, hpwc]
  have hreq := hwit.2.2
  rw [hcnt0.1] at hreq
  have hpos_wc : (0 : ℝ) < (lz77Complexity wc : ℝ) := Nat.cast_pos.mpr hcnt0.2
  linarith

end Refutations

end Papers.arxiv_2602_19649
