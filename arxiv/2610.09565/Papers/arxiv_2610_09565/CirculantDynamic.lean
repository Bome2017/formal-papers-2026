module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.DynamicColoring
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dynamic Chromatic Numbers of the Circulant Graphs $C_p(1, 3)$

Formalization (under standard Lean axioms) of the $r$-dynamic chromatic numbers
of the circulant graphs $C_p(1, 3)$ for $r \in \{2, 3, 4\}$, together with the chromatic number of
the square $C_p^2(1, 3) = C_p(1, 2, 3, 4, 6)$.

## Main declarations

- **Circulant carriers & structural properties**: `circulantOneThree`, `circulantOneThree_def`,
  `circulantOneThree_eq_circulantGraph`, `circulantOneThree_adj`, `circulantSquare`,
  `circulantSquare_def`, `circulantSquare_eq_circulantGraph`, `circulantSquare_adj`,
  `adj_circulantOneThree_add_one`, `adj_circulantOneThree_sub_one`,
  `adj_circulantOneThree_add_three`, `adj_circulantOneThree_sub_three`,
  `neighborFinset_circulantOneThree`, `isRegularOfDegree_four_circulantOneThree`,
  `square_circulantOneThree`.
- **Exact dynamic chromatic numbers of $C_p(1, 3)$**:
  - `dynamicChromaticNumber_circulantOneThree_two`: $\chi_2^d(C_p(1, 3)) = 3$ if $9 \mid p$, else
    $4$ (for $p \ge 6$).
  - `dynamicChromaticNumber_circulantOneThree_three`: $\chi_3^d(C_p(1, 3)) = 4$ if $12 \mid p$, else
    $5$ (for $p \ge 12$).
  - `dynamicChromaticNumber_circulantOneThree_four`: $\chi_4^d(C_p(1, 3))$ for $p \ge 12$.
- **Square chromatic number corollaries**: `chromaticNumber_circulantSquare`,
  `chromaticNumber_square_circulantOneThree`, `chromaticNumberENat_circulantSquare`.

## Source correspondence

Corresponds to `sections/intro.tex` and
`sections/{2,3,4}-dynamic-short.tex`:
- `sections/intro.tex` lines 133–136, 172–176: `circulantOneThree`, `circulantSquare`,
  `isRegularOfDegree_four_circulantOneThree`, `square_circulantOneThree`,
  `chromaticNumber_circulantSquare`.
- `sections/2-dynamic-short.tex`:
  `dynamicChromaticNumber_circulantOneThree_two`.
- `sections/3-dynamic-short.tex`:
  `dynamicChromaticNumber_circulantOneThree_three`.
- `sections/4-dynamic-short.tex`:
  `dynamicChromaticNumber_circulantOneThree_four`, `chromaticNumber_circulantSquare`.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph

/-! ### 1. Circulant Graphs $C_p(1, 3)$ and Their Squares $C_p(1, 2, 3, 4, 6)$ -/

section CirculantCarriers

/-- The circulant graph $C_p(1, 3)$ on `ZMod p` with jumps `{1, 3}`. -/
def circulantOneThree (p : ℕ) : SimpleGraph (ZMod p) :=
  SimpleGraph.circulantGraph ({1, 3} : Set (ZMod p))

/-- Definitional expansion of `circulantOneThree`. -/
theorem circulantOneThree_def (p : ℕ) :
    circulantOneThree p = SimpleGraph.circulantGraph ({1, 3} : Set (ZMod p)) :=
  rfl

/-- `circulantOneThree p` is literally `SimpleGraph.circulantGraph ({1, 3} : Set (ZMod p))`. -/
theorem circulantOneThree_eq_circulantGraph (p : ℕ) :
    circulantOneThree p = SimpleGraph.circulantGraph ({1, 3} : Set (ZMod p)) :=
  rfl

/-- Adjacency characterization of `circulantOneThree p`. -/
@[simp, grind =]
lemma circulantOneThree_adj (p : ℕ) (u v : ZMod p) :
    (circulantOneThree p).Adj u v ↔
      u ≠ v ∧ ((u - v = 1 ∨ u - v = 3) ∨ (v - u = 1 ∨ v - u = 3)) := by
  simp [circulantOneThree, SimpleGraph.circulantGraph_adj]

instance instDecidableRelCirculantOneThreeAdj (p : ℕ) :
    DecidableRel (circulantOneThree p).Adj :=
  fun u v ↦ decidable_of_iff _ (circulantOneThree_adj p u v).symm

private lemma circulantOneThree_adj_imp_mem {p : ℕ} {x w : ZMod p}
    (hw : (circulantOneThree p).Adj x w) :
    w ∈ ({x - 3, x - 1, x + 1, x + 3} : Finset (ZMod p)) := by
  rw [circulantOneThree_adj] at hw; simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hw.2 with (h | h) | (h | h)
  · right; left; rw [← h]; ring
  · left; rw [← h]; ring
  · right; right; left; rw [← h]; ring
  · right; right; right; rw [← h]; ring

instance instLocallyFiniteCirculantOneThree (p : ℕ) :
    (circulantOneThree p).LocallyFinite := fun x ↦
  Fintype.ofFinset (({x - 3, x - 1, x + 1, x + 3} : Finset (ZMod p)).filter
      fun w ↦ (circulantOneThree p).Adj x w) fun _ ↦ by
    rw [Finset.mem_filter, mem_neighborSet]
    exact ⟨fun hw ↦ hw.2, fun hw ↦ ⟨circulantOneThree_adj_imp_mem hw, hw⟩⟩

/-- The circulant graph $C_p(1, 2, 3, 4, 6)$ on `ZMod p`, representing the square of
`circulantOneThree p`. -/
def circulantSquare (p : ℕ) : SimpleGraph (ZMod p) :=
  SimpleGraph.circulantGraph ({1, 2, 3, 4, 6} : Set (ZMod p))

/-- Definitional expansion of `circulantSquare`. -/
theorem circulantSquare_def (p : ℕ) :
    circulantSquare p = SimpleGraph.circulantGraph ({1, 2, 3, 4, 6} : Set (ZMod p)) :=
  rfl

/-- `circulantSquare p` is literally
`SimpleGraph.circulantGraph ({1, 2, 3, 4, 6} : Set (ZMod p))`. -/
theorem circulantSquare_eq_circulantGraph (p : ℕ) :
    circulantSquare p = SimpleGraph.circulantGraph ({1, 2, 3, 4, 6} : Set (ZMod p)) :=
  rfl

/-- Adjacency characterization of `circulantSquare p`. -/
@[simp, grind =]
lemma circulantSquare_adj (p : ℕ) (u v : ZMod p) :
    (circulantSquare p).Adj u v ↔
      u ≠ v ∧
        ((u - v = 1 ∨ u - v = 2 ∨ u - v = 3 ∨ u - v = 4 ∨ u - v = 6) ∨
          (v - u = 1 ∨ v - u = 2 ∨ v - u = 3 ∨ v - u = 4 ∨ v - u = 6)) := by
  simp [circulantSquare, SimpleGraph.circulantGraph_adj]

instance instDecidableRelCirculantSquareAdj (p : ℕ) :
    DecidableRel (circulantSquare p).Adj :=
  fun u v ↦ decidable_of_iff _ (circulantSquare_adj p u v).symm

private lemma natCast_ne_zero_of_pos_of_lt {p a : ℕ} (ha0 : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := by
  intro h; rw [ZMod.natCast_eq_zero_iff] at h
  have hle := Nat.le_of_dvd ha0 h; omega

private lemma add_natCast_ne {p a : ℕ} (ha0 : 0 < a) (hap : a < p) (x : ZMod p) :
    x ≠ x + (a : ZMod p) := fun h ↦
  natCast_ne_zero_of_pos_of_lt ha0 hap (by have := congrArg (· - x) h; simpa using this.symm)

/-- For `4 ≤ p`, every vertex `x` is adjacent to `x + 1` in `circulantOneThree p`. -/
lemma adj_circulantOneThree_add_one {p : ℕ} (hp : 4 ≤ p) (x : ZMod p) :
    (circulantOneThree p).Adj x (x + 1) := by
  rw [circulantOneThree_adj]
  exact ⟨by simpa using add_natCast_ne (p := p) (a := 1) (by omega) (by omega) x,
    Or.inr (Or.inl (by ring))⟩

/-- For `4 ≤ p`, every vertex `x` is adjacent to `x - 1` in `circulantOneThree p`. -/
lemma adj_circulantOneThree_sub_one {p : ℕ} (hp : 4 ≤ p) (x : ZMod p) :
    (circulantOneThree p).Adj x (x - 1) := by
  simpa [sub_add_cancel] using (adj_circulantOneThree_add_one hp (x - 1)).symm

/-- For `4 ≤ p`, every vertex `x` is adjacent to `x + 3` in `circulantOneThree p`. -/
lemma adj_circulantOneThree_add_three {p : ℕ} (hp : 4 ≤ p) (x : ZMod p) :
    (circulantOneThree p).Adj x (x + 3) := by
  rw [circulantOneThree_adj]
  exact ⟨by simpa using add_natCast_ne (p := p) (a := 3) (by omega) (by omega) x,
    Or.inr (Or.inr (by ring))⟩

/-- For `4 ≤ p`, every vertex `x` is adjacent to `x - 3` in `circulantOneThree p`. -/
lemma adj_circulantOneThree_sub_three {p : ℕ} (hp : 4 ≤ p) (x : ZMod p) :
    (circulantOneThree p).Adj x (x - 3) := by
  simpa [sub_add_cancel] using (adj_circulantOneThree_add_three hp (x - 3)).symm

/-- For `4 ≤ p`, the neighbor finset of `x` in `circulantOneThree p` is
`{x - 3, x - 1, x + 1, x + 3}`. -/
lemma neighborFinset_circulantOneThree {p : ℕ} (hp : 4 ≤ p) (x : ZMod p)
    [Fintype ((circulantOneThree p).neighborSet x)] :
    (circulantOneThree p).neighborFinset x = {x - 3, x - 1, x + 1, x + 3} := by
  ext w; rw [mem_neighborFinset]
  refine ⟨circulantOneThree_adj_imp_mem, fun hw ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  exacts [adj_circulantOneThree_sub_three hp x, adj_circulantOneThree_sub_one hp x,
    adj_circulantOneThree_add_one hp x, adj_circulantOneThree_add_three hp x]

/-- For `7 ≤ p`, `circulantOneThree p` is `4`-regular. -/
theorem isRegularOfDegree_four_circulantOneThree {p : ℕ} (hp : 7 ≤ p) :
    (circulantOneThree p).IsRegularOfDegree 4 := by
  intro x
  rw [← card_neighborFinset_eq_degree, neighborFinset_circulantOneThree (by omega) x]
  have hdiff : ∀ {a : ℕ}, 0 < a → a < p →
      ∀ u v : ZMod p, v - u = (a : ZMod p) → u ≠ v := fun ha0 hap u v huv heq ↦ by
    rw [heq, sub_self] at huv; exact natCast_ne_zero_of_pos_of_lt ha0 hap huv.symm
  rw [Finset.card_insert_of_notMem (by
      simp [hdiff (a := 2) (by omega) (by omega) (x - 3) (x - 1) (by ring),
        hdiff (a := 4) (by omega) (by omega) (x - 3) (x + 1) (by ring),
        hdiff (a := 6) (by omega) (by omega) (x - 3) (x + 3) (by ring)]),
    Finset.card_insert_of_notMem (by
      simp [hdiff (a := 2) (by omega) (by omega) (x - 1) (x + 1) (by ring),
        hdiff (a := 4) (by omega) (by omega) (x - 1) (x + 3) (by ring)]),
    Finset.card_insert_of_notMem (by
      simp [hdiff (a := 2) (by omega) (by omega) (x + 1) (x + 3) (by ring)]),
    Finset.card_singleton]

private lemma sum_step_mem {p : ℕ} {a b : ZMod p}
    (ha : (a = 1 ∨ a = 3) ∨ (a = -1 ∨ a = -3))
    (hb : (b = 1 ∨ b = 3) ∨ (b = -1 ∨ b = -3)) :
    (a + b = 1 ∨ a + b = 2 ∨ a + b = 3 ∨ a + b = 4 ∨ a + b = 6) ∨
      (-(a + b) = 1 ∨ -(a + b) = 2 ∨ -(a + b) = 3 ∨ -(a + b) = 4 ∨ -(a + b) = 6) ∨
      a + b = 0 := by
  rcases ha with (rfl | rfl) | (rfl | rfl) <;> rcases hb with (rfl | rfl) | (rfl | rfl)
  exacts [Or.inl (Or.inr (Or.inl (by ring))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))),
    Or.inr (Or.inr (by ring)), Or.inr (Or.inl (Or.inr (Or.inl (by ring)))),
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))),
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by ring))))), Or.inl (Or.inr (Or.inl (by ring))),
    Or.inr (Or.inr (by ring)), Or.inr (Or.inr (by ring)),
    Or.inl (Or.inr (Or.inl (by ring))), Or.inr (Or.inl (Or.inr (Or.inl (by ring)))),
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))),
    Or.inr (Or.inl (Or.inr (Or.inl (by ring)))), Or.inr (Or.inr (by ring)),
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))),
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by ring))))))]

/-- For `4 ≤ p`, the graph square `(circulantOneThree p).square` equals `circulantSquare p`. -/
theorem square_circulantOneThree {p : ℕ} (hp : 4 ≤ p) :
    (circulantOneThree p).square = circulantSquare p := by
  ext u v; rw [square_adj_iff, circulantSquare_adj]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩⟩
  · rcases h with h1 | ⟨w, huw, hwv⟩
    · rw [circulantOneThree_adj] at h1
      rcases h1.2 with (h | h) | (h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rw [circulantOneThree_adj] at huw hwv
      have hpm : ∀ {x y : ZMod p}, ((x - y = 1 ∨ x - y = 3) ∨ (y - x = 1 ∨ y - x = 3)) →
          (x - y = 1 ∨ x - y = 3) ∨ (x - y = -1 ∨ x - y = -3) := by
        rintro x y ((h | h) | (h | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl (by rw [← h]; ring))
        · exact Or.inr (Or.inr (by rw [← h]; ring))
      rcases sum_step_mem (hpm huw.2) (hpm hwv.2) with hpos | hneg | hzero
      · left; simpa [sub_add_sub_cancel] using hpos
      · right; simpa [sub_add_sub_cancel, neg_sub] using hneg
      · exact False.elim (hne (sub_eq_zero.mp (by rw [← sub_add_sub_cancel u w v]; exact hzero)))
  · have hstep : ∀ x y : ZMod p, x ≠ y →
        (x - y = 1 ∨ x - y = 2 ∨ x - y = 3 ∨ x - y = 4 ∨ x - y = 6) →
        (circulantOneThree p).Adj x y ∨
          ∃ w, (circulantOneThree p).Adj x w ∧ (circulantOneThree p).Adj w y := by
      intro x y hxy hsub
      rcases hsub with hd | hd | hd | hd | hd
      · left; exact (circulantOneThree_adj p x y).mpr ⟨hxy, Or.inl (Or.inl hd)⟩
      · right; refine ⟨y + 1, ?_, (adj_circulantOneThree_add_one hp y).symm⟩
        rw [show x = y + 2 by rw [← hd]; ring]
        simpa [show y + 2 - 1 = y + 1 by ring] using adj_circulantOneThree_sub_one hp (y + 2)
      · left; exact (circulantOneThree_adj p x y).mpr ⟨hxy, Or.inl (Or.inr hd)⟩
      · right; refine ⟨y + 1, ?_, (adj_circulantOneThree_add_one hp y).symm⟩
        rw [show x = y + 4 by rw [← hd]; ring]
        simpa [show y + 1 + 3 = y + 4 by ring] using
          (adj_circulantOneThree_add_three hp (y + 1)).symm
      · right; refine ⟨y + 3, ?_, (adj_circulantOneThree_add_three hp y).symm⟩
        rw [show x = y + 6 by rw [← hd]; ring]
        simpa [show y + 3 + 3 = y + 6 by ring] using
          (adj_circulantOneThree_add_three hp (y + 3)).symm
    rcases h with hl | hr
    · exact hstep u v hne hl
    · rcases hstep v u hne.symm hr with hadj | ⟨w, hvw, hwu⟩
      · exact Or.inl hadj.symm
      · exact Or.inr ⟨w, hwu.symm, hvw.symm⟩

end CirculantCarriers

/-! ### 2. Periodic and Word-Based Colorings -/

section WordColorings

private def wordAt (a m t k : ℕ) (ha : 0 < a) (ht : 0 < t)
    (A : Fin a → Fin k) (T : Fin t → Fin k) (i : ℕ) : Fin k :=
  if _h : i < a * m then A ⟨i % a, Nat.mod_lt i ha⟩
  else T ⟨(i - a * m) % t, Nat.mod_lt _ ht⟩

private def doubleWord {n k : ℕ} (w : Fin n → Fin k) : Fin (n + n) → Fin k :=
  fun i ↦ if h : i.1 < n then w ⟨i.1, h⟩ else w ⟨i.1 - n, by omega⟩

private def wordA2 : Fin 4 → Fin 4 := fun i ↦ i
private def wordA3 : Fin 5 → Fin 5 := fun i ↦ i
private def wordA4 : Fin 5 → Fin 6 := fun i ↦ ⟨i.1, by omega⟩
private def wordA7 : Fin 5 → Fin 7 := fun i ↦ ⟨i.1, by omega⟩
private def wordD4 : Fin 7 → Fin 7 := fun i ↦ i
private def wordE4 : Fin 8 → Fin 8 := fun i ↦ i
private def wordB4 : Fin 12 → Fin 6 := ![0, 1, 2, 3, 4, 0, 5, 2, 1, 4, 3, 5]
private def wordC4 : Fin 18 → Fin 6 := ![0, 1, 2, 3, 4, 0, 1, 5, 3, 4, 2, 1, 5, 0, 4, 2, 3, 5]
private def wordB42 : Fin 24 → Fin 6 := doubleWord wordB4
private def wordC42 : Fin 36 → Fin 6 := doubleWord wordC4

private def hasTwoDistinct {k : ℕ} (a b c d : Fin k) : Bool :=
  a != b || a != c || a != d

private def tripleDistinct {k : ℕ} (a b c : Fin k) : Bool :=
  a != b && a != c && b != c

private def hasThreeDistinct {k : ℕ} (a b c d : Fin k) : Bool :=
  tripleDistinct a b c || tripleDistinct a b d ||
    tripleDistinct a c d || tripleDistinct b c d

private def checkDyn13At (p r k : ℕ) (w : Fin p → Fin k) (i : Fin p) : Bool :=
  let c0 := w i
  let cm3 := w ⟨(i.1 + (p - 3)) % p, Nat.mod_lt _ (Fin.pos i)⟩
  let cm1 := w ⟨(i.1 + (p - 1)) % p, Nat.mod_lt _ (Fin.pos i)⟩
  let cp1 := w ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩
  let cp3 := w ⟨(i.1 + 3) % p, Nat.mod_lt _ (Fin.pos i)⟩
  (c0 != cp1) && (c0 != cp3) &&
    (if r ≤ 2 then hasTwoDistinct cm3 cm1 cp1 cp3
     else hasThreeDistinct cm3 cm1 cp1 cp3)

private def checkDyn13 (p r k : ℕ) (w : Fin p → Fin k) : Bool :=
  (List.finRange p).all (checkDyn13At p r k w)

private lemma card_ge_two_of_hasTwoDistinct {k : ℕ} {a b c d : Fin k}
    (h : hasTwoDistinct a b c d = true) : 2 ≤ ({a, b, c, d} : Finset (Fin k)).card := by
  simp only [hasTwoDistinct, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with (hab | hac) | had <;>
    exact (Finset.card_pair ‹_›).symm.trans_le (Finset.card_le_card (by intro x hx; aesop))

private lemma card_ge_three_of_hasThreeDistinct {k : ℕ} {a b c d : Fin k}
    (h : hasThreeDistinct a b c d = true) : 3 ≤ ({a, b, c, d} : Finset (Fin k)).card := by
  have htr : ∀ {x y z : Fin k} {S : Finset (Fin k)},
      tripleDistinct x y z = true → x ∈ S → y ∈ S → z ∈ S → 3 ≤ S.card := by
    intro x y z S ht hx hy hz
    simp only [tripleDistinct, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
    have hcard : ({x, y, z} : Finset (Fin k)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ht.1.1, ht.1.2]), Finset.card_pair ht.2]
    refine hcard ▸ Finset.card_le_card fun w hw ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  simp only [hasThreeDistinct, Bool.or_eq_true] at h
  rcases h with ((h1 | h2) | h3) | h4 <;> exact htr ‹_› (by simp) (by simp) (by simp)

private lemma zmod_val_add_nat {p : ℕ} [NeZero p] (x : ZMod p) (d : ℕ) :
    (x + (d : ZMod p)).val = (x.val + d) % p := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

private lemma zmod_val_sub_nat {p : ℕ} [NeZero p] (x : ZMod p) {d : ℕ} (hd : d ≤ p) :
    (x - (d : ZMod p)).val = (x.val + (p - d)) % p := by
  have hsum : (d : ZMod p) + ((p - d : ℕ) : ZMod p) = 0 := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hd, ZMod.natCast_self]
  rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_right hsum).symm, zmod_val_add_nat]

private lemma dynamicColorable_circulantOneThree_of_dvd {p d r k : ℕ} (hp : 4 ≤ p)
    (hd4 : 4 ≤ d) (hd : d ∣ p) (w : Fin d → Fin k)
    (hw : checkDyn13 d r k w = true) (hr : r = 2 ∨ r = 3) :
    DynamicColorable (circulantOneThree p) r k := by
  have : NeZero d := ⟨by omega⟩
  let f : ZMod p →+* ZMod d := ZMod.castHom hd (ZMod d)
  let c₀ : ZMod d → Fin k := fun y ↦ w ⟨y.val, ZMod.val_lt y⟩
  have hcheck : ∀ y : ZMod d, (c₀ y ≠ c₀ (y + 1) ∧ c₀ y ≠ c₀ (y + 3)) ∧
      r ≤ ({c₀ (y - 3), c₀ (y - 1), c₀ (y + 1), c₀ (y + 3)} : Finset (Fin k)).card := fun y ↦ by
    let i : Fin d := ⟨y.val, ZMod.val_lt y⟩
    have hi := (List.all_eq_true.mp hw) i (List.mem_finRange i)
    simp only [checkDyn13At, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    have hm3 : (y - 3).val = (y.val + (d - 3)) % d := by
      simpa using zmod_val_sub_nat y (d := 3) (by omega)
    have hm1 : (y - 1).val = (y.val + (d - 1)) % d := by
      simpa using zmod_val_sub_nat y (d := 1) (by omega)
    have hp1 : (y + 1).val = (y.val + 1) % d := by simpa using zmod_val_add_nat y 1
    have hp3 : (y + 3).val = (y.val + 3) % d := by simpa using zmod_val_add_nat y 3
    refine ⟨⟨by simpa [c₀, i, hp1] using hi.1.1, by simpa [c₀, i, hp3] using hi.1.2⟩, ?_⟩
    rcases hr with rfl | rfl
    · simpa [c₀, hm3, hm1, hp1, hp3] using card_ge_two_of_hasTwoDistinct (by simpa using hi.2)
    · simpa [c₀, hm3, hm1, hp1, hp3] using card_ge_three_of_hasThreeDistinct (by simpa using hi.2)
  refine ⟨c₀ ∘ f, isDynamicColoring_iff_finset.mpr ⟨fun u v huv ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [circulantOneThree_adj] at huv
    rcases huv.2 with (h | h) | (h | h)
    · rw [show u = v + 1 by rw [← h]; ring]
      simpa [map_add, map_one] using (hcheck (f v)).1.1.symm
    · rw [show u = v + 3 by rw [← h]; ring]
      simpa [map_add, map_ofNat] using (hcheck (f v)).1.2.symm
    · rw [show v = u + 1 by rw [← h]; ring]
      simpa [map_add, map_one] using (hcheck (f u)).1.1
    · rw [show v = u + 3 by rw [← h]; ring]
      simpa [map_add, map_ofNat] using (hcheck (f u)).1.2
  · rw [neighborFinset_circulantOneThree hp x]
    simp only [Finset.image_insert, Finset.image_singleton, Function.comp_apply,
      map_sub, map_add, map_one, map_ofNat]
    exact (min_le_left _ _).trans (hcheck (f x)).2

private lemma dynamicColorable_circulantOneThree_of_check {p r k : ℕ} (hp : 4 ≤ p)
    (w : Fin p → Fin k) (hw : checkDyn13 p r k w = true) (hr : r = 2 ∨ r = 3) :
    DynamicColorable (circulantOneThree p) r k :=
  dynamicColorable_circulantOneThree_of_dvd hp hp (dvd_refl p) w hw hr

private lemma mul_split (a m k : ℕ) (hk : k ≤ m) : a * m = a * (m - k) + a * k := by
  have : m = (m - k) + k := by omega
  conv_lhs => rw [this, Nat.mul_add]

private lemma sub_mod_eq_add_mod {i a d : ℕ} (ha : 0 < a) (hd : d ≤ a) (hdi : d ≤ i) :
    (i - d) % a = (a + i % a - d) % a := by
  have hdiv : a * (i / a) + i % a = i := Nat.div_add_mod i a
  by_cases hmod : d ≤ i % a
  · rw [show i - d = a * (i / a) + (i % a - d) by omega, Nat.mul_add_mod,
      show a + i % a - d = a + (i % a - d) by omega, Nat.add_mod_left]
  · rcases Nat.eq_zero_or_pos (i / a) with h0 | hq
    · rw [h0, Nat.mul_zero, zero_add] at hdiv; omega
    · have hsp := mul_split a (i / a) 1 hq; rw [Nat.mul_one] at hsp
      have heq_sub : i - d = a * (i / a - 1) + (a + i % a - d) := by
        conv_lhs => rw [← hdiv, hsp, add_assoc]
        exact Nat.add_sub_assoc (by omega) _
      rw [heq_sub, Nat.mul_add_mod]

private lemma add_mod_sub_eq {p a b : ℕ} (ha : a ≤ b) (hlt : b - a < p) (hap : a ≤ p) :
    (b + (p - a)) % p = b - a := by
  rw [show b + (p - a) = p + (b - a) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]

private lemma add_mod_wrap_eq {p a b : ℕ} (hle : p ≤ a + b) (hlt : a + b < 2 * p) :
    (a + b) % p = a + b - p := by
  conv_lhs => rw [show a + b = p + (a + b - p) by omega]
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma checkDyn13_wordAt_of_base {a m t r k : ℕ} (ha : 4 ≤ a) (ht : 0 < t)
    (hm : 3 ≤ m) (A : Fin a → Fin k) (T : Fin t → Fin k)
    (hbase : checkDyn13 (a * 3 + t) r k
      (fun i ↦ wordAt a 3 t k (by omega) ht A T i.1) = true) :
    checkDyn13 (a * m + t) r k
      (fun i ↦ wordAt a m t k (by omega) ht A T i.1) = true := by
  rw [checkDyn13, List.all_eq_true]
  intro i _
  have hm3 : a * 3 ≤ a * m := Nat.mul_le_mul_left a hm
  have him_lt := i.2
  have hmul : a * m = a * (m - 3) + a * 3 := mul_split a m 3 hm
  have match_at : ∀ (j : ℕ) (hj : j < a * 3 + t),
      (∀ d : ℕ, d ∈ ([0, 1, 3] : List ℕ) →
        wordAt a m t k (by omega) ht A T ((i.1 + d) % (a * m + t)) =
          wordAt a 3 t k (by omega) ht A T ((j + d) % (a * 3 + t))) →
      (∀ d : ℕ, d ∈ ([1, 3] : List ℕ) →
        wordAt a m t k (by omega) ht A T ((i.1 + (a * m + t - d)) % (a * m + t)) =
          wordAt a 3 t k (by omega) ht A T ((j + (a * 3 + t - d)) % (a * 3 + t))) →
      checkDyn13At (a * m + t) r k (fun z ↦ wordAt a m t k (by omega) ht A T z.1) i = true :=
    fun j hj ha_eq hs_eq ↦ by
      have hjf := (List.all_eq_true.mp hbase) ⟨j, hj⟩ (List.mem_finRange _)
      simp only [checkDyn13At] at hjf ⊢
      have h0 : wordAt a m t k (by omega) ht A T i.1 = wordAt a 3 t k (by omega) ht A T j := by
        simpa [Nat.mod_eq_of_lt him_lt, Nat.mod_eq_of_lt hj] using ha_eq 0 (by simp)
      rw [h0, hs_eq 3 (by simp), hs_eq 1 (by simp), ha_eq 1 (by simp), ha_eq 3 (by simp)]
      exact hjf
  by_cases hleft : i.1 < 3
  · refine match_at i.1 (by omega) ?_ ?_
    · intro d hd; have hd3 : d ≤ 3 := by simp at hd; omega
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [wordAt, show i.1 + d < a * m by omega, ↓reduceDIte, show i.1 + d < a * 3 by omega]
    · intro d hd; have hd3 : d ≤ 3 := by simp at hd; omega
      by_cases hxd : d ≤ i.1
      · rw [add_mod_sub_eq hxd (by omega) (by omega), add_mod_sub_eq hxd (by omega) (by omega)]
        simp only [wordAt, show i.1 - d < a * m by omega, ↓reduceDIte,
          show i.1 - d < a * 3 by omega]
      · by_cases hdt : d ≤ t + i.1
        · rw [show (i.1 + (a * m + t - d)) % (a * m + t) = a * m + (t + i.1 - d) by
              rw [show i.1 + (a * m + t - d) = a * m + (t + i.1 - d) by omega,
                Nat.mod_eq_of_lt (by omega)],
            show (i.1 + (a * 3 + t - d)) % (a * 3 + t) = a * 3 + (t + i.1 - d) by
              rw [show i.1 + (a * 3 + t - d) = a * 3 + (t + i.1 - d) by omega,
                Nat.mod_eq_of_lt (by omega)]]
          simp only [wordAt, show ¬ (a * m + (t + i.1 - d) < a * m) by omega, ↓reduceDIte,
            show ¬ (a * 3 + (t + i.1 - d) < a * 3) by omega, Nat.add_sub_cancel_left]
        · rw [show (i.1 + (a * m + t - d)) % (a * m + t) = a * m - (d - t - i.1) by
              rw [show i.1 + (a * m + t - d) = a * m - (d - t - i.1) by omega,
                Nat.mod_eq_of_lt (by omega)],
            show (i.1 + (a * 3 + t - d)) % (a * 3 + t) = a * 3 - (d - t - i.1) by
              rw [show i.1 + (a * 3 + t - d) = a * 3 - (d - t - i.1) by omega,
                Nat.mod_eq_of_lt (by omega)]]
          simp only [wordAt, show a * m - (d - t - i.1) < a * m by omega, ↓reduceDIte,
            show a * 3 - (d - t - i.1) < a * 3 by omega]
          have hsp := mul_split a m 1 (by omega); rw [Nat.mul_one] at hsp
          refine congrArg A (Fin.ext ?_)
          have heq : (a * m - (d - t - i.1)) % a = (a * 3 - (d - t - i.1)) % a := by
            rw [show a * m - (d - t - i.1) = a * (m - 1) + (a - (d - t - i.1)) by omega,
              show a * 3 - (d - t - i.1) = a * 2 + (a - (d - t - i.1)) by omega,
              Nat.mul_add_mod, Nat.mul_add_mod]
          exact heq
  · by_cases hint : i.1 + 3 < a * m
    · have hmod_lt : i.1 % a < a := Nat.mod_lt i.1 (by omega)
      refine match_at (a + i.1 % a) (by omega) ?_ ?_
      · intro d hd; have hd3 : d ≤ 3 := by simp at hd; omega
        rw [Nat.mod_eq_of_lt (show i.1 + d < a * m + t by omega),
          Nat.mod_eq_of_lt (show a + i.1 % a + d < a * 3 + t by omega)]
        simp only [wordAt, show i.1 + d < a * m by omega, ↓reduceDIte,
          show a + i.1 % a + d < a * 3 by omega]
        refine congrArg A (Fin.ext ?_)
        have heq : (i.1 + d) % a = (a + i.1 % a + d) % a := by
          rw [Nat.add_assoc, Nat.add_mod_left, Nat.mod_add_mod]
        exact heq
      · intro d hd; have hd3 : d ≤ 3 := by simp at hd; omega
        rw [add_mod_sub_eq (by omega) (by omega) (by omega),
          add_mod_sub_eq (by omega) (by omega) (by omega)]
        simp only [wordAt, show i.1 - d < a * m by omega, ↓reduceDIte,
          show a + i.1 % a - d < a * 3 by omega]
        exact congrArg A (Fin.ext (sub_mod_eq_add_mod (by omega) (by omega) (by omega)))
    · have him : a * (m - 3) ≤ i.1 := by omega
      have hsync : ∀ z : ℕ, a * (m - 3) ≤ z → z < a * m + t →
          wordAt a m t k (by omega) ht A T z =
            wordAt a 3 t k (by omega) ht A T (z - a * (m - 3)) := fun z hz1 hz2 ↦ by
        by_cases hzm : z < a * m
        · simp only [wordAt, hzm, ↓reduceDIte, show z - a * (m - 3) < a * 3 by omega]
          refine congrArg A (Fin.ext ?_)
          have heq : z % a = (z - a * (m - 3)) % a := by
            conv_lhs => rw [show z = a * (m - 3) + (z - a * (m - 3)) by omega, Nat.mul_add_mod]
          exact heq
        · simp only [wordAt, hzm, ↓reduceDIte, show ¬ (z - a * (m - 3) < a * 3) by omega]
          refine congrArg T (Fin.ext ?_)
          have heq : (z - a * m) % t = (z - a * (m - 3) - a * 3) % t := by
            rw [show z - a * (m - 3) - a * 3 = z - a * m by omega]
          exact heq
      refine match_at (i.1 - a * (m - 3)) (by omega) ?_ ?_
      · intro d hd; have hd3 : d ≤ 3 := by simp at hd; omega
        by_cases hwrap : i.1 + d < a * m + t
        · rw [Nat.mod_eq_of_lt hwrap, Nat.mod_eq_of_lt (by omega),
            show i.1 - a * (m - 3) + d = (i.1 + d) - a * (m - 3) by omega]
          exact hsync (i.1 + d) (by omega) hwrap
        · rw [add_mod_wrap_eq (by omega) (by omega), add_mod_wrap_eq (by omega) (by omega),
            ← show i.1 + d - (a * m + t) = i.1 - a * (m - 3) + d - (a * 3 + t) by omega]
          simp only [wordAt, show i.1 + d - (a * m + t) < a * m by omega, ↓reduceDIte,
            show i.1 + d - (a * m + t) < a * 3 by omega]
      · intro d hd; have hd3 : d ≤ 3 := by simp at hd; omega
        rw [add_mod_sub_eq (by omega) (by omega) (by omega),
          add_mod_sub_eq (by omega) (by omega) (by omega),
          show i.1 - a * (m - 3) - d = (i.1 - d) - a * (m - 3) by omega]
        exact hsync (i.1 - d) (by omega) (by omega)

private def checkSquareAt (p k : ℕ) (w : Fin p → Fin k) (i : Fin p) : Bool :=
  let c0 := w i
  (c0 != w ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩) &&
  (c0 != w ⟨(i.1 + 2) % p, Nat.mod_lt _ (Fin.pos i)⟩) &&
  (c0 != w ⟨(i.1 + 3) % p, Nat.mod_lt _ (Fin.pos i)⟩) &&
  (c0 != w ⟨(i.1 + 4) % p, Nat.mod_lt _ (Fin.pos i)⟩) &&
  (c0 != w ⟨(i.1 + 6) % p, Nat.mod_lt _ (Fin.pos i)⟩)

private def checkSquareWord (p k : ℕ) (w : Fin p → Fin k) : Bool :=
  (List.finRange p).all (checkSquareAt p k w)

private lemma colorable_circulantSquare_of_dvd {p d k : ℕ} (hd1 : 1 ≤ d)
    (hd : d ∣ p) (w : Fin d → Fin k) (hw : checkSquareWord d k w = true) :
    (circulantSquare p).Colorable k := by
  have : NeZero d := ⟨by omega⟩
  let f : ZMod p →+* ZMod d := ZMod.castHom hd (ZMod d)
  let c₀ : ZMod d → Fin k := fun z ↦ w ⟨z.val, ZMod.val_lt z⟩
  have hshift : ∀ x : ZMod d, ∀ s ∈ ([1, 2, 3, 4, 6] : List ℕ), c₀ x ≠ c₀ (x + (s : ZMod d)) := by
    intro x s hs
    let i : Fin d := ⟨x.val, ZMod.val_lt x⟩
    have hi := (List.all_eq_true.mp hw) i (List.mem_finRange i)
    simp only [checkSquareAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    have hadd1 : (x + 1).val = (x.val + 1) % d := by simpa using zmod_val_add_nat x 1
    have hadd2 : (x + 2).val = (x.val + 2) % d := by simpa using zmod_val_add_nat x 2
    have hadd3 : (x + 3).val = (x.val + 3) % d := by simpa using zmod_val_add_nat x 3
    have hadd4 : (x + 4).val = (x.val + 4) % d := by simpa using zmod_val_add_nat x 4
    have hadd6 : (x + 6).val = (x.val + 6) % d := by simpa using zmod_val_add_nat x 6
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · simpa [c₀, i, hadd1] using hi.1.1.1.1
    · simpa [c₀, i, hadd2] using hi.1.1.1.2
    · simpa [c₀, i, hadd3] using hi.1.1.2
    · simpa [c₀, i, hadd4] using hi.1.2
    · simpa [c₀, i, hadd6] using hi.2
  have hpair : ∀ x y : ZMod p,
      (x - y = 1 ∨ x - y = 2 ∨ x - y = 3 ∨ x - y = 4 ∨ x - y = 6) → c₀ (f x) ≠ c₀ (f y) := by
    intro x y hd
    have hstep : ∀ s ∈ ([1, 2, 3, 4, 6] : List ℕ), x - y = (s : ZMod p) → c₀ (f x) ≠ c₀ (f y) :=
      fun s hs hx ↦ by
        rw [show x = y + (s : ZMod p) by rw [← hx]; ring, map_add, map_natCast]
        exact (hshift (f y) s hs).symm
    rcases hd with h | h | h | h | h
    · exact hstep 1 (by simp) (by simpa using h)
    · exact hstep 2 (by simp) (by simpa using h)
    · exact hstep 3 (by simp) (by simpa using h)
    · exact hstep 4 (by simp) (by simpa using h)
    · exact hstep 6 (by simp) (by simpa using h)
  refine ⟨Coloring.mk (c₀ ∘ f) fun {u v} huv ↦ ?_⟩
  rw [circulantSquare_adj] at huv
  rcases huv.2 with h | h
  · exact hpair u v h
  · exact (hpair v u h).symm

private lemma colorable_circulantSquare_of_check {p k : ℕ} (hp : 1 ≤ p)
    (w : Fin p → Fin k) (hw : checkSquareWord p k w = true) :
    (circulantSquare p).Colorable k :=
  colorable_circulantSquare_of_dvd hp (dvd_refl p) w hw

private lemma checkSquareWord_wordAt_of_base {m t k : ℕ} (ht : 12 ≤ t)
    (A : Fin 5 → Fin k) (T : Fin t → Fin k)
    (hA : ∀ i : Fin 5, (A i).1 = i.1)
    (hT : ∀ j : Fin 6, T ⟨j.1, by omega⟩ = A ⟨j.1 % 5, Nat.mod_lt _ (by omega)⟩)
    (hbase : checkSquareWord (5 * 2 + t) k
      (fun i ↦ wordAt 5 2 t k (Nat.zero_lt_succ 4)
        (Nat.lt_of_lt_of_le (by decide) ht) A T i.1) = true) :
    checkSquareWord (5 * m + t) k
      (fun i ↦ wordAt 5 m t k (Nat.zero_lt_succ 4)
        (Nat.lt_of_lt_of_le (by decide) ht) A T i.1) = true := by
  rw [checkSquareWord, List.all_eq_true]
  intro i _
  have him_lt := i.2
  have match_at : ∀ (j : ℕ) (hj : j < 5 * 2 + t),
      (∀ d : ℕ, d ∈ ([0, 1, 2, 3, 4, 6] : List ℕ) →
        wordAt 5 m t k (Nat.zero_lt_succ 4) (Nat.lt_of_lt_of_le (by decide) ht) A T
            ((i.1 + d) % (5 * m + t)) =
          wordAt 5 2 t k (Nat.zero_lt_succ 4) (Nat.lt_of_lt_of_le (by decide) ht) A T
            ((j + d) % (5 * 2 + t))) →
      checkSquareAt (5 * m + t) k
        (fun z ↦ wordAt 5 m t k (Nat.zero_lt_succ 4)
          (Nat.lt_of_lt_of_le (by decide) ht) A T z.1) i = true :=
    fun j hj hs ↦ by
      have hjf := (List.all_eq_true.mp hbase) ⟨j, hj⟩ (List.mem_finRange _)
      simp only [checkSquareAt] at hjf ⊢
      have h0 : wordAt 5 m t k (Nat.zero_lt_succ 4) (Nat.lt_of_lt_of_le (by decide) ht) A T i.1 =
          wordAt 5 2 t k (Nat.zero_lt_succ 4) (Nat.lt_of_lt_of_le (by decide) ht) A T j := by
        simpa [Nat.mod_eq_of_lt him_lt, Nat.mod_eq_of_lt hj] using hs 0 (by simp)
      rw [h0, hs 1 (by simp), hs 2 (by simp), hs 3 (by simp), hs 4 (by simp), hs 6 (by simp)]
      exact hjf
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hsmall_sync : ∀ z : ℕ, z < 6 →
        wordAt 5 m t k (Nat.zero_lt_succ 4) (Nat.lt_of_lt_of_le (by decide) ht) A T z =
          wordAt 5 2 t k (Nat.zero_lt_succ 4) (Nat.lt_of_lt_of_le (by decide) ht) A T z :=
      fun z hz ↦ by
        by_cases hzm : z < 5 * m
        · simp only [wordAt, hzm, ↓reduceDIte, show z < 5 * 2 by omega]
        · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
          · simp only [wordAt, Nat.mul_zero, not_lt_zero, ↓reduceDIte, Nat.sub_zero,
              show z < 5 * 2 by omega, Nat.mod_eq_of_lt (by omega : z < t)]
            exact hT ⟨z, hz⟩
          · have hz5 : z = 5 := by omega
            subst hz5; simpa [wordAt] using hT ⟨0, by omega⟩
    have hstep_low : ∀ (s : ℕ) (heq : s + 5 * m = 10) (d : ℕ) (hd : d ≤ 6),
        wordAt 5 m t k (Nat.zero_lt_succ 4) (Nat.lt_of_lt_of_le (by decide) ht) A T
            ((i.1 + d) % (5 * m + t)) =
          wordAt 5 2 t k (Nat.zero_lt_succ 4) (Nat.lt_of_lt_of_le (by decide) ht) A T
            ((i.1 + s + d) % (5 * 2 + t)) := fun s heq d hd ↦ by
      by_cases hwrap : i.1 + d < 5 * m + t
      · rw [Nat.mod_eq_of_lt hwrap, Nat.mod_eq_of_lt (by omega)]
        by_cases him : i.1 + d < 5 * m
        · simp only [wordAt, him, ↓reduceDIte, show i.1 + s + d < 5 * 2 by omega]
          have hs5 : s = 5 := by omega
          subst hs5; refine congrArg A (Fin.ext ?_)
          have heq : (i.1 + d) % 5 = (i.1 + 5 + d) % 5 := by
            rw [show i.1 + 5 + d = (i.1 + d) + 5 by ring, Nat.add_mod_right]
          exact heq
        · simp only [wordAt, him, ↓reduceDIte, show ¬ (i.1 + s + d < 5 * 2) by omega]
          refine congrArg T (Fin.ext ?_)
          have heq : (i.1 + d - 5 * m) % t = (i.1 + s + d - 5 * 2) % t := by
            rw [show i.1 + d - 5 * m = i.1 + s + d - 5 * 2 by omega]
          exact heq
      · rw [add_mod_wrap_eq (by omega) (by omega), add_mod_wrap_eq (by omega) (by omega),
          show i.1 + s + d - (5 * 2 + t) = i.1 + d - (5 * m + t) by omega]
        exact hsmall_sync (i.1 + d - (5 * m + t)) (by omega)
    exact match_at (i.1 + (10 - 5 * m)) (by omega)
      fun d hd ↦ hstep_low (10 - 5 * m) (by omega) d (by simp at hd; omega)
  · by_cases hint : i.1 + 6 < 5 * m
    · have hne_d : ∀ d : ℕ, d ∈ ([1, 2, 3, 4, 6] : List ℕ) →
          (wordAt 5 m t k (Nat.zero_lt_succ 4) (Nat.lt_of_lt_of_le (by decide) ht) A T i.1 !=
            wordAt 5 m t k (Nat.zero_lt_succ 4) (Nat.lt_of_lt_of_le (by decide) ht) A T
              ((i.1 + d) % (5 * m + t))) = true := fun d hd ↦ by
        have hd6 : d ≤ 6 := by simp at hd; omega
        rw [Nat.mod_eq_of_lt (by omega)]
        simp only [wordAt, show i.1 < 5 * m by omega, ↓reduceDIte,
          show i.1 + d < 5 * m by omega, bne_iff_ne, ne_eq]
        intro h; have hv := congrArg Fin.val h; rw [hA, hA] at hv
        dsimp only at hv; rw [Nat.add_mod] at hv; have := Nat.mod_lt i.1 (by omega : 0 < 5)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
      simp only [checkSquareAt, Bool.and_eq_true]
      exact ⟨⟨⟨⟨hne_d 1 (by simp), hne_d 2 (by simp)⟩, hne_d 3 (by simp)⟩,
        hne_d 4 (by simp)⟩, hne_d 6 (by simp)⟩
    · have hmul : 5 * m = 5 * (m - 2) + 5 * 2 := mul_split 5 m 2 hm2
      have him : 5 * (m - 2) ≤ i.1 := by omega
      refine match_at (i.1 - 5 * (m - 2)) (by omega) fun d hd ↦ ?_
      have hd6 : d ≤ 6 := by simp at hd; omega
      by_cases hwrap : i.1 + d < 5 * m + t
      · rw [Nat.mod_eq_of_lt hwrap, Nat.mod_eq_of_lt (by omega)]
        by_cases him' : i.1 + d < 5 * m
        · simp only [wordAt, him', ↓reduceDIte, show i.1 - 5 * (m - 2) + d < 5 * 2 by omega]
          refine congrArg A (Fin.ext ?_)
          have heq : (i.1 + d) % 5 = (i.1 - 5 * (m - 2) + d) % 5 := by
            conv_lhs =>
              rw [show i.1 + d = 5 * (m - 2) + (i.1 - 5 * (m - 2) + d) by omega, Nat.mul_add_mod]
          exact heq
        · simp only [wordAt, him', ↓reduceDIte, show ¬ (i.1 - 5 * (m - 2) + d < 5 * 2) by omega]
          refine congrArg T (Fin.ext ?_)
          have heq : (i.1 + d - 5 * m) % t = (i.1 - 5 * (m - 2) + d - 5 * 2) % t := by
            rw [show i.1 + d - 5 * m = i.1 - 5 * (m - 2) + d - 5 * 2 by omega]
          exact heq
      · rw [add_mod_wrap_eq (by omega) (by omega), add_mod_wrap_eq (by omega) (by omega),
          ← show i.1 + d - (5 * m + t) = i.1 - 5 * (m - 2) + d - (5 * 2 + t) by omega]
        simp only [wordAt, show i.1 + d - (5 * m + t) < 5 * m by omega, ↓reduceDIte,
          show i.1 + d - (5 * m + t) < 5 * 2 by omega]

private lemma dynamicColorable_wordAt_ge {a t r k p : ℕ} (ha : 4 ≤ a) (ht : 0 < t)
    (hr : r = 2 ∨ r = 3) (A : Fin a → Fin k) (T : Fin t → Fin k)
    (hbase3 : checkDyn13 (a * 3 + t) r k
      (fun i ↦ wordAt a 3 t k (by omega) ht A T i.1) = true)
    (m : ℕ) (hm : 3 ≤ m) (hp : p = a * m + t) :
    DynamicColorable (circulantOneThree p) r k := by
  subst hp; have := Nat.mul_le_mul_left a hm
  exact dynamicColorable_circulantOneThree_of_check (by omega) _
    (checkDyn13_wordAt_of_base ha ht hm A T hbase3) hr

private lemma three_dvd_of_periodic_step {p : ℕ} (s : ZMod p → Prop)
    (hex : ∃ i₀ : ZMod p, s i₀)
    (hstep : ∀ i : ZMod p, s i → ¬ s (i - 1) ∧ ¬ s (i - 2) ∧ s (i + 3)) : 3 ∣ p := by
  obtain ⟨i₀, hi₀⟩ := hex
  have hmul : ∀ m : ℕ, s (i₀ + (3 * m : ℕ)) := fun m ↦ by
    induction m with
    | zero => simpa using hi₀
    | succ m ih =>
      simpa [Nat.mul_succ, Nat.cast_add, add_assoc] using (hstep (i₀ + (3 * m : ℕ)) ih).2.2
  have hs_rem : s (i₀ - ((p % 3 : ℕ) : ZMod p)) := by
    have hs' := hmul (p / 3)
    have heq : i₀ + ((3 * (p / 3) : ℕ) : ZMod p) = i₀ - ((p % 3 : ℕ) : ZMod p) := by
      apply eq_sub_of_add_eq
      rw [add_assoc, ← Nat.cast_add, add_comm (3 * (p / 3)) (p % 3), Nat.mod_add_div p 3,
        ZMod.natCast_self, add_zero]
    rwa [heq] at hs'
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hrm | hrm | hrm
  · exact Nat.dvd_of_mod_eq_zero hrm
  · exact absurd (by simpa [hrm] using hs_rem) (hstep i₀ hi₀).1
  · exact absurd (by simpa [hrm] using hs_rem) (hstep i₀ hi₀).2.1

end WordColorings

/-! ### 3. Exact $2$-Dynamic Chromatic Number of $C_p(1, 3)$ -/

section CirculantR2

private def tailR2_1 : Fin 5 → Fin 4 := ![0, 3, 2, 3, 1]
private def tailR2_2 : Fin 2 → Fin 4 := ![0, 1]
private def tailR2_3 : Fin 3 → Fin 4 := ![2, 0, 1]
private def wordR2_9 : Fin 9 → Fin 3 := ![0, 1, 2, 1, 2, 0, 2, 0, 1]

private lemma dynamicColorable_circulantOneThree_two_four {p : ℕ} (hp : 6 ≤ p) :
    DynamicColorable (circulantOneThree p) 2 4 := by
  have go {t : ℕ} (ht : 0 < t) (T : Fin t → Fin 4)
      (h1 : checkDyn13 (4 * 1 + t) 2 4 (fun i ↦ wordAt 4 1 t 4 (by decide) ht wordA2 T i.1) = true)
      (h2 : checkDyn13 (4 * 2 + t) 2 4 (fun i ↦ wordAt 4 2 t 4 (by decide) ht wordA2 T i.1) = true)
      (h3 : checkDyn13 (4 * 3 + t) 2 4 (fun i ↦ wordAt 4 3 t 4 (by decide) ht wordA2 T i.1) = true)
      (m : ℕ) (hm1 : 1 ≤ m) (hpm : p = 4 * m + t) :
      DynamicColorable (circulantOneThree p) 2 4 := by
    subst hpm
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | hm3
    · exact dynamicColorable_circulantOneThree_of_check (by omega) _ h1 (Or.inl rfl)
    · exact dynamicColorable_circulantOneThree_of_check (by omega) _ h2 (Or.inl rfl)
    · exact dynamicColorable_wordAt_ge (by decide) ht (Or.inl rfl) wordA2 T h3 m hm3 rfl
  rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with h0 | h1 | h2 | h3
  · exact dynamicColorable_circulantOneThree_of_dvd (by omega) (by decide)
      (Nat.dvd_of_mod_eq_zero h0) wordA2 (by decide) (Or.inl rfl)
  · exact go (by decide) tailR2_1 (by decide) (by decide) (by decide) ((p - 5) / 4)
      (by omega) (by omega)
  · exact go (by decide) tailR2_2 (by decide) (by decide) (by decide) (p / 4)
      (by omega) (by omega)
  · exact go (by decide) tailR2_3 (by decide) (by decide) (by decide) (p / 4)
      (by omega) (by omega)

private lemma not_dynamicColorable_circulantOneThree_two_three_six :
    ¬ DynamicColorable (circulantOneThree 6) 2 3 := by
  rintro ⟨c, hc⟩
  have hc' := isDynamicColoring_iff_finset.mp hc
  have hnf0 : (circulantOneThree 6).neighborFinset 0 = {1, 3, 5} := by
    rw [neighborFinset_circulantOneThree (by decide) 0]; decide
  have hnf1 : (circulantOneThree 6).neighborFinset 1 = {0, 2, 4} := by
    rw [neighborFinset_circulantOneThree (by decide) 1]; decide
  have hdeg0 : (circulantOneThree 6).degree 0 = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf0]; decide
  have hdeg1 : (circulantOneThree 6).degree 1 = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf1]; decide
  have hcard0 : 2 ≤ (({1, 3, 5} : Finset (ZMod 6)).image c).card := by
    have h := hc'.2 0; rw [hnf0, hdeg0] at h; simpa using h
  have hcard1 : 2 ≤ (({0, 2, 4} : Finset (ZMod 6)).image c).card := by
    have h := hc'.2 1; rw [hnf1, hdeg1] at h; simpa using h
  have hall : ∀ x ∈ ({1, 3, 5} : Finset (ZMod 6)),
      ∀ y ∈ ({0, 2, 4} : Finset (ZMod 6)),
      x ≠ y ∧ ((x - y = 1 ∨ x - y = 3) ∨ (y - x = 1 ∨ y - x = 3)) := by decide
  have hdisj : Disjoint (({1, 3, 5} : Finset (ZMod 6)).image c)
      (({0, 2, 4} : Finset (ZMod 6)).image c) := by
    rw [Finset.disjoint_left]; rintro col hcol1 hcol2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hcol1
    obtain ⟨b, hb, hcab⟩ := Finset.mem_image.mp hcol2
    exact hc.adj_ne ((circulantOneThree_adj 6 a b).mpr (hall a ha b hb)) hcab.symm
  have hle3 : ((({1, 3, 5} : Finset (ZMod 6)).image c) ∪
      (({0, 2, 4} : Finset (ZMod 6)).image c)).card ≤ 3 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
  rw [Finset.card_union_of_disjoint hdisj] at hle3; omega

private lemma nine_dvd_of_dynamicColorable_circulantOneThree_two_three {p : ℕ} (hp : 7 ≤ p)
    (hc : DynamicColorable (circulantOneThree p) 2 3) : 9 ∣ p := by
  obtain ⟨c, hc⟩ := hc
  have hc' := isDynamicColoring_iff_finset.mp hc
  have hreg := isRegularOfDegree_four_circulantOneThree hp
  have hadj1 : ∀ x : ZMod p, c x ≠ c (x + 1) :=
    fun x ↦ hc.adj_ne (adj_circulantOneThree_add_one (by omega) x)
  have hadj3 : ∀ x : ZMod p, c x ≠ c (x + 3) :=
    fun x ↦ hc.adj_ne (adj_circulantOneThree_add_three (by omega) x)
  let s : ZMod p → Prop := fun i ↦ c (i - 1) ≠ c (i + 1)
  have hno_consec : ∀ i : ZMod p, ¬ (s i ∧ s (i + 1)) := by
    rintro i ⟨hsi, hsi1⟩
    have e1 : c (i - 1) ≠ c i := by simpa [sub_add_cancel] using hadj1 (i - 1)
    have e2 := hadj1 i
    have e3 : c (i + 1) ≠ c (i + 2) := by
      simpa [add_assoc, one_add_one_eq_two] using hadj1 (i + 1)
    have e4 : c (i - 1) ≠ c (i + 2) := by
      simpa [show i - 1 + 3 = i + 2 by ring] using hadj3 (i - 1)
    have hsi' : c (i - 1) ≠ c (i + 1) := hsi
    have hsi1' : c i ≠ c (i + 2) := by
      simpa [s, add_sub_cancel_right, show i + 1 + 1 = i + 2 by ring] using hsi1
    simp only [ne_eq, Fin.ext_iff] at e1 e2 e3 e4 hsi' hsi1'; omega
  have hdisj : ∀ i : ZMod p, s (i - 2) ∨ s i ∨ s (i + 2) := fun i ↦ by
    by_contra hnone; push Not at hnone; rcases hnone with ⟨hm2, h0, hp2⟩
    have hm31 : c (i - 3) = c (i - 1) := by
      simpa [s, show i - 2 - 1 = i - 3 by ring, show i - 2 + 1 = i - 1 by ring] using hm2
    have h0' : c (i - 1) = c (i + 1) := not_ne_iff.mp h0
    have hp13 : c (i + 1) = c (i + 3) := by
      simpa [s, show i + 2 - 1 = i + 1 by ring, show i + 2 + 1 = i + 3 by ring] using hp2
    have hdyn := hc'.2 i
    rw [hreg i, neighborFinset_circulantOneThree (by omega) i] at hdyn
    have him : ({i - 3, i - 1, i + 1, i + 3} : Finset (ZMod p)).image c = {c (i + 1)} := by
      simp [Finset.image_insert, Finset.image_singleton, hm31, h0', ← hp13]
    rw [him, Finset.card_singleton] at hdyn; omega
  have hs_step : ∀ i : ZMod p, s i →
      ¬ s (i - 1) ∧ ¬ s (i + 1) ∧ s (i + 3) ∧ s (i - 3) ∧
        ¬ s (i + 2) ∧ ¬ s (i - 2) ∧ ¬ s (i + 4) := fun i hsi ↦ by
    have hnm1 : ¬ s (i - 1) := fun h ↦ hno_consec (i - 1) ⟨h, by simpa using hsi⟩
    have hnp1 : ¬ s (i + 1) := fun h ↦ hno_consec i ⟨hsi, h⟩
    have hp3 : s (i + 3) := by
      rcases hdisj (i + 1) with h | h | h
      exacts [absurd (by rwa [show i + 1 - 2 = i - 1 by ring] at h) hnm1, absurd h hnp1,
        by rwa [show i + 1 + 2 = i + 3 by ring] at h]
    have hm3 : s (i - 3) := by
      rcases hdisj (i - 1) with h | h | h
      exacts [by rwa [show i - 1 - 2 = i - 3 by ring] at h, absurd h hnm1,
        absurd (by rwa [show i - 1 + 2 = i + 1 by ring] at h) hnp1]
    refine ⟨hnm1, hnp1, hp3, hm3,
      fun h ↦ hno_consec (i + 2) ⟨h, by rwa [show i + 2 + 1 = i + 3 by ring]⟩,
      fun h ↦ hno_consec (i - 3) ⟨hm3, by rwa [show i - 3 + 1 = i - 2 by ring]⟩,
      fun h ↦ hno_consec (i + 3) ⟨hp3, by rwa [show i + 3 + 1 = i + 4 by ring]⟩⟩
  have hnine : ∀ i : ZMod p, s i →
      c (i - 4) = c (i + 5) ∧ c (i - 4) ≠ c (i - 1) ∧ c (i - 4) ≠ c (i + 2) := fun i hsi ↦ by
    obtain ⟨hnm1, hnp1, hp3, hm3, hnp2, hnm2, hnp4⟩ := hs_step i hsi
    have eq_m2 : c (i - 3) = c (i - 1) := not_ne_iff.mp (by
      simpa [s, show i - 2 - 1 = i - 3 by ring, show i - 2 + 1 = i - 1 by ring] using hnm2)
    have eq_m1 : c (i - 2) = c i := not_ne_iff.mp (by
      simpa [s, show i - 1 - 1 = i - 2 by ring, sub_add_cancel] using hnm1)
    have eq_p1 : c i = c (i + 2) := not_ne_iff.mp (by
      simpa [s, add_sub_cancel_right, show i + 1 + 1 = i + 2 by ring] using hnp1)
    have eq_p2 : c (i + 1) = c (i + 3) := not_ne_iff.mp (by
      simpa [s, show i + 2 - 1 = i + 1 by ring, show i + 2 + 1 = i + 3 by ring] using hnp2)
    have eq_p4 : c (i + 3) = c (i + 5) := not_ne_iff.mp (by
      simpa [s, show i + 4 - 1 = i + 3 by ring, show i + 4 + 1 = i + 5 by ring] using hnp4)
    have hm43 : c (i - 4) ≠ c (i - 3) := by
      simpa [show i - 4 + 1 = i - 3 by ring] using hadj1 (i - 4)
    have hm42 : c (i - 4) ≠ c (i - 2) := by
      simpa [s, show i - 3 - 1 = i - 4 by ring, show i - 3 + 1 = i - 2 by ring] using hm3
    have hm10 : c (i - 1) ≠ c i := by simpa [sub_add_cancel] using hadj1 (i - 1)
    have h01 := hadj1 i
    rw [eq_m2] at hm43; rw [eq_m1] at hm42
    have hm4_p1 : c (i - 4) = c (i + 1) := by
      have hsi' : c (i - 1) ≠ c (i + 1) := hsi
      simp only [ne_eq, Fin.ext_iff] at hm43 hm42 hm10 h01 hsi'; exact Fin.ext (by omega)
    exact ⟨by rw [hm4_p1, eq_p2, eq_p4], by rw [hm4_p1]; exact hsi.symm,
      by rw [hm4_p1, ← eq_p1]; exact h01.symm⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ZMod p, s i₀ := by
    rcases hdisj 0 with h | h | h; exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]
  have hs_mul3 : ∀ m : ℕ, s (i₀ + (3 * m : ℕ)) := fun m ↦ by
    induction m with
    | zero => simpa using hi₀
    | succ m ih => simpa [Nat.mul_succ, Nat.cast_add, add_assoc] using (hs_step _ ih).2.2.1
  have hdvd3 : 3 ∣ p := three_dvd_of_periodic_step s ⟨i₀, hi₀⟩
    fun i h ↦ ⟨(hs_step i h).1, (hs_step i h).2.2.2.2.2.1, (hs_step i h).2.2.1⟩
  have hc_mul9 : ∀ m : ℕ, c (i₀ - 4 + (9 * m : ℕ)) = c (i₀ - 4) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hper := (hnine (i₀ + (9 * m : ℕ)) (by
        simpa [Nat.mul_assoc, show 3 * (3 * m) = 9 * m by ring] using hs_mul3 (3 * m))).1
      rw [show i₀ + (9 * m : ℕ) - 4 = i₀ - 4 + (9 * m : ℕ) by ring,
        show i₀ + (9 * m : ℕ) + 5 = i₀ - 4 + (9 * (m + 1) : ℕ) by push_cast; ring] at hper
      rw [← hper, ih]
  obtain ⟨k3, hk3⟩ := hdvd3
  have hshift9 : ∀ r : ℕ, 0 < r → r < 9 → p % 9 = r →
      c (i₀ - 4) = c (i₀ - 4 + ((9 - r : ℕ) : ZMod p)) := fun r hr0 hr9 hrm ↦ by
    have hper := hc_mul9 (p / 9 + 1)
    rw [show i₀ - 4 + (9 * (p / 9 + 1) : ℕ) =
        i₀ - 4 + ((9 - r : ℕ) : ZMod p) + ((9 * (p / 9) + r : ℕ) : ZMod p) by
      rw [Nat.cast_sub hr9.le]; push_cast; ring,
      show ((9 * (p / 9) + r : ℕ) : ZMod p) = 0 by
        rw [show 9 * (p / 9) + r = p by omega, ZMod.natCast_self], add_zero] at hper
    exact hper.symm
  rcases (by omega : p % 9 = 0 ∨ p % 9 = 3 ∨ p % 9 = 6) with h0 | h3 | h6
  exacts [Nat.dvd_of_mod_eq_zero h0,
    absurd (by have h := hshift9 3 (by omega) (by omega) h3; rwa [show (9 - 3 : ℕ) = 6 by rfl,
      Nat.cast_ofNat, show i₀ - 4 + (6 : ZMod p) = i₀ + 2 by ring] at h) (hnine i₀ hi₀).2.2,
    absurd (by have h := hshift9 6 (by omega) (by omega) h6; rwa [show (9 - 6 : ℕ) = 3 by rfl,
      Nat.cast_ofNat, show i₀ - 4 + (3 : ZMod p) = i₀ - 1 by ring] at h) (hnine i₀ hi₀).2.1]

/-- Exact `2`-dynamic chromatic number of $C_p(1, 3)$ for $p \ge 6$:
$\chi_2^d(C_p(1, 3)) = 3$ if $9 \mid p$, and $4$ otherwise. -/
theorem dynamicChromaticNumber_circulantOneThree_two {p : ℕ} (hp : 6 ≤ p) :
    dynamicChromaticNumber (circulantOneThree p) 2 = if 9 ∣ p then 3 else 4 := by
  have : NeZero p := ⟨by omega⟩
  split_ifs with h9
  · rw [dynamicChromaticNumber_eq_iff]
    refine ⟨dynamicColorable_circulantOneThree_of_dvd (by omega) (by decide) h9
      wordR2_9 (by decide) (Or.inl rfl), ?_⟩
    rw [← le_dynamicChromaticNumber_iff_not_dynamicColorable]
    have h9p : 7 ≤ p := by have := Nat.le_of_dvd (by omega) h9; omega
    have := min_r_degree_add_one_le_dynamicChromaticNumber (circulantOneThree p) 2 0
    rwa [(isRegularOfDegree_four_circulantOneThree h9p) 0] at this
  · rw [dynamicChromaticNumber_eq_iff]
    refine ⟨dynamicColorable_circulantOneThree_two_four hp, ?_⟩
    intro h3
    by_cases hp6 : p = 6
    · subst hp6; exact not_dynamicColorable_circulantOneThree_two_three_six h3
    · exact h9 (nine_dvd_of_dynamicColorable_circulantOneThree_two_three (by omega) h3)

end CirculantR2

/-! ### 4. Exact $3$-Dynamic Chromatic Number of $C_p(1, 3)$ -/

section CirculantR3

private def wordR3_12 : Fin 12 → Fin 4 := ![0, 1, 0, 2, 3, 2, 1, 0, 1, 3, 2, 3]
private def tailR3_1 : Fin 6 → Fin 5 := ![1, 0, 2, 4, 3, 1]
private def tailR3_2 : Fin 2 → Fin 5 := ![0, 1]
private def tailR3_3 : Fin 8 → Fin 5 := ![0, 1, 3, 1, 4, 2, 0, 3]
private def tailR3_4 : Fin 4 → Fin 5 := ![1, 2, 0, 3]

private lemma dynamicColorable_circulantOneThree_three_five {p : ℕ} (hp : 12 ≤ p) :
    DynamicColorable (circulantOneThree p) 3 5 := by
  have go {t : ℕ} (ht : 0 < t) (T : Fin t → Fin 5)
      (h2 : checkDyn13 (5 * 2 + t) 3 5 (fun i ↦ wordAt 5 2 t 5 (by decide) ht wordA3 T i.1) = true)
      (h3 : checkDyn13 (5 * 3 + t) 3 5 (fun i ↦ wordAt 5 3 t 5 (by decide) ht wordA3 T i.1) = true)
      (m : ℕ) (hm2 : 2 ≤ m) (hpm : p = 5 * m + t) :
      DynamicColorable (circulantOneThree p) 3 5 := by
    subst hpm
    rcases (by omega : m = 2 ∨ 3 ≤ m) with rfl | hm3
    · exact dynamicColorable_circulantOneThree_of_check (by omega) _ h2 (Or.inr rfl)
    · exact dynamicColorable_wordAt_ge (by decide) ht (Or.inr rfl) wordA3 T h3 m hm3 rfl
  rcases (by omega : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) with
    h0 | h1 | h2 | h3 | h4
  · exact dynamicColorable_circulantOneThree_of_dvd (by omega) (by decide)
      (Nat.dvd_of_mod_eq_zero h0) wordA3 (by decide) (Or.inr rfl)
  · exact go (by decide) tailR3_1 (by decide) (by decide) ((p - 6) / 5) (by omega) (by omega)
  · exact go (by decide) tailR3_2 (by decide) (by decide) (p / 5) (by omega) (by omega)
  · by_cases hp13 : p = 13
    · subst hp13; exact dynamicColorable_circulantOneThree_of_check (by omega)
        (fun i ↦ wordAt 5 1 8 5 (by decide) (by decide) wordA3 tailR3_3 i.1)
        (by decide) (Or.inr rfl)
    · exact go (by decide) tailR3_3 (by decide) (by decide) ((p - 8) / 5) (by omega) (by omega)
  · exact go (by decide) tailR3_4 (by decide) (by decide) (p / 5) (by omega) (by omega)

private lemma card_three_ne_of_eq {α : Type*} {S : Finset α} {x y : α}
    (hcard : S.card = 3) (hsub : ∀ z ∈ S, z = x ∨ z = y) : False := by
  classical
  have : S ⊆ {x, y} := fun z hz ↦ by simpa using hsub z hz
  have := (Finset.card_le_card this).trans Finset.card_le_two
  omega

private lemma card_triple_ne {α : Type*} [DecidableEq α] {x y z : α}
    (h : ({x, y, z} : Finset α).card = 3) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have helper : ∀ {u v w : α}, ({u, v, w} : Finset α).card = 3 → u ≠ v := fun hcard heq ↦
    card_three_ne_of_eq hcard fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, heq] at ht; tauto
  have h1 : ({x, z, y} : Finset α) = {x, y, z} := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have h2 : ({y, z, x} : Finset α) = {x, y, z} := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact ⟨helper h, helper (h1 ▸ h), helper (h2 ▸ h)⟩

private lemma twelve_dvd_of_dynamicColorable_circulantOneThree_three_four {p : ℕ} (hp : 12 ≤ p)
    (hc : DynamicColorable (circulantOneThree p) 3 4) : 12 ∣ p := by
  obtain ⟨c, hc⟩ := hc
  have hc' := isDynamicColoring_iff_finset.mp hc
  have hreg := isRegularOfDegree_four_circulantOneThree (by omega : 7 ≤ p)
  have hadj1 : ∀ x : ZMod p, c x ≠ c (x + 1) :=
    fun x ↦ hc.adj_ne (adj_circulantOneThree_add_one (by omega) x)
  have hadj3 : ∀ x : ZMod p, c x ≠ c (x + 3) :=
    fun x ↦ hc.adj_ne (adj_circulantOneThree_add_three (by omega) x)
  have hdyn_eq : ∀ j : ZMod p,
      ({c (j - 3), c (j - 1), c (j + 1), c (j + 3)} : Finset (Fin 4)) =
        Finset.univ.erase (c j) := fun j ↦ by
    apply Finset.eq_of_subset_of_card_le
    · intro col hcol; rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcol
      rcases hcol with rfl | rfl | rfl | rfl
      exacts [(hc.adj_ne (adj_circulantOneThree_sub_three (by omega) j)).symm,
        (hc.adj_ne (adj_circulantOneThree_sub_one (by omega) j)).symm,
        (hc.adj_ne (adj_circulantOneThree_add_one (by omega) j)).symm,
        (hc.adj_ne (adj_circulantOneThree_add_three (by omega) j)).symm]
    · have hcard := hc'.2 j
      rw [hreg j, neighborFinset_circulantOneThree (by omega) j] at hcard
      simp only [Finset.image_insert, Finset.image_singleton,
        min_eq_left (by omega : 3 ≤ 4)] at hcard
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; exact hcard
  have hcard3 : ∀ j : ZMod p,
      ({c (j - 3), c (j - 1), c (j + 1), c (j + 3)} : Finset (Fin 4)).card = 3 := fun j ↦ by
    rw [hdyn_eq j, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have htriple_erase : ∀ {a b d e : Fin 4},
      ({a, b, d} : Finset (Fin 4)) = Finset.univ.erase e →
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ a ≠ e ∧ b ≠ e ∧ d ≠ e := fun {a b d e} heq ↦ by
    obtain ⟨hab, had, hbd⟩ := card_triple_ne (by
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
    have hne : ∀ x ∈ ({a, b, d} : Finset (Fin 4)), x ≠ e := fun x hx ↦
      (Finset.mem_erase.mp (heq ▸ hx)).1
    exact ⟨hab, had, hbd, hne a (by simp), hne b (by simp), hne d (by simp)⟩
  have hcover : ∀ j : ZMod p, ∀ col : Fin 4, col ≠ c j →
      col = c (j - 3) ∨ col = c (j - 1) ∨ col = c (j + 1) ∨ col = c (j + 3) := fun j col hcol ↦ by
    have hmem : col ∈ Finset.univ.erase (c j) := Finset.mem_erase.mpr ⟨hcol, Finset.mem_univ _⟩
    rw [← hdyn_eq j] at hmem; simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hp2_of : ∀ i : ZMod p, c (i + 2) ≠ c (i - 3) → c (i + 2) = c i := fun i hne' ↦ by
    by_contra hne
    rcases hcover i (c (i + 2)) hne with h | h | h | h
    exacts [hne' h, hadj3 (i - 1) (by simpa [show i - 1 + 3 = i + 2 by ring] using h.symm),
      hadj1 (i + 1) (by simpa [add_assoc, one_add_one_eq_two] using h.symm),
      hadj1 (i + 2) (by simpa [show i + 2 + 1 = i + 3 by ring] using h)]
  have hm2_of : ∀ i : ZMod p, c (i - 2) ≠ c (i + 3) → c (i - 2) = c i := fun i hne' ↦ by
    by_contra hne
    rcases hcover i (c (i - 2)) hne with h | h | h | h
    exacts [hadj1 (i - 3) (by simpa [show i - 3 + 1 = i - 2 by ring] using h.symm),
      hadj1 (i - 2) (by simpa [show i - 2 + 1 = i - 1 by ring] using h),
      hadj3 (i - 2) (by simpa [show i - 2 + 3 = i + 1 by ring] using h), hne' h]
  have hno_m3_p1 : ∀ i : ZMod p, c (i - 3) ≠ c (i + 1) := fun i heq ↦ by
    have hm31 : c (i - 3) ≠ c (i - 1) := fun h ↦
      card_three_ne_of_eq (hcard3 i) fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inl h.symm, Or.inl heq.symm, Or.inr rfl]
    have hp2i : c (i + 2) = c i := hp2_of i fun h ↦ by
      rw [heq] at h; exact hadj1 (i + 1) (by simpa [add_assoc, one_add_one_eq_two] using h.symm)
    rcases hcover (i - 1) (c (i - 3)) hm31 with h | h | h | h
    · exact hadj1 (i - 4) (by simpa [show i - 1 - 3 = i - 4 by ring,
        show i - 4 + 1 = i - 3 by ring] using h.symm)
    · exact hadj1 (i - 3) (by simpa [show i - 1 - 1 = i - 2 by ring,
        show i - 3 + 1 = i - 2 by ring] using h)
    · exact hadj3 (i - 3) (by simpa [sub_add_cancel, show i - 3 + 3 = i by ring] using h)
    · rw [show i - 1 + 3 = i + 2 by ring, hp2i] at h
      exact hadj3 (i - 3) (by simpa [show i - 3 + 3 = i by ring] using h)
  have hno_m1_p3 : ∀ i : ZMod p, c (i - 1) ≠ c (i + 3) := fun i heq ↦ by
    have hm1p1 : c (i - 1) ≠ c (i + 1) := fun h ↦
      card_three_ne_of_eq (hcard3 i) fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl, Or.inr h.symm, Or.inr heq.symm]
    have hm2i : c (i - 2) = c i := hm2_of i fun h ↦ by
      rw [← heq] at h; exact hadj1 (i - 2) (by simpa [show i - 2 + 1 = i - 1 by ring] using h)
    rcases hcover (i + 1) (c (i + 3)) (by rwa [← heq] : c (i + 3) ≠ c (i + 1)) with h | h | h | h
    · rw [show i + 1 - 3 = i - 2 by ring, hm2i] at h; exact hadj3 i (by simpa using h.symm)
    · exact hadj3 i (by simpa [add_sub_cancel_right] using h.symm)
    · exact hadj1 (i + 2) (by simpa [show i + 1 + 1 = i + 2 by ring,
        show i + 2 + 1 = i + 3 by ring] using h.symm)
    · exact hadj1 (i + 3) (by simpa [show i + 1 + 3 = i + 4 by ring,
        show i + 3 + 1 = i + 4 by ring] using h)
  have hno_m3_p3 : ∀ i : ZMod p, c (i - 3) ≠ c (i + 3) := fun i heq ↦ by
    have hm2i : c (i - 2) = c i := hm2_of i fun h ↦ by
      rw [← heq] at h; exact hadj1 (i - 3) (by simpa [show i - 3 + 1 = i - 2 by ring] using h.symm)
    have hp2i : c (i + 2) = c i := hp2_of i fun h ↦ by
      rw [heq] at h; exact hadj1 (i + 2) (by simpa [show i + 2 + 1 = i + 3 by ring] using h)
    exact card_three_ne_of_eq (hcard3 (i - 1)) fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [show i - 1 - 1 = i - 2 by ring, show i - 1 + 1 = i by ring,
        show i - 1 + 3 = i + 2 by ring, hm2i, hp2i] at hz; tauto
  let t : ZMod p → Prop := fun i ↦ c (i - 1) = c (i + 1)
  have ht_disj : ∀ i : ZMod p, t (i - 2) ∨ t i ∨ t (i + 2) := fun i ↦ by
    by_contra hnone; push Not at hnone; rcases hnone with ⟨hm2, h0, hp2⟩
    have hm31 : c (i - 3) ≠ c (i - 1) := by
      simpa [t, show i - 2 - 1 = i - 3 by ring, show i - 2 + 1 = i - 1 by ring] using hm2
    have h0' : c (i - 1) ≠ c (i + 1) := h0
    have hp13 : c (i + 1) ≠ c (i + 3) := by
      simpa [t, show i + 2 - 1 = i + 1 by ring, show i + 2 + 1 = i + 3 by ring] using hp2
    have h4 : ({c (i - 3), c (i - 1), c (i + 1), c (i + 3)} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hm31, hno_m3_p1 i, hno_m3_p3 i]),
        Finset.card_insert_of_notMem (by simp [h0', hno_m1_p3 i]), Finset.card_pair hp13]
    have := hcard3 i; omega
  have ht_excl_0_p2 : ∀ i : ZMod p, ¬ (t i ∧ t (i + 2)) := by
    rintro i ⟨h0, hp2⟩; exact hno_m1_p3 i (h0.trans (by
      simpa [t, show i + 2 - 1 = i + 1 by ring, show i + 2 + 1 = i + 3 by ring] using hp2))
  have ht_excl_m2_0 : ∀ i : ZMod p, ¬ (t (i - 2) ∧ t i) := by
    rintro i ⟨hm2, h0⟩; exact hno_m3_p1 i ((by
      simpa [t, show i - 2 - 1 = i - 3 by ring, show i - 2 + 1 = i - 1 by ring] using hm2 :
        c (i - 3) = c (i - 1)).trans h0)
  have hno_consec : ∀ i : ZMod p, ¬ (t i ∧ t (i + 1)) := by
    rintro i ⟨hti, hti1⟩
    have h1 : c (i - 1) = c (i + 1) := hti
    have h2 : c i = c (i + 2) := by
      simpa [t, add_sub_cancel_right, show i + 1 + 1 = i + 2 by ring] using hti1
    have hm3_p4 : c (i - 3) = c (i + 4) := by
      rcases hcover (i + 1) (c (i - 3)) (hno_m3_p1 i) with h | h | h | h
      · rw [show i + 1 - 3 = i - 2 by ring] at h
        exact absurd h (by simpa [show i - 3 + 1 = i - 2 by ring] using hadj1 (i - 3))
      · rw [add_sub_cancel_right] at h
        exact absurd h (by simpa [sub_add_cancel] using hadj3 (i - 3))
      · rw [show i + 1 + 1 = i + 2 by ring, ← h2] at h
        exact absurd h (by simpa [sub_add_cancel] using hadj3 (i - 3))
      · rwa [show i + 1 + 3 = i + 4 by ring] at h
    obtain ⟨_, hm1_p5, hp3_p5, _, _, hp5_p2⟩ := htriple_erase (show
        ({c (i - 1), c (i + 3), c (i + 5)} : Finset (Fin 4)) = Finset.univ.erase (c (i + 2)) by
      rw [← hdyn_eq (i + 2), show i + 2 - 3 = i - 1 by ring, show i + 2 - 1 = i + 1 by ring,
        show i + 2 + 1 = i + 3 by ring, show i + 2 + 3 = i + 5 by ring, ← h1]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    have hp5_m3 : c (i + 5) = c (i - 3) := by
      rcases hcover i (c (i + 5)) (by rw [h2]; exact hp5_p2) with h | h | h | h
      exacts [h, absurd h hm1_p5.symm, absurd (h.trans h1.symm) hm1_p5.symm, absurd h hp3_p5.symm]
    have h45 : c (i + 4) = c (i + 5) := hm3_p4.symm.trans hp5_m3.symm
    exact hadj1 (i + 4) (by simpa [show i + 4 + 1 = i + 5 by ring] using h45)
  have ht_step : ∀ i : ZMod p, t i →
      ¬ t (i - 1) ∧ ¬ t (i + 1) ∧ t (i + 3) ∧ t (i - 3) ∧ ¬ t (i + 2) ∧ ¬ t (i - 2) :=
    fun i hti ↦ by
      have hnm1 : ¬ t (i - 1) := fun h ↦ hno_consec (i - 1) ⟨h, by simpa using hti⟩
      have hnp1 : ¬ t (i + 1) := fun h ↦ hno_consec i ⟨hti, h⟩
      have hp3 : t (i + 3) := by
        rcases ht_disj (i + 1) with h | h | h
        · exact absurd (by rwa [show i + 1 - 2 = i - 1 by ring] at h) hnm1
        · exact absurd h hnp1
        · rwa [show i + 1 + 2 = i + 3 by ring] at h
      have hm3 : t (i - 3) := by
        rcases ht_disj (i - 1) with h | h | h
        · rwa [show i - 1 - 2 = i - 3 by ring] at h
        · exact absurd h hnm1
        · exact absurd (by rwa [show i - 1 + 2 = i + 1 by ring] at h) hnp1
      exact ⟨hnm1, hnp1, hp3, hm3, fun h ↦ ht_excl_0_p2 i ⟨hti, h⟩,
        fun h ↦ ht_excl_m2_0 i ⟨h, hti⟩⟩
  have htwelve : ∀ i : ZMod p, t i →
      c (i - 6) = c (i + 6) ∧ c (i - 6) ≠ c (i - 3) ∧
        c (i - 6) ≠ c i ∧ c (i - 6) ≠ c (i + 3) := fun i hti ↦ by
    obtain ⟨hnm1, hnp1, hp3, hm3, _, _⟩ := ht_step i hti
    have h1 : c (i - 1) = c (i + 1) := hti
    obtain ⟨hm3_m1, _, hm1_p3, _, hm1_0, _⟩ := htriple_erase (show
        ({c (i - 3), c (i - 1), c (i + 3)} : Finset (Fin 4)) = Finset.univ.erase (c i) by
      rw [← hdyn_eq i]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, h1]; tauto)
    have hp2_eq : c (i + 2) = c (i - 3) := not_ne_iff.mp fun h ↦ hnp1 (by
      simpa [t, add_sub_cancel_right, show i + 1 + 1 = i + 2 by ring] using (hp2_of i h).symm)
    have hm2_eq : c (i - 2) = c (i + 3) := not_ne_iff.mp fun h ↦
      hnm1 (by simpa [t, show i - 1 - 1 = i - 2 by ring, sub_add_cancel] using hm2_of i h)
    have hp4_eq : c (i + 4) = c (i - 3) := by
      rw [← show c (i + 2) = c (i + 4) by
        simpa [t, show i + 3 - 1 = i + 2 by ring, show i + 3 + 1 = i + 4 by ring] using hp3,
        hp2_eq]
    have hm4_eq : c (i - 4) = c (i + 3) := by
      rw [show c (i - 4) = c (i - 2) by
        simpa [t, show i - 3 - 1 = i - 4 by ring, show i - 3 + 1 = i - 2 by ring] using hm3,
        hm2_eq]
    obtain ⟨_, hp6_i, hp6_m3, _, _, hp6_p3⟩ := htriple_erase (show
        ({c i, c (i - 3), c (i + 6)} : Finset (Fin 4)) = Finset.univ.erase (c (i + 3)) by
      rw [← hdyn_eq (i + 3), show i + 3 - 3 = i by ring, show i + 3 - 1 = i + 2 by ring,
        show i + 3 + 1 = i + 4 by ring, show i + 3 + 3 = i + 6 by ring, hp2_eq, hp4_eq]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    obtain ⟨hm6_p3, hm6_i, _, hm6_m3, _, _⟩ := htriple_erase (show
        ({c (i - 6), c (i + 3), c i} : Finset (Fin 4)) = Finset.univ.erase (c (i - 3)) by
      rw [← hdyn_eq (i - 3), show i - 3 - 3 = i - 6 by ring, show i - 3 - 1 = i - 4 by ring,
        show i - 3 + 1 = i - 2 by ring, show i - 3 + 3 = i by ring, hm4_eq, hm2_eq]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    have hp6_eq : c (i + 6) = c (i - 1) := by
      rcases hcover i (c (i + 6)) hp6_i.symm with h | h | h | h
      exacts [absurd h hp6_m3.symm, h, h.trans h1.symm, absurd h hp6_p3]
    have hm6_eq : c (i - 6) = c (i - 1) := by
      rcases hcover i (c (i - 6)) hm6_i with h | h | h | h
      exacts [absurd h hm6_m3, h, h.trans h1.symm, absurd h hm6_p3]
    rw [hm6_eq, hp6_eq]; exact ⟨rfl, hm3_m1.symm, hm1_0, hm1_p3⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ZMod p, t i₀ := by
    rcases ht_disj 0 with h | h | h; exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]
  have ht_mul3 : ∀ m : ℕ, t (i₀ + (3 * m : ℕ)) := fun m ↦ by
    induction m with
    | zero => simpa using hi₀
    | succ m ih => simpa [Nat.mul_succ, Nat.cast_add, add_assoc] using (ht_step _ ih).2.2.1
  have hdvd3 : 3 ∣ p := three_dvd_of_periodic_step t ⟨i₀, hi₀⟩
    fun i h ↦ ⟨(ht_step i h).1, (ht_step i h).2.2.2.2.2, (ht_step i h).2.2.1⟩
  have hc_mul12 : ∀ m : ℕ, c (i₀ - 6 + (12 * m : ℕ)) = c (i₀ - 6) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hti : t (i₀ + (12 * m : ℕ)) := by
        simpa [Nat.mul_assoc, show 3 * (4 * m) = 12 * m by ring] using ht_mul3 (4 * m)
      have hper := (htwelve (i₀ + (12 * m : ℕ)) hti).1
      rw [show i₀ + (12 * m : ℕ) - 6 = i₀ - 6 + (12 * m : ℕ) by ring,
        show i₀ + (12 * m : ℕ) + 6 = i₀ - 6 + (12 * (m + 1) : ℕ) by push_cast; ring] at hper
      rw [← hper, ih]
  obtain ⟨k3, hk3⟩ := hdvd3
  have hshift12 : ∀ r : ℕ, 0 < r → r < 12 → p % 12 = r →
      c (i₀ - 6) = c (i₀ - 6 + ((12 - r : ℕ) : ZMod p)) := fun r hr0 hr12 hrm ↦ by
    have hper := hc_mul12 (p / 12 + 1)
    rw [show i₀ - 6 + (12 * (p / 12 + 1) : ℕ) =
        i₀ - 6 + ((12 - r : ℕ) : ZMod p) + ((12 * (p / 12) + r : ℕ) : ZMod p) by
      rw [Nat.cast_sub hr12.le]; push_cast; ring,
      show ((12 * (p / 12) + r : ℕ) : ZMod p) = 0 by
        rw [show 12 * (p / 12) + r = p by omega, ZMod.natCast_self], add_zero] at hper
    exact hper.symm
  rcases (by omega : p % 12 = 0 ∨ p % 12 = 3 ∨ p % 12 = 6 ∨ p % 12 = 9) with h0 | h3 | h6 | h9
  · exact Nat.dvd_of_mod_eq_zero h0
  · have hper := hshift12 3 (by omega) (by omega) h3
    rw [show (12 - 3 : ℕ) = 9 by rfl, Nat.cast_ofNat,
      show i₀ - 6 + (9 : ZMod p) = i₀ + 3 by ring] at hper; exact absurd hper (htwelve i₀ hi₀).2.2.2
  · have hper := hshift12 6 (by omega) (by omega) h6
    rw [show (12 - 6 : ℕ) = 6 by rfl, Nat.cast_ofNat,
      show i₀ - 6 + (6 : ZMod p) = i₀ by ring] at hper; exact absurd hper (htwelve i₀ hi₀).2.2.1
  · have hper := hshift12 9 (by omega) (by omega) h9
    rw [show (12 - 9 : ℕ) = 3 by rfl, Nat.cast_ofNat,
      show i₀ - 6 + (3 : ZMod p) = i₀ - 3 by ring] at hper; exact absurd hper (htwelve i₀ hi₀).2.1

/-- Exact `3`-dynamic chromatic number of $C_p(1, 3)$ for $p \ge 12$:
$\chi_3^d(C_p(1, 3)) = 4$ if $12 \mid p$, and $5$ otherwise. -/
theorem dynamicChromaticNumber_circulantOneThree_three {p : ℕ} (hp : 12 ≤ p) :
    dynamicChromaticNumber (circulantOneThree p) 3 = if 12 ∣ p then 4 else 5 := by
  have : NeZero p := ⟨by omega⟩
  have h4 : 4 ≤ dynamicChromaticNumber (circulantOneThree p) 3 := by
    have := min_r_degree_add_one_le_dynamicChromaticNumber (circulantOneThree p) 3 0
    rwa [(isRegularOfDegree_four_circulantOneThree (by omega : 7 ≤ p)) 0] at this
  split_ifs with h12
  · rw [dynamicChromaticNumber_eq_iff]
    refine ⟨dynamicColorable_circulantOneThree_of_dvd (by omega) (by decide) h12
      wordR3_12 (by decide) (Or.inr rfl), ?_⟩
    rwa [← le_dynamicChromaticNumber_iff_not_dynamicColorable]
  · rw [dynamicChromaticNumber_eq_iff]
    refine ⟨dynamicColorable_circulantOneThree_three_five hp, ?_⟩
    intro h4col
    exact h12 (twelve_dvd_of_dynamicColorable_circulantOneThree_three_four hp h4col)

end CirculantR3

/-! ### 5. Exact $4$-Dynamic Chromatic Number and Square Chromatic Number of $C_p(1, 3)$ -/

section CirculantR4

private def tailR4_13 : Fin 6 → Fin 7 := ![2, 0, 1, 5, 3, 4]
private def tailR4_31 : Fin 3 → Fin 7 := ![2, 3, 4]

private lemma circulantSquare_adj_nat_diff {p : ℕ} (hp : 12 ≤ p) {x : ZMod p} {d : ℕ}
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) :
    (circulantSquare p).Adj x (x + (d : ZMod p)) := by
  rw [circulantSquare_adj]
  refine ⟨add_natCast_ne (by rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega)
    (by rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega) x, Or.inr ?_⟩
  rcases hd with rfl | rfl | rfl | rfl | rfl
  exacts [Or.inl (by ring), Or.inr (Or.inl (by ring)), Or.inr (Or.inr (Or.inl (by ring))),
    Or.inr (Or.inr (Or.inr (Or.inl (by ring)))), Or.inr (Or.inr (Or.inr (Or.inr (by ring))))]

private lemma not_colorable_circulantSquare_four {p : ℕ} (hp : 12 ≤ p) :
    ¬ (circulantSquare p).Colorable 4 := by
  rintro ⟨C⟩
  have hlt_adj : ∀ {a b : Fin 5}, a.1 < b.1 → C (a.1 : ZMod p) ≠ C (b.1 : ZMod p) :=
    fun {a b} hab ↦ by
      have hadj := circulantSquare_adj_nat_diff hp (x := (a.1 : ZMod p)) (d := b.1 - a.1) (by omega)
      rw [← Nat.cast_add, Nat.add_sub_cancel' hab.le] at hadj; exact C.valid hadj
  have hinj : Function.Injective (fun i : Fin 5 ↦ C (i.1 : ZMod p)) := fun a b hab ↦ by
    by_contra hne; rcases (by omega : a.1 < b.1 ∨ b.1 < a.1) with hlt | hlt
    · exact hlt_adj hlt hab
    · exact hlt_adj hlt hab.symm
  simpa using Fintype.card_le_of_injective _ hinj

private lemma five_dvd_of_colorable_circulantSquare_five {p : ℕ} (hp : 12 ≤ p)
    (hc : (circulantSquare p).Colorable 5) : 5 ∣ p := by
  obtain ⟨C⟩ := hc
  have hstep : ∀ i : ZMod p, C (i + 5) = C i := fun i ↦ by
    have hne : ∀ a b : ℕ, a < b → b - a ≤ 4 → C (i + (a : ZMod p)) ≠ C (i + (b : ZMod p)) :=
      fun a b hab hd ↦ by
        rw [show i + (b : ZMod p) = (i + (a : ZMod p)) + ((b - a : ℕ) : ZMod p) by
          rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hab.le]]
        exact C.valid (circulantSquare_adj_nat_diff hp (by omega))
    have hinj : Function.Injective (fun j : Fin 5 ↦ C (i + (j.1 : ZMod p))) := fun a b hab ↦ by
      by_contra hne_ab; rcases (by omega : a.1 < b.1 ∨ b.1 < a.1) with hlt | hlt
      · exact hne a.1 b.1 hlt (by omega) hab
      · exact hne b.1 a.1 hlt (by omega) hab.symm
    obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.mp hinj (C (i + 5))
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj0
    · simpa [hj0] using hj.symm
    · exact False.elim (hne j.1 5 j.2 (by omega) hj)
  have hmul5 : ∀ m : ℕ, C (5 * m : ℕ) = C 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have := hstep (5 * m : ℕ)
      rwa [show ((5 * m : ℕ) : ZMod p) + 5 = ((5 * (m + 1) : ℕ) : ZMod p) by push_cast; ring, ih]
        at this
  by_contra hndvd
  have hrem : 0 < p % 5 ∧ p % 5 ≤ 4 :=
    ⟨Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hndvd),
      Nat.le_of_lt_succ (Nat.mod_lt p (by omega : 0 < 5))⟩
  have hq_adj := circulantSquare_adj_nat_diff hp (x := ((5 * (p / 5) : ℕ) : ZMod p))
    (d := p % 5) (by omega)
  rw [← Nat.cast_add, add_comm (5 * (p / 5)) (p % 5), Nat.mod_add_div, ZMod.natCast_self]
    at hq_adj
  exact C.valid hq_adj (hmul5 (p / 5))

private lemma shift_injOn_of_indep_circulantSquare {p : ℕ} (hp : 12 ≤ p)
    (S : Finset (ZMod p)) (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ (circulantSquare p).Adj x y) :
    Set.InjOn (fun xd : ZMod p × Fin 5 ↦ xd.1 + (xd.2.1 : ZMod p))
      (S ×ˢ (Finset.univ : Finset (Fin 5)) : Finset (ZMod p × Fin 5)) := by
  rintro ⟨x₁, d₁⟩ hx₁ ⟨x₂, d₂⟩ hx₂ hsum
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true]
    at hx₁ hx₂
  have hxdiff : ∀ x y : ZMod p, ∀ a b : Fin 5,
      x ∈ S → y ∈ S → x + (a.1 : ZMod p) = y + (b.1 : ZMod p) → a.1 ≤ b.1 →
      x = y ∧ a = b := fun x y a b hx hy heq hab ↦ by
    by_cases heqab : a.1 = b.1
    · have hab' : a = b := Fin.ext heqab; subst hab'; exact ⟨add_right_cancel heq, rfl⟩
    · exfalso
      have hadj := circulantSquare_adj_nat_diff hp (x := y) (d := b.1 - a.1) (by omega)
      have hba : (a.1 : ZMod p) + ((b.1 - a.1 : ℕ) : ZMod p) = (b.1 : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_cancel' hab]
      have hy_eq : y + ((b.1 - a.1 : ℕ) : ZMod p) = x := by
        rw [← add_sub_cancel_right x (a.1 : ZMod p), heq, ← hba]; ring
      rw [hy_eq] at hadj; exact hS y hy x hx hadj
  rcases Nat.le_total d₁.1 d₂.1 with hle | hle
  exacts [by obtain ⟨rfl, rfl⟩ := hxdiff x₁ x₂ d₁ d₂ hx₁ hx₂ hsum hle; rfl,
    by obtain ⟨rfl, rfl⟩ := hxdiff x₂ x₁ d₂ d₁ hx₂ hx₁ hsum.symm hle; rfl]

private lemma five_mul_card_le_of_isIndep_circulantSquare {p : ℕ} (hp : 12 ≤ p)
    (S : Finset (ZMod p)) (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ (circulantSquare p).Adj x y) :
    5 * S.card ≤ p := by
  have : NeZero p := ⟨by omega⟩
  simpa [Finset.card_product, Finset.card_univ, ZMod.card, mul_comm] using
    Finset.card_le_card_of_injOn (fun xd : ZMod p × Fin 5 ↦ xd.1 + (xd.2.1 : ZMod p))
      (fun _ _ ↦ Finset.mem_univ _) (shift_injOn_of_indep_circulantSquare hp S hS)

private lemma card_lt_of_isIndep_circulantSquare_five_mul_add_one {p q : ℕ} (hp : 12 ≤ p)
    (hpq : p = 5 * q + 1) (S : Finset (ZMod p))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ (circulantSquare p).Adj x y) : S.card < q := by
  have : NeZero p := ⟨by omega⟩; by_contra hge
  have hle := five_mul_card_le_of_isIndep_circulantSquare hp S hS
  have hcard_eq : S.card = q := by omega
  let f : ZMod p × Fin 5 → ZMod p := fun xd ↦ xd.1 + (xd.2.1 : ZMod p)
  let img := (S ×ˢ (Finset.univ : Finset (Fin 5))).image f
  have himg_card : img.card = 5 * q := by
    rw [Finset.card_image_of_injOn (shift_injOn_of_indep_circulantSquare hp S hS)]
    simp [Finset.card_product, hcard_eq, mul_comm]
  have hsdiff_card : (Finset.univ \ img).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, himg_card, hpq]; omega
  obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hz₀_not : z₀ ∉ img :=
    (Finset.mem_sdiff.mp (by rw [hz₀_eq]; exact Finset.mem_singleton_self z₀)).2
  have hmem_of_ne : ∀ z : ZMod p, z ≠ z₀ → z ∈ img := fun z hz ↦ by
    by_contra hnot
    exact hz (Finset.mem_singleton.mp (hz₀_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩))
  obtain ⟨⟨x, dx⟩, hx_dom, hxz⟩ := Finset.mem_image.mp (hmem_of_ne (z₀ - 1) fun h ↦
    natCast_ne_zero_of_pos_of_lt (p := p) (a := 1) (by omega) (by omega)
      (by rw [Nat.cast_one]; have := congrArg (z₀ - ·) h; simpa using this))
  obtain ⟨⟨y, dy⟩, hy_dom, hyz⟩ := Finset.mem_image.mp (hmem_of_ne (z₀ + 1) fun h ↦
    natCast_ne_zero_of_pos_of_lt (p := p) (a := 1) (by omega) (by omega)
      (by rw [Nat.cast_one]; have := congrArg (· - z₀) h; simpa using this))
  have hxS : x ∈ S := (Finset.mem_product.mp hx_dom).1
  have hyS : y ∈ S := (Finset.mem_product.mp hy_dom).1
  have hdx4 : dx.1 = 4 := by
    by_contra hne4; apply hz₀_not
    refine Finset.mem_image.mpr ⟨⟨x, ⟨dx.1 + 1, by omega⟩⟩,
      Finset.mem_product.mpr ⟨hxS, Finset.mem_univ _⟩, ?_⟩
    dsimp [f] at hxz ⊢; push_cast; rw [← add_assoc, hxz]; ring
  have hdy0 : dy.1 = 0 := by
    by_contra hne0
    have hpos : 0 < dy.1 := by omega
    apply hz₀_not
    refine Finset.mem_image.mpr ⟨⟨y, ⟨dy.1 - 1, by omega⟩⟩,
      Finset.mem_product.mpr ⟨hyS, Finset.mem_univ _⟩, ?_⟩
    dsimp [f] at hyz ⊢; rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [show y + ((dy.1 : ZMod p) - 1) = (y + (dy.1 : ZMod p)) - 1 by ring, hyz]; ring
  have hadj6 := circulantSquare_adj_nat_diff hp (x := x) (d := 6) (by omega)
  have hxy : x + ((6 : ℕ) : ZMod p) = y := by
    dsimp [f] at hxz hyz; rw [hdx4] at hxz; rw [hdy0] at hyz; push_cast at hxz hyz ⊢
    rw [show x + (6 : ZMod p) = (x + 4) + 2 by ring, hxz,
      show z₀ - 1 + 2 = z₀ + 1 by ring, ← hyz, add_zero]
  rw [hxy] at hadj6; exact hS x hxS y hyS hadj6

private lemma not_colorable_circulantSquare_of_card_bound {p k M : ℕ} [NeZero p]
    (hM : ∀ S : Finset (ZMod p), (∀ x ∈ S, ∀ y ∈ S, ¬ (circulantSquare p).Adj x y) → S.card ≤ M)
    (hlt : k * M < p) : ¬ (circulantSquare p).Colorable k := by
  rintro ⟨C⟩
  have hpart : (Finset.univ : Finset (ZMod p)).card ≤
      ∑ col : Fin k, (Finset.univ.filter fun x : ZMod p ↦ C x = col).card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card fun x _ ↦ Finset.mem_biUnion.mpr
        ⟨C x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx₁ hx₂; simp only [Finset.mem_filter] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
  have hsum_le : (∑ col : Fin k, (Finset.univ.filter fun x : ZMod p ↦ C x = col).card) ≤
      ∑ _col : Fin k, M := Finset.sum_le_sum fun col _ ↦ hM _ fun x hx y hy hadj ↦ by
    simp only [Finset.mem_filter] at hx hy; exact C.valid hadj (hx.2.trans hy.2.symm)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, Fintype.card_fin]
    at hpart hsum_le; omega

private lemma colorable_circulantSquare_six_nonexceptional {p : ℕ} (hp : 12 ≤ p)
    (h5 : ¬ 5 ∣ p) (h16 : p ≠ 16) (hex : p ∉ ({13, 14, 19, 21, 26, 31} : Set ℕ)) :
    (circulantSquare p).Colorable 6 := by
  have hgo : ∀ {t : ℕ} (ht : 12 ≤ t) (T : Fin t → Fin 6),
      (∀ j : Fin 6, T ⟨j.1, by omega⟩ = wordA4 ⟨j.1 % 5, Nat.mod_lt _ (by omega)⟩) →
      checkSquareWord (5 * 2 + t) 6 (fun i ↦ wordAt 5 2 t 6 (Nat.zero_lt_succ 4)
        (Nat.lt_of_lt_of_le (by decide) ht) wordA4 T i.1) = true →
      p % 5 = t % 5 → t ≤ p → (circulantSquare p).Colorable 6 :=
    fun {t} ht T hT hbase hmod hle ↦ by
      rw [show p = 5 * ((p - t) / 5) + t by omega]
      exact colorable_circulantSquare_of_check (by omega) _
        (checkSquareWord_wordAt_of_base ht wordA4 T (fun _ ↦ rfl) hT hbase)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hex
  have hmod : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    have := Nat.dvd_iff_mod_eq_zero.not.mp h5; have := Nat.mod_lt p (by omega : 0 < 5); omega
  rcases hmod with h1 | h2 | h3 | h4
  · exact hgo (by decide) wordC42 (fun j ↦ by fin_cases j <;> rfl) (by decide) h1 (by omega)
  · exact hgo (by decide) wordB4 (fun j ↦ by fin_cases j <;> rfl) (by decide) h2 (by omega)
  · exact hgo (by decide) wordC4 (fun j ↦ by fin_cases j <;> rfl) (by decide) h3 (by omega)
  · exact hgo (by decide) wordB42 (fun j ↦ by fin_cases j <;> rfl) (by decide) h4 (by omega)

private lemma colorable_circulantSquare_exceptional {p : ℕ}
    (hp : p ∈ ({13, 14, 19, 21, 26, 31} : Set ℕ)) : (circulantSquare p).Colorable 7 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [colorable_circulantSquare_of_check (by omega)
      (fun i ↦ wordAt 7 1 6 7 (by decide) (by decide) wordD4 tailR4_13 i.1) (by decide),
    colorable_circulantSquare_of_dvd (by omega) (by decide) wordD4 (by decide),
    colorable_circulantSquare_of_check (by omega)
      (fun i ↦ wordAt 7 2 5 7 (by decide) (by decide) wordD4 wordA7 i.1) (by decide),
    colorable_circulantSquare_of_dvd (by omega) (by decide) wordD4 (by decide),
    colorable_circulantSquare_of_check (by omega)
      (fun i ↦ wordAt 7 3 5 7 (by decide) (by decide) wordD4 wordA7 i.1) (by decide),
    colorable_circulantSquare_of_check (by omega)
      (fun i ↦ wordAt 7 4 3 7 (by decide) (by decide) wordD4 tailR4_31 i.1) (by decide)]

/-- Exact `4`-dynamic chromatic number of $C_p(1, 3)$ for $p \ge 12$. -/
theorem dynamicChromaticNumber_circulantOneThree_four {p : ℕ} (hp : 12 ≤ p) :
    dynamicChromaticNumber (circulantOneThree p) 4 =
      if 5 ∣ p then 5 else if p = 16 then 8
      else if p ∈ ({13, 14, 19, 21, 26, 31} : Set ℕ) then 7 else 6 := by
  have : NeZero p := ⟨by omega⟩
  have hreg := isRegularOfDegree_four_circulantOneThree (by omega : 7 ≤ p)
  have hsq := square_circulantOneThree (by omega : 4 ≤ p)
  have hequiv : ∀ k : ℕ,
      DynamicColorable (circulantOneThree p) 4 k ↔ (circulantSquare p).Colorable k :=
    fun k ↦ by rw [IsRegularOfDegree.dynamicColorable_iff_square hreg, hsq]
  split_ifs with h5 h16 hex <;> rw [dynamicChromaticNumber_eq_iff, hequiv, hequiv]
  · exact ⟨colorable_circulantSquare_of_dvd (by omega) h5 wordA3 (by decide),
      not_colorable_circulantSquare_four hp⟩
  · subst h16
    exact ⟨colorable_circulantSquare_of_dvd (by omega) (by decide) wordE4 (by decide),
      not_colorable_circulantSquare_of_card_bound (fun S hS ↦ Nat.le_sub_one_of_lt
        (card_lt_of_isIndep_circulantSquare_five_mul_add_one (q := 3) (by omega) rfl S hS))
        (by omega)⟩
  · refine ⟨colorable_circulantSquare_exceptional hex, ?_⟩
    have hdiv5 : ∀ S : Finset (ZMod p),
        (∀ x ∈ S, ∀ y ∈ S, ¬ (circulantSquare p).Adj x y) → S.card ≤ p / 5 := fun S hS ↦ by
      have := five_mul_card_le_of_isIndep_circulantSquare hp S hS; omega
    have h5p1 : ∀ q : ℕ, p = 5 * q + 1 → 6 * (q - 1) < p → ¬ (circulantSquare p).Colorable 6 :=
      fun q hpq hlt ↦ not_colorable_circulantSquare_of_card_bound (fun S hS ↦
        Nat.le_sub_one_of_lt (card_lt_of_isIndep_circulantSquare_five_mul_add_one hp hpq S hS)) hlt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hex
    rcases hex with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [not_colorable_circulantSquare_of_card_bound hdiv5 (by omega),
      not_colorable_circulantSquare_of_card_bound hdiv5 (by omega),
      not_colorable_circulantSquare_of_card_bound hdiv5 (by omega),
      h5p1 4 rfl (by omega), h5p1 5 rfl (by omega), h5p1 6 rfl (by omega)]
  · exact ⟨colorable_circulantSquare_six_nonexceptional hp h5 h16 hex,
      fun hcol5 ↦ h5 (five_dvd_of_colorable_circulantSquare_five hp hcol5)⟩

/-- Exact chromatic number of $C_p(1, 2, 3, 4, 6)$ for $p \ge 12$. -/
theorem chromaticNumber_circulantSquare {p : ℕ} (hp : 12 ≤ p) :
    (circulantSquare p).chromaticNumber.toNat =
      if 5 ∣ p then 5 else if p = 16 then 8
      else if p ∈ ({13, 14, 19, 21, 26, 31} : Set ℕ) then 7 else 6 := by
  have : NeZero p := ⟨by omega⟩
  rw [← square_circulantOneThree (by omega : 4 ≤ p),
    ← IsRegularOfDegree.dynamicChromaticNumber_eq_square_chromaticNumber
      (isRegularOfDegree_four_circulantOneThree (by omega : 7 ≤ p))]
  exact dynamicChromaticNumber_circulantOneThree_four hp

/-- Exact chromatic number of the square $(C_p(1, 3))^2$ for $p \ge 12$. -/
theorem chromaticNumber_square_circulantOneThree {p : ℕ} (hp : 12 ≤ p) :
    (circulantOneThree p).square.chromaticNumber.toNat =
      if 5 ∣ p then 5 else if p = 16 then 8
      else if p ∈ ({13, 14, 19, 21, 26, 31} : Set ℕ) then 7 else 6 := by
  rw [square_circulantOneThree (by omega : 4 ≤ p)]; exact chromaticNumber_circulantSquare hp

/-- Exact extended-natural chromatic number of $C_p(1, 2, 3, 4, 6)$ for $p \ge 12$. -/
theorem chromaticNumberENat_circulantSquare {p : ℕ} (hp : 12 ≤ p) :
    (circulantSquare p).chromaticNumber =
      ((if 5 ∣ p then 5 else if p = 16 then 8
        else if p ∈ ({13, 14, 19, 21, 26, 31} : Set ℕ) then 7 else 6 : ℕ) : ℕ∞) := by
  have : NeZero p := ⟨by omega⟩
  rw [← square_circulantOneThree (by omega : 4 ≤ p),
    ← IsRegularOfDegree.dynamicChromaticNumberENat_eq_square_chromaticNumber
      (isRegularOfDegree_four_circulantOneThree (by omega : 7 ≤ p)),
    ← coe_dynamicChromaticNumber_eq_dynamicChromaticNumberENat,
    dynamicChromaticNumber_circulantOneThree_four hp]

end CirculantR4

end Papers.arxiv_2610_09565
