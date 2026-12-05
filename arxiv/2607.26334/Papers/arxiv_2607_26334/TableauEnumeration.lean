module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aurora Hiveley and Doron Zeilberger,
"The Combinatorics of Multi-Lane Merging", arXiv:2607.26334 (v1),
https://arxiv.org/abs/2607.26334.
Original paper copyright (c) 2026 Aurora Hiveley and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See Papers/arxiv_2607_26334/README.md.
-/

public import PaperLib.Combinatorics.Young.LatticeChain
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.NormNum
public import Papers.arxiv_2607_26334.Defs
public import TauCeti.Combinatorics.Young.StandardTableau.Corner

/-!
# Standard Young Tableau Visualizations and Bounce Multiplicity Enumeration

This module formalizes Section 2 (`\label{sec:syt}`, and
`\label{sub:syt_enumer}`) of Aurora Hiveley and Doron Zeilberger,
*"The Combinatorics of Multi-Lane Merging"*, `arXiv:2607.26334v1`.

Every `k`-lane arrival sequence `A : Fin n → Fin k` induces a saturated chain of Young diagrams
recording the weakly decreasing lane-length vector after each car merges, and therefore resolves to
a canonical standard Young tableau `arrivalTableau A` on `arrivalDiagram A`. Multiple arrival
sequences can resolve to the same tableau `T`; peeling off the largest entry `n` at corner `c` of
`T` multiplies the fiber size `#A(T')` by the cell bounce factor `β(c)` (`bounceFactor`), yielding
the product formula `#A(T) = ∏_{c ∈ T} β(c)` and the first-column falling-factorial identity
`∏_{a ∈ col_0(T)} β(a) = k^{\underline{m}}`.

## Main declarations

- `Papers.arxiv_2607_26334.diagramOfVec`: Young diagram associated with a weakly decreasing
  `k`-lane occupancy vector `x : Fin k → ℕ`.
- `Papers.arxiv_2607_26334.arrivalDiagramAt`, `Papers.arxiv_2607_26334.arrivalDiagram`:
  intermediate and final Young diagrams of an arrival sequence.
- `Papers.arxiv_2607_26334.arrivalChain`, `Papers.arxiv_2607_26334.arrivalTableau`:
  saturated Young-lattice chain and standard Young tableau produced by resolving `A`.
- `Papers.arxiv_2607_26334.ArrivalResolvesTo`, `Papers.arxiv_2607_26334.arrivalCount`:
  resolution predicate and multiplicity `#A(T)` of `k`-lane arrival sequences mapping to `T`.
- `Papers.arxiv_2607_26334.bounceFactor`: cell multiplicity factor `β(c)` counting valid
  preferences when peeling off cell `c`.
- `Papers.arxiv_2607_26334.arrivalCount_eq_bounceFactor_mul_restrict`,
  `Papers.arxiv_2607_26334.arrivalCount_div_restrict`: corner deletion recurrence (`#A(T) =
  β(c) · #A(T')` and `#A(T) / #A(T') = β(c)`).
- `Papers.arxiv_2607_26334.arrivalCount_eq_prod_bounceFactor`: product formula
  `#A(T) = ∏_{c ∈ T} β(c)`.
- `Papers.arxiv_2607_26334.prod_firstCol_bounceFactor`,
  `Papers.arxiv_2607_26334.dvd_arrivalCount`: first-column falling-factorial product
  `k^{\underline{m}}` and divisibility `k ∣ #A(T)` for nonempty tableaux.
- Concrete verifications of Figure 2 (`12131233`) and the 12-sequence Example 2 tableau of shape
  `(3, 1, 1)`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.26334v1`)

- `\label{sec:syt}` & `\label{sub:SYT_basics}` (`main.tex:105-170`):
  `Papers.arxiv_2607_26334.diagramOfVec`, `Papers.arxiv_2607_26334.arrivalDiagram`,
  `Papers.arxiv_2607_26334.arrivalTableau`.
- `\label{fig:bounceSYT}` (`main.tex:180-245`):
  `Papers.arxiv_2607_26334.figureBounceSeq`,
  `Papers.arxiv_2607_26334.isBounce_figureBounceSeq_last`,
  `Papers.arxiv_2607_26334.arrivalChosenLane_figureBounceSeq_last`.
- `\label{lem:bounce}` (`main.tex:249-257`):
  `Papers.arxiv_2607_26334.bounceFactor`,
  `Papers.arxiv_2607_26334.arrivalCount_eq_bounceFactor_mul_restrict`,
  `Papers.arxiv_2607_26334.arrivalCount_div_restrict`.
- `\label{prop:syt_enumer}` (`main.tex:267-271`):
  `Papers.arxiv_2607_26334.arrivalCount_eq_prod_bounceFactor`.
- Unlabelled Example (`main.tex:280-325`):
  `Papers.arxiv_2607_26334.exampleShape311Tableau`,
  `Papers.arxiv_2607_26334.bounceFactor_exampleShape311Tableau`,
  `Papers.arxiv_2607_26334.arrivalCount_exampleShape311Tableau`,
  `Papers.arxiv_2607_26334.exampleShape311Seqs_complete`.
- Unlabelled Remark (`main.tex:327-333`):
  `Papers.arxiv_2607_26334.prod_firstCol_bounceFactor`,
  `Papers.arxiv_2607_26334.dvd_arrivalCount`.

## Formalization Notes

In the displayed definition of `β(c)` in `\label{lem:bounce}` (`main.tex:253-256`), the 1-indexed
cases are printed with strict inequality `i' > i` (for `j > 1`) and `k - i` (for `j = 1`), omitting
the non-bouncing preference `i` itself (`+ 1` in both branches). As confirmed by the proof of
`\label{lem:bounce}` (`main.tex:261-264`), the worked `(3, 1, 1)` example (`main.tex:312-324`,
where `β([1,1]) = 3`, `β([1,2]) = 2`, `β([1,3]) = 1`, `β([2,1]) = 2`, `β([3,1]) = 1`), the
falling-factorial remark `k · (k - 1) ⋯ (k - m + 1)` (`main.tex:328-330`), and the proof of
`\label{lem:voting_bounce}` (`main.tex:442`), the intended 1-indexed definition uses `i' ≥ i` for
`j > 1` and `k - i + 1` for `j = 1` (which in 0-indexed coordinates `(i, j)` is `c.1 ≤ i'` for
`c.2 > 0` and `k - c.1` for `c.2 = 0`). The Remark (`main.tex:330`) that `k` divides `#A(T)` holds
whenever `T` is nonempty (`0 < μ.card`, so `m ≥ 1`).
-/

@[expose] public section

namespace Papers.arxiv_2607_26334

open YoungDiagram TauCeti

/-! ### Young Diagrams from Weakly Decreasing Lane Vectors -/

/-- Cell set `⋃_{i : Fin k} ({i} × range (x i))` associated with a `k`-lane occupancy vector `x`. -/
def diagramCells {k : ℕ} (x : Fin k → ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.biUnion fun i : Fin k ↦ ({i.val} : Finset ℕ) ×ˢ Finset.range (x i)

@[simp]
theorem mem_diagramCells {k : ℕ} {x : Fin k → ℕ} {c : ℕ × ℕ} :
    c ∈ diagramCells x ↔ ∃ i : Fin k, c.1 = i.val ∧ c.2 < x i := by
  simp only [diagramCells, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_range]

/-- The **Young diagram** whose `i`-th row (`i < k`) has length `x ⟨i, hi⟩`, for any weakly
decreasing lane-occupancy vector `x : Fin k → ℕ`. -/
def diagramOfVec {k : ℕ} (x : Fin k → ℕ) (hx : Antitone x) : YoungDiagram where
  cells := diagramCells x
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hmem
    simp only [Finset.mem_coe, mem_diagramCells] at hmem ⊢
    obtain ⟨l₂, hl₂, hj₂⟩ := hmem
    dsimp only at hi hj hl₂ hj₂
    have hi₁ : i₁ < k := Nat.lt_of_le_of_lt hi (hl₂ ▸ l₂.isLt)
    refine ⟨⟨i₁, hi₁⟩, rfl, ?_⟩
    have hle_fin : (⟨i₁, hi₁⟩ : Fin k) ≤ l₂ := by
      rw [Fin.le_def]
      dsimp only
      omega
    exact Nat.lt_of_le_of_lt hj (Nat.lt_of_lt_of_le hj₂ (hx hle_fin))

@[simp]
theorem mem_diagramOfVec {k : ℕ} {x : Fin k → ℕ} {hx : Antitone x} {c : ℕ × ℕ} :
    c ∈ diagramOfVec x hx ↔ ∃ i : Fin k, c.1 = i.val ∧ c.2 < x i := by
  rw [← YoungDiagram.mem_cells]
  exact mem_diagramCells

/-- Row `i` (`i < k`) of `diagramOfVec x hx` has length `x ⟨i, hi⟩`. -/
@[simp]
theorem rowLen_diagramOfVec_of_lt {k : ℕ} {x : Fin k → ℕ} (hx : Antitone x) {i : ℕ} (hi : i < k) :
    (diagramOfVec x hx).rowLen i = x ⟨i, hi⟩ := by
  apply le_antisymm
  · by_cases hpos : 0 < (diagramOfVec x hx).rowLen i
    · have hmem : (i, (diagramOfVec x hx).rowLen i - 1) ∈ diagramOfVec x hx :=
        YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      obtain ⟨l, hl, hlt⟩ := mem_diagramOfVec.mp hmem
      have hli : l = ⟨i, hi⟩ := Fin.ext hl.symm
      rw [hli] at hlt
      omega
    · omega
  · by_cases hpos : 0 < x ⟨i, hi⟩
    · have hmem : (i, x ⟨i, hi⟩ - 1) ∈ diagramOfVec x hx :=
        mem_diagramOfVec.mpr ⟨⟨i, hi⟩, rfl, by omega⟩
      have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega
    · omega

/-- Rows at or beyond index `k` in `diagramOfVec x hx` are empty. -/
@[simp]
theorem rowLen_diagramOfVec_of_ge {k : ℕ} {x : Fin k → ℕ} (hx : Antitone x) {i : ℕ} (hi : k ≤ i) :
    (diagramOfVec x hx).rowLen i = 0 := by
  by_contra hne
  have hmem : (i, 0) ∈ diagramOfVec x hx :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  obtain ⟨l, hl, _⟩ := mem_diagramOfVec.mp hmem
  have hlt : l.val < k := l.isLt
  omega

/-- A diagram constructed from `k` lanes has at most `k` nonempty rows (`colLen 0 ≤ k`). -/
theorem colLen_zero_diagramOfVec_le {k : ℕ} {x : Fin k → ℕ} (hx : Antitone x) :
    (diagramOfVec x hx).colLen 0 ≤ k := by
  by_contra hgt
  have hmem : (k, 0) ∈ diagramOfVec x hx :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hgt)
  obtain ⟨l, hl, _⟩ := mem_diagramOfVec.mp hmem
  have hlt : l.val < k := l.isLt
  omega

/-- Total number of boxes in `diagramOfVec x hx` equals `∑ i, x i`. -/
@[simp]
theorem card_diagramOfVec {k : ℕ} {x : Fin k → ℕ} (hx : Antitone x) :
    (diagramOfVec x hx).card = ∑ i : Fin k, x i := by
  change (diagramCells x).card = ∑ i : Fin k, x i
  rw [diagramCells, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hci hcj
    simp only [Finset.mem_product, Finset.mem_singleton] at hci hcj
    exact hij (Fin.ext (hci.1.symm.trans hcj.1))

/-- `diagramOfVec` is injective on weakly decreasing `k`-tuples. -/
theorem diagramOfVec_injective {k : ℕ} {x y : Fin k → ℕ} {hx : Antitone x} {hy : Antitone y}
    (h : diagramOfVec x hx = diagramOfVec y hy) : x = y := by
  ext i
  rw [← rowLen_diagramOfVec_of_lt hx i.isLt, ← rowLen_diagramOfVec_of_lt hy i.isLt, h]

/-- The zero occupancy vector corresponds to the empty Young diagram `⊥`. -/
@[simp]
theorem diagramOfVec_zero (k : ℕ) :
    diagramOfVec (fun _ : Fin k ↦ 0) (fun _ _ _ ↦ le_rfl) = ⊥ := by
  ext c
  change c ∈ diagramCells (fun _ : Fin k ↦ 0) ↔ c ∈ (∅ : Finset (ℕ × ℕ))
  simp only [mem_diagramCells, Nat.not_lt_zero, and_false, exists_false, Finset.notMem_empty]

/-- Incrementing `x` by `1` at `i : Fin k` (when the updated vector remains `Antitone`) adds the
addable cell `(i.val, x i)` to `diagramOfVec x hx`. -/
theorem diagramOfVec_update_succ {k : ℕ} {x : Fin k → ℕ} (hx : Antitone x) (i : Fin k)
    (hx' : Antitone (Function.update x i (x i + 1))) :
    (diagramOfVec x hx).IsAddable (i.val, x i) ∧
      diagramOfVec (Function.update x i (x i + 1)) hx' =
        (diagramOfVec x hx).addCell (i.val, x i) := by
  have hcells :
      (diagramOfVec (Function.update x i (x i + 1)) hx').cells =
        insert (i.val, x i) (diagramOfVec x hx).cells := by
    ext ⟨r, s⟩
    simp only [YoungDiagram.mem_cells, mem_diagramOfVec, Finset.mem_insert, Prod.mk.injEq,
      Function.update_apply]
    constructor
    · rintro ⟨l, rfl, hs⟩
      by_cases hli : l = i
      · subst hli
        rw [ite_eq_left rfl] at hs
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
        · exact Or.inr ⟨l, rfl, hlt⟩
        · exact Or.inl ⟨rfl, heq⟩
      · rw [ite_eq_right hli] at hs
        exact Or.inr ⟨l, rfl, hs⟩
    · rintro (⟨rfl, rfl⟩ | ⟨l, rfl, hs⟩)
      · exact ⟨i, rfl, by simp only [↓reduceIte, Nat.lt_succ_self]⟩
      · refine ⟨l, rfl, ?_⟩
        by_cases hli : l = i
        · rw [ite_eq_left hli]
          subst hli
          exact Nat.lt_succ_of_lt hs
        · rw [ite_eq_right hli]
          exact hs
  have hnotmem : (i.val, x i) ∉ diagramOfVec x hx := by
    intro hmem
    obtain ⟨l, hl, hlt⟩ := mem_diagramOfVec.mp hmem
    have hli : l = i := Fin.ext hl.symm
    rw [hli] at hlt
    exact lt_irrefl _ hlt
  have hlower : IsLowerSet (insert (i.val, x i) ((diagramOfVec x hx).cells : Set (ℕ × ℕ))) := by
    rw [← Finset.coe_insert, ← hcells]
    exact (diagramOfVec (Function.update x i (x i + 1)) hx').isLowerSet
  have hadd : (diagramOfVec x hx).IsAddable (i.val, x i) :=
    YoungDiagram.isAddable_iff_isLowerSet.mpr ⟨hnotmem, hlower⟩
  refine ⟨hadd, ?_⟩
  ext d
  rw [hcells, hadd.cells_addCell_eq_insert]

/-- Conversely, every Young diagram `μ` with `μ.colLen 0 ≤ k` arises as `diagramOfVec` of its first
`k` row lengths `fun i : Fin k ↦ μ.rowLen i.val`. -/
theorem diagramOfVec_rowLen {k : ℕ} {μ : YoungDiagram} (hrows : μ.colLen 0 ≤ k) :
    diagramOfVec (fun i : Fin k ↦ μ.rowLen i.val) (fun _ _ hab ↦ μ.rowLen_anti _ _ hab) = μ := by
  ext ⟨r, s⟩
  change (r, s) ∈ diagramCells (fun i : Fin k ↦ μ.rowLen i.val) ↔ (r, s) ∈ μ.cells
  rw [mem_diagramCells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨i, hi, hs⟩
    dsimp only at hi hs
    rw [hi]
    exact hs
  · intro hs
    have hr0 : (r, 0) ∈ μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.zero_lt_of_lt hs)
    have hrk : r < k :=
      Nat.lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hr0) hrows
    exact ⟨⟨r, hrk⟩, rfl, hs⟩

/-! ### Standard Young Tableau Resolution of Arrival Sequences -/

private theorem sum_arrivalLengthsAt_uncond {n k : ℕ} (A : Fin n → Fin k) (t : Fin (n + 1)) :
    ∑ i : Fin k, arrivalLengthsAt A t i = t.val := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ht : t = 0 := Fin.ext (Nat.lt_one_iff.mp t.isLt)
      subst ht
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.val_zero]
    · exact Fin.elim0 (A ⟨0, hn⟩)
  · exact sum_arrivalLengthsAt hk t

/-- The Young diagram formed by the lane lengths of `A` after the first `t` cars have merged. -/
def arrivalDiagramAt {n k : ℕ} (A : Fin n → Fin k) (t : Fin (n + 1)) : YoungDiagram :=
  diagramOfVec (arrivalLengthsAt A t) (arrivalLengthsAt_antitone A t)

@[simp]
theorem arrivalDiagramAt_zero {n k : ℕ} (A : Fin n → Fin k) :
    arrivalDiagramAt A 0 = ⊥ :=
  diagramOfVec_zero k

@[simp]
theorem card_arrivalDiagramAt {n k : ℕ} (A : Fin n → Fin k) (t : Fin (n + 1)) :
    (arrivalDiagramAt A t).card = t.val := by
  rw [arrivalDiagramAt, card_diagramOfVec, sum_arrivalLengthsAt_uncond]

/-- Step `t` of `A` adds the addable cell `((arrivalChosenLane A t).val, ...)` to
`arrivalDiagramAt A t.castSucc`. -/
theorem arrivalDiagramAt_succ {n k : ℕ} (A : Fin n → Fin k) (t : Fin n) :
    (arrivalDiagramAt A t.castSucc).IsAddable
        ((arrivalChosenLane A t).val, arrivalLengthsAt A t.castSucc (arrivalChosenLane A t)) ∧
      arrivalDiagramAt A t.succ =
        (arrivalDiagramAt A t.castSucc).addCell
          ((arrivalChosenLane A t).val, arrivalLengthsAt A t.castSucc (arrivalChosenLane A t)) := by
  simp only [arrivalDiagramAt, arrivalLengthsAt_succ, arrivalNextLengths_def,
    ← arrivalChosenLane_def]
  exact diagramOfVec_update_succ (arrivalLengthsAt_antitone A t.castSucc) (arrivalChosenLane A t)
    (arrivalLengthsAt_antitone A t.succ)

/-- The final Young diagram of shape `(x_1, ..., x_k)` to which `A` resolves. -/
def arrivalDiagram {n k : ℕ} (A : Fin n → Fin k) : YoungDiagram :=
  arrivalDiagramAt A (Fin.last n)

theorem arrivalDiagram_def {n k : ℕ} (A : Fin n → Fin k) :
    arrivalDiagram A = diagramOfVec (arrivalEndState A) (arrivalEndState_antitone A) :=
  rfl

@[simp]
theorem card_arrivalDiagram {n k : ℕ} (A : Fin n → Fin k) :
    (arrivalDiagram A).card = n := by
  rw [arrivalDiagram, card_arrivalDiagramAt, Fin.val_last]

/-- Every diagram produced by a `k`-lane arrival sequence has at most `k` nonempty rows. -/
theorem colLen_zero_arrivalDiagram_le {n k : ℕ} (A : Fin n → Fin k) :
    (arrivalDiagram A).colLen 0 ≤ k :=
  colLen_zero_diagramOfVec_le (arrivalEndState_antitone A)

@[simp]
theorem rowLen_arrivalDiagram {n k : ℕ} (A : Fin n → Fin k) (i : Fin k) :
    (arrivalDiagram A).rowLen i.val = arrivalEndState A i :=
  rowLen_diagramOfVec_of_lt (arrivalEndState_antitone A) i.isLt

@[simp]
theorem arrivalDiagramAt_snoc_castSucc {n k : ℕ} (A : Fin n → Fin k) (p : Fin k)
    (t : Fin (n + 1)) :
    arrivalDiagramAt (Fin.snoc A p) t.castSucc = arrivalDiagramAt A t := by
  ext c
  simp only [arrivalDiagramAt, YoungDiagram.mem_cells, mem_diagramOfVec,
    arrivalLengthsAt_snoc_castSucc]

/-- Appending `p` to `A` adds the cell `((arrivalStep (arrivalEndState A) p).val, ...)` to
`arrivalDiagram A`. -/
theorem arrivalDiagram_snoc {n k : ℕ} (A : Fin n → Fin k) (p : Fin k) :
    (arrivalDiagram A).IsAddable
        ((arrivalStep (arrivalEndState A) p).val,
          arrivalEndState A (arrivalStep (arrivalEndState A) p)) ∧
      arrivalDiagram (Fin.snoc A p) =
        (arrivalDiagram A).addCell
          ((arrivalStep (arrivalEndState A) p).val,
            arrivalEndState A (arrivalStep (arrivalEndState A) p)) := by
  have h := arrivalDiagramAt_succ (Fin.snoc A p) (Fin.last n)
  rw [arrivalDiagramAt_snoc_castSucc, Fin.succ_last, arrivalChosenLane_snoc_last,
    arrivalLengthsAt_snoc_castSucc] at h
  exact h

/-- Saturated chain in Young's lattice induced by resolving `A : Fin n → Fin k`. -/
def arrivalChain {n k : ℕ} (A : Fin n → Fin k) : LatticeChain (arrivalDiagram A) where
  toFun s :=
    arrivalDiagramAt A (s.cast (congrArg (· + 1) (card_arrivalDiagram A)))
  apply_zero' := by
    simp only [Fin.cast_zero, arrivalDiagramAt_zero]
  apply_last' := by
    simp only [Fin.cast_last]
    rfl
  step_le' s := by
    have hc1 : s.castSucc.cast (congrArg (· + 1) (card_arrivalDiagram A)) =
        (s.cast (card_arrivalDiagram A)).castSucc := Fin.ext rfl
    have hc2 : s.succ.cast (congrArg (· + 1) (card_arrivalDiagram A)) =
        (s.cast (card_arrivalDiagram A)).succ := Fin.ext rfl
    rw [hc1, hc2, (arrivalDiagramAt_succ A _).2]
    exact YoungDiagram.le_addCell _ _
  step_card' s := by
    rw [card_arrivalDiagramAt, card_arrivalDiagramAt, Fin.val_cast, Fin.val_cast,
      Fin.val_succ, Fin.val_castSucc]

@[simp]
theorem arrivalChain_apply {n k : ℕ} (A : Fin n → Fin k)
    (s : Fin ((arrivalDiagram A).card + 1)) :
    arrivalChain A s =
      arrivalDiagramAt A (s.cast (congrArg (· + 1) (card_arrivalDiagram A))) :=
  rfl

/-- The **standard Young tableau** produced by resolving the arrival sequence `A : Fin n → Fin k`,
constructed from `arrivalChain A` via `StandardYoungTableau.equivLatticeChain`. -/
noncomputable def arrivalTableau {n k : ℕ} (A : Fin n → Fin k) :
    StandardYoungTableau (arrivalDiagram A) :=
  (StandardYoungTableau.equivLatticeChain (arrivalDiagram A)).symm (arrivalChain A)

theorem arrivalTableau_def {n k : ℕ} (A : Fin n → Fin k) :
    arrivalTableau A =
      (StandardYoungTableau.equivLatticeChain (arrivalDiagram A)).symm (arrivalChain A) :=
  rfl

@[simp]
theorem subdiagramAt_arrivalTableau {n k : ℕ} (A : Fin n → Fin k)
    (s : Fin ((arrivalDiagram A).card + 1)) :
    (arrivalTableau A).subdiagramAt s =
      arrivalDiagramAt A (s.cast (congrArg (· + 1) (card_arrivalDiagram A))) := by
  rw [arrivalTableau, ← StandardYoungTableau.equivLatticeChain_apply,
    Equiv.apply_symm_apply, arrivalChain_apply]

/-- Helper characterizing equality in `Sigma StandardYoungTableau` via prefix subdiagrams. -/
theorem sigma_standardYoungTableau_eq_iff {μ₁ μ₂ : YoungDiagram} {T₁ : StandardYoungTableau μ₁}
    {T₂ : StandardYoungTableau μ₂} :
    (⟨μ₁, T₁⟩ : Sigma StandardYoungTableau) = ⟨μ₂, T₂⟩ ↔
      ∃ h : μ₁.card = μ₂.card,
        ∀ s : Fin (μ₂.card + 1),
          T₁.subdiagramAt (s.cast (congrArg (· + 1) h.symm)) = T₂.subdiagramAt s := by
  constructor
  · intro heq
    have hμ : μ₁ = μ₂ := congrArg Sigma.fst heq
    subst hμ
    have hT : T₁ = T₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    subst hT
    exact ⟨rfl, fun _ ↦ rfl⟩
  · rintro ⟨hcard, hsub⟩
    have hμ : μ₁ = μ₂ := by
      have hlast := hsub (Fin.last μ₂.card)
      rw [Fin.cast_last, StandardYoungTableau.subdiagramAt_last,
        StandardYoungTableau.subdiagramAt_last] at hlast
      exact hlast
    subst hμ
    have hchain : StandardYoungTableau.equivLatticeChain μ₁ T₁ =
        StandardYoungTableau.equivLatticeChain μ₁ T₂ := by
      apply DFunLike.ext
      intro s
      rw [StandardYoungTableau.equivLatticeChain_apply,
        StandardYoungTableau.equivLatticeChain_apply]
      have hs := hsub s
      simpa only [Fin.cast_eq_self] using hs
    have hT : T₁ = T₂ := (StandardYoungTableau.equivLatticeChain μ₁).injective hchain
    subst hT
    rfl

/-- An arrival sequence `A : Fin n → Fin k` **resolves** to a standard Young tableau `T` of shape
`μ` when `(arrivalDiagram A, arrivalTableau A) = (μ, T)`. -/
def ArrivalResolvesTo {n k : ℕ} (A : Fin n → Fin k) {μ : YoungDiagram}
    (T : StandardYoungTableau μ) : Prop :=
  (⟨arrivalDiagram A, arrivalTableau A⟩ : Sigma StandardYoungTableau) = ⟨μ, T⟩

/-- `ArrivalResolvesTo A T` holds iff `μ.card = n` and at every step `s`, the prefix diagram
`arrivalDiagramAt A s` equals `T.subdiagramAt s`. -/
theorem arrivalResolvesTo_iff_subdiagramAt {n k : ℕ} (A : Fin n → Fin k) {μ : YoungDiagram}
    (T : StandardYoungTableau μ) :
    ArrivalResolvesTo A T ↔
      ∃ h : μ.card = n,
        ∀ s : Fin (μ.card + 1),
          arrivalDiagramAt A (s.cast (congrArg (· + 1) h)) = T.subdiagramAt s := by
  rw [ArrivalResolvesTo, sigma_standardYoungTableau_eq_iff]
  constructor
  · rintro ⟨hcard, hsub⟩
    refine ⟨hcard.symm.trans (card_arrivalDiagram A), fun s ↦ ?_⟩
    have hs := hsub s
    rw [subdiagramAt_arrivalTableau, Fin.cast_cast] at hs
    exact hs
  · rintro ⟨hcard, hsub⟩
    refine ⟨(card_arrivalDiagram A).trans hcard.symm, fun s ↦ ?_⟩
    rw [subdiagramAt_arrivalTableau, Fin.cast_cast]
    exact hsub s

/-- If `A` resolves to `T` of shape `μ`, then `arrivalDiagram A = μ`. -/
theorem arrivalDiagram_eq_of_resolvesTo {n k : ℕ} {A : Fin n → Fin k} {μ : YoungDiagram}
    {T : StandardYoungTableau μ} (h : ArrivalResolvesTo A T) :
    arrivalDiagram A = μ :=
  congrArg Sigma.fst h

/-- If `A` resolves to `T` of shape `μ`, then `arrivalEndState A i = μ.rowLen i.val` for every
lane `i : Fin k`. -/
theorem arrivalEndState_eq_of_resolvesTo {n k : ℕ} {A : Fin n → Fin k} {μ : YoungDiagram}
    {T : StandardYoungTableau μ} (h : ArrivalResolvesTo A T) (i : Fin k) :
    arrivalEndState A i = μ.rowLen i.val := by
  rw [← rowLen_arrivalDiagram A i, arrivalDiagram_eq_of_resolvesTo h]

/-- The finite set of `k`-lane arrival sequences of length `μ.card` resolving to `T`. -/
noncomputable def arrivalFiber (k : ℕ) {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    Finset (Fin μ.card → Fin k) := by
  classical
  exact Finset.univ.filter fun A ↦ ArrivalResolvesTo A T

@[simp]
theorem mem_arrivalFiber {k : ℕ} {μ : YoungDiagram} {T : StandardYoungTableau μ}
    {A : Fin μ.card → Fin k} :
    A ∈ arrivalFiber k T ↔ ArrivalResolvesTo A T := by
  classical
  simp only [arrivalFiber, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Multiplicity `#A(T)`**: the number of `k`-lane arrival sequences resolving to `T`. -/
noncomputable def arrivalCount (k : ℕ) {μ : YoungDiagram} (T : StandardYoungTableau μ) : ℕ :=
  (arrivalFiber k T).card

theorem arrivalCount_def (k : ℕ) {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    arrivalCount k T = (arrivalFiber k T).card :=
  rfl

@[simp]
theorem arrivalCount_bot (k : ℕ) (T : StandardYoungTableau ⊥) :
    arrivalCount k T = 1 := by
  have hcard0 : (⊥ : YoungDiagram).card = 0 := rfl
  have huniq : arrivalFiber k T = Finset.univ := by
    ext A
    rw [mem_arrivalFiber]
    simp only [Finset.mem_univ, iff_true]
    rw [arrivalResolvesTo_iff_subdiagramAt]
    refine ⟨hcard0, fun s ↦ ?_⟩
    have hs0 : s = 0 := Fin.ext (Nat.lt_one_iff.mp s.isLt)
    subst hs0
    simp only [Fin.cast_zero, arrivalDiagramAt_zero, StandardYoungTableau.subdiagramAt_zero]
  simp only [arrivalCount_def, huniq, Finset.card_univ, Fintype.card_fun, hcard0,
    Fintype.card_fin, pow_zero]

/-! ### Bounce Factor `β(c)`, Corner Deletion Recurrence, and Product Formula -/

/-- **Cell bounce factor `β(c)`**: for a cell `c = (i, j)` in a standard
Young tableau `T` with `k` available lanes, `bounceFactor k T c` equals `k - i` in the first column
(`j = 0`, 1-indexed `j = 1`) and, for `j > 0` (1-indexed `j > 1`), counts the cells
`c' = (i', j - 1)` in the preceding column weakly below row `i` whose entry in `T` is strictly
smaller than `T[c]`. -/
def bounceFactor (k : ℕ) {μ : YoungDiagram} (T : StandardYoungTableau μ) (c : ℕ × ℕ) : ℕ :=
  if c.2 = 0 then
    k - c.1
  else if hc : c ∈ μ then
    (μ.cells.filter fun c' ↦
      c'.2 = c.2 - 1 ∧ c.1 ≤ c'.1 ∧
        ∃ hc' : c' ∈ μ, T ⟨c', hc'⟩ < T ⟨c, hc⟩).card
  else
    0

@[simp]
theorem bounceFactor_col_zero (k : ℕ) {μ : YoungDiagram} (T : StandardYoungTableau μ) (i : ℕ) :
    bounceFactor k T (i, 0) = k - i := by
  simp only [bounceFactor, ↓reduceIte]

/-- Evaluation of `bounceFactor` outside column `0` on a cell `(i, j) ∈ μ`. -/
theorem bounceFactor_col_pos (k : ℕ) {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {i j : ℕ} (hj : 0 < j) (hc : (i, j) ∈ μ) :
    bounceFactor k T (i, j) =
      (μ.cells.filter fun c' ↦
        c'.2 = j - 1 ∧ i ≤ c'.1 ∧
          ∃ hc' : c' ∈ μ, T ⟨c', hc'⟩ < T ⟨(i, j), hc⟩).card := by
  have hj0 : (i, j).2 ≠ 0 := Nat.ne_of_gt hj
  simp only [bounceFactor, hj0, ↓reduceIte, hc, dite_true]

/-- Restricting a tableau `T` by deleting its largest entry `c = T.maxCell hμ` preserves all prefix
subdiagrams `subdiagramAt` up to `μ.card - 1`. -/
theorem subdiagramAt_restrict_maxCell {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) (s : Fin ((μ.erase (T.maxCell hμ)).card + 1)) :
    let hc := T.isCorner_maxCell hμ
    (T.restrict hc (T.apply_maxCell hμ)).subdiagramAt s =
      T.subdiagramAt (s.cast hc.card_erase).castSucc := by
  intro hc
  ext d
  simp only [YoungDiagram.mem_cells, StandardYoungTableau.mem_subdiagramAt,
    Fin.val_castSucc, Fin.val_cast]
  have hcard := hc.card_erase
  have hmax := T.apply_maxCell hμ
  constructor
  · rintro ⟨hd', hlt⟩
    rw [StandardYoungTableau.restrict_apply_val] at hlt
    exact ⟨YoungDiagram.mem_of_mem_erase hd', hlt⟩
  · rintro ⟨hd, hlt⟩
    have hs_le : s.val ≤ (μ.erase (T.maxCell hμ)).card := Nat.lt_succ_iff.mp s.isLt
    have hne : d ≠ T.maxCell hμ := by
      intro heq
      subst heq
      omega
    have hd' : d ∈ μ.erase (T.maxCell hμ) := hc.mem_erase_iff.mpr ⟨hd, hne⟩
    refine ⟨hd', ?_⟩
    rw [StandardYoungTableau.restrict_apply_val]
    exact hlt

/-- Deleting the maximum cell `c = T.maxCell hμ` leaves `bounceFactor k T d` unchanged on all
remaining cells `d ∈ μ.erase c`. -/
theorem bounceFactor_restrict_eq {k : ℕ} {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) {d : ℕ × ℕ} (hd : d ∈ μ.erase (T.maxCell hμ)) :
    let hc := T.isCorner_maxCell hμ
    bounceFactor k (T.restrict hc (T.apply_maxCell hμ)) d = bounceFactor k T d := by
  intro hc
  rcases d with ⟨i, j⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [bounceFactor_col_zero]
  · have hdμ : (i, j) ∈ μ := YoungDiagram.mem_of_mem_erase hd
    rw [bounceFactor_col_pos k _ hj hd, bounceFactor_col_pos k T hj hdμ]
    refine congrArg Finset.card ?_
    ext c'
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Fin.lt_def,
      StandardYoungTableau.restrict_apply_val]
    have hmax := T.apply_maxCell hμ
    constructor
    · rintro ⟨hc'e, hcol, hrow, hc'e2, hlt⟩
      have hc'μ : c' ∈ μ := YoungDiagram.mem_of_mem_erase hc'e
      exact ⟨hc'μ, hcol, hrow, hc'μ, hlt⟩
    · rintro ⟨hc'μ, hcol, hrow, _, hlt⟩
      have hne : c' ≠ T.maxCell hμ := by
        intro heq
        subst heq
        have hlt_card := (T ⟨(i, j), hdμ⟩).isLt
        omega
      have hc'e : c' ∈ μ.erase (T.maxCell hμ) := hc.mem_erase_iff.mpr ⟨hc'μ, hne⟩
      exact ⟨hc'e, hcol, hrow, hc'e, hlt⟩

/-- Valid final-car preferences that extend any arrival sequence in `arrivalFiber k T'` to `T` at
corner `c = T.maxCell hμ`. -/
def validFinalPrefs (k : ℕ) (μ : YoungDiagram) (c : ℕ × ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun p : Fin k ↦ c.1 ≤ p.val ∧ (μ.erase c).rowLen p.val = c.2

@[simp]
theorem mem_validFinalPrefs {k : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ} {p : Fin k} :
    p ∈ validFinalPrefs k μ c ↔ c.1 ≤ p.val ∧ (μ.erase c).rowLen p.val = c.2 := by
  simp only [validFinalPrefs, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Core Combinatorial Count**: for a corner `c = T.maxCell hμ` of `μ`, the number of valid
final-car preferences `validFinalPrefs k μ c` equals `bounceFactor k T c` whenever `(μ.erase c)`
fits in `k` lanes (`(μ.erase c).colLen 0 ≤ k`). -/
theorem card_validFinalPrefs_eq_bounceFactor {k : ℕ} {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) (hrows' : (μ.erase (T.maxCell hμ)).colLen 0 ≤ k) :
    (validFinalPrefs k μ (T.maxCell hμ)).card = bounceFactor k T (T.maxCell hμ) := by
  have hc_orig : μ.IsCorner (T.maxCell hμ) := T.isCorner_maxCell hμ
  have hmax_orig : (T ⟨T.maxCell hμ, hc_orig.mem⟩).val + 1 = μ.card := T.apply_maxCell hμ
  rcases hceq : T.maxCell hμ with ⟨i, j⟩
  have hc : μ.IsCorner (i, j) := hceq ▸ hc_orig
  have hrows_ij : (μ.erase (i, j)).colLen 0 ≤ k := hceq ▸ hrows'
  have hmax : (T ⟨(i, j), hc.mem⟩).val + 1 = μ.card := by
    have hsub : (⟨(i, j), hc.mem⟩ : ↥μ.cells) = ⟨T.maxCell hμ, hc_orig.mem⟩ :=
      Subtype.ext hceq.symm
    rw [hsub]
    exact hmax_orig
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [bounceFactor_col_zero]
    have hbelow : (i + 1, 0) ∉ μ := hc.below_notMem
    have hrow_zero : ∀ r : ℕ, i ≤ r → (μ.erase (i, 0)).rowLen r = 0 := by
      intro r hr
      rw [hc.rowLen_erase]
      by_cases hri : i = r
      · subst hri
        rw [ite_eq_left rfl]
        have hlen := hc.rowLen_eq_snd_add_one
        dsimp only at hlen
        omega
      · rw [ite_eq_right hri]
        have hgt : i + 1 ≤ r := by omega
        by_contra hne
        have hmem0 : (r, 0) ∈ μ :=
          YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
        exact hbelow (μ.up_left_mem hgt le_rfl hmem0)
    have hset :
        validFinalPrefs k μ (i, 0) = Finset.univ.filter fun p : Fin k ↦ i ≤ p.val := by
      ext p
      simp only [mem_validFinalPrefs, Finset.mem_filter, Finset.mem_univ, true_and,
        and_iff_left_iff_imp]
      exact fun hip ↦ hrow_zero p.val hip
    rw [hset]
    have hbij :
        (Finset.univ.filter fun p : Fin k ↦ i ≤ p.val).card = (Finset.Ico i k).card := by
      refine Finset.card_bij (fun p _ ↦ p.val) (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_Ico.mpr ⟨hp, p.isLt⟩
      · obtain ⟨hir, hrk⟩ := Finset.mem_Ico.mp hr
        exact ⟨⟨r, hrk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  · rw [bounceFactor_col_pos k T hj hc.mem]
    refine Finset.card_bij (fun p _ ↦ (p.val, j - 1)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ Fin.ext (Prod.mk.inj h).1) (fun c' hc' ↦ ?_)
    · obtain ⟨hip, hlen⟩ := mem_validFinalPrefs.mp hp
      have hmem_e : (p.val, j - 1) ∈ μ.erase (i, j) := by
        rw [YoungDiagram.mem_iff_lt_rowLen, hlen]
        omega
      have hmem_μ : (p.val, j - 1) ∈ μ := YoungDiagram.mem_of_mem_erase hmem_e
      have hne : (p.val, j - 1) ≠ (i, j) := fun heq ↦ by
        have hsnd := (Prod.mk.inj heq).2
        omega
      have hlt_T : T ⟨(p.val, j - 1), hmem_μ⟩ < T ⟨(i, j), hc.mem⟩ := by
        rw [Fin.lt_def]
        have hlt_card := (T ⟨(p.val, j - 1), hmem_μ⟩).isLt
        rcases Nat.lt_or_eq_of_le (by omega : (T ⟨(p.val, j - 1), hmem_μ⟩).val ≤ μ.card - 1)
          with hlt' | heq'
        · omega
        · exfalso
          have hinj : (⟨(p.val, j - 1), hmem_μ⟩ : ↥μ.cells) = ⟨(i, j), hc.mem⟩ :=
            T.injective (Fin.ext (by omega))
          exact hne (congrArg Subtype.val hinj)
      rw [Finset.mem_filter, YoungDiagram.mem_cells]
      exact ⟨hmem_μ, rfl, hip, hmem_μ, hlt_T⟩
    · simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hc'
      obtain ⟨hc'μ, hc'2, hrow, _, _⟩ := hc'
      rcases c' with ⟨i', j'⟩
      dsimp only at hc'2 hrow
      subst hc'2
      have hne : (i', j - 1) ≠ (i, j) := fun heq ↦ by
        have hsnd := (Prod.mk.inj heq).2
        omega
      have hc'e : (i', j - 1) ∈ μ.erase (i, j) := hc.mem_erase_iff.mpr ⟨hc'μ, hne⟩
      have hi'0 : (i', 0) ∈ μ.erase (i, j) :=
        (μ.erase (i, j)).up_left_mem le_rfl (Nat.zero_le _) hc'e
      have hi'k : i' < k :=
        Nat.lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hi'0) hrows_ij
      have hge_j : j ≤ (μ.erase (i, j)).rowLen i' := by
        have hlt_len := YoungDiagram.mem_iff_lt_rowLen.mp hc'e
        omega
      have hle_j : (μ.erase (i, j)).rowLen i' ≤ j := by
        by_contra hgt
        have hmem_j : (i', j) ∈ μ.erase (i, j) :=
          YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hgt)
        obtain ⟨hmem_jμ, hne_j⟩ := hc.mem_erase_iff.mp hmem_j
        have hgt_i : i + 1 ≤ i' := by
          rcases eq_or_lt_of_le hrow with rfl | hlt_i
          · exact False.elim (hne_j rfl)
          · omega
        exact hc.below_notMem (μ.up_left_mem hgt_i le_rfl hmem_jμ)
      refine ⟨⟨i', hi'k⟩, mem_validFinalPrefs.mpr ⟨hrow, le_antisymm hle_j hge_j⟩, rfl⟩

/-- Stepwise fiber decomposition of `ArrivalResolvesTo` under `Fin.snoc`: an `(n + 1)`-car sequence
`Fin.snoc A' p` resolves to `T` iff `A'` resolves to `T'` (`T` with `maxCell` deleted) and `p`
belongs to `validFinalPrefs k μ (T.maxCell hμ)`. -/
theorem arrivalResolvesTo_snoc_iff {k : ℕ} {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) (A' : Fin (μ.erase (T.maxCell hμ)).card → Fin k) (p : Fin k) :
    let hc := T.isCorner_maxCell hμ
    ArrivalResolvesTo
        (Fin.snoc A' p ∘ Fin.cast hc.card_erase.symm) T ↔
      ArrivalResolvesTo A' (T.restrict hc (T.apply_maxCell hμ)) ∧
        p ∈ validFinalPrefs k μ (T.maxCell hμ) := by
  intro hc
  let c := T.maxCell hμ
  let T' := T.restrict hc (T.apply_maxCell hμ)
  have hcast_snoc :
      ∀ s : Fin ((μ.erase c).card + 2),
        arrivalDiagramAt (Fin.snoc A' p ∘ Fin.cast hc.card_erase.symm)
            (s.cast (congrArg (· + 1) hc.card_erase)) =
          arrivalDiagramAt (Fin.snoc A' p) s := by
    intro s
    have hlen :
        arrivalLengthsAt (Fin.snoc A' p ∘ Fin.cast hc.card_erase.symm)
            (s.cast (congrArg (· + 1) hc.card_erase)) =
          arrivalLengthsAt (Fin.snoc A' p) s := by
      induction s using Fin.induction with
      | zero =>
        rfl
      | succ r ihr =>
        have hr_eq :
            r.succ.cast (congrArg (· + 1) hc.card_erase) = (r.cast hc.card_erase).succ :=
          Fin.ext rfl
        have hrc_eq :
            (r.cast hc.card_erase).castSucc =
              r.castSucc.cast (congrArg (· + 1) hc.card_erase) :=
          Fin.ext rfl
        rw [hr_eq, arrivalLengthsAt_succ, arrivalLengthsAt_succ, hrc_eq, ihr]
        rfl
    ext d
    simp only [arrivalDiagramAt, YoungDiagram.mem_cells, mem_diagramOfVec, hlen]
  rw [arrivalResolvesTo_iff_subdiagramAt, arrivalResolvesTo_iff_subdiagramAt]
  constructor
  · rintro ⟨hw, hsub⟩
    have hA' : ∀ s : Fin ((μ.erase c).card + 1), arrivalDiagramAt A' s = T'.subdiagramAt s := by
      intro s
      rw [subdiagramAt_restrict_maxCell hμ T s]
      have hs := hsub (s.cast hc.card_erase).castSucc
      have hsc :
          ((s.cast hc.card_erase).castSucc).cast (congrArg (· + 1) hw) =
            (s.castSucc).cast (congrArg (· + 1) hc.card_erase) :=
        Fin.ext rfl
      rw [hsc, hcast_snoc] at hs
      rw [← hs, arrivalDiagramAt_snoc_castSucc]
    have hA'_cast :
        ∀ s : Fin ((μ.erase c).card + 1),
          arrivalDiagramAt A' (s.cast (congrArg (· + 1) (rfl : (μ.erase c).card = _))) =
            T'.subdiagramAt s :=
      hA'
    have hresA' : ArrivalResolvesTo A' T' :=
      (arrivalResolvesTo_iff_subdiagramAt A' T').mpr ⟨rfl, hA'_cast⟩
    have hdiagA' : arrivalDiagram A' = μ.erase c := arrivalDiagram_eq_of_resolvesTo hresA'
    have hlast := hsub (Fin.last μ.card)
    have hlastc :
        (Fin.last μ.card).cast (congrArg (· + 1) hw) =
          (Fin.last ((μ.erase c).card + 1)).cast (congrArg (· + 1) hc.card_erase) :=
      Fin.ext hc.card_erase.symm
    rw [hlastc, hcast_snoc, StandardYoungTableau.subdiagramAt_last] at hlast
    change arrivalDiagram (Fin.snoc A' p) = μ at hlast
    obtain ⟨hadd1, hsnoc⟩ := arrivalDiagram_snoc A' p
    rw [hdiagA'] at hadd1 hsnoc
    have hadd_eq :
        (μ.erase c).addCell
            ((arrivalStep (arrivalEndState A') p).val,
              arrivalEndState A' (arrivalStep (arrivalEndState A') p)) =
          (μ.erase c).addCell c :=
      hsnoc.symm.trans (hlast.trans hc.addCell_erase.symm)
    have hc_add : (μ.erase c).IsAddable c := hc.isAddable_erase
    have hcell_eq :
        ((arrivalStep (arrivalEndState A') p).val,
            arrivalEndState A' (arrivalStep (arrivalEndState A') p)) = c := by
      have hmem :
          ((arrivalStep (arrivalEndState A') p).val,
              arrivalEndState A' (arrivalStep (arrivalEndState A') p)) ∈
            (μ.erase c).addCell c := by
        rw [← hadd_eq]
        exact YoungDiagram.mem_addCell_self _ _
      exact (hc_add.mem_addCell_iff.mp hmem).resolve_left hadd1.notMem
    have hfst : (arrivalStep (arrivalEndState A') p).val = c.1 :=
      congrArg Prod.fst hcell_eq
    have hsnd : arrivalEndState A' (arrivalStep (arrivalEndState A') p) = c.2 :=
      congrArg Prod.snd hcell_eq
    refine ⟨⟨rfl, hA'_cast⟩, mem_validFinalPrefs.mpr ?_⟩
    have hip : c.1 ≤ p.val := by
      rw [← hfst]
      exact Fin.le_def.mp (arrivalStep_le (arrivalEndState A') p)
    have hxp : (μ.erase c).rowLen p.val = c.2 := by
      rw [← arrivalEndState_eq_of_resolvesTo hresA' p,
        ← apply_arrivalStep_of_antitone (arrivalEndState_antitone A') p, hsnd]
    exact ⟨hip, hxp⟩
  · rintro ⟨⟨hw', hA'⟩, hp⟩
    have hresA' : ArrivalResolvesTo A' T' :=
      (arrivalResolvesTo_iff_subdiagramAt A' T').mpr ⟨hw', hA'⟩
    have hdiagA' : arrivalDiagram A' = μ.erase c := arrivalDiagram_eq_of_resolvesTo hresA'
    obtain ⟨hip, hxp⟩ := mem_validFinalPrefs.mp hp
    have hc1_lt_k : c.1 < k := Nat.lt_of_le_of_lt hip p.isLt
    have hstep_eq : arrivalStep (arrivalEndState A') p = ⟨c.1, hc1_lt_k⟩ := by
      rw [arrivalStep_eq_iff_of_antitone (arrivalEndState_antitone A')]
      refine ⟨Fin.le_def.mpr hip, ?_, ?_⟩
      · rw [arrivalEndState_eq_of_resolvesTo hresA', arrivalEndState_eq_of_resolvesTo hresA', hxp]
        exact hc.isAddable_erase.snd_eq_rowLen.symm
      · intro l hl
        rw [arrivalEndState_eq_of_resolvesTo hresA', arrivalEndState_eq_of_resolvesTo hresA', hxp]
        have hl_lt : l.val < c.1 := Fin.lt_def.mp hl
        have hmem_l : (l.val, c.2) ∈ μ := μ.up_left_mem hl_lt.le le_rfl hc.mem
        have hne_l : (l.val, c.2) ≠ c := fun heq ↦ by
          have h1 := congrArg Prod.fst heq
          omega
        exact YoungDiagram.mem_iff_lt_rowLen.mp (hc.mem_erase_iff.mpr ⟨hmem_l, hne_l⟩)
    refine ⟨rfl, fun s ↦ ?_⟩
    let s' : Fin ((μ.erase c).card + 2) := s.cast (congrArg (· + 1) hc.card_erase.symm)
    have hs_eq :
        s.cast (congrArg (· + 1) (rfl : μ.card = μ.card)) =
          s'.cast (congrArg (· + 1) hc.card_erase) :=
      Fin.ext rfl
    have hs_back : s'.cast (congrArg (· + 1) hc.card_erase) = s :=
      Fin.ext rfl
    rw [hs_eq, hcast_snoc, ← hs_back]
    refine Fin.lastCases ?_ ?_ s'
    · rw [Fin.cast_last, StandardYoungTableau.subdiagramAt_last]
      change arrivalDiagram (Fin.snoc A' p) = μ
      rw [(arrivalDiagram_snoc A' p).2, hdiagA', hstep_eq,
        arrivalEndState_eq_of_resolvesTo hresA', ← hc.isAddable_erase.snd_eq_rowLen]
      exact hc.addCell_erase
    · intro r
      have hr_id : r.cast (congrArg (· + 1) hw') = r := Fin.ext rfl
      rw [arrivalDiagramAt_snoc_castSucc, ← hr_id, hA' r, subdiagramAt_restrict_maxCell hμ T r]
      exact congrArg T.subdiagramAt (Fin.ext rfl)

/-- Explicit corner-peeling equivalence on arrival sequence fibers: deleting `c = T.maxCell hμ`
factors `arrivalFiber k T` into `arrivalFiber k T' × validFinalPrefs k μ c`. -/
noncomputable def arrivalFiberCornerEquiv (k : ℕ) {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) :
    { A : Fin μ.card → Fin k // ArrivalResolvesTo A T } ≃
      { A' : Fin (μ.erase (T.maxCell hμ)).card → Fin k //
          ArrivalResolvesTo A' (T.restrict (T.isCorner_maxCell hμ) (T.apply_maxCell hμ)) } ×
        { p : Fin k // p ∈ validFinalPrefs k μ (T.maxCell hμ) } := by
  let hc := T.isCorner_maxCell hμ
  let eDom :
      ((Fin (μ.erase (T.maxCell hμ)).card → Fin k) × Fin k) ≃ (Fin μ.card → Fin k) :=
    (Equiv.prodComm _ _).trans
      ((Fin.snocEquiv fun _ ↦ Fin k).trans
        (Equiv.arrowCongr (finCongr hc.card_erase) (Equiv.refl (Fin k))))
  have heDom_apply :
      ∀ (A' : Fin (μ.erase (T.maxCell hμ)).card → Fin k) (p : Fin k),
        eDom (A', p) = Fin.snoc A' p ∘ Fin.cast hc.card_erase.symm := by
    intro A' p
    ext x
    rfl
  refine
    { toFun := fun A ↦
        let pair := eDom.symm A.1
        have hres : ArrivalResolvesTo (eDom pair) T := by
          rw [eDom.apply_symm_apply]
          exact A.2
        have hiff := (arrivalResolvesTo_snoc_iff hμ T pair.1 pair.2).mp (heDom_apply _ _ ▸ hres)
        (⟨pair.1, hiff.1⟩, ⟨pair.2, hiff.2⟩)
      invFun := fun ⟨A', p⟩ ↦
        ⟨eDom (A'.1, p.1),
          heDom_apply A'.1 p.1 ▸ (arrivalResolvesTo_snoc_iff hμ T A'.1 p.1).mpr ⟨A'.2, p.2⟩⟩
      left_inv := fun A ↦ Subtype.ext (eDom.apply_symm_apply A.1)
      right_inv := fun ⟨A', p⟩ ↦ by
        have hsymm : eDom.symm (eDom (A'.1, p.1)) = (A'.1, p.1) :=
          eDom.symm_apply_apply (A'.1, p.1)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hsymm))
          (Subtype.ext (congrArg Prod.snd hsymm)) }

/-- If `μ` has strictly more than `k` nonempty rows, no `k`-lane arrival sequence can resolve to any
standard Young tableau of shape `μ`. -/
theorem arrivalCount_eq_zero_of_lt_colLen_zero {k : ℕ} {μ : YoungDiagram}
    (T : StandardYoungTableau μ) (hgt : k < μ.colLen 0) :
    arrivalCount k T = 0 := by
  rw [arrivalCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hmem
  have hdiag : arrivalDiagram A = μ := arrivalDiagram_eq_of_resolvesTo (mem_arrivalFiber.mp hmem)
  have hle : (arrivalDiagram A).colLen 0 ≤ k := colLen_zero_arrivalDiagram_le A
  rw [hdiag] at hle
  omega

/-- **Corner Deletion Recurrence (`\label{lem:bounce}`, multiplicative form)**: for any nonempty
standard Young tableau `T` of shape `μ`, deleting the largest entry from `c = T.maxCell hμ` to form
`T'` satisfies `#A(T) = β(c) · #A(T')`. -/
theorem arrivalCount_eq_bounceFactor_mul_restrict (k : ℕ) {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) :
    let hc := T.isCorner_maxCell hμ
    arrivalCount k T =
      bounceFactor k T (T.maxCell hμ) *
        arrivalCount k (T.restrict hc (T.apply_maxCell hμ)) := by
  classical
  intro hc
  let c := T.maxCell hμ
  let T' := T.restrict hc (T.apply_maxCell hμ)
  by_cases hrows' : (μ.erase c).colLen 0 ≤ k
  · have hcard_T :
        arrivalCount k T =
          Fintype.card { A : Fin μ.card → Fin k // ArrivalResolvesTo A T } := by
      rw [arrivalCount_def, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact Equiv.subtypeEquivRight fun A ↦ mem_arrivalFiber
    have hcard_T' :
        arrivalCount k T' =
          Fintype.card { A' : Fin (μ.erase c).card → Fin k // ArrivalResolvesTo A' T' } := by
      rw [arrivalCount_def, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact Equiv.subtypeEquivRight fun A' ↦ mem_arrivalFiber
    have hcard_P :
        (validFinalPrefs k μ c).card =
          Fintype.card { p : Fin k // p ∈ validFinalPrefs k μ c } :=
      (Fintype.card_coe (validFinalPrefs k μ c)).symm
    rw [hcard_T, Fintype.card_congr (arrivalFiberCornerEquiv k hμ T), Fintype.card_prod,
      ← hcard_T', ← hcard_P, card_validFinalPrefs_eq_bounceFactor hμ T hrows', mul_comm]
  · have hgt' : k < (μ.erase c).colLen 0 := Nat.lt_of_not_ge hrows'
    have hgt : k < μ.colLen 0 := by
      have hmem : (k, 0) ∈ μ.erase c := YoungDiagram.mem_iff_lt_colLen.mpr hgt'
      exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_of_mem_erase hmem)
    rw [arrivalCount_eq_zero_of_lt_colLen_zero T hgt,
      arrivalCount_eq_zero_of_lt_colLen_zero T' hgt', mul_zero]

/-- **Tableau Enumeration Product Formula**: the number of `k`-lane
arrival sequences resolving to a standard Young tableau `T` of shape `μ` equals the product of
`bounceFactor k T c` over all cells `c ∈ μ`. -/
theorem arrivalCount_eq_prod_bounceFactor (k : ℕ) {μ : YoungDiagram}
    (T : StandardYoungTableau μ) :
    arrivalCount k T = ∏ c ∈ μ.cells, bounceFactor k T c := by
  obtain ⟨n, hn⟩ : ∃ n, μ.card = n := ⟨μ.card, rfl⟩
  induction n generalizing μ with
  | zero =>
    have hempty : μ.cells = ∅ := Finset.card_eq_zero.mp hn
    have hbot : μ = ⊥ := by
      ext c
      rw [hempty, YoungDiagram.cells_bot]
    subst hbot
    rw [arrivalCount_bot, YoungDiagram.cells_bot, Finset.prod_empty]
  | succ m ih =>
    have hμ : 0 < μ.card := by omega
    set c := T.maxCell hμ
    have hc : μ.IsCorner c := T.isCorner_maxCell hμ
    set T' := T.restrict hc (T.apply_maxCell hμ)
    have hcard' : (μ.erase c).card = m := by
      have hce := hc.card_erase
      omega
    rw [arrivalCount_eq_bounceFactor_mul_restrict k hμ T, ih T' hcard']
    have hprod_eq :
        ∏ d ∈ (μ.erase c).cells, bounceFactor k T' d =
          ∏ d ∈ μ.cells.erase c, bounceFactor k T d := by
      rw [hc.cells_erase]
      refine Finset.prod_congr rfl fun d hd ↦ ?_
      have hde : d ∈ μ.erase c := by
        rw [← YoungDiagram.mem_cells, hc.cells_erase]
        exact hd
      exact bounceFactor_restrict_eq hμ T hde
    rw [hprod_eq, Finset.mul_prod_erase μ.cells (bounceFactor k T) hc.mem]

/-- Every cell `c ∈ μ` has `0 < bounceFactor k T c` when `μ` has at most `k` rows. -/
theorem bounceFactor_pos_of_colLen_zero_le {k : ℕ} {μ : YoungDiagram}
    (T : StandardYoungTableau μ) (hrows : μ.colLen 0 ≤ k) {c : ℕ × ℕ} (hc : c ∈ μ) :
    0 < bounceFactor k T c := by
  rcases c with ⟨i, j⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [bounceFactor_col_zero]
    have hi : i < k := Nat.lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hc) hrows
    omega
  · rw [bounceFactor_col_pos k T hj hc, Finset.card_pos]
    have hleft : (i, j - 1) ∈ μ := μ.up_left_mem le_rfl (by omega) hc
    have hlt_T : T ⟨(i, j - 1), hleft⟩ < T ⟨(i, j), hc⟩ :=
      T.row_strict (by omega) hc
    exact ⟨(i, j - 1), Finset.mem_filter.mpr ⟨hleft, rfl, le_rfl, hleft, hlt_T⟩⟩

/-- When `μ` has at most `k` rows, at least one `k`-lane arrival sequence resolves to `T`. -/
theorem arrivalCount_pos_of_colLen_zero_le {k : ℕ} {μ : YoungDiagram}
    (T : StandardYoungTableau μ) (hrows : μ.colLen 0 ≤ k) :
    0 < arrivalCount k T := by
  rw [arrivalCount_eq_prod_bounceFactor]
  exact Finset.prod_pos fun c hc ↦ bounceFactor_pos_of_colLen_zero_le T hrows hc

/-- **Corner Deletion Ratio (`\label{lem:bounce}`, exact quotient form)**: for any nonempty standard
Young tableau `T` with at most `k` rows (`μ.colLen 0 ≤ k`), deleting the largest entry from `c` to
obtain `T'` gives `#A(T) / #A(T') = β(c)`. -/
theorem arrivalCount_div_restrict {k : ℕ} {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) (hrows : μ.colLen 0 ≤ k) :
    let hc := T.isCorner_maxCell hμ
    arrivalCount k T / arrivalCount k (T.restrict hc (T.apply_maxCell hμ)) =
      bounceFactor k T (T.maxCell hμ) := by
  intro hc
  set c := T.maxCell hμ
  set T' := T.restrict hc (T.apply_maxCell hμ)
  have hrows' : (μ.erase c).colLen 0 ≤ k := by
    refine le_trans ?_ hrows
    by_contra hgt
    have hmem : (μ.colLen 0, 0) ∈ μ.erase c :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hgt)
    have hmem_μ : (μ.colLen 0, 0) ∈ μ := YoungDiagram.mem_of_mem_erase hmem
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp hmem_μ)
  have hpos' : 0 < arrivalCount k T' := arrivalCount_pos_of_colLen_zero_le T' hrows'
  rw [arrivalCount_eq_bounceFactor_mul_restrict k hμ T]
  exact Nat.mul_div_left _ hpos'

/-! ### First-Column Falling Factorial and Divisibility (Remark 4) -/

private theorem prod_range_sub_eq_descFactorial (k m : ℕ) :
    ∏ i ∈ Finset.range m, (k - i) = k.descFactorial m := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.descFactorial_zero]
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]

/-- **First-Column Falling Factorial Product (`main.tex:327-330`)**: the product of `β(a)` over all
cells `a` in the first column `μ.col 0` equals the falling factorial `k^{\underline{m}}`, where
`m = μ.colLen 0` is the number of nonempty rows of `T`. -/
theorem prod_firstCol_bounceFactor (k : ℕ) {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    ∏ a ∈ μ.col 0, bounceFactor k T a = k.descFactorial (μ.colLen 0) := by
  rw [YoungDiagram.col_eq_prod, Finset.prod_product]
  simp only [Finset.prod_singleton, bounceFactor_col_zero]
  exact prod_range_sub_eq_descFactorial k (μ.colLen 0)

/-- **Divisibility by `k` (`main.tex:330`)**: for every nonempty standard Young tableau `T`
(`0 < μ.card`), `k` divides `#A(T)`. -/
theorem dvd_arrivalCount (k : ℕ) {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : StandardYoungTableau μ) :
    k ∣ arrivalCount k T := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hμ
  have h00 : (0, 0) ∈ μ.cells :=
    μ.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) hc
  rw [arrivalCount_eq_prod_bounceFactor]
  have hb00 : bounceFactor k T (0, 0) = k := by
    rw [bounceFactor_col_zero, Nat.sub_zero]
  rw [← hb00]
  exact Finset.dvd_prod_of_mem (bounceFactor k T) h00

/-! ### Concrete Verification of Figure 2 (`12131233`) and Example 2 (`shape (3, 1, 1)`) -/

/-- The 8-car 3-lane arrival sequence `12131233` from Figure 2, written
in 0-indexed preferences as `![0, 1, 0, 2, 0, 1, 2, 2]`. -/
def figureBounceSeq : ArrivalSeq 8 3 :=
  ![0, 1, 0, 2, 0, 1, 2, 2]

/-- Car 8 (index `7`) of `12131233` bounces because lanes 2 and 3 are tied at length `2`. -/
theorem isBounce_figureBounceSeq_last :
    IsBounce figureBounceSeq 7 := by
  rw [isBounce_iff, arrivalChosenLane_eq_list]
  decide

/-- Car 8 (index `7`) of `12131233` merges into lane 2 (0-indexed `1`). -/
theorem arrivalChosenLane_figureBounceSeq_last :
    arrivalChosenLane figureBounceSeq 7 = 1 := by
  rw [arrivalChosenLane_eq_list]
  decide

/-- Representative arrival sequence `12131` (0-indexed `![0, 1, 0, 2, 0]`) generating the Example 2
standard Young tableau of shape `(3, 1, 1)`. -/
def exampleShape311Rep : ArrivalSeq 5 3 :=
  ![0, 1, 0, 2, 0]

/-- Underlying Young diagram of shape `(3, 1, 1)` from Example 2 (`main.tex:280-325`). -/
abbrev exampleShape311Diagram : YoungDiagram :=
  arrivalDiagram exampleShape311Rep

/-- The standard Young tableau `{{1, 3, 5}, {2}, {4}}` of shape `(3, 1, 1)` from Example 2
(`main.tex:280-325`). -/
noncomputable def exampleShape311Tableau : StandardYoungTableau exampleShape311Diagram :=
  arrivalTableau exampleShape311Rep

private theorem exampleShape311Diagram_cells :
    exampleShape311Diagram.cells = {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)} := by
  have hend : arrivalEndState exampleShape311Rep = ![3, 1, 1] := by
    ext j
    rw [arrivalEndState_apply_eq_list]
    fin_cases j
    · decide
    · decide
    · decide
  ext ⟨r, s⟩
  simp only [exampleShape311Diagram, arrivalDiagram_def, YoungDiagram.mem_cells, mem_diagramOfVec,
    hend, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨i, rfl, hs⟩
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hs
      change (0 = 0 ∧ s = 0) ∨ (0 = 0 ∧ s = 1) ∨ (0 = 0 ∧ s = 2) ∨ (0 = 1 ∧ s = 0) ∨
        (0 = 2 ∧ s = 0)
      omega
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hs
      change (1 = 0 ∧ s = 0) ∨ (1 = 0 ∧ s = 1) ∨ (1 = 0 ∧ s = 2) ∨ (1 = 1 ∧ s = 0) ∨
        (1 = 2 ∧ s = 0)
      omega
    · have h2 : (![3, 1, 1] : Fin 3 → ℕ) 2 = 1 := rfl
      change s < (![3, 1, 1] : Fin 3 → ℕ) 2 at hs
      rw [h2] at hs
      change (2 = 0 ∧ s = 0) ∨ (2 = 0 ∧ s = 1) ∨ (2 = 0 ∧ s = 2) ∨ (2 = 1 ∧ s = 0) ∨
        (2 = 2 ∧ s = 0)
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, rfl, by decide⟩
    · exact ⟨0, rfl, by decide⟩
    · exact ⟨0, rfl, by decide⟩
    · exact ⟨1, rfl, by decide⟩
    · exact ⟨2, rfl, by decide⟩

private theorem exampleShape311Diagram_subdiagrams (s : Fin 6) :
    arrivalDiagramAt exampleShape311Rep s =
      diagramOfVec
        (fun i : Fin 3 ↦ (arrivalLengthsList exampleShape311Rep s.val).getD i.val 0)
        (by
          intro a b hab
          dsimp only
          rw [getD_arrivalLengthsList exampleShape311Rep s a,
            getD_arrivalLengthsList exampleShape311Rep s b]
          exact arrivalLengthsAt_antitone exampleShape311Rep s hab) := by
  ext c
  simp only [arrivalDiagramAt, YoungDiagram.mem_cells, mem_diagramOfVec,
    getD_arrivalLengthsList]

/-- All five cell bounce factors `β(c)` of the Example 2 `(3, 1, 1)` tableau match
`main.tex:313-315`: `β([1,1]) = 3`, `β([1,2]) = 2`, `β([1,3]) = 1`, `β([2,1]) = 2`, and
`β([3,1]) = 1`. -/
theorem bounceFactor_exampleShape311Tableau :
    bounceFactor 3 exampleShape311Tableau (0, 0) = 3 ∧
      bounceFactor 3 exampleShape311Tableau (0, 1) = 2 ∧
      bounceFactor 3 exampleShape311Tableau (0, 2) = 1 ∧
      bounceFactor 3 exampleShape311Tableau (1, 0) = 2 ∧
      bounceFactor 3 exampleShape311Tableau (2, 0) = 1 := by
  have hmem_cells :
      ∀ x : ℕ × ℕ,
        x ∈ exampleShape311Diagram.cells ↔
          x ∈ ({(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)} : Finset (ℕ × ℕ)) :=
    fun x ↦ by rw [exampleShape311Diagram_cells]
  have hc00 : (0, 0) ∈ exampleShape311Diagram := by
    rw [← YoungDiagram.mem_cells, hmem_cells]
    decide
  have hc01 : (0, 1) ∈ exampleShape311Diagram := by
    rw [← YoungDiagram.mem_cells, hmem_cells]
    decide
  have hc02 : (0, 2) ∈ exampleShape311Diagram := by
    rw [← YoungDiagram.mem_cells, hmem_cells]
    decide
  have hc10 : (1, 0) ∈ exampleShape311Diagram := by
    rw [← YoungDiagram.mem_cells, hmem_cells]
    decide
  have hc20 : (2, 0) ∈ exampleShape311Diagram := by
    rw [← YoungDiagram.mem_cells, hmem_cells]
    decide
  have hval :
      ∀ (c : ℕ × ℕ) (hc : c ∈ exampleShape311Diagram),
        (exampleShape311Tableau ⟨c, hc⟩).val =
          (Finset.univ.filter fun i : Fin 5 ↦
            c ∉ diagramCells fun l : Fin 3 ↦
              (arrivalLengthsList exampleShape311Rep (i.val + 1)).getD l.val 0).card := by
    intro c hc
    have hcard : exampleShape311Diagram.card = 5 := card_arrivalDiagram exampleShape311Rep
    rw [exampleShape311Tableau, arrivalTableau, StandardYoungTableau.equivLatticeChain_symm_apply]
    refine Finset.card_bij (fun i _ ↦ i.cast hcard) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h)) (fun j hj ↦ ?_)
    · have hi' := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem ↦ hi' ?_⟩
      rw [arrivalChain_apply]
      have hsucc_eq :
          i.succ.cast (congrArg (· + 1) hcard) = (i.cast hcard).succ :=
        Fin.ext rfl
      rw [hsucc_eq, exampleShape311Diagram_subdiagrams ((i.cast hcard).succ),
        ← YoungDiagram.mem_cells]
      exact hmem
    · have hj' := (Finset.mem_filter.mp hj).2
      refine ⟨j.cast hcard.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem ↦ hj' ?_⟩,
        Fin.ext rfl⟩
      rw [arrivalChain_apply] at hmem
      have hcast_eq :
          ((j.cast hcard.symm).succ).cast (congrArg (· + 1) hcard) = j.succ :=
        Fin.ext rfl
      rw [hcast_eq, exampleShape311Diagram_subdiagrams j.succ] at hmem
      exact hmem
  have hv00 : (exampleShape311Tableau ⟨(0, 0), hc00⟩).val = 0 := by
    rw [hval (0, 0) hc00]
    decide
  have hv10 : (exampleShape311Tableau ⟨(1, 0), hc10⟩).val = 1 := by
    rw [hval (1, 0) hc10]
    decide
  have hv01 : (exampleShape311Tableau ⟨(0, 1), hc01⟩).val = 2 := by
    rw [hval (0, 1) hc01]
    decide
  have hv20 : (exampleShape311Tableau ⟨(2, 0), hc20⟩).val = 3 := by
    rw [hval (2, 0) hc20]
    decide
  have hv02 : (exampleShape311Tableau ⟨(0, 2), hc02⟩).val = 4 := by
    rw [hval (0, 2) hc02]
    decide
  refine ⟨by simp, ?_, ?_, by simp, by simp⟩
  · rw [bounceFactor_col_pos 3 exampleShape311Tableau Nat.one_pos hc01]
    have hfilt :
        (exampleShape311Diagram.cells.filter fun c' ↦
            c'.2 = 0 ∧ 0 ≤ c'.1 ∧
              ∃ hc' : c' ∈ exampleShape311Diagram,
                exampleShape311Tableau ⟨c', hc'⟩ < exampleShape311Tableau ⟨(0, 1), hc01⟩) =
          {(0, 0), (1, 0)} := by
      ext c'
      rw [Finset.mem_filter, hmem_cells c']
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.lt_def, hv01]
      constructor
      · rintro ⟨hmem, hsnd, _, hc', hlt⟩
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso
          omega
        · exfalso
          omega
        · exact Or.inr rfl
        · exfalso
          have hsub : (⟨(2, 0), hc'⟩ : ↥exampleShape311Diagram.cells) = ⟨(2, 0), hc20⟩ := rfl
          rw [hsub, hv20] at hlt
          omega
      · rintro (rfl | rfl)
        · refine ⟨Or.inl rfl, rfl, Nat.zero_le _, hc00, ?_⟩
          rw [hv00]
          omega
        · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl, Nat.zero_le _, hc10, ?_⟩
          rw [hv10]
          omega
    rw [hfilt]
    decide
  · rw [bounceFactor_col_pos 3 exampleShape311Tableau (by omega) hc02]
    have hfilt :
        (exampleShape311Diagram.cells.filter fun c' ↦
            c'.2 = 1 ∧ 0 ≤ c'.1 ∧
              ∃ hc' : c' ∈ exampleShape311Diagram,
                exampleShape311Tableau ⟨c', hc'⟩ < exampleShape311Tableau ⟨(0, 2), hc02⟩) =
          {(0, 1)} := by
      ext c'
      rw [Finset.mem_filter, hmem_cells c']
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.lt_def, hv02]
      constructor
      · rintro ⟨hmem, hsnd, _, _, _⟩
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · exfalso
          omega
        · rfl
        · exfalso
          omega
        · exfalso
          omega
        · exfalso
          omega
      · rintro rfl
        refine ⟨Or.inr (Or.inl rfl), rfl, Nat.zero_le _, hc01, ?_⟩
        rw [hv01]
        omega
    rw [hfilt]
    decide

/-- Exactly `12` three-lane arrival sequences resolve to `exampleShape311Tableau`
(`#A(T) = 3 · 2 · 1 · 2 · 1 = 12`, `main.tex:319`). -/
theorem arrivalCount_exampleShape311Tableau :
    arrivalCount 3 exampleShape311Tableau = 12 := by
  obtain ⟨h00, h01, h02, h10, h20⟩ := bounceFactor_exampleShape311Tableau
  rw [arrivalCount_eq_prod_bounceFactor, exampleShape311Diagram_cells]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [h00, h01, h02, h10, h20]
  norm_num

/-- The 12 explicit 3-lane arrival sequences listed in `main.tex:320-324` (0-indexed). -/
def exampleShape311Seqs : List (ArrivalSeq 5 3) :=
  [ ![0, 1, 0, 2, 0], ![0, 2, 0, 2, 0], ![0, 1, 1, 2, 0], ![0, 2, 1, 2, 0],
    ![1, 1, 0, 2, 0], ![1, 2, 0, 2, 0], ![1, 1, 1, 2, 0], ![1, 2, 1, 2, 0],
    ![2, 1, 0, 2, 0], ![2, 2, 0, 2, 0], ![2, 1, 1, 2, 0], ![2, 2, 1, 2, 0] ]

/-- The 12 listed arrival sequences in `main.tex:320-324` form the complete set of 3-lane arrival
sequences resolving to `exampleShape311Tableau`. -/
theorem exampleShape311Seqs_complete :
    let hcard : exampleShape311Diagram.card = 5 := card_arrivalDiagram exampleShape311Rep
    (exampleShape311Seqs.map fun A ↦ A ∘ Fin.cast hcard).toFinset =
      arrivalFiber 3 exampleShape311Tableau := by
  classical
  intro hcard
  have hsub :
      (exampleShape311Seqs.map fun A ↦ A ∘ Fin.cast hcard).toFinset ⊆
        arrivalFiber 3 exampleShape311Tableau := by
    intro A' hmem
    simp only [List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨A, hA, rfl⟩ := hmem
    rw [mem_arrivalFiber, arrivalResolvesTo_iff_subdiagramAt]
    refine ⟨rfl, fun s ↦ ?_⟩
    rw [exampleShape311Tableau, subdiagramAt_arrivalTableau]
    have hlist_eq :
        ∀ m : Fin 6, arrivalLengthsList A m.val = arrivalLengthsList exampleShape311Rep m.val := by
      have hA_cases : A ∈ exampleShape311Seqs := hA
      simp only [exampleShape311Seqs, List.mem_cons, List.not_mem_nil, or_false] at hA_cases
      rcases hA_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
    have hlen_eq :
        ∀ l : Fin 3,
          arrivalLengthsAt (A ∘ Fin.cast hcard) s l =
            arrivalLengthsAt exampleShape311Rep (s.cast (congrArg (· + 1) hcard)) l := by
      intro l
      have hsA :
          arrivalLengthsAt (A ∘ Fin.cast hcard) s l =
            arrivalLengthsAt A (s.cast (congrArg (· + 1) hcard)) l := by
        have hstep :
            ∀ r : Fin 6,
              arrivalLengthsAt (A ∘ Fin.cast hcard) (r.cast (congrArg (· + 1) hcard.symm)) =
                arrivalLengthsAt A r := by
          intro r
          induction r using Fin.induction with
          | zero =>
            rfl
          | succ q ihq =>
            have hq_succ :
                q.succ.cast (congrArg (· + 1) hcard.symm) = (q.cast hcard.symm).succ :=
              Fin.ext rfl
            have hq_cs :
                (q.cast hcard.symm).castSucc = q.castSucc.cast (congrArg (· + 1) hcard.symm) :=
              Fin.ext rfl
            rw [hq_succ, arrivalLengthsAt_succ, arrivalLengthsAt_succ, hq_cs, ihq]
            rfl
        have h := congrFun (hstep (s.cast (congrArg (· + 1) hcard))) l
        simpa only [Fin.cast_cast, Fin.cast_eq_self] using h
      rw [hsA, ← getD_arrivalLengthsList, ← getD_arrivalLengthsList,
        hlist_eq (s.cast (congrArg (· + 1) hcard))]
    ext d
    change d ∈ diagramCells (arrivalLengthsAt (A ∘ Fin.cast hcard) s) ↔
      d ∈ diagramCells (arrivalLengthsAt exampleShape311Rep (s.cast (congrArg (· + 1) hcard)))
    simp only [mem_diagramCells, hlen_eq]
  have hnodup_base : exampleShape311Seqs.Nodup := by
    decide
  have hinj : Function.Injective (fun A : ArrivalSeq 5 3 ↦ A ∘ Fin.cast hcard) := by
    intro A₁ A₂ heq
    ext t
    have ht := congrFun heq (t.cast hcard.symm)
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] at ht
    exact congrArg Fin.val ht
  have hnodup : (exampleShape311Seqs.map fun A ↦ A ∘ Fin.cast hcard).Nodup :=
    hnodup_base.map hinj
  have hcard12 :
      (exampleShape311Seqs.map fun A ↦ A ∘ Fin.cast hcard).toFinset.card = 12 := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    rfl
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [← arrivalCount_def, arrivalCount_exampleShape311Tableau, hcard12]

end Papers.arxiv_2607_26334
