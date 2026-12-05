module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Accadia, Danilo Lewański, Sergej
   Monavari, "On the combinatorics of the refined 1-leg DT/PT correspondence", arXiv:2603.29435,
   https://arxiv.org/abs/2603.29435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2603_29435.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tectonic subdivision and tectonic movement

This module formalizes the distinct-part subdivision `S_λ` of `ℝ_{\ge 0}^2`, thin partitions,
and the tectonic movement `Θ_λ` on `ℝ^2` and discrete cells under standard Lean axioms.

## Main declarations

* `distinctParts`, `numDistinctParts`, `boundaryCol`, `boundaryRow`, `tileWidth`, `tileHeight`:
  the `K` distinct positive row lengths, tile widths `x_r`, and tile heights `y_r` from the origin
  outward.
* `plateSetReal`, `closedPlateSetReal`, `plateLatticeCells`, `plateArmLength`, `plateLegLength`,
  `IsThinPartition`: the `(K + 1)^2` rectangles of `S_λ`, thinness, and Figure
  `fig:placeholder` verification.
* `tectonicMoveReal`, `tectonicMoveCells`, `tectonicMoveLit`, `extHookType_tectonicMoveCells`:
  the tectonic movement `Θ_λ`, the swapped literal formula from the source equation together with
  a counterexample on `(15^6, 10^4, 5^3, 3^3)`, and hook-type invariance.

## Source correspondence

* §3.1, Definition `def:thin`, Figure `fig:placeholder`: `distinctParts`, `tileWidth`,
  `tileHeight`, `IsThinPartition`, `figThinExample`, `figNonThinExample`.
* §3.2, `eq:Theta`, `rmk:Theta`, Figure `fig:Theta` (`tecmov.tex`): `tectonicMoveReal`,
  `tectonicMoveCells`, `tectonicMoveLit`, `extHookType_tectonicMoveCells`.

## Formalization Notes

* `def:thin`: the upper bound `n = 1, ..., K` is recorded with the repaired bound
  `n = 1, ..., K - 1` (`n + 1 < numDistinctParts μ`).
* `eq:Theta`: the displayed formula swaps `y_k` and `x_k`; `tectonicMoveLit` witnesses that the
  literal swapped map sends `(15, 0)` outside `ℝ_{\ge 0}^2` on `(15^6, 10^4, 5^3, 3^3)`,
  while `tectonicMoveReal` matches `tecmov.tex` and `prop:123:stella`.
-/

@[expose] public section

namespace Papers.arxiv_2603_29435

/-! ### Distinct parts, tile dimensions, and tectonic plates `S_λ` -/

/-- The strictly decreasing list of distinct positive row lengths of `μ`. -/
def distinctParts (μ : YoungDiagram) : List ℕ := μ.rowLens.dedup

theorem distinctParts_def (μ : YoungDiagram) : distinctParts μ = μ.rowLens.dedup := rfl

/-- The number `K` of distinct positive parts of `μ`. -/
def numDistinctParts (μ : YoungDiagram) : ℕ := (distinctParts μ).length

theorem numDistinctParts_def (μ : YoungDiagram) :
    numDistinctParts μ = (distinctParts μ).length := rfl

/-- The `r`-th distinct positive part `L_r` (`0 ≤ r < K`), in strictly decreasing order. -/
def distinctPart (μ : YoungDiagram) (r : Fin (numDistinctParts μ)) : ℕ := (distinctParts μ)[r.1]

theorem distinctPart_def (μ : YoungDiagram) (r : Fin (numDistinctParts μ)) :
    distinctPart μ r = (distinctParts μ)[r.1] := rfl

theorem mem_distinctParts_iff {μ : YoungDiagram} {l : ℕ} :
    l ∈ distinctParts μ ↔ l ∈ μ.rowLens := List.mem_dedup

theorem pos_of_mem_distinctParts {μ : YoungDiagram} {l : ℕ} (hl : l ∈ distinctParts μ) : 0 < l :=
  μ.pos_of_mem_rowLens l (mem_distinctParts_iff.mp hl)

theorem distinctPart_pos {μ : YoungDiagram} (r : Fin (numDistinctParts μ)) :
    0 < distinctPart μ r := pos_of_mem_distinctParts (List.getElem_mem r.2)

theorem pairwise_gt_distinctParts (μ : YoungDiagram) : (distinctParts μ).Pairwise (· > ·) :=
  ((μ.rowLens_sorted.pairwise.sublist (List.dedup_sublist μ.rowLens)).and
    (List.nodup_iff_pairwise_ne.mp (List.nodup_dedup μ.rowLens))).imp fun h ↦
      lt_of_le_of_ne h.1 h.2.symm

theorem strictAnti_distinctPart (μ : YoungDiagram) : StrictAnti (distinctPart μ) := fun _ _ hr ↦
  (List.pairwise_iff_getElem.mp (pairwise_gt_distinctParts μ)) _ _ _ _ hr

theorem numDistinctParts_eq_zero_iff {μ : YoungDiagram} : numDistinctParts μ = 0 ↔ μ = ⊥ := by
  rw [numDistinctParts, List.length_eq_zero_iff, distinctParts, List.dedup_eq_nil]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [YoungDiagram.rowLens, YoungDiagram.colLen_bot]; rfl⟩
  have hlen : μ.colLen 0 = 0 := by rw [← YoungDiagram.length_rowLens, h, List.length_nil]
  ext ⟨i, j⟩; exact ⟨fun hc ↦ absurd (YoungDiagram.lt_colLen_zero_of_mem hc) (by omega),
    fun hc ↦ absurd hc (YoungDiagram.notMem_bot _)⟩

theorem distinctPart_zero {μ : YoungDiagram} (h : 0 < numDistinctParts μ) :
    distinctPart μ ⟨0, h⟩ = μ.rowLen 0 := by
  have hcol : 0 < μ.colLen 0 := by
    rw [← YoungDiagram.length_rowLens, List.length_pos_iff_ne_nil]
    intro h0; have : numDistinctParts μ = 0 := by simp [numDistinctParts, distinctParts, h0]
    omega
  obtain ⟨r, hr_lt, hr⟩ := List.mem_iff_getElem.mp (show μ.rowLen 0 ∈ distinctParts μ by
    rw [mem_distinctParts_iff, YoungDiagram.rowLens, List.mem_map]
    exact ⟨0, List.mem_range.mpr hcol, rfl⟩)
  have hle₁ : distinctPart μ ⟨0, h⟩ ≤ μ.rowLen 0 := by
    have hmem := mem_distinctParts_iff.mp (List.getElem_mem h)
    rw [YoungDiagram.rowLens, List.mem_map] at hmem; obtain ⟨i, _, _⟩ := hmem
    rw [distinctPart]; dsimp; have := μ.rowLen_anti 0 i (Nat.zero_le i); omega
  have hle₂ : μ.rowLen 0 ≤ distinctPart μ ⟨0, h⟩ := by
    change (distinctParts μ)[r] = μ.rowLen 0 at hr; rw [← hr]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact le_rfl
    · exact (strictAnti_distinctPart μ (show (⟨0, h⟩ : Fin _) < ⟨r, hr_lt⟩ from
        Fin.mk_lt_mk.mpr hrpos)).le
  omega

/-- Horizontal boundary coordinates `X_0 = 0 < X_1 < ... < X_K = μ.rowLen 0`. -/
def boundaryCol (μ : YoungDiagram) (r : ℕ) : ℕ :=
  if hr : 1 ≤ r ∧ r ≤ numDistinctParts μ then
    (distinctParts μ)[numDistinctParts μ - r]'(by unfold numDistinctParts at hr ⊢; omega)
  else 0

@[simp] theorem boundaryCol_zero (μ : YoungDiagram) : boundaryCol μ 0 = 0 := by simp [boundaryCol]

theorem boundaryCol_of_pos_le {μ : YoungDiagram} {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ numDistinctParts μ) : boundaryCol μ r =
      (distinctParts μ)[numDistinctParts μ - r]'(by unfold numDistinctParts at hr2 ⊢; omega) := by
  simp [boundaryCol, hr1, hr2]

theorem boundaryCol_lt_boundaryCol {μ : YoungDiagram} {r₁ r₂ : ℕ} (h12 : r₁ < r₂)
    (hr₂ : r₂ ≤ numDistinctParts μ) : boundaryCol μ r₁ < boundaryCol μ r₂ := by
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr1
  · rw [boundaryCol_zero, boundaryCol_of_pos_le h12 hr₂]
    exact distinctPart_pos ⟨numDistinctParts μ - r₂, by omega⟩
  · rw [boundaryCol_of_pos_le hr1 (h12.le.trans hr₂), boundaryCol_of_pos_le (by omega) hr₂]
    exact strictAnti_distinctPart μ (show (⟨numDistinctParts μ - r₂, by omega⟩ : Fin _) <
      ⟨numDistinctParts μ - r₁, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))

theorem boundaryCol_le_boundaryCol {μ : YoungDiagram} {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂)
    (hr₂ : r₂ ≤ numDistinctParts μ) : boundaryCol μ r₁ ≤ boundaryCol μ r₂ :=
  (eq_or_lt_of_le h12).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (boundaryCol_lt_boundaryCol h hr₂).le

@[simp] theorem boundaryCol_numDistinctParts (μ : YoungDiagram) :
    boundaryCol μ (numDistinctParts μ) = μ.rowLen 0 := by
  rcases Nat.eq_zero_or_pos (numDistinctParts μ) with h0 | hpos
  · rw [h0, boundaryCol_zero]; simp [numDistinctParts_eq_zero_iff.mp h0, YoungDiagram.rowLen_bot]
  · simp only [boundaryCol_of_pos_le hpos le_rfl, Nat.sub_self]; exact distinctPart_zero hpos

/-- The tile widths `x_0, ..., x_{K-1}` from the origin outward. -/
def tileWidth (μ : YoungDiagram) (r : Fin (numDistinctParts μ)) : ℕ :=
  boundaryCol μ (r.1 + 1) - boundaryCol μ r.1

theorem tileWidth_def (μ : YoungDiagram) (r : Fin (numDistinctParts μ)) :
    tileWidth μ r = boundaryCol μ (r.1 + 1) - boundaryCol μ r.1 := rfl

theorem tileWidth_pos {μ : YoungDiagram} (r : Fin (numDistinctParts μ)) : 0 < tileWidth μ r := by
  have hlt := boundaryCol_lt_boundaryCol (Nat.lt_add_one r.1) r.2; rw [tileWidth]; omega

theorem sum_range_tileWidth (μ : YoungDiagram) :
    ∀ m (hm : m ≤ numDistinctParts μ),
      ∑ k : Fin m, tileWidth μ ⟨k.1, lt_of_lt_of_le k.2 hm⟩ = boundaryCol μ m := by
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; have h1 := ih (Nat.le_of_succ_le hm)
    have hle := boundaryCol_le_boundaryCol (Nat.le_add_right m 1) hm
    simp only [Fin.val_castSucc, Fin.val_last, tileWidth] at h1 ⊢; omega

theorem sum_tileWidth (μ : YoungDiagram) :
    ∑ r : Fin (numDistinctParts μ), tileWidth μ r = μ.rowLen 0 := by
  simpa [boundaryCol_numDistinctParts] using sum_range_tileWidth μ (numDistinctParts μ) le_rfl

/-- The tile heights `y_0, ..., y_{K-1}` from the origin outward: multiplicity of `L_r`. -/
def tileHeight (μ : YoungDiagram) (r : Fin (numDistinctParts μ)) : ℕ :=
  μ.rowLens.count (distinctPart μ r)

theorem tileHeight_def (μ : YoungDiagram) (r : Fin (numDistinctParts μ)) :
    tileHeight μ r = μ.rowLens.count (distinctPart μ r) := rfl

theorem tileHeight_pos {μ : YoungDiagram} (r : Fin (numDistinctParts μ)) : 0 < tileHeight μ r := by
  rw [tileHeight, List.count_pos_iff]; exact mem_distinctParts_iff.mp (List.getElem_mem r.2)

private theorem tileHeight_eq_card_filter (μ : YoungDiagram) (r : Fin (numDistinctParts μ)) :
    tileHeight μ r =
      ((Finset.range (μ.colLen 0)).filter fun i ↦ μ.rowLen i = distinctPart μ r).card := by
  rw [tileHeight, YoungDiagram.rowLens, List.count_eq_length_filter, List.filter_map,
    List.length_map, eq_comm, Finset.card_def, Finset.filter_val, Finset.range_val,
    ← Multiset.coe_range, Multiset.filter_coe, Multiset.coe_card]; congr 2

/-- Vertical boundary coordinates `Y_0 = 0 < Y_1 < ... < Y_K = μ.colLen 0`. -/
def boundaryRow (μ : YoungDiagram) (r : ℕ) : ℕ :=
  ∑ k : Fin (numDistinctParts μ), if k.1 < r then tileHeight μ k else 0

@[simp] theorem boundaryRow_zero (μ : YoungDiagram) : boundaryRow μ 0 = 0 := by simp [boundaryRow]

theorem boundaryRow_succ {μ : YoungDiagram} {r : ℕ} (hr : r < numDistinctParts μ) :
    boundaryRow μ (r + 1) = boundaryRow μ r + tileHeight μ ⟨r, hr⟩ := by
  simp only [boundaryRow]
  have hterm : ∀ k : Fin (numDistinctParts μ), (if k.1 < r + 1 then tileHeight μ k else 0) =
      (if k.1 < r then tileHeight μ k else 0) + (if k = ⟨r, hr⟩ then tileHeight μ k else 0) := by
    intro k; by_cases h1 : k.1 < r
    · have : k ≠ ⟨r, hr⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, show k.1 < r + 1 by omega, this]
    · by_cases h2 : k = ⟨r, hr⟩
      · subst h2; simp
      · have hne : k.1 ≠ r := fun h ↦ h2 (Fin.ext h); simp [h1, h2, show ¬k.1 < r + 1 by omega]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

theorem boundaryRow_lt_boundaryRow {μ : YoungDiagram} {r₁ r₂ : ℕ} (h12 : r₁ < r₂)
    (hr₂ : r₂ ≤ numDistinctParts μ) : boundaryRow μ r₁ < boundaryRow μ r₂ := by
  induction r₂ with
  | zero => omega
  | succ m ih =>
    have hpos := tileHeight_pos ⟨m, hr₂⟩; rw [boundaryRow_succ hr₂]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h12) with rfl | hlt
    · omega
    · have := ih hlt (Nat.le_of_succ_le hr₂); omega

theorem boundaryRow_le_boundaryRow {μ : YoungDiagram} {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂)
    (hr₂ : r₂ ≤ numDistinctParts μ) : boundaryRow μ r₁ ≤ boundaryRow μ r₂ :=
  (eq_or_lt_of_le h12).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (boundaryRow_lt_boundaryRow h hr₂).le

theorem sum_range_tileHeight (μ : YoungDiagram) :
    ∀ m (hm : m ≤ numDistinctParts μ),
      ∑ k : Fin m, tileHeight μ ⟨k.1, lt_of_lt_of_le k.2 hm⟩ = boundaryRow μ m := by
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, boundaryRow_succ hm]
    simpa using congrArg (· + tileHeight μ ⟨m, hm⟩) (ih (Nat.le_of_succ_le hm))

private theorem rowLen_mem_distinctParts_of_lt {μ : YoungDiagram} {i : ℕ} (hi : i < μ.colLen 0) :
    μ.rowLen i ∈ distinctParts μ := by
  rw [mem_distinctParts_iff, YoungDiagram.rowLens, List.mem_map]
  exact ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem filter_range_eq_range_card {N : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hdown : ∀ a b, a ≤ b → b < N → P b → P a) :
    (Finset.range N).filter P = Finset.range ((Finset.range N).filter P).card := by
  set s := (Finset.range N).filter P
  have hsub : ∀ i ∈ s, i < s.card := fun i hi ↦ by
    have hIic : Finset.Iic i ⊆ s := fun x hx ↦ by
      simp only [s, Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨lt_of_le_of_lt (Finset.mem_Iic.mp hx) hi.1,
        hdown x i (Finset.mem_Iic.mp hx) hi.1 hi.2⟩
    have := Finset.card_le_card hIic; simp only [Nat.card_Iic] at this; omega
  ext i; simp only [Finset.mem_range]; refine ⟨hsub i, fun hi ↦ ?_⟩; by_contra hnot
  have hsub2 : s ⊆ Finset.range i := fun x hx ↦ Finset.mem_range.mpr <| by
    by_contra hxge; apply hnot; simp only [s, Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨lt_of_le_of_lt (by omega) hx.1, hdown i x (by omega) hx.1 hx.2⟩
  have := Finset.card_le_card hsub2; simp only [Finset.card_range] at this; omega

private theorem boundaryRow_eq_card_gt (μ : YoungDiagram) :
    ∀ r, r ≤ numDistinctParts μ → boundaryRow μ r = ((Finset.range (μ.colLen 0)).filter
      fun i ↦ ∀ (hrk : r < numDistinctParts μ), distinctPart μ ⟨r, hrk⟩ < μ.rowLen i).card := by
  intro r hr; induction r with
  | zero =>
    rw [boundaryRow_zero, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hfor; rcases Nat.eq_zero_or_pos (numDistinctParts μ) with h0 | hpos
    · simp [numDistinctParts_eq_zero_iff.mp h0, YoungDiagram.colLen_bot] at hi
    · have hlt := hfor hpos; rw [distinctPart_zero hpos] at hlt
      have := μ.rowLen_anti 0 i (Nat.zero_le i); omega
  | succ m ih =>
    rw [boundaryRow_succ hr, ih (Nat.le_of_succ_le hr), tileHeight_eq_card_filter,
      ← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; constructor
      · rintro (⟨hi, hgt⟩ | ⟨hi, heq⟩)
        · exact ⟨hi, fun _ ↦ (strictAnti_distinctPart μ (Fin.mk_lt_mk.mpr
            (Nat.lt_succ_self m))).trans (hgt hr)⟩
        · exact ⟨hi, fun _ ↦
            heq ▸ strictAnti_distinctPart μ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))⟩
      · rintro ⟨hi, hgt⟩
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (rowLen_mem_distinctParts_of_lt hi)
        change distinctPart μ ⟨k, hk⟩ = μ.rowLen i at hkeq
        have hle : k ≤ m := by
          by_cases hmk : m + 1 < numDistinctParts μ
          · have hlt := hgt hmk; by_contra hnot
            rcases eq_or_lt_of_le (by omega : m + 1 ≤ k) with rfl | hlt'
            · omega
            · have := strictAnti_distinctPart μ
                (show (⟨m + 1, hmk⟩ : Fin _) < ⟨k, hk⟩ from Fin.mk_lt_mk.mpr hlt'); omega
          · unfold numDistinctParts at *; omega
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inr ⟨hi, hkeq.symm⟩
        · exact Or.inl ⟨hi, fun _ ↦ by
            have hlt' := strictAnti_distinctPart μ
              (show (⟨k, hk⟩ : Fin _) < ⟨m, hr⟩ from Fin.mk_lt_mk.mpr hlt)
            change distinctPart μ ⟨m, hr⟩ < distinctPart μ ⟨k, hk⟩ at hlt'; rwa [hkeq] at hlt'⟩
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2; have := h1.2 hr; omega

@[simp] theorem boundaryRow_numDistinctParts (μ : YoungDiagram) :
    boundaryRow μ (numDistinctParts μ) = μ.colLen 0 := by
  rw [boundaryRow_eq_card_gt μ (numDistinctParts μ) le_rfl]; simp

theorem sum_tileHeight (μ : YoungDiagram) :
    ∑ r : Fin (numDistinctParts μ), tileHeight μ r = μ.colLen 0 := by
  simpa [boundaryRow_numDistinctParts] using sum_range_tileHeight μ (numDistinctParts μ) le_rfl

theorem rowLen_eq_distinctPart_iff {μ : YoungDiagram} (r : Fin (numDistinctParts μ)) (b : ℕ) :
    μ.rowLen b = distinctPart μ r ↔ boundaryRow μ r.1 ≤ b ∧ b < boundaryRow μ (r.1 + 1) := by
  have hb : ∀ (k : ℕ) (hk : k ≤ numDistinctParts μ) (c : ℕ), c < boundaryRow μ k ↔
      c < μ.colLen 0 ∧ ∀ (hkk : k < numDistinctParts μ),
        distinctPart μ ⟨k, hkk⟩ < μ.rowLen c := fun k hk c ↦ by
    rw [boundaryRow_eq_card_gt μ k hk, ← Finset.mem_range, ← filter_range_eq_range_card _
      (fun x y hxy _ hy hkk ↦ lt_of_lt_of_le (hy hkk) (μ.rowLen_anti x y hxy))]; simp
  have h1 := hb r.1 r.2.le b; have h2 := hb (r.1 + 1) r.2 b; constructor
  · intro heq
    have hcol : b < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (heq ▸ distinctPart_pos r))
    have hlt : b < boundaryRow μ (r.1 + 1) := by
      rw [h2]; exact ⟨hcol, fun hrk ↦ heq ▸ strictAnti_distinctPart μ
        (show r < ⟨r.1 + 1, hrk⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1))⟩
    have hnlt : ¬b < boundaryRow μ r.1 := by
      rw [h1]; rintro ⟨_, hgt⟩; have hgt' := hgt r.2
      change distinctPart μ r < μ.rowLen b at hgt'; omega
    omega
  · rintro ⟨hle, hlt⟩; rw [h2] at hlt; rcases hlt with ⟨hcol, hgt⟩
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (rowLen_mem_distinctParts_of_lt hcol)
    change distinctPart μ ⟨k, hk⟩ = μ.rowLen b at hkeq
    have hk_le : k ≤ r.1 := by
      by_cases hrk : r.1 + 1 < numDistinctParts μ
      · have := hgt hrk; by_contra hnot
        rcases eq_or_lt_of_le (by omega : r.1 + 1 ≤ k) with rfl | hlt''
        · omega
        · have := strictAnti_distinctPart μ
            (show (⟨r.1 + 1, hrk⟩ : Fin _) < ⟨k, hk⟩ from Fin.mk_lt_mk.mpr hlt''); omega
      · unfold numDistinctParts at *; omega
    have hk_ge : r.1 ≤ k := by
      have hnlt : ¬b < boundaryRow μ r.1 := by omega
      rw [h1] at hnlt; by_contra hnot; apply hnlt; refine ⟨hcol, fun _ ↦ ?_⟩
      have hlt' := strictAnti_distinctPart μ
        (show (⟨k, hk⟩ : Fin _) < r from Fin.mk_lt_mk.mpr (by omega))
      change distinctPart μ r < distinctPart μ ⟨k, hk⟩ at hlt'; rwa [hkeq] at hlt'
    have : k = r.1 := by omega
    subst this; exact hkeq.symm

theorem rowLen_eq_boundaryCol_of_mem_strip {μ : YoungDiagram} (r : Fin (numDistinctParts μ))
    {b : ℕ} (hb1 : boundaryRow μ r.1 ≤ b) (hb2 : b < boundaryRow μ (r.1 + 1)) :
    μ.rowLen b = boundaryCol μ (numDistinctParts μ - r.1) := by
  have h1 := (rowLen_eq_distinctPart_iff r b).mpr ⟨hb1, hb2⟩
  rw [boundaryCol_of_pos_le (by omega) (by omega)]
  simpa [distinctPart, show numDistinctParts μ - (numDistinctParts μ - r.1) = r.1 by omega] using h1

private theorem distinctPart_antimono {μ : YoungDiagram} {i j : ℕ} (hi : i < numDistinctParts μ)
    (hj : j < numDistinctParts μ) (hij : i ≤ j) :
    distinctPart μ ⟨j, hj⟩ ≤ distinctPart μ ⟨i, hi⟩ :=
  (eq_or_lt_of_le hij).elim (fun h ↦ (congrArg (distinctPart μ) (Fin.ext h)).symm.le) fun h ↦
    (strictAnti_distinctPart μ (show (⟨i, hi⟩ : Fin _) < ⟨j, hj⟩ from Fin.mk_lt_mk.mpr h)).le

theorem colLen_eq_boundaryRow_of_mem_strip {μ : YoungDiagram} (r : Fin (numDistinctParts μ))
    {a : ℕ} (ha1 : boundaryCol μ r.1 ≤ a) (ha2 : a < boundaryCol μ (r.1 + 1)) :
    μ.colLen a = boundaryRow μ (numDistinctParts μ - r.1) := by
  have hiff : ∀ b, (b, a) ∈ μ ↔ b < boundaryRow μ (numDistinctParts μ - r.1) := fun b ↦ by
    rw [YoungDiagram.mem_iff_lt_rowLen]; constructor
    · intro hlt
      obtain ⟨s, hs, hseq⟩ := List.mem_iff_getElem.mp (rowLen_mem_distinctParts_of_lt
        (YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)))
      change distinctPart μ ⟨s, hs⟩ = μ.rowLen b at hseq
      have hslt : s < numDistinctParts μ - r.1 := by
        by_contra hnot; have hr0 : 1 ≤ r.1 := by by_contra hr0; unfold numDistinctParts at *; omega
        have h1 := distinctPart_antimono (by omega : numDistinctParts μ - r.1 < numDistinctParts μ)
          hs (by omega)
        have hbc : distinctPart μ ⟨numDistinctParts μ - r.1, by omega⟩ = boundaryCol μ r.1 := by
          rw [boundaryCol_of_pos_le hr0 r.2.le]; rfl
        rw [hseq, hbc] at h1; omega
      exact ((rowLen_eq_distinctPart_iff ⟨s, hs⟩ b).mp hseq.symm).2.trans_le
        (boundaryRow_le_boundaryRow hslt (by omega))
    · intro hlt
      have hcol := hlt.trans_le ((boundaryRow_le_boundaryRow (by omega) le_rfl).trans_eq
        (boundaryRow_numDistinctParts μ))
      obtain ⟨s, hs, hseq⟩ := List.mem_iff_getElem.mp (rowLen_mem_distinctParts_of_lt hcol)
      change distinctPart μ ⟨s, hs⟩ = μ.rowLen b at hseq
      have hrb := (rowLen_eq_distinctPart_iff ⟨s, hs⟩ b).mp hseq.symm
      have hslt : s < numDistinctParts μ - r.1 := by
        by_contra hnot
        have hle := boundaryRow_le_boundaryRow (by omega : numDistinctParts μ - r.1 ≤ s) hs.le
        change boundaryRow μ (numDistinctParts μ - r.1) ≤
          boundaryRow μ (⟨s, hs⟩ : Fin (numDistinctParts μ)).1 at hle; omega
      have hbc : boundaryCol μ (r.1 + 1) ≤ distinctPart μ ⟨s, hs⟩ := by
        have hbc_eq : boundaryCol μ (r.1 + 1) =
            distinctPart μ ⟨numDistinctParts μ - 1 - r.1, by omega⟩ := by
          simp only [boundaryCol_of_pos_le (by omega : 1 ≤ r.1 + 1) r.2, distinctPart]
          congr 1; unfold numDistinctParts; omega
        rw [hbc_eq]; exact distinctPart_antimono hs (by omega) (by omega)
      rw [← hseq]; omega
  rw [YoungDiagram.colLen, Nat.find_eq_iff]
  refine ⟨fun hmem ↦ absurd ((hiff _).mp hmem) (lt_irrefl _), fun n hn ↦ ?_⟩
  simp only [YoungDiagram.mem_cells, not_not]; exact (hiff n).mpr hn

/-! ### Subdivision `S_λ`, plate sets, lattice cells, arm/leg lengths, and thinness -/

/-- Horizontal or vertical 1D interval for the `i`-th strip (`0 ≤ i ≤ K`), half-open for
`i < K` and semi-infinite `[bd K, ∞)` for `i = K`. -/
def stripIntervalReal (bd : ℕ → ℕ) (K : ℕ) (i : Fin (K + 1)) : Set ℝ :=
  if i.1 < K then Set.Ico (bd i.1 : ℝ) (bd (i.1 + 1) : ℝ) else Set.Ici (bd K : ℝ)

theorem stripIntervalReal_def (bd : ℕ → ℕ) (K : ℕ) (i : Fin (K + 1)) :
    stripIntervalReal bd K i =
      if i.1 < K then Set.Ico (bd i.1 : ℝ) (bd (i.1 + 1) : ℝ) else Set.Ici (bd K : ℝ) := rfl

theorem mem_stripIntervalReal {bd : ℕ → ℕ} {K : ℕ} {i : Fin (K + 1)} {x : ℝ} :
    x ∈ stripIntervalReal bd K i ↔ (bd i.1 : ℝ) ≤ x ∧ (i.1 < K → x < bd (i.1 + 1)) := by
  simp only [stripIntervalReal]; split_ifs with hi
  · simp only [Set.mem_Ico]; exact ⟨fun h ↦ ⟨h.1, fun _ ↦ h.2⟩, fun h ↦ ⟨h.1, h.2 hi⟩⟩
  · have hK : i.1 = K := by omega
    rw [Set.mem_Ici, hK]; exact ⟨fun h ↦ ⟨h, fun h' ↦ absurd h' (by omega)⟩, fun h ↦ h.1⟩

/-- Closed 1D interval for the `i`-th strip (`0 ≤ i ≤ K`). -/
def closedStripIntervalReal (bd : ℕ → ℕ) (K : ℕ) (i : Fin (K + 1)) : Set ℝ :=
  if i.1 < K then Set.Icc (bd i.1 : ℝ) (bd (i.1 + 1) : ℝ) else Set.Ici (bd K : ℝ)

/-- Half-open rectangle `R_{i, j} ⊆ ℝ_{\ge 0}^2` in `(horizontal a, vertical b)` coords. -/
def plateSetReal (μ : YoungDiagram) (i j : Fin (numDistinctParts μ + 1)) : Set (ℝ × ℝ) :=
  stripIntervalReal (boundaryCol μ) (numDistinctParts μ) i ×ˢ
    stripIntervalReal (boundaryRow μ) (numDistinctParts μ) j

theorem plateSetReal_def (μ : YoungDiagram) (i j : Fin (numDistinctParts μ + 1)) :
    plateSetReal μ i j =
      stripIntervalReal (boundaryCol μ) (numDistinctParts μ) i ×ˢ
        stripIntervalReal (boundaryRow μ) (numDistinctParts μ) j := rfl

/-- Closed rectangle `R_{i, j} ⊆ ℝ_{\ge 0}^2` (including shared boundaries). -/
def closedPlateSetReal (μ : YoungDiagram) (i j : Fin (numDistinctParts μ + 1)) : Set (ℝ × ℝ) :=
  closedStripIntervalReal (boundaryCol μ) (numDistinctParts μ) i ×ˢ
    closedStripIntervalReal (boundaryRow μ) (numDistinctParts μ) j

theorem plateSetReal_subset_closedPlateSetReal (μ : YoungDiagram)
    (i j : Fin (numDistinctParts μ + 1)) : plateSetReal μ i j ⊆ closedPlateSetReal μ i j := by
  refine Set.prod_mono ?_ ?_ <;>
  · intro x hx; simp only [stripIntervalReal, closedStripIntervalReal] at hx ⊢
    split_ifs at hx ⊢ <;> [exact Set.Ico_subset_Icc_self hx; exact hx]

/-- The lattice cells `(row, col) = (b, a)` of `ℕ × ℕ` belonging to plate `(i, j)`. -/
def plateLatticeCells (μ : YoungDiagram) (i j : Fin (numDistinctParts μ + 1)) : Set (ℕ × ℕ) :=
  {c : ℕ × ℕ | ((c.2 : ℝ), (c.1 : ℝ)) ∈ plateSetReal μ i j}

theorem plateLatticeCells_def (μ : YoungDiagram) (i j : Fin (numDistinctParts μ + 1)) :
    plateLatticeCells μ i j = {c : ℕ × ℕ | ((c.2 : ℝ), (c.1 : ℝ)) ∈ plateSetReal μ i j} := rfl

@[simp, grind =]
theorem mem_plateLatticeCells_iff_mem_plateSetReal {μ : YoungDiagram}
    {i j : Fin (numDistinctParts μ + 1)} {c : ℕ × ℕ} :
    c ∈ plateLatticeCells μ i j ↔ ((c.2 : ℝ), (c.1 : ℝ)) ∈ plateSetReal μ i j := Iff.rfl

theorem mem_plateLatticeCells {μ : YoungDiagram} {i j : Fin (numDistinctParts μ + 1)}
    {c : ℕ × ℕ} :
    c ∈ plateLatticeCells μ i j ↔
      boundaryCol μ i.1 ≤ c.2 ∧ (i.1 < numDistinctParts μ → c.2 < boundaryCol μ (i.1 + 1)) ∧
      boundaryRow μ j.1 ≤ c.1 ∧ (j.1 < numDistinctParts μ → c.1 < boundaryRow μ (j.1 + 1)) := by
  simp only [plateLatticeCells, Set.mem_ofPred_eq, plateSetReal, Set.mem_prod,
    mem_stripIntervalReal, Nat.cast_le, Nat.cast_lt]; tauto

/-- Strip index in `Fin (K + 1)` of a nonnegative real coordinate relative to `bd`. -/
noncomputable def stripIndexReal (bd : ℕ → ℕ) (K : ℕ) (x : ℝ) : Fin (K + 1) :=
  ⟨((Finset.range K).filter fun k ↦ (bd (k + 1) : ℝ) ≤ x).card, Nat.lt_succ_of_le
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range K))⟩

/-- Strip index in `Fin (K + 1)` of a natural coordinate relative to `bd`. -/
def stripIndexNat (bd : ℕ → ℕ) (K : ℕ) (x : ℕ) : Fin (K + 1) :=
  ⟨((Finset.range K).filter fun k ↦ bd (k + 1) ≤ x).card, Nat.lt_succ_of_le
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range K))⟩

private theorem stripIndexReal_eq_iff {bd : ℕ → ℕ} {K : ℕ} (h0 : bd 0 = 0)
    (hmono : ∀ r₁ r₂, r₁ < r₂ → r₂ ≤ K → bd r₁ < bd r₂) {x : ℝ} (hx : 0 ≤ x)
    (i : Fin (K + 1)) : stripIndexReal bd K x = i ↔ x ∈ stripIntervalReal bd K i := by
  set s := (Finset.range K).filter fun k ↦ (bd (k + 1) : ℝ) ≤ x
  have hs_eq : s = Finset.range s.card :=
    filter_range_eq_range_card _ fun a b hab hbK hb ↦ (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ hb)
      fun hlt ↦ le_trans (Nat.cast_le.mpr (hmono (a + 1) (b + 1) (by omega) hbK).le) hb
  have hmem : ∀ k < K, (bd (k + 1) : ℝ) ≤ x ↔ k < s.card := fun k hk ↦ by
    have : k ∈ s ↔ k ∈ Finset.range s.card := by rw [← hs_eq]
    simpa [s, Finset.mem_filter, Finset.mem_range, hk] using this
  have hmem_s : x ∈ stripIntervalReal bd K (stripIndexReal bd K x) := by
    rw [mem_stripIntervalReal]; constructor
    · change (bd s.card : ℝ) ≤ x; rcases Nat.eq_zero_or_pos s.card with hcard | hcard
      · rw [hcard, h0]; simpa using hx
      · have hs_le : s.card ≤ K :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range K)
        have h' := (hmem (s.card - 1) (by omega)).mpr (by omega)
        rwa [Nat.sub_add_cancel hcard] at h'
    · intro hlt; change x < (bd (s.card + 1) : ℝ)
      exact lt_of_not_ge (mt (hmem s.card hlt).mp (lt_irrefl _))
  have huniq : ∀ i₁ i₂ : Fin (K + 1),
      x ∈ stripIntervalReal bd K i₁ → x ∈ stripIntervalReal bd K i₂ → i₁ = i₂ := by
    intro i₁ i₂ h1 h2; by_contra hne; wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂
    · exact this i₂ i₁ h2 h1 (Ne.symm hne) (by omega)
    have hle : bd (i₁.1 + 1) ≤ bd i₂.1 :=
      (eq_or_lt_of_le (by omega : i₁.1 + 1 ≤ i₂.1)).elim (fun h ↦ (congrArg bd h).le)
        fun h ↦ (hmono _ _ h (Nat.le_of_lt_succ i₂.2)).le
    linarith [(mem_stripIntervalReal.mp h1).2 (by omega),
      (mem_stripIntervalReal.mp h2).1, Nat.cast_le (α := ℝ).mpr hle]
  exact ⟨fun h ↦ h ▸ hmem_s, fun hx' ↦ huniq _ i hmem_s hx'⟩

theorem stripIndexNat_eq_stripIndexReal {bd : ℕ → ℕ} {K x : ℕ} :
    stripIndexNat bd K x = stripIndexReal bd K (x : ℝ) := by
  simp [stripIndexNat, stripIndexReal, Nat.cast_le]

theorem mem_plateSetReal_iff_stripIndex {μ : YoungDiagram} {p : ℝ × ℝ}
    (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) (i j : Fin (numDistinctParts μ + 1)) :
    p ∈ plateSetReal μ i j ↔
      stripIndexReal (boundaryCol μ) (numDistinctParts μ) p.1 = i ∧
      stripIndexReal (boundaryRow μ) (numDistinctParts μ) p.2 = j := by
  simp only [plateSetReal, Set.mem_prod]
  rw [stripIndexReal_eq_iff (boundaryCol_zero μ) (fun _ _ ↦ boundaryCol_lt_boundaryCol) hp1 i,
    stripIndexReal_eq_iff (boundaryRow_zero μ) (fun _ _ ↦ boundaryRow_lt_boundaryRow) hp2 j]

theorem mem_plateLatticeCells_iff_stripIndex {μ : YoungDiagram} {c : ℕ × ℕ}
    (i j : Fin (numDistinctParts μ + 1)) :
    c ∈ plateLatticeCells μ i j ↔
      stripIndexNat (boundaryCol μ) (numDistinctParts μ) c.2 = i ∧
      stripIndexNat (boundaryRow μ) (numDistinctParts μ) c.1 = j := by
  rw [plateLatticeCells, Set.mem_ofPred_eq, mem_plateSetReal_iff_stripIndex (Nat.cast_nonneg _)
    (Nat.cast_nonneg _), stripIndexNat_eq_stripIndexReal, stripIndexNat_eq_stripIndexReal]

/-- For a cell `c ∈ plateLatticeCells μ i j`, `c ∈ μ` iff `(i, j)` is a `μ`-tile. -/
theorem mem_youngDiagram_iff_of_mem_plateLatticeCells {μ : YoungDiagram}
    {i j : Fin (numDistinctParts μ + 1)} {c : ℕ × ℕ} (hc : c ∈ plateLatticeCells μ i j) :
    c ∈ μ ↔ i.1 + j.1 < numDistinctParts μ := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := mem_plateLatticeCells.mp hc; rw [YoungDiagram.mem_iff_lt_rowLen]
  by_cases hj : j.1 < numDistinctParts μ
  · rw [rowLen_eq_boundaryCol_of_mem_strip ⟨j.1, hj⟩ hb1 (hb2 hj)]; dsimp only
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ (ha2 (by omega)).trans_le (boundaryCol_le_boundaryCol
      (by omega : i.1 + 1 ≤ numDistinctParts μ - j.1) (by omega))⟩
    by_contra hnot
    have := boundaryCol_le_boundaryCol (by omega : numDistinctParts μ - j.1 ≤ i.1)
      (Nat.le_of_lt_succ i.2); omega
  · have hjK : j.1 = numDistinctParts μ := by omega
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le
      ((boundaryRow_numDistinctParts μ).symm ▸ hjK ▸ hb1)]
    exact iff_of_false (Nat.not_lt_zero _) (by omega)

theorem rowLen_of_mem_plateLatticeCells {μ : YoungDiagram}
    {i j : Fin (numDistinctParts μ + 1)} {c : ℕ × ℕ} (hc : c ∈ plateLatticeCells μ i j) :
    μ.rowLen c.1 = boundaryCol μ (numDistinctParts μ - j.1) := by
  obtain ⟨_, _, hb1, hb2⟩ := mem_plateLatticeCells.mp hc
  by_cases hj : j.1 < numDistinctParts μ
  · exact rowLen_eq_boundaryCol_of_mem_strip ⟨j.1, hj⟩ hb1 (hb2 hj)
  · have hjK : j.1 = numDistinctParts μ := by omega
    rw [hjK, Nat.sub_self, boundaryCol_zero]
    exact YoungDiagram.rowLen_eq_zero_of_colLen_le
      ((boundaryRow_numDistinctParts μ).symm ▸ hjK ▸ hb1)

theorem colLen_of_mem_plateLatticeCells {μ : YoungDiagram}
    {i j : Fin (numDistinctParts μ + 1)} {c : ℕ × ℕ} (hc : c ∈ plateLatticeCells μ i j) :
    μ.colLen c.2 = boundaryRow μ (numDistinctParts μ - i.1) := by
  obtain ⟨ha1, ha2, _, _⟩ := mem_plateLatticeCells.mp hc
  by_cases hi : i.1 < numDistinctParts μ
  · exact colLen_eq_boundaryRow_of_mem_strip ⟨i.1, hi⟩ ha1 (ha2 hi)
  · have hiK : i.1 = numDistinctParts μ := by omega
    rw [hiK, Nat.sub_self, boundaryRow_zero]; by_contra hne
    have hrow := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
    have := (boundaryCol_numDistinctParts μ).symm ▸ hiK ▸ ha1; omega

/-- The real Young diagram `Y_μ ⊆ ℝ_{\ge 0}^2` of unit squares `[c.2, c.2+1) × [c.1, c.1+1)`. -/
def youngDiagramReal (μ : YoungDiagram) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (Nat.floor p.2, Nat.floor p.1) ∈ μ}

theorem mem_youngDiagramReal_iff_of_mem_plateSetReal {μ : YoungDiagram}
    {i j : Fin (numDistinctParts μ + 1)} {p : ℝ × ℝ} (hp : p ∈ plateSetReal μ i j) :
    p ∈ youngDiagramReal μ ↔ i.1 + j.1 < numDistinctParts μ := by
  obtain ⟨hx1, hx2⟩ := mem_stripIntervalReal.mp hp.1
  obtain ⟨hy1, hy2⟩ := mem_stripIntervalReal.mp hp.2
  have h1 : 0 ≤ p.1 := le_trans (Nat.cast_nonneg _) hx1
  have h2 : 0 ≤ p.2 := le_trans (Nat.cast_nonneg _) hy1
  simp only [youngDiagramReal, Set.mem_ofPred_eq, h1, h2, true_and]
  exact mem_youngDiagram_iff_of_mem_plateLatticeCells (mem_plateLatticeCells.mpr
    ⟨Nat.le_floor hx1, fun hi ↦ (Nat.floor_lt h1).mpr (hx2 hi),
      Nat.le_floor hy1, fun hj ↦ (Nat.floor_lt h2).mpr (hy2 hj)⟩)

/-- Total number of rectangles in `S_μ` is `(K + 1)^2`. -/
theorem card_plates_total (μ : YoungDiagram) :
    (Finset.univ : Finset (Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1))).card =
      (numDistinctParts μ + 1) ^ 2 := by simp [sq]

/-- Number of `μ`-tiles (`i + j < K`) is `binom(K + 1, 2)`. -/
theorem card_tiles (μ : YoungDiagram) :
    ((Finset.univ : Finset (Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1))).filter
      fun p ↦ p.1.1 + p.2.1 < numDistinctParts μ).card =
        Nat.choose (numDistinctParts μ + 1) 2 := by
  set K := numDistinctParts μ; rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin (K + 1),
      (∑ j : Fin (K + 1), if i.1 + j.1 < K then 1 else 0) = K - i.1 := fun i ↦ by
    have heq : (Finset.univ.filter fun j : Fin (K + 1) ↦ i.1 + j.1 < K) =
        Finset.univ.filter fun j : Fin (K + 1) ↦ j.1 < K - i.1 := by ext j; simp; omega
    rw [← Finset.card_filter, heq]
    have hbij : (Finset.univ.filter fun j : Fin (K + 1) ↦ j.1 < K - i.1).card =
        (Finset.range (K - i.1)).card :=
      Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ by simpa using hj)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun b hb ↦ ⟨⟨b, by simp at hb; omega⟩, by simpa using hb, rfl⟩)
    rw [hbij, Finset.card_range]
  simp_rw [hrow]; induction K with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub, ih, Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]

/-- Number of finite tectonic plates (`K ≤ i + j`, `i < K`, `j < K`) is `binom(K, 2)`. -/
theorem card_finiteTectonicPlates (μ : YoungDiagram) :
    ((Finset.univ : Finset (Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1))).filter
      fun p ↦ numDistinctParts μ ≤ p.1.1 + p.2.1 ∧
        p.1.1 < numDistinctParts μ ∧ p.2.1 < numDistinctParts μ).card =
          Nat.choose (numDistinctParts μ) 2 := by
  set K := numDistinctParts μ; rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin (K + 1),
      (∑ j : Fin (K + 1), if K ≤ i.1 + j.1 ∧ i.1 < K ∧ j.1 < K then 1 else 0) =
        if i.1 < K then i.1 else 0 := fun i ↦ by
    split_ifs with hi
    · rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter fun j : Fin (K + 1) ↦
          K ≤ i.1 + j.1 ∧ i.1 < K ∧ j.1 < K).card = (Finset.Ico (K - i.1) K).card :=
        Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢; omega)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun b hb ↦ by
            simp only [Finset.mem_Ico] at hb; exact ⟨⟨b, by omega⟩, by simp; omega, rfl⟩)
      rw [hbij, Nat.card_Ico]; omega
    · simp [hi]
  simp_rw [hrow]; rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
  have hsum : (∑ i : Fin K, if i.1 < K then i.1 else 0) = ∑ i ∈ Finset.range K, i := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  rw [hsum, Finset.sum_range_id, Nat.choose_two_right]

/-- Number of semi-infinite tectonic plates (`i = K ∨ j = K`) is `2 * K + 1`. -/
theorem card_semiInfiniteTectonicPlates (μ : YoungDiagram) :
    ((Finset.univ : Finset (Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1))).filter
      fun p ↦ p.1.1 = numDistinctParts μ ∨ p.2.1 = numDistinctParts μ).card =
        2 * numDistinctParts μ + 1 := by
  set K := numDistinctParts μ; rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin (K + 1),
      (∑ j : Fin (K + 1), if i.1 = K ∨ j.1 = K then 1 else 0) =
        if i.1 = K then K + 1 else 1 := fun i ↦ by
    split_ifs with hi
    · simp [hi]
    · simp only [hi, false_or, ← Finset.card_filter]
      have : Finset.univ.filter (fun j : Fin (K + 1) ↦ j.1 = K) = {⟨K, Nat.lt_succ_self K⟩} := by
        ext j; simp [Fin.ext_iff]
      rw [this, Finset.card_singleton]
  simp_rw [hrow]; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte]
  have hsum : (∑ i : Fin K, if i.1 = K then K + 1 else 1) = K := by
    rw [show (∑ i : Fin K, if i.1 = K then K + 1 else 1) = ∑ _i : Fin K, 1 from
      Finset.sum_congr rfl fun i _ ↦ by simp [i.2.ne]]
    simp
  rw [hsum]; omega

/-- Arm length of a tile `(i, j)` (`i + j < K`) or tectonic plate `(i, j)` (`K ≤ i + j`). -/
def plateArmLength (μ : YoungDiagram) (i j : Fin (numDistinctParts μ + 1)) : ℕ :=
  if i.1 + j.1 < numDistinctParts μ then
    boundaryCol μ (numDistinctParts μ - j.1) - boundaryCol μ (i.1 + 1)
  else boundaryCol μ i.1 - boundaryCol μ (numDistinctParts μ - j.1)

/-- Leg length of a tile `(i, j)` (`i + j < K`) or tectonic plate `(i, j)` (`K ≤ i + j`). -/
def plateLegLength (μ : YoungDiagram) (i j : Fin (numDistinctParts μ + 1)) : ℕ :=
  if i.1 + j.1 < numDistinctParts μ then
    boundaryRow μ (numDistinctParts μ - i.1) - boundaryRow μ (j.1 + 1)
  else boundaryRow μ j.1 - boundaryRow μ (numDistinctParts μ - i.1)

theorem armLength_eq_add_plateArmLength {μ : YoungDiagram}
    {i j : Fin (numDistinctParts μ + 1)} (hij : i.1 + j.1 < numDistinctParts μ)
    {c : ℕ × ℕ} (hc : c ∈ plateLatticeCells μ i j) :
    μ.armLength c = (boundaryCol μ (i.1 + 1) - 1 - c.2) + plateArmLength μ i j := by
  have hc_lt := (mem_plateLatticeCells.mp hc).2.1 (by omega)
  have hle := boundaryCol_le_boundaryCol (μ := μ) (by omega : i.1 + 1 ≤ numDistinctParts μ - j.1)
    (Nat.sub_le _ _)
  rw [YoungDiagram.armLength_def, rowLen_of_mem_plateLatticeCells hc, plateArmLength,
    ite_eq_left hij]
  omega

theorem legLength_eq_add_plateLegLength {μ : YoungDiagram}
    {i j : Fin (numDistinctParts μ + 1)} (hij : i.1 + j.1 < numDistinctParts μ)
    {c : ℕ × ℕ} (hc : c ∈ plateLatticeCells μ i j) :
    μ.legLength c = (boundaryRow μ (j.1 + 1) - 1 - c.1) + plateLegLength μ i j := by
  have hc_lt := (mem_plateLatticeCells.mp hc).2.2.2 (by omega)
  have hle := boundaryRow_le_boundaryRow (μ := μ) (by omega : j.1 + 1 ≤ numDistinctParts μ - i.1)
    (Nat.sub_le _ _)
  rw [YoungDiagram.legLength_def, colLen_of_mem_plateLatticeCells hc, plateLegLength,
    ite_eq_left hij]
  omega

theorem extArmLength_eq_add_plateArmLength {μ : YoungDiagram}
    {i j : Fin (numDistinctParts μ + 1)} (hij : numDistinctParts μ ≤ i.1 + j.1)
    {c : ℕ × ℕ} (hc : c ∈ plateLatticeCells μ i j) :
    extArmLength μ c = (c.2 - boundaryCol μ i.1) + plateArmLength μ i j := by
  have hc_ge := (mem_plateLatticeCells.mp hc).1
  have hle := boundaryCol_le_boundaryCol (μ := μ) (by omega : numDistinctParts μ - j.1 ≤ i.1)
    (Nat.le_of_lt_succ i.2)
  rw [extArmLength_eq, rowLen_of_mem_plateLatticeCells hc, plateArmLength,
    ite_eq_right (Nat.not_lt.mpr hij)]
  omega

theorem extLegLength_eq_add_plateLegLength {μ : YoungDiagram}
    {i j : Fin (numDistinctParts μ + 1)} (hij : numDistinctParts μ ≤ i.1 + j.1)
    {c : ℕ × ℕ} (hc : c ∈ plateLatticeCells μ i j) :
    extLegLength μ c = (c.1 - boundaryRow μ j.1) + plateLegLength μ i j := by
  have hc_ge := (mem_plateLatticeCells.mp hc).2.2.1
  have hle := boundaryRow_le_boundaryRow (μ := μ) (by omega : numDistinctParts μ - i.1 ≤ j.1)
    (Nat.le_of_lt_succ j.2)
  rw [extLegLength_eq, colLen_of_mem_plateLatticeCells hc, plateLegLength,
    ite_eq_right (Nat.not_lt.mpr hij)]
  omega

/-- A partition `μ` is *thin* (`def:thin` with repaired bound `n = 1, ..., K - 1`). -/
def IsThinPartition (μ : YoungDiagram) : Prop :=
  ∀ n (hn : n + 1 < numDistinctParts μ),
    (∑ k : Fin (n + 1), tileWidth μ ⟨k.1, lt_trans k.2 hn⟩) ≤ tileWidth μ ⟨n + 1, hn⟩ ∧
    (∑ k : Fin (n + 1), tileHeight μ ⟨k.1, lt_trans k.2 hn⟩) ≤ tileHeight μ ⟨n + 1, hn⟩

theorem isThinPartition_iff_boundary (μ : YoungDiagram) :
    IsThinPartition μ ↔
      ∀ n (hn : n + 1 < numDistinctParts μ),
        boundaryCol μ (n + 1) ≤ tileWidth μ ⟨n + 1, hn⟩ ∧
        boundaryRow μ (n + 1) ≤ tileHeight μ ⟨n + 1, hn⟩ :=
  forall_congr' fun n ↦ forall_congr' fun hn ↦ by
    rw [sum_range_tileWidth μ (n + 1) hn.le, sum_range_tileHeight μ (n + 1) hn.le]

theorem isThinPartition_of_numDistinctParts_le_one {μ : YoungDiagram}
    (h : numDistinctParts μ ≤ 1) : IsThinPartition μ := fun _ hn ↦ absurd hn (by omega)

theorem tileWidth_mono_of_isThin {μ : YoungDiagram} (hμ : IsThinPartition μ)
    {r₁ r₂ : Fin (numDistinctParts μ)} (hr : r₁ ≤ r₂) : tileWidth μ r₁ ≤ tileWidth μ r₂ := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact le_rfl
  · obtain ⟨n, hn⟩ : ∃ n, r₂.1 = n + 1 := ⟨r₂.1 - 1, by omega⟩
    have hnlt : n + 1 < numDistinctParts μ := hn ▸ r₂.2
    have hsum := (hμ n hnlt).1
    have hle : tileWidth μ r₁ ≤ ∑ k : Fin (n + 1), tileWidth μ ⟨k.1, lt_trans k.2 hnlt⟩ :=
      Finset.single_le_sum (f := fun k : Fin (n + 1) ↦ tileWidth μ ⟨k.1, lt_trans k.2 hnlt⟩)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨r₁.1, by omega⟩ : Fin (n + 1)))
    have ht : tileWidth μ ⟨n + 1, hnlt⟩ = tileWidth μ r₂ := congrArg (tileWidth μ) (Fin.ext hn.symm)
    omega

theorem tileHeight_mono_of_isThin {μ : YoungDiagram} (hμ : IsThinPartition μ)
    {r₁ r₂ : Fin (numDistinctParts μ)} (hr : r₁ ≤ r₂) : tileHeight μ r₁ ≤ tileHeight μ r₂ := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact le_rfl
  · obtain ⟨n, hn⟩ : ∃ n, r₂.1 = n + 1 := ⟨r₂.1 - 1, by omega⟩
    have hnlt : n + 1 < numDistinctParts μ := hn ▸ r₂.2
    have hsum := (hμ n hnlt).2
    have hle : tileHeight μ r₁ ≤ ∑ k : Fin (n + 1), tileHeight μ ⟨k.1, lt_trans k.2 hnlt⟩ :=
      Finset.single_le_sum (f := fun k : Fin (n + 1) ↦ tileHeight μ ⟨k.1, lt_trans k.2 hnlt⟩)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨r₁.1, by omega⟩ : Fin (n + 1)))
    have ht : tileHeight μ ⟨n + 1, hnlt⟩ = tileHeight μ r₂ :=
      congrArg (tileHeight μ) (Fin.ext hn.symm)
    omega

/-- Left diagram of Figure `fig:placeholder`: `(24, 11, 5^3, 1^6)`. -/
def figThinExample : YoungDiagram :=
  YoungDiagram.ofRowLens [24, 11, 5, 5, 5, 1, 1, 1, 1, 1, 1] (by decide)

/-- Right diagram of Figure `fig:placeholder`: `(12, 10, 8^6, 1^3)`. -/
def figNonThinExample : YoungDiagram :=
  YoungDiagram.ofRowLens [12, 10, 8, 8, 8, 8, 8, 8, 1, 1, 1] (by decide)

theorem distinctParts_figThinExample :
    distinctParts figThinExample = [24, 11, 5, 1] := by
  rw [distinctParts, figThinExample, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; decide

private theorem distinctParts_figNonThinExample :
    distinctParts figNonThinExample = [12, 10, 8, 1] := by
  rw [distinctParts, figNonThinExample, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; decide

/-- Figure `fig:placeholder`: `(24, 11, 5^3, 1^6)` is thin. -/
theorem isThinPartition_figThinExample : IsThinPartition figThinExample := by
  rw [isThinPartition_iff_boundary]
  have hK : numDistinctParts figThinExample = 4 := by
    simp [numDistinctParts, distinctParts_figThinExample]
  have hrl : figThinExample.rowLens = [24, 11, 5, 5, 5, 1, 1, 1, 1, 1, 1] := by
    rw [figThinExample, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
  have hc : ∀ r (hr : r < numDistinctParts figThinExample),
      tileHeight figThinExample ⟨r, hr⟩ = [1, 1, 3, 6][r]'(by rw [hK] at hr; exact hr) := by
    intro r hr; rw [tileHeight, distinctPart, hrl]
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by rw [hK] at hr; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [distinctParts_figThinExample]
  have hb1 : boundaryRow figThinExample 1 = 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, boundaryRow_succ (by rw [hK]; omega), boundaryRow_zero, hc]
    rfl
  have hb2 : boundaryRow figThinExample 2 = 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, boundaryRow_succ (by rw [hK]; omega), hb1, hc]; rfl
  have hb3 : boundaryRow figThinExample 3 = 5 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, boundaryRow_succ (by rw [hK]; omega), hb2, hc]; rfl
  intro n hn; have hn4 : n = 0 ∨ n = 1 ∨ n = 2 := by rw [hK] at hn; omega
  rcases hn4 with rfl | rfl | rfl <;>
    simp [tileWidth, boundaryCol, hK, distinctParts_figThinExample, hb1, hb2, hb3, hc 1 _, hc 2 _,
      hc 3 _]

/-- Figure `fig:placeholder`: `(12, 10, 8^6, 1^3)` is not thin. -/
theorem not_isThinPartition_figNonThinExample : ¬ IsThinPartition figNonThinExample := by
  rw [isThinPartition_iff_boundary]
  have hK : numDistinctParts figNonThinExample = 4 := by
    simp [numDistinctParts, distinctParts_figNonThinExample]
  intro h; have h1 : boundaryCol figNonThinExample 2 ≤
      tileWidth figNonThinExample ⟨2, by rw [hK]; omega⟩ := (h 1 (by rw [hK]; omega)).1
  have hbc2 : boundaryCol figNonThinExample 2 = 8 := by
    simp [boundaryCol, hK, distinctParts_figNonThinExample]
  have htw2 : tileWidth figNonThinExample ⟨2, by rw [hK]; omega⟩ = 2 := by
    simp [tileWidth, boundaryCol, hK, distinctParts_figNonThinExample]
  omega

/-! ### Tectonic movement `Θ_λ` (`eq:Theta`, `rmk:Theta`, `tecmov.tex`) -/

/-- Repaired tectonic movement `Θ_λ` on `ℝ × ℝ`, acting on each tectonic plate `(i, j)`
(`K ≤ i + j`) by `(a - ∑_{k < K - j} x_k, b - ∑_{k < K - i} y_k)` and as the identity
outside `ℝ_{\ge 0}^2 \ Y_μ`. -/
noncomputable def tectonicMoveReal (μ : YoungDiagram) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ∉ youngDiagramReal μ then
    let i := stripIndexReal (boundaryCol μ) (numDistinctParts μ) p.1
    let j := stripIndexReal (boundaryRow μ) (numDistinctParts μ) p.2
    (p.1 - (boundaryCol μ (numDistinctParts μ - j.1) : ℝ),
     p.2 - (boundaryRow μ (numDistinctParts μ - i.1) : ℝ))
  else p

/-- Literal swapped formula displayed in `eq:Theta` (`main.tex:418`). -/
noncomputable def tectonicMoveLit (μ : YoungDiagram) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ∉ youngDiagramReal μ then
    let i := stripIndexReal (boundaryCol μ) (numDistinctParts μ) p.1
    let j := stripIndexReal (boundaryRow μ) (numDistinctParts μ) p.2
    (p.1 - (boundaryRow μ (numDistinctParts μ - j.1) : ℝ),
     p.2 - (boundaryCol μ (numDistinctParts μ - i.1) : ℝ))
  else p

theorem tectonicMoveReal_of_mem_plateSetReal {μ : YoungDiagram}
    {i j : Fin (numDistinctParts μ + 1)} (hij : numDistinctParts μ ≤ i.1 + j.1)
    {p : ℝ × ℝ} (hp : p ∈ plateSetReal μ i j) :
    tectonicMoveReal μ p =
      (p.1 - (boundaryCol μ (numDistinctParts μ - j.1) : ℝ),
       p.2 - (boundaryRow μ (numDistinctParts μ - i.1) : ℝ)) := by
  classical
  have hp1 : 0 ≤ p.1 := le_trans (Nat.cast_nonneg _) (mem_stripIntervalReal.mp hp.1).1
  have hp2 : 0 ≤ p.2 := le_trans (Nat.cast_nonneg _) (mem_stripIntervalReal.mp hp.2).1
  have hnot : p ∉ youngDiagramReal μ := by
    rw [mem_youngDiagramReal_iff_of_mem_plateSetReal hp]; omega
  obtain ⟨hi, hj⟩ := (mem_plateSetReal_iff_stripIndex hp1 hp2 i j).mp hp
  simp only [tectonicMoveReal, hp1, hp2, hnot, not_false_eq_true, and_self, ↓reduceIte, hi, hj]

/-- The tectonic movement on discrete lattice cells `ExternalCell μ → ExternalCell ⊥`. -/
def tectonicMoveCells (μ : YoungDiagram) (c : ExternalCell μ) : ExternalCell ⊥ :=
  let i := stripIndexNat (boundaryCol μ) (numDistinctParts μ) c.1.2
  let j := stripIndexNat (boundaryRow μ) (numDistinctParts μ) c.1.1
  ⟨(c.1.1 - boundaryRow μ (numDistinctParts μ - i.1),
    c.1.2 - boundaryCol μ (numDistinctParts μ - j.1)), YoungDiagram.notMem_bot _⟩

theorem tectonicMoveCells_fst (μ : YoungDiagram) (c : ExternalCell μ) :
    (tectonicMoveCells μ c).1 =
      (c.1.1 - boundaryRow μ (numDistinctParts μ -
          (stripIndexNat (boundaryCol μ) (numDistinctParts μ) c.1.2).1),
       c.1.2 - boundaryCol μ (numDistinctParts μ -
          (stripIndexNat (boundaryRow μ) (numDistinctParts μ) c.1.1).1)) := rfl

theorem tectonicMoveCells_eq_extLeg_extArm (μ : YoungDiagram) (c : ExternalCell μ) :
    (tectonicMoveCells μ c).1 = (extLegLength μ c.1, extArmLength μ c.1) := by
  set i := stripIndexNat (boundaryCol μ) (numDistinctParts μ) c.1.2
  set j := stripIndexNat (boundaryRow μ) (numDistinctParts μ) c.1.1
  have hc : c.1 ∈ plateLatticeCells μ i j :=
    (mem_plateLatticeCells_iff_stripIndex i j).mpr ⟨rfl, rfl⟩
  rw [tectonicMoveCells, extLegLength_eq, extArmLength_eq,
    colLen_of_mem_plateLatticeCells hc, rowLen_of_mem_plateLatticeCells hc]

/-- `rmk:Theta`: the tectonic movement preserves external hook types for all `μ` and `c`. -/
theorem extHookType_tectonicMoveCells (μ : YoungDiagram) (c : ExternalCell μ) :
    extHookType ⊥ (tectonicMoveCells μ c) = extHookType μ c := by
  rw [extHookType_bot, tectonicMoveCells_eq_extLeg_extArm]; rfl

/-- The diagram `(15^6, 10^4, 5^3, 3^3)` from `tecmov.tex` (Figure `fig:Theta`). -/
def tecmovDiagram : YoungDiagram :=
  YoungDiagram.ofRowLens [15, 15, 15, 15, 15, 15, 10, 10, 10, 10, 5, 5, 5, 3, 3, 3] (by decide)

private theorem distinctParts_tecmovDiagram : distinctParts tecmovDiagram = [15, 10, 5, 3] := by
  rw [distinctParts, tecmovDiagram, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; decide

private theorem numDistinctParts_tecmovDiagram : numDistinctParts tecmovDiagram = 4 := by
  simp [numDistinctParts, distinctParts_tecmovDiagram]

private theorem boundaryRow_tecmovDiagram :
    boundaryRow tecmovDiagram 1 = 6 ∧ boundaryRow tecmovDiagram 2 = 10 ∧
    boundaryRow tecmovDiagram 3 = 13 ∧ boundaryRow tecmovDiagram 4 = 16 := by
  have hK := numDistinctParts_tecmovDiagram
  have hrl : tecmovDiagram.rowLens =
      [15, 15, 15, 15, 15, 15, 10, 10, 10, 10, 5, 5, 5, 3, 3, 3] := by
    rw [tecmovDiagram, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
  have hc : ∀ r (hr : r < numDistinctParts tecmovDiagram),
      tileHeight tecmovDiagram ⟨r, hr⟩ = [6, 4, 3, 3][r]'(by rw [hK] at hr; exact hr) := by
    intro r hr; rw [tileHeight, distinctPart, hrl]
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by rw [hK] at hr; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [distinctParts_tecmovDiagram]
  have hb1 : boundaryRow tecmovDiagram 1 = 6 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, boundaryRow_succ (by rw [hK]; omega), boundaryRow_zero]
    rw [hc]; rfl
  have hb2 : boundaryRow tecmovDiagram 2 = 10 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, boundaryRow_succ (by rw [hK]; omega), hb1, hc]; rfl
  have hb3 : boundaryRow tecmovDiagram 3 = 13 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, boundaryRow_succ (by rw [hK]; omega), hb2, hc]; rfl
  have hb4 : boundaryRow tecmovDiagram 4 = 16 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, boundaryRow_succ (by rw [hK]; omega), hb3, hc]; rfl
  exact ⟨hb1, hb2, hb3, hb4⟩

/-- Counterexample for the literal swapped formula `eq:Theta` (`main.tex:418`): on
`(15^6, 10^4, 5^3, 3^3)`, `(15, 0) ∈ R_{5,1} ⊆ ℝ_{\ge 0}^2 \ Y_λ` maps to `(-1, 0)`. -/
theorem tectonicMoveLit_counterexample_tecmov :
    let p : ℝ × ℝ := (15, 0)
    p ∈ plateSetReal tecmovDiagram ⟨4, by rw [numDistinctParts_tecmovDiagram]; omega⟩
        ⟨0, by rw [numDistinctParts_tecmovDiagram]; omega⟩ ∧
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ∉ youngDiagramReal tecmovDiagram ∧
      tectonicMoveLit tecmovDiagram p = (-1, 0) := by
  classical
  intro p; have hK := numDistinctParts_tecmovDiagram
  have hbc4 : boundaryCol tecmovDiagram 4 = 15 := by
    simp [boundaryCol, hK, distinctParts_tecmovDiagram]
  obtain ⟨hbr1, _, _, hbr4⟩ := boundaryRow_tecmovDiagram
  have hp_mem : p ∈ plateSetReal tecmovDiagram ⟨4, by rw [hK]; omega⟩
      ⟨0, by rw [hK]; omega⟩ := by simp [p, plateSetReal, stripIntervalReal, hK, hbc4, hbr1]
  have hp_not : p ∉ youngDiagramReal tecmovDiagram := by
    rw [mem_youngDiagramReal_iff_of_mem_plateSetReal hp_mem]; dsimp; omega
  obtain ⟨hi, hj⟩ := (mem_plateSetReal_iff_stripIndex (by norm_num : (0 : ℝ) ≤ 15)
    (le_refl 0) ⟨4, by rw [hK]; omega⟩ ⟨0, by rw [hK]; omega⟩).mp hp_mem
  refine ⟨hp_mem, by norm_num, le_refl 0, hp_not, ?_⟩
  simp only [tectonicMoveLit, p, show (0 : ℝ) ≤ 15 by norm_num, le_refl, hp_not,
    not_false_eq_true, and_self, ↓reduceIte, hi, hj, hK, Nat.sub_zero, Nat.sub_self, hbr4,
    boundaryCol_zero, Nat.cast_ofNat, Nat.cast_zero, sub_zero]; norm_num

/-- Verification matching `tecmov.tex`: `tectonicMoveReal` maps `R_{3,4} = [5, 10) × [13, 16)`
onto `[2, 7) × [3, 6)`. -/
theorem tectonicMoveReal_tecmov_R34 :
    tectonicMoveReal tecmovDiagram ''
      plateSetReal tecmovDiagram ⟨2, by rw [numDistinctParts_tecmovDiagram]; omega⟩
        ⟨3, by rw [numDistinctParts_tecmovDiagram]; omega⟩ =
      Set.Ico (2 : ℝ) 7 ×ˢ Set.Ico (3 : ℝ) 6 := by
  have hK := numDistinctParts_tecmovDiagram
  have hbc1 : boundaryCol tecmovDiagram 1 = 3 := by
    simp [boundaryCol, hK, distinctParts_tecmovDiagram]
  have hbc2 : boundaryCol tecmovDiagram 2 = 5 := by
    simp [boundaryCol, hK, distinctParts_tecmovDiagram]
  have hbc3 : boundaryCol tecmovDiagram 3 = 10 := by
    simp [boundaryCol, hK, distinctParts_tecmovDiagram]
  obtain ⟨_, hbr2, hbr3, hbr4⟩ := boundaryRow_tecmovDiagram
  let i₂ : Fin (numDistinctParts tecmovDiagram + 1) :=
    ⟨2, by rw [numDistinctParts_tecmovDiagram]; omega⟩
  let j₃ : Fin (numDistinctParts tecmovDiagram + 1) :=
    ⟨3, by rw [numDistinctParts_tecmovDiagram]; omega⟩
  have hle_sum : numDistinctParts tecmovDiagram ≤ i₂.1 + j₃.1 := by dsimp [i₂, j₃]; omega
  have hplate : plateSetReal tecmovDiagram i₂ j₃ = Set.Ico (5 : ℝ) 10 ×ˢ Set.Ico (13 : ℝ) 16 := by
    simp [i₂, j₃, plateSetReal, stripIntervalReal, hK, hbc2, hbc3, hbr3, hbr4]
  change tectonicMoveReal tecmovDiagram '' plateSetReal tecmovDiagram i₂ j₃ = _; rw [hplate]
  ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_prod, Set.mem_Ico]; constructor
  · rintro ⟨q, hq, heq⟩
    rw [tectonicMoveReal_of_mem_plateSetReal hle_sum (hplate.symm ▸ hq)] at heq
    have hx := (Prod.mk.inj heq).1; have hy := (Prod.mk.inj heq).2
    simp only [i₂, j₃, hK, hbc1, hbr2] at hx hy; norm_num at hx hy
    exact ⟨⟨by linarith [hq.1.1, hx], by linarith [hq.1.2, hx]⟩,
      ⟨by linarith [hq.2.1, hy], by linarith [hq.2.2, hy]⟩⟩
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hq' : (x + 3, y + 10) ∈ plateSetReal tecmovDiagram i₂ j₃ :=
      hplate.symm ▸ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    refine ⟨(x + 3, y + 10), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    rw [tectonicMoveReal_of_mem_plateSetReal hle_sum hq']; simp [i₂, j₃, hK, hbc1, hbr2]


end Papers.arxiv_2603_29435
