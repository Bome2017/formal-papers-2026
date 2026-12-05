module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexuan Liu, "Trident Tableaux for
   Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux",
   arXiv:2609.28892, https://arxiv.org/abs/2609.28892v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28892.Tableaux
public import Papers.arxiv_2609_28892.ChungFellerCode

/-!
# Gap Positions and Forward Insertion into Trident Tableaux

This module defines the Dyck-word gap positions $G_r$ (`gapPos`), the three-cell column index
`insertCol`, and the forward gap-insertion map `codeToTrident` from `ChungFellerCode n` to
`TridentTableau (n + 1)` from Hexuan Liu, *Trident Tableaux for Tree-Child Networks with One
Reticulation Node: A Bijection with Two-Wall Tableaux* (`arXiv:2609.28892v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_28892.gapPos`: 0-indexed position in `P.toList` of gap $G_r$, together with
  `gapPos_le_two_mul`, `gapPos_lt_two_mul_of_lt`, and `gapPos_strictMono`.
- `Papers.arxiv_2609_28892.insertCol`: column index $c$ of the newly inserted three-cell column,
  satisfying `s_lt_insertCol_of_lt`, `s_le_insertCol`, and `insertCol_eq_last_of_eq`.
- `Papers.arxiv_2609_28892.codeToTrident`: forward gap-insertion map
  $\mathcal{E}_n \to \mathcal{A}_{n+1}$, preserving the three-part partition
  (`subclass_codeToTrident`) and exposing `succBottomCol_codeToTrident`,
  `succMiddleCol_codeToTrident`, `codeToTrident_top_succAbove_val`, and
  `codeToTrident_middle_succAbove_val`.

## Source correspondence

- `arxiv.tex` §5.2 (`\label{sec:bijection}`, The insertion and Preservation of the decomposition):
  `gapPos`, `insertCol`, `s_lt_insertCol_of_lt`, `codeToTrident`, `subclass_codeToTrident`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28892

/-! ### Gaps in a Dyck word and column index of insertion -/

/-- 0-indexed position in `P.toList` of gap `G_r` (`r : Fin (n + 1)`): immediately before the
`r`-th `.D` when `r.val < n`, and at the end `2 * n` when `r.val = n`. -/
def gapPos (P : DyckWord) (n : ℕ) (r : Fin (n + 1)) : ℕ :=
  if r.val < n then nthPos .D P.toList r.val else 2 * n

theorem gapPos_def (P : DyckWord) (n : ℕ) (r : Fin (n + 1)) :
    gapPos P n r = if r.val < n then nthPos .D P.toList r.val else 2 * n := by
  rfl

@[simp] theorem gapPos_of_lt {P : DyckWord} {n : ℕ} {r : Fin (n + 1)} (hr : r.val < n) :
    gapPos P n r = nthPos .D P.toList r.val := by
  rw [gapPos_def, ite_eq_left_iff]; intro h; exact absurd hr h

@[simp] theorem gapPos_last (P : DyckWord) (n : ℕ) : gapPos P n (Fin.last n) = 2 * n := by
  simp [gapPos_def]

private theorem count_D_eq {P : DyckWord} {n : ℕ} (hP : P.semilength = n) :
    P.toList.count .D = n := P.semilength_eq_count_D.symm.trans hP

private theorem length_eq {P : DyckWord} {n : ℕ} (hP : P.semilength = n) :
    P.toList.length = 2 * n := P.two_mul_semilength_eq_length.symm.trans (by rw [hP])

theorem gapPos_le_two_mul {P : DyckWord} {n : ℕ} (hP : P.semilength = n) (r : Fin (n + 1)) :
    gapPos P n r ≤ 2 * n := by
  rw [gapPos_def]; split_ifs with hr
  · have hlt := nthPos_lt_length (s := .D) (l := P.toList)
      (by rw [count_D_eq hP]; exact hr)
    rw [length_eq hP] at hlt; exact hlt.le
  · exact le_rfl

theorem gapPos_lt_two_mul_of_lt {P : DyckWord} {n : ℕ} (hP : P.semilength = n)
    {r : Fin (n + 1)} (hr : r.val < n) : gapPos P n r < 2 * n := by
  rw [gapPos_of_lt hr, ← length_eq hP]
  exact nthPos_lt_length (by rw [count_D_eq hP]; exact hr)

theorem gapPos_strictMono {P : DyckWord} {n : ℕ} (hP : P.semilength = n) :
    StrictMono (gapPos P n) := fun r₁ r₂ hlt ↦ by
  have hcD : P.toList.count .D = n := count_D_eq hP
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ r₂.isLt) with hr₂ | hr₂
  · have hr₁ : r₁.val < n := lt_trans hlt hr₂
    rw [gapPos_of_lt hr₁, gapPos_of_lt hr₂]; by_contra hge
    have hle := (count_take_le_iff_le_nthPos (by omega : r₁.val < P.toList.count .D)
      (nthPos .D P.toList r₂.val)).mpr (not_lt.mp hge)
    rw [count_take_nthPos (by omega : r₂.val < P.toList.count .D)] at hle
    exact absurd hle (not_le_of_gt hlt)
  · have hr₁ : r₁.val < n := by change r₁.val < r₂.val at hlt; omega
    have hr₂' : gapPos P n r₂ = 2 * n := by simp [gapPos_def, hr₂]
    rw [hr₂']; exact gapPos_lt_two_mul_of_lt hP hr₁

private theorem nthPos_strictMono {s : DyckStep} {l : List DyckStep} {n : ℕ}
    (hc : l.count s = n) : StrictMono fun j : Fin n ↦ nthPos s l j.val := by
  intro i j hij; by_contra hge
  have hle := (count_take_le_iff_le_nthPos (by omega : i.val < l.count s)
    (nthPos s l j.val)).mpr (not_lt.mp hge)
  rw [count_take_nthPos (by omega : j.val < l.count s)] at hle
  exact absurd hle (not_le_of_gt hij)

private theorem nthPos_U_lt_nthPos_D {P : DyckWord} {n : ℕ} (hP : P.semilength = n) (j : Fin n) :
    nthPos .U P.toList j.val < nthPos .D P.toList j.val := by
  have hjU : j.val < P.toList.count .U := by rw [show P.toList.count .U = n from hP]; exact j.isLt
  have hjD : j.val < P.toList.count .D := by rw [count_D_eq hP]; exact j.isLt
  set d := nthPos .D P.toList j.val
  have hbal := P.count_D_le_count_U (d + 1)
  rw [List.take_add_one, nthPos_getElem? hjD, Option.toList_some, List.count_append,
    List.count_append, count_take_nthPos hjD] at hbal
  simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
    reduceCtorEq, add_zero] at hbal
  by_contra hge
  have := (count_take_le_iff_le_nthPos hjU d).mpr (not_lt.mp hge); omega

private theorem nthPos_D_ne_nthPos_U {P : DyckWord} {n : ℕ} (hP : P.semilength = n)
    (i j : Fin n) :
    nthPos .D P.toList i.val ≠ nthPos .U P.toList j.val := fun heq ↦ by
  have hD := nthPos_getElem? (s := .D) (l := P.toList)
    (by rw [count_D_eq hP]; exact i.isLt)
  have hU := nthPos_getElem? (s := .U) (l := P.toList)
    (by rw [show P.toList.count .U = n from hP]; exact j.isLt)
  rw [heq, hU] at hD; nomatch hD

private theorem lt_gapPos_iff_D {P : DyckWord} {n : ℕ} (hP : P.semilength = n) (j : Fin n)
    (r : Fin (n + 1)) : nthPos .D P.toList j.val < gapPos P n r ↔ j.val < r.val := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ r.isLt) with hr | hr
  · rw [gapPos_of_lt hr]
    exact (nthPos_strictMono (count_D_eq hP)).lt_iff_lt (a := j) (b := ⟨r.val, hr⟩)
  · have hrn : gapPos P n r = 2 * n := by simp [gapPos_def, hr]
    rw [hrn, hr]; constructor
    · intro _; exact j.isLt
    · intro _
      have := nthPos_lt_length (s := .D) (l := P.toList)
        (by rw [count_D_eq hP]; exact j.isLt)
      rw [length_eq hP] at this; exact this

/-- Column index `c : Fin (n + 1)` of the newly inserted three-cell column for `E`, equal to the
number of `.U` steps of `E.dyck` preceding `gapPos E.dyck n E.s`. -/
def insertCol {n : ℕ} (E : ChungFellerCode n) : Fin (n + 1) :=
  ⟨(E.dyck.toList.take (gapPos E.dyck n E.s)).count .U,
    Nat.lt_succ_of_le (by
      have hsub := (List.take_sublist (gapPos E.dyck n E.s) E.dyck.toList).count_le .U
      have hU : E.dyck.toList.count .U = n := E.semilength_dyck
      omega)⟩

theorem insertCol_def {n : ℕ} (E : ChungFellerCode n) :
    (insertCol E).val = (E.dyck.toList.take (gapPos E.dyck n E.s)).count .U := by rfl

@[simp] theorem insertCol_eq_last_of_eq {n : ℕ} {E : ChungFellerCode n} (hs : E.s.val = n) :
    insertCol E = Fin.last n := by
  apply Fin.ext; rw [insertCol_def]
  have hgs : gapPos E.dyck n E.s = 2 * n := by simp [gapPos_def, hs]
  rw [hgs, ← length_eq E.semilength_dyck, List.take_of_length_le le_rfl]
  exact E.semilength_dyck

theorem s_lt_insertCol_of_lt {n : ℕ} {E : ChungFellerCode n} (hs : E.s.val < n) :
    E.s < insertCol E := by
  set g := gapPos E.dyck n E.s
  have hgs : g = nthPos .D E.dyck.toList E.s.val := gapPos_of_lt hs
  have hsD : E.s.val < E.dyck.toList.count .D := by rw [count_D_eq E.semilength_dyck]; exact hs
  have hbal := E.dyck.count_D_le_count_U (g + 1)
  rw [List.take_add_one, hgs, nthPos_getElem? hsD, Option.toList_some,
    List.count_append, List.count_append, count_take_nthPos hsD] at hbal
  simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
    reduceCtorEq, add_zero] at hbal
  change E.s.val < (E.dyck.toList.take g).count .U
  rw [← hgs] at hbal; omega

theorem s_le_insertCol {n : ℕ} (E : ChungFellerCode n) : E.s ≤ insertCol E := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ E.s.isLt) with hs | hs
  · exact (s_lt_insertCol_of_lt hs).le
  · rw [insertCol_eq_last_of_eq hs]; exact Fin.le_last E.s

private theorem lt_insertCol_iff_U {n : ℕ} (E : ChungFellerCode n) (j : Fin n) :
    nthPos .U E.dyck.toList j.val < gapPos E.dyck n E.s ↔
      j.val < (insertCol E).val := by
  have hjU : j.val < E.dyck.toList.count .U := by
    rw [show E.dyck.toList.count .U = n from E.semilength_dyck]; exact j.isLt
  have hiff := count_take_le_iff_le_nthPos hjU (gapPos E.dyck n E.s)
  rw [← insertCol_def] at hiff; omega

/-! ### Three-point position shift and column insertion helpers -/

private def skip3 (a b d i : ℕ) : ℕ :=
  i + (if a ≤ i then 1 else 0) + (if b ≤ i + 1 then 1 else 0) + (if d ≤ i + 2 then 1 else 0)

private theorem skip3_eq_gaps {gq gs gc i : ℕ} :
    skip3 gq (gs + 1) (gc + 2) i =
      i + (if gq ≤ i then 1 else 0) + (if gs ≤ i then 1 else 0) +
        (if gc ≤ i then 1 else 0) := by
  dsimp only [skip3]; split_ifs <;> omega

private theorem skip3_strictMono (a b d : ℕ) : StrictMono (skip3 a b d) := fun i₁ i₂ h ↦ by
  dsimp only [skip3]
  have h1 : (if a ≤ i₁ then 1 else 0) ≤ (if a ≤ i₂ then 1 else 0) := by split_ifs <;> omega
  have h2 : (if b ≤ i₁ + 1 then 1 else 0) ≤ (if b ≤ i₂ + 1 then 1 else 0) := by
    split_ifs <;> omega
  have h3 : (if d ≤ i₁ + 2 then 1 else 0) ≤ (if d ≤ i₂ + 2 then 1 else 0) := by
    split_ifs <;> omega
  omega

private theorem skip3_le_add_three (a b d i : ℕ) : skip3 a b d i ≤ i + 3 := by
  dsimp only [skip3]; split_ifs <;> omega

private theorem skip3_ne_of_lt {a b d i : ℕ} (hab : a < b) (hbd : b < d) :
    skip3 a b d i ≠ a ∧ skip3 a b d i ≠ b ∧ skip3 a b d i ≠ d := by
  dsimp only [skip3]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

private theorem skip3_lt_b_iff {a b d i : ℕ} (hab : a < b) (hbd : b < d) :
    skip3 a b d i < b ↔ i + 1 < b := by dsimp only [skip3]; split_ifs <;> omega

private theorem b_lt_skip3_iff {a b d i : ℕ} (hab : a < b) (hbd : b < d) :
    b < skip3 a b d i ↔ b ≤ i + 1 := by dsimp only [skip3]; split_ifs <;> omega

private theorem skip3_lt_d_iff {a b d i : ℕ} (hab : a < b) (hbd : b < d) :
    skip3 a b d i < d ↔ i + 2 < d := by dsimp only [skip3]; split_ifs <;> omega

private theorem d_lt_skip3_iff {a b d i : ℕ} (hab : a < b) (hbd : b < d) :
    d < skip3 a b d i ↔ d ≤ i + 2 := by dsimp only [skip3]; split_ifs <;> omega

private def insertIdx {n : ℕ} (c : Fin (n + 1)) (x : ℕ) (f : Fin n → ℕ) (k : Fin (n + 1)) : ℕ :=
  if h1 : k.val < c.val then f ⟨k.val, lt_of_lt_of_le h1 (Nat.le_of_lt_succ c.isLt)⟩
  else if h2 : k.val = c.val then x
  else f ⟨k.val - 1, by have := k.isLt; have := c.isLt; omega⟩

private theorem insertIdx_lt {n : ℕ} (c : Fin (n + 1)) (x : ℕ) (f : Fin n → ℕ) {k : Fin (n + 1)}
    (hk : k.val < c.val) :
    insertIdx c x f k = f ⟨k.val, lt_of_lt_of_le hk (Nat.le_of_lt_succ c.isLt)⟩ := by
  dsimp only [insertIdx]; split_ifs; rfl

@[simp] private theorem insertIdx_eq {n : ℕ} (c : Fin (n + 1)) (x : ℕ) (f : Fin n → ℕ) :
    insertIdx c x f c = x := by simp [insertIdx]

private theorem insertIdx_gt {n : ℕ} (c : Fin (n + 1)) (x : ℕ) (f : Fin n → ℕ) {k : Fin (n + 1)}
    (hk : c.val < k.val) :
    insertIdx c x f k = f ⟨k.val - 1, by have := k.isLt; omega⟩ := by
  dsimp only [insertIdx]; split_ifs <;> [omega; omega; rfl]

@[simp] private theorem insertIdx_succAbove {n : ℕ} (c : Fin (n + 1)) (x : ℕ) (f : Fin n → ℕ)
    (j : Fin n) : insertIdx c x f (c.succAbove j) = f j := by
  rcases lt_or_ge j.castSucc c with h | h
  · rw [Fin.succAbove_of_castSucc_lt c j h, insertIdx_lt c x f h]; rfl
  · have hcj : c.val ≤ j.val := h
    rw [Fin.succAbove_of_le_castSucc c j h, insertIdx_gt c x f (by simp only [Fin.val_succ]; omega)]
    congr 1

private theorem insertIdx_lt_bound {n : ℕ} (c : Fin (n + 1)) (x : ℕ) (f : Fin n → ℕ) {m : ℕ}
    (hx : x < m) (hf : ∀ j : Fin n, f j < m) (k : Fin (n + 1)) : insertIdx c x f k < m := by
  dsimp only [insertIdx]; split_ifs <;> [exact hf _; exact hx; exact hf _]

private theorem insertIdx_strictMono {n : ℕ} (c : Fin (n + 1)) (x : ℕ) (f : Fin n → ℕ)
    (hf : StrictMono f) (hlt : ∀ j : Fin n, j.val < c.val → f j < x)
    (hgt : ∀ j : Fin n, c.val ≤ j.val → x < f j) : StrictMono (insertIdx c x f) := by
  intro k₁ k₂ hk
  have hkval : k₁.val < k₂.val := hk
  rcases lt_trichotomy k₁.val c.val with h1 | h1 | h1 <;>
    rcases lt_trichotomy k₂.val c.val with h2 | h2 | h2
  · rw [insertIdx_lt c x f h1, insertIdx_lt c x f h2]
    exact hf (show (⟨k₁.val, _⟩ : Fin n) < ⟨k₂.val, _⟩ from hkval)
  · rw [insertIdx_lt c x f h1, show k₂ = c from Fin.ext h2, insertIdx_eq]; exact hlt _ h1
  · rw [insertIdx_lt c x f h1, insertIdx_gt c x f h2]
    exact hf (by change k₁.val < k₂.val - 1; omega)
  · exact absurd hkval (by omega)
  · exact absurd hkval (by omega)
  · rw [show k₁ = c from Fin.ext h1, insertIdx_eq, insertIdx_gt c x f h2]
    exact hgt _ (by change c.val ≤ k₂.val - 1; omega)
  · exact absurd hkval (by omega)
  · exact absurd hkval (by omega)
  · rw [insertIdx_gt c x f h1, insertIdx_gt c x f h2]
    exact hf (by change k₁.val - 1 < k₂.val - 1; omega)

/-! ### Forward gap insertion `codeToTrident` -/

private def insTopNat {n : ℕ} (E : ChungFellerCode n) : Fin (n + 1) → ℕ :=
  let c := insertCol E
  let gq := gapPos E.dyck n E.q
  let gs := gapPos E.dyck n E.s
  let gc := gapPos E.dyck n c
  insertIdx c (gc + 2)
    (fun j ↦ skip3 gq (gs + 1) (gc + 2) (nthPos .D E.dyck.toList j.val))

private def insMidNat {n : ℕ} (E : ChungFellerCode n) : Fin (n + 1) → ℕ :=
  let c := insertCol E
  let gq := gapPos E.dyck n E.q
  let gs := gapPos E.dyck n E.s
  let gc := gapPos E.dyck n c
  insertIdx c (gs + 1)
    (fun j ↦ skip3 gq (gs + 1) (gc + 2) (nthPos .U E.dyck.toList j.val))

private theorem insTopNat_lt {n : ℕ} (E : ChungFellerCode n) (k : Fin (n + 1)) :
    insTopNat E k < 2 * (n + 1) + 1 := by
  have hgc : gapPos E.dyck n (insertCol E) ≤ 2 * n := gapPos_le_two_mul E.semilength_dyck _
  dsimp only [insTopNat]
  refine insertIdx_lt_bound (insertCol E) _ _ (by omega) (fun j ↦ ?_) k
  have hlt := nthPos_lt_length (s := .D) (l := E.dyck.toList)
    (by rw [count_D_eq E.semilength_dyck]; exact j.isLt)
  rw [length_eq E.semilength_dyck] at hlt
  have hs := skip3_le_add_three (gapPos E.dyck n E.q) (gapPos E.dyck n E.s + 1)
    (gapPos E.dyck n (insertCol E) + 2) (nthPos .D E.dyck.toList j.val)
  omega

private theorem insMidNat_lt {n : ℕ} (E : ChungFellerCode n) (k : Fin (n + 1)) :
    insMidNat E k < 2 * (n + 1) + 1 := by
  have hgs : gapPos E.dyck n E.s ≤ 2 * n := gapPos_le_two_mul E.semilength_dyck _
  dsimp only [insMidNat]
  refine insertIdx_lt_bound (insertCol E) _ _ (by omega) (fun j ↦ ?_) k
  have hlt := nthPos_lt_length (s := .U) (l := E.dyck.toList)
    (by rw [show E.dyck.toList.count .U = n from E.semilength_dyck]; exact j.isLt)
  rw [length_eq E.semilength_dyck] at hlt
  have hs := skip3_le_add_three (gapPos E.dyck n E.q) (gapPos E.dyck n E.s + 1)
    (gapPos E.dyck n (insertCol E) + 2) (nthPos .U E.dyck.toList j.val)
  omega

private def codeToTridentShape {n : ℕ} (E : ChungFellerCode n) : TridentShapeTableau (n + 1) :=
  let c := insertCol E
  let gq := gapPos E.dyck n E.q
  let gs := gapPos E.dyck n E.s
  let gc := gapPos E.dyck n c
  let a := gq
  let b := gs + 1
  let d := gc + 2
  have hqs : gq < gs := gapPos_strictMono E.semilength_dyck E.q_lt_s
  have hsc : gs ≤ gc := (gapPos_strictMono E.semilength_dyck).monotone (s_le_insertCol E)
  have hab : a < b := by omega
  have hbd : b < d := by omega
  have hq_le : gq ≤ 2 * n := gapPos_le_two_mul E.semilength_dyck E.q
  let uPos : Fin n → ℕ := fun j ↦ nthPos .U E.dyck.toList j.val
  let dPos : Fin n → ℕ := fun j ↦ nthPos .D E.dyck.toList j.val
  have hu_mono : StrictMono uPos := nthPos_strictMono E.semilength_dyck
  have hd_mono : StrictMono dPos := nthPos_strictMono (count_D_eq E.semilength_dyck)
  { top := fun k ↦ ⟨insTopNat E k, insTopNat_lt E k⟩
    middle := fun k ↦ ⟨insMidNat E k, insMidNat_lt E k⟩
    bottomCol := c
    bottom := ⟨a, by omega⟩
    top_strictMono := fun k₁ k₂ h ↦ insertIdx_strictMono c d (fun j ↦ skip3 a b d (dPos j))
      ((skip3_strictMono a b d).comp hd_mono)
      (fun j hj ↦ (skip3_lt_d_iff hab hbd).mpr (by
        have hlt := (lt_gapPos_iff_D E.semilength_dyck j c).mpr hj
        change dPos j < gc at hlt; dsimp [d]; omega))
      (fun j hj ↦ (d_lt_skip3_iff hab hbd).mpr (by
        have hnot : ¬ dPos j < gc := fun hlt ↦
          absurd ((lt_gapPos_iff_D E.semilength_dyck j c).mp hlt) (by omega)
        dsimp [d]; omega)) h
    middle_strictMono := fun k₁ k₂ h ↦ insertIdx_strictMono c b (fun j ↦ skip3 a b d (uPos j))
      ((skip3_strictMono a b d).comp hu_mono)
      (fun j hj ↦ (skip3_lt_b_iff hab hbd).mpr (by
        have hlt := (lt_insertCol_iff_U E j).mpr hj
        change uPos j < gs at hlt; dsimp [b]; omega))
      (fun j hj ↦ (b_lt_skip3_iff hab hbd).mpr (by
        have hnot : ¬ uPos j < gs := fun hlt ↦
          absurd ((lt_insertCol_iff_U E j).mp hlt) (by omega)
        dsimp [b]; omega)) h
    middle_lt_top := fun k ↦ by
      change insMidNat E k < insTopNat E k
      dsimp only [insMidNat, insTopNat]
      rcases lt_trichotomy k.val c.val with h | h | h
      · rw [insertIdx_lt c b _ h, insertIdx_lt c d _ h]
        exact skip3_strictMono a b d (nthPos_U_lt_nthPos_D E.semilength_dyck _)
      · rw [show k = c from Fin.ext h, insertIdx_eq, insertIdx_eq]; exact hbd
      · rw [insertIdx_gt c b _ h, insertIdx_gt c d _ h]
        exact skip3_strictMono a b d (nthPos_U_lt_nthPos_D E.semilength_dyck _)
    bottom_lt_middle := by
      change a < insMidNat E c; dsimp only [insMidNat]; rw [insertIdx_eq]; exact hab
    disjoint_top_middle := fun i j heq ↦ by
      have hv : insTopNat E i = insMidNat E j := congrArg Fin.val heq
      dsimp only [insTopNat, insMidNat] at hv
      rcases eq_or_ne i c with rfl | hi <;> rcases eq_or_ne j c with rfl | hj
      · rw [insertIdx_eq, insertIdx_eq] at hv; dsimp only [b, d, gs, gc, c] at hbd; omega
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        rw [insertIdx_eq, insertIdx_succAbove] at hv; exact (skip3_ne_of_lt hab hbd).2.2 hv.symm
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
        rw [insertIdx_eq, insertIdx_succAbove] at hv; exact (skip3_ne_of_lt hab hbd).2.1 hv
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        rw [insertIdx_succAbove, insertIdx_succAbove] at hv
        exact nthPos_D_ne_nthPos_U E.semilength_dyck i' j'
          ((skip3_strictMono a b d).injective hv)
    bottom_ne_top := fun j heq ↦ by
      have hv : a = insTopNat E j := congrArg Fin.val heq
      dsimp only [insTopNat] at hv
      rcases eq_or_ne j c with rfl | hj
      · rw [insertIdx_eq] at hv; have had : a < d := lt_trans hab hbd
        dsimp only [a, d, gq, gc, c] at had; omega
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        rw [insertIdx_succAbove] at hv; exact (skip3_ne_of_lt hab hbd).1 hv.symm
    bottom_ne_middle := fun j heq ↦ by
      have hv : a = insMidNat E j := congrArg Fin.val heq
      dsimp only [insMidNat] at hv
      rcases eq_or_ne j c with rfl | hj
      · rw [insertIdx_eq] at hv; dsimp only [a, b, gq, gs] at hab; omega
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        rw [insertIdx_succAbove] at hv; exact (skip3_ne_of_lt hab hbd).1 hv.symm }

private theorem codeToTridentShape_isTrident {n : ℕ} (E : ChungFellerCode n) :
    (codeToTridentShape E).IsTridentTableau := by
  rw [TridentShapeTableau.isTridentTableau_def]
  set T := codeToTridentShape E
  set c := insertCol E
  set gq := gapPos E.dyck n E.q
  set gs := gapPos E.dyck n E.s
  set gc := gapPos E.dyck n c
  have hqs : gq < gs := gapPos_strictMono E.semilength_dyck E.q_lt_s
  have hsc : gs ≤ gc := (gapPos_strictMono E.semilength_dyck).monotone (s_le_insertCol E)
  have hqn : E.q.val < n := lt_of_lt_of_le E.q_lt_s (Nat.le_of_lt_succ E.s.isLt)
  have hqc : E.q < c := lt_of_lt_of_le E.q_lt_s (s_le_insertCol E)
  have htop_q : (T.top E.q).val = T.bottom.val + 1 := by
    change insTopNat E E.q = gq + 1; dsimp only [insTopNat]
    rw [insertIdx_lt c (gc + 2) _ hqc]
    change skip3 gq (gs + 1) (gc + 2) (nthPos .D E.dyck.toList E.q.val) = gq + 1
    rw [← gapPos_of_lt hqn]; dsimp only [skip3]; split_ifs <;> omega
  have htop_s : ∃ s' : Fin (n + 1), (T.top s').val = (T.middle T.bottomCol).val + 1 := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ E.s.isLt) with hs | hs
    · refine ⟨E.s, ?_⟩
      have hs_lt : E.s < c := s_lt_insertCol_of_lt hs
      change insTopNat E E.s = insMidNat E c + 1; dsimp only [insTopNat, insMidNat]
      rw [insertIdx_lt c (gc + 2) _ hs_lt, insertIdx_eq]
      change skip3 gq (gs + 1) (gc + 2) (nthPos .D E.dyck.toList E.s.val) = gs + 2
      have hsgc : gs < gc := gapPos_strictMono E.semilength_dyck (s_lt_insertCol_of_lt hs)
      rw [← gapPos_of_lt hs]; dsimp only [skip3]; split_ifs <;> omega
    · have hceq : insertCol E = E.s := (insertCol_eq_last_of_eq hs).trans (Fin.ext hs.symm)
      refine ⟨c, ?_⟩
      change insTopNat E c = insMidNat E c + 1; dsimp only [insTopNat, insMidNat]
      rw [insertIdx_eq, insertIdx_eq, hceq]
  have htop_c : (∃ r : Fin (n + 1), (T.top r).val = (T.top T.bottomCol).val + 1) ∨
      (T.top T.bottomCol).val = 2 * (n + 1) := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ c.isLt) with hc | hc
    · left; refine ⟨⟨c.val + 1, by omega⟩, ?_⟩
      change insTopNat E ⟨c.val + 1, by omega⟩ = insTopNat E c + 1; dsimp only [insTopNat]
      rw [insertIdx_gt c (gc + 2) _ (by simp), insertIdx_eq]
      change skip3 gq (gs + 1) (gc + 2) (nthPos .D E.dyck.toList c.val) = gc + 3
      rw [← gapPos_of_lt hc]; dsimp only [skip3]; split_ifs <;> omega
    · right; change insTopNat E c = 2 * (n + 1); dsimp only [insTopNat]
      rw [insertIdx_eq]
      have h2n : gapPos E.dyck n c = 2 * n := by simp [gapPos_def, hc]
      rw [h2n]; omega
  exact ⟨⟨E.q, htop_q⟩, htop_s, htop_c⟩

/-- Gap insertion map $\mathcal{E}_n \to \mathcal{A}_{n+1}$, placing `.star` at `gapPos E.q`,
new `.middle` at `gapPos E.s`, and new `.top` at `gapPos (insertCol E)`. -/
def codeToTrident {n : ℕ} (E : ChungFellerCode n) : TridentTableau (n + 1) :=
  ⟨codeToTridentShape E, codeToTridentShape_isTrident E⟩

private theorem codeToTrident_top_val_eq {n : ℕ} (E : ChungFellerCode n) (k : Fin (n + 1)) :
    ((codeToTrident E).1.top k).val = insTopNat E k := by rfl

private theorem codeToTrident_middle_val_eq {n : ℕ} (E : ChungFellerCode n) (k : Fin (n + 1)) :
    ((codeToTrident E).1.middle k).val = insMidNat E k := by rfl

@[simp] theorem codeToTrident_bottomCol {n : ℕ} (E : ChungFellerCode n) :
    (codeToTrident E).1.bottomCol = insertCol E := by rfl

@[simp] theorem codeToTrident_bottom_val {n : ℕ} (E : ChungFellerCode n) :
    (codeToTrident E).1.bottom.val = gapPos E.dyck n E.q := by rfl

theorem codeToTrident_middle_bottomCol_val {n : ℕ} (E : ChungFellerCode n) :
    ((codeToTrident E).1.middle (codeToTrident E).1.bottomCol).val = gapPos E.dyck n E.s + 1 := by
  rw [codeToTrident_middle_val_eq, codeToTrident_bottomCol]
  dsimp only [insMidNat]; rw [insertIdx_eq]

theorem codeToTrident_top_bottomCol_val {n : ℕ} (E : ChungFellerCode n) :
    ((codeToTrident E).1.top (codeToTrident E).1.bottomCol).val =
      gapPos E.dyck n (insertCol E) + 2 := by
  rw [codeToTrident_top_val_eq, codeToTrident_bottomCol]; dsimp only [insTopNat]; rw [insertIdx_eq]

theorem codeToTrident_middle_succAbove_val {n : ℕ} (E : ChungFellerCode n) (j : Fin n) :
    ((codeToTrident E).1.middle ((insertCol E).succAbove j)).val =
      let p := nthPos .U E.dyck.toList j.val
      p + (if gapPos E.dyck n E.q ≤ p then 1 else 0) +
        (if gapPos E.dyck n E.s ≤ p then 1 else 0) +
        (if gapPos E.dyck n (insertCol E) ≤ p then 1 else 0) := by
  rw [codeToTrident_middle_val_eq]; dsimp only [insMidNat]
  rw [insertIdx_succAbove]; exact skip3_eq_gaps

theorem codeToTrident_top_succAbove_val {n : ℕ} (E : ChungFellerCode n) (j : Fin n) :
    ((codeToTrident E).1.top ((insertCol E).succAbove j)).val =
      let p := nthPos .D E.dyck.toList j.val
      p + (if gapPos E.dyck n E.q ≤ p then 1 else 0) +
        (if gapPos E.dyck n E.s ≤ p then 1 else 0) +
        (if gapPos E.dyck n (insertCol E) ≤ p then 1 else 0) := by
  rw [codeToTrident_top_val_eq]; dsimp only [insTopNat]
  rw [insertIdx_succAbove]; exact skip3_eq_gaps

@[simp] theorem succBottomCol_codeToTrident {n : ℕ} (E : ChungFellerCode n) :
    (codeToTrident E).succBottomCol = E.q := by
  rw [TridentTableau.succBottomCol_eq_iff, codeToTrident_bottom_val, codeToTrident_top_val_eq]
  have hqn : E.q.val < n := lt_of_lt_of_le E.q_lt_s (Nat.le_of_lt_succ E.s.isLt)
  have hqc : E.q < insertCol E := lt_of_lt_of_le E.q_lt_s (s_le_insertCol E)
  dsimp only [insTopNat]; rw [insertIdx_lt (insertCol E) _ _ hqc]
  have hqs := gapPos_strictMono E.semilength_dyck E.q_lt_s
  have hsc := (gapPos_strictMono E.semilength_dyck).monotone (s_le_insertCol E)
  change skip3 (gapPos E.dyck n E.q) (gapPos E.dyck n E.s + 1)
    (gapPos E.dyck n (insertCol E) + 2) (nthPos .D E.dyck.toList E.q.val) = _
  rw [← gapPos_of_lt hqn]; dsimp only [skip3]; split_ifs <;> omega

@[simp] theorem succMiddleCol_codeToTrident {n : ℕ} (E : ChungFellerCode n) :
    (codeToTrident E).succMiddleCol = E.s := by
  rw [TridentTableau.succMiddleCol_eq_iff, codeToTrident_middle_bottomCol_val]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ E.s.isLt) with hs | hs
  · have hsc : E.s < insertCol E := s_lt_insertCol_of_lt hs
    rw [codeToTrident_top_val_eq]; dsimp only [insTopNat]
    rw [insertIdx_lt (insertCol E) _ _ hsc]
    have hqs := gapPos_strictMono E.semilength_dyck E.q_lt_s
    have hsgc := gapPos_strictMono E.semilength_dyck (s_lt_insertCol_of_lt hs)
    change skip3 (gapPos E.dyck n E.q) (gapPos E.dyck n E.s + 1)
      (gapPos E.dyck n (insertCol E) + 2) (nthPos .D E.dyck.toList E.s.val) = _
    rw [← gapPos_of_lt hs]; dsimp only [skip3]; split_ifs <;> omega
  · have hce : insertCol E = E.s := (insertCol_eq_last_of_eq hs).trans (Fin.ext hs.symm)
    conv_lhs => rw [← hce, ← codeToTrident_bottomCol E]
    rw [codeToTrident_top_bottomCol_val, hce]

/-- `codeToTrident` preserves the three-part subclass partition. -/
@[simp] theorem subclass_codeToTrident {n : ℕ} (E : ChungFellerCode n) :
    (codeToTrident E).subclass = E.subclass := by
  rw [TridentTableau.subclass_def, ChungFellerCode.subclass_def, succMiddleCol_codeToTrident,
    succBottomCol_codeToTrident, codeToTrident_bottomCol]
  by_cases hs : E.s.val < n
  · have hsc : E.s < insertCol E := s_lt_insertCol_of_lt hs; simp [hs, hsc]
  · have hsn : E.s.val = n := by have := E.s.isLt; omega
    have hce : insertCol E = Fin.last n := insertCol_eq_last_of_eq hsn
    have hs_last : E.s = Fin.last n := Fin.ext hsn
    rw [hce, hs_last]; simp

end Papers.arxiv_2609_28892
