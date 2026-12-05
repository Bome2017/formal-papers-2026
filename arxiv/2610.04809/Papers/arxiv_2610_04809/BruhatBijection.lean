module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Pan, Mark Skandera, Jiayuan Wang,
   "From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
   Bruhat-Increasing Bijections", arXiv:2610.04809, https://arxiv.org/abs/2610.04809. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Perm.Bruhat
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic.FinCases

/-!
# Parity-Alternating Permutations and Recursive Bruhat Bijections

This module formalizes the permutation combinatorics and recursive bijection construction from
Section 7 of S. Pan, M. Skandera, and J. Wang, *From Unit Interval Orders to Totally Nonnegative
Matrices: Permanental Inequalities and Bruhat-Increasing Bijections* (`arXiv:2610.04809`).

## Main declarations

* `Papers.arxiv_2610_04809.setAn`, `Papers.arxiv_2610_04809.setTildeAn`,
  `Papers.arxiv_2610_04809.setBn`: the balanced Young subgroups $\mathfrak{A}_n$ and
  $\tilde{\mathfrak{A}}_n$, and the set $\mathfrak{B}_n$ of parity-alternating permutations in
  `Equiv.Perm (Fin n)`, with block/parity characterizations and cardinalities
  $\lfloor n / 2 \rfloor! \, \lceil n / 2 \rceil!$.
* `Papers.arxiv_2610_04809.ins`, `Papers.arxiv_2610_04809.removeMax`,
  `Papers.arxiv_2610_04809.insEquiv`, `Papers.arxiv_2610_04809.tailPairSwap`,
  `Papers.arxiv_2610_04809.inss`: maximum insertion $\mathrm{ins}_p$ and insertion-swapping
  $\mathrm{inss}_q$, Bruhat monotonicity (`ins_bruhatLE_ins`), inductive decompositions
  (`setAn_odd_eq_image_ins`, `setAn_even_eq_image_ins`, `setBn_succ_of_even`, `setBn_succ_of_odd`),
  and inversion-count shifts (`length_ins`, `length_inss_ge`, `length_inss_one_gt`).
* `Papers.arxiv_2610_04809.mapU`, `Papers.arxiv_2610_04809.mapR`,
  `Papers.arxiv_2610_04809.mapRU`: upside-down $U$, reversal $R$, and $RU = w_0 \cdot w_0$,
  restricting to $\mathfrak{A}_n \simeq \tilde{\mathfrak{A}}_n$ (`mapRUSetAnEquiv`) and an
  involution on $\mathfrak{B}_n$ (`mapRUSetBnEquiv`), while preserving strong Bruhat order
  (`bruhatLE_mapRU_iff`) and inversion count (`length_mapRU`).
* `Papers.arxiv_2610_04809.inducedTildeEquiv`, `Papers.arxiv_2610_04809.fMap`,
  `Papers.arxiv_2610_04809.fTildeMap`, `Papers.arxiv_2610_04809.fInvMap`,
  `Papers.arxiv_2610_04809.fEquiv`, `Papers.arxiv_2610_04809.fTildeEquiv`: the recursive
  bijection $f_n : \mathfrak{A}_n \to \mathfrak{B}_n$, its $RU$-conjugate $\tilde{f}_n$, and
  explicit inverse $f_n^{-1}$, together with inductive bijectivity (`fMap_odd_bijOn`,
  `fMap_even_bijOn`), identity preservation (`fMap_one`, `fTildeMap_one`), strict inversion growth
  (`length_lt_fMap`), and Bruhat non-dominance (`not_fMap_bruhatLE`).

## Source correspondence

* Section 7:
  - Eq. `\eqref{def:An}`, `\eqref{def:tildeAn}`, `\eqref{def:Bn}` -> `setAn`, `setTildeAn`, `setBn`,
    `mem_setAn_iff_blocks`, `mem_setBn_iff_parity_alternating`, `card_setAn`, `card_setBn`
  - Insertion maps `\ins p`, `\inss q` and Bruhat lemma -> `ins`, `inss`, `ins_bruhatLE_ins`
  - Observations `\label{obs:ins on An}`, `\label{obs:ins on Bn}` ->
    `setAn_odd_eq_image_ins`, `setAn_even_eq_image_ins`, `setBn_succ_of_even`, `setBn_succ_of_odd`
  - Lemmas `\label{l:ins inv}`, `\label{l:inss inv}` -> `length_ins`, `length_inss_ge`,
    `length_inss_one_gt`
  - Propositions `\label{p: U and R}`, Lemma `\label{l:RU inv}` ->
    `mapU`, `mapR`, `mapRU`, `mapRUSetAnEquiv`, `mapRUSetBnEquiv`, `bruhatLE_mapRU_iff`,
    `length_mapRU`
  - Observation `\label{o:well-define tilde f}`, Lemmas `\label{lem:induced bijection}`,
    Corollary `\label{c:inv tilde f}` -> `inducedTildeEquiv`,
    `bruhatLE_inducedTildeEquiv`, `length_le_inducedTildeEquiv`, `length_lt_inducedTildeEquiv`
  - Algorithm `\label{keyalg}`, Lemmas `\label{l:even to odd}`, and
    well-definedness corollary -> `fMap`, `fTildeMap`, `fInvMap`, `fMap_four_values`,
    `fMap_odd_bijOn`, `fMap_even_bijOn`, `fMap_bijOn`, `fEquiv`
  - Observation `\label{o:identity to identity}`, Corollary `\label{c:identity to identity}` ->
    `fMap_one`, `fTildeMap_one`
  - Theorem `\label{t:invineq}` and Bruhat corollary -> `length_lt_fMap`, `not_fMap_bruhatLE`

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti

namespace Papers.arxiv_2610_04809

/-! ### Section 1: Permutation Families `setAn`, `setTildeAn`, and `setBn` -/

private theorem perm_lt_iff_lt_of_forall_lt {n k : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : ∀ i : Fin n, i.val < k → (w i).val < k) (i : Fin n) :
    (w i).val < k ↔ i.val < k := by
  refine ⟨fun hwi ↦ ?_, hw i⟩
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < k
  have hsub : s.image w ⊆ s := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw j (Finset.mem_filter.mp hj).2⟩
  have heq : s.image w = s :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective s w.injective])
  have hmem : w i ∈ s.image w := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩
  obtain ⟨j, hj, hjw⟩ := Finset.mem_image.mp hmem
  obtain rfl := w.injective hjw
  exact (Finset.mem_filter.mp hj).2

/-- The balanced Young subgroup $\mathfrak{A}_n = \mathfrak{S}_{\{0,\dots,\lfloor n/2\rfloor-1\}}
\times \mathfrak{S}_{\{\lfloor n/2\rfloor,\dots,n-1\}}$ of permutations preserving the lower half
of `Fin n` (and hence also the upper half). -/
def setAn (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun w ↦ ∀ i : Fin n, i.val < n / 2 → (w i).val < n / 2

theorem setAn_def (n : ℕ) :
    setAn n = Finset.univ.filter fun w ↦ ∀ i : Fin n, i.val < n / 2 → (w i).val < n / 2 := rfl

@[simp, grind =]
theorem mem_setAn {n : ℕ} {w : Equiv.Perm (Fin n)} :
    w ∈ setAn n ↔ ∀ i : Fin n, i.val < n / 2 → (w i).val < n / 2 := by simp [setAn]

theorem val_lt_half_iff_of_mem_setAn {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setAn n)
    (i : Fin n) : (w i).val < n / 2 ↔ i.val < n / 2 :=
  perm_lt_iff_lt_of_forall_lt (mem_setAn.mp hw) i

theorem half_le_val_iff_of_mem_setAn {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setAn n)
    (i : Fin n) : n / 2 ≤ (w i).val ↔ n / 2 ≤ i.val := by
  rw [← not_lt, ← not_lt, val_lt_half_iff_of_mem_setAn hw]

/-- Two-block characterization of $\mathfrak{A}_n$. -/
theorem mem_setAn_iff_blocks {n : ℕ} {w : Equiv.Perm (Fin n)} :
    w ∈ setAn n ↔
      (∀ i : Fin n, i.val < n / 2 → (w i).val < n / 2) ∧
        (∀ i : Fin n, n / 2 ≤ i.val → n / 2 ≤ (w i).val) :=
  ⟨fun hw ↦ ⟨mem_setAn.mp hw, fun i hi ↦ (half_le_val_iff_of_mem_setAn hw i).mpr hi⟩,
    fun h ↦ mem_setAn.mpr h.1⟩

theorem one_mem_setAn (n : ℕ) : (1 : Equiv.Perm (Fin n)) ∈ setAn n := mem_setAn.mpr fun _ hi ↦ hi

/-- The dual balanced Young subgroup $\tilde{\mathfrak{A}}_n$ of permutations preserving the first
$\lceil n / 2 \rceil = (n + 1) / 2$ elements of `Fin n`. -/
def setTildeAn (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun w ↦ ∀ i : Fin n, i.val < (n + 1) / 2 → (w i).val < (n + 1) / 2

theorem setTildeAn_def (n : ℕ) :
    setTildeAn n =
      Finset.univ.filter fun w ↦ ∀ i : Fin n, i.val < (n + 1) / 2 → (w i).val < (n + 1) / 2 := rfl

@[simp, grind =]
theorem mem_setTildeAn {n : ℕ} {w : Equiv.Perm (Fin n)} :
    w ∈ setTildeAn n ↔ ∀ i : Fin n, i.val < (n + 1) / 2 → (w i).val < (n + 1) / 2 := by
  simp [setTildeAn]

theorem val_lt_ceil_half_iff_of_mem_setTildeAn {n : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : w ∈ setTildeAn n) (i : Fin n) : (w i).val < (n + 1) / 2 ↔ i.val < (n + 1) / 2 :=
  perm_lt_iff_lt_of_forall_lt (mem_setTildeAn.mp hw) i

theorem ceil_half_le_val_iff_of_mem_setTildeAn {n : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : w ∈ setTildeAn n) (i : Fin n) : (n + 1) / 2 ≤ (w i).val ↔ (n + 1) / 2 ≤ i.val := by
  rw [← not_lt, ← not_lt, val_lt_ceil_half_iff_of_mem_setTildeAn hw]

/-- Two-block characterization of $\tilde{\mathfrak{A}}_n$. -/
theorem mem_setTildeAn_iff_blocks {n : ℕ} {w : Equiv.Perm (Fin n)} :
    w ∈ setTildeAn n ↔
      (∀ i : Fin n, i.val < (n + 1) / 2 → (w i).val < (n + 1) / 2) ∧
        (∀ i : Fin n, (n + 1) / 2 ≤ i.val → (n + 1) / 2 ≤ (w i).val) :=
  ⟨fun hw ↦ ⟨mem_setTildeAn.mp hw, fun i hi ↦ (ceil_half_le_val_iff_of_mem_setTildeAn hw i).mpr hi⟩,
    fun h ↦ mem_setTildeAn.mpr h.1⟩

theorem one_mem_setTildeAn (n : ℕ) : (1 : Equiv.Perm (Fin n)) ∈ setTildeAn n :=
  mem_setTildeAn.mpr fun _ hi ↦ hi

theorem setTildeAn_eq_setAn_of_even {n : ℕ} (hn : Even n) : setTildeAn n = setAn n := by
  obtain ⟨k, rfl⟩ := hn
  have h : (k + k + 1) / 2 = (k + k) / 2 := by omega
  ext w; simp [h]

/-- The set $\mathfrak{B}_n$ of parity-alternating permutations in `Equiv.Perm (Fin n)`:
permutations preserving index parity (`(u i).val % 2 = i.val % 2`). -/
def setBn (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun u ↦ ∀ i : Fin n, (u i).val % 2 = i.val % 2

theorem setBn_def (n : ℕ) :
    setBn n = Finset.univ.filter fun u ↦ ∀ i : Fin n, (u i).val % 2 = i.val % 2 := rfl

@[simp, grind =]
theorem mem_setBn {n : ℕ} {u : Equiv.Perm (Fin n)} :
    u ∈ setBn n ↔ ∀ i : Fin n, (u i).val % 2 = i.val % 2 := by simp [setBn]

theorem one_mem_setBn (n : ℕ) : (1 : Equiv.Perm (Fin n)) ∈ setBn n := mem_setBn.mpr fun _ ↦ rfl

/-- Alternating-parity characterization of $\mathfrak{B}_n$: in $0$-based `Fin n`, the initial
value (when $n > 0$) is even ($1$-based odd) and every adjacent sum $(u_i + u_{i+1})$ is odd. -/
theorem mem_setBn_iff_parity_alternating {n : ℕ} {u : Equiv.Perm (Fin n)} :
    u ∈ setBn n ↔
      (∀ h : 0 < n, Even (u ⟨0, h⟩).val) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), Odd ((u ⟨i, by omega⟩).val + (u ⟨i + 1, hi⟩).val) := by
  rw [mem_setBn]
  constructor
  · intro hu
    refine ⟨fun h ↦ Nat.even_iff.mpr (hu ⟨0, h⟩), fun i hi ↦ Nat.odd_iff.mpr ?_⟩
    have h1 : (u ⟨i, by omega⟩).val % 2 = i % 2 := hu ⟨i, by omega⟩
    have h2 : (u ⟨i + 1, hi⟩).val % 2 = (i + 1) % 2 := hu ⟨i + 1, hi⟩
    omega
  · rintro ⟨h0, hadj⟩ ⟨i, hi⟩
    induction i with
    | zero => exact Nat.even_iff.mp (h0 hi)
    | succ i ih =>
      have h1 : (u ⟨i, by omega⟩).val % 2 = i % 2 := ih (by omega)
      have h2 := Nat.odd_iff.mp (hadj i hi)
      change (u ⟨i + 1, hi⟩).val % 2 = (i + 1) % 2
      omega

/-! ### Section 2: Maximum Insertion `ins` and Insertion-Swapping `inss` -/

/-- Deletion of a prescribed element `p` from `Fin (n + 1)` to `Fin n` on elements `x ≠ p`. -/
def predAboveNe {n : ℕ} (p x : Fin (n + 1)) (hx : x ≠ p) : Fin n :=
  ⟨if x.val < p.val then x.val else x.val - 1, by
    have := x.isLt; have := p.isLt; have := Fin.val_ne_of_ne hx; split_ifs <;> omega⟩

@[simp]
theorem predAboveNe_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    predAboveNe p (p.succAbove i) (p.succAbove_ne i) = i := by
  ext
  simp only [predAboveNe, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs with h1 h2 h2 <;> simp only [Fin.val_castSucc, Fin.val_succ] at h2 ⊢ <;> omega

@[simp]
theorem succAbove_predAboveNe {n : ℕ} (p x : Fin (n + 1)) (hx : x ≠ p) :
    p.succAbove (predAboveNe p x hx) = x := by
  ext
  simp only [Fin.succAbove, predAboveNe, Fin.lt_def, Fin.val_castSucc]
  have := Fin.val_ne_of_ne hx
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Maximum-insertion map $\mathrm{ins}_p : \mathfrak{S}_n \to \mathfrak{S}_{n+1}$ inserting
`Fin.last n` at position `p`. -/
def ins {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := p.insertNth (Fin.last n) fun i ↦ (w i).castSucc
  invFun := (Fin.last n).insertNth p fun k ↦ p.succAbove (w.symm k)
  left_inv x := p.succAboveCases (by simp) (fun i ↦ by simp [← Fin.succAbove_last]) x
  right_inv y := (Fin.last n).succAboveCases (by simp) (fun k ↦ by simp) y

theorem ins_def {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) :
    (ins p w : Fin (n + 1) → Fin (n + 1)) = p.insertNth (Fin.last n) fun i ↦ (w i).castSucc := rfl

@[simp, grind =]
theorem ins_apply_same {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) :
    ins p w p = Fin.last n := by simp [ins]

@[simp, grind =]
theorem ins_apply_succAbove {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) (i : Fin n) :
    ins p w (p.succAbove i) = (w i).castSucc := by simp [ins]

@[simp, grind =]
theorem ins_symm_last {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) :
    (ins p w).symm (Fin.last n) = p := by simp [ins]

@[simp, grind =]
theorem ins_symm_castSucc {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) (k : Fin n) :
    (ins p w).symm k.castSucc = p.succAbove (w.symm k) :=
  (ins p w).injective (by simp)

theorem ins_apply_of_lt {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) {j : Fin (n + 1)}
    (hj : j < p) : ins p w j = (w ⟨j.val, by omega⟩).castSucc := by
  have hjeq : p.succAbove ⟨j.val, by omega⟩ = j := by
    ext; rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by exact hj))]; rfl
  rw [← ins_apply_succAbove p w ⟨j.val, by omega⟩, hjeq]

theorem ins_apply_of_gt {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) {j : Fin (n + 1)}
    (hj : p < j) : ins p w j = (w ⟨j.val - 1, by omega⟩).castSucc := by
  have hjeq : p.succAbove ⟨j.val - 1, by omega⟩ = j := by
    ext
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change p.val ≤ j.val - 1; omega))]
    change (j.val - 1) + 1 = j.val; omega
  rw [← ins_apply_succAbove p w ⟨j.val - 1, by omega⟩, hjeq]

/-- Deletion of the maximum entry `Fin.last n` from `u : Equiv.Perm (Fin (n + 1))`. -/
def removeMax {n : ℕ} (u : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) where
  toFun i :=
    ⟨(u ((u.symm (Fin.last n)).succAbove i)).val, by
      have hne : u ((u.symm (Fin.last n)).succAbove i) ≠ Fin.last n := fun h ↦
        (u.symm (Fin.last n)).succAbove_ne i (u.injective (h.trans (u.apply_symm_apply _).symm))
      have := (u ((u.symm (Fin.last n)).succAbove i)).isLt
      have hval := Fin.val_ne_of_ne hne; rw [Fin.val_last] at hval; omega⟩
  invFun k :=
    predAboveNe (u.symm (Fin.last n)) (u.symm k.castSucc) fun h ↦
      Fin.castSucc_ne_last k (by simpa using congrArg u h)
  left_inv i := by simp
  right_inv k := by ext; simp

@[simp]
theorem val_removeMax {n : ℕ} (u : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    (removeMax u i).val = (u ((u.symm (Fin.last n)).succAbove i)).val := rfl

@[simp, grind =]
theorem removeMax_ins {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) :
    removeMax (ins p w) = w := by ext i; simp

@[simp, grind =]
theorem ins_removeMax {n : ℕ} (u : Equiv.Perm (Fin (n + 1))) :
    ins (u.symm (Fin.last n)) (removeMax u) = u := by
  refine Equiv.ext fun x ↦ (u.symm (Fin.last n)).succAboveCases (by simp) (fun i ↦ ?_) x
  apply Fin.ext; simp

/-- Equivalence `(p, w) ↦ ins p w` decomposing `Equiv.Perm (Fin (n + 1))` by the position of
`Fin.last n`. -/
def insEquiv (n : ℕ) : (Fin (n + 1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun pw := ins pw.1 pw.2
  invFun u := (u.symm (Fin.last n), removeMax u)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := ins_removeMax

@[simp]
theorem ins_eq_ins_iff {n : ℕ} {p₁ p₂ : Fin (n + 1)} {w₁ w₂ : Equiv.Perm (Fin n)} :
    ins p₁ w₁ = ins p₂ w₂ ↔ p₁ = p₂ ∧ w₁ = w₂ :=
  ⟨fun h ↦ Prod.mk.inj ((insEquiv n).injective h), fun ⟨hp, hw⟩ ↦ hp ▸ hw ▸ rfl⟩

@[simp]
theorem ins_last_one (n : ℕ) : ins (Fin.last n) (1 : Equiv.Perm (Fin n)) = 1 := by
  refine Equiv.ext fun x ↦ (Fin.last n).succAboveCases (by simp) (fun i ↦ ?_) x
  have h := ins_apply_succAbove (Fin.last n) (1 : Equiv.Perm (Fin n)) i
  simpa only [Fin.succAbove_last, Equiv.Perm.coe_one, id_eq] using h

theorem tailPairSwap_inv_aux {n : ℕ} (q j : Fin (n + 1)) :
    (let y : Fin (n + 1) :=
      if j.val ≤ q.val then j
      else if (j.val - (q.val + 1)) % 2 = 0 then
        if h : j.val + 1 < n + 1 then ⟨j.val + 1, h⟩ else j
      else ⟨j.val - 1, by omega⟩
    if y.val ≤ q.val then y
    else if (y.val - (q.val + 1)) % 2 = 0 then
      if h : y.val + 1 < n + 1 then ⟨y.val + 1, h⟩ else y
    else ⟨y.val - 1, by omega⟩) = j := by
  let f (x : Fin (n + 1)) : Fin (n + 1) :=
    if x.val ≤ q.val then x
    else if (x.val - (q.val + 1)) % 2 = 0 then
      if h : x.val + 1 < n + 1 then ⟨x.val + 1, h⟩ else x
    else ⟨x.val - 1, by omega⟩
  have hval (x : Fin (n + 1)) : (f x).val =
      if x.val ≤ q.val then x.val
      else if (x.val - (q.val + 1)) % 2 = 0 then
        if x.val + 1 < n + 1 then x.val + 1 else x.val
      else x.val - 1 := by
    dsimp only [f]; split_ifs <;> rfl
  change f (f j) = j
  apply Fin.ext
  have hj := j.isLt
  rw [hval, hval]
  split_ifs <;> omega

/-- Involution swapping adjacent index pairs `(q + 1, q + 2), (q + 3, q + 4), …` after `q`. -/
def tailPairSwap {n : ℕ} (q : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun j :=
    if j.val ≤ q.val then j
    else if (j.val - (q.val + 1)) % 2 = 0 then
      if h : j.val + 1 < n + 1 then ⟨j.val + 1, h⟩ else j
    else ⟨j.val - 1, by omega⟩
  invFun j :=
    if j.val ≤ q.val then j
    else if (j.val - (q.val + 1)) % 2 = 0 then
      if h : j.val + 1 < n + 1 then ⟨j.val + 1, h⟩ else j
    else ⟨j.val - 1, by omega⟩
  left_inv := tailPairSwap_inv_aux q
  right_inv := tailPairSwap_inv_aux q

@[simp]
theorem tailPairSwap_apply_self {n : ℕ} (q j : Fin (n + 1)) :
    tailPairSwap q (tailPairSwap q j) = j :=
  tailPairSwap_inv_aux q j

@[simp]
theorem tailPairSwap_mul_self {n : ℕ} (q : Fin (n + 1)) :
    tailPairSwap q * tailPairSwap q = 1 :=
  Equiv.ext (tailPairSwap_apply_self q)

theorem val_tailPairSwap {n : ℕ} (q j : Fin (n + 1)) :
    (tailPairSwap q j).val =
      if j.val ≤ q.val then j.val
      else if (j.val - (q.val + 1)) % 2 = 0 then
        if j.val + 1 < n + 1 then j.val + 1 else j.val
      else j.val - 1 := by
  simp only [tailPairSwap, Equiv.coe_fn_mk]
  split_ifs <;> rfl

@[simp]
theorem tailPairSwap_of_le {n : ℕ} {q j : Fin (n + 1)} (hj : j ≤ q) :
    tailPairSwap q j = j := by
  ext; rw [val_tailPairSwap]; exact ite_eq_left hj

@[simp]
theorem tailPairSwap_last (n : ℕ) : tailPairSwap (Fin.last n) = 1 :=
  Equiv.ext fun j ↦ tailPairSwap_of_le (Fin.le_last j)

/-- Insertion-swapping map $\mathrm{inss}_q : \mathfrak{S}_n \to \mathfrak{S}_{n+1}$ inserting
`Fin.last n` at position `q` and swapping consecutive adjacent pairs after `q`. -/
def inss {n : ℕ} (q : Fin (n + 1)) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  ins q w * tailPairSwap q

theorem inss_def {n : ℕ} (q : Fin (n + 1)) (w : Equiv.Perm (Fin n)) :
    inss q w = ins q w * tailPairSwap q := rfl

@[simp]
theorem inss_mul_tailPairSwap {n : ℕ} (q : Fin (n + 1)) (w : Equiv.Perm (Fin n)) :
    inss q w * tailPairSwap q = ins q w := by
  rw [inss, mul_assoc, tailPairSwap_mul_self, mul_one]

@[simp, grind =]
theorem inss_apply_same {n : ℕ} (q : Fin (n + 1)) (w : Equiv.Perm (Fin n)) :
    inss q w q = Fin.last n := by simp [inss]

@[simp, grind =]
theorem inss_symm_last {n : ℕ} (q : Fin (n + 1)) (w : Equiv.Perm (Fin n)) :
    (inss q w).symm (Fin.last n) = q :=
  (inss q w).injective (by simp)

@[simp]
theorem inss_last {n : ℕ} (w : Equiv.Perm (Fin n)) :
    inss (Fin.last n) w = ins (Fin.last n) w := by simp [inss]

theorem inss_last_one (n : ℕ) : inss (Fin.last n) (1 : Equiv.Perm (Fin n)) = 1 := by simp

@[simp]
theorem inss_eq_inss_iff {n : ℕ} {q₁ q₂ : Fin (n + 1)} {w₁ w₂ : Equiv.Perm (Fin n)} :
    inss q₁ w₁ = inss q₂ w₂ ↔ q₁ = q₂ ∧ w₁ = w₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hq, hw⟩ ↦ hq ▸ hw ▸ rfl⟩
  have hq : q₁ = q₂ := by
    simpa using congrArg (fun u : Equiv.Perm (Fin (n + 1)) ↦ u.symm (Fin.last n)) h
  subst hq
  have hins : ins q₁ w₁ = ins q₁ w₂ := by simpa using congrArg (· * tailPairSwap q₁) h
  exact ⟨rfl, (ins_eq_ins_iff.mp hins).2⟩

theorem removeMax_inss_mul_tailPairSwap {n : ℕ} (q : Fin (n + 1)) (w : Equiv.Perm (Fin n)) :
    removeMax (inss q w * tailPairSwap q) = w := by simp

theorem inss_removeMax_mul_tailPairSwap {n : ℕ} (u : Equiv.Perm (Fin (n + 1))) :
    let q := u.symm (Fin.last n)
    inss q (removeMax (u * tailPairSwap q)) = u := by
  intro q
  have hsymm : (u * tailPairSwap q).symm (Fin.last n) = q :=
    (u * tailPairSwap q).injective (by simp [q])
  calc
    inss q (removeMax (u * tailPairSwap q)) =
        ins ((u * tailPairSwap q).symm (Fin.last n)) (removeMax (u * tailPairSwap q)) *
          tailPairSwap q := by rw [inss, hsymm]
    _ = u * tailPairSwap q * tailPairSwap q := by rw [ins_removeMax]
    _ = u := by rw [mul_assoc, tailPairSwap_mul_self, mul_one]

theorem inss_apply_of_lt {n : ℕ} (q : Fin (n + 1)) (w : Equiv.Perm (Fin n)) {j : Fin (n + 1)}
    (hj : j < q) : inss q w j = (w ⟨j.val, by omega⟩).castSucc := by
  rw [inss, Equiv.Perm.mul_apply, tailPairSwap_of_le hj.le, ins_apply_of_lt q w hj]

theorem inss_apply_of_gt_odd {n : ℕ} (q : Fin (n + 1)) (w : Equiv.Perm (Fin n))
    (hq : Even (n - q.val)) {j : Fin (n + 1)} (hj : q < j) (hodd : (j.val - q.val) % 2 = 1) :
    inss q w j = (w ⟨j.val, by
      obtain ⟨r, hr⟩ := hq; have := j.isLt; have := Fin.lt_def.mp hj; omega⟩).castSucc := by
  obtain ⟨r, hr⟩ := hq
  have hjlt' := j.isLt; have hqj : q.val < j.val := hj
  have hjlt : j.val + 1 < n + 1 := by omega
  have hswap : tailPairSwap q j = ⟨j.val + 1, hjlt⟩ := by
    apply Fin.ext; rw [val_tailPairSwap]; dsimp only; split_ifs <;> omega
  rw [inss, Equiv.Perm.mul_apply, hswap,
    ins_apply_of_gt q w (Fin.lt_def.mpr (by change q.val < j.val + 1; omega))]
  rfl

theorem inss_apply_of_gt_even {n : ℕ} (q : Fin (n + 1)) (w : Equiv.Perm (Fin n))
    {j : Fin (n + 1)} (hj : q < j) (heven : (j.val - q.val) % 2 = 0) :
    inss q w j =
      (w ⟨j.val - 2, by have := j.isLt; have : q.val < j.val := hj; omega⟩).castSucc := by
  have hqj : q.val < j.val := hj; have hjlt := j.isLt
  have hswap : tailPairSwap q j = ⟨j.val - 1, by omega⟩ := by
    apply Fin.ext; rw [val_tailPairSwap]; dsimp only; split_ifs <;> omega
  rw [inss, Equiv.Perm.mul_apply, hswap,
    ins_apply_of_gt q w (Fin.lt_def.mpr (by change q.val < j.val - 1; omega))]
  rfl

/-- Upper-rank count formula for `ins p w`. -/
theorem card_rank_ins {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) (a b : Fin (n + 1)) :
    (Finset.univ.filter fun k : Fin (n + 1) ↦ k ≤ a ∧ b ≤ ins p w k).card =
      if h : a < p then
        (Finset.univ.filter fun x : Fin n ↦ x.val < a.val ∧ b ≤ (w x).castSucc).card +
          if b ≤ (w ⟨a.val, by omega⟩).castSucc then 1 else 0
      else
        1 + (Finset.univ.filter fun x : Fin n ↦ x.val < a.val ∧ b ≤ (w x).castSucc).card := by
  simp only [Finset.card_filter, Fin.sum_univ_succAbove _ p, ins_apply_same, ins_apply_succAbove,
    Fin.le_last, and_true]
  by_cases hap : a < p
  · rw [dite_eq_left hap, ite_eq_right (not_le.mpr hap), zero_add]
    have hsum :
        (∑ i : Fin n, if p.succAbove i ≤ a ∧ b ≤ (w i).castSucc then 1 else 0) =
          ∑ i : Fin n, if i.val ≤ a.val ∧ b ≤ (w i).castSucc then 1 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ if_congr (and_congr_left fun _ ↦ by
        simp only [Fin.succAbove, Fin.le_def, Fin.lt_def, Fin.val_castSucc]
        by_cases h : i.val < p.val <;> simp only [h, ↓reduceIte, Fin.val_castSucc, Fin.val_succ];
          omega) rfl rfl
    rw [hsum]
    let a' : Fin n := ⟨a.val, by omega⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a')]
    congr 1
    · rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin n))
        (fun x : Fin n ↦ if x.val < a.val ∧ b ≤ (w x).castSucc then 1 else 0)
        (Finset.mem_univ a')]
      have ha' : (if a'.val < a.val ∧ b ≤ (w a').castSucc then 1 else 0) = 0 := by simp [a']
      rw [ha', add_zero]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x.val ≠ a.val := Fin.val_ne_of_ne (Finset.mem_erase.mp hx).1
      exact if_congr (and_congr_left fun _ ↦ by omega) rfl rfl
    · simp [a']
  · rw [dite_eq_right hap, ite_eq_left (not_lt.mp hap)]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ if_congr (and_congr_left fun _ ↦ by
      simp only [Fin.succAbove, Fin.le_def, Fin.lt_def, Fin.val_castSucc]
      by_cases h : i.val < p.val <;> simp only [h, ↓reduceIte, Fin.val_castSucc, Fin.val_succ] <;>
        omega) rfl rfl

/-- Strong Bruhat order is preserved and reflected by inserting the maximum element at the same
position. -/
theorem ins_bruhatLE_ins_iff {n : ℕ} (i : Fin (n + 1)) (v w : Equiv.Perm (Fin n)) :
    (permCoxeterSystem (n + 1)).BruhatLE (ins i v) (ins i w) ↔
      (permCoxeterSystem n).BruhatLE v w := by
  rw [Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_le,
    Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_le]
  constructor
  · intro h a b
    have hi := h (i.succAbove a) b.castSucc
    simp only [Finset.card_filter] at hi ⊢
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ i] at hi
    simp only [ins_apply_same, ins_apply_succAbove, Fin.le_last, and_true,
      Fin.succAbove_le_succAbove_iff, Fin.castSucc_le_castSucc_iff] at hi
    omega
  · intro h a b
    have hlt_le (m : ℕ) (hm : m ≤ n) :
        (Finset.univ.filter fun x : Fin n ↦ x.val < m ∧ b ≤ (v x).castSucc).card ≤
          (Finset.univ.filter fun x : Fin n ↦ x.val < m ∧ b ≤ (w x).castSucc).card := by
      rcases eq_or_ne b (Fin.last n) with rfl | hbne
      · have hemp (u : Equiv.Perm (Fin n)) :
            (Finset.univ.filter fun x : Fin n ↦ x.val < m ∧ Fin.last n ≤ (u x).castSucc) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun x _ ⟨_, hle⟩ ↦
            Fin.castSucc_ne_last (u x) (Fin.le_antisymm (Fin.le_last _) hle)
        rw [hemp v, hemp w]
      · rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp
        · have hbval : b.val < n := by
            have := b.isLt; have hne := Fin.val_ne_of_ne hbne; rw [Fin.val_last] at hne; omega
          have hfilt (u : Equiv.Perm (Fin n)) :
              (Finset.univ.filter fun x : Fin n ↦ x.val < m ∧ b ≤ (u x).castSucc) =
                Finset.univ.filter fun x ↦ x ≤ ⟨m - 1, by omega⟩ ∧ ⟨b.val, hbval⟩ ≤ u x := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
              Fin.val_castSucc]; omega
          rw [hfilt v, hfilt w]; exact h _ _
    rw [card_rank_ins, card_rank_ins]
    by_cases hai : a < i
    · rw [dite_eq_left hai, dite_eq_left hai]
      have hadd (u : Equiv.Perm (Fin n)) :
          (Finset.univ.filter fun x : Fin n ↦ x.val < a.val ∧ b ≤ (u x).castSucc).card +
              (if b ≤ (u ⟨a.val, by omega⟩).castSucc then 1 else 0) =
            (Finset.univ.filter fun x : Fin n ↦ x.val < a.val + 1 ∧ b ≤ (u x).castSucc).card := by
        let a' : Fin n := ⟨a.val, by omega⟩
        simp only [Finset.card_filter]
        rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin n))
            (fun x : Fin n ↦ if x.val < a.val + 1 ∧ b ≤ (u x).castSucc then 1 else 0)
            (Finset.mem_univ a'),
          ← Finset.sum_erase_add (Finset.univ : Finset (Fin n))
            (fun x : Fin n ↦ if x.val < a.val ∧ b ≤ (u x).castSucc then 1 else 0)
            (Finset.mem_univ a')]
        have ha0 : (if a'.val < a.val ∧ b ≤ (u a').castSucc then 1 else 0) = 0 := by simp [a']
        have ha1 : (if a'.val < a.val + 1 ∧ b ≤ (u a').castSucc then 1 else 0) =
            if b ≤ (u ⟨a.val, by omega⟩).castSucc then 1 else 0 := by simp [a']
        rw [ha0, ha1, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne := Fin.val_ne_of_ne (Finset.mem_erase.mp hx).1
        exact if_congr (and_congr_left fun _ ↦ by dsimp only [a'] at hne; omega) rfl rfl
      rw [hadd v, hadd w]
      exact hlt_le (a.val + 1) (by omega)
    · rw [dite_eq_right hai, dite_eq_right hai]
      exact Nat.add_le_add_left (hlt_le a.val (by omega)) 1

/-- Moving the inserted maximum element leftwards increases strong Bruhat order:
if $v \le w$ in Bruhat order and $j \le i$, then $\mathrm{ins}_i(v) \le \mathrm{ins}_j(w)$. -/
theorem ins_bruhatLE_ins {n : ℕ} {v w : Equiv.Perm (Fin n)} {i j : Fin (n + 1)}
    (hvw : (permCoxeterSystem n).BruhatLE v w) (hji : j ≤ i) :
    (permCoxeterSystem (n + 1)).BruhatLE (ins i v) (ins j w) := by
  refine ((ins_bruhatLE_ins_iff i v w).mpr hvw).trans ?_
  rw [Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_le]
  intro a b
  rw [card_rank_ins, card_rank_ins]
  by_cases h1 : a < i
  · rw [dite_eq_left h1]
    by_cases h2 : a < j
    · rw [dite_eq_left h2]
    · rw [dite_eq_right h2]; split_ifs <;> omega
  · rw [dite_eq_right h1, dite_eq_right (fun h2 : a < j ↦ h1 (h2.trans_le hji))]

private theorem mem_ins_threshold_iff {m t : ℕ} (ht : t ≤ m) (w : Equiv.Perm (Fin (m + 1))) :
    (∀ x : Fin (m + 1), x.val < t → (w x).val < t) ↔
      ∃ (i : Fin (m + 1)) (a : Equiv.Perm (Fin m)),
        t ≤ i.val ∧ (∀ y : Fin m, y.val < t → (a y).val < t) ∧ ins i a = w := by
  constructor
  · intro hw
    let i := w.symm (Fin.last m)
    let a := removeMax w
    have hi : t ≤ i.val := by
      by_contra hlt
      have hwi := hw i (Nat.lt_of_not_ge hlt)
      simp only [i, Equiv.apply_symm_apply, Fin.val_last] at hwi; omega
    refine ⟨i, a, hi, fun y hy ↦ ?_, ins_removeMax w⟩
    have hsucc : (i.succAbove y).val = y.val := by
      rw [Fin.succAbove_of_castSucc_lt _ _
        (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; exact lt_of_lt_of_le hy hi))]
      rfl
    simpa [a, i, hsucc] using hw (i.succAbove y) (hsucc ▸ hy)
  · rintro ⟨i, a, hi, ha, rfl⟩ x hx
    have hxi : x < i := Fin.lt_def.mpr (lt_of_lt_of_le hx hi)
    rw [ins_apply_of_lt i a hxi, Fin.val_castSucc]
    exact ha ⟨x.val, by omega⟩ hx

/-- Inductive decomposition of $\mathfrak{A}_{2k+1}$ from $\mathfrak{A}_{2k}$ via $\mathrm{ins}_i$
for $i \in \{k, \dots, 2k\}$. -/
theorem mem_setAn_odd_iff {k : ℕ} {w : Equiv.Perm (Fin (2 * k + 1))} :
    w ∈ setAn (2 * k + 1) ↔
      ∃ (i : Fin (2 * k + 1)) (a : Equiv.Perm (Fin (2 * k))),
        k ≤ i.val ∧ a ∈ setAn (2 * k) ∧ ins i a = w := by
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k) / 2 = k := by omega
  simp only [mem_setAn, h1, h2]; exact mem_ins_threshold_iff (by omega) w

/-- Finset form of the inductive decomposition of $\mathfrak{A}_{2k+1}$ from $\mathfrak{A}_{2k}$. -/
theorem setAn_odd_eq_image_ins (k : ℕ) :
    setAn (2 * k + 1) =
      ((Finset.univ.filter fun i : Fin (2 * k + 1) ↦ k ≤ i.val) ×ˢ setAn (2 * k)).image
        fun ia ↦ ins ia.1 ia.2 := by
  ext w
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, mem_setAn_odd_iff]
  tauto

/-- Inductive decomposition of $\mathfrak{A}_{2k+2}$ from $\tilde{\mathfrak{A}}_{2k+1}$ via
$\mathrm{ins}_i$ for $i \in \{k + 1, \dots, 2k + 1\}$. -/
theorem mem_setAn_even_iff {k : ℕ} {w : Equiv.Perm (Fin (2 * k + 2))} :
    w ∈ setAn (2 * k + 2) ↔
      ∃ (i : Fin (2 * k + 2)) (a : Equiv.Perm (Fin (2 * k + 1))),
        k + 1 ≤ i.val ∧ a ∈ setTildeAn (2 * k + 1) ∧ ins i a = w := by
  have h1 : (2 * k + 2) / 2 = k + 1 := by omega
  simp only [mem_setAn, mem_setTildeAn, h1]; exact mem_ins_threshold_iff (by omega) w

/-- Finset form of the inductive decomposition of $\mathfrak{A}_{2k+2}$ from
$\tilde{\mathfrak{A}}_{2k+1}$. -/
theorem setAn_even_eq_image_ins (k : ℕ) :
    setAn (2 * k + 2) =
      ((Finset.univ.filter fun i : Fin (2 * k + 2) ↦ k + 1 ≤ i.val) ×ˢ
        setTildeAn (2 * k + 1)).image fun ia ↦ ins ia.1 ia.2 := by
  ext w
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, mem_setAn_even_iff]
  tauto

/-- Inductive decomposition of $\mathfrak{B}_{n+1}$ from $\mathfrak{B}_n$ via $\mathrm{inss}_j$ for
indices $j$ of the same $0$-based parity as $n$. -/
theorem mem_setBn_succ_iff {n : ℕ} {u : Equiv.Perm (Fin (n + 1))} :
    u ∈ setBn (n + 1) ↔
      ∃ (j : Fin (n + 1)) (b : Equiv.Perm (Fin n)),
        j.val % 2 = n % 2 ∧ b ∈ setBn n ∧ inss j b = u := by
  constructor
  · intro hu
    let j := u.symm (Fin.last n)
    let b := removeMax (u * tailPairSwap j)
    have hjpar : j.val % 2 = n % 2 := by simpa [j] using (mem_setBn.mp hu j).symm
    have heven : Even (n - j.val) := by have := j.isLt; exact Nat.even_iff.mpr (by omega)
    have hsymm : (u * tailPairSwap j).symm (Fin.last n) = j :=
      (u * tailPairSwap j).injective (by simp [j])
    refine ⟨j, b, hjpar, mem_setBn.mpr fun i ↦ ?_, inss_removeMax_mul_tailPairSwap u⟩
    have hbval : (b i).val = (u (tailPairSwap j (j.succAbove i))).val := by simp [b, hsymm]
    rw [hbval, mem_setBn.mp hu]
    by_cases hij : i.val < j.val
    · have hsucc : j.succAbove i = ⟨i.val, by omega⟩ := by
        ext; rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by exact hij))]; rfl
      rw [hsucc, tailPairSwap_of_le (Fin.le_def.mpr hij.le)]
    · have hsucc : (j.succAbove i).val = i.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by exact Nat.le_of_not_lt hij))]
        rfl
      obtain ⟨r, hr⟩ := heven; have hilt := i.isLt
      rw [val_tailPairSwap, hsucc]
      split_ifs <;> omega
  · rintro ⟨j, b, hjpar, hb, rfl⟩
    refine mem_setBn.mpr fun k ↦ ?_
    have heven : Even (n - j.val) := by have := j.isLt; exact Nat.even_iff.mpr (by omega)
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · rw [inss_apply_of_lt j b hkj, Fin.val_castSucc]
      exact mem_setBn.mp hb ⟨k.val, by omega⟩
    · simpa using hjpar.symm
    · have hjk_val : j.val < k.val := hjk
      rcases Nat.mod_two_eq_zero_or_one (k.val - j.val) with hmod | hmod
      · rw [inss_apply_of_gt_even j b hjk hmod, Fin.val_castSucc,
          mem_setBn.mp hb ⟨k.val - 2, by have := k.isLt; omega⟩]
        dsimp only; omega
      · rw [inss_apply_of_gt_odd j b heven hjk hmod, Fin.val_castSucc,
          mem_setBn.mp hb ⟨k.val, by obtain ⟨r, hr⟩ := heven; have := k.isLt; omega⟩]

/-- Finset decomposition of $\mathfrak{B}_{n+1}$ when $n$ is even. -/
theorem setBn_succ_of_even {n : ℕ} (hn : Even n) :
    setBn (n + 1) =
      ((Finset.univ.filter fun j : Fin (n + 1) ↦ Even j.val) ×ˢ setBn n).image
        fun jb ↦ inss jb.1 jb.2 := by
  have hn0 : n % 2 = 0 := Nat.even_iff.mp hn
  ext u
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, mem_setBn_succ_iff, hn0, Nat.even_iff]
  tauto

/-- Finset decomposition of $\mathfrak{B}_{n+1}$ when $n$ is odd. -/
theorem setBn_succ_of_odd {n : ℕ} (hn : Odd n) :
    setBn (n + 1) =
      ((Finset.univ.filter fun j : Fin (n + 1) ↦ Odd j.val) ×ˢ setBn n).image
        fun jb ↦ inss jb.1 jb.2 := by
  have hn1 : n % 2 = 1 := Nat.odd_iff.mp hn
  ext u
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, mem_setBn_succ_iff, hn1, Nat.odd_iff]
  tauto

private theorem card_filter_gt {n : ℕ} (p : Fin (n + 1)) :
    (Finset.univ.filter fun j : Fin (n + 1) ↦ p < j).card = n - p.val := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (p := fun j : Fin (n + 1) ↦ j.val < p.val + 1)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [Fin.card_filter_val_lt, Nat.min_eq_right p.isLt] at h
  have heq : (Finset.univ.filter fun j : Fin (n + 1) ↦ p < j) =
      Finset.univ.filter fun j : Fin (n + 1) ↦ ¬ j.val < p.val + 1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
  rw [heq]; omega

/-- Exact inversion-count shift under maximum insertion: inserting `Fin.last n` at position `p`
adds `n - p.val` inversions. -/
theorem length_ins {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) :
    (permCoxeterSystem (n + 1)).length (ins p w) =
      (permCoxeterSystem n).length w + (n - p.val) := by
  rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion,
    ← Finset.inversions_univ, ← Finset.inversions_univ,
    Finset.card_univ_inversions_eq_comp_succAbove (ins p w) p]
  have hcomp : Finset.univ.inversions ((ins p w : Fin (n + 1) → Fin (n + 1)) ∘ p.succAbove) =
      Finset.univ.inversions w := by ext ⟨x, y⟩; simp [Finset.mem_inversions]
  have hleft : (Finset.univ.filter fun i : Fin (n + 1) ↦ i < p ∧ ins p w p < ins p w i) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ ⟨_, hlt⟩ ↦
      (Fin.le_last _).not_gt (ins_apply_same p w ▸ hlt)
  have hright : (Finset.univ.filter fun j : Fin (n + 1) ↦ p < j ∧ ins p w j < ins p w p) =
      Finset.univ.filter fun j : Fin (n + 1) ↦ p < j :=
    Finset.filter_congr fun j _ ↦ ⟨And.left, fun hpj ↦ ⟨hpj, ins_apply_same p w ▸
      lt_of_le_of_ne (Fin.le_last _) fun heq ↦
        hpj.ne' ((ins p w).injective (heq.trans (ins_apply_same p w).symm))⟩⟩
  rw [hcomp, hleft, hright, card_filter_gt p, Finset.card_empty, add_zero]

/-- Coxeter length of `tailPairSwap q`: equals `(n - q.val) / 2`. -/
theorem length_tailPairSwap {n : ℕ} (q : Fin (n + 1)) :
    (permCoxeterSystem (n + 1)).length (tailPairSwap q) = (n - q.val) / 2 := by
  rw [permCoxeterSystem_length_eq_card_inversion]
  let r := (n - q.val) / 2
  let φ : Fin r → Fin (n + 1) × Fin (n + 1) :=
    fun t ↦ (⟨q.val + 1 + 2 * t.val, by omega⟩, ⟨q.val + 2 + 2 * t.val, by omega⟩)
  have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ by
    have := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1.val) h
    ext; dsimp only [φ] at this; omega
  have hset : (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
        p.1 < p.2 ∧ tailPairSwap q p.2 < tailPairSwap q p.1) =
      (Finset.univ : Finset (Fin r)).image φ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def]
    refine ⟨fun ⟨hab, hswap⟩ ↦ ?_, fun ⟨t, hφ⟩ ↦ ?_⟩
    · have ha : (tailPairSwap q a).val ≤ a.val + 1 ∧ ((tailPairSwap q a).val = a.val + 1 →
          q.val < a.val ∧ (a.val - (q.val + 1)) % 2 = 0 ∧ a.val + 1 < n + 1) := by
        rw [val_tailPairSwap]; split_ifs <;> omega
      have hb : b.val ≤ (tailPairSwap q b).val + 1 ∧ (b.val = (tailPairSwap q b).val + 1 →
          q.val < b.val ∧ (b.val - (q.val + 1)) % 2 = 1) := by
        rw [val_tailPairSwap]; split_ifs <;> omega
      obtain ⟨hqa, hmod, halt⟩ := ha.2 (by omega)
      refine ⟨⟨(a.val - (q.val + 1)) / 2, by omega⟩, Prod.ext ?_ ?_⟩ <;>
        (ext; dsimp only [φ]; omega)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hφ.symm
      refine ⟨by dsimp only [φ]; omega, ?_⟩
      have := t.isLt; rw [val_tailPairSwap, val_tailPairSwap]; dsimp only [φ]; split_ifs <;> omega
  rw [hset, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]

/-- Lower bound on inversions of $\mathrm{inss}_q(w)$ when $n - q.\mathrm{val}$ is even. -/
theorem length_inss_ge {n : ℕ} {q : Fin (n + 1)} (hq : Even (n - q.val))
    (w : Equiv.Perm (Fin n)) :
    (permCoxeterSystem n).length w + (n - q.val) / 2 ≤
      (permCoxeterSystem (n + 1)).length (inss q w) := by
  obtain ⟨r, hr⟩ := hq
  have hmul := (permCoxeterSystem (n + 1)).length_mul_le (inss q w) (tailPairSwap q)
  rw [inss_mul_tailPairSwap, length_ins, length_tailPairSwap, hr] at hmul; omega

/-- Strict inversion lower bound for $\mathrm{inss}_q(1)$ when $q.\mathrm{val} < n$. -/
theorem length_inss_one_gt {n : ℕ} {q : Fin (n + 1)} (hq : q.val < n) :
    (permCoxeterSystem n).length (1 : Equiv.Perm (Fin n)) + (n - q.val) / 2 <
      (permCoxeterSystem (n + 1)).length (inss q 1) := by
  rw [CoxeterSystem.length_one, zero_add, permCoxeterSystem_length_eq_card_inversion]
  let s : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦ q < j
  have hinj : Function.Injective (fun j : Fin (n + 1) ↦ (q, j)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsub : s.image (fun j ↦ (q, j)) ⊆ Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
      p.1 < p.2 ∧ inss q (1 : Equiv.Perm (Fin n)) p.2 < inss q (1 : Equiv.Perm (Fin n)) p.1 := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hqj : q < j := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqj, ?_⟩
    dsimp only; rw [inss_apply_same]
    exact lt_of_le_of_ne (Fin.le_last _) fun heq ↦
      hqj.ne' ((inss q 1).injective (heq.trans (inss_apply_same q 1).symm))
  have hle := (Finset.card_image_of_injective s hinj).symm ▸ Finset.card_le_card hsub
  have hs : s.card = n - q.val := card_filter_gt q
  omega

/-! ### Section 3: Upside-Down and Reversal Maps $U$, $R$, and $RU$ -/

/-- Upside-down involution $U(w) = w_0 w$ complementing each entry in `Fin n`. -/
def mapU {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := Fin.revPerm * w

theorem mapU_def {n : ℕ} (w : Equiv.Perm (Fin n)) : mapU w = Fin.revPerm * w := rfl

@[simp, grind =]
theorem mapU_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : mapU w i = Fin.rev (w i) := rfl

@[simp]
theorem mapU_mapU {n : ℕ} (w : Equiv.Perm (Fin n)) : mapU (mapU w) = w := by ext i; simp

theorem mapU_involutive (n : ℕ) : Function.Involutive (mapU (n := n)) := mapU_mapU

/-- Reversal involution $R(w) = w w_0$ reversing the one-line word of `w` in `Fin n`. -/
def mapR {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := w * Fin.revPerm

theorem mapR_def {n : ℕ} (w : Equiv.Perm (Fin n)) : mapR w = w * Fin.revPerm := rfl

@[simp, grind =]
theorem mapR_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : mapR w i = w (Fin.rev i) := rfl

@[simp]
theorem mapR_mapR {n : ℕ} (w : Equiv.Perm (Fin n)) : mapR (mapR w) = w := by ext i; simp

theorem mapR_involutive (n : ℕ) : Function.Involutive (mapR (n := n)) := mapR_mapR

/-- Composite upside-down reversal automorphism $RU(w) = w_0 w w_0$. -/
def mapRU {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := Fin.revPerm * w * Fin.revPerm

theorem mapRU_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    mapRU w = Fin.revPerm * w * Fin.revPerm := rfl

@[simp, grind =]
theorem mapRU_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    mapRU w i = Fin.rev (w (Fin.rev i)) := rfl

@[simp]
theorem mapU_mapR {n : ℕ} (w : Equiv.Perm (Fin n)) : mapU (mapR w) = mapRU w := by
  simp [mapU, mapR, mapRU, mul_assoc]

@[simp]
theorem mapR_mapU {n : ℕ} (w : Equiv.Perm (Fin n)) : mapR (mapU w) = mapRU w := rfl

@[simp]
theorem mapRU_mapRU {n : ℕ} (w : Equiv.Perm (Fin n)) : mapRU (mapRU w) = w := by ext i; simp

theorem mapRU_involutive (n : ℕ) : Function.Involutive (mapRU (n := n)) := mapRU_mapRU

@[simp]
theorem mapRU_one (n : ℕ) : mapRU (1 : Equiv.Perm (Fin n)) = 1 := by ext i; simp

@[simp]
theorem mapRU_eq_one_iff {n : ℕ} {w : Equiv.Perm (Fin n)} : mapRU w = 1 ↔ w = 1 :=
  ⟨fun h ↦ by rw [← mapRU_mapRU w, h, mapRU_one], fun h ↦ h ▸ mapRU_one n⟩

@[simp]
theorem mapRU_mul {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    mapRU (u * v) = mapRU u * mapRU v := by ext i; simp

/-- $RU$ maps $\mathfrak{A}_n$ into $\tilde{\mathfrak{A}}_n$. -/
theorem mapRU_mem_setTildeAn {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setAn n) :
    mapRU w ∈ setTildeAn n := by
  refine mem_setTildeAn.mpr fun i hi ↦ ?_
  have hwrev := (half_le_val_iff_of_mem_setAn hw (Fin.rev i)).mpr (by simp [Fin.val_rev]; omega)
  have := (w (Fin.rev i)).isLt; simp only [mapRU_apply, Fin.val_rev]; omega

/-- $RU$ maps $\tilde{\mathfrak{A}}_n$ into $\mathfrak{A}_n$. -/
theorem mapRU_mem_setAn {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setTildeAn n) :
    mapRU w ∈ setAn n := by
  refine mem_setAn.mpr fun i hi ↦ ?_
  have hwrev :=
    (ceil_half_le_val_iff_of_mem_setTildeAn hw (Fin.rev i)).mpr (by simp [Fin.val_rev]; omega)
  have := (w (Fin.rev i)).isLt; simp only [mapRU_apply, Fin.val_rev]; omega

theorem mapRU_mem_setTildeAn_iff {n : ℕ} {w : Equiv.Perm (Fin n)} :
    mapRU w ∈ setTildeAn n ↔ w ∈ setAn n :=
  ⟨fun h ↦ mapRU_mapRU w ▸ mapRU_mem_setAn h, mapRU_mem_setTildeAn⟩

theorem mapRU_mem_setAn_iff {n : ℕ} {w : Equiv.Perm (Fin n)} :
    mapRU w ∈ setAn n ↔ w ∈ setTildeAn n :=
  ⟨fun h ↦ mapRU_mapRU w ▸ mapRU_mem_setTildeAn h, mapRU_mem_setAn⟩

/-- $RU$ stabilizes $\mathfrak{B}_n$. -/
theorem mapRU_mem_setBn {n : ℕ} {u : Equiv.Perm (Fin n)} (hu : u ∈ setBn n) :
    mapRU u ∈ setBn n := by
  refine mem_setBn.mpr fun j ↦ ?_
  have hpar := mem_setBn.mp hu (Fin.rev j); have := j.isLt; have := (u (Fin.rev j)).isLt
  simp only [mapRU_apply, Fin.val_rev] at hpar ⊢; omega

theorem mapRU_mem_setBn_iff {n : ℕ} {u : Equiv.Perm (Fin n)} :
    mapRU u ∈ setBn n ↔ u ∈ setBn n :=
  ⟨fun h ↦ mapRU_mapRU u ▸ mapRU_mem_setBn h, mapRU_mem_setBn⟩

/-- $RU$ restricts to a bijection from $\mathfrak{A}_n$ to $\tilde{\mathfrak{A}}_n$. -/
theorem bijOn_mapRU_setAn (n : ℕ) : Set.BijOn (mapRU (n := n)) (setAn n) (setTildeAn n) :=
  ⟨fun _ hw ↦ mapRU_mem_setTildeAn hw, (mapRU_involutive n).injective.injOn,
    fun w hw ↦ ⟨mapRU w, mapRU_mem_setAn hw, mapRU_mapRU w⟩⟩

theorem bijOn_mapRU_setTildeAn (n : ℕ) : Set.BijOn (mapRU (n := n)) (setTildeAn n) (setAn n) :=
  ⟨fun _ hw ↦ mapRU_mem_setAn hw, (mapRU_involutive n).injective.injOn,
    fun w hw ↦ ⟨mapRU w, mapRU_mem_setTildeAn hw, mapRU_mapRU w⟩⟩

/-- $RU$ restricts to a bijection (involution) from $\mathfrak{B}_n$ to itself. -/
theorem bijOn_mapRU_setBn (n : ℕ) : Set.BijOn (mapRU (n := n)) (setBn n) (setBn n) :=
  ⟨fun _ hu ↦ mapRU_mem_setBn hu, (mapRU_involutive n).injective.injOn,
    fun u hu ↦ ⟨mapRU u, mapRU_mem_setBn hu, mapRU_mapRU u⟩⟩

/-- Equivalence $\mathfrak{A}_n \simeq \tilde{\mathfrak{A}}_n$ induced by $RU$. -/
def mapRUSetAnEquiv (n : ℕ) : {w // w ∈ setAn n} ≃ {w // w ∈ setTildeAn n} where
  toFun w := ⟨mapRU w.1, mapRU_mem_setTildeAn w.2⟩
  invFun w := ⟨mapRU w.1, mapRU_mem_setAn w.2⟩
  left_inv w := Subtype.ext (mapRU_mapRU w.1)
  right_inv w := Subtype.ext (mapRU_mapRU w.1)

/-- Involution equivalence $\mathfrak{B}_n \simeq \mathfrak{B}_n$ induced by $RU$. -/
def mapRUSetBnEquiv (n : ℕ) : {u // u ∈ setBn n} ≃ {u // u ∈ setBn n} where
  toFun u := ⟨mapRU u.1, mapRU_mem_setBn u.2⟩
  invFun u := ⟨mapRU u.1, mapRU_mem_setBn u.2⟩
  left_inv u := Subtype.ext (mapRU_mapRU u.1)
  right_inv u := Subtype.ext (mapRU_mapRU u.1)

theorem mapRUSetBnEquiv_involutive (n : ℕ) : Function.Involutive (mapRUSetBnEquiv n) :=
  fun u ↦ Subtype.ext (mapRU_mapRU u.1)

private theorem card_filter_ge {m t : ℕ} (ht : t ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ t ≤ i.val).card = m - t := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun i : Fin m ↦ i.val < t)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h
  rw [Fin.card_filter_val_lt, Nat.min_eq_right ht] at h; omega

private theorem card_setAn_mutual :
    ∀ k : ℕ, (setAn (2 * k)).card = k.factorial * k.factorial ∧
      (setAn (2 * k + 1)).card = k.factorial * (k + 1).factorial
  | 0 => ⟨by decide, by decide⟩
  | k + 1 => by
    obtain ⟨_, hod⟩ := card_setAn_mutual k
    have htilde : (setTildeAn (2 * k + 1)).card = (setAn (2 * k + 1)).card :=
      Finset.card_bij (fun w _ ↦ mapRU w) (fun _ hw ↦ mapRU_mem_setAn hw)
        (fun _ _ _ _ h ↦ (mapRU_involutive _).injective h)
        (fun w hw ↦ ⟨mapRU w, mapRU_mem_setTildeAn hw, mapRU_mapRU w⟩)
    have hinj (m : ℕ) : Function.Injective (fun ia : Fin (m + 1) × Equiv.Perm (Fin m) ↦
        ins ia.1 ia.2) :=
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (ins_eq_ins_iff.mp h).1 (ins_eq_ins_iff.mp h).2
    have hev : (setAn (2 * (k + 1))).card = (k + 1).factorial * (k + 1).factorial := by
      change (setAn (2 * k + 2)).card = _
      rw [setAn_even_eq_image_ins, Finset.card_image_of_injective _ (hinj _), Finset.card_product,
        card_filter_ge (by omega), show 2 * k + 2 - (k + 1) = k + 1 by omega, htilde, hod,
        Nat.factorial_succ]; ring
    have hod' : (setAn (2 * (k + 1) + 1)).card = (k + 1).factorial * (k + 2).factorial := by
      rw [setAn_odd_eq_image_ins, Finset.card_image_of_injective _ (hinj _), Finset.card_product,
        card_filter_ge (by omega), show 2 * (k + 1) + 1 - (k + 1) = k + 2 by omega, hev,
        Nat.factorial_succ (k + 1)]; ring
    exact ⟨hev, hod'⟩

/-- Cardinality of $\mathfrak{A}_n$: $|\mathfrak{A}_n| = \lfloor n/2 \rfloor! \,
\lceil n/2 \rceil!$. -/
theorem card_setAn (n : ℕ) :
    (setAn n).card = (n / 2).factorial * ((n + 1) / 2).factorial := by
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
    exact (card_setAn_mutual k).1
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    exact (card_setAn_mutual k).2

/-- Cardinality of $\tilde{\mathfrak{A}}_n$: $|\tilde{\mathfrak{A}}_n| = \lfloor n/2 \rfloor! \,
\lceil n/2 \rceil!$. -/
theorem card_setTildeAn (n : ℕ) :
    (setTildeAn n).card = (n / 2).factorial * ((n + 1) / 2).factorial := by
  rw [← card_setAn]
  exact Finset.card_bij (fun w _ ↦ mapRU w) (fun _ hw ↦ mapRU_mem_setAn hw)
    (fun _ _ _ _ h ↦ (mapRU_involutive n).injective h)
    (fun w hw ↦ ⟨mapRU w, mapRU_mem_setTildeAn hw, mapRU_mapRU w⟩)

/-- Conjugation by $w_0$ ($RU$) preserves and reflects strong Bruhat order on
`Equiv.Perm (Fin n)`. -/
@[simp]
theorem bruhatLE_mapRU_iff {n : ℕ} {v w : Equiv.Perm (Fin n)} :
    (permCoxeterSystem n).BruhatLE (mapRU v) (mapRU w) ↔ (permCoxeterSystem n).BruhatLE v w :=
  Equiv.Perm.bruhatLE_conj_revPerm_iff

theorem mapRU_bruhatLE {n : ℕ} {v w : Equiv.Perm (Fin n)}
    (hvw : (permCoxeterSystem n).BruhatLE v w) :
    (permCoxeterSystem n).BruhatLE (mapRU v) (mapRU w) := bruhatLE_mapRU_iff.mpr hvw

/-- $RU$ preserves the number of inversions (Coxeter length). -/
@[simp]
theorem length_mapRU {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (permCoxeterSystem n).length (mapRU w) = (permCoxeterSystem n).length w := by
  have h1 := (Equiv.Perm.isLongest_revPerm n).length_mul_add_length (Fin.revPerm * w)
  have h2 := (Equiv.Perm.isLongest_revPerm n).length_mul_left_add_length w
  rw [mapRU_def]; omega

/-! ### Section 4: Induced Bijection Construction $\tilde{f}_n$ from $f_n$ -/

/-- Given any bijection $f : \mathfrak{A}_n \simeq \mathfrak{B}_n$, conjugation by $RU$ induces a
bijection $\tilde{f} : \tilde{\mathfrak{A}}_n \simeq \mathfrak{B}_n$ sending
$\tilde{w} \mapsto (f(\tilde{w}^{RU}))^{RU}$ with inverse $b \mapsto (f^{-1}(b^{RU}))^{RU}$. -/
def inducedTildeEquiv {n : ℕ}
    (f : {w // w ∈ setAn n} ≃ {u // u ∈ setBn n}) :
    {w // w ∈ setTildeAn n} ≃ {u // u ∈ setBn n} where
  toFun w := ⟨mapRU (f ⟨mapRU w.1, mapRU_mem_setAn w.2⟩).1, mapRU_mem_setBn (f _).2⟩
  invFun b := ⟨mapRU (f.symm ⟨mapRU b.1, mapRU_mem_setBn b.2⟩).1, mapRU_mem_setTildeAn (f.symm _).2⟩
  left_inv w := by ext1; simp only [mapRU_mapRU, Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv b := by ext1; simp only [mapRU_mapRU, Subtype.coe_eta, Equiv.apply_symm_apply]

@[simp]
theorem inducedTildeEquiv_apply_coe {n : ℕ}
    (f : {w // w ∈ setAn n} ≃ {u // u ∈ setBn n}) (w : {w // w ∈ setTildeAn n}) :
    (inducedTildeEquiv f w).1 = mapRU (f ⟨mapRU w.1, mapRU_mem_setAn w.2⟩).1 := rfl

@[simp]
theorem inducedTildeEquiv_symm_apply_coe {n : ℕ}
    (f : {w // w ∈ setAn n} ≃ {u // u ∈ setBn n}) (b : {u // u ∈ setBn n}) :
    ((inducedTildeEquiv f).symm b).1 = mapRU (f.symm ⟨mapRU b.1, mapRU_mem_setBn b.2⟩).1 := rfl

/-- `Set.BijOn` form of the induced $\tilde{f}_n$ construction. -/
theorem bijOn_mapRU_comp_mapRU {n : ℕ} {f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)}
    (hf : Set.BijOn f (setAn n) (setBn n)) :
    Set.BijOn (fun w ↦ mapRU (f (mapRU w))) (setTildeAn n) (setBn n) :=
  (bijOn_mapRU_setBn n).comp (hf.comp (bijOn_mapRU_setTildeAn n))

/-- Inheritance of Bruhat dominance from $f$ to $\tilde{f}$. -/
theorem bruhatLE_inducedTildeEquiv {n : ℕ} (f : {w // w ∈ setAn n} ≃ {u // u ∈ setBn n})
    (hf : ∀ w : {w // w ∈ setAn n}, (permCoxeterSystem n).BruhatLE w.1 (f w).1)
    (w : {w // w ∈ setTildeAn n}) :
    (permCoxeterSystem n).BruhatLE w.1 (inducedTildeEquiv f w).1 := by
  simpa using mapRU_bruhatLE (hf ⟨mapRU w.1, mapRU_mem_setAn w.2⟩)

/-- Inheritance of weak inversion growth from $f$ to $\tilde{f}$. -/
theorem length_le_inducedTildeEquiv {n : ℕ} (f : {w // w ∈ setAn n} ≃ {u // u ∈ setBn n})
    (hf : ∀ w : {w // w ∈ setAn n},
      (permCoxeterSystem n).length w.1 ≤ (permCoxeterSystem n).length (f w).1)
    (w : {w // w ∈ setTildeAn n}) :
    (permCoxeterSystem n).length w.1 ≤ (permCoxeterSystem n).length (inducedTildeEquiv f w).1 := by
  simpa using hf ⟨mapRU w.1, mapRU_mem_setAn w.2⟩

/-- Inheritance of strict inversion growth on non-identity elements from $f$ to $\tilde{f}$. -/
theorem length_lt_inducedTildeEquiv {n : ℕ} (f : {w // w ∈ setAn n} ≃ {u // u ∈ setBn n})
    (hf : ∀ w : {w // w ∈ setAn n}, w.1 ≠ 1 →
      (permCoxeterSystem n).length w.1 < (permCoxeterSystem n).length (f w).1)
    (w : {w // w ∈ setTildeAn n}) (hw : w.1 ≠ 1) :
    (permCoxeterSystem n).length w.1 < (permCoxeterSystem n).length (inducedTildeEquiv f w).1 := by
  simpa using hf ⟨mapRU w.1, mapRU_mem_setAn w.2⟩ (mt mapRU_eq_one_iff.mp hw)

/-! ### Section 5: Recursive Bijection $f_n$, $\tilde{f}_n$, and Explicit Inverse $g_n$ -/

/-- Recursive map $f_n : \mathrm{Perm}(\mathrm{Fin}\,n) \to \mathrm{Perm}(\mathrm{Fin}\,n)$
restricting on $\mathfrak{A}_n$ to the recursive parity-alternating bijection. -/
def fMap : (n : ℕ) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)
  | 0, w => w
  | m + 1, w =>
    if hw : w ∈ setAn (m + 1) then
      let p := w.symm (Fin.last m)
      let a := removeMax w
      if hm : m % 2 = 0 then
        have hlt : 2 * (p.val - m / 2) < m + 1 := by
          have hp : ¬ p.val < (m + 1) / 2 := fun h ↦ by
            have := mem_setAn.mp hw p h
            simp only [p, Equiv.apply_symm_apply, Fin.val_last] at this; omega
          have := p.isLt; omega
        inss ⟨2 * (p.val - m / 2), hlt⟩ (fMap m a)
      else
        have hlt : 2 * (p.val - (m / 2 + 1)) + 1 < m + 1 := by
          have hp : ¬ p.val < (m + 1) / 2 := fun h ↦ by
            have := mem_setAn.mp hw p h
            simp only [p, Equiv.apply_symm_apply, Fin.val_last] at this; omega
          have := p.isLt; omega
        inss ⟨2 * (p.val - (m / 2 + 1)) + 1, hlt⟩ (mapRU (fMap m (mapRU a)))
    else w

/-- Auxiliary induced map $\tilde{f}_n(\tilde{w}) = [f_n(\tilde{w}^{RU})]^{RU}$. -/
def fTildeMap (n : ℕ) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := mapRU (fMap n (mapRU w))

theorem fTildeMap_def (n : ℕ) (w : Equiv.Perm (Fin n)) :
    fTildeMap n w = mapRU (fMap n (mapRU w)) := rfl

@[simp]
theorem fMap_of_notMem_setAn {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∉ setAn n) :
    fMap n w = w := by
  cases n with
  | zero => exact absurd (one_mem_setAn 0) (Subsingleton.elim w 1 ▸ hw)
  | succ m => simp [fMap, hw]

/-- Odd recursive step of $f_{2k+1}$. -/
theorem fMap_odd_ins {k : ℕ} {p : Fin (2 * k + 1)} (hp : k ≤ p.val) {a : Equiv.Perm (Fin (2 * k))}
    (ha : a ∈ setAn (2 * k)) :
    fMap (2 * k + 1) (ins p a) =
      inss ⟨2 * (p.val - k), by have := p.isLt; omega⟩ (fMap (2 * k) a) := by
  have hw : ins p a ∈ setAn (2 * k + 1) := mem_setAn_odd_iff.mpr ⟨p, a, hp, ha, rfl⟩
  have hm : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp [fMap, hw, hm, hdiv]

/-- Even recursive step of $f_{2k+2}$. -/
theorem fMap_even_ins {k : ℕ} {q : Fin (2 * k + 2)} (hq : k + 1 ≤ q.val)
    {w : Equiv.Perm (Fin (2 * k + 1))} (hw : w ∈ setTildeAn (2 * k + 1)) :
    fMap (2 * k + 2) (ins q w) =
      inss ⟨2 * (q.val - (k + 1)) + 1, by have := q.isLt; omega⟩ (fTildeMap (2 * k + 1) w) := by
  have hu : ins q w ∈ setAn (2 * k + 2) := mem_setAn_even_iff.mpr ⟨q, w, hq, hw, rfl⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [fMap, fTildeMap, hu, hdiv]

/-- Explicit recursive inverse $g_n$ inverting $f_n$ on $\mathfrak{B}_n$. -/
def fInvMap : (n : ℕ) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)
  | 0, u => u
  | m + 1, u =>
    if hu : u ∈ setBn (m + 1) then
      let q := u.symm (Fin.last m)
      let b := removeMax (u * tailPairSwap q)
      if hm : m % 2 = 0 then
        have hlt : m / 2 + q.val / 2 < m + 1 := by have := q.isLt; omega
        ins ⟨m / 2 + q.val / 2, hlt⟩ (fInvMap m b)
      else
        have hlt : m / 2 + 1 + q.val / 2 < m + 1 := by
          have hpar : q.val % 2 = m % 2 := (mem_setBn.mp hu q).symm.trans (by simp [q])
          have := q.isLt; omega
        ins ⟨m / 2 + 1 + q.val / 2, hlt⟩ (mapRU (fInvMap m (mapRU b)))
    else u

/-- Auxiliary induced inverse $\tilde{f}_n^{-1}(b) = [f_n^{-1}(b^{RU})]^{RU}$. -/
def fTildeInvMap (n : ℕ) (b : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  mapRU (fInvMap n (mapRU b))

theorem fTildeInvMap_def (n : ℕ) (b : Equiv.Perm (Fin n)) :
    fTildeInvMap n b = mapRU (fInvMap n (mapRU b)) := rfl

/-- Odd-size explicit inverse formula. -/
theorem fInvMap_odd_inss {k : ℕ} {q : Fin (2 * k + 1)} (hq : q.val % 2 = 0)
    {b : Equiv.Perm (Fin (2 * k))} (hb : b ∈ setBn (2 * k)) :
    fInvMap (2 * k + 1) (inss q b) =
      ins ⟨k + q.val / 2, by have := q.isLt; omega⟩ (fInvMap (2 * k) b) := by
  have hu : inss q b ∈ setBn (2 * k + 1) := mem_setBn_succ_iff.mpr ⟨q, b, by omega, hb, rfl⟩
  have hm : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp [fInvMap, hu, hm, hdiv]

/-- Even-size explicit inverse formula. -/
theorem fInvMap_even_inss {k : ℕ} {p : Fin (2 * k + 2)} (hp : p.val % 2 = 1)
    {b : Equiv.Perm (Fin (2 * k + 1))} (hb : b ∈ setBn (2 * k + 1)) :
    fInvMap (2 * k + 2) (inss p b) =
      ins ⟨k + 1 + p.val / 2, by have := p.isLt; omega⟩ (fTildeInvMap (2 * k + 1) b) := by
  have hu : inss p b ∈ setBn (2 * k + 2) := mem_setBn_succ_iff.mpr ⟨p, b, by omega, hb, rfl⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [fInvMap, fTildeInvMap, hu, hdiv]

/-- Even-to-odd bijectivity step: if $f_{2k}$ restricts to a bijection
$\mathfrak{A}_{2k} \to \mathfrak{B}_{2k}$, then $f_{2k+1}$ restricts to a bijection
$\mathfrak{A}_{2k+1} \to \mathfrak{B}_{2k+1}$. -/
theorem fMap_odd_bijOn {k : ℕ}
    (hf : Set.BijOn (fMap (2 * k)) (setAn (2 * k)) (setBn (2 * k))) :
    Set.BijOn (fMap (2 * k + 1)) (setAn (2 * k + 1)) (setBn (2 * k + 1)) := by
  refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨p, a, hp, ha, rfl⟩ := mem_setAn_odd_iff.mp (Finset.mem_coe.mp hw)
    rw [fMap_odd_ins hp ha]
    exact Finset.mem_coe.mpr (mem_setBn_succ_iff.mpr
      ⟨⟨2 * (p.val - k), by have := p.isLt; omega⟩, fMap (2 * k) a, by dsimp only; omega,
        Finset.mem_coe.mp (hf.mapsTo ha), rfl⟩)
  · obtain ⟨p₁, a₁, hp₁, ha₁, rfl⟩ := mem_setAn_odd_iff.mp (Finset.mem_coe.mp hw₁)
    obtain ⟨p₂, a₂, hp₂, ha₂, rfl⟩ := mem_setAn_odd_iff.mp (Finset.mem_coe.mp hw₂)
    rw [fMap_odd_ins hp₁ ha₁, fMap_odd_ins hp₂ ha₂, inss_eq_inss_iff] at heq
    have hp : p₁ = p₂ := by have hval := congrArg Fin.val heq.1; dsimp only at hval; ext; omega
    exact hp ▸ hf.injOn ha₁ ha₂ heq.2 ▸ rfl
  · obtain ⟨q, b, hq, hb, rfl⟩ := mem_setBn_succ_iff.mp (Finset.mem_coe.mp hu)
    obtain ⟨a, ha, rfl⟩ := hf.surjOn hb
    let p : Fin (2 * k + 1) := ⟨k + q.val / 2, by have := q.isLt; omega⟩
    refine ⟨ins p a, mem_setAn_odd_iff.mpr ⟨p, a, by dsimp only [p]; omega, ha, rfl⟩, ?_⟩
    rw [fMap_odd_ins (by dsimp only [p]; omega) ha]; congr 1; ext; dsimp only [p]; omega

/-- Odd-to-even bijectivity step: if $f_{2k+1}$ restricts to a bijection
$\mathfrak{A}_{2k+1} \to \mathfrak{B}_{2k+1}$, then $f_{2k+2}$ restricts to a bijection
$\mathfrak{A}_{2k+2} \to \mathfrak{B}_{2k+2}$. -/
theorem fMap_even_bijOn {k : ℕ}
    (hf : Set.BijOn (fMap (2 * k + 1)) (setAn (2 * k + 1)) (setBn (2 * k + 1))) :
    Set.BijOn (fMap (2 * k + 2)) (setAn (2 * k + 2)) (setBn (2 * k + 2)) := by
  have htilde := bijOn_mapRU_comp_mapRU hf
  refine ⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ heq ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨q, w, hq, hw, rfl⟩ := mem_setAn_even_iff.mp (Finset.mem_coe.mp hu)
    rw [fMap_even_ins hq hw]
    exact Finset.mem_coe.mpr (mem_setBn_succ_iff.mpr
      ⟨⟨2 * (q.val - (k + 1)) + 1, by have := q.isLt; omega⟩, fTildeMap (2 * k + 1) w,
        by dsimp only; omega, Finset.mem_coe.mp (htilde.mapsTo hw), rfl⟩)
  · obtain ⟨q₁, w₁, hq₁, hw₁, rfl⟩ := mem_setAn_even_iff.mp (Finset.mem_coe.mp hu₁)
    obtain ⟨q₂, w₂, hq₂, hw₂, rfl⟩ := mem_setAn_even_iff.mp (Finset.mem_coe.mp hu₂)
    rw [fMap_even_ins hq₁ hw₁, fMap_even_ins hq₂ hw₂, inss_eq_inss_iff] at heq
    have hq : q₁ = q₂ := by have hval := congrArg Fin.val heq.1; dsimp only at hval; ext; omega
    exact hq ▸ htilde.injOn hw₁ hw₂ heq.2 ▸ rfl
  · obtain ⟨p, b, hp, hb, rfl⟩ := mem_setBn_succ_iff.mp (Finset.mem_coe.mp hv)
    obtain ⟨w, hw, rfl⟩ := htilde.surjOn hb
    let q : Fin (2 * k + 2) := ⟨k + 1 + p.val / 2, by have := p.isLt; omega⟩
    refine ⟨ins q w, mem_setAn_even_iff.mpr ⟨q, w, by dsimp only [q]; omega, hw, rfl⟩, ?_⟩
    rw [fMap_even_ins (by dsimp only [q]; omega) hw]; congr 1; ext; dsimp only [q]; omega

private theorem fMap_fInvMap_spec (n : ℕ) :
    (∀ w ∈ setAn n, fMap n w ∈ setBn n ∧ fInvMap n (fMap n w) = w) ∧
      (∀ u ∈ setBn n, fInvMap n u ∈ setAn n ∧ fMap n (fInvMap n u) = u) := by
  induction n with
  | zero =>
    exact ⟨fun w _ ↦ ⟨by rw [Subsingleton.elim (fMap 0 w) 1]; exact one_mem_setBn 0,
        Subsingleton.elim _ _⟩,
      fun u _ ↦ ⟨by rw [Subsingleton.elim (fInvMap 0 u) 1]; exact one_mem_setAn 0,
        Subsingleton.elim _ _⟩⟩
  | succ m ih =>
    rcases ih with ⟨ihA, ihB⟩
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      refine ⟨fun w hw ↦ ?_, fun u hu ↦ ?_⟩
      · obtain ⟨p, a, hp, ha, rfl⟩ := mem_setAn_odd_iff.mp hw
        obtain ⟨hfa, hinv_a⟩ := ihA a ha
        rw [fMap_odd_ins hp ha]
        let q : Fin (2 * k + 1) := ⟨2 * (p.val - k), by have := p.isLt; omega⟩
        refine ⟨mem_setBn_succ_iff.mpr ⟨q, fMap (2 * k) a, by dsimp only [q]; omega, hfa, rfl⟩, ?_⟩
        rw [fInvMap_odd_inss (by dsimp only [q]; omega) hfa, hinv_a]
        congr 1; ext; dsimp only [q]; omega
      · obtain ⟨q, b, hq, hb, rfl⟩ := mem_setBn_succ_iff.mp hu
        obtain ⟨hgb, hmap_b⟩ := ihB b hb
        rw [fInvMap_odd_inss (by omega) hb]
        let p : Fin (2 * k + 1) := ⟨k + q.val / 2, by have := q.isLt; omega⟩
        refine ⟨mem_setAn_odd_iff.mpr ⟨p, fInvMap (2 * k) b, by dsimp only [p]; omega, hgb, rfl⟩,
          ?_⟩
        rw [fMap_odd_ins (by dsimp only [p]; omega) hgb, hmap_b]
        congr 1; ext; dsimp only [p]; omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      have ihtildeA : ∀ w ∈ setTildeAn (2 * k + 1),
          fTildeMap (2 * k + 1) w ∈ setBn (2 * k + 1) ∧
            fTildeInvMap (2 * k + 1) (fTildeMap (2 * k + 1) w) = w := fun w hw ↦ by
        obtain ⟨hfw, hinv_w⟩ := ihA (mapRU w) (mapRU_mem_setAn hw)
        exact ⟨mapRU_mem_setBn hfw, by simp [fTildeMap, fTildeInvMap, hinv_w]⟩
      have ihtildeB : ∀ b ∈ setBn (2 * k + 1),
          fTildeInvMap (2 * k + 1) b ∈ setTildeAn (2 * k + 1) ∧
            fTildeMap (2 * k + 1) (fTildeInvMap (2 * k + 1) b) = b := fun b hb ↦ by
        obtain ⟨hgb, hmap_b⟩ := ihB (mapRU b) (mapRU_mem_setBn hb)
        exact ⟨mapRU_mem_setTildeAn hgb, by simp [fTildeMap, fTildeInvMap, hmap_b]⟩
      refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
      · obtain ⟨q, w, hq, hw, rfl⟩ := mem_setAn_even_iff.mp hu
        obtain ⟨hfw, hinv_w⟩ := ihtildeA w hw
        rw [fMap_even_ins hq hw]
        let p : Fin (2 * k + 2) := ⟨2 * (q.val - (k + 1)) + 1, by have := q.isLt; omega⟩
        refine ⟨mem_setBn_succ_iff.mpr ⟨p, fTildeMap (2 * k + 1) w, by dsimp only [p]; omega,
          hfw, rfl⟩, ?_⟩
        rw [fInvMap_even_inss (by dsimp only [p]; omega) hfw, hinv_w]
        congr 1; ext; dsimp only [p]; omega
      · obtain ⟨p, b, hp, hb, rfl⟩ := mem_setBn_succ_iff.mp hv
        obtain ⟨hgb, hmap_b⟩ := ihtildeB b hb
        rw [fInvMap_even_inss (by omega) hb]
        let q : Fin (2 * k + 2) := ⟨k + 1 + p.val / 2, by have := p.isLt; omega⟩
        refine ⟨mem_setAn_even_iff.mpr ⟨q, fTildeInvMap (2 * k + 1) b, by dsimp only [q]; omega,
          hgb, rfl⟩, ?_⟩
        rw [fMap_even_ins (by dsimp only [q]; omega) hgb, hmap_b]
        congr 1; ext; dsimp only [q]; omega

theorem fMap_mem_setBn {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setAn n) :
    fMap n w ∈ setBn n := ((fMap_fInvMap_spec n).1 w hw).1

theorem fInvMap_mem_setAn {n : ℕ} {u : Equiv.Perm (Fin n)} (hu : u ∈ setBn n) :
    fInvMap n u ∈ setAn n := ((fMap_fInvMap_spec n).2 u hu).1

@[simp] theorem fInvMap_fMap {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setAn n) :
    fInvMap n (fMap n w) = w := ((fMap_fInvMap_spec n).1 w hw).2

@[simp] theorem fMap_fInvMap {n : ℕ} {u : Equiv.Perm (Fin n)} (hu : u ∈ setBn n) :
    fMap n (fInvMap n u) = u := ((fMap_fInvMap_spec n).2 u hu).2

theorem fTildeMap_mem_setBn {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setTildeAn n) :
    fTildeMap n w ∈ setBn n := mapRU_mem_setBn (fMap_mem_setBn (mapRU_mem_setAn hw))

theorem fTildeInvMap_mem_setTildeAn {n : ℕ} {b : Equiv.Perm (Fin n)} (hb : b ∈ setBn n) :
    fTildeInvMap n b ∈ setTildeAn n := mapRU_mem_setTildeAn (fInvMap_mem_setAn (mapRU_mem_setBn hb))

@[simp] theorem fTildeInvMap_fTildeMap {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setTildeAn n) :
    fTildeInvMap n (fTildeMap n w) = w := by
  simp [fTildeMap, fTildeInvMap, fInvMap_fMap (mapRU_mem_setAn hw)]

@[simp] theorem fTildeMap_fTildeInvMap {n : ℕ} {b : Equiv.Perm (Fin n)} (hb : b ∈ setBn n) :
    fTildeMap n (fTildeInvMap n b) = b := by
  simp [fTildeMap, fTildeInvMap, fMap_fInvMap (mapRU_mem_setBn hb)]

/-- Well-definedness and bijectivity of $f_n : \mathfrak{A}_n \to \mathfrak{B}_n$. -/
theorem fMap_bijOn (n : ℕ) : Set.BijOn (fMap n) (setAn n) (setBn n) :=
  ⟨fun _ hw ↦ fMap_mem_setBn hw,
    fun _ hw₁ _ hw₂ h ↦ by rw [← fInvMap_fMap hw₁, h, fInvMap_fMap hw₂],
    fun u hu ↦ ⟨fInvMap n u, fInvMap_mem_setAn hu, fMap_fInvMap hu⟩⟩

/-- Bijectivity of the induced map $\tilde{f}_n : \tilde{\mathfrak{A}}_n \to \mathfrak{B}_n$. -/
theorem fTildeMap_bijOn (n : ℕ) : Set.BijOn (fTildeMap n) (setTildeAn n) (setBn n) :=
  bijOn_mapRU_comp_mapRU (fMap_bijOn n)

/-- Bundled equivalence $f_n : \mathfrak{A}_n \simeq \mathfrak{B}_n$. -/
def fEquiv (n : ℕ) : {w // w ∈ setAn n} ≃ {u // u ∈ setBn n} where
  toFun w := ⟨fMap n w.1, fMap_mem_setBn w.2⟩
  invFun u := ⟨fInvMap n u.1, fInvMap_mem_setAn u.2⟩
  left_inv w := Subtype.ext (fInvMap_fMap w.2)
  right_inv u := Subtype.ext (fMap_fInvMap u.2)

@[simp] theorem fEquiv_apply_coe (n : ℕ) (w : {w // w ∈ setAn n}) :
    (fEquiv n w).1 = fMap n w.1 := rfl

@[simp] theorem fEquiv_symm_apply_coe (n : ℕ) (u : {u // u ∈ setBn n}) :
    ((fEquiv n).symm u).1 = fInvMap n u.1 := rfl

/-- Bundled equivalence $\tilde{f}_n : \tilde{\mathfrak{A}}_n \simeq \mathfrak{B}_n$. -/
def fTildeEquiv (n : ℕ) : {w // w ∈ setTildeAn n} ≃ {u // u ∈ setBn n} :=
  inducedTildeEquiv (fEquiv n)

@[simp] theorem fTildeEquiv_apply_coe (n : ℕ) (w : {w // w ∈ setTildeAn n}) :
    (fTildeEquiv n w).1 = fTildeMap n w.1 := rfl

@[simp] theorem fTildeEquiv_symm_apply_coe (n : ℕ) (b : {u // u ∈ setBn n}) :
    ((fTildeEquiv n).symm b).1 = fTildeInvMap n b.1 := rfl

/-- Cardinality of $\mathfrak{B}_n$: $|\mathfrak{B}_n| = \lfloor n/2 \rfloor! \,
\lceil n/2 \rceil!$. -/
theorem card_setBn (n : ℕ) :
    (setBn n).card = (n / 2).factorial * ((n + 1) / 2).factorial := by
  rw [← card_setAn]
  exact Finset.card_bij (fun u _ ↦ fInvMap n u) (fun _ hu ↦ fInvMap_mem_setAn hu)
    (fun _ hu₁ _ hu₂ h ↦ by rw [← fMap_fInvMap hu₁, h, fMap_fInvMap hu₂])
    (fun w hw ↦ ⟨fMap n w, fMap_mem_setBn hw, fInvMap_fMap hw⟩)

/-! ### Section 6: Identity Preservation, Base Cases, and Strict Inversion Inequality -/

/-- $f_n$ sends the identity permutation to the identity permutation. -/
@[simp]
theorem fMap_one (n : ℕ) : fMap n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have h := fMap_odd_ins (p := Fin.last (2 * k)) (by simp; omega) (one_mem_setAn (2 * k))
      rw [ins_last_one, ih] at h
      have hlast : (⟨2 * ((Fin.last (2 * k)).val - k), by simp; omega⟩ : Fin (2 * k + 1)) =
          Fin.last (2 * k) := by ext; simp; omega
      rw [h, hlast, inss_last_one]
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      have htilde : fTildeMap (2 * k + 1) 1 = 1 := by simp [fTildeMap, ih]
      have h := fMap_even_ins (q := Fin.last (2 * k + 1)) (by simp; omega)
        (one_mem_setTildeAn (2 * k + 1))
      rw [ins_last_one, htilde] at h
      have hlast :
          (⟨2 * ((Fin.last (2 * k + 1)).val - (k + 1)) + 1, by simp; omega⟩ : Fin (2 * k + 2)) =
            Fin.last (2 * k + 1) := by ext; simp; omega
      rw [h, hlast, inss_last_one]

/-- $\tilde{f}_n$ sends the identity permutation to the identity permutation. -/
@[simp] theorem fTildeMap_one (n : ℕ) : fTildeMap n 1 = 1 := by simp [fTildeMap]

@[simp] theorem fInvMap_one (n : ℕ) : fInvMap n 1 = 1 := by
  simpa using fInvMap_fMap (one_mem_setAn n)

@[simp] theorem fTildeInvMap_one (n : ℕ) : fTildeInvMap n 1 = 1 := by simp [fTildeInvMap]

@[simp] theorem fMap_eq_one_iff {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setAn n) :
    fMap n w = 1 ↔ w = 1 :=
  ⟨fun h ↦ by rw [← fInvMap_fMap hw, h, fInvMap_one], fun h ↦ h ▸ fMap_one n⟩

@[simp] theorem fTildeMap_eq_one_iff {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setTildeAn n) :
    fTildeMap n w = 1 ↔ w = 1 :=
  ⟨fun h ↦ by rw [← fTildeInvMap_fTildeMap hw, h, fTildeInvMap_one], fun h ↦ h ▸ fTildeMap_one n⟩

/-- Explicit enumeration of $\mathfrak{A}_4 = \{1234, 1243, 2134, 2143\}$. -/
theorem setAn_four_eq :
    setAn 4 = {1, Equiv.swap 2 3, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3} := by decide

/-- Base-case evaluation of $f_4$ on $\mathfrak{A}_4$:
$1234 \mapsto 1234$, $1243 \mapsto 1432$, $2134 \mapsto 3214$, and $2143 \mapsto 3412$. -/
theorem fMap_four_values :
    fMap 4 1 = 1 ∧
      fMap 4 (Equiv.swap 2 3) = Equiv.swap 1 3 ∧
      fMap 4 (Equiv.swap 0 1) = Equiv.swap 0 2 ∧
      fMap 4 (Equiv.swap 0 1 * Equiv.swap 2 3) = Equiv.swap 0 2 * Equiv.swap 1 3 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Worked $n = 5$ example $f_5(21534) = 52341$ and $f_5^{-1}(52341) = 21534$. -/
theorem fMap_five_example :
    let w : Equiv.Perm (Fin 5) := ins 2 (Equiv.swap 0 1)
    let u : Equiv.Perm (Fin 5) := inss 0 (Equiv.swap 0 2)
    w ∈ setAn 5 ∧ u ∈ setBn 5 ∧ fMap 5 w = u ∧ fInvMap 5 u = w := by decide

/-- Transfer of Bruhat dominance from `fMap n` on $\mathfrak{A}_n$ to `fTildeMap n` on
$\tilde{\mathfrak{A}}_n$. -/
theorem bruhatLE_fTildeMap_of_forall_setAn {n : ℕ}
    (h : ∀ w ∈ setAn n, (permCoxeterSystem n).BruhatLE w (fMap n w))
    {w : Equiv.Perm (Fin n)} (hw : w ∈ setTildeAn n) :
    (permCoxeterSystem n).BruhatLE w (fTildeMap n w) :=
  bruhatLE_inducedTildeEquiv (fEquiv n) (fun v ↦ h v.1 v.2) ⟨w, hw⟩

theorem length_le_fTildeMap_of_forall_setAn {n : ℕ}
    (h : ∀ w ∈ setAn n, (permCoxeterSystem n).length w ≤ (permCoxeterSystem n).length (fMap n w))
    {w : Equiv.Perm (Fin n)} (hw : w ∈ setTildeAn n) :
    (permCoxeterSystem n).length w ≤ (permCoxeterSystem n).length (fTildeMap n w) :=
  length_le_inducedTildeEquiv (fEquiv n) (fun v ↦ h v.1 v.2) ⟨w, hw⟩

theorem length_lt_fTildeMap_of_forall_setAn {n : ℕ}
    (h : ∀ w ∈ setAn n, w ≠ 1 →
      (permCoxeterSystem n).length w < (permCoxeterSystem n).length (fMap n w))
    {w : Equiv.Perm (Fin n)} (hw : w ∈ setTildeAn n) (hne : w ≠ 1) :
    (permCoxeterSystem n).length w < (permCoxeterSystem n).length (fTildeMap n w) :=
  length_lt_inducedTildeEquiv (fEquiv n) (fun v hv ↦ h v.1 v.2 hv) ⟨w, hw⟩ hne

/-- **Strict inversion inequality**: for every non-identity permutation $w \in \mathfrak{A}_n
\setminus \{1\}$, $\mathrm{inv}(w) < \mathrm{inv}(f_n(w))$. -/
theorem length_lt_fMap {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setAn n) (hne : w ≠ 1) :
    (permCoxeterSystem n).length w < (permCoxeterSystem n).length (fMap n w) := by
  induction n with
  | zero => exact absurd (Subsingleton.elim w 1) hne
  | succ m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      obtain ⟨p, a, hp, ha, rfl⟩ := mem_setAn_odd_iff.mp hw
      rw [fMap_odd_ins hp ha, length_ins]
      let q : Fin (2 * k + 1) := ⟨2 * (p.val - k), by have := p.isLt; omega⟩
      have heven : Even (2 * k - q.val) := ⟨2 * k - p.val, by dsimp only [q]; omega⟩
      have hdiv : (2 * k - q.val) / 2 = 2 * k - p.val := by dsimp only [q]; omega
      rcases eq_or_ne a 1 with rfl | hane
      · have hplast : p ≠ Fin.last (2 * k) := fun hp_eq ↦ hne (hp_eq ▸ ins_last_one (2 * k))
        have hplt : p.val < 2 * k :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) (Fin.val_ne_of_ne hplast)
        have hgt := length_inss_one_gt (q := q) (by dsimp only [q]; omega)
        rw [CoxeterSystem.length_one, zero_add, hdiv] at hgt
        simpa [CoxeterSystem.length_one, fMap_one, q] using hgt
      · have hge := length_inss_ge heven (fMap (2 * k) a)
        rw [hdiv] at hge; exact lt_of_lt_of_le (Nat.add_lt_add_right (ih ha hane) _) hge
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      obtain ⟨q, u, hq, hu, rfl⟩ := mem_setAn_even_iff.mp hw
      rw [fMap_even_ins hq hu, length_ins]
      let p : Fin (2 * k + 2) := ⟨2 * (q.val - (k + 1)) + 1, by have := q.isLt; omega⟩
      have heven : Even (2 * k + 1 - p.val) := ⟨2 * k + 1 - q.val, by dsimp only [p]; omega⟩
      have hdiv : (2 * k + 1 - p.val) / 2 = 2 * k + 1 - q.val := by dsimp only [p]; omega
      rcases eq_or_ne u 1 with rfl | hune
      · have hqlast : q ≠ Fin.last (2 * k + 1) := fun hq_eq ↦
          hne (hq_eq ▸ ins_last_one (2 * k + 1))
        have hqlt : q.val < 2 * k + 1 :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp q.isLt) (Fin.val_ne_of_ne hqlast)
        have hgt := length_inss_one_gt (q := p) (by dsimp only [p]; omega)
        rw [CoxeterSystem.length_one, zero_add, hdiv] at hgt
        simpa [CoxeterSystem.length_one, fTildeMap_one, p] using hgt
      · have hlt_u := length_lt_fTildeMap_of_forall_setAn (fun _ hv hvne ↦ ih hv hvne) hu hune
        have hge := length_inss_ge heven (fTildeMap (2 * k + 1) u)
        rw [hdiv] at hge; exact lt_of_lt_of_le (Nat.add_lt_add_right hlt_u _) hge

/-- Weak inversion inequality on all of $\mathfrak{A}_n$. -/
theorem length_le_fMap {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setAn n) :
    (permCoxeterSystem n).length w ≤ (permCoxeterSystem n).length (fMap n w) := by
  rcases eq_or_ne w 1 with rfl | hne
  · simp
  · exact (length_lt_fMap hw hne).le

/-- Strict inversion inequality for $\tilde{f}_n$ on $\tilde{\mathfrak{A}}_n \setminus \{1\}$. -/
theorem length_lt_fTildeMap {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setTildeAn n)
    (hne : w ≠ 1) :
    (permCoxeterSystem n).length w < (permCoxeterSystem n).length (fTildeMap n w) :=
  length_lt_fTildeMap_of_forall_setAn (fun _ hv hvne ↦ length_lt_fMap hv hvne) hw hne

/-- Weak inversion inequality for $\tilde{f}_n$ on $\tilde{\mathfrak{A}}_n$. -/
theorem length_le_fTildeMap {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setTildeAn n) :
    (permCoxeterSystem n).length w ≤ (permCoxeterSystem n).length (fTildeMap n w) :=
  length_le_fTildeMap_of_forall_setAn (fun _ hv ↦ length_le_fMap hv) hw

/-- Bruhat non-dominance corollary: for every non-identity permutation $w \in \mathfrak{A}_n
\setminus \{1\}$, $f_n(w) \not\le w$ in strong Bruhat order. -/
theorem not_fMap_bruhatLE {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setAn n) (hne : w ≠ 1) :
    ¬ (permCoxeterSystem n).BruhatLE (fMap n w) w :=
  fun hle ↦ hle.length_le.not_gt (length_lt_fMap hw hne)

end Papers.arxiv_2610_04809
