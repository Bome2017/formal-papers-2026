module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Deng, Samuel McCauley, Aidin
   Niaparast, Helia Niaparast, Bennett Ptak, Shirel Quintanilla, Shikha Singh, Nathan Vosburg,
   "Incremental Strongly Connected Components with Predictions", arXiv:2604.26062,
   https://arxiv.org/abs/2604.26062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.NormNum

/-!
# Binary Split Recursion Tree of Subproblems

This module formalizes the divide-and-conquer recursion tree on `(0, m]` from Section 2.2
of *Incremental Strongly Connected Components with Predictions* (`arXiv:2604.26062`):

- `Subproblem`: interval `[l, r]` with `mid`, `width`, `threshold`, `leftChild`, `rightChild`,
  and exact half-open partition membership `inInterval`.
- `InTree m d I`: depth-indexed binary split tree on `(0, m]` for arbitrary `m ≥ 1`, with
  width bounds `m / 2^d ≤ I.width ≤ m / 2^d + 1`, depth bound `d ≤ Nat.clog 2 m`, and
  same-depth disjointness.
- `pathTo m t`, `lca m t₁ t₂`, `lcaDepth m t₁ t₂`: root-to-leaf paths and lowest common
  ancestors with complete structural characterizations.
-/

public section

namespace Papers.arxiv_2604_26062

/-! ### Binary split recursion tree of subproblems -/

/-- A subproblem interval `[l, r]` in the divide-and-conquer recursion tree (Section 2.2). -/
@[ext]
structure Subproblem where
  /-- Left endpoint $\ell$. -/
  l : ℕ
  /-- Right endpoint $r$. -/
  r : ℕ
  deriving DecidableEq, Repr

namespace Subproblem

/-- The midpoint $x = \lfloor (\ell + r) / 2 \rfloor$ of a subproblem. -/
@[expose] def mid (I : Subproblem) : ℕ := (I.l + I.r) / 2

/-- The width $r - \ell$ of a subproblem. -/
@[expose] def width (I : Subproblem) : ℕ := I.r - I.l

/-- The threshold time used by `I`: `I.mid` for internal subproblems (`2 ≤ I.width`),
and `I.r` for leaf subproblems (`I.width = 1`). -/
@[expose] def threshold (I : Subproblem) : ℕ :=
  if 2 ≤ I.width then I.mid else I.r

/-- The left child $[\ell, x]$ of an internal subproblem. -/
@[expose] def leftChild (I : Subproblem) : Subproblem := ⟨I.l, I.mid⟩

/-- The right child $[x, r]$ of an internal subproblem. -/
@[expose] def rightChild (I : Subproblem) : Subproblem := ⟨I.mid, I.r⟩

/-- Width of a subproblem equals `I.r - I.l`. -/
theorem width_eq (I : Subproblem) : I.width = I.r - I.l := rfl

/-- Midpoint of a subproblem equals `(I.l + I.r) / 2`. -/
theorem mid_eq (I : Subproblem) : I.mid = (I.l + I.r) / 2 := rfl

/-- For an internal subproblem (`2 ≤ I.width`), `I.threshold = I.mid`. -/
theorem threshold_of_two_le {I : Subproblem} (h : 2 ≤ I.width) : I.threshold = I.mid := by
  simp [threshold, h]

/-- For a leaf subproblem (`I.width < 2`), `I.threshold = I.r`. -/
theorem threshold_of_lt_two {I : Subproblem} (h : I.width < 2) : I.threshold = I.r := by
  have hnot : ¬ 2 ≤ I.width := by omega
  simp [threshold, hnot]

/-- Left endpoint of `I.leftChild`. -/
theorem leftChild_l (I : Subproblem) : I.leftChild.l = I.l := rfl

/-- Right endpoint of `I.leftChild`. -/
theorem leftChild_r (I : Subproblem) : I.leftChild.r = I.mid := rfl

/-- Left endpoint of `I.rightChild`. -/
theorem rightChild_l (I : Subproblem) : I.rightChild.l = I.mid := rfl

/-- Right endpoint of `I.rightChild`. -/
theorem rightChild_r (I : Subproblem) : I.rightChild.r = I.r := rfl

/-- Left child of an internal subproblem has width at least `1`. -/
theorem leftChild_width_pos {I : Subproblem} (h : 2 ≤ I.width) : 1 ≤ I.leftChild.width := by
  simp only [width, leftChild, mid] at h ⊢; omega

/-- Right child of an internal subproblem has width at least `1`. -/
theorem rightChild_width_pos {I : Subproblem} (h : 2 ≤ I.width) : 1 ≤ I.rightChild.width := by
  simp only [width, rightChild, mid] at h ⊢; omega

/-- Half-open interval membership matching the tree's exact partition of `[0, m]`:
`c ≤ I.r` when `I.l = 0` (covering self-loops with combining time `0`), and
`I.l < c ∧ c ≤ I.r` when `I.l > 0`. -/
def inInterval (I : Subproblem) (c : ℕ) : Prop :=
  if I.l = 0 then c ≤ I.r else I.l < c ∧ c ≤ I.r

/-- Characterization of `inInterval` for decidability and rewriting. -/
theorem inInterval_iff (I : Subproblem) (c : ℕ) :
    I.inInterval c ↔ (if I.l = 0 then c ≤ I.r else I.l < c ∧ c ≤ I.r) :=
  Iff.rfl

instance (I : Subproblem) (c : ℕ) : Decidable (I.inInterval c) :=
  decidable_of_iff _ (inInterval_iff I c).symm

/-- Half-open membership implies closed-interval membership `I.l ≤ c ∧ c ≤ I.r`. -/
theorem inInterval_imp_closed {I : Subproblem} {c : ℕ} (h : I.inInterval c) :
    I.l ≤ c ∧ c ≤ I.r := by
  unfold inInterval at h
  split_ifs at h with hl
  · exact ⟨hl ▸ Nat.zero_le c, h⟩
  · exact ⟨le_of_lt h.1, h.2⟩

/-- For positive `c > 0`, `I.inInterval c` is simply `I.l < c ∧ c ≤ I.r`. -/
theorem inInterval_iff_of_pos {I : Subproblem} {c : ℕ} (hc : 0 < c) :
    I.inInterval c ↔ I.l < c ∧ c ≤ I.r := by
  unfold inInterval
  split_ifs with hl
  · rw [hl]; simp [hc]
  · rfl

/-- For an internal subproblem (`2 ≤ I.width`), `I.l < I.mid < I.r`. -/
theorem l_lt_mid {I : Subproblem} (h : 2 ≤ I.width) : I.l < I.mid := by
  simp only [width, mid] at h ⊢; omega

/-- For an internal subproblem (`2 ≤ I.width`), `I.mid < I.r`. -/
theorem mid_lt_r {I : Subproblem} (h : 2 ≤ I.width) : I.mid < I.r := by
  simp only [width, mid] at h ⊢; omega

/-- For any positive-width subproblem (`1 ≤ I.width`), `I.l < I.threshold`. -/
theorem l_lt_threshold {I : Subproblem} (h : 1 ≤ I.width) : I.l < I.threshold := by
  unfold threshold
  split_ifs with h2
  · exact l_lt_mid h2
  · simp only [width] at h; omega

/-- For any subproblem, `I.threshold ≤ I.r`. -/
theorem threshold_le_r (I : Subproblem) : I.threshold ≤ I.r := by
  unfold threshold
  split_ifs with h2
  · exact le_of_lt (mid_lt_r h2)
  · exact le_rfl

/-- Splitting `inInterval` on the left child. -/
theorem inInterval_leftChild_iff {I : Subproblem} (h : 2 ≤ I.width) (c : ℕ) :
    I.leftChild.inInterval c ↔ I.inInterval c ∧ c ≤ I.mid := by
  have hmid : I.mid < I.r := mid_lt_r h
  unfold inInterval leftChild
  simp only
  split_ifs with hl <;> omega

/-- Splitting `inInterval` on the right child. -/
theorem inInterval_rightChild_iff {I : Subproblem} (h : 2 ≤ I.width) (c : ℕ) :
    I.rightChild.inInterval c ↔ I.inInterval c ∧ I.mid < c := by
  have hlm : I.l < I.mid := l_lt_mid h
  have hm0 : I.mid ≠ 0 := by omega
  unfold inInterval rightChild
  simp only [hm0, ↓reduceIte]
  split_ifs with hl <;> omega

end Subproblem

/-- `InTree m d I` asserts that subproblem `I` occurs at depth `d` in the binary split
recursion tree on `(0, m]`. -/
inductive InTree (m : ℕ) : ℕ → Subproblem → Prop
  | root (hm : 0 < m) : InTree m 0 ⟨0, m⟩
  | left {d : ℕ} {I : Subproblem} (hI : InTree m d I) (hw : 2 ≤ I.width) :
      InTree m (d + 1) I.leftChild
  | right {d : ℕ} {I : Subproblem} (hI : InTree m d I) (hw : 2 ≤ I.width) :
      InTree m (d + 1) I.rightChild

/-- Every node in `InTree m d I` has `I.l < I.r ≤ m` (positive width within `[0, m]`). -/
theorem InTree.bounds {m d : ℕ} {I : Subproblem} (h : InTree m d I) :
    I.l < I.r ∧ I.r ≤ m := by
  induction h with
  | root hm => exact ⟨hm, le_rfl⟩
  | left _ hw ih =>
    exact ⟨Subproblem.l_lt_mid hw, le_trans (le_of_lt (Subproblem.mid_lt_r hw)) ih.2⟩
  | right _ hw ih =>
    exact ⟨Subproblem.mid_lt_r hw, ih.2⟩

/-- Every node in `InTree m d I` has width at least `1`. -/
theorem InTree.one_le_width {m d : ℕ} {I : Subproblem} (h : InTree m d I) : 1 ≤ I.width := by
  have := h.bounds.1
  simp only [Subproblem.width]
  omega

/-- Every node at depth `d` in `InTree m` has width in `{m / 2^d, m / 2^d + 1}` (in fact
`m / 2^d ≤ I.width` and `I.width ≤ (m + 2^d - 1) / 2^d`). -/
theorem InTree.width_bounds {m d : ℕ} {I : Subproblem} (h : InTree m d I) :
    m / 2 ^ d ≤ I.width ∧ I.width ≤ (m + 2 ^ d - 1) / 2 ^ d := by
  induction h with
  | root hm =>
    simp [Subproblem.width]
  | @left d I _ hw ih =>
    have hwl : I.leftChild.width = I.width / 2 := by
      simp only [Subproblem.width, Subproblem.leftChild, Subproblem.mid]
      omega
    rw [hwl, pow_succ]
    have hpow : 0 < 2 ^ d := Nat.two_pow_pos d
    have h1 : m / (2 ^ d * 2) = (m / 2 ^ d) / 2 := (Nat.div_div_eq_div_mul m (2 ^ d) 2).symm
    have h2 : (m + 2 ^ d * 2 - 1) / (2 ^ d * 2) = ((m + 2 ^ d - 1) / 2 ^ d + 1) / 2 := by
      rw [← Nat.div_div_eq_div_mul]
      have : m + 2 ^ d * 2 - 1 = (m + 2 ^ d - 1) + 2 ^ d := by omega
      rw [this, Nat.add_div_right _ hpow]
    rw [h1, h2]
    constructor
    · exact Nat.div_le_div_right ih.1
    · have := ih.2; omega
  | @right d I _ hw ih =>
    have hwr : I.rightChild.width = (I.width + 1) / 2 := by
      simp only [Subproblem.width, Subproblem.rightChild, Subproblem.mid]
      omega
    rw [hwr, pow_succ]
    have hpow : 0 < 2 ^ d := Nat.two_pow_pos d
    have h1 : m / (2 ^ d * 2) = (m / 2 ^ d) / 2 := (Nat.div_div_eq_div_mul m (2 ^ d) 2).symm
    have h2 : (m + 2 ^ d * 2 - 1) / (2 ^ d * 2) = ((m + 2 ^ d - 1) / 2 ^ d + 1) / 2 := by
      rw [← Nat.div_div_eq_div_mul]
      have : m + 2 ^ d * 2 - 1 = (m + 2 ^ d - 1) + 2 ^ d := by omega
      rw [this, Nat.add_div_right _ hpow]
    rw [h1, h2]
    constructor
    · have := ih.1; omega
    · have := ih.2; omega

/-- Every node at depth `d` has width at most `m / 2^d + 1`. -/
theorem InTree.width_le_div_succ {m d : ℕ} {I : Subproblem} (h : InTree m d I) :
    I.width ≤ m / 2 ^ d + 1 := by
  have h2 := h.width_bounds.2
  have hpow : 0 < 2 ^ d := Nat.two_pow_pos d
  have hle : m + 2 ^ d - 1 ≤ m + 2 ^ d := by omega
  have h3 : (m + 2 ^ d - 1) / 2 ^ d ≤ (m + 2 ^ d) / 2 ^ d := Nat.div_le_div_right hle
  rw [Nat.add_div_right _ hpow] at h3
  exact le_trans h2 h3

/-- Depth bound: every node in `InTree m d I` has `d ≤ Nat.clog 2 m`. -/
theorem InTree.depth_le_clog {m d : ℕ} {I : Subproblem} (h : InTree m d I) :
    d ≤ Nat.clog 2 m := by
  cases h with
  | root _ => exact Nat.zero_le _
  | @left d' J hJ hw =>
    have hle := hJ.width_bounds.2
    have hlt : 2 ^ d' < m := by
      by_contra hge
      push Not at hge
      have hpow : 0 < 2 ^ d' := Nat.two_pow_pos d'
      have hdiv : (m + 2 ^ d' - 1) / 2 ^ d' ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hpow]
        omega
      omega
    have : d' < Nat.clog 2 m := by
      by_contra hge
      push Not at hge
      have hpow : m ≤ 2 ^ d' := le_trans (Nat.le_pow_clog (by norm_num) m)
        (Nat.pow_le_pow_right (by norm_num) hge)
      omega
    omega
  | @right d' J hJ hw =>
    have hle := hJ.width_bounds.2
    have hlt : 2 ^ d' < m := by
      by_contra hge
      push Not at hge
      have hpow : 0 < 2 ^ d' := Nat.two_pow_pos d'
      have hdiv : (m + 2 ^ d' - 1) / 2 ^ d' ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hpow]
        omega
      omega
    have : d' < Nat.clog 2 m := by
      by_contra hge
      push Not at hge
      have hpow : m ≤ 2 ^ d' := le_trans (Nat.le_pow_clog (by norm_num) m)
        (Nat.pow_le_pow_right (by norm_num) hge)
      omega
    omega

/-- Any two nodes at the same depth in `InTree m` are either equal or have disjoint
interiors (`I₁.r ≤ I₂.l ∨ I₂.r ≤ I₁.l`). -/
theorem InTree.eq_or_disjoint {m d : ℕ} {I₁ I₂ : Subproblem}
    (h₁ : InTree m d I₁) (h₂ : InTree m d I₂) :
    I₁ = I₂ ∨ I₁.r ≤ I₂.l ∨ I₂.r ≤ I₁.l := by
  induction d generalizing I₁ I₂ with
  | zero =>
    cases h₁; cases h₂
    exact Or.inl rfl
  | succ d ih =>
    cases h₁ with
    | left hP₁ hw₁ =>
      cases h₂ with
      | left hP₂ hw₂ =>
        rcases ih hP₁ hP₂ with rfl | hlt | hgt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (le_trans (le_of_lt (Subproblem.mid_lt_r hw₁)) hlt))
        · exact Or.inr (Or.inr (le_trans (le_of_lt (Subproblem.mid_lt_r hw₂)) hgt))
      | right hP₂ hw₂ =>
        rcases ih hP₁ hP₂ with rfl | hlt | hgt
        · exact Or.inr (Or.inl le_rfl)
        · exact Or.inr (Or.inl (le_trans (le_of_lt (Subproblem.mid_lt_r hw₁))
            (le_trans hlt (le_of_lt (Subproblem.l_lt_mid hw₂)))))
        · exact Or.inr (Or.inr hgt)
    | right hP₁ hw₁ =>
      cases h₂ with
      | left hP₂ hw₂ =>
        rcases ih hP₁ hP₂ with rfl | hlt | hgt
        · exact Or.inr (Or.inr le_rfl)
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (le_trans (le_of_lt (Subproblem.mid_lt_r hw₂))
            (le_trans hgt (le_of_lt (Subproblem.l_lt_mid hw₁)))))
      | right hP₂ hw₂ =>
        rcases ih hP₁ hP₂ with rfl | hlt | hgt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (le_trans hlt (le_of_lt (Subproblem.l_lt_mid hw₂))))
        · exact Or.inr (Or.inr (le_trans hgt (le_of_lt (Subproblem.l_lt_mid hw₁))))

/-- At any depth `d`, at most one node in `InTree m d` satisfies `I.inInterval c`. -/
theorem InTree.eq_of_inInterval {m d c : ℕ} {I₁ I₂ : Subproblem}
    (h₁ : InTree m d I₁) (h₂ : InTree m d I₂)
    (hc₁ : I₁.inInterval c) (hc₂ : I₂.inInterval c) : I₁ = I₂ := by
  rcases InTree.eq_or_disjoint h₁ h₂ with heq | h12 | h21
  · exact heq
  · exfalso
    have hb₁ := h₁.bounds.1
    have h₁c := Subproblem.inInterval_imp_closed hc₁
    have h₂l : 0 < I₂.l := by omega
    unfold Subproblem.inInterval at hc₂
    have : I₂.l ≠ 0 := by omega
    simp only [this, ↓reduceIte] at hc₂
    omega
  · exfalso
    have hb₂ := h₂.bounds.1
    have h₂c := Subproblem.inInterval_imp_closed hc₂
    have h₁l : 0 < I₁.l := by omega
    unfold Subproblem.inInterval at hc₁
    have : I₁.l ≠ 0 := by omega
    simp only [this, ↓reduceIte] at hc₁
    omega

/-- At any depth `d`, at most one node in `InTree m d` has `I.r = m`. -/
theorem InTree.eq_of_r_eq {m d : ℕ} {I₁ I₂ : Subproblem}
    (h₁ : InTree m d I₁) (h₂ : InTree m d I₂)
    (hr₁ : I₁.r = m) (hr₂ : I₂.r = m) : I₁ = I₂ := by
  rcases InTree.eq_or_disjoint h₁ h₂ with heq | h12 | h21
  · exact heq
  · have := h₂.bounds.1; omega
  · have := h₁.bounds.1; omega

/-- Helper descending from a subproblem `I` toward time `t`, collecting the chain of
subproblems down to a leaf of width `1`. -/
def descendPathAux : ℕ → Subproblem → ℕ → List Subproblem
  | 0, I, _ => [I]
  | fuel + 1, I, t =>
    if 2 ≤ I.width then
      if t ≤ I.mid then I :: descendPathAux fuel I.leftChild t
      else I :: descendPathAux fuel I.rightChild t
    else [I]

/-- The root-to-leaf path of subproblems from `⟨0, m⟩` to the leaf containing `t`
(for `1 ≤ t ≤ m`, the leaf is `⟨t - 1, t⟩`; for `t = 0`, the leaf is `⟨0, 1⟩`). -/
def pathTo (m t : ℕ) : List Subproblem :=
  descendPathAux m ⟨0, m⟩ t

private theorem descendPathAux_inTree {m : ℕ} :
    ∀ (fuel d : ℕ) (I : Subproblem) (t : ℕ),
      InTree m d I →
      ∀ (k : ℕ) (hk : k < (descendPathAux fuel I t).length),
        InTree m (d + k) (descendPathAux fuel I t)[k]
  | 0, d, I, _, hI, k, hk => by
    simp only [descendPathAux, List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    simpa [descendPathAux] using hI
  | fuel + 1, d, I, t, hI, k, hk => by
    by_cases hw : 2 ≤ I.width
    · by_cases ht : t ≤ I.mid
      · have heq : descendPathAux (fuel + 1) I t = I :: descendPathAux fuel I.leftChild t := by
          simp [descendPathAux, hw, ht]
        simp only [heq] at hk ⊢
        cases k with
        | zero => simpa using hI
        | succ k' =>
          simp only [List.length_cons] at hk
          have hrec := descendPathAux_inTree fuel (d + 1) I.leftChild t (hI.left hw) k' (by omega)
          have hidx : d + (k' + 1) = d + 1 + k' := by omega
          rw [hidx]
          simpa using hrec
      · have heq : descendPathAux (fuel + 1) I t = I :: descendPathAux fuel I.rightChild t := by
          simp [descendPathAux, hw, ht]
        simp only [heq] at hk ⊢
        cases k with
        | zero => simpa using hI
        | succ k' =>
          simp only [List.length_cons] at hk
          have hrec := descendPathAux_inTree fuel (d + 1) I.rightChild t (hI.right hw) k' (by omega)
          have hidx : d + (k' + 1) = d + 1 + k' := by omega
          rw [hidx]
          simpa using hrec
    · have heq : descendPathAux (fuel + 1) I t = [I] := by simp [descendPathAux, hw]
      simp only [heq, List.length_singleton] at hk ⊢
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using hI

/-- Every element at index `d` of `pathTo m t` belongs to `InTree m d`. -/
theorem pathTo_getElem_inTree {m t : ℕ} (hm : 0 < m) {d : ℕ}
    (hd : d < (pathTo m t).length) : InTree m d (pathTo m t)[d] := by
  have h := descendPathAux_inTree m 0 ⟨0, m⟩ t (InTree.root hm) d hd
  rw [Nat.zero_add] at h
  exact h

private theorem descendPathAux_inInterval :
    ∀ (fuel : ℕ) (I : Subproblem) (t : ℕ),
      I.inInterval t → ∀ J ∈ descendPathAux fuel I t, J.inInterval t
  | 0, I, t, hI, J, hJ => by
    simp only [descendPathAux, List.mem_singleton] at hJ
    exact hJ ▸ hI
  | fuel + 1, I, t, hI, J, hJ => by
    unfold descendPathAux at hJ
    split_ifs at hJ with hw ht
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · exact hI
      · exact descendPathAux_inInterval fuel I.leftChild t
          ((Subproblem.inInterval_leftChild_iff hw t).2 ⟨hI, ht⟩) J hJ'
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · exact hI
      · exact descendPathAux_inInterval fuel I.rightChild t
          ((Subproblem.inInterval_rightChild_iff hw t).2 ⟨hI, by omega⟩) J hJ'
    · simp only [List.mem_singleton] at hJ
      exact hJ ▸ hI

/-- Every subproblem on `pathTo m t` contains `t` in its half-open interval (for `t ≤ m`). -/
theorem pathTo_mem_inInterval {m t : ℕ} (ht : t ≤ m) {I : Subproblem} (hI : I ∈ pathTo m t) :
    I.inInterval t :=
  descendPathAux_inInterval m ⟨0, m⟩ t (by simp [Subproblem.inInterval, ht]) I hI

private theorem descendPathAux_ne_nil :
    ∀ (fuel : ℕ) (I : Subproblem) (t : ℕ), descendPathAux fuel I t ≠ []
  | 0, _, _ => List.cons_ne_nil _ _
  | fuel + 1, I, t => by
    unfold descendPathAux
    split_ifs <;> exact List.cons_ne_nil _ _

private theorem descendPathAux_getLast_width :
    ∀ (fuel : ℕ) (I : Subproblem) (t : ℕ),
      1 ≤ I.width → I.width ≤ fuel + 1 →
      ((descendPathAux fuel I t).getLast (descendPathAux_ne_nil fuel I t)).width = 1
  | 0, I, _, h1, h2 => by
    simp only [descendPathAux, List.getLast_singleton]
    omega
  | fuel + 1, I, t, h1, h2 => by
    by_cases hw : 2 ≤ I.width
    · by_cases ht : t ≤ I.mid
      · have h1' : 1 ≤ I.leftChild.width := by
          simp only [Subproblem.width, Subproblem.leftChild, Subproblem.mid] at hw ⊢; omega
        have h2' : I.leftChild.width ≤ fuel + 1 := by
          simp only [Subproblem.width, Subproblem.leftChild, Subproblem.mid] at hw h2 ⊢; omega
        have ih := descendPathAux_getLast_width fuel I.leftChild t h1' h2'
        have heq : descendPathAux (fuel + 1) I t = I :: descendPathAux fuel I.leftChild t := by
          simp [descendPathAux, hw, ht]
        simp only [heq, List.getLast_cons (descendPathAux_ne_nil fuel I.leftChild t)]
        exact ih
      · have h1' : 1 ≤ I.rightChild.width := by
          simp only [Subproblem.width, Subproblem.rightChild, Subproblem.mid] at hw ⊢; omega
        have h2' : I.rightChild.width ≤ fuel + 1 := by
          simp only [Subproblem.width, Subproblem.rightChild, Subproblem.mid] at hw h2 ⊢; omega
        have ih := descendPathAux_getLast_width fuel I.rightChild t h1' h2'
        have heq : descendPathAux (fuel + 1) I t = I :: descendPathAux fuel I.rightChild t := by
          simp [descendPathAux, hw, ht]
        simp only [heq, List.getLast_cons (descendPathAux_ne_nil fuel I.rightChild t)]
        exact ih
    · have heq : descendPathAux (fuel + 1) I t = [I] := by
        simp [descendPathAux, hw]
      simp only [heq, List.getLast_singleton]
      omega

/-- `pathTo m t` is nonempty. -/
theorem pathTo_ne_nil (m t : ℕ) : pathTo m t ≠ [] :=
  descendPathAux_ne_nil m ⟨0, m⟩ t

/-- The head of `pathTo m t` is the root `⟨0, m⟩`. -/
theorem pathTo_head (m t : ℕ) : (pathTo m t).head (pathTo_ne_nil m t) = ⟨0, m⟩ := by
  cases m with
  | zero => simp [pathTo, descendPathAux]
  | succ m' =>
    unfold pathTo descendPathAux
    split_ifs <;> rfl

/-- The last element of `pathTo m t` is the leaf `⟨t - 1, t⟩` when `1 ≤ t ≤ m`. -/
theorem pathTo_getLast {m t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) :
    (pathTo m t).getLast (pathTo_ne_nil m t) = ⟨t - 1, t⟩ := by
  have hlastw : ((pathTo m t).getLast (pathTo_ne_nil m t)).width = 1 :=
    descendPathAux_getLast_width m ⟨0, m⟩ t (by simp [Subproblem.width]; omega)
      (by simp [Subproblem.width])
  have hmem : (pathTo m t).getLast (pathTo_ne_nil m t) ∈ pathTo m t := List.getLast_mem _
  have hin := pathTo_mem_inInterval htm hmem
  rw [Subproblem.inInterval_iff_of_pos (by omega)] at hin
  simp only [Subproblem.width] at hlastw
  ext <;> dsimp only <;> omega

/-- The last element of `pathTo m 0` is `⟨0, 1⟩` when `0 < m`. -/
theorem pathTo_zero_getLast {m : ℕ} (hm : 0 < m) :
    (pathTo m 0).getLast (pathTo_ne_nil m 0) = ⟨0, 1⟩ := by
  have hlastw : ((pathTo m 0).getLast (pathTo_ne_nil m 0)).width = 1 :=
    descendPathAux_getLast_width m ⟨0, m⟩ 0 (by simp [Subproblem.width]; omega)
      (by simp [Subproblem.width])
  have hmem : (pathTo m 0).getLast (pathTo_ne_nil m 0) ∈ pathTo m 0 := List.getLast_mem _
  have hin := pathTo_mem_inInterval (Nat.zero_le m) hmem
  have hclosed := Subproblem.inInterval_imp_closed hin
  simp only [Subproblem.width] at hlastw
  ext <;> dsimp only <;> omega

/-- `pathTo m 0 = pathTo m 1` when `0 < m`. -/
theorem pathTo_zero_eq_one {m : ℕ} : pathTo m 0 = pathTo m 1 := by
  have haux : ∀ (fuel : ℕ) (I : Subproblem),
      I.l = 0 → descendPathAux fuel I 0 = descendPathAux fuel I 1 := by
    intro fuel
    induction fuel with
    | zero => intro I _; rfl
    | succ fuel ih =>
      intro I hl
      by_cases hw : 2 ≤ I.width
      · have hmid : 1 ≤ I.mid := by simp only [Subproblem.width, Subproblem.mid] at hw ⊢; omega
        have h0 : 0 ≤ I.mid := Nat.zero_le _
        simp only [descendPathAux, hw, h0, hmid, ↓reduceIte]
        congr 1
        exact ih I.leftChild hl
      · simp [descendPathAux, hw]
  exact haux m ⟨0, m⟩ rfl

/-- The length of `pathTo m t` is at most `Nat.clog 2 m + 1`. -/
theorem pathTo_length_le {m t : ℕ} (hm : 0 < m) :
    (pathTo m t).length ≤ Nat.clog 2 m + 1 := by
  have hpos : 0 < (pathTo m t).length := List.length_pos_iff.2 (pathTo_ne_nil m t)
  have hlast := pathTo_getElem_inTree hm (t := t) (d := (pathTo m t).length - 1) (by omega)
  have hd := hlast.depth_le_clog
  omega

private theorem descendPathAux_step :
    ∀ (fuel : ℕ) (I : Subproblem) (t k : ℕ) (hk : k + 1 < (descendPathAux fuel I t).length),
      let P := (descendPathAux fuel I t)[k]
      let C := (descendPathAux fuel I t)[k + 1]
      2 ≤ P.width ∧ ((t ≤ P.mid ∧ C = P.leftChild) ∨ (P.mid < t ∧ C = P.rightChild))
  | 0, _, _, _, hk => by simp [descendPathAux] at hk
  | fuel + 1, I, t, k, hk => by
    by_cases hw : 2 ≤ I.width
    · by_cases ht : t ≤ I.mid
      · have heq : descendPathAux (fuel + 1) I t = I :: descendPathAux fuel I.leftChild t := by
          simp [descendPathAux, hw, ht]
        simp only [heq] at hk ⊢
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hhead : (descendPathAux fuel I.leftChild t)[0]'(by
              simp only [List.length_cons] at hk; omega) = I.leftChild := by
            cases fuel with
            | zero => rfl
            | succ f' => unfold descendPathAux; split_ifs <;> rfl
          exact ⟨hw, Or.inl ⟨ht, hhead⟩⟩
        | succ k' =>
          simp only [List.length_cons] at hk
          exact descendPathAux_step fuel I.leftChild t k' (by omega)
      · have heq : descendPathAux (fuel + 1) I t = I :: descendPathAux fuel I.rightChild t := by
          simp [descendPathAux, hw, ht]
        simp only [heq] at hk ⊢
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hhead : (descendPathAux fuel I.rightChild t)[0]'(by
              simp only [List.length_cons] at hk; omega) = I.rightChild := by
            cases fuel with
            | zero => rfl
            | succ f' => unfold descendPathAux; split_ifs <;> rfl
          exact ⟨hw, Or.inr ⟨by omega, hhead⟩⟩
        | succ k' =>
          simp only [List.length_cons] at hk
          exact descendPathAux_step fuel I.rightChild t k' (by omega)
    · have heq : descendPathAux (fuel + 1) I t = [I] := by simp [descendPathAux, hw]
      simp only [heq, List.length_singleton] at hk
      omega

/-- Consecutive elements along `pathTo m t` are parent-child pairs following `t`. -/
theorem pathTo_step {m t k : ℕ} (hk : k + 1 < (pathTo m t).length) :
    let P := (pathTo m t)[k]
    let C := (pathTo m t)[k + 1]
    2 ≤ P.width ∧ ((t ≤ P.mid ∧ C = P.leftChild) ∨ (P.mid < t ∧ C = P.rightChild)) :=
  descendPathAux_step m ⟨0, m⟩ t k hk

/-- Depth of the lowest common ancestor of `t₁` and `t₂` along `pathTo m t₁` (the deepest
index `d` where `(pathTo m t₁)[d].inInterval t₂`). -/
def lcaDepthAux : ℕ → Subproblem → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, I, t₁, t₂ =>
    if 2 ≤ I.width then
      if t₁ ≤ I.mid ∧ t₂ ≤ I.mid then 1 + lcaDepthAux fuel I.leftChild t₁ t₂
      else if I.mid < t₁ ∧ I.mid < t₂ then 1 + lcaDepthAux fuel I.rightChild t₁ t₂
      else 0
    else 0

/-- Depth of $\mathrm{LCA}(t_1, t_2)$ in the binary split tree on `(0, m]`. -/
def lcaDepth (m t₁ t₂ : ℕ) : ℕ :=
  lcaDepthAux m ⟨0, m⟩ t₁ t₂

/-- The subproblem $\mathrm{LCA}(t_1, t_2)$ in the binary split tree on `(0, m]`. -/
def lcaAux : ℕ → Subproblem → ℕ → ℕ → Subproblem
  | 0, I, _, _ => I
  | fuel + 1, I, t₁, t₂ =>
    if 2 ≤ I.width then
      if t₁ ≤ I.mid ∧ t₂ ≤ I.mid then lcaAux fuel I.leftChild t₁ t₂
      else if I.mid < t₁ ∧ I.mid < t₂ then lcaAux fuel I.rightChild t₁ t₂
      else I
    else I

/-- The lowest common ancestor subproblem $\mathrm{LCA}(t_1, t_2)$. -/
def lca (m t₁ t₂ : ℕ) : Subproblem :=
  lcaAux m ⟨0, m⟩ t₁ t₂

private theorem descendPathAux_r_le :
    ∀ (f : ℕ) (K : Subproblem) (t R : ℕ), K.r ≤ R → ∀ J ∈ descendPathAux f K t, J.r ≤ R
  | 0, K, _, _, hK, J, hJ => by
    simp only [descendPathAux, List.mem_singleton] at hJ; exact hJ ▸ hK
  | f + 1, K, t, R, hK, J, hJ => by
    unfold descendPathAux at hJ
    split_ifs at hJ with hwK htK
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · exact hK
      · exact descendPathAux_r_le f K.leftChild t R
          (le_trans (le_of_lt (Subproblem.mid_lt_r hwK)) hK) J hJ'
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · exact hK
      · exact descendPathAux_r_le f K.rightChild t R hK J hJ'
    · simp only [List.mem_singleton] at hJ; exact hJ ▸ hK

private theorem descendPathAux_l_ge :
    ∀ (f : ℕ) (K : Subproblem) (t L : ℕ), L ≤ K.l → ∀ J ∈ descendPathAux f K t, L ≤ J.l
  | 0, K, _, _, hK, J, hJ => by
    simp only [descendPathAux, List.mem_singleton] at hJ; exact hJ ▸ hK
  | f + 1, K, t, L, hK, J, hJ => by
    unfold descendPathAux at hJ
    split_ifs at hJ with hwK htK
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · exact hK
      · exact descendPathAux_l_ge f K.leftChild t L hK J hJ'
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · exact hK
      · exact descendPathAux_l_ge f K.rightChild t L
          (le_trans hK (le_of_lt (Subproblem.l_lt_mid hwK))) J hJ'
    · simp only [List.mem_singleton] at hJ; exact hJ ▸ hK

/-- Characterization of `lcaDepthAux` and `lcaAux` relative to `descendPathAux` for positive
times `1 ≤ t₁` and `1 ≤ t₂`. -/
private theorem lcaAux_spec :
    ∀ (fuel : ℕ) (I : Subproblem) (t₁ t₂ : ℕ),
      1 ≤ I.width → I.width ≤ fuel + 1 → 1 ≤ t₁ → 1 ≤ t₂ →
      I.inInterval t₁ → I.inInterval t₂ →
      let d := lcaDepthAux fuel I t₁ t₂
      let A := lcaAux fuel I t₁ t₂
      ∃ (hd₁ : d < (descendPathAux fuel I t₁).length)
        (hd₂ : d < (descendPathAux fuel I t₂).length),
        (descendPathAux fuel I t₁)[d] = A ∧
        (descendPathAux fuel I t₂)[d] = A ∧
        (∀ j ≤ d, ∃ (hj₁ : j < (descendPathAux fuel I t₁).length)
          (hj₂ : j < (descendPathAux fuel I t₂).length),
          (descendPathAux fuel I t₁)[j] = (descendPathAux fuel I t₂)[j] ∧
          (descendPathAux fuel I t₁)[j].inInterval t₁ ∧
          (descendPathAux fuel I t₁)[j].inInterval t₂) ∧
        (t₁ < t₂ → 2 ≤ A.width ∧ t₁ ≤ A.mid ∧ A.mid < t₂) ∧
        (∀ j, d < j → ∀ (hj : j < (descendPathAux fuel I t₁).length),
          ¬ (descendPathAux fuel I t₁)[j].inInterval t₂)
  | 0, I, t₁, t₂, h1, h2, ht1p, ht2p, hi₁, hi₂ => by
    have hw1 : I.width = 1 := by omega
    refine ⟨by simp [lcaDepthAux, descendPathAux], by simp [lcaDepthAux, descendPathAux],
      rfl, rfl, ?_, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by simpa [lcaDepthAux] using hj
      subst hj0
      exact ⟨by simp [descendPathAux], by simp [descendPathAux], rfl, hi₁, hi₂⟩
    · intro hlt
      exfalso
      rw [Subproblem.inInterval_iff_of_pos (by omega)] at hi₁ hi₂
      simp only [Subproblem.width] at hw1
      omega
    · intro j hj hlen
      simp only [lcaDepthAux, descendPathAux, List.length_singleton] at hj hlen
      omega
  | fuel + 1, I, t₁, t₂, h1, h2, ht1p, ht2p, hi₁, hi₂ => by
    by_cases hw : 2 ≤ I.width
    · by_cases ht1 : t₁ ≤ I.mid <;> by_cases ht2 : t₂ ≤ I.mid
      · -- both left
        have hd_eq : lcaDepthAux (fuel + 1) I t₁ t₂ = 1 + lcaDepthAux fuel I.leftChild t₁ t₂ := by
          simp [lcaDepthAux, hw, ht1, ht2]
        have ha_eq : lcaAux (fuel + 1) I t₁ t₂ = lcaAux fuel I.leftChild t₁ t₂ := by
          simp [lcaAux, hw, ht1, ht2]
        have hp1 : descendPathAux (fuel + 1) I t₁ = I :: descendPathAux fuel I.leftChild t₁ := by
          simp [descendPathAux, hw, ht1]
        have hp2 : descendPathAux (fuel + 1) I t₂ = I :: descendPathAux fuel I.leftChild t₂ := by
          simp [descendPathAux, hw, ht2]
        have h1' : 1 ≤ I.leftChild.width := by
          simp only [Subproblem.width, Subproblem.leftChild, Subproblem.mid] at hw ⊢; omega
        have h2' : I.leftChild.width ≤ fuel + 1 := by
          simp only [Subproblem.width, Subproblem.leftChild, Subproblem.mid] at hw h2 ⊢; omega
        have hi₁' := (Subproblem.inInterval_leftChild_iff hw t₁).2 ⟨hi₁, ht1⟩
        have hi₂' := (Subproblem.inInterval_leftChild_iff hw t₂).2 ⟨hi₂, ht2⟩
        obtain ⟨hd₁, hd₂, heq₁, heq₂, hpre, hsplit, hbelow⟩ :=
          lcaAux_spec fuel I.leftChild t₁ t₂ h1' h2' ht1p ht2p hi₁' hi₂'
        simp only [hd_eq, ha_eq, hp1, hp2]
        refine ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
          ?_, ?_, ?_, hsplit, ?_⟩
        · simp only [Nat.add_comm 1, List.getElem_cons_succ]; exact heq₁
        · simp only [Nat.add_comm 1, List.getElem_cons_succ]; exact heq₂
        · intro j hj
          cases j with
          | zero => exact ⟨by simp, by simp, rfl, hi₁, hi₂⟩
          | succ j' =>
            obtain ⟨hj₁, hj₂, heq, h1j, h2j⟩ := hpre j' (by omega)
            exact ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
              heq, h1j, h2j⟩
        · intro j hj hlen
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.length_cons] at hlen
            exact hbelow j' (by omega) (by omega)
      · -- t₁ left, t₂ right: split at I!
        have hd_eq : lcaDepthAux (fuel + 1) I t₁ t₂ = 0 := by
          simp [lcaDepthAux, hw, ht1, ht2]
        have ha_eq : lcaAux (fuel + 1) I t₁ t₂ = I := by
          simp [lcaAux, hw, ht1, ht2]
        have hp1 : descendPathAux (fuel + 1) I t₁ = I :: descendPathAux fuel I.leftChild t₁ := by
          simp [descendPathAux, hw, ht1]
        have hp2 : descendPathAux (fuel + 1) I t₂ = I :: descendPathAux fuel I.rightChild t₂ := by
          simp [descendPathAux, hw, ht2]
        simp only [hd_eq, ha_eq, hp1, hp2]
        refine ⟨by simp, by simp, rfl, rfl, ?_, ?_, ?_⟩
        · intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          exact ⟨by simp, by simp, rfl, hi₁, hi₂⟩
        · intro _; exact ⟨hw, ht1, by omega⟩
        · intro j hj hlen
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.length_cons] at hlen
            simp only [List.getElem_cons_succ]
            intro hin2
            have hmem : (descendPathAux fuel I.leftChild t₁)[j']'(by omega) ∈
                descendPathAux fuel I.leftChild t₁ := List.getElem_mem _
            have hJr := descendPathAux_r_le fuel I.leftChild t₁ I.mid le_rfl _ hmem
            have hc2 := Subproblem.inInterval_imp_closed hin2
            omega
      · -- t₁ right, t₂ left: split at I!
        have hd_eq : lcaDepthAux (fuel + 1) I t₁ t₂ = 0 := by
          have hnot : ¬ (I.mid < t₁ ∧ I.mid < t₂) := fun h ↦ not_lt_of_ge ht2 h.2
          simp [lcaDepthAux, hw, ht1, hnot]
        have ha_eq : lcaAux (fuel + 1) I t₁ t₂ = I := by
          have hnot : ¬ (I.mid < t₁ ∧ I.mid < t₂) := fun h ↦ not_lt_of_ge ht2 h.2
          simp [lcaAux, hw, ht1, hnot]
        have hp1 : descendPathAux (fuel + 1) I t₁ = I :: descendPathAux fuel I.rightChild t₁ := by
          simp [descendPathAux, hw, ht1]
        have hp2 : descendPathAux (fuel + 1) I t₂ = I :: descendPathAux fuel I.leftChild t₂ := by
          simp [descendPathAux, hw, ht2]
        simp only [hd_eq, ha_eq, hp1, hp2]
        refine ⟨by simp, by simp, rfl, rfl, ?_, ?_, ?_⟩
        · intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          exact ⟨by simp, by simp, rfl, hi₁, hi₂⟩
        · intro hlt; omega
        · intro j hj hlen
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.length_cons] at hlen
            simp only [List.getElem_cons_succ]
            intro hin2
            have hmem : (descendPathAux fuel I.rightChild t₁)[j']'(by omega) ∈
                descendPathAux fuel I.rightChild t₁ := List.getElem_mem _
            have hJl := descendPathAux_l_ge fuel I.rightChild t₁ I.mid le_rfl _ hmem
            rw [Subproblem.inInterval_iff_of_pos (by omega)] at hin2
            omega
      · -- both right
        have hgt1 : I.mid < t₁ := by omega
        have hgt2 : I.mid < t₂ := by omega
        have hd_eq : lcaDepthAux (fuel + 1) I t₁ t₂ = 1 + lcaDepthAux fuel I.rightChild t₁ t₂ := by
          simp [lcaDepthAux, hw, ht1, hgt1, hgt2]
        have ha_eq : lcaAux (fuel + 1) I t₁ t₂ = lcaAux fuel I.rightChild t₁ t₂ := by
          simp [lcaAux, hw, ht1, hgt1, hgt2]
        have hp1 : descendPathAux (fuel + 1) I t₁ = I :: descendPathAux fuel I.rightChild t₁ := by
          simp [descendPathAux, hw, ht1]
        have hp2 : descendPathAux (fuel + 1) I t₂ = I :: descendPathAux fuel I.rightChild t₂ := by
          simp [descendPathAux, hw, ht2]
        have h1' : 1 ≤ I.rightChild.width := by
          simp only [Subproblem.width, Subproblem.rightChild, Subproblem.mid] at hw ⊢; omega
        have h2' : I.rightChild.width ≤ fuel + 1 := by
          simp only [Subproblem.width, Subproblem.rightChild, Subproblem.mid] at hw h2 ⊢; omega
        have hi₁' := (Subproblem.inInterval_rightChild_iff hw t₁).2 ⟨hi₁, hgt1⟩
        have hi₂' := (Subproblem.inInterval_rightChild_iff hw t₂).2 ⟨hi₂, hgt2⟩
        obtain ⟨hd₁, hd₂, heq₁, heq₂, hpre, hsplit, hbelow⟩ :=
          lcaAux_spec fuel I.rightChild t₁ t₂ h1' h2' ht1p ht2p hi₁' hi₂'
        simp only [hd_eq, ha_eq, hp1, hp2]
        refine ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
          ?_, ?_, ?_, hsplit, ?_⟩
        · simp only [Nat.add_comm 1, List.getElem_cons_succ]; exact heq₁
        · simp only [Nat.add_comm 1, List.getElem_cons_succ]; exact heq₂
        · intro j hj
          cases j with
          | zero => exact ⟨by simp, by simp, rfl, hi₁, hi₂⟩
          | succ j' =>
            obtain ⟨hj₁, hj₂, heq, h1j, h2j⟩ := hpre j' (by omega)
            exact ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
              heq, h1j, h2j⟩
        · intro j hj hlen
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.length_cons] at hlen
            exact hbelow j' (by omega) (by omega)
    · -- I is a leaf (`I.width = 1`)
      have hw1 : I.width = 1 := by omega
      have hd_eq : lcaDepthAux (fuel + 1) I t₁ t₂ = 0 := by simp [lcaDepthAux, hw]
      have ha_eq : lcaAux (fuel + 1) I t₁ t₂ = I := by simp [lcaAux, hw]
      have hp1 : descendPathAux (fuel + 1) I t₁ = [I] := by simp [descendPathAux, hw]
      have hp2 : descendPathAux (fuel + 1) I t₂ = [I] := by simp [descendPathAux, hw]
      simp only [hd_eq, ha_eq, hp1, hp2]
      refine ⟨by simp, by simp, rfl, rfl, ?_, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        exact ⟨by simp, by simp, by simp, hi₁, hi₂⟩
      · intro hlt
        exfalso
        rw [Subproblem.inInterval_iff_of_pos (by omega)] at hi₁ hi₂
        simp only [Subproblem.width] at hw1
        omega
      · intro j hj hlen
        simp only [List.length_singleton] at hlen
        omega

/-- Main specification of `lca` and `lcaDepth` on `pathTo m t₁` and `pathTo m t₂`
for `1 ≤ t₁ ≤ m` and `1 ≤ t₂ ≤ m`. -/
theorem lca_spec {m t₁ t₂ : ℕ} (h1p : 1 ≤ t₁) (h₁ : t₁ ≤ m) (h2p : 1 ≤ t₂) (h₂ : t₂ ≤ m) :
    let d := lcaDepth m t₁ t₂
    let A := lca m t₁ t₂
    ∃ (hd₁ : d < (pathTo m t₁).length) (hd₂ : d < (pathTo m t₂).length),
      (pathTo m t₁)[d] = A ∧
      (pathTo m t₂)[d] = A ∧
      (∀ j ≤ d, ∃ (hj₁ : j < (pathTo m t₁).length) (hj₂ : j < (pathTo m t₂).length),
        (pathTo m t₁)[j] = (pathTo m t₂)[j] ∧
        (pathTo m t₁)[j].inInterval t₁ ∧
        (pathTo m t₁)[j].inInterval t₂) ∧
      (t₁ < t₂ → 2 ≤ A.width ∧ t₁ ≤ A.mid ∧ A.mid < t₂) ∧
      (∀ j, d < j → ∀ (hj : j < (pathTo m t₁).length), ¬ (pathTo m t₁)[j].inInterval t₂) :=
  lcaAux_spec m ⟨0, m⟩ t₁ t₂ (by simp [Subproblem.width]; omega) (by simp [Subproblem.width])
    h1p h2p (by simp [Subproblem.inInterval, h₁]) (by simp [Subproblem.inInterval, h₂])

/-- For consecutive positive times `t - 1` and `t` (`2 ≤ t ≤ m`), `lca m (t - 1) t` has
midpoint exactly `t - 1`. -/
theorem lca_pred_mid {m t : ℕ} (ht2 : 2 ≤ t) (htm : t ≤ m) :
    (lca m (t - 1) t).mid = t - 1 := by
  obtain ⟨_, _, _, _, _, hsplit, _⟩ :=
    lca_spec (m := m) (t₁ := t - 1) (t₂ := t) (by omega) (by omega) (by omega) htm
  obtain ⟨_, h1, h2⟩ := hsplit (by omega)
  omega

/-- Every strict descendant of `lca m t₁ t₂` along `pathTo m t₁` (when `1 ≤ t₁ < t₂ ≤ m`)
has right endpoint at most `(lca m t₁ t₂).mid`. -/
theorem pathTo_r_le_lca_mid {m t₁ t₂ : ℕ} (h1p : 1 ≤ t₁) (h₁ : t₁ ≤ m) (h₂ : t₂ ≤ m)
    (hlt : t₁ < t₂) {j : ℕ} (hj_gt : lcaDepth m t₁ t₂ < j) (hj : j < (pathTo m t₁).length) :
    (pathTo m t₁)[j].r ≤ (lca m t₁ t₂).mid := by
  obtain ⟨hd₁, _, heqA, _, _, hsplit, _⟩ :=
    lca_spec (m := m) (t₁ := t₁) (t₂ := t₂) h1p h₁ (by omega) h₂
  obtain ⟨_, ht1_le, _⟩ := hsplit hlt
  have hstep : ∀ k, lcaDepth m t₁ t₂ < k → ∀ (hk : k < (pathTo m t₁).length),
      (pathTo m t₁)[k].r ≤ (lca m t₁ t₂).mid := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k' ih =>
      intro hgt hk
      obtain ⟨hw, hdir⟩ := pathTo_step hk
      by_cases hbase : k' = lcaDepth m t₁ t₂
      · subst hbase
        rw [heqA] at hdir
        rcases hdir with ⟨_, hc⟩ | ⟨hmid, _⟩
        · rw [hc]; exact le_rfl
        · omega
      · have ih' := ih (by omega) (by omega)
        rcases hdir with ⟨_, hc⟩ | ⟨_, hc⟩
        · rw [hc]
          exact le_trans (le_of_lt (Subproblem.mid_lt_r hw)) ih'
        · rw [hc]
          exact ih'
  exact hstep j hj_gt hj

/-- Every node strictly below `lca m (t - 1) t` along `pathTo m t` (`2 ≤ t ≤ m`) has
left endpoint `t - 1`. -/
theorem pathTo_l_eq_pred_of_gt_lcaDepth {m t : ℕ} (ht2 : 2 ≤ t) (htm : t ≤ m)
    {j : ℕ} (hj_gt : lcaDepth m (t - 1) t < j) (hj : j < (pathTo m t).length) :
    (pathTo m t)[j].l = t - 1 := by
  obtain ⟨_, hd₂, _, heqA, _, _, _⟩ :=
    lca_spec (m := m) (t₁ := t - 1) (t₂ := t) (by omega) (by omega) (by omega) htm
  have hmid : (lca m (t - 1) t).mid = t - 1 := lca_pred_mid ht2 htm
  have hstep : ∀ k, lcaDepth m (t - 1) t < k → ∀ (hk : k < (pathTo m t).length),
      (pathTo m t)[k].l = t - 1 := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k' ih =>
      intro hgt hk
      obtain ⟨hw, hdir⟩ := pathTo_step hk
      by_cases hbase : k' = lcaDepth m (t - 1) t
      · subst hbase
        rw [heqA, hmid] at hdir
        rcases hdir with ⟨hle, _⟩ | ⟨_, hc⟩
        · omega
        · rw [hc]; simp [Subproblem.rightChild, hmid]
      · have ih' := ih (by omega) (by omega)
        rcases hdir with ⟨_, hc⟩ | ⟨hmid_lt, _⟩
        · rw [hc]; exact ih'
        · exfalso
          have := Subproblem.l_lt_mid hw
          omega
  exact hstep j hj_gt hj

/-- If `1 ≤ t₁ ≤ m`, `1 ≤ t₂ ≤ m`, and `j < lcaDepth m t₁ t₂`, then at depth `j` along
`pathTo m t₁`, both `t₁` and `t₂` lie on the same side of the midpoint: either
`t₁ ≤ mid ∧ t₂ ≤ mid` or `mid < t₁ ∧ mid < t₂`. -/
theorem pathTo_mid_outside_of_lt_lcaDepth {m t₁ t₂ : ℕ} (h1p : 1 ≤ t₁) (h₁ : t₁ ≤ m)
    (h2p : 1 ≤ t₂) (h₂ : t₂ ≤ m) {j : ℕ} (hj_lt : j < lcaDepth m t₁ t₂)
    (hj : j < (pathTo m t₁).length) :
    (t₁ ≤ (pathTo m t₁)[j].mid ∧ t₂ ≤ (pathTo m t₁)[j].mid) ∨
      ((pathTo m t₁)[j].mid < t₁ ∧ (pathTo m t₁)[j].mid < t₂) := by
  obtain ⟨hd₁, _, _, _, hpre, _, _⟩ := lca_spec h1p h₁ h2p h₂
  have hj1 : j + 1 < (pathTo m t₁).length := by omega
  obtain ⟨hw, hdir⟩ := pathTo_step hj1
  obtain ⟨_, _, _, _, hin2⟩ := hpre (j + 1) (by omega)
  rcases hdir with ⟨hle, hc⟩ | ⟨hgt, hc⟩
  · left
    rw [hc] at hin2
    exact ⟨hle, ((Subproblem.inInterval_leftChild_iff hw t₂).1 hin2).2⟩
  · right
    rw [hc] at hin2
    exact ⟨hgt, ((Subproblem.inInterval_rightChild_iff hw t₂).1 hin2).2⟩

/-- Base equation for `descendPathAux`. -/
@[simp] theorem descendPathAux_zero (I : Subproblem) (t : ℕ) :
    descendPathAux 0 I t = [I] := by
  unfold descendPathAux; rfl

/-- Step equation for `descendPathAux`. -/
theorem descendPathAux_succ (fuel : ℕ) (I : Subproblem) (t : ℕ) :
    descendPathAux (fuel + 1) I t =
      if 2 ≤ I.width then
        if t ≤ I.mid then I :: descendPathAux fuel I.leftChild t
        else I :: descendPathAux fuel I.rightChild t
      else [I] := by
  conv_lhs => unfold descendPathAux

/-- Characterization of `pathTo` in terms of `descendPathAux`. -/
theorem pathTo_eq_descendPathAux (m t : ℕ) : pathTo m t = descendPathAux m ⟨0, m⟩ t := by
  unfold pathTo; rfl

/-- Fuel irrelevance for `descendPathAux`: once fuel suffices to reach width `1`, the
resulting path is independent of the fuel. -/
theorem descendPathAux_fuel_irrel (s : ℕ) :
    ∀ (a b : ℕ) (K : Subproblem),
      1 ≤ K.width → K.width ≤ a + 1 → K.width ≤ b + 1 →
      descendPathAux a K s = descendPathAux b K s
  | 0, b, K, h1, ha, _ => by
    have hnot2 : ¬ 2 ≤ K.width := by omega
    cases b with
    | zero => rfl
    | succ b' => simp [descendPathAux, hnot2]
  | a + 1, 0, K, h1, _, hb => by
    have hnot2 : ¬ 2 ≤ K.width := by omega
    simp [descendPathAux, hnot2]
  | a + 1, b + 1, K, h1, ha, hb => by
    by_cases hw : 2 ≤ K.width
    · by_cases hs : s ≤ K.mid
      · simp only [descendPathAux, hw, hs, ↓reduceIte]
        congr 1
        exact descendPathAux_fuel_irrel s a b K.leftChild
          (by simp only [Subproblem.width, Subproblem.leftChild, Subproblem.mid] at hw ⊢; omega)
          (by simp only [Subproblem.width, Subproblem.leftChild, Subproblem.mid] at hw ha ⊢; omega)
          (by simp only [Subproblem.width, Subproblem.leftChild, Subproblem.mid] at hw hb ⊢; omega)
      · simp only [descendPathAux, hw, hs, ↓reduceIte]
        congr 1
        exact descendPathAux_fuel_irrel s a b K.rightChild
          (by simp only [Subproblem.width, Subproblem.rightChild, Subproblem.mid] at hw ⊢; omega)
          (by simp only [Subproblem.width, Subproblem.rightChild, Subproblem.mid] at hw ha ⊢; omega)
          (by simp only [Subproblem.width, Subproblem.rightChild, Subproblem.mid] at hw hb ⊢; omega)
    · simp [descendPathAux, hw]

/-- Suffix length of `descendPathAux`: descending from the `j`-th node along
`descendPathAux fuel I s` produces a list of length `(descendPathAux fuel I s).length - j`. -/
theorem descendPathAux_suffix_length (m s : ℕ) :
    ∀ (fuel : ℕ) (I : Subproblem) (j : ℕ),
      1 ≤ I.width → I.width ≤ fuel + 1 → I.width ≤ m + 1 →
      ∀ (hj : j < (descendPathAux fuel I s).length),
        (descendPathAux m ((descendPathAux fuel I s)[j]'hj) s).length =
          (descendPathAux fuel I s).length - j
  | 0, I, j, h1, h2, hm, hj => by
    simp only [descendPathAux, List.length_singleton] at hj ⊢
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [List.getElem_cons_zero, Nat.sub_zero]
    rw [descendPathAux_fuel_irrel s m 0 I h1 hm h2]
    rfl
  | fuel + 1, I, j, h1, h2, hm, hj => by
    by_cases hw : 2 ≤ I.width
    · by_cases hs : s ≤ I.mid
      · have heq : descendPathAux (fuel + 1) I s = I :: descendPathAux fuel I.leftChild s := by
          simp [descendPathAux, hw, hs]
        simp only [heq] at hj ⊢
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.sub_zero]
          rw [descendPathAux_fuel_irrel s m (fuel + 1) I h1 hm h2, heq]
        | succ j' =>
          simp only [List.length_cons] at hj ⊢
          simp only [List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub]
          exact descendPathAux_suffix_length m s fuel I.leftChild j'
            (by
              simp only [Subproblem.width, Subproblem.leftChild, Subproblem.mid] at hw ⊢
              omega)
            (by
              simp only [Subproblem.width, Subproblem.leftChild, Subproblem.mid] at hw h2 ⊢
              omega)
            (by
              simp only [Subproblem.width, Subproblem.leftChild, Subproblem.mid] at hw hm ⊢
              omega)
            (by omega)
      · have heq : descendPathAux (fuel + 1) I s = I :: descendPathAux fuel I.rightChild s := by
          simp [descendPathAux, hw, hs]
        simp only [heq] at hj ⊢
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.sub_zero]
          rw [descendPathAux_fuel_irrel s m (fuel + 1) I h1 hm h2, heq]
        | succ j' =>
          simp only [List.length_cons] at hj ⊢
          simp only [List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub]
          exact descendPathAux_suffix_length m s fuel I.rightChild j'
            (by
              simp only [Subproblem.width, Subproblem.rightChild, Subproblem.mid] at hw ⊢
              omega)
            (by
              simp only [Subproblem.width, Subproblem.rightChild, Subproblem.mid] at hw h2 ⊢
              omega)
            (by
              simp only [Subproblem.width, Subproblem.rightChild, Subproblem.mid] at hw hm ⊢
              omega)
            (by omega)
    · have heq : descendPathAux (fuel + 1) I s = [I] := by simp [descendPathAux, hw]
      simp only [heq, List.length_singleton] at hj ⊢
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [List.getElem_cons_zero, Nat.sub_zero]
      rw [descendPathAux_fuel_irrel s m (fuel + 1) I h1 hm h2, heq]
      rfl

end Papers.arxiv_2604_26062
