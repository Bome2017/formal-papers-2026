module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indraveni Chebolu, Arnab Mallick, Ch A S
   Murty, Seema Pangal, B S Rajpurohit, Harmesh Rana, "Adaptive Black-Box Exactness Barriers for
   Nearest-Source Girth Estimation in CONGEST", arXiv:2608.17358,
   https://arxiv.org/abs/2608.17358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2608_17358.Estimator

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Hard Graph Family `H_t` and Basic Properties (Lemma 1)

This module formalizes Section 3.1 (Lemma 1, `lem:properties`) of arXiv:2608.17358:

- Construction of the bounded-degree, logarithmic-diameter graph family `H_t` (`t ≥ 1`)
  consisting of an odd cycle `C_t` of length `g_t = 8t + 1` with a complete rooted binary tree
  of `2^t - 1` vertices attached to each cycle vertex.
- Exact graph distance formulas `hardGraph_dist_of_ne_anchor` and `hardGraph_dist_cycleVertex`.
- **Lemma 1 (`lem:properties`)**: order `n_t = (8t + 1) 2^t`, maximum degree `Δ(H_t) ≤ 3`,
  girth `g(H_t) = 8t + 1`, diameter `D(H_t) = 6t`, and asymptotics `g(H_t) = Θ(log n_t)`,
  `D(H_t) = Θ(log n_t)`.
-/

public section

namespace Papers.arxiv_2608_17358

open SimpleGraph Filter Asymptotics

/-- Girth parameter `g_t = 8t + 1` of the hard graph `H_t`. -/
def hardGirth (t : ℕ) : ℕ := 8 * t + 1

/-- Vertex count `n_t = (8t + 1) * 2^t` of the hard graph `H_t`. -/
def hardOrder (t : ℕ) : ℕ := (8 * t + 1) * 2 ^ t

/-- Guaranteed strictly-closer competitor count `N_t = (4t - 1) * 2^t` in Lemma 3. -/
def crowdingCount (t : ℕ) : ℕ := (4 * t - 1) * 2 ^ t

lemma hardGirth_eq (t : ℕ) : hardGirth t = 8 * t + 1 := by simp [hardGirth]

lemma hardOrder_eq (t : ℕ) : hardOrder t = (8 * t + 1) * 2 ^ t := by simp [hardOrder]

lemma crowdingCount_eq (t : ℕ) : crowdingCount t = (4 * t - 1) * 2 ^ t := by simp [crowdingCount]

/-- Vertex type of the hard graph `H_t`: each vertex has a cycle anchor `anchor : Fin (8t + 1)`
and a binary-heap index `treeIdx : Fin (2^t)`, where `treeIdx = 0` is the cycle vertex itself
and `1 ≤ treeIdx < 2^t` indexes the attached complete rooted binary tree of `2^t - 1` vertices
(root `1`, parent `u / 2`). -/
@[ext]
structure HardVertex (t : ℕ) where
  /-- Index `i` of the cycle anchor `c_i` to which this vertex attaches. -/
  anchor : Fin (8 * t + 1)
  /-- Heap index inside the anchor-plus-tree cluster (`0` = cycle vertex, `1..2^t-1` = tree). -/
  treeIdx : Fin (2 ^ t)
  deriving DecidableEq

namespace HardVertex

/-- Canonical equivalence between `HardVertex t` and `Fin (8t + 1) × Fin (2^t)`. -/
def equivProd (t : ℕ) : HardVertex t ≃ Fin (8 * t + 1) × Fin (2 ^ t) where
  toFun v := (v.anchor, v.treeIdx)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (t : ℕ) : Fintype (HardVertex t) :=
  Fintype.ofEquiv (Fin (8 * t + 1) × Fin (2 ^ t)) (equivProd t).symm

instance instLinearOrder (t : ℕ) : LinearOrder (HardVertex t) :=
  LinearOrder.lift' (fun v : HardVertex t ↦ toLex (v.anchor, v.treeIdx))
    (fun a b h ↦ by
      have h' : (a.anchor, a.treeIdx) = (b.anchor, b.treeIdx) := by simpa using h
      exact HardVertex.ext (congrArg Prod.fst h') (congrArg Prod.snd h'))

instance instNonempty (t : ℕ) : Nonempty (HardVertex t) :=
  ⟨⟨⟨0, by omega⟩, ⟨0, pow_pos (by norm_num) t⟩⟩⟩

/-- Order of `H_t`: `|V(H_t)| = (8t + 1) * 2^t = hardOrder t`. -/
theorem card_hardVertex (t : ℕ) : Fintype.card (HardVertex t) = hardOrder t := by
  rw [Fintype.card_congr (equivProd t), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rfl

end HardVertex

/-- The cycle vertex `c_i` of `H_t` (`treeIdx = 0`). -/
def cycleVertex (t : ℕ) (i : Fin (8 * t + 1)) : HardVertex t :=
  ⟨i, ⟨0, pow_pos (by norm_num) t⟩⟩

/-- The cycle attachment vertex `a(v) = c_i` of `v ∈ V(H_t)`. -/
def anchorVertex {t : ℕ} (v : HardVertex t) : HardVertex t :=
  cycleVertex t v.anchor

lemma cycleVertex_anchor {t : ℕ} (i : Fin (8 * t + 1)) : (cycleVertex t i).anchor = i := by
  simp [cycleVertex]

lemma cycleVertex_treeIdx_val {t : ℕ} (i : Fin (8 * t + 1)) :
    (cycleVertex t i).treeIdx.val = 0 := by
  simp [cycleVertex]

lemma anchorVertex_eq {t : ℕ} (v : HardVertex t) : anchorVertex v = cycleVertex t v.anchor := by
  simp [anchorVertex]

/-- Depth in the anchor-plus-tree cluster: `0` at the cycle vertex `u = 0`, and
`⌊log₂ u⌋ + 1` for tree vertices `u ≥ 1`. -/
def treeDepthNat (u : ℕ) : ℕ :=
  if u = 0 then 0 else Nat.log 2 u + 1

/-- Distance `δ(v)` from `v` to its cycle anchor `a(v)` in `H_t`. -/
def treeDepth {t : ℕ} (v : HardVertex t) : ℕ :=
  treeDepthNat v.treeIdx.val

lemma treeDepthNat_zero : treeDepthNat 0 = 0 := by
  simp [treeDepthNat]

lemma treeDepthNat_one : treeDepthNat 1 = 1 := by
  simp [treeDepthNat]

lemma treeDepthNat_eq_zero_iff {u : ℕ} : treeDepthNat u = 0 ↔ u = 0 := by
  unfold treeDepthNat
  split_ifs with h <;> simp [h]

lemma treeDepthNat_div_two_add_one {u : ℕ} (hu : 1 ≤ u) :
    treeDepthNat (u / 2) + 1 = treeDepthNat u := by
  unfold treeDepthNat
  have hu0 : u ≠ 0 := by omega
  simp only [hu0, ↓reduceIte]
  by_cases hu1 : u = 1
  · subst hu1; simp
  · have hdiv0 : u / 2 ≠ 0 := by omega
    simp only [hdiv0, ↓reduceIte]
    have hlog : Nat.log 2 u = Nat.log 2 (u / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by norm_num) (by omega)
    omega

lemma treeDepthNat_le_of_lt_pow {t u : ℕ} (hu : u < 2 ^ t) :
    treeDepthNat u ≤ t := by
  unfold treeDepthNat
  split_ifs with h0
  · exact Nat.zero_le t
  · have hlt : Nat.log 2 u < t := Nat.log_lt_of_lt_pow h0 hu
    omega

lemma treeDepthNat_pow_sub_one {t : ℕ} (ht : 1 ≤ t) :
    treeDepthNat (2 ^ t - 1) = t := by
  have hpos : 2 ^ t ≥ 2 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hne : 2 ^ t - 1 ≠ 0 := by omega
  have hle : treeDepthNat (2 ^ t - 1) ≤ t := treeDepthNat_le_of_lt_pow (by omega)
  have hge : 2 ^ (t - 1) ≤ 2 ^ t - 1 := by
    have h1 : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    have h2 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hlog : t - 1 ≤ Nat.log 2 (2 ^ t - 1) := Nat.le_log_of_pow_le (by norm_num) hge
  unfold treeDepthNat at hle ⊢
  simp only [hne, ↓reduceIte] at hle ⊢
  omega

lemma treeDepth_cycleVertex {t : ℕ} (i : Fin (8 * t + 1)) :
    treeDepth (cycleVertex t i) = 0 := by
  simp [treeDepth, cycleVertex, treeDepthNat_zero]

lemma treeDepth_le {t : ℕ} (v : HardVertex t) : treeDepth v ≤ t :=
  treeDepthNat_le_of_lt_pow v.treeIdx.isLt

lemma treeDepth_eq_zero_iff {t : ℕ} (v : HardVertex t) :
    treeDepth v = 0 ↔ v = anchorVertex v := by
  constructor
  · intro h
    have h0 : v.treeIdx.val = 0 := treeDepthNat_eq_zero_iff.mp h
    exact HardVertex.ext rfl (Fin.ext h0)
  · intro h
    rw [h, anchorVertex_eq, treeDepth_cycleVertex]

/-! ### Cycle modular arithmetic helpers on `Fin (8 * t + 1)` -/

lemma fin_val_neg_of_ne_zero {n : ℕ} [NeZero n] {x : Fin n} (hx : x ≠ 0) :
    (-x).val = n - x.val := by
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h ↦ hx (Fin.ext (by simpa using h)))
  have hlt := x.isLt
  rw [Fin.val_neg' x]
  exact Nat.mod_eq_of_lt (by omega)

lemma fin_one_val {t : ℕ} (ht : 1 ≤ t) : ((1 : Fin (8 * t + 1))).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

lemma cycleGraph_adj_iff_add_sub {t : ℕ} (ht : 1 ≤ t) (a b : Fin (8 * t + 1)) :
    (cycleGraph (8 * t + 1)).Adj a b ↔ a = b + 1 ∨ a = b - 1 := by
  rw [cycleGraph_adj']
  have h1 : ((1 : Fin (8 * t + 1))).val = 1 := fin_one_val ht
  constructor
  · rintro (h | h)
    · left
      have hEq : a - b = 1 := Fin.ext (h.trans h1.symm)
      have := eq_add_of_sub_eq hEq
      calc a = 1 + b := this
        _ = b + 1 := by abel
    · right
      have hEq : b - a = 1 := Fin.ext (h.trans h1.symm)
      have := eq_add_of_sub_eq hEq
      calc a = (1 + a) - 1 := by abel
        _ = b - 1 := by rw [← this]
  · rintro (rfl | rfl)
    · left
      have hEq : b + 1 - b = (1 : Fin (8 * t + 1)) := by abel
      rw [hEq, h1]
    · right
      have hEq : b - (b - 1) = (1 : Fin (8 * t + 1)) := by abel
      rw [hEq, h1]

/-- Shortest-path distance on the cycle `C_t` of length `8t + 1`. -/
def cycleDist (t : ℕ) (i j : Fin (8 * t + 1)) : ℕ :=
  min (j - i).val (i - j).val

lemma cycleDist_eq (t : ℕ) (i j : Fin (8 * t + 1)) :
    cycleDist t i j = min (j - i).val (i - j).val := by
  simp [cycleDist]

lemma cycleDist_self (t : ℕ) (i : Fin (8 * t + 1)) : cycleDist t i i = 0 := by
  simp [cycleDist]

lemma cycleDist_comm (t : ℕ) (i j : Fin (8 * t + 1)) : cycleDist t i j = cycleDist t j i := by
  simp [cycleDist, min_comm]

lemma cycleDist_eq_zero_iff {t : ℕ} {i j : Fin (8 * t + 1)} :
    cycleDist t i j = 0 ↔ i = j := by
  unfold cycleDist
  constructor
  · intro h
    rcases min_choice (j - i).val (i - j).val with hmin | hmin
    · rw [hmin] at h
      have : j - i = 0 := Fin.ext h
      exact (sub_eq_zero.mp this).symm
    · rw [hmin] at h
      have : i - j = 0 := Fin.ext h
      exact sub_eq_zero.mp this
  · rintro rfl
    simp

lemma cycleDist_add_left (t : ℕ) (a i j : Fin (8 * t + 1)) :
    cycleDist t (a + i) (a + j) = cycleDist t i j := by
  simp [cycleDist]

lemma cycleDist_le (t : ℕ) (i j : Fin (8 * t + 1)) : cycleDist t i j ≤ 4 * t := by
  by_cases h : i = j
  · subst h; simp [cycleDist]
  · have hne : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hneg : i - j = -(j - i) := (neg_sub j i).symm
    have hsum : (j - i).val + (i - j).val = 8 * t + 1 := by
      rw [hneg, fin_val_neg_of_ne_zero hne]
      have hlt := (j - i).isLt
      omega
    unfold cycleDist
    omega

lemma cycleDist_antipodal_vals {t : ℕ} (ht : 1 ≤ t) (i : Fin (8 * t + 1)) :
    cycleDist t i (i + ⟨4 * t, by omega⟩) = 4 * t ∧
    cycleDist t i (i + ⟨4 * t + 1, by omega⟩) = 4 * t := by
  have h1 : cycleDist t 0 ⟨4 * t, by omega⟩ = 4 * t := by
    unfold cycleDist
    have hsub1 : ((⟨4 * t, by omega⟩ : Fin (8 * t + 1)) - 0).val = 4 * t := by simp
    have hne : (⟨4 * t, by omega⟩ : Fin (8 * t + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hsub2 : ((0 : Fin (8 * t + 1)) - ⟨4 * t, by omega⟩).val = 4 * t + 1 := by
      rw [zero_sub, fin_val_neg_of_ne_zero hne]
      simp; omega
    rw [hsub1, hsub2]
    omega
  have h2 : cycleDist t 0 ⟨4 * t + 1, by omega⟩ = 4 * t := by
    unfold cycleDist
    have hsub1 : ((⟨4 * t + 1, by omega⟩ : Fin (8 * t + 1)) - 0).val = 4 * t + 1 := by simp
    have hne : (⟨4 * t + 1, by omega⟩ : Fin (8 * t + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    have hsub2 : ((0 : Fin (8 * t + 1)) - ⟨4 * t + 1, by omega⟩).val = 4 * t := by
      rw [zero_sub, fin_val_neg_of_ne_zero hne]
      simp; omega
    rw [hsub1, hsub2]
    omega
  constructor
  · have := cycleDist_add_left t i 0 ⟨4 * t, by omega⟩
    simpa using this.trans h1
  · have := cycleDist_add_left t i 0 ⟨4 * t + 1, by omega⟩
    simpa using this.trans h2

/-- Left antipodal endpoint `c_{i + 4t}` for cycle anchor `i`. -/
def antipodalLeft (t : ℕ) (i : Fin (8 * t + 1)) : HardVertex t :=
  cycleVertex t (i + Fin.ofNat (8 * t + 1) (4 * t))

/-- Right antipodal endpoint `c_{i + 4t + 1}` for cycle anchor `i`. -/
def antipodalRight (t : ℕ) (i : Fin (8 * t + 1)) : HardVertex t :=
  cycleVertex t (i + Fin.ofNat (8 * t + 1) (4 * t + 1))

lemma antipodalLeft_eq {t : ℕ} (i : Fin (8 * t + 1)) :
    antipodalLeft t i = cycleVertex t (i + ⟨4 * t, by omega⟩) := by
  unfold antipodalLeft
  congr 2
  ext
  simp [Nat.mod_eq_of_lt (show 4 * t < 8 * t + 1 by omega)]

lemma antipodalRight_eq {t : ℕ} (ht : 1 ≤ t) (i : Fin (8 * t + 1)) :
    antipodalRight t i = cycleVertex t (i + ⟨4 * t + 1, by omega⟩) := by
  unfold antipodalRight
  congr 2
  ext
  simp [Nat.mod_eq_of_lt (show 4 * t + 1 < 8 * t + 1 by omega)]

/-- Adjacency predicate of `H_t`: cycle edges on `treeIdx = 0` plus parent-child binary tree
edges `{u, u / 2}` (`u ≥ 1`) inside each anchor's cluster. -/
def hardAdj (t : ℕ) (x y : HardVertex t) : Prop :=
  (x.treeIdx.val = 0 ∧ y.treeIdx.val = 0 ∧ (cycleGraph (8 * t + 1)).Adj x.anchor y.anchor) ∨
  (x.anchor = y.anchor ∧
    ((1 ≤ x.treeIdx.val ∧ x.treeIdx.val / 2 = y.treeIdx.val) ∨
     (1 ≤ y.treeIdx.val ∧ y.treeIdx.val / 2 = x.treeIdx.val)))

instance instDecidableHardAdj (t : ℕ) : DecidableRel (hardAdj t) :=
  fun x y ↦ inferInstanceAs (Decidable (
    (x.treeIdx.val = 0 ∧ y.treeIdx.val = 0 ∧ (cycleGraph (8 * t + 1)).Adj x.anchor y.anchor) ∨
    (x.anchor = y.anchor ∧
      ((1 ≤ x.treeIdx.val ∧ x.treeIdx.val / 2 = y.treeIdx.val) ∨
       (1 ≤ y.treeIdx.val ∧ y.treeIdx.val / 2 = x.treeIdx.val)))))

/-- The hard graph `H_t` (`t ≥ 1`) of Section 3.1 of arXiv:2608.17358. -/
def hardGraph (t : ℕ) : SimpleGraph (HardVertex t) where
  Adj := hardAdj t
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hx0, hy0, hcyc⟩ | ⟨hanc, h1 | h2⟩
    · exact Or.inl ⟨hy0, hx0, hcyc.symm⟩
    · exact Or.inr ⟨hanc.symm, Or.inr h1⟩
    · exact Or.inr ⟨hanc.symm, Or.inl h2⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hcyc⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact (cycleGraph (8 * t + 1)).loopless.irrefl _ hcyc
    · omega
    · omega⟩

lemma hardGraph_adj_iff (t : ℕ) (x y : HardVertex t) :
    (hardGraph t).Adj x y ↔
      (x.treeIdx.val = 0 ∧ y.treeIdx.val = 0 ∧ (cycleGraph (8 * t + 1)).Adj x.anchor y.anchor) ∨
      (x.anchor = y.anchor ∧
        ((1 ≤ x.treeIdx.val ∧ x.treeIdx.val / 2 = y.treeIdx.val) ∨
         (1 ≤ y.treeIdx.val ∧ y.treeIdx.val / 2 = x.treeIdx.val))) :=
  Iff.rfl

instance instDecidableRelHardGraph (t : ℕ) : DecidableRel (hardGraph t).Adj :=
  fun x y ↦ decidable_of_iff (hardAdj t x y) (by rfl)

lemma hardGraph_adj_cycle {t : ℕ} {i j : Fin (8 * t + 1)}
    (h : (cycleGraph (8 * t + 1)).Adj i j) :
    (hardGraph t).Adj (cycleVertex t i) (cycleVertex t j) :=
  Or.inl ⟨rfl, rfl, h⟩

lemma hardGraph_adj_tree_parent {t : ℕ} (i : Fin (8 * t + 1)) (u : Fin (2 ^ t))
    (hu : 1 ≤ u.val) :
    (hardGraph t).Adj ⟨i, ⟨u.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) u.isLt⟩⟩ ⟨i, u⟩ :=
  Or.inr ⟨rfl, Or.inr ⟨hu, rfl⟩⟩

lemma hardGraph_adj_antipodal {t : ℕ} (ht : 1 ≤ t) (i : Fin (8 * t + 1)) :
    (hardGraph t).Adj (antipodalLeft t i) (antipodalRight t i) := by
  rw [antipodalLeft_eq, antipodalRight_eq ht]
  apply hardGraph_adj_cycle
  rw [cycleGraph_adj_iff_add_sub ht]
  right
  have h1 : (1 : Fin (8 * t + 1)).val = 1 := fin_one_val ht
  have hadd : (⟨4 * t + 1, by omega⟩ : Fin (8 * t + 1)) = ⟨4 * t, by omega⟩ + 1 := by
    ext
    rw [Fin.val_add, h1]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [hadd]
  abel

/-! ### Exact graph distances and walks on `H_t` -/

section Distance

lemma cycleDist_adj_le {t : ℕ} (ht : 1 ≤ t) {a i j : Fin (8 * t + 1)}
    (h : (cycleGraph (8 * t + 1)).Adj i j) :
    cycleDist t a j ≤ cycleDist t a i + 1 := by
  have hj_eq : j = i + 1 ∨ j = i - 1 := (cycleGraph_adj_iff_add_sub ht j i).mp h.symm
  have h1 : (1 : Fin (8 * t + 1)).val = 1 := fin_one_val ht
  have hshift : ∀ x y : Fin (8 * t + 1),
      (y = x + 1 ∨ y = x - 1) → cycleDist t 0 y ≤ cycleDist t 0 x + 1 := by
    intro x y hxy
    unfold cycleDist
    have hsub0 : ∀ z : Fin (8 * t + 1), (z - 0).val = z.val := fun z ↦ by simp
    have h0sub : ∀ z : Fin (8 * t + 1),
        (0 - z).val = if z.val = 0 then 0 else 8 * t + 1 - z.val := by
      intro z
      by_cases hz : z = 0
      · subst hz; simp
      · have hzval : z.val ≠ 0 := fun hv ↦ hz (Fin.ext hv)
        rw [zero_sub, fin_val_neg_of_ne_zero hz]
        simp [hzval]
    rw [hsub0, hsub0, h0sub, h0sub]
    rcases hxy with rfl | rfl
    · have hadd : (x + 1).val = (x.val + 1) % (8 * t + 1) := by rw [Fin.val_add, h1]
      have hxlt := x.isLt
      by_cases htop : x.val + 1 = 8 * t + 1
      · have : (x + 1).val = 0 := by rw [hadd, htop, Nat.mod_self]
        rw [this]; simp
      · have hlt' : x.val + 1 < 8 * t + 1 := by omega
        have : (x + 1).val = x.val + 1 := by rw [hadd, Nat.mod_eq_of_lt hlt']
        rw [this]
        split_ifs <;> omega
    · have hsub : (x - 1).val = if x.val = 0 then 8 * t else x.val - 1 := by
        by_cases hx0 : x = 0
        · subst hx0
          have h1ne : (1 : Fin (8 * t + 1)) ≠ 0 := by
            intro hc; have := congrArg Fin.val hc; rw [h1] at this; simp at this
          rw [zero_sub, fin_val_neg_of_ne_zero h1ne, h1]; simp
        · have hxval : x.val ≠ 0 := fun hv ↦ hx0 (Fin.ext hv)
          rw [Fin.val_sub_one_of_ne_zero hx0]
          simp [hxval]
      rw [hsub]
      have hxlt := x.isLt
      split_ifs <;> omega
  rw [← cycleDist_add_left t (-a) a j, ← cycleDist_add_left t (-a) a i]
  simp only [neg_add_cancel]
  apply hshift
  rcases hj_eq with rfl | rfl
  · left; abel
  · right; abel

private lemma hardGraph_adj_treeDepth_le {t : ℕ} {x y : HardVertex t}
    (h : (hardGraph t).Adj x y) :
    treeDepth y ≤ treeDepth x + 1 ∧ treeDepth x ≤ treeDepth y + 1 := by
  rcases h with ⟨hx0, hy0, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · simp [treeDepth, hx0, hy0, treeDepthNat_zero]
  · have := treeDepthNat_div_two_add_one h1
    simp only [treeDepth, h2] at this ⊢
    omega
  · have := treeDepthNat_div_two_add_one h1
    simp only [treeDepth, h2] at this ⊢
    omega

private lemma hardGraph_adj_cycleDist_le {t : ℕ} (ht : 1 ≤ t) (a : Fin (8 * t + 1))
    {x y : HardVertex t} (h : (hardGraph t).Adj x y) :
    cycleDist t a y.anchor ≤ cycleDist t a x.anchor + 1 := by
  rcases h with ⟨_, _, hcyc⟩ | ⟨hanc, _⟩
  · exact cycleDist_adj_le ht hcyc
  · rw [hanc]; omega

private lemma walk_treeDepth_diff_le {t : ℕ} {x y : HardVertex t} (w : (hardGraph t).Walk x y) :
    treeDepth x ≤ treeDepth y + w.length ∧ treeDepth y ≤ treeDepth x + w.length := by
  induction w with
  | nil => omega
  | cons hadj _ ih =>
    have hstep := hardGraph_adj_treeDepth_le hadj
    simp only [Walk.length_cons]
    omega

private lemma walk_cycleDist_diff_le {t : ℕ} (ht : 1 ≤ t) (a : Fin (8 * t + 1))
    {x y : HardVertex t} (w : (hardGraph t).Walk x y) :
    cycleDist t a y.anchor ≤ cycleDist t a x.anchor + w.length := by
  induction w with
  | nil => simp
  | cons hadj _ ih =>
    have hstep := hardGraph_adj_cycleDist_le ht a hadj
    simp only [Walk.length_cons]
    omega

private lemma exists_tree_walk_to_anchor {t : ℕ} (v : HardVertex t) :
    ∃ w : (hardGraph t).Walk v (cycleVertex t v.anchor), w.length = treeDepth v := by
  rcases v with ⟨i, u⟩
  suffices ∀ n (u : Fin (2 ^ t)), u.val = n →
      ∃ w : (hardGraph t).Walk ⟨i, u⟩ (cycleVertex t i), w.length = treeDepthNat u.val from
    this u.val u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    by_cases hu0 : u.val = 0
    · have hEq : (⟨i, u⟩ : HardVertex t) = cycleVertex t i :=
        HardVertex.ext rfl (Fin.ext hu0)
      refine ⟨Walk.nil.copy hEq.symm rfl, ?_⟩
      simp [hu0, treeDepthNat_zero]
    · have h1 : 1 ≤ u.val := by omega
      let u' : Fin (2 ^ t) := ⟨u.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) u.isLt⟩
      have hadj : (hardGraph t).Adj ⟨i, u⟩ ⟨i, u'⟩ :=
        (hardGraph_adj_tree_parent i u h1).symm
      obtain ⟨w', hw'⟩ := ih (u.val / 2) (by omega) u' rfl
      refine ⟨Walk.cons hadj w', ?_⟩
      simp only [Walk.length_cons, hw']
      exact treeDepthNat_div_two_add_one h1

private lemma exists_cycle_walk {t : ℕ} (ht : 1 ≤ t) (i j : Fin (8 * t + 1)) :
    ∃ w : (hardGraph t).Walk (cycleVertex t i) (cycleVertex t j),
      w.length = cycleDist t i j := by
  have hadj_succ : ∀ a : Fin (8 * t + 1),
      (hardGraph t).Adj (cycleVertex t a) (cycleVertex t (a + 1)) := by
    intro a
    apply hardGraph_adj_cycle
    rw [cycleGraph_adj_iff_add_sub ht]
    right; abel
  have hwalk_add : ∀ (m : ℕ) (a : Fin (8 * t + 1)),
      ∃ w : (hardGraph t).Walk (cycleVertex t a)
        (cycleVertex t (a + Fin.ofNat (8 * t + 1) m)), w.length = m := by
    intro m
    induction m with
    | zero =>
      intro a
      have h0 : a + Fin.ofNat (8 * t + 1) 0 = a := by simp
      exact ⟨Walk.nil.copy rfl (congrArg (cycleVertex t) h0.symm), by simp⟩
    | succ m ih =>
      intro a
      obtain ⟨w, hw⟩ := ih (a + 1)
      have hEq : a + 1 + Fin.ofNat (8 * t + 1) m = a + Fin.ofNat (8 * t + 1) (m + 1) := by
        ext
        simp only [Fin.val_add, Fin.val_ofNat, fin_one_val ht]
        rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mod_mod, Nat.add_assoc, Nat.add_comm 1 m]
      refine ⟨Walk.cons (hadj_succ a) (w.copy rfl (congrArg (cycleVertex t) hEq)), ?_⟩
      simp [hw]
  unfold cycleDist
  by_cases hle : (j - i).val ≤ (i - j).val
  · rw [min_eq_left hle]
    obtain ⟨w, hw⟩ := hwalk_add (j - i).val i
    have hEq : i + Fin.ofNat (8 * t + 1) (j - i).val = j := by
      have hfin : Fin.ofNat (8 * t + 1) (j - i).val = j - i := by
        ext; simp
      rw [hfin]; abel
    exact ⟨w.copy rfl (congrArg (cycleVertex t) hEq), by simp [hw]⟩
  · rw [min_eq_right (le_of_not_ge hle)]
    obtain ⟨w, hw⟩ := hwalk_add (i - j).val j
    have hEq : j + Fin.ofNat (8 * t + 1) (i - j).val = i := by
      have hfin : Fin.ofNat (8 * t + 1) (i - j).val = i - j := by
        ext; simp
      rw [hfin]; abel
    exact ⟨(w.copy rfl (congrArg (cycleVertex t) hEq)).reverse, by simp [hw]⟩

/-- The hard graph `H_t` is connected for all `t ≥ 1`. -/
theorem hardGraph_connected {t : ℕ} (ht : 1 ≤ t) : (hardGraph t).Connected := by
  refine Connected.mk fun x y ↦ ?_
  obtain ⟨wx, _⟩ := exists_tree_walk_to_anchor x
  obtain ⟨wc, _⟩ := exists_cycle_walk ht x.anchor y.anchor
  obtain ⟨wy, _⟩ := exists_tree_walk_to_anchor y
  exact (wx.append (wc.append wy.reverse)).reachable

private lemma walk_crosses_anchor_of_ne_anchor {t : ℕ} {x y : HardVertex t}
    (hxy : x.anchor ≠ y.anchor) (w : (hardGraph t).Walk x y) :
    ∃ (w₁ : (hardGraph t).Walk x (cycleVertex t x.anchor))
      (w₂ : (hardGraph t).Walk (cycleVertex t x.anchor) (cycleVertex t y.anchor))
      (w₃ : (hardGraph t).Walk (cycleVertex t y.anchor) y),
      w₁.length + w₂.length + w₃.length = w.length := by
  suffices h1 : ∀ {a b : HardVertex t} (p : (hardGraph t).Walk a b),
      a.anchor ≠ b.anchor →
      ∃ (p₁ : (hardGraph t).Walk a (cycleVertex t a.anchor))
        (p₂ : (hardGraph t).Walk (cycleVertex t a.anchor) b),
        p₁.length + p₂.length = p.length by
    obtain ⟨w₁, wrem, hlen1⟩ := h1 w hxy
    have hne' : y.anchor ≠ (cycleVertex t x.anchor).anchor := by
      rw [cycleVertex_anchor]; exact hxy.symm
    obtain ⟨w₃rev, w₂rev, hlen2⟩ := h1 wrem.reverse hne'
    refine ⟨w₁, w₂rev.reverse, w₃rev.reverse, ?_⟩
    simp only [Walk.length_reverse] at hlen2 ⊢
    have hrev : wrem.reverse.length = wrem.length := Walk.length_reverse wrem
    omega
  intro a b p hab
  induction p with
  | nil => exact absurd rfl hab
  | @cons u v z hadj tail ih =>
    by_cases hv : v.anchor = u.anchor
    · obtain ⟨p₁, p₂, hlen⟩ := ih (hv.symm ▸ hab)
      have hanc : cycleVertex t u.anchor = cycleVertex t v.anchor := by rw [hv]
      refine ⟨Walk.cons hadj (p₁.copy rfl hanc.symm), p₂.copy hanc.symm rfl, ?_⟩
      simp only [Walk.length_cons, Walk.length_copy]
      omega
    · rcases hadj with ⟨hu0, hv0, hcyc⟩ | ⟨hanc, _⟩
      · have hu_eq : u = cycleVertex t u.anchor := HardVertex.ext rfl (Fin.ext hu0)
        refine ⟨Walk.nil.copy rfl hu_eq,
          (Walk.cons (Or.inl ⟨hu0, hv0, hcyc⟩) tail).copy hu_eq rfl, ?_⟩
        simp [Walk.length_copy]
      · exact absurd hanc.symm hv

/-- Exact graph distance between vertices in different anchor clusters of `H_t`. -/
theorem hardGraph_dist_of_ne_anchor {t : ℕ} (ht : 1 ≤ t) {x y : HardVertex t}
    (hxy : x.anchor ≠ y.anchor) :
    (hardGraph t).dist x y = treeDepth x + cycleDist t x.anchor y.anchor + treeDepth y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨wx, hwx⟩ := exists_tree_walk_to_anchor x
    obtain ⟨wc, hwc⟩ := exists_cycle_walk ht x.anchor y.anchor
    obtain ⟨wy, hwy⟩ := exists_tree_walk_to_anchor y
    have hle := dist_le (wx.append (wc.append wy.reverse))
    rw [Walk.length_append, Walk.length_append, Walk.length_reverse, hwx, hwc, hwy] at hle
    omega
  · obtain ⟨w, hw⟩ := (hardGraph_connected ht).exists_walk_length_eq_dist x y
    obtain ⟨w₁, w₂, w₃, hsum⟩ := walk_crosses_anchor_of_ne_anchor hxy w
    have h1 : treeDepth x ≤ w₁.length := by
      have := (walk_treeDepth_diff_le w₁).1
      rw [treeDepth_cycleVertex] at this
      omega
    have h2 : cycleDist t x.anchor y.anchor ≤ w₂.length := by
      have := walk_cycleDist_diff_le ht x.anchor w₂
      rw [cycleVertex_anchor, cycleVertex_anchor, cycleDist_self] at this
      omega
    have h3 : treeDepth y ≤ w₃.length := by
      have := (walk_treeDepth_diff_le w₃).2
      rw [treeDepth_cycleVertex] at this
      omega
    omega

/-- Exact graph distance between any vertex `x` and any cycle vertex `c_j` of `H_t`. -/
theorem hardGraph_dist_cycleVertex {t : ℕ} (ht : 1 ≤ t) (x : HardVertex t)
    (j : Fin (8 * t + 1)) :
    (hardGraph t).dist x (cycleVertex t j) = treeDepth x + cycleDist t x.anchor j := by
  by_cases hj : x.anchor = j
  · subst hj
    rw [cycleDist_self, add_zero]
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw⟩ := exists_tree_walk_to_anchor x
      exact hw ▸ dist_le w
    · obtain ⟨w, hw⟩ :=
        (hardGraph_connected ht).exists_walk_length_eq_dist x (cycleVertex t x.anchor)
      have := (walk_treeDepth_diff_le w).1
      rw [treeDepth_cycleVertex, hw] at this
      omega
  · have h := hardGraph_dist_of_ne_anchor ht (x := x) (y := cycleVertex t j) hj
    rw [cycleVertex_anchor, treeDepth_cycleVertex, add_zero] at h
    exact h

lemma hardGraph_dist_le_sum {t : ℕ} (ht : 1 ≤ t) (x y : HardVertex t) :
    (hardGraph t).dist x y ≤ treeDepth x + cycleDist t x.anchor y.anchor + treeDepth y := by
  obtain ⟨wx, hwx⟩ := exists_tree_walk_to_anchor x
  obtain ⟨wc, hwc⟩ := exists_cycle_walk ht x.anchor y.anchor
  obtain ⟨wy, hwy⟩ := exists_tree_walk_to_anchor y
  have hle := dist_le (wx.append (wc.append wy.reverse))
  rw [Walk.length_append, Walk.length_append, Walk.length_reverse, hwx, hwc, hwy] at hle
  omega

end Distance

/-! ### Lemma 1: Basic properties of `H_t` (`lem:properties`) -/

section BasicProperties

lemma hardGraph_degree_le_three {t : ℕ} (ht : 1 ≤ t) (v : HardVertex t) :
    (hardGraph t).degree v ≤ 3 := by
  rcases v with ⟨i, u⟩
  by_cases hu0 : u.val = 0
  · let tOne : Fin (2 ^ t) := ⟨1, by
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht⟩
    let s : Finset (HardVertex t) :=
      {cycleVertex t (i - 1), cycleVertex t (i + 1), ⟨i, tOne⟩}
    have hsub : (hardGraph t).neighborFinset ⟨i, u⟩ ⊆ s := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rcases hw with ⟨_, hw0, hcyc⟩ | ⟨hanc, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
      · dsimp only at hcyc
        have hcyc' := (cycleGraph_adj_iff_add_sub ht w.anchor i).mp hcyc.symm
        have hw_eq : w = cycleVertex t w.anchor := HardVertex.ext rfl (Fin.ext hw0)
        rw [hw_eq]
        rcases hcyc' with hadd | hsub
        · simp [s, hadd]
        · simp [s, hsub]
      · dsimp only at h1; omega
      · dsimp only at hanc h2
        have hw1 : w.treeIdx.val = 1 := by omega
        have hw_eq : w = ⟨i, tOne⟩ := HardVertex.ext hanc.symm (Fin.ext hw1)
        simp [s, hw_eq]
    calc
      (hardGraph t).degree ⟨i, u⟩ = ((hardGraph t).neighborFinset ⟨i, u⟩).card := rfl
      _ ≤ s.card := Finset.card_le_card hsub
      _ ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have h2 : ({cycleVertex t (i + 1), ⟨i, tOne⟩} : Finset (HardVertex t)).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega
  · let pIdx : Fin (2 ^ t) := ⟨u.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) u.isLt⟩
    let c1 : Fin (2 ^ t) := if h : 2 * u.val < 2 ^ t then ⟨2 * u.val, h⟩ else pIdx
    let c2 : Fin (2 ^ t) := if h : 2 * u.val + 1 < 2 ^ t then ⟨2 * u.val + 1, h⟩ else pIdx
    let s : Finset (HardVertex t) := {⟨i, pIdx⟩, ⟨i, c1⟩, ⟨i, c2⟩}
    have hsub : (hardGraph t).neighborFinset ⟨i, u⟩ ⊆ s := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rcases hw with ⟨h0, _, _⟩ | ⟨hanc, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · dsimp only at h0; exact absurd h0 hu0
      · dsimp only at hanc h2
        have hw_eq : w = ⟨i, pIdx⟩ := HardVertex.ext hanc.symm (Fin.ext h2.symm)
        simp [s, hw_eq]
      · dsimp only at hanc h2
        have hcases : w.treeIdx.val = 2 * u.val ∨ w.treeIdx.val = 2 * u.val + 1 := by omega
        rcases hcases with hwv | hwv
        · have hlt : 2 * u.val < 2 ^ t := hwv ▸ w.treeIdx.isLt
          have hw_eq : w = ⟨i, c1⟩ :=
            HardVertex.ext hanc.symm (Fin.ext (by simp [c1, hlt, hwv]))
          simp [s, hw_eq]
        · have hlt : 2 * u.val + 1 < 2 ^ t := hwv ▸ w.treeIdx.isLt
          have hw_eq : w = ⟨i, c2⟩ :=
            HardVertex.ext hanc.symm (Fin.ext (by simp [c2, hlt, hwv]))
          simp [s, hw_eq]
    calc
      (hardGraph t).degree ⟨i, u⟩ = ((hardGraph t).neighborFinset ⟨i, u⟩).card := rfl
      _ ≤ s.card := Finset.card_le_card hsub
      _ ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have h2 : ({⟨i, c1⟩, ⟨i, c2⟩} : Finset (HardVertex t)).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega

/-- Maximum degree bound `Δ(H_t) ≤ 3` (Lemma 1 of arXiv:2608.17358). -/
theorem hardGraph_maxDegree_le_three {t : ℕ} (ht : 1 ≤ t) :
    (hardGraph t).maxDegree ≤ 3 :=
  (hardGraph t).maxDegree_le_of_forall_degree_le 3 (hardGraph_degree_le_three ht)

/-- Every cycle of `H_t` lies entirely on the cycle vertices `treeIdx = 0`. -/
theorem hardGraph_cycle_support_treeIdx_eq_zero {t : ℕ} {v : HardVertex t}
    {w : (hardGraph t).Walk v v} (hw : w.IsCycle) :
    ∀ x ∈ w.support, x.treeIdx.val = 0 := by
  classical
  by_contra h
  push Not at h
  have hne : w.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr (Walk.start_mem_support w)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image w.support.toFinset
    (fun z ↦ z.treeIdx.val) hne
  rcases h with ⟨x, hx_mem, hx_ne⟩
  have hm_pos : 1 ≤ m.treeIdx.val := by
    have := hm_max x (List.mem_toFinset.mpr hx_mem)
    omega
  have hm_supp : m ∈ w.support := List.mem_toFinset.mp hm_mem
  let wr := w.rotate m hm_supp
  have hwr_cyc : wr.IsCycle := hw.rotate hm_supp
  have hwr_supp : ∀ z ∈ wr.support, z.treeIdx.val ≤ m.treeIdx.val := by
    intro z hz
    have hz' : z ∈ w.support := (Walk.mem_support_rotate_iff w m hm_supp).mp hz
    exact hm_max z (List.mem_toFinset.mpr hz')
  have hwr_len : 3 ≤ wr.length := hwr_cyc.three_le_length
  have hfirst_adj : (hardGraph t).Adj m (wr.getVert 1) := by
    have := wr.adj_getVert_succ (show 0 < wr.length by omega)
    simpa using this
  have hlast_adj : (hardGraph t).Adj (wr.getVert (wr.length - 1)) m := by
    have := wr.adj_getVert_succ (show wr.length - 1 < wr.length by omega)
    have hsub : wr.length - 1 + 1 = wr.length := by omega
    rw [hsub, Walk.getVert_length] at this
    exact this
  have huniq_le : ∀ z : HardVertex t, (hardGraph t).Adj m z →
      z.treeIdx.val ≤ m.treeIdx.val →
      z = ⟨m.anchor, ⟨m.treeIdx.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) m.treeIdx.isLt⟩⟩ := by
    intro z hadj hle
    rcases hadj with ⟨hm0, _, _⟩ | ⟨hanc, ⟨_, h2⟩ | ⟨_, h2⟩⟩
    · omega
    · exact HardVertex.ext hanc.symm (Fin.ext h2.symm)
    · omega
  have h1 : wr.getVert 1 =
      ⟨m.anchor, ⟨m.treeIdx.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) m.treeIdx.isLt⟩⟩ :=
    huniq_le _ hfirst_adj (hwr_supp _ (wr.getVert_mem_support 1))
  have h2 : wr.getVert (wr.length - 1) =
      ⟨m.anchor, ⟨m.treeIdx.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) m.treeIdx.isLt⟩⟩ :=
    huniq_le _ hlast_adj.symm (hwr_supp _ (wr.getVert_mem_support (wr.length - 1)))
  have hEq : wr.getVert 1 = wr.getVert (wr.length - 1) := h1.trans h2.symm
  have hnd : wr.support.tail.Nodup := hwr_cyc.support_nodup
  have hlen_tail : wr.support.tail.length = wr.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have ha : wr.support.tail[0]'(by omega) = wr.getVert 1 := by
    rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
  have hb : wr.support.tail[wr.length - 2]'(by omega) = wr.getVert (wr.length - 1) := by
    rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
    congr 1; omega
  have hidx := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨0, by omega⟩)
    (a₂ := ⟨wr.length - 2, by omega⟩) (by simpa [ha, hb] using hEq)
  have : 0 = wr.length - 2 := congrArg Fin.val hidx
  omega

private lemma cycleGraph_cycle_length_eq {n : ℕ} (hn : 3 ≤ n) {u : Fin n}
    {w : (cycleGraph n).Walk u u} (hw : w.IsCycle) :
    w.length = n := by
  classical
  have hclosed : ∀ x ∈ w.support, ∀ y : Fin n, (cycleGraph n).Adj x y → y ∈ w.support := by
    intro x hx y hxy
    let wr := w.rotate x hx
    have hwr_cyc : wr.IsCycle := hw.rotate hx
    have hwr_len : 3 ≤ wr.length := hwr_cyc.three_le_length
    have h1_adj : (cycleGraph n).Adj x (wr.getVert 1) := by
      have := wr.adj_getVert_succ (show 0 < wr.length by omega)
      simpa using this
    have h2_adj : (cycleGraph n).Adj x (wr.getVert (wr.length - 1)) := by
      have := wr.adj_getVert_succ (show wr.length - 1 < wr.length by omega)
      have hsub : wr.length - 1 + 1 = wr.length := by omega
      rw [hsub, Walk.getVert_length] at this
      exact this.symm
    have hne : wr.getVert 1 ≠ wr.getVert (wr.length - 1) := by
      intro hEq
      have hnd := hwr_cyc.support_nodup
      have hlen_tail : wr.support.tail.length = wr.length := by
        rw [List.length_tail, Walk.length_support]; omega
      have ha : wr.support.tail[0]'(by omega) = wr.getVert 1 := by
        rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
      have hb : wr.support.tail[wr.length - 2]'(by omega) = wr.getVert (wr.length - 1) := by
        rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
        congr 1; omega
      have hidx := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨0, by omega⟩)
        (a₂ := ⟨wr.length - 2, by omega⟩) (by simpa [ha, hb] using hEq)
      have : 0 = wr.length - 2 := congrArg Fin.val hidx
      omega
    have hdeg2 : (cycleGraph n).degree x = 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      exact cycleGraph_degree_three_le
    let pair : Finset (Fin n) := {wr.getVert 1, wr.getVert (wr.length - 1)}
    have hsub : pair ⊆ (cycleGraph n).neighborFinset x := by
      intro z hz
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact h1_adj
      · exact h2_adj
    have hcard : pair.card = 2 := Finset.card_pair hne
    have hEq_nb : pair = (cycleGraph n).neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact le_of_eq hdeg2)
    have hy_nb : y ∈ pair := by
      rw [hEq_nb, mem_neighborFinset]
      exact hxy
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hy_nb
    rcases hy_nb with rfl | rfl
    · exact (Walk.mem_support_rotate_iff w x hx).mp (wr.getVert_mem_support 1)
    · exact (Walk.mem_support_rotate_iff w x hx).mp (wr.getVert_mem_support (wr.length - 1))
  have hall : ∀ y : Fin n, y ∈ w.support := by
    intro y
    have hreach : (cycleGraph n).Reachable u y := preconnected_cycleGraph u y
    obtain ⟨p⟩ := hreach
    have hmem : ∀ {a b : Fin n} (q : (cycleGraph n).Walk a b),
        a ∈ w.support → b ∈ w.support := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => exact fun ha ↦ ih (hclosed _ ha _ hadj)
    exact hmem p (Walk.start_mem_support w)
  have htail_mem : ∀ y : Fin n, y ∈ w.support.tail := by
    intro y
    have hy := hall y
    by_cases hyu : y = u
    · subst hyu
      cases hw' : w with
      | nil => exact absurd hw' hw.ne_nil
      | cons _ tail =>
        simp only [Walk.support_cons, List.tail_cons]
        exact Walk.end_mem_support tail
    · cases hw' : w with
      | nil => exact absurd hw' hw.ne_nil
      | cons _ tail =>
        rw [hw', Walk.support_cons, List.mem_cons] at hy
        simp only [Walk.support_cons, List.tail_cons]
        exact hy.resolve_left hyu
  have hcard_tail : w.support.tail.toFinset = Finset.univ := by
    ext y
    simp [htail_mem y]
  have hnodup : w.support.tail.Nodup := hw.support_nodup
  have hlen : w.support.tail.length = n := by
    rw [← List.toFinset_card_of_nodup hnodup, hcard_tail, Finset.card_univ, Fintype.card_fin]
  have hlen2 : w.support.tail.length = w.length := by
    rw [List.length_tail, Walk.length_support]; omega
  omega

private def projCycleWalk {t : ℕ} :
    ∀ {a b : HardVertex t} (p : (hardGraph t).Walk a b),
      (∀ z ∈ p.support, z.treeIdx.val = 0) →
      (cycleGraph (8 * t + 1)).Walk a.anchor b.anchor
  | _, _, Walk.nil, _ => Walk.nil
  | x, _, @Walk.cons _ _ _ y _ hadj tail, h0 =>
    have hx0 : x.treeIdx.val = 0 := h0 x (by simp)
    have hy0 : y.treeIdx.val = 0 := h0 y (by simp)
    have hcyc : (cycleGraph (8 * t + 1)).Adj x.anchor y.anchor := by
      rcases hadj with ⟨_, _, hc⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · exact hc
      · omega
      · omega
    Walk.cons hcyc (projCycleWalk tail fun u hu ↦ h0 u (by simp [hu]))

private lemma projCycleWalk_length {t : ℕ} :
    ∀ {a b : HardVertex t} (p : (hardGraph t).Walk a b)
      (h0 : ∀ z ∈ p.support, z.treeIdx.val = 0),
      (projCycleWalk p h0).length = p.length
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ tail, h0 => by
    simp only [projCycleWalk, Walk.length_cons, projCycleWalk_length tail]

private lemma projCycleWalk_support {t : ℕ} :
    ∀ {a b : HardVertex t} (p : (hardGraph t).Walk a b)
      (h0 : ∀ z ∈ p.support, z.treeIdx.val = 0),
      (projCycleWalk p h0).support = p.support.map HardVertex.anchor
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ tail, h0 => by
    simp only [projCycleWalk, Walk.support_cons, List.map_cons, projCycleWalk_support tail]

private lemma projCycleWalk_edges {t : ℕ} :
    ∀ {a b : HardVertex t} (p : (hardGraph t).Walk a b)
      (h0 : ∀ z ∈ p.support, z.treeIdx.val = 0),
      (projCycleWalk p h0).edges = p.edges.map (Sym2.map HardVertex.anchor)
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ tail, h0 => by
    simp only [projCycleWalk, Walk.edges_cons, List.map_cons, projCycleWalk_edges tail]
    rfl

/-- Every cycle in `H_t` (`t ≥ 1`) has exact length `8t + 1`. -/
theorem hardGraph_cycle_length_eq {t : ℕ} (ht : 1 ≤ t) {v : HardVertex t}
    {w : (hardGraph t).Walk v v} (hw : w.IsCycle) :
    w.length = hardGirth t := by
  have hall0 := hardGraph_cycle_support_treeIdx_eq_zero hw
  let pw := projCycleWalk w hall0
  have hinj_supp : Set.InjOn HardVertex.anchor {z : HardVertex t | z ∈ w.support} := by
    intro a ha b hb hEq
    exact HardVertex.ext hEq (Fin.ext ((hall0 a ha).trans (hall0 b hb).symm))
  have hpw_cyc : pw.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · rw [projCycleWalk_edges]
      refine hw.edges_nodup.map_on ?_
      intro e₁ he₁ e₂ he₂ hmap
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have ha₁ : a₁ ∈ w.support := Walk.fst_mem_support_of_mem_edges w he₁
      have hb₁ : b₁ ∈ w.support := Walk.snd_mem_support_of_mem_edges w he₁
      have ha₂ : a₂ ∈ w.support := Walk.fst_mem_support_of_mem_edges w he₂
      have hb₂ : b₂ ∈ w.support := Walk.snd_mem_support_of_mem_edges w he₂
      change s(a₁.anchor, b₁.anchor) = s(a₂.anchor, b₂.anchor) at hmap
      rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hinj_supp ha₁ ha₂ h1, hinj_supp hb₁ hb₂ h2]
      · rw [hinj_supp ha₁ hb₂ h1, hinj_supp hb₁ ha₂ h2, Sym2.eq_swap]
    · intro hnil
      have hlen : pw.length = 0 := hnil ▸ rfl
      rw [projCycleWalk_length] at hlen
      have := hw.three_le_length
      omega
    · rw [projCycleWalk_support, ← List.map_tail]
      refine hw.support_nodup.map_on ?_
      intro a ha b hb hEq
      exact hinj_supp (List.mem_of_mem_tail ha) (List.mem_of_mem_tail hb) hEq
  have hlen := cycleGraph_cycle_length_eq (show 3 ≤ 8 * t + 1 by omega) hpw_cyc
  rw [projCycleWalk_length] at hlen
  exact hlen

/-- Extended girth `egirth (H_t) = 8t + 1` (Lemma 1 of arXiv:2608.17358). -/
theorem hardGraph_egirth {t : ℕ} (ht : 1 ≤ t) :
    (hardGraph t).egirth = (hardGirth t : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · let f : cycleGraph (8 * t + 1) →g hardGraph t :=
      ⟨cycleVertex t, fun h ↦ hardGraph_adj_cycle h⟩
    have hf_inj : Function.Injective f := fun a b h ↦ congrArg HardVertex.anchor h
    have hn : 8 * t + 1 = (8 * t - 2) + 3 := by omega
    let c0 : (cycleGraph ((8 * t - 2) + 3)).Walk 0 0 := cycleGraph.cycle (8 * t - 2)
    have hc0 : c0.IsCycle := cycleGraph.isCycle_cycle
    have hlen0 : c0.length = 8 * t + 1 := by
      dsimp only [c0]
      rw [cycleGraph.length_cycle]
      omega
    let e : cycleGraph ((8 * t - 2) + 3) ≃g cycleGraph (8 * t + 1) :=
      { toEquiv := finCongr hn.symm
        map_rel_iff' := by
          intro a b
          simp only [cycleGraph_adj', finCongr_apply]
          have hval : ∀ x y : Fin ((8 * t - 2) + 3),
              (Fin.cast hn.symm x - Fin.cast hn.symm y).val = (x - y).val := by
            intro x y
            rw [Fin.val_sub, Fin.val_sub]
            simp only [Fin.val_cast, hn]
          rw [hval a b, hval b a] }
    let c := c0.map (f.comp e.toHom)
    have hc : c.IsCycle := hc0.map (hf_inj.comp e.injective)
    calc
      (hardGraph t).egirth ≤ (c.length : ℕ∞) := hc.egirth_le_length
      _ = (hardGirth t : ℕ∞) := by
        have hclen : c.length = hardGirth t := by
          dsimp only [c, hardGirth]
          rw [Walk.length_map, hlen0]
        rw [hclen]
  · rw [le_egirth]
    intro a w hw
    rw [hardGraph_cycle_length_eq ht hw]

/-- Girth `g(H_t) = 8t + 1` (Lemma 1 of arXiv:2608.17358). -/
theorem hardGraph_girth {t : ℕ} (ht : 1 ≤ t) :
    (hardGraph t).girth = hardGirth t := by
  rw [girth, hardGraph_egirth ht]
  rfl

/-- Extended diameter `ediam (H_t) = 6t` (Lemma 1 of arXiv:2608.17358). -/
theorem hardGraph_ediam {t : ℕ} (ht : 1 ≤ t) :
    (hardGraph t).ediam = ((6 * t : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rw [ediam_le_iff]
    intro x y
    rw [← ((hardGraph_connected ht) x y).coe_dist_eq_edist]
    norm_cast
    have h1 := hardGraph_dist_le_sum ht x y
    have h2 := treeDepth_le x
    have h3 := cycleDist_le t x.anchor y.anchor
    have h4 := treeDepth_le y
    omega
  · let x : HardVertex t := ⟨⟨0, by omega⟩, ⟨2 ^ t - 1, by
      have : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num); omega⟩⟩
    let y : HardVertex t := ⟨⟨4 * t, by omega⟩, ⟨2 ^ t - 1, by
      have : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num); omega⟩⟩
    have hne : x.anchor ≠ y.anchor := by
      intro h
      have := congrArg Fin.val h
      simp [x, y] at this
      omega
    have hdist : (hardGraph t).dist x y = 6 * t := by
      rw [hardGraph_dist_of_ne_anchor ht hne]
      have hd : treeDepth x = t := treeDepthNat_pow_sub_one ht
      have hd' : treeDepth y = t := treeDepthNat_pow_sub_one ht
      have hc : cycleDist t x.anchor y.anchor = 4 * t := by
        have := (cycleDist_antipodal_vals ht (0 : Fin (8 * t + 1))).1
        simpa [x, y] using this
      omega
    calc
      ((6 * t : ℕ) : ℕ∞) = ((hardGraph t).dist x y : ℕ∞) := by rw [hdist]
      _ = (hardGraph t).edist x y := ((hardGraph_connected ht) x y).coe_dist_eq_edist
      _ ≤ (hardGraph t).ediam := edist_le_ediam

/-- Diameter `D(H_t) = 6t` (Lemma 1 of arXiv:2608.17358). -/
theorem hardGraph_diam {t : ℕ} (ht : 1 ≤ t) :
    (hardGraph t).diam = 6 * t := by
  rw [diam, hardGraph_ediam ht]
  rfl

/-- Explicit non-asymptotic logarithmic sandwich `t ≤ log₂ n_t ≤ 5t` for all `t ≥ 1`. -/
theorem logb_hardOrder_bounds {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) ≤ Real.logb 2 (hardOrder t : ℝ) ∧ Real.logb 2 (hardOrder t : ℝ) ≤ 5 * (t : ℝ) := by
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hord_ge : (2 : ℝ) ^ t ≤ (hardOrder t : ℝ) := by
    unfold hardOrder
    push_cast
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
    have : (1 : ℝ) ≤ 8 * (t : ℝ) + 1 := by linarith
    nlinarith
  have h8t_le : 8 * t + 1 ≤ 2 ^ (4 * t) := by
    suffices ∀ n : ℕ, 1 ≤ n → 8 * n + 1 ≤ 2 ^ (4 * n) from this t ht
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; norm_num
      · have ih' : 8 * m + 1 ≤ 2 ^ (4 * m) := ih (by omega)
        have hpow : 2 ^ (4 * (m + 1)) = 16 * 2 ^ (4 * m) := by
          rw [show 4 * (m + 1) = 4 * m + 4 by omega, pow_add]
          ring
        rw [hpow]
        omega
  have hord_le : (hardOrder t : ℝ) ≤ (2 : ℝ) ^ (5 * t) := by
    unfold hardOrder
    have hnat : (8 * t + 1) * 2 ^ t ≤ 2 ^ (5 * t) := by
      calc (8 * t + 1) * 2 ^ t ≤ 2 ^ (4 * t) * 2 ^ t := Nat.mul_le_mul_right _ h8t_le
        _ = 2 ^ (4 * t + t) := (pow_add 2 _ _).symm
        _ = 2 ^ (5 * t) := by ring_nf
    exact_mod_cast hnat
  constructor
  · have h1 : Real.logb 2 ((2 : ℝ) ^ t) ≤ Real.logb 2 (hardOrder t : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) h2pow_pos hord_ge
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  · have h2 : Real.logb 2 (hardOrder t : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (5 * t)) :=
      Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le h2pow_pos hord_ge) hord_le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    push_cast at h2
    exact h2

/-- Explicit natural-logarithm bounds `(log 2) t ≤ log n_t ≤ (5 log 2) t` for `t ≥ 1`. -/
theorem log_hardOrder_bounds {t : ℕ} (ht : 1 ≤ t) :
    Real.log 2 * (t : ℝ) ≤ Real.log (hardOrder t : ℝ) ∧
    Real.log (hardOrder t : ℝ) ≤ 5 * Real.log 2 * (t : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨h1, h2⟩ := logb_hardOrder_bounds ht
  rw [Real.logb] at h1 h2
  have h1' : Real.log 2 * (t : ℝ) ≤ Real.log (hardOrder t : ℝ) := by
    have := (le_div_iff₀ hlog2).mp h1
    linarith
  have h2' : Real.log (hardOrder t : ℝ) ≤ 5 * Real.log 2 * (t : ℝ) := by
    have := (div_le_iff₀ hlog2).mp h2
    linarith
  exact ⟨h1', h2'⟩

/-- Asymptotic girth `g(H_t) = Θ(log n_t)` (Lemma 1 of arXiv:2608.17358). -/
theorem hardGirth_isTheta_log :
    (fun t : ℕ ↦ ((hardGraph t).girth : ℝ)) =Θ[atTop]
      (fun t : ℕ ↦ Real.log (hardOrder t : ℝ)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨9 / Real.log 2, eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
    have ⟨hlo, _⟩ := log_hardOrder_bounds ht
    have hg : ((hardGraph t).girth : ℝ) = 8 * (t : ℝ) + 1 := by
      rw [hardGraph_girth ht]; unfold hardGirth; push_cast; rfl
    have hlog_nn : 0 ≤ Real.log (hardOrder t : ℝ) := by
      have : (0 : ℝ) ≤ (t : ℝ) := by positivity
      nlinarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hlog_nn, hg]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have h9 : 8 * (t : ℝ) + 1 ≤ 9 * (t : ℝ) := by linarith
    have hmul : 9 * (t : ℝ) ≤ 9 / Real.log 2 * Real.log (hardOrder t : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨5 * Real.log 2 / 8, eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
    have ⟨hlo, hhi⟩ := log_hardOrder_bounds ht
    have hg : ((hardGraph t).girth : ℝ) = 8 * (t : ℝ) + 1 := by
      rw [hardGraph_girth ht]; unfold hardGirth; push_cast; rfl
    have hlog_nn : 0 ≤ Real.log (hardOrder t : ℝ) := by
      have : (0 : ℝ) ≤ (t : ℝ) := by positivity
      nlinarith
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity), hg]
    nlinarith

/-- Asymptotic diameter `D(H_t) = Θ(log n_t)` (Lemma 1 of arXiv:2608.17358). -/
theorem hardDiam_isTheta_log :
    (fun t : ℕ ↦ ((hardGraph t).diam : ℝ)) =Θ[atTop]
      (fun t : ℕ ↦ Real.log (hardOrder t : ℝ)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨6 / Real.log 2, eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
    have ⟨hlo, _⟩ := log_hardOrder_bounds ht
    have hd : ((hardGraph t).diam : ℝ) = 6 * (t : ℝ) := by
      rw [hardGraph_diam ht]; push_cast; rfl
    have hlog_nn : 0 ≤ Real.log (hardOrder t : ℝ) := by
      have : (0 : ℝ) ≤ (t : ℝ) := by positivity
      nlinarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hlog_nn, hd]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨5 * Real.log 2 / 6, eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
    have ⟨hlo, hhi⟩ := log_hardOrder_bounds ht
    have hd : ((hardGraph t).diam : ℝ) = 6 * (t : ℝ) := by
      rw [hardGraph_diam ht]; push_cast; rfl
    have hlog_nn : 0 ≤ Real.log (hardOrder t : ℝ) := by
      have : (0 : ℝ) ≤ (t : ℝ) := by positivity
      nlinarith
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity), hd]
    nlinarith

end BasicProperties

end Papers.arxiv_2608_17358

end
