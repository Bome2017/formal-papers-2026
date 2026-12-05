module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristiano G. Sabiu, "Exact topology of
   conservative multiplicative cascades: An ultrametric transfer-operator genus",
   arXiv:2608.24897 (v1), https://arxiv.org/abs/2608.24897. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Papers.arxiv_2608_24897.TransferOperator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Base-b Grid-to-Tree Bijection, Ultrametric LCA Depth, and Plaquette Alignment

Formalizes the grid-to-tree encoding, tree ultrametric structure, exact open-line adjacent-pair
common-ancestor depth distribution, and finite-grid dyadic plaquette alignment combinatorics of
Section III.B (, Fig. 2(b)–(c)) and Result 1 of
`arXiv:2608.24897v1` under standard Lean axioms:

1. **1D and 2D base-`b` grid-to-tree bijections** (`gridWordEquiv`, `grid2DWordEquiv`):
   big-endian base-`b` digit encoding `Fin (b ^ j) ≃ (Fin j → Fin b)` and its 2D quadtree
   product `Fin (b ^ j) × Fin (b ^ j) ≃ (Fin j → Fin b × Fin b)`, supporting both top-down
   (`Fin.cons`, root-to-leaf) and bottom-up (`Fin.snoc`, parent-to-child) decompositions, as well
   as coordinate reflection `swapBranch`.
2. **Lowest-common-ancestor depth and canonical ultrametric** (`lcaDepth`,
   `treeUltrametricDist`, `isUltrametricDist_treeUltrametricDist`):
   longest common prefix length on `Fin j → α`, satisfying the strong ultrametric inequality
   `min (lcaDepth u v) (lcaDepth v w) ≤ lcaDepth u w`, yielding `IsUltrametricDist` for any
   branching scale `1 ≤ b`.
3. **Exact open-line adjacent-pair LCA distribution** (`card_adjPair_lcaDepth_eq`,
   `card_adjPair_lcaDepth_div`):
   on an open 1D grid of side `b ^ j` (`2 ≤ b`), exactly `b ^ k * (b - 1)` of the `b ^ j - 1`
   adjacent pairs branch at ancestor depth `k < j`, giving normalized frequency
   `ancestralWeight b j k = b ^ k * (b - 1) / (b ^ j - 1)`, with identical distributions for
   horizontal and vertical adjacent pairs on the 2D grid.
4. **Finite-grid dyadic `2 × 2` plaquette alignment classes** (`evenCornerEquiv`,
   `oddCornerEquiv`, `plaquetteCell`, `evenEvenPlaquettes`, `mixedPlaquettes`,
   `oddOddPlaquettes`):
   for `b = 2`, partitions the `(2 ^ j - 1)^2` plaquettes into even-even (`2^(j-1) × 2^(j-1)`,
   weight `p_e^2`), mixed even-odd / odd-even (`2 * 2^(j-1) * (2^(j-1) - 1)`, weight `2 p_e p_o`),
   and odd-odd (`(2^(j-1) - 1)^2`, weight `p_o^2`) alignment classes.

## Main declarations

- `Papers.arxiv_2608_24897.gridWordEquiv`, `Papers.arxiv_2608_24897.grid2DWordEquiv`:
  1D and 2D base-`b` grid-to-tree bijections.
- `Papers.arxiv_2608_24897.lcaDepth`, `Papers.arxiv_2608_24897.treeUltrametricDist`,
  `Papers.arxiv_2608_24897.isUltrametricDist_treeUltrametricDist`:
  lowest-common-ancestor depth and canonical `IsUltrametricDist` instance.
- `Papers.arxiv_2608_24897.adjLeft`, `Papers.arxiv_2608_24897.adjRight`,
  `Papers.arxiv_2608_24897.card_adjPair_lcaDepth_eq`,
  `Papers.arxiv_2608_24897.card_adjPair_lcaDepth_div`:
  exact open-line adjacent-pair LCA depth counts and `ancestralWeight` ratios.
- `Papers.arxiv_2608_24897.plaquetteCell`, `Papers.arxiv_2608_24897.evenEvenPlaquettes`,
  `Papers.arxiv_2608_24897.mixedPlaquettes`, `Papers.arxiv_2608_24897.oddOddPlaquettes`,
  `Papers.arxiv_2608_24897.sum_plaquette_alignment_split`:
  2D dyadic `2 × 2` plaquette alignment partition and exact finite-grid weights.

## Source correspondence

- `paper1_letter.tex`:
  - Fig. `\ref{fig:closure}`(b) & Eq. `\eqref{eq:pair}`: `gridWordEquiv`, `grid2DWordEquiv`,
    `lcaDepth`, `isUltrametricDist_treeUltrametricDist`, `card_adjPair_lcaDepth_eq`,
    `card_adjPair_lcaDepth_div`, `lcaDepth_grid2D_horiz_eq`, `lcaDepth_grid2D_vert_eq`.
  - Fig. `\ref{fig:closure}`(c) & Eq. `\eqref{eq:plaq}`: `evenCornerEquiv`, `oddCornerEquiv`,
    `plaquetteCell`, `plaquette_evenEven_word`, `plaquette_evenOdd_word_zero`,
    `plaquette_evenOdd_word_one`, `plaquette_oddEven_word_zero`, `plaquette_oddEven_word_one`,
    `plaquette_oddOdd_word`, `card_evenEvenPlaquettes_div`, `card_mixedPlaquettes_div`,
    `card_oddOddPlaquettes_div`.
  - Result 1: general-base weight `b^k (b - 1) / (b^j - 1)` in
    `card_adjPair_lcaDepth_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_24897

noncomputable section

open scoped BigOperators

section GridToTree

private lemma mod_pow_div_pow_mod {n b j k : ℕ} (hk : k < j) :
    ((n % b ^ j) / b ^ k) % b = (n / b ^ k) % b := by
  have hdiv1 : n % b ^ j / b ^ k = (n / b ^ k) % b ^ (j - k) := by
    conv_lhs => rw [show j = (j - k) + k by omega, pow_add]
    exact Nat.mod_mul_left_div_self n (b ^ k) (b ^ (j - k))
  rw [hdiv1, show j - k = 1 + (j - k - 1) by omega, pow_add, pow_one]
  exact Nat.mod_mul_right_mod (n / b ^ k) b (b ^ (j - k - 1))

/-- Big-endian base-`b` grid-to-tree bijection `Fin (b ^ j) ≃ (Fin j → Fin b)`: coordinate `0` is
the coarsest branching digit (`x / b ^ (j - 1)`) and coordinate `Fin.last (j - 1)` is the finest
branching digit (`x % b`). -/
def gridWordEquiv (b : ℕ) [NeZero b] : (j : ℕ) → Fin (b ^ j) ≃ (Fin j → Fin b)
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ⟨0, pow_zero b ▸ Nat.zero_lt_one⟩
      left_inv := fun x ↦ by
        ext
        have hx : x.1 < 1 := by simpa [pow_zero] using x.2
        dsimp
        omega
      right_inv := fun _ ↦ funext fun r ↦ Fin.elim0 r }
  | j + 1 =>
    let divMod : Fin (b ^ (j + 1)) ≃ Fin b × Fin (b ^ j) :=
      { toFun := fun x ↦
          (⟨x.1 / b ^ j, (Nat.div_lt_iff_lt_mul (pow_pos (NeZero.pos b) j)).mpr
            (by rw [← pow_succ']; exact x.2)⟩,
           ⟨x.1 % b ^ j, Nat.mod_lt _ (pow_pos (NeZero.pos b) j)⟩)
        invFun := fun p ↦
          ⟨p.1.1 * b ^ j + p.2.1, by
            have h1 : (p.1.1 + 1) * b ^ j ≤ b * b ^ j := Nat.mul_le_mul_right _ p.1.2
            have h2 : (p.1.1 + 1) * b ^ j = p.1.1 * b ^ j + b ^ j := Nat.add_one_mul _ _
            have h3 : b * b ^ j = b ^ (j + 1) := (pow_succ' b j).symm
            have hy := p.2.2
            omega⟩
        left_inv := fun x ↦ by
          ext
          dsimp
          exact Nat.div_add_mod' x.1 (b ^ j)
        right_inv := fun p ↦ by
          have hpos : 0 < b ^ j := pow_pos (NeZero.pos b) j
          ext
          · dsimp
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt p.2.2, Nat.zero_add]
          · dsimp
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2] }
    divMod.trans
      ((Equiv.prodCongr (Equiv.refl (Fin b)) (gridWordEquiv b j)).trans
        (Fin.consEquiv (fun _ ↦ Fin b)))

theorem gridWordEquiv_zero_apply (b : ℕ) [NeZero b] (x : Fin (b ^ 0)) (r : Fin 0) :
    gridWordEquiv b 0 x r = Fin.elim0 r :=
  Fin.elim0 r

@[simp]
theorem gridWordEquiv_succ_apply_zero (b j : ℕ) [NeZero b] (x : Fin (b ^ (j + 1))) :
    gridWordEquiv b (j + 1) x 0 =
      ⟨x.1 / b ^ j, (Nat.div_lt_iff_lt_mul (pow_pos (NeZero.pos b) j)).mpr
        (by rw [← pow_succ']; exact x.2)⟩ := by
  simp [gridWordEquiv, Fin.consEquiv_apply]

@[simp]
theorem gridWordEquiv_succ_apply_succ (b j : ℕ) [NeZero b] (x : Fin (b ^ (j + 1))) (r : Fin j) :
    gridWordEquiv b (j + 1) x r.succ =
      gridWordEquiv b j ⟨x.1 % b ^ j, Nat.mod_lt _ (pow_pos (NeZero.pos b) j)⟩ r := by
  simp [gridWordEquiv, Fin.consEquiv_apply]

/-- Closed-form big-endian base-`b` digit formula `((x / b ^ (j - 1 - r)) % b)`. -/
theorem gridWordEquiv_apply (b j : ℕ) [NeZero b] (x : Fin (b ^ j)) (r : Fin j) :
    gridWordEquiv b j x r =
      ⟨(x.1 / b ^ (j - 1 - r.1)) % b, Nat.mod_lt _ (NeZero.pos b)⟩ := by
  induction j with
  | zero => exact Fin.elim0 r
  | succ j ih =>
    refine Fin.cases ?_ ?_ r
    · ext
      rw [gridWordEquiv_succ_apply_zero]
      have hlt : x.1 / b ^ j < b :=
        (Nat.div_lt_iff_lt_mul (pow_pos (NeZero.pos b) j)).mpr (by rw [← pow_succ']; exact x.2)
      simp [Nat.mod_eq_of_lt hlt]
    · intro s
      ext
      rw [gridWordEquiv_succ_apply_succ, ih]
      dsimp
      have hs : j - (s.1 + 1) = j - 1 - s.1 := by omega
      rw [hs]
      exact mod_pow_div_pow_mod (by omega)

theorem gridWordEquiv_symm_zero (b : ℕ) [NeZero b] (u : Fin 0 → Fin b) :
    (gridWordEquiv b 0).symm u = ⟨0, pow_zero b ▸ Nat.zero_lt_one⟩ :=
  rfl

@[simp]
theorem gridWordEquiv_symm_cons (b j : ℕ) [NeZero b] (d : Fin b) (v : Fin j → Fin b) :
    (gridWordEquiv b (j + 1)).symm (Fin.cons d v) =
      ⟨d.1 * b ^ j + ((gridWordEquiv b j).symm v).1, by
        have h1 : (d.1 + 1) * b ^ j ≤ b * b ^ j := Nat.mul_le_mul_right _ d.2
        have h2 : (d.1 + 1) * b ^ j = d.1 * b ^ j + b ^ j := Nat.add_one_mul _ _
        have h3 : b * b ^ j = b ^ (j + 1) := (pow_succ' b j).symm
        have hv := ((gridWordEquiv b j).symm v).2
        omega⟩ := by
  apply (gridWordEquiv b (j + 1)).injective
  rw [Equiv.apply_symm_apply]
  funext r
  refine Fin.cases ?_ ?_ r
  · ext
    rw [Fin.cons_zero, gridWordEquiv_succ_apply_zero]
    dsimp
    have hpos : 0 < b ^ j := pow_pos (NeZero.pos b) j
    have hv := ((gridWordEquiv b j).symm v).2
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hv, Nat.zero_add]
  · intro s
    rw [Fin.cons_succ, gridWordEquiv_succ_apply_succ]
    have hv := ((gridWordEquiv b j).symm v).2
    have hmod :
        (⟨(d.1 * b ^ j + ((gridWordEquiv b j).symm v).1) % b ^ j,
            Nat.mod_lt _ (pow_pos (NeZero.pos b) j)⟩ : Fin (b ^ j)) =
          (gridWordEquiv b j).symm v := by
      ext
      dsimp
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    rw [hmod, Equiv.apply_symm_apply]

/-- Big-endian positional evaluation formula for `(gridWordEquiv b j).symm`. -/
theorem val_gridWordEquiv_symm (b j : ℕ) [NeZero b] (u : Fin j → Fin b) :
    ((gridWordEquiv b j).symm u).1 = ∑ r : Fin j, (u r).1 * b ^ (j - 1 - r.1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hu : u = Fin.cons (u 0) (fun r : Fin j ↦ u r.succ) := (Fin.cons_self_tail u).symm
    rw [hu, gridWordEquiv_symm_cons]
    dsimp
    rw [ih, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, tsub_zero, Fin.cons_succ, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 2
    omega

/-- Bottom-up finest digit (`Fin.last m`) of `gridWordEquiv b (m + 1) x` equals `x % b`. -/
@[simp]
theorem gridWordEquiv_succ_apply_last (b m : ℕ) [NeZero b] (x : Fin (b ^ (m + 1))) :
    gridWordEquiv b (m + 1) x (Fin.last m) = ⟨x.1 % b, Nat.mod_lt _ (NeZero.pos b)⟩ := by
  ext
  rw [gridWordEquiv_apply]
  simp

/-- Bottom-up prefix digits (`r.castSucc`) of `gridWordEquiv b (m + 1) x` match the coarse cell
`x / b` at level `m`. -/
@[simp]
theorem gridWordEquiv_succ_apply_castSucc (b m : ℕ) [NeZero b] (x : Fin (b ^ (m + 1)))
    (r : Fin m) :
    gridWordEquiv b (m + 1) x r.castSucc =
      gridWordEquiv b m ⟨x.1 / b, (Nat.div_lt_iff_lt_mul (NeZero.pos b)).mpr
        (by rw [← pow_succ]; exact x.2)⟩ r := by
  ext
  rw [gridWordEquiv_apply, gridWordEquiv_apply]
  dsimp
  have hexp : m - r.1 = (m - 1 - r.1) + 1 := by omega
  have hpow : b ^ (m - r.1) = b * b ^ (m - 1 - r.1) := by rw [hexp, pow_succ']
  rw [hpow, Nat.div_div_eq_div_mul]

/-- Coarse parent prefix `Fin.init (gridWordEquiv b (m + 1) x)` equals the level-`m` word of
`x / b`. -/
theorem init_gridWordEquiv_succ (b m : ℕ) [NeZero b] (x : Fin (b ^ (m + 1))) :
    Fin.init (gridWordEquiv b (m + 1) x) =
      gridWordEquiv b m ⟨x.1 / b, (Nat.div_lt_iff_lt_mul (NeZero.pos b)).mpr
        (by rw [← pow_succ]; exact x.2)⟩ := by
  funext r
  exact gridWordEquiv_succ_apply_castSucc b m x r

/-- Bottom-up `Fin.snoc` decomposition of `gridWordEquiv b (m + 1) x`. -/
theorem gridWordEquiv_succ_eq_snoc (b m : ℕ) [NeZero b] (x : Fin (b ^ (m + 1))) :
    gridWordEquiv b (m + 1) x =
      Fin.snoc
        (gridWordEquiv b m ⟨x.1 / b, (Nat.div_lt_iff_lt_mul (NeZero.pos b)).mpr
          (by rw [← pow_succ]; exact x.2)⟩)
        ⟨x.1 % b, Nat.mod_lt _ (NeZero.pos b)⟩ := by
  funext r
  refine Fin.lastCases ?_ ?_ r
  · simp
  · intro s
    simp

/-- 2D base-`b` grid-to-quadtree bijection `Fin (b ^ j) × Fin (b ^ j) ≃ (Fin j → Fin b × Fin b)`. -/
def grid2DWordEquiv (b j : ℕ) [NeZero b] :
    (Fin (b ^ j) × Fin (b ^ j)) ≃ (Fin j → Fin b × Fin b) where
  toFun p r := (gridWordEquiv b j p.1 r, gridWordEquiv b j p.2 r)
  invFun w :=
    ((gridWordEquiv b j).symm (fun r ↦ (w r).1), (gridWordEquiv b j).symm (fun r ↦ (w r).2))
  left_inv p := by ext <;> simp
  right_inv w := by funext r; ext <;> simp

@[simp]
theorem grid2DWordEquiv_apply (b j : ℕ) [NeZero b] (p : Fin (b ^ j) × Fin (b ^ j)) (r : Fin j) :
    grid2DWordEquiv b j p r = (gridWordEquiv b j p.1 r, gridWordEquiv b j p.2 r) := rfl

@[simp]
theorem grid2DWordEquiv_symm_apply (b j : ℕ) [NeZero b] (w : Fin j → Fin b × Fin b) :
    (grid2DWordEquiv b j).symm w =
      ((gridWordEquiv b j).symm (fun r ↦ (w r).1), (gridWordEquiv b j).symm (fun r ↦ (w r).2)) :=
  rfl

/-- Coordinate reflection `(i₁, i₂) ↦ (i₂, i₁)` on 2D branching labels `Fin b × Fin b`. -/
def swapBranch {b : ℕ} (p : Fin b × Fin b) : Fin b × Fin b := (p.2, p.1)

@[simp]
lemma swapBranch_apply {b : ℕ} (p : Fin b × Fin b) : swapBranch p = (p.2, p.1) := rfl

lemma swapBranch_swapBranch {b : ℕ} (p : Fin b × Fin b) : swapBranch (swapBranch p) = p := rfl

/-- Swapping the `x` and `y` grid coordinates acts levelwise by `swapBranch` on tree words. -/
theorem grid2DWordEquiv_swap (b j : ℕ) [NeZero b] (x y : Fin (b ^ j)) :
    grid2DWordEquiv b j (y, x) = fun r ↦ swapBranch (grid2DWordEquiv b j (x, y) r) := rfl

/-- Coarse parent prefix `Fin.init (grid2DWordEquiv b (m + 1) p)` on the 2D grid. -/
theorem init_grid2DWordEquiv_succ (b m : ℕ) [NeZero b] (p : Fin (b ^ (m + 1)) × Fin (b ^ (m + 1))) :
    Fin.init (grid2DWordEquiv b (m + 1) p) =
      grid2DWordEquiv b m
        (⟨p.1.1 / b, (Nat.div_lt_iff_lt_mul (NeZero.pos b)).mpr
            (by rw [← pow_succ]; exact p.1.2)⟩,
         ⟨p.2.1 / b, (Nat.div_lt_iff_lt_mul (NeZero.pos b)).mpr
            (by rw [← pow_succ]; exact p.2.2)⟩) := by
  funext r
  ext <;> simp [Fin.init]

/-- Finest bottom-level sibling label of `grid2DWordEquiv b (m + 1) p`. -/
theorem grid2DWordEquiv_succ_apply_last (b m : ℕ) [NeZero b]
    (p : Fin (b ^ (m + 1)) × Fin (b ^ (m + 1))) :
    grid2DWordEquiv b (m + 1) p (Fin.last m) =
      (⟨p.1.1 % b, Nat.mod_lt _ (NeZero.pos b)⟩, ⟨p.2.1 % b, Nat.mod_lt _ (NeZero.pos b)⟩) := by
  ext <;> simp

end GridToTree

section UltrametricLCA

/-- Lowest-common-ancestor (longest common prefix) depth of two level-`j` tree words
`u v : Fin j → α`. -/
def lcaDepth {α : Type*} : {j : ℕ} → (Fin j → α) → (Fin j → α) → ℕ
  | 0, _, _ => 0
  | _ + 1, u, v => by
    classical
    exact if u 0 = v 0 then lcaDepth (fun r ↦ u r.succ) (fun r ↦ v r.succ) + 1 else 0

@[simp]
lemma lcaDepth_zero {α : Type*} (u v : Fin 0 → α) : lcaDepth u v = 0 := rfl

lemma lcaDepth_succ_of_eq {α : Type*} {j : ℕ} {u v : Fin (j + 1) → α} (h : u 0 = v 0) :
    lcaDepth u v = lcaDepth (fun r ↦ u r.succ) (fun r ↦ v r.succ) + 1 := by
  classical
  change (if u 0 = v 0 then lcaDepth (fun r ↦ u r.succ) (fun r ↦ v r.succ) + 1 else 0) = _
  simp [h]

lemma lcaDepth_succ_of_ne {α : Type*} {j : ℕ} {u v : Fin (j + 1) → α} (h : u 0 ≠ v 0) :
    lcaDepth u v = 0 := by
  classical
  change (if u 0 = v 0 then lcaDepth (fun r ↦ u r.succ) (fun r ↦ v r.succ) + 1 else 0) = _
  simp [h]

@[simp]
lemma lcaDepth_cons_same {α : Type*} {j : ℕ} (a : α) (u v : Fin j → α) :
    lcaDepth (Fin.cons a u) (Fin.cons a v) = lcaDepth u v + 1 := by
  rw [lcaDepth_succ_of_eq (by simp)]
  rfl

lemma lcaDepth_cons_eq_zero {α : Type*} {j : ℕ} {a b : α} (hab : a ≠ b) (u v : Fin j → α) :
    lcaDepth (Fin.cons a u) (Fin.cons b v) = 0 :=
  lcaDepth_succ_of_ne hab

/-- The LCA depth of two level-`j` words is at most `j`. -/
lemma lcaDepth_le {α : Type*} {j : ℕ} (u v : Fin j → α) : lcaDepth u v ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h : u 0 = v 0
    · rw [lcaDepth_succ_of_eq h]
      exact Nat.succ_le_succ (ih _ _)
    · rw [lcaDepth_succ_of_ne h]
      exact Nat.zero_le _

/-- For `k ≤ j`, `k ≤ lcaDepth u v` iff `u` and `v` agree on all coordinates `r < k`. -/
lemma le_lcaDepth_iff {α : Type*} {j : ℕ} (u v : Fin j → α) {k : ℕ} (hk : k ≤ j) :
    k ≤ lcaDepth u v ↔ ∀ r : Fin j, r.1 < k → u r = v r := by
  induction j generalizing k with
  | zero =>
    simp only [lcaDepth_zero, nonpos_iff_eq_zero]
    constructor
    · rintro rfl r
      exact Fin.elim0 r
    · intro _
      omega
  | succ j ih =>
    cases k with
    | zero =>
      simp
    | succ k =>
      have hk' : k ≤ j := Nat.succ_le_succ_iff.mp hk
      constructor
      · intro hle r
        by_cases h0 : u 0 = v 0
        · rw [lcaDepth_succ_of_eq h0] at hle
          refine Fin.cases (fun _ ↦ h0) (fun s hs ↦ ?_) r
          exact (ih _ _ hk').mp (Nat.succ_le_succ_iff.mp hle) s (Nat.succ_lt_succ_iff.mp hs)
        · rw [lcaDepth_succ_of_ne h0] at hle
          omega
      · intro hall
        have h0 : u 0 = v 0 := hall 0 (Nat.succ_pos k)
        rw [lcaDepth_succ_of_eq h0]
        refine Nat.succ_le_succ ((ih _ _ hk').mpr fun s hs ↦ ?_)
        exact hall s.succ (Nat.succ_lt_succ hs)

/-- Any coordinate strictly before `lcaDepth u v` agrees between `u` and `v`. -/
lemma eq_of_lt_lcaDepth {α : Type*} {j : ℕ} {u v : Fin j → α} {r : Fin j}
    (hr : r.1 < lcaDepth u v) : u r = v r :=
  (le_lcaDepth_iff u v (lcaDepth_le u v)).mp le_rfl r hr

@[simp]
theorem lcaDepth_self {α : Type*} {j : ℕ} (u : Fin j → α) : lcaDepth u u = j :=
  le_antisymm (lcaDepth_le u u) ((le_lcaDepth_iff u u le_rfl).mpr fun _ _ ↦ rfl)

theorem lcaDepth_eq_iff_eq {α : Type*} {j : ℕ} (u v : Fin j → α) :
    lcaDepth u v = j ↔ u = v := by
  constructor
  · intro h
    funext r
    exact eq_of_lt_lcaDepth (h.symm ▸ r.2)
  · rintro rfl
    exact lcaDepth_self u

theorem lcaDepth_lt_of_ne {α : Type*} {j : ℕ} {u v : Fin j → α} (h : u ≠ v) :
    lcaDepth u v < j :=
  Nat.lt_of_le_of_ne (lcaDepth_le u v) (fun heq ↦ h ((lcaDepth_eq_iff_eq u v).mp heq))

/-- At `k = lcaDepth u v < j`, the two words `u` and `v` disagree. -/
theorem ne_at_lcaDepth {α : Type*} {j : ℕ} {u v : Fin j → α} (h : u ≠ v) :
    u ⟨lcaDepth u v, lcaDepth_lt_of_ne h⟩ ≠ v ⟨lcaDepth u v, lcaDepth_lt_of_ne h⟩ := by
  intro heq
  have hle : lcaDepth u v + 1 ≤ lcaDepth u v := by
    rw [le_lcaDepth_iff u v (lcaDepth_lt_of_ne h)]
    intro r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | hlast
    · exact eq_of_lt_lcaDepth hlt
    · have hr' : r = ⟨lcaDepth u v, lcaDepth_lt_of_ne h⟩ := Fin.ext hlast
      rw [hr']
      exact heq
  omega

/-- Characterization of `lcaDepth u v = k` for `k < j`: agreement on `< k` and disagreement
at `k`. -/
theorem lcaDepth_eq_iff {α : Type*} {j : ℕ} (u v : Fin j → α) (k : ℕ) (hk : k < j) :
    lcaDepth u v = k ↔ (∀ r : Fin j, r.1 < k → u r = v r) ∧ u ⟨k, hk⟩ ≠ v ⟨k, hk⟩ := by
  constructor
  · rintro rfl
    exact ⟨fun _ hr ↦ eq_of_lt_lcaDepth hr,
      ne_at_lcaDepth (fun heq ↦ by simp [heq] at hk)⟩
  · rintro ⟨hagree, hdiff⟩
    have hle : k ≤ lcaDepth u v := (le_lcaDepth_iff u v (Nat.le_of_lt hk)).mpr hagree
    have hlt : lcaDepth u v < k + 1 := by
      by_contra hnot
      push Not at hnot
      exact hdiff (eq_of_lt_lcaDepth (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hnot))
    omega

theorem lcaDepth_comm {α : Type*} {j : ℕ} (u v : Fin j → α) :
    lcaDepth u v = lcaDepth v u := by
  apply le_antisymm
  · rw [le_lcaDepth_iff v u (lcaDepth_le u v)]
    intro r hr
    exact (eq_of_lt_lcaDepth hr).symm
  · rw [le_lcaDepth_iff u v (lcaDepth_le v u)]
    intro r hr
    exact (eq_of_lt_lcaDepth hr).symm

/-- Strong ultrametric inequality for `lcaDepth`:
`min (lcaDepth u v) (lcaDepth v w) ≤ lcaDepth u w`. -/
theorem min_lcaDepth_le {α : Type*} {j : ℕ} (u v w : Fin j → α) :
    min (lcaDepth u v) (lcaDepth v w) ≤ lcaDepth u w := by
  rw [le_lcaDepth_iff u w (min_le_of_left_le (lcaDepth_le u v))]
  intro r hr
  have huv : u r = v r := eq_of_lt_lcaDepth (lt_of_lt_of_le hr (min_le_left _ _))
  have hvw : v r = w r := eq_of_lt_lcaDepth (lt_of_lt_of_le hr (min_le_right _ _))
  exact huv.trans hvw

/-- Levelwise injective relabeling preserves `lcaDepth`. -/
theorem lcaDepth_comp_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) {j : ℕ}
    (u v : Fin j → α) :
    lcaDepth (fun r ↦ f (u r)) (fun r ↦ f (v r)) = lcaDepth u v := by
  apply le_antisymm
  · rw [le_lcaDepth_iff u v (lcaDepth_le _ _)]
    intro r hr
    exact hf (eq_of_lt_lcaDepth hr)
  · rw [le_lcaDepth_iff _ _ (lcaDepth_le u v)]
    intro r hr
    exact congrArg f (eq_of_lt_lcaDepth hr)

/-- If two level-`(m + 1)` words share their coarse prefix `Fin.init` and differ at `Fin.last m`,
their LCA depth is `m`. -/
theorem lcaDepth_of_init_eq {α : Type*} {m : ℕ} {u v : Fin (m + 1) → α}
    (hinit : Fin.init u = Fin.init v) (hlast : u (Fin.last m) ≠ v (Fin.last m)) :
    lcaDepth u v = m := by
  rw [lcaDepth_eq_iff u v m (Nat.lt_succ_self m)]
  refine ⟨fun r hr ↦ ?_, hlast⟩
  have hcast : r = (⟨r.1, hr⟩ : Fin m).castSucc := Fin.ext rfl
  rw [hcast]
  exact congrFun hinit ⟨r.1, hr⟩

/-- If two level-`(m + 1)` words already differ on their coarse prefix `Fin.init`, their LCA depth
equals the LCA depth of `Fin.init u` and `Fin.init v`. -/
theorem lcaDepth_of_init_ne {α : Type*} {m : ℕ} {u v : Fin (m + 1) → α}
    (hinit : Fin.init u ≠ Fin.init v) :
    lcaDepth u v = lcaDepth (Fin.init u) (Fin.init v) := by
  set k := lcaDepth (Fin.init u) (Fin.init v)
  have hk : k < m := lcaDepth_lt_of_ne hinit
  rw [lcaDepth_eq_iff u v k (Nat.lt_succ_of_lt hk)]
  refine ⟨fun r hr ↦ ?_, ne_at_lcaDepth hinit⟩
  have hcast : r = (⟨r.1, lt_trans hr hk⟩ : Fin m).castSucc := Fin.ext rfl
  rw [hcast]
  exact eq_of_lt_lcaDepth (u := Fin.init u) (v := Fin.init v) hr

/-- Canonical tree ultrametric distance `d(u, v) = b ^ (-lcaDepth u v)` for `u ≠ v` and `0` for
`u = v`. -/
def treeUltrametricDist {α : Type*} (b : ℝ) {j : ℕ} (u v : Fin j → α) : ℝ := by
  classical
  exact if u = v then 0 else b ^ (-(lcaDepth u v : ℤ))

@[simp]
theorem treeUltrametricDist_self {α : Type*} (b : ℝ) {j : ℕ} (u : Fin j → α) :
    treeUltrametricDist b u u = 0 := by
  classical
  change (if u = u then 0 else b ^ (-(lcaDepth u u : ℤ))) = 0
  simp

theorem treeUltrametricDist_of_ne {α : Type*} (b : ℝ) {j : ℕ} {u v : Fin j → α} (h : u ≠ v) :
    treeUltrametricDist b u v = b ^ (-(lcaDepth u v : ℤ)) := by
  classical
  change (if u = v then 0 else b ^ (-(lcaDepth u v : ℤ))) = _
  simp [h]

theorem treeUltrametricDist_comm {α : Type*} (b : ℝ) {j : ℕ} (u v : Fin j → α) :
    treeUltrametricDist b u v = treeUltrametricDist b v u := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [treeUltrametricDist_of_ne b huv, treeUltrametricDist_of_ne b (Ne.symm huv), lcaDepth_comm]

theorem treeUltrametricDist_nonneg {α : Type*} {b : ℝ} (hb : 0 ≤ b) {j : ℕ} (u v : Fin j → α) :
    0 ≤ treeUltrametricDist b u v := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [treeUltrametricDist_of_ne b huv]
    exact zpow_nonneg hb _

theorem treeUltrametricDist_eq_zero_iff {α : Type*} {b : ℝ} (hb : 0 < b) {j : ℕ}
    (u v : Fin j → α) :
    treeUltrametricDist b u v = 0 ↔ u = v := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [treeUltrametricDist_of_ne b huv]
    exact ⟨fun h ↦ absurd h (zpow_ne_zero _ hb.ne'), fun h ↦ absurd h huv⟩

/-- For any branching base `1 ≤ b`, `treeUltrametricDist b` satisfies the strong ultrametric
inequality `IsUltrametricDist`. -/
theorem isUltrametricDist_treeUltrametricDist {α : Type*} {b : ℝ} (hb : 1 ≤ b) (j : ℕ) :
    let instDist : Dist (Fin j → α) := ⟨treeUltrametricDist b⟩
    @IsUltrametricDist (Fin j → α) instDist := by
  intro instDist
  refine ⟨fun u v w ↦ ?_⟩
  change treeUltrametricDist b u w ≤ max (treeUltrametricDist b u v) (treeUltrametricDist b v w)
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  by_cases huw : u = w
  · subst huw
    rw [treeUltrametricDist_self]
    exact le_max_of_le_left (treeUltrametricDist_nonneg hb0 u v)
  by_cases huv : u = v
  · subst huv
    exact le_max_right _ _
  by_cases hvw : v = w
  · subst hvw
    exact le_max_left _ _
  rw [treeUltrametricDist_of_ne b huw, treeUltrametricDist_of_ne b huv,
    treeUltrametricDist_of_ne b hvw]
  have hmin : min (lcaDepth u v) (lcaDepth v w) ≤ lcaDepth u w := min_lcaDepth_le u v w
  rcases le_total (lcaDepth u v) (lcaDepth v w) with h1 | h2
  · have hle : (lcaDepth u v : ℤ) ≤ (lcaDepth u w : ℤ) := by
      exact_mod_cast (min_eq_left h1 ▸ hmin)
    exact le_max_of_le_left (zpow_le_zpow_right₀ hb (Int.neg_le_neg hle))
  · have hle : (lcaDepth v w : ℤ) ≤ (lcaDepth u w : ℤ) := by
      exact_mod_cast (min_eq_right h2 ▸ hmin)
    exact le_max_of_le_right (zpow_le_zpow_right₀ hb (Int.neg_le_neg hle))

end UltrametricLCA

section AdjacentPairLCA

/-- Left cell `x` of the `x`-th adjacent pair on the open 1D lattice `Fin (b ^ j)`. -/
def adjLeft (b j : ℕ) (x : Fin (b ^ j - 1)) : Fin (b ^ j) := ⟨x.1, by omega⟩

/-- Right cell `x + 1` of the `x`-th adjacent pair on the open 1D lattice `Fin (b ^ j)`. -/
def adjRight (b j : ℕ) (x : Fin (b ^ j - 1)) : Fin (b ^ j) := ⟨x.1 + 1, by omega⟩

@[simp]
lemma val_adjLeft (b j : ℕ) (x : Fin (b ^ j - 1)) : (adjLeft b j x).1 = x.1 := rfl

@[simp]
lemma val_adjRight (b j : ℕ) (x : Fin (b ^ j - 1)) : (adjRight b j x).1 = x.1 + 1 := rfl

lemma adjLeft_ne_adjRight (b j : ℕ) (x : Fin (b ^ j - 1)) : adjLeft b j x ≠ adjRight b j x := by
  intro h
  have := congrArg Fin.val h
  simp at this

private lemma adjPair_lcaDepth_eq_zero_of_mod_eq (b j : ℕ) [NeZero b] (x : Fin (b ^ (j + 1) - 1))
    (hmod : x.1 % b ^ j = b ^ j - 1) :
    lcaDepth (gridWordEquiv b (j + 1) (adjLeft b (j + 1) x))
      (gridWordEquiv b (j + 1) (adjRight b (j + 1) x)) = 0 := by
  have hpos : 0 < b ^ j := pow_pos (NeZero.pos b) j
  have hdiv_succ : (x.1 + 1) / b ^ j = x.1 / b ^ j + 1 := by
    have hdm := Nat.div_add_mod' x.1 (b ^ j)
    have hsplit : x.1 + 1 = (x.1 % b ^ j + 1) + (x.1 / b ^ j) * b ^ j := by omega
    have hrem : x.1 % b ^ j + 1 = b ^ j := by omega
    rw [hsplit, hrem, Nat.add_mul_div_right _ _ hpos, Nat.div_self hpos]
    omega
  refine lcaDepth_succ_of_ne ?_
  intro heq
  have hval := congrArg Fin.val heq
  simp only [gridWordEquiv_succ_apply_zero, val_adjLeft, val_adjRight, hdiv_succ] at hval
  omega

private lemma adjPair_lcaDepth_succ_of_mod_lt (b j : ℕ) [NeZero b] (x : Fin (b ^ (j + 1) - 1))
    (hmod : x.1 % b ^ j < b ^ j - 1) :
    lcaDepth (gridWordEquiv b (j + 1) (adjLeft b (j + 1) x))
        (gridWordEquiv b (j + 1) (adjRight b (j + 1) x)) =
      lcaDepth (gridWordEquiv b j (adjLeft b j ⟨x.1 % b ^ j, hmod⟩))
        (gridWordEquiv b j (adjRight b j ⟨x.1 % b ^ j, hmod⟩)) + 1 := by
  have hpos : 0 < b ^ j := pow_pos (NeZero.pos b) j
  have hdm := Nat.div_add_mod' x.1 (b ^ j)
  have hsplit : x.1 + 1 = (x.1 % b ^ j + 1) + (x.1 / b ^ j) * b ^ j := by omega
  have hrem_lt : x.1 % b ^ j + 1 < b ^ j := by omega
  have hdiv_eq : (x.1 + 1) / b ^ j = x.1 / b ^ j := by
    rw [hsplit, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  have hmod_eq : (x.1 + 1) % b ^ j = x.1 % b ^ j + 1 := by
    rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  have h0 : gridWordEquiv b (j + 1) (adjLeft b (j + 1) x) 0 =
      gridWordEquiv b (j + 1) (adjRight b (j + 1) x) 0 := by
    ext
    simp [hdiv_eq]
  rw [lcaDepth_succ_of_eq h0]
  congr 2
  funext r
  rw [gridWordEquiv_succ_apply_succ]
  exact congrFun (congrArg (gridWordEquiv b j) (Fin.ext hmod_eq)) r

private lemma adjPair_lcaDepth_eq_zero_iff (b j : ℕ) [NeZero b] (x : Fin (b ^ (j + 1) - 1)) :
    lcaDepth (gridWordEquiv b (j + 1) (adjLeft b (j + 1) x))
        (gridWordEquiv b (j + 1) (adjRight b (j + 1) x)) = 0 ↔
      x.1 % b ^ j = b ^ j - 1 := by
  have hlt : x.1 % b ^ j < b ^ j := Nat.mod_lt _ (pow_pos (NeZero.pos b) j)
  rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt) with heq | hlt'
  · simp [heq, adjPair_lcaDepth_eq_zero_of_mod_eq]
  · simp [Nat.ne_of_lt hlt', adjPair_lcaDepth_succ_of_mod_lt b j x hlt']

/-- Exact count of open-line adjacent pairs with common-ancestor depth `k < j`:
`#{x < b^j - 1 : lcaDepth(x, x + 1) = k} = b^k (b - 1)`. -/
theorem card_adjPair_lcaDepth_eq {b j k : ℕ} [NeZero b] (hb : 2 ≤ b) (hk : k < j) :
    (Finset.univ.filter fun x : Fin (b ^ j - 1) ↦
      lcaDepth (gridWordEquiv b j (adjLeft b j x))
        (gridWordEquiv b j (adjRight b j x)) = k).card =
      b ^ k * (b - 1) := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    have hpos : 0 < b ^ j := pow_pos (NeZero.pos b) j
    cases k with
    | zero =>
      simp only [pow_zero, one_mul]
      simp_rw [adjPair_lcaDepth_eq_zero_iff]
      let e : {x : Fin (b ^ (j + 1) - 1) // x.1 % b ^ j = b ^ j - 1} ≃ Fin (b - 1) :=
        { toFun := fun x ↦ ⟨x.1.1 / b ^ j, by
            have hx2 := x.1.2
            have hrem := x.2
            have hdivmod := Nat.div_add_mod' x.1.1 (b ^ j)
            have hpow : b ^ (j + 1) = b * b ^ j := pow_succ' b j
            by_contra hnot
            have hge : b - 1 ≤ x.1.1 / b ^ j := by omega
            have hmul : (b - 1) * b ^ j ≤ (x.1.1 / b ^ j) * b ^ j := Nat.mul_le_mul_right _ hge
            have hsub : (b - 1) * b ^ j = b * b ^ j - b ^ j := Nat.sub_one_mul b (b ^ j)
            omega⟩
          invFun := fun d ↦
            ⟨⟨d.1 * b ^ j + (b ^ j - 1), by
                have hd : d.1 + 1 ≤ b - 1 := d.2
                have hmul : (d.1 + 1) * b ^ j ≤ (b - 1) * b ^ j := Nat.mul_le_mul_right _ hd
                have hadd : (d.1 + 1) * b ^ j = d.1 * b ^ j + b ^ j := Nat.add_one_mul _ _
                have hsub : (b - 1) * b ^ j = b * b ^ j - b ^ j := Nat.sub_one_mul b (b ^ j)
                have hpow : b ^ (j + 1) = b * b ^ j := pow_succ' b j
                omega⟩,
             by
               dsimp
               rw [Nat.add_comm, Nat.add_mul_mod_self_right,
                 Nat.mod_eq_of_lt (by omega : b ^ j - 1 < b ^ j)]⟩
          left_inv := fun x ↦ by
            ext
            dsimp
            have := Nat.div_add_mod' x.1.1 (b ^ j)
            omega
          right_inv := fun d ↦ by
            ext
            dsimp
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
              Nat.div_eq_of_lt (by omega : b ^ j - 1 < b ^ j), Nat.zero_add] }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
    | succ m =>
      have hm : m < j := Nat.succ_lt_succ_iff.mp hk
      let P (x : Fin (b ^ (j + 1) - 1)) : Prop :=
        lcaDepth (gridWordEquiv b (j + 1) (adjLeft b (j + 1) x))
          (gridWordEquiv b (j + 1) (adjRight b (j + 1) x)) = m + 1
      let Q (y : Fin (b ^ j - 1)) : Prop :=
        lcaDepth (gridWordEquiv b j (adjLeft b j y))
          (gridWordEquiv b j (adjRight b j y)) = m
      let e : {x : Fin (b ^ (j + 1) - 1) // P x} ≃ Fin b × {y : Fin (b ^ j - 1) // Q y} :=
        { toFun := fun x ↦
            have hmod : x.1.1 % b ^ j < b ^ j - 1 := by
              have hlt : x.1.1 % b ^ j < b ^ j := Nat.mod_lt _ hpos
              by_contra hnot
              have heq : x.1.1 % b ^ j = b ^ j - 1 := by omega
              have h0 := adjPair_lcaDepth_eq_zero_of_mod_eq b j x.1 heq
              have hx := x.2
              dsimp [P] at hx
              omega
            (⟨x.1.1 / b ^ j, (Nat.div_lt_iff_lt_mul hpos).mpr
                (by
                  have hx2 := x.1.2
                  have hpow : b ^ (j + 1) = b * b ^ j := pow_succ' b j
                  omega)⟩,
             ⟨⟨x.1.1 % b ^ j, hmod⟩, by
                have hx := x.2
                dsimp [P] at hx
                rw [adjPair_lcaDepth_succ_of_mod_lt b j x.1 hmod] at hx
                exact Nat.succ.inj hx⟩)
          invFun := fun p ↦
            ⟨⟨p.1.1 * b ^ j + p.2.1.1, by
                have hd : p.1.1 + 1 ≤ b := p.1.2
                have hmul : (p.1.1 + 1) * b ^ j ≤ b * b ^ j := Nat.mul_le_mul_right _ hd
                have hadd : (p.1.1 + 1) * b ^ j = p.1.1 * b ^ j + b ^ j := Nat.add_one_mul _ _
                have hy : p.2.1.1 < b ^ j - 1 := p.2.1.2
                have hpow : b ^ (j + 1) = b * b ^ j := pow_succ' b j
                omega⟩,
             by
               have hy : p.2.1.1 < b ^ j - 1 := p.2.1.2
               have hmod : (p.1.1 * b ^ j + p.2.1.1) % b ^ j = p.2.1.1 := by
                 rw [Nat.add_comm, Nat.add_mul_mod_self_right,
                   Nat.mod_eq_of_lt (by omega : p.2.1.1 < b ^ j)]
               have hmod' : (p.1.1 * b ^ j + p.2.1.1) % b ^ j < b ^ j - 1 := by omega
               dsimp [P]
               rw [adjPair_lcaDepth_succ_of_mod_lt b j _ hmod']
               have hy_eq :
                   (⟨(p.1.1 * b ^ j + p.2.1.1) % b ^ j, hmod'⟩ : Fin (b ^ j - 1)) = p.2.1 :=
                 Fin.ext hmod
               rw [hy_eq, p.2.2]⟩
          left_inv := fun x ↦ by
            ext
            dsimp
            exact Nat.div_add_mod' x.1.1 (b ^ j)
          right_inv := fun p ↦ by
            have hy : p.2.1.1 < b ^ j := by have := p.2.1.2; omega
            ext
            · dsimp
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hy, Nat.zero_add]
            · dsimp
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_subtype, ih hm, pow_succ', mul_assoc]

/-- Normalized open-line adjacent-pair LCA depth frequency equals `ancestralWeight b j k`. -/
theorem card_adjPair_lcaDepth_div {b j k : ℕ} [NeZero b] (hb : 2 ≤ b) (hk : k < j) :
    ((Finset.univ.filter fun x : Fin (b ^ j - 1) ↦
        lcaDepth (gridWordEquiv b j (adjLeft b j x))
          (gridWordEquiv b j (adjRight b j x)) = k).card : ℝ) /
      ((b ^ j - 1 : ℕ) : ℝ) = ancestralWeight b j k := by
  have hb1 : 1 ≤ b := by omega
  have hpow1 : 1 ≤ b ^ j := Nat.one_le_pow j b hb1
  rw [card_adjPair_lcaDepth_eq hb hk, ancestralWeight_def, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hb1, Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one]

/-- On the 2D grid, horizontal adjacent pairs `((x, y), (x + 1, y))` have the exact same quadtree
LCA depth as the 1D adjacent pair `(x, x + 1)`. -/
theorem lcaDepth_grid2D_horiz_eq (b j : ℕ) [NeZero b] (x : Fin (b ^ j - 1)) (y : Fin (b ^ j)) :
    lcaDepth (grid2DWordEquiv b j (adjLeft b j x, y))
        (grid2DWordEquiv b j (adjRight b j x, y)) =
      lcaDepth (gridWordEquiv b j (adjLeft b j x)) (gridWordEquiv b j (adjRight b j x)) := by
  apply le_antisymm
  · rw [le_lcaDepth_iff _ _ (lcaDepth_le _ _)]
    intro r hr
    exact congrArg Prod.fst
      (eq_of_lt_lcaDepth (u := grid2DWordEquiv b j (adjLeft b j x, y))
        (v := grid2DWordEquiv b j (adjRight b j x, y)) hr)
  · rw [le_lcaDepth_iff _ _ (lcaDepth_le _ _)]
    intro r hr
    simp [eq_of_lt_lcaDepth hr]

/-- On the 2D grid, vertical adjacent pairs `((x, y), (x, y + 1))` have the exact same quadtree
LCA depth as the 1D adjacent pair `(y, y + 1)`. -/
theorem lcaDepth_grid2D_vert_eq (b j : ℕ) [NeZero b] (x : Fin (b ^ j)) (y : Fin (b ^ j - 1)) :
    lcaDepth (grid2DWordEquiv b j (x, adjLeft b j y))
        (grid2DWordEquiv b j (x, adjRight b j y)) =
      lcaDepth (gridWordEquiv b j (adjLeft b j y)) (gridWordEquiv b j (adjRight b j y)) := by
  apply le_antisymm
  · rw [le_lcaDepth_iff _ _ (lcaDepth_le _ _)]
    intro r hr
    exact congrArg Prod.snd
      (eq_of_lt_lcaDepth (u := grid2DWordEquiv b j (x, adjLeft b j y))
        (v := grid2DWordEquiv b j (x, adjRight b j y)) hr)
  · rw [le_lcaDepth_iff _ _ (lcaDepth_le _ _)]
    intro r hr
    simp [eq_of_lt_lcaDepth hr]

/-- Exact count of 2D horizontal edges `(x, y)` with quadtree LCA depth `k < j`. -/
theorem card_grid2D_horiz_lcaDepth_eq {b j k : ℕ} [NeZero b] (hb : 2 ≤ b) (hk : k < j) :
    (Finset.univ.filter fun e : Fin (b ^ j - 1) × Fin (b ^ j) ↦
      lcaDepth (grid2DWordEquiv b j (adjLeft b j e.1, e.2))
        (grid2DWordEquiv b j (adjRight b j e.1, e.2)) = k).card =
      b ^ k * (b - 1) * b ^ j := by
  have hfilt :
      (Finset.univ.filter fun e : Fin (b ^ j - 1) × Fin (b ^ j) ↦
        lcaDepth (grid2DWordEquiv b j (adjLeft b j e.1, e.2))
          (grid2DWordEquiv b j (adjRight b j e.1, e.2)) = k) =
      (Finset.univ.filter fun x : Fin (b ^ j - 1) ↦
        lcaDepth (gridWordEquiv b j (adjLeft b j x))
          (gridWordEquiv b j (adjRight b j x)) = k) ×ˢ Finset.univ := by
    ext ⟨x, y⟩
    simp [lcaDepth_grid2D_horiz_eq]
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_adjPair_lcaDepth_eq hb hk]

/-- Exact count of 2D vertical edges `(x, y)` with quadtree LCA depth `k < j`. -/
theorem card_grid2D_vert_lcaDepth_eq {b j k : ℕ} [NeZero b] (hb : 2 ≤ b) (hk : k < j) :
    (Finset.univ.filter fun e : Fin (b ^ j) × Fin (b ^ j - 1) ↦
      lcaDepth (grid2DWordEquiv b j (e.1, adjLeft b j e.2))
        (grid2DWordEquiv b j (e.1, adjRight b j e.2)) = k).card =
      b ^ j * (b ^ k * (b - 1)) := by
  have hfilt :
      (Finset.univ.filter fun e : Fin (b ^ j) × Fin (b ^ j - 1) ↦
        lcaDepth (grid2DWordEquiv b j (e.1, adjLeft b j e.2))
          (grid2DWordEquiv b j (e.1, adjRight b j e.2)) = k) =
      Finset.univ ×ˢ (Finset.univ.filter fun y : Fin (b ^ j - 1) ↦
        lcaDepth (gridWordEquiv b j (adjLeft b j y))
          (gridWordEquiv b j (adjRight b j y)) = k) := by
    ext ⟨x, y⟩
    simp [lcaDepth_grid2D_vert_eq]
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_adjPair_lcaDepth_eq hb hk]

end AdjacentPairLCA

section PlaquetteAlignment

/-- Bijection between even open-line corner indices `{x < 2^(m+1) - 1 : x % 2 = 0}` and coarse
cells `Fin (2 ^ m)` via `x ↦ x / 2` (`x' ↦ 2 * x'`). -/
def evenCornerEquiv (m : ℕ) : {x : Fin (2 ^ (m + 1) - 1) // x.1 % 2 = 0} ≃ Fin (2 ^ m) where
  toFun x := ⟨x.1.1 / 2, by
    have hx := x.1.2
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    omega⟩
  invFun x' :=
    ⟨⟨2 * x'.1, by
        have hx' := x'.2
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
        omega⟩,
     Nat.mul_mod_right 2 x'.1⟩
  left_inv x := by
    ext
    dsimp
    have hmod := x.2
    omega
  right_inv x' := by
    ext
    dsimp
    omega

/-- Bijection between odd open-line corner indices `{x < 2^(m+1) - 1 : x % 2 = 1}` and coarse
adjacent pairs `Fin (2 ^ m - 1)` via `x ↦ x / 2` (`x' ↦ 2 * x' + 1`). -/
def oddCornerEquiv (m : ℕ) : {x : Fin (2 ^ (m + 1) - 1) // x.1 % 2 = 1} ≃ Fin (2 ^ m - 1) where
  toFun x := ⟨x.1.1 / 2, by
    have hx := x.1.2
    have hmod := x.2
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    omega⟩
  invFun x' :=
    ⟨⟨2 * x'.1 + 1, by
        have hx' : x'.1 + 1 ≤ 2 ^ m - 1 := x'.2
        have hpos : 0 < 2 ^ m := pow_pos (by norm_num) m
        have hmul : 2 * (x'.1 + 1) ≤ 2 * (2 ^ m - 1) := Nat.mul_le_mul_left 2 hx'
        have hsub : 2 * (2 ^ m - 1) = 2 * 2 ^ m - 2 * 1 := Nat.mul_sub 2 (2 ^ m) 1
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
        omega⟩,
     by dsimp; omega⟩
  left_inv x := by
    ext
    dsimp
    have hmod := x.2
    omega
  right_inv x' := by
    ext
    dsimp
    rw [Nat.mul_add_div (by norm_num : 0 < 2)]
    norm_num

theorem card_evenCorner_eq {j : ℕ} (hj : 1 ≤ j) :
    (Finset.univ.filter fun x : Fin (2 ^ j - 1) ↦ x.1 % 2 = 0).card = 2 ^ (j - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [← Fintype.card_subtype, Fintype.card_congr (evenCornerEquiv m), Fintype.card_fin]
  simp

theorem card_oddCorner_eq {j : ℕ} (hj : 1 ≤ j) :
    (Finset.univ.filter fun x : Fin (2 ^ j - 1) ↦ x.1 % 2 = 1).card = 2 ^ (j - 1) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [← Fintype.card_subtype, Fintype.card_congr (oddCornerEquiv m), Fintype.card_fin]
  simp

theorem card_evenCorner_div {j : ℕ} (hj : 1 ≤ j) :
    ((Finset.univ.filter fun x : Fin (2 ^ j - 1) ↦ x.1 % 2 = 0).card : ℝ) /
      ((2 ^ j - 1 : ℕ) : ℝ) = evenCornerProb j := by
  have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
  rw [card_evenCorner_eq hj, evenCornerProb_def, Nat.cast_pow, Nat.cast_sub hpow1, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]

theorem card_oddCorner_div {j : ℕ} (hj : 1 ≤ j) :
    ((Finset.univ.filter fun x : Fin (2 ^ j - 1) ↦ x.1 % 2 = 1).card : ℝ) /
      ((2 ^ j - 1 : ℕ) : ℝ) = oddCornerProb j := by
  have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
  have hpow2 : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow (j - 1) 2 (by norm_num)
  rw [card_oddCorner_eq hj, oddCornerProb_def, Nat.cast_sub hpow2, Nat.cast_sub hpow1,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- One of the four corners `(c.1 + δ.1, c.2 + δ.2)` (`δ : Fin 2 × Fin 2`) of the `2 × 2`
plaquette anchored at lower-left corner `c : Fin (b ^ j - 1) × Fin (b ^ j - 1)`. -/
def plaquetteCell (b j : ℕ) (c : Fin (b ^ j - 1) × Fin (b ^ j - 1)) (δ : Fin 2 × Fin 2) :
    Fin (b ^ j) × Fin (b ^ j) :=
  (⟨c.1.1 + δ.1.1, by omega⟩, ⟨c.2.1 + δ.2.1, by omega⟩)

@[simp]
lemma plaquetteCell_zero_zero (b j : ℕ) (c : Fin (b ^ j - 1) × Fin (b ^ j - 1)) :
    plaquetteCell b j c (0, 0) = (adjLeft b j c.1, adjLeft b j c.2) := rfl

@[simp]
lemma plaquetteCell_one_zero (b j : ℕ) (c : Fin (b ^ j - 1) × Fin (b ^ j - 1)) :
    plaquetteCell b j c (1, 0) = (adjRight b j c.1, adjLeft b j c.2) := rfl

@[simp]
lemma plaquetteCell_zero_one (b j : ℕ) (c : Fin (b ^ j - 1) × Fin (b ^ j - 1)) :
    plaquetteCell b j c (0, 1) = (adjLeft b j c.1, adjRight b j c.2) := rfl

@[simp]
lemma plaquetteCell_one_one (b j : ℕ) (c : Fin (b ^ j - 1) × Fin (b ^ j - 1)) :
    plaquetteCell b j c (1, 1) = (adjRight b j c.1, adjRight b j c.2) := rfl

/-- When `x` is even (`x' = evenCornerEquiv m ⟨x, hx⟩`), the two cells `x` and `x + 1` share
coarse parent `x'` and carry bottom sibling digits `0` and `1`. -/
theorem evenCorner_word (m : ℕ) (x : Fin (2 ^ (m + 1) - 1)) (hx : x.1 % 2 = 0) (δ : Fin 2) :
    gridWordEquiv 2 (m + 1) ⟨x.1 + δ.1, by omega⟩ =
      Fin.snoc (gridWordEquiv 2 m (evenCornerEquiv m ⟨x, hx⟩)) δ := by
  have hδ : δ.1 < 2 := δ.2
  have hdiv : (x.1 + δ.1) / 2 = x.1 / 2 := by omega
  have hmod : (x.1 + δ.1) % 2 = δ.1 := by omega
  rw [gridWordEquiv_succ_eq_snoc]
  congr 1
  · congr 1
    ext
    exact hdiv
  · ext
    exact hmod

/-- When `x` is odd (`x' = oddCornerEquiv m ⟨x, hx⟩`), `x` has coarse parent `adjLeft 2 m x'` with
bottom sibling `1`, whereas `x + 1` has coarse parent `adjRight 2 m x'` with bottom sibling `0`. -/
theorem oddCorner_word_zero (m : ℕ) (x : Fin (2 ^ (m + 1) - 1)) (hx : x.1 % 2 = 1) :
    gridWordEquiv 2 (m + 1) (adjLeft 2 (m + 1) x) =
      Fin.snoc (gridWordEquiv 2 m (adjLeft 2 m (oddCornerEquiv m ⟨x, hx⟩))) 1 := by
  rw [gridWordEquiv_succ_eq_snoc]
  congr 1
  ext
  simp [hx]

theorem oddCorner_word_one (m : ℕ) (x : Fin (2 ^ (m + 1) - 1)) (hx : x.1 % 2 = 1) :
    gridWordEquiv 2 (m + 1) (adjRight 2 (m + 1) x) =
      Fin.snoc (gridWordEquiv 2 m (adjRight 2 m (oddCornerEquiv m ⟨x, hx⟩))) 0 := by
  rw [gridWordEquiv_succ_eq_snoc]
  congr 1
  · congr 1
    ext
    dsimp [adjRight, oddCornerEquiv]
    omega
  · ext
    dsimp [adjRight]
    omega

/-- **Even-even alignment class**: all four plaquette corners share a single level-`m` parent
`(x', y')` and occupy the four distinct sibling branches `δ : Fin 2 × Fin 2`. -/
theorem plaquette_evenEven_word (m : ℕ) (c : Fin (2 ^ (m + 1) - 1) × Fin (2 ^ (m + 1) - 1))
    (hc1 : c.1.1 % 2 = 0) (hc2 : c.2.1 % 2 = 0) (δ : Fin 2 × Fin 2) :
    grid2DWordEquiv 2 (m + 1) (plaquetteCell 2 (m + 1) c δ) =
      Fin.snoc
        (grid2DWordEquiv 2 m (evenCornerEquiv m ⟨c.1, hc1⟩, evenCornerEquiv m ⟨c.2, hc2⟩))
        δ := by
  funext r
  refine Fin.lastCases ?_ ?_ r
  · rw [Fin.snoc_last, grid2DWordEquiv_apply]
    have h1 := congrFun (evenCorner_word m c.1 hc1 δ.1) (Fin.last m)
    have h2 := congrFun (evenCorner_word m c.2 hc2 δ.2) (Fin.last m)
    rw [Fin.snoc_last] at h1 h2
    exact Prod.ext h1 h2
  · intro s
    rw [Fin.snoc_castSucc, grid2DWordEquiv_apply, grid2DWordEquiv_apply]
    have h1 := congrFun (evenCorner_word m c.1 hc1 δ.1) s.castSucc
    have h2 := congrFun (evenCorner_word m c.2 hc2 δ.2) s.castSucc
    rw [Fin.snoc_castSucc] at h1 h2
    exact Prod.ext h1 h2

/-- **Even-odd alignment class (bottom row)**: `(c.1 + δ₁, c.2)` share level-`m` parent
`(x', adjLeft 2 m y')` with distinct bottom siblings `(δ₁, 1)` for `δ₁ ∈ {0, 1}`. -/
theorem plaquette_evenOdd_word_zero (m : ℕ) (c : Fin (2 ^ (m + 1) - 1) × Fin (2 ^ (m + 1) - 1))
    (hc1 : c.1.1 % 2 = 0) (hc2 : c.2.1 % 2 = 1) (δ₁ : Fin 2) :
    grid2DWordEquiv 2 (m + 1) (plaquetteCell 2 (m + 1) c (δ₁, 0)) =
      Fin.snoc
        (grid2DWordEquiv 2 m
          (evenCornerEquiv m ⟨c.1, hc1⟩, adjLeft 2 m (oddCornerEquiv m ⟨c.2, hc2⟩)))
        (δ₁, 1) := by
  funext r
  refine Fin.lastCases ?_ ?_ r
  · rw [Fin.snoc_last, grid2DWordEquiv_apply]
    have h1 := congrFun (evenCorner_word m c.1 hc1 δ₁) (Fin.last m)
    have h2 := congrFun (oddCorner_word_zero m c.2 hc2) (Fin.last m)
    rw [Fin.snoc_last] at h1 h2
    exact Prod.ext h1 h2
  · intro s
    rw [Fin.snoc_castSucc, grid2DWordEquiv_apply, grid2DWordEquiv_apply]
    have h1 := congrFun (evenCorner_word m c.1 hc1 δ₁) s.castSucc
    have h2 := congrFun (oddCorner_word_zero m c.2 hc2) s.castSucc
    rw [Fin.snoc_castSucc] at h1 h2
    exact Prod.ext h1 h2

/-- **Even-odd alignment class (top row)**: `(c.1 + δ₁, c.2 + 1)` share level-`m` parent
`(x', adjRight 2 m y')` with distinct bottom siblings `(δ₁, 0)` for `δ₁ ∈ {0, 1}`. -/
theorem plaquette_evenOdd_word_one (m : ℕ) (c : Fin (2 ^ (m + 1) - 1) × Fin (2 ^ (m + 1) - 1))
    (hc1 : c.1.1 % 2 = 0) (hc2 : c.2.1 % 2 = 1) (δ₁ : Fin 2) :
    grid2DWordEquiv 2 (m + 1) (plaquetteCell 2 (m + 1) c (δ₁, 1)) =
      Fin.snoc
        (grid2DWordEquiv 2 m
          (evenCornerEquiv m ⟨c.1, hc1⟩, adjRight 2 m (oddCornerEquiv m ⟨c.2, hc2⟩)))
        (δ₁, 0) := by
  funext r
  refine Fin.lastCases ?_ ?_ r
  · rw [Fin.snoc_last, grid2DWordEquiv_apply]
    have h1 := congrFun (evenCorner_word m c.1 hc1 δ₁) (Fin.last m)
    have h2 := congrFun (oddCorner_word_one m c.2 hc2) (Fin.last m)
    rw [Fin.snoc_last] at h1 h2
    exact Prod.ext h1 h2
  · intro s
    rw [Fin.snoc_castSucc, grid2DWordEquiv_apply, grid2DWordEquiv_apply]
    have h1 := congrFun (evenCorner_word m c.1 hc1 δ₁) s.castSucc
    have h2 := congrFun (oddCorner_word_one m c.2 hc2) s.castSucc
    rw [Fin.snoc_castSucc] at h1 h2
    exact Prod.ext h1 h2

/-- **Odd-even alignment class (left column)**: `(c.1, c.2 + δ₂)` share level-`m` parent
`(adjLeft 2 m x', y')` with distinct bottom siblings `(1, δ₂)` for `δ₂ ∈ {0, 1}`. -/
theorem plaquette_oddEven_word_zero (m : ℕ) (c : Fin (2 ^ (m + 1) - 1) × Fin (2 ^ (m + 1) - 1))
    (hc1 : c.1.1 % 2 = 1) (hc2 : c.2.1 % 2 = 0) (δ₂ : Fin 2) :
    grid2DWordEquiv 2 (m + 1) (plaquetteCell 2 (m + 1) c (0, δ₂)) =
      Fin.snoc
        (grid2DWordEquiv 2 m
          (adjLeft 2 m (oddCornerEquiv m ⟨c.1, hc1⟩), evenCornerEquiv m ⟨c.2, hc2⟩))
        (1, δ₂) := by
  funext r
  refine Fin.lastCases ?_ ?_ r
  · rw [Fin.snoc_last, grid2DWordEquiv_apply]
    have h1 := congrFun (oddCorner_word_zero m c.1 hc1) (Fin.last m)
    have h2 := congrFun (evenCorner_word m c.2 hc2 δ₂) (Fin.last m)
    rw [Fin.snoc_last] at h1 h2
    exact Prod.ext h1 h2
  · intro s
    rw [Fin.snoc_castSucc, grid2DWordEquiv_apply, grid2DWordEquiv_apply]
    have h1 := congrFun (oddCorner_word_zero m c.1 hc1) s.castSucc
    have h2 := congrFun (evenCorner_word m c.2 hc2 δ₂) s.castSucc
    rw [Fin.snoc_castSucc] at h1 h2
    exact Prod.ext h1 h2

/-- **Odd-even alignment class (right column)**: `(c.1 + 1, c.2 + δ₂)` share level-`m` parent
`(adjRight 2 m x', y')` with distinct bottom siblings `(0, δ₂)` for `δ₂ ∈ {0, 1}`. -/
theorem plaquette_oddEven_word_one (m : ℕ) (c : Fin (2 ^ (m + 1) - 1) × Fin (2 ^ (m + 1) - 1))
    (hc1 : c.1.1 % 2 = 1) (hc2 : c.2.1 % 2 = 0) (δ₂ : Fin 2) :
    grid2DWordEquiv 2 (m + 1) (plaquetteCell 2 (m + 1) c (1, δ₂)) =
      Fin.snoc
        (grid2DWordEquiv 2 m
          (adjRight 2 m (oddCornerEquiv m ⟨c.1, hc1⟩), evenCornerEquiv m ⟨c.2, hc2⟩))
        (0, δ₂) := by
  funext r
  refine Fin.lastCases ?_ ?_ r
  · rw [Fin.snoc_last, grid2DWordEquiv_apply]
    have h1 := congrFun (oddCorner_word_one m c.1 hc1) (Fin.last m)
    have h2 := congrFun (evenCorner_word m c.2 hc2 δ₂) (Fin.last m)
    rw [Fin.snoc_last] at h1 h2
    exact Prod.ext h1 h2
  · intro s
    rw [Fin.snoc_castSucc, grid2DWordEquiv_apply, grid2DWordEquiv_apply]
    have h1 := congrFun (oddCorner_word_one m c.1 hc1) s.castSucc
    have h2 := congrFun (evenCorner_word m c.2 hc2 δ₂) s.castSucc
    rw [Fin.snoc_castSucc] at h1 h2
    exact Prod.ext h1 h2

/-- **Odd-odd alignment class**: the four plaquette corners map to four separate level-`m`
parents forming the coarse `2 × 2` plaquette `plaquetteCell 2 m (x', y') δ`, with bottom sibling
indices `(1 - δ.1, 1 - δ.2)`. -/
theorem plaquette_oddOdd_word (m : ℕ) (c : Fin (2 ^ (m + 1) - 1) × Fin (2 ^ (m + 1) - 1))
    (hc1 : c.1.1 % 2 = 1) (hc2 : c.2.1 % 2 = 1) (δ : Fin 2 × Fin 2) :
    grid2DWordEquiv 2 (m + 1) (plaquetteCell 2 (m + 1) c δ) =
      Fin.snoc
        (grid2DWordEquiv 2 m
          (plaquetteCell 2 m (oddCornerEquiv m ⟨c.1, hc1⟩, oddCornerEquiv m ⟨c.2, hc2⟩) δ))
        (⟨1 - δ.1.1, by omega⟩, ⟨1 - δ.2.1, by omega⟩) := by
  have hstep : ∀ (x : Fin (2 ^ (m + 1) - 1)) (hx : x.1 % 2 = 1) (d : Fin 2),
      gridWordEquiv 2 (m + 1) ⟨x.1 + d.1, by omega⟩ =
        Fin.snoc
          (gridWordEquiv 2 m ⟨(oddCornerEquiv m ⟨x, hx⟩).1 + d.1, by
            have := (oddCornerEquiv m ⟨x, hx⟩).2; omega⟩)
          ⟨1 - d.1, by omega⟩ := by
    intro x hx d
    fin_cases d
    · simpa [adjLeft] using oddCorner_word_zero m x hx
    · simpa [adjRight] using oddCorner_word_one m x hx
  funext r
  refine Fin.lastCases ?_ ?_ r
  · rw [Fin.snoc_last, grid2DWordEquiv_apply]
    have h1 := congrFun (hstep c.1 hc1 δ.1) (Fin.last m)
    have h2 := congrFun (hstep c.2 hc2 δ.2) (Fin.last m)
    rw [Fin.snoc_last] at h1 h2
    exact Prod.ext h1 h2
  · intro s
    rw [Fin.snoc_castSucc, grid2DWordEquiv_apply, grid2DWordEquiv_apply]
    have h1 := congrFun (hstep c.1 hc1 δ.1) s.castSucc
    have h2 := congrFun (hstep c.2 hc2 δ.2) s.castSucc
    rw [Fin.snoc_castSucc] at h1 h2
    exact Prod.ext h1 h2

/-- Even-even `2 × 2` plaquette corners on the level-`j` dyadic grid. -/
def evenEvenPlaquettes (j : ℕ) : Finset (Fin (2 ^ j - 1) × Fin (2 ^ j - 1)) :=
  Finset.univ.filter fun c ↦ c.1.1 % 2 = 0 ∧ c.2.1 % 2 = 0

/-- Even-odd `2 × 2` plaquette corners on the level-`j` dyadic grid. -/
def evenOddPlaquettes (j : ℕ) : Finset (Fin (2 ^ j - 1) × Fin (2 ^ j - 1)) :=
  Finset.univ.filter fun c ↦ c.1.1 % 2 = 0 ∧ c.2.1 % 2 = 1

/-- Odd-even `2 × 2` plaquette corners on the level-`j` dyadic grid. -/
def oddEvenPlaquettes (j : ℕ) : Finset (Fin (2 ^ j - 1) × Fin (2 ^ j - 1)) :=
  Finset.univ.filter fun c ↦ c.1.1 % 2 = 1 ∧ c.2.1 % 2 = 0

/-- Mixed (even-odd or odd-even) `2 × 2` plaquette corners on the level-`j` dyadic grid. -/
def mixedPlaquettes (j : ℕ) : Finset (Fin (2 ^ j - 1) × Fin (2 ^ j - 1)) :=
  evenOddPlaquettes j ∪ oddEvenPlaquettes j

/-- Odd-odd `2 × 2` plaquette corners on the level-`j` dyadic grid. -/
def oddOddPlaquettes (j : ℕ) : Finset (Fin (2 ^ j - 1) × Fin (2 ^ j - 1)) :=
  Finset.univ.filter fun c ↦ c.1.1 % 2 = 1 ∧ c.2.1 % 2 = 1

@[simp]
lemma mem_evenEvenPlaquettes {j : ℕ} {c : Fin (2 ^ j - 1) × Fin (2 ^ j - 1)} :
    c ∈ evenEvenPlaquettes j ↔ c.1.1 % 2 = 0 ∧ c.2.1 % 2 = 0 := by
  simp [evenEvenPlaquettes]

@[simp]
lemma mem_evenOddPlaquettes {j : ℕ} {c : Fin (2 ^ j - 1) × Fin (2 ^ j - 1)} :
    c ∈ evenOddPlaquettes j ↔ c.1.1 % 2 = 0 ∧ c.2.1 % 2 = 1 := by
  simp [evenOddPlaquettes]

@[simp]
lemma mem_oddEvenPlaquettes {j : ℕ} {c : Fin (2 ^ j - 1) × Fin (2 ^ j - 1)} :
    c ∈ oddEvenPlaquettes j ↔ c.1.1 % 2 = 1 ∧ c.2.1 % 2 = 0 := by
  simp [oddEvenPlaquettes]

@[simp]
lemma mem_mixedPlaquettes {j : ℕ} {c : Fin (2 ^ j - 1) × Fin (2 ^ j - 1)} :
    c ∈ mixedPlaquettes j ↔
      (c.1.1 % 2 = 0 ∧ c.2.1 % 2 = 1) ∨ (c.1.1 % 2 = 1 ∧ c.2.1 % 2 = 0) := by
  simp [mixedPlaquettes]

@[simp]
lemma mem_oddOddPlaquettes {j : ℕ} {c : Fin (2 ^ j - 1) × Fin (2 ^ j - 1)} :
    c ∈ oddOddPlaquettes j ↔ c.1.1 % 2 = 1 ∧ c.2.1 % 2 = 1 := by
  simp [oddOddPlaquettes]

lemma disjoint_evenOddPlaquettes_oddEvenPlaquettes (j : ℕ) :
    Disjoint (evenOddPlaquettes j) (oddEvenPlaquettes j) := by
  rw [Finset.disjoint_left]
  intro c h1 h2
  simp only [mem_evenOddPlaquettes, mem_oddEvenPlaquettes] at h1 h2
  omega

/-- Exact decomposition of any sum over `Fin (2 ^ j - 1) × Fin (2 ^ j - 1)` into the even-even,
mixed (even-odd + odd-even), and odd-odd plaquette alignment classes. -/
theorem sum_plaquette_alignment_split {R : Type*} [AddCommMonoid R] (j : ℕ)
    (f : Fin (2 ^ j - 1) × Fin (2 ^ j - 1) → R) :
    (∑ c : Fin (2 ^ j - 1) × Fin (2 ^ j - 1), f c) =
      (∑ c ∈ evenEvenPlaquettes j, f c) +
        ((∑ c ∈ evenOddPlaquettes j, f c) + (∑ c ∈ oddEvenPlaquettes j, f c)) +
        (∑ c ∈ oddOddPlaquettes j, f c) := by
  have huniv :
      (Finset.univ : Finset (Fin (2 ^ j - 1) × Fin (2 ^ j - 1))) =
        evenEvenPlaquettes j ∪ (mixedPlaquettes j ∪ oddOddPlaquettes j) := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, mem_evenEvenPlaquettes, mem_mixedPlaquettes,
      mem_oddOddPlaquettes, true_iff]
    omega
  have hd1 : Disjoint (evenEvenPlaquettes j) (mixedPlaquettes j ∪ oddOddPlaquettes j) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [mem_evenEvenPlaquettes, Finset.mem_union, mem_mixedPlaquettes,
      mem_oddOddPlaquettes] at h1 h2
    omega
  have hd2 : Disjoint (mixedPlaquettes j) (oddOddPlaquettes j) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [mem_mixedPlaquettes, mem_oddOddPlaquettes] at h1 h2
    omega
  calc
    (∑ c : Fin (2 ^ j - 1) × Fin (2 ^ j - 1), f c)
      = ∑ c ∈ evenEvenPlaquettes j ∪ (mixedPlaquettes j ∪ oddOddPlaquettes j), f c := by
        rw [← huniv]
    _ = (∑ c ∈ evenEvenPlaquettes j, f c) +
          ((∑ c ∈ mixedPlaquettes j, f c) + (∑ c ∈ oddOddPlaquettes j, f c)) := by
        rw [Finset.sum_union hd1, Finset.sum_union hd2]
    _ = (∑ c ∈ evenEvenPlaquettes j, f c) +
          ((∑ c ∈ evenOddPlaquettes j, f c) + (∑ c ∈ oddEvenPlaquettes j, f c)) +
          (∑ c ∈ oddOddPlaquettes j, f c) := by
        rw [mixedPlaquettes, Finset.sum_union (disjoint_evenOddPlaquettes_oddEvenPlaquettes j)]
        abel

theorem card_evenEvenPlaquettes {j : ℕ} (hj : 1 ≤ j) :
    (evenEvenPlaquettes j).card = 2 ^ (j - 1) * 2 ^ (j - 1) := by
  have hprod : evenEvenPlaquettes j =
      (Finset.univ.filter fun x : Fin (2 ^ j - 1) ↦ x.1 % 2 = 0) ×ˢ
        (Finset.univ.filter fun y : Fin (2 ^ j - 1) ↦ y.1 % 2 = 0) := by
    ext c
    simp
  rw [hprod, Finset.card_product, card_evenCorner_eq hj]

theorem card_evenOddPlaquettes {j : ℕ} (hj : 1 ≤ j) :
    (evenOddPlaquettes j).card = 2 ^ (j - 1) * (2 ^ (j - 1) - 1) := by
  have hprod : evenOddPlaquettes j =
      (Finset.univ.filter fun x : Fin (2 ^ j - 1) ↦ x.1 % 2 = 0) ×ˢ
        (Finset.univ.filter fun y : Fin (2 ^ j - 1) ↦ y.1 % 2 = 1) := by
    ext c
    simp
  rw [hprod, Finset.card_product, card_evenCorner_eq hj, card_oddCorner_eq hj]

theorem card_oddEvenPlaquettes {j : ℕ} (hj : 1 ≤ j) :
    (oddEvenPlaquettes j).card = (2 ^ (j - 1) - 1) * 2 ^ (j - 1) := by
  have hprod : oddEvenPlaquettes j =
      (Finset.univ.filter fun x : Fin (2 ^ j - 1) ↦ x.1 % 2 = 1) ×ˢ
        (Finset.univ.filter fun y : Fin (2 ^ j - 1) ↦ y.1 % 2 = 0) := by
    ext c
    simp
  rw [hprod, Finset.card_product, card_oddCorner_eq hj, card_evenCorner_eq hj]

theorem card_mixedPlaquettes {j : ℕ} (hj : 1 ≤ j) :
    (mixedPlaquettes j).card = 2 * 2 ^ (j - 1) * (2 ^ (j - 1) - 1) := by
  rw [mixedPlaquettes,
    Finset.card_union_of_disjoint (disjoint_evenOddPlaquettes_oddEvenPlaquettes j),
    card_evenOddPlaquettes hj, card_oddEvenPlaquettes hj]
  ring

theorem card_oddOddPlaquettes {j : ℕ} (hj : 1 ≤ j) :
    (oddOddPlaquettes j).card = (2 ^ (j - 1) - 1) * (2 ^ (j - 1) - 1) := by
  have hprod : oddOddPlaquettes j =
      (Finset.univ.filter fun x : Fin (2 ^ j - 1) ↦ x.1 % 2 = 1) ×ˢ
        (Finset.univ.filter fun y : Fin (2 ^ j - 1) ↦ y.1 % 2 = 1) := by
    ext c
    simp
  rw [hprod, Finset.card_product, card_oddCorner_eq hj]

/-- Normalized finite-grid fraction of even-even `2 × 2` plaquettes equals
`evenCornerProb j ^ 2`. -/
theorem card_evenEvenPlaquettes_div {j : ℕ} (hj : 1 ≤ j) :
    ((evenEvenPlaquettes j).card : ℝ) / (((2 ^ j - 1) * (2 ^ j - 1) : ℕ) : ℝ) =
      evenCornerProb j ^ 2 := by
  have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
  rw [card_evenEvenPlaquettes hj, evenCornerProb_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Normalized finite-grid fraction of mixed `2 × 2` plaquettes equals
`2 * evenCornerProb j * oddCornerProb j`. -/
theorem card_mixedPlaquettes_div {j : ℕ} (hj : 1 ≤ j) :
    ((mixedPlaquettes j).card : ℝ) / (((2 ^ j - 1) * (2 ^ j - 1) : ℕ) : ℝ) =
      2 * evenCornerProb j * oddCornerProb j := by
  have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
  have hpow2 : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow (j - 1) 2 (by norm_num)
  rw [card_mixedPlaquettes hj, evenCornerProb_def, oddCornerProb_def, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_sub hpow2, Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Normalized finite-grid fraction of odd-odd `2 × 2` plaquettes equals `oddCornerProb j ^ 2`. -/
theorem card_oddOddPlaquettes_div {j : ℕ} (hj : 1 ≤ j) :
    ((oddOddPlaquettes j).card : ℝ) / (((2 ^ j - 1) * (2 ^ j - 1) : ℕ) : ℝ) =
      oddCornerProb j ^ 2 := by
  have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
  have hpow2 : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow (j - 1) 2 (by norm_num)
  rw [card_oddOddPlaquettes hj, oddCornerProb_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpow2,
    Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end PlaquetteAlignment

end

end Papers.arxiv_2608_24897

end
