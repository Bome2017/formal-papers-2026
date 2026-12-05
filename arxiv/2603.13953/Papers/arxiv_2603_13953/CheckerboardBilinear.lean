module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Blaž Mojškerc,
   Nik Stopar, "Random discrete copulas", arXiv:2603.13953, https://arxiv.org/abs/2603.13953,
   DOI: https://doi.org/10.1016/j.fss.2026.110101. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13953.DiscreteCopula

/-!
# Piecewise Bilinear Checkerboard Formula, Permutation Copulas, and Birkhoff Convex Hull

This module establishes the explicit cellwise bilinear interpolation formula for the checkerboard
extension `\widehat{C}` of a discrete copula `C`, constructs canonical discrete copulas (`indep`,
`frechetUpper`, `frechetLower`) and permutation discrete copulas `C_π` (`\mathcal{P}_k`) alongside
their checkerboard extensions `\widehat{C}_π` (`\widehat{\mathcal{P}}_k`), and proves the Birkhoff
convex-hull representation `\mathcal{B}_k = \mathrm{co}(\mathcal{P}_k)` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.13953».finCellIndex`, `Papers.«arxiv-2603.13953».finCellFrac`,
  `Papers.«arxiv-2603.13953».DiscreteCopula.checkerboard_eq_bilinear`,
  `Papers.«arxiv-2603.13953».DiscreteCopula.checkerboard_eq_bilinear_of_lt_one`: local cell indices
  and fractional coordinates `(t, s)` and the explicit four-corner bilinear interpolation formula.
* `Papers.«arxiv-2603.13953».DiscreteCopula.indep`,
  `Papers.«arxiv-2603.13953».DiscreteCopula.frechetUpper`,
  `Papers.«arxiv-2603.13953».DiscreteCopula.frechetLower`: canonical discrete copulas and bounded
  concordance order.
* `Papers.«arxiv-2603.13953».discreteCopulaPerm`,
  `Papers.«arxiv-2603.13953».permDiscreteCopulaSet`,
  `Papers.«arxiv-2603.13953».permCheckerboardSet`: permutation discrete copulas `C_π`, finite set
  `\mathcal{P}_k`, and checkerboard extension set `\widehat{\mathcal{P}}_k`.
* `Papers.«arxiv-2603.13953».DiscreteCopula.exists_eq_convex_comb_perm`: Birkhoff convex-hull
  representation `\mathcal{B}_k = \mathrm{co}(\mathcal{P}_k)`.

## Source correspondence

* Section 2 (`Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`): explicit
  piecewise bilinear formula for `\widehat{C}(u, v)` on `[0, 1]²`.
* Section 3 (`Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`):
  permutation discrete copulas `C_π` and `\mathcal{P}_k = \{C_π \mid π ∈ \mathcal{S}_k\}`.
* Section 4 (`Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`): convex hull
  identity `\mathcal{B}_k = \mathrm{co}(\mathcal{P}_k)`.
* Section 5 (`Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`):
  bilinear extensions `\widehat{C}_π` and `\widehat{\mathcal{P}}_k`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_13953

open Finset Function Matrix ProbabilityTheory Set

/-! ### 1. Clamped Cell Coordinates and Piecewise Bilinear Extension Formula -/

section BilinearExtension

/-- For `(u : ℝ) < 1`, the integer floor `⌊(k : ℝ) * u⌋₊` is strictly less than `k`. -/
theorem floor_mul_lt_of_lt_one (k : ℕ) [NeZero k] {u : unitInterval} (hu : (u : ℝ) < 1) :
    ⌊(k : ℝ) * u⌋₊ < k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hku_nonneg : 0 ≤ (k : ℝ) * u := mul_nonneg hk_pos.le (unitInterval.nonneg u)
  have hku_lt : (k : ℝ) * u < k := by simpa using mul_lt_mul_of_pos_left hu hk_pos
  exact (Nat.floor_lt hku_nonneg).mpr hku_lt

/-- The clamped `k`-cell index `min ⌊k u⌋₊ (k - 1) : Fin k` for `u : unitInterval`, agreeing
with `⌊k u⌋₊` when `u < 1` and equal to `k - 1` when `u = 1`. -/
def finCellIndex (k : ℕ) [NeZero k] (u : unitInterval) : Fin k :=
  ⟨min ⌊(k : ℝ) * u⌋₊ (k - 1),
    (min_le_right _ _).trans_lt (Nat.sub_lt (NeZero.pos k) zero_lt_one)⟩

/-- The local cell coordinate `k u - finCellIndex k u ∈ [0, 1]` for `u : unitInterval`, agreeing
with `k u - ⌊k u⌋₊ ∈ [0, 1)` for `u < 1` and equal to `1` at `u = 1`. -/
def finCellFrac (k : ℕ) [NeZero k] (u : unitInterval) : ℝ :=
  (k : ℝ) * u - finCellIndex k u

/-- Definitional unfolding of `finCellFrac`. -/
theorem finCellFrac_def (k : ℕ) [NeZero k] (u : unitInterval) :
    finCellFrac k u = (k : ℝ) * u - finCellIndex k u := (rfl)

/-- For `(u : ℝ) < 1`, `finCellIndex k u` equals `⌊(k : ℝ) * u⌋₊`. -/
theorem finCellIndex_of_lt_one (k : ℕ) [NeZero k] {u : unitInterval} (hu : (u : ℝ) < 1) :
    finCellIndex k u = ⟨⌊(k : ℝ) * u⌋₊, floor_mul_lt_of_lt_one k hu⟩ := by
  ext
  have hle : ⌊(k : ℝ) * u⌋₊ ≤ k - 1 := Nat.le_sub_one_of_lt (floor_mul_lt_of_lt_one k hu)
  simp [finCellIndex, min_eq_left hle]

/-- At `u = 1`, `finCellIndex k 1` equals `k - 1`. -/
@[simp] theorem finCellIndex_one (k : ℕ) [NeZero k] :
    finCellIndex k 1 = ⟨k - 1, Nat.sub_lt (NeZero.pos k) zero_lt_one⟩ := by
  ext
  simp [finCellIndex]

/-- For `(u : ℝ) < 1`, `finCellFrac k u` equals `(k : ℝ) * u - ⌊(k : ℝ) * u⌋₊`. -/
theorem finCellFrac_of_lt_one (k : ℕ) [NeZero k] {u : unitInterval} (hu : (u : ℝ) < 1) :
    finCellFrac k u = (k : ℝ) * u - ⌊(k : ℝ) * u⌋₊ := by
  rw [finCellFrac_def, finCellIndex_of_lt_one k hu]

/-- At `u = 1`, `finCellFrac k 1` equals `1`. -/
@[simp] theorem finCellFrac_one (k : ℕ) [NeZero k] : finCellFrac k 1 = 1 := by
  have hk : 1 ≤ k := NeZero.pos k
  rw [finCellFrac_def, finCellIndex_one]
  simp only [Icc.coe_one, mul_one, Nat.cast_sub hk, Nat.cast_one]
  ring

/-- Nonnegativity of `finCellFrac k u` for every `u : unitInterval`. -/
theorem finCellFrac_nonneg (k : ℕ) [NeZero k] (u : unitInterval) : 0 ≤ finCellFrac k u := by
  rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
  · have hu : u = 1 := Subtype.ext hu1
    subst hu; simp
  · rw [finCellFrac_of_lt_one k hu1, sub_nonneg]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (unitInterval.nonneg u))

/-- Strict upper bound `finCellFrac k u < 1` whenever `(u : ℝ) < 1`. -/
theorem finCellFrac_lt_one_of_lt_one (k : ℕ) [NeZero k] {u : unitInterval} (hu : (u : ℝ) < 1) :
    finCellFrac k u < 1 := by
  rw [finCellFrac_of_lt_one k hu, sub_lt_iff_lt_add']
  exact Nat.lt_floor_add_one ((k : ℝ) * u)

/-- Upper bound `finCellFrac k u ≤ 1` for every `u : unitInterval`. -/
theorem finCellFrac_le_one (k : ℕ) [NeZero k] (u : unitInterval) : finCellFrac k u ≤ 1 := by
  rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
  · have hu : u = 1 := Subtype.ext hu1
    subst hu; simp
  · exact (finCellFrac_lt_one_of_lt_one k hu1).le

/-- Exact decomposition `(u : ℝ) = (finCellIndex k u : ℝ) / k + finCellFrac k u / k`. -/
theorem coe_eq_finCellIndex_add_finCellFrac (k : ℕ) [NeZero k] (u : unitInterval) :
    (u : ℝ) = ((finCellIndex k u : ℕ) : ℝ) / k + finCellFrac k u / k := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [finCellFrac_def]
  field_simp [hk]
  ring

/-- Floor fractional coordinate `t = k u - ⌊k u⌋₊`, lying in `[0, 1)` for every `u : unitInterval`
(including `u = 1`, where `⌊k · 1⌋₊ = k` and `t = 0`). -/
def floorCellFrac (k : ℕ) (u : unitInterval) : ℝ :=
  (k : ℝ) * u - ⌊(k : ℝ) * u⌋₊

/-- Definitional unfolding of `floorCellFrac`. -/
theorem floorCellFrac_def (k : ℕ) (u : unitInterval) :
    floorCellFrac k u = (k : ℝ) * u - ⌊(k : ℝ) * u⌋₊ := (rfl)

/-- For every `u : unitInterval`, `floorCellFrac k u ∈ Set.Ico 0 1`. -/
theorem floorCellFrac_mem_Ico (k : ℕ) (u : unitInterval) :
    floorCellFrac k u ∈ Set.Ico 0 1 := by
  have h0 : 0 ≤ (k : ℝ) * u := mul_nonneg (Nat.cast_nonneg k) (unitInterval.nonneg u)
  rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
  · have hu : u = 1 := Subtype.ext hu1
    subst hu
    simp [floorCellFrac_def]
  · refine ⟨sub_nonneg.mpr (Nat.floor_le h0), ?_⟩
    rw [floorCellFrac_def, sub_lt_iff_lt_add']
    exact Nat.lt_floor_add_one ((k : ℝ) * u)

/-- Exact decomposition `(u : ℝ) = ⌊k u⌋₊ / k + floorCellFrac k u / k`. -/
theorem coe_eq_floor_add_floorCellFrac (k : ℕ) [NeZero k] (u : unitInterval) :
    (u : ℝ) = (⌊(k : ℝ) * u⌋₊ : ℝ) / k + floorCellFrac k u / k := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [floorCellFrac_def]
  field_simp [hk]
  ring

/-- At any grid point `u ∈ discreteGrid k`, `floorCellFrac k u = 0`. -/
@[simp] theorem floorCellFrac_of_mem_discreteGrid {k : ℕ} [NeZero k] {u : unitInterval}
    (hu : u ∈ discreteGrid k) : floorCellFrac k u = 0 := by
  rcases (mem_discreteGrid_iff k).mp hu with ⟨i, rfl⟩
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  simp [floorCellFrac_def, coe_copulaGridPoint, mul_div_cancel₀ _ hk]

/-- Variance factor identity `finCellFrac k u * (1 - finCellFrac k u)` in terms of
`floorCellFrac k u = k u - ⌊k u⌋₊`, holding unconditionally for all `u : unitInterval`. -/
theorem finCellFrac_mul_one_sub_eq (k : ℕ) [NeZero k] (u : unitInterval) :
    finCellFrac k u * (1 - finCellFrac k u) =
      floorCellFrac k u * (1 - floorCellFrac k u) := by
  rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
  · have hu : u = 1 := Subtype.ext hu1
    subst hu; simp [finCellFrac_one, floorCellFrac_def]
  · rw [finCellFrac_of_lt_one k hu1, floorCellFrac_def]

private lemma coe_cellCoverage_eq_bilinear (k : ℕ) [NeZero k] (u : unitInterval) (a : Fin k) :
    (cellCoverage k a u : ℝ) =
      (1 - finCellFrac k u) *
          (cellCoverage k a (copulaGridPoint k (finCellIndex k u).castSucc) : ℝ) +
        finCellFrac k u *
          (cellCoverage k a (copulaGridPoint k (finCellIndex k u).succ) : ℝ) := by
  set i : Fin k := finCellIndex k u
  set t : ℝ := finCellFrac k u
  have hcell : (cellCoverage k a u : ℝ) = if a < i then 1 else if a = i then t else 0 := by
    rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
    · have hu : u = 1 := Subtype.ext hu1
      subst hu
      have hi : i = ⟨k - 1, Nat.sub_lt (NeZero.pos k) zero_lt_one⟩ := finCellIndex_one k
      have ht : t = 1 := finCellFrac_one k
      have ha_le : (a : ℕ) ≤ k - 1 := Nat.le_sub_one_of_lt a.isLt
      have ha_lt_or_eq : a < i ∨ a = i := by
        rcases lt_or_eq_of_le ha_le with hlt | heq
        · left; exact Fin.lt_def.mpr (by simpa [hi] using hlt)
        · right; exact Fin.ext (by simpa [hi] using heq)
      rcases ha_lt_or_eq with hlt | heq
      · simp [hlt]
      · simp [heq, ht]
    · have hi : (i : ℕ) = ⌊(k : ℝ) * u⌋₊ := by
        simp [i, finCellIndex_of_lt_one k hu1]
      have ht : t = (k : ℝ) * u - ⌊(k : ℝ) * u⌋₊ := finCellFrac_of_lt_one k hu1
      have hku_nonneg : 0 ≤ (k : ℝ) * u := mul_nonneg (Nat.cast_nonneg k) (unitInterval.nonneg u)
      have hfl_le : (⌊(k : ℝ) * u⌋₊ : ℝ) ≤ (k : ℝ) * u := Nat.floor_le hku_nonneg
      have hku_lt : (k : ℝ) * u < (⌊(k : ℝ) * u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [coe_cellCoverage]
      rcases lt_trichotomy a i with hlt | heq | hgt
      · have hlt' : (a : ℝ) + 1 ≤ (⌊(k : ℝ) * u⌋₊ : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (hi ▸ Fin.lt_def.mp hlt)
        simp only [hlt, ↓reduceIte]
        rw [Set.projIcc_of_right_le zero_le_one (by linarith)]
      · subst heq
        have heq' : (i : ℝ) = (⌊(k : ℝ) * u⌋₊ : ℝ) := by exact_mod_cast hi
        simp only [lt_self_iff_false, ↓reduceIte, ht]
        rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
        exact congrArg (fun x ↦ (k : ℝ) * u - x) heq'
      · have hgt' : (⌊(k : ℝ) * u⌋₊ : ℝ) + 1 ≤ (a : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (hi ▸ Fin.lt_def.mp hgt)
        simp only [not_lt_of_gt hgt, hgt.ne', ↓reduceIte]
        rw [Set.projIcc_of_le_left zero_le_one (by linarith)]
  have hcast :
      (cellCoverage k a (copulaGridPoint k i.castSucc) : ℝ) = if a < i then 1 else 0 := by
    rw [cellCoverage_copulaGridPoint]
    simp only [Fin.val_castSucc, Fin.val_fin_lt]
    split_ifs <;> simp
  have hsucc : (cellCoverage k a (copulaGridPoint k i.succ) : ℝ) = if a ≤ i then 1 else 0 := by
    rw [cellCoverage_copulaGridPoint]
    simp only [Fin.val_succ, Nat.lt_succ_iff, Fin.val_fin_le]
    split_ifs <;> simp
  rw [hcell, hcast, hsucc]
  rcases lt_trichotomy a i with hlt | rfl | hgt
  · simp [hlt, hlt.le]
  · simp
  · have hnotlt : ¬ a < i := not_lt_of_gt hgt
    have hnotle : ¬ a ≤ i := not_le_of_gt hgt
    simp [hnotlt, hgt.ne', hnotle]

namespace DiscreteCopula

/-- **Piecewise bilinear extension formula**: for every discrete copula `C : DiscreteCopula k` and
all `(u, v) : unitInterval × unitInterval`, `C.checkerboard u v` is the bilinear interpolant of
`C` across the four corners of cell `(finCellIndex k u, finCellIndex k v)` with weights
`(finCellFrac k u, finCellFrac k v)`. -/
theorem checkerboard_eq_bilinear {k : ℕ} [NeZero k] (C : DiscreteCopula k) (u v : unitInterval) :
    let i := finCellIndex k u
    let j := finCellIndex k v
    let t := finCellFrac k u
    let s := finCellFrac k v
    C.checkerboard u v =
      (1 - t) * (1 - s) * C i.castSucc j.castSucc +
        t * (1 - s) * C i.succ j.castSucc +
        (1 - t) * s * C i.castSucc j.succ +
        t * s * C i.succ j.succ := by
  intro i j t s
  have hx (a : Fin k) : (cellCoverage k a u : ℝ) =
      (1 - t) * (cellCoverage k a (copulaGridPoint k i.castSucc) : ℝ) +
        t * (cellCoverage k a (copulaGridPoint k i.succ) : ℝ) :=
    coe_cellCoverage_eq_bilinear k u a
  have hy (b : Fin k) : (cellCoverage k b v : ℝ) =
      (1 - s) * (cellCoverage k b (copulaGridPoint k j.castSucc) : ℝ) +
        s * (cellCoverage k b (copulaGridPoint k j.succ) : ℝ) :=
    coe_cellCoverage_eq_bilinear k v b
  rw [checkerboard_def, Copula.checkerboardOfMatrix_apply, checkerboardFun_def]
  simp_rw [hx, hy]
  have hterm (a b : Fin k) :
      C.weightMatrix a b *
          ((1 - t) * (cellCoverage k a (copulaGridPoint k i.castSucc) : ℝ) +
            t * (cellCoverage k a (copulaGridPoint k i.succ) : ℝ)) *
          ((1 - s) * (cellCoverage k b (copulaGridPoint k j.castSucc) : ℝ) +
            s * (cellCoverage k b (copulaGridPoint k j.succ) : ℝ)) =
        (1 - t) * (1 - s) *
            (C.weightMatrix a b * (cellCoverage k a (copulaGridPoint k i.castSucc) : ℝ) *
              (cellCoverage k b (copulaGridPoint k j.castSucc) : ℝ)) +
          t * (1 - s) *
            (C.weightMatrix a b * (cellCoverage k a (copulaGridPoint k i.succ) : ℝ) *
              (cellCoverage k b (copulaGridPoint k j.castSucc) : ℝ)) +
          (1 - t) * s *
            (C.weightMatrix a b * (cellCoverage k a (copulaGridPoint k i.castSucc) : ℝ) *
              (cellCoverage k b (copulaGridPoint k j.succ) : ℝ)) +
          t * s *
            (C.weightMatrix a b * (cellCoverage k a (copulaGridPoint k i.succ) : ℝ) *
              (cellCoverage k b (copulaGridPoint k j.succ) : ℝ)) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← checkerboardFun_def,
    ← Copula.checkerboardOfMatrix_apply C.weightMatrix C.isCheckerboardWeightMatrix_weightMatrix,
    ← checkerboard_def, checkerboard_copulaGridPoint]

/-- **Piecewise bilinear extension formula** on `[0, 1)²` using explicit floor coordinates
`i = ⌊k u⌋₊`, `j = ⌊k v⌋₊` and fractional coordinates `t = k u - i`, `s = k v - j`. -/
theorem checkerboard_eq_bilinear_of_lt_one {k : ℕ} [NeZero k] (C : DiscreteCopula k)
    {u v : unitInterval} (hu : (u : ℝ) < 1) (hv : (v : ℝ) < 1) :
    let i : Fin k := ⟨⌊(k : ℝ) * u⌋₊, floor_mul_lt_of_lt_one k hu⟩
    let j : Fin k := ⟨⌊(k : ℝ) * v⌋₊, floor_mul_lt_of_lt_one k hv⟩
    let t : ℝ := (k : ℝ) * u - ⌊(k : ℝ) * u⌋₊
    let s : ℝ := (k : ℝ) * v - ⌊(k : ℝ) * v⌋₊
    C.checkerboard u v =
      (1 - t) * (1 - s) * C i.castSucc j.castSucc +
        t * (1 - s) * C i.succ j.castSucc +
        (1 - t) * s * C i.castSucc j.succ +
        t * s * C i.succ j.succ := by
  simpa only [finCellIndex_of_lt_one k hu, finCellIndex_of_lt_one k hv,
    finCellFrac_of_lt_one k hu, finCellFrac_of_lt_one k hv] using C.checkerboard_eq_bilinear u v

end DiscreteCopula

end BilinearExtension

/-! ### 2. Canonical Discrete Copulas, Permutation Copulas, and Birkhoff Convex Hull -/

section CanonicalAndPermutation

namespace DiscreteCopula

section Canonical

/-- The discrete **independence (product) copula** `\Pi_k(p / k, q / k) = (p / k)(q / k)`. -/
def indep (k : ℕ) [NeZero k] : DiscreteCopula k :=
  ofCopula k Copula.indep

/-- Definitional unfolding of `DiscreteCopula.indep`. -/
theorem indep_def (k : ℕ) [NeZero k] : indep k = ofCopula k Copula.indep := (rfl)

/-- Pointwise evaluation of `DiscreteCopula.indep`. -/
@[simp, grind =] theorem indep_apply (k : ℕ) [NeZero k] (p q : Fin (k + 1)) :
    indep k p q = (copulaGridPoint k p : ℝ) * (copulaGridPoint k q : ℝ) := by
  rw [indep_def, ofCopula_apply, Copula.indep_apply]

/-- The checkerboard extension of `DiscreteCopula.indep k` is `Copula.indep`. -/
@[simp] theorem checkerboard_indep (k : ℕ) [NeZero k] :
    (indep k).checkerboard = Copula.indep := by
  rw [indep_def, checkerboard_def]
  simpa only [weightMatrix_ofCopula, ← Copula.checkerboardApprox_def] using
    Copula.checkerboardApprox_indep k

/-- The discrete **Fréchet–Hoeffding upper-bound copula**
`M_k(p / k, q / k) = min(p / k, q / k)`. -/
def frechetUpper (k : ℕ) [NeZero k] : DiscreteCopula k :=
  ofCopula k Copula.frechetUpper

/-- Definitional unfolding of `DiscreteCopula.frechetUpper`. -/
theorem frechetUpper_def (k : ℕ) [NeZero k] : frechetUpper k = ofCopula k Copula.frechetUpper :=
  (rfl)

/-- Pointwise evaluation of `DiscreteCopula.frechetUpper`. -/
@[simp, grind =] theorem frechetUpper_apply (k : ℕ) [NeZero k] (p q : Fin (k + 1)) :
    frechetUpper k p q = min (copulaGridPoint k p : ℝ) (copulaGridPoint k q : ℝ) := by
  rw [frechetUpper_def, ofCopula_apply, Copula.frechetUpper_apply]

/-- The checkerboard extension of `DiscreteCopula.frechetUpper k` is
`Copula.checkerboardPerm 1`. -/
@[simp] theorem checkerboard_frechetUpper (k : ℕ) [NeZero k] :
    (frechetUpper k).checkerboard = Copula.checkerboardPerm (1 : Equiv.Perm (Fin k)) := by
  rw [frechetUpper_def, checkerboard_def]
  simpa only [weightMatrix_ofCopula, ← Copula.checkerboardApprox_def] using
    Copula.checkerboardApprox_frechetUpper k

/-- The discrete **Fréchet–Hoeffding lower-bound copula**
`W_k(p / k, q / k) = max(p / k + q / k - 1, 0)`. -/
def frechetLower (k : ℕ) [NeZero k] : DiscreteCopula k :=
  ofCopula k Copula.frechetLower

/-- Definitional unfolding of `DiscreteCopula.frechetLower`. -/
theorem frechetLower_def (k : ℕ) [NeZero k] : frechetLower k = ofCopula k Copula.frechetLower :=
  (rfl)

/-- Pointwise evaluation of `DiscreteCopula.frechetLower`. -/
@[simp, grind =] theorem frechetLower_apply (k : ℕ) [NeZero k] (p q : Fin (k + 1)) :
    frechetLower k p q = max ((copulaGridPoint k p : ℝ) + (copulaGridPoint k q : ℝ) - 1) 0 := by
  rw [frechetLower_def, ofCopula_apply, Copula.frechetLower_apply]

/-- The checkerboard extension of `DiscreteCopula.frechetLower k` is
`Copula.checkerboardPerm Fin.revPerm`. -/
@[simp] theorem checkerboard_frechetLower (k : ℕ) [NeZero k] :
    (frechetLower k).checkerboard =
      Copula.checkerboardPerm (Fin.revPerm : Equiv.Perm (Fin k)) := by
  rw [frechetLower_def, checkerboard_def]
  simpa only [weightMatrix_ofCopula, ← Copula.checkerboardApprox_def] using
    Copula.checkerboardApprox_frechetLower k

/-- Discrete copulas form a `BoundedOrder` under the concordance order with `⊥ = frechetLower k`
and `⊤ = frechetUpper k`. -/
instance instBoundedOrder (k : ℕ) [NeZero k] : BoundedOrder (DiscreteCopula k) where
  top := frechetUpper k
  le_top C p q := by simpa only [frechetUpper_apply] using C.le_frechetUpper p q
  bot := frechetLower k
  bot_le C p q := by simpa only [frechetLower_apply] using C.frechetLower_le p q

/-- The bottom element of the concordance order on `DiscreteCopula k` is
`DiscreteCopula.frechetLower k`. -/
@[simp] theorem bot_eq_frechetLower (k : ℕ) [NeZero k] :
    (⊥ : DiscreteCopula k) = frechetLower k := (rfl)

/-- The top element of the concordance order on `DiscreteCopula k` is
`DiscreteCopula.frechetUpper k`. -/
@[simp] theorem top_eq_frechetUpper (k : ℕ) [NeZero k] :
    (⊤ : DiscreteCopula k) = frechetUpper k := (rfl)

end Canonical

end DiscreteCopula

/-- The **permutation discrete copula** `C_π` associated with a permutation
`π : Equiv.Perm (Fin k)`, assigning mass `1 / k` to cell
`[i / k, (i + 1) / k] × [π(i) / k, (π(i) + 1) / k]` for each `i : Fin k` and `0` elsewhere. -/
def discreteCopulaPerm (k : ℕ) [NeZero k] (π : Equiv.Perm (Fin k)) : DiscreteCopula k :=
  DiscreteCopula.ofCopula k (Copula.checkerboardPerm π)

/-- Definitional unfolding of `discreteCopulaPerm`. -/
theorem discreteCopulaPerm_def (k : ℕ) [NeZero k] (π : Equiv.Perm (Fin k)) :
    discreteCopulaPerm k π = DiscreteCopula.ofCopula k (Copula.checkerboardPerm π) := (rfl)

/-- Pointwise evaluation of `discreteCopulaPerm`: `C_π(p / k, q / k)` equals
`#{a : Fin k | a < p ∧ π a < q} / k`. -/
@[simp] theorem discreteCopulaPerm_apply (k : ℕ) [NeZero k] (π : Equiv.Perm (Fin k))
    (p q : Fin (k + 1)) :
    discreteCopulaPerm k π p q =
      ((Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < (p : ℕ) ∧ (π a : ℕ) < (q : ℕ)).card : ℝ) /
        k := by
  rw [discreteCopulaPerm_def, DiscreteCopula.ofCopula_apply, Copula.checkerboardPerm_apply]
  have hterm (a : Fin k) :
      (cellCoverage k a (copulaGridPoint k p) : ℝ) *
          (cellCoverage k (π a) (copulaGridPoint k q) : ℝ) =
        if (a : ℕ) < (p : ℕ) ∧ (π a : ℕ) < (q : ℕ) then 1 else 0 := by
    simp only [cellCoverage_copulaGridPoint]
    split_ifs <;> simp_all
  simp_rw [hterm, Finset.sum_boole, inv_mul_eq_div]

/-- Every value `C_π(u, v)` at a mesh point `(u, v) ∈ \Delta_k` belongs to `\delta_k`. -/
theorem discreteCopulaPerm_evalMesh_mem_discreteGrid (k : ℕ) [NeZero k]
    (π : Equiv.Perm (Fin k)) (u v : unitInterval) :
    ∃ t ∈ discreteGrid k, (discreteCopulaPerm k π).evalMesh u v = (t : ℝ) := by
  let S := Finset.univ.filter fun a : Fin k ↦
    (a : ℕ) < (gridVertexIndex k u : ℕ) ∧ (π a : ℕ) < (gridVertexIndex k v : ℕ)
  have hcard : S.card < k + 1 := Nat.lt_succ_of_le (S.card_le_univ.trans (by simp))
  refine ⟨copulaGridPoint k ⟨S.card, hcard⟩, copulaGridPoint_mem_discreteGrid k _, ?_⟩
  simp [DiscreteCopula.evalMesh_def, S]

/-- The weight matrix of `discreteCopulaPerm k π` is `permWeightMatrix π` (mass `1 / k` at
`(i, π i)` and `0` elsewhere). -/
@[simp] theorem weightMatrix_discreteCopulaPerm (k : ℕ) [NeZero k] (π : Equiv.Perm (Fin k)) :
    (discreteCopulaPerm k π).weightMatrix = permWeightMatrix π := by
  rw [discreteCopulaPerm_def, DiscreteCopula.weightMatrix_ofCopula, Copula.checkerboardPerm_def,
    DiscreteCopula.gridWeightMatrix_checkerboardOfMatrix]

/-- The checkerboard extension `\widehat{C}_π` of `discreteCopulaPerm k π` is
`Copula.checkerboardPerm π`. -/
@[simp] theorem checkerboard_discreteCopulaPerm (k : ℕ) [NeZero k] (π : Equiv.Perm (Fin k)) :
    (discreteCopulaPerm k π).checkerboard = Copula.checkerboardPerm π := by
  ext u v
  simp only [DiscreteCopula.checkerboard_def, Copula.checkerboardOfMatrix_apply,
    weightMatrix_discreteCopulaPerm, Copula.checkerboardPerm_def]

/-- The permutation discrete copula map `π ↦ discreteCopulaPerm k π` is injective. -/
theorem discreteCopulaPerm_injective (k : ℕ) [NeZero k] :
    Function.Injective (discreteCopulaPerm k) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  intro π₁ π₂ h
  have hw := congrArg DiscreteCopula.weightMatrix h
  rw [weightMatrix_discreteCopulaPerm, weightMatrix_discreteCopulaPerm] at hw
  ext i
  have hent := congrFun (congrFun hw i) (π₁ i)
  simp only [permWeightMatrix_apply, ↓reduceIte] at hent
  by_contra hne
  have hne' : π₂ i ≠ π₁ i := fun h' ↦ hne (congrArg Fin.val h').symm
  simp only [hne', ↓reduceIte, inv_eq_zero] at hent
  exact hk hent

/-- The finite set `\mathcal{P}_k = \{C_π \mid π ∈ \mathcal{S}_k\}` of permutation discrete
copulas on `\Delta_k`. -/
def permDiscreteCopulaSet (k : ℕ) [NeZero k] : Set (DiscreteCopula k) :=
  Set.range (discreteCopulaPerm k)

/-- Definitional unfolding of `permDiscreteCopulaSet`. -/
theorem permDiscreteCopulaSet_def (k : ℕ) [NeZero k] :
    permDiscreteCopulaSet k = Set.range (discreteCopulaPerm k) := (rfl)

/-- `\mathcal{P}_k` is finite. -/
theorem finite_permDiscreteCopulaSet (k : ℕ) [NeZero k] :
    (permDiscreteCopulaSet k).Finite :=
  Set.finite_range (discreteCopulaPerm k)

/-- `\mathcal{P}_k` is nonempty. -/
theorem nonempty_permDiscreteCopulaSet (k : ℕ) [NeZero k] :
    (permDiscreteCopulaSet k).Nonempty :=
  Set.range_nonempty (discreteCopulaPerm k)

/-- The set `\widehat{\mathcal{P}}_k = \{\widehat{C}_π \mid π ∈ \mathcal{S}_k\}` of piecewise
bilinear extensions of permutation discrete copulas. -/
def permCheckerboardSet (k : ℕ) [NeZero k] : Set Copula :=
  Set.range (fun π : Equiv.Perm (Fin k) ↦ (discreteCopulaPerm k π).checkerboard)

/-- Definitional unfolding of `permCheckerboardSet`. -/
theorem permCheckerboardSet_def (k : ℕ) [NeZero k] :
    permCheckerboardSet k =
      Set.range (fun π : Equiv.Perm (Fin k) ↦ (discreteCopulaPerm k π).checkerboard) := (rfl)

/-- The checkerboard extension map `π ↦ \widehat{C}_π` is injective on `Equiv.Perm (Fin k)`. -/
theorem checkerboard_discreteCopulaPerm_injective (k : ℕ) [NeZero k] :
    Function.Injective (fun π : Equiv.Perm (Fin k) ↦ (discreteCopulaPerm k π).checkerboard) :=
  DiscreteCopula.checkerboard_injective.comp (discreteCopulaPerm_injective k)

private lemma checkerboardFun_sum_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {m : ℕ} (A : ι → Matrix (Fin m) (Fin m) ℝ) (u v : unitInterval) :
    checkerboardFun (∑ x ∈ s, w x • A x) u v = ∑ x ∈ s, w x * checkerboardFun (A x) u v := by
  calc checkerboardFun (∑ x ∈ s, w x • A x) u v
      = ∑ i : Fin m, ∑ j : Fin m,
          ∑ x ∈ s, w x * (A x i j * (cellCoverage m i u : ℝ) * (cellCoverage m j v : ℝ)) := by
        simp only [checkerboardFun_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ∑ i : Fin m, ∑ x ∈ s, ∑ j : Fin m,
          w x * (A x i j * (cellCoverage m i u : ℝ) * (cellCoverage m j v : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ x ∈ s, ∑ i : Fin m, ∑ j : Fin m,
          w x * (A x i j * (cellCoverage m i u : ℝ) * (cellCoverage m j v : ℝ)) :=
        Finset.sum_comm
    _ = ∑ x ∈ s, w x * checkerboardFun (A x) u v := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [checkerboardFun_def, Finset.mul_sum]

namespace DiscreteCopula

/-- **Birkhoff–von Neumann convex hull decomposition for discrete copulas**
(`\mathcal{B}_k = \mathrm{co}(\mathcal{P}_k)`): every discrete copula `C : DiscreteCopula k` is a
finite convex combination of permutation discrete copulas `discreteCopulaPerm k π`. -/
theorem exists_eq_convex_comb_perm {k : ℕ} [NeZero k] (C : DiscreteCopula k) :
    ∃ w : Equiv.Perm (Fin k) → ℝ,
      (∀ π, 0 ≤ w π) ∧ (∑ π, w π = 1) ∧ ∀ p q, C p q = ∑ π, w π * discreteCopulaPerm k π p q := by
  obtain ⟨w, hw0, hw1, hsum⟩ :=
    C.isCheckerboardWeightMatrix_weightMatrix.exists_eq_sum_permWeightMatrix
  refine ⟨w, hw0, hw1, fun p q ↦ ?_⟩
  rw [← C.checkerboard_copulaGridPoint p q, checkerboard_def, Copula.checkerboardOfMatrix_apply,
    ← hsum, checkerboardFun_sum_smul]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [← Copula.checkerboardOfMatrix_apply _ (isCheckerboardWeightMatrix_permWeightMatrix π),
    ← Copula.checkerboardPerm_def,
    ← DiscreteCopula.ofCopula_apply k (Copula.checkerboardPerm π) p q, ← discreteCopulaPerm_def]

end DiscreteCopula

/-- `DiscreteCopula.frechetUpper k` is the permutation discrete copula of the identity. -/
theorem DiscreteCopula.frechetUpper_eq_discreteCopulaPerm (k : ℕ) [NeZero k] :
    DiscreteCopula.frechetUpper k = discreteCopulaPerm k 1 := by
  apply DiscreteCopula.checkerboard_injective; simp

/-- `DiscreteCopula.frechetLower k` is the permutation discrete copula of `Fin.revPerm`. -/
theorem DiscreteCopula.frechetLower_eq_discreteCopulaPerm (k : ℕ) [NeZero k] :
    DiscreteCopula.frechetLower k = discreteCopulaPerm k Fin.revPerm := by
  apply DiscreteCopula.checkerboard_injective; simp

/-- Non-vacuity witness at `k = 2`: there exist two distinct discrete copulas on the `2`-mesh. -/
theorem exists_discreteCopula_two : ∃ C₁ C₂ : DiscreteCopula 2, C₁ ≠ C₂ :=
  ⟨discreteCopulaPerm 2 1, discreteCopulaPerm 2 (Equiv.swap 0 1),
    (discreteCopulaPerm_injective 2).ne (by decide)⟩

/-- Non-tautology witness at `k = 2`: there exists a `[0, 1]`-valued function on
`Fin 3 × Fin 3` that is not a discrete copula. -/
theorem exists_not_isDiscreteCopula_two :
    ∃ f : Fin 3 → Fin 3 → ℝ, (∀ i j, f i j ∈ Set.Icc 0 1) ∧ ¬ IsDiscreteCopula 2 f :=
  ⟨fun _ _ ↦ 1, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun h ↦ one_ne_zero ((isDiscreteCopula_iff.mp h).1 0)⟩

end CanonicalAndPermutation

end Papers.arxiv_2603_13953
