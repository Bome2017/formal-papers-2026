module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.CantorGap
public import PaperLib.Probability.Permuton.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multi-Scale Fractal Grids, Permutation Inflations, and Hölder Limit Bijections

This module formalizes the multi-scale fractal grid sets, iterated uniform permutation inflations,
and Hölder-regular almost-everywhere measure-preserving limit bijections developed in Section 5 of
Balázs Maga, *On the approximation of permutons* (`arXiv:2605.02298v1`).

Given a sequence of grid subdivision integers `ns : ℕ → ℕ` (representing $n_1, n_2, \dots$ via
$0$-indexing `ns k = n_{k + 1}`) with partial products `gridMeshProd ns k` ($N_0 = 1$,
$N_{k + 1} = N_k \cdot n_{k + 1}$):

1. **Fractal grid families and Hausdorff dimension**:
   - `gridInterval N j` is $[j / N, (j + 1) / N]$; `fractalGridIntervals ns k` ($\mathcal{I}_k$) is
     the family of level-$k$ grid intervals in $[0, 1]$ ($\mathcal{I}_0 = \{[0, 1]\}$).
   - `IsDirectDescendant r I' I` and `fractalDescendantIntervals ns r k` ($\mathcal{I}_{k, r}$)
     collect level-$k$ intervals contained in $[\inf I' + r |I'|, \sup I' - r |I'|]$ inside their
     unique parent $I' \in \mathcal{I}_{k - 1}$, characterized arithmetically on `idx % ns (k - 1)`.
   - `fractalGridSet ns k₀ r` ($F_{k_0, r} = \bigcap_{k \ge k_0} \bigcup \mathcal{I}_{k, r}$) has
     Hausdorff dimension $1$ whenever `StrictMono ns`, `1 ≤ ns 0`, `r < 1 / 2`, and $F_{k_0, r}$ is
     nonempty (`dimH_fractalGridSet_eq_one`), proved under standard Lean axioms by pruning to
     every second valid sibling index and applying
     `MeasureTheory.ofReal_le_dimH_of_cantor_tree_gaps`.
   - Concrete sanity evaluation on $n_1 = 4, n_2 = 7, n_3 = 10$ with $r = 1 / 4$ reproduces the
     exact red unions $[1 / 4, 3 / 4]$ and $[9 / 28, 12 / 28] \cup [16 / 28, 19 / 28]$ together
     with nonemptiness and $\dim_{\mathrm{H}} F_{1, 1 / 4} = 1$.
   - Density and dimension $1$ of $\bigcup_{k_0} F_{k_0, r}$ in $[0, 1]$ for $r < 1 / 2$.

## Main declarations

* `Papers.«arxiv-2605.02298».gridMeshProd`, `Papers.«arxiv-2605.02298».gridInterval`,
  `Papers.«arxiv-2605.02298».fractalGridIntervals`,
  `Papers.«arxiv-2605.02298».IsDirectDescendant`,
  `Papers.«arxiv-2605.02298».fractalDescendantIntervals`,
  `Papers.«arxiv-2605.02298».fractalGridSet`: multi-scale grid families $\mathcal{I}_k$,
  $\mathcal{I}_{k, r}$, and $F_{k_0, r}$.
* `Papers.«arxiv-2605.02298».figure4Seq`,
  `Papers.«arxiv-2605.02298».figure4_level1_union`,
  `Papers.«arxiv-2605.02298».figure4_level2_prefix`: concrete level-1 and level-2 red interval
  evaluations for $n_1 = 4, n_2 = 7, n_3 = 10$ and $r = 1 / 4$.
* `Papers.«arxiv-2605.02298».dimH_fractalGridSet_eq_one`,
  `Papers.«arxiv-2605.02298».closure_iUnion_fractalGridSet_eq_Icc`,
  `Papers.«arxiv-2605.02298».dimH_iUnion_fractalGridSet_eq_one`: Hausdorff dimension $1$ and
  density of the fractal grid sets.

## Source correspondence

Corresponds to Section 5 (`\label{sec:regular_approx}`) of `arXiv:2605.02298v1`:
* Fractal grid scheme and Figure 4 (`\label{fig:fractal_scheme}`): `gridMeshProd`, `gridInterval`,
  `fractalGridIntervals`, `IsDirectDescendant`, `fractalDescendantIntervals`, `fractalGridSet`,
  `figure4Seq`, `figure4_level1_union`, `figure4_level2_prefix`.
* Lemma 5.1 (`\label{lemma:dimension}`): `dimH_fractalGridSet_eq_one`,
  `closure_iUnion_fractalGridSet_eq_Icc`, `dimH_iUnion_fractalGridSet_eq_one`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_02298

/-! ### 1. Multi-Scale Grid Families `ℐ_k`, `ℐ_{k, r}`, and `F_{k₀, r}` -/

/-- Partial product `N_k = ∏_{i < k} ns i` of grid subdivision factors (`N_0 = 1`,
`N_{k + 1} = N_k * ns k`). Here `ns 0, ns 1, …` represents the subdivision integers
`n_1, n_2, …`. -/
def gridMeshProd (ns : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => gridMeshProd ns k * ns k

/-- At level `0`, `gridMeshProd ns 0 = 1`. -/
@[simp, grind =]
theorem gridMeshProd_zero (ns : ℕ → ℕ) : gridMeshProd ns 0 = 1 := rfl

/-- Step recursion `gridMeshProd ns (k + 1) = gridMeshProd ns k * ns k`. -/
@[simp, grind =]
theorem gridMeshProd_succ (ns : ℕ → ℕ) (k : ℕ) :
    gridMeshProd ns (k + 1) = gridMeshProd ns k * ns k := rfl

/-- At level `1`, `gridMeshProd ns 1 = ns 0`. -/
theorem gridMeshProd_one (ns : ℕ → ℕ) : gridMeshProd ns 1 = ns 0 :=
  Nat.one_mul (ns 0)

/-- Identification of `gridMeshProd ns k` with `∏ i ∈ Finset.range k, ns i`. -/
theorem gridMeshProd_eq_prod_range (ns : ℕ → ℕ) (k : ℕ) :
    gridMeshProd ns k = ∏ i ∈ Finset.range k, ns i := by
  induction k with
  | zero => simp
  | succ k ih => rw [gridMeshProd_succ, Finset.prod_range_succ, ih]

/-- Multiplicative shift formula for `gridMeshProd ns (k + t)`. -/
theorem gridMeshProd_add (ns : ℕ → ℕ) (k t : ℕ) :
    gridMeshProd ns (k + t) = gridMeshProd ns k * ∏ j ∈ Finset.range t, ns (k + j) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.add_succ, gridMeshProd_succ, ih, Finset.prod_range_succ, mul_assoc]

/-- Positivity of `gridMeshProd ns k` when all subdivision factors are at least `1`. -/
theorem gridMeshProd_pos {ns : ℕ → ℕ} (hns : ∀ i, 1 ≤ ns i) (k : ℕ) :
    0 < gridMeshProd ns k := by
  induction k with
  | zero => rw [gridMeshProd_zero]; decide
  | succ k ih => exact Nat.mul_pos ih (hns k)

/-- Monotonicity of `k ↦ gridMeshProd ns k` when all subdivision factors are at least `1`. -/
theorem gridMeshProd_mono {ns : ℕ → ℕ} (hns : ∀ i, 1 ≤ ns i) :
    Monotone (gridMeshProd ns) :=
  monotone_nat_of_le_succ fun k ↦ Nat.le_mul_of_pos_right _ (hns k)

private lemma strictMono_add_one_le {ns : ℕ → ℕ} (hns_mono : StrictMono ns) (hns0 : 1 ≤ ns 0)
    (k : ℕ) : k + 1 ≤ ns k := by
  induction k with
  | zero => simpa using hns0
  | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hns_mono (Nat.lt_succ_self k)))

private lemma tendsto_gridMeshProd_atTop {ns : ℕ → ℕ} (hns_mono : StrictMono ns)
    (hns0 : 1 ≤ ns 0) : Tendsto (gridMeshProd ns) atTop atTop := by
  have hns : ∀ i, 1 ≤ ns i := fun i ↦ by have := strictMono_add_one_le hns_mono hns0 i; omega
  refine tendsto_atTop_mono (f := fun k : ℕ ↦ k) (fun k ↦ ?_) tendsto_id
  rcases k with _ | k
  · rw [gridMeshProd_zero]; omega
  · calc
      k + 1 ≤ ns k := strictMono_add_one_le hns_mono hns0 k
      _ = 1 * ns k := (Nat.one_mul _).symm
      _ ≤ gridMeshProd ns k * ns k := Nat.mul_le_mul_right _ (gridMeshProd_pos hns k)

/-- The `j`-th closed grid interval `[j / N, (j + 1) / N]` at mesh `N`. -/
def gridInterval (N : ℕ) (j : Fin N) : Set ℝ :=
  Set.Icc ((j : ℝ) / (N : ℝ)) (((j : ℝ) + 1) / (N : ℝ))

/-- Definitional unfolding of `gridInterval`. -/
theorem gridInterval_def (N : ℕ) (j : Fin N) :
    gridInterval N j = Set.Icc ((j : ℝ) / (N : ℝ)) (((j : ℝ) + 1) / (N : ℝ)) := rfl

/-- Membership characterization for `gridInterval`. -/
@[simp, grind =]
theorem mem_gridInterval_iff {N : ℕ} {j : Fin N} {x : ℝ} :
    x ∈ gridInterval N j ↔ (j : ℝ) / (N : ℝ) ≤ x ∧ x ≤ ((j : ℝ) + 1) / (N : ℝ) := Iff.rfl

private lemma left_le_right_gridInterval (N : ℕ) (j : Fin N) :
    (j : ℝ) / (N : ℝ) ≤ ((j : ℝ) + 1) / (N : ℝ) :=
  div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)

/-- Every grid interval is nonempty. -/
theorem gridInterval_nonempty (N : ℕ) (j : Fin N) : (gridInterval N j).Nonempty :=
  Set.nonempty_Icc.mpr (left_le_right_gridInterval N j)

/-- Left endpoint (`sInf`) of `gridInterval N j`. -/
@[simp]
theorem sInf_gridInterval (N : ℕ) (j : Fin N) :
    sInf (gridInterval N j) = (j : ℝ) / (N : ℝ) :=
  csInf_Icc (left_le_right_gridInterval N j)

/-- Right endpoint (`sSup`) of `gridInterval N j`. -/
@[simp]
theorem sSup_gridInterval (N : ℕ) (j : Fin N) :
    sSup (gridInterval N j) = ((j : ℝ) + 1) / (N : ℝ) :=
  csSup_Icc (left_le_right_gridInterval N j)

/-- Euclidean length `(volume (gridInterval N j)).toReal = 1 / N`. -/
@[simp]
theorem volume_toReal_gridInterval (N : ℕ) (j : Fin N) :
    (volume (gridInterval N j)).toReal = 1 / (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  rw [gridInterval_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (left_le_right_gridInterval N j))]
  field_simp [hN]; ring

/-- Injectivity of `j ↦ gridInterval N j`. -/
theorem gridInterval_injective (N : ℕ) : Function.Injective (gridInterval N) := fun i j hij ↦ by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hinf := congrArg sInf hij
  rw [sInf_gridInterval, sInf_gridInterval, div_left_inj₀ hN] at hinf
  exact Fin.ext (Nat.cast_injective hinf)

/-- Every `gridInterval N j` is contained in `[0, 1]`. -/
theorem gridInterval_subset_Icc_zero_one (N : ℕ) (j : Fin N) :
    gridInterval N j ⊆ Set.Icc (0 : ℝ) 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr j.pos
  refine Set.Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hN_pos.le) ?_
  rw [div_le_one hN_pos]
  exact_mod_cast Nat.succ_le_of_lt j.isLt

/-- Refinement inclusion `gridInterval (M * n) idx ⊆ gridInterval M idx.divNat`. -/
theorem gridInterval_mul_subset_divNat {M n : ℕ} (idx : Fin (M * n)) :
    gridInterval (M * n) idx ⊆ gridInterval M idx.divNat := by
  have hMn_pos : 0 < M * n := idx.pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hMn_pos)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hMn_pos)
  have hdiv_mod : idx.divNat.1 * n + idx.modNat.1 = idx.1 := by
    dsimp [Fin.divNat, Fin.modNat]; exact Nat.div_add_mod' idx.1 n
  have hrem_lt : idx.modNat.1 + 1 ≤ n := idx.modNat.isLt
  refine Set.Icc_subset_Icc ?_ ?_
  · rw [Nat.cast_mul, div_le_div_iff₀ hM_pos (mul_pos hM_pos hn_pos)]
    have h1 : (idx.divNat.1 : ℝ) * (n : ℝ) ≤ (idx.1 : ℝ) := by
      have : idx.divNat.1 * n ≤ idx.1 := by omega
      exact_mod_cast this
    nlinarith
  · rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hM_pos hn_pos) hM_pos]
    have h2 : (idx.1 : ℝ) + 1 ≤ ((idx.divNat.1 : ℝ) + 1) * (n : ℝ) := by
      have : idx.1 + 1 ≤ (idx.divNat.1 + 1) * n := by
        calc
          idx.1 + 1 = idx.divNat.1 * n + (idx.modNat.1 + 1) := by omega
          _ ≤ idx.divNat.1 * n + n := Nat.add_le_add_left hrem_lt _
          _ = (idx.divNat.1 + 1) * n := (Nat.succ_mul _ _).symm
      exact_mod_cast this
    nlinarith

/-- Uniqueness of the parent grid interval: `gridInterval M idx.divNat` is the unique level-`M`
grid interval containing `gridInterval (M * n) idx`. -/
theorem eq_divNat_of_gridInterval_subset {M n : ℕ} (idx : Fin (M * n)) (q : Fin M)
    (hsub : gridInterval (M * n) idx ⊆ gridInterval M q) : q = idx.divNat := by
  have hMn_pos : 0 < M * n := idx.pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr q.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hMn_pos)
  have hMn_rpos : (0 : ℝ) < ((M * n : ℕ) : ℝ) := Nat.cast_pos.mpr hMn_pos
  let mid : ℝ := ((idx : ℝ) + 1 / 2) / ((M * n : ℕ) : ℝ)
  have hmid_mem : mid ∈ gridInterval (M * n) idx :=
    ⟨div_le_div_of_nonneg_right (by linarith) hMn_rpos.le,
      div_le_div_of_nonneg_right (by linarith) hMn_rpos.le⟩
  have hmid_q := hsub hmid_mem
  have hdiv_mod : idx.divNat.1 * n + idx.modNat.1 = idx.1 := by
    dsimp [Fin.divNat, Fin.modNat]; exact Nat.div_add_mod' idx.1 n
  have hlo : (idx.divNat.1 : ℝ) * (n : ℝ) < (idx : ℝ) + 1 / 2 := by
    have : idx.divNat.1 * n ≤ idx.1 := by omega
    have hcast : (idx.divNat.1 : ℝ) * (n : ℝ) ≤ (idx : ℝ) := by exact_mod_cast this
    linarith
  have hhi : (idx : ℝ) + 1 / 2 < ((idx.divNat.1 : ℝ) + 1) * (n : ℝ) := by
    have : idx.1 + 1 ≤ (idx.divNat.1 + 1) * n := by
      calc
        idx.1 + 1 = idx.divNat.1 * n + (idx.modNat.1 + 1) := by omega
        _ ≤ idx.divNat.1 * n + n := Nat.add_le_add_left idx.modNat.isLt _
        _ = (idx.divNat.1 + 1) * n := (Nat.succ_mul _ _).symm
    have hcast : (idx : ℝ) + 1 ≤ ((idx.divNat.1 : ℝ) + 1) * (n : ℝ) := by exact_mod_cast this
    linarith
  have hq_le : (q : ℝ) < (idx.divNat : ℝ) + 1 := by
    have h1 := hmid_q.1
    dsimp [mid] at h1
    rw [Nat.cast_mul, div_le_div_iff₀ hM_pos (mul_pos hM_pos hn_pos)] at h1
    have h1' : (q : ℝ) * (n : ℝ) * (M : ℝ) ≤ ((idx : ℝ) + 1 / 2) * (M : ℝ) := by linarith
    have h1'' : (q : ℝ) * (n : ℝ) ≤ (idx : ℝ) + 1 / 2 :=
      le_of_mul_le_mul_right h1' hM_pos
    nlinarith
  have hdiv_le : (idx.divNat : ℝ) < (q : ℝ) + 1 := by
    have h2 := hmid_q.2
    dsimp [mid] at h2
    rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hM_pos hn_pos) hM_pos] at h2
    have h2' : ((idx : ℝ) + 1 / 2) * (M : ℝ) ≤ ((q : ℝ) + 1) * (n : ℝ) * (M : ℝ) := by linarith
    have h2'' : (idx : ℝ) + 1 / 2 ≤ ((q : ℝ) + 1) * (n : ℝ) :=
      le_of_mul_le_mul_right h2' hM_pos
    nlinarith
  have hq_nat : q.1 < idx.divNat.1 + 1 := by exact_mod_cast hq_le
  have hdiv_nat : idx.divNat.1 < q.1 + 1 := by exact_mod_cast hdiv_le
  exact Fin.ext (by omega)

/-- The `k`-th level grid family `ℐ_k = { [j / N_k, (j + 1) / N_k] | j ∈ Fin N_k }`. -/
def fractalGridIntervals (ns : ℕ → ℕ) (k : ℕ) : Set (Set ℝ) :=
  Set.range (gridInterval (gridMeshProd ns k))

/-- Definitional unfolding of `fractalGridIntervals`. -/
theorem fractalGridIntervals_def (ns : ℕ → ℕ) (k : ℕ) :
    fractalGridIntervals ns k = Set.range (gridInterval (gridMeshProd ns k)) := rfl

/-- At `k = 0`, `fractalGridIntervals ns 0 = { [0, 1] }`. -/
@[simp]
theorem fractalGridIntervals_zero (ns : ℕ → ℕ) :
    fractalGridIntervals ns 0 = {Set.Icc 0 1} := by
  ext s
  simp only [fractalGridIntervals_def, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hs ↦ ⟨⟨0, by rw [gridMeshProd_zero]; decide⟩, ?_⟩⟩
  · have hj0 : j.1 = 0 := Nat.lt_one_iff.mp (by simpa using j.2)
    rw [← hj, gridInterval_def, hj0]; simp
  · rw [hs, gridInterval_def]; simp

/-- Direct `r`-descendant relation: `I` is a direct `r`-descendant of `I'` when `I ⊆ I'` and
`I ⊆ [inf I' + r |I'|, sup I' - r |I'|]`. -/
def IsDirectDescendant (r : ℝ) (I' I : Set ℝ) : Prop :=
  I ⊆ I' ∧ I ⊆ Set.Icc (sInf I' + r * (volume I').toReal) (sSup I' - r * (volume I').toReal)

/-- Definitional unfolding of `IsDirectDescendant`. -/
theorem isDirectDescendant_def (r : ℝ) (I' I : Set ℝ) :
    IsDirectDescendant r I' I ↔
      I ⊆ I' ∧
        I ⊆ Set.Icc (sInf I' + r * (volume I').toReal) (sSup I' - r * (volume I').toReal) :=
  Iff.rfl

/-- The `k`-th level `r`-descendant grid family `ℐ_{k, r}` (`{ [0, 1] }` at `k = 0`, and at
`k + 1` those `I ∈ ℐ_{k + 1}` whose parent `I' ∈ ℐ_k` satisfies `IsDirectDescendant r I' I`). -/
def fractalDescendantIntervals (ns : ℕ → ℕ) (r : ℝ) : ℕ → Set (Set ℝ)
  | 0 => {Set.Icc 0 1}
  | k + 1 =>
      {I ∈ fractalGridIntervals ns (k + 1) |
        ∃ I' ∈ fractalGridIntervals ns k, IsDirectDescendant r I' I}

/-- At `k = 0`, `fractalDescendantIntervals ns r 0 = { [0, 1] }`. -/
@[simp, grind =]
theorem fractalDescendantIntervals_zero (ns : ℕ → ℕ) (r : ℝ) :
    fractalDescendantIntervals ns r 0 = {Set.Icc 0 1} := rfl

/-- Unfolding of `fractalDescendantIntervals` at level `k + 1`. -/
theorem fractalDescendantIntervals_succ (ns : ℕ → ℕ) (r : ℝ) (k : ℕ) :
    fractalDescendantIntervals ns r (k + 1) =
      {I ∈ fractalGridIntervals ns (k + 1) |
        ∃ I' ∈ fractalGridIntervals ns k, IsDirectDescendant r I' I} := rfl

private lemma Icc_subset_Icc_iff_of_le {u v c d : ℝ} (huv : u ≤ v) :
    Set.Icc u v ⊆ Set.Icc c d ↔ c ≤ u ∧ v ≤ d :=
  ⟨fun h ↦ ⟨(h ⟨le_rfl, huv⟩).1, (h ⟨huv, le_rfl⟩).2⟩,
    fun ⟨hc, hd⟩ _ hx ↦ ⟨hc.trans hx.1, hx.2.trans hd⟩⟩

/-- Arithmetic characterization of `IsDirectDescendant` on `gridInterval (M * n) idx` inside its
parent `gridInterval M idx.divNat`. -/
theorem isDirectDescendant_gridInterval_iff {M n : ℕ} (r : ℝ) (idx : Fin (M * n)) :
    IsDirectDescendant r (gridInterval M idx.divNat) (gridInterval (M * n) idx) ↔
      r * (n : ℝ) ≤ (idx.modNat : ℝ) ∧ ((idx.modNat : ℝ) + 1) ≤ (1 - r) * (n : ℝ) := by
  have hMn_pos : 0 < M * n := idx.pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hMn_pos)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hMn_pos)
  have hdiv_mod : (idx : ℝ) = (idx.divNat : ℝ) * (n : ℝ) + (idx.modNat : ℝ) := by
    have : idx.1 = idx.divNat.1 * n + idx.modNat.1 := by
      dsimp [Fin.divNat, Fin.modNat]; exact (Nat.div_add_mod' idx.1 n).symm
    exact_mod_cast this
  rw [isDirectDescendant_def, and_iff_right (gridInterval_mul_subset_divNat idx),
    sInf_gridInterval, sSup_gridInterval, volume_toReal_gridInterval, gridInterval_def,
    Icc_subset_Icc_iff_of_le (left_le_right_gridInterval (M * n) idx)]
  have h1 : (idx.divNat : ℝ) / (M : ℝ) + r * (1 / (M : ℝ)) ≤ (idx : ℝ) / ((M * n : ℕ) : ℝ) ↔
      r * (n : ℝ) ≤ (idx.modNat : ℝ) := by
    rw [show (idx.divNat : ℝ) / (M : ℝ) + r * (1 / (M : ℝ)) = ((idx.divNat : ℝ) + r) / (M : ℝ)
      by ring, Nat.cast_mul, div_le_div_iff₀ hM_pos (mul_pos hM_pos hn_pos), hdiv_mod]
    constructor <;> intro h
    · exact le_of_mul_le_mul_right (by linarith) hM_pos
    · have := mul_le_mul_of_nonneg_right h hM_pos.le; linarith
  have h2 : ((idx : ℝ) + 1) / ((M * n : ℕ) : ℝ) ≤
      ((idx.divNat : ℝ) + 1) / (M : ℝ) - r * (1 / (M : ℝ)) ↔
      ((idx.modNat : ℝ) + 1) ≤ (1 - r) * (n : ℝ) := by
    rw [show ((idx.divNat : ℝ) + 1) / (M : ℝ) - r * (1 / (M : ℝ)) =
      ((idx.divNat : ℝ) + 1 - r) / (M : ℝ) by ring,
      Nat.cast_mul, div_le_div_iff₀ (mul_pos hM_pos hn_pos) hM_pos, hdiv_mod]
    constructor <;> intro h
    · exact le_of_mul_le_mul_right (by linarith) hM_pos
    · have := mul_le_mul_of_nonneg_right h hM_pos.le; linarith
  rw [h1, h2]

/-- Exact remainder characterization of membership in `fractalDescendantIntervals ns r (k + 1)`. -/
@[grind =]
theorem gridInterval_mem_fractalDescendantIntervals_succ_iff {ns : ℕ → ℕ} (r : ℝ) (k : ℕ)
    (idx : Fin (gridMeshProd ns (k + 1))) :
    gridInterval (gridMeshProd ns (k + 1)) idx ∈ fractalDescendantIntervals ns r (k + 1) ↔
      r * (ns k : ℝ) ≤ ((idx.1 % ns k : ℕ) : ℝ) ∧
        (((idx.1 % ns k : ℕ) : ℝ) + 1) ≤ (1 - r) * (ns k : ℝ) := by
  rw [fractalDescendantIntervals_succ, Set.mem_sep_iff,
    and_iff_right ⟨idx, rfl⟩]
  let idx' : Fin (gridMeshProd ns k * ns k) := idx
  refine ⟨fun ⟨I', ⟨q, hq⟩, hdesc⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hq
    have hq_eq : q = idx'.divNat := eq_divNat_of_gridInterval_subset idx' q hdesc.1
    subst hq_eq
    simpa [Fin.modNat, idx'] using (isDirectDescendant_gridInterval_iff r idx').mp hdesc
  · refine ⟨gridInterval (gridMeshProd ns k) idx'.divNat, ⟨idx'.divNat, rfl⟩,
      (isDirectDescendant_gridInterval_iff r idx').mpr ?_⟩
    simpa [Fin.modNat, idx'] using h

/-- Every interval in `fractalDescendantIntervals ns r k` is contained in `[0, 1]`. -/
theorem subset_Icc_of_mem_fractalDescendantIntervals {ns : ℕ → ℕ} {r : ℝ} {k : ℕ} {I : Set ℝ}
    (hI : I ∈ fractalDescendantIntervals ns r k) : I ⊆ Set.Icc (0 : ℝ) 1 := by
  rcases k with _ | k
  · rw [Set.mem_singleton_iff.mp hI]
  · obtain ⟨⟨idx, rfl⟩, _⟩ := hI
    exact gridInterval_subset_Icc_zero_one _ idx

/-- The fractal grid intersection set `F_{k₀, r} = ⋂_{k ≥ k₀} ⋃_{I ∈ ℐ_{k, r}} I`. -/
def fractalGridSet (ns : ℕ → ℕ) (k₀ : ℕ) (r : ℝ) : Set ℝ :=
  ⋂ k ≥ k₀, ⋃ I ∈ fractalDescendantIntervals ns r k, I

/-- Definitional unfolding of `fractalGridSet`. -/
theorem fractalGridSet_def (ns : ℕ → ℕ) (k₀ : ℕ) (r : ℝ) :
    fractalGridSet ns k₀ r = ⋂ k ≥ k₀, ⋃ I ∈ fractalDescendantIntervals ns r k, I := rfl

/-- Membership characterization for `fractalGridSet`. -/
@[simp, grind =]
theorem mem_fractalGridSet_iff {ns : ℕ → ℕ} {k₀ : ℕ} {r x : ℝ} :
    x ∈ fractalGridSet ns k₀ r ↔
      ∀ k ≥ k₀, ∃ I ∈ fractalDescendantIntervals ns r k, x ∈ I := by
  simp [fractalGridSet_def]

/-- Every `fractalGridSet ns k₀ r` is contained in `[0, 1]`. -/
theorem fractalGridSet_subset_Icc (ns : ℕ → ℕ) (k₀ : ℕ) (r : ℝ) :
    fractalGridSet ns k₀ r ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ by
  obtain ⟨I, hI, hxI⟩ := mem_fractalGridSet_iff.mp hx k₀ le_rfl
  exact subset_Icc_of_mem_fractalDescendantIntervals hI hxI

/-- Starting the intersection at `k₀ = 0` or `k₀ = 1` produces the same set `F_{1, r}` because
`ℐ_{0, r} = { [0, 1] }` contains all higher-level descendant intervals. -/
theorem fractalGridSet_zero_eq_one (ns : ℕ → ℕ) (r : ℝ) :
    fractalGridSet ns 0 r = fractalGridSet ns 1 r := by
  ext x
  simp only [mem_fractalGridSet_iff]
  refine ⟨fun hx k hk ↦ hx k (Nat.zero_le k), fun hx k _ ↦ ?_⟩
  rcases k with _ | k
  · obtain ⟨I, hI, hxI⟩ := hx 1 le_rfl
    exact ⟨Set.Icc 0 1, rfl, subset_Icc_of_mem_fractalDescendantIntervals hI hxI⟩
  · exact hx (k + 1) (Nat.succ_pos k)

/-! ### 2. Concrete Sanity Evaluation (`n_1 = 4, n_2 = 7, n_3 = 10`, `r = 1 / 4`) -/

/-- Concrete strictly increasing sequence `4, 7, 10, …` (`3 * k + 4`) realizing the subdivision
parameters `n_1 = 4, n_2 = 7, n_3 = 10`. -/
def figure4Seq (k : ℕ) : ℕ := 3 * k + 4

/-- `figure4Seq` is strictly increasing with initial terms `4, 7, 10`. -/
theorem strictMono_figure4Seq :
    StrictMono figure4Seq ∧ figure4Seq 0 = 4 ∧ figure4Seq 1 = 7 ∧ figure4Seq 2 = 10 :=
  ⟨fun _ _ h ↦ by dsimp [figure4Seq]; omega, rfl, rfl, rfl⟩

/-- Level-1 red union evaluation for `figure4Seq` and `r = 1 / 4`:
`⋃_{I ∈ ℐ_{1, 1 / 4}} I = [1 / 4, 3 / 4]`. -/
theorem figure4_level1_union :
    (⋃ I ∈ fractalDescendantIntervals figure4Seq (1 / 4) 1, I) = Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨I, hI, hxI⟩ ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨⟨idx, rfl⟩, hdesc⟩ := hI
    have hI_mem : gridInterval (gridMeshProd figure4Seq 1) idx ∈
        fractalDescendantIntervals figure4Seq (1 / 4) 1 := ⟨⟨idx, rfl⟩, hdesc⟩
    have hrem := (gridInterval_mem_fractalDescendantIntervals_succ_iff
      (ns := figure4Seq) (1 / 4) 0 idx).mp hI_mem
    have hlt : idx.1 < 4 := idx.2
    have hmod : idx.1 % 4 = idx.1 := Nat.mod_eq_of_lt hlt
    change (1 / 4 : ℝ) * 4 ≤ ((idx.1 % 4 : ℕ) : ℝ) ∧
      (((idx.1 % 4 : ℕ) : ℝ) + 1) ≤ (1 - 1 / 4) * 4 at hrem
    rw [hmod] at hrem
    have h1 : (1 : ℝ) ≤ (idx.1 : ℝ) := by linarith [hrem.1]
    have h2 : (idx.1 : ℝ) + 1 ≤ 3 := by linarith [hrem.2]
    have hlo : (1 : ℕ) ≤ idx.1 := by exact_mod_cast h1
    have hhi : idx.1 + 1 ≤ 3 := by exact_mod_cast h2
    rw [mem_gridInterval_iff] at hxI
    change (idx.1 : ℝ) / 4 ≤ x ∧ x ≤ ((idx.1 : ℝ) + 1) / 4 at hxI
    have hidx_ge : (1 : ℝ) ≤ (idx.1 : ℝ) := by exact_mod_cast hlo
    have hidx_le : (idx.1 : ℝ) ≤ 2 := by exact_mod_cast (by omega : idx.1 ≤ 2)
    exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
  · rcases le_total x (1 / 2 : ℝ) with hx_half | hx_half
    · let idx : Fin (gridMeshProd figure4Seq 1) := ⟨1, by decide⟩
      refine ⟨gridInterval (gridMeshProd figure4Seq 1) idx, ?_, ?_⟩
      · rw [gridInterval_mem_fractalDescendantIntervals_succ_iff]
        norm_num [idx, figure4Seq]
      · rw [mem_gridInterval_iff]
        have hlo : (idx : ℝ) / (gridMeshProd figure4Seq 1 : ℝ) = 1 / 4 := by
          norm_num [idx, figure4Seq]
        have hhi : ((idx : ℝ) + 1) / (gridMeshProd figure4Seq 1 : ℝ) = 1 / 2 := by
          norm_num [idx, figure4Seq]
        rw [hlo, hhi]
        exact ⟨hx.1, hx_half⟩
    · let idx : Fin (gridMeshProd figure4Seq 1) := ⟨2, by decide⟩
      refine ⟨gridInterval (gridMeshProd figure4Seq 1) idx, ?_, ?_⟩
      · rw [gridInterval_mem_fractalDescendantIntervals_succ_iff]
        norm_num [idx, figure4Seq]
      · rw [mem_gridInterval_iff]
        have hlo : (idx : ℝ) / (gridMeshProd figure4Seq 1 : ℝ) = 1 / 2 := by
          norm_num [idx, figure4Seq]
        have hhi : ((idx : ℝ) + 1) / (gridMeshProd figure4Seq 1 : ℝ) = 3 / 4 := by
          norm_num [idx, figure4Seq]
        rw [hlo, hhi]
        exact ⟨hx_half, hx.2⟩

/-- Level-2 red initial-segment evaluation for `figure4Seq` and `r = 1 / 4`:
`(⋃ ℐ_{1, 1 / 4}) ∩ (⋃ ℐ_{2, 1 / 4}) = [9 / 28, 12 / 28] ∪ [16 / 28, 19 / 28]`. -/
theorem figure4_level2_prefix :
    (⋃ I ∈ fractalDescendantIntervals figure4Seq (1 / 4) 1, I) ∩
      (⋃ I ∈ fractalDescendantIntervals figure4Seq (1 / 4) 2, I) =
      Set.Icc (9 / 28 : ℝ) (12 / 28) ∪ Set.Icc (16 / 28 : ℝ) (19 / 28) := by
  rw [figure4_level1_union]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_union, exists_prop]
  refine ⟨fun ⟨hx1, I, hI, hxI⟩ ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨⟨idx, rfl⟩, hdesc⟩ := hI
    have hI_mem : gridInterval (gridMeshProd figure4Seq 2) idx ∈
        fractalDescendantIntervals figure4Seq (1 / 4) 2 := ⟨⟨idx, rfl⟩, hdesc⟩
    have hrem := (gridInterval_mem_fractalDescendantIntervals_succ_iff
      (ns := figure4Seq) (1 / 4) 1 idx).mp hI_mem
    change (1 / 4 : ℝ) * 7 ≤ ((idx.1 % 7 : ℕ) : ℝ) ∧
      (((idx.1 % 7 : ℕ) : ℝ) + 1) ≤ (1 - 1 / 4) * 7 at hrem
    have hlt28 : idx.1 < 28 := idx.2
    have hr_lo : (2 : ℕ) ≤ idx.1 % 7 := by
      by_contra h; push Not at h
      have : ((idx.1 % 7 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : idx.1 % 7 ≤ 1)
      linarith [hrem.1]
    have hr_hi : idx.1 % 7 ≤ 4 := by
      by_contra h; push Not at h
      have : (6 : ℝ) ≤ ((idx.1 % 7 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : 6 ≤ idx.1 % 7 + 1)
      linarith [hrem.2]
    rw [mem_gridInterval_iff] at hxI
    change (idx.1 : ℝ) / 28 ≤ x ∧ x ≤ ((idx.1 : ℝ) + 1) / 28 at hxI
    have hq : idx.1 / 7 = 1 ∨ idx.1 / 7 = 2 := by
      have hdiv := Nat.div_add_mod idx.1 7
      by_contra hq_not
      rcases (by omega : idx.1 / 7 = 0 ∨ idx.1 / 7 = 3) with h0 | h3
      · have hle4 : (idx.1 : ℝ) ≤ 4 := by exact_mod_cast (by omega : idx.1 ≤ 4)
        linarith [hx1.1, hxI.2]
      · have hge23 : (23 : ℝ) ≤ (idx.1 : ℝ) := by exact_mod_cast (by omega : 23 ≤ idx.1)
        linarith [hx1.2, hxI.1]
    have hdiv := Nat.div_add_mod idx.1 7
    rcases hq with hq1 | hq2
    · left
      have h9 : (9 : ℝ) ≤ (idx.1 : ℝ) := by exact_mod_cast (by omega : 9 ≤ idx.1)
      have h11 : (idx.1 : ℝ) ≤ 11 := by exact_mod_cast (by omega : idx.1 ≤ 11)
      exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    · right
      have h16 : (16 : ℝ) ≤ (idx.1 : ℝ) := by exact_mod_cast (by omega : 16 ≤ idx.1)
      have h18 : (idx.1 : ℝ) ≤ 18 := by exact_mod_cast (by omega : idx.1 ≤ 18)
      exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
  · have hmem_idx : ∀ m : ℕ, (m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 16 ∨ m = 17 ∨ m = 18) →
        (m : ℝ) / 28 ≤ x → x ≤ ((m : ℝ) + 1) / 28 →
        x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧
          ∃ I ∈ fractalDescendantIntervals figure4Seq (1 / 4) 2, x ∈ I := by
      intro m hm hlo hhi
      have hm_lt : m < gridMeshProd figure4Seq 2 := by
        change m < 28; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      refine ⟨?_, gridInterval (gridMeshProd figure4Seq 2) ⟨m, hm_lt⟩, ?_, ?_⟩
      · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith
      · rw [gridInterval_mem_fractalDescendantIntervals_succ_iff]
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [figure4Seq]
      · rw [mem_gridInterval_iff]
        have hmesh : (gridMeshProd figure4Seq 2 : ℝ) = 28 := by norm_num [figure4Seq]
        change (m : ℝ) / (gridMeshProd figure4Seq 2 : ℝ) ≤ x ∧
          x ≤ ((m : ℝ) + 1) / (gridMeshProd figure4Seq 2 : ℝ)
        rw [hmesh]
        exact ⟨hlo, hhi⟩
    rcases hx with hxL | hxR
    · rcases le_total x (10 / 28 : ℝ) with h10 | h10
      · exact hmem_idx 9 (by omega) hxL.1 (by linarith)
      · rcases le_total x (11 / 28 : ℝ) with h11 | h11
        · exact hmem_idx 10 (by omega) (by linarith) (by linarith)
        · exact hmem_idx 11 (by omega) (by linarith) (by linarith [hxL.2])
    · rcases le_total x (17 / 28 : ℝ) with h17 | h17
      · exact hmem_idx 16 (by omega) hxR.1 (by linarith)
      · rcases le_total x (18 / 28 : ℝ) with h18 | h18
        · exact hmem_idx 17 (by omega) (by linarith) (by linarith)
        · exact hmem_idx 18 (by omega) (by linarith) (by linarith [hxR.2])

/-! ### 3. Clamped Grid Lookup, Subtree Nonemptiness, Hausdorff Dimension 1, and Density -/

/-- Clamped grid index `min (N - 1) ⌊x * N⌋₊` in `Fin N` (`N > 0`). -/
def clampedGridIndex (N : ℕ) (hN : 0 < N) (x : ℝ) : Fin N :=
  ⟨min (N - 1) ⌊x * (N : ℝ)⌋₊, by omega⟩

/-- Every `x ∈ [0, 1]` belongs to `gridInterval N (clampedGridIndex N hN x)`. -/
theorem mem_gridInterval_clampedGridIndex {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ∈ gridInterval N (clampedGridIndex N hN x) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases lt_or_eq_of_le hx.2 with hx_lt | rfl
  · have hlt : x * (N : ℝ) < (N : ℝ) := by nlinarith
    have hfl_lt : ⌊x * (N : ℝ)⌋₊ < N := (Nat.floor_lt (mul_nonneg hx.1 hN_pos.le)).mpr hlt
    have hmin : min (N - 1) ⌊x * (N : ℝ)⌋₊ = ⌊x * (N : ℝ)⌋₊ := min_eq_right (by omega)
    rw [mem_gridInterval_iff]
    dsimp [clampedGridIndex]
    rw [hmin]
    exact ⟨(div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg hx.1 hN_pos.le)),
      (le_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one (x * (N : ℝ))).le⟩
  · have hfl : ⌊(1 : ℝ) * (N : ℝ)⌋₊ = N := by rw [one_mul]; exact Nat.floor_natCast N
    have hmin : min (N - 1) ⌊(1 : ℝ) * (N : ℝ)⌋₊ = N - 1 := by rw [hfl]; omega
    rw [mem_gridInterval_iff]
    dsimp [clampedGridIndex]
    rw [hmin]
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
    exact ⟨(div_le_one hN_pos).mpr (by linarith), by rw [hcast, div_self hN_pos.ne']⟩

private lemma iUnion_fractalDescendantIntervals_of_nonpos {ns : ℕ → ℕ}
    (hns : ∀ i, 1 ≤ ns i) {r : ℝ} (hr : r ≤ 0) (k : ℕ) :
    (⋃ I ∈ fractalDescendantIntervals ns r k, I) = Set.Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (Set.iUnion₂_subset fun I hI ↦
    subset_Icc_of_mem_fractalDescendantIntervals hI) fun x hx ↦ ?_
  rcases k with _ | k
  · simp [hx]
  · let idx := clampedGridIndex (gridMeshProd ns (k + 1)) (gridMeshProd_pos hns (k + 1)) x
    refine Set.mem_biUnion ?_
      (mem_gridInterval_clampedGridIndex (gridMeshProd_pos hns (k + 1)) hx)
    rw [gridInterval_mem_fractalDescendantIntervals_succ_iff]
    have hmod_lt : idx.1 % ns k < ns k := Nat.mod_lt _ (hns k)
    have hmod_hi : (((idx.1 % ns k : ℕ) : ℝ) + 1) ≤ (ns k : ℝ) := by
      exact_mod_cast hmod_lt
    exact ⟨le_trans (mul_nonpos_of_nonpos_of_nonneg hr (Nat.cast_nonneg _)) (Nat.cast_nonneg _),
      hmod_hi.trans (by nlinarith [show (0 : ℝ) ≤ (ns k : ℝ) from Nat.cast_nonneg _])⟩

private lemma fractalGridSet_of_nonpos {ns : ℕ → ℕ} (hns : ∀ i, 1 ≤ ns i)
    (k₀ : ℕ) {r : ℝ} (hr : r ≤ 0) :
    fractalGridSet ns k₀ r = Set.Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (fractalGridSet_subset_Icc ns k₀ r) fun x hx ↦ ?_
  rw [mem_fractalGridSet_iff]
  intro k _
  have hmem : x ∈ ⋃ I ∈ fractalDescendantIntervals ns r k, I := by
    rw [iUnion_fractalDescendantIntervals_of_nonpos hns hr k]; exact hx
  simpa using hmem

private lemma dimH_Icc_zero_one : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
  refine Dynamics.dimH_eq_one_of_volume_ne_zero ?_
  rw [Real.volume_Icc]; simp

private lemma interior_parent_of_isDirectDescendant_pos {M n : ℕ} {r : ℝ} (hr : 0 < r)
    {idx : Fin (M * n)}
    (hdesc : IsDirectDescendant r (gridInterval M idx.divNat) (gridInterval (M * n) idx)) :
    gridInterval (M * n) idx ⊆
      Set.Ioo ((idx.divNat : ℝ) / (M : ℝ)) (((idx.divNat : ℝ) + 1) / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr idx.divNat.pos
  have hpad_pos : 0 < r * (1 / (M : ℝ)) := mul_pos hr (one_div_pos.mpr hM_pos)
  intro x hx
  have hx' := hdesc.2 hx
  rw [sInf_gridInterval, sSup_gridInterval, volume_toReal_gridInterval] at hx'
  exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

private lemma unique_gridInterval_of_mem_Ioo {M : ℕ} {q q' : Fin M} {x : ℝ}
    (hx_oo : x ∈ Set.Ioo ((q : ℝ) / (M : ℝ)) (((q : ℝ) + 1) / (M : ℝ)))
    (hx_mem : x ∈ gridInterval M q') : q' = q := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr q.pos
  rw [mem_gridInterval_iff] at hx_mem
  have h1 : (q' : ℝ) < (q : ℝ) + 1 := by
    have := hx_mem.1.trans_lt hx_oo.2
    exact (div_lt_div_iff_of_pos_right hM_pos).mp this
  have h2 : (q : ℝ) < (q' : ℝ) + 1 := by
    have := hx_oo.1.trans_le hx_mem.2
    exact (div_lt_div_iff_of_pos_right hM_pos).mp this
  have hn1 : q'.1 < q.1 + 1 := by exact_mod_cast h1
  have hn2 : q.1 < q'.1 + 1 := by exact_mod_cast h2
  exact Fin.ext (by omega)

private lemma exists_ancestor_chain_of_mem_fractalGridSet_pos {ns : ℕ → ℕ} {k₀ K : ℕ} {r x : ℝ}
    (hk₀ : 1 ≤ k₀) (hK : k₀ ≤ K) (hr : 0 < r) (hx : x ∈ fractalGridSet ns k₀ r) :
    ∃ q : Fin (gridMeshProd ns K),
      x ∈ gridInterval (gridMeshProd ns K) q ∧
      gridInterval (gridMeshProd ns K) q ∈ fractalDescendantIntervals ns r K ∧
      ∀ k, k₀ ≤ k → k ≤ K →
        ∃ qk : Fin (gridMeshProd ns k),
          gridInterval (gridMeshProd ns K) q ⊆ gridInterval (gridMeshProd ns k) qk ∧
          gridInterval (gridMeshProd ns k) qk ∈ fractalDescendantIntervals ns r k := by
  induction K, hK using Nat.le_induction with
  | base =>
    obtain ⟨I, hI, hxI⟩ := mem_fractalGridSet_iff.mp hx k₀ le_rfl
    obtain ⟨k₀', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₀ ≠ 0)
    obtain ⟨⟨q, rfl⟩, hdesc⟩ := hI
    have hI_mem : gridInterval (gridMeshProd ns (k₀' + 1)) q ∈
        fractalDescendantIntervals ns r (k₀' + 1) := ⟨⟨q, rfl⟩, hdesc⟩
    refine ⟨q, hxI, hI_mem, fun k hk1 hk2 ↦ ?_⟩
    obtain rfl : k = k₀' + 1 := by omega
    exact ⟨q, Subset.rfl, hI_mem⟩
  | succ m hm ih =>
    obtain ⟨qm, hxm, hIm, hchain⟩ := ih
    obtain ⟨I', hI', hxI'⟩ := mem_fractalGridSet_iff.mp hx (m + 1) (by omega)
    obtain ⟨⟨qsucc, rfl⟩, hdesc'⟩ := hI'
    have hI'_mem : gridInterval (gridMeshProd ns (m + 1)) qsucc ∈
        fractalDescendantIntervals ns r (m + 1) := ⟨⟨qsucc, rfl⟩, hdesc'⟩
    let qsucc' : Fin (gridMeshProd ns m * ns m) := qsucc
    have hdesc_succ : IsDirectDescendant r
        (gridInterval (gridMeshProd ns m) qsucc'.divNat)
        (gridInterval (gridMeshProd ns (m + 1)) qsucc) := by
      change IsDirectDescendant r
        (gridInterval (gridMeshProd ns m) qsucc'.divNat)
        (gridInterval (gridMeshProd ns m * ns m) qsucc')
      rw [isDirectDescendant_gridInterval_iff]
      simpa [Fin.modNat, qsucc'] using
        (gridInterval_mem_fractalDescendantIntervals_succ_iff r m qsucc).mp hI'_mem
    have hx_oo := interior_parent_of_isDirectDescendant_pos hr hdesc_succ hxI'
    have hqm_eq : qm = qsucc'.divNat := unique_gridInterval_of_mem_Ioo hx_oo hxm
    refine ⟨qsucc, hxI', hI'_mem, fun k hk1 hk2 ↦ ?_⟩
    rcases lt_or_eq_of_le hk2 with hlt | rfl
    · obtain ⟨qk, hsubk, hIk⟩ := hchain k hk1 (Nat.lt_succ_iff.mp hlt)
      refine ⟨qk, (gridInterval_mul_subset_divNat qsucc').trans ?_, hIk⟩
      rwa [← hqm_eq]
    · exact ⟨qsucc, Subset.rfl, hI'_mem⟩

private def evenValidCount (n : ℕ) (r : ℝ) : ℕ :=
  (⌊(1 - r) * (n : ℝ)⌋₊ - ⌈r * (n : ℝ)⌉₊) / 2

private lemma evenValidCount_bounds {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    (hbig : 6 ≤ (1 - 2 * r) * (n : ℝ)) :
    2 ≤ evenValidCount n r ∧
      ((1 - 2 * r) / 4) * (n : ℝ) ≤ (evenValidCount n r : ℝ) ∧
      ∀ i : Fin (evenValidCount n r),
        ⌈r * (n : ℝ)⌉₊ + 2 * i.1 < n ∧
        r * (n : ℝ) ≤ ((⌈r * (n : ℝ)⌉₊ + 2 * i.1 : ℕ) : ℝ) ∧
        (((⌈r * (n : ℝ)⌉₊ + 2 * i.1 : ℕ) : ℝ) + 1) ≤ (1 - r) * (n : ℝ) := by
  let a := ⌈r * (n : ℝ)⌉₊
  let b := ⌊(1 - r) * (n : ℝ)⌋₊
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ha_lt : (a : ℝ) < r * (n : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg hr0.le hn_nonneg)
  have hb_gt : (1 - r) * (n : ℝ) - 1 < (b : ℝ) := Nat.sub_one_lt_floor ((1 - r) * (n : ℝ))
  have hdiff_real : (1 - 2 * r) * (n : ℝ) - 2 < (b : ℝ) - (a : ℝ) := by linarith
  have h4_lt : (4 : ℝ) < (b : ℝ) - (a : ℝ) := by linarith
  have ha5_le_b : a + 5 ≤ b := by
    have : ((a + 4 : ℕ) : ℝ) < (b : ℝ) := by push_cast; linarith
    have hlt : a + 4 < b := by exact_mod_cast this
    omega
  have hd_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (by omega : a ≤ b)
  let m := (b - a) / 2
  have hm_ge2 : 2 ≤ m := by omega
  have h2m1 : b - a ≤ 2 * m + 1 := by omega
  have hm_real : ((1 - 2 * r) / 4) * (n : ℝ) ≤ (m : ℝ) := by
    have hcast : ((b - a : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast h2m1
    rw [hd_cast] at hcast
    push_cast at hcast
    linarith
  have hb_le_n : b ≤ n := by
    refine Nat.floor_le_of_le ?_
    nlinarith
  refine ⟨hm_ge2, hm_real, fun i ↦ ?_⟩
  have hi_lt_b : a + 2 * i.1 < b := by
    have hi : i.1 < m := i.2
    omega
  refine ⟨lt_of_lt_of_le hi_lt_b hb_le_n, ?_, ?_⟩
  · have ha_ge : r * (n : ℝ) ≤ (a : ℝ) := Nat.le_ceil (r * (n : ℝ))
    have hle : (a : ℝ) ≤ ((a + 2 * i.1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a (2 * i.1)
    exact ha_ge.trans hle
  · have hb_le : (b : ℝ) ≤ (1 - r) * (n : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) hn_nonneg)
    have hle : ((a + 2 * i.1 : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
      have : a + 2 * i.1 + 1 ≤ b := by omega
      exact_mod_cast this
    exact hle.trans hb_le

private def prunedTreeIdx (ns : ℕ → ℕ) (r : ℝ) (K₁ : ℕ)
    (q₀ : Fin (gridMeshProd ns K₁))
    (hvalid : ∀ t (i : Fin (evenValidCount (ns (K₁ + t)) r)),
      ⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * i.1 < ns (K₁ + t)) :
    ∀ t : ℕ, (∀ j : ℕ, Fin (evenValidCount (ns (K₁ + j)) r)) →
      Fin (gridMeshProd ns (K₁ + t))
  | 0, _ => q₀
  | t + 1, ω =>
      (finProdFinEquiv (prunedTreeIdx ns r K₁ q₀ hvalid t ω,
        ⟨⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω t).1, hvalid t (ω t)⟩)).cast
        (by rw [← Nat.add_assoc, gridMeshProd_succ])

private lemma prunedTreeIdx_congr (ns : ℕ → ℕ) (r : ℝ) (K₁ : ℕ)
    (q₀ : Fin (gridMeshProd ns K₁))
    (hvalid : ∀ t (i : Fin (evenValidCount (ns (K₁ + t)) r)),
      ⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * i.1 < ns (K₁ + t)) :
    ∀ t ω ω', (∀ j < t, ω j = ω' j) →
      prunedTreeIdx ns r K₁ q₀ hvalid t ω = prunedTreeIdx ns r K₁ q₀ hvalid t ω'
  | 0, _, _, _ => rfl
  | t + 1, ω, ω', h => by
      have ih := prunedTreeIdx_congr ns r K₁ q₀ hvalid t ω ω'
        (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
      have ht := h t (Nat.lt_succ_self t)
      apply Fin.ext
      change ⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω t).1 +
          ns (K₁ + t) * (prunedTreeIdx ns r K₁ q₀ hvalid t ω).1 =
        ⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω' t).1 +
          ns (K₁ + t) * (prunedTreeIdx ns r K₁ q₀ hvalid t ω').1
      rw [ih, ht]

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Hausdorff dimension of nonempty fractal grid sets**: if `ns` is strictly increasing with
`1 ≤ ns 0`, `r < 1 / 2`, and `fractalGridSet ns k₀ r` is nonempty, then
`dimH (fractalGridSet ns k₀ r) = 1`. -/
theorem dimH_fractalGridSet_eq_one {ns : ℕ → ℕ} (hns_mono : StrictMono ns) (hns0 : 1 ≤ ns 0)
    (k₀ : ℕ) {r : ℝ} (hr : r < 1 / 2) (hne : (fractalGridSet ns k₀ r).Nonempty) :
    dimH (fractalGridSet ns k₀ r) = 1 := by
  have hns : ∀ i, 1 ≤ ns i := fun i ↦ by have := strictMono_add_one_le hns_mono hns0 i; omega
  rcases le_or_gt r 0 with hr0 | hr_pos
  · rw [fractalGridSet_of_nonpos hns k₀ hr0, dimH_Icc_zero_one]
  · refine le_antisymm (Dynamics.dimH_le_one _) ?_
    let K₀ := max k₀ 1
    have hK₀_ge1 : 1 ≤ K₀ := le_max_right k₀ 1
    have heq_K₀ : fractalGridSet ns k₀ r = fractalGridSet ns K₀ r := by
      rcases k₀ with _ | k₀'
      · exact fractalGridSet_zero_eq_one ns r
      · simp [K₀]
    rw [heq_K₀] at hne ⊢
    obtain ⟨x₀, hx₀⟩ := hne
    have h12r_pos : 0 < 1 - 2 * r := by linarith
    let K₁ := max K₀ (⌈6 / (1 - 2 * r)⌉₊ + 1)
    have hK₁_ge : K₀ ≤ K₁ := le_max_left _ _
    have hbig : ∀ t : ℕ, 6 ≤ (1 - 2 * r) * (ns (K₁ + t) : ℝ) := fun t ↦ by
      have h1 : ⌈6 / (1 - 2 * r)⌉₊ ≤ K₁ + t :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (Nat.le_add_right K₁ t))
      have h2 : K₁ + t ≤ ns (K₁ + t) := by
        have := strictMono_add_one_le hns_mono hns0 (K₁ + t); omega
      have hcast : 6 / (1 - 2 * r) ≤ (ns (K₁ + t) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast h1.trans h2)
      have := (div_le_iff₀ h12r_pos).mp hcast
      linarith
    obtain ⟨q₀, _, hq₀_desc, hq₀_chain⟩ :=
      exists_ancestor_chain_of_mem_fractalGridSet_pos hK₀_ge1 hK₁_ge hr_pos hx₀
    let m : ℕ → ℕ := fun t ↦ evenValidCount (ns (K₁ + t)) r
    have hm_spec := fun t ↦ evenValidCount_bounds hr_pos hr (hbig t)
    have hm_ge2 : ∀ t, 2 ≤ m t := fun t ↦ (hm_spec t).1
    have hvalid : ∀ t (i : Fin (m t)), ⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * i.1 < ns (K₁ + t) :=
      fun t i ↦ ((hm_spec t).2.2 i).1
    let idxOf := prunedTreeIdx ns r K₁ q₀ hvalid
    let a : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ :=
      fun t ω ↦ (idxOf t ω : ℝ) / (gridMeshProd ns (K₁ + t) : ℝ)
    let b : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ :=
      fun t ω ↦ ((idxOf t ω : ℝ) + 1) / (gridMeshProd ns (K₁ + t) : ℝ)
    let ε : ℕ → ℝ := fun t ↦ 1 / (gridMeshProd ns (K₁ + t + 1) : ℝ)
    have hle : ∀ t ω, a t ω ≤ b t ω := fun t ω ↦ left_le_right_gridInterval _ (idxOf t ω)
    have hstep_sub : ∀ t ω, Set.Icc (a (t + 1) ω) (b (t + 1) ω) ⊆ Set.Icc (a t ω) (b t ω) :=
      fun t ω ↦ by
        let qnext : Fin (gridMeshProd ns (K₁ + t) * ns (K₁ + t)) :=
          finProdFinEquiv (idxOf t ω,
            ⟨⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω t).1, hvalid t (ω t)⟩)
        have hdiv : qnext.divNat = idxOf t ω :=
          congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
        have hcast : (idxOf (t + 1) ω).1 = qnext.1 := rfl
        have hmesh : gridMeshProd ns (K₁ + (t + 1)) = gridMeshProd ns (K₁ + t) * ns (K₁ + t) := by
          rw [← Nat.add_assoc, gridMeshProd_succ]
        have hsub := gridInterval_mul_subset_divNat qnext
        rw [hdiv] at hsub
        simpa [a, b, gridInterval_def, hmesh, hcast] using hsub
    have ha_mono : ∀ t ω, a t ω ≤ a (t + 1) ω := fun t ω ↦
      (hstep_sub t ω ⟨le_rfl, hle (t + 1) ω⟩).1
    have hb_anti : ∀ t ω, b (t + 1) ω ≤ b t ω := fun t ω ↦
      (hstep_sub t ω ⟨hle (t + 1) ω, le_rfl⟩).2
    have ha_dep : ∀ t ω ω', (∀ j < t, ω j = ω' j) → a t ω = a t ω' := fun t ω ω' h ↦ by
      simp only [a, idxOf, prunedTreeIdx_congr ns r K₁ q₀ hvalid t ω ω' h]
    have hb_dep : ∀ t ω ω', (∀ j < t, ω j = ω' j) → b t ω = b t ω' := fun t ω ω' h ↦ by
      simp only [b, idxOf, prunedTreeIdx_congr ns r K₁ q₀ hvalid t ω ω' h]
    have hε_pos : ∀ t, 0 < ε t := fun t ↦
      one_div_pos.mpr (Nat.cast_pos.mpr (gridMeshProd_pos hns (K₁ + t + 1)))
    have hε_anti : ∀ t, ε (t + 1) ≤ ε t := fun t ↦
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (gridMeshProd_pos hns (K₁ + t + 1)))
        (by exact_mod_cast gridMeshProd_mono hns (by omega : K₁ + t + 1 ≤ K₁ + (t + 1) + 1))
    have hsep : ∀ t ω ω', (∀ j < t, ω j = ω' j) → ω t ≠ ω' t →
        ∀ x ∈ Set.Icc (a (t + 1) ω) (b (t + 1) ω),
        ∀ y ∈ Set.Icc (a (t + 1) ω') (b (t + 1) ω'), ε t ≤ |x - y| := by
      intro t ω ω' hpre hne x hx y hy
      have hp_eq : idxOf t ω = idxOf t ω' := prunedTreeIdx_congr ns r K₁ q₀ hvalid t ω ω' hpre
      have hN_pos : (0 : ℝ) < (gridMeshProd ns (K₁ + (t + 1)) : ℝ) :=
        Nat.cast_pos.mpr (gridMeshProd_pos hns (K₁ + (t + 1)))
      have hN_eq : gridMeshProd ns (K₁ + (t + 1)) = gridMeshProd ns (K₁ + t + 1) := by
        rw [Nat.add_assoc]
      have hval_ω : (idxOf (t + 1) ω).1 =
          ⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω t).1 + ns (K₁ + t) * (idxOf t ω).1 := rfl
      have hval_ω' : (idxOf (t + 1) ω').1 =
          ⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω' t).1 + ns (K₁ + t) * (idxOf t ω).1 := by
        change ⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω' t).1 + ns (K₁ + t) * (idxOf t ω').1 = _
        rw [hp_eq]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hidx_gap : (idxOf (t + 1) ω).1 + 2 ≤ (idxOf (t + 1) ω').1 := by omega
        have hcast : (idxOf (t + 1) ω : ℝ) + 2 ≤ (idxOf (t + 1) ω' : ℝ) := by
          exact_mod_cast hidx_gap
        have hbx : b (t + 1) ω + ε t ≤ a (t + 1) ω' := by
          dsimp [a, b, ε]
          rw [← gridMeshProd_succ, ← hN_eq, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
        have hxy : ε t ≤ y - x := by linarith [hx.2, hy.1]
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hε_pos t])]
        exact hxy
      · have hidx_gap : (idxOf (t + 1) ω').1 + 2 ≤ (idxOf (t + 1) ω).1 := by omega
        have hcast : (idxOf (t + 1) ω' : ℝ) + 2 ≤ (idxOf (t + 1) ω : ℝ) := by
          exact_mod_cast hidx_gap
        have hby : b (t + 1) ω' + ε t ≤ a (t + 1) ω := by
          dsimp [a, b, ε]
          rw [← gridMeshProd_succ, ← hN_eq, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
        have hyx : ε t ≤ x - y := by linarith [hy.2, hx.1]
        rw [abs_of_nonneg (by linarith [hε_pos t])]
        exact hyx
    have hmem : ∀ ω x, (∀ t, x ∈ Set.Icc (a t ω) (b t ω)) → x ∈ fractalGridSet ns K₀ r := by
      intro ω x hx_all
      rw [mem_fractalGridSet_iff]
      intro k hk
      rcases le_or_gt k K₁ with hk_le | hk_gt
      · obtain ⟨qk, hsubk, hIk⟩ := hq₀_chain k hk hk_le
        exact ⟨gridInterval (gridMeshProd ns k) qk, hIk, hsubk (hx_all 0)⟩
      · let t := k - K₁ - 1
        have hk_eq : k = K₁ + t + 1 := by omega
        rw [hk_eq]
        let qnext : Fin (gridMeshProd ns (K₁ + t + 1)) :=
          (idxOf (t + 1) ω).cast (by rw [Nat.add_assoc])
        refine ⟨gridInterval (gridMeshProd ns (K₁ + t + 1)) qnext, ?_, ?_⟩
        · rw [gridInterval_mem_fractalDescendantIntervals_succ_iff]
          have hmod : qnext.1 % ns (K₁ + t) = ⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω t).1 := by
            let qprod : Fin (gridMeshProd ns (K₁ + t) * ns (K₁ + t)) :=
              finProdFinEquiv (idxOf t ω,
                ⟨⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω t).1, hvalid t (ω t)⟩)
            have hq_eq : qnext.1 = qprod.1 := rfl
            have hmod_eq : qprod.modNat =
                ⟨⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω t).1, hvalid t (ω t)⟩ :=
              congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _)
            change qnext.1 % ns (K₁ + t) = _
            rw [hq_eq]
            exact congrArg Fin.val hmod_eq
          rw [hmod]
          exact ⟨((hm_spec t).2.2 (ω t)).2.1, ((hm_spec t).2.2 (ω t)).2.2⟩
        · have hmem_t1 := hx_all (t + 1)
          have hN_eq : gridMeshProd ns (K₁ + t + 1) = gridMeshProd ns (K₁ + (t + 1)) := by
            rw [Nat.add_assoc]
          have hq_val : qnext.1 = (idxOf (t + 1) ω).1 := rfl
          rw [mem_gridInterval_iff, hq_val, hN_eq]
          exact hmem_t1
    refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    rcases eq_zero_or_pos x with rfl | hx_pos
    · exact bot_le
    · have hx_ne_top : x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
      let s := x.toReal
      have hs_pos : 0 < s := ENNReal.toReal_pos hx_pos.ne' hx_ne_top
      have hs_lt1 : s < 1 := by
        have := (ENNReal.toReal_lt_toReal hx_ne_top ENNReal.one_ne_top).mpr hx
        simpa [s] using this
      have hs1_pos : 0 < 1 - s := sub_pos.mpr hs_lt1
      let c := (1 - 2 * r) / 4
      have hc_pos : 0 < c := by dsimp [c]; linarith
      let target := (2 / c) ^ (1 / (1 - s))
      let J := ⌈target⌉₊ + 1
      have hfactor_ge2 : ∀ j ≥ J, 2 ≤ c * (ns (K₁ + j) : ℝ) ^ (1 - s) := fun j hj ↦ by
        have hj_ge : target ≤ (ns (K₁ + j) : ℝ) := by
          have h1 : ⌈target⌉₊ ≤ ns (K₁ + j) := by
            have := strictMono_add_one_le hns_mono hns0 (K₁ + j); omega
          exact (Nat.le_ceil target).trans (by exact_mod_cast h1)
        have hrpow := Real.rpow_le_rpow (by positivity : 0 ≤ target) hj_ge hs1_pos.le
        rw [← Real.rpow_mul (by positivity : 0 ≤ 2 / c),
          one_div_mul_cancel hs1_pos.ne', Real.rpow_one] at hrpow
        exact (div_le_iff₀' hc_pos).mp hrpow
      let f_term : ℕ → ℝ := fun j ↦ c * (ns (K₁ + j) : ℝ) ^ (1 - s)
      have hf_pos : ∀ j, 0 < f_term j := fun j ↦
        mul_pos hc_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hns (K₁ + j))) _)
      let P₀ := (c ^ s / (gridMeshProd ns K₁ : ℝ) ^ s) * ∏ j ∈ Finset.range J, f_term j
      have hP₀_pos : 0 < P₀ := mul_pos
        (div_pos (Real.rpow_pos_of_pos hc_pos s)
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (gridMeshProd_pos hns K₁)) s))
        (Finset.prod_pos fun j _ ↦ hf_pos j)
      have hev : ∀ᶠ t : ℕ in atTop,
          (1 : ℝ) ≤ (∏ j ∈ Finset.range t, (m j : ℝ)) * ((m t : ℝ) * ε t) ^ s := by
        have hpow_tend : Tendsto (fun t : ℕ ↦ P₀ * (2 : ℝ) ^ (t - J)) atTop atTop := by
          have hshift : Tendsto (fun t : ℕ ↦ P₀ * (2 : ℝ) ^ t) atTop atTop :=
            Tendsto.const_mul_atTop hP₀_pos (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
          refine tendsto_atTop_atTop.mpr fun B ↦ ?_
          obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hshift B
          refine ⟨M + J, fun t ht ↦ hM (t - J) (by omega)⟩
        filter_upwards [eventually_ge_atTop J, hpow_tend.eventually_ge_atTop 1] with t htJ ht1
        have hprod_m : (∏ j ∈ Finset.range t, c * (ns (K₁ + j) : ℝ)) ≤
            ∏ j ∈ Finset.range t, (m j : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ (hm_spec j).2.1
        have hme_ge : c / (gridMeshProd ns (K₁ + t) : ℝ) ≤ (m t : ℝ) * ε t := by
          have hN_pos : (0 : ℝ) < (gridMeshProd ns (K₁ + t) : ℝ) :=
            Nat.cast_pos.mpr (gridMeshProd_pos hns (K₁ + t))
          have hn_pos : (0 : ℝ) < (ns (K₁ + t) : ℝ) := Nat.cast_pos.mpr (hns (K₁ + t))
          have hε_eq : ε t = 1 / ((gridMeshProd ns (K₁ + t) : ℝ) * (ns (K₁ + t) : ℝ)) := by
            change 1 / (gridMeshProd ns (K₁ + t + 1) : ℝ) = _
            rw [gridMeshProd_succ, Nat.cast_mul]
          calc
            c / (gridMeshProd ns (K₁ + t) : ℝ) =
                (c * (ns (K₁ + t) : ℝ)) /
                  ((gridMeshProd ns (K₁ + t) : ℝ) * (ns (K₁ + t) : ℝ)) := by
              field_simp [hN_pos.ne', hn_pos.ne']
            _ ≤ (m t : ℝ) * ε t := by
              rw [hε_eq, mul_one_div]
              exact div_le_div_of_nonneg_right (hm_spec t).2.1 (by positivity)
        have hrpow_ge : c ^ s / (gridMeshProd ns (K₁ + t) : ℝ) ^ s ≤ ((m t : ℝ) * ε t) ^ s := by
          have hN_pos : (0 : ℝ) < (gridMeshProd ns (K₁ + t) : ℝ) :=
            Nat.cast_pos.mpr (gridMeshProd_pos hns (K₁ + t))
          rw [← Real.div_rpow hc_pos.le hN_pos.le]
          exact Real.rpow_le_rpow (by positivity) hme_ge hs_pos.le
        have halg : (∏ j ∈ Finset.range t, c * (ns (K₁ + j) : ℝ)) *
            (c ^ s / (gridMeshProd ns (K₁ + t) : ℝ) ^ s) =
            (c ^ s / (gridMeshProd ns K₁ : ℝ) ^ s) * ∏ j ∈ Finset.range t, f_term j := by
          have hN_split : (gridMeshProd ns (K₁ + t) : ℝ) ^ s =
              (gridMeshProd ns K₁ : ℝ) ^ s * ∏ j ∈ Finset.range t, (ns (K₁ + j) : ℝ) ^ s := by
            rw [gridMeshProd_add, Nat.cast_mul, Nat.cast_prod,
              Real.mul_rpow (Nat.cast_nonneg _)
                (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),
              finset_prod_rpow_nonneg _ _ _ (fun _ _ ↦ Nat.cast_nonneg _)]
          have hterm_eq : ∀ j ∈ Finset.range t,
              c * (ns (K₁ + j) : ℝ) * ((ns (K₁ + j) : ℝ) ^ s)⁻¹ = f_term j := fun j _ ↦ by
            have hn_pos : (0 : ℝ) < (ns (K₁ + j) : ℝ) := Nat.cast_pos.mpr (hns (K₁ + j))
            dsimp [f_term]
            rw [← div_eq_mul_inv, mul_div_assoc, Real.rpow_sub hn_pos, Real.rpow_one]
          rw [hN_split, div_mul_eq_div_div, div_eq_mul_inv, ← Finset.prod_inv_distrib]
          calc
            (∏ j ∈ Finset.range t, c * (ns (K₁ + j) : ℝ)) *
                (c ^ s / (gridMeshProd ns K₁ : ℝ) ^ s *
                  ∏ x ∈ Finset.range t, ((ns (K₁ + x) : ℝ) ^ s)⁻¹) =
                (c ^ s / (gridMeshProd ns K₁ : ℝ) ^ s) *
                  ((∏ j ∈ Finset.range t, c * (ns (K₁ + j) : ℝ)) *
                    ∏ x ∈ Finset.range t, ((ns (K₁ + x) : ℝ) ^ s)⁻¹) := by ring
            _ = (c ^ s / (gridMeshProd ns K₁ : ℝ) ^ s) * ∏ j ∈ Finset.range t, f_term j := by
              rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hterm_eq]
        have hsplit_prod : P₀ * (2 : ℝ) ^ (t - J) ≤
            (c ^ s / (gridMeshProd ns K₁ : ℝ) ^ s) * ∏ j ∈ Finset.range t, f_term j := by
          have hrange_split : ∏ j ∈ Finset.range t, f_term j =
              (∏ j ∈ Finset.range J, f_term j) * ∏ j ∈ Finset.Ico J t, f_term j := by
            rw [← Finset.prod_range_mul_prod_Ico _ htJ]
          have htail : (2 : ℝ) ^ (t - J) ≤ ∏ j ∈ Finset.Ico J t, f_term j := by
            calc
              (2 : ℝ) ^ (t - J) = ∏ _j ∈ Finset.Ico J t, (2 : ℝ) := by
                rw [Finset.prod_const, Nat.card_Ico]
              _ ≤ ∏ j ∈ Finset.Ico J t, f_term j :=
                Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j hj ↦
                  hfactor_ge2 j (Finset.mem_Ico.mp hj).1
          rw [hrange_split, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left htail hP₀_pos.le
        calc
          (1 : ℝ) ≤ P₀ * (2 : ℝ) ^ (t - J) := ht1
          _ ≤ (∏ j ∈ Finset.range t, c * (ns (K₁ + j) : ℝ)) *
                (c ^ s / (gridMeshProd ns (K₁ + t) : ℝ) ^ s) := by
              rw [halg]; exact hsplit_prod
          _ ≤ (∏ j ∈ Finset.range t, (m j : ℝ)) * ((m t : ℝ) * ε t) ^ s :=
            mul_le_mul hprod_m hrpow_ge (by positivity)
              (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      have hdim := MeasureTheory.ofReal_le_dimH_of_cantor_tree_gaps hm_ge2 hle ha_mono hb_anti
        ha_dep hb_dep hε_pos hε_anti hsep hmem hev
      rwa [ENNReal.ofReal_toReal hx_ne_top] at hdim

/-- Every level-`(k₀ - 1)` grid interval intersects `fractalGridSet ns k₀ r` once `k₀` is large
enough that `(1 - 2 * r) * ns (k₀ - 1) ≥ 6`. -/
theorem exists_mem_inter_fractalGridSet_of_ge {ns : ℕ → ℕ} (hns_mono : StrictMono ns)
    (hns0 : 1 ≤ ns 0) {r : ℝ} (hr : r < 1 / 2) :
    ∃ K_min ≥ 1, ∀ k₀ ≥ K_min, ∀ q : Fin (gridMeshProd ns (k₀ - 1)),
      (gridInterval (gridMeshProd ns (k₀ - 1)) q ∩ fractalGridSet ns k₀ r).Nonempty := by
  have hns : ∀ i, 1 ≤ ns i := fun i ↦ by have := strictMono_add_one_le hns_mono hns0 i; omega
  rcases le_or_gt r 0 with hr0 | hr_pos
  · refine ⟨1, le_rfl, fun k₀ _ q ↦ ?_⟩
    rw [fractalGridSet_of_nonpos hns k₀ hr0,
      Set.inter_eq_left.mpr (gridInterval_subset_Icc_zero_one _ q)]
    exact gridInterval_nonempty _ q
  · have h12r_pos : 0 < 1 - 2 * r := by linarith
    let K_min := ⌈6 / (1 - 2 * r)⌉₊ + 2
    refine ⟨K_min, by omega, fun k₀ hk₀ q ↦ ?_⟩
    let K₁ := k₀ - 1
    have hk₀_eq : k₀ = K₁ + 1 := by omega
    have hbig : ∀ t : ℕ, 6 ≤ (1 - 2 * r) * (ns (K₁ + t) : ℝ) := fun t ↦ by
      have h1 : ⌈6 / (1 - 2 * r)⌉₊ ≤ K₁ + t := by omega
      have h2 : K₁ + t ≤ ns (K₁ + t) := by
        have := strictMono_add_one_le hns_mono hns0 (K₁ + t); omega
      have hcast : 6 / (1 - 2 * r) ≤ (ns (K₁ + t) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast h1.trans h2)
      have := (div_le_iff₀ h12r_pos).mp hcast
      linarith
    have hm_spec := fun t ↦ evenValidCount_bounds hr_pos hr (hbig t)
    have hvalid : ∀ t (i : Fin (evenValidCount (ns (K₁ + t)) r)),
        ⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * i.1 < ns (K₁ + t) :=
      fun t i ↦ ((hm_spec t).2.2 i).1
    let ω₀ : ∀ j : ℕ, Fin (evenValidCount (ns (K₁ + j)) r) :=
      fun j ↦ ⟨0, lt_of_lt_of_le (by norm_num) (hm_spec j).1⟩
    let idxOf := fun t ↦ prunedTreeIdx ns r K₁ q hvalid t ω₀
    let a : ℕ → ℝ := fun t ↦ (idxOf t : ℝ) / (gridMeshProd ns (K₁ + t) : ℝ)
    let b : ℕ → ℝ := fun t ↦ ((idxOf t : ℝ) + 1) / (gridMeshProd ns (K₁ + t) : ℝ)
    have hle : ∀ t, a t ≤ b t := fun t ↦ left_le_right_gridInterval _ (idxOf t)
    have hstep : ∀ t, Set.Icc (a (t + 1)) (b (t + 1)) ⊆ Set.Icc (a t) (b t) := fun t ↦ by
      let qnext : Fin (gridMeshProd ns (K₁ + t) * ns (K₁ + t)) :=
        finProdFinEquiv (idxOf t, ⟨⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω₀ t).1, hvalid t (ω₀ t)⟩)
      have hdiv : qnext.divNat = idxOf t :=
        congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
      have hcast : (idxOf (t + 1)).1 = qnext.1 := rfl
      have hmesh : gridMeshProd ns (K₁ + (t + 1)) = gridMeshProd ns (K₁ + t) * ns (K₁ + t) := by
        rw [← Nat.add_assoc, gridMeshProd_succ]
      have hsub := gridInterval_mul_subset_divNat qnext
      rw [hdiv] at hsub
      simpa [a, b, gridInterval_def, hmesh, hcast] using hsub
    have ha_mono : ∀ t, a t ≤ a (t + 1) := fun t ↦ (hstep t ⟨le_rfl, hle (t + 1)⟩).1
    have hb_anti : ∀ t, b (t + 1) ≤ b t := fun t ↦ (hstep t ⟨hle (t + 1), le_rfl⟩).2
    let x := ⨆ t, a t
    have hx_mem : ∀ t, x ∈ Set.Icc (a t) (b t) :=
      Dynamics.iSup_mem_Icc_of_nested hle ha_mono hb_anti
    refine ⟨x, hx_mem 0, ?_⟩
    rw [mem_fractalGridSet_iff]
    intro k hk
    let t := k - k₀
    have hk_eq : k = K₁ + t + 1 := by omega
    rw [hk_eq]
    let qnext : Fin (gridMeshProd ns (K₁ + t + 1)) :=
      (idxOf (t + 1)).cast (by rw [Nat.add_assoc])
    refine ⟨gridInterval (gridMeshProd ns (K₁ + t + 1)) qnext, ?_, ?_⟩
    · rw [gridInterval_mem_fractalDescendantIntervals_succ_iff]
      have hmod : qnext.1 % ns (K₁ + t) = ⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω₀ t).1 := by
        let qprod : Fin (gridMeshProd ns (K₁ + t) * ns (K₁ + t)) :=
          finProdFinEquiv (idxOf t, ⟨⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω₀ t).1, hvalid t (ω₀ t)⟩)
        have hq_eq : qnext.1 = qprod.1 := rfl
        have hmod_eq : qprod.modNat =
            ⟨⌈r * (ns (K₁ + t) : ℝ)⌉₊ + 2 * (ω₀ t).1, hvalid t (ω₀ t)⟩ :=
          congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _)
        change qnext.1 % ns (K₁ + t) = _
        rw [hq_eq]
        exact congrArg Fin.val hmod_eq
      rw [hmod]
      exact ⟨((hm_spec t).2.2 (ω₀ t)).2.1, ((hm_spec t).2.2 (ω₀ t)).2.2⟩
    · have hmem_t1 := hx_mem (t + 1)
      have hN_eq : gridMeshProd ns (K₁ + t + 1) = gridMeshProd ns (K₁ + (t + 1)) := by
        rw [Nat.add_assoc]
      have hq_val : qnext.1 = (idxOf (t + 1)).1 := rfl
      rw [mem_gridInterval_iff, hq_val, hN_eq]
      exact hmem_t1

/-- Concrete evaluation on `figure4Seq`: `fractalGridSet figure4Seq 1 (1 / 4)` is nonempty and has
Hausdorff dimension `1`. -/
theorem figure4_nonempty_and_dimH_eq_one :
    (fractalGridSet figure4Seq 1 (1 / 4)).Nonempty ∧
      dimH (fractalGridSet figure4Seq 1 (1 / 4)) = 1 := by
  have hne : (fractalGridSet figure4Seq 1 (1 / 4)).Nonempty := by
    have hvalid : ∀ t : ℕ, figure4Seq t / 2 < figure4Seq t ∧
        (1 / 4 : ℝ) * (figure4Seq t : ℝ) ≤ ((figure4Seq t / 2 : ℕ) : ℝ) ∧
        (((figure4Seq t / 2 : ℕ) : ℝ) + 1) ≤ (1 - 1 / 4 : ℝ) * (figure4Seq t : ℝ) := fun t ↦ by
      have hn4 : 4 ≤ figure4Seq t := by dsimp [figure4Seq]; omega
      refine ⟨by omega, ?_, ?_⟩
      · have : figure4Seq t ≤ 4 * (figure4Seq t / 2) := by omega
        have hcast : (figure4Seq t : ℝ) ≤ 4 * ((figure4Seq t / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      · have : 4 * (figure4Seq t / 2 + 1) ≤ 3 * figure4Seq t := by omega
        have hcast : 4 * (((figure4Seq t / 2 : ℕ) : ℝ) + 1) ≤ 3 * (figure4Seq t : ℝ) := by
          exact_mod_cast this
        linarith
    let idxOf : ∀ t : ℕ, Fin (gridMeshProd figure4Seq t) :=
      Nat.rec ⟨0, by decide⟩ fun t q ↦
        finProdFinEquiv (q, ⟨figure4Seq t / 2, (hvalid t).1⟩)
    let a : ℕ → ℝ := fun t ↦ ((idxOf t).1 : ℝ) / (gridMeshProd figure4Seq t : ℝ)
    let b : ℕ → ℝ := fun t ↦ (((idxOf t).1 : ℝ) + 1) / (gridMeshProd figure4Seq t : ℝ)
    have hle : ∀ t, a t ≤ b t := fun t ↦ left_le_right_gridInterval _ (idxOf t)
    have hstep : ∀ t, Set.Icc (a (t + 1)) (b (t + 1)) ⊆ Set.Icc (a t) (b t) := fun t ↦ by
      let qnext : Fin (gridMeshProd figure4Seq t * figure4Seq t) := idxOf (t + 1)
      have hdiv : qnext.divNat = idxOf t :=
        congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
      have hsub := gridInterval_mul_subset_divNat qnext
      rw [hdiv] at hsub
      exact hsub
    have hx_mem := Dynamics.iSup_mem_Icc_of_nested hle
      (fun t ↦ (hstep t ⟨le_rfl, hle (t + 1)⟩).1) (fun t ↦ (hstep t ⟨hle (t + 1), le_rfl⟩).2)
    refine ⟨⨆ t, a t, mem_fractalGridSet_iff.mpr fun k hk ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    refine ⟨gridInterval (gridMeshProd figure4Seq (t + 1)) (idxOf (t + 1)), ?_, hx_mem (t + 1)⟩
    rw [gridInterval_mem_fractalDescendantIntervals_succ_iff]
    have hmod : (idxOf (t + 1)).1 % figure4Seq t = figure4Seq t / 2 := by
      let qnext : Fin (gridMeshProd figure4Seq t * figure4Seq t) := idxOf (t + 1)
      have hmod_eq : qnext.modNat = ⟨figure4Seq t / 2, (hvalid t).1⟩ :=
        congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _)
      exact congrArg Fin.val hmod_eq
    rw [hmod]
    exact ⟨(hvalid t).2.1, (hvalid t).2.2⟩
  exact ⟨hne, dimH_fractalGridSet_eq_one strictMono_figure4Seq.1 (by decide) 1 (by norm_num) hne⟩

/-- Density of `⋃_{k₀ ≥ 1} F_{k₀, r}` in `[0, 1]`: for `StrictMono ns`, `1 ≤ ns 0`, and
`r < 1 / 2`, its closure equals `[0, 1]`. -/
theorem closure_biUnion_fractalGridSet_eq_Icc {ns : ℕ → ℕ} (hns_mono : StrictMono ns)
    (hns0 : 1 ≤ ns 0) {r : ℝ} (hr : r < 1 / 2) :
    closure (⋃ k₀ ≥ 1, fractalGridSet ns k₀ r) = Set.Icc (0 : ℝ) 1 := by
  have hns : ∀ i, 1 ≤ ns i := fun i ↦ by have := strictMono_add_one_le hns_mono hns0 i; omega
  refine Subset.antisymm (closure_minimal
    (Set.iUnion₂_subset fun k₀ _ ↦ fractalGridSet_subset_Icc ns k₀ r) isClosed_Icc) fun y hy ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K_min, hK_min, hinter⟩ := exists_mem_inter_fractalGridSet_of_ge hns_mono hns0 hr
  have htend : Tendsto (fun m : ℕ ↦ 1 / (gridMeshProd ns m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_gridMeshProd_atTop hns_mono hns0))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let m := max K_min M
  have hm_lt : 1 / (gridMeshProd ns m : ℝ) < ε := hM m (le_max_right _ _)
  let q := clampedGridIndex (gridMeshProd ns m) (gridMeshProd_pos hns m) y
  have hy_q : y ∈ gridInterval (gridMeshProd ns m) q :=
    mem_gridInterval_clampedGridIndex (gridMeshProd_pos hns m) hy
  obtain ⟨x, hx_q, hx_F⟩ := hinter (m + 1) (by omega) q
  have hx_qm : x ∈ gridInterval (gridMeshProd ns m) q := by
    simpa [Nat.add_sub_cancel] using hx_q
  refine ⟨x, Set.mem_biUnion (mem_Ici.mpr (by omega : 1 ≤ m + 1)) hx_F, ?_⟩
  rw [Real.dist_eq]
  have hq_sub : ((q : ℝ) + 1) / (gridMeshProd ns m : ℝ) - (q : ℝ) / (gridMeshProd ns m : ℝ) =
      1 / (gridMeshProd ns m : ℝ) := by
    have hN : (gridMeshProd ns m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (gridMeshProd_pos hns m).ne'
    field_simp [hN]; ring
  rw [mem_gridInterval_iff] at hy_q hx_qm
  have habs : |y - x| ≤ 1 / (gridMeshProd ns m : ℝ) :=
    abs_le.mpr ⟨by linarith [hy_q.1, hx_qm.2, hq_sub], by linarith [hy_q.2, hx_qm.1, hq_sub]⟩
  exact habs.trans_lt hm_lt

/-- Density of `⋃_{k₀ : ℕ} F_{k₀, r}` in `[0, 1]`: its closure equals `[0, 1]`. -/
theorem closure_iUnion_fractalGridSet_eq_Icc {ns : ℕ → ℕ} (hns_mono : StrictMono ns)
    (hns0 : 1 ≤ ns 0) {r : ℝ} (hr : r < 1 / 2) :
    closure (⋃ k₀ : ℕ, fractalGridSet ns k₀ r) = Set.Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (closure_minimal
    (Set.iUnion_subset fun k₀ ↦ fractalGridSet_subset_Icc ns k₀ r) isClosed_Icc) ?_
  rw [← closure_biUnion_fractalGridSet_eq_Icc hns_mono hns0 hr]
  exact closure_mono (Set.iUnion₂_subset fun k₀ _ ↦
    Set.subset_iUnion (fun j ↦ fractalGridSet ns j r) k₀)

/-- Hausdorff dimension `1` of `⋃_{k₀ : ℕ} F_{k₀, r}` for `StrictMono ns`, `1 ≤ ns 0`, and
`r < 1 / 2`. -/
theorem dimH_iUnion_fractalGridSet_eq_one {ns : ℕ → ℕ} (hns_mono : StrictMono ns)
    (hns0 : 1 ≤ ns 0) {r : ℝ} (hr : r < 1 / 2) :
    dimH (⋃ k₀ : ℕ, fractalGridSet ns k₀ r) = 1 := by
  have hns : ∀ i, 1 ≤ ns i := fun i ↦ by have := strictMono_add_one_le hns_mono hns0 i; omega
  refine le_antisymm (Dynamics.dimH_le_one _) ?_
  obtain ⟨K_min, _, hinter⟩ := exists_mem_inter_fractalGridSet_of_ge hns_mono hns0 hr
  obtain ⟨x, _, hx⟩ := hinter K_min le_rfl ⟨0, gridMeshProd_pos hns (K_min - 1)⟩
  rw [← dimH_fractalGridSet_eq_one hns_mono hns0 K_min hr ⟨x, hx⟩]
  exact dimH_mono (Set.subset_iUnion (fun j ↦ fractalGridSet ns j r) K_min)

end Papers.arxiv_2605_02298
