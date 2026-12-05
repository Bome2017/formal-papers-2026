module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margherita Bertè, Thierry Njougouo, Paolo
   Sarti, Tommaso Gili, "Conditional preservation of chimera states under equitable network
   coarse-graining", arXiv:2609.28733 (v1), https://arxiv.org/abs/2609.28733v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28733.EquitableQuotient
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Orbital Equitable Partitions on a Nonlocal Ring

This module formalizes the non-orbital equitable-partition construction and its complete
quotient spectral characterization on the `2p`-regular nonlocal ring `ZMod N` from
`arXiv:2609.28733v1` (verified under standard Lean axioms):

1. **Residue-class partition modulo `q = 2p + 1` (`SM I.b`)**: When `q = 2p + 1` divides `N`,
   grouping nodes by their residue modulo `q` via `residueProj` yields `q` cells each of
   cardinality `m = N / q`, forming an equitable partition of `ringAdj N p` with all-ones
   minus-identity quotient matrix `J_q - I_q`.
2. **Merged non-orbital partition (`SM I.b`)**: Composing `residueProj` with a merging map
   `merge : ZMod (2 * p + 1) → K` defines `nonOrbitalProj`, whose cluster cardinalities are
   `m * s_β` (`s_β = mergedBlockSize merge β`) and which remains an equitable partition of
   `ringAdj N p` with rank-1-minus-identity quotient matrix `A^π = 1 sᵀ - I_K`
   (`A^π_{αβ} = s_β - δ_{αβ}`).
3. **Complete spectral characterization (`SM I.b`)**: The all-ones vector `1` is an eigenvector of
   `A^π` with eigenvalue `k = 2p`, while every vector `u` orthogonal to `s` (`sᵀ u = 0`) is an
   eigenvector with eigenvalue `-1`. Consequently,
   `charpoly (A^π) = (X - 2p) (X + 1)^{|K| - 1}`, independently of the choice of merging.
4. **Coincidence with the modular partition at `N_q = q` (`SM I.b`)**: When `merge = id`,
   `nonOrbitalProj` coincides with the residue-class (modular) projection modulo `q = 2p + 1`,
   illustrated for the main-text network `N = 500, p = 62, q = 125`.
5. **Three-cluster Fig. 1(a) / SM I.c network (`N = 15, p = 2, N_q = 3`)**: Merging `ZMod 5` into
   `Fin 3` with block counts `s = (1, 1, 3)` yields the weighted directed quotient adjacency
   matrix `[[0, 1, 3], [1, 0, 3], [1, 1, 2]]` and characteristic polynomial `(X - 4)(X + 1)^2`.

## Main declarations

- `Papers.arxiv_2609_28733.residueProj`: Residue-class projection `ZMod N → ZMod (2 * p + 1)`.
- `Papers.arxiv_2609_28733.isEquitablePartition_residueProj`: Equitability of `residueProj` with
  quotient `J_q - I_q`.
- `Papers.arxiv_2609_28733.nonOrbitalProj`: Merged non-orbital partition `merge ∘ residueProj`.
- `Papers.arxiv_2609_28733.mergedBlockSize`: Residue-class count `s_β = |S_β|`.
- `Papers.arxiv_2609_28733.nonOrbitalQuotientAdj`: Rank-1-minus-identity quotient matrix
  `A^π = 1 sᵀ - I_K`.
- `Papers.arxiv_2609_28733.isEquitablePartition_nonOrbitalProj`: Equitability of `nonOrbitalProj`
  with quotient `nonOrbitalQuotientAdj merge`.
- `Papers.arxiv_2609_28733.charpoly_nonOrbitalQuotientAdj`: Exact characteristic polynomial
  `(X - 2p)(X + 1)^{|K| - 1}` of `nonOrbitalQuotientAdj merge`.
- `Papers.arxiv_2609_28733.fig1aMerge`: Three-cluster merge for `N = 15, p = 2, N_q = 3`.

## Source correspondence

- `Arxiv_main_with_supplement.tex`, Section II (lines 182–193), Fig. 1(a) (lines 45–66, 94–109,
  155–158), and Supplemental Material `app:spectral-details` `SM I.b`–`SM I.c` (lines 355–413).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28733

open scoped BigOperators Matrix Polynomial

section ResiduePartition

/-- Residue-class projection `ZMod N → ZMod (2 * p + 1)` modulo `q = 2p + 1` when
`(2 * p + 1) ∣ N` (`SM I.b`). -/
def residueProj (N p : ℕ) (hdiv : (2 * p + 1) ∣ N) : ZMod N → ZMod (2 * p + 1) :=
  ZMod.castHom hdiv (ZMod (2 * p + 1))

theorem residueProj_def (N p : ℕ) (hdiv : (2 * p + 1) ∣ N) :
    residueProj N p hdiv = ZMod.castHom hdiv (ZMod (2 * p + 1)) := by
  unfold residueProj
  rfl

@[simp]
theorem residueProj_apply (N p : ℕ) (hdiv : (2 * p + 1) ∣ N) (i : ZMod N) :
    residueProj N p hdiv i = ZMod.castHom hdiv (ZMod (2 * p + 1)) i := by
  unfold residueProj
  rfl

/-- The residue-class projection modulo `2 * p + 1` is surjective. -/
theorem residueProj_surjective (N p : ℕ) (hdiv : (2 * p + 1) ∣ N) :
    Function.Surjective (residueProj N p hdiv) := by
  intro a
  refine ⟨(a.val : ZMod N), ?_⟩
  simp [residueProj_apply]

private lemma cellCard_residueProj_eq (N p : ℕ) [NeZero N] (hdiv : (2 * p + 1) ∣ N)
    (a b : ZMod (2 * p + 1)) :
    cellCard (residueProj N p hdiv) b = cellCard (residueProj N p hdiv) a := by
  let d : ZMod N := ((b - a).val : ZMod N)
  have hd : residueProj N p hdiv d = b - a := by
    simp [residueProj_apply, d]
  have hbij : clusterFinset (residueProj N p hdiv) b =
      (clusterFinset (residueProj N p hdiv) a).image (fun i ↦ i + d) := by
    ext j
    simp only [mem_clusterFinset, Finset.mem_image]
    constructor
    · intro hj
      refine ⟨j - d, ?_, sub_add_cancel j d⟩
      simp only [residueProj_apply, map_sub] at hj hd ⊢
      rw [hj, hd]
      ring
    · rintro ⟨i, hi, rfl⟩
      simp only [residueProj_apply, map_add] at hi hd ⊢
      rw [hi, hd]
      ring
  rw [cellCard_eq_card_clusterFinset, cellCard_eq_card_clusterFinset,
    hbij, Finset.card_image_of_injective _ (add_left_injective d)]

/-- Each residue class modulo `q = 2p + 1` contains `m = N / (2 * p + 1)` nodes (`SM I.b`). -/
theorem cellCard_residueProj (N p : ℕ) [NeZero N] (hdiv : (2 * p + 1) ∣ N)
    (a : ZMod (2 * p + 1)) :
    cellCard (residueProj N p hdiv) a = N / (2 * p + 1) := by
  have hsum :
      ∑ b : ZMod (2 * p + 1), cellCard (residueProj N p hdiv) b = Fintype.card (ZMod N) := by
    simp only [cellCard_def]
    rw [← Finset.card_biUnion]
    · have huniv :
          (Finset.univ.biUnion fun b : ZMod (2 * p + 1) ↦
            Finset.univ.filter fun i : ZMod N ↦ residueProj N p hdiv i = b) = Finset.univ := by
        ext i
        simp
      rw [huniv, Finset.card_univ]
    · intro b _ c _ hbc
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi1 hi2
      exact hbc ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
  have hconst :
      ∑ b : ZMod (2 * p + 1), cellCard (residueProj N p hdiv) b =
        (2 * p + 1) * cellCard (residueProj N p hdiv) a := by
    rw [Finset.sum_congr rfl fun b _ ↦ cellCard_residueProj_eq N p hdiv a b,
      Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [ZMod.card, hconst] at hsum
  exact Nat.eq_div_of_mul_eq_right (Nat.succ_ne_zero (2 * p)) hsum

private lemma image_Icc_intCast_zmod (p : ℕ) :
    (Finset.Icc (-(p : ℤ)) (p : ℤ)).image (Int.cast : ℤ → ZMod (2 * p + 1)) = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_image_of_injOn (injOn_intCast_Icc_of_two_mul_lt (Nat.lt_succ_self (2 * p))),
    Int.card_Icc, ZMod.card]
  omega

private lemma image_Icc_sdiff_zero_intCast_zmod (p : ℕ) :
    ((Finset.Icc (-(p : ℤ)) (p : ℤ)) \ {0}).image (Int.cast : ℤ → ZMod (2 * p + 1)) =
      Finset.univ \ {0} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    intro h0
    have h0' : ((0 : ℤ) : ZMod (2 * p + 1)) = ((z : ℤ) : ZMod (2 * p + 1)) := by
      simpa using h0.symm
    exact hz0 (injOn_intCast_Icc_of_two_mul_lt (Nat.lt_succ_self (2 * p))
      (by simp) (by simp [hz.1, hz.2]) h0').symm
  · intro hx
    have hmem : x ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).image (Int.cast : ℤ → ZMod (2 * p + 1)) := by
      rw [image_Icc_intCast_zmod]
      exact Finset.mem_univ x
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hmem
    simp only [Finset.mem_Icc] at hz
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rintro rfl
    exact hx (by simp)

/-- The residue-class partition modulo `q = 2p + 1` is an equitable partition of the `2p`-regular
nonlocal ring with quotient adjacency matrix `J_q - I_q` (`SM I.b`, line 362). -/
theorem isEquitablePartition_residueProj (N p : ℕ) [NeZero N] (hdiv : (2 * p + 1) ∣ N) :
    Matrix.IsEquitablePartition (residueProj N p hdiv)
      (Matrix.of fun a b : ZMod (2 * p + 1) ↦ if a = b then (0 : ℝ) else 1)
      (ringAdj N p) := by
  have hp : 2 * p < N := lt_of_lt_of_le (Nat.lt_succ_self (2 * p))
    (Nat.le_of_dvd (NeZero.pos N) hdiv)
  intro i b
  simp only [ringAdj_apply, Matrix.of_apply, Finset.sum_boole]
  have hfilter_eq :
      (Finset.univ.filter fun j : ZMod N ↦
        residueProj N p hdiv j = b ∧ j - i ∈ ringOffsets N p) =
        Finset.univ.filter fun j : ZMod N ↦
          residueProj N p hdiv (j - i) = b - residueProj N p hdiv i ∧ j - i ∈ ringOffsets N p := by
    refine Finset.filter_congr fun j _ ↦ ?_
    simp only [residueProj_apply, map_sub]
    exact and_congr_left' ⟨fun h ↦ by rw [h], fun h ↦ sub_left_injective h⟩
  rw [Finset.filter_filter, hfilter_eq]
  set δ : ZMod (2 * p + 1) := b - residueProj N p hdiv i
  by_cases hab : residueProj N p hdiv i = b
  · have hδ : δ = 0 := sub_eq_zero.mpr hab.symm
    have hemp :
        (Finset.univ.filter fun j : ZMod N ↦
          residueProj N p hdiv (j - i) = δ ∧ j - i ∈ ringOffsets N p) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      rw [ringOffsets_def, Finset.mem_image] at h2
      obtain ⟨z, hz, hzi⟩ := h2
      have hcast : ((z : ℤ) : ZMod (2 * p + 1)) = 0 := by
        calc
          ((z : ℤ) : ZMod (2 * p + 1))
              = residueProj N p hdiv ((z : ℤ) : ZMod N) := by simp [residueProj_apply]
          _ = residueProj N p hdiv (j - i) := by rw [hzi]
          _ = 0 := h1.trans hδ
      have hzmem : ((z : ℤ) : ZMod (2 * p + 1)) ∈
          ((Finset.Icc (-(p : ℤ)) (p : ℤ)) \ {0}).image (Int.cast : ℤ → ZMod (2 * p + 1)) :=
        Finset.mem_image_of_mem _ hz
      rw [image_Icc_sdiff_zero_intCast_zmod] at hzmem
      exact (Finset.mem_sdiff.mp hzmem).2 (Finset.mem_singleton.mpr hcast)
    rw [hemp]
    split_ifs
    simp
  · have hδ : δ ∈ Finset.univ \ {(0 : ZMod (2 * p + 1))} := by
      simp only [δ, sub_eq_zero, Ne.symm hab, not_false_eq_true, Finset.mem_sdiff,
        Finset.mem_univ, Finset.mem_singleton, and_self]
    rw [← image_Icc_sdiff_zero_intCast_zmod p, Finset.mem_image] at hδ
    obtain ⟨z, hz, hzδ⟩ := hδ
    let j₀ : ZMod N := i + ((z : ℤ) : ZMod N)
    have hsing :
        (Finset.univ.filter fun j : ZMod N ↦
          residueProj N p hdiv (j - i) = δ ∧ j - i ∈ ringOffsets N p) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rw [ringOffsets_def, Finset.mem_image] at h2
        obtain ⟨w, hw, hwi⟩ := h2
        have hwδ : ((w : ℤ) : ZMod (2 * p + 1)) = ((z : ℤ) : ZMod (2 * p + 1)) := by
          calc
            ((w : ℤ) : ZMod (2 * p + 1))
                = residueProj N p hdiv ((w : ℤ) : ZMod N) := by simp [residueProj_apply]
            _ = residueProj N p hdiv (j - i) := by rw [hwi]
            _ = δ := h1
            _ = ((z : ℤ) : ZMod (2 * p + 1)) := hzδ.symm
        have hwz : w = z :=
          injOn_intCast_Icc_of_two_mul_lt (Nat.lt_succ_self (2 * p))
            (by simpa [Finset.mem_Icc] using (Finset.mem_sdiff.mp hw).1)
            (by simpa [Finset.mem_Icc] using (Finset.mem_sdiff.mp hz).1) hwδ
        have hji : j - i = ((z : ℤ) : ZMod N) := by rw [← hwi, hwz]
        calc
          j = i + (j - i) := (add_sub_cancel i j).symm
          _ = j₀ := by simp [j₀, hji]
      · rintro rfl
        have hj₀ : j₀ - i = ((z : ℤ) : ZMod N) := add_sub_cancel_left i _
        refine ⟨?_, ?_⟩
        · rw [hj₀]
          simpa [residueProj_apply] using hzδ
        · rw [hj₀, ringOffsets_def]
          exact Finset.mem_image_of_mem _ hz
    rw [hsing]
    split_ifs
    simp

end ResiduePartition

section NonOrbitalPartition

/-- Merged non-orbital partition `π = merge ∘ residueProj N p hdiv : ZMod N → K` (`SM I.b`). -/
def nonOrbitalProj {K : Type*} (N p : ℕ) (hdiv : (2 * p + 1) ∣ N)
    (merge : ZMod (2 * p + 1) → K) : ZMod N → K :=
  merge ∘ residueProj N p hdiv

theorem nonOrbitalProj_def {K : Type*} (N p : ℕ) (hdiv : (2 * p + 1) ∣ N)
    (merge : ZMod (2 * p + 1) → K) :
    nonOrbitalProj N p hdiv merge = merge ∘ residueProj N p hdiv := by
  unfold nonOrbitalProj
  rfl

@[simp]
theorem nonOrbitalProj_apply {K : Type*} (N p : ℕ) (hdiv : (2 * p + 1) ∣ N)
    (merge : ZMod (2 * p + 1) → K) (i : ZMod N) :
    nonOrbitalProj N p hdiv merge i = merge (residueProj N p hdiv i) := by
  unfold nonOrbitalProj
  rfl

/-- Number of residue classes `s_β = |S_β|` merged into quotient cell `β` (`SM I.b`). -/
def mergedBlockSize {K : Type*} [DecidableEq K] (p : ℕ)
    (merge : ZMod (2 * p + 1) → K) (β : K) : ℕ :=
  cellCard merge β

theorem mergedBlockSize_def {K : Type*} [DecidableEq K] (p : ℕ)
    (merge : ZMod (2 * p + 1) → K) (β : K) :
    mergedBlockSize p merge β = cellCard merge β := by
  unfold mergedBlockSize
  rfl

/-- Non-orbital quotient adjacency matrix `A^π = 1 sᵀ - I_K` with entries
`A^π_{αβ} = s_β - δ_{αβ}` (`SM I.b`, Eq. (12)). -/
def nonOrbitalQuotientAdj {K : Type*} [DecidableEq K] (p : ℕ)
    (merge : ZMod (2 * p + 1) → K) : Matrix K K ℝ :=
  Matrix.of fun α β ↦ (mergedBlockSize p merge β : ℝ) - if α = β then 1 else 0

theorem nonOrbitalQuotientAdj_def {K : Type*} [DecidableEq K] (p : ℕ)
    (merge : ZMod (2 * p + 1) → K) :
    nonOrbitalQuotientAdj p merge =
      Matrix.of fun α β ↦ (mergedBlockSize p merge β : ℝ) - if α = β then 1 else 0 := by
  unfold nonOrbitalQuotientAdj
  rfl

@[simp]
theorem nonOrbitalQuotientAdj_apply {K : Type*} [DecidableEq K] (p : ℕ)
    (merge : ZMod (2 * p + 1) → K) (α β : K) :
    nonOrbitalQuotientAdj p merge α β =
      (mergedBlockSize p merge β : ℝ) - if α = β then 1 else 0 := by
  unfold nonOrbitalQuotientAdj
  rfl

/-- When `merge` is surjective, the merged non-orbital projection `nonOrbitalProj` is surjective. -/
theorem nonOrbitalProj_surjective {K : Type*} (N p : ℕ) (hdiv : (2 * p + 1) ∣ N)
    {merge : ZMod (2 * p + 1) → K} (hmerge : Function.Surjective merge) :
    Function.Surjective (nonOrbitalProj N p hdiv merge) :=
  hmerge.comp (residueProj_surjective N p hdiv)

private lemma clusterFinset_nonOrbitalProj_eq_biUnion {K : Type*} [DecidableEq K]
    (N p : ℕ) [NeZero N] (hdiv : (2 * p + 1) ∣ N)
    (merge : ZMod (2 * p + 1) → K) (α : K) :
    clusterFinset (nonOrbitalProj N p hdiv merge) α =
      (clusterFinset merge α).biUnion (clusterFinset (residueProj N p hdiv)) := by
  ext i
  simp [mem_clusterFinset, nonOrbitalProj_apply]

/-- Each merged non-orbital cell `C_α` has cardinality `m s_α = (N / (2 * p + 1)) * s_α`
(`SM I.b`, line 372). -/
theorem cellCard_nonOrbitalProj {K : Type*} [DecidableEq K] (N p : ℕ) [NeZero N]
    (hdiv : (2 * p + 1) ∣ N) (merge : ZMod (2 * p + 1) → K) (α : K) :
    cellCard (nonOrbitalProj N p hdiv merge) α =
      (N / (2 * p + 1)) * mergedBlockSize p merge α := by
  rw [cellCard_eq_card_clusterFinset, clusterFinset_nonOrbitalProj_eq_biUnion, Finset.card_biUnion]
  · have hterm :
        ∀ a ∈ clusterFinset merge α,
          (clusterFinset (residueProj N p hdiv) a).card = N / (2 * p + 1) := by
      intro a _
      rw [← cellCard_eq_card_clusterFinset]
      exact cellCard_residueProj N p hdiv a
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm,
      mergedBlockSize_def, cellCard_eq_card_clusterFinset]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    exact hab ((mem_clusterFinset.mp hi1).symm.trans (mem_clusterFinset.mp hi2))

/-- The merged block sizes sum to `q = 2 * p + 1`. -/
theorem sum_mergedBlockSize {K : Type*} [Fintype K] [DecidableEq K] (p : ℕ)
    (merge : ZMod (2 * p + 1) → K) :
    ∑ β : K, mergedBlockSize p merge β = 2 * p + 1 := by
  simp only [mergedBlockSize_def, cellCard_def]
  rw [← Finset.card_biUnion]
  · have huniv :
        (Finset.univ.biUnion fun β : K ↦
          Finset.univ.filter fun a : ZMod (2 * p + 1) ↦ merge a = β) = Finset.univ := by
      ext a
      simp
    rw [huniv, Finset.card_univ, ZMod.card]
  · intro α _ β _ hαβ
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha1 ha2
    exact hαβ ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)

/-- Every merged non-orbital partition is an equitable partition of `ringAdj N p` with quotient
adjacency matrix `nonOrbitalQuotientAdj p merge` (`SM I.b`, Eq. (12) / line 374). -/
theorem isEquitablePartition_nonOrbitalProj {K : Type*} [DecidableEq K]
    (N p : ℕ) [NeZero N] (hdiv : (2 * p + 1) ∣ N) (merge : ZMod (2 * p + 1) → K) :
    Matrix.IsEquitablePartition (nonOrbitalProj N p hdiv merge)
      (nonOrbitalQuotientAdj p merge) (ringAdj N p) := by
  intro i β
  have hfib :
      (Finset.univ.filter fun j : ZMod N ↦ nonOrbitalProj N p hdiv merge j = β) =
        (clusterFinset merge β).biUnion (clusterFinset (residueProj N p hdiv)) := by
    rw [← clusterFinset_def]
    exact clusterFinset_nonOrbitalProj_eq_biUnion N p hdiv merge β
  rw [hfib, Finset.sum_biUnion]
  · have hterm :
        ∀ b ∈ clusterFinset merge β,
          ∑ j ∈ clusterFinset (residueProj N p hdiv) b, ringAdj N p i j =
            if residueProj N p hdiv i = b then (0 : ℝ) else 1 := by
      intro b _
      rw [clusterFinset_def]
      exact isEquitablePartition_residueProj N p hdiv i b
    rw [Finset.sum_congr rfl hterm]
    have hrew :
        (∑ b ∈ clusterFinset merge β, if residueProj N p hdiv i = b then (0 : ℝ) else 1) =
          ∑ b ∈ clusterFinset merge β, ((1 : ℝ) - if residueProj N p hdiv i = b then 1 else 0) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> norm_num
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq]
    simp only [nonOrbitalQuotientAdj_apply, mergedBlockSize_def, cellCard_eq_card_clusterFinset,
      nonOrbitalProj_apply, mem_clusterFinset]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj1 hj2
    exact hab ((mem_clusterFinset.mp hj1).symm.trans (mem_clusterFinset.mp hj2))

/-- For a surjective merge, the canonical quotient adjacency matrix `quotientAdj` equals
`nonOrbitalQuotientAdj p merge`. -/
theorem quotientAdj_nonOrbitalProj {K : Type*} [Fintype K] [DecidableEq K]
    (N p : ℕ) [NeZero N] (hdiv : (2 * p + 1) ∣ N)
    {merge : ZMod (2 * p + 1) → K} (hmerge : Function.Surjective merge) :
    quotientAdj (nonOrbitalProj N p hdiv merge) (ringAdj N p) = nonOrbitalQuotientAdj p merge :=
  quotientAdj_eq_of_isEquitablePartition
    (nonOrbitalProj_surjective N p hdiv hmerge)
    (isEquitablePartition_nonOrbitalProj N p hdiv merge)

end NonOrbitalPartition

section QuotientSpectrum

/-- The all-ones vector `1` is an eigenvector of `A^π = 1 sᵀ - I` with eigenvalue `k = 2p`
(`SM I.b`, line 378). -/
theorem nonOrbitalQuotientAdj_mulVec_one {K : Type*} [Fintype K] [DecidableEq K] (p : ℕ)
    (merge : ZMod (2 * p + 1) → K) :
    nonOrbitalQuotientAdj p merge *ᵥ (fun _ : K ↦ (1 : ℝ)) =
      (2 * p : ℝ) • (fun _ : K ↦ (1 : ℝ)) := by
  ext α
  simp only [Matrix.mulVec, dotProduct, nonOrbitalQuotientAdj_apply, mul_one,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
    smul_eq_mul]
  have hsum : (∑ β : K, (mergedBlockSize p merge β : ℝ)) = (2 * p + 1 : ℝ) := by
    exact_mod_cast sum_mergedBlockSize p merge
  rw [hsum]
  ring

/-- Every vector `u` orthogonal to `s` (`∑ β, s_β u_β = 0`) is an eigenvector of `A^π = 1 sᵀ - I`
with eigenvalue `-1` (`SM I.b`, line 378). -/
theorem nonOrbitalQuotientAdj_mulVec_of_sum_mul_eq_zero {K : Type*} [Fintype K] [DecidableEq K]
    (p : ℕ) (merge : ZMod (2 * p + 1) → K) {u : K → ℝ}
    (hu : ∑ β : K, (mergedBlockSize p merge β : ℝ) * u β = 0) :
    nonOrbitalQuotientAdj p merge *ᵥ u = (-1 : ℝ) • u := by
  ext α
  simp only [Matrix.mulVec, dotProduct, nonOrbitalQuotientAdj_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  rw [hu]
  ring

private noncomputable def blockWeightFunctional {K : Type*} [Fintype K] [DecidableEq K] (p : ℕ)
    (merge : ZMod (2 * p + 1) → K) : (K → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ β : K, (mergedBlockSize p merge β : ℝ) * v β
  map_add' u v := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    ring

private lemma blockWeightFunctional_one {K : Type*} [Fintype K] [DecidableEq K] (p : ℕ)
    (merge : ZMod (2 * p + 1) → K) :
    blockWeightFunctional p merge (fun _ : K ↦ (1 : ℝ)) = (2 * p + 1 : ℝ) := by
  simp only [blockWeightFunctional, LinearMap.coe_mk, AddHom.coe_mk, mul_one]
  exact_mod_cast sum_mergedBlockSize p merge

/-- **Complete spectral characterization of the non-orbital quotient (`SM I.b`, line 380)**:
for every merging map `merge : ZMod (2 * p + 1) → K` with `K` nonempty, the characteristic
polynomial of `A^π = 1 sᵀ - I_K` is `(X - 2p)(X + 1)^{|K| - 1}`, independently of the choice
of merging. -/
theorem charpoly_nonOrbitalQuotientAdj {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (p : ℕ) (merge : ZMod (2 * p + 1) → K) :
    (nonOrbitalQuotientAdj p merge).charpoly =
      (Polynomial.X - Polynomial.C (2 * p : ℝ)) *
        (Polynomial.X + 1) ^ (Fintype.card K - 1) := by
  let oneVec : K → ℝ := fun _ ↦ 1
  let S : Submodule ℝ (K → ℝ) := Submodule.span ℝ {oneVec}
  let φ := blockWeightFunctional p merge
  let T : Submodule ℝ (K → ℝ) := LinearMap.ker φ
  have hq : (2 * p + 1 : ℝ) ≠ 0 := by positivity
  have hφ_one : φ oneVec = (2 * p + 1 : ℝ) := blockWeightFunctional_one p merge
  have hone_ne : oneVec ≠ 0 := by
    obtain ⟨α₀⟩ := ‹Nonempty K›
    intro h0
    have h1 := congr_fun h0 α₀
    simp [oneVec] at h1
  have hST : IsCompl S T := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro v hvS hvT
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvS
      rw [LinearMap.mem_ker, map_smul, hφ_one, smul_eq_mul] at hvT
      have hc : c = 0 := (mul_eq_zero.mp hvT).resolve_right hq
      simp [hc]
    · rw [Submodule.codisjoint_iff_exists_add_eq]
      intro v
      let c : ℝ := φ v / (2 * p + 1 : ℝ)
      refine ⟨c • oneVec, v - c • oneVec, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
        ?_, add_sub_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, map_smul, hφ_one, smul_eq_mul]
      simp only [c]
      field_simp [hq]
      ring
  have hS_act : ∀ v ∈ S, (nonOrbitalQuotientAdj p merge).mulVecLin v = (2 * p : ℝ) • v := by
    intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul]
    rw [nonOrbitalQuotientAdj_mulVec_one, smul_comm]
  have hS : ∀ v ∈ S, (nonOrbitalQuotientAdj p merge).mulVecLin v ∈ S := by
    intro v hv
    rw [hS_act v hv]
    exact S.smul_mem _ hv
  have hT_act : ∀ u ∈ T, (nonOrbitalQuotientAdj p merge).mulVecLin u = (-1 : ℝ) • u := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    exact nonOrbitalQuotientAdj_mulVec_of_sum_mul_eq_zero p merge hu
  have hT : ∀ u ∈ T, (nonOrbitalQuotientAdj p merge).mulVecLin u ∈ T := by
    intro u hu
    rw [hT_act u hu]
    exact T.smul_mem _ hu
  have hresS : (nonOrbitalQuotientAdj p merge).mulVecLin.restrict hS =
      (2 * p : ℝ) • (1 : Module.End ℝ S) := by
    ext ⟨v, hv⟩ x
    exact congr_fun (hS_act v hv) x
  have hresT : (nonOrbitalQuotientAdj p merge).mulVecLin.restrict hT =
      (-1 : ℝ) • (1 : Module.End ℝ T) := by
    ext ⟨u, hu⟩ x
    exact congr_fun (hT_act u hu) x
  have hfinS : Module.finrank ℝ S = 1 := finrank_span_singleton hone_ne
  have hfinT : Module.finrank ℝ T = Fintype.card K - 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hST
    rw [hfinS, Module.finrank_pi ℝ] at hadd
    omega
  rw [← Matrix.charpoly_mulVecLin,
    LinearMap.charpoly_eq_mul_of_isCompl_invariant _ hST hS hT,
    hresS, hresT, LinearMap.charpoly_smul_one, LinearMap.charpoly_smul_one,
    hfinS, hfinT, pow_one]
  simp [sub_eq_add_neg]

/-- For `p ≠ 0`, the homogeneous vector `1` lies in the kernel of the diffusive coupling operator
`L_diff(A^π) = (2p)⁻¹ • A^π - 1`. -/
theorem diffusiveOperator_nonOrbitalQuotientAdj_mulVec_one {K : Type*} [Fintype K] [DecidableEq K]
    (p : ℕ) (hp : p ≠ 0) (merge : ZMod (2 * p + 1) → K) :
    diffusiveOperator K (2 * p : ℝ) (nonOrbitalQuotientAdj p merge) *ᵥ (fun _ : K ↦ (1 : ℝ)) =
      0 := by
  have hk : (2 * p : ℝ) ≠ 0 := by positivity
  rw [diffusiveOperator_mulVec_of_mulVec_eq hk (nonOrbitalQuotientAdj_mulVec_one p merge),
    div_self hk, sub_self, zero_smul]

/-- For `p ≠ 0`, every non-homogeneous quotient mode `u` (`sᵀ u = 0`) is an eigenvector of the
diffusive coupling operator `L_diff(A^π)` with degenerate eigenvalue `-1 / (2p) - 1`
(`SM I.b`, line 382). -/
theorem diffusiveOperator_nonOrbitalQuotientAdj_mulVec_of_sum_mul_eq_zero {K : Type*}
    [Fintype K] [DecidableEq K] (p : ℕ) (hp : p ≠ 0) (merge : ZMod (2 * p + 1) → K)
    {u : K → ℝ} (hu : ∑ β : K, (mergedBlockSize p merge β : ℝ) * u β = 0) :
    diffusiveOperator K (2 * p : ℝ) (nonOrbitalQuotientAdj p merge) *ᵥ u =
      (-1 / (2 * p : ℝ) - 1) • u := by
  have hk : (2 * p : ℝ) ≠ 0 := by positivity
  exact diffusiveOperator_mulVec_of_mulVec_eq hk
    (nonOrbitalQuotientAdj_mulVec_of_sum_mul_eq_zero p merge hu)

end QuotientSpectrum

section ModularCoincidence

/-- When no merging is performed (`merge = id`, `N_q = q = 2p + 1`), the non-orbital projection
coincides with the residue-class (modular) projection `ZMod.castHom hdiv (ZMod (2 * p + 1))`
(`SM I.b`, line 384). -/
theorem nonOrbitalProj_id (N p : ℕ) (hdiv : (2 * p + 1) ∣ N) :
    nonOrbitalProj N p hdiv (id : ZMod (2 * p + 1) → ZMod (2 * p + 1)) =
      residueProj N p hdiv := by
  unfold nonOrbitalProj residueProj
  rfl

/-- When `merge = id`, each merged block consists of a single residue class (`s_a = 1`). -/
theorem mergedBlockSize_id (p : ℕ) (a : ZMod (2 * p + 1)) :
    mergedBlockSize p (id : ZMod (2 * p + 1) → ZMod (2 * p + 1)) a = 1 := by
  simp [mergedBlockSize_def, cellCard_def, Finset.filter_eq']

/-- When `merge = id`, the non-orbital quotient adjacency matrix is `J_q - I_q`. -/
theorem nonOrbitalQuotientAdj_id (p : ℕ) :
    nonOrbitalQuotientAdj p (id : ZMod (2 * p + 1) → ZMod (2 * p + 1)) =
      Matrix.of fun a b : ZMod (2 * p + 1) ↦ if a = b then (0 : ℝ) else 1 := by
  ext a b
  by_cases hab : a = b <;> simp [nonOrbitalQuotientAdj_apply, mergedBlockSize_id, hab]

/-- Characteristic polynomial `(X - 2p)(X + 1)^{2p}` of the unmerged `N_q = q = 2p + 1` quotient. -/
theorem charpoly_nonOrbitalQuotientAdj_id (p : ℕ) :
    (nonOrbitalQuotientAdj p (id : ZMod (2 * p + 1) → ZMod (2 * p + 1))).charpoly =
      (Polynomial.X - Polynomial.C (2 * p : ℝ)) * (Polynomial.X + 1) ^ (2 * p) := by
  rw [charpoly_nonOrbitalQuotientAdj, ZMod.card, Nat.add_sub_cancel]

/-- Divisibility witness `125 ∣ 500` for the main-text FHN network (`N = 500, p = 62, q = 125`). -/
theorem dvd_500_of_p_62 : (2 * 62 + 1) ∣ 500 := ⟨4, by norm_num⟩

/-- At `N = 500, p = 62, N_q = q = 125` (`SM I.b`, line 384), each cell has cardinality `m = 4`
and the unmerged non-orbital quotient has characteristic polynomial `(X - 124)(X + 1)^{124}`. -/
theorem cellCard_nonOrbitalProj_500_62_id (a : ZMod (2 * 62 + 1)) :
    cellCard (nonOrbitalProj 500 62 dvd_500_of_p_62 id) a = 4 := by
  rw [nonOrbitalProj_id, cellCard_residueProj]

theorem charpoly_nonOrbitalQuotientAdj_500_62_id :
    (nonOrbitalQuotientAdj 62 (id : ZMod (2 * 62 + 1) → ZMod (2 * 62 + 1))).charpoly =
      (Polynomial.X - 124) * (Polynomial.X + 1) ^ 124 := by
  rw [charpoly_nonOrbitalQuotientAdj_id]
  norm_num [Polynomial.C_ofNat]

end ModularCoincidence

section Fig1aExample

/-- Three-cluster merging map `ZMod 5 → Fin 3` for Fig. 1(a) / SM I.c (`N = 15, p = 2, N_q = 3`):
`{4} ↦ 0` (`C_1 = {5, 10, 15}`), `{3} ↦ 1` (`C_2 = {4, 9, 14}`), and `{0, 1, 2} ↦ 2`
(`C_3 = {1, 2, 3, 6, 7, 8, 11, 12, 13}`). -/
def fig1aMerge (a : ZMod 5) : Fin 3 :=
  if a = 4 then 0 else if a = 3 then 1 else 2

theorem fig1aMerge_def (a : ZMod 5) :
    fig1aMerge a = if a = 4 then 0 else if a = 3 then 1 else 2 := by
  unfold fig1aMerge
  rfl

@[simp]
theorem fig1aMerge_apply (a : ZMod 5) :
    fig1aMerge a = if a = 4 then 0 else if a = 3 then 1 else 2 := by
  unfold fig1aMerge
  rfl

/-- The three-cluster merge `fig1aMerge` is surjective. -/
theorem fig1aMerge_surjective : Function.Surjective fig1aMerge := by
  intro α
  fin_cases α
  · exact ⟨4, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨0, rfl⟩

/-- The residue-class block counts for `fig1aMerge` are `s = (1, 1, 3)` (`SM I.c`, line 398). -/
theorem mergedBlockSize_fig1aMerge_zero : mergedBlockSize 2 fig1aMerge 0 = 1 := by
  rw [mergedBlockSize_def, cellCard_def]
  decide

theorem mergedBlockSize_fig1aMerge_one : mergedBlockSize 2 fig1aMerge 1 = 1 := by
  rw [mergedBlockSize_def, cellCard_def]
  decide

theorem mergedBlockSize_fig1aMerge_two : mergedBlockSize 2 fig1aMerge 2 = 3 := by
  rw [mergedBlockSize_def, cellCard_def]
  decide

/-- Divisibility witness `5 ∣ 15` for the Fig. 1(a) network (`N = 15, p = 2, q = 5`). -/
theorem dvd_15_of_p_2 : (2 * 2 + 1) ∣ 15 := ⟨3, by norm_num⟩

/-- Cluster cardinalities `|C_1| = 3, |C_2| = 3, |C_3| = 9` in Fig. 1(a)
(`N = 15, p = 2, N_q = 3`). -/
theorem cellCard_nonOrbitalProj_fig1aMerge :
    cellCard (nonOrbitalProj 15 2 dvd_15_of_p_2 fig1aMerge) 0 = 3 ∧
      cellCard (nonOrbitalProj 15 2 dvd_15_of_p_2 fig1aMerge) 1 = 3 ∧
      cellCard (nonOrbitalProj 15 2 dvd_15_of_p_2 fig1aMerge) 2 = 9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cellCard_nonOrbitalProj, mergedBlockSize_fig1aMerge_zero]
  · rw [cellCard_nonOrbitalProj, mergedBlockSize_fig1aMerge_one]
  · rw [cellCard_nonOrbitalProj, mergedBlockSize_fig1aMerge_two]

/-- Quotient adjacency matrix `A^π_NO = [[0, 1, 3], [1, 0, 3], [1, 1, 2]]` for Fig. 1(a) / SM I.c
(`Eq. at line 400` and TikZ Fig. 1(a)). -/
theorem nonOrbitalQuotientAdj_fig1aMerge :
    nonOrbitalQuotientAdj 2 fig1aMerge =
      !![(0 : ℝ), 1, 3;
         1, 0, 3;
         1, 1, 2] := by
  ext α β
  fin_cases α <;> fin_cases β <;>
    simp only [nonOrbitalQuotientAdj_apply, mergedBlockSize_fig1aMerge_zero,
      mergedBlockSize_fig1aMerge_one, mergedBlockSize_fig1aMerge_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.empty_val', ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, Nat.cast_one, Nat.cast_ofNat, sub_self, sub_zero] <;>
    norm_num

/-- The canonical quotient adjacency matrix `(Pᵀ P)⁻¹ Pᵀ A P` of the Fig. 1(a) partition equals
`!![0, 1, 3; 1, 0, 3; 1, 1, 2]`. -/
theorem quotientAdj_nonOrbitalProj_fig1aMerge :
    quotientAdj (nonOrbitalProj 15 2 dvd_15_of_p_2 fig1aMerge) (ringAdj 15 2) =
      !![(0 : ℝ), 1, 3;
         1, 0, 3;
         1, 1, 2] := by
  rw [quotientAdj_nonOrbitalProj 15 2 dvd_15_of_p_2 fig1aMerge_surjective,
    nonOrbitalQuotientAdj_fig1aMerge]

/-- Characteristic polynomial `(X - 4)(X + 1)^2` (spectrum `{4, -1, -1}`) of the Fig. 1(a)
quotient adjacency matrix (`SM I.c`, line 408). -/
theorem charpoly_nonOrbitalQuotientAdj_fig1aMerge :
    (nonOrbitalQuotientAdj 2 fig1aMerge).charpoly =
      (Polynomial.X - 4) * (Polynomial.X + 1) ^ 2 := by
  rw [charpoly_nonOrbitalQuotientAdj 2 fig1aMerge]
  norm_num [Polynomial.C_ofNat]

end Fig1aExample

end Papers.arxiv_2609_28733
