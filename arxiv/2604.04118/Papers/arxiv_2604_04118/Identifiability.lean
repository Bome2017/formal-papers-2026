module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Routh, Shuyang Bai, "Heavy Tailed
   Homogeneous Structural Causal Models", arXiv:2604.04118, https://arxiv.org/abs/2604.04118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04118.CausalTail

/-!
# Identifiability of Ancestral Impulse-Responses from Causal Tail Coefficients

Formalization of Section 5 (Algorithm 1, Lemma 9, and
Proposition 10) of `main.tex` (lines 410–500),
proving that the ancestor sets `an(j)` and the standardized Ancestral Impulse-Response matrix
`F̃` are uniquely and recursively recovered from `(α, Γ*)`.

## Main declarations

- `Papers.arxiv_2604_04118.HTHSCM.an_eq_setOf_stdCTC_eq_one`,
  `Papers.arxiv_2604_04118.HTHSCM.anFinset_eq_filter_stdCTC`,
  `Papers.arxiv_2604_04118.HTHSCM.card_anFinset_eq_sum_stdCTC`:
  Lemma 9 identifying `an(j)` and `|an(j)|` from `Γ*`.
- `Papers.arxiv_2604_04118.ctcAnFinset`,
  `Papers.arxiv_2604_04118.recoverStdAirFromCTC`: Algorithm 1 reconstructing
  `F̃` recursively from `(α, Γ*)` in increasing order of ancestor set cardinality (with the
  `α`-power update required when `α ≠ 1`).
- `Papers.arxiv_2604_04118.HTHSCM.recoverStdAirFromCTC_apply_stdCTCMatrix`,
  `Papers.arxiv_2604_04118.HTHSCM.recoverStdAirFromCTC_stdCTCMatrix`:
  Proposition 10 proving that Algorithm 1 recovers `F̃` from `(α, Γ*)`.
- `Papers.arxiv_2604_04118.HTHSCM.recoverStdAirFromCTC_one_apply_stdCTCMatrix`:
  shows that the unpowered (`α = 1`) recursion recovers `F̃_{ji}^α` rather than `F̃_{ji}`.

## Source correspondence

- `main.tex`:
  - Lemma 9 (lines 453–466):
    `HTHSCM.an_eq_setOf_stdCTC_eq_one`, `HTHSCM.anFinset_eq_filter_stdCTC`,
    `HTHSCM.card_anFinset_eq_sum_stdCTC`.
  - Algorithm 1 (lines 431–446): `ctcAnFinset`, `recoverStdAirFromCTC`.
  - Proposition 10 (lines 472–499):
    `HTHSCM.recoverStdAirFromCTC_apply_stdCTCMatrix`,
    `HTHSCM.recoverStdAirFromCTC_stdCTCMatrix`.

## Formalization Notes

- In Algorithm 1 (line 441) and Proposition 10 (lines 480–483),
  `main.tex` omits the `α`-th power in the update step; `recoverStdAirFromCTC` takes `α` and uses
  the exact `α`-powered update `(Γ*_{ij} - ∑_{k ∈ an(j)} F̃_{ki}^α)^(1 / α)` (indeed `F̃` is
  not identifiable from `Γ*` alone without `α`, as `(α = 1, F̃_{0,1} = 1/2)` and
  `(α = 2, F̃_{0,1} = 1/√2)` yield the same `Γ*`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Relation Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2604_04118

/-! ### 1. Algorithm 1: Recursive Recovery of `F̃` from `Γ*` -/

section Algorithm1

/-- CTC-inferred strict ancestor set `{i ∈ V \ {j} : Γ_{ij} = 1}` of node `j`. -/
noncomputable def ctcAnFinset {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : Matrix V V ℝ) (j : V) : Finset V := by
  classical
  exact (Finset.univ.erase j).filter fun i ↦ Γ i j = 1

/-- CTC-inferred weak descendant relation `i = j ∨ Γ_{ji} = 1`. -/
def isCTCDescendant {V : Type*} (Γ : Matrix V V ℝ) (j i : V) : Prop :=
  i = j ∨ Γ j i = 1

/-- Row-wise recursive step for Algorithm 1 at node `j`, ordered by ancestor
set cardinality `ν = |an(j)|`. -/
noncomputable def recoverStdAirRow {V : Type*} [Fintype V] [DecidableEq V]
    (α : ℝ) (Γ : Matrix V V ℝ) : V → V → ℝ :=
  WellFounded.fix (measure (fun j : V ↦ (ctcAnFinset Γ j).card)).wf
    fun j rec i ↦ by
      classical
      exact if isCTCDescendant Γ j i then
        (Γ i j - ∑ k ∈ ctcAnFinset Γ j,
          (if hk : (ctcAnFinset Γ k).card < (ctcAnFinset Γ j).card then
            rec k hk i
          else 0) ^ α) ^ (1 / α)
      else 0

/-- Algorithm 1: population-level recovery of the standardized AIR matrix `F̃`
from the tail index `α` and standardized CTC matrix `Γ*`. -/
noncomputable def recoverStdAirFromCTC {V : Type*} [Fintype V] [DecidableEq V]
    (α : ℝ) (Γ : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of (recoverStdAirRow α Γ)

theorem recoverStdAirFromCTC_apply {V : Type*} [Fintype V] [DecidableEq V]
    (α : ℝ) (Γ : Matrix V V ℝ) (j i : V) :
    recoverStdAirFromCTC α Γ j i =
      by
        classical
        exact if isCTCDescendant Γ j i then
          (Γ i j - ∑ k ∈ ctcAnFinset Γ j,
            (if (ctcAnFinset Γ k).card < (ctcAnFinset Γ j).card then
              recoverStdAirFromCTC α Γ k i
            else 0) ^ α) ^ (1 / α)
        else 0 := by
  classical
  simp only [recoverStdAirFromCTC, Matrix.of_apply]
  conv_lhs => rw [recoverStdAirRow, WellFounded.fix_eq]
  split_ifs with hdesc
  · congr 1
  · rfl

end Algorithm1

/-! ### 2. Ancestor Set Identification and Proposition 10 -/

namespace HTHSCM

section Identifiability

variable {V : Type*} [Fintype V] [DecidableEq V] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}

/-- Lemma 9 (set identity): for every node `j ∈ V`,
`an(j) = {i ∈ V \ {j} : Γ*_{ij} = 1}`. -/
theorem an_eq_setOf_stdCTC_eq_one (M : HTHSCM V Ω μ) (j : V) :
    an M.D j = {i : V | i ≠ j ∧ M.stdCTC i j = 1} := by
  ext i
  simp only [mem_an_iff_mem_An_and_ne M.acyclic, mem_ofPred_eq, M.stdCTC_eq_one_iff_mem_An,
    and_comm]

/-- Finite-set form of Lemma 9:
`anFinset(j) = {i ∈ univ \ {j} : Γ*_{ij} = 1}`. -/
theorem anFinset_eq_filter_stdCTC (M : HTHSCM V Ω μ) (j : V) :
    anFinset M.D j =
      by
        classical
        exact (Finset.univ.erase j).filter fun i ↦ M.stdCTC i j = 1 := by
  classical
  ext i
  simp only [mem_anFinset_iff, M.an_eq_setOf_stdCTC_eq_one j, mem_ofPred_eq, Finset.mem_filter,
    Finset.mem_erase, Finset.mem_univ, and_true]

/-- Lemma 9 (cardinality formula):
`|an(j)| = ∑_{i ∈ V \ {j}} 1{Γ*_{ij} = 1}`. -/
theorem card_anFinset_eq_sum_stdCTC (M : HTHSCM V Ω μ) (j : V) :
    (anFinset M.D j).card =
      ∑ i ∈ Finset.univ.erase j, if M.stdCTC i j = 1 then 1 else 0 := by
  classical
  rw [M.anFinset_eq_filter_stdCTC j, Finset.card_filter]

/-- Coincidence of the CTC-inferred ancestor finset with `anFinset M.D j`. -/
theorem ctcAnFinset_stdCTCMatrix (M : HTHSCM V Ω μ) (j : V) :
    ctcAnFinset M.stdCTCMatrix j = anFinset M.D j := by
  classical
  rw [M.anFinset_eq_filter_stdCTC j]
  ext i
  simp [ctcAnFinset]

/-- Characterization of the weak descendant set `De(j)` from `Γ*`:
`i ∈ De(j) ↔ i = j ∨ Γ*_{ji} = 1`. -/
theorem De_eq_setOf_stdCTC (M : HTHSCM V Ω μ) (j : V) :
    De M.D j = {i : V | i = j ∨ M.stdCTC j i = 1} := by
  ext i
  rw [mem_De_iff_mem_An, An_eq_insert_an, mem_insert_iff, M.an_eq_setOf_stdCTC_eq_one i,
    mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨_, h1⟩)
    · exact Or.inl rfl
    · exact Or.inr h1
  · rintro (rfl | h1)
    · exact Or.inl rfl
    · by_cases hij : j = i
      · exact Or.inl hij
      · exact Or.inr ⟨hij, h1⟩

/-- Equivalence of `isCTCDescendant M.stdCTCMatrix j i` with `i ∈ De(j)` (and `j ∈ An(i)`). -/
theorem isCTCDescendant_stdCTCMatrix_iff (M : HTHSCM V Ω μ) (j i : V) :
    isCTCDescendant M.stdCTCMatrix j i ↔ j ∈ An M.D i := by
  rw [← mem_De_iff_mem_An, M.De_eq_setOf_stdCTC j]
  simp [isCTCDescendant]

private lemma AnFinset_eq_insert_anFinset (M : HTHSCM V Ω μ) (j : V) :
    AnFinset M.D j = insert j (anFinset M.D j) := by
  ext h
  simp only [mem_AnFinset_iff, Finset.mem_insert, mem_anFinset_iff, An_eq_insert_an, mem_insert_iff]

/-- Proposition 10 (entrywise form): Algorithm 1 recovers every
entry `F̃_{ji}` of the standardized AIR matrix from `(α, Γ*)`. -/
theorem recoverStdAirFromCTC_apply_stdCTCMatrix (M : HTHSCM V Ω μ) (j i : V) :
    recoverStdAirFromCTC M.α M.stdCTCMatrix j i = M.stdAirMatrix j i := by
  classical
  induction j using (measure (fun v : V ↦ (anFinset M.D v).card)).wf.induction with
  | h j ih =>
    rw [recoverStdAirFromCTC_apply]
    by_cases hj : j ∈ An M.D i
    · have hdesc : isCTCDescendant M.stdCTCMatrix j i :=
        (M.isCTCDescendant_stdCTCMatrix_iff j i).mpr hj
      simp only [hdesc, ↓reduceIte]
      have hsum_rec : ∑ k ∈ ctcAnFinset M.stdCTCMatrix j,
          (if (ctcAnFinset M.stdCTCMatrix k).card < (ctcAnFinset M.stdCTCMatrix j).card then
            recoverStdAirFromCTC M.α M.stdCTCMatrix k i
          else 0) ^ M.α =
          ∑ k ∈ anFinset M.D j, M.stdAirMatrix k i ^ M.α := by
        simp only [M.ctcAnFinset_stdCTCMatrix]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_an : k ∈ an M.D j := mem_anFinset_iff.mp hk
        have hlt : (anFinset M.D k).card < (anFinset M.D j).card :=
          card_anFinset_lt_of_mem_an M.acyclic hk_an
        simp only [hlt, ↓reduceIte, ih k hlt]
      rw [hsum_rec]
      have hinter : AnFinset M.D j ∩ AnFinset M.D i = AnFinset M.D j := by
        ext h
        simp only [Finset.mem_inter, mem_AnFinset_iff]
        exact ⟨fun h1 ↦ h1.1, fun hhj ↦ ⟨hhj, An_subset_An_of_mem_An hj hhj⟩⟩
      have hgamma : M.stdCTCMatrix i j =
          M.stdAirMatrix j i ^ M.α + ∑ k ∈ anFinset M.D j, M.stdAirMatrix k i ^ M.α := by
        rw [stdCTCMatrix_apply, M.stdCTC_eq_sum_stdAirMatrix_rpow, hinter,
          M.AnFinset_eq_insert_anFinset j,
          Finset.sum_insert (by simp [mem_anFinset_iff, not_mem_an_self M.acyclic j])]
      rw [hgamma, add_sub_cancel_right, ← Real.rpow_mul (M.stdAirMatrix_nonneg j i),
        mul_one_div_cancel M.α_pos.ne', Real.rpow_one]
    · have hnot_desc : ¬ isCTCDescendant M.stdCTCMatrix j i := by
        rwa [M.isCTCDescendant_stdCTCMatrix_iff j i]
      simp only [hnot_desc, ↓reduceIte, M.stdAirMatrix_of_not_mem_An hj]

/-- Proposition 10 (matrix form): Algorithm 1 recovers the
standardized AIR matrix `F̃` from `(α, Γ*)`. -/
theorem recoverStdAirFromCTC_stdCTCMatrix (M : HTHSCM V Ω μ) :
    recoverStdAirFromCTC M.α M.stdCTCMatrix = Matrix.of M.stdAirMatrix := by
  ext j i
  exact M.recoverStdAirFromCTC_apply_stdCTCMatrix j i

/-- Without `α`, the unpowered Algorithm 1 recursion (`recoverStdAirFromCTC 1 Γ*`) recovers
the `α`-powered standardized AIR entries `F̃_{ji}^α` rather than `F̃_{ji}`. -/
theorem recoverStdAirFromCTC_one_apply_stdCTCMatrix (M : HTHSCM V Ω μ) (j i : V) :
    recoverStdAirFromCTC 1 M.stdCTCMatrix j i = M.stdAirMatrix j i ^ M.α := by
  classical
  induction j using (measure (fun v : V ↦ (anFinset M.D v).card)).wf.induction with
  | h j ih =>
    rw [recoverStdAirFromCTC_apply]
    by_cases hj : j ∈ An M.D i
    · have hdesc : isCTCDescendant M.stdCTCMatrix j i :=
        (M.isCTCDescendant_stdCTCMatrix_iff j i).mpr hj
      simp only [hdesc, ↓reduceIte, Real.rpow_one, div_one]
      have hsum_rec : ∑ k ∈ ctcAnFinset M.stdCTCMatrix j,
          (if (ctcAnFinset M.stdCTCMatrix k).card < (ctcAnFinset M.stdCTCMatrix j).card then
            recoverStdAirFromCTC 1 M.stdCTCMatrix k i
          else 0) =
          ∑ k ∈ anFinset M.D j, M.stdAirMatrix k i ^ M.α := by
        simp only [M.ctcAnFinset_stdCTCMatrix]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_an : k ∈ an M.D j := mem_anFinset_iff.mp hk
        have hlt : (anFinset M.D k).card < (anFinset M.D j).card :=
          card_anFinset_lt_of_mem_an M.acyclic hk_an
        simp only [hlt, ↓reduceIte, ih k hlt]
      rw [hsum_rec]
      have hinter : AnFinset M.D j ∩ AnFinset M.D i = AnFinset M.D j := by
        ext h
        simp only [Finset.mem_inter, mem_AnFinset_iff]
        exact ⟨fun h1 ↦ h1.1, fun hhj ↦ ⟨hhj, An_subset_An_of_mem_An hj hhj⟩⟩
      have hgamma : M.stdCTCMatrix i j =
          M.stdAirMatrix j i ^ M.α + ∑ k ∈ anFinset M.D j, M.stdAirMatrix k i ^ M.α := by
        rw [stdCTCMatrix_apply, M.stdCTC_eq_sum_stdAirMatrix_rpow, hinter,
          M.AnFinset_eq_insert_anFinset j,
          Finset.sum_insert (by simp [mem_anFinset_iff, not_mem_an_self M.acyclic j])]
      rw [hgamma, add_sub_cancel_right]
    · have hnot_desc : ¬ isCTCDescendant M.stdCTCMatrix j i := by
        rwa [M.isCTCDescendant_stdCTCMatrix_iff j i]
      simp only [hnot_desc, ↓reduceIte, M.stdAirMatrix_of_not_mem_An hj,
        Real.zero_rpow M.α_pos.ne']

end Identifiability

end HTHSCM

end Papers.arxiv_2604_04118
