module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shutao Tang and Zixuan Zhao,
   "A note on the rectangular Schoenberg-Whitney theorem for clamped B-splines",
   arXiv:2610.24425 (v1), https://arxiv.org/abs/2610.24425.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.BSplineSupport
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Problem Definition and Clamped B-Spline Preliminaries

Problem formulation, clamped endpoint conventions, collocation linear systems, reduced knot
vectors obtained by deleting interior knot occurrences, and the cubic B-spline support
illustration from Shutao Tang and Zixuan Zhao, *A note on the rectangular Schoenberg-Whitney
theorem for clamped B-splines* (`arXiv:2610.24425v1`).

1. **Unit-interval data parameters (`Papers.arxiv_2610_24425.IsUnitDataSites`)**: strictly
   increasing data sites $0 = t_0 < t_1 < \dots < t_s = 1$, nondegeneracy $1 \le s$, closed-interval
   containment $t_j \in [0, 1]$, open-interval characterization $t_j \in (0, 1)$ for interior
   indices $1 \le j \le s - 1$, and uniform data-site inhabitation `uniformUnitDataSites`.
2. **Endpoint conventions and collocation boundary rows**: Kronecker-delta evaluations
   $N_{i,p}^{\mathbf{U}}(0) = \delta_{i,0}$ and $N_{i,p}^{\mathbf{U}}(1) = \delta_{i,m}$,
   left-limit convergence at $t = 1$, unified positivity on $\mathbb{R}$, and coordinate-vector
   characterizations of the first and last rows of `BSpline.finCollocationMatrix`.
3. **Collocation interpolation system $\mathbf{A}\mathbf{P} = \mathbf{Q}$**: clamped B-spline
   curves `finClampedCurve`, row-rank upper bound $\mathrm{rank}(\mathbf{A}) \le s + 1$,
   equivalence between universal solvability of $\mathbf{A}\mathbf{P} = \mathbf{Q}$ (both scalar
   and in $\mathbb{R}^d$ for $d \ge 1$, as well as in `BSpline.finClampedSplineSpace`) and full
   row rank $\mathrm{rank}(\mathbf{A}) = s + 1$, and equivalence between unique solvability and
   invertibility in the square case $m = s$.
4. **Reduced knot vectors via interior knot deletion (`IsDeletedInteriorKnots`)**:
   equivalence between deleting $m - s$ interior knot occurrences from a clamped knot vector
   $\mathbf{U}$ to form a clamped vector $\bar{\mathbf{U}}$ and `BSpline.IsClampedSubseq`, together
   with the knot-multiplicity characterization and inheritance of interior multiplicity bounds.
5. **Cubic B-spline support illustration**: the degree-$3$ clamped knot vector
   $\mathbf{U} = (0, 0, 0, 0, \tfrac{1}{3}, \tfrac{4}{5}, 1, 1, 1, 1)$ (`cubicFigureKnots`)
   and exact endpoint values, positivity loci, and closed supports of $N_{0,3}^{\mathbf{U}}$ and
   $N_{5,3}^{\mathbf{U}}$.

## Main declarations

* `Papers.arxiv_2610_24425.IsUnitDataSites`, `Papers.arxiv_2610_24425.isUnitDataSites_iff`,
  `Papers.arxiv_2610_24425.uniformUnitDataSites`,
  `Papers.arxiv_2610_24425.isUnitDataSites_uniformUnitDataSites`
* `Papers.arxiv_2610_24425.finClampedBasis_eval_zero_eq_kronecker`,
  `Papers.arxiv_2610_24425.finClampedBasis_eval_one_eq_kronecker`,
  `Papers.arxiv_2610_24425.tendsto_finClampedBasis_nhdsWithin_one`,
  `Papers.arxiv_2610_24425.finClampedBasis_pos_iff_unit`,
  `Papers.arxiv_2610_24425.finCollocationMatrix_row_zero`,
  `Papers.arxiv_2610_24425.finCollocationMatrix_row_last`,
  `Papers.arxiv_2610_24425.IsUnitDataSites.finCollocationMatrix_pos_iff_of_interior`
* `Papers.arxiv_2610_24425.finClampedCurve`,
  `Papers.arxiv_2610_24425.rank_finCollocationMatrix_le`,
  `Papers.arxiv_2610_24425.forall_exists_mulVec_finCollocationMatrix_iff_rank_eq`,
  `Papers.arxiv_2610_24425.forall_exists_finClampedSplineSpace_interp_iff_rank_eq`,
  `Papers.arxiv_2610_24425.forall_exists_euclidean_finCollocationMatrix_iff_rank_eq`,
  `Papers.arxiv_2610_24425.existsUnique_mulVec_finCollocationMatrix_iff_isUnit`,
  `Papers.arxiv_2610_24425.existsUnique_euclidean_finCollocationMatrix_iff_isUnit`
* `Papers.arxiv_2610_24425.IsDeletedInteriorKnots`,
  `Papers.arxiv_2610_24425.isDeletedInteriorKnots_iff_isClampedSubseq`,
  `Papers.arxiv_2610_24425.isDeletedInteriorKnots_iff_mult_le`
* `Papers.arxiv_2610_24425.cubicFigureKnots`,
  `Papers.arxiv_2610_24425.isClampedFinKnot_cubicFigureKnots`,
  `Papers.arxiv_2610_24425.hasInteriorMultLe_cubicFigureKnots`,
  `Papers.arxiv_2610_24425.cubicFigureKnots_basis_first_and_last`

## Source correspondence

* Section 2, Subsection 2.1: `IsUnitDataSites`,
  `finClampedCurve`, `rank_finCollocationMatrix_le`,
  `forall_exists_mulVec_finCollocationMatrix_iff_rank_eq`,
  `forall_exists_euclidean_finCollocationMatrix_iff_rank_eq`,
  `existsUnique_mulVec_finCollocationMatrix_iff_isUnit`.
* Equation and Equation:
  `finClampedBasis_eval_zero_eq_kronecker`,
  `finClampedBasis_eval_one_eq_kronecker`,
  `tendsto_finClampedBasis_nhdsWithin_one`, `finClampedBasis_pos_iff_unit`,
  `finCollocationMatrix_row_zero`, `finCollocationMatrix_row_last`.
* Section 2, Subsection 2.2: `IsDeletedInteriorKnots`,
  `isDeletedInteriorKnots_iff_isClampedSubseq`,
  `isDeletedInteriorKnots_iff_mult_le`.
* Section 5, Figure 1: `cubicFigureKnots`,
  `isClampedFinKnot_cubicFigureKnots`, `hasInteriorMultLe_cubicFigureKnots`,
  `cubicFigureKnots_basis_first_and_last`,
  `closure_support_cubicFigureKnots_basis_zero`,
  `closure_support_cubicFigureKnots_basis_last`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_24425

open BSpline

/-! ### 1. Unit-Interval Data Sites (`0 = t_0 < t_1 < ... < t_s = 1`) -/

/-- Strictly increasing unit-interval data parameters $0 = t_0 < t_1 < \dots < t_s = 1$ indexed by
`Fin (s + 1)`. -/
def IsUnitDataSites {s : ℕ} (t : Fin (s + 1) → ℝ) : Prop :=
  StrictMono t ∧ t 0 = 0 ∧ t (Fin.last s) = 1

theorem isUnitDataSites_def {s : ℕ} (t : Fin (s + 1) → ℝ) :
    IsUnitDataSites t = (StrictMono t ∧ t 0 = 0 ∧ t (Fin.last s) = 1) := rfl

@[simp, grind =]
theorem isUnitDataSites_iff {s : ℕ} {t : Fin (s + 1) → ℝ} :
    IsUnitDataSites t ↔ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last s) = 1 := Iff.rfl

section UnitDataSitesAPI
variable {s : ℕ} {t : Fin (s + 1) → ℝ}

/-- Strict monotonicity of unit-interval data sites. -/
theorem IsUnitDataSites.strictMono (ht : IsUnitDataSites t) : StrictMono t := ht.1

/-- Monotonicity of unit-interval data sites. -/
theorem IsUnitDataSites.monotone (ht : IsUnitDataSites t) : Monotone t := ht.strictMono.monotone

/-- Injectivity of unit-interval data sites. -/
theorem IsUnitDataSites.injective (ht : IsUnitDataSites t) : Function.Injective t :=
  ht.strictMono.injective

/-- Left endpoint condition `t 0 = 0` for unit-interval data sites. -/
theorem IsUnitDataSites.zero_eq (ht : IsUnitDataSites t) : t 0 = 0 := ht.2.1

/-- Right endpoint condition `t (Fin.last s) = 1` for unit-interval data sites. -/
theorem IsUnitDataSites.last_eq (ht : IsUnitDataSites t) : t (Fin.last s) = 1 := ht.2.2

/-- Unit-interval data sites have at least two distinct parameters, so `1 ≤ s`. -/
theorem IsUnitDataSites.one_le (ht : IsUnitDataSites t) : 1 ≤ s := by
  by_contra hlt
  have hs0 : s = 0 := by omega
  subst hs0
  have hlast : (Fin.last 0 : Fin (0 + 1)) = 0 := Fin.ext rfl
  have h01 : (0 : ℝ) = 1 := ht.zero_eq.symm.trans (hlast ▸ ht.last_eq)
  norm_num at h01

/-- Every unit-interval data site lies in `Set.Icc 0 1`. -/
theorem IsUnitDataSites.mem_Icc (ht : IsUnitDataSites t) (j : Fin (s + 1)) :
    t j ∈ Set.Icc 0 1 :=
  ⟨ht.zero_eq ▸ ht.monotone (Fin.zero_le j), ht.last_eq ▸ ht.monotone (Fin.le_last j)⟩

/-- Every interior data site (`1 ≤ j.1` and `j.1 < s`) lies strictly inside `Set.Ioo 0 1`. -/
theorem IsUnitDataSites.mem_Ioo_of_interior (ht : IsUnitDataSites t) {j : Fin (s + 1)}
    (hj1 : 1 ≤ j.1) (hj2 : j.1 < s) : t j ∈ Set.Ioo 0 1 :=
  ⟨ht.zero_eq ▸ ht.strictMono (Fin.lt_def.mpr (by change 0 < j.1; omega)),
    ht.last_eq ▸ ht.strictMono (Fin.lt_def.mpr (by simpa [Fin.val_last] using hj2))⟩

/-- A unit-interval data site `t j` lies in `Set.Ioo 0 1` iff `1 ≤ j.1` and `j.1 < s`. -/
theorem IsUnitDataSites.mem_Ioo_iff (ht : IsUnitDataSites t) {j : Fin (s + 1)} :
    t j ∈ Set.Ioo 0 1 ↔ 1 ≤ j.1 ∧ j.1 < s := by
  refine ⟨fun hj ↦ ⟨?_, ?_⟩, fun ⟨hj1, hj2⟩ ↦ ht.mem_Ioo_of_interior hj1 hj2⟩
  · by_contra h0
    have hj0 : j = 0 := Fin.ext (by dsimp; omega)
    linarith [hj.1, hj0 ▸ ht.zero_eq]
  · by_contra hs
    have hjs : j = Fin.last s := Fin.ext (by have := j.isLt; dsimp; omega)
    linarith [hj.2, hjs ▸ ht.last_eq]

end UnitDataSitesAPI

/-- Uniformly spaced data sites $t_j = j / s$ on `[0, 1]` for `j : Fin (s + 1)`. -/
noncomputable def uniformUnitDataSites (s : ℕ) (j : Fin (s + 1)) : ℝ :=
  (j.1 : ℝ) / (s : ℝ)

theorem uniformUnitDataSites_def (s : ℕ) :
    uniformUnitDataSites s = fun j : Fin (s + 1) ↦ (j.1 : ℝ) / (s : ℝ) := rfl

@[simp, grind =]
theorem uniformUnitDataSites_apply (s : ℕ) (j : Fin (s + 1)) :
    uniformUnitDataSites s j = (j.1 : ℝ) / (s : ℝ) := rfl

/-- Uniformly spaced data sites `uniformUnitDataSites s` satisfy `IsUnitDataSites` for `1 ≤ s`. -/
theorem isUnitDataSites_uniformUnitDataSites {s : ℕ} (hs : 1 ≤ s) :
    IsUnitDataSites (uniformUnitDataSites s) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun i j hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp hij)) hs_pos,
    by simp, ?_⟩
  rw [uniformUnitDataSites_apply, Fin.val_last, div_self hs_pos.ne']

/-! ### 2. Endpoint Conventions and Boundary Collocation Rows -/

section EndpointConventions
variable {p m s : ℕ} {u : Fin (m + p + 2) → ℝ} {t : Fin (s + 1) → ℝ}

/-- Left-endpoint Kronecker-delta evaluation $N_{i,p}^{\mathbf{U}}(0) = \delta_{i,0}$ for a knot
vector clamped on `[0, 1]`. -/
theorem finClampedBasis_eval_zero_eq_kronecker (hu : IsClampedFinKnot u 0 1) (i : Fin (m + 1)) :
    finClampedBasis u i 0 = if i = 0 then 1 else 0 :=
  finClampedBasis_left hu i

/-- Right-endpoint Kronecker-delta evaluation $N_{i,p}^{\mathbf{U}}(1) = \delta_{i,m}$ for a knot
vector clamped on `[0, 1]`. -/
theorem finClampedBasis_eval_one_eq_kronecker (hu : IsClampedFinKnot u 0 1) (i : Fin (m + 1)) :
    finClampedBasis u i 1 = if i = Fin.last m then 1 else 0 :=
  finClampedBasis_right hu i

/-- Left-limit convergence $\lim_{x \to 1^-} N_{i,p}^{\mathbf{U}}(x) = \delta_{i,m}$ at the right
endpoint for a knot vector clamped on `[0, 1]`. -/
theorem tendsto_finClampedBasis_nhdsWithin_one (hu : IsClampedFinKnot u 0 1) (i : Fin (m + 1)) :
    Filter.Tendsto (finClampedBasis u i) (nhdsWithin 1 (Set.Iio 1))
      (nhds (if i = Fin.last m then 1 else 0)) :=
  finClampedBasis_right hu i ▸ tendsto_finClampedBasis_left_limit_right hu i

/-- Global positivity characterization of `finClampedBasis u i x` across all `x : ℝ` for a
continuous clamped knot vector (`1 ≤ p`, `HasInteriorMultLe u 0 1 p`) on `[0, 1]`. -/
theorem finClampedBasis_pos_iff_unit (hu : IsClampedFinKnot u 0 1) (hp : 1 ≤ p)
    (hmult : HasInteriorMultLe u 0 1 p) (i : Fin (m + 1)) (x : ℝ) :
    0 < finClampedBasis u i x ↔
      (x = 0 ∧ i = 0) ∨
      (x ∈ Set.Ioo 0 1 ∧ u ⟨i.1, by omega⟩ < x ∧ x < u ⟨i.1 + p + 1, by omega⟩) ∨
      (x = 1 ∧ i = Fin.last m) := by
  by_cases hx_mem : x ∈ Set.Icc (0 : ℝ) 1
  · rcases eq_or_lt_of_le hx_mem.1 with rfl | hx0
    · rw [finClampedBasis_eval_zero_eq_kronecker hu i]
      split_ifs with hi <;> simp [hi]
    · rcases eq_or_lt_of_le hx_mem.2 with rfl | hx1
      · rw [finClampedBasis_eval_one_eq_kronecker hu i]
        split_ifs with hi <;> simp [hi]
      · have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
        rw [finClampedBasis_pos_iff_of_mem_Ioo hu hp hmult hx_ioo i]
        simp [hx_ioo, hx0.ne', hx1.ne]
  · rw [finClampedBasis_eq_zero_of_notMem_Icc hu i hx_mem]
    refine ⟨fun h ↦ absurd h (lt_irrefl 0), ?_⟩
    rintro (⟨rfl, -⟩ | ⟨hx_ioo, -⟩ | ⟨rfl, -⟩)
    · exact False.elim (hx_mem ⟨le_rfl, zero_le_one⟩)
    · exact False.elim (hx_mem (Set.Ioo_subset_Icc_self hx_ioo))
    · exact False.elim (hx_mem ⟨zero_le_one, le_rfl⟩)

/-- First row of the collocation matrix `finCollocationMatrix u t` is the first coordinate row
`i ↦ if i = 0 then 1 else 0`. -/
theorem finCollocationMatrix_row_zero (hu : IsClampedFinKnot u 0 1) (ht : IsUnitDataSites t) :
    finCollocationMatrix u t 0 = fun i ↦ if i = 0 then 1 else 0 := by
  ext i
  rw [finCollocationMatrix_apply, ht.zero_eq, finClampedBasis_eval_zero_eq_kronecker hu i]

/-- Entrywise evaluation of row `0` of `finCollocationMatrix u t`. -/
theorem finCollocationMatrix_row_zero_apply (hu : IsClampedFinKnot u 0 1) (ht : IsUnitDataSites t)
    (i : Fin (m + 1)) :
    finCollocationMatrix u t 0 i = if i = 0 then 1 else 0 :=
  congr_fun (finCollocationMatrix_row_zero hu ht) i

/-- Last row of the collocation matrix `finCollocationMatrix u t` is the last coordinate row
`i ↦ if i = Fin.last m then 1 else 0`. -/
theorem finCollocationMatrix_row_last (hu : IsClampedFinKnot u 0 1) (ht : IsUnitDataSites t) :
    finCollocationMatrix u t (Fin.last s) = fun i ↦ if i = Fin.last m then 1 else 0 := by
  ext i
  rw [finCollocationMatrix_apply, ht.last_eq, finClampedBasis_eval_one_eq_kronecker hu i]

/-- Entrywise evaluation of row `Fin.last s` of `finCollocationMatrix u t`. -/
theorem finCollocationMatrix_row_last_apply (hu : IsClampedFinKnot u 0 1) (ht : IsUnitDataSites t)
    (i : Fin (m + 1)) :
    finCollocationMatrix u t (Fin.last s) i = if i = Fin.last m then 1 else 0 :=
  congr_fun (finCollocationMatrix_row_last hu ht) i

/-- Every row of `finCollocationMatrix u t` sums to `1` when `u` is clamped on `[0, 1]` and `t`
consists of unit-interval data sites. -/
theorem IsUnitDataSites.sum_finCollocationMatrix_row_eq_one (ht : IsUnitDataSites t)
    (hu : IsClampedFinKnot u 0 1) (j : Fin (s + 1)) :
    ∑ i : Fin (m + 1), finCollocationMatrix u t j i = 1 :=
  sum_finClampedBasis_eq_one hu (ht.mem_Icc j)

/-- Interior-row positivity characterization for `finCollocationMatrix u t`: for `1 ≤ j.1` and
`j.1 < s`, the `(j, i)` entry is positive iff `u i < t j < u (i + p + 1)`. -/
theorem IsUnitDataSites.finCollocationMatrix_pos_iff_of_interior (ht : IsUnitDataSites t)
    (hu : IsClampedFinKnot u 0 1) (hp : 1 ≤ p) (hmult : HasInteriorMultLe u 0 1 p)
    {j : Fin (s + 1)} (hj1 : 1 ≤ j.1) (hj2 : j.1 < s) (i : Fin (m + 1)) :
    0 < finCollocationMatrix u t j i ↔
      u ⟨i.1, by omega⟩ < t j ∧ t j < u ⟨i.1 + p + 1, by omega⟩ :=
  finClampedBasis_pos_iff_of_mem_Ioo hu hp hmult (ht.mem_Ioo_of_interior hj1 hj2) i

end EndpointConventions

/-! ### 3. Collocation Interpolation System $\mathbf{A}\mathbf{P} = \mathbf{Q}$ -/

/-- Clamped degree-`p` B-spline curve $C(x) = \sum_{i=0}^m N_{i,p}^{\mathbf{U}}(x) \mathbf{P}_i$
in an `ℝ`-module `E` with control points `ctrl : Fin (m + 1) → E`. -/
noncomputable def finClampedCurve {p m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : Fin (m + p + 2) → ℝ) (ctrl : Fin (m + 1) → E) (x : ℝ) : E :=
  ∑ i : Fin (m + 1), finClampedBasis u i x • ctrl i

theorem finClampedCurve_def {p m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : Fin (m + p + 2) → ℝ) (ctrl : Fin (m + 1) → E) :
    finClampedCurve u ctrl = fun x ↦ ∑ i : Fin (m + 1), finClampedBasis u i x • ctrl i := rfl

@[simp, grind =]
theorem finClampedCurve_apply {p m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : Fin (m + p + 2) → ℝ) (ctrl : Fin (m + 1) → E) (x : ℝ) :
    finClampedCurve u ctrl x = ∑ i : Fin (m + 1), finClampedBasis u i x • ctrl i := rfl

/-- Left-endpoint interpolation `finClampedCurve u ctrl 0 = ctrl 0` for `IsClampedFinKnot u 0 1`. -/
theorem finClampedCurve_eval_zero {p m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1) (ctrl : Fin (m + 1) → E) :
    finClampedCurve u ctrl 0 = ctrl 0 := by
  rw [finClampedCurve_apply, Finset.sum_eq_single 0]
  · rw [finClampedBasis_eval_zero_eq_kronecker hu 0, ite_eq_left rfl, one_smul]
  · intro i _ hi
    rw [finClampedBasis_eval_zero_eq_kronecker hu i, ite_eq_right hi, zero_smul]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- Right-endpoint interpolation `finClampedCurve u ctrl 1 = ctrl (Fin.last m)` for
`IsClampedFinKnot u 0 1`. -/
theorem finClampedCurve_eval_one {p m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {u : Fin (m + p + 2) → ℝ} (hu : IsClampedFinKnot u 0 1) (ctrl : Fin (m + 1) → E) :
    finClampedCurve u ctrl 1 = ctrl (Fin.last m) := by
  rw [finClampedCurve_apply, Finset.sum_eq_single (Fin.last m)]
  · rw [finClampedBasis_eval_one_eq_kronecker hu (Fin.last m), ite_eq_left rfl, one_smul]
  · intro i _ hi
    rw [finClampedBasis_eval_one_eq_kronecker hu i, ite_eq_right hi, zero_smul]
  · intro h; exact absurd (Finset.mem_univ (Fin.last m)) h

/-- Coordinatewise evaluation of `finClampedCurve` in `EuclideanSpace ℝ (Fin d)` at data site `t j`
agrees with matrix-vector multiplication by `finCollocationMatrix u t`. -/
theorem finClampedCurve_euclidean_eval_site {p m s d : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (P : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin (s + 1))
    (r : Fin d) :
    finClampedCurve u P (t j) r = (finCollocationMatrix u t).mulVec (fun i ↦ P i r) j := by
  simp [Matrix.mulVec, dotProduct]

/-- Row-count upper bound `(finCollocationMatrix u t).rank ≤ s + 1`. -/
theorem rank_finCollocationMatrix_le {p m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) :
    (finCollocationMatrix u t).rank ≤ s + 1 :=
  (finCollocationMatrix u t).rank_le_height

/-- Column-count upper bound `(finCollocationMatrix u t).rank ≤ m + 1`. -/
theorem rank_finCollocationMatrix_le_cols {p m s : ℕ} (u : Fin (m + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) :
    (finCollocationMatrix u t).rank ≤ m + 1 :=
  (finCollocationMatrix u t).rank_le_width

/-- **Universal scalar solvability vs. full row rank**: the collocation system
`(finCollocationMatrix u t).mulVec pVec = q` is solvable for every data vector `q : Fin (s + 1) → ℝ`
if and only if `finCollocationMatrix u t` has full row rank `s + 1`. -/
theorem forall_exists_mulVec_finCollocationMatrix_iff_rank_eq {p m s : ℕ}
    (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) :
    (∀ q : Fin (s + 1) → ℝ, ∃ pVec : Fin (m + 1) → ℝ,
      (finCollocationMatrix u t).mulVec pVec = q) ↔
      (finCollocationMatrix u t).rank = s + 1 := by
  change Function.Surjective (finCollocationMatrix u t).mulVec ↔ _
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]

/-- **Spline-space interpolation vs. full row rank**: every data assignment `q : Fin (s + 1) → ℝ`
at sites `t` is interpolated by some spline in `finClampedSplineSpace u` if and only if
`finCollocationMatrix u t` has full row rank `s + 1`. -/
theorem forall_exists_finClampedSplineSpace_interp_iff_rank_eq {p m s : ℕ}
    (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) :
    (∀ q : Fin (s + 1) → ℝ, ∃ g ∈ finClampedSplineSpace u, ∀ j : Fin (s + 1), g (t j) = q j) ↔
      (finCollocationMatrix u t).rank = s + 1 := by
  rw [← forall_exists_mulVec_finCollocationMatrix_iff_rank_eq]
  refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨g, hg, hgt⟩ := h q
    obtain ⟨c, rfl⟩ := (mem_finClampedSplineSpace_iff u g).mp hg
    refine ⟨c, funext fun j ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hgt j
  · obtain ⟨c, hc⟩ := h q
    refine ⟨∑ i : Fin (m + 1), c i • finClampedBasis u i,
      (mem_finClampedSplineSpace_iff u _).mpr ⟨c, rfl⟩, fun j ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hc j

/-- **Universal Euclidean control-point solvability vs. full row rank**: for ambient dimension
`1 ≤ d`, the B-spline curve interpolation system $\mathbf{A}\mathbf{P} = \mathbf{Q}$ in
`EuclideanSpace ℝ (Fin d)` is solvable for every data tuple
`Q : Fin (s + 1) → EuclideanSpace ℝ (Fin d)` iff `(finCollocationMatrix u t).rank = s + 1`. -/
theorem forall_exists_euclidean_finCollocationMatrix_iff_rank_eq {p m s d : ℕ} (hd : 1 ≤ d)
    (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) :
    (∀ Q : Fin (s + 1) → EuclideanSpace ℝ (Fin d),
      ∃ P : Fin (m + 1) → EuclideanSpace ℝ (Fin d),
        ∀ j : Fin (s + 1), ∑ i : Fin (m + 1), finCollocationMatrix u t j i • P i = Q j) ↔
      (finCollocationMatrix u t).rank = s + 1 := by
  rw [← forall_exists_mulVec_finCollocationMatrix_iff_rank_eq]
  refine ⟨fun h q ↦ ?_, fun h Q ↦ ?_⟩
  · let r₀ : Fin d := ⟨0, hd⟩
    let Q : Fin (s + 1) → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ WithLp.toLp 2 fun r ↦ if r = r₀ then q j else 0
    obtain ⟨P, hP⟩ := h Q
    refine ⟨fun i ↦ P i r₀, funext fun j ↦ ?_⟩
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r₀) (hP j)
    simpa [Q, Matrix.mulVec, dotProduct] using hj
  · choose c hc using fun r : Fin d ↦ h (fun j ↦ Q j r)
    refine ⟨fun i ↦ WithLp.toLp 2 (fun r ↦ c r i), fun j ↦ ?_⟩
    ext r
    simpa [Matrix.mulVec, dotProduct] using congr_fun (hc r) j

/-- Curve-form restatement of `forall_exists_euclidean_finCollocationMatrix_iff_rank_eq` via
`BSpline.finClampedCurve`. -/
theorem forall_exists_finClampedCurve_interp_iff_rank_eq {p m s d : ℕ} (hd : 1 ≤ d)
    (u : Fin (m + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) :
    (∀ Q : Fin (s + 1) → EuclideanSpace ℝ (Fin d),
      ∃ P : Fin (m + 1) → EuclideanSpace ℝ (Fin d),
        ∀ j : Fin (s + 1), finClampedCurve u P (t j) = Q j) ↔
      (finCollocationMatrix u t).rank = s + 1 :=
  forall_exists_euclidean_finCollocationMatrix_iff_rank_eq hd u t

/-- **Unique solvability vs. nonsingularity in the square case (`m = s`)**: for a square
collocation matrix `finCollocationMatrix u t` (`u : Fin (s + p + 2) → ℝ`), every data vector
`q : Fin (s + 1) → ℝ` admits a unique control vector `pVec : Fin (s + 1) → ℝ` solving
`(finCollocationMatrix u t).mulVec pVec = q` if and only if `IsUnit (finCollocationMatrix u t)`. -/
theorem existsUnique_mulVec_finCollocationMatrix_iff_isUnit {p s : ℕ}
    (u : Fin (s + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) :
    (∀ q : Fin (s + 1) → ℝ, ∃! pVec : Fin (s + 1) → ℝ,
      (finCollocationMatrix u t).mulVec pVec = q) ↔
      IsUnit (finCollocationMatrix u t) := by
  rw [← Function.bijective_iff_existsUnique, Function.Bijective,
    Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_surjective_iff_isUnit, and_self]

/-- **Unique Euclidean curve interpolation vs. nonsingularity in the square case (`m = s`)**: for
`1 ≤ d` and `u : Fin (s + p + 2) → ℝ`, every data tuple `Q : Fin (s + 1) → EuclideanSpace ℝ (Fin d)`
admits a unique interpolating control polygon `P` if and only if
`IsUnit (finCollocationMatrix u t)`. -/
theorem existsUnique_euclidean_finCollocationMatrix_iff_isUnit {p s d : ℕ} (hd : 1 ≤ d)
    (u : Fin (s + p + 2) → ℝ) (t : Fin (s + 1) → ℝ) :
    (∀ Q : Fin (s + 1) → EuclideanSpace ℝ (Fin d),
      ∃! P : Fin (s + 1) → EuclideanSpace ℝ (Fin d),
        ∀ j : Fin (s + 1), finClampedCurve u P (t j) = Q j) ↔
      IsUnit (finCollocationMatrix u t) := by
  rw [← existsUnique_mulVec_finCollocationMatrix_iff_isUnit]
  refine ⟨fun h q ↦ ?_, fun h Q ↦ ?_⟩
  · let r₀ : Fin d := ⟨0, hd⟩
    let Q : Fin (s + 1) → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ WithLp.toLp 2 fun r ↦ if r = r₀ then q j else 0
    obtain ⟨P, hP_eq, hP_uniq⟩ := h Q
    refine ⟨fun i ↦ P i r₀, funext fun j ↦ ?_, fun c hc ↦ ?_⟩
    · have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r₀) (hP_eq j)
      simpa [Q, Matrix.mulVec, dotProduct] using hj
    · let P' : Fin (s + 1) → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ WithLp.toLp 2 fun r ↦ if r = r₀ then c i else P i r
      have hP' : ∀ j : Fin (s + 1), finClampedCurve u P' (t j) = Q j := fun j ↦ by
        ext r
        rw [finClampedCurve_euclidean_eval_site]
        by_cases hr : r = r₀
        · subst hr
          simpa [P', Q] using congr_fun hc j
        · have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) (hP_eq j)
          simpa [P', hr, Matrix.mulVec, dotProduct] using hj
      have heq := hP_uniq P' hP'
      funext i
      simpa [P'] using congrArg (fun fn : Fin (s + 1) → EuclideanSpace ℝ (Fin d) ↦ fn i r₀) heq
  · have hcoord : ∀ r : Fin d, ∃! c : Fin (s + 1) → ℝ,
        (finCollocationMatrix u t).mulVec c = fun j ↦ Q j r := fun r ↦ h (fun j ↦ Q j r)
    choose c hc_eq hc_uniq using hcoord
    refine ⟨fun i ↦ WithLp.toLp 2 (fun r ↦ c r i), fun j ↦ ?_, fun P' hP' ↦ ?_⟩
    · ext r
      rw [finClampedCurve_euclidean_eval_site]
      exact congr_fun (hc_eq r) j
    · have hP'_coord : ∀ r : Fin d, (fun i ↦ P' i r) = c r := fun r ↦
        hc_uniq r (fun i ↦ P' i r) (funext fun j ↦ by
          rw [← finClampedCurve_euclidean_eval_site, hP' j])
      ext i r
      simpa using congr_fun (hP'_coord r) i

/-! ### 4. Reduced Knot Vectors via Deleting $m - s$ Interior Knot Occurrences -/

/-- `v : Fin (s + p + 2) → ℝ` is obtained from `u : Fin (m + p + 2) → ℝ` by deleting `m - s`
interior knot occurrences (`p + 1 ≤ d ≤ m`) while clamping the first `p + 1` knots to `0` and the
last `p + 1` knots to `1`. -/
def IsDeletedInteriorKnots {p s m : ℕ} (v : Fin (s + p + 2) → ℝ)
    (u : Fin (m + p + 2) → ℝ) : Prop :=
  Monotone v ∧
    (∀ k : Fin (s + p + 2), k.1 ≤ p → v k = 0) ∧
    (∀ k : Fin (s + p + 2), s + 1 ≤ k.1 → v k = 1) ∧
    ∃ D : Finset (Fin (m + p + 2)),
      D.card = m - s ∧
      (∀ d ∈ D, p + 1 ≤ d.1 ∧ d.1 ≤ m) ∧
      ∃ f : Fin (s + p + 2) → Fin (m + p + 2),
        StrictMono f ∧ Set.range f = (D : Set (Fin (m + p + 2)))ᶜ ∧ v = u ∘ f

theorem isDeletedInteriorKnots_def {p s m : ℕ} (v : Fin (s + p + 2) → ℝ)
    (u : Fin (m + p + 2) → ℝ) :
    IsDeletedInteriorKnots v u =
      (Monotone v ∧
        (∀ k : Fin (s + p + 2), k.1 ≤ p → v k = 0) ∧
        (∀ k : Fin (s + p + 2), s + 1 ≤ k.1 → v k = 1) ∧
        ∃ D : Finset (Fin (m + p + 2)),
          D.card = m - s ∧
          (∀ d ∈ D, p + 1 ≤ d.1 ∧ d.1 ≤ m) ∧
          ∃ f : Fin (s + p + 2) → Fin (m + p + 2),
            StrictMono f ∧ Set.range f = (D : Set (Fin (m + p + 2)))ᶜ ∧ v = u ∘ f) := rfl

@[simp, grind =]
theorem isDeletedInteriorKnots_iff {p s m : ℕ} {v : Fin (s + p + 2) → ℝ}
    {u : Fin (m + p + 2) → ℝ} :
    IsDeletedInteriorKnots v u ↔
      Monotone v ∧
        (∀ k : Fin (s + p + 2), k.1 ≤ p → v k = 0) ∧
        (∀ k : Fin (s + p + 2), s + 1 ≤ k.1 → v k = 1) ∧
        ∃ D : Finset (Fin (m + p + 2)),
          D.card = m - s ∧
          (∀ d ∈ D, p + 1 ≤ d.1 ∧ d.1 ≤ m) ∧
          ∃ f : Fin (s + p + 2) → Fin (m + p + 2),
            StrictMono f ∧ Set.range f = (D : Set (Fin (m + p + 2)))ᶜ ∧ v = u ∘ f := Iff.rfl

section DeletedInteriorKnotsAPI
variable {p s m : ℕ} {v : Fin (s + p + 2) → ℝ} {u : Fin (m + p + 2) → ℝ}

/-- Monotonicity of a reduced knot vector `IsDeletedInteriorKnots v u`. -/
theorem IsDeletedInteriorKnots.monotone (h : IsDeletedInteriorKnots v u) : Monotone v := h.1

/-- Left clamping `v k = 0` (`k.1 ≤ p`) of `IsDeletedInteriorKnots v u`. -/
theorem IsDeletedInteriorKnots.left_eq (h : IsDeletedInteriorKnots v u) {k : Fin (s + p + 2)}
    (hk : k.1 ≤ p) : v k = 0 := h.2.1 k hk

/-- Right clamping `v k = 1` (`s + 1 ≤ k.1`) of `IsDeletedInteriorKnots v u`. -/
theorem IsDeletedInteriorKnots.right_eq (h : IsDeletedInteriorKnots v u) {k : Fin (s + p + 2)}
    (hk : s + 1 ≤ k.1) : v k = 1 := h.2.2.1 k hk

/-- Every reduced knot vector `IsDeletedInteriorKnots v u` is an occurrence subsequence of `u`. -/
theorem IsDeletedInteriorKnots.isOccurrenceSubseq (h : IsDeletedInteriorKnots v u) :
    IsOccurrenceSubseq v u := by
  obtain ⟨_, _, _, _, _, _, f, hf, _, hvu⟩ := h
  exact ⟨f, hf, hvu⟩

/-- Degree bound `p ≤ s` forced by the disjoint `0`- and `1`-clamped blocks of
`IsDeletedInteriorKnots v u`. -/
theorem IsDeletedInteriorKnots.le_degree (h : IsDeletedInteriorKnots v u) : p ≤ s := by
  by_contra hlt
  have h0 : v ⟨p, by omega⟩ = 0 := h.left_eq le_rfl
  have h1 : v ⟨p, by omega⟩ = 1 := h.right_eq (by dsimp; omega)
  linarith

/-- Knot-count bound `s ≤ m` forced by `IsDeletedInteriorKnots v u`. -/
theorem IsDeletedInteriorKnots.le_knots (h : IsDeletedInteriorKnots v u) : s ≤ m := by
  obtain ⟨f, hf, _⟩ := h.isOccurrenceSubseq
  have hcard := Fintype.card_le_of_injective f hf.injective
  simp only [Fintype.card_fin] at hcard
  omega

/-- Every reduced knot vector `IsDeletedInteriorKnots v u` takes values in `Set.range u`. -/
theorem IsDeletedInteriorKnots.range_subset (h : IsDeletedInteriorKnots v u) :
    Set.range v ⊆ Set.range u := by
  obtain ⟨f, _, rfl⟩ := h.isOccurrenceSubseq
  exact Set.range_comp_subset_range f u

/-- **Equivalence between interior knot deletion and clamped occurrence subsequences**: under
`p ≤ s`, `s ≤ m`, and `IsClampedFinKnot u 0 1`, `v` is obtained by deleting `m - s` interior knot
occurrences from `u` if and only if `IsClampedSubseq v u 0 1`. -/
theorem isDeletedInteriorKnots_iff_isClampedSubseq (hps : p ≤ s) (hsm : s ≤ m)
    (hu : IsClampedFinKnot u 0 1) :
    IsDeletedInteriorKnots v u ↔ IsClampedSubseq v u 0 1 := by
  refine ⟨fun h ↦ (isClampedSubseq_iff_exists_strictMono hu hps).mpr
    ⟨h.monotone, h.2.1, h.2.2.1, h.isOccurrenceSubseq⟩, fun hsub ↦ ?_⟩
  obtain ⟨hv_mono, hv_left, hv_right, ⟨f, hf, hvu⟩⟩ :=
    (isClampedSubseq_iff_exists_strictMono hu hps).mp hsub
  let D : Finset (Fin (m + p + 2)) := Finset.univ \ Finset.univ.image f
  have hcard_sum :
      D.card + (Finset.univ.image f).card = (Finset.univ : Finset (Fin (m + p + 2))).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin, Finset.card_fin] at hcard_sum
  have hm_eq : m - s + (s + p + 2) = m + p + 2 := by
    rw [← add_assoc, ← add_assoc, Nat.sub_add_cancel hsm]
  have hd_card : D.card = m - s := Nat.add_right_cancel (hcard_sum.trans hm_eq.symm)
  have hd_int : ∀ d ∈ D, p + 1 ≤ d.1 ∧ d.1 ≤ m := fun d hd ↦ by
    have hd_not : ∀ k : Fin (s + p + 2), f k ≠ d := by
      simpa [D] using hd
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hk_eq := strictMono_comp_eq_left_of_clamped hu hv_left hf hvu
        (k := ⟨d.1, by omega⟩) (by dsimp; omega)
      exact hd_not ⟨d.1, by omega⟩ (Fin.ext hk_eq)
    · by_contra hge
      have hr_le : d.1 - (m + 1) ≤ p := by have := d.isLt; omega
      have hk_eq := strictMono_comp_eq_right_of_clamped hu hv_right hf hvu hr_le
      exact hd_not ⟨s + 1 + (d.1 - (m + 1)), by omega⟩ (Fin.ext (hk_eq.trans (by omega)))
  have hrange : Set.range f = (D : Set (Fin (m + p + 2)))ᶜ := by
    ext x
    simp [D]
  exact ⟨hv_mono, hv_left, hv_right, D, hd_card, hd_int, f, hf, hrange, hvu⟩

/-- **Multiplicity characterization of `IsDeletedInteriorKnots`**: under `p ≤ s`, `s ≤ m`, and
`IsClampedFinKnot u 0 1`, `v` arises by deleting `m - s` interior knot occurrences of `u` iff `v`
is monotone, `(p + 1)`-clamped at `0` and `1`, and satisfies `finKnotMult v τ ≤ finKnotMult u τ`
for every `τ : ℝ`. -/
theorem isDeletedInteriorKnots_iff_mult_le (hps : p ≤ s) (hsm : s ≤ m)
    (hu : IsClampedFinKnot u 0 1) :
    IsDeletedInteriorKnots v u ↔
      Monotone v ∧
        (∀ k : Fin (s + p + 2), k.1 ≤ p → v k = 0) ∧
        (∀ k : Fin (s + p + 2), s + 1 ≤ k.1 → v k = 1) ∧
        ∀ τ : ℝ, finKnotMult v τ ≤ finKnotMult u τ := by
  rw [isDeletedInteriorKnots_iff_isClampedSubseq hps hsm hu,
    isClampedSubseq_iff_exists_strictMono hu hps]
  refine ⟨fun ⟨hv, hL, hR, hocc⟩ ↦ ⟨hv, hL, hR, hocc.finKnotMult_le⟩,
    fun ⟨hv, hL, hR, hmult⟩ ↦
      ⟨hv, hL, hR, (isOccurrenceSubseq_iff_forall_finKnotMult_le hv hu.monotone).mpr hmult⟩⟩

/-- Deleting interior knot occurrences preserves the interior multiplicity bound
`HasInteriorMultLe · 0 1 p`. -/
theorem IsDeletedInteriorKnots.hasInteriorMultLe (hu : IsClampedFinKnot u 0 1)
    (hmult : HasInteriorMultLe u 0 1 p) (hd : IsDeletedInteriorKnots v u) :
    HasInteriorMultLe v 0 1 p :=
  ((isDeletedInteriorKnots_iff_isClampedSubseq hd.le_degree hd.le_knots hu).mp hd).hasInteriorMultLe
    hmult

end DeletedInteriorKnotsAPI

/-! ### 5. Cubic B-Spline Support Illustration (`p = 3, m = 5`) -/

/-- Clamped cubic knot vector $\mathbf{U} = (0, 0, 0, 0, \tfrac{1}{3}, \tfrac{4}{5}, 1, 1, 1, 1)$
of degree `p = 3` with `m + 1 = 6` basis functions (`m + p + 2 = 10` knots). -/
noncomputable def cubicFigureKnots : Fin 10 → ℝ :=
  ![0, 0, 0, 0, 1 / 3, 4 / 5, 1, 1, 1, 1]

theorem cubicFigureKnots_def :
    cubicFigureKnots = ![0, 0, 0, 0, 1 / 3, 4 / 5, 1, 1, 1, 1] := rfl

/-- `cubicFigureKnots` is a `(3 + 1)`-clamped knot vector on `[0, 1]` (`p = 3, m = 5`). -/
theorem isClampedFinKnot_cubicFigureKnots :
    IsClampedFinKnot (p := 3) (m := 5) cubicFigureKnots 0 1 := by
  refine ⟨fun i j hij ↦ ?_, fun k hk ↦ ?_, by norm_num [cubicFigureKnots],
    by norm_num [cubicFigureKnots], fun k hk ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [cubicFigureKnots] at hij ⊢ <;> norm_num
  · fin_cases k <;> simp [cubicFigureKnots] at hk ⊢
  · fin_cases k <;> simp [cubicFigureKnots] at hk ⊢

/-- Every interior value in `Set.Ioo 0 1` has multiplicity at most `3` in `cubicFigureKnots`. -/
theorem hasInteriorMultLe_cubicFigureKnots :
    HasInteriorMultLe cubicFigureKnots 0 1 3 := fun τ hτ ↦ by
  have hsub : (Finset.univ.filter fun k : Fin 10 ↦ cubicFigureKnots k = τ) ⊆ {4, 5} :=
    fun k hk ↦ by
      have hk' := (Finset.mem_filter.mp hk).2
      fin_cases k <;> simp [cubicFigureKnots] at hk' ⊢ <;> linarith [hτ.1, hτ.2]
  exact (Finset.card_le_card hsub).trans (by decide)

/-- Every basis function `finClampedBasis cubicFigureKnots i` (`i : Fin 6`) is continuous on
`Set.Icc 0 1`. -/
theorem continuousOn_cubicFigureKnots_basis (i : Fin 6) :
    ContinuousOn (finClampedBasis (p := 3) (m := 5) cubicFigureKnots i) (Set.Icc 0 1) :=
  continuousOn_finClampedBasis isClampedFinKnot_cubicFigureKnots (by decide)
    hasInteriorMultLe_cubicFigureKnots i

/-- Endpoint values and exact positivity intervals of the first cubic basis function
$N_{0,3}^{\mathbf{U}}$ and last cubic basis function $N_{5,3}^{\mathbf{U}}$ on `cubicFigureKnots`:
$N_{0,3}^{\mathbf{U}}(0) = 1$ with $\{x \in \mathbb{R} : N_{0,3}^{\mathbf{U}}(x) > 0\} = [0, 1/3)$,
and $N_{5,3}^{\mathbf{U}}(1) = 1$ with
$\{x \in \mathbb{R} : N_{5,3}^{\mathbf{U}}(x) > 0\} = (4/5, 1]$. -/
theorem cubicFigureKnots_basis_first_and_last :
    finClampedBasis (p := 3) (m := 5) cubicFigureKnots 0 0 = 1 ∧
      (∀ x : ℝ, 0 < finClampedBasis (p := 3) (m := 5) cubicFigureKnots 0 x ↔
        0 ≤ x ∧ x < 1 / 3) ∧
      finClampedBasis (p := 3) (m := 5) cubicFigureKnots (Fin.last 5) 1 = 1 ∧
      (∀ x : ℝ, 0 < finClampedBasis (p := 3) (m := 5) cubicFigureKnots (Fin.last 5) x ↔
        4 / 5 < x ∧ x ≤ 1) := by
  have hu := isClampedFinKnot_cubicFigureKnots
  have hm := hasInteriorMultLe_cubicFigureKnots
  have h0_zero : finClampedBasis (p := 3) (m := 5) cubicFigureKnots 0 0 = 1 := by
    rw [finClampedBasis_eval_zero_eq_kronecker hu 0, ite_eq_left rfl]
  have h5_one : finClampedBasis (p := 3) (m := 5) cubicFigureKnots (Fin.last 5) 1 = 1 := by
    rw [finClampedBasis_eval_one_eq_kronecker hu (Fin.last 5), ite_eq_left rfl]
  refine ⟨h0_zero, fun x ↦ ?_, h5_one, fun x ↦ ?_⟩
  · rw [finClampedBasis_pos_iff_unit hu (by decide) hm 0 x]
    have hk0 : cubicFigureKnots ⟨0, by omega⟩ = 0 := rfl
    have hk4 : cubicFigureKnots ⟨4, by omega⟩ = 1 / 3 := by simp [cubicFigureKnots]
    change (x = 0 ∧ (0 : Fin 6) = 0) ∨
      (x ∈ Set.Ioo 0 1 ∧ cubicFigureKnots ⟨0, by omega⟩ < x ∧
        x < cubicFigureKnots ⟨4, by omega⟩) ∨
      (x = 1 ∧ (0 : Fin 6) = Fin.last 5) ↔ 0 ≤ x ∧ x < 1 / 3
    rw [hk0, hk4]
    have hne : (0 : Fin 6) ≠ Fin.last 5 := by decide
    simp only [Set.mem_Ioo, hne, and_true, and_false, or_false]
    constructor
    · rintro (rfl | ⟨⟨hx0, _⟩, _, hx3⟩) <;> constructor <;> linarith
    · rintro ⟨hx0, hx3⟩
      rcases eq_or_lt_of_le hx0 with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hpos, by linarith⟩, hpos, hx3⟩
  · rw [finClampedBasis_pos_iff_unit hu (by decide) hm (Fin.last 5) x]
    have hk5 : cubicFigureKnots ⟨5, by omega⟩ = 4 / 5 := by simp [cubicFigureKnots]
    have hk9 : cubicFigureKnots ⟨9, by omega⟩ = 1 := by simp [cubicFigureKnots]
    change (x = 0 ∧ Fin.last 5 = (0 : Fin 6)) ∨
      (x ∈ Set.Ioo 0 1 ∧ cubicFigureKnots ⟨5, by omega⟩ < x ∧
        x < cubicFigureKnots ⟨9, by omega⟩) ∨
      (x = 1 ∧ Fin.last 5 = Fin.last 5) ↔ 4 / 5 < x ∧ x ≤ 1
    rw [hk5, hk9]
    have hne : (Fin.last 5 : Fin 6) ≠ 0 := by decide
    simp only [Set.mem_Ioo, hne, and_false, and_true, false_or]
    constructor
    · rintro (⟨⟨_, hx1⟩, hx4, _⟩ | rfl) <;> constructor <;> linarith
    · rintro ⟨hx4, hx1⟩
      rcases eq_or_lt_of_le hx1 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨⟨by linarith, hlt⟩, hx4, hlt⟩

/-- Closed topological support of the first cubic basis function $N_{0,3}^{\mathbf{U}}$ on
`cubicFigureKnots` is `[0, 1/3]`. -/
theorem closure_support_cubicFigureKnots_basis_zero :
    closure (Function.support (finClampedBasis (p := 3) (m := 5) cubicFigureKnots 0)) =
      Set.Icc 0 (1 / 3) := by
  have hsupp : Function.support (finClampedBasis (p := 3) (m := 5) cubicFigureKnots 0) =
      Set.Ico (0 : ℝ) (1 / 3) := by
    ext x
    rw [Function.mem_support, Set.mem_Ico, ← cubicFigureKnots_basis_first_and_last.2.1 x]
    have hnn := finClampedBasis_nonneg isClampedFinKnot_cubicFigureKnots 0 x
    exact ⟨fun hne ↦ lt_of_le_of_ne hnn hne.symm, ne_of_gt⟩
  rw [hsupp, closure_Ico (by norm_num : (0 : ℝ) ≠ 1 / 3)]

/-- Closed topological support of the last cubic basis function $N_{5,3}^{\mathbf{U}}$ on
`cubicFigureKnots` is `[4/5, 1]`. -/
theorem closure_support_cubicFigureKnots_basis_last :
    closure (Function.support (finClampedBasis (p := 3) (m := 5) cubicFigureKnots (Fin.last 5))) =
      Set.Icc (4 / 5) 1 := by
  have hsupp : Function.support (finClampedBasis (p := 3) (m := 5) cubicFigureKnots (Fin.last 5)) =
      Set.Ioc (4 / 5 : ℝ) 1 := by
    ext x
    rw [Function.mem_support, Set.mem_Ioc, ← cubicFigureKnots_basis_first_and_last.2.2.2 x]
    have hnn := finClampedBasis_nonneg isClampedFinKnot_cubicFigureKnots (Fin.last 5) x
    exact ⟨fun hne ↦ lt_of_le_of_ne hnn hne.symm, ne_of_gt⟩
  rw [hsupp, closure_Ioc (by norm_num : (4 / 5 : ℝ) ≠ 1)]

end Papers.arxiv_2610_24425

end
