module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Naplekov, Yury Bezruk, Vladimir
   Yanovsky, "Coordinate and Momentum Distributions of a Small Composite System",
   arXiv:2607.27244 (v1), https://arxiv.org/abs/2607.27244v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27244.System
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# General Shell Coordinate Distribution and Universal Variance

This module formalizes the general coordinate-space analysis of Section 4 of Naplekov, Bezruk,
and Yanovsky (`arXiv:2607.27244v1`): support interval of the shell coordinate $X$, sequential
iterated integration limits, segment boundary points $X_{\mathrm{lim}}$, the reduced
$(N - 1)$-dimensional coordinate domain and Lebesgue-volume shell density $\rho(X)$, exact Fubini
normalization, and the universal mean-square displacement $\langle X^2_N \rangle$ under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2607_27244.CompositeSystem.coordSupportMax`,
  `Papers.arxiv_2607_27244.exists_isAdmissibleCoord_iff`: exact support interval
  $[-m_{\mathrm{tot}} R / (M + m_{\mathrm{tot}}),\, m_{\mathrm{tot}} R / (M + m_{\mathrm{tot}})]$.
- `Papers.arxiv_2607_27244.CompositeSystem.coordLowerBound`,
  `Papers.arxiv_2607_27244.CompositeSystem.coordUpperBound`,
  `Papers.arxiv_2607_27244.isAdmissibleCoord_iff_iteratedBounds`: sequential iterated
  integration bounds `eq2` characterizing admissible internal coordinates.
- `Papers.arxiv_2607_27244.coordSegmentBoundary`,
  `Papers.arxiv_2607_27244.coordSegmentBoundary_mem_support`,
  `Papers.arxiv_2607_27244.centerOfMass_negVertex_eq_zero_iff`: boundary coordinates
  $X_{\mathrm{lim}} = R (\sum_i \pm m_i) / (M + m_{\mathrm{tot}})$ of the piecewise polynomial
  branches.
- `Papers.arxiv_2607_27244.reducedCoordDomain`,
  `Papers.arxiv_2607_27244.unnormCoordDensity`,
  `Papers.arxiv_2607_27244.coordNormConst`,
  `Papers.arxiv_2607_27244.coordDensity`: reduced $(N - 1)$-variable coordinate slice,
  unnormalized volume density `eq1`, normalization constant, and normalized shell density.
- `Papers.arxiv_2607_27244.integral_unnormCoordDensity`,
  `Papers.arxiv_2607_27244.integral_coordDensity`: Fubini normalization $\int \rho(X)\,dX = 1$.
- `Papers.arxiv_2607_27244.meanSquareShellCoord_general`,
  `Papers.arxiv_2607_27244.meanSquareShellCoord_equal_mass`: universal mean-square shell
  displacement `eq6` and its equal-mass specialization `eq7`.

## Source correspondence

- `NBYar.tex:105-118` (Section 4, Eqs. `eq1`, `eq2`): `coordSupportMax`,
  `exists_isAdmissibleCoord_iff`, `coordLowerBound`, `coordUpperBound`,
  `isAdmissibleCoord_iff_iteratedBounds`, `reducedCoordDomain`, and `unnormCoordDensity`.
- `NBYar.tex:169` (Section 4): `coordSegmentBoundary` and vertex boundary characterization.
- `NBYar.tex:196-242` (Section 4, Eqs. `eq6`, `eq7`): `integral_coordDensity`,
  `meanSquareShellCoord_general`, and `meanSquareShellCoord_equal_mass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27244

open MeasureTheory Real

namespace CompositeSystem

/-- Maximum permissible displacement `m_tot / (M + m_tot) * R` of the shell from the origin
(`NBYar.tex:111`). -/
noncomputable def coordSupportMax (sys : CompositeSystem) : ℝ :=
  sys.totalInternalMass / sys.totalMass * sys.R

lemma coordSupportMax_def (sys : CompositeSystem) :
    sys.coordSupportMax = sys.totalInternalMass / sys.totalMass * sys.R := rfl

lemma coordSupportMax_nonneg (sys : CompositeSystem) : 0 ≤ sys.coordSupportMax := by
  rw [coordSupportMax_def]
  exact mul_nonneg (div_nonneg sys.totalInternalMass_nonneg sys.totalMass_pos.le) sys.hR.le

lemma coordSupportMax_pos (sys : CompositeSystem) (hN : 0 < sys.N) :
    0 < sys.coordSupportMax := by
  rw [coordSupportMax_def]
  exact mul_pos (div_pos (sys.totalInternalMass_pos hN) sys.totalMass_pos) sys.hR

lemma coordSupportMax_lt_R (sys : CompositeSystem) : sys.coordSupportMax < sys.R := by
  rw [coordSupportMax_def]
  have hlt : sys.totalInternalMass / sys.totalMass < 1 := by
    rw [div_lt_one sys.totalMass_pos, totalMass_def]
    linarith [sys.hM]
  nlinarith [sys.hR]

/-- Lower integration bound `x_{i,min}` for the `i`-th internal particle given `x_0, ..., x_{i-1}`
(`NBYar.tex:115`, Eq. `eq2`). -/
noncomputable def coordLowerBound (sys : CompositeSystem) (X : ℝ) (i : Fin sys.N)
    (x : Fin sys.N → ℝ) : ℝ :=
  max (X - sys.R)
    (-(sys.M * X + (X + sys.R) * ∑ j ∈ Finset.univ.filter (i < ·), sys.m j +
      ∑ j ∈ Finset.univ.filter (· < i), sys.m j * x j) / sys.m i)

lemma coordLowerBound_def (sys : CompositeSystem) (X : ℝ) (i : Fin sys.N) (x : Fin sys.N → ℝ) :
    sys.coordLowerBound X i x =
      max (X - sys.R)
        (-(sys.M * X + (X + sys.R) * ∑ j ∈ Finset.univ.filter (i < ·), sys.m j +
          ∑ j ∈ Finset.univ.filter (· < i), sys.m j * x j) / sys.m i) := rfl

/-- Upper integration bound `x_{i,max}` for the `i`-th internal particle given `x_0, ..., x_{i-1}`
(`NBYar.tex:116`, Eq. `eq2`). -/
noncomputable def coordUpperBound (sys : CompositeSystem) (X : ℝ) (i : Fin sys.N)
    (x : Fin sys.N → ℝ) : ℝ :=
  min (X + sys.R)
    (-(sys.M * X + (X - sys.R) * ∑ j ∈ Finset.univ.filter (i < ·), sys.m j +
      ∑ j ∈ Finset.univ.filter (· < i), sys.m j * x j) / sys.m i)

lemma coordUpperBound_def (sys : CompositeSystem) (X : ℝ) (i : Fin sys.N) (x : Fin sys.N → ℝ) :
    sys.coordUpperBound X i x =
      min (X + sys.R)
        (-(sys.M * X + (X - sys.R) * ∑ j ∈ Finset.univ.filter (i < ·), sys.m j +
          ∑ j ∈ Finset.univ.filter (· < i), sys.m j * x j) / sys.m i) := rfl

end CompositeSystem

/-- Any admissible coordinate configuration forces the shell coordinate `X` to lie in
`[-coordSupportMax, coordSupportMax]`. -/
theorem isAdmissibleCoord_mem_support {sys : CompositeSystem} {X : ℝ} {x : Fin sys.N → ℝ}
    (hadm : sys.IsAdmissibleCoord X x) :
    -sys.coordSupportMax ≤ X ∧ X ≤ sys.coordSupportMax := by
  rcases hadm with ⟨hconf, hcom⟩
  rw [CompositeSystem.centerOfMass_eq_zero_iff] at hcom
  have hlow : sys.totalInternalMass * (X - sys.R) ≤ ∑ i, sys.m i * x i := by
    rw [CompositeSystem.totalInternalMass_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hconf i).1 (sys.hm i).le
  have hhigh : ∑ i, sys.m i * x i ≤ sys.totalInternalMass * (X + sys.R) := by
    rw [CompositeSystem.totalInternalMass_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hconf i).2 (sys.hm i).le
  have htot_eq : sys.totalMass * X = sys.M * X + sys.totalInternalMass * X := by
    rw [CompositeSystem.totalMass_def]
    ring
  rw [CompositeSystem.coordSupportMax_def]
  constructor
  · rw [neg_le_iff_add_nonneg]
    have h1 : 0 ≤ sys.totalMass * X + sys.totalInternalMass * sys.R := by
      linarith [htot_eq, hhigh, hcom]
    have h2 : 0 ≤ X + sys.totalInternalMass / sys.totalMass * sys.R := by
      have := div_nonneg h1 sys.totalMass_pos.le
      calc
        0 ≤ (sys.totalMass * X + sys.totalInternalMass * sys.R) / sys.totalMass := this
        _ = X + sys.totalInternalMass / sys.totalMass * sys.R := by
          field_simp [sys.totalMass_ne_zero]
    linarith
  · have h1 : sys.totalMass * X ≤ sys.totalInternalMass * sys.R := by
      linarith [htot_eq, hlow, hcom]
    calc
      X = (sys.totalMass * X) / sys.totalMass := by field_simp [sys.totalMass_ne_zero]
      _ ≤ (sys.totalInternalMass * sys.R) / sys.totalMass :=
        div_le_div_of_nonneg_right h1 sys.totalMass_pos.le
      _ = sys.totalInternalMass / sys.totalMass * sys.R := by ring

/-- Exact support characterization of the shell coordinate distribution (`NBYar.tex:111`):
admissible internal positions exist if and only if
`X ∈ [-coordSupportMax, coordSupportMax]`. -/
theorem exists_isAdmissibleCoord_iff (sys : CompositeSystem) (hN : 0 < sys.N) (X : ℝ) :
    (∃ x : Fin sys.N → ℝ, sys.IsAdmissibleCoord X x) ↔
      -sys.coordSupportMax ≤ X ∧ X ≤ sys.coordSupportMax := by
  refine ⟨fun ⟨_, hadm⟩ ↦ isAdmissibleCoord_mem_support hadm, fun ⟨hXmin, hXmax⟩ ↦ ?_⟩
  have hmtot : 0 < sys.totalInternalMass := sys.totalInternalMass_pos hN
  refine ⟨fun _ ↦ -(sys.M / sys.totalInternalMass) * X, ?_, ?_⟩
  · intro i
    have hshift :
        -(sys.M / sys.totalInternalMass) * X - X =
          -(sys.totalMass / sys.totalInternalMass) * X := by
      rw [CompositeSystem.totalMass_def]
      field_simp [hmtot.ne']
      ring
    rw [CompositeSystem.coordSupportMax_def] at hXmin hXmax
    have hratio : 0 < sys.totalMass / sys.totalInternalMass :=
      div_pos sys.totalMass_pos hmtot
    have hprod_le : (sys.totalMass / sys.totalInternalMass) * X ≤ sys.R := by
      calc
        (sys.totalMass / sys.totalInternalMass) * X
          ≤ (sys.totalMass / sys.totalInternalMass) *
              (sys.totalInternalMass / sys.totalMass * sys.R) :=
            mul_le_mul_of_nonneg_left hXmax hratio.le
        _ = sys.R := by field_simp [hmtot.ne', sys.totalMass_ne_zero]
    have hprod_ge : -sys.R ≤ (sys.totalMass / sys.totalInternalMass) * X := by
      calc
        -sys.R = (sys.totalMass / sys.totalInternalMass) *
            (-(sys.totalInternalMass / sys.totalMass * sys.R)) := by
          field_simp [hmtot.ne', sys.totalMass_ne_zero]
        _ ≤ (sys.totalMass / sys.totalInternalMass) * X :=
          mul_le_mul_of_nonneg_left hXmin hratio.le
    constructor <;> linarith
  · rw [CompositeSystem.centerOfMass_eq_zero_iff]
    have hsum :
        (∑ i, sys.m i * (-(sys.M / sys.totalInternalMass) * X)) =
          -(sys.M / sys.totalInternalMass) * X * sys.totalInternalMass := by
      simp_rw [mul_comm (sys.m _)]
      rw [← Finset.mul_sum, ← CompositeSystem.totalInternalMass_def, mul_comm]
    rw [hsum]
    field_simp [hmtot.ne']
    ring

private lemma fin_sum_split_lt_eq_gt {N : ℕ} (f : Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin N, f j =
      (∑ j ∈ Finset.univ.filter (· < i), f j) + f i +
        (∑ j ∈ Finset.univ.filter (i < ·), f j) := by
  have h1 :
      (Finset.univ : Finset (Fin N)) =
        Finset.univ.filter (· ≤ i) ∪ Finset.univ.filter (i < ·) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact le_or_gt j i
  have hd1 :
      Disjoint (Finset.univ.filter (· ≤ i)) (Finset.univ.filter (i < ·)) := by
    rw [Finset.disjoint_filter]
    intro j _ hle hgt
    exact not_lt_of_ge hle hgt
  have h2 :
      Finset.univ.filter (· ≤ i) =
        insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hi_not_lt : i ∉ Finset.univ.filter (· < i) := by
    rw [Finset.mem_filter]
    exact fun h ↦ lt_irrefl i h.2
  conv_lhs => rw [h1]
  rw [Finset.sum_union hd1, h2, Finset.sum_insert hi_not_lt]
  ring

/-- Equivalence between admissibility of a configuration `x` and the sequential iterated
integration limits `coordLowerBound` / `coordUpperBound` (`NBYar.tex:113-118`, Eq. `eq2`). -/
theorem isAdmissibleCoord_iff_iteratedBounds (sys : CompositeSystem) (hN : 0 < sys.N)
    (X : ℝ) (x : Fin sys.N → ℝ) :
    sys.IsAdmissibleCoord X x ↔
      ∀ i, sys.coordLowerBound X i x ≤ x i ∧ x i ≤ sys.coordUpperBound X i x := by
  constructor
  · rintro ⟨hconf, hcom⟩ i
    rw [CompositeSystem.centerOfMass_eq_zero_iff, fin_sum_split_lt_eq_gt _ i] at hcom
    have hgt_low :
        (X - sys.R) * ∑ j ∈ Finset.univ.filter (i < ·), sys.m j ≤
          ∑ j ∈ Finset.univ.filter (i < ·), sys.m j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      calc
        (X - sys.R) * sys.m j = sys.m j * (X - sys.R) := mul_comm _ _
        _ ≤ sys.m j * x j := mul_le_mul_of_nonneg_left (hconf j).1 (sys.hm j).le
    have hgt_high :
        ∑ j ∈ Finset.univ.filter (i < ·), sys.m j * x j ≤
          (X + sys.R) * ∑ j ∈ Finset.univ.filter (i < ·), sys.m j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      calc
        sys.m j * x j ≤ sys.m j * (X + sys.R) :=
          mul_le_mul_of_nonneg_left (hconf j).2 (sys.hm j).le
        _ = (X + sys.R) * sys.m j := mul_comm _ _
    rw [CompositeSystem.coordLowerBound_def, CompositeSystem.coordUpperBound_def]
    refine ⟨max_le (hconf i).1 ?_, le_min (hconf i).2 ?_⟩
    · rw [div_le_iff₀ (sys.hm i)]
      linarith
    · rw [le_div_iff₀ (sys.hm i)]
      linarith
  · intro hb
    refine ⟨fun i ↦ ⟨le_trans (le_max_left _ _) (hb i).1, le_trans (hb i).2 (min_le_left _ _)⟩, ?_⟩
    rw [CompositeSystem.centerOfMass_eq_zero_iff]
    let ilast : Fin sys.N := ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hemp : Finset.univ.filter (ilast < ·) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt, Fin.le_def, ilast]
      omega
    have hlow := le_trans (le_max_right _ _) (hb ilast).1
    have hhigh := le_trans (hb ilast).2 (min_le_right _ _)
    rw [hemp, Finset.sum_empty, mul_zero, add_zero, div_le_iff₀ (sys.hm ilast)] at hlow
    rw [hemp, Finset.sum_empty, mul_zero, add_zero, le_div_iff₀ (sys.hm ilast)] at hhigh
    rw [fin_sum_split_lt_eq_gt _ ilast, hemp, Finset.sum_empty]
    linarith

/-- For an admissible configuration, the last particle coordinate `x_{N-1}` is uniquely
determined by the center-of-mass constraint (`NBYar.tex:103`). -/
theorem isAdmissibleCoord_last_eq {sys : CompositeSystem} (hN : 0 < sys.N) {X : ℝ}
    {x : Fin sys.N → ℝ} (hadm : sys.IsAdmissibleCoord X x) :
    let ilast : Fin sys.N := ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩
    x ilast =
      -(sys.M * X + ∑ j ∈ Finset.univ.filter (· < ilast), sys.m j * x j) / sys.m ilast := by
  intro ilast
  have hb := (isAdmissibleCoord_iff_iteratedBounds sys hN X x).mp hadm ilast
  have hemp : Finset.univ.filter (ilast < ·) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt, Fin.le_def, ilast]
    omega
  have hlow := le_trans (le_max_right _ _) hb.1
  have hhigh := le_trans hb.2 (min_le_right _ _)
  rw [hemp, Finset.sum_empty, mul_zero, add_zero] at hlow hhigh
  exact le_antisymm hhigh hlow

/-- Segment boundary point `X_lim = R * (∑ i, ± m_i) / (M + m_tot)` where hypercube vertices
meet the center-of-mass hyperplanes (`NBYar.tex:169`). -/
noncomputable def coordSegmentBoundary (sys : CompositeSystem) (ε : Fin sys.N → Bool) : ℝ :=
  sys.R * (∑ i, (if ε i then (1 : ℝ) else -1) * sys.m i) / sys.totalMass

lemma coordSegmentBoundary_def (sys : CompositeSystem) (ε : Fin sys.N → Bool) :
    coordSegmentBoundary sys ε =
      sys.R * (∑ i, (if ε i then (1 : ℝ) else -1) * sys.m i) / sys.totalMass := rfl

/-- Every segment boundary point `coordSegmentBoundary sys ε` lies inside the support
`[-coordSupportMax, coordSupportMax]`. -/
theorem coordSegmentBoundary_mem_support (sys : CompositeSystem) (ε : Fin sys.N → Bool) :
    -sys.coordSupportMax ≤ coordSegmentBoundary sys ε ∧
      coordSegmentBoundary sys ε ≤ sys.coordSupportMax := by
  have hsum_low :
      -sys.totalInternalMass ≤ ∑ i, (if ε i then (1 : ℝ) else -1) * sys.m i := by
    rw [CompositeSystem.totalInternalMass_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases ε i <;> simp [le_of_lt (sys.hm i)]
  have hsum_high :
      ∑ i, (if ε i then (1 : ℝ) else -1) * sys.m i ≤ sys.totalInternalMass := by
    rw [CompositeSystem.totalInternalMass_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases ε i <;> simp [le_of_lt (sys.hm i)]
  rw [coordSegmentBoundary_def, CompositeSystem.coordSupportMax_def]
  constructor
  · calc
      -(sys.totalInternalMass / sys.totalMass * sys.R)
        = sys.R * (-sys.totalInternalMass) / sys.totalMass := by ring
      _ ≤ sys.R * (∑ i, (if ε i then (1 : ℝ) else -1) * sys.m i) / sys.totalMass :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_low sys.hR.le) sys.totalMass_pos.le
  · calc
      sys.R * (∑ i, (if ε i then (1 : ℝ) else -1) * sys.m i) / sys.totalMass
        ≤ sys.R * sys.totalInternalMass / sys.totalMass :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_high sys.hR.le) sys.totalMass_pos.le
      _ = sys.totalInternalMass / sys.totalMass * sys.R := by ring

/-- When all internal particles sit at shell walls `x_i = X - ε_i R` (`ε_i ∈ {±1}`), the
center-of-mass condition `X_tot = 0` holds if and only if `X = coordSegmentBoundary sys ε`
(`NBYar.tex:169`). -/
theorem centerOfMass_negVertex_eq_zero_iff (sys : CompositeSystem) (ε : Fin sys.N → Bool)
    (X : ℝ) :
    sys.centerOfMass X (fun i ↦ X + if ε i then -sys.R else sys.R) = 0 ↔
      X = coordSegmentBoundary sys ε := by
  rw [CompositeSystem.centerOfMass_eq_zero_iff, coordSegmentBoundary_def]
  have hsum :
      sys.M * X + ∑ i, sys.m i * (X + if ε i then -sys.R else sys.R) =
        sys.totalMass * X - sys.R * ∑ i, (if ε i then (1 : ℝ) else -1) * sys.m i := by
    have hterm :
        ∀ i, sys.m i * (X + if ε i then -sys.R else sys.R) =
          sys.m i * X - sys.R * ((if ε i then (1 : ℝ) else -1) * sys.m i) := by
      intro i
      cases ε i <;> simp <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← CompositeSystem.totalInternalMass_def, CompositeSystem.totalMass_def]
    ring
  rw [hsum, sub_eq_zero, eq_div_iff sys.totalMass_ne_zero, mul_comm X]

/-- When all internal particles sit at shell walls `x_i = X + ε_i R` (`ε_i ∈ {±1}`), the
center-of-mass condition `X_tot = 0` holds if and only if `X = -coordSegmentBoundary sys ε`
(`NBYar.tex:169`). -/
theorem centerOfMass_vertex_eq_zero_iff (sys : CompositeSystem) (ε : Fin sys.N → Bool)
    (X : ℝ) :
    sys.centerOfMass X (fun i ↦ X + if ε i then sys.R else -sys.R) = 0 ↔
      X = -coordSegmentBoundary sys ε := by
  have hflip :
      (fun i ↦ X + if ε i then sys.R else -sys.R) =
        fun i ↦ X + if !(ε i) then -sys.R else sys.R := by
    ext i
    cases ε i <;> simp
  have hbflip : coordSegmentBoundary sys (fun i ↦ !(ε i)) = -coordSegmentBoundary sys ε := by
    rw [coordSegmentBoundary_def, coordSegmentBoundary_def]
    have hsum :
        (∑ i, (if !(ε i) then (1 : ℝ) else -1) * sys.m i) =
          -∑ i, (if ε i then (1 : ℝ) else -1) * sys.m i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases ε i <;> simp
    rw [hsum]
    ring
  rw [hflip, centerOfMass_negVertex_eq_zero_iff, hbflip]

/-- Reduced `(N - 1)`-dimensional integration domain of relative internal coordinates
`u_k = x_k - X ∈ [-R, R]` (`k < N - 1`) for which the last particle `x_{N-1}` determined by
center-of-mass conservation also lies in `[X - R, X + R]` (`NBYar.tex:105-107`, Eq. `eq1`). -/
def reducedCoordDomain (sys : CompositeSystem) (hN : 0 < sys.N) (X : ℝ) :
    Set (Fin (sys.N - 1) → ℝ) :=
  {u | (∀ k, -sys.R ≤ u k ∧ u k ≤ sys.R) ∧
    -sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R ≤
      sys.totalMass * X + ∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * u k ∧
    sys.totalMass * X + ∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * u k ≤
      sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R}

@[simp]
lemma mem_reducedCoordDomain_iff (sys : CompositeSystem) (hN : 0 < sys.N) (X : ℝ)
    (u : Fin (sys.N - 1) → ℝ) :
    u ∈ reducedCoordDomain sys hN X ↔
      (∀ k, -sys.R ≤ u k ∧ u k ≤ sys.R) ∧
        -sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R ≤
          sys.totalMass * X + ∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * u k ∧
        sys.totalMass * X + ∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * u k ≤
          sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R := Iff.rfl

private lemma fin_sum_split_last {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    ∑ i : Fin N, f i =
      (∑ k : Fin (N - 1), f ⟨k.1, by omega⟩) + f ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  let ilast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hemp : Finset.univ.filter (ilast < ·) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt, Fin.le_def, ilast]
    omega
  rw [fin_sum_split_lt_eq_gt f ilast, hemp, Finset.sum_empty, add_zero]
  congr 1
  symm
  refine Finset.sum_nbij (fun (k : Fin (N - 1)) ↦ (⟨k.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
  · intro k₁ _ k₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro j hj
    have hjlt : j.1 < N - 1 := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

/-- Equivalence between membership of `u` in `reducedCoordDomain sys hN X` and extendability
of `x_k = X + u_k` (`k < N - 1`) to an admissible configuration `x : Fin N → ℝ`. -/
theorem mem_reducedCoordDomain_iff_isAdmissibleCoord (sys : CompositeSystem) (hN : 0 < sys.N)
    (X : ℝ) (u : Fin (sys.N - 1) → ℝ) :
    u ∈ reducedCoordDomain sys hN X ↔
      ∃ x : Fin sys.N → ℝ, sys.IsAdmissibleCoord X x ∧
        ∀ k : Fin (sys.N - 1), x ⟨k.1, by omega⟩ = X + u k := by
  let ilast : Fin sys.N := ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩
  let mlast : ℝ := sys.m ilast
  let Su : ℝ := ∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * u k
  have htot_split :
      sys.totalMass =
        sys.M + (∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩) + mlast := by
    rw [CompositeSystem.totalMass_def, CompositeSystem.totalInternalMass_def,
      fin_sum_split_last hN sys.m]
    ring
  constructor
  · rintro ⟨hu_box, hu_low, hu_high⟩
    let x : Fin sys.N → ℝ :=
      fun i ↦ if hi : i.1 < sys.N - 1 then X + u ⟨i.1, hi⟩ else X - (sys.totalMass * X + Su) / mlast
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro i
      by_cases hi : i.1 < sys.N - 1
      · simp only [x, hi, ↓reduceDIte]
        have hk := hu_box ⟨i.1, hi⟩
        constructor <;> linarith
      · simp only [x, hi, ↓reduceDIte]
        have hmlast : 0 < mlast := sys.hm ilast
        have hdiv_low : -sys.R ≤ (sys.totalMass * X + Su) / mlast := by
          rw [le_div_iff₀ hmlast]
          dsimp only [Su, mlast]
          linarith
        have hdiv_high : (sys.totalMass * X + Su) / mlast ≤ sys.R := by
          rw [div_le_iff₀ hmlast]
          dsimp only [Su, mlast]
          linarith
        constructor <;> linarith
    · rw [CompositeSystem.centerOfMass_eq_zero_iff, fin_sum_split_last hN]
      have hfirst :
          (∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩) =
            (∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩) * X + Su := by
        have hterm :
            ∀ k : Fin (sys.N - 1),
              sys.m ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩ =
                sys.m ⟨k.1, by omega⟩ * X + sys.m ⟨k.1, by omega⟩ * u k := by
          intro k
          simp only [x, k.2, ↓reduceDIte]
          ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hlast_not : ¬ ilast.1 < sys.N - 1 := by
        simp [ilast]
      have hlast_val : x ilast = X - (sys.totalMass * X + Su) / mlast := by
        simp only [x, hlast_not, ↓reduceDIte]
      have hmlast_ne : mlast ≠ 0 := (sys.hm ilast).ne'
      change sys.M * X +
          ((∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩) +
            mlast * x ilast) = 0
      rw [hfirst, hlast_val, htot_split]
      field_simp [hmlast_ne]
      ring
    · intro k
      simp only [x, k.2, ↓reduceDIte]
  · rintro ⟨x, ⟨hconf, hcom⟩, hxk⟩
    rw [CompositeSystem.centerOfMass_eq_zero_iff, fin_sum_split_last hN] at hcom
    have hfirst :
        (∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩) =
          (∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩) * X + Su := by
      have hterm :
          ∀ k : Fin (sys.N - 1),
            sys.m ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩ =
              sys.m ⟨k.1, by omega⟩ * X + sys.m ⟨k.1, by omega⟩ * u k := by
        intro k
        rw [hxk k]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hcom' : sys.totalMass * X + Su + mlast * x ilast = mlast * X := by
      change sys.M * X +
          ((∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩) +
            mlast * x ilast) = 0 at hcom
      rw [hfirst] at hcom
      rw [htot_split]
      linarith
    have hlast_conf := hconf ilast
    have hmlast_nn : 0 ≤ mlast := (sys.hm ilast).le
    refine ⟨fun k ↦ ?_, ?_, ?_⟩
    · have hk_conf := hconf ⟨k.1, by omega⟩
      rw [hxk k] at hk_conf
      constructor <;> linarith
    · have h1 : mlast * (X - sys.R) ≤ mlast * x ilast :=
        mul_le_mul_of_nonneg_left hlast_conf.1 hmlast_nn
      have h2 : sys.totalMass * X + Su + mlast * (X - sys.R) ≤ mlast * X := by linarith [hcom', h1]
      have h3 : -mlast * sys.R ≤ sys.totalMass * X + Su := by nlinarith
      exact h3
    · have h1 : mlast * x ilast ≤ mlast * (X + sys.R) :=
        mul_le_mul_of_nonneg_left hlast_conf.2 hmlast_nn
      have h2 : mlast * X ≤ sys.totalMass * X + Su + mlast * (X + sys.R) := by linarith [hcom', h1]
      have h3 : sys.totalMass * X + Su ≤ mlast * sys.R := by nlinarith
      exact h3

/-- Unnormalized shell coordinate density `volume.real (reducedCoordDomain sys hN X)` obtained
by integrating the uniform coordinate density over admissible internal positions (`NBYar.tex:105`,
Eq. `eq1`). -/
noncomputable def unnormCoordDensity (sys : CompositeSystem) (hN : 0 < sys.N) (X : ℝ) : ℝ :=
  MeasureTheory.volume.real (reducedCoordDomain sys hN X)

lemma unnormCoordDensity_def (sys : CompositeSystem) (hN : 0 < sys.N) (X : ℝ) :
    unnormCoordDensity sys hN X =
      MeasureTheory.volume.real (reducedCoordDomain sys hN X) := rfl

lemma unnormCoordDensity_nonneg (sys : CompositeSystem) (hN : 0 < sys.N) (X : ℝ) :
    0 ≤ unnormCoordDensity sys hN X :=
  MeasureTheory.measureReal_nonneg

/-- Outside the support interval `[-coordSupportMax, coordSupportMax]`, the unnormalized shell
coordinate density vanishes (`NBYar.tex:111`). -/
theorem unnormCoordDensity_eq_zero_of_not_mem_support (sys : CompositeSystem) (hN : 0 < sys.N)
    {X : ℝ} (hX : ¬(-sys.coordSupportMax ≤ X ∧ X ≤ sys.coordSupportMax)) :
    unnormCoordDensity sys hN X = 0 := by
  have hemp : reducedCoordDomain sys hN X = ∅ := by
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    obtain ⟨x, hadm, _⟩ := (mem_reducedCoordDomain_iff_isAdmissibleCoord sys hN X u).mp hu
    exact hX (isAdmissibleCoord_mem_support hadm)
  rw [unnormCoordDensity_def, hemp, MeasureTheory.measureReal_empty]

/-- Normalization constant `(M + m_tot) / ((2 R)^{N-1} (2 m_{N-1} R))` of the shell coordinate
probability density (`NBYar.tex:165`). -/
noncomputable def coordNormConst (sys : CompositeSystem) (hN : 0 < sys.N) : ℝ :=
  sys.totalMass /
    ((2 * sys.R) ^ (sys.N - 1) * (2 * sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R))

lemma coordNormConst_def (sys : CompositeSystem) (hN : 0 < sys.N) :
    coordNormConst sys hN =
      sys.totalMass /
        ((2 * sys.R) ^ (sys.N - 1) *
          (2 * sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R)) := rfl

lemma coordNormConst_pos (sys : CompositeSystem) (hN : 0 < sys.N) :
    0 < coordNormConst sys hN := by
  rw [coordNormConst_def]
  have hR : 0 < sys.R := sys.hR
  have hm : 0 < sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ := sys.hm _
  exact div_pos sys.totalMass_pos (by positivity)

/-- Normalized probability density `ρ(X)` of the shell coordinate (`NBYar.tex:105-107`,
Eq. `eq1`). -/
noncomputable def coordDensity (sys : CompositeSystem) (hN : 0 < sys.N) (X : ℝ) : ℝ :=
  coordNormConst sys hN * unnormCoordDensity sys hN X

lemma coordDensity_def (sys : CompositeSystem) (hN : 0 < sys.N) (X : ℝ) :
    coordDensity sys hN X = coordNormConst sys hN * unnormCoordDensity sys hN X := rfl

lemma coordDensity_nonneg (sys : CompositeSystem) (hN : 0 < sys.N) (X : ℝ) :
    0 ≤ coordDensity sys hN X :=
  mul_nonneg (coordNormConst_pos sys hN).le (unnormCoordDensity_nonneg sys hN X)

theorem coordDensity_eq_zero_of_not_mem_support (sys : CompositeSystem) (hN : 0 < sys.N)
    {X : ℝ} (hX : ¬(-sys.coordSupportMax ≤ X ∧ X ≤ sys.coordSupportMax)) :
    coordDensity sys hN X = 0 := by
  rw [coordDensity_def, unnormCoordDensity_eq_zero_of_not_mem_support sys hN hX, mul_zero]

/-! ### Fubini Normalization and Universal Mean-Square Displacement -/

private noncomputable def coordBox (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Icc (-R) R)

private lemma mem_coordBox_iff {n : ℕ} {R : ℝ} {u : Fin n → ℝ} :
    u ∈ coordBox n R ↔ ∀ k, -R ≤ u k ∧ u k ≤ R := by
  simp only [coordBox, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]

private noncomputable def jointCoordRegion (sys : CompositeSystem) (hN : 0 < sys.N) :
    Set (ℝ × (Fin (sys.N - 1) → ℝ)) :=
  {p | p.2 ∈ reducedCoordDomain sys hN p.1}

private lemma measurableSet_coordBox (n : ℕ) (R : ℝ) : MeasurableSet (coordBox n R) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma measurableSet_reducedCoordDomain (sys : CompositeSystem) (hN : 0 < sys.N) (X : ℝ) :
    MeasurableSet (reducedCoordDomain sys hN X) := by
  have h1 : MeasurableSet {u : Fin (sys.N - 1) → ℝ | ∀ k, -sys.R ≤ u k ∧ u k ≤ sys.R} := by
    convert measurableSet_coordBox (sys.N - 1) sys.R using 1
    ext u
    exact mem_coordBox_iff.symm
  have hcont :
      Continuous fun u : Fin (sys.N - 1) → ℝ ↦
        sys.totalMass * X + ∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * u k := by
    fun_prop
  have h2 :
      MeasurableSet
        {u : Fin (sys.N - 1) → ℝ |
          sys.totalMass * X + ∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * u k ∈
            Set.Icc (-sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R)
              (sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R)} :=
    hcont.measurable measurableSet_Icc
  convert h1.inter h2 using 1
  ext u
  simp [reducedCoordDomain]

private lemma measurableSet_jointCoordRegion (sys : CompositeSystem) (hN : 0 < sys.N) :
    MeasurableSet (jointCoordRegion sys hN) := by
  have h1 :
      MeasurableSet
        {p : ℝ × (Fin (sys.N - 1) → ℝ) | ∀ k, -sys.R ≤ p.2 k ∧ p.2 k ≤ sys.R} := by
    have hpre :
        {p : ℝ × (Fin (sys.N - 1) → ℝ) | ∀ k, -sys.R ≤ p.2 k ∧ p.2 k ≤ sys.R} =
          Prod.snd ⁻¹' coordBox (sys.N - 1) sys.R := by
      ext p
      exact mem_coordBox_iff.symm
    rw [hpre]
    exact measurable_snd (measurableSet_coordBox (sys.N - 1) sys.R)
  have hcont :
      Continuous fun p : ℝ × (Fin (sys.N - 1) → ℝ) ↦
        sys.totalMass * p.1 + ∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * p.2 k := by
    fun_prop
  have h2 :
      MeasurableSet
        {p : ℝ × (Fin (sys.N - 1) → ℝ) |
          sys.totalMass * p.1 + ∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * p.2 k ∈
            Set.Icc (-sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R)
              (sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R)} :=
    hcont.measurable measurableSet_Icc
  convert h1.inter h2 using 1
  ext p
  simp [jointCoordRegion, reducedCoordDomain]

private lemma jointCoordRegion_subset_box (sys : CompositeSystem) (hN : 0 < sys.N) :
    jointCoordRegion sys hN ⊆
      Set.Icc (-sys.R) sys.R ×ˢ coordBox (sys.N - 1) sys.R := by
  rintro ⟨X, u⟩ hu
  obtain ⟨x, hadm, _⟩ := (mem_reducedCoordDomain_iff_isAdmissibleCoord sys hN X u).mp hu
  have hsupp := isAdmissibleCoord_mem_support hadm
  have hlt := sys.coordSupportMax_lt_R
  exact ⟨⟨by linarith, by linarith⟩, mem_coordBox_iff.mpr hu.1⟩

private lemma volume_jointCoordRegion_lt_top (sys : CompositeSystem) (hN : 0 < sys.N) :
    (volume.prod volume) (jointCoordRegion sys hN) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (jointCoordRegion_subset_box sys hN)) ?_
  rw [Measure.prod_prod, coordBox, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

private lemma integrable_jointCoordRegion_indicator (sys : CompositeSystem) (hN : 0 < sys.N)
    {w : ℝ → ℝ} (hw : Continuous w) {C : ℝ}
    (hC : ∀ X ∈ Set.Icc (-sys.R) sys.R, ‖w X‖ ≤ C) :
    Integrable ((jointCoordRegion sys hN).indicator fun p ↦ w p.1) (volume.prod volume) := by
  refine IntegrableOn.integrable_indicator ?_ (measurableSet_jointCoordRegion sys hN)
  refine IntegrableOn.of_bound (volume_jointCoordRegion_lt_top sys hN)
    (hw.comp continuous_fst).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_jointCoordRegion sys hN)] with p hp
  exact hC p.1 (jointCoordRegion_subset_box sys hN hp).1

private lemma fubini_weighted_unnormCoordDensity (sys : CompositeSystem) (hN : 0 < sys.N)
    {w : ℝ → ℝ} (hw : Continuous w) {C : ℝ}
    (hC : ∀ X ∈ Set.Icc (-sys.R) sys.R, ‖w X‖ ≤ C) :
    (∫ X : ℝ, w X * unnormCoordDensity sys hN X) =
      ∫ u : Fin (sys.N - 1) → ℝ,
        (coordBox (sys.N - 1) sys.R).indicator
          (fun u ↦
            let mlast := sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩
            let Su := ∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * u k
            ∫ X in ((-mlast * sys.R - Su) / sys.totalMass)..((mlast * sys.R - Su) / sys.totalMass),
              w X) u := by
  have hint := integrable_jointCoordRegion_indicator sys hN hw hC
  have hL :
      (∫ X : ℝ, w X * unnormCoordDensity sys hN X) =
        ∫ z, (jointCoordRegion sys hN).indicator (fun p ↦ w p.1) z ∂volume.prod volume := by
    rw [integral_prod _ hint]
    congr 1
    ext X
    have hslice :
        (fun u ↦ (jointCoordRegion sys hN).indicator (fun p ↦ w p.1) (X, u)) =
          fun u ↦ w X *
            (reducedCoordDomain sys hN X).indicator (1 : (Fin (sys.N - 1) → ℝ) → ℝ) u := by
      ext u
      by_cases hu : u ∈ reducedCoordDomain sys hN X
      · have hp : (X, u) ∈ jointCoordRegion sys hN := hu
        simp [Set.indicator_of_mem hp, Set.indicator_of_mem hu]
      · have hp : (X, u) ∉ jointCoordRegion sys hN := hu
        simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hu]
    rw [hslice, integral_const_mul,
      integral_indicator_one (measurableSet_reducedCoordDomain sys hN X), unnormCoordDensity_def]
  rw [hL, integral_prod_symm _ hint]
  congr 1
  ext u
  by_cases hu : u ∈ coordBox (sys.N - 1) sys.R
  · rw [Set.indicator_of_mem hu]
    dsimp only
    set mlast : ℝ := sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩
    set Su : ℝ := ∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * u k
    set a : ℝ := (-mlast * sys.R - Su) / sys.totalMass
    set b : ℝ := (mlast * sys.R - Su) / sys.totalMass
    have hab : a ≤ b := by
      dsimp only [a, b]
      have hmlast : 0 < mlast := sys.hm _
      exact div_le_div_of_nonneg_right (by nlinarith [sys.hR]) sys.totalMass_pos.le
    have hslice :
        (fun X ↦ (jointCoordRegion sys hN).indicator (fun p ↦ w p.1) (X, u)) =
          (Set.Icc a b).indicator w := by
      ext X
      have hmem_iff : (X, u) ∈ jointCoordRegion sys hN ↔ X ∈ Set.Icc a b := by
        have hbox_u := mem_coordBox_iff.mp hu
        simp only [jointCoordRegion, Set.mem_ofPred_eq, mem_reducedCoordDomain_iff,
          Set.mem_Icc, hbox_u, true_and]
        change ((∀ _ : Fin (sys.N - 1), True) ∧ -mlast * sys.R ≤ sys.totalMass * X + Su ∧
          sys.totalMass * X + Su ≤ mlast * sys.R) ↔ a ≤ X ∧ X ≤ b
        dsimp only [a, b]
        rw [div_le_iff₀ sys.totalMass_pos, le_div_iff₀ sys.totalMass_pos]
        simp only [mul_comm X sys.totalMass] at *
        constructor
        · rintro ⟨_, h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun _ ↦ trivial, by linarith, by linarith⟩
      by_cases hX : X ∈ Set.Icc a b
      · rw [Set.indicator_of_mem (hmem_iff.mpr hX), Set.indicator_of_mem hX]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hX), Set.indicator_of_notMem hX]
    rw [hslice, integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hab,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Icc_eq_integral_Ioo]
  · rw [Set.indicator_of_notMem hu]
    have hzero :
        (fun X ↦ (jointCoordRegion sys hN).indicator (fun p ↦ w p.1) (X, u)) = 0 := by
      ext X
      have hp : (X, u) ∉ jointCoordRegion sys hN := fun hmem ↦ hu (mem_coordBox_iff.mpr hmem.1)
      simp [Set.indicator_of_notMem hp]
    rw [hzero]
    simp

private lemma integral_coordBox_prod {n : ℕ} {R : ℝ} (hR : 0 < R) (g : Fin n → ℝ → ℝ) :
    (∫ u : Fin n → ℝ, (coordBox n R).indicator (fun u ↦ ∏ k : Fin n, g k (u k)) u) =
      ∏ k : Fin n, ∫ t in (-R)..R, g k t := by
  have hprod :
      (coordBox n R).indicator (fun u : Fin n → ℝ ↦ ∏ k : Fin n, g k (u k)) =
        fun u ↦ ∏ k : Fin n, (Set.Icc (-R) R).indicator (g k) (u k) := by
    ext u
    by_cases hu : u ∈ coordBox n R
    · rw [Set.indicator_of_mem hu]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk : u k ∈ Set.Icc (-R) R := mem_coordBox_iff.mp hu k
      rw [Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hu]
      have hex : ∃ k, u k ∉ Set.Icc (-R) R := by
        have hnot := mt mem_coordBox_iff.mpr hu
        push Not at hnot
        obtain ⟨k, hk⟩ := hnot
        exact ⟨k, fun hmem ↦ not_lt_of_ge hmem.2 (hk hmem.1)⟩
      obtain ⟨k₀, hk₀⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ (g k₀))
  rw [hprod, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hle : -R ≤ R := by linarith
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma integral_coordBox_const {n : ℕ} {R : ℝ} (hR : 0 < R) (c : ℝ) :
    (∫ u : Fin n → ℝ, (coordBox n R).indicator (fun _ ↦ c) u) = (2 * R) ^ n * c := by
  have hconst : (fun _ : Fin n → ℝ ↦ c) = fun u ↦ c * ∏ _ : Fin n, (1 : ℝ) := by
    ext u
    simp
  have hrew :
      (coordBox n R).indicator (fun u : Fin n → ℝ ↦ c * ∏ _ : Fin n, (1 : ℝ)) =
        fun u ↦ c * (coordBox n R).indicator (fun u : Fin n → ℝ ↦ ∏ _ : Fin n, (1 : ℝ)) u := by
    ext u
    by_cases hu : u ∈ coordBox n R <;> simp [hu]
  rw [hconst, hrew, integral_const_mul, integral_coordBox_prod hR (fun _ _ ↦ (1 : ℝ))]
  have h1d : (∫ _ in (-R)..R, (1 : ℝ)) = 2 * R := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp [h1d, mul_comm]

private lemma integral_coordBox_sq_single {n : ℕ} {R : ℝ} (hR : 0 < R) (k₀ : Fin n) :
    (∫ u : Fin n → ℝ, (coordBox n R).indicator (fun u ↦ u k₀ ^ 2) u) =
      (2 * R) ^ n * (R ^ 2 / 3) := by
  have hprod :
      (fun u : Fin n → ℝ ↦ u k₀ ^ 2) =
        fun u ↦ ∏ k : Fin n, if k = k₀ then u k ^ 2 else 1 := by
    ext u
    simp
  rw [hprod, integral_coordBox_prod hR (fun k t ↦ if k = k₀ then t ^ 2 else 1)]
  have h1d_one : (∫ _ in (-R)..R, (1 : ℝ)) = 2 * R := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h1d_sq : (∫ t in (-R)..R, t ^ 2) = (2 * R) * (R ^ 2 / 3) := by
    rw [integral_pow]
    norm_num
    ring
  have hterm :
      (∏ k : Fin n, ∫ t in (-R)..R, if k = k₀ then t ^ 2 else (1 : ℝ)) =
        ∏ k : Fin n, if k = k₀ then (2 * R) * (R ^ 2 / 3) else 2 * R := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · exact h1d_sq
    · exact h1d_one
  rw [hterm,
    ← Finset.mul_prod_erase Finset.univ
      (fun k : Fin n ↦ if k = k₀ then 2 * R * (R ^ 2 / 3) else 2 * R) (Finset.mem_univ k₀)]
  simp only [↓reduceIte]
  have herase :
      (∏ k ∈ Finset.univ.erase k₀, if k = k₀ then 2 * R * (R ^ 2 / 3) else 2 * R) =
        (2 * R) ^ (n - 1) := by
    have hcongr :
        (∏ k ∈ Finset.univ.erase k₀, if k = k₀ then 2 * R * (R ^ 2 / 3) else 2 * R) =
          ∏ _ ∈ Finset.univ.erase k₀, (2 * R) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk)
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
      Finset.card_univ, Fintype.card_fin]
  rw [herase]
  have hn : 1 ≤ n := Nat.succ_le_of_lt k₀.pos
  calc
    2 * R * (R ^ 2 / 3) * (2 * R) ^ (n - 1)
      = ((2 * R) ^ (n - 1) * (2 * R)) * (R ^ 2 / 3) := by ring
    _ = (2 * R) ^ (n - 1 + 1) * (R ^ 2 / 3) := by rw [← pow_succ]
    _ = (2 * R) ^ n * (R ^ 2 / 3) := by rw [Nat.sub_add_cancel hn]

private lemma integral_coordBox_mul_ne {n : ℕ} {R : ℝ} (hR : 0 < R) {k₁ k₂ : Fin n}
    (hne : k₁ ≠ k₂) :
    (∫ u : Fin n → ℝ, (coordBox n R).indicator (fun u ↦ u k₁ * u k₂) u) = 0 := by
  have hprod :
      (fun u : Fin n → ℝ ↦ u k₁ * u k₂) =
        fun u ↦ ∏ k : Fin n, if k = k₁ then u k else if k = k₂ then u k else 1 := by
    ext u
    have hsplit :
        (∏ k : Fin n, if k = k₁ then u k else if k = k₂ then u k else (1 : ℝ)) =
          (if k₁ = k₁ then u k₁ else if k₁ = k₂ then u k₁ else 1) *
            ∏ k ∈ Finset.univ.erase k₁,
              if k = k₁ then u k else if k = k₂ then u k else 1 :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁)).symm
    rw [hsplit]
    simp only [↓reduceIte]
    congr 1
    have hrew :
        (∏ k ∈ Finset.univ.erase k₁, if k = k₁ then u k else if k = k₂ then u k else (1 : ℝ)) =
          ∏ k ∈ Finset.univ.erase k₁, if k = k₂ then u k else 1 := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk)]
    rw [hrew, Finset.prod_ite_eq']
    simp [hne.symm]
  rw [hprod,
    integral_coordBox_prod hR (fun k t ↦ if k = k₁ then t else if k = k₂ then t else 1)]
  refine Finset.prod_eq_zero (Finset.mem_univ k₁) ?_
  have h1d_id : (∫ t in (-R)..R, t) = 0 := by
    have hpow1 := @integral_pow (-R) R 1
    simp only [pow_one, Nat.cast_one, one_add_one_eq_two] at hpow1
    linarith
  simp [h1d_id]

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_coordBox_linComb_sq {n : ℕ} {R : ℝ} (hR : 0 < R) (c : Fin n → ℝ) :
    (∫ u : Fin n → ℝ, (coordBox n R).indicator (fun u ↦ (∑ k : Fin n, c k * u k) ^ 2) u) =
      (2 * R) ^ n * (R ^ 2 / 3) * ∑ k : Fin n, c k ^ 2 := by
  have hsq :
      (fun u : Fin n → ℝ ↦ (∑ k : Fin n, c k * u k) ^ 2) =
        fun u ↦
          (∑ k : Fin n, c k ^ 2 * u k ^ 2) +
            ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.erase k₁, (c k₁ * c k₂) * (u k₁ * u k₂) := by
    ext u
    rw [sq, Finset.sum_mul_sum]
    have hsplit :
        (∑ k₁ : Fin n, ∑ k₂ : Fin n, (c k₁ * u k₁) * (c k₂ * u k₂)) =
          ∑ k₁ : Fin n,
            ((c k₁ * u k₁) * (c k₁ * u k₁) +
              ∑ k₂ ∈ Finset.univ.erase k₁, (c k₁ * u k₁) * (c k₂ * u k₂)) := by
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)).symm
    rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      ring
  have hint_fn :
      ∀ (f : (Fin n → ℝ) → ℝ), Continuous f →
        Integrable ((coordBox n R).indicator f) volume := by
    intro f hf
    refine IntegrableOn.integrable_indicator ?_ (measurableSet_coordBox n R)
    have hcomp : IsCompact (coordBox n R) := isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact hf.continuousOn.integrableOn_compact hcomp
  rw [hsq]
  have hind_add :
      (coordBox n R).indicator
          (fun u : Fin n → ℝ ↦
            (∑ k : Fin n, c k ^ 2 * u k ^ 2) +
              ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.erase k₁, (c k₁ * c k₂) * (u k₁ * u k₂)) =
        fun u ↦
          (∑ k : Fin n, c k ^ 2 * (coordBox n R).indicator (fun u ↦ u k ^ 2) u) +
            ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.erase k₁,
              (c k₁ * c k₂) * (coordBox n R).indicator (fun u ↦ u k₁ * u k₂) u := by
    ext u
    by_cases hu : u ∈ coordBox n R <;> simp [hu]
  rw [hind_add, integral_add]
  · rw [integral_finset_sum_real]
    · simp_rw [integral_const_mul, integral_coordBox_sq_single hR]
      rw [integral_finset_sum_real]
      · have hoff :
            (∑ k₁ : Fin n,
              ∫ u : Fin n → ℝ,
                ∑ k₂ ∈ Finset.univ.erase k₁,
                  (c k₁ * c k₂) * (coordBox n R).indicator (fun u ↦ u k₁ * u k₂) u) = 0 := by
          refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
          rw [integral_finset_sum_real]
          · refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
            rw [integral_const_mul, integral_coordBox_mul_ne hR (Finset.ne_of_mem_erase hk₂).symm,
              mul_zero]
          · intro k₂ _
            exact (hint_fn _ (by fun_prop)).const_mul _
        rw [hoff, add_zero, ← Finset.sum_mul, mul_comm]
      · intro k₁ _
        refine integrable_finset_sum_real _ fun k₂ _ ↦ ?_
        exact (hint_fn _ (by fun_prop)).const_mul _
    · intro k _
      exact (hint_fn _ (by fun_prop)).const_mul _
  · refine integrable_finset_sum_real _ fun k _ ↦ ?_
    exact (hint_fn _ (by fun_prop)).const_mul _
  · refine integrable_finset_sum_real _ fun k₁ _ ↦
      integrable_finset_sum_real _ fun k₂ _ ↦ ?_
    exact (hint_fn _ (by fun_prop)).const_mul _

/-- Total integral of the unnormalized shell coordinate density (`NBYar.tex:105-107`, Eq. `eq1`). -/
theorem integral_unnormCoordDensity (sys : CompositeSystem) (hN : 0 < sys.N) :
    (∫ X : ℝ, unnormCoordDensity sys hN X) =
      ((2 * sys.R) ^ (sys.N - 1) *
        (2 * sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R)) / sys.totalMass := by
  have h1 :
      (∫ X : ℝ, unnormCoordDensity sys hN X) =
        ∫ X : ℝ, (1 : ℝ) * unnormCoordDensity sys hN X := by
    simp
  rw [h1, fubini_weighted_unnormCoordDensity sys hN continuous_const (C := 1) (fun _ _ ↦ by simp)]
  have hinner :
      (coordBox (sys.N - 1) sys.R).indicator
          (fun u : Fin (sys.N - 1) → ℝ ↦
            let mlast := sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩
            let Su := ∑ k : Fin (sys.N - 1), sys.m ⟨k.1, by omega⟩ * u k
            ∫ _ in ((-mlast * sys.R - Su) / sys.totalMass)..((mlast * sys.R - Su) / sys.totalMass),
              (1 : ℝ)) =
        (coordBox (sys.N - 1) sys.R).indicator
          (fun _ ↦
            (2 * sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R) / sys.totalMass) := by
    ext u
    by_cases hu : u ∈ coordBox (sys.N - 1) sys.R
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      dsimp only
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp [sys.totalMass_ne_zero]
      ring
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
  rw [hinner, integral_coordBox_const sys.hR]
  ring

/-- Normalization of the shell coordinate probability density (`NBYar.tex:105-107`, Eq. `eq1`):
`∫ X, coordDensity sys hN X = 1`. -/
theorem integral_coordDensity (sys : CompositeSystem) (hN : 0 < sys.N) :
    (∫ X : ℝ, coordDensity sys hN X) = 1 := by
  simp_rw [coordDensity_def]
  rw [integral_const_mul, integral_unnormCoordDensity, coordNormConst_def]
  have hR : 0 < sys.R := sys.hR
  have hm : 0 < sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ := sys.hm _
  have hden :
      (2 * sys.R) ^ (sys.N - 1) *
          (2 * sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩ * sys.R) ≠ 0 := by
    positivity
  field_simp [sys.totalMass_ne_zero, hden]

/-- Universal mean-square displacement of the shell for arbitrary internal particle masses
(`NBYar.tex:205`, Eq. `eq6`):
`⟨X^2_N⟩ = (∑ i, m_i^2) / (M + m_tot)^2 * (R^2 / 3)`. -/
theorem meanSquareShellCoord_general (sys : CompositeSystem) (hN : 0 < sys.N) :
    (∫ X : ℝ, X ^ 2 * coordDensity sys hN X) =
      (∑ i, sys.m i ^ 2) / sys.totalMass ^ 2 * (sys.R ^ 2 / 3) := by
  have hrew :
      (fun X : ℝ ↦ X ^ 2 * coordDensity sys hN X) =
        fun X ↦ coordNormConst sys hN * (X ^ 2 * unnormCoordDensity sys hN X) := by
    ext X
    rw [coordDensity_def]
    ring
  rw [hrew, integral_const_mul]
  have hbound : ∀ X ∈ Set.Icc (-sys.R) sys.R, ‖X ^ 2‖ ≤ sys.R ^ 2 := by
    intro X hX
    rw [Real.norm_eq_abs, abs_sq]
    nlinarith [hX.1, hX.2]
  rw [fubini_weighted_unnormCoordDensity sys hN (by fun_prop) hbound]
  set mlast : ℝ := sys.m ⟨sys.N - 1, Nat.sub_lt hN zero_lt_one⟩
  set c : Fin (sys.N - 1) → ℝ := fun k ↦ sys.m ⟨k.1, by omega⟩
  have hinner :
      (coordBox (sys.N - 1) sys.R).indicator
          (fun u : Fin (sys.N - 1) → ℝ ↦
            ∫ X in ((-mlast * sys.R - ∑ k, c k * u k) / sys.totalMass)..
              ((mlast * sys.R - ∑ k, c k * u k) / sys.totalMass), X ^ 2) =
        fun u ↦
          (2 * mlast * sys.R * mlast ^ 2 * sys.R ^ 2 / (3 * sys.totalMass ^ 3)) *
              (coordBox (sys.N - 1) sys.R).indicator (fun _ ↦ (1 : ℝ)) u +
            (2 * mlast * sys.R / sys.totalMass ^ 3) *
              (coordBox (sys.N - 1) sys.R).indicator
                (fun u ↦ (∑ k : Fin (sys.N - 1), c k * u k) ^ 2) u := by
    ext u
    by_cases hu : u ∈ coordBox (sys.N - 1) sys.R
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      rw [integral_pow]
      norm_num
      field_simp [sys.totalMass_ne_zero]
      ring
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
      ring
  have hint_const :
      Integrable ((coordBox (sys.N - 1) sys.R).indicator (fun _ : Fin (sys.N - 1) → ℝ ↦ (1 : ℝ)))
        volume := by
    refine IntegrableOn.integrable_indicator ?_ (measurableSet_coordBox (sys.N - 1) sys.R)
    have hcomp : IsCompact (coordBox (sys.N - 1) sys.R) := isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact continuous_const.continuousOn.integrableOn_compact hcomp
  have hint_sq :
      Integrable
        ((coordBox (sys.N - 1) sys.R).indicator
          (fun u : Fin (sys.N - 1) → ℝ ↦ (∑ k : Fin (sys.N - 1), c k * u k) ^ 2)) volume := by
    refine IntegrableOn.integrable_indicator ?_ (measurableSet_coordBox (sys.N - 1) sys.R)
    have hcomp : IsCompact (coordBox (sys.N - 1) sys.R) := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hcont :
        Continuous fun u : Fin (sys.N - 1) → ℝ ↦ (∑ k : Fin (sys.N - 1), c k * u k) ^ 2 := by
      fun_prop
    exact hcont.continuousOn.integrableOn_compact hcomp
  rw [hinner, integral_add (hint_const.const_mul _) (hint_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_coordBox_const sys.hR,
    integral_coordBox_linComb_sq sys.hR c, coordNormConst_def]
  have hsum_sq : (∑ i : Fin sys.N, sys.m i ^ 2) = (∑ k : Fin (sys.N - 1), c k ^ 2) + mlast ^ 2 := by
    simpa [c, mlast] using fin_sum_split_last hN (fun i ↦ sys.m i ^ 2)
  rw [hsum_sq]
  have hR : 0 < sys.R := sys.hR
  have hmlast : 0 < mlast := sys.hm _
  have hden : (2 * sys.R) ^ (sys.N - 1) * (2 * mlast * sys.R) ≠ 0 := by positivity
  change (sys.totalMass / ((2 * sys.R) ^ (sys.N - 1) * (2 * mlast * sys.R))) *
      (2 * mlast * sys.R * mlast ^ 2 * sys.R ^ 2 / (3 * sys.totalMass ^ 3) *
          ((2 * sys.R) ^ (sys.N - 1) * 1) +
        2 * mlast * sys.R / sys.totalMass ^ 3 *
          ((2 * sys.R) ^ (sys.N - 1) * (sys.R ^ 2 / 3) * ∑ k, c k ^ 2)) =
    ((∑ k, c k ^ 2) + mlast ^ 2) / sys.totalMass ^ 2 * (sys.R ^ 2 / 3)
  field_simp [sys.totalMass_ne_zero, hden]
  ring

/-- Universal mean-square displacement of the shell when all internal particles have equal mass
`m` (`NBYar.tex:230`, Eq. `eq7`):
`⟨X^2_N⟩ = N m^2 / (M + N m)^2 * (R^2 / 3)`. -/
theorem meanSquareShellCoord_equal_mass (sys : CompositeSystem) (hN : 0 < sys.N) {m : ℝ}
    (hm_eq : ∀ i, sys.m i = m) :
    (∫ X : ℝ, X ^ 2 * coordDensity sys hN X) =
      (sys.N : ℝ) * m ^ 2 / (sys.M + sys.N * m) ^ 2 * (sys.R ^ 2 / 3) := by
  rw [meanSquareShellCoord_general sys hN]
  have hsum_sq : ∑ i : Fin sys.N, sys.m i ^ 2 = (sys.N : ℝ) * m ^ 2 := by
    simp [hm_eq]
  have htot : sys.totalMass = sys.M + sys.N * m := by
    rw [CompositeSystem.totalMass_def, CompositeSystem.totalInternalMass_def]
    simp [hm_eq]
  rw [hsum_sq, htot]

end Papers.arxiv_2607_27244
