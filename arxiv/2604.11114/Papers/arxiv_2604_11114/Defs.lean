module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Funano, "Some universal inequalities
   for Dirichlet eigenvalues of the Laplacian on a Euclidean convex domain", arXiv:2604.11114v1,
   https://arxiv.org/abs/2604.11114v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Counting
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Invariance
public import PaperLib.Analysis.Spectral.TorsionalRigidity.BoundaryDistance
public import PaperLib.Geometry.Convex.OrthotopeSandwich

import PaperLib.Analysis.SpecialFunctions.BesselMcMahon
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Foundational Constants, Bessel Bounds, and Orthotope Spectral Helpers (`arXiv:2604.11114`)

Foundational definitions, explicit Bessel constants, spectral/counting equivalences, inradius
computations, coordinate-permutation invariance, and rigid orthotope classification for the
formalization of Kei Funano's *"Some universal inequalities for Dirichlet eigenvalues of the
Laplacian on a Euclidean convex domain"* (`arXiv:2604.11114`), under standard Lean axioms.

## Main declarations

* Explicit constants `thm1_1Const`, `alphaConst`, `betaConst`, `lem3_1Const`, `lem3_2AlphaConst`,
  and `lem3_2BetaConst`, together with `_def` unfoldings, positivity for `1 ≤ n`, and scaling
  identities.
* `pi_div_two_le_besselJOrderZero_half_dim_sub_one`: uniform lower bound
  `π / 2 ≤ j_{n/2 - 1, 1}` for all dimensions `n ≥ 1`.
* Orthotope/box identifications (`orthotopeOpen_eq_boxDomain`, `orthotopeOpen_eq_openBox`),
  exact first eigenvalue (`dirichletVariationalEigenvalue_orthotopeOpen_one`), counting formula
  (`dirichletCountingLe_orthotopeOpen_eq_ncard`), and exact inradius formulas
  (`inradius_orthotopeOpen_eq_iInf`, `inradius_orthotopeOpen_eq_zero_idx`).
* `dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe_of_isBounded`,
  `lt_dirichletVariationalEigenvalue_iff_dirichletCountingLe_lt_of_isBounded`, and
  `dirichletVariationalEigenvalue_counting_sandwich`: bounded-domain equivalence between
  `dirichletVariationalEigenvalue` and `dirichletCountingLe`.
* Coordinate permutation isometries (`coordPermEquiv`, `mapOpen_coordPermEquiv_orthotopeOpen`,
  `dirichletVariationalEigenvalue_orthotopeOpen_comp_perm`) and general open orthotopes
  (`IsOpenOrthotope` and its structural/monotone-sorting API).
-/

public section

namespace Papers.arxiv_2604_11114

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace

/-! ### Explicit Paper Constants -/

section Constants

/-- Dimension-dependent universal upper-bound constant `12 * n^3 * j_{n/2 - 1, 1}^2` for convex
domains. -/
def thm1_1Const (n : ℕ) : ℝ :=
  12 * (n : ℝ) ^ 3 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2

/-- Dimension-dependent threshold constant `(16 / π^2) * j_{n/2 - 1, 1}^2 * n^3` for the
lower-bound eigenvalue ratio on convex domains. -/
def alphaConst (n : ℕ) : ℝ :=
  16 / Real.pi ^ 2 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 * (n : ℝ) ^ 3

/-- Dimension-dependent universal lower-bound constant `1 / (12 * n^3 * j_{n/2 - 1, 1}^2)` for
convex domains. -/
def betaConst (n : ℕ) : ℝ :=
  1 / (12 * (n : ℝ) ^ 3 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2)

/-- Dimension-dependent universal upper-bound constant `12 * j_{n/2 - 1, 1}^2` for open
orthotopes. -/
def lem3_1Const (n : ℕ) : ℝ :=
  12 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2

/-- Dimension-dependent threshold constant `(16 / π^2) * j_{n/2 - 1, 1}^2` for the lower-bound
eigenvalue ratio on open orthotopes. -/
def lem3_2AlphaConst (n : ℕ) : ℝ :=
  16 / Real.pi ^ 2 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2

/-- Dimension-dependent universal lower-bound constant `1 / (12 * j_{n/2 - 1, 1}^2)` for open
orthotopes. -/
def lem3_2BetaConst (n : ℕ) : ℝ :=
  1 / (12 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2)

/-- Definitional expansion of `thm1_1Const`. -/
theorem thm1_1Const_def (n : ℕ) :
    thm1_1Const n = 12 * (n : ℝ) ^ 3 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 := by
  rfl

/-- Definitional expansion of `alphaConst`. -/
theorem alphaConst_def (n : ℕ) :
    alphaConst n =
      16 / Real.pi ^ 2 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 * (n : ℝ) ^ 3 := by
  rfl

/-- Definitional expansion of `betaConst`. -/
theorem betaConst_def (n : ℕ) :
    betaConst n = 1 / (12 * (n : ℝ) ^ 3 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2) := by
  rfl

/-- Definitional expansion of `lem3_1Const`. -/
theorem lem3_1Const_def (n : ℕ) :
    lem3_1Const n = 12 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 := by
  rfl

/-- Definitional expansion of `lem3_2AlphaConst`. -/
theorem lem3_2AlphaConst_def (n : ℕ) :
    lem3_2AlphaConst n = 16 / Real.pi ^ 2 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 := by
  rfl

/-- Definitional expansion of `lem3_2BetaConst`. -/
theorem lem3_2BetaConst_def (n : ℕ) :
    lem3_2BetaConst n = 1 / (12 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2) := by
  rfl

private theorem besselJOrderZero_half_dim_sub_one_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 := by
  have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  exact Real.besselJOrderZero_pos (by linarith) le_rfl

/-- Strict positivity of `thm1_1Const n` for all `n ≥ 1`. -/
theorem thm1_1Const_pos {n : ℕ} (hn : 1 ≤ n) : 0 < thm1_1Const n := by
  rw [thm1_1Const_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hj := besselJOrderZero_half_dim_sub_one_pos hn
  positivity

/-- Strict positivity of `alphaConst n` for all `n ≥ 1`. -/
theorem alphaConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < alphaConst n := by
  rw [alphaConst_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hj := besselJOrderZero_half_dim_sub_one_pos hn
  have hpi := Real.pi_pos
  positivity

/-- Strict positivity of `betaConst n` for all `n ≥ 1`. -/
theorem betaConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < betaConst n := by
  rw [betaConst_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hj := besselJOrderZero_half_dim_sub_one_pos hn
  positivity

/-- Strict positivity of `lem3_1Const n` for all `n ≥ 1`. -/
theorem lem3_1Const_pos {n : ℕ} (hn : 1 ≤ n) : 0 < lem3_1Const n := by
  rw [lem3_1Const_def]
  have hj := besselJOrderZero_half_dim_sub_one_pos hn
  positivity

/-- Strict positivity of `lem3_2AlphaConst n` for all `n ≥ 1`. -/
theorem lem3_2AlphaConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < lem3_2AlphaConst n := by
  rw [lem3_2AlphaConst_def]
  have hj := besselJOrderZero_half_dim_sub_one_pos hn
  have hpi := Real.pi_pos
  positivity

/-- Strict positivity of `lem3_2BetaConst n` for all `n ≥ 1`. -/
theorem lem3_2BetaConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < lem3_2BetaConst n := by
  rw [lem3_2BetaConst_def]
  have hj := besselJOrderZero_half_dim_sub_one_pos hn
  positivity

/-- Scaling relation `alphaConst n = lem3_2AlphaConst n * n^3`. -/
theorem alphaConst_eq_lem3_2AlphaConst_mul (n : ℕ) :
    alphaConst n = lem3_2AlphaConst n * (n : ℝ) ^ 3 := by
  rw [alphaConst_def, lem3_2AlphaConst_def]

/-- Scaling relation `thm1_1Const n = n^3 * lem3_1Const n`. -/
theorem thm1_1Const_eq_mul_lem3_1Const (n : ℕ) :
    thm1_1Const n = (n : ℝ) ^ 3 * lem3_1Const n := by
  rw [thm1_1Const_def, lem3_1Const_def]
  ring

/-- Scaling relation `betaConst n = lem3_2BetaConst n / n^3`. -/
theorem betaConst_eq_lem3_2BetaConst_div (n : ℕ) :
    betaConst n = lem3_2BetaConst n / (n : ℝ) ^ 3 := by
  rw [betaConst_def, lem3_2BetaConst_def, div_div]
  ring_nf

/-- Reciprocal identity `thm1_1Const n * betaConst n = 1` for `n ≥ 1`. -/
theorem thm1_1Const_mul_betaConst {n : ℕ} (hn : 1 ≤ n) :
    thm1_1Const n * betaConst n = 1 := by
  have hpos : thm1_1Const n ≠ 0 := (thm1_1Const_pos hn).ne'
  rw [thm1_1Const_def, betaConst_def, mul_one_div_cancel]
  simpa [thm1_1Const_def] using hpos

/-- Reciprocal identity `lem3_1Const n * lem3_2BetaConst n = 1` for `n ≥ 1`. -/
theorem lem3_1Const_mul_lem3_2BetaConst {n : ℕ} (hn : 1 ≤ n) :
    lem3_1Const n * lem3_2BetaConst n = 1 := by
  have hpos : lem3_1Const n ≠ 0 := (lem3_1Const_pos hn).ne'
  rw [lem3_1Const_def, lem3_2BetaConst_def, mul_one_div_cancel]
  simpa [lem3_1Const_def] using hpos

end Constants

/-! ### Uniform Lower Bound on the First Bessel Zero `j_{n/2 - 1, 1}` -/

section BesselBounds

/-- For every dimension `n ≥ 1`, `π / 2 ≤ j_{n/2 - 1, 1}`. At `n = 1`, equality holds because
`j_{-1/2, 1} = π / 2`; for `n ≥ 2`, `2 * √(n / 2) ≥ 2 > π / 2`. -/
theorem pi_div_two_le_besselJOrderZero_half_dim_sub_one {n : ℕ} (hn : 1 ≤ n) :
    Real.pi / 2 ≤ Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have harg : ((1 : ℕ) : ℝ) / 2 - 1 = -1 / 2 := by norm_num
    rw [harg, Real.besselJOrderZero_neg_one_half (m := 1) le_rfl]
    norm_num
    linarith
  · have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hν : -1 < (n : ℝ) / 2 - 1 := by linarith
    have hlt := Real.two_mul_sqrt_lt_besselJOrderZero_one hν
    have hadd : (1 : ℝ) ≤ (n : ℝ) / 2 - 1 + 1 := by linarith
    have hsqrt : 1 ≤ Real.sqrt ((n : ℝ) / 2 - 1 + 1) := by
      simpa using Real.sqrt_le_sqrt hadd
    have hpi : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
    linarith

/-- Strict inequality `1 < j_{n/2 - 1, 1}` for every `n ≥ 1`. -/
theorem one_lt_besselJOrderZero_half_dim_sub_one {n : ℕ} (hn : 1 ≤ n) :
    1 < Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 := by
  have hpi : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  exact hpi.trans_le (pi_div_two_le_besselJOrderZero_half_dim_sub_one hn)

/-- Lower bound `4 ≤ lem3_2AlphaConst n` for all `n ≥ 1`. -/
theorem four_le_lem3_2AlphaConst {n : ℕ} (hn : 1 ≤ n) : 4 ≤ lem3_2AlphaConst n := by
  rw [lem3_2AlphaConst_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj := pi_div_two_le_besselJOrderZero_half_dim_sub_one hn
  have hj_sq : (Real.pi / 2) ^ 2 ≤ Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hj 2
  have hmul := mul_le_mul_of_nonneg_left hj_sq (show 0 ≤ 16 / Real.pi ^ 2 by positivity)
  have heq : 16 / Real.pi ^ 2 * (Real.pi / 2) ^ 2 = 4 := by
    field_simp [hpi.ne']
    ring
  exact heq.symm.trans_le hmul

/-- Lower bound `4 ≤ alphaConst n` for all `n ≥ 1`. -/
theorem four_le_alphaConst {n : ℕ} (hn : 1 ≤ n) : 4 ≤ alphaConst n := by
  rw [alphaConst_eq_lem3_2AlphaConst_mul]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    exact one_le_pow₀ this
  calc
    (4 : ℝ) = 4 * 1 := (mul_one 4).symm
    _ ≤ lem3_2AlphaConst n * (n : ℝ) ^ 3 :=
      mul_le_mul (four_le_lem3_2AlphaConst hn) hn1 zero_le_one
        (lem3_2AlphaConst_pos hn).le

end BesselBounds

/-! ### Orthotope / Box Identifications, Spectrum, Counting, and Inradius -/

section OrthotopeSpectrumAndInradius

/-- Every symmetric axis-aligned open orthotope `Convex.orthotopeOpen a` coincides with
`TauCeti.PDE.boxDomain (-a) a`. -/
theorem orthotopeOpen_eq_boxDomain {n : ℕ} (a : Fin n → ℝ) :
    Convex.orthotopeOpen a = TauCeti.PDE.boxDomain (-a) a := by
  ext x
  simp [Convex.mem_orthotopeOpen_iff, TauCeti.PDE.mem_boxDomain, abs_lt]

/-- Every symmetric axis-aligned open orthotope `Convex.orthotopeOpen a` coincides with
`TauCeti.PDE.openBox (-a) a`. -/
theorem orthotopeOpen_eq_openBox {n : ℕ} (a : Fin n → ℝ) :
    Convex.orthotopeOpen a = TauCeti.PDE.openBox (-a) a := by
  rw [orthotopeOpen_eq_boxDomain, TauCeti.PDE.boxDomain_eq_openBox]

/-- Exact first variational Dirichlet eigenvalue on a symmetric open orthotope with positive
semi-axes: `λ₁(orthotopeOpen a) = ∑ i, (π / (2 * a i))^2`. -/
theorem dirichletVariationalEigenvalue_orthotopeOpen_one {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) :
    dirichletVariationalEigenvalue (Convex.orthotopeOpen a) 1 =
      ∑ i : Fin n, (Real.pi / (2 * a i)) ^ 2 := by
  rw [orthotopeOpen_eq_boxDomain]
  have hab : ∀ i : Fin n, (-a) i < a i := fun i ↦ by
    dsimp only [Pi.neg_apply]
    linarith [ha i]
  rw [TauCeti.PDE.dirichletVariationalEigenvalue_box_one hab]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [Pi.neg_apply]
  ring_nf

/-- Exact lattice-ellipsoid counting formula on a symmetric open orthotope with positive
semi-axes. -/
theorem dirichletCountingLe_orthotopeOpen_eq_ncard {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (lam : ℝ) :
    dirichletCountingLe (Convex.orthotopeOpen a) lam =
      {m : Fin n → ℕ | (∀ i, 0 < m i) ∧
        ∑ i : Fin n, ((m i : ℝ) * Real.pi / (2 * a i)) ^ 2 ≤ lam}.ncard := by
  rw [orthotopeOpen_eq_openBox]
  have hab : ∀ i : Fin n, (-a) i < a i := fun i ↦ by
    dsimp only [Pi.neg_apply]
    linarith [ha i]
  rw [TauCeti.PDE.dirichletCountingLe_openBox_eq_ncard hab lam]
  congr 1
  ext m
  refine and_congr_right fun _ ↦ ?_
  have hsum :
      (∑ i : Fin n, ((m i : ℝ) * Real.pi / (a i - (-a) i)) ^ 2) =
        ∑ i : Fin n, ((m i : ℝ) * Real.pi / (2 * a i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Pi.neg_apply]
    ring_nf
  rw [hsum]

/-- Boundary distance from the origin of `Convex.orthotopeOpen a` equals `⨅ i, a i` when
`n ≥ 1` and `∀ i, 0 < a i`. -/
theorem boundaryDist_orthotopeOpen_zero {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) :
    boundaryDist (Convex.orthotopeOpen a) 0 = ⨅ i : Fin n, a i := by
  rw [boundaryDist_def]
  have hle : ⨅ i : Fin n, a i ≤
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n)))ᶜ := by
    have hcompl : (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n)))ᶜ.Nonempty := by
      refine ⟨a 0 • EuclideanSpace.single 0 (1 : ℝ), ?_⟩
      intro hmem
      have h0 : |((a 0 • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0)| < a 0 :=
        (Convex.mem_orthotopeOpen_iff.mp hmem) 0
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        ite_true, mul_one, abs_of_pos (ha 0)] at h0
      exact lt_irrefl (a 0) h0
    refine (Metric.le_infDist hcompl).mpr fun y hy ↦ ?_
    rw [Set.mem_compl_iff, SetLike.mem_coe, Convex.mem_orthotopeOpen_iff] at hy
    push Not at hy
    obtain ⟨i, hi⟩ := hy
    have hcoord : |y i| ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    have hinf : ⨅ j : Fin n, a j ≤ a i := ciInf_le (Set.Finite.bddBelow (Set.finite_range a)) i
    rw [dist_zero_left]
    exact hinf.trans (hi.trans hcoord)
  refine le_antisymm ?_ hle
  refine le_ciInf fun i ↦ ?_
  let y : EuclideanSpace ℝ (Fin n) := a i • EuclideanSpace.single i (1 : ℝ)
  have hy : y ∈ (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n)))ᶜ := by
    intro hmem
    have hi := (Convex.mem_orthotopeOpen_iff.mp hmem) i
    simp [y, EuclideanSpace.single, abs_of_pos (ha i)] at hi
  have hdist : dist (0 : EuclideanSpace ℝ (Fin n)) y = a i := by
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (ha i).le]
    simp
  exact (Metric.infDist_le_dist_of_mem hy).trans_eq hdist

/-- Exact inradius of a symmetric open orthotope with positive semi-axes in dimension `n ≥ 1`:
`inradius (orthotopeOpen a) = ⨅ i, a i`. -/
theorem inradius_orthotopeOpen_eq_iInf {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    inradius (Convex.orthotopeOpen a) = ⨅ i : Fin n, a i := by
  refine le_antisymm ?_ ?_
  · rw [inradius_def]
    refine csSup_le ⟨boundaryDist (Convex.orthotopeOpen a) 0, 0,
        Convex.zero_mem_orthotopeOpen ha, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [boundaryDist_def]
    refine le_ciInf fun i ↦ ?_
    have hxi : |x i| < a i := (Convex.mem_orthotopeOpen_iff.mp hx) i
    let s : ℝ := if 0 ≤ x i then a i else -a i
    let y : EuclideanSpace ℝ (Fin n) := x + (s - x i) • EuclideanSpace.single i (1 : ℝ)
    have hy_coord : y i = s := by
      simp [y, EuclideanSpace.single]
    have hs_abs : |s| = a i := by
      dsimp only [s]
      split_ifs <;> simp [abs_of_pos (ha i)]
    have hy_not : y ∈ (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n)))ᶜ := by
      intro hmem
      have hi := (Convex.mem_orthotopeOpen_iff.mp hmem) i
      rw [hy_coord, hs_abs] at hi
      exact lt_irrefl (a i) hi
    have hdist : dist x y ≤ a i := by
      have hdiff : y - x = (s - x i) • EuclideanSpace.single i (1 : ℝ) := by
        simp [y]
      rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
      have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [hsingle, mul_one]
      dsimp only [s]
      rw [abs_lt] at hxi
      split_ifs with h0
      · rw [abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos (by linarith)]
        linarith
    exact (Metric.infDist_le_dist_of_mem hy_not).trans hdist
  · rw [← boundaryDist_orthotopeOpen_zero ha]
    exact TauCeti.PDE.boundaryDist_le_inradius (Convex.isBounded_orthotopeOpen a)
      (Convex.zero_mem_orthotopeOpen ha)

/-- When the positive semi-axes `a : Fin n → ℝ` (`n ≥ 1`) are nondecreasing (`Monotone a`), the
inradius of `Convex.orthotopeOpen a` equals `a 0`. -/
theorem inradius_orthotopeOpen_eq_zero_idx {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hmono : Monotone a) :
    inradius (Convex.orthotopeOpen a) = a 0 := by
  rw [inradius_orthotopeOpen_eq_iInf ha]
  exact le_antisymm (ciInf_le (Set.Finite.bddBelow (Set.finite_range a)) 0)
    (le_ciInf fun i ↦ hmono (Fin.zero_le i))

end OrthotopeSpectrumAndInradius

/-! ### Bounded-Domain Counting / Eigenvalue Sandwich -/

section CountingSandwich

/-- Bounded-domain threshold equivalence: `λ_k(Ω) ≤ lam ↔ k ≤ N_Ω(lam)` for `k ≥ 1`. -/
theorem dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe_of_isBounded {n : ℕ}
    [NeZero n] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    dirichletVariationalEigenvalue Ω k ≤ lam ↔ k ≤ dirichletCountingLe Ω lam :=
  TauCeti.PDE.dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe hne
    (TauCeti.PDE.finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hbd hne lam) hk

/-- Bounded-domain strict threshold equivalence: `lam < λ_k(Ω) ↔ N_Ω(lam) < k` for `k ≥ 1`. -/
theorem lt_dirichletVariationalEigenvalue_iff_dirichletCountingLe_lt_of_isBounded {n : ℕ}
    [NeZero n] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    lam < dirichletVariationalEigenvalue Ω k ↔ dirichletCountingLe Ω lam < k :=
  TauCeti.PDE.lt_dirichletVariationalEigenvalue_iff_dirichletCountingLe_lt hne
    (TauCeti.PDE.finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hbd hne lam) hk

/-- Counting–eigenvalue sandwich on any bounded nonempty open set `Ω ⊆ ℝ^n` (`n ≥ 1`): for
every `k ≥ 1` and `lam : ℝ`, both `λ_k(Ω) ≤ lam ↔ k ≤ N_Ω(lam)` and
`lam < λ_k(Ω) ↔ N_Ω(lam) < k` hold. -/
theorem dirichletVariationalEigenvalue_counting_sandwich {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    (dirichletVariationalEigenvalue Ω k ≤ lam ↔ k ≤ dirichletCountingLe Ω lam) ∧
      (lam < dirichletVariationalEigenvalue Ω k ↔ dirichletCountingLe Ω lam < k) :=
  ⟨dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe_of_isBounded hbd hne hk lam,
    lt_dirichletVariationalEigenvalue_iff_dirichletCountingLe_lt_of_isBounded hbd hne hk lam⟩

/-- Upper spectral sandwich bound: `lam < λ_{N_Ω(lam) + 1}(Ω)` on bounded nonempty `Ω`. -/
theorem lt_dirichletVariationalEigenvalue_dirichletCountingLe_add_one {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) (lam : ℝ) :
    lam < dirichletVariationalEigenvalue Ω (dirichletCountingLe Ω lam + 1) :=
  (lt_dirichletVariationalEigenvalue_iff_dirichletCountingLe_lt_of_isBounded hbd hne
    (Nat.le_add_left 1 _) lam).mpr (Nat.lt_succ_self _)

/-- Lower spectral sandwich bound: whenever `1 ≤ N_Ω(lam)`, `λ_{N_Ω(lam)}(Ω) ≤ lam`. -/
theorem dirichletVariationalEigenvalue_dirichletCountingLe_le {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {lam : ℝ} (hpos : 1 ≤ dirichletCountingLe Ω lam) :
    dirichletVariationalEigenvalue Ω (dirichletCountingLe Ω lam) ≤ lam :=
  (dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe_of_isBounded hbd hne hpos lam).mpr
    le_rfl

end CountingSandwich

/-! ### Coordinate Permutations and General Open Orthotopes -/

section PermutationsAndIsOpenOrthotope

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin n)` pulling coordinates back by a
permutation `σ : Equiv.Perm (Fin n)` so that `(coordPermEquiv σ x) i = x (σ i)`. -/
def coordPermEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm

/-- Definitional expansion of `coordPermEquiv`. -/
theorem coordPermEquiv_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    coordPermEquiv σ = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm := by
  rfl

/-- Coordinate evaluation of `coordPermEquiv`: `(coordPermEquiv σ x) i = x (σ i)`. -/
@[simp]
theorem coordPermEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordPermEquiv σ x i = x (σ i) := by
  rw [coordPermEquiv_def, LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

/-- Inverse permutation for `coordPermEquiv`. -/
@[simp]
theorem coordPermEquiv_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (coordPermEquiv σ).symm = coordPermEquiv σ.symm := by
  rw [coordPermEquiv_def, coordPermEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    Equiv.symm_symm]

/-- Mapping `Convex.orthotopeOpen a` by `coordPermEquiv σ` produces `Convex.orthotopeOpen (a ∘ σ)`.
-/
theorem mapOpen_coordPermEquiv_orthotopeOpen {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Fin n → ℝ) :
    TauCeti.PDE.mapOpen (coordPermEquiv σ).toAffineIsometryEquiv (Convex.orthotopeOpen a) =
      Convex.orthotopeOpen (a ∘ σ) := by
  ext y
  change y ∈ (TauCeti.PDE.mapOpen (coordPermEquiv σ).toAffineIsometryEquiv
    (Convex.orthotopeOpen a) : Set _) ↔ y ∈ Convex.orthotopeOpen (a ∘ σ)
  rw [TauCeti.PDE.coe_mapOpen, Convex.mem_orthotopeOpen_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    rw [SetLike.mem_coe, Convex.mem_orthotopeOpen_iff] at hx
    simpa [Function.comp_apply] using hx (σ j)
  · intro hy
    refine ⟨(coordPermEquiv σ).symm y, ?_, ?_⟩
    · rw [SetLike.mem_coe, Convex.mem_orthotopeOpen_iff]
      intro i
      simpa [Function.comp_apply] using hy (σ.symm i)
    · exact (coordPermEquiv σ).apply_symm_apply y

/-- Coordinate permutation invariance of variational Dirichlet eigenvalues on symmetric open
orthotopes. -/
theorem dirichletVariationalEigenvalue_orthotopeOpen_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Fin n → ℝ) (k : ℕ) :
    dirichletVariationalEigenvalue (Convex.orthotopeOpen (a ∘ σ)) k =
      dirichletVariationalEigenvalue (Convex.orthotopeOpen a) k := by
  rw [← mapOpen_coordPermEquiv_orthotopeOpen σ a,
    DirichletLaplacian.dirichletVariationalEigenvalue_mapOpen]

/-- Coordinate permutation invariance of the variational Dirichlet counting function on symmetric
open orthotopes. -/
theorem dirichletCountingLe_orthotopeOpen_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Fin n → ℝ) (lam : ℝ) :
    dirichletCountingLe (Convex.orthotopeOpen (a ∘ σ)) lam =
      dirichletCountingLe (Convex.orthotopeOpen a) lam := by
  rw [← mapOpen_coordPermEquiv_orthotopeOpen σ a,
    DirichletLaplacian.dirichletCountingLe_mapOpen]

/-- Predicate characterizing an arbitrary (possibly translated and rotated) nonempty open
orthotope in `EuclideanSpace ℝ (Fin n)`. -/
def IsOpenOrthotope {n : ℕ} (R : Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
    (∀ i, 0 < a i) ∧ TauCeti.PDE.mapOpen e R = Convex.orthotopeOpen a

/-- Definitional expansion of `IsOpenOrthotope`. -/
theorem isOpenOrthotope_def {n : ℕ} (R : Opens (EuclideanSpace ℝ (Fin n))) :
    IsOpenOrthotope R =
      ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
        (∀ i, 0 < a i) ∧ TauCeti.PDE.mapOpen e R = Convex.orthotopeOpen a := by
  rfl

/-- Characterization of `IsOpenOrthotope` as an equivalence. -/
theorem isOpenOrthotope_iff {n : ℕ} (R : Opens (EuclideanSpace ℝ (Fin n))) :
    IsOpenOrthotope R ↔
      ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
        (∀ i, 0 < a i) ∧ TauCeti.PDE.mapOpen e R = Convex.orthotopeOpen a := by
  rfl

private theorem mapOpen_refl {n : ℕ} (R : Opens (EuclideanSpace ℝ (Fin n))) :
    TauCeti.PDE.mapOpen (AffineIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) R = R := by
  ext x
  change x ∈ (TauCeti.PDE.mapOpen (AffineIsometryEquiv.refl ℝ _) R : Set _) ↔ x ∈ R
  rw [TauCeti.PDE.coe_mapOpen]
  simp

private theorem mapOpen_trans {n : ℕ}
    (e₁ e₂ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (R : Opens (EuclideanSpace ℝ (Fin n))) :
    TauCeti.PDE.mapOpen (e₁.trans e₂) R = TauCeti.PDE.mapOpen e₂ (TauCeti.PDE.mapOpen e₁ R) := by
  refine SetLike.coe_injective ?_
  ext x
  rw [TauCeti.PDE.coe_mapOpen, TauCeti.PDE.coe_mapOpen, TauCeti.PDE.coe_mapOpen]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e₁ z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩

/-- Every symmetric open orthotope `Convex.orthotopeOpen a` with positive semi-axes satisfies
`IsOpenOrthotope`. -/
theorem isOpenOrthotope_orthotopeOpen {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    IsOpenOrthotope (Convex.orthotopeOpen a) :=
  ⟨AffineIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)), a, ha, mapOpen_refl _⟩

/-- Every nonempty open box `TauCeti.PDE.boxDomain a b` (`∀ i, a i < b i`) satisfies
`IsOpenOrthotope`. -/
theorem isOpenOrthotope_boxDomain {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    IsOpenOrthotope (TauCeti.PDE.boxDomain a b) := by
  let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (a i + b i) / 2
  let c : Fin n → ℝ := fun i ↦ (b i - a i) / 2
  let e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) (-m)
  refine ⟨e, c, fun i ↦ by dsimp only [c]; linarith [hab i], ?_⟩
  ext y
  change y ∈ (TauCeti.PDE.mapOpen e (TauCeti.PDE.boxDomain a b) : Set _) ↔
    y ∈ Convex.orthotopeOpen c
  rw [TauCeti.PDE.coe_mapOpen, Convex.mem_orthotopeOpen_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hxi : a i < x i ∧ x i < b i :=
      (TauCeti.PDE.mem_boxDomain.mp hx i)
    have he : e x i = x i - (a i + b i) / 2 := by
      simp [e, m, sub_eq_neg_add]
    rw [he, abs_lt]
    dsimp only [c]
    exact ⟨by linarith, by linarith⟩
  · intro hy
    refine ⟨m + y, ?_, ?_⟩
    · rw [SetLike.mem_coe, TauCeti.PDE.mem_boxDomain]
      intro i
      have hyi := abs_lt.mp (hy i)
      have hmy : (m + y) i = (a i + b i) / 2 + y i := by
        simp [m]
      rw [hmy, Set.mem_Ioo]
      dsimp only [c] at hyi
      exact ⟨by linarith, by linarith⟩
    · simp [e, vadd_eq_add]

/-- Every nonempty open coordinate box `TauCeti.PDE.openBox a b` (`∀ i, a i < b i`) satisfies
`IsOpenOrthotope`. -/
theorem isOpenOrthotope_openBox {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    IsOpenOrthotope (TauCeti.PDE.openBox a b) := by
  rw [← TauCeti.PDE.boxDomain_eq_openBox]
  exact isOpenOrthotope_boxDomain hab

/-- Affine Euclidean isometries preserve `IsOpenOrthotope`. -/
theorem IsOpenOrthotope.mapOpen {n : ℕ}
    {R : Opens (EuclideanSpace ℝ (Fin n))} (hR : IsOpenOrthotope R)
    (e' : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsOpenOrthotope (TauCeti.PDE.mapOpen e' R) := by
  obtain ⟨e, a, ha, he⟩ := hR
  refine ⟨e'.symm.trans e, a, ha, ?_⟩
  rw [mapOpen_trans]
  have hcancel : TauCeti.PDE.mapOpen e'.symm (TauCeti.PDE.mapOpen e' R) = R := by
    rw [← mapOpen_trans]
    ext x
    change x ∈ (TauCeti.PDE.mapOpen (e'.trans e'.symm) R : Set _) ↔ x ∈ R
    rw [TauCeti.PDE.coe_mapOpen]
    simp
  rw [hcancel, he]

/-- Every open orthotope is nonempty. -/
theorem IsOpenOrthotope.nonempty {n : ℕ} {R : Opens (EuclideanSpace ℝ (Fin n))}
    (hR : IsOpenOrthotope R) :
    (R : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
  obtain ⟨e, a, ha, he⟩ := hR
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ (TauCeti.PDE.mapOpen e R : Set _) := by
    rw [he]
    exact Convex.zero_mem_orthotopeOpen ha
  rw [TauCeti.PDE.coe_mapOpen] at h0
  obtain ⟨x, hx, _⟩ := h0
  exact ⟨x, hx⟩

/-- Every open orthotope is bounded. -/
theorem IsOpenOrthotope.isBounded {n : ℕ} {R : Opens (EuclideanSpace ℝ (Fin n))}
    (hR : IsOpenOrthotope R) :
    Bornology.IsBounded (R : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨e, a, _, he⟩ := hR
  obtain ⟨M, hM⟩ := (Convex.isBounded_orthotopeOpen a).subset_ball 0
  rw [Metric.isBounded_iff_subset_closedBall (e.symm 0)]
  refine ⟨M, fun x hx ↦ ?_⟩
  have hex : e x ∈ (TauCeti.PDE.mapOpen e R : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [TauCeti.PDE.coe_mapOpen]
    exact ⟨x, hx, rfl⟩
  rw [he] at hex
  have hlt := hM hex
  rw [Metric.mem_ball] at hlt
  rw [Metric.mem_closedBall, ← e.isometry.dist_eq x (e.symm 0), e.apply_symm_apply]
  exact hlt.le

/-- Every open orthotope is convex. -/
theorem IsOpenOrthotope.convex {n : ℕ} {R : Opens (EuclideanSpace ℝ (Fin n))}
    (hR : IsOpenOrthotope R) :
    Convex ℝ (R : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨e, a, _, he⟩ := hR
  let T : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.symm.toAffineEquiv.toAffineMap
  have himg : T '' (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) =
      (R : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp only [Set.mem_image, T, AffineEquiv.coe_toAffineMap, AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← he, TauCeti.PDE.coe_mapOpen]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  rw [← himg]
  exact (Convex.convex_orthotopeOpen a).affine_image T

/-- Every open orthotope `R` admits an affine Euclidean isometry `e` and sorted positive
semi-axes `a : Fin n → ℝ` (`Monotone a`) with `mapOpen e R = Convex.orthotopeOpen a`. -/
theorem IsOpenOrthotope.exists_affineIsometryEquiv_monotone {n : ℕ}
    {R : Opens (EuclideanSpace ℝ (Fin n))} (hR : IsOpenOrthotope R) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
      (∀ i, 0 < a i) ∧ Monotone a ∧ TauCeti.PDE.mapOpen e R = Convex.orthotopeOpen a := by
  obtain ⟨e₀, a₀, ha₀, he₀⟩ := hR
  let σ : Equiv.Perm (Fin n) := Tuple.sort a₀
  refine ⟨e₀.trans (coordPermEquiv σ).toAffineIsometryEquiv, a₀ ∘ σ,
    fun i ↦ ha₀ (σ i), Tuple.monotone_sort a₀, ?_⟩
  rw [mapOpen_trans, he₀, mapOpen_coordPermEquiv_orthotopeOpen]

end PermutationsAndIsOpenOrthotope

end

end Papers.arxiv_2604_11114
