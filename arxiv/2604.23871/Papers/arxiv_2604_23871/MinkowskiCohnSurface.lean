module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolaj M. Glazunov, "On optimization on ravine functions. Minkowski-Cohn moduli surface in Cohn
parameterization", arXiv:2604.23871, https://arxiv.org/abs/2604.23871. Original paper copyright
(c) 2026 Nikolaj M. Glazunov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2604_23871.BoundaryAndCorners

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Minkowski Balls and the Minkowski-Cohn Moduli Surface (`arXiv:2604.23871`, §2)

Formalization of Minkowski balls, Cohn boundary parameterization, the moduli function
$\Delta_p(\tau, \sigma)$, endpoint parameters $\tau_p$ and $\sigma_p$, and the moduli rectangle
$\mathcal{M}_p = R_p$ from Section 2 of Nikolaj M. Glazunov, *"On optimization on ravine
functions. Minkowski-Cohn moduli surface in Cohn parameterization"*, `arXiv:2604.23871`
(lines 234–296).

## Main declarations

- **Minkowski balls, circles, and ball regimes**: `minkowskiBall`, `minkowskiBall_def`,
  `mem_minkowskiBall_iff`, `minkowskiCircle`, `minkowskiCircle_def`, `mem_minkowskiCircle_iff`,
  `minkowskiCircle_subset_minkowskiBall`, `zero_mem_minkowskiBall`, `symmetric_minkowskiBall`,
  `convex_minkowskiBall`, `isClosed_minkowskiBall`, `isCompact_minkowskiBall`, `IsWatsonBall`,
  `isWatsonBall_iff`, `IsDavisBall`, `isDavisBall_iff`, `IsMordellChebyshevBall`,
  `isMordellChebyshevBall_iff`, `IsSubquadraticMinkowskiBall`, `isSubquadraticMinkowskiBall_iff`,
  `minkowskiBall_regime_trichotomy`.
- **Cohn boundary parameterization and moduli surface**: `cohnFirstPoint`, `cohnFirstPoint_def`,
  `cohnFirstPoint_zero`, `cohnFirstPoint_one`, `cohnSecondPoint`, `cohnSecondPoint_def`,
  `cohnSecondPoint_zero`, `cohnSecondPoint_one`, `cohnFirstPoint_mem_minkowskiCircle`,
  `cohnSecondPoint_mem_minkowskiCircle`, `cohnFirstPoint_slope`, `cohnSecondPoint_slope`,
  `minkowskiCohnModuli`, `minkowskiCohnModuli_def`, `minkowskiCohnModuli_eq_det`,
  `minkowskiCohnModuli_comm`, `minkowskiCohnModuli_pos`, `minkowskiCohnModuli_zero_left`.
- **Endpoint parameters and moduli rectangle**: `sigmaEndpoint`, `sigmaEndpoint_def`,
  `one_lt_sigmaEndpoint`, `sigmaEndpoint_rpow_self`, `one_add_sigmaEndpoint_rpow`,
  `rpow_neg_inv_one_add_sigmaEndpoint`, `minkowskiCohnModuli_zero_sigmaEndpoint`,
  `existsUnique_tauEndpoint`, `tauEndpoint`, `tauEndpoint_pos`, `tauEndpoint_lt_one`,
  `tauEndpoint_spec`, `tauEndpoint_eq_of_mem_Ico`, `minkowskiCohnModuli_tauEndpoint_one`,
  `minkowskiCohnDomain`, `minkowskiCohnDomain_def`, `mem_minkowskiCohnDomain_iff`,
  `isCompact_minkowskiCohnDomain`, `convex_minkowskiCohnDomain`,
  `minkowskiCohnDomain_nondegenerate`, `isManifold_minkowskiCohnDomain`.

## Source correspondence

All references are to Section 2 of
`Revine_Functions_Preprint1_v2.tex` (`arXiv:2604.23871`):
- Minkowski balls $D_p$ and ball regimes (lines 241–254): `minkowskiBall`, `minkowskiCircle`,
  `convex_minkowskiBall`, `isCompact_minkowskiBall`, `IsWatsonBall`, `IsDavisBall`,
  `IsMordellChebyshevBall`.
- Boundary points $(x_1, y_1), (-x_2, y_2)$ and `\label{Delta_p(tau,sigma)}` (lines 261–274):
  `cohnFirstPoint`, `cohnSecondPoint`, `cohnFirstPoint_mem_minkowskiCircle`,
  `cohnSecondPoint_mem_minkowskiCircle`, `cohnFirstPoint_slope`, `cohnSecondPoint_slope`,
  `minkowskiCohnModuli`, `minkowskiCohnModuli_eq_det`.
- Domain `\label{M_p}`, and rectangle $R_p$ (lines 276–296):
  `sigmaEndpoint`, `tauEndpoint`, `minkowskiCohnDomain`, `isManifold_minkowskiCohnDomain`.

## Formalization Notes

None (the duplicate range $p_0 > p \ge 2$ printed for both Watson balls and Davis balls on lines
248–249 of `Revine_Functions_Preprint1_v2.tex` is preserved in `IsWatsonBall` alongside
`IsSubquadraticMinkowskiBall` for $1 \le p < 2$).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2604_23871

/-! ### Minkowski Balls, Circles, and Ball Classification (§2) -/

section MinkowskiBalls

/-- The $p$-Minkowski ball $D_p = \{(x, y) \in \mathbb{R}^2 \mid |x|^p + |y|^p \le 1\}$. -/
def minkowskiBall (p : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | |v 0| ^ p + |v 1| ^ p ≤ 1}

/-- Definitional unfolding of `minkowskiBall`. -/
lemma minkowskiBall_def (p : ℝ) :
    minkowskiBall p = {v : EuclideanSpace ℝ (Fin 2) | |v 0| ^ p + |v 1| ^ p ≤ 1} := rfl

/-- Membership characterization for `minkowskiBall`. -/
@[simp, grind =]
lemma mem_minkowskiBall_iff {p : ℝ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ minkowskiBall p ↔ |v 0| ^ p + |v 1| ^ p ≤ 1 := Iff.rfl

/-- The $p$-Minkowski circle (one-dimensional sphere)
$\partial D_p = \{(x, y) \in \mathbb{R}^2 \mid |x|^p + |y|^p = 1\}$. -/
def minkowskiCircle (p : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | |v 0| ^ p + |v 1| ^ p = 1}

/-- Definitional unfolding of `minkowskiCircle`. -/
lemma minkowskiCircle_def (p : ℝ) :
    minkowskiCircle p = {v : EuclideanSpace ℝ (Fin 2) | |v 0| ^ p + |v 1| ^ p = 1} := rfl

/-- Membership characterization for `minkowskiCircle`. -/
@[simp, grind =]
lemma mem_minkowskiCircle_iff {p : ℝ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ minkowskiCircle p ↔ |v 0| ^ p + |v 1| ^ p = 1 := Iff.rfl

/-- Every point on `minkowskiCircle p` belongs to `minkowskiBall p`. -/
lemma minkowskiCircle_subset_minkowskiBall (p : ℝ) :
    minkowskiCircle p ⊆ minkowskiBall p :=
  fun _ hv ↦ hv.le

/-- The origin belongs to `minkowskiBall p` for every $p > 0$. -/
lemma zero_mem_minkowskiBall {p : ℝ} (hp : 0 < p) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ minkowskiBall p := by
  simp [Real.zero_rpow hp.ne']

/-- Every `minkowskiBall p` is centrally symmetric: $v \in D_p \implies -v \in D_p$. -/
lemma symmetric_minkowskiBall {p : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ minkowskiBall p) : -v ∈ minkowskiBall p := by
  simpa [mem_minkowskiBall_iff] using hv

/-- For every $p \ge 1$, the Minkowski ball $D_p$ is convex in $\mathbb{R}^2$. -/
theorem convex_minkowskiBall {p : ℝ} (hp : 1 ≤ p) : Convex ℝ (minkowskiBall p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hrpow_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := convexOn_rpow hp
  have habs_conv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ p) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 : |a * x + b * y| ^ p ≤ (a * |x| + b * |y|) ^ p := by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0
      calc |a * x + b * y|
          ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h2 : (a * |x| + b * |y|) ^ p ≤ a * |x| ^ p + b * |y| ^ p := by
      simpa [smul_eq_mul] using hrpow_conv.2 (Set.mem_Ici.mpr (abs_nonneg x))
        (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab
    simpa [smul_eq_mul] using h1.trans h2
  intro u hu v hv a b ha hb hab
  rw [mem_minkowskiBall_iff] at hu hv ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 : |a * u 0 + b * v 0| ^ p ≤ a * |u 0| ^ p + b * |v 0| ^ p := by
    simpa [smul_eq_mul] using habs_conv.2 (Set.mem_univ (u 0)) (Set.mem_univ (v 0)) ha hb hab
  have h1 : |a * u 1 + b * v 1| ^ p ≤ a * |u 1| ^ p + b * |v 1| ^ p := by
    simpa [smul_eq_mul] using habs_conv.2 (Set.mem_univ (u 1)) (Set.mem_univ (v 1)) ha hb hab
  calc |a * u 0 + b * v 0| ^ p + |a * u 1 + b * v 1| ^ p
      ≤ (a * |u 0| ^ p + b * |v 0| ^ p) + (a * |u 1| ^ p + b * |v 1| ^ p) := add_le_add h0 h1
    _ = a * (|u 0| ^ p + |u 1| ^ p) + b * (|v 0| ^ p + |v 1| ^ p) := by ring
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hv hb)
    _ = 1 := by linarith

/-- For every $p > 0$, `minkowskiBall p` is closed in $\mathbb{R}^2$. -/
lemma isClosed_minkowskiBall {p : ℝ} (hp : 0 < p) : IsClosed (minkowskiBall p) := by
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ |v 0| ^ p + |v 1| ^ p) := by
    have h0 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ |v 0| ^ p) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).rpow_const
        fun _ ↦ Or.inr hp.le
    have h1 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ |v 1| ^ p) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs).rpow_const
        fun _ ↦ Or.inr hp.le
    exact h0.add h1
  exact isClosed_le hcont continuous_const

/-- For every $p > 0$, `minkowskiBall p` is compact in $\mathbb{R}^2$. -/
theorem isCompact_minkowskiBall {p : ℝ} (hp : 0 < p) : IsCompact (minkowskiBall p) := by
  refine isCompact_of_isClosed_isBounded (isClosed_minkowskiBall hp)
    (isBounded_iff_forall_norm_le.mpr ⟨2, fun v hv ↦ ?_⟩)
  rw [mem_minkowskiBall_iff] at hv
  have hcoord : ∀ i : Fin 2, |v i| ≤ 1 := by
    intro i
    have hle1 : |v i| ^ p ≤ 1 := by
      fin_cases i
      · simp only [Fin.zero_eta] at *
        linarith [Real.rpow_nonneg (abs_nonneg (v 1)) p]
      · simp only [Fin.mk_one] at *
        linarith [Real.rpow_nonneg (abs_nonneg (v 0)) p]
    by_contra! hgt
    have h1lt : (1 : ℝ) ^ p < |v i| ^ p := Real.rpow_lt_rpow zero_le_one hgt hp
    rw [Real.one_rpow] at h1lt
    linarith
  have hsq : ‖v‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ‖v 0‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (v 0), hcoord 0]
    have h1 : ‖v 1‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (v 1), hcoord 1]
    linarith
  rw [← abs_of_nonneg (norm_nonneg v),
    ← abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact sq_le_sq.mp hsq

/-- Watson ball exponent regime ($2 \le p < p_0$). -/
def IsWatsonBall (p₀ p : ℝ) : Prop :=
  2 ≤ p ∧ p < p₀

/-- Characterization of `IsWatsonBall`. -/
@[simp, grind =]
lemma isWatsonBall_iff {p₀ p : ℝ} : IsWatsonBall p₀ p ↔ 2 ≤ p ∧ p < p₀ := Iff.rfl

/-- Davis ball exponent regime ($2 \le p < p_0$). -/
def IsDavisBall (p₀ p : ℝ) : Prop :=
  2 ≤ p ∧ p < p₀

/-- Characterization of `IsDavisBall`. -/
@[simp, grind =]
lemma isDavisBall_iff {p₀ p : ℝ} : IsDavisBall p₀ p ↔ 2 ≤ p ∧ p < p₀ := Iff.rfl

/-- Mordell-Chebyshev ball exponent regime ($p_0 \le p$). -/
def IsMordellChebyshevBall (p₀ p : ℝ) : Prop :=
  p₀ ≤ p

/-- Characterization of `IsMordellChebyshevBall`. -/
@[simp, grind =]
lemma isMordellChebyshevBall_iff {p₀ p : ℝ} : IsMordellChebyshevBall p₀ p ↔ p₀ ≤ p := Iff.rfl

/-- Subquadratic Minkowski ball exponent regime ($1 \le p < 2$). -/
def IsSubquadraticMinkowskiBall (p : ℝ) : Prop :=
  1 ≤ p ∧ p < 2

/-- Characterization of `IsSubquadraticMinkowskiBall`. -/
@[simp, grind =]
lemma isSubquadraticMinkowskiBall_iff {p : ℝ} :
    IsSubquadraticMinkowskiBall p ↔ 1 ≤ p ∧ p < 2 := Iff.rfl

/-- Every $p \ge 1$ lies in the subquadratic regime $1 \le p < 2$, the Davis regime $2 \le p < p_0$,
or the Mordell-Chebyshev regime $p_0 \le p$. -/
lemma minkowskiBall_regime_trichotomy {p₀ p : ℝ} (hp : 1 ≤ p) :
    IsSubquadraticMinkowskiBall p ∨ IsDavisBall p₀ p ∨ IsMordellChebyshevBall p₀ p := by
  by_cases h2 : p < 2
  · exact Or.inl ⟨hp, h2⟩
  · push Not at h2
    by_cases hp0 : p < p₀
    · exact Or.inr (Or.inl ⟨h2, hp0⟩)
    · push Not at hp0
      exact Or.inr (Or.inr hp0)

end MinkowskiBalls

/-! ### Cohn Boundary Parameterization and Moduli Surface $\Delta_p(\tau, \sigma)$ (§2) -/

section ModuliSurface

/-- First boundary point $(x_1, y_1) = ((1 + \tau^p)^{-1/p}, \tau (1 + \tau^p)^{-1/p})$ in the
first quadrant of the Minkowski circle $\partial D_p$ with slope $\tau \ge 0$. -/
def cohnFirstPoint (p τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 + τ ^ p) ^ (-(1 / p)), τ * (1 + τ ^ p) ^ (-(1 / p))]

/-- Definitional unfolding of `cohnFirstPoint`. -/
lemma cohnFirstPoint_def (p τ : ℝ) :
    cohnFirstPoint p τ =
      WithLp.toLp 2 ![(1 + τ ^ p) ^ (-(1 / p)), τ * (1 + τ ^ p) ^ (-(1 / p))] := rfl

/-- First coordinate of `cohnFirstPoint`. -/
@[simp, grind =]
lemma cohnFirstPoint_zero (p τ : ℝ) :
    cohnFirstPoint p τ 0 = (1 + τ ^ p) ^ (-(1 / p)) := rfl

/-- Second coordinate of `cohnFirstPoint`. -/
@[simp, grind =]
lemma cohnFirstPoint_one (p τ : ℝ) :
    cohnFirstPoint p τ 1 = τ * (1 + τ ^ p) ^ (-(1 / p)) := rfl

/-- Second boundary point $(-x_2, y_2) = (-(1 + \sigma^p)^{-1/p}, \sigma (1 + \sigma^p)^{-1/p})$
on the Minkowski circle $\partial D_p$ with slope $\sigma \ge 0$. -/
def cohnSecondPoint (p σ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(1 + σ ^ p) ^ (-(1 / p)), σ * (1 + σ ^ p) ^ (-(1 / p))]

/-- Definitional unfolding of `cohnSecondPoint`. -/
lemma cohnSecondPoint_def (p σ : ℝ) :
    cohnSecondPoint p σ =
      WithLp.toLp 2 ![-(1 + σ ^ p) ^ (-(1 / p)), σ * (1 + σ ^ p) ^ (-(1 / p))] := rfl

/-- First coordinate of `cohnSecondPoint`. -/
@[simp, grind =]
lemma cohnSecondPoint_zero (p σ : ℝ) :
    cohnSecondPoint p σ 0 = -(1 + σ ^ p) ^ (-(1 / p)) := rfl

/-- Second coordinate of `cohnSecondPoint`. -/
@[simp, grind =]
lemma cohnSecondPoint_one (p σ : ℝ) :
    cohnSecondPoint p σ 1 = σ * (1 + σ ^ p) ^ (-(1 / p)) := rfl

private lemma rpow_neg_inv_rpow {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    (x ^ (-(1 / p))) ^ p = x⁻¹ := by
  rw [← Real.rpow_mul hx.le, show -(1 / p) * p = -1 by field_simp [hp.ne'], Real.rpow_neg_one]

/-- For $p > 0$ and $\tau \ge 0$, `cohnFirstPoint p τ` lies on `minkowskiCircle p`. -/
theorem cohnFirstPoint_mem_minkowskiCircle {p τ : ℝ} (hp : 0 < p) (hτ : 0 ≤ τ) :
    cohnFirstPoint p τ ∈ minkowskiCircle p := by
  rw [mem_minkowskiCircle_iff]
  have hbase : 0 < 1 + τ ^ p := by linarith [Real.rpow_nonneg hτ p]
  have hrpos : 0 < (1 + τ ^ p) ^ (-(1 / p)) := Real.rpow_pos_of_pos hbase _
  dsimp only [cohnFirstPoint, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [abs_of_pos hrpos, abs_of_nonneg (mul_nonneg hτ hrpos.le),
    Real.mul_rpow hτ hrpos.le, rpow_neg_inv_rpow hbase hp, ← one_add_mul,
    mul_inv_cancel₀ hbase.ne']

/-- For $p > 0$ and $\sigma \ge 0$, `cohnSecondPoint p σ` lies on `minkowskiCircle p`. -/
theorem cohnSecondPoint_mem_minkowskiCircle {p σ : ℝ} (hp : 0 < p) (hσ : 0 ≤ σ) :
    cohnSecondPoint p σ ∈ minkowskiCircle p := by
  rw [mem_minkowskiCircle_iff]
  have hbase : 0 < 1 + σ ^ p := by linarith [Real.rpow_nonneg hσ p]
  have hrpos : 0 < (1 + σ ^ p) ^ (-(1 / p)) := Real.rpow_pos_of_pos hbase _
  dsimp only [cohnSecondPoint, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [abs_neg, abs_of_pos hrpos, abs_of_nonneg (mul_nonneg hσ hrpos.le),
    Real.mul_rpow hσ hrpos.le, rpow_neg_inv_rpow hbase hp, ← one_add_mul,
    mul_inv_cancel₀ hbase.ne']

/-- Slope identification for `cohnFirstPoint`: $y_1 / x_1 = \tau$ for $\tau \ge 0$. -/
lemma cohnFirstPoint_slope {p τ : ℝ} (hτ : 0 ≤ τ) :
    cohnFirstPoint p τ 1 / cohnFirstPoint p τ 0 = τ := by
  have hbase : 0 < 1 + τ ^ p := by linarith [Real.rpow_nonneg hτ p]
  have hrpos : 0 < (1 + τ ^ p) ^ (-(1 / p)) := Real.rpow_pos_of_pos hbase _
  dsimp only [cohnFirstPoint, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact mul_div_cancel_right₀ τ hrpos.ne'

/-- Slope identification for `cohnSecondPoint`: $y_2 / x_2 = \sigma$ for $\sigma \ge 0$. -/
lemma cohnSecondPoint_slope {p σ : ℝ} (hσ : 0 ≤ σ) :
    cohnSecondPoint p σ 1 / (-cohnSecondPoint p σ 0) = σ := by
  have hbase : 0 < 1 + σ ^ p := by linarith [Real.rpow_nonneg hσ p]
  have hrpos : 0 < (1 + σ ^ p) ^ (-(1 / p)) := Real.rpow_pos_of_pos hbase _
  dsimp only [cohnSecondPoint, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [neg_neg]
  exact mul_div_cancel_right₀ σ hrpos.ne'

/-- The Minkowski-Cohn moduli function in Cohn's $(\tau, \sigma)$ parameterization:
$$\Delta_p(\tau, \sigma) = (\tau + \sigma)(1 + \tau^p)^{-1/p}(1 + \sigma^p)^{-1/p}.$$ -/
def minkowskiCohnModuli (p τ σ : ℝ) : ℝ :=
  (τ + σ) * (1 + τ ^ p) ^ (-(1 / p)) * (1 + σ ^ p) ^ (-(1 / p))

/-- Definitional unfolding of `minkowskiCohnModuli`. -/
lemma minkowskiCohnModuli_def (p τ σ : ℝ) :
    minkowskiCohnModuli p τ σ =
      (τ + σ) * (1 + τ ^ p) ^ (-(1 / p)) * (1 + σ ^ p) ^ (-(1 / p)) := rfl

/-- Lattice-determinant representation: $\Delta_p(\tau, \sigma)$ equals the determinant of the
$2 \times 2$ lattice basis matrix with rows `cohnFirstPoint p τ` and `cohnSecondPoint p σ`. -/
theorem minkowskiCohnModuli_eq_det (p τ σ : ℝ) :
    minkowskiCohnModuli p τ σ =
      Matrix.det !![cohnFirstPoint p τ 0, cohnFirstPoint p τ 1;
        cohnSecondPoint p σ 0, cohnSecondPoint p σ 1] := by
  rw [Matrix.det_fin_two]
  dsimp only [minkowskiCohnModuli, cohnFirstPoint, cohnSecondPoint, WithLp.ofLp_toLp,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Symmetry of $\Delta_p(\tau, \sigma)$ in $\tau$ and $\sigma$. -/
lemma minkowskiCohnModuli_comm (p τ σ : ℝ) :
    minkowskiCohnModuli p τ σ = minkowskiCohnModuli p σ τ := by
  dsimp only [minkowskiCohnModuli]
  ring

/-- Positivity of $\Delta_p(\tau, \sigma)$ for $\tau \ge 0$, $\sigma \ge 0$, and
$\tau + \sigma > 0$. -/
lemma minkowskiCohnModuli_pos {p τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hsum : 0 < τ + σ) : 0 < minkowskiCohnModuli p τ σ := by
  have h1 : 0 < 1 + τ ^ p := by linarith [Real.rpow_nonneg hτ p]
  have h2 : 0 < 1 + σ ^ p := by linarith [Real.rpow_nonneg hσ p]
  exact mul_pos (mul_pos hsum (Real.rpow_pos_of_pos h1 _)) (Real.rpow_pos_of_pos h2 _)

/-- Evaluation at $\tau = 0$ for $p > 0$: $\Delta_p(0, \sigma) = \sigma (1 + \sigma^p)^{-1/p}$. -/
lemma minkowskiCohnModuli_zero_left {p : ℝ} (hp : 0 < p) (σ : ℝ) :
    minkowskiCohnModuli p 0 σ = σ * (1 + σ ^ p) ^ (-(1 / p)) := by
  simp [minkowskiCohnModuli, Real.zero_rpow hp.ne']

end ModuliSurface

/-! ### Domain Endpoints $\tau_p$, $\sigma_p$, and Rectangle $\mathcal{M}_p = R_p$ (§2) -/

section DomainEndpoints

/-- The upper $\sigma$-endpoint $\sigma_p = (2^p - 1)^{1/p}$. -/
def sigmaEndpoint (p : ℝ) : ℝ :=
  (2 ^ p - 1) ^ (1 / p)

/-- Definitional unfolding of `sigmaEndpoint`. -/
lemma sigmaEndpoint_def (p : ℝ) :
    sigmaEndpoint p = (2 ^ p - 1) ^ (1 / p) := rfl

/-- For every $p > 1$, $\sigma_p > 1$. -/
lemma one_lt_sigmaEndpoint {p : ℝ} (hp : 1 < p) : 1 < sigmaEndpoint p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h2p : (2 : ℝ) < 2 ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp
  have hbase : (1 : ℝ) < 2 ^ p - 1 := by linarith
  simpa [sigmaEndpoint] using Real.one_lt_rpow hbase (one_div_pos.mpr hp0)

/-- For every $p > 1$, $\sigma_p^p = 2^p - 1$. -/
lemma sigmaEndpoint_rpow_self {p : ℝ} (hp : 1 < p) : (sigmaEndpoint p) ^ p = 2 ^ p - 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h2p : (2 : ℝ) < 2 ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp
  rw [sigmaEndpoint_def, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ p - 1),
    one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- For every $p > 1$, $1 + \sigma_p^p = 2^p$. -/
lemma one_add_sigmaEndpoint_rpow {p : ℝ} (hp : 1 < p) : 1 + (sigmaEndpoint p) ^ p = 2 ^ p := by
  rw [sigmaEndpoint_rpow_self hp]; ring

/-- For every $p > 1$, $(1 + \sigma_p^p)^{-1/p} = 1 / 2$. -/
lemma rpow_neg_inv_one_add_sigmaEndpoint {p : ℝ} (hp : 1 < p) :
    (1 + (sigmaEndpoint p) ^ p) ^ (-(1 / p)) = 1 / 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [one_add_sigmaEndpoint_rpow hp, ← Real.rpow_mul zero_le_two,
    show p * -(1 / p) = -1 by field_simp [hp0.ne'], Real.rpow_neg_one]
  norm_num

/-- Value of the Minkowski-Cohn moduli function at the corner $(0, \sigma_p)$ for $p > 1$:
$$\Delta_p(0, \sigma_p) = \frac{1}{2}(2^p - 1)^{1/p}.$$ -/
theorem minkowskiCohnModuli_zero_sigmaEndpoint {p : ℝ} (hp : 1 < p) :
    minkowskiCohnModuli p 0 (sigmaEndpoint p) = (1 / 2) * (2 ^ p - 1) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [minkowskiCohnModuli_zero_left hp0, rpow_neg_inv_one_add_sigmaEndpoint hp, sigmaEndpoint_def,
    mul_comm]

/-- For every $p > 1$, there exists a unique $\tau_p \in (0, 1)$ satisfying
$2(1 - \tau_p)^p = 1 + \tau_p^p$. -/
theorem existsUnique_tauEndpoint {p : ℝ} (hp : 1 < p) :
    ∃! τ : ℝ, τ ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * (1 - τ) ^ p = 1 + τ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let g : ℝ → ℝ := fun τ ↦ 2 * (1 - τ) ^ p - (1 + τ ^ p)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have h1 : Continuous (fun τ : ℝ ↦ 2 * (1 - τ) ^ p) :=
      continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr hp0.le)
    have h2 : Continuous (fun τ : ℝ ↦ 1 + τ ^ p) :=
      continuous_const.add (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le)
    exact (h1.sub h2).continuousOn
  have hg0 : g 0 = 1 := by simp [g, Real.zero_rpow hp0.ne']; norm_num
  have hg1 : g 1 = -2 := by simp [g, Real.zero_rpow hp0.ne']; norm_num
  have hg_anti : StrictAntiOn g (Set.Icc 0 1) := by
    intro x hx y hy hxy
    have hpow1 : (1 - y) ^ p < (1 - x) ^ p :=
      Real.rpow_lt_rpow (sub_nonneg.mpr hy.2) (by linarith) hp0
    have hpow2 : x ^ p < y ^ p := Real.rpow_lt_rpow hx.1 hxy hp0
    dsimp only [g]
    linarith
  obtain ⟨τ, hτ_icc, hgτ⟩ := intermediate_value_Icc' zero_le_one hg_cont
    ⟨(by linarith [hg1] : g 1 ≤ 0), (by linarith [hg0] : 0 ≤ g 0)⟩
  have hτ_ne0 : τ ≠ 0 := by rintro rfl; linarith [hg0, hgτ]
  have hτ_ne1 : τ ≠ 1 := by rintro rfl; linarith [hg1, hgτ]
  have hτ_ioo : τ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hτ_icc.1 hτ_ne0.symm, lt_of_le_of_ne hτ_icc.2 hτ_ne1⟩
  refine ⟨τ, ⟨hτ_ioo, sub_eq_zero.mp hgτ⟩, ?_⟩
  rintro τ' ⟨hτ'_ioo, heq'⟩
  have hgτ' : g τ' = 0 := sub_eq_zero.mpr heq'
  exact hg_anti.injOn (Set.Ioo_subset_Icc_self hτ'_ioo) hτ_icc (hgτ'.trans hgτ.symm)

/-- The upper $\tau$-endpoint $\tau_p \in (0, 1)$ solving $2(1 - \tau_p)^p = 1 + \tau_p^p$
for $p > 1$ (and $0$ otherwise). -/
def tauEndpoint (p : ℝ) : ℝ :=
  if hp : 1 < p then Classical.choose (existsUnique_tauEndpoint hp) else 0

/-- For every $p > 1$, $0 < \tau_p$. -/
lemma tauEndpoint_pos {p : ℝ} (hp : 1 < p) : 0 < tauEndpoint p := by
  simp only [tauEndpoint, hp, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_tauEndpoint hp)).1.1.1

/-- For every $p > 1$, $\tau_p < 1$. -/
lemma tauEndpoint_lt_one {p : ℝ} (hp : 1 < p) : tauEndpoint p < 1 := by
  simp only [tauEndpoint, hp, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_tauEndpoint hp)).1.1.2

/-- Defining equation $2(1 - \tau_p)^p = 1 + \tau_p^p$ for $p > 1$. -/
lemma tauEndpoint_spec {p : ℝ} (hp : 1 < p) :
    2 * (1 - tauEndpoint p) ^ p = 1 + (tauEndpoint p) ^ p := by
  simp only [tauEndpoint, hp, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_tauEndpoint hp)).1.2

/-- Uniqueness of $\tau_p$ on $[0, 1)$ for $p > 1$. -/
lemma tauEndpoint_eq_of_mem_Ico {p τ : ℝ} (hp : 1 < p) (hτ : τ ∈ Set.Ico (0 : ℝ) 1)
    (heq : 2 * (1 - τ) ^ p = 1 + τ ^ p) : τ = tauEndpoint p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hne0 : τ ≠ 0 := by
    rintro rfl
    simp [Real.zero_rpow hp0.ne'] at heq
  have hioo : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hτ.1 hne0.symm, hτ.2⟩
  have huniq := (Classical.choose_spec (existsUnique_tauEndpoint hp)).2 τ ⟨hioo, heq⟩
  simpa [tauEndpoint, hp] using huniq

/-- Identity $2^{-1/p} = (1 - \tau_p)(1 + \tau_p^p)^{-1/p}$ for $p > 1$. -/
lemma two_rpow_neg_inv_eq_tauEndpoint {p : ℝ} (hp : 1 < p) :
    (2 : ℝ) ^ (-(1 / p)) = (1 - tauEndpoint p) * (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hτ1 : tauEndpoint p < 1 := tauEndpoint_lt_one hp
  have hpow := congrArg (fun x : ℝ ↦ x ^ (-(1 / p))) (tauEndpoint_spec hp)
  rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg (sub_nonneg.mpr hτ1.le) p),
    ← Real.rpow_mul (sub_nonneg.mpr hτ1.le),
    show p * -(1 / p) = -1 by field_simp [hp0.ne'], Real.rpow_neg_one] at hpow
  have hpos1 : 0 < 1 - tauEndpoint p := sub_pos.mpr hτ1
  have hinv_ne : (1 - tauEndpoint p)⁻¹ ≠ 0 := inv_ne_zero hpos1.ne'
  calc (2 : ℝ) ^ (-(1 / p))
      = (2 : ℝ) ^ (-(1 / p)) * (1 - tauEndpoint p)⁻¹ * (1 - tauEndpoint p) := by
          rw [mul_assoc, inv_mul_cancel₀ hpos1.ne', mul_one]
    _ = (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) * (1 - tauEndpoint p) := by rw [hpow]
    _ = (1 - tauEndpoint p) * (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) := mul_comm _ _

/-- Value of the Minkowski-Cohn moduli function at the corner $(\tau_p, 1)$ for $p > 1$:
$$\Delta_p(\tau_p, 1) = (1 - \tau_p^2)(1 + \tau_p^p)^{-2/p}.$$ -/
theorem minkowskiCohnModuli_tauEndpoint_one {p : ℝ} (hp : 1 < p) :
    minkowskiCohnModuli p (tauEndpoint p) 1 =
      (1 - (tauEndpoint p) ^ 2) * (1 + (tauEndpoint p) ^ p) ^ (-(2 / p)) := by
  have hτ0 : 0 < tauEndpoint p := tauEndpoint_pos hp
  have hbase : 0 < 1 + (tauEndpoint p) ^ p := by linarith [Real.rpow_nonneg hτ0.le p]
  have hrpow_add : (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) *
      (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) =
      (1 + (tauEndpoint p) ^ p) ^ (-(2 / p)) := by
    rw [← Real.rpow_add hbase]
    congr 1; ring
  dsimp only [minkowskiCohnModuli]
  rw [Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num, two_rpow_neg_inv_eq_tauEndpoint hp]
  calc (tauEndpoint p + 1) * (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) *
        ((1 - tauEndpoint p) * (1 + (tauEndpoint p) ^ p) ^ (-(1 / p)))
      = ((tauEndpoint p + 1) * (1 - tauEndpoint p)) *
          ((1 + (tauEndpoint p) ^ p) ^ (-(1 / p)) *
            (1 + (tauEndpoint p) ^ p) ^ (-(1 / p))) := by ring
    _ = (1 - (tauEndpoint p) ^ 2) * (1 + (tauEndpoint p) ^ p) ^ (-(2 / p)) := by
        rw [hrpow_add]; ring

/-- The Minkowski-Cohn domain $\mathcal{M}_p = R_p = [0, \tau_p] \times [1, \sigma_p]$ in the
$(\tau, \sigma)$-plane. -/
def minkowskiCohnDomain (p : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRectangle ![0, 1] ![tauEndpoint p, sigmaEndpoint p]

/-- Definitional unfolding of `minkowskiCohnDomain`. -/
lemma minkowskiCohnDomain_def (p : ℝ) :
    minkowskiCohnDomain p = closedRectangle ![0, 1] ![tauEndpoint p, sigmaEndpoint p] := rfl

/-- Coordinate characterization of `minkowskiCohnDomain p`:
$0 \le \tau \le \tau_p$ and $1 \le \sigma \le \sigma_p$. -/
@[simp, grind =]
lemma mem_minkowskiCohnDomain_iff {p : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ minkowskiCohnDomain p ↔
      0 ≤ z 0 ∧ z 0 ≤ tauEndpoint p ∧ 1 ≤ z 1 ∧ z 1 ≤ sigmaEndpoint p := by
  rw [minkowskiCohnDomain_def, mem_closedRectangle_iff, Fin.forall_fin_two]
  simp [and_assoc]

/-- For every $p \in \mathbb{R}$, `minkowskiCohnDomain p` is compact. -/
lemma isCompact_minkowskiCohnDomain (p : ℝ) : IsCompact (minkowskiCohnDomain p) :=
  isCompact_closedRectangle _ _

/-- For every $p \in \mathbb{R}$, `minkowskiCohnDomain p` is convex. -/
lemma convex_minkowskiCohnDomain (p : ℝ) : Convex ℝ (minkowskiCohnDomain p) :=
  convex_closedRectangle _ _

/-- For every $p > 1$, the Minkowski-Cohn rectangle bounds satisfy $0 < \tau_p$ and
$1 < \sigma_p$. -/
lemma minkowskiCohnDomain_nondegenerate {p : ℝ} (hp : 1 < p) :
    ∀ i : Fin 2, (![0, 1] : Fin 2 → ℝ) i < (![tauEndpoint p, sigmaEndpoint p] : Fin 2 → ℝ) i := by
  rw [Fin.forall_fin_two]
  exact ⟨tauEndpoint_pos hp, one_lt_sigmaEndpoint hp⟩

/-- For every $p > 1$ and smoothness order $m : \mathbb{N}\infty\omega$, the Minkowski-Cohn
rectangle $\mathcal{M}_p = R_p$ is a $C^m$ $2$-manifold with corners
(`IsManifold (𝓡c 2) m ↥(minkowskiCohnDomain p)`). -/
theorem isManifold_minkowskiCohnDomain {p : ℝ} (hp : 1 < p) (m : ℕ∞ω) :
    let _ : ChartedSpace (EuclideanQuadrant 2) ↥(minkowskiCohnDomain p) :=
      closedRectangleChartedSpace (minkowskiCohnDomain_nondegenerate hp)
    IsManifold (𝓡c 2) m ↥(minkowskiCohnDomain p) :=
  isManifold_closedRectangle m (minkowskiCohnDomain_nondegenerate hp)

end DomainEndpoints

end Papers.arxiv_2604_23871
