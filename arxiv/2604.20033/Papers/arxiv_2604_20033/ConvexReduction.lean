module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadym Kliuchnikov, Jendrik Brachter, Marcus
   P. da Silva, "Direct U(2) approximation via repeat-until-success circuits", arXiv:2604.20033,
   https://arxiv.org/abs/2604.20033. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_20033/README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2604_20033.Defs
public import Papers.arxiv_2604_20033.PauliAndRUS
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point Enumeration and Convex Reduction (Problem 3.1)

Formalizes Section 3.1.1 (Problem 3.1: Point enumeration and convex reduction) of Kliuchnikov,
Brachter, and da Silva, *Direct U(2) approximation via repeat-until-success circuits*
(`arXiv:2604.20033`, `main.tex` lines 516–551).

## Main definitions

* `IsPointEnumSolution`: Problem 3.1 (`main.tex` lines 521–525).
* `literalSqCone` and `literalPointEnumRegion`: the literal quadratic cone (`eq:epsilon-constraint`,
  line 538) and literal symmetric region (`eq:epsilon-constraint`, `eq:probability-constraint`, and
  norm upper bound, lines 538–548).
* `hyperbolicCone` and `pointEnumRegion`: the single-branch convex hyperbolic cone and convex
  point-enumeration region obtained by enforcing `0 ≤ ⟨u, u₀⟩` (equivalently removing the absolute
  value in `eq:probability-constraint`).

## Main results

* `matFrobNorm_rescaled_sub_le_iff`: equivalence between `‖U₀ / ‖u₀‖ - U‖₂ ≤ ε` and
  `⟨u₀ / ‖u₀‖, u⟩ ≥ 1 - (ε / 2)²` (`main.tex` lines 531–534).
* Formalization-note counterexamples (`not_equiv_literalSqCone`, `not_convex_literalSqCone`,
  `not_convex_literalPointEnumRegion`, `neg_mem_literalPointEnumRegion_fails_frobNorm`):
  the literal squared inequality `⟨u, u₀⟩² ≥ c² ⟨u₀, u₀⟩` and literal symmetric region with
  `|⟨u₀, u⟩|` admit the antipodal branch `-u₀`, making both non-convex and failing the Frobenius
  bound of Problem 3.1 on the negative branch.
* Sharp repair: `convex_hyperbolicCone`, `convex_pointEnumRegion`,
  `isPointEnumSolution_of_mem_pointEnumRegion`, `literalPointEnumRegion_eq_union_neg`, and
  existence of integer solutions (`exists_mem_pointEnumRegion`, `exists_pointEnumSolution`).
-/

public section

namespace Papers.arxiv_2604_20033

open Matrix
open scoped InnerProductSpace

/-! ### Problem 3.1 and Frobenius-norm equivalence -/

/-- Problem 3.1 (Point enumeration, `main.tex` lines 521–525): given `N`, `p ∈ (0, 1)`, a special
unitary `U ∈ SU(2)`, and `0 < ε < 2`, an integer vector `u₀ ∈ ℤ⁴` is a solution if
`(1 - p) 2^N ≤ ⟨u₀, u₀⟩ ≤ 2^N` and `‖U₀ / ‖u₀‖ - U‖₂ ≤ ε`. -/
def IsPointEnumSolution (N : ℕ) (p : ℝ) (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (ε : ℝ)
    (u₀ : Fin 4 → ℤ) : Prop :=
  (1 - p) * (2 : ℝ) ^ N ≤ ⟪intVecToEuc u₀, intVecToEuc u₀⟫_ℝ ∧
    ⟪intVecToEuc u₀, intVecToEuc u₀⟫_ℝ ≤ (2 : ℝ) ^ N ∧
    matFrobNorm (((‖intVecToEuc u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix (intVecToEuc u₀) - U.1) ≤ ε

/-- Characterization of `IsPointEnumSolution`. -/
theorem isPointEnumSolution_iff (N : ℕ) (p : ℝ) (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (ε : ℝ) (u₀ : Fin 4 → ℤ) :
    IsPointEnumSolution N p U ε u₀ ↔
      (1 - p) * (2 : ℝ) ^ N ≤ ⟪intVecToEuc u₀, intVecToEuc u₀⟫_ℝ ∧
        ⟪intVecToEuc u₀, intVecToEuc u₀⟫_ℝ ≤ (2 : ℝ) ^ N ∧
        matFrobNorm
          (((‖intVecToEuc u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix (intVecToEuc u₀) - U.1) ≤ ε := by
  rfl

/-- Exact squared Frobenius distance between `pauliVecToMatrix (‖u₀‖⁻¹ • u₀)` and
`pauliVecToMatrix u` for unit vector `u` and nonzero `u₀`. -/
theorem matFrobNorm_rescaled_sub_sq {u u₀ : EuclideanSpace ℝ (Fin 4)}
    (hu : ‖u‖ = 1) (hu₀ : u₀ ≠ 0) :
    matFrobNorm (((‖u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix u₀ - pauliVecToMatrix u) ^ 2 =
      4 * (1 - ⟪‖u₀‖⁻¹ • u₀, u⟫_ℝ) := by
  have hsmul : ((‖u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix u₀ - pauliVecToMatrix u =
      pauliVecToMatrix (‖u₀‖⁻¹ • u₀ - u) := by
    rw [map_sub, map_smul]
    ext i j
    simp [Complex.real_smul]
  rw [hsmul, matFrobNorm_pauliVecToMatrix, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hunit : ‖‖u₀‖⁻¹ • u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg u₀)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)
  rw [norm_sub_sq_real, hunit, hu]
  ring

/-- Equivalence `‖U₀ / ‖u₀‖ - U‖₂ ≤ ε ↔ ⟨u₀ / ‖u₀‖, u⟩ ≥ 1 - (ε / 2)²` for `‖u‖ = 1`, `u₀ ≠ 0`,
and `0 < ε` (`main.tex` lines 531–534). -/
theorem matFrobNorm_rescaled_sub_le_iff {u u₀ : EuclideanSpace ℝ (Fin 4)} {ε : ℝ}
    (hu : ‖u‖ = 1) (hu₀ : u₀ ≠ 0) (hε : 0 < ε) :
    matFrobNorm (((‖u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix u₀ - pauliVecToMatrix u) ≤ ε ↔
      1 - (ε / 2) ^ 2 ≤ ⟪‖u₀‖⁻¹ • u₀, u⟫_ℝ := by
  have hnn : 0 ≤ matFrobNorm (((‖u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix u₀ - pauliVecToMatrix u) :=
    matFrobNorm_nonneg _
  have hsq_iff :
      matFrobNorm (((‖u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix u₀ - pauliVecToMatrix u) ≤ ε ↔
      matFrobNorm (((‖u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix u₀ - pauliVecToMatrix u) ^ 2 ≤ ε ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsq_iff, matFrobNorm_rescaled_sub_sq hu hu₀]
  constructor <;> intro h <;> linarith

/-! ### Literal quadratic cone & symmetric region vs. single-branch convex repair -/

/-- The literal quadratic cone `⟨u, u₀⟩² ≥ c² ⟨u₀, u₀⟩` from `main.tex` eq. `eq:epsilon-constraint`
(line 538). This is a double cone symmetric under `u₀ ↦ -u₀`. -/
def literalSqCone (u : EuclideanSpace ℝ (Fin 4)) (c : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {u₀ | c ^ 2 * ⟪u₀, u₀⟫_ℝ ≤ ⟪u, u₀⟫_ℝ ^ 2}

/-- The literal symmetric region defined by `eq:epsilon-constraint` (line 538),
`eq:probability-constraint` `|⟨u₀, u⟩| ≥ √((1 - p) 2^N)` (line 545), and `⟨u₀, u₀⟩ ≤ 2^N`
(line 547). -/
def literalPointEnumRegion (u : EuclideanSpace ℝ (Fin 4)) (ε p : ℝ) (N : ℕ) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {u₀ | u₀ ∈ literalSqCone u (1 - (ε / 2) ^ 2) ∧
    Real.sqrt ((1 - p) * (2 : ℝ) ^ N) ≤ |⟪u₀, u⟫_ℝ| ∧
    ⟪u₀, u₀⟫_ℝ ≤ (2 : ℝ) ^ N}

/-- The single-branch hyperbolic (second-order) cone `{u₀ | c · ‖u₀‖ ≤ ⟨u, u₀⟩}` (requiring
`0 ≤ ⟨u, u₀⟩` when `0 ≤ c`). -/
def hyperbolicCone (u : EuclideanSpace ℝ (Fin 4)) (c : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {u₀ | c * ‖u₀‖ ≤ ⟪u, u₀⟫_ℝ}

/-- Membership characterization for `hyperbolicCone`. -/
theorem mem_hyperbolicCone_iff (u : EuclideanSpace ℝ (Fin 4)) (c : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 4)) :
    u₀ ∈ hyperbolicCone u c ↔ c * ‖u₀‖ ≤ ⟪u, u₀⟫_ℝ := by
  rfl

/-- The repaired single-branch convex point-enumeration region `R⁺_{u, ε, p, N}` obtained by
retaining the positive half-space `⟨u₀, u⟩ ≥ √((1 - p) 2^N)` (`main.tex` lines 536–548). -/
def pointEnumRegion (u : EuclideanSpace ℝ (Fin 4)) (ε p : ℝ) (N : ℕ) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {u₀ | u₀ ∈ hyperbolicCone u (1 - (ε / 2) ^ 2) ∧
    Real.sqrt ((1 - p) * (2 : ℝ) ^ N) ≤ ⟪u₀, u⟫_ℝ ∧
    ⟪u₀, u₀⟫_ℝ ≤ (2 : ℝ) ^ N}

/-! ### Formalization-note counterexamples for `main.tex` lines 536–548 -/

/-- Counterexample to the literal equivalence claim in `main.tex` lines 535–539: for every unit
vector `u ∈ ℝ⁴` and `0 < ε < 2`, the antipodal vector `-u` satisfies `eq:epsilon-constraint`
(`⟨u, -u⟩² ≥ c² ⟨-u, -u⟩`) yet violates `⟨(-u) / ‖-u‖, u⟩ ≥ 1 - (ε / 2)²` and has Frobenius
distance `2√2 > ε` from `U`. -/
theorem not_equiv_literalSqCone {u : EuclideanSpace ℝ (Fin 4)} {ε : ℝ}
    (hu : ‖u‖ = 1) (hε0 : 0 < ε) (hε2 : ε < 2) :
    -u ∈ literalSqCone u (1 - (ε / 2) ^ 2) ∧
      ¬ (1 - (ε / 2) ^ 2 ≤ ⟪‖-u‖⁻¹ • (-u), u⟫_ℝ) ∧
      ε < matFrobNorm (((‖-u‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix (-u) - pauliVecToMatrix u) := by
  have hc0 : 0 < 1 - (ε / 2) ^ 2 := by nlinarith
  have hc1 : 1 - (ε / 2) ^ 2 < 1 := by nlinarith
  have hnorm_neg : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hinner_self : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; ring
  have hmem : -u ∈ literalSqCone u (1 - (ε / 2) ^ 2) := by
    change (1 - (ε / 2) ^ 2) ^ 2 * ⟪-u, -u⟫_ℝ ≤ ⟪u, -u⟫_ℝ ^ 2
    rw [inner_neg_left, inner_neg_right, neg_neg, hinner_self]
    nlinarith
  have hfail_ip : ¬ (1 - (ε / 2) ^ 2 ≤ ⟪‖-u‖⁻¹ • (-u), u⟫_ℝ) := by
    rw [hnorm_neg, inv_one, one_smul, inner_neg_left, hinner_self]
    linarith
  have hu_ne : -u ≠ 0 := by
    intro h
    have : ‖-u‖ = 0 := by rw [h, norm_zero]
    linarith
  have hfail_norm :
      ε < matFrobNorm (((‖-u‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix (-u) - pauliVecToMatrix u) := by
    by_contra hle
    push Not at hle
    exact hfail_ip ((matFrobNorm_rescaled_sub_le_iff hu hu_ne hε0).mp hle)
  exact ⟨hmem, hfail_ip, hfail_norm⟩

/-- Every unit vector `u ∈ ℝ⁴` admits an orthogonal unit vector `v ∈ ℝ⁴`. -/
private theorem exists_orth_unit_fin4 (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) :
    ∃ v : EuclideanSpace ℝ (Fin 4), ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 := by
  let w : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![-u.ofLp 1, u.ofLp 0, -u.ofLp 3, u.ofLp 2]
  have hwu : ⟪u, w⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp only [w, Pi.star_apply, star_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hwnorm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      have hu2 : ‖u‖ ^ 2 = 1 := by rw [hu]; ring
      rw [← real_inner_self_eq_norm_sq] at hu2 ⊢
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four] at hu2 ⊢
      simp only [w, Pi.star_apply, star_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] at hu2 ⊢
      linarith
    nlinarith [norm_nonneg w]
  exact ⟨w, hwnorm, hwu⟩

/-- Counterexample to convexity of the literal quadratic cone (`main.tex` lines 535–540):
for every unit vector `u ∈ ℝ⁴` and `0 < ε < 2`, `literalSqCone u (1 - (ε / 2)²)` is not convex. -/
theorem not_convex_literalSqCone {u : EuclideanSpace ℝ (Fin 4)} {ε : ℝ}
    (hu : ‖u‖ = 1) (hε0 : 0 < ε) (hε2 : ε < 2) :
    ¬ Convex ℝ (literalSqCone u (1 - (ε / 2) ^ 2)) := by
  set c := 1 - (ε / 2) ^ 2
  have hc0 : 0 < c := by dsimp [c]; nlinarith
  have hc1 : c < 1 := by dsimp [c]; nlinarith
  obtain ⟨v, hv, huv⟩ := exists_orth_unit_fin4 u hu
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; ring
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; ring
  set δ := Real.sqrt (1 - c ^ 2) / c
  have hδpos : 0 < δ := by
    apply div_pos (Real.sqrt_pos.mpr (by nlinarith)) hc0
  have hδsq : c ^ 2 * (1 + δ ^ 2) = 1 := by
    have h1 : δ ^ 2 = (1 - c ^ 2) / c ^ 2 := by
      dsimp [δ]
      rw [div_pow, Real.sq_sqrt (by nlinarith)]
    rw [h1]
    field_simp [ne_of_gt hc0]
    ring
  let x : EuclideanSpace ℝ (Fin 4) := u + δ • v
  let y : EuclideanSpace ℝ (Fin 4) := -u + δ • v
  have hx : x ∈ literalSqCone u c := by
    change c ^ 2 * ⟪x, x⟫_ℝ ≤ ⟪u, x⟫_ℝ ^ 2
    have hux : ⟪u, x⟫_ℝ = 1 := by
      dsimp only [x]
      rw [inner_add_right, inner_smul_right, huu, huv, mul_zero, add_zero]
    have hxx : ⟪x, x⟫_ℝ = 1 + δ ^ 2 := by
      dsimp only [x]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, huu, huv, hvu, hvv]
      simp only [conj_trivial]
      ring
    rw [hux, hxx, hδsq]
    norm_num
  have hy : y ∈ literalSqCone u c := by
    change c ^ 2 * ⟪y, y⟫_ℝ ≤ ⟪u, y⟫_ℝ ^ 2
    have huy : ⟪u, y⟫_ℝ = -1 := by
      dsimp only [y]
      rw [inner_add_right, inner_neg_right, inner_smul_right, huu, huv, mul_zero, add_zero]
    have hyy : ⟪y, y⟫_ℝ = 1 + δ ^ 2 := by
      dsimp only [y]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_neg_left, inner_neg_right,
        inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_left, huu, huv, hvu, hvv]
      simp only [conj_trivial]
      ring
    rw [huy, hyy, hδsq]
    norm_num
  intro hconv
  have hmid := hconv hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = δ • v := by
    ext i
    simp only [x, y, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [hm] at hmid
  change c ^ 2 * ⟪δ • v, δ • v⟫_ℝ ≤ ⟪u, δ • v⟫_ℝ ^ 2 at hmid
  rw [inner_smul_left, inner_smul_right, inner_smul_right, hvv, huv] at hmid
  simp only [conj_trivial, mul_one, mul_zero, sq] at hmid
  have hpos : 0 < c * c * (δ * (δ * 1)) := by positivity
  linarith

/-- Counterexample to convexity of the literal region `R_{u, ε, p, N}` (`main.tex` lines 547–548):
for every `u` with `‖u‖ = 1`, `0 < ε < 2`, `0 < p < 1`, and `N : ℕ`, both `√(2^N) • u` and
`-√(2^N) • u` lie in `literalPointEnumRegion u ε p N`, yet their midpoint `0` does not. -/
theorem not_convex_literalPointEnumRegion {u : EuclideanSpace ℝ (Fin 4)} {ε p : ℝ} {N : ℕ}
    (hu : ‖u‖ = 1) (hε0 : 0 < ε) (hε2 : ε < 2) (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ Convex ℝ (literalPointEnumRegion u ε p N) := by
  set r := Real.sqrt ((2 : ℝ) ^ N)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = (2 : ℝ) ^ N := Real.sq_sqrt (by positivity)
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; ring
  have hc0 : 0 < 1 - (ε / 2) ^ 2 := by nlinarith
  have hc1 : 1 - (ε / 2) ^ 2 < 1 := by nlinarith
  have hsqrt_le : Real.sqrt ((1 - p) * (2 : ℝ) ^ N) ≤ r := by
    apply Real.sqrt_le_sqrt
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
  have hx : r • u ∈ literalPointEnumRegion u ε p N := by
    refine ⟨?_, ?_, ?_⟩
    · change (1 - (ε / 2) ^ 2) ^ 2 * ⟪r • u, r • u⟫_ℝ ≤ ⟪u, r • u⟫_ℝ ^ 2
      rw [inner_smul_left, inner_smul_right, huu]
      simp only [conj_trivial, mul_one]
      have hcle : (1 - (ε / 2) ^ 2) ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hcle (sq_nonneg r)]
    · rw [inner_smul_left, huu, conj_trivial, mul_one, abs_of_pos hr_pos]
      exact hsqrt_le
    · rw [inner_smul_left, inner_smul_right, huu, conj_trivial, mul_one, ← sq, hr_sq]
  have hy : (-r) • u ∈ literalPointEnumRegion u ε p N := by
    refine ⟨?_, ?_, ?_⟩
    · change (1 - (ε / 2) ^ 2) ^ 2 * ⟪(-r) • u, (-r) • u⟫_ℝ ≤ ⟪u, (-r) • u⟫_ℝ ^ 2
      rw [inner_smul_left, inner_smul_right, huu]
      simp only [conj_trivial, mul_one]
      have hcle : (1 - (ε / 2) ^ 2) ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hcle (sq_nonneg r)]
    · rw [inner_smul_left, huu, conj_trivial, mul_one, abs_neg, abs_of_pos hr_pos]
      exact hsqrt_le
    · rw [inner_smul_left, inner_smul_right, huu, conj_trivial, mul_one]
      nlinarith [hr_sq]
  intro hconv
  have hmid := hconv hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hm : (1 / 2 : ℝ) • (r • u) + (1 / 2 : ℝ) • ((-r) • u) = 0 := by
    rw [smul_smul, smul_smul, ← add_smul]
    norm_num
  rw [hm] at hmid
  have hprob := hmid.2.1
  rw [inner_zero_left, abs_zero] at hprob
  have hpos : 0 < Real.sqrt ((1 - p) * (2 : ℝ) ^ N) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by positivity))
  linarith

/-- A point in the negative branch of `literalPointEnumRegion` (namely `-√(2^N) • u`) fails the
Frobenius accuracy constraint of Problem 3.1. -/
theorem neg_mem_literalPointEnumRegion_fails_frobNorm {u : EuclideanSpace ℝ (Fin 4)} {ε p : ℝ}
    {N : ℕ} (hu : ‖u‖ = 1) (hε0 : 0 < ε) (hε2 : ε < 2) (hp0 : 0 < p) :
    let u₀ : EuclideanSpace ℝ (Fin 4) := (-Real.sqrt ((2 : ℝ) ^ N)) • u
    u₀ ∈ literalPointEnumRegion u ε p N ∧
      ε < matFrobNorm (((‖u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix u₀ - pauliVecToMatrix u) := by
  intro u₀
  set r := Real.sqrt ((2 : ℝ) ^ N)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = (2 : ℝ) ^ N := Real.sq_sqrt (by positivity)
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; ring
  have hc0 : 0 < 1 - (ε / 2) ^ 2 := by nlinarith
  have hc1 : 1 - (ε / 2) ^ 2 < 1 := by nlinarith
  have hsqrt_le : Real.sqrt ((1 - p) * (2 : ℝ) ^ N) ≤ r := by
    apply Real.sqrt_le_sqrt
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change (1 - (ε / 2) ^ 2) ^ 2 * ⟪(-r) • u, (-r) • u⟫_ℝ ≤ ⟪u, (-r) • u⟫_ℝ ^ 2
    rw [inner_smul_left, inner_smul_right, huu]
    simp only [conj_trivial, mul_one]
    have hcle : (1 - (ε / 2) ^ 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hcle (sq_nonneg r)]
  · change Real.sqrt ((1 - p) * (2 : ℝ) ^ N) ≤ |⟪(-r) • u, u⟫_ℝ|
    rw [inner_smul_left, huu, conj_trivial, mul_one, abs_neg, abs_of_pos hr_pos]
    exact hsqrt_le
  · change ⟪(-r) • u, (-r) • u⟫_ℝ ≤ (2 : ℝ) ^ N
    rw [inner_smul_left, inner_smul_right, huu, conj_trivial, mul_one]
    nlinarith [hr_sq]
  · have hnorm_u₀ : ‖u₀‖ = r := by
      dsimp [u₀]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos, hu, mul_one]
    have hsmul : ((‖u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix u₀ =
        ((‖-u‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix (-u) := by
      have h1 : ‖u₀‖⁻¹ • u₀ = ‖-u‖⁻¹ • (-u) := by
        dsimp [u₀]
        rw [hnorm_u₀, norm_neg, hu, inv_one, one_smul, smul_smul]
        have : r⁻¹ * (-r) = -1 := by field_simp [ne_of_gt hr_pos]
        rw [this, neg_one_smul]
      have h2 : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin 4)),
          ((t : ℝ) : ℂ) • pauliVecToMatrix v = pauliVecToMatrix (t • v) := fun t v ↦ by
        rw [map_smul]; ext i j; simp [Complex.real_smul]
      rw [h2, h1, ← h2]
    rw [hsmul]
    exact (not_equiv_literalSqCone hu hε0 hε2).2.2

/-! ### Sharp repair: convexity of `hyperbolicCone` and `pointEnumRegion` -/

/-- For `0 ≤ c`, membership in the single-branch `hyperbolicCone u c` is equivalent to
`0 ≤ ⟨u, u₀⟩` together with `eq:epsilon-constraint` (`⟨u, u₀⟩² ≥ c² ⟨u₀, u₀⟩`). -/
theorem hyperbolicCone_eq_nonneg_inter_literalSqCone (u : EuclideanSpace ℝ (Fin 4)) {c : ℝ}
    (hc : 0 ≤ c) (u₀ : EuclideanSpace ℝ (Fin 4)) :
    u₀ ∈ hyperbolicCone u c ↔ 0 ≤ ⟪u, u₀⟫_ℝ ∧ u₀ ∈ literalSqCone u c := by
  change c * ‖u₀‖ ≤ ⟪u, u₀⟫_ℝ ↔ 0 ≤ ⟪u, u₀⟫_ℝ ∧ c ^ 2 * ⟪u₀, u₀⟫_ℝ ≤ ⟪u, u₀⟫_ℝ ^ 2
  rw [real_inner_self_eq_norm_sq]
  constructor
  · intro h
    have h0 : 0 ≤ ⟪u, u₀⟫_ℝ := le_trans (mul_nonneg hc (norm_nonneg u₀)) h
    refine ⟨h0, ?_⟩
    have hsq : (c * ‖u₀‖) ^ 2 ≤ ⟪u, u₀⟫_ℝ ^ 2 := by nlinarith [mul_nonneg hc (norm_nonneg u₀)]
    linarith [mul_pow c ‖u₀‖ 2]
  · rintro ⟨h0, hsq⟩
    have h1 : (c * ‖u₀‖) ^ 2 ≤ ⟪u, u₀⟫_ℝ ^ 2 := by linarith [mul_pow c ‖u₀‖ 2]
    nlinarith [mul_nonneg hc (norm_nonneg u₀)]

/-- The single-branch hyperbolic (second-order) cone `{u₀ | c · ‖u₀‖ ≤ ⟨u, u₀⟩}` is convex for
every `c ≥ 0` (`main.tex` line 535, Boyd & Vandenberghe Example 2.11). -/
theorem convex_hyperbolicCone (u : EuclideanSpace ℝ (Fin 4)) {c : ℝ} (hc : 0 ≤ c) :
    Convex ℝ (hyperbolicCone u c) := by
  intro x hx y hy a b ha hb _
  change c * ‖a • x + b • y‖ ≤ ⟪u, a • x + b • y⟫_ℝ
  change c * ‖x‖ ≤ ⟪u, x⟫_ℝ at hx
  change c * ‖y‖ ≤ ⟪u, y⟫_ℝ at hy
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  nlinarith

/-- The repaired single-branch point-enumeration region `pointEnumRegion u ε p N` is convex
(`main.tex` line 548, repaired with positive half-space sign). -/
theorem convex_pointEnumRegion (u : EuclideanSpace ℝ (Fin 4)) {ε : ℝ} (p : ℝ) (N : ℕ)
    (hε0 : 0 < ε) (hε2 : ε < 2) :
    Convex ℝ (pointEnumRegion u ε p N) := by
  have hc : 0 ≤ 1 - (ε / 2) ^ 2 := by nlinarith
  have h1 : Convex ℝ (hyperbolicCone u (1 - (ε / 2) ^ 2)) := convex_hyperbolicCone u hc
  have h2 : Convex ℝ {u₀ : EuclideanSpace ℝ (Fin 4) |
      Real.sqrt ((1 - p) * (2 : ℝ) ^ N) ≤ ⟪u₀, u⟫_ℝ} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have hax := mul_le_mul_of_nonneg_left hx ha
    have hby := mul_le_mul_of_nonneg_left hy hb
    have hsum : (a + b) * Real.sqrt ((1 - p) * (2 : ℝ) ^ N) =
        Real.sqrt ((1 - p) * (2 : ℝ) ^ N) := by
      rw [hab, one_mul]
    linarith
  have h3 : Convex ℝ {u₀ : EuclideanSpace ℝ (Fin 4) | ⟪u₀, u₀⟫_ℝ ≤ (2 : ℝ) ^ N} := by
    have heq : {u₀ : EuclideanSpace ℝ (Fin 4) | ⟪u₀, u₀⟫_ℝ ≤ (2 : ℝ) ^ N} =
        Metric.closedBall 0 (Real.sqrt ((2 : ℝ) ^ N)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
        real_inner_self_eq_norm_sq]
      constructor
      · intro h
        rw [← Real.sqrt_sq (norm_nonneg x)]
        exact Real.sqrt_le_sqrt h
      · intro h
        have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)
        nlinarith [norm_nonneg x, Real.sqrt_nonneg ((2 : ℝ) ^ N)]
    rw [heq]
    exact convex_closedBall 0 _
  have hset : pointEnumRegion u ε p N =
      hyperbolicCone u (1 - (ε / 2) ^ 2) ∩
        ({u₀ | Real.sqrt ((1 - p) * (2 : ℝ) ^ N) ≤ ⟪u₀, u⟫_ℝ} ∩
          {u₀ | ⟪u₀, u₀⟫_ℝ ≤ (2 : ℝ) ^ N}) := by
    ext x
    exact ⟨fun ⟨hx1, hx2, hx3⟩ ↦ ⟨hx1, hx2, hx3⟩, fun ⟨hx1, hx2, hx3⟩ ↦ ⟨hx1, hx2, hx3⟩⟩
  rw [hset]
  exact h1.inter (h2.inter h3)

/-- Cauchy–Schwarz strengthening (`main.tex` lines 542–545): for `‖u‖ = 1` and `p ≤ 1`,
`|⟨u₀, u⟩| ≥ √((1 - p) 2^N)` implies `⟨u₀, u₀⟩ ≥ (1 - p) 2^N`. -/
theorem norm_sq_ge_of_abs_inner_ge_sqrt {u u₀ : EuclideanSpace ℝ (Fin 4)} {p : ℝ} {N : ℕ}
    (hu : ‖u‖ = 1) (hp : p ≤ 1) (h : Real.sqrt ((1 - p) * (2 : ℝ) ^ N) ≤ |⟪u₀, u⟫_ℝ|) :
    (1 - p) * (2 : ℝ) ^ N ≤ ⟪u₀, u₀⟫_ℝ := by
  have hcs : |⟪u₀, u⟫_ℝ| ≤ ‖u₀‖ := by
    simpa [hu] using abs_real_inner_le_norm u₀ u
  have hnonneg : 0 ≤ (1 - p) * (2 : ℝ) ^ N := mul_nonneg (by linarith) (by positivity)
  have hsq : (1 - p) * (2 : ℝ) ^ N ≤ ‖u₀‖ ^ 2 := by
    have h1 : Real.sqrt ((1 - p) * (2 : ℝ) ^ N) ≤ ‖u₀‖ := le_trans h hcs
    have h2 : Real.sqrt ((1 - p) * (2 : ℝ) ^ N) ^ 2 ≤ ‖u₀‖ ^ 2 := by
      nlinarith [Real.sqrt_nonneg ((1 - p) * (2 : ℝ) ^ N)]
    rwa [Real.sq_sqrt hnonneg] at h2
  rwa [real_inner_self_eq_norm_sq]

/-- Soundness of the convex reduction: every integer point `u₀ ∈ ℤ⁴` lying in the convex region
`pointEnumRegion (pauliVecEquivSU2.symm U).1 ε p N` solves Problem 3.1 (`main.tex` lines
547–550). -/
theorem isPointEnumSolution_of_mem_pointEnumRegion
    {U : Matrix.specialUnitaryGroup (Fin 2) ℂ} {ε p : ℝ} {N : ℕ} {u₀ : Fin 4 → ℤ}
    (hε0 : 0 < ε) (hp1 : p < 1)
    (hmem : intVecToEuc u₀ ∈ pointEnumRegion (pauliVecEquivSU2.symm U).1 ε p N) :
    IsPointEnumSolution N p U ε u₀ := by
  set u := (pauliVecEquivSU2.symm U).1
  have hu : ‖u‖ = 1 := (pauliVecEquivSU2.symm U).2
  have hU : pauliVecToMatrix u = U.1 := pauliVecToMatrix_pauliVecEquivSU2_symm U
  rcases hmem with ⟨hcone, hprob, hball⟩
  have hpos : 0 < Real.sqrt ((1 - p) * (2 : ℝ) ^ N) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by positivity))
  have hprob_abs : Real.sqrt ((1 - p) * (2 : ℝ) ^ N) ≤ |⟪intVecToEuc u₀, u⟫_ℝ| :=
    le_trans hprob (le_abs_self _)
  have hlow : (1 - p) * (2 : ℝ) ^ N ≤ ⟪intVecToEuc u₀, intVecToEuc u₀⟫_ℝ :=
    norm_sq_ge_of_abs_inner_ge_sqrt hu (le_of_lt hp1) hprob_abs
  have hu₀_ne : intVecToEuc u₀ ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hlow
    have : 0 < (1 - p) * (2 : ℝ) ^ N := mul_pos (by linarith) (by positivity)
    linarith
  refine ⟨hlow, hball, ?_⟩
  rw [← hU, matFrobNorm_rescaled_sub_le_iff hu hu₀_ne hε0]
  have hnorm_pos : 0 < ‖intVecToEuc u₀‖ := norm_pos_iff.mpr hu₀_ne
  change (1 - (ε / 2) ^ 2) * ‖intVecToEuc u₀‖ ≤ ⟪u, intVecToEuc u₀⟫_ℝ at hcone
  rw [real_inner_comm] at hcone
  rw [inner_smul_left, conj_trivial]
  exact (le_inv_mul_iff₀ hnorm_pos).mpr (by linarith)

/-- Exact decomposition of the literal symmetric region into two disjoint congruent convex
branches: `literalPointEnumRegion u ε p N = pointEnumRegion u ε p N ∪ -pointEnumRegion u ε p N`.
In particular, negating any point in the negative branch yields a valid solution in the positive
convex branch (implementing the same quantum gate up to global phase `-1`). -/
theorem literalPointEnumRegion_eq_union_neg (u : EuclideanSpace ℝ (Fin 4)) {ε p : ℝ} (N : ℕ)
    (hε0 : 0 < ε) (hε2 : ε < 2) (hp1 : p < 1) :
    literalPointEnumRegion u ε p N =
      pointEnumRegion u ε p N ∪ (Neg.neg '' pointEnumRegion u ε p N) := by
  have hc : 0 ≤ 1 - (ε / 2) ^ 2 := by nlinarith
  have hpos : 0 < Real.sqrt ((1 - p) * (2 : ℝ) ^ N) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by positivity))
  ext x
  simp only [Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨hsq, habs, hball⟩
    rcases le_total 0 ⟪x, u⟫_ℝ with hnn | hnp
    · left
      rw [abs_of_nonneg hnn] at habs
      have hcone : x ∈ hyperbolicCone u (1 - (ε / 2) ^ 2) :=
        (hyperbolicCone_eq_nonneg_inter_literalSqCone u hc x).mpr
          ⟨by rwa [real_inner_comm], hsq⟩
      exact ⟨hcone, habs, hball⟩
    · right
      refine ⟨-x, ⟨?_, ?_, ?_⟩, neg_neg x⟩
      · rw [hyperbolicCone_eq_nonneg_inter_literalSqCone u hc (-x)]
        refine ⟨?_, ?_⟩
        · rw [inner_neg_right, real_inner_comm]; linarith
        · change (1 - (ε / 2) ^ 2) ^ 2 * ⟪-x, -x⟫_ℝ ≤ ⟪u, -x⟫_ℝ ^ 2
          change (1 - (ε / 2) ^ 2) ^ 2 * ⟪x, x⟫_ℝ ≤ ⟪u, x⟫_ℝ ^ 2 at hsq
          simpa [inner_neg_left, inner_neg_right] using hsq
      · rw [inner_neg_left]
        rwa [abs_of_nonpos hnp] at habs
      · simpa [inner_neg_left, inner_neg_right] using hball
  · rintro (⟨hcone, hprob, hball⟩ | ⟨y, ⟨hcone, hprob, hball⟩, rfl⟩)
    · refine ⟨((hyperbolicCone_eq_nonneg_inter_literalSqCone u hc x).mp hcone).2,
        le_trans hprob (le_abs_self _), hball⟩
    · have hsq : y ∈ literalSqCone u (1 - (ε / 2) ^ 2) :=
        ((hyperbolicCone_eq_nonneg_inter_literalSqCone u hc y).mp hcone).2
      change (1 - (ε / 2) ^ 2) ^ 2 * ⟪y, y⟫_ℝ ≤ ⟪u, y⟫_ℝ ^ 2 at hsq
      refine ⟨?_, ?_, ?_⟩
      · change (1 - (ε / 2) ^ 2) ^ 2 * ⟪-y, -y⟫_ℝ ≤ ⟪u, -y⟫_ℝ ^ 2
        simpa [inner_neg_left, inner_neg_right] using hsq
      · rw [inner_neg_left, abs_neg]
        exact le_trans hprob (le_abs_self _)
      · simpa [inner_neg_left, inner_neg_right] using hball

/-! ### Existence of integer points in `pointEnumRegion` for sufficiently large `N` -/

/-- Rounding a real 4-vector to the nearest integer 4-vector has Euclidean error at most `1`. -/
private theorem norm_round_sub_le_one (v : EuclideanSpace ℝ (Fin 4)) :
    ‖intVecToEuc (fun i ↦ round (v.ofLp i)) - v‖ ≤ 1 := by
  have hsq : ‖intVecToEuc (fun i ↦ round (v.ofLp i)) - v‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_four]
    have hcoord : ∀ i : Fin 4, ((round (v.ofLp i) : ℝ) - v.ofLp i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      intro i
      have h := abs_sub_round (v.ofLp i)
      rw [abs_sub_comm] at h
      have hle : |(round (v.ofLp i) : ℝ) - v.ofLp i| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        nlinarith [abs_nonneg ((round (v.ofLp i) : ℝ) - v.ofLp i)]
      rwa [sq_abs] at hle
    have h0 := hcoord 0
    have h1 := hcoord 1
    have h2 := hcoord 2
    have h3 := hcoord 3
    simp only [Pi.star_apply, star_trivial, WithLp.ofLp_sub, Pi.sub_apply, intVecToEuc_apply]
    nlinarith
  nlinarith [norm_nonneg (intVecToEuc (fun i ↦ round (v.ofLp i)) - v)]

/-- For every unit vector `u ∈ ℝ⁴`, accuracy `0 < ε < 2`, and failure bound `0 < p < 1`, there
exists `N₀ ≥ 2` such that for every `N ≥ N₀`, the convex region `pointEnumRegion u ε p N`
contains an integer vector `u₀ ∈ ℤ⁴` (proving Step 1 of Section 3.1 always terminates). -/
theorem exists_mem_pointEnumRegion {u : EuclideanSpace ℝ (Fin 4)} {ε p : ℝ}
    (hu : ‖u‖ = 1) (hε0 : 0 < ε) (hε2 : ε < 2) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ N₀ ≥ 2, ∀ N ≥ N₀, ∃ u₀ : Fin 4 → ℤ, intVecToEuc u₀ ∈ pointEnumRegion u ε p N := by
  set c := 1 - (ε / 2) ^ 2
  have hc0 : 0 < c := by dsimp [c]; nlinarith
  have hc1 : c < 1 := by dsimp [c]; nlinarith
  set s := Real.sqrt (1 - p)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_lt : s < 1 := by
    have hsq : s ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
    nlinarith
  set ρ := (1 + s) / 2
  have hρ_gt : s < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := lt_trans hs_pos hρ_gt
  set B : ℝ := max (max (1 / (1 - ρ)) (1 / (ρ - s))) ((1 + c) / ((1 - c) * ρ))
  obtain ⟨M, hM⟩ := exists_nat_gt (B ^ 2)
  refine ⟨max 2 M, le_max_left 2 M, fun N hN ↦ ?_⟩
  have hNM : M ≤ N := le_trans (le_max_right 2 M) hN
  set R := Real.sqrt ((2 : ℝ) ^ N)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = (2 : ℝ) ^ N := Real.sq_sqrt (by positivity)
  have h2N_gt : (M : ℝ) < (2 : ℝ) ^ N := by
    have h1 : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNM
    have h2 : (N : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast Nat.lt_two_pow_self (n := N)
    linarith
  have hBR : B ≤ R := by
    have hB_pos : 0 ≤ B := by
      have : 0 ≤ 1 / (1 - ρ) := div_nonneg zero_le_one (by linarith)
      exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
    have hsq : B ^ 2 ≤ R ^ 2 := by rw [hR_sq]; linarith
    nlinarith
  have hR1 : 1 / (1 - ρ) ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hBR
  have hR2 : 1 / (ρ - s) ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hBR
  have hR3 : (1 + c) / ((1 - c) * ρ) ≤ R := le_trans (le_max_right _ _) hBR
  let v : EuclideanSpace ℝ (Fin 4) := (ρ * R) • u
  let u₀ : Fin 4 → ℤ := fun i ↦ round (v.ofLp i)
  refine ⟨u₀, ?_⟩
  have herr : ‖intVecToEuc u₀ - v‖ ≤ 1 := norm_round_sub_le_one v
  have hv_norm : ‖v‖ = ρ * R := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hρ_pos hR_pos), hu, mul_one]
  have hu₀_norm_le : ‖intVecToEuc u₀‖ ≤ ρ * R + 1 := by
    have h := norm_add_le (intVecToEuc u₀ - v) v
    rw [sub_add_cancel, hv_norm] at h
    linarith
  have hinner_ge : ρ * R - 1 ≤ ⟪intVecToEuc u₀, u⟫_ℝ := by
    have hdecomp : ⟪intVecToEuc u₀, u⟫_ℝ = ⟪v, u⟫_ℝ + ⟪intVecToEuc u₀ - v, u⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    have hvu : ⟪v, u⟫_ℝ = ρ * R := by
      dsimp [v]
      rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hu]
      ring
    have hcs : |⟪intVecToEuc u₀ - v, u⟫_ℝ| ≤ 1 := by
      calc |⟪intVecToEuc u₀ - v, u⟫_ℝ| ≤ ‖intVecToEuc u₀ - v‖ * ‖u‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := by rw [hu]; nlinarith
        _ = 1 := one_mul 1
    have hlo : -1 ≤ ⟪intVecToEuc u₀ - v, u⟫_ℝ := neg_le_of_abs_le hcs
    linarith
  refine ⟨?_, ?_, ?_⟩
  · change c * ‖intVecToEuc u₀‖ ≤ ⟪u, intVecToEuc u₀⟫_ℝ
    rw [real_inner_comm]
    have h1 : 1 + c ≤ (1 - c) * ρ * R := by
      have hpos_den : 0 < (1 - c) * ρ := mul_pos (by linarith) hρ_pos
      have := (div_le_iff₀ hpos_den).mp hR3
      linarith
    nlinarith
  · have h1 : 1 ≤ R * (ρ - s) := (div_le_iff₀ (by linarith)).mp hR2
    have hsqrt_prod : Real.sqrt ((1 - p) * (2 : ℝ) ^ N) = s * R := by
      rw [Real.sqrt_mul (by linarith)]
    rw [hsqrt_prod]
    nlinarith
  · rw [real_inner_self_eq_norm_sq]
    have h1 : 1 ≤ R * (1 - ρ) := (div_le_iff₀ (by linarith)).mp hR1
    have hleR : ‖intVecToEuc u₀‖ ≤ R := by linarith
    have hsq : ‖intVecToEuc u₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (intVecToEuc u₀)]
    rwa [hR_sq] at hsq

/-- For every special unitary `U ∈ SU(2)`, `0 < ε < 2`, and `0 < p < 1`, Problem 3.1 has a
solution for some `N ≥ 2` and `u₀ ∈ ℤ⁴` (`main.tex` Section 3.1, Step 1). -/
theorem exists_pointEnumSolution (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) {ε p : ℝ}
    (hε0 : 0 < ε) (hε2 : ε < 2) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ N ≥ 2, ∃ u₀ : Fin 4 → ℤ, IsPointEnumSolution N p U ε u₀ := by
  obtain ⟨N₀, hN₀, hsol⟩ :=
    exists_mem_pointEnumRegion (pauliVecEquivSU2.symm U).2 hε0 hε2 hp0 hp1
  obtain ⟨u₀, hu₀⟩ := hsol N₀ le_rfl
  exact ⟨N₀, hN₀, u₀, isPointEnumSolution_of_mem_pointEnumRegion hε0 hp1 hu₀⟩

end Papers.arxiv_2604_20033
