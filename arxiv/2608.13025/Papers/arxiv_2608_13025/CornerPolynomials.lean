module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yair Lavi,
"A counterexample to the Foregger-Sinkhorn tie-point conjecture",
arXiv:2608.13025 (v1), https://arxiv.org/abs/2608.13025v1.
Original paper copyright (c) 2026 Yair Lavi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Bundle Polynomials, Multiaffine Corner Interpolation, and Feasible-Box Minimization

This module formalizes the polynomial reduction, multiaffine eight-corner interpolation,
seven-corner strict lower bounds, unique cubic root $\beta$, global feasible-box minimization,
and permanental cofactor difference bounds from Sections 3, 4, and 5 of Yair Lavi,
*A counterexample to the Foregger--Sinkhorn tie-point conjecture* (`arXiv:2608.13025v1`).

## Main declarations

* `Papers.arxiv_2608_13025.bundleG`, `Papers.arxiv_2608_13025.bundleF`: the bundle
  configuration polynomials $G_s(p) = 1 - s + p$ and $F_s(p) = s^2 - (s + 2)p$, together with
  `Papers.arxiv_2608_13025.one_sub_mul_one_sub_eq_bundleG`,
  `Papers.arxiv_2608_13025.sq_mul_one_sub_add_eq_bundleF`,
  `Papers.arxiv_2608_13025.mul_nonneg_and_le_sq_div_four`, and
  `Papers.arxiv_2608_13025.mul_eq_sq_div_four_iff`.
* `Papers.arxiv_2608_13025.permInvariant8`: the four-variable invariant polynomial
  $P_8(t, u, v, w)$ and its normalized bundle factorizations
  `Papers.arxiv_2608_13025.bundleF_mul_sq_div_four`,
  `Papers.arxiv_2608_13025.bundleG_mul_sq_div_four`,
  `Papers.arxiv_2608_13025.bundleF_one_sub_mul_sq_div_four`,
  `Papers.arxiv_2608_13025.bundleG_one_sub_mul_sq_div_four`, and
  `Papers.arxiv_2608_13025.permInvariant8_normalized`.
* `Papers.arxiv_2608_13025.cornerPoly8`, `Papers.arxiv_2608_13025.cornerFactor`,
  `Papers.arxiv_2608_13025.cornerWeight`,
  `Papers.arxiv_2608_13025.permInvariant8_eq_sum_cornerPoly8`: the eight corner polynomials
  $C_{ijk}(t)$ and the multiaffine convex-combination identity over $\{0, 1\}^3$.
* `Papers.arxiv_2608_13025.corner100X`, `Papers.arxiv_2608_13025.corner100Y`,
  `Papers.arxiv_2608_13025.one_div_fifty_lt_cornerPoly8`: sharp analytic bounds showing
  $C_{ijk}(t) > 1 / 50$ on $[0, 1]$ for all seven corners $(i, j, k) \ne (1, 1, 1)$.
* `Papers.arxiv_2608_13025.q8Poly`, `Papers.arxiv_2608_13025.cubicG`,
  `Papers.arxiv_2608_13025.betaRoot`: the symmetric corner polynomial $q_8(t) = C_{111}(t)$, the
  cubic $g(t) = 7t^3 - 13t^2 + 12t - 4$, its unique real root $\beta \in (59 / 100, 3 / 5)$
  (`Papers.arxiv_2608_13025.existsUnique_cubicG_eq_zero`,
  `Papers.arxiv_2608_13025.existsUnique_cubicG_eq_zero_mem_Ioo`), the quadratic reduction
  `Papers.arxiv_2608_13025.q8Poly_betaRoot_eq`, and the unique global minimum on the feasible box
  (`Papers.arxiv_2608_13025.q8Poly_betaRoot_le_permInvariant8`,
  `Papers.arxiv_2608_13025.permInvariant8_eq_q8Poly_betaRoot_iff`).
* `Papers.arxiv_2608_13025.cofactorDiffPoly`: the reduced cofactor difference polynomial
  $H(t) = (286 + 1599t - 3232t^2) / 9604$,
  `Papers.arxiv_2608_13025.minorFormula_sub_q8Poly_betaRoot`,
  `Papers.arxiv_2608_13025.cofactorDiffPoly_deriv_59_div_100`,
  `Papers.arxiv_2608_13025.cofactorDiffPoly_betaRoot_gt`, and
  `Papers.arxiv_2608_13025.cofactorDiffPoly_betaRoot_pos`.

## Source correspondence

* Section 3 (`c41-counterexample.tex`, equations (3.3)--(3.8)):
  `Papers.arxiv_2608_13025.bundleG`, `Papers.arxiv_2608_13025.bundleF`,
  `Papers.arxiv_2608_13025.permInvariant8`, `Papers.arxiv_2608_13025.cornerPoly8`,
  `Papers.arxiv_2608_13025.cornerWeight`,
  `Papers.arxiv_2608_13025.permInvariant8_eq_sum_cornerPoly8`.
* Section 4, Lemma 2 (`c41-counterexample.tex`, equations (4.1)--(4.4)):
  `Papers.arxiv_2608_13025.one_div_fifty_lt_cornerPoly8`.
* Section 4 (`c41-counterexample.tex`, equations (4.5)--(4.10)):
  `Papers.arxiv_2608_13025.q8Poly`, `Papers.arxiv_2608_13025.cubicG`,
  `Papers.arxiv_2608_13025.betaRoot`, `Papers.arxiv_2608_13025.q8Poly_betaRoot_eq`,
  `Papers.arxiv_2608_13025.q8Poly_betaRoot_le_permInvariant8`,
  `Papers.arxiv_2608_13025.permInvariant8_eq_q8Poly_betaRoot_iff`.
* Section 5 (`c41-counterexample.tex`, equations (5.2)--(5.3)):
  `Papers.arxiv_2608_13025.cofactorDiffPoly`,
  `Papers.arxiv_2608_13025.minorFormula_sub_q8Poly_betaRoot`,
  `Papers.arxiv_2608_13025.cofactorDiffPoly_betaRoot_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13025

/-! ### Section 3: Bundle polynomials, pair bounds, and 8-corner multiaffine interpolation -/

/-- Bundle polynomial $G_s(p) = 1 - s + p$ recording the weight of a two-path bundle when
neither endpoint hub is covered through the bundle. -/
def bundleG (s p : ℝ) : ℝ :=
  1 - s + p

theorem bundleG_def (s p : ℝ) : bundleG s p = 1 - s + p :=
  rfl

/-- Bundle polynomial $F_s(p) = s^2 - (s + 2)p$ recording the total weight of a two-path bundle
when both endpoint hubs are covered through the bundle. -/
def bundleF (s p : ℝ) : ℝ :=
  s ^ 2 - (s + 2) * p

theorem bundleF_def (s p : ℝ) : bundleF s p = s ^ 2 - (s + 2) * p :=
  rfl

/-- Product of complementary middle-edge weights $(1 - r)(1 - q)$ expressed via `bundleG` in
terms of the pair sum $r + q$ and product $rq$. -/
theorem one_sub_mul_one_sub_eq_bundleG (r q : ℝ) :
    (1 - r) * (1 - q) = bundleG (r + q) (r * q) := by
  rw [bundleG_def]
  ring

/-- Sum of two-hub bundle configurations $r^2(1 - q) + q^2(1 - r)$ expressed via `bundleF` in
terms of the pair sum $r + q$ and product $rq$. -/
theorem sq_mul_one_sub_add_eq_bundleF (r q : ℝ) :
    r ^ 2 * (1 - q) + q ^ 2 * (1 - r) = bundleF (r + q) (r * q) := by
  rw [bundleF_def]
  ring

/-- For nonnegative real numbers $r, q$ with sum $s$, the product $rq$ lies in $[0, s^2 / 4]$. -/
theorem mul_nonneg_and_le_sq_div_four {r q s : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hs : r + q = s) :
    0 ≤ r * q ∧ r * q ≤ s ^ 2 / 4 := by
  refine ⟨mul_nonneg hr hq, ?_⟩
  have hsq : 0 ≤ (r - q) ^ 2 := sq_nonneg (r - q)
  subst hs
  linarith

/-- For real numbers $r, q$ with sum $s$, the upper product bound $rq = s^2 / 4$ holds if and
only if $r = s / 2$ and $q = s / 2$. -/
theorem mul_eq_sq_div_four_iff {r q s : ℝ} (hs : r + q = s) :
    r * q = s ^ 2 / 4 ↔ r = s / 2 ∧ q = s / 2 := by
  constructor
  · intro hmul
    have hsq : (r - q) ^ 2 = 0 := by
      subst hs
      linarith
    have hrq : r - q = 0 := sq_eq_zero_iff.mp hsq
    constructor <;> linarith
  · rintro ⟨hr_eq, hq_eq⟩
    rw [hr_eq, hq_eq]
    ring

/-- The four-variable bundle-invariant permanent polynomial
$P_8(t, u, v, w) = F_t(u) F_t(v) G_{1-t}(w) + (1 - t) G_t(u) G_t(v) F_{1-t}(w)$. -/
def permInvariant8 (t u v w : ℝ) : ℝ :=
  bundleF t u * bundleF t v * bundleG (1 - t) w +
    (1 - t) * bundleG t u * bundleG t v * bundleF (1 - t) w

theorem permInvariant8_def (t u v w : ℝ) :
    permInvariant8 t u v w =
      bundleF t u * bundleF t v * bundleG (1 - t) w +
        (1 - t) * bundleG t u * bundleG t v * bundleF (1 - t) w :=
  rfl

/-- Normalized coordinate formula for $F_t(u)$ at $u = U t^2 / 4$. -/
theorem bundleF_mul_sq_div_four (t U : ℝ) :
    bundleF t (U * (t ^ 2 / 4)) = t ^ 2 * (1 - (t + 2) / 4 * U) := by
  rw [bundleF_def]
  ring

/-- Normalized coordinate formula for $G_t(u)$ at $u = U t^2 / 4$. -/
theorem bundleG_mul_sq_div_four (t U : ℝ) :
    bundleG t (U * (t ^ 2 / 4)) = 1 - t + t ^ 2 / 4 * U := by
  rw [bundleG_def]
  ring

/-- Normalized coordinate formula for $F_{1-t}(w)$ at $w = W (1 - t)^2 / 4$. -/
theorem bundleF_one_sub_mul_sq_div_four (t W : ℝ) :
    bundleF (1 - t) (W * ((1 - t) ^ 2 / 4)) = (1 - t) ^ 2 * (1 - (3 - t) / 4 * W) := by
  rw [bundleF_def]
  ring

/-- Normalized coordinate formula for $G_{1-t}(w)$ at $w = W (1 - t)^2 / 4$. -/
theorem bundleG_one_sub_mul_sq_div_four (t W : ℝ) :
    bundleG (1 - t) (W * ((1 - t) ^ 2 / 4)) = t + (1 - t) ^ 2 / 4 * W := by
  rw [bundleG_def]
  ring

/-- Complete six-factor normalized expansion of `permInvariant8` for $u = U t^2 / 4$,
$v = V t^2 / 4$, and $w = W (1 - t)^2 / 4$. -/
theorem permInvariant8_normalized (t U V W : ℝ) :
    permInvariant8 t (U * (t ^ 2 / 4)) (V * (t ^ 2 / 4)) (W * ((1 - t) ^ 2 / 4)) =
      t ^ 2 * (1 - (t + 2) / 4 * U) * (t ^ 2 * (1 - (t + 2) / 4 * V)) *
        (t + (1 - t) ^ 2 / 4 * W) +
      (1 - t) * (1 - t + t ^ 2 / 4 * U) * (1 - t + t ^ 2 / 4 * V) *
        ((1 - t) ^ 2 * (1 - (3 - t) / 4 * W)) := by
  rw [permInvariant8_def, bundleF_mul_sq_div_four, bundleF_mul_sq_div_four,
    bundleG_one_sub_mul_sq_div_four, bundleG_mul_sq_div_four, bundleG_mul_sq_div_four,
    bundleF_one_sub_mul_sq_div_four]

/-- Corner polynomial $C_{ijk}(t)$ obtained by evaluating `permInvariant8` at the normalized cube
vertex $(U, V, W) = (i, j, k) \in \{0, 1\}^3$. -/
noncomputable def cornerPoly8 (i j k : Fin 2) (t : ℝ) : ℝ :=
  permInvariant8 t ((i.1 : ℝ) * (t ^ 2 / 4)) ((j.1 : ℝ) * (t ^ 2 / 4))
    ((k.1 : ℝ) * ((1 - t) ^ 2 / 4))

theorem cornerPoly8_def (i j k : Fin 2) (t : ℝ) :
    cornerPoly8 i j k t =
      permInvariant8 t ((i.1 : ℝ) * (t ^ 2 / 4)) ((j.1 : ℝ) * (t ^ 2 / 4))
        ((k.1 : ℝ) * ((1 - t) ^ 2 / 4)) :=
  rfl

/-- One-dimensional affine interpolation factor equal to $1 - X$ at $i = 0$ and $X$ at $i = 1$. -/
def cornerFactor (X : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 1 - X else X

theorem cornerFactor_def (X : ℝ) (i : Fin 2) :
    cornerFactor X i = if i = 0 then 1 - X else X :=
  rfl

@[simp, grind =]
theorem cornerFactor_zero (X : ℝ) : cornerFactor X 0 = 1 - X :=
  rfl

@[simp, grind =]
theorem cornerFactor_one (X : ℝ) : cornerFactor X 1 = X :=
  rfl

/-- Equivalence between `cornerFactor X i` and the monomial expression $X^i (1 - X)^{1-i}$ for all
$X \in \mathbb{R}$ and $i \in \{0, 1\}$. -/
theorem cornerFactor_eq_pow_mul_pow (X : ℝ) (i : Fin 2) :
    cornerFactor X i = X ^ i.1 * (1 - X) ^ (1 - i.1) := by
  fin_cases i <;> simp

theorem pow_mul_pow_eq_cornerFactor (X : ℝ) (i : Fin 2) :
    X ^ i.1 * (1 - X) ^ (1 - i.1) = cornerFactor X i :=
  (cornerFactor_eq_pow_mul_pow X i).symm

/-- Trilinear corner weight $U^i(1 - U)^{1-i} V^j(1 - V)^{1-j} W^k(1 - W)^{1-k}$ at vertex
$(i, j, k) \in \{0, 1\}^3$. -/
def cornerWeight (U V W : ℝ) (i j k : Fin 2) : ℝ :=
  cornerFactor U i * cornerFactor V j * cornerFactor W k

theorem cornerWeight_def (U V W : ℝ) (i j k : Fin 2) :
    cornerWeight U V W i j k = cornerFactor U i * cornerFactor V j * cornerFactor W k :=
  rfl

/-- Monomial representation of `cornerWeight` as a product of powers of $U, 1 - U, V, 1 - V, W$,
and $1 - W$. -/
theorem cornerWeight_eq_pow_prod (U V W : ℝ) (i j k : Fin 2) :
    cornerWeight U V W i j k =
      U ^ i.1 * (1 - U) ^ (1 - i.1) * (V ^ j.1 * (1 - V) ^ (1 - j.1)) *
        (W ^ k.1 * (1 - W) ^ (1 - k.1)) := by
  simp [cornerWeight_def, cornerFactor_eq_pow_mul_pow]

/-- Each one-dimensional corner factor is nonnegative for $X \in [0, 1]$. -/
theorem cornerFactor_nonneg {X : ℝ} (hX : X ∈ Set.Icc 0 1) (i : Fin 2) :
    0 ≤ cornerFactor X i := by
  fin_cases i
  · exact sub_nonneg.mpr hX.2
  · exact hX.1

/-- Every corner weight is nonnegative on the unit cube $[0, 1]^3$. -/
theorem cornerWeight_nonneg {U V W : ℝ} (hU : U ∈ Set.Icc 0 1) (hV : V ∈ Set.Icc 0 1)
    (hW : W ∈ Set.Icc 0 1) (i j k : Fin 2) :
    0 ≤ cornerWeight U V W i j k := by
  rw [cornerWeight_def]
  exact mul_nonneg (mul_nonneg (cornerFactor_nonneg hU i) (cornerFactor_nonneg hV j))
    (cornerFactor_nonneg hW k)

/-- The eight trilinear corner weights sum to $1$ for all $U, V, W \in \mathbb{R}$. -/
theorem sum_cornerWeight (U V W : ℝ) :
    ∑ p : Fin 2 × Fin 2 × Fin 2, cornerWeight U V W p.1 p.2.1 p.2.2 = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, cornerWeight_def, cornerFactor_zero,
    cornerFactor_one]
  ring

/-- On the unit cube $[0, 1]^3$, the weight at vertex $(1, 1, 1)$ equals $1$ if and only if
$U = V = W = 1$. -/
theorem cornerWeight_one_one_one_eq_one_iff {U V W : ℝ} (hU : U ∈ Set.Icc 0 1)
    (hV : V ∈ Set.Icc 0 1) (hW : W ∈ Set.Icc 0 1) :
    cornerWeight U V W 1 1 1 = 1 ↔ U = 1 ∧ V = 1 ∧ W = 1 := by
  rw [cornerWeight_def, cornerFactor_one, cornerFactor_one, cornerFactor_one]
  constructor
  · intro hprod
    rcases hU with ⟨_, hU1⟩
    rcases hV with ⟨hV0, hV1⟩
    rcases hW with ⟨hW0, hW1⟩
    have hVW0 : 0 ≤ V * W := mul_nonneg hV0 hW0
    have hVW1 : V * W ≤ 1 := by nlinarith
    have hassoc : U * V * W = U * (V * W) := mul_assoc U V W
    have hU_eq : U = 1 := by nlinarith
    have hVW_eq : V * W = 1 := by nlinarith
    exact ⟨hU_eq, by nlinarith, by nlinarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ring

/-- Multiaffine eight-corner interpolation identity expressing `permInvariant8` in normalized box
coordinates as a weighted sum of the eight corner polynomials $C_{ijk}(t)$. -/
theorem permInvariant8_eq_sum_cornerPoly8 (t U V W : ℝ) :
    permInvariant8 t (U * (t ^ 2 / 4)) (V * (t ^ 2 / 4)) (W * ((1 - t) ^ 2 / 4)) =
      ∑ p : Fin 2 × Fin 2 × Fin 2,
        cornerPoly8 p.1 p.2.1 p.2.2 t * cornerWeight U V W p.1 p.2.1 p.2.2 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, cornerPoly8_def, permInvariant8_def,
    bundleF_def, bundleG_def, cornerWeight_def, cornerFactor_zero, cornerFactor_one,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  ring

/-! ### Private calculus helpers for degree-at-most-seven polynomials -/

private lemma hasDerivAt_poly7 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ t : ℝ) :
    HasDerivAt
      (fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 +
        c₅ * x ^ 5 + c₆ * x ^ 6 + c₇ * x ^ 7)
      (c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3 +
        5 * c₅ * t ^ 4 + 6 * c₆ * t ^ 5 + 7 * c₇ * t ^ 6) t := by
  have h₀ : HasDerivAt (fun _ : ℝ ↦ c₀) 0 t := hasDerivAt_const t c₀
  have h₁ : HasDerivAt (fun x : ℝ ↦ c₁ * x) (c₁ * 1) t := (hasDerivAt_id t).const_mul c₁
  have h₂ : HasDerivAt (fun x : ℝ ↦ c₂ * x ^ 2) (c₂ * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul c₂
  have h₃ : HasDerivAt (fun x : ℝ ↦ c₃ * x ^ 3) (c₃ * (3 * t ^ 2)) t :=
    (hasDerivAt_pow 3 t).const_mul c₃
  have h₄ : HasDerivAt (fun x : ℝ ↦ c₄ * x ^ 4) (c₄ * (4 * t ^ 3)) t :=
    (hasDerivAt_pow 4 t).const_mul c₄
  have h₅ : HasDerivAt (fun x : ℝ ↦ c₅ * x ^ 5) (c₅ * (5 * t ^ 4)) t :=
    (hasDerivAt_pow 5 t).const_mul c₅
  have h₆ : HasDerivAt (fun x : ℝ ↦ c₆ * x ^ 6) (c₆ * (6 * t ^ 5)) t :=
    (hasDerivAt_pow 6 t).const_mul c₆
  have h₇ : HasDerivAt (fun x : ℝ ↦ c₇ * x ^ 7) (c₇ * (7 * t ^ 6)) t :=
    (hasDerivAt_pow 7 t).const_mul c₇
  convert ((((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅).add h₆).add h₇ using 1
  ring

private lemma strictMonoOn_Icc_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    StrictMonoOn f (Set.Icc a b) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hf x).hasDerivWithinAt) ?_
  rwa [interior_Icc]

private lemma strictAntiOn_Icc_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ Set.Ioo a b, f' x < 0) :
    StrictAntiOn f (Set.Icc a b) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b)
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hf x).hasDerivWithinAt) ?_
  rwa [interior_Icc]

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hf x).hasDerivWithinAt) ?_
  rwa [interior_Icc]

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hnp : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hf x).hasDerivWithinAt) ?_
  rwa [interior_Icc]

/-! ### Section 4: Strict lower bounds on the seven corners $(i, j, k) \ne (1, 1, 1)$ -/

/-- Explicit formula $C_{000}(t) = t^5 + (1 - t)^5$ for the all-zero corner polynomial. -/
theorem cornerPoly8_zero_zero_zero (t : ℝ) :
    cornerPoly8 0 0 0 t = t ^ 5 + (1 - t) ^ 5 := by
  simp only [cornerPoly8_def, permInvariant8_def, bundleF_def, bundleG_def, Fin.val_zero,
    Nat.cast_zero]
  ring

/-- Global lower bound $1 / 16 \le C_{000}(t)$ for all real $t$. -/
theorem one_div_sixteen_le_cornerPoly8_zero_zero_zero (t : ℝ) :
    (1 : ℝ) / 16 ≤ cornerPoly8 0 0 0 t := by
  rw [cornerPoly8_zero_zero_zero]
  have hident : t ^ 5 + (1 - t) ^ 5 - 1 / 16 =
      (t - 1 / 2) ^ 2 * (5 * (t - 1 / 2) ^ 2 + 5 / 2) := by ring
  have hnonneg : 0 ≤ (t - 1 / 2) ^ 2 * (5 * (t - 1 / 2) ^ 2 + 5 / 2) := by positivity
  linarith

/-- Equality $C_{000}(t) = 1 / 16$ holds if and only if $t = 1 / 2$. -/
theorem cornerPoly8_zero_zero_zero_eq_one_div_sixteen_iff (t : ℝ) :
    cornerPoly8 0 0 0 t = 1 / 16 ↔ t = 1 / 2 := by
  rw [cornerPoly8_zero_zero_zero]
  constructor
  · intro heq
    have hident : (t - 1 / 2) ^ 2 * (5 * (t - 1 / 2) ^ 2 + 5 / 2) = 0 := by linarith
    have hpos : 0 < 5 * (t - 1 / 2) ^ 2 + 5 / 2 := by positivity
    have hsq : (t - 1 / 2) ^ 2 = 0 :=
      (mul_eq_zero.mp hident).resolve_right hpos.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl
    norm_num

/-- Strict bound $1 / 50 < C_{000}(t)$ for all real $t$. -/
theorem one_div_fifty_lt_cornerPoly8_zero_zero_zero (t : ℝ) :
    (1 : ℝ) / 50 < cornerPoly8 0 0 0 t :=
  lt_of_lt_of_le (by norm_num) (one_div_sixteen_le_cornerPoly8_zero_zero_zero t)

/-- Symmetry of `cornerPoly8` under swapping the first two bundle indices $i$ and $j$. -/
theorem cornerPoly8_swap (i j k : Fin 2) (t : ℝ) :
    cornerPoly8 i j k t = cornerPoly8 j i k t := by
  simp only [cornerPoly8_def, permInvariant8_def]
  ring

/-- Symmetry identity $C_{100}(t) = C_{010}(t)$. -/
theorem cornerPoly8_one_zero_zero_eq_zero_one_zero (t : ℝ) :
    cornerPoly8 1 0 0 t = cornerPoly8 0 1 0 t :=
  cornerPoly8_swap 1 0 0 t

/-- First summand $X(t) = t^5(2 - t) / 4$ in the decomposition of $C_{100}(t)$. -/
noncomputable def corner100X (t : ℝ) : ℝ :=
  t ^ 5 * (2 - t) / 4

theorem corner100X_def (t : ℝ) : corner100X t = t ^ 5 * (2 - t) / 4 :=
  rfl

/-- Second summand $Y(t) = (1 - t)^4(2 - t)^2 / 4$ in the decomposition of $C_{100}(t)$. -/
noncomputable def corner100Y (t : ℝ) : ℝ :=
  (1 - t) ^ 4 * (2 - t) ^ 2 / 4

theorem corner100Y_def (t : ℝ) : corner100Y t = (1 - t) ^ 4 * (2 - t) ^ 2 / 4 :=
  rfl

/-- Decomposition $C_{100}(t) = t^5(2 - t) / 4 + (1 - t)^4(2 - t)^2 / 4$. -/
theorem cornerPoly8_one_zero_zero (t : ℝ) :
    cornerPoly8 1 0 0 t = t ^ 5 * (2 - t) / 4 + (1 - t) ^ 4 * (2 - t) ^ 2 / 4 := by
  simp only [cornerPoly8_def, permInvariant8_def, bundleF_def, bundleG_def, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one]
  ring

/-- Decomposition of $C_{100}(t)$ into `corner100X t + corner100Y t`. -/
theorem cornerPoly8_one_zero_zero_eq_add (t : ℝ) :
    cornerPoly8 1 0 0 t = corner100X t + corner100Y t := by
  rw [cornerPoly8_one_zero_zero, corner100X_def, corner100Y_def]

/-- Exact derivative $X'(t) = t^4(5 - 3t) / 2$ of `corner100X`. -/
theorem hasDerivAt_corner100X (t : ℝ) :
    HasDerivAt corner100X (t ^ 4 * (5 - 3 * t) / 2) t := by
  have hf : corner100X = fun x ↦
      0 + 0 * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 +
        (1 / 2) * x ^ 5 + (-1 / 4) * x ^ 6 + 0 * x ^ 7 := by
    ext x; rw [corner100X_def]; ring
  rw [hf]
  convert hasDerivAt_poly7 0 0 0 0 0 (1 / 2) (-1 / 4) 0 t using 1
  ring

/-- Exact derivative $Y'(t) = -(1 - t)^3(2 - t)(5 - 3t) / 2$ of `corner100Y`. -/
theorem hasDerivAt_corner100Y (t : ℝ) :
    HasDerivAt corner100Y (-(1 - t) ^ 3 * (2 - t) * (5 - 3 * t) / 2) t := by
  have hf : corner100Y = fun x ↦
      1 + (-5) * x + (41 / 4) * x ^ 2 + (-11) * x ^ 3 + (13 / 2) * x ^ 4 +
        (-2) * x ^ 5 + (1 / 4) * x ^ 6 + 0 * x ^ 7 := by
    ext x; rw [corner100Y_def]; ring
  rw [hf]
  convert hasDerivAt_poly7 1 (-5) (41 / 4) (-11) (13 / 2) (-2) (1 / 4) 0 t using 1
  ring

/-- `corner100X` is monotone increasing on $[0, 1]$. -/
theorem corner100X_monotoneOn : MonotoneOn corner100X (Set.Icc 0 1) := by
  refine monotoneOn_Icc_of_hasDerivAt_nonneg hasDerivAt_corner100X fun x hx ↦ ?_
  have h53 : 0 ≤ 5 - 3 * x := by linarith [hx.2]
  positivity

/-- `corner100Y` is monotone decreasing on $[0, 1]$. -/
theorem corner100Y_antitoneOn : AntitoneOn corner100Y (Set.Icc 0 1) := by
  refine antitoneOn_Icc_of_hasDerivAt_nonpos hasDerivAt_corner100Y fun x hx ↦ ?_
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have h2 : 0 ≤ 2 - x := by linarith [hx.2]
  have h53 : 0 ≤ 5 - 3 * x := by linarith [hx.2]
  have hprod : 0 ≤ (1 - x) ^ 3 * (2 - x) * (5 - 3 * x) / 2 := by positivity
  linarith

/-- `corner100X` is nonnegative on $[0, 1]$. -/
theorem corner100X_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 ≤ corner100X t := by
  rw [corner100X_def]
  have ht0 : 0 ≤ t := ht.1
  have h2 : 0 ≤ 2 - t := by linarith [ht.2]
  positivity

/-- `corner100Y` is nonnegative on $[0, 1]$. -/
theorem corner100Y_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 ≤ corner100Y t := by
  rw [corner100Y_def]
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  positivity

/-- Lower bound $Y(t) \ge Y(1 / 2) = 9 / 256$ on $[0, 1 / 2]$. -/
theorem nine_div_256_le_corner100Y {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (9 : ℝ) / 256 ≤ corner100Y t := by
  have hval : corner100Y (1 / 2) = 9 / 256 := by rw [corner100Y_def]; norm_num
  rw [← hval]
  exact corner100Y_antitoneOn ⟨ht0, by linarith⟩ ⟨by norm_num, by norm_num⟩ ht1

/-- Lower bound $X(t) \ge X(3 / 5) = 1701 / 62500$ on $[3 / 5, 1]$. -/
theorem val_le_corner100X_of_three_div_five_le {t : ℝ} (ht0 : 3 / 5 ≤ t) (ht1 : t ≤ 1) :
    (1701 : ℝ) / 62500 ≤ corner100X t := by
  have hval : corner100X (3 / 5) = 1701 / 62500 := by rw [corner100X_def]; norm_num
  rw [← hval]
  exact corner100X_monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, ht1⟩ ht0

/-- Simultaneous lower bounds $X(t) \ge 3 / 256$ and $Y(t) \ge 196 / 15625$ on $[1 / 2, 3 / 5]$. -/
theorem corner100X_and_corner100Y_bounds_mid {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 3 / 5) :
    (3 : ℝ) / 256 ≤ corner100X t ∧ (196 : ℝ) / 15625 ≤ corner100Y t := by
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hXval : corner100X (1 / 2) = 3 / 256 := by rw [corner100X_def]; norm_num
  have hYval : corner100Y (3 / 5) = 196 / 15625 := by rw [corner100Y_def]; norm_num
  refine ⟨?_, ?_⟩
  · rw [← hXval]
    exact corner100X_monotoneOn ⟨by norm_num, by norm_num⟩ ht_mem ht0
  · rw [← hYval]
    exact corner100Y_antitoneOn ht_mem ⟨by norm_num, by norm_num⟩ ht1

/-- Strict bound $1 / 50 < C_{100}(t)$ throughout $[0, 1]$. -/
theorem one_div_fifty_lt_cornerPoly8_one_zero_zero {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (1 : ℝ) / 50 < cornerPoly8 1 0 0 t := by
  rw [cornerPoly8_one_zero_zero_eq_add]
  by_cases h1 : t ≤ 1 / 2
  · have hY := nine_div_256_le_corner100Y ht.1 h1
    have hX := corner100X_nonneg ht
    linarith
  · push Not at h1
    by_cases h2 : 3 / 5 ≤ t
    · have hX := val_le_corner100X_of_three_div_five_le h2 ht.2
      have hY := corner100Y_nonneg ht
      linarith
    · push Not at h2
      obtain ⟨hX, hY⟩ := corner100X_and_corner100Y_bounds_mid h1.le h2.le
      linarith

/-- Reflection symmetry $C_{001}(t) = C_{100}(1 - t)$. -/
theorem cornerPoly8_zero_zero_one (t : ℝ) :
    cornerPoly8 0 0 1 t = cornerPoly8 1 0 0 (1 - t) := by
  simp only [cornerPoly8_def, permInvariant8_def, bundleF_def, bundleG_def, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one]
  ring

/-- Strict bound $1 / 50 < C_{001}(t)$ throughout $[0, 1]$. -/
theorem one_div_fifty_lt_cornerPoly8_zero_zero_one {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (1 : ℝ) / 50 < cornerPoly8 0 0 1 t := by
  rw [cornerPoly8_zero_zero_one]
  exact one_div_fifty_lt_cornerPoly8_one_zero_zero ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Symmetry identity $C_{101}(t) = C_{011}(t)$. -/
theorem cornerPoly8_one_zero_one_eq_zero_one_one (t : ℝ) :
    cornerPoly8 1 0 1 t = cornerPoly8 0 1 1 t :=
  cornerPoly8_swap 1 0 1 t

/-- Factored polynomial representation of $C_{101}(t)$. -/
theorem cornerPoly8_one_zero_one (t : ℝ) :
    cornerPoly8 1 0 1 t =
      (2 - t) * (1 + t) * (t ^ 2 - t + 1) * (7 * t ^ 2 - 7 * t + 2) / 16 := by
  simp only [cornerPoly8_def, permInvariant8_def, bundleF_def, bundleG_def, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one]
  ring

/-- Factored derivative formula for $C_{101}(t)$. -/
theorem hasDerivAt_cornerPoly8_one_zero_one (t : ℝ) :
    HasDerivAt (cornerPoly8 1 0 1)
      (-(2 * t - 1) * (3 * t ^ 2 - 3 * t + 2) * (7 * t ^ 2 - 7 * t - 8) / 16) t := by
  have hf : cornerPoly8 1 0 1 = fun x ↦
      (1 / 4) + (-1) * x + (21 / 16) * x ^ 2 + (-3 / 16) * x ^ 3 + (-1) * x ^ 4 +
        (21 / 16) * x ^ 5 + (-7 / 16) * x ^ 6 + 0 * x ^ 7 := by
    ext x; rw [cornerPoly8_one_zero_one]; ring
  rw [hf]
  convert hasDerivAt_poly7 (1 / 4) (-1) (21 / 16) (-3 / 16) (-1) (21 / 16) (-7 / 16) 0 t using 1
  ring

/-- Minimum value $C_{101}(1 / 2) = 27 / 1024$. -/
theorem cornerPoly8_one_zero_one_half : cornerPoly8 1 0 1 (1 / 2) = 27 / 1024 := by
  rw [cornerPoly8_one_zero_one]
  norm_num

/-- Sharp lower bound $27 / 1024 \le C_{101}(t)$ throughout $[0, 1]$. -/
theorem le_cornerPoly8_one_zero_one {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (27 : ℝ) / 1024 ≤ cornerPoly8 1 0 1 t := by
  have h_quad_pos : ∀ x : ℝ, 0 < 3 * x ^ 2 - 3 * x + 2 := fun x ↦ by
    have hsq : 3 * x ^ 2 - 3 * x + 2 = 3 * (x - 1 / 2) ^ 2 + 5 / 4 := by ring
    rw [hsq]; positivity
  have h_quad_neg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 7 * x ^ 2 - 7 * x - 8 < 0 := fun x hx ↦ by
    nlinarith [hx.1, hx.2]
  have h_anti : StrictAntiOn (cornerPoly8 1 0 1) (Set.Icc 0 (1 / 2)) := by
    refine strictAntiOn_Icc_of_hasDerivAt_neg hasDerivAt_cornerPoly8_one_zero_one fun x hx ↦ ?_
    have hq1 := h_quad_pos x
    have hq2 := h_quad_neg x ⟨hx.1.le, by linarith [hx.2]⟩
    have hlin : 2 * x - 1 < 0 := by linarith [hx.2]
    have hprod : 0 < (-(2 * x - 1)) * (3 * x ^ 2 - 3 * x + 2) := mul_pos (by linarith) hq1
    have h3 : (-(2 * x - 1)) * (3 * x ^ 2 - 3 * x + 2) * (7 * x ^ 2 - 7 * x - 8) < 0 :=
      mul_neg_of_pos_of_neg hprod hq2
    linarith
  have h_mono : StrictMonoOn (cornerPoly8 1 0 1) (Set.Icc (1 / 2) 1) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos hasDerivAt_cornerPoly8_one_zero_one fun x hx ↦ ?_
    have hq1 := h_quad_pos x
    have hq2 := h_quad_neg x ⟨by linarith [hx.1], hx.2.le⟩
    have hlin : 0 < 2 * x - 1 := by linarith [hx.1]
    have hprod : (-(2 * x - 1)) * (3 * x ^ 2 - 3 * x + 2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hq1
    have h3 : 0 < (-(2 * x - 1)) * (3 * x ^ 2 - 3 * x + 2) * (7 * x ^ 2 - 7 * x - 8) :=
      mul_pos_of_neg_of_neg hprod hq2
    linarith
  rw [← cornerPoly8_one_zero_one_half]
  by_cases h : t ≤ 1 / 2
  · exact h_anti.antitoneOn ⟨ht.1, h⟩ ⟨by norm_num, by norm_num⟩ h
  · push Not at h
    exact h_mono.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨h.le, ht.2⟩ h.le

/-- Strict bound $1 / 50 < C_{101}(t)$ throughout $[0, 1]$. -/
theorem one_div_fifty_lt_cornerPoly8_one_zero_one {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (1 : ℝ) / 50 < cornerPoly8 1 0 1 t :=
  lt_of_lt_of_le (by norm_num) (le_cornerPoly8_one_zero_one ht)

/-- Factored polynomial representation of $C_{110}(t)$. -/
theorem cornerPoly8_one_one_zero (t : ℝ) :
    cornerPoly8 1 1 0 t =
      (t - 2) ^ 2 * (7 * t ^ 4 - 19 * t ^ 3 + 25 * t ^ 2 - 16 * t + 4) / 16 := by
  simp only [cornerPoly8_def, permInvariant8_def, bundleF_def, bundleG_def, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one]
  ring

/-- Factored derivative formula for $C_{110}(t)$. -/
theorem hasDerivAt_cornerPoly8_one_one_zero (t : ℝ) :
    HasDerivAt (cornerPoly8 1 1 0)
      ((t - 2) * (3 * t - 2) * (7 * t - 10) * (2 * t ^ 2 - 3 * t + 2) / 16) t := by
  have hf : cornerPoly8 1 1 0 = fun x ↦
      1 + (-5) * x + (21 / 2) * x ^ 2 + (-12) * x ^ 3 + (129 / 16) * x ^ 4 +
        (-47 / 16) * x ^ 5 + (7 / 16) * x ^ 6 + 0 * x ^ 7 := by
    ext x; rw [cornerPoly8_one_one_zero]; ring
  rw [hf]
  convert hasDerivAt_poly7 1 (-5) (21 / 2) (-12) (129 / 16) (-47 / 16) (7 / 16) 0 t using 1
  ring

/-- Minimum value $C_{110}(2 / 3) = 16 / 729$. -/
theorem cornerPoly8_one_one_zero_two_thirds : cornerPoly8 1 1 0 (2 / 3) = 16 / 729 := by
  rw [cornerPoly8_one_one_zero]
  norm_num

/-- Sharp lower bound $16 / 729 \le C_{110}(t)$ throughout $[0, 1]$. -/
theorem le_cornerPoly8_one_one_zero {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (16 : ℝ) / 729 ≤ cornerPoly8 1 1 0 t := by
  have h_pref_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 < (x - 2) * (7 * x - 10) * (2 * x ^ 2 - 3 * x + 2) := fun x hx ↦ by
    have hq : 2 * x ^ 2 - 3 * x + 2 = 2 * (x - 3 / 4) ^ 2 + 7 / 8 := by ring
    have hq_pos : 0 < 2 * x ^ 2 - 3 * x + 2 := by rw [hq]; positivity
    have h12 : 0 < (x - 2) * (7 * x - 10) :=
      mul_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2])
    exact mul_pos h12 hq_pos
  have h_anti : StrictAntiOn (cornerPoly8 1 1 0) (Set.Icc 0 (2 / 3)) := by
    refine strictAntiOn_Icc_of_hasDerivAt_neg hasDerivAt_cornerPoly8_one_one_zero fun x hx ↦ ?_
    have hp := h_pref_pos x ⟨hx.1.le, by linarith [hx.2]⟩
    have h3 : 3 * x - 2 < 0 := by linarith [hx.2]
    have hrew : (x - 2) * (3 * x - 2) * (7 * x - 10) * (2 * x ^ 2 - 3 * x + 2) =
        (3 * x - 2) * ((x - 2) * (7 * x - 10) * (2 * x ^ 2 - 3 * x + 2)) := by ring
    have hneg : (x - 2) * (3 * x - 2) * (7 * x - 10) * (2 * x ^ 2 - 3 * x + 2) < 0 := by
      rw [hrew]; exact mul_neg_of_neg_of_pos h3 hp
    linarith
  have h_mono : StrictMonoOn (cornerPoly8 1 1 0) (Set.Icc (2 / 3) 1) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos hasDerivAt_cornerPoly8_one_one_zero fun x hx ↦ ?_
    have hp := h_pref_pos x ⟨by linarith [hx.1], hx.2.le⟩
    have h3 : 0 < 3 * x - 2 := by linarith [hx.1]
    have hrew : (x - 2) * (3 * x - 2) * (7 * x - 10) * (2 * x ^ 2 - 3 * x + 2) =
        (3 * x - 2) * ((x - 2) * (7 * x - 10) * (2 * x ^ 2 - 3 * x + 2)) := by ring
    have hpos : 0 < (x - 2) * (3 * x - 2) * (7 * x - 10) * (2 * x ^ 2 - 3 * x + 2) := by
      rw [hrew]; exact mul_pos h3 hp
    linarith
  rw [← cornerPoly8_one_one_zero_two_thirds]
  by_cases h : t ≤ 2 / 3
  · exact h_anti.antitoneOn ⟨ht.1, h⟩ ⟨by norm_num, by norm_num⟩ h
  · push Not at h
    exact h_mono.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨h.le, ht.2⟩ h.le

/-- Strict bound $1 / 50 < C_{110}(t)$ throughout $[0, 1]$. -/
theorem one_div_fifty_lt_cornerPoly8_one_one_zero {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (1 : ℝ) / 50 < cornerPoly8 1 1 0 t :=
  lt_of_lt_of_le (by norm_num) (le_cornerPoly8_one_one_zero ht)

/-- Every corner polynomial $C_{ijk}(t)$ other than $C_{111}(t)$ strictly exceeds $1 / 50$ on
$[0, 1]$. -/
theorem one_div_fifty_lt_cornerPoly8 {t : ℝ} (ht : t ∈ Set.Icc 0 1) {i j k : Fin 2}
    (hijk : (i, j, k) ≠ (1, 1, 1)) :
    (1 : ℝ) / 50 < cornerPoly8 i j k t := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact one_div_fifty_lt_cornerPoly8_zero_zero_zero t
  · exact one_div_fifty_lt_cornerPoly8_zero_zero_one ht
  · change (1 : ℝ) / 50 < cornerPoly8 0 1 0 t
    rw [← cornerPoly8_one_zero_zero_eq_zero_one_zero]
    exact one_div_fifty_lt_cornerPoly8_one_zero_zero ht
  · change (1 : ℝ) / 50 < cornerPoly8 0 1 1 t
    rw [← cornerPoly8_one_zero_one_eq_zero_one_one]
    exact one_div_fifty_lt_cornerPoly8_one_zero_one ht
  · exact one_div_fifty_lt_cornerPoly8_one_zero_zero ht
  · exact one_div_fifty_lt_cornerPoly8_one_zero_one ht
  · exact one_div_fifty_lt_cornerPoly8_one_one_zero ht
  · exact absurd rfl hijk

/-! ### Section 4: Symmetric corner $q_8(t)$, cubic root $\beta$, and feasible-box minimum -/

/-- Symmetric corner polynomial $q_8(t) = C_{111}(t)$ along the equal-path-parameter locus. -/
noncomputable def q8Poly (t : ℝ) : ℝ :=
  cornerPoly8 1 1 1 t

theorem q8Poly_def (t : ℝ) : q8Poly t = cornerPoly8 1 1 1 t :=
  rfl

/-- Factored degree-seven representation of $q_8(t)$. -/
theorem q8Poly_eq_factored (t : ℝ) :
    q8Poly t =
      (t - 2) ^ 2 * (t + 1) * (8 * t ^ 4 - 19 * t ^ 3 + 25 * t ^ 2 - 16 * t + 4) / 64 := by
  simp only [q8Poly_def, cornerPoly8_def, permInvariant8_def, bundleF_def, bundleG_def,
    Fin.val_one, Nat.cast_one]
  ring

/-- Exact value of $q_8(3 / 5) - 1 / 50 = -577 / 156250$. -/
theorem q8Poly_three_div_five_sub : q8Poly (3 / 5) - 1 / 50 = -577 / 156250 := by
  rw [q8Poly_eq_factored]
  norm_num

/-- At $t = 3 / 5$, the corner polynomial $q_8(t)$ lies strictly below $1 / 50$. -/
theorem q8Poly_three_div_five_lt : q8Poly (3 / 5) < 1 / 50 := by
  linarith [q8Poly_three_div_five_sub]

/-- Factored derivative formula
$q_8'(t) = \frac{(t - 2)(4t^2 - 3t - 4)}{32}(7t^3 - 13t^2 + 12t - 4)$. -/
theorem hasDerivAt_q8Poly (t : ℝ) :
    HasDerivAt q8Poly
      ((t - 2) * (4 * t ^ 2 - 3 * t - 4) / 32 * (7 * t ^ 3 - 13 * t ^ 2 + 12 * t - 4)) t := by
  have hf : q8Poly = fun x ↦
      (1 / 4) + (-1) * x + (11 / 8) * x ^ 2 + (-3 / 8) * x ^ 3 + (-59 / 64) * x ^ 4 +
        (41 / 32) * x ^ 5 + (-43 / 64) * x ^ 6 + (1 / 8) * x ^ 7 := by
    ext x; rw [q8Poly_eq_factored]; ring
  rw [hf]
  convert hasDerivAt_poly7 (1 / 4) (-1) (11 / 8) (-3 / 8) (-59 / 64) (41 / 32) (-43 / 64)
    (1 / 8) t using 1
  ring

/-- Critical cubic polynomial $g(t) = 7t^3 - 13t^2 + 12t - 4$ governing the stationary point of
$q_8(t)$. -/
def cubicG (t : ℝ) : ℝ :=
  7 * t ^ 3 - 13 * t ^ 2 + 12 * t - 4

theorem cubicG_def (t : ℝ) : cubicG t = 7 * t ^ 3 - 13 * t ^ 2 + 12 * t - 4 :=
  rfl

/-- Exact derivative $g'(t) = 21t^2 - 26t + 12$ of `cubicG`. -/
theorem hasDerivAt_cubicG (t : ℝ) :
    HasDerivAt cubicG (21 * t ^ 2 - 26 * t + 12) t := by
  have hf : cubicG = fun x ↦
      (-4) + 12 * x + (-13) * x ^ 2 + 7 * x ^ 3 + 0 * x ^ 4 +
        0 * x ^ 5 + 0 * x ^ 6 + 0 * x ^ 7 := by
    ext x; rw [cubicG_def]; ring
  rw [hf]
  convert hasDerivAt_poly7 (-4) 12 (-13) 7 0 0 0 0 t using 1
  ring

/-- Strict positivity of $g'(t) = 21t^2 - 26t + 12$ across the entire real line. -/
theorem cubicG_deriv_pos (t : ℝ) : 0 < 21 * t ^ 2 - 26 * t + 12 := by
  have hsq : 21 * t ^ 2 - 26 * t + 12 = 21 * (t - 13 / 21) ^ 2 + 83 / 21 := by ring
  rw [hsq]
  positivity

/-- `cubicG` is strictly increasing on $\mathbb{R}$. -/
theorem cubicG_strictMono : StrictMono cubicG :=
  strictMono_of_hasDerivAt_pos hasDerivAt_cubicG cubicG_deriv_pos

/-- Left isolating-endpoint evaluation $g(59 / 100) = -7647 / 1000000$. -/
theorem cubicG_59_div_100 : cubicG (59 / 100) = -7647 / 1000000 := by
  rw [cubicG_def]
  norm_num

/-- Right isolating-endpoint evaluation $g(3 / 5) = 4 / 125$. -/
theorem cubicG_three_div_five : cubicG (3 / 5) = 4 / 125 := by
  rw [cubicG_def]
  norm_num

/-- The cubic $g(t) = 7t^3 - 13t^2 + 12t - 4$ has a unique real root, and that root lies in the
open interval $(59 / 100, 3 / 5)$. -/
theorem existsUnique_cubicG_eq_zero_mem_Ioo :
    ∃! β : ℝ, β ∈ Set.Ioo (59 / 100) (3 / 5) ∧ cubicG β = 0 := by
  have hcont : ContinuousOn cubicG (Set.Icc (59 / 100) (3 / 5)) :=
    fun x _ ↦ (hasDerivAt_cubicG x).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (cubicG (59 / 100)) (cubicG (3 / 5)) := by
    rw [cubicG_59_div_100, cubicG_three_div_five]
    constructor <;> norm_num
  obtain ⟨β, hβ_Icc, hβ_zero⟩ := intermediate_value_Icc (by norm_num) hcont h0_mem
  have hβ_gt : (59 : ℝ) / 100 < β := by
    refine lt_of_le_of_ne hβ_Icc.1 ?_
    rintro rfl
    linarith [cubicG_59_div_100]
  have hβ_lt : β < 3 / 5 := by
    refine lt_of_le_of_ne hβ_Icc.2 ?_
    rintro rfl
    linarith [cubicG_three_div_five]
  refine ⟨β, ⟨⟨hβ_gt, hβ_lt⟩, hβ_zero⟩, ?_⟩
  rintro y ⟨_, hy_zero⟩
  exact cubicG_strictMono.injective (hy_zero.trans hβ_zero.symm)

/-- The cubic $g(t) = 7t^3 - 13t^2 + 12t - 4$ has a unique real root in $\mathbb{R}$. -/
theorem existsUnique_cubicG_eq_zero : ∃! β : ℝ, cubicG β = 0 := by
  obtain ⟨β, ⟨_, hβ_zero⟩, _⟩ := existsUnique_cubicG_eq_zero_mem_Ioo
  exact ⟨β, hβ_zero, fun y hy ↦ cubicG_strictMono.injective (hy.trans hβ_zero.symm)⟩

/-- The unique real root $\beta$ of $7x^3 - 13x^2 + 12x - 4 = 0$. -/
noncomputable def betaRoot : ℝ :=
  Exists.choose existsUnique_cubicG_eq_zero.exists

/-- Defining equation $g(\beta) = 0$ for `betaRoot`. -/
@[simp, grind =]
theorem cubicG_betaRoot : cubicG betaRoot = 0 :=
  Exists.choose_spec existsUnique_cubicG_eq_zero.exists

/-- Any real root of `cubicG` coincides with `betaRoot`. -/
theorem eq_betaRoot_of_cubicG_eq_zero {x : ℝ} (hx : cubicG x = 0) : x = betaRoot :=
  cubicG_strictMono.injective (hx.trans cubicG_betaRoot.symm)

/-- Characterization $g(x) = 0 \leftrightarrow x = \beta$. -/
theorem cubicG_eq_zero_iff {x : ℝ} : cubicG x = 0 ↔ x = betaRoot :=
  ⟨eq_betaRoot_of_cubicG_eq_zero, fun h ↦ h ▸ cubicG_betaRoot⟩

/-- Strict lower isolating bound $59 / 100 < \beta$. -/
theorem betaRoot_gt : (59 : ℝ) / 100 < betaRoot := by
  rw [← cubicG_strictMono.lt_iff_lt, cubicG_59_div_100, cubicG_betaRoot]
  norm_num

/-- Strict upper isolating bound $\beta < 3 / 5$. -/
theorem betaRoot_lt : betaRoot < 3 / 5 := by
  rw [← cubicG_strictMono.lt_iff_lt, cubicG_betaRoot, cubicG_three_div_five]
  norm_num

/-- Membership $\beta \in (59 / 100, 3 / 5)$. -/
theorem betaRoot_mem_Ioo : betaRoot ∈ Set.Ioo (59 / 100) (3 / 5) :=
  ⟨betaRoot_gt, betaRoot_lt⟩

/-- Membership $\beta \in [0, 1]$. -/
theorem betaRoot_mem_Icc : betaRoot ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [betaRoot_gt], by linarith [betaRoot_lt]⟩

private lemma q8Poly_deriv_prefactor_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < (t - 2) * (4 * t ^ 2 - 3 * t - 4) / 32 := by
  have ht2 : t - 2 < 0 := by linarith [ht.2]
  have hquad : 4 * t ^ 2 - 3 * t - 4 < 0 := by nlinarith [ht.1, ht.2]
  have hprod : 0 < (t - 2) * (4 * t ^ 2 - 3 * t - 4) := mul_pos_of_neg_of_neg ht2 hquad
  linarith

/-- `q8Poly` is strictly decreasing on $[0, \beta]$. -/
theorem q8Poly_strictAntiOn_Icc_zero_betaRoot : StrictAntiOn q8Poly (Set.Icc 0 betaRoot) := by
  refine strictAntiOn_Icc_of_hasDerivAt_neg hasDerivAt_q8Poly fun x hx ↦ ?_
  have hpref : 0 < (x - 2) * (4 * x ^ 2 - 3 * x - 4) / 32 :=
    q8Poly_deriv_prefactor_pos ⟨hx.1.le, by linarith [hx.2, betaRoot_lt]⟩
  have hg : cubicG x < 0 := by
    rw [← cubicG_betaRoot]
    exact cubicG_strictMono hx.2
  rw [cubicG_def] at hg
  exact mul_neg_of_pos_of_neg hpref hg

/-- `q8Poly` is strictly increasing on $[\beta, 1]$. -/
theorem q8Poly_strictMonoOn_Icc_betaRoot_one : StrictMonoOn q8Poly (Set.Icc betaRoot 1) := by
  refine strictMonoOn_Icc_of_hasDerivAt_pos hasDerivAt_q8Poly fun x hx ↦ ?_
  have hpref : 0 < (x - 2) * (4 * x ^ 2 - 3 * x - 4) / 32 :=
    q8Poly_deriv_prefactor_pos ⟨by linarith [hx.1, betaRoot_gt], hx.2.le⟩
  have hg : 0 < cubicG x := by
    rw [← cubicG_betaRoot]
    exact cubicG_strictMono hx.1
  rw [cubicG_def] at hg
  exact mul_pos hpref hg

/-- Global minimum bound $q_8(\beta) \le q_8(t)$ on $[0, 1]$. -/
theorem q8Poly_betaRoot_le {t : ℝ} (ht : t ∈ Set.Icc 0 1) : q8Poly betaRoot ≤ q8Poly t := by
  by_cases h : t ≤ betaRoot
  · exact q8Poly_strictAntiOn_Icc_zero_betaRoot.antitoneOn
      ⟨ht.1, h⟩ ⟨betaRoot_mem_Icc.1, le_rfl⟩ h
  · push Not at h
    exact q8Poly_strictMonoOn_Icc_betaRoot_one.monotoneOn
      ⟨le_rfl, betaRoot_mem_Icc.2⟩ ⟨h.le, ht.2⟩ h.le

/-- Uniqueness of the minimum of `q8Poly` on $[0, 1]$: $q_8(t) = q_8(\beta)$ if and only if
$t = \beta$. -/
theorem q8Poly_eq_q8Poly_betaRoot_iff {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    q8Poly t = q8Poly betaRoot ↔ t = betaRoot := by
  constructor
  · intro heq
    rcases lt_trichotomy t betaRoot with hlt | rfl | hgt
    · have hgt_val := q8Poly_strictAntiOn_Icc_zero_betaRoot
        ⟨ht.1, hlt.le⟩ ⟨betaRoot_mem_Icc.1, le_rfl⟩ hlt
      linarith
    · rfl
    · have hgt_val := q8Poly_strictMonoOn_Icc_betaRoot_one
        ⟨le_rfl, betaRoot_mem_Icc.2⟩ ⟨hgt.le, ht.2⟩ hgt
      linarith
  · rintro rfl
    rfl

/-- Strict separation $q_8(\beta) < 1 / 50$ between the minimum of $C_{111}$ and the seven other
corners. -/
theorem q8Poly_betaRoot_lt_one_div_fifty : q8Poly betaRoot < 1 / 50 :=
  lt_of_le_of_lt (q8Poly_betaRoot_le ⟨by norm_num, by norm_num⟩) q8Poly_three_div_five_lt

/-- Quadratic reduction of $q_8(\beta)$ modulo $7\beta^3 - 13\beta^2 + 12\beta - 4 = 0$. -/
theorem q8Poly_betaRoot_eq :
    q8Poly betaRoot = (13233 * betaRoot ^ 2 - 10268 * betaRoot + 2536) / 67228 := by
  have hfact := q8Poly_eq_factored betaRoot
  have hg : 7 * betaRoot ^ 3 - 13 * betaRoot ^ 2 + 12 * betaRoot - 4 = 0 := by
    simpa only [cubicG_def] using cubicG_betaRoot
  linear_combination hfact +
    ((19208 * betaRoot ^ 4 - 67571 * betaRoot ^ 3 + 38465 * betaRoot ^ 2 +
      56588 * betaRoot - 57084) / (64 * 16807)) * hg

private lemma exists_normalized_coords {t u v w : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ t ^ 2 / 4) (hv0 : 0 ≤ v) (hv1 : v ≤ t ^ 2 / 4)
    (hw0 : 0 ≤ w) (hw1 : w ≤ (1 - t) ^ 2 / 4) :
    ∃ U V W : ℝ, U ∈ Set.Icc 0 1 ∧ V ∈ Set.Icc 0 1 ∧ W ∈ Set.Icc 0 1 ∧
      u = U * (t ^ 2 / 4) ∧ v = V * (t ^ 2 / 4) ∧ w = W * ((1 - t) ^ 2 / 4) := by
  have hUV : ∃ U V : ℝ, U ∈ Set.Icc 0 1 ∧ V ∈ Set.Icc 0 1 ∧
      u = U * (t ^ 2 / 4) ∧ v = V * (t ^ 2 / 4) := by
    by_cases ht_zero : t = 0
    · refine ⟨1, 1, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
      · subst ht_zero; linarith
      · subst ht_zero; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
      have hden : 0 < t ^ 2 / 4 := by positivity
      refine ⟨u / (t ^ 2 / 4), v / (t ^ 2 / 4),
        ⟨div_nonneg hu0 hden.le, (div_le_one hden).mpr hu1⟩,
        ⟨div_nonneg hv0 hden.le, (div_le_one hden).mpr hv1⟩,
        (div_mul_cancel₀ u hden.ne').symm, (div_mul_cancel₀ v hden.ne').symm⟩
  have hW : ∃ W : ℝ, W ∈ Set.Icc 0 1 ∧ w = W * ((1 - t) ^ 2 / 4) := by
    by_cases ht_one : t = 1
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      subst ht_one; linarith
    · have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_one)
      have hden : 0 < (1 - t) ^ 2 / 4 := by positivity
      exact ⟨w / ((1 - t) ^ 2 / 4),
        ⟨div_nonneg hw0 hden.le, (div_le_one hden).mpr hw1⟩,
        (div_mul_cancel₀ w hden.ne').symm⟩
  obtain ⟨U, V, hU, hV, hu_eq, hv_eq⟩ := hUV
  obtain ⟨W, hW_mem, hw_eq⟩ := hW
  exact ⟨U, V, W, hU, hV, hW_mem, hu_eq, hv_eq, hw_eq⟩

private lemma q8Poly_betaRoot_le_cornerPoly8_all {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (p : Fin 2 × Fin 2 × Fin 2) :
    q8Poly betaRoot ≤ cornerPoly8 p.1 p.2.1 p.2.2 t := by
  by_cases hp : (p.1, p.2.1, p.2.2) = (1, 1, 1)
  · rcases Prod.mk.inj hp with ⟨hp1, hp23⟩
    rcases Prod.mk.inj hp23 with ⟨hp2, hp3⟩
    rw [hp1, hp2, hp3, ← q8Poly_def]
    exact q8Poly_betaRoot_le ht
  · exact (q8Poly_betaRoot_lt_one_div_fifty.trans (one_div_fifty_lt_cornerPoly8 ht hp)).le

/-- Global lower bound $q_8(\beta) \le P_8(t, u, v, w)$ across the entire feasible box
$0 \le t \le 1$, $0 \le u, v \le t^2 / 4$, $0 \le w \le (1 - t)^2 / 4$. -/
theorem q8Poly_betaRoot_le_permInvariant8 {t u v w : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ t ^ 2 / 4) (hv0 : 0 ≤ v) (hv1 : v ≤ t ^ 2 / 4)
    (hw0 : 0 ≤ w) (hw1 : w ≤ (1 - t) ^ 2 / 4) :
    q8Poly betaRoot ≤ permInvariant8 t u v w := by
  obtain ⟨U, V, W, hU, hV, hW, rfl, rfl, rfl⟩ :=
    exists_normalized_coords ht0 ht1 hu0 hu1 hv0 hv1 hw0 hw1
  rw [permInvariant8_eq_sum_cornerPoly8]
  calc
    q8Poly betaRoot = q8Poly betaRoot * 1 := (mul_one _).symm
    _ = q8Poly betaRoot * ∑ p : Fin 2 × Fin 2 × Fin 2, cornerWeight U V W p.1 p.2.1 p.2.2 := by
      rw [sum_cornerWeight]
    _ = ∑ p : Fin 2 × Fin 2 × Fin 2,
          q8Poly betaRoot * cornerWeight U V W p.1 p.2.1 p.2.2 := Finset.mul_sum _ _ _
    _ ≤ ∑ p : Fin 2 × Fin 2 × Fin 2,
          cornerPoly8 p.1 p.2.1 p.2.2 t * cornerWeight U V W p.1 p.2.1 p.2.2 := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (q8Poly_betaRoot_le_cornerPoly8_all ⟨ht0, ht1⟩ p)
        (cornerWeight_nonneg hU hV hW p.1 p.2.1 p.2.2)

/-- Unique global minimizer characterization on the feasible box: $P_8(t, u, v, w) = q_8(\beta)$
holds if and only if $t = \beta$, $u = v = \beta^2 / 4$, and $w = (1 - \beta)^2 / 4$. -/
theorem permInvariant8_eq_q8Poly_betaRoot_iff {t u v w : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ t ^ 2 / 4) (hv0 : 0 ≤ v) (hv1 : v ≤ t ^ 2 / 4)
    (hw0 : 0 ≤ w) (hw1 : w ≤ (1 - t) ^ 2 / 4) :
    permInvariant8 t u v w = q8Poly betaRoot ↔
      t = betaRoot ∧ u = betaRoot ^ 2 / 4 ∧ v = betaRoot ^ 2 / 4 ∧
        w = (1 - betaRoot) ^ 2 / 4 := by
  constructor
  · intro heq
    obtain ⟨U, V, W, hU, hV, hW, hu_eq, hv_eq, hw_eq⟩ :=
      exists_normalized_coords ht0 ht1 hu0 hu1 hv0 hv1 hw0 hw1
    have hsum_zero : ∑ p : Fin 2 × Fin 2 × Fin 2,
        (cornerPoly8 p.1 p.2.1 p.2.2 t - q8Poly betaRoot) *
          cornerWeight U V W p.1 p.2.1 p.2.2 = 0 := by
      have h1 : ∑ p : Fin 2 × Fin 2 × Fin 2,
          cornerPoly8 p.1 p.2.1 p.2.2 t * cornerWeight U V W p.1 p.2.1 p.2.2 =
            q8Poly betaRoot := by
        rw [← permInvariant8_eq_sum_cornerPoly8, ← hu_eq, ← hv_eq, ← hw_eq, heq]
      have h2 : ∑ p : Fin 2 × Fin 2 × Fin 2,
          q8Poly betaRoot * cornerWeight U V W p.1 p.2.1 p.2.2 = q8Poly betaRoot := by
        rw [← Finset.mul_sum, sum_cornerWeight, mul_one]
      have hsub : (∑ p : Fin 2 × Fin 2 × Fin 2,
            cornerPoly8 p.1 p.2.1 p.2.2 t * cornerWeight U V W p.1 p.2.1 p.2.2) -
          ∑ p : Fin 2 × Fin 2 × Fin 2,
            q8Poly betaRoot * cornerWeight U V W p.1 p.2.1 p.2.2 = 0 := by
        rw [h1, h2, sub_self]
      rw [← Finset.sum_sub_distrib] at hsub
      simpa only [sub_mul] using hsub
    have hterm_nonneg : ∀ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)),
        0 ≤ (cornerPoly8 p.1 p.2.1 p.2.2 t - q8Poly betaRoot) *
          cornerWeight U V W p.1 p.2.1 p.2.2 := fun p _ ↦
      mul_nonneg (sub_nonneg.mpr (q8Poly_betaRoot_le_cornerPoly8_all ⟨ht0, ht1⟩ p))
        (cornerWeight_nonneg hU hV hW p.1 p.2.1 p.2.2)
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
    have hw_other : ∀ p : Fin 2 × Fin 2 × Fin 2, p ≠ (1, (1, 1)) →
        cornerWeight U V W p.1 p.2.1 p.2.2 = 0 := by
      intro p hp
      have hp_flat : (p.1, p.2.1, p.2.2) ≠ (1, 1, 1) := by
        intro h_eq
        rcases p with ⟨i, j, k⟩
        exact hp h_eq
      have hdiff_pos : 0 < cornerPoly8 p.1 p.2.1 p.2.2 t - q8Poly betaRoot :=
        sub_pos.mpr (q8Poly_betaRoot_lt_one_div_fifty.trans
          (one_div_fifty_lt_cornerPoly8 ⟨ht0, ht1⟩ hp_flat))
      have hz := hterm_zero p (Finset.mem_univ p)
      exact (mul_eq_zero.mp hz).resolve_left hdiff_pos.ne'
    have hw111 : cornerWeight U V W 1 1 1 = 1 := by
      have hsum1 := sum_cornerWeight U V W
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((1 : Fin 2), ((1 : Fin 2), (1 : Fin 2))))]
        at hsum1
      have herase : ∑ p ∈ Finset.univ.erase ((1 : Fin 2), ((1 : Fin 2), (1 : Fin 2))),
          cornerWeight U V W p.1 p.2.1 p.2.2 = 0 :=
        Finset.sum_eq_zero fun p hp ↦ hw_other p (Finset.ne_of_mem_erase hp)
      linarith
    obtain ⟨hU1, hV1, hW1⟩ := (cornerWeight_one_one_one_eq_one_iff hU hV hW).mp hw111
    have ht_eq : t = betaRoot := by
      have hz111 := hterm_zero (1, (1, 1)) (Finset.mem_univ _)
      dsimp only at hz111
      rw [hw111, mul_one, ← q8Poly_def, sub_eq_zero] at hz111
      exact (q8Poly_eq_q8Poly_betaRoot_iff ⟨ht0, ht1⟩).mp hz111
    refine ⟨ht_eq, ?_, ?_, ?_⟩
    · rw [hu_eq, hU1, ht_eq, one_mul]
    · rw [hv_eq, hV1, ht_eq, one_mul]
    · rw [hw_eq, hW1, ht_eq, one_mul]
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp only [q8Poly_def, cornerPoly8_def, Fin.val_one, Nat.cast_one, one_mul]

/-! ### Section 5: Cofactor difference polynomial $H(t)$ and positivity at $\beta$ -/

/-- Reduced quadratic polynomial $H(t) = (286 + 1599t - 3232t^2) / 9604$ giving the excess of the
$(1, 5)$ permanental cofactor over the permanent at $t = \beta$. -/
noncomputable def cofactorDiffPoly (t : ℝ) : ℝ :=
  (286 + 1599 * t - 3232 * t ^ 2) / 9604

theorem cofactorDiffPoly_def (t : ℝ) :
    cofactorDiffPoly t = (286 + 1599 * t - 3232 * t ^ 2) / 9604 :=
  rfl

/-- Modulo $7\beta^3 - 13\beta^2 + 12\beta - 4 = 0$, the difference between the explicit $(1, 5)$
minor formula $\beta(\beta - 2)^3(\beta - 1)(\beta + 1)^2 / 64$ and $q_8(\beta)$ reduces to
`cofactorDiffPoly betaRoot`. -/
theorem minorFormula_sub_q8Poly_betaRoot :
    betaRoot * (betaRoot - 2) ^ 3 * (betaRoot - 1) * (betaRoot + 1) ^ 2 / 64 -
      q8Poly betaRoot = cofactorDiffPoly betaRoot := by
  have hg : 7 * betaRoot ^ 3 - 13 * betaRoot ^ 2 + 12 * betaRoot - 4 = 0 := by
    simpa only [cubicG_def] using cubicG_betaRoot
  have hH := cofactorDiffPoly_def betaRoot
  linear_combination
    ((2401 * betaRoot ^ 4 - 7546 * betaRoot ^ 3 - 6125 * betaRoot ^ 2 +
      24542 * betaRoot + 18152) / (64 * 16807)) * hg - q8Poly_betaRoot_eq - hH

/-- Exact derivative $H'(t) = (1599 - 6464t) / 9604$ of `cofactorDiffPoly`. -/
theorem hasDerivAt_cofactorDiffPoly (t : ℝ) :
    HasDerivAt cofactorDiffPoly ((1599 - 6464 * t) / 9604) t := by
  have hf : cofactorDiffPoly = fun x ↦
      (286 / 9604) + (1599 / 9604) * x + (-3232 / 9604) * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 +
        0 * x ^ 5 + 0 * x ^ 6 + 0 * x ^ 7 := by
    ext x; rw [cofactorDiffPoly_def]; ring
  rw [hf]
  convert hasDerivAt_poly7 (286 / 9604) (1599 / 9604) (-3232 / 9604) 0 0 0 0 0 t using 1
  ring

/-- Left isolating-endpoint derivative value $H'(59 / 100) = -55369 / 240100$. -/
theorem cofactorDiffPoly_deriv_59_div_100 :
    (1599 - 6464 * (59 / 100 : ℝ)) / 9604 = -55369 / 240100 := by
  norm_num

/-- Right isolating-endpoint evaluation $H(3 / 5) = 2047 / 240100$. -/
theorem cofactorDiffPoly_three_div_five :
    cofactorDiffPoly (3 / 5) = 2047 / 240100 := by
  rw [cofactorDiffPoly_def]
  norm_num

/-- `cofactorDiffPoly` is strictly decreasing on the isolating interval $[59 / 100, 3 / 5]$. -/
theorem cofactorDiffPoly_strictAntiOn :
    StrictAntiOn cofactorDiffPoly (Set.Icc (59 / 100) (3 / 5)) := by
  refine strictAntiOn_Icc_of_hasDerivAt_neg hasDerivAt_cofactorDiffPoly fun x hx ↦ ?_
  linarith [hx.1, cofactorDiffPoly_deriv_59_div_100]

/-- Strict lower bound $2047 / 240100 < H(\beta)$. -/
theorem cofactorDiffPoly_betaRoot_gt :
    (2047 : ℝ) / 240100 < cofactorDiffPoly betaRoot := by
  rw [← cofactorDiffPoly_three_div_five]
  exact cofactorDiffPoly_strictAntiOn ⟨betaRoot_gt.le, betaRoot_lt.le⟩
    ⟨by norm_num, le_rfl⟩ betaRoot_lt

/-- Strict positivity $0 < H(\beta)$ of the permanental cofactor excess at $\beta$. -/
theorem cofactorDiffPoly_betaRoot_pos : 0 < cofactorDiffPoly betaRoot :=
  lt_trans (by norm_num) cofactorDiffPoly_betaRoot_gt

end Papers.arxiv_2608_13025
