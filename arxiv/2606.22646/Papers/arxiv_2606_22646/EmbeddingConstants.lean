module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. A. Garmanova, I. A. Sheipak, "On Sharp
   Estimates of Derivatives of Even Order", arXiv:2606.22646, https://arxiv.org/abs/2606.22646.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalZero.Calculus
public import PaperLib.Analysis.Sobolev.OneDimensionalZero.Constructor
public import PaperLib.Analysis.Sobolev.OneDimensionalZero.Ladder
public import Papers.arxiv_2606_22646.ExtremalSplines

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Pointwise and Global Sobolev Embedding Constants, Affine Scaling, and Spectral Formulation

Formalizes Section 1 and Section 6 (affine rescaling and spectral problem `\eqref{eq:krzad}`) of
T. A. Garmanova and I. A. Sheipak, *On Sharp Estimates of Derivatives of Even Order in Sobolev
Spaces* (`arXiv:2606.22646`) on the canonical zero-boundary Sobolev spaces
`TauCeti.Wkp0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 n`:

1. **Pointwise and global embedding constants (`\eqref{eq:ekstr}`, `\eqref{eq:const_emb}`)**:
   `sobolevPointConst`, `sobolevPointConstSq`, `sobolevEmbeddingConst`, `sobolevEmbeddingConstSq`,
   together with their `[0, 1]` and `[-1, 1]` specializations `pointConstUnit`, `pointConstSqUnit`,
   `embeddingConstUnit`, `embeddingConstSqUnit`, `pointConstIcc`, `pointConstSqIcc`,
   `embeddingConstIcc`, `embeddingConstSqIcc`.
2. **Reproducing-kernel optimality on `(0, 1)`**: exact identification of `pointConstSqUnit` with
   the squared top-derivative energy `‖T_n(G_{n,k,x})‖^2`, the reproducing evaluation
   `R_k(G_{n,k,x})(x)`, and the spline diagonal `extremalSplineDeriv n k k x x`; strict positivity
   on `(0, 1)`; endpoint vanishing at `0` and `1`; sharp pointwise and `C([0, 1])` embedding
   inequalities.
3. **Affine scaling (`[-1, 1]` vs `[0, 1]`) and reflection symmetry**:
   `A^2_{n,k,[-1,1]}(2x - 1) = 2^{2n - 2k - 1} A^2_{n,k,[0,1]}(x)`,
   `Λ^2_{n,k,[-1,1]} = 2^{2n - 2k - 1} Λ^2_{n,k,[0,1]}`, and
   `A^2_{n,k,[0,1]}(1 - x) = A^2_{n,k,[0,1]}(x)`.
4. **Weak spectral problem `\eqref{eq:krzad}`**: characterization of `(A^2_{n,k}(a))⁻¹` as the
   unique nonzero weak eigenvalue of `(-1)^n y^{(2n)} = λ (-1)^k y^{(k)}(a) δ^{(k)}(x - a)` on
   `W^{n,2}_0(0, 1)`, with one-dimensional eigenspace spanned by `extremalSobolev n k hk a ha`.

## Main declarations

* `Papers.arxiv_2606_22646.sobolevPointConst`,
  `Papers.arxiv_2606_22646.sobolevPointConstSq`,
  `Papers.arxiv_2606_22646.sobolevEmbeddingConst`,
  `Papers.arxiv_2606_22646.sobolevEmbeddingConstSq`,
  `Papers.arxiv_2606_22646.pointConstUnit`,
  `Papers.arxiv_2606_22646.pointConstSqUnit`,
  `Papers.arxiv_2606_22646.embeddingConstUnit`,
  `Papers.arxiv_2606_22646.embeddingConstSqUnit`,
  `Papers.arxiv_2606_22646.pointConstIcc`,
  `Papers.arxiv_2606_22646.pointConstSqIcc`,
  `Papers.arxiv_2606_22646.embeddingConstIcc`,
  `Papers.arxiv_2606_22646.embeddingConstSqIcc`.
* `Papers.arxiv_2606_22646.pointConstUnit_eq_norm_extremalSobolev`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_eq_extremalSplineDeriv`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_pos`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_zero`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_one`,
  `Papers.arxiv_2606_22646.abs_intervalDerivRepL_le_pointConstUnit`,
  `Papers.arxiv_2606_22646.norm_intervalDerivRepL_le_embeddingConstUnit`,
  `Papers.arxiv_2606_22646.embeddingConstUnit_eq_sSup_Icc`.
* `Papers.arxiv_2606_22646.pointConstSqIcc_two_mul_sub_one`,
  `Papers.arxiv_2606_22646.embeddingConstSqIcc_eq_two_pow_mul`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_one_sub`.
* `Papers.arxiv_2606_22646.IsWeakEigenpair`,
  `Papers.arxiv_2606_22646.isWeakEigenpair_extremalSobolev`,
  `Papers.arxiv_2606_22646.eigenvalue_eq_inv_pointConstSqUnit`.

## Source correspondence

* `glob_max_1-ENG.tex` (`arXiv:2606.22646`):
  - Section 1 (`\eqref{eq:ekstr}` line 119, `\eqref{eq:const_emb}` line 126):
    `sobolevPointConst`, `sobolevEmbeddingConst`, `pointConstUnit`, `embeddingConstUnit`.
  - Section 6 (lines 1114–1122, `\eqref{eq:krzad}`):
    `pointConstSqIcc_two_mul_sub_one`, `embeddingConstSqIcc_eq_two_pow_mul`,
    `IsWeakEigenpair`, `isWeakEigenpair_extremalSobolev`, `eigenvalue_eq_inv_pointConstSqUnit`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set intervalIntegral
open scoped ENNReal Nat Pointwise Topology

namespace Papers.arxiv_2606_22646

section Definitions

/-- Pointwise embedding constant `A_{n,k,[a,b]}(x)`:
`sup { |R_k(u)(x)| : u ∈ W^{n,2}_0(a, b), ‖T_n(u)‖_{L^2(a, b)} = 1 }`. -/
def sobolevPointConst {a b : ℝ} (hab : a < b) (n k : ℕ) (hk : k < n) (x : Set.Icc a b) : ℝ :=
  sSup {r : ℝ | ∃ u : TauCeti.Wkp0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 n,
    ‖TauCeti.Wkp0.intervalTopDerivL a b 2 n u‖ = 1 ∧
    r = |TauCeti.Wkp.intervalDerivRepL hab k hk
      (u : TauCeti.Wkp volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 n) x|}

/-- Squared pointwise embedding constant `A^2_{n,k,[a,b]}(x)`. -/
def sobolevPointConstSq {a b : ℝ} (hab : a < b) (n k : ℕ) (hk : k < n) (x : Set.Icc a b) : ℝ :=
  (sobolevPointConst hab n k hk x) ^ 2

/-- Global exact embedding constant `Λ_{n,k,[a,b]} = sup_{x ∈ [a, b]} A_{n,k,[a,b]}(x)`. -/
def sobolevEmbeddingConst {a b : ℝ} (hab : a < b) (n k : ℕ) (hk : k < n) : ℝ :=
  sSup (Set.range (sobolevPointConst hab n k hk))

/-- Squared global exact embedding constant `Λ^2_{n,k,[a,b]}`. -/
def sobolevEmbeddingConstSq {a b : ℝ} (hab : a < b) (n k : ℕ) (hk : k < n) : ℝ :=
  (sobolevEmbeddingConst hab n k hk) ^ 2

/-- Pointwise embedding constant `A_{n,k,[0,1]}(x)` extended continuously by endpoint clamping
outside `[0, 1]`. -/
def pointConstUnit (n k : ℕ) (hk : k < n) (x : ℝ) : ℝ :=
  sobolevPointConst (by norm_num : (0 : ℝ) < 1) n k hk (Set.projIcc 0 1 zero_le_one x)

/-- Squared pointwise embedding constant `A^2_{n,k,[0,1]}(x)`. -/
def pointConstSqUnit (n k : ℕ) (hk : k < n) (x : ℝ) : ℝ :=
  (pointConstUnit n k hk x) ^ 2

/-- Definitional expansion of `pointConstSqUnit`. -/
theorem pointConstSqUnit_def (n k : ℕ) (hk : k < n) (x : ℝ) :
    pointConstSqUnit n k hk x = (pointConstUnit n k hk x) ^ 2 := by rfl

/-- `pointConstSqUnit` is invariant under clamping to `[0, 1]`. -/
theorem pointConstSqUnit_projIcc (n k : ℕ) (hk : k < n) (x : ℝ) :
    pointConstSqUnit n k hk x =
      pointConstSqUnit n k hk (Set.projIcc (0 : ℝ) 1 zero_le_one x).1 := by
  simp only [pointConstSqUnit, pointConstUnit,
    Set.projIcc_of_mem zero_le_one (Set.projIcc (0 : ℝ) 1 zero_le_one x).2]

/-- Global exact embedding constant `Λ_{n,k,[0,1]}` on `[0, 1]`. -/
def embeddingConstUnit (n k : ℕ) (hk : k < n) : ℝ :=
  sobolevEmbeddingConst (by norm_num : (0 : ℝ) < 1) n k hk

/-- Squared global exact embedding constant `Λ^2_{n,k,[0,1]}` on `[0, 1]`. -/
def embeddingConstSqUnit (n k : ℕ) (hk : k < n) : ℝ :=
  (embeddingConstUnit n k hk) ^ 2

/-- Pointwise embedding constant `A_{n,k,[-1,1]}(x)` extended continuously by endpoint clamping
outside `[-1, 1]`. -/
def pointConstIcc (n k : ℕ) (hk : k < n) (x : ℝ) : ℝ :=
  sobolevPointConst (by norm_num : (-1 : ℝ) < 1) n k hk
    (Set.projIcc (-1) 1 (by norm_num) x)

/-- Squared pointwise embedding constant `A^2_{n,k,[-1,1]}(x)`. -/
def pointConstSqIcc (n k : ℕ) (hk : k < n) (x : ℝ) : ℝ :=
  (pointConstIcc n k hk x) ^ 2

/-- Global exact embedding constant `Λ_{n,k,[-1,1]}` on `[-1, 1]`. -/
def embeddingConstIcc (n k : ℕ) (hk : k < n) : ℝ :=
  sobolevEmbeddingConst (by norm_num : (-1 : ℝ) < 1) n k hk

/-- Squared global exact embedding constant `Λ^2_{n,k,[-1,1]}` on `[-1, 1]`. -/
def embeddingConstSqIcc (n k : ℕ) (hk : k < n) : ℝ :=
  (embeddingConstIcc n k hk) ^ 2

end Definitions

section L2CauchySchwarzAndOptimality

private lemma lp_norm_sq_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo a b))) :
    ‖f‖ ^ 2 = ∫ x in a..b, (f : ℝ → ℝ) x ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma lp_mul_intervalIntegrable {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Set.Ioo a b))) :
    IntervalIntegrable (fun x ↦ (f : ℝ → ℝ) x * (g : ℝ → ℝ) x) volume a b := by
  have hmul : IntegrableOn (fun x ↦ (f : ℝ → ℝ) x * (g : ℝ → ℝ) x) (Set.Ioo a b) volume :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hIoc : IntegrableOn (fun x ↦ (f : ℝ → ℝ) x * (g : ℝ → ℝ) x) (Set.Ioc a b) volume :=
    hmul.congr_set_ae Ioo_ae_eq_Ioc.symm
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hIoc

private lemma lp_norm_sub_smul_sq {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Set.Ioo a b))) (t : ℝ) :
    ‖f - t • g‖ ^ 2 =
      ‖f‖ ^ 2 - 2 * t * (∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x) + t ^ 2 * ‖g‖ ^ 2 := by
  rw [lp_norm_sq_eq_intervalIntegral hab (f - t • g),
    lp_norm_sq_eq_intervalIntegral hab f, lp_norm_sq_eq_intervalIntegral hab g]
  have hae : (fun x ↦ ((f - t • g : Lp ℝ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℝ) x ^ 2)
      =ᵐ[volume.restrict (Set.Ioo a b)]
      fun x ↦ (f : ℝ → ℝ) x ^ 2 - 2 * t * ((f : ℝ → ℝ) x * (g : ℝ → ℝ) x) +
        t ^ 2 * ((g : ℝ → ℝ) x ^ 2) := by
    filter_upwards [Lp.coeFn_sub f (t • g), Lp.coeFn_smul t g] with x hsub hsmul
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]; ring
  have hcongr : ∫ x in a..b,
        ((f - t • g : Lp ℝ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℝ) x ^ 2 =
      ∫ x in a..b, ((f : ℝ → ℝ) x ^ 2 - 2 * t * ((f : ℝ → ℝ) x * (g : ℝ → ℝ) x) +
        t ^ 2 * ((g : ℝ → ℝ) x ^ 2)) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_congr_ae hae
  have h1 : IntervalIntegrable (fun x ↦ (f : ℝ → ℝ) x ^ 2) volume a b := by
    simpa only [sq] using lp_mul_intervalIntegrable hab f f
  have h2 : IntervalIntegrable (fun x ↦ 2 * t * ((f : ℝ → ℝ) x * (g : ℝ → ℝ) x)) volume a b :=
    (lp_mul_intervalIntegrable hab f g).const_mul (2 * t)
  have h3 : IntervalIntegrable (fun x ↦ t ^ 2 * ((g : ℝ → ℝ) x ^ 2)) volume a b := by
    have hsq : (fun x ↦ t ^ 2 * ((g : ℝ → ℝ) x ^ 2)) =
        fun x ↦ t ^ 2 * ((g : ℝ → ℝ) x * (g : ℝ → ℝ) x) := funext fun x ↦ by ring
    rw [hsq]
    exact (lp_mul_intervalIntegrable hab g g).const_mul (t ^ 2)
  rw [hcongr, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma lp_abs_integral_mul_le {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Set.Ioo a b))) :
    |∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x| ≤ ‖f‖ * ‖g‖ := by
  by_cases hg : ‖g‖ = 0
  · have hg0 : g = 0 := norm_eq_zero.mp hg
    subst hg0
    have hzero : ∫ x in a..b,
        (f : ℝ → ℝ) x * ((0 : Lp ℝ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℝ) x = 0 := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo a b))] with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    rw [hzero, abs_zero, norm_zero, mul_zero]
  · have hgpos : 0 < ‖g‖ ^ 2 := pow_pos (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg)) 2
    set I := ∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x
    have h0 : 0 ≤ ‖f - (I / ‖g‖ ^ 2) • g‖ ^ 2 := sq_nonneg _
    rw [lp_norm_sub_smul_sq hab f g (I / ‖g‖ ^ 2)] at h0
    have hsq : I ^ 2 ≤ (‖f‖ * ‖g‖) ^ 2 := by
      have hcalc : ‖f‖ ^ 2 - 2 * (I / ‖g‖ ^ 2) * I + (I / ‖g‖ ^ 2) ^ 2 * ‖g‖ ^ 2 =
          (‖f‖ ^ 2 * ‖g‖ ^ 2 - I ^ 2) / ‖g‖ ^ 2 := by
        field_simp [ne_of_gt hgpos]; ring
      rw [hcalc] at h0
      have hnum : 0 ≤ ‖f‖ ^ 2 * ‖g‖ ^ 2 - I ^ 2 :=
        (div_nonneg_iff.mp h0).resolve_right (fun h ↦ not_lt.mpr h.2 hgpos) |>.1
      nlinarith
    exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg f) (norm_nonneg g))

private lemma iterate_derivative_X_sub_C_pow_self' (a : ℝ) :
    ∀ m : ℕ, derivative^[m] ((X - C a : ℝ[X]) ^ m) = C (m ! : ℝ)
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply, derivative_pow_succ, derivative_sub, derivative_X,
      derivative_C, sub_zero, mul_one, iterate_derivative_C_mul,
      iterate_derivative_X_sub_C_pow_self' a m, ← C_mul, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]

/-- The Sobolev lift `extremalSobolev n k hk a ha` is nonzero for every `k < n` and
`a ∈ (0, 1)`. -/
theorem extremalSobolev_ne_zero {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    extremalSobolev n k hk a ha ≠ 0 := by
  intro h0
  have heval : ∀ t ∈ Set.Ioo (0 : ℝ) 1, extremalSpline n k a t = 0 := fun t ht ↦ by
    have hrep := intervalDerivRepL_extremalSobolev (j := 0) hk (by omega) ha
      ⟨t, Ioo_subset_Icc_self ht⟩
    rw [h0] at hrep
    simpa only [Submodule.coe_zero, map_zero, ContinuousMap.zero_apply,
      extremalSplineDeriv_zero] using hrep.symm
  have hL0 : extremalSplineLeftPoly n k a = 0 := by
    refine eq_of_infinite_eval_eq _ 0 fun hfin ↦ ?_
    have hsub : Set.Ioo (0 : ℝ) a ⊆
        {x : ℝ | (extremalSplineLeftPoly n k a).eval x = (0 : ℝ[X]).eval x} :=
      fun x hx ↦ by
        have h := heval x ⟨hx.1, hx.2.trans ha.2⟩
        simp only [extremalSpline_def, hx.2.le, ↓reduceIte] at h
        simpa [eval_zero] using h
    exact (Set.Ioo_infinite ha.1) (hfin.subset hsub)
  have hR0 : extremalSplineRightPoly n k a = 0 := by
    refine eq_of_infinite_eval_eq _ 0 fun hfin ↦ ?_
    have hsub : Set.Ioo a (1 : ℝ) ⊆
        {x : ℝ | (extremalSplineRightPoly n k a).eval x = (0 : ℝ[X]).eval x} :=
      fun x hx ↦ by
        have h := heval x ⟨ha.1.trans hx.1, hx.2⟩
        simp only [extremalSpline_def, not_le.mpr hx.1, ↓reduceIte] at h
        simpa [eval_zero] using h
    exact (Set.Ioo_infinite ha.2) (hfin.subset hsub)
  have hsub := extremalSplineRightPoly_sub_leftPoly hk a
  rw [hR0, hL0, sub_self] at hsub
  have hev := congrArg (fun p : ℝ[X] ↦ (derivative^[2 * n - 1 - k] p).eval a) hsub
  have hder0 : derivative^[2 * n - 1 - k] (0 : ℝ[X]) = 0 :=
    Function.iterate_fixed (map_zero derivative) _
  rw [hder0, eval_zero, iterate_derivative_C_mul, iterate_derivative_X_sub_C_pow_self', eval_mul,
    eval_C, eval_C, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (2 * n - 1 - k).factorial_ne_zero)]
    at hev
  exact pow_ne_zero (n - k) (by norm_num : (-1 : ℝ) ≠ 0) hev.symm

/-- Strict positivity of the top-derivative `L^2(0, 1)` norm of `extremalSobolev`. -/
theorem norm_intervalTopDerivL_extremalSobolev_pos {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (extremalSobolev n k hk a ha)‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ extremalSobolev_ne_zero hk ha ?_
  exact (TauCeti.Wkp0.intervalTopDerivL_eq_zero_iff (by norm_num : (0 : ℝ) < 1) _).mp h0

/-- **Pointwise reproducing-kernel bound**: for `k < n`, `a ∈ (0, 1)`, and every
`u ∈ W^{n,2}_0(0, 1)`,
`|R_k(u)(a)| ≤ ‖T_n(G_{n,k,a})‖_{L^2(0, 1)} * ‖T_n(u)‖_{L^2(0, 1)}`. -/
theorem abs_intervalDerivRepL_le_norm_extremalSobolev {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (u : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) :
    |TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
        (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
        ⟨a, Ioo_subset_Icc_self ha⟩| ≤
      ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (extremalSobolev n k hk a ha)‖ *
        ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u‖ := by
  rw [← integral_intervalTopDerivL_mul_extremalSobolev_eq hk ha u, mul_comm]
  exact lp_abs_integral_mul_le zero_le_one
    (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u)
    (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (extremalSobolev n k hk a ha))

/-- **Exact identification of `pointConstUnit` on `(0, 1)`**:
`A_{n,k,[0,1]}(a) = ‖T_n(G_{n,k,a})‖_{L^2(0, 1)}`. -/
theorem pointConstUnit_eq_norm_extremalSobolev {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    pointConstUnit n k hk a =
      ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (extremalSobolev n k hk a ha)‖ := by
  have hpos := norm_intervalTopDerivL_extremalSobolev_pos hk ha
  set G := extremalSobolev n k hk a ha
  set c := ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G‖
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one a = ⟨a, Ioo_subset_Icc_self ha⟩ :=
    Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ha)
  rw [pointConstUnit, hproj, sobolevPointConst]
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · refine ⟨|TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
          ((c⁻¹ • G : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) :
            TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
          ⟨a, Ioo_subset_Icc_self ha⟩|,
        c⁻¹ • G, ?_, rfl⟩
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    · rintro r ⟨u, hu1, rfl⟩
      have hle := abs_intervalDerivRepL_le_norm_extremalSobolev hk ha u
      rwa [hu1, mul_one] at hle
  · refine le_csSup ?_ ?_
    · refine ⟨c, ?_⟩
      rintro r ⟨u, hu1, rfl⟩
      have hle := abs_intervalDerivRepL_le_norm_extremalSobolev hk ha u
      rwa [hu1, mul_one] at hle
    · refine ⟨c⁻¹ • G, ?_, ?_⟩
      · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      · rw [Submodule.coe_smul, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
          ← norm_intervalTopDerivL_extremalSobolev_sq_eq hk ha,
          abs_mul, abs_of_pos (inv_pos.mpr hpos), abs_of_nonneg (sq_nonneg c)]
        field_simp [hpos.ne']

/-- Exact squared pointwise constant `A^2_{n,k,[0,1]}(a) = ‖T_n(G_{n,k,a})‖^2` on `(0, 1)`. -/
theorem pointConstSqUnit_eq_norm_extremalSobolev_sq {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    pointConstSqUnit n k hk a =
      ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (extremalSobolev n k hk a ha)‖ ^ 2 := by
  rw [pointConstSqUnit, pointConstUnit_eq_norm_extremalSobolev hk ha]

/-- Exact diagonal spline formula `A^2_{n,k,[0,1]}(a) = g_{n,k}^{(k)}(a, a)` on `(0, 1)`. -/
theorem pointConstSqUnit_eq_extremalSplineDeriv {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    pointConstSqUnit n k hk a = extremalSplineDeriv n k k a a := by
  rw [pointConstSqUnit_eq_norm_extremalSobolev_sq hk ha,
    norm_intervalTopDerivL_extremalSobolev_sq_eq hk ha,
    intervalDerivRepL_extremalSobolev hk hk ha]

/-- Strict positivity `0 < A^2_{n,k,[0,1]}(a)` for every `k < n` and `a ∈ (0, 1)`. -/
theorem pointConstSqUnit_pos {n k : ℕ} (hk : k < n) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    0 < pointConstSqUnit n k hk a := by
  rw [pointConstSqUnit_eq_norm_extremalSobolev_sq hk ha]
  exact pow_pos (norm_intervalTopDerivL_extremalSobolev_pos hk ha) 2

/-- Endpoint vanishing `A_{n,k,[0,1]}(0) = 0`. -/
theorem pointConstUnit_zero {n k : ℕ} (hk : k < n) : pointConstUnit n k hk 0 = 0 := by
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = ⟨0, left_mem_Icc.2 zero_le_one⟩ :=
    Set.projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)
  rw [pointConstUnit, hproj, sobolevPointConst]
  have hS : {r : ℝ | ∃ u : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n,
      ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u‖ = 1 ∧
      r = |TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
        (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
        ⟨0, left_mem_Icc.2 zero_le_one⟩|} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, -, rfl⟩
      rw [TauCeti.Wkp0.intervalDerivRepL_left_eq_zero, abs_zero]
    · rintro rfl
      have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
      set G := extremalSobolev n k hk (1 / 2) hhalf
      have hpos := norm_intervalTopDerivL_extremalSobolev_pos hk hhalf
      refine ⟨‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G‖⁻¹ • G, ?_, ?_⟩
      · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      · rw [TauCeti.Wkp0.intervalDerivRepL_left_eq_zero, abs_zero]
  rw [hS, csSup_singleton]

/-- Endpoint vanishing `A_{n,k,[0,1]}(1) = 0`. -/
theorem pointConstUnit_one {n k : ℕ} (hk : k < n) : pointConstUnit n k hk 1 = 0 := by
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = ⟨1, right_mem_Icc.2 zero_le_one⟩ :=
    Set.projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)
  rw [pointConstUnit, hproj, sobolevPointConst]
  have hS : {r : ℝ | ∃ u : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n,
      ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u‖ = 1 ∧
      r = |TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
        (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
        ⟨1, right_mem_Icc.2 zero_le_one⟩|} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, -, rfl⟩
      rw [TauCeti.Wkp0.intervalDerivRepL_right_eq_zero, abs_zero]
    · rintro rfl
      have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
      set G := extremalSobolev n k hk (1 / 2) hhalf
      have hpos := norm_intervalTopDerivL_extremalSobolev_pos hk hhalf
      refine ⟨‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G‖⁻¹ • G, ?_, ?_⟩
      · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      · rw [TauCeti.Wkp0.intervalDerivRepL_right_eq_zero, abs_zero]
  rw [hS, csSup_singleton]

/-- Endpoint vanishing `A^2_{n,k,[0,1]}(0) = 0`. -/
@[simp]
theorem pointConstSqUnit_zero {n k : ℕ} (hk : k < n) : pointConstSqUnit n k hk 0 = 0 := by
  rw [pointConstSqUnit, pointConstUnit_zero, sq, zero_mul]

/-- Endpoint vanishing `A^2_{n,k,[0,1]}(1) = 0`. -/
@[simp]
theorem pointConstSqUnit_one {n k : ℕ} (hk : k < n) : pointConstSqUnit n k hk 1 = 0 := by
  rw [pointConstSqUnit, pointConstUnit_one, sq, zero_mul]

/-- Nonnegativity of `pointConstUnit`. -/
theorem pointConstUnit_nonneg {n k : ℕ} (hk : k < n) (x : ℝ) : 0 ≤ pointConstUnit n k hk x := by
  have heq : pointConstUnit n k hk x =
      pointConstUnit n k hk (Set.projIcc (0 : ℝ) 1 zero_le_one x).1 := by
    simp only [pointConstUnit, Set.projIcc_of_mem zero_le_one (Set.projIcc 0 1 zero_le_one x).2]
  rw [heq]
  set t := Set.projIcc (0 : ℝ) 1 zero_le_one x
  rcases eq_or_lt_of_le t.2.1 with h0 | hpos0
  · rw [← h0, pointConstUnit_zero]
  · rcases eq_or_lt_of_le t.2.2 with h1 | hlt1
    · rw [h1, pointConstUnit_one]
    · rw [pointConstUnit_eq_norm_extremalSobolev hk ⟨hpos0, hlt1⟩]
      exact norm_nonneg _

/-- **Sharp pointwise derivative estimate on `[0, 1]`**:
for every `u ∈ W^{n,2}_0(0, 1)` and `t ∈ [0, 1]`,
`|R_k(u)(t)| ≤ A_{n,k,[0,1]}(t) * ‖T_n(u)‖_{L^2(0, 1)}`. -/
theorem abs_intervalDerivRepL_le_pointConstUnit {n k : ℕ} (hk : k < n)
    (u : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) (t : Set.Icc (0 : ℝ) 1) :
    |TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
        (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) t| ≤
      pointConstUnit n k hk t.1 * ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u‖ := by
  rcases eq_or_lt_of_le t.2.1 with h0 | hpos0
  · have ht0 : t = ⟨0, left_mem_Icc.2 zero_le_one⟩ := Subtype.ext h0.symm
    subst ht0
    rw [TauCeti.Wkp0.intervalDerivRepL_left_eq_zero, abs_zero, pointConstUnit_zero, zero_mul]
  · rcases eq_or_lt_of_le t.2.2 with h1 | hlt1
    · have ht1 : t = ⟨1, right_mem_Icc.2 zero_le_one⟩ := Subtype.ext h1
      subst ht1
      rw [TauCeti.Wkp0.intervalDerivRepL_right_eq_zero, abs_zero, pointConstUnit_one, zero_mul]
    · have hIoo : t.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpos0, hlt1⟩
      rw [pointConstUnit_eq_norm_extremalSobolev hk hIoo]
      exact abs_intervalDerivRepL_le_norm_extremalSobolev hk hIoo u

/-- Polynomial representation of the diagonal spline evaluation `(derivative^[k] L_{n,k}(a))(a)`
for `a ∈ (0, 1)`. -/
private lemma pointConstSqUnit_eq_leftPoly_deriv_eval {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    pointConstSqUnit n k hk a = (derivative^[k] (extremalSplineLeftPoly n k a)).eval a := by
  rw [pointConstSqUnit_eq_extremalSplineDeriv hk ha, extremalSplineDeriv_def]
  simp only [le_refl, ↓reduceIte]

private lemma iterate_derivative_comp_one_sub_X (P : ℝ[X]) :
    ∀ m : ℕ, derivative^[m] (P.comp (1 - X)) = C ((-1 : ℝ) ^ m) * (derivative^[m] P).comp (1 - X)
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_comp_one_sub_X P m,
      derivative_C_mul, derivative_comp, derivative_sub, derivative_one, derivative_X, zero_sub,
      show derivative (derivative^[m] P) = derivative^[m + 1] P from
        (Function.iterate_succ_apply' derivative m P).symm,
      pow_succ, C_mul, map_neg, C_1]
    ring

/-- **Reflection symmetry of `A^2_{n,k,[0,1]}`** about `x = 1 / 2`:
`A^2_{n,k,[0,1]}(1 - x) = A^2_{n,k,[0,1]}(x)` for all `x ∈ [0, 1]`. -/
theorem pointConstSqUnit_one_sub {n k : ℕ} (hk : k < n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pointConstSqUnit n k hk (1 - x) = pointConstSqUnit n k hk x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · rw [sub_zero, pointConstSqUnit_one, pointConstSqUnit_zero]
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [sub_self, pointConstSqUnit_zero, pointConstSqUnit_one]
    · have hIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpos, hlt⟩
      have h1Ioo : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [pointConstSqUnit_eq_leftPoly_deriv_eval hk hIoo,
        pointConstSqUnit_eq_leftPoly_deriv_eval hk h1Ioo]
      have hcomp := congrArg (fun p : ℝ[X] ↦ (derivative^[k] p).eval (1 - x))
        (by simpa only [sub_sub_cancel] using extremalSplineLeftPoly_eq_comp hk (1 - x))
      rw [iterate_derivative_C_mul, iterate_derivative_comp_one_sub_X, eval_mul, eval_C, eval_mul,
        eval_C, eval_comp, eval_sub, eval_one, eval_X, sub_sub_cancel, ← mul_assoc, ← pow_add,
        ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hcomp
      have hcont := congrArg (fun p : ℝ[X] ↦ (derivative^[k] p).eval x)
        (extremalSplineRightPoly_sub_leftPoly hk x)
      rw [iterate_map_sub, eval_sub, iterate_derivative_C_mul, eval_mul, eval_C] at hcont
      obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * n - 1 - k = k + (m + 1) := ⟨2 * n - 2 - 2 * k, by omega⟩
      rw [hm] at hcont
      rcases pow_sub_dvd_iterate_derivative_pow (X - C x : ℝ[X]) (k + (m + 1)) k with ⟨q, hq⟩
      rw [Nat.add_sub_cancel_left] at hq
      have hz : (derivative^[k] ((X - C x : ℝ[X]) ^ (k + (m + 1)))).eval x = 0 := by
        rw [hq, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
          zero_pow (Nat.succ_ne_zero m), zero_mul]
      rw [hz, mul_zero, sub_eq_zero] at hcont
      exact hcomp.trans hcont

/-- Global boundedness of `pointConstUnit` on `[0, 1]`. -/
theorem bddAbove_range_sobolevPointConst_unit {n k : ℕ} (hk : k < n) :
    BddAbove (Set.range (sobolevPointConst (by norm_num : (0 : ℝ) < 1) n k hk)) := by
  let C := ‖TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) k hk‖ *
      (1 + ((1 : ℝ) - 0)) ^ n
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  change sobolevPointConst (by norm_num : (0 : ℝ) < 1) n k hk t ≤ C
  have ht : sobolevPointConst (by norm_num : (0 : ℝ) < 1) n k hk t =
      pointConstUnit n k hk t.1 := by
    simp only [pointConstUnit, Set.projIcc_of_mem zero_le_one t.2]
  rw [ht]
  rcases eq_or_lt_of_le t.2.1 with h0 | hpos0
  · rw [← h0, pointConstUnit_zero]
    positivity
  · rcases eq_or_lt_of_le t.2.2 with h1 | hlt1
    · rw [h1, pointConstUnit_one]
      positivity
    · have hIoo : t.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpos0, hlt1⟩
      set G := extremalSobolev n k hk t.1 hIoo
      have hpos := norm_intervalTopDerivL_extremalSobolev_pos hk hIoo
      have hrep := norm_intervalTopDerivL_extremalSobolev_sq_eq hk hIoo
      have hbound : |TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
          (G : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) t| ≤
          C * ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G‖ := by
        have h1 : |TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
            (G : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) t| ≤
            ‖TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
              (G : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)‖ := by
          simpa only [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm
              (TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
                (G : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)) t
        have h2 : ‖TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
            (G : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)‖ ≤
            ‖TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n) k hk‖ *
              ‖(G : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have h3 : ‖(G : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)‖ ≤
            (1 + ((1 : ℝ) - 0)) ^ n * ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G‖ := by
          simpa only [Submodule.norm_coe] using
            TauCeti.Wkp0.norm_le_pow_mul_norm_intervalTopDerivL
              (by norm_num : (0 : ℝ) < 1) (p := 2) n G
        have h4 : ‖TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) (p := 2) (n := n)
            k hk‖ * ‖(G : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)‖ ≤
            C * ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G‖ := by
          dsimp only [C]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        exact h1.trans (h2.trans h4)
      rw [pointConstUnit_eq_norm_extremalSobolev hk hIoo]
      have ht_eq : t = ⟨t.1, Ioo_subset_Icc_self hIoo⟩ := Subtype.ext rfl
      rw [ht_eq, ← hrep, abs_of_nonneg (sq_nonneg _), sq] at hbound
      exact le_of_mul_le_mul_right hbound hpos

/-- Nonnegativity of `embeddingConstUnit`. -/
theorem embeddingConstUnit_nonneg {n k : ℕ} (hk : k < n) : 0 ≤ embeddingConstUnit n k hk := by
  have h0 : (0 : ℝ) ≤ pointConstUnit n k hk 0 := (pointConstUnit_zero hk).ge
  refine h0.trans ?_
  have hmem : pointConstUnit n k hk 0 ∈
      Set.range (sobolevPointConst (by norm_num : (0 : ℝ) < 1) n k hk) :=
    ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, by simp [pointConstUnit]⟩
  exact le_csSup (bddAbove_range_sobolevPointConst_unit hk) hmem

/-- `pointConstUnit n k hk x ≤ embeddingConstUnit n k hk` for every `x ∈ [0, 1]`. -/
theorem pointConstUnit_le_embeddingConstUnit {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pointConstUnit n k hk x ≤ embeddingConstUnit n k hk :=
  le_csSup (bddAbove_range_sobolevPointConst_unit hk)
    ⟨⟨x, hx⟩, by simp only [pointConstUnit, Set.projIcc_of_mem zero_le_one hx]⟩

/-- `pointConstSqUnit n k hk x ≤ embeddingConstSqUnit n k hk` for every `x ∈ [0, 1]`. -/
theorem pointConstSqUnit_le_embeddingConstSqUnit {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pointConstSqUnit n k hk x ≤ embeddingConstSqUnit n k hk :=
  pow_le_pow_left₀ (pointConstUnit_nonneg hk x) (pointConstUnit_le_embeddingConstUnit hk hx) 2

/-- **Global embedding constant formula**:
`Λ_{n,k,[0,1]} = sup_{x ∈ [0, 1]} A_{n,k,[0,1]}(x)`. -/
theorem embeddingConstUnit_eq_sSup_Icc {n k : ℕ} (hk : k < n) :
    embeddingConstUnit n k hk = sSup (pointConstUnit n k hk '' Set.Icc (0 : ℝ) 1) := by
  rw [embeddingConstUnit, sobolevEmbeddingConst]
  congr 1
  ext r
  simp only [Set.mem_range, Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp [pointConstUnit, Set.projIcc_of_mem zero_le_one hx]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp [pointConstUnit, Set.projIcc_of_mem zero_le_one hx]⟩

/-- **Sharp `W^{n,2}_0(0, 1) ↪ W^{k,∞}_0(0, 1)` embedding inequality**:
`‖R_k(u)‖_{C([0, 1])} ≤ Λ_{n,k,[0,1]} * ‖T_n(u)‖_{L^2(0, 1)}` for all `u ∈ W^{n,2}_0(0, 1)`. -/
theorem norm_intervalDerivRepL_le_embeddingConstUnit {n k : ℕ} (hk : k < n)
    (u : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) :
    ‖TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
        (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)‖ ≤
      embeddingConstUnit n k hk * ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (embeddingConstUnit_nonneg hk) (norm_nonneg _))]
  intro t
  rw [Real.norm_eq_abs]
  exact (abs_intervalDerivRepL_le_pointConstUnit hk u t).trans
    (mul_le_mul_of_nonneg_right (pointConstUnit_le_embeddingConstUnit hk t.2) (norm_nonneg _))

/-- If `x* ∈ [0, 1]` maximizes `A^2_{n,k,[0,1]}` on `[0, 1]`, then
`Λ^2_{n,k,[0,1]} = A^2_{n,k,[0,1]}(x*)`. -/
theorem embeddingConstSqUnit_eq_of_isMaxOn {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ y ∈ Set.Icc (0 : ℝ) 1, pointConstSqUnit n k hk y ≤ pointConstSqUnit n k hk x) :
    embeddingConstSqUnit n k hk = pointConstSqUnit n k hk x := by
  have hle : embeddingConstUnit n k hk ≤ pointConstUnit n k hk x := by
    rw [embeddingConstUnit_eq_sSup_Icc]
    refine csSup_le (Set.Nonempty.image _ ⟨x, hx⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hsq := hmax y hy
    rw [pointConstSqUnit, pointConstSqUnit] at hsq
    nlinarith [pointConstUnit_nonneg hk x, pointConstUnit_nonneg hk y]
  exact le_antisymm (pow_le_pow_left₀ (embeddingConstUnit_nonneg hk) hle 2)
    (pointConstSqUnit_le_embeddingConstSqUnit hk hx)

end L2CauchySchwarzAndOptimality

section AffineScalingIcc

private lemma sobolevPointConst_affine_scale {a₁ b₁ a₂ b₂ α β : ℝ} (hα : 0 < α)
    (ha : α * a₁ + β = a₂) (hb : α * b₁ + β = b₂) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    {n k : ℕ} (hk : k < n) (t : Set.Icc a₁ b₁) :
    sobolevPointConst hab₂ n k hk ⟨α * t.1 + β, by constructor <;> nlinarith [t.2.1, t.2.2]⟩ =
      Real.sqrt (α ^ (2 * n - 2 * k - 1)) * sobolevPointConst hab₁ n k hk t := by
  let t₂ : Set.Icc a₂ b₂ := ⟨α * t.1 + β, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
  have ha' : α⁻¹ * a₂ + (-(α⁻¹ * β)) = a₁ := by
    rw [← ha]; field_simp [hα.ne']; ring
  have hb' : α⁻¹ * b₂ + (-(α⁻¹ * β)) = b₁ := by
    rw [← hb]; field_simp [hα.ne']; ring
  set S₁ := {r : ℝ | ∃ u : TauCeti.Wkp0 volume ⟨Set.Ioo a₁ b₁, isOpen_Ioo⟩ 2 n,
    ‖TauCeti.Wkp0.intervalTopDerivL a₁ b₁ 2 n u‖ = 1 ∧
    r = |TauCeti.Wkp.intervalDerivRepL hab₁ k hk
      (u : TauCeti.Wkp volume ⟨Set.Ioo a₁ b₁, isOpen_Ioo⟩ 2 n) t|}
  set S₂ := {r : ℝ | ∃ u : TauCeti.Wkp0 volume ⟨Set.Ioo a₂ b₂, isOpen_Ioo⟩ 2 n,
    ‖TauCeti.Wkp0.intervalTopDerivL a₂ b₂ 2 n u‖ = 1 ∧
    r = |TauCeti.Wkp.intervalDerivRepL hab₂ k hk
      (u : TauCeti.Wkp volume ⟨Set.Ioo a₂ b₂, isOpen_Ioo⟩ 2 n) t₂|}
  set c := Real.sqrt (α ^ (2 * n - 2 * k - 1))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (pow_pos hα _)
  have hsqrt_pow : Real.sqrt (α ^ (2 * n - 1)) = α ^ k * c := by
    have hpow : α ^ (2 * n - 1) = (α ^ k) ^ 2 * α ^ (2 * n - 2 * k - 1) := by
      rw [← pow_mul, ← pow_add, show k * 2 + (2 * n - 2 * k - 1) = 2 * n - 1 by omega]
    rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hα.le k)]
  have hS : S₂ = (c * ·) '' S₁ := by
    ext r
    simp only [S₁, S₂, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨u, hu1, rfl⟩
      let v := (Real.sqrt (α ^ (2 * n - 1)))⁻¹ • TauCeti.Wkp0.affineCompL hα ha hb 2 n u
      have hv_norm : ‖TauCeti.Wkp0.intervalTopDerivL a₁ b₁ 2 n v‖ = 1 := by
        have hsq := TauCeti.Wkp0.norm_intervalTopDerivL_affineCompL_sq hα ha hb (by omega) u
        rw [hu1, one_pow, mul_one] at hsq
        have hpos : 0 < Real.sqrt (α ^ (2 * n - 1)) := Real.sqrt_pos.mpr (pow_pos hα _)
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
        have hnormA : ‖TauCeti.Wkp0.intervalTopDerivL a₁ b₁ 2 n
            (TauCeti.Wkp0.affineCompL hα ha hb 2 n u)‖ = Real.sqrt (α ^ (2 * n - 1)) := by
          rw [← Real.sqrt_sq (norm_nonneg _), hsq]
        rw [hnormA, inv_mul_cancel₀ hpos.ne']
      refine ⟨|TauCeti.Wkp.intervalDerivRepL hab₁ k hk
          (v : TauCeti.Wkp volume ⟨Set.Ioo a₁ b₁, isOpen_Ioo⟩ 2 n) t|,
        ⟨v, hv_norm, rfl⟩, ?_⟩
      rw [Submodule.coe_smul, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
        TauCeti.Wkp0.intervalDerivRepL_affineCompL hα ha hb hab₁ hab₂ k hk u t,
        abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (pow_pos hα _))),
        abs_of_pos (pow_pos hα k), hsqrt_pow]
      field_simp [hc_pos.ne', (pow_pos hα k).ne']
      rfl
    · rintro ⟨s, ⟨v, hv1, rfl⟩, rfl⟩
      let u := (Real.sqrt (α⁻¹ ^ (2 * n - 1)))⁻¹ • TauCeti.Wkp0.affineCompL hα_inv ha' hb' 2 n v
      have hu_norm : ‖TauCeti.Wkp0.intervalTopDerivL a₂ b₂ 2 n u‖ = 1 := by
        have hsq := TauCeti.Wkp0.norm_intervalTopDerivL_affineCompL_sq hα_inv ha' hb' (by omega) v
        rw [hv1, one_pow, mul_one] at hsq
        have hpos : 0 < Real.sqrt (α⁻¹ ^ (2 * n - 1)) := Real.sqrt_pos.mpr (pow_pos hα_inv _)
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
        have hnormA : ‖TauCeti.Wkp0.intervalTopDerivL a₂ b₂ 2 n
            (TauCeti.Wkp0.affineCompL hα_inv ha' hb' 2 n v)‖ = Real.sqrt (α⁻¹ ^ (2 * n - 1)) := by
          rw [← Real.sqrt_sq (norm_nonneg _), hsq]
        rw [hnormA, inv_mul_cancel₀ hpos.ne']
      refine ⟨u, hu_norm, ?_⟩
      have ht_back : (⟨α⁻¹ * t₂.1 + (-(α⁻¹ * β)),
          by constructor <;> nlinarith [t₂.2.1, t₂.2.2]⟩ : Set.Icc a₁ b₁) = t := by
        apply Subtype.ext
        dsimp only [t₂]
        field_simp [hα.ne']; ring
      have hrep := TauCeti.Wkp0.intervalDerivRepL_affineCompL hα_inv ha' hb' hab₂ hab₁ k hk v t₂
      rw [ht_back] at hrep
      rw [Submodule.coe_smul, map_smul, ContinuousMap.smul_apply, smul_eq_mul, hrep,
        abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (pow_pos hα_inv _))),
        abs_of_pos (pow_pos hα_inv k)]
      have hinv_sqrt : (Real.sqrt (α⁻¹ ^ (2 * n - 1)))⁻¹ * α⁻¹ ^ k = c := by
        rw [inv_pow, Real.sqrt_inv, inv_inv, hsqrt_pow, inv_pow]
        field_simp [(pow_pos hα k).ne']
      rw [← mul_assoc, hinv_sqrt]
  rw [sobolevPointConst, sobolevPointConst]
  change sSup S₂ = c * sSup S₁
  have hsmul : (c * ·) '' S₁ = c • S₁ := by ext z; simp [Set.mem_smul_set]
  rw [hS, hsmul, Real.sSup_smul_of_nonneg hc_pos.le, smul_eq_mul]

/-- **Affine scaling between `[-1, 1]` and `[0, 1]`**:
`A^2_{n,k,[-1,1]}(2x - 1) = 2^{2n - 2k - 1} A^2_{n,k,[0,1]}(x)` for `x ∈ [0, 1]`. -/
theorem pointConstSqIcc_two_mul_sub_one {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pointConstSqIcc n k hk (2 * x - 1) = 2 ^ (2 * n - 2 * k - 1) * pointConstSqUnit n k hk x := by
  have hx2 : 2 * x - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsc := sobolevPointConst_affine_scale (a₁ := 0) (b₁ := 1) (a₂ := -1) (b₂ := 1)
    (α := 2) (β := -1) two_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
    ⟨x, hx⟩
  have hL : pointConstIcc n k hk (2 * x - 1) =
      sobolevPointConst (by norm_num : (-1 : ℝ) < 1) n k hk
        ⟨2 * x + (-1), by constructor <;> linarith [hx.1, hx.2]⟩ := by
    simp only [pointConstIcc, Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hx2]
    congr 1
  have hR : pointConstUnit n k hk x =
      sobolevPointConst (by norm_num : (0 : ℝ) < 1) n k hk ⟨x, hx⟩ := by
    simp only [pointConstUnit, Set.projIcc_of_mem zero_le_one hx]
  rw [pointConstSqIcc, pointConstSqUnit, hL, hsc, ← hR, mul_pow,
    Real.sq_sqrt (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]

/-- **Global embedding-constant scaling between `[-1, 1]` and `[0, 1]`**:
`Λ^2_{n,k,[-1,1]} = 2^{2n - 2k - 1} Λ^2_{n,k,[0,1]}`. -/
theorem embeddingConstSqIcc_eq_two_pow_mul {n k : ℕ} (hk : k < n) :
    embeddingConstSqIcc n k hk = 2 ^ (2 * n - 2 * k - 1) * embeddingConstSqUnit n k hk := by
  set c := Real.sqrt ((2 : ℝ) ^ (2 * n - 2 * k - 1))
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hrange : Set.range (sobolevPointConst (by norm_num : (-1 : ℝ) < 1) n k hk) =
      (c * ·) '' Set.range (sobolevPointConst (by norm_num : (0 : ℝ) < 1) n k hk) := by
    ext r
    simp only [Set.mem_range, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hx : (y + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      refine ⟨sobolevPointConst (by norm_num : (0 : ℝ) < 1) n k hk ⟨(y + 1) / 2, hx⟩,
        ⟨(y + 1) / 2, hx, rfl⟩, ?_⟩
      have hsc := sobolevPointConst_affine_scale (a₁ := 0) (b₁ := 1) (a₂ := -1) (b₂ := 1)
        (α := 2) (β := -1) two_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
        ⟨(y + 1) / 2, hx⟩
      rw [← hsc]
      congr 1; apply Subtype.ext; ring
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hy : 2 * x - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨2 * x - 1, hy, ?_⟩
      have hsc := sobolevPointConst_affine_scale (a₁ := 0) (b₁ := 1) (a₂ := -1) (b₂ := 1)
        (α := 2) (β := -1) two_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
        ⟨x, hx⟩
      rw [← hsc]
      congr 1
  have hlin : embeddingConstIcc n k hk = c * embeddingConstUnit n k hk := by
    rw [embeddingConstIcc, sobolevEmbeddingConst, embeddingConstUnit, sobolevEmbeddingConst,
      hrange]
    have hsmul : (c * ·) '' Set.range (sobolevPointConst (by norm_num : (0 : ℝ) < 1) n k hk) =
        c • Set.range (sobolevPointConst (by norm_num : (0 : ℝ) < 1) n k hk) := by
      ext z; simp [Set.mem_smul_set]
    rw [hsmul, Real.sSup_smul_of_nonneg hc_nonneg, smul_eq_mul]
  rw [embeddingConstSqIcc, embeddingConstSqUnit, hlin, mul_pow,
    Real.sq_sqrt (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]

end AffineScalingIcc

section WeakSpectralProblem

/-- Weak formulation of the singular boundary-value spectral problem on `W^{n,2}_0(0, 1)`:
`(-1)^n y^{(2n)} = λ (-1)^k y^{(k)}(a) δ^{(k)}(x - a)` with `y^{(j)}(0) = y^{(j)}(1) = 0` for
`j < n`, stated via the bilinear form `∫₀¹ T_n(u) T_n(y) = λ R_k(y)(a) R_k(u)(a)`. -/
def IsWeakEigenpair (n k : ℕ) (hk : k < n) (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (lam : ℝ) (y : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) : Prop :=
  y ≠ 0 ∧ ∀ u : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n,
    ∫ x in (0 : ℝ)..1,
      (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n u : ℝ → ℝ) x *
        (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n y : ℝ → ℝ) x =
      lam *
        TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
          (y : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
          ⟨a, Ioo_subset_Icc_self ha⟩ *
        TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
          (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
          ⟨a, Ioo_subset_Icc_self ha⟩

/-- The extremal spline `extremalSobolev n k hk a ha` is a weak eigenfunction with eigenvalue
`λ = (A^2_{n,k,[0,1]}(a))⁻¹`. -/
theorem isWeakEigenpair_extremalSobolev {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsWeakEigenpair n k hk a ha (pointConstSqUnit n k hk a)⁻¹ (extremalSobolev n k hk a ha) := by
  refine ⟨extremalSobolev_ne_zero hk ha, fun u ↦ ?_⟩
  have hpos := pointConstSqUnit_pos hk ha
  rw [integral_intervalTopDerivL_mul_extremalSobolev_eq hk ha u,
    ← norm_intervalTopDerivL_extremalSobolev_sq_eq hk ha,
    ← pointConstSqUnit_eq_norm_extremalSobolev_sq hk ha,
    inv_mul_cancel₀ hpos.ne', one_mul]

/-- Every weak eigenpair `(λ, y)` with `R_k(y)(a) ≠ 0` has eigenvalue
`λ = (A^2_{n,k,[0,1]}(a))⁻¹`, and `y` is a scalar multiple of `extremalSobolev n k hk a ha`. -/
theorem eigenvalue_eq_inv_pointConstSqUnit {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ}
    {y : TauCeti.Wkp0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n}
    (heig : IsWeakEigenpair n k hk a ha lam y)
    (hne : TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
      (y : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
      ⟨a, Ioo_subset_Icc_self ha⟩ ≠ 0) :
    lam = (pointConstSqUnit n k hk a)⁻¹ ∧
      ∃ c : ℝ, y = c • extremalSobolev n k hk a ha := by
  set G := extremalSobolev n k hk a ha
  set r := TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
    (y : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n) ⟨a, Ioo_subset_Icc_self ha⟩
  have hGrep : TauCeti.Wkp.intervalDerivRepL (by norm_num : (0 : ℝ) < 1) k hk
      (G : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n)
      ⟨a, Ioo_subset_Icc_self ha⟩ = pointConstSqUnit n k hk a := by
    rw [pointConstSqUnit_eq_norm_extremalSobolev_sq hk ha,
      norm_intervalTopDerivL_extremalSobolev_sq_eq hk ha]
  have h1 := heig.2 G
  have hsymm : ∫ x in (0 : ℝ)..1,
        (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G : ℝ → ℝ) x *
          (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n y : ℝ → ℝ) x =
      ∫ x in (0 : ℝ)..1,
        (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n y : ℝ → ℝ) x *
          (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G : ℝ → ℝ) x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hsymm, integral_intervalTopDerivL_mul_extremalSobolev_eq hk ha y, hGrep] at h1
  have hpos := pointConstSqUnit_pos hk ha
  have hlam : lam = (pointConstSqUnit n k hk a)⁻¹ := by
    have hmul : r * (1 - lam * pointConstSqUnit n k hk a) = 0 := by linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left hne
    exact eq_inv_of_mul_eq_one_left (by linarith)
  refine ⟨hlam, lam * r, ?_⟩
  apply TauCeti.Wkp0.intervalTopDerivL_injective (by norm_num : (0 : ℝ) < 1)
  have hdiff : ‖TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (y - (lam * r) • G)‖ ^ 2 = 0 := by
    have hu := heig.2 (y - (lam * r) • G)
    have hG := integral_intervalTopDerivL_mul_extremalSobolev_eq hk ha (y - (lam * r) • G)
    rw [lp_norm_sq_eq_intervalIntegral zero_le_one]
    have hae : (fun x ↦
          ((TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (y - (lam * r) • G) : Lp ℝ 2 _) : ℝ → ℝ) x ^ 2)
        =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦
          ((TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (y - (lam * r) • G) : Lp ℝ 2 _) : ℝ → ℝ) x *
            (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n y : ℝ → ℝ) x -
          (lam * r) *
            (((TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (y - (lam * r) • G) : Lp ℝ 2 _) : ℝ → ℝ) x *
              (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G : ℝ → ℝ) x) := by
      have hmap : TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (y - (lam * r) • G) =
          TauCeti.Wkp0.intervalTopDerivL 0 1 2 n y -
            (lam * r) • TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G := by
        rw [map_sub, map_smul]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n y)
            ((lam * r) • TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G),
          Lp.coeFn_smul (lam * r) (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G)] with x hsub hsmul
      have hx : ((TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (y - (lam * r) • G) : Lp ℝ 2 _) :
          ℝ → ℝ) x =
          (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n y : ℝ → ℝ) x -
            (lam * r) * (TauCeti.Wkp0.intervalTopDerivL 0 1 2 n G : ℝ → ℝ) x := by
        rw [hmap, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
      rw [sq, hx]; ring
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub
        (lp_mul_intervalIntegrable zero_le_one _ _)
        ((lp_mul_intervalIntegrable zero_le_one _ _).const_mul (lam * r)),
      intervalIntegral.integral_const_mul, hu, hG]
    ring
  have h0 : TauCeti.Wkp0.intervalTopDerivL 0 1 2 n (y - (lam * r) • G) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

end WeakSpectralProblem

end Papers.arxiv_2606_22646
