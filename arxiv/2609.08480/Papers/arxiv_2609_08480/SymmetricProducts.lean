module

public import Papers.arxiv_2609_08480.LaguerreJacobi

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strict Monotonicity of Symmetric Laguerre Zero Products (`arXiv:2609.08480`)

Formalizes Theorem 1.1 and its corollaries from K. Castillo, *Symmetric products of Laguerre zeros*
(`arXiv:2609.08480`, CC0 1.0 public domain, `ProductLaguerre.tex`):
1. The shifted logarithmic derivative `laguerreLogDerivShift α m x = ∑ ℓ, x_{ℓ,m} / (x - x_{ℓ,m})`,
   its rational representation `m(m + α) p_{m-1}(x) / p_m(x)`, its Riccati differential equation
   `x g'(x) = -g(x)^2 + (x - c)g(x) - β`, strict monotonicity on
   `(A, a]` and `[b, B)`, and asymptotic pole behavior at `A^+` and `B^-`.
2. The angular phase functions `symProdThetaL` (`\theta_L`) and `symProdThetaR` (`\theta_R`),
   their boundary values, continuity, and angular ODEs.
3. Convexity of `D(s) = A e^s + B e^{-s} - 2c` on `[0, \delta_R]` under `ab \ge AB` and the
   integrating-factor monotonicity contradiction proving Theorem 1.1
   (`genLaguerreZero_symmetric_product_lt`).
4. Sequence monotonicity `strictMonoOn_genLaguerreZero_symmetric_product` (`m \ge 2j - 1`), strict
   increase of the extreme Laguerre zero product `laguerreExtremeZeroProduct_lt_succ` (`j = 1`),
   and resolution of the Gazeau–Josse-Michaux–Monceau conjecture
   `hermiteExtremeZeroProduct_lt_add_two` (`\varpi_N < \varpi_{N+2}` for all `N \ge 4`).

## Main declarations

* `laguerreLogDerivShift`, `laguerreLogDerivShift_def`, `laguerreLogDerivShift_eq_ratio`,
  `hasDerivAt_laguerreLogDerivShift`, `laguerreLogDerivShift_riccati`: partial-fraction
  logarithmic derivative shift `g(x)`, ratio identity, and Riccati ODE.
* `genLaguerreZero_symmetric_product_lt`: Theorem 1.1: for `-1 < α`, `2 ≤ m`, and `1 ≤ j ≤ m / 2`,
  `x_{j, m-1}^{(\alpha)} x_{m-j, m-1}^{(\alpha)} < x_{j, m}^{(\alpha)} x_{m+1-j, m}^{(\alpha)}`.
* `strictMonoOn_genLaguerreZero_symmetric_product`: strict monotonicity of
  `m ↦ x_{j, m}^{(\alpha)} x_{m+1-j, m}^{(\alpha)}` for `m ≥ 2j - 1`.
* `laguerreExtremeZeroProduct_lt_succ`, `laguerreExtremeZeroProduct_lt_add_one`: strict
  increase of `y_m(\alpha)` for `m ≥ 2` (`j = 1`).
* `hermiteExtremeZeroProduct_lt_add_two`: Gazeau–Josse-Michaux–Monceau Hermite zero conjecture:
  `\varpi_N < \varpi_{N+2}` for all `N ≥ 4`.

## Source correspondence

`ProductLaguerre.tex`:

* Section 1: `genLaguerreZero_symmetric_product_lt`,
  `strictMonoOn_genLaguerreZero_symmetric_product`, `laguerreExtremeZeroProduct_lt_succ`,
  `hermiteExtremeZeroProduct_lt_add_two`.
* Section 2: `laguerreLogDerivShift`,
  `laguerreLogDerivShift_eq_ratio`, `laguerreLogDerivShift_riccati`, and the angular ODE /
  integrating-factor proof of `genLaguerreZero_symmetric_product_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08480

open Finset Filter MeasureTheory Polynomial Topology intervalIntegral
open scoped Real

/-! ### 1. Shifted Logarithmic Derivative `g(x)` and Riccati ODE -/

/-- Shifted logarithmic derivative
`g(x) = ∑_{ℓ=0}^{m-1} x_{ℓ,m}^{(\alpha)} / (x - x_{ℓ,m}^{(\alpha)})`
of the degree-`m` generalized Laguerre polynomial. -/
noncomputable def laguerreLogDerivShift (α : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ ℓ : Fin m, genLaguerreZero α m ℓ / (x - genLaguerreZero α m ℓ)

/-- Definitional expansion of `laguerreLogDerivShift`. -/
theorem laguerreLogDerivShift_def (α : ℝ) (m : ℕ) (x : ℝ) :
    laguerreLogDerivShift α m x =
      ∑ ℓ : Fin m, genLaguerreZero α m ℓ / (x - genLaguerreZero α m ℓ) := rfl

private lemma eval_monicGenLaguerre_eq_prod {α : ℝ} (hα : -1 < α) (m : ℕ) (x : ℝ) :
    (monicGenLaguerre α m).eval x = ∏ ℓ : Fin m, (x - genLaguerreZero α m ℓ) := by
  have hnodup := nodup_roots_monicGenLaguerre hα m
  have hval : (monicGenLaguerre α m).roots.toFinset.val = (monicGenLaguerre α m).roots :=
    Multiset.dedup_eq_self.mpr hnodup
  have hset : (monicGenLaguerre α m).roots.toFinset = univ.image (genLaguerreZero α m) := by
    ext z
    rw [Multiset.mem_toFinset, roots_monicGenLaguerre,
      mem_roots_genLaguerre_iff_exists_genLaguerreZero hα]
    simp [eq_comm]
  conv_lhs =>
    rw [(splits_monicGenLaguerre hα m).eq_prod_roots,
      (monicGenLaguerre_monic α m).leadingCoeff, C_1, one_mul, ← hval, hset]
  simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
  change ∏ z ∈ univ.image (genLaguerreZero α m), (x - z) = _
  exact Finset.prod_image fun a _ b _ hab ↦ (strictMono_genLaguerreZero hα m).injective hab

private lemma eval_monicGenLaguerre_ne_zero_of_ne {α : ℝ} (hα : -1 < α) (m : ℕ) {x : ℝ}
    (hx : ∀ ℓ : Fin m, x ≠ genLaguerreZero α m ℓ) :
    (monicGenLaguerre α m).eval x ≠ 0 := by
  rw [eval_monicGenLaguerre_eq_prod hα]
  exact Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ sub_ne_zero.mpr (hx ℓ)

private lemma derivative_eval_monicGenLaguerre_div {α : ℝ} (hα : -1 < α) (m : ℕ) {x : ℝ}
    (hx : ∀ ℓ : Fin m, x ≠ genLaguerreZero α m ℓ) :
    (monicGenLaguerre α m).derivative.eval x / (monicGenLaguerre α m).eval x =
      ∑ ℓ : Fin m, (x - genLaguerreZero α m ℓ)⁻¹ := by
  let P : ℝ → ℝ := fun y ↦ ∏ ℓ : Fin m, (y - genLaguerreZero α m ℓ)
  have hP_eq : P = fun y ↦ (monicGenLaguerre α m).eval y :=
    funext fun y ↦ (eval_monicGenLaguerre_eq_prod hα m y).symm
  have hd1 : HasDerivAt P ((monicGenLaguerre α m).derivative.eval x) x := by
    rw [hP_eq]; exact (monicGenLaguerre α m).hasDerivAt x
  have hd2 : HasDerivAt P
      (∑ ℓ ∈ (univ : Finset (Fin m)),
        (∏ k ∈ univ.erase ℓ, (x - genLaguerreZero α m k)) • (1 : ℝ)) x :=
    HasDerivAt.fun_finsetProd fun ℓ _ ↦ (hasDerivAt_id x).sub_const (genLaguerreZero α m ℓ)
  have hder_eq : (monicGenLaguerre α m).derivative.eval x =
      ∑ ℓ : Fin m, ∏ k ∈ univ.erase ℓ, (x - genLaguerreZero α m k) := by
    simpa only [smul_eq_mul, mul_one] using hd1.unique hd2
  rw [hder_eq, eval_monicGenLaguerre_eq_prod hα, Finset.sum_div]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hsplit : ∏ k : Fin m, (x - genLaguerreZero α m k) =
      (x - genLaguerreZero α m ℓ) * ∏ k ∈ univ.erase ℓ, (x - genLaguerreZero α m k) :=
    (Finset.mul_prod_erase univ (fun k ↦ x - genLaguerreZero α m k) (mem_univ ℓ)).symm
  have hne1 : x - genLaguerreZero α m ℓ ≠ 0 := sub_ne_zero.mpr (hx ℓ)
  have hne2 : ∏ k ∈ univ.erase ℓ, (x - genLaguerreZero α m k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hx k)
  rw [hsplit]
  field_simp [hne1, hne2]

/-- Rational representation of `laguerreLogDerivShift`:
`g(x) = x p_m'(x) / p_m(x) - m = m(m + α) p_{m-1}(x) / p_m(x)` away from zeros of `p_m`. -/
theorem laguerreLogDerivShift_eq_ratio {α : ℝ} (hα : -1 < α) (m : ℕ) {x : ℝ}
    (hx : ∀ ℓ : Fin m, x ≠ genLaguerreZero α m ℓ) :
    laguerreLogDerivShift α m x =
      (m : ℝ) * ((m : ℝ) + α) * (monicGenLaguerre α (m - 1)).eval x /
        (monicGenLaguerre α m).eval x := by
  have hp_ne : (monicGenLaguerre α m).eval x ≠ 0 := eval_monicGenLaguerre_ne_zero_of_ne hα m hx
  have hlog : laguerreLogDerivShift α m x =
      x * (monicGenLaguerre α m).derivative.eval x / (monicGenLaguerre α m).eval x - (m : ℝ) := by
    rw [mul_div_assoc, derivative_eval_monicGenLaguerre_div hα m hx, Finset.mul_sum,
      show (m : ℝ) = ∑ _ℓ : Fin m, (1 : ℝ) by simp, ← Finset.sum_sub_distrib,
      laguerreLogDerivShift_def]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hne : x - genLaguerreZero α m ℓ ≠ 0 := sub_ne_zero.mpr (hx ℓ)
    field_simp [hne]; ring
  have hder := congrArg (eval x) (X_mul_derivative_monicGenLaguerre α m)
  simp only [eval_mul, eval_X, eval_add, eval_C] at hder
  rw [hlog, div_sub' hp_ne, hder]
  field_simp [hp_ne]; ring

/-- Derivative of `laguerreLogDerivShift α m` away from the zeros of `L_m^{(α)}`. -/
theorem hasDerivAt_laguerreLogDerivShift (α : ℝ) (m : ℕ) {x : ℝ}
    (hx : ∀ ℓ : Fin m, x ≠ genLaguerreZero α m ℓ) :
    HasDerivAt (laguerreLogDerivShift α m)
      (-∑ ℓ : Fin m, genLaguerreZero α m ℓ / (x - genLaguerreZero α m ℓ) ^ 2) x := by
  have hsum : HasDerivAt (fun y : ℝ ↦ ∑ ℓ ∈ (univ : Finset (Fin m)),
      genLaguerreZero α m ℓ / (y - genLaguerreZero α m ℓ))
      (∑ ℓ ∈ (univ : Finset (Fin m)),
        -(genLaguerreZero α m ℓ / (x - genLaguerreZero α m ℓ) ^ 2)) x := by
    refine HasDerivAt.fun_sum fun ℓ _ ↦ ?_
    have hd := (((hasDerivAt_id x).sub_const (genLaguerreZero α m ℓ)).inv
      (sub_ne_zero.mpr (hx ℓ))).const_mul (genLaguerreZero α m ℓ)
    refine hd.congr_deriv ?_
    have hne : x - genLaguerreZero α m ℓ ≠ 0 := sub_ne_zero.mpr (hx ℓ)
    dsimp only [id_eq]
    field_simp [hne]
  have hfun : (fun y : ℝ ↦ ∑ ℓ ∈ (univ : Finset (Fin m)),
      genLaguerreZero α m ℓ / (y - genLaguerreZero α m ℓ)) = laguerreLogDerivShift α m :=
    funext fun _ ↦ rfl
  rw [hfun] at hsum
  simpa only [Finset.sum_neg_distrib] using hsum

private lemma laguerreLogDerivShift_deriv_neg {α : ℝ} (hα : -1 < α) {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : ∀ ℓ : Fin m, x ≠ genLaguerreZero α m ℓ) :
    -∑ ℓ : Fin m, genLaguerreZero α m ℓ / (x - genLaguerreZero α m ℓ) ^ 2 < 0 := by
  rw [neg_lt_zero]
  refine Finset.sum_pos (fun ℓ _ ↦ ?_) ⟨⟨0, hm⟩, mem_univ _⟩
  exact div_pos (genLaguerreZero_pos hα m ℓ) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx ℓ)))

/-- Riccati differential equation satisfied by `g(x)`:
`x g'(x) = -g(x)^2 + (x - (2m + α)) g(x) - m(m + α)`. -/
theorem laguerreLogDerivShift_riccati {α : ℝ} (hα : -1 < α) (m : ℕ) {x : ℝ}
    (hx : ∀ ℓ : Fin m, x ≠ genLaguerreZero α m ℓ) :
    let g := laguerreLogDerivShift α m x
    let g' := -∑ ℓ : Fin m, genLaguerreZero α m ℓ / (x - genLaguerreZero α m ℓ) ^ 2
    let c : ℝ := 2 * (m : ℝ) + α
    let β : ℝ := (m : ℝ) * ((m : ℝ) + α)
    x * g' = -g ^ 2 + (x - c) * g - β := by
  intro g g' c β
  let p := monicGenLaguerre α m
  have hp_ne : p.eval x ≠ 0 := eval_monicGenLaguerre_ne_zero_of_ne hα m hx
  have hrat : ∀ {y : ℝ}, (∀ ℓ : Fin m, y ≠ genLaguerreZero α m ℓ) →
      laguerreLogDerivShift α m y = y * p.derivative.eval y / p.eval y - (m : ℝ) := by
    intro y hy
    rw [mul_div_assoc, derivative_eval_monicGenLaguerre_div hα m hy, Finset.mul_sum,
      show (m : ℝ) = ∑ _ℓ : Fin m, (1 : ℝ) by simp, ← Finset.sum_sub_distrib,
      laguerreLogDerivShift_def]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hne : y - genLaguerreZero α m ℓ ≠ 0 := sub_ne_zero.mpr (hy ℓ)
    field_simp [hne]; ring
  have hopen : {y : ℝ | ∀ ℓ : Fin m, y ≠ genLaguerreZero α m ℓ} ∈ 𝓝 x := by
    have heq : {y : ℝ | ∀ ℓ : Fin m, y ≠ genLaguerreZero α m ℓ} =
        ⋂ ℓ : Fin m, {genLaguerreZero α m ℓ}ᶜ := by
      ext y; simp
    rw [heq]
    exact Filter.iInter_mem.mpr fun ℓ ↦ isOpen_compl_singleton.mem_nhds (hx ℓ)
  have hev : laguerreLogDerivShift α m =ᶠ[𝓝 x]
      (fun y ↦ y * p.derivative.eval y / p.eval y - (m : ℝ)) := by
    filter_upwards [hopen] with y hy
    exact hrat hy
  have hd_lhs : HasDerivAt (laguerreLogDerivShift α m) g' x :=
    hasDerivAt_laguerreLogDerivShift α m hx
  have hd_num : HasDerivAt (fun y ↦ y * p.derivative.eval y)
      (1 * p.derivative.eval x + x * p.derivative.derivative.eval x) x :=
    (hasDerivAt_id x).mul (p.derivative.hasDerivAt x)
  have hd_rhs : HasDerivAt (fun y ↦ y * p.derivative.eval y / p.eval y - (m : ℝ))
      (((1 * p.derivative.eval x + x * p.derivative.derivative.eval x) * p.eval x -
        x * p.derivative.eval x * p.derivative.eval x) / p.eval x ^ 2) x :=
    (hd_num.div (p.hasDerivAt x) hp_ne).sub_const (m : ℝ)
  have hderiv_eq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hderiv_mul : g' * p.eval x ^ 2 =
      (p.derivative.eval x + x * p.derivative.derivative.eval x) * p.eval x -
        x * p.derivative.eval x ^ 2 := by
    rw [hderiv_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hp_ne)]
    ring
  have hx_mul : (x * g') * p.eval x ^ 2 =
      (x * p.derivative.eval x + x * (x * p.derivative.derivative.eval x)) * p.eval x -
        (x * p.derivative.eval x) ^ 2 := by
    calc (x * g') * p.eval x ^ 2 = x * (g' * p.eval x ^ 2) := by ring
      _ = x * ((p.derivative.eval x + x * p.derivative.derivative.eval x) * p.eval x -
            x * p.derivative.eval x ^ 2) := by rw [hderiv_mul]
      _ = _ := by ring
  have hode := congrArg (eval x) (monicGenLaguerre_ode α m)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero] at hode
  have hx2_pdd : x * (x * p.derivative.derivative.eval x) =
      (x - α - 1) * (x * p.derivative.eval x) - (m : ℝ) * x * p.eval x := by
    linear_combination x * hode
  have hg_rel : x * p.derivative.eval x = (g + (m : ℝ)) * p.eval x := by
    have h1 : g = x * p.derivative.eval x / p.eval x - (m : ℝ) := hrat hx
    rw [h1, sub_add_cancel, div_mul_cancel₀ _ hp_ne]
  rw [hx2_pdd, hg_rel] at hx_mul
  apply mul_right_cancel₀ (pow_ne_zero 2 hp_ne)
  dsimp only [c, β]
  linear_combination hx_mul

/-! ### 2. Local Behavior on `(A, a)` and `(b, B)` -/

private lemma ne_genLaguerreZero_of_mem_Ioc_left {α : ℝ} (hα : -1 < α) {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ m / 2) {x : ℝ}
    (hx : x ∈ Set.Ioc (genLaguerreZero α m ⟨j - 1, by omega⟩)
      (genLaguerreZero α (m - 1) ⟨j - 1, by omega⟩)) (ℓ : Fin m) :
    x ≠ genLaguerreZero α m ℓ := by
  intro heq
  rcases le_or_gt ℓ.1 (j - 1) with hle | hgt
  · have hmono := (strictMono_genLaguerreZero hα m).monotone
      (show ℓ ≤ ⟨j - 1, by omega⟩ by exact hle)
    linarith [hx.1]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hinter := (genLaguerreZero_interlace hα (k + 1) ⟨j - 1, by omega⟩).2
    have hsucc : (⟨j - 1, by omega⟩ : Fin (k + 1)).succ = ⟨j, by omega⟩ := by ext; simp; omega
    rw [hsucc] at hinter
    have hmono := (strictMono_genLaguerreZero hα (k + 2)).monotone
      (show (⟨j, by omega⟩ : Fin (k + 2)) ≤ ℓ from Fin.mk_le_mk.mpr (by omega))
    have hx2 : x ≤ genLaguerreZero α (k + 1) ⟨j - 1, by omega⟩ := hx.2
    linarith

private lemma ne_genLaguerreZero_of_mem_Ico_right {α : ℝ} (hα : -1 < α) {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ m / 2) {x : ℝ}
    (hx : x ∈ Set.Ico (genLaguerreZero α (m - 1) ⟨m - j - 1, by omega⟩)
      (genLaguerreZero α m ⟨m - j, by omega⟩)) (ℓ : Fin m) :
    x ≠ genLaguerreZero α m ℓ := by
  intro heq
  rcases le_or_gt (m - j) ℓ.1 with hle | hgt
  · have hmono := (strictMono_genLaguerreZero hα m).monotone
      (show (⟨m - j, by omega⟩ : Fin m) ≤ ℓ by exact hle)
    linarith [hx.2]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hinter := (genLaguerreZero_interlace hα (k + 1) ⟨k + 2 - j - 1, by omega⟩).1
    have hcast : (⟨k + 2 - j - 1, by omega⟩ : Fin (k + 1)).castSucc =
        ⟨k + 2 - j - 1, by omega⟩ := rfl
    rw [hcast] at hinter
    have hmono := (strictMono_genLaguerreZero hα (k + 2)).monotone
      (show ℓ ≤ ⟨k + 2 - j - 1, by omega⟩ by change ℓ.1 ≤ k + 2 - j - 1; omega)
    have hx1 : genLaguerreZero α (k + 1) ⟨k + 2 - j - 1, by omega⟩ ≤ x := hx.1
    linarith

private lemma continuousOn_laguerreLogDerivShift_Ioc {α : ℝ} (hα : -1 < α) {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ m / 2) :
    ContinuousOn (laguerreLogDerivShift α m)
      (Set.Ioc (genLaguerreZero α m ⟨j - 1, by omega⟩)
        (genLaguerreZero α (m - 1) ⟨j - 1, by omega⟩)) := fun _ hx ↦
  (hasDerivAt_laguerreLogDerivShift α m
    (ne_genLaguerreZero_of_mem_Ioc_left hα hm hj1 hj2 hx)).continuousAt.continuousWithinAt

private lemma continuousOn_laguerreLogDerivShift_Ico {α : ℝ} (hα : -1 < α) {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ m / 2) :
    ContinuousOn (laguerreLogDerivShift α m)
      (Set.Ico (genLaguerreZero α (m - 1) ⟨m - j - 1, by omega⟩)
        (genLaguerreZero α m ⟨m - j, by omega⟩)) := fun _ hx ↦
  (hasDerivAt_laguerreLogDerivShift α m
    (ne_genLaguerreZero_of_mem_Ico_right hα hm hj1 hj2 hx)).continuousAt.continuousWithinAt

private lemma laguerreLogDerivShift_pos_on_Ioo {α : ℝ} (hα : -1 < α) {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ m / 2) {x : ℝ}
    (hx : x ∈ Set.Ioo (genLaguerreZero α m ⟨j - 1, by omega⟩)
      (genLaguerreZero α (m - 1) ⟨j - 1, by omega⟩)) :
    0 < laguerreLogDerivShift α m x := by
  let A := genLaguerreZero α m ⟨j - 1, by omega⟩
  let a := genLaguerreZero α (m - 1) ⟨j - 1, by omega⟩
  have hanti : StrictAntiOn (laguerreLogDerivShift α m) (Set.Ioc A a) :=
    strictAntiOn_of_deriv_neg (convex_Ioc A a)
      (continuousOn_laguerreLogDerivShift_Ioc hα hm hj1 hj2) fun y hy ↦ by
        rw [interior_Ioc] at hy
        have hne := ne_genLaguerreZero_of_mem_Ioc_left hα hm hj1 hj2 ⟨hy.1, hy.2.le⟩
        rw [(hasDerivAt_laguerreLogDerivShift α m hne).deriv]
        exact laguerreLogDerivShift_deriv_neg hα (by omega) hne
  have ha_mem : a ∈ Set.Ioc A a := ⟨(genLaguerreZero_symmetric_interlacing hα hm hj1 hj2).1, le_rfl⟩
  have ha_zero : laguerreLogDerivShift α m a = 0 := by
    rw [laguerreLogDerivShift_eq_ratio hα m
        (ne_genLaguerreZero_of_mem_Ioc_left hα hm hj1 hj2 ha_mem),
      eval_monicGenLaguerre_genLaguerreZero hα (m - 1), mul_zero, zero_div]
  rw [← ha_zero]
  exact hanti ⟨hx.1, hx.2.le⟩ ha_mem hx.2

private lemma laguerreLogDerivShift_neg_on_Ioo {α : ℝ} (hα : -1 < α) {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ m / 2) {x : ℝ}
    (hx : x ∈ Set.Ioo (genLaguerreZero α (m - 1) ⟨m - j - 1, by omega⟩)
      (genLaguerreZero α m ⟨m - j, by omega⟩)) :
    laguerreLogDerivShift α m x < 0 := by
  let b := genLaguerreZero α (m - 1) ⟨m - j - 1, by omega⟩
  let B := genLaguerreZero α m ⟨m - j, by omega⟩
  have hanti : StrictAntiOn (laguerreLogDerivShift α m) (Set.Ico b B) :=
    strictAntiOn_of_deriv_neg (convex_Ico b B)
      (continuousOn_laguerreLogDerivShift_Ico hα hm hj1 hj2) fun y hy ↦ by
        rw [interior_Ico] at hy
        have hne := ne_genLaguerreZero_of_mem_Ico_right hα hm hj1 hj2 ⟨hy.1.le, hy.2⟩
        rw [(hasDerivAt_laguerreLogDerivShift α m hne).deriv]
        exact laguerreLogDerivShift_deriv_neg hα (by omega) hne
  have hb_mem : b ∈ Set.Ico b B :=
    ⟨le_rfl, (genLaguerreZero_symmetric_interlacing hα hm hj1 hj2).2.2⟩
  have hb_zero : laguerreLogDerivShift α m b = 0 := by
    rw [laguerreLogDerivShift_eq_ratio hα m
        (ne_genLaguerreZero_of_mem_Ico_right hα hm hj1 hj2 hb_mem),
      eval_monicGenLaguerre_genLaguerreZero hα (m - 1), mul_zero, zero_div]
  rw [← hb_zero]
  exact hanti hb_mem ⟨hx.1.le, hx.2⟩ hx.1

private lemma tendsto_laguerreLogDerivShift_nhdsGT {α : ℝ} (hα : -1 < α) (m : ℕ) (ℓ₀ : Fin m) :
    Tendsto (laguerreLogDerivShift α m) (𝓝[>] (genLaguerreZero α m ℓ₀)) atTop := by
  let A := genLaguerreZero α m ℓ₀
  have hfun : laguerreLogDerivShift α m = fun x ↦
      A / (x - A) + ∑ ℓ ∈ univ.erase ℓ₀, genLaguerreZero α m ℓ / (x - genLaguerreZero α m ℓ) :=
    funext fun x ↦ (Finset.add_sum_erase univ (fun ℓ ↦ genLaguerreZero α m ℓ /
      (x - genLaguerreZero α m ℓ)) (mem_univ ℓ₀)).symm
  rw [hfun]
  have hpole : Tendsto (fun x ↦ A / (x - A)) (𝓝[>] A) atTop := by
    have hsub : Tendsto (fun x ↦ x - A) (𝓝[>] A) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((tendsto_id.sub_const A).mono_left nhdsWithin_le_nhds).trans_eq (by rw [sub_self])
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.mpr hx
    have hinv : Tendsto (fun x ↦ (x - A)⁻¹) (𝓝[>] A) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub
    simpa only [div_eq_mul_inv] using
      hinv.const_mul_atTop (show 0 < A from genLaguerreZero_pos hα m ℓ₀)
  have hrest : Tendsto (fun x ↦ ∑ ℓ ∈ univ.erase ℓ₀,
      genLaguerreZero α m ℓ / (x - genLaguerreZero α m ℓ)) (𝓝[>] A)
      (𝓝 (∑ ℓ ∈ univ.erase ℓ₀, genLaguerreZero α m ℓ / (A - genLaguerreZero α m ℓ))) := by
    refine Tendsto.mono_left (tendsto_finsetSum _ fun ℓ hℓ ↦ ?_) nhdsWithin_le_nhds
    have hne : A - genLaguerreZero α m ℓ ≠ 0 :=
      sub_ne_zero.mpr ((strictMono_genLaguerreZero hα m).injective.ne
        (Finset.ne_of_mem_erase hℓ).symm)
    exact tendsto_const_nhds.div (tendsto_id.sub_const _) hne
  exact Filter.Tendsto.atTop_add hpole hrest

private lemma tendsto_laguerreLogDerivShift_nhdsLT {α : ℝ} (hα : -1 < α) (m : ℕ) (ℓ₁ : Fin m) :
    Tendsto (laguerreLogDerivShift α m) (𝓝[<] (genLaguerreZero α m ℓ₁)) atBot := by
  let B := genLaguerreZero α m ℓ₁
  have hfun : laguerreLogDerivShift α m = fun x ↦
      B / (x - B) + ∑ ℓ ∈ univ.erase ℓ₁, genLaguerreZero α m ℓ / (x - genLaguerreZero α m ℓ) :=
    funext fun x ↦ (Finset.add_sum_erase univ (fun ℓ ↦ genLaguerreZero α m ℓ /
      (x - genLaguerreZero α m ℓ)) (mem_univ ℓ₁)).symm
  rw [hfun]
  have hpole : Tendsto (fun x ↦ B / (x - B)) (𝓝[<] B) atBot := by
    have hsub : Tendsto (fun x ↦ x - B) (𝓝[<] B) (𝓝[<] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((tendsto_id.sub_const B).mono_left nhdsWithin_le_nhds).trans_eq (by rw [sub_self])
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_neg.mpr hx
    have hinv : Tendsto (fun x ↦ (x - B)⁻¹) (𝓝[<] B) atBot :=
      tendsto_inv_nhdsLT_zero.comp hsub
    simpa only [div_eq_mul_inv] using
      hinv.const_mul_atBot (show 0 < B from genLaguerreZero_pos hα m ℓ₁)
  have hrest : Tendsto (fun x ↦ ∑ ℓ ∈ univ.erase ℓ₁,
      genLaguerreZero α m ℓ / (x - genLaguerreZero α m ℓ)) (𝓝[<] B)
      (𝓝 (∑ ℓ ∈ univ.erase ℓ₁, genLaguerreZero α m ℓ / (B - genLaguerreZero α m ℓ))) := by
    refine Tendsto.mono_left (tendsto_finsetSum _ fun ℓ hℓ ↦ ?_) nhdsWithin_le_nhds
    have hne : B - genLaguerreZero α m ℓ ≠ 0 :=
      sub_ne_zero.mpr ((strictMono_genLaguerreZero hα m).injective.ne
        (Finset.ne_of_mem_erase hℓ).symm)
    exact tendsto_const_nhds.div (tendsto_id.sub_const _) hne
  exact Filter.Tendsto.atBot_add hpole hrest

/-! ### 3. Angular Phase Functions, ODEs, and Proof of Theorem 1.1 -/

private noncomputable def symProdThetaL (α : ℝ) (m j : ℕ) (hm : 2 ≤ m) (hj1 : 1 ≤ j)
    (hj2 : j ≤ m / 2) (s : ℝ) : ℝ :=
  let A := genLaguerreZero α m ⟨j - 1, by omega⟩
  let a := genLaguerreZero α (m - 1) ⟨j - 1, by omega⟩
  let δL := Real.log (a / A)
  let β : ℝ := (m : ℝ) * ((m : ℝ) + α)
  if s ≤ 0 then 0
  else if δL ≤ s then π / 2
  else Real.arctan (Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp s))

private noncomputable def symProdThetaR (α : ℝ) (m j : ℕ) (hm : 2 ≤ m) (hj1 : 1 ≤ j)
    (hj2 : j ≤ m / 2) (s : ℝ) : ℝ :=
  let B := genLaguerreZero α m ⟨m - j, by omega⟩
  let b := genLaguerreZero α (m - 1) ⟨m - j - 1, by omega⟩
  let δR := Real.log (B / b)
  let β : ℝ := (m : ℝ) * ((m : ℝ) + α)
  if s ≤ 0 then 0
  else if δR ≤ s then π / 2
  else Real.arctan (Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-s))))

private lemma sin_two_mul_arctan (x : ℝ) : Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h1 : 0 < 1 + x ^ 2 := by positivity
  rw [mul_assoc, div_mul_div_comm, mul_one, Real.mul_self_sqrt h1.le, mul_div_assoc']

private lemma symProdThetaL_props {α : ℝ} (hα : -1 < α) {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ m / 2) :
    let A := genLaguerreZero α m ⟨j - 1, by omega⟩
    let a := genLaguerreZero α (m - 1) ⟨j - 1, by omega⟩
    let δL := Real.log (a / A)
    let c : ℝ := 2 * (m : ℝ) + α
    let β : ℝ := (m : ℝ) * ((m : ℝ) + α)
    let θL := symProdThetaL α m j hm hj1 hj2
    0 < δL ∧
      θL 0 = 0 ∧
      θL δL = π / 2 ∧
      (∀ s, θL s ≤ π / 2) ∧
      (∀ s ∈ Set.Ioo 0 δL, 0 < θL s ∧ θL s < π / 2) ∧
      ContinuousOn θL (Set.Icc 0 δL) ∧
      (∀ s ∈ Set.Ioo 0 δL,
        HasDerivAt θL (Real.sqrt β - (A * Real.exp s - c) / 2 * Real.sin (2 * θL s)) s) := by
  intro A a δL c β θL
  have hA_pos : 0 < A := genLaguerreZero_pos hα m _
  have hAa : A < a := (genLaguerreZero_symmetric_interlacing hα hm hj1 hj2).1
  have hδ_pos : 0 < δL := Real.log_pos ((one_lt_div hA_pos).mpr hAa)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hβ_pos : 0 < β := mul_pos (by positivity) (by linarith)
  have hmap : ∀ {s : ℝ}, s ∈ Set.Ioo 0 δL → A * Real.exp s ∈ Set.Ioo A a := fun {s} hs ↦ by
    refine ⟨by simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr hs.1) hA_pos, ?_⟩
    have hexp : Real.exp s < a / A := by
      rw [← Real.exp_log (div_pos (hA_pos.trans hAa) hA_pos)]
      exact Real.exp_lt_exp.mpr hs.2
    exact (lt_div_iff₀' hA_pos).mp hexp
  have hg_pos : ∀ {s : ℝ}, s ∈ Set.Ioo 0 δL → 0 < laguerreLogDerivShift α m (A * Real.exp s) :=
    fun hs ↦ laguerreLogDerivShift_pos_on_Ioo hα hm hj1 hj2 (hmap hs)
  have hθ_eq : ∀ {s : ℝ}, s ∈ Set.Ioo 0 δL →
      θL s = Real.arctan (Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp s)) :=
    fun {s} hs ↦ by
      dsimp only [θL, symProdThetaL]
      rw [ite_eq_right (not_le.mpr hs.1), ite_eq_right (not_le.mpr hs.2)]
  have h0 : θL 0 = 0 := ite_eq_left le_rfl
  have hδ : θL δL = π / 2 := by
    dsimp only [θL, symProdThetaL]
    rw [ite_eq_right (not_le.mpr hδ_pos), ite_eq_left le_rfl]
  have hle_pi2 : ∀ s, θL s ≤ π / 2 := fun s ↦ by
    dsimp only [θL, symProdThetaL]
    split_ifs
    · positivity
    · exact le_rfl
    · exact (Real.arctan_lt_pi_div_two _).le
  have hIoo : ∀ s ∈ Set.Ioo 0 δL, 0 < θL s ∧ θL s < π / 2 := fun s hs ↦ by
    rw [hθ_eq hs]
    exact ⟨Real.arctan_pos.mpr (div_pos (Real.sqrt_pos.mpr hβ_pos) (hg_pos hs)),
      Real.arctan_lt_pi_div_two _⟩
  have hcont : ContinuousOn θL (Set.Icc 0 δL) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [continuousWithinAt_Icc_iff_Ici hδ_pos, ← continuousWithinAt_Ioi_iff_Ici,
        ContinuousWithinAt, h0]
      have hsub : Tendsto (fun r ↦ A * Real.exp r) (𝓝[>] (0 : ℝ)) (𝓝[>] A) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((tendsto_const_nhds.mul
            (Real.continuous_exp.tendsto 0)).mono_left nhdsWithin_le_nhds).trans_eq (by simp)
        · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
          change A < A * Real.exp r
          simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr hr) hA_pos
      have htop : Tendsto (fun r ↦ Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp r))
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_laguerreLogDerivShift_nhdsGT hα m _).comp hsub)
      have harc : Tendsto (fun r ↦ Real.arctan
          (Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp r))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [Function.comp_def, Real.arctan_zero] using
          (Real.continuous_arctan.tendsto 0).comp htop
      have hev : θL =ᶠ[𝓝[>] (0 : ℝ)]
          fun r ↦ Real.arctan (Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp r)) := by
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r hr
        exact hθ_eq hr
      exact harc.congr' hev.symm
    · rcases eq_or_lt_of_le hs.2 with rfl | hsδ
      · rw [continuousWithinAt_Icc_iff_Iic hδ_pos, ← continuousWithinAt_Iio_iff_Iic,
          ContinuousWithinAt, hδ]
        have ha_mem : a ∈ Set.Ioc A a := ⟨hAa, le_rfl⟩
        have hga : laguerreLogDerivShift α m a = 0 := by
          rw [laguerreLogDerivShift_eq_ratio hα m
              (ne_genLaguerreZero_of_mem_Ioc_left hα hm hj1 hj2 ha_mem),
            eval_monicGenLaguerre_genLaguerreZero hα (m - 1), mul_zero, zero_div]
        have hsub : Tendsto (fun r ↦ A * Real.exp r) (𝓝[<] δL) (𝓝[<] a) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hlim : A * Real.exp δL = a := by
              rw [Real.exp_log (div_pos (hA_pos.trans hAa) hA_pos), mul_div_cancel₀ _ hA_pos.ne']
            exact ((tendsto_const_nhds.mul
              (Real.continuous_exp.tendsto δL)).mono_left nhdsWithin_le_nhds).trans_eq
              (congrArg 𝓝 hlim)
          · filter_upwards [Ioo_mem_nhdsLT hδ_pos] with r hr
            exact (hmap hr).2
        have hg_tend : Tendsto (fun r ↦ laguerreLogDerivShift α m (A * Real.exp r))
            (𝓝[<] δL) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc := (continuousOn_laguerreLogDerivShift_Ioc hα hm hj1 hj2 a ha_mem).tendsto
            rw [nhdsWithin_Ioc_eq_nhdsLE hAa, hga] at hc
            exact hc.comp (hsub.mono_right (nhdsWithin_mono _ Set.Iio_subset_Iic_self))
          · filter_upwards [Ioo_mem_nhdsLT hδ_pos] with r hr
            exact hg_pos hr
        have htop : Tendsto (fun r ↦ Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp r))
            (𝓝[<] δL) atTop :=
          (tendsto_inv_nhdsGT_zero.comp hg_tend).const_mul_atTop (Real.sqrt_pos.mpr hβ_pos)
        have harc : Tendsto (fun r ↦ Real.arctan
            (Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp r))) (𝓝[<] δL) (𝓝 (π / 2)) :=
          (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htop
        have hev : θL =ᶠ[𝓝[<] δL]
            fun r ↦ Real.arctan (Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp r)) := by
          filter_upwards [Ioo_mem_nhdsLT hδ_pos] with r hr
          exact hθ_eq hr
        exact harc.congr' hev.symm
      · have hs_Ioo : s ∈ Set.Ioo 0 δL := ⟨hs0, hsδ⟩
        have hne := ne_genLaguerreZero_of_mem_Ioc_left hα hm hj1 hj2
          ⟨(hmap hs_Ioo).1, (hmap hs_Ioo).2.le⟩
        have hg_cont : ContinuousAt (fun r ↦ laguerreLogDerivShift α m (A * Real.exp r)) s :=
          ((hasDerivAt_laguerreLogDerivShift α m hne).comp (h := fun r ↦ A * Real.exp r) s
            ((Real.hasDerivAt_exp s).const_mul A)).continuousAt
        have hcont_at : ContinuousAt
            (fun r ↦ Real.arctan (Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp r))) s :=
          Real.continuous_arctan.continuousAt.comp
            (continuousAt_const.div hg_cont (hg_pos hs_Ioo).ne')
        have hev : θL =ᶠ[𝓝 s]
            fun r ↦ Real.arctan (Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp r)) := by
          filter_upwards [Ioo_mem_nhds hs0 hsδ] with r hr
          exact hθ_eq hr
        exact (hcont_at.congr hev.symm).continuousWithinAt
  have hderiv : ∀ s ∈ Set.Ioo 0 δL,
      HasDerivAt θL (Real.sqrt β - (A * Real.exp s - c) / 2 * Real.sin (2 * θL s)) s := by
    intro s hs
    let x := A * Real.exp s
    have hx_mem : x ∈ Set.Ioc A a := ⟨(hmap hs).1, (hmap hs).2.le⟩
    have hne := ne_genLaguerreZero_of_mem_Ioc_left hα hm hj1 hj2 hx_mem
    let g := laguerreLogDerivShift α m x
    let g' := -∑ ℓ : Fin m, genLaguerreZero α m ℓ / (x - genLaguerreZero α m ℓ) ^ 2
    have hg_p : 0 < g := hg_pos hs
    have hdx : HasDerivAt (fun r ↦ A * Real.exp r) x s := by
      simpa [x] using (Real.hasDerivAt_exp s).const_mul A
    have hdg : HasDerivAt (fun r ↦ laguerreLogDerivShift α m (A * Real.exp r)) (g' * x) s :=
      (hasDerivAt_laguerreLogDerivShift α m hne).comp (h := fun r ↦ A * Real.exp r) s hdx
    have hdq : HasDerivAt (fun r ↦ Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp r))
        (-(Real.sqrt β * (g' * x)) / g ^ 2) s :=
      ((hasDerivAt_const s (Real.sqrt β)).div hdg hg_p.ne').congr_deriv (by
        dsimp only [g, x]; ring)
    have hda : HasDerivAt (fun r ↦ Real.arctan
        (Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp r)))
        (1 / (1 + (Real.sqrt β / g) ^ 2) * (-(Real.sqrt β * (g' * x)) / g ^ 2)) s :=
      (Real.hasDerivAt_arctan _).comp
        (h := fun r ↦ Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp r)) s hdq
    have hev : θL =ᶠ[𝓝 s]
        fun r ↦ Real.arctan (Real.sqrt β / laguerreLogDerivShift α m (A * Real.exp r)) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact hθ_eq hr
    refine (hda.congr_of_eventuallyEq hev).congr_deriv ?_
    have hric := laguerreLogDerivShift_riccati hα m hne
    dsimp only [g, g', c, β] at hric ⊢
    rw [hθ_eq hs, sin_two_mul_arctan]
    have hden : g ^ 2 + β ≠ 0 := by positivity
    have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ_pos.le
    have hdiv_sq : (Real.sqrt β / g) ^ 2 = β / g ^ 2 := by rw [div_pow, hsq]
    rw [hdiv_sq]
    calc 1 / (1 + β / g ^ 2) * (-(Real.sqrt β * (g' * x)) / g ^ 2)
        = Real.sqrt β * (-(x * g')) / (g ^ 2 + β) := by
            field_simp [hg_p.ne', hden]
      _ = Real.sqrt β * (g ^ 2 + β - (x - c) * g) / (g ^ 2 + β) := by
            congr 1; linear_combination -Real.sqrt β * hric
      _ = Real.sqrt β - (x - c) / 2 * (2 * (Real.sqrt β / g) / (1 + β / g ^ 2)) := by
            field_simp [hg_p.ne', hden]
  exact ⟨hδ_pos, h0, hδ, hle_pi2, hIoo, hcont, hderiv⟩

private lemma symProdThetaR_props {α : ℝ} (hα : -1 < α) {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ m / 2) :
    let B := genLaguerreZero α m ⟨m - j, by omega⟩
    let b := genLaguerreZero α (m - 1) ⟨m - j - 1, by omega⟩
    let δR := Real.log (B / b)
    let c : ℝ := 2 * (m : ℝ) + α
    let β : ℝ := (m : ℝ) * ((m : ℝ) + α)
    let θR := symProdThetaR α m j hm hj1 hj2
    0 < δR ∧
      θR 0 = 0 ∧
      θR δR = π / 2 ∧
      (∀ s ∈ Set.Ioo 0 δR, 0 < θR s ∧ θR s < π / 2) ∧
      ContinuousOn θR (Set.Icc 0 δR) ∧
      (∀ s ∈ Set.Ioo 0 δR,
        HasDerivAt θR (Real.sqrt β - (c - B * Real.exp (-s)) / 2 * Real.sin (2 * θR s)) s) := by
  intro B b δR c β θR
  have hb_pos : 0 < b := genLaguerreZero_pos hα (m - 1) _
  have hbB : b < B := (genLaguerreZero_symmetric_interlacing hα hm hj1 hj2).2.2
  have hB_pos : 0 < B := hb_pos.trans hbB
  have hδ_pos : 0 < δR := Real.log_pos ((one_lt_div hb_pos).mpr hbB)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hβ_pos : 0 < β := mul_pos (by positivity) (by linarith)
  have hmap : ∀ {s : ℝ}, s ∈ Set.Ioo 0 δR → B * Real.exp (-s) ∈ Set.Ioo b B := fun {s} hs ↦ by
    refine ⟨?_, by
      have hexp1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs.1)
      simpa using mul_lt_mul_of_pos_left hexp1 hB_pos⟩
    have hexp : b / B < Real.exp (-s) := by
      rw [← Real.exp_log (div_pos hb_pos hB_pos), Real.exp_lt_exp,
        Real.log_div hb_pos.ne' hB_pos.ne', ← neg_sub, ← Real.log_div hB_pos.ne' hb_pos.ne']
      exact neg_lt_neg hs.2
    exact (div_lt_iff₀' hB_pos).mp hexp
  have hg_neg : ∀ {s : ℝ}, s ∈ Set.Ioo 0 δR → laguerreLogDerivShift α m (B * Real.exp (-s)) < 0 :=
    fun hs ↦ laguerreLogDerivShift_neg_on_Ioo hα hm hj1 hj2 (hmap hs)
  have hθ_eq : ∀ {s : ℝ}, s ∈ Set.Ioo 0 δR →
      θR s = Real.arctan (Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-s)))) :=
    fun {s} hs ↦ by
      dsimp only [θR, symProdThetaR]
      rw [ite_eq_right (not_le.mpr hs.1), ite_eq_right (not_le.mpr hs.2)]
  have h0 : θR 0 = 0 := ite_eq_left le_rfl
  have hδ : θR δR = π / 2 := by
    dsimp only [θR, symProdThetaR]
    rw [ite_eq_right (not_le.mpr hδ_pos), ite_eq_left le_rfl]
  have hIoo : ∀ s ∈ Set.Ioo 0 δR, 0 < θR s ∧ θR s < π / 2 := fun s hs ↦ by
    rw [hθ_eq hs]
    exact ⟨Real.arctan_pos.mpr (div_pos (Real.sqrt_pos.mpr hβ_pos) (neg_pos.mpr (hg_neg hs))),
      Real.arctan_lt_pi_div_two _⟩
  have hcont : ContinuousOn θR (Set.Icc 0 δR) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [continuousWithinAt_Icc_iff_Ici hδ_pos, ← continuousWithinAt_Ioi_iff_Ici,
        ContinuousWithinAt, h0]
      have hsub : Tendsto (fun r ↦ B * Real.exp (-r)) (𝓝[>] (0 : ℝ)) (𝓝[<] B) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((tendsto_const_nhds.mul
            ((Real.continuous_exp.comp continuous_neg).tendsto 0)).mono_left
            nhdsWithin_le_nhds).trans_eq (by simp)
        · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
          change B * Real.exp (-r) < B
          simpa using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)) hB_pos
      have hbot : Tendsto (fun r ↦ -laguerreLogDerivShift α m (B * Real.exp (-r)))
          (𝓝[>] (0 : ℝ)) atTop :=
        Filter.tendsto_neg_atBot_atTop.comp
          ((tendsto_laguerreLogDerivShift_nhdsLT hα m _).comp hsub)
      have htop : Tendsto
          (fun r ↦ Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-r))))
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.div_atTop hbot
      have harc : Tendsto (fun r ↦ Real.arctan
          (Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-r)))))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [Function.comp_def, Real.arctan_zero] using
          (Real.continuous_arctan.tendsto 0).comp htop
      have hev : θR =ᶠ[𝓝[>] (0 : ℝ)]
          fun r ↦ Real.arctan (Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-r)))) := by
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r hr
        exact hθ_eq hr
      exact harc.congr' hev.symm
    · rcases eq_or_lt_of_le hs.2 with rfl | hsδ
      · rw [continuousWithinAt_Icc_iff_Iic hδ_pos, ← continuousWithinAt_Iio_iff_Iic,
          ContinuousWithinAt, hδ]
        have hb_mem : b ∈ Set.Ico b B := ⟨le_rfl, hbB⟩
        have hgb : laguerreLogDerivShift α m b = 0 := by
          rw [laguerreLogDerivShift_eq_ratio hα m
              (ne_genLaguerreZero_of_mem_Ico_right hα hm hj1 hj2 hb_mem),
            eval_monicGenLaguerre_genLaguerreZero hα (m - 1), mul_zero, zero_div]
        have hsub : Tendsto (fun r ↦ B * Real.exp (-r)) (𝓝[<] δR) (𝓝[>] b) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hlim : B * Real.exp (-δR) = b := by
              rw [Real.exp_neg, Real.exp_log (div_pos hB_pos hb_pos), inv_div,
                mul_div_cancel₀ _ hB_pos.ne']
            exact ((tendsto_const_nhds.mul
              ((Real.continuous_exp.comp continuous_neg).tendsto δR)).mono_left
              nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 hlim)
          · filter_upwards [Ioo_mem_nhdsLT hδ_pos] with r hr
            exact (hmap hr).1
        have hg_tend : Tendsto (fun r ↦ -laguerreLogDerivShift α m (B * Real.exp (-r)))
            (𝓝[<] δR) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc := ((continuousOn_laguerreLogDerivShift_Ico hα hm hj1 hj2 b hb_mem).tendsto).neg
            rw [nhdsWithin_Ico_eq_nhdsGE hbB, hgb, neg_zero] at hc
            exact hc.comp (hsub.mono_right (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))
          · filter_upwards [Ioo_mem_nhdsLT hδ_pos] with r hr
            exact neg_pos.mpr (hg_neg hr)
        have htop : Tendsto
            (fun r ↦ Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-r))))
            (𝓝[<] δR) atTop :=
          (tendsto_inv_nhdsGT_zero.comp hg_tend).const_mul_atTop (Real.sqrt_pos.mpr hβ_pos)
        have harc : Tendsto (fun r ↦ Real.arctan
            (Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-r)))))
            (𝓝[<] δR) (𝓝 (π / 2)) :=
          (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htop
        have hev : θR =ᶠ[𝓝[<] δR]
            fun r ↦ Real.arctan
              (Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-r)))) := by
          filter_upwards [Ioo_mem_nhdsLT hδ_pos] with r hr
          exact hθ_eq hr
        exact harc.congr' hev.symm
      · have hs_Ioo : s ∈ Set.Ioo 0 δR := ⟨hs0, hsδ⟩
        have hne := ne_genLaguerreZero_of_mem_Ico_right hα hm hj1 hj2
          ⟨(hmap hs_Ioo).1.le, (hmap hs_Ioo).2⟩
        have hg_cont :
            ContinuousAt (fun r ↦ -laguerreLogDerivShift α m (B * Real.exp (-r))) s :=
          ((hasDerivAt_laguerreLogDerivShift α m hne).comp
            (h := fun r ↦ B * Real.exp (-r)) s
            (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_mul B)).neg.continuousAt
        have hcont_at : ContinuousAt
            (fun r ↦ Real.arctan
              (Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-r))))) s :=
          Real.continuous_arctan.continuousAt.comp
            (continuousAt_const.div hg_cont (neg_pos.mpr (hg_neg hs_Ioo)).ne')
        have hev : θR =ᶠ[𝓝 s]
            fun r ↦ Real.arctan
              (Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-r)))) := by
          filter_upwards [Ioo_mem_nhds hs0 hsδ] with r hr
          exact hθ_eq hr
        exact (hcont_at.congr hev.symm).continuousWithinAt
  have hderiv : ∀ s ∈ Set.Ioo 0 δR,
      HasDerivAt θR (Real.sqrt β - (c - B * Real.exp (-s)) / 2 * Real.sin (2 * θR s)) s := by
    intro s hs
    let y := B * Real.exp (-s)
    have hy_mem : y ∈ Set.Ico b B := ⟨(hmap hs).1.le, (hmap hs).2⟩
    have hne := ne_genLaguerreZero_of_mem_Ico_right hα hm hj1 hj2 hy_mem
    let g := laguerreLogDerivShift α m y
    let g' := -∑ ℓ : Fin m, genLaguerreZero α m ℓ / (y - genLaguerreZero α m ℓ) ^ 2
    have hg_n : g < 0 := hg_neg hs
    have hdy : HasDerivAt (fun r ↦ B * Real.exp (-r)) (-y) s := by
      have h1 := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_mul B
      refine h1.congr_deriv ?_
      dsimp only [y]; ring
    have hdg : HasDerivAt (fun r ↦ -laguerreLogDerivShift α m (B * Real.exp (-r))) (g' * y) s := by
      have h1 := ((hasDerivAt_laguerreLogDerivShift α m hne).comp
        (h := fun r ↦ B * Real.exp (-r)) s hdy).neg
      refine h1.congr_deriv ?_
      dsimp only [g']; ring
    have hdq : HasDerivAt (fun r ↦ Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-r))))
        (-(Real.sqrt β * (g' * y)) / (-g) ^ 2) s :=
      ((hasDerivAt_const s (Real.sqrt β)).div hdg (neg_pos.mpr hg_n).ne').congr_deriv (by
        dsimp only [g, y]; ring)
    have hda : HasDerivAt (fun r ↦ Real.arctan
        (Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-r)))))
        (1 / (1 + (Real.sqrt β / (-g)) ^ 2) * (-(Real.sqrt β * (g' * y)) / (-g) ^ 2)) s :=
      (Real.hasDerivAt_arctan _).comp
        (h := fun r ↦ Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-r)))) s hdq
    have hev : θR =ᶠ[𝓝 s]
        fun r ↦ Real.arctan (Real.sqrt β / (-laguerreLogDerivShift α m (B * Real.exp (-r)))) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact hθ_eq hr
    refine (hda.congr_of_eventuallyEq hev).congr_deriv ?_
    have hric := laguerreLogDerivShift_riccati hα m hne
    dsimp only [g, g', c, β] at hric ⊢
    rw [hθ_eq hs, sin_two_mul_arctan]
    have hden : g ^ 2 + β ≠ 0 := by positivity
    have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ_pos.le
    have hdiv_sq : (Real.sqrt β / (-g)) ^ 2 = β / g ^ 2 := by rw [div_pow, hsq, neg_sq]
    rw [hdiv_sq]
    calc 1 / (1 + β / g ^ 2) * (-(Real.sqrt β * (g' * y)) / (-g) ^ 2)
        = Real.sqrt β * (-(y * g')) / (g ^ 2 + β) := by
            field_simp [hg_n.ne, hden]
      _ = Real.sqrt β * (g ^ 2 + β - (y - c) * g) / (g ^ 2 + β) := by
            congr 1; linear_combination -Real.sqrt β * hric
      _ = Real.sqrt β - (c - y) / 2 * (2 * (Real.sqrt β / (-g)) / (1 + β / g ^ 2)) := by
            field_simp [hg_n.ne, hden]; ring
  exact ⟨hδ_pos, h0, hδ, hIoo, hcont, hderiv⟩

/-- Strict monotonicity of symmetric generalized Laguerre zero products across adjacent degrees:
for every `α > -1`, every integer `m ≥ 2`, and every `1 ≤ j ≤ ⌊m / 2⌋`,
`x_{j, m-1}^{(\alpha)} x_{m-j, m-1}^{(\alpha)} < x_{j, m}^{(\alpha)} x_{m+1-j, m}^{(\alpha)}`. -/
theorem genLaguerreZero_symmetric_product_lt {α : ℝ} (hα : -1 < α) {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ m / 2) :
    genLaguerreZero α (m - 1) ⟨j - 1, by omega⟩ *
        genLaguerreZero α (m - 1) ⟨m - j - 1, by omega⟩ <
      genLaguerreZero α m ⟨j - 1, by omega⟩ *
        genLaguerreZero α m ⟨m - j, by omega⟩ := by
  by_contra hle
  push Not at hle
  let A := genLaguerreZero α m ⟨j - 1, by omega⟩
  let B := genLaguerreZero α m ⟨m - j, by omega⟩
  let a := genLaguerreZero α (m - 1) ⟨j - 1, by omega⟩
  let b := genLaguerreZero α (m - 1) ⟨m - j - 1, by omega⟩
  let c : ℝ := 2 * (m : ℝ) + α
  let δL := Real.log (a / A)
  let δR := Real.log (B / b)
  let θL := symProdThetaL α m j hm hj1 hj2
  let θR := symProdThetaR α m j hm hj1 hj2
  have hA_pos : 0 < A := genLaguerreZero_pos hα m _
  have ha_pos : 0 < a := genLaguerreZero_pos hα (m - 1) _
  have hb_pos : 0 < b := genLaguerreZero_pos hα (m - 1) _
  have hB_pos : 0 < B := genLaguerreZero_pos hα m _
  have hAB_le_ab : A * B ≤ a * b := hle
  have hδR_le_δL : δR ≤ δL := by
    refine Real.log_le_log (div_pos hB_pos hb_pos) ?_
    rw [div_le_div_iff₀ hb_pos hA_pos]
    linarith
  obtain ⟨hδL_pos, hθL0, hθLδ, hθL_le, _, hθL_cont, hθL_deriv⟩ :=
    symProdThetaL_props hα hm hj1 hj2
  obtain ⟨hδR_pos, hθR0, hθRδ, hθR_Ioo, hθR_cont, hθR_deriv⟩ :=
    symProdThetaR_props hα hm hj1 hj2
  have hsum_m : A + B ≤ 2 * (c - 1) := by
    have hs := genLaguerreZero_add_symm_le hα (by omega : 1 ≤ m) hj1 (by omega)
    dsimp only [A, B, c]; linarith
  have hsum_pred : a + b ≤ 2 * (c - 3) := by
    have hs := genLaguerreZero_add_symm_le hα (by omega : 1 ≤ m - 1) hj1 (by omega)
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
    have hidx : (⟨m - 1 - j, by omega⟩ : Fin (m - 1)) = ⟨m - j - 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hm1, hidx] at hs
    dsimp only [a, b, c]; linarith
  let D : ℝ → ℝ := fun s ↦ A * Real.exp s + B * Real.exp (-s) - 2 * c
  have hD_neg : ∀ s ∈ Set.Icc 0 δR, D s < 0 := by
    intro s hs
    have hD0 : D 0 ≤ -2 := by dsimp only [D]; simp; linarith
    have hDδ : D δR ≤ -6 := by
      have hexp1 : A * Real.exp δR = A * B / b := by
        dsimp only [δR]
        rw [Real.exp_log (div_pos hB_pos hb_pos), mul_div_assoc']
      have hexp2 : B * Real.exp (-δR) = b := by
        dsimp only [δR]
        rw [Real.exp_neg, Real.exp_log (div_pos hB_pos hb_pos), inv_div,
          mul_div_cancel₀ _ hB_pos.ne']
      have hABb : A * B / b ≤ a := (div_le_iff₀ hb_pos).mpr hAB_le_ab
      dsimp only [D]; linarith
    let lam := s / δR
    have hlam0 : 0 ≤ lam := div_nonneg hs.1 hδR_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hδR_pos).mpr hs.2
    have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
    have hcomb1 : (1 - lam) * (0 : ℝ) + lam * δR = s := by
      dsimp only [lam]; rw [mul_zero, zero_add, div_mul_cancel₀ _ hδR_pos.ne']
    have hcomb2 : (1 - lam) * (0 : ℝ) + lam * (-δR) = -s := by
      dsimp only [lam]; rw [mul_zero, zero_add, mul_neg, div_mul_cancel₀ _ hδR_pos.ne']
    have hc1 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ δR) h1lam hlam0 (by ring)
    have hc2 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-δR)) h1lam hlam0 (by ring)
    simp only [smul_eq_mul, Real.exp_zero, mul_one] at hc1 hc2
    rw [hcomb1] at hc1
    rw [hcomb2] at hc2
    have hDs_le : D s ≤ (1 - lam) * D 0 + lam * D δR := by
      dsimp only [D]
      simp only [Real.exp_zero, neg_zero]
      nlinarith [mul_le_mul_of_nonneg_left hc1 hA_pos.le, mul_le_mul_of_nonneg_left hc2 hB_pos.le]
    nlinarith
  let w : ℝ → ℝ := fun s ↦ θL s - θR s
  have hw_cont : ContinuousOn w (Set.Icc 0 δR) :=
    (hθL_cont.mono (Set.Icc_subset_Icc le_rfl hδR_le_δL)).sub hθR_cont
  let r : ℝ → ℝ := fun s ↦
    -(A * Real.exp s - c) * ∫ τ in (0 : ℝ)..1, Real.cos (2 * θR s + 2 * τ * w s)
  let h : ℝ → ℝ := fun s ↦ -(D s / 2) * Real.sin (2 * θR s)
  have hr_cont : ContinuousOn r (Set.Icc 0 δR) := by
    have hθR_fst : ContinuousOn (fun p : ℝ × ℝ ↦ θR p.1) (Set.Icc 0 δR ×ˢ Set.Ioc (0 : ℝ) 1) :=
      hθR_cont.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hw_fst : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) (Set.Icc 0 δR ×ˢ Set.Ioc (0 : ℝ) 1) :=
      hw_cont.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hcos_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos (2 * θR p.1 + 2 * p.2 * w p.1))
        (Set.Icc 0 δR ×ˢ Set.Ioc (0 : ℝ) 1) :=
      Real.continuous_cos.comp_continuousOn ((continuousOn_const.mul hθR_fst).add
        ((continuousOn_const.mul continuousOn_snd).mul hw_fst))
    have hint_cos : ContinuousOn
        (fun s ↦ ∫ τ in Set.Ioc (0 : ℝ) 1, Real.cos (2 * θR s + 2 * τ * w s))
        (Set.Icc 0 δR) := by
      refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
      · intro s hs
        exact (hcos_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ hτ ↦ ⟨hs, hτ⟩)).aestronglyMeasurable measurableSet_Ioc
      · intro s _
        exact Eventually.of_forall fun τ ↦ by
          simpa using Real.abs_cos_le_one (2 * θR s + 2 * τ * w s)
      · exact integrableOn_const (by simp)
      · exact Eventually.of_forall fun τ ↦
          Real.continuous_cos.comp_continuousOn
            ((continuousOn_const.mul hθR_cont).add
              ((continuousOn_const.mul continuousOn_const).mul hw_cont))
    have hpre : ContinuousOn (fun s ↦ -(A * Real.exp s - c)) (Set.Icc 0 δR) :=
      ((continuous_const.mul Real.continuous_exp).sub continuous_const).neg.continuousOn
    exact (hpre.mul hint_cos).congr fun s _ ↦ by
      simp [r, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let E : ℝ → ℝ := fun s ↦ Real.exp (∫ ξ in s..δR, r ξ)
  have hE_cont : ContinuousOn E (Set.Icc 0 δR) := by
    refine Real.continuous_exp.comp_continuousOn ?_
    have hint_on : IntegrableOn r (Set.uIcc 0 δR) volume := by
      rw [Set.uIcc_of_le hδR_pos.le]
      exact hr_cont.integrableOn_Icc
    exact (intervalIntegral.continuousOn_primitive_interval_left hint_on).mono
      (by rw [Set.uIcc_of_le hδR_pos.le])
  let Psi : ℝ → ℝ := fun s ↦ E s * w s
  have hPsi_cont : ContinuousOn Psi (Set.Icc 0 δR) := hE_cont.mul hw_cont
  have hPsi_deriv : ∀ s ∈ interior (Set.Icc 0 δR),
      0 < deriv Psi s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs_L : s ∈ Set.Ioo 0 δL := ⟨hs.1, hs.2.trans_le hδR_le_δL⟩
    have hdw : HasDerivAt w (r s * w s + h s) s := by
      refine ((hθL_deriv s hs_L).sub (hθR_deriv s hs)).congr_deriv ?_
      have hftc : ∫ τ in (0 : ℝ)..1, 2 * w s * Real.cos (2 * θR s + 2 * τ * w s) =
          Real.sin (2 * θL s) - Real.sin (2 * θR s) := by
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun τ ↦ Real.sin (2 * θR s + 2 * τ * w s))
          (f' := fun τ ↦ 2 * w s * Real.cos (2 * θR s + 2 * τ * w s))
          (fun τ _ ↦ by
            have hd := (Real.hasDerivAt_sin (2 * θR s + 2 * τ * w s)).comp τ
              ((hasDerivAt_const τ (2 * θR s)).add
                (((hasDerivAt_id τ).const_mul (2 : ℝ)).mul_const (w s)))
            refine hd.congr_deriv ?_
            simp; ring)
          ((continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.add
              ((continuous_const.mul continuous_id).mul continuous_const)))).intervalIntegrable 0 1)
        have h2L : 2 * θR s + 2 * w s = 2 * θL s := by dsimp only [w]; ring
        simpa [h2L] using h1
      have hint_pull : ∫ τ in (0 : ℝ)..1, 2 * w s * Real.cos (2 * θR s + 2 * τ * w s) =
          2 * w s * ∫ τ in (0 : ℝ)..1, Real.cos (2 * θR s + 2 * τ * w s) :=
        intervalIntegral.integral_const_mul _ _
      have hsin_diff : 2 * w s * ∫ τ in (0 : ℝ)..1, Real.cos (2 * θR s + 2 * τ * w s) =
          Real.sin (2 * θL s) - Real.sin (2 * θR s) :=
        hint_pull.symm.trans hftc
      dsimp only [r, h, D]
      linear_combination (-(A * Real.exp s - c) / 2) * hsin_diff.symm
    have hint_r : IntervalIntegrable r volume s δR :=
      (hr_cont.mono (Set.Icc_subset_Icc hs.1.le le_rfl)).intervalIntegrable_of_Icc hs.2.le
    have hcr : ContinuousAt r s :=
      hr_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hmeas : StronglyMeasurableAtFilter r (𝓝 s) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun y hy ↦ hr_cont.continuousAt (Icc_mem_nhds hy.1 hy.2)) s hs
    have hd_int : HasDerivAt (fun u ↦ ∫ ξ in u..δR, r ξ) (-r s) s :=
      intervalIntegral.integral_hasDerivAt_left hint_r hmeas hcr
    have hdE : HasDerivAt E (-r s * E s) s := by
      exact ((Real.hasDerivAt_exp (∫ ξ in s..δR, r ξ)).comp
        (h := fun u ↦ ∫ ξ in u..δR, r ξ) s hd_int).congr_deriv (by ring)
    have hdPsi : HasDerivAt Psi (E s * h s) s := by
      refine (hdE.mul hdw).congr_deriv ?_
      ring
    rw [hdPsi.deriv]
    refine mul_pos (Real.exp_pos _) ?_
    have hDs_neg := hD_neg s ⟨hs.1.le, hs.2.le⟩
    have hθRs := hθR_Ioo s hs
    have hsin_pos : 0 < Real.sin (2 * θR s) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    dsimp only [h]
    exact mul_pos (by linarith) hsin_pos
  have hPsi_mono : StrictMonoOn Psi (Set.Icc 0 δR) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 δR) hPsi_cont hPsi_deriv
  have hlt := hPsi_mono ⟨le_rfl, hδR_pos.le⟩ ⟨hδR_pos.le, le_rfl⟩ hδR_pos
  have hPsi0 : Psi 0 = 0 := by dsimp only [Psi, w, θL, θR]; rw [hθL0, hθR0]; simp
  have hPsiδ : Psi δR = w δR := by simp [Psi, E]
  rw [hPsi0, hPsiδ] at hlt
  have hwδ_le : w δR ≤ 0 := by
    dsimp only [w]
    linarith [hθL_le δR, hθRδ]
  linarith

/-! ### 4. Sequence Monotonicity, Extreme Laguerre Products, and Hermite Conjecture -/

private lemma genLaguerreZero_congr_idx {α : ℝ} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {i₁ : Fin m₁} {i₂ : Fin m₂} (hi : i₁.1 = i₂.1) :
    genLaguerreZero α m₁ i₁ = genLaguerreZero α m₂ i₂ := by
  subst hm
  congr 1
  exact Fin.ext hi

private lemma genLaguerreZero_symProd_step {α : ℝ} (hα : -1 < α) {j n : ℕ}
    (hj : 1 ≤ j) (hn : 2 * j - 1 ≤ n) :
    genLaguerreZero α n ⟨j - 1, by omega⟩ * genLaguerreZero α n ⟨n - j, by omega⟩ <
      genLaguerreZero α (n + 1) ⟨j - 1, by omega⟩ *
        genLaguerreZero α (n + 1) ⟨n + 1 - j, by omega⟩ := by
  have hlt1 := genLaguerreZero_symmetric_product_lt hα (m := n + 1) (j := j)
    (by omega) hj (by omega)
  have hleft : genLaguerreZero α (n + 1 - 1) ⟨j - 1, by omega⟩ =
      genLaguerreZero α n ⟨j - 1, by omega⟩ :=
    genLaguerreZero_congr_idx (Nat.add_sub_cancel n 1) rfl
  have hright : genLaguerreZero α (n + 1 - 1) ⟨n + 1 - j - 1, by omega⟩ =
      genLaguerreZero α n ⟨n - j, by omega⟩ :=
    genLaguerreZero_congr_idx (Nat.add_sub_cancel n 1) (by dsimp; omega)
  rwa [hleft, hright] at hlt1

/-- For each `-1 < α` and `1 ≤ j`, the symmetric Laguerre zero product sequence
`m ↦ x_{j, m}^{(\alpha)} x_{m+1-j, m}^{(\alpha)}` is strictly increasing on `{m | 2j - 1 ≤ m}`. -/
theorem strictMonoOn_genLaguerreZero_symmetric_product {α : ℝ} (hα : -1 < α) {j : ℕ}
    (hj : 1 ≤ j) :
    StrictMonoOn
      (fun m ↦ if hm : 2 * j - 1 ≤ m then
        genLaguerreZero α m ⟨j - 1, by omega⟩ * genLaguerreZero α m ⟨m - j, by omega⟩
      else 0)
      {m : ℕ | 2 * j - 1 ≤ m} := by
  intro m₁ hm₁ m₂ hm₂ hlt
  change 2 * j - 1 ≤ m₁ at hm₁
  change 2 * j - 1 ≤ m₂ at hm₂
  simp only [hm₁, hm₂, ↓reduceDIte]
  have hchain : ∀ d : ℕ,
      genLaguerreZero α m₁ ⟨j - 1, by omega⟩ * genLaguerreZero α m₁ ⟨m₁ - j, by omega⟩ <
        genLaguerreZero α (m₁ + d + 1) ⟨j - 1, by omega⟩ *
          genLaguerreZero α (m₁ + d + 1) ⟨m₁ + d + 1 - j, by omega⟩ := by
    intro d
    induction d with
    | zero => exact genLaguerreZero_symProd_step hα hj hm₁
    | succ k ih => exact ih.trans (genLaguerreZero_symProd_step hα hj (by omega))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  have hm₂_eq : m₁ + d + 1 = m₂ := by omega
  have hres := hchain d
  have hleft : genLaguerreZero α (m₁ + d + 1) ⟨j - 1, by omega⟩ =
      genLaguerreZero α m₂ ⟨j - 1, by omega⟩ :=
    genLaguerreZero_congr_idx hm₂_eq rfl
  have hright : genLaguerreZero α (m₁ + d + 1) ⟨m₁ + d + 1 - j, by omega⟩ =
      genLaguerreZero α m₂ ⟨m₂ - j, by omega⟩ :=
    genLaguerreZero_congr_idx hm₂_eq (by dsimp; omega)
  rwa [hleft, hright] at hres

/-- Strict increase of the extreme generalized Laguerre zero product:
`y_{m-1}(\alpha) < y_m(\alpha)` for `-1 < α` and `2 ≤ m`. -/
theorem laguerreExtremeZeroProduct_lt_succ {α : ℝ} (hα : -1 < α) {m : ℕ} (hm : 2 ≤ m) :
    laguerreExtremeZeroProduct α (m - 1) < laguerreExtremeZeroProduct α m := by
  rw [laguerreExtremeZeroProduct_of_pos α (by omega),
    laguerreExtremeZeroProduct_of_pos α (by omega)]
  simpa using genLaguerreZero_symmetric_product_lt hα hm (j := 1) le_rfl (by omega)

/-- **Gazeau–Josse-Michaux–Monceau conjecture**:
for every integer `N ≥ 4`, the product `\varpi_N` of the smallest and largest positive zeros of
the physicists' Hermite polynomial `H_N` satisfies `\varpi_N < \varpi_{N+2}`. -/
theorem hermiteExtremeZeroProduct_lt_add_two {N : ℕ} (hN : 4 ≤ N) :
    hermiteExtremeZeroProduct N < hermiteExtremeZeroProduct (N + 2) := by
  have hpos1 : 0 < hermiteExtremeZeroProduct N := hermiteExtremeZeroProduct_pos (by omega)
  have hpos2 : 0 < hermiteExtremeZeroProduct (N + 2) := hermiteExtremeZeroProduct_pos (by omega)
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega] at hpos1 hpos2 ⊢
    rw [show 2 * m + 2 = 2 * (m + 1) by omega] at hpos2 ⊢
    refine (sq_lt_sq₀ hpos1.le hpos2.le).mp ?_
    rw [hermiteExtremeZeroProduct_two_mul_sq (by omega),
      hermiteExtremeZeroProduct_two_mul_sq (by omega)]
    simpa using laguerreExtremeZeroProduct_lt_succ (by norm_num : (-1 : ℝ) < -2⁻¹)
      (m := m + 1) (by omega)
  · rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega] at hpos2 ⊢
    refine (sq_lt_sq₀ hpos1.le hpos2.le).mp ?_
    rw [hermiteExtremeZeroProduct_two_mul_add_one_sq (by omega),
      hermiteExtremeZeroProduct_two_mul_add_one_sq (by omega)]
    simpa using laguerreExtremeZeroProduct_lt_succ (by norm_num : (-1 : ℝ) < 2⁻¹)
      (m := m + 1) (by omega)

end Papers.arxiv_2609_08480
