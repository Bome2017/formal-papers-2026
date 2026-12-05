module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kruchinin, Vladimir Kruchinin, "A
   Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications",
   arXiv:2602.07822, https://arxiv.org/abs/2602.07822. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import Papers.arxiv_2602_07822.Basic
public import TauCeti.RingTheory.MvPowerSeries.Substitution

import TauCeti.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Bivariate Composition, Diagonal/Row Sums, and Parity Extraction

Formal bivariate generating-function operations for Dmitry Kruchinin and Vladimir Kruchinin, *"A
Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications"*
(`arXiv:2602.07822`, Section 2.4 and parity extraction operators of Sections 3.2--3.3).

## Main declarations

- **Bivariate composition, diagonal sum, and row sum (Section 2.4)**:
  `bivCoeff_subst_powerSeries`, `bivCoeff_subst_powerSeries_finsum`,
  `Papers.arxiv_2602_07822.diagSubst`, `diagSubst_def`, `coeff_diagSubst`,
  `Papers.arxiv_2602_07822.polyYToMv`, `bivCoeff_polyYToMv`, `polyYToMv_injective`,
  `polyYToMv_derivative`, `polyYToMv_polyDeriv`, `polyYToMv_subst_polyY`,
  `coeff_evalY_of_natDegree_le`.
- **Substitution, unit-inverse, and logarithm helpers**:
  `bivCoeff_subst_finTwo_trunc`, `bivCoeff_formalLog_one_sub_X_zero`,
  `bivCoeff_formalLog_one_sub_X_one`, `isUnit_of_constantCoeff_eq_one`, `isUnit_one_sub_X_zero`,
  `isUnit_one_sub_X_zero_mul_X_one`, `isUnit_one_add_X_one_sub_mul`,
  `subst_ringInverse_of_isUnit`, `bivCoeff_subst_neg_X_zero`, `bivCoeff_subst_neg_X_one`.
- **Even and odd row/column extraction operators (Sections 3.2--3.3)**:
  `Papers.arxiv_2602_07822.evenRowExtract`, `Papers.arxiv_2602_07822.evenColExtract`,
  `Papers.arxiv_2602_07822.oddRowZeroBasedExtract`, `Papers.arxiv_2602_07822.oddRowExtract`,
  `Papers.arxiv_2602_07822.oddColZeroBasedExtract`, `Papers.arxiv_2602_07822.oddColExtract`,
  `evenRowExtract_subst_sq`, `evenColExtract_subst_sq`, `oddRowExtract_subst_sq`,
  `oddColExtract_subst_sq`.

## Source correspondence

Corresponds to `ReciprecalBinomial_26_AAM_v3_engl.tex`:
- `\eqref{eq:2d-composition-idea}`: `bivCoeff_subst_powerSeries`,
  `bivCoeff_subst_powerSeries_finsum`;
- `\eqref{eq:diag-sum}`: `diagSubst`, `coeff_diagSubst`;
- `\eqref{eq:row-sum}`: `polyYToMv`, `PowerSeries.evalY`, `coeff_evalY_of_natDegree_le`;
- Parity extractions (Sections 3.2--3.3): `evenRowExtract`, `evenColExtract`, `oddRowExtract`,
  `oddColExtract`, and their `subst_sq` identities.

## Formalization Notes

- Lines 318--325, 346--353, 430--433, 461--464, 494--497: odd-row and odd-column extraction require
  multiplying by $x$ (resp. $y$) to place row `2n - 1` (resp. col `2m - 1`) at index `n ≥ 1`
  (resp. `m ≥ 1`), separated cleanly into `oddRowZeroBasedExtract` vs `oddRowExtract` and
  `oddColZeroBasedExtract` vs `oddColExtract`.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2602_07822

/-! ### Bivariate Composition, Diagonal Sum, and Polynomial-in-`y` Embedding -/

section BivariateCompositionAndSpecializations

/-- Bivariate composition formula `\eqref{eq:2d-composition-idea}` (finite truncation): for any
`F : PowerSeries R` and `G : MvPowerSeries (Fin 2) R` with `constantCoeff G = 0`,
`[x^n y^m] F(G(x, y)) = ∑_{k=0}^{n+m} ([z^k] F) * ([x^n y^m] G(x, y)^k)`. -/
theorem bivCoeff_subst_powerSeries {R : Type*} [CommRing R] (F : PowerSeries R)
    {G : MvPowerSeries (Fin 2) R} (hG : MvPowerSeries.constantCoeff G = 0) (n m : ℕ) :
    bivCoeff n m (F.subst G) =
      ∑ k ∈ Finset.range (n + m + 1), PowerSeries.coeff k F * bivCoeff n m (G ^ k) := by
  rw [bivCoeff_def, PowerSeries.coeff_subst_eq_sum_range_degree hG F (bivIdx n m),
    degree_bivIdx n m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, bivCoeff_def]

/-- Bivariate composition formula `\eqref{eq:2d-composition-idea}` (unbounded `finsum` form):
`[x^n y^m] F(G(x, y)) = ∑ᶠ k, ([z^k] F) * ([x^n y^m] G(x, y)^k)`. -/
theorem bivCoeff_subst_powerSeries_finsum {R : Type*} [CommRing R] (F : PowerSeries R)
    {G : MvPowerSeries (Fin 2) R} (hG : MvPowerSeries.constantCoeff G = 0) (n m : ℕ) :
    bivCoeff n m (F.subst G) =
      ∑ᶠ k : ℕ, PowerSeries.coeff k F * bivCoeff n m (G ^ k) := by
  rw [bivCoeff_def, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hG)]
  refine finsum_congr fun k ↦ ?_
  rw [smul_eq_mul, bivCoeff_def]

/-- Diagonal substitution $F(x, x) \in R\llbracket x \rrbracket$ of a bivariate formal power series
$F \in R\llbracket x, y \rrbracket$. -/
noncomputable def diagSubst {R : Type*} [CommRing R] :
    MvPowerSeries (Fin 2) R →ₐ[R] PowerSeries R :=
  MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero (σ := Fin 2)
    (a := ![(PowerSeries.X : PowerSeries R), PowerSeries.X]) fun s ↦ by
      fin_cases s <;> exact PowerSeries.constantCoeff_X)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.diagSubst`. -/
theorem diagSubst_def {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 2) R) :
    diagSubst F = F.subst ![PowerSeries.X, PowerSeries.X] := by
  change MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero (σ := Fin 2)
    (a := ![(PowerSeries.X : PowerSeries R), PowerSeries.X]) fun s ↦ by
      fin_cases s <;> exact PowerSeries.constantCoeff_X) F = _
  rw [MvPowerSeries.coe_substAlgHom]

@[simp]
theorem diagSubst_X_zero {R : Type*} [CommRing R] :
    diagSubst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) = PowerSeries.X := by
  rw [diagSubst_def, MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero
    (σ := Fin 2) (a := ![(PowerSeries.X : PowerSeries R), PowerSeries.X]) fun s ↦ by
      fin_cases s <;> exact PowerSeries.constantCoeff_X)]
  rfl

@[simp]
theorem diagSubst_X_one {R : Type*} [CommRing R] :
    diagSubst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = PowerSeries.X := by
  rw [diagSubst_def, MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero
    (σ := Fin 2) (a := ![(PowerSeries.X : PowerSeries R), PowerSeries.X]) fun s ↦ by
      fin_cases s <;> exact PowerSeries.constantCoeff_X)]
  rfl

theorem diagSubst_powerSeries_subst {R : Type*} [CommRing R] (p : PowerSeries R)
    {g : MvPowerSeries (Fin 2) R} (hg : PowerSeries.HasSubst g) :
    diagSubst (p.subst g) = p.subst (diagSubst g) := by
  rw [diagSubst_def, diagSubst_def]
  exact MvPowerSeries.subst_powerSeriesSubst (MvPowerSeries.hasSubst_of_constantCoeff_zero
    (σ := Fin 2) (a := ![(PowerSeries.X : PowerSeries R), PowerSeries.X]) fun s ↦ by
      fin_cases s <;> exact PowerSeries.constantCoeff_X) hg p

/-- Diagonal sum identity `\eqref{eq:diag-sum}`:
`[x^n] F(x, x) = ∑ m ∈ range (n + 1), [x^(n - m) y^m] F(x, y)`. -/
theorem coeff_diagSubst {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 2) R) (n : ℕ) :
    PowerSeries.coeff n (diagSubst F) =
      ∑ m ∈ Finset.range (n + 1), bivCoeff (n - m) m F := by
  rw [diagSubst_def, PowerSeries.coeff, MvPowerSeries.coeff_subst
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (σ := Fin 2)
      (a := ![(PowerSeries.X : PowerSeries R), PowerSeries.X]) fun s ↦ by
        fin_cases s <;> exact PowerSeries.constantCoeff_X)]
  have hterm (d : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff d F •
        MvPowerSeries.coeff (Finsupp.single () n)
          (d.prod fun s k ↦ (![(PowerSeries.X : PowerSeries R), PowerSeries.X] s) ^ k) =
        if d 0 + d 1 = n then MvPowerSeries.coeff d F else 0 := by
    have hprod : (d.prod fun s k ↦ (![(PowerSeries.X : PowerSeries R), PowerSeries.X] s) ^ k) =
        PowerSeries.X ^ (d 0 + d 1) := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two, pow_add]
      rfl
    rw [hprod]
    change MvPowerSeries.coeff d F • PowerSeries.coeff n (PowerSeries.X ^ (d 0 + d 1)) = _
    rw [PowerSeries.coeff_X_pow]
    split_ifs with h1 h2 h2
    · rw [smul_eq_mul, mul_one]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [smul_zero]
  simp_rw [hterm]
  have hsub : (Function.support fun d : Fin 2 →₀ ℕ ↦
      if d 0 + d 1 = n then MvPowerSeries.coeff d F else 0) ⊆
      ((Finset.range (n + 1)).image fun m ↦ bivIdx (n - m) m : Finset (Fin 2 →₀ ℕ)) := by
    intro d hd
    rw [Function.mem_support] at hd
    have hsum : d 0 + d 1 = n := by
      by_contra hne
      exact hd (ite_eq_right hne)
    rw [Finset.coe_image, Set.mem_image]
    have hd_eq : bivIdx (n - d 1) (d 1) = d := (bivIdx_eq_iff.mpr ⟨by omega, rfl⟩).symm
    exact ⟨d 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), hd_eq⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [bivIdx_apply_zero, bivIdx_apply_one, ite_eq_left (Nat.sub_add_cancel hm'), bivCoeff_def]
  · intro m₁ _ m₂ _ h
    exact ((bivIdx_inj).mp h).2

/-- Canonical `R`-algebra embedding of `R[Y]⟦X⟧` into `MvPowerSeries (Fin 2) R`, mapping
`X ↦ MvPowerSeries.X 0` and `C Polynomial.X ↦ MvPowerSeries.X 1`. -/
noncomputable def polyYToMv (R : Type*) [CommSemiring R] :
    R[X]⟦X⟧ →ₐ[R] MvPowerSeries (Fin 2) R where
  toFun F := mkBiv fun n m ↦ (PowerSeries.coeff n F).coeff m
  map_one' := bivExt fun n m ↦ by
    rw [bivCoeff_mkBiv, bivCoeff_one, PowerSeries.coeff_one]
    split_ifs with h1 h2 h2 <;> simp_all [Polynomial.coeff_one]
  map_mul' F G := bivExt fun n m ↦ by
    rw [bivCoeff_mkBiv, bivCoeff_mul, PowerSeries.coeff_mul,
      ← Polynomial.lcoeff_apply (R := R) m, map_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bivCoeff_mkBiv, bivCoeff_mkBiv]
  map_zero' := bivExt fun n m ↦ by
    simp only [bivCoeff_mkBiv, map_zero, Polynomial.coeff_zero, bivCoeff_zero]
  map_add' F G := bivExt fun n m ↦ by
    simp only [bivCoeff_mkBiv, map_add, Polynomial.coeff_add, bivCoeff_add]
  commutes' r := bivExt fun n m ↦ by
    rw [bivCoeff_mkBiv, PowerSeries.algebraMap_apply, Polynomial.algebraMap_eq,
      PowerSeries.coeff_C, MvPowerSeries.algebraMap_apply, bivCoeff_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hn, hm, Polynomial.coeff_C]

@[simp]
theorem bivCoeff_polyYToMv {R : Type*} [CommSemiring R] (F : R[X]⟦X⟧) (n m : ℕ) :
    bivCoeff n m (polyYToMv R F) = (PowerSeries.coeff n F).coeff m := by
  change bivCoeff n m (mkBiv fun i j ↦ (PowerSeries.coeff i F).coeff j) = _
  exact bivCoeff_mkBiv _ n m

theorem polyYToMv_injective (R : Type*) [CommSemiring R] :
    Function.Injective (polyYToMv R) := by
  intro F G h
  ext n m
  have hnm := congrArg (bivCoeff n m) h
  simpa only [bivCoeff_polyYToMv] using hnm

@[simp]
theorem polyYToMv_X (R : Type*) [CommSemiring R] :
    polyYToMv R (PowerSeries.X : R[X]⟦X⟧) = MvPowerSeries.X 0 := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_polyYToMv, bivCoeff_X_zero, PowerSeries.coeff_X]
  by_cases hn : n = 1 <;> by_cases hm : m = 0 <;> simp [hn, hm, Polynomial.coeff_one]

@[simp]
theorem polyYToMv_C_X (R : Type*) [CommSemiring R] :
    polyYToMv R (PowerSeries.C Polynomial.X : R[X]⟦X⟧) = MvPowerSeries.X 1 := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_polyYToMv, bivCoeff_X_one, PowerSeries.coeff_C]
  by_cases hn : n = 0 <;> by_cases hm : m = 1
  · simp [hn, hm, Polynomial.coeff_X]
  · simp [hn, hm, Polynomial.coeff_X, Ne.symm]
  · simp [hn, hm]
  · simp [hn, hm]

@[simp]
theorem polyYToMv_C_C {R : Type*} [CommSemiring R] (r : R) :
    polyYToMv R (PowerSeries.C (Polynomial.C r)) = MvPowerSeries.C r := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_polyYToMv, bivCoeff_C, PowerSeries.coeff_C]
  by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hn, hm, Polynomial.coeff_C]

@[simp]
theorem polyYToMv_toMvPowerSeries_zero {R : Type*} [CommSemiring R] (w : PowerSeries R) :
    polyYToMv R (w.map Polynomial.C) = w.toMvPowerSeries (0 : Fin 2) := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_polyYToMv, bivCoeff_toMvPowerSeries_zero, PowerSeries.coeff_map,
    Polynomial.coeff_C]

theorem polyYToMv_derivative {R : Type*} [CommRing R] (F : R[X]⟦X⟧) :
    polyYToMv R (d⁄dX F) = MvPowerSeries.pderiv 0 (polyYToMv R F) := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_polyYToMv, bivCoeff_pderiv_zero, PowerSeries.coeff_derivative,
    bivCoeff_polyYToMv, ← Nat.cast_add_one, Polynomial.coeff_mul_natCast, Nat.cast_add_one]

theorem polyYToMv_polyDeriv {R : Type*} [CommRing R] (F : R[X]⟦X⟧) :
    polyYToMv R (PowerSeries.polyDeriv F) = MvPowerSeries.pderiv 1 (polyYToMv R F) := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_polyYToMv, bivCoeff_pderiv_one, PowerSeries.coeff_polyDeriv,
    Polynomial.coeff_derivative, bivCoeff_polyYToMv]

theorem polyYToMv_subst_polyY {R : Type*} [CommRing R] (F : PowerSeries R) {G : R[X]⟦X⟧}
    (hG : PowerSeries.constantCoeff G = 0) :
    polyYToMv R ((F.map Polynomial.C).subst G) = F.subst (polyYToMv R G) := by
  have hGmv : MvPowerSeries.constantCoeff (polyYToMv R G) = 0 := by
    rw [← bivCoeff_zero_zero, bivCoeff_polyYToMv, PowerSeries.coeff_zero_eq_constantCoeff, hG,
      Polynomial.coeff_zero]
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_polyYToMv, PowerSeries.coeff_subst_eq_sum_range _ hG n,
    bivCoeff_subst_powerSeries F hGmv n m, ← Polynomial.lcoeff_apply (R := R) m, map_sum]
  have hvan : ∀ k ∈ Finset.range (n + m + 1), k ∉ Finset.range (n + 1) →
      PowerSeries.coeff k F * bivCoeff n m (polyYToMv R G ^ k) = 0 := by
    intro k _ hnot
    simp only [Finset.mem_range, not_lt] at hnot
    have hk_ord : (n : ℕ∞) < (G ^ k).order :=
      (Nat.cast_lt.mpr (by omega : n < k)).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hG)
    have hc0 : PowerSeries.coeff n (G ^ k) = 0 := PowerSeries.coeff_of_lt_order n hk_ord
    rw [← map_pow (polyYToMv R), bivCoeff_polyYToMv, hc0, Polynomial.coeff_zero, mul_zero]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ n + m + 1)) hvan]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.lcoeff_apply, PowerSeries.coeff_map, ← map_pow (polyYToMv R),
    bivCoeff_polyYToMv, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.coeff_C_mul]

/-- Weighted row sum identity `\eqref{eq:row-sum}` via `PowerSeries.evalY`: when `[X^n] F` has
`y`-degree at most `d`, `[x^n] evalY a F = ∑ m ∈ range (d + 1), [x^n y^m] F * a^m`. -/
theorem coeff_evalY_of_natDegree_le {R : Type*} [CommRing R] (a : R) (F : R[X]⟦X⟧)
    {n d : ℕ} (hd : (PowerSeries.coeff n F).natDegree ≤ d) :
    PowerSeries.coeff n (PowerSeries.evalY a F) =
      ∑ m ∈ Finset.range (d + 1), bivCoeff n m (polyYToMv R F) * a ^ m := by
  rw [PowerSeries.coeff_evalY, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [bivCoeff_polyYToMv]

end BivariateCompositionAndSpecializations

/-! ### Substitution, Unit-Inverse, and Formal Logarithm Helpers -/

section SubstitutionAndUnits

/-- Finite truncation of bivariate substitution `[x^i y^j] F(u, v)` when both `u` and `v` have
vanishing constant term. -/
theorem bivCoeff_subst_finTwo_trunc {R : Type*} [CommRing R] {u v : MvPowerSeries (Fin 2) R}
    (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0)
    (F : MvPowerSeries (Fin 2) R) {i j N : ℕ} (hij : i + j ≤ N) :
    bivCoeff i j (F.subst ![u, v]) =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        bivCoeff a b F * bivCoeff i j (u ^ a * v ^ b) := by
  have hs : MvPowerSeries.HasSubst (σ := Fin 2) ![u, v] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [hu, hv]
  have hprod_eq (d : Fin 2 →₀ ℕ) :
      (d.prod fun s k ↦ (![u, v] s) ^ k) = u ^ d 0 * v ^ d 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
    rfl
  have hvan : ∀ a b : ℕ, N < a ∨ N < b → bivCoeff i j (u ^ a * v ^ b) = 0 := by
    intro a b hab
    have hord : ((a + b : ℕ) : ℕ∞) ≤ (u ^ a * v ^ b).order := by
      have ha : (a : ℕ∞) ≤ (u ^ a).order :=
        MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero a hu
      have hb : (b : ℕ∞) ≤ (v ^ b).order :=
        MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero b hv
      rw [Nat.cast_add]
      exact (add_le_add ha hb).trans MvPowerSeries.le_order_mul
    have hlt : ((bivIdx i j).degree : ℕ∞) < (u ^ a * v ^ b).order :=
      lt_of_lt_of_le (by rw [degree_bivIdx]; exact_mod_cast (by omega : i + j < a + b)) hord
    rw [bivCoeff_def]
    exact MvPowerSeries.coeff_of_lt_order hlt
  rw [bivCoeff_def, MvPowerSeries.coeff_subst hs]
  simp_rw [hprod_eq]
  let S₀ : Finset (Fin 2 →₀ ℕ) :=
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).image fun ab ↦ bivIdx ab.1 ab.2
  have hsub : (Function.support fun d : Fin 2 →₀ ℕ ↦
      MvPowerSeries.coeff d F • MvPowerSeries.coeff (bivIdx i j) (u ^ d 0 * v ^ d 1)) ⊆ S₀ := by
    intro d hd
    rw [Function.mem_support] at hd
    have h01 : d 0 ≤ N ∧ d 1 ≤ N := by
      by_contra hnot
      have hor : N < d 0 ∨ N < d 1 := by omega
      exact hd (by rw [← bivCoeff_def, hvan (d 0) (d 1) hor, smul_zero])
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨(d 0, d 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, (eq_bivIdx d).symm⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image, Finset.sum_product]
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [bivIdx_apply_zero, bivIdx_apply_one, smul_eq_mul, bivCoeff_def, bivCoeff_def]
  · intro x _ y _ hxy
    have h := bivIdx_inj.mp hxy
    exact Prod.ext h.1 h.2

/-- A bivariate power series over `ℚ` with constant coefficient `1` is a unit. -/
theorem isUnit_of_constantCoeff_eq_one {R : Type*} [CommRing R] {f : MvPowerSeries (Fin 2) R}
    (hf : MvPowerSeries.constantCoeff f = 1) : IsUnit f :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)

theorem isUnit_one_sub_X_zero {R : Type*} [CommRing R] :
    IsUnit (1 - MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) :=
  isUnit_of_constantCoeff_eq_one (by simp)

theorem isUnit_one_sub_X_zero_mul_X_one {R : Type*} [CommRing R] :
    IsUnit (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) :=
  isUnit_of_constantCoeff_eq_one (by simp)

theorem isUnit_one_add_X_one_sub_mul {R : Type*} [CommRing R] :
    IsUnit
      (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) :=
  isUnit_of_constantCoeff_eq_one (by simp)

/-- Substitution commutes with `Ring.inverse` on units. -/
theorem subst_ringInverse_of_isUnit {R : Type*} [CommRing R]
    {a : Fin 2 → MvPowerSeries (Fin 2) R} (ha : MvPowerSeries.HasSubst a)
    {u : MvPowerSeries (Fin 2) R} (hu : IsUnit u) :
    (Ring.inverse u).subst a = Ring.inverse (u.subst a) := by
  have hmul : u * Ring.inverse u = 1 := Ring.mul_inverse_cancel u hu
  have h1 : (u.subst a) * (Ring.inverse u).subst a = 1 := by
    rw [← MvPowerSeries.coe_substAlgHom ha, ← map_mul, hmul, map_one]
  have hu' : IsUnit (u.subst a) :=
    isUnit_iff_exists_inv.mpr ⟨(Ring.inverse u).subst a, h1⟩
  exact hu'.mul_left_cancel (h1.trans (Ring.mul_inverse_cancel _ hu').symm)

/-- Coefficient formula for `formalLog (1 - X₀)` over `ℚ`. -/
theorem bivCoeff_formalLog_one_sub_X_zero (n k : ℕ) :
    bivCoeff n k (MvPowerSeries.formalLog (1 - MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)) =
      if k = 0 ∧ n ≠ 0 then -(n : ℚ)⁻¹ else 0 := by
  have hlog : MvPowerSeries.formalLog (1 - MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) =
      (PowerSeries.logOf (1 - PowerSeries.X : PowerSeries ℚ)).toMvPowerSeries (0 : Fin 2) := by
    rw [MvPowerSeries.formalLog_def, sub_sub_cancel_left, PowerSeries.logOf_eq,
      sub_sub_cancel_left]
    have hs : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    have hX0 : MvPowerSeries.HasSubst
        (MvPowerSeries.X ∘ fun _ : Unit ↦ (0 : Fin 2) : Unit → MvPowerSeries (Fin 2) ℚ) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
    rw [PowerSeries.toMvPowerSeries_apply, PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply hs.const hX0]
    congr 1
    funext u
    rw [← MvPowerSeries.coe_substAlgHom hX0, map_neg, MvPowerSeries.coe_substAlgHom hX0,
      PowerSeries.X_apply, MvPowerSeries.subst_X hX0]
    rfl
  have hlog_eq := PowerSeries.logOf_one_sub_C_mul_X (1 : ℚ)
  simp only [map_one, one_mul] at hlog_eq
  rw [hlog, hlog_eq, bivCoeff_toMvPowerSeries_zero, PowerSeries.coeff_mk]
  by_cases hk : k = 0 <;> by_cases hn : n = 0 <;> simp [hk, hn, smul_eq_mul]

/-- Coefficient formula for `formalLog (1 - X₁)` over `ℚ`. -/
theorem bivCoeff_formalLog_one_sub_X_one (n k : ℕ) :
    bivCoeff n k (MvPowerSeries.formalLog (1 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)) =
      if n = 0 ∧ k ≠ 0 then -(k : ℚ)⁻¹ else 0 := by
  have hlog : MvPowerSeries.formalLog (1 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) =
      (PowerSeries.logOf (1 - PowerSeries.X : PowerSeries ℚ)).toMvPowerSeries (1 : Fin 2) := by
    rw [MvPowerSeries.formalLog_def, sub_sub_cancel_left, PowerSeries.logOf_eq,
      sub_sub_cancel_left]
    have hs : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    have hX1 : MvPowerSeries.HasSubst
        (MvPowerSeries.X ∘ fun _ : Unit ↦ (1 : Fin 2) : Unit → MvPowerSeries (Fin 2) ℚ) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
    rw [PowerSeries.toMvPowerSeries_apply, PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply hs.const hX1]
    congr 1
    funext u
    rw [← MvPowerSeries.coe_substAlgHom hX1, map_neg, MvPowerSeries.coe_substAlgHom hX1,
      PowerSeries.X_apply, MvPowerSeries.subst_X hX1]
    rfl
  have hlog_eq := PowerSeries.logOf_one_sub_C_mul_X (1 : ℚ)
  simp only [map_one, one_mul] at hlog_eq
  rw [hlog, hlog_eq, bivCoeff_toMvPowerSeries_one, PowerSeries.coeff_mk]
  by_cases hn : n = 0 <;> by_cases hk : k = 0 <;> simp [hn, hk, smul_eq_mul]

private lemma X_zero_pow_mul_X_one_pow_eq_monomial {R : Type*} [CommRing R] (a b : ℕ) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b =
      MvPowerSeries.monomial (bivIdx a b) 1 := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_X_zero_pow_mul, ← mul_one (MvPowerSeries.X 1 ^ b : MvPowerSeries (Fin 2) R),
    bivCoeff_X_one_pow_mul, bivCoeff_monomial]
  by_cases hna : n = a <;> by_cases hmb : m = b <;> simp [hna, hmb] <;> omega

private lemma neg_X_pow_eq_C_mul {R : Type*} [CommRing R] (u : MvPowerSeries (Fin 2) R) (k : ℕ) :
    (-u) ^ k = MvPowerSeries.C ((-1 : R) ^ k) * u ^ k := by
  rw [neg_pow, map_pow, map_neg, map_one]

/-- Coefficient formula under negating the first variable:
`[x^n y^m] F(-x, y) = (-1)^n [x^n y^m] F`. -/
theorem bivCoeff_subst_neg_X_zero {R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    bivCoeff n m (F.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1]) =
      (-1 : R) ^ n * bivCoeff n m F := by
  have hs : MvPowerSeries.HasSubst (σ := Fin 2)
      ![-(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 1] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  rw [bivCoeff_def, MvPowerSeries.coeff_subst hs]
  have hterm (d : Fin 2 →₀ ℕ) :
      (d.prod fun s k ↦ (![-(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R),
        MvPowerSeries.X 1] s) ^ k) =
        MvPowerSeries.C ((-1 : R) ^ d 0) * MvPowerSeries.monomial d 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [neg_X_pow_eq_C_mul, mul_assoc, X_zero_pow_mul_X_one_pow_eq_monomial, ← eq_bivIdx d]
  rw [finsum_eq_single _ (bivIdx n m)]
  · rw [hterm, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial_same, mul_one,
      bivIdx_apply_zero, smul_eq_mul, mul_comm, bivCoeff_def]
  · intro d hd
    rw [hterm, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, ite_eq_right hd.symm,
      mul_zero, smul_zero]

/-- Coefficient formula under negating the second variable:
`[x^n y^m] F(x, -y) = (-1)^m [x^n y^m] F`. -/
theorem bivCoeff_subst_neg_X_one {R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    bivCoeff n m (F.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1]) =
      (-1 : R) ^ m * bivCoeff n m F := by
  have hs : MvPowerSeries.HasSubst (σ := Fin 2)
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R), -MvPowerSeries.X 1] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  rw [bivCoeff_def, MvPowerSeries.coeff_subst hs]
  have hterm (d : Fin 2 →₀ ℕ) :
      (d.prod fun s k ↦ (![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R),
        -MvPowerSeries.X 1] s) ^ k) =
        MvPowerSeries.C ((-1 : R) ^ d 1) * MvPowerSeries.monomial d 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [neg_X_pow_eq_C_mul, mul_left_comm, X_zero_pow_mul_X_one_pow_eq_monomial, ← eq_bivIdx d]
  rw [finsum_eq_single _ (bivIdx n m)]
  · rw [hterm, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial_same, mul_one,
      bivIdx_apply_one, smul_eq_mul, mul_comm, bivCoeff_def]
  · intro d hd
    rw [hterm, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, ite_eq_right hd.symm,
      mul_zero, smul_zero]

end SubstitutionAndUnits

/-! ### Even and Odd Row / Column Extraction Operators -/

section ParityExtraction

variable {R : Type*}

/-- Even-row extraction $\sum_{n \ge 0, m \ge 0} f(2n, m) x^n y^m$. -/
noncomputable def evenRowExtract (F : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  mkBiv fun n m ↦ F (bivIdx (2 * n) m)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.evenRowExtract`. -/
theorem evenRowExtract_def (F : MvPowerSeries (Fin 2) R) :
    evenRowExtract F = mkBiv fun n m ↦ F (bivIdx (2 * n) m) := by rfl

/-- Even-column extraction $\sum_{n \ge 0, m \ge 0} f(n, 2m) x^n y^m$. -/
noncomputable def evenColExtract (F : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  mkBiv fun n m ↦ F (bivIdx n (2 * m))

/-- Definitional unfolding of `Papers.arxiv_2602_07822.evenColExtract`. -/
theorem evenColExtract_def (F : MvPowerSeries (Fin 2) R) :
    evenColExtract F = mkBiv fun n m ↦ F (bivIdx n (2 * m)) := by rfl

/-- Zero-based odd-row extraction $\sum_{n \ge 0, m \ge 0} f(2n + 1, m) x^n y^m$, corresponding
analytically to $\frac{F(\sqrt{x}, y) - F(-\sqrt{x}, y)}{2\sqrt{x}}$. -/
noncomputable def oddRowZeroBasedExtract (F : MvPowerSeries (Fin 2) R) :
    MvPowerSeries (Fin 2) R :=
  mkBiv fun n m ↦ F (bivIdx (2 * n + 1) m)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.oddRowZeroBasedExtract`. -/
theorem oddRowZeroBasedExtract_def (F : MvPowerSeries (Fin 2) R) :
    oddRowZeroBasedExtract F = mkBiv fun n m ↦ F (bivIdx (2 * n + 1) m) := by rfl

/-- Shifted odd-row extraction $\sum_{n \ge 1, m \ge 0} f(2n - 1, m) x^n y^m$, corresponding
analytically to $\frac{\sqrt{x}(F(\sqrt{x}, y) - F(-\sqrt{x}, y))}{2}$. -/
noncomputable def oddRowExtract [Zero R] (F : MvPowerSeries (Fin 2) R) :
    MvPowerSeries (Fin 2) R :=
  mkBiv fun n m ↦ if n = 0 then 0 else F (bivIdx (2 * n - 1) m)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.oddRowExtract`. -/
theorem oddRowExtract_def [Zero R] (F : MvPowerSeries (Fin 2) R) :
    oddRowExtract F = mkBiv fun n m ↦ if n = 0 then 0 else F (bivIdx (2 * n - 1) m) := by rfl

/-- Zero-based odd-column extraction $\sum_{n \ge 0, m \ge 0} f(n, 2m + 1) x^n y^m$, corresponding
analytically to $\frac{F(x, \sqrt{y}) - F(x, -\sqrt{y})}{2\sqrt{y}}$. -/
noncomputable def oddColZeroBasedExtract (F : MvPowerSeries (Fin 2) R) :
    MvPowerSeries (Fin 2) R :=
  mkBiv fun n m ↦ F (bivIdx n (2 * m + 1))

/-- Definitional unfolding of `Papers.arxiv_2602_07822.oddColZeroBasedExtract`. -/
theorem oddColZeroBasedExtract_def (F : MvPowerSeries (Fin 2) R) :
    oddColZeroBasedExtract F = mkBiv fun n m ↦ F (bivIdx n (2 * m + 1)) := by rfl

/-- Shifted odd-column extraction $\sum_{n \ge 0, m \ge 1} f(n, 2m - 1) x^n y^m$, corresponding
analytically to $\frac{\sqrt{y}(F(x, \sqrt{y}) - F(x, -\sqrt{y}))}{2}$. -/
noncomputable def oddColExtract [Zero R] (F : MvPowerSeries (Fin 2) R) :
    MvPowerSeries (Fin 2) R :=
  mkBiv fun n m ↦ if m = 0 then 0 else F (bivIdx n (2 * m - 1))

/-- Definitional unfolding of `Papers.arxiv_2602_07822.oddColExtract`. -/
theorem oddColExtract_def [Zero R] (F : MvPowerSeries (Fin 2) R) :
    oddColExtract F = mkBiv fun n m ↦ if m = 0 then 0 else F (bivIdx n (2 * m - 1)) := by rfl

section SemiringParity

variable [Semiring R]

@[simp, grind =]
theorem bivCoeff_evenRowExtract (F : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    bivCoeff n m (evenRowExtract F) = bivCoeff (2 * n) m F := by
  rw [evenRowExtract_def, bivCoeff_mkBiv, bivCoeff_def, MvPowerSeries.coeff_apply]

@[simp, grind =]
theorem bivCoeff_evenColExtract (F : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    bivCoeff n m (evenColExtract F) = bivCoeff n (2 * m) F := by
  rw [evenColExtract_def, bivCoeff_mkBiv, bivCoeff_def, MvPowerSeries.coeff_apply]

@[simp, grind =]
theorem bivCoeff_oddRowZeroBasedExtract (F : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    bivCoeff n m (oddRowZeroBasedExtract F) = bivCoeff (2 * n + 1) m F := by
  rw [oddRowZeroBasedExtract_def, bivCoeff_mkBiv, bivCoeff_def, MvPowerSeries.coeff_apply]

@[simp, grind =]
theorem bivCoeff_oddRowExtract (F : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    bivCoeff n m (oddRowExtract F) = if n = 0 then 0 else bivCoeff (2 * n - 1) m F := by
  rw [oddRowExtract_def, bivCoeff_mkBiv, bivCoeff_def, MvPowerSeries.coeff_apply]

@[simp, grind =]
theorem bivCoeff_oddColZeroBasedExtract (F : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    bivCoeff n m (oddColZeroBasedExtract F) = bivCoeff n (2 * m + 1) F := by
  rw [oddColZeroBasedExtract_def, bivCoeff_mkBiv, bivCoeff_def, MvPowerSeries.coeff_apply]

@[simp, grind =]
theorem bivCoeff_oddColExtract (F : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    bivCoeff n m (oddColExtract F) = if m = 0 then 0 else bivCoeff n (2 * m - 1) F := by
  rw [oddColExtract_def, bivCoeff_mkBiv, bivCoeff_def, MvPowerSeries.coeff_apply]

/-- Shifted odd-row extraction equals `X₀ * oddRowZeroBasedExtract F`. -/
theorem oddRowExtract_eq_X_zero_mul (F : MvPowerSeries (Fin 2) R) :
    oddRowExtract F = MvPowerSeries.X 0 * oddRowZeroBasedExtract F := by
  refine bivExt fun n m ↦ ?_
  cases n with
  | zero =>
    rw [bivCoeff_oddRowExtract, ite_eq_left rfl, bivCoeff_zero_X_zero_mul]
  | succ k =>
    rw [bivCoeff_oddRowExtract, ite_eq_right (Nat.succ_ne_zero k), bivCoeff_X_zero_mul,
      bivCoeff_oddRowZeroBasedExtract, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- Shifted odd-column extraction equals `X₁ * oddColZeroBasedExtract F`. -/
theorem oddColExtract_eq_X_one_mul (F : MvPowerSeries (Fin 2) R) :
    oddColExtract F = MvPowerSeries.X 1 * oddColZeroBasedExtract F := by
  refine bivExt fun n m ↦ ?_
  cases m with
  | zero =>
    rw [bivCoeff_oddColExtract, ite_eq_left rfl, bivCoeff_zero_X_one_mul]
  | succ k =>
    rw [bivCoeff_oddColExtract, ite_eq_right (Nat.succ_ne_zero k), bivCoeff_X_one_mul,
      bivCoeff_oddColZeroBasedExtract, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

end SemiringParity

section CommRingRatParity

variable [CommRing R]

private lemma coeff_subst_sq_X_zero (F : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    bivCoeff n m (F.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1]) =
      if Even n then bivCoeff (n / 2) m F else 0 := by
  have hs : MvPowerSeries.HasSubst (σ := Fin 2)
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ 2, MvPowerSeries.X 1] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  rw [bivCoeff_def, MvPowerSeries.coeff_subst hs]
  have hprod (d : Fin 2 →₀ ℕ) :
      (d.prod fun s k ↦ (![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ 2,
        MvPowerSeries.X 1] s) ^ k) = MvPowerSeries.monomial (bivIdx (2 * d 0) (d 1)) 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul]
    exact X_zero_pow_mul_X_one_pow_eq_monomial (2 * d 0) (d 1)
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := hn
    rw [finsum_eq_single _ (bivIdx ((k + k) / 2) m)]
    · rw [hprod, bivIdx_apply_zero, bivIdx_apply_one, show 2 * ((k + k) / 2) = k + k by omega,
        MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one, bivCoeff_def]
    · intro d hd
      rw [hprod, MvPowerSeries.coeff_monomial, ite_eq_right, smul_zero]
      intro heq
      rcases bivIdx_inj.mp heq with ⟨h0, h1⟩
      exact hd (bivIdx_eq_iff.mpr ⟨by omega, h1.symm⟩)
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [hprod, MvPowerSeries.coeff_monomial, ite_eq_right, smul_zero]
    intro heq
    rcases bivIdx_inj.mp heq with ⟨h0, _⟩
    exact hn ⟨d 0, by omega⟩

private lemma coeff_subst_sq_X_one (F : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    bivCoeff n m (F.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2]) =
      if Even m then bivCoeff n (m / 2) F else 0 := by
  have hs : MvPowerSeries.HasSubst (σ := Fin 2)
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 1 ^ 2] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  rw [bivCoeff_def, MvPowerSeries.coeff_subst hs]
  have hprod (d : Fin 2 →₀ ℕ) :
      (d.prod fun s k ↦ (![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R),
        MvPowerSeries.X 1 ^ 2] s) ^ k) = MvPowerSeries.monomial (bivIdx (d 0) (2 * d 1)) 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul]
    exact X_zero_pow_mul_X_one_pow_eq_monomial (d 0) (2 * d 1)
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := hm
    rw [finsum_eq_single _ (bivIdx n ((k + k) / 2))]
    · rw [hprod, bivIdx_apply_zero, bivIdx_apply_one, show 2 * ((k + k) / 2) = k + k by omega,
        MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one, bivCoeff_def]
    · intro d hd
      rw [hprod, MvPowerSeries.coeff_monomial, ite_eq_right, smul_zero]
      intro heq
      rcases bivIdx_inj.mp heq with ⟨h0, h1⟩
      exact hd (bivIdx_eq_iff.mpr ⟨h0.symm, by omega⟩)
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [hprod, MvPowerSeries.coeff_monomial, ite_eq_right, smul_zero]
    intro heq
    rcases bivIdx_inj.mp heq with ⟨_, h1⟩
    exact hm ⟨d 1, by omega⟩

variable [Algebra ℚ R]

private lemma bivCoeff_rat_smul (q : ℚ) (n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n m (q • f) = algebraMap ℚ R q * bivCoeff n m f := by
  rw [← algebraMap_smul R q f, bivCoeff_smul]

private lemma rat_half_mul_two : algebraMap ℚ R (1 / 2) * 2 = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
  norm_num

/-- Even-row identity $(F_{\mathrm{even\text{-}row}})(x^2, y) = \frac{F(x, y) + F(-x, y)}{2}$. -/
theorem evenRowExtract_subst_sq (F : MvPowerSeries (Fin 2) R) :
    (evenRowExtract F).subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      (1 / 2 : ℚ) • (F + F.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1]) := by
  refine bivExt fun n m ↦ ?_
  rw [coeff_subst_sq_X_zero, bivCoeff_rat_smul, bivCoeff_add, bivCoeff_subst_neg_X_zero]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · split_ifs with he
    · rw [show (k + k) / 2 = k by omega, bivCoeff_evenRowExtract, ← two_mul k,
        pow_mul, neg_one_sq, one_pow, one_mul]
      linear_combination -(bivCoeff (2 * k) m F) * (rat_half_mul_two (R := R))
    · exact absurd ⟨k, rfl⟩ he
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩), pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
    ring

/-- Even-column identity $(F_{\mathrm{even\text{-}col}})(x, y^2) = \frac{F(x, y) + F(x, -y)}{2}$. -/
theorem evenColExtract_subst_sq (F : MvPowerSeries (Fin 2) R) :
    (evenColExtract F).subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      (1 / 2 : ℚ) • (F + F.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1]) := by
  refine bivExt fun n m ↦ ?_
  rw [coeff_subst_sq_X_one, bivCoeff_rat_smul, bivCoeff_add, bivCoeff_subst_neg_X_one]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · split_ifs with he
    · rw [show (k + k) / 2 = k by omega, bivCoeff_evenColExtract, ← two_mul k,
        pow_mul, neg_one_sq, one_pow, one_mul]
      linear_combination -(bivCoeff n (2 * k) F) * (rat_half_mul_two (R := R))
    · exact absurd ⟨k, rfl⟩ he
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩), pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
    ring

/-- Shifted odd-row identity:
`X₀ * oddRowZeroBasedExtract(F)(x^2, y) = (F(x, y) - F(-x, y)) / 2`. -/
theorem X_zero_mul_oddRowZeroBasedExtract_subst_sq (F : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.X 0 *
        (oddRowZeroBasedExtract F).subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      (1 / 2 : ℚ) • (F - F.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1]) := by
  refine bivExt fun n m ↦ ?_
  cases n with
  | zero =>
    rw [bivCoeff_zero_X_zero_mul, bivCoeff_rat_smul, bivCoeff_sub, bivCoeff_subst_neg_X_zero,
      pow_zero, one_mul, sub_self, mul_zero]
  | succ r =>
    rw [bivCoeff_X_zero_mul, coeff_subst_sq_X_zero, bivCoeff_rat_smul, bivCoeff_sub,
      bivCoeff_subst_neg_X_zero]
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · split_ifs with he
      · rw [show (k + k) / 2 = k by omega, bivCoeff_oddRowZeroBasedExtract, ← two_mul k,
          pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
        linear_combination -(bivCoeff (2 * k + 1) m F) * (rat_half_mul_two (R := R))
      · exact absurd ⟨k, rfl⟩ he
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩), show 2 * k + 1 + 1 = 2 * (k + 1)
        by omega, pow_mul, neg_one_sq, one_pow, one_mul, sub_self, mul_zero]

/-- Shifted odd-row identity for `oddRowExtract`:
`oddRowExtract(F)(x^2, y) = x * (F(x, y) - F(-x, y)) / 2`. -/
theorem oddRowExtract_subst_sq (F : MvPowerSeries (Fin 2) R) :
    (oddRowExtract F).subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      MvPowerSeries.X 0 *
        ((1 / 2 : ℚ) • (F - F.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1])) := by
  have hs : MvPowerSeries.HasSubst (σ := Fin 2)
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ 2, MvPowerSeries.X 1] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  rw [oddRowExtract_eq_X_zero_mul, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs]
  simp only [Matrix.cons_val_zero]
  nth_rw 1 [pow_two]
  rw [mul_assoc, X_zero_mul_oddRowZeroBasedExtract_subst_sq]

/-- Shifted odd-column identity:
`X₁ * oddColZeroBasedExtract(F)(x, y^2) = (F(x, y) - F(x, -y)) / 2`. -/
theorem X_one_mul_oddColZeroBasedExtract_subst_sq (F : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.X 1 *
        (oddColZeroBasedExtract F).subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      (1 / 2 : ℚ) • (F - F.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1]) := by
  refine bivExt fun n m ↦ ?_
  cases m with
  | zero =>
    rw [bivCoeff_zero_X_one_mul, bivCoeff_rat_smul, bivCoeff_sub, bivCoeff_subst_neg_X_one,
      pow_zero, one_mul, sub_self, mul_zero]
  | succ r =>
    rw [bivCoeff_X_one_mul, coeff_subst_sq_X_one, bivCoeff_rat_smul, bivCoeff_sub,
      bivCoeff_subst_neg_X_one]
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · split_ifs with he
      · rw [show (k + k) / 2 = k by omega, bivCoeff_oddColZeroBasedExtract, ← two_mul k,
          pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
        linear_combination -(bivCoeff n (2 * k + 1) F) * (rat_half_mul_two (R := R))
      · exact absurd ⟨k, rfl⟩ he
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩), show 2 * k + 1 + 1 = 2 * (k + 1)
        by omega, pow_mul, neg_one_sq, one_pow, one_mul, sub_self, mul_zero]

/-- Shifted odd-column identity for `oddColExtract`:
`oddColExtract(F)(x, y^2) = y * (F(x, y) - F(x, -y)) / 2`. -/
theorem oddColExtract_subst_sq (F : MvPowerSeries (Fin 2) R) :
    (oddColExtract F).subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      MvPowerSeries.X 1 *
        ((1 / 2 : ℚ) • (F - F.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1])) := by
  have hs : MvPowerSeries.HasSubst (σ := Fin 2)
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 1 ^ 2] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  rw [oddColExtract_eq_X_one_mul, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  nth_rw 1 [pow_two]
  rw [mul_assoc, X_one_mul_oddColZeroBasedExtract_subst_sq]

end CommRingRatParity

end ParityExtraction

end Papers.arxiv_2602_07822
