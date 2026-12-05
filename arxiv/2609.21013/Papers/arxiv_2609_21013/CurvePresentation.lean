module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet-Hoang Tran, Thieu N. Vo,
   and Tan M. Nguyen, "A one-dimensional coherent domain with non-Prüfer integral
   closure", arXiv:2609.21013 (v1), https://arxiv.org/abs/2609.21013v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Papers.arxiv_2609_21013.PlaneCurves

/-!
# Presentation and Direct-Sum Decomposition of Plane-Curve Power Series

This module establishes the bivariate power series presentation and free module decomposition
for `Papers.arxiv_2609_21013.curveSubalgebra k n` and `Papers.arxiv_2609_21013.curveDomain n`.

## Main declarations

- `Papers.arxiv_2609_21013.hasSubst_curveEval`, `Papers.arxiv_2609_21013.curveEvalAlgHom`,
  `Papers.arxiv_2609_21013.curveEvalAlgHom_def`,
  `Papers.arxiv_2609_21013.curveEvalAlgHom_X_zero`,
  `Papers.arxiv_2609_21013.curveEvalAlgHom_X_one`,
  `Papers.arxiv_2609_21013.curveEvalAlgHom_C`,
  `Papers.arxiv_2609_21013.curveEvalAlgHom_mem_curveSubalgebra`,
  `Papers.arxiv_2609_21013.range_curveEvalAlgHom`: the evaluation homomorphism
  $k[[X_0, X_1]] \to k[[t]]$ sending $(X_0, X_1) \mapsto (t^n, t^{n+1})$ and identification of
  its range with $k[[t^n, t^{n+1}]]$.
- `Papers.arxiv_2609_21013.ker_curveEvalAlgHom`,
  `Papers.arxiv_2609_21013.curveEvalCodRestrict`,
  `Papers.arxiv_2609_21013.curveEvalCodRestrict_def`,
  `Papers.arxiv_2609_21013.coe_curveEvalCodRestrict`,
  `Papers.arxiv_2609_21013.surjective_curveEvalCodRestrict`,
  `Papers.arxiv_2609_21013.curvePresentationAlgEquiv`,
  `Papers.arxiv_2609_21013.curvePresentationAlgEquiv_mk`,
  `Papers.arxiv_2609_21013.curveDomainPresentationAlgEquiv`,
  `Papers.arxiv_2609_21013.coe_curveDomainPresentationAlgEquiv_mk`: kernel identification
  $(X_1^n - X_0^{n+1})$ and the resulting presentation
  $k[[X_0, X_1]] / (X_1^n - X_0^{n+1}) \simeq_k k[[t^n, t^{n+1}]]$.
- `Papers.arxiv_2609_21013.instAlgebraPowerSubalgebraCurveSubalgebra`,
  `Papers.arxiv_2609_21013.coe_smul_powerSubalgebra_curveSubalgebra`,
  `Papers.arxiv_2609_21013.curveDirectSumLinearEquiv`,
  `Papers.arxiv_2609_21013.coe_curveDirectSumLinearEquiv_apply`,
  `Papers.arxiv_2609_21013.coeff_curveDirectSumLinearEquiv_symm_apply`,
  `Papers.arxiv_2609_21013.curveDirectSumEquiv`,
  `Papers.arxiv_2609_21013.coe_curveDirectSumEquiv_lof`,
  `Papers.arxiv_2609_21013.curveDomainDirectSumEquiv`,
  `Papers.arxiv_2609_21013.coe_curveDomainDirectSumEquiv_lof`: the free rank-$n$ direct-sum
  decomposition $k[[t^n, t^{n+1}]] = \bigoplus_{r=0}^{n-1} t^{r(n+1)} k[[t^n]]$.

## Source correspondence

Formalizes lines 8–9 and 29–56 of `core.tex` (`arXiv:2609.21013v1`, and `\label{eq:curve-facts}`):

- Section 2 setup ($A_n$ as the image of $\mathbb{Q}[[X, Y]]$ under $(X, Y) \mapsto (t^n,
  t^{n+1})$): `Papers.arxiv_2609_21013.curveEvalAlgHom`,
  `Papers.arxiv_2609_21013.range_curveEvalAlgHom`.
- `\label{lem:curves}` and `\label{eq:curve-facts}` (direct-sum decomposition and quotient
  presentation): `Papers.arxiv_2609_21013.ker_curveEvalAlgHom`,
  `Papers.arxiv_2609_21013.curvePresentationAlgEquiv`,
  `Papers.arxiv_2609_21013.curveDomainPresentationAlgEquiv`,
  `Papers.arxiv_2609_21013.curveDirectSumLinearEquiv`,
  `Papers.arxiv_2609_21013.curveDomainDirectSumEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21013

open scoped DirectSum

/-! ### Evaluation morphism $k[[X_0, X_1]] \to k[[t]]$ onto $k[[t^n, t^{n+1}]]$ -/

section Evaluation

/-- Substitutability of $(t^n, t^{n+1})$ into bivariate formal power series for $n \ge 1$. -/
theorem hasSubst_curveEval (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    MvPowerSeries.HasSubst
      (![(PowerSeries.X : PowerSeries k) ^ n, (PowerSeries.X : PowerSeries k) ^ (n + 1)]) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ ?_
  fin_cases s
  · change PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries k) ^ n) = 0
    simp [Nat.ne_of_gt hn]
  · change PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries k) ^ (n + 1)) = 0
    simp

/-- The $k$-algebra homomorphism $k[[X, Y]] \to k[[t]]$ substituting $(X, Y) \mapsto (t^n,
t^{n+1})$ for $n \ge 1$. -/
noncomputable def curveEvalAlgHom (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    MvPowerSeries (Fin 2) k →ₐ[k] PowerSeries k :=
  MvPowerSeries.substAlgHom (hasSubst_curveEval k hn)

/-- Unfolding equation for `curveEvalAlgHom`. -/
theorem curveEvalAlgHom_def (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    curveEvalAlgHom k hn = MvPowerSeries.substAlgHom (hasSubst_curveEval k hn) := by
  rfl

@[simp, grind =]
theorem curveEvalAlgHom_X_zero (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    curveEvalAlgHom k hn (MvPowerSeries.X 0) = (PowerSeries.X : PowerSeries k) ^ n := by
  rw [curveEvalAlgHom_def, MvPowerSeries.substAlgHom_X]
  rfl

@[simp, grind =]
theorem curveEvalAlgHom_X_one (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    curveEvalAlgHom k hn (MvPowerSeries.X 1) = (PowerSeries.X : PowerSeries k) ^ (n + 1) := by
  rw [curveEvalAlgHom_def, MvPowerSeries.substAlgHom_X]
  rfl

@[simp, grind =]
theorem curveEvalAlgHom_C (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) (r : k) :
    curveEvalAlgHom k hn (MvPowerSeries.C r) = PowerSeries.C r :=
  (curveEvalAlgHom k hn).commutes r

private noncomputable def pairExp (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b

private lemma pairExp_zero (a b : ℕ) : pairExp a b 0 = a := by
  simp [pairExp]

private lemma pairExp_one (a b : ℕ) : pairExp a b 1 = b := by
  simp [pairExp]

private lemma eq_pairExp (d : Fin 2 →₀ ℕ) : d = pairExp (d 0) (d 1) := by
  ext i
  fin_cases i <;> simp [pairExp]

private lemma mod_add_mul_succ {n x y : ℕ} (hy : y < n) :
    (x * n + y * (n + 1)) % n = y := by
  have hrew : x * n + y * (n + 1) = (x + y) * n + y := by ring
  rw [hrew, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hy]

private lemma coeff_curveEvalAlgHom_finsum {k : Type*} [CommRing k] {n : ℕ} (hn : 1 ≤ n)
    (F : MvPowerSeries (Fin 2) k) (m : ℕ) :
    PowerSeries.coeff m (curveEvalAlgHom k hn F) =
      ∑ᶠ d : Fin 2 →₀ ℕ,
        if d 0 * n + d 1 * (n + 1) = m then MvPowerSeries.coeff d F else 0 := by
  rw [PowerSeries.coeff, curveEvalAlgHom_def, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.coeff_subst (hasSubst_curveEval k hn)]
  refine finsum_congr fun d ↦ ?_
  have hprod :
      (d.prod fun s e ↦
        (![(PowerSeries.X : PowerSeries k) ^ n,
          (PowerSeries.X : PowerSeries k) ^ (n + 1)] s) ^ e) =
        (PowerSeries.X : PowerSeries k) ^ (d 0 * n + d 1 * (n + 1)) := by
    rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← pow_mul,
      ← pow_add, Nat.mul_comm]
  rw [hprod, PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_X_pow]
  by_cases hm_eq : d 0 * n + d 1 * (n + 1) = m
  · simp [hm_eq]
  · have hne : m ≠ d 0 * n + d 1 * (n + 1) := fun h ↦ hm_eq h.symm
    simp [hm_eq, hne]

/-- Every image of `curveEvalAlgHom` lies in `curveSubalgebra k n`. -/
theorem curveEvalAlgHom_mem_curveSubalgebra (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n)
    (F : MvPowerSeries (Fin 2) k) :
    curveEvalAlgHom k hn F ∈ curveSubalgebra k n := by
  rw [mem_curveSubalgebra_iff]
  intro m hm
  rw [coeff_curveEvalAlgHom_finsum hn F m]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  rw [ite_eq_right]
  intro heq
  exact hm (heq ▸ add_mem
    (mul_mem_curveSemigroup n (d 0)) (mul_succ_mem_curveSemigroup n (d 1)))

private lemma coeff_curveEvalAlgHom_of_deg_lt {k : Type*} [CommRing k] {n : ℕ} (hn : 1 ≤ n)
    {R : MvPowerSeries (Fin 2) k}
    (hR : ∀ d : Fin 2 →₀ ℕ, n ≤ d 1 → MvPowerSeries.coeff d R = 0)
    (a : ℕ) {b : ℕ} (hb : b < n) :
    PowerSeries.coeff (a * n + b * (n + 1)) (curveEvalAlgHom k hn R) =
      MvPowerSeries.coeff (pairExp a b) R := by
  rw [coeff_curveEvalAlgHom_finsum hn R (a * n + b * (n + 1)),
    finsum_eq_single _ (pairExp a b)]
  · simp [pairExp_zero, pairExp_one]
  · intro d hd
    split_ifs with heq
    · by_cases hd1 : n ≤ d 1
      · exact hR d hd1
      · push Not at hd1
        have hmod := congrArg (· % n) heq
        rw [mod_add_mul_succ hd1, mod_add_mul_succ hb] at hmod
        have ha_eq : d 0 = a := by
          rw [hmod] at heq
          exact Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel heq)
        exact absurd (by rw [eq_pairExp d, ha_eq, hmod]) hd
    · rfl

/-- For $n \ge 1$, the image of $k[[X, Y]] \to k[[t]]$ under $(X, Y) \mapsto (t^n, t^{n+1})$ is
precisely `curveSubalgebra k n` ($k[[t^n, t^{n+1}]]$). -/
theorem range_curveEvalAlgHom (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    (curveEvalAlgHom k hn).range = curveSubalgebra k n := by
  ext φ
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨F, rfl⟩
    exact curveEvalAlgHom_mem_curveSubalgebra k hn F
  · intro hφ
    let R : MvPowerSeries (Fin 2) k := fun d ↦
      if d 1 < n then PowerSeries.coeff (d 0 * n + d 1 * (n + 1)) φ else 0
    have hR_deg : ∀ d : Fin 2 →₀ ℕ, n ≤ d 1 → MvPowerSeries.coeff d R = 0 := by
      intro d hd
      change (if d 1 < n then _ else 0) = 0
      rw [ite_eq_right (not_lt.mpr hd)]
    refine ⟨R, ?_⟩
    ext m
    by_cases hm : m ∈ curveSemigroup n
    · have hdiv : m % n ≤ m / n := mod_le_div_of_mem_curveSemigroup hn hm
      have hdecomp : m = (m / n - m % n) * n + (m % n) * (n + 1) := by
        have h1 : (m / n - m % n) * n + (m % n) * n = (m / n) * n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hdiv]
        have h2 := Nat.div_add_mod' m n
        linarith
      have hlt : m % n < n := Nat.mod_lt m hn
      conv_lhs => rw [hdecomp]
      rw [coeff_curveEvalAlgHom_of_deg_lt hn hR_deg (m / n - m % n) hlt]
      change (if (pairExp (m / n - m % n) (m % n)) 1 < n then _ else 0) = _
      simp only [pairExp_zero, pairExp_one, hlt, ↓reduceIte, ← hdecomp]
    · rw [mem_curveSubalgebra_iff.mp (curveEvalAlgHom_mem_curveSubalgebra k hn R) m hm,
        mem_curveSubalgebra_iff.mp hφ m hm]

end Evaluation

/-! ### Presentation $k[[X, Y]] / (Y^n - X^{n+1}) \cong k[[t^n, t^{n+1}]]$ -/

section Presentation

private noncomputable def curveDivQuot {k : Type*} [CommRing k] (n : ℕ)
    (F : MvPowerSeries (Fin 2) k) : MvPowerSeries (Fin 2) k :=
  fun d ↦
    ∑ j ∈ Finset.range (d 0 / (n + 1) + 1),
      MvPowerSeries.coeff (pairExp (d 0 - j * (n + 1)) (d 1 + (j + 1) * n)) F

private lemma coeff_curveDivQuot {k : Type*} [CommRing k] (n : ℕ)
    (F : MvPowerSeries (Fin 2) k) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (curveDivQuot n F) =
      ∑ j ∈ Finset.range (d 0 / (n + 1) + 1),
        MvPowerSeries.coeff (pairExp (d 0 - j * (n + 1)) (d 1 + (j + 1) * n)) F :=
  rfl

private noncomputable def curveDivRem {k : Type*} [CommRing k] (n : ℕ)
    (F : MvPowerSeries (Fin 2) k) : MvPowerSeries (Fin 2) k :=
  fun d ↦
    if d 1 < n then
      ∑ j ∈ Finset.range (d 0 / (n + 1) + 1),
        MvPowerSeries.coeff (pairExp (d 0 - j * (n + 1)) (d 1 + j * n)) F
    else 0

private lemma coeff_curveDivRem {k : Type*} [CommRing k] (n : ℕ)
    (F : MvPowerSeries (Fin 2) k) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (curveDivRem n F) =
      if d 1 < n then
        ∑ j ∈ Finset.range (d 0 / (n + 1) + 1),
          MvPowerSeries.coeff (pairExp (d 0 - j * (n + 1)) (d 1 + j * n)) F
      else 0 :=
  rfl

private lemma coeff_X_pow_mul_fin2 {k : Type*} [CommRing k] (i : Fin 2) (m : ℕ)
    (Q : MvPowerSeries (Fin 2) k) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X i ^ m * Q) =
      if m ≤ d i then MvPowerSeries.coeff (d - Finsupp.single i m) Q else 0 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul]
  simp only [Finsupp.single_le_iff, one_mul]

private lemma curveTelescope_eq {k : Type*} [CommRing k] (n a b : ℕ)
    (F : MvPowerSeries (Fin 2) k) :
    (∑ j ∈ Finset.range (a / (n + 1) + 1),
        MvPowerSeries.coeff (pairExp (a - j * (n + 1)) (b + j * n)) F) -
      (if n + 1 ≤ a then
        ∑ j ∈ Finset.range ((a - (n + 1)) / (n + 1) + 1),
          MvPowerSeries.coeff (pairExp (a - (n + 1) - j * (n + 1)) (b + (j + 1) * n)) F
       else 0) =
      MvPowerSeries.coeff (pairExp a b) F := by
  by_cases ha : n + 1 ≤ a
  · rw [ite_eq_left ha]
    have hdiv_succ : a / (n + 1) = (a - (n + 1)) / (n + 1) + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel ha]
      exact Nat.add_div_right (a - (n + 1)) (Nat.succ_pos n)
    rw [hdiv_succ, Finset.sum_range_succ' _ ((a - (n + 1)) / (n + 1) + 1)]
    have htail :
        (∑ m ∈ Finset.range ((a - (n + 1)) / (n + 1) + 1),
          MvPowerSeries.coeff (pairExp (a - (m + 1) * (n + 1)) (b + (m + 1) * n)) F) =
        ∑ m ∈ Finset.range ((a - (n + 1)) / (n + 1) + 1),
          MvPowerSeries.coeff (pairExp (a - (n + 1) - m * (n + 1)) (b + (m + 1) * n)) F := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsub_eq : a - (m + 1) * (n + 1) = a - (n + 1) - m * (n + 1) := by
        rw [Nat.add_comm m 1, Nat.add_mul, one_mul, Nat.sub_sub]
      rw [hsub_eq]
    rw [htail]
    simp only [zero_mul, Nat.sub_zero, add_zero, add_sub_cancel_left]
  · rw [ite_eq_right ha, sub_zero, Nat.div_eq_of_lt (not_le.mp ha)]
    simp

private lemma curveDiv_eq {k : Type*} [CommRing k] (n : ℕ) (F : MvPowerSeries (Fin 2) k) :
    F = curveDivRem n F +
      (MvPowerSeries.X 1 ^ n - MvPowerSeries.X 0 ^ (n + 1)) * curveDivQuot n F := by
  ext d
  rw [map_add, sub_mul, map_sub, coeff_curveDivRem, coeff_X_pow_mul_fin2, coeff_X_pow_mul_fin2]
  have hq0 :
      (if n + 1 ≤ d 0 then
        MvPowerSeries.coeff (d - Finsupp.single (0 : Fin 2) (n + 1)) (curveDivQuot n F)
       else 0) =
      if n + 1 ≤ d 0 then
        ∑ j ∈ Finset.range ((d 0 - (n + 1)) / (n + 1) + 1),
          MvPowerSeries.coeff (pairExp (d 0 - (n + 1) - j * (n + 1)) (d 1 + (j + 1) * n)) F
      else 0 := by
    rw [coeff_curveDivQuot]
    simp
  rw [hq0]
  by_cases hb : d 1 < n
  · rw [ite_eq_left hb, ite_eq_right (not_le.mpr hb), zero_sub, ← sub_eq_add_neg,
      curveTelescope_eq n (d 0) (d 1) F, ← eq_pairExp d]
  · have hnb : n ≤ d 1 := not_lt.mp hb
    rw [ite_eq_right hb, ite_eq_left hnb, zero_add, coeff_curveDivQuot]
    have hd0_sub1 : (d - Finsupp.single (1 : Fin 2) n) 0 = d 0 := by simp
    have hd1_sub1 : (d - Finsupp.single (1 : Fin 2) n) 1 = d 1 - n := by simp
    rw [hd0_sub1, hd1_sub1]
    have hshift :
        (∑ j ∈ Finset.range (d 0 / (n + 1) + 1),
          MvPowerSeries.coeff (pairExp (d 0 - j * (n + 1)) (d 1 - n + (j + 1) * n)) F) =
        ∑ j ∈ Finset.range (d 0 / (n + 1) + 1),
          MvPowerSeries.coeff (pairExp (d 0 - j * (n + 1)) (d 1 + j * n)) F := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hadd_b : d 1 - n + (j + 1) * n = d 1 + j * n := by
        linarith [Nat.sub_add_cancel hnb]
      rw [hadd_b]
    rw [hshift, curveTelescope_eq n (d 0) (d 1) F, ← eq_pairExp d]

private lemma curveEvalAlgHom_rel (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    curveEvalAlgHom k hn (MvPowerSeries.X 1 ^ n - MvPowerSeries.X 0 ^ (n + 1)) = 0 := by
  rw [map_sub, map_pow, map_pow, curveEvalAlgHom_X_one, curveEvalAlgHom_X_zero, ← pow_mul,
    ← pow_mul, Nat.mul_comm, sub_self]

/-- For $n \ge 1$, the kernel of $(X_0, X_1) \mapsto (t^n, t^{n+1})$ on $k[[X_0, X_1]]$ is the
principal ideal generated by $X_1^n - X_0^{n+1}$. -/
theorem ker_curveEvalAlgHom (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    RingHom.ker (curveEvalAlgHom k hn).toRingHom =
      Ideal.span {MvPowerSeries.X 1 ^ n - MvPowerSeries.X 0 ^ (n + 1)} := by
  refine le_antisymm ?_ ?_
  · intro F hF
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hF
    have hdiv := curveDiv_eq n F
    have hR_deg : ∀ d : Fin 2 →₀ ℕ, n ≤ d 1 → MvPowerSeries.coeff d (curveDivRem n F) = 0 := by
      intro d hd
      rw [coeff_curveDivRem, ite_eq_right (not_lt.mpr hd)]
    have hR_eval : curveEvalAlgHom k hn (curveDivRem n F) = 0 := by
      have hF_eval := congrArg (curveEvalAlgHom k hn) hdiv
      rw [hF, map_add, map_mul, curveEvalAlgHom_rel k hn, zero_mul, add_zero] at hF_eval
      exact hF_eval.symm
    have hR_zero : curveDivRem n F = 0 := by
      ext d
      rw [MvPowerSeries.coeff_zero]
      by_cases hb : d 1 < n
      · rw [eq_pairExp d, ← coeff_curveEvalAlgHom_of_deg_lt hn hR_deg (d 0) hb, hR_eval,
          map_zero]
      · exact hR_deg d (not_lt.mp hb)
    rw [hR_zero, zero_add] at hdiv
    rw [Ideal.mem_span_singleton]
    exact ⟨curveDivQuot n F, hdiv⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact curveEvalAlgHom_rel k hn

/-- Codomain restriction of `curveEvalAlgHom` onto `curveSubalgebra k n`. -/
noncomputable def curveEvalCodRestrict (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    MvPowerSeries (Fin 2) k →ₐ[k] curveSubalgebra k n :=
  (curveEvalAlgHom k hn).codRestrict
    (curveSubalgebra k n) (curveEvalAlgHom_mem_curveSubalgebra k hn)

/-- Defining evaluation formula for `curveEvalCodRestrict`. -/
theorem curveEvalCodRestrict_def (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n)
    (F : MvPowerSeries (Fin 2) k) :
    curveEvalCodRestrict k hn F =
      ⟨curveEvalAlgHom k hn F, curveEvalAlgHom_mem_curveSubalgebra k hn F⟩ := by
  rfl

@[simp, grind =]
theorem coe_curveEvalCodRestrict (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n)
    (F : MvPowerSeries (Fin 2) k) :
    (curveEvalCodRestrict k hn F : PowerSeries k) = curveEvalAlgHom k hn F := by
  rfl

/-- `curveEvalCodRestrict` is surjective onto `curveSubalgebra k n`. -/
theorem surjective_curveEvalCodRestrict (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (curveEvalCodRestrict k hn) := by
  rintro ⟨φ, hφ⟩
  rw [← range_curveEvalAlgHom k hn, AlgHom.mem_range] at hφ
  rcases hφ with ⟨F, rfl⟩
  exact ⟨F, by ext; rfl⟩

/-- Canonical $k$-algebra isomorphism
$k[[X_0, X_1]] / (X_1^n - X_0^{n+1}) \simeq_k k[[t^n, t^{n+1}]]$ for $n \ge 1$. -/
noncomputable def curvePresentationAlgEquiv (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    (MvPowerSeries (Fin 2) k ⧸
      Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ n -
        MvPowerSeries.X 0 ^ (n + 1)}) ≃ₐ[k]
      curveSubalgebra k n := by
  let relIdeal : Ideal (MvPowerSeries (Fin 2) k) :=
    Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ n - MvPowerSeries.X 0 ^ (n + 1)}
  refine AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ relIdeal (curveEvalCodRestrict k hn) (fun F hF ↦ ?_))
    ⟨?_, ?_⟩
  · apply Subtype.ext
    change curveEvalAlgHom k hn F = 0
    have hmem : F ∈ RingHom.ker (curveEvalAlgHom k hn).toRingHom := by
      rwa [ker_curveEvalAlgHom k hn]
    exact hmem
  · rintro ⟨F⟩ ⟨G⟩ hFG
    apply Ideal.Quotient.eq.mpr
    rw [← ker_curveEvalAlgHom k hn, RingHom.mem_ker]
    have hcoe : curveEvalAlgHom k hn F = curveEvalAlgHom k hn G := congrArg Subtype.val hFG
    change curveEvalAlgHom k hn (F - G) = 0
    rw [map_sub, hcoe, sub_self]
  · intro y
    obtain ⟨F, rfl⟩ := surjective_curveEvalCodRestrict k hn y
    exact ⟨Ideal.Quotient.mk relIdeal F, rfl⟩

@[simp]
theorem curvePresentationAlgEquiv_mk (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n)
    (F : MvPowerSeries (Fin 2) k) :
    curvePresentationAlgEquiv k hn
      (Ideal.Quotient.mk
        (Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ n -
          MvPowerSeries.X 0 ^ (n + 1)}) F) =
      curveEvalCodRestrict k hn F := by
  rfl

/-- Canonical $\mathbb{Q}$-algebra presentation
$\mathbb{Q}[[X_0, X_1]] / (X_1^n - X_0^{n+1}) \simeq_{\mathbb{Q}} A_n$ for $n \ge 1$. -/
noncomputable def curveDomainPresentationAlgEquiv {n : ℕ} (hn : 1 ≤ n) :
    (MvPowerSeries (Fin 2) ℚ ⧸
      Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) ^ n -
        MvPowerSeries.X 0 ^ (n + 1)}) ≃ₐ[ℚ]
      curveDomain n :=
  curvePresentationAlgEquiv ℚ hn

@[simp]
theorem coe_curveDomainPresentationAlgEquiv_mk {n : ℕ} (hn : 1 ≤ n)
    (F : MvPowerSeries (Fin 2) ℚ) :
    (curveDomainPresentationAlgEquiv hn
      (Ideal.Quotient.mk
        (Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) ^ n -
          MvPowerSeries.X 0 ^ (n + 1)}) F) :
      PowerSeries ℚ) =
      curveEvalAlgHom ℚ hn F := by
  rfl

end Presentation

/-! ### Direct-sum decomposition $k[[t^n, t^{n+1}]] = \bigoplus_{r < n} t^{r(n+1)} k[[t^n]]$ -/

section DirectSum

/-- Natural $k[[t^n]]$-algebra structure on $k[[t^n, t^{n+1}]]$ induced by subalgebra
inclusion. -/
noncomputable instance instAlgebraPowerSubalgebraCurveSubalgebra
    (k : Type*) [CommRing k] (n : ℕ) :
    Algebra (powerSubalgebra k n) (curveSubalgebra k n) :=
  RingHom.toAlgebra (Subalgebra.inclusion (powerSubalgebra_le_curveSubalgebra k n)).toRingHom

@[simp, grind =]
theorem coe_smul_powerSubalgebra_curveSubalgebra {k : Type*} [CommRing k] {n : ℕ}
    (g : powerSubalgebra k n) (φ : curveSubalgebra k n) :
    ((g • φ : curveSubalgebra k n) : PowerSeries k) =
      (g : PowerSeries k) * (φ : PowerSeries k) := by
  rfl

private noncomputable def curveDirectSumFwd (k : Type*) [CommRing k] (n : ℕ)
    (g : Fin n → powerSubalgebra k n) : curveSubalgebra k n :=
  ∑ r : Fin n,
    g r • ⟨(PowerSeries.X : PowerSeries k) ^ ((r : ℕ) * (n + 1)),
      X_pow_mem_curveSubalgebra_of_mem (mul_succ_mem_curveSemigroup n r)⟩

private lemma coe_curveDirectSumFwd (k : Type*) [CommRing k] (n : ℕ)
    (g : Fin n → powerSubalgebra k n) :
    (curveDirectSumFwd k n g : PowerSeries k) =
      ∑ r : Fin n,
        (PowerSeries.X : PowerSeries k) ^ ((r : ℕ) * (n + 1)) * (g r : PowerSeries k) := by
  change (curveSubalgebra k n).val (∑ r : Fin n, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change (g r : PowerSeries k) * _ = _
  rw [mul_comm]

private noncomputable def curveDirectSumInv (k : Type*) [CommRing k] (n : ℕ)
    (φ : curveSubalgebra k n) (r : Fin n) : powerSubalgebra k n :=
  ⟨PowerSeries.mk fun m ↦
      if n ∣ m then PowerSeries.coeff (m + (r : ℕ) * (n + 1)) (φ : PowerSeries k) else 0,
    mem_powerSubalgebra_iff.mpr fun m hm ↦ by simp [hm]⟩

private lemma coeff_curveDirectSumInv (k : Type*) [CommRing k] (n : ℕ)
    (φ : curveSubalgebra k n) (r : Fin n) (m : ℕ) :
    PowerSeries.coeff m (curveDirectSumInv k n φ r : PowerSeries k) =
      if n ∣ m then PowerSeries.coeff (m + (r : ℕ) * (n + 1)) (φ : PowerSeries k) else 0 :=
  PowerSeries.coeff_mk m
    (fun m ↦ if n ∣ m then PowerSeries.coeff (m + (r : ℕ) * (n + 1)) (φ : PowerSeries k) else 0)

private lemma dvd_sub_mul_succ_imp_eq {n m : ℕ} (hm : n ∣ m) {r s : Fin n}
    (hle : (s : ℕ) * (n + 1) ≤ m + (r : ℕ) * (n + 1))
    (hdvd : n ∣ (m + (r : ℕ) * (n + 1) - (s : ℕ) * (n + 1))) :
    s = r := by
  rcases hm with ⟨q₁, rfl⟩
  rcases hdvd with ⟨q₂, hq₂⟩
  have heq : n * q₁ + (r : ℕ) * (n + 1) = n * q₂ + (s : ℕ) * (n + 1) := by omega
  rw [Nat.mul_comm n q₁, Nat.mul_comm n q₂] at heq
  have hmod := congrArg (· % n) heq
  rw [mod_add_mul_succ r.isLt, mod_add_mul_succ s.isLt] at hmod
  exact Fin.ext hmod.symm

/-- Direct-sum decomposition of $k[[t^n, t^{n+1}]]$ as a free $k[[t^n]]$-module of rank $n$ with
basis $(t^{r(n+1)})_{0 \le r < n}$. -/
noncomputable def curveDirectSumLinearEquiv (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    (Fin n → powerSubalgebra k n) ≃ₗ[powerSubalgebra k n] curveSubalgebra k n where
  toFun := curveDirectSumFwd k n
  map_add' f g := by simp [curveDirectSumFwd, add_smul, Finset.sum_add_distrib]
  map_smul' c g := by simp [curveDirectSumFwd, mul_smul, Finset.smul_sum]
  invFun := curveDirectSumInv k n
  left_inv g := by
    ext r m
    rw [coeff_curveDirectSumInv]
    by_cases hm : n ∣ m
    · rw [ite_eq_left hm, coe_curveDirectSumFwd, map_sum, Finset.sum_eq_single r]
      · rw [PowerSeries.coeff_X_pow_mul]
      · intro s _ hsr
        rw [PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · by_cases hdvd : n ∣ (m + (r : ℕ) * (n + 1) - (s : ℕ) * (n + 1))
          · exact absurd (dvd_sub_mul_succ_imp_eq hm hle hdvd) hsr
          · exact mem_powerSubalgebra_iff.mp (g s).2 _ hdvd
        · rfl
      · intro hr
        exact absurd (Finset.mem_univ r) hr
    · rw [ite_eq_right hm]
      exact (mem_powerSubalgebra_iff.mp (g r).2 m hm).symm
  right_inv φ := by
    ext e
    rw [coe_curveDirectSumFwd, map_sum]
    let r₀ : Fin n := ⟨e % n, Nat.mod_lt e hn⟩
    rw [Finset.sum_eq_single r₀]
    · rw [PowerSeries.coeff_X_pow_mul']
      by_cases he : e ∈ curveSemigroup n
      · have hdiv : e % n ≤ e / n := mod_le_div_of_mem_curveSemigroup hn he
        have h1 : (e / n - e % n) * n + e % n * n = e / n * n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hdiv]
        have hdecomp : e = (e / n - e % n) * n + (r₀ : ℕ) * (n + 1) := by
          have h2 := Nat.div_add_mod' e n
          change e = (e / n - e % n) * n + (e % n) * (n + 1)
          linarith
        have hle : (r₀ : ℕ) * (n + 1) ≤ e := hdecomp ▸ Nat.le_add_left _ _
        have hsub : e - (r₀ : ℕ) * (n + 1) = n * (e / n - e % n) := by
          conv_lhs => rw [hdecomp]
          rw [Nat.add_sub_cancel, Nat.mul_comm]
        rw [ite_eq_left hle, coeff_curveDirectSumInv, ite_eq_left ⟨e / n - e % n, hsub⟩,
          Nat.sub_add_cancel hle]
      · split_ifs with hle
        · rw [coeff_curveDirectSumInv]
          have hndvd : ¬ (n ∣ (e - (r₀ : ℕ) * (n + 1))) := by
            rintro ⟨q, hq⟩
            apply he
            have he_eq : e = q * n + (r₀ : ℕ) * (n + 1) := by
              have hadd := Nat.sub_add_cancel hle
              linarith
            rw [he_eq]
            exact add_mem (mul_mem_curveSemigroup n q) (mul_succ_mem_curveSemigroup n r₀)
          rw [ite_eq_right hndvd, mem_curveSubalgebra_iff.mp φ.2 e he]
        · exact (mem_curveSubalgebra_iff.mp φ.2 e he).symm
    · intro s _ hsr
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · rw [coeff_curveDirectSumInv, ite_eq_right]
        rintro ⟨q, hq⟩
        apply hsr
        have he_eq : e = n * q + (s : ℕ) * (n + 1) := by omega
        rw [Nat.mul_comm n q] at he_eq
        have hmod : e % n = (s : ℕ) := he_eq ▸ mod_add_mul_succ s.isLt
        exact Fin.ext hmod.symm
      · rfl
    · intro hr₀
      exact absurd (Finset.mem_univ r₀) hr₀

@[simp]
theorem coe_curveDirectSumLinearEquiv_apply (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin n → powerSubalgebra k n) :
    (curveDirectSumLinearEquiv k hn g : PowerSeries k) =
      ∑ r : Fin n,
        (PowerSeries.X : PowerSeries k) ^ ((r : ℕ) * (n + 1)) * (g r : PowerSeries k) :=
  coe_curveDirectSumFwd k n g

@[simp]
theorem coeff_curveDirectSumLinearEquiv_symm_apply (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n)
    (φ : curveSubalgebra k n) (r : Fin n) (m : ℕ) :
    PowerSeries.coeff m ((curveDirectSumLinearEquiv k hn).symm φ r : PowerSeries k) =
      if n ∣ m then PowerSeries.coeff (m + (r : ℕ) * (n + 1)) (φ : PowerSeries k) else 0 :=
  coeff_curveDirectSumInv k n φ r m

/-- Direct-sum decomposition $\bigoplus_{r : \mathrm{Fin}\, n} k[[t^n]] \simeq_{k[[t^n]]}
k[[t^n, t^{n+1}]]$ using `DirectSum`. -/
noncomputable def curveDirectSumEquiv (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    (⨁ _ : Fin n, powerSubalgebra k n) ≃ₗ[powerSubalgebra k n] curveSubalgebra k n :=
  (DirectSum.linearEquivFunOnFintype (powerSubalgebra k n) (Fin n)
    (fun _ ↦ powerSubalgebra k n)).trans (curveDirectSumLinearEquiv k hn)

@[simp]
theorem coe_curveDirectSumEquiv_lof (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n)
    (r : Fin n) (g : powerSubalgebra k n) :
    (curveDirectSumEquiv k hn (DirectSum.lof (powerSubalgebra k n) (Fin n)
      (fun _ ↦ powerSubalgebra k n) r g) : PowerSeries k) =
      (PowerSeries.X : PowerSeries k) ^ ((r : ℕ) * (n + 1)) * (g : PowerSeries k) := by
  classical
  rw [curveDirectSumEquiv, LinearEquiv.trans_apply, coe_curveDirectSumLinearEquiv_apply,
    DirectSum.linearEquivFunOnFintype_lof, Finset.sum_eq_single r]
  · simp
  · intro s _ hsr
    rw [Pi.single_eq_of_ne hsr, ZeroMemClass.coe_zero, mul_zero]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Direct-sum decomposition $\bigoplus_{r : \mathrm{Fin}\, n} \mathbb{Q}[[t^n]]
\simeq_{\mathbb{Q}[[t^n]]} A_n$ over $\mathbb{Q}[[t^n]]$. -/
noncomputable def curveDomainDirectSumEquiv {n : ℕ} (hn : 1 ≤ n) :
    (⨁ _ : Fin n, powerSubalgebra ℚ n) ≃ₗ[powerSubalgebra ℚ n] curveDomain n :=
  curveDirectSumEquiv ℚ hn

@[simp]
theorem coe_curveDomainDirectSumEquiv_lof {n : ℕ} (hn : 1 ≤ n)
    (r : Fin n) (g : powerSubalgebra ℚ n) :
    (curveDomainDirectSumEquiv hn (DirectSum.lof (powerSubalgebra ℚ n) (Fin n)
      (fun _ ↦ powerSubalgebra ℚ n) r g) : PowerSeries ℚ) =
      (PowerSeries.X : PowerSeries ℚ) ^ ((r : ℕ) * (n + 1)) * (g : PowerSeries ℚ) :=
  coe_curveDirectSumEquiv_lof ℚ hn r g

end DirectSum

end Papers.arxiv_2609_21013
