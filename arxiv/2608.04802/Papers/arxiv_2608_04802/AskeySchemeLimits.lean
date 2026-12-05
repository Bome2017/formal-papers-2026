module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Area, "Bernstein-type bases on
   $q$-quadratic lattices and Askey--Wilson\slash $q$-Racah connection coefficients",
   arXiv:2608.04802, https://arxiv.org/abs/2608.04802. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Hahn
public import PaperLib.Analysis.OrthogonalPolynomials.Wilson.Basic
public import Papers.arxiv_2608_04802.IndexOrthogonality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Askey-Scheme Limit Transitions and the $q$-Quadratic Bernstein Dichotomy

This module formalizes Section 6 and Theorem 4.5
of Area, *"Bernstein-type bases on $q$-quadratic lattices and Askey--Wilson\slash $q$-Racah
connection coefficients"* (`arXiv:2608.04802v2`) under standard Lean axioms:

1. **Proposition 6.1**: under the exponential
   scaling $a = q^A, b = q^B, c = q^C, d = q^D, z = q^{i X}$ as
   $q \uparrow 1$ along `nhdsWithin 1 (Set.Iio 1)`, the normalized Askey--Wilson monomials contract
   to the Wilson
   generalized powers, the normalized Askey--Wilson polynomials contract to
   the Wilson polynomials, the $q$-Racah factor contracts to the Racah
   polynomial, the prefactors satisfy `\label{eq:pibar}` and `\label{eq:omegabar}`, and Theorem 5.1
   yields the Wilson--Racah connection polynomial identity (both over `ℂ[X]` and for real
   `Polynomial.wilsonPoly` over `ℝ[X]`).
2. **Proposition 6.2**: under the scaling
   $b = \Lambda \to \infty$, $c = \widehat{c} / \Lambda$ along
   `Filter.cocompact ℂ`, the $q$-Racah factor degenerates to the $q$-Hahn polynomial on the
   $q$-linear lattice $q^{-k}$ and the
   connection prefactors satisfy the asymptotic formulas `\label{eq:omega-qlinear-limit}` and
   `\label{eq:pi-qlinear-limit}`.
3. **Theorem 4.5 and Chu--Vandermonde**:
   falling-factorial Chu--Vandermonde identity, discrete Bernstein basis partition of unity, grid
   nonnegativity, exact Rubinstein--Area--Godoy--Zarzo discrete Bernstein--Hahn connection
   $H_m(X; \xi, \eta, N) = \sum_{k=0}^n H_m(k; \xi, \eta, n)\,b^n_k(N, X)$ (`m ≤ n ≤ N`), full
   dichotomy between the linear lattice and the $q$-quadratic lattice (`q ≠ 1`), and Table 1
   non-vacuity witness.

## Main declarations

* `wilsonGenPower`, `complexWilsonPoly`, `wilsonPiPrefactor`, `wilsonOmegaPrefactor`,
  `tendsto_askeyWilsonMonomial_wilsonGenPower`, `tendsto_askeyWilsonPoly_complexWilsonPoly`,
  `tendsto_piPrefactor_wilsonPiPrefactor`, `tendsto_omegaPrefactor_wilsonOmegaPrefactor`,
  `prop_racahlimit_complex`, `prop_racahlimit_real`: Proposition 6.1.
* `tendsto_qRacah_qLinear_qHahn`, `tendsto_omegaPrefactor_qLinear`,
  `tendsto_piPrefactor_qLinear`, `prop_limits_qHahn_degeneration`: Proposition 6.2.
* `sum_choose_descPochhammer_eval`, `discreteBernsteinPoly`,
  `sum_discreteBernsteinPoly_eq_one`, `eval_discreteBernsteinPoly_nonneg`,
  `hahnPoly_eq_sum_discreteBernsteinPoly`, `thm_dichotomy`, `dichotomy_table1_witness`:
  Theorem 4.5.

## Source correspondence

`Bernstein_qquadratic_v2.tex`:
* Section 3
* Section 4.3
* Section 6.1
* Section 6.2

## Formalization Notes

None (in `thm_dichotomy`, non-constancy of `binomialGenPowerSum` uses the verified `(ab; q)_n ≠ 0`
condition already guaranteed by `HypothesesH`; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2608_04802

open Filter Finset Polynomial Set Topology

/-! ### 1. Classical $q \uparrow 1$ Limit and Proposition 6.1 -/

private instance nhdsWithin_Iio_one_neBot : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot := by
  rw [Filter.neBot_iff]
  intro hs
  have hempty : (∅ : Set ℝ) ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by rw [hs]; trivial
  rw [mem_nhdsWithin] at hempty
  obtain ⟨u, hu_open, hu_one, hu_sub⟩ := hempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu_open 1 hu_one
  let q₀ : ℝ := 1 - min (ε / 2) (1 / 2)
  have hmin_pos : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hq₀_u : q₀ ∈ u := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show q₀ - 1 = -min (ε / 2) (1 / 2) by dsimp [q₀]; ring,
      abs_neg, abs_of_pos hmin_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hq₀_lt : q₀ ∈ Set.Iio (1 : ℝ) := by rw [Set.mem_Iio]; dsimp only [q₀]; linarith
  exact Set.notMem_empty q₀ (hu_sub ⟨hq₀_u, hq₀_lt⟩)

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_qPochhammer_zero_left_of_tendsto {α : Type*} {l : Filter α}
    (q : ℂ) (m : ℕ) {u : α → ℂ} (hu : Filter.Tendsto u l (nhds 0)) :
    Filter.Tendsto (fun x ↦ TauCeti.qPochhammer (u x) q m) l (nhds 1) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ r ih =>
    simp_rw [TauCeti.qPochhammer_succ]
    have hstep : Filter.Tendsto (fun x ↦ 1 - u x * q ^ r) l (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hu.mul_const (q ^ r))
    simpa using ih.mul hstep

private lemma eventually_Ioo_one :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q ∧ q < 1 := by
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
    with q hq0 hq1
  exact ⟨hq0, hq1⟩

private lemma cpow_ofReal_ne_zero {q : ℝ} (hq : 0 < q) (Z : ℂ) : (q : ℂ) ^ Z ≠ 0 := by
  have hq_nz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq_nz]
  exact Complex.exp_ne_zero _

private lemma tendsto_cpow_nhdsWithin_one (Z : ℂ) :
    Filter.Tendsto (fun q : ℝ ↦ (q : ℂ) ^ Z) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hlog : Filter.Tendsto (fun q : ℝ ↦ (Real.log q : ℂ) * Z)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have h1 : Filter.Tendsto Real.log (nhds (1 : ℝ)) (nhds 0) := by
      simpa using (Real.continuousAt_log one_ne_zero).tendsto
    have h2 : Filter.Tendsto (fun q : ℝ ↦ (Real.log q : ℂ) * Z) (nhds 1) (nhds 0) := by
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const Z)
    exact tendsto_nhdsWithin_of_tendsto_nhds h2
  have hexp : Filter.Tendsto (fun q : ℝ ↦ Complex.exp ((Real.log q : ℂ) * Z))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa [Function.comp_def] using (Complex.continuous_exp.continuousAt.tendsto.comp hlog)
  refine hexp.congr' ?_
  filter_upwards [eventually_Ioo_one] with q hq
  have hq_nz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.1.ne'
  rw [Complex.cpow_def_of_ne_zero hq_nz, Complex.ofReal_log hq.1.le]

private lemma eventually_cpow_ne_one {Z : ℂ} (hZ : Z ≠ 0) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), (q : ℂ) ^ Z ≠ 1 := by
  filter_upwards [(Hypergeometric.tendsto_one_sub_cpow_div_one_sub Z).eventually_ne hZ]
    with q hq h1
  apply hq
  rw [h1, sub_self, zero_div]

/-- Complex Wilson generalized power $\rho_k(\sqrt{Y}; A) = \prod_{j=0}^{k-1} (Y + (A + j)^2)$ in
the variable $Y = X^2$. -/
noncomputable def wilsonGenPower (A : ℂ) (k : ℕ) : ℂ[X] :=
  ∏ j ∈ Finset.range k, (X + C ((A + (j : ℂ)) ^ 2))

/-- Definitional expansion of `wilsonGenPower`. -/
theorem wilsonGenPower_def (A : ℂ) (k : ℕ) :
    wilsonGenPower A k = ∏ j ∈ Finset.range k, (X + C ((A + (j : ℂ)) ^ 2)) := by
  rfl

/-- Compatibility of `wilsonGenPower` with real `Polynomial.wilsonBasisPoly`. -/
theorem map_wilsonBasisPoly_ofReal (a : ℝ) (k : ℕ) :
    (Polynomial.wilsonBasisPoly a k).map Complex.ofRealHom = wilsonGenPower (a : ℂ) k := by
  rw [Polynomial.wilsonBasisPoly_def, wilsonGenPower_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]

/-- Degree of `wilsonGenPower A k` in $Y = X^2$ is `k`. -/
theorem degree_wilsonGenPower (A : ℂ) (k : ℕ) :
    (wilsonGenPower A k).degree = (k : WithBot ℕ) := by
  rw [wilsonGenPower_def]
  have hmon : (∏ j ∈ Finset.range k, (X + C ((A + (j : ℂ)) ^ 2))).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_add_C _
  rw [degree_eq_natDegree hmon.ne_zero, natDegree_prod _ _ fun j _ ↦ (monic_X_add_C _).ne_zero]
  simp_rw [natDegree_X_add_C]
  simp

/-- Rising-factorial factorization $\rho_k(X; A) = (A + i X)_k\,(A - i X)_k$ at $Y = X^2$. -/
theorem eval_wilsonGenPower_sq (A X₀ : ℂ) (k : ℕ) :
    (wilsonGenPower A k).eval (X₀ ^ 2) =
      (ascPochhammer ℂ k).eval (A + Complex.I * X₀) *
        (ascPochhammer ℂ k).eval (A - Complex.I * X₀) := by
  have hp : ∀ u : ℂ, (ascPochhammer ℂ k).eval u = ∏ j ∈ Finset.range k, (u + (j : ℂ)) := by
    intro u
    induction k with
    | zero => simp
    | succ r ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]
  rw [wilsonGenPower_def, eval_prod, hp, hp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [eval_add, eval_X, eval_C]
  calc
    X₀ ^ 2 + (A + (j : ℂ)) ^ 2
      = (A + (j : ℂ)) ^ 2 - Complex.I ^ 2 * X₀ ^ 2 := by rw [Complex.I_sq]; ring
    _ = (A + Complex.I * X₀ + (j : ℂ)) * (A - Complex.I * X₀ + (j : ℂ)) := by ring

/-- **Limit `\label{eq:philimit}`**:
$\lim_{q \uparrow 1} \varphi_k(\frac{1}{2}(q^{i X} + q^{-i X}); q^A \mid q) / (1 - q)^{2k} =
(A + i X)_k\,(A - i X)_k = \rho_k(X; A)$. -/
theorem tendsto_askeyWilsonMonomial_wilsonGenPower (A X₀ : ℂ) (k : ℕ) :
    Filter.Tendsto
      (fun q : ℝ ↦
        (askeyWilsonMonomial ((q : ℂ) ^ A) (q : ℂ) k).eval
          (joukowsky ((q : ℂ) ^ (Complex.I * X₀))) / (1 - (q : ℂ)) ^ (2 * k))
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((wilsonGenPower A k).eval (X₀ ^ 2))) := by
  rw [eval_wilsonGenPower_sq]
  have hprod := (Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow (A + Complex.I * X₀) k).mul
    (Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow (A - Complex.I * X₀) k)
  refine hprod.congr' ?_
  filter_upwards [eventually_Ioo_one] with q hq
  have hq_nz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.1.ne'
  have hz_nz : (q : ℂ) ^ (Complex.I * X₀) ≠ 0 := cpow_ofReal_ne_zero hq.1 _
  rw [joukowsky_def, eval_askeyWilsonMonomial_joukowsky _ _ k hz_nz,
    ← div_eq_mul_inv ((q : ℂ) ^ A), ← Complex.cpow_add A (Complex.I * X₀) hq_nz,
    ← Complex.cpow_sub A (Complex.I * X₀) hq_nz, show 2 * k = k + k by omega, pow_add,
    mul_div_mul_comm]

/-- Complex four-parameter Wilson polynomial $W_m(Y; A, B, C, D) \in \mathbb{C}[Y]$ in $Y = X^2$
(`\label{eq:plimit}`, KLS §9.1). -/
noncomputable def complexWilsonPoly (A B C₀ D : ℂ) (m : ℕ) : ℂ[X] :=
  C ((ascPochhammer ℂ m).eval (A + B) * (ascPochhammer ℂ m).eval (A + C₀) *
      (ascPochhammer ℂ m).eval (A + D)) *
    ∑ j ∈ Finset.range (m + 1),
      C (((ascPochhammer ℂ j).eval (-(m : ℂ)) *
          (ascPochhammer ℂ j).eval ((m : ℂ) + A + B + C₀ + D - 1)) /
        ((j.factorial : ℂ) * (ascPochhammer ℂ j).eval (A + B) *
          (ascPochhammer ℂ j).eval (A + C₀) * (ascPochhammer ℂ j).eval (A + D))) *
        wilsonGenPower A j

/-- Definitional expansion of `complexWilsonPoly`. -/
theorem complexWilsonPoly_def (A B C₀ D : ℂ) (m : ℕ) :
    complexWilsonPoly A B C₀ D m =
      C ((ascPochhammer ℂ m).eval (A + B) * (ascPochhammer ℂ m).eval (A + C₀) *
          (ascPochhammer ℂ m).eval (A + D)) *
        ∑ j ∈ Finset.range (m + 1),
          C (((ascPochhammer ℂ j).eval (-(m : ℂ)) *
              (ascPochhammer ℂ j).eval ((m : ℂ) + A + B + C₀ + D - 1)) /
            ((j.factorial : ℂ) * (ascPochhammer ℂ j).eval (A + B) *
              (ascPochhammer ℂ j).eval (A + C₀) * (ascPochhammer ℂ j).eval (A + D))) *
            wilsonGenPower A j := by
  rfl

/-- Compatibility of `complexWilsonPoly` with real `Polynomial.wilsonPoly`. -/
theorem map_wilsonPoly_ofReal (a b c d : ℝ) (m : ℕ) :
    (Polynomial.wilsonPoly a b c d m).map Complex.ofRealHom =
      complexWilsonPoly (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) m := by
  have map_asc : ∀ (k : ℕ) (u : ℝ),
      (((ascPochhammer ℝ k).eval u : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (u : ℂ) := by
    intro k u
    change Complex.ofRealHom ((ascPochhammer ℝ k).eval u) = (ascPochhammer ℂ k).eval (u : ℂ)
    rw [← eval_map_apply, ascPochhammer_map]
    rfl
  rw [Polynomial.wilsonPoly_def, Polynomial.normalizedWilsonPoly_def, complexWilsonPoly_def,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum]
  congr 1
  · congr 1
    simp only [map_mul, Complex.ofRealHom_eq_coe]
    rw [map_asc m (a + b), map_asc m (a + c), map_asc m (a + d)]
    push_cast
    rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, map_wilsonBasisPoly_ofReal]
    congr 2
    simp only [map_div₀, map_mul, map_natCast, Complex.ofRealHom_eq_coe]
    rw [map_asc j (-m), map_asc j (m + a + b + c + d - 1),
      map_asc j (a + b), map_asc j (a + c), map_asc j (a + d)]
    push_cast
    rfl

/-- Limiting prefactor $\bar{\omega}_{n, m} = (A + B)_m (A + C)_m (A + D)_m$. -/
noncomputable def wilsonOmegaPrefactor (A B C₀ D : ℂ) (m : ℕ) : ℂ :=
  (ascPochhammer ℂ m).eval (A + B) * (ascPochhammer ℂ m).eval (A + C₀) *
    (ascPochhammer ℂ m).eval (A + D)

/-- Definitional expansion of `wilsonOmegaPrefactor`. -/
theorem wilsonOmegaPrefactor_def (A B C₀ D : ℂ) (m : ℕ) :
    wilsonOmegaPrefactor A B C₀ D m =
      (ascPochhammer ℂ m).eval (A + B) * (ascPochhammer ℂ m).eval (A + C₀) *
        (ascPochhammer ℂ m).eval (A + D) := by
  rfl

/-- **Limit `\label{eq:omegabar}`**:
$\lim_{q \uparrow 1} (1 - q)^{-3m}\,\omega_{n, m}(q^A, q^B, q^C, q^D \mid q) = \bar{\omega}_{n, m}$.
-/
theorem tendsto_omegaPrefactor_wilsonOmegaPrefactor (A B C₀ D : ℂ) (m : ℕ) :
    Filter.Tendsto
      (fun q : ℝ ↦
        (1 - (q : ℂ)) ^ (-(3 * (m : ℤ))) *
          omegaPrefactor ((q : ℂ) ^ A) ((q : ℂ) ^ B) ((q : ℂ) ^ C₀) ((q : ℂ) ^ D) (q : ℂ) m)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (wilsonOmegaPrefactor A B C₀ D m)) := by
  rw [wilsonOmegaPrefactor_def]
  have ham : Filter.Tendsto (fun q : ℝ ↦ (((q : ℂ) ^ A) ^ (-(m : ℤ))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have hp := ((tendsto_cpow_nhdsWithin_one A).pow m).inv₀ (by norm_num : (1 : ℂ) ^ m ≠ 0)
    rw [one_pow, inv_one] at hp
    exact hp.congr' (Eventually.of_forall fun q ↦ by dsimp only; rw [zpow_neg, zpow_natCast])
  have hlim := ((ham.mul (Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow (A + B) m)).mul
    (Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow (A + C₀) m)).mul
    (Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow (A + D) m)
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_Ioo_one] with q hq
  have hq_nz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.1.ne'
  have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hq.2.ne (Complex.ofReal_injective h.symm)
  rw [omegaPrefactor_def, ← Complex.cpow_add A B hq_nz, ← Complex.cpow_add A C₀ hq_nz,
    ← Complex.cpow_add A D hq_nz, show (3 * (m : ℤ) : ℤ) = ((3 * m : ℕ) : ℤ) by push_cast; rfl,
    zpow_neg (1 - (q : ℂ)), zpow_natCast (1 - (q : ℂ)),
    show (1 - (q : ℂ)) ^ (3 * m) =
      (1 - (q : ℂ)) ^ m * (1 - (q : ℂ)) ^ m * (1 - (q : ℂ)) ^ m by
      rw [← pow_add, ← pow_add, show m + m + m = 3 * m by omega]]
  field_simp [pow_ne_zero m h1q]

private lemma ascPochhammer_eval_one_nat (j : ℕ) :
    (ascPochhammer ℂ j).eval 1 = (j.factorial : ℂ) := by
  induction j with
  | zero => simp
  | succ r ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_add_nat (U : ℂ) (j d : ℕ) :
    (ascPochhammer ℂ (j + d)).eval U =
      (ascPochhammer ℂ j).eval U * (ascPochhammer ℂ d).eval (U + (j : ℂ)) := by
  induction d with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

/-- **Limit `\label{eq:plimit}`**:
$\lim_{q \uparrow 1} p_m(\frac{1}{2}(q^{i X} + q^{-i X}); q^A, q^B, q^C, q^D \mid q) /
(1 - q)^{3m} = W_m(X^2; A, B, C, D)$. -/
theorem tendsto_askeyWilsonPoly_complexWilsonPoly (A B C₀ D X₀ : ℂ) (m : ℕ)
    (hden : ∀ j ≤ m, (ascPochhammer ℂ j).eval (A + B) ≠ 0 ∧
      (ascPochhammer ℂ j).eval (A + C₀) ≠ 0 ∧ (ascPochhammer ℂ j).eval (A + D) ≠ 0) :
    Filter.Tendsto
      (fun q : ℝ ↦
        (askeyWilsonPoly ((q : ℂ) ^ A) ((q : ℂ) ^ B) ((q : ℂ) ^ C₀) ((q : ℂ) ^ D) (q : ℂ) m).eval
          (joukowsky ((q : ℂ) ^ (Complex.I * X₀))) / (1 - (q : ℂ)) ^ (3 * m))
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((complexWilsonPoly A B C₀ D m).eval (X₀ ^ 2))) := by
  have ham : Filter.Tendsto (fun q : ℝ ↦ (((q : ℂ) ^ A) ^ (-(m : ℤ))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have hp := ((tendsto_cpow_nhdsWithin_one A).pow m).inv₀ (by norm_num : (1 : ℂ) ^ m ≠ 0)
    rw [one_pow, inv_one] at hp
    exact hp.congr' (Eventually.of_forall fun q ↦ by dsimp only; rw [zpow_neg, zpow_natCast])
  have hrhs_rew : (complexWilsonPoly A B C₀ D m).eval (X₀ ^ 2) =
      1 * ∑ j ∈ Finset.range (m + 1),
        (((ascPochhammer ℂ j).eval (-(m : ℂ)) *
          (ascPochhammer ℂ j).eval ((m : ℂ) + A + B + C₀ + D - 1) *
          (ascPochhammer ℂ (m - j)).eval (A + B + (j : ℂ)) *
          (ascPochhammer ℂ (m - j)).eval (A + C₀ + (j : ℂ)) *
          (ascPochhammer ℂ (m - j)).eval (A + D + (j : ℂ))) / (j.factorial : ℂ)) *
        (wilsonGenPower A j).eval (X₀ ^ 2) := by
    rw [one_mul, complexWilsonPoly_def, eval_mul, eval_C, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨hab_j, hac_j, had_j⟩ := hden j hjm
    have hfac_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hm_split : m = j + (m - j) := (Nat.add_sub_of_le hjm).symm
    have sp_ab := ascPochhammer_eval_add_nat (A + B) j (m - j)
    have sp_ac := ascPochhammer_eval_add_nat (A + C₀) j (m - j)
    have sp_ad := ascPochhammer_eval_add_nat (A + D) j (m - j)
    rw [← hm_split] at sp_ab sp_ac sp_ad
    rw [eval_mul, eval_C, sp_ab, sp_ac, sp_ad]
    field_simp [hfac_ne, hab_j, hac_j, had_j]
  rw [hrhs_rew]
  have hsum : Filter.Tendsto
      (fun q : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
        ((TauCeti.qPochhammer ((q : ℂ) ^ (-(m : ℤ))) (q : ℂ) j *
            TauCeti.qPochhammer
              ((q : ℂ) ^ A * (q : ℂ) ^ B * (q : ℂ) ^ C₀ * (q : ℂ) ^ D * (q : ℂ) ^ ((m : ℤ) - 1))
              (q : ℂ) j * (q : ℂ) ^ j *
            TauCeti.qPochhammer ((q : ℂ) ^ A * (q : ℂ) ^ B * (q : ℂ) ^ j) (q : ℂ) (m - j) *
            TauCeti.qPochhammer ((q : ℂ) ^ A * (q : ℂ) ^ C₀ * (q : ℂ) ^ j) (q : ℂ) (m - j) *
            TauCeti.qPochhammer ((q : ℂ) ^ A * (q : ℂ) ^ D * (q : ℂ) ^ j) (q : ℂ) (m - j)) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) j) *
        (askeyWilsonMonomial ((q : ℂ) ^ A) (q : ℂ) j).eval
          (joukowsky ((q : ℂ) ^ (Complex.I * X₀))) / (1 - (q : ℂ)) ^ (3 * m))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ j ∈ Finset.range (m + 1),
        (((ascPochhammer ℂ j).eval (-(m : ℂ)) *
          (ascPochhammer ℂ j).eval ((m : ℂ) + A + B + C₀ + D - 1) *
          (ascPochhammer ℂ (m - j)).eval (A + B + (j : ℂ)) *
          (ascPochhammer ℂ (m - j)).eval (A + C₀ + (j : ℂ)) *
          (ascPochhammer ℂ (m - j)).eval (A + D + (j : ℂ))) / (j.factorial : ℂ)) *
        (wilsonGenPower A j).eval (X₀ ^ 2))) := by
    refine tendsto_sum_finset _ fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hqj : Filter.Tendsto (fun q : ℝ ↦ (q : ℂ) ^ j) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
      simpa using (tendsto_cpow_nhdsWithin_one 1).pow j |>.congr
        (fun q ↦ by rw [Complex.cpow_one])
    have hnum := (((((Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow (-(m : ℂ)) j).mul
      (Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow
        ((m : ℂ) + A + B + C₀ + D - 1) j)).mul hqj).mul
      (Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow (A + B + (j : ℂ)) (m - j))).mul
      (Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow (A + C₀ + (j : ℂ)) (m - j))).mul
      (Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow (A + D + (j : ℂ)) (m - j))
    rw [mul_one] at hnum
    have hden_j := Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow 1 j
    rw [ascPochhammer_eval_one_nat j] at hden_j
    have hfac_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hterm := (hnum.div hden_j hfac_ne).mul
      (tendsto_askeyWilsonMonomial_wilsonGenPower A X₀ j)
    refine hterm.congr' ?_
    filter_upwards [eventually_Ioo_one, hden_j.eventually_ne hfac_ne] with q hq hden_nz
    have hq_nz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.1.ne'
    have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hq.2.ne (Complex.ofReal_injective h.symm)
    have hd_qq : TauCeti.qPochhammer (q : ℂ) (q : ℂ) j ≠ 0 :=
      fun h0 ↦ hden_nz (by simp [Complex.cpow_one, h0])
    have hp_m : (q : ℂ) ^ (-(m : ℂ)) = (q : ℂ) ^ (-(m : ℤ)) := by
      rw [show -(m : ℂ) = ((-(m : ℤ) : ℤ) : ℂ) by push_cast; rfl, Complex.cpow_intCast]
    have hp_top : (q : ℂ) ^ ((m : ℂ) + A + B + C₀ + D - 1) =
        (q : ℂ) ^ A * (q : ℂ) ^ B * (q : ℂ) ^ C₀ * (q : ℂ) ^ D * (q : ℂ) ^ ((m : ℤ) - 1) := by
      rw [show (m : ℂ) + A + B + C₀ + D - 1 = A + B + C₀ + D + (((m : ℤ) - 1 : ℤ) : ℂ) by
          push_cast; ring,
        Complex.cpow_add _ _ hq_nz, Complex.cpow_add _ _ hq_nz, Complex.cpow_add _ _ hq_nz,
        Complex.cpow_add _ _ hq_nz, Complex.cpow_intCast]
    have hp_sh : ∀ U : ℂ, (q : ℂ) ^ (A + U + (j : ℂ)) =
        (q : ℂ) ^ A * (q : ℂ) ^ U * (q : ℂ) ^ j := fun U ↦ by
      rw [Complex.cpow_add (A + U) (j : ℂ) hq_nz, Complex.cpow_add A U hq_nz,
        Complex.cpow_natCast]
    have hbal : (1 - (q : ℂ)) ^ (3 * m) =
        (1 - (q : ℂ)) ^ j * (1 - (q : ℂ)) ^ (m - j) * (1 - (q : ℂ)) ^ (m - j) *
          (1 - (q : ℂ)) ^ (m - j) * (1 - (q : ℂ)) ^ (2 * j) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
        show j + (m - j) + (m - j) + (m - j) + 2 * j = 3 * m by omega]
    dsimp only [Pi.div_apply]
    rw [hp_m, hp_top, hp_sh B, hp_sh C₀, hp_sh D, Complex.cpow_one, hbal]
    field_simp [hd_qq, pow_ne_zero j h1q, pow_ne_zero (m - j) h1q, pow_ne_zero (2 * j) h1q]
  refine (ham.mul hsum).congr' ?_
  filter_upwards [eventually_Ioo_one] with q _
  rw [askeyWilsonPoly_def, eval_smul, smul_eq_mul, eval_finsetSum, mul_div_assoc,
    Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C]

/-- Limiting prefactor
$\bar{\pi}_{n, k} = \frac{B - A + n - 2k}{(A + B)_n (B - A)_{n - k} (B - A + n - k)
(A - B + 1)_k}$. -/
noncomputable def wilsonPiPrefactor (A B : ℂ) (n k : ℕ) : ℂ :=
  (B - A + (n : ℂ) - 2 * (k : ℂ)) /
    ((ascPochhammer ℂ n).eval (A + B) *
      (ascPochhammer ℂ (n - k)).eval (B - A) *
      (B - A + (n : ℂ) - (k : ℂ)) *
      (ascPochhammer ℂ k).eval (A - B + 1))

/-- Definitional expansion of `wilsonPiPrefactor`. -/
theorem wilsonPiPrefactor_def (A B : ℂ) (n k : ℕ) :
    wilsonPiPrefactor A B n k =
      (B - A + (n : ℂ) - 2 * (k : ℂ)) /
        ((ascPochhammer ℂ n).eval (A + B) *
          (ascPochhammer ℂ (n - k)).eval (B - A) *
          (B - A + (n : ℂ) - (k : ℂ)) *
          (ascPochhammer ℂ k).eval (A - B + 1)) := by
  rfl

/-- **Limit `\label{eq:pibar}`**:
$\lim_{q \uparrow 1} (1 - q)^{2n}\,\pi_{n, k}(q^A, q^B \mid q) = \bar{\pi}_{n, k}$. -/
theorem tendsto_piPrefactor_wilsonPiPrefactor (A B : ℂ) {n k : ℕ} (hk : k ≤ n)
    (hab : (ascPochhammer ℂ n).eval (A + B) ≠ 0)
    (hba : (ascPochhammer ℂ (n - k)).eval (B - A) ≠ 0)
    (hmid : B - A + (n : ℂ) - (k : ℂ) ≠ 0)
    (hab1 : (ascPochhammer ℂ k).eval (A - B + 1) ≠ 0) :
    Filter.Tendsto
      (fun q : ℝ ↦
        (1 - (q : ℂ)) ^ (2 * n) * piPrefactor ((q : ℂ) ^ A) ((q : ℂ) ^ B) (q : ℂ) n k)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (wilsonPiPrefactor A B n k)) := by
  rw [wilsonPiPrefactor_def]
  have hch_ne : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hqk : Filter.Tendsto (fun q : ℝ ↦ (q : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa using (tendsto_cpow_nhdsWithin_one 1).pow k |>.congr (fun q ↦ by rw [Complex.cpow_one])
  have hbinom : Filter.Tendsto
      (fun q : ℝ ↦ (q : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) n k / (n.choose k : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have h1 := (hqk.mul (Hypergeometric.tendsto_qBinom_nhdsWithin_one n k)).div_const
      (n.choose k : ℂ)
    rwa [one_mul, div_self hch_ne] at h1
  have hnum := Hypergeometric.tendsto_one_sub_cpow_div_one_sub (B - A + (n : ℂ) - 2 * (k : ℂ))
  have hden := (((Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow (A + B) n).mul
    (Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow (B - A) (n - k))).mul
    (Hypergeometric.tendsto_one_sub_cpow_div_one_sub (B - A + (n : ℂ) - (k : ℂ)))).mul
    (Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow (A - B + 1) k)
  have hden_nz : (ascPochhammer ℂ n).eval (A + B) *
      (ascPochhammer ℂ (n - k)).eval (B - A) *
      (B - A + (n : ℂ) - (k : ℂ)) *
      (ascPochhammer ℂ k).eval (A - B + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hab hba) hmid) hab1
  have htot := hbinom.mul (hnum.div hden hden_nz)
  rw [one_mul] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_Ioo_one, hden.eventually_ne hden_nz] with q hq hden_q
  have hq_nz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.1.ne'
  have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hq.2.ne (Complex.ofReal_injective h.symm)
  have hd_ab : TauCeti.qPochhammer ((q : ℂ) ^ (A + B)) (q : ℂ) n ≠ 0 :=
    fun h0 ↦ hden_q (by simp [h0])
  have hd_ba : TauCeti.qPochhammer ((q : ℂ) ^ (B - A)) (q : ℂ) (n - k) ≠ 0 :=
    fun h0 ↦ hden_q (by simp [h0])
  have hd_mid : 1 - (q : ℂ) ^ (B - A + (n : ℂ) - (k : ℂ)) ≠ 0 :=
    fun h0 ↦ hden_q (by simp [h0])
  have hd_ab1 : TauCeti.qPochhammer ((q : ℂ) ^ (A - B + 1)) (q : ℂ) k ≠ 0 :=
    fun h0 ↦ hden_q (by simp [h0])
  have hp1 : ((q : ℂ) ^ B / (q : ℂ) ^ A) * (q : ℂ) ^ ((n : ℤ) - 2 * (k : ℤ)) =
      (q : ℂ) ^ (B - A + (n : ℂ) - 2 * (k : ℂ)) := by
    rw [← Complex.cpow_sub B A hq_nz,
      show B - A + (n : ℂ) - 2 * (k : ℂ) = B - A + (((n : ℤ) - 2 * (k : ℤ) : ℤ) : ℂ) by
        push_cast; ring,
      Complex.cpow_add _ _ hq_nz, Complex.cpow_intCast]
  have hp2 : ((q : ℂ) ^ B / (q : ℂ) ^ A) * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) =
      (q : ℂ) ^ (B - A + (n : ℂ) - (k : ℂ)) := by
    rw [← Complex.cpow_sub B A hq_nz,
      show B - A + (n : ℂ) - (k : ℂ) = B - A + (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hq_nz, Complex.cpow_intCast]
  have hp3 : ((q : ℂ) ^ A / (q : ℂ) ^ B) * (q : ℂ) = (q : ℂ) ^ (A - B + 1) := by
    rw [← Complex.cpow_sub A B hq_nz, Complex.cpow_add _ _ hq_nz, Complex.cpow_one]
  dsimp only [Pi.div_apply]
  rw [piPrefactor_def, hp1, hp2, hp3, ← Complex.cpow_add A B hq_nz,
    ← Complex.cpow_sub B A hq_nz]
  have hexp : (1 - (q : ℂ)) ^ (2 * n) =
      (1 - (q : ℂ)) ^ n * (1 - (q : ℂ)) ^ (n - k) * (1 - (q : ℂ)) ^ k := by
    rw [← pow_add, ← pow_add, show n + (n - k) + k = 2 * n by omega]
  rw [hexp]
  field_simp [h1q, hch_ne, hd_ab, hd_ba, hd_mid, hd_ab1,
    pow_ne_zero n h1q, pow_ne_zero (n - k) h1q, pow_ne_zero k h1q]

private lemma eventually_hypothesesH_cpow {A B C₀ D : ℂ} {n : ℕ}
    (hab_diff : ∀ j : ℤ, -(n : ℤ) - 1 ≤ j → j ≤ (n : ℤ) + 1 → A - B ≠ (j : ℂ))
    (hab_prod : ∀ r < n, A + B + (r : ℂ) ≠ 0)
    (ha_sq : ∀ r, 1 ≤ r → r + 1 ≤ 2 * n → 2 * A + (r : ℂ) ≠ 0)
    (hb_sq : ∀ r, 1 ≤ r → r + 1 ≤ 2 * n → 2 * B + (r : ℂ) ≠ 0)
    (hac : ∀ r < n, A + C₀ + (r : ℂ) ≠ 0)
    (had : ∀ r < n, A + D + (r : ℂ) ≠ 0)
    (hbc : ∀ r < n, B + C₀ + (r : ℂ) ≠ 0)
    (hbd : ∀ r < n, B + D + (r : ℂ) ≠ 0)
    (habcd : ∀ r, 1 ≤ r → r + 1 ≤ 2 * n → A + B + C₀ + D + (r : ℂ) - 1 ≠ 0) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      HypothesesH ((q : ℂ) ^ A) ((q : ℂ) ^ B) ((q : ℂ) ^ C₀) ((q : ℂ) ^ D) q n := by
  have hev_ab : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      ∀ j ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
        (q : ℂ) ^ (A - B - (j : ℂ)) ≠ 1 := by
    rw [eventually_all_finset]
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact eventually_cpow_ne_one (sub_ne_zero.mpr (hab_diff j hj.1 hj.2))
  have hev_pair : ∀ (U : ℂ), (∀ r < n, U + (r : ℂ) ≠ 0) →
      ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
        ∀ r ∈ Finset.range n, (q : ℂ) ^ (U + (r : ℂ)) ≠ 1 := by
    intro U hU
    rw [eventually_all_finset]
    intro r hr
    exact eventually_cpow_ne_one (hU r (Finset.mem_range.mp hr))
  have hev_sq : ∀ (U : ℂ), (∀ r, 1 ≤ r → r + 1 ≤ 2 * n → 2 * U + (r : ℂ) ≠ 0) →
      ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
        ∀ r ∈ Finset.Icc 1 (2 * n - 1), (q : ℂ) ^ (2 * U + (r : ℂ)) ≠ 1 := by
    intro U hU
    rw [eventually_all_finset]
    intro r hr
    rw [Finset.mem_Icc] at hr
    exact eventually_cpow_ne_one (hU r hr.1 (by omega))
  have hev_abcd : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      ∀ r ∈ Finset.Icc 1 (2 * n - 1), (q : ℂ) ^ (A + B + C₀ + D + (r : ℂ) - 1) ≠ 1 := by
    rw [eventually_all_finset]
    intro r hr
    rw [Finset.mem_Icc] at hr
    exact eventually_cpow_ne_one (habcd r hr.1 (by omega))
  filter_upwards [eventually_Ioo_one, hev_ab, hev_pair (A + B) hab_prod, hev_sq A ha_sq,
    hev_sq B hb_sq, hev_pair (A + C₀) hac, hev_pair (A + D) had, hev_pair (B + C₀) hbc,
    hev_pair (B + D) hbd, hev_abcd] with
    q hq h_ab h_abp h_asq h_bsq h_ac h_ad h_bc h_bd h_abcd
  have hq_nz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.1.ne'
  refine ⟨hq.1, hq.2, cpow_ofReal_ne_zero hq.1 A, cpow_ofReal_ne_zero hq.1 B,
    cpow_ofReal_ne_zero hq.1 C₀, cpow_ofReal_ne_zero hq.1 D,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj1 hj2 heq
    apply h_ab j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)
    rw [Complex.cpow_sub (A - B) (j : ℂ) hq_nz, Complex.cpow_intCast, Complex.cpow_sub A B hq_nz,
      heq, div_self (zpow_ne_zero j hq_nz)]
  · intro r hr heq
    apply h_abp r (Finset.mem_range.mpr hr)
    rw [Complex.cpow_add (A + B) (r : ℂ) hq_nz, Complex.cpow_add A B hq_nz, Complex.cpow_natCast,
      heq, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hq_nz)]
  · intro r hr1 hr2 heq
    apply h_asq r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
    rw [Complex.cpow_add (2 * A) (r : ℂ) hq_nz, two_mul, Complex.cpow_add A A hq_nz, ← sq,
      Complex.cpow_natCast, heq, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hq_nz)]
  · intro r hr1 hr2 heq
    apply h_bsq r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
    rw [Complex.cpow_add (2 * B) (r : ℂ) hq_nz, two_mul, Complex.cpow_add B B hq_nz, ← sq,
      Complex.cpow_natCast, heq, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hq_nz)]
  · intro r hr heq
    apply h_ac r (Finset.mem_range.mpr hr)
    rw [Complex.cpow_add (A + C₀) (r : ℂ) hq_nz, Complex.cpow_add A C₀ hq_nz,
      Complex.cpow_natCast, heq, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hq_nz)]
  · intro r hr heq
    apply h_ad r (Finset.mem_range.mpr hr)
    rw [Complex.cpow_add (A + D) (r : ℂ) hq_nz, Complex.cpow_add A D hq_nz, Complex.cpow_natCast,
      heq, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hq_nz)]
  · intro r hr heq
    apply h_bc r (Finset.mem_range.mpr hr)
    rw [Complex.cpow_add (B + C₀) (r : ℂ) hq_nz, Complex.cpow_add B C₀ hq_nz,
      Complex.cpow_natCast, heq, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hq_nz)]
  · intro r hr heq
    apply h_bd r (Finset.mem_range.mpr hr)
    rw [Complex.cpow_add (B + D) (r : ℂ) hq_nz, Complex.cpow_add B D hq_nz, Complex.cpow_natCast,
      heq, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hq_nz)]
  · intro r hr1 hr2 heq
    apply h_abcd r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
    have hrew : A + B + C₀ + D + (r : ℂ) - 1 =
        (A + B + C₀ + D) - ((1 - (r : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [hrew, Complex.cpow_sub (A + B + C₀ + D) _ hq_nz, Complex.cpow_intCast,
      Complex.cpow_add (A + B + C₀) D hq_nz, Complex.cpow_add (A + B) C₀ hq_nz,
      Complex.cpow_add A B hq_nz, heq, div_self (zpow_ne_zero _ hq_nz)]

private lemma ascPochhammer_ne_zero_of_forall {U : ℂ} {m : ℕ}
    (hU : ∀ r < m, U + (r : ℂ) ≠ 0) : (ascPochhammer ℂ m).eval U ≠ 0 := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero (ih fun j hj ↦ hU j (Nat.lt_succ_of_lt hj)) (hU r (Nat.lt_succ_self r))

/-- **Proposition 6.1 over `ℂ[X]`**:
for generic parameters $(A, B, C_0, D)$ and $0 \le m \le n$, passing to the limit $q \uparrow 1$ in
Theorem 5.1 yields the exact polynomial Wilson--Racah connection identity in $Y = X^2$:
$$W_m(Y; A, B, C_0, D) = \sum_{k=0}^n \bar{\pi}_{n, k}\,\bar{\omega}_{n, m}\,
R_m^{\mathrm{Racah}}(\lambda(k); A + D - 1, B + C_0 - 1, -n - 1, A - B)\,
\binom{n}{k}\,\rho_k(\sqrt{Y}; A)\,\rho_{n-k}(\sqrt{Y}; B).$$ -/
theorem prop_racahlimit_complex {A B C₀ D : ℂ} {n m : ℕ} (hm : m ≤ n)
    (hab_diff : ∀ j : ℤ, -(n : ℤ) - 1 ≤ j → j ≤ (n : ℤ) + 1 → A - B ≠ (j : ℂ))
    (hab_prod : ∀ r < n, A + B + (r : ℂ) ≠ 0)
    (ha_sq : ∀ r, 1 ≤ r → r + 1 ≤ 2 * n → 2 * A + (r : ℂ) ≠ 0)
    (hb_sq : ∀ r, 1 ≤ r → r + 1 ≤ 2 * n → 2 * B + (r : ℂ) ≠ 0)
    (hac : ∀ r < n, A + C₀ + (r : ℂ) ≠ 0)
    (had : ∀ r < n, A + D + (r : ℂ) ≠ 0)
    (hbc : ∀ r < n, B + C₀ + (r : ℂ) ≠ 0)
    (hbd : ∀ r < n, B + D + (r : ℂ) ≠ 0)
    (habcd : ∀ r, 1 ≤ r → r + 1 ≤ 2 * n → A + B + C₀ + D + (r : ℂ) - 1 ≠ 0) :
    complexWilsonPoly A B C₀ D m =
      ∑ k ∈ Finset.range (n + 1),
        (wilsonPiPrefactor A B n k * wilsonOmegaPrefactor A B C₀ D m *
          (Hypergeometric.racahPolynomial m (A + D - 1) (B + C₀ - 1) (-(n : ℂ) - 1)
            (A - B)).eval ((k : ℂ) * ((k : ℂ) + A - B - (n : ℂ))) *
          (n.choose k : ℂ)) •
          (wilsonGenPower A k * wilsonGenPower B (n - k)) := by
  have heval_sq : ∀ X₀ : ℂ,
      (complexWilsonPoly A B C₀ D m).eval (X₀ ^ 2) =
        (∑ k ∈ Finset.range (n + 1),
          (wilsonPiPrefactor A B n k * wilsonOmegaPrefactor A B C₀ D m *
            (Hypergeometric.racahPolynomial m (A + D - 1) (B + C₀ - 1) (-(n : ℂ) - 1)
              (A - B)).eval ((k : ℂ) * ((k : ℂ) + A - B - (n : ℂ))) *
            (n.choose k : ℂ)) •
            (wilsonGenPower A k * wilsonGenPower B (n - k))).eval (X₀ ^ 2) := by
    intro X₀
    have hden_w : ∀ j ≤ m, (ascPochhammer ℂ j).eval (A + B) ≠ 0 ∧
        (ascPochhammer ℂ j).eval (A + C₀) ≠ 0 ∧ (ascPochhammer ℂ j).eval (A + D) ≠ 0 := by
      intro j hj
      by_cases hm0 : m = 0
      · subst hm0; have hj0 : j = 0 := by omega
        subst hj0; simp
      · refine ⟨ascPochhammer_ne_zero_of_forall fun r hr ↦ hab_prod r (by omega),
          ascPochhammer_ne_zero_of_forall fun r hr ↦ hac r (by omega),
          ascPochhammer_ne_zero_of_forall fun r hr ↦ had r (by omega)⟩
    have hlhs := tendsto_askeyWilsonPoly_complexWilsonPoly A B C₀ D X₀ m hden_w
    have hrhs : Filter.Tendsto
        (fun q : ℝ ↦
          (∑ k ∈ Finset.range (n + 1),
            (piPrefactor ((q : ℂ) ^ A) ((q : ℂ) ^ B) (q : ℂ) n k *
              omegaPrefactor ((q : ℂ) ^ A) ((q : ℂ) ^ B) ((q : ℂ) ^ C₀) ((q : ℂ) ^ D) (q : ℂ) m *
              (qRacahPoly (connAlpha ((q : ℂ) ^ A) ((q : ℂ) ^ D) (q : ℂ))
                (connBeta ((q : ℂ) ^ B) ((q : ℂ) ^ C₀) (q : ℂ))
                (connGamma (q : ℂ) n) (connDelta ((q : ℂ) ^ A) ((q : ℂ) ^ B)) (q : ℂ) m).eval
                (connNode ((q : ℂ) ^ A) ((q : ℂ) ^ B) (q : ℂ) n k)) •
              genPowerBernstein ((q : ℂ) ^ A) ((q : ℂ) ^ B) (q : ℂ) n k).eval
            (joukowsky ((q : ℂ) ^ (Complex.I * X₀))) / (1 - (q : ℂ)) ^ (3 * m))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds ((∑ k ∈ Finset.range (n + 1),
          (wilsonPiPrefactor A B n k * wilsonOmegaPrefactor A B C₀ D m *
            (Hypergeometric.racahPolynomial m (A + D - 1) (B + C₀ - 1) (-(n : ℂ) - 1)
              (A - B)).eval ((k : ℂ) * ((k : ℂ) + A - B - (n : ℂ))) *
            (n.choose k : ℂ)) •
            (wilsonGenPower A k * wilsonGenPower B (n - k))).eval (X₀ ^ 2))) := by
      rw [eval_finsetSum]
      simp_rw [eval_finsetSum, Finset.sum_div]
      refine tendsto_sum_finset _ fun k hk ↦ ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hab_n : (ascPochhammer ℂ n).eval (A + B) ≠ 0 :=
        ascPochhammer_ne_zero_of_forall hab_prod
      have hba_nk : (ascPochhammer ℂ (n - k)).eval (B - A) ≠ 0 := by
        refine ascPochhammer_ne_zero_of_forall fun r hr ↦ ?_
        intro h0
        apply hab_diff (r : ℤ) (by omega) (by omega)
        linear_combination -h0
      have hmid_nk : B - A + (n : ℂ) - (k : ℂ) ≠ 0 := by
        intro h0
        apply hab_diff ((n : ℤ) - (k : ℤ)) (by omega) (by omega)
        push_cast; linear_combination -h0
      have hab1_k : (ascPochhammer ℂ k).eval (A - B + 1) ≠ 0 := by
        refine ascPochhammer_ne_zero_of_forall fun r hr ↦ ?_
        intro h0
        apply hab_diff (-(r : ℤ) - 1) (by omega) (by omega)
        push_cast; linear_combination h0
      have hden_racah : ∀ r ≤ m,
          (ascPochhammer ℂ r).eval ((A + D - 1) + 1) ≠ 0 ∧
            (ascPochhammer ℂ r).eval ((B + C₀ - 1) + (A - B) + 1) ≠ 0 ∧
            (ascPochhammer ℂ r).eval ((-(n : ℂ) - 1) + 1) ≠ 0 := by
        intro r hr
        obtain ⟨_, hac_r, had_r⟩ := hden_w r hr
        have hneg_n : (ascPochhammer ℂ r).eval (-(n : ℂ)) ≠ 0 := by
          rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
          exact mul_ne_zero (pow_ne_zero r (by norm_num))
            (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (hr.trans hm)).ne')
        refine ⟨by simpa using had_r,
          by convert hac_r using 2; ring,
          by simpa using hneg_n⟩
      have hracah_raw := Polynomial.tendsto_qRacahPoly_eval_racahPolynomial m
        (A + D - 1) (B + C₀ - 1) (-(n : ℂ) - 1) (A - B) (k : ℤ) hden_racah
      have hnode_rw : ((k : ℤ) : ℂ) *
          (((k : ℤ) : ℂ) + (-(n : ℂ) - 1) + (A - B) + 1) =
          (k : ℂ) * ((k : ℂ) + A - B - (n : ℂ)) := by push_cast; ring
      rw [hnode_rw] at hracah_raw
      have hracah : Filter.Tendsto
          (fun q : ℝ ↦
            (qRacahPoly (connAlpha ((q : ℂ) ^ A) ((q : ℂ) ^ D) (q : ℂ))
              (connBeta ((q : ℂ) ^ B) ((q : ℂ) ^ C₀) (q : ℂ))
              (connGamma (q : ℂ) n) (connDelta ((q : ℂ) ^ A) ((q : ℂ) ^ B)) (q : ℂ) m).eval
              (connNode ((q : ℂ) ^ A) ((q : ℂ) ^ B) (q : ℂ) n k))
          (nhdsWithin 1 (Set.Iio 1))
          (nhds ((Hypergeometric.racahPolynomial m (A + D - 1) (B + C₀ - 1) (-(n : ℂ) - 1)
            (A - B)).eval ((k : ℂ) * ((k : ℂ) + A - B - (n : ℂ))))) := by
        refine hracah_raw.congr' ?_
        filter_upwards [eventually_Ioo_one] with q hq
        have hq_nz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.1.ne'
        have hpα : (q : ℂ) ^ (A + D - 1) = connAlpha ((q : ℂ) ^ A) ((q : ℂ) ^ D) (q : ℂ) := by
          rw [connAlpha_def, Complex.cpow_sub _ _ hq_nz, Complex.cpow_add _ _ hq_nz,
            Complex.cpow_one]
        have hpβ : (q : ℂ) ^ (B + C₀ - 1) = connBeta ((q : ℂ) ^ B) ((q : ℂ) ^ C₀) (q : ℂ) := by
          rw [connBeta_def, Complex.cpow_sub _ _ hq_nz, Complex.cpow_add _ _ hq_nz,
            Complex.cpow_one]
        have hpγ : (q : ℂ) ^ (-(n : ℂ) - 1) = connGamma (q : ℂ) n := by
          rw [connGamma_def, show -(n : ℂ) - 1 = ((-(n : ℤ) - 1 : ℤ) : ℂ) by push_cast; rfl,
            Complex.cpow_intCast]
        have hpδ : (q : ℂ) ^ (A - B) = connDelta ((q : ℂ) ^ A) ((q : ℂ) ^ B) := by
          rw [connDelta_def, Complex.cpow_sub _ _ hq_nz]
        rw [hpα, hpβ, hpγ, hpδ, ← connNode_eq_qRacahNode]
      have hterm := (((((tendsto_piPrefactor_wilsonPiPrefactor A B hkle hab_n hba_nk hmid_nk hab1_k
        ).mul (tendsto_omegaPrefactor_wilsonOmegaPrefactor A B C₀ D m)).mul hracah).mul
        (tendsto_const_nhds (x := (n.choose k : ℂ)))).mul
        (tendsto_askeyWilsonMonomial_wilsonGenPower A X₀ k)).mul
        (tendsto_askeyWilsonMonomial_wilsonGenPower B X₀ (n - k))
      rw [eval_smul, eval_mul, smul_eq_mul, ← mul_assoc]
      refine hterm.congr' ?_
      filter_upwards [eventually_Ioo_one] with q hq
      have h1q : 1 - (q : ℂ) ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hq.2.ne (Complex.ofReal_injective h.symm)
      rw [eval_smul, smul_eq_mul, genPowerBernstein_def, unnormGenPower_def, eval_mul, eval_C,
        eval_mul, show (3 * (m : ℤ) : ℤ) = ((3 * m : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg (1 - (q : ℂ)), zpow_natCast (1 - (q : ℂ)),
        show (1 - (q : ℂ)) ^ (2 * n) =
          (1 - (q : ℂ)) ^ (2 * k) * (1 - (q : ℂ)) ^ (2 * (n - k)) by
          rw [← pow_add, show 2 * k + 2 * (n - k) = 2 * n by omega]]
      field_simp [pow_ne_zero (2 * k) h1q, pow_ne_zero (2 * (n - k)) h1q, pow_ne_zero (3 * m) h1q]
    have hev_eq :
        (fun q : ℝ ↦
          (askeyWilsonPoly ((q : ℂ) ^ A) ((q : ℂ) ^ B) ((q : ℂ) ^ C₀) ((q : ℂ) ^ D) (q : ℂ) m).eval
            (joukowsky ((q : ℂ) ^ (Complex.I * X₀))) / (1 - (q : ℂ)) ^ (3 * m)) =ᶠ[
          nhdsWithin 1 (Set.Iio 1)]
        (fun q : ℝ ↦
          (∑ k ∈ Finset.range (n + 1),
            (piPrefactor ((q : ℂ) ^ A) ((q : ℂ) ^ B) (q : ℂ) n k *
              omegaPrefactor ((q : ℂ) ^ A) ((q : ℂ) ^ B) ((q : ℂ) ^ C₀) ((q : ℂ) ^ D) (q : ℂ) m *
              (qRacahPoly (connAlpha ((q : ℂ) ^ A) ((q : ℂ) ^ D) (q : ℂ))
                (connBeta ((q : ℂ) ^ B) ((q : ℂ) ^ C₀) (q : ℂ))
                (connGamma (q : ℂ) n) (connDelta ((q : ℂ) ^ A) ((q : ℂ) ^ B)) (q : ℂ) m).eval
                (connNode ((q : ℂ) ^ A) ((q : ℂ) ^ B) (q : ℂ) n k)) •
              genPowerBernstein ((q : ℂ) ^ A) ((q : ℂ) ^ B) (q : ℂ) n k).eval
            (joukowsky ((q : ℂ) ^ (Complex.I * X₀))) / (1 - (q : ℂ)) ^ (3 * m)) := by
      filter_upwards [eventually_hypothesesH_cpow hab_diff hab_prod ha_sq hb_sq
        hac had hbc hbd habcd] with q hH
      rw [hH.thm_explicit_expansion hm]
    exact tendsto_nhds_unique (hlhs.congr' hev_eq) hrhs
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hinf : ((fun y : ℝ ↦ (y : ℂ)) '' Set.Ici 0).Infinite :=
    (Set.Ici_infinite 0).image (fun _ _ _ _ h ↦ Complex.ofReal_injective h)
  refine hinf.mono ?_
  rintro _ ⟨y, hy, rfl⟩
  have hsq : (y : ℂ) = ((Real.sqrt y : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hy]
  dsimp only
  rw [hsq]
  exact heval_sq (Real.sqrt y : ℂ)

/-- **Proposition 6.1 over `ℝ[X]`**:
for positive real Wilson parameters `a, b, c, d > 0` with `a - b ∉ {-(n + 1), ..., n + 1}` and
`0 ≤ m ≤ n`, `Polynomial.wilsonPoly a b c d m` expands in the Wilson generalized-power products
`wilsonBasisPoly a k * wilsonBasisPoly b (n - k)` with Racah connection coefficients. -/
theorem prop_racahlimit_real {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {n m : ℕ} (hm : m ≤ n)
    (hab_diff : ∀ j : ℤ, -(n : ℤ) - 1 ≤ j → j ≤ (n : ℤ) + 1 → a - b ≠ (j : ℝ)) :
    Polynomial.wilsonPoly a b c d m =
      ∑ k ∈ Finset.range (n + 1),
        (((b - a + (n : ℝ) - 2 * (k : ℝ)) /
            ((ascPochhammer ℝ n).eval (a + b) *
              (ascPochhammer ℝ (n - k)).eval (b - a) *
              (b - a + (n : ℝ) - (k : ℝ)) *
              (ascPochhammer ℝ k).eval (a - b + 1))) *
          ((ascPochhammer ℝ m).eval (a + b) * (ascPochhammer ℝ m).eval (a + c) *
            (ascPochhammer ℝ m).eval (a + d)) *
          (Hypergeometric.racahPolynomial m (a + d - 1) (b + c - 1) (-(n : ℝ) - 1)
            (a - b)).eval ((k : ℝ) * ((k : ℝ) + a - b - (n : ℝ))) *
          (n.choose k : ℝ)) •
          (Polynomial.wilsonBasisPoly a k * Polynomial.wilsonBasisPoly b (n - k)) := by
  have map_asc : ∀ (r : ℕ) (u : ℝ),
      (((ascPochhammer ℝ r).eval u : ℝ) : ℂ) = (ascPochhammer ℂ r).eval (u : ℂ) := by
    intro r u
    change Complex.ofRealHom ((ascPochhammer ℝ r).eval u) = (ascPochhammer ℂ r).eval (u : ℂ)
    rw [← eval_map_apply, ascPochhammer_map]
    rfl
  have hc_eq := prop_racahlimit_complex (A := (a : ℂ)) (B := (b : ℂ)) (C₀ := (c : ℂ))
    (D := (d : ℂ)) hm
    (fun j hj1 hj2 heq ↦ hab_diff j hj1 hj2 (Complex.ofReal_injective (by push_cast; exact heq)))
    (fun r _ heq ↦ by
      have : a + b + (r : ℝ) = 0 := Complex.ofReal_injective (by push_cast; exact heq); linarith)
    (fun r _ _ heq ↦ by
      have : 2 * a + (r : ℝ) = 0 := Complex.ofReal_injective (by push_cast; exact heq); linarith)
    (fun r _ _ heq ↦ by
      have : 2 * b + (r : ℝ) = 0 := Complex.ofReal_injective (by push_cast; exact heq); linarith)
    (fun r _ heq ↦ by
      have : a + c + (r : ℝ) = 0 := Complex.ofReal_injective (by push_cast; exact heq); linarith)
    (fun r _ heq ↦ by
      have : a + d + (r : ℝ) = 0 := Complex.ofReal_injective (by push_cast; exact heq); linarith)
    (fun r _ heq ↦ by
      have : b + c + (r : ℝ) = 0 := Complex.ofReal_injective (by push_cast; exact heq); linarith)
    (fun r _ heq ↦ by
      have : b + d + (r : ℝ) = 0 := Complex.ofReal_injective (by push_cast; exact heq); linarith)
    (fun r hr1 _ heq ↦ by
      have hr_val : a + b + c + d + (r : ℝ) - 1 = 0 :=
        Complex.ofReal_injective (by push_cast; exact heq)
      have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith)
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [map_wilsonPoly_ofReal, hc_eq, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_C_mul, smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul,
    map_wilsonBasisPoly_ofReal, map_wilsonBasisPoly_ofReal]
  congr 2
  have hrac_map :
      (((Hypergeometric.racahPolynomial m (a + d - 1) (b + c - 1) (-(n : ℝ) - 1)
          (a - b)).eval ((k : ℝ) * ((k : ℝ) + a - b - (n : ℝ))) : ℝ) : ℂ) =
        (Hypergeometric.racahPolynomial m ((a : ℂ) + (d : ℂ) - 1) ((b : ℂ) + (c : ℂ) - 1)
          (-(n : ℂ) - 1) ((a : ℂ) - (b : ℂ))).eval
          ((k : ℂ) * ((k : ℂ) + (a : ℂ) - (b : ℂ) - (n : ℂ))) := by
    change Complex.ofRealHom ((Hypergeometric.racahPolynomial _ _ _ _ _).eval _) = _
    rw [← eval_map_apply, Hypergeometric.map_racahPolynomial]
    congr 1 <;>
      simp only [map_add, map_sub, map_mul, map_neg, map_one, map_natCast, Complex.ofRealHom_eq_coe]
  rw [wilsonPiPrefactor_def, wilsonOmegaPrefactor_def]
  simp only [map_mul, map_div₀, map_add, map_sub, map_ofNat, map_natCast, Complex.ofRealHom_eq_coe]
  rw [map_asc n (a + b), map_asc (n - k) (b - a), map_asc k (a - b + 1),
    map_asc m (a + b), map_asc m (a + c), map_asc m (a + d), hrac_map]
  push_cast
  rfl

/-! ### 2. Degeneration to the $q$-Linear Level -/

private lemma eventually_ne_zero_cocompact : ∀ᶠ Λ : ℂ in Filter.cocompact ℂ, Λ ≠ 0 := by
  rw [← Metric.cobounded_eq_cocompact]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with Λ hΛ h0
  simp [h0] at hΛ

private lemma tendsto_inv_cocompact_zero_complex :
    Filter.Tendsto (fun Λ : ℂ ↦ Λ⁻¹) (Filter.cocompact ℂ) (nhds 0) := by
  rw [← Metric.cobounded_eq_cocompact, tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv]
  exact tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop

/-- **$q$-Racah $\to$ $q$-Hahn degeneration**:
under $b = \Lambda \to \infty$ and $c = \widehat{c} / \Lambda$, the $q$-Racah polynomial at
$\mu_\Lambda(k) = q^{-k} + (a / \Lambda) q^{k - n}$ converges to the $q$-Hahn polynomial
$Q_m(q^{-k}; a d / q, \widehat{c} / q, n \mid q)$. -/
theorem tendsto_qRacah_qLinear_qHahn (a cHat d : ℂ) {q : ℂ} (hq : q ≠ 0) (n k m : ℕ)
    (hqq : ∀ r ≤ m, TauCeti.qPochhammer q q r ≠ 0)
    (had : ∀ r ≤ m, TauCeti.qPochhammer (a * d) q r ≠ 0)
    (hqn : ∀ r ≤ m, TauCeti.qPochhammer (q ^ (-(n : ℤ))) q r ≠ 0) :
    Filter.Tendsto
      (fun Λ : ℂ ↦
        (qRacahPoly (connAlpha a d q) (connBeta Λ (cHat / Λ) q)
          (connGamma q n) (connDelta a Λ) q m).eval (connNode a Λ q n k))
      (Filter.cocompact ℂ)
      (nhds ((Polynomial.qHahnPoly (a * d / q) (cHat / q) n q m).eval (q ^ (-(k : ℤ))))) := by
  have hδ : Filter.Tendsto (fun Λ : ℂ ↦ a / Λ) (Filter.cocompact ℂ) (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_cocompact_zero_complex.const_mul a
  have had_q : ∀ r ≤ m, TauCeti.qPochhammer ((a * d / q) * q) q r ≠ 0 := by
    intro r hr
    rw [div_mul_cancel₀ _ hq]
    exact had r hr
  have hlim := Polynomial.tendsto_qRacahPoly_eval_qHahnPoly (Filter.cocompact ℂ)
    (a * d / q) (cHat / q) n hq m (k : ℤ) (fun Λ : ℂ ↦ a / Λ) hδ hqq had_q hqn
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_zero_cocompact] with Λ hΛ
  have hβ : connBeta Λ (cHat / Λ) q = cHat / q := by
    rw [connBeta_def, mul_div_cancel₀ cHat hΛ]
  rw [connAlpha_def, hβ, connGamma_def, connDelta_def, connNode_eq_qRacahNode, connGamma_def,
    connDelta_def]

/-- **Prefactor limit `\label{eq:omega-qlinear-limit}`**:
$\lim_{\Lambda \to \infty} \Lambda^{-m} \omega_{n, m}(a, \Lambda, \widehat{c}/\Lambda, d \mid q) =
(-1)^m q^{\binom{m}{2}} (a d; q)_m$. -/
theorem tendsto_omegaPrefactor_qLinear {a : ℂ} (ha : a ≠ 0) (cHat d q : ℂ) (m : ℕ) :
    Filter.Tendsto
      (fun Λ : ℂ ↦ Λ ^ (-(m : ℤ)) * omegaPrefactor a Λ (cHat / Λ) d q m)
      (Filter.cocompact ℂ)
      (nhds ((-1 : ℂ) ^ m * q ^ (m.choose 2) * TauCeti.qPochhammer (a * d) q m)) := by
  have h1 := Hypergeometric.tendsto_inv_pow_mul_qPochhammer_of_cocompact
    (l := Filter.cocompact ℂ) (Λ := id) a q m tendsto_id
  have h2 : Filter.Tendsto (fun Λ : ℂ ↦ TauCeti.qPochhammer (a * (cHat / Λ)) q m)
      (Filter.cocompact ℂ) (nhds 1) := by
    have hz : Filter.Tendsto (fun Λ : ℂ ↦ a * (cHat / Λ)) (Filter.cocompact ℂ) (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_cocompact_zero_complex.const_mul cHat).const_mul a
    exact tendsto_qPochhammer_zero_left_of_tendsto q m hz
  have htot := ((tendsto_const_nhds (x := a ^ (-(m : ℤ))).mul h1).mul h2).mul
    (tendsto_const_nhds (x := TauCeti.qPochhammer (a * d) q m))
  have hval : a ^ (-(m : ℤ)) * ((-a) ^ m * q ^ (m.choose 2)) * 1 *
      TauCeti.qPochhammer (a * d) q m =
      (-1 : ℂ) ^ m * q ^ (m.choose 2) * TauCeti.qPochhammer (a * d) q m := by
    rw [zpow_neg, zpow_natCast, neg_eq_neg_one_mul a, mul_pow, mul_one]
    field_simp [pow_ne_zero m ha]
  rw [hval] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ne_zero_cocompact] with Λ _
  dsimp only [id_eq]
  rw [omegaPrefactor_def, mul_comm a Λ]
  ring

/-- **Prefactor limit `\label{eq:pi-qlinear-limit}`**:
$\lim_{\Lambda \to \infty} \Lambda^{2n - k} \pi_{n, k}(a, \Lambda \mid q) =
(-1)^k a^{-k} q^{-\binom{n}{2} - \binom{n - k}{2}} \frac{\qbinom{n}{k}_q}{\binom{n}{k}}$. -/
theorem tendsto_piPrefactor_qLinear {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) {n k : ℕ}
    (hk : k ≤ n) :
    Filter.Tendsto
      (fun Λ : ℂ ↦ Λ ^ ((2 * n - k : ℕ) : ℤ) * piPrefactor a Λ q n k)
      (Filter.cocompact ℂ)
      (nhds ((-1 : ℂ) ^ k * a ^ (-(k : ℤ)) *
        q ^ (-((n.choose 2 : ℤ) + ((n - k).choose 2 : ℤ))) *
        (QAnalogue.qBinom q n k / (n.choose k : ℂ)))) := by
  have hratio : Filter.Tendsto
      (fun Λ : ℂ ↦
        (Λ⁻¹ - a⁻¹ * q ^ ((n : ℤ) - 2 * (k : ℤ))) /
          (Λ⁻¹ - a⁻¹ * q ^ ((n : ℤ) - (k : ℤ))))
      (Filter.cocompact ℂ) (nhds (q ^ (-(k : ℤ)))) := by
    have hnum := tendsto_inv_cocompact_zero_complex.sub
      (tendsto_const_nhds (x := a⁻¹ * q ^ ((n : ℤ) - 2 * (k : ℤ))))
    have hden := tendsto_inv_cocompact_zero_complex.sub
      (tendsto_const_nhds (x := a⁻¹ * q ^ ((n : ℤ) - (k : ℤ))))
    have hden_nz : (0 : ℂ) - a⁻¹ * q ^ ((n : ℤ) - (k : ℤ)) ≠ 0 := by
      rw [zero_sub, neg_ne_zero]
      exact mul_ne_zero (inv_ne_zero ha) (zpow_ne_zero _ hq)
    have hdiv := hnum.div hden hden_nz
    have hsimp : ((0 : ℂ) - a⁻¹ * q ^ ((n : ℤ) - 2 * (k : ℤ))) /
        ((0 : ℂ) - a⁻¹ * q ^ ((n : ℤ) - (k : ℤ))) = q ^ (-(k : ℤ)) := by
      rw [zero_sub, zero_sub, neg_div_neg_eq, mul_div_mul_left _ _ (inv_ne_zero ha),
        ← zpow_sub₀ hq]
      congr 1; omega
    rwa [hsimp] at hdiv
  have hp_ab := Hypergeometric.tendsto_inv_pow_mul_qPochhammer_of_cocompact
    (l := Filter.cocompact ℂ) (Λ := id) a q n tendsto_id
  have hp_ba := Hypergeometric.tendsto_inv_pow_mul_qPochhammer_of_cocompact
    (l := Filter.cocompact ℂ) (Λ := id) a⁻¹ q (n - k) tendsto_id
  have hp_abq : Filter.Tendsto (fun Λ : ℂ ↦ TauCeti.qPochhammer ((a / Λ) * q) q k)
      (Filter.cocompact ℂ) (nhds 1) := by
    have hz : Filter.Tendsto (fun Λ : ℂ ↦ (a / Λ) * q) (Filter.cocompact ℂ) (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_cocompact_zero_complex.const_mul a).mul_const q
    exact tendsto_qPochhammer_zero_left_of_tendsto q k hz
  have hden_prod := (hp_ab.mul hp_ba).mul hp_abq
  have hden_val : ((-a) ^ n * q ^ (n.choose 2)) * ((-a⁻¹) ^ (n - k) * q ^ ((n - k).choose 2)) * 1 =
      (-1 : ℂ) ^ k * a ^ k * q ^ (n.choose 2 + (n - k).choose 2) := by
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ k := by
      rw [← pow_add, show n + (n - k) = k + 2 * (n - k) by omega, pow_add, pow_mul]
      norm_num
    have ha_pow : a ^ n * (a⁻¹) ^ (n - k) = a ^ k := by
      have hnk : a ^ n = a ^ k * a ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hnk, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero (n - k) ha), mul_one]
    rw [neg_eq_neg_one_mul a, neg_eq_neg_one_mul a⁻¹, mul_pow, mul_pow, pow_add, mul_one]
    calc
      ((-1 : ℂ) ^ n * a ^ n * q ^ (n.choose 2)) *
          ((-1 : ℂ) ^ (n - k) * (a⁻¹) ^ (n - k) * q ^ ((n - k).choose 2))
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - k)) * (a ^ n * (a⁻¹) ^ (n - k)) *
            (q ^ (n.choose 2) * q ^ ((n - k).choose 2)) := by ring
      _ = (-1 : ℂ) ^ k * a ^ k * (q ^ (n.choose 2) * q ^ ((n - k).choose 2)) := by
            rw [hsign, ha_pow]
  rw [hden_val] at hden_prod
  have hden_nz : (-1 : ℂ) ^ k * a ^ k * q ^ (n.choose 2 + (n - k).choose 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) (pow_ne_zero k ha))
      (pow_ne_zero _ hq)
  have hcomb := (tendsto_const_nhds
    (x := q ^ k * QAnalogue.qBinom q n k / (n.choose k : ℂ)).mul
    (hratio.div hden_prod hden_nz))
  have htarget :
      (q ^ k * QAnalogue.qBinom q n k / (n.choose k : ℂ)) *
          (q ^ (-(k : ℤ)) / ((-1 : ℂ) ^ k * a ^ k * q ^ (n.choose 2 + (n - k).choose 2))) =
        (-1 : ℂ) ^ k * a ^ (-(k : ℤ)) *
          q ^ (-((n.choose 2 : ℤ) + ((n - k).choose 2 : ℤ))) *
          (QAnalogue.qBinom q n k / (n.choose k : ℂ)) := by
    have hsign_sq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hqp : q ^ (-((n.choose 2 : ℤ) + ((n - k).choose 2 : ℤ))) =
        (q ^ (n.choose 2 + (n - k).choose 2))⁻¹ := by
      rw [show (n.choose 2 : ℤ) + ((n - k).choose 2 : ℤ) =
          ((n.choose 2 + (n - k).choose 2 : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast]
    rw [zpow_neg q (k : ℤ), zpow_natCast q k, zpow_neg a (k : ℤ), zpow_natCast a k, hqp,
      div_eq_mul_inv (q ^ k)⁻¹, mul_inv, mul_inv,
      show ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k from inv_eq_of_mul_eq_one_right hsign_sq]
    have hq_canc : q ^ k * (q ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero k hq)
    calc
      (q ^ k * QAnalogue.qBinom q n k / (n.choose k : ℂ)) *
          ((q ^ k)⁻¹ * (((-1 : ℂ) ^ k * (a ^ k)⁻¹) *
            (q ^ (n.choose 2 + (n - k).choose 2))⁻¹))
        = (q ^ k * (q ^ k)⁻¹) * ((-1 : ℂ) ^ k * (a ^ k)⁻¹ *
            (q ^ (n.choose 2 + (n - k).choose 2))⁻¹ *
            (QAnalogue.qBinom q n k / (n.choose k : ℂ))) := by ring
      _ = (-1 : ℂ) ^ k * (a ^ k)⁻¹ * (q ^ (n.choose 2 + (n - k).choose 2))⁻¹ *
            (QAnalogue.qBinom q n k / (n.choose k : ℂ)) := by rw [hq_canc, one_mul]
  have hev_lin : ∀ᶠ Λ : ℂ in Filter.cocompact ℂ,
      Λ⁻¹ - a⁻¹ * q ^ ((n : ℤ) - (k : ℤ)) ≠ 0 := by
    have hden_lim := tendsto_inv_cocompact_zero_complex.sub
      (tendsto_const_nhds (x := a⁻¹ * q ^ ((n : ℤ) - (k : ℤ))))
    have h0_nz : (0 : ℂ) - a⁻¹ * q ^ ((n : ℤ) - (k : ℤ)) ≠ 0 := by
      rw [zero_sub, neg_ne_zero]
      exact mul_ne_zero (inv_ne_zero ha) (zpow_ne_zero _ hq)
    exact hden_lim.eventually_ne h0_nz
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ne_zero_cocompact, hev_lin, hden_prod.eventually_ne hden_nz] with
    Λ hΛ hlin0 hprod_nz
  dsimp only [id_eq] at hprod_nz
  have hp1_ne : TauCeti.qPochhammer (Λ * a) q n ≠ 0 := fun h0 ↦ hprod_nz (by simp [h0])
  have hp2_ne : TauCeti.qPochhammer (Λ * a⁻¹) q (n - k) ≠ 0 := fun h0 ↦ hprod_nz (by simp [h0])
  have hp3_ne : TauCeti.qPochhammer ((a / Λ) * q) q k ≠ 0 := fun h0 ↦ hprod_nz (by simp [h0])
  have hch_ne : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  dsimp only [id_eq, Pi.div_apply]
  rw [piPrefactor_def]
  have hΛ_pow : Λ ^ ((2 * n - k : ℕ) : ℤ) =
      (Λ ^ (-(n : ℤ)))⁻¹ * (Λ ^ (-((n - k : ℕ) : ℤ)))⁻¹ := by
    rw [← zpow_neg Λ (-(n : ℤ)), ← zpow_neg Λ (-((n - k : ℕ) : ℤ)), neg_neg, neg_neg,
      ← zpow_add₀ hΛ]
    congr 1; omega
  have hlin_num : 1 - (Λ / a) * q ^ ((n : ℤ) - 2 * (k : ℤ)) =
      Λ * (Λ⁻¹ - a⁻¹ * q ^ ((n : ℤ) - 2 * (k : ℤ))) := by
    rw [mul_sub, mul_inv_cancel₀ hΛ, div_eq_mul_inv]; ring
  have hlin_den : 1 - (Λ / a) * q ^ ((n : ℤ) - (k : ℤ)) =
      Λ * (Λ⁻¹ - a⁻¹ * q ^ ((n : ℤ) - (k : ℤ))) := by
    rw [mul_sub, mul_inv_cancel₀ hΛ, div_eq_mul_inv]; ring
  rw [hΛ_pow, hlin_num, hlin_den, mul_comm a Λ, div_eq_mul_inv Λ a]
  have hΛ_inv_n : Λ ^ (-(n : ℤ)) ≠ 0 := zpow_ne_zero _ hΛ
  have hΛ_inv_nk : Λ ^ (-((n - k : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hΛ
  field_simp [hΛ, hch_ne, hΛ_inv_n, hΛ_inv_nk, hlin0, hp1_ne, hp2_ne, hp3_ne]

/-- **Proposition 6.2**:
combined $q$-Hahn degeneration of the $q$-Racah polynomial factor and both connection prefactors
under $b = \Lambda \to \infty$, $c = \widehat{c} / \Lambda$. -/
theorem prop_limits_qHahn_degeneration {a : ℂ} (ha : a ≠ 0) (cHat d : ℂ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ n)
    (had : ∀ r < m, a * d ≠ (q : ℂ) ^ (-(r : ℤ))) :
    Filter.Tendsto
        (fun Λ : ℂ ↦
          (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta Λ (cHat / Λ) (q : ℂ))
            (connGamma (q : ℂ) n) (connDelta a Λ) (q : ℂ) m).eval (connNode a Λ (q : ℂ) n k))
        (Filter.cocompact ℂ)
        (nhds ((Polynomial.qHahnPoly (a * d / (q : ℂ)) (cHat / (q : ℂ)) n (q : ℂ) m).eval
          ((q : ℂ) ^ (-(k : ℤ))))) ∧
      Filter.Tendsto
        (fun Λ : ℂ ↦ Λ ^ (-(m : ℤ)) * omegaPrefactor a Λ (cHat / Λ) d (q : ℂ) m)
        (Filter.cocompact ℂ)
        (nhds ((-1 : ℂ) ^ m * (q : ℂ) ^ (m.choose 2) *
          TauCeti.qPochhammer (a * d) (q : ℂ) m)) ∧
      Filter.Tendsto
        (fun Λ : ℂ ↦ Λ ^ ((2 * n - k : ℕ) : ℤ) * piPrefactor a Λ (q : ℂ) n k)
        (Filter.cocompact ℂ)
        (nhds ((-1 : ℂ) ^ k * a ^ (-(k : ℤ)) *
          (q : ℂ) ^ (-((n.choose 2 : ℤ) + ((n - k).choose 2 : ℤ))) *
          (QAnalogue.qBinom (q : ℂ) n k / (n.choose k : ℂ)))) := by
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqq : ∀ r ≤ m, TauCeti.qPochhammer (q : ℂ) (q : ℂ) r ≠ 0 :=
    fun r _ ↦ qPochhammer_q_ne_zero_of_Ioo hq0 hq1 r
  have had_p : ∀ r ≤ m, TauCeti.qPochhammer (a * d) (q : ℂ) r ≠ 0 := by
    intro r hr
    rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
    intro j hj
    have hjm : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) hr
    exact fun h0 ↦ had j hjm (by
      rw [zpow_neg, zpow_natCast]
      exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h0).symm)
  have hqn_p : ∀ r ≤ m, TauCeti.qPochhammer ((q : ℂ) ^ (-(n : ℤ))) (q : ℂ) r ≠ 0 := by
    intro r hr
    rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
    intro j hj
    have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) (hr.trans hm)
    rw [← zpow_natCast (q : ℂ) j, ← zpow_add₀ hqc]
    intro h0
    have hc : q ^ (-(n : ℤ) + (j : ℤ)) = 1 := by
      have h1 : (q : ℂ) ^ (-(n : ℤ) + (j : ℤ)) = 1 := (sub_eq_zero.mp h0).symm
      rw [← Complex.ofReal_zpow] at h1
      exact Complex.ofReal_injective h1
    have hexp := zpow_right_injective₀ hq0 hq1.ne (hc.trans (zpow_zero q).symm)
    omega
  exact ⟨tendsto_qRacah_qLinear_qHahn a cHat d hqc n k m hqq had_p hqn_p,
    tendsto_omegaPrefactor_qLinear ha cHat d (q : ℂ) m,
    tendsto_piPrefactor_qLinear ha hqc hk⟩

/-! ### 3. Discrete Bernstein--Hahn Connection and Theorem 4.5 -/

/-- **Falling-factorial Chu--Vandermonde identity**:
$\sum_{k=0}^n \binom{n}{k} x^{[k]} y^{[n-k]} = (x + y)^{[n]}$. -/
theorem sum_choose_descPochhammer_eval {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * ((descPochhammer R k).eval x * (descPochhammer R (n - k)).eval y) =
      (descPochhammer R n).eval (x + y) := by
  induction n with
  | zero => simp [descPochhammer_zero]
  | succ n ih =>
    rw [descPochhammer_succ_eval, ← ih, Finset.sum_mul]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        (n.choose k : R) * ((descPochhammer R k).eval x * (descPochhammer R (n - k)).eval y) *
            (x + y - (n : R)) =
          (n.choose k : R) *
              ((descPochhammer R (k + 1)).eval x * (descPochhammer R (n + 1 - (k + 1))).eval y) +
            (n.choose k : R) *
              ((descPochhammer R k).eval x * (descPochhammer R (n + 1 - k)).eval y) := by
      intro k hk
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hn_eq : (n : R) = (k : R) + ((n - k : ℕ) : R) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hkle]
      have hsub : n + 1 - k = n - k + 1 := by omega
      rw [Nat.succ_sub_succ_eq_sub, hsub, descPochhammer_succ_eval, descPochhammer_succ_eval,
        hn_eq]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hs1 :
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) *
            ((descPochhammer R (k + 1)).eval x * (descPochhammer R (n + 1 - (k + 1))).eval y)) =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then 0 else (n.choose (k - 1) : R)) *
            ((descPochhammer R k).eval x * (descPochhammer R (n + 1 - k)).eval y) := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
    have hs2 :
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) *
            ((descPochhammer R k).eval x * (descPochhammer R (n + 1 - k)).eval y)) =
        ∑ k ∈ Finset.range (n + 2),
          (n.choose k : R) *
            ((descPochhammer R k).eval x * (descPochhammer R (n + 1 - k)).eval y) := by
      rw [Finset.sum_range_succ _ (n + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.cast_zero, zero_mul, add_zero]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← add_mul, ← Nat.cast_add,
        Nat.choose_succ_succ n j]

/-- Discrete Bernstein polynomial
$b^n_k(N, X) = \binom{n}{k} X^{[k]} (N - X)^{[n - k]} / N^{[n]}$ on $\{0, \dots, N\}$
(`RAGZ 1998`). -/
noncomputable def discreteBernsteinPoly {K : Type*} [Field K] (N n k : ℕ) : K[X] :=
  C ((n.choose k : K) / (N.descFactorial n : K)) *
    (descPochhammer K k * (descPochhammer K (n - k)).comp (C (N : K) - X))

/-- Definitional expansion of `discreteBernsteinPoly`. -/
theorem discreteBernsteinPoly_def {K : Type*} [Field K] (N n k : ℕ) :
    discreteBernsteinPoly N n k =
      C ((n.choose k : K) / (N.descFactorial n : K)) *
        (descPochhammer K k * (descPochhammer K (n - k)).comp (C (N : K) - X)) := by
  rfl

/-- Partition of unity $\sum_{k=0}^n b^n_k(N, X) = 1$ for `n ≤ N`. -/
theorem sum_discreteBernsteinPoly_eq_one {K : Type*} [Field K] [CharZero K] {N n : ℕ}
    (hn : n ≤ N) :
    ∑ k ∈ Finset.range (n + 1), discreteBernsteinPoly (K := K) N n k = 1 := by
  have hN_ne : (N.descFactorial n : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hn).ne'
  apply Polynomial.funext
  intro x
  rw [eval_one, eval_finsetSum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (discreteBernsteinPoly (K := K) N n k).eval x =
        (N.descFactorial n : K)⁻¹ *
          ((n.choose k : K) *
            ((descPochhammer K k).eval x * (descPochhammer K (n - k)).eval ((N : K) - x))) := by
    intro k _
    rw [discreteBernsteinPoly_def, eval_mul, eval_C, eval_mul, eval_comp, eval_sub, eval_C, eval_X,
      div_eq_inv_mul, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_descPochhammer_eval x ((N : K) - x),
    add_sub_cancel, descPochhammer_eval_eq_descFactorial, inv_mul_cancel₀ hN_ne]

/-- Nonnegativity of `discreteBernsteinPoly` on the grid `{0, ..., N}`. -/
theorem eval_discreteBernsteinPoly_nonneg {N n k x : ℕ} (hx : x ≤ N) :
    0 ≤ (discreteBernsteinPoly (K := ℝ) N n k).eval (x : ℝ) := by
  rw [discreteBernsteinPoly_def, eval_mul, eval_C, eval_mul, eval_comp, eval_sub, eval_C, eval_X,
    show (N : ℝ) - (x : ℝ) = ((N - x : ℕ) : ℝ) by rw [Nat.cast_sub hx],
    descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial]
  positivity

private lemma descPochhammer_div_eq_sum_discreteBernsteinPoly {K : Type*} [Field K] [CharZero K]
    {N n r : ℕ} (hrn : r ≤ n) (hnN : n ≤ N) :
    C ((N.descFactorial r : K)⁻¹) * descPochhammer K r =
      ∑ k ∈ Finset.range (n + 1),
        ((k.descFactorial r : K) / (n.descFactorial r : K)) •
          discreteBernsteinPoly (K := K) N n k := by
  have hn_df : (n.descFactorial r : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hrn).ne'
  have hN_df : (N.descFactorial n : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hnN).ne'
  have hN_split : (N.descFactorial n : K) =
      (N.descFactorial r : K) * ((N - r).descFactorial (n - r) : K) := by
    have hm := congrArg (Polynomial.eval (N : K)) (descPochhammer_mul (R := K) r (n - r))
    rw [Nat.add_sub_of_le hrn, eval_mul, eval_comp, eval_sub, eval_X, eval_natCast,
      show (N : K) - (r : K) = ((N - r : ℕ) : K) by rw [Nat.cast_sub (hrn.trans hnN)],
      descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
      descPochhammer_eval_eq_descFactorial] at hm
    exact hm.symm
  have hN_r : (N.descFactorial r : K) ≠ 0 := left_ne_zero_of_mul (hN_split ▸ hN_df)
  have hNr_nr : ((N - r).descFactorial (n - r) : K) ≠ 0 := right_ne_zero_of_mul (hN_split ▸ hN_df)
  apply Polynomial.funext
  intro x
  rw [eval_mul, eval_C, eval_finsetSum]
  have hsplit_range : n + 1 = r + (n - r + 1) := by omega
  rw [hsplit_range, Finset.sum_range_add]
  have hlow : ∑ k ∈ Finset.range r,
      (((k.descFactorial r : K) / (n.descFactorial r : K)) •
        discreteBernsteinPoly (K := K) N n k).eval x = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk), Nat.cast_zero, zero_div,
      zero_smul, eval_zero]
  rw [hlow, zero_add]
  have hcomb_coeff : ∀ j ≤ n - r,
      (((r + j).descFactorial r : K) / (n.descFactorial r : K)) *
          (((n.choose (r + j) : K) / (N.descFactorial n : K))) =
        (N.descFactorial n : K)⁻¹ * (((n - r).choose j : K)) := by
    intro j hj
    have hnat : (r + j).descFactorial r * n.choose (r + j) =
        n.descFactorial r * (n - r).choose j := by
      have h1 : (r + j).descFactorial r = r.factorial * (r + j).choose r :=
        Nat.descFactorial_eq_factorial_mul_choose (r + j) r
      have h2 : n.descFactorial r = r.factorial * n.choose r :=
        Nat.descFactorial_eq_factorial_mul_choose n r
      have h3 : (r + j).choose r * n.choose (r + j) = n.choose r * (n - r).choose j := by
        have hc := Nat.choose_mul (n := n) (k := r + j) (s := r) (Nat.le_add_right r j)
        have hsub : r + j - r = j := Nat.add_sub_cancel_left r j
        rw [hsub] at hc
        linarith
      calc
        (r + j).descFactorial r * n.choose (r + j)
          = r.factorial * ((r + j).choose r * n.choose (r + j)) := by rw [h1]; ring
        _ = r.factorial * (n.choose r * (n - r).choose j) := by rw [h3]
        _ = n.descFactorial r * (n - r).choose j := by rw [h2]; ring
    have hcast : ((r + j).descFactorial r : K) * (n.choose (r + j) : K) =
        (n.descFactorial r : K) * ((n - r).choose j : K) := by exact_mod_cast hnat
    field_simp [hn_df, hN_df]
    linear_combination hcast
  have hterm : ∀ j ∈ Finset.range (n - r + 1),
      ((((r + j).descFactorial r : K) / (n.descFactorial r : K)) •
        discreteBernsteinPoly (K := K) N n (r + j)).eval x =
        ((N.descFactorial n : K)⁻¹ * (descPochhammer K r).eval x) *
          (((n - r).choose j : K) *
            ((descPochhammer K j).eval (x - (r : K)) *
              (descPochhammer K (n - r - j)).eval ((N : K) - x))) := by
    intro j hj
    have hjle : j ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul_x := congrArg (Polynomial.eval x) (descPochhammer_mul (R := K) r j)
    rw [eval_mul, eval_comp, eval_sub, eval_X, eval_natCast] at hmul_x
    rw [eval_smul, smul_eq_mul, discreteBernsteinPoly_def, eval_mul, eval_C, eval_mul, eval_comp,
      eval_sub, eval_C, eval_X, ← mul_assoc, hcomb_coeff j hjle, ← hmul_x,
      show n - (r + j) = n - r - j by omega]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_choose_descPochhammer_eval (x - (r : K)) ((N : K) - x) (n - r),
    show x - (r : K) + ((N : K) - x) = ((N - r : ℕ) : K) by
      rw [Nat.cast_sub (hrn.trans hnN)]; ring,
    descPochhammer_eval_eq_descFactorial, hN_split]
  field_simp [hN_r, hNr_nr]

/-- **Rubinstein--Area--Godoy--Zarzo (1998) discrete Bernstein--Hahn connection**:
for any characteristic-zero field `K`, parameters `ξ η : K`, and degrees `m ≤ n ≤ N`,
$$H_m(X; \xi, \eta, N) = \sum_{k=0}^n H_m(k; \xi, \eta, n)\,b^n_k(N, X).$$ -/
theorem hahnPoly_eq_sum_discreteBernsteinPoly {K : Type*} [Field K] [CharZero K]
    (ξ η : K) {N n m : ℕ} (hm : m ≤ n) (hn : n ≤ N) :
    Polynomial.hahnPoly ξ η N m =
      ∑ k ∈ Finset.range (n + 1),
        (Polynomial.hahnPoly ξ η n m).eval (k : K) • discreteBernsteinPoly N n k := by
  have hpoch_neg : ∀ r : ℕ,
      (ascPochhammer K r).comp (-X) = C ((-1 : K) ^ r) * descPochhammer K r := by
    intro r
    apply Polynomial.funext
    intro x
    rw [eval_comp, eval_neg, eval_X, eval_mul, eval_C, ascPochhammer_eval_neg_eq_descPochhammer]
  have hneg_nat : ∀ (M r : ℕ),
      (ascPochhammer K r).eval (-(M : K)) = (-1 : K) ^ r * (M.descFactorial r : K) := by
    intro M r
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have hsign_cancel : ∀ (c M : K) (r : ℕ),
      (c / ((r.factorial : K) * ((-1 : K) ^ r * M) * (ascPochhammer K r).eval (ξ + 1))) *
        (-1 : K) ^ r =
      (c / ((r.factorial : K) * (ascPochhammer K r).eval (ξ + 1))) * M⁻¹ := by
    intro c M r
    have hsr : (-1 : K) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    by_cases hM : M = 0
    · simp [hM]
    · by_cases hden : (r.factorial : K) * (ascPochhammer K r).eval (ξ + 1) = 0
      · have h0 : (r.factorial : K) * ((-1 : K) ^ r * M) *
            (ascPochhammer K r).eval (ξ + 1) = 0 := by
          linear_combination ((-1 : K) ^ r * M) * hden
        rw [h0, hden, div_zero, zero_mul, zero_mul]
      · field_simp [hsr, hM, hden]
  simp_rw [Polynomial.eval_hahnPoly]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm, Polynomial.hahnPoly_def]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans hm
  set num_r : K :=
    (ascPochhammer K r).eval (-(m : K)) * (ascPochhammer K r).eval ((m : K) + ξ + η + 1)
  set c_r : K := num_r / ((r.factorial : K) * (ascPochhammer K r).eval (ξ + 1))
  have hlhs_r :
      C (num_r / ((r.factorial : K) * (ascPochhammer K r).eval (-(N : K)) *
          (ascPochhammer K r).eval (ξ + 1))) * (ascPochhammer K r).comp (-X) =
        c_r • (C ((N.descFactorial r : K)⁻¹) * descPochhammer K r) := by
    rw [hpoch_neg r, hneg_nat N r, ← mul_assoc, ← C.map_mul, hsign_cancel, C.map_mul,
      smul_eq_C_mul, mul_assoc]
  rw [hlhs_r, descPochhammer_div_eq_sum_discreteBernsteinPoly hrn hn, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, hneg_nat n r, hneg_nat k r, ← mul_assoc, hsign_cancel]
  congr 1
  ring

/-- **Theorem 4.5**:
structural dichotomy between the linear lattice and the $q$-quadratic lattice (`0 < q < 1`):
1. On the linear lattice, `discreteBernsteinPoly N n k` (`m ≤ n ≤ N`) is simultaneously a
   nonnegative partition of unity on `{0, ..., N}` and carries the exact Hahn connection.
2. On the $q$-quadratic lattice, `affineBernsteinPoly` is a nonnegative partition of unity on
   `[x_0, x_n]`, but its affine factors fail the Askey--Wilson weight-shift mechanism.
3. On the $q$-quadratic lattice under `HypothesesH` in the positive real regime
   `0 < a, b < 1`, `q < a / b < q⁻¹`, `a ≠ b`, `1 ≤ n`, `genPowerBernstein` carries the
   closed-form $q$-Racah connection, whereas its binomial normalization has no scalar partition of
   unity (and is nonconstant), and its unique unity normalization `piPrefactorContinued` changes
   sign on `[-1, 1]`. -/
theorem thm_dichotomy {a b c d q : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hq_lt : q < a / b) (hlt_qinv : a / b < q⁻¹) (hab_ne : a ≠ b) {n : ℕ} (hn : 1 ≤ n)
    (hH : HypothesesH (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) q n) :
    -- (1) Linear lattice: partition of unity, grid nonnegativity, and Hahn connection
    (∀ (N : ℕ), n ≤ N →
      ∑ k ∈ Finset.range (n + 1), discreteBernsteinPoly (K := ℝ) N n k = 1 ∧
      (∀ k ≤ n, ∀ x ≤ N, 0 ≤ (discreteBernsteinPoly (K := ℝ) N n k).eval (x : ℝ)) ∧
      (∀ (ξ η : ℝ) (m : ℕ), m ≤ n →
        Polynomial.hahnPoly ξ η N m =
          ∑ k ∈ Finset.range (n + 1),
            (Polynomial.hahnPoly ξ η n m).eval (k : ℝ) • discreteBernsteinPoly N n k)) ∧
    -- (2) q-quadratic affine Bernstein side: partition of unity + nonnegativity vs no weight shift
    (∀ {x₀ xₙ : ℝ}, x₀ < xₙ →
      ∑ k ∈ Finset.range (n + 1), affineBernsteinPoly x₀ xₙ n k = 1 ∧
      (∀ k ≤ n, ∀ x ∈ Set.Icc x₀ xₙ, 0 ≤ (affineBernsteinPoly x₀ xₙ n k).eval x)) ∧
    (∀ {k : ℕ}, 2 ≤ k →
      (¬ ∃ κ : ℂ,
          askeyWilsonMonomial (-1 : ℂ) (q : ℂ) 1 ^ k =
            C κ * askeyWilsonMonomial (-1 : ℂ) (q : ℂ) k) ∧
        (¬ ∃ κ : ℂ,
          askeyWilsonMonomial (1 : ℂ) (q : ℂ) 1 ^ k =
            C κ * askeyWilsonMonomial (1 : ℂ) (q : ℂ) k)) ∧
    (|c| < 1 → |d| < 1 → ∀ {k : ℕ}, 2 ≤ k →
      ¬ ∃ κ : ℂ, ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
        (askeyWilsonMonomial (a : ℂ) (q : ℂ) 1 ^ k).eval (Real.cos θ : ℂ) *
            askeyWilsonTrigWeight (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) (q : ℂ) θ =
          κ * askeyWilsonTrigWeight ((a : ℂ) * (q : ℂ) ^ k) (b : ℂ) (c : ℂ) (d : ℂ) (q : ℂ) θ) ∧
    -- (3) q-quadratic generalized-power side: q-Racah connection vs partition obstruction
    (∀ m ≤ n,
      askeyWilsonPoly (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) (q : ℂ) m =
        ∑ k ∈ Finset.range (n + 1),
          (piPrefactor (a : ℂ) (b : ℂ) (q : ℂ) n k *
            omegaPrefactor (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) (q : ℂ) m *
            (qRacahPoly (connAlpha (a : ℂ) (d : ℂ) (q : ℂ))
              (connBeta (b : ℂ) (c : ℂ) (q : ℂ))
              (connGamma (q : ℂ) n) (connDelta (a : ℂ) (b : ℂ)) (q : ℂ) m).eval
              (connNode (a : ℂ) (b : ℂ) (q : ℂ) n k)) •
            genPowerBernstein (a : ℂ) (b : ℂ) (q : ℂ) n k) ∧
    (∀ γ : ℝ, C γ * binomialGenPowerSum a b q n ≠ 1) ∧
    (∀ γ : ℝ, binomialGenPowerSum a b q n ≠ C γ) ∧
    (realPiPrefactorContinued a b q n 0 * realPiPrefactorContinued a b q n n < 0 ∧
      ∃ k ≤ n, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        realPiPrefactorContinued a b q n k * (genPowerBernstein a b q n k).eval x < 0) := by
  have hq0 : 0 < q := hH.hq_pos
  have hq1 : q < 1 := hH.hq_lt_one
  have hpoch_ne : TauCeti.qPochhammer (b / a) q n ≠ TauCeti.qPochhammer (a / b) q n := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · have hba_qinv : b / a < q⁻¹ := by
        rw [← inv_div]
        exact (inv_lt_inv₀ (div_pos ha0 hb0) hq0).mpr hq_lt
      obtain ⟨hp1, hn1⟩ := qPochhammer_ba_pos_ab_neg hq0 hq1 ha0 hlt hba_qinv hn
      linarith
    · obtain ⟨hp1, hn1⟩ := qPochhammer_ba_pos_ab_neg hq0 hq1 hb0 hgt hlt_qinv hn
      linarith
  have hab_poch_ne : TauCeti.qPochhammer (a * b) q n ≠ 0 := by
    rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
    intro r _
    have hab_lt : a * b < 1 := (mul_le_of_le_one_right ha0.le hb1.le).trans_lt ha1
    have hle : a * b * q ^ r ≤ a * b :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1.le)
    linarith
  obtain ⟨_, hpi_prod, hsign⟩ :=
    prop_obstruction_sign_changing hq0 hq1 ha0 ha1 hb0 hb1 hq_lt hlt_qinv hab_ne hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hpi_prod, hsign⟩⟩
  · intro N hN
    exact ⟨sum_discreteBernsteinPoly_eq_one hN,
      fun k _ x hx ↦ eval_discreteBernsteinPoly_nonneg hx,
      fun ξ η m hm ↦ hahnPoly_eq_sum_discreteBernsteinPoly ξ η hm hN⟩
  · intro x₀ xₙ hlt
    exact ⟨sum_affineBernsteinPoly x₀ xₙ n,
      fun k _ x hx ↦ eval_affineBernsteinPoly_nonneg hlt n k hx⟩
  · intro k hk
    exact prop_spectralnotOP_affine_factors_not_smul hH.q_ne_zero
      (fun h1 ↦ hq1.ne (Complex.ofReal_injective h1)) hk
  · intro hc1 hd1 k hk
    have ha_norm : ‖(a : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]; exact ha1
    have hb_norm : ‖(b : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hb0.le]; exact hb1
    have hc_norm : ‖(c : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have hd_norm : ‖(d : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    exact prop_spectralnotOP_no_weight_shift hH.ha ha_norm hb_norm hc_norm hd_norm hq0 hq1 hk
  · intro m hm
    exact hH.thm_explicit_expansion hm
  · exact prop_obstruction_no_scalar_partition_of_unity ha0.ne' hb0.ne' q hpoch_ne
  · exact prop_obstruction_not_constant ha0.ne' hb0.ne' q hab_poch_ne hpoch_ne

/-- Non-vacuity witness for `thm_dichotomy`: the Table 1 rational benchmark
$(a, b, c, d, q, n) = (3/10, 1/5, 3/20, 1/10, 3/5, 8)$ satisfies every hypothesis of
Theorem 4.5. -/
theorem dichotomy_table1_witness :
    ∃ (a b c d q : ℝ) (n : ℕ),
      0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ q < a / b ∧ a / b < q⁻¹ ∧ a ≠ b ∧ 1 ≤ n ∧
        HypothesesH (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) q n ∧
        realPiPrefactorContinued a b q n 0 * realPiPrefactorContinued a b q n n < 0 := by
  refine ⟨3 / 10, 1 / 5, 3 / 20, 1 / 10, 3 / 5, 8,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by omega, ?_, ?_⟩
  · have h8 := table1_hypothesesH_eight
    convert h8 using 1 <;> push_cast <;> norm_num
  · exact (prop_obstruction_sign_changing (a := 3 / 10) (b := 1 / 5) (q := 3 / 5) (n := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega)).2.1

end Papers.arxiv_2608_04802
