module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, Tim Huber, James
   McLaughlin, Dongxi Ye, "Vanishing Coefficients in Products of Quintuple Products",
   arXiv:2606.06701v1, https://arxiv.org/abs/2606.06701v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06701.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Jacobi Triple Product, Watson's Quintuple Product, and Formal-Analytic Series Bridges

This module proves **Theorem 1** (`\ref{jtpt}`), **Theorem 2** (`\ref{qpt1}`), the repaired
infinite-product identities for `\eqref{anqn}` and the fourfold Jacobi sum (lines 239–242), and
the bidirectional formal `LaurentSeries ℤ` / `PowerSeries ℤ` ↔ analytic `HasSum` bridges for
Taylor Daniels, Tim Huber, James McLaughlin, and Dongxi Ye, *Vanishing coefficients in products
of quintuple products* (`arXiv:2606.06701`).
-/

@[expose] public section

namespace Papers.arxiv_2606_06701

section Theorem1AndTheorem2

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
lemma norm_pow_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

omit [CompleteSpace 𝕜] in
lemma norm_zpow_pos_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {p : ℤ} (hp : 0 < p) : ‖q ^ p‖ < 1 := by
  have hp_nat : p = (p.toNat : ℤ) := (Int.toNat_of_nonneg hp.le).symm
  rw [hp_nat, zpow_natCast]
  exact norm_pow_lt_one hq (by omega)

omit [CompleteSpace 𝕜] in
private lemma neg_one_zpow_sq_one (n : ℤ) : (-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), ← two_mul, zpow_mul, zpow_two,
    neg_mul_neg, one_mul, one_zpow]

omit [CompleteSpace 𝕜] in
private lemma neg_one_pow_natAbs (n : ℤ) : (-1 : 𝕜) ^ n.natAbs = (-1 : 𝕜) ^ n := by
  rw [← zpow_natCast]
  rcases Int.natAbs_eq n with h | h
  · rw [← h]
  · have h' : (n.natAbs : ℤ) = -n := by omega
    rw [h', zpow_neg]
    exact inv_eq_of_mul_eq_one_right (neg_one_zpow_sq_one n)

omit [CompleteSpace 𝕜] in
private lemma neg_zpow_three_mul (z : 𝕜) (n : ℤ) :
    (-z) ^ (3 * n) = (-1 : 𝕜) ^ n * z ^ (3 * n) := by
  rw [neg_eq_neg_one_mul z, mul_zpow, zpow_mul (-1 : 𝕜) 3 n,
    show (-1 : 𝕜) ^ (3 : ℤ) = -1 by norm_num]

/-- **Theorem 1, first form (`\ref{jtpt}`, `\eqref{6t1eq}`)**:
for $\lVert q \rVert < 1$ and $z \ne 0$,
$\sum_{n = -\infty}^\infty (-z)^n q^{n^2} = \langle z q; q^2 \rangle_\infty$. -/
theorem jtpt_sq {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' n : ℤ, (-z) ^ n * q ^ (n ^ 2)) = bracketInf (z * q) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [bracketInf_def]
    simp only [mul_zero, zero_pow two_ne_zero, TauCeti.qPochhammerInf_zero_right, sub_zero,
      mul_one]
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro n hn
      rw [zero_zpow _ (pow_ne_zero 2 hn), mul_zero]
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have hzq : z * q ≠ 0 := mul_ne_zero hz hq0
    rw [bracketInf_def,
      show TauCeti.qPochhammerInf (z * q) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ 2 / (z * q)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (z * q) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ 2 / (z * q)) (q ^ 2) by ring,
      ← QCalculus.tsum_jacobi_triple_product hq2 hzq]
    refine tsum_congr fun n ↦ ?_
    have hexp : 2 * (n * (n - 1) / 2) + n = n ^ 2 := by
      have h2 := Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self n)
      linarith
    rw [neg_eq_neg_one_mul z, mul_zpow, mul_zpow z q n, ← zpow_natCast q 2, ← zpow_mul,
      Nat.cast_ofNat]
    calc (-1 : 𝕜) ^ n * z ^ n * q ^ (n ^ 2)
        = (-1 : 𝕜) ^ n * z ^ n * (q ^ (2 * (n * (n - 1) / 2)) * q ^ n) := by
          rw [← zpow_add₀ hq0, hexp]
      _ = (-1 : 𝕜) ^ n * q ^ (2 * (n * (n - 1) / 2)) * (z ^ n * q ^ n) := by ring

/-- **Theorem 1, second form (`\ref{jtpt}`, `\eqref{eq:TripleProduct}`)**:
for $\lVert q \rVert < 1$ and $z \ne 0$,
$\sum_{n = -\infty}^\infty (-z)^n q^{n(n - 1)/2} = \langle z; q \rangle_\infty$. -/
theorem jtpt_tri {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' n : ℤ, (-z) ^ n * q ^ (n * (n - 1) / 2)) = bracketInf z q := by
  rw [bracketInf_def,
    show TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q *
        TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf z q *
        TauCeti.qPochhammerInf (q / z) q by ring,
    ← QCalculus.tsum_jacobi_triple_product hq hz]
  refine tsum_congr fun n ↦ ?_
  rw [neg_eq_neg_one_mul z, mul_zpow]
  ring

/-- **Theorem 1 (`\ref{jtpt}`)** combining both Jacobi triple product identities `\eqref{6t1eq}`
and `\eqref{eq:TripleProduct}`. -/
theorem jtpt {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    ((∑' n : ℤ, (-z) ^ n * q ^ (n ^ 2)) = bracketInf (z * q) (q ^ 2)) ∧
      ((∑' n : ℤ, (-z) ^ n * q ^ (n * (n - 1) / 2)) = bracketInf z q) :=
  ⟨jtpt_sq hq hz, jtpt_tri hq hz⟩

/-- Series form of **Theorem 2 (`\ref{qpt1}`, `\eqref{qpideq}`)**:
for $\lVert q \rVert < 1$ and $z \ne 0$,
$Q(z, q) = \sum_{n = -\infty}^\infty q^{(3n - 1)n / 2} z^{3n} (1 - z q^n)$. -/
theorem quintProd_eq_tsum {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    quintProd z q = ∑' n : ℤ, q ^ ((3 * n - 1) * n / 2) * z ^ (3 * n) * (1 - z * q ^ n) := by
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  by_cases hq0 : q = 0
  · subst hq0
    rw [quintProd_def, QCalculus.quintupleProduct_zero_right, tsum_eq_single (0 : ℤ)]
    · simp [sub_eq_add_neg]
    · intro n hn
      have hpos : (3 * n - 1) * n / 2 ≠ 0 := by
        have hle : 2 ≤ (3 * n - 1) * n := by
          rcases lt_or_gt_of_ne hn with h | h <;> nlinarith
        omega
      rw [zero_zpow _ hpos, zero_mul, zero_mul]
  · rw [quintProd_def, ← QCalculus.tsum_quintuple_product_add hq hnz,
      ← (QCalculus.summable_norm_quintuple_product_left hq hnz).of_norm.tsum_add
        (QCalculus.summable_norm_quintuple_product_right hq hnz).of_norm]
    refine tsum_congr fun n ↦ ?_
    have hexp1 : n * (3 * n - 1) = (3 * n - 1) * n := mul_comm _ _
    have hexp2 : n * (3 * n + 1) / 2 = (3 * n - 1) * n / 2 + n := by
      have h1 := two_mul_pentagonal_int n
      have h2 := two_mul_pentagonal_int (-n)
      have h3 : (3 * (-n) - 1) * (-n) = (3 * n - 1) * n + 2 * n := by ring
      have h4 : n * (3 * n + 1) = (3 * n - 1) * n + 2 * n := by ring
      rw [h3] at h2
      rw [h4]
      omega
    have hz1 : (-z) ^ (3 * n + 1) = -((-1 : 𝕜) ^ n * z ^ (3 * n) * z) := by
      rw [zpow_add₀ hnz, zpow_one, neg_zpow_three_mul]
      ring
    rw [hexp1, hexp2, zpow_add₀ hq0, neg_zpow_three_mul, hz1]
    calc (-1 : 𝕜) ^ n * q ^ ((3 * n - 1) * n / 2) * ((-1 : 𝕜) ^ n * z ^ (3 * n)) +
            (-1 : 𝕜) ^ n * (q ^ ((3 * n - 1) * n / 2) * q ^ n) *
              -((-1 : 𝕜) ^ n * z ^ (3 * n) * z)
        = ((-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n) *
            (q ^ ((3 * n - 1) * n / 2) * z ^ (3 * n) * (1 - z * q ^ n)) := by ring
      _ = q ^ ((3 * n - 1) * n / 2) * z ^ (3 * n) * (1 - z * q ^ n) := by
          rw [neg_one_zpow_sq_one, one_mul]

/-- Jacobi trisection form of **Theorem 2 (`\ref{qpt1}`, `\eqref{qpideq}`)**:
for $\lVert q \rVert < 1$ and $z \ne 0$,
$Q(z, q) = \langle -q z^3; q^3 \rangle_\infty - z \langle -q^2 z^3; q^3 \rangle_\infty$. -/
theorem quintProd_eq_bracketInf_trisection {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    quintProd z q =
      bracketInf (-q * z ^ 3) (q ^ 3) - z * bracketInf (-q ^ 2 * z ^ 3) (q ^ 3) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [quintProd_def, bracketInf_def, sub_eq_add_neg]
  · rw [quintProd_def,
      QCalculus.quintupleProduct_eq_jacobi_trisection hq hq0 (neg_ne_zero.mpr hz),
      bracketInf_def, bracketInf_def]
    have hcube : (-z) ^ 3 = -z ^ 3 := by ring
    have hq1 : q * (-z) ^ 3 = -q * z ^ 3 := by ring
    have hq2 : q ^ 2 * (-z) ^ 3 = -q ^ 2 * z ^ 3 := by ring
    have hd1 : q ^ 3 / (-q * z ^ 3) = q ^ 2 / (-z) ^ 3 := by
      rw [hcube]
      field_simp [hq0, hz]
    have hd2 : q ^ 3 / (-q ^ 2 * z ^ 3) = q / (-z) ^ 3 := by
      rw [hcube]
      field_simp [hq0, hz]
    rw [hq1, hq2, hd1, hd2]
    ring

/-- **Theorem 2 (`\ref{qpt1}`, `\eqref{qpideq}`)**: full three-part Watson quintuple product
identity (bilateral series, infinite $q$-Pochhammer product, and Jacobi trisection). -/
theorem qpt1 {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    quintProd z q = (∑' n : ℤ, q ^ ((3 * n - 1) * n / 2) * z ^ (3 * n) * (1 - z * q ^ n)) ∧
      quintProd z q =
        bracketInf z q *
          (TauCeti.qPochhammerInf (q * z ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (q / z ^ 2) (q ^ 2)) ∧
      quintProd z q =
        bracketInf (-q * z ^ 3) (q ^ 3) - z * bracketInf (-q ^ 2 * z ^ 3) (q ^ 3) :=
  ⟨quintProd_eq_tsum hq hz, quintProd_eq_bracketInf_mul z q,
    quintProd_eq_bracketInf_trisection hq hz⟩

end Theorem1AndTheorem2

section RepairedAnqnAndFourfoldJacobi

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
/-- Ten-factor infinite $q$-Pochhammer product identity (`\eqref{anqn}`, lines 160–161):
for $q \ne 0$,
$Q(q^{bm}, q^p) Q(q^{bn}, q^p) = (q^{bm}, q^{p - bm}, q^{bn}, q^{p - bn}, q^p, q^p; q^p)_\infty
(q^{p - 2bm}, q^{2bm + p}, q^{p - 2bn}, q^{2bn + p}; q^{2p})_\infty$. -/
theorem quintProd_mul_eq_ten_qPochhammerInf {q : 𝕜} (hq0 : q ≠ 0) (p b m n : ℤ) :
    quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) =
      (TauCeti.qPochhammerInf (q ^ (b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (p - b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (p - b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ p) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ p) (q ^ p)) *
        (TauCeti.qPochhammerInf (q ^ (p - 2 * b * m)) (q ^ (2 * p)) *
          TauCeti.qPochhammerInf (q ^ (2 * b * m + p)) (q ^ (2 * p)) *
          TauCeti.qPochhammerInf (q ^ (p - 2 * b * n)) (q ^ (2 * p)) *
          TauCeti.qPochhammerInf (q ^ (2 * b * n + p)) (q ^ (2 * p))) := by
  rw [quintProd_eq_bracketInf_mul, quintProd_eq_bracketInf_mul, bracketInf_def, bracketInf_def]
  have hp2 : (q ^ p) ^ 2 = q ^ (2 * p) := by
    rw [← zpow_natCast (q ^ p) 2, ← zpow_mul, Nat.cast_ofNat]
    ring_nf
  have h1 : q ^ p / q ^ (b * m) = q ^ (p - b * m) := (zpow_sub₀ hq0 p (b * m)).symm
  have h2 : q ^ p / q ^ (b * n) = q ^ (p - b * n) := (zpow_sub₀ hq0 p (b * n)).symm
  have h3 : q ^ p * (q ^ (b * m)) ^ 2 = q ^ (2 * b * m + p) := by
    rw [← zpow_natCast (q ^ (b * m)) 2, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat]
    ring_nf
  have h4 : q ^ p / (q ^ (b * m)) ^ 2 = q ^ (p - 2 * b * m) := by
    rw [← zpow_natCast (q ^ (b * m)) 2, ← zpow_mul, ← zpow_sub₀ hq0, Nat.cast_ofNat]
    ring_nf
  have h5 : q ^ p * (q ^ (b * n)) ^ 2 = q ^ (2 * b * n + p) := by
    rw [← zpow_natCast (q ^ (b * n)) 2, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat]
    ring_nf
  have h6 : q ^ p / (q ^ (b * n)) ^ 2 = q ^ (p - 2 * b * n) := by
    rw [← zpow_natCast (q ^ (b * n)) 2, ← zpow_mul, ← zpow_sub₀ hq0, Nat.cast_ofNat]
    ring_nf
  rw [hp2, h1, h2, h3, h4, h5, h6]
  ring

/-- Repaired single-base quotient form of `\eqref{anqn}` (correcting the printed denominator and
exponent in `quintupleprodvanish642026matrixproof.tex:131` and `:159`):
$Q(q^{bm}, q^p) Q(q^{bn}, q^p) =
\frac{(q^{2bm}, q^{p - 2bm}, q^{2bn}, q^{p - 2bn}, q^p, q^p; q^p)_\infty}
{(-q^{bm}, -q^{p - bm}, -q^{bn}, -q^{p - bn}; q^p)_\infty}$. -/
theorem quintProd_mul_eq_div_repaired {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {p : ℤ} (hp : 0 < p) (b m n : ℤ)
    (hd1 : TauCeti.qPochhammerInf (-q ^ (b * m)) (q ^ p) ≠ 0)
    (hd2 : TauCeti.qPochhammerInf (-q ^ (p - b * m)) (q ^ p) ≠ 0)
    (hd3 : TauCeti.qPochhammerInf (-q ^ (b * n)) (q ^ p) ≠ 0)
    (hd4 : TauCeti.qPochhammerInf (-q ^ (p - b * n)) (q ^ p) ≠ 0) :
    quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) =
      (TauCeti.qPochhammerInf (q ^ (2 * b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (p - 2 * b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (2 * b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (p - 2 * b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ p) (q ^ p) ^ 2) /
        (TauCeti.qPochhammerInf (-q ^ (b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (-q ^ (p - b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (-q ^ (b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (-q ^ (p - b * n)) (q ^ p)) := by
  have hqp : ‖q ^ p‖ < 1 := norm_zpow_pos_lt_one hq hp
  have hzm : q ^ (b * m) ≠ 0 := zpow_ne_zero _ hq0
  have hzn : q ^ (b * n) ≠ 0 := zpow_ne_zero _ hq0
  have hdm2 : -q ^ p / q ^ (b * m) = -q ^ (p - b * m) := by
    rw [neg_div, ← zpow_sub₀ hq0]
  have hdn2 : -q ^ p / q ^ (b * n) = -q ^ (p - b * n) := by
    rw [neg_div, ← zpow_sub₀ hq0]
  have eq1 := quintProd_eq_div hqp hzm hd1 (by rwa [hdm2])
  have eq2 := quintProd_eq_div hqp hzn hd3 (by rwa [hdn2])
  rw [eq1, eq2, hdm2, hdn2, bracketInf_def, bracketInf_def]
  have hsm : (q ^ (b * m)) ^ 2 = q ^ (2 * b * m) := by
    rw [← zpow_natCast _ 2, ← zpow_mul, Nat.cast_ofNat]
    ring_nf
  have hsn : (q ^ (b * n)) ^ 2 = q ^ (2 * b * n) := by
    rw [← zpow_natCast _ 2, ← zpow_mul, Nat.cast_ofNat]
    ring_nf
  have hqm : q ^ p / q ^ (2 * b * m) = q ^ (p - 2 * b * m) := (zpow_sub₀ hq0 _ _).symm
  have hqn : q ^ p / q ^ (2 * b * n) = q ^ (p - 2 * b * n) := (zpow_sub₀ hq0 _ _).symm
  rw [hsm, hsn, hqm, hqn]
  field_simp [hd1, hd2, hd3, hd4]

/-- Unconditional real version of `quintProd_mul_eq_div_repaired` on $q \in (0, 1)$, where all four
denominator factors $(-q^a; q^p)_\infty$ are automatically strictly positive. -/
theorem quintProd_mul_eq_div_repaired_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {p : ℤ} (hp : 0 < p) (b m n : ℤ) :
    quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) =
      (TauCeti.qPochhammerInf (q ^ (2 * b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (p - 2 * b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (2 * b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (p - 2 * b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ p) (q ^ p) ^ 2) /
        (TauCeti.qPochhammerInf (-q ^ (b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (-q ^ (p - b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (-q ^ (b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (-q ^ (p - b * n)) (q ^ p)) := by
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hqp_norm : ‖q ^ p‖ < 1 := norm_zpow_pos_lt_one hq_norm hp
  have hden : ∀ a : ℤ, TauCeti.qPochhammerInf (-q ^ a) (q ^ p) ≠ 0 := fun a ↦
    TauCeti.qPochhammerInf_ne_zero hqp_norm fun k hk ↦ by
      have hpos1 : 0 < q ^ a := zpow_pos hq0 a
      have hpos2 : 0 < (q ^ p) ^ k := pow_pos (zpow_pos hq0 p) k
      linarith [mul_pos hpos1 hpos2]
  exact quintProd_mul_eq_div_repaired hq0.ne' hq_norm hp b m n
    (hden _) (hden _) (hden _) (hden _)

omit [CompleteSpace 𝕜] in
/-- Fourfold Jacobi bracket factorization (`quintupleprodvanish642026matrixproof.tex:239–240`):
$Q(q^{bm}, q^p) Q(q^{bn}, q^p) (q^{2p}; q^{2p})_\infty^2 =
\langle q^{bm}; q^p\rangle_\infty \langle q^{bn}; q^p\rangle_\infty
\langle q^{p - 2bm}; q^{2p}\rangle_\infty \langle q^{p - 2bn}; q^{2p}\rangle_\infty$. -/
theorem quintProd_mul_qPochhammerInf_sq_eq_four_bracketInf {q : 𝕜} (hq0 : q ≠ 0) (p b m n : ℤ) :
    quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) *
        TauCeti.qPochhammerInf (q ^ (2 * p)) (q ^ (2 * p)) ^ 2 =
      bracketInf (q ^ (b * m)) (q ^ p) * bracketInf (q ^ (b * n)) (q ^ p) *
        bracketInf (q ^ (p - 2 * b * m)) (q ^ (2 * p)) *
        bracketInf (q ^ (p - 2 * b * n)) (q ^ (2 * p)) := by
  rw [quintProd_eq_bracketInf_mul, quintProd_eq_bracketInf_mul]
  have hp2 : (q ^ p) ^ 2 = q ^ (2 * p) := by
    rw [← zpow_natCast (q ^ p) 2, ← zpow_mul, Nat.cast_ofNat]
    ring_nf
  have hm1 : q ^ p * (q ^ (b * m)) ^ 2 = q ^ (2 * p) / q ^ (p - 2 * b * m) := by
    rw [← zpow_natCast (q ^ (b * m)) 2, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_sub₀ hq0,
      Nat.cast_ofNat]
    ring_nf
  have hm2 : q ^ p / (q ^ (b * m)) ^ 2 = q ^ (p - 2 * b * m) := by
    rw [← zpow_natCast (q ^ (b * m)) 2, ← zpow_mul, ← zpow_sub₀ hq0, Nat.cast_ofNat]
    ring_nf
  have hn1 : q ^ p * (q ^ (b * n)) ^ 2 = q ^ (2 * p) / q ^ (p - 2 * b * n) := by
    rw [← zpow_natCast (q ^ (b * n)) 2, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_sub₀ hq0,
      Nat.cast_ofNat]
    ring_nf
  have hn2 : q ^ p / (q ^ (b * n)) ^ 2 = q ^ (p - 2 * b * n) := by
    rw [← zpow_natCast (q ^ (b * n)) 2, ← zpow_mul, ← zpow_sub₀ hq0, Nat.cast_ofNat]
    ring_nf
  rw [hp2, hm1, hm2, hn1, hn2]
  simp only [bracketInf_def]
  ring

private def fin4EquivProd4 : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) where
  toFun x := ((x 0, x 1), (x 2, x 3))
  invFun y := ![y.1.1, y.1.2, y.2.1, y.2.2]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- Fourfold lattice Jacobi expansion (`quintupleprodvanish642026matrixproof.tex:239–242`):
for $0 < \lVert q \rVert < 1$ and $p > 0$, the fourfold series
$\sum_{\mathbf{x} \in \mathbb{Z}^4} (-1)^{F_1(\mathbf{x})} q^{G_1(\mathbf{x})}$ is absolutely
summable and equals $Q(q^{bm}, q^p) Q(q^{bn}, q^p) (q^{2p}; q^{2p})_\infty^2$. -/
theorem quintProd_mul_qPochhammerInf_sq_eq_tsum_G1 {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {p : ℤ} (hp : 0 < p) (b m n : ℤ) :
    (Summable fun x : Fin 4 → ℤ ↦ ‖(-1 : 𝕜) ^ F1 x * q ^ G1 p b m n x‖) ∧
      quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (2 * p)) (q ^ (2 * p)) ^ 2 =
        ∑' x : Fin 4 → ℤ, (-1 : 𝕜) ^ F1 x * q ^ G1 p b m n x := by
  have hqp : ‖q ^ p‖ < 1 := norm_zpow_pos_lt_one hq hp
  have hq2p : ‖q ^ (2 * p)‖ < 1 := norm_zpow_pos_lt_one hq (by omega)
  let tR : ℤ → 𝕜 := fun r ↦ (-1 : 𝕜) ^ r * (q ^ (2 * p)) ^ (r * (r - 1) / 2) *
    (q ^ (p - 2 * b * m)) ^ r
  let tS : ℤ → 𝕜 := fun s ↦ (-1 : 𝕜) ^ s * (q ^ (2 * p)) ^ (s * (s - 1) / 2) *
    (q ^ (p - 2 * b * n)) ^ s
  let tU : ℤ → 𝕜 := fun u ↦ (-1 : 𝕜) ^ u * (q ^ p) ^ (u * (u - 1) / 2) * (q ^ (b * m)) ^ u
  let tV : ℤ → 𝕜 := fun v ↦ (-1 : 𝕜) ^ v * (q ^ p) ^ (v * (v - 1) / 2) * (q ^ (b * n)) ^ v
  have hsR : Summable fun r ↦ ‖tR r‖ :=
    QCalculus.summable_norm_jacobi_triple_product hq2p (zpow_ne_zero _ hq0)
  have hsS : Summable fun s ↦ ‖tS s‖ :=
    QCalculus.summable_norm_jacobi_triple_product hq2p (zpow_ne_zero _ hq0)
  have hsU : Summable fun u ↦ ‖tU u‖ :=
    QCalculus.summable_norm_jacobi_triple_product hqp (zpow_ne_zero _ hq0)
  have hsV : Summable fun v ↦ ‖tV v‖ :=
    QCalculus.summable_norm_jacobi_triple_product hqp (zpow_ne_zero _ hq0)
  have hsRS : Summable fun y : ℤ × ℤ ↦ ‖tR y.1 * tS y.2‖ := by
    simpa only [norm_mul] using
      hsR.mul_of_nonneg hsS (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hsUV : Summable fun y : ℤ × ℤ ↦ ‖tU y.1 * tV y.2‖ := by
    simpa only [norm_mul] using
      hsU.mul_of_nonneg hsV (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hs4 : Summable fun y : (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖(tR y.1.1 * tS y.1.2) * (tU y.2.1 * tV y.2.2)‖ := by
    simpa only [norm_mul] using
      hsRS.mul_of_nonneg hsUV (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hterm : ∀ x : Fin 4 → ℤ,
      (tR (x 0) * tS (x 1)) * (tU (x 2) * tV (x 3)) =
        (-1 : 𝕜) ^ F1 x * q ^ G1 p b m n x := fun x ↦ by
    dsimp only [tR, tS, tU, tV]
    have hr2 : 2 * p * (x 0 * (x 0 - 1) / 2) = p * x 0 * (x 0 - 1) := by
      have h := Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self (x 0))
      linear_combination p * h
    have hs2 : 2 * p * (x 1 * (x 1 - 1) / 2) = p * x 1 * (x 1 - 1) := by
      have h := Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self (x 1))
      linear_combination p * h
    simp only [ ← zpow_mul q]
    rw [hr2, hs2, F1_def, G1_def]
    have hsign : (-1 : 𝕜) ^ (x 0 + x 1 + x 2 + x 3) =
        (-1 : 𝕜) ^ x 0 * (-1 : 𝕜) ^ x 1 * (-1 : 𝕜) ^ x 2 * (-1 : 𝕜) ^ x 3 := by
      simp only [zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), mul_assoc]
    have hpow : q ^ (b * m * x 2 + p * (x 2 * (x 2 - 1) / 2) + b * n * x 3 +
          p * (x 3 * (x 3 - 1) / 2) + x 0 * (p - 2 * b * m) + p * x 0 * (x 0 - 1) +
          x 1 * (p - 2 * b * n) + p * x 1 * (x 1 - 1)) =
        q ^ (p * x 0 * (x 0 - 1)) * q ^ ((p - 2 * b * m) * x 0) *
          q ^ (p * x 1 * (x 1 - 1)) * q ^ ((p - 2 * b * n) * x 1) *
          q ^ (p * (x 2 * (x 2 - 1) / 2)) * q ^ (b * m * x 2) *
          q ^ (p * (x 3 * (x 3 - 1) / 2)) * q ^ (b * n * x 3) := by
      simp only [← zpow_add₀ hq0]
      congr 1
      ring
    rw [hsign, hpow]
    ring
  have hsum_x : Summable fun x : Fin 4 → ℤ ↦ ‖(-1 : 𝕜) ^ F1 x * q ^ G1 p b m n x‖ := by
    refine (fin4EquivProd4.summable_iff.mpr hs4).congr fun x ↦ ?_
    dsimp only [Function.comp_apply, fin4EquivProd4, Equiv.coe_fn_mk]
    rw [hterm]
  refine ⟨hsum_x, ?_⟩
  have hevalR : (∑' r, tR r) = bracketInf (q ^ (p - 2 * b * m)) (q ^ (2 * p)) := by
    rw [← jtpt_tri hq2p (zpow_ne_zero _ hq0)]
    refine tsum_congr fun r ↦ ?_
    dsimp only [tR]
    rw [neg_eq_neg_one_mul (q ^ _), mul_zpow]
    ring
  have hevalS : (∑' s, tS s) = bracketInf (q ^ (p - 2 * b * n)) (q ^ (2 * p)) := by
    rw [← jtpt_tri hq2p (zpow_ne_zero _ hq0)]
    refine tsum_congr fun s ↦ ?_
    dsimp only [tS]
    rw [neg_eq_neg_one_mul (q ^ _), mul_zpow]
    ring
  have hevalU : (∑' u, tU u) = bracketInf (q ^ (b * m)) (q ^ p) := by
    rw [← jtpt_tri hqp (zpow_ne_zero _ hq0)]
    refine tsum_congr fun u ↦ ?_
    dsimp only [tU]
    rw [neg_eq_neg_one_mul (q ^ _), mul_zpow]
    ring
  have hevalV : (∑' v, tV v) = bracketInf (q ^ (b * n)) (q ^ p) := by
    rw [← jtpt_tri hqp (zpow_ne_zero _ hq0)]
    refine tsum_congr fun v ↦ ?_
    dsimp only [tV]
    rw [neg_eq_neg_one_mul (q ^ _), mul_zpow]
    ring
  rw [quintProd_mul_qPochhammerInf_sq_eq_four_bracketInf hq0,
    show bracketInf (q ^ (b * m)) (q ^ p) * bracketInf (q ^ (b * n)) (q ^ p) *
        bracketInf (q ^ (p - 2 * b * m)) (q ^ (2 * p)) *
        bracketInf (q ^ (p - 2 * b * n)) (q ^ (2 * p)) =
      (bracketInf (q ^ (p - 2 * b * m)) (q ^ (2 * p)) *
        bracketInf (q ^ (p - 2 * b * n)) (q ^ (2 * p))) *
        (bracketInf (q ^ (b * m)) (q ^ p) * bracketInf (q ^ (b * n)) (q ^ p)) by ring,
    ← hevalR, ← hevalS, ← hevalU, ← hevalV,
    tsum_mul_tsum_of_summable_norm hsR hsS,
    tsum_mul_tsum_of_summable_norm hsU hsV,
    tsum_mul_tsum_of_summable_norm hsRS hsUV,
    ← fin4EquivProd4.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  dsimp only [fin4EquivProd4, Equiv.coe_fn_mk]
  exact hterm x

end RepairedAnqnAndFourfoldJacobi

section FormalLaurentAndAnalyticBridges

/-- Generic fiberwise regrouping lemma from an absolutely summable $\mathbb{Z}$-exponent family
into a $\mathbb{Z}$-indexed formal Laurent series evaluation. -/
lemma hasSum_int_fiberwise_zpow {𝕜 ι : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (c : ι → ℤ) (g : ι → ℤ) (hf : ∀ t : ℤ, {i : ι | g i = t}.Finite)
    {q : 𝕜} (hnorm : Summable fun i : ι ↦ ‖(c i : 𝕜) * q ^ g i‖) :
    let coeff (t : ℤ) : ℤ := ∑ i ∈ (hf t).toFinset, c i
    (Summable fun t : ℤ ↦ ‖(coeff t : 𝕜) * q ^ t‖) ∧
      HasSum (fun t : ℤ ↦ (coeff t : 𝕜) * q ^ t) (∑' i : ι, (c i : 𝕜) * q ^ g i) := by
  intro coeff
  let s : ι → 𝕜 := fun i ↦ (c i : 𝕜) * q ^ g i
  let e : (Σ t : ℤ, {i : ι // g i = t}) ≃ ι := Equiv.sigmaFiberEquiv g
  have : ∀ t : ℤ, Fintype {i : ι // g i = t} := fun t ↦ (hf t).fintype
  have hs_norm_sig : Summable fun p : Σ t : ℤ, {i : ι // g i = t} ↦ ‖s (e p)‖ :=
    e.summable_iff.mpr hnorm
  have hs_sig : HasSum (fun p : Σ t : ℤ, {i : ι // g i = t} ↦ s (e p)) (∑' i : ι, s i) :=
    e.hasSum_iff.mpr hnorm.of_norm.hasSum
  have hfib_eq : ∀ t : ℤ,
      (∑ x : {i : ι // g i = t}, s x.1) = (coeff t : 𝕜) * q ^ t := fun t ↦ by
    have hsub : (∑ x : {i : ι // g i = t}, s x.1) =
        ∑ i ∈ (hf t).toFinset, (c i : 𝕜) * q ^ t := by
      refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
      · intro x _
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred]
        exact x.2
      · intro x _ y _ hxy
        exact Subtype.ext hxy
      · intro i hi
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hi
        exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
      · intro x _
        dsimp only [s]
        rw [x.2]
    rw [hsub, ← Finset.sum_mul]
    push_cast [coeff]
    rfl
  have hhas_norm : HasSum (fun t : ℤ ↦ ∑ x : {i : ι // g i = t}, ‖s x.1‖)
      (∑' i : ι, ‖s i‖) :=
    (e.hasSum_iff.mpr hnorm.hasSum).sigma fun t ↦ hasSum_fintype _
  have hsum_coeff_norm : Summable fun t : ℤ ↦ ‖(coeff t : 𝕜) * q ^ t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hhas_norm.summable
    rw [← hfib_eq t]
    exact norm_sum_le _ _
  have hhas_val : HasSum (fun t : ℤ ↦ (coeff t : 𝕜) * q ^ t) (∑' i : ι, s i) := by
    refine hs_sig.sigma fun t ↦ ?_
    rw [← hfib_eq t]
    exact hasSum_fintype _
  exact ⟨hsum_coeff_norm, hhas_val⟩

/-- Analytic evaluation and norm summability of `quintLaurent a p` (`Q(q^a, q^p)`):
for $q \ne 0$, $\lVert q \rVert < 1$, and $p > 0$,
$\sum_{t \in \mathbb{Z}} ([q^t]\,\text{quintLaurent } a\ p) q^t = Q(q^a, q^p)$. -/
theorem hasSum_quintLaurent {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {p : ℤ} (hp : 0 < p) (a : ℤ) :
    (Summable fun t : ℤ ↦ ‖((quintLaurent a p).coeff t : 𝕜) * q ^ t‖) ∧
      HasSum (fun t : ℤ ↦ ((quintLaurent a p).coeff t : 𝕜) * q ^ t)
        (quintProd (q ^ a) (q ^ p)) := by
  have hqp : ‖q ^ p‖ < 1 := norm_zpow_pos_lt_one hq hp
  have hnz : -(q ^ a) ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero a hq0)
  let c : ℤ ⊕ ℤ → ℤ
    | Sum.inl _ => 1
    | Sum.inr _ => -1
  let g : ℤ ⊕ ℤ → ℤ
    | Sum.inl k => quintExp1 a p k
    | Sum.inr k => quintExp2 a p k
  have hf : ∀ t : ℤ, {i : ℤ ⊕ ℤ | g i = t}.Finite := fun t ↦ by
    have h1 := (quintExp1_fiber_finite hp a t).image (Sum.inl : ℤ → ℤ ⊕ ℤ)
    have h2 := (quintExp2_fiber_finite hp a t).image (Sum.inr : ℤ → ℤ ⊕ ℤ)
    refine (h1.union h2).subset ?_
    rintro (k | k) hk
    · exact Set.mem_union_left _ ⟨k, hk, rfl⟩
    · exact Set.mem_union_right _ ⟨k, hk, rfl⟩
  have hterm_l : ∀ k : ℤ,
      (-1 : 𝕜) ^ k * (q ^ p) ^ (k * (3 * k - 1) / 2) * (-(q ^ a)) ^ (3 * k) =
        (c (Sum.inl k) : 𝕜) * q ^ g (Sum.inl k) := fun k ↦ by
    dsimp only [c, g]
    rw [quintExp1_def, neg_zpow_three_mul, ← zpow_mul q p, ← zpow_mul q a,
      mul_comm k (3 * k - 1)]
    calc (-1 : 𝕜) ^ k * q ^ (p * ((3 * k - 1) * k / 2)) * ((-1 : 𝕜) ^ k * q ^ (a * (3 * k)))
        = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) *
            (q ^ (p * ((3 * k - 1) * k / 2)) * q ^ (3 * a * k)) := by
          rw [show a * (3 * k) = 3 * a * k by ring]
          ring
      _ = ((1 : ℤ) : 𝕜) * q ^ (p * ((3 * k - 1) * k / 2) + 3 * a * k) := by
          rw [neg_one_zpow_sq_one, ← zpow_add₀ hq0, Int.cast_one]
  have hterm_r : ∀ k : ℤ,
      (-1 : 𝕜) ^ k * (q ^ p) ^ (k * (3 * k + 1) / 2) * (-(q ^ a)) ^ (3 * k + 1) =
        (c (Sum.inr k) : 𝕜) * q ^ g (Sum.inr k) := fun k ↦ by
    dsimp only [c, g]
    have hexp : k * (3 * k + 1) / 2 = (3 * k - 1) * k / 2 + k := by
      have h1 := two_mul_pentagonal_int k
      have h2 := two_mul_pentagonal_int (-k)
      have h3 : (3 * (-k) - 1) * (-k) = (3 * k - 1) * k + 2 * k := by ring
      have h4 : k * (3 * k + 1) = (3 * k - 1) * k + 2 * k := by ring
      rw [h3] at h2
      rw [h4]
      omega
    rw [quintExp2_def, hexp, zpow_add₀ hnz, zpow_one, neg_zpow_three_mul,
      ← zpow_mul q p, ← zpow_mul q a]
    calc (-1 : 𝕜) ^ k * q ^ (p * ((3 * k - 1) * k / 2 + k)) *
            ((-1 : 𝕜) ^ k * q ^ (a * (3 * k)) * -(q ^ a))
        = -(((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) *
            (q ^ (p * ((3 * k - 1) * k / 2 + k)) * q ^ (a * (3 * k)) * q ^ a)) := by ring
      _ = ((-1 : ℤ) : 𝕜) *
            q ^ (p * ((3 * k - 1) * k / 2) + 3 * a * k + (a + p * k)) := by
          rw [neg_one_zpow_sq_one, one_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0, Int.cast_neg,
            Int.cast_one, show p * ((3 * k - 1) * k / 2 + k) + a * (3 * k) + a =
              p * ((3 * k - 1) * k / 2) + 3 * a * k + (a + p * k) by ring]
          ring
  have hsl : Summable fun k : ℤ ↦ ‖(c (Sum.inl k) : 𝕜) * q ^ g (Sum.inl k)‖ :=
    (QCalculus.summable_norm_quintuple_product_left hqp hnz).congr fun k ↦
      congrArg norm (hterm_l k)
  have hsr : Summable fun k : ℤ ↦ ‖(c (Sum.inr k) : 𝕜) * q ^ g (Sum.inr k)‖ :=
    (QCalculus.summable_norm_quintuple_product_right hqp hnz).congr fun k ↦
      congrArg norm (hterm_r k)
  have hnorm_sum : Summable fun i : ℤ ⊕ ℤ ↦ ‖(c i : 𝕜) * q ^ g i‖ :=
    Summable.sum _ hsl hsr
  obtain ⟨hsn, hhas⟩ := hasSum_int_fiberwise_zpow c g hf hnorm_sum
  have hcoeff_eq : ∀ t : ℤ,
      (∑ i ∈ (hf t).toFinset, c i) = (quintLaurent a p).coeff t := fun t ↦ by
    rw [coeff_quintLaurent]
    simp only [quintRawCoeff_def, hp, ↓reduceDIte]
    let S1 : Finset (ℤ ⊕ ℤ) :=
      (quintExp1_fiber_finite hp a t).toFinset.map ⟨Sum.inl, Sum.inl_injective⟩
    let S2 : Finset (ℤ ⊕ ℤ) :=
      (quintExp2_fiber_finite hp a t).toFinset.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rcases Finset.mem_map.mp hi1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_map.mp hi2 with ⟨k2, _, hk⟩
      simp at hk
    have hunion : (hf t).toFinset = S1 ∪ S2 := by
      ext i
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred, Finset.mem_union]
      rcases i with k | k
      · simp [g, S1, S2]
      · simp [g, S1, S2]
    rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, c, Finset.sum_const, nsmul_eq_mul]
    omega
  have htsum_eq :
      (∑' i : ℤ ⊕ ℤ, (c i : 𝕜) * q ^ g i) = quintProd (q ^ a) (q ^ p) := by
    rw [Summable.tsum_sum (f := fun i : ℤ ⊕ ℤ ↦ (c i : 𝕜) * q ^ g i) hsl.of_norm hsr.of_norm,
      quintProd_def, ← QCalculus.tsum_quintuple_product_add hqp hnz]
    congr 1
    · exact tsum_congr fun k ↦ (hterm_l k).symm
    · exact tsum_congr fun k ↦ (hterm_r k).symm
  simp_rw [hcoeff_eq] at hsn hhas
  rw [htsum_eq] at hhas
  exact ⟨hsn, hhas⟩

/-- Analytic evaluation and norm summability of `fourfoldLaurent p b m n`:
for $q \ne 0$, $\lVert q \rVert < 1$, and $p > 0$,
$\sum_{N \in \mathbb{Z}} ([q^N]\,\text{fourfoldLaurent}) q^N =
Q(q^{bm}, q^p) Q(q^{bn}, q^p) (q^{2p}; q^{2p})_\infty^2$. -/
theorem hasSum_fourfoldLaurent {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {p : ℤ} (hp : 0 < p) (b m n : ℤ) :
    (Summable fun N : ℤ ↦ ‖((fourfoldLaurent p b m n).coeff N : 𝕜) * q ^ N‖) ∧
      HasSum (fun N : ℤ ↦ ((fourfoldLaurent p b m n).coeff N : 𝕜) * q ^ N)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (2 * p)) (q ^ (2 * p)) ^ 2) := by
  obtain ⟨hG1_sum, hG1_eq⟩ := quintProd_mul_qPochhammerInf_sq_eq_tsum_G1 hq0 hq hp b m n
  let c : (Fin 4 → ℤ) → ℤ := fun x ↦ (Int.negOnePow (F1 x) : ℤ)
  have hcast : ∀ x : Fin 4 → ℤ,
      ((c x : 𝕜) * q ^ G1 p b m n x) = (-1 : 𝕜) ^ F1 x * q ^ G1 p b m n x := fun x ↦ by
    dsimp only [c]
    rw [Int.coe_negOnePow, neg_one_pow_natAbs]
  have hnorm : Summable fun x : Fin 4 → ℤ ↦ ‖(c x : 𝕜) * q ^ G1 p b m n x‖ :=
    hG1_sum.congr fun x ↦ congrArg norm (hcast x).symm
  obtain ⟨hsn, hhas⟩ := hasSum_int_fiberwise_zpow c (G1 p b m n) (G1_fiber_finite hp b m n) hnorm
  have hcoeff : ∀ N : ℤ,
      (∑ x ∈ (G1_fiber_finite hp b m n N).toFinset, c x) =
        (fourfoldLaurent p b m n).coeff N := fun N ↦ by
    rw [coeff_fourfoldLaurent]
    simp [fourfoldRawCoeff_def, hp, c]
  simp_rw [hcoeff] at hsn hhas
  have hts : (∑' x : Fin 4 → ℤ, (c x : 𝕜) * q ^ G1 p b m n x) =
      quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) *
        TauCeti.qPochhammerInf (q ^ (2 * p)) (q ^ (2 * p)) ^ 2 := by
    rw [tsum_congr hcast, ← hG1_eq]
  rw [hts] at hhas
  exact ⟨hsn, hhas⟩

/-- Cauchy product evaluation for formal `LaurentSeries ℤ` over any complete normed field `𝕜`. -/
theorem hasSum_laurentSeries_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (F G : LaurentSeries ℤ) {q valF valG : 𝕜} (hq0 : q ≠ 0)
    (hFn : Summable fun t : ℤ ↦ ‖(F.coeff t : 𝕜) * q ^ t‖)
    (hFh : HasSum (fun t : ℤ ↦ (F.coeff t : 𝕜) * q ^ t) valF)
    (hGn : Summable fun t : ℤ ↦ ‖(G.coeff t : 𝕜) * q ^ t‖)
    (hGh : HasSum (fun t : ℤ ↦ (G.coeff t : 𝕜) * q ^ t) valG) :
    (Summable fun t : ℤ ↦ ‖((F * G).coeff t : 𝕜) * q ^ t‖) ∧
      HasSum (fun t : ℤ ↦ ((F * G).coeff t : 𝕜) * q ^ t) (valF * valG) := by
  let S : Set (ℤ × ℤ) := {p | F.coeff p.1 ≠ 0 ∧ G.coeff p.2 ≠ 0}
  let ι := {p : ℤ × ℤ // p ∈ S}
  let c : ι → ℤ := fun p ↦ F.coeff p.1.1 * G.coeff p.1.2
  let g : ι → ℤ := fun p ↦ p.1.1 + p.1.2
  have hf : ∀ t : ℤ, {p : ι | g p = t}.Finite := fun t ↦ by
    let A := Finset.antidiagonal F.isPWO_support G.isPWO_support t
    refine (A.finite_toSet.preimage Subtype.val_injective.injOn).subset fun p hp ↦ ?_
    rw [Set.mem_ofPred] at hp
    dsimp only [A]
    rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_antidiagonal]
    exact ⟨p.2.1, p.2.2, hp⟩
  have hprod_norm : Summable fun p : ℤ × ℤ ↦
      ‖((F.coeff p.1 : 𝕜) * q ^ p.1) * ((G.coeff p.2 : 𝕜) * q ^ p.2)‖ := by
    simpa only [norm_mul] using
      hFn.mul_of_nonneg hGn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hterm : ∀ p : ℤ × ℤ,
      (F.coeff p.1 * G.coeff p.2 : ℤ) * q ^ (p.1 + p.2) =
        ((F.coeff p.1 : 𝕜) * q ^ p.1) * ((G.coeff p.2 : 𝕜) * q ^ p.2) := fun p ↦ by
    push_cast
    rw [zpow_add₀ hq0]
    ring
  have hnorm_sub : Summable fun p : ι ↦ ‖(c p : 𝕜) * q ^ g p‖ := by
    refine (hprod_norm.comp_injective Subtype.val_injective).congr fun p ↦ ?_
    dsimp only [Function.comp_apply, c, g]
    exact congrArg norm (hterm p.1).symm
  obtain ⟨hsn, hhas⟩ := hasSum_int_fiberwise_zpow c g hf hnorm_sub
  have hcoeff : ∀ t : ℤ,
      (∑ p ∈ (hf t).toFinset, c p) = (F * G).coeff t := fun t ↦ by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hp
      rw [Finset.mem_antidiagonal]
      exact ⟨p.2.1, p.2.2, hp⟩
    · intro p1 _ p2 _ h12
      exact Subtype.ext h12
    · intro xy hxy
      rw [Finset.mem_antidiagonal] at hxy
      refine ⟨⟨xy, hxy.1, hxy.2.1⟩, ?_, rfl⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred]
      exact hxy.2.2
    · intro p _
      rfl
  have hts : (∑' p : ι, (c p : 𝕜) * q ^ g p) = valF * valG := by
    have h1 : (∑' p : ι, (c p : 𝕜) * q ^ g p) =
        ∑' p : ℤ × ℤ, ((F.coeff p.1 : 𝕜) * q ^ p.1) * ((G.coeff p.2 : 𝕜) * q ^ p.2) := by
      symm
      refine (Subtype.val_injective.tsum_eq ?_).symm.trans (tsum_congr fun p ↦ (hterm p.1).symm)
      intro xy hxy
      rw [Function.mem_support] at hxy
      refine ⟨⟨xy, ?_, ?_⟩, rfl⟩
      · intro h0
        exact hxy (by simp [h0])
      · intro h0
        exact hxy (by simp [h0])
    rw [h1, ← tsum_mul_tsum_of_summable_norm hFn hGn, hFh.tsum_eq, hGh.tsum_eq]
  simp_rw [hcoeff] at hsn hhas
  rw [hts] at hhas
  exact ⟨hsn, hhas⟩

/-- Analytic `HasSum` bridge for `quintProdCoeff p b m n` (`\eqref{mainthmeq1}`):
for $q \ne 0$, $\lVert q \rVert < 1$, and $p > 0$,
$\sum_{t \in \mathbb{Z}} \text{quintProdCoeff}(p, b, m, n, t)\, q^t =
Q(q^{bm}, q^p) Q(q^{bn}, q^p)$. -/
theorem hasSum_quintProdCoeff {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {p : ℤ} (hp : 0 < p) (b m n : ℤ) :
    (Summable fun t : ℤ ↦ ‖(quintProdCoeff p b m n t : 𝕜) * q ^ t‖) ∧
      HasSum (fun t : ℤ ↦ (quintProdCoeff p b m n t : 𝕜) * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p)) := by
  obtain ⟨h1n, h1h⟩ := hasSum_quintLaurent hq0 hq hp (b * m)
  obtain ⟨h2n, h2h⟩ := hasSum_quintLaurent hq0 hq hp (b * n)
  simpa only [quintProdCoeff_def, quintProdLaurent_def] using
    hasSum_laurentSeries_mul (quintLaurent (b * m) p) (quintLaurent (b * n) p) hq0 h1n h1h h2n h2h

/-- Agreement of `eulerFunction q` and `TauCeti.qPochhammerInf q q` for $\lVert q \rVert < 1$. -/
theorem eulerFunction_eq_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    eulerFunction q = TauCeti.qPochhammerInf q q := by
  rw [eulerFunction_eq_tsum_pentagonal q, ← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]
  refine tsum_congr fun k ↦ ?_
  rw [Int.coe_negOnePow, neg_one_pow_natAbs, ← zpow_natCast q (pentagonal k),
    natCast_pentagonal k]


end FormalLaurentAndAnalyticBridges

end Papers.arxiv_2606_06701
