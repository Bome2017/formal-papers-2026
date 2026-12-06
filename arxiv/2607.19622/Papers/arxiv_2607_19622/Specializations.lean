module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Negative-index
   $u$-deformed homogeneous functions and Ramanujan partial theta functions", arXiv:2607.19622v1,
   https://arxiv.org/abs/2607.19622. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19622.NegativeIndex

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Classical Specializations of $u$-Deformed Homogeneous Functions

Formalization of Section 7 of `arXiv:2607.19622v1` (Ronald Orozco López, *Negative-index
$u$-deformed homogeneous functions and Ramanujan partial theta functions*), specializing the
complex-order $u$-deformed homogeneous functions $\mathrm{R}_\alpha(x, y; u \mid q)$ and their
negative-index partial-theta decompositions, triangular inverses, and scaled asymptotic limits to
the Cauchy ($u = q$), Stieltjes--Wigert-type ($u = q^b$, $b \ge 2$, including the classical $b = 2$
Gaussian weight $q^{k^2}$), and half-integer Exton-type ($u = q^{b + 1/2}$, $b \ge 1$) regimes.

## Main declarations

* `cauchyDeformed`, `cauchyDeformedTerm`, `formalCauchyDeformed`, `cauchyDeformed_zero_y`,
  `cauchyDeformedTerm_eq`, `cauchyDeformed_eq_tsum`, `summable_norm_cauchyDeformedTerm`,
  `summable_cauchyDeformedTerm`, `differentiableOn_cauchyDeformed`: Cauchy specialization
  $\mathrm{P}_\alpha(x, y \mid q) = \mathrm{R}_\alpha(x, -y; q \mid q)$ and its convergence and
  holomorphy on $\{y \in \mathbb{C} \mid \lVert y / x \rVert < \lVert q^{-\alpha} \rVert\}$.
* `cauchyDeformed_natCast_eq_sum`, `cauchyDeformed_natCast_eq_qPochhammer`,
  `cauchyDeformed_natCast_eq_prod`, `cauchyDeformed_eq_qPochhammerInf_div`: finite $q$-Cauchy
  polynomial factorizations and non-polynomial infinite product $(y / x; q)_\infty /
  (q^\alpha y / x; q)_\infty$.
* `cauchyDeformed_neg_succ_eq_sum_partialTheta`, `cauchyDeformed_neg_succ_eq_sum_rat`,
  `cauchy_inverse_transform`, `cauchy_inverse_zero`, `cauchy_inverse_one`, `cauchyAsymptoticTerm`,
  `summable_norm_cauchyAsymptoticTerm`, `summable_cauchyAsymptoticTerm`,
  `tendstoLocallyUniformlyOn_cauchyDeformed_neg_scaled`, `tendsto_cauchyDeformed_neg_scaled`:
  negative-index rational decomposition, inverse rational transform, and locally uniform scaled
  asymptotic limit on $\lVert y / x \rVert < q$.
* `stieltjesWigert`, `stieltjesWigertClassical`, `stieltjesWigert_zero_y`,
  `stieltjesWigertClassical_zero_y`, `stieltjesWigert_eq_tsum`,
  `stieltjesWigertClassical_eq_tsum`, `stieltjesWigert_natCast_eq_sum`,
  `stieltjesWigert_neg_eq_tsum`, `stieltjesWigert_neg_natCast_eq_tsum`,
  `differentiable_stieltjesWigert`: Stieltjes--Wigert-type specialization
  $\mathrm{s}_{\alpha, b}(x, y; q) = \mathrm{R}_\alpha(x, -q y; q^b \mid q)$, classical $b = 2$
  case $\mathrm{s}_\alpha(x, y; q)$, negative-order generating series, and entireness in $y$.
* `stieltjesWigert_neg_succ_eq_sum_partialTheta`,
  `stieltjesWigertClassical_neg_succ_eq_sum_partialTheta`, `stieltjesWigert_inverse_transform`,
  `stieltjesWigert_inverse_zero`, `stieltjesWigert_inverse_one`,
  `stieltjesWigertClassical_inverse_zero`, `stieltjesWigertClassical_inverse_one`,
  `stieltjesWigertAsymptoticTerm`, `summable_norm_stieltjesWigertAsymptoticTerm`,
  `summable_stieltjesWigertAsymptoticTerm`, `tendstoLocallyUniformly_stieltjesWigert_neg_scaled`,
  `tendstoLocallyUniformly_stieltjesWigert_neg_scaled_ratio`,
  `tendsto_stieltjesWigert_neg_scaled`: negative-index partial-theta decomposition, inverse
  transform, and locally uniform scaled asymptotic limit for $b \ge 2$.
* `extonDeformed`, `extonDeformed_zero_y`, `extonDeformed_eq_tsum`, `extonDeformed_natCast_eq_sum`,
  `differentiable_extonDeformed`, `extonDeformed_neg_succ_eq_sum_partialTheta`,
  `extonDeformed_inverse_transform`, `extonAsymptoticTerm`, `summable_norm_extonAsymptoticTerm`,
  `summable_extonAsymptoticTerm`, `tendstoLocallyUniformly_extonDeformed_neg_scaled`,
  `tendsto_extonDeformed_neg_scaled`: half-integer Exton-type specialization
  $\mathrm{E}_{\alpha, b}(x, y; q) = \mathrm{R}_\alpha(x, y; q^{b + 1/2} \mid q)$ for $b \ge 1$.
* `cauchyDeformed_neg_two_benchmark`, `specializations_joint_benchmark`: concrete evaluation
  $\mathrm{P}_{-2}(2, 1 / 8 \mid 1 / 2) = 8 / 21$ and joint intended-domain verification across
  the Cauchy, Stieltjes--Wigert ($b = 2$), and Exton ($b = 1$) regimes.

## Source correspondence

* Section 7.1 (`main.tex` lines 1017–1020): polynomial truncations `cauchyDeformed_natCast_eq_sum`,
  `stieltjesWigert_natCast_eq_sum`, `extonDeformed_natCast_eq_sum`.
* Section 7.2 (`main.tex` lines 1021–1150): `cauchyDeformed`, `cauchyDeformed_eq_tsum`,
  `cauchyDeformed_natCast_eq_qPochhammer`,
  `cauchyDeformed_natCast_eq_prod` (lines 1044–1059), `cauchyDeformed_eq_qPochhammerInf_div`
  (Eq. (27), line 1063), Corollary 3 (`cauchyDeformed_neg_succ_eq_sum_partialTheta`,
  `cauchyDeformed_neg_succ_eq_sum_rat`, lines 1078–1094), Corollary 4 (`cauchy_inverse_transform`,
  `cauchy_inverse_zero`, `cauchy_inverse_one`, lines 1096–1117), and Corollary 5
  (`cauchyAsymptoticTerm`, `tendstoLocallyUniformlyOn_cauchyDeformed_neg_scaled`,
  `tendsto_cauchyDeformed_neg_scaled`, lines 1118–1147).
* Section 7.3 (`main.tex` lines 1152–1295): `stieltjesWigert`, `stieltjesWigertClassical`,
  `stieltjesWigert_eq_tsum`, `stieltjesWigertClassical_eq_tsum`, `stieltjesWigert_natCast_eq_sum`,
  `stieltjesWigert_neg_eq_tsum`, `stieltjesWigert_neg_natCast_eq_tsum` (lines 1158–1184),
  Corollary 6 (`stieltjesWigert_neg_succ_eq_sum_partialTheta`,
  `stieltjesWigertClassical_neg_succ_eq_sum_partialTheta`, lines 1186–1217), Corollary 7
  (`stieltjesWigert_inverse_transform`, `stieltjesWigert_inverse_zero`,
  `stieltjesWigert_inverse_one`, `stieltjesWigertClassical_inverse_zero`,
  `stieltjesWigertClassical_inverse_one`, lines 1219–1262), and Corollary 8
  (`stieltjesWigertAsymptoticTerm`, `tendstoLocallyUniformly_stieltjesWigert_neg_scaled`,
  `tendstoLocallyUniformly_stieltjesWigert_neg_scaled_ratio`,
  `tendsto_stieltjesWigert_neg_scaled`, lines 1264–1292).
* Section 7.4 (`main.tex` lines 1297–1323) and Section 7.5 (`main.tex` lines 1325–1328):
  `extonDeformed`, `extonDeformed_eq_tsum`, `extonDeformed_natCast_eq_sum`,
  `differentiable_extonDeformed`, `extonDeformed_neg_succ_eq_sum_partialTheta`,
  `extonDeformed_inverse_transform`, `tendstoLocallyUniformly_extonDeformed_neg_scaled`,
  `tendsto_extonDeformed_neg_scaled`.

## Formalization Notes

None.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2607_19622

/-! ### Private algebraic, power, and $q$-Pochhammer helpers -/

private lemma spec_choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma spec_self_le_choose_two_succ : ∀ i : ℕ, i ≤ (i + 1).choose 2
  | 0 => le_rfl
  | i + 1 => by rw [spec_choose_two_succ (i + 1)]; exact Nat.le_add_left _ _

private lemma spec_two_mul_choose_two_add : ∀ k : ℕ, 2 * k.choose 2 + k = k ^ 2
  | 0 => rfl
  | k + 1 => by
    rw [spec_choose_two_succ, mul_add, add_right_comm (2 * k.choose 2) (2 * k) (k + 1),
      ← add_assoc (2 * k.choose 2) k, spec_two_mul_choose_two_add k]; ring

private lemma spec_prod_range_pow_choose_two (q : ℂ) :
    ∀ n : ℕ, (∏ j ∈ Finset.range n, q ^ j) = q ^ (n.choose 2)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, spec_prod_range_pow_choose_two q n, spec_choose_two_succ, pow_add]

private lemma spec_norm_ofReal_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg hq0.le]; exact hq1

private lemma spec_cpow_ne_zero {z : ℂ} (hz : z ≠ 0) (β : ℂ) : z ^ β ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _

private lemma spec_cpow_neg_nat_sub_one (x : ℂ) (n : ℕ) :
    x ^ (-(n : ℂ) - 1) = (x ^ (n + 1))⁻¹ := by
  rw [show -(n : ℂ) - 1 = -((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_neg,
    Complex.cpow_natCast]

private lemma spec_cpow_nat_pow {q : ℝ} (hq0 : 0 < q) (w : ℂ) (m : ℕ) :
    ((q : ℂ) ^ w) ^ m = (q : ℂ) ^ (w * (m : ℂ)) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [Complex.cpow_def_of_ne_zero hqC, ← Complex.exp_nat_mul, Complex.cpow_def_of_ne_zero hqC]
  congr 1; ring

private lemma spec_norm_pow_lt_self {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℕ} (hb : 2 ≤ b) :
    ‖(q : ℂ) ^ b‖ < q := by
  rw [norm_pow, Complex.norm_of_nonneg hq0.le]; exact pow_lt_self_of_lt_one₀ hq0 hq1 hb

private lemma spec_pow_div_self {q : ℝ} (hq0 : 0 < q) {b : ℕ} (hb : 1 ≤ b) :
    ((q : ℂ) ^ b) / (q : ℂ) = (q : ℂ) ^ (b - 1) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  conv_lhs => rw [show b = (b - 1) + 1 by omega]
  rw [pow_succ, mul_div_cancel_right₀ _ hqC]

private lemma spec_norm_half_int_cpow_lt_self {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℕ}
    (hb : 1 ≤ b) : ‖(q : ℂ) ^ ((b : ℂ) + 1 / 2)‖ < q := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
  have hre : ((b : ℂ) + 1 / 2).re = (b : ℝ) + 1 / 2 := by
    rw [show (b : ℂ) + 1 / 2 = (((b : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [hre]
  have hb' : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  exact Real.rpow_lt_self_of_lt_one hq0 hq1 (by linarith)

private lemma spec_half_int_cpow_div_self {q : ℝ} (hq0 : 0 < q) (b : ℕ) :
    ((q : ℂ) ^ ((b : ℂ) + 1 / 2)) / (q : ℂ) = (q : ℂ) ^ ((b : ℂ) - 1 / 2) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [show (b : ℂ) + 1 / 2 = ((b : ℂ) - 1 / 2) + 1 by ring, Complex.cpow_add _ 1 hqC,
    Complex.cpow_one, mul_div_cancel_right₀ _ hqC]

private lemma spec_qPochhammer_real_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    0 < TauCeti.qPochhammer q q m :=
  TauCeti.qPochhammer_pos hq1 hq0 hq1.le m

private lemma spec_qPochhammer_real_antitone {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Antitone (TauCeti.qPochhammer q q) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  rw [TauCeti.qPochhammer_succ]
  exact mul_le_of_le_one_right (spec_qPochhammer_real_pos hq0 hq1 m).le
    (sub_le_self 1 (mul_nonneg hq0 (pow_nonneg hq0 m)))

private lemma spec_qPochhammerInf_real_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < TauCeti.qPochhammerInf q q := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm hnorm
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf q q :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hnorm q)
      (Filter.Eventually.of_forall fun m ↦ (spec_qPochhammer_real_pos hq0.le hq1 m).le)
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma spec_qPochhammerInf_real_le_qPochhammer {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) : TauCeti.qPochhammerInf q q ≤ TauCeti.qPochhammer q q m := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  exact (spec_qPochhammer_real_antitone hq0.le hq1).le_of_tendsto
    (TauCeti.tendsto_qPochhammer hnorm q) m

private lemma spec_ofReal_qPochhammerInf {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((TauCeti.qPochhammerInf q q : ℝ) : ℂ) = TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) := by
  have hnormR : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hnormC : ‖(q : ℂ)‖ < 1 := spec_norm_ofReal_lt_one hq0 hq1
  have h1 : Filter.Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer q q m : ℝ) : ℂ)) Filter.atTop
      (nhds ((TauCeti.qPochhammerInf q q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hnormR q)
  have h2 : Filter.Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer q q m : ℝ) : ℂ)) Filter.atTop
      (nhds (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))) :=
    (TauCeti.tendsto_qPochhammer hnormC (q : ℂ)).congr fun m ↦
      (TauCeti.map_qPochhammer Complex.ofRealHom q q m).symm
  exact tendsto_nhds_unique h1 h2

private lemma spec_norm_ofReal_qPochhammer (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) m‖ = TauCeti.qPochhammer q q m := by
  have hcast : TauCeti.qPochhammer (q : ℂ) (q : ℂ) m = ((TauCeti.qPochhammer q q m : ℝ) : ℂ) := by
    simpa using (TauCeti.map_qPochhammer Complex.ofRealHom q q m).symm
  rw [hcast, Complex.norm_of_nonneg (spec_qPochhammer_real_pos hq0 hq1 m).le]

private lemma spec_summable_real_pow_choose_two_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun i : ℕ ↦ q ^ ((i + 1).choose 2) :=
  (summable_geometric_of_lt_one hq0 hq1).of_nonneg_of_le (fun _ ↦ pow_nonneg hq0 _)
    fun i ↦ pow_le_pow_of_le_one hq0 hq1.le (spec_self_le_choose_two_succ i)

/-! ### Section 7.2: Cauchy specialization ($u = q$) -/

section CauchySpecialization

/-- Cauchy-type specialization $\mathrm{P}_\alpha(x, y \mid q) = \mathrm{R}_\alpha(x, -y; q \mid q)$
at deformation parameter $u = q$. -/
noncomputable def cauchyDeformed (α x y : ℂ) (q : ℝ) : ℂ :=
  deformedHomogeneous α x (-y) (q : ℂ) q

/-- Defining formula for `cauchyDeformed`. -/
theorem cauchyDeformed_def (α x y : ℂ) (q : ℝ) :
    cauchyDeformed α x y q = deformedHomogeneous α x (-y) (q : ℂ) q := by rfl

/-- The $k$-th series summand $\begin{bmatrix} \alpha \\ k \end{bmatrix}_q (-1)^k q^{\binom{k}{2}}
x^{\alpha - k} y^k$ of $\mathrm{P}_\alpha(x, y \mid q)$. -/
noncomputable def cauchyDeformedTerm (α x y : ℂ) (q : ℝ) (k : ℕ) : ℂ :=
  genQBinom (q : ℂ) α k * (-1 : ℂ) ^ k * (q : ℂ) ^ (k.choose 2) * x ^ (α - (k : ℂ)) * y ^ k

/-- Defining formula for `cauchyDeformedTerm`. -/
theorem cauchyDeformedTerm_def (α x y : ℂ) (q : ℝ) (k : ℕ) :
    cauchyDeformedTerm α x y q k =
      genQBinom (q : ℂ) α k * (-1 : ℂ) ^ k * (q : ℂ) ^ (k.choose 2) *
        x ^ (α - (k : ℂ)) * y ^ k := by rfl

/-- Formal power series in `ℂ⟦X⟧` representing $\mathrm{P}_\alpha(x, X \mid q) =
\mathrm{R}_\alpha(x, -X; q \mid q)$. -/
noncomputable def formalCauchyDeformed (α x : ℂ) (q : ℝ) : ℂ⟦X⟧ :=
  PowerSeries.rescale (-1) (formalDeformedHomogeneous α x (q : ℂ) q)

/-- Defining formula for `formalCauchyDeformed`. -/
theorem formalCauchyDeformed_def (α x : ℂ) (q : ℝ) :
    formalCauchyDeformed α x q =
      PowerSeries.rescale (-1) (formalDeformedHomogeneous α x (q : ℂ) q) := by rfl

/-- Coefficient evaluation $[X^k] \mathrm{P}_\alpha(x, X \mid q) =
\begin{bmatrix} \alpha \\ k \end{bmatrix}_q (-1)^k q^{\binom{k}{2}} x^{\alpha - k}$. -/
@[simp, grind =] theorem coeff_formalCauchyDeformed (α x : ℂ) (q : ℝ) (k : ℕ) :
    PowerSeries.coeff k (formalCauchyDeformed α x q) =
      genQBinom (q : ℂ) α k * (-1 : ℂ) ^ k * (q : ℂ) ^ (k.choose 2) * x ^ (α - (k : ℂ)) := by
  rw [formalCauchyDeformed_def, PowerSeries.coeff_rescale, coeff_formalDeformedHomogeneous]; ring

/-- Initial value $\mathrm{P}_\alpha(x, 0 \mid q) = x^\alpha$ at $y = 0$. -/
@[simp, grind =] theorem cauchyDeformed_zero_y (α x : ℂ) (q : ℝ) :
    cauchyDeformed α x 0 q = x ^ α := by
  rw [cauchyDeformed_def, neg_zero, deformedHomogeneous_zero_y]

/-- Termwise agreement of `cauchyDeformedTerm α x y q k` with
`deformedHomogeneousTerm α x (-y) (q : ℂ) q k`. -/
theorem cauchyDeformedTerm_eq (α x y : ℂ) (q : ℝ) (k : ℕ) :
    cauchyDeformedTerm α x y q k = deformedHomogeneousTerm α x (-y) (q : ℂ) q k := by
  rw [cauchyDeformedTerm_def, deformedHomogeneousTerm_def, neg_eq_neg_one_mul y, mul_pow]; ring

/-- Series expansion $\mathrm{P}_\alpha(x, y \mid q) = \sum_{k = 0}^\infty
\begin{bmatrix} \alpha \\ k \end{bmatrix}_q (-1)^k q^{\binom{k}{2}} x^{\alpha - k} y^k$. -/
theorem cauchyDeformed_eq_tsum (α x y : ℂ) (q : ℝ) :
    cauchyDeformed α x y q = ∑' k : ℕ, cauchyDeformedTerm α x y q k := by
  rw [cauchyDeformed_def, deformedHomogeneous_def]
  exact tsum_congr fun k ↦ (cauchyDeformedTerm_eq α x y q k).symm

/-- Explicit `genQBinom` series form of `cauchyDeformed_eq_tsum`. -/
theorem cauchyDeformed_eq_tsum_genQBinom (α x y : ℂ) (q : ℝ) :
    cauchyDeformed α x y q =
      ∑' k : ℕ, genQBinom (q : ℂ) α k * (-1 : ℂ) ^ k * (q : ℂ) ^ (k.choose 2) *
        x ^ (α - (k : ℂ)) * y ^ k :=
  cauchyDeformed_eq_tsum α x y q

/-- Absolute summability of `cauchyDeformedTerm α x y q` on $\lVert y / x \rVert <
\lVert q^{-\alpha} \rVert$ for $0 < q < 1$ and $x \ne 0$. -/
theorem summable_norm_cauchyDeformedTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ)
    {x y : ℂ} (hx : x ≠ 0) (hy : ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖) :
    Summable fun k : ℕ ↦ ‖cauchyDeformedTerm α x y q k‖ := by
  have hy' : ‖(-y) / x‖ < ‖(q : ℂ) ^ (-α)‖ := by rwa [neg_div, norm_neg]
  refine (summable_norm_deformedHomogeneousTerm_of_eq hq0 hq1 α hx
    (Complex.norm_of_nonneg hq0.le) hy').congr fun k ↦ ?_
  rw [cauchyDeformedTerm_eq]

/-- Summability of `cauchyDeformedTerm α x y q` on $\lVert y / x \rVert < \lVert q^{-\alpha}
\rVert$ for $0 < q < 1$ and $x \ne 0$. -/
theorem summable_cauchyDeformedTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ)
    {x y : ℂ} (hx : x ≠ 0) (hy : ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖) :
    Summable (cauchyDeformedTerm α x y q) :=
  (summable_norm_cauchyDeformedTerm hq0 hq1 α hx hy).of_norm

/-- Holomorphy of $y \mapsto \mathrm{P}_\alpha(x, y \mid q)$ on $\{y \in \mathbb{C} \mid
\lVert y / x \rVert < \lVert q^{-\alpha} \rVert\}$ for $0 < q < 1$ and $x \ne 0$. -/
theorem differentiableOn_cauchyDeformed {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ)
    {x : ℂ} (hx : x ≠ 0) :
    DifferentiableOn ℂ (fun y ↦ cauchyDeformed α x y q)
      {y : ℂ | ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖} := by
  have hmaps : Set.MapsTo (fun y : ℂ ↦ -y) {y : ℂ | ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖}
      {w : ℂ | ‖w / x‖ < ‖(q : ℂ) ^ (-α)‖} := fun y hy ↦ by
    rw [Set.mem_ofPred_eq] at hy ⊢; rwa [neg_div, norm_neg]
  rw [funext fun y ↦ cauchyDeformed_def α x y q]
  exact (differentiableOn_deformedHomogeneous_of_eq hq0 hq1 α hx
    (Complex.norm_of_nonneg hq0.le)).comp differentiable_neg.differentiableOn hmaps

/-- Finite polynomial truncation of $\mathrm{P}_n(x, y \mid q)$ at $\alpha = n \in \mathbb{N}$ for
$0 < q < 1$. -/
theorem cauchyDeformed_natCast_eq_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (x y : ℂ) :
    cauchyDeformed (n : ℂ) x y q =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom (q : ℂ) n k * (-1 : ℂ) ^ k *
        (q : ℂ) ^ (k.choose 2) * x ^ (n - k) * y ^ k := by
  rw [cauchyDeformed_def, deformedHomogeneous_natCast_eq_sum hq0 hq1 n x (-y) (q : ℂ)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [neg_eq_neg_one_mul y, mul_pow]; ring

/-- Finite $q$-Pochhammer factorization $\mathrm{P}_n(x, y \mid q) = x^n (y / x; q)_n$ for
$0 < q < 1$, $n \in \mathbb{N}$, and $x \ne 0$. -/
theorem cauchyDeformed_natCast_eq_qPochhammer {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    cauchyDeformed (n : ℂ) x y q = x ^ n * TauCeti.qPochhammer (y / x) (q : ℂ) n := by
  rw [cauchyDeformed_natCast_eq_sum hq0 hq1 n x y, qPochhammer_eq_sum_qBinom (y / x) (q : ℂ) n,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hxpow : x ^ n * (-(y / x)) ^ k = (-1 : ℂ) ^ k * x ^ (n - k) * y ^ k := by
    have hsplit : x ^ n = x ^ (n - k) * x ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [neg_eq_neg_one_mul (y / x), mul_pow, div_pow, hsplit]; field_simp [pow_ne_zero k hx]
  calc QAnalogue.qBinom (q : ℂ) n k * (-1 : ℂ) ^ k * (q : ℂ) ^ (k.choose 2) * x ^ (n - k) * y ^ k
      = QAnalogue.qBinom (q : ℂ) n k * (q : ℂ) ^ (k.choose 2) *
          ((-1 : ℂ) ^ k * x ^ (n - k) * y ^ k) := by ring
    _ = QAnalogue.qBinom (q : ℂ) n k * (q : ℂ) ^ (k.choose 2) * (x ^ n * (-(y / x)) ^ k) := by
        rw [← hxpow]
    _ = x ^ n * (QAnalogue.qBinom (q : ℂ) n k * (-(y / x)) ^ k * (q : ℂ) ^ (k.choose 2)) := by
        ring

/-- Finite $q$-Cauchy product identity $\mathrm{P}_n(x, y \mid q) = \prod_{j = 0}^{n - 1}
(x - q^j y)$ for $0 < q < 1$ and $n \in \mathbb{N}$. -/
theorem cauchyDeformed_natCast_eq_prod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (x y : ℂ) :
    cauchyDeformed (n : ℂ) x y q = ∏ j ∈ Finset.range n, (x - (q : ℂ) ^ j * y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases n with _ | m
    · rw [cauchyDeformed_natCast_eq_sum hq0 hq1]; simp
    · rw [cauchyDeformed_natCast_eq_sum hq0 hq1 (m + 1) 0 y,
        Finset.sum_eq_single (m + 1) (fun k hk hne ↦ by
          rw [Finset.mem_range] at hk
          rw [zero_pow (by omega : m + 1 - k ≠ 0), mul_zero, zero_mul])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot),
        QAnalogue.qBinom_self, Nat.sub_self, pow_zero, one_mul, mul_one]
      have hprod : (∏ j ∈ Finset.range (m + 1), ((0 : ℂ) - (q : ℂ) ^ j * y)) =
          ∏ j ∈ Finset.range (m + 1), ((-1 : ℂ) * ((q : ℂ) ^ j * y)) :=
        Finset.prod_congr rfl fun _ _ ↦ by ring
      rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_const, Finset.card_range, spec_prod_range_pow_choose_two]; ring
  · rw [cauchyDeformed_natCast_eq_qPochhammer hq0 hq1 n hx y, TauCeti.qPochhammer_def,
      show x ^ n = ∏ _j ∈ Finset.range n, x by rw [Finset.prod_const, Finset.card_range],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hx]

/-- Infinite $q$-Pochhammer product representation $\mathrm{P}_\alpha(x, y \mid q) =
x^\alpha \frac{(y / x; q)_\infty}{(q^\alpha y / x; q)_\infty}$ on $\lVert y / x \rVert <
\lVert q^{-\alpha} \rVert$ for $0 < q < 1$ and $x \ne 0$. -/
theorem cauchyDeformed_eq_qPochhammerInf_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ)
    {x y : ℂ} (hx : x ≠ 0) (hy : ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖) :
    cauchyDeformed α x y q =
      x ^ α * (TauCeti.qPochhammerInf (y / x) (q : ℂ) /
        TauCeti.qPochhammerInf ((q : ℂ) ^ α * (y / x)) (q : ℂ)) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_norm : ‖(q : ℂ)‖ < 1 := spec_norm_ofReal_lt_one hq0 hq1
  have hqα_pos : 0 < ‖(q : ℂ) ^ α‖ := norm_pos_iff.mpr (spec_cpow_ne_zero hqC α)
  have hz : ‖(q : ℂ) ^ α * (y / x)‖ < 1 := by
    rw [Complex.cpow_neg, norm_inv] at hy; rw [norm_mul]
    exact (mul_lt_mul_of_pos_left hy hqα_pos).trans_eq (mul_inv_cancel₀ hqα_pos.ne')
  have hcancel : (q : ℂ) ^ (-α) * ((q : ℂ) ^ α * (y / x)) = y / x := by
    rw [← mul_assoc, ← Complex.cpow_add _ _ hqC, neg_add_cancel, Complex.cpow_zero, one_mul]
  rw [cauchyDeformed_def, deformedHomogeneous_eq_qPochhammer_tsum hq0 hx α (-y) (q : ℂ),
    div_self hqC]
  congr 1
  have htsum : (∑' k : ℕ, (1 : ℂ) ^ (k.choose 2) *
        (TauCeti.qPochhammer ((q : ℂ) ^ (-α)) (q : ℂ) k /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) * (-(q : ℂ) ^ α * (-y / x)) ^ k) =
      ∑' k : ℕ, TauCeti.qPochhammer ((q : ℂ) ^ (-α)) (q : ℂ) k /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * ((q : ℂ) ^ α * (y / x)) ^ k :=
    tsum_congr fun _ ↦ by rw [one_pow, one_mul, neg_div, mul_neg, neg_mul, neg_neg]
  rw [htsum, QCalculus.tsum_qBinomial ((q : ℂ) ^ (-α)) hq_norm hz, hcancel]

/-- Negative-index Cauchy partial-theta decomposition (boundary parameter $1$) on
$\lVert y / x \rVert < q^{n + 1}$ for $0 < q < 1$, $n \in \mathbb{N}$, and $x \ne 0$. -/
theorem cauchyDeformed_neg_succ_eq_sum_partialTheta {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x y : ℂ} (hx : x ≠ 0) (hy : ‖y / x‖ < q ^ (n + 1)) :
    cauchyDeformed (-(n : ℂ) - 1) x y q =
      (x ^ (-(n : ℂ) - 1) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            partialTheta (y / ((q : ℂ) ^ (n + 1 - i) * x)) 1 := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hy' : ‖(-y) / x‖ < q ^ (n + 1) := by rwa [neg_div, norm_neg]
  rw [cauchyDeformed_def, deformedHomogeneous_neg_succ_eq_sum_partialTheta hq0 hq1 n hx
    (Or.inr ⟨Complex.norm_of_nonneg hq0.le, hy'⟩), div_self hqC]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [neg_div, neg_neg])

/-- Negative-index Cauchy finite rational decomposition on $\lVert y / x \rVert < q^{n + 1}$ for
$0 < q < 1$, $n \in \mathbb{N}$, and $x \ne 0$. -/
theorem cauchyDeformed_neg_succ_eq_sum_rat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x y : ℂ} (hx : x ≠ 0) (hy : ‖y / x‖ < q ^ (n + 1)) :
    cauchyDeformed (-(n : ℂ) - 1) x y q =
      (x ^ (-(n : ℂ) - 1) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            (((q : ℂ) ^ (n + 1 - i) * x) / ((q : ℂ) ^ (n + 1 - i) * x - y)) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [cauchyDeformed_neg_succ_eq_sum_partialTheta hq0 hq1 n hx hy]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set D : ℂ := (q : ℂ) ^ (n + 1 - i) * x
  have hD_ne : D ≠ 0 := mul_ne_zero (pow_ne_zero _ hqC) hx
  have hz : ‖y / D‖ < 1 := by
    have hpow : q ^ (n + 1) ≤ q ^ (n + 1 - i) :=
      pow_le_pow_of_le_one hq0.le hq1.le (Nat.sub_le (n + 1) i)
    dsimp only [D]
    rw [div_mul_eq_div_div_swap, norm_div, norm_pow, Complex.norm_of_nonneg hq0.le,
      div_lt_one (pow_pos hq0 _)]
    exact hy.trans_le hpow
  have hrat : (1 - y / D)⁻¹ = D / (D - y) := by
    have hsub : D - y = D * (1 - y / D) := by field_simp [hD_ne]
    rw [hsub, div_mul_eq_div_div D D, div_self hD_ne, one_div]
  rw [partialTheta_one_right hz, hrat]

/-- Inverse Cauchy rational transform expressing $\frac{q^{n + 1} x}{q^{n + 1} x - y}$ as a finite
triangular combination of negative-index Cauchy functions $\mathrm{P}_{-n + k - 1}(x, y \mid q)$ on
$\lVert y / x \rVert < q^{n + 1}$. -/
theorem cauchy_inverse_transform {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {x y : ℂ} (hx : x ≠ 0) (hy : ‖y / x‖ < q ^ (n + 1)) :
    ((q : ℂ) ^ (n + 1) * x) / ((q : ℂ) ^ (n + 1) * x - y) =
      ∑ k ∈ Finset.range (n + 1),
        (q : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) n k *
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - k) * x ^ (n - k + 1) *
          cauchyDeformed (-(n : ℂ) + (k : ℂ) - 1) x y q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hy' : ‖(-y) / x‖ < q ^ (n + 1) := by rwa [neg_div, norm_neg]
  have hinv := partialTheta_eq_sum_deformedHomogeneous_neg hq0 hq1 n hx
    (Or.inr ⟨Complex.norm_of_nonneg hq0.le, hy'⟩)
  rw [div_self hqC, neg_div, neg_neg] at hinv
  set D : ℂ := (q : ℂ) ^ (n + 1) * x
  have hD_ne : D ≠ 0 := mul_ne_zero (pow_ne_zero _ hqC) hx
  have hz : ‖y / D‖ < 1 := by
    dsimp only [D]
    rw [div_mul_eq_div_div_swap, norm_div, norm_pow, Complex.norm_of_nonneg hq0.le,
      div_lt_one (pow_pos hq0 _)]
    exact hy
  have hrat : (1 - y / D)⁻¹ = D / (D - y) := by
    have hsub : D - y = D * (1 - y / D) := by field_simp [hD_ne]
    rw [hsub, div_mul_eq_div_div D D, div_self hD_ne, one_div]
  rw [partialTheta_one_right hz, hrat] at hinv
  rw [hinv]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [cauchyDeformed_def]

/-- First inverse Cauchy identity $\frac{q x}{q x - y} = x \mathrm{P}_{-1}(x, y \mid q)$ on
$\lVert y / x \rVert < q$ for $0 < q < 1$ and $x \ne 0$. -/
theorem cauchy_inverse_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y : ℂ} (hx : x ≠ 0)
    (hy : ‖y / x‖ < q) :
    ((q : ℂ) * x) / ((q : ℂ) * x - y) = x * cauchyDeformed (-1) x y q := by
  have hy0 : ‖y / x‖ < q ^ (0 + 1) := by rw [Nat.zero_add, pow_one]; exact hy
  have h := cauchy_inverse_transform hq0 hq1 0 hx hy0
  rw [Finset.sum_range_one] at h
  simp only [QAnalogue.qBinom_zero_right, Nat.sub_zero, TauCeti.qPochhammer_zero] at h
  norm_num at h; exact h

/-- Second inverse Cauchy identity $\frac{q^2 x}{q^2 x - y} = (1 - q) x^2
\mathrm{P}_{-2}(x, y \mid q) + q x \mathrm{P}_{-1}(x, y \mid q)$ on $\lVert y / x \rVert < q^2$
for $0 < q < 1$ and $x \ne 0$. -/
theorem cauchy_inverse_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y : ℂ} (hx : x ≠ 0)
    (hy : ‖y / x‖ < q ^ 2) :
    ((q : ℂ) ^ 2 * x) / ((q : ℂ) ^ 2 * x - y) =
      (1 - (q : ℂ)) * x ^ 2 * cauchyDeformed (-2) x y q +
        (q : ℂ) * x * cauchyDeformed (-1) x y q := by
  have h := cauchy_inverse_transform hq0 hq1 1 hx hy
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h; rw [h]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self]; norm_num

/-- The $i$-th rational summand $\frac{(-1)^i q^{\binom{i + 1}{2}}}{(q; q)_i}
\frac{x}{x - q^{i - 1} y}$ in the scaled asymptotic limit of negative-index Cauchy functions. -/
noncomputable def cauchyAsymptoticTerm (x y : ℂ) (q : ℝ) (i : ℕ) : ℂ :=
  ((-1 : ℂ) ^ i * (q : ℂ) ^ ((i + 1).choose 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
    (x / (x - (q : ℂ) ^ ((i : ℤ) - 1) * y))

/-- Defining formula for `cauchyAsymptoticTerm`. -/
theorem cauchyAsymptoticTerm_def (x y : ℂ) (q : ℝ) (i : ℕ) :
    cauchyAsymptoticTerm x y q i =
      ((-1 : ℂ) ^ i * (q : ℂ) ^ ((i + 1).choose 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
        (x / (x - (q : ℂ) ^ ((i : ℤ) - 1) * y)) := by rfl

private lemma norm_cauchyAsymptoticTerm_le_of_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x y : ℂ} (hx : x ≠ 0) {ρ : ℝ} (hρq : ρ < q) (hy : ‖y / x‖ ≤ ρ) (i : ℕ) :
    ‖cauchyAsymptoticTerm x y q i‖ ≤
      (q ^ ((i + 1).choose 2) / TauCeti.qPochhammerInf q q) * (1 - ρ / q)⁻¹ := by
  have h1_pos : 0 < 1 - ρ / q := sub_pos.mpr ((div_lt_one hq0).mpr hρq)
  set z : ℂ := (q : ℂ) ^ ((i : ℤ) - 1) * (y / x)
  have hz_le : ‖z‖ ≤ ρ / q := by
    have hqpow : q ^ ((i : ℤ) - 1) ≤ q⁻¹ := by
      rw [← zpow_neg_one q]; exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
    dsimp only [z]
    rw [norm_mul, norm_zpow, Complex.norm_of_nonneg hq0.le, div_eq_mul_inv ρ q, mul_comm ρ q⁻¹]
    exact mul_le_mul hqpow hy (norm_nonneg _) (inv_nonneg.mpr hq0.le)
  have hsub_pos : 1 - ρ / q ≤ ‖1 - z‖ := by
    have htri : 1 - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := by simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) z
    linarith
  have hrat_le : ‖x / (x - (q : ℂ) ^ ((i : ℤ) - 1) * y)‖ ≤ (1 - ρ / q)⁻¹ := by
    have hden : x - (q : ℂ) ^ ((i : ℤ) - 1) * y = x * (1 - z) := by
      dsimp only [z]; field_simp [hx]
    rw [hden, div_mul_eq_div_div, div_self hx, one_div, norm_inv]
    exact inv_anti₀ h1_pos hsub_pos
  have hqinf_pos : 0 < TauCeti.qPochhammerInf q q := spec_qPochhammerInf_real_pos hq0 hq1
  have hdiv : q ^ ((i + 1).choose 2) / TauCeti.qPochhammer q q i ≤
      q ^ ((i + 1).choose 2) / TauCeti.qPochhammerInf q q :=
    div_le_div_of_nonneg_left (pow_nonneg hq0.le _) hqinf_pos
      (spec_qPochhammerInf_real_le_qPochhammer hq0 hq1 i)
  rw [cauchyAsymptoticTerm_def, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_pow, Complex.norm_of_nonneg hq0.le,
    spec_norm_ofReal_qPochhammer q hq0.le hq1 i]
  exact mul_le_mul hdiv hrat_le (norm_nonneg _) (div_nonneg (pow_nonneg hq0.le _) hqinf_pos.le)

/-- Absolute summability of `cauchyAsymptoticTerm x y q` for $0 < q < 1$, $x \ne 0$, and
$\lVert y / x \rVert < q$. -/
theorem summable_norm_cauchyAsymptoticTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y : ℂ}
    (hx : x ≠ 0) (hy : ‖y / x‖ < q) :
    Summable fun i : ℕ ↦ ‖cauchyAsymptoticTerm x y q i‖ := by
  let C : ℝ := (TauCeti.qPochhammerInf q q)⁻¹ * (1 - ‖y / x‖ / q)⁻¹
  refine ((spec_summable_real_pow_choose_two_succ hq0.le hq1).mul_right C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  calc ‖cauchyAsymptoticTerm x y q i‖
      ≤ (q ^ ((i + 1).choose 2) / TauCeti.qPochhammerInf q q) * (1 - ‖y / x‖ / q)⁻¹ :=
        norm_cauchyAsymptoticTerm_le_of_le hq0 hq1 hx hy le_rfl i
    _ = q ^ ((i + 1).choose 2) * C := by simp only [C, div_eq_mul_inv]; ring

/-- Summability of `cauchyAsymptoticTerm x y q` for $0 < q < 1$, $x \ne 0$, and
$\lVert y / x \rVert < q$. -/
theorem summable_cauchyAsymptoticTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y : ℂ}
    (hx : x ≠ 0) (hy : ‖y / x‖ < q) :
    Summable (cauchyAsymptoticTerm x y q) :=
  (summable_norm_cauchyAsymptoticTerm hq0 hq1 hx hy).of_norm

private lemma scaled_cauchyDeformed_neg_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x y : ℂ} (hx : x ≠ 0) (hy : ‖y / x‖ < q) :
    x ^ (n + 1) * cauchyDeformed (-(n : ℂ) - 1) x ((q : ℂ) ^ n * y) q =
      ∑' i : ℕ,
        (if i ≤ n then (TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - i))⁻¹ else 0) *
          cauchyAsymptoticTerm x y q i := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_norm : ‖(q : ℂ)‖ < 1 := spec_norm_ofReal_lt_one hq0 hq1
  have hqqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm n
  have hxpow : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx
  have hyn : ‖((q : ℂ) ^ n * y) / x‖ < q ^ (n + 1) := by
    rw [mul_div_assoc, norm_mul, norm_pow, Complex.norm_of_nonneg hq0.le, pow_succ]
    exact mul_lt_mul_of_pos_left hy (pow_pos hq0 n)
  rw [cauchyDeformed_neg_succ_eq_sum_rat hq0 hq1 n hx hyn, spec_cpow_neg_nat_sub_one,
    ← mul_assoc, mul_div_assoc', mul_inv_cancel₀ hxpow, one_div, Finset.mul_sum,
    tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hqqi := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm i
    have hqqni := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm (n - i)
    have hqbin_eq : (TauCeti.qPochhammer (q : ℂ) (q : ℂ) n)⁻¹ * QAnalogue.qBinom (q : ℂ) n i =
        (TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - i))⁻¹ *
          (TauCeti.qPochhammer (q : ℂ) (q : ℂ) i)⁻¹ := by
      rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq_norm hin]
      field_simp [hqqn, hqqi, hqqni]
    have hpow : (q : ℂ) ^ n = (q : ℂ) ^ (n + 1 - i) * (q : ℂ) ^ ((i : ℤ) - 1) := by
      rw [← zpow_natCast (q : ℂ) n, ← zpow_natCast (q : ℂ) (n + 1 - i), ← zpow_add₀ hqC,
        Nat.cast_sub (by omega : i ≤ n + 1)]
      congr 1; push_cast; ring
    have hrat : ((q : ℂ) ^ (n + 1 - i) * x) / ((q : ℂ) ^ (n + 1 - i) * x - (q : ℂ) ^ n * y) =
        x / (x - (q : ℂ) ^ ((i : ℤ) - 1) * y) := by
      have hden : (q : ℂ) ^ (n + 1 - i) * x - (q : ℂ) ^ n * y =
          (q : ℂ) ^ (n + 1 - i) * (x - (q : ℂ) ^ ((i : ℤ) - 1) * y) := by rw [hpow]; ring
      rw [hden, mul_div_mul_left _ _ (pow_ne_zero _ hqC)]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hin hnot, cauchyAsymptoticTerm_def, hrat]
    calc (TauCeti.qPochhammer (q : ℂ) (q : ℂ) n)⁻¹ *
          ((-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            (x / (x - (q : ℂ) ^ ((i : ℤ) - 1) * y)))
        = ((-1 : ℂ) ^ i * ((TauCeti.qPochhammer (q : ℂ) (q : ℂ) n)⁻¹ *
            QAnalogue.qBinom (q : ℂ) n i) * (q : ℂ) ^ ((i + 1).choose 2)) *
            (x / (x - (q : ℂ) ^ ((i : ℤ) - 1) * y)) := by ring
      _ = (TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - i))⁻¹ *
            (((-1 : ℂ) ^ i * (q : ℂ) ^ ((i + 1).choose 2) /
              TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
              (x / (x - (q : ℂ) ^ ((i : ℤ) - 1) * y))) := by rw [hqbin_eq, div_eq_mul_inv]; ring
  · intro i hi
    rw [Finset.mem_range, not_lt] at hi
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hi), zero_mul]

private lemma tendstoUniformlyOn_cauchyDeformed_neg_scaled_subdisk {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {x : ℂ} (hx : x ≠ 0) {ρ : ℝ} (hρq : ρ < q) :
    TendstoUniformlyOn
      (fun (n : ℕ) (y : ℂ) ↦
        x ^ (n + 1) * cauchyDeformed (-(n : ℂ) - 1) x ((q : ℂ) ^ n * y) q)
      (fun y : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ * ∑' i : ℕ, cauchyAsymptoticTerm x y q i)
      Filter.atTop {y : ℂ | ‖y / x‖ ≤ ρ} := by
  let cInf : ℂ := (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹
  let d : ℕ → ℕ → ℂ := fun n i ↦
    if i ≤ n then (TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - i))⁻¹ else 0
  let C_M : ℝ := (1 - ρ / q)⁻¹
  let B : ℕ → ℝ := fun i ↦ (q ^ ((i + 1).choose 2) / TauCeti.qPochhammerInf q q) * C_M
  have hq_normC : ‖(q : ℂ)‖ < 1 := spec_norm_ofReal_lt_one hq0 hq1
  have hqinf_pos : 0 < TauCeti.qPochhammerInf q q := spec_qPochhammerInf_real_pos hq0 hq1
  have hC_M_nn : 0 ≤ C_M := inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one hq0).mpr hρq).le)
  have hB_sum : Summable B := by
    refine (spec_summable_real_pow_choose_two_succ hq0.le hq1).mul_right
      ((TauCeti.qPochhammerInf q q)⁻¹ * C_M) |>.congr fun i ↦ ?_
    dsimp only [B]; rw [div_eq_mul_inv]; ring
  have hcInf_norm : ‖cInf‖ = (TauCeti.qPochhammerInf q q)⁻¹ := by
    dsimp only [cInf]
    rw [norm_inv, ← spec_ofReal_qPochhammerInf hq0 hq1, Complex.norm_of_nonneg hqinf_pos.le]
  have hd_norm : ∀ n i : ℕ, ‖d n i‖ ≤ (TauCeti.qPochhammerInf q q)⁻¹ := fun n i ↦ by
    dsimp only [d]; split_ifs
    · rw [norm_inv, spec_norm_ofReal_qPochhammer q hq0.le hq1 (n - i)]
      exact inv_anti₀ hqinf_pos (spec_qPochhammerInf_real_le_qPochhammer hq0 hq1 (n - i))
    · rw [norm_zero]; exact inv_nonneg.mpr hqinf_pos.le
  have hdiff_le : ∀ n i : ℕ, ‖cInf - d n i‖ ≤ 2 * (TauCeti.qPochhammerInf q q)⁻¹ := fun n i ↦
    (norm_sub_le cInf (d n i)).trans (by linarith [hcInf_norm, hd_norm n i])
  have hdom_sum : Summable fun i : ℕ ↦ (2 * (TauCeti.qPochhammerInf q q)⁻¹) * B i :=
    hB_sum.mul_left _
  have hlim_zero : Filter.Tendsto (fun n : ℕ ↦ ∑' i : ℕ, ‖cInf - d n i‖ * B i) Filter.atTop
      (nhds 0) := by
    have hpt : ∀ i : ℕ, Filter.Tendsto (fun n : ℕ ↦ ‖cInf - d n i‖ * B i) Filter.atTop (nhds 0) :=
      fun i ↦ by
        have hsub_top : Filter.Tendsto (fun n : ℕ ↦ n - i) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + i, fun n hn ↦ by omega⟩
        have hqinf_ne : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
          TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_normC hq_normC
        have hd_lim : Filter.Tendsto (fun n : ℕ ↦ d n i) Filter.atTop (nhds cInf) := by
          refine ((TauCeti.tendsto_qPochhammer hq_normC (q : ℂ)).comp hsub_top |>.inv₀
            hqinf_ne).congr' ?_
          filter_upwards [Filter.eventually_ge_atTop i] with n hn
          dsimp only [d]; rw [Function.comp_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd hn hnot]
        have hn0 : Filter.Tendsto (fun n : ℕ ↦ ‖cInf - d n i‖) Filter.atTop (nhds 0) := by
          simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := cInf)).sub hd_lim).norm
        simpa only [zero_mul] using hn0.mul_const (B i)
    have hts := tendsto_tsum_of_dominated_convergence (G := ℝ) hdom_sum hpt
      (Filter.Eventually.of_forall fun n i ↦ by
        have hB_nn : 0 ≤ B i := mul_nonneg (div_nonneg (pow_nonneg hq0.le _) hqinf_pos.le) hC_M_nn
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hB_nn)]
        exact mul_le_mul_of_nonneg_right (hdiff_le n i) hB_nn)
    simpa only [tsum_zero] using hts
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim_zero.eventually (gt_mem_nhds hε)] with n hn y hy
  change ‖y / x‖ ≤ ρ at hy
  have hy_lt : ‖y / x‖ < q := hy.trans_lt hρq
  rw [dist_eq_norm, scaled_cauchyDeformed_neg_eq_tsum hq0 hq1 n hx hy_lt]
  have hs_f := (summable_cauchyAsymptoticTerm hq0 hq1 hx hy_lt).mul_left cInf
  have hs_F : Summable fun i : ℕ ↦ d n i * cauchyAsymptoticTerm x y q i :=
    summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun i hi ↦ by
      rw [Finset.mem_range, not_lt] at hi; dsimp only [d]
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hi), zero_mul]
  have hs_diff : Summable fun i : ℕ ↦ (cInf - d n i) * cauchyAsymptoticTerm x y q i :=
    (hs_f.sub hs_F).congr fun i ↦ (sub_mul cInf (d n i) _).symm
  have hdiff_tsum :
      cInf * (∑' i : ℕ, cauchyAsymptoticTerm x y q i) -
          ∑' i : ℕ, d n i * cauchyAsymptoticTerm x y q i =
        ∑' i : ℕ, (cInf - d n i) * cauchyAsymptoticTerm x y q i := by
    rw [← tsum_mul_left, ← hs_f.tsum_sub hs_F]
    exact tsum_congr fun i ↦ (sub_mul cInf (d n i) _).symm
  have hs_err : Summable fun i : ℕ ↦ ‖cInf - d n i‖ * B i :=
    hdom_sum.of_nonneg_of_le (fun i ↦ mul_nonneg (norm_nonneg _)
      (mul_nonneg (div_nonneg (pow_nonneg hq0.le _) hqinf_pos.le) hC_M_nn))
      fun i ↦ mul_le_mul_of_nonneg_right (hdiff_le n i)
        (mul_nonneg (div_nonneg (pow_nonneg hq0.le _) hqinf_pos.le) hC_M_nn)
  have hnorm_le :
      ‖∑' i : ℕ, (cInf - d n i) * cauchyAsymptoticTerm x y q i‖ ≤
        ∑' i : ℕ, ‖cInf - d n i‖ * B i := by
    refine (norm_tsum_le_tsum_norm hs_diff.norm).trans (hs_diff.norm.tsum_le_tsum (fun i ↦ ?_)
      hs_err)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_cauchyAsymptoticTerm_le_of_le hq0 hq1 hx hρq hy i) (norm_nonneg _)
  exact (hdiff_tsum ▸ hnorm_le).trans_lt hn

/-- Locally uniform scaled asymptotic limit of negative-index Cauchy functions
$x^{n + 1} \mathrm{P}_{-n - 1}(x, q^n y \mid q)$ on $\{y \in \mathbb{C} \mid \lVert y / x \rVert <
q\}$ for $0 < q < 1$ and $x \ne 0$. -/
theorem tendstoLocallyUniformlyOn_cauchyDeformed_neg_scaled {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℂ} (hx : x ≠ 0) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (y : ℂ) ↦
        x ^ (n + 1) * cauchyDeformed (-(n : ℂ) - 1) x ((q : ℂ) ^ n * y) q)
      (fun y : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ * ∑' i : ℕ, cauchyAsymptoticTerm x y q i)
      Filter.atTop {y : ℂ | ‖y / x‖ < q} := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun y₀ hy₀ ↦ ?_
  change ‖y₀ / x‖ < q at hy₀
  let ρ : ℝ := (‖y₀ / x‖ + q) / 2
  have hρq : ρ < q := by dsimp only [ρ]; linarith
  have hy₀_lt : ‖y₀ / x‖ < ρ := by dsimp only [ρ]; linarith
  have hcont : Continuous (fun y : ℂ ↦ ‖y / x‖) := by fun_prop
  have hopen : IsOpen {y : ℂ | ‖y / x‖ < ρ} := isOpen_lt hcont continuous_const
  have hnhds : {y : ℂ | ‖y / x‖ ≤ ρ} ∈ nhdsWithin y₀ {y : ℂ | ‖y / x‖ < q} :=
    nhdsWithin_le_nhds
      (Filter.mem_of_superset (hopen.mem_nhds hy₀_lt) fun _ (hy : _ < _) ↦ hy.le)
  exact ⟨{y : ℂ | ‖y / x‖ ≤ ρ}, hnhds,
    tendstoUniformlyOn_cauchyDeformed_neg_scaled_subdisk hq0 hq1 hx hρq⟩

/-- Pointwise scaled asymptotic limit of $x^{n + 1} \mathrm{P}_{-n - 1}(x, q^n y \mid q)$ on
$\lVert y / x \rVert < q$ for $0 < q < 1$ and $x \ne 0$. -/
theorem tendsto_cauchyDeformed_neg_scaled {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y : ℂ}
    (hx : x ≠ 0) (hy : ‖y / x‖ < q) :
    Filter.Tendsto
      (fun n : ℕ ↦ x ^ (n + 1) * cauchyDeformed (-(n : ℂ) - 1) x ((q : ℂ) ^ n * y) q)
      Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
        ∑' i : ℕ, cauchyAsymptoticTerm x y q i)) :=
  (tendstoLocallyUniformlyOn_cauchyDeformed_neg_scaled hq0 hq1 hx).tendsto_at hy

end CauchySpecialization

/-! ### Section 7.3: Stieltjes--Wigert-type specializations ($u = q^b$, $b \ge 2$) -/

section StieltjesWigertSpecialization

/-- Stieltjes--Wigert-type specialization $\mathrm{s}_{\alpha, b}(x, y; q) =
\mathrm{R}_\alpha(x, -q y; q^b \mid q)$. -/
noncomputable def stieltjesWigert (α : ℂ) (b : ℕ) (x y : ℂ) (q : ℝ) : ℂ :=
  deformedHomogeneous α x (-(q : ℂ) * y) ((q : ℂ) ^ b) q

/-- Defining formula for `stieltjesWigert`. -/
theorem stieltjesWigert_def (α : ℂ) (b : ℕ) (x y : ℂ) (q : ℝ) :
    stieltjesWigert α b x y q = deformedHomogeneous α x (-(q : ℂ) * y) ((q : ℂ) ^ b) q := by rfl

/-- Classical Stieltjes--Wigert specialization $\mathrm{s}_\alpha(x, y; q) =
\mathrm{s}_{\alpha, 2}(x, y; q)$ with quadratic $q^{k^2}$ weight. -/
noncomputable def stieltjesWigertClassical (α x y : ℂ) (q : ℝ) : ℂ :=
  stieltjesWigert α 2 x y q

/-- Defining formula for `stieltjesWigertClassical`. -/
theorem stieltjesWigertClassical_def (α x y : ℂ) (q : ℝ) :
    stieltjesWigertClassical α x y q = stieltjesWigert α 2 x y q := by rfl

/-- Initial value $\mathrm{s}_{\alpha, b}(x, 0; q) = x^\alpha$ at $y = 0$. -/
@[simp, grind =] theorem stieltjesWigert_zero_y (α : ℂ) (b : ℕ) (x : ℂ) (q : ℝ) :
    stieltjesWigert α b x 0 q = x ^ α := by
  rw [stieltjesWigert_def, mul_zero, deformedHomogeneous_zero_y]

/-- Initial value $\mathrm{s}_\alpha(x, 0; q) = x^\alpha$ at $y = 0$. -/
@[simp, grind =] theorem stieltjesWigertClassical_zero_y (α x : ℂ) (q : ℝ) :
    stieltjesWigertClassical α x 0 q = x ^ α := by
  rw [stieltjesWigertClassical_def, stieltjesWigert_zero_y]

/-- Series expansion $\mathrm{s}_{\alpha, b}(x, y; q) = \sum_{k = 0}^\infty
\begin{bmatrix} \alpha \\ k \end{bmatrix}_q (-1)^k q^{b \binom{k}{2} + k} x^{\alpha - k} y^k$. -/
theorem stieltjesWigert_eq_tsum (α : ℂ) (b : ℕ) (x y : ℂ) (q : ℝ) :
    stieltjesWigert α b x y q =
      ∑' k : ℕ, genQBinom (q : ℂ) α k * (-1 : ℂ) ^ k * (q : ℂ) ^ (b * k.choose 2 + k) *
        x ^ (α - (k : ℂ)) * y ^ k := by
  rw [stieltjesWigert_def, deformedHomogeneous_def]
  refine tsum_congr fun k ↦ ?_
  rw [deformedHomogeneousTerm_def, ← pow_mul (q : ℂ) b (k.choose 2),
    show -(q : ℂ) * y = (-1 : ℂ) * (q : ℂ) * y by ring, mul_pow, mul_pow, pow_add]; ring

/-- Classical Stieltjes--Wigert series expansion ($b = 2$):
$\mathrm{s}_\alpha(x, y; q) = \sum_{k = 0}^\infty \begin{bmatrix} \alpha \\ k \end{bmatrix}_q
(-1)^k q^{k^2} x^{\alpha - k} y^k$. -/
theorem stieltjesWigertClassical_eq_tsum (α x y : ℂ) (q : ℝ) :
    stieltjesWigertClassical α x y q =
      ∑' k : ℕ, genQBinom (q : ℂ) α k * (-1 : ℂ) ^ k * (q : ℂ) ^ (k ^ 2) *
        x ^ (α - (k : ℂ)) * y ^ k := by
  rw [stieltjesWigertClassical_def, stieltjesWigert_eq_tsum]
  exact tsum_congr fun k ↦ by rw [spec_two_mul_choose_two_add k]

/-- Polynomial truncation of $\mathrm{s}_{n, b}(x, y; q)$ at $\alpha = n \in \mathbb{N}$ for
$0 < q < 1$. -/
theorem stieltjesWigert_natCast_eq_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n b : ℕ) (x y : ℂ) :
    stieltjesWigert (n : ℂ) b x y q =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom (q : ℂ) n k * (-1 : ℂ) ^ k *
        (q : ℂ) ^ (b * k.choose 2 + k) * x ^ (n - k) * y ^ k := by
  rw [stieltjesWigert_def, deformedHomogeneous_natCast_eq_sum hq0 hq1 n x (-(q : ℂ) * y)
    ((q : ℂ) ^ b)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← pow_mul (q : ℂ) b (k.choose 2), show -(q : ℂ) * y = (-1 : ℂ) * (q : ℂ) * y by ring,
    mul_pow, mul_pow, pow_add]; ring

/-- Negative-order series expansion $\mathrm{s}_{-\alpha, b}(x, y; q) = x^{-\alpha}
\sum_{k = 0}^\infty \begin{bmatrix} \alpha + k - 1 \\ k \end{bmatrix}_q q^{(b - 1) \binom{k}{2}}
\big(\frac{y}{q^{\alpha - 1} x}\big)^k$ for $0 < q$, $1 \le b$, and $x \ne 0$. -/
theorem stieltjesWigert_neg_eq_tsum {q : ℝ} (hq0 : 0 < q) {b : ℕ} (hb : 1 ≤ b)
    {x : ℂ} (hx : x ≠ 0) (α y : ℂ) :
    stieltjesWigert (-α) b x y q =
      (x ^ α)⁻¹ * ∑' k : ℕ,
        genQBinom (q : ℂ) (α + (k : ℂ) - 1) k * (q : ℂ) ^ ((b - 1) * k.choose 2) *
          (y / ((q : ℂ) ^ (α - 1) * x)) ^ k := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [stieltjesWigert_def, deformedHomogeneous_neg_eq_tsum hq0 hx α (-(q : ℂ) * y) ((q : ℂ) ^ b),
    spec_pow_div_self hq0 hb]
  congr 1; refine tsum_congr fun k ↦ ?_
  have hqα : (q : ℂ) ^ α = (q : ℂ) * (q : ℂ) ^ (α - 1) := by
    rw [Complex.cpow_sub α 1 hqC, Complex.cpow_one, mul_div_cancel₀ _ hqC]
  have harg : -((-(q : ℂ) * y) / ((q : ℂ) ^ α * x)) = y / ((q : ℂ) ^ (α - 1) * x) := by
    rw [hqα, mul_assoc (q : ℂ) ((q : ℂ) ^ (α - 1)) x, neg_mul, neg_div, neg_neg,
      mul_div_mul_left _ _ hqC]
  rw [← pow_mul (q : ℂ) (b - 1) (k.choose 2), harg]

/-- Negative-integer-order series expansion $\mathrm{s}_{-n, b}(x, y; q) = x^{-n}
\sum_{k = 0}^\infty \binom{n + k - 1}{k}_q q^{(b - 1) \binom{k}{2}}
\big(\frac{y}{q^{n - 1} x}\big)^k$ for $0 < q < 1$, $1 \le b$, $1 \le n$, and $x \ne 0$. -/
theorem stieltjesWigert_neg_natCast_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b n : ℕ}
    (hb : 1 ≤ b) (hn : 1 ≤ n) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    stieltjesWigert (-(n : ℂ)) b x y q =
      (x ^ n)⁻¹ * ∑' k : ℕ,
        QAnalogue.qBinom (q : ℂ) (n + k - 1) k * (q : ℂ) ^ ((b - 1) * k.choose 2) *
          (y / ((q : ℂ) ^ (n - 1) * x)) ^ k := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := spec_norm_ofReal_lt_one hq0 hq1
  rw [stieltjesWigert_neg_eq_tsum hq0 hb hx (n : ℂ) y, Complex.cpow_natCast,
    ← Nat.cast_one, ← Nat.cast_sub hn, Complex.cpow_natCast]
  congr 1; refine tsum_congr fun k ↦ ?_
  have hidx : (n : ℂ) + (k : ℂ) - ((1 : ℕ) : ℂ) = ((n + k - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n + k), Nat.cast_add]
  rw [hidx, genQBinom_natCast hq_norm (n + k - 1) k]

/-- Entireness of $y \mapsto \mathrm{s}_{\alpha, b}(x, y; q)$ on $\mathbb{C}$ for $0 < q < 1$ and
$2 \le b$. -/
theorem differentiable_stieltjesWigert {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℕ} (hb : 2 ≤ b)
    (α x : ℂ) : Differentiable ℂ (fun y ↦ stieltjesWigert α b x y q) := by
  rw [funext fun y ↦ stieltjesWigert_def α b x y q]
  exact (differentiable_deformedHomogeneous_of_lt hq0 hq1 α x
    (spec_norm_pow_lt_self hq0 hq1 hb)).comp (by fun_prop)

/-- Negative-index Stieltjes--Wigert-type partial-theta decomposition for $0 < q < 1$, $2 \le b$,
$n \in \mathbb{N}$, $x \ne 0$, and every $y \in \mathbb{C}$. -/
theorem stieltjesWigert_neg_succ_eq_sum_partialTheta {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b : ℕ} (hb : 2 ≤ b) (n : ℕ) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    stieltjesWigert (-(n : ℂ) - 1) b x y q =
      (x ^ (-(n : ℂ) - 1) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            partialTheta (y / ((q : ℂ) ^ (n - i) * x)) ((q : ℂ) ^ (b - 1)) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [stieltjesWigert_def, deformedHomogeneous_neg_succ_eq_sum_partialTheta_of_lt hq0 hq1 n hx
    (-(q : ℂ) * y) (spec_norm_pow_lt_self hq0 hq1 hb), spec_pow_div_self hq0 (by omega)]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ', mul_assoc (q : ℂ) ((q : ℂ) ^ (n - i)) x,
    neg_mul, neg_div, neg_neg, mul_div_mul_left _ _ hqC]

/-- Classical Stieltjes--Wigert ($b = 2$) negative-index partial-theta decomposition with theta
parameter $q$, valid for $0 < q < 1$, $n \in \mathbb{N}$, $x \ne 0$, and every $y \in \mathbb{C}$.
-/
theorem stieltjesWigertClassical_neg_succ_eq_sum_partialTheta {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    stieltjesWigertClassical (-(n : ℂ) - 1) x y q =
      (x ^ (-(n : ℂ) - 1) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            partialTheta (y / ((q : ℂ) ^ (n - i) * x)) (q : ℂ) := by
  simpa only [stieltjesWigertClassical_def, Nat.reduceSub, pow_one] using
    stieltjesWigert_neg_succ_eq_sum_partialTheta hq0 hq1 (b := 2) (by omega) n hx y

/-- Inverse Stieltjes--Wigert-type transform expressing $\Theta(y / (q^n x), q^{b - 1})$ as a
finite triangular combination of negative-index $\mathrm{s}_{-n + k - 1, b}(x, y; q)$ for
$0 < q < 1$, $2 \le b$, $n \in \mathbb{N}$, $x \ne 0$, and every $y \in \mathbb{C}$. -/
theorem stieltjesWigert_inverse_transform {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℕ}
    (hb : 2 ≤ b) (n : ℕ) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    partialTheta (y / ((q : ℂ) ^ n * x)) ((q : ℂ) ^ (b - 1)) =
      ∑ k ∈ Finset.range (n + 1),
        (q : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) n k *
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - k) * x ^ (n - k + 1) *
          stieltjesWigert (-(n : ℂ) + (k : ℂ) - 1) b x y q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hinv := partialTheta_eq_sum_deformedHomogeneous_neg_of_lt hq0 hq1 n hx (-(q : ℂ) * y)
    (spec_norm_pow_lt_self hq0 hq1 hb)
  rw [pow_succ', mul_assoc (q : ℂ) ((q : ℂ) ^ n) x, neg_mul, neg_div, neg_neg,
    mul_div_mul_left _ _ hqC, spec_pow_div_self hq0 (by omega)] at hinv
  rw [hinv]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [stieltjesWigert_def, neg_mul]

/-- First Stieltjes--Wigert inverse identity $\Theta(y / x, q^{b - 1}) = x \mathrm{s}_{-1, b}(x,
y; q)$ for $0 < q < 1$, $2 \le b$, and $x \ne 0$. -/
theorem stieltjesWigert_inverse_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℕ} (hb : 2 ≤ b)
    {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    partialTheta (y / x) ((q : ℂ) ^ (b - 1)) = x * stieltjesWigert (-1) b x y q := by
  have h := stieltjesWigert_inverse_transform hq0 hq1 hb 0 hx y
  rw [Finset.sum_range_one] at h
  simp only [QAnalogue.qBinom_zero_right, Nat.sub_zero, TauCeti.qPochhammer_zero] at h
  norm_num at h; exact h

/-- Second Stieltjes--Wigert inverse identity $\Theta(y / (q x), q^{b - 1}) = (1 - q) x^2
\mathrm{s}_{-2, b}(x, y; q) + q x \mathrm{s}_{-1, b}(x, y; q)$ for $0 < q < 1$, $2 \le b$, and
$x \ne 0$. -/
theorem stieltjesWigert_inverse_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℕ} (hb : 2 ≤ b)
    {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    partialTheta (y / ((q : ℂ) * x)) ((q : ℂ) ^ (b - 1)) =
      (1 - (q : ℂ)) * x ^ 2 * stieltjesWigert (-2) b x y q +
        (q : ℂ) * x * stieltjesWigert (-1) b x y q := by
  have h := stieltjesWigert_inverse_transform hq0 hq1 hb 1 hx y
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_one] at h; rw [h]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self]; norm_num

/-- First classical Stieltjes--Wigert ($b = 2$) inverse identity $\Theta(y / x, q) =
x \mathrm{s}_{-1}(x, y; q)$ for $0 < q < 1$ and $x \ne 0$. -/
theorem stieltjesWigertClassical_inverse_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx : x ≠ 0) (y : ℂ) :
    partialTheta (y / x) (q : ℂ) = x * stieltjesWigertClassical (-1) x y q := by
  simpa only [stieltjesWigertClassical_def, Nat.reduceSub, pow_one] using
    stieltjesWigert_inverse_zero hq0 hq1 (b := 2) (by omega) hx y

/-- Second classical Stieltjes--Wigert ($b = 2$) inverse identity $\Theta(y / (q x), q) =
(1 - q) x^2 \mathrm{s}_{-2}(x, y; q) + q x \mathrm{s}_{-1}(x, y; q)$ for $0 < q < 1$ and
$x \ne 0$. -/
theorem stieltjesWigertClassical_inverse_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx : x ≠ 0) (y : ℂ) :
    partialTheta (y / ((q : ℂ) * x)) (q : ℂ) =
      (1 - (q : ℂ)) * x ^ 2 * stieltjesWigertClassical (-2) x y q +
        (q : ℂ) * x * stieltjesWigertClassical (-1) x y q := by
  simpa only [stieltjesWigertClassical_def, Nat.reduceSub, pow_one] using
    stieltjesWigert_inverse_one hq0 hq1 (b := 2) (by omega) hx y

/-- The $i$-th summand $\frac{(-1)^i q^{\binom{i + 1}{2}}}{(q; q)_i} \Theta(q^i y / x, q^{b - 1})$
in the scaled asymptotic limit of $x^{n + 1} \mathrm{s}_{-n - 1, b}(x, q^n y; q)$. -/
noncomputable def stieltjesWigertAsymptoticTerm (b : ℕ) (x y : ℂ) (q : ℝ) (i : ℕ) : ℂ :=
  ((-1 : ℂ) ^ i * (q : ℂ) ^ ((i + 1).choose 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
    partialTheta ((q : ℂ) ^ i * (y / x)) ((q : ℂ) ^ (b - 1))

/-- Defining formula for `stieltjesWigertAsymptoticTerm`. -/
theorem stieltjesWigertAsymptoticTerm_def (b : ℕ) (x y : ℂ) (q : ℝ) (i : ℕ) :
    stieltjesWigertAsymptoticTerm b x y q i =
      ((-1 : ℂ) ^ i * (q : ℂ) ^ ((i + 1).choose 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
        partialTheta ((q : ℂ) ^ i * (y / x)) ((q : ℂ) ^ (b - 1)) := by rfl

/-- Identification of `stieltjesWigertAsymptoticTerm b x y q i` with
`asymptoticThetaTerm x (-q * y) (q ^ b) q i` for $0 < q$ and $1 \le b$. -/
theorem stieltjesWigertAsymptoticTerm_eq {q : ℝ} (hq0 : 0 < q) {b : ℕ} (hb : 1 ≤ b)
    (x y : ℂ) (i : ℕ) :
    stieltjesWigertAsymptoticTerm b x y q i =
      asymptoticThetaTerm x (-(q : ℂ) * y) ((q : ℂ) ^ b) q i := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hpow : (q : ℂ) ^ ((i : ℤ) - 1) * (q : ℂ) = (q : ℂ) ^ i := by
    calc (q : ℂ) ^ ((i : ℤ) - 1) * (q : ℂ)
        = (q : ℂ) ^ ((i : ℤ) - 1) * (q : ℂ) ^ (1 : ℤ) := by rw [zpow_one]
      _ = (q : ℂ) ^ i := by rw [← zpow_add₀ hqC, sub_add_cancel, zpow_natCast]
  have harg : -((q : ℂ) ^ ((i : ℤ) - 1) * ((-(q : ℂ) * y) / x)) = (q : ℂ) ^ i * (y / x) := by
    calc -((q : ℂ) ^ ((i : ℤ) - 1) * ((-(q : ℂ) * y) / x))
        = ((q : ℂ) ^ ((i : ℤ) - 1) * (q : ℂ)) * (y / x) := by ring
      _ = (q : ℂ) ^ i * (y / x) := by rw [hpow]
  rw [stieltjesWigertAsymptoticTerm_def, asymptoticThetaTerm_def, harg,
    spec_pow_div_self hq0 hb, mul_div_assoc]

/-- Absolute summability of `stieltjesWigertAsymptoticTerm b x y q` for $0 < q < 1$ and $2 \le b$.
-/
theorem summable_norm_stieltjesWigertAsymptoticTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b : ℕ} (hb : 2 ≤ b) (x y : ℂ) :
    Summable fun i : ℕ ↦ ‖stieltjesWigertAsymptoticTerm b x y q i‖ := by
  refine (summable_norm_asymptoticThetaTerm hq0 hq1 x (-(q : ℂ) * y)
    (spec_norm_pow_lt_self hq0 hq1 hb)).congr fun i ↦ ?_
  rw [stieltjesWigertAsymptoticTerm_eq hq0 (by omega) x y i]

/-- Summability of `stieltjesWigertAsymptoticTerm b x y q` for $0 < q < 1$ and $2 \le b$. -/
theorem summable_stieltjesWigertAsymptoticTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b : ℕ} (hb : 2 ≤ b) (x y : ℂ) :
    Summable (stieltjesWigertAsymptoticTerm b x y q) :=
  (summable_norm_stieltjesWigertAsymptoticTerm hq0 hq1 hb x y).of_norm

/-- Locally uniform scaled asymptotic limit in $y \in \mathbb{C}$ of negative-index
Stieltjes--Wigert-type functions $x^{n + 1} \mathrm{s}_{-n - 1, b}(x, q^n y; q)$ for $0 < q < 1$,
$2 \le b$, and $x \ne 0$. -/
theorem tendstoLocallyUniformly_stieltjesWigert_neg_scaled {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b : ℕ} (hb : 2 ≤ b) {x : ℂ} (hx : x ≠ 0) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (y : ℂ) ↦
        x ^ (n + 1) * stieltjesWigert (-(n : ℂ) - 1) b x ((q : ℂ) ^ n * y) q)
      (fun y : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
          ∑' i : ℕ, stieltjesWigertAsymptoticTerm b x y q i)
      Filter.atTop := by
  have hcomp := (tendstoLocallyUniformly_deformedHomogeneous_neg_scaled hq0 hq1 hx
    (spec_norm_pow_lt_self hq0 hq1 hb)).comp (fun y : ℂ ↦ -(q : ℂ) * y) (by fun_prop)
  dsimp only [Function.comp_def] at hcomp
  have hF : (fun (n : ℕ) (y : ℂ) ↦
        x ^ (n + 1) * deformedHomogeneous (-(n : ℂ) - 1) x
          ((q : ℂ) ^ n * (-(q : ℂ) * y)) ((q : ℂ) ^ b) q) =
      fun (n : ℕ) (y : ℂ) ↦
        x ^ (n + 1) * stieltjesWigert (-(n : ℂ) - 1) b x ((q : ℂ) ^ n * y) q := by
    ext n y
    rw [stieltjesWigert_def, show (q : ℂ) ^ n * (-(q : ℂ) * y) = -(q : ℂ) * ((q : ℂ) ^ n * y) by
      ring]
  have hf : (fun y : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
          ∑' i : ℕ, asymptoticThetaTerm x (-(q : ℂ) * y) ((q : ℂ) ^ b) q i) =
      fun y : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
          ∑' i : ℕ, stieltjesWigertAsymptoticTerm b x y q i := by
    ext y; congr 1
    exact tsum_congr fun i ↦ (stieltjesWigertAsymptoticTerm_eq hq0 (by omega) x y i).symm
  rwa [hF, hf] at hcomp

/-- Locally uniform scaled asymptotic limit parametrized directly in the ratio $w = y / x \in
\mathbb{C}$ ($y = w x$) for $0 < q < 1$, $2 \le b$, and $x \ne 0$. -/
theorem tendstoLocallyUniformly_stieltjesWigert_neg_scaled_ratio {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {b : ℕ} (hb : 2 ≤ b) {x : ℂ} (hx : x ≠ 0) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (w : ℂ) ↦
        x ^ (n + 1) * stieltjesWigert (-(n : ℂ) - 1) b x ((q : ℂ) ^ n * (w * x)) q)
      (fun w : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
          ∑' i : ℕ,
            ((-1 : ℂ) ^ i * (q : ℂ) ^ ((i + 1).choose 2) /
              TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
              partialTheta ((q : ℂ) ^ i * w) ((q : ℂ) ^ (b - 1)))
      Filter.atTop := by
  have hcomp := (tendstoLocallyUniformly_stieltjesWigert_neg_scaled hq0 hq1 hb hx).comp
    (fun w : ℂ ↦ w * x) (by fun_prop)
  dsimp only [Function.comp_def] at hcomp
  have hf : (fun w : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
          ∑' i : ℕ, stieltjesWigertAsymptoticTerm b x (w * x) q i) =
      fun w : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
          ∑' i : ℕ,
            ((-1 : ℂ) ^ i * (q : ℂ) ^ ((i + 1).choose 2) /
              TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
              partialTheta ((q : ℂ) ^ i * w) ((q : ℂ) ^ (b - 1)) := by
    ext w; congr 1; refine tsum_congr fun i ↦ ?_
    rw [stieltjesWigertAsymptoticTerm_def, mul_div_cancel_right₀ w hx]
  rwa [hf] at hcomp

/-- Pointwise scaled asymptotic limit of $x^{n + 1} \mathrm{s}_{-n - 1, b}(x, q^n y; q)$ for
$0 < q < 1$, $2 \le b$, $x \ne 0$, and $y \in \mathbb{C}$. -/
theorem tendsto_stieltjesWigert_neg_scaled {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℕ}
    (hb : 2 ≤ b) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    Filter.Tendsto
      (fun n : ℕ ↦ x ^ (n + 1) * stieltjesWigert (-(n : ℂ) - 1) b x ((q : ℂ) ^ n * y) q)
      Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
        ∑' i : ℕ,
          ((-1 : ℂ) ^ i * (q : ℂ) ^ ((i + 1).choose 2) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
            partialTheta ((q : ℂ) ^ i * (y / x)) ((q : ℂ) ^ (b - 1)))) :=
  (tendstoLocallyUniformly_stieltjesWigert_neg_scaled hq0 hq1 hb
    hx).tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ y)

end StieltjesWigertSpecialization

/-! ### Section 7.4: Half-integer Exton-type specializations ($u = q^{b + 1/2}$, $b \ge 1$) -/

section ExtonSpecialization

/-- Half-integer Exton-type specialization $\mathrm{E}_{\alpha, b}(x, y; q) =
\mathrm{R}_\alpha(x, y; q^{b + 1/2} \mid q)$. -/
noncomputable def extonDeformed (α : ℂ) (b : ℕ) (x y : ℂ) (q : ℝ) : ℂ :=
  deformedHomogeneous α x y ((q : ℂ) ^ ((b : ℂ) + 1 / 2)) q

/-- Defining formula for `extonDeformed`. -/
theorem extonDeformed_def (α : ℂ) (b : ℕ) (x y : ℂ) (q : ℝ) :
    extonDeformed α b x y q = deformedHomogeneous α x y ((q : ℂ) ^ ((b : ℂ) + 1 / 2)) q := by rfl

/-- Initial value $\mathrm{E}_{\alpha, b}(x, 0; q) = x^\alpha$ at $y = 0$. -/
@[simp, grind =] theorem extonDeformed_zero_y (α : ℂ) (b : ℕ) (x : ℂ) (q : ℝ) :
    extonDeformed α b x 0 q = x ^ α := by
  rw [extonDeformed_def, deformedHomogeneous_zero_y]

/-- Series expansion $\mathrm{E}_{\alpha, b}(x, y; q) = \sum_{k = 0}^\infty
\begin{bmatrix} \alpha \\ k \end{bmatrix}_q q^{(b + 1/2) \binom{k}{2}} x^{\alpha - k} y^k$ for
$0 < q$. -/
theorem extonDeformed_eq_tsum {q : ℝ} (hq0 : 0 < q) (α : ℂ) (b : ℕ) (x y : ℂ) :
    extonDeformed α b x y q =
      ∑' k : ℕ, genQBinom (q : ℂ) α k * (q : ℂ) ^ (((b : ℂ) + 1 / 2) * (k.choose 2 : ℂ)) *
        x ^ (α - (k : ℂ)) * y ^ k := by
  rw [extonDeformed_def, deformedHomogeneous_def]
  exact tsum_congr fun k ↦ by rw [deformedHomogeneousTerm_def, spec_cpow_nat_pow hq0]

/-- Polynomial truncation of $\mathrm{E}_{n, b}(x, y; q)$ at $\alpha = n \in \mathbb{N}$ for
$0 < q < 1$. -/
theorem extonDeformed_natCast_eq_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n b : ℕ) (x y : ℂ) :
    extonDeformed (n : ℂ) b x y q =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom (q : ℂ) n k *
        (q : ℂ) ^ (((b : ℂ) + 1 / 2) * (k.choose 2 : ℂ)) * x ^ (n - k) * y ^ k := by
  rw [extonDeformed_def, deformedHomogeneous_natCast_eq_sum hq0 hq1 n x y
    ((q : ℂ) ^ ((b : ℂ) + 1 / 2))]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [spec_cpow_nat_pow hq0]

/-- Entireness of $y \mapsto \mathrm{E}_{\alpha, b}(x, y; q)$ on $\mathbb{C}$ for $0 < q < 1$ and
$1 \le b$. -/
theorem differentiable_extonDeformed {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℕ} (hb : 1 ≤ b)
    (α x : ℂ) : Differentiable ℂ (fun y ↦ extonDeformed α b x y q) := by
  rw [funext fun y ↦ extonDeformed_def α b x y q]
  exact differentiable_deformedHomogeneous_of_lt hq0 hq1 α x
    (spec_norm_half_int_cpow_lt_self hq0 hq1 hb)

/-- Negative-index Exton-type partial-theta decomposition with half-integer theta parameter
$q^{b - 1/2}$ for $0 < q < 1$, $1 \le b$, $n \in \mathbb{N}$, $x \ne 0$, and every
$y \in \mathbb{C}$. -/
theorem extonDeformed_neg_succ_eq_sum_partialTheta {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b : ℕ} (hb : 1 ≤ b) (n : ℕ) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    extonDeformed (-(n : ℂ) - 1) b x y q =
      (x ^ (-(n : ℂ) - 1) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            partialTheta (-(y / ((q : ℂ) ^ (n + 1 - i) * x))) ((q : ℂ) ^ ((b : ℂ) - 1 / 2)) := by
  rw [extonDeformed_def, deformedHomogeneous_neg_succ_eq_sum_partialTheta_of_lt hq0 hq1 n hx y
    (spec_norm_half_int_cpow_lt_self hq0 hq1 hb), spec_half_int_cpow_div_self hq0 b]

/-- Inverse Exton-type transform expressing $\Theta(-y / (q^{n + 1} x), q^{b - 1/2})$ as a finite
triangular combination of negative-index $\mathrm{E}_{-n + k - 1, b}(x, y; q)$ for $0 < q < 1$,
$1 \le b$, $n \in \mathbb{N}$, $x \ne 0$, and every $y \in \mathbb{C}$. -/
theorem extonDeformed_inverse_transform {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℕ}
    (hb : 1 ≤ b) (n : ℕ) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    partialTheta (-(y / ((q : ℂ) ^ (n + 1) * x))) ((q : ℂ) ^ ((b : ℂ) - 1 / 2)) =
      ∑ k ∈ Finset.range (n + 1),
        (q : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) n k *
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - k) * x ^ (n - k + 1) *
          extonDeformed (-(n : ℂ) + (k : ℂ) - 1) b x y q := by
  have hinv := partialTheta_eq_sum_deformedHomogeneous_neg_of_lt hq0 hq1 n hx y
    (spec_norm_half_int_cpow_lt_self hq0 hq1 hb)
  rw [spec_half_int_cpow_div_self hq0 b] at hinv
  rw [hinv]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [extonDeformed_def]

/-- The $i$-th summand $\frac{(-1)^i q^{\binom{i + 1}{2}}}{(q; q)_i}
\Theta(-q^{i - 1} y / x, q^{b - 1/2})$ in the scaled asymptotic limit of
$x^{n + 1} \mathrm{E}_{-n - 1, b}(x, q^n y; q)$. -/
noncomputable def extonAsymptoticTerm (b : ℕ) (x y : ℂ) (q : ℝ) (i : ℕ) : ℂ :=
  ((-1 : ℂ) ^ i * (q : ℂ) ^ ((i + 1).choose 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
    partialTheta (-((q : ℂ) ^ ((i : ℤ) - 1) * (y / x))) ((q : ℂ) ^ ((b : ℂ) - 1 / 2))

/-- Defining formula for `extonAsymptoticTerm`. -/
theorem extonAsymptoticTerm_def (b : ℕ) (x y : ℂ) (q : ℝ) (i : ℕ) :
    extonAsymptoticTerm b x y q i =
      ((-1 : ℂ) ^ i * (q : ℂ) ^ ((i + 1).choose 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
        partialTheta (-((q : ℂ) ^ ((i : ℤ) - 1) * (y / x)))
          ((q : ℂ) ^ ((b : ℂ) - 1 / 2)) := by rfl

/-- Identification of `extonAsymptoticTerm b x y q i` with
`asymptoticThetaTerm x y (q ^ (b + 1/2)) q i` for $0 < q$. -/
theorem extonAsymptoticTerm_eq {q : ℝ} (hq0 : 0 < q) (b : ℕ) (x y : ℂ) (i : ℕ) :
    extonAsymptoticTerm b x y q i =
      asymptoticThetaTerm x y ((q : ℂ) ^ ((b : ℂ) + 1 / 2)) q i := by
  rw [extonAsymptoticTerm_def, asymptoticThetaTerm_def, spec_half_int_cpow_div_self hq0 b,
    mul_div_assoc]

/-- Absolute summability of `extonAsymptoticTerm b x y q` for $0 < q < 1$ and $1 \le b$. -/
theorem summable_norm_extonAsymptoticTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℕ}
    (hb : 1 ≤ b) (x y : ℂ) :
    Summable fun i : ℕ ↦ ‖extonAsymptoticTerm b x y q i‖ := by
  refine (summable_norm_asymptoticThetaTerm hq0 hq1 x y
    (spec_norm_half_int_cpow_lt_self hq0 hq1 hb)).congr fun i ↦ ?_
  rw [extonAsymptoticTerm_eq hq0 b x y i]

/-- Summability of `extonAsymptoticTerm b x y q` for $0 < q < 1$ and $1 \le b$. -/
theorem summable_extonAsymptoticTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℕ}
    (hb : 1 ≤ b) (x y : ℂ) :
    Summable (extonAsymptoticTerm b x y q) :=
  (summable_norm_extonAsymptoticTerm hq0 hq1 hb x y).of_norm

/-- Locally uniform scaled asymptotic limit in $y \in \mathbb{C}$ of negative-index Exton-type
functions $x^{n + 1} \mathrm{E}_{-n - 1, b}(x, q^n y; q)$ for $0 < q < 1$, $1 \le b$, and
$x \ne 0$. -/
theorem tendstoLocallyUniformly_extonDeformed_neg_scaled {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b : ℕ} (hb : 1 ≤ b) {x : ℂ} (hx : x ≠ 0) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (y : ℂ) ↦
        x ^ (n + 1) * extonDeformed (-(n : ℂ) - 1) b x ((q : ℂ) ^ n * y) q)
      (fun y : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ * ∑' i : ℕ, extonAsymptoticTerm b x y q i)
      Filter.atTop := by
  have hlim := tendstoLocallyUniformly_deformedHomogeneous_neg_scaled hq0 hq1 hx
    (spec_norm_half_int_cpow_lt_self hq0 hq1 hb)
  have hf : (fun y : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
          ∑' i : ℕ, asymptoticThetaTerm x y ((q : ℂ) ^ ((b : ℂ) + 1 / 2)) q i) =
      fun y : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ * ∑' i : ℕ, extonAsymptoticTerm b x y q i := by
    ext y; congr 1; exact tsum_congr fun i ↦ (extonAsymptoticTerm_eq hq0 b x y i).symm
  simpa only [extonDeformed_def, hf] using hlim

/-- Pointwise scaled asymptotic limit of $x^{n + 1} \mathrm{E}_{-n - 1, b}(x, q^n y; q)$ for
$0 < q < 1$, $1 \le b$, $x \ne 0$, and $y \in \mathbb{C}$. -/
theorem tendsto_extonDeformed_neg_scaled {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℕ}
    (hb : 1 ≤ b) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    Filter.Tendsto
      (fun n : ℕ ↦ x ^ (n + 1) * extonDeformed (-(n : ℂ) - 1) b x ((q : ℂ) ^ n * y) q)
      Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
        ∑' i : ℕ, extonAsymptoticTerm b x y q i)) :=
  (tendstoLocallyUniformly_extonDeformed_neg_scaled hq0 hq1 hb
    hx).tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ y)

end ExtonSpecialization

/-! ### Concrete non-degenerate intended-domain benchmarks -/

section ConcreteBenchmarks

/-- Concrete negative-index evaluation $\mathrm{P}_{-2}(2, 1 / 8 \mid 1 / 2) = 8 / 21$ at the
non-degenerate point $(q, x, y) = (1 / 2, 2, 1 / 8)$ with $\alpha = -2$ and
$\lVert y / x \rVert = 1 / 16 < 1 / 4 = q^2$. -/
theorem cauchyDeformed_neg_two_benchmark :
    cauchyDeformed (-2) 2 (1 / 8) (1 / 2) = 8 / 21 := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hx : (2 : ℂ) ≠ 0 := by norm_num
  have hnorm : ‖((1 / 8 : ℂ) / (2 : ℂ))‖ = 1 / 16 := by
    have h16 : ((1 / 8 : ℂ) / (2 : ℂ)) = ((1 / 16 : ℝ) : ℂ) := by push_cast; ring
    rw [h16, Complex.norm_of_nonneg (by norm_num)]
  have hy : ‖((1 / 8 : ℂ) / (2 : ℂ))‖ < (1 / 2 : ℝ) ^ (1 + 1) := by rw [hnorm]; norm_num
  have hrat := cauchyDeformed_neg_succ_eq_sum_rat hq0 hq1 1 hx hy
  rw [spec_cpow_neg_nat_sub_one 2 1, Nat.cast_one, show -(1 : ℂ) - 1 = (-2 : ℂ) by norm_num,
    Finset.sum_range_succ, Finset.sum_range_one] at hrat
  rw [hrat]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, TauCeti.qPochhammer_one]
  push_cast; norm_num

/-- Joint non-vacuity and specialization benchmark at $(q, x, y, n) = (1 / 2, 2, 1 / 8, 1)$
verifying all standing hypotheses together with the Cauchy rational value $8 / 21$, the Cauchy
inverse identity, and the Stieltjes--Wigert ($b = 2$) and Exton ($b = 1$) negative-index
decompositions and inverse transforms. -/
theorem specializations_joint_benchmark :
    let q : ℝ := 1 / 2
    let x : ℂ := 2
    let y : ℂ := 1 / 8
    0 < q ∧ q < 1 ∧ x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ ‖y / x‖ < q ^ 2 ∧
      cauchyDeformed (-2) x y q = 8 / 21 ∧
      cauchyDeformed (-1) x y q = 4 / 7 ∧
      ((q : ℂ) ^ 2 * x) / ((q : ℂ) ^ 2 * x - y) =
        (1 - (q : ℂ)) * x ^ 2 * cauchyDeformed (-2) x y q +
          (q : ℂ) * x * cauchyDeformed (-1) x y q ∧
      stieltjesWigertClassical (-2) x y q =
        ((x ^ 2)⁻¹ / (1 - (q : ℂ))) *
          (partialTheta (y / ((q : ℂ) * x)) (q : ℂ) -
            (q : ℂ) * partialTheta (y / x) (q : ℂ)) ∧
      partialTheta (y / ((q : ℂ) * x)) (q : ℂ) =
        (1 - (q : ℂ)) * x ^ 2 * stieltjesWigertClassical (-2) x y q +
          (q : ℂ) * x * stieltjesWigertClassical (-1) x y q ∧
      extonDeformed (-2) 1 x y q =
        ((x ^ 2)⁻¹ / (1 - (q : ℂ))) *
          (partialTheta (-(y / ((q : ℂ) ^ 2 * x))) ((q : ℂ) ^ (1 / 2 : ℂ)) -
            (q : ℂ) * partialTheta (-(y / ((q : ℂ) * x))) ((q : ℂ) ^ (1 / 2 : ℂ))) ∧
      partialTheta (-(y / ((q : ℂ) ^ 2 * x))) ((q : ℂ) ^ (1 / 2 : ℂ)) =
        (1 - (q : ℂ)) * x ^ 2 * extonDeformed (-2) 1 x y q +
          (q : ℂ) * x * extonDeformed (-1) 1 x y q := by
  intro q x y
  have hq0 : 0 < q := by dsimp [q]; norm_num
  have hq1 : q < 1 := by dsimp [q]; norm_num
  have hx0 : x ≠ 0 := by dsimp [x]; norm_num
  have hx1 : x ≠ 1 := by dsimp [x]; norm_num
  have hy0 : y ≠ 0 := by dsimp [y]; norm_num
  have hnorm : ‖y / x‖ = 1 / 16 := by
    have h16 : y / x = ((1 / 16 : ℝ) : ℂ) := by dsimp [x, y]; push_cast; ring
    rw [h16, Complex.norm_of_nonneg (by norm_num)]
  have hy_q2 : ‖y / x‖ < q ^ 2 := by rw [hnorm]; dsimp [q]; norm_num
  have hy_q1 : ‖y / x‖ < q := by rw [hnorm]; dsimp [q]; norm_num
  have hc1 : cauchyDeformed (-1) x y q = 4 / 7 := by
    have hz := cauchy_inverse_zero hq0 hq1 hx0 hy_q1
    dsimp [q, x, y] at hz ⊢; push_cast at hz; linear_combination -hz / 2
  have hsw := stieltjesWigertClassical_neg_succ_eq_sum_partialTheta hq0 hq1 1 hx0 y
  rw [spec_cpow_neg_nat_sub_one x 1, Nat.cast_one, show -(1 : ℂ) - 1 = (-2 : ℂ) by norm_num,
    Finset.sum_range_succ, Finset.sum_range_one] at hsw
  have hsw' : stieltjesWigertClassical (-2) x y q =
      ((x ^ 2)⁻¹ / (1 - (q : ℂ))) *
        (partialTheta (y / ((q : ℂ) * x)) (q : ℂ) -
          (q : ℂ) * partialTheta (y / x) (q : ℂ)) := by
    rw [hsw]
    simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, TauCeti.qPochhammer_one]
    norm_num; ring
  have hex := extonDeformed_neg_succ_eq_sum_partialTheta hq0 hq1 (b := 1) le_rfl 1 hx0 y
  rw [spec_cpow_neg_nat_sub_one x 1, Nat.cast_one, show -(1 : ℂ) - 1 = (-2 : ℂ) by norm_num,
    show (1 : ℂ) - 1 / 2 = (1 / 2 : ℂ) by norm_num, Finset.sum_range_succ,
    Finset.sum_range_one] at hex
  have hex' : extonDeformed (-2) 1 x y q =
      ((x ^ 2)⁻¹ / (1 - (q : ℂ))) *
        (partialTheta (-(y / ((q : ℂ) ^ 2 * x))) ((q : ℂ) ^ (1 / 2 : ℂ)) -
          (q : ℂ) * partialTheta (-(y / ((q : ℂ) * x))) ((q : ℂ) ^ (1 / 2 : ℂ))) := by
    rw [hex]
    simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, TauCeti.qPochhammer_one]
    norm_num; ring
  have hex_inv := extonDeformed_inverse_transform hq0 hq1 (b := 1) le_rfl 1 hx0 y
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_one,
    show (1 : ℂ) - 1 / 2 = (1 / 2 : ℂ) by norm_num] at hex_inv
  have hex_inv' : partialTheta (-(y / ((q : ℂ) ^ 2 * x))) ((q : ℂ) ^ (1 / 2 : ℂ)) =
      (1 - (q : ℂ)) * x ^ 2 * extonDeformed (-2) 1 x y q +
        (q : ℂ) * x * extonDeformed (-1) 1 x y q := by
    rw [hex_inv]; simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self]; norm_num
  exact ⟨hq0, hq1, hx0, hx1, hy0, hy_q2, cauchyDeformed_neg_two_benchmark, hc1,
    cauchy_inverse_one hq0 hq1 hx0 hy_q2, hsw',
    stieltjesWigertClassical_inverse_one hq0 hq1 hx0 y, hex', hex_inv'⟩

end ConcreteBenchmarks

end Papers.arxiv_2607_19622
