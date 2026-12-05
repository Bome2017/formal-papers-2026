module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "A Rigidity Property
   of the Deformed q-Exponential Function", arXiv:2609.14095, https://arxiv.org/abs/2609.14095.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Airy
public import Mathlib.RingTheory.PowerSeries.Basic
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The Deformed $q$-Exponential Function and Classical Specializations

Formalization of the deformed $q$-exponential function
$$e_q(z, u) = \sum_{n=0}^{\infty} u^{\binom{n}{2}} \frac{z^n}{(q; q)_n}$$
and its classical specializations from Sections 1–2 of Ronald Orozco López, *A Rigidity Property
of the Deformed $q$-Exponential Function* (`main.tex`).

Both the formal power series carrier `Papers.arxiv_2609_14095.deformedQExpSeries` in
$K\llbracket X \rrbracket$ and the analytic series carrier `Papers.arxiv_2609_14095.deformedQExp`
over normed fields are developed and connected via `PowerSeries.rescale`. Over complete normed
fields with $\lVert q \rVert < 1$, the series converges entire in $z$ when $\lVert u \rVert < 1$,
converges on the open unit disk $\lVert z \rVert < 1$ when $\lVert u \rVert \le 1$, and diverges for
every $z \ne 0$ when $\lVert u \rVert > 1$. Specializations recover Euler's first and second
$q$-exponentials together with the classical Jackson inversion identities, Exton's
$q$-exponential in
terms of ${}_1\phi_1(0; -\sqrt{q}; \sqrt{q}, -z)$, the Rogers--Ramanujan function in terms of
Ramanujan's entire function $A_q(-z)$, and the generalized Rogers--Ramanujan family
$\mathcal{R}_q^{(A, B)}$.

## Main declarations

* `Papers.arxiv_2609_14095.deformedQExpSeries`, `Papers.arxiv_2609_14095.coeff_deformedQExpSeries`,
  `Papers.arxiv_2609_14095.constantCoeff_deformedQExpSeries`,
  `Papers.arxiv_2609_14095.coeff_rescale_deformedQExpSeries`,
  `Papers.arxiv_2609_14095.isUnit_deformedQExpSeries`: formal power series carrier of $e_q(X, u)$.
* `Papers.arxiv_2609_14095.deformedQExpTerm`, `Papers.arxiv_2609_14095.deformedQExp`,
  `Papers.arxiv_2609_14095.summable_norm_deformedQExpTerm_of_norm_lt_one`,
  `Papers.arxiv_2609_14095.summable_deformedQExpTerm_of_norm_lt_one`,
  `Papers.arxiv_2609_14095.summable_norm_deformedQExpTerm_of_norm_le_one`,
  `Papers.arxiv_2609_14095.summable_deformedQExpTerm_of_norm_le_one`,
  `Papers.arxiv_2609_14095.not_summable_deformedQExpTerm_of_one_lt_norm`: analytic series carrier
  and sharp convergence/divergence regimes.
* `Papers.arxiv_2609_14095.hasSum_deformedQExpTerm_one`, `Papers.arxiv_2609_14095.deformedQExp_one`,
  `Papers.arxiv_2609_14095.deformedQExpTerm_one_not_summable_at_one`,
  `Papers.arxiv_2609_14095.deformedQExp_one_mul_one_sub`: Euler's first $q$-exponential ($u = 1$),
  boundary divergence witness at $z = 1$, and rescaled $q$-factorial identity on
  $\lVert z \rVert < 1 / (1 - q)$.
* `hasSum_deformedQExpTerm_self`, `deformedQExp_self`,
  `Papers.arxiv_2609_14095.deformedQExp_one_mul_self_neg`,
  `Papers.arxiv_2609_14095.deformedQExp_self_mul_one_neg`: Euler's second $q$-exponential ($u = q$)
  and the classical Jackson multiplicative inversion formulas.
* `Papers.arxiv_2609_14095.extonQExp`, `Papers.arxiv_2609_14095.summable_extonQExp_term`,
  `Papers.arxiv_2609_14095.extonQExp_eq_tsum`, `Papers.arxiv_2609_14095.extonQExp_eq_phi11`: Exton's
  $q$-exponential ($u = \sqrt{q}$) and its ${}_1\phi_1$ basic hypergeometric representation.
* `Papers.arxiv_2609_14095.rogersRamanujanQExp`,
  `Papers.arxiv_2609_14095.summable_rogersRamanujanQExp_term`,
  `Papers.arxiv_2609_14095.rogersRamanujanQExp_eq_tsum`,
  `Papers.arxiv_2609_14095.rogersRamanujanQExp_eq_ramanujanAq`: the Rogers--Ramanujan deformed
  $q$-exponential $e_q(q z, q^2)$ and its bridge to `ramanujanAq`.
* `Papers.arxiv_2609_14095.genRogersRamanujanQExp`,
  `Papers.arxiv_2609_14095.genRogersRamanujanQExp_one_zero`,
  `Papers.arxiv_2609_14095.genRogersRamanujanQExp_eq_tsum`,
  `Papers.arxiv_2609_14095.summable_genRogersRamanujanQExp_term_of_pos`,
  `Papers.arxiv_2609_14095.summable_genRogersRamanujanQExp_term_of_zero`,
  `Papers.arxiv_2609_14095.genRogersRamanujanQExp_ne_qFactorial_tsum_witness`,
  `Papers.arxiv_2609_14095.genRogersRamanujanQExp_mul_one_sub_eq_qFactorial_tsum`: the generalized
  Rogers--Ramanujan function $e_q(q^{A + B} z, q^{2 A})$, its $(q; q)_n$ expansion, concrete
  discrepancy witness against the unrescaled $[n]_q!$ series, and rescaled $[n]_q!$ identity.

## Source correspondence

* `main.tex`:
  - Section 1 (lines 78–86) & Section 4 (lines 331–336), classical Jackson $q$-exponential
    inversion $e_q(z, 1) e_q(-z, q) = 1$ and $e_q(z, q) e_q(-z, 1) = 1$:
    `Papers.arxiv_2609_14095.deformedQExp_one_mul_self_neg`,
    `Papers.arxiv_2609_14095.deformedQExp_self_mul_one_neg`,
    `Papers.arxiv_2609_14095.deformedQExp_one_mul_self_neg_complex`,
    `Papers.arxiv_2609_14095.deformedQExp_self_mul_one_neg_complex`.
  - Section 2.2, Eq. (1) (lines 98–101), deformed $q$-exponential definition:
    `Papers.arxiv_2609_14095.deformedQExpSeries`, `Papers.arxiv_2609_14095.deformedQExpTerm`,
    `Papers.arxiv_2609_14095.deformedQExp`,
    `Papers.arxiv_2609_14095.summable_deformedQExpTerm_of_norm_lt_one`,
    `Papers.arxiv_2609_14095.summable_deformedQExpTerm_of_norm_le_one`,
    `Papers.arxiv_2609_14095.not_summable_deformedQExpTerm_of_one_lt_norm`.
  - Section 2.2 (lines 103–111), Euler's $q$-exponential specializations $u = 1$ and $u = q$:
    `Papers.arxiv_2609_14095.hasSum_deformedQExpTerm_one`,
    `Papers.arxiv_2609_14095.deformedQExp_one`,
    `Papers.arxiv_2609_14095.hasSum_deformedQExpTerm_one_complex`,
    `Papers.arxiv_2609_14095.deformedQExp_one_complex`,
    `Papers.arxiv_2609_14095.deformedQExpTerm_one_not_summable_at_one`,
    `Papers.arxiv_2609_14095.deformedQExp_one_mul_one_sub`,
    `Papers.arxiv_2609_14095.hasSum_deformedQExpTerm_self`,
    `Papers.arxiv_2609_14095.deformedQExp_self`,
    `Papers.arxiv_2609_14095.hasSum_deformedQExpTerm_self_complex`,
    `Papers.arxiv_2609_14095.deformedQExp_self_complex`.
  - Section 2.2 (lines 112–118), Exton's $q$-exponential $u = \sqrt{q}$:
    `Papers.arxiv_2609_14095.extonQExp`, `Papers.arxiv_2609_14095.summable_extonQExp_term`,
    `Papers.arxiv_2609_14095.extonQExp_eq_tsum`, `Papers.arxiv_2609_14095.hasSum_extonQExp_phi11`,
    `Papers.arxiv_2609_14095.extonQExp_eq_phi11`.
  - Section 2.2 (lines 119–122), Rogers--Ramanujan function $e_q(q z, q^2)$:
    `Papers.arxiv_2609_14095.rogersRamanujanQExp`,
    `Papers.arxiv_2609_14095.summable_rogersRamanujanQExp_term`,
    `Papers.arxiv_2609_14095.rogersRamanujanQExp_eq_tsum`,
    `Papers.arxiv_2609_14095.rogersRamanujanQExp_eq_ramanujanAq`.
  - Section 2.2 (lines 130–133), generalized Rogers--Ramanujan function $e_q(q^{A + B} z, q^{2 A})$:
    `Papers.arxiv_2609_14095.genRogersRamanujanQExp`,
    `Papers.arxiv_2609_14095.genRogersRamanujanQExp_one_zero`,
    `Papers.arxiv_2609_14095.genRogersRamanujanQExp_eq_tsum`,
    `Papers.arxiv_2609_14095.summable_genRogersRamanujanQExp_term_of_pos`,
    `Papers.arxiv_2609_14095.summable_genRogersRamanujanQExp_term_of_zero`,
    `Papers.arxiv_2609_14095.genRogersRamanujanQExp_ne_qFactorial_tsum_witness`,
    `Papers.arxiv_2609_14095.genRogersRamanujanQExp_mul_one_sub_eq_qFactorial_tsum`.
-/

@[expose] public section

namespace Papers.arxiv_2609_14095

open QCalculus

/-! ### Formal power series deformed $q$-exponential -/

section FormalPowerSeries

variable {K L : Type*} [Field K] [Field L]

/-- The formal deformed $q$-exponential power series
$e_q(X, u) = \sum_{n=0}^{\infty} u^{\binom{n}{2}} \frac{X^n}{(q; q)_n}$ in
$K\llbracket X \rrbracket$ over a field $K$. -/
noncomputable def deformedQExpSeries (q u : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ u ^ n.choose 2 / TauCeti.qPochhammer q q n

/-- Explicit `PowerSeries.mk` unfolding of `Papers.arxiv_2609_14095.deformedQExpSeries`. -/
theorem deformedQExpSeries_def (q u : K) :
    deformedQExpSeries q u =
      PowerSeries.mk fun n ↦ u ^ n.choose 2 / TauCeti.qPochhammer q q n := rfl

/-- Coefficient of `Papers.arxiv_2609_14095.deformedQExpSeries q u` at degree $n$. -/
@[simp, grind =]
theorem coeff_deformedQExpSeries (q u : K) (n : ℕ) :
    PowerSeries.coeff n (deformedQExpSeries q u) =
      u ^ n.choose 2 / TauCeti.qPochhammer q q n :=
  PowerSeries.coeff_mk n _

/-- Constant term $e_q(0, u) = 1$ of `Papers.arxiv_2609_14095.deformedQExpSeries q u`. -/
@[simp, grind =]
theorem constantCoeff_deformedQExpSeries (q u : K) :
    PowerSeries.constantCoeff (deformedQExpSeries q u) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_deformedQExpSeries]
  simp

/-- Degree-$0$ coefficient of `Papers.arxiv_2609_14095.deformedQExpSeries q u`. -/
@[grind =]
theorem coeff_zero_deformedQExpSeries (q u : K) :
    PowerSeries.coeff 0 (deformedQExpSeries q u) = 1 := by
  simp

/-- Coefficient of the rescaled formal deformed $q$-exponential series $e_q(x X, u)$ at degree
$n$. -/
theorem coeff_rescale_deformedQExpSeries (q u x : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale x (deformedQExpSeries q u)) =
      u ^ n.choose 2 * x ^ n / TauCeti.qPochhammer q q n := by
  rw [PowerSeries.coeff_rescale, coeff_deformedQExpSeries]
  ring

/-- Every formal deformed $q$-exponential series $e_q(X, u)$ is a unit in $K\llbracket X \rrbracket$
because its constant term equals $1$. -/
@[simp]
theorem isUnit_deformedQExpSeries (q u : K) : IsUnit (deformedQExpSeries q u) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Field homomorphisms commute with `Papers.arxiv_2609_14095.deformedQExpSeries`. -/
@[simp]
theorem map_deformedQExpSeries (f : K →+* L) (q u : K) :
    PowerSeries.map f (deformedQExpSeries q u) = deformedQExpSeries (f q) (f u) := by
  ext n
  simp [TauCeti.map_qPochhammer]

end FormalPowerSeries

/-! ### Analytic deformed $q$-exponential and sharp convergence regimes -/

section AnalyticTerm

variable {K : Type*} [Field K]

/-- The $n$-th term $u^{\binom{n}{2}} \frac{z^n}{(q; q)_n}$ of the deformed $q$-exponential series
over a field $K$. -/
noncomputable def deformedQExpTerm (q u z : K) (n : ℕ) : K :=
  u ^ n.choose 2 * z ^ n / TauCeti.qPochhammer q q n

/-- Defining quotient formula for `Papers.arxiv_2609_14095.deformedQExpTerm`. -/
theorem deformedQExpTerm_def (q u z : K) (n : ℕ) :
    deformedQExpTerm q u z n = u ^ n.choose 2 * z ^ n / TauCeti.qPochhammer q q n := rfl

/-- Degree-$0$ term of the deformed $q$-exponential series equals $1$. -/
@[simp, grind =]
theorem deformedQExpTerm_zero (q u z : K) : deformedQExpTerm q u z 0 = 1 := by
  simp [deformedQExpTerm_def]

/-- Positive-degree terms of the deformed $q$-exponential series vanish at $z = 0$. -/
@[simp, grind =]
theorem deformedQExpTerm_zero_arg (q u : K) {n : ℕ} (hn : n ≠ 0) :
    deformedQExpTerm q u 0 n = 0 := by
  simp [deformedQExpTerm_def, zero_pow hn]

/-- Specialization of `deformedQExpTerm` at deformation parameter $u = 1$. -/
@[simp, grind =]
theorem deformedQExpTerm_one (q z : K) (n : ℕ) :
    deformedQExpTerm q 1 z n = z ^ n / TauCeti.qPochhammer q q n := by
  simp [deformedQExpTerm_def]

/-- Bridge identifying the $n$-th coefficient of `PowerSeries.rescale z (deformedQExpSeries q u)`
with `Papers.arxiv_2609_14095.deformedQExpTerm q u z n`. -/
theorem coeff_rescale_deformedQExpSeries_eq_deformedQExpTerm (q u z : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale z (deformedQExpSeries q u)) =
      deformedQExpTerm q u z n :=
  coeff_rescale_deformedQExpSeries q u z n

end AnalyticTerm

section AnalyticNormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The analytic deformed $q$-exponential function
$e_q(z, u) = \sum_{n=0}^{\infty} u^{\binom{n}{2}} \frac{z^n}{(q; q)_n}$ over a normed field
$\mathbb{k}$. -/
noncomputable def deformedQExp (q u z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, deformedQExpTerm q u z n

/-- Defining `tsum` expansion of `Papers.arxiv_2609_14095.deformedQExp`. -/
theorem deformedQExp_def (q u z : 𝕜) :
    deformedQExp q u z = ∑' n : ℕ, deformedQExpTerm q u z n := rfl

/-- Evaluation $e_q(0, u) = 1$ of `Papers.arxiv_2609_14095.deformedQExp` at $z = 0$. -/
@[simp, grind =]
theorem deformedQExp_zero (q u : 𝕜) : deformedQExp q u 0 = 1 := by
  rw [deformedQExp_def, tsum_eq_single 0]
  · exact deformedQExpTerm_zero q u 0
  · intro n hn
    exact deformedQExpTerm_zero_arg q u hn

private lemma mul_le_choose_two_of_two_mul_lt {M n : ℕ} (hn : 2 * M + 1 ≤ n) :
    n * M ≤ n.choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le zero_lt_two]
  have h1 : 2 * M ≤ n - 1 := by omega
  calc n * M * 2 = n * (2 * M) := by ring
    _ ≤ n * (n - 1) := Nat.mul_le_mul_left n h1

private lemma summable_norm_pow_choose_two_mul_norm_pow {u : 𝕜} (hu : ‖u‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦ ‖u‖ ^ n.choose 2 * ‖z‖ ^ n := by
  have ht : Filter.Tendsto (fun M : ℕ ↦ ‖u‖ ^ M * ‖z‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg u) hu).mul_const ‖z‖
  obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨2 * M + 1, fun n hn ↦ ?_⟩
  have hle := mul_le_choose_two_of_two_mul_lt hn
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖u‖ ^ n.choose 2 * ‖z‖ ^ n
      ≤ ‖u‖ ^ (n * M) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg u) hu.le hle) (by positivity)
    _ = (‖u‖ ^ M * ‖z‖) ^ n := by rw [mul_comm n M, pow_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hM.le n

/-- Sharpness of $\lVert u \rVert \le 1$: when $\lVert q \rVert < 1$ and $1 < \lVert u \rVert$, the
deformed $q$-exponential series fails to be summable at every nonzero $z \in \mathbb{k}$. -/
theorem not_summable_deformedQExpTerm_of_one_lt_norm {q u z : 𝕜} (hq : ‖q‖ < 1)
    (hu : 1 < ‖u‖) (hz : z ≠ 0) : ¬ Summable (deformedQExpTerm q u z) := by
  intro hs
  set E : ℝ := Real.exp (‖q‖ / (1 - ‖q‖))
  have h1E : 1 ≤ E := Real.one_le_exp (div_nonneg (norm_nonneg q) (sub_pos.mpr hq).le)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨M, hM⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hu).eventually_ge_atTop (E * ‖z‖⁻¹)).exists
  have hEuM : E ≤ ‖u‖ ^ M * ‖z‖ := by
    calc E = E * ‖z‖⁻¹ * ‖z‖ := by rw [inv_mul_cancel_right₀ hz_pos.ne']
      _ ≤ ‖u‖ ^ M * ‖z‖ := mul_le_mul_of_nonneg_right hM hz_pos.le
  have hzero : Filter.Tendsto (fun n : ℕ ↦ ‖deformedQExpTerm q u z n‖) Filter.atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hzero.eventually (gt_mem_nhds zero_lt_one))
  set n : ℕ := max N (2 * M + 1)
  have hlt1 : ‖deformedQExpTerm q u z n‖ < 1 := hN n (le_max_left N (2 * M + 1))
  have hle_ch : n * M ≤ n.choose 2 :=
    mul_le_choose_two_of_two_mul_lt (le_max_right N (2 * M + 1))
  have hn_pos : 1 ≤ n := le_trans (Nat.succ_pos (2 * M)) (le_max_right N (2 * M + 1))
  have hden_pos : 0 < ‖TauCeti.qPochhammer q q n‖ :=
    norm_pos_iff.mpr (qPochhammer_self_ne_zero_of_norm_lt_one hq n)
  have hden_le : ‖TauCeti.qPochhammer q q n‖ ≤ E := norm_qPochhammer_le_exp q hq n
  have hnum_ge : E ≤ ‖u‖ ^ n.choose 2 * ‖z‖ ^ n := by
    calc E = E ^ 1 := (pow_one E).symm
      _ ≤ E ^ n := pow_le_pow_right₀ h1E hn_pos
      _ ≤ (‖u‖ ^ M * ‖z‖) ^ n := pow_le_pow_left₀ (by positivity) hEuM n
      _ = ‖u‖ ^ (n * M) * ‖z‖ ^ n := by rw [mul_pow, ← pow_mul, mul_comm M n]
      _ ≤ ‖u‖ ^ n.choose 2 * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu.le hle_ch) (by positivity)
  have hge1 : 1 ≤ ‖deformedQExpTerm q u z n‖ := by
    rw [deformedQExpTerm_def, norm_div, norm_mul, norm_pow, norm_pow]
    exact (one_le_div hden_pos).mpr (hden_le.trans hnum_ge)
  exact not_lt_of_ge hge1 hlt1

end AnalyticNormedField

section AnalyticComplete

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma norm_inv_qPochhammer_self_le {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤
      (1 + ‖q‖) * Real.exp (‖q‖ * ‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  have hinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n
  have hne : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have hinv : (TauCeti.qPochhammer q q n)⁻¹ =
      TauCeti.qPochhammerInf (q * q ^ n) q / TauCeti.qPochhammerInf q q := by
    rw [eq_div_iff hinf, hfac, inv_mul_cancel_left₀ hne]
  rw [hinv, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hqqn : ‖q * q ^ n‖ ≤ ‖q‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
  refine (TauCeti.norm_qPochhammerInf_le hq (q * q ^ n)).trans ?_
  refine mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by positivity)
  · calc ‖1 - q * q ^ n‖ ≤ ‖(1 : 𝕜)‖ + ‖q * q ^ n‖ := norm_sub_le _ _
      _ ≤ 1 + ‖q‖ := by rw [norm_one]; linarith
  · refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hq.le))
    exact mul_le_mul_of_nonneg_left hqqn (norm_nonneg q)

/-- Entire absolute summability of `deformedQExpTerm q u z` over a complete normed field
when $\lVert q \rVert < 1$ and $\lVert u \rVert < 1$. -/
theorem summable_norm_deformedQExpTerm_of_norm_lt_one {q u : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ < 1)
    (z : 𝕜) : Summable fun n : ℕ ↦ ‖deformedQExpTerm q u z n‖ := by
  set C : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ * ‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_pow_choose_two_mul_norm_pow hu z).mul_left C)
  rw [deformedQExpTerm_def, div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖u‖ ^ n.choose 2 * ‖z‖ ^ n * ‖(TauCeti.qPochhammer q q n)⁻¹‖
      ≤ ‖u‖ ^ n.choose 2 * ‖z‖ ^ n * C :=
        mul_le_mul_of_nonneg_left (norm_inv_qPochhammer_self_le hq n) (by positivity)
    _ = C * (‖u‖ ^ n.choose 2 * ‖z‖ ^ n) := by ring

/-- Entire summability of `deformedQExpTerm q u z` over a complete normed field when
$\lVert q \rVert < 1$ and $\lVert u \rVert < 1$. -/
theorem summable_deformedQExpTerm_of_norm_lt_one {q u : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ < 1)
    (z : 𝕜) : Summable (deformedQExpTerm q u z) :=
  (summable_norm_deformedQExpTerm_of_norm_lt_one hq hu z).of_norm

/-- Unit-disk absolute summability of `deformedQExpTerm q u z` over a complete normed
field when $\lVert q \rVert < 1$, $\lVert u \rVert \le 1$, and $\lVert z \rVert < 1$. -/
theorem summable_norm_deformedQExpTerm_of_norm_le_one {q u z : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1)
    (hz : ‖z‖ < 1) : Summable fun n : ℕ ↦ ‖deformedQExpTerm q u z n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_qBinomial_term 0 hq hz)
  rw [deformedQExpTerm_def, TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, norm_div, norm_div,
    norm_mul, norm_pow, norm_pow]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg u) hu)

/-- Unit-disk summability of `deformedQExpTerm q u z` over a complete normed field when
$\lVert q \rVert < 1$, $\lVert u \rVert \le 1$, and $\lVert z \rVert < 1$. -/
theorem summable_deformedQExpTerm_of_norm_le_one {q u z : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1)
    (hz : ‖z‖ < 1) : Summable (deformedQExpTerm q u z) :=
  (summable_norm_deformedQExpTerm_of_norm_le_one hq hu hz).of_norm

/-! ### Euler's first and second $q$-exponentials and classical Jackson inversion -/

/-- Euler's first $q$-exponential identity (`HasSum` form) at deformation parameter $u = 1$: for
$\lVert q \rVert < 1$ and $\lVert z \rVert < 1$ in a complete normed field,
$\sum_{n=0}^{\infty} \frac{z^n}{(q; q)_n} = \frac{1}{(z; q)_\infty}$. -/
theorem hasSum_deformedQExpTerm_one {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (deformedQExpTerm q 1 z) (1 / TauCeti.qPochhammerInf z q) :=
  (hasSum_inv_qPochhammer_mul_pow hq hz).congr_fun (deformedQExpTerm_one q z)

/-- Euler's first $q$-exponential evaluation $e_q(z, 1) = \frac{1}{(z; q)_\infty}$ for
$\lVert q \rVert < 1$ and $\lVert z \rVert < 1$ in a complete normed field. -/
theorem deformedQExp_one {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    deformedQExp q 1 z = 1 / TauCeti.qPochhammerInf z q := by
  rw [deformedQExp_def]
  exact (hasSum_deformedQExpTerm_one hq hz).tsum_eq

/-- Divergence of Euler's first $q$-exponential series $e_q(z, 1)$ outside the open unit disk: for
$\lVert q \rVert < 1$ and $1 \le \lVert z \rVert$ in a complete normed field,
`deformedQExpTerm q 1 z` is not summable. -/
theorem not_summable_deformedQExpTerm_one_of_one_le_norm {q z : 𝕜} (hq : ‖q‖ < 1)
    (hz : 1 ≤ ‖z‖) : ¬ Summable (deformedQExpTerm q 1 z) := by
  intro hs
  refine not_summable_qBinomial_of_one_le_norm (a := 0) hq hz
    (by simp) (hs.congr fun n ↦ ?_)
  rw [deformedQExpTerm_one, TauCeti.qPochhammer_zero_left, one_div_mul_eq_div]

/-- Euler's second $q$-exponential identity (`HasSum` form) at deformation parameter $u = q$: for
$\lVert q \rVert < 1$ and every $z$ in a complete normed field,
$\sum_{n=0}^{\infty} q^{\binom{n}{2}} \frac{z^n}{(q; q)_n} = (-z; q)_\infty$. -/
theorem hasSum_deformedQExpTerm_self {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    HasSum (deformedQExpTerm q q z) (TauCeti.qPochhammerInf (-z) q) := by
  refine (hasSum_euler_qPochhammerInf hq (-z)).congr_fun fun n ↦ ?_
  rw [deformedQExpTerm_def]
  have hneg : (-1 : 𝕜) ^ n * (-z) ^ n = z ^ n := by rw [← mul_pow]; simp
  calc q ^ n.choose 2 * z ^ n / TauCeti.qPochhammer q q n
      = q ^ n.choose 2 * ((-1 : 𝕜) ^ n * (-z) ^ n) / TauCeti.qPochhammer q q n := by rw [hneg]
    _ = (-1 : 𝕜) ^ n * q ^ n.choose 2 * (-z) ^ n / TauCeti.qPochhammer q q n := by ring

/-- Euler's second $q$-exponential evaluation $e_q(z, q) = (-z; q)_\infty$ for
$\lVert q \rVert < 1$ and every $z$ in a complete normed field. -/
theorem deformedQExp_self {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    deformedQExp q q z = TauCeti.qPochhammerInf (-z) q := by
  rw [deformedQExp_def]
  exact (hasSum_deformedQExpTerm_self hq z).tsum_eq

/-- First classical Jackson multiplicative inversion identity $e_q(z, 1) e_q(-z, q) = 1$ for
$\lVert q \rVert < 1$ and $\lVert z \rVert < 1$ in a complete normed field. -/
theorem deformedQExp_one_mul_self_neg {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    deformedQExp q 1 z * deformedQExp q q (-z) = 1 := by
  rw [deformedQExp_one hq hz, deformedQExp_self hq (-z), neg_neg]
  exact one_div_mul_cancel (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz)

/-- Second classical Jackson multiplicative inversion identity $e_q(z, q) e_q(-z, 1) = 1$ for
$\lVert q \rVert < 1$ and $\lVert z \rVert < 1$ in a complete normed field. -/
theorem deformedQExp_self_mul_one_neg {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    deformedQExp q q z * deformedQExp q 1 (-z) = 1 := by
  have hnz : ‖-z‖ < 1 := by rwa [norm_neg]
  simpa only [neg_neg, mul_comm] using deformedQExp_one_mul_self_neg hq hnz

end AnalyticComplete

section EulerComplexSpecializations

private lemma norm_ofReal_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  exact hq1

/-- Complex specialization of Euler's first $q$-exponential (`HasSum` form) for $0 < q < 1$ and
$\lVert z \rVert < 1$. -/
theorem hasSum_deformedQExpTerm_one_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (deformedQExpTerm (q : ℂ) 1 z) (1 / TauCeti.qPochhammerInf z (q : ℂ)) :=
  hasSum_deformedQExpTerm_one (norm_ofReal_lt_one hq0 hq1) hz

/-- Complex specialization $e_q(z, 1) = \frac{1}{(z; q)_\infty}$ for $0 < q < 1$ and
$\lVert z \rVert < 1$. -/
theorem deformedQExp_one_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    deformedQExp (q : ℂ) 1 z = 1 / TauCeti.qPochhammerInf z (q : ℂ) :=
  deformedQExp_one (norm_ofReal_lt_one hq0 hq1) hz

/-- Concrete counterexample showing that $e_q(z, 1) = \sum_{n=0}^{\infty} \frac{z^n}{(q; q)_n}$
does not converge on the whole disk $\lVert z \rVert < \frac{1}{1 - q}$: at $q = 1 / 2 \in (0, 1)$
and $z = 1$, $\lVert z \rVert = 1 < 2 = \frac{1}{1 - q}$, yet `deformedQExpTerm (1/2) 1 1` fails to
be summable and $(1; 1 / 2)_\infty = 0$. -/
theorem deformedQExpTerm_one_not_summable_at_one :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      ‖(1 : ℂ)‖ < 1 / (1 - (1 / 2 : ℝ)) ∧
      ¬ Summable (deformedQExpTerm ((1 / 2 : ℝ) : ℂ) 1 1) ∧
      TauCeti.qPochhammerInf (1 : ℂ) ((1 / 2 : ℝ) : ℂ) = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, TauCeti.qPochhammerInf_one_left _⟩
  exact not_summable_deformedQExpTerm_one_of_one_le_norm
    (norm_ofReal_lt_one (by norm_num) (by norm_num)) (by norm_num)

/-- Rescaled $q$-factorial form of Euler's first $q$-exponential on the disk
$\lVert z \rVert < \frac{1}{1 - q}$ for $0 < q < 1$: the series
$\sum_{n=0}^{\infty} \frac{z^n}{[n]_q!}$ converges to
$e_q((1 - q) z, 1) = \frac{1}{((1 - q) z; q)_\infty}$. -/
theorem deformedQExp_one_mul_one_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : ‖z‖ < 1 / (1 - q)) :
    HasSum (fun n : ℕ ↦ z ^ n / QAnalogue.qFactorial (q : ℂ) n)
        (deformedQExp (q : ℂ) 1 ((1 - (q : ℂ)) * z)) ∧
      deformedQExp (q : ℂ) 1 ((1 - (q : ℂ)) * z) =
        1 / TauCeti.qPochhammerInf ((1 - (q : ℂ)) * z) (q : ℂ) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hnorm_1q : ‖(1 : ℂ) - (q : ℂ)‖ = 1 - q := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h1q_pos]
  have hw : ‖(1 - (q : ℂ)) * z‖ < 1 := by
    rw [norm_mul, hnorm_1q]
    exact (lt_div_iff₀' h1q_pos).mp hz
  have hval : deformedQExp (q : ℂ) 1 ((1 - (q : ℂ)) * z) =
      1 / TauCeti.qPochhammerInf ((1 - (q : ℂ)) * z) (q : ℂ) :=
    deformedQExp_one_complex hq0 hq1 hw
  refine ⟨?_, hval⟩
  rw [hval]
  refine (hasSum_deformedQExpTerm_one_complex hq0 hq1 hw).congr_fun fun n ↦ ?_
  have h1q_ne : (1 : ℂ) - (q : ℂ) ≠ 0 := norm_ne_zero_iff.mp (hnorm_1q ▸ h1q_pos.ne')
  rw [deformedQExpTerm_one, mul_pow, qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  exact (mul_div_mul_left (z ^ n) (QAnalogue.qFactorial (q : ℂ) n) (pow_ne_zero n h1q_ne)).symm

/-- Complex specialization of Euler's second $q$-exponential (`HasSum` form) for $0 < q < 1$ and
all $z \in \mathbb{C}$. -/
theorem hasSum_deformedQExpTerm_self_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    HasSum (deformedQExpTerm (q : ℂ) (q : ℂ) z) (TauCeti.qPochhammerInf (-z) (q : ℂ)) :=
  hasSum_deformedQExpTerm_self (norm_ofReal_lt_one hq0 hq1) z

/-- Complex specialization $e_q(z, q) = (-z; q)_\infty$ for $0 < q < 1$ and all
$z \in \mathbb{C}$. -/
theorem deformedQExp_self_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    deformedQExp (q : ℂ) (q : ℂ) z = TauCeti.qPochhammerInf (-z) (q : ℂ) :=
  deformedQExp_self (norm_ofReal_lt_one hq0 hq1) z

/-- Complex specialization $e_q(z, 1) e_q(-z, q) = 1$ for $0 < q < 1$ and $\lVert z \rVert < 1$. -/
theorem deformedQExp_one_mul_self_neg_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    deformedQExp (q : ℂ) 1 z * deformedQExp (q : ℂ) (q : ℂ) (-z) = 1 :=
  deformedQExp_one_mul_self_neg (norm_ofReal_lt_one hq0 hq1) hz

/-- Complex specialization $e_q(z, q) e_q(-z, 1) = 1$ for $0 < q < 1$ and $\lVert z \rVert < 1$. -/
theorem deformedQExp_self_mul_one_neg_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    deformedQExp (q : ℂ) (q : ℂ) z * deformedQExp (q : ℂ) 1 (-z) = 1 :=
  deformedQExp_self_mul_one_neg (norm_ofReal_lt_one hq0 hq1) hz

end EulerComplexSpecializations

/-! ### Exton's $q$-exponential function ($u = \sqrt{q}$) -/

section ExtonQExp

/-- Exton's $q$-exponential function $\mathcal{E}_q(z) = e_q(z, \sqrt{q})$ for $q \in \mathbb{R}$
and $z \in \mathbb{C}$. -/
noncomputable def extonQExp (q : ℝ) (z : ℂ) : ℂ :=
  deformedQExp (q : ℂ) (Real.sqrt q : ℂ) z

/-- Definitional unfolding of `extonQExp` in terms of `deformedQExp`. -/
theorem extonQExp_def (q : ℝ) (z : ℂ) :
    extonQExp q z = deformedQExp (q : ℂ) (Real.sqrt q : ℂ) z := rfl

/-- Evaluation $\mathcal{E}_q(0) = 1$ of `Papers.arxiv_2609_14095.extonQExp` at $z = 0$. -/
@[simp, grind =]
theorem extonQExp_zero (q : ℝ) : extonQExp q 0 = 1 :=
  deformedQExp_zero _ _

private lemma sqrt_pow_choose_two_eq_rpow {q : ℝ} (hq0 : 0 < q) (n : ℕ) :
    ((Real.sqrt q : ℂ) ^ n.choose 2) = ((q ^ ((1 / 2 : ℝ) * (n.choose 2 : ℝ)) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]

/-- Explicit power-series expansion
$\mathcal{E}_q(z) = \sum_{n=0}^{\infty} q^{\frac{1}{2} \binom{n}{2}} \frac{z^n}{(q; q)_n}$
for $0 < q$ and $z \in \mathbb{C}$. -/
theorem extonQExp_eq_tsum {q : ℝ} (hq0 : 0 < q) (z : ℂ) :
    extonQExp q z =
      ∑' n : ℕ, ((q ^ ((1 / 2 : ℝ) * (n.choose 2 : ℝ)) : ℝ) : ℂ) * z ^ n /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n := by
  rw [extonQExp_def, deformedQExp_def]
  refine tsum_congr fun n ↦ ?_
  rw [deformedQExpTerm_def, sqrt_pow_choose_two_eq_rpow hq0 n]

/-- Summability of the defining series of Exton's $q$-exponential function for $0 < q < 1$ and
every $z \in \mathbb{C}$. -/
theorem summable_extonQExp_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable fun n : ℕ ↦
      ((q ^ ((1 / 2 : ℝ) * (n.choose 2 : ℝ)) : ℝ) : ℂ) * z ^ n /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n := by
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsqrt_lt : Real.sqrt q < 1 := by
    calc Real.sqrt q < Real.sqrt 1 := Real.sqrt_lt_sqrt hq0.le hq1
      _ = 1 := Real.sqrt_one
  have hs := summable_deformedQExpTerm_of_norm_lt_one
    (norm_ofReal_lt_one hq0 hq1) (norm_ofReal_lt_one hsqrt_pos hsqrt_lt) z
  refine hs.congr fun n ↦ ?_
  rw [deformedQExpTerm_def, sqrt_pow_choose_two_eq_rpow hq0 n]

/-- `HasSum` basic hypergeometric representation of Exton's $q$-exponential series as
${}_1\phi_1(0; -\sqrt{q}; \sqrt{q}, -z)$ for $0 < q < 1$ and all $z \in \mathbb{C}$. -/
theorem hasSum_extonQExp_phi11 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦
        ((q ^ ((1 / 2 : ℝ) * (n.choose 2 : ℝ)) : ℝ) : ℂ) * z ^ n /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) n)
      (phi11 0 (-(Real.sqrt q : ℂ)) (Real.sqrt q : ℂ) (-z)) := by
  have hs := summable_extonQExp_term hq0 hq1 z
  have heq : (∑' n : ℕ,
      ((q ^ ((1 / 2 : ℝ) * (n.choose 2 : ℝ)) : ℝ) : ℂ) * z ^ n /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) =
      phi11 0 (-(Real.sqrt q : ℂ)) (Real.sqrt q : ℂ) (-z) := by
    rw [phi11_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    have hsq : ((Real.sqrt q : ℂ) ^ 2) = (q : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hq0.le]
    have hpoc : TauCeti.qPochhammer (q : ℂ) (q : ℂ) n =
        TauCeti.qPochhammer (Real.sqrt q : ℂ) (Real.sqrt q : ℂ) n *
          TauCeti.qPochhammer (-(Real.sqrt q : ℂ)) (Real.sqrt q : ℂ) n := by
      rw [← hsq]
      exact qPochhammer_sq_sq (Real.sqrt q : ℂ) (Real.sqrt q : ℂ) n
    have hneg : (-1 : ℂ) ^ n * (-z) ^ n = z ^ n := by rw [← mul_pow]; simp
    rw [TauCeti.qPochhammer_zero_left, ← sqrt_pow_choose_two_eq_rpow hq0 n, hpoc]
    calc (Real.sqrt q : ℂ) ^ n.choose 2 * z ^ n /
          (TauCeti.qPochhammer (Real.sqrt q : ℂ) (Real.sqrt q : ℂ) n *
            TauCeti.qPochhammer (-(Real.sqrt q : ℂ)) (Real.sqrt q : ℂ) n)
        = (1 / (TauCeti.qPochhammer (Real.sqrt q : ℂ) (Real.sqrt q : ℂ) n *
            TauCeti.qPochhammer (-(Real.sqrt q : ℂ)) (Real.sqrt q : ℂ) n)) *
            (Real.sqrt q : ℂ) ^ n.choose 2 * ((-1 : ℂ) ^ n * (-z) ^ n) := by
          rw [hneg]; ring
      _ = _ := by ring
  exact heq ▸ hs.hasSum

/-- Basic hypergeometric identity $\mathcal{E}_q(z) = {}_1\phi_1(0; -\sqrt{q}; \sqrt{q}, -z)$ for
Exton's $q$-exponential function when $0 < q < 1$ and $z \in \mathbb{C}$. -/
theorem extonQExp_eq_phi11 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    extonQExp q z = phi11 0 (-(Real.sqrt q : ℂ)) (Real.sqrt q : ℂ) (-z) := by
  rw [extonQExp_eq_tsum hq0]
  exact (hasSum_extonQExp_phi11 hq0 hq1 z).tsum_eq

end ExtonQExp

/-! ### Rogers--Ramanujan function -/

section RogersRamanujan

open PaperLib.QCalculus

private lemma two_mul_choose_two_add (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rw [h2]
  cases n with
  | zero => simp
  | succ m => simp [sq]; ring

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The Rogers--Ramanujan deformed $q$-exponential function
$\mathcal{R}_q(z) = e_q(q z, q^2)$ over a normed field $\mathbb{k}$. -/
noncomputable def rogersRamanujanQExp (q z : 𝕜) : 𝕜 :=
  deformedQExp q (q ^ 2) (q * z)

/-- Definitional unfolding of `Papers.arxiv_2609_14095.rogersRamanujanQExp`. -/
theorem rogersRamanujanQExp_def (q z : 𝕜) :
    rogersRamanujanQExp q z = deformedQExp q (q ^ 2) (q * z) := rfl

/-- Evaluation $\mathcal{R}_q(0) = 1$ of `rogersRamanujanQExp` at $z = 0$. -/
@[simp, grind =]
theorem rogersRamanujanQExp_zero (q : 𝕜) : rogersRamanujanQExp q 0 = 1 := by
  simp [rogersRamanujanQExp_def]

/-- Explicit series expansion
$\mathcal{R}_q(z) = \sum_{n=0}^{\infty} q^{n^2} \frac{z^n}{(q; q)_n}$ over any normed field
$\mathbb{k}$. -/
theorem rogersRamanujanQExp_eq_tsum (q z : 𝕜) :
    rogersRamanujanQExp q z =
      ∑' n : ℕ, q ^ (n ^ 2) * z ^ n / TauCeti.qPochhammer q q n := by
  rw [rogersRamanujanQExp_def, deformedQExp_def]
  refine tsum_congr fun n ↦ ?_
  rw [deformedQExpTerm_def, ← pow_mul, mul_pow, ← mul_assoc, ← pow_add, two_mul_choose_two_add]

/-- Bridge $\mathcal{R}_q(z) = A_q(-z)$ relating `rogersRamanujanQExp` to Ramanujan's
entire function `QCalculus.ramanujanAq`. -/
theorem rogersRamanujanQExp_eq_ramanujanAq (q z : 𝕜) :
    rogersRamanujanQExp q z = ramanujanAq q (-z) := by
  rw [rogersRamanujanQExp_eq_tsum, ramanujanAq_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hneg : (-1 : 𝕜) ^ n * (-z) ^ n = z ^ n := by rw [← mul_pow]; simp
  calc q ^ (n ^ 2) * z ^ n / TauCeti.qPochhammer q q n
      = q ^ (n ^ 2) * ((-1 : 𝕜) ^ n * (-z) ^ n) / TauCeti.qPochhammer q q n := by rw [hneg]
    _ = (-1 : 𝕜) ^ n * q ^ (n ^ 2) * (-z) ^ n / TauCeti.qPochhammer q q n := by ring

end NormedField

section Complete

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Entire summability of the Rogers--Ramanujan series
$\sum_{n=0}^{\infty} q^{n^2} \frac{z^n}{(q; q)_n}$ for $\lVert q \rVert < 1$ and all
$z \in \mathbb{k}$. -/
theorem summable_rogersRamanujanQExp_term {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦ q ^ (n ^ 2) * z ^ n / TauCeti.qPochhammer q q n := by
  refine (summable_ramanujanAq_term hq (-z)).congr fun n ↦ ?_
  have hneg : (-1 : 𝕜) ^ n * (-z) ^ n = z ^ n := by rw [← mul_pow]; simp
  calc (-1 : 𝕜) ^ n * q ^ (n ^ 2) * (-z) ^ n / TauCeti.qPochhammer q q n
      = q ^ (n ^ 2) * ((-1 : 𝕜) ^ n * (-z) ^ n) / TauCeti.qPochhammer q q n := by ring
    _ = q ^ (n ^ 2) * z ^ n / TauCeti.qPochhammer q q n := by rw [hneg]

end Complete

end RogersRamanujan

/-! ### Generalized Rogers--Ramanujan function -/

section GenRogersRamanujan

/-- The generalized Rogers--Ramanujan deformed $q$-exponential function
$\mathcal{R}_q^{(A, B)}(z) = e_q(q^{A + B} z, q^{2 A})$ for $q, A, B \in \mathbb{R}$ and
$z \in \mathbb{C}$. -/
noncomputable def genRogersRamanujanQExp (q A B : ℝ) (z : ℂ) : ℂ :=
  deformedQExp (q : ℂ) ((q ^ (2 * A) : ℝ) : ℂ) (((q ^ (A + B) : ℝ) : ℂ) * z)

/-- Definitional unfolding of `Papers.arxiv_2609_14095.genRogersRamanujanQExp`. -/
theorem genRogersRamanujanQExp_def (q A B : ℝ) (z : ℂ) :
    genRogersRamanujanQExp q A B z =
      deformedQExp (q : ℂ) ((q ^ (2 * A) : ℝ) : ℂ) (((q ^ (A + B) : ℝ) : ℂ) * z) := rfl

/-- Evaluation $\mathcal{R}_q^{(A, B)}(0) = 1$ of `genRogersRamanujanQExp` at $z = 0$. -/
@[simp, grind =]
theorem genRogersRamanujanQExp_zero (q A B : ℝ) :
    genRogersRamanujanQExp q A B 0 = 1 := by
  simp [genRogersRamanujanQExp_def]

private lemma genRogersRamanujan_term_eq {q : ℝ} (hq0 : 0 < q) (A B : ℝ) (z : ℂ) (n : ℕ) :
    deformedQExpTerm (q : ℂ) ((q ^ (2 * A) : ℝ) : ℂ) (((q ^ (A + B) : ℝ) : ℂ) * z) n =
      ((q ^ (A * (n : ℝ) ^ 2 + B * (n : ℝ)) : ℝ) : ℂ) * z ^ n /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n := by
  have hch : (2 : ℝ) * (n.choose 2 : ℝ) + (n : ℝ) = (n : ℝ) ^ 2 := by
    exact_mod_cast two_mul_choose_two_add n
  have hexp : 2 * A * (n.choose 2 : ℝ) + (A + B) * (n : ℝ) =
      A * (n : ℝ) ^ 2 + B * (n : ℝ) := by
    linear_combination A * hch
  have hrpow : (q ^ (2 * A)) ^ n.choose 2 * (q ^ (A + B)) ^ n =
      q ^ (A * (n : ℝ) ^ 2 + B * (n : ℝ)) := by
    rw [← Real.rpow_natCast (q ^ (2 * A)), ← Real.rpow_mul hq0.le,
      ← Real.rpow_natCast (q ^ (A + B)), ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0, hexp]
  rw [deformedQExpTerm_def, mul_pow, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, hrpow]

/-- Exact $(q; q)_n$-denominator series expansion
$\mathcal{R}_q^{(A, B)}(z) = \sum_{n=0}^{\infty} q^{A n^2 + B n} \frac{z^n}{(q; q)_n}$
for $0 < q$, $A, B \in \mathbb{R}$, and $z \in \mathbb{C}$. -/
theorem genRogersRamanujanQExp_eq_tsum {q : ℝ} (hq0 : 0 < q) (A B : ℝ) (z : ℂ) :
    genRogersRamanujanQExp q A B z =
      ∑' n : ℕ, ((q ^ (A * (n : ℝ) ^ 2 + B * (n : ℝ)) : ℝ) : ℂ) * z ^ n /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n := by
  rw [genRogersRamanujanQExp_def, deformedQExp_def]
  exact tsum_congr (genRogersRamanujan_term_eq hq0 A B z)

/-- At $(A, B) = (1, 0)$, the generalized Rogers--Ramanujan function specializes to
`Papers.arxiv_2609_14095.rogersRamanujanQExp` whenever $0 < q$. -/
theorem genRogersRamanujanQExp_one_zero {q : ℝ} (hq0 : 0 < q) (z : ℂ) :
    genRogersRamanujanQExp q 1 0 z = rogersRamanujanQExp (q : ℂ) z := by
  rw [genRogersRamanujanQExp_eq_tsum hq0 1 0 z, rogersRamanujanQExp_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [one_mul, zero_mul, add_zero]
  rw [← Nat.cast_pow, Real.rpow_natCast, Complex.ofReal_pow]

/-- Entire summability of the generalized Rogers--Ramanujan series for $0 < q < 1$, $0 < A$,
$B \in \mathbb{R}$, and every $z \in \mathbb{C}$. -/
theorem summable_genRogersRamanujanQExp_term_of_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {A : ℝ} (hA : 0 < A) (B : ℝ) (z : ℂ) :
    Summable fun n : ℕ ↦
      ((q ^ (A * (n : ℝ) ^ 2 + B * (n : ℝ)) : ℝ) : ℂ) * z ^ n /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n := by
  have hu_pos : 0 < q ^ (2 * A) := Real.rpow_pos_of_pos hq0 (2 * A)
  have hu_lt : q ^ (2 * A) < 1 := Real.rpow_lt_one hq0.le hq1 (by linarith)
  have hs := summable_deformedQExpTerm_of_norm_lt_one
    (norm_ofReal_lt_one hq0 hq1) (norm_ofReal_lt_one hu_pos hu_lt)
    (((q ^ (A + B) : ℝ) : ℂ) * z)
  exact hs.congr (genRogersRamanujan_term_eq hq0 A B z)

/-- Disk summability of the generalized Rogers--Ramanujan series at $A = 0$ for $0 < q < 1$,
$B \in \mathbb{R}$, and $\lVert q^B z \rVert < 1$. -/
theorem summable_genRogersRamanujanQExp_term_of_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {A : ℝ} (hA : A = 0) (B : ℝ) {z : ℂ} (hz : ‖((q ^ B : ℝ) : ℂ) * z‖ < 1) :
    Summable fun n : ℕ ↦
      ((q ^ (A * (n : ℝ) ^ 2 + B * (n : ℝ)) : ℝ) : ℂ) * z ^ n /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n := by
  subst hA
  have hu_le : ‖((q ^ (2 * (0 : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by simp
  have hz' : ‖(((q ^ ((0 : ℝ) + B) : ℝ) : ℂ) * z)‖ < 1 := by simpa using hz
  have hs := summable_deformedQExpTerm_of_norm_le_one (norm_ofReal_lt_one hq0 hq1) hu_le hz'
  exact hs.congr (genRogersRamanujan_term_eq hq0 0 B z)

/-- Rescaled $q$-factorial identity for the generalized Rogers--Ramanujan function when $0 < q < 1$:
$\mathcal{R}_q^{(A, B)}((1 - q) z) = \sum_{n=0}^{\infty} q^{A n^2 + B n} \frac{z^n}{[n]_q!}$. -/
theorem genRogersRamanujanQExp_mul_one_sub_eq_qFactorial_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (A B : ℝ) (z : ℂ) :
    genRogersRamanujanQExp q A B ((1 - (q : ℂ)) * z) =
      ∑' n : ℕ, ((q ^ (A * (n : ℝ) ^ 2 + B * (n : ℝ)) : ℝ) : ℂ) * z ^ n /
        QAnalogue.qFactorial (q : ℂ) n := by
  have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 := by
    intro h
    exact hq1.ne (Complex.ofReal_injective (sub_eq_zero.mp h).symm)
  rw [genRogersRamanujanQExp_eq_tsum hq0 A B ((1 - (q : ℂ)) * z)]
  refine tsum_congr fun n ↦ ?_
  rw [mul_pow, qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  calc ((q ^ (A * (n : ℝ) ^ 2 + B * (n : ℝ)) : ℝ) : ℂ) *
        ((1 - (q : ℂ)) ^ n * z ^ n) /
        ((1 - (q : ℂ)) ^ n * QAnalogue.qFactorial (q : ℂ) n)
      = (1 - (q : ℂ)) ^ n *
          (((q ^ (A * (n : ℝ) ^ 2 + B * (n : ℝ)) : ℝ) : ℂ) * z ^ n) /
          ((1 - (q : ℂ)) ^ n * QAnalogue.qFactorial (q : ℂ) n) := by ring
    _ = ((q ^ (A * (n : ℝ) ^ 2 + B * (n : ℝ)) : ℝ) : ℂ) * z ^ n /
          QAnalogue.qFactorial (q : ℂ) n :=
        mul_div_mul_left _ _ (pow_ne_zero n h1q)

/-- Concrete discrepancy counterexample at $q = 1 / 2 \in (0, 1)$, $A = 1 \ge 0$, $B = 0$, $z = 1$:
both the defining deformed $q$-exponential series of $\mathcal{R}_{1/2}^{(1, 0)}(1)$ and the
$q$-factorial series $\sum_{n=0}^{\infty} (1/2)^{n^2} / [n]_{1/2}!$ converge, and their sums are
strictly distinct. -/
theorem genRogersRamanujanQExp_ne_qFactorial_tsum_witness :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧
      Summable (deformedQExpTerm ((1 / 2 : ℝ) : ℂ)
        (((1 / 2 : ℝ) ^ (2 * (1 : ℝ)) : ℝ) : ℂ)
        ((((1 / 2 : ℝ) ^ ((1 : ℝ) + (0 : ℝ)) : ℝ) : ℂ) * (1 : ℂ))) ∧
      Summable (fun n : ℕ ↦
        (((1 / 2 : ℝ) ^ ((1 : ℝ) * (n : ℝ) ^ 2 + (0 : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
          (1 : ℂ) ^ n / QAnalogue.qFactorial ((1 / 2 : ℝ) : ℂ) n) ∧
      genRogersRamanujanQExp (1 / 2) 1 0 1 ≠
        ∑' n : ℕ,
          (((1 / 2 : ℝ) ^ ((1 : ℝ) * (n : ℝ) ^ 2 + (0 : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
            (1 : ℂ) ^ n / QAnalogue.qFactorial ((1 / 2 : ℝ) : ℂ) n := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  set fR : ℕ → ℝ := fun n ↦
    (1 / 2 : ℝ) ^ ((1 : ℝ) * (n : ℝ) ^ 2 + (0 : ℝ) * (n : ℝ)) /
      TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2 : ℝ) n
  set gR : ℕ → ℝ := fun n ↦
    (1 / 2 : ℝ) ^ ((1 : ℝ) * (n : ℝ) ^ 2 + (0 : ℝ) * (n : ℝ)) /
      QAnalogue.qFactorial (1 / 2 : ℝ) n
  have hfC_eq : (fun n : ℕ ↦
      (((1 / 2 : ℝ) ^ ((1 : ℝ) * (n : ℝ) ^ 2 + (0 : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
        (1 : ℂ) ^ n / TauCeti.qPochhammer ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) n) =
      fun n : ℕ ↦ (fR n : ℂ) := by
    ext n
    dsimp only [fR]
    rw [one_pow, mul_one, eq_comm, Complex.ofReal_div]
    congr 1
    simpa only [Complex.ofRealHom_eq_coe] using
      TauCeti.map_qPochhammer Complex.ofRealHom (1 / 2 : ℝ) (1 / 2 : ℝ) n
  have hgC_eq : (fun n : ℕ ↦
      (((1 / 2 : ℝ) ^ ((1 : ℝ) * (n : ℝ) ^ 2 + (0 : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
        (1 : ℂ) ^ n / QAnalogue.qFactorial ((1 / 2 : ℝ) : ℂ) n) =
      fun n : ℕ ↦ (gR n : ℂ) := by
    ext n
    dsimp only [gR]
    rw [one_pow, mul_one, eq_comm, Complex.ofReal_div]
    congr 1
    simpa only [Complex.ofRealHom_eq_coe] using
      QAnalogue.map_qFactorial Complex.ofRealHom (1 / 2 : ℝ) n
  have hsfC := summable_genRogersRamanujanQExp_term_of_pos hq0 hq1 zero_lt_one 0 1
  have hsf_def : Summable (deformedQExpTerm ((1 / 2 : ℝ) : ℂ)
      (((1 / 2 : ℝ) ^ (2 * (1 : ℝ)) : ℝ) : ℂ)
      ((((1 / 2 : ℝ) ^ ((1 : ℝ) + (0 : ℝ)) : ℝ) : ℂ) * (1 : ℂ))) :=
    hsfC.congr fun n ↦ (genRogersRamanujan_term_eq hq0 1 0 1 n).symm
  have hsfR : Summable fR := Complex.summable_ofReal.mp (hfC_eq ▸ hsfC)
  have hgR_eq_mul : ∀ n : ℕ, gR n = (1 / 2 : ℝ) ^ n * fR n := fun n ↦ by
    simp only [fR, gR]
    rw [qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hpow : ((1 / 2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have hfac : QAnalogue.qFactorial (1 / 2 : ℝ) n ≠ 0 :=
      (qFactorial_pos hq0.le n).ne'
    field_simp [hpow, hfac]
  have hfR_nonneg : ∀ n : ℕ, 0 ≤ fR n := fun n ↦
    div_nonneg (Real.rpow_nonneg hq0.le _)
      (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le n).le
  have hgR_nonneg : ∀ n : ℕ, 0 ≤ gR n := fun n ↦ by
    rw [hgR_eq_mul n]
    exact mul_nonneg (pow_nonneg hq0.le n) (hfR_nonneg n)
  have hgR_le_fR : ∀ n : ℕ, gR n ≤ fR n := fun n ↦ by
    rw [hgR_eq_mul n]
    exact mul_le_of_le_one_left (hfR_nonneg n) (pow_le_one₀ hq0.le hq1.le)
  have hsgR : Summable gR := Summable.of_nonneg_of_le hgR_nonneg hgR_le_fR hsfR
  have hsgC : Summable (fun n : ℕ ↦
      (((1 / 2 : ℝ) ^ ((1 : ℝ) * (n : ℝ) ^ 2 + (0 : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
        (1 : ℂ) ^ n / QAnalogue.qFactorial ((1 / 2 : ℝ) : ℂ) n) :=
    hgC_eq.symm ▸ Complex.summable_ofReal.mpr hsgR
  refine ⟨hq0, hq1, zero_le_one, hsf_def, hsgC, ?_⟩
  rw [genRogersRamanujanQExp_eq_tsum hq0 1 0 1, hfC_eq, hgC_eq, ← Complex.ofReal_tsum,
    ← Complex.ofReal_tsum]
  intro heq
  have hsum_eq : (∑' n : ℕ, fR n) = ∑' n : ℕ, gR n := Complex.ofReal_injective heq
  have hdiff_sum : (∑' n : ℕ, (fR n - gR n)) = 0 := by
    rw [hsfR.tsum_sub hsgR, hsum_eq, sub_self]
  have hle_single := (hsfR.sub hsgR).le_tsum 1 fun k _ ↦ sub_nonneg.mpr (hgR_le_fR k)
  have h1_pos : (0 : ℝ) < fR 1 - gR 1 := by
    simp only [fR, gR, Nat.cast_one, TauCeti.qPochhammer_one, QAnalogue.qFactorial_one_right]
    norm_num
  linarith

end GenRogersRamanujan

end Papers.arxiv_2609_14095
